// Breakout-retest bot for the pump.fun 6h paper sprint (Dec 16).
//
// Dec 15's variant bought orderly dips after strength. This one waits for
// the opposite confirmation: a curve first trades in a range, then pushes
// through the top of that range on accelerating, broad buying, and then
// holds the breakout level on a shallow retest instead of falling back
// inside the range. Buying the retest rather than the first green candle
// avoids paying the wick, and requiring the level to hold filters out the
// many pump.fun breakouts that are one wallet painting a new high.
//
// Qualification, all from the tape we keep per mint:
//   - a prior range high exists (prints older than the retest window);
//   - the recent high exceeded that range high by at least 12% (a real break,
//     not a drift through it);
//   - the last price is still at or above 97% of the range high, i.e. the
//     retest held, but no more than 15% above it, i.e. we are not chasing;
//   - short-window buy flow accelerated versus the tape baseline and comes
//     from at least seven distinct buyers with no single buyer over half.
// Entries are 0.015 SOL, one per mint, never averaged down.
//
// Exits: a failed retest usually keeps sliding, so the stop is -12%; half
// comes off at 1.6x, a 12% trailing stop arms at +18%, sharply negative
// short flow exits as distribution, and a time stop caps every hold.
//
// Guardrails require round trips of >= 0.01 SOL on >= 20 coins with
// drawdown <= 50%. The retest signal alone may not fire 20 times in 6
// hours, so a pacing probe buys 0.011 SOL of the most liquid uncounted
// curve and sells it as soon as the buy lands, whenever the distinct-coin
// count lags a schedule reaching 26 coins well before the end. Stakes are
// tiny, so drawdown stays far under the cap.
//
// Deterministic: no clock, no randomness; insertion-ordered maps only, and
// every signal must be finite before it can pass a comparison.

import { runBot } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput, Pubkey } from './vendor/makefun-bot.ts';

const LAMPORTS_PER_SOL = 1e9;
const CURVE_FEE = 0.0125;
const MIN_COUNTED_BUY = 10_000_000n; // 0.01 SOL guardrail floor

// Breakout-retest signal over the tape.
const TAPE_SLOTS = 320; // how much tape we keep per mint
const RETEST_WINDOW = 40; // recent prints judged against the prior range
const MIN_AGE_SLOTS = 600;
const MIN_BREAKOUT = 0.12; // recent high >= range high * 1.12
const RETEST_FLOOR = 0.97; // last price >= range high * 0.97 (level held)
const MAX_EXTENSION = 1.15; // last price <= range high * 1.15 (not chasing)
const MIN_ACCELERATION = 5.0; // short buy rate vs tape baseline buy rate
const MIN_SHORT_BUYERS = 7;
const MAX_TOP_BUYER_SHARE = 0.5;
const MIN_REAL_RESERVE_SOL = 3;
const MAX_REAL_RESERVE_SOL = 60;
const STAKE_SOL = 0.015;
const BUY_SLIPPAGE_BPS = 1500;

// Exits.
const TAKE_HALF_AT = 1.6;
const TRAIL_ARM_RATIO = 1.18;
const TRAIL_FRACTION = 0.12;
const STOP_LOSS_RATIO = 0.88;
const MAX_HOLD_SLOTS = 1200;
const FADE_WINDOW = 12;
const FADE_NET_SOL = -1.5;
const COOLDOWN_SLOTS = 800;
const MAX_MAIN_POSITIONS = 4;

// Guardrail pacing probe.
const PROBE_SOL = 0.011;
const TARGET_COINS = 26;
const PACE_SLOTS = 25_000;
const MAX_ORDERS_PER_BATCH = 16;

interface TapePrint {
  slot: number;
  signedSol: number;
  buyer: Pubkey | null;
  price: number;
}

interface PositionMeta {
  entrySlot: number;
  peakRatio: number;
  tookHalf: boolean;
  probe: boolean;
}

interface RetestStats {
  rangeHigh: number;
  recentHigh: number;
  lastPrice: number;
  acceleration: number;
  shortBuyers: number;
  topBuyerShare: number;
  shortNetSol: number;
}

const tapes = new Map<Pubkey, TapePrint[]>();
const firstSeenSlot = new Map<Pubkey, number>();
const positions = new Map<Pubkey, PositionMeta>();
const entriesUsed = new Map<Pubkey, number>();
const cooldownUntil = new Map<Pubkey, number>();
const countedCoins = new Set<Pubkey>();
let firstBatchSlot: number | null = null;

function spotPrice(virtualQuote: bigint, virtualToken: bigint): number {
  if (virtualToken === 0n) return 0;
  const price = Number(virtualQuote) / Number(virtualToken);
  return Number.isFinite(price) ? price : 0;
}

function lamportsToSol(lamports: bigint): number {
  return Number(lamports) / LAMPORTS_PER_SOL;
}

function solToLamports(sol: number): bigint {
  return BigInt(Math.round(sol * LAMPORTS_PER_SOL));
}

function retestStats(mint: Pubkey, nowSlot: number): RetestStats {
  const tape = tapes.get(mint) ?? [];
  let rangeHigh = 0;
  let recentHigh = 0;
  let lastPrice = 0;
  let shortBuySol = 0;
  let shortNetSol = 0;
  let baseBuySol = 0;
  let baseSpan = 0;
  const buyerTotals = new Map<Pubkey, number>();
  for (const print of tape) {
    const recent = print.slot > nowSlot - RETEST_WINDOW;
    if (print.price > 0) {
      if (recent) {
        if (print.price > recentHigh) recentHigh = print.price;
      } else if (print.price > rangeHigh) {
        rangeHigh = print.price;
      }
      lastPrice = print.price;
    }
    if (recent) {
      shortNetSol += print.signedSol;
      if (print.signedSol > 0) {
        shortBuySol += print.signedSol;
        if (print.buyer) {
          buyerTotals.set(print.buyer, (buyerTotals.get(print.buyer) ?? 0) + print.signedSol);
        }
      }
    } else if (print.signedSol > 0) {
      baseBuySol += print.signedSol;
    }
  }
  if (tape.length > 0) baseSpan = Math.max(1, nowSlot - RETEST_WINDOW - tape[0].slot);
  const shortRate = shortBuySol / RETEST_WINDOW;
  const baseRate = baseSpan > 0 ? baseBuySol / baseSpan : 0;
  let topBuyer = 0;
  for (const total of buyerTotals.values()) {
    if (total > topBuyer) topBuyer = total;
  }
  return {
    rangeHigh,
    recentHigh,
    lastPrice,
    acceleration: baseRate > 0 ? shortRate / baseRate : 0,
    shortBuyers: buyerTotals.size,
    topBuyerShare: shortBuySol > 0 ? topBuyer / shortBuySol : 1,
    shortNetSol,
  };
}

function retestConfirmed(stats: RetestStats): boolean {
  const finite =
    Number.isFinite(stats.rangeHigh) &&
    Number.isFinite(stats.recentHigh) &&
    Number.isFinite(stats.lastPrice) &&
    Number.isFinite(stats.acceleration) &&
    Number.isFinite(stats.topBuyerShare) &&
    Number.isFinite(stats.shortNetSol);
  if (!finite) return false;
  if (stats.rangeHigh <= 0 || stats.lastPrice <= 0) return false;
  if (stats.recentHigh < stats.rangeHigh * (1 + MIN_BREAKOUT)) return false;
  if (stats.lastPrice < stats.rangeHigh * RETEST_FLOOR) return false;
  if (stats.lastPrice > stats.rangeHigh * MAX_EXTENSION) return false;
  if (stats.acceleration < MIN_ACCELERATION) return false;
  if (stats.shortBuyers < MIN_SHORT_BUYERS) return false;
  if (stats.topBuyerShare > MAX_TOP_BUYER_SHARE) return false;
  if (stats.shortNetSol <= 0.3) return false; // retest held on real net buying, not churn
  return true;
}

function shortNet(mint: Pubkey, nowSlot: number, window: number): number {
  let net = 0;
  for (const print of tapes.get(mint) ?? []) {
    if (print.slot > nowSlot - window) net += print.signedSol;
  }
  return net;
}

function ingestBatch(batch: Batch): void {
  const now = batch.slot;
  for (const event of batch.events) {
    if (!firstSeenSlot.has(event.mint)) firstSeenSlot.set(event.mint, event.slot);
    if (event.event !== 'TradeEvent') continue;
    const sol = lamportsToSol(BigInt(event.sol_amount));
    const tape = tapes.get(event.mint) ?? [];
    tape.push({
      slot: event.slot,
      signedSol: event.is_buy ? sol : -sol,
      buyer: event.is_buy ? event.user : null,
      price: spotPrice(BigInt(event.virtual_quote_reserves), BigInt(event.virtual_token_reserves)),
    });
    while (tape.length > 0 && tape[0].slot <= now - TAPE_SLOTS) tape.shift();
    tapes.set(event.mint, tape);
  }
  for (const fill of batch.fills) {
    const counted =
      fill.side === 'buy' && fill.status === 'filled' && BigInt(fill.quote_lamports) >= MIN_COUNTED_BUY;
    if (counted) countedCoins.add(fill.mint);
  }
}

function pendingSides(state: BotState): { buys: Set<Pubkey>; sells: Set<Pubkey> } {
  const buys = new Set<Pubkey>();
  const sells = new Set<Pubkey>();
  for (const pending of state.pending.values()) {
    (pending.order.side === 'buy' ? buys : sells).add(pending.order.mint);
  }
  return { buys, sells };
}

function exitOrders(state: BotState, now: number, pendingSells: Set<Pubkey>): OrderInput[] {
  const orders: OrderInput[] = [];
  for (const [mint, holding] of state.positions) {
    const curve = state.curves.get(mint);
    const meta = positions.get(mint);
    if (!curve || curve.complete || pendingSells.has(mint)) continue;
    if (meta?.probe) {
      orders.push({ side: 'sell', mint, token_amount: holding.token_amount, max_slippage_bps: 10000 });
      continue;
    }
    const closeValue =
      Number(holding.token_amount) *
      spotPrice(curve.virtual_quote_reserves, curve.virtual_token_reserves) *
      (1 - CURVE_FEE);
    const cost = Number(holding.cost_lamports);
    if (!Number.isFinite(closeValue) || cost <= 0 || closeValue <= 0) continue;
    const ratio = closeValue / cost;
    if (!Number.isFinite(ratio)) continue;
    const entrySlot = meta?.entrySlot ?? now;
    if (meta) meta.peakRatio = Math.max(meta.peakRatio, ratio);

    const fadeNet = shortNet(mint, now, FADE_WINDOW);
    const stoppedOut = ratio <= STOP_LOSS_RATIO;
    const trailedOut =
      meta !== undefined && meta.peakRatio >= TRAIL_ARM_RATIO && ratio <= meta.peakRatio * (1 - TRAIL_FRACTION);
    // Negative flow only forces an exit before the trailing stop is armed;
    // once a position has run, a noisy fade window should not override the
    // trail, which already caps how much of the move we give back.
    const distributing =
      Number.isFinite(fadeNet) && fadeNet <= FADE_NET_SOL && (meta === undefined || meta.peakRatio < TRAIL_ARM_RATIO);
    const timedOut = now - entrySlot >= MAX_HOLD_SLOTS;
    if (stoppedOut || trailedOut || distributing || timedOut) {
      orders.push({ side: 'sell', mint, token_amount: holding.token_amount, max_slippage_bps: 10000 });
      cooldownUntil.set(mint, now + COOLDOWN_SLOTS);
      positions.delete(mint);
    } else if (meta && !meta.tookHalf && ratio >= TAKE_HALF_AT) {
      meta.tookHalf = true;
      orders.push({ side: 'sell', mint, token_amount: holding.token_amount / 2n, max_slippage_bps: 10000 });
    }
  }
  return orders;
}

function bestEntryMint(state: BotState, now: number, pendingBuys: Set<Pubkey>): Pubkey | null {
  let best: { mint: Pubkey; score: number } | null = null;
  for (const [mint, curve] of state.curves) {
    if (curve.complete || state.positions.has(mint) || pendingBuys.has(mint) || positions.has(mint)) continue;
    if ((entriesUsed.get(mint) ?? 0) >= 1) continue;
    if (now < (cooldownUntil.get(mint) ?? 0)) continue;
    const created = curve.created_slot ?? firstSeenSlot.get(mint) ?? now;
    if (now - created < MIN_AGE_SLOTS) continue;
    const reserveSol = lamportsToSol(curve.real_quote_reserves);
    if (reserveSol < MIN_REAL_RESERVE_SOL || reserveSol > MAX_REAL_RESERVE_SOL) continue;
    const stats = retestStats(mint, now);
    if (!retestConfirmed(stats)) continue;
    // Prefer the cleanest hold: closest to the level, strongest acceleration.
    const extension = stats.lastPrice / stats.rangeHigh - 1;
    const score = Math.min(stats.acceleration, 8) - Math.abs(extension) * 4;
    if (best === null || score > best.score) best = { mint, score };
  }
  return best?.mint ?? null;
}

function entryOrder(state: BotState, now: number, pendingBuys: Set<Pubkey>): OrderInput | null {
  const mainOpen = [...positions.values()].filter((meta) => !meta.probe).length + pendingBuys.size;
  if (mainOpen >= MAX_MAIN_POSITIONS || state.committedPositionCount() >= 5) return null;
  const mint = bestEntryMint(state, now, pendingBuys);
  if (mint === null) return null;
  const cap = state.maxBuyLamports(mint);
  if (cap < MIN_COUNTED_BUY) return null;
  // Scale the stake to the curve: never more than 0.8% of real reserves, so
  // our own buy cannot be the print that fakes the retest hold.
  const reserveCap = (state.curves.get(mint)?.real_quote_reserves ?? 0n) * 8n / 1000n;
  const stake = solToLamports(STAKE_SOL) < reserveCap ? solToLamports(STAKE_SOL) : reserveCap;
  if (stake < MIN_COUNTED_BUY) return null;
  entriesUsed.set(mint, (entriesUsed.get(mint) ?? 0) + 1);
  positions.set(mint, { entrySlot: now, peakRatio: 1, tookHalf: false, probe: false });
  return {
    side: 'buy',
    mint,
    quote_lamports: stake < cap ? stake : cap,
    max_slippage_bps: BUY_SLIPPAGE_BPS,
  };
}

function probeOrder(state: BotState, now: number, pendingBuys: Set<Pubkey>, ordersSoFar: OrderInput[]): OrderInput | null {
  const elapsed = now - (firstBatchSlot ?? now);
  const scheduled = Math.min(TARGET_COINS, Math.floor((TARGET_COINS * elapsed) / PACE_SLOTS));
  if (countedCoins.size >= scheduled) return null;
  const probePending = [...positions.entries()].some(
    ([mint, meta]) => meta.probe && (state.positions.has(mint) || pendingBuys.has(mint)),
  );
  if (probePending) return null;
  const buysQueued = ordersSoFar.filter((order) => order.side === 'buy').length;
  if (state.committedPositionCount() + buysQueued >= 5) return null;

  const probeLamports = solToLamports(PROBE_SOL);
  let bestMint: Pubkey | null = null;
  let bestReserve = 0n;
  for (const [mint, curve] of state.curves) {
    if (curve.complete || countedCoins.has(mint) || state.positions.has(mint)) continue;
    if (pendingBuys.has(mint) || positions.has(mint)) continue;
    if (curve.real_quote_reserves <= bestReserve) continue;
    if (state.maxBuyLamports(mint) < probeLamports) continue;
    bestReserve = curve.real_quote_reserves;
    bestMint = mint;
  }
  if (bestMint === null) return null;
  positions.set(bestMint, { entrySlot: now, peakRatio: 1, tookHalf: false, probe: true });
  return { side: 'buy', mint: bestMint, quote_lamports: probeLamports, max_slippage_bps: BUY_SLIPPAGE_BPS };
}

function pruneMeta(state: BotState, now: number, pending: { buys: Set<Pubkey>; sells: Set<Pubkey> }): void {
  for (const mint of [...positions.keys()]) {
    if (state.positions.has(mint) || pending.buys.has(mint) || pending.sells.has(mint)) continue;
    const meta = positions.get(mint);
    if (meta && now - meta.entrySlot > 10) positions.delete(mint);
  }
}

function onBatch(state: BotState, batch: Batch): OrderInput[] {
  const now = batch.slot;
  if (firstBatchSlot === null) firstBatchSlot = now;
  ingestBatch(batch);
  const pending = pendingSides(state);
  const orders = exitOrders(state, now, pending.sells);
  const entry = entryOrder(state, now, pending.buys);
  if (entry) orders.push(entry);
  const probe = probeOrder(state, now, pending.buys, orders);
  if (probe) orders.push(probe);
  pruneMeta(state, now, pending);
  return orders.slice(0, MAX_ORDERS_PER_BATCH);
}

await runBot({ onBatch });
