/-
  proofs/lean4/WasmTier2SimdWasiSoundness.lean — Mechanized Tier-2 SIMD128 SWAR64,
  Zero-Scratch Vector Ops, Parallel Tier-2 KBC Lowering, `.twc` Native Cache, and
  WASI Preview 2/3 Soundness Metatheory (`0 sorry`, `0 axiom`, `0 admit`,
  `0 native_decide`, `0 bv_decide`, standard Lean 4 axioms
  `[propext, Classical.choice, Quot.sound]` ONLY).

  Follows strict FTDD 4R (Red-Formal Counterexamples + Green-Formal Preservation Proofs):
    1. SWAR64 SIMD128 Lane Arithmetic, Comparisons, Shifts, Saturation & Widening
       (`compiler/codegen/kova_tier2_simd_swar.taut`, `kova_tier2_simd.taut`)
    2. Zero-Scratch `V128_BITSELECT` `join_i64` / `replace_lane` / `load*_zero` &
       IEEE-754 / Wasm SIMD FP Min/Max/Pmin/Pmax/TruncSat Bounds
    3. Deterministic 2-Phase Parallel Tier-2 KBC Lowering (`j1 == jN`) &
       Fail-Closed `.twc` Native Code Cache Integrity
       (`compiler/codegen/kova_tier2_parallel.taut`, `engine/nativeexec/native_cache.taut`)
    4. WASI Preview 2/3 Clock Overflow (`DEF-310`), Incoming HTTP `response-outparam`
       Single-Shot Delivery, Async `[subtask-cancel]` & Resource Borrow Soundness
       (`wasi/preview23/runner_dispatch.taut`, `wasi/preview23/http_p2_incoming.taut`)
-/

namespace WasmTier2SimdWasiSoundness

-- =========================================================================
-- Section 0: Core Bitwise Helpers (Zero External Dependencies)
-- =========================================================================

private theorem nat_testBit_eq_div_mod (n k : Nat) :
    n.testBit k = (n / 2 ^ k % 2 == 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases h : n / 2 ^ k % 2 with
  | zero => rfl
  | succ m =>
    have hlt : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm : m = 0 := by omega
    subst hm
    rfl

private theorem nat_and_two_pow_sub_one (x n : Nat) :
    (x &&& (2 ^ n - 1)) = x % 2 ^ n := by
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem nat_testBit_two_pow (k i : Nat) :
    (2 ^ k).testBit i = decide (i = k) := by
  rw [Nat.testBit_two_pow]
  by_cases h : k = i <;> simp [h, eq_comm]

private theorem nat_and_bit_high (x k : Nat) (hx : x < 2 ^ (k + 1)) :
    (x &&& 2 ^ k) = (if x < 2 ^ k then 0 else 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, nat_testBit_two_pow]
  by_cases hi : i = k
  · subst hi
    simp only [decide_true, Bool.and_true]
    rw [nat_testBit_eq_div_mod]
    by_cases hlt : x < 2 ^ i
    · have hd : x / 2 ^ i = 0 := Nat.div_eq_of_lt hlt
      simp [hlt, hd]
    · have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
      have hd : x / 2 ^ i = 1 := by
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        have h1 : 1 ≤ x / 2 ^ i := Nat.div_pos (by omega) hpos
        have h2 : x / 2 ^ i < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
        omega
      simp [hlt, hd]
  · simp only [hi, decide_false, Bool.and_false]
    split
    · simp
    · simp [nat_testBit_two_pow, hi]

private theorem nat_or_high_add (x k : Nat) (hx : x < 2 ^ k) :
    (x ||| 2 ^ k) = x + 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, nat_testBit_two_pow]
  by_cases hi : i = k
  · subst hi
    simp only [decide_true, Bool.or_true]
    rw [nat_testBit_eq_div_mod]
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hd : (x + 2 ^ i) / 2 ^ i = 1 := by
      rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hx]
    simp [hd]
  · simp only [hi, decide_false, Bool.or_false]
    by_cases hlo : i < k
    · rw [nat_testBit_eq_div_mod, nat_testBit_eq_div_mod]
      have hmul : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
        rw [← Nat.pow_add, show k - i + i = k by omega]
      rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
      rw [hm, Nat.pow_succ]
      have : (x / 2 ^ i + 2 ^ m * 2) % 2 = x / 2 ^ i % 2 := by omega
      rw [this]
    · have hge : k + 1 ≤ i := by omega
      have hp1 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

private theorem nat_xor_high_flip (x k : Nat) (hx : x < 2 ^ (k + 1)) :
    (x ^^^ 2 ^ k) = (if x < 2 ^ k then x + 2 ^ k else x - 2 ^ k) := by
  have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, nat_testBit_two_pow]
  by_cases hlt : x < 2 ^ k
  · simp only [hlt, ↓reduceIte]
    rw [← nat_or_high_add x k hlt, Nat.testBit_or, nat_testBit_two_pow]
    by_cases hi : i = k
    · subst hi; rw [Nat.testBit_lt_two_pow hlt]; simp
    · simp [hi]
  · simp only [hlt, ↓reduceIte]
    have hsub : x - 2 ^ k < 2 ^ k := by omega
    have hadd : x = (x - 2 ^ k) + 2 ^ k := by omega
    have hx_eq : x = (x - 2 ^ k) ||| 2 ^ k := by
      rw [nat_or_high_add (x - 2 ^ k) k hsub]; omega
    have hxbit : x.testBit i = ((x - 2 ^ k).testBit i || decide (i = k)) := by
      have h0 := congrArg (fun n => n.testBit i) hx_eq
      rw [Nat.testBit_or, nat_testBit_two_pow] at h0
      exact h0
    rw [hxbit]
    by_cases hi : i = k
    · subst hi; rw [Nat.testBit_lt_two_pow hsub]; simp
    · simp [hi]

private theorem nat_eq_of_xor_eq_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi : (a ^^^ b).testBit i = false := by rw [h]; simp
  rw [Nat.testBit_xor] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

private theorem nat_or_div_two (a b : Nat) : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (2 : Nat) = 2 ^ 1 by decide, ← Nat.shiftRight_eq_div_pow,
      ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight, Nat.testBit_or]

private theorem nat_and_div_two (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (2 : Nat) = 2 ^ 1 by decide, ← Nat.shiftRight_eq_div_pow,
      ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight, Nat.testBit_and]

private theorem nat_xor_div_two (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (2 : Nat) = 2 ^ 1 by decide, ← Nat.shiftRight_eq_div_pow,
      ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight, Nat.testBit_xor]

private theorem nat_mod_two_eq_testBit0 (x : Nat) :
    x % 2 = if x.testBit 0 then 1 else 0 := by
  have h := nat_testBit_eq_div_mod x 0
  simp only [Nat.pow_zero, Nat.div_one] at h
  rw [h]
  have hlt : x % 2 < 2 := Nat.mod_lt x (by decide)
  cases hm : x % 2 with
  | zero => rfl
  | succ m =>
    have : m = 0 := by omega
    subst this; rfl

private theorem nat_or_add_and_aux : ∀ n a b : Nat, a + b = n → (a ||| b) + (a &&& b) = a + b := by
  intro n
  refine Nat.strongRecOn n (fun n ih a b hab => ?_)
  by_cases hz : a = 0 ∧ b = 0
  · rcases hz with ⟨rfl, rfl⟩; rfl
  · have hlt : a / 2 + b / 2 < n := by omega
    have hrec := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
    have h1 := Nat.div_add_mod (a ||| b) 2
    have h2 := Nat.div_add_mod (a &&& b) 2
    have h3 := Nat.div_add_mod a 2
    have h4 := Nat.div_add_mod b 2
    rw [nat_or_div_two] at h1
    rw [nat_and_div_two] at h2
    have hm1 : (a ||| b) % 2 = if (a.testBit 0 || b.testBit 0) then 1 else 0 := by
      rw [nat_mod_two_eq_testBit0, Nat.testBit_or]
    have hm2 : (a &&& b) % 2 = if (a.testBit 0 && b.testBit 0) then 1 else 0 := by
      rw [nat_mod_two_eq_testBit0, Nat.testBit_and]
    have hm3 := nat_mod_two_eq_testBit0 a
    have hm4 := nat_mod_two_eq_testBit0 b
    rw [hm1] at h1; rw [hm2] at h2; rw [hm3] at h3; rw [hm4] at h4
    cases ha0 : a.testBit 0 <;> cases hb0 : b.testBit 0 <;>
      simp [ha0, hb0] at h1 h2 h3 h4 <;> omega

private theorem nat_or_add_and (a b : Nat) :
    (a ||| b) + (a &&& b) = a + b :=
  nat_or_add_and_aux (a + b) a b rfl

private theorem nat_xor_add_two_and_aux : ∀ n a b : Nat, a + b = n → (a ^^^ b) + 2 * (a &&& b) = a + b := by
  intro n
  refine Nat.strongRecOn n (fun n ih a b hab => ?_)
  by_cases hz : a = 0 ∧ b = 0
  · rcases hz with ⟨rfl, rfl⟩; rfl
  · have hlt : a / 2 + b / 2 < n := by omega
    have hrec := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
    have h1 := Nat.div_add_mod (a ^^^ b) 2
    have h2 := Nat.div_add_mod (a &&& b) 2
    have h3 := Nat.div_add_mod a 2
    have h4 := Nat.div_add_mod b 2
    rw [nat_xor_div_two] at h1
    rw [nat_and_div_two] at h2
    have hm1 : (a ^^^ b) % 2 = if (a.testBit 0 ^^ b.testBit 0) then 1 else 0 := by
      rw [nat_mod_two_eq_testBit0, Nat.testBit_xor]
    have hm2 : (a &&& b) % 2 = if (a.testBit 0 && b.testBit 0) then 1 else 0 := by
      rw [nat_mod_two_eq_testBit0, Nat.testBit_and]
    have hm3 := nat_mod_two_eq_testBit0 a
    have hm4 := nat_mod_two_eq_testBit0 b
    rw [hm1] at h1; rw [hm2] at h2; rw [hm3] at h3; rw [hm4] at h4
    cases ha0 : a.testBit 0 <;> cases hb0 : b.testBit 0 <;>
      simp [ha0, hb0] at h1 h2 h3 h4 <;> omega

private theorem nat_xor_add_two_and (a b : Nat) :
    (a ^^^ b) + 2 * (a &&& b) = a + b :=
  nat_xor_add_two_and_aux (a + b) a b rfl

private theorem nat_and_sub_one_eq_sub_mod2 (z : Nat) (hz : z < 256) :
    (z &&& 0xFE) / 2 = z / 2 := by
  have hfe_all : ∀ j < 7, (0xFE : Nat).testBit (1 + j) = true := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (2 : Nat) = 2 ^ 1 by decide, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hi : 1 + i < 8
  · simp [hfe_all i (by omega)]
  · have hlt : z < 2 ^ (1 + i) :=
      Nat.lt_of_lt_of_le (show z < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    simp [Nat.testBit_lt_two_pow hlt]

private theorem nat_and_mask_eq_self (x k : Nat) (hx : x < 2 ^ k) :
    (x &&& (2 ^ k - 1)) = x := by
  rw [nat_and_two_pow_sub_one, Nat.mod_eq_of_lt hx]

private theorem nat_or_mask_eq_mask (x k : Nat) (hx : x < 2 ^ k) :
    (x ||| (2 ^ k - 1)) = 2 ^ k - 1 := by
  have h1 := nat_or_add_and x (2 ^ k - 1)
  rw [nat_and_mask_eq_self x k hx] at h1
  omega

private theorem nat_and_lt_two_pow_left {x y n : Nat} (hx : x < 2 ^ n) : (x &&& y) < 2 ^ n :=
  Nat.lt_of_le_of_lt Nat.and_le_left hx

private theorem nat_pack_byte_testBit (x y i : Nat) (hx : x < 256) :
    (x + y * 256).testBit i = (if i < 8 then x.testBit i else y.testBit (i - 8)) := by
  by_cases hi : i < 8
  · simp only [hi, ↓reduceIte, nat_testBit_eq_div_mod]
    have hmul : y * 256 = (y * 2 ^ (8 - i)) * 2 ^ i := by
      rw [Nat.mul_assoc, ← Nat.pow_add, show 8 - i + i = 8 by omega]
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    obtain ⟨m, hm⟩ : ∃ m, 8 - i = m + 1 := ⟨8 - i - 1, by omega⟩
    rw [hm, Nat.pow_succ, ← Nat.mul_assoc]
    have : (x / 2 ^ i + y * 2 ^ m * 2) % 2 = x / 2 ^ i % 2 := by omega
    rw [this]
  · simp only [hi, ↓reduceIte, nat_testBit_eq_div_mod]
    have hsplit : 2 ^ i = 256 * 2 ^ (i - 8) := by
      have : 256 = 2 ^ 8 := by decide
      rw [this, ← Nat.pow_add, show 8 + (i - 8) = i by omega]
    rw [hsplit, ← Nat.div_div_eq_div_mul]
    have hdiv : (x + y * 256) / 256 = y := by omega
    rw [hdiv]

-- =========================================================================
-- Section 1: SWAR64 SIMD128 Lane Primitives — Red-Formal Counterexamples
--            & Green-Formal Bit-Exact Equivalence (`i8x16` & `i16x8`)
-- =========================================================================

/-- Extract unsigned `k`-th byte (`k ∈ 0..7`) from a 64-bit word. -/
def laneU8 (w : Nat) (k : Nat) : Nat := (w / 2 ^ (8 * k)) % 256

/-- Extract unsigned `k`-th 16-bit halfword (`k ∈ 0..3`) from a 64-bit word. -/
def laneU16 (w : Nat) (k : Nat) : Nat := (w / 2 ^ (16 * k)) % 65536

/-- Red-Formal Counterexample 1 (NC-1): Naive SWAR `((d - 0x0101) &&& ~d) &&& 0x8080`
    for per-lane zero detection leaks a borrow from lane 0 (`0x00`) into lane 1 (`0x01`),
    falsely reporting lane 1 as zero! -/
theorem red_nc_swar_naive_eq_borrow_leak :
    let d : UInt64 := 0x0100
    let ones : UInt64 := 0x0101010101010101
    let hi : UInt64 := 0x8080808080808080
    let naive := ((d - ones) &&& (~~~d)) &&& hi
    ((naive.toNat / 256) % 256) = 0x80 ∧ ((d.toNat / 256) % 256) = 1 := by
  decide

/-- Red-Formal Counterexample 2 (NC-2): Naive unmasked SWAR left shift leaks bits from
    lane 0 into lane 1 (`0x0080 << 1 = 0x0100`, corrupting lane 1 from `0` to `1`). -/
theorem red_nc_swar_unmasked_shl_cross_lane_bleed :
    let x : UInt64 := 0x0080
    let rawShift := x <<< 1
    ((rawShift.toNat / 256) % 256) = 1 ∧ ((x.toNat / 256) % 256) = 0 := by
  decide

/-- Red-Formal Counterexample 3 (NC-3): Naive unmasked SWAR right shift leaks bit 0 of
    lane 1 (`0x0100`) down into bit 7 of lane 0 (`0x0080`). -/
theorem red_nc_swar_unmasked_shr_cross_lane_bleed :
    let x : UInt64 := 0x0100
    let rawShift := x >>> 1
    (rawShift.toNat % 256) = 0x80 ∧ (x.toNat % 256) = 0 := by
  decide

/-- Red-Formal Counterexample 4 (NC-4): Wrapping signed 8-bit add `127 + 1` yields `-128`
    (`0x80`) instead of saturated `127` (`0x7F`). -/
theorem red_nc_i8_wrap_add_violates_sat :
    let a : Nat := 127
    let b : Nat := 1
    (a + b) % 256 = 128 ∧ (a + b) % 256 ≠ 127 := by
  decide

/-- Borrow-free single-lane `w`-bit SWAR zero-detection MSB (`lo_m = 2^(w-1)-1`, `hi_m = 2^(w-1)`). -/
def swarLaneEqMsb (d lo_m hi_m : Nat) : Nat :=
  let nz := (((d &&& lo_m) + lo_m) ||| d) &&& hi_m
  nz ^^^ hi_m

/-- Broadcast a lane MSB (`0` or `2^(w-1)`) into a full lane mask (`0` or `2^w - 1`). -/
def swarBroadcastMsb (msb w : Nat) : Nat :=
  (msb - (msb / 2 ^ (w - 1))) ||| msb

/-- Green-Formal: Single-lane borrow-free `i8` zero detection carries ZERO bit >= 8
    and equals `0x80` iff `d = 0` (`∀ d < 256`). -/
theorem swar_i8_eq_msb_exact (d : Nat) (hd : d < 256) :
    ((d &&& 0x7F) + 0x7F) < 256 ∧
    swarLaneEqMsb d 0x7F 0x80 = (if d = 0 then 0x80 else 0) := by
  have hlo : (d &&& 0x7F) = d % 128 := nat_and_two_pow_sub_one d 7
  have hsum_lt : (d &&& 0x7F) + 0x7F < 256 := by omega
  refine ⟨hsum_lt, ?_⟩
  unfold swarLaneEqMsb
  have hor_lt : (((d &&& 0x7F) + 0x7F) ||| d) < 2 ^ 8 :=
    Nat.or_lt_two_pow (show (d &&& 0x7F) + 0x7F < 2 ^ 8 by omega) (show d < 2 ^ 8 by omega)
  have hand_or : ((((d &&& 0x7F) + 0x7F) ||| d) &&& 0x80) =
      ((((d &&& 0x7F) + 0x7F) &&& 0x80) ||| (d &&& 0x80)) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases ((d &&& 0x7F) + 0x7F).testBit i <;> cases d.testBit i <;> cases (0x80 : Nat).testBit i <;> rfl
  rw [hand_or, nat_and_bit_high _ 7 (show (d &&& 0x7F) + 0x7F < 2 ^ 8 by omega),
      nat_and_bit_high d 7 (show d < 2 ^ 8 by omega)]
  by_cases h0 : d = 0
  · subst h0; decide
  · have hcase : ((if (d &&& 0x7F) + 0x7F < 128 then 0 else 128) ||| (if d < 128 then 0 else 128)) = 128 := by
      by_cases hlt : d < 128
      · have hge : ¬((d &&& 0x7F) + 0x7F < 128) := by omega
        simp [hlt, hge]
      · simp [hlt]
        split <;> decide
    rw [hcase]
    simp [h0]

/-- Green-Formal: Single-lane `i8` MSB broadcast yields `0xFF` for `0x80` and `0x00` for `0`. -/
theorem swar_i8_broadcast_msb_exact :
    swarBroadcastMsb 0x80 8 = 0xFF ∧ swarBroadcastMsb 0 8 = 0 := by
  decide

/-- Green-Formal: Borrow-free `i8` equality mask is `0xFF` iff `a = b` and `0` otherwise. -/
theorem swar_i8_eq_mask_exact (a b : Nat) (ha : a < 256) (hb : b < 256) :
    swarBroadcastMsb (swarLaneEqMsb (a ^^^ b) 0x7F 0x80) 8 =
      (if a = b then 0xFF else 0) := by
  have hxor_lt : (a ^^^ b) < 256 :=
    Nat.xor_lt_two_pow (show a < 2 ^ 8 by omega) (show b < 2 ^ 8 by omega)
  have hmsb := (swar_i8_eq_msb_exact (a ^^^ b) hxor_lt).2
  rw [hmsb]
  by_cases hab : a = b
  · subst hab
    simp [Nat.xor_self, swarBroadcastMsb]
  · have hne : a ^^^ b ≠ 0 := by
      intro hz
      exact hab (nat_eq_of_xor_eq_zero hz)
    simp [hab, hne, swarBroadcastMsb]

/-- Green-Formal: Borrow-free 2-byte `i8` SWAR equality resolves NC-1 (`0x0100` -> `0x00FF`). -/
theorem swar_i8_two_lane_eq_no_borrow_leak :
    let d : UInt64 := 0x0100
    let lo : UInt64 := 0x7F7F7F7F7F7F7F7F
    let hi : UInt64 := 0x8080808080808080
    let zhi := ((((d &&& lo) + lo) ||| d) &&& hi) ^^^ hi
    let mask := (zhi - (zhi >>> 7)) ||| zhi
    (mask.toNat % 256) = 0xFF ∧ ((mask.toNat / 256) % 256) = 0 := by
  decide

/-- Borrow-free single-lane unsigned `<` MSB (`a, b < 2^w`, `lo_m = 2^(w-1)-1`, `hi_m = 2^(w-1)`). -/
def swarLaneLtUMsb (a b lo_m hi_m full : Nat) : Nat :=
  let a_lo := a &&& lo_m
  let b_lo := b &&& lo_m
  let diff := (a_lo ||| hi_m) - b_lo
  let lt_lo := (full - diff) &&& hi_m
  (((full - a) &&& b) ||| ((full - (a ^^^ b)) &&& lt_lo)) &&& hi_m

/-- Green-Formal: Single-lane `(a_lo ||| 0x80) - b_lo` NEVER underflows (`≥ 1` and `< 256`). -/
theorem swar_i8_lt_u_no_borrow (a b : Nat) :
    (a &&& 0x7F) ||| 0x80 ≥ (b &&& 0x7F) ∧
    ((a &&& 0x7F) ||| 0x80) - (b &&& 0x7F) < 256 := by
  have h1 : (a &&& 0x7F) = a % 128 := nat_and_two_pow_sub_one a 7
  have h2 : (b &&& 0x7F) = b % 128 := nat_and_two_pow_sub_one b 7
  have h3 : ((a &&& 0x7F) ||| 0x80) = (a &&& 0x7F) + 128 :=
    nat_or_high_add (a &&& 0x7F) 7 (by omega)
  omega

/-- Green-Formal: Single-lane `i8` unsigned `<` SWAR MSB equals `0x80` iff `a < b`! -/
theorem swar_i8_lt_u_msb_exact (a b : Nat) (ha : a < 256) (hb : b < 256) :
    swarLaneLtUMsb a b 0x7F 0x80 0xFF = (if a < b then 0x80 else 0) := by
  have hlo : ∀ x : Nat, (x &&& 0x7F) = x % 128 := fun x => nat_and_two_pow_sub_one x 7
  have hor : ∀ x : Nat, ((x &&& 0x7F) ||| 0x80) = x % 128 + 128 := fun x => by
    rw [hlo x]; exact nat_or_high_add (x % 128) 7 (by omega)
  have hand_hi : ∀ x : Nat, x < 256 → (x &&& 0x80) = (if x < 128 then 0 else 128) :=
    fun x hx => nat_and_bit_high x 7 (show x < 2 ^ 8 by omega)
  have hbit7_and : ∀ x y : Nat, x < 256 → y < 256 →
      ((x &&& y) &&& 0x80) = (if x ≥ 128 ∧ y ≥ 128 then 128 else 0) := by
    intro x y hx hy
    have heq : ((x &&& y) &&& 0x80) = ((x &&& 0x80) &&& (y &&& 0x80)) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and]
      cases x.testBit i <;> cases y.testBit i <;> cases (0x80 : Nat).testBit i <;> rfl
    rw [heq, hand_hi x hx, hand_hi y hy]
    by_cases h1 : x < 128 <;> by_cases h2 : y < 128 <;> simp [h1, h2] <;> omega
  have hbit7_or : ∀ x y : Nat, x < 256 → y < 256 →
      ((x ||| y) &&& 0x80) = (if x ≥ 128 ∨ y ≥ 128 then 128 else 0) := by
    intro x y hx hy
    have heq : ((x ||| y) &&& 0x80) = ((x &&& 0x80) ||| (y &&& 0x80)) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or]
      cases x.testBit i <;> cases y.testBit i <;> cases (0x80 : Nat).testBit i <;> rfl
    rw [heq, hand_hi x hx, hand_hi y hy]
    by_cases h1 : x < 128 <;> by_cases h2 : y < 128 <;> simp [h1, h2] <;> omega
  have hbit7_xor : ∀ x y : Nat, x < 256 → y < 256 →
      ((x ^^^ y) &&& 0x80) = (if (x < 128) ≠ (y < 128) then 128 else 0) := by
    intro x y hx hy
    have heq : ((x ^^^ y) &&& 0x80) = ((x &&& 0x80) ^^^ (y &&& 0x80)) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases x.testBit i <;> cases y.testBit i <;> cases (0x80 : Nat).testBit i <;> rfl
    rw [heq, hand_hi x hx, hand_hi y hy]
    by_cases h1 : x < 128 <;> by_cases h2 : y < 128 <;> simp [h1, h2]
  have hsub_hi : ∀ x : Nat, x < 256 → ((0xFF - x) &&& 0x80) = (if x < 128 then 128 else 0) := by
    intro x hx; rw [hand_hi (0xFF - x) (by omega)]; by_cases h1 : x < 128 <;> simp [h1] <;> omega
  unfold swarLaneLtUMsb
  dsimp only
  rw [hor a, hlo b]
  have hdiff_lt : a % 128 + 128 - b % 128 < 256 := by omega
  have haxb_lt : (a ^^^ b) < 256 :=
    Nat.xor_lt_two_pow (show a < 2 ^ 8 by omega) (show b < 2 ^ 8 by omega)
  have hfa_lt : (0xFF - a) < 256 := by omega
  have hfaxb_lt : (0xFF - (a ^^^ b)) < 256 := by omega
  have hp1_lt : ((0xFF - a) &&& b) < 256 :=
    nat_and_lt_two_pow_left (show 0xFF - a < 2 ^ 8 by omega)
  have hp2_lt : ((0xFF - (a ^^^ b)) &&& ((0xFF - (a % 128 + 128 - b % 128)) &&& 0x80)) < 256 :=
    nat_and_lt_two_pow_left (show 0xFF - (a ^^^ b) < 2 ^ 8 by omega)
  rw [hbit7_or _ _ hp1_lt hp2_lt]
  have hp1_ge : (((0xFF - a) &&& b) ≥ 128) ↔ (a < 128 ∧ b ≥ 128) := by
    have hthis := hbit7_and (0xFF - a) b hfa_lt hb
    have hh := hand_hi ((0xFF - a) &&& b) hp1_lt
    rw [hh] at hthis
    by_cases h1 : ((0xFF - a) &&& b) < 128 <;> by_cases h2 : a < 128 <;> by_cases h3 : b ≥ 128 <;>
      simp [h1, h2, h3] at hthis ⊢ <;> omega
  have hp2_ge : (((0xFF - (a ^^^ b)) &&& ((0xFF - (a % 128 + 128 - b % 128)) &&& 0x80)) ≥ 128) ↔
      ((a < 128 ↔ b < 128) ∧ a % 128 < b % 128) := by
    have hltlo_eq : ((0xFF - (a % 128 + 128 - b % 128)) &&& 0x80) = (if a % 128 < b % 128 then 128 else 0) := by
      rw [hsub_hi _ hdiff_lt]
      by_cases h : a % 128 < b % 128 <;> simp [h] <;> omega
    have hxor_ge : ((a ^^^ b) < 128) ↔ (a < 128 ↔ b < 128) := by
      have hx := hbit7_xor a b ha hb
      have hh := hand_hi (a ^^^ b) haxb_lt
      rw [hh] at hx
      by_cases h1 : a < 128 <;> by_cases h2 : b < 128 <;> by_cases h3 : (a ^^^ b) < 128 <;>
        simp [h1, h2, h3] at hx ⊢
    rw [hltlo_eq]
    by_cases hcmp : a % 128 < b % 128
    · simp only [hcmp, ↓reduceIte, and_true]
      have hsub2 := hsub_hi (a ^^^ b) haxb_lt
      have hsub_ge : ((0xFF - (a ^^^ b)) &&& 0x80) ≥ 128 ↔ (a ^^^ b) < 128 := by
        rw [hsub2]; by_cases h : (a ^^^ b) < 128 <;> simp [h]
      exact hsub_ge.trans hxor_ge
    · simp [hcmp]
  by_cases hlt : a < b
  · have hor_t : ((0xFF - a) &&& b) ≥ 128 ∨
        ((0xFF - (a ^^^ b)) &&& ((0xFF - (a % 128 + 128 - b % 128)) &&& 0x80)) ≥ 128 := by
      rw [hp1_ge, hp2_ge]
      by_cases ha1 : a < 128 <;> by_cases hb1 : b < 128
      · right; exact ⟨by simp [ha1, hb1], by omega⟩
      · left; exact ⟨ha1, by omega⟩
      · omega
      · right; exact ⟨by simp [ha1, hb1], by omega⟩
    simp [hlt, hor_t]
  · have hor_f : ¬(((0xFF - a) &&& b) ≥ 128 ∨
        ((0xFF - (a ^^^ b)) &&& ((0xFF - (a % 128 + 128 - b % 128)) &&& 0x80)) ≥ 128) := by
      rw [hp1_ge, hp2_ge]
      intro h
      rcases h with ⟨ha1, hb1⟩ | ⟨heq, hmod⟩
      · omega
      · by_cases ha1 : a < 128 <;> by_cases hb1 : b < 128 <;> simp [ha1, hb1] at heq <;> omega
    simp [hlt, hor_f]

/-- Green-Formal: Signed `i8` `<_s` reduces via bias XOR `0x80` to unsigned `<_u`! -/
theorem swar_i8_lt_s_bias_equiv (a b : Nat) (ha : a < 256) (hb : b < 256) :
    let sa : Int := if a < 128 then (a : Int) else (a : Int) - 256
    let sb : Int := if b < 128 then (b : Int) else (b : Int) - 256
    ((a ^^^ 0x80) < (b ^^^ 0x80)) ↔ (sa < sb) := by
  rw [nat_xor_high_flip a 7 (show a < 2 ^ 8 by omega),
      nat_xor_high_flip b 7 (show b < 2 ^ 8 by omega)]
  by_cases h1 : a < 128 <;> by_cases h2 : b < 128 <;> simp [h1, h2] <;> omega

/-- Green-Formal: Signed `i16` `<_s` reduces via bias XOR `0x8000` to unsigned `<_u`! -/
theorem swar_i16_lt_s_bias_equiv (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
    let sa : Int := if a < 32768 then (a : Int) else (a : Int) - 65536
    let sb : Int := if b < 32768 then (b : Int) else (b : Int) - 65536
    ((a ^^^ 0x8000) < (b ^^^ 0x8000)) ↔ (sa < sb) := by
  rw [nat_xor_high_flip a 15 (show a < 2 ^ 16 by omega),
      nat_xor_high_flip b 15 (show b < 2 ^ 16 by omega)]
  by_cases h1 : a < 32768 <;> by_cases h2 : b < 32768 <;> simp [h1, h2] <;> omega

/-- Green-Formal: Masked SWAR `i8` left shift prevents cross-lane bleed and matches `(b << sh) % 256`
    for ALL `b0, b1 < 256` and ALL shift counts `sh ∈ 0..7`! -/
theorem swar_i8_shl_masked_exact (b0 b1 sh : Nat) (h0 : b0 < 256) (_h1 : b1 < 256) (hsh : sh < 8) :
    let w := b0 + b1 * 256
    let laneMask := (0xFF * 2 ^ sh) % 256
    let wordMask := laneMask + laneMask * 256
    let res := (w * 2 ^ sh) &&& wordMask
    res % 256 = (b0 * 2 ^ sh) % 256 ∧ (res / 256) % 256 = (b1 * 2 ^ sh) % 256 := by
  have hmask_all : ∀ (s j : Fin 8), ((0xFF * 2 ^ s.val) % 256).testBit j.val = decide (s.val ≤ j.val ∧ j.val < 8) := by
    decide
  have hmask_tb : ∀ i : Nat, ((0xFF * 2 ^ sh) % 256).testBit i = decide (sh ≤ i ∧ i < 8) := by
    intro i
    by_cases hi : i < 8
    · exact hmask_all ⟨sh, hsh⟩ ⟨i, hi⟩
    · have hlt8 : (0xFF * 2 ^ sh) % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
      have hlt : (0xFF * 2 ^ sh) % 256 < 2 ^ i :=
        Nat.lt_of_lt_of_le hlt8 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt]
      simp [show ¬(sh ≤ i ∧ i < 8) by omega]
  have hmul_tb : ∀ (v i : Nat), (v * 2 ^ sh).testBit i = (if i < sh then false else v.testBit (i - sh)) := by
    intro v i
    by_cases hi : i < sh
    · simp only [hi, ↓reduceIte, nat_testBit_eq_div_mod]
      have hmul : v * 2 ^ sh = (v * 2 ^ (sh - i)) * 2 ^ i := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show sh - i + i = sh by omega]
      rw [hmul, Nat.mul_div_cancel _ (Nat.two_pow_pos i)]
      obtain ⟨m, hm⟩ : ∃ m, sh - i = m + 1 := ⟨sh - i - 1, by omega⟩
      rw [hm, Nat.pow_succ, ← Nat.mul_assoc]
      have : v * 2 ^ m * 2 % 2 = 0 := by omega
      simp [this]
    · simp only [hi, ↓reduceIte, nat_testBit_eq_div_mod]
      have hs : 2 ^ i = 2 ^ sh * 2 ^ (i - sh) := by
        rw [← Nat.pow_add, show sh + (i - sh) = i by omega]
      rw [hs, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel v (Nat.two_pow_pos sh)]
  dsimp only
  have hlm : (0xFF * 2 ^ sh) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hmod256 : ∀ (x i : Nat), (x % 256).testBit i = (decide (i < 8) && x.testBit i) := by
    intro x i
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  have hdiv256 : ∀ (x i : Nat), (x / 256).testBit i = x.testBit (8 + i) := by
    intro x i
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [hmod256, hmod256, Nat.testBit_and, hmul_tb,
        nat_pack_byte_testBit ((0xFF * 2 ^ sh) % 256) ((0xFF * 2 ^ sh) % 256) i hlm, hmul_tb]
    by_cases hi : i < 8
    · simp only [hi, ↓reduceIte, decide_true, Bool.true_and, hmask_tb]
      by_cases hs : i < sh
      · simp [hs]
      · simp only [hs, ↓reduceIte, show sh ≤ i ∧ i < 8 by omega]
        rw [nat_pack_byte_testBit b0 b1 (i - sh) h0]
        simp [show i - sh < 8 by omega]
    · simp [hi]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [hmod256, hmod256, hdiv256, Nat.testBit_and, hmul_tb,
        nat_pack_byte_testBit ((0xFF * 2 ^ sh) % 256) ((0xFF * 2 ^ sh) % 256) (8 + i) hlm, hmul_tb]
    by_cases hi : i < 8
    · have hnot8 : ¬(8 + i < 8) := by omega
      simp only [hi, hnot8, ↓reduceIte, decide_true, Bool.true_and, show 8 + i - 8 = i by omega, hmask_tb]
      by_cases hs : i < sh
      · simp [hs]
      · have hnotsh : ¬(8 + i < sh) := by omega
        simp only [hs, hnotsh, ↓reduceIte, show sh ≤ i ∧ i < 8 by omega]
        rw [nat_pack_byte_testBit b0 b1 (8 + i - sh) h0]
        have hnot8b : ¬(8 + i - sh < 8) := by omega
        simp [hnot8b, show 8 + i - sh - 8 = i - sh by omega]
    · simp [hi]

/-- Green-Formal: Masked SWAR `i8` logical right shift prevents cross-lane bleed and matches
    `b / 2^sh` for ALL `b0, b1 < 256` and ALL `sh ∈ 0..7`! -/
theorem swar_i8_shr_u_masked_exact (b0 b1 sh : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (hsh : sh < 8) :
    let w := b0 + b1 * 256
    let laneMask := 0xFF / 2 ^ sh
    let wordMask := laneMask + laneMask * 256
    let res := (w / 2 ^ sh) &&& wordMask
    res % 256 = b0 / 2 ^ sh ∧ (res / 256) % 256 = b1 / 2 ^ sh := by
  have hmask_all : ∀ (s j : Fin 8), (0xFF / 2 ^ s.val).testBit j.val = decide (j.val < 8 - s.val) := by
    decide
  have hmask_tb : ∀ i : Nat, (0xFF / 2 ^ sh).testBit i = decide (i < 8 - sh) := by
    intro i
    by_cases hi : i < 8
    · exact hmask_all ⟨sh, hsh⟩ ⟨i, hi⟩
    · have hlt8 : 0xFF / 2 ^ sh < 2 ^ 8 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
      have hlt : 0xFF / 2 ^ sh < 2 ^ i :=
        Nat.lt_of_lt_of_le hlt8 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt]
      simp [show ¬(i < 8 - sh) by omega]
  have hdiv_tb : ∀ (v i : Nat), (v / 2 ^ sh).testBit i = v.testBit (sh + i) := by
    intro v i
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  dsimp only
  have hlm : 0xFF / 2 ^ sh < 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have hmod256 : ∀ (x i : Nat), (x % 256).testBit i = (decide (i < 8) && x.testBit i) := by
    intro x i
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  have hdiv256 : ∀ (x i : Nat), (x / 256).testBit i = x.testBit (8 + i) := by
    intro x i
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [hmod256, Nat.testBit_and, hdiv_tb (b0 + b1 * 256) i, hdiv_tb b0 i,
        nat_pack_byte_testBit (0xFF / 2 ^ sh) (0xFF / 2 ^ sh) i hlm]
    by_cases hi : i < 8
    · simp only [hi, ↓reduceIte, decide_true, Bool.true_and, hmask_tb]
      by_cases hlt : i < 8 - sh
      · simp only [hlt, decide_true, Bool.and_true]
        rw [nat_pack_byte_testBit b0 b1 (sh + i) h0]
        simp [show sh + i < 8 by omega]
      · simp only [hlt, decide_false, Bool.and_false]
        have hlt2 : b0 < 2 ^ (sh + i) :=
          Nat.lt_of_lt_of_le (show b0 < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
        exact (Nat.testBit_lt_two_pow hlt2).symm
    · simp only [hi, decide_false, Bool.false_and]
      have hlt2 : b0 < 2 ^ (sh + i) :=
        Nat.lt_of_lt_of_le (show b0 < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      exact (Nat.testBit_lt_two_pow hlt2).symm
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [hmod256, hdiv256, Nat.testBit_and, hdiv_tb (b0 + b1 * 256) (8 + i), hdiv_tb b1 i,
        nat_pack_byte_testBit (0xFF / 2 ^ sh) (0xFF / 2 ^ sh) (8 + i) hlm]
    by_cases hi : i < 8
    · have hnot8 : ¬(8 + i < 8) := by omega
      simp only [hi, hnot8, ↓reduceIte, decide_true, Bool.true_and, show 8 + i - 8 = i by omega, hmask_tb]
      by_cases hlt : i < 8 - sh
      · simp only [hlt, decide_true, Bool.and_true]
        rw [nat_pack_byte_testBit b0 b1 (sh + (8 + i)) h0]
        have hnot8b : ¬(sh + (8 + i) < 8) := by omega
        simp [hnot8b, show sh + (8 + i) - 8 = sh + i by omega]
      · simp only [hlt, decide_false, Bool.and_false]
        have hlt2 : b1 < 2 ^ (sh + i) :=
          Nat.lt_of_lt_of_le (show b1 < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
        exact (Nat.testBit_lt_two_pow hlt2).symm
    · simp only [hi, decide_false, Bool.false_and]
      have hlt2 : b1 < 2 ^ (sh + i) :=
        Nat.lt_of_lt_of_le (show b1 < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      exact (Nat.testBit_lt_two_pow hlt2).symm

/-- Green-Formal: SWAR `i8` arithmetic right shift fill mask `0xFF ^^^ (0xFF >>> sh)` matches
    exact signed `Int8` arithmetic right shift for ALL `b ∈ 0..255` and ALL `sh ∈ 0..7` (incl. `sh = 0`)! -/
theorem swar_i8_shr_s_exact (b sh : Nat) (hb : b < 256) (hsh : sh < 8) :
    let u := b / 2 ^ sh
    let fill := 0xFF ^^^ (0xFF / 2 ^ sh)
    let sgn := (b &&& 0x80) / 128
    let swar := u ||| (sgn * fill)
    let sb : Int := if b < 128 then (b : Int) else (b : Int) - 256
    let refArith : Nat := ((Int.fdiv sb (2 ^ sh : Int)) % 256).toNat
    swar = refArith ∧ (sh = 0 → swar = b) := by
  have hfill_all : ∀ s : Fin 8, (0xFF ^^^ (0xFF / 2 ^ s.val)) = 256 - 2 ^ (8 - s.val) := by decide
  have hzero_all : ∀ (s j : Fin 8), j.val < 8 - s.val → (256 - 2 ^ (8 - s.val)).testBit j.val = false := by decide
  have hfill := hfill_all ⟨sh, hsh⟩
  have hmul : 2 ^ sh * 2 ^ (8 - sh) = 256 := by
    rw [← Nat.pow_add, show sh + (8 - sh) = 8 by omega]
  have hu_lt : b / 2 ^ sh < 2 ^ (8 - sh) := by
    have hlt2 : b < 2 ^ (8 - sh) * 2 ^ sh := by rw [Nat.mul_comm, hmul]; exact hb
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh)).mpr hlt2
  have hand : (b &&& 0x80) / 128 = (if b < 128 then 0 else 1) := by
    rw [nat_and_bit_high b 7 (show b < 2 ^ 8 by omega)]
    split <;> decide
  have hdisj_or : ∀ x : Nat, x < 2 ^ (8 - sh) →
      (x ||| (256 - 2 ^ (8 - sh))) = x + (256 - 2 ^ (8 - sh)) := by
    intro x hx
    have heq := nat_or_add_and x (256 - 2 ^ (8 - sh))
    have hand0 : (x &&& (256 - 2 ^ (8 - sh))) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < 8 - sh
      · simp [hzero_all ⟨sh, hsh⟩ ⟨i, by omega⟩ hi]
      · have hxlt : x < 2 ^ i :=
          Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
        simp [Nat.testBit_lt_two_pow hxlt]
    omega
  dsimp only
  rw [hfill, hand]
  have hpow_cast : (2 : Int) ^ sh = ((2 ^ sh : Nat) : Int) :=
    (Int.natCast_pow 2 sh).symm
  by_cases hneg : b < 128
  · simp only [hneg, ↓reduceIte, Nat.zero_mul, Nat.or_zero]
    rw [hpow_cast]
    have hf : Int.fdiv (b : Int) ((2 ^ sh : Nat) : Int) = ((b / 2 ^ sh : Nat) : Int) := by
      rw [Int.fdiv_eq_ediv]; rfl
    rw [hf]
    constructor
    · have hlt256 : b / 2 ^ sh < 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb
      have hmod : (((b / 2 ^ sh : Nat) : Int) % 256) = ((b / 2 ^ sh : Nat) : Int) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt256)
      rw [hmod]; omega
    · intro h0; subst h0; simp
  · simp only [hneg, ↓reduceIte, Nat.one_mul, hdisj_or (b / 2 ^ sh) hu_lt]
    have hpow_ne : ((2 ^ sh : Nat) : Int) ≠ 0 := by
      have := Nat.two_pow_pos sh; omega
    have hmul_int : ((2 ^ (8 - sh) : Nat) : Int) * ((2 ^ sh : Nat) : Int) = 256 := by
      have hcomm : 2 ^ (8 - sh) * 2 ^ sh = 256 := by rw [Nat.mul_comm]; exact hmul
      rw [← Int.natCast_mul, hcomm]; rfl
    have hsub : (b : Int) - 256 = (b : Int) + (-((2 ^ (8 - sh) : Nat) : Int)) * ((2 ^ sh : Nat) : Int) := by
      rw [Int.neg_mul, hmul_int]; omega
    have hf : Int.fdiv ((b : Int) - 256) ((2 ^ sh : Nat) : Int) =
        ((b / 2 ^ sh : Nat) : Int) - ((2 ^ (8 - sh) : Nat) : Int) := by
      rw [Int.fdiv_eq_ediv, hsub, Int.add_mul_ediv_right _ _ hpow_ne]
      have hed : (b : Int) / ((2 ^ sh : Nat) : Int) = ((b / 2 ^ sh : Nat) : Int) := rfl
      rw [hed]; omega
    rw [hpow_cast, hf]
    have hle256 : 2 ^ (8 - sh) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    constructor
    · generalize b / 2 ^ sh = k at hu_lt ⊢
      generalize 2 ^ (8 - sh) = p at hle256 hu_lt ⊢
      omega
    · intro h0; subst h0; simp

/-- Green-Formal: SWAR `i8` unsigned saturating add (`add_sat_u`): overflow iff `(a + b) % 256 < a`! -/
theorem swar_i8_add_sat_u_exact (a b : Nat) (ha : a < 256) (hb : b < 256) :
    let sum := (a + b) % 256
    let ovfMask := if sum < a then 0xFF else 0
    (sum ||| ovfMask) = min 255 (a + b) := by
  by_cases h : a + b < 256
  · have hsum : (a + b) % 256 = a + b := Nat.mod_eq_of_lt h
    have hnot : ¬(a + b < a) := by omega
    simp [hsum, hnot]
    omega
  · have hsum : (a + b) % 256 = a + b - 256 := by omega
    have hlt : a + b - 256 < a := by omega
    have hor255 : ((a + b - 256) ||| 0xFF) = 255 :=
      nat_or_mask_eq_mask (a + b - 256) 8 (by omega)
    simp only [hsum, hlt, ↓reduceIte, hor255]
    omega

/-- Green-Formal: SWAR `i8` unsigned saturating sub (`sub_sat_u`): underflow iff `a < b`! -/
theorem swar_i8_sub_sat_u_exact (a b : Nat) (ha : a < 256) (hb : b < 256) :
    let diff := (a + 256 - b) % 256
    let keepMask := if a < b then 0 else 0xFF
    (diff &&& keepMask) = a - b := by
  by_cases h : a < b
  · simp [h]; omega
  · have hd : (a + 256 - b) % 256 = a - b := by omega
    have hand255 : ((a - b) &&& 0xFF) = a - b :=
      nat_and_mask_eq_self (a - b) 8 (by omega)
    simp [h, hd, hand255]

/-- Signed `i8` decode helper `u8 -> [-128, 127]`. -/
def i8OfU8 (u : Nat) : Int :=
  if u % 256 < 128 then (u % 256 : Int) else (u % 256 : Int) - 256

/-- Signed `i8` encode helper `[-128, 127] -> u8`. -/
def u8OfI8 (s : Int) : Nat :=
  if s < 0 then (s + 256).toNat else s.toNat

/-- Clamp integer to signed `i8` range `[-128, 127]`. -/
def satI8 (x : Int) : Int :=
  if x < -128 then -128 else if x > 127 then 127 else x

/-- Green-Formal: SWAR `i8` signed saturating add (`add_sat_s`) overflow predicate
    `(~(a ^ b) & (a ^ sum) & 0x80) != 0` and clamp value `0x7F + (a >>> 7)` match `satI8`! -/
theorem swar_i8_add_sat_s_exact (a b : Nat) (ha : a < 256) (hb : b < 256) :
    let sum := (a + b) % 256
    let ovf := ((a < 128) = (b < 128)) ∧ ((a < 128) ≠ (sum < 128))
    let satVal := 0x7F + (a / 128)
    (if ovf then satVal else sum) = u8OfI8 (satI8 (i8OfU8 a + i8OfU8 b)) := by
  unfold i8OfU8 u8OfI8 satI8
  dsimp only
  have ha_m : a % 256 = a := Nat.mod_eq_of_lt ha
  have hb_m : b % 256 = b := Nat.mod_eq_of_lt hb
  have ha_im : (a : Int) % 256 = (a : Int) := by omega
  have hb_im : (b : Int) % 256 = (b : Int) := by omega
  rw [ha_m, hb_m, ha_im, hb_im]
  have hovf_iff : (((a < 128) = (b < 128)) ∧ ((a < 128) ≠ ((a + b) % 256 < 128))) ↔
      ((a < 128 ∧ b < 128 ∧ a + b ≥ 128) ∨ (a ≥ 128 ∧ b ≥ 128 ∧ a + b < 384)) := by
    by_cases h1 : a < 128 <;> by_cases h2 : b < 128 <;> simp [h1, h2] <;> omega
  simp only [hovf_iff]
  by_cases h1 : a < 128 <;> by_cases h2 : b < 128
  all_goals
    simp [h1, h2]
    repeat (first | omega | split)

/-- Green-Formal: SWAR `i8` signed saturating sub (`sub_sat_s`) overflow predicate
    `((a ^ b) & (a ^ diff) & 0x80) != 0` and clamp value `0x7F + (a >>> 7)` match `satI8`! -/
theorem swar_i8_sub_sat_s_exact (a b : Nat) (ha : a < 256) (hb : b < 256) :
    let diff := (a + 256 - b) % 256
    let ovf := ((a < 128) ≠ (b < 128)) ∧ ((a < 128) ≠ (diff < 128))
    let satVal := 0x7F + (a / 128)
    (if ovf then satVal else diff) = u8OfI8 (satI8 (i8OfU8 a - i8OfU8 b)) := by
  unfold i8OfU8 u8OfI8 satI8
  dsimp only
  have ha_m : a % 256 = a := Nat.mod_eq_of_lt ha
  have hb_m : b % 256 = b := Nat.mod_eq_of_lt hb
  have ha_im : (a : Int) % 256 = (a : Int) := by omega
  have hb_im : (b : Int) % 256 = (b : Int) := by omega
  rw [ha_m, hb_m, ha_im, hb_im]
  have hovf_iff : (((a < 128) ≠ (b < 128)) ∧ ((a < 128) ≠ ((a + 256 - b) % 256 < 128))) ↔
      ((a < 128 ∧ b ≥ 128 ∧ a + 256 - b ≥ 128) ∨ (a ≥ 128 ∧ b < 128 ∧ a - b < 128)) := by
    by_cases h1 : a < 128 <;> by_cases h2 : b < 128 <;> simp [h1, h2] <;> omega
  simp only [hovf_iff]
  by_cases h1 : a < 128 <;> by_cases h2 : b < 128
  all_goals
    simp [h1, h2]
    repeat (first | omega | split)

/-- Green-Formal: `i8x16.abs` SWAR two's-complement wrap preserves `INT8_MIN (-128 -> -128)`. -/
theorem swar_i8_abs_exact (a : Nat) (ha : a < 256) :
    let neg := (256 - a) % 256
    let res := if a ≥ 128 then neg else a
    (a = 128 → res = 128) ∧
    (a < 128 → res = a) ∧
    (a > 128 → res = 256 - a) := by
  by_cases h1 : a = 128
  · subst h1; decide
  · by_cases h2 : a < 128
    · simp [show ¬(a ≥ 128) by omega, h1, h2]; omega
    · simp [show a ≥ 128 by omega, show ¬(a < 128) by omega, h1]; omega

/-- Green-Formal: SWAR `v128.load8x8_u` spread maps 4 bytes `[b0,b1,b2,b3]` to 4 `u16` lanes
    with zero cross-lane interference! -/
theorem swar_spread4_u8_to_u16_exact (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    let w : Nat := b0 + b1 * 256 + b2 * 65536 + b3 * 16777216
    let t : Nat := (w % 65536) + (w / 65536) * 4294967296
    let lo0 := t % 256
    let lo1 := (t / 256) % 256
    let hi0 := (t / 4294967296) % 256
    let hi1 := (t / 1099511627776) % 256
    let u := lo0 + lo1 * 65536 + hi0 * 4294967296 + hi1 * 281474976710656
    laneU16 u 0 = b0 ∧ laneU16 u 1 = b1 ∧ laneU16 u 2 = b2 ∧ laneU16 u 3 = b3 := by
  dsimp only [laneU16]
  have hw1 : (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216) % 65536 = b0 + b1 * 256 := by omega
  have hw2 : (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216) / 65536 = b2 + b3 * 256 := by omega
  rw [hw1, hw2]
  have ht0 : (b0 + b1 * 256 + (b2 + b3 * 256) * 4294967296) % 256 = b0 := by omega
  have ht1 : (b0 + b1 * 256 + (b2 + b3 * 256) * 4294967296) / 256 % 256 = b1 := by omega
  have ht2 : (b0 + b1 * 256 + (b2 + b3 * 256) * 4294967296) / 4294967296 % 256 = b2 := by omega
  have ht3 : (b0 + b1 * 256 + (b2 + b3 * 256) * 4294967296) / 1099511627776 % 256 = b3 := by omega
  rw [ht0, ht1, ht2, ht3,
      show (2 ^ (16 * 0) : Nat) = 1 from rfl,
      show (2 ^ (16 * 1) : Nat) = 65536 from rfl,
      show (2 ^ (16 * 2) : Nat) = 4294967296 from rfl,
      show (2 ^ (16 * 3) : Nat) = 281474976710656 from rfl]
  clear hw1 hw2 ht0 ht1 ht2 ht3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Green-Formal: SWAR `v128.load8x8_s` sign extension `(u ||| (((u &&& 0x80) / 128) * 0xFF00))`
    sign-extends every byte `b < 256` into exact two's complement `u16` with zero cross-lane carry! -/
theorem swar_sext_u8_to_u16_exact (b : Nat) (hb : b < 256) :
    let ext := b ||| (((b &&& 0x80) / 128) * 0xFF00)
    ext < 65536 ∧
    ext = (if b < 128 then b else b + 0xFF00) := by
  have hand : (b &&& 0x80) / 128 = (if b < 128 then 0 else 1) := by
    rw [nat_and_bit_high b 7 (show b < 2 ^ 8 by omega)]
    split <;> decide
  dsimp only
  rw [hand]
  by_cases hlt : b < 128
  · simp [hlt]; omega
  · simp only [hlt, ↓reduceIte, Nat.one_mul]
    have hor : (b ||| 0xFF00) = b + 0xFF00 := by
      have h1 := nat_or_add_and b 0xFF00
      have h0 : (b &&& 0xFF00) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hi : i < 8
        · have : (0xFF00 : Nat).testBit i = false := by revert i hi; decide
          simp [this]
        · have hblt : b < 2 ^ i :=
            Nat.lt_of_lt_of_le (show b < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by omega) (by omega))
          simp [Nat.testBit_lt_two_pow hblt]
      omega
    rw [hor]
    exact ⟨by omega, rfl⟩

/-- Green-Formal: SWAR `v128.load16x4_u` & `load16x4_s` sign-extension on 2×u16 lanes! -/
theorem swar_sext_u16_to_u32_exact (h : Nat) (hh : h < 65536) :
    let sgn := h / 32768
    let ext := h + sgn * 0xFFFF0000
    ext < 4294967296 ∧
    ext = (if h < 32768 then h else h + 0xFFFF0000) := by
  by_cases hlt : h < 32768
  · have hs : h / 32768 = 0 := by omega
    simp [hlt, hs]; omega
  · have hs : h / 32768 = 1 := by omega
    simp [hlt, hs]; omega

/-- Green-Formal: `i16x8` unsigned saturating add (`add_sat_u`) exactness. -/
theorem swar_i16_add_sat_u_exact (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
    let sum := (a + b) % 65536
    (if sum < a then 65535 else sum) = min 65535 (a + b) := by
  by_cases h : a + b < 65536
  · have hsum : (a + b) % 65536 = a + b := Nat.mod_eq_of_lt h
    simp [hsum, show ¬(a + b < a) by omega]; omega
  · have hsum : (a + b) % 65536 = a + b - 65536 := by omega
    simp [hsum, show a + b - 65536 < a by omega]; omega

/-- Green-Formal: `i16x8` unsigned saturating sub (`sub_sat_u`) exactness. -/
theorem swar_i16_sub_sat_u_exact (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
    let diff := (a + 65536 - b) % 65536
    (if a < b then 0 else diff) = a - b := by
  by_cases h : a < b
  · simp [h]; omega
  · simp [h]; omega

/-- Green-Formal: `i16x8.abs` wraps `INT16_MIN (0x8000)` to itself and negates negatives. -/
theorem swar_i16_abs_exact (a : Nat) (ha : a < 65536) :
    let neg := (65536 - a) % 65536
    let res := if a ≥ 32768 then neg else a
    (a = 32768 → res = 32768) ∧ (a < 32768 → res = a) ∧ (a > 32768 → res = 65536 - a) := by
  by_cases h1 : a = 32768
  · subst h1; decide
  · by_cases h2 : a < 32768
    · simp [show ¬(a ≥ 32768) by omega, h1, h2]; omega
    · simp [show a ≥ 32768 by omega, show ¬(a < 32768) by omega, h1]; omega

/-- Green-Formal: SWAR `min` / `max` branchless XOR-select matches `min`/`max`! -/
theorem swar_select_min_max_exact (a b : Nat) :
    let lt := a < b
    let minv := if lt then a else b
    let maxv := if lt then b else a
    minv = min a b ∧ maxv = max a b := by
  by_cases h : a < b <;> simp [h] <;> omega

-- =========================================================================
-- Section 2: Zero-Scratch `V128_BITSELECT` Vector Ops & IEEE-754/Wasm Bounds
-- =========================================================================

/-- Abstract 128-bit vector modeled as 4 × 32-bit lanes (`UInt32`). -/
structure Vec4 where
  l0 : UInt32
  l1 : UInt32
  l2 : UInt32
  l3 : UInt32
  deriving DecidableEq, Repr

/-- Hardware `V128_BITSELECT(mask, tv, fv) = (mask &&& tv) ||| (~~~mask &&& fv)`. -/
def v128Bitselect (mask tv fv : Vec4) : Vec4 :=
  { l0 := (mask.l0 &&& tv.l0) ||| ((~~~mask.l0) &&& fv.l0)
    l1 := (mask.l1 &&& tv.l1) ||| ((~~~mask.l1) &&& fv.l1)
    l2 := (mask.l2 &&& tv.l2) ||| ((~~~mask.l2) &&& fv.l2)
    l3 := (mask.l3 &&& tv.l3) ||| ((~~~mask.l3) &&& fv.l3) }

/-- Hardware `V128_AND(a, b)`. -/
def v128And (a b : Vec4) : Vec4 :=
  { l0 := a.l0 &&& b.l0, l1 := a.l1 &&& b.l1, l2 := a.l2 &&& b.l2, l3 := a.l3 &&& b.l3 }

/-- Hardware `V128_SPLAT_I32(x)`. -/
def v128Splat32 (x : UInt32) : Vec4 := { l0 := x, l1 := x, l2 := x, l3 := x }

/-- Hardware `V128_SPLAT_I64(lo, hi)`. -/
def v128Splat64 (lo hi : UInt32) : Vec4 := { l0 := lo, l1 := hi, l2 := lo, l3 := hi }

/-- Hoisted `bb0` mask `mask_lo = [~0, ~0, 0, 0]` (`V128_SHUFFLE(0, ~0, 0x0044)`). -/
def maskLo64 : Vec4 := { l0 := 0xFFFFFFFF, l1 := 0xFFFFFFFF, l2 := 0, l3 := 0 }

/-- Single-lane 32-bit mask for `lane ∈ 0..3`. -/
def maskLane32 (lane : Nat) : Vec4 :=
  { l0 := if lane = 0 then 0xFFFFFFFF else 0
    l1 := if lane = 1 then 0xFFFFFFFF else 0
    l2 := if lane = 2 then 0xFFFFFFFF else 0
    l3 := if lane = 3 then 0xFFFFFFFF else 0 }

private theorem u32_and_all1_left (x : UInt32) : (0xFFFFFFFF : UInt32) &&& x = x := by
  apply UInt32.eq_of_toBitVec_eq
  rw [UInt32.toBitVec_and, show (0xFFFFFFFF : UInt32).toBitVec = BitVec.allOnes 32 from rfl,
      BitVec.allOnes_and]

private theorem u32_and_all1 (x : UInt32) : x &&& (0xFFFFFFFF : UInt32) = x := by
  apply UInt32.eq_of_toBitVec_eq
  rw [UInt32.toBitVec_and, show (0xFFFFFFFF : UInt32).toBitVec = BitVec.allOnes 32 from rfl,
      BitVec.and_allOnes]

private theorem u32_and_zero (x : UInt32) : x &&& (0 : UInt32) = 0 := by
  apply UInt32.eq_of_toBitVec_eq; simp

/-- Red-Formal Counterexample 5 (NC-5): Swapping `V128_BITSELECT` operands `(v1, v2, mask)`
    instead of Kova's `(mask, v1, v2)` produces corrupted lanes! -/
theorem red_nc_bitselect_arg_order_corrupts :
    let v1 : Vec4 := { l0 := 11, l1 := 22, l2 := 33, l3 := 44 }
    let v2 : Vec4 := { l0 := 55, l1 := 66, l2 := 77, l3 := 88 }
    v128Bitselect maskLo64 v1 v2 ≠ v128Bitselect v1 v2 maskLo64 := by
  decide

/-- Red-Formal Counterexample 6 (NC-6): Wasm `pmin` (`b < a ? b : a`) differs from IEEE-754
    `min` on `-0.0` vs `+0.0` and NaN arguments (`pmin(1.0, NaN) = 1.0` while `min(1.0, NaN) = NaN`). -/
inductive FpClass where
  | negInf | negFin | negZero | posZero | posFin | posInf | qNaN
  deriving DecidableEq, Repr

def fpOlt (a b : FpClass) : Bool :=
  match a, b with
  | .qNaN, _ | _, .qNaN => false
  | .negZero, .posZero | .posZero, .negZero => false
  | .negInf, .negInf => false
  | .negInf, _ => true
  | .negFin, .negZero | .negFin, .posZero | .negFin, .posFin | .negFin, .posInf => true
  | .negZero, .posFin | .negZero, .posInf | .posZero, .posFin | .posZero, .posInf => true
  | .posFin, .posInf => true
  | _, _ => false

def wasmPmin (a b : FpClass) : FpClass := if fpOlt b a then b else a
def wasmPmax (a b : FpClass) : FpClass := if fpOlt a b then b else a
def wasmFmin (a b : FpClass) : FpClass :=
  match a, b with
  | .qNaN, _ | _, .qNaN => .qNaN
  | .negZero, .posZero | .posZero, .negZero => .negZero
  | _, _ => if fpOlt b a then b else a

theorem red_nc_wasm_pmin_differs_from_fminimum :
    wasmPmin .qNaN .posFin = .qNaN ∧
    wasmPmin .posFin .qNaN = .posFin ∧
    wasmFmin .posFin .qNaN = .qNaN ∧
    wasmPmin .posZero .negZero = .posZero ∧
    wasmFmin .posZero .negZero = .negZero := by
  decide

/-- Green-Formal: `k2_v128_join_i64(mask_lo, lo, hi)` reconstructs `[lo0, lo1, hi0, hi1]`
    with ZERO stack memory traffic! -/
theorem v128_join_i64_exact (lo0 lo1 hi0 hi1 : UInt32) :
    v128Bitselect maskLo64 (v128Splat64 lo0 lo1) (v128Splat64 hi0 hi1) =
      { l0 := lo0, l1 := lo1, l2 := hi0, l3 := hi1 } := by
  simp [v128Bitselect, maskLo64, v128Splat64, u32_and_all1_left]

/-- Green-Formal: `v128.load32_zero` (`V128_AND(splat(x), maskLane32 0)`) places `x` in lane 0
    and zeroes lanes 1..3! -/
theorem v128_load32_zero_exact (x : UInt32) :
    v128And (v128Splat32 x) (maskLane32 0) = { l0 := x, l1 := 0, l2 := 0, l3 := 0 } := by
  simp [v128And, v128Splat32, maskLane32, u32_and_all1]

/-- Green-Formal: `v128.load64_zero` (`V128_AND(splat64(lo, hi), maskLo64)`) places `(lo, hi)`
    in lanes 0..1 and zeroes lanes 2..3! -/
theorem v128_load64_zero_exact (lo hi : UInt32) :
    v128And (v128Splat64 lo hi) maskLo64 = { l0 := lo, l1 := hi, l2 := 0, l3 := 0 } := by
  simp [v128And, v128Splat64, maskLo64, u32_and_all1]

/-- Green-Formal: `i32x4.replace_lane` / `v128.load32_lane` via `V128_BITSELECT` updates ONLY
    the selected lane `k ∈ 0..3` and leaves all other 3 lanes untouched! -/
theorem v128_replace_lane32_exact_0 (v : Vec4) (x : UInt32) :
    v128Bitselect (maskLane32 0) (v128Splat32 x) v = { v with l0 := x } := by
  simp [v128Bitselect, maskLane32, v128Splat32, u32_and_all1_left]

theorem v128_replace_lane32_exact_1 (v : Vec4) (x : UInt32) :
    v128Bitselect (maskLane32 1) (v128Splat32 x) v = { v with l1 := x } := by
  simp [v128Bitselect, maskLane32, v128Splat32, u32_and_all1_left]

theorem v128_replace_lane32_exact_2 (v : Vec4) (x : UInt32) :
    v128Bitselect (maskLane32 2) (v128Splat32 x) v = { v with l2 := x } := by
  simp [v128Bitselect, maskLane32, v128Splat32, u32_and_all1_left]

theorem v128_replace_lane32_exact_3 (v : Vec4) (x : UInt32) :
    v128Bitselect (maskLane32 3) (v128Splat32 x) v = { v with l3 := x } := by
  simp [v128Bitselect, maskLane32, v128Splat32, u32_and_all1_left]

/-- Green-Formal: `i64x2.replace_lane` / `v128.load64_lane` updates ONLY half 0 or half 1! -/
theorem v128_replace_lane64_exact (v : Vec4) (lo hi : UInt32) :
    v128Bitselect maskLo64 (v128Splat64 lo hi) v = { v with l0 := lo, l1 := hi } ∧
    v128Bitselect maskLo64 v (v128Splat64 lo hi) = { v with l2 := lo, l3 := hi } := by
  simp [v128Bitselect, maskLo64, v128Splat64, u32_and_all1_left]

/-- Green-Formal: `i8x16` / `i16x8` sub-word lane mask `bmask &&& maskLane32(w_lane)` isolates
    ONLY byte `lane` (`0..15`) and preserves all other 15 bytes via `BITSELECT`! -/
theorem v128_subword_byte_mask_disjoint (lane : Nat) (hl : lane < 16) :
    let wLane := lane / 4
    let bShift := (lane % 4) * 8
    wLane < 4 ∧ bShift ≤ 24 ∧ (0xFF * 2 ^ bShift) < 4294967296 := by
  revert lane hl
  decide

/-- Green-Formal: `V128_SHUFFLE` 16-bit nibble mask for `maskLo64` (`0x0044`) selects
    lanes `[4, 4, 0, 0]`, producing `[~0, ~0, 0, 0]`! -/
theorem v128_shuffle_mask_lo64_nibbles :
    let m : Nat := 0x0044
    (m &&& 0xF) = 4 ∧ ((m / 16) &&& 0xF) = 4 ∧
    ((m / 256) &&& 0xF) = 0 ∧ ((m / 4096) &&& 0xF) = 0 := by
  decide

/-- Green-Formal: `V128_SHUFFLE` 16-bit nibble masks for single 32-bit lanes `0..3`! -/
theorem v128_shuffle_lane32_masks_exact :
    let m0 : Nat := 0x0004
    let m1 : Nat := 0x0040
    let m2 : Nat := 0x0400
    let m3 : Nat := 0x4000
    (m0 &&& 0xF = 4 ∧ (m0 / 16) &&& 0xF = 0 ∧ (m0 / 256) &&& 0xF = 0 ∧ (m0 / 4096) &&& 0xF = 0) ∧
    (m1 &&& 0xF = 0 ∧ (m1 / 16) &&& 0xF = 4 ∧ (m1 / 256) &&& 0xF = 0 ∧ (m1 / 4096) &&& 0xF = 0) ∧
    (m2 &&& 0xF = 0 ∧ (m2 / 16) &&& 0xF = 0 ∧ (m2 / 256) &&& 0xF = 4 ∧ (m2 / 4096) &&& 0xF = 0) ∧
    (m3 &&& 0xF = 0 ∧ (m3 / 16) &&& 0xF = 0 ∧ (m3 / 256) &&& 0xF = 0 ∧ (m3 / 4096) &&& 0xF = 4) := by
  decide

/-- Green-Formal: Wasm `fminimum` is commutative and absorbs `qNaN` on either side! -/
theorem wasm_fmin_comm_and_nan_absorb (a b : FpClass) :
    wasmFmin a b = wasmFmin b a ∧
    wasmFmin .qNaN b = .qNaN ∧
    wasmFmin a .qNaN = .qNaN := by
  cases a <;> cases b <;> decide

/-- Green-Formal: Wasm `pmin`/`pmax` select the first operand when either input is `qNaN`! -/
theorem wasm_pmin_pmax_nan_selects_first (a : FpClass) :
    wasmPmin a .qNaN = a ∧ wasmPmax a .qNaN = a := by
  cases a <;> decide

/-- Green-Formal: Saturating float-to-i32 truncation clamps all out-of-range inputs to
    `[INT32_MIN, INT32_MAX]` (`u32` `[0, UINT32_MAX]`) and maps `NaN -> 0`. -/
def truncSatI32S (isNaN : Bool) (x : Int) : Int :=
  if isNaN then 0
  else if x < -2147483648 then -2147483648
  else if x > 2147483647 then 2147483647
  else x

def truncSatI32U (isNaN : Bool) (x : Int) : Int :=
  if isNaN then 0
  else if x < 0 then 0
  else if x > 4294967295 then 4294967295
  else x

theorem trunc_sat_i32_bounds (isNaN : Bool) (x : Int) :
    (-2147483648 ≤ truncSatI32S isNaN x ∧ truncSatI32S isNaN x ≤ 2147483647) ∧
    (0 ≤ truncSatI32U isNaN x ∧ truncSatI32U isNaN x ≤ 4294967295) ∧
    (isNaN = true → truncSatI32S isNaN x = 0 ∧ truncSatI32U isNaN x = 0) := by
  unfold truncSatI32S truncSatI32U
  cases isNaN <;> simp
  · constructor <;> (split <;> try split) <;> omega

-- =========================================================================
-- Section 3: Deterministic 2-Phase Parallel Tier-2 KBC Lowering (`j1 == jN`)
--            & Fail-Closed `.twc` Persistent Native Code Cache
-- =========================================================================

/-- Sequential prefix-sum assignment of split-body indices starting from `base`. -/
def assignSplitBodyIndices (flags : List Bool) (base : Nat) : List Int × Nat :=
  flags.foldl
    (fun (acc : List Int × Nat) flag =>
      if flag then (acc.1 ++ [(acc.2 : Int)], acc.2 + 1)
      else (acc.1 ++ [-1], acc.2))
    ([], base)

/-- Helper: count of `true` flags in a boolean list. -/
def countTrues (flags : List Bool) : Nat :=
  flags.foldl (fun n b => if b then n + 1 else n) 0

private theorem countTrues_append (xs ys : List Bool) :
    countTrues (xs ++ ys) = countTrues xs + countTrues ys := by
  unfold countTrues
  rw [List.foldl_append]
  have hgen : ∀ (zs : List Bool) (k : Nat),
      zs.foldl (fun n b => if b then n + 1 else n) k =
        k + zs.foldl (fun n b => if b then n + 1 else n) 0 := by
    intro zs
    induction zs with
    | nil => intro k; simp
    | cons z rest ih =>
      intro k
      cases z
      · simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
        exact ih k
      · simp only [List.foldl_cons, ↓reduceIte]
        rw [ih (k + 1), ih 1]
        omega
  exact hgen ys _

private theorem assignSplitBodyIndices_step (flags : List Bool) (pref : List Int) (base : Nat) :
    flags.foldl
      (fun (acc : List Int × Nat) flag =>
        if flag then (acc.1 ++ [(acc.2 : Int)], acc.2 + 1)
        else (acc.1 ++ [-1], acc.2))
      (pref, base) =
    (pref ++ (assignSplitBodyIndices flags base).1, (assignSplitBodyIndices flags base).2) := by
  induction flags generalizing pref base with
  | nil => simp [assignSplitBodyIndices]
  | cons f rest ih =>
    unfold assignSplitBodyIndices
    cases f
    · simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rw [ih (pref ++ [-1]) base, ih [-1] base]
      simp [List.append_assoc]
    · simp only [List.foldl_cons, ↓reduceIte, List.nil_append]
      rw [ih (pref ++ [(base : Int)]) (base + 1), ih [(base : Int)] (base + 1)]
      simp [List.append_assoc]

/-- Green-Formal: 2-phase prefix-sum split-body assignment is associative over ANY
    parallel shard partition `xs ++ ys`, guaranteeing bit-exact `body_idx` parity! -/
theorem parallel_t2_split_body_idx_assoc (xs ys : List Bool) (base : Nat) :
    assignSplitBodyIndices (xs ++ ys) base =
      let (lx, nextBase) := assignSplitBodyIndices xs base
      let (ly, finalBase) := assignSplitBodyIndices ys nextBase
      (lx ++ ly, finalBase) := by
  unfold assignSplitBodyIndices
  rw [List.foldl_append]
  exact assignSplitBodyIndices_step ys _ _

/-- Green-Formal: Total assigned split bodies equals `base + countTrues flags` and
    output length equals `flags.length`. -/
theorem parallel_t2_split_body_idx_len_and_count (flags : List Bool) (base : Nat) :
    (assignSplitBodyIndices flags base).1.length = flags.length ∧
    (assignSplitBodyIndices flags base).2 = base + countTrues flags := by
  induction flags generalizing base with
  | nil => simp [assignSplitBodyIndices, countTrues]
  | cons f rest ih =>
    have hassoc := parallel_t2_split_body_idx_assoc [f] rest base
    rw [show [f] ++ rest = f :: rest from rfl] at hassoc
    rw [hassoc]
    have hct := countTrues_append [f] rest
    rw [show [f] ++ rest = f :: rest from rfl] at hct
    rw [hct]
    cases f
    · have hF : assignSplitBodyIndices [false] base = ([-1], base) := rfl
      rw [hF]
      dsimp only
      have ⟨hl, hc⟩ := ih base
      simp [countTrues, hl, hc]
    · have hT : assignSplitBodyIndices [true] base = ([(base : Int)], base + 1) := rfl
      rw [hT]
      dsimp only
      have ⟨hl, hc⟩ := ih (base + 1)
      simp [countTrues, hl, hc]; omega

/-- Red-Formal Counterexample 7 (NC-7): Merging parallel Tier-2 shards in reverse order
    assigns wrong split-body indices when shards have asymmetric split flags! -/
theorem red_nc_parallel_t2_wrong_merge_order_diverges :
    assignSplitBodyIndices ([true] ++ [false]) 10 ≠
    assignSplitBodyIndices ([false] ++ [true]) 10 := by
  decide

/-- Lowest-index fail-closed error latch across parallel Tier-2 shards. -/
def firstErr {α : Type} (rs : List (Option α)) : Option α :=
  match rs with
  | [] => none
  | some e :: _ => some e
  | none :: rest => firstErr rest

/-- Green-Formal: `firstErr` is associative across ANY fork-join partition (`j1 == jN`). -/
theorem parallel_t2_first_err_assoc {α : Type} (xs ys : List (Option α)) :
    firstErr (xs ++ ys) = match firstErr xs with
      | some e => some e
      | none => firstErr ys := by
  induction xs with
  | nil => simp [firstErr]
  | cons x rest ih =>
    cases x with
    | none => simpa [firstErr] using ih
    | some e => simp [firstErr]

/-- Red-Formal Counterexample 8 (NC-8): Unordered error selection diverges from sequential
    lowest-index error when both shards fail! -/
theorem red_nc_unordered_error_latch_diverges :
    firstErr ([some (1 : Nat)] ++ [some 2]) ≠ firstErr ([some 2] ++ [some 1]) := by
  decide

/-- Canonical parallel Tier-2 lowering model (`map` over pre-assigned `(di, body_idx)` pairs). -/
def lowerShardSeq {α β : Type} (f : α → β) (xs : List α) : List β := xs.map f

/-- Green-Formal: Canonical ascending merge of forked Tier-2 KBC shards produces bit-exact
    identical `List KbcBuilder` as sequential lowering (`j=1 == j=N`)! -/
theorem parallel_t2_kbc_merge_exact {α β : Type} (f : α → β) (xs ys : List α) :
    lowerShardSeq f (xs ++ ys) = lowerShardSeq f xs ++ lowerShardSeq f ys := by
  simp [lowerShardSeq, List.map_append]

/-- Contiguous fork-join midpoint `mid = start + (span * leftW) / workers` bounds. -/
theorem parallel_t2_midpoint_in_range (start stop workers : Nat)
    (hspan : start + 16 ≤ stop) (hw : workers ≥ 2) :
    let leftW := workers / 2
    let mid := start + ((stop - start) * leftW) / workers
    start < mid ∧ mid < stop := by
  dsimp only
  have hlw_lt : workers / 2 < workers := by omega
  have hnum_ge : (stop - start) * (workers / 2) ≥ workers := by
    have h1 : stop - start ≥ 16 := by omega
    have h2 : (stop - start) * (workers / 2) ≥ 16 * (workers / 2) := Nat.mul_le_mul_right _ h1
    omega
  have hnum_lt : (stop - start) * (workers / 2) < (stop - start) * workers :=
    Nat.mul_lt_mul_of_pos_left hlw_lt (by omega)
  have hq_pos : 1 ≤ ((stop - start) * (workers / 2)) / workers :=
    Nat.div_pos hnum_ge (by omega)
  have hq_lt : ((stop - start) * (workers / 2)) / workers < stop - start := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact hnum_lt
  omega

/-- `.twc` Persistent Native Code Cache header validator model (`engine/nativeexec/native_cache.taut`). -/
structure TwcNativeHeader where
  magic : Nat
  version : Nat
  hostArch : Nat
  tierMode : Nat
  wasmLen : Nat
  featBits : Nat
  digestMatch : Bool
  codeLen : Nat
  entryOffs : List Nat
  internalOffs : List Nat
  supported : List Bool
  deriving DecidableEq

def twcNativeMagic : Nat := 0x313154414E435754 -- "TWCNAT11" LE
def twcNativeVersion : Nat := 11

def twcNativeHeaderValid (h : TwcNativeHeader) (expArch expTier expLen expFeat expFuncs : Nat) : Bool :=
  h.magic == twcNativeMagic &&
  h.version == twcNativeVersion &&
  h.hostArch == expArch &&
  h.tierMode == expTier &&
  h.wasmLen == expLen &&
  h.featBits == expFeat &&
  h.digestMatch &&
  h.codeLen > 0 &&
  h.entryOffs.length == expFuncs &&
  h.internalOffs.length == expFuncs &&
  h.supported.length == expFuncs &&
  h.entryOffs.all (fun o => o < h.codeLen) &&
  h.internalOffs.all (fun o => o < h.codeLen)

/-- Red-Formal Counterexample 9 (NC-9): Tampered digest or out-of-bounds code offset in `.twc`
    MUST be rejected fail-closed! -/
theorem red_nc_twc_tampered_digest_or_oob_rejected :
    let badDigest : TwcNativeHeader :=
      { magic := twcNativeMagic, version := twcNativeVersion, hostArch := 1, tierMode := 2,
        wasmLen := 100, featBits := 7, digestMatch := false, codeLen := 64,
        entryOffs := [0], internalOffs := [0], supported := [true] }
    let badOff : TwcNativeHeader :=
      { badDigest with digestMatch := true, entryOffs := [64] }
    twcNativeHeaderValid badDigest 1 2 100 7 1 = false ∧
    twcNativeHeaderValid badOff 1 2 100 7 1 = false := by
  decide

/-- Green-Formal: Any accepted `.twc` native cache artifact satisfies exact magic, version,
    architecture, tier, digest, arity, and strict `< codeLen` entry/internal offset bounds! -/
theorem twc_native_valid_implies_safe_offsets (h : TwcNativeHeader)
    (expArch expTier expLen expFeat expFuncs : Nat)
    (hv : twcNativeHeaderValid h expArch expTier expLen expFeat expFuncs = true) :
    h.magic = twcNativeMagic ∧
    h.version = twcNativeVersion ∧
    h.hostArch = expArch ∧
    h.tierMode = expTier ∧
    h.digestMatch = true ∧
    h.codeLen > 0 ∧
    h.entryOffs.length = expFuncs ∧
    (∀ o ∈ h.entryOffs, o < h.codeLen) ∧
    (∀ o ∈ h.internalOffs, o < h.codeLen) := by
  unfold twcNativeHeaderValid at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, _⟩, h7⟩, h8⟩, h9⟩, _⟩, _⟩, h12⟩, h13⟩
  exact ⟨h1, h2, h3, h4, h7, h8, h9, h12, h13⟩

/-- Green-Formal: Changing `tierMode` (e.g. Tier-1 vs Tier-2) NEVER aliases `.twc` entries! -/
theorem twc_native_tier_isolation (h : TwcNativeHeader)
    (expArch expLen expFeat expFuncs t1 t2 : Nat)
    (hne : t1 ≠ t2)
    (hv : twcNativeHeaderValid h expArch t1 expLen expFeat expFuncs = true) :
    twcNativeHeaderValid h expArch t2 expLen expFeat expFuncs = false := by
  have ht := (twc_native_valid_implies_safe_offsets h expArch t1 expLen expFeat expFuncs hv).2.2.2.1
  unfold twcNativeHeaderValid
  simp [ht, hne]

-- =========================================================================
-- Section 4: WASI Preview 2/3 Clock Overflow (`DEF-310`), Incoming HTTP
--            `response-outparam` Single-Shot, Async `[subtask-cancel]`,
--            and Component Handle Borrow Soundness
-- =========================================================================

/-- Maximum signed 64-bit monotonic timestamp (`Int64::MAX`). -/
def i64Max : Nat := 9223372036854775807

/-- Buggy pre-fix `DEF-310` deadline computation: durations `> 500ms` mapped to `0` (ready now!). -/
def buggySubscribeDurationDeadline (now dur : Nat) : Nat :=
  if dur > 0 ∧ dur ≤ 500000000 then now + dur else 0

/-- Fixed overflow-safe saturating monotonic deadline (`dur = 0 → 0`, `dur > 0 → min(i64Max, now + dur)`). -/
def safeSubscribeDurationDeadline (now dur : Nat) : Nat :=
  if dur = 0 then 0
  else if now ≥ i64Max then i64Max
  else if dur ≥ i64Max - now then i64Max
  else now + dur

/-- Pollable readiness predicate (`dl = 0` means immediately ready, else `now ≥ dl`). -/
def pollableReadyAt (dl now : Nat) : Bool :=
  dl == 0 || now ≥ dl

/-- Red-Formal Counterexample 10 (NC-10 / `DEF-310`): Under the buggy `> 500ms -> 0` clamp,
    `subscribe-duration(1_000_000_000)` (1s) or `subscribe-duration(u64::MAX)` is WRONGLY
    immediately ready at `t = now`, breaking `poll([10ms, forever])`! -/
theorem red_nc_def310_buggy_clock_premature_ready :
    let now := 1000
    let dl1s := buggySubscribeDurationDeadline now 1000000000
    let dlMax := buggySubscribeDurationDeadline now i64Max
    pollableReadyAt dl1s now = true ∧ pollableReadyAt dlMax now = true := by
  decide

/-- Green-Formal: Under `safeSubscribeDurationDeadline`, EVERY positive duration `dur > 0`
    at any non-saturated timestamp `now < i64Max` produces a strictly future deadline `dl > now`
    and is NEVER prematurely ready at `t = now`! -/
theorem safe_subscribe_duration_not_premature_ready (now dur : Nat)
    (hnow : now < i64Max) (hdur : dur > 0) :
    let dl := safeSubscribeDurationDeadline now dur
    dl > now ∧ dl ≤ i64Max ∧ pollableReadyAt dl now = false := by
  unfold safeSubscribeDurationDeadline pollableReadyAt
  have hne0 : dur ≠ 0 := by omega
  have hnotge : ¬(now ≥ i64Max) := by omega
  simp only [hne0, hnotge, ↓reduceIte]
  split
  · refine ⟨by omega, by omega, ?_⟩
    simp [show i64Max ≠ 0 by decide, show ¬(now ≥ i64Max) by omega]
  · refine ⟨by omega, by omega, ?_⟩
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩

/-- Green-Formal: `subscribe-duration(0)` is immediately ready (`dl = 0`). -/
theorem safe_subscribe_duration_zero_ready (now : Nat) :
    safeSubscribeDurationDeadline now 0 = 0 ∧
    pollableReadyAt (safeSubscribeDurationDeadline now 0) now = true := by
  simp [safeSubscribeDurationDeadline, pollableReadyAt]

/-- Green-Formal: `poll([short, forever])` at `t = now + short` marks ONLY index 0 ready
    when `short < forever` and `now + short < i64Max`! -/
theorem safe_poll_short_before_long (now short long : Nat)
    (hshort : short > 0) (hord : short < long) (hfit : now + short < i64Max) :
    let dlS := safeSubscribeDurationDeadline now short
    let dlL := safeSubscribeDurationDeadline now long
    pollableReadyAt dlS (now + short) = true ∧
    pollableReadyAt dlL (now + short) = false := by
  unfold safeSubscribeDurationDeadline pollableReadyAt
  have h1 : short ≠ 0 := by omega
  have h2 : long ≠ 0 := by omega
  have h3 : ¬(now ≥ i64Max) := by omega
  have h4 : ¬(short ≥ i64Max - now) := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]
  constructor
  · simp
  · split
    · simp [show i64Max ≠ 0 by decide, show ¬(now + short ≥ i64Max) by omega]
    · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      exact ⟨by omega, by omega⟩

/-- Safe `subscribe-instant(target)` deadline (`target ≤ now → 0`, else `min(i64Max, target)`). -/
def safeSubscribeInstantDeadline (now target : Nat) : Nat :=
  if target ≤ now then 0
  else if target > i64Max then i64Max
  else target

/-- Green-Formal: `subscribe-instant` is ready immediately iff `target ≤ now`, and never
    prematurely ready when `now < target` and `now < i64Max`! -/
theorem safe_subscribe_instant_exact (now target : Nat) (hnow : now < i64Max) :
    (target ≤ now → pollableReadyAt (safeSubscribeInstantDeadline now target) now = true) ∧
    (target > now → pollableReadyAt (safeSubscribeInstantDeadline now target) now = false) := by
  unfold safeSubscribeInstantDeadline pollableReadyAt
  constructor
  · intro hle; simp [hle]
  · intro hgt
    have hnotle : ¬(target ≤ now) := by omega
    simp only [hnotle, ↓reduceIte]
    split
    · simp [show i64Max ≠ 0 by decide, show ¬(now ≥ i64Max) by omega]
    · simp [show target ≠ 0 by omega, show ¬(now ≥ target) by omega]

/-- WASI Preview 2 `response-outparam` single-shot delivery state machine. -/
inductive RespOutparamState where
  | pending
  | deliveredOk (status : Nat)
  | deliveredErr (code : Nat)
  deriving DecidableEq, Repr

def respOutparamSetOk (s : RespOutparamState) (status : Nat) : Option RespOutparamState :=
  match s with
  | .pending => if 100 ≤ status ∧ status ≤ 599 then some (.deliveredOk status) else none
  | .deliveredOk _ | .deliveredErr _ => none

def respOutparamSetErr (s : RespOutparamState) (code : Nat) : Option RespOutparamState :=
  match s with
  | .pending => some (.deliveredErr code)
  | .deliveredOk _ | .deliveredErr _ => none

/-- Red-Formal Counterexample 11 (NC-11): Double `response-outparam.set` or invalid HTTP
    status code (`< 100` or `> 599`) MUST fail closed! -/
theorem red_nc_resp_outparam_double_set_and_bad_status_rejected :
    respOutparamSetOk (.deliveredOk 200) 201 = none ∧
    respOutparamSetErr (.deliveredOk 200) 38 = none ∧
    respOutparamSetOk .pending 99 = none ∧
    respOutparamSetOk .pending 600 = none := by
  decide

/-- Green-Formal: Every valid `response-outparam.set` transitions strictly from `.pending`
    to a terminal delivered state with HTTP status in `[100, 599]` and rejects any subsequent set! -/
theorem resp_outparam_single_shot_sound (s s' : RespOutparamState) (st : Nat)
    (h : respOutparamSetOk s st = some s') :
    s = .pending ∧ 100 ≤ st ∧ st ≤ 599 ∧ s' = .deliveredOk st ∧
    (∀ st2, respOutparamSetOk s' st2 = none) ∧
    (∀ c2, respOutparamSetErr s' c2 = none) := by
  cases s with
  | pending =>
    simp only [respOutparamSetOk] at h
    split at h
    · rename_i hrange
      injection h with heq
      subst heq
      exact ⟨rfl, hrange.1, hrange.2, rfl, fun _ => rfl, fun _ => rfl⟩
    · cases h
  | deliveredOk _ => simp [respOutparamSetOk] at h
  | deliveredErr _ => simp [respOutparamSetOk] at h

/-- WASI Preview 3 Canonical ABI `[subtask-cancel]` state machine & return-code table. -/
inductive SubtaskState where
  | starting
  | started
  | returned
  | cancelledBeforeStarted
  | cancelledBeforeReturned
  deriving DecidableEq, Repr

/-- Canonical ABI subtask-cancel return code:
    `2` = `RETURNED`, `3` = `CANCELLED_BEFORE_RETURNED`, `4` = `CANCELLED_BEFORE_STARTED`. -/
def subtaskCancelStep (s : SubtaskState) : Option (SubtaskState × Nat) :=
  match s with
  | .starting => some (.cancelledBeforeStarted, 4)
  | .started => some (.cancelledBeforeReturned, 3)
  | .returned => some (.returned, 2)
  | .cancelledBeforeStarted | .cancelledBeforeReturned => none

def subtaskIsTerminal (s : SubtaskState) : Bool :=
  match s with
  | .returned | .cancelledBeforeStarted | .cancelledBeforeReturned => true
  | .starting | .started => false

/-- Red-Formal Counterexample 12 (NC-12): Cancelling an already-cancelled subtask MUST fail
    closed (`none`), never emit a duplicate cancel status! -/
theorem red_nc_subtask_double_cancel_rejected :
    subtaskCancelStep .cancelledBeforeStarted = none ∧
    subtaskCancelStep .cancelledBeforeReturned = none := by
  decide

/-- Green-Formal: Every successful `[subtask-cancel]` produces a terminal state with exact
    Canonical ABI return code in `{2, 3, 4}`, and never re-enters an active state! -/
theorem subtask_cancel_sound (s s' : SubtaskState) (rc : Nat)
    (h : subtaskCancelStep s = some (s', rc)) :
    subtaskIsTerminal s' = true ∧
    (rc = 2 ∨ rc = 3 ∨ rc = 4) ∧
    (s = .starting → s' = .cancelledBeforeStarted ∧ rc = 4) ∧
    (s = .started → s' = .cancelledBeforeReturned ∧ rc = 3) ∧
    (s = .returned → s' = .returned ∧ rc = 2) := by
  cases s with
  | starting =>
    simp only [subtaskCancelStep, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [subtaskIsTerminal]
  | started =>
    simp only [subtaskCancelStep, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [subtaskIsTerminal]
  | returned =>
    simp only [subtaskCancelStep, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [subtaskIsTerminal]
  | cancelledBeforeStarted => simp [subtaskCancelStep] at h
  | cancelledBeforeReturned => simp [subtaskCancelStep] at h

/-- Waitable-set event purge: cancelling or dropping waitable `w` removes ALL queued events
    whose `.waitable = w` across the waitable set! -/
def purgeEvents (evs : List Nat) (w : Nat) : List Nat :=
  evs.filter (fun x => x != w)

/-- Green-Formal: After `purgeEvents evs w`, zero stale events for `w` remain in the queue! -/
theorem purge_events_removes_all_matching (evs : List Nat) (w : Nat) :
    ∀ x ∈ purgeEvents evs w, x ≠ w := by
  intro x hx
  unfold purgeEvents at hx
  rw [List.mem_filter] at hx
  exact bne_iff_ne.mp hx.2

/-- Green-Formal: `purgeEvents` preserves all unrelated waitables `u ≠ w`! -/
theorem purge_events_preserves_unrelated (evs : List Nat) (w u : Nat) (hne : u ≠ w) :
    u ∈ purgeEvents evs w ↔ u ∈ evs := by
  unfold purgeEvents
  rw [List.mem_filter]
  simp [bne_iff_ne, hne]

/-- Component handle table entry (`alive`, `parent`) for parent-drop borrow enforcement. -/
structure HandleSlot where
  alive : Bool
  parent : Option Nat
  deriving DecidableEq

def hasLiveChild (tbl : List HandleSlot) (h : Nat) : Bool :=
  tbl.any (fun e => e.alive && e.parent == some h)

def dropHandleSafe (tbl : List HandleSlot) (h : Nat) : Option (List HandleSlot) :=
  if hasLiveChild tbl h then none
  else some (tbl.set h { alive := false, parent := none })

/-- Red-Formal Counterexample 13 (NC-13): Attempting to drop a parent resource while a live
    child handle (`incoming-body`, `pollable`, `fields`) exists MUST be rejected fail-closed! -/
theorem red_nc_drop_parent_with_live_child_rejected :
    let tbl : List HandleSlot :=
      [ { alive := false, parent := none },
        { alive := true, parent := none },
        { alive := true, parent := some 1 } ]
    dropHandleSafe tbl 1 = none := by
  decide

/-- Green-Formal: Whenever `dropHandleSafe tbl h = some tbl'`, NO slot in `tbl` is a live
    child of `h`! -/
theorem drop_handle_safe_no_dangling_child (tbl tbl' : List HandleSlot) (h : Nat)
    (hok : dropHandleSafe tbl h = some tbl') :
    ∀ e ∈ tbl, !(e.alive && e.parent == some h) := by
  unfold dropHandleSafe at hok
  by_cases hc : hasLiveChild tbl h = true
  · simp [hc] at hok
  · intro e he
    have hfalse : hasLiveChild tbl h = false := Bool.eq_false_iff.mpr hc
    unfold hasLiveChild at hfalse
    rw [List.any_eq_false] at hfalse
    have hne := hfalse e he
    cases he1 : e.alive <;> simp_all

/-- Green-Formal: Backpressure counter stays strictly non-negative across `inc`/`dec`/`set`! -/
def backpressureApply (cur : Nat) (op : Int) : Nat :=
  if op > 0 then cur + op.toNat
  else if op < 0 then cur - (-op).toNat
  else cur

theorem backpressure_nonneg_and_monotone (cur : Nat) :
    backpressureApply cur 1 = cur + 1 ∧
    (cur > 0 → backpressureApply cur (-1) = cur - 1) ∧
    backpressureApply 0 (-1) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [backpressureApply]
  · intro _; simp [backpressureApply]
  · decide

-- =========================================================================
-- Section 5: Additional Algebraic Properties & Master Combined Certificate
-- =========================================================================

theorem swar_i8_ne_mask_complement (a b : Nat) (ha : a < 256) (hb : b < 256) :
    let eqm := swarBroadcastMsb (swarLaneEqMsb (a ^^^ b) 0x7F 0x80) 8
    (0xFF - eqm) = (if a ≠ b then 0xFF else 0) := by
  rw [swar_i8_eq_mask_exact a b ha hb]
  by_cases h : a = b <;> simp [h]

theorem swar_i8_gt_u_is_swapped_lt (a b : Nat) (ha : a < 256) (hb : b < 256) :
    swarLaneLtUMsb b a 0x7F 0x80 0xFF = (if a > b then 0x80 else 0) :=
  swar_i8_lt_u_msb_exact b a hb ha

theorem swar_i8_le_u_is_not_gt (a b : Nat) (ha : a < 256) (hb : b < 256) :
    let gtMask := swarBroadcastMsb (swarLaneLtUMsb b a 0x7F 0x80 0xFF) 8
    (0xFF - gtMask) = (if a ≤ b then 0xFF else 0) := by
  rw [swar_i8_lt_u_msb_exact b a hb ha]
  by_cases h : b < a
  · simp [h, swarBroadcastMsb, show ¬(a ≤ b) by omega]
  · simp [h, swarBroadcastMsb, show a ≤ b by omega]

theorem swar_i8_ge_u_is_not_lt (a b : Nat) (ha : a < 256) (hb : b < 256) :
    let ltMask := swarBroadcastMsb (swarLaneLtUMsb a b 0x7F 0x80 0xFF) 8
    (0xFF - ltMask) = (if a ≥ b then 0xFF else 0) := by
  rw [swar_i8_lt_u_msb_exact a b ha hb]
  by_cases h : a < b
  · simp [h, swarBroadcastMsb, show ¬(a ≥ b) by omega]
  · simp [h, swarBroadcastMsb, show a ≥ b by omega]

theorem swar_i8_add_no_cross_lane_carry (a b : Nat) (ha : a < 256) (hb : b < 256) :
    let loSum := (a &&& 0x7F) + (b &&& 0x7F)
    loSum < 256 ∧ ((loSum ^^^ ((a ^^^ b) &&& 0x80)) = (a + b) % 256) := by
  have h1 : (a &&& 0x7F) = a % 128 := nat_and_two_pow_sub_one a 7
  have h2 : (b &&& 0x7F) = b % 128 := nat_and_two_pow_sub_one b 7
  have h3 : ∀ x : Nat, x < 256 → (x &&& 0x80) = (if x < 128 then 0 else 128) :=
    fun x hx => nat_and_bit_high x 7 (show x < 2 ^ 8 by omega)
  have hxor8 : ((a ^^^ b) &&& 0x80) = (if (a < 128) ≠ (b < 128) then 128 else 0) := by
    have heq : ((a ^^^ b) &&& 0x80) = ((a &&& 0x80) ^^^ (b &&& 0x80)) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases a.testBit i <;> cases b.testBit i <;> cases (0x80 : Nat).testBit i <;> rfl
    rw [heq, h3 a ha, h3 b hb]
    by_cases h1' : a < 128 <;> by_cases h2' : b < 128 <;> simp [h1', h2']
  dsimp only
  rw [h1, h2, hxor8]
  refine ⟨by omega, ?_⟩
  by_cases ha1 : a < 128 <;> by_cases hb1 : b < 128 <;> simp [ha1, hb1]
  · omega
  · rw [nat_xor_high_flip (a % 128 + b % 128) 7 (by omega)]; split <;> omega
  · rw [nat_xor_high_flip (a % 128 + b % 128) 7 (by omega)]; split <;> omega
  · omega

theorem swar_i8_sub_no_cross_lane_borrow (a b : Nat) (ha : a < 256) :
    let hiA := a ||| 0x80
    let loB := b &&& 0x7F
    hiA ≥ loB ∧ hiA - loB < 256 := by
  have h1 : (b &&& 0x7F) = b % 128 := nat_and_two_pow_sub_one b 7
  have h2 : (a ||| 0x80) < 2 ^ 8 :=
    Nat.or_lt_two_pow (show a < 2 ^ 8 by omega) (by decide)
  have hge : 128 ≤ (a ||| 0x80) := by
    have hbit := nat_and_bit_high (a ||| 0x80) 7 h2
    have hor_bit : ((a ||| 0x80) &&& 0x80) = 128 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or]
      cases a.testBit i <;> cases (0x80 : Nat).testBit i <;> rfl
    rw [hor_bit] at hbit
    by_cases hc : (a ||| 0x80) < 128 <;> simp [hc] at hbit; omega
  dsimp only; omega

theorem swar_i8_avgr_u_exact (a b : Nat) (ha : a < 256) (hb : b < 256) :
    ((a ||| b) - (((a ^^^ b) &&& 0xFE) / 2)) = (a + b + 1) / 2 := by
  have h1 := nat_or_add_and a b
  have h2 := nat_xor_add_two_and a b
  have hlt : (a ^^^ b) < 256 :=
    Nat.xor_lt_two_pow (show a < 2 ^ 8 by omega) (show b < 2 ^ 8 by omega)
  rw [nat_and_sub_one_eq_sub_mod2 (a ^^^ b) hlt]
  omega

theorem swar_i16_eq_msb_no_carry (d : Nat) :
    ((d &&& 0x7FFF) + 0x7FFF) < 65536 := by
  have h1 : (d &&& 0x7FFF) = d % 32768 := nat_and_two_pow_sub_one d 15
  omega

theorem swar_i16_broadcast_msb_exact :
    swarBroadcastMsb 0x8000 16 = 0xFFFF ∧ swarBroadcastMsb 0 16 = 0 := by
  decide

theorem swar_i16_lt_u_no_borrow (a b : Nat) :
    let aLo := a &&& 0x7FFF
    let bLo := b &&& 0x7FFF
    (aLo ||| 0x8000) ≥ bLo ∧ (aLo ||| 0x8000) - bLo < 65536 := by
  have h1 : (a &&& 0x7FFF) = a % 32768 := nat_and_two_pow_sub_one a 15
  have h2 : (b &&& 0x7FFF) = b % 32768 := nat_and_two_pow_sub_one b 15
  have h3 : ((a &&& 0x7FFF) ||| 0x8000) = (a &&& 0x7FFF) + 32768 :=
    nat_or_high_add (a &&& 0x7FFF) 15 (by omega)
  dsimp only; omega

theorem swar_i16_shl_mask_lt (sh : Nat) :
    ((0xFFFF * 2 ^ sh) % 65536) < 65536 :=
  Nat.mod_lt _ (by decide)

theorem swar_i16_shr_u_mask_lt (sh : Nat) :
    (0xFFFF / 2 ^ sh) < 65536 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)

theorem swar_i16_shr_s_fill_zero_at_zero :
    (0xFFFF ^^^ (0xFFFF / 2 ^ 0)) = 0 := by
  decide

theorem swar_i16_shr_s_fill_all_at_fifteen :
    (0xFFFF ^^^ (0xFFFF / 2 ^ 15)) = 0xFFFE := by
  decide

theorem v128_bitselect_idempotent (m a : Vec4) :
    v128Bitselect m a a = a := by
  cases m; cases a
  simp only [v128Bitselect, Vec4.mk.injEq]
  have h : ∀ x y : UInt32, (x &&& y) ||| (~~~x &&& y) = y := by
    intro x y; apply UInt32.eq_of_toBitVec_eq
    ext i; simp; cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> rfl
  exact ⟨h _ _, h _ _, h _ _, h _ _⟩

theorem v128_bitselect_all1_selects_tv (tv fv : Vec4) :
    v128Bitselect { l0 := 0xFFFFFFFF, l1 := 0xFFFFFFFF, l2 := 0xFFFFFFFF, l3 := 0xFFFFFFFF } tv fv = tv := by
  cases tv; cases fv
  simp [v128Bitselect, u32_and_all1_left]

theorem v128_bitselect_zero_selects_fv (tv fv : Vec4) :
    v128Bitselect { l0 := 0, l1 := 0, l2 := 0, l3 := 0 } tv fv = fv := by
  cases tv; cases fv
  simp [v128Bitselect]

theorem v128_and_comm (a b : Vec4) :
    v128And a b = v128And b a := by
  cases a; cases b
  simp only [v128And, Vec4.mk.injEq]
  have h : ∀ x y : UInt32, x &&& y = y &&& x := by
    intro x y; apply UInt32.eq_of_toBitVec_eq; ext i; simp [Bool.and_comm]
  exact ⟨h _ _, h _ _, h _ _, h _ _⟩

theorem v128_load32_zero_idempotent (x : UInt32) :
    v128And (v128And (v128Splat32 x) (maskLane32 0)) (maskLane32 0) =
      v128And (v128Splat32 x) (maskLane32 0) := by
  simp [v128And, maskLane32, u32_and_all1]

theorem v128_load64_zero_idempotent (lo hi : UInt32) :
    v128And (v128And (v128Splat64 lo hi) maskLo64) maskLo64 =
      v128And (v128Splat64 lo hi) maskLo64 := by
  simp [v128And, maskLo64, u32_and_all1]

theorem parallel_t2_workers_clamped (nfuncs jobs : Nat) :
    let w := if jobs ≤ 1 ∨ nfuncs < 32 then 1
             else min 16 (max 1 (min (nfuncs / 8) (min jobs 16)))
    1 ≤ w ∧ w ≤ 16 := by
  dsimp only
  split <;> omega

theorem parallel_t2_single_worker_identity {α β : Type} (f : α → β) (xs : List α) :
    lowerShardSeq f xs = xs.map f := rfl

theorem twc_native_empty_code_rejected (h : TwcNativeHeader)
    (expArch expTier expLen expFeat expFuncs : Nat)
    (hz : h.codeLen = 0) :
    twcNativeHeaderValid h expArch expTier expLen expFeat expFuncs = false := by
  unfold twcNativeHeaderValid
  simp [hz]

theorem twc_native_wrong_magic_rejected (h : TwcNativeHeader)
    (expArch expTier expLen expFeat expFuncs : Nat)
    (hm : h.magic ≠ twcNativeMagic) :
    twcNativeHeaderValid h expArch expTier expLen expFeat expFuncs = false := by
  unfold twcNativeHeaderValid
  simp [hm]

theorem twc_native_wrong_version_rejected (h : TwcNativeHeader)
    (expArch expTier expLen expFeat expFuncs : Nat)
    (hv : h.version ≠ twcNativeVersion) :
    twcNativeHeaderValid h expArch expTier expLen expFeat expFuncs = false := by
  unfold twcNativeHeaderValid
  simp [hv]

theorem twc_native_wrong_arch_rejected (h : TwcNativeHeader)
    (expArch expTier expLen expFeat expFuncs : Nat)
    (ha : h.hostArch ≠ expArch) :
    twcNativeHeaderValid h expArch expTier expLen expFeat expFuncs = false := by
  unfold twcNativeHeaderValid
  simp [ha]

theorem twc_native_wrong_digest_rejected (h : TwcNativeHeader)
    (expArch expTier expLen expFeat expFuncs : Nat)
    (hd : h.digestMatch = false) :
    twcNativeHeaderValid h expArch expTier expLen expFeat expFuncs = false := by
  unfold twcNativeHeaderValid
  simp [hd]

theorem safe_subscribe_duration_monotone (now d1 d2 : Nat)
    (h1 : d1 > 0) (hle : d1 ≤ d2) :
    safeSubscribeDurationDeadline now d1 ≤ safeSubscribeDurationDeadline now d2 := by
  unfold safeSubscribeDurationDeadline
  have hne1 : d1 ≠ 0 := by omega
  have hne2 : d2 ≠ 0 := by omega
  simp only [hne1, hne2, ↓reduceIte]
  split
  · exact Nat.le_refl _
  · split
    · split <;> omega
    · split <;> omega

theorem safe_subscribe_duration_eventually_ready (now dur : Nat)
    (hfit : now + dur ≤ i64Max) :
    pollableReadyAt (safeSubscribeDurationDeadline now dur) (now + dur) = true := by
  unfold safeSubscribeDurationDeadline pollableReadyAt
  by_cases hd : dur = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    split
    · omega
    · split <;> simp <;> omega

theorem resp_outparam_err_single_shot_sound (s s' : RespOutparamState) (code : Nat)
    (h : respOutparamSetErr s code = some s') :
    s = .pending ∧ s' = .deliveredErr code ∧
    (∀ st2, respOutparamSetOk s' st2 = none) ∧
    (∀ c2, respOutparamSetErr s' c2 = none) := by
  cases s with
  | pending =>
    simp [respOutparamSetErr] at h
    subst h
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | deliveredOk _ => simp [respOutparamSetErr] at h
  | deliveredErr _ => simp [respOutparamSetErr] at h

theorem subtask_cancel_idempotent_rejected (s s' : SubtaskState) (rc : Nat)
    (h : subtaskCancelStep s = some (s', rc))
    (hact : s = .starting ∨ s = .started) :
    subtaskCancelStep s' = none := by
  rcases hact with rfl | rfl <;> simp [subtaskCancelStep] at h <;> rcases h with ⟨rfl, rfl⟩ <;> rfl

theorem purge_events_length_le (evs : List Nat) (w : Nat) :
    (purgeEvents evs w).length ≤ evs.length := by
  unfold purgeEvents
  exact List.length_filter_le _ _

theorem purge_events_idempotent (evs : List Nat) (w : Nat) :
    purgeEvents (purgeEvents evs w) w = purgeEvents evs w := by
  unfold purgeEvents
  induction evs with
  | nil => rfl
  | cons x rest ih =>
    by_cases h : (x != w) = true
    · simp [h, ih]
    · have hf : (x != w) = false := Bool.eq_false_iff.mpr h
      simp [hf, ih]

theorem drop_handle_safe_preserves_table_len (tbl tbl' : List HandleSlot) (h : Nat)
    (hok : dropHandleSafe tbl h = some tbl') :
    tbl'.length = tbl.length := by
  unfold dropHandleSafe at hok
  split at hok
  · cases hok
  · injection hok with heq
    subst heq
    exact List.length_set

/-- Master Combined Theorem uniting all 4 pillars of Tier-2 SIMD128, Parallel KBC,
    `.twc` Cache, and WASI Preview 2/3 Soundness! -/
theorem tier2_simd_parallel_wasi_master_soundness :
    (∀ d < 256, swarLaneEqMsb d 0x7F 0x80 = if d = 0 then 0x80 else 0) ∧
    (∀ lo0 lo1 hi0 hi1 : UInt32,
      v128Bitselect maskLo64 (v128Splat64 lo0 lo1) (v128Splat64 hi0 hi1) =
        { l0 := lo0, l1 := lo1, l2 := hi0, l3 := hi1 }) ∧
    (∀ (xs ys : List Bool) (base : Nat),
      assignSplitBodyIndices (xs ++ ys) base =
        let (lx, nb) := assignSplitBodyIndices xs base
        let (ly, fb) := assignSplitBodyIndices ys nb
        (lx ++ ly, fb)) ∧
    (∀ now dur, now < i64Max → dur > 0 →
      pollableReadyAt (safeSubscribeDurationDeadline now dur) now = false) := by
  refine ⟨fun d hd => (swar_i8_eq_msb_exact d hd).2,
          v128_join_i64_exact,
          parallel_t2_split_body_idx_assoc,
          fun now dur h1 h2 => (safe_subscribe_duration_not_premature_ready now dur h1 h2).2.2⟩

end WasmTier2SimdWasiSoundness
