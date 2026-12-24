import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.Nc03.RawChecks
import Conjectures.TriangleLogSaving.Nc03.ColChecks

namespace NC03Bridge
open Finset BigOperators NC03Core

def D0 : Finset Nat := Finset.range 171
def I0 : Finset Nat := Finset.range 175

def row0 (i : Nat) : Finset Nat :=
  D0.filter fun x => ∃ j ∈ Finset.range 6, (tapeVal / 2 ^ (8 * (6 * x + j))) % 256 = i + 1

def b0 (i : Nat) : Finset Nat :=
  if i = 28 then ({42, 60, 81} : Finset Nat) else
  if i = 29 then ({2, 25, 63} : Finset Nat) else
  if i = 30 then ({3, 28, 64} : Finset Nat) else
  if i = 31 then ({7, 30, 69} : Finset Nat) else
  if i = 33 then ({9, 32, 73} : Finset Nat) else
  if i = 35 then ({8, 51, 77} : Finset Nat) else
  if i = 52 then ({40, 49, 108} : Finset Nat) else
  if i = 75 then ({31, 48, 140} : Finset Nat) else
  if i = 78 then ({0, 23, 150} : Finset Nat) else
  row0 i

def rowsQ (N : Nat) : Finset Nat :=
  (Finset.range N).filter fun q =>
    N < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N - q) ∧ Odd (N - q)

def nonres0 (q p : Nat) : Prop := ¬ ∃ x : Nat, x < q ∧ (x * x) % q = p % q

noncomputable def bit0 (q j : Nat) : Nat :=
  by classical exact if nonres0 q (Nat.nth Nat.Prime j) then 1 else 0

def Q0 : Finset Nat := rowsQ 16814

noncomputable def cut0 (V : Finset Nat) : Finset Nat :=
  Q0.filter fun q => Odd (∑ j ∈ V, bit0 q j)

noncomputable def sc0 (w : Nat -> Real) (U : Finset Nat) : Real :=
  ∑ x ∈ D0, if x ∈ U then -w x else w x

noncomputable def Y0 (d : Nat -> Real) (i : Nat) : Real := sc0 d (b0 i)

lemma powModAux_eq (base mod : Nat) (hmod : 0 < mod) :
    ∀ fuel exp acc, acc < mod -> exp < 2 ^ fuel ->
      powModAux base mod fuel exp acc = (acc * base ^ exp) % mod := by
  intro fuel
  induction fuel generalizing base with
  | zero =>
    intro exp acc hacc h
    have : exp = 0 := by omega
    subst this
    simp [powModAux, Nat.mod_eq_of_lt hacc]
  | succ f ih =>
    intro exp acc hacc h
    unfold powModAux
    by_cases he : exp = 0
    · subst he; simp [Nat.mod_eq_of_lt hacc]
    · simp only [he, beq_iff_eq, ite_false]
      have hhalf : exp >>> 1 < 2 ^ f := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        have : 2 ^ (f + 1) = 2 ^ f * 2 := pow_succ 2 f
        omega
      have hacc' : (if exp &&& 1 = 1 then (acc * base) % mod else acc) < mod := by
        split_ifs
        · exact Nat.mod_lt _ hmod
        · exact hacc
      rw [ih ((base * base) % mod) (exp >>> 1) _ hacc' hhalf]
      have hbit : exp &&& 1 = exp % 2 := by
        change exp &&& (2 ^ 1 - 1) = exp % 2 ^ 1
        exact Nat.and_two_pow_sub_one_eq_mod exp 1
      have hdiv : exp >>> 1 = exp / 2 := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
      rw [hbit, hdiv]
      have hpow : base ^ exp = base ^ (exp % 2) * (base * base) ^ (exp / 2) := by
        have := (Nat.div_add_mod exp 2).symm
        conv_lhs => rw [this, add_comm, pow_add, pow_mul, pow_two]
      rw [hpow]
      by_cases hp : exp % 2 = 1
      · simp only [hp, ite_true, pow_one]
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, Nat.mul_assoc]
      · have hp0 : exp % 2 = 0 := by omega
        simp only [hp0, zero_ne_one, ite_false, pow_zero, one_mul]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]

lemma powModFast_eq (base exp mod : Nat) (hmod : 1 < mod) (hexp : exp < 2 ^ 20) :
    powModFast base exp mod = (base ^ exp) % mod := by
  unfold powModFast
  rw [powModAux_eq (base % mod) mod (by omega) 20 exp 1 hmod hexp, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

lemma isPrimeTrial_iff (n : Nat) (hn : n < 19600) : isPrimeTrial n = true ↔ Nat.Prime n := by
  have hloop : ∀ fuel d, d * d ≤ n -> n < (d + fuel) * (d + fuel) ->
      (isPrimeTrial.loop n fuel d = true ↔ ∀ k, d ≤ k -> k * k ≤ n -> n % k ≠ 0) := by
    intro fuel
    induction fuel with
    | zero =>
      intro d h1 h2
      simp at h2; omega
    | succ f ih =>
      intro d h1 h2
      unfold isPrimeTrial.loop
      by_cases hgt : d * d > n
      · omega
      · simp only [show ¬ (n < d * d) from by omega, ite_false]
        by_cases hdv : n % d = 0
        · simp only [hdv, beq_self_eq_true, ite_true, Bool.false_eq_true, false_iff, not_forall, not_not]
          exact ⟨d, le_refl d, h1, hdv⟩
        · have hnb : (n % d == 0) = false := by simp [hdv]
          rw [hnb]
          simp only [Bool.false_eq_true, ite_false]
          by_cases hnxt : (d + 1) * (d + 1) > n
          · have hbase : isPrimeTrial.loop n f (d + 1) = true := by
              cases f with
              | zero => rfl
              | succ g => simp [isPrimeTrial.loop, hnxt]
            rw [hbase]
            simp only [true_iff]
            intro k hk1 hk2
            have : k = d := by nlinarith
            subst this; exact hdv
          · rw [ih (d + 1) (by omega) (by rwa [show d + 1 + f = d + (f + 1) by omega])]
            constructor
            · intro h k hk1 hk2
              by_cases e : k = d
              · subst e; exact hdv
              · exact h k (by omega) hk2
            · intro h k hk1 hk2
              exact h k (by omega) hk2
  unfold isPrimeTrial
  by_cases h2 : n < 2
  · simp [h2]; exact fun hp => by have := hp.two_le; omega
  · simp only [h2, ite_false]
    have hge2 : 2 ≤ n := by omega
    by_cases h4 : n < 4
    · have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl <;> decide
    · rw [hloop 140 2 (by omega) (by omega)]
      rw [Nat.prime_def_lt']
      constructor
      · intro h
        refine ⟨hge2, fun m hm2 hmlt hdvd => ?_⟩
        by_cases hsq : m * m ≤ n
        · exact h m hm2 hsq (Nat.mod_eq_zero_of_dvd hdvd)
        · obtain ⟨q, hq⟩ := hdvd
          have hq2 : 2 ≤ q := by nlinarith
          have hqsq : q * q ≤ n := by nlinarith
          exact h q hq2 hqsq (Nat.mod_eq_zero_of_dvd ⟨m, by rw [mul_comm]; exact hq⟩)
      · intro ⟨_, h⟩ k hk2 _ hmod
        have hdvd : k ∣ n := Nat.dvd_of_mod_eq_zero hmod
        have hklt : k < n := by nlinarith
        exact h k hk2 hklt hdvd

lemma nonres0_iff_powMod (q p : Nat) (hq : Nat.Prime q) (hqOdd : Odd q) (hqLt : q < 16814)
    (hp0 : 0 < p) (hpq : p < q) :
    nonres0 q p ↔ powModFast p ((q - 1) >>> 1) q = q - 1 := by
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  have hdiv2 : (q - 1) >>> 1 = (q - 1) / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hlt20 : (q - 1) >>> 1 < 2 ^ 20 := by rw [hdiv2]; omega
  have hpm := powModFast_eq p ((q - 1) >>> 1) q hq.one_lt hlt20
  rw [hpm, hdiv2]
  have hne : (p : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h
    exact absurd (Nat.le_of_dvd hp0 hd) (not_le_of_gt hpq)
  have hq2 : q ≠ 2 := by
    rintro rfl
    rcases hqOdd with ⟨t, ht⟩
    omega
  have hsq : (∃ x : Nat, x < q ∧ (x * x) % q = p % q) ↔ IsSquare (p : ZMod q) := by
    constructor
    · rintro ⟨x, _, hx⟩
      refine ⟨(x : ZMod q), ?_⟩
      have := congrArg (fun n : Nat => (n : ZMod q)) hx
      simpa [ZMod.natCast_mod, Nat.cast_mul] using this.symm
    · rintro ⟨r, hr⟩
      refine ⟨r.val, r.val_lt, ?_⟩
      have : ((r.val * r.val : Nat) : ZMod q) = (p : ZMod q) := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hr.symm
      exact (ZMod.natCast_eq_natCast_iff' (r.val * r.val) p q).mp this
  rw [nonres0, hsq]
  have hleg : legendreSym q (p : Int) = -1 ↔ ¬ IsSquare (p : ZMod q) := by
    rw [legendreSym.eq_neg_one_iff]
    simp [Int.cast_natCast]
  rw [← hleg]
  have hcast : ((p : Int) : ZMod q) ^ (q / 2) = (((p ^ ((q - 1) / 2) % q : Nat) : ZMod q)) := by
    have hqdiv : q / 2 = (q - 1) / 2 := by
      rcases hqOdd with ⟨t, ht⟩
      rw [ht]; omega
    rw [hqdiv, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_pow]
  have hne1 : (p ^ ((q - 1) / 2) % q : Nat) < q := Nat.mod_lt _ hq.pos
  have hqm1 : q - 1 < q := Nat.sub_lt hq.pos (by decide)
  have heq : (((p ^ ((q - 1) / 2) % q : Nat) : ZMod q) = ((-1 : Int) : ZMod q)) ↔
      p ^ ((q - 1) / 2) % q = q - 1 := by
    rw [show ((-1 : Int) : ZMod q) = ((q - 1 : Nat) : ZMod q) by
      push_cast [hq.one_le]
      rw [ZMod.natCast_self, zero_sub]]
    constructor
    · intro h
      have := (ZMod.natCast_eq_natCast_iff' _ _ q).mp h
      rwa [Nat.mod_eq_of_lt hne1, Nat.mod_eq_of_lt hqm1] at this
    · intro h; rw [h]
  have hcond : (p ^ ((q - 1) / 2) % q = q - 1) ↔
      ((p : Int) : ZMod q) ^ (q / 2) = -1 := by
    rw [hcast, ← heq]; simp
  rw [hcond]
  have hpm1 : legendreSym q (p : Int) = 1 ∨ legendreSym q (p : Int) = -1 := by
    have h0 : ((p : Int) : ZMod q) ≠ 0 := by simpa using hne
    exact legendreSym.eq_one_or_neg_one q h0
  rcases hpm1 with h1 | hm1
  · simp only [h1, show (1 : Int) ≠ -1 by decide, false_iff]
    intro heq2
    have hpw := legendreSym.eq_pow q (p : Int)
    rw [h1, Int.cast_one] at hpw
    have h1m1 : (1 : ZMod q) = -1 := hpw.trans heq2
    have h20 : ((2 : Nat) : ZMod q) = 0 := by
      have := congrArg (fun x : ZMod q => x + 1) h1m1
      simpa [show (1 : ZMod q) + 1 = (2 : ZMod q) by norm_num] using this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h20))
  · simp only [hm1, true_iff]
    have hpw := legendreSym.eq_pow q (p : Int)
    rw [hm1, Int.cast_neg, Int.cast_one] at hpw
    exact hpw.symm

lemma rangeAll_eq_true_iff (n : Nat) (f : Nat -> Bool) :
    rangeAll n f = true ↔ ∀ i, i < n -> f i = true := by
  unfold rangeAll
  induction n with
  | zero => simp [rangeAll.loop]
  | succ k ih =>
    simp only [rangeAll.loop, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hrest⟩ i hi
      by_cases e : i = k
      · subst e; exact hk
      · exact hrest i (by omega)
    · intro h
      exact ⟨h k (by omega), fun i hi => h i (by omega)⟩

lemma rangeSliceAll_eq_true_iff (lo len : Nat) (f : Nat -> Bool) :
    rangeSliceAll lo len f = true ↔ ∀ i, lo ≤ i -> i < lo + len -> f i = true := by
  induction len with
  | zero => simp [rangeSliceAll]; intro i h1 h2; omega
  | succ k ih =>
    simp only [rangeSliceAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hrest⟩ i h1 h2
      by_cases e : i = lo + k
      · subst e; exact hk
      · exact hrest i h1 (by omega)
    · intro h
      exact ⟨h (lo + k) (by omega) (by omega), fun i h1 h2 => h i h1 (by omega)⟩

end NC03Bridge
