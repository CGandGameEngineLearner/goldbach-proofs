import Conjectures.Erdos.P388.Part054
import Conjectures.Erdos.P388.Part060
import Conjectures.Erdos.P388.Part066
import Conjectures.Erdos.P388.Part088
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Separable

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.FibreSaving
section FileFibreSaving
section
namespace Consecutive.Fibre

open MvPolynomial Real IntegerProbe OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ Λ : Type} {q : σ} {B N T J j L : ℕ}
  {I : Bool → Finset (σ →₀ ℕ)} {P : Prices T J}

abbrev ProbeIndex (I : Bool → Finset (σ →₀ ℕ)) (j L : ℕ) :=
  Mon σ j × Fin L × Fin L × Decode.Row I

noncomputable def targetArray (K : Type*) [Field K] (q : σ) (B N T J j L n b m : ℕ)
    (D Y : MvPolynomial σ ℤ) (I : Bool → Finset (σ →₀ ℕ)) (z : Λ → σ → ℤ)
    (alt : Bool) (l : Λ) (k : ProbeIndex I j L) : K :=
  coupledProbe q B N T J j I (multiplier K q B n b m D Y)
    (fun i => (z l i : K)) alt k.2.1.val k.2.2.1.val k.2.2.2 k.1

theorem priced_bound {z : σ → ℂ} {w : σ → ℝ} {E : ℝ} {a c : ℕ}
    (hz : TranslationCost q B N z w E) (hT : 0 < T)
    (hi : ∀ b, ∀ i ∈ I b, i q < N * T)
    (ha : a < N * T) (hc : c < N * T)
    {F : MvPolynomial σ ℂ} (hF : Cost (MvPolynomial.translate z F) P.multiplier)
    (hrow : ∀ b, ∀ i ∈ I b, Finsupp.weight w i ≤ P.budget b * P.wide)
    (hTag : ((a : ℝ) + c) * w q + 3 * T * E + J * log N.lcmUpto ≤ 2 * P.tag)
    (alt : Bool) (row : Decode.Row I) (u : Mon σ j) :
    ‖coupledProbe q B N T J j I F z alt a c row u‖ ≤
      exp (IntegerProbe.cost T J P.budget P.wide P.multiplier P.tag alt) := by
  apply (hz.weighted_probe_le hT hi ha hc hF (R := fun b => P.budget b * P.wide)
    hrow le_rfl J alt row u).trans
  apply Real.exp_le_exp.mpr
  cases alt <;> simp only [IntegerProbe.cost, blockExponent, Bool.false_eq_true,
    ite_false, ite_true, Nat.cast_zero, zero_mul] <;> linarith only [hTag]

variable {z : Λ → σ → ℤ} {n b m : ℕ} {D Y : MvPolynomial σ ℤ}

theorem cast_targetArray (K : Type*) [Field K] [CharZero K] (hn : n ≤ N)
    (hT : 0 < T) (hi : ∀ t, ∀ i ∈ I t, i q < N * T) (hL : L ≤ N * T)
    {alt : Bool} {l : Λ} {u : ProbeIndex I j L} {r : ℤ}
    (hr : (r : ℂ) = targetArray ℂ q B N T J j L n b m D Y I z alt l u) :
    (r : K) = targetArray K q B N T J j L n b m D Y I z alt l u := by
  rw [targetArray, coupledProbe, Matrix.of_apply] at hr ⊢
  by_cases h : u.2.2.2.1 = alt
  · rw [ite_eq_left h] at hr ⊢
    exact Decode.reduce_entry (Int.castRingHom K) (f := Int.castRingHom ℂ)
      Int.cast_injective (by exact_mod_cast Nat.factorial_ne_zero N)
      (by exact_mod_cast Nat.factorial_ne_zero N) hn hT (hi _ _ u.2.2.2.2.property)
      (u.2.1.isLt.trans_le hL) (u.2.2.1.isLt.trans_le hL) (x := z l) hr
  · rw [ite_eq_right h] at hr ⊢
    exact_mod_cast hr

theorem saving_of_target_data {x D₀ y h : ℕ} {X₀ : Λ → ℕ} {w : σ → ℝ} {E : ℝ}
    (hz : ∀ l, z l q = X₀ l)
    (hD : ∀ l, MvPolynomial.eval (z l) D = D₀)
    (hY : ∀ l, MvPolynomial.eval (z l) Y = y)
    (hn : 0 < n) (hnN : n ≤ N) (hh : 2 * h ≤ n)
    (h₁ : ∀ l, X₀ l ≤ x + h) (h₂ : ∀ l, x ≤ X₀ l + h)
    (hT : 0 < T) (hi : ∀ t, ∀ i ∈ I t, i q < N * T)
    (hL : L ≤ N * T) (hj : j ≤ J)
    (hCore : 0 < commonCore x n h D₀ b y m)
    (hGain : (P.Γ - P.g) * P.M ≤ log (commonCore x n h D₀ b y m : ℝ))
    (hcost : ∀ l, TranslationCost q B N (fun i => (z l i : ℂ)) w E)
    (hF : ∀ l, Cost (MvPolynomial.translate (fun i => (z l i : ℂ))
      (multiplier ℂ q B n b m D Y)) P.multiplier)
    (hrow : ∀ t, ∀ i ∈ I t, Finsupp.weight w i ≤ P.budget t * P.wide)
    (hTag : ∀ a < L, ∀ c < L,
      ((a : ℝ) + c) * w q + 3 * T * E + J * log N.lcmUpto ≤ 2 * P.tag) :
    ∃ S : Bool → Λ → ProbeIndex I j L → ℤ,
      Saving S P (Prices.divisor (commonCore x n h D₀ b y m) T J J) ∧
      ∀ (K : Type*) [Field K] [CharZero K] (alt : Bool) (l : Λ) (k : ProbeIndex I j L),
        (S alt l k : K) = targetArray K q B N T J j L n b m D Y I z alt l k := by
  have hentry (alt : Bool) (l : Λ) (k : ProbeIndex I j L) :
      ∃ r : ℤ, (commonCore x n h D₀ b y m : ℤ) ^ (if alt then T - 3 * J else 0) ∣ r ∧
        (r : ℂ) = targetArray ℂ q B N T J j L n b m D Y I z alt l k :=
    target_coupledProbe ℂ (hz l) (hD l) (hY l) hn hnN hh (h₁ l) (h₂ l) hT hi
      (k.2.1.isLt.trans_le hL) (k.2.2.1.isLt.trans_le hL) hj B b m alt k.2.2.2 k.1
  choose S hdiv hcast using hentry
  have hbound (alt : Bool) (l : Λ) (k : ProbeIndex I j L) :
      |(S alt l k : ℝ)| ≤ exp (IntegerProbe.cost T J P.budget P.wide P.multiplier P.tag alt) := by
    rw [← Complex.norm_intCast, hcast]
    exact priced_bound (hcost l) hT hi (k.2.1.isLt.trans_le hL) (k.2.2.1.isLt.trans_le hL)
      (hF l) hrow (hTag _ k.2.1.isLt _ k.2.2.1.isLt) alt k.2.2.2 k.1
  refine ⟨S, ⟨Prices.divisor_positive (by exact_mod_cast hCore) T J J,
    P.gain le_rfl ?_, ?_, ?_, ?_⟩, ?_⟩
  · rwa [Int.cast_natCast, Real.log_abs]
  · exact fun l k => (hbound false l k).trans (Real.exp_le_exp.mpr P.first_cost)
  · intro l k
    rw [Prices.divisor, show 2 * J + J = 3 * J by omega]
    exact hdiv true l k
  · exact fun alt l k => (hbound alt l k).trans (Real.exp_le_exp.mpr (P.upper alt))
  · intro K inst char alt l k
    exact cast_targetArray K hnN hT hi hL (hcast alt l k)

end Consecutive.Fibre
end
end FileFibreSaving

-- Runs.FibreScale
section FileFibreScale
section
namespace Consecutive.Fibre

open Real Filter

noncomputable def fibreDegree (ε : ℝ) (k : ℕ) : ℕ := ⌊(k : ℝ) ^ (1 - ε)⌋₊

theorem fibreDegree_bounds {ε : ℝ} {k : ℕ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hk : 1 ≤ k) :
    0 < fibreDegree ε k ∧ fibreDegree ε k ≤ k ∧
      (k : ℝ) ^ (1 - ε) ≤ 2 * fibreDegree ε k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < fibreDegree ε k :=
    Nat.floor_pos.mpr (Real.one_le_rpow hk' (sub_nonneg.mpr hε'))
  refine ⟨hd, Nat.floor_le_of_le ?_, ?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hk' (sub_le_self 1 hε)).trans_eq (Real.rpow_one _)
  · have h₁ : (1 : ℝ) ≤ fibreDegree ε k := by exact_mod_cast hd
    have h₂ : (k : ℝ) ^ (1 - ε) < fibreDegree ε k + (1 : ℝ) := Nat.lt_floor_add_one _
    linarith

lemma rpow_complement {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) :
    (k : ℝ) ^ (1 - ε) * (k : ℝ) ^ ε = k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [← Real.rpow_add hk', sub_add_cancel, Real.rpow_one]

theorem tendsto_fibreDegree {ε : ℝ} (hε : ε < 1) :
    Tendsto (fun k : ℕ => (fibreDegree ε k : ℝ)) atTop atTop := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hε)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.eventually_ge_atTop (b + 1)] with k hk
  change b + 1 ≤ (k : ℝ) ^ (1 - ε) at hk
  have hf : (k : ℝ) ^ (1 - ε) < fibreDegree ε k + (1 : ℝ) := Nat.lt_floor_add_one _
  linarith

theorem eventually_fibreDegree_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (fibreDegree ε k : ℝ) ≤ δ * k := by
  have h := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, h.eventually_ge_atTop (1 / δ)] with k hk hk'
  change 1 / δ ≤ (k : ℝ) ^ ε at hk'
  have h₁ := (div_le_iff₀' hδ).mp hk'
  have h₂ : (fibreDegree ε k : ℝ) ≤ (k : ℝ) ^ (1 - ε) := Nat.floor_le (by positivity)
  apply h₂.trans
  calc
    _ ≤ (δ * (k : ℝ) ^ ε) * (k : ℝ) ^ (1 - ε) :=
      le_mul_of_one_le_left (by positivity) h₁
    _ = δ * k := by rw [mul_assoc, mul_comm ((k : ℝ) ^ ε), rpow_complement hk]

theorem eventually_le_fibreDegree_sq {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1 / 2) (U : ℕ) :
    ∀ᶠ k : ℕ in atTop, U * k ≤ fibreDegree ε k ^ 2 := by
  have h := (tendsto_rpow_atTop (show 0 < 1 - 2 * ε by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, h.eventually_ge_atTop (4 * U)] with k hk hh
  change 4 * (U : ℝ) ≤ (k : ℝ) ^ (1 - 2 * ε) at hh
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h₁ := (fibreDegree_bounds hε (by linarith) hk).2.2
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ : (k : ℝ) ^ (1 - 2 * ε) * k = ((k : ℝ) ^ (1 - ε)) ^ 2 := by
    rw [sq, ← Real.rpow_add hk', show 1 - ε + (1 - ε) = (1 - 2 * ε) + 1 by ring,
      Real.rpow_add hk', Real.rpow_one]
  have h₄ := mul_le_mul_of_nonneg_right hh hk'.le
  rw [h₃] at h₄
  have h₅ : (U : ℝ) * k ≤ (fibreDegree ε k : ℝ) ^ 2 := by linarith
  exact_mod_cast h₅

theorem log_ratio_le {ε : ℝ} {k U : ℕ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hk : 1 ≤ k) (hU : 0 < U) :
    log ((U : ℝ) * k / fibreDegree ε k) ≤ log (2 * U) + ε * log k := by
  obtain ⟨hd, _, hpow⟩ := fibreDegree_bounds hε hε' hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd' : 0 < (fibreDegree ε k : ℝ) := by exact_mod_cast hd
  have h : (U : ℝ) * k / fibreDegree ε k ≤ 2 * U * (k : ℝ) ^ ε := by
    rw [div_le_iff₀ hd']
    calc
      (U : ℝ) * k = U * ((k : ℝ) ^ (1 - ε) * (k : ℝ) ^ ε) := by rw [rpow_complement hk]
      _ ≤ U * (2 * fibreDegree ε k * (k : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
      _ = _ := by ring
  apply (Real.log_le_log (by positivity) h).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hk']

theorem eventually_log_clearing_le {ε δ : ℝ} {U : ℕ} (hU : 0 < U)
    (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      log (clearing (fibreDegree ε k) (U * k) : ℝ) ≤
        (U * ε + δ) * k * log k := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, eventually_le_fibreDegree_sq hε.le hε' U,
    eventually_fibreDegree_le hε (show 0 < δ / 4 by positivity),
    hlog.eventually_ge_atTop (2 * U * (22 + log (2 * U)) / δ)] with k hk hsq hdδ hlog'
  change 2 * U * (22 + log (2 * U)) / δ ≤ log k at hlog'
  have hε₁ : ε ≤ 1 := by linarith
  obtain ⟨hd, hdk, _⟩ := fibreDegree_bounds hε.le hε₁ hk
  have hdk' : (fibreDegree ε k : ℝ) ≤ k := by exact_mod_cast hdk
  have hle : fibreDegree ε k ≤ U * k := hdk.trans (Nat.le_mul_of_pos_left k hU)
  apply (log_clearing_le hd hle hsq).trans
  have h₁ := Real.log_le_log (by positivity) hdk'
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * (fibreDegree ε k : ℝ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hdδ (Real.log_natCast_nonneg k)
  have h₄ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hlog') (Nat.cast_nonneg k)
  have h₅ := mul_le_mul_of_nonneg_left (log_ratio_le hε.le hε₁ hk hU)
    (show 0 ≤ (U : ℝ) * k by positivity)
  rw [Nat.cast_mul]
  linarith only [h₂, h₃, h₄, h₅]

end Consecutive.Fibre
end
end FileFibreScale

-- Runs.FibreSeparate
section FileFibreSeparate
section
namespace Consecutive.Fibre

open Polynomial Finset

theorem derivative_fibrePolynomial (R : Type*) [CommRing R] (d : ℕ) (a : ℤ) :
    (fibrePolynomial R d a).derivative = (rising (1 : R) d).derivative := by
  rw [fibrePolynomial_eq_rising, derivative_sub, derivative_C, sub_zero]

theorem separable_choice {d : ℕ} (hd : 0 < d) {f : ℕ → ℤ} (hf : Function.Injective f) :
    ∃ i < d, (fibrePolynomial ℚ d (f i)).Separable := by
  classical
  let P := rising (1 : ℂ) d
  let bad := P.derivative.roots.toFinset.image fun z => P.eval z
  let good := fun i : ℕ => (d.factorial : ℂ) * (f i : ℂ)
  have hP : P.natDegree = d := natDegree_rising _ _
  have hP' : P.derivative ≠ 0 := derivative_ne_zero.mpr (by rw [hP]; exact hd.ne')
  have hbad : bad.card < d := calc
    _ ≤ P.derivative.roots.toFinset.card := Finset.card_image_le
    _ ≤ P.derivative.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.derivative.natDegree := Polynomial.card_roots' _
    _ < P.natDegree := natDegree_derivative_lt (derivative_ne_zero.mp hP')
    _ = d := hP
  have hgood : Function.Injective good := by
    intro i j hij
    exact hf (Int.cast_injective (α := ℂ) (mul_left_cancel₀
      (show (d.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero d) hij))
  have hcard : bad.card < ((range d).image good).card := by
    rw [Finset.card_image_of_injective _ hgood, Finset.card_range]
    exact hbad
  obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨i, Finset.mem_range.mp hi, ?_⟩
  rw [Polynomial.separable_def, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  rw [← eval_map_algebraMap, ← eval_map_algebraMap, ← derivative_map, map_fibrePolynomial,
    derivative_fibrePolynomial, fibrePolynomial_eq_rising, eval_sub, eval_C]
  by_cases hz : P.derivative.eval z = 0
  · left
    intro hz'
    exact hw' (Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP').mpr hz), sub_eq_zero.mp hz'⟩)
  · exact Or.inr hz

theorem exists_separable_residue {d : ℕ} {q : ℤ} (hd : 0 < d) (hq : 0 < q) (b : ℤ) :
    ∃ a : ℤ, 1 ≤ a ∧ a ≤ d * q ∧ a ≡ b [ZMOD q] ∧
      (fibrePolynomial ℚ d a).Separable := by
  let r := (b - 1) % q + 1
  have hr : 1 ≤ r := by
    unfold r
    have := Int.emod_nonneg (b - 1) hq.ne'
    omega
  have hr' : r ≤ q := by
    unfold r
    have := Int.emod_lt_of_pos (b - 1) hq
    omega
  let f := fun i : ℕ => r + i * q
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.cast_injective (R := ℤ) (mul_right_cancel₀ hq.ne' (add_left_cancel hij))
  obtain ⟨i, hi, hs⟩ := separable_choice hd hf
  refine ⟨f i, ?_, ?_, ?_, hs⟩
  · exact hr.trans (le_add_of_nonneg_right (by positivity))
  · have hh : (i : ℤ) + 1 ≤ d := by exact_mod_cast hi
    unfold f
    linarith [mul_le_mul_of_nonneg_right hh hq.le]
  · have h₁ : r ≡ b [ZMOD q] := by
      simpa only [sub_add_cancel] using (Int.mod_modEq (b - 1) q).add_right 1
    apply Int.ModEq.trans _ h₁
    rw [Int.modEq_iff_dvd]
    exact ⟨-(i : ℤ), by unfold f; ring⟩

end Consecutive.Fibre
end
end FileFibreSeparate

-- Runs.FibreBudget
section FileFibreBudget
section
namespace Consecutive.Fibre

open Real Filter Polynomial

lemma mul_log_le_two_mul {k : ℕ} {H : ℝ} (hk : 1 ≤ k) (hH : 0 < H)
    (h : (k : ℝ) * log k ≤ H) : (k : ℝ) * log H ≤ 2 * H := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hH hk')) hk'.le
  rw [Real.log_div hH.ne' hk'.ne', mul_sub (k : ℝ) (H / k), mul_div_cancel₀ _ hk'.ne'] at h₁
  linarith

theorem eventually_degree_cost {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ (x H : ℝ), 1 ≤ x → 0 < H → k * log k ≤ H →
      (fibreDegree ε k : ℝ) * log x ≤ δ * (k * log x) ∧
      (fibreDegree ε k : ℝ) * log H ≤ δ * H ∧
      (k : ℝ) / fibreDegree ε k * log H ≤ δ * H := by
  filter_upwards [eventually_ge_atTop 1, eventually_fibreDegree_le hε
    (show 0 < δ / 2 by positivity), (tendsto_fibreDegree hε').eventually_ge_atTop
    (2 / δ)] with k hk hu hl
  intro x H hx hH h
  have hd := (fibreDegree_bounds hε.le hε'.le hk).1
  have hd' : 0 < (fibreDegree ε k : ℝ) := by exact_mod_cast hd
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h₁ := mul_log_le_two_mul hk hH h
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu.trans
      (mul_le_mul_of_nonneg_right (by linarith) hk'.le)) (Real.log_nonneg hx)
  · apply (mul_le_mul_iff_right₀ hk').mp
    have h₂ := mul_le_mul_of_nonneg_left h₁ hd'.le
    have h₃ := mul_le_mul_of_nonneg_right hu hH.le
    linarith only [h₂, h₃]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd']
    have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hl) hH.le
    linarith only [h₁, h₂]

theorem eventually_log_expression_le {ε δ C₁ C₂ : ℝ} {U : ℕ}
    (hU : 0 < U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) (h₂ : 0 ≤ C₂) :
    ∀ᶠ k : ℕ in atTop, ∀ (H : ℝ) (a v : ℤ) (m : ℕ), 0 < H → k * log k ≤ H →
      ‖v‖ ≤ C₁ * k → log⁺ ‖a‖ ≤ C₂ * log H → m ≤ U * k →
      log (clearing (fibreDegree ε k) (U * k) : ℝ) + (2 * fibreDegree ε k + ‖v‖ + m) +
        (m : ℝ) / fibreDegree ε k * log⁺ ‖a‖ ≤ (U * ε + δ) * H := by
  have hδ' : 0 < δ / 3 := by positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, eventually_log_clearing_le hU hε hε' hδ',
    hlog.eventually_ge_atTop ((2 + C₁ + U) / (δ / 3)),
    (tendsto_fibreDegree (show ε < 1 by linarith)).eventually_ge_atTop (2 * U * C₂ / (δ / 3))]
    with k hk hc hl hd
  intro H a v m hH hkH hv ha hm
  obtain ⟨hd₀, hd₁, _⟩ := fibreDegree_bounds hε.le (by linarith) hk
  have hd₀' : 0 < (fibreDegree ε k : ℝ) := by exact_mod_cast hd₀
  have hd₁' : (fibreDegree ε k : ℝ) ≤ k := by exact_mod_cast hd₁
  have hm' : (m : ℝ) ≤ U * (k : ℝ) := by exact_mod_cast hm
  have hc' := mul_le_mul_of_nonneg_left hkH (show 0 ≤ U * ε + δ / 3 by positivity)
  have hmain : 2 * (fibreDegree ε k : ℝ) + ‖v‖ + m ≤ δ / 3 * H := by
    change (2 + C₁ + U) / (δ / 3) ≤ log k at hl
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ').mp hl) (Nat.cast_nonneg k)
    have h₃ := mul_le_mul_of_nonneg_left hkH hδ'.le
    linarith only [h₁, h₃, hd₁', hv, hm']
  have htail : (m : ℝ) / fibreDegree ε k * log⁺ ‖a‖ ≤ δ / 3 * H := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd₀']
    have h₁ := mul_le_mul hm' ha Real.posLog_nonneg (by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (mul_log_le_two_mul hk hH hkH)
      (show 0 ≤ U * C₂ by positivity)
    have h₄ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ').mp hd) hH.le
    linarith only [h₁, h₃, h₄]
  linarith only [hc, hc', hmain, htail]

theorem eventually_simultaneous_log_bounds {ε δ C₁ C₂ : ℝ} {U : ℕ}
    (hU : 0 < U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) (h₂ : 0 ≤ C₂) :
    ∀ᶠ k : ℕ in atTop, ∀ (H : ℝ) (a v : ℤ) (m : ℕ), 0 < H → k * log k ≤ H →
      ‖v‖ ≤ C₁ * k → log⁺ ‖a‖ ≤ C₂ * log H → m ≤ U * k →
      let d := fibreDegree ε k
      let B := (U * ε + δ) * H
      (∃ r : ℤ[X], r.natDegree < d ∧
        r.map (algebraMap ℤ ℚ) =
          normalized d (U * k) (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a ∧
        log⁺ (coeffNorm r) ≤ B) ∧
      ∀ β : ℂ, (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ) →
        log⁺ (coeffNorm (normalized d (U * k) (C (β + v) + X) m)) ≤ B ∧
        log⁺ ‖normalized d (U * k) (β + v) m‖ ≤ B := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_log_expression_le (C₁ := C₁) hU hε hε' hδ h₂] with k hk h
  intro H a v m hH hkH hv ha hm
  have hd := (fibreDegree_bounds hε.le (by linarith) hk).1
  have hu := h H a v m hH hkH hv ha hm
  obtain ⟨⟨r, hr, he, hbound⟩, ht⟩ := simultaneous_log_bounds hd hm a v
  exact ⟨⟨r, hr, he, hbound.trans hu⟩, fun β hβ =>
    ⟨(ht β hβ).1.trans hu, (ht β hβ).2.trans hu⟩⟩

end Consecutive.Fibre
end
end FileFibreBudget

-- Runs.FibreCongruence
section FileFibreCongruence
section
namespace Consecutive.Fibre

open Polynomial

def normalizingFactor (d N m : ℕ) : ℕ := if m = 0 then 1 else clearing d N

theorem normalized_eq {R : Type*} [CommRing R] [BinomialRing R]
    (d N : ℕ) (x : R) (m : ℕ) :
    normalized d N x m = (normalizingFactor d N m : R) * Ring.multichoose x m := by
  unfold normalized normalizingFactor
  split
  · subst m
    rw [Nat.cast_one, Ring.multichoose_zero_right, one_mul]
  · rfl

noncomputable def numerator (d N m : ℕ) (v : ℤ) : ℤ[X] :=
  C (normalizingFactor d N m : ℤ) * rising v m

theorem eval_numerator (d N m : ℕ) (v x : ℤ) :
    (numerator d N m v).eval x = (m.factorial : ℤ) * normalized d N (x + v : ℤ) m := by
  rw [numerator, eval_mul, eval_C, rising, eval_comp, eval_add, eval_X, eval_C,
    normalized_eq, mul_left_comm (m.factorial : ℤ), factorial_mul_multichoose]

theorem map_numerator (d N m : ℕ) (v : ℤ) :
    (numerator d N m v).map (algebraMap ℤ ℚ) =
      C (m.factorial : ℚ) * normalized d N (X + (v : ℚ[X])) m := by
  rw [numerator, Polynomial.map_mul, map_C, map_natCast, normalized_eq, C_eq_natCast,
    C_eq_natCast, mul_left_comm (m.factorial : ℚ[X]), ← C_eq_intCast,
    factorial_mul_multichoose_poly, rising, rising, map_comp, ascPochhammer_map,
    Polynomial.map_add, map_X, map_C]
  rfl

variable {d N m : ℕ} {v a : ℤ} {r : ℤ[X]}

theorem numerator_modByMonic (hd : 0 < d)
    (hr : r.map (algebraMap ℤ ℚ) =
      normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a) :
    numerator d N m v %ₘ fibrePolynomial ℤ d a = C (m.factorial : ℤ) * r := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [map_modByMonic _ (monic_fibrePolynomial ℤ hd a), map_numerator, map_fibrePolynomial,
    C_mul_modByMonic, Polynomial.map_mul, map_C, map_natCast, hr]
  simp only [map_natCast]

theorem eval_fibre_dvd_mul_sub (hd : 0 < d)
    (hr : r.map (algebraMap ℤ ℚ) =
      normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a) (x : ℤ) :
    (fibrePolynomial ℤ d a).eval x ∣
      (m.factorial : ℤ) * (r.eval x - normalized d N (x + v : ℤ) m) := by
  have h := map_dvd (evalRingHom x) (dvd_modByMonic_sub
    (numerator d N m v) (fibrePolynomial ℤ d a))
  rw [coe_evalRingHom, numerator_modByMonic hd hr, eval_sub, eval_mul, eval_C, eval_numerator,
    ← mul_sub] at h
  exact h

theorem eval_remainder_modEq {x : ℤ} {ℓ n : ℕ} (hd : 0 < d)
    (hr : r.map (algebraMap ℤ ℚ) =
      normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a)
    (hℓ : ℓ.Prime) (hml : m < ℓ) (hx : (ℓ : ℤ) ^ n ∣ (fibrePolynomial ℤ d a).eval x) :
    r.eval x ≡ normalized d N (x + v : ℤ) m [ZMOD (ℓ : ℤ) ^ n] := by
  have hcop : ℓ.Coprime m.factorial :=
    hℓ.coprime_iff_not_dvd.mpr (fun h => hml.not_ge (hℓ.dvd_factorial.mp h))
  have hcop' := (hcop.pow_left n).isCoprime
  rw [Nat.cast_pow] at hcop'
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  exact hcop'.dvd_of_dvd_mul_left (hx.trans (eval_fibre_dvd_mul_sub hd hr x))

theorem aeval_remainder {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R] {α : R}
    (hr : r.map (algebraMap ℤ ℚ) =
      normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a)
    (hroot : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * (a : R)) :
    aeval α r = normalized d N (α + v) m := by
  have h : aeval α (fibrePolynomial ℚ d a) = 0 := by
    rw [aeval_def, eval₂_fibrePolynomial, hroot, sub_self]
  rw [← aeval_map_algebraMap ℚ, hr, aeval_modByMonic_eq_self_of_root h,
    normalized_eq, normalized_eq, map_mul, map_natCast, Ring.map_multichoose,
    map_add, map_intCast, aeval_X]

end Consecutive.Fibre
end
end FileFibreCongruence

-- Runs.FibreData
section FileFibreData
section
namespace Consecutive.Fibre

open Polynomial Real Filter

structure Representative (ℓ n d N m : ℕ) (x a v : ℤ) (B : ℝ) (r : ℤ[X]) : Prop where
  degree_lt : r.natDegree < d
  remainder : r.map (algebraMap ℤ ℚ) =
    normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a
  size : log⁺ (coeffNorm r) ≤ B
  residue : r.eval x ≡ normalized d N (x + v : ℤ) m [ZMOD (ℓ : ℤ) ^ n]
  conjugates : ∀ β : ℂ,
    (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ) →
      log⁺ (coeffNorm (normalized d N (C (β + v) + X) m)) ≤ B ∧
      log⁺ ‖aeval β r‖ ≤ B

namespace Representative

variable {ℓ n d N m : ℕ} {x a v : ℤ} {B : ℝ} {r : ℤ[X]}

theorem value (h : Representative ℓ n d N m x a v B r) {R : Type*}
    [CommRing R] [Algebra ℚ R] [BinomialRing R] {α : R}
    (hα : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * (a : R)) :
    aeval α r = normalized d N (α + v) m :=
  aeval_remainder h.remainder hα

theorem residue_at (h : Representative ℓ n d N m x a v B r) {R : Type*}
    [CommRing R] (f : ℤ →+* R) (hf : f ((ℓ : ℤ) ^ n) = 0)
    {z : R} (hz : z = f x) :
    r.eval₂ f z = f (normalized d N (x + v : ℤ) m) := by
  rw [hz, eval₂_at_apply]
  apply Eq.symm
  rw [← sub_eq_zero, ← map_sub]
  obtain ⟨c, hc⟩ := h.residue.dvd
  rw [hc, map_mul, hf, zero_mul]

end Representative

theorem parameter_log_bound {ℓ d s : ℕ} {a : ℤ} {A H : ℝ}
    (hA : 1 ≤ A) (hH : 2 * A ≤ H) (hℓ : (ℓ : ℝ) ≤ 2 * A * H)
    (hd : d < ℓ) (ha : 1 ≤ a) (ha' : a ≤ d * (ℓ : ℤ) ^ (2 * s)) :
    log⁺ ‖a‖ ≤ (4 * s + 2) * log H := by
  have hH₁ : 1 ≤ H := by linarith
  have hH₀ := zero_lt_one.trans_le hH₁
  have h₁ : (a : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) ^ (2 * s) := by exact_mod_cast ha'
  have h₂ : (d : ℝ) ≤ ℓ := by exact_mod_cast hd.le
  have h₃ : (ℓ : ℝ) ≤ H ^ 2 := by
    rw [sq]
    exact hℓ.trans (mul_le_mul_of_nonneg_right hH hH₀.le)
  have h₄ : ‖a‖ ≤ (H ^ 2) ^ (2 * s + 1) := by
    have ha₀ : (0 : ℝ) ≤ a := by exact_mod_cast (show (0 : ℤ) ≤ a by omega)
    rw [Int.norm_eq_abs, abs_of_nonneg ha₀, pow_succ']
    exact h₁.trans (mul_le_mul (h₂.trans h₃) (pow_le_pow_left₀ (by positivity) h₃ _)
      (by positivity) (by positivity))
  rw [Real.posLog_eq_log_max_one (norm_nonneg _)]
  apply (Real.log_le_log (by positivity) (max_le (one_le_pow₀ (one_le_pow₀ hH₁)) h₄)).trans
  rw [Real.log_pow, Real.log_pow]
  push_cast
  exact le_of_eq (by ring)

theorem eventually_representatives {ε δ A C₁ : ℝ} {U : ℕ} (s : ℕ)
    (hU : 0 < U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) (hA : 1 ≤ A) :
    ∀ᶠ k : ℕ in atTop, ∀ (H : ℝ) (x a : ℤ) (ℓ : ℕ), 2 * A ≤ H → k * log k ≤ H →
      ℓ.Prime → U * k < ℓ → (ℓ : ℝ) ≤ 2 * A * H →
      let d := fibreDegree ε k
      1 ≤ a → a ≤ d * (ℓ : ℤ) ^ (2 * s) →
      (ℓ : ℤ) ^ (2 * s) ∣ (fibrePolynomial ℤ d a).eval x →
      ∀ (m : ℕ) (v : ℤ), m ≤ U * k → ‖v‖ ≤ C₁ * k →
        ∃ r : ℤ[X], Representative ℓ (2 * s) d (U * k) m x a v ((U * ε + δ) * H) r := by
  filter_upwards [eventually_ge_atTop 1, eventually_simultaneous_log_bounds
    (C₁ := C₁) hU hε hε' hδ (show (0 : ℝ) ≤ 4 * s + 2 by positivity)] with k hk h
  intro H x a ℓ hH hkH hℓ hN hℓH d ha ha' hx m v hm hv
  obtain ⟨hd, hdk, _⟩ := fibreDegree_bounds hε.le (by linarith) hk
  have hdℓ := (hdk.trans (Nat.le_mul_of_pos_left k hU)).trans_lt hN
  have hlog := parameter_log_bound hA hH hℓH hdℓ ha ha'
  obtain ⟨⟨r, hr, he, hsize⟩, hβ⟩ := h H a v m (by linarith) hkH hv hlog hm
  refine ⟨r, hr, he, hsize, eval_remainder_modEq hd he hℓ (hm.trans_lt hN) hx, ?_⟩
  intro β hroot
  rw [aeval_remainder he hroot]
  exact hβ β hroot

end Consecutive.Fibre
end
end FileFibreData

-- Runs.FibreDerivative
section FileFibreDerivative
section
namespace Consecutive.Fibre

open Polynomial Real Filter

theorem eval_derivative_rising_succ (x : ℤ) (m : ℕ) :
    (rising (1 : ℤ) (m + 1)).derivative.eval x =
      (rising 1 m).eval x + (x + (1 + m)) * (rising 1 m).derivative.eval x := by
  rw [rising_succ, derivative_mul, derivative_add, derivative_X, derivative_C, add_zero, one_mul, eval_add, eval_mul, eval_add, eval_X, eval_C]

theorem eval_rising_pos {x : ℤ} (hx : 0 ≤ x) (m : ℕ) :
    0 < (rising 1 m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rising_succ, eval_mul, eval_add, eval_X, eval_C]
    exact mul_pos (by positivity) ih

theorem eval_derivative_rising_pos {x : ℤ} {d : ℕ} (hx : 0 ≤ x) (hd : 0 < d) :
    0 < (rising 1 d).derivative.eval x := by
  induction d with
  | zero => exact False.elim ((lt_irrefl _) hd)
  | succ m ih =>
    rw [eval_derivative_rising_succ]
    apply add_pos_of_pos_of_nonneg (eval_rising_pos hx m)
    apply mul_nonneg (by positivity)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (ih hm).le

theorem eval_rising_derivative_le_aux {x B : ℤ} {m : ℕ} (hx : 0 ≤ x) (hB : x + m ≤ B) :
    (rising 1 m).eval x ≤ B ^ m ∧
    (rising 1 m).derivative.eval x * B ≤ (m : ℤ) * B ^ m := by
  have hB₀ : 0 ≤ B := (show 0 ≤ x + (m : ℤ) by positivity).trans hB
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ : x + (1 + m) ≤ B := by omega
    have h₂ : 0 ≤ x + (1 + (m : ℤ)) := by positivity
    obtain ⟨hP, hD⟩ := ih (by omega)
    constructor
    · rw [rising_succ, eval_mul, eval_add, eval_X, eval_C, pow_succ']
      exact mul_le_mul h₁ hP (eval_rising_pos hx m).le hB₀
    · rw [eval_derivative_rising_succ, add_mul, mul_assoc]
      apply (add_le_add (mul_le_mul_of_nonneg_right hP hB₀)
        ((mul_le_mul_of_nonneg_left hD h₂).trans
          (mul_le_mul_of_nonneg_right h₁ (by positivity)))).trans
      rw [Nat.cast_succ, pow_succ]
      exact le_of_eq (by ring)

theorem eval_derivative_rising_le {x : ℤ} {d : ℕ} (hx : 0 ≤ x) (hd : 0 < d) :
    (rising 1 d).derivative.eval x ≤ (d : ℤ) * (x + d) ^ (d - 1) := by
  apply (mul_le_mul_iff_left₀ (show 0 < x + (d : ℤ) by positivity)).mp
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
  exact (eval_rising_derivative_le_aux hx le_rfl).2

theorem log_eval_derivative_le {x : ℤ} {d : ℕ} (hx : 0 ≤ x) (hd : 0 < d) :
    log (((rising 1 d).derivative.eval x : ℤ) : ℝ) ≤
      log d + ((d - 1 : ℕ) : ℝ) * log ((x : ℝ) + d) := by
  have h := Real.log_le_log (by exact_mod_cast eval_derivative_rising_pos hx hd)
    ((Int.cast_le (R := ℝ)).mpr (eval_derivative_rising_le hx hd))
  push_cast at h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
  exact h

theorem log_eval_derivative_le_mul {x : ℤ} {d : ℕ} (hx : 2 ≤ x) (hd : 0 < d)
    (hdx : (d : ℤ) ≤ x) :
    log (((rising 1 d).derivative.eval x : ℤ) : ℝ) ≤
      3 * d * log (x : ℝ) := by
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < x := by linarith
  have hdx' : (d : ℝ) ≤ x := by exact_mod_cast hdx
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ := Real.log_le_log (by positivity) hdx'
  have h₂ := Real.log_le_log (show (0 : ℝ) < x + d by positivity)
    (show (x : ℝ) + d ≤ (x : ℝ) ^ 2 by nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at h₂
  have h₃ := Real.log_nonneg (show (1 : ℝ) ≤ x by linarith)
  have h₄ : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  apply (log_eval_derivative_le (show 0 ≤ x by omega) hd).trans
  have h₅ := (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (d - 1))).trans
    (mul_le_mul_of_nonneg_right h₄ (by positivity))
  linarith [le_mul_of_one_le_left h₃ hd']

theorem eventually_log_eval_derivative_le {ε δ : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℤ, (k : ℤ) ≤ x →
      log (((rising 1 (fibreDegree ε k)).derivative.eval x : ℤ) : ℝ) ≤
        δ * k * log (x : ℝ) := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_fibreDegree_le hε (show 0 < δ / 3 by positivity)] with k hk hdδ
  intro x hx
  have hx' : 2 ≤ x := by omega
  obtain ⟨hd, hdk, _⟩ := fibreDegree_bounds hε.le hε'.le (show 1 ≤ k by omega)
  apply (log_eval_derivative_le_mul hx' hd (by omega)).trans
  apply mul_le_mul_of_nonneg_right (by linarith)
  exact Real.log_nonneg (by exact_mod_cast (show (1 : ℤ) ≤ x by omega))

end Consecutive.Fibre
end
end FileFibreDerivative

-- Runs.FibreExclusions
section FileFibreExclusions
section
namespace Consecutive.Fibre

open Real Polynomial Filter

def targetDivisor (x k b : ℕ) : ℕ :=
  (x + k).choose k / ((x + k).choose k).gcd b

theorem targetDivisor_pos (x k b : ℕ) : 0 < targetDivisor x k b := by
  have hc := Nat.choose_pos (Nat.le_add_left k x)
  exact Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left b hc)

theorem targetDivisor_dvd (x k b : ℕ) : targetDivisor x k b ∣ (x + 1).ascFactorial k := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose]
  exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans (dvd_mul_left _ _)

theorem targetDivisor_le (x k b : ℕ) : targetDivisor x k b ≤ (x + k) ^ k := by
  have h : 0 < (x + 1).ascFactorial k := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (Nat.le_add_left _ _))
  exact (Nat.le_of_dvd h (targetDivisor_dvd x k b)).trans (Nat.ascFactorial_le_pow_add x k)

noncomputable def excluded (D x d : ℕ) : ℕ :=
  D * x * ((rising (1 : ℤ) d).derivative.eval (x : ℤ)).natAbs

theorem excluded_pos {D x d : ℕ} (hD : 0 < D) (hx : 0 < x) (hd : 0 < d) :
    0 < excluded D x d := by
  have h := eval_derivative_rising_pos (Int.natCast_nonneg x) hd
  exact Nat.mul_pos (Nat.mul_pos hD hx) (Int.natAbs_pos.mpr h.ne')

theorem not_dvd_excluded {ℓ D x d : ℕ} (h : ¬ℓ ∣ excluded D x d) :
    (¬ℓ ∣ D) ∧ (¬ℓ ∣ x) ∧ ¬ (ℓ : ℤ) ∣ (rising (1 : ℤ) d).derivative.eval (x : ℤ) := by
  refine ⟨fun hD => h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hD _) _),
    fun hx => h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx _) _), ?_⟩
  intro hd
  exact h (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)) _)

lemma log_divisor_le {D x k : ℕ} (hk : 2 ≤ k) (hx : k ≤ x) (hD : 0 < D)
    (hD' : D ≤ (x + k) ^ k) :
    log D ≤ 2 * k * log x := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx' : (k : ℝ) ≤ x := by exact_mod_cast hx
  have h₁ := Real.log_le_log (show (0 : ℝ) < D by positivity)
    ((Nat.cast_le (α := ℝ)).mpr hD')
  push_cast at h₁
  rw [Real.log_pow] at h₁
  have h₂ := Real.log_le_log (show (0 : ℝ) < x + k by linarith)
    (show (x : ℝ) + k ≤ (x : ℝ) ^ 2 by nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at h₂
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k)]

theorem log_excluded_le {D x k d : ℕ} (hk : 2 ≤ k) (hx : k ≤ x) (hd : 0 < d)
    (hdk : d ≤ k) (hD : 0 < D) (hD' : D ≤ (x + k) ^ k) :
    log (excluded D x d) ≤ 6 * k * log x := by
  have hx₀ : 0 < x := by omega
  have h₁ := log_divisor_le hk hx hD hD'
  have h₂ := log_eval_derivative_le_mul (show 2 ≤ (x : ℤ) by omega) hd (by omega)
  rw [Int.cast_natCast] at h₂
  have h₃ : (d : ℝ) ≤ k := by exact_mod_cast hdk
  have h₄ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h₅ := eval_derivative_rising_pos (Int.natCast_nonneg x) hd
  have he : (((rising (1 : ℤ) d).derivative.eval (x : ℤ)).natAbs : ℝ) =
      (((rising (1 : ℤ) d).derivative.eval (x : ℤ) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos h₅]
  rw [excluded, Nat.cast_mul, Nat.cast_mul, he,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right h₃ (Real.log_natCast_nonneg x),
    mul_le_mul_of_nonneg_right h₄ (Real.log_natCast_nonneg x)]

theorem eventually_size_controls (U : ℕ) (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ (x : ℕ) (H : ℝ), k ≤ x → k * log x ≤ H →
      k * log k ≤ H ∧ (U : ℝ) * k ≤ H ∧ B ≤ H := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop U, ht.eventually_ge_atTop B]
    with k hk hu hb
  intro x H hx hH
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := Real.log_le_log (show (0 : ℝ) < k by linarith)
    ((Nat.cast_le (α := ℝ)).mpr hx)
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)).trans hH
  refine ⟨h₂, ?_, ?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)).trans h₂
  · exact hb.trans ((le_mul_of_one_le_left (Real.log_natCast_nonneg k) hk').trans h₂)

end Consecutive.Fibre
end
end FileFibreExclusions
