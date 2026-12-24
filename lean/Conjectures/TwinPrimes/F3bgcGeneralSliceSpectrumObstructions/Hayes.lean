import Conjectures.TwinPrimes.F3bgcFlatSliceShiftedPrimes
import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction
-- SPDX-License-Identifier: Apache-2.0

/-
SPDX-License-Identifier: Apache-2.0
Ray character preliminaries, adapted from the Goldbach-Proofs contributors'
FqF3tFrobeniusDiffTwoPointChowla character lemmas. Here the polynomial
sets are M and V, with the mixed bound supplied directly by FHayes.
-/
open Polynomial hiding map_div
open Finset FlatThree
open FqMonicThree FqMonicThree.TrueL FqMonicThree.RayApprox FqMonicThree.TracePolynomial
open FqMonicThree.Jet FqMonicThree.Twist GoldbachDesk.Hayes
open scoped Classical ComplexConjugate
noncomputable section
namespace GenRay

abbrev Base := ZMod 3
abbrev U (l : ℕ) := ↥(unitsAt Base l)
abbrev Modulus := {g : R // g.Monic}
abbrev GroupAt (g : Modulus) (l : ℕ) := (AdjoinRoot g.val)ˣ × U l
abbrev Char (g : Modulus) (l : ℕ) := GroupAt g l →* ℂˣ

noncomputable abbrev finiteGroup (g : Modulus) (l : ℕ) : Fintype (GroupAt g l) := by
  letI := (AdjoinRoot.powerBasis g.property.ne_zero).finite
  letI := Module.finite_of_finite Base (M := AdjoinRoot g.val)
  exact Fintype.ofFinite _

theorem md_eq (n : ℕ) : monicDegreePolys Base n = M n := by
  ext P
  rw [mem_monicDegreePolys_iff, mMem]

variable {g : Modulus}

noncomputable def ray {l : ℕ} (χ : Char g l) (P : R) : ℂ :=
  rayWeight Base g.val l χ P

theorem ray_monic {l : ℕ} (χ : Char g l) {P : R} (hp : P.Monic) (hc : IsCoprime P g.val) :
    ray χ P = ↑(χ (mixedRayAt Base l g.val ⟨P,hp,hc⟩)) := by
  rw [ray, rayWeight, dite_eq_left (show P.Monic ∧ IsCoprime P g.val from ⟨hp,hc⟩)]

theorem ray_bad {l : ℕ} (χ : Char g l) {P : R} (hc : ¬ IsCoprime P g.val) :
    ray χ P = 0 := by
  rw [ray, rayWeight, dite_eq_right (show ¬ (P.Monic ∧ IsCoprime P g.val) from fun h => hc h.2)]

theorem ray_mul {l : ℕ} (χ : Char g l) {P Q : R} (hp : P.Monic) (hq : Q.Monic) :
    ray χ (P * Q) = ray χ P * ray χ Q :=
  rayWeight_mul Base g.val l χ hp hq

theorem prime_sqrt {l : ℕ} {χ : Char g l} (hχ : χ ≠ 1) {n : ℕ} (hn : 0 < n) :
    ‖∑ P ∈ M n, (polyMangoldt Base P : ℂ) * ray χ P‖ ≤
      ((g.val.natDegree:ℝ) + l) * Real.sqrt ((3 : ℝ) ^ n) := by
  have h := FHayes.actual_hayes g.val g.property l n hn χ hχ
  rw [mixedLambda_eq_monic, md_eq, show Fintype.card Base = 3 from ZMod.card 3, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (g.val.natDegree+l) 1)
    (Real.sqrt_nonneg _))

theorem norm_ray {l : ℕ} (χ : Char g l) {P : R} (hp : P.Monic) : ‖ray χ P‖ ≤ 1 := by
  let := finiteGroup g l
  by_cases hc : IsCoprime P g.val
  · rw [ray_monic χ hp hc, norm_eval_character]
  rw [ray_bad χ hc, norm_zero]
  exact zero_le_one

theorem power_mass {n : ℕ} (hn : 0 < n) :
    (∑ P ∈ (M n).filter (fun P => ¬Irreducible P), (polyMangoldt Base P : ℝ)) ≤
      (n : ℝ) * Real.sqrt ((3 : ℝ) ^ n) := by
  have h := properPower_mass_le_sum Base n hn
  rw [md_eq, Nat.card_eq_fintype_card, show Fintype.card Base = 3 from ZMod.card 3] at h
  calc
    _ ≤ ∑ d ∈ Icc 1 (n / 2), (3 : ℝ) ^ d := by exact_mod_cast h
    _ ≤ ∑ _d ∈ Icc 1 (n / 2), Real.sqrt ((3 : ℝ) ^ n) := by
      refine sum_le_sum fun d hd => ?_
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by have := mem_Icc.mp hd; omega)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
      exact mul_le_mul_of_nonneg_right (by norm_cast; omega) (Real.sqrt_nonneg _)

noncomputable def chars (g : Modulus) (l : ℕ) : Finset (Char g l) := by
  letI := finiteGroup g l
  exact @univ _ (Fintype.ofFinite _)

theorem mem_chars {g : Modulus} {l : ℕ} (χ : Char g l) : χ ∈ chars g l := by
  let := finiteGroup g l
  exact @mem_univ _ (Fintype.ofFinite _) _

noncomputable def volume (g : Modulus) (l : ℕ) : ℝ :=
  @Fintype.card _ (finiteGroup g l)

theorem volume_ge_one (g : Modulus) (l : ℕ) : 1 ≤ volume g l := by
  let := finiteGroup g l
  unfold volume
  exact_mod_cast Fintype.card_pos (α := GroupAt g l)

theorem volume_pos (g : Modulus) (l : ℕ) : 0 < volume g l :=
  lt_of_lt_of_le zero_lt_one (volume_ge_one g l)

theorem jet_fiber {n l : ℕ} {P Q : R} (hp : P ∈ M n) (hq : Q ∈ M n) :
    reciprocalAt Base l Q (mMem.mp hq).1 = reciprocalAt Base l P (mMem.mp hp).1 ↔
      Q - P ∈ V (n - l) := by
  have hiff : ∀ a b : U l, a = b ↔ (a.1 : TruncAt Base l) = (b.1 : TruncAt Base l) :=
    fun _ _ => ⟨fun h => h ▸ rfl, fun h => Subtype.ext (Units.ext h)⟩
  rw [hiff, reciprocalAt_val, reciprocalAt_val, classAt, AdjoinRoot.mk_eq_mk, X_pow_dvd_iff,
    vMem, degree_lt_iff_coeff_zero]
  have hr (m : ℕ) (hm : m ≤ n) :
      (Q.reverse - P.reverse).coeff m = (Q - P).coeff (n - m) := by
    rw [coeff_sub, coeff_reverse, coeff_reverse, (mMem.mp hq).2, (mMem.mp hp).2,
      revAt_le hm, coeff_sub]
  have hs (m : ℕ) (hm : n < m) : (Q.reverse - P.reverse).coeff m = 0 := by
    rw [coeff_sub, coeff_reverse, coeff_reverse, (mMem.mp hq).2, (mMem.mp hp).2,
      revAt_eq_self_of_lt hm, ← coeff_sub]
    exact coeff_eq_zero_of_degree_lt ((vMem.mp (mSub hq hp)).trans (WithBot.coe_lt_coe.mpr hm))
  constructor
  · intro h m hm
    by_cases hn : m ≤ n
    · have hw := h (n - m) (by omega)
      rwa [hr _ (Nat.sub_le _ _), Nat.sub_sub_self hn] at hw
    exact coeff_eq_zero_of_degree_lt ((vMem.mp (mSub hq hp)).trans (WithBot.coe_lt_coe.mpr
      (show n < m by omega)))
  · intro h m hm
    by_cases hn : m ≤ n
    · rw [hr m hn]
      exact h _ (by omega)
    exact hs _ (by omega)

theorem dual_sum {g : Modulus} {l : ℕ} (a b : GroupAt g l) :
    (∑ χ ∈ chars g l, conj (χ a : ℂ) * (χ b : ℂ)) =
      if b = a then (volume g l : ℂ) else 0 := by
  let := finiteGroup g l
  have h : ∀ χ : Char g l, conj (χ a : ℂ) * (χ b : ℂ) = (χ (b / a) : ℂ) := by
    intro χ
    rw [map_div, Units.val_div_eq_div_val, div_eq_mul_inv,
      Complex.inv_eq_conj (norm_eval_character χ a), mul_comm]
  simp_rw [h]
  rw [volume,Complex.ofReal_natCast]
  simpa only [div_eq_one] using! dual_orthogonality (b / a)

theorem mixed_eq (g : Modulus) {n : ℕ} (l : ℕ) {P Q : R} (hp : P ∈ M n) (hq : Q ∈ M n)
    (hc : IsCoprime P g.val) (hd : IsCoprime Q g.val) :
    mixedRayAt Base l g.val ⟨Q,(mMem.mp hq).1,hd⟩ =
      mixedRayAt Base l g.val ⟨P,(mMem.mp hp).1,hc⟩ ↔
      g.val ∣ Q - P ∧ Q - P ∈ V (n-l) := by
  have hu : ∀ a b : (AdjoinRoot g.val)ˣ, a = b ↔ (a : AdjoinRoot g.val) = (b : AdjoinRoot g.val) :=
    fun _ _ => ⟨fun h => h ▸ rfl, Units.ext⟩
  change (residueUnit Base Q g.val hd, reciprocalAt Base l Q (mMem.mp hq).1) =
    (residueUnit Base P g.val hc, reciprocalAt Base l P (mMem.mp hp).1) ↔ _
  rw [Prod.mk.injEq, hu, residueUnit_val,residueUnit_val,AdjoinRoot.mk_eq_mk,jet_fiber hp hq]

end GenRay
