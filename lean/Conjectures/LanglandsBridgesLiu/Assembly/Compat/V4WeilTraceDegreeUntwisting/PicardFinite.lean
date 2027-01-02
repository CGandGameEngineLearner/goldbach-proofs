-- Adapted from community proof Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting.PicardFinite.
-- Source revision da4c652d57551e422ac6a4b3a34e0672214c5ec9, original SHA256 bb2f2bd1392a524beae7d026de4d397bab5851ee606fa960f815ae47a3c02309.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

/-!
Finiteness of degree-zero divisor classes (finite Picard group) for global
function fields, yielding:
1. `V4WTDU.idele_degree_zero_torsion_hom`: every unramified principal-trivial
   homomorphism from the ideles to a torsion-free abelian group `Fin m → ℤ`
   vanishes on degree-zero ideles.
2. `V4WTDU.idele_hom_factors_through_degree`: every such homomorphism factors
   linearly through `LB4Liuxiv.FunctionFieldIdeleDegree.degree` over `ℚ`.
3. `V4WTDU.exists_isGlobalFunctionField_const`: constructs the exact finite
   constant subfield `K₀` of a `[FunctionField (ZMod p) L]` and proves
   `LB4Liuxiv.IsGlobalFunctionField K₀ L`.
-/

namespace V4WTDU
noncomputable section

open LB4Liuxiv
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open LB4Liuxiv.FunctionFieldIdeleDegree
open LB4Liuxiv.PrincipalAdeleDiscreteness
open LB4Liuxiv.FunctionFieldRiemannRochBounds
open LB4Liuxiv.FunctionFieldPrincipalDegree

section DivisorFiniteness

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem single_bound (v : GlobalFunctionFieldPlace k F)
    (D : GlobalFunctionFieldPlace k F →₀ ℤ) (hD : 0 ≤ D) :
    (v.degree : ℤ) * D v ≤ weighted D := by
  by_cases hv : v ∈ D.support
  · rw [weighted_apply]
    exact Finset.single_le_sum (f := fun w => (w.degree : ℤ) * D w)
      (fun w _ => mul_nonneg (Int.natCast_nonneg _) (hD w)) hv
  · rw [Finsupp.notMem_support_iff.mp hv, mul_zero, weighted_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (Int.natCast_nonneg _) (hD w)

private theorem degree_bound (v : GlobalFunctionFieldPlace k F)
    (D : GlobalFunctionFieldPlace k F →₀ ℤ)
    (hD : 0 ≤ D) (hv : v ∈ D.support) :
    (v.degree : ℤ) ≤ weighted D := by
  have hp : 0 < D v := lt_of_le_of_ne (hD v) (Finsupp.mem_support_iff.mp hv).symm
  have hb := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hp)
    (Int.natCast_nonneg v.degree)
  rw [zero_add, mul_one] at hb
  exact hb.trans (single_bound v D hD)

private theorem frobenius_difference_ne_zero {x : F} (hx : Transcendental k x)
    {m : ℕ} (hm : 1 < m) : x ^ m - x ≠ 0 := by
  intro he
  have he' : (Polynomial.X : Polynomial k) ^ m = Polynomial.X := by
    apply transcendental_iff_injective.mp hx
    rw [Polynomial.aeval_X_pow, Polynomial.aeval_X]
    exact sub_eq_zero.mp he
  have := congrArg Polynomial.natDegree he'
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at this
  exact hm.ne' this

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
include h

private theorem residue_pow (v : GlobalFunctionFieldPlace k F) (a : v.residueField) :
    a ^ (Nat.card k ^ v.degree) = a := by
  have : Finite k := h.1
  have := finiteDimensional_residueField v h
  have : Finite v.residueField := Module.finite_of_finite k
  let _ := Fintype.ofFinite v.residueField
  have hc : Nat.card v.residueField = Nat.card k ^ v.degree :=
    Module.natCard_eq_pow_finrank (K := k)
  rw [← hc, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card _

private theorem frobenius_difference_small (v : GlobalFunctionFieldPlace k F)
    {x : F} (hx : x ∈ v.valSubring) :
    v.valSubring.valuation (x ^ (Nat.card k ^ v.degree) - x) < 1 := by
  let a : v.valSubring := ⟨x, hx⟩
  apply (v.valSubring.valuation_lt_one_iff (a ^ (Nat.card k ^ v.degree) - a)).mp
  apply (IsLocalRing.residue_eq_zero_iff _).mp
  rw [map_sub, map_pow, residue_pow h v, sub_self]

private theorem finite_places_degree_of_transcendental {x : F} (hx : Transcendental k x)
    (n : ℕ) (hn : 0 < n) :
    {w : GlobalFunctionFieldPlace k F | w.degree = n}.Finite := by
  have : Finite k := h.1
  have hm : 1 < Nat.card k ^ n := one_lt_pow₀ Finite.one_lt_card hn.ne'
  refine ((finite_not_mem_valSubring h x hx.ne_zero).union
    (finite_valuation_ne_one h _ (frobenius_difference_ne_zero hx hm))).subset ?_
  intro w hw
  by_cases hg : x ∈ w.valSubring
  · refine Or.inr ?_
    change w.valSubring.valuation (x ^ (Nat.card k ^ n) - x) ≠ 1
    rw [← show w.degree = n from hw]
    exact (frobenius_difference_small h w hg).ne
  · exact Or.inl hg

private theorem finite_places_degree (n : ℕ) :
    {w : GlobalFunctionFieldPlace k F | w.degree = n}.Finite := by
  by_cases hn : 0 < n
  · exact finite_places_degree_of_transcendental h (parameter_transcendental k F h) n hn
  refine Set.finite_empty.subset ?_
  intro w hw
  exact False.elim (hn ((show w.degree = n from hw) ▸ degree_pos w h))

private theorem finite_places_le (n : ℕ) :
    {w : GlobalFunctionFieldPlace k F | w.degree ≤ n}.Finite := by
  refine ((Set.finite_Iic n).biUnion (fun i _ => finite_places_degree h i)).subset ?_
  intro w hw
  exact Set.mem_biUnion hw rfl

private theorem coeff_bound (v : GlobalFunctionFieldPlace k F)
    (D : GlobalFunctionFieldPlace k F →₀ ℤ) (hD : 0 ≤ D) :
    D v ≤ weighted D := by
  have hb := mul_le_mul_of_nonneg_right
    (show 1 ≤ (v.degree : ℤ) from Int.natCast_pos.mpr (degree_pos v h))
    (show 0 ≤ D v from hD v)
  rw [one_mul] at hb
  exact hb.trans (single_bound v D hD)

private theorem finite_effective_le (N : ℤ) :
    {E : GlobalFunctionFieldPlace k F →₀ ℤ | 0 ≤ E ∧ weighted E ≤ N}.Finite := by
  let S := {w : GlobalFunctionFieldPlace k F | w.degree ≤ N.toNat}
  have : Finite S := (finite_places_le h N.toNat).to_subtype
  let f := fun E : GlobalFunctionFieldPlace k F →₀ ℤ => fun i : S => E i.val
  have hz (E : GlobalFunctionFieldPlace k F →₀ ℤ) (he : 0 ≤ E ∧ weighted E ≤ N)
      (w : GlobalFunctionFieldPlace k F) (hw : w ∉ S) : E w = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hm
    have hb := (degree_bound w E he.1 hm).trans he.2
    apply hw
    change w.degree ≤ N.toNat
    omega
  refine Set.Finite.of_injOn (f := f) ?_ ?_
    (Set.Finite.pi (fun _ : S => Set.finite_Icc 0 N))
  · intro E he w _
    exact ⟨he.1 w.val, (coeff_bound h w.val E he.1).trans he.2⟩
  · intro E he B hb heq
    ext w
    by_cases hw : w ∈ S
    · exact congrFun heq ⟨w, hw⟩
    · rw [hz E he w hw, hz B hb w hw]

end DivisorFiniteness

section UniformRiemannBound

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F)

private theorem ell_pos_iff (D : GlobalFunctionFieldPlace k F →₀ ℤ) :
    0 < ell h D ↔ ∃ x : Fˣ, 0 ≤ D + divisor h (diagonalUnitsEmbedding h x) := by
  have := space_finiteDimensional h D
  rw [ell, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx, hne⟩
    exact ⟨Units.mk0 x hne, (mem_space_unit h D (Units.mk0 x hne)).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x.val, (mem_space_unit h D x).mpr hx, x.ne_zero⟩

/-- Uniform upper bound on the Riemann defect across all divisors. -/
private theorem exists_defect_bound :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ D : GlobalFunctionFieldPlace k F →₀ ℤ, defect h D ≤ C := by
  have ht : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) :=
    parameter_transcendental k F h
  let t : Fˣ := Units.mk0 _ ht.ne_zero
  let P : GlobalFunctionFieldPlace k F →₀ ℤ := -divisor h (diagonalUnitsEmbedding h t) ⊔ 0
  let Z : GlobalFunctionFieldPlace k F →₀ ℤ := divisor h (diagonalUnitsEmbedding h t) ⊔ 0
  have hsplit : divisor h (diagonalUnitsEmbedding h t) = Z - P := by
    ext v
    simp only [Z, P, Finsupp.sub_apply, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]
    omega
  have hZP : weighted Z = weighted P := by
    have hp0 : degree h (diagonalUnitsEmbedding h t) = 0 := degree_principal h t
    rw [degree, hsplit, map_sub] at hp0
    omega
  have : FunctionField k F := h.2.2.1
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have ht' : Transcendental k t.val := ht
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht'
  have hP_eq : weighted P = (Module.finrank (IntermediateField.adjoin k {t.val}) F : ℤ) :=
    le_antisymm (hZP ▸ zero_upper_bound h t ht') (pole_lower_bound h t ht')
  have hd_pos : 0 < Module.finrank (IntermediateField.adjoin k {t.val}) F :=
    Module.finrank_pos
  obtain ⟨E, hE, hgrowth⟩ := pole_growth h t ht'
  have hE_nonneg : 0 ≤ weighted E := by
    rw [weighted_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (Int.natCast_nonneg _) (hE w)
  refine ⟨1 + weighted E, by omega, fun D => ?_⟩
  let B : GlobalFunctionFieldPlace k F →₀ ℤ := D ⊔ 0
  have hB : 0 ≤ B := le_sup_right
  let n : ℕ := (weighted B).toNat + 1
  let S : GlobalFunctionFieldPlace k F →₀ ℤ := E + n • P
  have hn_le : n ≤ ell h S := by
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * Module.finrank (IntermediateField.adjoin k {t.val}) F :=
        Nat.mul_le_mul_left n hd_pos
      _ ≤ ell h S := hgrowth n
  have hu := ell_le_of_le h (S - B) S (sub_le_self S hB)
  rw [map_sub] at hu
  have hBn : weighted B ≤ ((weighted B).toNat : ℤ) := Int.self_le_toNat _
  have hpos : 0 < ell h (S - B) := by
    have : (n : ℤ) = ((weighted B).toNat : ℤ) + 1 := by simp [n]
    omega
  obtain ⟨u, hu'⟩ := (ell_pos_iff h (S - B)).mp hpos
  have hDS : D ≤ S + divisor h (diagonalUnitsEmbedding h u) := by
    refine le_trans (show D ≤ B from le_sup_left) ?_
    rw [sub_add_eq_add_sub] at hu'
    exact sub_nonneg.mp hu'
  have hmono := defect_mono h D (S + divisor h (diagonalUnitsEmbedding h u)) hDS
  rw [defect_principal_translate, degree_principal, add_zero] at hmono
  have hS_bound : defect h S ≤ 1 + weighted E := by
    have hg : (n : ℤ) * (Module.finrank (IntermediateField.adjoin k {t.val}) F : ℤ) ≤
        (ell h (E + n • P) : ℤ) := by
      exact_mod_cast hgrowth n
    change 1 + weighted (E + n • P) - (ell h (E + n • P) : ℤ) ≤ 1 + weighted E
    rw [map_add, map_nsmul, nsmul_eq_mul, hP_eq]
    omega
  exact hmono.trans hS_bound

/-- Every divisor of sufficiently large degree has an effective principal translate. -/
private theorem exists_effective_translate_above :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ D : GlobalFunctionFieldPlace k F →₀ ℤ,
      C ≤ weighted D → ∃ x : Fˣ, 0 ≤ D + divisor h (diagonalUnitsEmbedding h x) := by
  obtain ⟨C, hC0, hC⟩ := exists_defect_bound h
  refine ⟨C, hC0, fun D hD => ?_⟩
  apply (ell_pos_iff h D).mp
  have hdef := hC D
  rw [defect] at hdef
  omega

end UniformRiemannBound

section IdeleHom

private theorem divisor_pow {k L : Type*} [Field k] [Field L] [Algebra k L] [Algebra (RatFunc k) L]
    (h : IsGlobalFunctionField k L) (a : (FunctionFieldAdeleRing k L)ˣ) (n : ℕ) :
    divisor h (a ^ n) = n • divisor h a := by
  induction n with
  | zero => rw [pow_zero, divisor_one, zero_smul]
  | succ n ih => rw [pow_succ, divisor_mul, ih, succ_nsmul]

private theorem degree_zpow {k L : Type*} [Field k] [Field L] [Algebra k L] [Algebra (RatFunc k) L]
    (h : IsGlobalFunctionField k L) (a : (FunctionFieldAdeleRing k L)ˣ) (n : ℤ) :
    degree h (a ^ n) = n * degree h a := by
  let dHom : (FunctionFieldAdeleRing k L)ˣ →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd (degree h x)
      map_one' := congrArg Multiplicative.ofAdd (degree_one h)
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (degree_mul h x y) }
  have := congrArg Multiplicative.toAdd (map_zpow dHom a n)
  simpa [dHom, toAdd_zpow, zsmul_eq_mul] using this

/-- Every unramified principal-trivial homomorphism from the ideles to
`Multiplicative (Fin m → ℤ)` vanishes on all degree-zero ideles. -/
theorem idele_degree_zero_torsion_hom
    {k L : Type} [Field k] [Field L] [Algebra k L] [Algebra (RatFunc k) L]
    (h : LB4Liuxiv.IsGlobalFunctionField k L)
    {m : ℕ}
    (φ : (LB4Liuxiv.FunctionFieldAdeleRing k L)ˣ →* Multiplicative (Fin m → ℤ))
    (hprin : ∀ x : Lˣ, φ (LB4Liuxiv.diagonalUnitsEmbedding h x) = 1)
    (hint : ∀ a : (LB4Liuxiv.FunctionFieldAdeleRing k L)ˣ,
      a ∈ LB4Liuxiv.FunctionFieldIdeleTopology.integralUnits k L → φ a = 1) :
    ∀ a : (LB4Liuxiv.FunctionFieldAdeleRing k L)ˣ,
      LB4Liuxiv.FunctionFieldIdeleDegree.degree h a = 0 → φ a = 1 := by
  intro a ha
  obtain ⟨C, hC0, heff⟩ := exists_effective_translate_above h
  obtain ⟨v₀⟩ := nonempty_place h
  let D₀ : GlobalFunctionFieldPlace k L →₀ ℤ := Finsupp.single v₀ C
  have hD₀_deg : C ≤ weighted D₀ := by
    rw [weighted_single]
    have hv : (1 : ℤ) ≤ (v₀.degree : ℤ) := Int.natCast_pos.mpr (degree_pos v₀ h)
    nlinarith
  have hstep : ∀ n : ℕ, ∃ u : Lˣ,
      0 ≤ (D₀ + n • divisor h a) + divisor h (diagonalUnitsEmbedding h u) := by
    intro n
    apply heff
    rw [map_add, map_nsmul, nsmul_eq_mul]
    change C ≤ weighted D₀ + (n : ℤ) * degree h a
    rw [ha, mul_zero, add_zero]
    exact hD₀_deg
  choose u hu using hstep
  let E : ℕ → GlobalFunctionFieldPlace k L →₀ ℤ :=
    fun n => (D₀ + n • divisor h a) + divisor h (diagonalUnitsEmbedding h (u n))
  let S : Set (GlobalFunctionFieldPlace k L →₀ ℤ) :=
    {D | 0 ≤ D ∧ weighted D ≤ weighted D₀}
  have hS_fin : S.Finite := finite_effective_le h (weighted D₀)
  have hE_mem : ∀ n : ℕ, E n ∈ S := by
    intro n
    refine ⟨hu n, ?_⟩
    simp only [E, map_add, map_nsmul, nsmul_eq_mul]
    change weighted D₀ + (n : ℤ) * degree h a + degree h (diagonalUnitsEmbedding h (u n)) ≤
      weighted D₀
    rw [ha, degree_principal, mul_zero, add_zero, add_zero]
  have : Finite S := hS_fin.to_subtype
  obtain ⟨n₁, n₂, hne, heq_sub⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨E n, hE_mem n⟩ : S))
  have heq : E n₁ = E n₂ := congrArg Subtype.val heq_sub
  clear heq_sub
  wlog hlt : n₁ < n₂ generalizing n₁ n₂
  · exact this n₂ n₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let r : ℕ := n₂ - n₁
  have hr_pos : 0 < r := Nat.sub_pos_of_lt hlt
  have hdiv_eq : divisor h (a ^ r) =
      divisor h (diagonalUnitsEmbedding h (u n₁ * (u n₂)⁻¹)) := by
    rw [divisor_pow, map_mul, map_inv, divisor_mul, divisor_inv]
    have hn : n₂ = n₁ + r := (Nat.add_sub_cancel' hlt.le).symm
    have hE12 : D₀ + n₁ • divisor h a + divisor h (diagonalUnitsEmbedding h (u n₁)) =
        D₀ + (n₁ + r) • divisor h a + divisor h (diagonalUnitsEmbedding h (u n₂)) := by
      simpa only [E, hn] using heq
    rw [add_nsmul] at hE12
    ext v
    have hv := DFunLike.congr_fun hE12 v
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, nsmul_eq_mul] at hv ⊢
    omega
  have hquot : a ^ r / diagonalUnitsEmbedding h (u n₁ * (u n₂)⁻¹) ∈ integralUnits k L :=
    (quotient_integral_iff h _ _).mpr hdiv_eq
  have hφ_pow : (φ a) ^ r = 1 := by
    have h1 := hint _ hquot
    rw [div_eq_mul_inv, map_mul, map_inv, map_pow, hprin, inv_one, mul_one] at h1
    exact h1
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  funext i
  have h2 := congrFun (congrArg Multiplicative.toAdd hφ_pow) i
  rw [toAdd_pow, toAdd_one, Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at h2
  exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hr_pos.ne')

/-- Every unramified principal-trivial homomorphism from the ideles to
`Multiplicative (Fin m → ℤ)` factors linearly over `ℚ` through idele degree. -/
theorem idele_hom_factors_through_degree
    {k L : Type} [Field k] [Field L] [Algebra k L] [Algebra (RatFunc k) L]
    (h : LB4Liuxiv.IsGlobalFunctionField k L)
    {m : ℕ}
    (φ : (LB4Liuxiv.FunctionFieldAdeleRing k L)ˣ →* Multiplicative (Fin m → ℤ))
    (hprin : ∀ x : Lˣ, φ (LB4Liuxiv.diagonalUnitsEmbedding h x) = 1)
    (hint : ∀ a : (LB4Liuxiv.FunctionFieldAdeleRing k L)ˣ,
      a ∈ LB4Liuxiv.FunctionFieldIdeleTopology.integralUnits k L → φ a = 1) :
    ∃ c : Fin m → ℚ, ∀ a : (LB4Liuxiv.FunctionFieldAdeleRing k L)ˣ, ∀ i : Fin m,
      (((φ a).toAdd i : ℤ) : ℚ) =
        (LB4Liuxiv.FunctionFieldIdeleDegree.degree h a : ℚ) * c i := by
  obtain ⟨v₀⟩ := nonempty_place h
  let a₀ : (FunctionFieldAdeleRing k L)ˣ := lift h (Finsupp.single v₀ 1)
  let d₀ : ℤ := degree h a₀
  have hd₀_eq : d₀ = (v₀.degree : ℤ) := by
    change weighted (divisor h (lift h (Finsupp.single v₀ 1))) = (v₀.degree : ℤ)
    rw [divisor_lift, weighted_single, mul_one]
  have hd₀_ne : (d₀ : ℚ) ≠ 0 := by
    rw [hd₀_eq]
    exact_mod_cast (degree_pos v₀ h).ne'
  refine ⟨fun i => (((φ a₀).toAdd i : ℤ) : ℚ) / (d₀ : ℚ), fun a i => ?_⟩
  let d : ℤ := degree h a
  let b : (FunctionFieldAdeleRing k L)ˣ := a ^ d₀ * a₀ ^ (-d)
  have hb_deg : degree h b = 0 := by
    change degree h (a ^ d₀ * a₀ ^ (-d)) = 0
    rw [degree_mul, degree_zpow, degree_zpow]
    change d₀ * d + (-d) * d₀ = 0
    ring
  have hφb : φ b = 1 := idele_degree_zero_torsion_hom h φ hprin hint b hb_deg
  have hlin : d₀ * (φ a).toAdd i + (-d) * (φ a₀).toAdd i = 0 := by
    have h1 := congrFun (congrArg Multiplicative.toAdd hφb) i
    simp only [b, map_mul, map_zpow, toAdd_mul, toAdd_zpow, toAdd_one,
      Pi.add_apply, zsmul_eq_mul, Pi.zero_apply] at h1
    exact h1
  have hlinQ : (d₀ : ℚ) * (((φ a).toAdd i : ℤ) : ℚ) =
      (d : ℚ) * (((φ a₀).toAdd i : ℤ) : ℚ) := by
    have hZ : d₀ * (φ a).toAdd i = d * (φ a₀).toAdd i := by linarith
    exact_mod_cast hZ
  calc (((φ a).toAdd i : ℤ) : ℚ)
      = ((d₀ : ℚ) * (((φ a).toAdd i : ℤ) : ℚ)) / (d₀ : ℚ) := by
        rw [mul_div_cancel_left₀ _ hd₀_ne]
    _ = ((d : ℚ) * (((φ a₀).toAdd i : ℤ) : ℚ)) / (d₀ : ℚ) := by rw [hlinQ]
    _ = (d : ℚ) * ((((φ a₀).toAdd i : ℤ) : ℚ) / (d₀ : ℚ)) := by rw [mul_div_assoc]

end IdeleHom

section ExactConstantField

private theorem algebraicClosure_finite
    (p : ℕ) [Fact p.Prime]
    (L : Type) [Field L] [Algebra (ZMod p) L] [Algebra (RatFunc (ZMod p)) L]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) L] [FunctionField (ZMod p) L] :
    Finite (algebraicClosure (ZMod p) L) := by
  classical
  let K₀ : IntermediateField (ZMod p) L := algebraicClosure (ZMod p) L
  let y : L := algebraMap (RatFunc (ZMod p)) L RatFunc.X
  have hy : Transcendental (ZMod p) y :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) L).injective).mpr
      RatFunc.transcendental_X
  have hyK : Transcendental K₀ y := hy.algebraicClosure
  let b := Module.Basis.ofVectorSpace (ZMod p) K₀
  have hli : LinearIndependent (RatFunc (ZMod p)) (fun i => (b i : L)) := by
    rw [linearIndependent_iff']
    intro s f hf j hj
    let D : Polynomial (ZMod p) := ∏ i ∈ s, (f i).denom
    have hD_ne : D ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero (f i)
    let q : _ → Polynomial (ZMod p) :=
      fun i => (f i).num * ∏ k ∈ s.erase i, (f k).denom
    have hq_eq : ∀ i ∈ s,
        algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D * f i =
          algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (q i) := by
      intro i hi
      have hD_split : D = (∏ k ∈ s.erase i, (f k).denom) * (f i).denom :=
        (Finset.prod_erase_mul s (fun k => (f k).denom) hi).symm
      have hden_ne :
          algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (f i).denom ≠ 0 := by
        simpa [map_zero] using
          (FaithfulSMul.algebraMap_injective (Polynomial (ZMod p)) (RatFunc (ZMod p))).ne_iff.mpr
            (RatFunc.denom_ne_zero (f i))
      have h1 : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (f i).denom * f i =
          algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (f i).num := by
        calc algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (f i).denom * f i
            = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (f i).denom *
                (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (f i).num /
                  algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (f i).denom) := by
              congr 1; exact (RatFunc.num_div_denom (f i)).symm
          _ = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (f i).num :=
              mul_div_cancel₀ _ hden_ne
      rw [hD_split, map_mul, mul_assoc, h1, ← map_mul, mul_comm]
    have haeval_eq : ∀ r : Polynomial (ZMod p),
        algebraMap (RatFunc (ZMod p)) L
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r) =
          Polynomial.aeval y r := by
      intro r
      have h1 : (algebraMap (RatFunc (ZMod p)) L).comp
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) =
          (Polynomial.aeval (R := ZMod p) y).toRingHom := by
        apply Polynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.aeval_C]
          have hc : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (Polynomial.C c) =
              algebraMap (ZMod p) (RatFunc (ZMod p)) c := rfl
          rw [hc, ← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) L c]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.aeval_X]
          rfl
      exact DFunLike.congr_fun h1 r
    have hrel : ∑ i ∈ s, Polynomial.aeval y (q i) * (b i : L) = 0 := by
      have hmul := congrArg
        (fun z : L => algebraMap (RatFunc (ZMod p)) L
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D) * z) hf
      rw [mul_zero, Finset.mul_sum] at hmul
      refine Eq.trans ?_ hmul
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, hq_eq i hi, haeval_eq]
    let Q : Polynomial K₀ :=
      ∑ i ∈ s, (q i).map (algebraMap (ZMod p) K₀) * Polynomial.C (b i)
    have hQ_eval : Polynomial.aeval y Q = 0 := by
      simp only [Q, map_sum, map_mul, Polynomial.aeval_C]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hrel
      congr 1
      rw [Polynomial.aeval_map_algebraMap]
    have hQ_zero : Q = 0 := by
      apply transcendental_iff_injective.mp hyK
      rw [hQ_eval, map_zero]
    have hqj_zero : q j = 0 := by
      ext d
      have hd : Polynomial.lcoeff K₀ d Q = 0 := by rw [hQ_zero, map_zero]
      simp only [Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_mul_C,
        Polynomial.coeff_map, ← Algebra.smul_def] at hd
      exact (linearIndependent_iff'.mp b.linearIndependent s
        (fun i => (q i).coeff d) hd j hj).trans (Polynomial.coeff_zero d).symm
    have hDf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D * f j = 0 := by
      rw [hq_eq j hj, hqj_zero, map_zero]
    have hD_rat_ne : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D ≠ 0 := by
      simpa [map_zero] using
        (FaithfulSMul.algebraMap_injective (Polynomial (ZMod p)) (RatFunc (ZMod p))).ne_iff.mpr
          hD_ne
    exact (mul_eq_zero.mp hDf).resolve_left hD_rat_ne
  have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) K₀) := hli.finite
  have : FiniteDimensional (ZMod p) K₀ := b.finiteDimensional_of_finite
  exact Module.finite_of_finite (ZMod p)

/-- Every `[FunctionField (ZMod p) L]` has a finite exact constant subfield `K₀`
(the algebraic closure of `ZMod p` in `L`) making `(K₀, L)` a global function field
in the sense of `LB4Liuxiv.IsGlobalFunctionField`. -/
theorem exists_isGlobalFunctionField_const
    (p : ℕ) [Fact p.Prime]
    (L : Type) [Field L] [Algebra (RatFunc (ZMod p)) L] [FunctionField (ZMod p) L] :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra K₀ L) (_ : Algebra (RatFunc K₀) L),
      LB4Liuxiv.IsGlobalFunctionField K₀ L := by
  classical
  let _ : CharP L p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) L).injective p
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  have : IsScalarTower (ZMod p) (RatFunc (ZMod p)) L :=
    IsScalarTower.of_algebraMap_eq fun a =>
      DFunLike.congr_fun
        (Subsingleton.elim (algebraMap (ZMod p) L)
          ((algebraMap (RatFunc (ZMod p)) L).comp (algebraMap (ZMod p) (RatFunc (ZMod p))))) a
  let K₀ : IntermediateField (ZMod p) L := algebraicClosure (ZMod p) L
  have hK₀_fin : Finite K₀ := algebraicClosure_finite p L
  let instK₀Field : Field ↥K₀ := inferInstance
  let instK₀Alg : Algebra ↥K₀ L := inferInstance
  let y : L := algebraMap (RatFunc (ZMod p)) L RatFunc.X
  have hy : Transcendental (ZMod p) y :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) L).injective).mpr
      RatFunc.transcendental_X
  have hyK : Transcendental K₀ y := hy.algebraicClosure
  let E : IntermediateField K₀ L := IntermediateField.adjoin K₀ ({y} : Set L)
  let D : IntermediateField (ZMod p) L := IntermediateField.adjoin (ZMod p) ({y} : Set L)
  have : FiniteDimensional D L := FunctionField.finiteDimensional_of_adjoin_transcendental hy
  have hfinE : FiniteDimensional E L := by
    have ht' : D ≤ E.restrictScalars (ZMod p) :=
      IntermediateField.adjoin_le_iff.mpr fun _ hx => IntermediateField.subset_adjoin _ _ hx
    let _ : Algebra D E := ((IntermediateField.inclusion ht').toRingHom : D →+* E).toAlgebra
    have : IsScalarTower D E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Module.Finite.of_restrictScalars_finite D E L
  let e : RatFunc K₀ ≃ₐ[K₀] E := RatFunc.algEquivOfTranscendental y hyK
  let instAlgRat : Algebra (RatFunc K₀) L := (E.val.comp e.toAlgHom).toRingHom.toAlgebra
  have htower : IsScalarTower K₀ (RatFunc K₀) L := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    exact (congrArg Subtype.val (e.commutes a)).symm
  have hff : FunctionField K₀ L := by
    change Module.Finite (RatFunc K₀) L
    obtain ⟨s, hs⟩ := hfinE.fg_top
    refine ⟨⟨s, eq_top_iff.mpr fun z _ => ?_⟩⟩
    have hz : z ∈ Submodule.span E (s : Set L) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction
      (fun x hx => Submodule.subset_span hx)
      (zero_mem _)
      (fun _ _ _ _ ha hb => add_mem ha hb)
      (fun a x _ hx => ?_) hz
    have hsmul : a • x = (e.symm a) • x := by
      rw [Algebra.smul_def, Algebra.smul_def]
      change a.val * x = (e (e.symm a)).val * x
      rw [e.apply_symm_apply]
    rw [hsmul]
    exact Submodule.smul_mem _ _ hx
  have hglobal : LB4Liuxiv.IsGlobalFunctionField K₀ L := by
    refine ⟨hK₀_fin, htower, hff, fun z hz => ?_⟩
    apply IntermediateField.mem_bot.mp
    rw [← algebraicClosure.algebraicClosure_eq_bot (ZMod p) L]
    exact mem_algebraicClosure_iff.mpr hz
  exact ⟨↥K₀, instK₀Field, instK₀Alg, instAlgRat, hglobal⟩

end ExactConstantField

end
end V4WTDU
