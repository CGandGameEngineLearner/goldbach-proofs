-- Adapted from community proof Conjectures.LanglandsBridges.V4RemoveFiniteCentralCharacter.PicardCompact.
-- Source revision 5e523a54c5ddaa4a4edeeb699cae2b2a4b769e27, original SHA256 b23d81d25d9d83e895562ea3932a42579ab1f572f646836c42e19be98a0bab53.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

namespace V4ICCDL
noncomputable section

open Filter Topology
open scoped BigOperators Classical RestrictedProduct
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open LB4Liuxiv.FunctionFieldIdeleDegree
open LB4Liuxiv.PrincipalAdeleDiscreteness
open LB4Liuxiv.FunctionFieldRiemannRochBounds
open LB4Liuxiv.FunctionFieldPrincipalDegree

/-!
Public Picard-group finiteness, constant-unit characterization of zero-divisor
elements, and adelic compact coset-cover lemmas for global function fields.

Provides:
1. `V4ICCDL.finite_picard_zero`: finitely many degree-zero divisor representatives
   cover every degree-zero divisor modulo principal divisors.
2. `V4ICCDL.unit_of_divisor_zero`: every nonzero function with zero divisor is
   a constant unit in `kˣ`.
3. `V4ICCDL.isCompact_center_integral`: in a restricted product with compact open
   integral subgroups `K v`, the integral center `K_Z` is compact.
4. `V4ICCDL.exists_finset_coset_reps_two_step`: two-step finite-fiber quotient
   finiteness lemma turning `(Pic^0)^s` + constant cocycle finiteness into a
   finite compact cover `T0`.
-/

section PicardZero

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

lemma single_place_le_weighted (v : GlobalFunctionFieldPlace k F)
    (D : GlobalFunctionFieldPlace k F →₀ ℤ) (hD : 0 ≤ D) :
    (v.degree : ℤ) * D v ≤ weighted D := by
  by_cases hv : v ∈ D.support
  · rw [weighted_apply]
    exact Finset.single_le_sum (f := fun w => (w.degree : ℤ) * D w)
      (fun w _ => mul_nonneg (Int.natCast_nonneg _) (hD w)) hv
  · rw [Finsupp.notMem_support_iff.mp hv, mul_zero, weighted_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (Int.natCast_nonneg _) (hD w)

lemma degree_le_weighted_of_mem_support (v : GlobalFunctionFieldPlace k F)
    (D : GlobalFunctionFieldPlace k F →₀ ℤ)
    (hD : 0 ≤ D) (hv : v ∈ D.support) :
    (v.degree : ℤ) ≤ weighted D := by
  have hp : 0 < D v := lt_of_le_of_ne (hD v) (Finsupp.mem_support_iff.mp hv).symm
  have hb := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hp)
    (Int.natCast_nonneg v.degree)
  rw [zero_add, mul_one] at hb
  exact hb.trans (single_place_le_weighted v D hD)

lemma frobenius_sub_ne_zero_of_transcendental {x : F} (hx : Transcendental k x)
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

lemma finite_places_of_degree_le (n : ℕ) :
    {w : GlobalFunctionFieldPlace k F | w.degree ≤ n}.Finite := by
  have : Finite k := h.1
  have hdeg : ∀ m : ℕ, {w : GlobalFunctionFieldPlace k F | w.degree = m}.Finite := by
    intro m
    by_cases hm : 0 < m
    · have ht : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) :=
        parameter_transcendental k F h
      have hqm : 1 < Nat.card k ^ m := one_lt_pow₀ Finite.one_lt_card hm.ne'
      refine ((finite_not_mem_valSubring h _ ht.ne_zero).union
        (finite_valuation_ne_one h _ (frobenius_sub_ne_zero_of_transcendental ht hqm))).subset ?_
      intro w hw
      by_cases hg : algebraMap (RatFunc k) F RatFunc.X ∈ w.valSubring
      · refine Or.inr ?_
        have hres : Finite w.residueField := by
          have := finiteDimensional_residueField w h
          exact Module.finite_of_finite k
        let _ := Fintype.ofFinite w.residueField
        have hc : Nat.card w.residueField = Nat.card k ^ w.degree :=
          Module.natCard_eq_pow_finrank (K := k)
        let a : w.valSubring := ⟨algebraMap (RatFunc k) F RatFunc.X, hg⟩
        have hlt : w.valSubring.valuation
            ((algebraMap (RatFunc k) F RatFunc.X) ^ (Nat.card k ^ w.degree) -
              algebraMap (RatFunc k) F RatFunc.X) < 1 := by
          apply (w.valSubring.valuation_lt_one_iff (a ^ (Nat.card k ^ w.degree) - a)).mp
          apply (IsLocalRing.residue_eq_zero_iff _).mp
          rw [map_sub, map_pow, ← hc, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
        change w.valSubring.valuation _ ≠ 1
        rw [← show w.degree = m from hw]
        exact hlt.ne
      · exact Or.inl hg
    · refine Set.finite_empty.subset fun w hw => ?_
      exact False.elim (hm ((show w.degree = m from hw) ▸ degree_pos w h))
  refine ((Set.finite_Iic n).biUnion (fun i _ => hdeg i)).subset ?_
  intro w hw
  exact Set.mem_biUnion hw rfl

lemma finite_effective_divisors_le (N : ℤ) :
    {E : GlobalFunctionFieldPlace k F →₀ ℤ | 0 ≤ E ∧ weighted E ≤ N}.Finite := by
  let S := {w : GlobalFunctionFieldPlace k F | w.degree ≤ N.toNat}
  have : Finite S := (finite_places_of_degree_le h N.toNat).to_subtype
  let f := fun E : GlobalFunctionFieldPlace k F →₀ ℤ => fun i : S => E i.val
  have hz (E : GlobalFunctionFieldPlace k F →₀ ℤ) (he : 0 ≤ E ∧ weighted E ≤ N)
      (w : GlobalFunctionFieldPlace k F) (hw : w ∉ S) : E w = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hm
    have hb := (degree_le_weighted_of_mem_support w E he.1 hm).trans he.2
    apply hw
    change w.degree ≤ N.toNat
    omega
  have hcb (v : GlobalFunctionFieldPlace k F) (E : GlobalFunctionFieldPlace k F →₀ ℤ)
      (hE : 0 ≤ E) : E v ≤ weighted E := by
    have hb := mul_le_mul_of_nonneg_right
      (show 1 ≤ (v.degree : ℤ) from Int.natCast_pos.mpr (degree_pos v h)) (hE v)
    rw [one_mul] at hb
    exact hb.trans (single_place_le_weighted v E hE)
  refine Set.Finite.of_injOn (f := f) ?_ ?_
    (Set.Finite.pi (fun _ : S => Set.finite_Icc 0 N))
  · intro E he w _
    exact ⟨he.1 w.val, (hcb w.val E he.1).trans he.2⟩
  · intro E he B hb heq
    ext w
    by_cases hw : w ∈ S
    · exact congrFun heq ⟨w, hw⟩
    · rw [hz E he w hw, hz B hb w hw]

lemma ell_pos_iff_exists_unit (D : GlobalFunctionFieldPlace k F →₀ ℤ) :
    0 < ell h D ↔ ∃ x : Fˣ, 0 ≤ D + divisor h (diagonalUnitsEmbedding h x) := by
  have := space_finiteDimensional h D
  rw [ell, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx, hne⟩
    exact ⟨Units.mk0 x hne, (mem_space_unit h D (Units.mk0 x hne)).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x.val, (mem_space_unit h D x).mpr hx, x.ne_zero⟩

lemma exists_effective_principal_translate :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ D : GlobalFunctionFieldPlace k F →₀ ℤ,
      C ≤ weighted D → ∃ x : Fˣ, 0 ≤ D + divisor h (diagonalUnitsEmbedding h x) := by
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
  have hdef : ∀ D : GlobalFunctionFieldPlace k F →₀ ℤ, defect h D ≤ 1 + weighted E := by
    intro D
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
    obtain ⟨u, hu'⟩ := (ell_pos_iff_exists_unit h (S - B)).mp hpos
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
  refine ⟨1 + weighted E, by omega, fun D hD => ?_⟩
  apply (ell_pos_iff_exists_unit h D).mp
  have h1 := hdef D
  rw [defect] at h1
  omega

/-- Finiteness of the degree-zero Picard group: there is a finite set `R` of
degree-zero divisors such that every degree-zero divisor equals some `r ∈ R`
plus a principal divisor. -/
theorem finite_picard_zero :
    ∃ R : Finset (GlobalFunctionFieldPlace k F →₀ ℤ),
      (∀ r ∈ R, weighted r = 0) ∧
      ∀ D : GlobalFunctionFieldPlace k F →₀ ℤ, weighted D = 0 →
        ∃ r ∈ R, ∃ x : Fˣ, D = r + divisor h (diagonalUnitsEmbedding h x) := by
  obtain ⟨C, hC0, hC⟩ := exists_effective_principal_translate h
  have ht : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) :=
    parameter_transcendental k F h
  let t : Fˣ := Units.mk0 _ ht.ne_zero
  let P : GlobalFunctionFieldPlace k F →₀ ℤ := -divisor h (diagonalUnitsEmbedding h t) ⊔ 0
  have hP_pos : 0 < weighted P := by
    have : FunctionField k F := h.2.2.1
    have : IsScalarTower k (RatFunc k) F := h.2.1
    have : FiniteDimensional (IntermediateField.adjoin k {t.val}) F :=
      FunctionField.finiteDimensional_of_adjoin_transcendental ht
    have hlb : (Module.finrank (IntermediateField.adjoin k {t.val}) F : ℤ) ≤ weighted P :=
      pole_lower_bound h t ht
    have hfp : 0 < Module.finrank (IntermediateField.adjoin k {t.val}) F := Module.finrank_pos
    omega
  let n0 : ℕ := C.toNat + 1
  let D0 : GlobalFunctionFieldPlace k F →₀ ℤ := n0 • P
  have hD0_ge : C ≤ weighted D0 := by
    rw [show weighted D0 = (n0 : ℤ) * weighted P by simp [D0, map_nsmul]]
    have h1 : C ≤ (n0 : ℤ) := by
      have := Int.self_le_toNat C
      simp only [n0]
      omega
    exact h1.trans (le_mul_of_one_le_right (by positivity) (by omega))
  let N : ℤ := weighted D0
  let Seff : Set (GlobalFunctionFieldPlace k F →₀ ℤ) :=
    {E | 0 ≤ E ∧ weighted E ≤ N}
  have hSeff_fin : Seff.Finite := finite_effective_divisors_le h N
  let R : Finset (GlobalFunctionFieldPlace k F →₀ ℤ) :=
    (hSeff_fin.toFinset.filter fun E => weighted E = N).image (fun E => E - D0)
  refine ⟨R, ?_, ?_⟩
  · intro r hr
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hr
    have hEw : weighted E = N := (Finset.mem_filter.mp hE).2
    rw [map_sub, hEw]
    exact sub_self N
  · intro D hDw
    have hD_ge : C ≤ weighted (D + D0) := by
      rw [map_add, hDw, zero_add]
      exact hD0_ge
    obtain ⟨u, hu⟩ := hC (D + D0) hD_ge
    let E : GlobalFunctionFieldPlace k F →₀ ℤ :=
      D + D0 + divisor h (diagonalUnitsEmbedding h u)
    have hEw : weighted E = N := by
      simp only [E, map_add, hDw, zero_add]
      have hp0 : weighted (divisor h (diagonalUnitsEmbedding h u)) = 0 := degree_principal h u
      rw [hp0, add_zero]
    have hE_mem : E ∈ hSeff_fin.toFinset.filter (fun E => weighted E = N) := by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨hu, hEw.le⟩, hEw⟩
    refine ⟨E - D0, Finset.mem_image.mpr ⟨E, hE_mem, rfl⟩, u⁻¹, ?_⟩
    rw [map_inv, divisor_inv]
    simp only [E]
    abel

/-- Every nonzero function with trivial divisor is a constant unit in `kˣ`. -/
theorem unit_of_divisor_zero (x : Fˣ)
    (hx : divisor h (diagonalUnitsEmbedding h x) = 0) :
    ∃ a : kˣ, x = constantUnits k F a := by
  have hint : diagonalUnitsEmbedding h x ∈ integralUnits k F :=
    (divisor_eq_zero_iff h _).mp hx
  have hmem : diagonalUnitsEmbedding h x ∈
      (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ) ∩
        (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) :=
    ⟨⟨x, rfl⟩, hint⟩
  rw [integral_principalIdeles h] at hmem
  obtain ⟨a, ha⟩ := hmem
  exact ⟨a, (diagonalUnitsEmbedding_injective h ha).symm⟩

end PicardZero

section CompactCosets

/-- In a restricted product `A = ∏'_v (H v, K v)` where each `K v` is compact and open
and each `H v` is Hausdorff, the integral subgroup `K_all = {x | ∀ v, x v ∈ K v}` is compact. -/
theorem isCompact_integral_restrictedProduct {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (K : ∀ i, Subgroup (G i))
    (hK_comp : ∀ i, IsCompact (K i : Set (G i))) :
    IsCompact {x : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite |
      ∀ i, x i ∈ K i} := by
  have : ∀ i, CompactSpace (K i) := fun i => isCompact_iff_compactSpace.mp (hK_comp i)
  let emb : (∀ i, K i) → RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite :=
    RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have hemb_cont : Continuous emb :=
    (RestrictedProduct.isEmbedding_structureMap (R := G)
      (A := fun i => (K i : Set (G i))) (𝓕 := Filter.cofinite)).continuous
  have hrange :
      Set.range emb =
        {x : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite |
          ∀ i, x i ∈ K i} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩ i
      exact (y i).property
    · intro hx
      exact ⟨fun i => ⟨x i, hx i⟩, rfl⟩
  rw [← hrange]
  exact isCompact_range hemb_cont

/-- In a Hausdorff topological group `A`, `Subgroup.center A` is closed. -/
theorem isClosed_center {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] : IsClosed (Subgroup.center A : Set A) := by
  have hset : (Subgroup.center A : Set A) = ⋂ y : A, {x : A | y * x = x * y} := by
    ext x
    simp [Subgroup.mem_center_iff]
  rw [hset]
  exact isClosed_iInter fun y =>
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

/-- For a Hausdorff restricted product `A` with compact `K v`, the integral part of the
center `K_Z = {a : center A | ∀ v, a.val v ∈ K v}` is compact in `center A`. -/
theorem isCompact_center_integral {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, T2Space (G i)]
    (K : ∀ i, Subgroup (G i))
    (hK_comp : ∀ i, IsCompact (K i : Set (G i))) :
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    IsCompact {a : Subgroup.center A | ∀ i, a.val i ∈ K i} := by
  intro A
  have hcent_closed : IsClosed (Subgroup.center A : Set A) := by
    have hset : (Subgroup.center A : Set A) =
        ⋂ (y : A) (i : ι), {x : A | y i * x i = x i * y i} := by
      ext x
      simp only [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h y i
        exact congrArg (fun z : A => z i) (h y)
      · intro h y
        exact DFunLike.ext _ _ (fun i => h y i)
    rw [hset]
    exact isClosed_iInter fun y => isClosed_iInter fun i =>
      isClosed_eq (continuous_const.mul (RestrictedProduct.continuous_eval i))
        ((RestrictedProduct.continuous_eval i).mul continuous_const)
  have hKall : IsCompact {x : A | ∀ i, x i ∈ K i} := isCompact_integral_restrictedProduct K hK_comp
  have hsub : IsCompact ((Subgroup.center A : Set A) ∩ {x : A | ∀ i, x i ∈ K i}) :=
    hKall.inter_left hcent_closed
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert hsub using 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, Subtype.exists]
  constructor
  · rintro ⟨y, hy, hky, rfl⟩
    exact ⟨hy, hky⟩
  · rintro ⟨hy, hky⟩
    exact ⟨x, hy, hky, rfl⟩

/-- Two-step finite-fiber quotient cover lemma:
if a group `G` maps into a finite type `α` so that elements with the same `α`-image
differ by a subgroup `K1 <= G`, and `K1` maps into a finite type `β` so that elements
with the same `β`-image differ by a subgroup `H <= G`, then finitely many right
translates of `H` cover `G`. -/
theorem exists_finset_coset_reps_two_step {G α β : Type*} [Group G]
    [Finite α] [Finite β]
    (H K1 : Subgroup G)
    (φ1 : G → α)
    (h1 : ∀ x y : G, φ1 x = φ1 y → x * y⁻¹ ∈ K1)
    (φ2 : K1 → β)
    (h2 : ∀ x y : K1, φ2 x = φ2 y → (x.val * y.val⁻¹) ∈ H) :
    ∃ S : Finset G, ∀ g : G, ∃ s ∈ S, ∃ h ∈ H, g = h * s := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  let A_im : Set α := Set.range φ1
  have hpick1 : ∀ a : A_im, ∃ g : G, φ1 g = a.val := fun a => a.property
  choose rep1 hrep1 using hpick1
  let B_im : Set β := Set.range φ2
  have hpick2 : ∀ b : B_im, ∃ k : K1, φ2 k = b.val := fun b => b.property
  choose rep2 hrep2 using hpick2
  let _ : Fintype A_im := Fintype.ofFinite A_im
  let _ : Fintype B_im := Fintype.ofFinite B_im
  let S : Finset G :=
    (Finset.univ : Finset (B_im × A_im)).image fun p => (rep2 p.1).val * rep1 p.2
  refine ⟨S, fun g => ?_⟩
  let a : A_im := ⟨φ1 g, ⟨g, rfl⟩⟩
  let k : K1 := ⟨g * (rep1 a)⁻¹, h1 g (rep1 a) (hrep1 a).symm⟩
  let b : B_im := ⟨φ2 k, ⟨k, rfl⟩⟩
  have hH : k.val * (rep2 b).val⁻¹ ∈ H := h2 k (rep2 b) (hrep2 b).symm
  refine ⟨(rep2 b).val * rep1 a,
    Finset.mem_image.mpr ⟨(b, a), Finset.mem_univ _, rfl⟩,
    k.val * (rep2 b).val⁻¹, hH, ?_⟩
  simp only [k]
  group

end CompactCosets

end
end V4ICCDL
