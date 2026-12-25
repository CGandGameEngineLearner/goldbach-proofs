module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SubmoduleRatFunc
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SubSubSubCancelRightSumSubDistrib

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem mulEqAdd_3 (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j :=
  (Matrix.mul_apply (M := g.1) (N := g'.1)).trans (Fin.sum_univ_two _)
theorem specialLinearGroupSL2InvExplEq : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem mulIdentity_653 (j : Fin 2) :
    ((specialLinearGroup_2 t)⁻¹ * g) 0 j = t * g 0 j ∧ ((specialLinearGroup_2 t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := specialLinearGroupSL2InvExplEq (specialLinearGroup_2 t)
  rw [mulEqAdd_3, mulEqAdd_3, h₀, h₁, h₂, h₃]
  simp [specialLinearGroup_2]
theorem mulIdentity_619 (i : Fin 2) :
    (g * (specialLinearGroup_2 t)⁻¹) i 0 = t * g i 0 ∧ (g * (specialLinearGroup_2 t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := specialLinearGroupSL2InvExplEq (specialLinearGroup_2 t)
  rw [mulEqAdd_3, mulEqAdd_3, h₀, h₁, h₂, h₃]
  simp [specialLinearGroup_2, mul_comm]
end Entries

theorem univEqMul_2 : elimSplit n Finset.univ (fun v => (b v : OnePoint K)) = monicMonicProdOfMonic b n * monicMonicProdOfMonic b n := by
  rw [elimSplit, monicMonicProdOfMonic, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by simp [two_mul, pow_add]

theorem powDvdAdd_4 {D : ℕ} {x y : K[X]} (h : NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((specialLinearGroup_4 (l v))⁻¹ 1 0) * x + C ((specialLinearGroup_4 (l v))⁻¹ 1 1) * y := by
  have hd : (X - C (b v)) ^ (2 * n v) ∣ elimVAdd (l v) x y := by
    rcases eq_or_ne (elimVAdd (l v) x y) 0 with h₀ | h₀
    · simp [h₀]
    · exact (le_rootMultiplicity_iff h₀).1 ((h.2.2 v (Finset.mem_univ v)).resolve_left h₀)
  rw [(specialLinearGroupSL2InvExplEq _).2.2.1, (specialLinearGroupSL2InvExplEq _).2.2.2]
  generalize l v = s at hd
  induction s using OnePoint.rec with
  | infty =>
    change _ ∣ C (-1) * x + C 0 * y
    simpa [elimVAdd] using hd
  | coe c =>
    change _ ∣ C (-c) * x + C 1 * y
    convert hd using 1
    simp [elimVAdd, sub_eq_neg_add]

theorem onePoint_28 (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = mNePolynomial (x j) / mNePolynomial (monicMonicProdOfMonic b n)) (h₁ : ∀ j, g 1 j = mNePolynomial (y j) / mNePolynomial (monicMonicProdOfMonic b n)) (v : Fin k) :
    SpecialLinearGroupRatFuncCondition (b v : OnePoint K) ((coeffEqSupport (specialLinearGroup_4 (l v)) * specialLinearGroup_2 (ratFunc_34 (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, e⟩ := evalNePow n hb v
  have hu := pow_ne_zero (n v) (aevalIdentityNeZero (b v))
  have hq₀ : mNePolynomial q ≠ 0 := iffNotIffNotNotNot (by rintro rfl; simp at hq)
  have row (i j) : ((coeffEqSupport (specialLinearGroup_4 (l v)))⁻¹ * g) i j =
      mNePolynomial (C ((specialLinearGroup_4 (l v))⁻¹ i 0) * x j + C ((specialLinearGroup_4 (l v))⁻¹ i 1) * y j) / (aevalIdentity (b v) ^ n v * mNePolynomial q) := by
    rw [← map_inv, mulEqAdd_3, h₀, h₁, e]
    simp only [map_add, map_mul, map_pow, subEqAevalIdentity, RatFunc.algebraMap_C, add_div, mul_div_assoc]
    rfl
  rw [_root_.mul_inv_rev, mul_assoc]
  refine Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩
  · rw [(mulIdentity_653 _ _ j).1, row, ratFunc_34, Units.val_mk0, ← mul_div_assoc, mul_div_mul_left _ _ hu]
    exact presheafMemLocalRing _ hq
  · obtain ⟨p, hp⟩ := powDvdAdd_4 (h j) v
    rw [(mulIdentity_653 _ _ j).2, row, hp, ratFunc_34, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow, subEqAevalIdentity]
    convert presheafMemLocalRing p hq using 1
    field_simp
    ring

theorem nullConditionIdentity (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = elimSplit n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, NullCondition b (fun v => specialLinearGroup_4 (l v)) n G g ∧ g 0 0 = mNePolynomial x / mNePolynomial (monicMonicProdOfMonic b n) ∧ g 1 0 = mNePolynomial y / mNePolynomial (monicMonicProdOfMonic b n) := by
  have hQ := iffNotIffNotNotNot (valueNeZero_62 b n)
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![mNePolynomial x / mNePolynomial (monicMonicProdOfMonic b n), mNePolynomial x' / mNePolynomial (monicMonicProdOfMonic b n); mNePolynomial y / mNePolynomial (monicMonicProdOfMonic b n), mNePolynomial y' / mNePolynomial (monicMonicProdOfMonic b n)], by
      have := congrArg mNePolynomial hd
      rw [univEqMul_2, map_sub, map_mul, map_mul, map_mul] at this
      rw [det_fin_two_of]
      field_simp
      linear_combination this⟩
  refine ⟨g, ⟨fun v => ⟨_, onePoint_28 (l := l) (n := n) hb g (D := ![∑ v, n v - G, ∑ v, n v + G])
    (x := ![x, x']) (y := ![y, y']) ?_ ?_ ?_ v, ?_⟩,
    fun s hs i j => ?_, g * (specialLinearGroup_2 (ratFunc_23 K G))⁻¹, ?_, ?_⟩, rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨h, h'⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · rw [mul_inv_cancel_left]
  · fin_cases i <;> fin_cases j <;> exact presheafMemLocalRing _ (evalNeZero_13 n hs)
  · have up {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v - G) := ratFuncMemOnePoint (G : ℤ) (p := p) (valueNeZero_62 b n)
      (by rw [natDegreeEqSum]; omega)
    have down {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v + G) := ratFuncMemOnePoint (-G : ℤ) (p := p) (valueNeZero_62 b n)
      (by rw [natDegreeEqSum]; omega)
    have hX : ((ratFunc_23 K G)⁻¹ : (RatFunc K)ˣ) = (RatFunc.X : RatFunc K) ^ (-G : ℤ) := by simp [ratFunc_23]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (mulIdentity_619 g _ 0).1 ▸ up h.1
    · rw [(mulIdentity_619 g _ 0).2, hX]; exact down h'.1
    · exact (mulIdentity_619 g _ 1).1 ▸ up h.2.1
    · rw [(mulIdentity_619 g _ 1).2, hX]; exact down h'.2.1
  · rw [inv_mul_cancel_right]

theorem natDegreeEqAlgebraMap {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  have hd : gcd x y ≠ 0 := fun h₀ => by simp [gcd_eq_zero_iff] at h₀; tauto
  obtain ⟨f, hf⟩ := gcd_dvd_left x y
  obtain ⟨f', hf'⟩ := gcd_dvd_right x y
  refine ⟨f, f', ?_, by linear_combination f * hf' - f' * hf⟩
  obtain ⟨u, u', e⟩ := exists_gcd_eq_mul_add_mul x y
  exact ⟨u, u', mul_left_cancel₀ hd (by linear_combination -e - u * hf - u' * hf')⟩

theorem aevalAevalEqEvalEval {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : mNePolynomial f * g 1 0 = mNePolynomial f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, ElimIntDegreeCondition (s : OnePoint K) ((g * (specialLinearGroup_2 t * specialLinearGroup β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (specialLinearGroup_2 t * specialLinearGroup β)) i j) := by
  obtain ⟨u, u', e⟩ := hf
  let κ : SpecialLinearGroup (Fin 2) K[X] := ⟨!![f, -u'; f', u], by rw [det_fin_two_of]; linear_combination e⟩
  obtain ⟨t, β, ht⟩ := gEqMul (g⁻¹ * SpecialLinearGroup.map mNePolynomial κ) <| by
    rw [mulEqAdd_3, (specialLinearGroupSL2InvExplEq g).2.2.1, (specialLinearGroupSL2InvExplEq g).2.2.2]
    change _ * mNePolynomial f + _ * mNePolynomial f' = 0
    linear_combination -h
  refine ⟨t, β, SpecialLinearGroup.map (evalRingHom s) κ, rfl, rfl, fun i j => ?_⟩
  rw [← ht, mul_inv_cancel_left]
  exact ⟨onePointMembership s (κ i j), by simp [RatFunc.eval_algebraMap]⟩

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
