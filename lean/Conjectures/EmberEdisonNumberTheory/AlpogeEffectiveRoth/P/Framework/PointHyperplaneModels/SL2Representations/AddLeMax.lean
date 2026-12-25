module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open Matrix
section
variable {A : Type} [CommRing A]
def specialLinearGroup_3 (α : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
def specialLinearGroup (β : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
def specialLinearGroup_2 (t : Aˣ) : SpecialLinearGroup (Fin 2) A := ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩

private theorem mulEqOne_86 (g : SpecialLinearGroup (Fin 2) A) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [det_fin_two] at h

private theorem gEqK {g k : SpecialLinearGroup (Fin 2) A} (h00Impl : g 0 0 = k 0 0) (h01Impl : g 0 1 = k 0 1)
    (h10Impl : g 1 0 = k 1 0) (h11Impl : g 1 1 = k 1 1) : g = k := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem mulEqAdd_44 (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private theorem oneIdentity_125 (α : A) : specialLinearGroup_3 α 0 0 = 1 := rfl
@[simp] private theorem valueEqZero_459 (α : A) : specialLinearGroup_3 α 0 1 = 0 := rfl
@[simp] private theorem specialLinearGroupEq_2 (α : A) : specialLinearGroup_3 α 1 0 = α := rfl
@[simp] private theorem oneIdentity_139 (α : A) : specialLinearGroup_3 α 1 1 = 1 := rfl
@[simp] private theorem oneIdentity_191 (β : A) : specialLinearGroup β 0 0 = 1 := rfl
@[simp] private theorem specialLinearGroupEq_3 (β : A) : specialLinearGroup β 0 1 = β := rfl
@[simp] private theorem valueEqZero_512 (β : A) : specialLinearGroup β 1 0 = 0 := rfl
@[simp] private theorem oneIdentity_137 (β : A) : specialLinearGroup β 1 1 = 1 := rfl
@[simp] private theorem specialLinearGroupEq (t : Aˣ) : specialLinearGroup_2 t 0 0 = (t⁻¹ : Aˣ) := rfl
@[simp] private theorem valueEqZero_729 (t : Aˣ) : specialLinearGroup_2 t 0 1 = 0 := rfl
@[simp] private theorem valueEqZero_488 (t : Aˣ) : specialLinearGroup_2 t 1 0 = 0 := rfl
@[simp] private theorem tIdentity_16 (t : Aˣ) : specialLinearGroup_2 t 1 1 = t := rfl

private theorem gEqMul_3 (g : SpecialLinearGroup (Fin 2) A) (c' : A) (hc : g 1 0 * c' = 1) :
    g = specialLinearGroup ((g 0 0 - 1) * c') * specialLinearGroup_3 (g 1 0) * specialLinearGroup ((g 1 1 - 1) * c') := by
  have hd := mulEqOne_86 g
  apply gEqK <;> simp only [mulEqAdd_44, oneIdentity_125, valueEqZero_459, specialLinearGroupEq_2, oneIdentity_139, oneIdentity_191, specialLinearGroupEq_3,
    valueEqZero_512, oneIdentity_137]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-c') * hd - (g 0 1 + (g 0 0 - 1) * (g 1 1 - 1) * c') * hc
  · ring
  · linear_combination (1 - g 1 1) * hc

theorem subgroupClosure [IsLocalRing A] :
    Subgroup.closure (Set.range (specialLinearGroup_3 (A := A)) ∪ Set.range specialLinearGroup) = ⊤ := by
  set H := Subgroup.closure (Set.range (specialLinearGroup_3 (A := A)) ∪ Set.range specialLinearGroup)
  have hl : ∀ α : A, specialLinearGroup_3 α ∈ H := fun α => Subgroup.subset_closure (Or.inl ⟨α, rfl⟩)
  have hu : ∀ β : A, specialLinearGroup β ∈ H := fun β => Subgroup.subset_closure (Or.inr ⟨β, rfl⟩)
  have hunit : ∀ g : SpecialLinearGroup (Fin 2) A, IsUnit (g 1 0) → g ∈ H := by
    intro g hg
    obtain ⟨c', hc⟩ := hg.exists_right_inv
    rw [gEqMul_3 g c' hc]
    exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  rw [eq_top_iff]
  intro g _
  have hsum : IsUnit (g 0 0 * g 1 1 + g 1 0 * -g 0 1) := by
    rw [show g 0 0 * g 1 1 + g 1 0 * -g 0 1 = 1 by linear_combination mulEqOne_86 g]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with ha | hc
  · obtain ⟨a', ha'⟩ := (isUnit_of_mul_isUnit_left ha).exists_right_inv
    have hmem : specialLinearGroup_3 ((1 - g 1 0) * a') * g ∈ H := by
      apply hunit
      rw [show (specialLinearGroup_3 ((1 - g 1 0) * a') * g) 1 0 = 1 by
        rw [mulEqAdd_44, specialLinearGroupEq_2, oneIdentity_139]
        linear_combination (1 - g 1 0) * ha']
      exact isUnit_one
    exact (H.mul_mem_cancel_left (hl _)).1 hmem
  · exact hunit g (isUnit_of_mul_isUnit_left hc)

theorem gEqMul (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = specialLinearGroup_2 t * specialLinearGroup β := by
  have hd : g 0 0 * g 1 1 = 1 := by linear_combination mulEqOne_86 g + g 0 1 * h
  refine ⟨⟨g 1 1, g 0 0, by rw [mul_comm, hd], hd⟩, g 0 1 * g 1 1, ?_⟩
  apply gEqK <;> simp only [mulEqAdd_44, specialLinearGroupEq, valueEqZero_729, valueEqZero_488, tIdentity_16, oneIdentity_191, specialLinearGroupEq_3,
    valueEqZero_512, oneIdentity_137, Units.inv_mk]
  · ring
  · linear_combination (-g 0 1) * hd
  · rw [h]; ring
  · ring
end
def addLeMax_2 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]

private theorem fieldSimpInProof_2 {t : F} (ht : t ≠ 0) :
    addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup t 0 0 = 0 ∧ addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup t 0 1 = -t⁻¹ ∧
      addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup t 1 0 = t ∧ addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup t 1 1 = 0 := by
  simp only [addLeMax_2, mulEqAdd_44, oneIdentity_125, valueEqZero_459, specialLinearGroupEq_2, oneIdentity_139, oneIdentity_191, specialLinearGroupEq_3,
    valueEqZero_512, oneIdentity_137]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem mulEqTor (t : Fˣ) :
    addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup t * (addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup 1)⁻¹ = specialLinearGroup_2 t := by
  obtain ⟨hT0NeIsAlgebraicZero, hPowEqBy_30, t10, t11⟩ := fieldSimpInProof_2 t.ne_zero
  obtain ⟨hFieldSimpOneNeZero_2, hMapDivIdentity_6, hSymbol_11, hFieldSimpOneNeZero⟩ := fieldSimpInProof_2 (one_ne_zero (α := F))
  rw [mul_inv_eq_iff_eq_mul]
  apply gEqK <;> simp [mulEqAdd_44, hT0NeIsAlgebraicZero, hPowEqBy_30, t10, t11, hFieldSimpOneNeZero_2, hMapDivIdentity_6, hSymbol_11, hFieldSimpOneNeZero]

private theorem fieldSimpOneNeZero (a : F) :
    addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup 1 * specialLinearGroup (-a) = specialLinearGroup_3 a * addLeMax_2 (specialLinearGroup_3 (A := F)) specialLinearGroup 1 := by
  obtain ⟨hFieldSimpOneNeZero_2, hMapDivIdentity_6, hSymbol_11, hFieldSimpOneNeZero⟩ := fieldSimpInProof_2 (one_ne_zero (α := F))
  apply gEqK <;> simp [mulEqAdd_44, hFieldSimpOneNeZero_2, hMapDivIdentity_6, hSymbol_11, hFieldSimpOneNeZero]
end

private structure SpecialLinearGroupData {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  addEqMul_3 : ∀ a b, u (a + b) = u a * u b
  hAddEqMul_2 : ∀ a b, v (a + b) = v a * v b
  hMulEqPow : ∀ t ≠ 0, ∀ a, addLeMax_2 u v t * u a = v (-a / t ^ 2) * addLeMax_2 u v t
  hMulEqPow_2 : ∀ t ≠ 0, ∀ b, addLeMax_2 u v t * v b = u (-(t ^ 2 * b)) * addLeMax_2 u v t
  hMulDistinct : ∀ s ≠ 0, ∀ t ≠ 0, addLeMax_2 u v s * (addLeMax_2 u v 1)⁻¹ * (addLeMax_2 u v t * (addLeMax_2 u v 1)⁻¹) =
    addLeMax_2 u v (s * t) * (addLeMax_2 u v 1)⁻¹

private def submoduleLeSum {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := addLeMax_2 u v t * (addLeMax_2 u v 1)⁻¹

private def specialLinearGroup_5 {F G : Type} [Field F] [Group G] (u v : F → G) (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then submoduleLeSum u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * addLeMax_2 u v (g 1 0) * v (g 1 1 / g 1 0)

namespace SpecialLinearGroupData
variable {F G : Type} [Field F] [Group G] {u v : F → G}

private theorem valuationLeGam (R : SpecialLinearGroupData u v) : u 0 = 1 := by
  have h := R.addEqMul_3 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem oneIdentity_158 (R : SpecialLinearGroupData u v) : v 0 = 1 := by
  have h := R.hAddEqMul_2 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem eqInvIffMulEqOneNegAddCancelEq (R : SpecialLinearGroupData u v) (a : F) : u (-a) = (u a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.addEqMul_3, neg_add_cancel, R.valuationLeGam]

private theorem eqInvIffMulEqOneNegAddCancelEq_2 (R : SpecialLinearGroupData u v) (a : F) : v (-a) = (v a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.hAddEqMul_2, neg_add_cancel, R.oneIdentity_158]

private theorem invNegRootEq (R : SpecialLinearGroupData u v) (t : F) : addLeMax_2 u v (-t) = (addLeMax_2 u v t)⁻¹ := by
  simp only [addLeMax_2, inv_neg, R.eqInvIffMulEqOneNegAddCancelEq, R.eqInvIffMulEqOneNegAddCancelEq_2, _root_.mul_inv_rev, mul_assoc]

private theorem mulIdentity_856 (R : SpecialLinearGroupData u v) {t : F} (ht : t ≠ 0) : addLeMax_2 u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.hMulEqPow t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp, mul_inv_eq_iff_eq_mul.symm] at h
  calc addLeMax_2 u v t = addLeMax_2 u v t * u t * (u t)⁻¹ := by group
    _ = v (-t⁻¹) * addLeMax_2 u v t * (u t)⁻¹ := by rw [← h];  group
    _ = v (-t⁻¹) * u t * v (-t⁻¹) := by rw [addLeMax_2]; group

private theorem rangeIdentity_8 (R : SpecialLinearGroupData u v) {t : F} (ht : t ≠ 0) : u t = v t⁻¹ * addLeMax_2 u v t * v t⁻¹ := by
  rw [R.mulIdentity_856 ht, R.eqInvIffMulEqOneNegAddCancelEq_2]
  group

private theorem mulIdentity_799 (R : SpecialLinearGroupData u v) (a : F) : addLeMax_2 u v 1 * u a = v (-a) * addLeMax_2 u v 1 := by
  simpa using R.hMulEqPow 1 one_ne_zero a

private theorem mulIdentity_526 (R : SpecialLinearGroupData u v) (b : F) : addLeMax_2 u v 1 * v b = u (-b) * addLeMax_2 u v 1 := by
  simpa using R.hMulEqPow_2 1 one_ne_zero b

private theorem mulEqPow_36 (R : SpecialLinearGroupData u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * submoduleLeSum u v t = submoduleLeSum u v t * v (β * t ^ 2) := by
  have h₁ := R.hMulEqPow t ht (-(β * t ^ 2))
  have h₂ := R.mulIdentity_799 (-(β * t ^ 2))
  rw [show - -(β * t ^ 2) / t ^ 2 = β by field_simp] at h₁
  rw [neg_neg] at h₂
  calc v β * submoduleLeSum u v t = addLeMax_2 u v t * u (-(β * t ^ 2)) * (addLeMax_2 u v 1)⁻¹ := by rw [h₁, submoduleLeSum, mul_assoc]
    _ = submoduleLeSum u v t * (addLeMax_2 u v 1 * u (-(β * t ^ 2))) * (addLeMax_2 u v 1)⁻¹ := by rw [submoduleLeSum]; group
    _ = submoduleLeSum u v t * v (β * t ^ 2) := by rw [h₂]; group

private theorem mulIdentity_738 (R : SpecialLinearGroupData u v) {t : F} (ht : t ≠ 0) :
    addLeMax_2 u v 1 * submoduleLeSum u v t = addLeMax_2 u v t⁻¹ := by
  have hu := R.mulIdentity_799 t
  have hvImpl := R.mulIdentity_526 (-t⁻¹)
  rw [neg_neg] at hvImpl
  rw [R.mulIdentity_856 (inv_ne_zero ht), inv_inv, submoduleLeSum, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  calc addLeMax_2 u v 1 * addLeMax_2 u v t = addLeMax_2 u v 1 * u t * v (-t⁻¹) * u t := by simp only [addLeMax_2, mul_assoc]
    _ = v (-t) * (addLeMax_2 u v 1 * v (-t⁻¹)) * u t := by rw [hu]; group
    _ = v (-t) * u t⁻¹ * (addLeMax_2 u v 1 * u t) := by rw [hvImpl]; group
    _ = v (-t) * u t⁻¹ * v (-t) * addLeMax_2 u v 1 := by rw [hu]; group

private theorem mulIdentity_575 (R : SpecialLinearGroupData u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    addLeMax_2 u v s * submoduleLeSum u v t = addLeMax_2 u v (s * t⁻¹) := by
  have h := R.hMulDistinct s hs t⁻¹ (inv_ne_zero ht)
  calc addLeMax_2 u v s * submoduleLeSum u v t = addLeMax_2 u v s * (addLeMax_2 u v 1)⁻¹ * (addLeMax_2 u v 1 * submoduleLeSum u v t) := by group
    _ = addLeMax_2 u v s * (addLeMax_2 u v 1)⁻¹ * (addLeMax_2 u v t⁻¹ * (addLeMax_2 u v 1)⁻¹) * addLeMax_2 u v 1 := by
      rw [R.mulIdentity_738 ht]; group
    _ = addLeMax_2 u v (s * t⁻¹) := by rw [h]; group

private theorem mulIdentity_672 (R : SpecialLinearGroupData u v) {t : F} (ht : t ≠ 0) :
    addLeMax_2 u v 1 * addLeMax_2 u v t = submoduleLeSum u v (-t⁻¹) := by
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hAbsNegIdentity : addLeMax_2 u v (-1) = (addLeMax_2 u v 1)⁻¹ := R.invNegRootEq 1
  have cardBaseChange := R.hMulDistinct (-1) hneg (-1) hneg
  rw [hAbsNegIdentity, neg_mul_neg, one_mul, mul_inv_cancel] at cardBaseChange
  have hprodImpl := R.hMulDistinct t⁻¹ (inv_ne_zero ht) (-1) hneg
  rw [hAbsNegIdentity, mul_neg_one] at hprodImpl
  calc addLeMax_2 u v 1 * addLeMax_2 u v t = addLeMax_2 u v 1 * submoduleLeSum u v t * addLeMax_2 u v 1 * 1 := by rw [submoduleLeSum]; group
    _ = addLeMax_2 u v t⁻¹ * addLeMax_2 u v 1 *
        ((addLeMax_2 u v 1)⁻¹ * (addLeMax_2 u v 1)⁻¹ * ((addLeMax_2 u v 1)⁻¹ * (addLeMax_2 u v 1)⁻¹)) := by
      rw [R.mulIdentity_738 ht, cardBaseChange]
    _ = submoduleLeSum u v (-t⁻¹) := by rw [submoduleLeSum, ← hprodImpl]; group

private theorem mulIdentity_527 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    specialLinearGroup_5 u v g = submoduleLeSum u v (g 1 1) * v (g 0 1 * g 1 1) := ite_eq_left h

private theorem mulIdentity_774 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    specialLinearGroup_5 u v g = v (g 0 0 / g 1 0) * addLeMax_2 u v (g 1 0) * v (g 1 1 / g 1 0) := ite_eq_right h

private theorem mulIdentityEq_3 (b : F) : specialLinearGroup_5 u v (specialLinearGroup b) = v b := by
  rw [mulIdentity_527 (valueEqZero_512 b)]
  simp [submoduleLeSum]

private theorem oneIdentity_155 (R : SpecialLinearGroupData u v) : specialLinearGroup_5 u v 1 = 1 := by
  have h : (1 : SpecialLinearGroup (Fin 2) F) = specialLinearGroup 0 := by apply gEqK <;> simp
  rw [h, mulIdentityEq_3, R.oneIdentity_158]

private theorem fieldSimpOneNeZeroEq (R : SpecialLinearGroupData u v) : specialLinearGroup_5 u v (addLeMax_2 specialLinearGroup_3 specialLinearGroup 1) = addLeMax_2 u v 1 := by
  obtain ⟨hFieldSimpOneNeZero_2, -, hSymbol_11, hFieldSimpOneNeZero⟩ := fieldSimpInProof_2 (one_ne_zero (α := F))
  rw [mulIdentity_774 (by rw [hSymbol_11]; exact one_ne_zero), hFieldSimpOneNeZero_2, hSymbol_11, hFieldSimpOneNeZero]
  simp [R.oneIdentity_158]

private theorem mulIdentity_577 (R : SpecialLinearGroupData u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    specialLinearGroup_5 u v (specialLinearGroup β * g) = v β * specialLinearGroup_5 u v g := by
  have mulIdentity_22 : (specialLinearGroup β * g) 0 0 = g 0 0 + β * g 1 0 := by simp [mulEqAdd_44]
  have hPermIdentity : (specialLinearGroup β * g) 0 1 = g 0 1 + β * g 1 1 := by simp [mulEqAdd_44]
  have subNeZero : (specialLinearGroup β * g) 1 0 = g 1 0 := by simp [mulEqAdd_44]
  have e11 : (specialLinearGroup β * g) 1 1 = g 1 1 := by simp [mulEqAdd_44]
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro hd
      simpa [hc, hd] using mulEqOne_86 g
    rw [mulIdentity_527 hc, mulIdentity_527 (subNeZero.trans hc), hPermIdentity, e11, ← mul_assoc, R.mulEqPow_36 hd, mul_assoc,
      ← R.hAddEqMul_2]
    congr 2
    ring
  · rw [mulIdentity_774 hc, mulIdentity_774 (subNeZero ▸ hc), mulIdentity_22, subNeZero, e11, ← mul_assoc, ← mul_assoc, ← R.hAddEqMul_2]
    congr 3
    field_simp
    ring

private theorem mulIdentity_645 (R : SpecialLinearGroupData u v) (g : SpecialLinearGroup (Fin 2) F) :
    specialLinearGroup_5 u v (addLeMax_2 specialLinearGroup_3 specialLinearGroup 1 * g) = addLeMax_2 u v 1 * specialLinearGroup_5 u v g := by
  obtain ⟨hFieldSimpOneNeZero_2, hMapDivIdentity_6, hSymbol_11, hFieldSimpOneNeZero⟩ := fieldSimpInProof_2 (one_ne_zero (α := F))
  set W : SpecialLinearGroup (Fin 2) F := addLeMax_2 specialLinearGroup_3 specialLinearGroup 1
  have mulIdentity_22 : (W * g) 0 0 = -g 1 0 := by simp [mulEqAdd_44, hFieldSimpOneNeZero_2, hMapDivIdentity_6]
  have hPermIdentity : (W * g) 0 1 = -g 1 1 := by simp [mulEqAdd_44, hFieldSimpOneNeZero_2, hMapDivIdentity_6]
  have subNeZero : (W * g) 1 0 = g 0 0 := by simp [mulEqAdd_44, hSymbol_11, hFieldSimpOneNeZero]
  have e11 : (W * g) 1 1 = g 0 1 := by simp [mulEqAdd_44, hSymbol_11, hFieldSimpOneNeZero]
  have hdetImpl := mulEqOne_86 g
  by_cases hc : g 1 0 = 0
  ·
    have sumBound : g 0 0 * g 1 1 = 1 := by linear_combination hdetImpl + g 0 1 * hc
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one sumBound
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left sumBound
    rw [mulIdentity_527 hc, mulIdentity_774 (subNeZero ▸ left_ne_zero_of_mul_eq_one sumBound), mulIdentity_22, subNeZero, e11, hc, neg_zero,
      zero_div, R.oneIdentity_158, one_mul, ← mul_assoc, R.mulIdentity_738 hd, ha, div_inv_eq_mul]
  by_cases ha : g 0 0 = 0
  ·
    have hb : g 0 1 = -(g 1 0)⁻¹ := by
      field_simp
      linear_combination -hdetImpl + g 1 1 * ha
    rw [mulIdentity_774 hc, mulIdentity_527 (subNeZero.trans ha), hPermIdentity, e11, ha, zero_div, R.oneIdentity_158, one_mul, ← mul_assoc,
      R.mulIdentity_672 hc, hb, neg_mul_neg, div_eq_mul_inv]
  ·
    have hs : -(g 0 0 / g 1 0) ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hc)
    have ht : -(g 1 0)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc)
    have hleft : (-(g 0 0 / g 1 0))⁻¹ = -g 1 0 / g 0 0 := by field_simp
    have hmid : -(g 0 0 / g 1 0) * (-(g 1 0)⁻¹)⁻¹ = g 0 0 := by field_simp
    have hright : -g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2 + g 1 1 / g 1 0 = g 0 1 / g 0 0 := by
      field_simp
      linear_combination hdetImpl
    rw [mulIdentity_774 hc, mulIdentity_774 (subNeZero ▸ ha), mulIdentity_22, subNeZero, e11]
    symm
    calc addLeMax_2 u v 1 * (v (g 0 0 / g 1 0) * addLeMax_2 u v (g 1 0) * v (g 1 1 / g 1 0))
        = addLeMax_2 u v 1 * v (g 0 0 / g 1 0) * addLeMax_2 u v (g 1 0) * v (g 1 1 / g 1 0) := by group
      _ = u (-(g 0 0 / g 1 0)) * (addLeMax_2 u v 1 * addLeMax_2 u v (g 1 0)) * v (g 1 1 / g 1 0) := by
        rw [R.mulIdentity_526]; group
      _ = v (-g 1 0 / g 0 0) * addLeMax_2 u v (-(g 0 0 / g 1 0)) * (v (-g 1 0 / g 0 0) * submoduleLeSum u v (-(g 1 0)⁻¹)) *
          v (g 1 1 / g 1 0) := by
        rw [R.rangeIdentity_8 hs, R.mulIdentity_672 hc, hleft]; group
      _ = v (-g 1 0 / g 0 0) * (addLeMax_2 u v (-(g 0 0 / g 1 0)) * submoduleLeSum u v (-(g 1 0)⁻¹)) *
          (v (-g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2) * v (g 1 1 / g 1 0)) := by
        rw [R.mulEqPow_36 ht]; group
      _ = v (-g 1 0 / g 0 0) * addLeMax_2 u v (g 0 0) * v (g 0 1 / g 0 0) := by
        rw [R.mulIdentity_575 hs ht, hmid, ← R.hAddEqMul_2, hright]

private def multipliersInProof (R : SpecialLinearGroupData u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, specialLinearGroup_5 u v (x * g) = specialLinearGroup_5 u v x * specialLinearGroup_5 u v g}
  one_mem' g := by rw [one_mul, R.oneIdentity_155, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.oneIdentity_155] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]

private theorem mulIdentity_745 (R : SpecialLinearGroupData u v) (x g : SpecialLinearGroup (Fin 2) F) :
    specialLinearGroup_5 u v (x * g) = specialLinearGroup_5 u v x * specialLinearGroup_5 u v g := by
  have hLogBound_50 : ∀ β : F, specialLinearGroup β ∈ R.multipliersInProof := fun β g => by
    rw [R.mulIdentity_577, mulIdentityEq_3]
  have hMultipliersIdentity_2 : addLeMax_2 specialLinearGroup_3 specialLinearGroup (1 : F) ∈ R.multipliersInProof := fun g => by
    rw [R.mulIdentity_645, R.fieldSimpOneNeZeroEq]
  have hlowerImpl : ∀ a : F, specialLinearGroup_3 a ∈ R.multipliersInProof := fun a => by
    rw [← R.multipliersInProof.mul_mem_cancel_right hMultipliersIdentity_2, ← fieldSimpOneNeZero]
    exact R.multipliersInProof.mul_mem hMultipliersIdentity_2 (hLogBound_50 _)
  have htop : ⊤ ≤ R.multipliersInProof := by
    rw [← subgroupClosure, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    exacts [hlowerImpl a, hLogBound_50 b]
  exact htop (Subgroup.mem_top x) g

private theorem mulIdentityNegNegEq (R : SpecialLinearGroupData u v) (a : F) : specialLinearGroup_5 u v (specialLinearGroup_3 a) = u a := by
  have h := congrArg (specialLinearGroup_5 u v) (fieldSimpOneNeZero a)
  rw [R.mulIdentity_745, R.mulIdentity_745, R.fieldSimpOneNeZeroEq, mulIdentityEq_3, R.mulIdentity_526, neg_neg] at h
  exact (mul_right_cancel h).symm
end SpecialLinearGroupData

theorem existsSpecialLinearGroup {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (hvImpl : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, addLeMax_2 u v t * u a = v (-a / t ^ 2) * addLeMax_2 u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, addLeMax_2 u v t * v b = u (-(t ^ 2 * b)) * addLeMax_2 u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, addLeMax_2 u v s * (addLeMax_2 u v 1)⁻¹ * (addLeMax_2 u v t * (addLeMax_2 u v 1)⁻¹) =
      addLeMax_2 u v (s * t) * (addLeMax_2 u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G, (∀ a, ρ (specialLinearGroup_3 a) = u a) ∧ ∀ b, ρ (specialLinearGroup b) = v b :=
  have R : SpecialLinearGroupData u v := ⟨hu, hvImpl, h₁, h₂, h₃⟩
  ⟨MonoidHom.mk' (specialLinearGroup_5 u v) R.mulIdentity_745, R.mulIdentityNegNegEq, SpecialLinearGroupData.mulIdentityEq_3⟩
end ArithmeticProofFramework.ResidueGeometry
