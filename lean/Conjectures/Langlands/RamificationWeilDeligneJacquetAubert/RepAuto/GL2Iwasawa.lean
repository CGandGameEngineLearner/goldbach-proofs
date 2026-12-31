import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Tactic.FinCases

/-! Integral units, the upper Borel and explicit right column reduction. -/
noncomputable section
open Matrix ValuativeRel IsNonarchimedeanLocalField WithZero
namespace LFInfra.RepAuto.RankOne

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

abbrev Mat (F : Type*) := Matrix (Fin 2) (Fin 2) F
abbrev G (F : Type*) [Field F] := GL (Fin 2) F

variable (F) in
def v : Valuation F ℤᵐ⁰ :=
  Valuation.map ⟨(valueGroupWithZeroIsoInt F).toMonoidWithZeroHom,
    (valueGroupWithZeroIsoInt F).toOrderIso.monotone⟩ (valuation F)

lemma v_apply (x : F) : v F x = valueGroupWithZeroIsoInt F (valuation F x) := rfl

lemma integral_iff (x : F) : v F x ≤ 1 ↔ x ∈ 𝒪[F] := by
  rw [v_apply, ← map_one (valueGroupWithZeroIsoInt F)]
  exact (valueGroupWithZeroIsoInt F).toOrderIso.le_iff_le

lemma residue_zero (x : 𝒪[F]) : IsLocalRing.residue 𝒪[F] x = 0 ↔ v F x < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, v_apply, ← map_one (valueGroupWithZeroIsoInt F)]
  exact (Valuation.mem_maximalIdeal_iff F (valuation F) (a := x)).trans
    (valueGroupWithZeroIsoInt F).toOrderIso.lt_iff_lt.symm

variable (F) in
def integral : Submonoid (Mat F) where
  carrier := {m | ∀ i j, m i j ∈ 𝒪[F]}
  one_mem' := by
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  mul_mem' {a b} ha hb := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (ha _ _) (hb _ _)) (mul_mem (ha _ _) (hb _ _))

variable (F) in
def K : Subgroup (G F) := (integral F).units

theorem compact_K : IsCompact (K F : Set (G F)) := by
  apply Submonoid.units_isCompact
  let f : (Fin 2 → Fin 2 → 𝒪[F]) → Mat F := fun a => Matrix.of fun i j => (a i j : F)
  have hf : Continuous f := continuous_matrix fun i j =>
    (continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i)))
  have he : (integral F : Set (Mat F)) = f '' Set.univ := by
    ext a
    constructor
    · intro ha
      exact ⟨fun i j => ⟨a i j, ha i j⟩, Set.mem_univ _, rfl⟩
    · rintro ⟨a, -, rfl⟩ i j
      exact (a i j).property
  rw [he]
  exact isCompact_univ.image hf

theorem open_K : IsOpen (K F : Set (G F)) := by
  have ho : IsOpen (integral F : Set (Mat F)) := by
    change IsOpen {a : Mat F | ∀ i j, a i j ∈ 𝒪[F]}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (Valuation.isOpen_integer (v := valuation F)).preimage
        (show Continuous fun a : Mat F => a i j by fun_prop)
  exact (ho.preimage Units.continuous_val).inter (ho.preimage Units.continuous_coe_inv)

lemma det_bound {m : Mat F} (hm : m ∈ integral F) : v F m.det ≤ 1 := by
  rw [integral_iff, det_fin_two]
  exact sub_mem (mul_mem (hm _ _) (hm _ _)) (mul_mem (hm _ _) (hm _ _))

lemma det_K {k : G F} (hk : k ∈ K F) : v F k.val.det = 1 := by
  have h := det_bound ((K F).inv_mem hk).1
  change v F (k⁻¹).val.det ≤ 1 at h
  rw [← GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val,
    GeneralLinearGroup.val_det_apply, map_inv₀] at h
  exact le_antisymm (det_bound hk.1) ((inv_le_one₀ (a := v F k.val.det) (by simp [pos_iff_ne_zero, k.det_ne_zero])).mp h)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma inv_formula (g : G F) : (g⁻¹).val =
    g.val.det⁻¹ • !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two]

lemma mem_K {g : G F} (hm : g.val ∈ integral F) (hd : v F g.val.det = 1) : g ∈ K F := by
  refine ⟨hm, ?_⟩
  have hi : g.val.det⁻¹ ∈ 𝒪[F] := (integral_iff _).mp (by rw [map_inv₀, hd, inv_one])
  change (g⁻¹).val ∈ integral F
  rw [inv_formula]
  intro i j
  apply mul_mem hi
  fin_cases i <;> fin_cases j <;> simp only [of_apply] <;>
    first | exact neg_mem (hm _ _) | exact hm _ _

variable (F) in
def B : Subgroup (G F) where
  carrier := {g | g 1 0 = 0}
  one_mem' := by simp
  mul_mem' {a b} (ha : a 1 0 = 0) (hb : b 1 0 = 0) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  inv_mem' {a} (ha : a 1 0 = 0) := by
    change (a⁻¹).val 1 0 = 0
    rw [inv_formula]
    simp [ha]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma lower_nonzero (g : G F) (h : g 1 1 = 0) : g 1 0 ≠ 0 := by
  intro hc
  exact g.det_ne_zero (by simp [det_fin_two, h, hc])

def shear (t : F) : G F :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; -t, 1] (by simp [det_fin_two])

def swap (F : Type*) [Field F] : G F :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two])

lemma shear_K {t : F} (ht : t ∈ 𝒪[F]) : shear t ∈ K F := by
  apply mem_K
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [shear, GeneralLinearGroup.mkOfDetNeZero, ht]
  · simp [shear, GeneralLinearGroup.mkOfDetNeZero, det_fin_two]

lemma swap_K : swap F ∈ K F := by
  apply mem_K
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [swap, GeneralLinearGroup.mkOfDetNeZero]
  · simp [swap, GeneralLinearGroup.mkOfDetNeZero, det_fin_two]

lemma reduce_right (g : G F) (h : v F (g 1 0) ≤ v F (g 1 1)) :
    ∃ k ∈ K F, g * k ∈ B F := by
  have hd : g 1 1 ≠ 0 := by
    intro hd
    simp [hd, lower_nonzero g hd] at h
  refine ⟨shear (g 1 0 / g 1 1), shear_K ((integral_iff _).mp ?_), ?_⟩
  · rw [map_div₀, div_le_one₀ (b := v F (g 1 1)) (by simp [pos_iff_ne_zero, hd])]
    exact h
  · change (g.val * !![1, 0; -(g 1 0 / g 1 1), 1]) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel₀ _ hd]

theorem iwasawa (g : G F) : ∃ b : B F, ∃ k : K F, g = b.val * k.val := by
  have he : ∃ k ∈ K F, g * k ∈ B F := by
    rcases le_total (v F (g 1 0)) (v F (g 1 1)) with h | h
    · exact reduce_right g h
    · obtain ⟨k, hk, hbk⟩ := reduce_right (g * swap F) (by
        change v F ((g.val * (!![0, 1; 1, 0] : Mat F)) 1 0) ≤ v F ((g.val * (!![0, 1; 1, 0] : Mat F)) 1 1)
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h)
      exact ⟨_, (K F).mul_mem swap_K hk, by rwa [← mul_assoc]⟩
  obtain ⟨k, hk, hb⟩ := he
  exact ⟨⟨_, hb⟩, ⟨_, (K F).inv_mem hk⟩, (mul_inv_cancel_right _ _).symm⟩

end LFInfra.RepAuto.RankOne
