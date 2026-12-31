
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.LocalField
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerCosets
import Mathlib.Data.Fin.Tuple.Sort


/-!
# Canonical Cartan labels for diagonal matrices

Every diagonal weight can be sorted by integral permutation matrices. Conversely a matrix
in the maximal compact has a unit transversal, obtained from a term of maximal norm in
the determinant. The transversal compares the coweights, and counting their upper level
sets turns this comparison into a coordinatewise inequality in the dominant chamber.
-/
noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier.Uniformizer
open Whittaker
variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] (U : Uniformizer F)

/-- Permuting all entries is conjugation by an integral permutation matrix. -/
theorem perm_torus (μ : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    torus (norm_pos_iff.mp U.norm_pos) μ ∈ doubleCoset (integers F)
      (torus (norm_pos_iff.mp U.norm_pos) (μ ∘ σ)) := by
  refine ⟨_, perm_mem σ.symm, _, (compact (integers F) n).inv_mem (perm_mem σ.symm), ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  change Matrix.diagonal _ * σ⁻¹.permMatrix F = σ⁻¹.permMatrix F * Matrix.diagonal _
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, perm_apply]
  split
  · next h => subst j; simp
  · simp

theorem sort_torus (μ : Fin n → ℕ) :
    ∃ ν : Fin n → ℕ, Antitone ν ∧ (∑ i, ν i) = (∑ i, μ i) ∧
      torus (norm_pos_iff.mp U.norm_pos) (fun i => (μ i : ℤ)) ∈ doubleCoset (integers F)
        (torus (norm_pos_iff.mp U.norm_pos) (fun i => (ν i : ℤ))) :=
  ⟨μ ∘ Tuple.sortDesc μ, Tuple.antitone_sortDesc μ, Equiv.sum_comp (Tuple.sortDesc μ) μ,
    U.perm_torus (fun i => (μ i : ℤ)) (Tuple.sortDesc μ)⟩

theorem unit_det {g : GroupOf n F} (hg : g ∈ compact (integers F) n) : ‖g.val.det‖ = 1 := by
  apply le_antisymm (det_integral hg.1)
  have he : ‖g.val.det‖ * ‖g⁻¹.val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, norm_one]
  exact he.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (det_integral hg.2))

theorem maximal_term (M : Mat F n) :
    ∃ σ : Equiv.Perm (Fin n), ‖M.det‖ ≤ ‖∏ i, M (σ i) i‖ := by
  obtain ⟨σ, _, hσ⟩ := univ.exists_max_image
    (fun τ : Equiv.Perm (Fin n) => ‖∏ i, M (τ i) i‖) univ_nonempty
  refine ⟨σ, ?_⟩
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun τ hτ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h|h <;> simpa [h] using hσ τ hτ

theorem unit_transversal {g : GroupOf n F} (hg : g ∈ compact (integers F) n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, ‖g.val (σ i) i‖ = 1 := by
  obtain ⟨σ, hσ⟩ := maximal_term g.val
  rw [unit_det hg] at hσ
  refine ⟨σ, fun i => le_antisymm (hg.1 _ _) ?_⟩
  rw [← mul_prod_erase _ _ (mem_univ i), norm_mul] at hσ
  exact hσ.trans (mul_le_of_le_one_right (norm_nonneg _)
    ((integers F).prod_mem (fun j _ => hg.1 (σ j) j)))

theorem dominant_compare {α : Type*} [LinearOrder α] {μ ν : Fin n → α}
    (hm : Antitone μ) (hn : Antitone ν) (σ : Equiv.Perm (Fin n)) (h : ∀ i, μ (σ i) ≤ ν i) :
    μ ≤ ν := by
  intro j
  rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone hn]
  have hj : j.val < (univ.filter fun i => μ j ≤ μ i).card :=
    (Tuple.lt_card_ge_iff_apply_ge_of_antitone hm).mpr le_rfl
  refine lt_of_lt_of_le hj (card_le_card_of_injOn σ.symm ?_ σ.symm.injective.injOn)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (by simpa using h (σ.symm i))⟩

theorem compare_torus {μ ν : Fin n → ℤ} (hm : Antitone μ) (hn : Antitone ν)
    (h : torus (norm_pos_iff.mp U.norm_pos) μ ∈ doubleCoset (integers F)
      (torus (norm_pos_iff.mp U.norm_pos) ν)) : μ ≤ ν := by
  obtain ⟨g, hg, k, hk, eq⟩ := h
  obtain ⟨σ, hs⟩ := unit_transversal hg
  apply dominant_compare hm hn σ
  intro i
  have e : torus (norm_pos_iff.mp U.norm_pos) μ * k⁻¹ =
      g * torus (norm_pos_iff.mp U.norm_pos) ν := by rw [eq, mul_inv_cancel_right]
  have e' : (Matrix.diagonal (fun j => U.π ^ μ j) * k⁻¹.val) (σ i) i =
      (g.val * Matrix.diagonal (fun j => U.π ^ ν j)) (σ i) i :=
    congrArg (fun a : GroupOf n F => a.val (σ i) i) e
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e'
  have en := congrArg norm e'
  rw [norm_mul, norm_mul, hs, one_mul, norm_zpow, norm_zpow] at en
  apply (zpow_right_strictAnti₀ U.norm_pos U.norm_lt).le_iff_ge.mp
  rw [← en]
  exact mul_le_of_le_one_right (zpow_pos U.norm_pos _).le (hk.2 _ _)

theorem unique_torus_int {μ ν : Fin n → ℤ} (hm : Antitone μ) (hn : Antitone ν)
    (h : torus (norm_pos_iff.mp U.norm_pos) μ ∈ doubleCoset (integers F)
      (torus (norm_pos_iff.mp U.norm_pos) ν)) : μ = ν := by
  refine le_antisymm (U.compare_torus hm hn h) (U.compare_torus hn hm ?_)
  obtain ⟨g, hg, k, hk, eq⟩ := h
  exact ⟨_, (compact _ _).inv_mem hg, _, (compact _ _).inv_mem hk, by simp [eq, mul_assoc]⟩

theorem unique_torus {μ ν : Fin n → ℕ} (hm : Antitone μ) (hn : Antitone ν)
    (h : torus (norm_pos_iff.mp U.norm_pos) (fun i => (μ i : ℤ)) ∈ doubleCoset (integers F)
      (torus (norm_pos_iff.mp U.norm_pos) (fun i => (ν i : ℤ)))) : μ = ν := by
  have e := U.unique_torus_int (fun _ _ hij => Int.ofNat_le.mpr (hm hij))
    (fun _ _ hij => Int.ofNat_le.mpr (hn hij)) h
  exact funext fun i => Int.ofNat_inj.mp (congrFun e i)

/-- Two dominant labels for a common matrix necessarily agree. -/
theorem unique_label {μ ν : Fin n → ℕ} (hm : Antitone μ) (hn : Antitone ν) {x : GroupOf n F}
    (hx : x ∈ doubleCoset (integers F)
      (torus (norm_pos_iff.mp U.norm_pos) (fun i => (μ i : ℤ))))
    (hy : x ∈ doubleCoset (integers F)
      (torus (norm_pos_iff.mp U.norm_pos) (fun i => (ν i : ℤ)))) : μ = ν := by
  apply U.unique_torus hm hn
  obtain ⟨a, ha, b, hb, eq⟩ := hx
  obtain ⟨g, hg, k, hk, eq'⟩ := hy
  let K := compact (integers F) n
  refine ⟨_, K.mul_mem (K.inv_mem ha) hg, _, K.mul_mem hk (K.inv_mem hb), ?_⟩
  rw [eq'] at eq
  simpa [mul_assoc] using (congrArg (fun y => a⁻¹ * y * b⁻¹) eq).symm

end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier.Uniformizer
