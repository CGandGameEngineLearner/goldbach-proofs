import Conjectures.TriangleLogSaving.Gc06.Ridge

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Coordinate equivalence and cut transport adapted from
-- Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.RelativeSzemeredi.
namespace TileC
noncomputable section
open Finset BigOperators GreenTao

private def ridge_coordEquiv {r N : ℕ} [NeZero N] [Fact N.Prime] (R : Ridge (r + 1)) (hrN : r + 1 < N)
    (j : Fin (r + 1)) :
    ZMod N × (Fin r → ZMod N) ≃ (Fin (r + 1) → ZMod N) where
  toFun p := j.insertNth p.1 (fun i => ((R.c j (j.succAbove i) : ZMod N))⁻¹ * p.2 i)
  invFun x := (x j, fun i => (R.c j (j.succAbove i) : ZMod N) * x (j.succAbove i))
  left_inv p := by
    rcases p with ⟨a, y⟩
    refine Prod.ext ?_ ?_
    · simp [Fin.insertNth_apply_same]
    · funext i
      dsimp only
      rw [Fin.insertNth_apply_succAbove]
      exact mul_inv_cancel_left₀ (coeff R hrN j _ (Fin.succAbove_ne j i)) (y i)
  right_inv x := by
    funext m
    dsimp only
    by_cases hmj : m = j
    · rw [hmj]
      simp [Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      rw [Fin.insertNth_apply_succAbove]
      exact inv_mul_cancel_left₀ (coeff R hrN j _ (Fin.succAbove_ne j i)) (x (j.succAbove i))

private theorem ridge_coordEquiv_apply_same {r N : ℕ} [NeZero N] [Fact N.Prime] (R : Ridge (r + 1)) (hrN : r + 1 < N)
    (j : Fin (r + 1)) (a : ZMod N) (y : Fin r → ZMod N) :
    ridge_coordEquiv R hrN j (a, y) j = a := by
  simp [ridge_coordEquiv]

private theorem ridge_coordEquiv_apply_succAbove {r N : ℕ} [NeZero N] [Fact N.Prime]
    (R : Ridge (r + 1)) (hrN : r + 1 < N) (j : Fin (r + 1)) (a : ZMod N) (y : Fin r → ZMod N) (i : Fin r) :
    ridge_coordEquiv R hrN j (a, y) (j.succAbove i) = ((R.c j (j.succAbove i) : ZMod N))⁻¹ * y i := by
  simp [ridge_coordEquiv]

private theorem ridge_gtForm_coordEquiv {r N : ℕ} [NeZero N] [Fact N.Prime] (R : Ridge (r + 1)) (hrN : r + 1 < N)
    (j : Fin (r + 1)) (a : ZMod N) (y : Fin r → ZMod N) :
    lin R j (ridge_coordEquiv R hrN j (a, y)) = ∑ i : Fin r, y i := by
  unfold lin
  rw [Fin.sum_univ_succAbove _ j]
  simp only [R.diag, Int.cast_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ridge_coordEquiv_apply_succAbove]
  exact mul_inv_cancel_left₀ (coeff R hrN j _ (Fin.succAbove_ne j i)) (y i)

private theorem ridge_prod_erase_succAbove {r : ℕ} (j : Fin (r + 1)) (f : Fin (r + 1) → ℝ) :
    ∏ m ∈ Finset.univ.erase j, f m = ∏ i : Fin r, f (j.succAbove i) := by
  symm
  refine Finset.prod_nbij (fun i => j.succAbove i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j i, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h
    exact Fin.succAbove_right_injective h
  · intro m hm
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hm).1
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro _ _
    rfl

private theorem ridge_hcut_eq_cutCorr {r N : ℕ} [NeZero N] [Fact N.Prime] (R : Ridge (r + 1)) (hrN : r + 1 < N)
    (j : Fin (r + 1)) (F : ZMod N → ℝ)
    (v : Fin (r + 1) → (Fin (r + 1) → ZMod N) → ℝ)
    (u : Fin r → (Fin r → ZMod N) → ℝ)
    (hvu : ∀ a y i, v (j.succAbove i) (ridge_coordEquiv R hrN j (a, y)) = u i y) :
    (∑ x : Fin (r + 1) → ZMod N,
        F (lin R j x) * ∏ m ∈ Finset.univ.erase j, v m x) / (N : ℝ) ^ (r + 1) =
      cutCorr r N F u := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum :
      ∑ x : Fin (r + 1) → ZMod N,
          F (lin R j x) * ∏ m ∈ Finset.univ.erase j, v m x =
        (N : ℝ) * ∑ y : Fin r → ZMod N, F (∑ i : Fin r, y i) * ∏ i : Fin r, u i y := by
    rw [← Equiv.sum_comp (ridge_coordEquiv R hrN j), Fintype.sum_prod_type]
    have hinner : ∀ a : ZMod N,
        ∑ y : Fin r → ZMod N,
            F (lin R j (ridge_coordEquiv R hrN j (a, y))) *
              ∏ m ∈ Finset.univ.erase j, v m (ridge_coordEquiv R hrN j (a, y)) =
          ∑ y : Fin r → ZMod N, F (∑ i : Fin r, y i) * ∏ i : Fin r, u i y := by
      intro a
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ridge_gtForm_coordEquiv R hrN j a y, ridge_prod_erase_succAbove]
      congr 1
      exact Finset.prod_congr rfl fun i _ => hvu a y i
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [hsum, cutCorr, pow_succ', mul_div_mul_left _ _ hNne]

private theorem ridge_cutSmall_of_hCutSmall {r N : ℕ} [NeZero N] [Fact N.Prime] (R : Ridge (r + 1)) (hrN : r + 1 < N)
    (j : Fin (r + 1)) (F : ZMod N → ℝ) (ε : ℝ)
    (hH : HCutSmall (r + 1) N j (fun x => F (lin R j x)) ε) :
    CutSmall r N F ε := by
  intro u hu
  let v : Fin (r + 1) → (Fin (r + 1) → ZMod N) → ℝ :=
    j.insertNth (fun _ => 1) (fun i x => u i ((ridge_coordEquiv R hrN j).symm x).2)
  have hv1 : ∀ m x, 0 ≤ v m x ∧ v m x ≤ 1 := by
    intro m x
    by_cases hmj : m = j
    · rw [hmj]
      dsimp only [v]
      rw [Fin.insertNth_apply_same]
      exact ⟨zero_le_one, le_refl 1⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      dsimp only [v]
      rw [Fin.insertNth_apply_succAbove]
      exact hu.1 i _
  have hv2 : ∀ m, IndepOf m (v m) := by
    intro m x x' hxx'
    by_cases hmj : m = j
    · rw [hmj]
      dsimp only [v]
      rw [Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      dsimp only [v]
      rw [Fin.insertNth_apply_succAbove]
      refine hu.2 i _ _ fun l hli => ?_
      change (R.c j (j.succAbove l) : ZMod N) * x (j.succAbove l) =
        (R.c j (j.succAbove l) : ZMod N) * x' (j.succAbove l)
      rw [hxx' (j.succAbove l) (fun h => hli (Fin.succAbove_right_injective h))]
  have hv3 : ∀ m, IndepOf j (v m) := by
    intro m x x' hxx'
    by_cases hmj : m = j
    · rw [hmj]
      dsimp only [v]
      rw [Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      dsimp only [v]
      rw [Fin.insertNth_apply_succAbove]
      congr 1
      funext l
      change (R.c j (j.succAbove l) : ZMod N) * x (j.succAbove l) =
        (R.c j (j.succAbove l) : ZMod N) * x' (j.succAbove l)
      rw [hxx' (j.succAbove l) (Fin.succAbove_ne j l)]
  have hvu : ∀ a y i, v (j.succAbove i) (ridge_coordEquiv R hrN j (a, y)) = u i y := by
    intro a y i
    dsimp only [v]
    rw [Fin.insertNth_apply_succAbove, Equiv.symm_apply_apply]
  rw [← ridge_hcut_eq_cutCorr R hrN j F v u hvu]
  exact hH v hv1 hv2 hv3

private theorem ridge_hCutSmall_of_cutSmall {r N : ℕ} [NeZero N] [Fact N.Prime] (R : Ridge (r + 1)) (hrN : r + 1 < N)
    (j : Fin (r + 1)) (F : ZMod N → ℝ) (ε : ℝ) (hC : CutSmall r N F ε) :
    HCutSmall (r + 1) N j (fun x => F (lin R j x)) ε := by
  intro v hv1 hv2 hv3
  let u : Fin r → (Fin r → ZMod N) → ℝ :=
    fun i y => v (j.succAbove i) (ridge_coordEquiv R hrN j (0, y))
  have hu : CutTest r u := by
    refine ⟨fun i y => hv1 (j.succAbove i) (ridge_coordEquiv R hrN j (0, y)), ?_⟩
    intro i y y' hyy'
    refine hv2 (j.succAbove i) _ _ fun m hm => ?_
    by_cases hmj : m = j
    · rw [hmj, ridge_coordEquiv_apply_same, ridge_coordEquiv_apply_same]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hmj
      have hli : l ≠ i := fun h => hm (by rw [h])
      rw [ridge_coordEquiv_apply_succAbove, ridge_coordEquiv_apply_succAbove, hyy' l hli]
  have hvu : ∀ a y i, v (j.succAbove i) (ridge_coordEquiv R hrN j (a, y)) = u i y := by
    intro a y i
    refine hv3 (j.succAbove i) _ _ fun m hmj => ?_
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hmj
    rw [ridge_coordEquiv_apply_succAbove, ridge_coordEquiv_apply_succAbove]
  rw [ridge_hcut_eq_cutCorr R hrN j F v u hvu]
  exact hC u hu

theorem cuts {k N : ℕ} [NeZero N] [Fact N.Prime] (R : Ridge k) (hk : k < N)
    (j : Fin k) (F : ZMod N → ℝ) (ε : ℝ) :
    HCutSmall k N j (fun x => F (lin R j x)) ε ↔ CutSmall (k-1) N F ε := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ r =>
    exact ⟨ridge_cutSmall_of_hCutSmall R hk j F ε, ridge_hCutSmall_of_cutSmall R hk j F ε⟩

end
end TileC
