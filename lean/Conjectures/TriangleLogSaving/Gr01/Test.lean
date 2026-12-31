import Mathlib

namespace GR
open Module Submodule

private theorem selectTests {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (F : ℤ → Dual ℝ V) :
    ∃ Z : Finset ℤ, Z.card ≤ finrank ℝ V ∧
      ∀ v : V, (∀ z ∈ Z, F z v = 0) → ∀ z, F z v = 0 := by
  classical
  obtain ⟨u,hu,hsp,-⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range F)
  have hpre : ∀ i, ∃ z, F z = u i := hu
  choose x hx using hpre
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq
  · intro v hv z
    have hle : span ℝ (Set.range F) ≤ LinearMap.ker (Dual.eval ℝ V v) := by
      rw [← hsp, span_le]
      rintro _ ⟨i,rfl⟩
      rw [← hx i]
      exact hv (x i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact hle (subset_span (Set.mem_range_self z))

theorem test (H Y : Finset ℤ) (g a : ℤ → ℝ) :
    ∃ Z : Finset ℤ, Z.card ≤ Y.card + 1 ∧ ∀ v : ℤ → ℝ,
      (∀ z ∉ Y, v z = 0) → (∀ z ∈ Z, a z = ∑ j ∈ H, g j * v (z-j)) →
      ∀ z, a z = ∑ j ∈ H, g j * v (z-j) := by
  classical
  let V := (↥Y → ℝ) × ℝ
  let readY (t : ℤ) : Dual ℝ V :=
    if h : t ∈ Y then
      (LinearMap.proj (⟨t,h⟩ : ↥Y)).comp (LinearMap.fst ℝ (↥Y → ℝ) ℝ)
    else 0
  let F (z : ℤ) : Dual ℝ V :=
    a z • LinearMap.snd ℝ (↥Y → ℝ) ℝ - ∑ j ∈ H, g j • readY (z-j)
  obtain ⟨Z,hZ,h⟩ := selectTests F
  refine ⟨Z, ?_, ?_⟩
  · simpa [V, Module.finrank_prod] using hZ
  · intro v hv htest z
    let u : V := (fun i : ↥Y => v i.val, 1)
    have hu (t : ℤ) : readY t u = v t := by
      by_cases ht : t ∈ Y
      · rw [show readY t = _ from dif_pos ht]
        rfl
      · simp [readY,ht,hv t ht]
    have hf (t : ℤ) : F t u = 0 ↔ a t = ∑ j ∈ H, g j * v (t-j) := by
      simp only [F, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        hu, smul_eq_mul, sub_eq_zero]
      change a t * 1 = _ ↔ _
      rw [mul_one]
    exact (hf z).mp (h u (fun t ht => (hf t).mpr (htest t ht)) z)

end GR
