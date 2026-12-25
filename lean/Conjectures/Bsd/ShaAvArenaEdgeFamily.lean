import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgePair

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1.SAV

theorem Conjectures.Bsd.ShaAvArenaEdgeFamily : (((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {ι : Type} (s : Finset ι) (E : ι → Fin u.d → ℤ), (∀ j ∈ s, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV (E j)) → ∀ i, |(∑ j ∈ s, E j) i| ≤ (s.card : ℤ) ∧ (∑ j ∈ s, |E j i|) ≤ (s.card : ℤ) ∧ |(∑ j ∈ s, E j) i| ≤ ∑ j ∈ s, |E j i|) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {ι : Type} (s : Finset ι) (E : ι → Fin u.d → ℤ), (∀ j ∈ s, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV (E j)) → (∑ i, |(∑ j ∈ s, E j) i|) ≤ (s.card : ℤ) * (u.d : ℤ) ∧ (∑ i, |(∑ j ∈ s, E j) i|) ≤ ∑ j ∈ s, ∑ i, |E j i| ∧ (∑ i, (∑ j ∈ s, E j) i) = ∑ j ∈ s, ∑ i, E j i) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {ι : Type} (s : Finset ι) (E : ι → Fin u.d → ℤ) (f : Fin u.d → ℤ), (∀ j ∈ s, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV (E j)) → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → |(∑ i, (∑ j ∈ s, E j) i * f i)| ≤ (s.card : ℤ) * (u.d : ℤ) ∧ |(∑ i, f i * (∑ j ∈ s, E j) i)| ≤ (s.card : ℤ) * (u.d : ℤ) ∧ (s = ∅ → (∑ j ∈ s, E j) = 0 ∧ (∑ i, |(∑ j ∈ s, E j) i|) = 0)))) := by
  classical
  have pair := @Conjectures.Bsd.ShaAvArenaEdgePair
  have bound {u : ParamV} {ι : Type} (s : Finset ι) (E : ι → Fin u.d → ℤ)
      (h : ∀ j ∈ s, IsEdgeV (E j)) (i : Fin u.d) :
      |(∑ j ∈ s, E j) i| ≤ (s.card : ℤ) ∧ (∑ j ∈ s, |E j i|) ≤ (s.card : ℤ) ∧
      |(∑ j ∈ s, E j) i| ≤ ∑ j ∈ s, |E j i| := by
    rw [Finset.sum_apply]
    have a := Finset.abs_sum_le_sum_abs (fun j => E j i) s
    have b : (∑ j ∈ s, |E j i|) ≤ ∑ _j ∈ s, (1:ℤ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have p := (pair.1 (h j hj) (h j hj) i).2.1
      rw [Pi.add_apply,abs_le] at p
      rw [abs_le]
      omega
    simp at b
    exact ⟨a.trans b,b,a⟩
  refine ⟨@bound,?_,?_⟩
  · intro u ι s E h
    refine ⟨?_,?_,?_⟩
    · simpa [mul_comm] using Finset.sum_le_sum
        (s:=Finset.univ) (fun i _ => (bound s E h i).1)
    · rw [Finset.sum_comm (s:=s)]
      exact Finset.sum_le_sum fun i _ => (bound s E h i).2.2
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
  intro u ι s E f h hf
  have c : |∑ i, (∑ j ∈ s, E j) i * f i| ≤ (s.card:ℤ) * (u.d:ℤ) := by
    simp only [Finset.sum_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s:=s) (fun j hj => (pair.2.1 (h j hj) hf).2.2.2.1)
  exact ⟨c,by simpa only [mul_comm] using c,by rintro rfl; simp⟩
