import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaTagHoriz

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1.SAV

theorem Conjectures.Bsd.ShaAvArenaTagFamily : (((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {ι : Type} (s : Finset ι) (Q : ι → Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u), Conjectures.Bsd.ShaAvArenaV2.horizV (∑ j ∈ s, Q j) x = ∑ j ∈ s, Conjectures.Bsd.ShaAvArenaV2.horizV (Q j) x) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {ι : Type} (s : Finset ι) (Q : ι → Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV (∑ j ∈ s, Q j) e x z b = (∑ j ∈ s, Conjectures.Bsd.ShaAvArenaV2.horizV (Q j) x) + (∑ i, ((b : ℤ) * e i) • (∑ j ∈ s, Q j i)) + z ∧ Conjectures.Bsd.ShaAvArenaV2.tagV (∑ j ∈ s, Q j) e x z b = (∑ j ∈ s, Conjectures.Bsd.ShaAvArenaV2.horizV (Q j) x) + (∑ j ∈ s, ∑ i, ((b : ℤ) * e i) • Q j i) + z) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {ι : Type} (s : Finset ι) (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (E : ι → Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q (∑ j ∈ s, E j) x z b = Conjectures.Bsd.ShaAvArenaV2.horizV q x + (∑ j ∈ s, ∑ i, ((b : ℤ) * E j i) • q i) + z ∧ (∑ j ∈ s, Conjectures.Bsd.ShaAvArenaV2.tagV q (E j) x z b) = s.card • Conjectures.Bsd.ShaAvArenaV2.horizV q x + (∑ j ∈ s, ∑ i, ((b : ℤ) * E j i) • q i) + s.card • z))) := by
  classical
  obtain ⟨tag,add,_,zero,_⟩ := Conjectures.Bsd.ShaAvArenaTagHoriz
  have lin {u : ParamV} {ι : Type} (s : Finset ι) (Q : ι → Fin u.d → pΓ u) (x : pBox u) :
      horizV (∑ j ∈ s, Q j) x = ∑ j ∈ s, horizV (Q j) x := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty]
      simp [horizV]
    | @insert j s out ih => rw [Finset.sum_insert out,Finset.sum_insert out,add,ih]
  refine ⟨@lin,?_,?_⟩
  · intro u ι s Q e x z b
    rw [tag,lin]
    simp only [Finset.sum_apply,Finset.smul_sum]
    exact ⟨trivial,by rw [Finset.sum_comm]⟩
  intro u ι s q E x z b
  constructor
  · rw [tag]
    simp only [Finset.sum_apply, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
  · simp only [tag,Finset.sum_add_distrib, Finset.sum_const]
