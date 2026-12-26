import Conjectures.Collatz.DriftCutoff.Orbit

namespace DCut
open DWB Finset

theorem A_mono {B C : ℕ} (h : B ≤ C) : A B ⊆ A C :=
  fun _ hy => mem_filter.mpr ⟨S_mono h (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩

/-- A monotone family of finite sets of bounded cardinality stabilizes. -/
private theorem stable {N : ℕ} (h : ∀ B, (A B).card ≤ N) : ∃ C, ∀ B, A B ⊆ A C := by
  classical
  let p := fun m : ℕ => ∃ B, (A B).card = m
  have he := Nat.findGreatest_spec (P:=p) (h 0) ⟨0,rfl⟩
  obtain ⟨C,hC⟩ := he
  refine ⟨C,?_⟩
  intro B
  rcases le_total B C with hle|hle
  · exact A_mono hle
  · have hcard : (A B).card ≤ (A C).card := by
      rw [hC]
      exact Nat.le_findGreatest (P:=p) (h B) ⟨B,rfl⟩
    exact (eq_of_subset_of_card_le (A_mono hle) hcard).symm.subset

/-- The largest point of any nonempty invariant family has an odd
predecessor, so bounding just the odd points bounds the entire family. -/
private theorem max_bound {C B y : ℕ} (hs : A B ⊆ A C) (hy : y ∈ S B) : y ≤ 3*C+1 := by
  obtain ⟨z,hz,hm⟩ := exists_max_image (S B) id ⟨y,hy⟩
  obtain ⟨w,hw,he⟩ := mem_image.mp (S_pre B hz)
  have hwz : w ≤ z := hm _ hw
  have hyz : y ≤ z := hm _ hy
  have hw' := (mem_S.mp hw).1
  unfold T at he
  split at he
  · omega
  next he' =>
    have ho : w % 2 = 1 := by omega
    have hwC : w ∈ S C := (mem_filter.mp (hs (mem_filter.mpr ⟨hw,ho⟩))).1
    have hh : w ≤ C := (mem_S.mp hwC).2.2 0
    omega

theorem bounded_iff : bounded ↔ ∃ N : ℕ, ∀ B : ℕ, (A B).card ≤ N := by
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨M,fun B => ?_⟩
    have hs : A B ⊆ Icc 1 M := by
      intro y hy
      obtain ⟨hp,⟨p,hp',he⟩,_⟩ := mem_S.mp (mem_filter.mp hy).1
      exact mem_Icc.mpr ⟨hp,hM y p hp hp' he⟩
    simpa using card_le_card hs
  · rintro ⟨N,hN⟩
    obtain ⟨C,hC⟩ := stable hN
    refine ⟨3*C+1,fun y n hy hn he => ?_⟩
    obtain ⟨B,hB⟩ := periodic_in_S hy hn he
    exact max_bound (hC B) hB

end DCut
