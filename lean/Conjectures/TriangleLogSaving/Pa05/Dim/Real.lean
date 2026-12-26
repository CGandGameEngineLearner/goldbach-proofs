import Conjectures.TriangleLogSaving.Pa05.Dim.RealMid
import Conjectures.TriangleLogSaving.Pa05.Dim.RealSeed

/- SPDX-License-Identifier: Apache-2.0
   The old seeds and the one-extra-cut seeds are realized in the
   original real readout space, with their prescribed scale. -/
namespace CollisionSpan
open XFour Finset

theorem old_seed_from_support {S : Finset ℕ} {f : ℕ → ℤ}
    (data : goodSeed S f) (h : S ∈ catalog) : seed S f ∈ space M := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp h
  obtain ⟨⟨hi,hj,hk,sub⟩,_⟩ := checked n (mem_range.mp hn)
  obtain ⟨m,pos,a,b,c⟩ := midpoint _ _ _ hi hj hk
  refine realize_base data ⟨m,pos,?_⟩
  intro i h
  have st := sub h
  simp only [mem_insert,mem_singleton] at st
  rcases st with rfl|rfl|rfl
  · exact a
  · exact b
  · exact c

theorem quiet_seed {A S : Finset ℕ} {f p : ℕ → ℤ} {den : ℤ}
    (data : goodSeed S f) (rp : response p A den)
    (h : S ∈ catalog) (quiet : (∑ i ∈ S, p i * f i) = 0) :
    seed S f ∈ space (insert A M) := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp h
  obtain ⟨⟨hi,hj,hk,sub⟩,_⟩ := checked n (mem_range.mp hn)
  obtain ⟨m,pos,a,b,c⟩ := midpoint _ _ _ hi hj hk
  refine realize_seed data rp ⟨m,pos,?_,Or.inl quiet⟩
  intro i h
  have st := sub h
  simp only [mem_insert,mem_singleton] at st
  rcases st with rfl|rfl|rfl
  · exact a
  · exact b
  · exact c

end CollisionSpan
