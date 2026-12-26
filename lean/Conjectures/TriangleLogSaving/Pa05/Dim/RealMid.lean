import Conjectures.TriangleLogSaving.Pa05.Dim.Base

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OV/Midpoint and lausegeorge's Nx01,
   goldbach-proofs commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
   Here the third bisector is an arbitrary allowed supplemental row. -/
namespace CollisionSpan
open XFour Finset
open XFour.Balance in
set_option maxHeartbeats 2500000 in
theorem extra_mid {i j : ℕ} {A : Finset ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (ha : A ⊆ D) (sz : A.card ≤ 4) (a : fits (r i) (r j))
    (b : fits (r i) A) (c : fits (r j) A) :
    ∃ m, pos m ∧ sc m (r i) = 0 ∧ sc m (r j) = 0 ∧ sc m A = 0 := by
  obtain ⟨hij,diJ,djI⟩ := a
  obtain ⟨hik,diK,dkI⟩ := b
  obtain ⟨hjk,djK,dkJ⟩ := c
  let P0 := region (r i) (r j) A false false false
  let N0 := region (r i) (r j) A true true true
  let P1 := region (r i) (r j) A false true true
  let N1 := region (r i) (r j) A true false false
  let P2 := region (r i) (r j) A true false true
  let N2 := region (r i) (r j) A false true false
  let P3 := region (r i) (r j) A true true false
  let N3 := region (r i) (r j) A false false true
  have out : P0.Nonempty := outside (rowOK i hi).2 (rowOK j hj).2 (show A.card ≤ 56 by omega)
  have e01 : P0.Nonempty ∨ N1.Nonempty := Or.inl out
  have e02 : P0.Nonempty ∨ N2.Nonempty := Or.inl out
  have e03 : P0.Nonempty ∨ N3.Nonempty := Or.inl out
  have e10 : P1.Nonempty ∨ N0.Nonempty := by
    obtain ⟨x,hu,hv⟩ := hjk
    have hx := (rowOK j hj).1 hu
    by_cases hc : x ∈ r i
    · exact Or.inr ⟨x, by simp [N0,region,hx,hu,hv,hc]⟩
    · exact Or.inl ⟨x, by simp [P1,region,hx,hu,hv,hc]⟩
  have e12 : P1.Nonempty ∨ N2.Nonempty := by
    obtain ⟨x,hu,hv⟩ := djI
    have hx := (rowOK j hj).1 hu
    by_cases hc : x ∈ A
    · exact Or.inl ⟨x, by simp [P1,region,hx,hu,hv,hc]⟩
    · exact Or.inr ⟨x, by simp [N2,region,hx,hu,hv,hc]⟩
  have e13 : P1.Nonempty ∨ N3.Nonempty := by
    obtain ⟨x,hu,hv⟩ := dkI
    have hx := ha hu
    by_cases hc : x ∈ r j
    · exact Or.inl ⟨x, by simp [P1,region,hx,hu,hv,hc]⟩
    · exact Or.inr ⟨x, by simp [N3,region,hx,hu,hv,hc]⟩
  have e20 : P2.Nonempty ∨ N0.Nonempty := by
    obtain ⟨x,hu,hv⟩ := hik
    have hx := (rowOK i hi).1 hu
    by_cases hc : x ∈ r j
    · exact Or.inr ⟨x, by simp [N0,region,hx,hu,hv,hc]⟩
    · exact Or.inl ⟨x, by simp [P2,region,hx,hu,hv,hc]⟩
  have e21 : P2.Nonempty ∨ N1.Nonempty := by
    obtain ⟨x,hu,hv⟩ := diJ
    have hx := (rowOK i hi).1 hu
    by_cases hc : x ∈ A
    · exact Or.inl ⟨x, by simp [P2,region,hx,hu,hv,hc]⟩
    · exact Or.inr ⟨x, by simp [N1,region,hx,hu,hv,hc]⟩
  have e23 : P2.Nonempty ∨ N3.Nonempty := by
    obtain ⟨x,hu,hv⟩ := dkJ
    have hx := ha hu
    by_cases hc : x ∈ r i
    · exact Or.inl ⟨x, by simp [P2,region,hx,hu,hv,hc]⟩
    · exact Or.inr ⟨x, by simp [N3,region,hx,hu,hv,hc]⟩
  have e30 : P3.Nonempty ∨ N0.Nonempty := by
    obtain ⟨x,hu,hv⟩ := hij
    have hx := (rowOK i hi).1 hu
    by_cases hc : x ∈ A
    · exact Or.inr ⟨x, by simp [N0,region,hx,hu,hv,hc]⟩
    · exact Or.inl ⟨x, by simp [P3,region,hx,hu,hv,hc]⟩
  have e31 : P3.Nonempty ∨ N1.Nonempty := by
    obtain ⟨x,hu,hv⟩ := diK
    have hx := (rowOK i hi).1 hu
    by_cases hc : x ∈ r j
    · exact Or.inl ⟨x, by simp [P3,region,hx,hu,hv,hc]⟩
    · exact Or.inr ⟨x, by simp [N1,region,hx,hu,hv,hc]⟩
  have e32 : P3.Nonempty ∨ N2.Nonempty := by
    obtain ⟨x,hu,hv⟩ := djK
    have hx := (rowOK j hj).1 hu
    by_cases hc : x ∈ r i
    · exact Or.inl ⟨x, by simp [P3,region,hx,hu,hv,hc]⟩
    · exact Or.inr ⟨x, by simp [N2,region,hx,hu,hv,hc]⟩
  let p : Prop := P0.Nonempty ∧ P1.Nonempty ∧ P2.Nonempty ∧ P3.Nonempty
  let n : Prop := N0.Nonempty ∧ N1.Nonempty ∧ N2.Nonempty ∧ N3.Nonempty
  let m0 := piece P0 N0 p n
  have b0 := piece_read P0 N0 p n (fun h => h.1) (fun h => h.1)
    (filter_subset _ _) (filter_subset _ _)
  have g0 {x : ℕ} (h : x ∈ P0 ∨ x ∈ N0) : 0 < m0 x := by
    refine piece_pos P0 N0 p n ?_ ?_ h
    · intro u
      by_cases z : N0.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨u,e10.resolve_right z,e20.resolve_right z,e30.resolve_right z⟩
    · intro u
      by_cases z : P0.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨u,e01.resolve_left z,e02.resolve_left z,e03.resolve_left z⟩
  let m1 := piece P1 N1 p n
  have b1 := piece_read P1 N1 p n (fun h => h.2.1) (fun h => h.2.1)
    (filter_subset _ _) (filter_subset _ _)
  have g1 {x : ℕ} (h : x ∈ P1 ∨ x ∈ N1) : 0 < m1 x := by
    refine piece_pos P1 N1 p n ?_ ?_ h
    · intro u
      by_cases z : N1.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨e01.resolve_right z,u,e21.resolve_right z,e31.resolve_right z⟩
    · intro u
      by_cases z : P1.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨e10.resolve_left z,u,e12.resolve_left z,e13.resolve_left z⟩
  let m2 := piece P2 N2 p n
  have b2 := piece_read P2 N2 p n (fun h => h.2.2.1) (fun h => h.2.2.1)
    (filter_subset _ _) (filter_subset _ _)
  have g2 {x : ℕ} (h : x ∈ P2 ∨ x ∈ N2) : 0 < m2 x := by
    refine piece_pos P2 N2 p n ?_ ?_ h
    · intro u
      by_cases z : N2.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨e02.resolve_right z,e12.resolve_right z,u,e32.resolve_right z⟩
    · intro u
      by_cases z : P2.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨e20.resolve_left z,e21.resolve_left z,u,e23.resolve_left z⟩
  let m3 := piece P3 N3 p n
  have b3 := piece_read P3 N3 p n (fun h => h.2.2.2) (fun h => h.2.2.2)
    (filter_subset _ _) (filter_subset _ _)
  have g3 {x : ℕ} (h : x ∈ P3 ∨ x ∈ N3) : 0 < m3 x := by
    refine piece_pos P3 N3 p n ?_ ?_ h
    · intro u
      by_cases z : N3.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨e03.resolve_right z,e13.resolve_right z,e23.resolve_right z,u⟩
    · intro u
      by_cases z : P3.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨e30.resolve_left z,e31.resolve_left z,e32.resolve_left z,u⟩
  refine ⟨m0 + m1 + m2 + m3, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Pi.add_apply]
    have z0 : 0 ≤ m0 x := piece_nonneg _ _ _ _ _
    have z1 : 0 ≤ m1 x := piece_nonneg _ _ _ _ _
    have z2 : 0 ≤ m2 x := piece_nonneg _ _ _ _ _
    have z3 : 0 ≤ m3 x := piece_nonneg _ _ _ _ _
    have cells : (x ∈ P0 ∨ x ∈ N0) ∨ (x ∈ P1 ∨ x ∈ N1) ∨
        (x ∈ P2 ∨ x ∈ N2) ∨ (x ∈ P3 ∨ x ∈ N3) := by
      by_cases u : x ∈ r i <;> by_cases v : x ∈ r j <;> by_cases w : x ∈ A <;>
        simp [P0,N0,P1,N1,P2,N2,P3,N3,region,hx,u,v,w]
    rcases cells with h|h|h|h
    · linarith only [g0 h,z1,z2,z3]
    · linarith only [g1 h,z0,z2,z3]
    · linarith only [g2 h,z0,z1,z3]
    · linarith only [g3 h,z0,z1,z2]
  · rw [sc_add,sc_add,sc_add,
      b0 (r i) false (fun _ h => (mem_filter.mp h).2.1)
        (fun _ h => (mem_filter.mp h).2.1),
      b1 (r i) false (fun _ h => (mem_filter.mp h).2.1)
        (fun _ h => (mem_filter.mp h).2.1),
      b2 (r i) true (fun _ h => (mem_filter.mp h).2.1)
        (fun _ h => (mem_filter.mp h).2.1),
      b3 (r i) true (fun _ h => (mem_filter.mp h).2.1)
        (fun _ h => (mem_filter.mp h).2.1)]
    simp
    ring
  · rw [sc_add,sc_add,sc_add,
      b0 (r j) false (fun _ h => (mem_filter.mp h).2.2.1)
        (fun _ h => (mem_filter.mp h).2.2.1),
      b1 (r j) true (fun _ h => (mem_filter.mp h).2.2.1)
        (fun _ h => (mem_filter.mp h).2.2.1),
      b2 (r j) false (fun _ h => (mem_filter.mp h).2.2.1)
        (fun _ h => (mem_filter.mp h).2.2.1),
      b3 (r j) true (fun _ h => (mem_filter.mp h).2.2.1)
        (fun _ h => (mem_filter.mp h).2.2.1)]
    simp
  · rw [sc_add,sc_add,sc_add,
      b0 A false (fun _ h => (mem_filter.mp h).2.2.2)
        (fun _ h => (mem_filter.mp h).2.2.2),
      b1 A true (fun _ h => (mem_filter.mp h).2.2.2)
        (fun _ h => (mem_filter.mp h).2.2.2),
      b2 A true (fun _ h => (mem_filter.mp h).2.2.2)
        (fun _ h => (mem_filter.mp h).2.2.2),
      b3 A false (fun _ h => (mem_filter.mp h).2.2.2)
        (fun _ h => (mem_filter.mp h).2.2.2)]
    simp

end CollisionSpan
