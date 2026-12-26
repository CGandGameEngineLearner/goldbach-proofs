import Conjectures.Goldbach.Ogp06SquareMobius.Geo.Tate

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Geo.Marked.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open WeierstrassCurve RamanujanPetersson
namespace OgpMobiusProof

/-! The marked level is read off from the x-coordinate of a division point. -/
noncomputable section
namespace OGP.Geo
open Polynomial WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson
  RamanujanPeterssonGeneral Dw Finset

variable {F : Type} [Field F] [DecidableEq F] {s x y : F} {M : ℕ}
theorem exclude_iff (m : 0 < M) (u : (curve s).Δ ≠ 0)
    (v : (curve s).toAffine.Nonsingular x y)
    (a : M • Point.some x y v = Point.some 0 0 (origin u)) :
    addOrderOf (Point.some x y v) = 5*M ↔ atXY s x (exclude M) ≠ 0 := by
  have b : (5*M) • Point.some x y v = 0 := by
    rw [mul_smul,a,← origin_order u]
    exact addOrderOf_nsmul_eq_zero _
  rw [addOrderOf_eq_iff (by omega : 0 < 5*M),and_iff_right b,exclude_at,prod_ne_zero_iff]
  simp only [mem_Ico,ne_eq,eval_ΨSq_eq_zero_iff_nsmul _ v]
  exact forall_congr' fun j => ⟨fun h l => h l.2 l.1,fun h l d => h ⟨d,l⟩⟩

def labelled (M : ℕ) (s x y : F) : Prop :=
  OrdAt (curve s) (5*M) x y ∧ MulAt (curve s) M x y 0 0

theorem marked_iff (m : 0 < M) (e : (M:F) ≠ 0) (u : (curve s).Δ ≠ 0) (x : F) :
    (atXY s x (cover M) = 0 ∧ atXY s x (exclude M) ≠ 0) ↔ ∃ y, labelled M s x y := by
  haveI := elliptic u
  have d := eval_Φ_sub_eq_zero_iff (curve s) e (origin u) (origin_two u) x
  rw [C_0,zero_mul,sub_zero] at d
  rw [cover_at,d]
  constructor
  · rintro ⟨⟨y,v,t⟩,w⟩
    exact ⟨y,⟨v,(exclude_iff m u v t).mpr w⟩,v,origin u,t⟩
  rintro ⟨y,⟨v,t⟩,_,_,w⟩
  exact ⟨⟨y,v,w⟩,(exclude_iff m u v w).mp t⟩

theorem marked_unique (u : (curve s).Δ ≠ 0)
    {y' : F} (a : labelled M s x y) (b : labelled M s x y') : y = y' := by
  haveI := elliptic u
  obtain ⟨v,_,r⟩ := a.2
  obtain ⟨v',_,t⟩ := b.2
  have k := eq_of_xCoord_eq (curve s) (origin u) (origin_two u) r t
    (by rw [Point.xCoord_some,Point.xCoord_some])
  exact (Point.some.injEq _ _ _ _ _ _ |>.mp k).2

variable [Fintype F]

open Classical in
theorem marked_card (m : 0 < M) (e : (M:F) ≠ 0) (u : (curve s).Δ ≠ 0) :
    (univ.filter fun xy : F × F => labelled M s xy.1 xy.2).card =
      marked (cover M) (exclude M) s := by
  unfold marked
  apply card_bij (fun xy _ => xy.1)
  · rintro ⟨x,y⟩ h
    exact mem_filter.mpr ⟨mem_univ _,(marked_iff m e u x).mpr ⟨y,(mem_filter.mp h).2⟩⟩
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' t
    change x=x' at t
    subst x'
    exact Prod.ext rfl (marked_unique u (x:=x) (mem_filter.mp h).2 (mem_filter.mp h').2)
  intro x h
  obtain ⟨y,a⟩ := (marked_iff m e u x).mp (mem_filter.mp h).2
  exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩

theorem marked_le (M : ℕ) (s : F) : marked (cover M) (exclude M) s ≤ M^2 := by
  have h : (curve s).Φ (M:ℤ) ≠ 0 := by
    have a := (cover_monic M).map (atS s)
    rw [cover_map,atS_X] at a
    exact a.ne_zero
  have v : ((curve s).Φ (M:ℤ)).natDegree = M^2 := by rw [natDegree_Φ];simp
  rw [← v]
  apply card_le_degree_of_subset_roots
  intro x hx
  rw [mem_roots h,IsRoot.def,← cover_at]
  exact (mem_filter.mp hx).2.1
end OGP.Geo
