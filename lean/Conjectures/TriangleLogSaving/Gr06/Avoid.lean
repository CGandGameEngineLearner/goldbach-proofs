import Conjectures.TriangleLogSaving.Gr06.BCube

open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV
open EngineV

private def absList (N d : ℕ) : Finset ℕ :=
  Icc 1 (Nat.sqrt (2*N)) ∪ (Icc 1 (Nat.sqrt (2*N))).image (fun i => d / i)

private theorem absMem {N d v : ℕ} (hp : 0 < d) (hd : d ≤ 2*N) (hv : v ∣ d) :
    v ∈ absList N d := by
  obtain ⟨u,rfl⟩ := hv
  have h2 := Nat.pos_of_mul_pos_left hp
  have h1 := Nat.pos_of_mul_pos_right hp
  rcases le_total v u with h|h
  · exact mem_union_left _ (mem_Icc.mpr ⟨h1,Nat.le_sqrt.mpr
      ((Nat.mul_le_mul_left v h).trans hd)⟩)
  exact mem_union_right _ (mem_image.mpr ⟨u,mem_Icc.mpr ⟨h2,Nat.le_sqrt.mpr
      ((Nat.mul_le_mul_right u h).trans hd)⟩,Nat.mul_div_cancel _ h2⟩)

private def signedList (N x d : ℕ) : Finset ℕ :=
  (absList N d).image (fun i => x+i) ∪ (absList N d).image (fun i => x-i)

private theorem signedSize (N x d : ℕ) :
    (signedList N x d).card ≤ 4*Nat.sqrt (2*N) := by
  have h : (absList N d).card ≤ 2*Nat.sqrt (2*N) := by
    refine (card_union_le _ _).trans ((Nat.add_le_add le_rfl card_image_le).trans ?_)
    simp [Nat.card_Icc, two_mul]
  exact (card_union_le _ _).trans
    ((Nat.add_le_add (card_image_le.trans h) (card_image_le.trans h)).trans (by omega))

theorem avoid_bound {N T M : ℕ} (ht : T ≤ N) (hn : 1 ≤ N)
    (D : Finset ℤ) (hd : D.card ≤ 8) (hu : ∀ a ∈ D, |a| ≤ N)
    (S : Finset ℕ) (hs : S ⊆ cells T M) (x : ℕ) :
    ((S.filter (fun y => x = y ∨ ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ ((y:ℤ)-x) ∣ a-b)).card : ℝ)
        ≤ 1000 * Real.sqrt N := by
  let F := fun p : ℤ × ℤ => signedList N x (p.1-p.2).natAbs
  have hsize : (insert x ((D ×ˢ D).biUnion F)).card ≤ 256*Nat.sqrt (2*N)+1 := by
    apply (card_insert_le _ _).trans
    refine Nat.add_le_add ?_ le_rfl
    calc
      _ ≤ ∑ _p ∈ D ×ˢ D, 4*Nat.sqrt (2*N) :=
        card_biUnion_le.trans (sum_le_sum fun _ _ => signedSize _ _ _)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,card_product,← mul_assoc]
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right 4 (Nat.mul_le_mul hd hd)))
  refine le_trans (b := ((insert x ((D ×ˢ D).biUnion F)).card : ℝ)) ?_ ?_
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    have hyt := (mem_range.mp (mem_filter.mp (hs hy)).1).trans_le ht
    rcases h with rfl | ⟨a,ha,b,hb,hab,hdiv⟩
    · exact mem_insert_self _ _
    have ha' := abs_le.mp (hu a ha)
    have hb' := abs_le.mp (hu b hb)
    obtain ⟨c,hc⟩ := hdiv
    have hv : ((y:ℤ)-x).natAbs ∣ (a-b).natAbs := ⟨c.natAbs, by rw [hc,Int.natAbs_mul]⟩
    have hv' := absMem (N := N) (by omega) (by omega) hv
    refine mem_insert_of_mem (mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩)
    change y ∈ signedList N x (a-b).natAbs
    rcases le_total x y with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨_,hv',by omega⟩)
    exact mem_union_right _ (mem_image.mpr ⟨_,hv',by omega⟩)
  have hroot : (Nat.sqrt (2*N) : ℝ) ≤ 2*Real.sqrt N := by
    apply Real.nat_sqrt_le_real_sqrt.trans
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    linarith
  have hone : 1 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by simpa using (Nat.cast_le (α := ℝ)).mpr hn)
  have hh := Nat.cast_le (α := ℝ) |>.mpr hsize
  push_cast at hh
  linarith

end PairV
