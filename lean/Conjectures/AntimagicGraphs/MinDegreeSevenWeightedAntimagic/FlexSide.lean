import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Side

namespace WAM.CutWitness.Reserved
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

lemma xy_ne (C : CutWitness G) (x : C.X) (y : C.Y) : (x : V) ≠ (y : V) :=
  fun he => disjoint_left.mp C.disjoint x.property (he.symm ▸ y.property)

lemma edge_xy_eq (C : CutWitness G) (x z : C.X) (y w : C.Y) :
    s((x : V), (y : V)) = s((z : V), (w : V)) ↔ x = z ∧ y = w := by
  rw [Sym2.eq_iff]
  simp [xy_ne C x w]

lemma in_xy (C : CutWitness G) (g : C.Y → C.X) (x : C.X) (y : C.Y) :
    s((x : V), (y : V)) ∈ (univ.image fun z : C.Y => s((g z : V), (z : V))) ↔
      g y = x := by
  simp only [mem_image, mem_univ, true_and, edge_xy_eq C]
  simp

lemma residual_symm {u v : V} (h : R.Residual u v) : R.Residual v u := by
  unfold Residual
  rw [Sym2.eq_swap]
  exact h

lemma residual_xy (x : C.X) (y : C.Y) :
    R.Residual x y ↔ G.Adj x y ∧ R.f y ≠ x ∧ R.a y ≠ x ∧ R.b y ≠ x := by
  simp only [Residual, H, mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    taken, mem_union, in_xy C, not_or, and_assoc]

lemma residual_xx (x z : C.X) : R.Residual x z ↔ G.Adj x z := by
  have ho (g : C.Y → C.X) :
      s((x : V), (z : V)) ∉ (univ.image fun y : C.Y => s((g y : V), (y : V))) := by
    intro h
    obtain ⟨y, -, he⟩ := mem_image.mp h
    rcases Sym2.eq_iff.mp he.symm with ⟨-, hz⟩ | ⟨hx, -⟩
    · exact xy_ne C z y hz
    · exact xy_ne C x y hx
  simp only [Residual, H, mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    taken, mem_union, ho, not_false_eq_true, or_self, and_true]

lemma residual_yy (y w : C.Y) : R.Residual y w ↔ G.Adj y w := by
  have ho (g : C.Y → C.X) :
      s((y : V), (w : V)) ∉ (univ.image fun z : C.Y => s((g z : V), (z : V))) := by
    intro h
    obtain ⟨z, -, he⟩ := mem_image.mp h
    rcases Sym2.eq_iff.mp he with ⟨hy, -⟩ | ⟨hw, -⟩
    · exact xy_ne C (g z) y hy
    · exact xy_ne C (g z) w hw
  simp only [Residual, H, mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    taken, mem_union, ho, not_false_eq_true, or_self, and_true]

lemma same_common {x z : C.X} {v : V} (hx : R.Residual x v) (hz : R.Residual z v) :
    R.Same x z := by
  intro h c hr
  exact (eq_sub_of_add_eq (hr _ _ hx)).trans (eq_sub_of_add_eq (hr _ _ hz)).symm

def remCol (y : C.Y) := univ.filter (fun x : C.X => y ∈ C.rem R.f R.a R.b x)

lemma rem_iff (x : C.X) (y : C.Y) :
    y ∈ C.rem R.f R.a R.b x ↔ R.Residual x y := by
  rw [R.residual_xy]
  simp only [rem, mem_filter, mem_univ, true_and]

lemma remCol_iff (x : C.X) (y : C.Y) :
    x ∈ R.remCol y ↔ R.Residual x y := by
  simp only [remCol, mem_filter, mem_univ, true_and, R.rem_iff]

lemma dy_rem (y : C.Y) : C.dy y ≤ (R.remCol y).card + 3 := by
  let U : Finset C.X := {R.f y, R.a y, R.b y}
  have hsub : univ.filter (fun x : C.X => G.Adj x y) ⊆ R.remCol y ∪ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact mem_union.mpr (Or.inr h)
    · simp only [U, mem_insert, mem_singleton, not_or] at h
      exact mem_union.mpr (.inl ((R.remCol_iff _ _).mpr ((R.residual_xy _ _).mpr
        ⟨(mem_filter.mp hx).2, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩)))
  have hu : U.card = 3 := by
    simp [U, (R.af y).symm, (R.bf y).symm, R.ab y]
  unfold dy
  apply (card_le_card hsub).trans
  exact (card_union_le _ _).trans (by rw [hu])

lemma rem_exists (y : C.Y) : ∃ x : C.X, R.Residual x y := by
  have hd := R.dy_rem y
  have h4 : 4 ≤ C.dy y := C.four y
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (R.remCol y).card by omega)
  exact ⟨x, (R.remCol_iff _ _).mp hx⟩

lemma dx_rem (x : C.X) :
    C.dx x ≤ C.dt R.f x + C.dj R.a R.b x + (C.rem R.f R.a R.b x).card := by
  let A := univ.filter (fun y => R.f y = x)
  let B := univ.filter (fun y => R.a y = x ∨ R.b y = x)
  have hs : univ.filter (fun y : C.Y => G.Adj x y) ⊆ (A ∪ B) ∪ C.rem R.f R.a R.b x := by
    intro y hy
    by_cases h : y ∈ A ∪ B
    · exact mem_union.mpr (.inl h)
    · simp only [mem_union, A, B, mem_filter, mem_univ, true_and, not_or] at h
      exact mem_union.mpr (.inr (mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp hy).2, h.1, h.2.1, h.2.2⟩))
  apply (card_le_card hs).trans
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

end WAM.CutWitness.Reserved
