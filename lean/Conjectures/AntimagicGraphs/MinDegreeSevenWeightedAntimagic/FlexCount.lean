import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.FlexSide
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.CutTerminal

namespace WAM.CutWitness.Reserved
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

lemma degree_split (C : CutWitness G) (v : V) :
    G.degree v ≤ (univ.filter (fun x : C.X => G.Adj x v)).card +
      (univ.filter (fun y : C.Y => G.Adj y v)).card := by
  let A := (univ.filter (fun x : C.X => G.Adj x v)).map (Function.Embedding.subtype _)
  let B := (univ.filter (fun y : C.Y => G.Adj y v)).map (Function.Embedding.subtype _)
  have hsub : G.neighborFinset v ⊆ A ∪ B := by
    intro u hu
    have hadj := ((G.mem_neighborFinset _ _).mp hu).symm
    have he : u ∈ C.X ∪ C.Y := C.cover.symm ▸ mem_univ _
    apply mem_union.mpr
    rcases mem_union.mp he with hx | hy
    · exact .inl (mem_map.mpr ⟨⟨u, hx⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩)
    · exact .inr (mem_map.mpr ⟨⟨u, hy⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩)
  rw [← G.card_neighborFinset_eq_degree]
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  unfold A B
  rw [card_map, card_map]

def innerX (C : CutWitness G) (x : C.X) :=
  univ.filter (fun z : C.X => G.Adj z x)
def innerY (C : CutWitness G) (y : C.Y) :=
  univ.filter (fun z : C.Y => G.Adj z y)

lemma split_x (C : CutWitness G) (x : C.X) :
    G.degree (x : V) ≤ (innerX C x).card + C.dx x := by
  have h : univ.filter (fun y : C.Y => G.Adj y x) =
      univ.filter (fun y : C.Y => G.Adj x y) := by
    ext y
    simp only [mem_filter, G.adj_comm (y : V) x]
  have h' := degree_split C x
  rw [h] at h'
  exact h'

lemma split_y (C : CutWitness G) (y : C.Y) :
    G.degree (y : V) ≤ C.dy y + (innerY C y).card := degree_split C y

lemma row_leave (hd : ∀ x : V, 7 ≤ G.degree x) (x : C.X) :
    4 ≤ (innerX C x).card + (C.rem R.f R.a R.b x).card + C.dj R.a R.b x := by
  have h₁ := R.dx_rem x
  have h₂ := C.dx_le_degree x
  have h₃ := split_x C x
  have h₄ := R.tbound x
  have h₅ := hd x
  omega

lemma iso_bounds (hp0 : p = none) (x : C.X) (hj : C.dj R.a R.b x = 0)
    (hu : ∀ y : C.Y, R.Residual x y → C.dy y ≤ 5) :
    C.dx x ≤ 3 ∧ C.dt R.f x ≤ 2 := by
  have hr := R.iso hp0 x hj
  have he : (C.rem R.f R.a R.b x).filter (fun y => C.dy y ≤ 5) =
      C.rem R.f R.a R.b x := filter_true_of_mem (fun y hy => hu y ((R.rem_iff _ _).mp hy))
  rw [he] at hr
  have h1 := R.dx_rem x
  have h2 := R.tbound x
  omega

lemma iso_terminal (hp0 : p = none) (x : C.X) (hj : C.dj R.a R.b x = 0)
    (hu : ∀ y : C.Y, R.Residual x y → ∀ z : C.X, R.Residual z y → z = x) :
    C.dt R.f x ≤ 2 := by
  refine (R.iso_bounds hp0 x hj ?_).2
  intro y hxy
  have hs : R.remCol y ⊆ {x} := by
    intro z hz
    exact mem_singleton.mpr (hu y hxy z ((R.remCol_iff _ _).mp hz))
  have hc := card_le_card hs
  rw [card_singleton] at hc
  have hdy := R.dy_rem y
  omega

lemma same_four {x z : C.X} {u v w : V}
    (h1 : R.Residual x u) (h2 : R.Residual u v)
    (h3 : R.Residual w v) (h4 : R.Residual z w) : R.Same x z := by
  intro h c hr
  have he : h u = h w :=
    (eq_sub_of_add_eq (hr _ _ h2)).trans (eq_sub_of_add_eq (hr _ _ h3)).symm
  have hu := hr _ _ h1
  rw [he] at hu
  exact (eq_sub_of_add_eq hu).trans (eq_sub_of_add_eq (hr _ _ h4)).symm

end WAM.CutWitness.Reserved
