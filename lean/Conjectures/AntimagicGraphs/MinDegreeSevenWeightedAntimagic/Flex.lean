import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.FlexCount

/-!
The adjustable vertices in a residual component of the cut. Equality of the
values of every shore relation suffices for being on a common shore.
-/
namespace WAM.CutWitness.Reserved
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

structure Obstruction (Q : V → Prop) : Prop where
  inhabited : ∃ v, Q v
  closed : ∀ u v, Q u → R.Residual u v → Q v
  small : ∀ x : C.X, Q x → C.dj R.a R.b x ≤ 2
  single : ∀ x z : C.X, Q x → Q z → R.Same x z →
    p ≠ some x → p ≠ some z →
    (C.dj R.a R.b x = 0 ↔ C.dj R.a R.b z = 0) → x = z

namespace Obstruction

variable {R} {Q : V → Prop} (O : R.Obstruction Q)

include O

lemma two {v : V} (hv : Q v) (A : Finset C.X)
    (ha : ∀ x ∈ A, R.Residual x v) (hp : ∀ x ∈ A, p ≠ some x) :
    A.card ≤ 2 := by
  let P := fun x => C.dj R.a R.b x = 0
  have hh : ∀ x ∈ A, ∀ z ∈ A, (P x ↔ P z) → x = z := by
    intro x hx z hz he
    exact O.single x z (O.closed _ _ hv (R.residual_symm (ha x hx)))
      (O.closed _ _ hv (R.residual_symm (ha z hz))) (R.same_common (ha x hx) (ha z hz))
      (hp x hx) (hp z hz) he
  have h1 : (A.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hz, hz'⟩ := mem_filter.mp hz
    exact hh x hx z hz (iff_of_true hx' hz')
  have h2 : (A.filter fun x => ¬ P x).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hz, hz'⟩ := mem_filter.mp hz
    exact hh x hx z hz (iff_of_false hx' hz')
  have h3 := card_filter_add_card_filter_not (s := A) P
  omega

lemma leaf_of_inner (hd : ∀ x : V, 7 ≤ G.degree x)
    (hx : ∀ x : C.X, Q x → (innerX C x).card ≤ 1) :
    ∃ y : C.Y, Q y := by
  obtain ⟨v, hv⟩ := O.inhabited
  have hun : v ∈ C.X ∪ C.Y := by rw [C.cover]; exact mem_univ _
  rcases mem_union.mp hun with hx' | hy'
  · let x : C.X := ⟨v, hx'⟩
    have h1 := R.row_leave hd x
    have h2 := hx x hv
    have h3 := O.small x hv
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (C.rem R.f R.a R.b x).card by omega)
    exact ⟨y, O.closed _ _ hv ((R.rem_iff _ _).mp hy)⟩
  · exact ⟨⟨v, hy'⟩, hv⟩

lemma undesignated (hd : ∀ x : V, 7 ≤ G.degree x) (hp : C.designateOk p) : p = none := by
  by_contra h
  have hc := (hp h).1
  obtain ⟨y, hy⟩ := O.leaf_of_inner hd (by
    intro x _
    have ht : innerX C x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have hxy := (hc z x (mem_filter.mp hz).2).mp z.property
      exact disjoint_left.mp C.disjoint x.property hxy
    rw [ht, card_empty]; decide)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h
  have h2 := O.two hy ((R.remCol y).erase v)
    (fun x hx => (R.remCol_iff _ _).mp (mem_erase.mp hx).2)
    (fun x hx => by simp [hv, Ne.symm (mem_erase.mp hx).1])
  have h3 := pred_card_le_card_erase (s := R.remCol y) (a := v)
  have hdy := R.dy_rem y
  rw [C.dy_degree_of_cross hc] at hdy
  have h7 := hd y
  omega

lemma no_isolate (hd : ∀ x : V, 7 ≤ G.degree x) (hp0 : p = none)
    (x : C.X) (hx : Q x) : C.dj R.a R.b x ≠ 0 := by
  intro he
  have hdx := (R.iso_bounds hp0 x he (by
    intro y hxy
    have h2 := O.two (O.closed _ _ hx hxy) (R.remCol y)
      (fun z hz => (R.remCol_iff _ _).mp hz) (fun _ _ => by simp [hp0])
    have hdy := R.dy_rem y
    omega)).1
  have h2 := O.two hx (innerX C x)
    (fun z hz => (R.residual_xx _ _).mpr (mem_filter.mp hz).2) (fun _ _ => by simp [hp0])
  have hd' := hd x
  have hsp := split_x C x
  omega

lemma unique_neighbor (hd : ∀ x : V, 7 ≤ G.degree x) (hp0 : p = none)
    {v : V} (hv : Q v) (A : Finset C.X)
    (ha : ∀ x ∈ A, R.Residual x v) : A.card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx z hz
  have hqx := O.closed _ _ hv (R.residual_symm (ha x hx))
  have hqz := O.closed _ _ hv (R.residual_symm (ha z hz))
  exact O.single x z hqx hqz (R.same_common (ha x hx) (ha z hz))
    (by simp [hp0]) (by simp [hp0])
    (iff_of_false (O.no_isolate hd hp0 x hqx) (O.no_isolate hd hp0 z hqz))

lemma leaf_four (hd : ∀ x : V, 7 ≤ G.degree x) (hp0 : p = none)
    (y : C.Y) (hy : Q y) : C.dy y = 4 := by
  have h1 := O.unique_neighbor hd hp0 hy (R.remCol y)
    (fun z hz => (R.remCol_iff _ _).mp hz)
  have hdy := R.dy_rem y
  have h4 : 4 ≤ C.dy y := C.four y
  omega

lemma impossible (hd : ∀ x : V, 7 ≤ G.degree x) (hp : C.designateOk p) : False := by
  have h0 := O.undesignated hd hp
  obtain ⟨y, hy⟩ := O.leaf_of_inner hd (fun x hx => O.unique_neighbor hd h0 hx
    (innerX C x) (fun z hz => (R.residual_xx _ _).mpr (mem_filter.mp hz).2))
  have hdy := O.leaf_four hd h0 y hy
  have hsp := split_y C y
  have h7 := hd y
  have hi : 3 ≤ (innerY C y).card := by omega
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (innerY C y).card by omega)
  obtain ⟨x, hx⟩ := R.rem_exists u
  have huy := (R.residual_yy _ _).mpr (mem_filter.mp hu).2
  have hqu := O.closed _ _ hy (R.residual_symm huy)
  have hqx := O.closed _ _ hqu (R.residual_symm hx)
  have hsub : innerY C y ⊆ (C.rem R.f R.a R.b x).filter (fun w => C.dy w = 4) := by
    intro w hw
    have hwy := (R.residual_yy _ _).mpr (mem_filter.mp hw).2
    have hqw := O.closed _ _ hy (R.residual_symm hwy)
    obtain ⟨z, hz⟩ := R.rem_exists w
    have hqz := O.closed _ _ hqw (R.residual_symm hz)
    have he := O.single x z hqx hqz (R.same_four hx huy hwy hz)
      (by simp [h0]) (by simp [h0])
      (iff_of_false (O.no_isolate hd h0 x hqx) (O.no_isolate hd h0 z hqz))
    subst z
    exact mem_filter.mpr ⟨(R.rem_iff _ _).mpr hz, O.leaf_four hd h0 w hqw⟩
  have hl := (card_le_card hsub).trans (R.low h0 x (O.small x hqx))
  omega

end Obstruction

theorem flex (hd : ∀ x : V, 7 ≤ G.degree x) (hp : C.designateOk p)
    (Q : V → Prop) (hq : ∃ v, Q v) (hclose : ∀ u v, Q u → R.Residual u v → Q v) :
    (∃ x : C.X, Q x ∧ 3 ≤ C.dj R.a R.b x) ∨
    (∃ x z : C.X, Q x ∧ Q z ∧ x ≠ z ∧ R.Same x z ∧ p ≠ some x ∧ p ≠ some z ∧
      (C.dj R.a R.b x = 0 ↔ C.dj R.a R.b z = 0)) := by
  by_contra h
  have ho : R.Obstruction Q := by
    refine ⟨hq, hclose, ?_, ?_⟩
    · intro x hx
      by_contra! h3
      exact h (.inl ⟨x, hx, h3⟩)
    · intro x z hx hz hs hpx hpz hj
      by_contra hne
      exact h (.inr ⟨x, z, hx, hz, hne, hs, hpx, hpz, hj⟩)
  exact ho.impossible hd hp

end WAM.CutWitness.Reserved
