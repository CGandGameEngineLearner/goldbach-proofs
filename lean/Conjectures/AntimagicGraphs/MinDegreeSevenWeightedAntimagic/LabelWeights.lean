import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.LabelOffset

/-! Exact equality of the sums for the prescribed weights with the
offset-plus-ranks expressions for the possibly corrected weights. -/
namespace WAM.CutWitness.Reserved

open Finset Label

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

lemma corr_x (x : C.X) :
    R.corr x = ((R.ctrl.hit x).card : ℤ) -
      2 * ((univ.filter fun y : C.Y => R.f y = x).card : ℤ) := by
  unfold corr
  rw [dite_eq_left x.property]
  rfl

lemma corr_y (y : C.Y) : R.corr y = 0 := by
  have hh : (y : V) ∉ C.X := fun hy => Finset.disjoint_left.mp C.disjoint hy y.property
  simp [corr, hh]

variable {adj : Bool} {l : R.H → ℕ} {s : C.Y → ZMod 3} {i j k : C.Y → ℕ}
    {F : Sym2 V → ℕ}

lemma final_x (w : V → ℤ) (hi : Index i) (hj : Index j) (hk : Index k)
    (hf : ∀ u, F (R.edgeOf u) = R.slot adj l s i j k u) (x : C.X) :
    w x + (∑ e ∈ G.incidenceFinset x, (F e : ℤ)) =
      center R.ctrl (fun x => R.partialWeight w adj l x) s i j x +
        3 * (∑ y with R.f y = x, (k y : ℤ)) := by
  rw [R.incidence_parts hf, armSum_x, armSum_x, armSum_x, anchor_sum adj hk]
  have hctrl := control_sum R.ctrl adj s hi hj x
  change (∑ y with R.a y = x, (atA adj s i j y : ℤ)) +
      (∑ y with R.b y = x, (atB adj s i j y : ℤ)) =
    (∑ y ∈ R.ctrl.hit x, if R.ctrl.a y = x then offA s i j y else offB s i j y) +
      ((R.ctrl.hit x).card : ℤ) * (adj.toNat : ℤ) at hctrl
  rw [hctrl]
  unfold center partialWeight
  simp only [R.corr_x]
  cases adj <;> simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero,
    Bool.false_eq_true, ite_false, ite_true] <;> ring

lemma final_y (w : V → ℤ) (hi : Index i) (hj : Index j) (hk : Index k)
    (hf : ∀ u, F (R.edgeOf u) = R.slot adj l s i j k u) (y : C.Y) :
    w y + (∑ e ∈ G.incidenceFinset y, (F e : ℤ)) =
      leaf (fun z : C.Y => R.partialWeight w adj l z) i j y + 3 * (k y : ℤ) := by
  rw [R.incidence_parts hf, armSum_y, armSum_y, armSum_y, off_total adj s hi hj hk]
  unfold leaf partialWeight
  simp only [R.corr_y, ite_self]
  ring

lemma join_injective (C : CutWitness G) (S : V → ℤ) (a : C.X → ℤ) (b : C.Y → ℤ)
    (ha : Function.Injective a) (hb : Function.Injective b) (hne : ∀ x y, a x ≠ b y)
    (hx : ∀ x : C.X, S x = a x) (hy : ∀ y : C.Y, S y = b y) : Function.Injective S := by
  have hp (v : V) : (∃ x : C.X, (x : V) = v) ∨ ∃ y : C.Y, (y : V) = v := by
    have hh : v ∈ C.X ∪ C.Y := by rw [C.cover]; exact mem_univ v
    rcases mem_union.mp hh with hh | hh
    · exact .inl ⟨⟨v, hh⟩, rfl⟩
    · exact .inr ⟨⟨v, hh⟩, rfl⟩
  intro u v h
  rcases hp u with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases hp v with ⟨z, rfl⟩ | ⟨t, rfl⟩
  · exact congrArg Subtype.val (ha ((hx x).symm.trans (h.trans (hx z))))
  · exact (hne x t ((hx x).symm.trans (h.trans (hy t)))).elim
  · exact (hne z y ((hx z).symm.trans (h.symm.trans (hy y)))).elim
  · exact congrArg Subtype.val (hb ((hy y).symm.trans (h.trans (hy t))))

end WAM.CutWitness.Reserved
