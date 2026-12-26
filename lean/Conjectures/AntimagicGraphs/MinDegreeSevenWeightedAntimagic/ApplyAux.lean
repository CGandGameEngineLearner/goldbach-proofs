import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Targets
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Budget

/-! The exceptional edge, when present, lies in a perfect matching
in a bipartite graph. The residue of its leaf is fixed by the sum over Y. -/

namespace WAM.CutWitness.Reserved

open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

lemma apply_not_X (C : CutWitness G) (y : C.Y) : (y : V) ∉ C.X :=
  fun h => Finset.disjoint_left.mp C.disjoint h y.property

lemma apply_hit {x : C.X} (hx : p = some x) : R.ctrl.hit x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  rcases R.ctrl.mem_hit.mp hy with h|h
  · exact R.ap y (hx.trans (congrArg some h.symm))
  · exact R.bp y (hx.trans (congrArg some h.symm))

lemma apply_iso {x : C.X} (hx : p = some x) : R.ctrl.deg x = 0 :=
  card_eq_zero.mpr (R.apply_hit hx)

lemma apply_cross_edge (C : CutWitness G) (hc : C.allCross) (e : Sym2 V)
    (he : e ∈ G.edgeFinset) :
    ∃ (x : C.X) (y : C.Y), e = s((x : V), (y : V)) := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have ha : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hu : u ∈ C.X ∪ C.Y := C.cover.symm ▸ mem_univ _
    rcases mem_union.mp hu with h|h
    · exact ⟨⟨u, h⟩, ⟨v, (hc u v ha).mp h⟩, rfl⟩
    · exact ⟨⟨v, (hc v u ha.symm).mpr h⟩, ⟨u, h⟩, Sym2.eq_swap⟩

lemma apply_cross_coeff (hc : C.allCross) (i : R.H) :
    (∑ y : C.Y, R.coeff y i) = 1 := by
  obtain ⟨x, z, he⟩ := apply_cross_edge C hc i (mem_sdiff.mp i.property).1
  have h (y : C.Y) : (y : V) ∈ (i : Sym2 V) ↔ y = z := by
    rw [he, Sym2.mem_iff, or_iff_right (arm_ne_xy C x y).symm]
    exact Subtype.val_inj
  simp [coeff, h]

lemma apply_sum_y (hc : C.allCross) (w : V → ℤ) (adj : Bool) (ξ : R.H → ZMod 3) :
    (∑ y : C.Y, R.initial w adj ξ y) = (∑ i, ξ i) + ∑ y : C.Y, (w y : ZMod 3) := by
  have hw (y : C.Y) : R.weight w adj y = (w y : ZMod 3) := by
    simp [weight, corr, apply_not_X]
  unfold initial
  rw [sum_add_distrib, add_comm]
  simp only [hw, add_left_inj]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, R.apply_cross_coeff hc, one_mul]

lemma apply_total (l : R.H → ℕ)
    (hl : Set.BijOn l Set.univ (Set.Icc (3*C.Y.card+1) (3*C.Y.card+Fintype.card R.H))) :
    (∑ i, (l i : ZMod 3)) = R.total := by
  unfold total
  apply sum_bij (fun i _ => l i)
  · exact fun i _ => mem_Icc.mpr (hl.mapsTo (Set.mem_univ i))
  · exact fun _ _ _ _ h => (Set.injOn_univ.mp hl.injOn) h
  · intro n hn
    obtain ⟨i, _, rfl⟩ := hl.surjOn (mem_Icc.mp hn)
    exact ⟨i, mem_univ _, rfl⟩
  · exact fun _ _ => rfl

lemma apply_exception (hp : C.designateOk p) (w : V → ℤ) (adj : Bool) (l : R.H → ℕ)
    (hl : Set.BijOn l Set.univ (Set.Icc (3*C.Y.card+1) (3*C.Y.card+Fintype.card R.H)))
    (hz : ∀ x, p ≠ some x → R.initial w adj (fun i => l i) (C.m x) = 0)
    (x : C.X) (hx : p = some x) :
    R.initial w adj (fun i => l i) (C.m x) = R.total + ∑ y : C.Y, (w y : ZMod 3) := by
  obtain ⟨hc, hm⟩ := hp (by simp [hx])
  have he := R.apply_sum_y hc w adj (fun i => l i)
  rw [R.apply_total l hl, sum_eq_single_of_mem (C.m x) (mem_univ _)] at he
  · exact he
  · intro y _ hy
    obtain ⟨z, rfl⟩ := hm y
    exact hz z fun hz' => hy (congrArg C.m (Option.some.inj (hz'.symm.trans hx)))

lemma apply_partial_cast (w : V → ℤ) (adj : Bool) (l : R.H → ℕ) (v : V) :
    (R.partialWeight w adj l v : ZMod 3) = R.initial w adj (fun i => l i) v := by
  simp [partialWeight, initial, weight, coeff, ite_mul]

end WAM.CutWitness.Reserved
