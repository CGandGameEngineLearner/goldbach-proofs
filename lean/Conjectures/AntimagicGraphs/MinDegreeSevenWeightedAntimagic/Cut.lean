import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.CutControl
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.CutMatch

namespace WAM.CutWitness
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : CutWitness G)

theorem reserve (h : ∀ x : V, 7 ≤ G.degree x) (p : Option C.X)
    (hp : C.designateOk p) : Nonempty (C.Reserved p) := by
  obtain ⟨f, hm, hf, ht⟩ := C.terminals
  choose u hu using C.control_col h p hp f hf
  obtain ⟨T, hT, hpos, hr⟩ := CutRound.roundTable (fun x y => u y x)
    (fun x y => (hu y).upper x |>.trans (by decide)) 2 (fun y => (hu y).total)
  choose a b hab hpair using fun y => card_eq_two.mp (hT y)
  have ha := fun y => (hu y).pos (a y) (hpos y _ (by simp [hpair]))
  have hb := fun y => (hu y).pos (b y) (hpos y _ (by simp [hpair]))
  have hr' : ∀ x,
      12 * C.dj a b x ≤ (∑ y, u y x) + 11 ∧
      (∑ y, u y x) ≤ 12 * C.dj a b x + 11 := by
    intro x
    have hcard : univ.filter (fun y => x ∈ T y) =
        univ.filter (fun y => a y = x ∨ b y = x) := by
      ext y; simp [hpair, eq_comm]
    have ht' := hr x
    dsimp only at ht'
    rw [hcard] at ht'
    exact ht'
  have hl := fun x => C.ctrl_lower f a b x (fun y => u y x)
    (fun y hax => hax ▸ (ha y).1) (fun y hbx => hbx ▸ (hb y).1)
  refine ⟨⟨f, a, b, hm, hf, fun y => (ha y).2.1, fun y => (hb y).2.1,
    fun y => (ha y).2.2.1, fun y => (hb y).2.2.1, hab,
    fun y => (ha y).2.2.2, fun y => (hb y).2.2.2, ht, ?_, ?_, ?_⟩⟩
  · intro x
    have h₁ := (hr' x).1
    have h₂ := C.ctrl_upper p f hm u hu x
    have h₃ := h x
    omega
  · intro h0 x hj
    have h₁ := (hr' x).2
    have h₂ := hl x (fun y => C.dy y ≤ 5) 6
      (fun y hxy hne hd => ((hu y).full x h0 hxy hne hd).1)
    omega
  · intro h0 x hj
    have h₁ := (hr' x).2
    have h₂ := hl x (fun y => C.dy y = 4) 8
      (fun y hxy hne hd => ((hu y).full x h0 hxy hne (by omega)).2 hd)
    omega

end WAM.CutWitness
