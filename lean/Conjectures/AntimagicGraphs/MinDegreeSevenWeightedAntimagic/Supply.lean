import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Balance
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Designated

namespace WAM.CutWitness.Reserved
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

theorem supply [Nonempty C.X] (hd : ∀ v, 7 ≤ G.degree v) (hp : C.designateOk p)
    (hn : p = none → ¬ (C.allCross ∧ Function.Surjective C.m))
    (w : V → ℤ) : ∃ (W : Finset C.X) (P : R.ctrl.Roots W), R.Demands w P.A P.B := by
  classical
  obtain ⟨r,hr⟩ := R.exists_focus hd hp
  obtain ⟨W,hk,hw⟩ := R.choose_white r
  obtain ⟨P⟩ := R.ctrl.choose_roots W hk
  have hred : ∀ h c, R.Relates h c → (∀ v, R.Slack P.A P.B v → h v = 0) →
      R.Reduced h := fun _ _ hf h0 => (R.reduced_of_slack hw P hf h0).1
  refine ⟨W,P,?_⟩
  by_cases hs : p = none
  case neg => exact R.designated hd hp hs w P hred
  let E := fun h : V → ZMod 3 => R.Relates h 1 ∧ (∀ v, R.Slack P.A P.B v → h v = 0)
  have rel {h : V → ZMod 3} (he : E h) : R.IdSide h :=
    ⟨he.1,hred _ _ he.1 he.2⟩
  have one : ∃ adj z, R.Loose P z ∧
      ∀ h, E h → mass h z (R.weight w adj) = R.total := by
    by_cases he : ∃ h, E h
    · obtain ⟨h,he⟩ := he
      have hi := rel he
      have hdeg : ∀ x : C.X, h x ≠ 0 → R.ctrl.deg x = 0 := by
        intro x hx
        by_contra hn
        obtain ⟨hd,hnz⟩ := hr h hi ⟨x,Nat.pos_of_ne_zero hn,hx⟩
        exact hnz ((R.reduced_of_slack hw P he.1 he.2).2 hd)
      obtain ⟨x,hx⟩ := R.side_hits h hi (hn hs)
      have hx1 := (R.side_binary hd hp hi x).resolve_left hx
      suffices H : ∃ adj z, R.Loose P z ∧ mass h z (R.weight w adj) = R.total by
        obtain ⟨a,z,hz,hm⟩ := H
        exact ⟨a,z,hz,fun g hg => by rw [R.side_unique hd hp (rel hg) hi];exact hm⟩
      by_cases hu : ∀ y : C.X, h y ≠ 0 → y = x
      · exact R.balance_one P hs h w he.1 x (hdeg x hx) hx1 hu
      push Not at hu
      obtain ⟨y,hy,hneq⟩ := hu
      exact ⟨false,R.balance_two P h w x y (hdeg x hx) (hdeg y hy)
        hneq hx1 ((R.side_binary hd hp hi y).resolve_left hy)⟩
    · obtain ⟨z,hz⟩ := R.loose_start P
      exact ⟨false,z,hz,fun h hh => (he ⟨h,hh⟩).elim⟩
  obtain ⟨adj,z,hz,hm⟩ := one
  refine ⟨adj,0,z,hz.1,hz.2.1,fun x => .inl (hz.2.2 _),fun x hx => by simp [hs] at hx,?_⟩
  intro h c hrel hfree
  by_cases hc : c = 0
  · subst c
    have he := R.rel_zero hd hp hrel (hred _ _ hrel hfree)
    simp [he]
  let g := fun v => c⁻¹ * h v
  have hg : E g := by
    refine ⟨?_,fun v hv => by simp [g,hfree v hv]⟩
    intro u v huv
    dsimp [g]
    rw [← mul_add,hrel _ _ huv,inv_mul_cancel₀ hc]
  rw [← hm g hg]
  unfold mass
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  dsimp [g]
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hc,one_mul]

end WAM.CutWitness.Reserved
