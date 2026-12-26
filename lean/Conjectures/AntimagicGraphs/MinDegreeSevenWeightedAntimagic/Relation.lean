import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.White
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Flex

/-!
A dual formulation of the simultaneous residue choices of Deng and Yu.
A relation has constant sum on each residual edge. Removing the freely
adjustable positions leaves at most one independent relation.
-/
namespace WAM.CutWitness.Reserved
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

def CanChange (x : C.X) : Prop :=
  3 ≤ R.ctrl.deg x ∨ R.Twin x ∨ (0 < R.ctrl.deg x ∧
    ∃ z : C.X, z ≠ x ∧ R.Same x z ∧ 0 < R.ctrl.deg z)

def Reduced (h : V → ZMod 3) : Prop :=
  (∀ x : C.X, R.CanChange x → h x = 0) ∧
  (∀ y : C.Y, y ∉ Set.range C.m → h y = 0)

def IdSide (h : V → ZMod 3) := R.Relates h 1 ∧ R.Reduced h

def Focus (r : C.X) : Prop :=
  ∀ h : V → ZMod 3, R.IdSide h → (∃ x : C.X, 0 < R.ctrl.deg x ∧ h x ≠ 0) →
      0 < R.ctrl.deg r ∧ h r ≠ 0

variable (hd : ∀ v, 7 ≤ G.degree v) (hp : C.designateOk p)
include hd hp

theorem adjustable (Q : V → Prop) (hq : ∃ v, Q v)
    (hcl : ∀ u v, Q u → R.Residual u v → Q v) :
    ∃ x : C.X, Q x ∧ R.CanChange x := by
  rcases R.flex hd hp Q hq hcl with ⟨x,hx,he⟩ | ⟨x,z,hx,_,hne,hs,hpx,hpz,h⟩
  · exact ⟨x,hx,.inl he⟩
  refine ⟨x,hx,.inr ?_⟩
  by_cases hz : C.dj R.a R.b x = 0
  · exact .inl ⟨hz,hpx,z,hne.symm,hs,h.mp hz,hpz⟩
  · exact .inr ⟨Nat.pos_of_ne_zero hz,z,hne.symm,hs,Nat.pos_of_ne_zero (mt h.mpr hz)⟩

theorem rel_zero {h : V → ZMod 3} (hr : R.Relates h 0) (he : R.Reduced h) :
    ∀ v, h v = 0 := by
  by_contra! hn
  have hc : ∀ u v, h u ≠ 0 → R.Residual u v → h v ≠ 0 := by
    intro u v hu hv heq
    have hs := hr u v hv
    apply hu
    simpa [heq] using hs
  obtain ⟨x,hx,ha⟩ := R.adjustable hd hp _ hn hc
  exact hx (he.1 x ha)

theorem side_unique {h g : V → ZMod 3} (hs : R.IdSide h) (ht : R.IdSide g) : h = g := by
  have he : R.Relates (fun v => h v - g v) 0 := by
    intro u v huv
    dsimp
    linear_combination hs.1 u v huv - ht.1 u v huv
  have ha : R.Reduced (fun v => h v - g v) := by
    exact ⟨fun x hx => sub_eq_zero.mpr ((hs.2.1 x hx).trans (ht.2.1 x hx).symm),
      fun y hy => sub_eq_zero.mpr ((hs.2.2 y hy).trans (ht.2.2 y hy).symm)⟩
  exact funext fun v => sub_eq_zero.mp (R.rel_zero hd hp he ha v)

theorem side_binary {h : V → ZMod 3} (hs : R.IdSide h) : ∀ v, h v = 0 ∨ h v = 1 := by
  intro u
  by_contra hu
  let Q := fun v => ¬ (h v = 0 ∨ h v = 1)
  have hc : ∀ v w, Q v → R.Residual v w → Q w := by
    intro v w hv hvw
    exact (by decide : ∀ a b : ZMod 3, ¬(a = 0 ∨ a = 1) → a+b=1 → ¬(b=0 ∨ b=1))
      _ _ hv (hs.1 _ _ hvw)
  obtain ⟨x,hx,ha⟩ := R.adjustable hd hp Q ⟨u,hu⟩ hc
  exact hx (.inl (hs.2.1 x ha))

theorem exists_focus [Nonempty C.X] : ∃ r, R.Focus r := by
  classical
  by_cases he : ∃ (h : V → ZMod 3) (x : C.X), R.IdSide h ∧ 0 < R.ctrl.deg x ∧ h x ≠ 0
  · obtain ⟨h,x,hs,hx⟩ := he
    exact ⟨x,fun g hg _ => (R.side_unique hd hp hs hg) ▸ hx⟩
  exact ⟨Classical.arbitrary _,fun h hs ⟨x,hx⟩ => (he ⟨h,x,hs,hx⟩).elim⟩

omit hd hp in
theorem degree_zero {x : C.X} (hx : p = some x) : R.ctrl.deg x = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hi' : R.a i = x ∨ R.b i = x := R.ctrl.mem_hit.mp hi
  rcases hi' with h|h
  · exact R.ap i (hx.trans (congrArg some h.symm))
  exact R.bp i (hx.trans (congrArg some h.symm))

omit hd hp in
theorem reduced_of_slack {W : Finset C.X} {r : C.X} (hw : R.Covers W r)
    (P : R.ctrl.Roots W) {h : V → ZMod 3} {c : ZMod 3}
    (hr : R.Relates h c) (h0 : ∀ v, R.Slack P.A P.B v → h v = 0) :
    R.Reduced h ∧ (0 < R.ctrl.deg r → h r = 0) := by
  have hpos (x : C.X) (hx : 0 < R.ctrl.deg x)
      (hh : x = r ∨ ∃ z : C.X, z ≠ x ∧ R.Same x z ∧ 0 < R.ctrl.deg z) : h x = 0 := by
    obtain ⟨y,hy,hdy,hs⟩ := hw x hx hh
    obtain ⟨ha,hb⟩ := P.free_white hy hdy
    exact (hs _ _ hr).trans (h0 y (.inl ⟨y,rfl,.inl ⟨ha,hb,fun e => hdy.ne' (R.degree_zero e)⟩⟩))
  refine ⟨⟨?_,fun y hy => h0 y (.inr ⟨y,rfl,hy⟩)⟩,fun h => hpos _ h (.inl rfl)⟩
  intro x hx
  rcases hx with hl|ht|⟨hp,he⟩
  · obtain ⟨ha,hb⟩ := P.free_large hl
    exact h0 x (.inl ⟨x,rfl,.inl ⟨ha,hb,fun e => by
      have := R.degree_zero e
      omega⟩⟩)
  · exact h0 x (.inl ⟨x,rfl,.inr ht⟩)
  exact hpos x hp (.inr he)

theorem eligible_side [Nonempty C.X] :
    ∃ (W : Finset C.X) (P : R.ctrl.Roots W), ∀ h : V → ZMod 3, R.Relates h 1 →
      (∀ v, R.Slack P.A P.B v → h v = 0) →
      R.IdSide h ∧ ∀ x : C.X, h x ≠ 0 → R.ctrl.deg x = 0 := by
  obtain ⟨r,hr⟩ := R.exists_focus hd hp
  obtain ⟨W,hw,hw'⟩ := R.choose_white r
  obtain ⟨P⟩ := R.ctrl.choose_roots W hw
  refine ⟨W,P,fun h hs he => ?_⟩
  obtain ⟨hrel,hr'⟩ := R.reduced_of_slack hw' P hs he
  refine ⟨⟨hs,hrel⟩,?_⟩
  intro x hx
  by_contra hn
  obtain ⟨hdeg,hh⟩ := hr h ⟨hs,hrel⟩ ⟨x,Nat.pos_of_ne_zero hn,hx⟩
  exact hh (hr' hdeg)
