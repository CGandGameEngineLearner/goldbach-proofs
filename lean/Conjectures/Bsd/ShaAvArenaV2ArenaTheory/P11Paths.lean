import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P10Tests
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ArenaTransport.Session
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas Jets
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
variable {I : Type} {u : ParamV} {M : Type} {s : ℝ} {sp : Spectator}
variable {D : RFS.ActDataV u} {l : RFS.LayoutV u M}
variable {c : Frame (scripts sp D l) I} {V : WorkshopV (issued sp D) s}
variable {W : RFS.Jets.WorkshopV D s} (h : Session c V W)
variable {X Y : (scripts sp D l).Lo} (p : Picture c X) (q : Picture c Y)
variable (J : RFS.Jets.ArchKitV D.arena) (S : SwitchV D.arena M)

local instance idxSteps (a : Spectator) : Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx a.S := a.idx
include h

theorem stepLow (i : Fin u.cap) (e : Fin u.dim) (P Q : (scripts sp D l).Lo)
    (a : SideV V P) (b : SideV V Q)
    (g : Low sp.n (tinyV u) (Y - (P * V.testO J (layout l) i (S.β (some i)) e * Q) * X)) :
    p.SendsPair q (RFS.Jets.StepV W J l S) := by
  obtain ⟨z,f,w⟩ := Picture.family c (![P,Q] : Fin 2 → (scripts sp D l).Lo)
  obtain ⟨r⟩ : Nonempty (Picture (c.pull f) P) := w 0
  obtain ⟨t⟩ : Nonempty (Picture (c.pull f) Q) := w 1
  let T := (h.pull f).testO J i (S.β (some i)) e
  let v := (q.pull f).sub (((r.mul T.picture).mul t).mul (p.pull f))
  apply Frame.Sends.pullback f
  apply Frame.Sends.mono (Frame.Sends.both ((h.pull f).side r a)
    (Frame.Sends.both ((h.pull f).side t b) (v.lowV g)))
  intro y hy k A B ha hb
  obtain ⟨P',hp⟩ := r.realize hy
  obtain ⟨Q',hq⟩ := t.realize hy
  exact Or.inl ⟨i,e,P',Q',k.1 _ hp,k.2.1 _ hq,k.2.2 _
    ((hb.pull f rfl).sub (((hp.mul (T.shows hy) hy).mul hq hy).mul (ha.pull f rfl) hy) hy)⟩

theorem stepHigh (Q : (scripts sp D l).Lo) (a : OnPort V.port Q)
    (b : Op.Pure Q) (d : Op.Rat sp.n Q) (e : TriV V Q) (t : TotalV V Q)
    (g : OverflowV V (Y - Q * X)) : p.SendsPair q (RFS.Jets.StepV W J l S) := by
  obtain ⟨z,f,⟨r⟩⟩ := Picture.collect c Q
  let v := (q.pull f).sub (r.mul (p.pull f))
  let T := h.pull f
  have first := (r.onPortV T.port a).both ((r.pure b).both (r.rat d))
  have last := (T.tri r e).both (T.total r t)
  apply Frame.Sends.pullback f
  apply Frame.Sends.mono (Frame.Sends.both (first.both last) (T.overflow v g))
  intro y hy k A B ha hb
  obtain ⟨Q',hq⟩ := r.realize hy
  obtain ⟨⟨a',b',d'⟩,e',t'⟩ := k.1 _ hq
  exact Or.inr ⟨Q',a',b',d',e',t',k.2 _ ((hb.pull f rfl).sub (hq.mul (ha.pull f rfl) hy) hy)⟩

theorem step (g : StepV V J (layout l) S X Y) :
    p.SendsPair q (RFS.Jets.StepV W J l S) := by
  rcases g with ⟨i,e,P,Q,a,b,k⟩ | ⟨Q,a,b,d,e,t,k⟩
  · exact h.stepLow p q J S i e P Q a b k
  · exact h.stepHigh p q J S Q a b d e t k

end ArenaTransport.Session

end

noncomputable section
namespace ArenaTransport.Session
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas Jets
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
variable {I : Type} {u : ParamV} {M : Type} {s : ℝ} {sp : Spectator}
variable {D : RFS.ActDataV u} {l : RFS.LayoutV u M}
variable {c : Frame (scripts sp D l) I} {V : WorkshopV (issued sp D) s}
variable {W : RFS.Jets.WorkshopV D s} (h : Session c V W)
variable {X Y : (scripts sp D l).Lo} (p : Picture c X) (q : Picture c Y)
variable (J : RFS.Jets.ArchKitV D.arena) (S : SwitchV D.arena M)

local instance idxClosing (a : Spectator) : Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx a.S := a.idx
include h

theorem close (g : CloseV V J (layout l) S X Y) :
    p.SendsPair q (RFS.Jets.CloseV W J l S) := by
  obtain ⟨fin,T,a,b,points,steps⟩ := g
  have path := p.path q T (2 * u.dim * (u.cap+1)) a b
    (P := fun A => RFS.Jets.Eligible D.n l.safe A ∧ RFS.Jets.TriV W A)
    (F := RFS.Jets.StepV W J l S)
    (fun f i r => (r.eligibleV (points i).1 (wire_safe l)).both
      ((h.pull f).tri r (points i).2))
    (by
      intro T' z f eq i hi A B ha hb r t
      subst A B
      exact (h.pull eq).step r t J S (steps i hi))
  apply Frame.Sends.mono (Frame.Sends.both (q.eligibleV fin (wire_safe l)) path)
  exact fun _ _ k A B ha hb => ⟨k.1 _ hb,k.2 A B ha hb⟩

end ArenaTransport.Session

end

noncomputable section
namespace ArenaTransport
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas Jets
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
variable {I : Type} {u : ParamV} {M : Type} {sp : Spectator}
variable {D : RFS.ActDataV u} {l : RFS.LayoutV u M}
variable (c : Frame (scripts sp D l) I)

local instance idxBranches (a : Spectator) : Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx a.S := a.idx

def permPair (σ : D.script.Br) :
    Operators c.space (Op.gate (permV (issued sp D) (layout l) σ))
      (RFS.Op.gate (RFS.Jets.permV D l σ)) := by
  rw [← wire_permV sp D l σ]
  exact Operators.gate c _

def shiftPair (f : M → pΓ u) :
    Operators c.space (Op.gate ((layout l).shift f)) (RFS.Op.gate (l.shift f)) := by
  rw [← wire_shift l f]
  exact Operators.gate c _

theorem inversePair {c : Frame (scripts sp D l) I} {X : (scripts sp D l).Lo}
    (p : Picture c X) (σ : D.script.Br) (e : X = Op.gate ((permV (issued sp D) (layout l) σ)⁻¹)) :
    p.Sends (fun B => B = RFS.Op.gate ((RFS.Jets.permV D l σ)⁻¹)) := by
  let a := Operators.gate c ((permV (issued sp D) (layout l) σ)⁻¹)
  apply Frame.Sends.mono (p.eq a.picture e)
  intro y hy k B hb
  rw [k _ _ hb (a.shows hy)]
  exact congrArg (fun g => RFS.Op.gate g)
    ((map_inv (wire l) _).trans (congrArg Inv.inv (wire_permV sp D l σ)))

end ArenaTransport

end

noncomputable section
namespace ArenaTransport.Session
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas Jets
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
variable {I : Type} {u : ParamV} {M : Type} {s : ℝ} {sp : Spectator}
variable {D : RFS.ActDataV u} {l : RFS.LayoutV u M}
variable {c : Frame (scripts sp D l) I} {V : WorkshopV (issued sp D) s}
variable {W : RFS.Jets.WorkshopV D s} (h : Session c V W)
variable {X Y : (scripts sp D l).Lo} (p : Picture c X) (q : Picture c Y)
variable (J : RFS.Jets.ArchKitV D.arena) (S : SwitchV D.arena M)

local instance idxEndpoints (a : Spectator) : Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx a.S := a.idx
include h

theorem endpoint (σ : D.script.Br) (t : u.Index → u.Γ)
    (g : EndpointV V J (layout l) S σ t X) :
    p.Sends (RFS.Jets.EndpointV W J l S σ t) := by
  obtain ⟨a,b,P,Q,hp,hq,e⟩ := g
  obtain ⟨z,f,w⟩ := Picture.family c (![P,Q] : Fin 2 → (scripts sp D l).Lo)
  obtain ⟨r⟩ : Nonempty (Picture (c.pull f) P) := w 0
  obtain ⟨v⟩ : Nonempty (Picture (c.pull f) Q) := w 1
  let T := h.pull f
  let α := permPair (c.pull f) σ
  let β := shiftPair (c.pull f) (fun m => -(∑ i, S.β i m • t i))
  let γ := shiftPair (c.pull f) (fun m => -(S.β none m • t none))
  let δ := T.testF J (S.β none) (t none)
  let A := ((p.pull f).mul α.picture).mul β.picture
  let B := (r.mul (γ.picture.mul δ.picture)).mul v
  have el := ((p.pull f).eligibleV a (wire_safe l)).both ((p.pull f).onPortV T.pool b)
  have low := (A.sub B).lowV e
  have rest := Frame.Sends.both (r.plainV T.pool hp) (v.plainV T.pool hq)
  apply Frame.Sends.pullback f
  apply Frame.Sends.mono (Frame.Sends.both el (rest.both low))
  intro y hy k H hH
  obtain ⟨P',hP⟩ := r.realize hy
  obtain ⟨Q',hQ⟩ := v.realize hy
  have hX := hH.pull f (t := y) rfl
  have lA := (hX.mul (α.shows hy) hy).mul (β.shows hy) hy
  have lB := (hP.mul ((γ.shows hy).mul (δ.shows hy) hy) hy).mul hQ hy
  exact ⟨(k.1 _ hX).1,(k.1 _ hX).2,P',Q',k.2.1.1 _ hP,k.2.1.2 _ hQ,k.2.2 _ (lA.sub lB hy)⟩

end ArenaTransport.Session

end

noncomputable section
namespace ArenaTransport.Session
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas Jets
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
variable {I : Type} {u : ParamV} {M : Type} {s : ℝ} {sp : Spectator}
variable {D : RFS.ActDataV u} {l : RFS.LayoutV u M}
variable {c : Frame (scripts sp D l) I} {V : WorkshopV (issued sp D) s}
variable {W : RFS.Jets.WorkshopV D s} (h : Session c V W)
variable {X Y : (scripts sp D l).Lo} (p : Picture c X) (q : Picture c Y)
variable (J : RFS.Jets.ArchKitV D.arena) (S : SwitchV D.arena M)

local instance idxGaugeLaw (a : Spectator) : Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx a.S := a.idx
include h
open Conjectures.Bsd.ShaAvCoarseV1 (FinEmb)
variable {B : (issued sp D).script.Bop} (G : Pictures c B)

theorem gauged {a : Nat.Primes} (w : FinEmb D.K a)
    (C : ℕ → (issued sp D).script.Bop)
    (ok : ∀ r, Script.Bop.Local (C r) w ∧ Script.Bop.BlockConst (C r) w)
    (eq : (∑ r ∈ Finset.range (Module.finrank ℚ D.K + 1), C r * V.gauge.G r) * B = V.gauge.G 0) :
    G.Sends fun T => ∃ A : ℕ → D.script.Bop, (∀ r, (A r).Local w ∧ (A r).BlockConst w) ∧
      (∑ r ∈ Finset.range (Module.finrank ℚ D.K + 1), A r * W.gauge.G r) * T = W.gauge.G 0 :=
  Pictures.convolution (D.script.emb w) (D.script.Block w) G (Module.finrank ℚ D.K + 1) C
    (G := V.gauge.G) (H := W.gauge.G) h.gauge ok eq

omit h in
theorem involve (A : (issued sp D).script.Bop) (T : Pictures c A) {a : Nat.Primes}
    (w : FinEmb D.K a) (e : ¬ S.Involved w → A = B) :
    c.Sends fun y => ∀ U V', T.Shows y U → G.Shows y V' → ¬ S.Involved w → U = V' := by
  by_cases k : S.Involved w
  · exact Frame.Sends.pure fun _ _ _ _ _ _ g => (g k).elim
  · exact (T.eq G (e k)).mono fun _ _ u _ _ p r _ => u _ _ p r

end ArenaTransport.Session

end

noncomputable section
namespace ArenaTransport.Session
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas Jets
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
variable {I : Type} {u : ParamV} {M : Type} {s : ℝ} {sp : Spectator}
variable {D : RFS.ActDataV u} {l : RFS.LayoutV u M}
variable {c : Frame (scripts sp D l) I} {V : WorkshopV (issued sp D) s}
variable {W : RFS.Jets.WorkshopV D s} (h : Session c V W)
variable {X Y : (scripts sp D l).Lo} (p : Picture c X) (q : Picture c Y)
variable (J : RFS.Jets.ArchKitV D.arena) (S : SwitchV D.arena M)

local instance idxGauges (a : Spectator) : Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx a.S := a.idx
include h
open Conjectures.Bsd.ShaAvCoarseV1 (FinEmb)
variable {B : (issued sp D).script.Bop} (G : Pictures c B)

theorem ram {a : Nat.Primes} (w : FinEmb D.K a)
    (g : GaugeBridgeV V J (layout l) S B w) :
    G.Sends fun U => RFS.Jets.GaugeBridgeV W J l S U w := by
  obtain ⟨A,cls,atw,same,C,ok,eq⟩ := g
  obtain ⟨z,f,⟨r⟩⟩ := Pictures.collect c A
  let T := h.pull f
  let v := G.pull f
  have p1 := Frame.Sends.all (c := c.pull f) (A := D.script.Br)
    (F := fun i y => ∀ U Z, (v.atIndex i).Shows y U → (r.atIndex i).Shows y Z →
      RFS.Jets.CloseV W J l S U Z)
    (fun i => T.close (v.atIndex i) (r.atIndex i) J S (cls i))
  have p2 := r.each (F := fun i => RFS.Jets.At (D.script.emb w i))
    (fun i => (r.atIndex i).atV (atw i))
  have p3 := involve S v A r w same
  have p4 := T.gauged r w C ok eq
  apply Frame.Sends.pullback f
  apply Frame.Sends.mono ((p1.both p2).both (p3.both p4))
  intro y hy k U hu
  obtain ⟨Z,hz⟩ := r.realize hy
  have hB := hu.pull f (t := y) rfl
  exact ⟨Z,fun i => k.1.1 i _ _ (hB i) (hz i),k.1.2 _ hz,k.2.1 _ _ hz hB,k.2.2 _ hz⟩

end ArenaTransport.Session

end
