import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P10Tests
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P08Families
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P11Paths
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P07Spectators
import Conjectures.Bsd.ShaFinitenessNumberField.Part012
-- SPDX-License-Identifier: Apache-2.0

/-! The transfer reserves one unit of precision. Adapted from
Conjectures.Bsd.ShaFinitenessNumberField.Part012. -/
-- MatrixKit
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.MatrixKit.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits NSA Pas EC
namespace Jets

variable {u : ParamV} {M : Type}
variable {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
variable (J : ArchKitV D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)

structure Translate9 (v : FinEmb D.K D.arena.p) (V : D.script.R) :
    Prop extends Plain D.n W.probe V where
  inv_pure : (Ring.inverse V).Pure
  here : At v V
  narrow : ∃ Q : D.script.R, Q.Local v ∧ Q.Pure ∧ (V - Q).DivAt D.n v (9*s*u.P) ∧
    ∀ x y g, Q.coeff x y g ≠ 0 → hval (W.probe x) ≤ hval (W.probe y) + band D.n s

def PBridge9 (B : D.script.R) (v : FinEmb D.K D.arena.p) (σ : D.script.Br)
    (t : u.Index → u.Γ) : Prop :=
  ∃ X Y Z V : D.script.R,
    EndpointV W J l S σ t X ∧ At v X ∧
    CloseV W J l S B Y ∧ At v Y ∧
    CloseV W J l S X Z ∧ At v Z ∧
    Translate9 W v V ∧
    (Op.mask (Y8 W.probe (band D.n s)) * (V * Y - Z * V)).DivAt D.n v (9*s*u.P)

structure Specs9 (B : D.script.Bop) : Prop where
  eligible (σ) : Eligible D.n l.safe (B σ)
  onPool (σ) : OnPort W.pool (B σ)
  clears (σ) : Clears D.n (s * u.X ^ 39) (B σ)
  idle : S.z = 0 → ∀ σ, B σ = Op.gate ((permV D l σ)⁻¹)
  inactive : ∀ σ, σ ∉ D.arena.active → B σ = Op.gate ((permV D l σ)⁻¹)
  ram : ∀ q, D.arena.Hot q → ∀ w : FinEmb D.K q, GaugeBridgeV W J l S B w
  atP (σ) (v : FinEmb D.K D.arena.p) : At v (B σ)
  bridge : ∀ w σ t, S.Hit w σ t →
    PBridge9 W J l S (B σ) (D.script.emb w σ) σ t

structure MatrixKit9 (D : ActDataV u) where
  arch : ArchKitV D.arena
  idle (M : Type) : ∃ S : SwitchV D.arena M, S.z = 0
  switch {s : ℝ} (W : WorkshopV D s) {M : Type} (l : LayoutV u M) (S : SwitchV D.arena M) :
    ∃ B, Specs9 W arch l S B

end Jets
end OAI.NumberTheory.RFS
end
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

local instance idxTranslates (a : Spectator) : Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx a.S := a.idx
include h
open Conjectures.Bsd.ShaAvCoarseV1 (FinEmb)

omit h in
theorem price_aux {r : RH ℕ} {q : Nat.Primes} {x : ℝ}
    (hr : RankCircuits.Growth.Much 2 1 (RankCircuits.NSA.hnatCast r : RankCircuits.NSA.fixed ℝ))
    (hs : 0 < s) (hx : 0 < x) : Margin r q (10*s*x) (9*s*x) :=
  margin hr (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num : (9:ℝ) < 10) hs) hx)

omit h in
set_option maxRecDepth 4096 in
theorem price (D : RFS.ActDataV u) (W : RFS.Jets.WorkshopV D s) :
    Margin D.n D.arena.p (10 * s * u.P) (9 * s * u.P) :=
  price_aux (x := u.P) (r := D.n) (q := D.arena.p) (s := s) D.fits.large W.pos (ParamV.P_pos u)

theorem translate (v : FinEmb D.K D.arena.p) (g : TranslateV V v X) :
    p.Sends (RFS.Jets.Translate9 W v) := by
  obtain ⟨a,b,k,Q,h1,h2,h3,h4⟩ := g
  obtain ⟨z,f,⟨t⟩⟩ := Picture.collect c Q
  let T := h.pull f
  let r := p.pull f
  have first := (r.plainV T.probe a).both ((r.inv.pure b).inv.both (r.atV k))
  have second := (t.localAt v h1).both ((t.pure h2).both (T.banded t h4))
  have third := (r.sub t).divAt sp.fits.large h3 (price D W)
  apply Frame.Sends.pullback f
  apply Frame.Sends.mono (Frame.Sends.both first (Frame.Sends.both second third))
  intro y hy u' A ha
  obtain ⟨Q',hq⟩ := t.realize hy
  have hv := ha.pull f (t := y) rfl
  obtain ⟨l',i',p'⟩ := u'.1 _ hv
  obtain ⟨q',r',t'⟩ := u'.2.1 _ hq
  exact ⟨l',i',p',Q',q',r',u'.2.2 _ (hv.sub hq hy),t'⟩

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

local instance idxBridges (a : Spectator) : Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx a.S := a.idx
include h
open Conjectures.Bsd.ShaAvCoarseV1 (FinEmb)

theorem bridge (v : FinEmb D.K D.arena.p) (σ : D.script.Br) (t : u.Index → u.Γ)
    (g : PBridgeV V J (layout l) S X v σ t) :
    p.Sends (fun A => RFS.Jets.PBridge9 W J l S A v σ t) := by
  obtain ⟨A,B,C,R,a,b,k,m,n,r,s',e⟩ := g
  obtain ⟨z,f,w⟩ := Picture.family c (![A,B,C,R] : Fin 4 → (scripts sp D l).Lo)
  obtain ⟨i⟩ : Nonempty (Picture (c.pull f) A) := w 0
  obtain ⟨j⟩ : Nonempty (Picture (c.pull f) B) := w 1
  obtain ⟨u'⟩ : Nonempty (Picture (c.pull f) C) := w 2
  obtain ⟨l'⟩ : Nonempty (Picture (c.pull f) R) := w 3
  let T := h.pull f
  have pa := (T.endpoint i J S σ t a).both (i.atV b)
  have pb := Frame.Sends.both (T.close (p.pull f) j J S k) (j.atV m)
  have pc := Frame.Sends.both (T.close i u' J S n) (u'.atV r)
  let ans := T.mask.picture.mul ((l'.mul j).sub (u'.mul l'))
  have pd := Frame.Sends.both (T.translate l' v s')
    (ans.divAt sp.fits.large e (price D W))
  apply Frame.Sends.pullback f
  apply Frame.Sends.mono (Frame.Sends.both pa (pb.both (pc.both pd)))
  intro y hy ok U hU
  obtain ⟨A',ha⟩ := i.realize hy
  obtain ⟨B',hb⟩ := j.realize hy
  obtain ⟨C',hc⟩ := u'.realize hy
  obtain ⟨R',hr⟩ := l'.realize hy
  have hm := (T.mask.shows hy).mul ((hr.mul hb hy).sub (hc.mul hr hy) hy) hy
  exact ⟨A',B',C',R',(ok.1 _ ha).1,(ok.1 _ ha).2,
    ok.2.1.1 _ _ (hU.pull f rfl) hb,ok.2.1.2 _ hb,
    ok.2.2.1.1 _ _ ha hc,ok.2.2.1.2 _ hc,ok.2.2.2.1 _ hr,ok.2.2.2.2 _ hm⟩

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

local instance idxConditions (a : Spectator) : Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx a.S := a.idx
include h
open Conjectures.Bsd.ShaAvCoarseV1 (FinEmb)
variable {B : (issued sp D).script.Bop} (G : Pictures c B) (g : SpecsV V J (layout l) S B)

include g

omit h in
theorem atP : G.Sends fun U => ∀ i (v : FinEmb D.K D.arena.p), RFS.Jets.At v (U i) := by
  apply Pictures.Sends.all
  intro i
  apply Pictures.Sends.all
  intro v
  exact Pictures.Sends.atIndex ((G.atIndex i).atV (g.atP i v))

theorem rams : G.Sends fun U => ∀ a, D.arena.Hot a → ∀ w : FinEmb D.K a,
    RFS.Jets.GaugeBridgeV W J l S U w := by
  apply Pictures.Sends.all
  intro a
  apply Pictures.Sends.imp
  intro hot
  apply Pictures.Sends.all
  intro w
  exact h.ram J S G w (g.ram a hot w)

theorem bridges : G.Sends fun U => ∀ w σ t, S.Hit w σ t →
    RFS.Jets.PBridge9 W J l S (U σ) (D.script.emb w σ) σ t := by
  apply Pictures.Sends.all
  intro w
  apply Pictures.Sends.all
  intro σ
  apply Pictures.Sends.all
  intro t
  apply Pictures.Sends.imp
  intro hit
  exact Pictures.Sends.atIndex (h.bridge (G.atIndex σ) J S _ σ t (g.bridge w σ t hit))

omit h in
theorem idle : G.Sends fun U => S.z = 0 → ∀ σ, U σ = RFS.Op.gate ((RFS.Jets.permV D l σ)⁻¹) := by
  apply Pictures.Sends.imp
  intro z
  exact G.each (F := fun σ C => C = RFS.Op.gate ((RFS.Jets.permV D l σ)⁻¹))
    fun σ => inversePair (G.atIndex σ) σ (g.idle z σ)

omit h in
theorem inactive : G.Sends fun U => ∀ σ, σ ∉ D.arena.active →
    U σ = RFS.Op.gate ((RFS.Jets.permV D l σ)⁻¹) := by
  apply Pictures.Sends.all
  intro σ
  apply Pictures.Sends.imp
  intro inactive
  exact Pictures.Sends.atIndex (inversePair (G.atIndex σ) σ (g.inactive σ inactive))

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

local instance idxSwitches (a : Spectator) : Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx a.S := a.idx
include h

theorem specs {B : (issued sp D).script.Bop} (G : Pictures c B)
    (g : SpecsV V J (layout l) S B) : G.Sends (RFS.Jets.Specs9 W J l S) := by
  have a := G.each (F := fun _ => RFS.Jets.Eligible D.n l.safe)
    (fun i => (G.atIndex i).eligibleV (g.eligible i) (wire_safe l))
  have b := G.each (F := fun _ => RFS.Jets.OnPort W.pool)
    (fun i => (G.atIndex i).onPortV h.pool (g.onPool i))
  have d := G.each (F := fun _ => RFS.Jets.Clears D.n (s * u.X ^ 39))
    (fun i => (G.atIndex i).clearsV (g.clears i))
  have e := (idle J S G g).both (inactive J S G g)
  have f := (h.rams J S G g).both ((atP J S G g).both (h.bridges J S G g))
  apply ((a.both (b.both d)).both (e.both f)).mono
  rintro U ⟨⟨u₁,u₂,u₃⟩,⟨u₄,u₅⟩,u₆,u₇,u₈⟩
  exact ⟨u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈⟩

omit h in
theorem run (l : RFS.LayoutV u M) (S : SwitchV D.arena M)
    (src : Source sp.S sp.n D.S D.n)
    (kit : MatrixKitV (issued sp D)) (W : RFS.Jets.WorkshopV D s) :
    ∃ B, RFS.Jets.Specs9 W kit.arch l S B := by
  obtain ⟨I,c,y,e,hy,V,⟨h⟩⟩ := start l src W
  obtain ⟨B,g⟩ := kit.switch V (layout l) S
  have a := Pictures.exists_of_collect c B (RFS.Jets.Specs9 W kit.arch l S)
    (fun f p => (h.pull f).specs kit.arch S p g)
  exact a.use e hy

omit h in
def matrix (src : Source sp.S sp.n D.S D.n) (kit : MatrixKitV (issued sp D)) :
    RFS.Jets.MatrixKit9 D where
  arch := kit.arch
  idle := kit.idle
  switch {_s} W {_M} l S := run l S src kit W

end ArenaTransport.Session

end

/-! Applying the issued universal kit hypothesis at a single spectator. -/
noncomputable section
namespace ArenaTransport
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open RankCircuits.NSA (hcard)
variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K] {A : ArenaV u K}

theorem matchingKit (h : A.HasKit) (sp : RFS.Spectator) :
    ∃ t : RFS.Spectator, t.n = sp.n ∧ hcard t.S = hcard sp.S ∧
      Nonempty (RFS.Jets.MatrixKit9 ({t with K, arena := A} : RFS.ActDataV u)) := by
  obtain ⟨t,e,k,z,⟨s⟩⟩ := Source.paired sp
  obtain ⟨kit⟩ := h z
  let a : RFS.ActDataV u := {t with K, arena := A}
  exact ⟨t,e,k,⟨Session.matrix (sp := z) (D := a) s kit⟩⟩

end ArenaTransport

end
