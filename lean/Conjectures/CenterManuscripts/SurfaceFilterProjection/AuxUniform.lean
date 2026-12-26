import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxBoundedPR

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy

namespace Sys
variable (S : Sys)

variable {S} (H : S.Lift) (D : S.Moves)

def shortLength (S : Sys) (b e : ℕ) (L : Tests) := S.h b e L + 2*S.Q b e L + (S.B b e L+1)
def cutoff (x : Input) :=
  let e := x.1
  let b := x.2.1
  let L := x.2.2
  let n := S.timeCost b e
  let h := S.h b e L
  let B := S.B b e L+1
  let w := S.shortLength b e L
  D.cut x + H.cutoff b e w + wordMin n L w + S.start0 b e + depth n L + tailDepth n L h B + 1
def step (x : Input) := D.step x * modulus x.2.2

section PR
open Primrec SFB.PR PRHelpers
variable {α : Type} [Primcodable α] {b e n A : α → ℕ} {L : α → Tests}

lemma pr_timeCost (S : Sys) (hb : Primrec b) (he : Primrec e) :
    Primrec fun a => S.timeCost (b a) (e a) := by
  have h := add (add (add (add (add (const S.C) hb) he) (const 2)) (const S.A)) (const 2)
  exact add (add (add (add h (const S.evalCost)) (const S.M)) he) (const 2)

lemma pr_h (S : Sys) (hb : Primrec b) (he : Primrec e) (hL : Primrec L) :
    Primrec fun a => S.h (b a) (e a) (L a) :=
  add (mul (const 2) (pr_depth (S.pr_timeCost hb he) hL)) (const 1)
lemma pr_B (S : Sys) (hb : Primrec b) (he : Primrec e) (hL : Primrec L) :
    Primrec fun a => S.B (b a) (e a) (L a) :=
  pr_width (const S.J) (pr_depth (S.pr_timeCost hb he) hL)
lemma pr_Q (S : Sys) (hb : Primrec b) (he : Primrec e) (hL : Primrec L) :
    Primrec fun a => S.Q (b a) (e a) (L a) :=
  pr_altMin (S.pr_timeCost hb he) hL (S.pr_h hb he hL) (add (S.pr_B hb he hL) (const 1))
lemma pr_wordMin (hn : Primrec n) (hL : Primrec L) (hA : Primrec A) :
    Primrec fun a => wordMin (n a) (L a) (A a) :=
  add (pr_cap (add (add (add (add hn (mul (const 5) hA)) (const 24)) (measure hL)) (const 4))) (const 1)

lemma pr_cutoff : Primrec (cutoff H D) := by
  have hb : Primrec fun a : Input => a.2.1 := fst.comp snd
  have he : Primrec fun a : Input => a.1 := fst
  have hL : Primrec fun a : Input => a.2.2 := snd.comp snd
  have hn := S.pr_timeCost hb he
  have hh := S.pr_h hb he hL
  have hB := add (S.pr_B hb he hL) (const 1)
  have hw := add (add hh (mul (const 2) (S.pr_Q hb he hL))) hB
  exact add (add (add (add (add (add D.pc (H.pr_cutoff.comp (pair hb (pair he hw))))
    (pr_wordMin hn hL hw)) (S.pr_start0.comp hb he)) (pr_depth hn hL)) (pr_tailDepth hn hL hh hB)) (const 1)
lemma pr_step : Primrec (step D) := mul D.ps (mod (snd.comp snd))
end PR

variable {b e t z : ℕ} {L : Tests} {w : Word} {p q : Pt}
lemma simple_args {m : ℕ} (ht : m+1 ≤ t) (hz : m+1 ≤ z) (hm : 2 ≤ m) :
    ∃ d : Args, d.t = ((t:ℤ),(z:ℤ)) ∧ d.Ok m := by
  let K := 2*m+2
  let d : Args := ⟨(t,z),((t:ℤ)^K,(z:ℤ)^K),((t:ℤ)^(K*K),(z:ℤ)^(K*K))⟩
  exact ⟨d,rfl,one_var_ok (by omega) (by omega) (by omega) (by omega)⟩

lemma short_compare (S : Sys) {n A : ℕ} {r : Z}
    (h : S.Costed b e r (t,z) n) (hw : w.length ≤ A)
    (ht : wordMin n L A ≤ t) (hz : wordMin n L A ≤ z)
    (hp : S.link (S.T b e r.1) e w p)
    (hq : S.link (S.T b e r.2) e w q)
    (hcong : ∀ j, extend r.1 p j ≡ extend r.2 q j [ZMOD modulus L]) :
    test L (extend r.1 p) ↔ test L (extend r.2 q) := by
  let N := n + 5*A
  let m := cap (N+24+mass L+4)
  have h3 : 2 ≤ m := cap_two _
  obtain ⟨d,hd,ho⟩ := simple_args (m:=m) (t:=t) (z:=z) ht hz h3
  refine S.finish (m:=N) (w:=w) (v:=w) (p:=p) (q:=q) (L:=L)
    (baseQuad d N) h (Nat.le_add_right _ _) le_rfl hd ho hp hq ?_ hcong
  intro i
  exact Rep.base le_rfl ((S.orbit_cost h d hd w i).mono (by unfold N;omega))

lemma T_mod (S : Sys) {t z M : ℤ} (b e : ℕ) (h : t ≡ z [ZMOD M]) :
    S.T b e t ≡ S.T b e z [ZMOD M] :=
  (Int.ModEq.refl _).add ((Int.ModEq.refl _).mul (((Int.ModEq.refl _).add (h.pow 2)).pow _))

lemma short_move (neg : Bool) (hb : 2 ≤ b) (hr : Reduced w)
    (hw : w.length ≤ S.shortLength b e L)
    (ht : cutoff H D (e,b,L) ≤ t) (hz : cutoff H D (e,b,L) ≤ z)
    (hp : S.link (S.T b e t) e w p) (hpt : test L (extend (signed neg t) p))
    (hmod : (signed neg t) ≡ signed neg z [ZMOD modulus L]) :
    ∃ q, S.ok b e L (signed neg z) q := by
  simp only [cutoff] at ht hz
  obtain ⟨f,hf⟩ := H.lift (n:=S.shortLength b e L) hb hw hr (by omega) hp
  have htz : S.T b e t ≡ S.T b e z [ZMOD modulus L] := by
    simpa only [T_signed] using S.T_mod b e hmod
  have he : p = fun j => (f j).eval (S.T b e t) := (S.point_eq hp).symm.trans (S.point_eq (hf t))
  refine ⟨_,⟨w,hr,by rw [T_signed];exact hf z⟩,?_⟩
  refine (S.short_compare (b:=b) (e:=e) (t:=t) (z:=z) (p:=p) (L:=L) (S.costed_time b e t z neg) hw (by omega) (by omega)
    (by simp only [T_signed];exact hp) (by simp only [T_signed];exact hf z) ?_).mp hpt
  rw [he]
  exact congr_extend hmod (fun i => Setup.eval_mod htz (f i))

end Sys

end
end SFD
