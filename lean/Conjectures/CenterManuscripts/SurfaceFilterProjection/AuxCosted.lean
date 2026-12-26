import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxSystem

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Sys
variable (S : Sys)

def polys := [S.D.a,S.D.b,S.D.c,S.D.K,S.D.κ,S.D.seed 0,S.D.seed 1,S.D.seed 2,
  S.A0,S.A1,S.B0,S.B1,S.B2,S.W0,S.We,S.Wx,S.Wy,S.Wz]

def evalCost := (S.polys.map fun p => (cost_eval p).choose).sum
def timeCost (b e : ℕ) := costT S.C S.A b e + S.evalCost + S.M + e + 2
def fixedCost (b e : ℕ) (t : ℤ) := (S.T b e t).natAbs + S.evalCost + S.M + e + t.natAbs + 2

def times (b e : ℕ) (r : Z) : Z := (S.T b e r.1,S.T b e r.2)

structure Costed (b e : ℕ) (r y : Z) (n : ℕ) : Prop where
  me : S.M ≤ n
  ee : e ≤ n
  time : ∀ d : Args, d.t = y → Cost d n r
  coeff : ∀ d : Args, d.t = y → ∀ P ∈ S.polys, Cost d n (pe (S.times b e r) P)

variable {b e n : ℕ} {r y : Z}

lemma costed_time (b e t z : ℕ) (neg : Bool) :
    S.Costed b e (signed neg t,signed neg z) (t,z) (S.timeCost b e) := by
  refine ⟨by unfold timeCost;omega, by unfold timeCost;omega,?_,?_⟩
  · intro d hd
    have h := (Cost.vars d 0).1
    have h' : Cost d 2 (-d.t) := by simpa using (Cost.zero _ _).sub h
    rw [hd] at h h'
    cases neg
    · exact h.mono (by omega)
    exact h'.mono (by unfold timeCost;omega)
  intro d hd P hp
  have h : S.times b e (signed neg t,signed neg z) = tv S.C S.A b e d.t := by
    rw [hd,times];simp only [T_signed];rfl
  rw [h]
  have hh : (cost_eval P).choose ≤ S.evalCost :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨P,hp,rfl⟩)
  exact ((cost_eval P).choose_spec (ctv S.C S.A b e d)).mono (by unfold timeCost;omega)

lemma costed_fixed (b e : ℕ) (t : ℤ) (y : Z) :
    S.Costed b e (both t) y (S.fixedCost b e t) := by
  refine ⟨by unfold fixedCost;omega, by unfold fixedCost;omega,?_,?_⟩
  · exact fun d _ => cost_const_le d t (by unfold fixedCost;omega)
  intro d _ P hp
  have hh : (cost_eval P).choose ≤ S.evalCost :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨P,hp,rfl⟩)
  exact ((cost_eval P).choose_spec (cost_const_le d (S.T b e t) le_rfl)).mono
    (by unfold fixedCost;omega)

lemma linear {N : ℕ} {Q : Quad N} {a b c u : Z}
    (ha : Rep Q n a) (hb : Cost Q.toArgs n b) (hc : Rep Q n c)
    (h1 : 0 < b.1) (h2 : 0 < b.2) (he : a + b*u = c) : Rep Q (n+4) u := by
  have h := hc.sub ha
  rw [← he,add_sub_cancel_left] at h
  exact h.div (hb.mono (by omega)) h1 h2

/- Triangular version of the linear read-out in SurfaceFilterBarrier.Transfer. -/
set_option maxHeartbeats 1300000 in
lemma finish {v w : Word} {p q : Pt} {L : Tests} {m N : ℕ} (Q : Quad N)
    (h : S.Costed b e r y n) (hn : n ≤ m) (hN : N ≤ m)
    (ht : Q.t = y) (ho : Q.toArgs.Ok (cap (m+24+mass L+4)))
    (hp : S.link (S.T b e r.1) e w p)
    (hq : S.link (S.T b e r.2) e v q)
    (hv : ∀ i, Rep Q m (duo S.D (S.times b e r) w v i))
    (hcong : ∀ i, extend r.1 p i ≡ extend r.2 q i [ZMOD modulus L]) :
    test L (extend r.1 p) ↔ test L (extend r.2 q) := by
  have hc (P) (hp : P ∈ S.polys) := (h.coeff Q.toArgs ht P hp).mono hn
  have hr (P) (hp : P ∈ S.polys) := Rep.base (Q:=Q) hN (hc P hp)
  have hnat (i : ℕ) (hi : i ≤ n) : Rep Q m (both i) :=
    Rep.base hN (cost_const_le Q.toArgs i (by simpa using hi.trans hn))
  have hx : Rep Q (m+4) (p 0,q 0) :=
    linear (hr S.A0 (by simp [polys])) (hc S.B0 (by simp [polys])) (hv 0)
      (S.B0pos b e r.1) (S.B0pos b e r.2) (Prod.ext hp.1 hq.1)
  have hy : Rep Q (m+14) (p 1,q 1) := by
    have h1 := ((hr S.B1 (by simp [polys])).mono (by omega)).mul hx
    have h2 := ((hr S.A1 (by simp [polys])).mono (by omega)).add h1
    exact linear h2 ((hc S.B2 (by simp [polys])).mono (by omega)) ((hv 1).mono (by omega))
      (S.B2pos b e r.1) (S.B2pos b e r.2) (Prod.ext hp.2.1 hq.2.1)
  have hz : Rep Q (m+24) (p 2,q 2) := by
    have ha := ((hr S.W0 (by simp [polys])).mono (by omega)).add
      ((hr S.We (by simp [polys])).mul (hnat _ h.ee))
    have hb := ((hr S.Wx (by simp [polys])).mono (by omega)).mul hx
    have hd := ((hr S.Wy (by simp [polys])).mono (by omega)).mul hy
    have hh := (((ha.mono (by omega)).add hb).mono (by omega)).add hd
    have hf := (hnat _ h.me).mul (hv 2)
    exact linear hh ((hc S.Wz (by simp [polys])).mono (by omega)) (hf.mono (by omega))
      (S.Wzpos b e r.1) (S.Wzpos b e r.2) (Prod.ext hp.2.2 hq.2.2)
  refine test_eq (Q:=Q) (n:=m+24) ?_ ho hcong
  intro i
  fin_cases i
  · exact Rep.base (by omega) ((h.time _ ht).mono (by omega))
  · exact hx.mono (by omega)
  · exact hy.mono (by omega)
  · exact hz

end Sys

end
end SFD
