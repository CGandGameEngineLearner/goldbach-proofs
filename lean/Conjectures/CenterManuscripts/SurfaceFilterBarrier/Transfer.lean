import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Coeffs

namespace SFB
noncomputable section

open SurfaceCore SurfaceDigitLength Polynomial
variable {D : Data} {X : Aux D} {C A b e : ℕ} {w v : Word} {p q : Pt} {T : Z}

lemma Rep.linear {N : ℕ} {Q : Quad N} {a b c u : Z}
    (ha : Rep Q N a) (hb : Cost Q.toArgs N b) (hc : Rep Q N c)
    (h1 : 0 < b.1) (h2 : 0 < b.2) (he : a + b*u = c) : Rep Q (N+4) u := by
  have h := hc.sub ha
  rw [← he,add_sub_cancel_left] at h
  exact h.div (hb.mono (by omega)) h1 h2

set_option maxHeartbeats 1500000 in
lemma rep_link {N : ℕ} (Q : Quad N) (hM : X.M ≤ N) (he : e ≤ N)
    (hc : ∀ p ∈ plist X, Cost Q.toArgs N (pe T p))
    (hB : Big D X T.1) (hB' : Big D X T.2)
    (hp : link X T.1 e w p) (hq : link X T.2 e v q)
    (hv : ∀ i, Rep Q N (duo D T w v i)) (i : Fin 4) :
    Rep Q (N+24) (extend Q.t.1 p i,extend Q.t.2 q i) := by
  have hr (r : ℤ[X]) (h : r ∈ plist X) := Rep.base (Q:=Q) le_rfl (hc r h)
  have hx : Rep Q (N+4) (p 0,q 0) :=
    Rep.linear (hr D.α (by simp [plist])) (hc D.cX (by simp [plist])) (hv 0)
      hB.pX hB'.pX (Prod.ext hp.1 hq.1)
  have hy : Rep Q (N+4) (p 1,q 1) :=
    Rep.linear (hr D.β (by simp [plist])) (hc D.cY (by simp [plist])) (hv 1)
      hB.pY hB'.pY (Prod.ext hp.2.1 hq.2.1)
  have hn (n : ℕ) (h : n ≤ N) : Rep Q N (both n) :=
    Rep.base le_rfl (Cost.const _ _ (by simpa using h.trans (cap_gt N).le))
  have hz : Rep Q (N+24) (p 2,q 2) := by
    have ha := ((hr X.W0 (by simp [plist])).mono (by omega)).add
      ((hr X.We (by simp [plist])).mul (hn _ he))
    have hb := ((hr X.Wx (by simp [plist])).mono (by omega)).mul hx
    have hd := ((hr X.Wy (by simp [plist])).mono (by omega)).mul hy
    have hh := ((ha.mono (by omega)).add hb).add (hd.mono (by omega))
    have hf := (hn _ hM).mul (hv 2)
    have h1 : Rep Q N 1 := Rep.base le_rfl (Cost.one _ _)
    have hg := (((h1.add (hn _ he)).mono (by omega)).add hx).add (hy.mono (by omega))
    have hk := ((hr (Polynomial.X^X.d) (by simp [plist])).mono (by omega)).mul hg
    let u := (p 2,q 2) - pe T (Polynomial.X^X.d) * (1 + both e + (p 0,q 0) + (p 1,q 1))
    have hu : Rep Q (N+16) u := by
      have hh' := (hf.mono (show N+4 ≤ N+12 by omega)).sub hh
      have eq : both X.M * duo D T w v 2 -
          (pe T X.W0 + pe T X.We * both e + pe T X.Wx * (p 0,q 0) + pe T X.Wy * (p 1,q 1)) =
          pe T X.Wz * u := by
        ext <;> simp [duo,pe,both,u]
        · have h := hp.2.2; unfold wnum at h; linarith
        · have h := hq.2.2; unfold wnum at h; linarith
      rw [eq] at hh'
      exact hh'.div ((hc X.Wz (by simp [plist])).mono (by omega)) hB.pZ hB'.pZ
    have hz := hu.add (hk.mono (by omega))
    unfold u at hz
    rw [sub_add_cancel] at hz
    exact hz.mono (by omega)
  fin_cases i
  · exact (Rep.base (Q:=Q) le_rfl (Cost.vars Q.toArgs N).1).mono (by omega)
  · exact hx.mono (by omega)
  · exact hy.mono (by omega)
  · exact hz

def height {D : Data} (X : Aux D) (C A b e : ℕ) (L : Tests) :=
  cap (budget X C A b e + 6 + 24 + mass L + 4)
def thick (J m : ℕ) := m+1+2*m*(2*m)*J

set_option maxHeartbeats 2000000 in
lemma transfer {i j l : I} {s : Word} {t z : ℤ} {J m : ℕ} {L : Tests}
    (hm : height X C A b e L = m) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (ht : (m:ℤ) < t) (hz : (m:ℤ) < z)
    (hB : Big D X (Tv C A e b t)) (hB' : Big D X (Tv C A e b z))
    (h : (env D (Tv C A e b t)).Fit t J) (h' : (env D (Tv C A e b z)).Fit z J)
    (hs : 2*m ≤ s.length) (hw : Tall (thick J m) w) (hv : Tall (thick J m) v)
    (hr : Reduced (i::(s++w))) (hr' : Reduced (i::(s++v)))
    (hp : link X (Tv C A e b t) e (i::(s++w)) p)
    (hq : link X (Tv C A e b z) e (i::(s++v)) q)
    (hcong : ∀ r, extend t p r ≡ extend z q r [ZMOD modulus L]) :
    test L (extend t p) ↔ test L (extend z q) := by
  let T := tv C A b e (t,z)
  let P := duo D T (s++w) (s++v)
  let R := duo D T (i::(s++w)) (i::(s++v))
  let d : Args := ⟨(t,z),P j,P l⟩
  let n := budget X C A b e
  have hc : ∀ p ∈ plist X, Cost d n (pe T p) := coeffs X C A b e d
  have linC (r : I) : Cost d n (pe T (linP D r)) := hc _ (by fin_cases r <;> simp [linP,plist])
  obtain ⟨-,hx,hy⟩ := Cost.vars d n
  have hS : Cost d (n+6) (R i + P i) := by
    have hh := (((hc D.K (by simp [plist])).mono (by omega)).mul (hx.mul hy)).add
      ((linC i).mono (by omega))
    rw [show R i + P i = pe T D.K * (d.x * d.y) + pe T (linP D i) from Prod.ext
      (roots hij hil hjl D T.1 (s++w)).1 (roots hij hil hjl D T.2 (s++v)).1]
    exact hh.mono (by omega)
  have hP : Cost d (n+6) (R i * P i) := by
    rw [show R i * P i = d.x*d.x+d.y*d.y - (pe T (linP D j)*d.x + pe T (linP D l)*d.y) - pe T D.κ
      from Prod.ext (roots hij hil hjl D T.1 (s++w)).2 (roots hij hil hjl D T.2 (s++v)).2]
    exact (((hx.mul hx).add (hy.mul hy)).sub (((linC j).mul hx).add ((linC l).mul hy))).sub
      ((hc D.κ (by simp [plist])).mono (by omega))
  let Q : Quad (n+6) := ⟨d,R i,P i,h.1.advance hr,h'.1.advance hr',hS,hP⟩
  have hR (r : I) : Rep Q (n+6) (R r) := by
    rcases (by decide : ∀ i j l r : Fin 3, i ≠ j → i ≠ l → j ≠ l → r=i ∨ r=j ∨ r=l)
      i j l r hij hil hjl with rfl|rfl|rfl
    · exact Rep.root Q
    · rw [show R r = P r from Prod.ext (E.other (env D T.1) (s++w) hij.symm)
          (E.other (env D T.2) (s++v) hij.symm)]
      exact Rep.base le_rfl (hx.mono (by omega))
    · rw [show R r = P r from Prod.ext (E.other (env D T.1) (s++w) hil.symm)
          (E.other (env D T.2) (s++v) hil.symm)]
      exact Rep.base le_rfl (hy.mono (by omega))
  have hq' := rep_link (T:=T) Q (X:=X) (by unfold n budget fixed;omega)
    (e:=e) (by unfold n budget;omega) (fun p hp => (hc p hp).mono (by omega)) hB hB' hp hq hR
  refine test_eq hq' ?_ hcong
  change d.Ok (height X C A b e L)
  rw [hm]
  have h1 := (h.1.inv (SurfaceCore.reduced_tail hr)).1
  have h2 := (h'.1.inv (SurfaceCore.reduced_tail hr')).1
  exact ⟨ht,hz,h1 j,h1 l,h2 j,h2 l,fun a b hab hp =>
    h.compare h' hw hv (2*m) s j l i a b (m+1) hjl hij.symm hil.symm hab hp hs le_rfl hr hr'⟩

end
end SFB

