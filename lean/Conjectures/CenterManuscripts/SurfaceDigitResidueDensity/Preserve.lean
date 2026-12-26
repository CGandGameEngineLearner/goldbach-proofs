import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Expression

/-!
For sufficiently long common prefixes with tall suffixes, the quadratic comparison theorem
preserves zero tests on the cleared expressions.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}
variable {W : ℕ → Prop} {S : Setup W} {e b : ℕ} {s t : ℤ} {p : Pt}

def bothVal (Q : Args) (T : Z) (r : I → Z) (f : Form) : Z :=
  (Form.val Q.t.1 T.1 (fun i => (r i).1) f, Form.val Q.t.2 T.2 (fun i => (r i).2) f)
lemma form_rep (f : Form) :
    ∃ k : ℕ, ∀ {N : ℕ} (Q : Quad N) (T : Z) (r : I → Z), Cost Q.toArgs N T →
      (∀ i, Rep Q N (r i)) → Rep Q (N+k) (bothVal Q.toArgs T r f) := by
  induction f with
  | time => exact ⟨0, fun Q _ _ _ _ => Rep.base le_rfl (Cost.vars Q.toArgs _).1⟩
  | coord i => exact ⟨0, fun _ _ _ _ hr => hr i⟩
  | pol P =>
    obtain ⟨k,hk⟩ := cost_eval P
    exact ⟨k,fun _ _ _ h _ => Rep.base (Nat.le_add_right _ k) (hk h)⟩
  | plus f g ih ig =>
    obtain ⟨k,hk⟩ := ih; obtain ⟨l,hl⟩ := ig
    refine ⟨k+l+2,?_⟩
    intro N Q T r h hr
    have h1 := (hk Q T r h hr).mono (by omega : N+k ≤ N+(k+l))
    have h2 := (hl Q T r h hr).mono (by omega : N+l ≤ N+(k+l))
    exact h1.add h2
  | times f g ih ig =>
    obtain ⟨k,hk⟩ := ih; obtain ⟨l,hl⟩ := ig
    refine ⟨k+l+4,?_⟩
    intro N Q T r h hr
    have h1 := (hk Q T r h hr).mono (by omega : N+k ≤ N+(k+l))
    have h2 := (hl Q T r h hr).mono (by omega : N+l ≤ N+(k+l))
    exact h1.mul h2

lemma rep_zero {N n : ℕ} {Q : Quad N} {a : Z} (ha : Rep Q n a)
    (hok : Q.toArgs.Ok (cap (n+4+4))) (h : a.1 = 0) : a.2 = 0 := by
  have h1 := (ha.mul ha).sign hok
  by_contra hn
  have h2 := h1.mpr (show (0:ℤ) < a.2 * a.2 from mul_self_pos.mpr hn)
  change 0 < a.1 * a.1 at h2
  simp [h] at h2

-- The quadratic representation below follows SFB.transfer, applied before the inverse
-- affine substitution. This permits comparison with orbits without integral preimages.
set_option maxHeartbeats 1500000 in
lemma preserve (S : Setup W) (b e : ℕ) (f : Form) :
    ∃ m : ℕ, ∀ {i j l : I} {s w v : Word} {t : ℤ},
    i ≠ j → i ≠ l → j ≠ l → (m:ℤ) < t → (env S.D (S.T b e t)).Fit t S.J →
    2*m ≤ s.length → Tall (thick S.J m) w → Tall (thick S.J m) v →
    Reduced (i::(s++w)) → Reduced (i::(s++v)) →
    run S b e (i::(s++w)) t f = 0 → run S b e (i::(s++v)) t f = 0 := by
  obtain ⟨k,hk⟩ := form_rep f
  let D := S.D
  let X := S.X
  let A := S.A
  let C := S.C
  let n := budget X C A b e
  let m := cap (n+6+k+4+4)
  refine ⟨m,?_⟩
  intro i j l s w v t hij hil hjl ht h hs hw hv hr hr' h0
  let T := tv C A b e (t,t)
  let P := duo D T (s++w) (s++v)
  let R := duo D T (i::(s++w)) (i::(s++v))
  let d : Args := ⟨(t,t),P j,P l⟩
  have hc : ∀ p ∈ plist X, Cost d n (pe T p) := coeffs X C A b e d
  have linC (r : I) : Cost d n (pe T (linP D r)) := hc _ (by fin_cases r <;> simp [linP,plist,D])
  obtain ⟨-,hx,hy⟩ := Cost.vars d n
  have hS : Cost d (n+6) (R i + P i) := by
    have hh := (((hc D.K (by simp [plist,D])).mono (by omega)).mul (hx.mul hy)).add
      ((linC i).mono (by omega))
    rw [show R i + P i = pe T D.K * (d.x * d.y) + pe T (linP D i) from Prod.ext
      (SFB.roots hij hil hjl D T.1 (s++w)).1 (SFB.roots hij hil hjl D T.2 (s++v)).1]
    exact hh.mono (by omega)
  have hP : Cost d (n+6) (R i * P i) := by
    rw [show R i * P i = d.x*d.x+d.y*d.y - (pe T (linP D j)*d.x + pe T (linP D l)*d.y) - pe T D.κ
      from Prod.ext (SFB.roots hij hil hjl D T.1 (s++w)).2 (SFB.roots hij hil hjl D T.2 (s++v)).2]
    exact (((hx.mul hx).add (hy.mul hy)).sub (((linC j).mul hx).add ((linC l).mul hy))).sub
      ((hc D.κ (by simp [plist,D])).mono (by omega))
  let Q : Quad (n+6) := ⟨d,R i,P i,h.1.advance hr,h.1.advance hr',hS,hP⟩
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

  have hT : Cost Q.toArgs (n+6) T :=
    (ctv C A b e d).mono (show costT C A b e ≤ n+6 by unfold n budget fixed costT;omega)
  have hval := hk Q T R hT hR
  refine rep_zero hval ?_ h0
  change d.Ok m
  have h1 := (h.1.inv (SurfaceCore.reduced_tail hr)).1
  have h2 := (h.1.inv (SurfaceCore.reduced_tail hr')).1
  exact ⟨ht,ht,h1 j,h1 l,h2 j,h2 l,fun a b hab hp =>
    h.compare h hw hv (2*m) s j l i a b (m+1) hjl hij.symm hil.symm hab hp hs le_rfl hr hr'⟩

end
end SDR
