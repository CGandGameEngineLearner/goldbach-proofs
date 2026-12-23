import Conjectures.Bsd.LfunctionRational.Part61
import Conjectures.Bsd.ClosureEcExistence.EcQuadratic

/-!
# Local fields of the metric
-/

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/MetricAt blob ae6095f04b88aec1c5d7a43683b4e5688302f886.
-- Import and section adaptation, elementary monotonicity proof; PC verification pending.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

lemma World.v_eps (w : World) {l} (hl : pr l = 0) : w.v (eps l) = 1 :=
  w.v_of_pow (by decide) (eps_sq hl)

namespace Model

variable (E : Model) (w : World)

lemma v_sigma_congr {z z'} (h : pr z = pr z') : w.v (E.T.sigma z) = w.v (E.T.sigma z') := by
  have h' : pr (z-z') = 0 := by rw [map_sub,h,sub_self]
  nth_rw 1 [←sub_add_cancel z z']
  rw [E.T.sigma_period h',map_mul,mult,map_mul,w.v_eps h',w.v_phase,one_mul,one_mul]

def ExactAt : World → Pt → Prop
  | .inf _, _ => False
  | @World.fin p e, P => E.Good p ∨ E.rho (.fin e) P < 1

structure MetricAt (C : ℝ) (q d : Pt → ℝ) : Prop where
  scale : 1 ≤ C
  quadratic : Quadratic q
  metric : ∀ z, w.v (E.T.sigma z) = d (pr z) * Real.exp (q (pr z))
  lower : ∀ P, E.rho w P ≤ C * d P
  upper : ∀ P, d P ≤ C * E.rho w P
  x : ∀ P, P ≠ 0 → d P ^ 2 * max 1 (w.v (E.T.x P)) ∈ Set.Icc (1/C) C
  exact : ∀ P, E.ExactAt w P → d P = E.rho w P

lemma MetricAt.mono {E : Model} {w} {C C'} {q d}
    (m : E.MetricAt w C q d) (h : C ≤ C') :
    E.MetricAt w C' q d := by
  have dn (P : Pt) : 0 ≤ d P := by
    obtain ⟨z,rfl⟩ := pr_surjective P
    have v := w.v.nonneg (E.T.sigma z)
    rw [m.metric z] at v
    by_contra! hn
    exact (not_lt_of_ge v) (mul_neg_of_neg_of_pos hn (Real.exp_pos _))
  refine { m with scale := m.scale.trans h, lower := ?_, upper := ?_, x := ?_ }
  · intro P
    exact (m.lower P).trans (mul_le_mul_of_nonneg_right h (dn P))
  · intro P
    exact (m.upper P).trans (mul_le_mul_of_nonneg_right h (E.rho_nonneg w P))
  · intro P n
    obtain ⟨l,u⟩ := m.x P n
    exact ⟨(one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one m.scale) h).trans l,u.trans h⟩

end Model
end OAI.NumberTheory.RankCircuits.EC
