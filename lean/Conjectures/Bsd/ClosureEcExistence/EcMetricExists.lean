import Conjectures.Bsd.ClosureEcExistence.EcFiniteMetric
import Conjectures.Bsd.ClosureEcExistence.EcArchMetric

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/MetricExists blob bbc25e891a74225d83adef1629483f9f0abb5014.
-- Explicit inverse-square argument; PC verification pending.

/-!
# Existence of the metric
-/


namespace OAI.NumberTheory.RankCircuits.EC.Model

theorem exists_geo (E : Model) : ∃ G : Geo, G.toModel = E := by
  obtain ⟨A,a⟩ := E.arch_metric
  let B := |(discriminant E.a E.b : ℝ)|^2
  obtain ⟨N,n⟩ := exists_nat_gt (max A B)
  let C := N + E.a.natAbs + E.b.natAbs + 1
  have large : max A B ≤ C := n.le.trans (by exact_mod_cast show N ≤ C by unfold C; omega)
  have ex (w) : ∃ q d, E.MetricAt w C q d := by
    cases w with
    | inf g =>
      obtain ⟨q,d,m⟩ := a g
      exact ⟨q,d,m.mono ((le_max_left ..).trans large)⟩
    | fin e =>
      obtain ⟨q,d,m⟩ := E.finite_metric (.fin e)
      exact ⟨q,d,m.mono ((le_max_right ..).trans large)⟩
  choose q d met using ex
  exact ⟨{
    toModel := E
    delta := d
    logN := q
    metric w := (met w).metric
    quadratic w := (met w).quadratic
    Cgeo := C
    Cgeo_pos := Nat.succ_pos _
    coeff := by unfold C; omega
    x_metric w := (met w).x
    arch_upper g := (met (.inf g)).upper
    arch_lower g := (met (.inf g)).lower

    x_exact e P hp h := by
      rw [← World.v_fin] at h ⊢
      have x := E.rho_x (.fin e) hp
      have small (h : 1 < (World.fin e).v (E.T.x P)) : E.rho (.fin e) P < 1 := by
        by_contra! hn
        have hp2 : 1 ≤ E.rho (.fin e) P ^2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg (zero_le_one.trans hn) zero_le_one)]
        rw [max_eq_right h.le] at x
        have hh : 1 < E.rho (.fin e) P ^2 * (World.fin e).v (E.T.x P) := by
          calc
            1 < (World.fin e).v (E.T.x P) := h
            _ ≤ _ := le_mul_of_one_le_left ((World.fin e).v.nonneg _) hp2
        exact (ne_of_lt hh x.symm).elim
      rw [(met (.fin e)).exact P (h.imp_right small)]
      exact x
  }, rfl⟩

end OAI.NumberTheory.RankCircuits.EC.Model
