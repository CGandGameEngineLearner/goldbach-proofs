import Mathlib
import Conjectures.Bsd.ClosureExportShaSeedMainMega

/- The finite-place obstruction adapts qubyyang's argument in
   Conjectures.Bsd.ClosureShaAssemblyImpossible (5ae3284830, Apache-2.0)
   to the geometry of ShaSeedMainMega. Here the existence of a place
   follows from the discriminant bound in Pads itself. -/

open Conjectures.Bsd.ShaSeedMainMega
open Conjectures.Bsd.ShaSeedMainMega.EC

namespace Conjectures.Bsd.SeedApproxObstruction

/-- If the fibre at p were empty, comparing the rational field with itself
    would allow a strictly negative error at p in the discriminant bound. -/
theorem place_nonempty (pads : Pads) (p : Nat.Primes) : Nonempty (Pad p) := by
  by_contra hempty
  have : NumberField (⊥ : Amb) := NumberField.of_module_finite ℚ _
  have h := @Pads.rdLog_le pads ⊥ ⊥ _ _ {p} (fun _ => -1)
    (fun q hq e => (hempty ⟨(Finset.mem_singleton.mp hq) ▸ e⟩).elim)
    (fun _ _ _ => le_rfl)
  norm_num at h

private theorem theta_period (t z : ℂ) : thetaFn t (z + 2) = thetaFn t z := by
  have h : Function.Periodic exQ 1 := fun a => by
    simp only [exQ, mul_add, mul_one, tatePeriod, Complex.exp_periodic _]
  rw [thetaFn, thetaFn, show -((z + 2) / 2) = -(z / 2) - 1 by ring, h.sub_eq,
      show t - (z + 2) = t - z - 1 - 1 by ring, h.sub_eq, h.sub_eq,
      show z + 2 = z + 1 + 1 by ring, h, h]

private theorem phase_unit (E : Geo) (w : World) (t : ℝ) :
    w.v (Complex.exp ((t : ℂ) * Complex.I)) = 1 := by
  -- The two lifts have the same nonzero image on the torus.
  let v := t / (2 * Real.pi)
  let x := Z.mk (1 / 2) v
  let y := Z.mk (1 / 2 + 1 + 1) v
  have hp : pr y = pr x :=
    Prod.ext ((AddCircle.coe_add_period _ _).trans (AddCircle.coe_add_period _ _)) rfl
  have hx : pr x ≠ 0 := fun h =>
    (by norm_num : (1 / 2 : ℝ) ≠ 0)
      ((AddCircle.coe_eq_zero_iff_of_mem_Ico
        (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico 0 1)).mp (congrArg (fun P : Pt => P.1) h))
  have hpos := lt_of_lt_of_le
    (div_pos one_pos (Nat.cast_pos.mpr E.Cgeo_pos : (0 : ℝ) < E.Cgeo)) (E.x_metric w (pr x) hx).1
  have hd : E.delta w (pr x) ≠ 0 := fun h => by simp [h] at hpos
  have hn : w.v (E.T.sigma x) ≠ 0 := by simp [E.metric, hd, Real.exp_ne_zero]
  -- The theta and gauge factors agree, leaving exactly the prescribed phase.
  have hc : E.T.coord y = E.T.coord x + 2 := by
    simp [Theta.coord, x, y, Z.mk, Z.u, Z.v]
    ring
  have hv : (v : ℂ) * (2 * (Real.pi : ℂ)) = t := by
    exact_mod_cast (div_mul_cancel₀ t (by positivity : 2 * Real.pi ≠ 0))
  have ha : (Z.v y : ℂ) * E.T.coord y * (Real.pi * Complex.I) =
      (Z.v x : ℂ) * E.T.coord x * (Real.pi * Complex.I) + (t : ℂ) * Complex.I := by
    rw [hc, show Z.v y = v from rfl, show Z.v x = v from rfl, ← hv]
    ring
  have hs : E.T.sigma y = E.T.sigma x * Complex.exp ((t : ℂ) * Complex.I) := by
    rw [Theta.sigma, Theta.sigma, ha, Complex.exp_add, hc, theta_period, hp]
    ring
  have he := E.metric w y
  rw [hp, ← E.metric w x, hs, map_mul] at he
  exact mul_left_cancel₀ hn (he.trans (mul_one _).symm)

private theorem inv_three_le (E : Geo) (w : World) : w.v (3 : ℂ)⁻¹ ≤ 2 := by
  -- Two opposite angles give phases whose sum is one third.
  let t := Real.arccos (1 / 6)
  have ht : Real.cos t = 1 / 6 := Real.cos_arccos (by norm_num) (by norm_num)
  have hc : Complex.cos (t : ℂ) = 1 / 6 := by norm_num [← Complex.ofReal_cos, ht]
  rw [Complex.cos, div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)] at hc
  have h := w.v.add_le (Complex.exp ((t : ℂ) * Complex.I))
    (Complex.exp (-(t : ℂ) * Complex.I))
  rw [hc, phase_unit E w t, ← Complex.ofReal_neg, phase_unit E w (-t)] at h
  simpa only [show (1 : ℂ) / 6 * 2 = 3⁻¹ by norm_num, one_add_one_eq_two] using h

/-- The metric on all lifts forces a bound incompatible with the 3-adic norm. -/
theorem no_geo (pads : Pads) (E : Geo) : False := by
  obtain ⟨e⟩ := place_nonempty pads ⟨3, Nat.prime_three⟩
  have h := inv_three_le E (.fin e)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  change ‖e ((3 : ℂ)⁻¹)‖ ≤ 2 at h
  rw [map_inv₀, map_ofNat, norm_inv] at h
  change ‖((3 : ℕ) : PadicComplex 3)‖⁻¹ ≤ 2 at h
  rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends,
      ← map_natCast (algebraMap (Padic 3) (PadicAlgCl 3)), PadicAlgCl.norm_extends,
      Padic.norm_p, inv_inv] at h
  norm_num at h

end Conjectures.Bsd.SeedApproxObstruction

-- The frozen quantification over Geo is empty under Pads.
theorem Conjectures.Bsd.ClosureShaSeedApproxTheory : (Conjectures.Bsd.ShaSeedMainMega.Seed.ApproxTheory) := by
  exact ⟨fun [pads : Pads] E => (Conjectures.Bsd.SeedApproxObstruction.no_geo pads E).elim⟩
