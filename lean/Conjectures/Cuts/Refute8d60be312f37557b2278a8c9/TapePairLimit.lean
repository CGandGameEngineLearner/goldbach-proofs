import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Trapezoid
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.TapePair

/- Finite-alphabet realization using openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
Adapted to the verified BSD exports under Apache-2.0. -/

noncomputable section FromTapePairLimit

noncomputable section

namespace Conjectures.Bsd.BookModel.Print

open Filter Stamp
open scoped Classical Topology

variable {I : Type 1} [Nonempty I] {S : Setup ℚ I} {D : Decor Empty}

def Printer.traceTape (F : Printer S D) (n : I → ℕ) (A : Rows I) (t : ℝ) : F.X A :=
  F.tape A (fun i => Trapezoid.offset (n i) t • Trapezoid.e₀)
    (fun i => -(Trapezoid.offset (n i) t / 2) * Real.log (Nat.card (A i)))

@[simp] theorem Printer.traceTape_zero (F : Printer S D) [F.Ink] (n : I → ℕ) (A : Rows I) :
    F.traceTape n A 0 = (F.X A).o := by
  simp only [Printer.traceTape, Trapezoid.offset, mul_zero, zero_div, zero_smul,
    neg_zero, zero_mul]
  exact F.tape_zero A

theorem Printer.Tested.traceTape_Q
    {s : Spec S} {r : Ribbon s D} {F : Printer S D}
    (test : F.Tested r) (hD : D.dir = Trapezoid.e₁)
    {n : I → ℕ} (hn : Tendsto n S.u atTop) (A : Rows I) {rate : ℝ}
    (hcard : ∀ i, Real.log (Nat.card (A i)) = (n i : ℝ)^2 * rate)
    {t u J : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hJ : 0 < J) :
    (F.bare A).Q (F.traceTape n A t) (F.traceTape n A u) J =
      ENNReal.ofReal (Real.exp (((t - u)^2 * rate) / (2 * J^2))) := by
  have site (z : ℝ) :
      Tendsto (fun i => Trapezoid.offset (n i) z • Trapezoid.e₀) S.u (𝓝 0) :=
    (Trapezoid.tendsto_site z).comp hn
  have fst : Tendsto (Sigma.fst : S.Pair → I) s.u S.u := by
    rw [← s.map]
    exact le_rfl
  have sampled : Tendsto (fun p : S.Pair => n p.1) s.u atTop := hn.comp fst
  have lim :=
    (((Trapezoid.tendsto_scaled_width hJ hu ht).comp sampled).mul_const rate).div_const J
  have exponent : (u - t)^2 / (2 * J) * rate / J = (t - u)^2 * rate / (2 * J^2) := by
    rw [div_mul_eq_mul_div, div_div]
    congr 1 <;> ring
  rw [exponent] at lim
  unfold Printer.traceTape
  rw [test.tape_pair A (site t) (site u) _ _ hJ]
  refine tendsto_nhds_unique (Money.ruler_mk hJ s.u _) ?_
  refine (ENNReal.tendsto_ofReal lim.rexp).congr fun p => ?_
  simp only [Function.comp_apply, hD, neg_smul, hcard]
  congr 2
  ring

end Conjectures.Bsd.BookModel.Print

end
end FromTapePairLimit
