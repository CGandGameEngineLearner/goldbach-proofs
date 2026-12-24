import Conjectures.Bsd.ClosureDotPort02.ErHighHalfplane
import Conjectures.Bsd.ClosureDotPort02.ErRadiusLift
import Conjectures.Bsd.LfunctionRational

/-
SPDX-License-Identifier: Apache-2.0
Internal assembly from the exact two frozen ER input propositions.
The missing arithmetic inputs are retained explicitly.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace DotTwoBSDPrivateErEndpoints

theorem radial_of_frozen_endpoints
    (hDeficit : (by
      classical
      exact
        let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
          letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
          let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
          (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
        let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
          Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
        let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
          ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
        ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
        ∀ r : ℕ, 0 < r → (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
         ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), (r:ℝ) - 1/2 < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x))
    (hStrip : (by
      classical
      exact
        let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
          letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
          let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
          (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
        let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
          Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
        let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
          ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
        ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
        ∀ s : ℂ, 1 < s.re → s.re ≤ 3/2 → L s ≠ 0)) :
    (by
      classical
      exact
        let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
          letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
          let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
          (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
        let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
          Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
        let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
          ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
        let Radial : WeierstrassCurve ℚ → Prop := fun E =>
          ∃ L : ℂ → ℂ, Euler E L ∧
            (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
            ∀ r : ℕ, (r : Cardinal) ≤ (Module.rank ℤ E.toAffine.Point) →
              ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
                c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re
        ∀ E : WeierstrassCurve ℚ, E.IsElliptic → Radial E) := by
  classical
  intro lf IsL Euler Radial E hE
  letI : E.IsElliptic := hE
  obtain ⟨L,hL⟩ := (Conjectures.Bsd.LfunctionRational E).exists
  have hEntire : IsL E L := hL
  have hDiff : Differentiable ℂ L := hL.1
  have hEuler : Euler E L := hL.2
  have hNZ (s : ℂ) (hs : 1 < s.re) : L s ≠ 0 := by
    by_cases hb : s.re ≤ 3/2
    · exact hStrip E hE L hEntire s hs hb
    · exact DotTwoBSDPrivateErHigh.high_halfplane_nonzero E hE L hEuler
        s (lt_of_not_ge hb)
  refine ⟨L,hEuler,fun s hs => ⟨hDiff s,hNZ s hs⟩,?_⟩
  intro r hRank
  exact DotTwoBSDPrivateErRadius.lift_fixed_rank L hDiff
    ⟨2,hNZ 2 (by norm_num)⟩ r
    (fun hPos => hDeficit E hE L hEntire r hPos hRank)

end DotTwoBSDPrivateErEndpoints
