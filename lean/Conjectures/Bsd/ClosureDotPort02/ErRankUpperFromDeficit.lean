import Conjectures.Bsd.PortErFactorRadius
import Conjectures.Bsd.PortErOrderViaRadius
import Conjectures.Bsd.ClosureDotPort02.ErHighHalfplane

/-
SPDX-License-Identifier: Apache-2.0
Internal rank-upper receiver from the exact frozen positive-rank deficit.
The strip and the completed-function zero condition are not used.
The deficit input is a genuine arithmetic prerequisite, retained explicitly.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace DotTwoBSDPrivateErRankUpper

theorem rank_upper_core_of_deficit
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
         ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), (r:ℝ) - 1/2 < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x)) :
    (by
      classical
      exact
        let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
          fun E s p =>
            letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
            let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
            (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
        let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
          fun E L => Differentiable ℂ L ∧
            ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
        let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
          fun E => Module.rank ℤ E.Point
        ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
          ∀ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) → pointRank E ≤ (a : Cardinal)) := by
  classical
  intro localFactor IsLFunction pointRank E hE L hL a ha
  by_contra! hlt
  have hRank : ((a+1:ℕ):Cardinal) ≤ pointRank E := by
    rw [Nat.cast_add,Nat.cast_one,← Cardinal.succ_natCast]
    exact Order.succ_le_of_lt hlt
  have hGap := hDeficit E hE L hL (a+1) (Nat.succ_pos a) hRank
  obtain ⟨C,hC,hBnd⟩ := Conjectures.Bsd.PortErFactorRadius L hL.1 a ha
  have hSmall : ∀ᶠ x : ℝ in nhdsWithin (0:ℝ) (Set.Ioi 0), x < (1/2)/C := by
    have h0 : ∀ᶠ x : ℝ in nhds (0:ℝ), x < (1/2)/C :=
      Iio_mem_nhds (div_pos (by norm_num : (0:ℝ)<1/2) hC)
    exact h0.filter_mono nhdsWithin_le_nhds
  have hFalse : ∀ᶠ x : ℝ in nhdsWithin (0:ℝ) (Set.Ioi 0), False := by
    filter_upwards [hBnd,hGap,hSmall] with x hx hg hb
    have hCx : C*x < (1:ℝ)/2 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hC).mp hb
    have hup := (abs_le.mp hx).2
    push_cast at hg
    linarith
  obtain ⟨_,hf⟩ := hFalse.exists
  exact hf

theorem rank_upper_of_deficit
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
         ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), (r:ℝ) - 1/2 < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x)) :
    (by
      classical
      exact
        let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
          fun E s p =>
            letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
            let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
            (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
        let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
          fun E L => Differentiable ℂ L ∧
            ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
        let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
          fun E => Module.rank ℤ E.Point
        ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
          (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
          ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)) := by
  classical
  intro localFactor IsLFunction pointRank E hE L hL
  have hNZ := DotTwoBSDPrivateErHigh.high_halfplane_nonzero E hE L hL.2
  obtain ⟨a,ha,_⟩ := Conjectures.Bsd.PortErOrderViaRadius L hL.1
    ⟨2,hNZ 2 (by norm_num)⟩
  exact ⟨hNZ,⟨a,ha,rank_upper_core_of_deficit hDeficit E L hL a ha⟩⟩

end DotTwoBSDPrivateErRankUpper
