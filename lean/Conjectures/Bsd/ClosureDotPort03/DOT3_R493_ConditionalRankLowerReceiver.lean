import Conjectures.Bsd.ClosureRadcomIndependentOfShort
import Conjectures.Bsd.RankOfIndependentRational

/-!
Private conditional receiver draft; not a frozen root or proof of LowerShort.
The hypothesis declarations are copied from the accepted
ClosureRadcomIndependentOfShort theorem (blob 5e41e1d478ceeffbff7bff272f095ec35db0a070).
The rank receiver is RankOfIndependentRational (blob c3ff8c0ab89914197dba2300fc9d1f6b3bb5490a).
Both Upper and LowerShort remain explicit assumptions.
NEED-PC1: compilation and theorem dependency and trusted-principle review remain pending.
-/

open WeierstrassCurve in
theorem DOT3Private.conditionalRankLowerReceiverR493 : (by classical exact
  let IsLFunction : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
        (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
         ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)
    let Upper : Prop := ∀ E : WeierstrassCurve ℚ, E.IsElliptic → (∃! L : ℂ → ℂ, IsLFunction E L) ∧ ∀ L : ℂ → ℂ, IsLFunction E L → (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧ ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ Module.rank ℤ E.toAffine.Point ≤ (a : Cardinal)
    let LowerShort : Prop := ∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k → (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧ ∃ u : WeierstrassCurve.VariableChange ℚ, u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ) ∧ ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = (k : ℕ∞)) → ∃ P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point, ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0
    ∀ (upper : Upper) (short : LowerShort) (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) (L : ℂ → ℂ), IsLFunction E L → ∀ (m : ℕ), (m : ℕ∞) ≤ analyticOrderAt L 1 → (m : Cardinal) ≤ Module.rank ℤ E.toAffine.Point) := by
  intro IsL Upper Lower upper short E hE L hL m hm
  letI : E.IsElliptic := hE
  obtain ⟨P, hP⟩ :=
    Conjectures.Bsd.ClosureRadcomIndependentOfShort upper short E hE L hL m hm
  exact Conjectures.Bsd.RankOfIndependentRational E.toAffine m P hP
