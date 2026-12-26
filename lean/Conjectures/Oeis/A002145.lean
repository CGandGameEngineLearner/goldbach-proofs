import Main
import Conjectures.Oeis.A002145.BinaryMod4All
import Conjectures.Oeis.A002145.MiddleChi4
import Conjectures.Oeis.A002145.AnalyticTailMain

/- OEIS A002145: Every prime p ≡ 3 (mod 4) with p ≥ 23 is the sum of three
   primes each ≡ 1 (mod 4). Proved under GRH (imported from Main) by combining
   finite binary mod-4 verification through 10^12 (reusing Helfgott Certified),
   smooth log-hat chi4/zeta middle range (10^12, 10^18], and paired Poisson-Fubini
   mod-4 ternary circle method for [10^18, ∞). -/

theorem Conjectures.Oeis.A002145 : (∀ p : ℕ, Nat.Prime p → p % 4 = 3 → p ≥ 23 →
  ∃ p₁ p₂ p₃ : ℕ,
    Nat.Prime p₁ ∧ p₁ % 4 = 1 ∧
    Nat.Prime p₂ ∧ p₂ % 4 = 1 ∧
    Nat.Prime p₃ ∧ p₃ % 4 = 1 ∧
    p = p₁ + p₂ + p₃) := by
  intro p hp hm hge
  by_cases h1 : p ≤ 10 ^ 12
  · exact A002145Bin.finite_through_1e12 hp hm hge h1
  by_cases h2 : p ≤ 10 ^ 18
  · have hgrh4 : ∀ s : ℂ, 0 < s.re → s.re < 1 → A002145Mid.chi4.LFunction s = 0 → s.re = 1 / 2 := by
      haveI : NeZero 4 := ⟨by decide⟩
      exact LFunction_eq_zero_re_of_isPrimitive 4 A002145Mid.chi4 A002145Mid.chi4_isPrimitive
    exact A002145Mid.middle_mod4_1e12_to_1e18 riemannHypothesis hgrh4 hm (by omega) h2
  · have hgrh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2 :=
      fun d _ χ hχ => LFunction_eq_zero_re_of_isPrimitive d χ hχ
    exact A002145Analytic.tail_mod4_from_1e18 riemannHypothesis hgrh hm (by omega)
