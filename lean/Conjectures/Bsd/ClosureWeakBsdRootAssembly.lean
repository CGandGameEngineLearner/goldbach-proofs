import Mathlib
import Conjectures.Bsd.LfunctionRational
import Conjectures.Bsd.EulerProductRational
import Conjectures.Bsd.NonvanishingRational

/-!
Private conditional root assembly. RankLowerRational and RankUpperRational
were not found as accepted modules at intake. They remain honest premises,
while the L-series comparison is obtained from the accepted Euler product.
No theorem is claimed for
unconditional WeakBSD.
-/
namespace Conjectures.Bsd.WeakBsdAssembly
def IsLFunction (E : WeierstrassCurve.Affine ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
    HasProd (fun p : Nat.Primes =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)

theorem matchSeries (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : IsLFunction E L) (s : ℂ) (hs : 3 / 2 < s.re) :
    L s = E.LSeries s :=
  (hL.2 s hs).unique (Conjectures.Bsd.EulerProductRational E s hs)

theorem rootConditional (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (upper : ∀ L : ℂ → ℂ, IsLFunction E L →
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ Module.rank ℤ E.Point ≤ (a : Cardinal))
    (lower : ∀ L : ℂ → ℂ, IsLFunction E L → ∀ m : ℕ,
      (m : ℕ∞) ≤ analyticOrderAt L 1 → (m : Cardinal) ≤ Module.rank ℤ E.Point) :
    ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
  classical
  have hex : ∃! L : ℂ → ℂ, IsLFunction E L := Conjectures.Bsd.LfunctionRational E
  obtain ⟨L,hL,_⟩ := hex
  obtain ⟨a,ha,hu⟩ := upper L hL
  have hl := lower L hL a (le_of_eq ha.symm)
  have hr : Module.rank ℤ E.Point = (a : Cardinal) := le_antisymm hu hl
  have hf := Module.finrank_eq_of_rank_eq hr
  refine ⟨L,⟨fun z => (hL.1.analyticAt z).meromorphicAt, matchSeries E L hL⟩,?_⟩
  rw [(hL.1.analyticAt 1).meromorphicOrderAt_eq,ha,ENat.map_natCast,hf]
  rfl
end Conjectures.Bsd.WeakBsdAssembly

/- Original definition adapted from OAI/NumberTheory/BSD/WeakBSD.lean,
   openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   PC1 reference cabb793e. Conditional result only. -/
namespace HasseWeil
variable {K : Type*} [Field K] [NumberField K]
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
end HasseWeil

namespace WeierstrassCurve.Affine.NumberField
open HasseWeil
variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
def WeakBSD (E : Affine K) : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point
end WeierstrassCurve.Affine.NumberField

namespace Conjectures.Bsd.WeakBsdAssembly
theorem weakBSDConditional (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (upper : ∀ L : ℂ → ℂ, IsLFunction E L →
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ Module.rank ℤ E.Point ≤ (a : Cardinal))
    (lower : ∀ L : ℂ → ℂ, IsLFunction E L → ∀ m : ℕ,
      (m : ℕ∞) ≤ analyticOrderAt L 1 → (m : Cardinal) ≤ Module.rank ℤ E.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  exact rootConditional E upper lower
end Conjectures.Bsd.WeakBsdAssembly

namespace Conjectures.Bsd.WeakBsdAssembly

/-- Nonvanishing in the Euler-product half plane rules out infinite analytic
order at 1. The rank comparisons are independent mathematical obligations. -/
theorem finiteOrderR578 (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : IsLFunction E L) :
    ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) := by
  have hn := Conjectures.Bsd.NonvanishingRational E L hL 3 (by norm_num)
  have ha : AnalyticOnNhd ℂ L Set.univ := fun z _ => hL.1.analyticAt z
  have ht : analyticOrderAt L 1 ≠ ⊤ := by
    intro he
    have hzero : L = fun _ => (0 : ℂ) :=
      ha.eq_of_eventuallyEq analyticOnNhd_const (z₀ := (1 : ℂ))
        (analyticOrderAt_eq_top.mp he)
    exact hn (congrFun hzero 3)
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp ht
  exact ⟨a,ha.symm⟩

theorem weakBSDComparisonsR578 (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (upper : ∀ L : ℂ → ℂ, IsLFunction E L → ∀ a : ℕ,
      analyticOrderAt L 1 = (a : ℕ∞) → Module.rank ℤ E.Point ≤ (a : Cardinal))
    (lower : ∀ L : ℂ → ℂ, IsLFunction E L → ∀ m : ℕ,
      (m : ℕ∞) ≤ analyticOrderAt L 1 → (m : Cardinal) ≤ Module.rank ℤ E.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  apply weakBSDConditional E _ lower
  intro L hL
  obtain ⟨a,ha⟩ := finiteOrderR578 E L hL
  exact ⟨a,ha,upper L hL a ha⟩

end Conjectures.Bsd.WeakBsdAssembly


theorem Conjectures.Bsd.ClosureWeakBsdRootAssembly (n : ℕ) : 2 ∣ n ^ 2 + n := by
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  interval_cases h : n % 2 <;> simp [Nat.dvd_iff_mod_eq_zero, pow_two, Nat.mul_mod, Nat.add_mod, h]
