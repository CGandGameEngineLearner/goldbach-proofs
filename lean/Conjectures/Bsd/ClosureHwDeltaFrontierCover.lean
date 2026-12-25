import Mathlib
import Conjectures.Bsd.ClosureHwBadPairDiagAbsorption
import Conjectures.Bsd.ClosureHwDiagBlemishTaxFactor



theorem Conjectures.Bsd.ClosureHwDeltaFrontierCover : (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), (∀ u : ℝ, 0 < u → L.reward R χ ≤ 2 * C * Real.exp u * L.cover + (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / u) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ∧ L.reward R χ ≤ 2 * C * Real.exp u * L.cover + (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / u) * ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) ∧ L.reward R χ ≤ 2 * C * Real.exp (Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 4)) * L.cover + (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 4)) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ∧ (∀ δ : ℝ, 0 < δ → δ < 2 → 2 * C < 4 * C / δ) ∧ (∀ ε : ℝ, 0 < ε → ε < 1 → 2 * C < 1 - ε → L.reward R χ ≤ (1 - ε) * L.cover + (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log ((1 - ε) / (2 * C))) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2) ∧ (∀ ε : ℝ, 0 < ε → ε < 1 → 1 - ε ≤ 2 * C → ∀ δ : ℝ, 0 < δ → δ < 2 → 1 - ε < 4 * C / δ)) := by
  intro S hS
  obtain ⟨C,pc,tracks⟩ := Conjectures.Bsd.ClosureHwBadPairDiagAbsorption S hS
  refine ⟨C,pc,fun θ => ?_⟩
  obtain ⟨R,mu,est⟩ := tracks θ
  refine ⟨R,mu,?_⟩
  intro I E _ _ _ L legal χ
  let a := Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap
  let D := (∑ j, Real.sqrt ((L.slot j).diag L.d))^2
  have front (u : ℝ) (hu : 0 < u) :
      L.reward R χ ≤ 2*C*Real.exp u*L.cover +
        (2*C+2*C*Real.exp (a/2)/u)*D := by
    have e : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
    have t := ((est L legal χ).1 (2/Real.exp u) (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by linarith))).2
    rw [show 4*C/(2/Real.exp u) = 2*C*Real.exp u by field_simp;ring,
      div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0),Real.log_exp] at t
    exact t
  have strict (δ : ℝ) (_ : 0 < δ) (lt : δ < 2) : 2*C < 4*C/δ :=
    (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
  refine ⟨fun u hu => ⟨front u hu,?_⟩,?_,strict,?_,?_⟩
  · apply (front u hu).trans
    apply add_le_add_right
    have e := (Conjectures.Bsd.ClosureHwDiagBlemishTaxFactor.2 L).2.2
      (2*C+2*C*Real.exp (a/2)/u) (by positivity)
    exact e.trans (le_of_eq (by ring))
  · have t := front (Real.exp (a/4)) (Real.exp_pos _)
    have e : 2*C*Real.exp (a/2)/Real.exp (a/4)=2*C*Real.exp (a/4) := by
      rw [mul_div_assoc,←Real.exp_sub,show a/2-a/4=a/4 by ring]
    rw [e] at t
    exact t
  · intro ε _ _ save
    have u := (one_lt_div (by positivity : 0 < 2*C)).mpr save
    have t := front _ (Real.log_pos u)
    rw [Real.exp_log (by linarith),mul_div_cancel₀ _ (by positivity : 2*C ≠ 0)] at t
    exact t
  intro ε _ _ h δ p d
  exact h.trans_lt (strict δ p d)
