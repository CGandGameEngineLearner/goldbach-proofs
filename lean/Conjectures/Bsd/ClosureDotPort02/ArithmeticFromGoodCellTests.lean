import Conjectures.Bsd.ClosureHwExistsEnvGeneral
import Conjectures.Bsd.ClosureHwCelltestsRadial
import Conjectures.Bsd.ClosureHwEnvGoodTraceAngle
import Conjectures.Bsd.ClosureHwRadialScoresCofiniteTransfer
import Conjectures.Bsd.ClosureErCoreContinuedScores
import Conjectures.Bsd.PortErSeparateRadial
import Conjectures.Bsd.PortErRadialImpliesPair
import Conjectures.Bsd.LfunctionRational

-- Private conditional root assembly on the complete good-prime support.
-- The full environment, geometric cell tests, and scalar kernel facts remain inputs.
-- Accepted good trace angles and radial deletion remove the need to restrict layouts.
noncomputable section
open scoped BigOperators Topology
namespace DotTwoBSDGoodCellTestsAssembly

open Conjectures.Bsd.SeedTests.Window in
private theorem coreScore {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℕ}
    (h : RadialScores S θ r) :
    let shift' : PPIdx → ℝ := fun q => (if q.2 then 2 else 1) * logp q.1
    let patch' (d : ℝ) := (show Set.Finite {q : PPIdx | q.1 ∈ S ∧ |d-shift' q| ≤ 1} from by
      have hs : shift' = shift := by
        funext q
        rcases q with ⟨p,b⟩
        cases b <;> first | rfl | norm_num [shift',shift,ppow]
      simpa only [hs] using (patch_finite S d)).toFinset
    let K' : ℝ → ℝ := fun d => ∑ q ∈ patch' d,
      (logp q.1 * Real.exp (-shift' q/2)) * tent (d-shift' q) *
        (2*Real.cos ((if q.2 then 2 else 1)*θ q.1))
    polyBound K' ∧ ∀ c : ℝ, c < r → ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0),
      σ*lap K' σ ≤ -(width^2)*c := by
  classical
  intro shift' patch' K'
  have hs : shift' = shift := by
    funext q
    rcases q with ⟨p,b⟩
    cases b <;> first | rfl | norm_num [shift',shift,ppow]
  have hp (d : ℝ) : patch' d = patch S d := by
    ext q
    simp only [patch', patch, Set.Finite.mem_toFinset, hs]
  have hk : K' = K S θ := by
    funext d
    dsimp only [K', K, kernel]
    rw [hp d, hs]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases q with ⟨p,b⟩
    cases b <;> first | rfl | norm_num [weight,shift,ppAngle,ppow]
  rw [hk]
  exact ⟨h.poly_K,h.lap_K⟩

theorem arithmetic_of_good_cell_tests :
    Conjectures.Bsd.SeedEc.Existence →
    (∀ (e : Conjectures.Bsd.SeedEc.Env) (r : ℕ),
      (r = 0 ∨ r = e.r ∧ e.Untwisted) →
      Conjectures.Bsd.SeedTests.Window.CellTests
        ((e.bad : Set Nat.Primes)ᶜ) e.θ e.flip r) →
    (∀ S : Set Nat.Primes, Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.KernelFacts S) →
    (by classical exact
      let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)
        (poly.eval₂ (Int.castRingHom ℂ) (((p.val : ℕ) : ℂ) ^ (-s)))⁻¹
      let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
        Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
      let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
      let IsC : WeierstrassCurve ℚ → (ℂ → ℂ) → (ℂ → ℂ) → Prop := fun E L Λ =>
        IsL E L ∧ Differentiable ℂ Λ ∧
        (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
          Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
        (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)
      let RankBound : WeierstrassCurve ℚ → Prop := fun E =>
        ∀ L : ℂ → ℂ, IsL E L → ∃ a : ℕ, analyticOrderAt L 1 = a ∧ (Module.rank ℤ E.toAffine.Point) ≤ a
      let EllipticRH : WeierstrassCurve ℚ → Prop := fun E =>
        ∀ L Λ : ℂ → ℂ, IsC E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1
      let Radial : WeierstrassCurve ℚ → Prop := fun E =>
        ∃ L : ℂ → ℂ, Euler E L ∧
          (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
          ∀ r : ℕ, (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
            ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
              c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re
      let Arithmetic : Prop :=
        ∀ E : WeierstrassCurve ℚ, E.IsElliptic → RankBound E ∧ EllipticRH E ∧ Radial E
      Arithmetic) := by
  classical
  intro hec htests hkernel lf IsL Euler IsC RankBound EllipticRH Radial Arithmetic E hE
  letI : E.IsElliptic := hE
  have hRadial : Radial E := by
    apply (Conjectures.Bsd.PortErSeparateRadial E hE).mpr
    intro r hr
    obtain ⟨e,he,hgood⟩ := Conjectures.Bsd.ClosureHwExistsEnvGeneral hec E r hr
    let A : Set Nat.Primes := ((e.bad : Set Nat.Primes)ᶜ)
    have hA : Aᶜ.Finite := by
      change (((e.bad : Set Nat.Primes)ᶜ)ᶜ).Finite
      rw [compl_compl]
      exact e.bad.finite_toSet
    have hTrace : ∀ p ∈ A, Conjectures.Bsd.SeedTests.Window.TraceAngle p (e.θ p) := by
      intro p hp
      change p ∉ e.bad at hp
      exact Conjectures.Bsd.ClosureHwEnvGoodTraceAngle e p hp
    have hCell : Conjectures.Bsd.SeedTests.Window.CellTests A e.θ e.flip r :=
      htests e r he
    have hScoreA : Conjectures.Bsd.SeedTests.Window.RadialScores A (fun p => e.angle p) r :=
      Conjectures.Bsd.ClosureHwCelltestsRadial hCell hA hTrace (hkernel A hA)
    let T : Set Nat.Primes := {p | Conjectures.Bsd.SeedTests.HW.Nice E p (e.angle p)}
    have hT : Tᶜ.Finite := by
      change ∀ᶠ p : Nat.Primes in Filter.cofinite, p ∈ T
      filter_upwards [hgood] with p hp
      exact hp.1
    let S : Set Nat.Primes := A ∩ T
    have hSA : S ⊆ A := Set.inter_subset_left
    have hST : S ⊆ T := Set.inter_subset_right
    have hS : Sᶜ.Finite := by
      change (A ∩ T)ᶜ.Finite
      rw [Set.compl_inter]
      exact hA.union hT
    have hFinite : (A \ S).Finite := hT.subset (by
      intro p hp
      change p ∈ A ∧ p ∉ S at hp
      change p ∉ T
      intro hpt
      exact hp.2 (show p ∈ S from ⟨hp.1,hpt⟩))
    have hScore := Conjectures.Bsd.ClosureHwRadialScoresCofiniteTransfer
      A S (fun p => e.angle p) r hSA hFinite hScoreA
    have hNice : ∀ p ∈ S, Conjectures.Bsd.SeedTests.HW.Nice E p (e.angle p) :=
      fun p hp => hST hp
    have hCore := Conjectures.Bsd.ClosureErCoreContinuedScores
      (S := S) (θ := fun p => e.angle p) (r := r) (E := E) hS
    obtain ⟨L,hContinued,hNZ,hEstimate⟩ := hCore (coreScore hScore) hNice
    refine ⟨L,hContinued.1,fun s hs => ⟨hContinued.2 hs,hNZ s hs⟩,?_⟩
    simpa only [logDeriv_apply] using hEstimate
  have hExist : ∃ L : ℂ → ℂ, IsL E L := (Conjectures.Bsd.LfunctionRational E).exists
  have hPair := Conjectures.Bsd.PortErRadialImpliesPair E hE hRadial hExist
  exact ⟨hPair.1,hPair.2,hRadial⟩

end DotTwoBSDGoodCellTestsAssembly
