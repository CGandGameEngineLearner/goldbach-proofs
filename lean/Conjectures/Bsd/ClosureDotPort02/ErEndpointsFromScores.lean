import Conjectures.Bsd.ClosureErCoreContinuedScores
import Conjectures.Bsd.PortErEulerHalfplaneGlue
import Conjectures.Goldbach.BsdClosureExportArithTests

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/RankCircuits/Analytic/HW/Radial.
Uses accepted CoreContinuedScores and EulerHalfplaneGlue.
Internal conditional proof: the score input remains a real geometry and mean task.
-/

noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace DotTwoBSDPrivateEr

open Conjectures.Bsd.SeedTests.Window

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

def localFactor (E : WeierstrassCurve ℚ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

theorem entire_of_scores (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hEuler : ∀ s : ℂ, 3/2 < s.re → HasProd (localFactor E s) (L s))
    (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (r : ℕ)
    (hS : Sᶜ.Finite)
    (hScore : RadialScores S θ r)
    (hNice : ∀ p ∈ S, Conjectures.Bsd.SeedTests.HW.Nice E p (θ p)) :
    (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
    (∀ c : ℝ, c < (r:ℝ) → ∀ᶠ x : ℝ in nhdsWithin (0:ℝ) (Set.Ioi 0),
      c < x * (deriv L (1+(x:ℂ)) / L (1+(x:ℂ))).re) := by
  classical
  have hCore := Conjectures.Bsd.ClosureErCoreContinuedScores
    (S := S) (θ := θ) (r := r) (E := E) hS
  obtain ⟨G,hContinued,hNZ,hEstimate⟩ := hCore (coreScore hScore) hNice
  have heq (s : ℂ) (hs : 1 < s.re) : L s = G s :=
    Conjectures.Bsd.PortErEulerHalfplaneGlue E hE L G hEuler hContinued.1
      (fun z hz => ⟨hL z,hContinued.2 hz⟩) s hs
  refine ⟨?_,?_⟩
  · intro s hs
    rw [heq s hs]
    exact hNZ s hs
  · intro c hc
    filter_upwards [hEstimate c hc,self_mem_nhdsWithin] with x hx hpos
    have hs : 1 < (1 + (x : ℂ)).re := by
      simpa using (show 0 < x from hpos)
    have hev : L =ᶠ[nhds (1 + (x : ℂ))] G :=
      ((isOpen_lt continuous_const Complex.continuous_re).eventually_mem
        (show (1 + (x : ℂ)) ∈ {s : ℂ | (1 : ℝ) < s.re} from hs)).mono fun z hz => heq z hz
    rw [hev.deriv_eq,hev.self_of_nhds]
    simpa only [logDeriv_apply] using hx

theorem radial_deficit_of_scores
    (receive : ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ r : ℕ,
      0 < r → (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
      ∃ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ),
        Sᶜ.Finite ∧ RadialScores S θ r ∧
        ∀ p ∈ S, Conjectures.Bsd.SeedTests.HW.Nice E p (θ p)) :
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
        ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
        ∀ r : ℕ, 0 < r → (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
          ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), (r:ℝ) - 1/2 < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x) := by
  classical
  intro lf IsL Euler E hE L hL r hr hRank
  obtain ⟨S,θ,hS,hScore,hNice⟩ := receive E hE r hr hRank
  have h := (entire_of_scores E hE L hL.1 hL.2 S θ r hS hScore hNice).2
  exact h ((r:ℝ)-1/2) (by linarith)

theorem strip_zero_free_of_scores
    (receive : ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      ∃ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ),
        Sᶜ.Finite ∧ RadialScores S θ 0 ∧
        ∀ p ∈ S, Conjectures.Bsd.SeedTests.HW.Nice E p (θ p)) :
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
        ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
        ∀ s : ℂ, 1 < s.re → s.re ≤ 3/2 → L s ≠ 0) := by
  classical
  intro lf IsL Euler E hE L hL s hs hupper
  obtain ⟨S,θ,hS,hScore,hNice⟩ := receive E hE
  exact (entire_of_scores E hE L hL.1 hL.2 S θ 0 hS hScore hNice).1 s hs

end DotTwoBSDPrivateEr
