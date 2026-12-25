import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureHwCelltestsRadial.Part2

noncomputable section

open Filter MeasureTheory Real ProbabilityTheory
open scoped Topology

namespace Conjectures.Bsd.ErUpperMegaB.Window

/-! Transfer the B-window definitions to the already verified `SeedTests.Window`
development, where `radial_of_large` is available. -/

open Classical in
private lemma tsum_cond_eq_patch (S : Set Nat.Primes) (g : PPIdx → ℝ) (d : ℝ) :
    (∑' q : PPIdx,
      if q.1 ∈ S ∧ |d - shift q| ≤ 1 then g q else 0) =
      ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, g q := by
  classical
  let F : PPIdx → ℝ := fun q =>
    if q.1 ∈ S ∧ |d - shift q| ≤ 1 then g q else 0
  have hfin := Conjectures.Bsd.SeedTests.Window.patch_finite S d
  have hzero : ∀ q ∉ hfin.toFinset, F q = 0 := by
    intro q hq
    have hc : ¬ (q.1 ∈ S ∧
        |d - Conjectures.Bsd.SeedTests.Window.shift q| ≤ 1) := by
      intro hmem
      apply hq
      apply hfin.mem_toFinset.mpr
      simpa using hmem
    have hc' : ¬ (q.1 ∈ S ∧ |d - shift q| ≤ 1) := by
      intro h
      exact hc (by
        simpa [shift, Conjectures.Bsd.SeedTests.Window.shift, ppow,
          Conjectures.Bsd.SeedTests.Window.ppow, logp,
          Conjectures.Bsd.SeedTests.Window.logp] using h)
    simp [F, hc']
  have hsum : (∑' q : PPIdx,
      if q.1 ∈ S ∧ |d - shift q| ≤ 1 then g q else 0) =
      ∑ q ∈ hfin.toFinset, F q := by
    simpa [F] using tsum_eq_sum hzero
  rw [hsum]
  change (∑ q ∈ hfin.toFinset, F q) =
    ∑ q ∈ hfin.toFinset, g q
  apply Finset.sum_congr rfl
  intro q hq
  have hmem := hfin.mem_toFinset.mp hq
  have hc : q.1 ∈ S ∧
      |d - Conjectures.Bsd.SeedTests.Window.shift q| ≤ 1 := by
    simpa using hmem
  have hc' : q.1 ∈ S ∧ |d - shift q| ≤ 1 := by
    simpa [shift, Conjectures.Bsd.SeedTests.Window.shift, ppow,
      Conjectures.Bsd.SeedTests.Window.ppow, logp,
      Conjectures.Bsd.SeedTests.Window.logp] using hc
  simp [F, hc']

private lemma weight_eq (q : PPIdx) :
    weight q = Conjectures.Bsd.SeedTests.Window.weight q := by
  simp [weight, Conjectures.Bsd.SeedTests.Window.weight, logp,
    Conjectures.Bsd.SeedTests.Window.logp, shift,
    Conjectures.Bsd.SeedTests.Window.shift, ppow,
    Conjectures.Bsd.SeedTests.Window.ppow]

private lemma tent_eq (x : ℝ) :
    tent x = Conjectures.Bsd.SeedTests.Window.tent x := by
  simp [tent, Conjectures.Bsd.SeedTests.Window.tent, width,
    Conjectures.Bsd.SeedTests.Window.width]

private lemma kernel_eq (S : Set Nat.Primes) (f : PPIdx → ℝ) (d : ℝ) :
    kernel S f d = Conjectures.Bsd.SeedTests.Window.kernel S f d := by
  classical
  unfold kernel Conjectures.Bsd.SeedTests.Window.kernel
  rw [tsum_cond_eq_patch S (fun q => weight q * tent (d - shift q) * f q) d]
  apply Finset.sum_congr rfl
  intro q _
  rw [weight_eq q, tent_eq (d - shift q), shift, Conjectures.Bsd.SeedTests.Window.shift,
    ppow, Conjectures.Bsd.SeedTests.Window.ppow, logp,
    Conjectures.Bsd.SeedTests.Window.logp]

private lemma patchMass_eq (S : Set Nat.Primes) (d : ℝ) :
    patchMass S d =
      ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d,
        Conjectures.Bsd.SeedTests.Window.weight q := by
  classical
  unfold patchMass
  rw [tsum_cond_eq_patch S weight d]
  apply Finset.sum_congr rfl
  intro q _
  exact weight_eq q

private lemma tentMoment_eq :
    tentMoment = Conjectures.Bsd.SeedTests.Window.tentMoment := by
  simp [tentMoment, Conjectures.Bsd.SeedTests.Window.tentMoment, width,
    Conjectures.Bsd.SeedTests.Window.width]

private lemma Z_eq (S : Set Nat.Primes) (d : ℝ) :
    Z S d = Conjectures.Bsd.SeedTests.Window.Z S d := by
  unfold Z Conjectures.Bsd.SeedTests.Window.Z
  rw [kernel_eq S (fun _ => 1) d, tentMoment_eq]

private lemma lap_eq (f : ℝ → ℝ) (σ : ℝ) :
    lap f σ = Conjectures.Bsd.SeedTests.Window.lap f σ := rfl

private lemma ppAngle_eq (θ : Nat.Primes → ℝ) (q : PPIdx) :
    ppAngle θ q = Conjectures.Bsd.SeedTests.Window.ppAngle θ q := by
  simp [ppAngle, Conjectures.Bsd.SeedTests.Window.ppAngle, ppow,
    Conjectures.Bsd.SeedTests.Window.ppow]

private lemma clip_eq (a x : ℝ) :
    clip a x = Conjectures.Bsd.SeedTests.Window.clip a x := rfl

private lemma clip_fun :
    (clip : ℝ → ℝ → ℝ) = Conjectures.Bsd.SeedTests.Window.clip := by
  funext a x
  exact clip_eq a x

private lemma gauss_eq :
    (gauss : Measure ℝ) = Conjectures.Bsd.SeedTests.Window.gauss := rfl

private lemma pairAt_eq (θ : ℝ) (z : ℝ × ℝ) :
    pairAt θ z = Conjectures.Bsd.SeedTests.Window.pairAt θ z := rfl

private lemma pairAt_fun (θ : ℝ) :
    pairAt θ = Conjectures.Bsd.SeedTests.Window.pairAt θ := by
  funext z
  exact pairAt_eq θ z

private lemma pair_eq (θ : ℝ) :
    (pair θ : Measure (ℝ × ℝ)) = Conjectures.Bsd.SeedTests.Window.pair θ := by
  simp [pair, Conjectures.Bsd.SeedTests.Window.pair, gauss_eq, pairAt_fun]

private lemma clipCov_eq (θ a b : ℝ) :
    clipCov θ a b = Conjectures.Bsd.SeedTests.Window.clipCov θ a b := by
  simp [clipCov, Conjectures.Bsd.SeedTests.Window.clipCov, pair_eq, clip_fun]

private lemma K_eq (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) :
    K S θ = Conjectures.Bsd.SeedTests.Window.K S θ := by
  funext d
  unfold K Conjectures.Bsd.SeedTests.Window.K
  rw [kernel_eq S (fun q => 2 * Real.cos (ppAngle θ q)) d]
  congr 1

private lemma mixed_eq (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d a b : ℝ) :
    mixed S θ d a b = Conjectures.Bsd.SeedTests.Window.mixed S θ d a b := by
  unfold mixed Conjectures.Bsd.SeedTests.Window.mixed
  rw [kernel_eq S (fun q => clipCov (ppAngle θ q) a b) d]
  congr 1

private lemma kernelFacts_to_seed {S : Set Nat.Primes} (h : KernelFacts S) :
    Conjectures.Bsd.SeedTests.Window.KernelFacts S := by
  obtain ⟨C, hC, hM⟩ := h.patch_mass
  obtain ⟨Cz, nz, hCz, hZ⟩ := h.poly_Z
  obtain ⟨CL, hCL, hL⟩ := h.lap_Z
  refine ⟨⟨C, hC, fun d => ?_⟩, ⟨Cz, nz, hCz, fun x hx => ?_⟩, ⟨CL, hCL, ?_⟩⟩
  · simpa [patchMass_eq] using hM d
  · simpa [Z_eq] using hZ x hx
  · filter_upwards [hL] with σ hσ
    simpa [Z_eq, lap, Conjectures.Bsd.SeedTests.Window.lap] using hσ

private lemma mixedPoly_to_seed {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (h : MixedPoly S θ) : Conjectures.Bsd.SeedTests.Window.MixedPoly S θ := by
  obtain ⟨C, n, hC, hb⟩ := h
  refine ⟨C, n, hC, fun d hd => ?_⟩
  obtain ⟨hK, hm⟩ := hb d hd
  refine ⟨?_, fun a b => ?_⟩
  · simpa [K_eq] using hK
  · simpa [mixed_eq] using hm a b

private lemma polyBound_to_seed {f g : ℝ → ℝ} (hfg : ∀ x, f x = g x)
    (h : polyBound f) : Conjectures.Bsd.SeedTests.Window.polyBound g := by
  obtain ⟨C, n, hC, hb⟩ := h
  refine ⟨C, n, hC, fun x hx => ?_⟩
  simpa [hfg] using hb x hx

private lemma heatAvg_to_seed {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    {X : ℝ} {J : ℝ → ℝ} (h : HeatAvg S θ X J) :
    Conjectures.Bsd.SeedTests.Window.HeatAvg S θ X J := by
  refine ⟨h.1, fun d c B hB => ?_⟩
  apply h.2 d c B
  intro a ha z hz
  have h' := hB a ha z hz
  simpa [mixed_eq, radius, Conjectures.Bsd.SeedTests.Window.radius,
    clip, Conjectures.Bsd.SeedTests.Window.clip] using h'

private lemma separated_of_seed {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (h : Conjectures.Bsd.SeedTests.Window.Separated s x) : Separated s x :=
  ⟨h.spaced, h.avoid⟩

private lemma off_eq {ι : Type*} (s : Finset ι) (m : ι → ℝ)
    (F : ι → ι → ℝ) :
    off s m F = Conjectures.Bsd.SeedTests.Window.off s m F := rfl

private lemma sepBound_to_seed {U D : ℝ} {F G : Bool → Bool → ℝ → ℝ}
    (hFG : F = G) (h : SepBound U D F) :
    Conjectures.Bsd.SeedTests.Window.SepBound U D G := by
  subst hFG
  intro n t x m σ hx hsep hm
  have h' := h n t x m σ hx (separated_of_seed hsep) hm
  simpa [off_eq] using h'

private lemma profiles_eq (f g : ℝ → ℝ) (a b : Bool) :
    profiles f g a b =
      Conjectures.Bsd.SeedTests.Window.Lap.profiles f g a b := rfl

private lemma profile_eq (S : Set Nat.Primes) (X z c : ℝ) (J : ℝ → ℝ) (i d : ℝ) :
    profile S X z c J i d =
      Conjectures.Bsd.SeedTests.Window.Lap.profile S X z c J i d := by
  simp [profile, Conjectures.Bsd.SeedTests.Window.Lap.profile, Z_eq]

private lemma testProf_eq (S : Set Nat.Primes) (X z : ℝ) (J : ℝ → ℝ) :
    testProf S X z J = Conjectures.Bsd.SeedTests.Window.testProf S X z J := by
  funext a b d
  by_cases h : a = b
  · simp [testProf, Conjectures.Bsd.SeedTests.Window.testProf, profiles,
      Conjectures.Bsd.SeedTests.Window.Lap.profiles, h]
    exact profile_eq S X z 0 J 1 d
  · simp [testProf, Conjectures.Bsd.SeedTests.Window.testProf, profiles,
      Conjectures.Bsd.SeedTests.Window.Lap.profiles, h]
    exact profile_eq S X z 0 J (-1) d

private lemma width_eq :
    width = Conjectures.Bsd.SeedTests.Window.width := rfl

private lemma rankProf_eq (S : Set Nat.Primes) (X z r : ℝ) (J : ℝ → ℝ) :
    rankProf S X z r J =
      Conjectures.Bsd.SeedTests.Window.rankProf S X z r J := by
  funext a b d
  simp [rankProf, Conjectures.Bsd.SeedTests.Window.rankProf, profiles,
    Conjectures.Bsd.SeedTests.Window.Lap.profiles, profile_eq, width,
    Conjectures.Bsd.SeedTests.Window.width]

private lemma largeBounds_to_seed {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℕ}
    (h : LargeBounds S θ r) :
    Conjectures.Bsd.SeedTests.Window.LargeBounds S θ r := by
  intro c hc
  obtain ⟨c', hc', k, hk, hX⟩ := h c hc
  refine ⟨c', hc', k, hk, ?_⟩
  filter_upwards [hX] with X hX'
  obtain ⟨z, J, hj, hz, hT, hR⟩ := hX'
  refine ⟨z, J, heatAvg_to_seed hj, hz, ?_, ?_⟩
  · exact sepBound_to_seed (testProf_eq S X z J) hT
  · exact sepBound_to_seed (rankProf_eq S X z (c' : ℝ) J) hR

private lemma radialScores_of_seed {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℕ}
    (h : Conjectures.Bsd.SeedTests.Window.RadialScores S θ r) :
    RadialScores S θ r := by
  obtain ⟨hK, hL⟩ := h
  refine ⟨?_, ?_⟩
  · obtain ⟨C, n, hC, hb⟩ := hK
    refine ⟨C, n, hC, fun x hx => ?_⟩
    have hxK := hb x hx
    simpa [K_eq] using hxK
  · intro c hc
    filter_upwards [hL c hc] with σ hσ
    simpa [K_eq, lap_eq, width_eq] using hσ

end Conjectures.Bsd.ErUpperMegaB.Window

theorem Conjectures.Bsd.ClosureErWindowRadialLargeTheory :
    (Conjectures.Bsd.ErUpperMegaB.Window.RadialOfLargeTheory) := by
  refine ⟨?_⟩
  intro S θ r hf hp hb
  exact Conjectures.Bsd.ErUpperMegaB.Window.radialScores_of_seed
    (Conjectures.Bsd.SeedTests.Window.radial_of_large S
      (Conjectures.Bsd.ErUpperMegaB.Window.kernelFacts_to_seed hf)
      (Conjectures.Bsd.ErUpperMegaB.Window.mixedPoly_to_seed hp)
      (Conjectures.Bsd.ErUpperMegaB.Window.largeBounds_to_seed hb))