import Mathlib

open MeasureTheory

namespace Conjectures.Tfc.SharedCore

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

abbrev admissibleParameters (N : ℕ) (α p q : ℝ) : Prop :=
  1 ≤ N ∧ 0 < α ∧ α < (N : ℝ) ∧
    1 + α / (N : ℝ) < p ∧ 2 * (N : ℝ) * p / ((N : ℝ) + α) < q

noncomputable abbrev kernel (N : ℕ) (α : ℝ) (z : Space N) : ℝ :=
  if z = 0 then 0 else
    Real.Gamma (((N : ℝ) - α) / 2) /
      (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α / 2)) *
      ‖z‖ ^ (α - (N : ℝ))

noncomputable abbrev riesz (N : ℕ) (α : ℝ) (ρ : Space N → ℝ) (x : Space N) : ℝ :=
  ∫ y : Space N, kernel N α (x - y) * ρ y

noncomputable abbrev density (N : ℕ) (p : ℝ) (u : Space N → ℝ) (x : Space N) : ℝ :=
  |u x|^p

noncomputable abbrev potential (N : ℕ) (α p : ℝ) (u : Space N → ℝ) (x : Space N) : ℝ :=
  riesz N α (density N p u) x

noncomputable abbrev interaction (N : ℕ) (α p : ℝ) (u : Space N → ℝ) : ℝ :=
  ∫ x : Space N, potential N α p u x * density N p u x

noncomputable abbrev localEnergy (N : ℕ) (q : ℝ) (u : Space N → ℝ) : ℝ :=
  (∫ x : Space N, |u x|^(2 : ℕ)) / 2 + (∫ x : Space N, |u x|^q) / q

noncomputable abbrev energy (N : ℕ) (α p q : ℝ) (u : Space N → ℝ) : ℝ :=
  localEnergy N q u - interaction N α p u / (2*p)

noncomputable abbrev pohozaev (N : ℕ) (α p q : ℝ) (u : Space N → ℝ) : ℝ :=
  (N : ℝ) * localEnergy N q u - ((N : ℝ)+α) * interaction N α p u / (2*p)

abbrev ownPohozaev (N : ℕ) (α p q : ℝ) (u : Space N → ℝ) : Prop :=
  MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
    ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ pohozaev N α p q u = 0

abbrev ground (N : ℕ) (α p q : ℝ) (u : Space N → ℝ) : Prop :=
  ownPohozaev N α p q u ∧
    (∀ᵐ x ∂volume, 0 ≤ u x) ∧
    (∀ᵐ x ∂volume, u x + (u x) ^ (q-1) = potential N α p u x * (u x) ^ (p-1)) ∧
    (∀ w, ownPohozaev N α p q w → energy N α p q u ≤ energy N α p q w)

abbrev translationEquivalent (N : ℕ) (u v : Space N → ℝ) : Prop :=
  ∃ a : Space N, ∀ᵐ x ∂volume, u x = v (x-a)

end Conjectures.Tfc.SharedCore

theorem Conjectures.Tfc.SharedRieszNormalization :
  (by
    classical
    exact ∀ (N : ℕ) (α : ℝ),
      let X := EuclideanSpace ℝ (Fin N)
      let K : X → ℝ := fun z =>
        if z = 0 then 0 else
          Real.Gamma (((N : ℝ) - α) / 2) /
            (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α / 2)) *
            ‖z‖ ^ (α - (N : ℝ))
      (∀ z : X, K (-z) = K z) ∧
      (∀ (t : ℝ), 0 < t → ∀ z : X, K (t • z) = t ^ (α - (N : ℝ)) * K z)) := by
  intro N α
  change (∀ z : SharedCore.Space N, SharedCore.kernel N α (-z) = SharedCore.kernel N α z) ∧
    (∀ (t : ℝ), 0 < t → ∀ z : SharedCore.Space N,
       SharedCore.kernel N α (t • z) = t ^ (α - (N : ℝ)) * SharedCore.kernel N α z)
  constructor
  · intro z
    simp [SharedCore.kernel]
  · intro t ht z
    by_cases hz : z = 0
    · simp [hz, SharedCore.kernel]
    · have htz : t • z ≠ 0 := smul_ne_zero ht.ne' hz
      simp only [SharedCore.kernel, if_neg htz, if_neg hz, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht, Real.mul_rpow ht.le (norm_nonneg z)]
      ring


open MeasureTheory Classical

namespace Conjectures.Tfc.SharedVariational

open Conjectures.Tfc.SharedCore (Space interaction)

noncomputable section

abbrev squareMoment {N : ℕ} (u : Space N → ℝ) : ℝ := ∫ x, |u x|^(2:ℕ)

abbrev powerMoment {N : ℕ} (q : ℝ) (u : Space N → ℝ) : ℝ := ∫ x, |u x|^q

abbrev digamma (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x

abbrev centered {N : ℕ} (u : Space N → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂volume, u x = f ‖x‖)

abbrev capFeasible (N : ℕ) (α p : ℝ) (u : Space N → ℝ) : Prop :=
  MemLp u 2 volume ∧ (∀ᵐ x ∂volume, |u x| ≤ 1) ∧
  ¬(u =ᵐ[volume] (fun _ => 0)) ∧
  (N:ℝ)*squareMoment u/2-((N:ℝ)+α)*interaction N α p u/(2*p)=0

abbrev capMin (N : ℕ) (α p : ℝ) (u : Space N → ℝ) : Prop :=
  capFeasible N α p u ∧ ∀ w, capFeasible N α p w →
    squareMoment u/2-interaction N α p u/(2*p) ≤ squareMoment w/2-interaction N α p w/(2*p)

abbrev criticalExponent (N : ℕ) (α p : ℝ) : ℝ := 2*(N:ℝ)*p/(N+α)

abbrev peakParameters (q p α M : ℝ) : ℝ × ℝ := (M^(2-q), M^((q-2*p)/α))

abbrev peakRoot {N : ℕ} (M ℓ : ℝ) (u₀ : Space N → ℝ) (x : Space N) : ℝ := u₀ (ℓ • x)/M

abbrev criticalBubble (N : ℕ) (α p : ℝ) (x : Space N) : ℝ :=
  let c₀ := Real.Gamma (((N:ℝ)-α)/2)/((2:ℝ)^α*Real.Gamma (((N:ℝ)+α)/2))
  let a₀ := c₀^(-1/α)
  (1+‖x‖^2/a₀^2)^(-((N:ℝ)+α)/(2*p))

abbrev normalizedRoot (N : ℕ) (q : ℝ) (a : Space N) (u : Space N → ℝ) (x : Space N) : ℝ :=
  let A := squareMoment u
  let B := powerMoment q u
  let c := (A/B)^(q-2)⁻¹
  let r := (c^(2:ℕ)*A)^((N:ℝ)⁻¹)
  c*u (a+r • x)

abbrev normalizedDensity (N : ℕ) (p : ℝ) (a : Space N) (u : Space N → ℝ) (x : Space N) : ℝ :=
  let A := squareMoment u
  let B := powerMoment (2*p) u
  let m := 2/p
  let c := (A/B)^(1/(2-m))
  let d := (1/(c^2*B))^(1/(N:ℝ))
  c*|u (a+d⁻¹ • x)|^p

namespace Critical

abbrev surface (N : ℕ) :=
  (N : ℝ)*(volume (Metric.ball (0 : (Space N)) 1)).toReal

abbrev finitePartConstant (N : ℕ) :=
  -(digamma ((N : ℝ)/2)+digamma 1)/2-Real.log 2

abbrev twoMoment (N : ℕ) :=
  fun (m : ℝ) (f : (Space N) → ℝ) => AEMeasurable f volume ∧ (∀ᵐ x ∂volume, 0 ≤ f x) ∧
      (∫ x : (Space N), |f x|^m)=1 ∧ (∫ x : (Space N), |f x|^2)=1

abbrev nearEnergy (N : ℕ) :=
  fun (f : (Space N) → ℝ) => ∫⁻ z : (Space N), if 0<‖z‖ ∧ ‖z‖<1 then
      ENNReal.ofReal (‖z‖^(-(N : ℝ))*(∫ x : (Space N), |f (x-z)-f x|^2)) else 0

abbrev energy (N : ℕ) :=
  fun (f : (Space N) → ℝ) => (finitePartConstant N)*(∫ x : (Space N), |f x|^2) - ((nearEnergy N) f).toReal/(2*(surface N)) +
      (∫ z : (Space N), if 1 < ‖z‖ then ‖z‖^(-(N : ℝ))*(∫ x : (Space N), f x*f (x-z)) else 0)/(surface N)

abbrev maximizer (N : ℕ) :=
  fun (m : ℝ) (f : (Space N) → ℝ) => (twoMoment N) m f ∧ centered f ∧ (nearEnergy N) f ≠ ⊤ ∧
      (∀ g, (twoMoment N) m g → (nearEnergy N) g ≠ ⊤ → (energy N) g ≤ (energy N) f)

end Critical

namespace MixedLog

abbrev fourier (N : ℕ) :=
  fun (f : (Space N) → ℝ) (ξ : (Space N)) =>
      let g := fun x : (Space N) => ((f x : ℝ) : ℂ);
      if h : MemLp g 2 volume then
        ((2*Real.pi)^(-(N : ℝ)/2) : ℝ) •
          ((Lp.fourierTransformₗᵢ (Space N) ℂ (h.toLp g)) ((2*Real.pi)⁻¹ • ξ)) else 0

abbrev proper (N : ℕ) :=
  fun (t : ℝ) (f : (Space N) → ℝ) =>
      Integrable (fun ξ => Real.log ‖ξ‖ * ‖(fourier N) f ξ‖^2) volume ∧
      (t≠0 → Integrable (fun x => (f x)^2*Real.log (f x)) volume)

abbrev energy (N : ℕ) :=
  fun (t : ℝ) (f : (Space N) → ℝ) => (∫ ξ : (Space N), -Real.log ‖ξ‖ * ‖(fourier N) f ξ‖^2)
      - t*(∫ x : (Space N), (f x)^2*Real.log (f x))

abbrev maximizer (N : ℕ) (m : ℝ) :=
  fun (t : ℝ) (f : (Space N) → ℝ) => (Critical.twoMoment N m) f ∧ centered f ∧ (proper N) t f ∧
      (∀ g, (Critical.twoMoment N m) g → (proper N) t g → (energy N) t g ≤ (energy N) t f)

end MixedLog

namespace LogVariance

abbrev surface :=
  4*Real.pi

abbrev finitePartConstant :=
  -(digamma (3/2)+digamma 1)/2-Real.log 2

abbrev weight :=
  fun x : (Space 3) => 1+Real.log (2+‖x‖)

abbrev nearEnergy :=
  fun (f : (Space 3) → ℝ) => ∫⁻ z : (Space 3), if 0<‖z‖ ∧ ‖z‖<1 then
      ENNReal.ofReal (‖z‖^(-(3:ℝ))*(∫ x : (Space 3), (f (x+z)-f x)^2)) else 0

abbrev area :=
  fun (f : (Space 3) → ℝ) => ∫ x : (Space 3), (f x)^2

abbrev entropy :=
  fun (f : (Space 3) → ℝ) => ∫ x : (Space 3), (f x)^2*Real.log (f x)

abbrev logMoment :=
  fun (f : (Space 3) → ℝ) => ∫ x : (Space 3), (f x*Real.log (f x))^2

abbrev energy :=
  fun (f : (Space 3) → ℝ) => finitePartConstant*area f-(nearEnergy f).toReal/(2*surface) +
      (∫ z : (Space 3), if 1 < ‖z‖ then ‖z‖^(-(3:ℝ))*(∫ x : (Space 3), f x*f (x+z)) else 0)/surface

abbrev admissible :=
  fun (f : (Space 3) → ℝ) => AEMeasurable f volume ∧ (∀ᵐ x ∂volume, 0 ≤ f x) ∧
      nearEnergy f≠⊤ ∧ Integrable (fun x => weight x*(f x)^2) volume ∧ area f=1 ∧ entropy f=0 ∧
      Integrable (fun x => (f x*Real.log (f x))^2) volume

abbrev objective :=
  fun (s : ℝ) (f : (Space 3) → ℝ) => energy f-s*logMoment f/2

abbrev supremum :=
  fun (s : ℝ) => sSup {a : ℝ | ∃ f, admissible f ∧ a=objective s f}

abbrev maximizer :=
  fun (s : ℝ) (f : (Space 3) → ℝ) => admissible f ∧ centered f ∧ (∀ g, admissible g → objective s g ≤ objective s f)

end LogVariance

end

end Conjectures.Tfc.SharedVariational
