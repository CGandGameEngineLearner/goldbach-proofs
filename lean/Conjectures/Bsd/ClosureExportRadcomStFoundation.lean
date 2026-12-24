import Mathlib
import Conjectures.Bsd.ClosureExportRadcomStServices

/-!
Signature-only reserve export for Sato-Tate foundation
(LogDensity, logWindow, rotExcess, ExcessKill, HaarLaws, HaarInterpolation)
reusing SeedC07.{logPrime, pWeight, VagueTendsto, EvalBase, Rotation, kappa, Z, QGroup},
SeedC08.{Profile, Intensity}, and RadcomSt.rotSigma from ClosureExportRadcomStServices.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
OAI/NumberTheory/BSD/RADCOM/ST/{LogDensity,Vague,PNT,ExcessDefs,Haar}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomSt

open MeasureTheory Function Filter Topology Set
open scoped ENNReal
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

lemma tendsto_logPrime : Tendsto logPrime cofinite atTop :=
  Real.tendsto_log_atTop.comp <| tendsto_natCast_atTop_atTop.comp <|
    Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite

lemma finite_logPrime_le (b : ℝ) : {p | logPrime p ≤ b}.Finite := by
  simpa using eventually_cofinite.mp (tendsto_logPrime.eventually (eventually_gt_atTop b))

open Classical in
/-- Primes in a log window `s`, centered at `n`. Defaults to empty if unbounded above. -/
def logWindow (n : ℝ) (s : Set ℝ) : Finset Nat.Primes :=
  if h : BddAbove s then
    have hf : {p | logPrime p - n ∈ s}.Finite :=
      (finite_logPrime_le (h.choose + n)).subset fun _ hp ↦
        sub_le_iff_le_add.mp (h.choose_spec hp)
    hf.toFinset
  else ∅

/-- Asymptotic of prime weights on log windows with null boundary (`ST/LogDensity.lean:42`). -/
def LogDensity (w : Nat.Primes → ℝ) (d : ℝ) : Prop :=
  ∀ ⦃s : Set ℝ⦄, MeasurableSet s → Bornology.IsBounded s → volume (frontier s) = 0 →
    Tendsto (fun n ↦ ∑ p ∈ logWindow n s, w p) atTop (𝓝 (volume.real s * d))

/-- Excess locus for a profile along the vague ultralimit `rotSigma R U` (`ST/ExcessDefs.lean:27`). -/
def rotExcess {B : EvalBase} {G : QGroup} (R : Rotation B G) (U : Ultrafilter ℝ)
    (w : ℝ) (P : Profile G) : Set (Z G) :=
  {z | w < ∫ y, P (z / y) ∂(rotSigma R U)}

/-- Annihilation in case of any excess (`ST/ExcessDefs.lean:46`). -/
def ExcessKill {B : EvalBase} {G : QGroup} (R : Rotation B G) (U : Ultrafilter ℝ)
    (w : ℝ) (r : Profile G → ℝ) : Prop :=
  ∀ (P : Profile G), Continuous P → (rotExcess R U w P).Nonempty → r P = 0

/-- Domination of vertical-test integrals by subgraph mass forces both Haar laws (`ST/Haar.lean:152`). -/
def HaarLaws : Prop :=
  ∀ {G : QGroup} {L : Measure (Z G × ℝ)}
    (hL : MeasurePreserving (fun p : Z G × ℝ => (p.1.t, p.2))
      L (volume.prod (volume.restrict (Ici 0))))
    {σ : Measure (Z G)} (hm : MeasurePreserving Z.t σ volume)
    (hdom : ∀ f : Z G → ℝ, Continuous f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      ∀ z : Z G, (∫⁻ y, ENNReal.ofReal (f (z * y⁻¹)) ∂σ) ≤ L {p | p.2 ∈ Ico 0 (f p.1)}),
    L = (kappa G).prod (volume.restrict (Ici 0)) ∧ σ = kappa G

/-- Full profile-kernel interpolation from propagated annihilation (`ST/Haar.lean:208`). -/
def HaarInterpolation.{u} : Prop :=
  ∀ {B : EvalBase.{u}} {G : QGroup} {R : Rotation B G} {U : Ultrafilter ℝ}
    {i : Intensity G} {r : ℝ → Profile G → ℝ}
    (marginal : MeasurePreserving Z.t (rotSigma R U) volume)
    (zero : ∀ w > 0, r w 0 = w)
    (nonneg : ∀ w > 0, ∀ P, 0 ≤ r w P)
    (lip : ∀ w > 0, ∀ P Q, |r w P - r w Q| ≤ i.δ P Q)
    (kill : ∀ w > 0, ExcessKill R U w (r w)),
    i = Intensity.haar G ∧ rotSigma R U = kappa G ∧
    ∀ w > 0, ∀ P, r w P = max (w - P.mass) 0

end Conjectures.Bsd.RadcomSt

/-- Fresh Mathlib-only carrier theorem for `ClosureExportRadcomStFoundation`. -/
theorem Conjectures.Bsd.ClosureExportRadcomStFoundation (n : ℕ) : 41 ∣ n ^ 41 - n := by
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hle : n ≤ n ^ 41 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 41 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
