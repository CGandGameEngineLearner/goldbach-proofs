import Conjectures.Erdos.P388.Part083
import Conjectures.Erdos.P388.Part086
import Conjectures.Erdos.P388.Part087
import Conjectures.Erdos.P388.Part089

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.HighLabelsPrimes
section FileHighLabelsPrimes
section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

open Filter Final IntegerProxy.PrimeTransport

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} {C η : ℝ}

theorem chosen_primes {Axis : Type} [Fintype Axis] (P : Plan U γ)
    (R : Tuning Axis) (hs : PairShape x k y l M)
    (hω : 0 < ω) (hC : 1 ≤ C) (hη : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop, ∀ E,
      Frame P (x n) (k n) (y n) (l n) (M n) ω E →
      ∃ S : Finset ℕ,
        R.Selected (C*M n) A (gcdNat (x n) (k n) (y n) (l n)) S ∧
        P.Lifts (x n) (k n) (y n) (l n) (M n) ω η R.s S ∧
        (∀ i, axisCost (x n) (y n) (M n) i ≤ R.K⁻¹) := by
  obtain ⟨A,hA,hp⟩ := R.select (U+1)
  have hc := zero_lt_one.trans_le hC
  have ha := zero_lt_one.trans_le hA
  have hu := P.U_pos
  have ht := (hs.mass_large.const_mul_atTop hc).eventually hp
  have hs' : 0 < R.s := lt_of_lt_of_le (by norm_num : 0 < 10^6) R.s_lo
  refine ⟨A,hA,?_⟩
  filter_upwards [ht, P.axis_eventually (ω:=ω) hs R.K_pos,
    P.lifts_eventually hs hω hη (show 0 < 2*A*C by positivity) hs'] with n hwin hax hl
  intro E h
  have hm := le_mul_of_one_le_left h.mass.le hC
  have hd := h.gcd_log_le.trans (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ U+1))
  have sel := hwin _ (gcdNat_pos (x n) (k n) (y n) (l n)) hd
  refine ⟨_,sel,hl E h _ ?_,hax E h⟩
  intro p he
  obtain ⟨h1,h2⟩ := sel.window p he
  refine ⟨(hm.trans (le_mul_of_one_le_left (mul_pos hc h.mass).le hA)).trans_lt h1,?_⟩
  rw [mul_assoc (2*A)]
  exact h2

theorem high_selection (P : Plan U γ) (R : Tuning (Col (P.maxDigits ω)))
    (hs : PairShape x k y l M) (hω : 0 < ω) (hC : 1 ≤ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop, ∀ E,
      Frame P (x n) (k n) (y n) (l n) (M n) ω E →
      ∃ S : Finset ℕ,
        R.Selected (C*M n) A (gcdNat (x n) (k n) (y n) (l n)) S ∧
        P.Lifts (x n) (k n) (y n) (l n) (M n) ω (exp (-390*R.X)) R.s S ∧
        (∀ i, axisCost (x n) (y n) (M n) i ≤ R.K⁻¹) :=
  P.chosen_primes R hs hω hC (exp_pos _)

end Consecutive.Elim.Plan
end
end
end FileHighLabelsPrimes

-- Runs.HighLabelsReady
section FileHighLabelsReady
section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

open Filter Final NumberField IntegerProxy.PrimeTransport

structure Prepared (P : Plan U γ) (x k y l : ℕ) (M ω E H A : ℝ)
    (R : Tuning (Col (P.Digits x k y l M ω))) (S : Finset ℕ)
    (z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ) : Prop where
  frame : P.Frame x k y l M ω E
  family : P.Labels x k y l M ω z
  selected : R.Selected H A (gcdNat x k y l) S
  lifts : P.Lifts x k y l M ω (exp (-390*R.X)) R.s S
  targets : ∀ j i, |(z j i : ℝ)| ≤ exp (2*H/R.K)
  helpers : ∀ p ∈ S, ∀ j i, |((P.table k l).lift (p^R.s) (z j) i : ℝ)| ≤
    exp (exp (-390*R.X)*H)

variable {C H A : ℝ} {S : Finset ℕ}

theorem Frame.prepare (h : P.Frame x k y l M ω E)
    {R : Tuning (Col (P.maxDigits ω))}
    (hh : M ≤ H) (hω : ω ≤ R.K⁻¹)
    (sel : R.Selected H A (gcdNat x k y l) S)
    (lifts : P.Lifts x k y l M ω (exp (-390*R.X)) R.s S)
    (hc : ∀ i, axisCost x y M i ≤ R.K⁻¹) :
    ∃ z, P.Prepared x k y l M ω E H A (R.restrict h.embed) S z := by
  obtain ⟨z,F⟩ := h.exists_labels
  refine ⟨z,h,F,sel.restrict h.embed,lifts,h.target_small F hh R.K_pos hc hω,?_⟩
  intro p hp j i
  exact (lifts.tiny h (exp_pos _).le hp (z j) i).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (exp_pos _).le))

section Uniform

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ}

theorem prepare_eventually (P : Plan U γ) (R : Tuning (Col (P.maxDigits ω)))
    (hs : PairShape x k y l M) (hω : 0 < ω) (hc : ω ≤ R.K⁻¹) (hC : 1 ≤ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop, ∀ E,
      ∀ h : Frame P (x n) (k n) (y n) (l n) (M n) ω E,
      ∃ S z, P.Prepared (x n) (k n) (y n) (l n) (M n) ω E (C*M n) A
        (R.restrict h.embed) S z := by
  obtain ⟨A,hA,ha⟩ := P.high_selection R hs hω hC
  refine ⟨A,hA,?_⟩
  filter_upwards [ha] with n hn
  intro E h
  obtain ⟨S,sel,L,hx⟩ := hn E h
  exact ⟨S, h.prepare (le_mul_of_one_le_left h.mass.le hC) hc sel L hx⟩

end Uniform

namespace Prepared

variable {R : Tuning (Col (P.Digits x k y l M ω))}
  {z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ}
  (D : P.Prepared x k y l M ω E H A R S z)

abbrev params := D.selected.band.params (Rectangle (P.widths k l))

include D

theorem integral :
    Integral D.params (points (P.table k l) z S R.s) :=
  integral_points D.selected.band D.family D.selected.exclude D.targets D.helpers

theorem obstruction (K : Type) [Field K] [NumberField K] (i j t : ℕ) :
    ∀ᶠ T : ℕ in atTop, IsEmpty
      (Price.Readout.Plan D.params T
        (fun a r => (points (P.table k l) z S R.s a r : 𝓞 K))
        (integralMod K D.params) S i j t) :=
  high_obstruction K D.selected D.family D.targets D.helpers i j t

end Prepared

end Consecutive.Elim.Plan
end
end
end FileHighLabelsReady

-- Runs.ProjIntegral
section FileProjIntegral
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial NumberField
open Consecutive.Decode Consecutive.IntegerProxy Consecutive.Price.Readout
open OAI.NumberTheory.Transcendence.PolyAction

variable {P : ProbeParameters} {K σ : Type} [Field K]

abbrev probeRows (P : ProbeParameters) (K : Type) [Field K] (I : Bool → Finset (σ →₀ ℕ))
    (q : MvPolynomial σ ℤ) (T J : ℕ) (z : P.I × P.Target → σ → ℤ) :
    Rows P (Row I) (Mon σ J) (𝓞 K) :=
  Rank.Moving.ordinary (P:=P) K J T I q z

theorem probeRows_apply {I : Bool → Finset (σ →₀ ℕ)}
    (q : MvPolynomial σ ℤ) (T J : ℕ) (z : P.I × P.Target → σ → ℤ)
    (i : P.I × P.Target) (a : Bool) :
    probeRows P K I q T J z i a =
      (Decode.probe J I (IntegerProbe.factor q T J) (z i) a).map (Int.castRingHom _) := rfl

end Consecutive.HighLabels
end
end
end FileProjIntegral

-- Runs.ProjCertified
section FileProjCertified
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial NumberField Filter OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Detect Consecutive.Final Consecutive.IntegerProbe
open Consecutive.Decode Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open Consecutive.Price.Readout OAI.NumberTheory.Transcendence.PolyAction

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {m b T j A k l N C₀ W₀ B B' L J e k₀ θ d : ℕ}
  {len : Entry (Index L J) → ℕ}
  {c : Bool → ℝ} {v : Entry (Index L J) → ℝ}
  {δ U γ Δ g δ₀ ω rs qs R G ρ b₀ H : ℝ}
  {X h : Bool → ℕ} {u : Λ → Bool → ℤ} {x : Λ → Col len → ℤ}
  {tuning : Tuning (Col len)} {S : Finset ℕ}

theorem Supply.certified_grid (K : Type) [Field K]
    (sp : Supply δ m A b C₀ W₀ e k₀)
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v)
    (F : Family (grid L J k l b B B' (movingLeading e k l N)) len d X u θ x)
    (band : tuning.Band H S) (hs' : tuning.s = m+1)
    (hd : 0 < d) (ht : ∀ t, eval (node X u t) (movingLeading e k l N) ≠ 0)
    (hw : ∀ i, 0 < weights len c ω i) (hw' : ∀ i, weights len c ω i ≤ 1)
    (hu : Function.Injective u) (hb : ∀ t i, |u t i| ≤ (h i : ℤ))
    (hs : spanCost (weights len c ω) axis (boxes X h) ≤ b₀)
    (pl : Plan (Γ Δ e k l N c) g (movingCap A e C₀ W₀ δ U G R) b₀ ρ)
    (hT : 1 ≤ ρ*T) (hsize : Fintype.card (Col len) ≤ T) (hj : j = ⌊ρ*T⌋₊)
    (hC : movingCap A e C₀ W₀ δ U G R + 3 ≤ tuning.σ.Cstar)
    (hr : tuning.σ.rho ≤ ρ/2) :
    let H₀ := movingCap A e C₀ W₀ δ U G R
    let I := sets hw (Γ Δ e k l N c) g H₀ T
    let q := mZero len b (movingLeading e k l N)
    let z := points (grid L J k l b B B' (movingLeading e k l N)) x S tuning.s
    Certified T (probeRows (band.params Λ) K I q T j z)
      (fun i a => (z i a : 𝓞 K)) := by
  exact sp.certified (Q:=band.params Λ) K ha F S tuning.s id rfl hs' hC hr hd ht
    hw hw' hu hb hs pl hT hsize hj

end Consecutive.HighLabels
end
end
end FileProjCertified

-- Runs.ProjInput
section FileProjInput
section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Final Filter MvPolynomial NumberField
open OAI.NumberTheory.ABC.Witt
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Consecutive.IntegerProbe Consecutive.Decode Consecutive.IntegerProxy
open Consecutive.IntegerProxy.PrimeTransport Consecutive.Price.Readout

variable {U γ M ω E ρ H ζ : ℝ} {x k y l T J : ℕ} {P : Elim.Plan U γ}
  {z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ}

namespace Frame

variable (h : Frame P x k y l M ω E) (F : P.Labels x k y l M ω z)
include h F

theorem probe_input
    (a : Parameters (P.price x k y l M) P.g P.multiplierCap (6*U) ρ M E H ζ T J)
    (hf : ‖P.f x k y l M ω‖ ≤ exp M) :
    Input a.prices (sets h.weights_pos (P.price x k y l M) P.g P.multiplierCap T)
      (P.axisWeights x k y l M ω) (P.f x k y l M ω) z |P.shared x k y l| := by
  refine a.input h.weights_pos (h.target_height F) h.f_degree_cap hf h.shared_ne ?_ h.shared_gain
  intro t
  rw [Frame.multiplier F]
  exact (h.targets _ (offset_bound _ t)).1

theorem probe_certified (K : Type) [Field K] {S : Finset ℕ}
    {tuning : Tuning (Col (P.Digits x k y l M ω))}
    (band : tuning.Band H S) (hs : tuning.s = P.m+1)
    (a : Parameters (P.price x k y l M) P.g P.multiplierCap (6*U) ρ M E H ζ T J)
    (hsize : Fintype.card (Col (P.Digits x k y l M ω)) ≤ T)
    (hC : P.multiplierCap + 3 ≤ tuning.σ.Cstar) (hr : tuning.σ.rho ≤ ρ/2) :
    let I := sets h.weights_pos (P.price x k y l M) P.g P.multiplierCap T
    let r := points (P.table k l) z S tuning.s
    Certified T (probeRows (band.params (Rectangle (P.widths k l))) K I (P.f x k y l M ω) T J r)
      (fun i j => (r i j : 𝓞 K)) :=
  P.supply.certified_grid K h.admissible F band hs (gcdNat_pos ..) h.not_zero
    h.weights_pos h.weights_le (offset_injective _) (offset_bound _) h.axes_cost
    a.plan a.order_pos hsize a.order hC hr

end Frame

end Consecutive.Elim.Plan
end
end
end FileProjInput
