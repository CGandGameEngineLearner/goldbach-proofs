import Conjectures.Erdos.P388.Part053
import Conjectures.Erdos.P388.Part083
import Conjectures.Erdos.P388.Part088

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

-- Runs.TransportMass
section FileTransportMass
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Filter NumberField Real Finset
open Consecutive.Fibre Consecutive.Price.Readout

def Heavy (χ H : ℝ) (S : Finset ℕ) : Prop :=
  ∀ᶠ T : ℕ in atTop, exp (500 * χ) * ((T : ℝ) * H) ≤
    (simOrders χ T : ℝ) * ∑ p ∈ S, log p

theorem Heavy.of_lower {χ H A : ℝ} {S : Finset ℕ} (hA : 0 < A) (hH : 0 < H)
    (lo : ∀ p ∈ S, A * H < p)
    (h : ∀ T : ℝ, H ≤ T →
      exp (500 * χ) * T * H ≤ simOrders χ T * (S.card : ℝ) * log (A * H)) :
    Heavy χ H S := by
  have hsum : S.card * log (A * H) ≤ ∑ p ∈ S, log p := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => log_le_log (mul_pos hA hH) (lo p hp).le
  unfold Heavy
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop H)] with T hT
  rw [← mul_assoc]
  exact (h T hT).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

theorem Heavy.mass {P : ProbeParameters} {S : Finset ℕ} (h : Heavy P.X P.H S) :
    ∀ᶠ T : ℕ in atTop,
      exp (500 * P.X) * weight P T ≤ (P.prec T : ℝ) * ∑ p ∈ S, log p :=
  h

variable {Axis : Type} [Fintype Axis]

namespace Tuning

structure Selected (R : Tuning Axis) (H A : ℝ) (D : ℕ) (S : Finset ℕ) : Prop where
  band : R.Band H S
  exists_prime : S.Nonempty
  mass : Heavy R.X H S
  window (p) (hp : p ∈ S) : A * H < p ∧ (p : ℝ) ≤ 2 * A * H
  exclude (p) (hp : p ∈ S) : ¬ p ∣ D

theorem select (R : Tuning Axis) (C : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ H : ℝ in atTop, ∀ D : ℕ, 0 < D → log D ≤ C * H →
      R.Selected H A D (simPrimes ⌊A * H⌋₊ D) := by
  obtain ⟨A, hA, h⟩ := simulation_prime_selection R.X C
  have hA' := zero_lt_one.trans_le hA
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_gt_atTop 0, h, R.bands hA'] with H hH sel band
  intro D hD hlog
  obtain ⟨hne, hp, hm⟩ := sel D hD hlog
  exact ⟨band _ (fun p h => ⟨(hp p h).1, (hp p h).2.1, (hp p h).2.2.1⟩), hne,
    Heavy.of_lower hA' hH (fun p h => (hp p h).2.1) hm,
    fun p h => ⟨(hp p h).2.1, (hp p h).2.2.1⟩, fun p h => (hp p h).2.2.2⟩

end Tuning
end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportMass

-- Runs.TransportObstruction
section FileTransportObstruction
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Filter NumberField Real
open Consecutive.Price.Readout
open HighLabels

variable {ι Λ : Type} [Fintype ι] [Fintype Λ] [Nonempty Λ] [DecidableEq Λ] {a : Data ι} {len : Entry ι → ℕ}
    {d : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ} {θ : ℕ}
    {x : Λ → Col len → ℤ} {S : Finset ℕ} {H A : ℝ} {R : Tuning (Col len)}

theorem high_obstruction (K : Type) [Field K] [NumberField K]
    (sel : R.Selected H A d S)
    (h : HighLabels.Family a len d X u θ x)
    (hx : ∀ l j, |(x l j : ℝ)| ≤ exp (2 * H / R.K))
    (hy : ∀ p ∈ S, ∀ l j, |(a.lift (p^R.s) (x l) j : ℝ)| ≤ exp (exp (-390 * R.X) * H))
    (i j k : ℕ) :
    ∀ᶠ T : ℕ in atTop, IsEmpty
      (Plan (sel.band.params Λ) T (fun i j => (points a x S R.s i j : 𝓞 K))
        (integralMod K (sel.band.params Λ)) S i j k) := by
  obtain ⟨p, hp⟩ := sel.exists_prime
  exact eventual_obstruction (sel.band.signing Λ) _ _
    ⟨some ⟨p,hp⟩, Option.some_ne_none _⟩
    (high_readers K sel.band h sel.exclude hx hy) sel.band.prime
    (Heavy.mass (P := sel.band.params Λ) sel.mass) i j k

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportObstruction

-- Runs.TransportRestrict
section FileTransportRestrict
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Filter NumberField Real Finset OAI.NumberTheory.ABC

variable {Axis Sub : Type} [Fintype Axis] [Fintype Sub]

namespace Tuning

theorem moments_restrict {n : ℕ} {M : Fin n → Axis → ℤ} (h : Polar.Moments M)
    (e : Sub ↪ Axis) : Polar.Moments (fun i x => M i (e x)) := by
  have h₂ (v : Sub → ℝ) : ∑ i, v i ^ 2 =
      ∑ j, (Function.extend e v (fun _ => 0) j) ^ 2 := by
    exact Fintype.sum_of_injective e e.injective _ _
      (fun i hi => by rw [Function.extend_apply' _ _ _ hi]; norm_num)
      (fun i => by rw [e.injective.extend_apply])
  have hw (v : Sub → ℝ) (i : Fin n) : ∑ a, (M i (e a) : ℝ) * v a =
      ∑ a, (M i a : ℝ) * Function.extend e v (fun _ => 0) a := by
    exact Fintype.sum_of_injective e e.injective _ _
      (fun j hj => by rw [Function.extend_apply' _ _ _ hj, mul_zero])
      (fun j => by rw [e.injective.extend_apply])
  constructor
  · intro v
    simp_rw [hw v, h₂ v]
    exact h.second _
  · intro v
    simp_rw [hw v, h₂ v]
    exact h.fourth _

abbrev restrict (R : Tuning Axis) (e : Sub ↪ Axis) : Tuning Sub where
  σ := R.σ
  s := R.s
  s_lo := R.s_lo
  s_hi := R.s_hi
  K := R.K
  K_lo := R.K_lo
  n_lo := R.n_lo
  M i j := R.M i (e j)
  sign i j := R.sign i (e j)
  moments := moments_restrict R.moments e

variable {R : Tuning Axis} {H A : ℝ} {S : Finset ℕ} {D : ℕ}

theorem Ready.restrict (h : R.Ready H) (e : Sub ↪ Axis) : (R.restrict e).Ready H := by
  have hc : (Fintype.card Sub : ℝ) ≤ Fintype.card Axis :=
    Nat.cast_le.mpr (Fintype.card_le_of_injective e e.injective)
  exact ⟨h.large, hc.trans h.target, hc.trans h.helper⟩

theorem Band.restrict (b : R.Band H S) (e : Sub ↪ Axis) : (R.restrict e).Band H S :=
  ⟨b.ready.restrict e, b.prime, b.lo, b.hi⟩

theorem Selected.restrict (sel : R.Selected H A D S) (e : Sub ↪ Axis) :
    (R.restrict e).Selected H A D S :=
  ⟨sel.band.restrict e, sel.exists_prime, sel.mass, sel.window, sel.exclude⟩

end Tuning
end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportRestrict
