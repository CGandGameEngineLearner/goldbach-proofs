import Conjectures.Bsd.ClosurePlaceCpNormRat
import Conjectures.Bsd.ClosurePlaceCpNormNatUnit
import Conjectures.Bsd.ClosurePlaceCpNormUnit

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Source RankCircuits/Place/Basic, blob 8a5323228106bbca0f6c8056d2fe8a975793ba90.
-- Scalar norm aliases, norm valuation subring, integral norm and finite prime support.
-- Uses the accepted SeedPlace.Cp type, independently of the metric carrier files.
-- PC verification pending.
noncomputable section
namespace Conjectures.Bsd.SeedEcTower.MetricCarrier

open Conjectures.Bsd.SeedPlace NumberField Module Filter

theorem cp_norm_rat (p : Nat.Primes) (x : ℚ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ :=
  Conjectures.Bsd.ClosurePlaceCpNormRat p x

lemma cp_norm_nat (p : Nat.Primes) (x : ℕ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_int (p : Nat.Primes) (x : ℤ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ :=
  Conjectures.Bsd.ClosurePlaceCpNorm p x

lemma cp_norm_nat_unit {p : Nat.Primes} {x : ℕ} : ‖(x : Cp p)‖ = 1 ↔ ¬ p.val ∣ x :=
  Conjectures.Bsd.ClosurePlaceCpNormNatUnit p x

lemma cp_norm_int_unit {p : Nat.Primes} {x : ℤ} : ‖(x : Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x :=
  Conjectures.Bsd.ClosurePlaceCpNormUnit (p := p) (x := x)

def cpInt (p : Nat.Primes) : ValuationSubring (Cp p) :=
  { carrier := {x | ‖x‖ ≤ 1}, add_mem' := fun {x y} hx hy =>
      (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy),
    zero_mem' := by simp,
    one_mem' := by simp,
    mul_mem' := fun {x y} hx hy => by
      show ‖_‖ ≤ 1
      rw [norm_mul]
      calc
        ‖x‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        _ ≤ 1 := by simpa using hy,
    neg_mem' := fun {x} hx => by simpa using hx,
    mem_or_inv_mem' := fun x => by
      show ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀ }

variable {K : Type*} [Field K] {p : Nat.Primes}

lemma finEmb_norm_le_one (v : FinEmb K p) (x : 𝓞 K) : ‖v x‖ ≤ 1 := by

  have h : IsIntegral (cpInt p) (v x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) v (Subsingleton.elim ..) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

lemma cofinite_nat_unit {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ p in cofinite, ‖(n : Cp p)‖ = 1 := by
  have h : ∀ᶠ p in cofinite, p ∉ n.primeFactors := by
    simp only [eventually_cofinite, not_not]; exact n.primeFactors.finite_toSet
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h] with p hp
  exact cp_norm_nat_unit.mpr fun h => hp (Nat.mem_primeFactors.mpr ⟨p.prop,h,hn⟩)

end Conjectures.Bsd.SeedEcTower.MetricCarrier
