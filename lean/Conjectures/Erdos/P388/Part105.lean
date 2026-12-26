import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Place.Padic
import Conjectures.Erdos.P388.Part088
import Conjectures.Erdos.P388.Part093
import Conjectures.Erdos.P388.Part104
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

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

-- Runs.FlatPlace
section FileFlatPlace
section
noncomputable section

open Polynomial
open Consecutive.Fibre

namespace Consecutive.Flat

variable {ℓ s d : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]}

structure Place (ℓ d s : ℕ) [Fact ℓ.Prime] (x a r t : ℤ) (z : ℤ_[ℓ]) : Prop where
  degree_pos : 0 < d
  degree_lt : d < ℓ
  parameter : 1 ≤ a ∧ a ≤ d * (ℓ : ℤ) ^ (2 * s)
  residue : (a : ZMod (ℓ ^ (2 * s))) = ↑(Ring.multichoose (x + 1) d)
  separable : (fibrePolynomial ℚ d a).Separable
  root : atRoot (fibrePolynomial ℤ d a) z = 0
  simple : IsUnit (atRoot (fibrePolynomial ℤ d a).derivative z)
  reduction : PadicInt.toZModPow (2 * s) z = x
  normalized : Normalized (fibrePolynomial ℤ d a) ℓ s (x : ZMod (ℓ ^ (2 * s))) r t

theorem exists_place (hd : 0 < d) (hD : d < ℓ) (hs : 0 < s) (hl : s < ℓ)
    (hder : ¬ (ℓ : ℤ) ∣ (rising (1 : ℤ) d).derivative.eval x) :
    ∃ (a r t : ℤ) (z : ℤ_[ℓ]), Place ℓ d s x a r t z := by
  have hp : 0 < (ℓ : ℤ) := by exact_mod_cast hℓ.out.pos
  obtain ⟨a, ha, ha', hres, hsep⟩ :=
    exists_separable_residue hd (pow_pos hp (2 * s)) (Ring.multichoose (x + 1) d)
  have ha'' : (a : ZMod (ℓ ^ (2 * s))) = ↑(Ring.multichoose (x + 1) d) := by
    rw [ZMod.intCast_eq_intCast_iff, Nat.cast_pow]
    exact hres
  have hn : 0 < 2 * s := by omega
  obtain ⟨hF, hF'⟩ := fibre_simple hℓ.out hn hder ha''
  obtain ⟨r, t, hrt⟩ := exists_normalized hℓ.out hs hl hF hF'
  obtain ⟨z, hz, hz', he, _⟩ := hensel_lift hn hF hF'
  exact ⟨a, r, t, z, hd, hD, ⟨ha, ha'⟩, ha'', hsep, hz, hz', he, hrt⟩

namespace Place

theorem parameter_bound (h : Place ℓ d s x a r t z) :
    a.natAbs ≤ (d + 1) * ℓ ^ (2 * s) := by
  obtain ⟨ha, ha'⟩ := h.parameter
  rw [← Nat.cast_pow, ← Nat.cast_mul] at ha'
  exact (show a.natAbs ≤ d * ℓ ^ (2 * s) by omega).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem mass_bound (h : Place ℓ d s x a r t z) :
    mass (fibrePolynomial ℤ d a) ≤ ℓ ^ (fibreCost s * d) :=
  mass_fibre_le h.degree_pos h.degree_lt h.parameter_bound

theorem close (h : Place ℓ d s x a r t z) :
    (ℓ : ℤ_[ℓ]) ^ (2 * s) ∣ z - x := by
  rw [← toZModPow_zero_iff, map_sub, h.reduction, map_intCast, sub_self]

theorem offset (h : Place ℓ d s x a r t z) :
    (ℓ : ℤ_[ℓ]) ∣ z - (r : ℤ_[ℓ]) ∧ ¬ (ℓ : ℤ_[ℓ]) ^ 2 ∣ z - (r : ℤ_[ℓ]) := by
  have hn : 0 < 2 * s := Nat.mul_pos (by decide) h.normalized.order
  have : Fact (1 < ℓ ^ (2 * s)) := ⟨one_lt_pow₀ hℓ.out.one_lt hn.ne'⟩
  constructor
  · have hnil : IsNilpotent (PadicInt.toZModPow (2 * s) (z - (r : ℤ_[ℓ]))) := by
      rw [map_sub, h.reduction, map_intCast]
      exact h.normalized.place.offset
    rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]
    exact fun hu => hnil.not_isUnit (hu.map _)
  · intro h2
    have he := toZModPow_zero_iff.mpr h2
    rw [map_sub, map_intCast, sub_eq_zero] at he
    have hzero := congrArg (PadicInt.toZModPow 2) h.root
    rw [map_atRoot, he, atRoot_int, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    exact h.normalized.simple_divides (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hzero))

theorem scale (h : Place ℓ d s x a r t z) :
    (ℓ : ℤ_[ℓ]) ^ (2 * s) ∣
      (multiplier (fibrePolynomial ℤ d a) r ℓ s : ℤ_[ℓ]) * t *
      atRoot (fibrePolynomial ℤ d a).derivative z ^ (2 * s) - 1 := by
  rw [← toZModPow_zero_iff, map_sub, map_mul, map_mul, map_natCast, map_intCast,
    map_pow, map_atRoot, h.reduction, h.normalized.normalization, map_one, sub_self]

end Place

end Consecutive.Flat
end
end
end FileFlatPlace

-- Runs.FlatHeight
section FileFlatHeight
section
noncomputable section

open Polynomial Real
open Consecutive.Fibre

namespace Consecutive.Flat

def coefficientCost (s : ℕ) := fibreCost s * totalCost s + 1

def proxyCost (s : ℕ) := fibreCost s * multiplierCost s + 2 * s

theorem log_mass_bound {A G : ℤ[X]} {N ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (h : mass G ≤ ℓ ^ N * (1 + mass A)) :
    log⁺ (coeffNorm G) ≤ log⁺ (coeffNorm A) + ((N : ℝ) + 1) * log (ℓ : ℝ) := by
  have he : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hp : (1 : ℝ) ≤ ℓ := by linarith
  have hu : coeffNorm G ≤ (ℓ : ℝ) ^ N * (1 + coeffNorm A) := by
    rw [← mass_eq_coeffNorm, ← mass_eq_coeffNorm]
    exact_mod_cast h
  let M := max 1 (coeffNorm A)
  have hM : 1 ≤ M := le_max_left _ _
  have hA : coeffNorm A ≤ M := le_max_right _ _
  have hM' : 1 + coeffNorm A ≤ (ℓ : ℝ) * M := by
    apply (add_le_add hM hA).trans
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right he (by linarith)
  have hGM : max 1 (coeffNorm G) ≤ (ℓ : ℝ) ^ (N + 1) * M := by
    refine max_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) hM) (hu.trans ?_)
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hM' (by positivity)
  rw [Real.posLog_eq_log_max_one (coeffNorm_nonneg _),
    Real.posLog_eq_log_max_one (coeffNorm_nonneg _)]
  refine (Real.log_le_log (by positivity) hGM).trans ?_
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, Nat.cast_add_one, add_comm]

theorem log_nat_bound {m ℓ N : ℕ} (hℓ : 1 ≤ ℓ) (h : m ≤ ℓ ^ N) :
    log⁺ (m : ℝ) ≤ (N : ℝ) * log (ℓ : ℝ) := by
  have hu : (m : ℝ) ≤ (ℓ : ℝ) ^ N := by exact_mod_cast h
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [Real.posLog_eq_log_max_one (Nat.cast_nonneg _), ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ hl) hu)

namespace Place

variable {ℓ s d : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]}

theorem multiplier_bound (h : Place ℓ d s x a r t z) :
    multiplier (fibrePolynomial ℤ d a) r ℓ s ≤ ℓ ^ (fibreCost s * d * multiplierCost s) :=
  h.normalized.multiplier_le h.degree_pos (by unfold fibreCost; omega)
    (natDegree_fibrePolynomial _ _ _).le h.mass_bound

theorem proxy_bound (h : Place ℓ d s x a r t z) {y : ℤ}
    (hy : 0 ≤ y) (hy' : y < (ℓ : ℤ) ^ (2 * s)) :
    ((multiplier (fibrePolynomial ℤ d a) r ℓ s : ℤ) * y).natAbs ≤ ℓ ^ (proxyCost s * d) := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [← Nat.cast_pow] at hy'
  have hy₀ : y.natAbs ≤ ℓ ^ (2 * s) := by omega
  refine (Nat.mul_le_mul h.multiplier_bound hy₀).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right hℓ.out.pos
  unfold proxyCost
  rw [add_mul, mul_right_comm]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h.degree_pos) _

theorem log_proxy_bound (h : Place ℓ d s x a r t z) {y : ℤ}
    (hy : 0 ≤ y) (hy' : y < (ℓ : ℤ) ^ (2 * s)) :
    log⁺ ‖(multiplier (fibrePolynomial ℤ d a) r ℓ s : ℤ) * y‖ ≤
      (proxyCost s : ℝ) * d * log (ℓ : ℝ) := by
  have hu := log_nat_bound hℓ.out.pos (h.proxy_bound hy hy')
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
    ← Nat.cast_mul]
  exact hu

theorem flatten (h : Place ℓ d s x a r t z) {A : ℤ[X]} (hA : A.natDegree ≤ d) :
    let F := fibrePolynomial ℤ d a
    ∃ (y : ℤ) (G : ℤ[X]),
      0 ≤ y ∧ y < (ℓ : ℤ) ^ (2 * s) ∧
      (ℓ : ℤ_[ℓ]) ^ (2 * s) ∣
        (t : ℤ_[ℓ]) * atRoot F.derivative z ^ (2 * s) * atRoot A z - (y : ℤ_[ℓ]) ∧
      (ℓ : ℤ) ^ (2 * s) ∣ (multiplier F r ℓ s : ℤ) * y - A.eval x ∧
      TwoPoint F (C t * A) G r y s (denominator F r ℓ s) ∧
      G.natDegree ≤ degreeCost s * d ∧
      mass G ≤ ℓ ^ (fibreCost s * d * totalCost s) * (1 + mass A) ∧
      log⁺ (coeffNorm G) ≤ log⁺ (coeffNorm A) + (coefficientCost s : ℝ) * d * log (ℓ : ℝ) := by
  obtain ⟨y, G, hy, hy', he, he', hG, hGd, hGM⟩ :=
    h.normalized.flatten_bound h.degree_pos (by unfold fibreCost; omega)
      (natDegree_fibrePolynomial _ _ _).le h.mass_bound hA
  refine ⟨y, G, hy, hy', ?_, ?_, hG, hGd, hGM, ?_⟩
  · rw [← toZModPow_zero_iff, map_sub, map_mul, map_mul, map_intCast, map_pow, map_atRoot,
      map_atRoot, h.reduction, map_intCast, sub_eq_zero]
    have ht : atRoot (C t * A) (x : ZMod (ℓ ^ (2 * s))) =
        (t : ZMod (ℓ ^ (2 * s))) * atRoot A (x : ZMod (ℓ ^ (2 * s))) := by
      unfold atRoot
      rw [Polynomial.map_mul, map_C, eval_mul, eval_C]
      rfl
    rw [ht, ← mul_assoc, mul_comm _ (t : ZMod (ℓ ^ (2 * s)))] at he
    exact he
  · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, sub_eq_zero, ← atRoot_int]
    exact he'
  · refine (log_mass_bound hℓ.out.two_le hGM).trans (add_le_add_right ?_ _)
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hℓ.out.pos))
    rw [← Nat.cast_add_one, ← Nat.cast_mul]
    apply Nat.cast_le.mpr
    unfold coefficientCost
    rw [add_mul, one_mul, mul_right_comm]
    exact Nat.add_le_add_left h.degree_pos _

end Place

end Consecutive.Flat
end
end
end FileFlatHeight

-- Runs.FlatArch
section FileFlatArch
section
noncomputable section

open Polynomial Real
open Consecutive.Fibre

namespace Consecutive.Flat

def rootCost (s : ℕ) := 2 * s + 3

def shiftCost (s : ℕ) := rootCost s + 1

def derivativeCost (s : ℕ) := 1 + fibreCost s + rootCost s

def scaleCost (s : ℕ) := proxyCost s + derivativeCost s * (2 * s)

def scaleAt (F : ℤ[X]) (r t : ℤ) (ℓ s : ℕ) {R : Type*} [CommRing R] (β : R) :=
  (multiplier F r ℓ s : R) * t * atRoot F.derivative β ^ (2 * s)

theorem norm_atRoot_le {P : ℤ[X]} {β : ℂ} {B : ℝ} {d : ℕ}
    (hP : P.natDegree ≤ d) (hB : 1 ≤ B) (hβ : ‖β‖ ≤ B) :
    ‖atRoot P β‖ ≤ coeffNorm P * B ^ d := by
  rw [atRoot, eval_map, eval₂_eq_sum, sum_def, coeffNorm, sum_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [norm_mul, norm_pow, Int.coe_castRingHom]
  simp only [Complex.norm_intCast, Int.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) hβ _).trans
    (pow_le_pow_right₀ hB ((le_natDegree_of_mem_supp _ hi).trans hP))

theorem norm_int_le_of_natAbs_le {x : ℤ} {M : ℕ} (h : x.natAbs ≤ M) : ‖x‖ ≤ (M : ℝ) := by
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast h

namespace Place

variable {ℓ s d : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]}

theorem norm_root (h : Place ℓ d s x a r t z) {β : ℂ}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    ‖β‖ ≤ (ℓ : ℝ) ^ rootCost s := by
  have he : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.two_le
  have hp : (1 : ℝ) ≤ ℓ := by linarith
  have hroot : (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ) := by
    rwa [atRoot, eval_map, eval₂_fibrePolynomial, sub_eq_zero] at hβ
  have ha : ‖a‖ ≤ ((ℓ : ℝ) ^ (2 * s + 1)) ^ d := by
    have hu : a.natAbs ≤ ℓ ^ (2 * s + 1) :=
      h.parameter_bound.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h.degree_lt)
    have hu' := norm_int_le_of_natAbs_le hu
    rw [Nat.cast_pow] at hu'
    exact hu'.trans (le_self_pow₀ (one_le_pow₀ hp) h.degree_pos.ne')
  refine (norm_root_le_mul h.degree_pos hroot (one_le_pow₀ hp) ha).trans ?_
  have hd : (d : ℝ) ≤ ℓ := by exact_mod_cast h.degree_lt.le
  unfold rootCost
  rw [show 2 * s + 3 = 2 + (2 * s + 1) by omega, pow_add _ 2, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul he hd (by positivity) (by positivity))
    (by positivity)

theorem norm_offset (h : Place ℓ d s x a r t z) {β : ℂ}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    ‖β - (r : ℂ)‖ ≤ (ℓ : ℝ) ^ shiftCost s := by
  have he : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.two_le
  have hp : (1 : ℝ) ≤ ℓ := by linarith
  have hr : ‖(r : ℂ)‖ ≤ (ℓ : ℝ) ^ rootCost s := by
    obtain ⟨hr₀, hr₁⟩ := h.normalized.center
    rw [← Nat.cast_pow] at hr₁
    rw [Complex.norm_intCast, ← Int.norm_eq_abs]
    have ht := norm_int_le_of_natAbs_le (by omega : r.natAbs ≤ ℓ ^ 2)
    rw [Nat.cast_pow] at ht
    exact ht.trans (pow_le_pow_right₀ hp (by unfold rootCost; omega))
  refine (norm_sub_le _ _).trans ((add_le_add (h.norm_root hβ) hr).trans ?_)
  rw [← two_mul, shiftCost, pow_succ']
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem norm_derivative (h : Place ℓ d s x a r t z) {β : ℂ}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    ‖atRoot (fibrePolynomial ℤ d a).derivative β‖ ≤
      (ℓ : ℝ) ^ (derivativeCost s * d) := by
  let F := fibrePolynomial ℤ d a
  have hd : F.natDegree = d := natDegree_fibrePolynomial _ _ _
  have hd' := (natDegree_derivative_le F).trans ((Nat.sub_le _ _).trans hd.le)
  have hm : mass F.derivative ≤ ℓ ^ ((1 + fibreCost s) * d) := by
    have ht : mass F.derivative ≤ 2 ^ d * mass F := by
      simpa only [hasseDeriv_one, hd] using mass_hasseDeriv F 1
    rw [add_mul, one_mul, pow_add]
    exact ht.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hℓ.out.two_le d) h.mass_bound)
  have hM : coeffNorm F.derivative ≤ (ℓ : ℝ) ^ ((1 + fibreCost s) * d) := by
    rw [← mass_eq_coeffNorm]
    exact_mod_cast hm
  have hp : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.pos
  refine (norm_atRoot_le hd' (one_le_pow₀ hp) (h.norm_root hβ)).trans ?_
  rw [derivativeCost, add_mul, pow_add, pow_mul _ (rootCost s)]
  exact mul_le_mul_of_nonneg_right hM (by positivity)

theorem norm_scale (h : Place ℓ d s x a r t z) {β : ℂ}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    ‖scaleAt (fibrePolynomial ℤ d a) r t ℓ s β‖ ≤ (ℓ : ℝ) ^ (scaleCost s * d) := by
  have hp : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.pos
  have hm : (multiplier (fibrePolynomial ℤ d a) r ℓ s : ℝ) ≤
      (ℓ : ℝ) ^ (fibreCost s * d * multiplierCost s) := by exact_mod_cast h.multiplier_bound
  have ht : ‖(t : ℂ)‖ ≤ (ℓ : ℝ) ^ (2 * s) := by
    obtain ⟨ht₀, ht₁⟩ := h.normalized.scale
    rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ t by omega))]
    exact_mod_cast ht₁
  rw [scaleAt, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  refine (mul_le_mul (mul_le_mul hm ht (norm_nonneg _) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) (h.norm_derivative hβ) _) (by positivity)
    (by positivity)).trans ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ hp
  unfold scaleCost proxyCost
  rw [add_mul, add_mul, mul_right_comm (fibreCost s), mul_right_comm (derivativeCost s)]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h.degree_pos) _) _

theorem log_scale (h : Place ℓ d s x a r t z) {β : ℂ}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    log⁺ ‖scaleAt (fibrePolynomial ℤ d a) r t ℓ s β‖ ≤
      (scaleCost s : ℝ) * d * log (ℓ : ℝ) := by
  have hp : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.pos
  rw [Real.posLog_eq_log_max_one (norm_nonneg _), ← Nat.cast_mul, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ hp) (h.norm_scale hβ))

end Place

end Consecutive.Flat
end
end
end FileFlatArch

-- Runs.FlatField
section FileFlatField
section
noncomputable section

open Polynomial NumberField Real
open Consecutive.Fibre

namespace Consecutive.Flat

theorem map_scaleAt {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (F : ℤ[X]) (r t : ℤ) (ℓ s : ℕ) (β : K) :
    f (scaleAt F r t ℓ s β) = scaleAt F r t ℓ s (f β) := by
  rw [scaleAt, map_mul, map_mul, map_pow, map_atRoot, map_natCast, map_intCast]
  rfl

theorem integral_of_fibre {K : Type*} [CommRing K] {d : ℕ} {a : ℤ} {β : K}
    (hd : 0 < d) (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    IsIntegral ℤ β := by
  refine ⟨fibrePolynomial ℤ d a, monic_fibrePolynomial ℤ hd a, ?_⟩
  rw [← eval_map, algebraMap_int_eq]
  exact hβ

theorem atRoot_coe {K : Type*} [Field K] {F : ℤ[X]} {β : 𝓞 K} :
    atRoot F (β : K) = 0 ↔ atRoot F β = 0 := by
  rw [RingOfIntegers.coe_eq_algebraMap, ← map_atRoot]
  exact (map_eq_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective)

namespace Place

variable {ℓ s d : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]}
  {K : Type*} [Field K]

theorem realized (h : Place ℓ d s x a r t z)
    {L : Type*} [CommRing L] [IsDomain L] (f : K →+* L) (g : ℤ_[ℓ] →+* L)
    (hsplit : (fibrePolynomial K d a).Splits) :
    ∃ β : 𝓞 K, atRoot (fibrePolynomial ℤ d a) β = 0 ∧ f (β : K) = g z := by
  have hz : atRoot (fibrePolynomial ℤ d a) (g z) = 0 := by
    rw [← map_atRoot, h.root, map_zero]
  have hs : ((fibrePolynomial K d a).map f).IsRoot (g z) := by
    rw [map_fibrePolynomial, IsRoot]
    rwa [atRoot, map_fibrePolynomial] at hz
  obtain ⟨β, hβ⟩ := hsplit.mem_range_of_isRoot
    (monic_fibrePolynomial K h.degree_pos a).ne_zero hs
  have hr : atRoot (fibrePolynomial ℤ d a) β = 0 := by
    apply f.injective
    rw [map_atRoot, hβ, hz, map_zero]
  let β' : 𝓞 K := ⟨β, integral_of_fibre h.degree_pos hr⟩
  exact ⟨β', atRoot_coe.mp hr, hβ⟩

theorem scale_ne_zero (h : Place ℓ d s x a r t z) [CharZero K] {β : K}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    scaleAt (fibrePolynomial ℤ d a) r t ℓ s β ≠ 0 := by
  have hs := h.separable.map (f := algebraMap ℚ K)
  rw [map_fibrePolynomial, separable_def] at hs
  have hcop := hs.map (evalRingHom β)
  change IsCoprime ((fibrePolynomial K d a).eval β)
    ((fibrePolynomial K d a).derivative.eval β) at hcop
  have hr : (fibrePolynomial K d a).eval β = 0 := by
    rwa [atRoot, map_fibrePolynomial] at hβ
  rw [hr, isCoprime_zero_left] at hcop
  have hder : atRoot (fibrePolynomial ℤ d a).derivative β ≠ 0 := by
    rw [atRoot, ← derivative_map, map_fibrePolynomial]
    exact hcop.ne_zero
  have ht : 0 < t := h.normalized.scale.1
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr h.normalized.multiplier_pos.ne')
    (Int.cast_ne_zero.mpr ht.ne')) (pow_ne_zero _ hder)

theorem transport_height (h : Place ℓ d s x a r t z) {β : 𝓞 K}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) (v : InfinitePlace K) :
    v (↑(β - (r : 𝓞 K)) : K) ≤ exp ((shiftCost s : ℝ) * log (ℓ : ℝ)) := by
  let f := v.embedding.comp (algebraMap (𝓞 K) K)
  have hc : atRoot (fibrePolynomial ℤ d a) (f β) = 0 := by
    rw [← map_atRoot, hβ, map_zero]
  rw [← v.norm_embedding_eq, Real.exp_nat_mul,
    Real.exp_log (by exact_mod_cast hℓ.out.pos : (0 : ℝ) < ℓ)]
  change ‖f (β - (r : 𝓞 K))‖ ≤ _
  rw [map_sub, map_intCast]
  exact h.norm_offset hc

theorem scale_height (h : Place ℓ d s x a r t z) {β : 𝓞 K}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) (v : InfinitePlace K) :
    log⁺ (v (↑(scaleAt (fibrePolynomial ℤ d a) r t ℓ s β) : K)) ≤
      (scaleCost s : ℝ) * d * log (ℓ : ℝ) := by
  let f := v.embedding.comp (algebraMap (𝓞 K) K)
  have hc : atRoot (fibrePolynomial ℤ d a) (f β) = 0 := by
    rw [← map_atRoot, hβ, map_zero]
  rw [← v.norm_embedding_eq]
  change log⁺ ‖f (scaleAt (fibrePolynomial ℤ d a) r t ℓ s β)‖ ≤ _
  rw [map_scaleAt]
  exact h.log_scale hc

end Place

end Consecutive.Flat
end
end
end FileFlatField

-- Runs.FlatGroup
section FileFlatGroup
section
noncomputable section

open Polynomial NumberField IntermediateField
open Consecutive.Fibre

namespace Consecutive.Flat

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

def integralEmbedding {K : Type*} [Field K] (f : K →+* ℚ_[ℓ]) : 𝓞 K →+* ℤ_[ℓ] :=
  (f.comp (algebraMap (𝓞 K) K)).codRestrict (PadicInt.subring ℓ) (by
    intro x
    have hi : IsIntegral ℤ (f (x : K)) := IsIntegral.map f.toIntAlgHom x.isIntegral_coe
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (hi.tower_top (A := ℤ_[ℓ]))
    change f (x : K) ∈ PadicInt.subring ℓ
    rw [← hy]
    exact y.property)

theorem integralEmbedding_apply {K : Type*} [Field K] (f : K →+* ℚ_[ℓ]) (x : 𝓞 K) :
    (integralEmbedding f x : ℚ_[ℓ]) = f (x : K) := rfl

abbrev GroupField (z : ℤ_[ℓ]) := ↥(ℚ⟮(z : ℚ_[ℓ])⟯)

def inclusion (z : ℤ_[ℓ]) : GroupField z →+* ℚ_[ℓ] :=
  (ℚ⟮(z : ℚ_[ℓ])⟯).val.toRingHom

def generator (z : ℤ_[ℓ]) : GroupField z := AdjoinSimple.gen ℚ (z : ℚ_[ℓ])

theorem inclusion_generator (z : ℤ_[ℓ]) : inclusion z (generator z) = z := rfl

def groupReduction (z : ℤ_[ℓ]) (b : ℕ) : 𝓞 (GroupField z) →+* ZMod (ℓ ^ b) :=
  (PadicInt.toZModPow b).comp (integralEmbedding (inclusion z))

namespace Place

variable {s d : ℕ} {x a r t : ℤ} {z : ℤ_[ℓ]}

theorem integral_rat (h : Place ℓ d s x a r t z) : IsIntegral ℚ (z : ℚ_[ℓ]) := by
  have hi : IsIntegral ℤ (z : ℚ_[ℓ]) :=
    (integral_of_fibre h.degree_pos h.root).algebraMap (B := ℚ_[ℓ])
  exact hi.tower_top

theorem numberField (h : Place ℓ d s x a r t z) : NumberField (GroupField z) := by
  have : FiniteDimensional ℚ (GroupField z) := adjoin.finiteDimensional h.integral_rat
  exact NumberField.of_module_finite ℚ _

theorem generator_root (h : Place ℓ d s x a r t z) :
    atRoot (fibrePolynomial ℤ d a) (generator z) = 0 := by
  apply (inclusion z).injective
  rw [map_atRoot, inclusion_generator, map_zero]
  change atRoot _ (algebraMap ℤ_[ℓ] ℚ_[ℓ] z) = 0
  rw [← map_atRoot, h.root, map_zero]

def beta (h : Place ℓ d s x a r t z) : 𝓞 (GroupField z) :=
  ⟨generator z, integral_of_fibre h.degree_pos h.generator_root⟩

theorem beta_root (h : Place ℓ d s x a r t z) :
    atRoot (fibrePolynomial ℤ d a) h.beta = 0 :=
  atRoot_coe.mp h.generator_root

theorem beta_image (h : Place ℓ d s x a r t z) :
    integralEmbedding (inclusion z) h.beta = z := PadicInt.ext rfl

theorem beta_reduction (h : Place ℓ d s x a r t z) (b : ℕ) :
    groupReduction z b h.beta = PadicInt.toZModPow b z := by
  rw [groupReduction, RingHom.comp_apply, h.beta_image]

theorem beta_offset (h : Place ℓ d s x a r t z) (b : ℕ) :
    (ℓ : ZMod (ℓ ^ b)) ∣ groupReduction z b (h.beta - (r : 𝓞 (GroupField z))) := by
  have ho := map_dvd (PadicInt.toZModPow b) h.offset.1
  rw [map_natCast, map_sub, map_intCast] at ho
  rw [map_sub, map_intCast, h.beta_reduction]
  exact ho

end Place

section Realizations

variable {L E : Type*} [Field L] [CharZero L] [Field E]
  {s d : ℕ} {x a r t : ℤ} {z : ℤ_[ℓ]}

structure Realization (z : ℤ_[ℓ]) (f : L →+* E) (g : ℚ_[ℓ] →+* E) where
  hom : GroupField z →ₐ[ℚ] L
  commutes : ∀ u, f (hom u) = g (inclusion z u)

private theorem lift_adjoin {P : Type*} [Field P] [CharZero P] [CharZero E]
    {q : P} (hq : IsIntegral ℚ q) (f : L →+* E) (g : P →+* E) {β : L} (he : f β = g q) :
    ∃ i : ℚ⟮q⟯ →ₐ[ℚ] L, ∀ u : ℚ⟮q⟯, f (i u) = g (u : P) := by
  have he' : f.toRatAlgHom β = g.toRatAlgHom q := he
  have hβ : β ∈ (minpoly ℚ q).aroots L := by
    refine mem_aroots.mpr ⟨minpoly.ne_zero hq, ?_⟩
    have hz : f.toRatAlgHom (aeval β (minpoly ℚ q)) = f.toRatAlgHom 0 := by
      rw [← aeval_algHom_apply f.toRatAlgHom, he', aeval_algHom_apply g.toRatAlgHom,
        minpoly.aeval, map_zero, map_zero]
    exact f.injective hz
  let i : ℚ⟮q⟯ →ₐ[ℚ] L := (algHomAdjoinIntegralEquiv ℚ hq).symm ⟨β, hβ⟩
  have hi : i (AdjoinSimple.gen ℚ q) = β :=
    algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hq ⟨β, hβ⟩
  have hc : f.toRatAlgHom.comp i = g.toRatAlgHom.comp (ℚ⟮q⟯).val := by
    apply IntermediateField.adjoin_algHom_ext
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    change f.toRatAlgHom (i (AdjoinSimple.gen ℚ q)) = g.toRatAlgHom q
    rw [hi, he']
  exact ⟨i, fun u => DFunLike.congr_fun hc u⟩

theorem Place.realization [CharZero E] (h : Place ℓ d s x a r t z)
    (f : L →+* E) (g : ℚ_[ℓ] →+* E) (hsplit : (fibrePolynomial L d a).Splits) :
    Nonempty (Realization z f g) := by
  obtain ⟨β, _, he⟩ := h.realized f (g.comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])) hsplit
  obtain ⟨i, hi⟩ := lift_adjoin h.integral_rat f g (β := (β : L)) he
  exact ⟨i, hi⟩

namespace Realization

variable {f : L →+* E} {g : ℚ_[ℓ] →+* E}

def integers (ρ : Realization z f g) : 𝓞 (GroupField z) →+* 𝓞 L :=
  RingOfIntegers.mapRingHom ρ.hom.toRingHom

theorem integral_commutes (ρ : Realization z f g) (u : 𝓞 (GroupField z)) :
    f (ρ.integers u : L) = g (integralEmbedding (inclusion z) u : ℚ_[ℓ]) :=
  ρ.commutes u

theorem beta_image (ρ : Realization z f g) (h : Place ℓ d s x a r t z) :
    f (ρ.integers h.beta : L) = g (z : ℚ_[ℓ]) := by
  rw [ρ.integral_commutes, h.beta_image]

theorem beta_root (ρ : Realization z f g) (h : Place ℓ d s x a r t z) :
    atRoot (fibrePolynomial ℤ d a) (ρ.integers h.beta) = 0 := by
  rw [← map_atRoot, h.beta_root, map_zero]

theorem divisible (ρ : Realization z f g) {b : ℕ} {u : 𝓞 (GroupField z)}
    (hu : groupReduction z b u = 0) :
    ∃ v : ℤ_[ℓ], f (ρ.integers u : L) = (ℓ : E) ^ b * g (v : ℚ_[ℓ]) := by
  obtain ⟨v, hv⟩ := toZModPow_zero_iff.mp hu
  refine ⟨v, ?_⟩
  rw [ρ.integral_commutes]
  change g (algebraMap ℤ_[ℓ] ℚ_[ℓ] (integralEmbedding (inclusion z) u)) = _
  rw [hv, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast]
  rfl

end Realization

end Realizations

end Consecutive.Flat
end
end
end FileFlatGroup

-- Runs.FlatAssignment
section FileFlatAssignment
section
noncomputable section

open Polynomial NumberField IntermediateField
open Consecutive.Fibre
open OAI.NumberTheory.Transcendence.Arith (PPlace)

namespace Consecutive.Flat

variable {ℓ s d : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]}
  {K : Type*} [Field K] [NumberField K]

abbrev Assigned (z : ℤ_[ℓ]) (v : PPlace K ℓ) :=
  Realization z (algebraMap K v.place.Completion) (algebraMap ℚ_[ℓ] v.place.Completion)

theorem Place.assigned (h : Place ℓ d s x a r t z)
    (hsplit : (fibrePolynomial K d a).Splits) (v : PPlace K ℓ) : Nonempty (Assigned z v) :=
  h.realization _ _ hsplit

namespace Assigned

variable {v : PPlace K ℓ}

theorem abv (ρ : Assigned z v) (u : 𝓞 (GroupField z)) :
    v.val.abv (ρ.integers u : K) = ‖integralEmbedding (inclusion z) u‖ := by
  rw [← v.abv_place, ← v.place.norm_algebraMap, ρ.integral_commutes,
    norm_algebraMap', PadicInt.norm_def]

theorem abv_le (ρ : Assigned z v) {b : ℕ} {u : 𝓞 (GroupField z)}
    (hu : groupReduction z b u = 0) :
    v.val.abv (ρ.integers u : K) ≤ v.val.abv ((ℓ : K) ^ b) := by
  obtain ⟨y, hy⟩ := toZModPow_zero_iff.mp hu
  rw [abv, hy, norm_mul, norm_pow, PadicInt.norm_p, map_pow, v.abv_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)

theorem abv_sub_le (ρ : Assigned z v) {b : ℕ} {u w : 𝓞 (GroupField z)}
    (hu : groupReduction z b u = groupReduction z b w) :
    v.val.abv ((ρ.integers u : K) - (ρ.integers w : K)) ≤ v.val.abv ((ℓ : K) ^ b) := by
  have ht := ρ.abv_le (b := b) (u := u - w) (by rw [map_sub, hu, sub_self])
  rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_sub] at ht
  exact ht

theorem norm_offset (ρ : Assigned z v) (h : Place ℓ d s x a r t z) :
    v.val.abv ((ρ.integers h.beta : K) - r) = (ℓ : ℝ)⁻¹ := by
  have eq : (ρ.integers h.beta : K) - r =
      (↑(ρ.integers (h.beta - (r : 𝓞 (GroupField z)))) : K) := by
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
      map_sub, map_intCast, map_sub, map_intCast]
  rw [eq, abv, map_sub, h.beta_image, map_intCast]
  obtain ⟨u, hu⟩ := h.offset.1
  have hunit : IsUnit u := by
    by_contra hn
    obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
    apply h.offset.2
    exact ⟨w, by rw [hu, hw, sq, mul_assoc]⟩
  rw [hu, norm_mul, PadicInt.isUnit_iff.mp hunit, mul_one, PadicInt.norm_p]

end Assigned

def Place.embeddings (h : Place ℓ d s x a r t z) (L : Type*) [Field L] [NumberField L] :
    Finset (GroupField z →ₐ[ℚ] L) := by
  classical
  have := h.numberField
  exact Finset.univ.filter fun i => ∃ (v : PPlace L ℓ) (ρ : Assigned z v), ρ.hom = i

theorem Place.mem_embeddings (h : Place ℓ d s x a r t z) {i : GroupField z →ₐ[ℚ] K} :
    i ∈ h.embeddings K ↔ ∃ (v : PPlace K ℓ) (ρ : Assigned z v), ρ.hom = i := by
  classical
  simp only [Place.embeddings, Finset.mem_filter, Finset.mem_univ, true_and]

theorem Place.cover (h : Place ℓ d s x a r t z)
    (hsplit : (fibrePolynomial K d a).Splits) (v : PPlace K ℓ) :
    ∃ ρ : Assigned z v, ρ.hom ∈ h.embeddings K := by
  obtain ⟨ρ⟩ := h.assigned hsplit v
  exact ⟨ρ, h.mem_embeddings.mpr ⟨v, ρ, rfl⟩⟩

theorem Place.embeddings_card (h : Place ℓ d s x a r t z) :
    (h.embeddings K).card ≤ d := by
  classical
  let F := fibrePolynomial K d a
  have hc : F.roots.toFinset.card ≤ d :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' F).trans
      (natDegree_fibrePolynomial K d a).le)
  refine le_trans (Finset.card_le_card_of_injOn
    (fun i : GroupField z →ₐ[ℚ] K => i (generator z)) ?_ ?_) hc
  · intro i _
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (monic_fibrePolynomial K h.degree_pos a).ne_zero).mpr
    have hm := congrArg i.toRingHom h.generator_root
    rw [map_atRoot, map_zero, atRoot, map_fibrePolynomial] at hm
    exact hm
  · intro i _ j _ he
    apply IntermediateField.adjoin_algHom_ext
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    exact he

end Consecutive.Flat
end
end
end FileFlatAssignment

-- Runs.FlatCommon
section FileFlatCommon
section
noncomputable section

open Polynomial NumberField
open Consecutive.Fibre
open OAI.NumberTheory.Transcendence.Arith (PPlace)

namespace Consecutive.Flat

def commonPolynomial {ι : Type*} [Fintype ι] (d : ℕ) (a : ι → ℤ) : ℚ[X] :=
  (X ^ 2 + C 1) * ∏ i, fibrePolynomial ℚ d (a i)

theorem commonPolynomial_monic {ι : Type*} [Fintype ι] {d : ℕ}
    (hd : 0 < d) (a : ι → ℤ) : (commonPolynomial d a).Monic :=
  (monic_X_pow_add_C 1 (by decide : 2 ≠ 0)).mul
    (monic_prod_of_monic _ _ fun i _ => monic_fibrePolynomial ℚ hd (a i))

theorem splits_fibres {ι : Type*} [Fintype ι] {d : ℕ} {a : ι → ℤ}
    {K : Type*} [Field K] [CharZero K] (hd : 0 < d)
    (hs : ((commonPolynomial d a).map (algebraMap ℚ K)).Splits) (i : ι) :
    (fibrePolynomial K d (a i)).Splits := by
  have hi : fibrePolynomial ℚ d (a i) ∣ commonPolynomial d a :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have ht := hs.of_dvd (Polynomial.map_ne_zero (commonPolynomial_monic hd a).ne_zero)
    (Polynomial.map_dvd _ hi)
  rwa [map_fibrePolynomial] at ht

theorem integral_sqrt_neg_one {ι : Type*} [Fintype ι] {d : ℕ} {a : ι → ℤ}
    {K : Type*} [Field K] [CharZero K] (hd : 0 < d)
    (hs : ((commonPolynomial d a).map (algebraMap ℚ K)).Splits) :
    ∃ u : 𝓞 K, u ^ 2 = -1 := by
  have hdv : X ^ 2 + C (1 : ℚ) ∣ commonPolynomial d a := dvd_mul_right _ _
  have ht := hs.of_dvd (Polynomial.map_ne_zero (commonPolynomial_monic hd a).ne_zero)
    (Polynomial.map_dvd _ hdv)
  rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_C, map_one] at ht
  obtain ⟨u, hu⟩ := ht.exists_eval_eq_zero (by rw [degree_X_pow_add_C (by decide)]; simp)
  rw [eval_add, eval_pow, eval_X, eval_C] at hu
  have hi : IsIntegral ℤ u := by
    refine ⟨X ^ 2 + C 1, monic_X_pow_add_C 1 (by decide), ?_⟩
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_one]
    exact hu
  let u' : 𝓞 K := ⟨u, hi⟩
  refine ⟨u', ?_⟩
  apply RingOfIntegers.coe_injective
  rw [map_pow, map_neg, map_one]
  exact eq_neg_of_add_eq_zero_left hu

theorem common_field {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d) (a : ι → ℤ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      (∃ u : 𝓞 K, u ^ 2 = -1) ∧ ∀ i, (fibrePolynomial K d (a i)).Splits := by
  let K := (commonPolynomial d a).SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have hs := Polynomial.SplittingField.splits (commonPolynomial d a)
  exact ⟨K, inferInstance, inferInstance, integral_sqrt_neg_one hd hs, splits_fibres hd hs⟩

theorem common_groups {ι : Type*} [Fintype ι] {d s : ℕ} (hd : 0 < d)
    {ℓ : ι → ℕ} [∀ i, Fact (ℓ i).Prime] {x : ℤ} {a r t : ι → ℤ}
    {z : ∀ i, ℤ_[ℓ i]} (h : ∀ i, Place (ℓ i) d s x (a i) (r i) (t i) (z i)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      (∃ u : 𝓞 K, u ^ 2 = -1) ∧
      (∀ i, (fibrePolynomial K d (a i)).Splits) ∧
      (∀ i (v : PPlace K (ℓ i)), ∃ ρ : Assigned (z i) v, ρ.hom ∈ (h i).embeddings K) ∧
      (∀ i, ((h i).embeddings K).Nonempty) ∧
      (∑ i, ((h i).embeddings K).card) ≤ Fintype.card ι * d := by
  obtain ⟨K, fld, nf, neg, hs⟩ := common_field hd a
  refine ⟨K, fld, nf, neg, hs, fun i => (h i).cover (hs i), ?_, ?_⟩
  · intro i
    obtain ⟨v⟩ : Nonempty (PPlace K (ℓ i)) := inferInstance
    obtain ⟨ρ, hρ⟩ := (h i).cover (hs i) v
    exact ⟨ρ.hom, hρ⟩
  · calc
      _ ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => (h i).embeddings_card
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end Consecutive.Flat
end
end
end FileFlatCommon

-- Runs.FlatLabels
section FileFlatLabels
section
noncomputable section

open Polynomial NumberField Real
open Consecutive.Fibre
open OAI.NumberTheory.Transcendence.Arith (PPlace)

namespace Consecutive.Flat

variable {ℓ s d : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]}
  {K : Type*} [Field K]

def coordinate (F A : ℤ[X]) (r t : ℤ) (ℓ s : ℕ) {R : Type*} [CommRing R] (β : R) :=
  scaleAt F r t ℓ s β * atRoot A β

theorem coordinate_one (F : ℤ[X]) (r t : ℤ) (ℓ s : ℕ) {R : Type*} [CommRing R] (β : R) :
    coordinate F 1 r t ℓ s β = scaleAt F r t ℓ s β := by
  rw [coordinate, atRoot, Polynomial.map_one, eval_one, mul_one]

theorem map_coordinate {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F A : ℤ[X]) (r t : ℤ) (ℓ s : ℕ) (β : R) :
    f (coordinate F A r t ℓ s β) = coordinate F A r t ℓ s (f β) := by
  rw [coordinate, map_mul, map_scaleAt, map_atRoot]
  rfl

namespace Place

theorem scale_reduction (h : Place ℓ d s x a r t z) :
    groupReduction z (2 * s) (scaleAt (fibrePolynomial ℤ d a) r t ℓ s h.beta) = 1 := by
  rw [map_scaleAt, h.beta_reduction, h.reduction]
  exact h.normalized.normalization

theorem coordinate_reduction (h : Place ℓ d s x a r t z) (A : ℤ[X]) :
    groupReduction z (2 * s) (coordinate (fibrePolynomial ℤ d a) A r t ℓ s h.beta) =
      ↑(A.eval x) := by
  rw [coordinate, map_mul, h.scale_reduction, one_mul, map_atRoot,
    h.beta_reduction, h.reduction, atRoot_int]

theorem coordinate_height (h : Place ℓ d s x a r t z) {β : 𝓞 K}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) {A : ℤ[X]} (hA : A.natDegree ≤ d)
    (v : InfinitePlace K) :
    log⁺ (v (↑(coordinate (fibrePolynomial ℤ d a) A r t ℓ s β) : K)) ≤
      log⁺ (coeffNorm A) + (↑(scaleCost s + rootCost s) : ℝ) * d * log (ℓ : ℝ) := by
  let f := v.embedding.comp (algebraMap (𝓞 K) K)
  have hc : atRoot (fibrePolynomial ℤ d a) (f β) = 0 := by
    rw [← map_atRoot, hβ, map_zero]
  have hp : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.pos
  have hA' := norm_atRoot_le hA (one_le_pow₀ hp) (h.norm_root hc)
  rw [← v.norm_embedding_eq]
  change log⁺ ‖f (coordinate (fibrePolynomial ℤ d a) A r t ℓ s β)‖ ≤ _
  rw [map_coordinate, coordinate, norm_mul]
  refine Real.posLog_mul.trans ((add_le_add (h.log_scale hc)
    ((Real.posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) hA').trans
      Real.posLog_mul)).trans ?_)
  rw [Real.posLog_pow, Real.posLog_pow, Real.posLog_eq_log_max_one (Nat.cast_nonneg _),
    max_eq_right hp, Nat.cast_add]
  exact le_of_eq (by ring)

end Place

namespace Assigned

variable [NumberField K] {v : PPlace K ℓ}

theorem coordinate_congr (ρ : Assigned z v) (h : Place ℓ d s x a r t z)
    {A : ℤ[X]} {u : ℤ} (hu : (ℓ : ℤ) ^ (2 * s) ∣ A.eval x - u) :
    v.val.abv ((↑(coordinate (fibrePolynomial ℤ d a) A r t ℓ s (ρ.integers h.beta)) : K) - u) ≤
      v.val.abv ((ℓ : K) ^ (2 * s)) := by
  have he : groupReduction z (2 * s) (coordinate (fibrePolynomial ℤ d a) A r t ℓ s h.beta) =
      groupReduction z (2 * s) (u : 𝓞 (GroupField z)) := by
    rw [h.coordinate_reduction, map_intCast, ← sub_eq_zero, ← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact hu
  have hh := ρ.abv_sub_le he
  rw [map_coordinate, map_intCast, RingOfIntegers.coe_eq_algebraMap (u : 𝓞 K),
    map_intCast] at hh
  exact hh

theorem scale_congr (ρ : Assigned z v) (h : Place ℓ d s x a r t z) :
    v.val.abv ((↑(scaleAt (fibrePolynomial ℤ d a) r t ℓ s (ρ.integers h.beta)) : K) - 1) ≤
      v.val.abv ((ℓ : K) ^ (2 * s)) := by
  simpa only [coordinate_one, Int.cast_one] using
    ρ.coordinate_congr h (A := 1) (u := 1) (by simp)

theorem scale_norm (ρ : Assigned z v) (h : Place ℓ d s x a r t z) :
    v.val.abv (↑(scaleAt (fibrePolynomial ℤ d a) r t ℓ s (ρ.integers h.beta)) : K) = 1 := by
  rw [← map_scaleAt, ρ.abv, ← PadicInt.isUnit_iff]
  apply unit_of_reduces_to_unit (Nat.mul_pos (by decide : 0 < 2) h.normalized.order)
  exact h.scale_reduction.symm ▸ isUnit_one

end Assigned

end Consecutive.Flat
end
end
end FileFlatLabels
