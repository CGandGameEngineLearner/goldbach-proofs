import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Logic.Function.Iterate
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic
import Mathlib.Tactic.IntervalCases

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

/-
The following libraries are adapted from Lech Mazur's 2026 ProofAtlas
formalizations. Copyright 2026 Lech Mazur. Apache-2.0.
https://www.proofatlas.ai/sources/positive-lower-density-collatz-predecessors/
The baseline contains the ordinary Collatz map from Formal Conjectures.
This port for Goldbach groups the required modules, adjusts imports and
proofs for version 4.36 and its Mathlib, and connects the result to the
shortcut map for odd targets. The original theorems are due to Mazur.
Source archive SHA-256, baseline v2.1 and extension v1.1 respectively
23f5cac4d66e696401144658752cf180a13ce70373a122f00693e1e1fe969c1f
55ceb4df0cca17ae728dc65b30bf5077000e1b47f2dc322454eea9f637ac75b3

Explicit Positive-Density Collatz Convergence in Logarithmic Time
Research and formalization: Lech Mazur, 2026.
Copyright 2026 Lech Mazur.

Author-owned formalization code and accompanying build, verification and
packaging scripts are licensed under the Apache License, Version 2.0.
See LICENSE and RIGHTS.md. This grant does not cover the paper or infographic
and does not replace the terms of third-party code.

The retained file under FormalConjectures/ keeps its original attribution:
Copyright 2025 The Formal Conjectures Authors.
Its Apache License, Version 2.0 notice is preserved in that file.
The Collatz map module was modified to remove the unused, unproved universal
conjecture declaration; the ordinary Collatz map definition is unchanged.

This successor layout selects the published theorem's supporting declarations,
removes implementation commentary, repairs imports and makes limited proof-script
simplifications explicit. The source manifest records the modified files and
their public-source origin; public theorem statements and constants are unchanged.

Mathlib and the other pinned dependencies are not redistributed in the public
source archive and retain their own license and attribution terms.

Generative AI contributed substantially. The ProofAtlas.ai harness was used
with OpenAI models accessed through Codex. Anthropic Claude assisted with
manuscript review. These tools are not represented as human authors or as
independent mathematical referees.

Positive Lower Density of Collatz Predecessors
Copyright 2026 Lech Mazur

The narrowed extension code and accompanying verification and reproduction tools
are licensed under the Apache License, Version 2.0, following the author's
explicit approval on September 6, 2026 (America/New_York).

This is a follow-up to the previously public positive-density logarithmic-time
Collatz release. Assembly obtains that exact baseline by its recorded archive
digest and commit. The baseline's LICENSE and NOTICE are retained separately
as BASELINE_LICENSE and BASELINE_NOTICE. Original upstream notices within
source files remain unchanged. External dependencies retain their own licenses.

Research and formalization: Lech Mazur, with generative-AI assistance.
The source license does not cover the accompanying paper or images.

The Apache License, Version 2.0 is provided in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0

-/

-- Upstream module FormalConjectures.Wikipedia.CollatzConjecture
section
/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the “License”);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


namespace CollatzConjecture

def collatzStep (n : Nat) : Nat :=
  if Even n then n / 2 else 3 * n + 1

end CollatzConjecture
end

-- Upstream module Erdos1135.Basic
section
open Function

namespace Erdos1135

abbrev collatzStep : ℕ → ℕ :=
  CollatzConjecture.collatzStep

end Erdos1135
end

-- Upstream module Erdos1135.CollatzStep
section
namespace Erdos1135

lemma collatzStep_eq_div_two_of_even {n : ℕ} (hn : Even n) :
    collatzStep n = n / 2 := by
  simp [collatzStep, CollatzConjecture.collatzStep, hn]

lemma collatzStep_eq_three_mul_add_one_of_not_even {n : ℕ} (hn : ¬ Even n) :
    collatzStep n = 3 * n + 1 := by
  simp [collatzStep, CollatzConjecture.collatzStep, hn]

end Erdos1135
end

-- Upstream module Erdos1135.Terras.Core.Defs
section
namespace Erdos1135

namespace Terras

def twoAdicExponent (n : ℕ) : ℕ :=
  n.factorization 2

def oddOnly (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ twoAdicExponent (3 * n + 1)

end Terras

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.Defs
section
namespace Erdos1135

namespace Tao

abbrev syracuse : ℕ → ℕ :=
  Terras.oddOnly

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.Basic
section
namespace Erdos1135

namespace Tao

def syracuseExponent (N : ℕ) : ℕ :=
  Terras.twoAdicExponent (3 * N + 1)

theorem syracuse_eq_ordCompl_two (N : ℕ) :
    syracuse N = ordCompl[2] (3 * N + 1) :=
  rfl

theorem syracuse_odd (N : ℕ) :
    Odd (syracuse N) := by
  rw [syracuse_eq_ordCompl_two]
  exact Nat.not_even_iff_odd.mp (by
    intro heven
    have hdiv : (2 : ℕ) ∣ ordCompl[2] (3 * N + 1) := even_iff_two_dvd.mp heven
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 3 * N + 1 ≠ 0) hdiv)

theorem syracuse_pos (N : ℕ) :
    0 < syracuse N := by
  rw [syracuse_eq_ordCompl_two]
  exact Nat.ordCompl_pos 2 (by omega : 3 * N + 1 ≠ 0)

theorem two_pow_syracuseExponent_mul_syracuse (N : ℕ) :
    (2 : ℕ) ^ syracuseExponent N * syracuse N = 3 * N + 1 := by
  simpa [syracuse, Terras.oddOnly, syracuseExponent, Terras.twoAdicExponent]
    using Nat.ordProj_mul_ordCompl_eq_self (3 * N + 1) 2

theorem syracuseExponent_pos_of_odd {N : ℕ} (hN : Odd N) :
    0 < syracuseExponent N := by
  have hnum_ne : 3 * N + 1 ≠ 0 := by omega
  have hdiv : (2 : ℕ) ∣ 3 * N + 1 := by
    rcases hN with ⟨k, hk⟩
    use 3 * k + 2
    omega
  unfold syracuseExponent Terras.twoAdicExponent
  exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hnum_ne hdiv

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.CollatzBridge
section
namespace Erdos1135

namespace Tao

theorem collatz_iterate_powTwo_mul (a M : ℕ) :
    (collatzStep^[a]) ((2 : ℕ) ^ a * M) = M := by
  induction a with
  | zero =>
      simp
  | succ a ih =>
      have hEven : Even ((2 : ℕ) ^ (a + 1) * M) := by
        refine ⟨(2 : ℕ) ^ a * M, ?_⟩
        rw [pow_succ]
        ring
      rw [Function.iterate_succ_apply,
        collatzStep_eq_div_two_of_even hEven]
      have hdiv :
          ((2 : ℕ) ^ (a + 1) * M) / 2 = (2 : ℕ) ^ a * M := by
        rw [pow_succ]
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          Nat.mul_div_left ((2 : ℕ) ^ a * M) (by norm_num : 0 < (2 : ℕ))
      rw [hdiv]
      exact ih

theorem collatz_iterate_syracuse_block {M : ℕ} (hM : Odd M) :
    (collatzStep^[syracuseExponent M + 1]) M = syracuse M := by
  rw [Function.iterate_add_apply, Function.iterate_one,
    collatzStep_eq_three_mul_add_one_of_not_even
      (Nat.not_even_iff_odd.mpr hM),
    ← two_pow_syracuseExponent_mul_syracuse M]
  exact collatz_iterate_powTwo_mul (syracuseExponent M) (syracuse M)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.StoppingTime
section
namespace Erdos1135

def Reaches (a b : ℕ) : Prop :=
  ∃ m, collatzStep^[m] a = b

lemma reaches_refl (n : ℕ) : Reaches n n :=
  ⟨0, rfl⟩

lemma reaches_of_step_eq {a b : ℕ} (h : collatzStep a = b) :
    Reaches a b :=
  ⟨1, by simpa only [Function.iterate_one] using h⟩

lemma Reaches.trans {a b c : ℕ} (hab : Reaches a b) (hbc : Reaches b c) :
    Reaches a c := by
  rcases hab with ⟨m, hm⟩
  rcases hbc with ⟨n, hn⟩
  refine ⟨n + m, ?_⟩
  rw [Function.iterate_add_apply, hm, hn]

lemma iterate_collatzStep_succ_apply (m n : ℕ) :
    collatzStep^[m.succ] n = collatzStep^[m] (collatzStep n) := by
  rw [Function.iterate_succ_apply]

namespace Tao

theorem reaches_powTwo_mul (a M : ℕ) :
    Reaches ((2 : ℕ) ^ a * M) M :=
  ⟨a, collatz_iterate_powTwo_mul a M⟩

theorem reaches_syracuse {M : ℕ} (hM : Odd M) :
    Reaches M (syracuse M) :=
  ⟨syracuseExponent M + 1, collatz_iterate_syracuse_block hM⟩

theorem reaches_syracuse_iterate {M : ℕ} (hM : Odd M) (k : ℕ) :
    Reaches M ((syracuse^[k]) M) := by
  induction k generalizing M with
  | zero =>
      simpa using reaches_refl M
  | succ k ih =>
      have hhead : Reaches M (syracuse M) := reaches_syracuse hM
      have htail : Reaches (syracuse M) ((syracuse^[k]) (syracuse M)) :=
        ih (syracuse_odd M)
      simpa only [Function.iterate_succ_apply] using hhead.trans htail

end Tao

def ReachesOne (n : ℕ) : Prop :=
  Reaches n 1

lemma reachesOne_step_of_reachesOne {n : ℕ} (h : ReachesOne n) :
    ReachesOne (collatzStep n) := by
  rcases h with ⟨m, hm⟩
  cases m with
  | zero =>
      subst hm
      exact ⟨2, by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        norm_num [collatzStep, CollatzConjecture.collatzStep]⟩
  | succ m =>
      exact ⟨m, by
        simpa [iterate_collatzStep_succ_apply] using hm⟩

lemma reachesOne_iterate_of_reachesOne {n : ℕ} (h : ReachesOne n) (m : ℕ) :
    ReachesOne (collatzStep^[m] n) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
      simpa [Function.iterate_succ_apply'] using reachesOne_step_of_reachesOne ih

lemma reachesOne_tail_of_reachesOne_of_iterate_eq {a b : ℕ} {m : ℕ}
    (hiter : collatzStep^[m] a = b)
    (h : ReachesOne a) :
    ReachesOne b := by
  simpa [hiter] using reachesOne_iterate_of_reachesOne h m

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.Finite
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

theorem pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    (∑ a, (p a).toReal) = 1 := by
  have htsum := congrArg ENNReal.toReal (PMF.tsum_coe p)
  rw [ENNReal.tsum_toReal_eq (PMF.apply_ne_top p)] at htsum
  rw [tsum_fintype] at htsum
  simpa using htsum

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.Geom
section
namespace Erdos1135

namespace Tao

/- Compatibility lemma for the discrete geometric laws. The current
geometric distribution in Mathlib is a measure, so we build the PMF
directly from the convergent series. -/
private noncomputable def densityGeomMass (p : ℝ) (n : ℕ) := p * (1-p)^n

private noncomputable def densityGeom {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) : PMF ℕ := by
  have hsum : HasSum (densityGeomMass p) 1 := by
    have hh := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hu)
      (sub_lt_self (1 : ℝ) hp)).mul_left p
    rw [show (1:ℝ) - (1 - p) = p by ring, mul_inv_cancel₀ hp.ne'] at hh
    exact hh
  have pos : ∀ n, 0 ≤ densityGeomMass p n :=
    fun _ => mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hu) _)
  refine ⟨fun n => ENNReal.ofReal (densityGeomMass p n), ?_⟩
  apply CompleteLattice.summable.hasSum_iff.mpr
  rw [← ENNReal.ofReal_tsum_of_nonneg pos hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

noncomputable def geom2Nat : PMF ℕ :=
  densityGeom (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)

noncomputable def geom2PNat : PMF ℕ+ :=
  geom2Nat.map Nat.succPNat

theorem geom2Nat_apply_toReal (n : ℕ) :
    (geom2Nat n).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
  change (ENNReal.ofReal (densityGeomMass (1 / 2 : ℝ) n)).toReal =
    (1 / 2 : ℝ) ^ (n + 1)
  rw [ENNReal.toReal_ofReal]
  · unfold densityGeomMass
    ring
  · unfold densityGeomMass
    positivity

theorem geom2PNat_apply_eq_geom2Nat_pred (a : ℕ+) :
    geom2PNat a = geom2Nat ((a : ℕ) - 1) := by
  rw [geom2PNat, PMF.map_apply]
  rw [tsum_eq_single ((a : ℕ) - 1)]
  · have heq : a = Nat.succPNat ((a : ℕ) - 1) := by
      apply Subtype.ext
      exact (Nat.succ_pred_eq_of_pos a.2).symm
    rw [ite_eq_left heq]
  · intro n hn
    by_cases h : a = Nat.succPNat n
    · have hn' : n = (a : ℕ) - 1 := by
        have hnat : (a : ℕ) = n + 1 := by
          exact congrArg Subtype.val h
        omega
      exact (hn hn').elim
    · simp [h]

theorem geom2PNat_apply_toReal (a : ℕ+) :
    (geom2PNat a).toReal = (1 / 2 : ℝ) ^ (a : ℕ) := by
  rw [geom2PNat_apply_eq_geom2Nat_pred]
  rw [geom2Nat_apply_toReal]
  have h : (a : ℕ) - 1 + 1 = (a : ℕ) := Nat.succ_pred_eq_of_pos a.2
  rw [h]

noncomputable def geom4Nat : PMF ℕ :=
  densityGeom (p := (1 / 4 : ℝ)) (by norm_num) (by norm_num)

noncomputable def geom4PNat : PMF ℕ+ :=
  geom4Nat.map Nat.succPNat

theorem geom4Nat_apply_toReal (n : ℕ) :
    (geom4Nat n).toReal = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by
  change (ENNReal.ofReal (densityGeomMass (1 / 4 : ℝ) n)).toReal =
    (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n
  rw [ENNReal.toReal_ofReal]
  · unfold densityGeomMass
    ring
  · unfold densityGeomMass
    positivity

theorem geom4PNat_apply_eq_geom4Nat_pred (j : ℕ+) :
    geom4PNat j = geom4Nat ((j : ℕ) - 1) := by
  rw [geom4PNat, PMF.map_apply]
  rw [tsum_eq_single ((j : ℕ) - 1)]
  · have heq : j = Nat.succPNat ((j : ℕ) - 1) := by
      apply Subtype.ext
      exact (Nat.succ_pred_eq_of_pos j.2).symm
    rw [ite_eq_left heq]
  · intro n hn
    by_cases h : j = Nat.succPNat n
    · have hn' : n = (j : ℕ) - 1 := by
        have hnat : (j : ℕ) = n + 1 := by
          exact congrArg Subtype.val h
        omega
      exact (hn hn').elim
    · simp [h]

theorem geom4PNat_apply_toReal (j : ℕ+) :
    (geom4PNat j).toReal =
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ ((j : ℕ) - 1) := by
  rw [geom4PNat_apply_eq_geom4Nat_pred]
  rw [geom4Nat_apply_toReal]

theorem geom4PNat_apply_nat_succ_toReal (n : ℕ) :
    (geom4PNat (Nat.succPNat n)).toReal =
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by
  simp [geom4PNat_apply_toReal]

noncomputable def taoSection7Geom4FirstHitMass (j : ℕ+) : ℝ :=
  (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ ((j : ℕ) - 1)

noncomputable def taoSection7Geom4MissMass (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n

theorem tsum_geom2_positive_even_real :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 2)) = 1 / 3 := by
  calc
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 2))
        = ∑' k : ℕ, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
          apply tsum_congr
          intro k
          ring_nf
          rw [show (1 / 2 : ℝ) ^ (k * 2) = (1 / 4 : ℝ) ^ k by
            rw [Nat.mul_comm k 2, pow_mul]
            norm_num]
    _ = (1 / 4 : ℝ) * (∑' k : ℕ, (1 / 4 : ℝ) ^ k) := by
          rw [tsum_mul_left]
    _ = 1 / 3 := by
          rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
            (by norm_num : (1 / 4 : ℝ) < 1)]
          norm_num

theorem tsum_geom2_positive_odd_real :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 1)) = 2 / 3 := by
  calc
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 1))
        = ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
          apply tsum_congr
          intro k
          ring_nf
          rw [show (1 / 2 : ℝ) ^ (k * 2) = (1 / 4 : ℝ) ^ k by
            rw [Nat.mul_comm k 2, pow_mul]
            norm_num]
    _ = (1 / 2 : ℝ) * (∑' k : ℕ, (1 / 4 : ℝ) ^ k) := by
          rw [tsum_mul_left]
    _ = 2 / 3 := by
          rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
            (by norm_num : (1 / 4 : ℝ) < 1)]
          norm_num

theorem tsum_geom2PNat_even_param_toReal :
    (∑' k : ℕ,
        (geom2PNat (Nat.succPNat (2*k+1))).toReal) = 1 / 3 := by
  simpa [geom2PNat_apply_toReal,Nat.succ_eq_add_one,add_assoc] using tsum_geom2_positive_even_real

theorem tsum_geom2PNat_odd_param_toReal :
    (∑' k : ℕ,
        (geom2PNat (Nat.succPNat (2*k))).toReal) = 2 / 3 := by
  simpa [geom2PNat_apply_toReal,Nat.succ_eq_add_one] using tsum_geom2_positive_odd_real

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.Affine
section
namespace Erdos1135

namespace Tao

noncomputable def taoSingleAff (a : ℕ+) (x : ℚ) : ℚ :=
  ((3 : ℚ) * x + 1) / (2 : ℚ) ^ (a : ℕ)

def taoTupleWeight (as : List ℕ+) : ℕ :=
  (as.map fun a => (a : ℕ)).sum

noncomputable def taoOffsetList : List ℕ+ → ℚ
  | [] => 0
  | a :: as =>
      (3 : ℚ) ^ as.length / (2 : ℚ) ^ taoTupleWeight (a :: as) +
        taoOffsetList as

noncomputable def taoAffList : List ℕ+ → ℚ → ℚ
  | [], x => x
  | a :: as, x => taoAffList as (taoSingleAff a x)

def syracuseValuationPNatList : (n N : ℕ) → Odd N → List ℕ+
  | 0, _N, _hN => []
  | n + 1, N, hN =>
      ⟨syracuseExponent N, syracuseExponent_pos_of_odd hN⟩ ::
        syracuseValuationPNatList n (syracuse N) (syracuse_odd N)

theorem taoAffList_closed (as : List ℕ+) (x : ℚ) :
    taoAffList as x =
      (3 : ℚ) ^ as.length / (2 : ℚ) ^ taoTupleWeight as * x +
        taoOffsetList as := by
  induction as generalizing x with
  | nil =>
      simp [taoAffList, taoTupleWeight, taoOffsetList]
  | cons a as ih =>
      simp [taoAffList, taoSingleAff, taoTupleWeight, taoOffsetList, ih]
      ring_nf

theorem syracuse_one_step_eq_taoSingleAff {N : ℕ} (hN : Odd N) :
    (syracuse N : ℚ) =
      taoSingleAff ⟨syracuseExponent N, syracuseExponent_pos_of_odd hN⟩ (N : ℚ) := by
  unfold syracuse Terras.oddOnly syracuseExponent Terras.twoAdicExponent taoSingleAff
  rw [Nat.cast_div_charZero (Nat.ordProj_dvd (3 * N + 1) 2)]
  norm_num

theorem syracuse_iterate_eq_taoAffList (n N : ℕ) (hN : Odd N) :
    ((syracuse^[n]) N : ℚ) = taoAffList (syracuseValuationPNatList n N hN) (N : ℚ) := by
  induction n generalizing N with
  | zero =>
      simp [syracuseValuationPNatList, taoAffList]
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      simp [syracuseValuationPNatList, taoAffList]
      rw [← syracuse_one_step_eq_taoSingleAff hN]
      exact ih (syracuse N) (syracuse_odd N)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.Truncation
section
namespace Erdos1135

namespace Tao

abbrev PNatBelow (M : ℕ) : Type :=
  {a : Fin M // 0 < (a : ℕ)}

namespace PNatBelow

def toPNat {M : ℕ} (a : PNatBelow M) : ℕ+ :=
  ⟨a.1, a.2⟩

instance (M : ℕ) : Fintype (PNatBelow M) := inferInstance

end PNatBelow

abbrev BoundedValuationTuple (n M : ℕ) : Type :=
  {v : Fin n → PNatBelow M //
    (Finset.univ.sum fun i => (PNatBelow.toPNat (v i) : ℕ)) < M}

namespace BoundedValuationTuple

instance (n M : ℕ) : Fintype (BoundedValuationTuple n M) := inferInstance

def toList {n M : ℕ} (v : BoundedValuationTuple n M) : List ℕ+ :=
  List.ofFn fun i : Fin n => PNatBelow.toPNat (v.1 i)

theorem toList_length {n M : ℕ} (v : BoundedValuationTuple n M) :
    (toList v).length = n := by
  simp [toList]

end BoundedValuationTuple

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.ParityBridge
section
namespace Erdos1135

namespace Tao

theorem syracuse_iterate_odd (n N : ℕ) (hN : Odd N) :
    Odd ((syracuse^[n]) N) := by
  induction n generalizing N with
  | zero =>
      simpa using hN
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih (syracuse N) (syracuse_odd N)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.ValuationDistribution
section
namespace Erdos1135

namespace Tao

noncomputable def geom2PNatListMass (as : List ℕ+) : ℝ :=
  (as.map fun a => (geom2PNat a).toReal).prod

theorem one_div_two_pow_eq_inv_pow (n : ℕ) :
    (1 / 2 : ℝ) ^ n = (1 : ℝ) / (2 ^ n : ℝ) := by
  induction n with
  | zero =>
      norm_num
  | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      field_simp [pow_ne_zero]

theorem geom2PNatListMass_eq_pow (as : List ℕ+) :
    geom2PNatListMass as = (1 / 2 : ℝ) ^ taoTupleWeight as := by
  induction as with
  | nil =>
      simp [geom2PNatListMass, taoTupleWeight]
  | cons a as ih =>
      rw [geom2PNatListMass] at ih
      simp [taoTupleWeight, geom2PNat_apply_toReal] at ih
      simp [geom2PNatListMass, taoTupleWeight, geom2PNat_apply_toReal, ih, pow_add]

theorem geom2PNatListMass_eq_inv_pow (as : List ℕ+) :
    geom2PNatListMass as = (1 : ℝ) / (2 ^ taoTupleWeight as : ℝ) := by
  rw [geom2PNatListMass_eq_pow, one_div_two_pow_eq_inv_pow]

noncomputable def geom2PNatListPMF : ℕ → PMF (List ℕ+)
  | 0 => PMF.pure []
  | n + 1 => geom2PNat.bind fun a =>
      (geom2PNatListPMF n).map fun as => a :: as

theorem geom2PNatListPMF_succ_apply_cons (n : ℕ) (a : ℕ+) (as : List ℕ+) :
    geom2PNatListPMF (n + 1) (a :: as) =
      geom2PNat a * geom2PNatListPMF n as := by
  classical
  rw [geom2PNatListPMF, PMF.bind_apply]
  have hmap : ∀ a' : ℕ+,
      ((geom2PNatListPMF n).map fun bs => a' :: bs) (a :: as) =
        if a = a' then geom2PNatListPMF n as else 0 := by
    intro a'
    rw [PMF.map_apply]
    by_cases h : a = a'
    · subst h
      rw [tsum_eq_single as]
      · simp
      · intro bs hbs
        have hc : ¬ a :: as = a :: bs := by
          intro hcons
          exact hbs (List.cons.inj hcons).2.symm
        simp [hc]
    · have hnone : ∀ bs : List ℕ+, ¬ a :: as = a' :: bs := by
        intro bs hcons
        exact h (List.cons.inj hcons).1
      simp [h, hnone]
  calc
    (∑' a' : ℕ+,
        geom2PNat a' * ((geom2PNatListPMF n).map fun bs => a' :: bs) (a :: as))
        = ∑' a' : ℕ+,
            geom2PNat a' * (if a = a' then geom2PNatListPMF n as else 0) := by
          apply tsum_congr
          intro a'
          rw [hmap a']
    _ = geom2PNat a * geom2PNatListPMF n as := by
          rw [tsum_eq_single a]
          · simp
          · intro a' ha'
            simp [ha'.symm]

theorem geom2PNatListPMF_apply_length_toReal (as : List ℕ+) :
    (geom2PNatListPMF as.length as).toReal = geom2PNatListMass as := by
  induction as with
  | nil =>
      simp [geom2PNatListPMF, geom2PNatListMass]
  | cons a as ih =>
      rw [List.length_cons, geom2PNatListPMF_succ_apply_cons]
      rw [ENNReal.toReal_mul, ih]
      simp [geom2PNatListMass]

theorem geom2PNatListPMF_apply_length_toReal_eq_weight (as : List ℕ+) :
    (geom2PNatListPMF as.length as).toReal =
      (1 / 2 : ℝ) ^ taoTupleWeight as := by
  rw [geom2PNatListPMF_apply_length_toReal, geom2PNatListMass_eq_pow]

theorem geom2PNatListPMF_succ_apply_nil (n : ℕ) :
    geom2PNatListPMF (n + 1) [] = 0 := by
  classical
  rw [geom2PNatListPMF, PMF.bind_apply]
  simp [PMF.map_apply]

theorem geom2PNatListPMF_apply_eq_zero_of_length_ne
    (n : ℕ) (as : List ℕ+) (h : as.length ≠ n) :
    geom2PNatListPMF n as = 0 := by
  induction n generalizing as with
  | zero =>
      cases as with
      | nil => exact (h rfl).elim
      | cons a as => simp [geom2PNatListPMF]
  | succ n ih =>
      cases as with
      | nil =>
          exact geom2PNatListPMF_succ_apply_nil n
      | cons a as =>
          rw [geom2PNatListPMF_succ_apply_cons]
          have htail : as.length ≠ n := by
            intro hs
            exact h (by simp [hs])
          rw [ih as htail, mul_zero]

theorem geom2PNatListPMF_support_length_eq
    {n : ℕ} {as : List ℕ+}
    (has : as ∈ (geom2PNatListPMF n).support) :
    as.length = n := by
  by_contra hlength
  have hnonzero : geom2PNatListPMF n as ≠ 0 :=
    ((geom2PNatListPMF n).mem_support_iff as).mp has
  exact hnonzero
    (geom2PNatListPMF_apply_eq_zero_of_length_ne n as hlength)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.Syrac
section
namespace Erdos1135

namespace Tao

noncomputable def syracStep (n : ℕ)
    (y : ZMod (3 ^ n)) (a : ℕ+) : ZMod (3 ^ (n + 1)) :=
  (((2 : ZMod (3 ^ (n + 1))) ^ (a : ℕ))⁻¹) *
    ((3 : ZMod (3 ^ (n + 1))) * (y.val : ZMod (3 ^ (n + 1))) + 1)

noncomputable def syracPMF : (n : ℕ) → PMF (ZMod (3 ^ n))
  | 0 => PMF.pure 0
  | n + 1 =>
      (syracPMF n).bind fun y =>
        geom2PNat.map fun a => syracStep n y a

theorem syracStep_zero_even (k : ℕ) :
    syracStep 0 (0 : ZMod (3 ^ 0)) ⟨2 * k + 2, by omega⟩ =
      (1 : ZMod (3 ^ (0 + 1))) := by
  simp [syracStep]
  rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
  change (4 : ZMod 3) ^ (k + 1) = 1
  rw [show (4 : ZMod 3) = 1 by decide]
  simp

theorem syracStep_zero_odd (k : ℕ) :
    syracStep 0 (0 : ZMod (3 ^ 0)) ⟨2 * k + 1, by omega⟩ =
      (2 : ZMod (3 ^ (0 + 1))) := by
  simp [syracStep]
  have heven : (2 : ZMod (3 ^ (0 + 1))) ^ (2 * k) = 1 := by
    rw [pow_mul]
    change (4 : ZMod 3) ^ k = 1
    rw [show (4 : ZMod 3) = 1 by decide]
    simp
  have hpow : (2 : ZMod (3 ^ (0 + 1))) ^ (2 * k + 1) = 2 := by
    calc
      (2 : ZMod (3 ^ (0 + 1))) ^ (2 * k + 1)
          = (2 : ZMod (3 ^ (0 + 1))) ^ (2 * k) * 2 := by
            exact pow_succ (2 : ZMod (3 ^ (0 + 1))) (2 * k)
      _ = 1 * 2 := by rw [heven]
      _ = 2 := by norm_num
  rw [hpow]
  change ((2 : ZMod 3)⁻¹ = 2)
  exact inv_eq_of_mul_eq_one_right (by decide : (2 : ZMod 3) * 2 = 1)

theorem syracPMF_one_eq_map :
    syracPMF 1 =
      geom2PNat.map fun a => syracStep 0 (0 : ZMod (3 ^ 0)) a := by
  ext x
  simp [syracPMF]

private def syracEvenExp (k : ℕ) : ℕ+ :=
  ⟨2 * k + 2, by omega⟩

private def syracOddExp (k : ℕ) : ℕ+ :=
  ⟨2 * k + 1, by omega⟩

private theorem syracStep_zero_even_exp (k : ℕ) :
    syracStep 0 (0 : ZMod (3 ^ 0)) (syracEvenExp k) =
      (1 : ZMod (3 ^ (0 + 1))) := by
  simpa [syracEvenExp] using syracStep_zero_even k

private theorem syracStep_zero_odd_exp (k : ℕ) :
    syracStep 0 (0 : ZMod (3 ^ 0)) (syracOddExp k) =
      (2 : ZMod (3 ^ (0 + 1))) := by
  simpa [syracOddExp] using syracStep_zero_odd k

private theorem syracStep_zero_ne_zero (a : ℕ+) :
    syracStep 0 (0 : ZMod (3 ^ 0)) a ≠ (0 : ZMod (3 ^ (0 + 1))) := by
  rcases Nat.even_or_odd' (a : ℕ) with ⟨k, hk | hk⟩
  · cases k with
    | zero =>
        exfalso
        have : (a : ℕ) = 0 := by simpa only [Nat.mul_zero] using hk
        exact (Nat.ne_of_gt a.2) this
    | succ k =>
        have ha : a = syracEvenExp k := by
          apply Subtype.ext
          change (a : ℕ) = 2 * k + 2
          omega
        rw [ha, syracStep_zero_even_exp]
        decide
  · have ha : a = syracOddExp k := by
      apply Subtype.ext
      change (a : ℕ) = 2 * k + 1
      omega
    rw [ha, syracStep_zero_odd_exp]
    decide

private theorem syracStep_zero_eq_one_iff (a : ℕ+) :
    syracStep 0 (0 : ZMod (3 ^ 0)) a = (1 : ZMod (3 ^ (0 + 1))) ↔
      ∃ k : ℕ, a = syracEvenExp k := by
  constructor
  · intro h
    rcases Nat.even_or_odd' (a : ℕ) with ⟨k, hk | hk⟩
    · cases k with
      | zero =>
          exfalso
          have : (a : ℕ) = 0 := by simpa only [Nat.mul_zero] using hk
          exact (Nat.ne_of_gt a.2) this
      | succ k =>
          refine ⟨k, ?_⟩
          apply Subtype.ext
          change (a : ℕ) = 2 * k + 2
          omega
    · have ha : a = syracOddExp k := by
        apply Subtype.ext
        change (a : ℕ) = 2 * k + 1
        omega
      rw [ha, syracStep_zero_odd_exp] at h
      exfalso
      exact (by decide : ¬((2 : ZMod (3 ^ (0 + 1))) = 1)) h
  · rintro ⟨k, rfl⟩
    exact syracStep_zero_even_exp k

private theorem syracStep_zero_eq_two_iff (a : ℕ+) :
    syracStep 0 (0 : ZMod (3 ^ 0)) a = (2 : ZMod (3 ^ (0 + 1))) ↔
      ∃ k : ℕ, a = syracOddExp k := by
  constructor
  · intro h
    rcases Nat.even_or_odd' (a : ℕ) with ⟨k, hk | hk⟩
    · cases k with
      | zero =>
          exfalso
          have : (a : ℕ) = 0 := by simpa only [Nat.mul_zero] using hk
          exact (Nat.ne_of_gt a.2) this
      | succ k =>
          have ha : a = syracEvenExp k := by
            apply Subtype.ext
            change (a : ℕ) = 2 * k + 2
            omega
          rw [ha, syracStep_zero_even_exp] at h
          exfalso
          exact (by decide : ¬((1 : ZMod (3 ^ (0 + 1))) = 2)) h
    · refine ⟨k, ?_⟩
      apply Subtype.ext
      change (a : ℕ) = 2 * k + 1
      omega
  · rintro ⟨k, rfl⟩
    exact syracStep_zero_odd_exp k

theorem syracPMF_one_apply_zero :
    syracPMF 1 (0 : ZMod (3 ^ 1)) = 0 := by
  rw [syracPMF_one_eq_map, PMF.map_apply]
  rw [tsum_eq_zero_iff]
  intro a
  by_cases hz : (0 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a
  · exact (syracStep_zero_ne_zero a hz.symm).elim
  · simp [hz]

private theorem tsum_indicator_range_eq_of_injective (e : ℕ → ℕ+)
    (hinj : Function.Injective e) (g : ℕ+ → ℝ) :
    (∑' a : ℕ+, (Set.range e).indicator g a) = ∑' k : ℕ, g (e k) := by
  calc
    (∑' a : ℕ+, (Set.range e).indicator g a)
        = ∑' a : Set.range e, g a := by
          exact (tsum_subtype (Set.range e) g).symm
    _ = ∑' k : ℕ, g (e k) := by
          simpa using ((Equiv.ofInjective e hinj).tsum_eq
            (fun a : Set.range e => g a)).symm

private theorem syracEvenExp_injective : Function.Injective syracEvenExp := by
  intro i j h
  have hval : 2 * i + 2 = 2 * j + 2 := congrArg Subtype.val h
  omega

private theorem syracOddExp_injective : Function.Injective syracOddExp := by
  intro i j h
  have hval : 2 * i + 1 = 2 * j + 1 := congrArg Subtype.val h
  omega

private theorem syracPMF_one_apply_one_toReal_eq_fiber :
    (syracPMF 1 (1 : ZMod (3 ^ 1))).toReal =
      ∑' a : ℕ+,
        (if (1 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a
          then geom2PNat a else 0).toReal := by
  rw [syracPMF_one_eq_map, PMF.map_apply]
  rw [ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro a
    by_cases h : (1 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a <;> simp [h]
  · intro a
    by_cases h : (1 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a
    · simp [h, PMF.apply_ne_top]
    · simp [h]

private theorem syracPMF_one_apply_two_toReal_eq_fiber :
    (syracPMF 1 (2 : ZMod (3 ^ 1))).toReal =
      ∑' a : ℕ+,
        (if (2 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a
          then geom2PNat a else 0).toReal := by
  rw [syracPMF_one_eq_map, PMF.map_apply]
  rw [ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro a
    by_cases h : (2 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a <;> simp [h]
  · intro a
    by_cases h : (2 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a
    · simp [h, PMF.apply_ne_top]
    · simp [h]

private theorem tsum_syrac_one_fiber_eq_even_mass :
    (∑' a : ℕ+,
        (if (1 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a
          then geom2PNat a else 0).toReal) =
      ∑' k : ℕ, (geom2PNat (syracEvenExp k)).toReal := by
  calc
    (∑' a : ℕ+,
        (if (1 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a
          then geom2PNat a else 0).toReal)
        = ∑' a : ℕ+,
            (Set.range syracEvenExp).indicator
              (fun a : ℕ+ => (geom2PNat a).toReal) a := by
          apply tsum_congr
          intro a
          have hcond :
              ((1 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a) ↔
                ∃ k : ℕ, a = syracEvenExp k := by
            rw [eq_comm, syracStep_zero_eq_one_iff]
          by_cases h : ∃ k : ℕ, a = syracEvenExp k
          · have hstep :
                (1 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a :=
              hcond.mpr h
            have hrange : a ∈ Set.range syracEvenExp := by
              rcases h with ⟨k, hk⟩
              exact ⟨k, hk.symm⟩
            simp [hstep, hrange]
          · have hstep :
                ¬ (1 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a := by
              intro hs
              exact h (hcond.mp hs)
            have hrange : a ∉ Set.range syracEvenExp := by
              rintro ⟨k, hk⟩
              exact h ⟨k, hk.symm⟩
            simp [hstep, hrange]
    _ = ∑' k : ℕ, (geom2PNat (syracEvenExp k)).toReal := by
          exact tsum_indicator_range_eq_of_injective syracEvenExp syracEvenExp_injective
            (fun a : ℕ+ => (geom2PNat a).toReal)

private theorem tsum_syrac_two_fiber_eq_odd_mass :
    (∑' a : ℕ+,
        (if (2 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a
          then geom2PNat a else 0).toReal) =
      ∑' k : ℕ, (geom2PNat (syracOddExp k)).toReal := by
  calc
    (∑' a : ℕ+,
        (if (2 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a
          then geom2PNat a else 0).toReal)
        = ∑' a : ℕ+,
            (Set.range syracOddExp).indicator
              (fun a : ℕ+ => (geom2PNat a).toReal) a := by
          apply tsum_congr
          intro a
          have hcond :
              ((2 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a) ↔
                ∃ k : ℕ, a = syracOddExp k := by
            rw [eq_comm, syracStep_zero_eq_two_iff]
          by_cases h : ∃ k : ℕ, a = syracOddExp k
          · have hstep :
                (2 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a :=
              hcond.mpr h
            have hrange : a ∈ Set.range syracOddExp := by
              rcases h with ⟨k, hk⟩
              exact ⟨k, hk.symm⟩
            simp [hstep, hrange]
          · have hstep :
                ¬ (2 : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) a := by
              intro hs
              exact h (hcond.mp hs)
            have hrange : a ∉ Set.range syracOddExp := by
              rintro ⟨k, hk⟩
              exact h ⟨k, hk.symm⟩
            simp [hstep, hrange]
    _ = ∑' k : ℕ, (geom2PNat (syracOddExp k)).toReal := by
          exact tsum_indicator_range_eq_of_injective syracOddExp syracOddExp_injective
            (fun a : ℕ+ => (geom2PNat a).toReal)

private theorem syracPMF_one_apply_one_toReal :
    (syracPMF 1 (1 : ZMod (3 ^ 1))).toReal = 1 / 3 := by
  rw [syracPMF_one_apply_one_toReal_eq_fiber, tsum_syrac_one_fiber_eq_even_mass]
  exact tsum_geom2PNat_even_param_toReal

private theorem syracPMF_one_apply_two_toReal :
    (syracPMF 1 (2 : ZMod (3 ^ 1))).toReal = 2 / 3 := by
  rw [syracPMF_one_apply_two_toReal_eq_fiber, tsum_syrac_two_fiber_eq_odd_mass]
  exact tsum_geom2PNat_odd_param_toReal

theorem syracPMF_one_apply_one :
    syracPMF 1 (1 : ZMod (3 ^ 1)) = ENNReal.ofReal (1 / 3 : ℝ) := by
  apply (ENNReal.toReal_eq_toReal_iff'
    (PMF.apply_ne_top (syracPMF 1) (1 : ZMod (3 ^ 1)))
    ENNReal.ofReal_ne_top).mp
  rw [syracPMF_one_apply_one_toReal]
  rw [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 3 : ℝ))]

theorem syracPMF_one_apply_two :
    syracPMF 1 (2 : ZMod (3 ^ 1)) = ENNReal.ofReal (2 / 3 : ℝ) := by
  apply (ENNReal.toReal_eq_toReal_iff'
    (PMF.apply_ne_top (syracPMF 1) (2 : ZMod (3 ^ 1)))
    ENNReal.ofReal_ne_top).mp
  rw [syracPMF_one_apply_two_toReal]
  rw [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (2 / 3 : ℝ))]

theorem syracPMF_one_apply (x : ZMod (3 ^ 1)) :
    syracPMF 1 x =
      if x = 0 then 0
      else if x = 1 then ENNReal.ofReal (1 / 3 : ℝ)
      else ENNReal.ofReal (2 / 3 : ℝ) := by
  fin_cases x
  · change syracPMF 1 (0 : ZMod (3 ^ 1)) =
      if (0 : ZMod (3 ^ 1)) = 0 then 0
      else if (0 : ZMod (3 ^ 1)) = 1 then ENNReal.ofReal (1 / 3 : ℝ)
      else ENNReal.ofReal (2 / 3 : ℝ)
    rw [syracPMF_one_apply_zero]
    simp
  · change syracPMF 1 (1 : ZMod (3 ^ 1)) =
      if (1 : ZMod (3 ^ 1)) = 0 then 0
      else if (1 : ZMod (3 ^ 1)) = 1 then ENNReal.ofReal (1 / 3 : ℝ)
      else ENNReal.ofReal (2 / 3 : ℝ)
    rw [syracPMF_one_apply_one]
    simp [show ¬((1 : ZMod (3 ^ 1)) = 0) by decide]
  · change syracPMF 1 (2 : ZMod (3 ^ 1)) =
      if (2 : ZMod (3 ^ 1)) = 0 then 0
      else if (2 : ZMod (3 ^ 1)) = 1 then ENNReal.ofReal (1 / 3 : ℝ)
      else ENNReal.ofReal (2 / 3 : ℝ)
    rw [syracPMF_one_apply_two]
    simp [show ¬((2 : ZMod (3 ^ 1)) = 0) by decide,
      show ¬((2 : ZMod (3 ^ 1)) = 1) by decide]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Basic
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable def pmfComplexMass {α : Type*} (p : PMF α) : α → ℂ :=
  fun x => ((p x).toReal : ℂ)

noncomputable def taoForwardDFTKernel {N : ℕ} [NeZero N] (x ξ : ZMod N) : ℂ :=
  ZMod.stdAddChar (-(x * ξ))

theorem tao_dft_apply {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (ξ : ZMod N) :
    ZMod.dft Φ ξ = ∑ x : ZMod N, taoForwardDFTKernel x ξ • Φ x := by
  rw [ZMod.dft_apply]
  simp [taoForwardDFTKernel]

theorem tao_dft_pmfComplexMass_apply {N : ℕ} [NeZero N]
    (p : PMF (ZMod N)) (ξ : ZMod N) :
    ZMod.dft (pmfComplexMass p) ξ =
      ∑ x : ZMod N, taoForwardDFTKernel x ξ * (((p x).toReal : ℝ) : ℂ) := by
  rw [tao_dft_apply]
  simp [taoForwardDFTKernel, pmfComplexMass, smul_eq_mul]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.DecayStatement
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

def zmodThreeMultiple (n : ℕ) (ξ : ZMod (3 ^ n)) : Prop :=
  ∃ η : ZMod (3 ^ n), ξ = (3 : ZMod (3 ^ n)) * η

def zmodThreePrimitive (n : ℕ) (ξ : ZMod (3 ^ n)) : Prop :=
  ¬ zmodThreeMultiple n ξ

def syracPMFPrimitiveDFTBound (n : ℕ) (B : ℝ) : Prop :=
  ∀ ξ : ZMod (3 ^ n), zmodThreePrimitive n ξ →
    ‖ZMod.dft (pmfComplexMass (syracPMF n)) ξ‖ ≤ B

def syracPMFPrimitivePolynomialDecayAt (A : ℕ) (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    syracPMFPrimitiveDFTBound n (C / (n : ℝ) ^ A)

theorem syracPMFPrimitivePolynomialDecayAt.apply
    {A n : ℕ} {C : ℝ}
    (h : syracPMFPrimitivePolynomialDecayAt A C) (hn : 1 ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : zmodThreePrimitive n ξ) :
    ‖ZMod.dft (pmfComplexMass (syracPMF n)) ξ‖ ≤ C / (n : ℝ) ^ A :=
  h n hn ξ hξ

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.Pascal
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable def geom2PNatPairMass (a b : ℕ+) : ℝ :=
  (geom2PNat a).toReal * (geom2PNat b).toReal

theorem geom2PNatPairMass_eq_pow (a b : ℕ+) :
    geom2PNatPairMass a b = (1 / 2 : ℝ) ^ ((a : ℕ) + (b : ℕ)) := by
  simp [geom2PNatPairMass, geom2PNat_apply_toReal, pow_add]

noncomputable def pascalGeom2PairMass (b : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 (b - 1), (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (b - a)

theorem pascalGeom2PairMass_eq (b : ℕ) (hb : 2 ≤ b) :
    pascalGeom2PairMass b = ((b - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b := by
  have hterm :
      ∀ a ∈ Finset.Icc 1 (b - 1),
        (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (b - a) = (1 / 2 : ℝ) ^ b := by
    intro a ha
    have ha_le : a ≤ b := by
      have ha_upper : a ≤ b - 1 := (Finset.mem_Icc.mp ha).2
      exact ha_upper.trans (Nat.sub_le b 1)
    rw [← pow_add]
    congr 1
    omega
  calc
    pascalGeom2PairMass b
        = ∑ _a ∈ Finset.Icc 1 (b - 1), (1 / 2 : ℝ) ^ b := by
          unfold pascalGeom2PairMass
          exact Finset.sum_congr rfl hterm
    _ = ((Finset.Icc 1 (b - 1)).card : ℝ) * (1 / 2 : ℝ) ^ b := by
          simp [nsmul_eq_mul]
    _ = ((b - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b := by
          have hcard : (Finset.Icc 1 (b - 1)).card = b - 1 := by
            rw [Nat.card_Icc]
            omega
          rw [hcard]

theorem pascalGeom2PairMass_three :
    pascalGeom2PairMass 3 = (1 / 4 : ℝ) := by
  calc
    pascalGeom2PairMass 3 = ((3 - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 3 := by
      exact pascalGeom2PairMass_eq 3 (by norm_num)
    _ = (1 / 4 : ℝ) := by norm_num

theorem geom2PNatPairMass_one_two :
    geom2PNatPairMass (1 : ℕ+) (2 : ℕ+) = (1 / 8 : ℝ) := by
  norm_num [geom2PNatPairMass_eq_pow]

theorem geom2PNatPairMass_two_one :
    geom2PNatPairMass (2 : ℕ+) (1 : ℕ+) = (1 / 8 : ℝ) := by
  norm_num [geom2PNatPairMass_eq_pow]

theorem geom2PNatPairMass_one_two_div_pascal_three :
    geom2PNatPairMass (1 : ℕ+) (2 : ℕ+) / pascalGeom2PairMass 3 = (1 / 2 : ℝ) := by
  rw [geom2PNatPairMass_one_two, pascalGeom2PairMass_three]
  norm_num

theorem geom2PNatPairMass_two_one_div_pascal_three :
    geom2PNatPairMass (2 : ℕ+) (1 : ℕ+) / pascalGeom2PairMass 3 = (1 / 2 : ℝ) := by
  rw [geom2PNatPairMass_two_one, pascalGeom2PairMass_three]
  norm_num

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Section7Character
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

private noncomputable def prefixWeight (as : List ℕ+) (k : ℕ) : ℕ :=
  taoTupleWeight (as.take k)

noncomputable def taoSection7OffsetZMod (n : ℕ) (as : List ℕ+) : ZMod (3 ^ n) :=
  ∑ i ∈ Finset.range n,
    (3 : ZMod (3 ^ n)) ^ i *
      (((2 : ZMod (3 ^ n)) ^ prefixWeight as (i + 1))⁻¹)

noncomputable def taoSection7OffsetSummand
    (N : ℕ) (as : List ℕ+) (i : ℕ) : ZMod (3 ^ N) :=
  (3 : ZMod (3 ^ N)) ^ i *
    (((2 : ZMod (3 ^ N)) ^ taoTupleWeight (as.take (i + 1)))⁻¹)

noncomputable def taoSection7OffsetPrefix
    (N k : ℕ) (as : List ℕ+) : ZMod (3 ^ N) :=
  ∑ i ∈ Finset.range k, taoSection7OffsetSummand N as i

theorem taoSection7OffsetZMod_eq_offsetPrefix
    (N : ℕ) (as : List ℕ+) :
    taoSection7OffsetZMod N as = taoSection7OffsetPrefix N N as := by
  rfl

private noncomputable def section7CharacterTwoUnit (n : ℕ) : (ZMod (3 ^ n))ˣ :=
  ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right n (by decide : Nat.Coprime 2 3))

private theorem section7CharacterTwoUnit_coe (n : ℕ) :
    (section7CharacterTwoUnit n : ZMod (3 ^ n)) = 2 := by
  simp [section7CharacterTwoUnit]

private theorem section7Character_cast_two_unit (n : ℕ) :
    (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n)))
        (section7CharacterTwoUnit (n + 1) : ZMod (3 ^ (n + 1))) =
      (section7CharacterTwoUnit n : ZMod (3 ^ n)) := by
  rw [section7CharacterTwoUnit_coe, section7CharacterTwoUnit_coe]
  rw [ZMod.castHom_apply]
  exact ZMod.cast_natCast (Nat.pow_dvd_pow 3 (Nat.le_succ n)) 2

private theorem section7Character_cast_two_unit_pow_inv (n k : ℕ) :
    (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n)))
        (((section7CharacterTwoUnit (n + 1)) ^ k)⁻¹ : (ZMod (3 ^ (n + 1)))ˣ) =
      (((section7CharacterTwoUnit n) ^ k)⁻¹ : (ZMod (3 ^ n))ˣ) := by
  change ((Units.map (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n)))
        (((section7CharacterTwoUnit (n + 1)) ^ k)⁻¹) : (ZMod (3 ^ n))ˣ) :
          ZMod (3 ^ n)) =
      (((section7CharacterTwoUnit n) ^ k)⁻¹ : (ZMod (3 ^ n))ˣ)
  have hu : Units.map
      (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n)))
      (section7CharacterTwoUnit (n + 1)) = section7CharacterTwoUnit n := by
    apply Units.ext
    exact section7Character_cast_two_unit n
  rw [map_inv, map_pow, hu]

private theorem section7Character_castHom_inv_two_pow (n k : ℕ) :
    (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n)))
        (((2 : ZMod (3 ^ (n + 1))) ^ k)⁻¹) =
      (((2 : ZMod (3 ^ n)) ^ k)⁻¹) := by
  calc
    (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n)))
        (((2 : ZMod (3 ^ (n + 1))) ^ k)⁻¹)
        = (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n)))
            ((((section7CharacterTwoUnit (n + 1)) ^ k :
                (ZMod (3 ^ (n + 1)))ˣ) : ZMod (3 ^ (n + 1)))⁻¹) := by
            simp [section7CharacterTwoUnit_coe]
    _ = (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n)))
            (((((section7CharacterTwoUnit (n + 1)) ^ k)⁻¹ :
                (ZMod (3 ^ (n + 1)))ˣ) : ZMod (3 ^ (n + 1)))) := by
            rw [ZMod.inv_coe_unit]
    _ = (((((section7CharacterTwoUnit n) ^ k)⁻¹ : (ZMod (3 ^ n))ˣ) :
          ZMod (3 ^ n))) := by
            exact section7Character_cast_two_unit_pow_inv n k
    _ = (((2 : ZMod (3 ^ n)) ^ k)⁻¹) := by
            rw [← ZMod.inv_coe_unit]
            simp [section7CharacterTwoUnit_coe]

private theorem section7Character_castHom_three_pow (n i : ℕ) :
    (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n)))
        ((3 : ZMod (3 ^ (n + 1))) ^ i) =
      ((3 : ZMod (3 ^ n)) ^ i) := by
  rw [map_pow]
  congr 1
  rw [ZMod.castHom_apply]
  exact ZMod.cast_natCast (Nat.pow_dvd_pow 3 (Nat.le_succ n)) 3

private theorem section7Character_cast_highOffset (n : ℕ) (as : List ℕ+) :
    (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n)))
      (∑ i ∈ Finset.range n,
        (3 : ZMod (3 ^ (n + 1))) ^ i *
          (((2 : ZMod (3 ^ (n + 1))) ^ prefixWeight as (i + 1))⁻¹)) =
    taoSection7OffsetZMod n as := by
  unfold taoSection7OffsetZMod
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [map_mul, section7Character_castHom_three_pow, section7Character_castHom_inv_two_pow]

private theorem section7Character_three_mul_val_eq_three_mul_of_cast_eq
    (n : ℕ) (e : ZMod (3 ^ (n + 1))) (x : ZMod (3 ^ n))
    (h : (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n))) e = x) :
    (3 : ZMod (3 ^ (n + 1))) * (x.val : ZMod (3 ^ (n + 1))) = 3 * e := by
  have hlow : (e.val : ZMod (3 ^ n)) = x := by
    rw [ZMod.castHom_apply] at h
    rw [ZMod.cast_eq_val] at h
    exact h
  have hmod : e.val ≡ x.val [MOD 3 ^ n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [hlow, ZMod.natCast_zmod_val]
  have hmod3 : 3 * e.val ≡ 3 * x.val [MOD 3 ^ (n + 1)] := by
    simpa [pow_succ'] using Nat.ModEq.mul_left' 3 hmod
  rw [← ZMod.natCast_zmod_val e]
  simpa [Nat.cast_mul] using
    (ZMod.natCast_eq_natCast_iff (3 * x.val) (3 * e.val) (3 ^ (n + 1))).mpr
      hmod3.symm

private theorem section7Character_inv_two_pow_add (n a b : ℕ) :
    (((2 : ZMod (3 ^ n)) ^ (a + b))⁻¹) =
      (((2 : ZMod (3 ^ n)) ^ a)⁻¹) * (((2 : ZMod (3 ^ n)) ^ b)⁻¹) := by
  calc
    (((2 : ZMod (3 ^ n)) ^ (a + b))⁻¹)
        = (((((section7CharacterTwoUnit n) ^ (a + b) :
            (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n)))⁻¹) := by
            simp [section7CharacterTwoUnit_coe]
    _ = (((((section7CharacterTwoUnit n) ^ (a + b))⁻¹ :
          (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n))) := by
            rw [ZMod.inv_coe_unit]
    _ = (((((section7CharacterTwoUnit n) ^ a)⁻¹ *
          ((section7CharacterTwoUnit n) ^ b)⁻¹ : (ZMod (3 ^ n))ˣ) :
          ZMod (3 ^ n))) := by
            congr 1
            rw [pow_add]
            simp [mul_comm]
    _ = (((2 : ZMod (3 ^ n)) ^ a)⁻¹) * (((2 : ZMod (3 ^ n)) ^ b)⁻¹) := by
            rw [Units.val_mul, ← ZMod.inv_coe_unit, ← ZMod.inv_coe_unit]
            simp [section7CharacterTwoUnit_coe]

private theorem prefixWeight_cons_succ (a : ℕ+) (as : List ℕ+) (i : ℕ) :
    prefixWeight (a :: as) (i + 1) = (a : ℕ) + prefixWeight as i := by
  simp [prefixWeight, taoTupleWeight, List.take_succ_cons]

private theorem prefixWeight_zero (as : List ℕ+) :
    prefixWeight as 0 = 0 := by
  simp [prefixWeight, taoTupleWeight]

theorem taoSection7OffsetZMod_cons
    (n : ℕ) (a : ℕ+) (as : List ℕ+) :
    taoSection7OffsetZMod (n + 1) (a :: as) =
      syracStep n (taoSection7OffsetZMod n as) a := by
  let liftedTail : ZMod (3 ^ (n + 1)) :=
    ∑ i ∈ Finset.range n,
      (3 : ZMod (3 ^ (n + 1))) ^ i *
        (((2 : ZMod (3 ^ (n + 1))) ^ prefixWeight as (i + 1))⁻¹)
  have htailCast :
      (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3 ^ n))) liftedTail =
        taoSection7OffsetZMod n as := by
    simpa [liftedTail] using section7Character_cast_highOffset n as
  have htailVal :
      (3 : ZMod (3 ^ (n + 1))) *
          ((taoSection7OffsetZMod n as).val : ZMod (3 ^ (n + 1))) =
        3 * liftedTail :=
    section7Character_three_mul_val_eq_three_mul_of_cast_eq n liftedTail
      (taoSection7OffsetZMod n as) htailCast
  have hsum :
      (∑ k ∈ Finset.range n,
        (3 : ZMod (3 ^ (n + 1))) ^ (k + 1) *
          ((((2 : ZMod (3 ^ (n + 1))) ^ (a : ℕ))⁻¹) *
            (((2 : ZMod (3 ^ (n + 1))) ^ prefixWeight as (k + 1))⁻¹))) =
        (3 : ZMod (3 ^ (n + 1))) *
          ((((2 : ZMod (3 ^ (n + 1))) ^ (a : ℕ))⁻¹) *
            (∑ i ∈ Finset.range n,
              (3 : ZMod (3 ^ (n + 1))) ^ i *
                (((2 : ZMod (3 ^ (n + 1))) ^ prefixWeight as (i + 1))⁻¹))) := by
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [pow_succ']
    ring
  calc
    taoSection7OffsetZMod (n + 1) (a :: as)
        = (((2 : ZMod (3 ^ (n + 1))) ^ (a : ℕ))⁻¹) +
            (3 : ZMod (3 ^ (n + 1))) *
              ((((2 : ZMod (3 ^ (n + 1))) ^ (a : ℕ))⁻¹) * liftedTail) := by
            simp [taoSection7OffsetZMod, liftedTail, prefixWeight_cons_succ,
              section7Character_inv_two_pow_add, Finset.sum_range_succ',
              prefixWeight_zero]
            rw [hsum]
            ring
    _ = (((2 : ZMod (3 ^ (n + 1))) ^ (a : ℕ))⁻¹) *
          ((3 : ZMod (3 ^ (n + 1))) *
              ((taoSection7OffsetZMod n as).val : ZMod (3 ^ (n + 1))) + 1) := by
            rw [htailVal]
            ring
    _ = syracStep n (taoSection7OffsetZMod n as) a := by
            rfl

noncomputable def taoSection7CharacterTerm
    (n : ℕ) (ξ : ZMod (3 ^ n)) (as : List ℕ+) : ℂ :=
  taoForwardDFTKernel (taoSection7OffsetZMod n as) ξ

noncomputable def taoSection7SChi (n : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  ∑' as : List ℕ+,
    ((geom2PNatListPMF n as).toReal : ℂ) * taoSection7CharacterTerm n ξ as

def TaoSection7CharacterBridgeStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ ξ : ZMod (3 ^ n), zmodThreePrimitive n ξ →
      ZMod.dft (pmfComplexMass (syracPMF n)) ξ = taoSection7SChi n ξ

private theorem taoSection7Char_add {n : ℕ} (ξ x y : ZMod (3 ^ n)) :
    taoForwardDFTKernel (x + y) ξ =
      taoForwardDFTKernel x ξ * taoForwardDFTKernel y ξ := by
  simp only [taoForwardDFTKernel]
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem norm_taoForwardDFTKernel {n : ℕ} (x ξ : ZMod (3 ^ n)) :
    ‖taoForwardDFTKernel x ξ‖ = 1 := by
  simp [taoForwardDFTKernel, ZMod.stdAddChar]
  exact Circle.norm_coe _

noncomputable def taoSection7PairAverage
    (n : ℕ) (ξ x : ZMod (3 ^ n)) : ℂ :=
  (1 / 2 : ℂ) * taoForwardDFTKernel ((5 : ZMod (3 ^ n)) * x) ξ +
    (1 / 2 : ℂ) * taoForwardDFTKernel ((7 : ZMod (3 ^ n)) * x) ξ

theorem taoSection7PairAverage_eq_factor
    (n : ℕ) (ξ x : ZMod (3 ^ n)) :
    taoSection7PairAverage n ξ x =
      taoForwardDFTKernel ((5 : ZMod (3 ^ n)) * x) ξ *
        ((1 / 2 : ℂ) *
          (1 + taoForwardDFTKernel ((2 : ZMod (3 ^ n)) * x) ξ)) := by
  unfold taoSection7PairAverage
  rw [show ((7 : ZMod (3 ^ n)) * x) = (5 : ZMod (3 ^ n)) * x + 2 * x by ring]
  rw [taoSection7Char_add]
  ring

theorem norm_taoSection7PairAverage_eq
    (n : ℕ) (ξ x : ZMod (3 ^ n)) :
    ‖taoSection7PairAverage n ξ x‖ =
      ‖(1 / 2 : ℂ) *
        (1 + taoForwardDFTKernel ((2 : ZMod (3 ^ n)) * x) ξ)‖ := by
  rw [taoSection7PairAverage_eq_factor, norm_mul, norm_taoForwardDFTKernel, one_mul]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Section7Cancellation
section
open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable def taoSignedTheta {N : ℕ} [NeZero N] (z : ZMod N) : ℝ :=
  (z.valMinAbs : ℝ) / (N : ℝ)

theorem taoSignedTheta_intCast_valMinAbs {N : ℕ} [NeZero N] (z : ZMod N) :
    ((z.valMinAbs : ℤ) : ZMod N) = z := by
  exact ZMod.coe_valMinAbs z

def taoSection7Black {N : ℕ} [NeZero N] (epsilon : ℝ) (z : ZMod N) : Prop :=
  |taoSignedTheta z| ≤ epsilon

def taoSection7White {N : ℕ} [NeZero N] (epsilon : ℝ) (z : ZMod N) : Prop :=
  epsilon < |taoSignedTheta z|

theorem taoSection7White_iff_not_black {N : ℕ} [NeZero N]
    (epsilon : ℝ) (z : ZMod N) :
    taoSection7White epsilon z ↔ ¬ taoSection7Black epsilon z := by
  simp [taoSection7White, taoSection7Black, not_le]

theorem abs_taoSignedTheta_le_half {N : ℕ} [NeZero N] (z : ZMod N) :
    |taoSignedTheta z| ≤ 1 / 2 := by
  have hIoc := ZMod.valMinAbs_mem_Ioc z
  have hNpos_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hupper : ((z.valMinAbs : ℝ) * 2) ≤ (N : ℝ) := by
    exact_mod_cast hIoc.2
  have hlower : (-(N : ℝ)) < ((z.valMinAbs : ℝ) * 2) := by
    exact_mod_cast hIoc.1
  rw [taoSignedTheta, abs_div, abs_of_pos hNpos_real]
  rw [div_le_iff₀ hNpos_real]
  rw [abs_le]
  constructor <;> linarith

theorem stdAddChar_neg_intCast_realRatio {N : ℕ} [NeZero N] (m : ℤ) :
    ZMod.stdAddChar (-(m : ZMod N)) =
      Complex.exp (-(2 * Real.pi * ((m : ℝ) / (N : ℝ))) * Complex.I) := by
  have h := ZMod.stdAddChar_coe (N := N) (-m)
  rw [show (-(m : ZMod N)) = ((-m : ℤ) : ZMod N) by norm_num]
  rw [h]
  congr 1
  norm_num
  field_simp [NeZero.ne N]

theorem stdAddChar_neg_residue_eq_exp_taoSignedTheta
    {N : ℕ} [NeZero N] (z : ZMod N) :
    ZMod.stdAddChar (-z) =
      Complex.exp (-(2 * Real.pi * taoSignedTheta z) * Complex.I) := by
  rw [← taoSignedTheta_intCast_valMinAbs z]
  rw [stdAddChar_neg_intCast_realRatio (N := N) z.valMinAbs]
  simp [taoSignedTheta]

theorem tao_cos_pi_le_exp_neg_cube_of_white
    {epsilon theta : ℝ} (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (hwhite : epsilon ≤ |theta|) (htheta : |theta| ≤ 1) :
    Real.cos (Real.pi * theta) ≤ Real.exp (-(epsilon ^ 3)) := by
  have hpi_nonneg : 0 ≤ Real.pi := Real.pi_pos.le
  have harg : |Real.pi * theta| ≤ Real.pi := by
    rw [abs_mul, abs_of_nonneg hpi_nonneg]
    exact mul_le_of_le_one_right hpi_nonneg htheta
  have hcos := Real.cos_le_one_sub_mul_cos_sq harg
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrewrite :
      1 - 2 / Real.pi ^ 2 * (Real.pi * theta) ^ 2 = 1 - 2 * theta ^ 2 := by
    field_simp [hpi_ne]
  have hsq_abs : |theta| ^ 2 = theta ^ 2 := by
    rw [sq_abs]
  have hsq : epsilon ^ 2 ≤ theta ^ 2 := by
    have := pow_le_pow_left₀ hepsilon0 hwhite 2
    rwa [hsq_abs] at this
  have hepsilon_le_two : epsilon ≤ 2 := by linarith
  have hcube_le : epsilon ^ 3 ≤ 2 * epsilon ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hepsilon_le_two (sq_nonneg epsilon)]
  have hpoly : 1 - 2 * theta ^ 2 ≤ 1 - epsilon ^ 3 := by
    nlinarith
  have hexp : 1 - epsilon ^ 3 ≤ Real.exp (-(epsilon ^ 3)) := by
    have := Real.add_one_le_exp (-(epsilon ^ 3))
    linarith
  calc
    Real.cos (Real.pi * theta)
        ≤ 1 - 2 / Real.pi ^ 2 * (Real.pi * theta) ^ 2 := hcos
    _ = 1 - 2 * theta ^ 2 := hrewrite
    _ ≤ 1 - epsilon ^ 3 := hpoly
    _ ≤ Real.exp (-(epsilon ^ 3)) := hexp

theorem norm_half_one_add_exp_neg_two_pi_i
    {theta : ℝ} (htheta : |theta| ≤ 1 / 2) :
    ‖(1 / 2 : ℂ) *
        (1 + Complex.exp (-(2 * Real.pi * theta) * Complex.I))‖ =
      Real.cos (Real.pi * theta) := by
  let x : ℝ := Real.pi * theta
  have hhalf : |x| ≤ Real.pi / 2 := by
    rw [show x = Real.pi * theta by rfl, abs_mul, abs_of_nonneg Real.pi_pos.le]
    nlinarith [mul_le_mul_of_nonneg_left htheta Real.pi_pos.le]
  have hcos_nonneg : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc (abs_le.mp hhalf)
  have hnorm :
      ‖(1 / 2 : ℂ) * (1 + Complex.exp (-(2 * x) * Complex.I))‖ =
        |Real.cos x| := by
    have hsum :
        Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I) =
          2 * (Real.cos x : ℂ) := by
      simpa [Complex.ofReal_cos] using (Complex.two_cos (x : ℂ)).symm
    have hdecomp :
        1 + Complex.exp (-(2 * x) * Complex.I) =
          Complex.exp (-(x : ℂ) * Complex.I) *
            (Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I)) := by
      rw [eq_comm]
      calc
        Complex.exp (-(x : ℂ) * Complex.I) *
            (Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I))
            =
          Complex.exp (-(x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) +
            Complex.exp (-(x : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I) := by
              ring
        _ =
          Complex.exp (-(x : ℂ) * Complex.I + (x : ℂ) * Complex.I) +
            Complex.exp (-(x : ℂ) * Complex.I + (-(x : ℂ) * Complex.I)) := by
              rw [Complex.exp_add, Complex.exp_add]
        _ = 1 + Complex.exp (-(2 * x) * Complex.I) := by
              congr 1
              · ring_nf
                simp
              · congr 1
                norm_num
                ring
    calc
      ‖(1 / 2 : ℂ) * (1 + Complex.exp (-(2 * x) * Complex.I))‖
          =
        ‖(1 / 2 : ℂ) *
          (Complex.exp (-(x : ℂ) * Complex.I) *
            (Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I)))‖ := by
            rw [hdecomp]
      _ =
        ‖Complex.exp (-(x : ℂ) * Complex.I) *
          ((1 / 2 : ℂ) *
            (Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I)))‖ := by
            congr 1
            ring
      _ =
        ‖Complex.exp (-(x : ℂ) * Complex.I) *
          ((1 / 2 : ℂ) * (2 * (Real.cos x : ℂ)))‖ := by
            rw [hsum]
      _ = ‖Complex.exp (-(x : ℂ) * Complex.I) * (Real.cos x : ℂ)‖ := by
            congr 1
            ring
      _ = |Real.cos x| := by
            rw [norm_mul]
            rw [show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by norm_num]
            rw [Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa [x, abs_of_nonneg hcos_nonneg, mul_assoc] using hnorm

theorem norm_half_one_add_stdAddChar_neg_of_taoSection7White
    {N : ℕ} [NeZero N] (z : ZMod N) {epsilon : ℝ}
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (hwhite : taoSection7White epsilon z) :
    ‖(1 / 2 : ℂ) * (1 + ZMod.stdAddChar (-z))‖ ≤
      Real.exp (-(epsilon ^ 3)) := by
  rw [stdAddChar_neg_residue_eq_exp_taoSignedTheta z]
  rw [norm_half_one_add_exp_neg_two_pi_i (abs_taoSignedTheta_le_half z)]
  exact tao_cos_pi_le_exp_neg_cube_of_white hepsilon0 hepsilon1 hwhite.le (by
    nlinarith [abs_taoSignedTheta_le_half z])

theorem norm_half_one_add_taoForwardDFTKernel_of_taoSection7White
    {N : ℕ} [NeZero N] (x xi : ZMod N) {epsilon : ℝ}
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (hwhite : taoSection7White epsilon (((2 : ZMod N) * x) * xi)) :
    ‖(1 / 2 : ℂ) *
        (1 + taoForwardDFTKernel ((2 : ZMod N) * x) xi)‖ ≤
      Real.exp (-(epsilon ^ 3)) := by
  simpa [taoForwardDFTKernel] using
    norm_half_one_add_stdAddChar_neg_of_taoSection7White
      (((2 : ZMod N) * x) * xi) hepsilon0 hepsilon1 hwhite

noncomputable def taoSection7TwoUnit (n : ℕ) : (ZMod (3 ^ n))ˣ :=
  ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right n (by decide : Nat.Coprime 2 3))

noncomputable def taoSection7TwoZPow (n : ℕ) (e : ℤ) : ZMod (3 ^ n) :=
  ((taoSection7TwoUnit n) ^ e : (ZMod (3 ^ n))ˣ)

theorem taoSection7TwoUnit_coe (n : ℕ) :
    (taoSection7TwoUnit n : ZMod (3 ^ n)) = 2 := by
  simp [taoSection7TwoUnit]

theorem two_mul_taoSection7TwoZPow_neg
    (n : ℕ) (l : ℤ) :
    (2 : ZMod (3 ^ n)) * taoSection7TwoZPow n (-l) =
      taoSection7TwoZPow n (1 - l) := by
  unfold taoSection7TwoZPow
  rw [← taoSection7TwoUnit_coe n]
  rw [← Units.val_mul]
  congr 1
  rw [show (1 - l : ℤ) = 1 + -l by ring]
  rw [zpow_add, zpow_one, zpow_neg]

noncomputable def taoSection7PairX (n : ℕ) (j : ℕ+) (l : ℤ) : ZMod (3 ^ n) :=
  (3 : ZMod (3 ^ n)) ^ (2 * ((j : ℕ) - 1)) * taoSection7TwoZPow n (-l)

noncomputable def taoSection7ThetaResidue
    (n : ℕ) (xi : ZMod (3 ^ n)) (j : ℕ+) (l : ℤ) : ZMod (3 ^ n) :=
  ((3 : ZMod (3 ^ n)) ^ (2 * ((j : ℕ) - 1)) *
      taoSection7TwoZPow n (1 - l)) * xi

theorem taoSection7_pairX_thetaResidue
    (n : ℕ) (xi : ZMod (3 ^ n)) (j : ℕ+) (l : ℤ) :
    ((2 : ZMod (3 ^ n)) * taoSection7PairX n j l) * xi =
      taoSection7ThetaResidue n xi j l := by
  dsimp [taoSection7PairX, taoSection7ThetaResidue]
  calc
    ((2 : ZMod (3 ^ n)) *
          ((3 : ZMod (3 ^ n)) ^ (2 * ((j : ℕ) - 1)) *
            taoSection7TwoZPow n (-l))) * xi =
        (((3 : ZMod (3 ^ n)) ^ (2 * ((j : ℕ) - 1)) *
          ((2 : ZMod (3 ^ n)) * taoSection7TwoZPow n (-l))) * xi) := by
          ring
    _ = ((3 : ZMod (3 ^ n)) ^ (2 * ((j : ℕ) - 1)) *
          taoSection7TwoZPow n (1 - l)) * xi := by
          rw [two_mul_taoSection7TwoZPow_neg]

theorem norm_taoSection7PairAverage_point_le_exp_neg_cube_of_white
    (n : ℕ) (xi : ZMod (3 ^ n)) (j : ℕ+) (l : ℤ) {epsilon : ℝ}
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (hwhite : taoSection7White epsilon (taoSection7ThetaResidue n xi j l)) :
    ‖taoSection7PairAverage n xi (taoSection7PairX n j l)‖ ≤
      Real.exp (-(epsilon ^ 3)) := by
  rw [norm_taoSection7PairAverage_eq]
  refine norm_half_one_add_taoForwardDFTKernel_of_taoSection7White
    (N := 3 ^ n) (taoSection7PairX n j l) xi hepsilon0 hepsilon1 ?_
  simpa [taoSection7_pairX_thetaResidue] using hwhite

noncomputable def taoSection7FThree
    (n : ℕ) (xi x : ZMod (3 ^ n)) : ℂ :=
  (((geom2PNatPairMass (1 : ℕ+) (2 : ℕ+) / pascalGeom2PairMass 3 : ℝ) : ℂ) *
      taoForwardDFTKernel ((5 : ZMod (3 ^ n)) * x) xi) +
    (((geom2PNatPairMass (2 : ℕ+) (1 : ℕ+) / pascalGeom2PairMass 3 : ℝ) : ℂ) *
      taoForwardDFTKernel ((7 : ZMod (3 ^ n)) * x) xi)

theorem taoSection7FThree_eq_pairAverage
    (n : ℕ) (xi x : ZMod (3 ^ n)) :
    taoSection7FThree n xi x = taoSection7PairAverage n xi x := by
  unfold taoSection7FThree taoSection7PairAverage
  rw [geom2PNatPairMass_one_two_div_pascal_three]
  rw [geom2PNatPairMass_two_one_div_pascal_three]
  norm_num

theorem norm_taoSection7FThree_eq_pairAverage
    (n : ℕ) (xi x : ZMod (3 ^ n)) :
    ‖taoSection7FThree n xi x‖ = ‖taoSection7PairAverage n xi x‖ := by
  rw [taoSection7FThree_eq_pairAverage]

theorem norm_taoSection7FThree_point_le_exp_neg_cube_of_white
    (n : ℕ) (xi : ZMod (3 ^ n)) (j : ℕ+) (l : ℤ) {epsilon : ℝ}
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (hwhite : taoSection7White epsilon (taoSection7ThetaResidue n xi j l)) :
    ‖taoSection7FThree n xi (taoSection7PairX n j l)‖ ≤
      Real.exp (-(epsilon ^ 3)) := by
  rw [taoSection7FThree_eq_pairAverage]
  exact norm_taoSection7PairAverage_point_le_exp_neg_cube_of_white
    n xi j l hepsilon0 hepsilon1 hwhite

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Section7ProductPenalty
section
namespace Erdos1135

namespace Tao

noncomputable def taoSection7WhiteHitCountFrom
    (W : ℕ → ℤ → Prop) : ℕ → ℕ → List ℕ → ℕ
  | _j, _s, [] => 0
  | j, s, b :: bs =>
      letI := Classical.propDecidable (b = 3 ∧ W j (Int.ofNat (s + b)))
      (if b = 3 ∧ W j (Int.ofNat (s + b)) then 1 else 0) +
        taoSection7WhiteHitCountFrom W (j + 1) (s + b) bs

noncomputable def taoSection7WhiteHitCount
    (W : ℕ → ℤ → Prop) (bs : List ℕ) : ℕ :=
  taoSection7WhiteHitCountFrom W 1 0 bs

noncomputable def taoSection7WhiteHitPenaltyFrom
    (epsilon : ℝ) (W : ℕ → ℤ → Prop) (j s : ℕ) (bs : List ℕ) : ℝ :=
  Real.exp (-(epsilon ^ 3) * (taoSection7WhiteHitCountFrom W j s bs : ℝ))

noncomputable def taoSection7WhiteHitPenalty
    (epsilon : ℝ) (W : ℕ → ℤ → Prop) (bs : List ℕ) : ℝ :=
  taoSection7WhiteHitPenaltyFrom epsilon W 1 0 bs

theorem taoSection7WhiteHitCountFrom_eq_zero_of_forall_not
    (W : ℕ → ℤ → Prop) :
    ∀ (j s : ℕ) (bs : List ℕ),
      (∀ k l, j ≤ k → ¬ W k l) →
        taoSection7WhiteHitCountFrom W j s bs = 0 := by
  intro j s bs
  induction bs generalizing j s with
  | nil =>
      intro _hW
      simp [taoSection7WhiteHitCountFrom]
  | cons b bs ih =>
      intro hW
      classical
      have hhere : ¬(b = 3 ∧ W j (Int.ofNat (s + b))) := by
        rintro ⟨_hb, hw⟩
        exact hW j _ (by omega) hw
      rw [taoSection7WhiteHitCountFrom, ite_eq_right hhere]
      simpa using ih (j + 1) (s + b) (by
        intro k l hk
        exact hW k l (by omega))

theorem taoSection7WhiteHitCountFrom_take_eq_of_false_after
    (W : ℕ → ℤ → Prop) :
    ∀ (j s K : ℕ) (bs : List ℕ),
      (∀ k l, j + K ≤ k → ¬ W k l) →
        taoSection7WhiteHitCountFrom W j s (bs.take K) =
          taoSection7WhiteHitCountFrom W j s bs := by
  intro j s K bs
  induction K generalizing j s bs with
  | zero =>
      intro hW
      have hz := taoSection7WhiteHitCountFrom_eq_zero_of_forall_not
        W j s bs (by
          intro k l hk
          exact hW k l (by omega))
      simpa [taoSection7WhiteHitCountFrom] using hz.symm
  | succ K ih =>
      intro hW
      cases bs with
      | nil => simp [taoSection7WhiteHitCountFrom]
      | cons b bs =>
          classical
          simp only [List.take_succ_cons, taoSection7WhiteHitCountFrom]
          apply congrArg
          exact ih (j + 1) (s + b) bs (by
            intro k l hk
            exact hW k l (by omega))

theorem taoSection7WhiteHitCount_take_eq_of_false_after
    (W : ℕ → ℤ → Prop) (J : ℕ) (bs : List ℕ)
    (hW : ∀ j l, J < j → ¬ W j l) :
    taoSection7WhiteHitCount W (bs.take J) =
      taoSection7WhiteHitCount W bs := by
  unfold taoSection7WhiteHitCount
  exact taoSection7WhiteHitCountFrom_take_eq_of_false_after
    W 1 0 J bs (by
      intro k l hk
      exact hW k l (by omega))

theorem taoSection7WhiteHitPenalty_take_eq_of_false_after
    (epsilon : ℝ) (W : ℕ → ℤ → Prop) (J : ℕ) (bs : List ℕ)
    (hW : ∀ j l, J < j → ¬ W j l) :
    taoSection7WhiteHitPenalty epsilon W (bs.take J) =
      taoSection7WhiteHitPenalty epsilon W bs := by
  unfold taoSection7WhiteHitPenalty taoSection7WhiteHitPenaltyFrom
  rw [show
    taoSection7WhiteHitCountFrom W 1 0 (bs.take J) =
      taoSection7WhiteHitCountFrom W 1 0 bs by
        simpa [taoSection7WhiteHitCount] using
          taoSection7WhiteHitCount_take_eq_of_false_after W J bs hW]

noncomputable def taoSection7FactorProductFrom
    (F : ℕ → ℕ → ℕ → ℝ) : ℕ → ℕ → List ℕ → ℝ
  | _j, _s, [] => 1
  | j, s, b :: bs =>
      F j s b * taoSection7FactorProductFrom F (j + 1) (s + b) bs

noncomputable def taoSection7FactorProduct
    (F : ℕ → ℕ → ℕ → ℝ) (bs : List ℕ) : ℝ :=
  taoSection7FactorProductFrom F 1 0 bs

theorem taoSection7FactorProductFrom_nonneg
    {F : ℕ → ℕ → ℕ → ℝ}
    (hFnonneg : ∀ j s b, 0 ≤ F j s b) :
    ∀ j s bs, 0 ≤ taoSection7FactorProductFrom F j s bs := by
  intro j s bs
  induction bs generalizing j s with
  | nil =>
      simp [taoSection7FactorProductFrom]
  | cons b bs ih =>
      simp [taoSection7FactorProductFrom, mul_nonneg (hFnonneg j s b) (ih (j + 1) (s + b))]

theorem taoSection7FactorProductFrom_le_one
    {F : ℕ → ℕ → ℕ → ℝ}
    (hFnonneg : ∀ j s b, 0 ≤ F j s b)
    (hFle : ∀ j s b, F j s b ≤ 1) :
    ∀ j s bs, taoSection7FactorProductFrom F j s bs ≤ 1 := by
  intro j s bs
  induction bs generalizing j s with
  | nil =>
      simp [taoSection7FactorProductFrom]
  | cons b bs ih =>
      rw [taoSection7FactorProductFrom]
      calc
        F j s b * taoSection7FactorProductFrom F (j + 1) (s + b) bs
            ≤ 1 * 1 := by
              exact mul_le_mul (hFle j s b) (ih (j + 1) (s + b))
                (taoSection7FactorProductFrom_nonneg hFnonneg (j + 1) (s + b) bs)
                (by norm_num)
        _ = 1 := by norm_num

theorem taoSection7FactorProduct_le_one
    {F : ℕ → ℕ → ℕ → ℝ}
    (hFnonneg : ∀ j s b, 0 ≤ F j s b)
    (hFle : ∀ j s b, F j s b ≤ 1)
    (bs : List ℕ) :
    taoSection7FactorProduct F bs ≤ 1 :=
  taoSection7FactorProductFrom_le_one hFnonneg hFle 1 0 bs

private theorem exp_penalty_step
    (epsilon : ℝ) (count : ℕ) :
    Real.exp (-(epsilon ^ 3)) *
        Real.exp (-(epsilon ^ 3) * (count : ℝ)) =
      Real.exp (-(epsilon ^ 3) * ((1 + count : ℕ) : ℝ)) := by
  rw [← Real.exp_add]
  congr 1
  norm_num
  ring

theorem taoSection7FactorProductFrom_le_penalty
    {epsilon : ℝ} {W : ℕ → ℤ → Prop} {F : ℕ → ℕ → ℕ → ℝ}
    (hFnonneg : ∀ j s b, 0 ≤ F j s b)
    (hFhit :
      ∀ j s b, b = 3 ∧ W j (Int.ofNat (s + b)) →
        F j s b ≤ Real.exp (-(epsilon ^ 3)))
    (hFmiss :
      ∀ j s b, ¬ (b = 3 ∧ W j (Int.ofNat (s + b))) →
        F j s b ≤ 1) :
    ∀ j s bs,
      taoSection7FactorProductFrom F j s bs ≤
        taoSection7WhiteHitPenaltyFrom epsilon W j s bs := by
  intro j s bs
  induction bs generalizing j s with
  | nil =>
      simp [taoSection7FactorProductFrom, taoSection7WhiteHitPenaltyFrom,
        taoSection7WhiteHitCountFrom]
  | cons b bs ih =>
      classical
      by_cases hhit : b = 3 ∧ W j (Int.ofNat (s + b))
      · rw [taoSection7FactorProductFrom, taoSection7WhiteHitPenaltyFrom,
          taoSection7WhiteHitCountFrom]
        rw [ite_eq_left hhit]
        have htail_nonneg :
            0 ≤ taoSection7FactorProductFrom F (j + 1) (s + b) bs :=
          taoSection7FactorProductFrom_nonneg hFnonneg (j + 1) (s + b) bs
        have htail_bound := ih (j + 1) (s + b)
        calc
          F j s b * taoSection7FactorProductFrom F (j + 1) (s + b) bs
              ≤ Real.exp (-(epsilon ^ 3)) *
                    taoSection7WhiteHitPenaltyFrom epsilon W (j + 1) (s + b) bs := by
                exact mul_le_mul (hFhit j s b hhit) htail_bound htail_nonneg
                  (Real.exp_pos _).le
          _ = Real.exp (-(epsilon ^ 3)) *
                Real.exp (-(epsilon ^ 3) *
                  (taoSection7WhiteHitCountFrom W (j + 1) (s + b) bs : ℝ)) := by
                rfl
          _ = Real.exp (-(epsilon ^ 3) *
                ((1 + taoSection7WhiteHitCountFrom W (j + 1) (s + b) bs : ℕ) : ℝ)) := by
                rw [exp_penalty_step]
      · rw [taoSection7FactorProductFrom, taoSection7WhiteHitPenaltyFrom,
          taoSection7WhiteHitCountFrom]
        rw [ite_eq_right hhit]
        have htail_bound := ih (j + 1) (s + b)
        calc
          F j s b * taoSection7FactorProductFrom F (j + 1) (s + b) bs
              ≤ 1 * taoSection7WhiteHitPenaltyFrom epsilon W (j + 1) (s + b) bs := by
                exact mul_le_mul (hFmiss j s b hhit) htail_bound
                  (taoSection7FactorProductFrom_nonneg hFnonneg (j + 1) (s + b) bs)
                  (by norm_num)
          _ = Real.exp (-(epsilon ^ 3) *
                ((0 + taoSection7WhiteHitCountFrom W (j + 1) (s + b) bs : ℕ) : ℝ)) := by
                simp [taoSection7WhiteHitPenaltyFrom]

theorem taoSection7FactorProduct_le_penalty
    {epsilon : ℝ} {W : ℕ → ℤ → Prop} {F : ℕ → ℕ → ℕ → ℝ}
    (hFnonneg : ∀ j s b, 0 ≤ F j s b)
    (hFhit :
      ∀ j s b, b = 3 ∧ W j (Int.ofNat (s + b)) →
        F j s b ≤ Real.exp (-(epsilon ^ 3)))
    (hFmiss :
      ∀ j s b, ¬ (b = 3 ∧ W j (Int.ofNat (s + b))) →
        F j s b ≤ 1)
    (bs : List ℕ) :
    taoSection7FactorProduct F bs ≤
      taoSection7WhiteHitPenalty epsilon W bs :=
  taoSection7FactorProductFrom_le_penalty hFnonneg hFhit hFmiss 1 0 bs

end Tao

end Erdos1135
end
