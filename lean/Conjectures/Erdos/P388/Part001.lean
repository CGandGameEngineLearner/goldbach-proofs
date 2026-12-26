import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Certificate
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Obstruction
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Rational.BaseBounds
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Rational.Form
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Rational.Probe
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Rational.ProbesBounds
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Rational.ProbesCodes
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Rational.ProbesDimensions
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Rational.Saving
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Residual.HassePower
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Scale
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.ScaleBounds
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Seed
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Defs
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Gauge.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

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

-- OAI.NumberTheory.ABC.Rational.ProbesGrouping
section FileProbesGrouping
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open Finset

variable {E : ℕ}

private lemma split_mult (hE : 0 < E) (k : ℕ) :
    ∃ m : Fin E → ℕ, ∑ x, m x * powIdx x = k ∧
      (∑ x, m x) * E ≤ E + k := by
  cases k with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ k =>

    let q := k / E
    let L : Fin E := ⟨E - 1, Nat.sub_lt hE Nat.one_pos⟩
    let r : Fin E := ⟨k % E, k.mod_lt hE⟩
    have hL : powIdx L = E := Nat.sub_add_cancel hE
    refine ⟨fun x => (if x = L then q else 0) + (if x = r then 1 else 0), ?_, ?_⟩
    · simp [add_mul, ite_mul, sum_add_distrib, hL]
      change q * E + (k % E + 1) = k + 1
      rw [mul_comm q, ← add_assoc, Nat.div_add_mod]
    · simp [sum_add_distrib, add_mul]
      have : q * E ≤ k := k.div_mul_le_self E
      omega

lemma group_powers {M ι : Type*} [CommMonoid M]
    (hE : 0 < E) (s : Finset ι) (p : ι → M) (k : ι → ℕ) :
    ∃ g : Fin E → M,
      ∏ x, g x ^ powIdx x = ∏ i ∈ s, p i ^ k i ∧
      (∏ x, g x) ^ E ∣ (∏ i ∈ s, p i) ^ E * ∏ i ∈ s, p i ^ k i := by
  choose m hm bm using fun i => split_mult hE (k i)
  refine ⟨fun x => ∏ i ∈ s, p i ^ m i x, ?_, ?_⟩
  · simp_rw [← prod_pow, ← pow_mul]
    rw [prod_comm]
    simp_rw [prod_pow_eq_pow_sum, hm]
  · rw [prod_comm, ← prod_pow s, ← prod_pow s, ← prod_mul_distrib]
    refine prod_dvd_prod_of_dvd _ _ (fun i _ => ?_)
    rw [prod_pow_eq_pow_sum, ← pow_mul, ← pow_add]
    exact pow_dvd_pow _ (bm i)

open Real (log)

lemma radical_pos (n : ℕ) : 0 < radical n :=
  prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)

lemma log_radical_mul {m n : ℕ} (h : m.Coprime n) :
    log (radical (m * n)) = log (radical m) + log (radical n) := by
  unfold radical
  rw [h.primeFactors_mul, prod_union h.disjoint_primeFactors, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr (radical_pos m).ne')
    (Nat.cast_ne_zero.mpr (radical_pos n).ne')

structure Factors (E n : ℕ) where
  g : Fin E → ℕ
  pos : ∀ x, 0 < g x
  prod_pow : ∏ x, g x ^ powIdx x = n
  overhead : ∑ x, log (g x) ≤ log (radical n) + log n / E

lemma exists_factors (hE : 0 < E) {n : ℕ} (hn : 0 < n) :
    Nonempty (Factors E n) := by
  obtain ⟨g, hg, hd⟩ := group_powers hE n.primeFactors id n.factorization
  dsimp only [id_eq] at hg hd
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at hg hd
  have hp (x) : 0 < g x := by
    have h := prod_ne_zero_iff.mp (hg.symm ▸ hn.ne' :
      ∏ x, g x ^ powIdx x ≠ 0) x (mem_univ x)
    exact Nat.pos_of_ne_zero ((pow_ne_zero_iff (powIdx_pos x).ne').mp h)
  refine ⟨⟨g, hp, hg, ?_⟩⟩
  have hrad := radical_pos n
  have hd' := Nat.le_of_dvd (by positivity : 0 < radical n ^ E * n) hd
  have hp' : 0 < (∏ x, g x) ^ E := pow_pos (prod_pos (fun x _ => hp x)) _
  have hl := Real.log_le_log (Nat.cast_pos.mpr hp') (Nat.cast_le.mpr hd')
  push_cast at hl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (hp x).ne')] at hl
  rw [← sub_le_iff_le_add', le_div_iff₀' (Nat.cast_pos.mpr hE), mul_sub]
  exact sub_le_iff_le_add'.mpr hl

namespace Factors

variable {n : ℕ} (G : Factors E n)

lemma log_nonneg (x : Fin E) : 0 ≤ log (G.g x) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (G.pos x))

lemma log_prod (v : Fin E → ℕ) :
    log ((∏ x, G.g x ^ v x : ℕ) : ℝ) = ∑ x, v x * log (G.g x) := by
  push_cast
  have h x : (G.g x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos x).ne'
  rw [Real.log_prod (fun x _ => pow_ne_zero _ (h x))]
  simp_rw [Real.log_pow]

lemma sum_log : ∑ x, powIdx x * log (G.g x) = log n := by
  rw [← log_prod, G.prod_pow]

lemma log_le (x : Fin E) : log (G.g x) ≤ log n := by
  rw [← G.sum_log]
  exact (le_mul_of_one_le_left (G.log_nonneg x)
      (Nat.one_le_cast.mpr (powIdx_pos x))).trans
    (single_le_sum (f := fun y => powIdx y * log (G.g y))
      (fun y _ => mul_nonneg (by positivity) (G.log_nonneg y)) (mem_univ x))

end Factors

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end FileProbesGrouping

-- OAI.NumberTheory.ABC.Rational.ListBound
section FileListBound
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

namespace Param

variable (P : Param)

def InScale : Prop :=
  Real.exp ((P.s : ℝ) ^ 225) ≤ P.k ∧ ∃ l : ℕ, P.k = 2 ^ l

def scale : Scale where
  S := P.s
  hS := P.s_lower
  n := P.k ^ 6
  hn := one_le_pow₀ (by exact_mod_cast P.one_le_k)

def exclusions : ℕ :=
  (8 * P.s ^ 6) ^ (2 ^ P.s)

def length : ℕ :=
  (P.k + 1) ^ (3 * P.E) * (P.scale.N + P.exclusions)

def Spaced {n : ℕ} (t : Fin n → Triple) : Prop :=
  ∀ i j, i < j → P.scale.separation * (t i).H ≤ (t j).H

end Param

def Forbidden : Prop :=
  ∀ P : Param, P.InScale →
    ∀ t : Fin P.length → Triple,
      (∀ i, P.Bad (t i)) → ¬ P.Spaced t

end OAI.NumberTheory.ABC.Rational
end
end
end FileListBound

-- OAI.NumberTheory.ABC.Rational.ListAux
section FileListAux
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

namespace Param

theorem Spaced.strictMono {P : Param} {n : ℕ} {t : Fin n → Triple}
    (h : P.Spaced t) : StrictMono (fun i => (t i).H) := by
  intro i j hij
  apply lt_of_lt_of_le _ (h i j hij)
  exact lt_mul_of_one_lt_left (t i).H_pos P.scale.separation_gt_one

theorem choose {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ P : Param, P.InScale ∧ 100 * P.eps = η ∧
      P.s = ⌈Real.exp (10 ^ 9 / η)⌉₊ ∧
      (P.k : ℝ) ≤ 2 * Real.exp ((P.s : ℝ) ^ 225) := by
  let s := ⌈Real.exp (10 ^ 9 / η)⌉₊
  have hs : Real.exp (10 ^ 9 / η) ≤ (s : ℝ) := Nat.le_ceil _
  have hs' : 1 ≤ (s : ℝ) := (Real.one_le_exp (by positivity)).trans hs

  have hlog : 10 ^ 9 / η ≤ Real.log s := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hs

  obtain ⟨l, hlo, hhi⟩ := exists_nat_pow_near
    (Real.one_le_exp (by positivity : 0 ≤ (s : ℝ) ^ 225)) (by norm_num : (1 : ℝ) < 2)
  let k := 2 ^ (l + 1)
  have hk : Real.exp ((s : ℝ) ^ 225) ≤ (k : ℝ) := by
    simpa only [k, Nat.cast_pow, Nat.cast_ofNat] using hhi.le
  let P : Param :=
    { eps := η / 100, s := s, k := k
      epos := by positivity
      ele := by gcongr
      sbig := calc
        _ ≤ 10 ^ 7 := by norm_num
        _ = η / 100 * (10 ^ 9 / η) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
      klim := calc
        _ ≤ (s : ℝ) ^ 225 := pow_le_pow_right₀ hs' (by decide)
        _ ≤ Real.exp _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        _ ≤ _ := hk }
  refine ⟨P, ⟨hk, l + 1, rfl⟩, ?_, rfl, ?_⟩
  · change 100 * (η / 100) = η
    ring
  · calc
      _ = 2 * 2 ^ l := by
        change (((2 ^ (l + 1)) : ℕ) : ℝ) = _
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by norm_num)

end Param

end OAI.NumberTheory.ABC.Rational
end
end
end FileListAux

-- OAI.NumberTheory.ABC.Rational.IntegerObstruction
section FileIntegerObstruction
section
namespace OAI.NumberTheory.ABC.Rational
open Filter OAI.NumberTheory.ABC.Witt

def IntegerObstruction : Prop :=
  ∀ (σ : Scale) (seed : Seed σ), ¬ ∃ growth : ℕ,
    ∃ᶠ T : ℕ in atTop,
      ∃ (Row Col : Type) (_ : Fintype Row) (_ : Fintype Col)
        (_ : DecidableEq Col) (_ : Nonempty Row) (_ : Nonempty Col)
        (M : Fin σ.N → Fin 3 → Matrix Row Col ℤ),
        Fintype.card Row ≤ T ^ growth ∧
        Fintype.card Col ≤ T ^ growth ∧
        Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col) ∧
        (∀ i, GoodProbe (σ.zeta * (T * seed.H i)) (T * seed.H i) (M i)) ∧
        ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ target,
          HasCert (fun i x => (seed.z i x : W p seed.s (ZMod p)))
            (fun i ℓ => (M i ℓ).map Int.cast)
            0 target
            (σ.Cstar * (T * (p : ℝ) ^ (seed.s - 1)))
            (σ.rho * (T * (p : ℝ) ^ (seed.s - 1)))

end OAI.NumberTheory.ABC.Rational
end
end FileIntegerObstruction

-- OAI.NumberTheory.ABC.Rational.ResidualCondition
section FileResidualCondition
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt

def evalU (p s : ℕ) [NeZero s] {σ : Type} :
    MvPolynomial σ ℤ →+* WP σ s (ZMod p) :=
  eval₂Hom (Int.castRingHom _) fun j => X (j, 0) ^ (p ^ (s - 1))

def HasResidual (p s : ℕ) [Fact p.Prime] [NeZero s] {σ ι : Type} {E : ℕ}
    (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (z : ι → σ → ℤ) (iStar : ι) : Prop :=
  let P := (p : ℝ) ^ (s - 1)
  let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
  ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
    ∀ ℓ : Fin 3, ∃ R : WP σ s (ZMod p),
      Deg (wt p) ((F.mu ε ℓ * T - ∑ e, (quota ε T e : ℝ) * F.n ℓ e) * P) R ∧
      Deg (energy p) (((s : ℝ) - 1) * (T * P)) R ∧
      ∀ i, Jet (zw i) (ρ * (T * P))
        Φ ((∏ e, evalU p s (F.g ℓ e) ^ quota ε T e) * R)

end OAI.NumberTheory.ABC.Rational
end
end
end FileResidualCondition

-- OAI.NumberTheory.ABC.Rational.Directions
section FileDirections
section
namespace OAI.NumberTheory.ABC.Rational

variable {R : Type*} [Ring R]

def fromDir : Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem fromDir_rightInverse (ℓ : Fin 3) : ∃ d, fromDir (R := R) ℓ * d = 1 := by
  refine ⟨![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 0, 1]] ℓ, ?_⟩
  fin_cases ℓ <;> simp [fromDir, Matrix.one_fin_two]

def complementCoord : Fin 3 → Fin 3 := ![1, 0, 1]

def discrepancy (a : Fin 3 → R) (ℓ : Fin 3) : R :=
  if ℓ = 2 then (a 0 + a 1) - a 2 else 0

variable {S T : Type*} [Ring S] [Ring T]

theorem fromDir_corrected (ℓ : Fin 3) (f : R →+* T) (g : S →+* T) (a : Fin 3 → S) :
    ((fromDir ℓ).map f).mulVec
      ![g (a ℓ) + g (discrepancy a ℓ), g (a (complementCoord ℓ))] =
      ![g (a 0), g (a 1)] := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fromDir, complementCoord, discrepancy]

end OAI.NumberTheory.ABC.Rational
end
end FileDirections

-- OAI.NumberTheory.ABC.Rational.Splitting
section FileSplitting
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.ABC.Witt

def SplitLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {σ ι : Type}
    [Fintype σ] [DecidableEq σ] {E : ℕ}
    {F : Form σ E} {ε ρ : ℝ} {T : ℕ} {z : ι → σ → ℤ} {iStar : ι},
    HasResidual p s F ε ρ T z iStar →
    3 ≤ s → 0 ≤ ρ → ρ ≤ 1 → Fintype.card σ ≤ T →
    let J := ⌊ρ * T⌋₊
    let D := T * (p : ℝ) ^ (s - 1)
    HasCert
      (fun i j => (z i j : W p s (ZMod p)))
      (fun i ℓ => (F.S ε T J (z i) ℓ).map Int.cast)
      0 iStar ((s : ℝ)^2 * D) (ρ * D)

end OAI.NumberTheory.ABC.Rational
end
end
end FileSplitting

-- OAI.NumberTheory.ABC.Rational.Deduction
section FileDeduction
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

theorem reorder {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = c) (hcop : a.Coprime b) :
    ∃ t : Triple, t.c = c ∧ t.a * t.b = a * b := by
  rcases le_total a b with h | h
  · exact ⟨⟨a, b, c, ha, h, hab, hcop⟩, rfl, rfl⟩
  · exact ⟨⟨b, a, c, hb, h, (add_comm ..).trans hab, hcop.symm⟩, rfl, mul_comm ..⟩

private theorem one_le_radical (n : ℕ) : 1 ≤ radical n :=
  Nat.succ_le_of_lt (Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos)

private theorem exceptional_bound (hf : Forbidden) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ B : ℝ, ∀ t : Triple, t.R ≤ (1 - η) * t.H → t.H ≤ B := by
  obtain ⟨P, hP, rfl, _⟩ := Param.choose hη hη'
  by_contra! hu
  have h : ∀ s : Finset Triple, (∀ t ∈ s, P.Bad t) →
      ∃ y : Triple, P.Bad y ∧ ∀ t ∈ s, P.scale.separation * t.H ≤ y.H := by
    intro s _
    obtain ⟨B, hB⟩ := (s.finite_toSet.image (fun t => P.scale.separation * t.H)).bddAbove
    obtain ⟨y, hyR, hyH⟩ := hu (max ((P.k : ℝ) ^ 3) B)
    exact ⟨y, ⟨le_trans (le_max_left ..) hyH.le, hyR⟩, fun t ht =>
      le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hyH.le)⟩
  obtain ⟨t, hbad, hspace⟩ := exists_seq_of_forall_finset_exists P.Bad
    (fun x y => P.scale.separation * x.H ≤ y.H) h
  exact hf P hP (fun i => t i.val) (fun i => hbad i.val)
    (fun i j => hspace i.val j.val)

theorem of_forbidden (hf : Forbidden) : Conjecture := by
  intro ε hε
  have hd : 0 < 1 + ε := by positivity
  let η := ε / (1 + ε)
  obtain ⟨B, hB⟩ := exceptional_bound hf (η := η)
    (div_pos hε hd) ((div_le_one hd).mpr (by linarith))
  refine ⟨Real.exp (max B 0), Real.exp_pos _, ?_⟩
  intro a b c ha hb hc hab hcop
  have hr : 1 ≤ (radical (a * b * c) : ℝ) := by exact_mod_cast one_le_radical _
  have hr' : 0 < (radical (a * b * c) : ℝ) := zero_lt_one.trans_le hr
  have hp := Real.rpow_pos_of_pos hr' (1 + ε)
  rw [← Real.log_le_log_iff (by exact_mod_cast hc) (mul_pos (Real.exp_pos _) hp),
      Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, Real.log_rpow hr']
  obtain ⟨t, rfl, ht⟩ := reorder ha hb hab hcop
  rw [← ht] at hr ⊢
  change t.H ≤ max B 0 + (1 + ε) * t.R
  rcases le_total t.R ((1 - η) * t.H) with h | h
  · exact ((hB t h).trans (le_max_left ..)).trans
      (le_add_of_nonneg_right (mul_nonneg hd.le (Real.log_nonneg hr)))
  · calc
      _ = (1 + ε) * ((1 - η) * t.H) := by unfold η; field_simp; ring
      _ ≤ (1 + ε) * t.R := mul_le_mul_of_nonneg_left h hd.le
      _ ≤ _ := le_add_of_nonneg_left (le_max_right ..)

end OAI.NumberTheory.ABC.Rational
end
end
end FileDeduction

-- OAI.NumberTheory.ABC.Rational.Transfer
section FileTransfer
namespace OAI.NumberTheory.ABC.Rational
open Real NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K : Type} [Field K] [NumberField K]

private lemma choose_divisor {d : Fin 3 → ℕ}
    (hc : Pairwise fun i j => (d i).Coprime (d j)) (v : FinPlace K) :
    ∃ i, ∀ j ≠ i, v.abv (d j) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ j ≠ i, ¬ v.resPrime.val ∣ d j := by
    by_cases h : ∃ i, v.resPrime.val ∣ d i
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j hji hj => ?_⟩
      exact Nat.not_coprime_of_dvd_of_dvd v.resPrime.property.one_lt hj hi (hc hji)
    · exact ⟨0, fun j _ hj => h ⟨j, hj⟩⟩
  refine ⟨i, fun j hji => ?_⟩
  have hn : (d j : 𝓞 K) ∉ v.asIdeal := mt (v.natCast_mem _).mp (hi j hji)
  simpa only [map_natCast] using (v.abv_eq_one_iff _).mpr hn

private lemma inf_abv_int (v : InfinitePlace K) (n : ℤ) :
    (Place.inf v).abv n = |(n : ℝ)| :=
  (v.map_intCast n).trans (Int.norm_eq_abs n)

private lemma fin_abv_le_one (v : FinPlace K) (n : ℤ) : v.abv n ≤ 1 := by
  simpa only [map_intCast] using v.abv_le_one (n : 𝓞 K)

section
variable {Row Col : Type} {M : Fin 3 → Matrix Row Col ℤ} {s h : ℝ}

lemma Saving.place (hs : Saving s M) :
    ∃ f : Place K → ℝ, HasMean f (-s) ∧
      ∀ v, ∃ i, ∀ r c, v.abv (M i r c) ≤ exp (f v) := by
  obtain ⟨d, -, hc, hdiv, hbound⟩ := hs
  have hm : HasMean (fun v : Place K => ∑ i, log (v.abv (d i))) 0 := by
    simpa only [Finset.sum_const_zero] using
      hasMean_sum (s := Finset.univ)
        (f := fun i (v : Place K) => log (v.abv (d i)))
        (m := fun _ => 0) (fun i _ => hasMean_log _)
  refine ⟨fun v => (∑ i, log (v.abv (d i))) - arch v s, ?_, ?_⟩
  · simpa only [zero_sub] using hm.sub (hasMean_arch s)
  intro v
  cases v with
  | inf w =>
    refine ⟨0, fun r c => ?_⟩
    have he (i) : (Place.inf w).abv (d i) = d i := w.map_natCast _
    simpa only [he, arch_eq (v := Place.inf w) rfl, inf_abv_int] using hbound r c
  | fin w =>
    obtain ⟨i, hi⟩ := choose_divisor hc w
    refine ⟨i, fun r c => ?_⟩
    dsimp only
    rw [Place.abv_fin, arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w), sub_zero,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · obtain ⟨k, hk⟩ := hdiv i r c
      refine le_trans ?_ (le_exp_log _)
      rw [hk, Int.cast_mul, Int.cast_natCast, map_mul]
      exact mul_le_of_le_one_right (w.abv.nonneg _) (fin_abv_le_one w k)
    · intro j _ hji
      rw [hi j hji, log_one]

lemma place_upper {b : ℝ} {n : ℤ} (h : |(n : ℝ)| ≤ exp b) (v : Place K) :
    v.abv n ≤ exp (arch v b) := by
  cases v with
  | inf w =>
    rw [inf_abv_int, arch_eq (v := Place.inf w) rfl]
    exact h
  | fin w =>
    rw [arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w), exp_zero]
    exact fin_abv_le_one w _

private lemma GoodProbe.upper (hs : GoodProbe s h M) (v : Place K) (i r c) :
    v.abv (M i r c) ≤ exp (arch v (3 * h)) :=
  place_upper (hs.1 i r c) v

end

private noncomputable def mkData (K : Type) [Field K] [NumberField K]
    {σ : Scale} (seed : Seed σ) {T : ℕ} (hT : 0 < T)
    {Row Col : Type} [Fintype Row] [Fintype Col] [DecidableEq Col]
    [Nonempty Row] [Nonempty Col]
    (M : Fin σ.N → Fin 3 → Matrix Row Col ℤ)
    (aspect : log (Fintype.card Row) ≤ σ.n + log (Fintype.card Col))
    (hM : ∀ i, GoodProbe (σ.zeta * (T * seed.H i)) (T * seed.H i) (M i)) :
    ProbeData K σ where
  Row := Row
  Col := Col
  Alt := Fin 3
  rowDec := Classical.typeDecidableEq Row
  first := 0
  another := ⟨1, by decide⟩
  halt := le_trans (by norm_num) σ.hS
  h i := T * seed.H i
  h_pos i :=
    have hk : 0 < seed.k := (exp_pos _).trans_le seed.k_lo
    mul_pos (Nat.cast_pos.mpr hT) ((pow_pos hk _).trans_le (seed.H_ge_sq i))
  h_sep i j hij := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (seed.H_sep i j hij) (Nat.cast_nonneg _)
  probe i l := (M i l).map Int.cast
  upper i l v r c := by simpa only [Matrix.map_apply, map_intCast] using (hM i).upper v l r c
  saving i := by
    obtain ⟨f, hf, h⟩ := (hM i).2.1.place (K := K)
    refine ⟨f, hf.light, ?_, ?_⟩
    · rw [hf.eq, neg_mul]
    · simpa only [Matrix.map_apply, map_intCast] using h
  disjoint i l hl r c h c' := by
    apply (mul_eq_zero.mp ?_).resolve_left h
    rw [Matrix.map_apply, Matrix.map_apply, ← Int.cast_mul,
      (hM i).2.2 l hl r c c', Int.cast_zero]
  aspect := aspect

open Filter

theorem integerObstruction_of_finiteObstruction :
    FiniteObstruction → IntegerObstruction := by
  rintro h σ seed ⟨growth, hT⟩
  apply h σ seed ℚ
  refine ⟨growth, (hT.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro T ⟨⟨Row, Col, _, _, _, _, _, M, hr, hc, ha, hM, hp⟩, hTpos⟩
  let d := mkData ℚ seed hTpos M ha hM
  refine ⟨d, fun _ => rfl, hr, hc, hp.mono ?_⟩
  rintro p ⟨hp, hcert⟩
  let red : 𝓞 ℚ →+* ZMod p :=
    (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  refine ⟨hp, red, fun target => ?_⟩
  have hprobe : (fun i l => (d.probe i l).map red) =
      fun i l => (M i l).map Int.cast := by
    funext i l r c
    exact map_intCast red _
  rw [hprobe, mul_assoc, mul_assoc]
  exact hcert target

end OAI.NumberTheory.ABC.Rational
end FileTransfer

-- OAI.NumberTheory.ABC.Rational.ProbesRecord
section FileProbesRecord
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open MvPolynomial Real

variable (P : Param) (t : Triple)

lemma E_pos : 0 < P.E :=
  Nat.ceil_pos.mpr (div_pos (by norm_num) P.epos)

lemma entry_pos (ℓ) : 0 < t.val ℓ := by
  fin_cases ℓ
  · exact t.apos
  · exact t.bpos
  · exact t.cpos

lemma entry_le (ℓ) : log (t.val ℓ) ≤ t.H := by
  apply log_le_log (Nat.cast_pos.mpr (entry_pos t ℓ)) (Nat.cast_le.mpr _)
  fin_cases ℓ
  · exact t.ab.trans t.bc.le
  · exact t.bc.le
  · exact le_rfl

def step : ℝ := t.H / P.k

lemma step_pos : 0 < step P t := div_pos t.H_pos (k_pos P)
lemma k_step : P.k * step P t = t.H := mul_div_cancel₀ _ (k_pos P).ne'

structure Record where
  c : P.Code
  z : P.Axis → ℤ
  factor : ∀ ℓ, Factors P.E (t.val ℓ)
  eval_g : ∀ ℓ x, eval z ((digitForm c).g ℓ x) = (factor ℓ).g x
  z_bound : ∀ i, |(z i : ℝ)| ≤ exp (step P t) + 1
  cost : ∀ ℓ x,
    (digitForm c).n ℓ x * step P t ≤ log ((factor ℓ).g x) + step P t

private lemma choose_count {g : ℕ} (gp : 0 < g) (gle : log g ≤ t.H) :
    ∃ i : Fin (P.k + 1),
      (↑(i.val + 1) : ℝ) * step P t ≤ log g + step P t ∧
      g < exp ((↑(i.val + 1) : ℝ) * step P t) := by
  have hs := step_pos P t
  have hlog : 0 ≤ log g := log_nonneg (Nat.one_le_cast.mpr gp)
  let q := log g / step P t
  have hq : q ≤ P.k := (div_le_iff₀ hs).mpr ((k_step P t).symm ▸ gle)
  refine ⟨⟨⌊q⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hq)⟩, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ((le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hlog hs.le))) le_rfl
  · rw [← log_lt_iff_lt_exp (Nat.cast_pos.mpr gp), ← div_lt_iff₀ hs, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one q

lemma exists_record : Nonempty (Record P t) := by
  let G (ℓ) := Classical.choice (exists_factors (E_pos P) (entry_pos t ℓ))
  choose c low high using fun ℓ x =>
    choose_count P t ((G ℓ).pos x) (((G ℓ).log_le x).trans (entry_le t ℓ))
  change P.Code at c
  choose d hd using fun ℓ x => Digits.write none (coord c ℓ x) (high ℓ x)
  let b := Digits.base (step P t)

  let z : P.Axis → ℤ
    | none => b
    | some (ℓ, x, j) =>
      if h : j.val < len c ℓ x then (d ℓ x ⟨j.val, h⟩).val else 0
  refine ⟨⟨c, z, G, ?_, ?_, low⟩⟩
  · intro ℓ x
    apply hd ℓ x z rfl
    intro j
    simp [coord, z]
  · rintro (_ | ⟨ℓ, x, j⟩)
    · simpa [z, b] using Digits.base_le (step P t)
    · dsimp [z]
      split
      next h =>
        push_cast
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact (Nat.cast_le.mpr (d ℓ x ⟨j.val, h⟩).isLt.le).trans (Digits.base_le _)
      next =>
        simp only [Int.cast_zero, abs_zero]
        positivity

lemma step_big (bad : P.Bad t) : P.k ≤ step P t := by
  apply (le_div_iff₀ (k_pos P)).mpr
  rw [← sq]
  exact (pow_le_pow_right₀ P.one_le_k (by decide : 2 ≤ (3 : ℕ))).trans bad.1

lemma eps_step (bad : P.Bad t) : 100 ≤ P.eps * step P t :=
  (hundred_le_eps_mul_k P).trans (mul_le_mul_of_nonneg_left (step_big P t bad) P.epos.le)

lemma step_le : step P t ≤ t.H := by
  conv_rhs => rw [← k_step P t]
  exact le_mul_of_one_le_left (step_pos P t).le P.one_le_k

namespace Record
variable {P t} (r : Record P t)

lemma small (bad : P.Bad t) (i) :
    |(r.z i : ℝ)| ≤ exp (2 * t.H / P.k) := by
  have hs : 1 ≤ step P t := P.one_le_k.trans (step_big P t bad)
  have he : 2 ≤ exp (step P t) := by linarith only [hs, add_one_le_exp (step P t)]
  refine (r.z_bound i).trans ?_
  rw [mul_div_assoc, ← step, two_mul, exp_add]
  nlinarith only [he]

lemma eval_entry (ℓ) : eval r.z ((digitForm r.c).a ℓ) = t.val ℓ := by
  conv_rhs => rw [← (r.factor ℓ).prod_pow]
  simp only [Form.a, map_prod, map_pow, r.eval_g, Nat.cast_prod, Nat.cast_pow]

end Record

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end FileProbesRecord

-- OAI.NumberTheory.ABC.Rational.ProbesArch
section FileProbesArch
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

namespace Record
open Real

variable {P : Param} {t : Triple} (r : Record P t)

private lemma cost_entry (ℓ) :
    ((digitForm r.c).k ℓ : ℝ) * step P t ≤ log (t.val ℓ) + P.eps * t.H := by
  calc
    _ ≤ ∑ x, powIdx x * (log ((r.factor ℓ).g x) + step P t) := by
      rw [Form.k, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (r.cost ℓ x) (by positivity)
    _ ≤ _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, (r.factor ℓ).sum_log, ← Finset.sum_mul]
      conv_rhs => rw [← k_step P t, ← mul_assoc]
      have hs : (∑ x : Fin P.E, (powIdx x : ℝ)) ≤ (P.s : ℝ) ^ 2 := by
        exact_mod_cast sum_powIdx P
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        ((hs.trans (le_mul_of_one_le_left (by positivity) (by norm_num))).trans (headroom P))
        (step_pos P t).le)

private lemma cost_global :
    ((digitForm r.c).K : ℝ) * step P t ≤ t.H + P.eps * t.H := by
  obtain ⟨ℓ, he⟩ := K_eq r.c
  rw [he]
  exact (r.cost_entry ℓ).trans (add_le_add (entry_le t ℓ) le_rfl)

private lemma cost_all (ℓ) :
    (digitForm r.c).mu P.eps ℓ * step P t ≤ t.H + P.eps * t.H :=
  (mul_le_mul_of_nonneg_right (mu_le _ (eps_le_half P) ℓ) (step_pos P t).le).trans r.cost_global

private lemma cost_first :
    (digitForm r.c).mu P.eps 0 * step P t ≤
      (t.H + log t.a) / 2 + 2 * P.eps * t.H := by

  have ha := r.cost_entry 0
  change _ ≤ log t.a + _ at ha
  have hp := P.epos
  have hp' : 0 ≤ 1 / 2 - P.eps := sub_nonneg.mpr (eps_le_half P)
  rw [Form.mu, ite_eq_left rfl]
  linear_combination
    (1 / 2 + P.eps) * r.cost_global + (1 / 2 - P.eps) * ha +
    P.eps * Real.log_nonneg (Nat.one_le_cast.mpr t.apos)

private lemma pay_errors (bad : P.Bad t) (ℓ) :
    (step P t + 3) * ((digitForm r.c).mu P.eps ℓ + 2) ≤
      (digitForm r.c).mu P.eps ℓ * step P t + 3 * P.eps * t.H := by
  have hp := P.epos
  have h₁ : 2 * step P t ≤ P.eps * t.H := by
    conv_rhs => rw [← k_step P t, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 100).trans (hundred_le_eps_mul_k P))
      (step_pos P t).le
  have h₂ : 6 ≤ P.eps * t.H :=
    ((by norm_num : (6 : ℝ) ≤ 100).trans (eps_step P t bad)).trans
      (mul_le_mul_of_nonneg_left (step_le P t) hp.le)
  have h₃ : 3 * (digitForm r.c).mu P.eps ℓ ≤ P.eps * t.H := by
    have hm := (Nat.cast_nonneg _).trans (k_le_mu (digitForm r.c) hp.le ℓ)
    have hH := t.H_pos
    linear_combination
      P.eps / 2 * r.cost_all ℓ +
      (digitForm r.c).mu P.eps ℓ / 2 * ((by norm_num : (6 : ℝ) ≤ 100).trans (eps_step P t bad)) +
      P.eps * t.H / 2 * ((eps_le_half P).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
  linear_combination h₁ + h₂ + h₃

lemma arch_all (bad : P.Bad t) {T J : ℕ} (hT : 0 < T) (ℓ i j) :
    |((digitForm r.c).S P.eps T J r.z ℓ i j : ℝ)| ≤ exp (3 * (T * t.H)) := by
  refine (abs_S_le _ P.epos.le hT (step_pos P t).le r.z_bound _ (norm_g r.c ℓ) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((r.pay_errors bad ℓ).trans ?_) (by positivity)
  have hH := t.H_pos
  linear_combination r.cost_all ℓ + 4 * t.H * eps_le_half P

lemma arch_first (bad : P.Bad t) {T J : ℕ} (hT : 0 < T) (i j) :
    |((digitForm r.c).S P.eps T J r.z 0 i j : ℝ)| ≤
      exp (T * ((t.H + log t.a) / 2 + 5 * P.eps * t.H)) := by
  refine (abs_S_le _ P.epos.le hT (step_pos P t).le r.z_bound _ (norm_g r.c 0) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ)]
  refine mul_le_mul_of_nonneg_right ((r.pay_errors bad 0).trans ?_) (by positivity)
  linear_combination r.cost_first

end Record

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end FileProbesArch

-- OAI.NumberTheory.ABC.Rational.ProbesDivisor
section FileProbesDivisor
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open MvPolynomial Real

variable {E : ℕ}

def remain (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota' ε T J x - J

variable {ε : ℝ} {T J : ℕ}

lemma remain_lb (hε : 0 ≤ ε) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T) (x : Fin E) :
    T * (((1 / 2) - 3 * ε) * powIdx x - (1 / 2)) ≤ remain ε T J x := by
  have hu : (quota ε T x : ℝ) ≤ (remain ε T J x : ℝ) + 3 * J := by
    exact_mod_cast (by unfold remain quota'; omega :
      quota ε T x ≤ remain ε T J x + 3 * J)
  unfold quota at hu
  linear_combination hu + hJ + ε * T * ((Nat.one_le_cast (α := ℝ)).mpr (powIdx_pos x))
    + (Nat.lt_floor_add_one ((T : ℝ) * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x))).le

namespace Factors
variable {n : ℕ} (G : Factors E n)

def divisor (ε : ℝ) (T J : ℕ) : ℕ :=
  ∏ x, G.g x ^ remain ε T J x

lemma divisor_pos : 0 < G.divisor ε T J :=
  Finset.prod_pos (fun x _ => pow_pos (G.pos x) _)

lemma divisor_dvd_pow (hε : 0 ≤ ε) :
    G.divisor ε T J ∣ n ^ T := by
  conv_rhs => rw [← G.prod_pow, ← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro x _
  rw [← pow_mul]
  exact pow_dvd_pow _ ((Nat.sub_le ..).trans (quota'_le hε x))

lemma divisor_dvd_probe {σ : Type} (F : Form σ E)
    (z : σ → ℤ) (ℓ) (hg : ∀ x, eval z (F.g ℓ x) = G.g x) (r c) :
    (G.divisor ε T J : ℤ) ∣ F.S ε T J z ℓ r c := by
  rw [Form.S_apply]
  split
  case isFalse => exact dvd_zero _
  unfold Form.h divisor remain
  rw [coeff_translate, Nat.cast_prod]
  simp_rw [Nat.cast_pow, ← hg, ← map_pow, ← map_prod]
  exact map_dvd _ (Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ c.le)

lemma log_divisor_lb (hε : 0 ≤ ε) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T)
    (hn : 0 < n) (hE : 1 / (E : ℝ) ≤ 2 * ε) :
    T * ((log n - log (radical n)) / 2 - 4 * ε * log n)
      ≤ log (G.divisor ε T J) := by
  have hover : ∑ x, log (G.g x) ≤ log (radical n) + log n * (2 * ε) :=
    G.overhead.trans (by
      rw [div_eq_mul_one_div (log (n : ℝ))]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hE (Real.log_nonneg (Nat.one_le_cast.mpr hn))))
  calc
    _ ≤ T * ((1 / 2 - 3 * ε) * log n - 1 / 2 * ∑ x, log (G.g x)) := by
      linear_combination (T : ℝ) / 2 * hover
    _ = ∑ x, (T * ((1 / 2 - 3 * ε) * powIdx x - 1 / 2)) * log (G.g x) := by
      rw [← G.sum_log, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      rw [divisor, G.log_prod]
      exact Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_right (remain_lb hε hJ x) (G.log_nonneg x))

end Factors

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end FileProbesDivisor

-- OAI.NumberTheory.ABC.Rational.ProbesMain
section FileProbesMain
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open Real Probes

variable (t : Triple)

private lemma entries_pairwise :
    Pairwise (fun i j => (t.val i).Coprime (t.val j)) := by
  have hac : t.a.Coprime t.c := by rw [← t.add]; exact Nat.coprime_self_add_right.mpr t.cop
  have hbc : t.b.Coprime t.c := by rw [← t.add]; exact Nat.coprime_add_self_right.mpr t.cop.symm
  intro i j h
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact t.cop
  · exact hac
  · exact t.cop.symm
  · exact (h rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (h rfl).elim

private lemma sum_log_rad : ∑ ℓ, log (radical (t.val ℓ)) = t.R := by
  have habc : (t.a * t.b).Coprime t.c :=
    (entries_pairwise t (by decide : (0 : Fin 3) ≠ 2)).mul_left
      (entries_pairwise t (by decide : (1 : Fin 3) ≠ 2))
  rw [Fin.sum_univ_three, Triple.R, log_radical_mul habc, log_radical_mul t.cop]
  rfl

variable {t} {P : Param}

private lemma second_large (bad : P.Bad t) : t.H ≤ log t.b + P.eps * t.H := by
  calc
    _ ≤ log (t.b * 2) := by
      have hab : t.c ≤ t.b * 2 := by rw [← t.add, mul_two]; gcongr; exact t.ab
      exact log_le_log (Nat.cast_pos.mpr t.cpos) (by exact_mod_cast hab)
    _ = log t.b + log 2 := log_mul (Nat.cast_ne_zero.mpr t.bpos.ne') (by norm_num)
    _ ≤ _ := by
      have h : 100 ≤ P.eps * t.H :=
        (eps_step P t bad).trans (mul_le_mul_of_nonneg_left (step_le P t) P.epos.le)
      exact add_le_add le_rfl
        ((log_le_self (by norm_num : (0 : ℝ) ≤ 2)).trans ((by norm_num : (2 : ℝ) ≤ 100).trans h))

private lemma gain (bad : P.Bad t) :
    (t.H + log t.a) / 2 + 5 * P.eps * t.H + 1 / P.s * t.H ≤
      ((∑ ℓ, log (t.val ℓ)) - t.R) / 2 - 12 * P.eps * t.H := by
  rw [Fin.sum_univ_three]
  change _ ≤ ((log t.a + log t.b + t.H) - t.R) / 2 - 12 * P.eps * t.H
  have hs : 1 / P.s ≤ P.eps := (div_le_iff₀ P.s_pos).mpr
    ((by norm_num : (1 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
  have hH := t.H_pos
  have hp := P.epos
  linear_combination second_large bad / 2 + bad.2 / 2 + t.H * hs +
    (63 / 2) * (mul_nonneg hp.le hH.le)

variable (r : Record P t) {T : ℕ}

private lemma per_entry (hT : P.k ^ 2 ≤ T) (ℓ) :
    T * ((log (t.val ℓ) - log (radical (t.val ℓ))) / 2 - 4 * P.eps * t.H) ≤
      log ((r.factor ℓ).divisor P.eps T (P.J T)) := by
  have hp := P.epos
  have hJ : 3 * (P.J T : ℝ) + 1 ≤ P.eps * T := by
    have j : (P.J T : ℝ) ≤ P.rho * T := Nat.floor_le (mul_nonneg P.rho_pos.le (by positivity))
    have jt : 100 ≤ P.eps * T :=
      (hundred_le_eps_mul_k P).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (k_le_T P hT)) hp.le)
    linarith only [j, jt, mul_le_mul_of_nonneg_right P.rho_le (Nat.cast_nonneg T)]
  have hE : 1 / (P.E : ℝ) ≤ 2 * P.eps := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (E_pos P))]
    have h : 3 ≤ P.eps * P.E := (div_le_iff₀' hp).mp (Nat.le_ceil _)
    linarith only [h]
  apply le_trans _ ((r.factor ℓ).log_divisor_lb hp.le hJ (entry_pos t ℓ) hE)
  gcongr
  exact entry_le t ℓ

lemma Probes.Record.good (bad : P.Bad t) (hT : P.k ^ 2 ≤ T) :
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      ((digitForm r.c).S P.eps T (P.J T) r.z) := by
  refine ⟨r.arch_all bad (T_pos P hT), ?_, ?_⟩
  ·
    refine ⟨fun ℓ => (r.factor ℓ).divisor P.eps T (P.J T),
      fun ℓ => (r.factor ℓ).divisor_pos, ?_, ?_, ?_⟩
    · intro i j h
      exact Nat.Coprime.of_dvd ((r.factor i).divisor_dvd_pow P.epos.le)
        ((r.factor j).divisor_dvd_pow P.epos.le) ((entries_pairwise t h).pow _ _)
    · exact fun ℓ => (r.factor ℓ).divisor_dvd_probe (digitForm r.c) r.z ℓ (r.eval_g ℓ)
    · intro i j
      apply (r.arch_first bad (T_pos P hT) i j).trans
      rw [exp_le_exp, le_sub_iff_add_le]
      apply le_trans _ (Finset.sum_le_sum (fun ℓ _ => per_entry r hT ℓ))
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, sum_log_rad, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linear_combination (T : ℝ) * gain bad
  ·
    intro ℓ h i j k
    rw [Form.S_apply, Form.S_apply]
    split
    · next hi => rw [ite_eq_right (hi.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]

theorem probeLemma : ProbeLemma := by
  intro P
  refine ⟨axis_le P, digitForm, fun c _ h => fits c h, ?_⟩
  intro t bad
  obtain ⟨r⟩ := exists_record P t
  exact ⟨r.c, r.z, r.small bad, r.eval_entry, fun _ h => r.good bad h⟩

end OAI.NumberTheory.ABC.Rational
end
end FileProbesMain
