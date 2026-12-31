
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.Constants
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith



/-! Spectral hypotheses on individual reciprocal roots, not on class sums.
The polar part of a constant character is separated before imposing RH. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev.Artin
open scoped ComplexConjugate
open Finset
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
variable {P : Type*} {d q g B : ℕ} {T : Table G I} {X : Places G P}
  {A : Euler T X} {D : Constants G d}

def Q (q n : ℕ) : ℝ := (Real.sqrt q) ^ n
def budget (g B : ℕ) := 2*g+B+2

theorem Qsq (q n : ℕ) : Q q n ^ 2 = (q : ℝ)^n := by
  rw [Q, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]

theorem Qone (hq : 2 ≤ q) (n : ℕ) : 1 ≤ Q q n :=
  one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ q)))

theorem Qle (hq : 2 ≤ q) (n : ℕ) : Q q n ≤ (q : ℝ)^n := by
  rw [← Qsq]
  exact le_self_pow₀ (Qone hq n) (by decide)

structure Spectrum (I : Type*) where
  z : I → ℕ
  u : I → ℕ
  p : I → ℕ
  root : ∀ i, Fin (z i) → ℂ
  weakPole : ∀ i, Fin (u i) → ℂ
  pole : ∀ i, Fin (p i) → ℂ
  cost : I → ℕ

namespace Spectrum
variable (S : Spectrum I)
def series (i : I) : Series :=
  rationalL (S.root i) (S.weakPole i) * (∏ j, factor (S.pole i j))⁻¹

def error (n : ℕ) (i : I) := (∑ j, S.weakPole i j ^ n) - ∑ j, S.root i j ^ n

omit [Fintype I] [DecidableEq I] in
theorem trace (i : I) {n : ℕ} (hn : 0 < n) :
    ghost (S.series i) n = (∑ j, S.pole i j ^ n) + S.error n i := by
  rw [series, ghost_mul, powerSums _ _ hn, ghost_inv, ghost_prod]
  simp only [ghost_factor _ hn, sum_neg_distrib, neg_neg, error]
  rw [add_comm]

end Spectrum

/-- The genus counts the total genus after extending constants.
B bounds the dimension-weighted bad-fibre degrees. -/
structure Weil (A : Euler T X) (D : Constants G d) (q g B : ℕ) extends Spectrum I where
  size : 2 ≤ q
  constants : D.respects X
  factor : ∀ i, A.L i = toSpectrum.series i
  RH : ∀ i j, ‖root i j‖ ≤ Real.sqrt q
  weakRH : ∀ i j, ‖weakPole i j‖ ≤ Real.sqrt q
  polarTrace : ∀ n : ℕ, 0 < n → ∀ i,
    (∑ j, pole i j ^ n) = ((q : ℂ)^n + 1) * D.polar T n i
  genus : (∑ i, T.dim i * (z i + u i)) = 2*g
  bad : ∀ n, 0 < n → ∀ i, ‖A.ram n i‖ ≤ cost i
  ramification : (∑ i, T.dim i * cost i) ≤ B

theorem roots_bound {r : ℕ} (f : Fin r → ℂ) (h : ∀ i, ‖f i‖ ≤ Real.sqrt q) (n : ℕ) :
    ‖∑ i, f i ^ n‖ ≤ r * Q q n := by
  apply (norm_sum_le _ _).trans
  have e : (∑ _ : Fin r, Q q n) = r * Q q n := by simp
  rw [← e]
  refine sum_le_sum fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) n

namespace Weil
variable (H : Weil A D q g B)
def remainder (n : ℕ) (i : I) := H.error n i - A.ram n i
def costTotal (i : I) := H.z i + H.u i + H.cost i

theorem rem_bound {n : ℕ} (hn : 0 < n) (i : I) :
    ‖H.remainder n i‖ ≤ H.costTotal i * Q q n := by
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (roots_bound _ (H.weakRH i) n) (roots_bound _ (H.RH i) n))) (H.bad n hn i)
      |>.trans ?_)
  unfold costTotal
  push_cast
  have := mul_le_mul_of_nonneg_left (Qone H.size n) (Nat.cast_nonneg (α := ℝ) (H.cost i))
  linarith

theorem cost_bound : (∑ i, T.dim i * H.costTotal i) ≤ 2*g+B := by
  simp only [costTotal, mul_add, sum_add_distrib]
  have e := H.genus
  simp only [mul_add, sum_add_distrib] at e
  rw [e]
  exact Nat.add_le_add_left H.ramification _

theorem rem_sum {n : ℕ} (hn : 0 < n) :
    (∑ i, (T.dim i : ℝ) * ‖H.remainder n i‖) ≤ (2*g+(B : ℝ)) * Q q n := by
  calc
    _ ≤ ∑ i, (T.dim i : ℝ) * (H.costTotal i * Q q n) := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (H.rem_bound hn i) (by positivity)
    _ = ((∑ i, T.dim i * H.costTotal i : ℕ) : ℝ) * Q q n := by
      push_cast
      simp only [sum_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast H.cost_bound)
      (by unfold Q; positivity)

theorem coefficient {n : ℕ} (hn : 0 < n) (i : I) :
    X.unram T n i = ((q : ℂ)^n+1) * D.polar T n i + H.remainder n i := by
  have h := A.trace n hn i
  rw [H.factor, Spectrum.trace _ _ hn, H.polarTrace n hn] at h
  unfold remainder
  rw [← add_sub_assoc, h, add_sub_cancel_right]

include H in
theorem weighted_bound (c : I) {n : ℕ} (hn : 0 < n) :
    |(X.weighted T c n : ℝ) - D.rate T c n * (q : ℝ)^n| ≤
      (2*g+(B : ℝ)+1) * Q q n := by
  have eq : (X.weighted T c n : ℂ) - (D.rate T c n : ℂ) * (q : ℂ)^n =
      T.project c (H.remainder n) + (D.rate T c n : ℂ) := by
    rw [← X.orthogonality T c n]
    have he : T.project c (X.unram T n) =
        ((q : ℂ)^n+1) * T.project c (D.polar T n) + T.project c (H.remainder n) := by
      rw [← T.project_mul]
      simp only [Table.project, H.coefficient hn, mul_add, sum_add_distrib]
    rw [he, D.polar_class]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (D.rate_bounds T c n).1, add_mul, one_mul]
  exact add_le_add ((T.norm_project c _).trans (H.rem_sum hn))
    ((D.rate_bounds T c n).2.trans (Qone H.size n))

include H in
theorem base_bound {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (X.U n).card ≤ budget g B * (q : ℝ)^n := by
  have he := H.coefficient hn T.trivialRow
  rw [X.base, D.polar_trivial, mul_one] at he
  have hdim : T.dim T.trivialRow = 1 := by
    have h := (T.identity T.trivialRow).symm.trans (T.trivialChar 1)
    exact_mod_cast h
  have hr := (single_le_sum (s := univ)
    (f := fun i => (T.dim i : ℝ) * ‖H.remainder n i‖) (fun _ _ => by positivity)
    (mem_univ T.trivialRow)).trans (H.rem_sum hn)
  rw [hdim,Nat.cast_one,one_mul] at hr
  have hi : n * (X.U n).card ≤ ∑ d ∈ n.divisors, d * (X.U d).card :=
    single_le_sum (f := fun d => d * (X.U d).card) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩)
  have hj := congrArg norm he
  rw [Complex.norm_natCast] at hj
  refine le_trans (by exact_mod_cast hi : (n:ℝ) * (X.U n).card ≤
    ((∑ d ∈ n.divisors, d * (X.U d).card : ℕ) : ℝ)) ?_
  rw [hj]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hr).trans ?_)
  rw [norm_pow, Complex.norm_natCast, norm_one, budget]
  push_cast
  have hq := Qle H.size n
  have h1 := Qone H.size n
  have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*(g:ℝ)+B by positivity)
  linarith

end Weil
end LanglandsGaloisGeo.WeightsChebotarev.Artin
