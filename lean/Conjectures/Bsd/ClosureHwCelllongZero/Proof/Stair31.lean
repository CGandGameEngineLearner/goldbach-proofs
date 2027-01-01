import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Cumulative31
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Increment31

noncomputable section
open Conjectures.Bsd.SeedTests.Window MeasureTheory Complex Finset Filter
namespace ShortPhase.Cumulative

variable (M : ℕ) (a : ℕ → ℝ) (b : ℝ) (f : ℕ → ℝ)

/-- Values on consecutive subintervals, written as a sum of right tails. -/
def stair (x : ℝ) :=
  ∑ j ∈ range M, (Set.Ioc (a j) b).indicator (fun _ => f (j+1)-f j) x

lemma locate (ha : Monotone a) {x : ℝ} (hx : x ∈ Set.Ioc (a 0) (a M)) :
    ∃ j < M, x ∈ Set.Ioc (a j) (a (j+1)) := by
  induction M with
  | zero => exact False.elim (hx.1.not_ge hx.2)
  | succ M ih =>
    by_cases h : a M < x
    · exact ⟨M,Nat.lt_succ_self _,h,hx.2⟩
    obtain ⟨j,hj,r⟩ := ih ⟨hx.1,le_of_not_gt h⟩
    exact ⟨j,Nat.lt_succ_of_lt hj,r⟩

lemma stair_inside (ha : Monotone a) (hend : a M = b) (hz : f 0 = 0)
    {j : ℕ} (hj : j < M) {x : ℝ} (hx : x ∈ Set.Ioc (a j) (a (j+1))) :
    stair M a b f x = f (j+1) := by
  have xb := hx.2.trans ((ha hj).trans_eq hend)
  unfold stair
  rw [← sum_subset (range_mono hj) (by
    intro k _ hk
    have le : j+1 ≤ k := le_of_not_gt (fun h => hk (mem_range.mpr h))
    exact Set.indicator_of_notMem (fun h : x ∈ Set.Ioc (a k) b => h.1.not_ge (hx.2.trans (ha le))) (fun _ => f (k+1)-f k))]
  calc
    _ = ∑ k ∈ range (j+1), (f (k+1)-f k) := by
      exact sum_congr rfl fun k hk => Set.indicator_of_mem
        (show x ∈ Set.Ioc (a k) b from ⟨lt_of_le_of_lt (ha (Nat.le_of_lt_succ (mem_range.mp hk))) hx.1,xb⟩) (fun _ => f (k+1)-f k)
    _ = _ := by rw [sum_range_sub,hz,sub_zero]

lemma stair_outside (ha : Monotone a) {x : ℝ} (hx : x ∉ Set.Ioc (a 0) b) :
    stair M a b f x = 0 := by
  unfold stair
  exact sum_eq_zero fun j _ => Set.indicator_of_notMem
    (fun h : x ∈ Set.Ioc (a j) b => hx ⟨lt_of_le_of_lt (ha (Nat.zero_le j)) h.1,h.2⟩) (fun _ => f (j+1)-f j)

variable (P : Palette) (B : ℝ)

def sample (t : ℝ) :=
  ∑ j ∈ range M, coeff P B b a t j * ((f (j+1)-f j : ℝ):ℂ)

def dsample (t : ℝ) :=
  ∑ j ∈ range M, dcoeff P B b a t j * ((f (j+1)-f j : ℝ):ℂ)

lemma sample_deriv (t : ℝ) :
    HasDerivAt (sample M a b f P B) (dsample M a b f P B t) t := by
  unfold sample dsample
  exact HasDerivAt.fun_sum (A := fun j y => coeff P B b a y j * ((f (j+1)-f j : ℝ):ℂ))
    (A' := fun j => dcoeff P B b a t j * ((f (j+1)-f j : ℝ):ℂ))
    fun j _ => (deriv P B b a t j).mul_const _

lemma dsample_continuous : Continuous (dsample M a b f P B) := by
  unfold dsample
  exact continuous_finsetSum _ fun j _ => (continuous_dcoeff P B b a j).mul continuous_const

def core (x : ℝ) : ℂ := ((Real.exp (B-x)/P.norm : ℝ):ℂ) * (stair M a b f x : ℂ)

lemma sample_eq (ha : Monotone a) (hend : a M = b) (t : ℝ) :
    sample M a b f P B t =
      ∫ x : ℝ, core M a b f P B x * Complex.exp (t*I*x) := by
  let W (x : ℝ) := ((Real.exp (B-x)/P.norm : ℝ):ℂ) * Complex.exp (t*I*x)
  let F (j : ℕ) := (Set.Ioc (a j) b).indicator (fun x => W x * ((f (j+1)-f j : ℝ):ℂ))
  have hi (j : ℕ) : Integrable (F j) := by
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (Continuous.integrableOn_Ioc (by unfold W; fun_prop))
  have eq (x : ℝ) : core M a b f P B x * Complex.exp (t*I*x) =
      ∑ j ∈ range M, F j x := by
    unfold core stair
    rw [Complex.ofReal_sum,mul_sum,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : x ∈ Set.Ioc (a j) b
    · simp only [F,W,Set.indicator_of_mem h]; ring
    · simp [F,h]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  unfold sample
  refine sum_congr rfl fun j hj => ?_
  unfold F
  rw [integral_indicator measurableSet_Ioc, integral_mul_const,
    coeff_eq P B b a t j ((ha (le_of_lt (mem_range.mp hj))).trans_eq hend)] <;> rfl

open FlipHarm.Walsh

lemma sample_cost {n : ℕ} (hn : 0 < n) (ha : Monotone a) (hend : a M = b)
    (hB : B ≤ a 0) (R : ℕ → ℝ) (hr : Monotone R) (h0 : 0 ≤ R 0) (t : ℝ) :
    (∑ A : Finset (Fin n), (A.card:ℝ) *
      ((∫ w, ‖sample M a b (fun j => factor (clip (R j)) A w) P B t‖^2 ∂gaussian n)
        / (Fintype.card (Cube n):ℝ)^2)) ≤ (8/(1+|t|))^2 * 2 :=
  ClipSteps.response_cost M R (coeff P B b a t) (by positivity : 0 < 8/(1+|t|)) hr h0
    (fun j hj => coeff_le P B b a (hB.trans (ha (Nat.zero_le j)))
      ((ha (le_of_lt hj)).trans_eq hend) t) hn

lemma dsample_cost {n : ℕ} (hn : 0 < n) (ha : Monotone a) (hend : a M = b)
    (hB : B ≤ a 0) (hl : 0 ≤ a 0) (hb : b ≤ width)
    (R : ℕ → ℝ) (hr : Monotone R) (h0 : 0 ≤ R 0) (t : ℝ) :
    (∑ A : Finset (Fin n), (A.card:ℝ) *
      ((∫ w, ‖dsample M a b (fun j => factor (clip (R j)) A w) P B t‖^2 ∂gaussian n)
        / (Fintype.card (Cube n):ℝ)^2)) ≤ (16/(1+|t|))^2 * 2 :=
  ClipSteps.response_cost M R (dcoeff P B b a t) (by positivity : 0 < 16/(1+|t|)) hr h0
    (fun j hj => dcoeff_le P B b a (hB.trans (ha (Nat.zero_le j)))
      ((ha (le_of_lt hj)).trans_eq hend) (hl.trans (ha (Nat.zero_le j))) hb t) hn

end ShortPhase.Cumulative
end
