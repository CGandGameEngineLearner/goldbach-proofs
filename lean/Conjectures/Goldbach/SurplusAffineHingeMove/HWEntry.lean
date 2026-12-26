import Conjectures.Goldbach.SurplusAffineHingeMove.HNorm
import Conjectures.Goldbach.SurplusAffineHingeMove.HSupport
import Conjectures.Goldbach.SurplusAffineHingeMove.HPeelLabel
namespace NianAffineMove.Wrap
noncomputable section
open Finset Filter
open scoped Classical

def central (N : ℕ) : Finset ℕ :=
  (Icc 2 (N-2)).filter fun x => x.Coprime N ∧
    (N:ℝ)/(Real.log N)^300 ≤ (x:ℝ) ∧ (N:ℝ)/(Real.log N)^300 ≤ ((N-x:ℕ):ℝ)

def A (N : ℕ) (δ : ℝ) (n : ℕ) := n.primeFactors.filter
  (fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^(1/2-δ))
def P (n : ℕ) : ℝ := if n.Prime then 1 else 0
def B (N : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  if (∑ r ∈ n.primeFactors, n.factorization r) = 2 ∧
    (∀ r ∈ n.primeFactors, N < r^3) ∧ (A N δ n).Nonempty then 1 else 0
def scale (N : ℕ) := series N * (N:ℝ) / (Real.log N)^2
def br (N : ℕ) (δ : ℝ) (f : ℕ → ℝ) :=
  (∑ x ∈ central N, (P + B N δ) x * f (N-x)) / scale N

def hinge (N : ℕ) (V : ℝ) (g n : ℕ) : ℝ :=
  if g ∣ n then ∑ d ∈ (n/g).divisors, (ArithmeticFunction.moebius d : ℝ) * 1 *
    max (Real.log (V/(g:ℝ)/(d:ℝ))/Real.log N) 0 else 0

def mark (N g : ℕ) (V : ℝ) := Real.log V / Real.log N - u N g

def diffValue (N g : ℕ) (b : Bool) (V W : ℝ) (n : ℕ) : ℝ :=
  if b then |hinge N V g n - hinge N W g n| else |hinge N V g n|

variable {N g x n : ℕ} {δ V W a h : ℝ}

lemma hinge_eq (hV : 0 < V) (hg : 1 ≤ g) (hd : g ∣ n) :
    hinge N V g n = H N (n/g) (mark N g V) := by
  unfold hinge H
  rw [ite_eq_left hd]
  refine sum_congr rfl fun d hD => ?_
  have hd' : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hD
  have hg' : (0:ℝ) < g := by exact_mod_cast (show 0 < g from hg)
  rw [mul_one, Real.log_div (by positivity) hd'.ne',Real.log_div hV.ne' hg'.ne',
    sub_div,sub_div,max_comm]
  rfl

lemma diff_eq (b : Bool) (hV : 0 < V) (hW : 0 < W) (hg : 1 ≤ g)
    (ha : mark N g V = a) (hh : mark N g W = a+h) (hd : g ∣ n) :
    diffValue N g b V W n = swing b h (H N (n/g)) a := by
  unfold diffValue swing
  rw [hinge_eq hV hg hd, hinge_eq hW hg hd,ha,hh]

lemma central_cube (hn : 2 ≤ N) (hL : 1 ≤ Real.log N)
    (hpow : (Real.log N)^900 ≤ N) (hx : x ∈ central N) : N < x^3 := by
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from hn)
  have hx' := (mem_filter.mp hx).2.2.1
  have h0 : 0 < Real.log N := by linarith
  rw [div_le_iff₀ (by positivity)] at hx'
  have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hx' 3
  rw [mul_pow,← pow_mul, show 300*3=900 by rfl] at h3
  by_contra! hc
  have hc' : (x:ℝ)^3 ≤ N := by exact_mod_cast hc
  have h2 : (N:ℝ)^3 ≤ N*N :=
    h3.trans (mul_le_mul hc' hpow (by positivity) (by positivity))
  have ht := pow_lt_pow_right₀ hn' (by decide : 2 < 3)
  exact ht.not_ge (by rwa [pow_two])

lemma rough_weight (hn : 2 ≤ N) (hL : 1 ≤ Real.log N)
    (hpow : (Real.log N)^900 ≤ N) (hx : x ∈ central N)
    (hwt : (P+B N δ) x ≠ 0) :
    ∀ p : ℕ, p.Prime → p ∣ x → N < p^3 := by
  intro p hp hd
  by_cases hx' : x.Prime
  · rw [(Nat.prime_dvd_prime_iff_eq hp hx').mp hd]
    exact central_cube hn hL hpow hx
  have hB : (∑ r ∈ x.primeFactors, x.factorization r) = 2 ∧
      (∀ r ∈ x.primeFactors, N < r^3) ∧ (A N δ x).Nonempty := by
    by_contra h
    exact hwt (by simp only [P,B,Pi.add_apply,ite_eq_right hx',ite_eq_right h,zero_add])
  have h2 := (mem_Icc.mp (mem_filter.mp hx).1).1
  exact hB.2.1 p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)

lemma central_of_dvd (hx : x ∈ central N) (_hg : 1 ≤ g) (hd : g ∣ N-x) :
    N - g*((N-x)/g) = x ∧ g*((N-x)/g) < N ∧ (N-x)/g ∈ Icc 1 (N/g) := by
  have h := mem_Icc.mp (mem_filter.mp hx).1
  have he := Nat.mul_div_cancel' hd
  have hh : 0 < (N-x)/g := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at he
    omega
  exact ⟨by omega,by omega,mem_Icc.mpr ⟨hh,Nat.div_le_div_right (Nat.sub_le _ _)⟩⟩

lemma weight_le (N x : ℕ) (δ : ℝ) : (P+B N δ) x ≤ 2 := by
  simp only [Pi.add_apply,P,B]
  split <;> split <;> norm_num

end
end NianAffineMove.Wrap
