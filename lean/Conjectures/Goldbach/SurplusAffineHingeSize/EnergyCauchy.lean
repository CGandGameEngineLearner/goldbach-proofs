import Conjectures.Goldbach.SurplusAffineHingeSize.EnergyDefs

open Finset
open scoped Classical
noncomputable section
namespace SASH.Energy

def band (T : ℕ) := Ico T (2*T)
def mass (N T : ℕ) (e : Finset ℕ) : ℝ :=
  ∑ m ∈ band T, (∏ p ∈ e, w N m p) / (m:ℝ)^4
def left (N T p : ℕ) := v p * u N T p
def right (N T p : ℕ) := v p / u N T p

lemma mass_nn (N T : ℕ) (e : Finset ℕ) : 0 ≤ mass N T e :=
  sum_nonneg fun m _ => div_nonneg (prod_nonneg fun p _ => w_nn N m p) (by positivity)

set_option maxHeartbeats 2500000 in
lemma left_nn {N T : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T) {p : ℕ} (hp : p.Prime) :
    0 ≤ left N T p :=
  mul_nonneg (v_pos hp).le (u_pos hN hT hp).le
lemma right_nn {N T : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T) {p : ℕ} (hp : p.Prime) :
    0 ≤ right N T p :=
  div_nonneg (v_pos hp).le (u_pos hN hT hp).le

set_option maxHeartbeats 2500000 in
private lemma weighted {N T : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T)
    {e : Finset ℕ} (he : e ∈ (Nat.primesLE N).powerset) :
    (∏ p ∈ e, v p) * Real.sqrt (mass N T e) =
    Real.sqrt (∏ p ∈ e, left N T p) *
      Real.sqrt ((∏ p ∈ e, right N T p) * mass N T e) := by
  have hp (p : ℕ) (hp : p ∈ e) := (Nat.mem_primesLE.mp (mem_powerset.mp he hp)).2
  have hl := prod_nonneg (s := e) (f := left N T) fun p h => left_nn hN hT (hp p h)
  have hr := prod_nonneg (s := e) (f := right N T) fun p h => right_nn hN hT (hp p h)
  have hv := prod_nonneg (s := e) (f := v) fun p h => (v_pos (hp p h)).le
  have heq : (∏ p ∈ e, left N T p) * (∏ p ∈ e, right N T p) = (∏ p ∈ e, v p)^2 := by
    rw [← prod_mul_distrib, ← prod_pow]
    refine prod_congr rfl fun p h => ?_
    have h₁ := u_pos hN hT (hp p h)
    unfold left right
    field_simp
  rw [Real.sqrt_mul hr, ← mul_assoc, ← Real.sqrt_mul hl, heq, Real.sqrt_sq hv]

set_option maxHeartbeats 2500000 in
lemma cs_bound {N T : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T) :
    (∑ e ∈ (Nat.primesLE N).powerset, (∏ p ∈ e, v p) * Real.sqrt (mass N T e))^2 ≤
    (∏ p ∈ Nat.primesLE N, (1 + left N T p)) *
    (∑ m ∈ band T, (∏ p ∈ Nat.primesLE N, (1 + right N T p * w N m p)) / (m:ℝ)^4) := by
  let s := (Nat.primesLE N).powerset
  let f (e : Finset ℕ) := Real.sqrt (∏ p ∈ e, left N T p)
  let g (e : Finset ℕ) := Real.sqrt ((∏ p ∈ e, right N T p) * mass N T e)
  have eq₁ : ∑ e ∈ s, f e ^ 2 = ∏ p ∈ Nat.primesLE N, (1 + left N T p) := by
    rw [prod_one_add]
    refine sum_congr rfl fun e he => Real.sq_sqrt (prod_nonneg fun p hp => ?_)
    exact left_nn hN hT (Nat.mem_primesLE.mp (mem_powerset.mp he hp)).2
  have eq₂ : ∑ e ∈ s, g e ^ 2 =
      ∑ m ∈ band T, (∏ p ∈ Nat.primesLE N, (1 + right N T p * w N m p)) / (m:ℝ)^4 := by
    calc
      _ = ∑ e ∈ s, ∑ m ∈ band T, (∏ p ∈ e, right N T p * w N m p) / (m:ℝ)^4 := by
        refine sum_congr rfl fun e he => ?_
        have hr : 0 ≤ ∏ p ∈ e, right N T p := prod_nonneg fun p hp =>
          right_nn hN hT (Nat.mem_primesLE.mp (mem_powerset.mp he hp)).2
        unfold g
        rw [Real.sq_sqrt (mul_nonneg hr (mass_nn ..)),mass,mul_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [prod_mul_distrib, ← mul_div_assoc]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [prod_one_add, sum_div]
  have heq : (∑ e ∈ (Nat.primesLE N).powerset, (∏ p ∈ e, v p) * Real.sqrt (mass N T e)) =
      ∑ e ∈ s, f e * g e :=
    sum_congr rfl fun _ he => weighted hN hT he
  rw [heq, ← eq₁, ← eq₂]
  exact sum_mul_sq_le_sq_mul_sq s f g

set_option maxHeartbeats 2500000 in
lemma prod_bound {N : ℕ} {f : ℕ → ℝ} (hf : ∀ p : ℕ, p.Prime → 0 ≤ f p)
    {x a b : ℝ} (hx : 0 < x)
    (hb : ∑ p ∈ Nat.primesLE N, f p ≤ a * Real.log x + b) :
    (∏ p ∈ Nat.primesLE N, (1 + f p)) ≤ Real.exp b * x^a := by
  calc
    _ ≤ ∏ p ∈ Nat.primesLE N, Real.exp (f p) := by
      refine prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (hf p (Nat.mem_primesLE.mp hp).2))
        fun p _ => ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.rpow_def_of_pos hx, ← Real.exp_add, Real.exp_le_exp]
      linarith

end SASH.Energy
