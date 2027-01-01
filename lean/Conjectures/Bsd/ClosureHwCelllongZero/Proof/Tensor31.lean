import Conjectures.Bsd.ClosureHwCelllongZero.Proof.S3
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.S5

/- A cubic upper bound for each odd symmetric-power trace implies a linear
   upper bound for each odd tensor moment, without any absolute values on
   the sums. The coefficients v may already include signed style weights. -/
noncomputable section
namespace FlipHarm.Conductor.Tensor
open Finset Real

variable {ι : Type*} (s : Finset ι) (v θ : ι → ℝ) {C : ℝ}

def moment (j n : ℕ) :=
  ∑ i ∈ s, v i * (cos (θ i))^j * tr n (θ i)

lemma first (j : ℕ) :
    moment s v θ (j+1) 0 = moment s v θ j 1 / 2 := by
  unfold moment
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [tr_zero,tr_one,pow_succ]
  ring

lemma step (j n : ℕ) :
    moment s v θ (j+1) (n+1) =
    (moment s v θ j (n+2) + moment s v θ j n) / 2 := by
  unfold moment
  rw [← sum_add_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add,tr_step,tr_one,pow_succ]
  ring

theorem cubic
    (bound : ∀ n : ℕ, Odd n → (∑ i ∈ s, v i * tr n (θ i)) ≤ C*((n:ℝ)+1)^3)
    (j n : ℕ) (h : Odd (j+n)) :
    moment s v θ j n ≤ C * (((n:ℝ)+1)^3 + 3*j*(n+1:ℝ)) := by
  induction j generalizing n with
  | zero =>
    rw [zero_add] at h
    simpa [moment] using bound n h
  | succ j ih =>
    cases n with
    | zero =>
      rw [first]
      have t := ih 1 (by rw [Nat.add_zero] at h; exact h)
      push_cast at t ⊢
      linarith only [t]
    | succ n =>
      rw [step]
      have t := ih (n+2) (by rw [show j+(n+2) = j.succ+n.succ by omega]; exact h)
      have u := ih n (by
        obtain ⟨k,hk⟩ := h
        exact ⟨k-1,by omega⟩)
      push_cast at t u ⊢
      linarith only [t,u]

theorem odd_power
    (bound : ∀ n : ℕ, Odd n → (∑ i ∈ s, v i * tr n (θ i)) ≤ C*((n:ℝ)+1)^3)
    (j : ℕ) (h : Odd j) :
    (∑ i ∈ s, v i * (cos (θ i))^j) ≤ C*(1+3*(j:ℝ)) := by
  simpa [moment,tr_zero] using cubic s v θ bound j 0 (by simpa using h)

open FlipHarm.Walsh MeasureTheory Filter Topology
open Conjectures.Bsd.SeedTests.Window (clip)

variable {κ : Type*} (l r : ι → κ) (u : κ → ℝ)

def GeneralQuadratic (s : Finset ι) (v θ : ι → ℝ) (l r : ι → κ)
    (fee : (κ → ℝ) → ℝ) :=
  ∀ n : ℕ, Odd n → ∀ f : κ → ℝ,
    (∑ i ∈ s, v i * (f (l i) * f (r i)) * tr n (θ i)) ≤
      fee f * ((n:ℝ)+1)^3

variable (fee : (κ → ℝ) → ℝ)

def bill {N : ℕ} (A : Finset (Fin N)) (w : FlipHarm.Walsh.Space N) :=
  fee (fun k => FlipHarm.Walsh.factor (clip (u k)) A w)

def billMean {N : ℕ} (A : Finset (Fin N)) :=
  (∫ w, bill u fee A w ∂FlipHarm.Walsh.gaussian N) / (Fintype.card (FlipHarm.Walsh.Cube N):ℝ)^2

theorem general_spec (q : GeneralQuadratic s v θ l r fee)
    {N : ℕ} (A : Finset (Fin N)) (odd : Odd A.card)
    (hi : Integrable (bill u fee A) (FlipHarm.Walsh.gaussian N)) :
    (∑ i ∈ s, v i * FlipHarm.Walsh.spec (clip (u (l i))) (clip (u (r i))) A * (cos (θ i))^A.card) ≤
      billMean u fee A * (1+3*(A.card:ℝ)) := by
  let f (k : κ) := FlipHarm.Walsh.factor (clip (u k)) A
  let den := (Fintype.card (FlipHarm.Walsh.Cube N):ℝ)^2
  have int (x y : κ) : Integrable (fun w => f x w * f y w) (FlipHarm.Walsh.gaussian N) :=
    FlipHarm.Walsh.factor_int (FlipHarm.Walsh.clip_test _) (FlipHarm.Walsh.clip_test _) A
  have h : (∫ w, ∑ i ∈ s, (v i * (f (l i) w * f (r i) w)) * (cos (θ i))^A.card
      ∂FlipHarm.Walsh.gaussian N) ≤ (∫ w, bill u fee A w * (1+3*(A.card:ℝ)) ∂FlipHarm.Walsh.gaussian N) := by
    apply integral_mono
      (integrable_finsetSum _ fun i _ => ((int (l i) (r i)).const_mul _).mul_const _)
      (hi.mul_const _)
    intro w
    exact odd_power s (fun i => v i * (f (l i) w * f (r i) w)) θ
      (fun n hn => q n hn (fun k => f k w)) A.card odd
  rw [integral_finsetSum _ (fun i _ => ((int (l i) (r i)).const_mul _).mul_const _),
    integral_mul_const] at h
  simp_rw [integral_mul_const,integral_const_mul] at h
  have hd := div_le_div_of_nonneg_right h (show 0 ≤ den from sq_nonneg _)
  refine le_trans (le_of_eq ?_) (hd.trans_eq ?_)
  · rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold FlipHarm.Walsh.spec f den
    ring
  · unfold billMean den
    ring

theorem general_kernel (q : GeneralQuadratic s v θ l r fee)
    (hi : ∀ N : ℕ, 0 < N → ∀ A : Finset (Fin N), Integrable (bill u fee A) (FlipHarm.Walsh.gaussian N))
    (hnn : ∀ f, 0 ≤ fee f) {K : ℝ}
    (hb : ∀ N : ℕ, 0 < N →
      (∑ A : Finset (Fin N), (A.card:ℝ) * billMean u fee A) ≤ K) :
    (∑ i ∈ s, v i * FlipHarm.Walsh.kernel (clip (u (l i))) (clip (u (r i))) (cos (θ i))) ≤
      4*K := by
  have h := tendsto_finsetSum s fun i _ =>
    (FlipHarm.Walsh.approx_tendsto (FlipHarm.Walsh.clip_test (u (l i))) (FlipHarm.Walsh.clip_test (u (r i)))
      (abs_cos_le_one (θ i))).const_mul (v i)
  apply le_of_tendsto h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  unfold FlipHarm.Walsh.approx FlipHarm.Walsh.poly
  simp_rw [mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb N hn) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun A _ => ?_
  have hA : 0 ≤ billMean u fee A :=
    div_nonneg (integral_nonneg fun _ => hnn _) (sq_nonneg _)
  rcases Nat.even_or_odd A.card with he | ho
  · have hz (x y : κ) : FlipHarm.Walsh.spec (clip (u x)) (clip (u y)) A = 0 := FlipHarm.Walsh.spec_even _ _ _ he
    simp only [hz,mul_zero,sum_const_zero]
    positivity
  · refine (le_of_eq ?_).trans ((general_spec s v θ l r u fee q A ho (hi N hn A)).trans ?_)
    · exact sum_congr rfl fun i _ => by ring
    · have hp : 1 ≤ (A.card:ℝ) := by exact_mod_cast (show 1 ≤ A.card from ho.pos)
      linarith only [mul_le_mul_of_nonneg_right hp hA]

end FlipHarm.Conductor.Tensor
end
