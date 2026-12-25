import Mathlib

open Finset Real

namespace BinomialEnvelope

/-- A discrete flux certificate. The recurrence controls a cumulative centered
moment. A second telescoping identity then bounds each cumulative sum by σ. -/
lemma flux {m : ℕ} {b D : ℕ → ℝ} {u q σ : ℝ}
    (nonneg : ∀ i, 0 ≤ b i) (mass : ∑ i ∈ range m, b i = 1)
    (left : D 0 = 0) (right : D m = 0)
    (step : ∀ i < m, D (i+1) - D i = (u - i)*b i)
    (drift : ∀ i < m, D (i+1) = (σ^2 + q*(u-i))*b i)
    (pos : 0 < σ) (t : ℕ) (ht : t ≤ m) : D t ≤ σ := by
  let d (i : ℕ) := u - i
  have zero : ∑ i ∈ range m, d i * b i = 0 := by
    rw [sum_congr (s₂ := range m) rfl
      (g := fun i => D (i+1)-D i) (fun i hi => (step i (mem_range.mp hi)).symm),
      sum_range_sub,right,left,sub_zero]
  let F i := d i * D i
  have energy : ∑ i ∈ range m, (d i ^ 2 + σ^2)*b i = 2*σ^2 := by
    have point (i : ℕ) (hi : i < m) :
        (d i ^ 2 + σ^2)*b i = (F (i+1)-F i) + (2*σ^2*b i + q*(d i*b i)) := by
      have e : d (i+1) = d i - 1 := by simp [d]; ring
      have a : D (i+1)-D i = d i * b i := step i hi
      have c : D (i+1) = (σ^2+q*d i)*b i := drift i hi
      unfold F
      rw [e]
      linear_combination -(d i)*a + c
    rw [sum_congr rfl (fun i hi => point i (mem_range.mp hi)),sum_add_distrib,sum_range_sub,
        sum_add_distrib,← mul_sum,← mul_sum,zero,mass]
    simp [F,left,right]
  have part : 2*σ*D t ≤ 2*σ^2 := calc
    _ = ∑ i ∈ range t, 2*σ*(D (i+1)-D i) := by rw [← mul_sum,sum_range_sub,left,sub_zero]
    _ ≤ ∑ i ∈ range t, (d i ^ 2 + σ^2)*b i := by
      apply sum_le_sum
      intro i hi
      rw [step i ((mem_range.mp hi).trans_le ht),← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (nonneg _)
      dsimp [d]
      nlinarith [sq_nonneg (u-i-σ)]
    _ ≤ ∑ i ∈ range m, (d i ^ 2 + σ^2)*b i :=
      sum_le_sum_of_subset_of_nonneg (range_mono ht)
        (fun i _ _ => mul_nonneg (by positivity) (nonneg i))
    _ = _ := energy
  apply le_of_mul_le_mul_left _ (show 0 < 2*σ by positivity)
  linarith only [part]

/-- Uniform anti-concentration for every parameter without factorial bounds.
The point mass times its standard deviation is at most one. -/
lemma atom {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (one : p+q = 1)
    {k : ℕ} (hk : 0 < k) (s : ℕ) :
    p^s*q^(k-s)*(k.choose s : ℝ)*√(k*p*q) ≤ 1 := by
  let b (i : ℕ) := p^i*q^(k-i)*(k.choose i : ℝ)
  let D (i : ℕ) := q*i*b i
  let σ := √(k*p*q)
  have pos : 0 < σ := by unfold σ; positivity
  have sq : σ^2 = k*p*q := Real.sq_sqrt (by positivity)
  have mass : ∑ i ∈ range (k+1), b i = 1 := by
    unfold b
    rw [← add_pow,one,one_pow]
  have nn (i : ℕ) : 0 ≤ b i := by unfold b; positivity
  have recu (i : ℕ) (hi : i < k+1) : D (i+1) = p*(k-(i:ℝ))*b i := by
    unfold D b
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|ht
    · simp
    have e : (k.choose (i+1) : ℝ) * (↑i+1) = (k.choose i:ℝ) * (k-i:ℝ) := by
      have c := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq k i)
      push_cast [Nat.cast_sub ht.le] at c
      exact c
    have eq : q^(k-i) = q^(k-(i+1))*q := by
      conv_lhs => rw [show k-i = k-(i+1)+1 by omega,pow_succ]
    rw [pow_succ,eq,Nat.cast_add,Nat.cast_one]
    linear_combination q*p*p^i*q^(k-(i+1))*e
  have step (i : ℕ) (hi : i < k+1) : D (i+1)-D i = (k*p-i)*b i := by
    rw [recu i hi]
    unfold D
    linear_combination -(i:ℝ)*b i*one
  have drift (i : ℕ) (hi : i < k+1) : D (i+1) = (σ^2+p*(k*p-i))*b i := by
    rw [recu i hi,sq]
    linear_combination -(k:ℝ)*p*b i*one
  have ends : D (k+1) = 0 := by simp [D,b]
  have bound := flux nn mass (by simp [D]) ends step drift pos
  by_cases hs : s ≤ k
  · have h : k*p*q*b s ≤ σ := calc
      _ = p*D s + q*D (s+1) := by rw [recu s (by omega)]; unfold D; ring
      _ ≤ p*σ + q*σ := add_le_add
        (mul_le_mul_of_nonneg_left (bound s (by omega)) hp.le)
        (mul_le_mul_of_nonneg_left (bound (s+1) (by omega)) hq.le)
      _ = _ := by rw [← add_mul,one,one_mul]
    change b s * σ ≤ 1
    apply le_of_mul_le_mul_right _ pos
    rw [one_mul,mul_assoc,← pow_two,sq]
    linarith only [h]
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hs)]

/-- Reweight the atom bound by a geometric profile. -/
lemma tilt {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (one : p+q = 1)
    (pq : 1 ≤ 9*p*q) {k : ℕ} (hk : 0 < k) (s : ℕ) :
    (k.choose s:ℝ) * √k ≤ 3 * ((q/p)^s / q^k) := by
  by_cases hs : s ≤ k
  · have fac : (√(k:ℝ)) ≤ 3*√(k*p*q) := by
      rw [sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,sq_sqrt (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left pq (Nat.cast_nonneg (α := ℝ) k)]
    have e : (k:ℕ) = s+(k-s) := (Nat.add_sub_of_le hs).symm
    have ht : (q/p)^s / q^k = (p^s*q^(k-s))⁻¹ := by
      rw [div_pow,show (q:ℝ)^k = q^s*q^(k-s) from by rw [← pow_add,← e]]
      field_simp
    rw [ht, ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (k.choose s:ℝ)*(3*√(k*p*q))*(p^s*q^(k-s)) := by gcongr
      _ = 3*(p^s*q^(k-s)*(k.choose s:ℝ)*√(k*p*q)) := by ring
      _ ≤ 3 := by linarith only [atom hp hq one hk s]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hs),Nat.cast_zero,zero_mul]
    positivity

private lemma balance {p : ℝ} (hlo : 3/5 < p) (hhi : p < 5/8)
    (ent : binEntropy p = p*log 3) (k : ℕ) (hk : 0 < k)
    (W : ℝ)
    (hw : W = 2^(p*log 3/log 2*k) * (k:ℝ)^(-(log 3/(2*(log 3-(log (1-p)-log p))))))
    (a : ℕ) (cut : W ≤ 3^a) :
    ((1-p)/p)^a / (1-p)^k ≤ √(k:ℝ) * W := by
  have hp : 0 < p := by linarith
  have hq : 0 < 1-p := by linarith
  have wp : 0 < W := by rw [hw]; positivity
  have lt : log (1-p)-log p < 0 := sub_neg.mpr (log_lt_log hq (by linarith))
  have l3 := log_pos (show (1:ℝ) < 3 by norm_num)
  have l2 := log_pos (show (1:ℝ) < 2 by norm_num)
  let D := log 3 - (log (1-p)-log p)
  have dp : 0 < D := by unfold D; linarith
  have e : D*log W = -(k:ℝ)*log (1-p)*log 3 - log 3*log k/2 := by
    rw [binEntropy,log_inv,log_inv] at ent
    have ee : D*p = -log (1-p) := by unfold D; linarith only [ent]
    rw [hw,log_mul (by positivity) (by positivity),log_rpow (by norm_num),log_rpow (by positivity)]
    change D*(p*log 3/log 2*k*log 2 + -(log 3/(2*D))*log k) = _
    field_simp
    linear_combination 2*(k:ℝ)*ee
  have cl := (log_le_log wp cut)
  rw [log_pow] at cl
  rw [← log_le_log_iff (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_pow,log_div hq.ne' hp.ne',log_pow,log_mul (by positivity) wp.ne',log_sqrt (by positivity)]
  have aux := mul_le_mul_of_nonpos_right cl lt.le
  apply le_of_mul_le_mul_left _ l3
  unfold D at e
  linarith only [e,aux]

/-- Join a growing geometric cap to a decaying envelope at its first crossing. -/
lemma join (f : ℕ → ℝ) (W : ℝ) (w : 0 < W)
    (pos : ∀ s, 0 ≤ f s) (lo : ∀ s, f s ≤ 2*3^s)
    (hi : ∀ a : ℕ, W ≤ 3^a → ∀ i : ℕ, f (a+i) ≤ 3*W*(2/3)^i)
    (n : ℕ) : ∑ i ∈ range n, f i ≤ 12*W := by
  have ex : ∃ a : ℕ, W ≤ 3^a := by
    obtain ⟨a,h⟩ := pow_unbounded_of_one_lt W (by norm_num : (1:ℝ) < 3)
    exact ⟨a,h.le⟩
  let a := Nat.find ex
  have initialBound (b : ℕ) : ∑ i ∈ range b, f i ≤ (3:ℝ)^b - 1 := by
    induction b with
    | zero => simp
    | succ b ih => rw [sum_range_succ,pow_succ]; linarith [lo b]
  have first : ∑ i ∈ range a, f i ≤ 3*W := by
    cases h : a with
    | zero => simp; positivity
    | succ b =>
      have hb : b < Nat.find ex := by change b < a; omega
      have e := not_le.mp (Nat.find_min ex hb)
      apply (initialBound _).trans
      rw [pow_succ]
      linarith
  have tail (b : ℕ) : ∑ i ∈ range b, f (a+i) ≤ 9*W*(1-(2/3)^b) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ,pow_succ]
      linarith only [ih,hi a (Nat.find_spec ex) b]
  calc
    _ ≤ ∑ i ∈ range (a+n), f i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => pos i)
    _ ≤ _ := by
      rw [sum_range_add]
      linarith only [first,tail n,show 0 ≤ W*(2/3)^n by positivity]

end BinomialEnvelope

open BinomialEnvelope

theorem Conjectures.Collatz.EscapeLargeLayers : (by
  classical
  exact (let S : ℕ → ℕ := fun k => ∑ s ∈ Finset.range (k + 1), min (k.choose s) (2 * 3 ^ s); ∀ α : ℝ, (3 / 5 < α ∧ α < 5 / 8 ∧ Real.binEntropy α = α * Real.log 3) → let β : ℝ := α * Real.log 3 / Real.log 2; let γ : ℝ := Real.log 3 / (2 * (Real.log 3 - (Real.log (1 - α) - Real.log α))); ∀ k : ℕ, 64 ≤ k → (S k : ℝ) ≤ 20 * (2 : ℝ) ^ (β * (k : ℝ)) * (k : ℝ) ^ (-γ))) := by
  intro S p h β γ k hk
  obtain ⟨lo,hi,ent⟩ := h
  have hp : 0 < p := by linarith
  have hq : 0 < 1-p := by linarith
  have pq : 1 ≤ 9*p*(1-p) := by nlinarith
  have kp : 0 < k := by omega
  let W := (2:ℝ)^(β*k) * (k:ℝ)^(-γ)
  have hw : 0 < W := by unfold W; positivity
  let f (s : ℕ) := min (k.choose s:ℝ) (2*3^s)
  have high (a : ℕ) (cut : W ≤ 3^a) (i : ℕ) : f (a+i) ≤ 3*W*(2/3)^i := by
    have cap := balance lo hi ent k kp W rfl a cut
    have rate : (1-p)/p ≤ 2/3 := (div_le_iff₀ hp).mpr (by linarith)
    apply le_trans (min_le_left _ _)
    apply le_of_mul_le_mul_right _ (show 0 < √(k:ℝ) by positivity)
    apply (tilt hp hq (by ring) pq kp (a+i)).trans
    rw [pow_add,mul_div_right_comm]
    calc
      _ ≤ 3*(√(k:ℝ)*W*(2/3)^i) := by gcongr
      _ = _ := by ring
  have small := BinomialEnvelope.join f W hw (fun s => by unfold f; positivity)
    (fun s => min_le_right _ _) high (k+1)
  have eq : (S k:ℝ) = ∑ i ∈ range (k+1), f i := by
    simp [S,f,Nat.cast_sum,Nat.cast_min]
  rw [eq,mul_assoc]
  exact small.trans (mul_le_mul_of_nonneg_right (by norm_num) hw.le)
