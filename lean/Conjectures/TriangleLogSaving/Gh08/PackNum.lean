import Conjectures.TriangleLogSaving.Gh08.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AreaH

open scoped Topology

private theorem leLog {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a ≤ b ↔ Real.log a ≤ Real.log b := by
  rw [Real.log_le_log_iff (by positivity) (by positivity)]
  norm_cast

private theorem ltLog {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a < b ↔ Real.log a < Real.log b := by
  rw [Real.log_lt_log_iff (by positivity) (by positivity)]
  norm_cast

private theorem boundsLog {x n : ℕ} (hx : 100 ≤ x) (h : x ≤ n) (h' : n < 2*x) :
    0 < Real.log x ∧ Real.log x ≤ Real.log n ∧
    Real.log n < Real.log 2 + Real.log x ∧ Real.log 8 = 3*Real.log 2 ∧
    Real.log 4 = 2*Real.log 2 ∧ 0 < Real.log 2 := by
  have hx' : (0:ℝ) < x := by exact_mod_cast show 0 < x by omega
  refine ⟨Real.log_pos (by exact_mod_cast show 1 < x by omega),
    (leLog (by omega) (by omega)).mp h, ?_, ?_, ?_, Real.log_pos (by norm_num)⟩
  · have hn := (ltLog (by omega) (by omega)).mp h'
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hx'.ne'] at hn
    exact hn
  · rw [← show (2:ℝ)^3 = 8 by norm_num, Real.log_pow]; norm_num
  · rw [← show (2:ℝ)^2 = 4 by norm_num, Real.log_pow]; norm_num

theorem tightP {x n p u : ℕ} (hi : Bool) (hx : 100 ≤ x) (h : x ≤ n)
    (h' : n < 2*x) (hl : n ≤ 4*(p*u))
    (hp : p ∈ layer x (leftE hi + margin x) (rightE hi - margin x)) :
    2 < p ∧ n < p^3 ∧ p ≤ u ∧ (if hi then n^2 < p^5 else p^5 ≤ n^2) := by
  obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
  have hp0 := (mem_filter.mp hp).2.pos
  obtain ⟨hx0,hxn,h2,h8,h4,ht⟩ := boundsLog hx h h'
  have hn : 0 < n := by omega
  unfold lv margin at ha hb
  rw [lt_div_iff₀ hx0,add_mul,div_mul_cancel₀ _ hx0.ne'] at ha
  rw [div_le_iff₀ hx0,sub_mul,div_mul_cancel₀ _ hx0.ne'] at hb
  have hpa : 2 < p := by
    rw [ltLog (by decide) hp0,Nat.cast_ofNat]
    cases hi <;> norm_num [leftE] at ha <;> linarith
  have hpb : n < p^3 := by
    rw [ltLog hn (by positivity),Nat.cast_pow,Real.log_pow]
    cases hi <;> norm_num [leftE] at ha ⊢ <;> linarith
  have hpc : 4*p^2 ≤ n := by
    rw [leLog (by positivity) hn,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    cases hi <;> norm_num [rightE] at hb ⊢ <;> linarith
  have hpd : p ≤ u := by
    by_contra! hu
    nlinarith
  refine ⟨hpa,hpb,hpd,?_⟩
  cases hi
  · change p^5 ≤ n^2
    rw [leLog (by positivity) (by positivity), Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
    norm_num [rightE] at hb ⊢
    linarith
  · change n^2 < p^5
    rw [ltLog (by positivity) (by positivity), Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
    norm_num [leftE] at ha ⊢
    linarith

theorem wideP {x n p : ℕ} (hi : Bool) (hx : 100 ≤ x) (h : x ≤ n) (h' : n < 2*x)
    (hp : p ∈ pool x) (ha : n < p^3) (hb : p^2 ≤ n)
    (hc : if hi then n^2 < p^5 else p^5 ≤ n^2) :
    p ∈ layer x (leftE hi + -margin x) (rightE hi - -margin x) := by
  have hp0 := (mem_filter.mp hp).2.pos
  obtain ⟨hx0,hxn,h2,h8,h4,ht⟩ := boundsLog hx h h'
  have hn : 0 < n := by omega
  rw [ltLog hn (by positivity),Nat.cast_pow,Real.log_pow] at ha
  rw [leLog (by positivity) hn,Nat.cast_pow,Real.log_pow] at hb
  norm_num at ha hb
  refine mem_filter.mpr ⟨hp,?_⟩
  unfold lv margin
  rw [lt_div_iff₀ hx0,add_mul,neg_mul,div_mul_cancel₀ _ hx0.ne',
    div_le_iff₀ hx0,sub_mul,neg_mul,div_mul_cancel₀ _ hx0.ne']
  cases hi
  · change p^5 ≤ n^2 at hc
    rw [leLog (by positivity) (by positivity),Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hc
    norm_num [leftE,rightE] at hc ⊢
    constructor <;> linarith
  · change n^2 < p^5 at hc
    rw [ltLog (by positivity) (by positivity),Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hc
    norm_num [leftE,rightE] at hc ⊢
    constructor <;> linarith

theorem tightR {x n p r v : ℕ} (hx : 100 ≤ x) (h : x ≤ n) (h' : n < 2*x)
    (hp : 0 < p) (hl : n ≤ 4*(p*(r*v))) (hr : r ∈ splitP x p (margin x)) :
    2 < r ∧ n < r^4 ∧ r ≤ v := by
  obtain ⟨hr,ha,hb⟩ := mem_filter.mp hr
  have hr0 := (mem_filter.mp hr).2.pos
  obtain ⟨hx0,hxn,h2,h8,h4,ht⟩ := boundsLog hx h h'
  have hn : 0 < n := by omega
  unfold lv margin at ha hb
  rw [lt_div_iff₀ hx0,add_mul,div_mul_cancel₀ _ hx0.ne'] at ha
  rw [div_le_iff₀ hx0,sub_mul,div_mul_cancel₀ _ hx0.ne',
    div_mul_eq_mul_div,sub_mul,div_mul_cancel₀ _ hx0.ne'] at hb
  have hh : 4*(p*r^2) ≤ n := by
    rw [leLog (by positivity) hn,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
    linarith
  refine ⟨?_,?_,?_⟩
  · rw [ltLog (by decide) hr0,Nat.cast_ofNat]
    linarith
  · rw [ltLog hn (by positivity),Nat.cast_pow,Real.log_pow]
    norm_num
    linarith
  · by_contra! hrv
    have hv := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hrv hr0) hp
    rw [sq] at hh
    omega

theorem wideR {x n p r : ℕ} (hx : 100 ≤ x) (h : x ≤ n) (h' : n < 2*x) (hp : 0 < p)
    (hr : r ∈ pool x) (ha : n < r^4) (hb : p*r^2 ≤ n) :
    r ∈ splitP x p (-margin x) := by
  have hr0 := (mem_filter.mp hr).2.pos
  obtain ⟨hx0,hxn,h2,h8,h4,ht⟩ := boundsLog hx h h'
  have hn : 0 < n := by omega
  rw [ltLog hn (by positivity),Nat.cast_pow,Real.log_pow] at ha
  rw [leLog (by positivity) hn,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity)
    (by positivity),Real.log_pow] at hb
  norm_num at ha hb
  refine mem_filter.mpr ⟨hr,?_⟩
  unfold lv margin
  rw [lt_div_iff₀ hx0,add_mul,neg_mul,div_mul_cancel₀ _ hx0.ne',
    div_le_iff₀ hx0,sub_mul,neg_mul,div_mul_cancel₀ _ hx0.ne',
    div_mul_eq_mul_div _ 2,sub_mul,div_mul_cancel₀ _ hx0.ne']
  constructor <;> linarith

end AreaH
