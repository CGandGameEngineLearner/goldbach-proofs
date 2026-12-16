module

public import EHP.MobiusPairChordMean

@[expose] public section
noncomputable section
open Complex Finset MeasureTheory
open scoped ENNReal BigOperators

namespace EHP
namespace SepticChord

/-- Integer coefficients in ascending order. -/
private def eval (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::as => a+t*eval t as

private def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a::as,b::bs => (a+b)::add as bs

private def scale (q : ℤ) (p : List ℤ) : List ℤ := p.map (q*·)

private def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::as, b => add (scale a b) (0::mul as b)

private theorem eval_add (t : ℝ) (p q : List ℤ) :
    eval t (add p q)=eval t p+eval t q := by
  induction p generalizing q with
  | nil => simp [eval,add]
  | cons a p ih =>
    cases q with
    | nil => simp [add,eval]
    | cons b q => simp only [add,eval,Int.cast_add,ih]; ring

private theorem eval_scale (t : ℝ) (a : ℤ) (p : List ℤ) :
    eval t (scale a p)=a*eval t p := by
  induction p with
  | nil => simp [eval,scale]
  | cons b p ih =>
    change (↑(a*b):ℝ)+t*eval t (scale a p)=a*(b+t*eval t p)
    rw [Int.cast_mul,ih]
    ring

private theorem eval_mul (t : ℝ) (p q : List ℤ) :
    eval t (mul p q)=eval t p*eval t q := by
  induction p with
  | nil => simp [eval,mul]
  | cons a p ih =>
    rw [mul,eval_add,eval_scale,eval,eval,ih]
    push_cast
    ring

private theorem eval_nonneg (t : ℝ) (ht : 0≤t) (p : List ℤ)
    (h : p.all (fun a => decide (0≤a))=true) : 0≤eval t p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have ha : (0:ℝ) ≤ a := by exact_mod_cast h.1
    exact add_nonneg ha (mul_nonneg ht (ih h.2))

private structure State where
  prev : List ℤ
  curr : List ℤ
  margin : List ℤ

/-- The first two fields give consecutive Taylor coefficients after
clearing the denominators. The last field keeps the partial sum of
their squares minus the proposed lower bound, on the same scale. -/
private def state : ℕ → State
  | 0 => ⟨[1],[103,126],[-57]⟩
  | k+1 =>
    let s := state k
    let i : ℤ := k
    ⟨s.curr,
      add (scale (14*(i+1)+1) (mul [103,126] s.curr))
        (scale (-280000*(i+1)*(7*i+1)) (mul [1,2,1] s.prev)),
      add (scale ((1400*(i+1))^2) (mul [1,2,1] s.margin))
        (scale 5000 (mul s.curr s.curr))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem positive_coefficients :
    (state 16).margin.all (fun a => decide (0≤a))=true := by decide +kernel

private def weight (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 1400*((k:ℝ)+1)*(1+t)*weight t k

private theorem weight_pos (t : ℝ) (ht : 0≤t) (k : ℕ) : 0<weight t k := by
  induction k with
  | zero => simp [weight]
  | succ k ih => rw [weight]; positivity

private theorem state_spec (t C : ℝ) (hC : 103+126*t=200*C*(1+t)) (k : ℕ) :
    let g := chordTaylorCoefficient (1/7) C
    eval t (state k).prev=weight t k*g k ∧
    eval t (state k).curr=weight t (k+1)*g (k+1) ∧
    eval t (state k).margin=(weight t k)^2*
      (5000*(∑ j∈range (k+1), g j^2)-5057) := by
  let g := chordTaylorCoefficient (1/7) C
  induction k with
  | zero =>
    simp only [state,eval,weight,chordTaylorCoefficient,Finset.sum_range_succ,
      Finset.sum_range_zero,Nat.cast_zero,zero_add,Int.cast_ofNat,one_mul,
      mul_zero,add_zero,one_pow]
    constructor
    · norm_num
    constructor
    · linear_combination hC
    · norm_num
  | succ k ih =>
    obtain ⟨h₀,h₁,hm⟩ := ih
    refine ⟨h₁,?_,?_⟩
    · change eval t (add _ _) = weight t (k+2)*g (k+2)
      rw [eval_add,eval_scale,eval_scale,eval_mul,eval_mul,h₀,h₁]
      simp only [eval,Int.cast_one,Int.cast_ofNat,mul_zero,add_zero,
        Int.cast_mul,Int.cast_add,Int.cast_neg,Int.cast_natCast,mul_one]
      rw [show (103:ℝ)+t*126=200*C*(1+t) by linarith only [hC]]
      change _ = weight t (k+2)*chordTaylorCoefficient (1/7) C (k+2)
      rw [chordTaylorCoefficient]
      have hn : (k:ℝ)+2≠0 := by positivity
      simp only [weight,Nat.cast_succ]
      field_simp [hn]
      ring
    · change eval t (add _ _) = (weight t (k+1))^2*(5000*(∑ j∈range (k+2),g j^2)-5057)
      rw [Finset.sum_range_succ (f:=fun j => g j^2) (k+1),
        eval_add,eval_scale,eval_scale,eval_mul,eval_mul,hm,h₁]
      simp only [eval,Int.cast_one,Int.cast_ofNat,Int.cast_pow,Int.cast_add,Int.cast_mul,
        Int.cast_natCast,mul_zero,add_zero,mul_one,weight,g]
      ring

/-- All 33 integer coefficients of the transformed degree-32 polynomial
are nonnegative. Hence the same certificate applies to the entire interval. -/
theorem sum_squares_lower {C : ℝ} (hlo : 103/200≤C) (hhi : C<63/100) :
    5057/5000 ≤ ∑ k∈range 17, chordTaylorCoefficient (1/7) C k ^ 2 := by
  let t := (200*C-103)/(126-200*C)
  have hden : 0<126-200*C := by linarith only [hhi]
  have ht : 0≤t := div_nonneg (by linarith only [hlo]) hden.le
  have hC : 103+126*t=200*C*(1+t) := by dsimp only [t]; field_simp; ring
  have h := eval_nonneg t ht (state 16).margin positive_coefficients
  rw [(state_spec t C hC 16).2.2] at h
  have H := nonneg_of_mul_nonneg_right h (sq_pos_of_pos (weight_pos t ht 16))
  linarith only [H]

end SepticChord

/-- A diameter pair in this interval has a strict improvement over the
first-coefficient estimate throughout the interval. -/
theorem septic_chord_mean_lower (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hlo : 7/9≤‖a-b‖/2) (hhi : ‖a-b‖/2≤6/7) :
    ENNReal.ofReal (5057/5000) ≤ ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b (1/7) z)
      ∂unitCircleProbability := by
  have hp := parallelogram_law_with_norm ℝ a b
  rw [ha,hb] at hp
  have hlow : 103/200 ≤ ‖a+b‖/2 := by
    by_contra! h
    have h₀ := sq_lt_sq' (by linarith only [norm_nonneg (a+b)] : -(103/200:ℝ)<‖a+b‖/2) h
    have h₁ := pow_le_pow_left₀ (by positivity : 0≤‖a-b‖/2) hhi 2
    nlinarith only [hp,h₀,h₁]
  have hhigh : ‖a+b‖/2 < 63/100 := by
    by_contra! h
    have h₀ := pow_le_pow_left₀ (by norm_num : 0≤(63/100:ℝ)) h 2
    have h₁ := pow_le_pow_left₀ (by norm_num : 0≤(7/9:ℝ)) hlo 2
    nlinarith only [hp,h₀,h₁]
  exact (ENNReal.ofReal_le_ofReal (SepticChord.sum_squares_lower hlow hhigh)).trans
    (mobius_pair_chord_taylor_lower a b ha hb (1/7) (by norm_num) 17 (by linarith only [hlow]))

end EHP
