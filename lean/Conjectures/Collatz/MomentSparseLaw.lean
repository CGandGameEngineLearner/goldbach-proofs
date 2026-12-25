import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Esythium via Dot internal Astra. Construction follows the official proposal brief;
   no community or private theorem dependencies. Independent formalization. -/

namespace SparseLaw
open Finset
noncomputable section

theorem sum_triples {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ k ∈ range (3*n), f k = ∑ j ∈ range n, (f (3*j) + f (3*j+1) + f (3*j+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp [sum_range_succ]

theorem sum_rot {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ j ∈ range n, f ((j+1) % n) = ∑ j ∈ range n, f j := by
  obtain _ | n := n
  · simp
  rw [sum_range_succ]
  have h : ∑ j ∈ range n, f ((j+1) % (n+1)) = ∑ j ∈ range n, f (j+1) := by
    apply sum_congr rfl
    intro j hj
    rw [Nat.mod_eq_of_lt (by have := mem_range.mp hj; omega)]
  rw [h, Nat.mod_self, sum_range_succ']

def grow (b : Bool) (n : ℕ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k % 3 = 0 then v (k/3) else
  if b then (if k % 3=1 then v (k/3) else v ((k/3+1) % n)) / 2 else 0

theorem grow0 (b : Bool) (n : ℕ) (v : ℕ → ℝ) (j : ℕ) :
    grow b n v (3*j) = v j := by
  have he : 3*j % 3 = 0 := by omega
  have hd : 3*j/3 = j := by omega
  simp [grow, he, hd]

theorem grow1 (b : Bool) (n : ℕ) (v : ℕ → ℝ) (j : ℕ) :
    grow b n v (3*j+1) = if b then v j/2 else 0 := by
  have he : (3*j+1) % 3 = 1 := by omega
  have hd : (3*j+1)/3 = j := by omega
  simp [grow, he, hd]

theorem grow2 (b : Bool) (n : ℕ) (v : ℕ → ℝ) (j : ℕ) :
    grow b n v (3*j+2) = if b then v ((j+1) % n)/2 else 0 := by
  have he : (3*j+2) % 3 = 2 := by omega
  have hd : (3*j+2)/3 = j := by omega
  simp [grow, he, hd]

def layer : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | h+1 => grow (decide (Nat.sqrt h < Nat.sqrt (h+1))) (3^h) (layer h)

theorem sqrt_dichotomy (h : ℕ) : Nat.sqrt (h+1) = Nat.sqrt h ∨
    Nat.sqrt (h+1) = Nat.sqrt h + 1 := by
  have h1 := Nat.sqrt_succ_le_succ_sqrt h
  have h2 := Nat.sqrt_le_sqrt (Nat.le_succ h)
  change (h.succ).sqrt = h.sqrt ∨ (h.succ).sqrt = h.sqrt + 1
  omega

def total (n : ℕ) (v : ℕ → ℝ) (w : ℝ → ℕ) : ℕ := ∑ k ∈ range n, w (v k)

theorem total_grow (b : Bool) (n : ℕ) (v : ℕ → ℝ) (w : ℝ → ℕ) (hw : w 0 = 0) :
    total (3*n) (grow b n v) w =
    total n v w + (if b then 2 * total n v (fun t => w (t/2)) else 0) := by
  unfold total
  rw [sum_triples]
  simp only [grow0,grow1,grow2]
  cases b
  · simp [hw]
  · simp only [↓reduceIte, sum_add_distrib]
    rw [sum_rot (fun j => w (v j/2)) n]
    omega

theorem layer_bounds (h k : ℕ) (hk : k < 3^h) : 0 ≤ layer h k ∧ layer h k ≤ 1 ∧
    (layer h k = 1 ↔ k = 0) := by
  induction h generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    simp [layer, hk0]
  | succ h ih =>
    let n := 3^h
    have hn : 0 < n := Nat.pow_pos (by decide)
    have hk' : k < 3*n := by simpa [n,pow_succ,Nat.mul_comm] using hk
    have hq : k/3 < n := by omega
    have ha := ih (k/3) hq
    have hb := ih ((k/3+1) % n) (Nat.mod_lt _ hn)
    change 0 ≤ grow _ n _ k ∧ grow _ n _ k ≤ 1 ∧ (grow _ n _ k = 1 ↔ k = 0)
    by_cases h0 : k % 3=0
    · simp only [grow, h0, ↓reduceIte]
      exact ⟨ha.1,ha.2.1,ha.2.2.trans (by omega)⟩
    · have hk0 : k ≠ 0 := by omega
      simp only [grow, h0, ↓reduceIte, hk0, iff_false]
      split
      · split <;> constructor <;> (first | constructor <;> linarith | linarith)
      · norm_num

def posW (x : ℝ) : ℕ := if 0 < x then 1 else 0
def halfW (x : ℝ) : ℕ := if 1/2 ≤ x then 1 else 0
def oneW (x : ℝ) : ℕ := if x = 1 then 1 else 0

theorem pos_half (x : ℝ) : posW (x/2) = posW x := by
  simp [posW, div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 2)]
theorem half_half (x : ℝ) (hx : x ≤ 1) : halfW (x/2) = oneW x := by
  have hm : (1:ℝ)/2 ≤ x/2 ↔ x = 1 := by constructor <;> intro h <;> linarith
  simp only [halfW,oneW,hm]

theorem layer_unique (h : ℕ) : total (3^h) (layer h) oneW = 1 := by
  unfold total
  calc
    _ = ∑ k ∈ range (3^h), if k=0 then 1 else 0 := by
      apply sum_congr rfl
      intro k hk
      simp [oneW,(layer_bounds h k (mem_range.mp hk)).2.2]
    _ = 1 := by simp

theorem layer_counts (h : ℕ) :
    total (3^h) (layer h) posW = 3 ^ Nat.sqrt h ∧
    total (3^h) (layer h) halfW = 1 + 2 * Nat.sqrt h := by
  induction h with
  | zero => norm_num [total,layer,posW,halfW]
  | succ h ih =>
    let b := decide (h.sqrt < (h+1).sqrt)
    have hp := total_grow b (3^h) (layer h) posW (by norm_num [posW])
    have hf := total_grow b (3^h) (layer h) halfW (by norm_num [halfW])
    have hh : total (3^h) (layer h) (fun t ↦ halfW (t / 2)) = 1 := by
      refine Eq.trans ?_ (layer_unique h)
      apply sum_congr rfl; intro k hk
      exact half_half _ (layer_bounds h k (mem_range.mp hk)).2.1
    simp only [pos_half] at hp
    rw [ih.1] at hp
    rw [hh,ih.2] at hf
    change total (3^(h+1)) (grow b (3^h) (layer h)) posW = _ ∧
      total (3^(h+1)) (grow b (3^h) (layer h)) halfW = _
    rw [pow_succ, Nat.mul_comm (3^h),hp,hf]
    rcases sqrt_dichotomy h with he | he
    · have hb : b=false := by simp [b,he]
      simp [hb,he]
    · have hb : b=true := by simp [b,he]
      simp only [hb, ↓reduceIte,he,pow_succ]
      omega

theorem layer_cards (h : ℕ) :
    ((range (3^h)).filter (fun k => 0 < layer h k)).card = 3^Nat.sqrt h ∧
    ((range (3^h)).filter (fun k => 1/2 ≤ layer h k)).card = 1+2*Nat.sqrt h := by
  simpa [total,posW,halfW] using layer_counts h


end
end SparseLaw

namespace SparseLaw
noncomputable section
open Finset
open scoped ComplexConjugate

def ph (n : ℕ) (z : ℤ) : ℂ := Complex.exp (2*(Real.pi : ℂ)*Complex.I*z/n)
lemma ph_add (n : ℕ) (a b : ℤ) : ph n (a+b) = ph n a * ph n b := by
  simp only [ph, Int.cast_add, ← Complex.exp_add]
  congr 1; ring
@[simp] lemma ph_zero (n : ℕ) : ph n 0 = 1 := by simp [ph]
lemma ph_neg (n : ℕ) (a : ℤ) : ph n (-a) = conj (ph n a) := by
  simp only [ph, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_intCast, map_natCast, Int.cast_neg]
  congr 1; ring
lemma ph_lift (n : ℕ) (hn : n ≠ 0) (a : ℤ) : ph (3*n) (3*a) = ph n a := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [ph, Int.cast_mul, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
  congr 1; field_simp
lemma ph_liftN (n : ℕ) (hn : n ≠ 0) (a : ℤ) : ph (3*n) (n*a) = ph 3 a := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [ph, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
  congr 1; field_simp
lemma ph_period (n : ℕ) (hn : n ≠ 0) (a : ℤ) : ph n (n*a) = 1 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [ph, ← Complex.exp_int_mul_two_pi_mul_I a]
  congr 1; push_cast; field_simp
lemma ph_norm (n : ℕ) (a : ℤ) : ‖ph n a‖ = 1 := by
  unfold ph
  rw [show 2*(Real.pi:ℂ)*Complex.I*(a:ℂ)/(n:ℂ) =
      ((2*Real.pi*(a:ℝ)/(n:ℝ) : ℝ) : ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
lemma re_nonneg (n : ℕ) (a : ℤ) : 0 ≤ 1 + (ph n a).re := by
  have h := Complex.abs_re_le_norm (ph n a)
  rw [ph_norm] at h
  have h' := (abs_le.mp h).1
  linarith

lemma ph_twiddle (k : ℤ) :
    ph 3 0 + ph 3 k + ph 3 (2*k) = if 3 ∣ k then 3 else 0 := by
  let t : ZMod 3 := (k : ZMod 3)
  have h (u : ZMod 3) : ∑ x : ZMod 3, ZMod.stdAddChar (u*x) =
      (if u=0 then (3:ℂ) else 0) := by
    split_ifs with hu
    · simp [hu, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 hu)
  have hr : t=0 ↔ 3 ∣ k := ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have hs := h t
  simp only [hr] at hs
  rw [← hs]
  change _ = ∑ x : Fin 3, ZMod.stdAddChar (N:=3) (t*(show ZMod 3 from x))
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [add_zero]
  change _ = ZMod.stdAddChar (N := 3) (t * 0) +
    (ZMod.stdAddChar (N := 3) (t * 1) + ZMod.stdAddChar (N := 3) (t * 2))
  rw [mul_zero, mul_one, AddChar.map_zero_eq_one]
  have ht2 : t*2 = ((2*k :ℤ):ZMod 3) := by dsimp [t]; push_cast; ring
  simp only [ht2,t,ZMod.stdAddChar_coe, ph, Nat.cast_ofNat, Int.cast_zero, mul_zero,
    zero_div, Complex.exp_zero]
  abel

end
end SparseLaw
noncomputable section
namespace SparseLaw
open Finset
open scoped ComplexConjugate

def uni (n : ℕ) (p : ℕ → ℝ) (x : ℕ) := p (x % n)/3
def step (b : Bool) (n : ℕ) (p : ℕ → ℝ) (x : ℕ) :=
  uni n p x * (if b then 1+(ph (3*n) x).re else 1)
def dft (n : ℕ) (p : ℕ → ℝ) (k : ℤ) : ℂ :=
  ∑ x ∈ range n, (p x : ℂ)*ph n (k*x)

theorem sum_blocks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ k ∈ range (3*n), f k = ∑ x ∈ range n, (f x + f (x+n) + f (x+2*n)) := by
  have ha : 3*n = (n+n)+n := by omega
  rw [ha,sum_range_add,sum_range_add,sum_add_distrib,sum_add_distrib]
  simp [add_comm, two_mul, add_assoc]

theorem shift_term (n : ℕ) (hn : n ≠ 0) (p : ℕ → ℝ) (k : ℤ) (x j : ℕ) (hx : x<n) :
    (uni n p (x+j*n):ℂ) * ph (3*n) (k*((x+j*n:ℕ):ℤ)) =
    ((p x:ℂ)/3*ph (3*n) (k*x))*ph 3 (k*j) := by
  have hr : (x+j*n) % n=x := by simp [Nat.mod_eq_of_lt hx]
  have eqi : k*((x+j*n:ℕ):ℤ)=k*x+n*(k*j) := by push_cast; ring
  rw [eqi,ph_add,ph_liftN n hn]
  simp [uni,hr,mul_assoc]

theorem dft_uni (n : ℕ) (hn : n ≠ 0) (p : ℕ → ℝ) (k : ℤ) :
    dft (3*n) (uni n p) k = if 3 ∣ k then dft n p (k/3) else 0 := by
  unfold dft
  rw [sum_blocks]
  have term (x : ℕ) (hx : x<n) :
      (uni n p x:ℂ)*ph (3*n) (k*x) +
        (uni n p (x+n):ℂ)*ph (3*n) (k*((x+n:ℕ):ℤ)) +
        (uni n p (x+2*n):ℂ)*ph (3*n) (k*((x+2*n:ℕ):ℤ)) =
      ((p x:ℂ)/3*ph (3*n) (k*x))*(if 3 ∣ k then 3 else 0) := by
    have h0 := shift_term n hn p k x 0 hx
    have h1 := shift_term n hn p k x 1 hx
    have h2 := shift_term n hn p k x 2 hx
    simp only [zero_mul,add_zero,Int.natCast_zero,mul_zero] at h0
    simp only [one_mul,Int.natCast_one,mul_one] at h1
    rw [h0,h1,h2,← mul_add,← mul_add,← ph_twiddle]
    ring_nf
  by_cases hk : 3 ∣ k
  · obtain ⟨q,rfl⟩ := hk
    simp only [dvd_mul_right,↓reduceIte,Int.mul_ediv_cancel_left _ (by decide : (3:ℤ)≠0)]
    apply sum_congr rfl
    intro x hx
    rw [term x (mem_range.mp hx)]
    simp only [dvd_mul_right,↓reduceIte]
    rw [show 3*q*(x:ℤ) = 3*(q*x) by ring, ph_lift n hn]
    ring
  · simp only [hk,↓reduceIte]
    apply sum_eq_zero; intro x hx
    rw [term x (mem_range.mp hx)]
    simp [hk]
theorem dft_shift (b : Bool) (n : ℕ) (p : ℕ → ℝ) (k : ℤ) :
    dft (3*n) (step b n p) k = dft (3*n) (uni n p) k +
      (if b then (dft (3*n) (uni n p) (k+1) + dft (3*n) (uni n p) (k-1))/2 else 0) := by
  cases b
  · simp [step,dft]
  · simp only [↓reduceIte,dft,step,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one]
    rw [←sum_add_distrib,sum_div,←sum_add_distrib]
    apply sum_congr rfl; intro x _
    rw [Complex.re_eq_add_conj, ← ph_neg]
    rw [show (k+1)*(x:ℤ)=k*x+x by ring, show (k-1)*(x:ℤ)=k*x+(-x) by ring,
      ph_add, ph_add]
    ring

theorem step_nonneg (b : Bool) (n : ℕ) (hn : 0<n) (p : ℕ → ℝ)
    (hp : ∀ x<n, 0 ≤ p x) (x : ℕ) : 0 ≤ step b n p x := by
  apply mul_nonneg
  · exact div_nonneg (hp _ (Nat.mod_lt _ hn)) (by norm_num)
  · cases b
    · norm_num
    · exact re_nonneg _ _

theorem project (b : Bool) (n : ℕ) (hn : n ≠ 0) (p : ℕ → ℝ) (x : ℕ) (hx : x<n) :
    (∑ j ∈ range 3, step b n p (x+j*n)) = p x := by
  have hterm (j : ℕ) : step b n p (x+j*n) =
      p x / 3 * (if b then 1+(ph (3*n) (x:ℤ) * ph 3 (j:ℤ)).re else 1) := by
    have hm : (x+j*n) % n=x := by simp [Nat.mod_eq_of_lt hx]
    unfold step uni
    rw [hm]
    norm_cast
    have ha : ((x+j*n :ℕ):ℤ) = (x:ℤ) + n*j := by push_cast; ring
    rw [ha,ph_add,ph_liftN n hn]
  simp_rw [hterm]
  cases b
  · norm_num [sum_range_succ]; ring
  · simp only [↓reduceIte]
    have hc := ph_twiddle 1
    norm_num at hc
    have hl : ph (3*n) x * ph 3 0 + ph (3*n) x * ph 3 1 +
       ph (3*n) x * ph 3 2 = 0 := by
      rw [← mul_add,←mul_add]
      simpa using congrArg (fun z => ph (3*n) x*z) hc
    have hr := congrArg Complex.re hl
    simp only [Complex.add_re,Complex.zero_re] at hr
    simp only [sum_range_succ, sum_range_zero, zero_add,Int.natCast_zero,
      Int.natCast_one]
    linear_combination p x / 3 * hr

theorem dft_periodic (n : ℕ) (hn : n ≠ 0) (p : ℕ → ℝ) (k z : ℤ) :
    dft n p (k+n*z) = dft n p k := by
  unfold dft; apply sum_congr rfl; intro x _
  rw [show (k+n*z)*(x:ℤ) = k*x+n*(z*x) by ring,
    ph_add,ph_period n hn,mul_one]
end SparseLaw
end
noncomputable section
namespace SparseLaw
open Finset

theorem dft_step0 (b : Bool) (n : ℕ) (hn : n ≠ 0) (p : ℕ → ℝ) (j : ℤ) :
    dft (3*n) (step b n p) (3*j) = dft n p j := by
  rw [dft_shift]
  simp only [dft_uni n hn]
  have h0 : 3 ∣ 3*j := by omega
  have hm : ¬ 3 ∣ 3*j-1 := by omega
  have hp : ¬ 3 ∣ 3*j+1 := by omega
  have hv : 3*j/3=j := by omega
  cases b <;> simp [h0,hm,hp,hv]

theorem dft_step1 (b : Bool) (n : ℕ) (hn : n ≠ 0) (p : ℕ → ℝ) (j : ℤ) :
    dft (3*n) (step b n p) (3*j+1) = if b then dft n p j/2 else 0 := by
  rw [dft_shift]
  simp only [dft_uni n hn]
  have h0 : ¬ 3 ∣ 3*j+1 := by omega
  have hm : 3 ∣ 3*j+1-1 := by omega
  have hp : ¬ 3 ∣ 3*j+1+1 := by omega
  have hv : (3*j+1-1)/3=j := by omega
  cases b <;> simp only [h0,hm,hp,hv,↓reduceIte,zero_add,add_zero]

theorem dft_step2 (b : Bool) (n : ℕ) (hn : n ≠ 0) (p : ℕ → ℝ) (j : ℤ) :
    dft (3*n) (step b n p) (3*j+2) = if b then dft n p (j+1)/2 else 0 := by
  rw [dft_shift]
  simp only [dft_uni n hn]
  have h0 : ¬ 3 ∣ 3*j+2 := by omega
  have hm : ¬ 3 ∣ 3*j+2-1 := by omega
  have hp : 3 ∣ 3*j+2+1 := by omega
  have hv : (3*j+2+1)/3=j+1 := by omega
  cases b <;> simp only [h0,hm,hp,hv,↓reduceIte,zero_add,add_zero]

def prob : ℕ → ℕ → ℝ
 | 0 => fun _ => 1
 | h+1 => step (decide (h.sqrt < (h+1).sqrt)) (3^h) (prob h)

theorem prob_nonneg (h x : ℕ) (hx : x<3^h) : 0 ≤ prob h x := by
  induction h generalizing x with
  | zero => norm_num [prob]
  | succ h ih => exact step_nonneg _ _ (Nat.pow_pos (by decide)) _ (fun x hx => ih x hx) _

theorem dft_layer (h k : ℕ) (hk : k<3^h) : dft (3^h) (prob h) k = (layer h k : ℂ) := by
  induction h generalizing k with
  | zero =>
    have hk0 : k=0 := by simpa using hk
    subst k; simp [prob,layer,dft,ph_zero]
  | succ h ih =>
    let n := 3^h
    let b := decide (h.sqrt < (h+1).sqrt)
    have hn : n≠0 := by dsimp [n]; positivity
    have hpow : 3^(h+1)=3*n := by rw [pow_succ]; exact Nat.mul_comm _ _
    have hkn : k<3*n := by simpa [hpow] using hk
    let j := k/3
    have hj : j<n := by dsimp [j]; omega
    change dft (3^(h+1)) (step b n (prob h)) k = (grow b n (layer h) k : ℂ)
    rw [hpow]
    have eq : k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := by dsimp [j]; omega
    rcases eq with he | he | he
    · rw [he,grow0]; push_cast
      rw [dft_step0 b n hn,ih j hj]
    · rw [he,grow1]; push_cast
      rw [dft_step1 b n hn,ih j hj]
      cases b <;> simp
    · rw [he,grow2]; push_cast
      rw [dft_step2 b n hn]
      have ht : dft n (prob h) ((j:ℤ)+1) = (layer h ((j+1) % n):ℂ) := by
        by_cases ha : j+1<n
        · rw [Nat.mod_eq_of_lt ha]
          simpa using ih (j+1) ha
        · have hb : j+1 = n := by omega
          rw [hb,Nat.mod_self]
          have hi : (j:ℤ)+1=n := by exact_mod_cast hb
          rw [hi]
          have hh := dft_periodic n hn (prob h) 0 1
          have hzero : 0<n := Nat.pos_of_ne_zero hn
          exact (show dft n (prob h) (n:ℤ) = dft n (prob h) 0 by simpa using hh).trans (ih 0 hzero)
      rw [ht]; cases b <;> simp
end SparseLaw
end
namespace SparseLaw
open Finset
noncomputable section

theorem sparseLaw :
    (let e : ℕ → ℕ → ℂ := fun d r =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ))
      ∃ P K : ℕ → ℕ → ℝ,
        (∀ h x : ℕ, x < 3 ^ h → 0 ≤ P h x) ∧
        (∀ h : ℕ, (∑ x ∈ Finset.range (3 ^ h), P h x) = 1) ∧
        (∀ h x : ℕ, x < 3 ^ h →
          P h x = ∑ j ∈ Finset.range 3, P (h + 1) (x + j * 3 ^ h)) ∧
        (∀ h k : ℕ, k < 3 ^ h → 0 ≤ K h k ∧
          (K h k : ℂ) = ∑ x ∈ Finset.range (3 ^ h), (P h x : ℂ) * e (3 ^ h) (k * x)) ∧
        (∀ h : ℕ, ((Finset.range (3 ^ h)).filter (fun k => 0 < K h k)).card =
          3 ^ Nat.sqrt h) ∧
        ∀ h : ℕ, ((Finset.range (3 ^ h)).filter (fun k => 1 / 2 ≤ K h k)).card =
          1 + 2 * Nat.sqrt h) := by
  classical
  dsimp only
  refine ⟨prob, layer, prob_nonneg, ?_, ?_, ?_, fun h => (layer_cards h).1,
    fun h => (layer_cards h).2⟩
  · intro h
    have hh : 0 < 3^h := Nat.pow_pos (by decide)
    have h0 := ((layer_bounds h 0 hh).2.2).mpr rfl
    have he := dft_layer h 0 hh
    have hs : ((∑ x ∈ range (3^h), prob h x : ℝ) : ℂ) = 1 := by
      simpa [dft,ph_zero,h0] using he
    exact_mod_cast hs
  · intro h x hx
    exact (project _ _ (pow_ne_zero _ (by decide)) (prob h) x hx).symm
  · intro h k hk
    refine ⟨(layer_bounds h k hk).1, ?_⟩
    simpa [dft,ph] using (dft_layer h k hk).symm


end
end SparseLaw

theorem collatz_moment_sparse_law : (by
  classical
  exact let e : ℕ → ℕ → ℂ := fun d r =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ))
      ∃ P K : ℕ → ℕ → ℝ,
        (∀ h x : ℕ, x < 3 ^ h → 0 ≤ P h x) ∧
        (∀ h : ℕ, (∑ x ∈ Finset.range (3 ^ h), P h x) = 1) ∧
        (∀ h x : ℕ, x < 3 ^ h →
          P h x = ∑ j ∈ Finset.range 3, P (h + 1) (x + j * 3 ^ h)) ∧
        (∀ h k : ℕ, k < 3 ^ h → 0 ≤ K h k ∧
          (K h k : ℂ) = ∑ x ∈ Finset.range (3 ^ h), (P h x : ℂ) * e (3 ^ h) (k * x)) ∧
        (∀ h : ℕ, ((Finset.range (3 ^ h)).filter (fun k => 0 < K h k)).card =
          3 ^ Nat.sqrt h) ∧
        ∀ h : ℕ, ((Finset.range (3 ^ h)).filter (fun k => 1 / 2 ≤ K h k)).card =
          1 + 2 * Nat.sqrt h) := SparseLaw.sparseLaw

theorem Conjectures.Collatz.MomentSparseLaw : (by
  classical
  exact let e : ℕ → ℕ → ℂ := fun d r =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ))
      ∃ P K : ℕ → ℕ → ℝ,
        (∀ h x : ℕ, x < 3 ^ h → 0 ≤ P h x) ∧
        (∀ h : ℕ, (∑ x ∈ Finset.range (3 ^ h), P h x) = 1) ∧
        (∀ h x : ℕ, x < 3 ^ h →
          P h x = ∑ j ∈ Finset.range 3, P (h + 1) (x + j * 3 ^ h)) ∧
        (∀ h k : ℕ, k < 3 ^ h → 0 ≤ K h k ∧
          (K h k : ℂ) = ∑ x ∈ Finset.range (3 ^ h), (P h x : ℂ) * e (3 ^ h) (k * x)) ∧
        (∀ h : ℕ, ((Finset.range (3 ^ h)).filter (fun k => 0 < K h k)).card =
          3 ^ Nat.sqrt h) ∧
        ∀ h : ℕ, ((Finset.range (3 ^ h)).filter (fun k => 1 / 2 ≤ K h k)).card =
          1 + 2 * Nat.sqrt h) := by
  exact collatz_moment_sparse_law
