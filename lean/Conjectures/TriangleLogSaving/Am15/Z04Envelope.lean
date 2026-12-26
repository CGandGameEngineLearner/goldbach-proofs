import Conjectures.TriangleLogSaving.Am15.Z03Edges

section PartEnvelope
noncomputable section
namespace Many
open Finset

def lowPoly (n : ℕ) : ℝ := (1-n/3)*(1-n/9)
def midPoly (n : ℕ) : ℝ := 1-n/3
def lowTail (n : ℕ) : ℝ := (4*((n:ℝ)-9)^2 + 41*(n-9) + 111)/27
def midTail (n : ℕ) : ℝ := (3*((n:ℝ)-3) + 5)/3

lemma charge_sum {q : ℝ} (hq : 0 ≤ q) {k : ℕ} {f P : ℕ → ℝ}
    (hp : ∀ n ≥ k, 0 ≤ P n) (hs : ∀ n ≥ k, |f n|+q*P (n+1) ≤ P n)
    (ha : ∑ i ∈ range k, |f (i+1)| * q^(i+1) + q^(k+1)*P (k+1) ≤ 19/20) (K : ℕ) :
    ∑ i ∈ range K, |f (i+1)| * q^(i+1) ≤ 19/20 := by
  have h (m : ℕ) : ∑ i ∈ range (k+m), |f (i+1)| * q^(i+1) +
      q^(k+m+1)*P (k+m+1) ≤ 19/20 := by
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      rw [← add_assoc k, sum_range_succ,add_assoc,pow_succ q (k+m+1),mul_comm (|f _|),
        mul_assoc,← mul_add]
      exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hs _ (by omega)) (by positivity))) ih
  apply le_trans _ (le_trans (le_add_of_nonneg_right (mul_nonneg
    (pow_nonneg hq _) (hp _ (by omega : k ≤ k+K+1)))) (h K))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity

lemma low_step (n : ℕ) (hn : 9 ≤ n) :
    |lowPoly n|+71/100*lowTail (n+1) ≤ lowTail n := by
  have hv : 9 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [lowPoly,abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))]
  unfold lowTail
  push_cast
  nlinarith [sq_nonneg ((n:ℝ)-9)]

lemma mid_step (n : ℕ) (hn : 3 ≤ n) :
    |midPoly n|+58/100*midTail (n+1) ≤ midTail n := by
  have hv : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [midPoly,abs_of_nonpos (by linarith)]
  unfold midTail;push_cast;linarith
end Many
end
end PartEnvelope

section PartSums
noncomputable section
namespace Many
open Finset

def decay (p : ℕ) := (Real.sqrt p)⁻¹
def costList (q : ℝ) (f : ℕ → ℝ) (K : ℕ) :=
  ∑ i ∈ range K, |f (i+1)| * q^(i+1)

lemma low_sum (K : ℕ) : costList (71/100) lowPoly K ≤ 19/20 := by
  refine charge_sum (by norm_num) ?_ low_step ?_ _
  · intro n hn
    have hx : 0 ≤ (n:ℝ)-9 := sub_nonneg.mpr (by exact_mod_cast hn)
    unfold lowTail;positivity
  norm_num [sum_range_succ,lowPoly,lowTail]

lemma mid_sum (K : ℕ) : costList (58/100) midPoly K ≤ 19/20 := by
  refine charge_sum (by norm_num) ?_ mid_step ?_ _
  · intro n hn
    have hx : 0 ≤ (n:ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast hn)
    unfold midTail;positivity
  norm_num [sum_range_succ,midPoly,midTail]

lemma high_sum (K : ℕ) : costList (45/100) (fun _ => 1) K ≤ 19/20 := by
  refine charge_sum (k := 0) (q := 45/100) (f := fun _ => 1) (P := fun _ => 2) (by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) ?_ _
  norm_num

lemma cost_decay {p : ℕ} {q : ℝ} {f : ℕ → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hq' : (1/q)^2 ≤ p) {K : ℕ} (hs : costList q f K ≤ 19/20) :
    costList (decay p) f K ≤ 19/20 := by
  have hx : decay p ≤ q := by
    rw [decay,inv_le_iff_one_le_mul₀ (by positivity),mul_comm,← div_le_iff₀ hq]
    exact Real.le_sqrt_of_sq_le hq'
  refine le_trans (sum_le_sum fun _ _ => ?_) hs
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold decay;positivity) hx _) (abs_nonneg _)
end Many
end
end PartSums

section PartSound
noncomputable section
namespace Many
open Osc Complex Finset

structure Sound (ι : Type) where
  amp : ι → ℂ
  rate : ι → ℝ
  nn : ∀ i, 0 ≤ rate i

variable {ι : Type} [Fintype ι]

namespace Sound
variable (A : Sound ι)

def term (s : ℝ) (i : ι) := A.amp i * cis (-s*A.rate i)
def val (s : ℝ) := ∑ i, A.term s i
def first (s : ℝ) := ∑ i, A.term s i * (A.rate i:ℂ)
def second (s : ℝ) := ∑ i, A.term s i * (A.rate i:ℂ)^2
def fee (i : ι) := ‖A.amp i‖ * (1+A.rate i)^3
def cost := ∑ i, A.fee i

lemma term_norm (s : ℝ) (i : ι) : ‖A.term s i‖ = ‖A.amp i‖ := by
  rw [term,norm_mul,cis_norm,mul_one]

lemma term_move (t s : ℝ) (i : ι) :
    A.term t i = A.term s i * cis (-(t-s)*A.rate i) := by
  rw [term,term,mul_assoc,← cis_add];congr 2;ring

lemma fee_le (i : ι) (n : ℕ) (hn : n ≤ 3) : ‖A.amp i‖ * A.rate i^n ≤ A.fee i := by
  have h := A.nn i
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ h (by linarith : A.rate i ≤ 1+A.rate i) n).trans
    (pow_le_pow_right₀ (by linarith) hn)) (norm_nonneg _)

lemma control {f : ι → ℂ} {D : ℝ} (n : ℕ) (hn : n ≤ 3)
    (hf : ∀ i, ‖f i‖ ≤ ‖A.amp i‖ * A.rate i^n * D) (hd : 0 ≤ D) :
    ‖∑ i, f i‖ ≤ A.cost * D := by
  rw [cost,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (hf i).trans
    (mul_le_mul_of_nonneg_right (A.fee_le i n hn) hd))

lemma val_le (s : ℝ) : ‖A.val s‖ ≤ A.cost := by
  simpa [val] using A.control (f := A.term s) 0 (by decide)
    (fun i => by simp [term_norm]) (show (0:ℝ) ≤ 1 by norm_num)

lemma first_le (s : ℝ) : ‖A.first s‖ ≤ A.cost := by
  apply (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  simpa [norm_mul,term_norm,abs_of_nonneg (A.nn i)] using A.fee_le i 1 (by decide)

lemma second_le (s : ℝ) : ‖A.second s‖ ≤ A.cost := by
  apply (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,term_norm,norm_pow,norm_real,Real.norm_eq_abs,abs_of_nonneg (A.nn _)]
  exact A.fee_le i 2 (by decide)
end Sound
end Many
end
end PartSound

section PartTaylor
noncomputable section
namespace Many.Sound
open Osc Complex Finset
variable {ι : Type} [Fintype ι] (A : Sound ι)

lemma one (s t : ℝ) : ‖A.val t - A.val s‖ ≤ A.cost * |t-s| := by
  rw [val,val,← sum_sub_distrib]
  refine A.control 1 (by decide) (fun i => ?_) (abs_nonneg _)
  rw [A.term_move t s,← mul_sub_one,norm_mul,term_norm]
  apply (mul_le_mul_of_nonneg_left (cis_one _) (norm_nonneg _)).trans_eq
  rw [abs_mul,abs_neg,abs_of_nonneg (A.nn _)];ring

lemma two (s t : ℝ) :
    ‖A.val t - A.val s + A.first s*I*((t-s:ℝ):ℂ)‖ ≤ A.cost * |t-s|^2 := by
  rw [val,val,first,← sum_sub_distrib,sum_mul,sum_mul,← sum_add_distrib]
  refine A.control 2 (by decide) (fun i => ?_) (by positivity)
  rw [A.term_move t s,show A.term s i * cis (-(t-s)*A.rate i) - A.term s i +
      A.term s i * A.rate i * I * ((t-s:ℝ):ℂ) =
      A.term s i * (cis (-(t-s)*A.rate i) - 1 - ((-(t-s)*A.rate i:ℝ):ℂ)*I) by push_cast;ring,
      norm_mul,term_norm]
  apply (mul_le_mul_of_nonneg_left (cis_two _) (norm_nonneg _)).trans_eq
  rw [abs_mul,abs_neg,abs_of_nonneg (A.nn _)];ring

lemma three (s t : ℝ) :
    ‖A.val t - A.val s + A.first s*I*((t-s:ℝ):ℂ) +
      A.second s*((t-s:ℝ):ℂ)^2/2‖ ≤ A.cost * |t-s|^3 := by
  rw [val,val,first,second,← sum_sub_distrib,sum_mul,sum_mul,← sum_add_distrib,
    sum_mul,Finset.sum_div,← sum_add_distrib]
  refine A.control 3 (by decide) (fun i => ?_) (by positivity)
  let u := -(t-s)*A.rate i
  rw [A.term_move t s,show A.term s i * cis u - A.term s i +
      A.term s i * A.rate i * I * ((t-s:ℝ):ℂ) +
      A.term s i * (A.rate i:ℂ)^2 * ((t-s:ℝ):ℂ)^2/2 =
      A.term s i * (cis u - 1 - u*I + (u:ℂ)^2/2) by unfold u;push_cast;ring,
      norm_mul,term_norm]
  apply (mul_le_mul_of_nonneg_left (cis_three _) (norm_nonneg _)).trans_eq
  unfold u;rw [abs_mul,abs_neg,abs_of_nonneg (A.nn _)];ring

lemma two' (s t : ℝ) :
    ‖A.first t - A.first s + A.second s*I*((t-s:ℝ):ℂ)‖ ≤ A.cost * |t-s|^2 := by
  rw [first,first,second,← sum_sub_distrib,sum_mul,sum_mul,← sum_add_distrib]
  refine A.control 3 (by decide) (fun i => ?_) (by positivity)
  rw [A.term_move t s,show A.term s i * cis (-(t-s)*A.rate i) * A.rate i -
      A.term s i * A.rate i + A.term s i * (A.rate i:ℂ)^2 * I * ((t-s:ℝ):ℂ) =
      A.term s i * A.rate i * (cis (-(t-s)*A.rate i) - 1 - ((-(t-s)*A.rate i:ℝ):ℂ)*I)
      by push_cast;ring,norm_mul,norm_mul,term_norm,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (A.nn _)]
  apply (mul_le_mul_of_nonneg_left (cis_two _) (mul_nonneg (norm_nonneg _) (A.nn _))).trans_eq
  rw [abs_mul,abs_neg,abs_of_nonneg (A.nn _)];ring
end Many.Sound
end
end PartTaylor

section PartTune
noncomputable section
namespace Many
open Osc Complex Finset
variable {K Q : ℕ}

abbrev Tune := ℕ → ℕ → ℝ
def pitch (d : Tune) (a : Digit Q K) := ∑ p : Pr Q, d p (a p)
def choir (Q K : ℕ) (d : Tune) : Sound (Digit Q K) where
  amp a := cis (pitch d a)/(Real.sqrt (part a):ℂ)
  rate a := Real.log (part a)
  nn := part_log

def note (p K : ℕ) (d : Tune) : Sound (Fin (K+1)) where
  amp a := cis (d p a)*(decay p:ℂ)^a.val
  rate a := a.val
  nn _ := by positivity

lemma decay_nn (p : ℕ) : 0 ≤ decay p := by unfold decay;positivity

lemma note_norm (p : ℕ) (d : Tune) (a : Fin (K+1)) :
    ‖(note p K d).amp a‖ = decay p ^ a.val := by
  simp [note,cis_norm,abs_of_nonneg (decay_nn _)]

lemma note_term (p : ℕ) (d : Tune) (s : ℝ) (a : Fin (K+1)) :
    (note p K d).term (s*Real.log p) a =
      cis (d p a-s*(a.val*Real.log p)) / (Real.sqrt p:ℂ)^a.val := by
  simp only [Sound.term,note,decay,ofReal_inv,inv_pow,div_eq_mul_inv]
  rw [mul_right_comm,← cis_add];congr 2;ring

lemma choir_term (d : Tune) (s : ℝ) (a : Digit Q K) :
    (choir Q K d).term s a = cis (pitch d a-s*Real.log (part a)) / (Real.sqrt (part a):ℂ) := by
  simp only [Sound.term,choir,div_mul_eq_mul_div,← cis_add];congr 2;ring

lemma choir_norm (d : Tune) (a : Digit Q K) :
    ‖(choir Q K d).amp a‖ = (Real.sqrt (part a))⁻¹ := by
  simp [choir,cis_norm,abs_of_nonneg (Real.sqrt_nonneg _),one_div]

lemma part_log_sum (a : Digit Q K) :
    Real.log (part a) = ∑ p : Pr Q, (a p).val*Real.log p.val := by
  rw [part,Nat.cast_prod,Real.log_prod (fun p _ =>
    (Nat.cast_pos.mpr (pow_pos (prime p).pos (a p).val) : (0:ℝ) < _).ne')]
  exact sum_congr rfl fun p _ => by rw [Nat.cast_pow,Real.log_pow]

lemma root_nat {u : ℝ} (hu : 0 ≤ u) (a : ℕ) :
    Real.sqrt (u^a) = Real.sqrt u ^ a := by
  rw [← eighth_four,eighth_nat hu,pow_right_comm,eighth_four]

lemma part_sqrt_prod (a : Digit Q K) :
    Real.sqrt (part a) = ∏ p : Pr Q, Real.sqrt p.val ^ (a p).val := by
  rw [part,Nat.cast_prod,Real.sqrt_prod _ (fun _ _ => by positivity)]
  exact prod_congr rfl fun p _ => by rw [Nat.cast_pow,root_nat (by positivity)]

lemma choir_prod (Q K : ℕ) (d : Tune) (s : ℝ) :
    (choir Q K d).val s = ∏ p : Pr Q, (note p K d).val (s*Real.log p.val) := by
  simp only [Sound.val]
  rw [Fintype.prod_sum (fun (p : Pr Q) (a : Fin (K+1)) => (note p K d).term (s*Real.log p.val) a)]
  refine sum_congr rfl fun a _ => ?_
  simp only [note_term,choir_term,prod_div_distrib,pitch,part_log_sum,part_sqrt_prod,ofReal_prod]
  rw [mul_sum,← sum_sub_distrib]
  simp only [cis,ofReal_sum,sum_mul,Complex.exp_sum,ofReal_pow]
end Many
end
end PartTune
