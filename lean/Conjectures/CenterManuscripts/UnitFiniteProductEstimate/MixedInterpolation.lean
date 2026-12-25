import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.TwoGenerators
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Feldman
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SchwarzInterpolation
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PolynomialConstruction
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.NumberTheory.Chebyshev

-- MixedSeries

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Real Finset Interpolation
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s M d : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}
    {κ : Type} {S : Finset κ} {a : κ → Fin (s-1) → ℤ} {f : κ → ℤ[X]} {D : ℕ}

def special (f : κ → ℤ[X]) (n j : ℕ) (b : κ) : ℤ := (hasseDeriv j (f b)).eval (n:ℤ)

lemma special_formula (hf : ∀ b, (f b).natDegree ≤ D) (n j : ℕ) (b : κ) :
    special f n j b = ∑ i ∈ range (D+1), (i.choose j:ℤ) * (f b).coeff i * (n:ℤ)^(i-j) := by
  rw [special,hasseDeriv_apply,sum_over_range' _ (by simp) _ (Nat.lt_succ_of_le (hf b)),
      eval_finsetSum]
  simp [eval_monomial]

def mixedSeries {ι : Type} [Fintype ι] (v : FinitePlace K) (p r d : ℕ) (u : ι → K)
    (S : Finset κ) (f : κ → ℤ[X]) (D : ℕ) (a : κ → ι → ℤ) (k : ℕ) : Kv v :=
  ∑ i ∈ range (D+1), bump^[i] (polySeries v p r d u S (fun b ↦ (f b).coeff i) a) k

namespace LocalForm
variable (h : LocalForm (s := s) v u t B p r) (hd : ‖(d:Kv v)‖ = 1)
include h hd

lemma shifted_decay (S : Finset κ) (a : κ → Fin (s-1) → ℤ) (c : κ → ℤ) (i : ℕ) :
    Decay (bump^[i] (polySeries v p r d u S c a))
      (exp (log (normQ v)/2)^i) (exp (-(log (normQ v)/2))) := by
  have hb : ∀ i, ‖rescale d (fun i ↦ localLog v p r (localUnit v (u i))) i‖ ≤ rad v p := by
    intro i
    rw [rescale,norm_div,hd,div_one]
    exact h.log_bound i
  have he : Decay (polySeries v p r d u S c a) 1 (exp (-(log (normQ v)/2))) :=
    jet_decay h.config (fun b _ ↦ integral_coeff v (c b)) hb
  simpa only [one_mul,exp_neg,inv_inv] using he.shift (exp_pos _) i

lemma mixed_decay (S : Finset κ) (a : κ → Fin (s-1) → ℤ) (f : κ → ℤ[X]) (D : ℕ) :
    Decay (mixedSeries v p r d u S f D a)
      (exp (log (normQ v)/2)^D) (exp (-(log (normQ v)/2))) := by
  have hq := logQ_pos v
  refine ⟨by positivity,by positivity,exp_lt_one_iff.mpr (by linarith),fun k ↦ ?_⟩
  refine norm_sum_bound _ (by positivity) fun i hi ↦
    ((h.shifted_decay hd S a (fun b ↦ (f b).coeff i) i).bound k).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_right₀ (one_le_exp_iff.mpr (by positivity)) (Nat.le_of_lt_succ (mem_range.mp hi))

lemma mixed_node (hv : ∀ b ∈ S, Step v p r M d (∏ i, u i ^ a b i))
    (hf : ∀ b, (f b).natDegree ≤ D) (n k : ℕ) :
    Interpolation.coeff (mixedSeries v p r d u S f D a) (n:Kv v) k =
      ∑ j ∈ range (k+1), Interpolation.coeff
        (polySeries v p r d u S (special f n j) a) (n:Kv v) (k-j) := by
  have hn : ‖(n:Kv v)‖ ≤ 1 := nat_norm _
  unfold mixedSeries
  rw [coeff_sum (D := fun i ↦ exp (log (normQ v)/2)^i)
    (ρ := exp (-(log (normQ v)/2))) (fun i _ ↦ h.shifted_decay hd S a _ i) hn]
  have hdec (c : κ → ℤ) : Decay (polySeries v p r d u S c a) 1 (exp (-(log (normQ v)/2))) :=
    by simpa using h.shifted_decay hd S a c 0
  simp only [shift_coeff (hdec _) (exp_pos _) hn]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [h.at_node_jet hd hv, jet, atNode, map_mul, map_intCast, special_formula hf,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, map_sum,map_natCast,map_pow, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

end LocalForm
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- ExtraRadius

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}

def gain (v : FinitePlace K) :=
  if Module.finrank ℚ K = 1 ∧ normQ v ≤ 3 then (1.3:ℝ) else
    if 2 ≤ Module.finrank ℚ K ∧ (normQ v).minFac ≤ 2*Module.finrank ℚ K+1 then 1.5 * log (normQ v)
    else log (normQ v)/2

lemma gain_pos (v : FinitePlace K) : 0 < gain v := by
  unfold gain
  split
  · norm_num
  · split
    · exact mul_pos (by norm_num) (logQ_pos v)
    · exact half_pos (logQ_pos v)

lemma gain_large (h : 5 ≤ normQ v)
    (hd : Module.finrank ℚ K = 1 ∨ 2*Module.finrank ℚ K+1 < (normQ v).minFac) : gain v = log (normQ v)/2 := by
  rw [gain,ite_eq_right (by omega),ite_eq_right (by omega)]

lemma small_data (h : LocalForm (s := s) v u t B p r)
    (hd : Module.finrank ℚ K = 1) (hq : normQ v ≤ 3) :
    (p = 2 ∧ 2 ≤ r ∧ normQ v = 2 ∨ p = 3 ∧ 1 ≤ r ∧ normQ v = 3) ∧
      loss v p ≤ 0.7 := by
  have hn := h.margin
  rw [hd] at hn
  have hp := h.prime.two_le
  have hpq := h.config.le
  have h1 := nat_local v h.prime.ne_zero
  rw [hd,Nat.cast_one,one_mul] at h1
  obtain ⟨f,hf,he⟩ := h.norm
  have hdiv : p ∣ normQ v := by rw [he]; exact dvd_pow_self _ hf.ne'
  rcases show p = 2 ∨ p = 3 by omega with rfl|rfl
  · have hr : 2 ≤ r := by
      by_contra! hh
      interval_cases r <;> norm_num at hn
    refine ⟨Or.inl ⟨rfl,hr,by omega⟩,?_⟩
    norm_num [loss] at h1 ⊢
    linarith [log_two_lt_d9]
  · have hr : 1 ≤ r := by
      by_contra! hh
      interval_cases r <;> norm_num at hn
    refine ⟨Or.inr ⟨rfl,hr,by omega⟩,?_⟩
    norm_num [loss] at h1 ⊢
    have hh : log 3 ≤ log 4 := log_le_log (by norm_num) (by norm_num)
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at hh
    linarith [log_two_lt_d9]

lemma LocalForm.extra_radius (h : LocalForm (s := s) v u t B p r) (i : Fin (s-1)) :
    ‖logs (s := s) v p r u i‖ ≤ exp (-(loss v p + gain v)) := by
  rw [gain]
  split
  swap
  · split
    · rename_i hc
      have he : (normQ v).minFac = p := by
        obtain ⟨f,hf,he⟩ := h.norm
        rw [he,h.prime.pow_minFac hf.ne']
      have hr : 0 < r := by
        by_contra! hn
        have hm := h.margin
        rw [show r = 0 by omega,pow_zero,one_mul] at hm
        omega
      exact h.config.radius_full hc.1 hr h.margin (localUnit_val v (h.nonzero i))
    · exact h.log_bound i
  rename_i hs
  have hx := localUnit_val v (h.nonzero i)
  rw [logs,h.config.log_norm hx,liftExp,pow_mul]
  let x := localUnit v (u i)^(normQ v-1)
  have hh : v (1-x) < 1 := pow_residue v hx
  by_cases hn : 1-x^(p^r) = 0
  · change v (1-x^(p^r)) ≤ _
    rw [hn,map_zero]
    exact (exp_pos _).le
  rw [← log_le_iff_le_exp (FinitePlace.pos_iff.mpr hn)]
  have hb := advance_log h.prime h.prime_lt hh hn
  obtain ⟨ha,hl⟩ := small_data h hs.1 hs.2
  rw [le_neg]
  refine le_trans ?_ hb
  rcases ha with ⟨_,hr,hq⟩|⟨_,hr,hq⟩
  · rw [hq,Nat.cast_ofNat]
    have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [log_two_gt_d9]
  · rw [hq,Nat.cast_ofNat]
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hg : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
    nlinarith
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- ExtraDecay

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Real Finset Interpolation
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s d : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ} {κ : Type}

lemma Depth.gain_term (D : Depth v p r) {z : Kv v} (hz : ‖z‖ ≤ exp (-(loss v p + gain v))) (n : ℕ) :
    ‖z^n / (n.factorial:Kv v)‖ ≤ exp (-(gain v))^n := by
  rw [norm_div,norm_pow,div_eq_mul_inv]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz n) (D.factorial_loss n)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul,← Real.exp_add,← exp_nat_mul]
  congr 1
  ring

namespace LocalForm
variable (h : LocalForm (s := s) v u t B p r) (hd : ‖(d:Kv v)‖ = 1)
include h hd

lemma shifted_gain (S : Finset κ) (a : κ → Fin (s-1) → ℤ) (c : κ → ℤ) (i : ℕ) :
    Decay (bump^[i] (polySeries v p r d u S c a))
      (exp (gain v)^i) (exp (-(gain v))) := by
  have hb : ∀ i, ‖rescale d (fun i ↦ localLog v p r (localUnit v (u i))) i‖ ≤
      exp (-(loss v p + gain v)) := by
    intro i
    rw [rescale,norm_div,hd,div_one]
    exact h.extra_radius i
  have he : Decay (polySeries v p r d u S c a) 1 (exp (-(gain v))) := by
    refine ⟨zero_le_one,(exp_pos _).le,exp_lt_one_iff.mpr (neg_neg_of_pos (gain_pos v)),?_⟩
    intro n
    rw [one_mul]
    unfold polySeries jet
    refine norm_sum_bound _ (by positivity) fun j _ ↦ ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (integral_coeff v (c j))).trans
      (h.config.gain_term (frequency_le (exp_pos _).le hb _) n)
  simpa only [one_mul,exp_neg,inv_inv] using he.shift (exp_pos _) i

lemma mixed_gain (S : Finset κ) (a : κ → Fin (s-1) → ℤ) (f : κ → ℤ[X]) (D : ℕ) :
    Decay (mixedSeries v p r d u S f D a)
      (exp (gain v)^D) (exp (-(gain v))) := by
  have hq := gain_pos v
  refine ⟨by positivity,by positivity,exp_lt_one_iff.mpr (by linarith),fun k ↦ ?_⟩
  refine norm_sum_bound _ (by positivity) fun i hi ↦
    ((h.shifted_gain hd S a (fun b ↦ (f b).coeff i) i).bound k).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_right₀ (one_le_exp_iff.mpr (by positivity)) (Nat.le_of_lt_succ (mem_range.mp hi))
end LocalForm
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- MixedPoint

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Real Finset Interpolation
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s M d : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}
    {κ : Type} {S : Finset κ} {a : κ → Fin (s-1) → ℤ} {f : κ → ℤ[X]} {D : ℕ}
open Height

def Mixed {ι : Type} [Fintype ι] (u : ι → K) (S : Finset κ) (f : κ → ℤ[X])
    (a : κ → ι → ℤ) (t : ι → ℤ) (j : ι) (M n m : ℕ) : Prop :=
  ∀ e < m, Moments S (atNode u (special f n e) a (M*n)) a t j (m-e)

theorem LocalForm.mixed_zero (h : LocalForm (s := s) v u t B p r)
    {W : ℝ} (hsmall : ‖form v p r u t‖ < exp (-W)) :
    ∃ j : Fin (s-1), ‖(t j:Kv v)‖ = 1 ∧
      ∀ {I : Type} (A : Finset I) (g : I → ℤ[X]) (a : I → Fin (s-1) → ℤ)
        (M d N m n D : ℕ) (Y : K) (E : ℝ),
        ‖(d:Kv v)‖ = 1 → (∀ b ∈ A, Step v p r M d (∏ i, u i ^ a b i)) →
        (∀ b, (g b).natDegree ≤ D) →
        (∀ z < N, Mixed u A g a t j M z m) →
        v Y ≤ exp E * v (rawValue u A (special g n 0) a (M*n)) →
        logHeight₁ Y + E + D * (gain v) < (N*m:ℕ) * (gain v) →
        logHeight₁ Y + E + errorCost v p N m ≤ W → Y = 0 := by
  obtain ⟨j,l,hj,hl,_,herr,hbound⟩ := h.project
  refine ⟨j,hj,?_⟩
  intro I A g a M d N m n D Y E hd hv hg hm hY hh ht
  letI := completion_charZero v
  have he := integer_schwarz (N := N) (m := m) (h.mixed_gain hd A a g D)
    (mul_nonneg (exp_pos (loss v p)).le (norm_nonneg (form v p r u t)))
    (fun z hz k hk ↦ by
      rw [h.mixed_node hd hv hg]
      refine norm_sum_bound _ (by positivity) fun i hi ↦ ?_
      have := mem_range.mp hi
      exact h.small_at_node hd hv hj hl herr hbound (hm z hz i (by omega)) _ (by omega))
    (nat_norm (F := Kv v) n)
  rw [h.mixed_node hd hv hg, sum_range_one,h.constant_at_node hd hv,
    FinitePlace.norm_embedding_eq] at he
  by_contra hx
  have ha : exp (-(logHeight₁ Y + E)) ≤ v (rawValue u A (special g n 0) a (M*n)) := by
    rw [neg_add,exp_add,exp_neg E, mul_inv_le_iff₀ (exp_pos _),mul_comm]
    have hy : exp (-logHeight₁ Y) ≤ v Y := by
      rw [← le_log_iff_exp_le (FinitePlace.pos_iff.mpr hx)]
      exact neg_le.mp (liouville v hx)
    exact hy.trans hY
  apply (not_lt.mpr (ha.trans he))
  refine max_lt ?_ ?_
  · rw [← exp_nat_mul,← exp_nat_mul,← exp_add, exp_lt_exp]
    linarith only [hh]
  · have hfac := pow_le_pow_left₀ (by positivity) (h.config.factorial_loss N) (2*m)
    refine (mul_le_mul_of_nonneg_left hfac (by positivity)).trans_lt ?_
    refine (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsmall (exp_pos _))
      (by positivity)).trans_le ?_
    rw [← exp_nat_mul,← Real.exp_add,← Real.exp_add,exp_le_exp]
    unfold errorCost at ht
    push_cast
    linarith only [ht]

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- MixedDeriv

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Real Finset Height
noncomputable section
variable {K : Type} [Field K] {ι κ : Type} [Fintype ι]
    {u : ι → K} {t : ι → ℤ} {j : ι}
    {S : Finset κ} {a : κ → ι → ℤ} {f : κ → ℤ[X]} {D M m n e k : ℕ}

def diffPoly (f : κ → ℤ[X]) (a : κ → ι → ℤ) (t : ι → ℤ) (j : ι) (e : ℕ)
    (w : Fin k → ι) (b : κ) : ℤ[X] :=
  (∏ i, direction t j (a b) (w i)) • hasseDeriv e (f b)

omit [Fintype ι] in
lemma diff_degree (hf : ∀ b, (f b).natDegree ≤ D) (w : Fin k → ι) (b : κ) :
    (diffPoly f a t j e w b).natDegree ≤ D :=
  (natDegree_smul_le _ _).trans ((natDegree_hasseDeriv_le _ _).trans
    ((Nat.sub_le _ _).trans (hf b)))

omit [Fintype ι] in
lemma diff_special (w : Fin k → ι) (i : ℕ) (b : κ) :
    special (diffPoly f a t j e w) n i b =
    ((i+e).choose i:ℤ) * weights (special f n (i+e)) a t j w b := by
  simp only [special,diffPoly,map_smul,← LinearMap.comp_apply (hasseDeriv i) (hasseDeriv e),
    hasseDeriv_comp,LinearMap.smul_apply,eval_smul,weights]
  simp only [smul_eq_mul,nsmul_eq_mul]
  ring

lemma Mixed.diff (hm : Mixed u S f a t j M n m) (e : ℕ) (w : Fin k → ι) :
    Mixed u S (diffPoly f a t j e w) a t j M n (m-(e+k)) := by
  intro i hi l hl z
  have h := (hm (i+e) (by omega)).atNode_weights w l (by omega) z
  replace h := congrArg ((↑((i+e).choose i):K) * ·) h
  rw [mul_zero,mul_sum] at h
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) h
  simp only [atNode,diff_special,Int.cast_mul,Int.cast_natCast]
  ring

lemma diff_raw (w : Fin k → ι) :
    rawValue u S (special (diffPoly f a t j e w) n 0) a (M*n) =
    rawValue u S (weights (special f n e) a t j w) a (M*n) := by
  simp [rawValue,diff_special]

/-- G clears the coefficients of the whole polynomial, R clears only the
specified Hasse derivative at integer points. -/
structure Cleared (f : κ → ℤ[X]) (G : ℕ) (R : ℕ → ℕ) (c : ℕ → ℕ → κ → ℤ) : Prop where
  global_pos : 0 < G
  row_pos : ∀ i, 0 < R i
  spec : ∀ n i b, (G:ℤ) * c n i b = (R i:ℤ) * special f n i b

variable {G : ℕ} {R : ℕ → ℕ} {c : ℕ → ℕ → κ → ℤ}
namespace Cleared
variable (h : Cleared f G R c)
include h

lemma raw (u : ι → K) (S : Finset κ) (a : κ → ι → ℤ) (t : ι → ℤ) (j : ι)
    (n e z : ℕ) (w : Fin k → ι) :
    (G:K) * rawValue u S (weights (c n e) a t j w) a z =
    (R e:K) * rawValue u S (weights (special f n e) a t j w) a z := by
  simp only [rawValue,weights,Int.cast_mul,mul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  have he := congrArg (fun x : ℤ ↦ (x:K)) (h.spec n e b)
  simp only [Int.cast_mul,Int.cast_natCast] at he
  simp only [← mul_assoc,he]

lemma moments [CharZero K] :
    Moments S (atNode u (c n e) a (M*n)) a t j m →
      Moments S (atNode u (special f n e) a (M*n)) a t j m := by
  intro hm k hk w
  rw [← raw_weights]
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := K) |>.mpr (h.row_pos e).ne')
  rw [← h.raw, raw_weights,hm k hk w,mul_zero,mul_zero]

lemma place [NumberField K] (v : FinitePlace K) {E : ℝ} (hE : (v (G:K))⁻¹ ≤ exp E)
    (S : Finset κ) (a : κ → ι → ℤ) (t : ι → ℤ) (j : ι) (n e M : ℕ) (w : Fin k → ι) :
    v (rawValue u S (weights (c n e) a t j w) a (M*n)) ≤
      exp E * v (rawValue u S (special (diffPoly f a t j e w) n 0) a (M*n)) := by
  rw [diff_raw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hE (apply_nonneg v _))
  rw [le_inv_mul_iff₀ (FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr h.global_pos.ne')),
    ← map_mul,h.raw,map_mul]
  exact mul_le_of_le_one_left (apply_nonneg v _) (by
    rw [← FinitePlace.norm_embedding_eq,map_natCast]
    exact Interpolation.nat_norm _)

end Cleared
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- MixedPropagation

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Real Finset Interpolation
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s M d : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}
    {κ : Type} {S : Finset κ} {a : κ → Fin (s-1) → ℤ} {f : κ → ℤ[X]} {D : ℕ}
theorem LocalForm.mixed_propagate (h : LocalForm (s := s) v u t B p r)
    {W : ℝ} (hsmall : ‖form v p r u t‖ < exp (-W)) :
    ∃ j : Fin (s-1), ‖(t j:Kv v)‖ = 1 ∧
      ∀ {I : Type} (A : Finset I) (g : I → ℤ[X]) (a : I → Fin (s-1) → ℤ)
        (G : ℕ) (R : ℕ → ℕ) (c : ℕ → ℕ → I → ℤ)
        (L U : Fin (s-1) → ℕ) (C F E : ℝ) (M d N m n l D : ℕ),
        A.Nonempty → ‖(d:Kv v)‖ = 1 → (∀ b ∈ A, Step v p r M d (∏ i, u i ^ a b i)) →
        (∀ b ∈ A, ∀ i, -(U i : ℤ) ≤ a b i ∧ a b i ≤ (L i : ℤ)) →
        1 ≤ F → (∀ b ∈ A, ∀ i, |(a b i:ℝ)| ≤ F) →
        Cleared g G R c → (v (G:K))⁻¹ ≤ exp E →
        (∀ b, (g b).natDegree ≤ D) →
        1 ≤ C → (∀ e < l, ∀ b ∈ A, |(c n e b:ℝ)| ≤ C) →
        (∀ z < N, Mixed u A g a t j M z m) →
        (∀ k < l, let H := costAt M u L U A.card C B F k n + E
          H + D * (gain v) < (N*(m-k):ℕ) * (gain v) ∧
          H + errorCost v p N (m-k) ≤ W) →
        Mixed u A g a t j M n l := by
  obtain ⟨j,hj,he⟩ := h.mixed_zero hsmall
  refine ⟨j,hj,?_⟩
  intro I A g a G R c L U C F E M d N m n l D hA hd hv ha hF haf hg hE hdeg hC hc hm hcost i hi
  refine hg.moments ?_
  intro k hk w
  rw [← raw_weights]
  have hB := (window_ge s (show 0 < Module.finrank ℚ K from Module.finrank_pos)).trans h.large.le
  have hh := weighted_raw_height h.nonzero L U ha hA hC (hc i hi) hF haf hB h.coeff j w (M*n)
  have hx : 0 ≤ log (2*B*F) := log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hB) hF)
  have hb : Height.logHeight₁ (rawValue u A (weights (c n i) a t j w) a (M*n)) + E ≤
      costAt M u L U A.card C B F (i+k) n + E := by
    refine add_le_add (hh.trans ?_) le_rfl
    unfold costAt weightCost
    gcongr
    omega
  obtain ⟨h1,h2⟩ := hcost (i+k) (by omega)
  exact he A (diffPoly g a t j i w) a M d N (m-(i+k)) n D _ E hd hv (diff_degree hdeg w)
    (fun z hz ↦ (hm z hz).diff i w) (hg.place v hE A a t j n i M w)
    ((add_le_add hb le_rfl).trans_lt h1) ((add_le_add hb le_rfl).trans h2)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- MixedSiegel

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Real Finset Height
noncomputable section
variable {K : Type} [Field K] {ι κ : Type} [Fintype ι]
    {u : ι → K} {t : ι → ℤ} {j : ι}
    {S : Finset κ} {a : κ → ι → ℤ} {f : κ → ℤ[X]} {D M m n e k : ℕ}

def twist (c : κ → ℤ) (f : κ → ℤ[X]) (b : κ) : ℤ[X] := c b • f b
def twistRow (c : κ → ℤ) (w : ℕ → ℕ → κ → ℤ) (n e : ℕ) (b : κ) := c b * w n e b

lemma Cleared.twist {G : ℕ} {R : ℕ → ℕ} {w : ℕ → ℕ → κ → ℤ}
    (h : Cleared f G R w) (c : κ → ℤ) :
    Cleared (UnitFiniteProductEstimate.twist c f) G R (twistRow c w) := by
  refine ⟨h.global_pos,h.row_pos,fun n i b ↦ ?_⟩
  have he := h.spec n i b
  simp only [special,UnitFiniteProductEstimate.twist,map_smul,eval_smul,smul_eq_mul,twistRow] at *
  linear_combination c b * he

variable [DecidableEq ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [NumberField K]
    {B F : ℝ} {C Q N G : ℕ} {R : ℕ → ℕ} {w : ℕ → ℕ → κ → ℤ}

abbrev MixRows (ι : Type) (N k : ℕ) := Fin N × (Σ i : Fin (k+1), Sym ι i.val)

lemma card_mixRows (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (N k : ℕ) :
    Fintype.card (MixRows ι N k) = N * (k + Fintype.card ι).choose (Fintype.card ι) := by
  have hp : 0 < Fintype.card ι := Fintype.card_pos
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  congr 1
  simp only [Sym.card_sym_eq_choose]
  have he (i : ℕ) : (Fintype.card ι+i-1).choose i =
      (i + (Fintype.card ι-1)).choose (Fintype.card ι-1) := by
    rw [show Fintype.card ι+i-1 = i + (Fintype.card ι-1) by omega,Nat.choose_symm_add]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i+(Fintype.card ι-1)).choose (Fintype.card ι-1)),
    Nat.sum_range_add_choose,add_assoc,Nat.sub_add_cancel hp]

def mixRow (u : ι → K) (a : κ → ι → ℤ) (t : ι → ℤ) (j : ι)
    (w : ℕ → ℕ → κ → ℤ) (M N k : ℕ) (r : MixRows ι N k) (b : κ) : K :=
  (w r.1.val (k-r.2.1.val) b : K) * auxRow u a t j M N r.2.1.val (r.1,r.2.2) b

theorem mixed_initial (M : ℕ) (hu : ∀ i, u i ≠ 0)
    (L U : ι → ℕ) (ha : ∀ b i, -(U i : ℤ) ≤ a b i ∧ a b i ≤ (L i : ℤ))
    (hF : 1 ≤ F) (haf : ∀ b i, |(a b i:ℝ)| ≤ F)
    (hB : 1 ≤ B) (ht : ∀ i, |(t i:ℝ)| ≤ B) (j : ι)
    (hf : Cleared f G R w) (hC : 1 ≤ C) (hQ : 1 ≤ Q)
    (hw : ∀ n < N, ∀ e ≤ k, ∀ b, |(w n e b:ℝ)| ≤ Q)
    (hcount : let H := costAt M u L U (Fintype.card κ) (C*Q:ℕ) B F k N
              2 * (log 5 + 2*H) * (N * (k+Fintype.card ι).choose (Fintype.card ι) : ℕ) <
                log (C+1:ℝ) * Fintype.card κ) :
    ∃ c : κ → ℤ, c ≠ 0 ∧ (∀ b, |(c b:ℝ)| ≤ C) ∧
      ∀ n < N, Mixed u univ (twist c f) a t j M n (k+1) := by
  let H := costAt M u L U (Fintype.card κ) (C*Q:ℕ) B F k N
  have h1 := log_nonneg (show 1 ≤ 2*B*F from one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hB) hF)
  have hbox := boxCost_nonneg u L U
  have hH : 0 ≤ H := by
    have := log_natCast_nonneg (Fintype.card κ)
    have := log_natCast_nonneg (C*Q)
    unfold H costAt weightCost
    positivity
  have hcard : 2 * (log 5 + 2*H) * Fintype.card (MixRows ι N k) <
      log (C+1:ℝ) * Fintype.card κ := by rw [card_mixRows]; exact hcount
  have hh (c : κ → ℤ) (hc : ∀ b, |(c b:ℝ)| ≤ C) (r : MixRows ι N k) :
      logHeight₁ (rowSum (mixRow u a t j w M N k) c r) ≤ H := by
    let c' := twistRow c w r.1.val (k-r.2.1.val)
    have hb (b) : |(c' b:ℝ)| ≤ (↑(C*Q:ℕ):ℝ) := by
      simp only [c',twistRow,Int.cast_mul,abs_mul,Nat.cast_mul]
      exact mul_le_mul (hc b) (hw _ r.1.isLt _ (Nat.sub_le _ _) b) (abs_nonneg _) (Nat.cast_nonneg _)
    have he : rowSum (mixRow u a t j w M N k) c r =
        rowSum (auxRow u a t j M N r.2.1.val) c' (r.1,r.2.2) := by
      simp only [rowSum,mixRow,c',twistRow,Int.cast_mul,mul_assoc]
    rw [he]
    refine (height_auxRow M hu L U ha hF haf hB ht j (Nat.mul_pos hC hQ) c' hb (r.1,r.2.2)).trans ?_
    unfold H costAt weightCost
    gcongr <;> omega
  obtain ⟨c,hne,hc,hz⟩ := siegel_height (mixRow u a t j w M N k) hH hcard hh
  refine ⟨c,hne,hc,fun n hn e he ↦ (hf.twist c).moments ?_⟩
  rw [show k+1-e = k-e+1 by omega]
  apply moments_of_rows
  intro z
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) (hz (⟨n,hn⟩,⟨⟨k-e,by omega⟩,z⟩))
  simp only [atNode,twistRow,Int.cast_mul,mixRow,auxRow,show k-(k-e) = e by omega]
  ring

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- MixedBox

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Finset Matveev
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {K : Type} [Field K] {u : ι → K} {t : ι → ℤ} {j : ι}
    {a : κ → ι → ℕ} {L : ι → ℕ} {D M m n : ℕ} {f : κ → ℤ[X]}

def extDeg (L : ι → ℕ) (D : ℕ) : Option ι → ℕ
  | none => D
  | some i => L i

def extendExp (a : κ → ι → ℕ) (z : κ × ℕ) := extDeg (a z.1) z.2

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
lemma extendExp_inj (ha : Function.Injective a) : Function.Injective (extendExp a) := by
  intro x y h
  exact Prod.ext (ha (funext fun i ↦ congrFun h (some i))) (congrFun h none)

def mixBox (a : κ → ι → ℕ) (f : κ → ℤ[X]) : (Option ι → ℕ) → ℂ :=
  Function.extend (extendExp a) (fun z ↦ ((f z.1).coeff z.2:ℂ)) (fun _ ↦ 0)

omit [Fintype κ] in
lemma ext_mem (hL : ∀ b i, a b i ≤ L i) (z : κ × ℕ) :
    extendExp a z ∈ expBox (extDeg L D) ↔ z.2 ≤ D := by
  rw [expBox,Fintype.mem_piFinset]
  constructor
  · intro h
    exact Nat.le_of_lt_succ (mem_range.mp (h none))
  · rintro h (_|i)
    · exact mem_range.mpr (Nat.lt_succ_of_le h)
    · exact mem_range.mpr (Nat.lt_succ_of_le (hL z.1 i))

omit [Fintype κ] in
lemma mixBox_ne (ha : Function.Injective a) (hL : ∀ b i, a b i ≤ L i)
    (hf : ∀ b, (f b).natDegree ≤ D) (hne : ∃ b, f b ≠ 0) :
    ∃ k ∈ expBox (extDeg L D), mixBox a f k ≠ 0 := by
  obtain ⟨b,hb⟩ := hne
  refine ⟨extendExp a (b,(f b).natDegree),(ext_mem hL _).mpr (hf b), ?_⟩
  rw [mixBox,(extendExp_inj ha).extend_apply]
  exact Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hb)

theorem zeroVal_mixed (σ : K →+* ℂ) (ha : Function.Injective a) (hL : ∀ b i, a b i ≤ L i)
    (hf : ∀ b, (f b).natDegree ≤ D)
    (h : Mixed u univ f (castExp a) t j M n m)
    (μ₀ : ℕ) (μ : ι → ℕ) (hj : μ j = 0) (hμ : μ₀ + ∑ i, μ i < m) :
    zeroVal t j (fun i ↦ σ (u i)^M) (extDeg L D) (mixBox a f) μ₀ μ n = 0 := by
  classical
  unfold zeroVal
  have he := congrArg σ ((h μ₀ (by omega)).multi μ hj (by omega))
  rw [map_sum,map_zero] at he
  replace he := congrArg ((μ₀.factorial:ℂ)*·) he
  rw [mul_zero,mul_sum] at he
  let s := (univ : Finset κ) ×ˢ range (D+1)
  have hmem (z : κ × ℕ) : extendExp a z ∈ expBox (extDeg L D) ↔ z ∈ s := by
    rw [ext_mem hL]
    simp [s]
  rw [← sum_of_injOn (extendExp a) (extendExp_inj ha).injOn
    (fun z hz ↦ (hmem z).2 hz) (g := fun k ↦ mixBox a f k * _ * _ * _ * _) (by
      intro k hk hn
      have hb : ¬∃ z, extendExp a z = k := by
        rintro ⟨z,rfl⟩
        exact hn ⟨z,(hmem z).1 hk,rfl⟩
      rw [mixBox,Function.extend_apply' _ _ _ hb]
      simp) (fun z _ ↦ rfl)]
  rw [Finset.sum_product]
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) he
  simp only [mixBox,(extendExp_inj ha).extend_apply,atNode,map_sum,map_natCast,map_mul,map_node,
    map_prod, map_pow,map_intCast,castExp,direction,special_formula hf,Int.cast_sum,
    Int.cast_pow,Int.cast_mul,Int.cast_natCast,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [extendExp,extDeg,mul_comm (a b j : ℤ) (t _),Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  ring
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- MixedObstruction

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Finset Matveev
noncomputable section
variable {ι κ β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype β]
    {K : Type} [Field K] {u : ι → K} {t : ι → ℤ} {j : ι}
    {a : κ → ι → ℕ} {L : ι → ℕ} {D M m N n : ℕ} {f : κ × β → ℤ[X]}

def collapse (f : κ × β → ℤ[X]) (b : κ) : ℤ[X] := ∑ i, f (b,i)

theorem Mixed.restore (o : ι → ℤ) (hu : ∀ i, u i ≠ 0)
    (h : Mixed u univ f (fun z ↦ castExp a z.1 - o) t j M n m) :
    Mixed u univ (collapse f) (castExp a) t j M n m := by
  intro e he k hk w
  have hv := Moments.restore (a := fun z : κ × β ↦ castExp a z.1) o hu (h e he) k hk w
  rw [Fintype.sum_prod_type] at hv
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) hv
  simp only [atNode,special,collapse,map_sum,eval_finsetSum,Int.cast_sum,sum_mul]

structure MixedSchedule (L : ι → ℕ) (D : ℕ) (x y : ℕ → ℕ) (N m : ℕ) : Prop where
  xmono : ∀ i < Fintype.card ι, x (i + 1) ≤ x i
  ymono : ∀ i < Fintype.card ι, y (i + 1) ≤ y i
  xsum : ∑ i ∈ range (Fintype.card ι + 1), x i < N
  ysum : ∑ i ∈ range (Fintype.card ι + 1), y i < m
  transverse : ∀ ν ≤ Fintype.card ι, ∀ S : Finset (Option ι), S.card = ν + 1 →
      (ν + 1).factorial * ∏ i ∈ S, extDeg L D i <
        (x ν + 1) * (y ν + ν + 1 - (if ν = Fintype.card ι then 1 else 0)).choose
          (ν + 1 - (if ν = Fintype.card ι then 1 else 0))

open Classical in
def MixedBound (t : ι → ℤ) (L : ι → ℕ) (D : ℕ) (x y : ℕ → ℕ) : Prop :=
  ∃ (ν : ℕ) (e : Prop) (l : Fin ν → ι → ℤ), 1 ≤ ν ∧ ν ≤ Fintype.card ι ∧
      LinearIndependent ℤ l ∧ t ∈ Submodule.span ℤ (Set.range l) ∧
      ∀ J : Fin ν ↪ ι, let d := Zero.codim ν e
        (x (d-1) + 1) * (y (d-1) + (d-1)).choose (d-1) *
        (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs ≤
          d.factorial * ((if e then D else 1) * ∏ k, L (J k))

variable [NumberField K] {x y : ℕ → ℕ}

theorem mixed_obstruction (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hM : 0 < M)
    (hj : t j ≠ 0) (ha : Function.Injective a) (hL : ∀ b i, a b i ≤ L i)
    (hf : ∀ z, (f z).natDegree ≤ D) (hne : ∃ b, collapse f b ≠ 0)
    (hs : MixedSchedule L D x y N m) (o : ι → ℤ)
    (h : ∀ n < N, Mixed u univ f (fun z ↦ castExp a z.1 - o) t j M n m) :
    MixedBound t L D x y := by
  classical
  let σ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
  have hϑ (i) : σ (u i)^M ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff σ σ.injective).mpr (hu i))
  have hx := hs.xsum
  have hy := hs.ysum
  have hg (b) : (collapse f b).natDegree ≤ D :=
    natDegree_sum_le_of_forall_le _ _ (fun _ _ ↦ hf _)
  have ho := Zero.obstruction t j hj _ hϑ
    (hi.no_collision σ hM) (extDeg L D) (N-1) (m-1) x y hs.xmono (by omega) hs.ymono
    (by omega) hs.transverse _ (mixBox_ne ha hL hg hne)
    (fun n hn μ₀ μ hμ hμ' ↦ zeroVal_mixed σ ha hL hg ((h n (by omega)).restore o hu)
      μ₀ μ hμ (by omega))
  exact ho
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- FeldmanScale

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Feldman
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Finset Matveev Real
noncomputable section
variable {H D l : ℕ}

lemma factorial_blocks (a H : ℕ) : H.factorial ^ a ∣ (H*a).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

lemma blocks_dvd (H : ℕ) (hl : l ≤ D) :
    H.factorial^(l/H) * (l % H).factorial ∣ D.factorial := by
  refine (mul_dvd_mul_right (factorial_blocks _ _) _).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ?_))
  rwa [Nat.div_add_mod]

def num (k : ℕ) : ℤ[X] := ∏ i ∈ range k, (X + Polynomial.C (i:ℤ))
def block (H D l : ℕ) : ℤ[X] :=
  Polynomial.C (↑(D.factorial / (H.factorial^(l/H) * (l % H).factorial)) : ℤ) *
    (num H ^ (l/H) * num (l % H))

lemma num_map (k : ℕ) : (num k).map (Int.castRingHom ℚ) =
    Polynomial.C (k.factorial:ℚ) * mBinom ℚ k := by
  rw [num,Polynomial.map_prod,mBinom,← mul_assoc,← C_mul,mul_inv_cancel₀
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),C_1,one_mul]
  simp

lemma block_map (H : ℕ) (hl : l ≤ D) :
    (block H D l).map (Int.castRingHom ℚ) = (D.factorial:ℚ) • genBinom ℚ H l := by
  rw [block,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,map_C,num_map,num_map,
    mul_pow,← C_pow,genBinom,smul_eq_C_mul]
  have he : (↑(D.factorial / (H.factorial^(l/H) * (l % H).factorial)) : ℚ) *
      ((H.factorial:ℚ)^(l/H) * ((l % H).factorial:ℚ)) = D.factorial := by
    exact_mod_cast Nat.div_mul_cancel (blocks_dvd H hl)
  rw [eq_intCast,Int.cast_natCast]
  conv_rhs => lhs; rw [← he,C_mul,C_mul]
  ring

lemma block_degree (H : ℕ) (hl : l ≤ D) : (block H D l).natDegree = l := by
  rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective,
    block_map H hl,smul_eq_C_mul,natDegree_C_mul (Nat.cast_ne_zero.mpr
      (Nat.factorial_ne_zero _)),natDegree_genBinom]

lemma block_ne (H : ℕ) (hl : l ≤ D) : block H D l ≠ 0 := by
  intro h
  have he := block_map H hl
  rw [h,Polynomial.map_zero] at he
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : (D.factorial:ℚ) ≠ 0)
    (genBinom_ne_zero H l)) he.symm

variable {κ : Type}

def family (H D : ℕ) (z : κ × Fin (D+1)) : ℤ[X] := block H D z.2.val

lemma family_ne (H : ℕ) {c : κ × Fin (D+1) → ℤ} (hc : c ≠ 0) :
    ∃ b, collapse (twist c (family H D)) b ≠ 0 := by
  classical
  obtain ⟨⟨b,i⟩,hi⟩ := Function.ne_iff.mp hc
  change c (b,i) ≠ 0 at hi
  refine ⟨b,?_⟩
  let s := univ.filter fun j : Fin (D+1) ↦ c (b,j) ≠ 0
  have hs : s.Nonempty := ⟨i,by simp [s,hi]⟩
  let j := s.max' hs
  have hj : c (b,j) ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
  intro h
  have he := congrArg (fun p : ℤ[X] ↦ p.coeff j.val) h
  simp only [collapse,twist,family,finsetSum_coeff,smul_eq_C_mul,coeff_C_mul,coeff_zero] at he
  rw [sum_eq_single j] at he
  · have hne := leadingCoeff_ne_zero.mpr (block_ne H (Nat.le_of_lt_succ j.isLt))
    rw [leadingCoeff,block_degree H (Nat.le_of_lt_succ j.isLt)] at hne
    exact mul_ne_zero hj hne he
  · intro k _ hk
    by_cases hz : c (b,k) = 0
    · rw [hz,zero_mul]
    have hkj : k < j := lt_of_le_of_ne (s.le_max' _ (by simp [s,hz])) hk
    rw [coeff_eq_zero_of_natDegree_lt (by rw [block_degree H (Nat.le_of_lt_succ k.isLt)]; exact hkj),
      mul_zero]
  · simp

lemma local_cost {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    (h : Depth v p r) (D : ℕ) :
    (v (D.factorial:K))⁻¹ ≤ exp (D * loss v p) := by
  rw [← FinitePlace.norm_embedding_eq,map_natCast]
  exact h.factorial_loss D
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Feldman

-- FeldmanSize

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Feldman
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Finset Matveev Real
noncomputable section
variable {H D l N n e : ℕ}

def arch (H D N : ℕ) : ℝ := 1 + H + D * (1 + log (1 + (N:ℝ) / H))

lemma arch_pos (H D N : ℕ) : 0 < arch H D N := by
  have := log_nonneg (show 1 ≤ 1 + (N:ℝ) / H by simp; positivity)
  unfold arch
  positivity

lemma block_value (hH : 1 ≤ H) (hl : l ≤ D) (hn : n < N) (e : ℕ) :
    ‖(hasseDeriv e (genBinom ℂ H l)).eval (n:ℂ)‖ ≤ exp (arch H D N) := by
  have he := sum_genBinom_hasse_le H hH 1 n l
  simp only [norm_one,one_mul,Complex.norm_natCast] at he
  let w := exp 1 * (1 + ((n:ℝ) + 1)/H)
  have hw : 0 < w := by unfold w; positivity
  have hv := (single_le_sum (f := fun i ↦
    (∑ j ∈ range (i+1), (1+1:ℝ)^j * ‖(hasseDeriv j (genBinom ℂ H i)).eval (n:ℂ)‖) /
      w^i) (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_self l))).trans he
  by_cases hel : l < e
  · have hz : hasseDeriv e (genBinom ℂ H l) = 0 := by
      ext i
      rw [hasseDeriv_coeff,coeff_eq_zero_of_natDegree_lt (by rw [natDegree_genBinom]; omega),
        mul_zero,coeff_zero]
    rw [hz,eval_zero,norm_zero]
    exact (exp_pos _).le
  have hv' := (div_le_iff₀ (pow_pos hw l)).mp hv
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1+1)
    (n := e))).trans ((single_le_sum (f := fun j ↦
      (1+1:ℝ)^j * ‖(hasseDeriv j (genBinom ℂ H l)).eval (n:ℂ)‖)
      (fun _ _ ↦ by positivity) (mem_range.mpr (by omega : e < l+1))).trans (hv'.trans ?_))
  have h2 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have ht : exp 1 / (exp 1 - 1) ≤ exp 1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hN : (n:ℝ) + 1 ≤ N := by exact_mod_cast hn
  have hy : 1 ≤ 1+(N:ℝ)/H := by simp; positivity
  have hy0 : 0 < 1+(N:ℝ)/H := by positivity
  have he1 : (H:ℝ) / exp 1 ≤ H := div_le_self (by positivity) (by linarith)
  have hw' : w^l ≤ (exp 1 * (1+(N:ℝ)/H))^D := by
    refine (pow_le_pow_left₀ hw.le ?_ l).trans (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (by linarith) hy) hl)
    unfold w
    gcongr
  rw [arch,exp_add,exp_add,exp_nat_mul,exp_add,exp_log hy0]
  exact mul_le_mul (mul_le_mul ht (exp_le_exp.mpr he1) (by positivity) (by positivity))
    hw' (by positivity) (by positivity)

lemma rational_value (H l n e : ℕ) :
    (↑((hasseDeriv e (genBinom ℚ H l)).eval (n:ℚ)):ℂ) =
      (hasseDeriv e (genBinom ℂ H l)).eval (n:ℂ) := by
  have hb : (genBinom ℚ H l).map (algebraMap ℚ ℂ) = genBinom ℂ H l := by
    simp [genBinom,mBinom,Polynomial.map_mul,Polynomial.map_prod]
  rw [← hb,hasseDeriv_map,show (n:ℂ) = algebraMap ℚ ℂ (n:ℚ) by simp,eval_map_apply]
  rfl
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Feldman

-- FeldmanDenom

/-
SPDX-License-Identifier: Apache-2.0
Adapted from LcmHasse.lean in lean-matveev-theorem v0.2.0
by Javier Cobos del Álamo and the lean-matveev-theorem contributors.
https://github.com/jcobosmeta/lean-matveev-theorem
Headers localized.
-/




/-!
# Denominators of the Hasse derivatives of `Δ(z, l, H)`

The algebraic half of [M] Lemma 8.1 (8.2): with `L = lcm(1, …, H)`, the number
`L^m (1/m!)Δ^{(m)}(x, l, H)` is an integer for all `x ∈ ℤ` (`lcm_pow_mul_hasseDeriv`).

Let `S_L` be the subring of the `p ∈ ℚ[X]` with `p(LX) ∈ ℤ[X]`, i.e. `L^m coeff_m(p) ∈ ℤ` for all
`m`. The `m`-th Hasse derivative at `x` is the `m`-th coefficient of `p(X + x)`, so it is enough
that `Δ(X + x, k) ∈ S_L` for `k ≤ H`.
* `x = 0`: `Δ(X, k + 1) = (X/(k + 1)) ∏_{i<k} (1 + X/(i + 1))`, and each factor is in `S_L`.
* `x → x ± 1`: `Δ(X + 1, k + 1) − Δ(X, k + 1) = Δ(X + 1, k)`, by induction on `k`.
-/


open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open Finset

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Matveev

namespace LcmHasse
def intervalLCM (H : ℕ) := (Icc 1 H).lcm id

lemma intervalLCM_pos (H : ℕ) : 0 < intervalLCM H := by
  rw [intervalLCM, Nat.pos_iff_ne_zero, Ne, Finset.lcm_eq_zero_iff]
  simp

/-- The subring of the `p ∈ ℚ[X]` with `p(LX) ∈ ℤ[X]`. -/
noncomputable def S (L : ℚ) : Subring ℚ[X] :=
  (mapRingHom (Int.castRingHom ℚ)).range.comap (compRingHom (Polynomial.C L * X))

lemma mem_S {L : ℚ} {p : ℚ[X]} :
    p ∈ S L ↔ ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = p.comp (Polynomial.C L * X) := by
  simp [S, Subring.mem_comap, RingHom.mem_range]

/-- `1 + X/i ∈ S_L` and `X/i ∈ S_L` if `i ∣ L`. -/
lemma C_inv_mul_X_mem {L : ℕ} {i : ℕ} (hi : i ≠ 0) (h : i ∣ L) :
    Polynomial.C ((i : ℚ)⁻¹) * X ∈ S (L : ℚ) := by
  obtain ⟨t, rfl⟩ := h
  refine mem_S.mpr ⟨Polynomial.C (t : ℤ) * X, ?_⟩
  have hi' : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, Polynomial.map_mul, map_C, map_X]
  congr 2
  rw [Nat.cast_mul, inv_mul_cancel_left₀ hi', eq_intCast, Int.cast_natCast]

/-- `Δ(X, k + 1) = (X/(k + 1)) ∏_{i<k} (1 + X/(i + 1))`. -/
lemma mBinom_succ (k : ℕ) : mBinom ℚ (k + 1) =
    Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * X * ∏ i ∈ range k, (1 + Polynomial.C (((i + 1 : ℕ) : ℚ)⁻¹) * X) := by
  have hfac : ∀ i : ℕ, (1 + Polynomial.C (((i + 1 : ℕ) : ℚ)⁻¹) * X : ℚ[X]) =
      Polynomial.C (((i + 1 : ℕ) : ℚ)⁻¹) * (X + Polynomial.C (((i + 1 : ℕ) : ℚ))) := fun i ↦ by
    have : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    rw [mul_add, ← C_mul, inv_mul_cancel₀ this, C_1, add_comm]
  rw [mBinom, prod_range_succ', prod_congr rfl fun i _ ↦ hfac i, prod_mul_distrib, ← map_prod,
    prod_inv_distrib]
  have h1 : (∏ i ∈ range k, ((i + 1 : ℕ) : ℚ)) = (k.factorial : ℚ) := by
    rw [← Finset.prod_range_add_one_eq_factorial k]
    push_cast
    rfl
  rw [h1, Nat.factorial_succ, Nat.cast_mul, mul_inv, C_mul]
  simp only [Nat.cast_zero, C_0, add_zero]
  ring

lemma mBinom_mem {H k : ℕ} (hk : k ≤ H) : mBinom ℚ k ∈ S (intervalLCM H : ℚ) := by
  have hdvd : ∀ i, i + 1 ≤ H → i + 1 ∣ intervalLCM H := fun i hi ↦
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨Nat.succ_pos i, hi⟩)
  rcases k with _ | k
  · simp [mBinom]
  · rw [mBinom_succ]
    refine mul_mem (C_inv_mul_X_mem (Nat.succ_ne_zero k) (hdvd k hk))
      (prod_mem fun i hi ↦ add_mem (one_mem _) (C_inv_mul_X_mem (Nat.succ_ne_zero i) (hdvd i ?_)))
    have := mem_range.mp hi
    omega

/-- `Δ(X + w + 1, k + 1) = Δ(X + w, k + 1) + Δ(X + w + 1, k)`. -/
lemma taylor_add_one (k : ℕ) (w : ℚ) : taylor (w + 1) (mBinom ℚ (k + 1)) =
    taylor w (mBinom ℚ (k + 1)) + taylor (w + 1) (mBinom ℚ k) := by
  rw [taylor_mBinom, taylor_mBinom, taylor_mBinom, prod_range_succ, prod_range_succ']
  have hP : ∏ i ∈ range k, (X + Polynomial.C (w + ((i + 1 : ℕ) : ℚ)) : ℚ[X]) =
      ∏ i ∈ range k, (X + Polynomial.C (w + 1 + (i : ℚ))) :=
    prod_congr rfl fun i _ ↦ by push_cast; rw [add_right_comm, add_assoc w]
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hf : (Polynomial.C ((k.factorial : ℚ)⁻¹) : ℚ[X]) =
      Polynomial.C (((k + 1).factorial : ℚ)⁻¹) * Polynomial.C ((k + 1 : ℕ) : ℚ) := by
    rw [← C_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hk,
      one_mul]
  rw [hP, hf]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, map_add, map_one]
  ring

lemma taylor_mBinom_mem {H k : ℕ} (hk : k ≤ H) (x : ℤ) :
    taylor (x : ℚ) (mBinom ℚ k) ∈ S (intervalLCM H : ℚ) := by
  induction k generalizing x with
  | zero => simp [mBinom]
  | succ k ih =>
    induction x using Int.induction_on with
    | zero => simpa using mBinom_mem hk
    | succ i hi =>
      have h := ih (by omega) ((i : ℤ) + 1)
      push_cast at hi h ⊢
      rw [taylor_add_one]
      exact add_mem hi h
    | pred i hi =>
      have h := ih (by omega) (-(i : ℤ))
      have e := taylor_add_one k (-(i : ℚ) - 1)
      rw [sub_add_cancel] at e
      push_cast at hi h ⊢
      rw [eq_sub_of_add_eq e.symm]
      exact sub_mem hi h

/-- **The algebraic half of [M] (8.2)**: `lcm(1, …, H)^m` clears the `m`-th Hasse derivative of
`Δ(z, l, H)` at every integer. -/
theorem lcm_pow_mul_hasseDeriv {H : ℕ} (hH : 1 ≤ H) (l m : ℕ) (x : ℤ) :
    ∃ k : ℤ, (intervalLCM H : ℚ) ^ m * (hasseDeriv m (genBinom ℚ H l)).eval (x : ℚ) = k := by
  have h : taylor (x : ℚ) (genBinom ℚ H l) ∈ S (intervalLCM H : ℚ) := by
    rw [genBinom, taylor_mul, ← taylorAlgHom_apply, map_pow, taylorAlgHom_apply]
    exact mul_mem (pow_mem (taylor_mBinom_mem le_rfl x) _)
      (taylor_mBinom_mem (Nat.mod_lt l hH).le x)
  obtain ⟨q, hq⟩ := mem_S.mp h
  refine ⟨q.coeff m, ?_⟩
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff m) hq
  simp only [coeff_map, comp_C_mul_X_coeff, taylor_coeff, eq_intCast] at hc
  rw [hc, mul_comm]

end LcmHasse

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Matveev

-- FeldmanRows

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Feldman
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Finset Matveev Real LcmHasse
noncomputable section
variable {H D l N n m e : ℕ} {κ : Type}

lemma integral (hH : 1 ≤ H) (n e l : ℕ) :
    ∃ z : ℤ, (intervalLCM H:ℚ)^e * (hasseDeriv e (genBinom ℚ H l)).eval (n:ℚ) = z := by
  simpa only [Int.cast_natCast] using lcm_pow_mul_hasseDeriv hH l e (n:ℤ)

def rows (hH : 1 ≤ H) (D n e : ℕ) (z : κ × Fin (D+1)) : ℤ :=
  (integral hH n e z.2.val).choose

theorem family_cleared (hH : 1 ≤ H) (D : ℕ) :
    Cleared (family (κ := κ) H D) D.factorial (fun e ↦ intervalLCM H ^ e) (rows hH D) := by
  refine ⟨Nat.factorial_pos _,fun e ↦ pow_pos (intervalLCM_pos H) _,fun n i z ↦ ?_⟩
  have he := congrArg (fun q : ℚ[X] ↦ (hasseDeriv i q).eval ((Int.castRingHom ℚ) (n:ℤ)))
    (block_map H (Nat.le_of_lt_succ z.2.isLt))
  simp only [hasseDeriv_map,eval_map_apply,map_smul,eval_smul,smul_eq_mul] at he
  simp only [eq_intCast,
    Int.cast_natCast] at he
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_pow,rows,special,family,he,
    ← (integral hH n i z.2.val).choose_spec]
  ring

def fee (H D N m : ℕ) := arch H D N + m * log (intervalLCM H)
def limit (H D N m : ℕ) := ⌈exp (fee H D N m)⌉₊

lemma fee_pos (H D N m : ℕ) : 0 < fee H D N m := by
  exact add_pos_of_pos_of_nonneg (arch_pos _ _ _) (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))

lemma limit_pos (H D N m : ℕ) : 1 ≤ limit H D N m := Nat.ceil_pos.mpr (exp_pos _)

lemma limit_log (H D N m : ℕ) : log (limit H D N m) ≤ fee H D N m + 1 := by
  have he := fee_pos H D N m
  have ht : 1 ≤ exp (fee H D N m) := one_le_exp_iff.mpr he.le
  have hn : (↑(limit H D N m):ℝ) ≤ exp (fee H D N m + 1) := by
    rw [exp_add]
    refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
    nlinarith [add_one_le_exp 1]
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr (limit_pos _ _ _ _))).mpr hn

lemma rows_bound (hH : 1 ≤ H) (hn : n < N) (he : e ≤ m) (z : κ × Fin (D+1)) :
    |(rows hH D n e z:ℝ)| ≤ limit H D N m := by
  have hr := congrArg (fun x : ℚ ↦ (x:ℂ)) (integral hH n e z.2.val).choose_spec
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_intCast,rational_value] at hr
  rw [show |(rows hH D n e z:ℝ)| = ‖(rows hH D n e z:ℂ)‖ by simp,rows,← hr,
    norm_mul,norm_pow,Complex.norm_natCast]
  refine le_trans ?_ (Nat.le_ceil _)
  rw [fee,exp_add,mul_comm,exp_nat_mul,exp_log (Nat.cast_pos.mpr (intervalLCM_pos _))]
  exact mul_le_mul (block_value hH (Nat.le_of_lt_succ z.2.isLt) hn e)
    (pow_le_pow_right₀ (by exact_mod_cast intervalLCM_pos H) he) (by positivity) (by positivity)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Feldman

-- FeldmanGrowth

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Feldman
open Matveev.LcmHasse Real

lemma log_lcm (H : ℕ) : log (intervalLCM H) ≤ 6 * H := by
  change log (Nat.lcmUpto H) ≤ _
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  refine (Chebyshev.psi_le_const_mul_self (by positivity)).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma log_limit_scaled (H D N m a : ℕ) (ha : 0 < a) :
    log (limit (H*a) (D*a) (N*a) m) ≤
      (a:ℝ) * (1 + arch H D N + m * (6*H)) := by
  refine (limit_log _ _ _ _).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (log_lcm (H*a)) (Nat.cast_nonneg m (α := ℝ))
  unfold fee arch
  push_cast at *
  rw [mul_div_mul_right _ _ (by positivity : (a:ℝ) ≠ 0)]
  linarith [show (1:ℝ) ≤ a by exact_mod_cast ha]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Feldman

-- FullSlice

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Finset NumberField
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → K} {L : ι → ℕ}

def Capacity (u : ι → K) (L : ι → ℕ) (J : ℕ) : Prop :=
  (J-1) * ((orderWidth v u L + 1) * (normQ v - 1)) < ∏ i, (L i + 1) ∨
    (∀ i, v (1-u i) < 1) ∧ J ≤ ∏ i, (L i+1)

lemma principal_mul {x y : K} (hx : v (1-x) < 1) (hy : v (1-y) < 1) : v (1-x*y) < 1 := by
  rw [show 1-x*y = (1-x)+x*(1-y) by ring]
  refine (FinitePlace.add_le v _ _).trans_lt (max_lt hx ?_)
  rw [map_mul,unit_of_close v hx,one_mul]
  exact hy

lemma principal_prod (u : ι → K) (h : ∀ i, v (1-u i) < 1) (S : Finset ι) :
    v (1-∏ i ∈ S, u i) < 1 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact principal_mul v (h i) ih

lemma principal_nat {x : K} (hx : v (1-x) < 1) (n : ℕ) : v (1-x^n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact principal_mul v ih hx

theorem capacity_slice (hu : ∀ i, u i ≠ 0) {J : ℕ} (hJ : 0 < J) (h : Capacity v u L J) :
    ∃ (a : Fin J → ι → ℕ) (o : ι → ℕ), Function.Injective a ∧
      (∀ b i, a b i ≤ L i) ∧ (∀ i, o i ≤ L i) ∧
      ∀ b, v (1 - ∏ i, u i ^ (castExp a b i - (o i:ℤ))) < 1 := by
  classical
  rcases h with h|⟨hv,h⟩
  · exact box_slice v hu hJ h
  let S := Fintype.piFinset fun i ↦ range (L i + 1)
  have hS : Fintype.card ↥S = ∏ i, (L i+1) := by simp [S,Fintype.card_piFinset]
  obtain ⟨g,hg,_⟩ := common_fiber (fun _ : S ↦ ()) (J := J) (by rw [hS];simp;omega)
  refine ⟨fun i ↦ (g i).val,0,Subtype.val_injective.comp hg,fun b i ↦
    Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp (g b).property i)),
    fun _ ↦ Nat.zero_le _,fun b ↦ ?_⟩
  simp only [castExp,Pi.zero_apply,Nat.cast_zero,sub_zero,zpow_natCast]
  exact principal_prod v _ (fun i ↦ principal_nat v (hv i) ((g b).val i)) univ

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
