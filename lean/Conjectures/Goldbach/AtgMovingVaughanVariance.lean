import Mathlib
import Conjectures.Goldbach.AtgMovingMinorVariance
import Conjectures.Goldbach.AtgDyadicDiagonal
import Conjectures.Goldbach.Davenport1937UniformMobiusExponentialSum
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace VaryVaughan
open Finset Real Filter AtgDiag MeasureTheory ArithmeticFunction
open Conjectures.Goldbach Conjectures.Goldbach.AnalyticLargeSieve_aux

def B (m x : ℕ) := ∑ e ∈ x.divisors.filter (cut m < ·), a m (x/e) * vonMangoldt e
def count (m x : ℕ) := ∑ e ∈ x.divisors.filter (cut m < ·),
  ((((x/e).divisors.filter (cut m < ·)).card:ℝ) * vonMangoldt e)
def weight (m y : ℕ) : ℝ :=
  if m < 3*y ∧ 3*y < 2*m ∧ 1 < y ∧ m < y.minFac^5 then lam y else 0
def poly (X : ℕ) (b : ℕ → ℝ) (t : ℝ) :=
  ∑ x ∈ Icc 1 X, (b x:ℂ)*Ex (x*t)
def A (X m : ℕ) := poly X (B m)
def Z (X m : ℕ) := poly X (weight m)
def product (X m : ℕ) (t : ℝ) := A X m t * Z X m t
def value (X m i : ℕ) := TypeTwoDiagonal.coefficient Set.univ (product X m) i
def I₂ (m : ℕ) := ∑ x ∈ R m, ∑ e ∈ x.divisors.filter (cut m < ·),
  a m (x/e) * vonMangoldt e * lam (m-x) / l m

theorem poly_cont (X : ℕ) (b : ℕ → ℝ) : Continuous (poly X b) := by
  unfold poly Ex
  fun_prop

theorem prod_cont (X m : ℕ) : Continuous (product X m) :=
  (poly_cont X _).mul (poly_cont X _)

theorem div_sum {M : Type} [AddCommMonoid M] (X : ℕ) (f : ℕ → ℕ → M) :
    (∑ x ∈ Icc 1 X, ∑ e ∈ x.divisors, f x e) =
      ∑ e ∈ Icc 1 X, ∑ j ∈ Icc 1 (X/e), f (e*j) e := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,p.1/p.2⟩) (fun p _ => ⟨p.1*p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,e⟩ hp
    obtain ⟨hx,he⟩ := mem_sigma.mp hp
    have he1 := Nat.pos_of_mem_divisors he
    have hex := Nat.divisor_le he
    have hxX := (mem_Icc.mp hx).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨he1,hex.trans hxX⟩,mem_Icc.mpr
      ⟨(Nat.le_div_iff_mul_le he1).mpr (by simpa using hex),Nat.div_le_div_right hxX⟩⟩
  · rintro ⟨e,j⟩ hp
    obtain ⟨he,hj⟩ := mem_sigma.mp hp
    obtain ⟨he1,_⟩ := mem_Icc.mp he
    obtain ⟨hj1,hjX⟩ := mem_Icc.mp hj
    have hpos : 0 < e*j := Nat.mul_pos he1 hj1
    have hub : e*j ≤ X := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le he1).mp hjX
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos,hub⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hpos.ne'⟩⟩
  · rintro ⟨x,e⟩ hp
    have he := (mem_sigma.mp hp).2
    dsimp
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)]
  · rintro ⟨e,j⟩ hp
    have he := (mem_Icc.mp (mem_sigma.mp hp).1).1
    dsimp
    rw [Nat.mul_div_cancel_left _ he]
  · rintro ⟨x,e⟩ hp
    have he := (mem_sigma.mp hp).2
    dsimp
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)]

theorem div_flip {M : Type} [AddCommMonoid M] (x : ℕ) (f : ℕ → M) :
    (∑ k ∈ x.divisors, f k) = ∑ j ∈ x.divisors, f (x/j) := by
  have h (d : ℕ) (hd : d ∈ x.divisors) : x/d ∈ x.divisors := by
    obtain ⟨hd,hx⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨⟨d,(Nat.div_mul_cancel hd).symm⟩,hx⟩
  have h' (d : ℕ) (hd : d ∈ x.divisors) : x/(x/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp hd).2
  exact sum_bij' (fun d _ => x/d) (fun d _ => x/d) h h h' h' (fun d hd => by rw [h' d hd])

theorem div_swap {M : Type} [AddCommMonoid M] (X : ℕ) (f : ℕ → ℕ → M) :
    (∑ x ∈ Icc 1 X, ∑ e ∈ x.divisors, f x e) =
      ∑ j ∈ Icc 1 X, ∑ e ∈ Icc 1 (X/j), f (j*e) e := by
  simp_rw [fun x => div_flip x (f x)]
  rw [div_sum]
  refine sum_congr rfl fun j hj => sum_congr rfl fun e _ => ?_
  rw [Nat.mul_div_cancel_left _ (mem_Icc.mp hj).1]

theorem div_filter {M : Type} [AddCommMonoid M] (X u : ℕ) (f : ℕ → ℕ → M) :
    (∑ x ∈ Icc 1 X, ∑ e ∈ x.divisors.filter (u < ·), f x e) =
      ∑ j ∈ Icc 1 X, ∑ e ∈ Ioc u (X/j), f (j*e) e := by
  simp_rw [sum_filter]
  rw [div_swap]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  congr 1
  ext e
  simp
  omega

end VaryVaughan
end

noncomputable section
namespace VaryVaughan
open Finset Real Filter AtgDiag MeasureTheory ArithmeticFunction
open Conjectures.Goldbach Conjectures.Goldbach.AnalyticLargeSieve_aux

def muSum (u K : ℕ) (t : ℝ) :=
  ∑ k ∈ Ioc u K, (moebius k : ℂ) * Ex (k*t)

def Dav (n : ℕ) := ∀ m : ℕ, n ≤ m → ∀ K : ℕ, ∀ t : ℝ,
  ‖muSum (cut m) K t‖ ≤ (K:ℝ) / l n^14

structure Large (n : ℕ) : Prop where
  big : 10000 ≤ n
  log : 10000 ≤ l n
  dav : Dav n

variable {m n u K : ℕ}

theorem cut_mono (h : n ≤ m) : cut n ≤ cut m :=
  Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt h)

theorem cut_log (hn : 10000 ≤ n) (hk : cut n ≤ K) : 3 ≤ K ∧ l n ≤ 8*l K := by
  have hk1 : 3 ≤ K := le_trans (Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by decide)) : 3 ≤ cut 10000) ((cut_mono hn).trans hk)
  have hh : n < (K+1)^4 := by
    rw [show 4 = 2*2 from rfl,pow_mul,← Nat.sqrt_lt',← Nat.sqrt_lt']
    exact Nat.lt_succ_of_le hk
  have h8 : n ≤ K^8 := by
    refine hh.le.trans ?_
    rw [show 8 = 2*4 from rfl,pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) 4
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv := Real.log_le_log hp (show (n:ℝ) ≤ (K:ℝ)^8 by exact_mod_cast h8)
  rw [Real.log_pow,Nat.cast_ofNat] at hv
  exact ⟨hk1,hv⟩

theorem dav_input : ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 3 ≤ K → ∀ t : ℝ,
    ‖muSum 0 K t‖ ≤ C * K / l K^16 := by
  obtain ⟨C,hC,h⟩ := Davenport1937UniformMobiusExponentialSum 16 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro K hk t
  have hv := h K t (by exact_mod_cast hk)
  rw [Nat.floor_natCast,show (16:ℝ) = ((16:ℕ):ℝ) from rfl,Real.rpow_natCast] at hv
  have he (k : ℕ) : Ex (k*t) = Complex.exp (2 * (π:ℂ) * Complex.I * ((t*k:ℝ):ℂ)) := by
    unfold Ex
    congr 1
    push_cast
    ring
  unfold muSum l
  rw [show Ioc 0 K = Icc 1 K by ext; simp; omega]
  simp_rw [he]
  exact hv

theorem large_eventually : ∀ᶠ n : ℕ in atTop, Large n := by
  obtain ⟨C,hC,h⟩ := dav_input
  have hl : Tendsto l atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (10000:ℕ),hl.eventually_ge_atTop 10000,
    hl.eventually_ge_atTop (2*C*8^16)] with n hn hL hC'
  refine ⟨hn,hL,?_⟩
  intro m hm K t
  have hp : 0 < l n := by linarith
  by_cases hk : cut m ≤ K
  · have hu (j : ℕ) (hj : cut m ≤ j) :
        ‖muSum 0 j t‖ ≤ (j:ℝ)/(2*l n^14) := by
      obtain ⟨hj1,hj2⟩ := cut_log hn ((cut_mono hm).trans hj)
      have hj0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hjl : 0 < l j := by linarith
      have hh : 2*C*8^16*l n^14 ≤ l n^16 := by
        have hh1 : 2*C*8^16 ≤ l n^2 := by nlinarith only [hC',hL]
        exact (mul_le_mul_of_nonneg_right hh1 (pow_nonneg hp.le 14)).trans_eq (by ring)
      have hv := hh.trans (pow_le_pow_left₀ hp.le hj2 16)
      refine (h j hj1 t).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have ht : 2*C*l n^14 ≤ l j^16 := by
        rw [mul_pow] at hv
        linarith only [hv]
      linarith only [mul_le_mul_of_nonneg_right ht hj0.le]
    have ht : muSum (cut m) K t = muSum 0 K t - muSum 0 (cut m) t := by
      apply eq_sub_of_add_eq
      rw [add_comm]
      exact sum_Ioc_consecutive _ (Nat.zero_le _) hk
    rw [ht]
    have hu' := (hu _ le_rfl).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))
    refine (norm_sub_le _ _).trans ((add_le_add (hu _ hk) hu').trans_eq ?_)
    field_simp
    ring
  · rw [muSum,Ioc_eq_empty_of_le (not_le.mp hk).le,sum_empty,norm_zero]
    positivity

theorem Large.pos (h : Large n) : 0 < n := by linarith [h.big]
theorem Large.nr (h : Large n) : (0:ℝ) < n := by exact_mod_cast h.pos
theorem Large.lp (h : Large n) : 0 < l n := by linarith [h.log]

theorem Large.log2 (h : Large n) : l (2*n) ≤ 2*l n := by
  unfold l
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) h.nr.ne']
  change Real.log 2 + l n ≤ 2*l n
  linarith [Real.log_two_lt_d9,h.log]

theorem Large.log_mono (h : Large n) (hm : n ≤ m) : l n ≤ l m :=
  Real.log_le_log h.nr (by exact_mod_cast hm)

theorem Large.log_ub (h : Large n) (hm : m ≤ 2*n) (hm1 : 1 ≤ m) : l m ≤ 2*l n :=
  (Real.log_le_log (by exact_mod_cast hm1 : (0:ℝ) < m) (Nat.cast_le.mpr hm)).trans h.log2

theorem harm (h : Large n) (hm : m ≤ 2*n) :
    (∑ k ∈ Icc 1 m, (1:ℝ)/k) ≤ 3*l n := by
  have hsum := SingleNMajorMainAndSieveL2Aux.harmonic_sum_le_log_add_one (2*n)
    (by linarith [h.big])
  refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hm)
    (fun _ _ _ => by positivity)).trans (hsum.trans ?_)
  change l (2*n) + 1 ≤ _
  linarith [h.log,h.log2]

end VaryVaughan
end

noncomputable section
namespace VaryVaughan
open Finset Real Filter AtgDiag MeasureTheory ArithmeticFunction
open Conjectures.Goldbach Conjectures.Goldbach.AnalyticLargeSieve_aux

def inner (m M e : ℕ) (t : ℝ) :=
  ∑ d ∈ Icc 1 M, (a m d:ℂ)*Ex (((e*d:ℕ):ℝ)*t)
def limit (n : ℕ) := (n:ℝ)/l n^10

variable {m n M : ℕ}

theorem inner_swap (m M e : ℕ) (t : ℝ) :
    inner m M e t = ∑ j ∈ Icc 1 M, muSum (cut m) (M/j) (e*j*t) := by
  unfold inner a
  simp_rw [Complex.ofReal_sum,Complex.ofReal_intCast,sum_mul]
  rw [div_filter]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  push_cast
  congr 2
  ring

theorem outer_swap (X m : ℕ) (t : ℝ) :
    A X m t = ∑ e ∈ Icc 1 X, if cut m < e then (vonMangoldt e:ℂ)*inner m (X/e) e t else 0 := by
  unfold A poly B
  simp_rw [Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,sum_filter]
  rw [div_sum]
  refine sum_congr rfl fun e he => ?_
  by_cases hc : cut m < e
  · rw [ite_eq_left hc,inner,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [ite_eq_left hc,Nat.mul_div_cancel_left _ (mem_Icc.mp he).1]
    ring
  · simp [hc]

theorem hyp_sum (h : Large n) (hm : M ≤ 2*n) :
    (∑ j ∈ Icc 1 M, ((M/j:ℕ):ℝ)) ≤ (M:ℝ)*(3*l n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harm h hm) (Nat.cast_nonneg M))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj0 : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hj0]
  exact_mod_cast Nat.div_mul_le_self M j

theorem inner_bound (h : Large n) (hm : n ≤ m) (hM : M ≤ 2*n) (e : ℕ) (t : ℝ) :
    ‖inner m M e t‖ ≤ M*(3*l n)/l n^14 := by
  rw [inner_swap]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => h.dav m hm (M/j) (e*j*t))).trans ?_)
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hyp_sum h hM) (by positivity)

theorem limit_pos (h : Large n) : 0 < limit n :=
  div_pos h.nr (pow_pos h.lp _)

theorem A_bound (h : Large n) (hm : n ≤ m) (t : ℝ) :
    ‖A (2*n) m t‖ ≤ limit n := by
  have hl := h.lp
  have hn := h.nr
  rw [outer_swap]
  refine (norm_sum_le _ _).trans ?_
  have he (e : ℕ) (he : e ∈ Icc 1 (2*n)) :
      ‖if cut m < e then (vonMangoldt e:ℂ)*inner m (2*n/e) e t else 0‖ ≤
      (2*l n*(3*l n)/l n^14)*((2*n/e:ℕ):ℝ) := by
    split
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
      obtain ⟨he1,he2⟩ := mem_Icc.mp he
      refine (mul_le_mul (vonMangoldt_le_log.trans (h.log_ub he2 he1))
        (inner_bound h hm (Nat.div_le_self _ _) e t) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    · rw [norm_zero]
      positivity
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hyp_sum h le_rfl) (by positivity)).trans ?_
  unfold limit
  push_cast
  field_simp
  linarith only [h.log]

end VaryVaughan
end

noncomputable section
namespace VaryVaughan
open Finset Real Filter AtgDiag MeasureTheory ArithmeticFunction
open Conjectures.Goldbach.AnalyticLargeSieve_aux

def C (X m : ℕ) := ∑ x ∈ Icc 1 X, count m x

variable {n m M i j : ℕ}

theorem C_nn (X m : ℕ) : 0 ≤ C X m :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg

theorem div_card (h : Large n) (hm : M ≤ 2*n) :
    (∑ x ∈ Icc 1 M, (x.divisors.card:ℝ)) ≤ (M:ℝ)*(3*l n) := by
  have hd := div_sum M (fun _ _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at hd
  rw [hd]
  exact hyp_sum h hm

theorem C_bound (h : Large n) (m : ℕ) :
    C (2*n) m ≤ 36*n*l n^3 := by
  have hl := h.lp
  have hc (x : ℕ) (hx : x ∈ Icc 1 (2*n)) :
      count m x ≤ ∑ e ∈ x.divisors, ((x/e).divisors.card:ℝ) * (2*l n) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun e _ _ => mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg)).trans ?_
    refine sum_le_sum fun e he => ?_
    have h1 := Nat.pos_of_mem_divisors he
    have h2 := (Nat.divisor_le he).trans (mem_Icc.mp hx).2
    exact mul_le_mul (Nat.cast_le.mpr (card_filter_le _ _))
      (vonMangoldt_le_log.trans (h.log_ub h2 h1)) vonMangoldt_nonneg (Nat.cast_nonneg _)
  refine (sum_le_sum hc).trans ?_
  rw [div_sum]
  have he (e : ℕ) (he : e ∈ Icc 1 (2*n)) :
      (∑ j ∈ Icc 1 (2*n/e), (((e*j/e).divisors.card:ℝ) * (2*l n))) ≤
      ((2*n/e:ℕ):ℝ) * (3*l n) * (2*l n) := by
    simp_rw [Nat.mul_div_cancel_left _ (mem_Icc.mp he).1,← sum_mul]
    exact mul_le_mul_of_nonneg_right (div_card h (Nat.div_le_self _ _)) (by positivity)
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul,← sum_mul]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hyp_sum h le_rfl) (by positivity)) (by positivity)).trans_eq ?_
  push_cast
  ring

theorem a_card (m d : ℕ) :
    |a m d| ≤ ((d.divisors.filter (cut m < ·)).card:ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun k _ => ?_)).trans_eq ?_
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
  · simp

theorem a_diff (h : i ≤ j) (d : ℕ) :
    |a j d-a i d| ≤ ((d.divisors.filter (cut i < ·)).card:ℝ) -
      (d.divisors.filter (cut j < ·)).card := by
  have hs : d.divisors.filter (cut j < ·) ⊆ d.divisors.filter (cut i < ·) :=
    fun _ hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,(cut_mono h).trans_lt (mem_filter.mp hk).2⟩
  unfold a
  rw [abs_sub_comm,← sum_sdiff_eq_sub hs,← Nat.cast_sub (card_le_card hs),← card_sdiff_of_subset hs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun k _ => ?_)).trans_eq ?_
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
  · simp

theorem B_diff (h : i ≤ j) (x : ℕ) : |B j x-B i x| ≤ count i x-count j x := by
  unfold B count
  simp_rw [sum_filter]
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  have hv : 0 ≤ vonMangoldt e := vonMangoldt_nonneg
  by_cases hj : cut j < e
  · have hi := (cut_mono h).trans_lt hj
    simp only [ite_eq_left hj,ite_eq_left hi,← sub_mul,abs_mul,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_right (a_diff h _) hv
  · by_cases hi : cut i < e
    · simp only [hj,hi,ite_false,ite_true,zero_sub,abs_neg,abs_mul,abs_of_nonneg hv,sub_zero]
      exact mul_le_mul_of_nonneg_right (a_card _ _) hv
    · simp [hj,hi]

theorem A_diff (X : ℕ) (h : i ≤ j) (t : ℝ) :
    ‖A X j t-A X i t‖ ≤ C X i-C X j := by
  unfold A poly C
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul,norm_mul,norm_Ex,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact B_diff h x

theorem C_anti (X : ℕ) : Antitone (C X) := by
  intro i j h
  exact sub_nonneg.mp ((norm_nonneg _).trans (A_diff X h 0))

end VaryVaughan
end

noncomputable section
namespace VaryVaughan
open Finset Real Filter AtgDiag MeasureTheory
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open TypeTwoDiagonal (unitMeasure)

def stage (m y : ℕ) : ℝ :=
  if 3*y < 2*m then (if m < 3*y ∧ 1 < y ∧ m < y.minFac^5 then 1 else 2) else 0
def V (X m : ℕ) := ∑ y ∈ Icc 1 X, stage m y

variable {i j : ℕ}

theorem V_nn (X m : ℕ) : 0 ≤ V X m := by
  exact sum_nonneg (fun y _ => by unfold stage; split_ifs <;> norm_num)

theorem V_bound (X m : ℕ) : V X m ≤ 2*X := by
  refine (sum_le_sum (s := Icc 1 X) (f := stage m) (g := fun _ => (2:ℝ)) (fun y _ => ?_)).trans_eq ?_
  · unfold stage; split_ifs <;> norm_num
  · simp [Nat.card_Icc,mul_comm]

theorem lam_sq (y : ℕ) : (lam y)^2=1 := by
  unfold lam
  rw [← pow_mul,mul_comm,pow_mul]
  norm_num

theorem weight_sq (m y : ℕ) : (weight m y)^2 ≤ 1 := by
  unfold weight
  split <;> simp [lam_sq]

theorem weight_diff (h : i ≤ j) (y : ℕ) :
    (weight j y-weight i y)^2 ≤ stage j y-stage i y := by
  have he (m : ℕ) : weight m y = if 3*y < 2*m then
      (if m < 3*y ∧ 1 < y ∧ m < y.minFac^5 then lam y else 0) else 0 := by
    unfold weight
    split_ifs <;> first | rfl | omega
  rw [he,he,stage,stage]
  split_ifs <;> first | omega | norm_num [lam_sq]

theorem poly_energy (X : ℕ) (f : ℕ → ℝ) :
    (∫ t, ‖poly X f t‖^2 ∂unitMeasure) = ∑ y ∈ Icc 1 X, f y^2 := by
  rw [unitMeasure,← intervalIntegral.integral_of_le zero_le_one]
  have hp := parseval (Icc 1 X) (fun x => (f x:ℂ)) 0
  simp only [zero_add,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hp
  exact hp

theorem Z_energy (X m : ℕ) : (∫ t, ‖Z X m t‖^2 ∂unitMeasure) ≤ X := by
  rw [Z,poly_energy]
  refine (sum_le_sum (fun y _ => weight_sq m y)).trans_eq ?_
  simp [Nat.card_Icc]

theorem Z_diff (X : ℕ) (h : i ≤ j) :
    (∫ t, ‖Z X j t-Z X i t‖^2 ∂unitMeasure) ≤ V X j - V X i := by
  have he (t : ℝ) : Z X j t-Z X i t = poly X (fun y => weight j y-weight i y) t := by
    unfold Z poly
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  simp_rw [he]
  rw [poly_energy,V,V,← sum_sub_distrib]
  exact sum_le_sum fun y _ => weight_diff h y

theorem V_mono (X : ℕ) : Monotone (V X) := by
  intro i j h
  exact sub_nonneg.mp ((integral_nonneg (fun _ => sq_nonneg _)).trans (Z_diff X h))

end VaryVaughan
end

noncomputable section
namespace VaryVaughan
open Finset Real Filter AtgDiag MeasureTheory
open TypeTwoDiagonal (unitMeasure mass coefficient phase continuous_unit_integrable fixed_bessel)

def pot (n j : ℕ) :=
  8*n*limit n*(C (2*n) n-C (2*n) j) + 2*limit n^2 * V (2*n) j

variable {n i j : ℕ}

theorem pot_mono (h : Large n) : Monotone (pot n) := by
  have hl := limit_pos h
  exact fun i j hij => add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (C_anti _ hij) _) (by positivity))
    (mul_le_mul_of_nonneg_left (V_mono _ hij) (by positivity))

theorem pot_start (n : ℕ) : 0 ≤ pot n n := by
  unfold pot
  rw [sub_self,mul_zero,zero_add]
  exact mul_nonneg (by positivity) (V_nn _ _)

theorem pot_le (h : Large n) (j : ℕ) : pot n j ≤ 300*(n:ℝ)^3/l n^7 := by
  have hl := h.lp
  have hn := h.nr
  have hp := limit_pos h
  have hC := (sub_le_self _ (C_nn (2*n) j)).trans (C_bound h n)
  refine (add_le_add (mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 8*n*limit n))
    (mul_le_mul_of_nonneg_left (V_bound (2*n) j) (by positivity : 0 ≤ 2*limit n^2))).trans ?_
  unfold limit
  push_cast
  field_simp
  linarith only [one_le_pow₀ (show 1 ≤ l n by linarith only [h.log]) (n := 13)]

theorem A_diff_sq (h : Large n) (ha : n ≤ i) (hb : i ≤ j) (t : ℝ) :
    ‖A (2*n) j t-A (2*n) i t‖^2 ≤ 2*limit n*(C (2*n) i-C (2*n) j) := by
  have hh := (norm_sub_le _ _).trans (add_le_add (A_bound h (ha.trans hb) t) (A_bound h ha t))
  rw [sq]
  exact mul_le_mul (hh.trans_eq (by ring)) (A_diff _ hb t) (norm_nonneg _)
    (mul_nonneg (by norm_num) (limit_pos h).le)

theorem product_diff (h : Large n) (ha : n ≤ i) (hb : i ≤ j) (t : ℝ) :
    ‖product (2*n) j t-product (2*n) i t‖^2 ≤
      4*limit n*(C (2*n) i-C (2*n) j)*‖Z (2*n) j t‖^2 +
      2*limit n^2*‖Z (2*n) j t-Z (2*n) i t‖^2 := by
  have he : product (2*n) j t-product (2*n) i t =
      (A (2*n) j t-A (2*n) i t)*Z (2*n) j t +
      A (2*n) i t*(Z (2*n) j t-Z (2*n) i t) := by unfold product; ring
  rw [he]
  refine (MovingArc.sum_bound _ _).trans ?_
  rw [norm_mul,norm_mul,mul_pow,mul_pow]
  have he1 := mul_le_mul_of_nonneg_right (A_diff_sq h ha hb t) (sq_nonneg ‖Z (2*n) j t‖)
  have he2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (A_bound h ha t) 2)
    (sq_nonneg ‖Z (2*n) j t-Z (2*n) i t‖)
  linarith only [he1,he2]

theorem prod_mass (h : Large n) (ha : n ≤ i) (hb : i ≤ j) :
    mass Set.univ (fun t => product (2*n) j t-product (2*n) i t) ≤ pot n j-pot n i := by
  have hd := sub_nonneg.mpr (C_anti (2*n) hb)
  have hl := limit_pos h
  let a := 4*limit n*(C (2*n) i-C (2*n) j)
  let b := 2*limit n^2
  have ha' : 0 ≤ a := by unfold a; positivity
  have hb' : 0 ≤ b := by unfold b; positivity
  have hz (m : ℕ) : Continuous (Z (2*n) m) := poly_cont _ _
  have hi : Integrable (fun t => a*‖Z (2*n) j t‖^2) unitMeasure :=
    continuous_unit_integrable (continuous_const.mul ((hz j).norm.pow 2))
  have hj : Integrable (fun t => b*‖Z (2*n) j t-Z (2*n) i t‖^2) unitMeasure :=
    continuous_unit_integrable (continuous_const.mul (((hz j).sub (hz i)).norm.pow 2))
  have hu : Integrable (fun t => a*‖Z (2*n) j t‖^2 + b*‖Z (2*n) j t-Z (2*n) i t‖^2)
      unitMeasure := hi.add hj
  refine (MovingArc.mass_le hu (fun t => by positivity)
    (fun t _ => product_diff h ha hb t)).trans ?_
  rw [integral_add hi hj,integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (Z_energy _ _) ha')
    (mul_le_mul_of_nonneg_left (Z_diff _ hb) hb')).trans_eq ?_
  unfold pot a b
  push_cast
  ring

theorem value_change (X i j k : ℕ) :
    value X j k - value X i k =
      coefficient Set.univ (fun t => product X j t-product X i t) k := by
  have hi (m : ℕ) := continuous_unit_integrable ((prod_cont X m).mul (MovingArc.contPhase k))
  unfold value coefficient
  simp only [Set.indicator_univ,sub_mul]
  exact (integral_sub (hi j) (hi i)).symm

theorem steps (h : Large n) (ha : n ≤ i) (hb : i ≤ j) (s : Finset ℕ) :
    (∑ k ∈ s, ‖value (2*n) j k-value (2*n) i k‖^2) ≤ pot n j-pot n i := by
  simp_rw [value_change]
  exact (fixed_bessel _ MeasurableSet.univ _ ((prod_cont _ _).sub (prod_cont _ _)) s).trans
    (prod_mass h ha hb)

theorem base_value (h : Large n) (s : Finset ℕ) :
    (∑ k ∈ s, ‖value (2*n) n k‖^2) ≤ 300*(n:ℝ)^3/l n^7 := by
  have hl := h.lp
  have hn := h.nr
  refine (fixed_bessel _ MeasurableSet.univ _ (prod_cont _ _) s).trans ?_
  have hi : Integrable (fun t => limit n^2*‖Z (2*n) n t‖^2) unitMeasure :=
    continuous_unit_integrable (continuous_const.mul ((poly_cont _ _).norm.pow 2))
  refine (MovingArc.mass_le hi (fun t => by positivity) (fun t _ => ?_)).trans ?_
  · rw [product,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (A_bound h le_rfl t) 2)
      (sq_nonneg _)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (Z_energy _ _) (sq_nonneg _)).trans ?_
    unfold limit
    push_cast
    field_simp
    linarith only [one_le_pow₀ (show 1 ≤ l n by linarith only [h.log]) (n := 13)]

end VaryVaughan
end

noncomputable section
namespace VaryVaughan
open Finset Real Filter AtgDiag MeasureTheory
open TypeTwoDiagonal (blockSum dyadic_prefix_bound)

def depth (n : ℕ) := Nat.log 2 n+1
variable {n : ℕ}

theorem depth_upper (h : Large n) : (depth n:ℝ)+1 ≤ 4*l n := by
  have hh := Real.natLog_le_logb n 2
  rw [Real.logb,Nat.cast_ofNat] at hh
  have ht := div_le_div₀ h.lp.le (le_refl (l n)) (by norm_num : (0:ℝ) < 1/2)
    (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
  have ha := hh.trans ht
  unfold depth
  push_cast
  linarith only [ha,h.log]

theorem changes (h : Large n) (s : Finset ℕ) (hs : s ⊆ Ioc n (2*n)) :
    (∑ i ∈ s, ‖value (2*n) i i-value (2*n) n i‖^2) ≤
      ((depth n:ℝ)+1)^2*(300*(n:ℝ)^3/l n^7) := by
  let F (i j : ℕ) := value (2*n) (n+(j+1)) i - value (2*n) (n+j) i
  let E (j : ℕ) := pot n (n+(j+1))-pot n (n+j)
  have hn (j : ℕ) : 0 ≤ E j := sub_nonneg.mpr (pot_mono h (by omega))
  have tel (i r u : ℕ) (hru : r ≤ u) : blockSum (F i) r u =
      value (2*n) (n+u) i - value (2*n) (n+r) i :=
    sum_Ico_sub (fun j => value (2*n) (n+j) i) hru
  have tot (r u : ℕ) (hru : r ≤ u) : blockSum E r u = pot n (n+u)-pot n (n+r) :=
    sum_Ico_sub (fun j => pot n (n+j)) hru
  have common (S : Finset ℕ) (_ : S ⊆ s) (r u : ℕ) (_ : u ≤ 2^depth n) :
      (∑ i ∈ S, ‖blockSum (F i) r u‖^2) ≤ 1 * blockSum E r u := by
    rw [one_mul]
    by_cases hr : r ≤ u
    · simp_rw [fun i => tel i r u hr,tot r u hr]
      exact steps h (by omega) (by omega) S
    · simp [blockSum,Ico_eq_empty_of_le (not_le.mp hr).le]
  have hh := dyadic_prefix_bound s F E hn (2^depth n) 1 zero_le_one
    common (fun i => i-n) (depth n) 0 s Subset.rfl (by simp)
  simp only [zero_add,tot _ _ (Nat.zero_le _),Nat.add_zero,mul_one] at hh
  refine le_trans (le_of_eq (sum_congr rfl (fun i hi => ?_))) (hh.trans ?_)
  · have hi' := mem_Ioc.mp (hs hi)
    have hub : n < 2^depth n := Nat.lt_pow_succ_log_self (by decide) n
    rw [min_eq_right (show i-n ≤ 2^depth n by omega),tel _ _ _ (Nat.zero_le _),
      Nat.add_sub_of_le hi'.1.le,Nat.add_zero]
  · exact mul_le_mul_of_nonneg_left
      ((sub_le_self _ (pot_start n)).trans (pot_le h _)) (sq_nonneg _)

theorem value_total (h : Large n) (s : Finset ℕ) (hs : s ⊆ Ioc n (2*n)) :
    (∑ i ∈ s, ‖value (2*n) i i‖^2) ≤ 19200*(n:ℝ)^3/l n^5 := by
  have hx (i : ℕ) : ‖value (2*n) i i‖^2 ≤
      2*‖value (2*n) i i-value (2*n) n i‖^2+2*‖value (2*n) n i‖^2 := by
    simpa only [sub_add_cancel] using
      MovingArc.sum_bound (value (2*n) i i-value (2*n) n i) (value (2*n) n i)
  refine (sum_le_sum (fun i _ => hx i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hl := h.lp
  have ht := pow_le_pow_left₀ (by positivity) (depth_upper h) 2
  have hu := ht.trans' (one_le_pow₀ (by simp))
  have hcost : 0 ≤ 300*(n:ℝ)^3/l n^7 := by positivity
  have hd := (changes h s hs).trans (mul_le_mul_of_nonneg_right ht hcost)
  have hb := (base_value h s).trans (le_mul_of_one_le_left hcost hu)
  refine (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
    (mul_le_mul_of_nonneg_left hb (by norm_num))).trans_eq ?_
  field_simp
  ring

end VaryVaughan
end

noncomputable section
namespace VaryVaughan
open Finset Real Filter AtgDiag MeasureTheory ArithmeticFunction
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open TypeTwoDiagonal (unitMeasure coefficient phase continuous_unit_integrable)

def term (m x y : ℕ) (b c : ℝ) (t : ℝ) :=
  (b:ℂ)*Ex (x*t) * ((c:ℂ)*Ex (y*t)) * phase m t

theorem term_cont (m x y : ℕ) (b c : ℝ) : Continuous (term m x y b c) := by
  unfold term Ex phase
  fun_prop

theorem term_int (m x y : ℕ) (b c : ℝ) :
    (∫ t, term m x y b c t ∂unitMeasure) = if x+y=m then (b:ℂ)*c else 0 := by
  let d : ℤ := (x:ℤ)+y-m
  have he (t : ℝ) : term m x y b c t = ((b:ℂ)*c) * Ex ((d:ℝ)*t) := by
    have hdt : (d:ℝ)*t = ((x:ℝ)*t+y*t)+(-(m:ℝ)*t) := by unfold d; push_cast; ring
    change (b:ℂ)*Ex (x*t) * ((c:ℂ)*Ex (y*t)) * Ex (-(m:ℝ)*t) = _
    rw [hdt,Ex_add,Ex_add]
    ring
  simp_rw [he]
  have hv := orth d 0
  rw [zero_add,intervalIntegral.integral_of_le zero_le_one] at hv
  have hi : d=0 ↔ x+y=m := by unfold d; omega
  rw [integral_const_mul,unitMeasure,hv]
  simp [hi]

theorem expand_value (X m : ℕ) :
    value X m m = ∑ x ∈ Icc 1 X, ∑ y ∈ Icc 1 X,
      if x+y=m then (B m x:ℂ)*(weight m y:ℂ) else 0 := by
  have he (t : ℝ) : product X m t * phase m t =
      ∑ x ∈ Icc 1 X, ∑ y ∈ Icc 1 X, term m x y (B m x) (weight m y) t := by
    simp only [product,A,Z,poly,term,sum_mul,mul_sum]
    exact sum_comm
  have ht (x y : ℕ) := term_cont m x y (B m x) (weight m y)
  unfold value coefficient
  simp_rw [Set.indicator_univ,he]
  rw [integral_finsetSum _ (fun x _ =>
    continuous_unit_integrable (continuous_finsetSum _ (fun y _ => ht x y)))]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => continuous_unit_integrable (ht x y))]
  simp_rw [term_int]

theorem window {X m x : ℕ} (hm : m ≤ X) (_hx : x ∈ Icc 1 X) :
    (∑ y ∈ Icc 1 X, if x+y=m then (B m x:ℂ)*(weight m y:ℂ) else 0) =
      if x ∈ R m then (B m x:ℂ)*lam (m-x) else 0 := by
  by_cases hxm : x < m
  · have hy : m-x ∈ Icc 1 X := mem_Icc.mpr ⟨by omega,by omega⟩
    rw [sum_eq_single_of_mem (m-x) hy]
    · rw [ite_eq_left (show x+(m-x)=m by omega)]
      have hr : x ∈ R m ↔ m < 3*(m-x) ∧ 3*(m-x) < 2*m ∧ 1 < m-x ∧ m < (m-x).minFac^5 := by
        simp only [AtgDiag.R,W,mem_filter,mem_range]
        omega
      by_cases hh : x ∈ R m
      · rw [ite_eq_left hh,weight,ite_eq_left (hr.mp hh)]
      · rw [ite_eq_right hh,weight,ite_eq_right (mt hr.mpr hh),Complex.ofReal_zero,mul_zero]
    · intro y hy hne
      exact ite_eq_right (by omega)
  · have hr : x ∉ R m := fun hh => hxm (mem_range.mp (mem_filter.mp (mem_filter.mp hh).1).1)
    rw [ite_eq_right hr]
    exact sum_eq_zero fun y hy => ite_eq_right (by have := (mem_Icc.mp hy).1; omega)

theorem inverse {X m : ℕ} (hm : m ≤ X) :
    value X m m = ((I₂ m * l m:ℝ):ℂ) := by
  have hsub : R m ⊆ Icc 1 X := by
    intro x hx
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp (mem_filter.mp hx).1
    have := mem_range.mp h0
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hfil : (Icc 1 X).filter (fun x => x ∈ R m) = R m :=
    filter_mem_eq_inter |>.trans (inter_eq_right.mpr hsub)
  rw [expand_value]
  refine (sum_congr rfl (fun x hx => window hm hx)).trans ?_
  rw [← sum_filter,hfil,I₂,sum_mul,Complex.ofReal_sum]
  refine sum_congr rfl fun x hx => ?_
  have htt := (mem_filter.mp (mem_filter.mp hx).1)
  have hx3 := htt.2.1
  have hx0 := mem_range.mp htt.1
  have hl : 0 < l m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  rw [B,← Complex.ofReal_mul,sum_mul,sum_mul]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [div_mul_cancel₀ _ hl.ne']

end VaryVaughan
end

noncomputable section
namespace VaryVaughan
open Finset Real Filter AtgDiag MeasureTheory

variable {n m : ℕ}

theorem normalized (h : Large n) (ha : n ≤ m) (hb : m ≤ 2*n) :
    (I₂ m/U m)^2 ≤ (6*l n/n)^2 * ‖value (2*n) m m‖^2 := by
  have hn := h.nr
  have hl := h.lp
  have hm := hl.trans_le (h.log_mono ha)
  have hmn : (n:ℝ) ≤ m := by exact_mod_cast ha
  have hm' := hn.trans_le hmn
  have hd := AtgDiag.du m
  have hu : 0 < U m := lt_of_lt_of_le (by positivity) hd
  have ht : 1/U m ≤ 6*l n/n * l m := by
    have h1 := h.log_ub hb (h.pos.trans_le ha)
    refine (one_div_le_one_div_of_le (by positivity) hd).trans ?_
    field_simp
    linarith only [mul_le_mul h1 hmn hn.le (by positivity)]
  rw [inverse hb,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hm,
    ← mul_pow,← sq_abs (I₂ m/U m),abs_div,abs_of_pos hu]
  apply pow_le_pow_left₀ (by positivity)
  exact (show |I₂ m|/U m = |I₂ m| *(1/U m) by ring).le.trans
    ((mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_eq (by ring))

theorem final_bound (h : Large n) (s : Finset ℕ) (hs : s ⊆ Ioc n (2*n)) :
    (∑ m ∈ s, (I₂ m/U m)^2) ≤ (n:ℝ)/l n := by
  have hn := h.nr
  have hl := h.lp
  refine (sum_le_sum (fun m hm => normalized h (mem_Ioc.mp (hs hm)).1.le
    (mem_Ioc.mp (hs hm)).2)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (value_total h s hs) (sq_nonneg _)).trans ?_
  field_simp
  nlinarith only [h.log]

end VaryVaughan

open VaryVaughan Filter in
theorem Conjectures.Goldbach.AtgMovingVaughanVariance : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let l (n : ℕ) := Real.log n
  let U (n : ℕ) := n / (3 * l n ^ 2) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  let om (m : ℕ) := m.primeFactorsList.length
  let lam (m : ℕ) := (-1:ℝ)^om m
  let cut (n : ℕ) := Nat.sqrt (Nat.sqrt n)
  let a (n d : ℕ) := ∑ k ∈ d.divisors.filter (cut n < ·), (ArithmeticFunction.moebius k : ℝ)
  let I₂ (n : ℕ) := ∑ x ∈ R n, ∑ e ∈ x.divisors.filter (cut n < ·),
    a n (x/e) * ArithmeticFunction.vonMangoldt e * lam (n-x) / l n
  exact Ev fun n => (∑ m ∈ (Finset.Ioc n (2*n)).filter Even, (I₂ m / U m)^2) ≤ (n:ℝ) / l n) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp large_eventually
  refine ⟨max 40003 N,le_max_left _ _,?_⟩
  intro n hn _
  exact final_bound (hN n ((le_max_right _ _).trans hn)) _ (Finset.filter_subset _ _)
end
