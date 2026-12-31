import Mathlib
import Conjectures.TriangleLogSaving.Gu03
import Conjectures.TriangleLogSaving.Gc07
import Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve
import Conjectures.TriangleLogSaving.Gv03.Sieve

/- The density argument here is adapted from our verified GJ10 proof
(zzgtzsgm). Only its first moment and concentration bounds are needed.
We move these rows inside their residue classes, preserving the required counts. -/
namespace FarGU04
namespace GW9
open Filter Finset
open scoped Classical
open CellP in
def SieveInput : Prop :=
    ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, 1024 ≤ n → 2 ≤ tau n →
    ∃ e : ℝ, 0 ≤ e ∧ e * (12 * tau n)^k * (12 * tau n) * tau n ≤ n ∧
    ∀ (h a l u : ℕ) (S : Finset ℕ), (∃ j : ℕ, h = 2^j) → l ≤ u → u ≤ n →
      boundP n < l → S.card = k →
    |(∑ z ∈ (Ico l u).filter (good (oddP (boundP n)) h a S), tw z) -
        ((u-l : ℕ) : ℝ) * mulP (oddP (boundP n)) a S| ≤ e

end GW9

section
-- Adapted from verified Conjectures.TriangleLogSaving.Gu06.Mert (62a020edf687ef2880946ddc512fef4a9747dbe9117e4f71160ceada6ab5c94c) for compatibility with Gf05.

-- The telescoping correction and squarefree moment estimates below are adapted
-- from kamyururi's Gu01. The related Two.rankin sieve is by zcxiaobao.
namespace RoughH
open Finset
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
noncomputable section
private def costCorr (p : ℕ) : ℝ := (p:ℝ)^2 / ((p:ℝ)^2-1)

private lemma costCorr_one (p : ℕ) (h : 2 ≤ p) : 1 ≤ costCorr p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  unfold costCorr
  rw [one_le_div (by nlinarith)]
  linarith

private lemma costTel (y : ℕ) (hy : 1 ≤ y) :
    (∏ p ∈ Icc 2 y, costCorr p) = 2*(y:ℝ)/((y:ℝ)+1) := by
  induction y,hy using Nat.le_induction with
  | base => norm_num [show Icc 2 1 = ∅ by decide]
  | succ y hy ih =>
    rw [prod_Icc_succ_top (by omega), ih, costCorr, Nat.cast_succ]
    have h : (1:ℝ) ≤ y := by exact_mod_cast hy
    have h₁ : 0 < (y:ℝ)+1 := by linarith
    have h₂ : 0 < (y:ℝ)+1+1 := by linarith
    have h₃ : 0 < ((y:ℝ)+1)^2 - 1 := by nlinarith
    field_simp
    ring

private lemma costCorr_le (y : ℕ) (hy : 2 ≤ y) : (∏ p ∈ y.primesLE, costCorr p) ≤ 2 := by
  have sub : y.primesLE ⊆ Icc 2 y := by
    intro p hp
    obtain ⟨h,pP⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨pP.two_le,h⟩
  calc
    _ ≤ ∏ p ∈ Icc 2 y, costCorr p := prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (costCorr_one p (mem_Icc.mp (sub hp)).1))
      (fun p hp _ => costCorr_one p (mem_Icc.mp hp).1)
    _ ≤ 2 := by
      rw [costTel y (by omega), div_le_iff₀ (by positivity)]
      linarith

private lemma costSquarefree (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)) ≤ 2*(1+4*Real.log y) := by
  let Q := y.primesLE.powerset
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  let W := fun t : Finset ℕ => ((idx t):ℝ)⁻¹
  let M := ∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)
  have prime (t : Finset ℕ) (ht : t ∈ Q) (p : ℕ) (hp : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_powerset.mp ht hp)
  have idxpos (t : Finset ℕ) (ht : t ∈ Q) : 0 < idx t :=
    prod_pos fun p hp => (prime t ht p hp).pos
  have Wpos (t : Finset ℕ) : 0 ≤ W t := by unfold W; positivity
  have Wprod (t : Finset ℕ) : W t = ∏ p ∈ t, (p:ℝ)⁻¹ := by
    unfold W idx
    rw [Nat.cast_prod, prod_inv_distrib]
  have total : (∑ t ∈ Q, W t) = M :=
    (sum_congr rfl fun t _ => Wprod t).trans (prod_one_add _).symm
  have Mpos : 0 ≤ M := total ▸ sum_nonneg (fun t _ => Wpos t)
  have avg : (∑ p ∈ y.primesLE, (p:ℝ)⁻¹ / (1+(p:ℝ)⁻¹) * Real.log p) ≤ 2*Real.log y := by
    apply le_trans _ (CentralSelberg.weighted_harmonic y (by omega))
    apply sum_le_sum
    intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    rw [div_eq_mul_inv (Real.log p), mul_comm (Real.log p)]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))) (Real.log_nonneg h)
  have moment : (∑ t ∈ Q, W t * Real.log (idx t)) ≤ M * (2*Real.log y) := by
    calc
      _ = ∑ t ∈ Q, (∏ p ∈ t, (p:ℝ)⁻¹)*(∑ p ∈ t, Real.log p) := by
        refine sum_congr rfl fun t ht => ?_
        rw [Wprod, show Real.log (idx t) = ∑ p ∈ t, Real.log p by
          unfold idx
          rw [Nat.cast_prod,Real.log_prod]
          intro p hp
          exact_mod_cast (prime t ht p hp).ne_zero]
      _ = M * (∑ p ∈ y.primesLE, (p:ℝ)⁻¹/(1+(p:ℝ)⁻¹) * Real.log p) :=
        CentralSelberg.powerset_moment y.primesLE (fun p => (p:ℝ)⁻¹)
          (fun p => Real.log (p:ℝ)) (by intros; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left avg Mpos
  let T := Q.filter fun t => idx t ≤ y^4
  have hhead : (∑ t ∈ T, W t) ≤ 1+4*Real.log y := by
    have inj : Set.InjOn idx T := by
      intro t ht u hu e
      have ft : (idx t).primeFactors = t := Nat.primeFactors_prod (prime t (mem_filter.mp ht).1)
      have fu : (idx u).primeFactors = u := Nat.primeFactors_prod (prime u (mem_filter.mp hu).1)
      exact ft.symm.trans ((congrArg Nat.primeFactors e).trans fu)
    have sub : T.image idx ⊆ Icc 1 (y^4) := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      obtain ⟨hQ,hz⟩ := mem_filter.mp ht
      exact mem_Icc.mpr ⟨idxpos t hQ,hz⟩
    calc
      _ = ∑ a ∈ T.image idx, (a:ℝ)⁻¹ := (sum_image inj).symm
      _ ≤ ∑ a ∈ Icc 1 (y^4), (a:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      _ = (harmonic (y^4) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
      _ ≤ 1+4*Real.log y := by
        apply (harmonic_le_one_add_log (y^4)).trans_eq
        rw [show ((y^4:ℕ):ℝ) = (y:ℝ)^4 by norm_cast,Real.log_pow,Nat.cast_ofNat]
  have tail (t : Finset ℕ) (ht : t ∈ Q) :
      (if idx t ≤ y^4 then 0 else W t) * (4*Real.log y) ≤ W t * Real.log (idx t) := by
    split
    · rw [zero_mul]
      exact mul_nonneg (Wpos _) (Real.log_nonneg (by exact_mod_cast idxpos t ht))
    · rename_i hb
      apply mul_le_mul_of_nonneg_left _ (Wpos _)
      have h := Real.log_le_log (by positivity : (0:ℝ) < ((y^4:ℕ):ℝ))
        (by exact_mod_cast (le_of_not_ge hb : y^4 ≤ idx t) : ((y^4:ℕ):ℝ) ≤ idx t)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
  have diff : (∑ t ∈ Q, if idx t ≤ y^4 then 0 else W t) = M - ∑ t ∈ T, W t := by
    unfold T
    rw [← total,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp
  have hh := (sum_le_sum tail).trans moment
  rw [← sum_mul,diff] at hh
  have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  have keep : M ≤ 2 * ∑ t ∈ T, W t := by
    apply le_of_mul_le_mul_right _ ly
    linarith only [hh]
  exact keep.trans (mul_le_mul_of_nonneg_left hhead (by norm_num))

private lemma localBounds (p r : ℕ) (hp : 2 ≤ p) (hr : r ≤ 3) (u : ℝ)
    (hu : 0 ≤ u ∧ u*p ≤ r ∧ u*p ≤ (p:ℝ)-1) :
    0 ≤ 1-u ∧ 1 ≤ ((1+(p:ℝ)⁻¹)^r * costCorr p^36)*(1-u) ∧
      1+2*u ≤ (1+(p:ℝ)⁻¹)^(2*r) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  have hr' : (r:ℝ) ≤ 3 := by exact_mod_cast hr
  have bound : 1/4 ≤ 1-u := by
    by_contra! hb
    nlinarith [hu.2.1, hu.2.2, mul_pos (show 0 < 4*u-3 by linarith)
      (show 0 < (p:ℝ) by positivity)]
  have ur : u ≤ r*(p:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    exact hu.2.1
  have rt : (r:ℝ)*(p:ℝ)⁻¹ ≤ 3*(p:ℝ)⁻¹ := by gcongr
  have hp0 : -2 ≤ (p:ℝ)⁻¹ := by linarith [inv_pos.mpr hpos]
  refine ⟨by linarith, ?_, ?_⟩
  · have hc : 1+36*((p:ℝ)⁻¹)^2 ≤ costCorr p^36 := by
      have c : 1 + ((p:ℝ)⁻¹)^2 ≤ costCorr p := by
        unfold costCorr
        rw [le_div_iff₀ (by nlinarith)]
        field_simp
        nlinarith
      have b := one_add_mul_le_pow (show -2 ≤ ((p:ℝ)⁻¹)^2 by nlinarith) 36
      norm_num only [Nat.cast_ofNat] at b
      exact b.trans (pow_le_pow_left₀ (by positivity) c _)
    have e : u*u ≤ 9*((p:ℝ)⁻¹)^2 := by
      nlinarith [pow_le_pow_left₀ hu.1 (ur.trans rt) 2]
    have a := ur.trans (by linarith [one_add_mul_le_pow hp0 r] :
      (r:ℝ)*(p:ℝ)⁻¹ ≤ (1+(p:ℝ)⁻¹)^r-1)
    calc
      1 ≤ (1+u+36*((p:ℝ)⁻¹)^2)*(1-u) := by
        nlinarith only [e, mul_nonneg (sq_nonneg ((p:ℝ)⁻¹)) (sub_nonneg.mpr bound)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith only [a,hc,mul_nonneg hu.1 (sq_nonneg ((p:ℝ)⁻¹)),
          mul_le_mul (show 1+u ≤ (1+(p:ℝ)⁻¹)^r by linarith) hc (by positivity) (by positivity)]
  · apply le_trans _ (one_add_mul_le_pow hp0 (2*r))
    push_cast
    linarith

theorem mertens : ∃ C : ℝ, 1 ≤ C ∧ ∀ y : ℕ, 2 ≤ y → ∀ r : ℕ, 1 ≤ r → r ≤ 3 →
    ∀ μ : ℕ → ℝ, (∀ p ∈ y.primesLE, 0 ≤ μ p ∧ μ p*p ≤ r ∧ μ p*p ≤ (p:ℝ)-1) →
    1 ≤ C*(Real.log y)^r*(∏ p ∈ y.primesLE, (1-μ p)) ∧
    (∏ p ∈ y.primesLE, (1+2*μ p)) ≤ C*(Real.log y)^(2*r) := by
  refine ⟨12^6 * 2^36, by norm_num, ?_⟩
  intro y hy r _ hr μ hm
  have hl : 1/2 ≤ Real.log y := by
    have e := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ y by exact_mod_cast hy)
    linarith [Real.log_two_gt_d9]
  have hlog : 0 ≤ Real.log y := by linarith
  have base (n : ℕ) (hn : n ≤ 6) :
      (∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹))^n ≤ 12^6 * (Real.log y)^n := by
    calc
      _ ≤ (12 * Real.log y)^n := pow_le_pow_left₀
        (prod_nonneg fun _ _ => by positivity) ((costSquarefree y hy).trans (by linarith)) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
  have loc (p : ℕ) (hp : p ∈ y.primesLE) :=
    localBounds p r (Nat.prime_of_mem_primesLE hp).two_le hr (μ p) (hm p hp)
  constructor
  · have step := one_le_prod₀ (s := y.primesLE) (fun p hp => (loc p hp).2.1)
    rw [prod_mul_distrib, prod_mul_distrib, prod_pow, prod_pow] at step
    refine step.trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun p hp => (loc p hp).1))
    rw [mul_right_comm (12^6 : ℝ)]
    exact mul_le_mul (base r (by omega))
      (pow_le_pow_left₀ (prod_nonneg fun p hp => zero_le_one.trans
        (costCorr_one p (Nat.prime_of_mem_primesLE hp).two_le)) (costCorr_le y hy) _)
      (by positivity) (by positivity)
  · calc
      _ ≤ ∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)^(2*r) := prod_le_prod₀
        (fun p hp => by have := (hm p hp).1; positivity) (fun p hp => (loc p hp).2.2)
      _ ≤ 12^6 * (Real.log y)^(2*r) := by rw [prod_pow]; exact base _ (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end
end RoughH
end

section
open Finset Filter
open scoped Classical
namespace CountGJ
noncomputable section

def Z (n : ℕ) := (n:ℝ) / (Real.log n)^2
def Y (n : ℕ) := (n:ℝ)^2 / ((Real.log n)^2 * (Nat.totient n:ℝ))
def I (n : ℕ) := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
def A (n : ℕ) := (I n).filter Nat.Prime
def B (n : ℕ) := (I n).filter fun x => (n-x).Prime
def m (n : ℕ) := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt (Real.log n)) then (2:ℕ)^j else 0
def U (n : ℕ) := (I n).filter fun x => Real.sqrt (Real.log n) < Real.log (n-x).minFac
def supply (n x y : ℕ) := y ∈ B n ∧ x % (2*m n)=y % (2*m n) ∧
     42*n ≤ 100*y ∧ 100*y ≤ 44*n ∧ n+8*x < 8*y
def E (n : ℕ) := (A n).filter fun x => x ∈ U n ∧ x ∉ B n ∧ 27*n ≤ 100*x ∧ 100*x ≤ 29*n ∧
     (∀ a ∈ A n, a % m n = x % m n → a = x) ∧ ∃ y ∈ B n, supply n x y
def ev (X : ℕ) := (Finset.Ico X (2*X)).filter Even
def W (n : ℕ) := (A n ×ˢ B n).filter fun p =>
    p.1 ∈ U n ∧ 27*n ≤ 100*p.1 ∧ 100*p.1 ≤ 29*n ∧ supply n p.1 p.2
def low (X : ℕ) := (Ico (280*X/1000+1) (282*X/1000)).filter Nat.Prime
def high (X s : ℕ) := (Ico (570*X/1000+1) (572*X/1000)).filter fun q =>
    q.Prime ∧ Real.sqrt (Real.log (2*X:ℕ)) < Real.log (q+s).minFac
def tail (n : ℕ) := (Ico (505*n/1000+1) (510*n/1000)).filter Nat.Prime
def R (V : Finset ℕ) (d : ℕ) := (V.filter fun x => x+d ∈ V).card
def F (n : ℕ) := (Finset.Icc 1 n).filter fun d => 19*n < 100*d
def gain (n : ℕ) (κ : ℝ) := ∀ J ⊆ E n, ∀ g : ℕ → ℕ, (∀ x ∈ J, supply n x (g x)) →
     let T := (B n \ J.image g) ∪ J
     κ*(n:ℝ)*J.card ≤ Real.log n*(∑ d ∈ F n, ((R T d:ℝ) - R (B n) d))

end
end CountGJ
end

section
open Finset Filter
open scoped Classical
namespace CountGJ
noncomputable section

lemma growth : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma mBounds {n : ℕ} (hn : 1024 ≤ n) (hl : 1 ≤ Real.log n) :
    0 < m n ∧ (∃ j : ℕ, m n = 2^j) ∧ (m n:ℝ) * (8 * Real.sqrt (Real.log n)) ≤ n := by
  obtain ⟨hp,he,_⟩ := SiftU3.mLevel n hn hl
  refine ⟨hp,he,?_⟩
  have hr : 0 < 8 * Real.sqrt (Real.log n) := by
    have : 0 < Real.log n := by linarith
    positivity
  apply (le_div_iff₀ hr).mp
  apply Nat.le_floor_iff (by positivity) |>.mp
  apply Finset.sup_le
  intro j hj
  split
  · rename_i h
    apply Nat.le_floor
    push_cast
    exact h
  · exact Nat.zero_le _

lemma modFactor {X n : ℕ} (hX : 1024 ≤ X) (hl : 1 ≤ Real.log X) (hn : X ≤ n)
    (hn' : n < 2*X) : 2*m n ∣ 2*m (4*X) := by
  have hxr : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx0 : (0:ℝ) < X := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln : 1 ≤ Real.log n := hl.trans (Real.log_le_log hx0 (by exact_mod_cast hn))
  obtain ⟨_,⟨j,hj⟩,hb⟩ := mBounds (by omega : 1024 ≤ n) hln
  have hl4 : 1 ≤ Real.log (4*X : ℕ) := by
    apply hl.trans
    exact Real.log_le_log hx0 (by exact_mod_cast (show X ≤ 4*X by omega))
  obtain ⟨_,⟨k,hk⟩,_⟩ := mBounds (by omega : 1024 ≤ 4*X) hl4
  have hs : Real.sqrt (Real.log (4*X : ℕ)) ≤ 2 * Real.sqrt (Real.log n) := by
    have hq : 4*X ≤ n^4 := by
      have hh : n^2 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    have hh := Real.log_le_log (by positivity : 0 < (↑(4*X:ℕ):ℝ)) (by exact_mod_cast hq : _ ≤ (n:ℝ)^4)
    rw [Real.log_pow] at hh
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    norm_num at hh ⊢
    exact hh
  have h8 : 0 < 8 * Real.sqrt (Real.log (4*X:ℕ)) := by
    have : 0 < Real.log (4*X:ℕ) := by linarith
    positivity
  have ht : (2:ℝ)^j ≤ (↑(4*X:ℕ):ℝ)/(8*Real.sqrt (Real.log (4*X:ℕ))) := by
    apply (le_div_iff₀ h8).mpr
    rw [show (2:ℝ)^j = (m n:ℝ) by rw [hj]; push_cast; rfl]
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (m n))
    push_cast at hh ⊢
    linarith only [hb,hh,show (n:ℝ) ≤ 2*X by exact_mod_cast hn'.le]
  have hjn : j ∈ range (4*X+1) := by
    have hj' : j ≤ n := by
      by_contra! h
      unfold m at hj
      have h' : 2^j ≤ 2^n := by
        rw [← hj]
        apply Finset.sup_le
        intro i hi
        have := mem_range.mp hi
        split
        · exact Nat.pow_le_pow_right (by decide) (by omega)
        · exact Nat.zero_le _
      exact not_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2) h) h'
    exact mem_range.mpr (by omega)
  have hpow : 2^j ≤ m (4*X) := by
    unfold m
    exact le_sup_of_le (b:=j) hjn (by simp only [ht,↓reduceIte,le_refl])
  rw [hk] at hpow
  rw [hj,hk]
  apply Nat.mul_dvd_mul_left
  apply pow_dvd_pow
  by_contra! hh
  exact not_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2) hh) hpow

lemma shifts : ∀ᶠ X : ℕ in atTop, ∃ V : Finset ℕ,
    Real.sqrt (Real.log X) ≤ 2000 * (V.card:ℝ) ∧
    ∀ s ∈ V, 150*X ≤ 1000*s ∧ 1000*s ≤ 152*X ∧ Even s ∧
      ∀ n ∈ Ico X (2*X), 2*m n ∣ s := by
  have hg := Real.tendsto_sqrt_atTop.comp growth
  filter_upwards [hg.eventually_ge_atTop 2000,growth.eventually_ge_atTop 1,
    eventually_ge_atTop 1024] with X hL hl hX
  change 2000 ≤ Real.sqrt (Real.log X) at hL
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog := Real.log_le_log hx (by exact_mod_cast (show X ≤ 4*X by omega) :
    (X:ℝ) ≤ (↑(4*X:ℕ):ℝ))
  obtain ⟨hpos,_,hu⟩ := mBounds (by omega : 1024 ≤ 4*X) (hl.trans hlog)
  let M := 2*m (4*X)
  have hM : 0 < M := by dsimp [M]; omega
  have hm : (M:ℝ) * Real.sqrt (Real.log X) ≤ X := by
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog)
      (Nat.cast_nonneg (α:=ℝ) (m (4*X)))
    unfold M
    push_cast at hh hu ⊢
    linarith
  have h0 : 2000*M ≤ X := by
    have h := (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) M)).trans hm
    rw [mul_comm] at h
    exact_mod_cast h
  let K := X/(1000*M)
  let a := 150*X/(1000*M)
  let f := fun j => (a+1+j)*M
  have hK : X < (K+1)*(1000*M) := by
    rw [mul_comm (_+1)]
    exact Nat.lt_mul_div_succ _ (by positivity)
  have hK' : K*(1000*M) ≤ X := Nat.div_mul_le_self _ _
  have ha : 150*X < (a+1)*(1000*M) := by
    rw [mul_comm (_+1)]
    exact Nat.lt_mul_div_succ _ (by positivity)
  have ha' : a*(1000*M) ≤ 150*X := Nat.div_mul_le_self _ _
  refine ⟨(range K).image f,?_,?_⟩
  · have inj : Function.Injective f := by
      intro i j h
      exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hM h)
    rw [card_image_of_injective _ inj,card_range]
    have hle : X ≤ 2000*K*M := by
      rw [add_mul,one_mul] at hK
      linarith
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hM : 0 < (M:ℝ))
    rw [mul_comm _ (M:ℝ)]
    exact hm.trans (by exact_mod_cast hle)
  · intro s hs
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
    have hk := Nat.mul_le_mul_right (1000*M) (mem_range.mp hj)
    have hv : 150*X ≤ 1000*f j ∧ 1000*f j ≤ 152*X := by
      dsimp [f]
      constructor <;> nlinarith
    refine ⟨hv.1,hv.2,even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right 2 _) (dvd_mul_left M _)),?_⟩
    intro n hn
    exact dvd_trans (modFactor hX hl (mem_Ico.mp hn).1 (mem_Ico.mp hn).2) (dvd_mul_left M _)

end
end CountGJ
end

section
open Finset Filter
open scoped Classical
namespace CountGJ
noncomputable section

lemma joinRows {X s x q : ℕ} (hX : 1024 ≤ X) (hx : x ∈ low X) (hq : q ∈ high X s)
    (hs : 150*X ≤ 1000*s ∧ 1000*s ≤ 152*X ∧ Even s ∧
      ∀ n ∈ Ico X (2*X), 2*m n ∣ s) :
    x+s+q ∈ ev X ∧ (x,x+s) ∈ W (x+s+q) := by
  let n := x+s+q
  obtain ⟨ix,px⟩ := mem_filter.mp hx
  obtain ⟨iq,pq,hr⟩ := mem_filter.mp hq
  obtain ⟨xl,xh⟩ := mem_Ico.mp ix
  obtain ⟨ql,qh⟩ := mem_Ico.mp iq
  obtain ⟨sl,sh,se,sd⟩ := hs
  have hn : X ≤ n ∧ n < 2*X := by dsimp [n]; omega
  have hv : Even n := by
    have hox := px.eq_two_or_odd.resolve_left (by omega)
    have hoq := pq.eq_two_or_odd.resolve_left (by omega)
    have := even_iff_two_dvd.mp se
    rw [even_iff_two_dvd]
    dsimp [n]
    omega
  have hi := mem_Ico.mpr hn
  have hdm : 2*m n ∣ s := sd n hi
  have hmod : x % (2*m n)=(x+s) % (2*m n) := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdm];simp
  have aix : x ∈ I n := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,?_⟩ <;> dsimp [n] <;> omega
  have aiy : x+s ∈ I n := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,?_⟩ <;> dsimp [n] <;> omega
  have by' : x+s ∈ B n := mem_filter.mpr ⟨aiy,by rwa [show n-(x+s)=q by dsimp [n];omega]⟩
  have hu : x ∈ U n := by
    refine mem_filter.mpr ⟨aix,?_⟩
    rw [show n-x=q+s by dsimp [n];omega]
    exact lt_of_le_of_lt (Real.sqrt_le_sqrt (Real.log_le_log
      (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ)) (Nat.cast_le.mpr hn.2.le))) hr
  refine ⟨mem_filter.mpr ⟨hi,hv⟩,mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨aix,px⟩,by'⟩,hu,?_,?_,by',hmod,?_,?_,?_⟩⟩ <;>
    dsimp <;> omega

lemma sumRows {X : ℕ} (hX : 1024 ≤ X) {V : Finset ℕ}
    (hV : ∀ s ∈ V, 150*X ≤ 1000*s ∧ 1000*s ≤ 152*X ∧ Even s ∧
      ∀ n ∈ Ico X (2*X), 2*m n ∣ s) :
    (∑ s ∈ V, ((low X).card:ℝ) * (high X s).card) ≤
      ∑ n ∈ ev X, ((W n).card:ℝ) := by
  let R := fun s => low X ×ˢ high X s
  let f : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℕ, ℕ × ℕ) :=
    fun ⟨s,x,q⟩ => ⟨x+s+q,x,x+s⟩
  have sub : Set.MapsTo f (↑(V.sigma R)) (↑((ev X).sigma W)) := by
    rintro ⟨s,x,q⟩ h
    obtain ⟨hs,hpair⟩ := mem_sigma.mp h
    obtain ⟨hx,hq⟩ := mem_product.mp hpair
    exact mem_sigma.mpr (joinRows hX hx hq (hV s hs))
  have inj : Function.Injective f := by
    rintro ⟨s,x,q⟩ ⟨t,y,r⟩ he
    have h1 := congrArg Sigma.fst he
    have h2 := congrArg (fun u : (Σ _ : ℕ, ℕ × ℕ) => u.snd) he
    simp only [f,Prod.mk.injEq] at h1 h2
    obtain ⟨rfl,h2⟩ := h2
    obtain rfl := Nat.add_left_cancel h2
    obtain rfl := Nat.add_left_cancel h1
    rfl
  have hc := card_le_card_of_injOn f sub inj.injOn
  simp only [card_sigma,R,card_product] at hc
  exact_mod_cast hc

end
end CountGJ
end

section
open Finset Filter
open scoped Classical
namespace CountGJ
noncomputable section

private def pristine (n : ℕ) := (W n).filter fun p =>
  p.1 ∉ B n ∧ (∀ a ∈ A n, a % m n = p.1 % m n → a = p.1) ∧
    ∀ b ∈ B n, b % m n = p.1 % m n → b = p.1 ∨ b = p.2

private lemma supplyMod {n x y : ℕ} (h : supply n x y) :
    y % m n = x % m n :=
  (Nat.ModEq.of_dvd (dvd_mul_left (m n) 2) (show x ≡ y [MOD 2*m n] from h.2.1)).symm

private lemma pristine_le (n : ℕ) : (pristine n).card ≤ (E n).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨hw,hb,ha,_⟩ := mem_filter.mp hp
    obtain ⟨hAB,hu,hl,hh,hs⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨(mem_product.mp hAB).1,hu,hb,hl,hh,ha,p.2,hs.1,hs⟩
  · rintro ⟨x,y⟩ hxy ⟨a,b⟩ hab hxa
    change x = a at hxa
    subst a
    obtain ⟨_,hx,_,hb⟩ := mem_filter.mp hxy
    have hs : supply n x b := (mem_filter.mp (mem_filter.mp hab).1).2.2.2.2
    have hbx := (hb b hs.1 (supplyMod hs)).resolve_left (by
      change b ≠ x
      exact fun he => hx (he ▸ hs.1))
    exact Prod.ext rfl hbx.symm

private def collTriple (n : ℕ) (d t : ℤ) := (W n).filter fun p =>
  (p.2:ℤ) = (p.1:ℤ) + d ∧ t ≠ 0 ∧ t ≠ d - n ∧ |t| ≤ 2*(n:ℤ) ∧
  DualSieve319.strong n ((p.1:ℤ)+t)

private lemma tripleBound :
    ∀ᶠ n : ℕ in atTop, ∀ d t : ℤ,
      ((collTriple n d t).card:ℝ) *
        (Real.log n)^(if t = -(n:ℤ) then (11:ℝ)/4 else (13:ℝ)/4) ≤ n := by
  filter_upwards [DualSieve319.uniform 3 0 (by decide) (1/4) (by norm_num),
    DualSieve319.uniform 3 1 (by decide) (1/4) (by norm_num)] with n h0 h1
  intro d t
  by_cases hw : (collTriple n d t).Nonempty
  · obtain ⟨p,hp⟩ := hw
    obtain ⟨hw,hd,ht0,htd,htn,_⟩ := mem_filter.mp hp
    obtain ⟨hp1,hp2⟩ := mem_product.mp (mem_filter.mp hw).1
    have hp1' := (mem_filter.mp (mem_filter.mp hp1).1).2.2
    have hp2' := (mem_filter.mp (mem_filter.mp hp2).1).2.2
    have hpd := (mem_filter.mp hw).2.2.2.2.2.2.2.2
    have hi : d ≠ (n:ℤ) ∧ d ≠ 0 ∧ |d-(n:ℤ)| ≤ 2*(n:ℤ) := by
      rw [abs_le]
      omega
    let V : Finset ℤ := {0,d-n,t}
    have hv : V.card = 3 := by
      unfold V
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      all_goals simp only [mem_insert,mem_singleton]; omega
    have hsmall : ∀ a ∈ V, |a| ≤ 2*(n:ℤ) := by
      intro a ha
      simp only [V,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · simp
      · exact hi.2.2
      · exact htn
    let Y := (collTriple n d t).image Prod.fst
    have heq : Y.card = (collTriple n d t).card := by
      apply card_image_of_injOn
      intro x hx y hy hxy
      have hdx := (mem_filter.mp hx).2.1
      have hdy := (mem_filter.mp hy).2.1
      exact Prod.ext hxy (by omega)
    have hrow : ∀ x ∈ Y, x ≤ n ∧
        DualSieve319.weak n ((x:ℤ) + -(n:ℤ)) ∧
        ∀ a ∈ V, DualSieve319.strong n ((x:ℤ)+a) := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨hw,hd,_,_,_,ht⟩ := mem_filter.mp hp
      obtain ⟨hab,hu,_⟩ := mem_filter.mp hw
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨hix,hpx⟩ := mem_filter.mp ha
      obtain ⟨hiy,hpy⟩ := mem_filter.mp hb
      obtain ⟨hxl,hxu⟩ := (mem_filter.mp hix).2
      have hyu := (mem_filter.mp hiy).2.2
      refine ⟨by omega,?_,?_⟩
      · unfold DualSieve319.weak
        rw [show ((p.1:ℤ)+ -(n:ℤ)).natAbs = n-p.1 by omega]
        exact (mem_filter.mp hu).2
      intro a h
      simp only [V,mem_insert,mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · unfold DualSieve319.strong
        rw [add_zero,Int.natAbs_natCast]
        exact ⟨hpx,hxl⟩
      · unfold DualSieve319.strong
        rw [show ((p.1:ℤ)+(d-n)).natAbs = n-p.2 by omega]
        exact ⟨hpy,by omega⟩
      · exact ht
    rw [← heq]
    split
    · rw [show (11:ℝ)/4 = ((3:ℕ):ℝ)+((0:ℕ):ℝ)/2-1/4 by norm_num]
      refine h0 V V (fun _ h => h) hv hv hsmall Y ?_
      intro x hx
      obtain ⟨hxn,_,hs⟩ := hrow x hx
      exact ⟨hxn,fun a h => Or.inl (hs a h),hs⟩
    · rename_i ht
      have hw4 : (insert (-(n:ℤ)) V).card = 3+1 := by
        rw [card_insert_of_notMem,hv]
        simp only [V,mem_insert,mem_singleton]
        omega
      rw [show (13:ℝ)/4 = ((3:ℕ):ℝ)+((1:ℕ):ℝ)/2-1/4 by norm_num]
      refine h1 _ V (subset_insert _ _) hw4 hv ?_ Y ?_
      · intro a h
        rcases mem_insert.mp h with rfl | h
        · rw [abs_le]; omega
        exact hsmall a h
      intro x hx
      obtain ⟨hxn,hw,hs⟩ := hrow x hx
      refine ⟨hxn,?_,hs⟩
      intro a h
      rcases mem_insert.mp h with rfl | h
      · exact Or.inr hw
      exact Or.inl (hs a h)
  · simp [not_nonempty_iff_eq_empty.mp hw]

private lemma bagsCover {n H : ℕ} (hm : 0 < m n) (hh : n ≤ H * m n)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h0 : ∀ d : ℤ, ((collTriple n d (-(n:ℤ))).card : ℝ) ≤ u)
    (h1 : ∀ d t : ℤ, t ≠ -(n:ℤ) → ((collTriple n d t).card : ℝ) ≤ v) :
    ((W n).card:ℝ) ≤ ((E n).card:ℝ) + (2*(H:ℝ)+1) * (u+2*(2*H+1)*v) := by
  let D := (Finset.Icc (-(H:ℤ)) H).image fun j => j * (m n:ℤ)
  let T := (D ∪ D.image fun j => j - (n:ℤ)).erase (-(n:ℤ))
  let R := fun d : ℤ => collTriple n d (-(n:ℤ)) ∪ T.biUnion (collTriple n d)
  have hd : (D.card:ℝ) ≤ 2*(H:ℝ)+1 := by
    refine (Nat.cast_le.mpr (show D.card ≤ (Finset.Icc (-(H:ℤ)) H).card from
      card_image_le)).trans ?_
    rw [Int.card_Icc]
    exact_mod_cast (show ((H:ℤ)+1-(-(H:ℤ))).toNat ≤ 2*H+1 by omega)
  have ht : (T.card : ℝ) ≤ 2*(2*(H:ℝ)+1) := by
    have hte : T.card ≤ D.card + D.card := (card_le_card (erase_subset _ _)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    rw [two_mul]
    exact (Nat.cast_le.mpr hte).trans (by rw [Nat.cast_add]; exact add_le_add hd hd)
  have hquot (x : ℕ) (hx : x ∈ I n) : x / m n ≤ H := by
    have hxn := (mem_Icc.mp (mem_filter.mp hx).1).2
    exact (Nat.div_le_div_right (hxn.trans hh)).trans_eq (Nat.mul_div_cancel H hm)
  have shift {x y : ℕ} (hx : x ∈ I n) (hy : y ∈ I n)
      (he : y % m n = x % m n) : (y:ℤ)-x ∈ D := by
    have hq := hquot x hx
    have hr := hquot y hy
    have hq0 : 0 ≤ ((x / m n : ℕ):ℤ) := Nat.cast_nonneg _
    have hr0 : 0 ≤ ((y / m n : ℕ):ℤ) := Nat.cast_nonneg _
    refine mem_image.mpr ⟨((y / m n : ℕ):ℤ) - ((x / m n : ℕ):ℤ),
      mem_Icc.mpr (by omega), ?_⟩
    have e : y + m n * (x / m n) = x + m n * (y / m n) := by
      have := Nat.mod_add_div x (m n)
      have := Nat.mod_add_div y (m n)
      omega
    have e' := congrArg (Nat.cast : ℕ → ℤ) e
    simp only [Nat.cast_add,Nat.cast_mul] at e'
    linarith only [e']
  have cover : W n ⊆ pristine n ∪ D.biUnion R := by
    intro p hw
    obtain ⟨hab,hu,_,_,hs⟩ := mem_filter.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have hix := (mem_filter.mp ha).1
    have hiy := (mem_filter.mp hb).1
    have hxu := (mem_filter.mp hix).2.2
    have hyu := (mem_filter.mp hiy).2.2
    have hxy := hs.2.2.2.2
    let d := (p.2:ℤ) - p.1
    have hd : d ∈ D := shift hix hiy (supplyMod hs)
    have hde : (p.2:ℤ) = p.1 + d := by unfold d; omega
    by_cases h : p.1 ∈ B n
    · refine mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_union_left _ ?_⟩)
      refine mem_filter.mpr ⟨hw,hde,by omega,by omega,by rw [abs_le]; omega,?_⟩
      unfold DualSieve319.strong
      rw [show ((p.1:ℤ) + -(n:ℤ)).natAbs = n-p.1 by omega]
      exact ⟨(mem_filter.mp h).2,by omega⟩
    by_cases hi : ∀ a ∈ A n, a % m n = p.1 % m n → a = p.1
    · by_cases hj : ∀ b ∈ B n, b % m n = p.1 % m n → b = p.1 ∨ b = p.2
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,h,hi,hj⟩)
      push Not at hj
      obtain ⟨b,hb,hmod,hbx,hby⟩ := hj
      obtain ⟨hib,hbp⟩ := mem_filter.mp hb
      have hbu := (mem_filter.mp hib).2.2
      have ht' : (b:ℤ) - p.1 - n ∈ T :=
        mem_erase.mpr ⟨by omega,mem_union_right _ (mem_image_of_mem
          (fun j : ℤ => j - n) (shift hix hib hmod))⟩
      refine mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_union_right _
        (mem_biUnion.mpr ⟨_,ht',?_⟩)⟩)
      refine mem_filter.mpr ⟨hw,hde,by omega,by omega,by rw [abs_le]; omega,?_⟩
      unfold DualSieve319.strong
      rw [show ((p.1:ℤ) + ((b:ℤ)-p.1-n)).natAbs = n-b by omega]
      exact ⟨hbp,by omega⟩
    push Not at hi
    obtain ⟨a,ha,hmod,hax⟩ := hi
    obtain ⟨hia,hap⟩ := mem_filter.mp ha
    obtain ⟨hal,hau⟩ := (mem_filter.mp hia).2
    have ht' : (a:ℤ) - p.1 ∈ T :=
      mem_erase.mpr ⟨by omega,mem_union_left _ (shift hix hia hmod)⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_union_right _
      (mem_biUnion.mpr ⟨_,ht',?_⟩)⟩)
    refine mem_filter.mpr ⟨hw,hde,by omega,by omega,by rw [abs_le]; omega,?_⟩
    unfold DualSieve319.strong
    rw [show ((p.1:ℤ) + ((a:ℤ)-p.1)).natAbs = a by omega]
    exact ⟨hap,hal⟩
  have hsum (d : ℤ) : ((R d).card:ℝ) ≤ u + 2*(2*(H:ℝ)+1)*v := by
    have hnat : (R d).card ≤ (collTriple n d (-(n:ℤ))).card +
        ∑ t ∈ T, (collTriple n d t).card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    refine (Nat.cast_le.mpr hnat).trans ?_
    rw [Nat.cast_add,Nat.cast_sum]
    apply add_le_add (h0 d)
    calc
      _ ≤ ∑ _t ∈ T, v := sum_le_sum fun t htt => h1 d t (mem_erase.mp htt).1
      _ = (T.card:ℝ)*v := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ht hv
  have hnat : (W n).card ≤ (E n).card + ∑ d ∈ D, (R d).card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (pristine_le n) card_biUnion_le))
  refine (Nat.cast_le.mpr hnat).trans ?_
  rw [Nat.cast_add,Nat.cast_sum]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _d ∈ D, (u + 2*(2*(H:ℝ)+1)*v) := sum_le_sum fun d _ => hsum d
    _ = (D.card:ℝ)*(u+2*(2*(H:ℝ)+1)*v) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)

lemma bags (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in Filter.atTop, 1024 ≤ n → Even n →
    ((W n).card:ℝ) ≤ ((E n).card:ℝ) + ε * n / (Real.log n)^2 := by
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have large := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp lim
  filter_upwards [lim.eventually_ge_atTop 1,large.eventually_ge_atTop (2775/ε),
    tripleBound] with n hl hb hr
  intro hn _
  let t := Real.log n
  change 1 ≤ t at hl
  change 2775/ε ≤ t^((1:ℝ)/4) at hb
  let H := 2 * ⌈8 * Real.sqrt t⌉₊
  have hp : 0 < t := zero_lt_one.trans_le hl
  have hroot : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr hl
  obtain ⟨hm,_,hh⟩ := SiftU3.mLevel n hn hl
  have hcover : n ≤ H * m n := by
    change n ≤ ⌈8 * Real.sqrt t⌉₊ * (2 * m n) at hh
    simpa only [H,mul_assoc,mul_left_comm,mul_comm] using hh
  have hbound : 2*(H:ℝ)+1 ≤ 37 * Real.sqrt t := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 8 * Real.sqrt t by positivity)
    unfold H
    push_cast
    linarith only [hceil,hroot]
  have hsplit : t^((11:ℝ)/4) = Real.sqrt t * (t^2 * t^((1:ℝ)/4)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_two,← Real.rpow_add hp,← Real.rpow_add hp]
    norm_num
  have hsplit' : t^((13:ℝ)/4) = (Real.sqrt t)^2 * (t^2 * t^((1:ℝ)/4)) := by
    rw [Real.sq_sqrt hp.le,← Real.rpow_two,← Real.rpow_add hp,mul_comm t,← Real.rpow_add_one hp.ne']
    norm_num
  have hp0 (d : ℤ) :
      ((collTriple n d (-(n:ℤ))).card:ℝ) ≤ n/t^((11:ℝ)/4) := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa using hr d (-(n:ℤ))
  have hp1 (d a : ℤ) (ha : a ≠ -(n:ℤ)) :
      ((collTriple n d a).card:ℝ) ≤ n/t^((13:ℝ)/4) := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa [ha] using hr d a
  refine (bagsCover hm hcover (by positivity) (by positivity) hp0 hp1).trans ?_
  apply add_le_add le_rfl
  calc
    _ ≤ 37 * Real.sqrt t * (n/t^((11:ℝ)/4) +
          2 * (37 * Real.sqrt t) * (n/t^((13:ℝ)/4))) := by gcongr
    _ = (2775 / t^((1:ℝ)/4)) * n / t^2 := by
      rw [hsplit,hsplit']
      field_simp
      ring
    _ ≤ ε * n / t^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ he] at hb
      rwa [mul_comm]

end
end CountGJ
end

section
open Finset Filter
open scoped Classical
namespace CountGJ
noncomputable section
open CellP

private def corrQ (p : ℕ) : ℝ :=
  ((p:ℝ)-2)*p / ((p:ℝ)-1)^2

private lemma corrQ_bounds {p : ℕ} (hp : 3 ≤ p) : 0 ≤ corrQ p ∧ corrQ p ≤ 1 := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hp₁ : 0 < (p:ℝ)-1 := by linarith
  have hp₂ : 0 < (p:ℝ)-2 := by linarith
  unfold corrQ
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

private lemma corrQ_prod (y : ℕ) (hy : 2 ≤ y) : 1/2 ≤ ∏ p ∈ oddP y, corrQ p := by
  have tel (k : ℕ) (hk : 2 ≤ k) :
      (∏ p ∈ Icc 3 k, corrQ p) = (k:ℝ)/(2*(k-1)) := by
    induction k,hk using Nat.le_induction with
    | base => norm_num [show Icc 3 2 = ∅ by decide]
    | succ k hk ih =>
      rw [prod_Icc_succ_top (by omega), ih, corrQ, Nat.cast_succ]
      have h : (2:ℝ) ≤ k := by exact_mod_cast hk
      have h₀ : 0 < (k:ℝ) := by linarith
      have h₁ : 0 < (k:ℝ)-1 := by linarith
      have h₂ : 0 < (k:ℝ)+1-1 := by linarith
      field_simp
      ring
  have hsub : oddP y ⊆ Icc 3 y := by
    intro p hp
    obtain ⟨hp2,hpy⟩ := mem_erase.mp hp
    obtain ⟨hy',hp'⟩ := Nat.mem_primesLE.mp hpy
    exact mem_Icc.mpr ⟨by have := hp'.two_le; omega,hy'⟩
  have hy' : (2:ℝ) ≤ y := by exact_mod_cast hy
  calc
    _ ≤ (y:ℝ) / (2*(y-1)) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    _ = ∏ p ∈ Icc 3 y, corrQ p := (tel _ hy).symm
    _ ≤ _ := prod_le_prod_of_subset_of_le_one₀ hsub
      (fun _ hp => (corrQ_bounds (mem_Icc.mp hp).1).1)
      (fun _ hp _ => (corrQ_bounds (mem_Icc.mp hp).1).2)

private lemma qProd :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ tau n → ∀ s : ℕ,
      c ≤ mulP (oddP (boundP n)) s {0} * tau n := by
  obtain ⟨C,hC,hM⟩ := RoughH.mertens
  have hc : 0 < C := by linarith
  refine ⟨1/(2*C), by positivity, ?_⟩
  intro n hτ s
  let y := boundP n
  have hy : 2 ≤ y := Nat.le_floor (by
    push_cast
    linarith [Real.add_one_le_exp (tau n)])
  have hlog : Real.log y ≤ tau n :=
    (Real.log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (Real.exp_pos _).le)
  let μ (p : ℕ) := (1:ℝ) / p
  have hμ (p : ℕ) (hp : p ∈ y.primesLE) :
      0 ≤ μ p ∧ μ p*p ≤ (1:ℕ) ∧ μ p*p ≤ (p:ℝ)-1 := by
    have hpp := Nat.prime_of_mem_primesLE hp
    unfold μ
    rw [div_mul_cancel₀ _ (by exact_mod_cast hpp.ne_zero)]
    have : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
    exact ⟨by positivity, by norm_num, by linarith⟩
  have hpos : ∀ p ∈ y.primesLE, 0 ≤ 1 - μ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    exact sub_nonneg.mpr ((div_le_iff₀ (by exact_mod_cast hpp.pos : (0:ℝ) < p)).mpr
      (by rw [one_mul]; exact_mod_cast hpp.one_le))
  have hP := (hM y hy 1 le_rfl (by decide) μ hμ).1
  rw [pow_one] at hP
  have hbound : 1 ≤ C * tau n * (∏ p ∈ y.primesLE, (1 - μ p)) :=
    hP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hc.le)
      (prod_nonneg hpos))
  have hp2 : 2 ∈ y.primesLE := Nat.mem_primesLE.mpr ⟨hy,Nat.prime_two⟩
  rw [← prod_erase_mul _ _ hp2, show 1-μ 2 = 1/2 by norm_num [μ]] at hbound
  have hprod : (∏ p ∈ oddP y, (1 - μ p)) * (1 / 2) ≤ mulP (oddP y) s {0} := by
    refine (mul_le_mul_of_nonneg_left (corrQ_prod y hy)
      (prod_nonneg (s := oddP y) (fun p hp => hpos p (mem_erase.mp hp).2))).trans ?_
    unfold mulP
    rw [← prod_mul_distrib]
    apply prod_le_prod₀
    · intro p hp
      obtain ⟨hp2,hpy⟩ := mem_erase.mp hp
      have := (Nat.prime_of_mem_primesLE hpy).two_le
      exact mul_nonneg (hpos _ hpy) (corrQ_bounds (by omega : 3 ≤ p)).1
    intro p hp
    obtain ⟨hp2,hpy⟩ := mem_erase.mp hp
    have hh : (3:ℝ) ≤ p := by
      have := (Nat.prime_of_mem_primesLE hpy).two_le
      exact_mod_cast (show 3 ≤ p by omega)
    have h₀ : 0 < (p:ℝ) := by linarith
    have h₁ : 0 < (p:ℝ)-1 := by linarith
    have hcard : ((res s {0} p).card:ℝ) ≤ 1 := by
      exact_mod_cast (card_erase_le.trans (card_image_le.trans (le_of_eq (card_singleton (0:ℕ)))) :
        (res s {0} p).card ≤ 1)
    calc
      _ = 1 - 1/((p:ℝ)-1) := by unfold μ corrQ; field_simp; ring
      _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right hcard h₁.le) _
  have ht : 0 < tau n := by linarith
  have hstep := hbound.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  change 1/(2*C) ≤ mulP (oddP y) s {0} * tau n
  rw [div_le_iff₀ (by positivity)]
  linarith only [hstep]

private lemma qWeight {X u : ℕ} (hX : 1 ≤ X) (l : ℕ) (hu : u ≤ X)
    (V : Finset ℕ) (hV : V ⊆ Ico l u) (T : Finset ℕ) (hT : V.filter Nat.Prime ⊆ T) :
    (∑ q ∈ V, tw q) ≤ (T.card:ℝ) * Real.log X := by
  change (∑ q ∈ V, if q.Prime then Real.log q else (0:ℝ)) ≤ _
  rw [← sum_filter]
  refine le_trans (b := ∑ _ ∈ V.filter Nat.Prime, Real.log X) ?_ ?_
  · apply sum_le_sum
    intro q hq
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    exact Real.log_le_log (by exact_mod_cast hp.pos)
      (Nat.cast_le.mpr ((mem_Ico.mp (hV hi)).2.le.trans hu))
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hT))
      (Real.log_nonneg (by exact_mod_cast hX))

private lemma tauTopQ : Tendsto tau atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma plainPrimes (hs : GW9.SieveInput) :
    ∀ᶠ X : ℕ in atTop, 1024 ≤ X → ∀ l u : ℕ, X ≤ 4*l → l ≤ u → u ≤ X →
    X ≤ 1000*(u-l) →
    1/2000 * (X:ℝ) ≤ (((Ico l u).filter Nat.Prime).card:ℝ) * Real.log X := by
  filter_upwards [hs 0, tauTopQ.eventually_ge_atTop 2000] with X h ht
  intro hX l u hl hlu hu hlen
  obtain ⟨_,hcut,hcut'⟩ := DualSieve319.cuts_info (r:=1) (by decide) hX
    (by simp only [Nat.cast_one,mul_one]; change 32 ≤ tau X; linarith)
  have hb : 4*boundP X < X := (Nat.mul_le_mul_left 4 hcut).trans_lt hcut'
  obtain ⟨e,he,herr,hf⟩ := h hX (by linarith)
  have hm := (abs_le.mp (hf 1 0 l u ∅ ⟨0,rfl⟩ hlu hu (by omega) (card_empty))).1
  have hp : mulP (oddP (boundP X)) 0 ∅ = 1 := by simp [mulP,res]
  rw [hp,mul_one] at hm
  have hsmall : 2000 * e ≤ X := by
    have hτ : 2000 ≤ (12 * tau X) * tau X := by nlinarith
    rw [pow_zero,mul_one] at herr
    linarith only [herr,mul_le_mul_of_nonneg_right hτ he]
  have hcount := qWeight (X:=X) (by omega) l hu
    ((Ico l u).filter (good (oddP (boundP X)) 1 0 ∅)) (filter_subset _ _)
    ((Ico l u).filter Nat.Prime) (filter_subset_filter _ (filter_subset _ _))
  have hlen' : (X:ℝ) ≤ 1000*((u-l:ℕ):ℝ) := by exact_mod_cast hlen
  linarith only [hm,hsmall,hcount,hlen']

private lemma primeRough {X s q : ℕ} (hX : 1024 ≤ X) (hs : Even s)
    (hq : q.Prime) (hq' : X ≤ 2*q)
    (hg : good (oddP (boundP (2*X))) 1 s {0} q) :
    Real.sqrt (Real.log (2*X:ℕ)) < Real.log (q+s).minFac := by
  let p := (q+s).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ q+s := Nat.minFac_dvd _
  have h2 : p ≠ 2 := by
    intro h
    rw [h] at hd
    have hs' := even_iff_two_dvd.mp hs
    have hqe : 2 ∣ q := by omega
    rcases (Nat.dvd_prime hq).mp hqe with e|e <;> omega
  have hgt : boundP (2*X) < p := by
    by_contra! ht
    have hm : p ∈ oddP (boundP (2*X)) :=
      mem_erase.mpr ⟨h2,Nat.mem_primesLE.mpr ⟨ht,hp⟩⟩
    exact hg p hm 0 (mem_singleton_self _) (by simpa using Nat.mod_eq_zero_of_dvd hd)
  have hlt : Real.exp (tau (2*X)) < (p:ℝ) := Nat.lt_of_floor_lt hgt
  exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mpr hlt

private lemma tauDouble {X : ℕ} (hX : 1024 ≤ X) : tau (2*X) ≤ 2*tau X := by
  have h2 : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hx : 0 < (X:ℝ) := by positivity
  have hl := Real.log_le_log (show 0 < ((2*X:ℕ):ℝ) by positivity)
    (show ((2*X:ℕ):ℝ) ≤ (X:ℝ)^2 by push_cast; nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hh : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  unfold tau
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hh]; linarith⟩

private lemma highPrimes (hs : GW9.SieveInput) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ X : ℕ in Filter.atTop, 1024 ≤ X → ∀ s : ℕ, Even s →
    a * X ≤ ((high X s).card:ℝ) * Real.log X * Real.sqrt (Real.log X) := by
  obtain ⟨c,hc,hprod⟩ := qProd
  refine ⟨c/4000,by positivity,?_⟩
  have twice : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_mono (fun X : ℕ => by change X ≤ 2*X; omega) tendsto_id
  filter_upwards [twice.eventually (hs 1), (tauTopQ.comp twice).eventually_ge_atTop 32,
    (tauTopQ.comp twice).eventually_ge_atTop (4000/c),eventually_ge_atTop 3000]
    with X h ht hbig hX'
  intro hX s he
  change 32 ≤ tau (2*X) at ht
  change 4000/c ≤ tau (2*X) at hbig
  have hτ : 2 ≤ tau (2*X) := by linarith
  have h₀ : 0 < tau (2*X) := by linarith
  have hXX : 1024 ≤ 2*X := by omega
  obtain ⟨_,hcut,hcut'⟩ := DualSieve319.cuts_info (r:=1) (by decide) hXX
    (by simpa [tau] using ht)
  have hb : 4*boundP (2*X) < 2*X := (Nat.mul_le_mul_left 4 hcut).trans_lt hcut'
  let l := 570*X/1000+1
  let u := 572*X/1000
  have hu : l ≤ u ∧ u ≤ X ∧ boundP (2*X) < l ∧ X ≤ 1000*(u-l) := by
    dsimp [l,u]; omega
  obtain ⟨e,he0,herr,hf⟩ := h hXX hτ
  have hraw := (abs_le.mp (hf 1 s l u {0} ⟨0,rfl⟩ hu.1 (by have := hu.2.1; omega)
    hu.2.2.1 (card_singleton _))).1
  have hsieve : 4000*(e*tau (2*X)) ≤ c*(2*X) := by
    rw [pow_one] at herr
    have hτ' : 4000 ≤ c*(12*tau (2*X))^2 := by
      have hc' := (div_le_iff₀ hc).mp hbig
      have hsq : tau (2*X) ≤ (12*tau (2*X))^2 := by nlinarith
      exact hc'.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsq hc.le)
    rw [Nat.cast_mul,Nat.cast_ofNat] at herr
    linarith only [mul_le_mul_of_nonneg_left herr hc.le,
      mul_le_mul_of_nonneg_right hτ' (mul_nonneg he0 h₀.le)]
  let V := (Ico l u).filter (good (oddP (boundP (2*X))) 1 s {0})
  have hsub : V.filter Nat.Prime ⊆ high X s := by
    intro q hq
    obtain ⟨hv,hprime⟩ := mem_filter.mp hq
    obtain ⟨hi,hg⟩ := mem_filter.mp hv
    have hlow := (mem_Ico.mp hi).1
    have hq' : X ≤ 2*q := by unfold l at hlow; omega
    exact mem_filter.mpr ⟨hi, hprime, primeRough hX he hprime hq' hg⟩
  have hcount := qWeight (X:=X) (by omega) l hu.2.1 V (filter_subset _ _) (high X s) hsub
  have hlen : (X:ℝ) ≤ 1000*((u-l:ℕ):ℝ) := by exact_mod_cast hu.2.2.2
  have hbudget : c*X ≤ 1000 * (((u-l:ℕ):ℝ)*mulP (oddP (boundP (2*X))) s {0}) *
      tau (2*X) := by
    linarith only [mul_le_mul_of_nonneg_left hlen hc.le,
      mul_le_mul_of_nonneg_left (hprod (2*X) hτ s) (by positivity : 0 ≤ ((u-l:ℕ):ℝ))]
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hlim := mul_le_mul_of_nonneg_left (tauDouble hX)
    (show 0 ≤ ((high X s).card:ℝ)*Real.log X by positivity)
  change c/4000 * X ≤ ((high X s).card:ℝ) * Real.log X * tau X
  dsimp [V] at hcount
  linarith only [hbudget,hsieve,hlim,mul_le_mul_of_nonneg_right hcount h₀.le,
    mul_le_mul_of_nonneg_right hraw h₀.le]

lemma primes (hs : GW9.SieveInput) : ∃ a : ℝ, 0 < a ∧ ∀ᶠ X : ℕ in Filter.atTop,
    1024 ≤ X → a * X ≤ ((low X).card:ℝ) * Real.log X ∧
    a * X ≤ ((tail X).card:ℝ) * Real.log X ∧ ∀ s : ℕ, s ≤ X → Even s →
      a * X ≤ ((high X s).card:ℝ) * Real.log X * Real.sqrt (Real.log X) := by
  obtain ⟨a,ha,h⟩ := highPrimes hs
  refine ⟨min (1/2000) a, by positivity,?_⟩
  filter_upwards [plainPrimes hs,h,eventually_ge_atTop 3000] with X hp hq hlarge
  intro hX
  have hbase := mul_le_mul_of_nonneg_right (min_le_left (1/2000:ℝ) a)
    (by positivity : 0 ≤ (X:ℝ))
  refine ⟨hbase.trans ?_, hbase.trans ?_,?_⟩
  · exact hp hX (280*X/1000+1) (282*X/1000) (by omega) (by omega) (by omega) (by omega)
  · exact hp hX (505*X/1000+1) (510*X/1000) (by omega) (by omega) (by omega) (by omega)
  · intro s _ he
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ a) (by positivity)) (hq hX s he)

end
end CountGJ
end

section
open Finset Filter
open scoped Classical
namespace CountGJ
noncomputable section

lemma rawMany (X : ℕ) (hX : 1024 ≤ X) {a : ℝ} (ha : 0 < a)
    (hl : a * X ≤ ((low X).card:ℝ) * Real.log X)
    (hh : ∀ s : ℕ, s ≤ X → Even s →
      a * X ≤ ((high X s).card:ℝ) * Real.log X * Real.sqrt (Real.log X))
    (hc : ∃ V : Finset ℕ, Real.sqrt (Real.log X) ≤ 2000 * (V.card:ℝ) ∧
      ∀ s ∈ V, 150*X ≤ 1000*s ∧ 1000*s ≤ 152*X ∧ Even s ∧
       ∀ n ∈ Ico X (2*X), 2*m n ∣ s) :
    a^2/2000 * (X:ℝ)^2 ≤ (∑ n ∈ ev X, ((W n).card:ℝ)) * Real.log X^2 := by
  obtain ⟨V,hsize,hV⟩ := hc
  let L := Real.log X
  have hx : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hsub (s : ℕ) (hs : s ∈ V) :
      (a*X)^2 ≤ ((low X).card:ℝ) * (high X s).card * (L^2 * Real.sqrt L) := by
    obtain ⟨_,h,e,_⟩ := hV s hs
    have hc := hh s (by omega) e
    rw [sq]
    refine le_trans (mul_le_mul hl hc (by positivity) (by change 0 ≤ _ * L; positivity)) ?_
    unfold L
    exact le_of_eq (by ring)
  have sum := sum_le_sum hsub
  rw [sum_const,nsmul_eq_mul,← sum_mul] at sum
  have hs := sum.trans (mul_le_mul_of_nonneg_right (sumRows hX hV)
    (by positivity : 0 ≤ L^2 * Real.sqrt L))
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hx)
  have hz := mul_le_mul_of_nonneg_right hsize (sq_nonneg (a*(X:ℝ)))
  change Real.sqrt L * _ ≤ _ at hz
  change a^2/2000 * (X:ℝ)^2 * Real.sqrt L ≤ (∑ n ∈ ev X, ((W n).card:ℝ)) * L^2 * Real.sqrt L
  linarith only [hz, hs]

lemma cleanMany (a : ℝ) (ha : 0 < a)
    (hraw : ∀ᶠ X : ℕ in atTop,
       a*(X:ℝ)^2 ≤ (∑ n ∈ ev X, ((W n).card:ℝ)) * Real.log X^2) :
    ∀ᶠ X : ℕ in atTop, a/2*(X:ℝ)^2 ≤ (∑ n ∈ ev X, ((E n).card:ℝ)) * Real.log X^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (bags (a/4) (by positivity))
  filter_upwards [hraw,eventually_ge_atTop N,eventually_ge_atTop 1024] with X hs hX hn
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have step : ∀ n ∈ ev X, ((W n).card:ℝ) * Real.log X^2 ≤
      ((E n).card:ℝ) * Real.log X^2 + a/4*(2*X) := by
    intro n h
    obtain ⟨hi,he⟩ := mem_filter.mp h
    obtain ⟨hx,hu⟩ := mem_Ico.mp hi
    have hh := hN n (by omega) (by omega) he
    have hl := Real.log_le_log (show (0:ℝ)<X by exact_mod_cast (show 0 < X by omega))
      (Nat.cast_le.mpr hx)
    have hln := hlog.trans_le hl
    refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_
    rw [add_mul]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ a/4*n / Real.log n^2 * Real.log n^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le hl 2) (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity : Real.log n^2 ≠ 0)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hu.le) (by positivity)
  have he := sum_le_sum step
  rw [← sum_mul, sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul] at he
  have hcard : ((ev X).card:ℝ) ≤ X := by
    have hh : (ev X).card ≤ X := (card_le_card (filter_subset _ (Ico X (2*X)))).trans
      (by rw [Nat.card_Ico]; omega)
    exact_mod_cast hh
  have hb := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ a/4*(2*X))
  linarith only [hs,he,hb]

lemma average (hs : GW9.SieveInput) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    (∀ᶠ X : ℕ in atTop, a*(X:ℝ)^2 ≤ (∑ n ∈ ev X, ((E n).card:ℝ)) * Real.log X^2) ∧
    ∀ᶠ n : ℕ in atTop, 1024 ≤ n → b*n ≤ ((tail n).card:ℝ) * Real.log n := by
  obtain ⟨a,ha,h⟩ := primes hs
  refine ⟨a^2/2000/2,a,by positivity,ha,cleanMany _ (by positivity) ?_,?_⟩
  · filter_upwards [h,shifts,eventually_ge_atTop 1024] with X hx hv hX
    exact rawMany X hX ha (hx hX).1 (hx hX).2.2 hv
  · filter_upwards [h] with n ht
    exact fun hn => (ht hn).2.1

end
end CountGJ
end

section
open Finset Filter
open scoped Classical
namespace CountGJ
noncomputable section


private def ratGJ (k : ℕ) : ℝ := (k : ℝ) / k.totient
private def baseGJ (p : ℕ) : ℝ := (p:ℝ)^2 / ((p:ℝ)^2-1)

private lemma baseGJ_le {p : ℕ} (hp : 2 ≤ p) : 1 ≤ baseGJ p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold baseGJ
  rw [one_le_div (by nlinarith)]
  linarith

private lemma powersGJ_bound (N : ℕ) (hN : 1 ≤ N) :
    (∏ p ∈ N.primesLE, (1 + 6/(p:ℝ)^2)) ≤ 64 := by
  have hstep (k : ℕ) (hk : 1 ≤ k) :
      (∏ p ∈ Icc 2 k, baseGJ p) = 2*(k:ℝ)/(k+1) := by
    induction k,hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [prod_Icc_succ_top (by omega), ih, baseGJ, Nat.cast_succ]
      have h : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hd : 0 < ((k:ℝ)+1)^2 - 1 := by nlinarith
      field_simp
      ring
  have hsub : N.primesLE ⊆ Icc 2 N := by
    intro p hp
    obtain ⟨hN',hp'⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨hp'.two_le,hN'⟩
  have hprod : (∏ p ∈ N.primesLE, baseGJ p) ≤ 2 := by
    refine (prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => zero_le_one.trans (baseGJ_le (mem_Icc.mp (hsub hp)).1))
      (fun p hp _ => baseGJ_le (mem_Icc.mp hp).1)).trans ?_
    rw [hstep N hN, div_le_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ ∏ p ∈ N.primesLE, (baseGJ p)^6 := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
      intro p hp
      have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      have h0 : 0 < (p:ℝ)^2 - 1 := by nlinarith
      have e : baseGJ p = 1 + 1 / ((p:ℝ)^2 - 1) := by
        unfold baseGJ
        field_simp
        ring
      rw [e]
      have ht := one_add_mul_le_pow
        (show (-2:ℝ) ≤ 1/((p:ℝ)^2-1) by exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) 6
      push_cast at ht
      refine le_trans ?_ ht
      rw [← mul_div_assoc, mul_one]
      exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) h0 (by linarith)) _
    _ = (∏ p ∈ N.primesLE, baseGJ p)^6 := by rw [prod_pow]
    _ ≤ (2:ℝ)^6 := pow_le_pow_left₀ (prod_nonneg fun _ hp =>
      zero_le_one.trans (baseGJ_le (mem_Icc.mp (hsub hp)).1)) hprod _
    _ = _ := by norm_num

private lemma ratGJ_expand {k N : ℕ} (hk : 0 < k) (hN : k ≤ N) :
    ratGJ k ^ 2 ≤ ∑ t ∈ N.primesLE.powerset,
       if t ⊆ k.primeFactors then ∏ p ∈ t, 6/(p:ℝ) else 0 := by
  have hphi : (k.totient:ℝ) = k * ∏ p ∈ k.primeFactors, (1 - 1/(p:ℝ)) := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors k)
    push_cast at h
    simpa only [one_div] using h
  have hrat : ratGJ k = ∏ p ∈ k.primeFactors, (1 - 1/(p:ℝ))⁻¹ := by
    unfold ratGJ
    rw [hphi, ← div_div, div_self (by positivity : (k:ℝ) ≠ 0),
      one_div, prod_inv_distrib]
  have hsubset : k.primeFactors ⊆ N.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hk (Nat.dvd_of_mem_primeFactors hp)).trans hN,
      Nat.prime_of_mem_primeFactors hp⟩
  have hfilter : N.primesLE.powerset.filter (fun t => t ⊆ k.primeFactors) =
      k.primeFactors.powerset := by
    ext t
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hsubset,h⟩⟩
  rw [← sum_filter,hfilter, ← prod_one_add, hrat, ← prod_pow]
  apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp' : 0 < (p:ℝ) := by linarith
  have hp1 : 0 < (p:ℝ) - 1 := by linarith
  rw [show (1 - 1/(p:ℝ))⁻¹ = (p:ℝ)/(p-1) by field_simp]
  field_simp
  nlinarith only [sq_nonneg ((p:ℝ)-2), h]

private lemma meanGJ_bound (N : ℕ) (hN : 1 ≤ N) (D : Finset ℕ)
    (hd : ∀ k ∈ D, 0 < k ∧ k ≤ N) : (∑ k ∈ D, ratGJ k ^ 2) ≤ (N:ℝ)*64 := by
  have mass (t : Finset ℕ) (ht : t ∈ N.primesLE.powerset) :
      (∑ k ∈ D, if t ⊆ k.primeFactors then ∏ p ∈ t, 6/(p:ℝ) else 0) ≤
      (N:ℝ) * (∏ p ∈ t, 6/(p:ℝ)^2) := by
    let b := ∏ p ∈ t, p
    have hb : 0 < b := prod_pos (fun p hp =>
      (Nat.prime_of_mem_primesLE (mem_powerset.mp ht hp)).pos)
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
    have hs : (D.filter (fun k => t ⊆ k.primeFactors)) ⊆
        (range N.succ).filter (fun k => k ≠ 0 ∧ b ∣ k) := by
      intro k hk
      obtain ⟨hk,htk⟩ := mem_filter.mp hk
      have h := hd k hk
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), h.1.ne',
        dvd_trans (prod_dvd_prod_of_subset _ _ _ htk) k.prod_primeFactors_dvd⟩
    have hc := (card_le_card hs).trans_eq (Nat.card_multiples' N b)
    have hc' : ((D.filter (fun k => t ⊆ k.primeFactors)).card:ℝ) ≤ (N:ℝ) / b := by
      rw [le_div_iff₀ hb']
      exact_mod_cast (Nat.mul_le_mul_right b hc).trans (Nat.div_mul_le_self N b)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc' (prod_nonneg (fun p hp => by positivity))).trans_eq ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    unfold b
    rw [Nat.cast_prod, ← prod_div_distrib]
    exact prod_congr rfl (fun p _ => by rw [div_div, sq])
  calc
    _ ≤ ∑ k ∈ D, ∑ t ∈ N.primesLE.powerset,
         if t ⊆ k.primeFactors then ∏ p ∈ t, 6/(p:ℝ) else 0 :=
      sum_le_sum (fun k hk => ratGJ_expand (hd k hk).1 (hd k hk).2)
    _ ≤ ∑ t ∈ N.primesLE.powerset, (N:ℝ) * ∏ p ∈ t, 6/(p:ℝ)^2 := by
      rw [sum_comm]
      exact sum_le_sum mass
    _ ≤ _ := by
      rw [← mul_sum, ← prod_one_add]
      exact mul_le_mul_of_nonneg_left (powersGJ_bound N hN) (Nat.cast_nonneg _)

lemma swap_info {n : ℕ} {J : Finset ℕ} {g : ℕ → ℕ} (hj : J ⊆ E n)
    (hg : ∀ x ∈ J, supply n x (g x)) :
    Set.InjOn g J ∧ J.image g ⊆ B n ∧ Disjoint J (B n) ∧
      ∀ i : ℕ, ((B n).filter fun x => x % (2*m n) = i).card =
        (((B n \ J.image g) ∪ J).filter fun x => x % (2*m n) = i).card := by
  have hi : Set.InjOn g J := by
    intro x hx y hy hxy
    have hx' := (mem_filter.mp (hj hx)).1
    have hy' := (mem_filter.mp (hj hy)).2.2.2.2.2.1
    have hmod : x % (2*m n) = y % (2*m n) :=
      (hg x hx).2.1.trans (by rw [hxy]; exact (hg y hy).2.1.symm)
    exact hy' x hx' (Nat.ModEq.of_dvd (dvd_mul_left (m n) 2) hmod)
  have hsub : J.image g ⊆ B n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hg x hx).1
  have hdis : Disjoint J (B n) := disjoint_left.mpr
    fun x hx => (mem_filter.mp (hj hx)).2.2.1
  refine ⟨hi,hsub,hdis,?_⟩
  intro i
  let f := fun x => x % (2*m n) = i
  have him : (J.image g).filter f = (J.filter f).image g := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,(hg x hx).2.1.trans hy'⟩,rfl⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem _ hx, (hg x hx).2.1.symm.trans hx'⟩
  have hc : ((J.image g).filter f).card = (J.filter f).card := by
    rw [him,card_image_of_injOn (hi.mono (by intro x hx; exact (mem_filter.mp hx).1))]
  have hs : (J.image g).filter f ⊆ (B n).filter f := filter_subset_filter _ hsub
  have hd : Disjoint (((B n).filter f) \ ((J.image g).filter f)) (J.filter f) :=
    hdis.symm.mono (sdiff_subset.trans (filter_subset _ _)) (filter_subset _ _)
  change ((B n).filter f).card = (((B n \ J.image g) ∪ J).filter f).card
  have eq : (B n \ J.image g).filter f = (B n).filter f \ (J.image g).filter f := by
    ext x
    simp only [Finset.mem_sdiff,mem_filter]
    tauto
  rw [filter_union,eq, card_union_of_disjoint hd, ← hc,
      card_sdiff_add_card_eq_card hs]

private lemma massGJ_point :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, Even n → ((E n).card:ℝ) ≤ K*Y n := by
  obtain ⟨K,hK,N,hN⟩ := Conjectures.TriangleLogSaving.Gu03
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1024,
    lim.eventually_ge_atTop 16] with n hn hn' hL he
  change 16 ≤ Real.log n at hL
  have hL' : 0 < Real.log n := by linarith
  have hr : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.2 hL'
  have hroot : 4*Real.sqrt (Real.log n) ≤ Real.log n := by
    nlinarith only [Real.sq_sqrt hL'.le,hL,sq_nonneg (Real.sqrt (Real.log n)-4)]
  have hBU : B n ⊆ U n := by
    intro y hy
    obtain ⟨hi,hp⟩ := mem_filter.mp hy
    have hy' := (mem_filter.mp hi).2.2
    refine mem_filter.mpr ⟨hi,?_⟩
    rw [hp.minFac_eq]
    have hn0 : 0 < n := by omega
    have hn2 : 0 < (n:ℝ) / 2 := by positivity
    have hny : (n:ℝ)/2 ≤ (n-y:ℕ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (show n ≤ (n-y)*2 by omega)
    have hl := Real.log_le_log hn2 hny
    rw [Real.log_div (by positivity) (by norm_num)] at hl
    linarith only [hl,hroot,hL,Real.log_two_lt_d9]
  have hex (x : ℕ) (hx : x ∈ E n) : ∃ y, supply n x y := by
    obtain ⟨y,_,hy⟩ := (mem_filter.mp hx).2.2.2.2.2.2
    exact ⟨y,hy⟩
  choose! g hg using hex
  have hh := (swap_info (Subset.refl (E n)) hg).2.2.2
  let C := (B n \ (E n).image g) ∪ E n
  have hC : C ⊆ U n := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact hBU (mem_sdiff.mp hx).1
    · exact (mem_filter.mp hx).2.1
  let V := (I n).filter fun x => n < x.minFac^4
  have hs : E n ⊆ V.filter (fun x => ¬ (x ∈ B n ↔ x ∈ C)) := by
    intro x hx
    have hA := (mem_filter.mp hx).1
    obtain ⟨hi,hp⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,
      fun h => (mem_filter.mp hx).2.2.1 (h.mpr (mem_union_right _ hx))⟩
    rw [hp.minFac_eq]
    have hm := (mem_filter.mp hi).2.1
    have hx' : 5 ≤ x := by omega
    have hsq : x^2 ≤ x^4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  let D := V.filter fun x => ¬ (x ∈ B n ↔ x ∈ C)
  have bound : (D.card:ℝ) * Real.sqrt (Real.log n) ≤
      K * (((n:ℝ)/(Real.log n)^2)*n/(n.totient:ℝ)) * Real.sqrt (Real.log n) :=
    hN n hn hn' he _ le_rfl hroot C
      ⟨fun x hx => (mem_filter.mp (hC hx)).1, fun x hx => (mem_filter.mp (hC hx)).2⟩
      (fun i _ => hh i)
  have hY : ((n:ℝ)/(Real.log n)^2)*n/(n.totient:ℝ) = Y n := by
    unfold Y
    rw [div_mul_eq_mul_div,div_div,sq (n:ℝ)]
  rw [hY] at bound
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (le_of_mul_le_mul_right bound hr)

private lemma priceGJ {X n : ℕ} (hx : 1024 ≤ X) (hn : n ∈ ev X) :
    Y n * (Real.log X)^2 ≤ 2 * X * ratGJ n := by
  have ⟨hn1,hn2⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hX : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hl : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hL := pow_le_pow_left₀ (Real.log_nonneg hX)
    (Real.log_le_log (by linarith : (0:ℝ) < X) (by exact_mod_cast hn1 : (X:ℝ) ≤ n)) 2
  have hY : 0 ≤ Y n := by unfold Y; positivity
  calc
    _ ≤ Y n * (Real.log n)^2 := mul_le_mul_of_nonneg_left hL hY
    _ = (n:ℝ) * ratGJ n := by
      unfold Y ratGJ
      have hφ : 0 < (n.totient:ℝ) :=
        by exact_mod_cast Nat.totient_pos.mpr (show 0 < n by omega)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn2.le)
      (by unfold ratGJ; positivity)

private lemma heavyGJ_count {X a K S b R : ℝ} (hX : 0 < X) (ha : 0 < a) (hK : 0 < K)
    (hS : S^2 ≤ X * (2 * X * 64))
    (hR : R^2 ≤ b * (2 * X * 64))
    (hs : a*X^2 ≤ 2*X*(a/48*S + K*R)) :
    a^2 / (2048*K^2) * X ≤ b := by
  have hSm : S ≤ 12*X := by nlinarith only [hS, hX, sq_nonneg (S-12*X)]
  have hR' : a * X ≤ 4 * K * R := by
    apply le_of_mul_le_mul_left _ hX
    linarith only [hs,mul_le_mul_of_nonneg_left hSm (mul_pos ha hX).le]
  have hr := pow_le_pow_left₀ (mul_pos ha hX).le hR' 2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hX
  linarith only [hr, mul_le_mul_of_nonneg_left hR (sq_nonneg K)]

lemma many {a : ℝ} (ha : 0 < a)
    (hs : ∀ᶠ X : ℕ in Filter.atTop,
      a*(X:ℝ)^2 ≤ (∑ n ∈ ev X, ((E n).card:ℝ)) * (Real.log X)^2) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ᶠ X : ℕ in Filter.atTop,
      δ * (ev X).card ≤ (((ev X).filter fun n => c*Y n ≤ ((E n).card:ℝ)).card:ℝ) := by
  obtain ⟨K,hK,hN⟩ := massGJ_point
  obtain ⟨N,hN⟩ := eventually_atTop.mp hN
  let c := a/48
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, a^2/(2048*K^2), hc, by positivity, ?_⟩
  filter_upwards [hs,eventually_ge_atTop N, eventually_ge_atTop 1024] with X h hX hx
  let D := ev X
  let T := D.filter fun n => c*Y n ≤ ((E n).card:ℝ)
  have hTD : T ⊆ D := filter_subset _ _
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hD : D.card ≤ X := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    omega
  have hD' : (D.card:ℝ) ≤ X := by exact_mod_cast hD
  have hsq (S : Finset ℕ) (hS : S ⊆ D) :
      (∑ n ∈ S, ratGJ n)^2 ≤ (S.card:ℝ) * (2*(X:ℝ)*64) := by
    apply sq_sum_le_card_mul_sum_sq.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := meanGJ_bound (2*X) (by omega) S (fun n hn => by
      have h' := mem_Ico.mp (mem_filter.mp (hS hn)).1
      omega)
    push_cast at hh
    exact hh
  have hpoint (n : ℕ) (hn : n ∈ D) :
      ((E n).card:ℝ) * (Real.log X)^2 ≤
        2 * X * (c*ratGJ n + if n ∈ T then K*ratGJ n else 0) := by
    have hp := priceGJ hx hn
    by_cases ht : n ∈ T
    · have hhn := mem_Ico.mp (mem_filter.mp hn).1
      have h1 := hN n (hX.trans hhn.1) (mem_filter.mp hn).2
      rw [ite_eq_left ht]
      have h2 : 0 ≤ 2*(X:ℝ)*c*ratGJ n := by unfold ratGJ; positivity
      linarith only [h2, mul_le_mul_of_nonneg_left hp hK.le,
        mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log X))]
    · have h1 : ((E n).card:ℝ) ≤ c * Y n := le_of_not_ge
        (fun h => ht (mem_filter.mpr ⟨hn,h⟩))
      rw [ite_eq_right ht, add_zero]
      linarith only [mul_le_mul_of_nonneg_left hp hc.le,
        mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log X))]
  have hsum := sum_le_sum hpoint
  have ht : D.filter (fun n => n ∈ T) = T := by
    ext n
    exact mem_filter.trans ⟨And.right,fun hn => ⟨hTD hn,hn⟩⟩
  rw [← sum_mul, ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter, ht, ← mul_sum] at hsum
  refine (mul_le_mul_of_nonneg_left hD' (by positivity : 0 ≤ a^2 / (2048*K^2))).trans ?_
  apply heavyGJ_count hX0 ha hK
    ((hsq D (Subset.refl _)).trans (mul_le_mul_of_nonneg_right hD' (by positivity)))
    (hsq T hTD)
  exact h.trans hsum

end
end CountGJ
end
end FarGU04

open Finset
open scoped Classical

namespace SwapGU

private lemma shifted {A B E : Finset ℕ} {n m : ℕ} (h0 : 0 ∉ B) (h0A : 0 ∉ A)
    (hA : E ⊆ A) (hB : ∀ x ∈ E, x ∉ B)
    (hsing : ∀ x ∈ E, ∀ a ∈ A, a % m = x % m → a = x)
    (hsup : ∀ x ∈ E, ∃ y ∈ B, x % (2*m) = y % (2*m) ∧
      n < 8*((x:ℤ)-(y:ℤ)).natAbs) :
    ∃ C : Finset ℕ, C ⊆ B ∪ E ∧
      (∀ i ∈ Finset.range (2*m), (B.filter fun x => x % (2*m)=i).card =
        (C.filter fun x => x % (2*m)=i).card) ∧
      (∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) →
        ((A ×ˢ B).filter fun p => (p.2:ℤ)-(p.1:ℤ)=j*m).card =
        ((A ×ˢ C).filter fun p => (p.2:ℤ)-(p.1:ℤ)=j*m).card) ∧
      (∀ x ∈ A, (x+m ∈ B ↔ x+m ∈ C) ∧ (x-m ∈ B ↔ x-m ∈ C)) ∧
      (A ∩ B).card + E.card ≤ (A ∩ C).card := by
  choose! g hg using hsup
  have hne (x : ℕ) (hx : x ∈ E) : x ≠ g x := by
    intro h
    exact hB x hx (h.symm ▸ (hg x hx).1)
  have hsm (x : ℕ) (hx : x ∈ E) : x % m = g x % m :=
    Nat.ModEq.of_dvd (dvd_mul_left m 2) ((hg x hx).2.1 : x ≡ g x [MOD 2*m])
  have hpos (x : ℕ) (hx : x ∈ E) : (m:ℤ) ≠ 0 := by
    intro h
    have hz : m = 0 := by omega
    apply hne x hx
    simpa [hz] using hsm x hx
  have hinj : Set.InjOn g E := by
    intro x hx y hy h
    apply hsing y hy x (hA hx)
    rw [hsm x hx, hsm y hy, h]
  let Y := E.image g
  let C := (B \ Y) ∪ E
  have hY : Y ⊆ B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hg x hx).1
  have hYA : Disjoint A Y := by
    refine disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    exact hne x hx (hsing x hx _ hy (hsm _ hx).symm).symm
  have hkeep (z : ℕ) (hz : z ∉ E) (hy : z ∉ Y) : z ∈ B ↔ z ∈ C := by
    simp only [C,mem_union,mem_sdiff,hz,hy,not_false_eq_true,and_true,or_false]
  have hsame (a : ℕ) (ha : a ∈ A) (j : ℤ)
      (hj : Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n))
      (z : ℕ) (hz : (z:ℤ)-(a:ℤ) = j*m) : z ∈ B ↔ z ∈ C := by
    have hm : a % m = z % m := Nat.modEq_iff_dvd.mpr (by rw [hz]; exact dvd_mul_left _ _)
    apply hkeep
    · intro he
      have haz := hsing z he a ha hm
      have hj0 : j ≠ 0 := by
        rcases hj with ⟨k,hk⟩|h
        · omega
        · exact h.1
      rw [haz,sub_self] at hz
      exact mul_ne_zero hj0 (hpos z he) hz.symm
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have hax := hsing x hx a ha (hm.trans (hsm x hx).symm)
      subst a
      obtain ⟨_,hmod,hfar⟩ := hg x hx
      rcases hj with ⟨k,hk⟩|⟨_,hclose⟩
      · have hd := Nat.modEq_iff_dvd.mp (show x ≡ g x [MOD 2*m] from hmod)
        rw [Nat.cast_mul,Nat.cast_ofNat,hz] at hd
        have hd' := (mul_dvd_mul_iff_right (hpos x hx)).mp hd
        omega
      · rw [← neg_sub, hz, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast,
          ← mul_assoc] at hfar
        exact hclose.not_gt hfar
  refine ⟨C, union_subset_union sdiff_subset (Subset.refl _), ?_, ?_, ?_, ?_⟩
  · intro i _
    let p := fun x : ℕ => x % (2*m)=i
    have hf : (Y.filter p).card = (E.filter p).card := by
      unfold Y
      rw [filter_image,card_image_of_injOn (hinj.mono (filter_subset _ _))]
      congr 1
      exact filter_congr fun x hx => by unfold p; rw [(hg x hx).2.1]
    have hb : Disjoint ((B \ Y).filter p) (Y.filter p) :=
      disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_filter.mp hy).1)
    have he : Disjoint ((B \ Y).filter p) (E.filter p) :=
      disjoint_left.mpr (fun _ hx hy => hB _ (mem_filter.mp hy).1
        (mem_sdiff.mp (mem_filter.mp hx).1).1)
    calc
      _ = (((B \ Y) ∪ Y).filter p).card := by rw [sdiff_union_of_subset hY]
      _ = (C.filter p).card := by
        rw [filter_union,card_union_of_disjoint hb,hf]
        unfold C
        rw [filter_union,card_union_of_disjoint he]
  · intro j hj
    congr 1
    ext p
    simp only [mem_filter,mem_product]
    constructor
    · rintro ⟨⟨ha,hb⟩,hd⟩
      exact ⟨⟨ha,(hsame _ ha j hj _ hd).mp hb⟩,hd⟩
    · rintro ⟨⟨ha,hc⟩,hd⟩
      exact ⟨⟨ha,(hsame _ ha j hj _ hd).mpr hc⟩,hd⟩
  · intro x hx
    refine ⟨hsame x hx 1 (Or.inl (by decide)) _ (by push_cast; ring),?_⟩
    by_cases h : m ≤ x
    · exact hsame x hx (-1) (Or.inl (by decide)) _ (by rw [Int.natCast_sub h]; ring)
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
      exact hkeep 0 (fun he => h0A (hA he)) (fun hy => h0 (hY hy))
  · have hdis : Disjoint (A ∩ B) E :=
      disjoint_left.mpr (fun x hx he => hB x he (mem_inter.mp hx).2)
    rw [← card_union_of_disjoint hdis]
    apply card_le_card
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨ha,hb⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨ha,mem_union.mpr (Or.inl (mem_sdiff.mpr
        ⟨hb,disjoint_left.mp hYA ha⟩))⟩
    · exact mem_inter.mpr ⟨hA h,mem_union.mpr (Or.inr h)⟩

private lemma rightRough {n x : ℕ} (hn : 1024 ≤ n) (hx : 2*x < n)
    (hp : (n-x).Prime) : Real.sqrt (Real.log n) < Real.log (n-x).minFac := by
  rw [hp.minFac_eq]
  have hl : 4 < Real.log n := by
    have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)^10)
      (by exact_mod_cast (show 2^10 ≤ n by omega) : (2:ℝ)^10 ≤ n)
    rw [Real.log_pow,Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9]
  have hs : Real.sqrt (Real.log n) < Real.log n / 2 :=
    (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  have hsq : n ≤ (n-x)^2 := by
    calc
      _ ≤ 2*(n-x) := by omega
      _ ≤ (n-x)*(n-x) := Nat.mul_le_mul_right _ (by omega)
      _ = (n-x)^2 := (sq _).symm
  have h := Real.log_le_log (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))
    (by exact_mod_cast hsq : (n:ℝ) ≤ ((n-x:ℕ):ℝ)^2)
  rw [Real.log_pow,Nat.cast_ofNat] at h
  linarith

end SwapGU

theorem Conjectures.TriangleLogSaving.Gu04 : (open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ 1024 ≤ n ∧ Even n ∧
let L := Real.log n
let Z := (n : ℝ) / L^2
let Y := Z * n / (Nat.totient n : ℝ)
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let m := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt L) then (2:ℕ)^j else 0
let hist := fun (S T : Finset ℕ) => ∀ i ∈ Finset.range (2*m),
   (S.filter fun x => x % (2*m)=i).card = (T.filter fun x => x % (2*m)=i).card
let good := fun (l : ℝ) (C : Finset ℕ) =>
   C ⊆ I ∧ ∀ x ∈ C, l < Real.log (n-x).minFac
let count := fun (X S : Finset ℕ) (d : ℤ) =>
    ((X ×ˢ S).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card
let agree := fun (X S T : Finset ℕ) =>
   ∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) →
     count X S (j*m) = count X T (j*m)
∃ C : Finset ℕ, good (Real.sqrt L) C ∧ hist B C ∧ agree A B C ∧
  (∀ x ∈ A, (x+m ∈ B ↔ x+m ∈ C) ∧ (x-m ∈ B ↔ x-m ∈ C)) ∧
  ((A ∩ B).card : ℝ)+c*Y ≤ ((A ∩ C).card : ℝ)) := by
  have hs : FarGU04.GW9.SieveInput := CellP.sieve
  obtain ⟨a,b,ha,_,havg,_⟩ := FarGU04.CountGJ.average hs
  obtain ⟨c,δ,hc,hδ,hfreq⟩ := FarGU04.CountGJ.many ha havg
  obtain ⟨x₀,hz'⟩ := Filter.eventually_atTop.mp hfreq
  refine ⟨c,hc,?_⟩
  intro n₀
  let X := 2 * max x₀ (max n₀ 1024)
  have hX : x₀ ≤ X ∧ n₀ ≤ X ∧ 1024 ≤ X := by unfold X; omega
  let ev := (Finset.Ico X (2*X)).filter Even
  have hev : 0 < (ev.card:ℝ) := by
    apply Nat.cast_pos.mpr
    apply card_pos.mpr
    exact ⟨X,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, even_two_mul _⟩⟩
  have hcnt := hz' X hX.1
  obtain ⟨n,hmem⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_pos hδ hev).trans_le hcnt))
  obtain ⟨hev',hsize⟩ := mem_filter.mp hmem
  obtain ⟨hi,he⟩ := mem_filter.mp hev'
  have hxn := (mem_Ico.mp hi).1
  have hn := hX.2.2.trans hxn
  refine ⟨n,hX.2.1.trans hxn,hn,he,?_⟩
  intro L Z Y I A B m hist good count agree
  let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
  let E := A.filter fun x => x ∈ U ∧ x ∉ B ∧
    (∀ a ∈ A, a % m = x % m → a = x) ∧
    (∃ y ∈ B, x % (2*m)=y % (2*m) ∧ n < 8*((x:ℤ)-(y:ℤ)).natAbs)
  have hy : c*Y ≤ (E.card:ℝ) := by
    have hY : Y = (n:ℝ)^2 / (L^2 * (Nat.totient n : ℝ)) := by
      unfold Y Z
      ring
    rw [hY]
    refine hsize.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro x hx
    obtain ⟨ha,hu,hb,_,_,his,y,hy,_,hmod,_,_,hfar⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨ha,hu,hb,his,y,hy,hmod,by omega⟩
  have h0 : 0 ∉ I := fun h => (by
    have := (mem_Icc.mp (mem_filter.mp h).1).1
    omega)
  obtain ⟨C,hsub,hhist,hag,hadj,hgain⟩ := SwapGU.shifted (A:=A) (B:=B) (E:=E) (m:=m)
    (n:=n) (fun h => h0 (mem_filter.mp h).1) (fun h => h0 (mem_filter.mp h).1)
    (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2.2.1)
    (fun _ hx => (mem_filter.mp hx).2.2.2.1) (fun _ hx => (mem_filter.mp hx).2.2.2.2)
  have hCU : C ⊆ U := by
    intro x hx
    rcases mem_union.mp (hsub hx) with hb|he'
    · obtain ⟨hI,hp⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hI, SwapGU.rightRough hn (mem_filter.mp hI).2.2 hp⟩
    · exact (mem_filter.mp he').2.1
  refine ⟨C,⟨fun x hx => (mem_filter.mp (hCU hx)).1,
    fun x hx => (mem_filter.mp (hCU hx)).2⟩,hhist,hag,hadj,?_⟩
  exact le_trans (add_le_add_right hy _) (by exact_mod_cast hgain)
