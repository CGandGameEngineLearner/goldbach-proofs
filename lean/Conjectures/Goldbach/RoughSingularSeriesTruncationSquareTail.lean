import Mathlib.Data.Nat.Squarefree
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Tail

noncomputable def g (d : ℕ) : ℝ :=
  if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)⁻¹ else 0

lemma g_nonneg (d : ℕ) : 0 ≤ g d := by
  unfold g
  split
  · refine Finset.prod_nonneg fun p hp => inv_nonneg.mpr (sub_nonneg.mpr ?_)
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  · exact le_rfl

lemma g_mul (a b : ℕ) (h : Nat.Coprime a b) : g (a * b) = g a * g b := by
  have he : Odd (a * b) ∧ Squarefree (a * b) ↔
      (Odd a ∧ Squarefree a) ∧ (Odd b ∧ Squarefree b) := by
    rw [Nat.odd_mul, Nat.squarefree_mul h, and_and_and_comm]
  unfold g
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  by_cases ha : Odd a ∧ Squarefree a
  · by_cases hb : Odd b ∧ Squarefree b <;> simp only [he, ha, hb, true_and, ite_true,
      ite_false, mul_zero]
  · simp only [he, ha, false_and, ite_false, zero_mul]

lemma g_div_of_dvd (d a : ℕ) (hd : d ∣ a) (ha : Squarefree a) :
    g a = g d * g (a / d) := by
  have he : d * (a / d) = a := Nat.mul_div_cancel' hd
  have hc : d.Coprime (a / d) := Nat.coprime_of_squarefree_mul (he.symm ▸ ha)
  exact (congrArg g he).symm.trans (g_mul _ _ hc)

lemma g_gcd (d₁ d₂ : ℕ) (_ho₁ : Odd d₁) (hs₁ : Squarefree d₁)
    (_ho₂ : Odd d₂) (hs₂ : Squarefree d₂) :
    g d₁ * g d₂ =
      g (Nat.gcd d₁ d₂) ^ 2 * g (d₁ / Nat.gcd d₁ d₂) * g (d₂ / Nat.gcd d₁ d₂) := by
  rw [g_div_of_dvd _ _ (Nat.gcd_dvd_left d₁ d₂) hs₁,
      g_div_of_dvd _ _ (Nat.gcd_dvd_right d₁ d₂) hs₂]
  ring

lemma g_gcd_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    g a * g b ≤ g (Nat.gcd a b) ^ 2 * g (a / Nat.gcd a b) * g (b / Nat.gcd a b) := by
  have _ := And.intro ha hb
  have hnn : 0 ≤ g (Nat.gcd a b) ^ 2 * g (a / Nat.gcd a b) * g (b / Nat.gcd a b) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (g_nonneg _)) (g_nonneg _)
  by_cases ha : Odd a ∧ Squarefree a
  · by_cases hb : Odd b ∧ Squarefree b
    · exact (g_gcd a b ha.1 ha.2 hb.1 hb.2).le
    · rw [show g b = 0 from ite_eq_right hb, mul_zero]
      exact hnn
  · rw [show g a = 0 from ite_eq_right ha, zero_mul]
    exact hnn

end Tail

namespace Tail
open Finset

private lemma factor36 {p : ℕ} (hp : 3 ≤ p) :
    ((p : ℝ) * ((p:ℝ)-2)⁻¹)^2 ≤ 1 + 36/(p:ℝ) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have ht : (0:ℝ) < p := by linarith
  have hu : (0:ℝ) < (p:ℝ)-2 := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-3 by linarith)
    (show 0 ≤ 32*(p:ℝ)-44 by linarith)]

private lemma coverMean (T n : ℕ) (hn : n ∈ Icc 1 T) :
    ((n:ℝ) * g n)^2 ≤
      ∑ s ∈ (Icc 1 T).powerset,
        if (∏ p ∈ s, p) ∣ n then ∏ p ∈ s, (36:ℝ)/p else 0 := by
  have hnn (s : Finset ℕ) :
      0 ≤ (if (∏ p ∈ s, p) ∣ n then ∏ p ∈ s, (36:ℝ)/p else 0) := by
    split
    · exact prod_nonneg fun _ _ => by positivity
    · exact le_rfl
  by_cases h : Odd n ∧ Squarefree n
  · have hd : n.primeFactors ⊆ Icc 1 T := by
      intro p hp
      obtain ⟨hpr,hdiv,hne⟩ := Nat.mem_primeFactors.mp hp
      exact mem_Icc.mpr ⟨hpr.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdiv).trans (mem_Icc.mp hn).2⟩
    have he : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) := by
      rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree h.2]
    calc
      ((n:ℝ) * g n)^2 = ∏ p ∈ n.primeFactors, ((p:ℝ)*((p:ℝ)-2)⁻¹)^2 := by
        rw [g, ite_eq_left h, prod_pow, prod_mul_distrib, ← he]
      _ ≤ ∏ p ∈ n.primeFactors, (1+(36:ℝ)/p) := by
        refine prod_le_prod₀ (fun i _ => sq_nonneg _) ?_
        intro p hp
        obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
        have h2 := hpr.two_le
        have hodd : ¬ 2 ∣ n := by
          obtain ⟨t,ht⟩ := h.1
          omega
        exact factor36 (by
          by_contra hlt
          have hh : p = 2 := by omega
          exact hodd (hh ▸ hdiv))
      _ = ∑ s ∈ n.primeFactors.powerset,
          if (∏ p ∈ s, p) ∣ n then ∏ p ∈ s, (36:ℝ)/p else 0 := by
        rw [prod_one_add]
        apply sum_congr rfl
        intro s hs
        have hdvd := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
          (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd n)
        rw [ite_eq_left hdvd]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ => hnn s)
        exact fun s hs => mem_powerset.mpr (Subset.trans (mem_powerset.mp hs) hd)
  · rw [g, ite_eq_right h, mul_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun s _ => hnn s

private lemma sumMean (T : ℕ) (s : Finset ℕ) :
    (∑ n ∈ Icc 1 T, if (∏ p ∈ s, p) ∣ n then ∏ p ∈ s, (36:ℝ)/p else 0)
     ≤ (∏ p ∈ s, (36:ℝ)/(p:ℝ)^2) * T := by
  have hI : Icc 1 T = Ioc 0 T := by ext x; simp; omega
  rw [← sum_filter, sum_const, nsmul_eq_mul, hI, Nat.Ioc_filter_dvd_card_eq_div]
  calc
    _ ≤ ((T:ℝ) / ((∏ p ∈ s, p : ℕ):ℝ)) * (∏ p ∈ s, (36:ℝ)/p) := by
      exact mul_le_mul_of_nonneg_right Nat.cast_div_le (prod_nonneg fun _ _ => by positivity)
    _ = _ := by
      rw [Nat.cast_prod, div_mul_eq_mul_div, mul_comm (T:ℝ), mul_div_right_comm,
        ← prod_div_distrib]
      simp only [div_div, sq]

theorem mean : ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ,
    ∑ n ∈ Finset.Icc 1 T, ((n:ℝ) * g n)^2 ≤ C * T := by
  have hsum : Summable (fun p : ℕ => (36:ℝ)/(p:ℝ)^2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by decide : (1:ℕ)<2)).mul_left 36
  refine ⟨Real.exp (∑' p : ℕ, (36:ℝ)/(p:ℝ)^2), Real.exp_pos _, ?_⟩
  intro T
  calc
    _ ≤ ∑ n ∈ Icc 1 T, ∑ s ∈ (Icc 1 T).powerset,
          if (∏ p ∈ s, p) ∣ n then ∏ p ∈ s, (36:ℝ)/p else 0 :=
      sum_le_sum (coverMean T)
    _ ≤ ∑ s ∈ (Icc 1 T).powerset, (∏ p ∈ s, (36:ℝ)/(p:ℝ)^2)*T := by
      rw [sum_comm]
      exact sum_le_sum fun s _ => sumMean T s
    _ = (∏ p ∈ Icc 1 T, (1+(36:ℝ)/(p:ℝ)^2))*T := by
      rw [prod_one_add, sum_mul]
    _ ≤ Real.exp (∑ p ∈ Icc 1 T, (36:ℝ)/(p:ℝ)^2) * T := by
      rw [Real.exp_sum]
      refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => by positivity) ?_) (by positivity)
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (hsum.sum_le_tsum _ (fun _ _ => by positivity))) (by positivity)

end Tail

namespace Tail
open Finset

lemma divisorPair (M a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∑ m ∈ Icc 1 M, (if a ∣ m then g a else 0) * (if b ∣ m then g b else 0)) ≤
    (M : ℝ) * ((Nat.gcd a b : ℝ) * (g a / a) * (g b / b)) := by
  have hcard : ((Icc 1 M).filter fun m => Nat.lcm a b ∣ m).card = M / Nat.lcm a b := by
    rw [← Nat.card_multiples']
    congr 1
    ext m
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  have hid : (∑ m ∈ Icc 1 M, (if a ∣ m then g a else 0) * (if b ∣ m then g b else 0)) =
      (∑ m ∈ (Icc 1 M).filter (fun m => Nat.lcm a b ∣ m), g a * g b) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h1 : a ∣ m <;> by_cases h2 : b ∣ m <;> simp [Nat.lcm_dvd_iff, h1, h2]
  rw [hid, Finset.sum_const, hcard, nsmul_eq_mul]
  have hprod : (M / Nat.lcm a b) * (a * b) ≤ M * Nat.gcd a b := by
    rw [← Nat.gcd_mul_lcm a b, mul_left_comm, mul_comm M]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hreal : ((M / Nat.lcm a b : ℕ) : ℝ) * ((a : ℝ) * b) ≤ (M : ℝ) * Nat.gcd a b := by
    exact_mod_cast hprod
  have hc := mul_le_mul_of_nonneg_right hreal (mul_nonneg (g_nonneg a) (g_nonneg b))
  have hpa : 0 < (a : ℝ) := by exact_mod_cast ha
  have hpb : 0 < (b : ℝ) := by exact_mod_cast hb
  calc
    _ = (((M / Nat.lcm a b : ℕ) : ℝ) * ((a : ℝ) * b) * (g a * g b)) /
        ((a : ℝ) * b) := by field_simp
    _ ≤ (M * (Nat.gcd a b : ℝ) * (g a * g b)) / ((a : ℝ) * b) :=
      div_le_div_of_nonneg_right hc (mul_nonneg hpa.le hpb.le)
    _ = _ := by ring

theorem expand (M D : ℕ) :
    (∑ m ∈ Icc 1 M, (∑ d ∈ (Nat.divisors m).filter (fun d => D < d), g d) ^ 2) ≤
      (M : ℝ) * ∑ a ∈ (Icc 1 M).filter (fun d => D < d),
      ∑ b ∈ (Icc 1 M).filter (fun d => D < d),
        (Nat.gcd a b : ℝ) * (g a / a) * (g b / b) := by
  let F := (Icc 1 M).filter (fun d => D < d)
  let G := fun (a m : ℕ) => if a ∣ m then g a else 0
  have hterm (m : ℕ) (hm : m ∈ Icc 1 M) :
      (∑ d ∈ (Nat.divisors m).filter (fun d => D < d), g d) ^ 2 =
        ∑ a ∈ F, ∑ b ∈ F, G a m * G b m := by
    obtain ⟨hm1, hmM⟩ := mem_Icc.mp hm
    have he : (Nat.divisors m).filter (fun d => D < d) = F.filter (fun d => d ∣ m) := by
      ext d
      simp only [F, mem_filter, Nat.mem_divisors, mem_Icc]
      constructor
      · rintro ⟨⟨hd,_⟩, hD⟩
        exact ⟨⟨⟨by omega, (Nat.le_of_dvd hm1 hd).trans hmM⟩, hD⟩, hd⟩
      · rintro ⟨⟨_,hD⟩, hd⟩
        exact ⟨⟨hd, by omega⟩, hD⟩
    rw [he, Finset.sum_filter, pow_two, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  have hpos : ∀ d ∈ F, 0 < d := fun d hd => (mem_Icc.mp (mem_filter.mp hd).1).1
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun b hb => divisorPair M a b (hpos _ ha) (hpos _ hb)

end Tail

namespace Tail

private lemma reduced_mem {a d D M : ℕ}
    (ha : a ∈ Finset.Ioc D M) (hd : 0 < d) (hdv : d ∣ a) :
    a / d ∈ Finset.Ioc (D / d) M := by
  obtain ⟨hDa,haM⟩ := Finset.mem_Ioc.mp ha
  refine Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr ?_, (Nat.div_le_self _ _).trans haM⟩
  rw [Nat.div_mul_cancel hdv]
  exact hDa

private lemma gcd_weight {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let d := Nat.gcd a b
    (d : ℝ) * (g a / a) * (g b / b) ≤
      (g d)^2 / d * ((g (a/d) / ((a/d : ℕ) : ℝ)) * (g (b/d) / ((b/d : ℕ) : ℝ))) := by
  intro d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hl : d ∣ a := Nat.gcd_dvd_left a b
  have hr : d ∣ b := Nat.gcd_dvd_right a b
  have hq : 0 < a/d := Nat.div_pos (Nat.le_of_dvd ha hl) hd
  have hk : 0 < b/d := Nat.div_pos (Nat.le_of_dvd hb hr) hd
  have hl' : (d : ℝ) * ((a/d : ℕ) : ℝ) = a := by exact_mod_cast Nat.mul_div_cancel' hl
  have hr' : (d : ℝ) * ((b/d : ℕ) : ℝ) = b := by exact_mod_cast Nat.mul_div_cancel' hr
  calc
    _ = (d : ℝ) / ((a : ℝ)*b) * (g a * g b) := by ring
    _ ≤ (d : ℝ) / ((a : ℝ)*b) * (g d ^ 2 * g (a/d) * g (b/d)) :=
      mul_le_mul_of_nonneg_left (g_gcd_le a b ha hb) (by positivity)
    _ = _ := by
      rw [← hl', ← hr']
      field_simp

theorem gcdBound (M D : ℕ) :
    (∑ a ∈ Finset.Ioc D M, ∑ b ∈ Finset.Ioc D M, (Nat.gcd a b:ℝ) * (g a / a) * (g b / b)) ≤
    ∑ d ∈ Finset.Icc 1 M, (g d)^2 / d * (∑ k ∈ Finset.Ioc (D/d) M, g k / k)^2 := by
  let I := Finset.Ioc D M
  let J := fun d : ℕ => Finset.Ioc (D/d) M
  let T := (Finset.Icc 1 M).sigma (fun d => (J d) ×ˢ (J d))
  let e : ℕ × ℕ → (Σ _ : ℕ, ℕ × ℕ) := fun p =>
    let d := Nat.gcd p.1 p.2
    ⟨d,p.1/d,p.2/d⟩
  let F := fun p : ℕ × ℕ => (Nat.gcd p.1 p.2 : ℝ) * (g p.1 / p.1) * (g p.2 / p.2)
  let H := fun p : (Σ _ : ℕ, ℕ × ℕ) =>
    (g p.1)^2 / p.1 * ((g p.2.1 / p.2.1) * (g p.2.2 / p.2.2))
  have he : Function.Injective e := by
    let f : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun p => (p.1 * p.2.1, p.1 * p.2.2)
    have hf : Function.LeftInverse f e := by
      rintro ⟨a,b⟩
      exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b))
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b))
    exact hf.injective
  have hpos {a : ℕ} (ha : a ∈ I) : 0 < a := (Nat.zero_le D).trans_lt (Finset.mem_Ioc.mp ha).1
  have hsub : Finset.image e (I ×ˢ I) ⊆ T := by
    intro p hp
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    have hd := Nat.gcd_pos_of_pos_left b (hpos ha)
    have hdM := (Nat.gcd_le_left b (hpos ha)).trans (Finset.mem_Ioc.mp ha).2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hdM⟩, Finset.mem_product.mpr
      ⟨reduced_mem ha hd (Nat.gcd_dvd_left a b), reduced_mem hb hd (Nat.gcd_dvd_right a b)⟩⟩
  calc
    _ = ∑ p ∈ I ×ˢ I, F p := (Finset.sum_product I I F).symm
    _ ≤ ∑ p ∈ T, H p := by
      refine Finset.sum_le_sum_of_injOn e he.injOn hsub ?_ ?_
      · rintro ⟨a,b⟩ hab
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
        exact gcd_weight (hpos ha) (hpos hb)
      · intro p _ _
        exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (div_nonneg (g_nonneg _) (Nat.cast_nonneg _))
            (div_nonneg (g_nonneg _) (Nat.cast_nonneg _)))
    _ = _ := by
      unfold T
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl ?_
      intro d _
      rw [Finset.sum_product, sq (∑ k ∈ Finset.Ioc (D/d) M, g k / k), Finset.sum_mul]
      simp only [H, J, Finset.mul_sum]

end Tail

open Finset
namespace Tail
noncomputable section
-- Adapted from tail_from_mean in MontgomeryVaughan1975TruncatedSingularSeriesTail
-- (Apache-2.0), used here with two different nonnegative weights.
lemma tail_from_mean (f : ℕ → ℝ) (C : ℝ) (hc : 0≤C)
    (H : ∀ T : ℕ, ∑ q ∈ Icc 1 T, (q:ℝ)^2 * |f q| ≤ C*T)
    (Q T : ℕ) (hq : 0<Q) : ∑ q ∈ Ioc Q T, |f q| ≤ 4*C/Q := by
  have block (B : ℕ) (hb : 0<B) : (∑ q ∈ Ioc B (2*B), |f q|) ≤ 2*C/B := by
    have bp : (0:ℝ)<B := by exact_mod_cast hb
    have h1 : (B:ℝ)^2*(∑ q ∈ Ioc B (2*B), |f q|) ≤ C*(2*B:ℕ) := by
      rw [mul_sum]
      apply le_trans _ (H (2*B))
      calc
        _ ≤ ∑ q ∈ Ioc B (2*B), (q:ℝ)^2*|f q| := by
          apply sum_le_sum; intro q h; gcongr; exact_mod_cast (mem_Ioc.mp h).1.le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun q h => mem_Icc.mpr ⟨by have := (mem_Ioc.mp h).1; omega,(mem_Ioc.mp h).2⟩) (by intros; positivity)
    push_cast at h1
    apply (le_div_iff₀ bp).mpr
    exact le_of_mul_le_mul_left (a:= (B:ℝ)) (by linarith only [h1]) bp
  have dyad (j : ℕ) : ∑ q ∈ Ioc Q (2^j*Q), |f q| ≤ 4*C/Q-4*C/((2^j*Q:ℕ):ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      let B := 2^j*Q
      have hb : 0<B := Nat.mul_pos (by positivity) hq
      have hbQ : Q≤B := Nat.le_mul_of_pos_left Q (by positivity)
      have he : 2^(j+1)*Q = 2*B := by dsimp [B]; ring
      rw [he,← Ioc_union_Ioc_eq_Ioc hbQ (show B≤2*B by omega),sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
      apply (add_le_add ih (block B hb)).trans
      change 4*C/Q-4*C/(B:ℝ)+2*C/(B:ℝ) ≤ 4*C/Q-4*C/((2*B:ℕ):ℝ)
      push_cast
      apply le_of_eq; ring
  let j := T
  have hj : T < 2^j := T.lt_two_pow_self
  apply le_trans (sum_le_sum_of_subset_of_nonneg (s:=Ioc Q T) (t:=Ioc Q (2^j*Q)) ?_ (by intros; positivity))
  · exact (dyad j).trans (sub_le_self _ (by positivity))
  · intro x hx
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2.trans (hj.le.trans (Nat.le_mul_of_pos_right _ hq))⟩

lemma weighted (u : ℕ → ℝ) (C : ℝ)
    (h : ∀ n : ℕ, ∑ k ∈ Icc 1 n, u k ≤ C*n) (n : ℕ) :
    (∑ k ∈ Icc 1 n, u k / k) ≤ C * (∑ k ∈ Icc 1 n, (k : ℝ)⁻¹) := by
  have aux (m : ℕ) :
      (∑ k ∈ Icc 1 m, u k / k) ≤ C * (∑ k ∈ Icc 1 m, (k : ℝ)⁻¹) +
        ((∑ k ∈ Icc 1 m, u k) - C*m) / m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : ((∑ k ∈ Icc 1 m, u k) - C*m) / m ≤
          ((∑ k ∈ Icc 1 m, u k) - C*m) / (m+1:ℝ) := by
        cases m with
        | zero => simp
        | succ p =>
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [h (p+1)]
      simp only [Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega)]
      refine (add_le_add_left (ih.trans (add_le_add_right hstep _)) _).trans ?_
      push_cast
      apply le_of_eq
      field_simp
      ring
  exact (aux n).trans (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h n)) (by positivity)))

lemma filterIoc (M X : ℕ) :
    (Icc 1 M).filter (fun a => X < a) = Ioc X M := by
  ext a; simp; omega

lemma linearTail (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d)
    (C : ℝ) (hc : 0 < C)
    (H : ∀ T : ℕ, ∑ n ∈ Icc 1 T, ((n:ℝ) * g n)^2 ≤ C * T) (Q M : ℕ) (hq : 0 < Q) :
    ∑ a ∈ Ioc Q M, g a / a ≤ 4*(C+1)/Q := by
  refine le_trans (sum_le_sum (fun a _ => le_abs_self _))
    (tail_from_mean (fun a => g a / a) (C+1) (by positivity) ?_ Q M hq)
  intro T
  calc
    _ ≤ ∑ n ∈ Icc 1 T, (((n:ℝ)*g n)^2 + 1) := by
      apply sum_le_sum
      intro n hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
      rw [abs_of_nonneg (div_nonneg (hg n) hn'.le)]
      rw [show (n:ℝ)^2 * (g n / n) = n * g n by field_simp]
      nlinarith [sq_nonneg ((n:ℝ)*g n-1)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      linarith [H T]

lemma squareTail (g : ℕ → ℝ) (C : ℝ) (hc : 0 < C)
    (H : ∀ T : ℕ, ∑ n ∈ Icc 1 T, ((n:ℝ) * g n)^2 ≤ C * T) (D M : ℕ) (hd : 0 < D) :
    ∑ a ∈ Ioc D M, (g a)^2 ≤ 4*C/D := by
  refine le_trans (sum_le_sum (fun a _ => le_abs_self _))
    (tail_from_mean (fun a => (g a)^2) C hc.le ?_ D M hd)
  intro T
  simpa only [abs_pow, sq_abs, mul_pow] using H T

end
end Tail

namespace Tail
open Finset
lemma innerSmall (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d)
    (C : ℝ) (hc : 0 < C)
    (H : ∀ T : ℕ, ∑ n ∈ Icc 1 T, ((n:ℝ) * g n)^2 ≤ C * T)
    (D M d : ℕ) (hd : 0 < d) (hle : d ≤ D) :
    (∑ k ∈ Ioc (D/d) M, g k / k) ≤ 8 * (C+1) * d / D := by
  have hq := Nat.div_pos hle hd
  apply (linearTail g hg C hc H (D/d) M hq).trans
  have hdd : 0 < (D:ℝ) := by exact_mod_cast hd.trans_le hle
  have hqq : 0 < ((D/d:ℕ):ℝ) := by exact_mod_cast hq
  have hb : (D:ℝ) ≤ 2 * d * ((D/d:ℕ):ℝ) := by
    have h := Nat.mod_add_div D d
    have hl := Nat.mod_lt D hd
    have hmul := Nat.mul_le_mul_left d hq
    exact_mod_cast (show D ≤ 2 * d * (D/d) by nlinarith)
  rw [div_le_div_iff₀ hqq hdd]
  convert mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*(C+1) by positivity) using 1; ring

lemma innerLarge (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d) (h1 : g 1 = 1)
    (C : ℝ) (hc : 0 < C)
    (H : ∀ T : ℕ, ∑ n ∈ Icc 1 T, ((n:ℝ) * g n)^2 ≤ C * T)
    (D M d : ℕ) :
    (∑ k ∈ Ioc (D/d) M, g k / k) ≤ 8 * (C+1) := by
  have hs : Ioc (D/d) M ⊆ insert 1 (Ioc 1 M) := by
    intro k hk
    simp only [mem_Ioc, mem_insert] at hk ⊢
    have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk.1
    omega
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => div_nonneg (hg i) (by positivity))).trans ?_
  rw [sum_insert (by simp), h1, Nat.cast_one, div_one]
  linarith [linearTail g hg C hc H 1 M (by decide)]

lemma logCost (D : ℕ) (hD : 0 < D) :
    (∑ k ∈ Icc 1 D, (k:ℝ)⁻¹) + 4 ≤ (1 + 5 / Real.log 2) * Real.log ((D:ℝ)+2) := by
  have hh := harmonic_le_one_add_log D
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hle := Real.log_le_log hD' (show (D:ℝ) ≤ D+2 by linarith)
  have hle2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ D+2 by linarith)
  have hx := mul_le_mul_of_nonneg_left hle2 (show 0 ≤ 5 / Real.log 2 by positivity)
  rw [div_mul_cancel₀ _ h2.ne'] at hx
  linarith
end Tail

namespace Tail
open Finset

lemma outer (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d) (h1 : g 1 = 1)
    (C : ℝ) (hc : 0 < C)
    (H : ∀ T : ℕ, ∑ n ∈ Icc 1 T, ((n:ℝ) * g n)^2 ≤ C * T)
    (D M : ℕ) (hd : 0 < D) :
    (∑ d ∈ Icc 1 M, (g d)^2 / d * (∑ k ∈ Ioc (D/d) M, g k / k)^2) ≤
      (8*(C+1))^2 * C * (1+5/Real.log 2) * Real.log ((D:ℝ)+2) / (D:ℝ)^2 := by
  let B := 8*(C+1)
  let f (d : ℕ) := (g d)^2 / d * (∑ k ∈ Ioc (D/d) M, g k / k)^2
  have hD : 0 < (D:ℝ) := by exact_mod_cast hd
  have hn (d : ℕ) : 0 ≤ ∑ k ∈ Ioc (D/d) M, g k / k :=
    sum_nonneg fun k _ => div_nonneg (hg k) (by positivity)
  have lo : (∑ d ∈ Icc 1 D, f d) ≤
      B^2 / (D:ℝ)^2 * (C * (∑ k ∈ Icc 1 D, (k:ℝ)⁻¹)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted _ C H D) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro d hh
    obtain ⟨hp,hle⟩ := mem_Icc.mp hh
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hp
    unfold f
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn d)
      (innerSmall g hg C hc H D M d hp hle) 2) (by positivity)).trans ?_
    unfold B
    exact le_of_eq (by ring)
  have hi : (∑ d ∈ Ioc D M, f d) ≤ B^2 / (D:ℝ) * (4*C/D) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (squareTail g C hc H D M hd) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro d hh
    have hle : (D:ℝ) ≤ d := by exact_mod_cast (mem_Ioc.mp hh).1.le
    unfold f
    apply le_trans (mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg (g d)) hD hle)
      (pow_le_pow_left₀ (hn d) (innerLarge g hg h1 C hc H D M d) 2)
      (sq_nonneg _) (by positivity))
    unfold B
    exact le_of_eq (by ring)
  have hsub : Icc 1 M ⊆ Icc 1 D ∪ Ioc D M := by
    intro d hh
    simp only [mem_Icc,mem_union,mem_Ioc] at hh ⊢
    omega
  have hdis : Disjoint (Icc 1 D) (Ioc D M) := by
    apply disjoint_left.mpr
    exact fun _ h h' => not_lt.mpr (mem_Icc.mp h).2 (mem_Ioc.mp h').1
  calc
    _ ≤ ∑ d ∈ Icc 1 D ∪ Ioc D M, f d :=
      sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by unfold f; positivity)
    _ = (∑ d ∈ Icc 1 D, f d) + ∑ d ∈ Ioc D M, f d := sum_union hdis
    _ ≤ _ := add_le_add lo hi
    _ = B^2 * C / (D:ℝ)^2 * ((∑ k ∈ Icc 1 D, (k:ℝ)⁻¹) + 4) := by ring
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left (logCost D hd) (by positivity))
      unfold B
      exact le_of_eq (by ring)
end Tail

theorem Conjectures.Goldbach.RoughSingularSeriesTruncationSquareTail : (by
  classical
  exact
    let g : ℕ → ℝ := fun d =>
      if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)⁻¹ else 0
    (∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b) ∧
    (∀ d₁ d₂ : ℕ, Odd d₁ → Squarefree d₁ → Odd d₂ → Squarefree d₂ →
      g d₁ * g d₂ =
        g (Nat.gcd d₁ d₂) ^ 2 * g (d₁ / Nat.gcd d₁ d₂) * g (d₂ / Nat.gcd d₁ d₂)) ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (M X : ℕ), 1 ≤ X →
      ∑ a ∈ (Finset.Icc 1 M).filter (fun a => X < a), g a / (a : ℝ) ≤ C₁ / (X : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (N D : ℕ), 1 ≤ N → 1 ≤ D →
      ∑ m ∈ Finset.Icc 1 (4 * N),
        (∑ d ∈ (Nat.divisors m).filter (fun d => D < d), g d) ^ 2 ≤
          C * (N : ℝ) * Real.log ((D : ℝ) + 2) / ((D : ℝ) ^ 2))) := by
  obtain ⟨C,hc,H⟩ := Tail.mean
  have h1 : Tail.g 1 = 1 := by simp [Tail.g]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Tail.g_mul, Tail.g_gcd, ⟨4*(C+1), by positivity, ?_⟩,
    ⟨4*(8*(C+1))^2 * C * (1+5/Real.log 2), by positivity, ?_⟩⟩
  · intro M X hX
    rw [Tail.filterIoc]
    exact Tail.linearTail Tail.g Tail.g_nonneg C hc H X M hX
  · intro N D _ hD
    have he := Tail.expand (4*N) D
    rw [Tail.filterIoc] at he
    have h := (Tail.gcdBound (4*N) D).trans
      (Tail.outer Tail.g Tail.g_nonneg h1 C hc H D (4*N) hD)
    apply (he.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans
    push_cast
    exact le_of_eq (by ring)
