import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Oscillation
import Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality

noncomputable section
open scoped Classical
open Finset MeasureTheory
namespace BH01.Saw

def ErdosTuran (C : ℝ) : Prop :=
  ∀ (N H : ℕ), 1 ≤ N → 1 ≤ H →
    ∀ (x : Fin N → ℝ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      |((((Finset.univ.filter (fun n : Fin N =>
            a ≤ Int.fract (x n) ∧ Int.fract (x n) < b)).card : ℝ) / (N : ℝ)) - (b - a))| ≤
        C * ((1 : ℝ) / ((H : ℝ) + 1) +
          Finset.sum (Finset.Icc 1 H) (fun h : ℕ =>
            ((1 : ℝ) / (h : ℝ)) *
              ‖(Finset.sum Finset.univ (fun n : Fin N =>
                Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * x n)))) / (N : ℂ)‖))

def center (y : ℝ) : ℝ := Int.fract y - 1/2

def cutoff (y t : ℝ) : ℝ := (if t ≤ Int.fract y then 1 else 0) - (1-t)

lemma antitone_step (y : ℝ) : Antitone (fun t : ℝ => if t ≤ Int.fract y then (1:ℝ) else 0) := by
  intro s t h
  dsimp only
  split_ifs <;> linarith

lemma cutoff_int (y : ℝ) :
    IntervalIntegrable (cutoff y) volume 0 1 :=
  (antitone_step y).intervalIntegrable.sub (Continuous.intervalIntegrable (by fun_prop) _ _)

lemma cutoff_mean (y : ℝ) :
    (∫ t in (0:ℝ)..1, cutoff y t) = center y := by
  have he : (fun t : ℝ => if t ≤ Int.fract y then (1:ℝ) else 0) =
      (Set.Iic (Int.fract y)).indicator (fun _ => (1:ℝ)) := by
    ext t
    simp only [Set.indicator, Set.mem_Iic]
  have hv : (∫ t in (0:ℝ)..1, if t ≤ Int.fract y then (1:ℝ) else 0) = Int.fract y := by
    rw [intervalIntegral.integral_of_le zero_le_one, he, setIntegral_indicator measurableSet_Iic,
      Set.Ioc_inter_Iic, inf_eq_right.mpr (Int.fract_lt_one y).le, setIntegral_const,
      Real.volume_real_Ioc_of_le (Int.fract_nonneg y)]
    simp
  unfold cutoff center
  rw [intervalIntegral.integral_sub (antitone_step y).intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) _ _), hv,
    intervalIntegral.integral_sub (f := fun _ => (1:ℝ)) (g := fun x : ℝ => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  norm_num

lemma cutoff_card {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) (t : ℝ) :
    (∑ i, cutoff (x i) t) =
    ((((univ.filter (fun i => t ≤ Int.fract (x i) ∧ Int.fract (x i) < 1)).card : ℝ)
        / N) - (1 - t)) * N := by
  have hp : (N : ℝ) ≠ 0 := by positivity
  rw [sub_mul, div_mul_cancel₀ _ hp, card_filter]
  simp only [Int.fract_lt_one, and_true, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    cutoff, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma cutoff_bound {C M : ℝ} (hc : 0 < C) (het : ErdosTuran C)
    {N H : ℕ} (x : Fin N → ℝ) (hN : 1 ≤ N) (hH : 1 ≤ H)
    (hw : ∀ h : ℕ, 1 ≤ h → h ≤ H → ‖∑ i, eAlt ((h:ℝ)*x i)‖ ≤ M)
    (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) :
    |∑ i, cutoff (x i) t| ≤ C*((N:ℝ)/((H:ℝ)+1)+(harmonic H:ℝ)*M) := by
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hp : 0 < (N:ℝ) := by positivity
  have he := het N H hN hH x t 1 ht.1.le ht.2 le_rfl
  rw [cutoff_card hN, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right he hp.le).trans ?_
  rw [mul_assoc, add_mul, one_div, inv_mul_eq_div]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hc.le
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, sum_mul]
  refine sum_le_sum fun h hh => ?_
  obtain ⟨hh₁,hh₂⟩ := mem_Icc.mp hh
  rw [norm_div, Complex.norm_natCast, mul_assoc, div_mul_cancel₀ _ hp.ne', one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [eAlt] using hw h hh₁ hh₂

lemma sum_center_fin {C M : ℝ} (hc : 0 < C) (het : ErdosTuran C)
    {N H : ℕ} (x : Fin N → ℝ) (hN : 1 ≤ N) (hH : 1 ≤ H)
    (hw : ∀ h : ℕ, 1 ≤ h → h ≤ H → ‖∑ i, eAlt ((h:ℝ)*x i)‖ ≤ M) :
    |∑ i, center (x i)| ≤ C*((N:ℝ)/((H:ℝ)+1)+(harmonic H:ℝ)*M) := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (f := fun t => ∑ i, cutoff (x i) t)
    (C := C*((N:ℝ)/((H:ℝ)+1)+(harmonic H:ℝ)*M))
    (fun t ht => by simpa only [Real.norm_eq_abs] using cutoff_bound hc het x hN hH hw t ht)
  rw [intervalIntegral.integral_finsetSum (fun i _ => cutoff_int (x i))] at he
  simpa only [cutoff_mean, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using he

lemma reindex {ι E : Type} [AddCommMonoid E] (s : Finset ι) (f : ι → E) :
    (∑ i : Fin s.card, f (s.equivFin.symm i)) = ∑ j ∈ s, f j := by
  rw [s.equivFin.symm.sum_comp (fun j : s => f j.val)]
  exact sum_attach s f

lemma centered_bound {ι : Type} {C M : ℝ} (hc : 0 < C) (het : ErdosTuran C)
    (s : Finset ι) (x : ι → ℝ) (hm : 0 ≤ M) {H : ℕ} (hH : 1 ≤ H)
    (hw : ∀ h : ℕ, 1 ≤ h → h ≤ H → ‖∑ i ∈ s, eAlt ((h:ℝ)*x i)‖ ≤ M) :
    |∑ i ∈ s, center (x i)| ≤ C*((s.card:ℝ)/((H:ℝ)+1)+(harmonic H:ℝ)*M) := by
  by_cases h : s.Nonempty
  · have he := sum_center_fin hc het (fun i => x (s.equivFin.symm i)) (card_pos.mpr h) hH
      (M := M) (fun j hj h' => by
        rw [reindex s (fun i => eAlt ((j:ℝ)*x i))]; exact hw j hj h')
    rw [reindex s (fun i => center (x i))] at he
    exact he
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty, abs_zero]
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    positivity

end BH01.Saw
end

noncomputable section
open scoped Classical
open Finset
namespace BH01.Saw

/-- Two disjoint copies give exactly the nonnegative integral weights 1 + μ. -/
def copies (s : Finset ℕ) : Finset (ℕ ⊕ ℕ) :=
  (s.filter (fun n => 0 ≤ muR n)).disjSum (s.filter (fun n => 0 < muR n))

def proj : ℕ ⊕ ℕ → ℕ := Sum.elim id id

lemma card_copies (s : Finset ℕ) : (copies s).card ≤ 2*s.card := by
  rw [copies, card_disjSum, two_mul]
  exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)

lemma mu_cases (n : ℕ) : muR n = -1 ∨ muR n = 0 ∨ muR n = 1 := by
  have hn := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := n))
  have h : ArithmeticFunction.moebius n = -1 ∨ ArithmeticFunction.moebius n = 0 ∨
      ArithmeticFunction.moebius n = 1 := by omega
  unfold muR
  exact_mod_cast h

lemma sum_copies {E : Type} [AddCommGroup E] [Module ℝ E] (s : Finset ℕ) (f : ℕ → E) :
    (∑ p ∈ copies s, f (proj p)) = (∑ n ∈ s, f n) + ∑ n ∈ s, muR n • f n := by
  rw [copies, sum_disjSum, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rcases mu_cases n with h|h|h <;> norm_num [h, proj]

lemma sum_copies_norm {x M Y : ℝ} {a b : ℕ} (hu : ExpBound (fun _ => 1) x a b M Y)
    (hw : ExpBound muR x a b M Y) (h : ℕ) (hh : 1 ≤ h) (hY : (h:ℝ) ≤ Y) :
    ‖∑ p ∈ copies (Ioc a b), eAlt ((h:ℝ) * (x / proj p))‖ ≤ 2*M := by
  have h₁ := hu h hh hY
  have h₂ := hw h hh hY
  have he := sum_copies (Ioc a b) (fun n => eAlt ((h:ℝ) * (x / n)))
  rw [he, two_mul]
  simp only [Complex.real_smul, ← mul_div_assoc]
  simp only [Complex.ofReal_one, one_mul] at h₁
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

lemma weighted_center {C : ℝ} (hc : 0 < C) (het : ErdosTuran C)
    {x D M Y : ℝ} {a b H : ℕ} (_hd : 0 ≤ D) (hb : (b:ℝ) ≤ 2*D) (hm : 0 ≤ M)
    (hH : 1 ≤ H) (hY : (H:ℝ) ≤ Y) (hu : ExpBound (fun _ => 1) x a b M Y)
    (hw : ExpBound muR x a b M Y) :
    |∑ n ∈ Ioc a b, muR n * center (x/n)| ≤ C*(6*D/((H:ℝ)+1)+3*(harmonic H:ℝ)*M) := by
  let s := Ioc a b
  have h₁ := centered_bound hc het s (fun n => x / n) hm hH (fun h hh hH' => by
    have h₀ := hu h hh (le_trans (Nat.cast_le.mpr hH') hY)
    simpa only [Complex.ofReal_one, one_mul, ← mul_div_assoc] using h₀)
  have h₂ := centered_bound hc het (copies s) (fun p => x / proj p) (by positivity : 0 ≤ 2*M)
    hH (fun h hh hH' => sum_copies_norm hu hw h hh (le_trans (Nat.cast_le.mpr hH') hY))
  have he := sum_copies s (fun n => center (x/n))
  simp only [smul_eq_mul] at he
  rw [← sub_eq_iff_eq_add'.mpr he]
  refine (abs_sub _ _).trans ((add_le_add h₂ h₁).trans ?_)
  have hcard : (s.card:ℝ) ≤ 2*D := by
    apply le_trans _ hb
    exact_mod_cast (show s.card ≤ b by rw [show s = Ioc a b by rfl, Nat.card_Ioc]; omega)
  have hdbl : ((copies s).card:ℝ) ≤ 2*(s.card:ℝ) := by exact_mod_cast card_copies s
  have hh : 0 < (H:ℝ)+1 := by positivity
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  field_simp
  linarith only [hdbl, hcard]

end BH01.Saw
end

noncomputable section
open scoped Classical
open Finset
namespace BH01
namespace Saw

lemma harmonic_bound {x : ℝ} (hx : 1 ≤ x) :
    (harmonic ⌊x ^ (1/50:ℝ)⌋₊ : ℝ) ≤ 11 * x^(2/1000:ℝ) := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy : 1 ≤ x ^ (1/50:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hb := harmonic_floor_le_one_add_log _ hy
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < x ^ (2/1000:ℝ))
  rw [Real.log_rpow hx₀] at hb hl
  linarith only [hb,hl, Real.one_le_rpow hx (show (0:ℝ) ≤ 2/1000 by norm_num)]

lemma floor_bound {x : ℝ} (hx : 1 ≤ x) :
    1 / ((⌊x ^ (1/50:ℝ)⌋₊:ℝ)+1) ≤ x ^ (-7/1000:ℝ) := by
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy : 0 < x ^ (1/50:ℝ) := by positivity
  calc
    _ ≤ 1 / x ^ (1/50:ℝ) := one_div_le_one_div_of_le hy (Nat.lt_floor_add_one _).le
    _ = x ^ (-(1/50):ℝ) := by rw [Real.rpow_neg hp.le, one_div]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

lemma final_bounds {C x D M : ℝ} (hc : 0 < C) (hx : 1 ≤ x) (hd : 0 ≤ D) (hm : 0 ≤ M) :
    C*(6*D/((⌊x ^ (1/50:ℝ)⌋₊:ℝ)+1)+3*(harmonic ⌊x ^ (1/50:ℝ)⌋₊:ℝ)*
      (M*D*x^(-9/1000:ℝ))) ≤ 39*C*(M+1)*D*x^(-7/1000:ℝ) := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h₁ := mul_le_mul_of_nonneg_left (floor_bound hx) (by positivity : 0 ≤ 6*D)
  rw [← mul_div_assoc, mul_one] at h₁
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (harmonic_bound hx) (by norm_num : (0:ℝ) ≤ 3))
    (by positivity : 0 ≤ M*D*x^(-9/1000:ℝ))
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc.le) ?_
  have he : x^(2/1000:ℝ) * x^(-9/1000:ℝ) = x^(-7/1000:ℝ) := by
    rw [← Real.rpow_add hx₀]
    norm_num
  have hp : 0 < x^(-7/1000:ℝ) := by positivity
  calc
    _ = C * ((6 + 33*M)*D*x^(-7/1000:ℝ)) := by
      rw [← he]
      ring
    _ ≤ _ := by
      have h : 0 ≤ C*D*x^(-7/1000:ℝ) := by positivity
      linarith only [h, mul_nonneg hm h]

end Saw

open Saw in
theorem alt_saw : AltSaw := by
  obtain ⟨C,hc,het⟩ := Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality
  have h : ErdosTuran C := by
    intro N H hN hH y p q hp hpq hq
    convert het N H hN hH y p q hp hpq hq using 1
    congr!
  refine ⟨39*C, by positivity, ?_⟩
  intro x D M a b hx hd _ hb hm hw hu
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy : 1 ≤ x ^ (1/50:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hH : 1 ≤ ⌊x ^ (1/50:ℝ)⌋₊ := (Nat.one_le_floor_iff _).mpr hy
  have hd₀ : 0 ≤ D := zero_le_one.trans hd
  exact (weighted_center hc h hd₀ hb (by positivity : 0 ≤ M*D*x^(-9/1000:ℝ)) hH
    (Nat.floor_le (zero_le_one.trans hy)) hu hw).trans (final_bounds hc hx hd₀ hm)

end BH01
end

noncomputable section
open scoped Classical
open Finset
namespace BH01
namespace Saw

lemma low_term (x : ℝ) (n : ℕ) :
    |muR n * q n * Int.fract (x/n)| ≤ q n := by
  have hn : 0 ≤ q n := by unfold q; positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg (Int.fract_nonneg (x/n))]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hn)
    (Int.fract_lt_one _).le).trans (mul_le_of_le_one_left hn (muR_abs_le_one n))

lemma low_dyad {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ 2*m) :
    |∑ j ∈ Ioc m n, q j| ≤ 1 * (m:ℝ)^β := by
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hq : 0 ≤ q m := by unfold q; positivity
  have hp : (m:ℝ)^β = m * q m := by
    rw [show β = 1 + -lam by norm_num [β,lam], Real.rpow_add hm₀, Real.rpow_one, q]
  calc
    _ ≤ ∑ _j ∈ Ioc m n, q m := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      rw [abs_of_nonneg (by unfold q; positivity : 0 ≤ q j)]
      exact Real.rpow_le_rpow_of_nonpos hm₀ (Nat.cast_le.mpr (mem_Ioc.mp hj).1.le)
        (by norm_num [lam])
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, one_mul, hp]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hq

lemma low_power {x : ℝ} (hx : 1 ≤ x) {a : ℕ} (ha : (a:ℝ) ≤ 2*x^(49/100:ℝ)) :
    (a:ℝ)^β ≤ (2:ℝ)^β * x^gam := by
  have hx₀ := zero_le_one.trans hx
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) ha (by norm_num [β] : 0 ≤ β)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← Real.rpow_mul hx₀,
    show (49/100:ℝ)*β = gam by norm_num [β,gam]]

end Saw

open Saw in
theorem saw_low :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → ∀ a : ℕ, (a:ℝ) ≤ 2*x^(49/100:ℝ) →
      |∑ n ∈ Ioc 0 a, muR n * q n * Int.fract (x/n)| ≤ K*x^gam := by
  have hβ : 0 < β := by norm_num [β]
  have hF := altFront_pos hβ
  refine ⟨1 + altFront β * (2:ℝ)^β, by positivity, ?_⟩
  intro x hx a ha
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  apply le_trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => low_term x n))
  by_cases h : 1 ≤ a
  · have hm := alt_front q Nat.zero_lt_one h hβ (by norm_num : (0:ℝ) ≤ 1)
      (fun _ _ h₁ _ _ h₂ => low_dyad h₁ h₂)
    rw [mul_one] at hm
    have h₁ : (∑ j ∈ Ioc 0 1, q j) = 1 := by
      rw [sum_Ioc_succ_top le_rfl]
      simp [q]
    rw [alt_split q (by norm_num : 0 ≤ 1) h, h₁, add_mul, one_mul, mul_assoc]
    exact add_le_add (Real.one_le_rpow hx (by norm_num [gam]))
      (((le_abs_self _).trans hm).trans (mul_le_mul_of_nonneg_left (low_power hx ha) hF.le))
  · rw [Ioc_eq_empty (by omega : ¬0 < a), sum_empty]
    positivity

end BH01
end

noncomputable section
open scoped Classical
open Finset Filter
namespace BH01

def AltOscAt (x : ℝ) : Prop :=
  ∀ (D : ℝ) (a b : ℕ), x^(49/100:ℝ) ≤ D → D ≤ x^(7/10:ℝ) →
    D ≤ a → (b:ℝ) ≤ 2*D →
    ExpBound muR x a b (2*D*x^(-9/1000:ℝ)) (x^(1/50:ℝ)) ∧
    ExpBound (fun _ => 1) x a b (2*D*x^(-9/1000:ℝ)) (x^(1/50:ℝ))

def AltOsc : Prop := ∀ᶠ x : ℝ in atTop, AltOscAt x

namespace Saw

def DyadBound (K : ℝ) : Prop :=
  ∀ (x D M : ℝ) (a b : ℕ), 1 ≤ x → 1 ≤ D → D ≤ a → (b:ℝ) ≤ 2*D → 0 ≤ M →
    ExpBound muR x a b (M*D*x^(-9/1000:ℝ)) (x^(1/50:ℝ)) →
    ExpBound (fun _ => 1) x a b (M*D*x^(-9/1000:ℝ)) (x^(1/50:ℝ)) →
    |∑ n ∈ Ioc a b, muR n * (Int.fract (x/n) - 1/2)| ≤ K * (M+1) * D * x^(-7/1000:ℝ)

def mid (x : ℝ) (n : ℕ) := muR n * (Int.fract (x/n) - 1/2) * q n

lemma mid_dyad {K x : ℝ} (hK : 0 < K) (hs : DyadBound K)
    (hx : 1 ≤ x) (ho : AltOscAt x) {m n : ℕ}
    (hm : ⌈x^(49/100:ℝ)⌉₊ ≤ m) (hmn : m ≤ n)
    (hn : n ≤ ⌈x^(7/10:ℝ)⌉₊) (hnm : n ≤ 2*m) :
    |∑ j ∈ Ioc m n, mid x j| ≤ (K*3*x^(-7/1000:ℝ)) * (m:ℝ)^β := by
  rcases hmn.eq_or_lt with h|h
  · subst n
    rw [Ioc_self, sum_empty, abs_zero]
    positivity
  have hm₁ : x^(49/100:ℝ) ≤ (m:ℝ) := Nat.ceil_le.mp hm
  have hm₂ : (m:ℝ) ≤ x^(7/10:ℝ) := (Nat.lt_ceil.mp (h.trans_le hn)).le
  have hm' : 1 ≤ (m:ℝ) := (Real.one_le_rpow hx (by norm_num)).trans hm₁
  have hm₀ : 0 < (m:ℝ) := zero_lt_one.trans_le hm'
  have hp : (m:ℝ)^β = m * q m := by
    rw [show β = 1 + -lam by norm_num [β,lam], Real.rpow_add hm₀, Real.rpow_one, q]
  rw [hp, show K*3*x^(-7/1000:ℝ)*(m*q m) = K*(2+1)*m*x^(-7/1000:ℝ)*q m by ring]
  unfold mid
  refine alt_abel _ q h.le (by unfold q; positivity) ?_ ?_
  · intro i hi _
    exact Real.rpow_le_rpow_of_nonpos (hm₀.trans_le (Nat.cast_le.mpr hi))
      (Nat.cast_le.mpr (Nat.le_succ i)) (by norm_num [lam])
  · intro i _ hi
    have hi' : (i:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hi.trans hnm
    have he := ho m m i hm₁ hm₂ le_rfl hi'
    exact hs x m 2 m i hx hm' le_rfl hi' (by norm_num) he.1 he.2

lemma mid_power {x : ℝ} (hx : 1 ≤ x) :
    x^(-7/1000:ℝ) * (⌈x^(7/10:ℝ)⌉₊:ℝ)^β ≤ (2:ℝ)^β * x^gam := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have h₁ : 1 ≤ x^(7/10:ℝ) := Real.one_le_rpow hx (by norm_num)
  have h₂ : (⌈x^(7/10:ℝ)⌉₊:ℝ) ≤ 2*x^(7/10:ℝ) := by
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans h₁), h₁]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h₂
    (by norm_num [β] : 0 ≤ β)) (by positivity : 0 ≤ x^(-7/1000:ℝ))).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← Real.rpow_mul hx₀.le,
    mul_left_comm, ← Real.rpow_add hx₀]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (by norm_num [β,gam])) (by positivity)

lemma mid_full {K x : ℝ} (hK : 0 < K) (hs : DyadBound K)
    (hx : 1 ≤ x) (ho : AltOscAt x) :
    |∑ j ∈ Ioc ⌈x^(49/100:ℝ)⌉₊ ⌈x^(7/10:ℝ)⌉₊, mid x j| ≤
      altFront β * (K*3) * (2:ℝ)^β * x^gam := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hβ : 0 < β := by norm_num [β]
  have ha : 0 < ⌈x^(49/100:ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hab : ⌈x^(49/100:ℝ)⌉₊ ≤ ⌈x^(7/10:ℝ)⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have h := alt_front (mid x) ha hab hβ (by positivity : 0 ≤ K*3*x^(-7/1000:ℝ))
    (fun _ _ => mid_dyad hK hs hx ho)
  apply h.trans
  have hh := mul_le_mul_of_nonneg_left (mid_power hx)
    (mul_nonneg (altFront_pos hβ).le (by positivity : 0 ≤ K*3))
  simpa only [mul_assoc] using hh

lemma mid_dc {K x : ℝ} (hK : 0 < K) (h : AltMertens K) (hx : 1 ≤ x) :
    |∑ j ∈ Ioc ⌈x^(49/100:ℝ)⌉₊ ⌈x^(7/10:ℝ)⌉₊, muR j * q j| ≤
      altTail K lam * x^gam := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hr : (51/100:ℝ) < lam := by norm_num [lam]
  have ha : 0 < ⌈x^(49/100:ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hab : ⌈x^(49/100:ℝ)⌉₊ ≤ ⌈x^(7/10:ℝ)⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  apply (alt_mertens_tail hK h hr ha hab).trans
  refine mul_le_mul_of_nonneg_left ?_ (altTail_pos hK hr).le
  refine le_trans ?_ (Real.one_le_rpow hx (by norm_num [gam] : 0 ≤ gam))
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · exact_mod_cast (show 1 ≤ ⌈x^(49/100:ℝ)⌉₊ from ha)
  · linarith only [hr]

end Saw
open Saw in
theorem saw_middle (hr : RiemannHypothesis) (hs : AltSaw) (ho : AltOsc) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |∑ n ∈ Ioc ⌈x^(49/100:ℝ)⌉₊ ⌈x^(7/10:ℝ)⌉₊,
          muR n * q n * Int.fract (x/n)| ≤ K * x^gam := by
  obtain ⟨K,hK,h⟩ := hs
  obtain ⟨L,hL,hm⟩ := alt_mertens hr
  have hp := altFront_pos (by norm_num [β] : 0 < β)
  have hp' := altTail_pos hL (by norm_num [lam] : (51/100:ℝ) < lam)
  refine ⟨altFront β * (K*3) * (2:ℝ)^β + altTail L lam/2, by positivity, ?_⟩
  filter_upwards [ho, eventually_ge_atTop (1:ℝ)] with x hox hx
  let s := Ioc ⌈x^(49/100:ℝ)⌉₊ ⌈x^(7/10:ℝ)⌉₊
  have he : (∑ j ∈ s, muR j * q j * Int.fract (x/j)) =
      (∑ j ∈ s, mid x j) + (1/2) * ∑ j ∈ s, muR j * q j := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold mid; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine le_trans (add_le_add (mid_full hK h hx hox)
    (mul_le_mul_of_nonneg_left (mid_dc hL hm hx) (by norm_num : (0:ℝ) ≤ 1/2))) ?_
  exact le_of_eq (by ring)

end BH01
end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01
namespace Saw

def slopeTerm (n : ℕ) : ℝ := muR n * (n:ℝ)^(-(1+lam))

lemma slope_tendsto :
    Tendsto (fun b => ∑ n ∈ Ioc 0 b, slopeTerm n) atTop (𝓝 baseSlope) := by
  have hs : Summable slopeTerm := by
    apply Summable.of_norm_bounded (Real.summable_nat_rpow.mpr
      (by norm_num [lam] : -(1+lam) < -1))
    intro n
    unfold slopeTerm
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(-(1+lam)))]
    exact mul_le_of_le_one_left (by positivity) (muR_abs_le_one n)
  have he := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine he.congr' (Eventually.of_forall fun n => ?_)
  change (∑ i ∈ range (n+1), slopeTerm i) = ∑ i ∈ Ioc 0 n, slopeTerm i
  rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp [slopeTerm, muR]

lemma slope_tail {K : ℝ} (hK : 0 < K) (h : AltMertens K) {m : ℕ} (hm : 1 ≤ m) :
    |baseSlope - ∑ n ∈ Ioc 0 m, slopeTerm n| ≤
      altTail K (1+lam) * (m:ℝ)^(51/100-(1+lam)) := by
  apply le_of_tendsto (slope_tendsto.sub_const (∑ n ∈ Ioc 0 m, slopeTerm n)).abs
  filter_upwards [eventually_ge_atTop m] with j hj
  rw [alt_split slopeTerm (Nat.zero_le m) hj, add_sub_cancel_left]
  exact alt_mertens_tail hK h (by norm_num [lam] : (51/100:ℝ) < 1+lam) hm hj

/-- A second Abel step with the decreasing floor weight avoids changing
the order of a moving divisor sum. -/
lemma floor_tail {K : ℝ} (hK : 0 < K) (h : AltMertens K)
    {x : ℝ} (hx : 0 ≤ x) {m b : ℕ} (hm : 1 ≤ m) (hb : m ≤ b) :
    |∑ n ∈ Ioc m b, muR n * q n * (⌊x/n⌋₊:ℝ)| ≤
      altTail K lam * ((m:ℝ)^(51/100-(1+lam)) * x) := by
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hr : (51/100:ℝ) < lam := by norm_num [lam]
  have hk := altTail_pos hK hr
  have hf : (⌊x/m⌋₊:ℝ) ≤ x/m := Nat.floor_le (by positivity)
  have hdec : ∀ n : ℕ, m ≤ n → n < b → (⌊x/(n+1:ℕ)⌋₊:ℝ) ≤ (⌊x/n⌋₊:ℝ) := by
    intro n hn _
    apply Nat.cast_le.mpr
    exact Nat.floor_mono (div_le_div_of_nonneg_left hx (hm₀.trans_le (Nat.cast_le.mpr hn))
      (Nat.cast_le.mpr (Nat.le_succ n)))
  have hh := alt_abel (fun n => muR n * q n) (fun n => (⌊x/n⌋₊:ℝ)) hb
    (Nat.cast_nonneg _) hdec (fun _ hi _ => alt_mertens_tail hK h hr hm hi)
  refine hh.trans ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_)
  rw [show 51/100-(1+lam) = 51/100-lam-1 by ring, Real.rpow_sub_one hm₀.ne']
  ring

lemma high_power {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : x^(7/10:ℝ) ≤ (m:ℝ)) :
    (m:ℝ)^(51/100-(1+lam)) * x ≤ x^gam := by
  have hpos : 0 < x := zero_lt_one.trans_le hx
  have he := Real.rpow_le_rpow_of_nonpos (by positivity) hm
    (by norm_num [lam] : 51/100-(1+lam) ≤ 0)
  refine (mul_le_mul_of_nonneg_right he hpos.le).trans ?_
  rw [← Real.rpow_mul hpos.le, ← Real.rpow_add_one hpos.ne']
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [lam,gam])

end Saw

open Saw in
theorem saw_tail (hr : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → ∀ m : ℕ, x^(7/10:ℝ) ≤ (m:ℝ) →
      m ≤ ⌊x⌋₊ →
      |(∑ n ∈ Ioc m ⌊x⌋₊, muR n * q n * (⌊x/n⌋₊:ℝ)) -
        (baseSlope - ∑ n ∈ Ioc 0 m, muR n * (n:ℝ)^(-(1+lam))) * x| ≤ K*x^gam := by
  obtain ⟨K,hK,h⟩ := alt_mertens hr
  have hc := altTail_pos hK (by norm_num [lam] : (51/100:ℝ) < lam)
  have hc' := altTail_pos hK (by norm_num [lam] : (51/100:ℝ) < 1+lam)
  refine ⟨altTail K lam + altTail K (1+lam), by positivity, ?_⟩
  intro x hx m hm hb
  have hx₀ := zero_le_one.trans hx
  have hm' : 1 ≤ (m:ℝ) := (Real.one_le_rpow hx (by norm_num)).trans hm
  have hm₀ : 1 ≤ m := by exact_mod_cast hm'
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hx₀, add_mul]
  have he := high_power hx hm
  refine add_le_add ((floor_tail hK h hx₀ hm₀ hb).trans (mul_le_mul_of_nonneg_left he hc.le)) ?_
  refine (mul_le_mul_of_nonneg_right (slope_tail hK h hm₀) hx₀).trans ?_
  exact (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left he hc'.le)

end BH01
end
