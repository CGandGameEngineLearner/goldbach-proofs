import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Oscillation
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Fractional
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.PowerBounds

noncomputable section
open scoped Classical
open Finset Filter
namespace BH01

private lemma alt_vaughan_sum {x : ℝ} {a b : ℕ} (hxa : x^(1/10:ℝ) ≤ a) (φ : ℕ → ℂ) :
    (∑ d ∈ Ioc a b, (muR d:ℂ)*φ d) =
      (∑ d ∈ Ioc a b, (((altLong x * altZ) * altLong x) d:ℂ)*φ d) -
      ∑ d ∈ Ioc a b, (((altShort x * altShort x) * altZ) d:ℂ)*φ d := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [alt_vaughan x d (hxa.trans_lt (Nat.cast_lt.mpr (mem_Ioc.mp hd).1)), Complex.ofReal_sub,
    sub_mul]

theorem alt_osc (h₂ : ∀ᶠ x in atTop, AltIIAt x) : AltOsc := by
  filter_upwards [eventually_ge_atTop (1:ℝ), h₂, meter_one, meter_plain, alt_dyadic_eventual,
    alt_divisor_eventual, (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/10)).eventually
      (eventually_ge_atTop 2)] with x hx ht h1 h0 hdy hdiv hx'
  have hp := zero_lt_one.trans_le hx
  have hxx : 2*x^(7/10:ℝ) ≤ x := by
    calc
      _ ≤ x^(3/10:ℝ)*x^(7/10:ℝ) := mul_le_mul_of_nonneg_right hx' (by positivity)
      _ = x := by rw [← Real.rpow_add hp,show (3/10:ℝ)+7/10=1 by norm_num,Real.rpow_one]
  intro D a b hD hD' ha hb
  have hD0 : 0 < D := (Real.rpow_pos_of_pos hp _).trans_le hD
  constructor
  · intro h hh hh'
    by_cases hab : a ≤ b
    · have hxa : x^(1/10:ℝ) ≤ a :=
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/10:ℝ) ≤ 49/100)).trans
          (hD.trans ha)
      have ha' : ⌊x^(1/5:ℝ)⌋₊ ≤ a :=
        Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le hx
          (by norm_num : (1/5:ℝ) ≤ 49/100)).trans (hD.trans ha))
      have hshort : ∀ j ∈ Icc 1 ⌊x^(1/5:ℝ)⌋₊,
          |(altShort x * altShort x) j| ≤ x^(1/5000:ℝ) := by
        intro j hj
        have hle : (j:ℝ) ≤ x^(1/5:ℝ) :=
          (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity))
        have hle' := Real.rpow_le_self_of_one_le hx (by norm_num : (1/5:ℝ) ≤ 1)
        exact (alt_short_weight x j).trans
          (hdiv _ (mem_Icc.mp hj).1 (by linarith only [hle,hle',hp]))
      rw [alt_vaughan_sum hxa (fun d => eAlt ((h:ℝ)*x/d)), alt_type_one x hp _ (ha'.trans hab)]
      refine (norm_sub_le _ _).trans ((add_le_add (alt_type_two ht hx hxx hdiv hdy
        hD hD' ha hb hh hh') (h1 D a b h (fun j => (altShort x * altShort x) j)
            hD hD' ha hb hh hh' hshort)).trans ?_)
      have he := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (-1/100:ℝ) ≤ -9/1000)) hD0.le
      linarith only [he]
    · rw [Ioc_eq_empty_of_le (le_of_not_ge hab), sum_empty, norm_zero]
      positivity
  · intro h hh hh'
    simp only [Complex.ofReal_one, one_mul]
    refine (h0 D a b h hD hD' ha hb hh hh').trans ?_
    have he := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (-1/50:ℝ) ≤ -9/1000)) hD0.le
    linarith only [he, show 0 ≤ D*x^(-9/1000:ℝ) by positivity]

end BH01
end

noncomputable section
open scoped Classical
open Finset Filter
namespace BH01

private lemma alt_floor {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : 0 < j) :
    muR j * q j * (⌊x/j⌋₊:ℝ) =
      muR j * (j:ℝ)^(-(1+lam)) * x - muR j * q j * Int.fract (x/j) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [natCast_floor_eq_intCast_floor (by positivity : 0 ≤ x/j), ← Int.self_sub_fract,
      q, show -(1+lam) = -lam-1 by ring, Real.rpow_sub_one hj'.ne']
  ring

private theorem alt_decompose {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ ⌊x⌋₊) :
    mother x =
      ((∑ n ∈ Ioc b ⌊x⌋₊, muR n * q n * (⌊x/n⌋₊:ℝ)) -
        (baseSlope - ∑ n ∈ Ioc 0 b, muR n * (n:ℝ)^(-(1+lam))) * x) -
      ((∑ n ∈ Ioc 0 a, muR n * q n * Int.fract (x/n)) +
        ∑ n ∈ Ioc a b, muR n * q n * Int.fract (x/n)) := by
  have hs :
      (∑ n ∈ Ioc 0 b, muR n * q n * (⌊x/n⌋₊:ℝ)) =
      (∑ n ∈ Ioc 0 b, muR n * (n:ℝ)^(-(1+lam))) * x -
      ∑ n ∈ Ioc 0 b, muR n * q n * Int.fract (x/n) := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun _ hn => alt_floor hx (mem_Ioc.mp hn).1
  unfold mother
  rw [← alt_Ioc_eq]
  change (∑ n ∈ Ioc 0 ⌊x⌋₊, muR n * q n * (⌊x/n⌋₊:ℝ)) - baseSlope*x = _
  rw [alt_split _ (Nat.zero_le b) hb, hs,
    alt_split (fun n => muR n * q n * Int.fract (x/n)) (Nat.zero_le a) hab]
  ring

private theorem alt_small_bound {x : ℝ} (hx : 1 ≤ x) :
    |mother x| ≤ x*x + |baseSlope| * x := by
  have hx₀ := zero_le_one.trans hx
  rw [mother, ← alt_Ioc_eq]
  refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_mul,abs_of_nonneg hx₀]))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Ioc 0 ⌊x⌋₊, x := by
      refine sum_le_sum fun n hn => ?_
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from (mem_Ioc.mp hn).1)
      have hq : q n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num [lam])
      have hq' : 0 ≤ q n := by unfold q; positivity
      have hm : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := muR_abs_le_one n
      have hfloor : |(⌊x/n⌋₊:ℝ)| = (⌊x/n⌋₊:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_mul, abs_mul, abs_of_nonneg hq', hfloor]
      have hq'' := (mul_le_mul hm hq hq' zero_le_one).trans_eq (one_mul _)
      exact (mul_le_of_le_one_left (Nat.cast_nonneg ⌊x/n⌋₊) hq'').trans
        ((Nat.floor_le (by positivity)).trans (div_le_self hx₀ hn'))
    _ ≤ _ := by
      rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hx₀) hx₀

private theorem alt_mother_large (hr : RiemannHypothesis) (h₂ : ∀ᶠ x in atTop, AltIIAt x) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, |mother x| ≤ K*x^gam := by
  obtain ⟨K₁,hK₁,hl⟩ := saw_low
  obtain ⟨K₂,hK₂,hm⟩ := saw_middle hr alt_saw (alt_osc h₂)
  obtain ⟨K₃,hK₃,ht⟩ := saw_tail hr
  refine ⟨K₃ + (K₁ + K₂),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hm,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/10)).eventually (eventually_ge_atTop 2)]
    with x hx hm' hx'
  have hx₀ := zero_lt_one.trans_le hx
  let a := ⌈x^(49/100:ℝ)⌉₊
  let b := ⌈x^(7/10:ℝ)⌉₊
  have hab : a ≤ b := Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have ha : (a:ℝ) ≤ 2*x^(49/100:ℝ) := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    linarith only [Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 49/100)]
  have hb : b ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    calc
      _ ≤ 2*x^(7/10:ℝ) := by linarith only [Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 7/10)]
      _ ≤ x^(3/10:ℝ)*x^(7/10:ℝ) := mul_le_mul_of_nonneg_right hx' (by positivity)
      _ = x := by rw [← Real.rpow_add hx₀,show (3/10:ℝ)+7/10=1 by norm_num,Real.rpow_one]
  rw [alt_decompose hx₀.le hab hb,add_mul,add_mul K₁]
  exact (abs_sub _ _).trans (add_le_add (ht x hx b (Nat.le_ceil _) hb)
    ((abs_add_le _ _).trans (add_le_add (hl x hx a ha) hm')))

theorem alt_mother (hr : RiemannHypothesis) (h₂ : ∀ᶠ x in atTop, AltIIAt x) :
    MotherBound := by
  obtain ⟨K,hK,h⟩ := alt_mother_large hr h₂
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  let L := max M 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨K+(L*L+|baseSlope| * L),by positivity,?_⟩
  intro x hx
  have hxp := zero_lt_one.trans_le hx
  by_cases hxm : M ≤ x
  · exact (hM x hxm).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  · have hxl := (le_of_not_ge hxm).trans (le_max_left M 1)
    refine (alt_small_bound hx).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hx (by norm_num [gam])))
    refine le_trans ?_ (le_add_of_nonneg_left hK.le)
    gcongr

end BH01
end

namespace BH01

/-- The deterministic Möbius kernel saves a fixed power below x^θ. -/
theorem mother_bound (hr : RiemannHypothesis) : MotherBound :=
  alt_mother hr meter_two

end BH01
