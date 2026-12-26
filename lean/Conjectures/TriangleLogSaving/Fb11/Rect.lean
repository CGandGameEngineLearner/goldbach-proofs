import Conjectures.TriangleLogSaving.Fb11.Basic
import Conjectures.Goldbach.AlpogeWangPrimeBoxGrhSingleMellinMainTerm

noncomputable section
namespace FB11
open scoped Classical
open Filter Finset MeasureTheory

namespace Rect

variable {q : ℕ} [NeZero q]

private def delta (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then 1 else 0

private def integ (l u : ℝ) (w : ℝ → ℝ) : ℂ :=
  ∫ x in Set.Ioc l u, (w x : ℂ) / (Real.log x : ℂ)

private def main (χ : DirichletCharacter ℂ q) (l u : ℝ) (w : ℝ → ℝ) : ℂ :=
  ∑ x ∈ (Finset.Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime, χ (x : ZMod q) * (w x : ℂ)

private def err (χ : DirichletCharacter ℂ q) (l u : ℝ) (w : ℝ → ℝ) : ℂ :=
  main χ l u w - delta χ * integ l u w

private lemma delta_norm (χ : DirichletCharacter ℂ q) : ‖delta χ‖ ≤ 1 := by
  unfold delta
  split <;> simp

private lemma log_lb {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ Real.log x :=
  (by linarith only [Real.log_two_gt_d9] : 1/2 ≤ Real.log 2).trans
    (Real.log_le_log (by norm_num) hx)

private lemma ratio_cont {p : ℕ} {l u : ℝ} (hp : 1 ≤ (p:ℝ)) (hl : 2*(p:ℝ) ≤ l) :
    ContinuousOn (ratio p) (Set.Icc l u) := by
  have hp0 : 0 < (p:ℝ) := by linarith only [hp]
  have hlog : ContinuousOn Real.log (Set.Icc l u) :=
    continuousOn_id.log (fun x hx => (show 0 < x by linarith only [hl,hp,hx.1]).ne')
  have hdiv : ∀ x ∈ Set.Icc l u, 1 < x/(p:ℝ) :=
    fun x hx => (lt_div_iff₀ hp0).mpr (by linarith only [hl,hp,hx.1])
  have hlog' : ContinuousOn (fun x => Real.log (x/p)) (Set.Icc l u) :=
    (continuousOn_id.div_const (p:ℝ)).log (fun x hx => (zero_lt_one.trans (hdiv x hx)).ne')
  exact hlog.div hlog' (fun x hx => (Real.log_pos (hdiv x hx)).ne')

private lemma ratio_lb {p : ℕ} {x : ℝ} (hp : 1 ≤ (p:ℝ)) (hx : 2*(p:ℝ) ≤ x) :
    0 ≤ ratio p x := by
  have hp0 : 0 < (p:ℝ) := by linarith only [hp]
  exact div_nonneg (Real.log_nonneg (by linarith only [hp,hx]))
    (Real.log_nonneg ((le_div_iff₀ hp0).mpr (by linarith only [hp,hx])))

private lemma ratio_ub {p : ℕ} {x U : ℝ} (hp : 1 ≤ (p:ℝ)) (hx : 2*(p:ℝ) ≤ x)
    (hU : x ≤ U) : ratio p x ≤ 2 * Real.log U := by
  have hp0 : 0 < (p:ℝ) := by linarith only [hp]
  have hlog := log_lb ((le_div_iff₀ hp0).mpr hx)
  have hcomp := Real.log_le_log (show 0 < x by linarith only [hp,hx]) hU
  have hnn := Real.log_nonneg (show 1 ≤ U by linarith only [hp,hx,hU])
  apply (div_le_iff₀ (show 0 < Real.log (x/p) by linarith only [hlog])).mpr
  nlinarith only [hcomp,mul_le_mul_of_nonneg_left hlog hnn]

private lemma ratio_decr {p : ℕ} {x y : ℝ} (hp : 1 ≤ (p:ℝ)) (hx : 2*(p:ℝ) ≤ x)
    (hxy : x ≤ y) : ratio p y ≤ ratio p x := by
  have hp0 : 0 < (p:ℝ) := by linarith only [hp]
  have identity : ∀ z : ℝ, x ≤ z → ratio p z = 1 + Real.log p / Real.log (z/p) := by
    intro z hz
    have hz0 : 0 < z := by linarith only [hx,hp,hz]
    have hnon : 0 < Real.log (z/p) :=
      Real.log_pos ((lt_div_iff₀ hp0).mpr (by linarith only [hx,hp,hz]))
    unfold ratio
    rw [← div_self hnon.ne', ← add_div, Real.log_div hz0.ne' hp0.ne', sub_add_cancel]
  rw [identity y hxy, identity x le_rfl]
  refine add_le_add le_rfl ?_
  apply div_le_div_of_nonneg_left (Real.log_nonneg hp)
  · apply Real.log_pos
    exact (lt_div_iff₀ hp0).mpr (by linarith only [hx,hp])
  · exact Real.log_le_log (div_pos (by linarith only [hx,hp]) hp0)
      (div_le_div_of_nonneg_right hxy hp0.le)

private lemma integrable_log {l u : ℝ} (hl : 2 ≤ l) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc l u)) :
    IntegrableOn (fun x => (g x:ℂ) / (Real.log x : ℂ)) (Set.Ioc l u) := by
  have hh : ContinuousOn (fun x : ℝ => Real.log x) (Set.Icc l u) :=
    continuousOn_id.log (fun x hx => (show 0 < x by linarith only [hl,hx.1]).ne')
  have ht : ContinuousOn (fun x => (g x:ℂ) / (Real.log x : ℂ)) (Set.Icc l u) :=
    (Complex.continuous_ofReal.comp_continuousOn hg).div
      (Complex.continuous_ofReal.comp_continuousOn hh)
      (fun x hx => Complex.ofReal_ne_zero.mpr
        (Real.log_pos (show 1 < x by linarith only [hl,hx.1])).ne')
  exact ht.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma split_err (χ : DirichletCharacter ℂ q) {l a u : ℝ}
    (hl : 2 ≤ l) (hla : l ≤ a) (hau : a ≤ u) {w : ℝ → ℝ}
    (hc : ContinuousOn w (Set.Icc l u)) :
    err χ l u w = err χ l a w + err χ a u w := by
  have hi : integ l u w = integ l a w + integ a u w := by
    unfold integ
    rw [← Set.Ioc_union_Ioc_eq_Ioc hla hau]
    apply setIntegral_union
    · exact Set.Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    · exact measurableSet_Ioc
    · exact integrable_log hl (hc.mono (Set.Icc_subset_Icc le_rfl hau))
    · exact integrable_log (hl.trans hla) (hc.mono (Set.Icc_subset_Icc hla le_rfl))
  unfold err main
  simp only [sum_filter]
  rw [← sum_Ioc_consecutive _ (Nat.floor_mono hla) (Nat.floor_mono hau), hi]
  ring

private lemma log_integral_variation {p : ℕ} {x y : ℝ} (hp : 1 ≤ (p:ℝ))
    (hx : 2*(p:ℝ) ≤ x) (hy : y = x+1) :
    ‖integ x y (ratio p) - (ratio p y:ℂ) * integ x y (fun _ => 1)‖ ≤
      (ratio p x - ratio p y) * 2 := by
  have h2 : 2 ≤ x := by linarith only [hp,hx]
  have hδ := sub_nonneg.mpr (ratio_decr hp hx (show x ≤ y by linarith only [hy]))
  have h0 := integrable_log h2 (ratio_cont (u := y) hp hx)
  have h1 := integrable_log h2 (g := fun _ => 1) (u := y) continuousOn_const
  have hc : Integrable (fun z : ℝ => (ratio p y : ℂ) * (((1:ℝ):ℂ) / (Real.log z:ℂ)))
      (volume.restrict (Set.Ioc x y)) := Integrable.const_mul h1 _
  unfold integ
  rw [← integral_const_mul, ← integral_sub h0 hc]
  refine (norm_setIntegral_le_of_norm_le_const
      (C := (ratio p x - ratio p y)*2) measure_Ioc_lt_top ?_).trans ?_
  · intro z hz
    have hleft := ratio_decr hp hx hz.1.le
    have hright := ratio_decr hp (hx.trans hz.1.le) hz.2
    have hzlog := log_lb (h2.trans hz.1.le)
    rw [← mul_div_assoc, Complex.ofReal_one, mul_one, ← sub_div, ← Complex.ofReal_sub,
        norm_div, Complex.norm_of_nonneg (sub_nonneg.mpr hright),
        Complex.norm_of_nonneg (show 0 ≤ Real.log z by linarith only [hzlog])]
    apply (div_le_iff₀ (show 0 < Real.log z by linarith only [hzlog])).mpr
    nlinarith only [hleft, mul_le_mul_of_nonneg_left hzlog hδ]
  · rw [Real.volume_real_Ioc, show y-x=1 by linarith only [hy], max_eq_left zero_le_one,
      mul_one]

private lemma single_err (χ : DirichletCharacter ℂ q) {p k : ℕ} (hp : 1 ≤ (p:ℝ))
    (hk : 2*(p:ℝ) ≤ k) :
    ‖err χ k (k+1:ℕ) (ratio p) -
      (ratio p (k+1:ℕ) : ℂ) * err χ k (k+1:ℕ) (fun _ => 1)‖ ≤
      (ratio p k - ratio p (k+1:ℕ)) * 2 := by
  have hm : main χ k (k+1:ℕ) (ratio p) =
      (ratio p (k+1:ℕ):ℂ) * main χ k (k+1:ℕ) (fun _ => 1) := by
    unfold main
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hmi := mem_Ioc.mp (mem_filter.mp hi).1
    rw [Nat.floor_natCast, Nat.floor_natCast] at hmi
    obtain rfl : i = k+1 := by omega
    rw [Complex.ofReal_one, mul_one, mul_comm]
  unfold err
  rw [hm]
  have e1 : ∀ a b c d e : ℂ, (a*b - c*d) - a*(b - c*e) = -c * (d - a*e) := by
    intros
    ring
  rw [e1, norm_mul, norm_neg]
  apply (mul_le_mul_of_nonneg_right (delta_norm χ) (norm_nonneg _)).trans
  rw [one_mul]
  exact log_integral_variation hp hk (Nat.cast_add_one k)

private lemma weighted_pre (χ : DirichletCharacter ℂ q) {p l u : ℕ} {B : ℝ}
    (hp : 1 ≤ (p:ℝ)) (hl : 2*(p:ℝ) ≤ l) (hu : l ≤ u)
    (hb : ∀ k : ℕ, l ≤ k → k ≤ u → ‖err χ l k (fun _ => 1)‖ ≤ B) :
    ‖err χ l u (ratio p) - (ratio p u : ℂ) * err χ l u (fun _ => 1)‖ ≤
      (ratio p l - ratio p u) * (B+2) := by
  induction u, hu using Nat.le_induction with
  | base =>
    simp [err, main, integ]
  | succ k hk ih =>
    have hlk : (l:ℝ) ≤ k := Nat.cast_le.mpr hk
    have hkk : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_succ k)
    have hl2 : 2 ≤ (l:ℝ) := by linarith only [hl,hp]
    have hr := ratio_decr hp (hl.trans hlk) hkk
    have hprev := ih (fun i hi hi' => hb i hi (hi'.trans (Nat.le_succ k)))
    have hinc := single_err χ hp (hl.trans hlk)
    have hprod : ‖((ratio p k : ℂ) - (ratio p (k+1:ℕ) : ℂ)) *
        err χ l k (fun _ => 1)‖ ≤ (ratio p k - ratio p (k+1:ℕ)) * B := by
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hr)]
      exact mul_le_mul_of_nonneg_left (hb k hk (Nat.le_succ k)) (sub_nonneg.mpr hr)
    rw [split_err χ hl2 hlk hkk (ratio_cont hp hl),
      split_err χ hl2 hlk hkk (w := fun _ => 1) continuousOn_const]
    have idadd : ∀ a b c d x y : ℂ,
        a+b - y*(c+d) = (a-x*c) + (x-y)*c + (b-y*d) := by
      intros
      ring
    rw [idadd _ _ _ _ (ratio p k:ℂ)]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add hprev hprod)) hinc).trans ?_)
    right
    ring

private lemma weighted (χ : DirichletCharacter ℂ q) {p l u : ℕ} {B : ℝ}
    (hp : 1 ≤ (p:ℝ)) (hl : 2*(p:ℝ) ≤ l) (hu : l ≤ u)
    (hb : ∀ k : ℕ, l ≤ k → k ≤ u → ‖err χ l k (fun _ => 1)‖ ≤ B) :
    ‖err χ l u (ratio p)‖ ≤ ratio p l * (B+2) := by
  have hprev := weighted_pre χ hp hl hu hb
  have hu0 := ratio_lb hp (hl.trans (Nat.cast_le.mpr hu))
  refine (norm_le_norm_add_norm_sub
    ((ratio p u:ℂ) * err χ l u (fun _ => 1)) _).trans ?_
  rw [norm_sub_rev, norm_mul, Complex.norm_of_nonneg hu0]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hb u hu le_rfl) hu0) hprev).trans ?_
  nlinarith only [hu0]

private lemma change_model {p : ℕ} {l u : ℝ} (hp : 0 < (p:ℝ)) (hl : 2 ≤ l) (hu : l ≤ u) :
    integ l u (ratio p) = (p:ℂ) * integ (l/p) (u/p) (fun _ => 1) := by
  let g := fun x : ℝ => ((1:ℝ):ℂ) / (Real.log x : ℂ)
  have hs : integ l u (ratio p) = ∫ x in l..u, g (x/p) := by
    rw [intervalIntegral.integral_of_le hu]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have ht : (Real.log x:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (show 1 < x by linarith only [hl,hx.1])).ne'
    change ((Real.log x / Real.log (x/p):ℝ):ℂ) / (Real.log x:ℂ) =
      ((1:ℝ):ℂ) / (Real.log (x/p) : ℂ)
    rw [Complex.ofReal_div, Complex.ofReal_one, div_right_comm, div_self ht]
  rw [hs, intervalIntegral.integral_comp_div g hp.ne',
    intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hu hp.le),
    Complex.real_smul, Complex.ofReal_natCast]
  rfl

private lemma cancel (χ : DirichletCharacter ℂ q) {p l u : ℕ}
    (hp : p.Prime) (hq : q < p) (hl : 2 ≤ (l:ℝ)) (hu : l ≤ u) :
    (∑ x ∈ (Finset.Ioc l u).filter Nat.Prime,
        χ (x : ZMod q) * (ratio p x : ℂ)) / (p:ℂ) -
      (∑ y ∈ (Finset.Ioc (l/p) (u/p)).filter Nat.Prime,
        χ (p : ZMod q) * χ (y : ZMod q)) =
    err χ l u (ratio p) / (p:ℂ) -
      χ (p:ZMod q) * err χ ((l:ℝ)/p) ((u:ℝ)/p) (fun _ => 1) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos q) hq)
  have hdc : χ (p:ZMod q) * delta χ = delta χ := by
    by_cases ht : χ = 1
    · rw [ht]
      have h1 : (1:DirichletCharacter ℂ q) (p:ZMod q) = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop)
      rw [h1, one_mul]
    · rw [delta, ite_eq_right ht, mul_zero]
  unfold err main
  rw [change_model hp0 hl (Nat.cast_le.mpr hu), sub_div, mul_sub, ← mul_assoc
    (χ (p:ZMod q)) (delta χ), hdc, ← mul_assoc (delta χ), mul_comm (delta χ) (p:ℂ),
    mul_assoc (p:ℂ), mul_div_cancel_left₀ _ hpC]
  simp only [Nat.floor_div_eq_div, Nat.floor_natCast, Complex.ofReal_one, mul_one, mul_sum]
  ring

private def BasicBound (Y : ℕ) (B : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (l u : ℝ),
    (q:ℝ) ≤ Y → 2 ≤ l → l ≤ u → u ≤ 2*l → u ≤ Y →
    ‖err χ l u (fun _ => 1)‖ ≤ B * L Y ^ 3 * Real.sqrt l

private lemma basic_bound (hg : Grh) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℕ in atTop, BasicBound Y B := by
  obtain ⟨C,hC,prime⟩ := Conjectures.Goldbach.AlpogeWangPrimeBoxGrhSingleMellinMainTerm hg
  refine ⟨64*C, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2:ℝ))]
    with Y hy
  intro q _ χ l u hq hl hu hu2 huy
  have hpr := prime (Y:ℝ) l l u 0 q χ hy hl
    (by linarith only [hu,huy,hy]) le_rfl hu hu2 hq (by rw [abs_zero]; positivity)
  have he : ‖err χ l u (fun _ => 1)‖ ≤
      C * Real.sqrt l * (1 + Real.log (2*(Y:ℝ)))^3 := by
    unfold err main delta integ
    by_cases hx : χ = 1 <;>
      simpa only [hx, ↓reduceIte, neg_zero, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, Complex.ofReal_one, mul_one, one_mul] using hpr
  have h0 : 0 ≤ 1 + Real.log (2*(Y:ℝ)) :=
    zero_le_one.trans (le_add_of_nonneg_right (Real.log_nonneg (by linarith only [hy])))
  have hc : 1 + Real.log (2*(Y:ℝ)) ≤ 4 * L Y := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    unfold L
    linarith only [Real.log_le_log (by norm_num) hy,Real.log_two_gt_d9]
  calc
    _ ≤ _ := he
    _ ≤ C * Real.sqrt l * (4 * L Y)^3 := by gcongr
    _ = _ := by ring

private lemma err_wide {Y : ℕ} {B : ℝ}
    (hb : BasicBound Y B) (hB : 0 < B) (hL : 1 ≤ L Y)
    (χ : DirichletCharacter ℂ q) (hq : (q:ℝ) ≤ Y)
    {l u Z : ℝ} (hl : 2 ≤ l) (hu : l ≤ u) (hu4 : u ≤ 4*l) (huz : u ≤ Z) (hz : Z ≤ Y) :
    ‖err χ l u (fun _ => 1)‖ ≤ 2*B * L Y ^ 3 * Real.sqrt Z := by
  have hL0 : 0 ≤ L Y := zero_le_one.trans hL
  have hb' : ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ 2*a → b ≤ Z →
      ‖err χ a b (fun _ => 1)‖ ≤ B * L Y ^ 3 * Real.sqrt Z := by
    intro a b ha hab hb2 hbz
    exact (hb q χ a b hq ha hab hb2 (hbz.trans hz)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hab.trans hbz)) (by positivity))
  by_cases h : u ≤ 2*l
  · apply (hb' l u hl hu h huz).trans
    have h1 : B ≤ 2*B := by linarith only [hB]
    gcongr
  · have hu' := le_of_not_ge h
    have h2 : l ≤ 2*l := by linarith only [hl]
    rw [split_err χ hl h2 hu' continuousOn_const]
    refine (norm_add_le _ _).trans ((add_le_add
      (hb' l (2*l) hl h2 le_rfl (hu'.trans huz))
      (hb' (2*l) u (hl.trans h2) hu' (by linarith only [hu4]) huz)).trans ?_)
    right
    ring

private lemma log_large {Y : ℕ} (hy : 4 ≤ (Y:ℝ)) : 1 ≤ L Y := by
  have h : Real.log 4 ≤ Real.log Y := Real.log_le_log (by norm_num) hy
  rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h
  exact (by linarith only [Real.log_two_gt_d9] : 1 ≤ Real.log 2 + Real.log 2).trans h

private lemma prime_range {Y p : ℕ} {b : ℝ} (hb : exponent b) (hy : 4096 ≤ (Y:ℝ))
    (hp : p ∈ band Y b) :
    p.Prime ∧ (Y:ℝ)^(1/3:ℝ) ≤ p ∧ (p:ℝ) ≤ Real.sqrt Y := by
  obtain ⟨hmem,hp'⟩ := mem_filter.mp hp
  obtain ⟨ht1,ht2⟩ := mem_Ioc.mp hmem
  refine ⟨hp',((Nat.floor_lt (by positivity)).mp ht1).le,?_⟩
  have hp2 := (Nat.le_floor_iff (by positivity)).mp ht2
  rw [Real.sqrt_eq_rpow]
  apply hp2.trans
  exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hy])
    (by rcases hb with h|h <;> rw [h]; norm_num)

private lemma floor_box {Y u p : ℕ} (hy : 4096 ≤ (Y:ℝ)) (hu : u ∈ box Y)
    (hp : (p:ℝ) ≤ Real.sqrt Y) :
    2*(p:ℝ) ≤ ((Y/4:ℕ):ℝ) ∧ Y/4 ≤ u ∧ (u:ℝ) ≤ 4*((Y/4:ℕ):ℝ) ∧
      (u:ℝ) ≤ Y := by
  obtain ⟨hu1,hu2⟩ := mem_Ioc.mp hu
  have rem : Y ≤ 4*(Y/4) + 3 := by omega
  have rem' : (Y:ℝ) ≤ 4*((Y/4:ℕ):ℝ) + 3 := by exact_mod_cast rem
  have hsz : 2*u ≤ Y := by omega
  have hsz' : 2*(u:ℝ) ≤ Y := by exact_mod_cast hsz
  have h' : 64 ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le (by linarith only [hy])
  have ht : 64 * (p:ℝ) ≤ Y :=
    (mul_le_mul h' hp (by positivity) (by positivity)).trans
      (le_of_eq (Real.mul_self_sqrt (by positivity)))
  exact ⟨by linarith only [rem',hy,ht], hu1.le, by linarith only [rem',hy,hsz'],
    by linarith only [hsz',hy]⟩

private lemma real_bounds {Y p : ℝ} (hy : 1 ≤ Y) (hp : 1 ≤ p)
    (hpr : Y^(1/3:ℝ) ≤ p) :
    Real.sqrt Y / p ≤ Y^(1/3:ℝ) ∧ Real.sqrt (Y/p) ≤ Y^(1/3:ℝ) := by
  have hy0 : 0 < Y := by linarith only [hy]
  have hp0 : 0 < p := by linarith only [hp]
  have h : Real.sqrt (Y/p) ≤ Y^(1/3:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, (div_le_iff₀ hp0).mpr ?_⟩
    calc
      Y = (Y^(1/3:ℝ))^2 * Y^(1/3:ℝ) := by
        rw [sq, ← Real.rpow_add hy0, ← Real.rpow_add hy0,
          show (1/3:ℝ)+1/3+1/3 = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpr (sq_nonneg _)
  refine ⟨?_,h⟩
  apply le_trans _ h
  rw [Real.sqrt_div hy0.le]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    (Real.sqrt_le_iff.mpr ⟨hp0.le,le_self_pow₀ hp (by decide)⟩)

private lemma numeric {Y p B T r : ℝ} (hy : 1 ≤ Y) (hp : 1 ≤ p)
    (hpr : Y^(1/3:ℝ) ≤ p) (hB : 0 < B) (ht : 1 ≤ T) (hr : r ≤ 2*T) :
    r * (2*B*T^3 * Real.sqrt Y + 2) / p + 2*B*T^3 * Real.sqrt (Y/p) ≤
      (6*B+4) * Y^(1/3:ℝ) * T^4 := by
  obtain ⟨h1,h2⟩ := real_bounds hy hp hpr
  have hp0 : 0 < p := by linarith only [hp]
  have hy0 : 0 < Y := by linarith only [hy]
  have ht0 : 0 < T := by linarith only [ht]
  have h3 : 1/p ≤ Y^(1/3:ℝ) := by
    refine (div_le_self zero_le_one hp).trans ?_
    exact Real.one_le_rpow hy (by norm_num)
  have h4 : T ≤ T^4 := le_self_pow₀ ht (by decide)
  have h5 : T^3 ≤ T^4 := pow_le_pow_right₀ ht (by decide)
  calc
    _ ≤ (2*T) * (2*B*T^3 * Real.sqrt Y + 2) / p + 2*B*T^3 * Real.sqrt (Y/p) := by
      gcongr
    _ = 4*B*T^4 * (Real.sqrt Y/p) + 4*T*(1/p) + 2*B*T^3 * Real.sqrt (Y/p) := by ring
    _ ≤ 4*B*T^4 * Y^(1/3:ℝ) + 4*T^4*Y^(1/3:ℝ) + 2*B*T^4 * Y^(1/3:ℝ) := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul (by gcongr) h3 (by positivity) (by positivity)))
        (mul_le_mul (by gcongr) h2 (by positivity) (by positivity))
    _ = _ := by ring

private lemma prime_window {Y p l u : ℕ} {B : ℝ}
    (hb : BasicBound Y B) (hB : 0 < B) (hL : 1 ≤ L Y) (hy : 1 ≤ (Y:ℝ))
    (hp : p.Prime) (hp1 : (Y:ℝ)^(1/3:ℝ) ≤ p)
    (hl : 2*(p:ℝ) ≤ l) (hu : l ≤ u) (hu4 : (u:ℝ) ≤ 4*l) (huy : (u:ℝ) ≤ Y)
    (χ : DirichletCharacter ℂ q) (hq : q < p) :
    ‖(∑ x ∈ (Finset.Ioc l u).filter Nat.Prime,
        χ (x : ZMod q) * (ratio p x : ℂ)) / (p:ℂ) -
      (∑ y ∈ (Finset.Ioc (l/p) (u/p)).filter Nat.Prime,
        χ (p : ZMod q) * χ (y : ZMod q))‖ ≤
        (6*B+4) * (Y:ℝ)^(1/3:ℝ) * L Y ^ 4 := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hl' : 2 ≤ (l:ℝ) := by linarith only [hp',hl]
  have hu' : (l:ℝ) ≤ u := Nat.cast_le.mpr hu
  have hq' : (q:ℝ) ≤ Y := by
    have hqp : (q:ℝ) ≤ p := Nat.cast_le.mpr hq.le
    linarith only [hqp,hl,hu',huy,hp']
  have hL0 : 0 ≤ L Y := zero_le_one.trans hL
  rw [cancel χ hp hq hl' hu]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_mul, show ‖(p:ℂ)‖ = (p:ℝ) by simp]
  refine le_trans ?_ (numeric hy hp' hp1 hB hL (ratio_ub hp' hl (hu'.trans huy)))
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ hp0.le
    refine weighted χ hp' hl hu ?_
    intro k hk hk'
    have hku : (k:ℝ) ≤ u := Nat.cast_le.mpr hk'
    exact err_wide hb hB hL χ hq' hl' (Nat.cast_le.mpr hk)
      (hku.trans hu4) (hku.trans huy) le_rfl
  · apply (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
    rw [one_mul]
    exact err_wide hb hB hL χ hq' ((le_div_iff₀ hp0).mpr hl)
      (div_le_div_of_nonneg_right hu' hp0.le)
      (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hu4 hp0.le)
      (div_le_div_of_nonneg_right huy hp0.le) (div_le_self (by positivity) hp')

end Rect

theorem rect_prime (hg : Grh) (b : ℝ) (hb : exponent b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop, ∀ p ∈ band Y b, ∀ u ∈ box Y,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q < p →
      ‖(∑ x ∈ (Finset.Ioc (Y/4) u).filter Nat.Prime,
          χ (x : ZMod q) * (ratio p x : ℂ)) / (p:ℂ) -
        (∑ y ∈ (Finset.Ioc ((Y/4)/p) (u/p)).filter Nat.Prime,
          χ (p : ZMod q) * χ (y : ZMod q))‖ ≤
        C * (Y:ℝ)^(1/3:ℝ) * L Y ^ 4 := by
  obtain ⟨B,hB,hbound⟩ := Rect.basic_bound hg
  refine ⟨6*B+4, by positivity, ?_⟩
  filter_upwards [hbound,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4096:ℝ))]
    with Y hY hy
  intro p hp u hu q _ χ hq
  obtain ⟨hp',hp1,hp2⟩ := Rect.prime_range hb hy hp
  obtain ⟨hl,hu1,hu2,hu3⟩ := Rect.floor_box hy hu hp2
  exact Rect.prime_window hY hB (Rect.log_large (by linarith only [hy]))
    (by linarith only [hy]) hp' hp1 hl hu1 hu2 hu3 χ hq

end FB11
end
