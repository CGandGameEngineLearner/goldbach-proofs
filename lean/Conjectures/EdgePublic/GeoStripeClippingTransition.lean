import Mathlib
noncomputable section
open MeasureTheory
namespace Stripe31

def L (k : ℝ) := 2*Real.pi/k

def f (A k x : ℝ) := A * Real.cos (k*x)

def clip (A k m x : ℝ) := max (-m) (min m (f A k x))

def vals (k : ℝ) (z : ℝ → ℝ) := {r : ℝ | ∃ (n : ℕ) (x : ℕ → ℝ),
 x 0 = 0 ∧ x n = L k ∧ (∀ i < n, x i ≤ x (i+1)) ∧
 r = ∑ i ∈ Finset.range n, |z (x (i+1))-z (x i)|}

def pos (A k m x : ℝ) := max 0 (f A k x - m)

def neg (A k m x : ℝ) := max 0 (-f A k x - m)

def mass (A k m : ℝ) := ∫ x in (0:ℝ)..L k, pos A k m x

end Stripe31
end



noncomputable section
open MeasureTheory
namespace Stripe31

theorem pick (c A k σ t : ℝ) (hc : 0 < c) (ha : 0 < A) (hk : 0 < k) (hs : 0 < σ)
    (ht : 0 < t) (h0 : mass A k 0 = 2*A/k) :
    ∃ m : ℝ, 0 ≤ m ∧ m < A ∧ (m = 0 ↔ t ≤ σ*k/(2*c*A)) ∧
      (0 < m → mass A k m = σ/(c*t)) ∧ mass A k m ≤ σ/(c*t) := by
  have he : t ≤ σ*k/(2*c*A) ↔ mass A k 0 ≤ σ/(c*t) := by
    rw [h0,le_div_iff₀ (by positivity),div_le_div_iff₀ hk (by positivity)]
    constructor <;> intro h <;> linarith only [h]
  by_cases h : t ≤ σ*k/(2*c*A)
  · exact ⟨0, le_rfl,ha,iff_of_true rfl h,fun h' => (lt_irrefl _ h').elim,he.mp h⟩
  have hsmall : σ/(c*t) < mass A k 0 := lt_of_not_ge (mt he.mpr h)
  have hend : mass A k A = 0 := by
    have hz : pos A k A = fun _ => 0 := by
      funext x
      apply max_eq_left
      exact sub_nonpos.mpr (mul_le_of_le_one_right ha.le (Real.cos_le_one _))
    simp [mass,hz]
  have hl : mass A k A < σ/(c*t) := by rw [hend]; positivity
  have hct : Continuous (mass A k) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := pos A k) (by unfold Function.uncurry pos f; fun_prop) 0 (L k)
  obtain ⟨m,⟨hm,hm'⟩,hmass⟩ := intermediate_value_Icc' ha.le hct.continuousOn
    (show σ/(c*t) ∈ Set.Icc (mass A k A) (mass A k 0) from ⟨hl.le,hsmall.le⟩)
  have hn : m ≠ 0 := fun e => by subst m; exact hsmall.ne hmass.symm
  have hn' : m ≠ A := fun e => by subst m; exact hl.ne hmass
  exact ⟨m,hm,lt_of_le_of_ne hm' hn',iff_of_false hn h,fun _ => hmass,hmass.le⟩

theorem energy (c σ t m I U V Q a b s : ℝ)
    (hc : 0 < c) (hs : 0 < σ) (ht : 0 < t) (hm : 0 ≤ m)
    (he : 0 < m → I = σ/(c*t)) (hi : I ≤ σ/(c*t)) (hab : a ≤ b)
    (hk : U + Q + (4*m-2*(b-a))*I ≤ V) (hv : 2*(b-a) ≤ s) :
    c*U + σ/t*(4*m) + c*Q ≤ c*V + σ/t*s := by
  have hcost : c*I ≤ σ/t := by
    rw [le_div_iff₀ ht]
    linarith only [(le_div_iff₀ (mul_pos hc ht)).mp hi]
  have heq : c*I*m = (σ/t)*m := by
    rcases hm.eq_or_lt with h|h
    · rw [← h, mul_zero, mul_zero]
    rw [he h]
    field_simp
  linarith only [mul_le_mul_of_nonneg_left hk hc.le,heq,
    mul_le_mul_of_nonneg_left hv (div_pos hs ht).le,
    mul_le_mul_of_nonneg_right hcost (sub_nonneg.mpr hab)]

end Stripe31
end



noncomputable section
open MeasureTheory
open scoped Real
namespace Stripe31

theorem mass_neg (A k m : ℝ) (hk : 0 < k) :
    (∫ x in (0 : ℝ)..L k, neg A k m x) = mass A k m := by
  have hper : Function.Periodic (pos A k m) (L k) := by
    intro x
    unfold pos f L
    rw [mul_add, mul_div_cancel₀ _ hk.ne', Real.cos_add_two_pi]
  have hshift : neg A k m = fun x => pos A k m (x + π / k) := by
    funext x
    unfold neg pos f
    rw [mul_add, mul_div_cancel₀ _ hk.ne', Real.cos_add_pi, mul_neg]
  rw [hshift, intervalIntegral.integral_comp_add_right, zero_add, add_comm (L k),
    hper.intervalIntegral_add_eq _ 0, zero_add]
  rfl

theorem mass_zero (A k : ℝ) (ha : 0 < A) (hk : 0 < k) :
    mass A k 0 = 2 * A / k := by
  let g := fun x : ℝ => max 0 (A * Real.cos x)
  have hper : Function.Periodic g (2 * π) := by
    intro x
    unfold g
    rw [Real.cos_add_two_pi]
  have hc : Continuous g := by unfold g; fun_prop
  have h₁ : (∫ x in -(π / 2)..π / 2, g x) = 2 * A := by
    calc
      _ = ∫ x in -(π / 2)..π / 2, A * Real.cos x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2)] at hx
        exact max_eq_right (mul_nonneg ha.le (Real.cos_nonneg_of_mem_Icc hx))
      _ = 2 * A := by
        rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_neg, Real.sin_pi_div_two]
        ring
  have h₂ : (∫ x in π / 2..π + π / 2, g x) = 0 := by
    calc
      _ = ∫ _x in π / 2..π + π / 2, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : π / 2 ≤ π + π / 2)] at hx
        exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha.le
          (Real.cos_nonpos_of_pi_div_two_le_of_le hx.1 hx.2))
      _ = 0 := by simp
  have h₃ : (∫ x in (0 : ℝ)..2 * π, g x) = 2 * A := by
    have he := hper.intervalIntegral_add_eq 0 (-(π / 2))
    rw [zero_add, show -(π / 2) + 2 * π = π + π / 2 by ring] at he
    rw [he, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ (π / 2)) (hc.intervalIntegrable _ _), h₁, h₂, add_zero]
  unfold mass pos f
  simp only [sub_zero]
  change (∫ x in (0 : ℝ)..L k, g (k * x)) = _
  rw [intervalIntegral.integral_comp_mul_left g hk.ne', mul_zero, L, mul_div_cancel₀ _ hk.ne',
    h₃, smul_eq_mul, div_eq_mul_inv, mul_comm]

end Stripe31
end


namespace Stripe31

theorem var_three (k : ℝ) (z : ℝ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L k) :
    |z a - z 0| + |z b - z a| + |z (L k) - z b| ∈ vals k z := by
  let x : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 1 then a else if i = 2 then b else L k
  refine ⟨3, x, rfl, rfl, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact ha
    · exact hab
    · exact hb
  · simp [Finset.sum_range_succ, x]

theorem var_ge (k : ℝ) (hk : 0 < k) (z : ℝ → ℝ) (he : z 0 = z (L k))
    (hb : BddAbove (vals k z)) (u v : ℝ)
    (hu : u ∈ Set.Icc 0 (L k)) (hv : v ∈ Set.Icc 0 (L k)) :
    2*(z u-z v) ≤ sSup (vals k z) := by
  have lower (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb' : b ≤ L k) :
      2 * |z a - z b| ≤ sSup (vals k z) := by
    apply le_trans _ (le_csSup hb (var_three k z a b ha hab hb'))
    rw [← he, abs_sub_comm (z b) (z a)]
    linarith [abs_sub_le (z a) (z 0) (z b)]
  have hl : 0 ≤ L k := by unfold L; positivity
  have h := (show 2*(z u-z v) ≤ 2*|z u-z v| from
    mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  apply h.trans
  rcases le_total u v with huv | hvu
  · exact lower u v hu.1 huv hv.2
  · rw [abs_sub_comm]
    exact lower v u hv.1 hvu hu.2

theorem var_clip_bound (A k m : ℝ) (ha : 0 < A) (hk : 0 < k) (hm : 0 ≤ m) :
    ∀ r ∈ vals k (clip A k m), r ≤ 4*m := by
  let g := clip A k m
  let V : ℝ → ℝ := fun x => if k*x ≤ Real.pi then m-g x else 3*m+g x
  have gl (x) : -m ≤ g x := le_max_left _ _
  have gu (x) : g x ≤ m := max_le (by linarith) (min_le_left _ _)
  have cm (x y : ℝ) (h : Real.cos (k*x) ≤ Real.cos (k*y)) : g x ≤ g y :=
    max_le_max le_rfl (min_le_min le_rfl (mul_le_mul_of_nonneg_left h ha.le))
  have inc (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L k) :
      |g y - g x| ≤ V y - V x := by
    have hxy' := mul_le_mul_of_nonneg_left hxy hk.le
    by_cases h : k*y ≤ Real.pi
    · have hanti := cm y x (Real.cos_le_cos_of_nonneg_of_le_pi
        (mul_nonneg hk.le hx) h hxy')
      simp only [V, ite_eq_left h, ite_eq_left (hxy'.trans h), abs_of_nonpos (sub_nonpos.mpr hanti)]
      linarith
    · by_cases h' : k*x ≤ Real.pi
      · simp only [V, ite_eq_right h, ite_eq_left h', abs_le]
        constructor <;> linarith [gl x, gl y]
      · have hyr : k*y ≤ 2*Real.pi := by
          rw [mul_comm]
          exact (le_div_iff₀ hk).mp hy
        have hc := Real.cos_le_cos_of_nonneg_of_le_pi (x := k*x - Real.pi)
          (y := k*y - Real.pi) (by linarith) (by linarith) (by linarith)
        rw [Real.cos_sub_pi, Real.cos_sub_pi, neg_le_neg_iff] at hc
        have hmono := cm x y hc
        simp only [V, ite_eq_right h, ite_eq_right h', abs_of_nonneg (sub_nonneg.mpr hmono)]
        linarith
  rintro r ⟨n, x, h0, hn, hx, rfl⟩
  have mono : MonotoneOn x (Set.Iic n) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro i _ _ hi
    exact hx i hi
  calc
    _ ≤ ∑ i ∈ Finset.range n, (V (x (i+1)) - V (x i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have ilt := Finset.mem_range.mp hi
      refine inc _ _ ?_ (hx i ilt) ?_
      · rw [← h0]
        exact mono (Nat.zero_le n) ilt.le (Nat.zero_le i)
      · rw [← hn]
        exact mono ilt (Nat.le_refl n) ilt
    _ = V (L k) - V 0 := by rw [Finset.sum_range_sub (fun i => V (x i)), hn, h0]
    _ ≤ 4*m := by
      unfold V
      split_ifs <;> linarith [gl (L k), gu (L k), gl 0, gu 0]

theorem var_clip (A k m : ℝ) (ha : 0 < A) (hk : 0 < k) (hm : 0 ≤ m) :
    sSup (vals k (clip A k m)) ≤ 4*m := by
  have hl : 0 ≤ L k := by unfold L; positivity
  exact csSup_le ⟨_, var_three k _ 0 0 le_rfl le_rfl hl⟩ (var_clip_bound A k m ha hk hm)

end Stripe31


noncomputable section
open MeasureTheory
namespace Stripe31

private theorem clip_step (u v a b m : ℝ) (hm : 0 ≤ m) (ha : a ≤ v) (hb : v ≤ b) :
    (max (-m) (min m u)-u)^2 + (v-max (-m) (min m u))^2 +
      (2*(m-b)*max 0 (u-m) + 2*(a+m)*max 0 (-u-m)) ≤ (v-u)^2 := by
  rcases le_total m u with h|h
  · rw [min_eq_left h, max_eq_right (by linarith : -m ≤ m),
      max_eq_right (sub_nonneg.mpr h), max_eq_left (by linarith : -u-m ≤ 0)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]
  rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h)]
  rcases le_total u (-m) with hu|hu
  · have ht : 0 ≤ -u-m := by linarith
    rw [max_eq_left hu, max_eq_right ht]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) ht]
  rw [max_eq_right hu, max_eq_left (by linarith : -u-m ≤ 0)]
  simp

theorem basic (A k m : ℝ) (hk : 0 < k) (hm : 0 ≤ m) (z : ℝ → ℝ) (hz : Continuous z)
    (a b : ℝ) (hb : ∀ x ∈ Set.Icc 0 (L k), a ≤ z x ∧ z x ≤ b)
    (hs : (∫ x in (0:ℝ)..L k, neg A k m x) = mass A k m) :
    (∫ x in (0:ℝ)..L k, (clip A k m x-f A k x)^2) +
      (∫ x in (0:ℝ)..L k, (z x-clip A k m x)^2) +
      (4*m-2*(b-a))*mass A k m ≤ (∫ x in (0:ℝ)..L k, (z x-f A k x)^2) := by
  have hl : 0 ≤ L k := by unfold L; positivity
  have hf : Continuous (f A k) := by unfold f; fun_prop
  have hc : Continuous (clip A k m) := by unfold clip; fun_prop
  have hp : Continuous (pos A k m) := by unfold pos; fun_prop
  have hn : Continuous (neg A k m) := by unfold neg; fun_prop
  have hd := ((hc.sub hf).pow 2).intervalIntegrable (μ := volume) 0 (L k)
  have he := ((hz.sub hc).pow 2).intervalIntegrable (μ := volume) 0 (L k)
  have hi := ((hz.sub hf).pow 2).intervalIntegrable (μ := volume) 0 (L k)
  have hp' := (hp.intervalIntegrable (μ := volume) 0 (L k)).const_mul (2*(m-b))
  have hn' := (hn.intervalIntegrable (μ := volume) 0 (L k)).const_mul (2*(a+m))
  have hmain := intervalIntegral.integral_mono_on hl ((hd.add he).add (hp'.add hn')) hi
    (fun x hx => clip_step (f A k x) (z x) a b m hm (hb x hx).1 (hb x hx).2)
  rw [intervalIntegral.integral_add (hd.add he) (hp'.add hn'), intervalIntegral.integral_add hd he,
    intervalIntegral.integral_add hp' hn', intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hs] at hmain
  rw [show 4*m-2*(b-a) = 2*(m-b)+2*(a+m) by ring, add_mul]
  exact hmain

theorem eq_clip (A k m : ℝ) (hk : 0 < k) (z : ℝ → ℝ) (hz : Continuous z)
    (h : (∫ x in (0:ℝ)..L k, (z x-clip A k m x)^2) ≤ 0) :
    ∀ x ∈ Set.Icc 0 (L k), z x = clip A k m x := by
  have hl : 0 < L k := by unfold L; positivity
  have hc : Continuous (clip A k m) := by unfold clip f; fun_prop
  intro x hx
  by_contra hn
  exact h.not_gt (intervalIntegral.integral_pos hl ((hz.sub hc).pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ⟨x, hx, sq_pos_of_ne_zero (sub_ne_zero.mpr hn)⟩)

end Stripe31
end



theorem Conjectures.EdgePublic.GeoStripeClippingTransition : (by
  classical
  exact (∀ c A k σ t : ℝ, 0 < c → 0 < A → 0 < k → 0 < σ → 0 < t →
let L := 2*Real.pi/k
let f := fun x => A*Real.cos (k*x)
let vals := fun z : ℝ → ℝ => {r : ℝ | ∃ (n : ℕ) (x : ℕ → ℝ),
 x 0 = 0 ∧ x n = L ∧ (∀ i < n, x i ≤ x (i+1)) ∧
 r = ∑ i ∈ Finset.range n, |z (x (i+1))-z (x i)|}
let E := fun z => c*(∫ x in (0:ℝ)..L, (z x-f x)^2)+σ/t*sSup (vals z)
∃ m : ℝ, 0 ≤ m ∧ m < A ∧ (m = 0 ↔ t ≤ σ*k/(2*c*A)) ∧
 (0 < m → (∫ x in (0:ℝ)..L, max 0 (f x-m)) = σ/(c*t)) ∧
 let g := fun x => max (-m) (min m (f x))
 ∀ z : ℝ → ℝ, Continuous z → z 0 = z L → BddAbove (vals z) →
 E g ≤ E z ∧ (E g = E z → ∀ x ∈ Set.Icc 0 L, z x = g x))) := by
  intro c A k σ t hc ha hk hs ht L₀ f₀ vals₀ E
  obtain ⟨m,hm,hm',hzero,hmass,hi⟩ := Stripe31.pick c A k σ t hc ha hk hs ht
    (Stripe31.mass_zero A k ha hk)
  refine ⟨m,hm,hm',hzero,hmass,?_⟩
  intro g z hz he hv
  have hL : 0 < Stripe31.L k := by unfold Stripe31.L; positivity
  have hne := Set.nonempty_Icc.mpr hL.le
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn hne hz.continuousOn
  obtain ⟨v,hv',hmin⟩ := isCompact_Icc.exists_isMinOn hne hz.continuousOn
  have h1 := Stripe31.var_ge k hk z he hv u v hu hv'
  have h2 := Stripe31.basic A k m hk hm z hz (z v) (z u)
    (fun _ hx => ⟨hmin hx,hmax hx⟩) (Stripe31.mass_neg A k m hk)
  have h3 := Stripe31.energy c σ t m _ _ _ _ _ _ _ hc hs ht hm hmass hi
    (hmin hu) h2 h1
  let Q := ∫ x in (0:ℝ)..Stripe31.L k, (z x-Stripe31.clip A k m x)^2
  have hn : 0 ≤ Q := intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
  have hb : E g + c*Q ≤ E z := by
    refine le_trans ?_ h3
    exact add_le_add_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (Stripe31.var_clip A k m ha hk hm) (div_pos hs ht).le) _) _
  refine ⟨le_trans (le_add_of_nonneg_right (mul_nonneg hc.le hn)) hb,?_⟩
  intro h
  apply Stripe31.eq_clip A k m hk z hz
  change Q ≤ 0
  exact nonpos_of_mul_nonpos_right (by linarith only [h,hb] : c*Q ≤ 0) hc
