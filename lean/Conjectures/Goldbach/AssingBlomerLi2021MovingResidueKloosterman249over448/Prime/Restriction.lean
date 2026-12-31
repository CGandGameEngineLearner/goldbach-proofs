import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.MovingSpec
-- SPDX-License-Identifier: Apache-2.0

/-! ### MaskCost -/

/-! Bounding a sparse coefficient error, including the exact coincidence of product and residue. -/

noncomputable section
namespace Bfi47

open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical FourierTransform SchwartzMap ContDiff


namespace Mask
open Finset

structure Budget (X : ℕ) (a : ℤ) (T : ℝ) : Prop where
  x : 1 ≤ X
  nz : a ≠ 0
  small : 2 ≤ T
  tau : ∀ n ≤ X + a.natAbs, (n.divisors.card:ℝ) ≤ T
  harm : (1+Real.log X)^2 ≤ T
  cap : T^10 ≤ (X:ℝ)^((1:ℝ)/4)

variable {X : ℕ} {a : ℤ} {T Y : ℝ} {S : Finset ℕ} {F : ℕ → ℂ}

lemma total (b : Budget X a T) (_hy : 0 ≤ Y)
    (hs : ((Icc 1 X).filter (fun n => F n ≠ 0)).card ≤ T*Y)
    (hf : ∀ n ∈ Icc 1 X, ‖F n‖ ≤ T^5) :
    ∑ n ∈ Icc 1 X, ‖F n‖ ≤ T^6 * Y := by
  have ht : 0 ≤ T := by linarith only [b.small]
  let R := (Icc 1 X).filter (fun n => F n ≠ 0)
  have he : ∑ n ∈ R, ‖F n‖ = ∑ n ∈ Icc 1 X, ‖F n‖ :=
    sum_subset (filter_subset ..) (fun n hn h => by
      rw [show F n = 0 from Classical.byContradiction (fun hh => h (mem_filter.mpr ⟨hn,hh⟩)), norm_zero])
  rw [←he]
  refine (sum_le_sum (s:=R) (fun n hn => hf n (mem_filter.mp hn).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ T^5)).trans_eq (by ring)

lemma progression (b : Budget X a T) (hy : 0 ≤ Y) (hs : S ⊆ Icc 1 X)
    (hc : (S.card:ℝ) ≤ 2*Y) (htot : ∑ n ∈ Icc 1 X, ‖F n‖ ≤ T^6*Y)
    (hf : ∀ n ∈ Icc 1 X, ‖F n‖ ≤ T^5) :
    ∑ d ∈ S, ‖∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (d:ℤ) ∣ (n:ℤ)-a), F n‖ ≤
      T * (T^6 * Y) + 2*Y*T^5 := by
  have ht : 0 ≤ T := by linarith only [b.small]
  refine (sum_le_sum fun d _ => norm_sum_le _ _).trans ?_
  simp_rw [sum_filter]
  rw [sum_comm]
  refine le_trans (b := ∑ n ∈ Icc 1 X, (T * ‖F n‖ + if n = a.natAbs then 2*Y*T^5 else 0)) ?_ ?_
  · refine sum_le_sum fun n hn => ?_
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    by_cases he : (n:ℤ) = a
    · have hu : n = a.natAbs := by rw [←he,Int.natAbs_natCast]
      rw [ite_eq_left hu]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      exact mul_le_mul ((Nat.cast_le.mpr (card_filter_le ..)).trans hc) (hf n hn) (norm_nonneg _) (by positivity)
    let N := ((n:ℤ)-a).natAbs
    have hN : N ≤ X+a.natAbs := by have := (mem_Icc.mp hn).2; unfold N; omega
    have hd : S.filter (fun d : ℕ => (d:ℤ) ∣ (n:ℤ)-a) ⊆ N.divisors := by
      intro d hh
      exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (mem_filter.mp hh).2,
        fun h => he (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h))⟩
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card hd)).trans (b.tau N hN)) (norm_nonneg _)) (by positivity)
  rw [sum_add_distrib, ←mul_sum, sum_ite_eq']
  exact add_le_add (mul_le_mul_of_nonneg_left htot ht) (by split_ifs <;> first | exact le_rfl | positivity)

lemma centered (b : Budget X a T) (hy : 0 ≤ Y) (hs : S ⊆ Icc 1 X)
    (hc : (S.card:ℝ) ≤ 2*Y) (hsupp : (((Icc 1 X).filter fun n => F n ≠ 0).card:ℝ) ≤ T*Y)
    (hf : ∀ n ∈ Icc 1 X, ‖F n‖ ≤ T^5) {w : ℕ → ℂ} (hw : ∀ d ∈ S, ‖w d‖ ≤ 1) :
    ‖∑ d ∈ S, w d * centeredErrZ a X d F‖ ≤ 4*T^7 * Y := by
  have ht : 0 ≤ T := by linarith only [b.small]
  have htot := total b hy hsupp hf
  have hmain : ∑ d ∈ S, ‖(∑ n ∈ (Icc 1 X).filter fun n => Nat.Coprime n d, F n) / (d.totient:ℂ)‖ ≤
      T^6*Y * T := by
    have hsum : ∑ d ∈ S, 1/(d.totient:ℝ) ≤ T :=
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
        ((sum_inv_totient_le b.x).trans b.harm)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ T^6*Y))
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [norm_div,Complex.norm_natCast,mul_one_div]
    exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => norm_nonneg _)).trans htot)) (by positivity)
  have hp := progression b hy hs hc htot hf
  refine (norm_sum_le _ _).trans (le_trans ?_ (le_trans (add_le_add hp hmain) ?_))
  · rw [←sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw d hd)).trans (norm_sub_le _ _)
  have ht' : T^5 ≤ T^7 := pow_le_pow_right₀ (by linarith only [b.small]) (by decide)
  linarith only [mul_le_mul_of_nonneg_left ht' hy]

end Mask
end Bfi47
end

/-! ### MaskCoeff -/

/-! Remove the right factors dividing the shift and count the omitted coefficients. -/

noncomputable section
namespace Bfi47

open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical FourierTransform SchwartzMap ContDiff


namespace Mask

variable {X : ℕ} {a : ℤ} {T Y : ℝ} {α β : ℕ → ℂ} {K K' : ℕ}

def extra (a : ℤ) (β : ℕ → ℂ) (k : ℕ) : ℂ := if k ∣ a.natAbs then β k else 0
def avoid (a : ℤ) (β : ℕ → ℂ) (k : ℕ) : ℂ := if k ∣ a.natAbs then 0 else β k

lemma avoid_zero {k : ℕ} (h : β k = 0) : avoid a β k = 0 := by simp [avoid, h]
lemma avoid_le (a : ℤ) (β : ℕ → ℂ) (k : ℕ) : ‖avoid a β k‖ ≤ ‖β k‖ := by
  unfold avoid; split <;> simp
lemma extra_le (a : ℤ) (β : ℕ → ℂ) (k : ℕ) : ‖extra a β k‖ ≤ ‖β k‖ := by
  unfold extra; split <;> simp

lemma decomp (a : ℤ) (α β : ℕ → ℂ) :
    dirConv α β = fun n => dirConv α (avoid a β) n + dirConv α (extra a β) n := by
  funext n
  unfold dirConv
  rw [←sum_add_distrib]
  exact sum_congr rfl fun p _ => by by_cases h : p.2 ∣ a.natAbs <;> simp [extra,avoid,h]

lemma norm_bound (b : Budget X a T) (hα : ∀ m, ‖α m‖ ≤ (m.divisors.card:ℝ)^2)
    (hβ : ∀ k, ‖β k‖ ≤ (k.divisors.card:ℝ)^2) (n : ℕ) (hn : n ∈ Icc 1 X) :
    ‖dirConv α (extra a β) n‖ ≤ T^5 := by
  have h := norm_dirConv_le_mul_divisors (Cf:=1) (Cg:=1) (pf:=2) (pg:=2) (f:=α)
    (g:=extra a β) zero_le_one zero_le_one
    (by simpa using hα) (fun k => by rw [one_mul]; exact (extra_le ..).trans (hβ _)) n
  rw [one_mul, one_mul] at h
  exact h.trans (pow_le_pow_left₀ (by positivity) (b.tau n ((mem_Icc.mp hn).2.trans (by omega))) 5)

lemma support (b : Budget X a T) (hy : 0 ≤ Y) (hKY : (X:ℝ) ≤ Y*K)
    (hβ : ∀ k, k ∉ Icc K K' → β k = 0) (α : ℕ → ℂ) :
    (((Icc 1 X).filter fun n => dirConv α (extra a β) n ≠ 0).card:ℝ) ≤ T*Y := by
  let R := a.natAbs.divisors ×ˢ Icc 1 ⌊Y⌋₊
  have hr : (Icc 1 X).filter (fun n => dirConv α (extra a β) n ≠ 0) ⊆
      R.image (fun p => p.2*p.1) := by
    intro n hn
    obtain ⟨hn,hne⟩ := mem_filter.mp hn
    unfold dirConv at hne
    obtain ⟨p,hp,hnz⟩ := exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨he,h0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hd : p.2 ∣ a.natAbs := by
      by_contra h
      simp [extra,h] at hnz
    have hkm : p.2 ∈ Icc K K' := by
      by_contra h
      simp [extra,hβ _ h] at hnz
    have hpos : 0 < p.1 ∧ 0 < p.2 := by
      have hmul : p.1 * p.2 ≠ 0 := he.symm ▸ h0
      exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hmul),Nat.pos_of_ne_zero (right_ne_zero_of_mul hmul)⟩
    have hu : (p.1:ℝ) ≤ Y := by
      apply le_of_mul_le_mul_right _ (by exact_mod_cast hpos.2 : (0:ℝ)<p.2)
      have he' : (p.1:ℝ)*p.2 = n := by exact_mod_cast he
      rw [he']
      exact (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (hKY.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp hkm).1) hy))
    exact mem_image.mpr ⟨(p.2,p.1), mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨hd, Int.natAbs_ne_zero.mpr b.nz⟩, mem_Icc.mpr ⟨hpos.1,Nat.le_floor hu⟩⟩, he⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card hr).trans card_image_le)) ?_
  unfold R
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
  exact mul_le_mul (b.tau a.natAbs (by omega)) (Nat.floor_le hy) (by positivity)
    (by linarith only [b.small])

end Mask

end Bfi47
end

/-! ### MaskBound -/

/-! The cost of the omitted terms in any odd slice of a well-factorable sum. -/

noncomputable section
namespace Bfi47

open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical FourierTransform SchwartzMap ContDiff


namespace Mask

variable {X K K' : ℕ} {a : ℤ} {T x L Q : ℝ} {α β : ℕ → ℂ}

lemma cost (b : Budget X a T) (hx : (X:ℝ) ≤ x) (hl : 0 < L) (hlt : L ≤ T) :
    4*T^7*(X:ℝ)^((3:ℝ)/4) ≤ x/L := by
  have ht : 0 ≤ T := by linarith only [b.small]
  have hp : 0 < (X:ℝ) := by exact_mod_cast b.x
  rw [le_div_iff₀ hl]
  calc
    _ ≤ T^2*T^7*(X:ℝ)^((3:ℝ)/4)*T := by
      have h : 4 ≤ T^2 := by nlinarith only [b.small]
      gcongr
    _ = T^10*(X:ℝ)^((3:ℝ)/4) := by ring
    _ ≤ (X:ℝ)^((1:ℝ)/4)*(X:ℝ)^((3:ℝ)/4) := mul_le_mul_of_nonneg_right b.cap (by positivity)
    _ = X := by rw [←Real.rpow_add hp,show (1:ℝ)/4+3/4=1 by norm_num,Real.rpow_one]
    _ ≤ x := hx

lemma bound (b : Budget X a T) (hx : (X:ℝ) ≤ x) (hl : 0 < L) (hlt : L ≤ T)
    (hK : (X:ℝ)^((1:ℝ)/4) ≤ (K:ℝ)) (hsβ : ∀ k, k ∉ Icc K K' → β k = 0)
    (hα : ∀ m, ‖α m‖ ≤ (m.divisors.card:ℝ)^2)
    (hβ : ∀ k, ‖β k‖ ≤ (k.divisors.card:ℝ)^2)
    {w : ℕ → ℝ} (hw : IsWf Q w) (hQ : 0 ≤ Q) (hQx : Q ≤ x) (hX : X = ⌊x⌋₊)
    (hQ' : Q ≤ 2*(X:ℝ)^((3:ℝ)/4)) {v : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Icc 1 ⌊Q / ((2^v : ℕ):ℝ)⌋₊) :
    ‖∑ d ∈ S, (w (2^v*d) : ℂ) * centeredErrZ a X d (dirConv α (extra a β))‖ ≤ x/L := by
  let Y := (X:ℝ)^((3:ℝ)/4)
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hp : 0 < (X:ℝ) := by exact_mod_cast b.x
  have hKY : (X:ℝ) ≤ Y*K := by
    calc
      _ = Y*(X:ℝ)^((1:ℝ)/4) := by
        unfold Y; rw [←Real.rpow_add hp,show (3:ℝ)/4+1/4=1 by norm_num,Real.rpow_one]
      _ ≤ Y*K := mul_le_mul_of_nonneg_left hK hy
  have hv : (1:ℝ) ≤ ((2^v : ℕ):ℝ) := by exact_mod_cast (by positivity : 0 < (2^v:ℕ))
  have hv' : (0:ℝ) < ((2^v : ℕ):ℝ) := by positivity
  have hq := div_le_self hQ hv
  have hq' := Nat.floor_le (div_nonneg hQ hv'.le)
  have hs' : S ⊆ Icc 1 X := hs.trans (Icc_subset_Icc le_rfl
    (by rw [hX]; exact Nat.floor_mono (hq.trans hQx)))
  have hc : (S.card:ℝ) ≤ 2*Y := by
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact hq'.trans (hq.trans hQ')
  refine le_trans (centered b hy hs' hc (support b hy hKY hsβ α) (norm_bound b hα hβ)
    (w:=fun d => (w (2^v*d) : ℂ)) ?_) (cost b hx hl hlt)
  intro d hd
  have hd' := mem_Icc.mp (hs hd)
  have hu : ((2^v*d:ℕ):ℝ) ≤ Q := by
    rw [Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ hv').mp ((Nat.cast_le.mpr hd'.2).trans hq')
  have hp' : 1 ≤ 2^v*d := Nat.mul_pos (by positivity) hd'.1
  have h1Q : 1 ≤ Q := (show (1:ℝ) ≤ ((2^v*d:ℕ):ℝ) by exact_mod_cast hp').trans hu
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hw.abs_le_one h1Q (mem_Icc.mpr ⟨hp',Nat.le_floor hu⟩)

end Mask

end Bfi47
end

/-! ### MaskLimit -/

/-! Uniform asymptotic choices for the coefficient deletion. -/

noncomputable section
namespace Bfi47

open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical FourierTransform SchwartzMap ContDiff


namespace Mask

lemma floor_scale {x : ℝ} (hx : 2 ≤ x) {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    x ^ δ ≤ 2 * (⌊x⌋₊:ℝ) ^ δ := by
  have h : x ≤ 2 * (⌊x⌋₊:ℝ) := by linarith only [hx,Nat.lt_floor_add_one x]
  refine (Real.rpow_le_rpow (by linarith : 0 ≤ x) h hδ).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd).trans_eq
      (Real.rpow_one _)) (by positivity)

lemma log_limit (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∀ᶠ x : ℝ in atTop, 2 * (Real.log x)^c ≤ (⌊x⌋₊:ℝ)^δ := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop c hδ).bound (by norm_num : (0:ℝ) < 1/4),
    eventually_ge_atTop (2:ℝ)] with x hx hx'
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith : 1 ≤ x)) c),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) δ)] at hx
  linarith only [hx,floor_scale hx' hδ.le hd]

lemma tau_limit :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ (⌊x⌋₊:ℝ)^3 →
      (n.divisors.card:ℝ) ≤ (⌊x⌋₊:ℝ)^((1:ℝ)/100) := by
  obtain ⟨C,hC,hdiv⟩ := exists_divisors_card_le_rpow (η:=(1:ℝ)/1000) (by norm_num)
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/1000)).eventually_ge_atTop (2*C),
    eventually_ge_atTop (2:ℝ)] with x hx hx'
  intro n hn
  by_cases hz : n = 0
  · subst n; simpa using (Real.rpow_nonneg (Nat.cast_nonneg ⌊x⌋₊) ((1:ℝ)/100))
  have hC' : C ≤ (⌊x⌋₊:ℝ)^((7:ℝ)/1000) := by
    linarith only [hx, floor_scale hx' (by norm_num : (0:ℝ) ≤ 7/1000) (by norm_num)]
  refine (hdiv n (by omega)).trans ((mul_le_mul hC'
    (Real.rpow_le_rpow (by positivity) hn (by norm_num : (0:ℝ) ≤ 1/1000))
    (by positivity) (by positivity)).trans_eq ?_)
  have hp : 0 < (⌊x⌋₊:ℝ) := by linarith only [hx',Nat.lt_floor_add_one x]
  rw [←Real.rpow_natCast_mul hp.le, ←Real.rpow_add hp]
  norm_num

lemma limits {ε A B : ℝ} (hε : ε ≤ 1/100) (hB : 1 ≤ B) :
    ∀ᶠ x : ℝ in atTop, let X := ⌊x⌋₊
      2 ≤ (X:ℝ) ∧ 2 ≤ Real.log X ∧
      ∃ T : ℝ, ((Real.log X)^B)^8 ≤ T ∧ (Real.log x)^(A+16) ≤ T ∧
        ∀ a : ℤ, a ≠ 0 → (a.natAbs:ℝ) ≤ (X:ℝ)^(1+ε/10000) → Budget X a T := by
  filter_upwards [tau_limit,log_limit (A+16) (by norm_num : (0:ℝ) < 1/100) (by norm_num),
    log_limit 4 (by norm_num : (0:ℝ) < 1/100) (by norm_num),
    log_limit (B*8) (by norm_num : (0:ℝ) < 1/100) (by norm_num),
    eventually_ge_atTop (Real.exp 2+1)] with x ht ha hl hb he
  let X := ⌊x⌋₊
  have he' : Real.exp 2 ≤ (X:ℝ) := by linarith only [he,Nat.lt_floor_add_one x]
  have hx2 : 2 ≤ (X:ℝ) := by linarith only [he',Real.add_one_le_exp 2]
  have hx : 0 < (X:ℝ) := by linarith
  have hx' : (X:ℝ) ≤ x := Nat.floor_le (by linarith [Real.exp_pos 2])
  have hlog : 2 ≤ Real.log X := (Real.le_log_iff_exp_le hx).mpr he'
  have hlo := Real.log_le_log hx hx'
  have hlogx : 2 ≤ Real.log x := hlog.trans hlo
  let T := (X:ℝ)^((1:ℝ)/100)
  have hh : (1+Real.log X)^2 ≤ T := by
    have h : 1+Real.log X ≤ (Real.log x)^2 := by nlinarith only [hlo,hlogx]
    refine (pow_le_pow_left₀ (by linarith) h 2).trans ?_
    rw [←pow_mul, ←Real.rpow_natCast]
    norm_num at hl ⊢
    linarith only [hl, show 0 ≤ T by unfold T; positivity]
  refine ⟨hx2,hlog,T,?_,?_,?_⟩
  · rw [←Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log X)]
    push_cast
    have hu := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log X) hlo (by linarith : 0 ≤ B*8)
    exact hu.trans (by linarith only [hb,show 0 ≤ T by unfold T; positivity])
  · linarith only [ha,show 0 ≤ T by unfold T; positivity]
  intro a hne hsize
  have h1 : 1 ≤ (X:ℝ) := by linarith
  refine ⟨by exact_mod_cast h1, hne, by nlinarith only [hh,hlog],?_,hh,?_⟩
  · intro n hn
    refine ht n ?_
    have hu : (a.natAbs:ℝ) ≤ (X:ℝ)^2 := hsize.trans
      ((Real.rpow_le_rpow_of_exponent_le h1 (by linarith : 1+ε/10000 ≤ ((2:ℕ):ℝ))).trans_eq
        (Real.rpow_natCast _ _))
    have hh' : (n:ℝ) ≤ (X:ℝ)+a.natAbs := by exact_mod_cast hn
    have h2 : (X:ℝ)^2 * 2 ≤ (X:ℝ)^2*X := mul_le_mul_of_nonneg_left hx2 (sq_nonneg _)
    nlinarith only [hu, hh', h2, pow_le_pow_right₀ h1 (by decide : 1 ≤ 2)]
  · unfold T
    rw [←Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

end Mask

end Bfi47
end

/-! ### MaskSW -/

/-! Stability of the logarithmic Siegel–Walfisz hypothesis after removing the divisors of the shift. -/

noncomputable section
namespace Bfi47

open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical FourierTransform SchwartzMap ContDiff


namespace Mask

variable {X : ℕ} {a : ℤ} {T : ℝ} {β : ℕ → ℂ} {K : ℕ}

lemma characters (b : Budget X a T) (hβ : ∀ k, ‖β k‖ ≤ (k.divisors.card:ℝ)^2)
    (S : Finset ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖∑ k ∈ S, extra a β k * χ (k : ZMod q)‖ ≤ T^3 := by
  have ht : 0 ≤ T := by linarith only [b.small]
  let D := S.filter (fun k => k ∣ a.natAbs)
  have hd : D ⊆ a.natAbs.divisors := fun _ hk =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hk).2,Int.natAbs_ne_zero.mpr b.nz⟩
  have he : ∑ k ∈ D, extra a β k * χ (k : ZMod q) =
      ∑ k ∈ S, extra a β k * χ (k : ZMod q) := by
    refine sum_subset (filter_subset ..) fun k hk h => ?_
    have hnd : ¬ k ∣ a.natAbs := fun hh => h (mem_filter.mpr ⟨hk,hh⟩)
    simp [extra,hnd]
  rw [←he]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ _k ∈ D, T^2) ?_ ?_)
  · refine sum_le_sum fun k hk => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
      (((extra_le ..).trans (hβ k)).trans (pow_le_pow_left₀ (by positivity)
        (b.tau k ((Nat.le_of_dvd (Int.natAbs_pos.mpr b.nz) (Nat.dvd_of_mem_divisors (hd hk))).trans (by omega))) _))
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hd)).trans
    (b.tau _ (by omega))) (sq_nonneg T)).trans_eq (by ring)

lemma sw (b : Budget X a T) (hβ : ∀ k, ‖β k‖ ≤ (k.divisors.card:ℝ)^2)
    (hK : (X:ℝ)^((1:ℝ)/4) ≤ (K:ℝ)) {L t : ℝ} (hL : 1 ≤ L) (ht : 2 ≤ t)
    (hLT : L^8 ≤ T) (h : HasLogSW K (L*t) β) : HasLogSW K L (avoid a β) := by
  intro m n c q hmn hc hcL hq ho hqL χ hχ
  have : NeZero q := ⟨by omega⟩
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  have ht' : 0 < t := by linarith
  have hL' : 0 < L := by linarith
  have hT : 0 ≤ T := by linarith only [b.small]
  have hLt := le_mul_of_one_le_right hL'.le (by linarith : 1 ≤ t)
  have hf := h m n c q hmn hc (hcL.trans (pow_le_pow_left₀ hL'.le hLt 4))
    hq ho (hqL.trans hLt) χ hχ
  let S := (Icc m n).filter fun k => c ∣ k
  have he : ∑ k ∈ S, avoid a β k * χ (k : ZMod q) =
      ∑ k ∈ S, β k * χ (k : ZMod q) - ∑ k ∈ S, extra a β k * χ (k : ZMod q) := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun k _ => by by_cases hd : k ∣ a.natAbs <;> simp [extra,avoid,hd]
  rw [he]
  refine (norm_sub_le ..).trans ((add_le_add hf (characters b hβ S χ)).trans ?_)
  have h1 : (K:ℝ)/c/(L*t)^4 ≤ (K:ℝ)/c/L^4/2 := by
    rw [div_div (K / (c:ℝ)) (L^4) 2, mul_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (le_trans (by norm_num : (2:ℝ) ≤ 2^4)
        (pow_le_pow_left₀ (by norm_num) ht _)) (by positivity))
  have h2 : T^3 ≤ (K:ℝ)/c/L^4/2 := by
    rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),le_div_iff₀ hc']
    calc
      _ ≤ T^3*T*L^4*L^4 := by gcongr; exact b.small
      _ = T^4*L^8 := by ring
      _ ≤ T^4*T := by gcongr
      _ = T^5 := by ring
      _ ≤ T^10 := pow_le_pow_right₀ (by linarith only [b.small]) (by decide)
      _ ≤ K := b.cap.trans hK
  linarith only [h1,h2]

end Mask

end Bfi47
end

/-! ### MaskRemove -/

/-! Restoring the original sequence in the Type II estimate. -/

noncomputable section
namespace Bfi47

open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical FourierTransform SchwartzMap ContDiff


namespace Mask

lemma extend {α : ℕ → ℂ} {M M' : ℕ} (hs : ∀ m, m ∉ Icc M M' → α m = 0)
    (h : ∀ m ∈ Icc M M', ‖α m‖ ≤ (m.divisors.card:ℝ)^2) :
    ∀ m, ‖α m‖ ≤ (m.divisors.card:ℝ)^2 := by
  intro m
  by_cases hm : m ∈ Icc M M'
  · exact h _ hm
  rw [hs _ hm,norm_zero]
  positivity

lemma combine {x A : ℝ} (hx : 0 < x) (hl : 2 ≤ Real.log x) :
    x / (Real.log x) ^ (A+1+15) + x / (Real.log x) ^ (A+16) ≤
      x / (Real.log x) ^ (A+15) := by
  have hh : 0 < Real.log x := by linarith
  rw [show A+1+15=A+16 by ring,show A+16=A+15+1 by ring,Real.rpow_add hh,Real.rpow_one,
    ←div_div,←add_div,div_le_iff₀ hh]
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ x / Real.log x ^ (A+15))]

set_option maxHeartbeats 650000 in
lemma remove {P : ℕ → ℕ → Prop} {ε A B : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/100)
    (hB : 1 ≤ B) (h : TypeMotion P ε (A+1) B) : RawMotion P ε A (B+1) := by
  intro b hb
  obtain ⟨Z,hZ,hT⟩ := h b hb
  obtain ⟨Z',hZ'⟩ := eventually_atTop.mp (limits (A:=A) hε' hB)
  refine ⟨max Z Z',hZ.trans (le_max_left ..),?_⟩
  intro x Q w hx X D a ha has hD hQ hw v hv M M' K K' α β hm hm' hm8 hk hk' hk8
    hklo hkhi hmk hmk' hαs hα hβs hβ hP hsw
  obtain ⟨hxZ,hxZ'⟩ := max_le_iff.mp hx
  obtain ⟨hX,hlog,T,hTL,hTA,hbudget⟩ := hZ' x hxZ'
  have bd := hbudget a ha has
  have hxpos := (Real.exp_pos _).trans_le (hZ.trans hxZ)
  have hXx : (X:ℝ) ≤ x := Nat.floor_le hxpos.le
  have hx2 : 2 ≤ x := hX.trans hXx
  have hx1 : 1 ≤ x := by linarith
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast bd.x
  have hl : 2 ≤ Real.log x := hlog.trans (Real.log_le_log (by linarith : (0:ℝ) < X) hXx)
  have hl1 : 1 ≤ Real.log x := by linarith
  have hl' : 0 < Real.log x := by linarith
  have hlog1 : 1 ≤ Real.log X := by linarith
  have hlog' : 0 < Real.log X := by linarith
  have hK : (X:ℝ)^((1:ℝ)/4) ≤ K :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : (1:ℝ)/4 ≤ 1/3-ε/40)).trans hklo
  have hQx := hQ.trans ((Real.rpow_le_rpow_of_exponent_le hx1
    (by linarith : (14:ℝ)/25-ε ≤ 1)).trans_eq (Real.rpow_one _))
  have hQ' : Q ≤ 2*(X:ℝ)^((3:ℝ)/4) := hQ.trans ((Real.rpow_le_rpow_of_exponent_le hx1
    (by linarith : (14:ℝ)/25-ε ≤ 3/4)).trans (floor_scale hx2 (by norm_num) (by norm_num)))
  have hQ0 : 0 ≤ Q := (show 0 ≤ D by unfold D; positivity).trans hD.le
  have hv' := hv.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl1
    (by linarith : A+5 ≤ A+1+5)) (by norm_num : (0:ℝ) ≤ 96))
  have hL : 1 ≤ Real.log X ^ B := Real.one_le_rpow hlog1 (by linarith)
  rw [Real.rpow_add hlog',Real.rpow_one] at hsw
  have hsw' := sw bd (extend hβs hβ) hK hL hlog hTL hsw
  have hmain := hT x Q w hxZ a ha has hD hQ hw v hv' M M' K K' α (avoid a β)
    hm hm' hm8 hk hk' hk8 hklo hkhi hmk hmk' hαs hα
    (fun k hk => avoid_zero (hβs k hk)) (fun k hk => (avoid_le ..).trans (hβ k hk))
    (fun k hk => avoid_zero (hP k hk)) (fun k hk => by simp [avoid,hk]) hsw'
  rw [decomp a α β]
  simp_rw [centeredErrZ_add, mul_add]
  rw [sum_add_distrib]
  refine (norm_add_le ..).trans (le_trans (add_le_add hmain ?_) (combine hxpos hl))
  exact bound bd hXx (by positivity) hTA hK hβs (extend hαs hα) (extend hβs hβ) hw hQ0 hQx
    rfl hQ' (v:=v) (filter_subset ..)

end Mask

end Bfi47
end
