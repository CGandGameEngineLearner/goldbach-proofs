import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.Basic
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U75
-- SPDX-License-Identifier: Apache-2.0
/-
Full periods of the odd wheel give the fourth Fourier moment of the orbit of two.
The unit average follows the calculation in BlueWheel / BlueTrace, and the
count uses Blue.upper_pair from LinnikLedger047. Nonnegativity permits padding
the exponent interval to the next full period before using Redwood.energy_formula.
-/
namespace Linnik2.Short
open Finset Real Filter
open scoped BigOperators Topology Classical
open KcDev.SingularWheel (Sq goldbachCoprimeCount_mul goldbachCoprimeCount_prime
  goldbachCoprimeCount_eq_card goldbachUnitSet mem_goldbachUnitSet)
open GBLin.Alias (baseWeight tailMoment_nonneg)
open Blue (Slot amount)
noncomputable section

variable {Q l k : ℕ}

private lemma sq_nn (q h : ℕ) : 0 ≤ Sq q h := by
  unfold Sq
  positivity

private lemma sq_even (ho : Odd Q) {h : ℕ} (hh : Even h) :
    Sq (2*Q) h = 2*Sq Q h := by
  have hc := Nat.coprime_two_left.mpr ho
  rw [Sq,Sq,goldbachCoprimeCount_mul h 2 Q hc,goldbachCoprimeCount_prime h 2 Nat.prime_two,
    ite_eq_left (even_iff_two_dvd.mp hh),Nat.totient_mul hc,show Nat.totient 2 = 1 by decide,
    show (2:ℕ)-1 = 1 by decide]
  push_cast
  ring

private lemma sq_units [NeZero Q] (h : ℕ) :
    Sq Q h = 𝔼 b : (ZMod Q)ˣ, baseWeight Q (b.val+h) := by
  rw [Arcade.restrict_units (fun x : ZMod Q => baseWeight Q (x+h))]
  have he : (𝔼 x : ZMod Q, if IsUnit x ∧ IsUnit ((h:ZMod Q)-x)
      then ((Q:ℝ)/Q.totient)^2 else 0) =
      𝔼 x : ZMod Q, baseWeight Q x * baseWeight Q (x+h) := by
    refine Fintype.expect_equiv (Equiv.neg _) _ _ fun x => ?_
    change _ = baseWeight Q (-x) * baseWeight Q (-x+h)
    rw [Caper.weight_neg,add_comm,←sub_eq_add_neg]
    by_cases hx : IsUnit x <;> by_cases hy : IsUnit ((h:ZMod Q)-x) <;>
      simp [baseWeight,hx,hy,sq]
  refine Eq.trans ?_ he
  have hg : univ.filter (fun x : ZMod Q => IsUnit x ∧ IsUnit ((h:ZMod Q)-x)) =
      goldbachUnitSet Q h := by ext; simp [mem_goldbachUnitSet]
  rw [expect_eq_sum_div_card,←sum_filter,hg,sum_const,nsmul_eq_mul,card_univ,ZMod.card,
    Sq,goldbachCoprimeCount_eq_card]
  have hQ : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have ht : (Q.totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos Q)).ne'
  field_simp

private lemma sq_diff [NeZero Q] (a b : ℕ) :
    Sq Q (diff (a,b)) = 𝔼 c : (ZMod Q)ˣ, baseWeight Q (c.val+((a:ZMod Q)-b)) := by
  rw [sq_units,diff]
  change (𝔼 c : (ZMod Q)ˣ, baseWeight Q (c.val+((a-b+(b-a):ℕ):ZMod Q))) = _
  rcases le_total b a with hab|hab
  · rw [Nat.sub_eq_zero_of_le hab,add_zero,Nat.cast_sub hab]
  rw [Nat.sub_eq_zero_of_le hab,zero_add,Nat.cast_sub hab]
  refine Fintype.expect_equiv (Equiv.mulLeft (-1 : (ZMod Q)ˣ)) _ _ fun c => ?_
  have hx : ((-1)*c).val = -c.val := by simp
  change _ = baseWeight Q (((-1)*c).val+((a:ZMod Q)-b))
  rw [hx,←Caper.weight_neg (c.val+((b:ZMod Q)-(a:ZMod Q))),neg_add,neg_sub]

private lemma slot_rate [NeZero Q] (ho : Odd Q) (p u : Slot k) :
    Sq (2*Q) (diff (amount p,amount u)) =
      2*(𝔼 c : (ZMod Q)ˣ, baseWeight Q (c.val+Caper.disp p.1 p.2 u.1 u.2)) := by
  have hd : Even (diff (amount p,amount u)) :=
    ((Blue.even_amount p).tsub (Blue.even_amount u)).add
      ((Blue.even_amount u).tsub (Blue.even_amount p))
  rw [sq_even ho hd,sq_diff]
  have hh : (amount p:ZMod Q)-(amount u:ZMod Q) = Caper.disp p.1 p.2 u.1 u.2 := by
    simp only [amount,Caper.disp,Arcade.spark,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    abel
  rw [hh]

private lemma slot_mean [NeZero Q] [NeZero k] (h : Arcade.Wide Q k) :
    (𝔼 p : Slot k, 𝔼 u : Slot k, Sq (2*Q) (diff (amount p,amount u))) =
      2*Redwood.energy Q := by
  simp only [slot_rate h.odd,←mul_expect]
  rw [←Redwood.energy_formula h]
  congr 1
  have he (c : (ZMod Q)ˣ) : Redwood.corr k c =
      𝔼 p : Slot k, 𝔼 u : Slot k, baseWeight Q (c.val+Caper.disp p.1 p.2 u.1 u.2) := by
    simp only [Slot,←univ_product_univ,expect_product]
    rfl
  simp_rw [he]
  rw [expect_comm (f:=fun c : (ZMod Q)ˣ => fun p : Slot k =>
    𝔼 u : Slot k, baseWeight Q (c.val+Caper.disp p.1 p.2 u.1 u.2))]
  exact expect_congr rfl fun _ _ => expect_comm ..

private lemma slot_sum [NeZero Q] [NeZero k] (h : Arcade.Wide Q k) :
    (∑ p : Slot k, ∑ u : Slot k, Sq (2*Q) (diff (amount p,amount u))) =
      (2*Redwood.energy Q)*(k:ℝ)^4 := by
  have e : (k:ℝ)^4 = (Fintype.card (Slot k):ℝ)*(Fintype.card (Slot k):ℝ) := by
    simp [Slot]
    ring
  rw [mul_comm (2*Redwood.energy Q),e,←slot_mean h,mul_assoc,Fintype.card_mul_expect,mul_sum]
  simp_rw [Fintype.card_mul_expect]

private lemma double_shifts (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    2*(∑ i ∈ shifts k, f i) ≤ ∑ p : Slot k, f (amount p) := by
  rw [Blue.upper_pair]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _)

private lemma double_card (l : ℕ) :
    2*((shifts l).card:ℝ) = (l:ℝ)^2-l := by
  have h := Blue.upper_pair (l:=l) (fun _ => 1)
  simp only [Slot,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul] at h
  change 2*((Blue.shifts l).card:ℝ) = (l:ℝ)^2-l
  linarith only [h]

private lemma pad (h : l ≤ k) (Q : ℕ) :
    4*(∑ z ∈ pairs l, Sq (2*Q) (diff z)) ≤
      ∑ p : Slot k, ∑ u : Slot k, Sq (2*Q) (diff (amount p,amount u)) := by
  have hs : shifts l ⊆ shifts k :=
    image_mono _ (powersetCard_mono (Icc_subset_Icc_right h))
  have ht : pairs l ⊆ shifts k ×ˢ shifts k :=
    (filter_subset _ _).trans (product_subset_product hs hs)
  let F := fun i j : ℕ => Sq (2*Q) (diff (i,j))
  have hh : (∑ z ∈ pairs l, Sq (2*Q) (diff z)) ≤
      ∑ i ∈ shifts k, ∑ j ∈ shifts k, F i j := by
    refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nn _ _)).trans_eq ?_
    rw [sum_product]
  have ha : 2*(∑ i ∈ shifts k, ∑ j ∈ shifts k, F i j) ≤
      ∑ i ∈ shifts k, ∑ u : Slot k, F i (amount u) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => double_shifts (F i) (fun _ => sq_nn _ _)
  have hb := double_shifts (k:=k) (fun i => ∑ u : Slot k, F i (amount u))
    (fun _ => sum_nonneg fun _ _ => sq_nn _ _)
  change _ ≤ ∑ p : Slot k, ∑ u : Slot k, F (amount p) (amount u)
  linarith only [hh,ha,hb]

private lemma period (ho : Odd Q) (hs : Squarefree Q) (l : ℕ) :
    ∃ k : ℕ, 0 < k ∧ l ≤ k ∧ k ≤ l+Q.totient ∧ Arcade.Wide Q k := by
  have hp := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
  refine ⟨Q.totient*(l/Q.totient+1),by positivity,?_,?_,hs,ho,?_⟩
  · rw [mul_add,mul_one]
    have := Nat.mod_add_div l Q.totient
    have := Nat.mod_lt l hp
    omega
  · rw [mul_add,mul_one,mul_comm Q.totient]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  rw [pow_mul]
  simpa only [one_pow] using
    (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)).pow (l/Q.totient+1)

private lemma absorb (M : ℝ) (t : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop,
      M*((l:ℝ)+t)^4 ≤ (M+ε)*(2*((shifts l).card:ℝ))^2 := by
  have ht : Tendsto (fun l : ℕ => (t:ℝ)/l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun l : ℕ => (1:ℝ)/l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha := (((ht.const_add 1).pow 4).const_mul M)
  have hb := (((hu.const_sub 1).pow 2).const_mul (M+ε))
  have hc := ha.eventually_lt hb (by simpa using he)
  filter_upwards [hc,eventually_gt_atTop 0] with l hl hp
  have hl' := mul_le_mul_of_nonneg_right hl.le (show 0 ≤ (l:ℝ)^4 by positivity)
  have hz : (l:ℝ) ≠ 0 := by positivity
  rw [double_card]
  convert hl' using 1 <;> field_simp

theorem wheel_le {Q : ℕ} (ho : Odd Q) (hs : Squarefree Q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in Filter.atTop,
      (∑ d ∈ pairs l, Sq (2*Q) (diff d)) ≤
        (2*Redwood.energy Q + ε)*((shifts l).card:ℝ)^2 := by
  let : NeZero Q := ⟨hs.ne_zero⟩
  have hE : 0 ≤ 2*Redwood.energy Q :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => tailMoment_nonneg _ _)
  filter_upwards [absorb (2*Redwood.energy Q) Q.totient he] with l hl
  obtain ⟨k,hk,hlk,hkl,h⟩ := period ho hs l
  let : NeZero k := ⟨hk.ne'⟩
  have hp := (pad hlk Q).trans_eq (slot_sum h)
  have hb : (k:ℝ) ≤ (l:ℝ)+Q.totient := by exact_mod_cast hkl
  have hc := hp.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg k) hb 4) hE).trans hl)
  linarith only [hc]

end
end Linnik2.Short
