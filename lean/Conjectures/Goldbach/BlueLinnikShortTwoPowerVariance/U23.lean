import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U22
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger023 for the common LinnikFiveUnconditional environment.

/- CrownAdmit -/
section
/- RowBulk -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (tau tau_nonneg fourth)
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma Controlled.le (h : Controlled R F) (hr : R ≤ X) {n : ℤ} (hn : n ≠ 0) :
    |F n| ≤ tau n.natAbs * mass X := by
  obtain ⟨M,f,hm,hf,rfl⟩ := h
  exact pulse_abs (hm.trans (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hr))) hf hn

lemma cheap : ∀ᶠ X : ℕ in atTop, mass X ≤ 2*log X := by
  obtain ⟨C,_,hc⟩ := mass_asymptotic
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,hl.eventually_ge_atTop C] with X hx ht
  change C ≤ log X at ht
  linarith [(abs_le.mp (hc (by exact_mod_cast hx : (1:ℝ) ≤ X))).2]

lemma Paired.le (h : Paired X F) (H : Large X) (hc : mass X ≤ 2*log X) (n : ℤ) :
    |trim F n| ≤ tau n.natAbs ^ 2 * (4*log X) := by
  obtain ⟨F,G,hf,hg,rfl⟩ := h
  have hp : 0 < log X := by linarith [H.log]
  have ht := tau_nonneg n.natAbs
  by_cases hn : n = 0
  · rw [trim,ite_eq_left hn,abs_zero]; positivity
  obtain ⟨_,hl,hs⟩ := H.lengths
  have hb := mul_le_mul_of_nonneg_left hc ht
  rw [trim,ite_eq_right hn,normalize,abs_div,abs_of_pos hp,Pi.mul_apply,abs_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul
    ((hf.le (hl.trans H.length_le) hn).trans hb) ((hg.le (hs.trans H.length_le) hn).trans hb)
      (abs_nonneg _) (by positivity)) hp.le).trans_eq ?_
  field_simp
  ring

private theorem both_signs (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (hz : g 0 = 0) (X : ℕ) :
    (∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs) ≤ 2 * ∑ k ∈ Icc 1 (5*X), g k := by
  let S := Icc (-5*(X:ℤ)) (5*X)
  have half (T : Finset ℤ) (ht : T ⊆ S)
      (hi : Set.InjOn Int.natAbs (T : Set ℤ)) :
      (∑ n ∈ T, g n.natAbs) ≤ ∑ k ∈ Icc 1 (5*X), g k := by
    have he : Icc 0 (5*X) = insert 0 (Icc 1 (5*X)) := by
      ext n
      simp only [mem_insert,mem_Icc]
      omega
    calc
      _ ≤ ∑ k ∈ Icc 0 (5*X), g k := by
        refine sum_le_sum_of_injOn Int.natAbs hi ?_ (fun _ _ => le_rfl)
          (fun _ _ _ => hg _)
        intro k hk
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
        obtain ⟨hl,hr⟩ := mem_Icc.mp (ht hn)
        exact mem_Icc.mpr (by omega)
      _ = _ := by rw [he,sum_insert (by simp),hz,zero_add]
  rw [← sum_filter_add_sum_filter_not _ (fun n => 0 ≤ n),two_mul]
  refine add_le_add (half _ (filter_subset _ _) ?_) (half _ (filter_subset _ _) ?_)
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega

lemma Paired.bulk (h : Paired X F) (H : Large X) (hc : mass X ≤ 2*log X) :
    realBulk X (trim F) ≤ 2 * ((5*X:ℕ)*(1+log (5*X:ℕ))^16 * (4*log X)^2) := by
  let g := fun n => tau n ^ 4 * (4*log X)^2
  have hg (n) : 0 ≤ g n := mul_nonneg (by positivity) (sq_nonneg _)
  have hz : g 0 = 0 := by simp [g,tau]
  refine le_trans (b:=∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs) ?_ ?_
  · refine sum_le_sum fun n _ => ?_
    have e := h.le H hc n
    exact (sq_le_sq' ((abs_le.mp e).1) (abs_le.mp e).2).trans_eq (by unfold g; ring)
  · refine (both_signs g hg hz X).trans ?_
    unfold g
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (fourth _) (sq_nonneg _)) zero_le_two


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowSmall -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

theorem narrow {L : ℕ} {h : ℤ} (hX : 1 ≤ X)
    (hL : (L:ℝ) ≤ (X:ℝ)^(0.6248:ℝ)) (hr : (R:ℝ) ≤ (X:ℝ)^(0.125:ℝ))
    (hh : h ≠ 0) (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    High.Range X h L R R := by
  have x : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have y := zero_lt_one.trans_le x
  refine ⟨hh,?_,ha,?_,?_,le_rfl,hL,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast ha.trans (Real.rpow_le_self_of_one_le x (by norm_num))
  · exact_mod_cast hL.trans (Real.rpow_le_self_of_one_le x (by norm_num))
  · exact_mod_cast hr.trans (Real.rpow_le_self_of_one_le x (by norm_num))
  · refine (mul_self_le_mul_self (by positivity) hr).trans ?_
    rw [← Real.rpow_add y]
    exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · refine (mul_le_mul hL hr (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add y]
    exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · calc
      _ ≤ ((X:ℝ)^(0.6248:ℝ))^3*((X:ℝ)^(0.125:ℝ))^3*((X:ℝ)^(0.125:ℝ)) := by gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_mul_natCast y.le, ← Real.rpow_add y]
        exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · calc
      _ ≤ ((X:ℝ)^(0.6248:ℝ))*((X:ℝ)^(0.125:ℝ))^4*((X:ℝ)^(0.125:ℝ)) := by gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_mul_natCast y.le, ← Real.rpow_add y]
        exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · calc
      _ ≤ (X:ℝ)^(0.125:ℝ)*((X:ℝ)^(0.125:ℝ))^2 := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast y.le, ←Real.rpow_add y]
        exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · refine (mul_le_mul hr hL (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add y]
    exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowCross -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma Short_extend {B : ℝ} (h : ShortPoly R B F) (hb : 0 ≤ B) (hr : R ≤ S) :
    ShortPoly S B F := by
  obtain ⟨a,rfl,ha⟩ := h
  refine ⟨_,(pad_series hr a).symm,fun q hq => ?_⟩
  split
  next he => exact ha q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1,he⟩)
  next => rwa [abs_zero]

theorem cross (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {T L R : ℕ} {h : ℤ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      (L:ℝ) ≤ (X:ℝ)^(0.6248:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.125:ℝ) →
      2 ≤ R → R ≤ L → 1 ≤ T → (∀ d ∈ Icc 1 L, d ∣ T) →
      ∀ {B D : ℝ} {f g : ℤ → ℝ}, 0 ≤ B → 0 ≤ D → ShortPoly L B f → ShortPoly R D g →
      ‖gap w X T h f g‖ ≤ B * D * (K * (X:ℝ)^(0.999997:ℝ)) := by
  obtain ⟨K,hK,hk⟩ := High.shifted w hw
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X e hX
  rintro T L R h hh ha hL hR hr hl ht hm B D f g hB hD ⟨α,rfl,hα⟩ ⟨b,rfl,hb⟩
  let β (n : ℕ) := if n ≤ R then b n else 0
  have hz : ∀ n, R < n → β n = 0 := fun _ hn => ite_eq_right (not_le.mpr hn)
  rw [← pad_series hl b,gap_lift w hw hX ht hm,short_bilinear hr hl _ β hz]
  have hc := e (narrow hX hL hR hh ha) hB hD zero_le_one
    (fun q => α q) (fun a => β a) (fun l => if l = 1 then 1 else 0)
    (fun q hq => by simpa using hα q hq)
    (fun a ha' => by simpa [β,(mem_Icc.mp ha').2] using hb a ha')
    (fun _ _ => by split <;> simp)
  rw [mul_one] at hc
  exact hc


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowPoly -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma Controlled.short (h : Controlled R F) {B : ℝ} (hb : Budget R B) (hr : 2 ≤ R) :
    ShortPoly R (B^3) F := by
  obtain ⟨M,f,hm,hf,rfl⟩ := h
  have ha (x : ℝ) : |pack R M f x| ≤ 1 := by
    unfold pack
    split
    next he => exact hf _ he.2
    next => simp
  refine ⟨coef (pack R M f) R,?_,fun _ hq => hb.coefficient ha hq⟩
  funext n
  rw [←bsum_series _ hr (pack_zero _ _ _),pack_sum hr hm]

lemma Paired.short (h : Paired X F) (H : Large X) {B : ℝ} (hb : Budget X B) :
    ShortPoly (length X) (B^8) F := by
  obtain ⟨F,G,hf,hg,rfl⟩ := h
  obtain ⟨hs,hl,hr⟩ := H.lengths
  obtain ⟨α,rfl,hα⟩ := hf.short (hb.smaller (hl.trans H.length_le)) H.lower
  obtain ⟨β,rfl,hβ⟩ := hg.short (hb.smaller (hr.trans H.length_le)) hs
  let c := prodCoef (limit X) (smoothLength X) α β
  refine ⟨fun q => c q / log X,?_,?_⟩
  · funext n
    rw [normalize,Pi.mul_apply,←prod_series,length]
    change series _ c n / _ = _
    simp only [series,sum_div]
    exact sum_congr rfl fun _ _ => by split <;> simp
  · intro q hq
    have h1 : 1 ≤ log X := by linarith [H.log]
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le h1)]
    exact (div_le_self (abs_nonneg _) h1).trans
      (prod_cost (j:=3) (k:=3) hb (Icc_subset_Icc le_rfl H.length_le hq) hα hβ)

theorem coefficients :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ F, Paired X F →
      ShortPoly (length X) (C*(X:ℝ)^(0.000001:ℝ)) F := by
  obtain ⟨D,hD,hd⟩ := budget_exists (0.000001/8) (by norm_num)
  refine ⟨D^8,one_le_pow₀ hD,?_⟩
  filter_upwards [large,eventually_ge_atTop 2] with X h hx
  intro F hf
  have e := hf.short h (hd X hx)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (0.000001/8:ℝ)*(↑(8:ℕ):ℝ) = 0.000001 by norm_num] at e
  exact e


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowEnds -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

theorem at_origin {X L : ℕ} {D : ℝ} {f g : ℤ → ℝ} (hX : 1 ≤ X)
    (hL : (L:ℝ) ≤ (X:ℝ)^(0.6248:ℝ)) (hd : 1 ≤ D)
    (hf : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) f)
    (hg : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) g)
    {h : ℤ} (hh : h ≠ 0) (hsize : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    |f 0| * |g h| ≤ D^2 * (X:ℝ)^(0.999999:ℝ) := by
  have hp : 0 < (X:ℝ) := by positivity
  have h₁ : 0 ≤ D*(X:ℝ)^(0.000001:ℝ) := by positivity
  calc
    _ ≤ (L * (D*(X:ℝ)^(0.000001:ℝ))) * (h.natAbs * (D*(X:ℝ)^(0.000001:ℝ))) :=
      mul_le_mul (hf.eval h₁ _) (hg.eval_ne h₁ hh) (abs_nonneg _) (by positivity)
    _ ≤ ((X:ℝ)^(0.6248:ℝ) * (D*(X:ℝ)^(0.000001:ℝ))) *
        ((X:ℝ)^(0.0627:ℝ) * (D*(X:ℝ)^(0.000001:ℝ))) := by gcongr
    _ = D^2 * ((X:ℝ)^(0.6248:ℝ) * (X:ℝ)^(0.0627:ℝ) *
        (X:ℝ)^(0.000001:ℝ) * (X:ℝ)^(0.000001:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)) (sq_nonneg _)

theorem trim_large {X L : ℕ} {D : ℝ} {f g : ℤ → ℝ} (hX : 1 ≤ X)
    (hL : (L:ℝ) ≤ (X:ℝ)^(0.6248:ℝ)) (hd : 1 ≤ D)
    (hf : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) f)
    (hg : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) g)
    {h : ℤ} (hh : h ≠ 0) (hsize : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    {w : 𝓢(ℝ,ℂ)} (hw : ∀ x, |(w x).re| ≤ 1) :
    |realPair w X (trim f) g h - realPair w X f g h| ≤ D^2 * (X:ℝ)^(0.999999:ℝ) ∧
    |realPair w X (trim f) (trim f) h - realPair w X f f h| ≤
      (D^2+D^2) * (X:ℝ)^(0.999999:ℝ) := by
  refine ⟨(trim_left hw _ _ _ _).trans (at_origin hX hL hd hf hg hh hsize),?_⟩
  rw [add_mul]
  exact (trim_double hw _ _ _).trans (add_le_add (at_origin hX hL hd hf hf hh hsize)
    (at_origin hX hL hd hf hf (neg_ne_zero.mpr hh) (by simpa using hsize)))


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowSignals -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

def IsRow (u : ℝ → ℝ) (X : ℕ) (F : ℤ → ℝ) :=
  F = normalize X (initial u X) ∨ ∃ j < 124, F = normalize X (rowSeries u j X)

lemma IsRow.paired (h : IsRow u X F) (H : Large X) (hu : Shape u) : Paired X F := by
  rcases h with rfl|⟨i,hi,rfl⟩
  · exact initial_paired hu H.log
  · exact row_paired hu hi H.log

theorem shifted_row (hu : Shape u) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ} {F : ℤ → ℝ},
      IsRow u X F → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap w X T h F F‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := initial_gap hu w hw
  obtain ⟨D,hD,hd⟩ := row_gap hu w hw
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc,hd,large] with X e₁ e₂ H
  have h1 : 1 ≤ log X := by linarith [H.log]
  rintro T h F (rfl|⟨i,hi,rfl⟩) hh ha ht hm
  · exact (gap_div_bound _ _ _ _ _ _ h1 h1).trans
      ((e₁ hh ha ht hm).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hD.le) (by positivity)))
  · exact (gap_div_bound _ _ _ _ _ _ h1 h1).trans
      ((e₂ hi hh ha ht hm).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) (by positivity)))


end
end Linnik2.Skew.Band.Crown.Mean
end

end

/- CrownGain -/
section
/- GramProfile -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

def weight (j : ℕ) := slope (size (b j)) (size (width j))
def tick (j X q : ℕ) := tally (chosen j (log X)) (rowWt X) q
def profile : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | j+1, X, q => if q ≤ below j X then profile j X q else weight j * tick j X q
def mask (j X : ℕ) := Icc 1 (below j X)
def layer (j X : ℕ) := Ioc (below j X) (upper j X)

theorem weight_ok (j : ℕ) : 0 ≤ weight j ∧ weight j ≤ 5 := by
  have h := size_mono (show 437800 ≤ b j from Nat.le_add_right _ _)
  have hl := size_nonneg (width j)
  have he : size 437800 = 0.4378 := by norm_num [size]
  have hp : 0 < size (b j)+size (width j) := by linarith
  rw [weight,slope]
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩

lemma below_first (X : ℕ) : below 0 X = firstLength X := by
  norm_num [below,firstLength,b,size]

lemma below_step (X j : ℕ) : below (j+1) X = upper j X := by
  have h : size (b (j+1)) - size 500 = size (b j) := by
    unfold b size
    push_cast
    ring
  rw [below,upper,h]

lemma mask_cut (hj : j < 124) (hx : 1 ≤ X) :
    mask (j+1) X = mask j X ∪ layer j X := by
  have h := (bounds hj hx).1
  ext q
  simp only [mask,layer,below_step,mem_union,mem_Icc,mem_Ioc]
  omega

lemma split_step (hj : j < 124) (hx : 1 ≤ X) (f : ℕ → ℝ → ℝ) :
    (∑ q ∈ mask (j+1) X, f q (profile (j+1) X q)) =
    (∑ q ∈ mask j X, f q (profile j X q)) +
    ∑ q ∈ layer j X, f q (weight j * tick j X q) := by
  have hd : Disjoint (mask j X) (layer j X) := disjoint_left.mpr fun _ h₁ h₂ =>
    (not_lt.mpr (mem_Icc.mp h₁).2) (mem_Ioc.mp h₂).1
  rw [mask_cut hj hx,sum_union hd]
  congr 1
  · exact sum_congr rfl fun q h => by rw [profile,ite_eq_left (mem_Icc.mp h).2]
  · exact sum_congr rfl fun q h => by rw [profile,ite_eq_right (mem_Ioc.mp h).1.not_ge]


end
end Linnik2.Skew.Band.Crown.Mean
end

/- GramProfit -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

lemma tick_eq (j X q : ℕ) : weight j * tick j X q =
    (weight j / log X) * score (chosen j (log X)) q := by
  rw [div_mul_eq_mul_div,mul_div_assoc]
  unfold tick tally score rowWt
  rw [sum_div]
  congr 1
  exact sum_congr rfl fun p _ => by split <;> simp

def reward (q : ℕ) (a : ℝ) := mu q * (2*a - a^2)

theorem reward_eq (hj : j ≤ 124) (hx : 1 ≤ X) :
    (∑ q ∈ mask j X, reward q (profile j X q)) / log X =
    baseGain (log X) + ∑ i ∈ range j, bandGain i (log X) := by
  induction j with
  | zero =>
    change (∑ q ∈ mask 0 X, reward q 1) / log X = _
    have e (q : ℕ) : reward q 1 = mu q := by unfold reward; ring
    simp only [mask,below_first,e,range_zero,sum_empty,add_zero]
    rfl
  | succ j ih =>
    rw [split_step hj hx,add_div,ih (by omega),sum_range_succ,←add_assoc]
    congr 1
    simp only [reward,tick_eq]
    rfl

theorem profile_gain (hx : 1 ≤ X) :
    (2*worth (mask 124 X) (profile 124 X) - gram (mask 124 X) (profile 124 X))/log X =
      totalGain (log X) := by
  rw [totalGain,←reward_eq le_rfl hx,worth,gram,mul_sum,←sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun q _ => by unfold reward; ring


end
end Linnik2.Skew.Band.Crown.Mean
end

/- GramRows -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

lemma profile_abs (hj : j ≤ 124) (ht : 0 < log X) (hq : q ∈ mask j X) :
    |profile j X q| ≤ 5 := by
  induction j with
  | zero => norm_num [profile]
  | succ j ih =>
    obtain ⟨hl,hu⟩ := mem_Icc.mp hq
    rw [below_step] at hu
    rw [profile]
    split
    · next h => exact ih (by omega) (mem_Icc.mpr ⟨hl,h⟩)
    · next h =>
      rw [abs_mul,abs_of_nonneg (weight_ok j).1]
      exact (mul_le_of_le_one_right (weight_ok j).1 (tally_abs hj ht
        (mem_Ioc.mpr ⟨lt_of_not_ge h,hu⟩))).trans (weight_ok j).2

lemma mask_small (H : Large X) : mask 124 X ⊆ Icc 1 (limit X) := by
  have e : below 124 X = upper 123 X := below_step X 123
  exact Icc_subset_Icc le_rfl (e.le.trans (upper_lt (by decide) H.log).le)

def carrier (j X : ℕ) := pulse (mask j X) (profile j X)
def blend (j X : ℕ) (u : ℝ → ℝ) := normalize X (tagged (carrier j X) u (smoothLength X))

lemma blend_eq (hj : j ≤ 124) (hx : 1 ≤ X) (u : ℝ → ℝ) (n : ℤ) :
    blend j X u n = normalize X (initial u X) n +
      ∑ i ∈ range j, weight i * normalize X (rowSeries u i X) n := by
  induction j with
  | zero =>
    simp only [range_zero,sum_empty,add_zero,blend,carrier,mask,below_first]
    rfl
  | succ j ih =>
    rw [sum_range_succ,←add_assoc,←ih (by omega)]
    have e := split_step hj hx (fun q a => a * wave q n)
    simp only [blend,carrier,normalize,tagged,pulse,e,rowSeries,sieve,marked,layer,tick]
    simp only [mul_assoc,← mul_sum]
    ring


end
end Linnik2.Skew.Band.Crown.Mean
end

/- GramEval -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

lemma pulse_prime {p : ℕ} (hp : p.Prime) (h : A ⊆ Ico 1 p) (f : ℕ → ℝ) :
    pulse A f p = worth A f := by
  apply sum_congr rfl
  intro q hq
  have ht := mem_Ico.mp (h hq)
  by_cases he : Squarefree q
  · have hn : Nat.Coprime q (p:ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
        (Nat.le_of_dvd ht.1 hd).not_gt ht.2)).symm
    rw [wave_free he hn,mul_comm]
  rw [wave_non he,Pi.zero_apply,mu,ite_eq_right he,mul_zero,zero_mul]

lemma avg_eq [NeZero X] (F : ℤ → ℝ) :
    (𝔼 x : ZMod X, F x.val) = (∑ i ∈ range X, F i)/X := by
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,Ram.residue_sum]

theorem eval_pulse (C : ℝ) (hc : 0 ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ {A : Finset ℕ} {f : ℕ → ℝ},
    A ⊆ Icc 1 (limit X) → (∀ q ∈ A, |f q| ≤ C) →
      |(𝔼 x : ZMod X, pulse A f x.val ^ 2) - gram A f| ≤ ε := by
  filter_upwards [tiny C he] with X h
  intro _ A f hs hf
  have e := (pulse_calc hs hc hf X 0).trans h
  simp only [zero_add] at e
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (NeZero.pos X)
  rw [avg_eq (fun x => pulse A f x^2),div_sub' hx.ne',abs_div,abs_of_pos hx,
    div_le_iff₀ hx]
  exact e


end
end Linnik2.Skew.Band.Crown.Mean
end

end

/- CrownThin -/
section
/- RowPeriodic -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma Short_period {T : ℕ} {D : ℝ} (hf : ShortPoly R D F) (ht : ∀ d ∈ Icc 1 R, d ∣ T) :
    Function.Periodic F (T:ℤ) := by
  obtain ⟨a,rfl,_⟩ := hf
  intro n
  refine sum_congr rfl fun d hd => ?_
  simp only [dvd_add_left (Int.natCast_dvd_natCast.mpr (ht d hd))]

def coeff (q d : ℕ) : ℝ :=
  if d ∣ q then (ArithmeticFunction.moebius (q/d):ℝ) * d else 0

lemma div_ram {q : ℕ} (hq : q ∈ Icc 1 R) (n : ℤ) :
    (ramSum q n.natAbs : ℝ) = series R (coeff q) n := by
  obtain ⟨hp,hR⟩ := mem_Icc.mp hq
  have he : (q.gcd n.natAbs).divisors = (Icc 1 R).filter (fun d => d ∣ q ∧ d ∣ n.natAbs) := by
    ext d
    have hg := Nat.gcd_pos_of_pos_left n.natAbs hp
    rw [Nat.mem_divisors,mem_filter,mem_Icc,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hp,(Nat.le_of_dvd hp h.1.1).trans hR⟩,h.1⟩,
      fun h => ⟨h.2,hg.ne'⟩⟩
  rw [ramSum,he,sum_filter,Int.cast_sum,series]
  refine sum_congr rfl fun d _ => ?_
  simp only [Int.natCast_dvd]
  by_cases a : d ∣ q <;> by_cases b : d ∣ n.natAbs <;> simp [coeff,a,b]

theorem ram_poly {S : Finset ℕ} (hs : S ⊆ Icc 1 R) (w : ℕ → ℝ)
    {B : ℝ} (hb : 0 ≤ B) (hw : ∀ q ∈ S, |w q| ≤ B) :
    ShortPoly R (R*(B*R)) (fun n => ∑ q ∈ S, w q * (ramSum q n.natAbs:ℝ)) := by
  refine ⟨fun d => ∑ q ∈ S, w q * coeff q d,?_,?_⟩
  · funext n
    calc
      _ = ∑ q ∈ S, w q * series R (coeff q) n :=
        sum_congr rfl fun q hq => by rw [div_ram (hs hq)]
      _ = _ := by
        simp only [series,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun d _ => by by_cases h : (d:ℤ) ∣ n <;> simp [h]
  · intro d hd
    have hc : S.card ≤ R := (card_le_card hs).trans (by simp)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _q ∈ S, B*(R:ℝ) := by
        refine sum_le_sum fun q hq => ?_
        rw [abs_mul]
        refine mul_le_mul (hw q hq) ?_ (abs_nonneg _) hb
        unfold coeff
        split
        · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
          have ha : |(ArithmeticFunction.moebius (q/d):ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          exact (mul_le_of_le_one_left (Nat.cast_nonneg _) ha).trans
            (Nat.cast_le.mpr (mem_Icc.mp hd).2)
        · rw [abs_zero]; positivity
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowDiagonal -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

theorem Paired.diag (h : Paired X F) (H : Large X) (hc : mass X ≤ 2*log X) :
    realBulk X (trim F) ≤ (160*3^16) * X * log X^18 := by
  have h0 : 1 ≤ log X := by linarith [H.log]
  have hx := H.pos
  have hh : 1 + log (↑(5*X:ℕ)) ≤ 3 * log X := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ)),H.log]
  have hh' := log_natCast_nonneg (5*X)
  refine (h.bulk H hc).trans ?_
  calc
    _ ≤ 2 * (((5*X:ℕ):ℝ)*(3*log X)^16 * (4*log X)^2) := by gcongr
    _ = _ := by push_cast; ring

theorem fixed_diag {D : ℝ} (h : ShortPoly R D F) (H : Large X) :
    realBulk X F ≤ (11 * (R*D)^2) * X * log X^18 := by
  obtain ⟨a,rfl,ha⟩ := h
  have hd : (∑ j ∈ Icc 1 R, |a j|) ≤ R*D := by
    refine (sum_le_sum ha).trans ?_
    simp
  have hp : 0 ≤ ∑ j ∈ Icc 1 R, |a j| := sum_nonneg fun _ _ => abs_nonneg _
  refine (series_bulk R X a H.pos).trans ?_
  calc
    _ ≤ 11*X*(R*D)^2 := by gcongr
    _ = (11*(R*D)^2)*X := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [H.log]))

theorem diagonal (R : ℕ) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {F W : ℤ → ℝ}, Paired X F → ShortPoly R D W →
      realBulk X (trim F) + realBulk X W ≤ C * X * log X^18 := by
  refine ⟨160*3^16 + 11*(R*D)^2,by positivity,?_⟩
  filter_upwards [large,cheap] with X H hc
  intro F W hf hw
  rw [add_mul,add_mul]
  exact add_le_add (hf.diag H hc) (fixed_diag hw H)


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowCompare -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma long_enough (R : ℕ) : ∀ᶠ X : ℕ in atTop,
    R ≤ length X ∧ (R:ℝ) ≤ (X:ℝ)^(0.125:ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num [size,a] : (0:ℝ) < size a)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (R:ℝ),large] with X he H
  change (R:ℝ) ≤ (X:ℝ)^size a at he
  have hx := H.pos
  refine ⟨le_trans ?_ H.lengths.2.2,he.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hx) (by norm_num [size,a]))⟩
  rw [Real.rpow_def_of_pos (by positivity),mul_comm] at he
  exact Nat.le_floor he

def Loose (X : ℕ) (C : ℝ) (F : ℤ → ℝ) :=
  ShortPoly (length X) (C*(X:ℝ)^(0.000001:ℝ)) F

theorem two_polys (R : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ {F W : ℤ → ℝ},
      Paired X F → ShortPoly R D W → Loose X B F ∧ Loose X B W := by
  obtain ⟨A,hA,ha⟩ := coefficients
  refine ⟨A+D,le_add_of_le_of_nonneg hA hD,?_⟩
  filter_upwards [ha,long_enough R,large] with X he hl H
  intro F W hf hw
  refine ⟨(he F hf).weaken (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD)
    (by positivity)),(Short_extend hw hD hl.1).weaken ?_⟩
  exact (le_add_of_nonneg_left (zero_le_one.trans hA)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
      (by exact_mod_cast H.pos) (by norm_num)))

theorem term_cross (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    (R : ℕ) (D B : ℝ) (hr : 2 ≤ R) (hd : 1 ≤ D) (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ} {F W : ℤ → ℝ},
      Loose X B F → ShortPoly R D W → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap w X T h F W‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨K,hK,hk⟩ := cross w hw
  refine ⟨B*D*K,by positivity,?_⟩
  filter_upwards [hk,large,long_enough R] with X e H ht
  intro T h F W hf hW hh ha hT hm
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast H.pos
  have hp := zero_lt_one.trans_le hx
  refine (e hh ha H.level ht.2 hr ht.1 hT (fun d hd' =>
    hm d (Icc_subset_Icc le_rfl H.length_le hd')) (by positivity) (by positivity) hf hW).trans ?_
  calc
    _ = B*D*K*((X:ℝ)^(0.000001:ℝ)*(X:ℝ)^(0.999997:ℝ)) := by ring
    _ ≤ _ := by
      rw [←Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
        (by norm_num)) (by positivity)


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowReady -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

def GoodStep (X : ℕ) (h : ℤ) := h ≠ 0 ∧ (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)

def Ready (w : 𝓢(ℝ,ℂ)) (X T : ℕ) (F W : ℤ → ℝ) (E : ℝ) : Prop :=
  ∀ h : ℤ, GoodStep X h →
    ‖gap w X T h F F‖ ≤ E ∧ ‖gap w X T h F W‖ ≤ E ∧ ‖gap w X T h W W‖ ≤ E ∧
    |realPair w X (trim F) W h - realPair w X F W h| ≤ E ∧
    |realPair w X (trim F) (trim F) h - realPair w X F F h| ≤ E

theorem ready (hu : Shape u) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    (hw' : ∀ x : ℝ, |(w x).re| ≤ 1) (R : ℕ) (D : ℝ) (hr : 2 ≤ R) (hd : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {F W : ℤ → ℝ},
      IsRow u X F → ShortPoly R D W → 1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      Function.Periodic F (T:ℤ) ∧ Function.Periodic W (T:ℤ) ∧
      Ready w X T F W (C*(X:ℝ)^(0.999999:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := two_polys R D (zero_le_one.trans hd)
  obtain ⟨C,hC,hc⟩ := term_cross w hw R D B hr hd hB
  obtain ⟨Y,hY,hy⟩ := shifted_row hu w hw
  let E := C + Y + (B^2+B^2)
  have hc' : C ≤ E := by unfold E; linarith [sq_nonneg B]
  have hy' : Y ≤ E := by unfold E; linarith [sq_nonneg B]
  have ht' : B^2+B^2 ≤ E := by unfold E; linarith
  have h1 : B^2 ≤ E := (le_add_of_nonneg_right (sq_nonneg B)).trans ht'
  refine ⟨E,hC.trans_le hc',?_⟩
  filter_upwards [hb,hc,hy,large] with X e k y H
  intro T F W hf hw₀ hT hm
  obtain ⟨a,b⟩ := e (hf.paired H hu) hw₀
  have he (d) (hd' : d ∈ Icc 1 (length X)) := hm d (Icc_subset_Icc le_rfl H.length_le hd')
  refine ⟨Short_period a he,Short_period b he,?_⟩
  rintro h ⟨hh,ha⟩
  obtain ⟨e₁,e₂⟩ := trim_large H.pos H.level hB a b hh ha hw'
  have mul {q : ℝ} (h : q ≤ E) := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (X:ℝ)^(0.999999:ℝ) by positivity)
  exact ⟨(y hf hh ha hT hm).trans (mul hy'),(k a hw₀ hh ha hT hm).trans (mul hc'),
    (k b hw₀ hh ha hT hm).trans (mul hc'),e₁.trans (mul h1),e₂.trans (mul ht')⟩


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowPairs -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap BigOperators
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight
variable {C E L B A : ℝ} {W : ℤ → ℝ} {T Y : ℕ} {w : 𝓢(ℝ,ℂ)} {d : ℕ} {c : ℤ}

lemma cast_gap (hw : Window w L) (hx : 1 ≤ X) (T : ℕ) (F G : ℤ → ℝ) (h : ℤ) :
    |pair w X F G 0 h - (X:ℝ)*RowWeight.mass w*crt T F G 0 h| ≤ ‖gap w X T h F G‖ := by
  refine (pair_cast hw hx F G h (crt T F G 0 h)).trans_eq ?_
  simp only [gap,crt,add_zero]

lemma bridge {x y z : ℝ} (h₁ : |x-y| ≤ E) (h₂ : |y-z| ≤ E) : |x-z| ≤ 2*E :=
  (abs_sub_le _ y _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

theorem Ready.pairs (hr : Ready w X T F W E)
    (hw : Window w L) (hx : 1 ≤ X) (ht : 1 ≤ T)
    (he : 0 ≤ E) (ha : 0 ≤ A) (ha' : 2*A ≤ (X:ℝ)^(0.0627:ℝ))
    (hper : Function.Periodic F (T:ℤ)) (hper' : Function.Periodic W (T:ℤ))
    (hb : realBulk X (trim F) + realBulk X W ≤ B)
    (a b : ℤ) (hsa : (a.natAbs:ℝ) ≤ A) (hsb : (b.natAbs:ℝ) ≤ A) :
    pair w X (trim F-W) (trim F-W) a b ≤
      (X:ℝ)*RowWeight.mass w*(if a = b then 0 else crt T (F-W) (F-W) a b) +
      4*(2*E + L*A/X*(2*B)) + 2*B*(if a = b then (1:ℝ) else 0) := by
  refine pair_estimate hw hx ht (by positivity) ha ha' hper hper' hb ?_ ?_ a b hsa hsb
  · intro h h₀ h₁
    obtain ⟨hff,_,_,_,e⟩ := hr h ⟨h₀,h₁⟩
    have h₂ := (abs_le.mp (bridge e ((cast_gap hw hx T F F h).trans hff))).2
    exact sub_le_iff_le_add'.mp h₂
  · intro h h₀ h₁
    obtain ⟨_,hfw,hww,e,_⟩ := hr h ⟨h₀,h₁⟩
    exact ⟨bridge e ((cast_gap hw hx T F W h).trans hfw),
      ((cast_gap hw hx T W W h).trans hww).trans (by linarith)⟩


end
end Linnik2.Skew.Band.Crown.Mean
end

end

/- CrownSpectrum -/
section
/- RowErrors -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

def glitch (E L B : ℝ) (X : ℕ) :=
  4*(2*(E*(X:ℝ)^(0.999999:ℝ)) +
    L*((X:ℝ)^(0.0627:ℝ)/2)/(X:ℝ)*(2*(B*X*log X^18)))/X

theorem fades (E L B : ℝ) :
    Tendsto (glitch E L B) atTop (𝓝 0) := by
  have he := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.000001)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (isLittleO_log_rpow_rpow_atTop ((18:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 0.9373)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Function.comp_def,Real.rpow_natCast] at he hh
  have ht := (he.const_mul (8*E)).add (hh.const_mul (4*L*B))
  rw [mul_zero,mul_zero,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hx
  have hp : 0 < (X:ℝ) := by positivity
  have h₁ : (X:ℝ)^(0.999999:ℝ) = (X:ℝ)^(-(0.000001:ℝ)) * X := by
    rw [show (0.999999:ℝ) = -0.000001+1 by norm_num,rpow_add hp,rpow_one]
  have h₂ : (X:ℝ)^(0.0627:ℝ) = X/(X:ℝ)^(0.9373:ℝ) := by
    rw [show (0.0627:ℝ) = 1-0.9373 by norm_num,rpow_sub hp,rpow_one]
  dsimp only [glitch]
  rw [h₁,h₂]
  field_simp
  ring


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowMix -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
lemma limit_levels (H : Large X) : smoothLength X ≤ limit X ∧ limit X ^ 2 ≤ X := by
  constructor
  · refine Nat.le_succ_of_le (Nat.floor_mono (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _))))
    norm_num [size,a]
  · have hx : 1 ≤ (X:ℝ) := by exact_mod_cast H.pos
    have he := ceiling_size H.pos H.log (show (0:ℝ) ≤ 0.4993 by norm_num)
    refine Nat.cast_le (α:=ℝ) |>.mp ?_
    rw [Nat.cast_pow,sq]
    refine (mul_self_le_mul_self (Nat.cast_nonneg _) he).trans ?_
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_self_of_one_le hx (by norm_num)

lemma Controlled.form (hf : Controlled S F) (hr : 2 ≤ R) (h : S ≤ R) :
    ∃ f : ℝ → ℝ, (∀ x, |f x| ≤ 1) ∧ (∀ x : ℝ, 1 ≤ x → f x = 0) ∧
      ∀ n : ℤ, Bsum f R n.natAbs = F n := by
  obtain ⟨M,f,hm,hf',rfl⟩ := hf
  have hs : M ⊆ Ico 1 R := hm.trans (Ico_subset_Ico_right h)
  refine ⟨pack R M f,?_,pack_zero _ _ _,pack_sum hr hs f⟩
  intro x
  unfold pack
  split
  · rename_i hh; exact hf' _ hh.2
  · norm_num

def half (f g : ℝ → ℝ) (s : ℝ) (t : ℝ) := (f t + s*g t)/2

lemma half_bound {f g : ℝ → ℝ} {s : ℝ} (hs : |s| ≤ 1) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    ∀ x, |half f g s x| ≤ 1 := by
  intro x
  rw [half,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_mul hs (hg x) (abs_nonneg _) zero_le_one
  linarith [hf x]

lemma half_sum (f g : ℝ → ℝ) (R n : ℕ) (s : ℝ) :
    Bsum (half f g s) R n = (Bsum f R n + s*Bsum g R n)/2 := by
  simp only [Bsum,Finset.mul_sum,← sum_add_distrib,sum_div]
  exact sum_congr rfl fun q _ => by unfold half; ring


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowSpectrum -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (shapeCoeff square_expansion coeff_bound)
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
def Spectrum (X : ℕ) (C : ℝ) (F : ℤ → ℝ) : Prop :=
  ∃ (s : Finset ℕ) (w : ℕ → ℝ), s ⊆ (Icc 1 X).filter Squarefree ∧
    (∀ q ∈ s, |w q| ≤ C * 3 ^ q.primeFactors.card / (q.totient:ℝ)) ∧
    ∀ n : ℤ, F n = ∑ q ∈ s, w q * (ramSum q n.natAbs:ℝ)

theorem spectrum :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ} {F : ℤ → ℝ}, Large X → Paired X F → Spectrum X C F := by
  obtain ⟨C,hC,h⟩ := coeff_bound
  refine ⟨2*C,by positivity,?_⟩
  intro X V H hv
  obtain ⟨F,G,hf,hg,rfl⟩ := hv
  obtain ⟨hs,hr⟩ := limit_levels H
  have hr' := H.lengths.2.1.trans H.length_le
  obtain ⟨f,hf₁,hf₀,ef⟩ := hf.form H.lower le_rfl
  obtain ⟨g,hg₁,hg₀,eg⟩ := hg.form H.lower hs
  let w (s : ℝ) := shapeCoeff (half f g s) X (limit X)
  refine ⟨(Icc 1 (limit X ^ 2)).filter Squarefree,fun q => w 1 q - w (-1) q,
    filter_subset_filter _ (Icc_subset_Icc_right hr),?_,?_⟩
  · intro q hq
    have h' (s : ℝ) (he : |s| ≤ 1) :
        |w s q| ≤ C * 3 ^ q.primeFactors.card / (q.totient:ℝ) :=
      h H.lower hr' (half_bound he hf₁ hg₁) q (mem_Icc.mp (mem_filter.mp hq).1).1
    exact (abs_sub _ _).trans ((add_le_add (h' 1 (by norm_num)) (h' (-1) (by norm_num))).trans_eq
      (by ring))
  · intro n
    have hzero (s x : ℝ) (hx : 1 ≤ x) : half f g s x = 0 := by simp [half,hf₀ _ hx,hg₀ _ hx]
    simp only [w,sub_mul,sum_sub_distrib,← square_expansion X H.lower (hzero _),
      half_sum,ef n,eg n,normalize,Pi.mul_apply]
    ring


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowProject -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
variable {C : ℝ} {W : ℤ → ℝ}

def Residual (X Y : ℕ) (C : ℝ) (F : ℤ → ℝ) : Prop :=
  ∃ (s : Finset ℕ) (w : ℕ → ℝ), s ⊆ (Icc 1 X).filter (fun q => Squarefree q ∧ Y < q) ∧
    (∀ q ∈ s, |w q| ≤ C * 3 ^ q.primeFactors.card / (q.totient:ℝ)) ∧
    ∀ n : ℤ, F n = ∑ q ∈ s, w q * (ramSum q n.natAbs:ℝ)

def projCost (R : ℕ) (C : ℝ) := R * ((1+C*3^R)*R)

lemma cost_one (hr : 1 ≤ R) (hc : 0 < C) : 1 ≤ projCost R C := by
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  exact one_le_mul_of_one_le_of_one_le hr'
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) hr')

lemma nfactor {q : ℕ} (hp : 1 ≤ q) (hr : q ≤ R) : q.primeFactors.card ≤ R := by
  have : q.primeFactors ⊆ Icc 1 R := by
    intro p h
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).pos,
      (Nat.le_of_dvd hp (Nat.dvd_of_mem_primeFactors h)).trans hr⟩
  simpa using card_le_card this

theorem Spectrum.project (h : Spectrum X C F) (hc : 0 < C) {Y : ℕ} (hr : Y ≤ R) :
    ∃ W : ℤ → ℝ, ShortPoly R (projCost R C) W ∧ Residual X Y C (F-W) := by
  obtain ⟨s,w,hs,hw,hf⟩ := h
  let t := s.filter (· ≤ Y)
  have ht : t ⊆ Icc 1 R := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (hs ha)).1).1,hb.trans hr⟩
  have hp (q : ℕ) (hq : q ∈ t) : |w q| ≤ 1+C*3^R := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (ht hq)
    have hφ : 1 ≤ (q.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr h1)
    refine (hw q (mem_filter.mp hq).1).trans ?_
    refine (div_le_self (by positivity) hφ).trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (nfactor h1 h2)) hc.le).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨_,ram_poly ht w (by positivity : 0 ≤ 1+C*3^R) hp,
    s.filter (fun p => ¬p ≤ Y),w,?_,fun q hq => hw q (mem_filter.mp hq).1,?_⟩
  · intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    obtain ⟨ha',hc'⟩ := mem_filter.mp (hs ha)
    exact mem_filter.mpr ⟨ha',hc',lt_of_not_ge hb⟩
  · intro n
    rw [Pi.sub_apply,hf,← sum_filter_add_sum_filter_not _ (fun q => q ≤ Y)]
    exact add_sub_cancel_left _ _


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowCrt -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight GBLin.RowTail GBLin.ShiftSel.Row
variable {C : ℝ} {W : ℤ → ℝ} {T Y : ℕ}

theorem Residual.crt_le (h : Residual X Y C F) (ht : 1 ≤ T) (hm : ∀ q ∈ Icc 1 X, q ∣ T)
    (a b : ℤ) :
    (if a = b then 0 else crt T F F a b) ≤ C^2 * tail X Y (a-b) := by
  by_cases hne : a = b
  · simp [hne,tail]
  obtain ⟨s,w,hs,hw,hf⟩ := h
  have hh : ∀ q ∈ s, q ∣ T := fun _ hq => hm _ (mem_filter.mp (hs hq)).1
  have he : crt T F F a b = corr T F a b := by rw [crt,corr,one_div,div_eq_mul_inv,mul_comm]
  rw [ite_eq_right hne,he,diagonalize ht hh w hf,tail,ite_eq_right (sub_ne_zero.mpr hne),mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun q hq => ?_
  have e : w q ^ 2 ≤ (C * 3 ^ q.primeFactors.card / (q.totient:ℝ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw q hq) 2
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg (w q))).trans
    ((mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans_eq ?_)
  rw [div_pow,mul_pow,←pow_mul, mul_comm q.primeFactors.card, pow_mul]
  norm_num
  ring

theorem period_exists (X : ℕ) : ∃ T : ℕ, 1 ≤ T ∧ (∀ q ∈ Icc 1 X, q ∣ T) :=
  ⟨X.factorial,Nat.factorial_pos _,fun _ hq =>
    Nat.dvd_factorial (mem_Icc.mp hq).1 (mem_Icc.mp hq).2⟩


end
end Linnik2.Skew.Band.Crown.Mean
end

end

/- CrownMean -/
section
/- RowAvg -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap BigOperators
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight
variable {C E L B A : ℝ} {W : ℤ → ℝ} {T Y : ℕ} {w : 𝓢(ℝ,ℂ)} {d : ℕ} {c : ℤ}

open GBLin.RowTail
variable {ι : Type} [Fintype ι]

def wash (a : ι → ℤ) (F : ℤ → ℝ) (n : ℤ) := 𝔼 i, F (n+a i)

def ms (X : ℕ) (F : ℤ → ℝ) := 1/(X:ℝ) * ∑ n ∈ Icc (1:ℤ) X, F n ^ 2

def atom (a : ι → ℤ) := 𝔼 i, 𝔼 j, if a i = a j then (1:ℝ) else 0

def leakage (X Y : ℕ) (a : ι → ℤ) := 𝔼 i, 𝔼 j, tail X Y (a i - a j)

theorem mean_estimate [Nonempty ι] (hx : 1 ≤ X) (ht : 1 ≤ T) (hm : ∀ q ∈ Icc 1 X, q ∣ T)
    (hw : Window w L) (he : 0 < E) (a : ι → ℤ)
    (ha : ∀ i, ((a i).natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)/2)
    (hp : Function.Periodic F (T:ℤ)) (hp' : Function.Periodic W (T:ℤ))
    (hr : Ready w X T F W (E*(X:ℝ)^(0.999999:ℝ)))
    (hb : realBulk X (trim F) + realBulk X W ≤ B * X * log X^18)
    (hg : Residual X Y C (F-W)) :
    ms X (wash a (trim F-W)) ≤
      RowWeight.mass w * (C^2 * leakage X Y a) + glitch E L B X + (2*B)*log X^18 * atom a := by
  have ha' : 2*((X:ℝ)^(0.0627:ℝ)/2) ≤ (X:ℝ)^(0.0627:ℝ) := by linarith
  have hh := average_le_cut hw hx ht a (trim F-W) (F-W) (fun i j =>
    hr.pairs hw hx ht (by positivity) (by positivity) ha' hp hp' hb _ _ (ha i) (ha j))
  refine hh.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (mass_nonneg hw))
    le_rfl) (le_of_eq ?_))
  · simp only [leakage,mul_expect]
    exact expect_le_expect fun i _ => expect_le_expect fun j _ => hg.crt_le ht hm (a i) (a j)
  · unfold atom
    congr 1
    have : 0 < (X:ℝ) := by positivity
    field_simp


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowWash -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (Word march span span_grows span_size diffuse repeated)
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap BigOperators
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight
variable {C E L B A : ℝ} {W : ℤ → ℝ} {T Y : ℕ} {w : 𝓢(ℝ,ℂ)} {d : ℕ} {c : ℤ}

abbrev Walker (d X : ℕ) := Word (span d X) 20
def jump (d : ℕ) (c : ℤ) (X : ℕ) : Walker d X → ℤ := march d c 0

theorem wash_row (hu : Shape u) (hd : 0 < d) (hc : c ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∃ D : ℝ, 2 ≤ R ∧ 1 ≤ D ∧
      ∀ᶠ X : ℕ in atTop, ∀ {F : ℤ → ℝ}, IsRow u X F →
        ∃ W : ℤ → ℝ, ShortPoly R D W ∧ ms X (wash (jump d c X) (trim F-W)) ≤ ε := by
  obtain ⟨w,L,hw⟩ := window_exists
  obtain ⟨C,hC,hc'⟩ := spectrum
  have hm := mass_nonneg hw
  let δ := (ε/3)/(RowWeight.mass w*C^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hy⟩ := diffuse hd hc hδ
  let R := Y+1
  have hr : 2 ≤ R := Nat.succ_le_succ hY
  let D := projCost R C
  have hD : 1 ≤ D := cost_one (by omega) hC
  obtain ⟨B,hB,hb⟩ := diagonal R D
  obtain ⟨E,hE,h⟩ := ready hu w hw.support (fun x => by rw [abs_of_nonneg (hw.nn _)]; exact hw.le _)
    R D hr hD
  have h₀ : 0 < ε/3 := by positivity
  refine ⟨R,D,hr,hD,?_⟩
  filter_upwards [large,hy,hb,h,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1,repeated hd hc (show 0 < 2*B by positivity) h₀,
    (fades E L B).eventually_le_const h₀] with X H h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro F hf
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨T,ht,ht'⟩ := period_exists X
  have hp := hf.paired H hu
  obtain ⟨W,hw',hg⟩ := (hc' H hp).project hC (Nat.le_succ Y)
  refine ⟨W,hw',?_⟩
  obtain ⟨e,e',r⟩ := h₃ hf hw' ht ht'
  refine (mean_estimate H.pos ht ht' hw hE (jump d c X) h₄ e e' r (h₂ hp hw') hg).trans ?_
  have hl : leakage X Y (jump d c X) ≤ δ := h₁ X
  have ha : 2*B*log X^18 * atom (jump d c X) ≤ ε/3 := h₆
  have hh : RowWeight.mass w * (C^2 * leakage X Y (jump d c X)) ≤ ε/3 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  linarith only [ha,hh,h₇]


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RimCycles -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}

def rep (x : ZMod X) : ℤ := (x.val:ℤ)+1

lemma in_rep [NeZero X] (x : ZMod X) : rep x ∈ Icc (1:ℤ) X := by
  unfold rep
  have := ZMod.val_lt x
  rw [mem_Icc]
  omega

lemma rep_cast [NeZero X] (x : ZMod X) : ((rep x:ℤ):ZMod X) = x+1 := by
  simp [rep]

lemma rep_sum [NeZero X] (F : ℤ → ℝ) :
    (∑ x : ZMod X, F (rep x)) = ∑ n ∈ Icc (1:ℤ) X, F n := by
  refine sum_bij (fun x _ => rep x) (fun x _ => in_rep x) ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ h
    exact ZMod.val_injective X (Int.ofNat_inj.mp (add_right_cancel h))
  intro z hz
  obtain ⟨hl,hu⟩ := mem_Icc.mp hz
  refine ⟨(↑(z-1).toNat : ZMod X),mem_univ _,?_⟩
  rw [rep,ZMod.val_natCast_of_lt (by omega : (z-1).toNat < X)]
  omega

lemma rep_ms [NeZero X] (F : ℤ → ℝ) :
    (𝔼 x : ZMod X, F (rep x)^2) = ms X F := by
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,rep_sum (fun i => F i^2),ms]
  simp [div_eq_mul_inv,mul_comm]

def jumpMean (a : ι → ℤ) (g : ZMod X → ℝ) (x : ZMod X) := 𝔼 i, g (x-a i)
def rewind (a : ι → ℤ) (F : ℤ → ℝ) (x : ZMod X) :=
  𝔼 i, F (((rep x+a i:ℤ):ZMod X).val)

theorem pull_jump [NeZero X] (a : ι → ℤ) (F : ℤ → ℝ) (g : ZMod X → ℝ) :
    (𝔼 x : ZMod X, F x.val * jumpMean a g x) =
      𝔼 x : ZMod X, rewind a F x * g (x+1) := by
  simp only [jumpMean,rewind,mul_expect,expect_mul]
  rw [expect_comm,expect_comm (f:=fun (x : ZMod X) (i : ι) =>
    F (((rep x+a i:ℤ):ZMod X).val) * g (x+1))]
  refine expect_congr rfl fun i _ => ?_
  symm
  exact Fintype.expect_equiv (Equiv.addRight (1+(a i:ZMod X))) _ _ fun x => by
    simp [rep_cast]


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RimBoundary -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}

def edge (X r : ℕ) := Icc (1:ℤ) r ∪ Icc ((X:ℤ)-r) X

lemma edge_card (X r : ℕ) : (edge X r).card ≤ 2*r+1 := by
  refine (card_union_le _ _).trans ?_
  rw [Int.card_Icc,Int.card_Icc]
  omega

lemma edge_avg [NeZero X] (r : ℕ) (hC : 0 ≤ C) :
    (𝔼 x : ZMod X, if rep x ∈ edge X r then C else 0) ≤ ((2*(r:ℝ)+1)*C)/X := by
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,
    rep_sum (fun z => if z ∈ edge X r then C else 0),←sum_filter,sum_const,nsmul_eq_mul]
  have h := card_le_card (show (Icc (1:ℤ) X).filter (· ∈ edge X r) ⊆ edge X r from
    fun _ e => (mem_filter.mp e).2)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast h.trans (edge_card X r)) hC) (by positivity)

lemma cast_interior {z : ℤ} (hl : 0 < z) (hu : z < X) :
    F (↑((z:ZMod X).val)) = trim F z := by
  have h : (z : ZMod X) = (z.toNat : ZMod X) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg hl.le]
  rw [h,ZMod.val_natCast_of_lt (by omega : z.toNat < X),Int.toNat_of_nonneg hl.le,trim,
    ite_eq_right hl.ne']

lemma near [NeZero X] [Nonempty ι] (hf : ∀ z, |F z| ≤ C)
    (ha : ∀ i, (a i).natAbs ≤ r) (x : ZMod X) :
    |rewind a F x - wash a (trim F) (rep x)| ≤
      if rep x ∈ edge X r then 2*C else 0 := by
  rw [rewind,wash,←expect_sub_distrib]
  apply (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro i _
  split
  · refine (abs_sub _ _).trans ?_
    linarith only [hf (((rep x+a i:ℤ):ZMod X).val),
      (trim_abs F (rep x+a i)).trans (hf _)]
  · next hn =>
    have hi := mem_Icc.mp (in_rep x)
    simp only [edge,mem_union,mem_Icc] at hn
    have := ha i
    have hl : 0 < rep x + a i := by omega
    have hu : rep x + a i < X := by omega
    rw [cast_interior (F:=F) hl hu,sub_self,abs_zero]


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RimZero -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}

variable [NeZero X]

def avgClass (T : ℕ) (g : ZMod X → ℝ) (x : ZMod X) :=
  𝔼 y : ZMod X, g (x+(T:ZMod X)*y)
def Centered (T : ℕ) (g : ZMod X → ℝ) := ∀ x, avgClass T g x = 0

lemma periodic_rep (ht : T ∣ X) (hw : Function.Periodic W (T:ℤ)) (x y : ZMod X) :
    W (rep (x+(T:ZMod X)*y)) = W (rep x) := by
  have he : ((rep (x+(T:ZMod X)*y) - rep x : ℤ):ZMod T) = 0 := by
    have hx : ((rep (x+(T:ZMod X)*y) - rep x : ℤ):ZMod X) = (T:ZMod X)*y := by
      rw [Int.cast_sub,rep_cast,rep_cast];abel
    have h := congrArg (ZMod.castHom ht (ZMod T)) hx
    simp only [map_intCast,map_mul,map_natCast,ZMod.natCast_self,zero_mul] at h
    exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨z,hz⟩ := he
  have h : rep (x+(T:ZMod X)*y) = rep x + z*T := by
    rw [mul_comm z];exact (sub_eq_iff_eq_add'.mp hz)
  rw [h]
  exact hw.int_mul z _

lemma Centered.orth (hc : Centered T g) (ht : T ∣ X) (hw : Function.Periodic W (T:ℤ)) :
    (𝔼 x : ZMod X, W (rep x) * g (x+1)) = 0 := by
  have h (y : ZMod X) : (𝔼 x : ZMod X, W (rep x) * g (x+1+(T:ZMod X)*y)) =
      (𝔼 x : ZMod X, W (rep x) * g (x+1)) :=
    Fintype.expect_equiv (Equiv.addRight ((T:ZMod X)*y)) _ _ fun x => by
      change _ = W (rep (x+(T:ZMod X)*y)) * g (x+(T:ZMod X)*y+1)
      rw [periodic_rep ht hw,add_right_comm x ((T:ZMod X)*y)]
  have hh := congrArg (fun f : ZMod X → ℝ => 𝔼 x, f x) (funext h)
  rw [expect_const univ_nonempty,expect_comm] at hh
  rw [←hh]
  apply expect_eq_zero
  intro x _
  rw [←mul_expect,show (𝔼 y : ZMod X, g (x+1+(T:ZMod X)*y)) = 0 from hc _,mul_zero]


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RimCross -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}

variable [NeZero X]

lemma ms_abs (h : ms X F ≤ ε^2) (he : 0 ≤ ε) :
    (𝔼 x : ZMod X, |F (rep x)|) ≤ ε := by
  apply le_of_sq_le_sq _ he
  have hh := expect_mul_sq_le_sq_mul_sq univ (fun x : ZMod X => |F (rep x)|) (fun _ => (1:ℝ))
  simpa only [mul_one,one_pow,sq_abs,expect_const univ_nonempty,rep_ms] using hh.trans
    (by simp only [one_pow,sq_abs,expect_const univ_nonempty,mul_one,rep_ms];exact h :
      _ ≤ ε^2)

lemma period_wash (a : ι → ℤ) (hw : Function.Periodic W (T:ℤ)) :
    Function.Periodic (wash a W) (T:ℤ) := by
  intro n
  apply expect_congr rfl
  intro i _
  rw [add_right_comm,hw _]

lemma undo_wash (a : ι → ℤ) (F W : ℤ → ℝ) (x : ℤ) :
    wash a F x - wash a W x = wash a (F-W) x := by
  simp only [wash,Pi.sub_apply,expect_sub_distrib]

lemma rim_abs [Nonempty ι] (hC : 0 ≤ C) (hf : ∀ z, |F z| ≤ C)
    (ha : ∀ i, (a i).natAbs ≤ r) (h : ms X (wash a (trim F-W)) ≤ ε^2) (he : 0 ≤ ε) :
    (𝔼 x : ZMod X, |rewind a F x - wash a W (rep x)|) ≤
      ((2*(r:ℝ)+1)*(2*C))/X + ε := by
  refine le_trans ?_ (add_le_add (edge_avg r (show 0 ≤ 2*C by positivity))
    (ms_abs h he))
  rw [←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [←undo_wash]
  exact (abs_sub_le _ (wash a (trim F) (rep x)) _).trans
    (add_le_add (near hf ha x) le_rfl)

theorem control [Nonempty ι] (hC : 0 ≤ C) (hf : ∀ z, |F z| ≤ C)
    (ha : ∀ i, (a i).natAbs ≤ r) (h : ms X (wash a (trim F-W)) ≤ ε^2) (he : 0 ≤ ε)
    (hc : Centered T g) (ht : T ∣ X) (hw : Function.Periodic W (T:ℤ))
    (hR : 0 ≤ R) (hg : ∀ x, |g x| ≤ R) :
    |𝔼 x : ZMod X, F x.val * jumpMean a g x| ≤
      (((2*(r:ℝ)+1)*(2*C))/X + ε) * R := by
  rw [pull_jump,←sub_zero (𝔼 x : ZMod X, rewind a F x * g (x+1)),←hc.orth ht (period_wash a hw),
    ←expect_sub_distrib]
  refine (abs_expect_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (rim_abs hC hf ha h he) hR))
  rw [expect_mul]
  exact expect_le_expect fun x _ => by
    rw [←sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RimSmall -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}

def radius (X : ℕ) := ⌊(X:ℝ)^(0.0627:ℝ)/2⌋₊
def capX (C : ℝ) (X : ℕ) := length X * (C*(X:ℝ)^(0.000001:ℝ))

lemma capX_nonneg (X : ℕ) (hC : 0 ≤ C) : 0 ≤ capX C X := by
  unfold capX
  positivity

lemma rim_small (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((2*(radius X:ℝ)+1)*(2*capX C X))/X ≤ ε := by
  have hl := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.312499)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,hl.eventually_ge_atTop (4*C/ε)] with X H h
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr H.pos
  have hu : 1 ≤ (X:ℝ)^(0.0627:ℝ) := one_le_rpow (by exact_mod_cast H.pos) (by norm_num)
  have hr : 2*(radius X:ℝ)+1 ≤ 2*(X:ℝ)^(0.0627:ℝ) := by
    have ha : (radius X:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)/2 := Nat.floor_le (by positivity)
    linarith only [hu,ha]
  have hd : 4*C ≤ (X:ℝ)^(0.312499:ℝ)*ε := (div_le_iff₀ he).mp h
  rw [div_le_iff₀ hp,capX]
  calc
    _ ≤ (2*(X:ℝ)^(0.0627:ℝ))*(2*((X:ℝ)^(0.6248:ℝ)*(C*(X:ℝ)^(0.000001:ℝ)))) := by
      have hh := H.level
      gcongr
    _ = 4*C*((X:ℝ)^(0.687501:ℝ)) := by
      rw [show (0.687501:ℝ) = 0.0627+(0.6248+0.000001) by norm_num,rpow_add hp,rpow_add hp]
      ring
    _ ≤ (X:ℝ)^(0.312499:ℝ)*ε*(X:ℝ)^(0.687501:ℝ) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by
      rw [mul_comm _ ε,mul_assoc,←rpow_add hp,show (0.312499:ℝ)+0.687501 = 1 by norm_num,rpow_one]


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RimTest -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (span span_grows span_size)
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}
variable {d K : ℕ} {c : ℤ}

def covers (K T : ℕ) : Prop := ∀ q ∈ Icc 1 K, q ∣ T

theorem row_test (hu : Shape u) (hd : 0 < d)
    (hc : c ≠ 0) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ} {F : ℤ → ℝ}
      {g : ZMod X → ℝ} {R : ℝ}, IsRow u X F → T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, F x.val * jumpMean (jump d c X) g x| ≤ ε*R := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨K,D,_,_,h⟩ := wash_row hu hd hc (pow_pos hh 2)
  obtain ⟨C,hC,hc'⟩ := coefficients
  have hp := zero_lt_one.trans_le hC
  refine ⟨K,?_⟩
  filter_upwards [large,h,hc',rim_small hp hh,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1] with X H ha h' he' hs hg
  intro _ T F g R hF ht hT h₁ hR h₂
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨W,hw,hw'⟩ := ha hF
  have hf : ∀ z, |F z| ≤ capX C X := (h' F (hF.paired H hu)).eval (by positivity)
  have hj (i : Walker d X) : (jump d c X i).natAbs ≤ radius X := Nat.le_floor (hs i)
  refine (control (capX_nonneg X hp.le) hf hj hw' hh.le h₁ ht (Short_period hw hT) hR h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he']) hR


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RimBlend -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}
variable {d K : ℕ} {c : ℤ}

theorem triangle [NeZero X] (hx : 1 ≤ X)
    (h : ∀ F, IsRow u X F → |𝔼 x : ZMod X, F x.val * g x| ≤ C) :
    |𝔼 x : ZMod X, blend 124 X u x.val * g x| ≤ 621*C := by
  have h₀ := h _ (Or.inl rfl)
  have hs : (∑ i ∈ range 124, |weight i * (𝔼 x : ZMod X, normalize X (rowSeries u i X) x.val * g x)|)
      ≤ 620*C := by
    calc
      _ ≤ ∑ _i ∈ range 124, 5*C := sum_le_sum fun i hi => by
        rw [abs_mul,abs_of_nonneg (weight_ok i).1]
        exact mul_le_mul (weight_ok i).2 (h _ (Or.inr ⟨i,mem_range.mp hi,rfl⟩))
          (abs_nonneg _) (by norm_num)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];push_cast;ring
  have he (z : ZMod X) := blend_eq (j:=124) le_rfl hx u z.val
  simp only [he,add_mul,sum_mul,mul_assoc (weight _),expect_add_distrib,expect_sum_comm,
    ←mul_expect]
  exact (abs_add_le _ _).trans ((add_le_add h₀ ((abs_sum_le_sum_abs _ _).trans hs)).trans_eq
    (by ring))

theorem blend_test (hu : Shape u) (hd : 0 < d)
    (hc : c ≠ 0) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, blend 124 X u x.val * jumpMean (jump d c X) g x| ≤ ε*R := by
  obtain ⟨K,h⟩ := row_test hu hd hc (by positivity : 0 < ε/621)
  refine ⟨K,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X hX hx
  intro _ T g R ht hc h₁ hR h₂
  exact (triangle hx
    (fun _ hf => hX hf ht hc h₁ hR h₂)).trans_eq (by ring)


end
end Linnik2.Skew.Band.Crown.Mean
end

end

/- CrownLocal -/
section
/- GramPaint -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

variable {w M : ℕ} {l s : (ZMod w)ˣ}
open Ram

def paint (l : (ZMod w)ˣ) (i : ℤ) : ℝ := if (i:ZMod w) = ↑l then 1 else 0

lemma paint_cycle (l : (ZMod w)ˣ) : Cycle w (paint l) := by
  intro x y e
  rw [paint,paint,e]

lemma unit_reduce (hd : w ∣ M) {t : ℤ} (ht : IsUnit (t : ZMod M)) :
    IsUnit (t : ZMod w) := by
  simpa only [map_intCast] using ht.map (ZMod.castHom hd (ZMod w))

lemma unit_chi (ha : Good A) (hd : Ram.mass A ∣ M) {t : ℤ} (ht : IsUnit (t:ZMod M))
    (x : ℤ) : chi A (t*x) = chi A x := by
  apply prod_congr rfl
  intro p hp
  have h := unit_reduce ((dvd_prod_of_mem id hp : p ∣ Ram.mass A).trans hd) ht
  rw [c_val (ha p hp),c_val (ha p hp),Int.cast_mul]
  simp only [h.mul_right_eq_zero]

lemma paint_twist [NeZero M] (hd : w ∣ M) (l s : (ZMod w)ˣ) :
    ∃ t : ℤ, IsUnit (t : ZMod M) ∧ ∀ x, paint l (t*x) = paint s x := by
  obtain ⟨a,ha⟩ := ZMod.unitsMap_surjective hd (l*s⁻¹)
  have he : ((a.val.val:ℕ):ZMod w) * s.val = l.val := by
    have hh : ((a.val.val:ℕ):ZMod w) = (ZMod.unitsMap hd a).val := by
      rw [←map_natCast (ZMod.castHom hd (ZMod w)),ZMod.natCast_zmod_val]
      rfl
    rw [hh,ha,←Units.val_mul,inv_mul_cancel_right]
  refine ⟨↑a.val.val,by rw [Int.cast_natCast,ZMod.natCast_zmod_val];exact a.isUnit,?_⟩
  intro x
  have hu : IsUnit ((a.val.val:ℕ):ZMod w) := (ZMod.isUnit_iff_coprime _ _).mpr
    ((ZMod.val_coe_unit_coprime a).of_dvd_right hd)
  rw [paint,paint,Int.cast_mul,Int.cast_natCast,←he]
  simp only [hu.mul_right_inj]


end
end Linnik2.Skew.Band.Crown.Mean
end

/- GramHue -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

variable {w M : ℕ} {l s : (ZMod w)ˣ}
open Ram

def hue (l : (ZMod w)ˣ) (A B : Finset ℕ) (x : ℤ) :=
  paint l x * (chi A x * chi B x)

lemma hue_cycle (l : (ZMod w)ˣ) (A B : Finset ℕ) :
    Cycle (w*Ram.mass (A∪B)) (hue l A B) :=
  ((paint_cycle l).extend (dvd_mul_right _ _)).mul
    ((cycle_uv A B).extend (dvd_mul_left _ _))

lemma hue_uni [NeZero w] (ha : Good A) (hb : Good B) (l s : (ZMod w)ˣ) :
    avg (w*Ram.mass (A∪B)) (hue l A B) = avg (w*Ram.mass (A∪B)) (hue s A B) := by
  let : NeZero (Ram.mass (A∪B)) := ⟨(cross_good ha hb).pos.ne'⟩
  obtain ⟨t,ht,et⟩ := paint_twist (dvd_mul_right _ (Ram.mass (A∪B))) l s
  rw [←avg_pre (hue_cycle l A B) 0 t ht]
  simp only [zero_add,hue,et,unit_chi ha ((mass_dvd subset_union_left).trans
    (dvd_mul_left _ _)) ht,unit_chi hb ((mass_dvd subset_union_right).trans (dvd_mul_left _ _)) ht]
  rfl

lemma hue_round [NeZero w] (ha : Good A) (hb : Good B) (l : (ZMod w)ˣ) (X : ℕ) :
    |(∑ i ∈ range X, hue l A B i) - X*avg (w*Ram.mass (A∪B)) (hue l A B)| ≤
      2 * w * 2^A.card * (2:ℝ)^B.card := by
  have hp := (cross_good ha hb).pos
  let : NeZero (Ram.mass (A∪B)) := ⟨hp.ne'⟩
  have ht (x : ℤ) : |hue l A B x| ≤ |chi (A∪B) x| := by
    unfold hue paint
    split
    · rw [one_mul]; exact cross_cap ha x
    rw [zero_mul,abs_zero];exact abs_nonneg _
  refine (partial_error (hue_cycle l A B) X).trans
    ((mul_le_mul_of_nonneg_left (avg_mono _ ht) (by positivity)).trans ?_)
  rw [avg_dvd hp (chi_cycle (A∪B)).abs (dvd_mul_left _ _),chi_abs (cross_good ha hb),
    Nat.cast_mul,←mul_assoc, mul_assoc (2*(w:ℝ)),mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne'),
    mul_assoc (2*(w:ℝ)) _ ((2:ℝ)^B.card),←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_union_le _ _))
    (by positivity)


end
end Linnik2.Skew.Band.Crown.Mean
end

/- GramSpread -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (tau tau_nonneg)
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

variable {w M : ℕ} {l s : (ZMod w)ˣ}
open Ram

def strokes (l s : (ZMod w)ˣ) (x : ℤ) := paint l x - paint s x

lemma strokes_cost [NeZero w] (l s : (ZMod w)ˣ) (q r X : ℕ) :
    |∑ i ∈ range X, strokes l s i * (wave q i * wave r i)| ≤
      4 * w * tau q * tau r := by
  have h := tau_nonneg q
  have h' := tau_nonneg r
  by_cases hq : Squarefree q
  · by_cases hr : Squarefree r
    · simp only [strokes,sub_mul,clean_chi hq,clean_chi hr,sum_sub_distrib]
      have hl := hue_round (good_pf q) (good_pf r) l X
      have hs := hue_round (good_pf q) (good_pf r) s X
      rw [hue_uni (good_pf q) (good_pf r) l s] at hl
      rw [abs_sub_comm] at hs
      refine (abs_sub_le _ _ _).trans ((add_le_add hl hs).trans ?_)
      have e := mul_le_mul (tau_pf hq) (tau_pf hr) (by positivity) h
      exact (show _ = 4*(w:ℝ)*(2^q.primeFactors.card * (2:ℝ)^r.primeFactors.card) by ring).le.trans
        ((mul_le_mul_of_nonneg_left e (by positivity)).trans_eq (mul_assoc ..).symm)
    simp only [wave_non hr,Pi.zero_apply,mul_zero,sum_const_zero,abs_zero]
    positivity
  simp only [wave_non hq,Pi.zero_apply,zero_mul,mul_zero,sum_const_zero,abs_zero]
  positivity

lemma stroke_term [NeZero w] (l s : (ZMod w)ˣ) (q r X : ℕ) (f : ℕ → ℝ) :
    |∑ i ∈ range X, strokes l s i * (f q * wave q i * (f r * wave r i))| ≤
      4 * w * (|f q| * tau q) * (|f r| * tau r) := by
  simp_rw [mul_mul_mul_comm (f q) _ (f r),mul_left_comm (strokes l s _) (f q * f r),←mul_sum]
  rw [abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (strokes_cost l s q r X) (by positivity)).trans_eq (by ring)


end
end Linnik2.Skew.Band.Crown.Mean
end

/- GramStripes -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (tau tau_nonneg moment)
open Finset Real Filter
open scoped Topology BigOperators

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

variable {w M : ℕ} {l s : (ZMod w)ˣ}
open Ram

variable [NeZero w]

lemma striped_pulse (l s : (ZMod w)ˣ) (A : Finset ℕ) (f : ℕ → ℝ) (X : ℕ) :
    |∑ i ∈ range X, strokes l s i * pulse A f i ^ 2| ≤
      4*w*(∑ q ∈ A, |f q| * tau q)^2 := by
  simp only [pulse,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  rw [sum_comm]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ =>
    (stroke_term l s q r X f).trans_eq (mul_assoc ..))

theorem stripe_calc (l s : (ZMod w)ˣ) {C : ℝ} (hs : A ⊆ Icc 1 R) (hc : 0 ≤ C)
    (hf : ∀ q ∈ A, |f q| ≤ C) (X : ℕ) :
    |∑ i ∈ range X, strokes l s i * pulse A f i ^ 2| ≤ 2*w*rounding C R := by
  unfold rounding
  rw [←mul_assoc,show 2*(w:ℝ)*2 = 4*w by ring]
  refine (striped_pulse ..).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (tau_nonneg _))) ?_ 2) (by positivity))
  calc
    _ ≤ ∑ q ∈ A, C * tau q := sum_le_sum fun q h =>
      mul_le_mul_of_nonneg_right (hf q h) (tau_nonneg q)
    _ ≤ ∑ q ∈ Icc 1 R, C * tau q :=
      sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => mul_nonneg hc (tau_nonneg q))
    _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (by simpa using moment R 1) hc

theorem stripe_eval (w : ℕ) [NeZero w] (C : ℝ) (hc : 0 ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ {A : Finset ℕ} {f : ℕ → ℝ},
    A ⊆ Icc 1 (limit X) → (∀ q ∈ A, |f q| ≤ C) → ∀ l s : (ZMod w)ˣ,
    |𝔼 x : ZMod X, strokes l s x.val * pulse A f x.val ^ 2| ≤ ε := by
  have hp : 0 < 2*(w:ℝ) := mul_pos zero_lt_two (Nat.cast_pos.mpr (NeZero.pos w))
  filter_upwards [tiny C (div_pos he hp)] with X h
  intro _ A f hs hf l s
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (NeZero.pos X)
  rw [avg_eq (fun i => strokes l s i * pulse A f i^2),abs_div,abs_of_pos hx,div_le_iff₀ hx]
  refine (stripe_calc l s hs hc hf X).trans ((mul_le_mul_of_nonneg_left h hp.le).trans_eq ?_)
  rw [←mul_assoc,mul_div_cancel₀ _ hp.ne']


end
end Linnik2.Skew.Band.Crown.Mean
end

/- GramIsolate -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

variable {w M : ℕ} {l s : (ZMod w)ˣ}
open Ram

variable [NeZero w] [NeZero X] {ε : ℝ}

omit [NeZero X] in
lemma paint_sum (x : ℤ) : ∑ s : (ZMod w)ˣ, paint s x ≤ 1 := by
  by_cases h : IsUnit (x:ZMod w)
  · have e (s : (ZMod w)ˣ) : (x:ZMod w) = ↑s ↔ s=h.unit :=
      ⟨fun a => Units.ext a.symm,by rintro rfl;rfl⟩
    simp [paint,e]
  have e (s : (ZMod w)ˣ) : (x:ZMod w) ≠ ↑s := fun p => h (p.symm ▸ s.isUnit)
  simp [paint,e]

lemma single_paint (l : (ZMod w)ˣ) (u : ZMod X → ℝ)
    (hs : ∀ s, |𝔼 x, strokes l s x.val * u x ^2| ≤ ε) :
    (w.totient:ℝ) * ((𝔼 x, paint l x.val * u x ^2)-ε) ≤ (𝔼 x, u x ^2) := by
  calc
    _ = ∑ _s : (ZMod w)ˣ, ((𝔼 x, paint l x.val * u x ^2)-ε) := by
      rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    _ ≤ ∑ s : (ZMod w)ˣ, 𝔼 x, paint s x.val * u x ^2 := by
      apply sum_le_sum
      intro s _
      have h := le_of_abs_le (hs s)
      simp only [strokes,sub_mul,expect_sub_distrib] at h
      linarith only [h]
    _ ≤ _ := by
      rw [←expect_sum_comm]
      refine expect_le_expect fun x _ => ?_
      rw [←sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (paint_sum _)


end
end Linnik2.Skew.Band.Crown.Mean
end

end

/- CrownShape -/
section
/- QuadSmooth -/
section
namespace Linnik2.Cubes.Full.Crown
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Crown (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}

def Plateau (u : ℝ → ℝ) (t : ℝ) := ∀ x, 0 ≤ x → x ≤ t → u x = 1

theorem shape_at (ht : 0 < t) (hl : t < 1) :
    ∃ u : ℝ → ℝ, Shape u ∧ Plateau u t := by
  let φ : ContDiffBump (0:ℝ) := ⟨t,1,ht,hl⟩
  have hp : Plateau φ t := by
    intro x hx h
    apply φ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hx]
    exact h
  refine ⟨φ,⟨φ.contDiff,φ.hasCompactSupport,fun x => ⟨φ.nonneg' x,φ.le_one⟩,?_,
    ⟨t,ht,hl.le,hp⟩⟩,hp⟩
  intro x h
  apply φ.zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h)]
  exact h

def taper (u : ℝ → ℝ) (y q : ℕ) := if q ≤ y then u (log q/log y) else 0

lemma taper_eval (u : ℝ → ℝ) (hb : 0 < B) (y : ℕ) (x : ℤ) :
    pulse (enlarged B y) (taper u y) x = Bsum u y x.natAbs := by
  rw [pulse,Bsum]
  refine Eq.trans (sum_subset (expand_inside hb) ?_).symm ?_
  · intro q h hn
    have he := mem_filter.mp (expand_outside hb h)
    have hg : ¬ q ≤ y := fun v => hn (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨(mem_Icc.mp he.1).1,v⟩,he.2⟩)
    rw [taper,ite_eq_right hg,zero_mul]
  refine Eq.trans (sum_congr (s₂:=fullSet y) rfl ?_)
    (sum_subset (filter_subset Squarefree (Icc 1 y)) ?_)
  · intro q h
    rw [taper,ite_eq_left (mem_Icc.mp (mem_filter.mp h).1).2,wave]
    ring
  intro q h hg
  have he : ¬ Squarefree q := fun h' => hg (mem_filter.mpr ⟨h,h'⟩)
  have hw : wave q x = 0 := by rw [wave_non he,Pi.zero_apply]
  rw [mul_div_right_comm]
  exact mul_eq_zero_of_left hw _


end
end Linnik2.Cubes.Full.Crown
end

/- QuadOmit -/
section
namespace Linnik2.Cubes.Full.Crown
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Crown (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}

def omitted (u : ℝ → ℝ) (y q : ℕ) := 1 - taper u y q

theorem omit_eval (u : ℝ → ℝ) (hb : 0 < B) (y : ℕ) (x : ℤ) :
    pulse (enlarged B y) (omitted u y) x =
      box (enlarged B y) x - Bsum u y x.natAbs := by
  rw [←taper_eval u hb,Half.box,pulse,pulse,pulse,←sum_sub_distrib]
  simp only [omitted,sub_mul]

lemma omitted_le (hu : Shape u) (y q : ℕ) : |omitted u y q| ≤ 1 := by
  rw [omitted,abs_le,taper]
  split
  · constructor <;> linarith [hu.range (log q/log y)]
  · norm_num

lemma interior (hy : 1 < y) (ht : t ≤ 1) : ⌊(y:ℝ)^t⌋₊ ≤ y :=
  Nat.floor_le_of_le (rpow_le_self_of_one_le (by exact_mod_cast Nat.le_of_lt hy) ht)

lemma tap_flat (hy : 1 < y) (ht : t ≤ 1) (hu : Plateau u t) (hq : q ∈ fullSet ⌊(y:ℝ)^t⌋₊) :
    omitted u y q = 0 := by
  have hp : 1 < (y:ℝ) := by exact_mod_cast hy
  obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hm := (Nat.le_floor_iff (by positivity : 0 ≤ (y:ℝ)^t)).mp hr
  have e := log_le_log (by positivity) hm
  rw [log_rpow (by positivity)] at e
  rw [omitted,taper,ite_eq_left (hr.trans (interior hy ht)),hu _
    (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) ((div_le_iff₀ (log_pos hp)).mpr e),
    sub_self]

theorem omitted_gram (hb : 0 < B) (hy : 1 < y) (ht : t ≤ 1) (hu : Shape u) (he : Plateau u t) :
    gram (enlarged B y) (omitted u y) ≤ den B y - Skew.Band.mass ((y:ℝ)^t) := by
  have hi : fullSet ⌊(y:ℝ)^t⌋₊ ⊆ enlarged B y :=
    (filter_subset_filter Squarefree (Icc_subset_Icc le_rfl (interior hy ht))).trans
      (expand_inside hb)
  have hf : Skew.Band.mass ((y:ℝ)^t) = ∑ q ∈ fullSet ⌊(y:ℝ)^t⌋₊, mu q := by
    rw [raw_mass,Skew.Band.mass,Skew.Band.mass,Nat.floor_natCast]
  rw [hf,←den_eq hb,←sum_sdiff_eq_sub hi,gram]
  refine Eq.trans_le (sum_subset (show enlarged B y \ fullSet ⌊(y:ℝ)^t⌋₊ ⊆ enlarged B y from
    sdiff_subset) ?_).symm ?_
  · intro q h hn
    have hh : q ∈ fullSet ⌊(y:ℝ)^t⌋₊ := Classical.byContradiction fun h' => hn (mem_sdiff.mpr ⟨h,h'⟩)
    rw [tap_flat hy ht he hh,zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact sum_le_sum fun q _ => mul_le_of_le_one_right (mu_nonneg _) (by
    rw [←sq_abs];exact pow_le_one₀ (abs_nonneg _) (omitted_le hu _ _))


end
end Linnik2.Cubes.Full.Crown
end

/- QuadCosts -/
section
namespace Linnik2.Cubes.Full.Crown
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Crown (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}

lemma fits_limit (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, enlarged B (smoothLength X) ⊆ Icc 1 (limit X) := by
  have hn : size a < 0.4993+0.000005 := by norm_num [size,a]
  filter_upwards [large,power_fit (W:=1) (wheel B:ℝ) hn] with X H h
  rw [one_mul] at h
  have hx := H.pos
  have hs := mul_le_mul_of_nonneg_left (Skew.Band.Crown.cutoff_size hx (size a)) (Nat.cast_nonneg (wheel B))
  rw [Real.rpow_def_of_pos (by positivity) (0.4993+0.000005),mul_comm (log _)] at h
  have he := Skew.Band.Crown.ceiling_bounds H.log (show 0 ≤ (0.4993:ℝ) by norm_num)
  refine (expand_outside hb).trans ((filter_subset _ _).trans (Icc_subset_Icc le_rfl ?_))
  exact Nat.cast_le (α:=ℝ) |>.mp (by
    rw [Nat.cast_mul]
    exact ((hs.trans_lt h).trans he.2.1).le)

lemma log_round (H : Large X) :
    |log (smoothLength X) - size a * log X| ≤ 1 := by
  have hy : 1 ≤ (smoothLength X:ℝ) := by exact_mod_cast le_trans (by decide) H.lengths.1
  have hp := zero_lt_one.trans_le hy
  have hm : exp (size a * log X) < (smoothLength X:ℝ)+1 := Nat.lt_floor_add_one _
  have hi : exp (size a * log X) ≤ 2*(smoothLength X:ℝ) := by linarith
  have hs := log_le_log (exp_pos _) hi
  have h := log_le_log hp (Skew.Band.Crown.cutoff_le (log X) (size a))
  rw [log_mul (by norm_num) hp.ne',log_exp] at hs
  rw [log_exp] at h
  rw [abs_le]
  constructor <;> linarith [log_two_lt_d9]

theorem den_cost (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X}, Large X → |den B (smoothLength X) - size a * log X| ≤ C := by
  obtain ⟨C,hC,h⟩ := profile_approx hb
  refine ⟨C+1,by positivity,?_⟩
  intro X H
  exact (abs_sub_le _ (log (smoothLength X)) _).trans
    (add_le_add (h _ (le_trans (by decide) H.lengths.1)) (log_round H))


end
end Linnik2.Cubes.Full.Crown
end

/- QuadApprox -/
section
namespace Linnik2.Cubes.Full.Crown
open Linnik2.Skew.Band.Mean (high)
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Crown (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}

def high (u : ℝ → ℝ) (B X : ℕ) (x : ℤ) :=
  box (enlarged B (smoothLength X)) x - Bsum u (smoothLength X) x.natAbs

theorem omit_bound (hb : 0 < B) (hu : Shape u) (he : Plateau u t) (ht : 0 ≤ t) (hl : t ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X}, Large X →
      gram (enlarged B (smoothLength X)) (omitted u (smoothLength X)) ≤
        (1-t)*log X + C := by
  obtain ⟨C,hC,h⟩ := profile_approx hb
  obtain ⟨D,hD,hd⟩ := mass_asymptotic
  refine ⟨C+D,by linarith,?_⟩
  intro X H
  have hm := H.lengths.1
  have hy : 1 ≤ (smoothLength X:ℝ) := by exact_mod_cast le_trans (by decide) hm
  have hpos := zero_lt_one.trans_le hy
  have ha := log_le_log hpos (Nat.cast_le.mpr (H.lengths.2.2.trans H.length_le))
  have hh := (abs_le.mp (hd (one_le_rpow hy ht))).1
  rw [log_rpow hpos] at hh
  refine (omitted_gram hb hm hl hu he).trans ?_
  rw [den]
  linarith only [hh,(abs_le.mp (h _ (le_trans (by decide) hm))).2,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hl)]

theorem approximation {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℝ → ℝ, Shape u ∧ ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      (𝔼 x : ZMod X, high u B X x.val ^ 2) ≤ ε * log X := by
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := min_le_right ..
  obtain ⟨u,hu,hh⟩ := shape_at (by linarith : 0 < 1-δ) (by linarith)
  refine ⟨u,hu,?_⟩
  intro B hb
  obtain ⟨C,hC,h⟩ := omit_bound hb hu hh (by linarith) (by linarith)
  have hv := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,fits_limit hb,eval_pulse 1 zero_le_one zero_lt_one,
    hv.eventually_ge_atTop ((C+1)/δ)] with X H hf ha hc
  intro _
  have hz := ha hf (fun q _ => omitted_le hu (smoothLength X) q)
  simp only [omit_eval _ hb] at hz
  have hw : C+1 ≤ log X * δ := (div_le_iff₀ hd).mp hc
  unfold high
  linarith only [(abs_le.mp hz).2,h H,hw,mul_le_mul_of_nonneg_right
    (show δ ≤ ε/2 from min_le_left ..) (log_natCast_nonneg X)]


end
end Linnik2.Cubes.Full.Crown
end

end

/- CrownPrime -/
section
/- SiftClip -/
section
namespace Linnik2.Cubes.Full.Crown
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Crown (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def P (X : ℕ) (x : ZMod X) := prime (limit X) x
def sumClass (X q l : ℕ) := ∑ p ∈ Ioc 0 X with p.Prime ∧ p ≡ l [MOD q], log p
def clipped (X q l : ℕ) := ∑ p ∈ range X,
  if (p.Prime ∧ limit X < p) ∧ p ≡ l [MOD q] then log p else 0

lemma clip_delta (X q l : ℕ) :
    |sumClass X q l - clipped X q l| ≤ (limit X+2:ℝ)*log X := by
  let f (p : ℕ) := if p.Prime ∧ p ≡ l [MOD q] then log p else 0
  let g (p : ℕ) := if (p.Prime ∧ limit X < p) ∧ p ≡ l [MOD q] then log p else 0
  have hsum : sumClass X q l = ∑ p ∈ range (X+1), f p := by
    rw [sumClass,sum_filter,Nat.range_succ_eq_Icc_zero,
      ←add_sum_Ioc_eq_sum_Icc (Nat.zero_le X)]
    simp [f]
  have hb (p) (hp : p ∈ range X) :
      |f p-g p| ≤ if p ∈ range (limit X+1) then log X else 0 := by
    have e : log p ≤ log X := by
      by_cases hz : p = 0
      · rw [hz,Nat.cast_zero,log_zero];exact log_natCast_nonneg _
      exact log_le_log (by positivity) (Nat.cast_le.mpr (mem_range.mp hp).le)
    simp only [mem_range,Nat.lt_succ_iff]
    by_cases h : p ≤ limit X
    · simp only [f,g,ite_eq_left h,not_lt.mpr h,and_false,false_and,↓reduceIte,sub_zero]
      split
      · rw [abs_of_nonneg (log_natCast_nonneg _)];exact e
      · rw [abs_zero];exact log_natCast_nonneg _
    · simp [f,g,h,lt_of_not_ge h]
  have he : |f X| ≤ log X := by
    unfold f
    split
    · rw [abs_of_nonneg (log_natCast_nonneg _)]
    · rw [abs_zero];exact log_natCast_nonneg _
  rw [hsum,sum_range_succ,clipped,add_sub_right_comm,←sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum hb)) he).trans ?_)
  have hh : (∑ p ∈ range X, if p ∈ range (limit X+1) then log X else 0) ≤
      (limit X+1:ℝ)*log X := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have hs := card_le_card (show (range X).filter (· ∈ range (limit X+1)) ⊆ range (limit X+1)
      from fun p h => (mem_filter.mp h).2)
    rw [card_range] at hs
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (log_natCast_nonneg _)
  linarith


end
end Linnik2.Cubes.Full.Crown
end

/- SiftPnt -/
section
namespace Linnik2.Cubes.Full.Crown
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Crown (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

theorem clip_small (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (limit X+2:ℝ)*log X ≤ ε * X := by
  have hh := (isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 0.5)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [large,hh.eventually_lt_const (show 0 < ε/2 by positivity)] with X H h
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr H.pos
  have ht : log X ≤ ε/2 * (X:ℝ)^(0.5:ℝ) := (div_lt_iff₀
    (rpow_pos_of_pos hp (0.5:ℝ))).mp h |>.le
  have ha : (limit X:ℝ) ≤ (X:ℝ)^(0.5:ℝ) :=
    (Skew.Band.Crown.ceiling_size H.pos H.log (show 0 ≤ (0.4993:ℝ) by norm_num)).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast H.pos) (by norm_num))
  have hb : 2 ≤ (limit X:ℝ) := by exact_mod_cast H.lower
  have hk : (limit X+2:ℝ) ≤ 2*(X:ℝ)^(0.5:ℝ) := by linarith
  refine (mul_le_mul hk ht (log_natCast_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← rpow_add hp,show (0.5:ℝ)+0.5 = 1 by norm_num,rpow_one]
  ring

theorem clipped_PNT [NeZero q] (hc : l.Coprime q) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |clipped X q l / X - (q.totient:ℝ)⁻¹| ≤ ε := by
  have hu := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh : 0 < ε/2 := by positivity
  filter_upwards [eventually_ge_atTop 1,Metric.tendsto_nhds.mp hu _ hh,
    clip_small hh] with X hX h h'
  have hp : 0 < (X:ℝ) := by positivity
  simp only [Function.comp_apply,Nat.floor_natCast,Real.dist_eq] at h
  have e : |sumClass X q l / X - clipped X q l / X| ≤ ε/2 := by
    rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (clip_delta X q l).trans h'
  apply (abs_sub_le _ (sumClass X q l / X) _).trans
  rw [abs_sub_comm]
  exact (add_le_add e h.le).trans_eq (add_halves ε)


end
end Linnik2.Cubes.Full.Crown
end

/- SiftWeights -/
section
namespace Linnik2.Cubes.Full.Crown
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Crown (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

theorem PNT_class [NeZero q] (hc : l.Coprime q) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    |(𝔼 x : ZMod X, if x.val ≡ l [MOD q] then P X x else 0) - (q.totient:ℝ)⁻¹| ≤ ε := by
  filter_upwards [clipped_PNT hc he] with X h
  intro _
  rw [expect_eq_sum_div_card,card_univ,ZMod.card]
  have e : (∑ x : ZMod X, if x.val ≡ l [MOD q] then P X x else 0) = clipped X q l := by
    refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x))
      (fun _ _ _ _ e => ZMod.val_injective X e) ?_ ?_
    · exact fun i hi => ⟨i,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
    intro i _
    simp only [P,prime]
    split_ifs <;> grind
  rw [e]
  exact h

theorem PNT (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], |(𝔼 x : ZMod X, P X x) - 1| ≤ ε := by
  simpa only [Nat.modEq_one,↓reduceIte,Nat.totient_one,Nat.cast_one,inv_one] using
    PNT_class (q:=1) (l:=1) (by decide) he

lemma P_range [NeZero X] (x : ZMod X) : 0 ≤ P X x ∧ P X x ≤ log X := by
  rw [P,prime]
  split
  · next h => exact ⟨log_natCast_nonneg _,
      log_le_log (Nat.cast_pos.mpr h.1.pos) (Nat.cast_le.mpr (ZMod.val_lt x).le)⟩
  exact ⟨le_rfl,log_natCast_nonneg _⟩

lemma P_square [NeZero X] (x : ZMod X) : P X x ^ 2 ≤ log X * P X x := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (P_range x).2 (P_range x).1


end
end Linnik2.Cubes.Full.Crown
end

end

/- CrownCarrier -/
section
/- SiftCarrier -/
section
namespace Linnik2.Cubes.Full.Crown
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Crown (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def V (X : ℕ) (x : ZMod X) := carrier 124 X x.val
def capital (X : ℕ) := worth (mask 124 X) (profile 124 X)
def price (X : ℕ) := gram (mask 124 X) (profile 124 X)
def L (B X : ℕ) (x : ZMod X) := box (enlarged B (smoothLength X)) x.val
def base (B X : ℕ) := den B (smoothLength X)

lemma P_apply (x : ZMod X) {A : Finset ℕ} (ha : A ⊆ Icc 1 (limit X)) (f : ℕ → ℝ) :
    pulse A f x.val * P X x = worth A f * P X x := by
  rw [P,prime]
  split
  · next h =>
      have hs : A ⊆ Ico 1 x.val := ha.trans fun q e =>
        mem_Ico.mpr ⟨(mem_Icc.mp e).1,(mem_Icc.mp e).2.trans_lt h.2⟩
      rw [pulse_prime h.1 hs]
  rw [mul_zero,mul_zero]

lemma V_on_prime (H : Large X) (x : ZMod X) :
    V X x * P X x = capital X * P X x := P_apply x (mask_small H) _

lemma L_on_prime (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ (x : ZMod X), L B X x * P X x = base B X * P X x := by
  filter_upwards [fits_limit hb] with X h
  intro x
  rw [base,←den_eq hb,L,Half.box,P_apply x h]
  simp only [worth,mul_one]

lemma small_mask (H : Large X) : mask 124 X ⊆ Icc 1 X :=
  (mask_small H).trans (Icc_subset_Icc le_rfl (H.lengths.2.1.trans H.length_le))

lemma cap_bounds :
    ∀ᶠ X : ℕ in atTop, |capital X| ≤ 10*log X ∧ price X ≤ 50*log X := by
  obtain ⟨C,_,h⟩ := mass_asymptotic
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,ht.eventually_ge_atTop C] with X H hx
  have hx' : 0 < log X := by linarith [H.log]
  have hm : (∑ q ∈ mask 124 X, mu q) ≤ 2*log X := by
    have he := (abs_le.mp (h (by exact_mod_cast H.pos : 1 ≤ (X:ℝ)))).2
    rw [Skew.Band.mass,Nat.floor_natCast] at he
    refine (sum_le_sum_of_subset_of_nonneg (small_mask H) (fun q _ _ => mu_nonneg q)).trans ?_
    change C ≤ log X at hx
    linarith
  have hf (q : ℕ) (e : q ∈ mask 124 X) := profile_abs le_rfl hx' e
  constructor
  · unfold capital worth
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ q ∈ mask 124 X, mu q * 5 := sum_le_sum fun q e => by
        rw [abs_mul,abs_of_nonneg (mu_nonneg q)]
        exact mul_le_mul_of_nonneg_left (hf q e) (mu_nonneg _)
      _ ≤ _ := by rw [←sum_mul];linarith
  · unfold price gram
    calc
      _ ≤ ∑ q ∈ mask 124 X, mu q * 5^2 := sum_le_sum fun q e => by
        rw [←sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hf q e) 2) (mu_nonneg q)
      _ ≤ _ := by rw [←sum_mul];linarith


end
end Linnik2.Cubes.Full.Crown
end

/- SiftResidual -/
section
namespace Linnik2.Cubes.Full.Crown
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Crown (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def residual (X : ℕ) := P X - V X

private lemma tiny_change {u v t : ℝ} (h : |u-v| ≤ 1) (hv : v ≤ 50*t) (ht : 200000 ≤ t) :
    u ≤ v+1 ∧ u ≤ 51*t := by
  constructor <;> linarith only [(abs_le.mp h).2,hv,ht]

lemma estimate_V :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    (𝔼 x : ZMod X, V X x^2) ≤ price X + 1 ∧ (𝔼 x : ZMod X, V X x^2) ≤ 51 * log X := by
  filter_upwards [large,cap_bounds,eval_pulse 5 (by norm_num) zero_lt_one] with X H h hu
  intro _
  have hp : 0 < log X := by linarith [H.log]
  apply tiny_change _ h.2 H.log
  unfold price V carrier
  exact hu (f:=profile 124 X) (mask_small H) (fun _ hq => profile_abs (j:=124) le_rfl hp hq)

lemma residual_sq [NeZero X] (H : Large X) :
    (𝔼 x : ZMod X, residual X x ^ 2) ≤
      (log X - 2*capital X)*(𝔼 x : ZMod X, P X x) + 𝔼 x : ZMod X, V X x ^ 2 := by
  rw [mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [residual,Pi.sub_apply]
  linarith only [P_square x,V_on_prime H x]

lemma gain_at :
    ∀ᶠ X : ℕ in atTop, 0.47757 * log X ≤ 2*capital X - price X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,ht.eventually Skew.Band.Crown.lower_concrete] with X H h
  change 0.47757 ≤ Skew.Band.Crown.totalGain (log X) at h
  rw [←profile_gain H.pos] at h
  exact (le_div_iff₀ (by linarith [H.log] : 0 < log X)).mp h

theorem residual_bound :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], (𝔼 x : ZMod X, residual X x^2) ≤ 0.52246 * log X := by
  filter_upwards [large,gain_at,estimate_V,cap_bounds,
    PNT (by norm_num : (0:ℝ)<0.000001)] with X H hg hV hC hp
  intro _
  have ht : |log X - 2*capital X| ≤ 21*log X := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hC.1,H.log]
  have he := mul_le_mul ht hp (abs_nonneg _) (by linarith [H.log])
  rw [←abs_mul] at he
  refine (residual_sq H).trans ?_
  linarith only [(abs_le.mp he).2,hg,H.log,hV.1]


end
end Linnik2.Cubes.Full.Crown
end

/- SiftBudget -/
section
namespace Linnik2.Cubes.Full.Crown
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Crown (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def rootCost (B X : ℕ) (x : ZMod X) := L B X x ^ 2 / base B X

def charge (B X : ℕ) (x : ZMod X) := L B X x * V X x / base B X

lemma base_lower (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, 0.12498 * log X ≤ base B X := by
  obtain ⟨C,_,h⟩ := den_cost hb
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,ht.eventually_ge_atTop (100000*C)] with X H hX
  have he := (abs_le.mp (h H)).1
  rw [show size a = 0.12499 by norm_num [size,a] ] at he
  change 100000*C ≤ log X at hX
  unfold base
  linarith only [he,hX]

lemma budget [NeZero X] (hb : 0 < base B X)
    (hP : ∀ x : ZMod X, L B X x * P X x = base B X * P X x)
    (hg : (𝔼 x : ZMod X, residual X x^2) ≤ 4.181 * base B X)
    (f : ZMod X → ℝ) :
    (𝔼 x : ZMod X, (P X x - charge B X x)*f x)^2 ≤
      4.181 * (𝔼 x : ZMod X, rootCost B X x * f x ^ 2) := by
  have he (x : ZMod X) : (P X x - charge B X x)*f x =
      residual X x * (L B X x * f x / base B X) := by
    rw [charge,residual,Pi.sub_apply]
    field_simp
    linear_combination -f x * hP x
  simp only [he]
  refine (expect_mul_sq_le_sq_mul_sq univ (residual X) (fun x => L B X x * f x / base B X)).trans
    ((mul_le_mul_of_nonneg_right hg (expect_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
  rw [mul_expect,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [rootCost]
  field_simp

theorem projected (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ f : ZMod X → ℝ,
    (𝔼 x : ZMod X, (P X x - charge B X x)*f x)^2 ≤
      4.181 * (𝔼 x : ZMod X, rootCost B X x * f x ^ 2) := by
  filter_upwards [large,residual_bound,L_on_prime hb,base_lower hb] with X H h hP h₀
  intro _
  have hp : 0 < base B X := by linarith [H.log]
  exact budget hp hP (h.trans (by linarith only [h₀,H.log]))


end
end Linnik2.Cubes.Full.Crown
end

end

/- CrownLinear -/
section
/- SiftApprox -/
section
namespace Linnik2.Cubes.Full.Crown
open Linnik2.Skew.Band.Mean (high)
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Crown (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def rateX (B X : ℕ) := log X / base B X

lemma rate_bound {T D : ℝ} (ht : 0 < T) (hd : 0.12498*T ≤ D) : 0 ≤ T/D ∧ T/D ≤ 9 :=
  ⟨div_nonneg ht.le (by linarith),(div_le_iff₀ (by linarith)).mpr (by linarith)⟩

lemma approx_price [NeZero X] (H : Large X) (h₀ : 0.12498*log X ≤ base B X)
    (hu : (𝔼 x : ZMod X, high u B X x.val ^ 2) ≤ (ε*0.12498)^2/51 * log X)
    (hv : (𝔼 x : ZMod X, V X x ^ 2) ≤ 51*log X) (he : 0 < ε) :
    (𝔼 x : ZMod X, |charge B X x - rateX B X * blend 124 X u x.val|) ≤ ε := by
  have ht : 0 < log X := by linarith [H.log]
  have hd : 0 < base B X := by linarith
  have hh (x : ZMod X) :
      |charge B X x - rateX B X * blend 124 X u x.val| =
        |high u B X x.val| * |V X x| / base B X := by
    rw [←abs_mul,← abs_of_pos hd,←abs_div]
    congr 1
    simp only [charge,rateX,Skew.Band.Crown.Mean.blend,Skew.Band.Crown.Mean.normalize,tagged,high,V,L,Int.natAbs_natCast]
    field_simp
  simp only [hh,←expect_div]
  rw [div_le_iff₀ hd]
  apply le_of_sq_le_sq _ (by positivity)
  refine (expect_mul_sq_le_sq_mul_sq univ _ _).trans ?_
  simp only [sq_abs]
  refine (mul_le_mul hu hv (expect_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  calc
    _ = (ε*(0.12498*log X))^2 := by ring
    _ ≤ _ := by gcongr

theorem approx_charge (he : 0 < ε) :
    ∃ u : ℝ → ℝ, Shape u ∧ ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      0 ≤ rateX B X ∧ rateX B X ≤ 9 ∧
      (𝔼 x : ZMod X, |charge B X x - rateX B X * blend 124 X u x.val|) ≤ ε := by
  obtain ⟨u,hu,h⟩ := approximation (show 0 < (ε*0.12498)^2/51 by positivity)
  refine ⟨u,hu,?_⟩
  intro B hb
  filter_upwards [large,base_lower hb,h B hb,estimate_V] with X H h₀ ha hv
  intro _
  have hx := rate_bound (by linarith [H.log] : 0 < log X) h₀
  exact ⟨hx.1,hx.2,approx_price H h₀ ha hv.2 he⟩


end
end Linnik2.Cubes.Full.Crown
end

/- SiftJump -/
section
namespace Linnik2.Cubes.Full.Crown
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Crown (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}
variable {d K T : ℕ} {c : ℤ}

lemma mean_error [NeZero X] {f g h : ZMod X → ℝ} (hR : 0 ≤ R)
    (hh : ∀ x, |h x| ≤ R) (hfg : (𝔼 x, |f x - g x|) ≤ ε) :
    |𝔼 x, f x * h x| ≤ ε*R + |𝔼 x, g x * h x| := by
  have ha : |(𝔼 x, f x * h x) - (𝔼 x, g x * h x)| ≤ ε*R := by
    rw [←expect_sub_distrib]
    refine (abs_expect_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hfg hR))
    rw [expect_mul]
    exact expect_le_expect fun x _ => by
      rw [←sub_mul,abs_mul]; exact mul_le_mul_of_nonneg_left (hh _) (abs_nonneg _)
  exact (abs_sub_abs_le_abs_sub _ _).trans ha |> sub_le_iff_le_add.mp

lemma jump_bound [NeZero (span d X)] {g : ZMod X → ℝ} (c : ℤ)
    (hg : ∀ x, |g x| ≤ R) (x : ZMod X) : |jumpMean (jump d c X) g x| ≤ R :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty (fun _ _ => hg _))

theorem jump_test (hd : 0 < d) (hc : c ≠ 0) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, charge B X x * jumpMean (jump d c X) g x| ≤ ε*R := by
  have hh : 0 < ε/10 := by positivity
  obtain ⟨u,hu,h⟩ := approx_charge hh
  obtain ⟨K,hk⟩ := blend_test hu hd hc hh
  refine ⟨K,?_⟩
  intro B hb
  filter_upwards [h B hb,hk,(span_grows hd).eventually_ge_atTop 1] with X hX h₀ h₁
  intro _ T g R ht hK h₂ hR hg
  let : NeZero (span d X) := ⟨by omega⟩
  refine (mean_error hR (jump_bound (d:=d) c hg) hX.2.2).trans ?_
  simp only [mul_assoc (rateX B X),←mul_expect,abs_mul,abs_of_nonneg hX.1]
  exact (add_le_add le_rfl (mul_le_mul hX.2.1 (h₀ ht hK h₂ hR hg) (abs_nonneg _)
    (by norm_num))).trans_eq (by ring)


end
end Linnik2.Cubes.Full.Crown
end

/- SiftConsecutive -/
section
namespace Linnik2.Cubes.Full.Crown
open Linnik2.Skew.Band.Mean (bits march span span_grows)
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Crown.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

lemma as_jump (h X : ℕ) (f : ZMod X → ℝ) :
    blockMean (span 1 X) 20 h f = jumpMean (jump 1 (-(h:ℤ)*2) X) f := by
  funext x
  rw [blockMean,dyads,jumpMean]
  refine expect_congr rfl fun v _ => ?_
  congr 1
  have hh : (∑ i, h*2^((v i).val+1)) = h*(bits 2 v * 2) := by
    simp only [bits,pow_succ,←mul_sum,←sum_mul]
  rw [hh,jump,march,pow_one,zero_add]
  push_cast
  ring

lemma center_block [NeZero X] (M k h : ℕ) (hc : Centered T f) :
    Centered T (blockMean M k h f) := by
  intro x
  simp only [avgClass,blockMean,dyads]
  rw [expect_comm]
  refine expect_eq_zero fun i _ => ?_
  simp only [add_right_comm x ((T:ZMod X)*_)]
  exact hc _

lemma block_twenty (hm : 20 ≤ m) (h X : ℕ) (f : ZMod X → ℝ) :
    blockMean (span 1 X) m h f =
    jumpMean (jump 1 (-(h:ℤ)*2) X) (blockMean (span 1 X) (m-20) h f) := by
  rw [←as_jump,←block_add,Nat.add_sub_of_le hm]

theorem consecutive (hm : 20 ≤ m) (hh : 0 < h) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, charge B X x * blockMean (span 1 X) m h g x| ≤ ε*R := by
  have h₀ : -(h:ℤ)*2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by decide)
  obtain ⟨K,hK⟩ := jump_test (d:=1) zero_lt_one h₀ he
  refine ⟨K,?_⟩
  intro B hB
  filter_upwards [hK B hB,(span_grows zero_lt_one).eventually_ge_atTop 1] with X hX h₁
  intro _ T g R ht hc h₂ hR hg
  let : NeZero (span 1 X) := ⟨by omega⟩
  rw [block_twenty hm]
  exact hX ht hc (center_block _ _ _ h₂) hR (block_bound _ _ hg)


end
end Linnik2.Cubes.Full.Crown
end

end

/- CrownColor -/
section
/- SiftPigment -/
section
namespace Linnik2.Cubes.Full.Crown
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Crown.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew
variable {w d : ℕ} [NeZero w] {l : (ZMod w)ˣ}

def color (l : (ZMod w)ˣ) (x : ZMod X) := (w.totient:ℝ) * paint l x.val

omit [NeZero w] in
lemma color_nn (l : (ZMod w)ˣ) (x : ZMod X) : 0 ≤ color l x := by
  unfold color paint
  split <;> positivity

omit [NeZero w] in
lemma color_le (l : (ZMod w)ˣ) (x : ZMod X) : color l x ≤ w.totient := by
  unfold color paint
  split <;> simp

lemma tint (l : (ZMod w)ˣ) (x : ZMod X) (v : ℝ) :
    paint l x.val * v = if x.val ≡ l.val.val [MOD w] then v else 0 := by
  have h : ((x.val:ℤ):ZMod w) = ↑l ↔ x.val ≡ l.val.val [MOD w] := by
    rw [Int.cast_natCast,←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  simp only [paint,h,ite_mul,one_mul,zero_mul]

theorem colored_PNT (l : (ZMod w)ˣ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], |(𝔼 x, color l x * P X x) - 1| ≤ ε := by
  have hp : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos w))
  filter_upwards [PNT_class (ZMod.val_coe_unit_coprime l) (div_pos he hp)] with X h
  intro _
  simp only [color,mul_assoc,tint,←mul_expect]
  have ha := mul_le_mul_of_nonneg_left h hp.le
  rw [←abs_of_pos hp,←abs_mul,abs_of_pos hp,mul_sub,mul_inv_cancel₀ hp.ne',
    mul_div_cancel₀ _ hp.ne'] at ha
  exact ha


end
end Linnik2.Cubes.Full.Crown
end

/- SiftColorCost -/
section
namespace Linnik2.Cubes.Full.Crown
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Crown.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew
variable {w d : ℕ} [NeZero w] {l : (ZMod w)ˣ}

theorem colored_V (l : (ZMod w)ˣ) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], (𝔼 x, color l x * V X x^2) ≤ price X + 2 := by
  have hp : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos w))
  filter_upwards [large,estimate_V,stripe_eval w 5 (by norm_num) (inv_pos.mpr hp)]
    with X H hV h
  intro _
  have ha : 0 < log X := by linarith [H.log]
  have ht := single_paint l (V X) (h (f:=profile 124 X) (mask_small H)
    (fun _ hq => profile_abs (j:=124) le_rfl ha hq) l)
  rw [mul_sub,mul_inv_cancel₀ hp.ne'] at ht
  simp only [color,mul_assoc,←mul_expect]
  linarith only [ht,hV.1]

omit [NeZero w] in
lemma color_sq [NeZero X] (l : (ZMod w)ˣ) (H : Large X) :
    (𝔼 x, color l x * residual X x ^ 2) ≤
      (log X - 2*capital X)*(𝔼 x, color l x * P X x) + 𝔼 x, color l x * V X x ^ 2 := by
  rw [mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [mul_left_comm _ (color l x),←mul_add,residual,Pi.sub_apply]
  apply mul_le_mul_of_nonneg_left _ (color_nn l x)
  linarith only [P_square x,V_on_prime H x]

theorem colored_bound (l : (ZMod w)ˣ) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      (𝔼 x, color l x * residual X x^2) ≤ 0.52247 * log X := by
  filter_upwards [large,gain_at,colored_V l,cap_bounds,
    colored_PNT l (by norm_num : (0:ℝ)<0.000001)] with X H hg hV hC hp
  intro _
  have ht : |log X - 2*capital X| ≤ 21*log X := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hC.1,H.log]
  have he := mul_le_mul ht hp (abs_nonneg _) (by linarith [H.log])
  rw [←abs_mul] at he
  refine (color_sq l H).trans ?_
  linarith only [(abs_le.mp he).2,hg,H.log,hV]


end
end Linnik2.Cubes.Full.Crown
end

/- SiftColorCap -/
section
namespace Linnik2.Cubes.Full.Crown
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Crown.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew
variable {w d : ℕ} [NeZero w] {l : (ZMod w)ˣ}

omit [NeZero w] in
lemma colored_budget [NeZero X] (hb : 0 < base B X)
    (hP : ∀ x : ZMod X, L B X x * P X x = base B X * P X x)
    (hg : (𝔼 x, color l x * residual X x^2) ≤ 4.181 * base B X)
    (f : ZMod X → ℝ) :
    (𝔼 x, (color l x * P X x - color l x * charge B X x)*f x)^2 ≤
      4.181 * (𝔼 x, (color l x * rootCost B X x) * f x ^ 2) := by
  let u (x : ZMod X) := √(color l x)
  have hu (x : ZMod X) : u x * u x = color l x := Real.mul_self_sqrt (color_nn l x)
  have he (x : ZMod X) : (color l x * P X x - color l x * charge B X x)*f x =
      (u x * residual X x) * (u x * (L B X x * f x / base B X)) := by
    rw [mul_mul_mul_comm (u x),hu,charge,residual,Pi.sub_apply]
    field_simp
    linear_combination -color l x * f x * hP x
  have hg' : (𝔼 x, (u x * residual X x)^2) ≤ 4.181 * base B X := by
    simpa only [mul_pow,sq (u _),hu] using hg
  simp only [he]
  refine (expect_mul_sq_le_sq_mul_sq univ (fun x => u x * residual X x)
    (fun x => u x * (L B X x * f x / base B X))).trans
    ((mul_le_mul_of_nonneg_right hg' (expect_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
  rw [mul_expect,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [rootCost,mul_pow,sq (u _),hu]
  field_simp

theorem colored_projected (l : (ZMod w)ˣ) (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ f : ZMod X → ℝ,
    (𝔼 x, (color l x * P X x - color l x * charge B X x)*f x)^2 ≤
      4.181 * (𝔼 x, (color l x * rootCost B X x) * f x ^ 2) := by
  filter_upwards [large,colored_bound l,L_on_prime hb,base_lower hb] with X H h hP h₀
  intro _
  have hp : 0 < base B X := by linarith [H.log]
  exact colored_budget hp hP (h.trans (by linarith only [h₀,H.log]))


end
end Linnik2.Cubes.Full.Crown
end

end

/- CrownResidue -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R ε : ℝ}

open Half (Invariant localMass ordinary wheelWeight wheel_class compare_inv copp)
variable {T : ℕ}

lemma grows : Tendsto smoothLength atTop atTop := by
  have h : 0 < size a := by norm_num [size,a]
  exact tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp
    ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop h))

lemma away [NeZero X] [NeZero T] (ht : T ≤ limit X) (h : ¬T.Coprime r) :
    localMass T r (P X) = 0 := by
  apply expect_eq_zero
  intro x _
  split
  · next e =>
    rw [P,prime]
    split
    · next a =>
      have hc : T.Coprime x.val := (a.1.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (NeZero.pos T) (ht.trans_lt a.2))).symm
      exact False.elim (h ((copp r T).mp (by
        rw [←show x.val % T = r % T from e];exact (copp _ _).mpr hc)))
    · rfl
  · rfl

theorem ap_pnt [NeZero T] (r : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      |localMass T r (P X) - ordinary T r / T| ≤ ε := by
  rw [Half.ordinary]
  split
  · next h =>
    rw [div_right_comm,div_self (Nat.cast_ne_zero.mpr (NeZero.ne T)),one_div]
    exact PNT_class h.symm he
  · next h =>
    filter_upwards [large,grows.eventually_ge_atTop T] with X H hx
    intro _
    rw [away (hx.trans (limit_levels H).1) h,zero_div,sub_zero,abs_zero]
    exact he.le

theorem residue_law [NeZero T] (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], T ∣ X → ∀ i : Fin T,
      |localMass T i.val (P X) - localMass T i.val (wheelWeight T X)| ≤ ε := by
  filter_upwards [eventually_all.mpr (fun i : Fin T => ap_pnt (T:=T) i.val he)] with X h
  intro e ht i
  obtain ⟨N,rfl⟩ := ht
  let : NeZero N := ⟨fun he => e.out (by rw [he,mul_zero])⟩
  rw [wheel_class i]
  exact h i

theorem uniform_inv [NeZero T] (C : ℝ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], T ∣ X →
      ∀ f : ZMod X → ℝ, Invariant T f → (∀ x, |f x| ≤ C) →
        |𝔼 x, (P X x-wheelWeight T X x)*f x| ≤ ε := by
  let δ := ε/(T*C+1)
  have hd : 0 < δ := by unfold δ;positivity
  filter_upwards [residue_law (T:=T) hd] with X h
  intro _ ht f hf h'
  have ha : (T*C+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  exact (compare_inv hf h' (h ht)).trans (by linarith only [ha,hd])


end
end Linnik2.Cubes.Full.Crown

end

/- CrownPrice -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R ε : ℝ}

open Half (blockMean block_bound test train test_bound close_block changed_pair pair_close)
variable {j T : ℕ} {a : J → ℕ} {f g : Dom n N → ℝ}

open Half (mixed_eval line_sum mixed_square combine_price)
theorem priced_linear (hk : 20 ≤ k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ},
      T ∣ X → covers K T →
      ∀ u : J → ZMod X → ℝ, (∀ i, Centered T (u i)) → (∀ i x, |u i x| ≤ 1) →
      |𝔼 x : ZMod X, charge B X x * train k a u x| ≤ (Fintype.card J:ℝ)*ε := by
  choose t h using fun i => consecutive hk (ha i) he
  refine ⟨∑ i, t i,?_⟩
  intro B hb
  filter_upwards [eventually_all.mpr (fun i => h i B hb)] with X hX
  intro _ T ht hT u hu h₁
  refine mixed_eval (f:=fun i => test X k (a i) (u i)) ?_
  intro i
  have h₂ : covers (t i) T := fun q hq => hT q (Icc_subset_Icc le_rfl (line_sum t i) hq)
  exact (hX i ht h₂ (hu i) zero_le_one (h₁ i)).trans_eq (mul_one ε)


end
end Linnik2.Cubes.Full.Crown

end

/- CrownRelease -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R ε : ℝ}

open Half (Invariant center_cancel delta_center center_energy duplicate modulus
  wheelWeight omega_eq half_ok modulus_all double_train average_inv class_le train_bound
  weight_inv train)
variable {T : ℕ} {f : ZMod X → ℝ} {a : J → ℕ}

lemma release [NeZero X] {p w : ZMod X → ℝ} (hw : Invariant T w) (h₀ : ∀ x, 0 ≤ w x)
    (hf : |𝔼 x, (p x-w x)*Skew.Band.Mean.avgClass T f x| ≤ ε)
    (hc : 2 * (𝔼 x, p x*Half.delta T f x) ≤ 4.181 + (𝔼 x, w x*Half.delta T f x^2) + ε) :
    2 * (𝔼 x, (p x-w x)*f x) ≤ 4.181 + (𝔼 x, w x*f x^2) + 3*ε := by
  have hh : (𝔼 x, (p x-w x)*f x) =
      (𝔼 x, (p x-w x)*Skew.Band.Mean.avgClass T f x) +
      (𝔼 x, p x * Half.delta T f x) - (𝔼 x, w x * Half.delta T f x) := by
    rw [←expect_add_distrib,←expect_sub_distrib]
    exact expect_congr rfl fun x _ => by rw [Half.delta];ring
  rw [hh,center_cancel hw (delta_center _ _)]
  linarith only [(abs_le.mp hf).2,hc,center_energy hw h₀ f]



end
end Linnik2.Cubes.Full.Crown

end

/- CrownCompare -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R ε : ℝ}

lemma small_below (X : ℕ) : Skew.Band.Mean.limit X ≤ limit X := by
  unfold limit Skew.Band.Mean.limit Skew.Band.Crown.ceiling Skew.Band.ceiling
  apply Nat.succ_le_succ
  apply Nat.floor_mono
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (log_natCast_nonneg _))

lemma P_le [NeZero X] (x : ZMod X) : P X x ≤ Half.P X x := by
  rw [P,Half.P,prime,prime]
  split
  next h => rw [ite_eq_left ⟨h.1,(small_below X).trans_lt h.2⟩]
  split
  · exact log_natCast_nonneg _
  · exact le_rfl

theorem prime_error (R : ℝ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] (f : ZMod X → ℝ), (∀ x, |f x| ≤ R) →
      |𝔼 x, (Half.P X x-P X x) * f x| ≤ ε := by
  let η := ε/(2*R+1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [PNT hη,Half.PNT hη] with X hp hq
  intro _ f hf
  refine (abs_expect_le _ _).trans (le_trans (expect_le_expect (g:=fun x =>
    (Half.P X x - P X x) * R) ?_) ?_)
  · intro x _
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (P_le x))]
    exact mul_le_mul_of_nonneg_left (hf x) (sub_nonneg.mpr (P_le x))
  rw [←expect_mul,expect_sub_distrib]
  have h₁ := (abs_le.mp hq).2
  have h₂ := (abs_le.mp hp).1
  have h₃ : (2*R+1)*η = ε := mul_div_cancel₀ _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂] :
    (𝔼 x, Half.P X x) - (𝔼 x, P X x) ≤ 2*η) hR).trans ?_
  linarith only [hη,h₃]


end
end Linnik2.Cubes.Full.Crown

end

/- InkGate -/
section
namespace Linnik2.Ink
open Finset Filter
open scoped BigOperators Classical
noncomputable section

variable {Ω I J : Type*} [Fintype Ω] {P u v : Ω → ℝ}
variable {A : Set Ω} {δ ε B C η : ℝ} {K : ℕ}
variable {f : I → Ω → ℝ} {g : J → Ω → ℝ}

def mask (A : Set Ω) (x : Ω) : ℝ := if x ∈ A then 1 else 0

def mass (P : Ω → ℝ) (A : Set Ω) := 𝔼 x, P x * mask A x

def test (P : Ω → ℝ) (A : Set Ω) (u : Ω → ℝ) :=
  𝔼 x, P x * |u x| * mask A x

def extend (A : Set Ω) (v : Ω → ℝ) (δ : ℝ) := A ∪ {x | δ ≤ |v x|}

lemma pole (A : Set Ω) (hP : ∀ x, 0 ≤ P x) (u v : Ω → ℝ) :
    δ * test P (extend A v δ) u ≤
      δ * test P A u + 𝔼 x, P x * |u x| * |v x| := by
  simp only [test, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  have hx := mul_nonneg (hP x) (abs_nonneg (u x))
  by_cases h : x ∈ A
  · simp only [mask,extend,Set.mem_union,Set.mem_ofPred_eq,h,true_or,ite_true]
    exact le_add_of_nonneg_right (mul_nonneg hx (abs_nonneg _))
  by_cases hv : δ ≤ |v x|
  · simp only [mask,extend,Set.mem_union,Set.mem_ofPred_eq,h,hv,false_or,ite_true,ite_false,
      mul_zero,zero_add,mul_one]
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left hv hx
  simp only [mask,extend,Set.mem_union,Set.mem_ofPred_eq,h,hv,false_or,ite_false,mul_zero,zero_add]
  exact mul_nonneg hx (abs_nonneg _)

omit [Fintype Ω] in
lemma gate_point (A : Set Ω) (hδ : 0 ≤ δ) (v : Ω → ℝ) (x : Ω) :
    mask A x + δ * (|v x| * mask Aᶜ x) ≤
      mask (extend A v δ) x + δ^2 + δ^2 * v x^2 := by
  have hv := mul_nonneg (sq_nonneg δ) (sq_nonneg (v x))
  by_cases h : x ∈ A
  · simp only [mask,extend,Set.mem_union,Set.mem_ofPred_eq,Set.mem_compl_iff,h,true_or,
      not_true_eq_false,ite_true,ite_false,mul_zero,add_zero]
    exact le_trans (le_add_of_nonneg_right (sq_nonneg δ)) (le_add_of_nonneg_right hv)
  by_cases hh : δ ≤ |v x|
  · simp only [mask,extend,Set.mem_union,Set.mem_ofPred_eq,Set.mem_compl_iff,h,hh,false_or,
      not_false_eq_true,ite_true,ite_false,zero_add,mul_one]
    have ha := sq_nonneg (δ * |v x| - 1)
    rw [sub_sq,mul_pow,sq_abs] at ha
    nlinarith only [ha,sq_nonneg δ,hv]
  simp only [mask,extend,Set.mem_union,Set.mem_ofPred_eq,Set.mem_compl_iff,h,hh,false_or,
    not_false_eq_true,ite_true,ite_false,zero_add,mul_one]
  exact le_trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (le_of_not_ge hh) hδ)
    (le_add_of_nonneg_right hv)

end
end Linnik2.Ink

end

/- InkMove -/
section
namespace Linnik2.Ink
open Finset Filter
open scoped BigOperators Classical
noncomputable section

variable {Ω I J : Type*} [Fintype Ω] {P u v : Ω → ℝ}
variable {A : Set Ω} {δ ε B C η : ℝ} {K : ℕ}
variable {f : I → Ω → ℝ} {g : J → Ω → ℝ}

lemma move (A : Set Ω) (hP : ∀ x, 0 ≤ P x) (hδ : 0 ≤ δ)
    (hB : (𝔼 x, P x) ≤ B) (hC : (𝔼 x, P x * v x ^ 2) ≤ C) :
    mass P A + δ * test P Aᶜ v ≤ mass P (extend A v δ) + δ^2 * (B+C) := by
  refine le_trans ?_ (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add hB hC) (sq_nonneg δ)) _)
  simp only [mass,test,mul_add, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  apply le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (gate_point A hδ v x)
    (hP x)).trans_eq ?_) <;> ring

lemma rise (A : Set Ω) (hP : ∀ x, 0 ≤ P x) (hd : 0 < δ)
    (ht : δ * (B+C) ≤ ε/2) (hB : (𝔼 x, P x) ≤ B)
    (hC : (𝔼 x, P x * v x ^ 2) ≤ C) (hv : ε < test P Aᶜ v) :
    mass P A + δ * (ε/2) ≤ mass P (extend A v δ) := by
  linarith only [move A hP hd.le hB hC, mul_le_mul_of_nonneg_left ht hd.le,
    mul_lt_mul_of_pos_left hv hd]

lemma mass_le (A : Set Ω) (hP : ∀ x, 0 ≤ P x) : mass P A ≤ 𝔼 x, P x := by
  refine expect_le_expect fun x _ => ?_
  unfold mask
  split
  · exact (mul_one _).le
  · exact (mul_zero _).trans_le (hP x)

end
end Linnik2.Ink

end

/- InkWalk -/
section
namespace Linnik2.Ink
open Finset Filter
open scoped BigOperators Classical
noncomputable section

variable {Ω I J : Type*} [Fintype Ω] {P u v : Ω → ℝ}
variable {A : Set Ω} {δ ε B C η : ℝ} {K : ℕ}
variable {f : I → Ω → ℝ} {g : J → Ω → ℝ}

lemma walk (hP : ∀ x, 0 ≤ P x) (hd : 0 < δ)
    (ht : δ * (B+C) ≤ ε/2) (hB : (𝔼 x, P x) ≤ B)
    (hC : ∀ j, (𝔼 x, P x * g j x ^ 2) ≤ C)
    (hcross : ∀ i j, (𝔼 x, P x * |f i x| * |g j x|) ≤ η)
    (hbad : ∀ A : Set Ω, (∀ i, test P A (f i) ≤ ε) → ∃ j, ε < test P Aᶜ (g j))
    (hη : 0 ≤ η) (hK : K * η ≤ δ * ε) :
    ∃ A : Set Ω, K * (δ * (ε/2)) ≤ mass P A ∧
      ∀ i, δ * test P A (f i) ≤ K * η := by
  induction K with
  | zero =>
    refine ⟨∅,?_⟩
    simp [test,mass,mask]
  | succ K ih =>
    push_cast at hK
    have hK' : K * η ≤ δ * ε := by linarith only [hK,hη]
    obtain ⟨A,hA,hf⟩ := ih hK'
    obtain ⟨j,hj⟩ := hbad A fun i => le_of_mul_le_mul_left ((hf i).trans hK') hd
    refine ⟨extend A (g j) δ, ?_, fun i => ?_⟩
    · push_cast
      linarith only [hA,rise A hP hd ht hB (hC j) hj]
    · refine (pole A hP _ _).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (hf i) (hcross i j)

end
end Linnik2.Ink

end
