import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z04Differences

section PartShifts
/- SPDX-License-Identifier: Apache-2.0
Selected lemmas adapted from the public goldbach-proofs library,
Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.AveragedWeyl
and FifthDerivativeTest in the same directory. Only the sections used below are included.
The namespace and dependencies have been changed. -/

namespace Endpoint
namespace RivatSargos2001

open Finset Set
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
  (eK eK_norm eK_neg backwardDifferences interval_van_der_corput interval_eK_correlation vdC_second_derivative)

noncomputable section

private theorem differences_hasDerivAt (hs : List ℝ) (hpos : ∀ h ∈ hs, 0 < h)
    (f g : ℝ → ℝ) (x : ℝ) (hd : ∀ t ∈ Set.Icc x (x + hs.sum), HasDerivAt f (g t) t) :
    HasDerivAt (backwardDifferences hs f) (backwardDifferences hs g x) x := by
  induction hs generalizing x with
  | nil => exact hd x (by simp)
  | cons h hs ih =>
    have hh := hpos h (by simp)
    have hhs : ∀ s ∈ hs, 0 < s := fun s hs' => hpos s (List.mem_cons_of_mem _ hs')
    have h0 := ih hhs x (fun t ht => hd t ⟨ht.1, by simp only [List.sum_cons]; linarith only [hh, ht.2]⟩)
    have h1 := ih hhs (x+h) (fun t ht => hd t
      ⟨by linarith only [hh, ht.1], by simp only [List.sum_cons]; linarith only [ht.2]⟩)
    have h2 := h1.comp x ((hasDerivAt_id x).add_const h)
    simpa only [backwardDifferences, Function.comp_def, id_eq, mul_one, Pi.sub_def] using h0.sub h2

/-- For arbitrary positive, unequal steps, the complete finite difference
is the product of the steps times a derivative at a point in their span. -/
theorem differences_mean_value (hs : List ℝ) (hpos : ∀ h ∈ hs, 0 < h)
    (f : ℕ → ℝ → ℝ) (x : ℝ)
    (hd : ∀ j < hs.length, ∀ t ∈ Set.Icc x (x + hs.sum), HasDerivAt (f j) (f (j+1) t) t) :
    ∃ y ∈ Set.Icc x (x + hs.sum), backwardDifferences hs (f 0) x =
      (-1 : ℝ)^hs.length * hs.prod * f hs.length y := by
  induction hs generalizing x f with
  | nil => exact ⟨x, by simp, by simp [backwardDifferences]⟩
  | cons h hs ih =>
    have hh := hpos h (by simp)
    have hhs : ∀ s ∈ hs, 0 < s := fun s hs' => hpos s (List.mem_cons_of_mem _ hs')
    have dg (t : ℝ) (ht : t ∈ Set.Icc x (x+h)) :
        HasDerivAt (backwardDifferences hs (f 0)) (backwardDifferences hs (f 1) t) t := by
      apply differences_hasDerivAt hs hhs
      intro z hz
      exact hd 0 (by simp) z
        ⟨le_trans ht.1 hz.1, by simp only [List.sum_cons]; linarith only [ht.2, hz.2]⟩
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (backwardDifferences hs (f 0))
      (backwardDifferences hs (f 1)) (show x < x+h by linarith)
      (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
      (fun t ht => dg t ⟨ht.1.le, ht.2.le⟩)
    obtain ⟨y, hy, hval⟩ := ih hhs (fun j => f (j+1)) c (by
      intro j hj t ht
      exact hd (j+1) (by simp; omega) t
        ⟨by linarith only [hc.1, ht.1], by simp only [List.sum_cons]; linarith only [hc.2, ht.2]⟩)
    refine ⟨y, ⟨by linarith only [hc.1, hy.1], by simp only [List.sum_cons]; linarith only [hc.2, hy.2]⟩, ?_⟩
    rw [show x+h-x=h by ring, eq_div_iff hh.ne'] at he
    simp only [backwardDifferences, List.length_cons, List.prod_cons, pow_succ]
    change backwardDifferences hs (f 1) c = _ at hval
    rw [hval] at he
    linear_combination he
end
end RivatSargos2001
/-! # Averaging the correlations of unequal shifts

The diagonal and the off-diagonal terms are counted separately. In
particular, a small shift is counted once in the mean over shifts.
-/

namespace RivatSargos2001

open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
  (eK eK_norm eK_neg complex_sum_sq_le complex_sum_norm_sq supported_interval_sum_shift
   correlation_norm_symm interval_eK_correlation backwardDifferences)

noncomputable section

private theorem shifted_indicator_sum {α β : Type*} [DecidableEq β]
    (S : Finset α) (D : Finset β) (φ : α → β) (hi : Function.Injective φ)
    (C : β → ℝ) (hn : ∀ d ∈ D, 0 ≤ C d) :
    (∑ k ∈ S, if φ k ∈ D then C (φ k) else 0) ≤ ∑ d ∈ D, C d := by
  classical
  let T := S.filter fun k => φ k ∈ D
  change _ ≤ _
  rw [← Finset.sum_filter]
  calc
    (∑ k ∈ T, C (φ k)) = ∑ d ∈ T.image φ, C d := (sum_image (fun _ _ _ _ h => hi h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro d hd
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
      exact (mem_filter.mp hk).2) (fun d hd _ => hn d hd)

private theorem matrix_row_bound {ι κ : Type*} (S : Finset ι) (H : Finset κ)
    (hH : H.Nonempty) (a : ι → κ → ℂ) (W : ℂ) (B : ℝ)
    (hsum : ∀ h ∈ H, ∑ x ∈ S, a x h = W)
    (hrow : ∀ h ∈ H, (∑ k ∈ H, ∑ x ∈ S, (a x h * (starRingEnd ℂ) (a x k)).re) ≤ B) :
    (H.card : ℝ)*‖W‖^2 ≤ S.card*B := by
  classical
  let F (x : ι) := ∑ h ∈ H, a x h
  have hsum' : (∑ x ∈ S, F x) = (H.card:ℂ)*W := by
    rw [show (∑ x ∈ S, F x) = ∑ h ∈ H, ∑ x ∈ S, a x h from sum_comm]
    rw [sum_congr rfl hsum]
    simp
  have hE : (∑ x ∈ S, ‖F x‖^2) ≤ (H.card:ℝ)*B := by
    simp only [F,complex_sum_norm_sq]
    rw [Finset.sum_comm]
    calc
      _ = ∑ h ∈ H, ∑ k ∈ H, ∑ x ∈ S, (a x h * (starRingEnd ℂ) (a x k)).re := by
        apply sum_congr rfl
        intro h _
        rw [sum_comm]
      _ ≤ ∑ _h ∈ H, B := sum_le_sum hrow
      _ = _ := by simp
  have hh := (complex_sum_sq_le S F).trans (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _))
  rw [hsum',norm_mul,Complex.norm_natCast,mul_pow] at hh
  have hp : 0 < (H.card:ℝ) := by exact_mod_cast card_pos.mpr hH
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith only [hh]

def phaseCorr (f : ℝ → ℝ) (p q h : ℤ) : ℝ :=
  ‖∑ n ∈ Finset.Icc p (q-h), eK (f n - f ((n:ℝ) + h))‖

def shiftMean (L : ℕ) (F : ℤ → ℝ) : ℝ :=
  (∑ h ∈ Finset.Ico (1:ℤ) L, F h)/(L:ℝ)

/-- An interval Weyl step with the mean over nonzero positive shifts. -/
theorem interval_vdc_mean (f : ℝ → ℝ) (p q : ℤ) (L : ℕ)
    (hL : 1 ≤ L) {U : ℝ} (hLU : (L:ℝ) ≤ U) (hs : ((Finset.Icc p q).card:ℝ) ≤ U) :
    ‖∑ n ∈ Finset.Icc p q, eK (f n)‖^2 ≤ 2*U^2/(L:ℝ) + 4*U*shiftMean L (phaseCorr f p q) := by
  classical
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have hU := hLr.trans_le hLU
  let I := Finset.Icc p q
  let S := Finset.Icc (p-(L:ℤ)) q
  let H := Finset.Icc (1:ℤ) L
  let D := Finset.Ico (1:ℤ) L
  let z (n : ℤ) := if n ∈ I then eK (f n) else 0
  let C := phaseCorr f p q
  have hn (d : ℤ) : 0 ≤ C d := norm_nonneg _
  have hm : 0 ≤ shiftMean L C := div_nonneg (sum_nonneg fun h _ => hn h) hLr.le
  by_cases hpq : p ≤ q
  · have hz : ∀ n, n ∉ I → z n = 0 := fun n hn' => by simp only [z,ite_eq_right hn']
    have hzs : (∑ n ∈ I, z n) = ∑ n ∈ I, eK (f n) :=
      sum_congr rfl fun n hi => by simp only [z,ite_eq_left hi]
    let corr (h k : ℤ) := ∑ x ∈ S, z (x+h)*(starRingEnd ℂ) (z (x+k))
    have hcorr (h k : ℤ) (hh : h ∈ H) (hk : k ∈ H) (hlt : k < h) : ‖corr h k‖ = C (h-k) := by
      have hhh := Finset.mem_Icc.mp hh
      have hkk := Finset.mem_Icc.mp hk
      have he := supported_interval_sum_shift (fun n => z (n+(h-k))*(starRingEnd ℂ) (z n))
        p q L k (by omega) hkk.2 (fun n hnot => by rw [hz n hnot]; simp)
      have hc : corr h k = ∑ n ∈ I, z (n+(h-k))*(starRingEnd ℂ) (z n) := by
        rw [← he]
        apply sum_congr rfl
        intro n _
        rw [show n+k+(h-k)=n+h by ring]
      rw [hc]
      dsimp only [z, C, I, phaseCorr]
      simp only [Int.cast_add]
      exact interval_eK_correlation f p q (h-k) (by omega)
    have hd (h : ℤ) (hh : h ∈ H) : (corr h h).re ≤ I.card := by
      have h0 := Finset.mem_Icc.mp hh
      simp only [corr, Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
      rw [supported_interval_sum_shift (fun n => ‖z n‖^2) p q L h (by omega) h0.2
        (fun n hn' => by rw [hz n hn']; simp)]
      change (∑ n ∈ I, ‖z n‖^2) ≤ (I.card:ℝ)
      calc
        _ = ∑ _n ∈ I,(1:ℝ) := sum_congr rfl fun n hn' => by simp only [z,ite_eq_left hn',eK_norm,one_pow]
        _ ≤ (I.card:ℝ) := by simp
    have hrow (h : ℤ) (hh : h ∈ H) : (∑ k ∈ H, (corr h k).re) ≤ I.card+2*(∑ d ∈ D,C d) := by
      have hkbound (k : ℤ) (hk : k ∈ H) : (corr h k).re ≤
          (if h=k then (I.card:ℝ) else 0) +
          (if h-k ∈ D then C (h-k) else 0) + (if k-h ∈ D then C (k-h) else 0) := by
        have hhh := Finset.mem_Icc.mp hh
        have hkk := Finset.mem_Icc.mp hk
        rcases lt_trichotomy k h with hlt | rfl | hgt
        · have hpos : h-k ∈ D := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
          have hneg : k-h ∉ D := fun hu => by have := (Finset.mem_Ico.mp hu).1; omega
          simpa only [ite_eq_right hlt.ne',ite_eq_left hpos,ite_eq_right hneg,zero_add,add_zero]
            using (show (corr h k).re ≤ C (h-k) from (Complex.re_le_norm _).trans_eq (hcorr h k hh hk hlt))
        · have hzero : (0:ℤ) ∉ D := by simp [D]
          simpa only [ite_true,sub_self,ite_eq_right hzero,add_zero] using hd k hk
        · have hpos : k-h ∈ D := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
          have hneg : h-k ∉ D := fun hu => by have := (Finset.mem_Ico.mp hu).1; omega
          have he : ‖corr h k‖ = ‖corr k h‖ :=
            correlation_norm_symm S (fun x => z (x+h)) (fun x => z (x+k))
          simpa only [ite_eq_right hgt.ne,ite_eq_left hpos,ite_eq_right hneg,zero_add]
            using (show (corr h k).re ≤ C (k-h) from (Complex.re_le_norm _).trans_eq (he.trans (hcorr k h hk hh hgt)))
      have hsum := sum_le_sum hkbound
      simp only [sum_add_distrib] at hsum
      have hdiag : (∑ k ∈ H, if h=k then (I.card:ℝ) else 0) = I.card := by simp [hh]
      rw [hdiag] at hsum
      have hminus := shifted_indicator_sum H D (fun k => h-k) (fun _ _ he => by dsimp at he; omega) C (fun d _ => hn d)
      have hplus := shifted_indicator_sum H D (fun k => k-h) (fun _ _ he => by dsimp at he; omega) C (fun d _ => hn d)
      linarith only [hsum,hminus,hplus]
    have hH : H.Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by exact_mod_cast hL⟩⟩
    have hb := matrix_row_bound S H hH (fun x h => z (x+h)) (∑ n ∈ I,z n)
      (I.card+2*(∑ d ∈ D,C d)) (fun h hh => supported_interval_sum_shift z p q L h
        (by have := (Finset.mem_Icc.mp hh).1; omega) (Finset.mem_Icc.mp hh).2 hz)
      (fun h hh => by simpa only [corr,Complex.re_sum] using hrow h hh)
    have hcH : H.card = L := by simp [H,Int.card_Icc]
    have hcS : S.card = I.card + L := by
      simp only [S,I,Int.card_Icc]
      omega
    rw [hcH,hcS, hzs,Nat.cast_add] at hb
    have htot : 0 ≤ ∑ d ∈ D,C d := sum_nonneg fun d _ => hn d
    have hbd : ((I.card:ℝ)+L)*(I.card+2*(∑ d ∈ D,C d)) ≤
        (2*U)*(U+2*(∑ d ∈ D,C d)) := by gcongr; linarith only [hs,hLU]
    change _ ≤ 2*U^2/(L:ℝ) + 4*U*((∑ d ∈ D,C d)/(L:ℝ))
    apply (mul_le_mul_iff_right₀ hLr).mp
    calc
      _ ≤ (2*U)*(U+2*(∑ d ∈ D,C d)) := hb.trans hbd
      _ = _ := by field_simp; ring
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hpq),sum_empty,norm_zero,zero_pow (by decide : 2≠0)]
    change 0 ≤ 2*U^2/(L:ℝ) + 4*U*shiftMean L C
    positivity

theorem shiftMean_nonneg (L : ℕ) (F : ℤ → ℝ) (h : ∀ d ∈ Ico (1:ℤ) L, 0 ≤ F d) :
    0 ≤ shiftMean L F := div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem shiftMean_mono (L : ℕ) {F G : ℤ → ℝ}
    (h : ∀ d ∈ Ico (1:ℤ) L, F d ≤ G d) : shiftMean L F ≤ shiftMean L G :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem shiftMean_add (L : ℕ) (F G : ℤ → ℝ) :
    shiftMean L (fun h => F h + G h) = shiftMean L F + shiftMean L G := by
  simp only [shiftMean,sum_add_distrib,add_div]

theorem shiftMean_mul (L : ℕ) (z : ℝ) (F : ℤ → ℝ) :
    shiftMean L (fun h => z * F h) = z * shiftMean L F := by
  simp only [shiftMean,←mul_sum,mul_div_assoc]

private theorem shift_card (L : ℕ) : (Ico (1:ℤ) L).card ≤ L := by
  simp only [Int.card_Ico]
  omega

theorem shiftMean_const (L : ℕ) {c : ℝ} (hc : 0 ≤ c) : shiftMean L (fun _ => c) ≤ c := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simpa [shiftMean] using hc
  unfold shiftMean
  rw [div_le_iff₀ (by exact_mod_cast hL : 0 < (L:ℝ))]
  simp only [sum_const,nsmul_eq_mul]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast shift_card L) hc

theorem shiftMean_square (L : ℕ) (F : ℤ → ℝ) :
    (shiftMean L F)^2 ≤ shiftMean L (fun h => (F h)^2) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [shiftMean]
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  let D := Ico (1:ℤ) L
  have hh := sq_sum_le_card_mul_sum_sq (s := D) (f := F)
  have hc : (D.card:ℝ) ≤ L := by exact_mod_cast shift_card L
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun i _ => sq_nonneg (F i)))
  unfold shiftMean
  rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos hl) hl]
  nlinarith only [mul_le_mul_of_nonneg_right hh' hl.le]

private theorem shiftMean_fourth (L : ℕ) (F : ℤ → ℝ) :
    (shiftMean L F)^4 ≤ shiftMean L (fun h => (F h)^4) := by
  have h := shiftMean_square L F
  have h' := shiftMean_square L (fun h => F h^2)
  simp only [←pow_mul,show 2*2=4 by decide] at h'
  rw [show 4=2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans h'

def phaseSize (U : ℝ) (f : ℝ → ℝ) (p q : ℤ) : ℝ :=
  ‖∑ n ∈ Icc p q, eK (f n)‖ / U

def phaseShift (h : ℤ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - f (x+h)

theorem normalized_vdc_mean (f : ℝ → ℝ) (p q : ℤ) (L : ℕ)
    (hL : 1 ≤ L) {U : ℝ} (hLU : (L:ℝ) ≤ U) (hs : ((Icc p q).card:ℝ) ≤ U) :
    phaseSize U f p q ^ 2 ≤ 2*(1/(L:ℝ)) +
      4*shiftMean L (fun h => phaseSize U (phaseShift h f) p (q-h)) := by
  have hU : 0 < U := (show 0 < (L:ℝ) by exact_mod_cast hL).trans_le hLU
  have h := interval_vdc_mean f p q L hL hLU hs
  unfold phaseSize
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hU)).mpr
  apply h.trans_eq
  dsimp only [phaseShift,phaseCorr,shiftMean]
  rw [←Finset.sum_div]
  field_simp

def shiftRoot (h : ℤ) : ℝ := Real.sqrt (h:ℝ)
def shiftInvRoot (h : ℤ) : ℝ := 1/Real.sqrt (h:ℝ)

theorem shiftMean_root (L : ℕ) : shiftMean L shiftRoot ≤ Real.sqrt L := by
  apply (shiftMean_mono L (G := fun _ => Real.sqrt L) (fun d hd => ?_)).trans
    (shiftMean_const L (Real.sqrt_nonneg _))
  exact Real.sqrt_le_sqrt (by exact_mod_cast (mem_Ico.mp hd).2.le)

private theorem inverse_root_sum (n : ℕ) :
    ∑ i ∈ Ico (1:ℤ) ((n:ℤ)+1), shiftInvRoot i ≤ 2*Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : ((n+1:ℕ):ℤ) = (n:ℤ)+1 := by push_cast; rfl
    rw [hcast,←Finset.insert_Ico_right_eq_Ico_add_one (show (1:ℤ) ≤ n+1 by omega),
      sum_insert Finset.right_notMem_Ico]
    have hs : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have hrec : 1/Real.sqrt ((n:ℝ)+1) ≤ 2*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n) := by
      apply (div_le_iff₀ hs).mpr
      nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1),Real.sq_sqrt (Nat.cast_nonneg n),
        sq_nonneg (Real.sqrt ((n:ℝ)+1)-Real.sqrt n)]
    simp only [shiftInvRoot,Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.cast_succ]
    dsimp only [shiftInvRoot] at ih
    linarith only [hrec,ih]

theorem shiftMean_invRoot (L : ℕ) (hL : 1 ≤ L) : shiftMean L shiftInvRoot ≤ 2/Real.sqrt L := by
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  apply (div_le_iff₀ hLr).mpr
  have hsub : Ico (1:ℤ) L ⊆ Ico (1:ℤ) (L+1) := Ico_subset_Ico_right (by omega)
  calc
    _ ≤ ∑ i ∈ Ico (1:ℤ) (L+1), shiftInvRoot i := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))
    _ ≤ 2*Real.sqrt L := inverse_root_sum L
    _ = _ := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hLr)]
      nlinarith only [Real.sq_sqrt hLr.le]


end
end RivatSargos2001

end Endpoint
end PartShifts
