import Mathlib
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.SawtoothVaaler
import Conjectures.Goldbach.DivisorCountSubpower
import Conjectures.Goldbach.SurplusAffineBlock

/- The congruence count is evaluated on closed intervals. On the large
   dyadic rectangles a single Abel summation in the first
   variable absorbs the smooth phase in the second coefficient. The two
   endpoints are then bounded by the verified Vaaler estimate. -/

noncomputable section

open Finset
open scoped ComplexConjugate
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
open Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares

namespace Z11

/- Reflection with a small shift preserves all Fourier magnitudes.
   Choose the shift inside the available gap, also when some x n is integral. -/
private lemma reflect_shift (s : Finset ℕ) (x : ℕ → ℝ) {u : ℝ} (hu : 0 < u) :
    ∃ t : ℝ, 0 < t ∧ t ≤ u ∧
      ∀ n ∈ s, saw (x n) - saw (-(x n) - t) = 2 * (Int.fract (x n) - 1/2) + t := by
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun n => Int.fract (x n)) hs
    have hp : 0 < (1 - Int.fract (x m)) / 2 := by linarith [Int.fract_lt_one (x m)]
    let t := min u ((1 - Int.fract (x m)) / 2)
    have ht : 0 < t := lt_min hu hp
    have ht' : t ≤ (1 - Int.fract (x m)) / 2 := min_le_right _ _
    refine ⟨t, ht, min_le_left _ _, ?_⟩
    intro n hn
    have h0 := Int.fract_nonneg (x n)
    have h1 : Int.fract (x n) + t < 1 := by linarith [hmax n hn]
    unfold Int.fract at h0 h1
    have hfloor : ⌊-(x n) - t⌋ = -⌊x n⌋ - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    unfold saw Int.fract
    rw [hfloor]
    push_cast
    ring
  · exact ⟨u,hu,le_rfl,fun i hi => (hs ⟨i, hi⟩).elim⟩

private def fourierPhase (s : Finset ℕ) (w x : ℕ → ℝ) (h : ℤ) : ℂ :=
  ∑ n ∈ s, (w n : ℂ) * ePhase ((h:ℝ) * x n)

private lemma fourierPhase_neg (s : Finset ℕ) (w x : ℕ → ℝ) (h : ℤ) :
    ‖fourierPhase s w x (-h)‖ = ‖fourierPhase s w x h‖ := by
  have he : fourierPhase s w x (-h) = conj (fourierPhase s w x h) := by
    simp only [fourierPhase, map_sum, map_mul, Complex.conj_ofReal, star_ePhase, Int.cast_neg, neg_mul]
  rw [he, Complex.norm_conj]

private lemma fourierPhase_shift (s : Finset ℕ) (w x : ℕ → ℝ) (h : ℤ) (t : ℝ) :
    ‖fourierPhase s w (fun n => -(x n) - t) h‖ = ‖fourierPhase s w x h‖ := by
  have he : fourierPhase s w (fun n => -(x n) - t) h =
      fourierPhase s w x (-h) * ePhase (-((h:ℝ)*t)) := by
    unfold fourierPhase
    rw [sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_assoc, ← ePhase_add, Int.cast_neg]
    rw [show (h:ℝ) * (-(x n) - t) = -(h:ℝ) * x n + -(h*t) by ring]
  rw [he, norm_mul, norm_ePhase, mul_one, fourierPhase_neg]

private lemma fourierPhase_bounds (s : Finset ℕ) (w x : ℕ → ℝ) {H : ℕ} {B : ℝ}
    (hw : ∀ h : ℕ, 1 ≤ h → h ≤ H → ‖∑ i ∈ s, (w i : ℂ) * ePhase ((h:ℝ) * x i)‖ ≤ B)
    (k : ℤ) (hk : k ∈ Icc (-(H : ℤ)) H) (hk0 : k ≠ 0) :
    ‖fourierPhase s w x k‖ ≤ B := by
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  have pos (a : ℤ) (ha : 0 < a) (ha' : a ≤ H) : ‖fourierPhase s w x a‖ ≤ B := by
    have he : a = (a.toNat : ℤ) := by omega
    rw [he]
    simpa only [fourierPhase, Int.cast_natCast] using hw a.toNat (by omega) (by omega)
  by_cases h : 0 < k
  · exact pos k h hk₂
  · rw [← fourierPhase_neg]
    exact pos (-k) (by omega) (by omega)

private lemma card_freq {H : ℕ} (hH : 2 ≤ H) :
    ((Icc (-(H:ℤ)) H).card : ℝ) ≤ 3 * (H:ℝ) := by
  have h : (Icc (-(H:ℤ)) H).card ≤ 3 * H := by rw [Int.card_Icc]; omega
  exact_mod_cast h

private lemma main_freq (s : Finset ℕ) (w x : ℕ → ℝ) (t : ℝ)
    {H : ℕ} (hH : 2 ≤ H) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ h : ℕ, 1 ≤ h → h ≤ H → ‖∑ i ∈ s, (w i : ℂ) * ePhase ((h:ℝ) * x i)‖ ≤ B) :
    (∑ h ∈ (Icc (-(H:ℤ)) H).filter (fun h => h ≠ 0), (1 / (2 * Real.pi * |(h:ℝ)|)) *
        ‖∑ n ∈ s, (w n : ℂ) * (ePhase ((h:ℝ) * x n) - ePhase ((h:ℝ) * (-(x n) - t)))‖) ≤
      6 * H * B := by
  let J := (Icc (-(H:ℤ)) H).filter (fun h => h ≠ 0)
  have hj : (J.card:ℝ) ≤ 3 * H :=
    (Nat.cast_le.mpr <| card_filter_le _ _).trans (card_freq hH)
  have hm (h : ℤ) (hh : h ∈ J) : (1 / (2 * Real.pi * |(h:ℝ)|)) *
      ‖∑ n ∈ s, (w n : ℂ) * (ePhase ((h:ℝ) * x n) - ePhase ((h:ℝ) * (-(x n) - t)))‖ ≤ 2 * B := by
    obtain ⟨hh',h0⟩ := mem_filter.mp hh
    have hh1 : (1:ℝ) ≤ |(h:ℝ)| := by
      have hi : (1:ℤ) ≤ |h| := by
        by_cases hn : 0 < h
        · exact le_trans (by omega : (1:ℤ) ≤ h) (le_abs_self h)
        · exact le_trans (by omega : (1:ℤ) ≤ -h) (neg_le_abs h)
      exact_mod_cast hi
    have hπ : 1 ≤ 2 * Real.pi * |(h:ℝ)| := by
      exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hh1
    have hc := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hπ
    rw [div_one] at hc
    have hp := fourierPhase_bounds s w x hw h hh' h0
    have heq : (∑ n ∈ s, (w n : ℂ) *
        (ePhase ((h:ℝ) * x n) - ePhase ((h:ℝ) * (-(x n) - t)))) =
        fourierPhase s w x h - fourierPhase s w (fun n => -(x n) - t) h := by
      unfold fourierPhase
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun _ _ => mul_sub _ _ _)
    rw [heq]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) hc)
    refine (norm_sub_le _ _).trans ?_
    rw [fourierPhase_shift]
    linarith
  refine (sum_le_sum hm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 2 * B)).trans_eq (by ring)

private lemma error_freq (s : Finset ℕ) (w x : ℕ → ℝ) (t : ℝ)
    {H : ℕ} (hH : 2 ≤ H) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ h : ℕ, 1 ≤ h → h ≤ H → ‖∑ i ∈ s, ((|w i| : ℝ) : ℂ) * ePhase ((h:ℝ) * x i)‖ ≤ B) :
    (∑ h ∈ Icc (-(H:ℤ)) H,
        (‖∑ n ∈ s, ((|w n| : ℝ) : ℂ) * ePhase ((h:ℝ) * x n)‖ +
         ‖∑ n ∈ s, ((|w n| : ℝ) : ℂ) * ePhase ((h:ℝ) * (-(x n) - t))‖)) ≤
      2 * (∑ n ∈ s, |w n|) + 6 * H * B := by
  let a : ℕ → ℝ := fun n => |w n|
  let I := Icc (-(H:ℤ)) H
  have h0 : (0:ℤ) ∈ I := mem_Icc.mpr ⟨by omega,by omega⟩
  have h0' : ‖fourierPhase s a x 0‖ = ∑ n ∈ s, |w n| := by
    have hpos : 0 ≤ ∑ n ∈ s, |w n| := sum_nonneg (fun n _ => abs_nonneg _)
    simp only [fourierPhase, Int.cast_zero, zero_mul, ePhase_zero, mul_one, a, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  have hi : ((I.erase 0).card:ℝ) ≤ 3 * H :=
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (card_freq hH)
  change (∑ h ∈ I, (‖fourierPhase s a x h‖ + ‖fourierPhase s a (fun n => -(x n) - t) h‖)) ≤ _
  simp_rw [fourierPhase_shift]
  rw [← add_sum_erase I _ h0, h0', ← two_mul]
  apply add_le_add_right
  have hm (h : ℤ) (hh : h ∈ I.erase 0) : ‖fourierPhase s a x h‖ + ‖fourierPhase s a x h‖ ≤ 2 * B := by
    obtain ⟨hh',hhI⟩ := mem_erase.mp hh
    have hp := fourierPhase_bounds s a x ha h hhI hh'
    linarith
  refine (sum_le_sum hm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 2 * B)).trans_eq (by ring)

private lemma vaaler_arith {H B M R S t : ℝ} (hH : 2 ≤ H) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (ht : 0 < t) (ht' : t ≤ 1 / H) (hR : |R| ≤ M)
    (hv : |2 * S + t * R| ≤ 6 * H * B + 54 * Real.pi ^ 2 / H * (2 * M + 6 * H * B)) :
    |S| ≤ 4096 * (M/H + H*B) := by
  have hHp : 0 < H := by linarith
  have hπ : 54 * Real.pi ^ 2 ≤ 864 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  have h1 : |2 * S + t * R| ≤ 6 * H * B + 864 / H * (2 * M + 6 * H * B) :=
    hv.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hπ hHp.le) (by positivity)) _)
  have h2 : |t * R| ≤ M / H := by
    rw [abs_mul,abs_of_pos ht,← one_div_mul_eq_div]
    exact mul_le_mul ht' hR (abs_nonneg _) (by positivity)
  have h3 := (abs_sub (2 * S + t * R) (t * R)).trans (add_le_add h1 h2)
  rw [add_sub_cancel_right, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h3
  have h4 : 864 / H * (2 * M + 6 * H * B) = 1728 * (M / H) + 5184 * B := by
    field_simp
    ring
  rw [h4] at h3
  have hm : 0 ≤ M / H := by positivity
  linarith [mul_le_mul_of_nonneg_right hH hB]

private lemma vaaler_nat (s : Finset ℕ) (w x : ℕ → ℝ) (H : ℕ) (hH : 2 ≤ H)
    (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ h : ℕ, 1 ≤ h → h ≤ H → ‖∑ i ∈ s, (w i : ℂ) * ePhase ((h:ℝ) * x i)‖ ≤ B)
    (ha : ∀ h : ℕ, 1 ≤ h → h ≤ H → ‖∑ i ∈ s, ((|w i| : ℝ) : ℂ) * ePhase ((h:ℝ) * x i)‖ ≤ B) :
    |∑ i ∈ s, w i * (Int.fract (x i) - 1/2)| ≤ 4096 * ((∑ i ∈ s, |w i|)/(H:ℝ) + H*B) := by
  have hH' : 2 ≤ (H:ℝ) := by exact_mod_cast hH
  have hHp : 0 < (H:ℝ) := by linarith
  obtain ⟨t,ht,ht',hshift⟩ := reflect_shift s x (show 0 < 1/(H:ℝ) by positivity)
  let z : ℕ → ℂ := fun i => if w i < 0 then -1 else 1
  have hz (i : ℕ) (_ : i ∈ s) : ‖z i‖ = 1 := by
    unfold z
    split_ifs <;> simp
  have hsign (i : ℕ) : ((|w i|:ℝ):ℂ) * z i = (w i:ℂ) := by
    unfold z
    split_ifs with hi
    · simp [abs_of_neg hi]
    · simp [abs_of_nonneg (le_of_not_gt hi)]
  have hv := vaaler_saw_diff_bound hH s (fun i => |w i|) z (fun i => -(x i) - t) x
    (fun i _ => abs_nonneg _) hz
  simp_rw [hsign] at hv
  have heq : (∑ i ∈ s, (w i:ℂ) * ((saw (x i) - saw (-(x i) - t) : ℝ) : ℂ)) =
      ((2 * (∑ i ∈ s, w i * (Int.fract (x i) - 1/2)) + t * (∑ i ∈ s, w i) : ℝ) : ℂ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, Complex.ofReal_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [hshift i hi]
    push_cast
    ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at hv
  exact vaaler_arith hH' hB (sum_nonneg fun _ _ => abs_nonneg _) ht ht'
    (abs_sum_le_sum_abs _ _) <|
      hv.trans (add_le_add (main_freq s w x t hH hB hw)
        (mul_le_mul_of_nonneg_left (error_freq s w x t hH hB ha) (by positivity)))

private def reindex {ι : Type*} (s : Finset ι) (w : ι → ℝ) (n : ℕ) : ℝ :=
  if h : n < s.card then w (s.equivFin.symm ⟨n,h⟩) else 0

private lemma reindex_sum {ι : Type*} {β : Type*} [AddCommMonoid β]
    (s : Finset ι) (w x : ι → ℝ) (f : ℝ → ℝ → β) :
    (∑ n ∈ range s.card, f (reindex s w n) (reindex s x n)) = ∑ i ∈ s, f (w i) (x i) := by
  classical
  apply sum_bij (fun n hn => (s.equivFin.symm ⟨n,mem_range.mp hn⟩).val)
  · exact fun n hn => (s.equivFin.symm ⟨n,mem_range.mp hn⟩).property
  · intro n hn m hm h
    exact congrArg Fin.val (s.equivFin.symm.injective (Subtype.ext h))
  · intro i hi
    refine ⟨(s.equivFin ⟨i,hi⟩).val, mem_range.mpr (s.equivFin ⟨i,hi⟩).isLt, ?_⟩
    simp
  · intro n hn
    simp [reindex, mem_range.mp hn]

theorem vaaler {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (H : ℕ) (hH : 2 ≤ H)
    (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ h : ℕ, 1 ≤ h → h ≤ H → ‖∑ i ∈ s, (w i : ℂ) * ePhase ((h:ℝ) * x i)‖ ≤ B)
    (ha : ∀ h : ℕ, 1 ≤ h → h ≤ H → ‖∑ i ∈ s, ((|w i| : ℝ) : ℂ) * ePhase ((h:ℝ) * x i)‖ ≤ B) :
    |∑ i ∈ s, w i * (Int.fract (x i) - 1/2)| ≤ 4096 * ((∑ i ∈ s, |w i|)/(H:ℝ) + H*B) := by
  rw [← reindex_sum s w x (fun a b => a * (Int.fract b - 1/2)),
      ← reindex_sum s w x (fun a _ => |a|)]
  apply vaaler_nat _ _ _ H hH B hB
  · intro h h1 h2
    rw [reindex_sum s w x (fun a b => (a:ℂ) * ePhase ((h:ℝ) * b))]
    exact hw h h1 h2
  · intro h h1 h2
    rw [reindex_sum s w x (fun a b => ((|a| : ℝ) : ℂ) * ePhase ((h:ℝ) * b))]
    exact ha h h1 h2

end Z11
end

namespace Z11

lemma cutoff {n : ℝ} (hn : 1 ≤ n) (hh : 2 ≤ n^((3:ℝ)/1000)) :
    ∃ H : ℕ, 2 ≤ H ∧ (H:ℝ) ≤ n^((3:ℝ)/1000) ∧
      4096 * ((5 * n^((1002:ℝ)/1000))/(H:ℝ) + H * (325 * n^((989:ℝ)/1000))) ≤
        2000000 * n^((999:ℝ)/1000) := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  let H := ⌊n^((3:ℝ)/1000)⌋₊
  have hH : 2 ≤ H := Nat.le_floor (by simpa using hh)
  have h2 : 2 ≤ (H:ℝ) := by exact_mod_cast hH
  have hH0 : 0 < (H:ℝ) := by linarith
  have hu : (H:ℝ) ≤ n^((3:ℝ)/1000) := Nat.floor_le (by positivity)
  have ht : n^((3:ℝ)/1000) < (H:ℝ) + 1 := Nat.lt_floor_add_one _
  have hl : n^((3:ℝ)/1000) ≤ 2 * (H:ℝ) := by linarith
  refine ⟨H, hH, hu, ?_⟩
  have hfirst : (5 * n^((1002:ℝ)/1000))/(H:ℝ) ≤ 10 * n^((999:ℝ)/1000) := by
    rw [div_le_iff₀ hH0, show (1002:ℝ)/1000 = 999/1000 + 3/1000 by norm_num,
      Real.rpow_add hn0]
    calc
      _ ≤ 5 * (n^((999:ℝ)/1000) * (2 * (H:ℝ))) := by gcongr
      _ = _ := by ring
  have hsecond : (H:ℝ) * (325 * n^((989:ℝ)/1000)) ≤ 325 * n^((999:ℝ)/1000) := by
    calc
      _ ≤ n^((3:ℝ)/1000) * (325 * n^((989:ℝ)/1000)) := by gcongr
      _ = 325 * n^((3:ℝ)/1000 + 989/1000) := by rw [Real.rpow_add hn0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by norm_num)
  linarith [show 0 < n^((999:ℝ)/1000) by positivity]

end Z11

open Finset Filter

namespace ZThin

noncomputable def twin (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1

lemma twin_lower : (1 : ℝ) / 2 ≤ ∏' p : ℕ, twin p := by
  by_cases ht : Multipliable twin
  · have aux : ∀ m : ℕ, 2 ≤ m →
        (m : ℝ) / (2 * (m - 1 : ℝ)) ≤ ∏ p ∈ range (m + 1), twin p := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num [prod_range_succ, twin]
      | succ n hn ih =>
        have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hn0 : (0 : ℝ) < n := by linarith
        have hsub : (0 : ℝ) < n - 1 := by linarith
        have hfac : 1 - 1 / (n : ℝ)^2 ≤ twin (n+1) := by
          unfold twin
          split
          · simp
          · exact sub_le_self _ (by positivity)
        rw [prod_range_succ]
        refine le_trans ?_ (mul_le_mul ih hfac ?_ ?_)
        · push_cast
          rw [add_sub_cancel_right]
          apply le_of_eq
          field_simp
          ring
        · apply sub_nonneg.mpr
          rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)]
          nlinarith
        · exact le_trans (by positivity) ih
    apply ge_of_tendsto ht.tendsto_prod_tprod_nat
    filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hm : 2 ≤ m := by omega
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    apply le_trans _ (aux m hm)
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (m - 1 : ℝ))]
    linarith
  · rw [tprod_eq_one_of_not_multipliable ht]
    norm_num

theorem sigma (N : ℕ) : 1 ≤ 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2) := by
  have ht : (1 : ℝ) ≤ 2 * (∏' p : ℕ, twin p) := by linarith [twin_lower]
  refine one_le_mul_of_one_le_of_one_le ht (one_le_prod₀ ?_)
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith : 0 < (p : ℝ) - 2)]
  linarith

end ZThin

open Filter

set_option maxRecDepth 4096 in
theorem Z11.limit (C η : ℝ) (hC : 0 < C) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let L := Real.log (N:ℝ)
    let lo := (N:ℝ)/L^300
    1 ≤ N ∧ 1 ≤ L ∧ 2 ≤ lo ∧ 2*lo ≤ (N:ℝ) ∧ 2 ≤ (N:ℝ)^((3:ℝ)/1000) ∧
    C * (N:ℝ)^((1:ℝ)/2000) * (2 * ((1+2*L)^2 * (2000000 * (N:ℝ)^((999:ℝ)/1000)))) ≤
      η * ((N:ℝ)/L^2) := by
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hrpow := (tendsto_rpow_atTop (show (0:ℝ) < 3/1000 by norm_num)).comp hnat
  have hp := ((isLittleO_log_rpow_rpow_atTop (300:ℝ) (show (0:ℝ) < 1 by norm_num)).comp_tendsto
    hnat).bound (show (0:ℝ)<1/2 by norm_num)
  have h4 := ((isLittleO_log_rpow_rpow_atTop (4:ℝ) (show (0:ℝ) < 1/2000 by norm_num)).comp_tendsto
    hnat).bound (show 0 < η/(36000000*C) by positivity)
  refine eventually_atTop.1 ?_
  filter_upwards [hp,h4,hlog.eventually (eventually_ge_atTop 2),
    hrpow.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with n hp' h4' hl2 hr hn
  intro L lo
  change 2 ≤ L at hl2
  have hl1 : 1 ≤ L := by linarith
  have hl0 : 0 < L := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  change ‖L ^ (300:ℝ)‖ ≤ 1/2 * ‖(n:ℝ)^((1:ℝ))‖ at hp'
  rw [show (300:ℝ) = ((300:ℕ):ℝ) by norm_num, Real.rpow_natCast,Real.rpow_one,
    Real.norm_of_nonneg (pow_nonneg hl0.le 300), Real.norm_of_nonneg hn0.le] at hp'
  change ‖L ^ (4:ℝ)‖ ≤ η/(36000000*C) * ‖(n:ℝ)^((1:ℝ)/2000)‖ at h4'
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg hl0.le 4),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at h4'
  refine ⟨hn,hl1,?_,?_,hr,?_⟩
  · apply (le_div_iff₀ (pow_pos hl0 300)).mpr
    linarith
  · have hl : 2 ≤ L^300 := hl2.trans ((pow_one L).symm.le.trans
      (pow_le_pow_right₀ hl1 (by decide : (1:ℕ) ≤ 300)))
    unfold lo
    rw [← mul_div_assoc,div_le_iff₀ (pow_pos hl0 300),mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hl hn0.le
  · rw [← mul_div_assoc,le_div_iff₀ (pow_pos hl0 2)]
    have hsq : (1+2*L)^2 ≤ (3*L)^2 := by
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ C * (n:ℝ)^((1:ℝ)/2000) *
            (2 * ((3*L)^2 * (2000000 * (n:ℝ)^((999:ℝ)/1000)))) * L^2 := by gcongr
      _ = 36000000*C * ((n:ℝ)^((1:ℝ)/2000) * (n:ℝ)^((999:ℝ)/1000)) * L^4 := by ring
      _ ≤ 36000000*C * ((n:ℝ)^((1:ℝ)/2000) * (n:ℝ)^((999:ℝ)/1000)) *
            (η/(36000000*C) * (n:ℝ)^((1:ℝ)/2000)) := by gcongr
      _ = η * (((n:ℝ)^((1:ℝ)/2000) * (n:ℝ)^((999:ℝ)/1000)) * (n:ℝ)^((1:ℝ)/2000)) := by
            field_simp
      _ = η * (n:ℝ) := by rw [← Real.rpow_add hn0,← Real.rpow_add hn0];norm_num

namespace Z11
open Finset ArithmeticFunction
noncomputable section

def count (N : ℕ) (lo : ℝ) (k d e : ℕ) : ℝ :=
  (((Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) =>
    lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ) ∧ k*d ∣ x ∧ e ∣ N-x).card : ℝ)

def valid (N : ℕ) (lo : ℝ) := (Icc (2:ℕ) (N-2)).filter fun (x : ℕ) =>
  x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)

def allowed (N : ℕ) (Z : ℝ) := (Icc 1 N).filter fun (d : ℕ) =>
  (d:ℝ) ≤ Z ∧ d.Coprime N

def unitCount (N : ℕ) (lo : ℝ) (d e : ℕ) : ℝ :=
  (((valid N lo).filter fun (x : ℕ) => d ∣ x ∧ e ∣ N-x).card : ℝ)

lemma mu_one (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ n.divisors, (moebius k : ℝ)) = if n = 1 then 1 else 0 := by
  have h : ∀ m : ℕ, 0 < m → (∑ i ∈ m.divisors, if i = 1 then (1:ℝ) else 0) = 1 := by
    intro m hm
    simp [Nat.mem_divisors,hm.ne']
  have he := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => if i = 1 then (1:ℝ) else 0) (g := fun _ => 1)).mp h n hn
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => (moebius a : ℝ) * 1)] at he
  simpa using he

lemma mu_ratio (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ N.divisors, (moebius k : ℝ) / k) = (N.totient:ℝ) / N := by
  have h : ∀ m : ℕ, 0 < m → (∑ i ∈ m.divisors, (i.totient:ℝ)) = m := by
    intro m _
    exact_mod_cast Nat.sum_totient m
  have he := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => (i.totient:ℝ)) (g := fun m => (m:ℝ))).mp h N hN
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℝ) * (b:ℝ))] at he
  rw [← he,Finset.sum_div]
  refine sum_congr rfl ?_
  intro k hk
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hd := Nat.dvd_of_mem_divisors hk
  have hk' : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_dvd_of_pos hd hN
  have hmul : (k:ℝ)*((N/k:ℕ):ℝ) = N := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [div_eq_div_iff hk'.ne' hN'.ne']
  linear_combination - (moebius k : ℝ) * hmul

lemma mu_unit (N x : ℕ) (hN : 0 < N) :
    (if x.Coprime N then (1:ℝ) else 0) =
      ∑ k ∈ N.divisors, if k ∣ x then (moebius k:ℝ) else 0 := by
  have hg : 0 < Nat.gcd x N := Nat.gcd_pos_of_pos_right x hN
  have hs : N.divisors.filter (fun k => k ∣ x) = (Nat.gcd x N).divisors := by
    ext k
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨u,_⟩,v⟩ => ⟨⟨v,u⟩,hg.ne'⟩,fun ⟨⟨v,u⟩,_⟩ => ⟨⟨u,hN.ne'⟩,v⟩⟩
  rw [← sum_filter,hs,mu_one _ hg]

lemma unitCount_eq (N : ℕ) (lo : ℝ) (d e : ℕ) (hN : 0 < N) (hd : d.Coprime N) :
    unitCount N lo d e = ∑ k ∈ N.divisors, (moebius k:ℝ) * count N lo k d e := by
  let A := (Icc (2:ℕ) (N-2)).filter fun (x : ℕ) =>
    lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ) ∧ d ∣ x ∧ e ∣ N-x
  have hs : (valid N lo).filter (fun x => d ∣ x ∧ e ∣ N-x) =
      A.filter (fun x => x.Coprime N) := by
    ext x
    simp only [A,valid,mem_filter]
    tauto
  have hc (k : ℕ) (hk : k ∈ N.divisors) :
      count N lo k d e = ((A.filter (fun x => k ∣ x)).card:ℝ) := by
    have cop : k.Coprime d := (Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors hk) hd).symm
    have hi (x : ℕ) : k*d ∣ x ↔ k ∣ x ∧ d ∣ x :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
       fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    unfold count
    apply congrArg (fun s : Finset ℕ => (s.card:ℝ))
    ext x
    simp only [A,mem_filter,hi]
    tauto
  unfold unitCount
  rw [hs,← sum_boole]
  simp_rw [mu_unit N _ hN]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k hk
  rw [hc k hk,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

lemma truncate (N n : ℕ) (Z L : ℝ) (f : ℕ → ℝ)
    (hn : 0 < n) (hn' : n ≤ N) (hc : n.Coprime N) (hZ : 0 < Z) (hL : 0 < L) :
    (∑ d ∈ n.divisors, (moebius d:ℝ) * f d * max (Real.log (Z/d)/L) 0) =
      ∑ d ∈ (allowed N Z).filter (fun d => d ∣ n),
        (moebius d:ℝ) * f d * Real.log (Z/d) / L := by
  symm
  refine Eq.trans ?_ (sum_subset (s₁ := (allowed N Z).filter (fun d => d ∣ n))
    (s₂ := n.divisors) ?_ ?_)
  · refine sum_congr rfl ?_
    intro d hd
    obtain ⟨hd',hdn⟩ := mem_filter.mp hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_dvd_of_pos hdn hn
    have hp := Real.log_nonneg ((one_le_div hd0).mpr (mem_filter.mp hd').2.1)
    rw [max_eq_left (div_nonneg hp hL.le),mul_div_assoc]
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn.ne'⟩
  intro d hd hne
  have hdn := Nat.dvd_of_mem_divisors hd
  have hd0 := Nat.pos_of_dvd_of_pos hdn hn
  have hd0' : (0:ℝ) < d := by exact_mod_cast hd0
  have hgt : Z < d := by
    by_contra! h
    exact hne (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hd0,(Nat.le_of_dvd hn hdn).trans hn'⟩,
        h,Nat.Coprime.of_dvd_left hdn hc⟩,hdn⟩)
  have hp := Real.log_nonpos (div_nonneg hZ.le hd0'.le) ((div_le_one hd0').mpr hgt.le)
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hp hL.le),mul_zero]

end
end Z11

namespace Z11
open Finset ArithmeticFunction
noncomputable section

lemma count_pairs (N : ℕ) (lo : ℝ) (F : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ x ∈ valid N lo, (∑ d ∈ F.filter (fun d => d ∣ x), a d) *
      ∑ e ∈ F.filter (fun e => e ∣ N-x), b e) =
    ∑ d ∈ F, ∑ e ∈ F.filter (d.Coprime ·), a d * b e * unitCount N lo d e := by
  symm
  calc
    _ = ∑ d ∈ F, ∑ e ∈ F, a d * b e * unitCount N lo d e := by
      refine sum_congr rfl fun d _ => sum_subset (filter_subset _ _) ?_
      intro e he hde
      have hh : (valid N lo).filter (fun x => d ∣ x ∧ e ∣ N-x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx,hd,he'⟩ := mem_filter.mp hx
        obtain ⟨hi,hc,_⟩ := mem_filter.mp hx
        have hxN : x ≤ N := (mem_Icc.mp hi).2.trans (Nat.sub_le _ _)
        have hxy := (Nat.coprime_sub_self_right hxN).mpr hc
        exact hde (mem_filter.mpr ⟨he,Nat.Coprime.of_dvd hd he' hxy⟩)
      simp [unitCount,hh]
    _ = ∑ d ∈ F, ∑ e ∈ F, ∑ x ∈ valid N lo,
        if d ∣ x ∧ e ∣ N-x then a d * b e else 0 := by
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    _ = ∑ d ∈ F, ∑ x ∈ valid N lo, ∑ e ∈ F,
        if d ∣ x ∧ e ∣ N-x then a d * b e else 0 := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [sum_filter,sum_filter,sum_mul]
      refine sum_congr rfl ?_
      intro d hd
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro e he
      by_cases h : d ∣ x <;> by_cases h' : e ∣ N-x <;> simp [h,h']

lemma reorder (K F : Finset ℕ) (μ : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ k ∈ K, μ k * ∑ d ∈ F, ∑ e ∈ F.filter (d.Coprime ·), f k d e) =
    ∑ d ∈ F, ∑ e ∈ F.filter (d.Coprime ·), ∑ k ∈ K, μ k * f k d e := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma actual (N : ℕ) (Z lo : ℝ) (a b : ℕ → ℝ) (hN : 0 < N) :
    let F := allowed N Z
    (∑ x ∈ valid N lo, (∑ d ∈ F.filter (fun d => d ∣ x), a d) *
      ∑ e ∈ F.filter (fun e => e ∣ N-x), b e) =
    ∑ k ∈ N.divisors, (moebius k:ℝ) *
      ∑ d ∈ F, ∑ e ∈ F.filter (d.Coprime ·), a d * b e * count N lo k d e := by
  intro F
  rw [count_pairs,reorder]
  refine sum_congr rfl ?_
  intro d hd
  have hc := (mem_filter.mp hd).2.2
  refine sum_congr rfl ?_
  intro e he
  rw [unitCount_eq N lo d e hN hc,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma transpose (F : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ e ∈ F, ∑ d ∈ F.filter (fun d => d.Coprime e), f d e) =
    ∑ d ∈ F, ∑ e ∈ F.filter (d.Coprime ·), f d e := by
  simp_rw [sum_filter]
  rw [sum_comm]

lemma main_count (N : ℕ) (lo L : ℝ) (F : Finset ℕ) (u v : ℕ → ℝ) (hN : 0 < N) :
    ((N:ℝ)-2*lo) * ((Nat.totient N:ℝ)/N) / L^2 *
      (∑ e ∈ F, v e / e * ∑ d ∈ F.filter (fun d => d.Coprime e), u d / d) =
    ∑ k ∈ N.divisors, (moebius k:ℝ) * ∑ d ∈ F, ∑ e ∈ F.filter (d.Coprime ·),
      (u d / L) * (v e / L) * (((N:ℝ)-2*lo)/((k:ℝ)*d*e)) := by
  rw [reorder]
  simp_rw [mul_sum]
  rw [transpose]
  refine sum_congr rfl ?_
  intro d hd
  refine sum_congr rfl ?_
  intro e he
  rw [← mu_ratio N hN]
  simp only [div_eq_mul_inv]
  rw [mul_sum,sum_mul,sum_mul]
  refine sum_congr rfl ?_
  intro k hk
  simp only [mul_inv_rev]
  ring

end
end Z11

namespace Z11

theorem expand (N : ℕ) (Z lo L M : ℝ) (U C : ℕ → ℝ)
    (hN : 0 < N) (hZ : 0 < Z) (hL : 0 < L) :
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let model := ((N:ℝ)-2*lo) * ((Nat.totient N:ℝ)/N) / L^2 * (∑ e ∈ F Z, q Z C e / e * ∑ d ∈ (F Z).filter (fun d => d.Coprime e), q Z U d / d) / M
    let a := fun d => q Z U d / L
    let b := fun e => q Z C e / L
    br (S Z U) (S Z C) - model =
    (∑ k ∈ N.divisors, μ k * ∑ d ∈ F Z, ∑ e ∈ (F Z).filter (d.Coprime ·),
      a d * b e * (Z11.count N lo k d e - ((N:ℝ)-2*lo)/((k:ℝ)*d*e))) / M := by
  intro X br μ t S F q model a b
  have hc : (∑ x ∈ X, S Z U x * S Z C (N-x)) =
      ∑ k ∈ N.divisors, μ k * ∑ d ∈ F Z, ∑ e ∈ (F Z).filter (d.Coprime ·),
        a d * b e * Z11.count N lo k d e := by
    refine Eq.trans ?_ (actual N Z lo a b hN)
    refine Finset.sum_congr rfl ?_
    intro x hx
    obtain ⟨hi,hx',_⟩ := Finset.mem_filter.mp hx
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
    have hxN : x ≤ N := by omega
    exact congrArg₂ (· * ·) (truncate N x Z L U (by omega) hxN hx' hZ hL)
      (truncate N (N-x) Z L C (by omega) (Nat.sub_le _ _) ((Nat.coprime_self_sub_left hxN).mpr hx') hZ hL)
  have hm : model =
      (∑ k ∈ N.divisors, μ k * ∑ d ∈ F Z, ∑ e ∈ (F Z).filter (d.Coprime ·),
        a d * b e * (((N:ℝ)-2*lo)/((k:ℝ)*d*e))) / M :=
    congrArg (fun u : ℝ => u / M) (main_count N lo L (F Z) (q Z U) (q Z C) hN)
  unfold br
  rw [hc,hm,← sub_div]
  simp only [mul_sub,Finset.sum_sub_distrib]

end Z11
open Finset

namespace Z11

noncomputable def phase (T : ℝ) (J : ℤ) (d e : ℕ) : ℝ :=
  T/((d:ℝ)*e) + (J:ℝ) * (((d:ZMod e)⁻¹).val:ℝ) / e

noncomputable def psi (x : ℝ) : ℝ := Int.fract x - 1/2

private lemma crt_hit {N k d e x : ℕ} (hkn : k ∣ N) (he : 0 < e)
    (hc : (k*d).Coprime e) (hx : x ≤ N) :
    k*d ∣ x ∧ e ∣ N-x ↔
      Nat.ModEq (k*d*e) (k*d*((N/k)*((d:ZMod e)⁻¹).val)) x := by
  let _ : NeZero e := ⟨he.ne'⟩
  let r := ((d:ZMod e)⁻¹).val
  let a := k*d*((N/k)*r)
  have hd : d.Coprime e := hc.coprime_dvd_left (dvd_mul_left _ _)
  have h0 : Nat.ModEq (k*d) a 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have h1 : Nat.ModEq e a N := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hinv : (d:ZMod e) * r = 1 := by
      unfold r
      rw [ZMod.natCast_zmod_val]
      exact ZMod.coe_mul_inv_eq_one d hd
    unfold a
    push_cast
    calc
      _ = (k:ZMod e) * ((N/k:ℕ):ZMod e) * ((d:ZMod e) * r) := by ring
      _ = _ := by rw [hinv, mul_one, ← Nat.cast_mul, Nat.mul_div_cancel' hkn]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · rintro ⟨hdx,hex⟩
    exact ⟨h0.trans hdx.zero_modEq_nat,h1.trans ((Nat.modEq_iff_dvd' hx).mpr hex).symm⟩
  · rintro ⟨hdx,hex⟩
    exact ⟨Nat.modEq_zero_iff_dvd.mp (hdx.symm.trans h0),
      (Nat.modEq_iff_dvd' hx).mp (hex.symm.trans h1)⟩

private lemma crt_window {N x : ℕ} {lo : ℝ} (hl : 2 ≤ lo) :
    lo ≤ (x:ℝ) ∧ (x:ℝ) ≤ (N:ℝ)-lo ↔
    x ∈ Icc 2 (N-2) ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ) := by
  constructor
  · rintro ⟨hx,hx'⟩
    have h2 : 2 ≤ x := by exact_mod_cast hl.trans hx
    have hn : x ≤ N := by exact_mod_cast (show (x:ℝ) ≤ N by linarith)
    have hsub : lo ≤ ((N-x:ℕ):ℝ) := by rw [Nat.cast_sub hn];linarith
    have h2' : 2 ≤ N-x := by exact_mod_cast hl.trans hsub
    exact ⟨mem_Icc.mpr ⟨h2,by omega⟩,hx,hsub⟩
  · rintro ⟨hx,hx',hs⟩
    have hn := (mem_Icc.mp hx).2.trans (Nat.sub_le _ _)
    rw [Nat.cast_sub hn] at hs
    exact ⟨hx',by linarith⟩

private lemma crt_progression (N a q : ℕ) (lo : ℝ) (hl : 2 ≤ lo) (hn : 2*lo ≤ (N:ℝ))
    (hq : 0 < q) :
    (((Icc (2:ℕ) (N-2)).filter fun (x : ℕ) =>
      lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ) ∧ Nat.ModEq q a x).card : ℝ) -
      ((N:ℝ)-2*lo)/q =
    -psi (((N:ℝ)-lo-a)/q) - psi (-((lo-a)/q)) := by
  let A := (lo - a)/q
  let B := ((N:ℝ)-lo-a)/q
  let I := Icc ⌈A⌉ ⌊B⌋
  let S := (Icc (2:ℕ) (N-2)).filter fun (x : ℕ) =>
    lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ) ∧ Nat.ModEq q a x
  let f := fun z : ℤ => (a:ℤ) + (q:ℤ) * z
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hab : A ≤ B := div_le_div_of_nonneg_right (by linarith) hqr.le
  have hz (z : ℤ) : z ∈ I ↔ lo ≤ (f z:ℝ) ∧ (f z:ℝ) ≤ (N:ℝ)-lo := by
    unfold I A B f
    rw [mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hqr, le_div_iff₀ hqr]
    push_cast
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hto (z : ℤ) (h : z ∈ I) : ((f z).toNat:ℤ) = f z := by
    apply Int.toNat_of_nonneg
    exact_mod_cast (show (0:ℝ) ≤ (f z:ℝ) by linarith [(hz z).mp h |>.1])
  have hcard : I.card = S.card := by
    refine card_bij (fun z _ => (f z).toNat) ?_ ?_ ?_
    · intro z h
      have hcast : ((f z).toNat:ℝ) = (f z:ℝ) := by exact_mod_cast hto z h
      have hr := (hz z).mp h
      rw [← hcast] at hr
      obtain ⟨hi,hx,hy⟩ := (crt_window hl).mp hr
      refine mem_filter.mpr ⟨hi,hx,hy,Nat.modEq_iff_dvd.mpr ⟨z,?_⟩⟩
      rw [hto z h]
      unfold f
      ring
    · intro z hz' w hw h
      have hh : f z = f w := by rw [← hto z hz', ← hto w hw,h]
      exact mul_left_cancel₀ (by positivity : (q:ℤ) ≠ 0) (add_left_cancel hh)
    · intro x hx
      obtain ⟨hi,hx',hy,hmod⟩ := mem_filter.mp hx
      obtain ⟨z,hz'⟩ := Nat.modEq_iff_dvd.mp hmod
      have hval : f z = (x:ℤ) := by unfold f;linarith
      have hval' : (f z:ℝ) = x := by exact_mod_cast hval
      refine ⟨z,(hz z).mpr ?_,by rw [hval,Int.toNat_natCast]⟩
      rw [hval']
      exact (crt_window hl).mpr ⟨hi,hx',hy⟩
  have hcount : (I.card:ℝ) = (⌊B⌋:ℝ) + 1 - (⌈A⌉:ℝ) := by
    have hi := Int.card_Icc_of_le _ _ ((Int.ceil_mono hab).trans (Int.ceil_le_floor_add_one B))
    exact_mod_cast hi
  change (S.card:ℝ) - _ = -psi B - psi (-A)
  have hlen : ((N:ℝ)-2*lo)/q = B-A := by unfold A B;ring
  rw [← hcard,hcount,hlen]
  unfold psi Int.fract
  rw [Int.floor_neg,Int.cast_neg]
  ring

theorem count_eq {N k d e : ℕ} {lo : ℝ} (hl : 2 ≤ lo) (hn : 2*lo ≤ (N:ℝ))
    (hk : 0 < k) (hkn : k ∣ N) (hd : 0 < d) (he : 0 < e) (hc : (k*d).Coprime e) :
    count N lo k d e - ((N:ℝ)-2*lo)/((k:ℝ)*d*e) =
      -psi (phase (((N:ℝ)-lo)/k) (-((N/k:ℕ):ℤ)) d e) -
        psi (phase (-lo/k) ((N/k:ℕ):ℤ) d e) := by
  let a := k*d*((N/k)*((d:ZMod e)⁻¹).val)
  have hc' : count N lo k d e = (((Icc (2:ℕ) (N-2)).filter fun (x : ℕ) =>
      lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ) ∧ Nat.ModEq (k*d*e) a x).card : ℝ) := by
    unfold count
    congr 2
    apply filter_congr
    intro x hx
    have hx' := (mem_Icc.mp hx).2.trans (Nat.sub_le _ _)
    rw [crt_hit hkn he hc hx']
  have hu : ((N:ℝ)-lo-a)/((k:ℝ)*d*e) =
      phase (((N:ℝ)-lo)/k) (-((N/k:ℕ):ℤ)) d e := by
    unfold a phase
    simp only [Nat.cast_mul, Int.cast_neg, Int.cast_natCast]
    field_simp
    ring
  have hv : -((lo-a)/((k:ℝ)*d*e)) = phase (-lo/k) ((N/k:ℕ):ℤ) d e := by
    unfold a phase
    simp only [Nat.cast_mul, Int.cast_natCast]
    field_simp
    ring
  have h := crt_progression N a (k*d*e) lo hl hn (by positivity)
  rw [Nat.cast_mul,Nat.cast_mul,hu,hv] at h
  rw [hc']
  exact h

end Z11

open Finset

namespace Z11

theorem coeffs (δ ε : ℝ) (hd : 0 < δ) (_he : 0 < ε) (he' : ε < 1/1000)
    (N : ℕ) (hL : 1 ≤ Real.log (N:ℝ)) :
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    (∀ d ∈ F Z, |q Z U d / L| ≤ 1) ∧ (∀ e ∈ F Z, |q Z C e / L| ≤ 5) := by
  classical
  intro L c Z μ A h C U F q
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hN : 0 < (N:ℝ) := by
    by_contra! hn
    have hn0 := le_antisymm hn (Nat.cast_nonneg N)
    norm_num [hn0] at hL
  have hZ : Real.log Z ≤ (2/3) * L := by
    unfold Z
    rw [Real.log_rpow hN]
    exact mul_le_mul_of_nonneg_right (by linarith) hLp.le
  have hn (e : ℕ) (he : e ∈ F Z) : |q Z C e| ≤ 5 * L := by
    obtain ⟨heI,heZ,_⟩ := mem_filter.mp he
    have he1 := (mem_Icc.mp heI).1
    have he1' : (1:ℝ) ≤ e := by exact_mod_cast he1
    have he0 : (0:ℝ) < e := by linarith
    have heL := (Real.log_le_log he0 heZ).trans hZ
    have haux (r : ℕ) (hr : r ∈ A e) : 0 ≤ h r ∧ h r * L ≤ 6 * Real.log r := by
      obtain ⟨hrp,hr3,hrc⟩ := mem_filter.mp hr
      have hr0 : 0 < (r:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hrp).pos
      have hlow := Real.log_le_log hN (by exact_mod_cast hr3.le : (N:ℝ) ≤ (r:ℝ)^3)
      rw [Real.log_pow] at hlow
      norm_num at hlow
      have hupp := Real.log_le_log hr0 hrc
      rw [Real.log_rpow hN] at hupp
      have hp : (1:ℝ)/2 ≤ 1 - Real.log r/L := by
        have hb : Real.log r / L ≤ c := (div_le_iff₀ hLp).mpr hupp
        unfold c at hb
        linarith
      have hh : h r ≤ 2 :=
        (one_div_le_one_div_of_le (by norm_num) hp).trans (by norm_num)
      refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
      have hl : L ≤ 3 * Real.log r := hlow
      linarith [mul_le_mul_of_nonneg_right hh hLp.le]
    have hprod : (∏ r ∈ A e, r) ≤ e := by
      have hsub : A e ⊆ e.primeFactors := filter_subset _ _
      exact Nat.le_of_dvd he1 ((prod_dvd_prod_of_subset _ _ (fun r : ℕ => r) hsub).trans
        (Nat.prod_primeFactors_dvd e))
    have hsum : (∑ r ∈ A e, Real.log r) ≤ Real.log e := by
      have hnz (r : ℕ) (hr : r ∈ A e) : 0 < (r:ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos
      rw [← Real.log_prod (fun r hr => (hnz r hr).ne')]
      exact Real.log_le_log (prod_pos hnz) (by rw [← Nat.cast_prod]; exact_mod_cast hprod)
    have hC : |C e| ≤ 5 := by
      have hc0 : 0 ≤ C e := add_nonneg zero_le_one (sum_nonneg fun r hr => (haux r hr).1)
      rw [abs_of_nonneg hc0]
      apply le_of_mul_le_mul_right _ hLp
      unfold C
      rw [add_mul,one_mul,sum_mul]
      have hh := sum_le_sum (s := A e) (fun r hr => (haux r hr).2)
      rw [← mul_sum] at hh
      linarith
    have hm : |μ e| ≤ 1 := by
      unfold μ
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := e))
    have ht : |Real.log (Z/(e:ℝ))| ≤ L := by
      rw [abs_of_nonneg (Real.log_nonneg ((one_le_div he0).mpr heZ)),
        Real.log_div (by linarith : Z ≠ 0) he0.ne']
      linarith [Real.log_nonneg he1']
    unfold q
    rw [abs_mul, abs_mul]
    simpa only [one_mul] using mul_le_mul (mul_le_mul hm hC (abs_nonneg _) zero_le_one)
      ht (abs_nonneg _) (by norm_num)

  constructor
  · intro d hd'
    obtain ⟨hdI,hdZ,_⟩ := mem_filter.mp hd'
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hdI).1
    have hd0 : (0:ℝ) < d := by linarith
    have hm : |μ d| ≤ 1 := by
      unfold μ
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have ht : |Real.log (Z/(d:ℝ))| ≤ L := by
      rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hd0).mpr hdZ)),
        Real.log_div (by linarith : Z ≠ 0) hd0.ne']
      linarith [Real.log_nonneg hd1]
    rw [abs_div,abs_of_pos hLp,div_le_iff₀ hLp,one_mul]
    unfold q U
    rw [mul_one,abs_mul]
    exact (mul_le_mul hm ht (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  · intro e he
    rw [abs_div,abs_of_pos hLp,div_le_iff₀ hLp]
    exact hn e he

end Z11

namespace Z11
open Finset

theorem link (N : ℕ) (lo B : ℝ) (F : Finset ℕ) (a b : ℕ → ℝ)
    (hl : 2 ≤ lo) (hn : 2*lo ≤ (N:ℝ)) (hF : ∀ d ∈ F, 1 ≤ d ∧ d.Coprime N)
    (hphase : ∀ (T : ℝ) (J : ℤ), |T| ≤ (N:ℝ) → J ≠ 0 → |(J:ℝ)| ≤ (N:ℝ) →
      |∑ d ∈ F, ∑ e ∈ F.filter (fun e => d.Coprime e),
        a d * b e * Z11.psi (Z11.phase T J d e)| ≤ B) :
    |∑ k ∈ N.divisors, (ArithmeticFunction.moebius k : ℝ) *
      ∑ d ∈ F, ∑ e ∈ F.filter (fun e => d.Coprime e),
        a d * b e * (Z11.count N lo k d e - ((N:ℝ)-2*lo)/((k:ℝ)*d*e))| ≤
       (N.divisors.card:ℝ)*(2*B) := by
  have hn0 : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum ?_
  intro k hk
  have hkn := Nat.dvd_of_mem_divisors hk
  have hk0 := Nat.pos_of_dvd_of_pos hkn hn0
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
  have hq0 := Nat.div_pos (Nat.le_of_dvd hn0 hkn) hk0
  have hq : ((N/k:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N k
  have hj : ((N/k:ℕ):ℤ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hj' : |(((N/k:ℕ):ℤ):ℝ)| ≤ N := by
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hq
  have hT : |((N:ℝ)-lo)/k| ≤ N := by
    have h0 : 0 ≤ (N:ℝ)-lo := by linarith
    rw [abs_of_nonneg (div_nonneg h0 (Nat.cast_nonneg _))]
    exact (div_le_self h0 hk1).trans (by linarith)
  have hT' : |-lo/k| ≤ (N:ℝ) := by
    have h0 : 0 ≤ lo := by linarith
    rw [neg_div,abs_neg,abs_of_nonneg (div_nonneg h0 (Nat.cast_nonneg _))]
    exact (div_le_self h0 hk1).trans (by linarith)
  have h1 := hphase _ (-((N/k:ℕ):ℤ)) hT (neg_ne_zero.mpr hj) (by
    rw [Int.cast_neg,abs_neg]
    exact hj')
  have h2 := hphase _ _ hT' hj hj'
  have hμ : |(ArithmeticFunction.moebius k:ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=k))
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hμ).trans ?_
  let p := fun d e => a d * b e *
    Z11.psi (Z11.phase (((N:ℝ)-lo)/k) (-((N/k:ℕ):ℤ)) d e)
  let q := fun d e => a d * b e *
    Z11.psi (Z11.phase (-lo/k) ((N/k:ℕ):ℤ) d e)
  have heq : (∑ d ∈ F, ∑ e ∈ F.filter (fun e => d.Coprime e),
        a d * b e * (Z11.count N lo k d e - ((N:ℝ)-2*lo)/((k:ℝ)*d*e))) =
      ∑ d ∈ F, ∑ e ∈ F.filter (fun e => d.Coprime e), (-(p d e) + -(q d e)) := by
    refine sum_congr rfl ?_
    intro d hd
    refine sum_congr rfl ?_
    intro e he
    obtain ⟨he',hde⟩ := mem_filter.mp he
    have hke := (Nat.Coprime.of_dvd_right hkn (hF e he').2).symm
    rw [Z11.count_eq hl hn hk0 hkn (hF d hd).1 (hF e he').1 (hke.mul_left hde)]
    unfold p q
    ring
  rw [heq]
  simp only [sum_add_distrib,sum_neg_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_neg,two_mul]
  exact add_le_add h1 h2

end Z11

open Finset
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

namespace Z11
noncomputable section

private lemma lips (s t : ℝ) : ‖ePhase s - ePhase t‖ ≤ 8 * |s-t| := by
  have hid : ePhase (s-t) = Complex.exp (Complex.I * ((2 * Real.pi * (s-t) : ℝ) : ℂ)) := by
    unfold ePhase
    push_cast
    ring_nf
  rw [show ePhase s - ePhase t = (ePhase (s-t) - 1) * ePhase t by
    rw [sub_mul, one_mul, ← ePhase_add, sub_add_cancel],
    norm_mul, norm_ePhase, mul_one, hid]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

def band (D : ℕ) := Finset.Ioc (D/2) D

lemma in_band {D d : ℕ} (hd : d ∈ band D) : 0 < d ∧ D < 2*d ∧ d ≤ D := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
  omega

lemma size_band (D : ℕ) : (band D).card ≤ D := by
  simp [band]

def wave (t : ℝ) (d e : ℕ) := ePhase (t / ((d:ℝ)*e))

private lemma wave_step {D E d e : ℕ} (hd : d ∈ band D) (he : e ∈ band E)
    {t A : ℝ} (ht : |t| ≤ A) :
    ‖wave t (d+1) e - wave t d e‖ ≤ 64 * A / ((D:ℝ)^2 * E) := by
  have ⟨hd0,hd2,hdD⟩ := in_band hd
  have ⟨he0,he2,heE⟩ := in_band he
  have hD := hd0.trans_le hdD
  have hE := he0.trans_le heE
  have hA := (abs_nonneg _).trans ht
  unfold wave
  refine (lips _ _).trans ?_
  rw [Nat.cast_add, Nat.cast_one,
      show t / (((d:ℝ)+1)*e) - t / ((d:ℝ)*e) = -t / ((d:ℝ)*(d+1)*e) by
        field_simp
        ring,
      abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ) < (d:ℝ)*(d+1)*e), ← mul_div_assoc]
  have h₁ : (D:ℝ) ≤ 2*d := by exact_mod_cast hd2.le
  have h₂ : (E:ℝ) ≤ 2*e := by exact_mod_cast he2.le
  have h₃ : (D:ℝ)^2*E ≤ 8*((d:ℝ)*(d+1)*e) := by
    calc
      _ ≤ (2*(d:ℝ))^2*(2*e) := by gcongr
      _ = 8*((d:ℝ)*d*e) := by ring
      _ ≤ _ := by gcongr; linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 8*A*(8*((d:ℝ)*(d+1)*e)) := by gcongr
    _ = _ := by ring

def kernel (j : ℤ) (d e : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j:ℂ) * (((d:ZMod e)⁻¹).val:ℂ) / e)

def rect (D E : ℕ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ d ∈ band D, ∑ e ∈ (band E).filter (fun e => d.Coprime e), F d e

def good (D E : ℕ) (j : ℤ) (B : ℝ) :=
  ∀ a b : ℕ → ℂ, (∀ d, ‖a d‖ ≤ 1) → (∀ e, ‖b e‖ ≤ 1) →
    ‖rect D E (fun d e => a d * b e * kernel j d e)‖ ≤ B

lemma scaled {D E : ℕ} {j : ℤ} {B V : ℝ} (hg : good D E j B) (hp : 0 < V)
    (a b : ℕ → ℂ) (ha : ∀ d ∈ band D, ‖a d‖ ≤ 1) (hb : ∀ e ∈ band E, ‖b e‖ ≤ V) :
    ‖rect D E (fun d e => a d * b e * kernel j d e)‖ ≤ V*B := by
  let a' (d : ℕ) := if d ∈ band D then a d else 0
  let b' (e : ℕ) := if e ∈ band E then b e / (V:ℂ) else 0
  have ha' (d : ℕ) : ‖a' d‖ ≤ 1 := by
    unfold a'
    split
    · exact ha _ ‹_›
    · simp
  have hb' (e : ℕ) : ‖b' e‖ ≤ 1 := by
    unfold b'
    split
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_one hp]
      exact hb _ ‹_›
    · simp
  have hid : rect D E (fun d e => a d * b e * kernel j d e) =
      (V:ℂ) * rect D E (fun d e => a' d * b' e * kernel j d e) := by
    unfold rect
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e he => ?_
    simp only [a',b',ite_eq_left hd,ite_eq_left (mem_filter.mp he).1]
    have hV : (V:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  rw [hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (hg a' b' ha' hb') hp.le

private lemma telescope {D d : ℕ} (hd : d ∈ band D) (f : ℕ → ℂ) :
    ∑ r ∈ band D, (if d ≤ r then f (r+1) - f r else 0) = f (D+1) - f d := by
  rw [← sum_filter]
  have ha : ((band D).filter fun r => d ≤ r) = Icc d D := by
    ext r
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
    simp only [mem_filter, band, mem_Ioc, mem_Icc]
    omega
  rw [ha, sum_Icc_sub (in_band hd).2.2 f]

def piece (a b : ℕ → ℂ) (j : ℤ) (t : ℝ) (r d e : ℕ) : ℂ :=
  (if d ≤ r then a d else 0) * (b e * (wave t (r+1) e - wave t r e)) * kernel j d e

private lemma abel_eq (a b : ℕ → ℂ) (j : ℤ) (t : ℝ) (D E : ℕ) :
    rect D E (fun d e => a d * (b e * wave t d e) * kernel j d e) =
    rect D E (fun d e => a d * (b e * wave t (D+1) e) * kernel j d e) -
      ∑ r ∈ band D, rect D E (piece a b j t r) := by
  unfold rect
  rw [sum_comm (s := band D) (t := band D) (f := fun r d =>
    ∑ e ∈ (band E).filter (fun e => d.Coprime e), piece a b j t r d e),
    ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  have heq : ∑ r ∈ band D, piece a b j t r d e =
      a d * (b e * (wave t (D+1) e - wave t d e)) * kernel j d e := by
    rw [← telescope hd (fun u => wave t u e), mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    by_cases h : d ≤ r <;> simp [piece,h]
  rw [heq]
  ring

lemma smooth {D E : ℕ} {j : ℤ} {B t A : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hg : good D E j B) (hB : 0 ≤ B)
    (hA : 0 < A) (ht : |t| ≤ A)
    (a b : ℕ → ℂ) (ha : ∀ d ∈ band D, ‖a d‖ ≤ 1) (hb : ∀ e ∈ band E, ‖b e‖ ≤ 5) :
    ‖rect D E (fun d e => a d * (b e * wave t d e) * kernel j d e)‖ ≤
      5 * (1 + 64*A/((D:ℝ)*E)) * B := by
  let R := 64 * A / ((D:ℝ)^2 * E)
  have hR : 0 < R := by unfold R; positivity
  rw [abel_eq]
  refine (norm_sub_le _ _).trans ?_
  have hb' (e : ℕ) (he : e ∈ band E) : ‖b e * wave t (D+1) e‖ ≤ 5 := by
    rw [norm_mul,wave,norm_ePhase,mul_one]
    exact hb e he
  have hpiece (r : ℕ) (hr : r ∈ band D) :
      ‖rect D E (piece a b j t r)‖ ≤ (5*R)*B := by
    refine scaled hg (by positivity) (fun d => if d ≤ r then a d else 0)
      (fun e => b e * (wave t (r+1) e - wave t r e)) ?_ ?_
    · intro d hd
      split
      · exact ha d hd
      · simp
    · intro e he
      rw [norm_mul]
      exact mul_le_mul (hb e he) (wave_step hr he ht) (norm_nonneg _) (by norm_num)
  refine (add_le_add (scaled hg (by norm_num : (0:ℝ)<5) a _ ha hb')
    ((norm_sum_le _ _).trans (sum_le_sum hpiece))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ 5 * B + (D:ℝ) * (5*R*B) := by
      gcongr
      exact size_band D
    _ = _ := by
      unfold R
      have hD' : (D:ℝ) ≠ 0 := by positivity
      have hE' : (E:ℝ) ≠ 0 := by positivity
      field_simp


def blocks (N : ℕ) : Prop :=
  ∀ (D E : ℕ) (j : ℤ), 0 < D → 0 < E →
    (D:ℝ) ≤ (N:ℝ)^((501:ℝ)/1000) → (E:ℝ) ≤ (N:ℝ)^((501:ℝ)/1000) →
    (N:ℝ)^((999:ℝ)/1000) < (D:ℝ)*E → j ≠ 0 → |(j:ℝ)| ≤ (N:ℝ)^((1003:ℝ)/1000) →
    good D E j ((N:ℝ)^((985:ℝ)/1000))

private lemma powmul {n : ℝ} (hp : 0 < n) (s t u : ℝ) (h : s+t=u) :
    n^s*n^t=n^u := by rw [← Real.rpow_add hp,h]

private lemma prod_up {n x y : ℝ} (hn : 1 ≤ n) (hx : |x| ≤ n^((3:ℝ)/1000))
    (hy : |y| ≤ n) : |x*y| ≤ n^((1003:ℝ)/1000) := by
  rw [abs_mul]
  refine (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans ?_
  have h := powmul (zero_lt_one.trans_le hn) (3/1000) 1 (1003/1000) (by norm_num)
  rw [Real.rpow_one] at h
  exact h.le

private lemma absorb {n X : ℝ} (hn : 1 ≤ n) (hx : n^((999:ℝ)/1000) < X) :
    5 * (1 + 64 * n^((1003:ℝ)/1000)/X) * n^((985:ℝ)/1000) ≤ 325*n^((989:ℝ)/1000) := by
  have hp := zero_lt_one.trans_le hn
  have hx0 : 0 < X := lt_trans (by positivity) hx
  have hsum := powmul hp (4/1000) (999/1000) (1003/1000) (by norm_num)
  have hquot : 64 * n^((1003:ℝ)/1000) / X ≤ 64 * n^((4:ℝ)/1000) := by
    rw [div_le_iff₀ hx0,← hsum,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hx.le (by positivity)
  have h1 := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 4/1000)
  calc
    _ ≤ 5 * (1 + 64 * n^((4:ℝ)/1000)) * n^((985:ℝ)/1000) := by gcongr
    _ ≤ 5 * (n^((4:ℝ)/1000) + 64 * n^((4:ℝ)/1000)) * n^((985:ℝ)/1000) := by gcongr
    _ = _ := by rw [← powmul hp (4/1000) (985/1000) (989/1000) (by norm_num)];ring

private lemma freq_id (d e h : ℕ) (T : ℝ) (J : ℤ) :
    ePhase ((h:ℝ) * phase T J d e) =
      wave ((h:ℝ)*T) d e * kernel ((h:ℤ)*J) d e := by
  rw [phase,mul_add,ePhase_add,wave,← mul_div_assoc]
  refine congrArg (fun z : ℂ => ePhase (((h:ℝ)*T)/((d:ℝ)*e))*z) ?_
  unfold ePhase kernel
  push_cast
  ring_nf

lemma freq {N D E h : ℕ} (hN : 1 ≤ (N:ℝ)) (hD : 0 < D) (hE : 0 < E)
    (hD' : (D:ℝ) ≤ (N:ℝ)^((501:ℝ)/1000)) (hE' : (E:ℝ) ≤ (N:ℝ)^((501:ℝ)/1000))
    (hde : (N:ℝ)^((999:ℝ)/1000) < (D:ℝ)*E) (hg : blocks N)
    (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ (N:ℝ)^((3:ℝ)/1000))
    (a b : ℕ → ℝ) (ha : ∀ d, |a d| ≤ 1) (hb : ∀ e, |b e| ≤ 5)
    {T : ℝ} {J : ℤ} (ht : |T| ≤ (N:ℝ)) (hj : J ≠ 0) (hj' : |(J:ℝ)| ≤ (N:ℝ)) :
    ‖∑ d ∈ band D, ∑ e ∈ (band E).filter (fun e => d.Coprime e),
      ((a d * b e : ℝ):ℂ) * ePhase ((h:ℝ)*phase T J d e)‖ ≤
        325 * (N:ℝ)^((989:ℝ)/1000) := by
  have hh1 : |(h:ℝ)| ≤ (N:ℝ)^((3:ℝ)/1000) := by rwa [abs_of_nonneg (Nat.cast_nonneg h)]
  have hj1 : |(((h:ℤ)*J:ℤ):ℝ)| ≤ (N:ℝ)^((1003:ℝ)/1000) := by
    push_cast
    exact prod_up hN hh1 hj'
  have hg' := hg D E ((h:ℤ)*J) hD hE hD' hE' hde (mul_ne_zero (by omega) hj) hj1
  have ha' (d : ℕ) (_hd : d ∈ band D) : ‖(a d:ℂ)‖ ≤ 1 := by simpa using ha d
  have hb' (e : ℕ) (_he : e ∈ band E) : ‖(b e:ℂ)‖ ≤ 5 := by simpa using hb e
  refine le_trans ?_ (absorb hN hde)
  have hpos : 0 < (N:ℝ) := zero_lt_one.trans_le hN
  have hes := smooth hD hE hg' (by positivity) (by positivity) (prod_up hN hh1 ht)
    (fun d => (a d:ℂ)) (fun e => (b e:ℂ)) ha' hb'
  simpa only [rect, Complex.ofReal_mul, freq_id, mul_assoc] using hes

def pairs (D E : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (band D).sigma (fun d => (band E).filter (fun e => d.Coprime e))

private lemma mass_bound (D E : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ d, |a d| ≤ 1) (hb : ∀ e, |b e| ≤ 5) :
    (∑ p ∈ pairs D E, |a p.1 * b p.2|) ≤ 5 * ((D:ℝ)*E) := by
  rw [pairs, sum_sigma]
  calc
    _ ≤ ∑ _d ∈ band D, (E:ℝ)*5 := by
      refine sum_le_sum fun d _ => ?_
      let S := (band E).filter (fun e => d.Coprime e)
      calc
        _ ≤ ∑ _e ∈ S, (5:ℝ) := by
          apply sum_le_sum
          intro e _
          rw [abs_mul]
          simpa only [one_mul] using mul_le_mul (ha d) (hb e) (abs_nonneg _) zero_le_one
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          have hs : S.card ≤ E := (card_filter_le _ _).trans (size_band E)
          gcongr
    _ ≤ (D:ℝ)*((E:ℝ)*5) := by
      rw [sum_const,nsmul_eq_mul]
      gcongr
      exact size_band D
    _ = _ := by ring

private lemma psi_bound (x : ℝ) : |psi x| ≤ 1 := by
  unfold psi
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg x,Int.fract_lt_one x]

lemma band_est {N D E : ℕ} (hN : 1 ≤ (N:ℝ)) (hh : 2 ≤ (N:ℝ)^((3:ℝ)/1000))
    (hg : blocks N) (hD : 0 < D) (hE : 0 < E)
    (hD' : (D:ℝ) ≤ (N:ℝ)^((501:ℝ)/1000)) (hE' : (E:ℝ) ≤ (N:ℝ)^((501:ℝ)/1000))
    (a b : ℕ → ℝ) (ha : ∀ d, |a d| ≤ 1) (hb : ∀ e, |b e| ≤ 5)
    {T : ℝ} {J : ℤ} (ht : |T| ≤ (N:ℝ)) (hj : J ≠ 0) (hj' : |(J:ℝ)| ≤ (N:ℝ)) :
    |∑ d ∈ band D, ∑ e ∈ (band E).filter (fun e => d.Coprime e),
      a d * b e * psi (phase T J d e)| ≤ 2000000 * (N:ℝ)^((999:ℝ)/1000) := by
  let w (p : Σ _ : ℕ, ℕ) := a p.1 * b p.2
  let x (p : Σ _ : ℕ, ℕ) := phase T J p.1 p.2
  have hc : (∑ p ∈ pairs D E, |w p|) ≤ 5*((D:ℝ)*E) := mass_bound D E a b ha hb
  suffices |∑ p ∈ pairs D E, w p * psi (x p)| ≤ 2000000 * (N:ℝ)^((999:ℝ)/1000) by
    rwa [pairs,sum_sigma] at this
  by_cases hde : (N:ℝ)^((999:ℝ)/1000) < (D:ℝ)*E
  · obtain ⟨H,hH,hH',hnum⟩ := cutoff hN hh
    have hmass : (∑ p ∈ pairs D E, |w p|) ≤ 5 * (N:ℝ)^((1002:ℝ)/1000) := by
      refine hc.trans ?_
      rw [← powmul (zero_lt_one.trans_le hN) (501/1000) (501/1000) (1002/1000) (by norm_num)]
      gcongr
    let B := 325 * (N:ℝ)^((989:ℝ)/1000)
    have hb0 : 0 ≤ B := by unfold B; positivity
    have hw (h : ℕ) (h1 : 1 ≤ h) (h2 : h ≤ H) :
        ‖∑ p ∈ pairs D E, (w p:ℂ) * ePhase ((h:ℝ)*x p)‖ ≤ B := by
      rw [pairs,sum_sigma]
      exact freq hN hD hE hD' hE' hde hg h1 ((Nat.cast_le.mpr h2).trans hH')
        a b ha hb ht hj hj'
    have hw' (h : ℕ) (h1 : 1 ≤ h) (h2 : h ≤ H) :
        ‖∑ p ∈ pairs D E, ((|w p|:ℝ):ℂ) * ePhase ((h:ℝ)*x p)‖ ≤ B := by
      simp only [pairs, sum_sigma,w,x,abs_mul]
      exact freq hN hD hE hD' hE' hde hg h1 ((Nat.cast_le.mpr h2).trans hH')
        (fun d => |a d|) (fun e => |b e|) (by simpa using ha) (by simpa using hb) ht hj hj'
    refine (vaaler (pairs D E) w x H hH B hb0 hw hw').trans (le_trans ?_ hnum)
    unfold B
    gcongr
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ pairs D E, |w p| := by
        apply sum_le_sum
        intro p _
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (psi_bound _)
      _ ≤ _ := by
        refine hc.trans ?_
        exact mul_le_mul (by norm_num) (le_of_not_gt hde) (by positivity) (by norm_num)

end
end Z11

open Finset

namespace Z11

private theorem dyadic_one {N Y : ℕ} {B : ℝ} (hn : 1 ≤ N) (hy : Y ≤ N) (hb : 0 ≤ B)
    (f : ℕ → ℝ) (h : ∀ D : ℕ, 0 < D → D ≤ Y → |∑ d ∈ band D, f d| ≤ B) :
    |∑ d ∈ Icc 1 Y, f d| ≤ (1+2*Real.log (N:ℝ)) * B := by
  have aux : ∀ m y : ℕ, y ≤ Y → y < 2^m →
      |∑ d ∈ Icc 1 y, f d| ≤ (m:ℝ) * B := by
    intro m
    induction m with
    | zero =>
      intro y _ hpow
      rw [pow_zero] at hpow
      have hy0 : y = 0 := by omega
      simp [hy0]
    | succ m ih =>
      intro y hyY hpow
      by_cases hy0 : y = 0
      · rw [hy0]
        simpa using (show (0:ℝ) ≤ ((m+1:ℕ):ℝ)*B by positivity)
      rw [pow_succ] at hpow
      have hrec := ih (y/2) (by omega) (by omega)
      have hlast := h y (by omega) hyY
      have he : Icc 1 y = Icc 1 (y/2) ∪ band y := by
        ext d
        simp only [band,mem_union,mem_Icc,mem_Ioc]
        omega
      have hdis : Disjoint (Icc 1 (y/2)) (band y) := by
        rw [disjoint_left]
        exact fun d hd he' => not_lt_of_ge (mem_Icc.mp hd).2 (mem_Ioc.mp he').1
      rw [he,sum_union hdis,Nat.cast_succ,add_mul,one_mul]
      exact (abs_add_le _ _).trans (add_le_add hrec hlast)
  have hlt := Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) by decide) N
  refine (aux (Nat.log 2 N + 1) Y le_rfl (lt_of_le_of_lt hy hlt)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hb
  have hp : (2:ℝ)^(Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hlog
  have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have haux := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N))
  rw [Nat.cast_add,Nat.cast_one]
  linarith

theorem dyadic {N Y : ℕ} {B : ℝ} (hn : 1 ≤ N) (hy : Y ≤ N) (hb : 0 ≤ B)
    (f : ℕ → ℕ → ℝ)
    (h : ∀ D E : ℕ, 0 < D → 0 < E → D ≤ Y → E ≤ Y →
      |∑ d ∈ band D, ∑ e ∈ (band E).filter (fun e => d.Coprime e), f d e| ≤ B) :
    |∑ d ∈ Finset.Icc 1 Y, ∑ e ∈ (Finset.Icc 1 Y).filter (fun e => d.Coprime e), f d e| ≤
      (1+2*Real.log (N:ℝ))^2 * B := by
  have hlog := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  rw [sq,mul_assoc]
  refine dyadic_one hn hy (by positivity)
    (fun d => ∑ e ∈ (Icc 1 Y).filter (fun e => d.Coprime e), f d e) ?_
  intro D hD hDY
  simp only [sum_filter]
  rw [sum_comm]
  refine dyadic_one hn hy hb
    (fun e => ∑ d ∈ band D, if d.Coprime e then f d e else 0) ?_
  intro E hE hEY
  rw [sum_comm]
  simpa only [sum_filter] using h D E hD hE hDY hEY

end Z11

open Finset
namespace Z11

theorem dyadic_mask {N Y : ℕ} {B : ℝ} (hn : 1 ≤ N) (hy : Y ≤ N) (hB : 0 ≤ B)
    (F : Finset ℕ) (hF : F ⊆ Finset.Icc 1 Y) (a b : ℕ → ℝ)
    (ha : ∀ d ∈ F, |a d| ≤ 1) (hb : ∀ e ∈ F, |b e| ≤ 5) (f : ℕ → ℕ → ℝ)
    (h : ∀ a b : ℕ → ℝ, (∀ d, |a d| ≤ 1) → (∀ e, |b e| ≤ 5) →
      ∀ D E : ℕ, 0 < D → 0 < E → D ≤ Y → E ≤ Y →
      |∑ d ∈ band D, ∑ e ∈ (band E).filter (fun e => d.Coprime e), a d * b e * f d e| ≤ B) :
    |∑ d ∈ F, ∑ e ∈ F.filter (fun e => d.Coprime e), a d * b e * f d e| ≤
      (1+2*Real.log (N:ℝ))^2 * B := by
  let u := fun d => if d ∈ F then a d else 0
  let v := fun e => if e ∈ F then b e else 0
  have hu (d) : |u d| ≤ 1 := by
    unfold u
    split
    · exact ha _ ‹_›
    · norm_num
  have hv (e) : |v e| ≤ 5 := by
    unfold v
    split
    · exact hb _ ‹_›
    · norm_num
  let g := fun d e => u d * v e * f d e
  have heq : (∑ d ∈ F, ∑ e ∈ F.filter (fun e => d.Coprime e), a d * b e * f d e) =
      ∑ d ∈ Icc 1 Y, ∑ e ∈ (Icc 1 Y).filter (fun e => d.Coprime e), g d e := by
    calc
      _ = ∑ d ∈ F, ∑ e ∈ F.filter (fun e => d.Coprime e), g d e := by
        refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
        simp only [g,u,v,ite_eq_left hd,ite_eq_left (mem_filter.mp he).1]
      _ = ∑ d ∈ F, ∑ e ∈ (Icc 1 Y).filter (fun e => d.Coprime e), g d e := by
        refine sum_congr rfl fun d _ => sum_subset (filter_subset_filter _ hF) ?_
        intro e he he'
        have heF : e ∉ F := fun h' => he' (mem_filter.mpr ⟨h',(mem_filter.mp he).2⟩)
        simp [g,v,heF]
      _ = _ := by
        refine sum_subset hF ?_
        intro d _ hd
        simp [g,u,hd]
  rw [heq]
  exact dyadic hn hy hB g (h u v hu hv)

end Z11

namespace Z11
theorem globalBound {N : ℕ} (hn : 1 ≤ N) (hh : 2 ≤ (N:ℝ)^((3:ℝ)/1000)) (hg : Z11.blocks N)
    (F : Finset ℕ) (hF : ∀ d ∈ F, 1 ≤ d ∧ d ≤ N ∧ (d:ℝ) ≤ (N:ℝ)^((501:ℝ)/1000))
    (a b : ℕ → ℝ) (ha : ∀ d ∈ F, |a d| ≤ 1) (hb : ∀ e ∈ F, |b e| ≤ 5)
    (T : ℝ) (J : ℤ) (ht : |T| ≤ (N:ℝ)) (hj : J ≠ 0) (hj' : |(J:ℝ)| ≤ (N:ℝ)) :
    |∑ d ∈ F, ∑ e ∈ F.filter (fun e => d.Coprime e), a d * b e * Z11.psi (Z11.phase T J d e)| ≤
      (1+2*Real.log (N:ℝ))^2 * (2000000 * (N:ℝ)^((999:ℝ)/1000)) := by
  let Y := min N ⌊(N:ℝ)^((501:ℝ)/1000)⌋₊
  have hsub : F ⊆ Finset.Icc 1 Y := by
    intro d hd
    obtain ⟨hd1,hdN,hd'⟩ := hF d hd
    exact Finset.mem_Icc.mpr ⟨hd1,le_min hdN (Nat.le_floor hd')⟩
  have hY : (Y:ℝ) ≤ (N:ℝ)^((501:ℝ)/1000) :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  refine dyadic_mask hn (min_le_left _ _) (by positivity) F hsub a b ha hb
    (fun d e => psi (phase T J d e)) ?_
  intro a b ha hb D E hD hE hD' hE'
  exact band_est (by exact_mod_cast hn) hh hg hD hE ((Nat.cast_le.mpr hD').trans hY)
    ((Nat.cast_le.mpr hE').trans hY) a b ha hb ht hj hj'
end Z11

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Conjectures.Goldbach.SurplusAffineDiscrepancy : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ ε : ℝ, 0 < ε → ε < 1/1000 →
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let model := ((N:ℝ)-2*lo) * ((Nat.totient N:ℝ)/N) / L^2 * (∑ e ∈ F Z, q Z C e / e * ∑ d ∈ (F Z).filter (fun d => d.Coprime e), q Z U d / d) / M
    |br (S Z U) (S Z C) - model| ≤ η) := by
  classical
  intro δ hd _hd' ε he he' η hη
  obtain ⟨D,hD,hdiv⟩ := Conjectures.Goldbach.DivisorCountSubpower ((1:ℝ)/2000) (by norm_num)
  obtain ⟨n₀,h₀⟩ := Z11.limit D η hD hη
  obtain ⟨n₁,hblock⟩ := Conjectures.Goldbach.SurplusAffineBlock
  have h₁ : ∀ N : ℕ, n₁ ≤ N → Z11.blocks N :=
    fun n hn D E j hd he hD hE hDE hj hj' a b ha hb =>
      hblock n hn D E j a b hd he hD hE hDE hj hj' ha hb
  refine ⟨max n₀ n₁,?_⟩
  intro N hN _hev L c Z σ M lo X br μ A h C U t S F q model
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hN
  obtain ⟨hn,hl,hlo,hlo',hh,hsmall⟩ := h₀ N hn₀
  have hnr : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := zero_lt_one.trans_le hnr
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hZ : 0 < Z := Real.rpow_pos_of_pos hn0 _
  have hσ : 1 ≤ σ := ZThin.sigma N
  have hm : 0 < M := div_pos (mul_pos (zero_lt_one.trans_le hσ) hn0) (pow_pos hL _)
  have hM : (N:ℝ) / L^2 ≤ M := div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hn0.le hσ) (sq_nonneg _)
  have hz' : Z ≤ (N:ℝ)^((501:ℝ)/1000) :=
    Real.rpow_le_rpow_of_exponent_le hnr (by linarith)
  have hF : ∀ d ∈ F Z, 1 ≤ d ∧ d ≤ N ∧ (d:ℝ) ≤ (N:ℝ)^((501:ℝ)/1000) := by
    intro d hd'
    obtain ⟨hi,hu,_⟩ := Finset.mem_filter.mp hd'
    exact ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,hu.trans hz'⟩
  have hcop : ∀ d ∈ F Z, 1 ≤ d ∧ d.Coprime N :=
    fun d hd' => ⟨(hF d hd').1,(Finset.mem_filter.mp hd').2.2⟩
  let a := fun d => q Z U d / L
  let b := fun e => q Z C e / L
  let B := (1+2*L)^2 * (2000000 * (N:ℝ)^((999:ℝ)/1000))
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨ha,hb'⟩ := Z11.coeffs δ ε hd he he' N hl
  have hphase := Z11.globalBound hn hh (h₁ N hn₁) (F Z) hF a b ha hb'
  have hbound := Z11.link N lo B (F Z) a b hlo hlo' hcop hphase
  have heq : br (S Z U) (S Z C) - model =
      (∑ k ∈ N.divisors, μ k * ∑ d ∈ F Z, ∑ e ∈ (F Z).filter (d.Coprime ·),
        a d * b e * (Z11.count N lo k d e - ((N:ℝ)-2*lo)/((k:ℝ)*d*e))) / M :=
    Z11.expand N Z lo L M U C hn hZ hL
  rw [heq,abs_div,abs_of_pos hm,div_le_iff₀ hm]
  exact hbound.trans ((mul_le_mul_of_nonneg_right (hdiv N hn) (show 0 ≤ 2 * B by positivity)).trans
    (hsmall.trans (mul_le_mul_of_nonneg_left hM hη.le)))
