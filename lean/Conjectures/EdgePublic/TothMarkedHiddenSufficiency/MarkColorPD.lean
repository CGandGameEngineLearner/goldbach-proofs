import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup0

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section
variable {m : ℕ}
open RefreshPath Usha409
open TothMixing (d1)

/- The coupling below adapts the public Apache-2.0 proof of Usha411.stickPath
   in TothQuantitativePrefixLaw. The two test functions may differ by a
   uniform shift, needed when replacing the random masses by ideal ones. -/
/- Adapted from Usha411.stickDistance, TothQuantitativePrefixLaw, Goldbach Proofs, Apache-2.0. Uses Usha409 for the other stick estimates. -/
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeArcs
lemma stickDistance {k : ℕ} (hk : 0 < k) (m : ℕ) (u p : Y)
    (hu : ∀ i, 0 < u i ∧ u i < 1) (hp : Antitone p ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, p i = u (e i) * ∏ j ∈ Finset.range (e i), (1-u j)) :
    d1 (TothMixing.multisetToY k (TothMixing.stickList k u)) p ≤
      2 * (m:ℝ) / k + 2 * remainder u m := by
  obtain ⟨ha,e,h⟩ := hp
  let y := fun j => u j * remainder u j
  have hy (j) : y j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hu j).1.le (stickRemainder hu j).1,
      (mul_le_of_le_one_right (hu j).1.le (stickRemainder hu j).2).trans (hu j).2.le⟩
  have hp' : p = rank y := by
    have pe : p = y ∘ e := funext h
    have pb : ∀ j, p j ∈ Set.Icc (0:ℝ) 1 := fun j => pe.symm ▸ hy (e j)
    exact (rank_fixed ha (fun j => (pb j).1) (fun j => (pb j).2)).symm.trans
      ((congrArg rank pe).trans (rank_perm y e))
  let l := TothMixing.stickList k u
  let x := fun j => (l.getD j 0 : ℝ) / k
  have hx : Summable x := by
    apply summable_of_ne_finset_zero (s := Finset.range l.length)
    intro j hj
    unfold x
    rw [List.getD_eq_default l 0 (not_lt.mp (mt Finset.mem_range.mpr hj)), Nat.cast_zero,
      zero_div]
  have hkr : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  rw [hp', ← TothMixing.rank_list_eq_multisetToY hk _ (TothMixing.stickList_sum k u)]
  refine (TothMixing.rank_l1_contr (fun _ => by unfold x; positivity) (fun i => (hy i).1)
    hx (TothMixing.gem_summable_and_le_one hu).1).trans ?_
  calc
    d1 x y = (∑' j, |(l.getD j 0 : ℝ) - (k:ℝ)*y j|) / k := by
      rw [d1, ← tsum_div_const]
      refine tsum_congr fun j => ?_
      conv_rhs =>
        rw [← abs_of_pos hkr, ← abs_div]
      simp only [abs_of_pos hkr, sub_div, mul_div_cancel_left₀ _ hkr.ne', x]
    _ ≤ (2 * (m:ℝ) + 2 * k * remainder u m) / k :=
      div_le_div_of_nonneg_right (TothMixing.d1_stickList_gem m k u hu) hkr.le
    _ = _ := by rw [add_div]; field_simp

lemma pdShift {k : ℕ} (hk : 0 < k)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    (g h : (ℕ → ℝ) → ℝ) (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1)
    (hMh : Measurable h) (a b : ℝ) (hb : 0 ≤ b)
    (hl : ∀ x y, State x → State y → |g x - h y| ≤ a + b * d1 x y) :
    |unifK k (fun ρ => g (ranksK k ρ)) - ∫ θ, h (P θ) ∂ν| ≤
       a + b * (8 / Real.sqrt (k:ℝ)) := by
  let n := ⌊Real.sqrt (k:ℝ)⌋₊
  let F (z : Multiset ℕ) := g (TothMixing.multisetToY k z)
  let X (θ : Θ) := F (TothMixing.stickList k (U θ))
  have he : unifK k (fun ρ => g (ranksK k ρ)) = ∫ θ, X θ ∂ν := by
    unfold X
    rw [TothMixing.integral_stickList_eq_EN hU hu hlaw k F]
    simp only [unifK, TothMixing.EN, one_div, stickSorted hk, F]
  have ix : Integrable X ν := by
    have hm : Measurable X := by
      have hh' := (TothMixing.stickListFin_measurable k F).comp
        (measurable_pi_iff.mpr (fun i : Fin k => (measurable_pi_apply i.val).comp hU))
      simpa only [Function.comp_def, TothMixing.stickListFin_eq] using hh'
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun θ =>
      (Real.norm_eq_abs _).trans_le (hg _))
  have iy : Integrable (fun θ => h (P θ)) ν :=
    Integrable.of_bound (hMh.comp hP).aestronglyMeasurable 1 (ae_of_all _ fun θ =>
      (Real.norm_eq_abs _).trans_le (hh _))
  obtain ⟨ir, er⟩ := stickMean hU hu hlaw n
  rw [he, ← integral_sub ix iy]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ θ, a + b * (2 * (n:ℝ) / k + 2 * remainder (U θ) n) ∂ν := by
      apply integral_mono_ae (ix.sub iy).abs
        ((integrable_const a).add (((integrable_const _).add (ir.const_mul 2)).const_mul b))
      filter_upwards [initial_states hu hlaw hp] with θ hθ
      have hx := TothMixing.multisetToY_state hk
        ((Multiset.sum_coe _).trans (TothMixing.stickList_sum k (U θ)))
      exact (hl _ _ hx hθ).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (stickDistance hk n (U θ) (P θ) (hu θ) (hp θ)) hb))
    _ = a + b * (2 * (n:ℝ) / k + 2 * (1/2:ℝ)^n) := by
      have ii : Integrable (fun θ => b * (2 * (n:ℝ) / k + 2 * remainder (U θ) n)) ν :=
        ((integrable_const _).add (ir.const_mul 2)).const_mul b
      rw [integral_add (integrable_const a) ii,
        integral_const_mul, integral_add (integrable_const _) (ir.const_mul 2), integral_const_mul, er]
      simp
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (stickRate hk) hb)

lemma mul_mem_unit {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    a * b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

lemma state_unit {x : ℕ → ℝ} (hx : State x) (i : ℕ) : x i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hx.2.1 _, unit (state_mem hx) i⟩

lemma rank_unit (k : ℕ) (ρ : Equiv.Perm (Fin k)) (i : ℕ) :
    ranksK k ρ i ∈ Set.Icc (0:ℝ) 1 := by
  rcases k.eq_zero_or_pos with h | hk
  · subst k
    simp [ranksK]
  rw [stickSorted hk]
  exact state_unit (TothMixing.PN_state hk ρ) i

lemma mod_compare {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} {ε L : ℝ}
    (hm : ModTest f ε L) (a b : Fin m → ℝ) (s t D : ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hab : ∀ i, |a i - b i| ≤ D) (hst : |s - t| ≤ D)
    (x y : ℕ → ℝ) (hx : State x) (hy : State y) :
    |f a (fun i => s*x i) - f b (fun i => t*y i)| ≤ ε + L*D + L*s*d1 x y := by
  have hd : 0 ≤ d1 x y := tsum_nonneg fun _ => abs_nonneg _
  have hsd := mul_nonneg hs.1 hd
  have hD := (abs_nonneg _).trans hst
  refine le_trans (hm a b _ _ ha hb (fun i => mul_mem_unit hs (state_unit hx i))
    (fun i => mul_mem_unit ht (state_unit hy i)) (D + s*d1 x y)
    (add_nonneg hD hsd) (fun i => (hab i).trans (le_add_of_nonneg_right hsd)) ?_) (by linarith)
  intro i
  have hd' : |x i - y i| ≤ d1 x y :=
    (hx.2.2.summable.sub hy.2.2.summable).abs.le_tsum i fun _ _ => abs_nonneg _
  refine (abs_sub_le _ (s * y i) _).trans ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hs.1,
    abs_of_nonneg (state_unit hy i).1, add_comm D]
  exact add_le_add (mul_le_mul_of_nonneg_left hd' hs.1)
    ((mul_le_of_le_one_right (abs_nonneg _) (state_unit hy i).2).trans hst)

lemma pdCompare {k : ℕ}
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    (hf : Continuous (Function.uncurry f)) (hb : ∀ x y, |f x y| ≤ 1)
    {ε L : ℝ} (hL : 0 ≤ L) (hm : ModTest f ε L)
    {a b : Fin m → ℝ} {s t D : ℝ}
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hb' : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hab : ∀ i, |a i - b i| ≤ D) (hst : |s - t| ≤ D) (hs0 : k = 0 → s = 0) :
    |unifK k (fun ρ => f a (fun j => s * ranksK k ρ j)) -
       ∫ θ, f b (fun j => t * P θ j) ∂ν| ≤ ε + L * D + L*s * (8 / Real.sqrt (k:ℝ)) := by
  have hme : Measurable (fun x : ℕ → ℝ => f b (fun j => t * x j)) := by
    exact hf.measurable.comp (measurable_const.prodMk
      (measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i)))
  have he (n : ℕ) (hn : 0 < n) := pdShift hn hU hP hu hlaw hp
    (fun x => f a (fun j => s * x j)) (fun x => f b (fun j => t * x j))
    (fun _ => hb _ _) (fun _ => hb _ _) hme (ε+L*D) (L*s) (mul_nonneg hL hs.1)
    (mod_compare hm a b s t D ha hb' hs ht hab hst)
  rcases k.eq_zero_or_pos with hk | hk
  · simpa only [hs0 hk, zero_mul, mul_zero, unifK_const] using he 1 (by decide)
  exact he k hk

end
end Mark783
