import Conjectures.TriangleLogSaving.Gi02.PriorMert
import Conjectures.TriangleLogSaving.Gi02.PriorSmooth
import Conjectures.TriangleLogSaving.Gh08.Ints

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Uses our verified GH08 innerInt and logarithmic layer definitions.
open Finset Filter Real DR AreaH
open scoped Topology Classical
namespace FArc

theorem shiftApprox (n : ℕ) (a b l u E R : ℝ) (f : ℝ → ℝ)
    (ha : a ∈ Set.Icc l u) (hb : b ∈ Set.Icc l u)
    (hl : 1/8 ≤ l) (hu : u ≤ 3/4) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hf : ContinuousOn f (Set.Icc l u))
    (hbnd : ∀ z ∈ Set.Icc l u, |f z| ≤ R)
    (hm : MonotoneOn f (Set.Icc l u) ∨ AntitoneOn f (Set.Icc l u))
    (hd : ∀ s t : ℝ, 1/8 ≤ s → s ≤ t → t ≤ 3/4 →
      |(∑ p ∈ layer n s t, 1/(p:ℝ)) - ∫ z in s..t, 1/z| ≤ E)
    (x y : ℝ) (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) :
    |(∑ p ∈ layer n x y, 1/(p:ℝ)*f (lv n p)) - ∫ z in a..b, (1/z)*f z| ≤
      4*R*E + 8*R*(|x-a| + |max x y-b|) := by
  have hmxy : max x y ∈ Set.Icc l u :=
    ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩
  have sub := Set.Icc_subset_Icc hx.1 hmxy.2
  have h := approx n x (max x y) E R f (hl.trans hx.1) (hmxy.2.trans hu)
    (le_max_left _ _) he hr (hf.mono sub) (fun z hz => hbnd z (sub hz))
    (hm.imp (fun h => h.mono sub) (fun h => h.mono sub))
    (fun s t hs hst ht => hd s t (hl.trans (hx.1.trans hs)) hst (ht.trans (hmxy.2.trans hu)))
  have hly : layer n x (max x y) = layer n x y := by
    ext p
    simp only [layer, mem_filter, le_max_iff]
    grind
  rw [hly] at h
  let g := fun z : ℝ => (1/z)*f z
  have hc : ContinuousOn g (Set.Icc l u) :=
    (continuousOn_const.div continuousOn_id (fun z hz => ne_of_gt (by
      change 0 < z
      linarith [hz.1]))).mul hf
  have sub' {s t : ℝ} (hs : s ∈ Set.Icc l u) (ht : t ∈ Set.Icc l u) :
      Set.uIcc s t ⊆ Set.Icc l u :=
    Set.Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
  have bd {s t : ℝ} (hs : s ∈ Set.Icc l u) (ht : t ∈ Set.Icc l u) :
      |∫ z in s..t, g z| ≤ 8*R*|t-s| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro z hz
    have hz' := sub' hs ht (Set.uIoc_subset_uIcc hz)
    have hp : 0 < z := by linarith [hz'.1]
    unfold g
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/z)]
    exact mul_le_mul ((div_le_iff₀ hp).mpr (by linarith [hz'.1])) (hbnd _ hz')
      (abs_nonneg _) (by norm_num)
  have i {s t : ℝ} (hs : s ∈ Set.Icc l u) (ht : t ∈ Set.Icc l u) :=
    (hc.mono (sub' hs ht)).intervalIntegrable (μ := MeasureTheory.volume)
  have h₁ := bd ha hx
  have h₂ := bd hb hmxy
  have e₁ := intervalIntegral.integral_add_adjacent_intervals (i ha hx) (i hx hmxy)
  have e₂ := intervalIntegral.integral_add_adjacent_intervals (i ha hb) (i hb hmxy)
  unfold g at *
  rw [abs_le] at h h₁ h₂ ⊢
  constructor <;> linarith only [h.1,h.2,h₁.1,h₁.2,h₂.1,h₂.2,e₁,e₂]

theorem inside : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (j : Bool) (η : ℝ), |η| ≤ margin n →
    ∀ p : ℕ, lv n p ≤ 1/2+margin n → lv n p ∈ Set.Icc (3/10:ℝ) (13/25) →
    |(∑ r ∈ mults n p η j, (1/(r:ℝ))*(1/(1-lv n p-lv n r))) -
      curve j (lv n p)| ≤ C/log n := by
  obtain ⟨C,hC,h⟩ := mertQ
  refine ⟨40*C + 240*log 8, by positivity, ?_⟩
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, ht.eventually (eventually_ge_atTop (100*log 8))] with n hd hn
  change 100*log 8 ≤ log n at hn
  have hp : 0 < log n := lt_of_lt_of_le (by positivity) hn
  have hm : margin n ≤ 1/100 := (div_le_iff₀ hp).mpr (by linarith)
  intro j η hη p hpa ha
  cases j with
  | false =>
    simp [mults, curve, lv]
    positivity
  | true =>
    simp only [mults, ite_true, splitP]
    rw [← innerInt _ ha]
    let a := lv n p
    change a ≤ 1/2 + margin n at hpa
    change a ∈ Set.Icc (3/10:ℝ) (13/25) at ha
    have lo := ha.1
    have hi := ha.2
    have hη' := abs_le.mp hη
    have hpos (z : ℝ) (hz : z ∈ Set.Icc (1/5:ℝ) (3/8)) : 0 < 1-a-z := by
      linarith [hz.2]
    let f := fun z : ℝ => 1/(1-a-z)
    have hf : ContinuousOn f (Set.Icc (1/5:ℝ) (3/8)) :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun z hz => (hpos z hz).ne')
    have hb : ∀ z ∈ Set.Icc (1/5:ℝ) (3/8), |f z| ≤ 10 := by
      intro z hz
      have hz' := hpos z hz
      unfold f
      rw [abs_of_pos (by positivity), div_le_iff₀ hz']
      linarith [hz.2]
    have mono : MonotoneOn f (Set.Icc (1/5:ℝ) (3/8)) := by
      intro s _ t ht' hst
      exact one_div_le_one_div_of_le (hpos _ ht') (by linarith)
    refine (shiftApprox n (1/4) ((1-a)/2) (1/5) (3/8) (C/log n) 10 f
      (by constructor <;> norm_num) (by constructor <;> linarith)
      (by norm_num) (by norm_num) (by positivity) (by norm_num) hf hb (.inl mono) hd
      (1/4+η) ((1-a)/2-η) (by constructor <;> linarith)
      (by constructor <;> linarith)).trans ?_
    have h₁ : |1/4+η-1/4| ≤ margin n := by rwa [add_sub_cancel_left]
    have h₂ : |max (1/4+η) ((1-a)/2-η) - (1-a)/2| ≤ 2*margin n := by
      rw [abs_le]
      constructor
      · linarith [le_max_right (1/4+η) ((1-a)/2-η)]
      · rw [sub_le_iff_le_add]
        apply max_le <;> linarith
    rw [add_div, mul_div_assoc, mul_div_assoc 240]
    unfold margin at h₁ h₂
    linarith only [h₁,h₂]

end FArc
