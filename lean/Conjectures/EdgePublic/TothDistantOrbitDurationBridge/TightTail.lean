import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.TightHeat

open MeasureTheory ProbabilityTheory TothFarBridge TothHeatLine
open scoped NNReal ENNReal Real

namespace DistantBridge.RW
noncomputable section

lemma dominate {ι U V : Type} [Countable ι] [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} [IsFiniteMeasure μ] {ν : Measure V} [IsFiniteMeasure ν]
    {A : Set U} {B : Set V} {C : ℝ} (hc : 0 ≤ C)
    (f : ι → Set U) (g : ι → Set V) (ha : A ⊆ ⋃ i, f i) (hb : ∀ i, g i ⊆ B)
    (hd : Pairwise (fun i j => Disjoint (g i) (g j))) (hg : ∀ i, MeasurableSet (g i))
    (h : ∀ i, μ.real (f i) ≤ C * ν.real (g i)) : μ.real A ≤ C * ν.real B := by
  have he : μ A ≤ ENNReal.ofReal C * ν B := by
    calc
      _ ≤ ∑' i, μ (f i) := (measure_mono ha).trans (measure_iUnion_le _)
      _ ≤ ∑' i, ENNReal.ofReal C * ν (g i) := by
        apply tsum_le_tsum
        intro i
        have hh := ENNReal.ofReal_le_ofReal (h i)
        rwa [ENNReal.ofReal_mul hc, measureReal_def, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hd hg]
        exact mul_le_mul_right (measure_mono (Set.iUnion_subset hb)) _
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h'
  exact h'

/- Reciprocal rates as in TothHeatLine.q_tail. We keep the tilted mass
   throughout so that the sum over the tail costs at most one. -/
lemma tilt {t z : ℝ} (ht : 1 ≤ t) (hz : 0 < z) :
    ∃ (a b : ℝ≥0), ∀ m : ℕ, z < m →
      q t m ≤ (384 * Real.exp 1 * t^2 / z^4) * mass a b m := by
  have h : 0 < t := by linarith
  let s := Real.sqrt t
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr ht
  have hs' : 0 < s := by linarith
  let r := 1+s⁻¹
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hr' : 0 < r := by linarith
  have he : t*r+t/r-2*t = 1/r := by
    rw [← show s^2 = t from Real.sq_sqrt h.le]
    unfold r
    field_simp
    ring
  have hu : t*r+t/r-2*t ≤ 1 := by rw [he, div_le_iff₀ hr', one_mul]; exact hr
  have hi : r⁻¹ ≤ Real.exp (-1/(2*s)) := by
    calc
      r⁻¹ = -1/(s+1)+1 := by unfold r; field_simp; ring
      _ ≤ -1/(2*s)+1 := by
        gcongr ?_ + (1:ℝ)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      _ ≤ _ := Real.add_one_le_exp _
  refine ⟨⟨t*r, by positivity⟩,⟨t/r, by positivity⟩,?_⟩
  intro m hm
  have hp : (r^m)⁻¹ ≤ 384 * t^2 / z^4 := by
    rw [← inv_pow]
    refine (pow_le_pow_left₀ (by positivity) hi m).trans ?_
    rw [← Real.exp_nat_mul]
    calc
      _ ≤ Real.exp (-(z/(2*s))) := by
        apply Real.exp_le_exp.mpr
        field_simp
        linarith
      _ ≤ _ := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        calc
          _ = z^4 / (384*t^2) * (384*t^2/z^4) := by field_simp
          _ ≤ _ := by
            rw [mul_comm _ (Real.exp _)]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hp := Real.pow_div_factorial_le_exp _ (show 0 ≤ z/(2*s) by positivity) 4
            refine le_trans (le_of_eq ?_) hp
            norm_num [Nat.factorial]
            rw [← show s^2 = t from Real.sq_sqrt h.le]
            field_simp
            ring
  rw [change_rates h.le hr']
  refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg _ _ m)
  refine (mul_le_mul (Real.exp_le_exp.mpr hu) hp (by positivity) (by positivity)).trans_eq ?_
  ring

lemma tail_bound {t : ℝ≥0} {z : ℝ} (ht : 1 ≤ (t:ℝ)) (hz : 0 < z) :
    (twins t t).real {w | z < (diff w : ℝ)} ≤ 384 * Real.exp 1 * (t:ℝ)^2 / z^4 := by
  obtain ⟨a,b,h⟩ := tilt ht hz
  let I := {m : ℕ // z < (m:ℝ)}
  let f := fun m : I => {w | diff w = (m.val:ℤ)}
  have hdom : (twins t t).real {w | z < (diff w : ℝ)} ≤
      (384 * Real.exp 1 * (t:ℝ)^2 / z^4) * (twins b a).real Set.univ := by
    apply dominate (by positivity) f f _ (fun _ => Set.subset_univ _)
    · intro m n hne
      apply Set.disjoint_left.mpr
      intro w hw hw'
      have hmn : (m.val:ℤ) = n.val := Eq.trans (Eq.symm hw) hw'
      exact hne (Subtype.ext (by exact_mod_cast hmn))
    · exact fun _ => (Set.to_countable _).measurableSet
    · intro m
      unfold f
      rw [diff_prob,diff_prob]
      have hm := h _ m.property
      rw [self_rates t.coe_nonneg] at hm
      exact hm
    · intro w hw
      change z < (diff w : ℝ) at hw
      have hp : 0 < diff w := by exact_mod_cast hz.trans hw
      have hnat := Int.toNat_of_nonneg hp.le
      have hh : z < ((diff w).toNat : ℝ) := by
        rwa [← Int.cast_natCast, hnat]
      exact Set.mem_iUnion.mpr ⟨⟨_,hh⟩,hnat.symm⟩
  simpa using hdom

variable {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {N : Dir d → ℝ → Ξ → ℕ}

lemma signed_event (hN : ∀ i t, Measurable (N i t)) (hm : ∀ i ξ, Monotone (fun t => N i t ξ))
    (hL : JointLaw ν N) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (j : Dir d)
    (S : Set ℝ) :
    ν.real {ξ | signed N a b ξ j ∈ S} =
      (twins (rate (b-a) (sub_nonneg.mpr hab.le)) (rate (b-a) (sub_nonneg.mpr hab.le))).real
        {w | (diff w : ℝ) ∈ S} := by
  rw [← pair_law hN hL ha hab j, measureReal_def, measureReal_def, Measure.map_apply
    (two_meas hN _ _ _) (Set.to_countable _).measurableSet]
  simp only [signed_eq hm hab.le]
  rfl

lemma signed_tail (hN : ∀ i t, Measurable (N i t)) (hm : ∀ i ξ, Monotone (fun t => N i t ξ))
    (hL : JointLaw ν N) {a b z : ℝ} (ha : 0 ≤ a) (hab : 1 ≤ b-a) (hz : 0 < z)
    (j : Dir d) : ν.real {ξ | z < signed N a b ξ j} ≤ 384 * Real.exp 1 * (b-a)^2 / z^4 := by
  have h : a < b := by linarith
  refine (signed_event hN hm hL ha h j (Set.Ioi z)).trans_le ?_
  exact tail_bound (t:=rate (b-a) (sub_nonneg.mpr h.le)) hab hz

lemma signed_half (hN : ∀ i t, Measurable (N i t)) (hm : ∀ i ξ, Monotone (fun t => N i t ξ))
    (hL : JointLaw ν N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : Dir d) :
    1/2 ≤ ν.real {ξ | 0 ≤ signed N a b ξ j} := by
  rcases hab.eq_or_lt with rfl|hlt
  · norm_num [signed,delta]
  refine le_trans ?_ (signed_event hN hm hL ha hlt j (Set.Ici 0)).symm.le
  let t := rate (b-a) (sub_nonneg.mpr hlt.le)
  let D := {w | (diff w : ℝ) ∈ Set.Ici 0}
  have he : (twins t t).real (Prod.swap ⁻¹' D) = (twins t t).real D := by
    rw [measureReal_def, ← Measure.map_apply measurable_swap (Set.to_countable D).measurableSet,
      twins, Measure.prod_swap]
    rfl
  have hu : D ∪ Prod.swap ⁻¹' D = Set.univ := by
    ext w
    simp [D,diff,le_total]
  have hb := measureReal_union_le (μ:=twins t t) D (Prod.swap ⁻¹' D)
  rw [he,hu,probReal_univ] at hb
  change 1/2 ≤ (twins t t).real D
  linarith

end
end DistantBridge.RW
