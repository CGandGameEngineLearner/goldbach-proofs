import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.TightGrid
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Common

open MeasureTheory Filter TothFarBridge TothHeatLine
open scoped NNReal ENNReal Real

namespace DistantBridge
noncomputable section

namespace RW

variable {d k m : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {N : Dir d → ℝ → Ξ → ℕ}

def price (d k : ℕ) (η : ℝ) :=
  (k:ℝ) * ((d:ℝ)*2) * 2^d * (768 * Real.exp 1) / η^4

lemma cost_eq (d k : ℕ) (hm : 0 < m) {η b : ℝ} (he : 0 < η) (hb : 0 < b) :
    cost d k m η b * (Real.sqrt b)^d = price d k η / m := by
  have h4 : (Real.sqrt b)^4 = b^2 := by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt hb.le]
  unfold cost price
  rw [Nat.cast_mul, div_pow, mul_pow η, h4]
  field_simp

lemma conditioned_grid (R : TothPTL.RWData d) (target : Fin d → ℤ)
    (hM : 2 ≤ m) {η b : ℝ} (he : 0 < η) (h4 : 4 ≤ b) (hb : (m:ℝ) ≤ b)
    (hpos : 0 < R.ν.real {ξ | disp R.N ξ b = target})
    (hs : price d 1 η / m ≤ η * ((Real.sqrt b)^d * R.ν.real {ξ | disp R.N ξ b = target}))
    (J : Finset ℚ) :
    (pinned R b target : Measure (Paths d)).real (fail 1 m η J) ≤ η := by
  have hp : 0 < b := by linarith
  have hEvent : MeasurableSet (fail (d:=d) 1 m η J) := by
    have h : fail (d:=d) 1 m η J = ⋃ t ∈ J, ⋃ i, {p : Paths d | η < |p t i - p (snap 1 m t) i|} := by
      ext; simp [fail]
    rw [h]
    exact MeasurableSet.biUnion J.countable_toSet (fun _ _ => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (by fun_prop))
  let E := {ξ | disp R.N ξ b = target}
  change 0 < (R.ν E).toReal at hpos
  have hz : R.ν E ≠ 0 := by
    intro h
    simp [h] at hpos
  have hE : MeasurableSet E := meas_disp R.hN_meas _ (measurableSet_singleton _)
  have hc : (conditioned R.ν E : Measure R.Ξ) = ProbabilityTheory.cond R.ν E := by
    change (if R.ν E = 0 then R.ν else ProbabilityTheory.cond R.ν E) = _
    exact ite_eq_right hz
  rw [measureReal_def, pinned, ProbabilityMeasure.map_apply' _
    (meas_clamped_path R.hN_meas _ _).aemeasurable hEvent, hc, ProbabilityTheory.cond_apply hE,
    Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_le_iff₀ hpos]
  have hg := finite_grid target R.hN_meas R.hN_mono R.hN0 R.hN_law (k:=1) zero_lt_one
    hM he h4 hb J
  rw [Nat.cast_one, one_mul] at hg
  refine hg.trans ?_
  change cost d 1 m η b ≤ R.ν.real {ξ | disp R.N ξ b = target} * η
  apply le_of_mul_le_mul_right _ (show 0 < (Real.sqrt b)^d by positivity)
  rw [cost_eq d 1 (by omega) he hp]
  exact hs.trans_eq (by ring)

lemma complete_grid (μ : Measure (Paths d)) [IsProbabilityMeasure μ] (k m : ℕ)
    {η : ℝ} (he : 0 < η) (h : ∀ J, μ.real (fail k m η J) ≤ η) :
    μ.real {p | ∃ q : ℚ, ∃ i, η < |p q i - p (snap k m q) i|} ≤ η := by
  let A := fun J => fail (d:=d) k m η J
  have hmono : Monotone A := by
    intro U V hUV p hp
    obtain ⟨q,hq,hq'⟩ := hp
    exact ⟨q,hUV hq,hq'⟩
  have hdir : Directed (· ⊆ ·) A :=
    fun U V => ⟨U ∪ V,hmono Finset.subset_union_left,hmono Finset.subset_union_right⟩
  have hu : {p : Paths d | ∃ q : ℚ, ∃ i, η < |p q i - p (snap k m q) i|} = ⋃ J, A J := by
    ext p
    constructor
    · rintro ⟨q,hq⟩
      exact Set.mem_iUnion.mpr ⟨{q},q,Finset.mem_singleton_self _,hq⟩
    intro hp
    obtain ⟨_,q,_,hq⟩ := Set.mem_iUnion.mp hp
    exact ⟨q,hq⟩
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) he.le).mp
  rw [hu,hdir.measure_iUnion]
  exact iSup_le fun J => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) he.le).mpr (h J)

end RW

open RW in
theorem tight {d : ℕ} (hd : 3 ≤ d) (R : TothPTL.RWData d)
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) {z : ℕ → Fin d → ℤ}
    {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ n in atTop, c ≤ (Real.sqrt (b n))^d * R.ν.real {ξ | disp R.N ξ (b n) = z n})
    (η : ℝ) (he : 0 < η) :
    ∃ σ : ℚ → ℚ, (Set.range σ).Finite ∧ ∀ᶠ n in atTop,
      (pinned R (b n) (z n) : Measure (Paths d)).real
        {p | ∃ q : ℚ, ∃ i, η < |p q i - p (σ q) i|} ≤ η := by
  have hd' : 0 < d := by omega
  have hprice : 0 < price d 1 η := by unfold price; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (2 + price d 1 η / (η * c))
  have hm2 : 2 ≤ m := by
    have h' : 0 < price d 1 η / (η * c) := by positivity
    exact_mod_cast (show (2:ℝ) ≤ m by linarith)
  have hm' : 0 < m := by omega
  have hsmall : price d 1 η / m ≤ η * c := by
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < η * c)).mp (by linarith)
  refine ⟨snap 1 m,snap_finite zero_lt_one hm',?_⟩
  filter_upwards [hb.eventually (eventually_ge_atTop 4),
    hb.eventually (eventually_ge_atTop (m:ℝ)),hp] with n h4 hmb hn
  have hpos : 0 < R.ν.real {ξ | disp R.N ξ (b n) = z n} :=
    pos_of_mul_pos_right (hc.trans_le hn) (by positivity)
  exact complete_grid _ 1 m he (conditioned_grid R (z n) hm2 he h4 hmb hpos
    (hsmall.trans (mul_le_mul_of_nonneg_left hn he.le)))

end
end DistantBridge
