import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.TightGrid

open MeasureTheory Filter TothHeatBridge TothHeatLine
open scoped NNReal ENNReal Real

namespace Loop8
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

lemma conditioned_grid (hN : ∀ i t, Measurable (N i t)) (hm : ∀ i ξ, Monotone (fun t => N i t ξ))
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hL : JointLaw ν N) (hk : 0 < k)
    (hM : 2 ≤ m) {η b : ℝ} (he : 0 < η) (h4 : 4 ≤ b) (hb : (m:ℝ) ≤ b)
    (hs : price d k η / m ≤ η * ((Real.sqrt b)^d * q (k*b) 0 ^ d)) (J : Finset ℚ) :
    (law ν N b k : Measure (Paths d)).real (fail k m η J) ≤ η := by
  have hp : 0 < b := by linarith
  have hEvent : MeasurableSet (fail (d:=d) k m η J) := by
    have h : fail (d:=d) k m η J = ⋃ t ∈ J, ⋃ i, {p : Paths d | η < |p t i - p (snap k m t) i|} := by
      ext; simp [fail]
    rw [h]
    exact MeasurableSet.biUnion J.countable_toSet (fun _ _ => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (by fun_prop))
  let E := {ξ | disp N ξ (k*b) = 0}
  have hz : ν E ≠ 0 := return_ne_zero hk hp h0 hL
  have hpos : 0 < (ν E).toReal := ENNReal.toReal_pos hz (measure_ne_top ν E)
  have hE : MeasurableSet E := meas_disp hN _ (measurableSet_singleton _)
  have hc : (conditioned ν E : Measure Ξ) = ProbabilityTheory.cond ν E := by
    change (if ν E = 0 then ν else ProbabilityTheory.cond ν E) = _
    exact ite_eq_right hz
  rw [measureReal_def,law,ProbabilityMeasure.map_apply' _ (meas_clamped_path hN _ _).aemeasurable
    hEvent, hc, ProbabilityTheory.cond_apply hE, Set.inter_comm,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_le_iff₀ hpos]
  refine (finite_grid hN hm h0 hL hk hM he h4 hb J).trans ?_
  change cost d k m η b ≤ ν.real {ξ | disp N ξ (k*b) = 0} * η
  rw [return_prob hk hp hN h0 hm hL]
  apply le_of_mul_le_mul_right _ (show 0 < (Real.sqrt b)^d by positivity)
  rw [cost_eq d k (by omega) he hp]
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
theorem tight {d k : ℕ} (hd : 3 ≤ d) (hk : 0 < k) {η : ℝ} (he : 0 < η) :
    ∃ σ : ℚ → ℚ, (Set.range σ).Finite ∧ ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b →
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
        (N : Dir d → ℝ → Ξ → ℕ),
        (∀ i t, Measurable (N i t)) → (∀ i ξ, N i 0 ξ = 0) →
        (∀ i ξ, Monotone (fun s => N i s ξ)) → JointLaw ν N →
        (law ν N b k : Measure (Paths d)).real
          {p : Paths d | ∃ q : ℚ, ∃ i, η < |p q i - p (σ q) i|} ≤ η := by
  let C := 1 / (4*Real.pi*k)^((d:ℝ)/2)
  have hc : 0 < C := by unfold C; positivity
  have hd' : 0 < d := by omega
  have hprice : 0 < price d k η := by unfold price; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (2 + price d k η / (η * (C/2)))
  have hm2 : 2 ≤ m := by
    have h' : 0 < price d k η / (η * (C/2)) := by positivity
    exact_mod_cast (show (2:ℝ) ≤ m by linarith)
  have hm' : 0 < m := by omega
  have hsmall : price d k η / m ≤ η * (C/2) := by
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < η * (C/2))).mp (by linarith)
  have hp := (prob_limit d hk).eventually (lt_mem_nhds (show C/2 < C by linarith))
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.1 hp
  refine ⟨snap k m,snap_finite hk hm',max b₀ (max 4 m),?_⟩
  intro b hb Ξ _ ν _ N hN h0 hmono hL
  obtain ⟨hb',hh⟩ := max_le_iff.mp hb
  obtain ⟨h4,hmB⟩ := max_le_iff.mp hh
  exact complete_grid _ k m he (conditioned_grid hN hmono h0 hL hk hm2 he h4 hmB
    (hsmall.trans (mul_le_mul_of_nonneg_left (hb₀ b hb').le he.le)))

end
end Loop8
