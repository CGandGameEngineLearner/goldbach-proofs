module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.Box

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace ArithmeticProofFramework.Ultralimits.OfDiscreteFiniteIcoTheory

section General
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

theorem addBound_339 {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : fderivEqAdd (p.map f) q ≤ ε) (h' : fderivEqAdd (q.map g) r ≤ ε') : fderivEqAdd (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have h₁ := ciSupLeMapMeasureRealApplyLe (p.map f) q g
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h₁
  exact (addBound_17 _ (q.map g) _).trans (add_le_add (h₁.trans h) h')

theorem uniformOnIdentity {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, uniformOnEqNcard hA,
    uniformOnEqNcard (hA.image f), ← Set.image_inter_preimage, (hf.mono Set.inter_subset_left).ncard_image,
    hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem prodBound_20 (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    fderivEqAdd ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ fderivEqAdd (p.map f) p' := by
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using prodLeAdd (p.map f) p' q q

theorem prodBound_23 (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    fderivEqAdd ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ fderivEqAdd (q.map f) q' := by
  rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
  simpa using prodLeAdd p p (q.map f) q'

theorem prodIdentity_83 (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun c => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {c} = {c.1.1} ×ˢ {c.2} ×ˢ {c.1.2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    tauto
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, ← Set.singleton_prod_singleton,
    ← Set.singleton_prod_singleton]
  simp only [Measure.prod_prod]
  ring
end General

theorem measureIdentity_44 {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (measureInProof_6 Q).map (fun r => (a * r + m) % Q) = measureInProof_6 Q := by
  have hAevalGtElim : 0 < Q := hQ
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := fun r hr s hs h => by
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd h
      rwa [add_sub_add_right_eq_sub, ← mul_sub] at this
    have h₂ : r ≡ s [ZMOD Q] := Int.modEq_iff_dvd.2 (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.ModEq, Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) := fun r _ =>
    ⟨Int.emod_nonneg _ hAevalGtElim.ne', Int.emod_lt_of_pos _ hAevalGtElim⟩
  rw [measureInProof_6, uniformOnIdentity (Set.finite_Ico _ _) hinj,
    (((Set.finite_Ico _ _).injOn_iff_bijOn_of_mapsTo hmaps).1 hinj).image_eq]

theorem measureBound_4 (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    fderivEqAdd (p.map fun x => (m - x) % Q) (measureInProof_6 Q) ≤ fderivEqAdd (p.map fun x => x % Q) (measureInProof_6 Q) := by
  have := isProbabilityMeasureMeasure hQ
  have h := addBound_339 (p := p) (f := fun x => x % Q) le_rfl
    ((congrArg (fderivEqAdd · _) (measureIdentity_44 hQ (a := -1) isCoprime_one_right.neg_right m)).trans (valueEqZero_39 _)).le
  rw [add_zero] at h
  convert h using 3
  funext x
  rw [neg_one_mul, neg_add_eq_sub, Int.sub_emod_emod]

theorem prodLeMeasure_2 (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    fderivEqAdd ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((measureInProof_6 Q).prod (measureInProof_6 Q')) ≤
      fderivEqAdd (p.map fun x => x % Q) (measureInProof_6 Q) + fderivEqAdd (q.map fun x => x % Q') (measureInProof_6 Q') := by
  have := isProbabilityMeasureMeasure hQ
  have := isProbabilityMeasureMeasure hQ'
  have h₀ : fderivEqAdd ((p.prod q).map Prod.swap) (q.prod p) ≤ 0 := by rw [Measure.prod_swap, valueEqZero_39]
  have h₁ := prodLeReal q (measureInProof_6 Q') p (fun v x => (g v - x) % Q') ∅ (valueNonneg_27 _ _)
    fun v _ => measureBound_4 q hQ' (g v)
  have h₂ : fderivEqAdd (((measureInProof_6 Q').prod p).map Prod.swap) (p.prod (measureInProof_6 Q')) ≤ 0 := by rw [Measure.prod_swap, valueEqZero_39]
  have h := addBound_339 (addBound_339 (addBound_339 h₀ h₁) h₂) (prodBound_20 p (measureInProof_6 Q) (measureInProof_6 Q') fun x => x % Q)
  rw [measureReal_empty, zero_add, add_zero, add_zero, add_comm] at h
  exact h

private theorem expHc {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (hvImpl : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (c : ℝ) * (a * v / c : ℤ) + (a * v % c : ℤ) = a * v := by exact_mod_cast Int.mul_ediv_add_emod (a * v) c
  have h₂ : (0 : ℝ) ≤ (a * v % c : ℤ) := by exact_mod_cast Int.emod_nonneg _ hc0.ne'
  have h₃ : ((a * v % c : ℤ) : ℝ) ≤ c := by exact_mod_cast (Int.emod_lt_of_pos _ hc0).le
  have h₄ : |(a : ℝ) * v| ≤ a * Real.exp y := by
    rw [abs_mul, Nat.abs_cast]
    gcongr
  obtain ⟨h₅, h₆⟩ := abs_le.1 h₄
  rw [div_add_one hc'.ne', le_div_iff₀ hc', ← abs_of_pos hc', ← abs_mul, abs_of_pos hc', abs_le]
  constructor <;> linarith

theorem measureLeExp_9 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    fderivEqAdd (((measureInProof_4 x).prod (measureInProof_4 y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((measureInProof_4 (x + Real.log c)).prod (measureInProof_4 (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := isProbabilityMeasureMeasure hc1
  have h₁ := prodLeReal (measureInProof_4 x) (measureInProof_4 x) (measureInProof_4 y) (fun v t => t + a * v / (c : ℤ))
    {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity) fun v hvImpl =>
      (measureLeExp_2 x _).trans (by gcongr; exact expHc hc (not_lt.1 hvImpl))
  rw [measureReal_def, ArithmeticAbelianHeightsCondition_6.measureEqZero_2, ENNReal.toReal_zero, add_zero] at h₁
  have h₂ := (prodBound_23 (measureInProof_4 x) (measureInProof_4 y) (measureInProof_10 y c) _).trans (measureLeExp_4 y hc)
  have h₃ : fderivEqAdd (((measureInProof_4 x).prod (measureInProof_10 y c)).map (Prod.map id (Prod.map id fun r => (a * r + 0) % (c : ℤ))))
      ((measureInProof_4 x).prod (measureInProof_10 y c)) ≤ 0 := by
    refine (prodBound_23 _ _ _ _).trans ((prodBound_23 _ _ _ _).trans ?_)
    rw [measureIdentity_44 hc1 (Nat.isCoprime_iff_coprime.2 hac.symm), valueEqZero_39]
  have h₄ : fderivEqAdd (((measureInProof_4 x).prod (measureInProof_10 y c)).map fun v => ((v.1, v.2.2), v.2.1))
      ((measureInProof_10 (x + Real.log c) c).prod (measureInProof_4 (y - Real.log c))) ≤ 0 := by
    rw [prodIdentity_83, measureInProof_10, add_sub_cancel_right, valueEqZero_39]
  have h₅ := (prodBound_20 _ _ (measureInProof_4 (y - Real.log c)) _).trans (measureLeExp_3 (x + Real.log c) hc)
  have h := addBound_339 (addBound_339 (addBound_339 (addBound_339 h₁ h₂) h₃) h₄) h₅
  rw [add_zero, add_zero] at h
  convert h using 3
  funext v
  have e := Int.mul_ediv_add_emod (a * v.2) c
  have e' : a * (v.2 % c) % (c : ℤ) = a * v.2 % c := (Int.mod_modEq v.2 c).mul_left a
  simp only [Prod.map, id, add_zero, e', Prod.mk.injEq, and_true]
  linarith

theorem measureLeExp_7 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    fderivEqAdd (((measureInProof_4 x).prod (measureInProof_4 y)).map fun v => (c : ℤ) * v.1 + a * v.2) (measureInProof_4 (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have h₁ : fderivEqAdd (((measureInProof_4 (x + Real.log c)).prod (measureInProof_4 (y - Real.log c))).map Prod.fst)
      (measureInProof_4 (x + Real.log c)) ≤ 0 := by rw [Measure.map_fst_prod, measure_univ, one_smul, valueEqZero_39]
  simpa only [add_zero] using addBound_339 (measureLeExp_9 x y hc hac) h₁

theorem measureLeExp_5 (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    fderivEqAdd (((measureInProof_4 x).prod (measureInProof_4 y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((measureInProof_6 Q).prod (measureInProof_6 Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (fderivEqAdd ((measureInProof_4 (x + Real.log u)).map fun t => t % Q) (measureInProof_6 Q) +
          fderivEqAdd ((measureInProof_4 (y - Real.log u)).map fun t => t % Q') (measureInProof_6 Q')) := by
  have := isProbabilityMeasureMeasure hQ
  have := isProbabilityMeasureMeasure hQ'
  have h := addBound_339 (measureLeExp_9 x y hu (Nat.coprime_one_left u)) (prodLeMeasure_2 _ _ hQ hQ' fun t => t / (u : ℤ))
  convert h using 3
  funext v
  have hu0 : (u : ℤ) ≠ 0 := by omega
  simp only [Nat.cast_one, one_mul]
  rw [add_comm (u * v.1), Int.add_mul_ediv_left _ _ hu0, add_sub_cancel_left]

section MaxCandidateOrderCondition
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def linearIndependentIdentity (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem measureIdentity_34 (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      linearIndependentIdentity = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : linearIndependentIdentity ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [linearIndependentIdentity, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem measureLeInl (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    fderivEqAdd ((Measure.pi μ).map fun v =>
             linearIndependentIdentity (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, fderivEqAdd (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, fderivEqAdd ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have h := ciSupLeMapMeasureRealApplyLe
    (((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      (Prod.map (fun p k => φ k (p k)) fun w β => ψ β (w β)))
    ((Measure.pi fun k => (ν (.inl k)).prod (ν (.inr (.inl k)))).prod (Measure.pi fun β => ν (.inr (.inr β)))) linearIndependentIdentity
  rw [measureIdentity_34, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  rw [← measureIdentity_34 μ, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine le_trans h ?_
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
  exact (prodLeAdd _ _ _ _).trans (add_le_add (measureLeSum _ _) (measureLeSum _ _))
end MaxCandidateOrderCondition

end ArithmeticProofFramework.Ultralimits.OfDiscreteFiniteIcoTheory
