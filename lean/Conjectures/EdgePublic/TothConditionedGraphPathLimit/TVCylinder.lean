import Conjectures.EdgePublic.TothConditionedGraphPathLimit.TVStitch

noncomputable section
open TothPTL MeasureTheory GPath
open scoped Classical
namespace GPathTV

variable {d r : ℕ}

lemma cylinder (s : Scene d r) (hv : s.Valid) (R : RWData d) (j : J r) (ω : s.I.Ω)
    (F : Fin r → Finset ℚ) (z : Raw d r) :
    (rho s R j ω {y | ∀ i, ∀ q ∈ F i, y i q = z i q}).toReal =
    ∏ i, (R.ν {ξ | ξ ∈ endSet s R j ω i ∧ ∀ q ∈ F i,
      s.stitch R j ω i ξ (phase s j i q) = z i q}).toReal /
      (R.ν (endSet s R j ω i)).toReal := by
  let B : Set (Raw d r) := {y | ∀ i, ∀ q ∈ F i, y i q = z i q}
  have hB : MeasurableSet B := by
    simp only [B,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun q =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun
        ((measurable_pi_apply q).comp (measurable_pi_apply i)) measurable_const
  let A (i : Fin r) : Set R.Ξ := {ξ | ∀ q ∈ F i, s.stitch R j ω i ξ (phase s j i q) = z i q}
  have hp : (raw s R j ω ⁻¹' B) = Set.univ.pi A := by
    ext ξ
    simp only [B,Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_pi,Set.mem_univ,true_implies,A,raw]
  rw [rho,Measure.map_apply (at_meas s R j ω) hB,hp,law_pi s hv R j ω,
    Measure.pi_pi,ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : MeasurableSet (endSet s R j ω i) :=
    measurable_rwPos R _ _ (MeasurableSet.singleton _)
  rw [ProbabilityTheory.cond_apply he,mul_comm,← div_eq_mul_inv,ENNReal.toReal_div]
  rfl

lemma weight_nonneg (s : Scene d r) (R : RWData d) (j : J r) : 0 ≤ s.w R j :=
  Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

lemma weight_summable (hd : 3 ≤ d) (s : Scene d r) (hv : s.Valid) (R : RWData d) :
    Summable (s.w R) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hβ := beta_pos s hv
  have hs : Summable (fun k : ℕ => ((k:ℝ)+1)^(-((d:ℝ)/2))) :=
    TothGreen.powers (by linarith only [hd'])
  refine TothJBE.summable_pi_prod_fin
    (fun (i : Fin r) (k : ℕ) =>
      (R.ν {ξ | rwPos R (s.a i) ξ (((k:ℝ)+1)*s.β) = s.b i}).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) ?_
  intro i
  refine (hs.mul_right (s.β ^ (-((d:ℝ)/2)))).of_nonneg_of_le
    (fun _ => ENNReal.toReal_nonneg) fun k => ?_
  refine le_trans (TothJBE.rw_prob_eq_kernel R.Ξ R.ν R.N R.hN_meas R.hN0 R.hN_law
    (s.a i) (s.b i) (t:=((k:ℝ)+1)*s.β) (by positivity)).le ?_
  have h := TothGreen.kernel_le (TothGreen.mesh_lower hv.1 k) (s.b i - s.a i)
  rw [neg_div, Real.mul_rpow (by positivity) hβ.le] at h
  exact h

end GPathTV
end
