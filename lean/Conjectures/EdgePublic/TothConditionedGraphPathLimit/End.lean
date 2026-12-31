import Conjectures.EdgePublic.TothConditionedGraphPathLimit.EndChecks
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MultiTimeEngine

open MeasureTheory Filter Topology TothPTL GPathBridge GPathControl
open scoped Classical
noncomputable section
namespace GPath

variable {d r : ℕ}

lemma good_meas (s : Scene d r) (j : J r) (η : ℝ) :
    MeasurableSet {ω | ¬s.Good j η ω} := by
  have left (i : Fin r) (t : ℝ) :
      MeasurableSet {ω | s.closeTo (s.left i t ω) (s.a i) η} :=
    s.I.hπ_meas t (s.a i) (MeasurableSet.of_discrete (s:={x | s.closeTo x (s.a i) η}))
  have right (i : Fin r) (t : ℝ) :
      MeasurableSet {ω | s.closeTo (s.right i t ω) (s.b i) η} :=
    TothJBE.measurable_right_eval s.I.π s.I.hπ_meas s.β t (s.b i)
      (MeasurableSet.of_discrete (s:={x | s.closeTo x (s.b i) η}))
  refine MeasurableSet.compl (s:={ω | s.Good j η ω}) ?_
  simp only [Scene.Good,Set.ofPred_forall,Set.ofPred_and]
  refine MeasurableSet.iInter fun i => (left i _).inter ((right i _).inter
    (MeasurableSet.inter ?_ ?_))
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => left _ _
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => right _ _

def gauge (s : Scene d r) := Real.sqrt (Real.sqrt (s.h / s.β))

lemma good_cost (R : RWData d) {s : Scene d r} (hv : s.Valid) (j : J r) :
    s.I.μ.real {ω | ¬s.Good j (gauge s) ω} ≤
      ((r:ℝ) * (2 * (((d:ℝ)*2) * (768 * Real.exp 1 * 64)))) * (s.h/s.β) := by
  have hb : 0 < s.β := zero_lt_one.trans_le hv.1
  have hh : 0 < s.h := zero_lt_one.trans_le hv.2.1
  have hp : 0 < gauge s := by unfold gauge; positivity
  have hsub : {ω | ¬s.Good j (gauge s) ω} ≤ᵐ[s.I.μ] ⋃ i, avoid s (gauge s) i := by
    filter_upwards [good_ae hv j (gauge s)] with ω h
    exact fun hn => by_contra fun hx => hn (h hx)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  refine (measureReal_iUnion_fintype_le (μ:=s.I.μ) (avoid s (gauge s))).trans ?_
  refine (Finset.sum_le_sum (fun i _ => window_max R s.I (s.a i) (s.b i) hv.2.1 hv.2.2
    (show 0 < gauge s * Real.sqrt s.β by positivity))).trans ?_
  have h4 : (gauge s * Real.sqrt s.β / 2) ^ 4 = s.h * s.β / 16 := by
    have hq : gauge s ^ 4 = s.h / s.β := by
      rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul,gauge,Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
    have h2 : (Real.sqrt s.β) ^ 4 = s.β ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hb.le]
    rw [div_pow,mul_pow,hq,h2]
    field_simp
    ring
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul,bound,h4]
  exact le_of_eq (by field_simp; ring)

theorem good_limit {d r : ℕ} (_hd : 3 ≤ d) (R : RWData d) (j : J r)
    (s : ℕ → Scene d r) (hv : ∀ n, (s n).Valid)
    (_hb : Tendsto (fun n => (s n).β) atTop atTop)
    (hh : Tendsto (fun n => (s n).h/(s n).β) atTop (𝓝 0)) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      Tendsto (fun n => (s n).I.μ.real {ω | ¬(s n).Good j (η n) ω}) atTop (𝓝 0) := by
  refine ⟨fun n => gauge (s n), by simpa only [gauge,Real.sqrt_zero] using hh.sqrt.sqrt,?_⟩
  have ht := hh.const_mul ((r:ℝ) * (2 * (((d:ℝ)*2) * (768 * Real.exp 1 * 64))))
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun n => good_cost R (hv n) j) ht

end GPath
end
