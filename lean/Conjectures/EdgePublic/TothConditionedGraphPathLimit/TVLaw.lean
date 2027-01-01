import Conjectures.EdgePublic.TothConditionedGraphPathLimit.TVActual
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MultiTimeEngine

noncomputable section
open TothPTL MeasureTheory Filter Topology GPath GPathBridge GPathHeat
open scoped Classical
namespace GPathTV

variable {d r : ℕ}

lemma gap_meas (s : Scene d r) : Measurable s.gap := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact (TothJBE.measurable_right_eval s.I.π s.I.hπ_meas s.β s.h (s.b i)).sub
    (s.I.hπ_meas s.h (s.a i))

def joint (s : Scene d r) (R : RWData d) (j : J r) (g : Fin r → Lat d) :
    Measure (Fin r → R.Ξ) :=
  Measure.pi fun i => (conditioned R.ν {ξ | disp R.N ξ (s.mid j i) = g i} : Measure R.Ξ)

instance joint_prob (s : Scene d r) (R : RWData d) (j : J r) (g : Fin r → Lat d) :
    IsProbabilityMeasure (joint s R j g) := by unfold joint; infer_instance

lemma stitch_meas (s : Scene d r) (R : RWData d) (j : J r) (i : Fin r) (t : ℝ) :
    Measurable fun z : s.I.Ω × (Fin r → R.Ξ) => s.stitch R j z.1 i (z.2 i) t := by
  unfold Scene.stitch
  split_ifs
  · exact (s.I.hπ_meas t (s.a i)).comp measurable_fst
  · exact (TothJBE.measurable_right_eval s.I.π s.I.hπ_meas s.β (s.tm j i - t) (s.b i)).comp
      measurable_fst
  · refine measurable_pi_iff.mpr fun k => ?_
    have ha : Measurable fun z : s.I.Ω × (Fin r → R.Ξ) => s.left i s.h z.1 k :=
      (measurable_pi_apply k).comp ((s.I.hπ_meas s.h (s.a i)).comp measurable_fst)
    have hx : Measurable fun z : s.I.Ω × (Fin r → R.Ξ) => z.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    have hc : Measurable (Nat.cast : ℕ → ℤ) := measurable_of_countable _
    exact (ha.add (hc.comp ((R.hN_meas (k,true) (t-s.h)).comp hx))).sub
      (hc.comp ((R.hN_meas (k,false) (t-s.h)).comp hx))

lemma refPath_meas (s : Scene d r) (R : RWData d) (j : J r) :
    Measurable (Function.uncurry (s.refPath R j)) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun u =>
    measurable_pi_iff.mpr fun k => ?_
  have h := (measurable_pi_apply k).comp (stitch_meas s R j i ((u.val:ℝ) * s.tm j i))
  exact (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp h).sub measurable_const).div_const _

def raw (s : Scene d r) (R : RWData d) (j : J r) (ω : s.I.Ω)
    (ξ : Fin r → R.Ξ) : Raw d r := fun i q => s.stitch R j ω i (ξ i) (phase s j i q)

lemma raw_meas (s : Scene d r) (R : RWData d) (j : J r) :
    Measurable (Function.uncurry (raw s R j)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q =>
    stitch_meas s R j i (phase s j i q)

lemma at_meas (s : Scene d r) (R : RWData d) (j : J r) (ω : s.I.Ω) :
    Measurable (raw s R j ω) :=
  (raw_meas s R j).comp measurable_prodMk_left

def rho (s : Scene d r) (R : RWData d) (j : J r) (ω : s.I.Ω) : Measure (Raw d r) :=
  (s.law R j ω).map (raw s R j ω)

lemma law_eq (s : Scene d r) (R : RWData d) (j : J r) (ω : s.I.Ω) :
    s.law R j ω = joint s R j (s.gap ω) := rfl

private lemma chooseMeas {Ω A Z : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] [MeasurableSpace Z]
    (g : Ω → A) (hg : Measurable g) (f : A → Ω → Z) (hf : ∀ a, Measurable (f a)) :
    Measurable (fun ω => f (g ω) ω) := by
  have hm : Measurable (Function.uncurry f) := measurable_from_prod_countable_right hf
  exact hm.comp (hg.prodMk measurable_id)

lemma rho_meas (s : Scene d r) (R : RWData d) (j : J r)
    (B : Set (Raw d r)) (hB : MeasurableSet B) : Measurable (fun ω => rho s R j ω B) := by
  simp_rw [rho, Measure.map_apply (at_meas s R j _) hB, law_eq]
  refine chooseMeas s.gap (gap_meas s)
    (fun g ω => joint s R j g (raw s R j ω ⁻¹' B)) fun g => ?_
  exact measurable_measure_prodMk_left (ν := joint s R j g) ((raw_meas s R j) hB)

lemma rho_prob (s : Scene d r) (R : RWData d) (j : J r) (ω : s.I.Ω) :
    IsProbabilityMeasure (rho s R j ω) :=
  (Measure.isProbabilityMeasure_map_iff (at_meas s R j ω).aemeasurable).mpr inferInstance

lemma pos_rw (R : RWData d) (x y : Lat d) {t : ℝ} (ht : 0 < t) :
    R.ν {ξ | rwPos R x ξ t = y} ≠ 0 := by
  have h : (R.ν {ξ | rwPos R x ξ t = y}).toReal = TothGreen.kernel t (y-x) :=
    TothJBE.rw_prob_eq_kernel R.Ξ R.ν R.N R.hN_meas R.hN0 R.hN_law x y ht
  exact fun hz => by simpa [hz] using (TothJBE.kernel_pos ht (y-x)).trans_eq h.symm

def endSet (s : Scene d r) (R : RWData d) (j : J r) (ω : s.I.Ω) (i : Fin r) : Set R.Ξ :=
  {ξ | rwPos R (s.left i s.h ω) ξ (s.mid j i) = s.right i s.h ω}

lemma law_pi (s : Scene d r) (hv : s.Valid) (R : RWData d) (j : J r) (ω : s.I.Ω) :
    s.law R j ω = Measure.pi (fun i => ProbabilityTheory.cond R.ν (endSet s R j ω i)) := by
  have he (i : Fin r) : {ξ | disp R.N ξ (s.mid j i) = s.gap ω i} = endSet s R j ω i := by
    ext ξ
    have hx : rwPos R (s.left i s.h ω) ξ (s.mid j i) =
        disp R.N ξ (s.mid j i) + s.left i s.h ω := by
      ext k
      simp only [rwPos,disp,Pi.add_apply]
      ring
    simp only [Scene.gap,endSet,Set.mem_ofPred_eq,hx,eq_sub_iff_add_eq]
  unfold Scene.law
  congr 1
  funext i
  rw [he]
  exact ite_eq_right (pos_rw R _ _ (sub_pos.mpr (tm_big s hv j i)))

lemma law_ae (s : Scene d r) (hv : s.Valid) (R : RWData d) (j : J r) (ω : s.I.Ω)
    (i : Fin r) {p : R.Ξ → Prop} (hp : ∀ᵐ ξ ∂R.ν, p ξ) :
    ∀ᵐ ξ ∂s.law R j ω, p (ξ i) := by
  rw [law_pi s hv R j ω]
  have hi (k : Fin r) : IsProbabilityMeasure (ProbabilityTheory.cond R.ν (endSet s R j ω k)) :=
    ProbabilityTheory.cond_isProbabilityMeasure (pos_rw R _ _ (sub_pos.mpr (tm_big s hv j k)))
  exact (measurePreserving_eval
    (fun k => ProbabilityTheory.cond R.ν (endSet s R j ω k)) i).quasiMeasurePreserving.ae
      (ProbabilityTheory.cond_absolutelyContinuous.ae_le hp)

end GPathTV

namespace GPath
open GPathTV

theorem value_meas {d r : ℕ} (s : Scene d r) (R : RWData d) (j : J r)
    (f : U d r → ℝ) (hf : Test f) (_hv : s.Valid) : Measurable (s.value R j f) := by
  unfold Scene.value
  simp_rw [law_eq]
  refine GPathTV.chooseMeas s.gap (gap_meas s)
    (fun g ω => ∫ ξ, f (s.refPath R j ω ξ) ∂joint s R j g) fun g => ?_
  exact ((hf.1.comp (refPath_meas s R j)).stronglyMeasurable.integral_prod_right'
    (ν := joint s R j g)).measurable

end GPath
end
