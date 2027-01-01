import Conjectures.EdgePublic.TothConditionedGraphPathLimit.TVBasic
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.TVRef
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Params
import Conjectures.EdgePublic.TothJointBridgesEndPieces

noncomputable section
open MeasureTheory TothPTL GPathTV
open scoped Classical
namespace GPath
variable {d r : ℕ}

private lemma cyl_delay (s : Scene d r) (hv : s.Valid) (R : RWData d) {h : ℝ}
    (hh : s.h = h) (j : J r) (ω : s.I.Ω) (F : Fin r → Finset ℚ) (z : Raw d r) :
    (rho s R j ω {y | ∀ i, ∀ q ∈ F i, y i q = z i q}).toReal =
    ∏ i, let walk := fun ξ => rwPos R (s.left i h ω) ξ
         let ends := fun ξ => walk ξ (s.tm j i-2*h) = s.right i h ω
         (R.ν {ξ | ends ξ ∧ ∀ q ∈ F i,
           let t := phase s j i q
           (if t ≤ h then s.left i t ω else if s.tm j i-h ≤ t
            then s.right i (s.tm j i-t) ω else walk ξ (t-h)) = z i q}).toReal /
         (R.ν {ξ | ends ξ}).toReal := by
  subst h
  exact cylinder s hv R j ω F z

set_option maxHeartbeats 900000 in
theorem tv {d : ℕ} (hd : 3 ≤ d) (m : ℕ) :
    ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ {r : ℕ} (s : Scene d r), s.Valid → b ≤ s.β →
    s.h = delay d m s.β → ∀ (T : Finset (Lat d)), T.card = m →
    Function.Injective s.a → Function.Injective s.b → (∀ i, s.a i ∈ T ∧ s.b i ∈ T) →
    ∀ (R : RWData d) (F : J r → U d r → ℝ), (∀ j, Test (F j)) →
    |s.arg T F - ∑' j, s.w R j * ∫ ω, s.value R j (F j) ω ∂s.I.μ| ≤
      C * s.β^(-((r:ℝ)*((d:ℝ)/2))-saving d m) := by
  obtain ⟨C,b,hC,hb,h⟩ := Conjectures.EdgePublic.TothJointBridgesEndPieces d hd m
  refine ⟨2*C,b,by positivity,hb,?_⟩
  intro r s hv hβ hh T hT ha hb' hab R F hF
  have he (i) := (hab i).2
  have hfin := TothJBE.isFiniteMeasure_realMeasure s.I.μ (β:=s.β) s.I.π s.I.hπ_meas T s.a s.b he
  have hfin' := ref_finite hd s hv R
  rw [← actual_integral s hv T he hF,← ref_int hd s hv R hF,mul_assoc]
  refine GPathSigned.signed_tv _ _ (test_meas s hF) (fun _ => (hF _).2.1 _) ?_
  intro B hB
  rw [Measure.real,Measure.real,TothJBE.realMeasure_apply s.I.μ s.I.π s.I.hπ_meas T s.a s.b he B hB,
    ref,TothJBE.refMeasure_toReal s.I.μ (s.w R) (weight_nonneg s R)
      (weight_summable hd s hv R) (rho s R) (rho_prob s R) (rho_meas s R) B hB]
  exact h s.β hβ s.I.Ω s.I.μ s.I.bells s.I.hbells_mem s.I.hcount_meas s.I.hcount_law
    s.I.π s.I.hπ_meas s.I.hπ_path R.Ξ R.ν R.N R.hN0_meas R.hN_meas R.hN0 R.hN_mono
    R.hN_law r T s.a s.b hT ha hb' hab (rho s R) (rho_prob s R) (rho_meas s R)
    (cyl_delay s hv R hh) B hB

end GPath
end
