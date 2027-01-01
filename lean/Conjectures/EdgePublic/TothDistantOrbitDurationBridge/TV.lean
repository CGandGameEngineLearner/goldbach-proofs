import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.TVTransfer
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw

noncomputable section
open MeasureTheory TothPTL DistantTV
open scoped Classical
namespace DistantBridge

private lemma err_rev (d : ℕ) (β : ℝ) :
    (if d = 3 then β^(-(1:ℝ)/4) else
      if d = 4 then β⁻¹ * Real.log (2*β) else β^(1-(d:ℝ)/2)) = err d β := by
  simp only [err,div_eq_inv_mul]

set_option maxHeartbeats 850000 in
theorem tv {d : ℕ} (hd : 3 ≤ d) :
    ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →
    ∀ (I : InterchangeData d β) (R : RWData d) (x y : Lat d), x ≠ y →
    ∀ F : ℝ → W d → ℝ, Measurable (Function.uncurry F) → (∀ t p, |F t p| ≤ 1) →
      |realArg I x y F - refArg R β x y F| ≤ C*β^(-(d:ℝ)/2)*err d β ∧
      |realMass I x y - refArg R β x y (fun _ _ => 1)| ≤ C*β^(-(d:ℝ)/2)*err d β := by
  obtain ⟨C,b,hC,hb,h⟩ := Conjectures.EdgePublic.TothOpenBridgeCommonLaw d hd 2
  obtain ⟨_,b',_,_,hs⟩ := TothCapstone.ref_bridge_excess_le d hd 2
  refine ⟨2*C,max b b',by positivity,hb.trans_le (le_max_left _ _),?_⟩
  intro β hβ I R x y hxy F hm hf
  obtain ⟨hbβ,hbβ'⟩ := max_le_iff.mp hβ
  have hcard : ({x,y} : Finset (Lat d)).card ≤ 2 := by simp [hxy]
  have hsum : Summable (fun i => (R.ν (pin R β x y i)).toReal) :=
    (hs β hbβ' R.Ξ R.ν R.N R.hN_meas R.hN0 R.hN_mono R.hN_law {x,y} hcard x y).1
  have hX : IsFiniteMeasure (mix I.μ (event I x y) (Xrec I x)) := by
    constructor
    rw [actual_set I x y Set.univ MeasurableSet.univ]
    exact measure_lt_top _ _
  have hY := mix_finite R.ν (Yrec_meas R β x) hsum
  have htv (s : Set (Hist d)) (hm : MeasurableSet s) :
      |(mix I.μ (event I x y) (Xrec I x)).real s -
        (mix R.ν (pin R β x y) (Yrec R β x)).real s| ≤
        C*β^(-((d:ℝ)/2))*err d β := by
    rw [ref_set R β x y s hm,Measure.real,actual_set I x y s hm,← err_rev]
    exact (h β hbβ I.Ω I.μ I.bells I.hbells_mem I.hcount_meas I.hcount_law
      I.π I.hπ_meas I.hπ_path R.Ξ R.ν R.N R.hN0_meas R.hN_meas R.hN0
      R.hN_mono R.hN_law {x,y} hcard x (by simp) y (by simp) s hm).2 hxy rfl
  have hall (G : ℝ → W d → ℝ) (hmg : Measurable (Function.uncurry G))
      (hbg : ∀ t p, |G t p| ≤ 1) :
      |realArg I x y G - refArg R β x y G| ≤ 2*C*β^(-(d:ℝ)/2)*err d β := by
    rw [actual_eq I x y G hmg hbg,ref_eq R β x y G hmg hbg,
      neg_div,mul_assoc (2:ℝ) C, mul_assoc (2:ℝ)]
    exact signed_tv _ _ (test_meas _ _ _ hmg) (fun _ => hbg _ _) htv
  rw [← realArg_one I x y]
  exact ⟨hall F hm hf,hall (fun _ _ => 1) measurable_const (by simp)⟩

end DistantBridge
end
