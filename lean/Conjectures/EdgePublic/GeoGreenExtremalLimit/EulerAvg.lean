import Conjectures.EdgePublic.GeoGreenExtremalLimit.Extrema

noncomputable section
namespace GLim
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n m : ℕ} {p : ℝ} {x : Fin n → Y}

abbrev Rot := E 2 ≃ₗᵢ[ℝ] E 2

lemma rot_c (T : Rot) : Continuous (sphereIsoEquiv T) :=
  (show Isometry (sphereIsoEquiv T) from Isometry.of_dist_eq (dist_iso T)).continuous

lemma comp_i {g : Y → ℝ} (hg : Continuous g) {u : Y → Y} (hu : Measurable u) :
    Integrable (fun y => g (u y)) μ := by
  obtain ⟨M,hM⟩ := bounded hg.norm
  exact Integrable.of_bound (hg.measurable.comp hu).aestronglyMeasurable M
    (.of_forall fun y => hM _)

/- A finite averaging argument suffices for choosing a source rotation.
   All convex averages of rotations retain the same modulus of continuity. -/
theorem rotate_choice {f : Y → ℝ} (hf : Continuous f) {u : Y → Y} (hu : Measurable u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ T : Rot, (∫ y, f (sphereIsoEquiv T (u y)) ∂μ) ≤ (∫ y, f y ∂μ) + ε := by
  classical
  let a := ∫ y, f y ∂μ
  by_contra! h
  obtain ⟨r,hr,hd⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf)
    (ε/2) (by positivity)
  obtain ⟨t,_,ht,hcov⟩ := finite_approx_of_totallyBounded
    (isCompact_univ (X := Y)).totallyBounded r hr
  let s := ht.toFinset
  have cover (y : Y) : ∃ z ∈ s, dist y z < r := by
    obtain ⟨z,hz,hy⟩ := mem_iUnion₂.mp (hcov (mem_univ y))
    exact ⟨z,ht.mem_toFinset.mpr hz,hy⟩
  let k : ℝ := s.card
  have hk : 0 < k := by
    obtain ⟨z,hz,_⟩ := cover north
    unfold k
    exact_mod_cast Finset.card_pos.mpr (show s.Nonempty from ⟨z,hz⟩)
  let V : Set ℝ := {b | ∃ g : Y → ℝ, Continuous g ∧ (∫ y, g y ∂μ) = a ∧
    (∀ y, g y ≤ b) ∧ (∀ y z, dist y z < r → g y ≤ g z + ε/2) ∧
    ∀ T : Rot, a + ε ≤ ∫ y, g (sphereIsoEquiv T (u y)) ∂μ}
  have hv : V.Nonempty := by
    obtain ⟨b,hb⟩ := bounded hf
    refine ⟨b,f,hf,rfl,hb,fun y z hyz => ?_,fun T => (h T).le⟩
    have hh := hd hyz
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).2]
  have hb {b} (h : b ∈ V) : a + ε ≤ b := by
    obtain ⟨g,hg,_,hl,_,hj⟩ := h
    let T := LinearIsometryEquiv.refl ℝ (E 2)
    refine (hj T).trans ?_
    simpa using (integral_mono (comp_i hg ((sphereIsoEquiv T).measurable.comp hu))
      (integrable_const b) (fun y => hl _))
  have hbb : BddBelow V := ⟨a+ε,fun _ => hb⟩
  obtain ⟨b,hb',hclose⟩ := exists_lt_of_csInf_lt hv
    (lt_add_of_pos_right (sInf V) (show 0 < ε/2/k by positivity))
  have hbig := hb hb'
  obtain ⟨g,hg,hga,hgb,hgr,hgu⟩ := hb'
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMinOn ⟨north,mem_univ _⟩ hg.continuousOn
  have hw' : g w ≤ a := by
    rw [← hga]
    simpa using (integral_mono (integrable_const (g w)) (ci hg) (fun y => hw (mem_univ y)))
  choose T hT using fun y => transitive y w
  let G := fun y => (∑ i ∈ s, g (sphereIsoEquiv (T i) y)) / k
  have hG (v : Y → Y) (hm : Measurable v) :
      (∫ y, G (v y) ∂μ) = (∑ i ∈ s, ∫ y, g (sphereIsoEquiv (T i) (v y)) ∂μ) / k := by
    unfold G
    rw [integral_div, integral_finsetSum _ (fun i _ =>
      comp_i (u := fun y => sphereIsoEquiv (T i) (v y)) hg ((sphereIsoEquiv (T i)).measurable.comp hm))]
  have hnew : b - ε/2/k ∈ V := by
    refine ⟨G,Continuous.div_const (continuous_finsetSum _ fun i _ =>
      hg.comp (rot_c (T i))) _,?_,?_,?_,?_⟩
    · change (∫ y, G (id y) ∂μ) = a
      rw [hG id measurable_id]
      have ee (i : Y) : (∫ y, g (sphereIsoEquiv (T i) (id y)) ∂μ) = a :=
        ((invariant (T i)).integral_comp' g).trans hga
      simp only [ee,Finset.sum_const,nsmul_eq_mul]
      exact mul_div_cancel_left₀ a hk.ne'
    · intro y
      obtain ⟨z,hz,hyz⟩ := cover y
      have hz' := hgr (sphereIsoEquiv (T z) y) (sphereIsoEquiv (T z) z)
        (by rw [dist_iso]; exact hyz)
      rw [hT] at hz'
      have hsum : (∑ i ∈ s, g (sphereIsoEquiv (T i) y)) + ε/2 ≤ ∑ _i ∈ s, b := by
        rw [← Finset.add_sum_erase _ _ hz,← Finset.add_sum_erase _ (fun _ => b) hz]
        linarith only [hz',hw',hbig,Finset.sum_le_sum (s := s.erase z)
          (fun i _ => hgb (sphereIsoEquiv (T i) y))]
      rw [Finset.sum_const,nsmul_eq_mul] at hsum
      unfold G
      rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hk,mul_comm b]
      exact hsum
    · intro y z hyz
      have hs := Finset.sum_le_sum (s := s) fun i _ => hgr (sphereIsoEquiv (T i) y)
        (sphereIsoEquiv (T i) z) (by rw [dist_iso]; exact hyz)
      rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul] at hs
      unfold G
      rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ hk,mul_comm (ε/2)]
      exact sub_le_iff_le_add'.mpr hs
    · intro R
      rw [hG (fun y => sphereIsoEquiv R (u y)) ((sphereIsoEquiv R).measurable.comp hu),le_div_iff₀ hk,mul_comm]
      change (s.card:ℝ)*(a+ε) ≤ _
      rw [← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ => hgu (R.trans (T i))
  linarith [csInf_le hbb hnew]

end GLim
end
