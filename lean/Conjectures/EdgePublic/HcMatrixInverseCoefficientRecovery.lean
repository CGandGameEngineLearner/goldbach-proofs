import Mathlib
import Conjectures.EdgePublic.HcRationalOrbitPfaffianVolume
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Recover487

section
variable {E : Type} [NormedAddCommGroup E] [ProperSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]

omit [ProperSpace E] [SecondCountableTopology E] in
theorem ballShift (x : E) (t : ℝ) : ν (closedBall x t) = ν (closedBall 0 t) := by
  have h : closedBall x t = (fun y => y + -x) ⁻¹' closedBall 0 t := by
    ext y
    simp [mem_closedBall, dist_eq_norm, sub_eq_add_neg]
  exact (congrArg ν h).trans (measure_preimage_add_right ν _ _)

theorem tubeBound (e : OpenPartialHomeomorph E E) (K W : Set E)
    (hm : MeasurableSet K) (hw : MeasurableSet W) (hs : K ⊆ e.target)
    (t k : ℝ) (hball : ∀ y ∈ K, closedBall (e.symm y) t ⊆ W)
    (hd : ∀ x ∈ W, ∀ y ∈ K, dist x (e.symm y) ≤ t → dist y (e x) ≤ k*t) :
    ν (closedBall 0 t) * ν K ≤ ν (closedBall 0 (k*t)) * ν W := by
  classical
  let v : E → E := e.target.piecewise e.symm 0
  have hv : Measurable v :=
    e.continuousOn_symm.measurable_piecewise continuous_zero.continuousOn e.open_target.measurableSet
  have he (y : E) (hy : y ∈ K) : v y = e.symm y := by
    simp [v, hs hy]
  let G (y x : E) : ENNReal := (closedBall (v y) t).indicator 1 x
  have hg : Measurable (Function.uncurry G) := by
    have hf : MeasurableSet {z : E × E | dist z.2 (v z.1) ≤ t} :=
      measurableSet_le (measurable_snd.dist (hv.comp measurable_fst)) measurable_const
    exact measurable_one.indicator hf
  calc
    _ = ∫⁻ y in K, ν (closedBall 0 t) ∂ν := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in K, ∫⁻ x in W, G y x ∂ν ∂ν := by
      refine setLIntegral_mono' hm fun y hy => ?_
      unfold G
      rw [lintegral_indicator_one measurableSet_closedBall, Measure.restrict_apply' hw,
        he y hy, Set.inter_eq_self_of_subset_left (hball y hy), ballShift ν (e.symm y)]
    _ = ∫⁻ x in W, ∫⁻ y in K, G y x ∂ν ∂ν := lintegral_lintegral_swap hg.aemeasurable
    _ ≤ ∫⁻ _x in W, ν (closedBall 0 (k*t)) ∂ν := by
      refine setLIntegral_mono measurable_const fun x hx => ?_
      have hle : (∫⁻ y in K, G y x ∂ν) ≤ ∫⁻ y in K, (closedBall (e x) (k*t)).indicator 1 y ∂ν := by
        refine setLIntegral_mono' hm fun y hy => ?_
        unfold G
        rw [he y hy]
        by_cases h : x ∈ closedBall (e.symm y) t
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (mem_closedBall.mpr (hd x hx y hy h))]
          exact le_rfl
        · rw [Set.indicator_of_notMem h]; exact zero_le
      refine hle.trans ?_
      rw [lintegral_indicator_one measurableSet_closedBall, ← ballShift ν (e x)]
      exact Measure.restrict_apply_le _ _
    _ = _ := setLIntegral_const _ _

theorem localLipschitzVolume (e : OpenPartialHomeomorph E E) (c k : ℝ) (hc : 1 < c) (hk : 1 < k)
    (hr : ∀ r : ℝ, 0 < r → ∃ t : ℝ, 0 < t ∧ t < r ∧
      ν (closedBall 0 (k*t)) ≤ ENNReal.ofReal c * ν (closedBall 0 t))
    (U : Set E) (ho : IsOpen U) (hu : U ⊆ e.source)
    (hl : ∀ x ∈ U, ∀ y ∈ U, dist (e x) (e y) ≤ k * dist x y)
    (S : Set E) (hs : MeasurableSet S) (hsu : S ⊆ U) :
    ν (e '' S) ≤ ENNReal.ofReal c * ν S := by
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith : 0 < c)).ne'
  rw [(H42.imageMeas e hs (hsu.trans hu)).measure_eq_iSup_isCompact ν, mul_comm]
  refine iSup_le fun K => iSup_le fun hks => iSup_le fun hK => ?_
  rw [← ENNReal.div_le_iff hc' ENNReal.ofReal_ne_top, S.measure_eq_iInf_isOpen ν]
  refine le_iInf fun W => le_iInf fun hsw => le_iInf fun hw => ?_
  have hkt : K ⊆ e.target := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := hks hz
    exact e.map_source (hu (hsu hx))
  have hik : e.symm '' K ⊆ W ∩ U := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hks hy
    rw [e.left_inv (hu (hsu hx))]
    exact ⟨hsw hx,hsu hx⟩
  obtain ⟨r,rp,hth⟩ := (hK.image_of_continuousOn (e.continuousOn_symm.mono hkt)).exists_cthickening_subset_open (hw.inter ho) hik
  obtain ⟨t,tp,tr,hv⟩ := hr r rp
  have hh := tubeBound ν e K (W ∩ U) hK.measurableSet (hw.inter ho).measurableSet hkt t k
    (fun y hy x hx => hth (mem_cthickening_of_dist_le x (e.symm y) r _
      ⟨y,hy,rfl⟩ ((mem_closedBall.mp hx).trans tr.le))) (by
      intro x hx y hy hd
      have hg := hl x hx.2 (e.symm y) (hik ⟨y,hy,rfl⟩).2
      rw [e.right_inv (hkt hy),dist_comm] at hg
      exact hg.trans (mul_le_mul_of_nonneg_left hd (by linarith)))
  rw [ENNReal.div_le_iff hc' ENNReal.ofReal_ne_top]
  apply (ENNReal.mul_le_mul_iff_right (measure_closedBall_pos ν 0 tp).ne'
    measure_closedBall_lt_top.ne).mp
  exact hh.trans ((mul_le_mul' hv (measure_mono (inter_subset_left : W ∩ U ⊆ W))).trans (by
    rw [mul_comm (ENNReal.ofReal c),mul_assoc,mul_comm (ENNReal.ofReal c)]))

end
theorem tinyBalls {F E : Type} [NontriviallyNormedField F] [NormedAddCommGroup E]
    [NormedSpace F E] [FiniteDimensional F E] [ProperSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    (hl : ∀ (A : E ≃L[F] E) (S : Set E), MeasurableSet S →
      ν (A '' S) = ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖ * ν S)
    (c : ℝ) (hc : 1 < c) :
    ∃ k : ℝ, 1 < k ∧ ∀ r : ℝ, 0 < r → ∃ t : ℝ, 0 < t ∧ t < r ∧
      ν (Metric.closedBall 0 (k*t)) ≤ ENNReal.ofReal c * ν (Metric.closedBall 0 t) := by
  let D : Ioi (1:ℝ) → Set E := fun t => Metric.closedBall 0 t.val
  have hD : Monotone D := fun _ _ h => Metric.closedBall_subset_closedBall h
  have hI : (⋂ t, D t) = Metric.closedBall 0 1 := by
    ext x
    rw [Set.mem_iInter, Metric.mem_closedBall]
    exact ⟨fun h => le_of_forall_gt_imp_ge_of_dense
      (fun t ht => Metric.mem_closedBall.mp (h ⟨t, ht⟩)),
      fun h t => Metric.mem_closedBall.mpr (h.trans t.property.le)⟩
  have hlim : (⨅ t, ν (D t)) = ν (Metric.closedBall 0 1) := by
    rw [← hD.measure_iInter (fun _ => measurableSet_closedBall.nullMeasurableSet)
      (show ∃ t, ν (D t) ≠ ⊤ from
        ⟨⟨2, by norm_num⟩, measure_closedBall_lt_top.ne⟩), hI]
  have hlt : (⨅ t, ν (D t)) < ENNReal.ofReal c * ν (Metric.closedBall 0 1) := by
    rw [hlim]
    simpa only [one_mul] using ENNReal.mul_lt_mul_left
      (Metric.measure_closedBall_pos ν (0:E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne (ENNReal.one_lt_ofReal.mpr hc)
  obtain ⟨k,hk⟩ := iInf_lt_iff.mp hlt
  refine ⟨k.val, k.property, ?_⟩
  intro r hr
  obtain ⟨a,ha,har⟩ := NormedField.exists_norm_lt F hr
  have ha0 := norm_pos_iff.mp ha
  let A : E ≃L[F] E := ContinuousLinearEquiv.equivOfInverse
    (a • ContinuousLinearMap.id F E) (a⁻¹ • ContinuousLinearMap.id F E)
    (fun x => inv_smul_smul₀ ha0 x) (fun x => smul_inv_smul₀ ha0 x)
  have hscale (s : ℝ) : ν (Metric.closedBall 0 (s * ‖a‖)) =
      ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖ * ν (Metric.closedBall 0 s) := by
    rw [← hl A _ measurableSet_closedBall]
    change _ = ν ((fun x => a • x) '' Metric.closedBall (0:E) s)
    rw [Set.image_smul, smul_closedBall' ha0, smul_zero, mul_comm s]
  refine ⟨‖a‖, ha, har, ?_⟩
  have h1 := hscale 1
  rw [one_mul] at h1
  rw [hscale, h1, mul_left_comm (ENNReal.ofReal c)]
  exact mul_le_mul_right hk.le _
section
variable {F E : Type} [NontriviallyNormedField F] [NormedAddCommGroup E]
    [NormedSpace F E] [FiniteDimensional F E] [ProperSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    (hl : ∀ (A : E ≃L[F] E) (S : Set E), MeasurableSet S →
      ν (A '' S) = ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖ * ν S)
include hl

theorem upperScale (e : OpenPartialHomeomorph E E) (x : E) (hx : x ∈ e.source)
    (A : E ≃L[F] E) (ha : HasStrictFDerivAt e A.toContinuousLinearMap x)
    (c : ℝ) (hc : 1 < c) :
    ∃ U : Set E, U ∈ 𝓝 x ∧ U ⊆ e.source ∧
      ∀ S : Set E, MeasurableSet S → S ⊆ U →
        ν (e '' S) ≤ ENNReal.ofReal (c * ‖LinearMap.det A.toLinearMap‖) * ν S := by
  obtain ⟨k,hk,hbr⟩ := tinyBalls ν hl c hc
  let g := e.trans A.symm.toHomeomorph.toOpenPartialHomeomorph
  have hg : HasStrictFDerivAt g (ContinuousLinearMap.id F E) x := by
    have hd := A.symm.hasStrictFDerivAt.comp x ha
    have he : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
        ContinuousLinearMap.id F E := by
      ext z
      exact A.symm_apply_apply z
    rw [he] at hd
    exact hd
  let δ : NNReal := ⟨k-1,by linarith⟩
  have hd : 0 < δ := show (0:ℝ) < k-1 by linarith
  obtain ⟨V,hV,hv⟩ := hg.approximates_deriv_on_nhds (Or.inr hd)
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (e.open_source.mem_nhds hx))
  let U := ball x r
  have ho : IsOpen U := isOpen_ball
  have hxU : x ∈ U := mem_ball_self hr
  have hU : U ⊆ g.source := fun z hz => ⟨(ht hz).2,trivial⟩
  have hLip (y) (hy : y ∈ U) (z) (hz : z ∈ U) : dist (g y) (g z) ≤ k * dist y z := by
    have hh : ‖g y - g z - (y-z)‖ ≤ (k-1)*‖y-z‖ :=
      hv y (ht hy).1 z (ht hz).1
    rw [dist_eq_norm, dist_eq_norm]
    exact (norm_le_norm_sub_add (g y - g z) (y-z)).trans (by linarith)
  refine ⟨U,ho.mem_nhds hxU,fun _ h => (ht h).2, fun S hs hsu => ?_⟩
  have hij : A '' (g '' S) = e '' S := by
    rw [Set.image_image]
    exact congrArg (fun f : E → E => f '' S) (funext fun _ => A.apply_symm_apply _)
  rw [← hij, hl A _ (H42.imageMeas g hs (hsu.trans hU)),
    ENNReal.ofReal_mul (by linarith : 0 ≤ c), mul_comm (ENNReal.ofReal c), mul_assoc]
  exact mul_le_mul_right (localLipschitzVolume ν g c k hc hk hbr U ho hU hLip S hs hsu) _

end
theorem weightUpper {E : Type} [NormedAddCommGroup E] [ProperSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph E E) (f h : E → ℝ)
    (hf : ContinuousOn f e.source) (hh : ContinuousOn h e.target)
    (hd : ∀ x ∈ e.source, ∃ d : ℝ, 0 < d ∧ f x = d * h (e x) ∧
      ∀ c : ℝ, 1 < c → ∃ U : Set E, U ∈ 𝓝 x ∧ U ⊆ e.source ∧
        ∀ S : Set E, MeasurableSet S → S ⊆ U → ν (e '' S) ≤ ENNReal.ofReal (c*d) * ν S) :
    ∀ (x : E), x ∈ e.source → ∀ ε : ℝ, 0 < ε →
      ∃ U : Set E, U ∈ 𝓝 x ∧ U ⊆ e.source ∧
        ∀ S : Set E, MeasurableSet S → S ⊆ U →
          (∫⁻ y in e '' S, ENNReal.ofReal (h y) ∂ν) ≤
           (∫⁻ z in S, ENNReal.ofReal (f z) ∂ν) + ENNReal.ofReal ε * ν S := by
  intro x hx ε hε
  obtain ⟨d, hd0, hdx, hscale⟩ := hd x hx
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, (1+t) * d * (h (e x) + t) < f x - t + ε := by
    refine ContinuousAt.eventually_lt
      (f := fun t : ℝ => (1+t) * d * (h (e x) + t))
      (g := fun t : ℝ => f x - t + ε) (by fun_prop) (by fun_prop) ?_
    simp [hdx, hε]
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hsmall⟩ := (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨U, hU, hsource, hvol⟩ := hscale (1+t) (by linarith)
  have hf' : ContinuousAt f x := hf.continuousAt (e.open_source.mem_nhds hx)
  have hh' : ContinuousAt (h ∘ e) x :=
    (hh.continuousAt (e.open_target.mem_nhds (e.map_source hx))).comp (e.continuousAt hx)
  have hl : ∀ᶠ y in 𝓝 x, f x - t < f y := hf'.tendsto.eventually_const_lt (by linarith)
  have hr : ∀ᶠ y in 𝓝 x, h (e y) < h (e x) + t :=
    hh'.tendsto.eventually_lt_const (show (h ∘ e) x < h (e x) + t from lt_add_of_pos_right _ ht)
  refine ⟨U ∩ {y | f x - t < f y ∧ h (e y) < h (e x) + t}, inter_mem hU (hl.and hr),
    inter_subset_left.trans hsource, ?_⟩
  intro S hS hsub
  have hlow : ENNReal.ofReal (f x - t) * ν S ≤ (∫⁻ z in S, ENNReal.ofReal (f z) ∂ν) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hS (fun z hz => ENNReal.ofReal_le_ofReal (hsub hz).2.1.le)
  have ht' : 0 ≤ (1+t)*d := by positivity
  calc
    _ ≤ ∫⁻ _ in e '' S, ENNReal.ofReal (h (e x) + t) ∂ν := by
      refine setLIntegral_mono measurable_const ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hsub hy).2.2.le
    _ = ENNReal.ofReal (h (e x)+t) * ν (e '' S) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (h (e x)+t) * (ENNReal.ofReal ((1+t)*d) * ν S) :=
      mul_le_mul_right (hvol S hS (hsub.trans inter_subset_left)) _
    _ = ENNReal.ofReal ((1+t)*d*(h (e x)+t)) * ν S := by
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (h (e x)+t)), ENNReal.ofReal_mul ht']
    _ ≤ (ENNReal.ofReal (f x-t) + ENNReal.ofReal ε) * ν S :=
      mul_le_mul_left ((ENNReal.ofReal_le_ofReal hsmall.le).trans ENNReal.ofReal_add_le) _
    _ ≤ _ := by rw [add_mul]; exact add_le_add_left hlow _
theorem glueUpper {E : Type} [NormedAddCommGroup E] [ProperSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph E E) (f h : E → ℝ)
    (hlocal : ∀ (x : E), x ∈ e.source → ∀ ε : ℝ, 0 < ε →
      ∃ U : Set E, U ∈ 𝓝 x ∧ U ⊆ e.source ∧
        ∀ S : Set E, MeasurableSet S → S ⊆ U →
          (∫⁻ y in e '' S, ENNReal.ofReal (h y) ∂ν) ≤
           (∫⁻ z in S, ENNReal.ofReal (f z) ∂ν) + ENNReal.ofReal ε * ν S)
    (S : Set E) (hs : MeasurableSet S) (hsub : S ⊆ e.source) :
    (∫⁻ y in e '' S, ENNReal.ofReal (h y) ∂ν) ≤ ∫⁻ z in S, ENNReal.ofReal (f z) ∂ν := by
  classical
  have hcov (R : Set E) (A : ℕ → Set E) (ε : ENNReal)
      (hA : ∀ n, MeasurableSet (A n)) (hU : ⋃ n, A n = R)
      (hb : ∀ n, ∀ D : Set E, MeasurableSet D → D ⊆ A n →
          (∫⁻ y in e '' D, ENNReal.ofReal (h y) ∂ν) ≤
          (∫⁻ z in D, ENNReal.ofReal (f z) ∂ν) + ε * ν D) :
      (∫⁻ y in e '' R, ENNReal.ofReal (h y) ∂ν) ≤
        (∫⁻ z in R, ENNReal.ofReal (f z) ∂ν) + ε * ν R := by
    have hd := disjoint_disjointed A
    have hm := MeasurableSet.disjointed hA
    have he : (⋃ n, disjointed A n) = R := iUnion_disjointed.trans hU
    rw [← he, image_iUnion, lintegral_iUnion hm hd, measure_iUnion hd hm,
      ← ENNReal.tsum_mul_left, ← tsum_add]
    exact (lintegral_iUnion_le _ _).trans (tsum_le_tsum fun n =>
      hb n _ (hm n) (disjointed_subset A n))
  have hfin (R : Set E) (hm : MeasurableSet R) (hr : R ⊆ e.source) (hf : ν R ≠ ⊤) :
      (∫⁻ y in e '' R, ENNReal.ofReal (h y) ∂ν) ≤
        ∫⁻ z in R, ENNReal.ofReal (f z) ∂ν := by
    rcases R.eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    have hε : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * ν R) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds ENNReal.continuous_ofReal.continuousAt
      simpa using ENNReal.Tendsto.mul_const (b := ν R) h0 (Or.inr hf)
    let M := ∫⁻ z in R, ENNReal.ofReal (f z) ∂ν
    have hl : Tendsto (fun ε : ℝ => M + ENNReal.ofReal ε * ν R) (𝓝[>] 0) (𝓝 M) := by
      simpa using (tendsto_const_nhds (x := M)).add hε
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with ε hε'
    choose! U hU _ hcomp using fun y (hy : y ∈ R) => hlocal y (hr hy) ε hε'
    have hnb (y) (hy : y ∈ R) : interior (U y) ∈ 𝓝[R] y :=
      mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds
        (mem_interior_iff_mem_nhds.mpr (hU y hy)))
    obtain ⟨t,htr,ht,htc⟩ := TopologicalSpace.countable_cover_nhdsWithin hnb
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (htc hx)
    obtain ⟨u,hu⟩ := ht.exists_eq_range ⟨y,hy⟩
    let A := fun n : ℕ => R ∩ interior (U (u n))
    have he : ⋃ n, A n = R := by
      refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
      intro z hz
      obtain ⟨v,hv,hz'⟩ := mem_iUnion₂.mp (htc hz)
      rw [hu] at hv
      obtain ⟨n,rfl⟩ := hv
      exact mem_iUnion.mpr ⟨n,hz,hz'⟩
    refine hcov R A (ENNReal.ofReal ε) (fun _ => hm.inter isOpen_interior.measurableSet)
      he (fun n D hD hDA => ?_)
    have hmem : u n ∈ t := by rw [hu]; exact mem_range_self _
    exact hcomp (u n) (htr hmem) D hD (hDA.trans (inter_subset_right.trans interior_subset))
  have hmain := hcov S (fun n => S ∩ closedBall 0 (n:ℝ)) 0
    (fun _ => hs.inter isClosed_closedBall.measurableSet)
    (iUnion_inter_closedBall_nat S 0) (fun n D hD hd => by
      rw [zero_mul, add_zero]
      exact hfin D hD ((hd.trans inter_subset_left).trans hsub)
        ((measure_mono (hd.trans inter_subset_right)).trans_lt
          (isCompact_closedBall (0 : E) (n:ℝ)).measure_lt_top).ne)
  simpa using hmain
theorem revStrict {F E : Type} [NontriviallyNormedField F] [NormedAddCommGroup E]
    [NormedSpace F E] [FiniteDimensional F E] (e : OpenPartialHomeomorph E E) (f h : E → ℝ)
    (hd : ∀ x ∈ e.source, ∃ A : E ≃L[F] E, HasStrictFDerivAt e A.toContinuousLinearMap x ∧
        f x = ‖LinearMap.det A.toLinearMap‖ * h (e x)) :
    ∀ y ∈ e.symm.source, ∃ A : E ≃L[F] E, HasStrictFDerivAt e.symm A.toContinuousLinearMap y ∧
        h y = ‖LinearMap.det A.toLinearMap‖ * f (e.symm y) := by
  intro y hy
  obtain ⟨A,hA,hx⟩ := hd (e.symm y) (e.map_target hy)
  refine ⟨A.symm, e.hasStrictFDerivAt_symm (f' := A) hy hA, ?_⟩
  have hdet : LinearMap.det A.symm.toLinearMap * LinearMap.det A.toLinearMap = 1 :=
    A.toLinearEquiv.det_symm_mul_det
  rw [hx, e.right_inv hy, ← mul_assoc, ← norm_mul, hdet, norm_one, one_mul]
def Change (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
    [ProperSpace F] [SecondCountableTopology F] (d : ℕ) : Prop :=
    let V := Fin d → F
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    ∀ (ν:Measure V) [ν.IsAddHaarMeasure],
      (∀ (A:V ≃L[F] V) (S:Set V), MeasurableSet S →
        ν (A '' S)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*ν S) →
      ∀ (e : OpenPartialHomeomorph V V) (f h : V → ℝ),
      ContinuousOn f e.source → ContinuousOn h e.target →
      (∀ x ∈ e.source, ∃ A:V ≃L[F] V, HasStrictFDerivAt e A.toContinuousLinearMap x ∧
        f x = ‖LinearMap.det A.toLinearMap‖ * h (e x)) →
      ∀ S : Set V, MeasurableSet S → S ⊆ e.source →
      (∫⁻ x in S, ENNReal.ofReal (f x) ∂ν) = ∫⁻ x in e '' S, ENNReal.ofReal (h x) ∂ν

theorem fullChange (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
    [ProperSpace F] [SecondCountableTopology F] (d : ℕ) : Change F d := by
  unfold Change
  intro V
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  intro ν _ hl
  have le (e : OpenPartialHomeomorph V V) (f h : V → ℝ) (hf : ContinuousOn f e.source)
      (hh : ContinuousOn h e.target)
      (hd : ∀ x ∈ e.source, ∃ A : V ≃L[F] V, HasStrictFDerivAt e A.toContinuousLinearMap x ∧
        f x = ‖LinearMap.det A.toLinearMap‖ * h (e x)) :
      ∀ S : Set V, MeasurableSet S → S ⊆ e.source →
        (∫⁻ y in e '' S, ENNReal.ofReal (h y) ∂ν) ≤ ∫⁻ z in S, ENNReal.ofReal (f z) ∂ν := by
    apply glueUpper ν e f h
    apply weightUpper ν e f h hf hh
    intro x hx
    obtain ⟨A,ha,he⟩ := hd x hx
    exact ⟨_,norm_pos_iff.mpr A.toLinearEquiv.isUnit_det'.ne_zero,he,upperScale ν hl e x hx A ha⟩
  intro e f h hf hh hd S hs hS
  refine le_antisymm ?_ (le e f h hf hh hd S hs hS)
  have hh' := le e.symm h f hh hf (revStrict e f h hd) (e '' S)
    (H42.imageMeas e hs hS) (Set.image_subset_iff.mpr fun _ hx => e.map_source (hS hx))
  have he : e.symm '' (e '' S) = S := by
    rw [Set.image_image]
    exact (Set.image_congr (show Set.EqOn (fun x => e.symm (e x)) id S from
      fun x hx => e.left_inv (hS hx))).trans (Set.image_id _)
  rwa [he] at hh'

open scoped Classical
theorem chartPfScale {F : Type} [Field F] {m : ℕ} (u : F)
    (A : Matrix (H42.IX m) (H42.IX m) F) :
    H42.pf (u • A) = u ^ m * H42.pf A := by
  unfold H42.pf
  rw [mul_left_comm (u^m)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [H42.term, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem chartPfCongr {F : Type} [NontriviallyNormedField F] [CompleteSpace F]
    [ProperSpace F] [SecondCountableTopology F] {m : ℕ}
    (A : Matrix (H42.IX m) (H42.IX m) F) (hd : ∀ i, A i i = 0)
    (hs : ∀ i j, A i j = -A j i) (Q : Matrix (H42.IX m) (H42.IX m) F) :
    H42.pf (Q.transpose * A * Q) = Q.det * H42.pf A := by
  by_cases h : IsUltrametricDist F
  · exact ((Conjectures.EdgePublic.HcRationalOrbitPfaffianVolume F m).2.1 A hd hs).2 Q
  · exact (H42.pfAll A hd hs).2 Q

theorem chartPreimage {E O : Type} [TopologicalSpace E] [TopologicalSpace O]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace O] [BorelSpace O]
    (c : OpenPartialHomeomorph E O) {B : Set O} (hB : MeasurableSet B) (hc : B ⊆ c.target) :
    MeasurableSet (c.symm '' B) := by
  rw [c.symm_image_eq_source_inter_preimage hc, ← Subtype.image_preimage_coe]
  apply (MeasurableEmbedding.subtype_coe c.open_source.measurableSet).measurableSet_image'
  exact (continuousOn_iff_continuous_domRestrict.mp c.continuousOn).measurable hB

theorem chartNormEq {F : Type} [NontriviallyNormedField F] [CompleteSpace F]
    [ProperSpace F] [SecondCountableTopology F] {m : ℕ}
    {u : F} (hu : u ≠ 0)
    (J H Q : Matrix (H42.IX m) (H42.IX m) F)
    (hd : ∀ i, H i i = 0) (hs : ∀ i j, H i j = -H j i)
    (hQ : Q.transpose * H * Q = u • J) :
    ‖H42.pf J‖ = ‖Q.det‖ * (‖u‖ ^ (-(m:ℤ)) * ‖H42.pf H‖) := by
  have h := chartPfCongr H hd hs Q
  rw [hQ, chartPfScale] at h
  have h' := congrArg norm h
  rw [norm_mul, norm_pow, norm_mul] at h'
  rw [zpow_neg, zpow_natCast, mul_left_comm, ← h',
      inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))]


theorem t5 : ∀ (F O P I K:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [ProperSpace F] [SecondCountableTopology F]
 [TopologicalSpace O] [T2Space O] [SecondCountableTopology O]
 [MeasurableSpace O] [BorelSpace O]
 [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
 [MeasurableSpace P] [BorelSpace P] (m:ℕ),
 Change F (m+m) →
 let V:=Fin (m+m) → F
 letI : MeasurableSpace V:=borel V
 letI : BorelSpace V:=⟨rfl⟩
 let pair:=fun (σ:Equiv.Perm (Fin (m+m))) (i:Fin m) =>
   (σ (Fin.castAdd m i),σ (Fin.natAdd m i))
 let mm:=Finset.univ.filter (fun σ:Equiv.Perm (Fin (m+m)) =>
   (∀ i,(pair σ i).1<(pair σ i).2) ∧ StrictMono (fun i => (pair σ i).1))
 let pf:=fun A:Matrix (Fin (m+m)) (Fin (m+m)) F =>
   (-1:F)^(m*(m-1)/2)*∑ σ∈mm,(((Equiv.Perm.sign σ:ℤˣ):ℤ):F)*
     ∏ i,A (pair σ i).1 (pair σ i).2
 ∀ (u:F) (c:I → OpenPartialHomeomorph V O)
 (d:K → OpenPartialHomeomorph V P) (s:O ≃ₜ P)
 (J:I → V → Matrix (Fin (m+m)) (Fin (m+m)) F)
 (H:K → V → Matrix (Fin (m+m)) (Fin (m+m)) F)
 (ν:MeasureTheory.Measure V) [ν.IsAddHaarMeasure]
 (μO:MeasureTheory.Measure O) (μP:MeasureTheory.Measure P),
 u≠0 → (∀ z:O,∃ i,z∈(c i).target) → (∀ z:P,∃ j,z∈(d j).target) →
 (∀ i a b,ContinuousOn (fun x => J i x a b) (c i).source) →
 (∀ j a b,ContinuousOn (fun x => H j x a b) (d j).source) →
 (∀ i x,x∈(c i).source → (∀ a,J i x a a=0) ∧
   (∀ a b,J i x a b= -J i x b a) ∧ Matrix.det (J i x)≠0) →
 (∀ j x,x∈(d j).source → (∀ a,H j x a a=0) ∧
   (∀ a b,H j x a b= -H j x b a) ∧ Matrix.det (H j x)≠0) →
 (∀ (A:V ≃L[F] V) (B:Set V),MeasurableSet B →
   ν (A '' B)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*ν B) →
 (∀ i B,MeasurableSet B → B⊆(c i).source →
   μO (c i '' B)=∫⁻ x in B,ENNReal.ofReal ‖pf (J i x)‖ ∂ν) →
 (∀ j B,MeasurableSet B → B⊆(d j).source →
   μP (d j '' B)=∫⁻ x in B,ENNReal.ofReal ‖pf (H j x)‖ ∂ν) →
 (∀ i j x,x∈(c i).source → s (c i x)∈(d j).target →
   ∃ A:V ≃L[F] V,
     HasStrictFDerivAt ((d j).symm ∘ s ∘ c i) A.toContinuousLinearMap x ∧
     (LinearMap.toMatrix' A.toLinearMap).transpose*
       H j ((d j).symm (s (c i x)))*(LinearMap.toMatrix' A.toLinearMap)=u • J i x) →
 MeasureTheory.Measure.map s μO=ENNReal.ofReal (‖u‖^(-(m:ℤ))) • μP := by
  classical
  intro F O P I K _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hchange V
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro pair mm pf u c d s J H ν _ μO μP hu hc hd hJ hH _ hsk hl hO hP hder
  let r := ‖u‖ ^ (-(m:ℤ))
  have hr : 0 ≤ r := by unfold r; positivity
  have hcJ (i : I) : ContinuousOn (fun x => ‖H42.pf (J i x)‖) (c i).source :=
    (H42.pfCont V (J i) _ (hJ i)).norm
  have hdH (j : K) : ContinuousOn (fun y => r * ‖H42.pf (H j y)‖) (d j).source :=
    continuousOn_const.mul (H42.pfCont V (H j) _ (hH j)).norm
  apply Measure.ext
  intro D hD
  rw [Measure.map_apply s.measurable hD, ← s.image_symm]
  refine HC25.glueMeas (ENNReal.ofReal r • μP) μO s.symm.toOpenPartialHomeomorph univ
    (fun _ _ => trivial) ?_ D hD (subset_univ _)
  intro y _
  obtain ⟨i, hi⟩ := hc (s.symm y)
  obtain ⟨j, hj⟩ := hd y
  refine ⟨s.symm ⁻¹' (c i).target ∩ (d j).target,
    ((c i).open_target.preimage s.symm.continuous).inter (d j).open_target, ⟨hi,hj⟩,
    subset_univ _, ?_⟩
  intro B hB hsub
  have hci : s.symm '' B ⊆ (c i).target := image_subset_iff.mpr (hsub.trans inter_subset_left)
  have hdj : B ⊆ (d j).target := hsub.trans inter_subset_right
  let S := (c i).symm '' (s.symm '' B)
  have hS : MeasurableSet S := chartPreimage _ (by
    rw [s.image_symm]
    exact hB.preimage s.measurable) hci
  have hsource : S ⊆ (c i).source := ((c i).mapsTo_symm.mono_left hci).image_subset
  have hback : c i '' S = s.symm '' B := (c i).image_symm_image_of_subset_target hci
  have hto : s '' (c i '' S) = B := by rw [hback, s.image_symm, s.image_preimage]
  let e := ((c i).trans s.toOpenPartialHomeomorph).trans (d j).symm
  have he : S ⊆ e.source := by
    intro x hx
    refine ⟨⟨hsource hx, trivial⟩, hdj ?_⟩
    rw [← hto]
    exact ⟨_, ⟨_, hx, rfl⟩, rfl⟩
  have hec : e.source ⊆ (c i).source := fun _ hx => hx.1.1
  have hed : e.target ⊆ (d j).source := fun _ hx => hx.1
  have heq : e '' S = (d j).symm '' B := by
    conv_rhs => rw [← hto, Set.image_image, Set.image_image]
    rfl
  have hback' : d j '' (e '' S) = B := by
    rw [heq]
    exact (d j).image_symm_image_of_subset_target hdj
  have hch : (∫⁻ x in S, ENNReal.ofReal ‖H42.pf (J i x)‖ ∂ν) =
      ∫⁻ x in e '' S, ENNReal.ofReal (r * ‖H42.pf (H j x)‖) ∂ν := by
    refine hchange ν hl e _ _ ((hcJ i).mono hec) ((hdH j).mono hed) ?_ S hS he
    intro x hx
    obtain ⟨A, ha, hcon⟩ := hder i j x (hec hx) hx.2
    refine ⟨A, ha, ?_⟩
    obtain ⟨hd0, hsk0, _⟩ := hsk j (e x) (hed (e.map_source hx))
    have h := chartNormEq hu (J i x) (H j (e x)) (LinearMap.toMatrix' A.toLinearMap) hd0 hsk0 hcon
    rwa [LinearMap.det_toMatrix'] at h
  have h1 := hO i S hS hsource
  have h2 := hP j (e '' S) (H42.imageMeas e hS he) ((e.mapsTo.mono_left he).image_subset.trans hed)
  rw [hback] at h1
  rw [hback'] at h2
  change μO (s.symm '' B) = (ENNReal.ofReal r • μP) B
  rw [h1, smul_apply, h2]
  change (∫⁻ x in S, ENNReal.ofReal ‖H42.pf (J i x)‖ ∂ν) =
    ENNReal.ofReal r * ∫⁻ x in e '' S, ENNReal.ofReal ‖H42.pf (H j x)‖ ∂ν
  rw [hch]
  simp only [ENNReal.ofReal_mul hr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem t1 : (∀ (V:Type) [AddCommGroup V] [Module ℂ V]
 (R:Submodule ℂ V) [FiniteDimensional ℂ R] (S:V →ₗ[ℂ] V),
 R.map S≤R →
 (∀ j:ℕ,(R.map (S^(j+1)))≤R.map (S^j)) ∧
 (∀ j:ℕ,R.map (S^(j+1))=R.map (S^j) →
   ∀ k:ℕ,R.map (S^(j+k))=R.map (S^j)) ∧
 ∀ j:ℕ,Module.finrank ℂ R≤j →
   R.map (S^j)=R.map (S^Module.finrank ℂ R)) := by
  intro V _ _ R _ S hS
  let A := fun j : ℕ => R.map (S ^ j)
  have hstep (j) : A (j+1) = (A j).map S := by
    unfold A
    rw [pow_succ', ← Submodule.map_comp]
    rfl
  have hdec (j : ℕ) : A (j+1) ≤ A j := by
    unfold A
    rw [pow_succ]
    change R.map ((S^j).comp S) ≤ R.map (S^j)
    rw [Submodule.map_comp]
    exact Submodule.map_mono hS
  have hstay (j) (hj : A (j+1) = A j) (k : ℕ) : A (j+k) = A j := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc, hstep, ih, ← hstep, hj]
  refine ⟨hdec, hstay, ?_⟩
  let d := Module.finrank ℂ R
  have hex : ∃ k ≤ d, A (k+1) = A k := by
    by_contra! h
    have hdrop (n : ℕ) (hn : n ≤ d+1) : Module.finrank ℂ (A n) + n ≤ d := by
      induction n with
      | zero =>
        have hzero : A 0 = R := by
          unfold A
          rw [pow_zero]
          exact Submodule.map_id R
        rw [hzero, add_zero]
      | succ n ih =>
        have hlt := Submodule.finrank_lt_finrank_of_lt ((hdec n).lt_of_ne (h n (by omega)))
        have := ih (by omega)
        omega
    have := hdrop (d+1) le_rfl
    omega
  obtain ⟨k,hk,hke⟩ := hex
  intro j hj
  change d ≤ j at hj
  change A j = A d
  exact (show A j = A k by simpa [Nat.add_sub_of_le (hk.trans hj)] using hstay k hke (j-k)).trans
    (show A d = A k by simpa [Nat.add_sub_of_le hk] using hstay k hke (d-k)).symm

theorem t2 : (∀ (A B V:Type) [AddCommGroup A] [Module ℂ A]
 [AddCommGroup B] [Module ℂ B] [AddCommGroup V] [Module ℂ V]
 (P:Submodule ℂ A) (ft:A →ₗ[ℂ] B) (res:B →ₗ[ℂ] V)
 (δ:A →ₗ[ℂ] A) (S:V →ₗ[ℂ] V),
 let R:Submodule ℂ V:=(P.map ft).map res
 ∀ [FiniteDimensional ℂ R],R.map S≤R →
 (∀ a,res (ft (δ a))=S (res (ft a))) →
 (∀ j:ℕ,((P.map (δ^j)).map ft).map res=R.map (S^j)) ∧
 ∀ j:ℕ,Module.finrank ℂ R≤j →
   ((P.map (δ^j)).map ft).map res=R.map (S^Module.finrank ℂ R)) := by
  intro A B V _ _ _ _ _ _ P ft res δ S R hR hS he
  have hf (j : ℕ) (a : A) : res (ft ((δ^j) a)) = (S^j) (res (ft a)) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, he, ih]
  have heq (j : ℕ) : ((P.map (δ^j)).map ft).map res = R.map (S^j) := by
    unfold R
    rw [← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext a
    exact hf j a
  exact ⟨heq, fun j hj => (heq j).trans ((t1 V R S hS).2.2 j hj)⟩

theorem t3 : (∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (π:F) (C U:Set E) (k d:ℕ),
 (fun X:E => π • X) '' C⊆C →
 (fun X:E => π^k • X) '' C⊆U →
 (fun X:E => π^(k+d) • X) '' C⊆U) := by
  intro F E _ _ _ π C U k d hC hU
  have hmem (x) (hx : x ∈ C) (n : ℕ) : π^n • x ∈ C := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact hC ⟨_, ih, rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  change π^(k+d) • x ∈ U
  rw [pow_add, mul_smul]
  exact hU ⟨_, hmem x hx d, rfl⟩

theorem t4 : (∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F)
 (ω:E → E →ₗ[F] E →ₗ[F] F),
 (∀ Z A C,ω Z (br A Z) (br C Z)=B Z (br A C)) →
 ∀ (u:F) (Z A C:E),
 ω (u • Z) (u • br A Z) (u • br C Z)=u*ω Z (br A Z) (br C Z)) := by
  intro F E _ _ _ br B ω he u Z A C
  rw [← map_smul (br A), ← map_smul (br C), he, he, map_smul]
  rfl

theorem t6 : (∀ (I:Type) [Fintype I] (σ:Equiv.Perm I),
 ∃ b:ℕ,0<b ∧ ∀ i,(σ^b) i=i) := by
  intro I _ σ
  exact ⟨orderOf σ, orderOf_pos σ, fun i => by rw [pow_orderOf_eq_one]; rfl⟩

theorem t7 : (∀ (F:Type) [NontriviallyNormedField F] (n:ℕ),
 let E:=Fin n → F
 letI : MeasurableSpace E:=borel E
 letI : BorelSpace E:=⟨rfl⟩
 ∀ (a:F) (j:ℕ) (ν μ:MeasureTheory.Measure E) [ν.IsAddHaarMeasure]
 (B:E →ₗ[F] E →ₗ[F] F) (ψ:F → ℂ)
 (T:Submodule ℂ (LocallyConstant E ℂ)) (ft δ:T ≃ₗ[ℂ] T),
 a≠0 →
 (∀ f,f∈T ↔ HasCompactSupport (f:E → ℂ)) →
 (∀ f x,(δ f).val x=f.val (a • x)) →
 (∀ f x,(ft f).val x=∫ y,f.val y*ψ (B x y) ∂ν) →
 (∀ h:E → ℂ,MeasureTheory.Integrable h ν →
   (∫ x,h (a • x) ∂ν)=(‖a‖^(-(n:ℤ)):ℂ)*(∫ x,h x ∂ν)) →
 (∀ f,MeasureTheory.Integrable (fun x => (ft f).val x) μ) →
 (∀ (f:T) (x:E),MeasureTheory.Integrable (fun y => f.val y*ψ (B x y)) ν) →
 MeasureTheory.Measure.map (fun x:E => a • x) μ=
   ENNReal.ofReal (‖a‖^(-(j:ℤ))) • μ →
 ∀ f,(‖a‖^(-(n:ℤ)):ℂ)*(∫ x,(ft (δ.symm f)).val x ∂μ)=
   (‖a‖^(-(j:ℤ)):ℂ)*(∫ x,(ft f).val x ∂μ)) := by
  intro F _ n E a j ν μ _ B ψ T ft δ ha _ hδ hft hν hi hf hμ f
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hδ' (y : E) : (δ.symm f).val (a • y) = f.val y := by
    rw [← hδ, LinearEquiv.apply_symm_apply]
  have hsc (x : E) : (‖a‖^(-(n:ℤ)):ℂ) * (ft (δ.symm f)).val x =
      (ft f).val (a • x) := by
    rw [hft, hft, ← hν _ (hf (δ.symm f) x)]
    simp_rw [hδ', map_smul, LinearMap.smul_apply]
  have hm : Measurable (fun x : E => a • x) := (show Continuous (fun x : E => a • x) by fun_prop).measurable
  rw [← integral_const_mul]
  simp_rw [hsc]
  rw [← integral_map hm.aemeasurable (f := fun x => (ft f).val x) (by
    rw [hμ]
    exact (hi f).aestronglyMeasurable.smul_measure (ENNReal.ofReal (‖a‖^(-(j:ℤ))))), hμ, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.ofReal_zpow]

theorem t8 : (∀ (I V:Type) [Fintype I] [AddCommGroup V] [Module ℂ V]
 (S:V →ₗ[ℂ] V) (v:I → V) (d:I → ℕ) (q:ℝ) (b:ℕ),
 let ev:=fun j:ℕ => (q:ℂ)^(b*j)
 1<q → 0<b → (∀ i,S (v i)=ev (d i) • v i) →
 ∀ (c:I → ℂ) (j:ℕ),j∈Finset.univ.image d →
 let p:Polynomial ℂ:=∏ k∈(Finset.univ.image d).erase j,
   Polynomial.C ((ev j-ev k)⁻¹)*(Polynomial.X-Polynomial.C (ev k))
 (Polynomial.eval₂ (algebraMap ℂ (Module.End ℂ V)) S p) (∑ i,c i • v i)=
   ∑ i,if d i=j then c i • v i else 0) := by
  intro I V _ _ _ S v d q b ev hq hb he c j _ p
  have hinj : Function.Injective ev := by
    intro x y h
    have hp : q^(b*x) = q^(b*y) := by
      apply Complex.ofReal_injective
      simpa [ev] using h
    exact Nat.eq_of_mul_eq_mul_left hb ((pow_right_strictMono₀ hq).injective hp)
  rw [← Polynomial.aeval_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Module.End.aeval_apply_of_mem_apply_eq_smul (he i)]
  unfold p
  rw [Polynomial.eval_prod]
  by_cases hij : d i = j
  · rw [ite_eq_left hij, hij, Finset.prod_eq_one, one_smul]
    intro k hk
    have hne : ev j - ev k ≠ 0 := sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hk).1.symm)
    simp [hne]
  · rw [ite_eq_right hij, Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hij,Finset.mem_image_of_mem d (Finset.mem_univ i)⟩)
      (by simp), zero_smul, smul_zero]

theorem t9 : (∀ (X:Type) [TopologicalSpace X] [MeasurableSpace X]
 (r:ℕ) (Ω D:Set X) (ν:MeasureTheory.Measure X)
 (T:Submodule ℂ (LocallyConstant X ℂ)) (f:Fin r → X → ℂ)
 (θ:Fin r → T →ₗ[ℂ] ℂ),
 (∀ φ,φ∈T ↔ HasCompactSupport (φ:X → ℂ) ∧ tsupport (φ:X → ℂ)⊆Ω) →
 ν D=0 → (∀ i,ContinuousOn (f i) (Ω\D)) →
 (∀ i (φ:T),MeasureTheory.Integrable (fun x => f i x*φ.val x) ν) →
 (∀ i φ,θ i φ=∫ x,f i x*φ.val x ∂ν) → LinearIndependent ℂ θ →
 ∃ x:Fin r → X,(∀ a,x a∈Ω\D) ∧
   Matrix.det (fun a i => f i (x a))≠0 ∧
   ∀ c:Fin r → ℂ,∀ i,
     c i=∑ a,(Matrix.of (fun a i => f i (x a)) : Matrix (Fin r) (Fin r) ℂ)⁻¹ i a*(∑ j,c j*f j (x a))) := by
  intro X _ _ r Ω D ν T f θ hT hD _ hi hθ hli
  let v : (Ω \ D : Set X) → Fin r → ℂ := fun x i => f i x.val
  have hspan : Submodule.span ℂ (range v) = ⊤ := by
    by_contra hn
    obtain ⟨L,hne,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
    let b := Pi.basisFun ℂ (Fin r)
    let c := fun i => L (b i)
    have hrepr (w : Fin r → ℂ) : (∑ i, c i * w i) = L w := by
      have h := congrArg L (b.sum_repr w)
      rw [map_sum] at h
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    have hzero : (∑ i, c i • θ i) = 0 := by
      ext φ
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, smul_eq_mul, hθ, ← integral_const_mul]
      rw [← integral_finsetSum _ (fun i _ => (hi i φ).const_mul (c i))]
      change (∫ x, ∑ i, c i * (f i x * φ.val x) ∂ν) = 0
      have hae : ∀ᵐ x ∂ν, x ∉ D := by simpa [ae_iff] using hD
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      simp only [← mul_assoc, ← Finset.sum_mul]
      by_cases hp : φ.val x = 0
      · simp [hp]
      have hxΩ := ((hT φ.val).mp φ.property).2 (subset_tsupport _ hp)
      have hL : L (v ⟨x,hxΩ,hx⟩) = 0 :=
        hker (Submodule.subset_span (mem_range_self _))
      exact mul_eq_zero_of_left ((hrepr (v ⟨x,hxΩ,hx⟩)).trans hL) _
    have hc := Fintype.linearIndependent_iff.mp hli c hzero
    exact hne (b.ext fun i => hc i)
  obtain ⟨κ,a,_,hsp,hind⟩ := exists_linearIndependent' ℂ v
  let b := Module.Basis.mk hind (hsp.trans hspan).ge
  let e := (Pi.basisFun ℂ (Fin r)).indexEquiv b
  let x := fun i => (a (e i)).val
  let M : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a i => f i (x a)
  have hrow : LinearIndependent ℂ M.row := hind.comp e e.injective
  have hdet := Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp hrow)
  refine ⟨x, fun i => (a (e i)).property, hdet, ?_⟩
  intro c i
  have h : M⁻¹.mulVec (M.mulVec c) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  refine (congrFun h.symm i).trans ?_
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun k _ => ?_
  change M⁻¹ i k * (∑ j, f j (x k) * c j) = M⁻¹ i k * (∑ j, c j * f j (x k))
  simp_rw [mul_comm (c _) ]

theorem t10 : (∀ (R:Type) [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
 (n:ℕ) (ev:R →ₗ[ℂ] (Fin n → ℂ)),
 Function.Injective ev → Module.finrank ℂ R≤n) := by
  intro R _ _ _ n ev h
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective h

end Recover487

theorem Conjectures.EdgePublic.HcMatrixInverseCoefficientRecovery : (by
  classical
  exact ((∀ (V:Type) [AddCommGroup V] [Module ℂ V]
 (R:Submodule ℂ V) [FiniteDimensional ℂ R] (S:V →ₗ[ℂ] V),
 R.map S≤R →
 (∀ j:ℕ,(R.map (S^(j+1)))≤R.map (S^j)) ∧
 (∀ j:ℕ,R.map (S^(j+1))=R.map (S^j) →
   ∀ k:ℕ,R.map (S^(j+k))=R.map (S^j)) ∧
 ∀ j:ℕ,Module.finrank ℂ R≤j →
   R.map (S^j)=R.map (S^Module.finrank ℂ R)) ∧
(∀ (A B V:Type) [AddCommGroup A] [Module ℂ A]
 [AddCommGroup B] [Module ℂ B] [AddCommGroup V] [Module ℂ V]
 (P:Submodule ℂ A) (ft:A →ₗ[ℂ] B) (res:B →ₗ[ℂ] V)
 (δ:A →ₗ[ℂ] A) (S:V →ₗ[ℂ] V),
 let R:Submodule ℂ V:=(P.map ft).map res
 ∀ [FiniteDimensional ℂ R],R.map S≤R →
 (∀ a,res (ft (δ a))=S (res (ft a))) →
 (∀ j:ℕ,((P.map (δ^j)).map ft).map res=R.map (S^j)) ∧
 ∀ j:ℕ,Module.finrank ℂ R≤j →
   ((P.map (δ^j)).map ft).map res=R.map (S^Module.finrank ℂ R)) ∧
(∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (π:F) (C U:Set E) (k d:ℕ),
 (fun X:E => π • X) '' C⊆C →
 (fun X:E => π^k • X) '' C⊆U →
 (fun X:E => π^(k+d) • X) '' C⊆U) ∧
(∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F)
 (ω:E → E →ₗ[F] E →ₗ[F] F),
 (∀ Z A C,ω Z (br A Z) (br C Z)=B Z (br A C)) →
 ∀ (u:F) (Z A C:E),
 ω (u • Z) (u • br A Z) (u • br C Z)=u*ω Z (br A Z) (br C Z)) ∧
(∀ (F O P I K:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [ProperSpace F] [SecondCountableTopology F]
 [TopologicalSpace O] [T2Space O] [SecondCountableTopology O]
 [MeasurableSpace O] [BorelSpace O]
 [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
 [MeasurableSpace P] [BorelSpace P] (m:ℕ),
 let V:=Fin (m+m) → F
 letI : MeasurableSpace V:=borel V
 letI : BorelSpace V:=⟨rfl⟩
 let pair:=fun (σ:Equiv.Perm (Fin (m+m))) (i:Fin m) =>
   (σ (Fin.castAdd m i),σ (Fin.natAdd m i))
 let mm:=Finset.univ.filter (fun σ:Equiv.Perm (Fin (m+m)) =>
   (∀ i,(pair σ i).1<(pair σ i).2) ∧ StrictMono (fun i => (pair σ i).1))
 let pf:=fun A:Matrix (Fin (m+m)) (Fin (m+m)) F =>
   (-1:F)^(m*(m-1)/2)*∑ σ∈mm,(((Equiv.Perm.sign σ:ℤˣ):ℤ):F)*
     ∏ i,A (pair σ i).1 (pair σ i).2
 ∀ (u:F) (c:I → OpenPartialHomeomorph V O)
 (d:K → OpenPartialHomeomorph V P) (s:O ≃ₜ P)
 (J:I → V → Matrix (Fin (m+m)) (Fin (m+m)) F)
 (H:K → V → Matrix (Fin (m+m)) (Fin (m+m)) F)
 (ν:MeasureTheory.Measure V) [ν.IsAddHaarMeasure]
 (μO:MeasureTheory.Measure O) (μP:MeasureTheory.Measure P),
 u≠0 → (∀ z:O,∃ i,z∈(c i).target) → (∀ z:P,∃ j,z∈(d j).target) →
 (∀ i a b,ContinuousOn (fun x => J i x a b) (c i).source) →
 (∀ j a b,ContinuousOn (fun x => H j x a b) (d j).source) →
 (∀ i x,x∈(c i).source → (∀ a,J i x a a=0) ∧
   (∀ a b,J i x a b= -J i x b a) ∧ Matrix.det (J i x)≠0) →
 (∀ j x,x∈(d j).source → (∀ a,H j x a a=0) ∧
   (∀ a b,H j x a b= -H j x b a) ∧ Matrix.det (H j x)≠0) →
 (∀ (A:V ≃L[F] V) (B:Set V),MeasurableSet B →
   ν (A '' B)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*ν B) →
 (∀ i B,MeasurableSet B → B⊆(c i).source →
   μO (c i '' B)=∫⁻ x in B,ENNReal.ofReal ‖pf (J i x)‖ ∂ν) →
 (∀ j B,MeasurableSet B → B⊆(d j).source →
   μP (d j '' B)=∫⁻ x in B,ENNReal.ofReal ‖pf (H j x)‖ ∂ν) →
 (∀ i j x,x∈(c i).source → s (c i x)∈(d j).target →
   ∃ A:V ≃L[F] V,
     HasStrictFDerivAt ((d j).symm ∘ s ∘ c i) A.toContinuousLinearMap x ∧
     (LinearMap.toMatrix' A.toLinearMap).transpose*
       H j ((d j).symm (s (c i x)))*(LinearMap.toMatrix' A.toLinearMap)=u • J i x) →
 MeasureTheory.Measure.map s μO=ENNReal.ofReal (‖u‖^(-(m:ℤ))) • μP) ∧
(∀ (I:Type) [Fintype I] (σ:Equiv.Perm I),
 ∃ b:ℕ,0<b ∧ ∀ i,(σ^b) i=i) ∧
(∀ (F:Type) [NontriviallyNormedField F] (n:ℕ),
 let E:=Fin n → F
 letI : MeasurableSpace E:=borel E
 letI : BorelSpace E:=⟨rfl⟩
 ∀ (a:F) (j:ℕ) (ν μ:MeasureTheory.Measure E) [ν.IsAddHaarMeasure]
 (B:E →ₗ[F] E →ₗ[F] F) (ψ:F → ℂ)
 (T:Submodule ℂ (LocallyConstant E ℂ)) (ft δ:T ≃ₗ[ℂ] T),
 a≠0 →
 (∀ f,f∈T ↔ HasCompactSupport (f:E → ℂ)) →
 (∀ f x,(δ f).val x=f.val (a • x)) →
 (∀ f x,(ft f).val x=∫ y,f.val y*ψ (B x y) ∂ν) →
 (∀ h:E → ℂ,MeasureTheory.Integrable h ν →
   (∫ x,h (a • x) ∂ν)=(‖a‖^(-(n:ℤ)):ℂ)*(∫ x,h x ∂ν)) →
 (∀ f,MeasureTheory.Integrable (fun x => (ft f).val x) μ) →
 (∀ (f:T) (x:E),MeasureTheory.Integrable (fun y => f.val y*ψ (B x y)) ν) →
 MeasureTheory.Measure.map (fun x:E => a • x) μ=
   ENNReal.ofReal (‖a‖^(-(j:ℤ))) • μ →
 ∀ f,(‖a‖^(-(n:ℤ)):ℂ)*(∫ x,(ft (δ.symm f)).val x ∂μ)=
   (‖a‖^(-(j:ℤ)):ℂ)*(∫ x,(ft f).val x ∂μ)) ∧
(∀ (I V:Type) [Fintype I] [AddCommGroup V] [Module ℂ V]
 (S:V →ₗ[ℂ] V) (v:I → V) (d:I → ℕ) (q:ℝ) (b:ℕ),
 let ev:=fun j:ℕ => (q:ℂ)^(b*j)
 1<q → 0<b → (∀ i,S (v i)=ev (d i) • v i) →
 ∀ (c:I → ℂ) (j:ℕ),j∈Finset.univ.image d →
 let p:Polynomial ℂ:=∏ k∈(Finset.univ.image d).erase j,
   Polynomial.C ((ev j-ev k)⁻¹)*(Polynomial.X-Polynomial.C (ev k))
 (Polynomial.eval₂ (algebraMap ℂ (Module.End ℂ V)) S p) (∑ i,c i • v i)=
   ∑ i,if d i=j then c i • v i else 0) ∧
(∀ (X:Type) [TopologicalSpace X] [MeasurableSpace X]
 (r:ℕ) (Ω D:Set X) (ν:MeasureTheory.Measure X)
 (T:Submodule ℂ (LocallyConstant X ℂ)) (f:Fin r → X → ℂ)
 (θ:Fin r → T →ₗ[ℂ] ℂ),
 (∀ φ,φ∈T ↔ HasCompactSupport (φ:X → ℂ) ∧ tsupport (φ:X → ℂ)⊆Ω) →
 ν D=0 → (∀ i,ContinuousOn (f i) (Ω\D)) →
 (∀ i (φ:T),MeasureTheory.Integrable (fun x => f i x*φ.val x) ν) →
 (∀ i φ,θ i φ=∫ x,f i x*φ.val x ∂ν) → LinearIndependent ℂ θ →
 ∃ x:Fin r → X,(∀ a,x a∈Ω\D) ∧
   Matrix.det (fun a i => f i (x a))≠0 ∧
   ∀ c:Fin r → ℂ,∀ i,
     c i=∑ a,(Matrix.of (fun a i => f i (x a)) : Matrix (Fin r) (Fin r) ℂ)⁻¹ i a*(∑ j,c j*f j (x a))) ∧
(∀ (R:Type) [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
 (n:ℕ) (ev:R →ₗ[ℂ] (Fin n → ℂ)),
 Function.Injective ev → Module.finrank ℂ R≤n))) := by
  classical
  refine ⟨Recover487.t1, Recover487.t2, Recover487.t3, Recover487.t4, ?_,
    Recover487.t6, Recover487.t7, Recover487.t8, Recover487.t9, Recover487.t10⟩
  intro F O P I K _ _ _ _ _ _ _ _ _ _ _ _ _ _ m
  exact Recover487.t5 F O P I K m (Recover487.fullChange F (m+m))
