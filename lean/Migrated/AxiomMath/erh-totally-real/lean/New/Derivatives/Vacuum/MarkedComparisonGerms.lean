import New.Derivatives.Vacuum.MarkedSectionTaylor

/-! # Integral normalized ratios of theta coordinates on the physical chart -/

noncomputable section
namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry MvPowerSeries Filter
open scoped Topology

variable {X Y ι κ : Type} [Fintype X] [Fintype Y] {S : Scheme.{0}}
    {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)} {Λ : Submodule ℤ (X → ℂ)}
    [IsFullRankLattice Λ] {L : LineBundle S ι} {N : LineBundle S κ}
    {B : ThetaTori.LatticeForm Λ} {χ ψ : (X → ℂ) → ℂ}
    {θ : (X → ℂ) → ι → ℂ} {η : (X → ℂ) → κ → ℂ}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {a : X → ℂ}

/-- The Taylor series normalized by the value of one theta coordinate at zero. -/
def ReadsNormalizedCoord (g : (X → ℂ) → ℂ) (a : X → ℂ) (F : (MvPowerSeries X ℂ)ˣ) : Prop :=
  ∀ v : X → ℂ, alongLine v (F : MvPowerSeries X ℂ) =
    taylorAtZero (fun c : ℂ ↦ g (c • (a * v)) / g 0)

/-- Dividing a coordinate by its constant term gives the normalized Taylor reading. -/
theorem readsNormalizedCoord_div_const {g : (X → ℂ) → ℂ} (hg : Differentiable ℂ g) (h₀ : g 0 ≠ 0)
    (F : (MvPowerSeries X ℂ)ˣ) (hF : ∀ v, alongLine v (F : MvPowerSeries X ℂ) =
      taylorAtZero (fun c : ℂ ↦ g (c • (a * v)))) :
    ReadsNormalizedCoord g a (F / Units.map (C (σ := X)).toMonoidHom (Units.mk0 (g 0) h₀)) := by
  intro v
  have hc : alongLine v (C (g 0)⁻¹) = PowerSeries.C (g 0)⁻¹ := by
    simp [alongLine, rescale_eq_subst, subst_C]
    rfl
  change alongLine v ((F : MvPowerSeries X ℂ) * C (g 0)⁻¹) = _
  rw [map_mul, hF, hc, ← taylorAtZero_const]
  let path (z : ℂ) := z • (a * v)
  have h : AnalyticAt ℂ (fun z ↦ g (path z)) 0 := (hg.comp (show Differentiable ℂ path by dsimp [path]; fun_prop)).analyticAt 0
  simpa [path, div_eq_mul_inv] using (taylorAtZero_mul h (analyticAt_const (v := (g 0)⁻¹))).symm

/-- A normalized coordinate germ always has constant term `1`. -/
theorem ReadsNormalizedCoord.constantCoeff_eq_one {g : (X → ℂ) → ℂ} {F : (MvPowerSeries X ℂ)ˣ}
    (h₀ : g 0 ≠ 0) (hF : ReadsNormalizedCoord g a F) :
    constantCoeff (F : MvPowerSeries X ℂ) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (hF 0)
  simp [alongLine, h₀] at h
  exact (constantCoeff_C _).symm.trans h

omit [Fintype X] in
/-- Naturality of regular functions along two `σ`-conjugate complex formal points on the same
scheme `S`: if `specMap (map σ) ≫ x = specMap (rename e.symm) ≫ x'`, then every regular function
`g` on an open containing both points conjugates its power series under `σ` and `e`. -/
theorem regular_map_eq_rename_of_conjugate_formalPoints
    {X' : Type} (σ : ℂ ≃+* ℂ) (e : X ≃ X')
    {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S}
    {x' : Spec (CommRingCat.of (MvPowerSeries X' ℂ)) ⟶ S}
    (hconj : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x =
      specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ x')
    {U : S.Opens} {g : PointFn S} (hg : g.IsRegularOn U)
    (hx : LandsIn x U) (hx' : LandsIn x' U) :
    (g _ x).map (σ : ℂ →+* ℂ) = (g _ x').rename e.symm := by
  have h1 := hg (CommRingCat.ofHom (MvPowerSeries.map (σ : ℂ →+* ℂ))) x hx
  have h2 := hg (CommRingCat.ofHom (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom) x' hx'
  change g _ (specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x) = (g _ x).map (σ : ℂ →+* ℂ) at h1
  change g _ (specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ x') = (g _ x').rename e.symm at h2
  rw [← h1, hconj, h2]

/-- On any complex formal point reading marked germs, the ratio `G / F` of normalized theta
coordinates for two line bundles `L, N` of equal Hermitian form is determined by the evaluation of
any algebraic frame `w : (L.mul N.inv).IsFrame` at `x`, normalized by its constant term. -/
theorem frame_ratio_eq_of_isFrame
    (H : HasThetaCoords Λ e L B χ θ) (K : HasThetaCoords Λ e N B ψ η)
    (hol : ∀ z, HolomorphicAt e z) (period : ∀ l ∈ Λ, ∀ z, e (z + l) = e z)
    {w : ι × κ → PointFn S} (hw : (L.mul N.inv).IsFrame w) (i : ι) (j : κ)
    (hi : θ 0 i ≠ 0) (hj : η 0 j ≠ 0)
    {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S}
    (hx : LandsIn x ((L.mul N.inv).opens (i, j)))
    (hread : ReadsMarkedGerms e a x)
    (F G : (MvPowerSeries X ℂ)ˣ) (hF : ReadsNormalizedCoord (fun z ↦ θ z i) a F)
    (hG : ReadsNormalizedCoord (fun z ↦ η z j) a G) :
    let W : (MvPowerSeries X ℂ)ˣ := (hw.2 (i, j) _ x hx).unit
    let d : ℂ := constantCoeff (W : MvPowerSeries X ℂ)
    (W : MvPowerSeries X ℂ) * (F : MvPowerSeries X ℂ) = C d * (G : MvPowerSeries X ℂ) ∧
    G / F = W / Units.map (C (σ := X)).toMonoidHom
      (Units.map (constantCoeff (σ := X) (R := ℂ)).toMonoidHom W) := by
  obtain ⟨c, hcθ⟩ := (H.riemannForm_eq_of_isFrame K hw hol period).2.2
  let g := w (i, j)
  let d₀ : ℂ := g _ (e 0)
  have hd := hcθ i j 0 hi hj
  change d₀ = _ at hd
  simp only [sub_self, zero_div, Complex.exp_zero, mul_one] at hd
  have hz : LandsIn (e 0) ((L.mul N.inv).opens (i, j)) :=
    landsIn_inf.mpr ⟨(H.hasFieldCoords 0 i).1.2 hi.isUnit, (K.hasFieldCoords 0 j).1.2 hj.isUnit⟩
  let W : (MvPowerSeries X ℂ)ˣ := (hw.2 (i, j) _ x hx).unit
  have hW : (W : MvPowerSeries X ℂ) * (F : MvPowerSeries X ℂ) = C d₀ * (G : MvPowerSeries X ℂ) := by
    apply mvPowerSeries_eq_of_forall_line
    intro v
    change alongLine v _ = alongLine v _
    rw [map_mul, map_mul, hF v, hG v]
    have hconst : alongLine v (C d₀) = PowerSeries.C d₀ := by
      simp [alongLine, rescale_eq_subst, subst_C]
      rfl
    rw [hconst, ← taylorAtZero_const]
    change alongLine v (g _ x) * _ = _
    rw [hread _ (hw.1.1 (i, j)) hz hx]
    let path (c : ℂ) := c • (a * v)
    have hpath : AnalyticAt ℂ path 0 := by dsimp [path]; fun_prop
    have hreg : AnalyticAt ℂ (fun c ↦ g _ (e (path c))) 0 :=
      ((hol 0 (hw.1.1 (i, j)) hz).2).comp_of_eq hpath (by simp [path])
    have hθ : AnalyticAt ℂ (fun c ↦ θ (path c) i) 0 :=
      ((differentiable_of_mem_thetaSpace (H.mem_thetaSpace i)).comp
        (show Differentiable ℂ path by dsimp [path]; fun_prop)).analyticAt 0
    have hη : AnalyticAt ℂ (fun c ↦ η (path c) j) 0 :=
      ((differentiable_of_mem_thetaSpace (K.mem_thetaSpace j)).comp
        (show Differentiable ℂ path by dsimp [path]; fun_prop)).analyticAt 0
    rw [← taylorAtZero_mul hreg hθ.div_const, ← taylorAtZero_mul analyticAt_const hη.div_const]
    apply taylorAtZero_eq_of_germ
    filter_upwards [hθ.continuousAt.eventually_ne (by simpa [path] using hi),
      hη.continuousAt.eventually_ne (by simpa [path] using hj)] with z₀ hz₀ hη₀
    have h := hcθ i j (path z₀) hz₀ hη₀
    simp only [sub_self, zero_div, Complex.exp_zero, mul_one] at h
    change g _ (e (path z₀)) * (θ (path z₀) i / θ 0 i) = d₀ * (η (path z₀) j / η 0 j)
    change g _ (e (path z₀)) = _ at h
    rw [h, hd]
    field_simp
  have hwd : constantCoeff (W : MvPowerSeries X ℂ) = d₀ := by
    simpa [hF.constantCoeff_eq_one hi, hG.constantCoeff_eq_one hj] using congrArg constantCoeff hW
  refine ⟨by rwa [hwd], ?_⟩
  apply div_eq_div_iff_mul_eq_mul.mpr
  apply Units.ext
  change (G : MvPowerSeries X ℂ) * C (constantCoeff (W : MvPowerSeries X ℂ)) =
    (W : MvPowerSeries X ℂ) * (F : MvPowerSeries X ℂ)
  rw [hwd, hW, mul_comm]

/-- **Conjugation of normalized theta-coordinate ratios along conjugate complex formal points:**
given two complex fibres `(H, K)` at `(e_src, a, x)` and `(H', K')` at `(e_tgt, a', x')` of the
SAME pair of isomorphic algebraic line bundles `L, N` on `S` (`hclass : L.picClass = N.picClass`),
if `specMap (map σ) ≫ x = specMap (rename eqv.symm) ≫ x'`, then the normalized coordinate ratio
`(G / F)` conjugates under `σ` to `(G' / F')` renamed by `eqv.symm`. -/
theorem ratio_map_eq_rename_of_conjugate_formalPoints
    {X' : Type} [Fintype X']
    {e' : (X' → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)} {Λ' : Submodule ℤ (X' → ℂ)}
    [IsFullRankLattice Λ'] {B' : ThetaTori.LatticeForm Λ'}
    {χ' ψ' : (X' → ℂ) → ℂ} {θ' : (X' → ℂ) → ι → ℂ} {η' : (X' → ℂ) → κ → ℂ}
    {a' : X' → ℂ}
    (σ : ℂ ≃+* ℂ) (eqv : X ≃ X')
    (H : HasThetaCoords Λ e L B χ θ) (K : HasThetaCoords Λ e N B ψ η)
    (H' : HasThetaCoords Λ' e' L B' χ' θ') (K' : HasThetaCoords Λ' e' N B' ψ' η')
    (hol : ∀ z, HolomorphicAt e z) (period : ∀ l ∈ Λ, ∀ z, e (z + l) = e z)
    (hol' : ∀ z, HolomorphicAt e' z) (period' : ∀ l ∈ Λ', ∀ z, e' (z + l) = e' z)
    (hclass : L.picClass = N.picClass) (i : ι) (j : κ)
    (hi : θ 0 i ≠ 0) (hj : η 0 j ≠ 0) (hi' : θ' 0 i ≠ 0) (hj' : η' 0 j ≠ 0)
    {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S}
    {x' : Spec (CommRingCat.of (MvPowerSeries X' ℂ)) ⟶ S}
    (hx : LandsIn x ((L.mul N.inv).opens (i, j)))
    (hx' : LandsIn x' ((L.mul N.inv).opens (i, j)))
    (hread : ReadsMarkedGerms e a x) (hread' : ReadsMarkedGerms e' a' x')
    (hconj : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x =
      specMap (MvPowerSeries.rename (R := ℂ) eqv.symm).toRingHom ≫ x')
    (F G : (MvPowerSeries X ℂ)ˣ) (hF : ReadsNormalizedCoord (fun z ↦ θ z i) a F)
    (hG : ReadsNormalizedCoord (fun z ↦ η z j) a G)
    (F' G' : (MvPowerSeries X' ℂ)ˣ) (hF' : ReadsNormalizedCoord (fun z ↦ θ' z i) a' F')
    (hG' : ReadsNormalizedCoord (fun z ↦ η' z j) a' G') :
    ((G / F : (MvPowerSeries X ℂ)ˣ) : MvPowerSeries X ℂ).map (σ : ℂ →+* ℂ) =
      ((G' / F' : (MvPowerSeries X' ℂ)ˣ) : MvPowerSeries X' ℂ).rename eqv.symm := by
  obtain ⟨w, hw⟩ := LineBundle.picClass_eq_iff.mp hclass
  have h1 := (frame_ratio_eq_of_isFrame H K hol period hw i j hi hj hx hread F G hF hG).2
  have h2 := (frame_ratio_eq_of_isFrame H' K' hol' period' hw i j hi' hj' hx' hread' F' G' hF' hG').2
  let W : (MvPowerSeries X ℂ)ˣ := (hw.2 (i, j) _ x hx).unit
  let W' : (MvPowerSeries X' ℂ)ˣ := (hw.2 (i, j) _ x' hx').unit
  have hW_map : (W : MvPowerSeries X ℂ).map (σ : ℂ →+* ℂ) = (W' : MvPowerSeries X' ℂ).rename eqv.symm :=
    regular_map_eq_rename_of_conjugate_formalPoints σ eqv hconj (hw.1.1 (i, j)) hx hx'
  have hd_map : (σ : ℂ →+* ℂ) (constantCoeff (W : MvPowerSeries X ℂ)) =
      constantCoeff (W' : MvPowerSeries X' ℂ) := by
    have hc := congrArg constantCoeff hW_map
    simpa only [constantCoeff_map, constantCoeff_rename] using hc
  have hW_unit : Units.map (MvPowerSeries.map (σ : ℂ →+* ℂ)).toMonoidHom W =
      Units.map (MvPowerSeries.rename (R := ℂ) eqv.symm).toMonoidHom W' :=
    Units.ext hW_map
  have hd_unit :
      Units.map (MvPowerSeries.map (σ : ℂ →+* ℂ)).toMonoidHom
          (Units.map (C (σ := X)).toMonoidHom
            (Units.map (constantCoeff (σ := X) (R := ℂ)).toMonoidHom W)) =
        Units.map (MvPowerSeries.rename (R := ℂ) eqv.symm).toMonoidHom
          (Units.map (C (σ := X')).toMonoidHom
            (Units.map (constantCoeff (σ := X') (R := ℂ)).toMonoidHom W')) := by
    apply Units.ext
    change (C (constantCoeff (W : MvPowerSeries X ℂ))).map (σ : ℂ →+* ℂ) =
      (C (constantCoeff (W' : MvPowerSeries X' ℂ))).rename eqv.symm
    rw [map_C, rename_C, hd_map]
  have h_eq :
      Units.map (MvPowerSeries.map (σ : ℂ →+* ℂ)).toMonoidHom (G / F) =
        Units.map (MvPowerSeries.rename (R := ℂ) eqv.symm).toMonoidHom (G' / F') := by
    rw [h1, h2, map_div, map_div, hW_unit, hd_unit]
  exact congrArg Units.val h_eq

/-- Reading isomorphic integral lines of equal Hermitian form on one formal
point makes the normalized ratio a unit in its differential ring. The complex
comparison scalar disappears by evaluating the same isomorphism at zero. -/
theorem MatchedFormalPoint.ratio_unitMem (M : MatchedFormalPoint e a p Y)
    (H : HasThetaCoords Λ e L B χ θ)
    (K : HasThetaCoords Λ e N B ψ η)
    (hol : ∀ z, HolomorphicAt e z) (period : ∀ l ∈ Λ, ∀ z, e (z + l) = e z)
    (hclass : L.picClass = N.picClass) (i : ι) (j : κ)
    (hi : θ 0 i ≠ 0) (hj : η 0 j ≠ 0)
    (hc : LandsIn M.complexPoint ((L.mul N.inv).opens (i,j)))
    (hr : LandsIn M.integralPoint ((L.mul N.inv).opens (i,j)))
    (F G : (MvPowerSeries X ℂ)ˣ) (hF : ReadsNormalizedCoord (fun z ↦ θ z i) a F)
    (hG : ReadsNormalizedCoord (fun z ↦ η z j) a G) :
    (SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent).unitMem
      (Units.map (MvPowerSeries.map (σ := X) ιₚ) (G / F)) := by
  obtain ⟨w,hw⟩ := LineBundle.picClass_eq_iff.mp hclass
  obtain ⟨c,hcθ⟩ := (H.riemannForm_eq_of_isFrame K hw hol period).2.2
  let g := w (i,j)
  let d : ℂ := g _ (e 0)
  have hd := hcθ i j 0 hi hj
  change d = _ at hd
  simp only [sub_self, zero_div, Complex.exp_zero, mul_one] at hd
  have hz : LandsIn (e 0) ((L.mul N.inv).opens (i,j)) := by
    exact landsIn_inf.mpr ⟨(H.hasFieldCoords 0 i).1.2 hi.isUnit, (K.hasFieldCoords 0 j).1.2 hj.isUnit⟩
  let W : (MvPowerSeries X ℂ)ˣ := (hw.2 (i,j) _ M.complexPoint hc).unit
  have hW : (W : MvPowerSeries X ℂ) * (F : MvPowerSeries X ℂ) = C d * (G : MvPowerSeries X ℂ) := by
    apply mvPowerSeries_eq_of_forall_line
    intro v
    change alongLine v _ = alongLine v _
    rw [map_mul, map_mul, hF v, hG v]
    have hconst : alongLine v (C d) = PowerSeries.C d := by
      simp [alongLine, rescale_eq_subst, subst_C]
      rfl
    rw [hconst, ← taylorAtZero_const]
    change alongLine v (g _ M.complexPoint) * _ = _
    rw [M.reads _ (hw.1.1 (i,j)) hz hc]
    let path (c : ℂ) := c • (a * v)
    have hpath : AnalyticAt ℂ path 0 := by dsimp [path]; fun_prop
    have hreg : AnalyticAt ℂ (fun c ↦ g _ (e (path c))) 0 :=
      ((hol 0 (hw.1.1 (i,j)) hz).2).comp_of_eq hpath (by simp [path])
    have hθ : AnalyticAt ℂ (fun c ↦ θ (path c) i) 0 :=
      ((differentiable_of_mem_thetaSpace (H.mem_thetaSpace i)).comp
        (show Differentiable ℂ path by dsimp [path]; fun_prop)).analyticAt 0
    have hη : AnalyticAt ℂ (fun c ↦ η (path c) j) 0 :=
      ((differentiable_of_mem_thetaSpace (K.mem_thetaSpace j)).comp
        (show Differentiable ℂ path by dsimp [path]; fun_prop)).analyticAt 0
    rw [← taylorAtZero_mul hreg hθ.div_const, ← taylorAtZero_mul analyticAt_const hη.div_const]
    apply taylorAtZero_eq_of_germ
    filter_upwards [hθ.continuousAt.eventually_ne (by simpa [path] using hi),
      hη.continuousAt.eventually_ne (by simpa [path] using hj)] with x hx hy
    have h := hcθ i j (path x) hx hy
    simp only [sub_self, zero_div, Complex.exp_zero, mul_one] at h
    change g _ (e (path x)) * (θ (path x) i / θ 0 i) = d * (η (path x) j / η 0 j)
    change g _ (e (path x)) = _ at h
    rw [h, hd]
    field_simp
  have hnorm (v : (MvPowerSeries X ℂ)ˣ) (g' : (X → ℂ) → ℂ)
      (hg : g' 0 ≠ 0) (hv : ReadsNormalizedCoord g' a v) : constantCoeff (v : MvPowerSeries X ℂ) = 1 := by
    have h := congrArg PowerSeries.constantCoeff (hv 0)
    simp [alongLine, hg] at h
    exact (constantCoeff_C _).symm.trans h
  have hwd : constantCoeff (W : MvPowerSeries X ℂ) = d := by
    simpa [hnorm F _ hi hF, hnorm G _ hj hG] using congrArg constantCoeff hW
  let T := SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent
  let I := MvPowerSeries.map (σ := X) ιₚ
  let Wp := Units.map I.toMonoidHom W
  have hwmem : T.unitMem Wp := by
    apply SmoothChart.frame_value_unitMem M.param M.centered M.law M.addition M.tangent M.integralPoint hw hr
    rw [← M.compare]
    exact (hw.1.1 (i,j) (CommRingCat.ofHom I) M.complexPoint hc).symm
  let u := Units.map (constantCoeff (σ := X) (R := ℂ_[p])).toMonoidHom Wp
  have hu : (u : ℂ_[p]) = ιₚ d := by
    change constantCoeff ((MvPowerSeries.map ιₚ) (W : MvPowerSeries X ℂ)) = _
    rw [constantCoeff_map, hwd]
  have heq : Units.map I.toMonoidHom (G / F) = Wp / Units.map (C (σ := X)).toMonoidHom u := by
    rw [map_div]
    apply div_eq_div_iff_mul_eq_mul.mpr
    apply Units.ext
    have h := congrArg I hW
    change I (G : MvPowerSeries X ℂ) * C (u : ℂ_[p]) = I (W : MvPowerSeries X ℂ) * I (F : MvPowerSeries X ℂ)
    rw [hu]
    simpa [I, mul_comm] using h.symm
  change T.unitMem (Units.map I.toMonoidHom (G / F))
  rw [heq]
  exact ⟨T.ring.mul_mem hwmem.1 (T.const_mem _ (T.eval_integral _ hwmem.2)),
    T.ring.mul_mem (T.const_mem _ (T.eval_integral _ hwmem.1)) hwmem.2⟩

/-- Pulling a normalized coordinate along a diagonal map multiplies each
marked Taylor variable by the corresponding entry. -/
theorem ReadsNormalizedCoord.dilate {g : (X → ℂ) → ℂ} {F : (MvPowerSeries X ℂ)ˣ}
    (hF : ReadsNormalizedCoord g a F) (b : X → ℂ) :
    ReadsNormalizedCoord (fun z ↦ g (b * z)) a (dilate b F) := by
  intro v
  have h : alongLine v (MarkedFrame.dilate b F : MvPowerSeries X ℂ) =
      alongLine (b * v) (F : MvPowerSeries X ℂ) := by
    simp [alongLine, MarkedFrame.dilate, rescale_rescale]
  rw [h, hF]
  congr 1
  funext c
  simp [Pi.mul_def, mul_left_comm]

/-- A norm-one CM rotation preserving the integral Picard class and the
Hermitian form gives the rotation comparison on the actual local frame. -/
theorem MatchedFormalPoint.rotation_unitMem
    (M : MatchedFormalPoint e a p Y) (H : HasThetaCoords Λ e L B χ θ)
    (hol : ∀ z, HolomorphicAt e z) (period : ∀ l ∈ Λ, ∀ z, e (z + l) = e z)
    (r : S ⟶ S) (Q : (X → ℂ) →L[ℂ] (X → ℂ)) (b : X → ℂ)
    (hQ : ∀ z, Q z = b * z) (hs : ∀ z, e (Q z) = e z ≫ r) (hl : ∀ l ∈ Λ, Q l ∈ Λ)
    (hB : B.pullForm Q = B) (hL : (L.pull r).picClass = L.picClass)
    (i : ι) (hi : θ 0 i ≠ 0)
    (hc : LandsIn M.complexPoint ((L.mul (L.pull r).inv).opens (i,i)))
    (hr : LandsIn M.integralPoint ((L.mul (L.pull r).inv).opens (i,i)))
    (F : (MvPowerSeries X ℂ)ˣ) (hF : ReadsNormalizedCoord (fun z ↦ θ z i) a F) :
    let f := Units.map (MvPowerSeries.map (σ := X) ιₚ) F
    (SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent).unitMem
      (dilate (ιₚ ∘ b) f / f) := by
  let K := H.pull Q hs hl
  have hK : HasThetaCoords Λ e (L.pull r) B (χ ∘ Q) (θ ∘ Q) := hB ▸ K
  have hG : ReadsNormalizedCoord (fun z ↦ (θ ∘ Q) z i) a (dilate b F) := by
    simpa only [Function.comp_apply, hQ] using hF.dilate b
  have h := M.ratio_unitMem H hK hol period hL.symm i i hi (by simpa using hi) hc hr F _ hF hG
  convert h using 1
  rw [map_div]
  congr 1
  apply Units.ext
  exact (map_rescale ..).symm

omit [IsFullRankLattice Λ] in
/-- Translating theta coordinates `H` by a complex vector `u` via `B.thetaShift u` preserves
`HasThetaCoords` on the shifted family `z ↦ e (z + u)`, with multiplier `χ * B.riemannPhase · u`. -/
theorem hasThetaCoords_translate (H : HasThetaCoords Λ e L B χ θ) (u : X → ℂ) :
    HasThetaCoords Λ (fun z ↦ e (z + u)) L B (fun l ↦ χ l * B.riemannPhase l u)
      (fun z j ↦ B.thetaShift u (fun w ↦ θ w j) z) where
  isLinearSystem := H.isLinearSystem
  isAppellHumbert := H.isAppellHumbert.mul_riemannPhase u
  mem_thetaSpace j := H.isAppellHumbert.thetaShift_mem (H.mem_thetaSpace j) u
  hasFieldCoords z := by
    have hne : Complex.exp (-(B u z + B u u / 2)) ≠ 0 := Complex.exp_ne_zero _
    refine LineBundle.IsHomogeneousCoords.intro (fun j ↦ ?_) (fun j k hj ↦ ?_)
    · rw [(H.hasFieldCoords (z + u)).landsIn_iff_isUnit j]
      simp only [thetaShift_apply_apply, isUnit_iff_ne_zero, mul_ne_zero_iff]
      exact ⟨fun h ↦ ⟨hne, h⟩, fun h ↦ h.2⟩
    · have hj' : IsUnit (θ (z + u) j) := by
        rw [isUnit_iff_ne_zero]
        exact (mul_ne_zero_iff.mp (by simpa only [thetaShift_apply_apply, isUnit_iff_ne_zero] using hj)).2
      rw [(H.hasFieldCoords (z + u)).transition_eq_mul_inverse hj' k]
      simp only [thetaShift_apply_apply, Ring.inverse_eq_inv']
      field_simp [hne]

end New.MarkedFrame
