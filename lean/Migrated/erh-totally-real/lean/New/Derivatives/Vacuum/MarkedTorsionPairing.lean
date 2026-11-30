import New.Derivatives.Vacuum.MarkedRosatiGerms
import New.Derivatives.Vacuum.EtaleMatchedPoint

/-! # Values of the integral comparison unit at points of the formal group

For two isomorphic lines with theta coordinates on a matched formal point, the normalised ratio
of the theta coordinates is the image of an integral unit series `W` in the formal parameters
(`MatchedFormalPoint.ratio_unitMem`). Here the same algebraic frame is also evaluated at an
ordinary complex point `e z` which, after the base change `ιₚ`, factors through the integral
formal point by a ring homomorphism `φ` on the integral power series. The value `φ W` is then
`ιₚ` of the normalised ratio of the theta values at `z` (`MatchedFormalPoint.exists_ratio_value`).

For the Rosati quotient of a CM integer `b` the value is a quotient of six theta values
(`rosati_value_of_pairing`). For multiplication by a natural number `m` and lifts `u`, `v` of
`m`-torsion points the theta values cancel by the functional equation, and the value is the Weil
pairing `exp (B (m • u) v - B (m • v) u)` (`torsion_pairing_value`). -/

noncomputable section

set_option maxHeartbeats 250000

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries Space Variety

section General

variable {X Y ι κ : Type} [Fintype X] [Fintype Y] {S : Scheme.{0}}
    {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)} {Λ : Submodule ℤ (X → ℂ)}
    [IsFullRankLattice Λ] {L : LineBundle S ι} {N : LineBundle S κ}
    {B : ThetaTori.LatticeForm Λ} {χ ψ : (X → ℂ) → ℂ}
    {θ : (X → ℂ) → ι → ℂ} {η : (X → ℂ) → κ → ℂ}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {a : X → ℂ}

/-- The integral unit whose pullback is the normalised ratio `G / F` of the theta coordinates of
two isomorphic lines has, at every ring homomorphism `φ` through which a complex point `e z`
factors after base change, the value `ιₚ` of the normalised ratio of the theta values at `z`. -/
theorem MatchedFormalPoint.exists_ratio_value (M : MatchedFormalPoint e a p Y)
    (H : HasThetaCoords Λ e L B χ θ) (K : HasThetaCoords Λ e N B ψ η)
    (hol : ∀ z, HolomorphicAt e z) (period : ∀ l ∈ Λ, ∀ z, e (z + l) = e z)
    (hclass : L.picClass = N.picClass) (i : ι) (j : κ)
    (hi : θ 0 i ≠ 0) (hj : η 0 j ≠ 0)
    (hc : LandsIn M.complexPoint ((L.mul N.inv).opens (i,j)))
    (hr : LandsIn M.integralPoint ((L.mul N.inv).opens (i,j)))
    (F G : (MvPowerSeries X ℂ)ˣ) (hF : ReadsNormalizedCoord (fun z ↦ θ z i) a F)
    (hG : ReadsNormalizedCoord (fun z ↦ η z j) a G) :
    ∃ W : (MvPowerSeries Y (valRingCp p))ˣ,
      coordinatePullback M.param M.centered (W : MvPowerSeries Y (valRingCp p)) =
        MvPowerSeries.map ιₚ ((G / F : (MvPowerSeries X ℂ)ˣ) : MvPowerSeries X ℂ) ∧
      ∀ (z : X → ℂ) (φ : MvPowerSeries Y (valRingCp p) →+* ℂ_[p]),
        (∀ c : valRingCp p, φ (MvPowerSeries.C c) = (c : ℂ_[p])) →
        specMap ιₚ ≫ e z = specMap φ ≫ M.integralPoint →
        θ z i ≠ 0 → η z j ≠ 0 →
        φ (W : MvPowerSeries Y (valRingCp p)) = ιₚ ((η z j / η 0 j) / (θ z i / θ 0 i)) := by
  obtain ⟨w,hw⟩ := LineBundle.picClass_eq_iff.mp hclass
  obtain ⟨c,hcθ⟩ := (H.riemannForm_eq_of_isFrame K hw hol period).2.2
  have hfr := (frame_ratio_eq_of_isFrame H K hol period hw i j hi hj hc M.reads F G hF hG).2
  let g := w (i,j)
  let d : ℂ := g _ (e 0)
  have hd := hcθ i j 0 hi hj
  change d = _ at hd
  simp only [sub_self, zero_div, Complex.exp_zero, mul_one] at hd
  have hz : LandsIn (e 0) ((L.mul N.inv).opens (i,j)) :=
    landsIn_inf.mpr ⟨(H.hasFieldCoords 0 i).1.2 hi.isUnit, (K.hasFieldCoords 0 j).1.2 hj.isUnit⟩
  let Wc : (MvPowerSeries X ℂ)ˣ := (hw.2 (i,j) _ M.complexPoint hc).unit
  let W₀ : (MvPowerSeries Y (valRingCp p))ˣ := (hw.2 (i,j) _ M.integralPoint hr).unit
  let I := MvPowerSeries.map (σ := X) ιₚ
  let P := coordinatePullback M.param M.centered
  -- the two readings of the frame agree after base change
  have h2 : P (W₀ : MvPowerSeries Y (valRingCp p)) = I (Wc : MvPowerSeries X ℂ) := by
    have h1 := hw.1.1 (i,j) (CommRingCat.ofHom I) M.complexPoint hc
    have h3 := hw.1.1 (i,j) (CommRingCat.ofHom P) M.integralPoint hr
    change g _ (specMap I ≫ M.complexPoint) = I (g _ M.complexPoint) at h1
    change g _ (specMap P ≫ M.integralPoint) = P (g _ M.integralPoint) at h3
    change P (g _ M.integralPoint) = I (g _ M.complexPoint)
    rw [← h3, ← h1]
    exact congrArg (g _) M.compare.symm
  -- the constant coefficient of the complex reading is the value at the origin
  have hwd : constantCoeff (Wc : MvPowerSeries X ℂ) = d := by
    have h := M.reads g (hw.1.1 (i,j)) hz hc 0
    simp only [mul_zero, smul_zero] at h
    rw [taylorAtZero_const] at h
    have h' := congrArg PowerSeries.constantCoeff h
    simp [alongLine] at h'
    exact (constantCoeff_C _).symm.trans h'
  let u₀ : (valRingCp p)ˣ := Units.map (constantCoeff (σ := Y) (R := valRingCp p)).toMonoidHom W₀
  let Cu : (MvPowerSeries Y (valRingCp p))ˣ := Units.map (C (σ := Y)).toMonoidHom u₀
  have hu : ((u₀ : valRingCp p) : ℂ_[p]) = ιₚ d := by
    have h := congrArg constantCoeff h2
    rw [constantCoeff_coordinatePullback] at h
    change _ = constantCoeff (MvPowerSeries.map ιₚ (Wc : MvPowerSeries X ℂ)) at h
    rw [constantCoeff_map, hwd] at h
    exact h
  have hd0 : d ≠ 0 := by
    rw [← hwd]
    exact (Units.map (constantCoeff (σ := X) (R := ℂ)).toMonoidHom Wc).ne_zero
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hd0 (by rw [hd]; simp)
  have hWmul : ((W₀ / Cu : (MvPowerSeries Y (valRingCp p))ˣ) : MvPowerSeries Y (valRingCp p)) *
      C (u₀ : valRingCp p) = (W₀ : MvPowerSeries Y (valRingCp p)) :=
    congrArg Units.val (div_mul_cancel W₀ Cu)
  refine ⟨W₀ / Cu, ?_, ?_⟩
  · have hunit : IsUnit (C (σ := X) (ιₚ d)) :=
      (isUnit_iff_ne_zero.mpr ((map_ne_zero ιₚ).mpr hd0)).map C
    apply hunit.mul_left_inj.mp
    have hA := congrArg P hWmul
    rw [map_mul, coordinatePullback_C, hu] at hA
    have hB : ((G / F : (MvPowerSeries X ℂ)ˣ) : MvPowerSeries X ℂ) * C d =
        (Wc : MvPowerSeries X ℂ) := by
      rw [hfr, ← hwd]
      exact congrArg Units.val (div_mul_cancel Wc _)
    have hB' := congrArg I hB
    rw [map_mul] at hB'
    change I _ * MvPowerSeries.map ιₚ (C d) = _ at hB'
    rw [MvPowerSeries.map_C] at hB'
    exact hA.trans (h2.trans hB'.symm)
  · intro z φ hφ hfac hθ hη
    have hzz : LandsIn (e z) ((L.mul N.inv).opens (i,j)) :=
      landsIn_inf.mpr ⟨(H.hasFieldCoords z i).1.2 hθ.isUnit, (K.hasFieldCoords z j).1.2 hη.isUnit⟩
    have h1 := hw.1.1 (i,j) (CommRingCat.ofHom ιₚ) (e z) hzz
    have h3 := hw.1.1 (i,j) (CommRingCat.ofHom φ) M.integralPoint hr
    change g _ (specMap ιₚ ≫ e z) = ιₚ (g _ (e z)) at h1
    change g _ (specMap φ ≫ M.integralPoint) = φ (W₀ : MvPowerSeries Y (valRingCp p)) at h3
    have hv := hcθ i j z hθ hη
    change g _ (e z) = _ at hv
    simp only [sub_self, zero_div, Complex.exp_zero, mul_one] at hv
    have hW₀ : φ (W₀ : MvPowerSeries Y (valRingCp p)) = ιₚ (c * η z j / θ z i) := by
      rw [← h3, ← hfac, h1, hv]
    have hm := congrArg φ hWmul
    rw [map_mul, hφ, hu, hW₀, hd] at hm
    have hne : ιₚ (c * η 0 j / θ 0 i) ≠ 0 := by
      rw [← hd]
      exact (map_ne_zero ιₚ).mpr hd0
    rw [eq_div_of_mul_eq hne hm, ← map_div₀]
    congr 1
    field_simp

end General

section CM

variable {X : Type} [Fintype X]

/-- Two independent marked Lie vectors are added after diagonal multiplication. -/
private def rowMap (a b : X → ℂ) : (Fin 2 × X → ℂ) →L[ℂ] (X → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ a i • ContinuousLinearMap.proj (0,i) +
    b i • ContinuousLinearMap.proj (1,i)

private theorem map_pull₂ {R K : Type} [CommRing R] [CommRing K] (h : R →+* K)
    (a b : X → R) (G : MvPowerSeries X R) :
    MvPowerSeries.map h (pull ![a,b] G) = pull ![h ∘ a,h ∘ b] (MvPowerSeries.map h G) := by
  have hs : HasSubst (fun x ↦ ∑ t : Fin 2, ![a,b] t x • (MvPowerSeries.X (t,x) : MvPowerSeries (Fin 2 × X) R)) :=
    hasSubst_of_constantCoeff_zero (by simp)
  rw [pull, pull, substAlgHom_apply, substAlgHom_apply, MvPowerSeries.map_subst hs]
  congr 1
  funext j
  simp [Fin.sum_univ_two, smul_eq_C_mul, Function.comp_def]

private theorem form_row_apply (q : ℕ) (a b : X → ℂ) (z w : Fin 2 × X → ℂ) :
    pullForm (rowMap a b) (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm X)) z w =
      ∑ j, star ((q : ℂ) * (a j * z (0,j) + b j * z (1,j))) *
        ((q : ℂ) * (a j * w (0,j) + b j * w (1,j))) := by
  change (∑ j, star (q • (a j * z (0,j) + b j * z (1,j))) *
      (q • (a j * w (0,j) + b j * w (1,j)))) = _
  simp only [nsmul_eq_mul]

private theorem ReadsNormalizedCoord.row' {g : (X → ℂ) → ℂ} {F : (MvPowerSeries X ℂ)ˣ}
    {t : X → ℂ} (hF : ReadsNormalizedCoord g t F) (a b : X → ℂ) :
    ReadsNormalizedCoord (g ∘ rowMap a b) (fun u ↦ t u.2) (Units.map (pull ![a,b]).toMonoidHom F) := by
  intro v
  have hl : alongLine v (pull ![a,b] (F : MvPowerSeries X ℂ)) =
      alongLine (rowMap a b v) (F : MvPowerSeries X ℂ) := by
    have hv : HasSubst (fun i : Fin 2 × X ↦ linearSeries fun _ : Unit ↦ v i) :=
      hasSubst_of_constantCoeff_zero (by simp [linearSeries])
    rw [alongLine_eq_subst, alongLine_eq_subst, pull, substAlgHom_apply,
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp)) hv]
    congr 1
    funext x
    rw [← coe_substAlgHom hv, map_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_smul, substAlgHom_apply, subst_X hv]
    simp [rowMap, linearSeries, add_smul, smul_smul]
  change alongLine v (pull _ _) = _
  rw [hl,hF]
  congr 1
  funext c
  simp only [Function.comp_apply, map_zero]
  congr 2
  ext i
  change c * (t i * (a i * v (0,i) + b i * v (1,i))) =
    a i * (c * (t i * v (0,i))) + b i * (c * (t i * v (1,i)))
  ring

private theorem ReadsNormalizedCoord.mul' {g h : (X → ℂ) → ℂ} {t : X → ℂ}
    {F G : (MvPowerSeries X ℂ)ˣ} (hF : ReadsNormalizedCoord g t F) (hG : ReadsNormalizedCoord h t G)
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) :
    ReadsNormalizedCoord (g * h) t (F * G) := by
  intro v
  change alongLine v ((F : MvPowerSeries X ℂ) * G) = _
  rw [map_mul, hF, hG]
  let path (c : ℂ) := c • (t * v)
  have hp : Differentiable ℂ path := by dsimp [path]; fun_prop
  have hg' : AnalyticAt ℂ (fun c ↦ g (path c) / g 0) 0 := ((hg.comp hp).analyticAt 0).div_const
  have hh' : AnalyticAt ℂ (fun c ↦ h (path c) / h 0) 0 := ((hh.comp hp).analyticAt 0).div_const
  simpa [path, mul_div_mul_comm] using (taylorAtZero_mul hg' hh').symm

private theorem ratio_triple' {G : Type} [CommGroup G] (a b c d e f : G) :
    (a / (b * c)) / (d / (e * f)) = (a * e * f) / (d * b * c) := by
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {E n O ι Y : Type}
    [Field E] [CMType E] [Fintype n] [Fintype Y] [CommRing O] [ValuativeArc O]
    {A T : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [IsAbelianScheme T] [ModuleObj (𝓞 E) A]
    {U : Uniformisation A (InfinitePlace E × n → ℂ)}
    {V : Uniformisation T (Fin 2 × (InfinitePlace E × n) → ℂ)}
    {N : LineBundle A.left ι} {χ : (InfinitePlace E × n → ℂ) → ℂ}
    {θ : (InfinitePlace E × n → ℂ) → ι → ℂ} {q : ℕ} {t : InfinitePlace E × n → ℂ}

private abbrev axis (a : 𝓞 E) (i : InfinitePlace E × n) := Φ i.1 (a : E)

/-- The Lie vector `a • z₀ + c • z₁` of a point `z = (z₀, z₁)` of the product, for two CM
integers `a`, `c` acting through the CM type. -/
def cmRow (a c : 𝓞 E) (z : Fin 2 × (InfinitePlace E × n) → ℂ) : InfinitePlace E × n → ℂ :=
  cmActionFock E n a (fun i ↦ z (0,i)) + cmActionFock E n c (fun i ↦ z (1,i))

omit [Fintype n] in
/-- `cmRow` on a pair of vectors written as one vector on the product index. -/
theorem cmRow_pair (a c : 𝓞 E) (u v : InfinitePlace E × n → ℂ) :
    cmRow a c (fun k : Fin 2 × (InfinitePlace E × n) ↦ if k.1 = 0 then u k.2 else v k.2) =
      cmActionFock E n a u + cmActionFock E n c v := by
  simp [cmRow]

omit [Fintype n] in
/-- A natural number acts on the Lie algebra by the scalar multiplication. -/
theorem cmActionFock_natCast (m : ℕ) (u : InfinitePlace E × n → ℂ) :
    cmActionFock E n (m : 𝓞 E) u = m • u := by
  ext x
  simp [nsmul_eq_mul]

set_option maxHeartbeats 500000 in
/-- **The value of the integral Rosati unit.** The integral unit whose pullback is the Rosati
quotient of the frame series takes, at every ring homomorphism `φ` through which the complex point
of `z` factors after base change, the value `ιₚ` of the quotient of six theta values at `z`. -/
theorem rosati_value_of_pairing
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (M : MatchedFormalPoint (atGeneric V.expMap) (fun u ↦ t u.2) p Y) (x y : T ⟶ A)
    (hx : ∀ z, V.expMap z ≫ x = U.expMap (fun i ↦ z (0,i)))
    (hy : ∀ z, V.expMap z ≫ y = U.expMap (fun i ↦ z (1,i)))
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E n b z) = b • U.expMap z)
    (b : 𝓞 E) (hclass : N.picClass.pairing (b • x) y = N.picClass.pairing x (star b • y))
    (i : ι) (hi : θ 0 i ≠ 0)
    (hc : ∀ a c : 𝓞 E, LandsIn M.complexPoint ((a • x + c • y).left ⁻¹ᵁ N.opens i))
    (hr : ∀ a c : 𝓞 E, LandsIn M.integralPoint ((a • x + c • y).left ⁻¹ᵁ N.opens i))
    (F : (MvPowerSeries (InfinitePlace E × n) ℂ)ˣ) (hF : ReadsNormalizedCoord (fun z ↦ θ z i) t F) :
    let f := Units.map (MvPowerSeries.map (σ := InfinitePlace E × n) ιₚ) F
    ∃ W : (MvPowerSeries Y (valRingCp p))ˣ,
      coordinatePullback M.param M.centered (W : MvPowerSeries Y (valRingCp p)) =
        ((poincare f (ιₚ ∘ axis (n := n) b) 1 / poincare f 1 (ιₚ ∘ axis (star b)) :
          (MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ_[p])ˣ) :
          MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ_[p]) ∧
      ∀ (z : Fin 2 × (InfinitePlace E × n) → ℂ) (φ : MvPowerSeries Y (valRingCp p) →+* ℂ_[p]),
        (∀ c : valRingCp p, φ (MvPowerSeries.C c) = (c : ℂ_[p])) →
        specMap ιₚ ≫ atGeneric V.expMap z = specMap φ ≫ M.integralPoint →
        θ (cmRow b 1 z) i ≠ 0 → θ (cmRow 1 0 z) i ≠ 0 → θ (cmRow 0 (star b) z) i ≠ 0 →
        θ (cmRow 1 (star b) z) i ≠ 0 → θ (cmRow b 0 z) i ≠ 0 → θ (cmRow 0 1 z) i ≠ 0 →
        φ (W : MvPowerSeries Y (valRingCp p)) =
          ιₚ ((θ (cmRow b 1 z) i * θ (cmRow 1 0 z) i * θ (cmRow 0 (star b) z) i) /
              (θ (cmRow 1 (star b) z) i * θ (cmRow b 0 z) i * θ (cmRow 0 1 z) i)) := by
  let D (a c : 𝓞 E) := rowMap (axis (n := n) a) (axis c)
  let d (a c : 𝓞 E) := a • x + c • y
  have hD (a c : 𝓞 E) (z) : cmRow a c z = D a c z := rfl
  have heq (a c : 𝓞 E) (z) : U.expMap (D a c z) = V.expMap z ≫ d a c := by
    change U.expMap ((cmActionFock E n a) (fun i ↦ z (0,i)) +
      (cmActionFock E n c) (fun i ↦ z (1,i))) = _
    simp [d, map_add, he, comp_add, ModuleObj.comp_smul, hx, hy]
  have hrow (a c : 𝓞 E) := H.pull (D a c) (f := (d a c).left) (e' := atGeneric V.expMap)
    (fun z ↦ by simp [atGeneric, heq, ← Over.comp_left]) (fun l (hl : l ∈ V.lattice) ↦
      (U.eq_zero_iff _).mpr (by rw [heq, (V.eq_zero_iff _).mp hl]; simpa using (heq a c 0).symm))
  let B : ThetaTori.LatticeForm U.lattice := pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E × n → ℂ)) (fockForm (InfinitePlace E × n))
  let B₁ := pullForm (D 1 (star b)) B + pullForm (D b 0) B + pullForm (D 0 1) B
  have hform : pullForm (D b 1) B + pullForm (D 1 0) B + pullForm (D 0 (star b)) B = B₁ := by
    apply ContinuousLinearMap.ext
    intro z
    apply ContinuousLinearMap.ext
    intro w
    simp only [B₁, B, D, _root_.add_apply, form_row_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [axis, coe_star_ringOfIntegers, map_star_complex, mul_add, add_mul]
    ring
  let L₁ := ((N.pull (d 1 (star b)).left).mul (N.pull (d b 0).left)).mul (N.pull (d 0 1).left)
  let L₂ := ((N.pull (d b 1).left).mul (N.pull (d 1 0).left)).mul (N.pull (d 0 (star b)).left)
  have hcls : L₁.picClass = L₂.picClass := by
    simp only [L₁, L₂, LineBundle.picClass_mul, ← Pic.pull_picClass]
    simp only [Pic.pairing, Pic.atPoint] at hclass
    simp only [d, zero_smul, one_smul, zero_add, add_zero]
    linear_combination (norm := module) -hclass
  let H₁ := ((hrow 1 (star b)).mul (hrow b 0)).mul (hrow 0 1)
  let H₂ := ((hrow b 1).mul (hrow 1 0)).mul (hrow 0 (star b))
  let S (a c : 𝓞 E) := Units.map (pull ![axis (n := n) a, axis c]).toMonoidHom F
  have hread (a c : 𝓞 E) := hF.row' (axis (n := n) a) (axis c)
  have diff (a c : 𝓞 E) : Differentiable ℂ (fun z ↦ θ (D a c z) i) :=
    (H.mem_thetaSpace i).1.comp (D a c).differentiable
  have hr₁ := ((hread 1 (star b)).mul' (hread b 0) (diff _ _) (diff _ _)).mul' (hread 0 1)
    ((diff _ _).mul (diff _ _)) (diff _ _)
  have hr₂ := ((hread b 1).mul' (hread 1 0) (diff _ _) (diff _ _)).mul' (hread 0 (star b))
    ((diff _ _).mul (diff _ _)) (diff _ _)
  have HH : HasThetaCoords V.lattice (atGeneric V.expMap) L₂ B₁ _ _ := hform ▸ H₂
  obtain ⟨W, hW, hval⟩ := M.exists_ratio_value H₁ HH V.holomorphicAt V.atGeneric_add_of_mem hcls
    ((i,i),i) ((i,i),i)
    (by simpa using mul_ne_zero (mul_ne_zero hi hi) hi)
    (by simpa using mul_ne_zero (mul_ne_zero hi hi) hi)
    (landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hc _ _,hc _ _⟩,hc _ _⟩,
      landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hc _ _,hc _ _⟩,hc _ _⟩⟩)
    (landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hr _ _,hr _ _⟩,hr _ _⟩,
      landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hr _ _,hr _ _⟩,hr _ _⟩⟩)
    _ _ hr₁ hr₂
  let I := (MvPowerSeries.map (σ := Fin 2 × (InfinitePlace E × n)) ιₚ).toMonoidHom
  let f := Units.map (MvPowerSeries.map (σ := InfinitePlace E × n) ιₚ).toMonoidHom F
  let s' (a c : 𝓞 E) := Units.map (pull ![ιₚ ∘ axis (n := n) a,ιₚ ∘ axis c]).toMonoidHom f
  have hm (a c : 𝓞 E) : Units.map I (S a c) = s' a c := by
    apply Units.ext
    exact map_pull₂ ιₚ (axis a) (axis c) (F : MvPowerSeries (InfinitePlace E × n) ℂ)
  have hh : Units.map I ((S b 1 * S 1 0 * S 0 (star b)) / (S 1 (star b) * S b 0 * S 0 1)) =
      (s' b 1 * s' 1 0 * s' 0 (star b)) / (s' 1 (star b) * s' b 0 * s' 0 1) := by
    rw [map_div, map_mul, map_mul, map_mul, map_mul]
    simp_rw [hm]
  have h1 : (ιₚ ∘ axis (n := n) (1 : 𝓞 E)) = 1 := by ext; simp [axis]
  have h0 : (ιₚ ∘ axis (n := n) (0 : 𝓞 E)) = 0 := by ext; simp [axis]
  have hratio : poincare f (ιₚ ∘ axis b) 1 / poincare f 1 (ιₚ ∘ axis (star b)) =
      (s' b 1 * s' 1 0 * s' 0 (star b)) / (s' 1 (star b) * s' b 0 * s' 0 1) := by
    dsimp only [s']
    rw [h1, h0]
    exact ratio_triple' ..
  change ∃ W : (MvPowerSeries Y (valRingCp p))ˣ,
    coordinatePullback M.param M.centered (W : MvPowerSeries Y (valRingCp p)) =
      ((poincare f (ιₚ ∘ axis (n := n) b) 1 / poincare f 1 (ιₚ ∘ axis (star b)) :
        (MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ_[p])ˣ) :
        MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ_[p]) ∧ _
  refine ⟨W, ?_, ?_⟩
  · rw [hW, hratio, ← hh]
    rfl
  · intro z φ hφ hfac n1 n2 n3 n4 n5 n6
    rw [hD] at n1 n2 n3 n4 n5 n6
    have h0 (a c : 𝓞 E) : D a c 0 = 0 := map_zero _
    have hv := hval z φ hφ hfac (mul_ne_zero (mul_ne_zero n4 n5) n6)
      (mul_ne_zero (mul_ne_zero n1 n2) n3)
    simp only [Function.comp_apply, h0] at hv
    rw [hv]
    simp only [hD]
    refine congrArg ιₚ ?_
    field_simp

omit [Fintype n] in
/-- A ring homomorphism from `ℂ` does not send a number different from `1` to `1`. -/
theorem padicPlace_ne_one {c : ℂ} (hc : c ≠ 1) : (ιₚ c : ℂ_[p]) ≠ 1 :=
  fun h ↦ hc ((ιₚ (p := p)).injective (h.trans (map_one _).symm))

private theorem weil_ratio (x1 x2 a1 a2 e1 e2 t0 tu tv : ℂ) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0)
    (h3 : a1 ≠ 0) (h4 : a2 ≠ 0) (h6 : e2 ≠ 0) (h7 : t0 ≠ 0) (h8 : tu ≠ 0)
    (h9 : tv ≠ 0) :
    ((x1 * (e1 * a1) * tv) * tu * (x2 * a2 * t0)) /
      ((x2 * (e2 * a2) * tu) * (x1 * a1 * t0) * tv) = e1 / e2 := by
  field_simp

/-- **The Weil pairing as a value of the integral Rosati unit.** For multiplication by a natural
number `m`, the integral unit whose pullback is the Rosati quotient takes, at a ring homomorphism
`φ` through which the complex point of a pair `(u, v)` of lifts of `m`-torsion points factors, the
value `ιₚ (exp (B (m • u) v - B (m • v) u))`. The pair is written as the vector
`fun k ↦ if k.1 = 0 then u k.2 else v k.2` on the product index. -/
theorem torsion_pairing_value
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (M : MatchedFormalPoint (atGeneric V.expMap) (fun u ↦ t u.2) p Y) (x y : T ⟶ A)
    (hx : ∀ z, V.expMap z ≫ x = U.expMap (fun i ↦ z (0,i)))
    (hy : ∀ z, V.expMap z ≫ y = U.expMap (fun i ↦ z (1,i)))
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E n b z) = b • U.expMap z)
    (m : ℕ) (hclass : N.picClass.pairing ((m : 𝓞 E) • x) y =
      N.picClass.pairing x ((m : 𝓞 E) • y))
    (i : ι) (hi : θ 0 i ≠ 0)
    (hc : ∀ a c : 𝓞 E, LandsIn M.complexPoint ((a • x + c • y).left ⁻¹ᵁ N.opens i))
    (hr : ∀ a c : 𝓞 E, LandsIn M.integralPoint ((a • x + c • y).left ⁻¹ᵁ N.opens i))
    (F : (MvPowerSeries (InfinitePlace E × n) ℂ)ˣ) (hF : ReadsNormalizedCoord (fun z ↦ θ z i) t F) :
    let f := Units.map (MvPowerSeries.map (σ := InfinitePlace E × n) ιₚ) F
    let B : ThetaTori.LatticeForm U.lattice :=
      pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E × n → ℂ))
        (fockForm (InfinitePlace E × n))
    ∃ W : (MvPowerSeries Y (valRingCp p))ˣ,
      coordinatePullback M.param M.centered (W : MvPowerSeries Y (valRingCp p)) =
        ((poincare f (fun _ ↦ (m : ℂ_[p])) 1 / poincare f 1 (fun _ ↦ (m : ℂ_[p])) :
          (MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ_[p])ˣ) :
          MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ_[p]) ∧
      ∀ (u v : InfinitePlace E × n → ℂ) (φ : MvPowerSeries Y (valRingCp p) →+* ℂ_[p]),
        (∀ c : valRingCp p, φ (MvPowerSeries.C c) = (c : ℂ_[p])) →
        m • u ∈ U.lattice → m • v ∈ U.lattice →
        specMap ιₚ ≫ atGeneric V.expMap
            (fun k : Fin 2 × (InfinitePlace E × n) ↦ if k.1 = 0 then u k.2 else v k.2) =
          specMap φ ≫ M.integralPoint →
        θ u i ≠ 0 → θ v i ≠ 0 →
        φ (W : MvPowerSeries Y (valRingCp p)) =
          ιₚ (Complex.exp (B (m • u) v - B (m • v) u)) := by
  intro f B
  have hstar : star ((m : ℕ) : 𝓞 E) = m := star_natCast m
  have hax : (ιₚ ∘ axis (n := n) ((m : ℕ) : 𝓞 E)) = fun _ ↦ (m : ℂ_[p]) := by
    ext
    simp [axis]
  have hB := rosati_value_of_pairing H M x y hx hy he (m : 𝓞 E) (by rw [hstar]; exact hclass)
    i hi hc hr F hF
  dsimp only at hB
  rw [hstar, hax] at hB
  obtain ⟨W, hW, hval⟩ := hB
  refine ⟨W, hW, ?_⟩
  intro u v φ hφ hu hv hfac hθu hθv
  have hpair (a c : 𝓞 E) := cmRow_pair (n := n) a c u v
  have hval' := hval (fun k : Fin 2 × (InfinitePlace E × n) ↦ if k.1 = 0 then u k.2 else v k.2)
    φ hφ hfac
  generalize (fun k : Fin 2 × (InfinitePlace E × n) ↦ if k.1 = 0 then u k.2 else v k.2) = z
    at hpair hval'
  have e1 : cmRow (m : 𝓞 E) 1 z = v + m • u := by
    simp [hpair, add_comm]
  have e2 : cmRow (1 : 𝓞 E) 0 z = u := by simp [hpair]
  have e3 : cmRow (0 : 𝓞 E) (m : 𝓞 E) z = m • v := by simp [hpair]
  have e4 : cmRow (1 : 𝓞 E) (m : 𝓞 E) z = u + m • v := by simp [hpair]
  have e5 : cmRow (m : 𝓞 E) 0 z = m • u := by simp [hpair]
  have e6 : cmRow (0 : 𝓞 E) 1 z = v := by simp [hpair]
  have fe (l : InfinitePlace E × n → ℂ) (hl : l ∈ U.lattice) (w : InfinitePlace E × n → ℂ) :
      θ (w + l) i = χ l * Complex.exp (B l w + B l l / 2) * θ w i :=
    apply_add_of_mem_thetaSpace (H.mem_thetaSpace i) hl w
  have t1 := fe (m • u) hu v
  have t5 := fe (m • u) hu 0
  have t4 := fe (m • v) hv u
  have t3 := fe (m • v) hv 0
  simp only [map_zero, zero_add] at t3 t5
  rw [Complex.exp_add] at t1 t4
  have hχ1 : χ (m • u) ≠ 0 := H.isAppellHumbert.ne_zero hu
  have hχ2 : χ (m • v) ≠ 0 := H.isAppellHumbert.ne_zero hv
  rw [e1, e2, e3, e4, e5, e6, t1, t3, t4, t5] at hval'
  have h := hval'
    (mul_ne_zero (mul_ne_zero hχ1 (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))) hθv)
    hθu
    (mul_ne_zero (mul_ne_zero hχ2 (Complex.exp_ne_zero _)) hi)
    (mul_ne_zero (mul_ne_zero hχ2 (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))) hθu)
    (mul_ne_zero (mul_ne_zero hχ1 (Complex.exp_ne_zero _)) hi)
    hθv
  rw [h, Complex.exp_sub]
  exact congrArg ιₚ (weil_ratio _ _ _ _ _ _ _ _ _ hχ1 hχ2 (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hi hθu hθv)

/-- The value of `torsion_pairing_value`, together with its consequence that the value is not `1`
when the Weil pairing `exp (B (m • u) v - B (m • v) u)` of the two torsion points is not `1`. -/
theorem torsion_pairing_value_ne_one
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (M : MatchedFormalPoint (atGeneric V.expMap) (fun u ↦ t u.2) p Y) (x y : T ⟶ A)
    (hx : ∀ z, V.expMap z ≫ x = U.expMap (fun i ↦ z (0,i)))
    (hy : ∀ z, V.expMap z ≫ y = U.expMap (fun i ↦ z (1,i)))
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E n b z) = b • U.expMap z)
    (m : ℕ) (hclass : N.picClass.pairing ((m : 𝓞 E) • x) y =
      N.picClass.pairing x ((m : 𝓞 E) • y))
    (i : ι) (hi : θ 0 i ≠ 0)
    (hc : ∀ a c : 𝓞 E, LandsIn M.complexPoint ((a • x + c • y).left ⁻¹ᵁ N.opens i))
    (hr : ∀ a c : 𝓞 E, LandsIn M.integralPoint ((a • x + c • y).left ⁻¹ᵁ N.opens i))
    (F : (MvPowerSeries (InfinitePlace E × n) ℂ)ˣ) (hF : ReadsNormalizedCoord (fun z ↦ θ z i) t F) :
    let f := Units.map (MvPowerSeries.map (σ := InfinitePlace E × n) ιₚ) F
    let B : ThetaTori.LatticeForm U.lattice :=
      pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E × n → ℂ))
        (fockForm (InfinitePlace E × n))
    ∃ W : (MvPowerSeries Y (valRingCp p))ˣ,
      coordinatePullback M.param M.centered (W : MvPowerSeries Y (valRingCp p)) =
        ((poincare f (fun _ ↦ (m : ℂ_[p])) 1 / poincare f 1 (fun _ ↦ (m : ℂ_[p])) :
          (MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ_[p])ˣ) :
          MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ_[p]) ∧
      ∀ (u v : InfinitePlace E × n → ℂ) (φ : MvPowerSeries Y (valRingCp p) →+* ℂ_[p]),
        (∀ c : valRingCp p, φ (MvPowerSeries.C c) = (c : ℂ_[p])) →
        m • u ∈ U.lattice → m • v ∈ U.lattice →
        specMap ιₚ ≫ atGeneric V.expMap
            (fun k : Fin 2 × (InfinitePlace E × n) ↦ if k.1 = 0 then u k.2 else v k.2) =
          specMap φ ≫ M.integralPoint →
        θ u i ≠ 0 → θ v i ≠ 0 →
        φ (W : MvPowerSeries Y (valRingCp p)) =
            ιₚ (Complex.exp (B (m • u) v - B (m • v) u)) ∧
          (Complex.exp (B (m • u) v - B (m • v) u) ≠ 1 →
            φ (W : MvPowerSeries Y (valRingCp p)) ≠ 1) := by
  intro f B
  obtain ⟨W, hW, hval⟩ := torsion_pairing_value H M x y hx hy he m hclass i hi hc hr F hF
  refine ⟨W, hW, fun u v φ hφ hu hv hfac hθu hθv ↦ ?_⟩
  have h := hval u v φ hφ hu hv hfac hθu hθv
  exact ⟨h, fun hne ↦ h ▸ padicPlace_ne_one hne⟩

end CM

end New.MarkedFrame
