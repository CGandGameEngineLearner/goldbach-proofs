import New.Derivatives.Vacuum.MarkedThetaSymmetry
import New.Derivatives.Vacuum.PhysicalThetaTransport

/-! # Reading the integral Poincaré isomorphism on a pair of marked formal points -/

noncomputable section

set_option maxHeartbeats 250000

namespace New.MarkedFrame
open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries Space Variety

variable {X : Type} [Fintype X]

/-- Two independent marked Lie vectors are added after diagonal multiplication. -/
private def rowMap (a b : X → ℂ) : (Fin 2 × X → ℂ) →L[ℂ] (X → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ a i • ContinuousLinearMap.proj (0,i) +
    b i • ContinuousLinearMap.proj (1,i)

private theorem map_pull {R K : Type} [CommRing R] [CommRing K] (h : R →+* K)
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

private theorem ReadsNormalizedCoord.row {g : (X → ℂ) → ℂ} {F : (MvPowerSeries X ℂ)ˣ}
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

private theorem ReadsNormalizedCoord.mul {g h : (X → ℂ) → ℂ} {t : X → ℂ}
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

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {E n O ι Y : Type}
    [Field E] [CMType E] [Fintype n] [Fintype Y] [CommRing O] [ValuativeArc O]
    {A T : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [IsAbelianScheme T] [ModuleObj (𝓞 E) A]
    {U : Uniformisation A (InfinitePlace E × n → ℂ)}
    {V : Uniformisation T (Fin 2 × (InfinitePlace E × n) → ℂ)}
    {N : LineBundle A.left ι} {χ : (InfinitePlace E × n → ℂ) → ℂ}
    {θ : (InfinitePlace E × n → ℂ) → ι → ℂ} {q : ℕ} {t : InfinitePlace E × n → ℂ}

private abbrev axis (a : 𝓞 E) (i : InfinitePlace E × n) := Φ i.1 (a : E)

private theorem ratio_triple {G : Type} [CommGroup G] (a b c d e f : G) :
    (a / (b * c)) / (d / (e * f)) = (a * e * f) / (d * b * c) := by
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The Picard pairing at the two projections identifies the actual tensor
products of the three pulled integral lines. Their equal Hermitian forms
cancel in the Appell–Humbert coordinates, leaving the two-variable Rosati unit. -/
theorem rosati_unitMem_of_pairing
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
    (SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent).unitMem
      (poincare f (ιₚ ∘ axis (n := n) b) 1 / poincare f 1 (ιₚ ∘ axis (star b))) := by
  let D (a c : 𝓞 E) := rowMap (axis (n := n) a) (axis c)
  let d (a c : 𝓞 E) := a • x + c • y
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
  have hread (a c : 𝓞 E) := hF.row (axis (n := n) a) (axis c)
  have diff (a c : 𝓞 E) : Differentiable ℂ (fun z ↦ θ (D a c z) i) :=
    (H.mem_thetaSpace i).1.comp (D a c).differentiable
  have hr₁ := ((hread 1 (star b)).mul (hread b 0) (diff _ _) (diff _ _)).mul (hread 0 1)
    ((diff _ _).mul (diff _ _)) (diff _ _)
  have hr₂ := ((hread b 1).mul (hread 1 0) (diff _ _) (diff _ _)).mul (hread 0 (star b))
    ((diff _ _).mul (diff _ _)) (diff _ _)
  have HH : HasThetaCoords V.lattice (atGeneric V.expMap) L₂ B₁ _ _ := hform ▸ H₂
  have hh : (SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent).unitMem
      (Units.map (MvPowerSeries.map (σ := Fin 2 × (InfinitePlace E × n)) ιₚ)
        ((S b 1 * S 1 0 * S 0 (star b)) / (S 1 (star b) * S b 0 * S 0 1))) := M.ratio_unitMem H₁ HH V.holomorphicAt V.atGeneric_add_of_mem hcls ((i,i),i) ((i,i),i)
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
    exact map_pull ιₚ (axis a) (axis c) (F : MvPowerSeries (InfinitePlace E × n) ℂ)
  change (SmoothChart.ofGroupLaw _ _ _ _ _).unitMem
    (Units.map I ((S b 1 * S 1 0 * S 0 (star b)) / (S 1 (star b) * S b 0 * S 0 1))) at hh
  rw [map_div, map_mul, map_mul, map_mul, map_mul] at hh
  simp_rw [hm] at hh
  have h1 : (ιₚ ∘ axis (n := n) (1 : 𝓞 E)) = 1 := by ext; simp [axis]
  have h0 : (ιₚ ∘ axis (n := n) (0 : 𝓞 E)) = 0 := by ext; simp [axis]
  have hratio : poincare f (ιₚ ∘ axis b) 1 / poincare f 1 (ιₚ ∘ axis (star b)) =
      (s' b 1 * s' 1 0 * s' 0 (star b)) / (s' 1 (star b) * s' b 0 * s' 0 1) := by
    dsimp only [s']
    rw [h1, h0]
    exact ratio_triple ..
  change (SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent).unitMem
    (poincare f (ιₚ ∘ axis b) 1 / poincare f 1 (ιₚ ∘ axis (star b)))
  rw [hratio]
  exact hh

private theorem cancel_frame_scalar {G : Type} [CommGroup G] (a b c d e f u : G) :
    ((a / u) / ((b / u) * (c / u))) / ((d / u) / ((e / u) * (f / u))) =
      (a / (b * c)) / (d / (e * f)) := by
  rw [ratio_triple, ratio_triple]
  simp only [div_mul_div_comm, div_div_div_cancel_right]

private theorem rosati_div_const {R : Type} [CommRing R] (F : (MvPowerSeries X R)ˣ)
    (c : Rˣ) (a b : X → R) :
    let G := F / Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c
    poincare G a 1 / poincare G 1 b = poincare F a 1 / poincare F 1 b := by
  let v := Units.map (MvPowerSeries.C (σ := Fin 2 × X)).toMonoidHom c
  have hp (l : Fin 2 → X → R) : pullUnit l (Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c) = v := by
    apply Units.ext
    change pull l (MvPowerSeries.C (c : R)) = MvPowerSeries.C (c : R)
    rw [pull, substAlgHom_apply, subst_C]
  dsimp only
  simp only [poincare, map_div, hp]
  exact cancel_frame_scalar ..

/-- The Rosati quotient is insensitive to the possibly nonintegral scalar
used to normalize the analytic coordinate at zero. -/
theorem rosati_unitMem_of_pairing_raw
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
    (G : (MvPowerSeries (InfinitePlace E × n) ℂ)ˣ)
    (hG : ∀ v, alongLine v (G : MvPowerSeries (InfinitePlace E × n) ℂ) =
      taylorAtZero (fun c : ℂ ↦ θ (c • (t * v)) i)) :
    let f := Units.map (MvPowerSeries.map (σ := InfinitePlace E × n) ιₚ).toMonoidHom G
    (SmoothChart.maximal p _).unitMem
      (poincare f (ιₚ ∘ axis (n := n) b) 1 / poincare f 1 (ιₚ ∘ axis (star b))) := by
  let d := Units.mk0 (θ 0 i) hi
  let c := Units.map (MvPowerSeries.C (σ := InfinitePlace E × n)).toMonoidHom d
  let I := (MvPowerSeries.map (σ := InfinitePlace E × n) ιₚ).toMonoidHom
  have hread := readsNormalizedCoord_div_const (differentiable_of_mem_thetaSpace (H.mem_thetaSpace i)) hi G hG
  have h := rosati_unitMem_of_pairing H M x y hx hy he b hclass i hi hc hr (G / c) hread
  change (SmoothChart.ofGroupLaw _ _ _ _ _).unitMem
    (poincare (Units.map I (G / c)) _ 1 / poincare (Units.map I (G / c)) 1 _) at h
  have hc' : Units.map I c =
      Units.map (MvPowerSeries.C (σ := InfinitePlace E × n)).toMonoidHom (Units.map ιₚ.toMonoidHom d) := by
    apply Units.ext
    exact MvPowerSeries.map_C ..
  rw [map_div, hc', rosati_div_const] at h
  exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩

/-! ### Complex conjugation of cubical and Rosati frame ratios along conjugate formal points -/

private theorem ReadsNormalizedCoord.pow {g : (X → ℂ) → ℂ} {t : X → ℂ} {F : (MvPowerSeries X ℂ)ˣ}
    (hF : ReadsNormalizedCoord g t F) (hg : Differentiable ℂ g) (m : ℕ) :
    ReadsNormalizedCoord (fun z ↦ g z ^ m) t (F ^ m) := by
  induction m with
  | zero =>
    intro v
    simp [alongLine]
  | succ m ih =>
    simpa only [pow_succ, Pi.mul_def] using ih.mul hF (hg.pow m) hg

/-- **Conjugation of the `q`-th cubical power relation along conjugate complex formal points:**
given two complex uniformisations `(U, H)` and `(U', H')` of the SAME abelian-scheme line bundle `N`
satisfying `(N.pow (q ^ 2)).picClass = (N.pull (q • 𝟙 A).left).picClass` and two `σ`-conjugate
origin formal points `(x, x')`, the normalized origin frame germs `(F, F')` satisfy
`F ^ (q ^ 2) = g * rescale q F`, `F' ^ (q ^ 2) = g' * rescale q F'`, and
`g.map σ = g'.rename eqv.symm`. -/
theorem cubical_map_eq_rename_of_conjugate_formalPoints
    {X X' O ι : Type} [Fintype X] [Fintype X'] [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {U' : Uniformisation A (X' → ℂ)}
    {N : LineBundle A.left ι}
    {B : ThetaTori.LatticeForm U.lattice} {B' : ThetaTori.LatticeForm U'.lattice}
    {χ : (X → ℂ) → ℂ} {θ : (X → ℂ) → ι → ℂ}
    {χ' : (X' → ℂ) → ℂ} {θ' : (X' → ℂ) → ι → ℂ}
    {a : X → ℂ} {a' : X' → ℂ}
    (σ : ℂ ≃+* ℂ) (eqv : X ≃ X')
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N B χ θ)
    (H' : HasThetaCoords U'.lattice (atGeneric U'.expMap) N B' χ' θ')
    (q : ℕ) (h_cub_pic : (N.pow (q ^ 2)).picClass = (N.pull (q • 𝟙 A).left).picClass)
    (i : ι) (hi : θ 0 i ≠ 0) (hi' : θ' 0 i ≠ 0)
    {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ A.left}
    {x' : Spec (CommRingCat.of (MvPowerSeries X' ℂ)) ⟶ A.left}
    (hx : LandsIn x (((N.pull (q • 𝟙 A).left).mul (N.pow (q ^ 2)).inv).opens (i, fun _ ↦ i)))
    (hx' : LandsIn x' (((N.pull (q • 𝟙 A).left).mul (N.pow (q ^ 2)).inv).opens (i, fun _ ↦ i)))
    (hread : ReadsMarkedGerms (atGeneric U.expMap) a x)
    (hread' : ReadsMarkedGerms (atGeneric U'.expMap) a' x')
    (hconj : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x =
      specMap (MvPowerSeries.rename (R := ℂ) eqv.symm).toRingHom ≫ x')
    (F : (MvPowerSeries X ℂ)ˣ) (hF : ReadsNormalizedCoord (fun z ↦ θ z i) a F)
    (F' : (MvPowerSeries X' ℂ)ˣ) (hF' : ReadsNormalizedCoord (fun z ↦ θ' z i) a' F') :
    ∃ (g : MvPowerSeries X ℂ) (g' : MvPowerSeries X' ℂ),
      (F : MvPowerSeries X ℂ) ^ (q ^ 2) = g * MvPowerSeries.rescale (fun _ ↦ (q : ℂ)) (F : MvPowerSeries X ℂ) ∧
      (F' : MvPowerSeries X' ℂ) ^ (q ^ 2) = g' * MvPowerSeries.rescale (fun _ ↦ (q : ℂ)) (F' : MvPowerSeries X' ℂ) ∧
      g.map (σ : ℂ →+* ℂ) = g'.rename eqv.symm := by
  have hQ_exp (z : X → ℂ) : atGeneric U.expMap ((q • ContinuousLinearMap.id ℂ (X → ℂ)) z) =
      atGeneric U.expMap z ≫ (q • 𝟙 A).left := by
    change atGeneric U.expMap (q • z) = atGeneric U.expMap z ≫ (q • 𝟙 A).left
    have hcomp : U.expMap (q • z) = U.expMap z ≫ (q • 𝟙 A) := by
      rw [map_nsmul, comp_nsmul, Category.comp_id]
    simp only [atGeneric, hcomp, Over.comp_left, Category.assoc]
  have hQ_exp' (z : X' → ℂ) : atGeneric U'.expMap ((q • ContinuousLinearMap.id ℂ (X' → ℂ)) z) =
      atGeneric U'.expMap z ≫ (q • 𝟙 A).left := by
    change atGeneric U'.expMap (q • z) = atGeneric U'.expMap z ≫ (q • 𝟙 A).left
    have hcomp : U'.expMap (q • z) = U'.expMap z ≫ (q • 𝟙 A) := by
      rw [map_nsmul, comp_nsmul, Category.comp_id]
    simp only [atGeneric, hcomp, Over.comp_left, Category.assoc]
  have hpull_lat (l : X → ℂ) (hl : l ∈ U.lattice) :
      (q • ContinuousLinearMap.id ℂ (X → ℂ)) l ∈ U.lattice := U.lattice.nsmul_mem hl q
  have hpull_lat' (l : X' → ℂ) (hl : l ∈ U'.lattice) :
      (q • ContinuousLinearMap.id ℂ (X' → ℂ)) l ∈ U'.lattice := U'.lattice.nsmul_mem hl q
  have hB_pull : pullForm (q • ContinuousLinearMap.id ℂ (X → ℂ)) B = q ^ 2 • B := by
    ext z w
    change B (q • z) (q • w) = q ^ 2 • B z w
    rw [map_nsmul]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_nsmul, sq, mul_smul]
  have hB_pull' : pullForm (q • ContinuousLinearMap.id ℂ (X' → ℂ)) B' = q ^ 2 • B' := by
    ext z w
    change B' (q • z) (q • w) = q ^ 2 • B' z w
    rw [map_nsmul]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_nsmul, sq, mul_smul]
  let H_pull : HasThetaCoords U.lattice (atGeneric U.expMap) (N.pull (q • 𝟙 A).left) (q ^ 2 • B) _ _ :=
    hB_pull ▸ H.pull (q • ContinuousLinearMap.id ℂ _) hQ_exp hpull_lat
  let H_pull' : HasThetaCoords U'.lattice (atGeneric U'.expMap) (N.pull (q • 𝟙 A).left) (q ^ 2 • B') _ _ :=
    hB_pull' ▸ H'.pull (q • ContinuousLinearMap.id ℂ _) hQ_exp' hpull_lat'
  let H_pow := H.pow (q ^ 2)
  let H_pow' := H'.pow (q ^ 2)
  have hF_pull : ReadsNormalizedCoord
      (fun z ↦ θ ((q • ContinuousLinearMap.id ℂ (X → ℂ)) z) i) a (dilate (fun _ ↦ (q : ℂ)) F) := by
    have hq_smul (z : X → ℂ) : (q • ContinuousLinearMap.id ℂ (X → ℂ)) z = (fun _ ↦ (q : ℂ)) * z := by
      ext j; simp [Pi.mul_apply, nsmul_eq_mul]
    simpa only [hq_smul] using hF.dilate (fun _ ↦ (q : ℂ))
  have hF_pull' : ReadsNormalizedCoord
      (fun z ↦ θ' ((q • ContinuousLinearMap.id ℂ (X' → ℂ)) z) i) a' (dilate (fun _ ↦ (q : ℂ)) F') := by
    have hq_smul (z : X' → ℂ) : (q • ContinuousLinearMap.id ℂ (X' → ℂ)) z = (fun _ ↦ (q : ℂ)) * z := by
      ext j; simp [Pi.mul_apply, nsmul_eq_mul]
    simpa only [hq_smul] using hF'.dilate (fun _ ↦ (q : ℂ))
  have hF_pow : ReadsNormalizedCoord (fun z ↦ ∏ _k : Fin (q ^ 2), θ z i) a (F ^ (q ^ 2)) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      hF.pow (differentiable_of_mem_thetaSpace (H.mem_thetaSpace i)) (q ^ 2)
  have hF_pow' : ReadsNormalizedCoord (fun z ↦ ∏ _k : Fin (q ^ 2), θ' z i) a' (F' ^ (q ^ 2)) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      hF'.pow (differentiable_of_mem_thetaSpace (H'.mem_thetaSpace i)) (q ^ 2)
  have hratio := ratio_map_eq_rename_of_conjugate_formalPoints σ eqv
    H_pull H_pow H_pull' H_pow'
    U.holomorphicAt U.atGeneric_add_of_mem U'.holomorphicAt U'.atGeneric_add_of_mem
    h_cub_pic.symm i (fun _ ↦ i)
    (by simpa using hi) (by simpa using fun h ↦ (hi h).elim)
    (by simpa using hi') (by simpa using fun h ↦ (hi' h).elim)
    hx hx' hread hread' hconj
    (dilate (fun _ ↦ (q : ℂ)) F) (F ^ (q ^ 2)) hF_pull hF_pow
    (dilate (fun _ ↦ (q : ℂ)) F') (F' ^ (q ^ 2)) hF_pull' hF_pow'
  refine ⟨((F ^ (q ^ 2) / dilate (fun _ ↦ (q : ℂ)) F : (MvPowerSeries X ℂ)ˣ) : MvPowerSeries X ℂ),
    ((F' ^ (q ^ 2) / dilate (fun _ ↦ (q : ℂ)) F' : (MvPowerSeries X' ℂ)ˣ) : MvPowerSeries X' ℂ),
    ?_, ?_, hratio⟩
  · change ((F ^ (q ^ 2) : (MvPowerSeries X ℂ)ˣ) : MvPowerSeries X ℂ) =
      ((F ^ (q ^ 2) / dilate (fun _ ↦ (q : ℂ)) F * dilate (fun _ ↦ (q : ℂ)) F : (MvPowerSeries X ℂ)ˣ) :
        MvPowerSeries X ℂ)
    rw [div_mul_cancel]
  · change ((F' ^ (q ^ 2) : (MvPowerSeries X' ℂ)ˣ) : MvPowerSeries X' ℂ) =
      ((F' ^ (q ^ 2) / dilate (fun _ ↦ (q : ℂ)) F' * dilate (fun _ ↦ (q : ℂ)) F' : (MvPowerSeries X' ℂ)ˣ) :
        MvPowerSeries X' ℂ)
    rw [div_mul_cancel]

/-- **Conjugation of the Rosati ratio along conjugate complex product formal points:**
given two complex uniformisations `(U, H)` on `(E, Φ)` and `(U', H')` on
`E' = WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding` of the SAME CM abelian scheme `A`
and line bundle `N` with Rosati symmetry `N.picClass.pairing (b • x) y = N.picClass.pairing x (star b • y)`
(`b : 𝓞 E`), conjugate product formal points `(x₂, x₂')` on `T = A × A` automatically conjugate
`poincare F (axis b) 1 / poincare F 1 (axis (star b))` to the target Rosati ratio! -/
theorem rosatiRatio_map_eq_rename_of_conjugate_formalPoints
    {E n O ι : Type} [Field E] [CMType E] [Fintype n]
    [CommRing O] [ValuativeArc O]
    {A T : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [IsAbelianScheme T] [ModuleObj (𝓞 E) A]
    (σ : ℂ ≃+* ℂ)
    {U : Uniformisation A (InfinitePlace E × n → ℂ)}
    {V : Uniformisation T (Fin 2 × (InfinitePlace E × n) → ℂ)}
    {U' : Uniformisation A (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ)}
    {V' : Uniformisation T (Fin 2 × (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n) → ℂ)}
    {N : LineBundle A.left ι}
    {χ : (InfinitePlace E × n → ℂ) → ℂ} {θ : (InfinitePlace E × n → ℂ) → ι → ℂ}
    {χ' : (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ) → ℂ}
    {θ' : (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ) → ι → ℂ}
    {q : ℕ}
    {t : InfinitePlace E × n → ℂ}
    {t' : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (H' : HasThetaCoords U'.lattice (atGeneric U'.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ' θ')
    (x y : T ⟶ A)
    (hx : ∀ z, V.expMap z ≫ x = U.expMap (fun i ↦ z (0, i)))
    (hy : ∀ z, V.expMap z ≫ y = U.expMap (fun i ↦ z (1, i)))
    (hx' : ∀ z, V'.expMap z ≫ x = U'.expMap (fun i ↦ z (0, i)))
    (hy' : ∀ z, V'.expMap z ≫ y = U'.expMap (fun i ↦ z (1, i)))
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E n b z) = b • U.expMap z)
    (he' : ∀ (b : 𝓞 E) z,
      U'.expMap (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) n
        ⟨(b : E), b.2⟩ z) = b • U'.expMap z)
    (b : 𝓞 E) (hclass : N.picClass.pairing (b • x) y = N.picClass.pairing x (star b • y))
    (i : ι) (hi : θ 0 i ≠ 0) (hi' : θ' 0 i ≠ 0)
    {x₂ : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ)) ⟶ T.left}
    {x₂' : Spec (CommRingCat.of (MvPowerSeries
      (Fin 2 × (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n)) ℂ)) ⟶ T.left}
    (hc : ∀ a c : 𝓞 E, LandsIn x₂ ((a • x + c • y).left ⁻¹ᵁ N.opens i))
    (hc' : ∀ a c : 𝓞 E, LandsIn x₂' ((a • x + c • y).left ⁻¹ᵁ N.opens i))
    (hread : ReadsMarkedGerms (atGeneric V.expMap) (fun u ↦ t u.2) x₂)
    (hread' : ReadsMarkedGerms (atGeneric V'.expMap) (fun u ↦ t' u.2) x₂')
    (hconj :
      let e := placeEquivOfRingEquiv E σ
      specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₂ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map id (Prod.map e.symm id))).toRingHom ≫ x₂')
    (F : (MvPowerSeries (InfinitePlace E × n) ℂ)ˣ)
    (hF : ReadsNormalizedCoord (fun z ↦ θ z i) t F)
    (F' : (MvPowerSeries (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n) ℂ)ˣ)
    (hF' : ReadsNormalizedCoord (fun z ↦ θ' z i) t' F') :
    let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
    let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
    let b' : 𝓞 E' := ⟨(b : E), b.2⟩
    let sb' : 𝓞 E' := ⟨((star b : 𝓞 E) : E), (star b).2⟩
    ((poincare F (axis (n := n) b) 1 / poincare F 1 (axis (n := n) (star b)) :
        (MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ)ˣ) :
        MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ).map (σ : ℂ →+* ℂ) =
      ((poincare F' (axis (E := E') (n := n) b') 1 / poincare F' 1 (axis (E := E') (n := n) sb') :
        (MvPowerSeries (Fin 2 × (InfinitePlace E' × n)) ℂ)ˣ) :
        MvPowerSeries (Fin 2 × (InfinitePlace E' × n)) ℂ).rename
        (Prod.map id (Prod.map e.symm id)) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let toO' (a : 𝓞 E) : 𝓞 E' := ⟨(a : E), a.2⟩
  let axis' (a : 𝓞 E) : InfinitePlace E' × n → ℂ := axis (E := E') (n := n) (toO' a)
  let d (a c : 𝓞 E) := a • x + c • y
  let D (a c : 𝓞 E) := rowMap (axis (n := n) a) (axis c)
  let D' (a c : 𝓞 E) := rowMap (axis' a) (axis' c)
  have heq (a c : 𝓞 E) (z) : U.expMap (D a c z) = V.expMap z ≫ d a c := by
    change U.expMap ((cmActionFock E n a) (fun i ↦ z (0, i)) +
      (cmActionFock E n c) (fun i ↦ z (1, i))) = _
    simp [d, map_add, he, comp_add, ModuleObj.comp_smul, hx, hy]
  have heq' (a c : 𝓞 E) (z) : U'.expMap (D' a c z) = V'.expMap z ≫ d a c := by
    change U'.expMap ((cmActionFock E' n (toO' a)) (fun i ↦ z (0, i)) +
      (cmActionFock E' n (toO' c)) (fun i ↦ z (1, i))) = _
    rw [map_add, he' a, he' c, ← hx' z, ← hy' z]
    simp [d, comp_add, ModuleObj.comp_smul]
  have hrow (a c : 𝓞 E) := H.pull (D a c) (f := (d a c).left) (e' := atGeneric V.expMap)
    (fun z ↦ by simp [atGeneric, heq, ← Over.comp_left]) (fun l (hl : l ∈ V.lattice) ↦
      (U.eq_zero_iff _).mpr (by rw [heq, (V.eq_zero_iff _).mp hl]; simpa using (heq a c 0).symm))
  have hrow' (a c : 𝓞 E) := H'.pull (D' a c) (f := (d a c).left) (e' := atGeneric V'.expMap)
    (fun z ↦ by simp [atGeneric, heq', ← Over.comp_left]) (fun l (hl : l ∈ V'.lattice) ↦
      (U'.eq_zero_iff _).mpr (by rw [heq', (V'.eq_zero_iff _).mp hl]; simpa using (heq' a c 0).symm))
  let B : ThetaTori.LatticeForm U.lattice :=
    pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E × n → ℂ)) (fockForm (InfinitePlace E × n))
  let B' : ThetaTori.LatticeForm U'.lattice :=
    pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E' × n → ℂ)) (fockForm (InfinitePlace E' × n))
  let B₁ := pullForm (D 1 (star b)) B + pullForm (D b 0) B + pullForm (D 0 1) B
  let B₁' := pullForm (D' 1 (star b)) B' + pullForm (D' b 0) B' + pullForm (D' 0 1) B'
  have hform : pullForm (D b 1) B + pullForm (D 1 0) B + pullForm (D 0 (star b)) B = B₁ := by
    apply ContinuousLinearMap.ext; intro z; apply ContinuousLinearMap.ext; intro w
    simp only [B₁, B, D, _root_.add_apply, form_row_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp [axis, coe_star_ringOfIntegers, map_star_complex, mul_add, add_mul]; ring
  have hform' : pullForm (D' b 1) B' + pullForm (D' 1 0) B' + pullForm (D' 0 (star b)) B' = B₁' := by
    apply ContinuousLinearMap.ext; intro z; apply ContinuousLinearMap.ext; intro w
    simp only [B₁', B', D', _root_.add_apply, form_row_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hst : ((toO' (star b) : 𝓞 E') : E') = star ((toO' b : 𝓞 E') : E') :=
      coe_star_ringOfIntegers (E := E) b
    have h1o : ((toO' 1 : 𝓞 E') : E') = 1 := rfl
    have h0o : ((toO' 0 : 𝓞 E') : E') = 0 := rfl
    simp only [axis', axis, h1o, h0o, map_one, map_zero, zero_mul, one_mul, add_zero, zero_add,
      hst, map_star_complex]
    simp only [star_mul', star_add, star_star, mul_add, add_mul]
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
  let H₁' := ((hrow' 1 (star b)).mul (hrow' b 0)).mul (hrow' 0 1)
  let H₂' := ((hrow' b 1).mul (hrow' 1 0)).mul (hrow' 0 (star b))
  let S (a c : 𝓞 E) := Units.map (pull ![axis (n := n) a, axis c]).toMonoidHom F
  let S' (a c : 𝓞 E) := Units.map (pull ![axis' a, axis' c]).toMonoidHom F'
  have diff (a c : 𝓞 E) : Differentiable ℂ (fun z ↦ θ (D a c z) i) :=
    (H.mem_thetaSpace i).1.comp (D a c).differentiable
  have diff' (a c : 𝓞 E) : Differentiable ℂ (fun z ↦ θ' (D' a c z) i) :=
    (H'.mem_thetaSpace i).1.comp (D' a c).differentiable
  have hr₁ := ((hF.row (axis 1) (axis (star b))).mul (hF.row (axis b) (axis 0))
    (diff _ _) (diff _ _)).mul (hF.row (axis 0) (axis 1)) ((diff _ _).mul (diff _ _)) (diff _ _)
  have hr₂ := ((hF.row (axis b) (axis 1)).mul (hF.row (axis 1) (axis 0))
    (diff _ _) (diff _ _)).mul (hF.row (axis 0) (axis (star b))) ((diff _ _).mul (diff _ _)) (diff _ _)
  have hr₁' := ((hF'.row (axis' 1) (axis' (star b))).mul
    (hF'.row (axis' b) (axis' 0)) (diff' _ _) (diff' _ _)).mul
    (hF'.row (axis' 0) (axis' 1)) ((diff' _ _).mul (diff' _ _)) (diff' _ _)
  have hr₂' := ((hF'.row (axis' b) (axis' 1)).mul
    (hF'.row (axis' 1) (axis' 0)) (diff' _ _) (diff' _ _)).mul
    (hF'.row (axis' 0) (axis' (star b))) ((diff' _ _).mul (diff' _ _)) (diff' _ _)
  have HH : HasThetaCoords V.lattice (atGeneric V.expMap) L₂ B₁ _ _ := hform ▸ H₂
  have HH' : HasThetaCoords V'.lattice (atGeneric V'.expMap) L₂ B₁' _ _ := hform' ▸ H₂'
  have hmap := ratio_map_eq_rename_of_conjugate_formalPoints σ
    (Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.prodCongr e (Equiv.refl n)))
    H₁ HH H₁' HH'
    V.holomorphicAt V.atGeneric_add_of_mem V'.holomorphicAt V'.atGeneric_add_of_mem
    hcls ((i, i), i) ((i, i), i)
    (by simpa using mul_ne_zero (mul_ne_zero hi hi) hi)
    (by simpa using mul_ne_zero (mul_ne_zero hi hi) hi)
    (by simpa using mul_ne_zero (mul_ne_zero hi' hi') hi')
    (by simpa using mul_ne_zero (mul_ne_zero hi' hi') hi')
    (landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hc _ _, hc _ _⟩, hc _ _⟩,
      landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hc _ _, hc _ _⟩, hc _ _⟩⟩)
    (landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hc' _ _, hc' _ _⟩, hc' _ _⟩,
      landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hc' _ _, hc' _ _⟩, hc' _ _⟩⟩)
    hread hread' hconj
    (S 1 (star b) * S b 0 * S 0 1) (S b 1 * S 1 0 * S 0 (star b)) hr₁ hr₂
    (S' 1 (star b) * S' b 0 * S' 0 1) (S' b 1 * S' 1 0 * S' 0 (star b)) hr₁' hr₂'
  have h1 : axis (E := E) (n := n) (1 : 𝓞 E) = 1 := by ext; simp [axis]
  have h0 : axis (E := E) (n := n) (0 : 𝓞 E) = 0 := by ext; simp [axis]
  have h1' : axis' 1 = 1 := funext fun j ↦ by
    change Φ j.1 (1 : E') = 1
    exact map_one _
  have h0' : axis' 0 = 0 := funext fun j ↦ by
    change Φ j.1 (0 : E') = 0
    exact map_zero _
  have hrat : poincare F (axis (n := n) b) 1 / poincare F 1 (axis (n := n) (star b)) =
      (S b 1 * S 1 0 * S 0 (star b)) / (S 1 (star b) * S b 0 * S 0 1) := by
    dsimp only [S]
    rw [h1, h0]
    exact ratio_triple ..
  have hrat' : poincare F' (axis' b) 1 / poincare F' 1 (axis' (star b)) =
      (S' b 1 * S' 1 0 * S' 0 (star b)) / (S' 1 (star b) * S' b 0 * S' 0 1) := by
    dsimp only [S']
    rw [h1', h0']
    exact ratio_triple ..
  change ((poincare F (axis (n := n) b) 1 / poincare F 1 (axis (n := n) (star b)) :
      (MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ)ˣ) :
      MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ).map (σ : ℂ →+* ℂ) =
    ((poincare F' (axis' b) 1 / poincare F' 1 (axis' (star b)) :
      (MvPowerSeries (Fin 2 × (InfinitePlace E' × n)) ℂ)ˣ) :
      MvPowerSeries (Fin 2 × (InfinitePlace E' × n)) ℂ).rename
      (Prod.map id (Prod.map e.symm id))
  rw [hrat, hrat']
  exact hmap

private lemma pull_eq_pullDiag {X : Type} [Fintype X] (a : Fin 2 → X → ℂ) :
    pull a = ERH.PhysicalTransport.pullDiag a :=
  rfl

private lemma poincare_div_eq_rosatiRatio {X : Type} [Fintype X]
    (f : (MvPowerSeries X ℂ)ˣ) (a b : X → ℂ) :
    poincare f a 1 / poincare f 1 b = ERH.PhysicalTransport.rosatiRatio f a b := by
  simp only [poincare, pullUnit, ERH.PhysicalTransport.rosatiRatio, pull_eq_pullDiag]

/-- **All-order conjugation of the normalized origin theta-frame series for ANY CM field `E` and
ANY separating CM integer `b : 𝓞 E` (`∀ i j, Φ i b ≠ Φ j (star b)`, e.g. `b = P.rEInt s`) directly
from conjugate formal points on the integral CM abelian scheme (`MarkedComparisonGerms` +
`MarkedRosatiGerms` + `PhysicalThetaTransport` §10):**
combines `cubical_map_eq_rename_of_conjugate_formalPoints` (at `q = 2`),
`rosatiRatio_map_eq_rename_of_conjugate_formalPoints`, and
`ERH.PhysicalTransport.frameSeries_map_eq_rename_of_cubical_and_rosati` to prove
`f.val.map σ = f'.val.rename (Prod.map e.symm id)` with ZERO higher-derivative conjugation
hypotheses! -/
theorem frameSeries_map_eq_rename_of_conjugate_formalPoints
    {E n O ι : Type} [Field E] [CMType E] [Fintype n] [CommRing O] [ValuativeArc O]
    {A T : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [IsAbelianScheme T] [ModuleObj (𝓞 E) A]
    (σ : ℂ ≃+* ℂ)
    {U : Uniformisation A (InfinitePlace E × n → ℂ)}
    {V : Uniformisation T (Fin 2 × (InfinitePlace E × n) → ℂ)}
    {U' : Uniformisation A (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ)}
    {V' : Uniformisation T (Fin 2 × (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n) → ℂ)}
    {N : LineBundle A.left ι}
    {χ : (InfinitePlace E × n → ℂ) → ℂ} {θ : (InfinitePlace E × n → ℂ) → ι → ℂ}
    {χ' : (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ) → ℂ}
    {θ' : (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ) → ι → ℂ}
    {q : ℕ} {t : InfinitePlace E × n → ℂ}
    {t' : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (H' : HasThetaCoords U'.lattice (atGeneric U'.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ' θ')
    (px py : T ⟶ A)
    (hx : ∀ z, V.expMap z ≫ px = U.expMap (fun i ↦ z (0, i)))
    (hy : ∀ z, V.expMap z ≫ py = U.expMap (fun i ↦ z (1, i)))
    (hx' : ∀ z, V'.expMap z ≫ px = U'.expMap (fun i ↦ z (0, i)))
    (hy' : ∀ z, V'.expMap z ≫ py = U'.expMap (fun i ↦ z (1, i)))
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E n b z) = b • U.expMap z)
    (he' : ∀ (b : 𝓞 E) z,
      U'.expMap (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) n
        ⟨(b : E), b.2⟩ z) = b • U'.expMap z)
    (h_cub_pic : (N.pow 4).picClass = (N.pull (2 • 𝟙 A).left).picClass)
    (b : 𝓞 E) (hab : ∀ i j : InfinitePlace E, Φ i (b : E) ≠ Φ j (star (b : E)))
    (h_ros_pic : N.picClass.pairing (b • px) py = N.picClass.pairing px (star b • py))
    (i : ι) (hi : θ 0 i ≠ 0) (hi' : θ' 0 i ≠ 0)
    {x₀ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × n) ℂ)) ⟶ A.left}
    {x₀' : Spec (CommRingCat.of (MvPowerSeries
      (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n) ℂ)) ⟶ A.left}
    (hx₀ : LandsIn x₀ (((N.pull (2 • 𝟙 A).left).mul (N.pow 4).inv).opens (i, fun _ ↦ i)))
    (hx₀' : LandsIn x₀' (((N.pull (2 • 𝟙 A).left).mul (N.pow 4).inv).opens (i, fun _ ↦ i)))
    (hread₀ : ReadsMarkedGerms (atGeneric U.expMap) t x₀)
    (hread₀' : ReadsMarkedGerms (atGeneric U'.expMap) t' x₀')
    (hconj₀ :
      let e := placeEquivOfRingEquiv E σ
      specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀')
    {x₂ : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ)) ⟶ T.left}
    {x₂' : Spec (CommRingCat.of (MvPowerSeries
      (Fin 2 × (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n)) ℂ)) ⟶ T.left}
    (hc₂ : ∀ a c : 𝓞 E, LandsIn x₂ ((a • px + c • py).left ⁻¹ᵁ N.opens i))
    (hc₂' : ∀ a c : 𝓞 E, LandsIn x₂' ((a • px + c • py).left ⁻¹ᵁ N.opens i))
    (hread₂ : ReadsMarkedGerms (atGeneric V.expMap) (fun u ↦ t u.2) x₂)
    (hread₂' : ReadsMarkedGerms (atGeneric V'.expMap) (fun u ↦ t' u.2) x₂')
    (hconj₂ :
      let e := placeEquivOfRingEquiv E σ
      specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₂ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map id (Prod.map e.symm id))).toRingHom ≫ x₂')
    (f : (MvPowerSeries (InfinitePlace E × n) ℂ)ˣ)
    (hf : ReadsNormalizedCoord (fun z ↦ θ z i) t f)
    (f' : (MvPowerSeries (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n) ℂ)ˣ)
    (hf' : ReadsNormalizedCoord (fun z ↦ θ' z i) t' f') :
    f.val.map (σ : ℂ →+* ℂ) = f'.val.rename (Prod.map (placeEquivOfRingEquiv E σ).symm id) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let eU : InfinitePlace E × n ≃ InfinitePlace E' × n := Equiv.prodCongr e (Equiv.refl n)
  obtain ⟨g, g', h_cub, h_cub', hg⟩ :=
    cubical_map_eq_rename_of_conjugate_formalPoints σ eU H H' 2 h_cub_pic i hi hi'
      hx₀ hx₀' hread₀ hread₀' hconj₀ f hf f' hf'
  have h_ros_raw :=
    rosatiRatio_map_eq_rename_of_conjugate_formalPoints σ H H' px py hx hy hx' hy' he he'
      b h_ros_pic i hi hi' hc₂ hc₂' hread₂ hread₂' hconj₂ f hf f' hf'
  dsimp only at h_ros_raw
  rw [poincare_div_eq_rosatiRatio (X := InfinitePlace E × n),
    poincare_div_eq_rosatiRatio (X := InfinitePlace E' × n)] at h_ros_raw
  exact ERH.PhysicalTransport.frameSeries_map_eq_rename_of_cubical_and_rosati σ eU f f'
    (hf.constantCoeff_eq_one hi) (hf'.constantCoeff_eq_one hi')
    (by simpa only [show (2 : ℕ) ^ 2 = 4 from rfl, Nat.cast_ofNat] using h_cub)
    (by simpa only [show (2 : ℕ) ^ 2 = 4 from rfl, Nat.cast_ofNat] using h_cub')
    hg
    (a := axis (n := n) b)
    (b := axis (n := n) (star b))
    (a' := axis (E := E') (n := n) ⟨(b : E), b.2⟩)
    (b' := axis (E := E') (n := n) ⟨((star b : 𝓞 E) : E), (star b).2⟩)
    (fun j ↦ CMType.conjBy_Phi σ j.1 (b : E))
    (fun j ↦ CMType.conjBy_Phi σ j.1 ((star b : 𝓞 E) : E))
    (fun j₁ j₂ ↦ by simpa only [axis, coe_star_ringOfIntegers] using hab j₁.1 j₂.1)
    h_ros_raw

/-- **All-order, all-adelic rank-1 vacuum jet conjugation directly from conjugate formal points
on the integral CM abelian scheme + 0-th order torsion values (general CM field `E`):**
combines `frameSeries_map_eq_rename_of_conjugate_formalPoints` with
`ERH.PhysicalTransport.isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalRosati`, eliminating
ALL origin cubical/Rosati power-series hypotheses (`g, g', h_cub, h_cub', hg, h_rosati, hf0, hf'0`)
in one shot! -/
theorem isJetConjugateToPi_finVec_of_conjugate_formalPoints_and_zeroOrder
    {E O ι : Type} [Field E] [CMType E] [WeilData E] [CommRing O] [ValuativeArc O]
    {A T : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [IsAbelianScheme T] [ModuleObj (𝓞 E) A]
    (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (hsd : ∀ z : 𝔸f E,
      σ (stdLattice.selfDualAddChar E z) =
        stdLattice.selfDualAddChar (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) z)
    (hsemi : ∀ z : 𝔸f E, z ∈ Ô E →
      σ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        stdLattice.semichar (E := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)
          (fun _ : Unit ↦ z))
    {U : Uniformisation A (InfinitePlace E × Unit → ℂ)}
    {V : Uniformisation T (Fin 2 × (InfinitePlace E × Unit) → ℂ)}
    {U' : Uniformisation A (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit → ℂ)}
    {V' : Uniformisation T (Fin 2 × (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit) → ℂ)}
    {N : LineBundle A.left ι}
    {χ : (InfinitePlace E × Unit → ℂ) → ℂ} {θ : (InfinitePlace E × Unit → ℂ) → ι → ℂ}
    {χ' : (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit → ℂ) → ℂ}
    {θ' : (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit → ℂ) → ι → ℂ}
    {q : ℕ} {s₀ : InfinitePlace E → ℂ}
    {t : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (H' : HasThetaCoords U'.lattice (atGeneric U'.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ' θ')
    (px py : T ⟶ A)
    (hx : ∀ z, V.expMap z ≫ px = U.expMap (fun i ↦ z (0, i)))
    (hy : ∀ z, V.expMap z ≫ py = U.expMap (fun i ↦ z (1, i)))
    (hx' : ∀ z, V'.expMap z ≫ px = U'.expMap (fun i ↦ z (0, i)))
    (hy' : ∀ z, V'.expMap z ≫ py = U'.expMap (fun i ↦ z (1, i)))
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E Unit b z) = b • U.expMap z)
    (he' : ∀ (b : 𝓞 E) z,
      U'.expMap (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(b : E), b.2⟩ z) = b • U'.expMap z)
    (h_cub_pic : (N.pow 4).picClass = (N.pull (2 • 𝟙 A).left).picClass)
    (b : 𝓞 E) (hab : ∀ i j : InfinitePlace E, Φ i (b : E) ≠ Φ j (star (b : E)))
    (h_ros_pic : N.picClass.pairing (b • px) py = N.picClass.pairing px (star b • py))
    (i : ι) (hi : θ 0 i ≠ 0) (hi' : θ' 0 i ≠ 0)
    {x₀ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ A.left}
    {x₀' : Spec (CommRingCat.of (MvPowerSeries
      (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ)) ⟶ A.left}
    (hx₀ : LandsIn x₀ (((N.pull (2 • 𝟙 A).left).mul (N.pow 4).inv).opens (i, fun _ ↦ i)))
    (hx₀' : LandsIn x₀' (((N.pull (2 • 𝟙 A).left).mul (N.pow 4).inv).opens (i, fun _ ↦ i)))
    (hread₀ : ReadsMarkedGerms (atGeneric U.expMap) (fun p ↦ s₀ p.1) x₀)
    (hread₀' : ReadsMarkedGerms (atGeneric U'.expMap) (fun p ↦ t p.1) x₀')
    (hconj₀ :
      let e := placeEquivOfRingEquiv E σ
      specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀')
    {x₂ : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × (InfinitePlace E × Unit)) ℂ)) ⟶ T.left}
    {x₂' : Spec (CommRingCat.of (MvPowerSeries
      (Fin 2 × (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit)) ℂ)) ⟶ T.left}
    (hc₂ : ∀ a c : 𝓞 E, LandsIn x₂ ((a • px + c • py).left ⁻¹ᵁ N.opens i))
    (hc₂' : ∀ a c : 𝓞 E, LandsIn x₂' ((a • px + c • py).left ⁻¹ᵁ N.opens i))
    (hread₂ : ReadsMarkedGerms (atGeneric V.expMap) (fun u ↦ s₀ u.2.1) x₂)
    (hread₂' : ReadsMarkedGerms (atGeneric V'.expMap) (fun u ↦ t u.2.1) x₂')
    (hconj₂ :
      let e := placeEquivOfRingEquiv E σ
      specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₂ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map id (Prod.map e.symm id))).toRingHom ≫ x₂')
    (f : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ)
    (hf : ReadsNormalizedCoord (fun z ↦ θ z i) (fun p ↦ s₀ p.1) f)
    (f' : (MvPowerSeries (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ)ˣ)
    (hf' : ReadsNormalizedCoord (fun z ↦ θ' z i) (fun p ↦ t p.1) f')
    {c : ℂ}
    (h_tor :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
      let β : 𝔸f E →+ 𝔸f E' := AddMonoidHom.id (𝔸f E)
      ∀ γ : Unit → E,
        ∃ (γ' : Unit → E')
          (_ : β ∘ finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit)
          (N_tor : ℕ) (_ : N_tor ≠ 0)
          (B : MvPowerSeries (InfinitePlace E × Unit) ℂ)
          (B' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (F : MvPowerSeries (InfinitePlace E × Unit) ℂ)
          (F' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (S : MvPowerSeries (InfinitePlace E × Unit) ℂ)
          (S' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (val val' : ℂ),
          MvPowerSeries.constantCoeff B = 1 ∧
          MvPowerSeries.constantCoeff B' = 1 ∧
          IsUnit F ∧
          F.map (σ : ℂ →+* ℂ) = F'.rename (Prod.map e.symm id) ∧
          B ^ (N_tor ^ 2) * F = MvPowerSeries.rescale (fun _ ↦ (N_tor : ℂ)) f.val ∧
          B' ^ (N_tor ^ 2) * F' = MvPowerSeries.rescale (fun _ ↦ (N_tor : ℂ)) f'.val ∧
          S.map (σ : ℂ →+* ℂ) = S'.rename (Prod.map e.symm id) ∧
          (stdSpace E Unit).jetSeriesPi s₀
            ((stdSpace E Unit).ϱ (finVec (finiteImage γ)) (stdSpace E Unit).vacElem) =
            val • (B * S) ∧
          (stdSpace E' Unit).jetSeriesPi t
            ((stdSpace E' Unit).ϱ (finVec (finiteImage γ')) (stdSpace E' Unit).vacElem) =
            val' • (B' * S') ∧
          σ val = c *
            ((stdLattice.selfDualAddChar E'
              (stdLattice.half (E := E') * star (β ∘ finiteImage γ - finiteImage γ') ⬝ᵥ
                finiteImage γ') : ℂ)⁻¹ *
              (stdLattice.semichar (E := E')
                (β ∘ finiteImage γ - finiteImage γ'))⁻¹) * val') :
    let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
    let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
    ∀ x : Unit → 𝔸f E,
      Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        ((stdSpace E' Unit).ϱ (finVec x) (c • (stdSpace E' Unit).vacElem)) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := Equiv.prodCongr e (Equiv.refl Unit)
  have hf_eq : f.val.map (σ : ℂ →+* ℂ) = f'.val.rename eU.symm :=
    frameSeries_map_eq_rename_of_conjugate_formalPoints σ H H' px py hx hy hx' hy' he he'
      h_cub_pic b hab h_ros_pic i hi hi' hx₀ hx₀' hread₀ hread₀' hconj₀
      hc₂ hc₂' hread₂ hread₂' hconj₂ f hf f' hf'
  let β : 𝔸f E →+ 𝔸f E' := AddMonoidHom.id (𝔸f E)
  have h_semi' {u : Unit → 𝔸f E} (hu : u ∈ stdLattice E Unit) :
      σ (stdLattice.semichar (E := E) u) = stdLattice.semichar (E := E') (β ∘ u) := by
    have hu_eq : u = fun _ : Unit ↦ u () := funext fun () ↦ rfl
    change σ (stdLattice.semichar (E := E) u) = stdLattice.semichar (E := E') u
    rw [hu_eq]
    exact hsemi (u ()) (hu ())
  refine ERH.PhysicalTransport.isJetConjugateToPi_finVec_of_finiteImage
    (stdSpace E Unit) (stdSpace E' Unit) (β := β) (fun hu ↦ hu) h_semi' (fun x y ↦ hsd _) fun γ ↦ ?_
  obtain ⟨γ', hu', N_tor, hN, B, B', F_ser, F_ser', S_ser, S_ser', val, val', hB0, hB'0, hFu,
    hF_map, hpow, hpow', hS_map, hJ, hJ', hval⟩ := h_tor γ
  have hB_eq : B.map (σ : ℂ →+* ℂ) = B'.rename eU.symm :=
    ERH.PhysicalTransport.normalizedTranslateFrame_map_eq_rename σ eU hf_eq hB0 hB'0 hN hFu
      hF_map hpow hpow'
  have h_phase :=
    (ERH.PhysicalTransport.rho_finVec_eq_phase_smul_finiteImage
      (stdSpace E' Unit) (β ∘ finiteImage γ) γ' hu').1
  dsimp only [Space.IsJetConjugateToPi]
  rw [hJ, map_smul ((stdSpace E' Unit).ϱ _), h_phase, smul_smul, LinearMap.map_smul, hJ',
    smul_smul, smul_eq_C_mul, smul_eq_C_mul, map_mul (MvPowerSeries.map _),
    map_mul (MvPowerSeries.rename _), map_mul (MvPowerSeries.map _),
    map_mul (MvPowerSeries.rename _), MvPowerSeries.map_C, MvPowerSeries.rename_C, hB_eq, hS_map]
  change MvPowerSeries.C (σ val) * _ = _
  rw [hval]
  congr 1

/-- **Torsion-point cubical frame conjugation along conjugate complex formal points:**
given two complex uniformisations `(U, H)` and `(U', H')` of the SAME abelian scheme `A` and line
bundle `N` with `(N.pow (q ^ 2)).picClass = (N.pull (q • 𝟙 A).left).picClass`, at any pair of
`q`-torsion translates `(u, u')` (`q • u ∈ U.lattice`, `q • u' ∈ U'.lattice`), conjugate complex
formal points `(x, x')` reading `z ↦ atGeneric U.expMap (z + u)` and
`z ↦ atGeneric U'.expMap (z + u')` automatically produce units `G, G'` satisfying
`B_u ^ (q ^ 2) * G = rescale q F`, `B_u' ^ (q ^ 2) * G' = rescale q F'`, and
`G.map σ = G'.rename eqv.symm`! -/
theorem torsion_cubical_map_eq_rename_of_conjugate_formalPoints
    {X' O ι : Type} [Fintype X'] [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {U' : Uniformisation A (X' → ℂ)}
    {N : LineBundle A.left ι}
    {B : ThetaTori.LatticeForm U.lattice} {B' : ThetaTori.LatticeForm U'.lattice}
    {χ : (X → ℂ) → ℂ} {θ : (X → ℂ) → ι → ℂ}
    {χ' : (X' → ℂ) → ℂ} {θ' : (X' → ℂ) → ι → ℂ}
    {a : X → ℂ} {a' : X' → ℂ}
    (σ : ℂ ≃+* ℂ) (eqv : X ≃ X')
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N B χ θ)
    (H' : HasThetaCoords U'.lattice (atGeneric U'.expMap) N B' χ' θ')
    (q : ℕ) (h_cub_pic : (N.pow (q ^ 2)).picClass = (N.pull (q • 𝟙 A).left).picClass)
    (i j : ι) (hi : θ 0 i ≠ 0) (hi' : θ' 0 i ≠ 0)
    (u : X → ℂ) (u' : X' → ℂ)
    (hu_lat : q • u ∈ U.lattice) (hu'_lat : q • u' ∈ U'.lattice)
    (hj : θ u j ≠ 0) (hj' : θ' u' j ≠ 0)
    {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ A.left}
    {x' : Spec (CommRingCat.of (MvPowerSeries X' ℂ)) ⟶ A.left}
    (hx : LandsIn x (((N.pull (q • 𝟙 A).left).mul (N.pow (q ^ 2)).inv).opens (i, fun _ ↦ j)))
    (hx' : LandsIn x' (((N.pull (q • 𝟙 A).left).mul (N.pow (q ^ 2)).inv).opens (i, fun _ ↦ j)))
    (hread : ReadsMarkedGerms (fun z ↦ atGeneric U.expMap (z + u)) a x)
    (hread' : ReadsMarkedGerms (fun z ↦ atGeneric U'.expMap (z + u')) a' x')
    (hconj : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x =
      specMap (MvPowerSeries.rename (R := ℂ) eqv.symm).toRingHom ≫ x')
    (F : (MvPowerSeries X ℂ)ˣ) (hF : ReadsNormalizedCoord (fun z ↦ θ z i) a F)
    (F' : (MvPowerSeries X' ℂ)ˣ) (hF' : ReadsNormalizedCoord (fun z ↦ θ' z i) a' F')
    (B_u : (MvPowerSeries X ℂ)ˣ) (hBu : ReadsNormalizedCoord (B.thetaShift u (fun z ↦ θ z j)) a B_u)
    (B_u' : (MvPowerSeries X' ℂ)ˣ)
    (hBu' : ReadsNormalizedCoord (B'.thetaShift u' (fun z ↦ θ' z j)) a' B_u') :
    ∃ (G : (MvPowerSeries X ℂ)ˣ) (G' : (MvPowerSeries X' ℂ)ˣ),
      (B_u : MvPowerSeries X ℂ) ^ (q ^ 2) * (G : MvPowerSeries X ℂ) =
        MvPowerSeries.rescale (fun _ ↦ (q : ℂ)) (F : MvPowerSeries X ℂ) ∧
      (B_u' : MvPowerSeries X' ℂ) ^ (q ^ 2) * (G' : MvPowerSeries X' ℂ) =
        MvPowerSeries.rescale (fun _ ↦ (q : ℂ)) (F' : MvPowerSeries X' ℂ) ∧
      (G : MvPowerSeries X ℂ).map (σ : ℂ →+* ℂ) = (G' : MvPowerSeries X' ℂ).rename eqv.symm := by
  have hQ_exp (z : X → ℂ) :
      atGeneric U.expMap ((q • ContinuousLinearMap.id ℂ (X → ℂ)) z) =
        atGeneric U.expMap (z + u) ≫ (q • 𝟙 A).left := by
    change atGeneric U.expMap (q • z) = atGeneric U.expMap (z + u) ≫ (q • 𝟙 A).left
    have hcomp : U.expMap (q • (z + u)) = U.expMap (z + u) ≫ (q • 𝟙 A) := by
      rw [map_nsmul, comp_nsmul, Category.comp_id]
    have hper : atGeneric U.expMap (q • z) = atGeneric U.expMap (q • (z + u)) := by
      rw [smul_add, U.atGeneric_add_of_mem (q • u) hu_lat (q • z)]
    rw [hper]
    simp only [atGeneric, hcomp, Over.comp_left, Category.assoc]
  have hQ_exp' (z : X' → ℂ) :
      atGeneric U'.expMap ((q • ContinuousLinearMap.id ℂ (X' → ℂ)) z) =
        atGeneric U'.expMap (z + u') ≫ (q • 𝟙 A).left := by
    change atGeneric U'.expMap (q • z) = atGeneric U'.expMap (z + u') ≫ (q • 𝟙 A).left
    have hcomp : U'.expMap (q • (z + u')) = U'.expMap (z + u') ≫ (q • 𝟙 A) := by
      rw [map_nsmul, comp_nsmul, Category.comp_id]
    have hper : atGeneric U'.expMap (q • z) = atGeneric U'.expMap (q • (z + u')) := by
      rw [smul_add, U'.atGeneric_add_of_mem (q • u') hu'_lat (q • z)]
    rw [hper]
    simp only [atGeneric, hcomp, Over.comp_left, Category.assoc]
  have hpull_lat (l : X → ℂ) (hl : l ∈ U.lattice) :
      (q • ContinuousLinearMap.id ℂ (X → ℂ)) l ∈ U.lattice := U.lattice.nsmul_mem hl q
  have hpull_lat' (l : X' → ℂ) (hl : l ∈ U'.lattice) :
      (q • ContinuousLinearMap.id ℂ (X' → ℂ)) l ∈ U'.lattice := U'.lattice.nsmul_mem hl q
  have hB_pull : pullForm (q • ContinuousLinearMap.id ℂ (X → ℂ)) B = q ^ 2 • B := by
    ext z w
    change B (q • z) (q • w) = q ^ 2 • B z w
    rw [map_nsmul]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_nsmul, sq, mul_smul]
  have hB_pull' : pullForm (q • ContinuousLinearMap.id ℂ (X' → ℂ)) B' = q ^ 2 • B' := by
    ext z w
    change B' (q • z) (q • w) = q ^ 2 • B' z w
    rw [map_nsmul]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_nsmul, sq, mul_smul]
  let H_pull : HasThetaCoords U.lattice (fun z ↦ atGeneric U.expMap (z + u))
      (N.pull (q • 𝟙 A).left) (q ^ 2 • B) _ _ :=
    hB_pull ▸ H.pull (q • ContinuousLinearMap.id ℂ _) hQ_exp hpull_lat
  let H_pull' : HasThetaCoords U'.lattice (fun z ↦ atGeneric U'.expMap (z + u'))
      (N.pull (q • 𝟙 A).left) (q ^ 2 • B') _ _ :=
    hB_pull' ▸ H'.pull (q • ContinuousLinearMap.id ℂ _) hQ_exp' hpull_lat'
  let H_pow := (hasThetaCoords_translate H u).pow (q ^ 2)
  let H_pow' := (hasThetaCoords_translate H' u').pow (q ^ 2)
  have hhol (z : X → ℂ) : HolomorphicAt (fun w ↦ atGeneric U.expMap (w + u)) z :=
    (U.holomorphicAt (z + u)).comp (g := fun w ↦ w + u) (by fun_prop)
  have hhol' (z : X' → ℂ) : HolomorphicAt (fun w ↦ atGeneric U'.expMap (w + u')) z :=
    (U'.holomorphicAt (z + u')).comp (g := fun w ↦ w + u') (by fun_prop)
  have hper (l : X → ℂ) (hl : l ∈ U.lattice) (z : X → ℂ) :
      atGeneric U.expMap (z + l + u) = atGeneric U.expMap (z + u) := by
    rw [add_right_comm, U.atGeneric_add_of_mem l hl]
  have hper' (l : X' → ℂ) (hl : l ∈ U'.lattice) (z : X' → ℂ) :
      atGeneric U'.expMap (z + l + u') = atGeneric U'.expMap (z + u') := by
    rw [add_right_comm, U'.atGeneric_add_of_mem l hl]
  have hF_pull : ReadsNormalizedCoord
      (fun z ↦ θ ((q • ContinuousLinearMap.id ℂ (X → ℂ)) z) i) a (dilate (fun _ ↦ (q : ℂ)) F) := by
    have hq_smul (z : X → ℂ) : (q • ContinuousLinearMap.id ℂ (X → ℂ)) z = (fun _ ↦ (q : ℂ)) * z := by
      ext m; simp [Pi.mul_apply, nsmul_eq_mul]
    simpa only [hq_smul] using hF.dilate (fun _ ↦ (q : ℂ))
  have hF_pull' : ReadsNormalizedCoord
      (fun z ↦ θ' ((q • ContinuousLinearMap.id ℂ (X' → ℂ)) z) i) a' (dilate (fun _ ↦ (q : ℂ)) F') := by
    have hq_smul (z : X' → ℂ) : (q • ContinuousLinearMap.id ℂ (X' → ℂ)) z = (fun _ ↦ (q : ℂ)) * z := by
      ext m; simp [Pi.mul_apply, nsmul_eq_mul]
    simpa only [hq_smul] using hF'.dilate (fun _ ↦ (q : ℂ))
  have hBu_pow : ReadsNormalizedCoord
      (fun z ↦ ∏ _k : Fin (q ^ 2), B.thetaShift u (fun w ↦ θ w j) z) a (B_u ^ (q ^ 2)) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      hBu.pow (differentiable_of_mem_thetaSpace ((hasThetaCoords_translate H u).mem_thetaSpace j)) (q ^ 2)
  have hBu'_pow : ReadsNormalizedCoord
      (fun z ↦ ∏ _k : Fin (q ^ 2), B'.thetaShift u' (fun w ↦ θ' w j) z) a' (B_u' ^ (q ^ 2)) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      hBu'.pow (differentiable_of_mem_thetaSpace ((hasThetaCoords_translate H' u').mem_thetaSpace j)) (q ^ 2)
  have hBu0 : B.thetaShift u (fun w ↦ θ w j) 0 ≠ 0 := by
    rw [thetaShift_apply_apply, zero_add]
    exact mul_ne_zero (Complex.exp_ne_zero _) hj
  have hBu'0 : B'.thetaShift u' (fun w ↦ θ' w j) 0 ≠ 0 := by
    rw [thetaShift_apply_apply, zero_add]
    exact mul_ne_zero (Complex.exp_ne_zero _) hj'
  have hratio := ratio_map_eq_rename_of_conjugate_formalPoints σ eqv
    H_pull H_pow H_pull' H_pow' hhol hper hhol' hper'
    h_cub_pic.symm i (fun _ ↦ j)
    (by simpa using hi) (by simpa [Finset.prod_const] using fun h ↦ (hBu0 h).elim)
    (by simpa using hi') (by simpa [Finset.prod_const] using fun h ↦ (hBu'0 h).elim)
    hx hx' hread hread' hconj
    (dilate (fun _ ↦ (q : ℂ)) F) (B_u ^ (q ^ 2)) hF_pull hBu_pow
    (dilate (fun _ ↦ (q : ℂ)) F') (B_u' ^ (q ^ 2)) hF_pull' hBu'_pow
  let G : (MvPowerSeries X ℂ)ˣ := dilate (fun _ ↦ (q : ℂ)) F / (B_u ^ (q ^ 2))
  let G' : (MvPowerSeries X' ℂ)ˣ := dilate (fun _ ↦ (q : ℂ)) F' / (B_u' ^ (q ^ 2))
  refine ⟨G, G', ?_, ?_, ?_⟩
  · change ((B_u ^ (q ^ 2) * (dilate (fun _ ↦ (q : ℂ)) F / (B_u ^ (q ^ 2))) :
        (MvPowerSeries X ℂ)ˣ) : MvPowerSeries X ℂ) = _
    rw [mul_div_cancel]
    rfl
  · change ((B_u' ^ (q ^ 2) * (dilate (fun _ ↦ (q : ℂ)) F' / (B_u' ^ (q ^ 2))) :
        (MvPowerSeries X' ℂ)ˣ) : MvPowerSeries X' ℂ) = _
    rw [mul_div_cancel]
    rfl
  · have h_unit :
        Units.map (MvPowerSeries.map (σ : ℂ →+* ℂ)).toMonoidHom
            (B_u ^ (q ^ 2) / dilate (fun _ ↦ (q : ℂ)) F) =
          Units.map (MvPowerSeries.rename (R := ℂ) eqv.symm).toMonoidHom
            (B_u' ^ (q ^ 2) / dilate (fun _ ↦ (q : ℂ)) F') :=
      Units.ext hratio
    have h_inv := congrArg Inv.inv h_unit
    rw [← map_inv, ← map_inv, inv_div, inv_div] at h_inv
    exact congrArg Units.val h_inv

set_option maxHeartbeats 500000 in
/-- **Torsion-translate jet factorization from `HasThetaCoords` + `thetaEval` + `ReadsMarkedGerms`:**
for a global section `s : N.H0 O` whose `thetaEval H s` equals `c₁ • Space.entireTheta vacElem`
(`c₁ ≠ 0`), at any rational torsion translate `γ : Unit → E` and chart `j` with
`θ (realImage (-γ)) j ≠ 0`, the marked vacuum-translate jet series equals
`(c₁⁻¹ * (fockForm _).thetaShift (realImage (-γ)) (θ · j) 0) • (B_γ * s.val j _ x_γ)`. -/
theorem jetSeriesPi_rho_eq_shiftedFrame_mul_section
    {E O ι : Type} [Field E] [CMType E] [WeilData E] [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (InfinitePlace E × Unit → ℂ)}
    {N : LineBundle A.left ι} {B : ThetaTori.LatticeForm U.lattice}
    (hB : (B : RealComplexForm (InfinitePlace E × Unit → ℂ)) = fockForm (InfinitePlace E × Unit))
    {χ : (InfinitePlace E × Unit → ℂ) → ℂ} {θ : (InfinitePlace E × Unit → ℂ) → ι → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N B χ θ)
    (s : N.H0 O) {c₁ : ℂ} (hc₁ : c₁ ≠ 0)
    (hs : Variety.thetaEval H s = c₁ • Space.entireTheta (stdSpace E Unit).vacElem)
    (s₀ : InfinitePlace E → ℂ) (γ : Unit → E) (j : ι) (hj : θ (realImage (-γ)) j ≠ 0)
    {x_γ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ A.left}
    (hx_γ : LandsIn x_γ (N.opens j))
    (hread_γ : ReadsMarkedGerms (fun z ↦ atGeneric U.expMap (z + realImage (-γ)))
      (fun p ↦ s₀ p.1) x_γ)
    (B_γ : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ)
    (hB_γ : ReadsNormalizedCoord (B.thetaShift (realImage (-γ)) (fun w ↦ θ w j))
      (fun p ↦ s₀ p.1) B_γ) :
    (stdSpace E Unit).jetSeriesPi s₀
        ((stdSpace E Unit).ϱ (finVec (finiteImage γ)) (stdSpace E Unit).vacElem) =
      (c₁⁻¹ * B.thetaShift (realImage (-γ)) (fun w ↦ θ w j) 0) •
        ((B_γ : MvPowerSeries (InfinitePlace E × Unit) ℂ) * s.val j _ x_γ) := by
  have h0 : LandsIn (atGeneric U.expMap (0 + realImage (-γ))) (N.opens j) := by
    rw [zero_add]
    exact ((H.hasFieldCoords (realImage (-γ))).landsIn_iff_isUnit j).2 (isUnit_iff_ne_zero.mpr hj)
  have hsh0 : B.thetaShift (realImage (-γ)) (fun w ↦ θ w j) 0 ≠ 0 := by
    rw [thetaShift_apply_apply, zero_add]
    exact mul_ne_zero (Complex.exp_ne_zero _) hj
  have hφ_fin : (stdSpace E Unit).ϱ (finVec (finiteImage γ)) (stdSpace E Unit).vacElem ∈
      (stdSpace E Unit).finitePart :=
    Space.rho_finVec_mem_finitePart _ (stdSpace E Unit).vacElem_mem_finitePart
  have h_eval : ∀ z, θ z j ≠ 0 →
      s.val j (CommRingCat.of ℂ) (atGeneric U.expMap z) =
        (c₁ • Space.entireTheta (stdSpace E Unit).vacElem) z / θ z j :=
    (Variety.thetaEval_eq_iff H s _).mp hs j
  apply mvPowerSeries_eq_of_forall_line
  intro v
  let w : InfinitePlace E × Unit → ℂ := (fun p ↦ s₀ p.1) * v
  let path (z : ℂ) := z • w
  have hp : AnalyticAt ℂ path 0 := by dsimp [path]; fun_prop
  have hθ_shift : AnalyticAt ℂ (fun z ↦ B.thetaShift (realImage (-γ)) (fun u ↦ θ u j) (path z)) 0 :=
    ((differentiable_of_mem_thetaSpace ((hasThetaCoords_translate H (realImage (-γ))).mem_thetaSpace j)).comp
      (show Differentiable ℂ path by dsimp [path]; fun_prop)).analyticAt 0
  have hθ_add : AnalyticAt ℂ (fun z ↦ θ (path z + realImage (-γ)) j) 0 :=
    ((differentiable_of_mem_thetaSpace (H.mem_thetaSpace j)).comp
      (show Differentiable ℂ (fun z ↦ path z + realImage (-γ)) by dsimp [path]; fun_prop)).analyticAt 0
  have hs_an : AnalyticAt ℂ (fun z ↦ s.val j _ (atGeneric U.expMap (path z + realImage (-γ)))) 0 :=
    ((U.holomorphicAt (realImage (-γ))) (s.prop.1.1 j) (by simpa using h0)).2.comp_of_eq
      (hp.add analyticAt_const) (by simp [path])
  have hconst (d : ℂ) : alongLine v (C d) = PowerSeries.C d := by
    rw [alongLine_eq_subst, subst_C]
    rfl
  have hpath_eq (z : ℂ) : (fun p : InfinitePlace E × Unit ↦ s₀ p.1 * (z * v p)) = path z :=
    funext fun p ↦ by simp [path, w, Pi.mul_apply, mul_left_comm]
  change alongLine v _ = alongLine v _
  rw [alongLine_eq_subst, ← Space.taylor_line_eq_subst_jetSeriesPi hφ_fin, smul_eq_C_mul,
    map_mul (alongLine v), map_mul (alongLine v), hconst, ← taylorAtZero_const, hB_γ v,
    hread_γ _ (s.prop.1.1 j) h0 hx_γ]
  simp_rw [hpath_eq]
  change taylorAtZero (fun z ↦ Space.entireTheta
      ((stdSpace E Unit).ϱ (finVec (finiteImage γ)) (stdSpace E Unit).vacElem) (path z)) =
    taylorAtZero (fun _ ↦ c₁⁻¹ * B.thetaShift (realImage (-γ)) (fun u ↦ θ u j) 0) *
      (taylorAtZero (fun z ↦ B.thetaShift (realImage (-γ)) (fun u ↦ θ u j) (path z) /
          B.thetaShift (realImage (-γ)) (fun u ↦ θ u j) 0) *
        taylorAtZero (fun z ↦ s.val j _ (atGeneric U.expMap (path z + realImage (-γ)))))
  have hprod_an : AnalyticAt ℂ (fun z ↦
      B.thetaShift (realImage (-γ)) (fun u ↦ θ u j) (path z) /
        B.thetaShift (realImage (-γ)) (fun u ↦ θ u j) 0 *
        s.val j _ (atGeneric U.expMap (path z + realImage (-γ)))) 0 :=
    hθ_shift.div_const.mul hs_an
  rw [← taylorAtZero_mul hθ_shift.div_const hs_an, ← taylorAtZero_mul analyticAt_const hprod_an]
  apply taylorAtZero_eq_of_germ
  filter_upwards [hθ_add.continuousAt.eventually_ne (by simpa [path] using hj)] with z hz
  have hsec_z := h_eval (path z + realImage (-γ)) hz
  have hrho_z := congrFun ((stdSpace E Unit).entireTheta_rho γ (stdSpace E Unit).vacElem) (path z)
  have hB_shift_eq : B.thetaShift (realImage (-γ)) (fun u ↦ θ u j) (path z) =
      Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) (path z) +
        fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2)) *
        θ (path z + realImage (-γ)) j := by
    simp only [thetaShift_apply_apply, hB]
  rw [hrho_z, hsec_z, hB_shift_eq]
  change Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) (path z) +
      fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2)) *
      Space.entireTheta (stdSpace E Unit).vacElem (path z + realImage (-γ)) = _
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hc₁, hsh0, hz]

set_option maxHeartbeats 500000 in
/-- **End-to-end all-order, all-adelic rank-1 vacuum jet conjugation directly from conjugate
formal points + ONE global section + purely 0-th-order scalar CM reciprocity (general CM field `E`):**
eliminates ALL power-series conjugation hypotheses (`g, g', h_cub, h_cub', hg, h_rosati, F, F',
hFu, hF_map, hpow, hpow', S, S', hS_map, hJ, hJ'`) at BOTH the origin AND every rational torsion
point `γ : Unit → E`, discharging them from conjugate formal points `(x₀, x₀')`, `(x₂, x₂')`,
`(x_γ, x_γ')` on the integral CM abelian scheme `A, T` + the single 0-th-order scalar CM reciprocity
identity at `z = 0`! -/
theorem isJetConjugateToPi_finVec_of_conjugate_formalPoints_and_scalarReciprocity
    {E O ι : Type} [Field E] [CMType E] [WeilData E] [CommRing O] [ValuativeArc O]
    {A T : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [IsAbelianScheme T] [ModuleObj (𝓞 E) A]
    (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (hsd : ∀ z : 𝔸f E,
      σ (stdLattice.selfDualAddChar E z) =
        stdLattice.selfDualAddChar (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) z)
    (hsemi : ∀ z : 𝔸f E, z ∈ Ô E →
      σ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        stdLattice.semichar (E := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)
          (fun _ : Unit ↦ z))
    {U : Uniformisation A (InfinitePlace E × Unit → ℂ)}
    {V : Uniformisation T (Fin 2 × (InfinitePlace E × Unit) → ℂ)}
    {U' : Uniformisation A (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit → ℂ)}
    {V' : Uniformisation T (Fin 2 × (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit) → ℂ)}
    {N : LineBundle A.left ι}
    {χ : (InfinitePlace E × Unit → ℂ) → ℂ} {θ : (InfinitePlace E × Unit → ℂ) → ι → ℂ}
    {χ' : (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit → ℂ) → ℂ}
    {θ' : (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit → ℂ) → ι → ℂ}
    {s₀ : InfinitePlace E → ℂ}
    {t : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm ((1 : ℕ) • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (H' : HasThetaCoords U'.lattice (atGeneric U'.expMap) N
      (pullForm ((1 : ℕ) • ContinuousLinearMap.id ℂ _) (fockForm _)) χ' θ')
    (s_sec : N.H0 O) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hs₁ : Variety.thetaEval H s_sec = c₁ • Space.entireTheta (stdSpace E Unit).vacElem)
    (hs₂ : Variety.thetaEval H' s_sec =
      c₂ • Space.entireTheta (stdSpace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit).vacElem)
    (px py : T ⟶ A)
    (hx : ∀ z, V.expMap z ≫ px = U.expMap (fun i ↦ z (0, i)))
    (hy : ∀ z, V.expMap z ≫ py = U.expMap (fun i ↦ z (1, i)))
    (hx' : ∀ z, V'.expMap z ≫ px = U'.expMap (fun i ↦ z (0, i)))
    (hy' : ∀ z, V'.expMap z ≫ py = U'.expMap (fun i ↦ z (1, i)))
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E Unit b z) = b • U.expMap z)
    (he' : ∀ (b : 𝓞 E) z,
      U'.expMap (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(b : E), b.2⟩ z) = b • U'.expMap z)
    (h_cub_pic : ∀ N_tor : ℕ, 1 ≤ N_tor →
      (N.pow (N_tor ^ 2)).picClass = (N.pull (N_tor • 𝟙 A).left).picClass)
    (b : 𝓞 E) (hab : ∀ i j : InfinitePlace E, Φ i (b : E) ≠ Φ j (star (b : E)))
    (h_ros_pic : N.picClass.pairing (b • px) py = N.picClass.pairing px (star b • py))
    (i : ι) (hi : θ 0 i ≠ 0) (hi' : θ' 0 i ≠ 0)
    {x₀ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ A.left}
    {x₀' : Spec (CommRingCat.of (MvPowerSeries
      (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ)) ⟶ A.left}
    (hx₀ : LandsIn x₀ (((N.pull (2 • 𝟙 A).left).mul (N.pow 4).inv).opens (i, fun _ ↦ i)))
    (hx₀' : LandsIn x₀' (((N.pull (2 • 𝟙 A).left).mul (N.pow 4).inv).opens (i, fun _ ↦ i)))
    (hread₀ : ReadsMarkedGerms (atGeneric U.expMap) (fun p ↦ s₀ p.1) x₀)
    (hread₀' : ReadsMarkedGerms (atGeneric U'.expMap) (fun p ↦ t p.1) x₀')
    (hconj₀ :
      let e := placeEquivOfRingEquiv E σ
      specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀')
    {x₂ : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × (InfinitePlace E × Unit)) ℂ)) ⟶ T.left}
    {x₂' : Spec (CommRingCat.of (MvPowerSeries
      (Fin 2 × (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit)) ℂ)) ⟶ T.left}
    (hc₂_open : ∀ a c : 𝓞 E, LandsIn x₂ ((a • px + c • py).left ⁻¹ᵁ N.opens i))
    (hc₂'_open : ∀ a c : 𝓞 E, LandsIn x₂' ((a • px + c • py).left ⁻¹ᵁ N.opens i))
    (hread₂ : ReadsMarkedGerms (atGeneric V.expMap) (fun u ↦ s₀ u.2.1) x₂)
    (hread₂' : ReadsMarkedGerms (atGeneric V'.expMap) (fun u ↦ t u.2.1) x₂')
    (hconj₂ :
      let e := placeEquivOfRingEquiv E σ
      specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₂ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map id (Prod.map e.symm id))).toRingHom ≫ x₂')
    (f : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ)
    (hf : ReadsNormalizedCoord (fun z ↦ θ z i) (fun p ↦ s₀ p.1) f)
    (f' : (MvPowerSeries (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ)ˣ)
    (hf' : ReadsNormalizedCoord (fun z ↦ θ' z i) (fun p ↦ t p.1) f')
    (h_scalar :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
      let β : 𝔸f E →+ 𝔸f E' := AddMonoidHom.id (𝔸f E)
      ∀ γ : Unit → E,
        ∃ (γ' : Unit → E')
          (_ : β ∘ finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit)
          (N_tor : ℕ) (_ : 1 ≤ N_tor) (j : ι)
          (x_γ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ A.left)
          (x_γ' : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E' × Unit) ℂ)) ⟶ A.left)
          (B_γ : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ)
          (B_γ' : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ),
          N_tor • realImage (-γ) ∈ U.lattice ∧
          N_tor • realImage (-γ') ∈ U'.lattice ∧
          θ (realImage (-γ)) j ≠ 0 ∧
          θ' (realImage (-γ')) j ≠ 0 ∧
          LandsIn x_γ (N.opens j) ∧
          LandsIn x_γ' (N.opens j) ∧
          LandsIn x_γ (((N.pull (N_tor • 𝟙 A).left).mul (N.pow (N_tor ^ 2)).inv).opens (i, fun _ ↦ j)) ∧
          LandsIn x_γ' (((N.pull (N_tor • 𝟙 A).left).mul (N.pow (N_tor ^ 2)).inv).opens (i, fun _ ↦ j)) ∧
          ReadsMarkedGerms (fun z ↦ atGeneric U.expMap (z + realImage (-γ))) (fun p ↦ s₀ p.1) x_γ ∧
          ReadsMarkedGerms (fun z ↦ atGeneric U'.expMap (z + realImage (-γ'))) (fun p ↦ t p.1) x_γ' ∧
          specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x_γ =
            specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x_γ' ∧
          ReadsNormalizedCoord ((fockForm _).thetaShift (realImage (-γ)) (fun w ↦ θ w j))
            (fun p ↦ s₀ p.1) B_γ ∧
          ReadsNormalizedCoord ((fockForm _).thetaShift (realImage (-γ')) (fun w ↦ θ' w j))
            (fun p ↦ t p.1) B_γ' ∧
          σ ((fockForm _).thetaShift (realImage (-γ)) (fun w ↦ θ w j) 0) =
            ((stdLattice.selfDualAddChar E'
              (stdLattice.half (E := E') * star (β ∘ finiteImage γ - finiteImage γ') ⬝ᵥ
                finiteImage γ') : ℂ)⁻¹ *
              (stdLattice.semichar (E := E')
                (β ∘ finiteImage γ - finiteImage γ'))⁻¹) *
            ((fockForm _).thetaShift (realImage (-γ')) (fun w ↦ θ' w j) 0)) :
    let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
    let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
    ∀ x : Unit → 𝔸f E,
      Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        ((stdSpace E' Unit).ϱ (finVec x) ((c₂ / σ c₁) • (stdSpace E' Unit).vacElem)) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := Equiv.prodCongr e (Equiv.refl Unit)
  have hB_eq : ((pullForm ((1 : ℕ) • ContinuousLinearMap.id ℂ _)
      (fockForm (InfinitePlace E × Unit)) : ThetaTori.LatticeForm U.lattice) :
      RealComplexForm (InfinitePlace E × Unit → ℂ)) = fockForm (InfinitePlace E × Unit) := by
    ext z w
    change fockForm (InfinitePlace E × Unit) ((1 : ℕ) • z) ((1 : ℕ) • w) = _
    simp
  have hB'_eq : ((pullForm ((1 : ℕ) • ContinuousLinearMap.id ℂ _)
      (fockForm (InfinitePlace E' × Unit)) : ThetaTori.LatticeForm U'.lattice) :
      RealComplexForm (InfinitePlace E' × Unit → ℂ)) = fockForm (InfinitePlace E' × Unit) := by
    ext z w
    change fockForm (InfinitePlace E' × Unit) ((1 : ℕ) • z) ((1 : ℕ) • w) = _
    simp
  refine isJetConjugateToPi_finVec_of_conjugate_formalPoints_and_zeroOrder
    σ hsd hsemi H H' px py hx hy hx' hy' he he'
    (show (N.pow 4).picClass = (N.pull (2 • 𝟙 A).left).picClass from h_cub_pic 2 (by omega))
    b hab h_ros_pic i hi hi' hx₀ hx₀' hread₀ hread₀' hconj₀
    hc₂_open hc₂'_open hread₂ hread₂' hconj₂ f hf f' hf' (c := c₂ / σ c₁) fun γ ↦ ?_
  obtain ⟨γ', hu', N_tor, hN, j, x_γ, x_γ', B_γ, B_γ', hlat, hlat', hj, hj',
    hxN, hxN', hxF, hxF', hread_γ, hread_γ', hconj_γ, hB_γ, hB_γ', hval_sc⟩ := h_scalar γ
  let B₁ : ThetaTori.LatticeForm U.lattice :=
    pullForm ((1 : ℕ) • ContinuousLinearMap.id ℂ _) (fockForm (InfinitePlace E × Unit))
  let B₁' : ThetaTori.LatticeForm U'.lattice :=
    pullForm ((1 : ℕ) • ContinuousLinearMap.id ℂ _) (fockForm (InfinitePlace E' × Unit))
  have hB_shift_eq :
      thetaShift (B₁ : RealComplexForm (InfinitePlace E × Unit → ℂ))
        (realImage (-γ)) (fun w ↦ θ w j) =
      (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ θ w j) := by
    dsimp only [B₁]
    rw [hB_eq]
  have hB'_shift_eq :
      thetaShift (B₁' : RealComplexForm (InfinitePlace E' × Unit → ℂ))
        (realImage (-γ')) (fun w ↦ θ' w j) =
      (fockForm (InfinitePlace E' × Unit)).thetaShift (realImage (-γ')) (fun w ↦ θ' w j) := by
    dsimp only [B₁']
    rw [hB'_eq]
  have hB_γ_form : ReadsNormalizedCoord
      (thetaShift (B₁ : RealComplexForm (InfinitePlace E × Unit → ℂ))
        (realImage (-γ)) (fun w ↦ θ w j)) (fun p ↦ s₀ p.1) B_γ :=
    hB_shift_eq.symm ▸ hB_γ
  have hB_γ'_form : ReadsNormalizedCoord
      (thetaShift (B₁' : RealComplexForm (InfinitePlace E' × Unit → ℂ))
        (realImage (-γ')) (fun w ↦ θ' w j)) (fun p ↦ t p.1) B_γ' :=
    hB'_shift_eq.symm ▸ hB_γ'
  obtain ⟨G, G', hpow, hpow', hG_map⟩ :=
    torsion_cubical_map_eq_rename_of_conjugate_formalPoints σ eU H H' N_tor
      (h_cub_pic N_tor hN) i j hi hi' (realImage (-γ)) (realImage (-γ')) hlat hlat' hj hj'
      hxF hxF' hread_γ hread_γ' hconj_γ f hf f' hf' B_γ hB_γ_form B_γ' hB_γ'_form
  have hS_map : (s_sec.val j _ x_γ).map (σ : ℂ →+* ℂ) =
      (s_sec.val j _ x_γ').rename (Prod.map e.symm id) :=
    regular_map_eq_rename_of_conjugate_formalPoints σ eU hconj_γ (s_sec.prop.1.1 j) hxN hxN'
  have hJ := jetSeriesPi_rho_eq_shiftedFrame_mul_section hB_eq H s_sec hc₁ hs₁ s₀ γ j hj
    hxN hread_γ B_γ hB_γ_form
  have hJ' := jetSeriesPi_rho_eq_shiftedFrame_mul_section hB'_eq H' s_sec hc₂ hs₂ t γ' j hj'
    hxN' hread_γ' B_γ' hB_γ'_form
  have hsh0 : (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ θ w j) 0 ≠ 0 := by
    rw [thetaShift_apply_apply, zero_add]
    exact mul_ne_zero (Complex.exp_ne_zero _) hj
  have hsh0' : (fockForm (InfinitePlace E' × Unit)).thetaShift (realImage (-γ')) (fun w ↦ θ' w j) 0 ≠ 0 := by
    rw [thetaShift_apply_apply, zero_add]
    exact mul_ne_zero (Complex.exp_ne_zero _) hj'
  refine ⟨γ', hu', N_tor, by omega, B_γ.val, B_γ'.val, G.val, G'.val,
    s_sec.val j _ x_γ, s_sec.val j _ x_γ',
    c₁⁻¹ * (fockForm _).thetaShift (realImage (-γ)) (fun w ↦ θ w j) 0,
    c₂⁻¹ * (fockForm _).thetaShift (realImage (-γ')) (fun w ↦ θ' w j) 0,
    hB_γ.constantCoeff_eq_one hsh0, hB_γ'.constantCoeff_eq_one hsh0',
    G.isUnit, hG_map, hpow, hpow', hS_map,
    by rwa [hB_shift_eq] at hJ,
    by rwa [hB'_shift_eq] at hJ', ?_⟩
  rw [map_mul, map_inv₀, hval_sc]
  have hσc₁ : σ c₁ ≠ 0 := (map_ne_zero (σ : ℂ →+* ℂ)).2 hc₁
  field_simp [hσc₁, hc₂]

/-! ## 1-variable Rosati quadratic-coefficient conjugation along origin rays

Determines the degree-1 and degree-2 Taylor coefficients of a normalized origin basis function
`B : (X → ℂ) → ℂ` (`B 0 = 1`, `AnalyticAt ℂ B 0`) on EVERY ray `c ↦ B (c • v)` directly from:
1. the degree-1 doubling coefficient (from `N = 2` cubical frame on 1-variable rays), and
2. the degree-2 logarithmic coefficient `quadLogCoeff (f) := coeff 2 f - coeff 1 f ^ 2 / 2` of the
   1-variable Rosati ratio evaluated on basis-vector pairs `(u_i, u_j)`.

This discharges the quadratic origin-ray comparison `σ (coeff 2 (basisTaylor i (jetRay s n))) =
coeff 2 (basisTaylor i (jetRay s' (n ∘ e⁻¹)))` for arbitrary totally real base field `k` using
ONLY 1-variable formal arcs (no multivariate formal points required). -/

section OneVariableRosatiQuadratic

/-- Normalized degree-2 logarithmic Taylor coefficient `c₂ - c₁² / 2` of a complex power series. -/
def quadLogCoeff (f : PowerSeries ℂ) : ℂ :=
  PowerSeries.coeff 2 f - PowerSeries.coeff 1 f ^ 2 / 2

/-- `quadLogCoeff` is additive on products of power series with constant coefficient `1`. -/
theorem quadLogCoeff_mul {f g : PowerSeries ℂ}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    quadLogCoeff (f * g) = quadLogCoeff f + quadLogCoeff g := by
  have hf0 : PowerSeries.coeff 0 f = 1 := by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf
  have hg0 : PowerSeries.coeff 0 g = 1 := by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hg
  have h1 : PowerSeries.coeff 1 (f * g) = PowerSeries.coeff 1 f + PowerSeries.coeff 1 g := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hf0, hg0, mul_one, one_mul]
    ring
  have h2 : PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 2 f + PowerSeries.coeff 1 f * PowerSeries.coeff 1 g + PowerSeries.coeff 2 g := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hf0, hg0, mul_one, one_mul]
    ring
  simp only [quadLogCoeff, h1, h2]
  ring

/-- `quadLogCoeff` commutes with coefficient-wise ring homomorphisms `σ : ℂ →+* ℂ`. -/
theorem map_quadLogCoeff (σ : ℂ →+* ℂ) (f : PowerSeries ℂ) :
    σ (quadLogCoeff f) = quadLogCoeff (PowerSeries.map σ f) := by
  simp only [quadLogCoeff, map_sub, map_div₀, map_pow, map_ofNat, PowerSeries.coeff_map]

/-- The degree-1 coefficient of any `N = 2` cubical-doubling series `rescale 2 f = f ^ 4 * H`
(`constantCoeff f = constantCoeff H = 1`) is uniquely determined by `coeff 1 H`:
`coeff 1 f = -(coeff 1 H / 2)`. -/
theorem coeff_one_eq_of_doubling {f H : PowerSeries ℂ}
    (hf : PowerSeries.constantCoeff f = 1) (hH : PowerSeries.constantCoeff H = 1)
    (heq : PowerSeries.rescale 2 f = f ^ 4 * H) :
    PowerSeries.coeff 1 f = -(PowerSeries.coeff 1 H / 2) := by
  have hf0 : PowerSeries.coeff 0 f = 1 := by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf
  have hH0 : PowerSeries.coeff 0 H = 1 := by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hH
  have hmul1 (a b : PowerSeries ℂ) (ha : PowerSeries.coeff 0 a = 1) (hb : PowerSeries.coeff 0 b = 1) :
      PowerSeries.coeff 1 (a * b) = PowerSeries.coeff 1 a + PowerSeries.coeff 1 b := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ha, hb, mul_one, one_mul]
    ring
  have hf20 : PowerSeries.coeff 0 (f * f) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hf, mul_one]
  have hf30 : PowerSeries.coeff 0 (f * f * f) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, hf, mul_one, mul_one]
  have hf40 : PowerSeries.coeff 0 (f ^ 4) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hf, one_pow]
  have hf41 : PowerSeries.coeff 1 (f ^ 4) = 4 * PowerSeries.coeff 1 f := by
    rw [show f ^ 4 = f * f * f * f by ring, hmul1 _ _ hf30 hf0, hmul1 _ _ hf20 hf0, hmul1 _ _ hf0 hf0]
    ring
  have hc := congrArg (PowerSeries.coeff 1) heq
  rw [PowerSeries.coeff_rescale, hmul1 _ _ hf40 hH0, hf41] at hc
  simp only [pow_one] at hc
  linear_combination -hc / 2

private lemma coeff_taylorAtZero_line_of_analytic {h : (X → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : X → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorAtZero fun c : ℂ ↦ h (c • v)) =
      (n.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ n h 0 (fun _ ↦ v) := by
  let g : ℂ →L[ℂ] (X → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ v
  have hg (c : ℂ) : g c = c • v := rfl
  let s : Set (X → ℂ) := {x | AnalyticAt ℂ h x}
  have hs : IsOpen s := isOpen_analyticAt ℂ h
  have hg0 : g 0 ∈ s := by rw [hg, zero_smul]; exact hh
  have hcd : ContDiffOn ℂ (n : WithTop ℕ∞) h s :=
    AnalyticOnNhd.contDiffOn (fun x hx ↦ hx) hs.uniqueDiffOn
  have h_comp := g.iteratedFDerivWithin_comp_right hcd hs.uniqueDiffOn
    (hs.preimage g.continuous).uniqueDiffOn hg0 (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n (hs.preimage g.continuous) hg0,
    iteratedFDerivWithin_of_isOpen n hs hg0] at h_comp
  have h_deriv : iteratedDeriv n (fun c : ℂ ↦ h (c • v)) 0 =
      iteratedFDeriv ℂ n h 0 (fun _ ↦ v) := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    change (iteratedFDeriv ℂ n (h ∘ g) 0) (fun _ ↦ 1) = _
    rw [h_comp, ContinuousMultilinearMap.compContinuousLinearMap_apply, hg, zero_smul]
    simp [hg]
  rw [coeff_taylorAtZero, h_deriv, div_eq_inv_mul]

/-- Symmetrized `ℂ`-bilinear quadratic logarithmic form of an analytic function `h : (X → ℂ) → ℂ`
at `0`, satisfying `quadLogForm h v v = quadLogCoeff (taylorAtZero (fun c ↦ h (c • v)))`. -/
def quadLogForm (h : (X → ℂ) → ℂ) (u v : X → ℂ) : ℂ :=
  ((iteratedFDeriv ℂ 2 h 0 ![u, v] + iteratedFDeriv ℂ 2 h 0 ![v, u]) / 2 -
    iteratedFDeriv ℂ 1 h 0 ![u] * iteratedFDeriv ℂ 1 h 0 ![v]) / 2

private lemma quadLogForm_symm (h : (X → ℂ) → ℂ) (u v : X → ℂ) :
    quadLogForm h u v = quadLogForm h v u := by
  simp only [quadLogForm, add_comm, mul_comm]

private lemma quadLogForm_add_left (h : (X → ℂ) → ℂ) (u₁ u₂ v : X → ℂ) :
    quadLogForm h (u₁ + u₂) v = quadLogForm h u₁ v + quadLogForm h u₂ v := by
  have h1 : iteratedFDeriv ℂ 1 h 0 ![u₁ + u₂] =
      iteratedFDeriv ℂ 1 h 0 ![u₁] + iteratedFDeriv ℂ 1 h 0 ![u₂] := by
    have heq : ![u₁ + u₂] = Function.update ![u₁] 0 (u₁ + u₂) := by
      ext i; fin_cases i; rfl
    have heq1 : ![u₁] = Function.update ![u₁] 0 u₁ := by
      ext i; fin_cases i; rfl
    have heq2 : ![u₂] = Function.update ![u₁] 0 u₂ := by
      ext i; fin_cases i; rfl
    rw [heq, ContinuousMultilinearMap.map_update_add, ← heq1, ← heq2]
  have h2a : iteratedFDeriv ℂ 2 h 0 ![u₁ + u₂, v] =
      iteratedFDeriv ℂ 2 h 0 ![u₁, v] + iteratedFDeriv ℂ 2 h 0 ![u₂, v] := by
    have heq : ![u₁ + u₂, v] = Function.update ![u₁, v] 0 (u₁ + u₂) := by
      ext i; fin_cases i <;> rfl
    have heq1 : ![u₁, v] = Function.update ![u₁, v] 0 u₁ := by
      ext i; fin_cases i <;> rfl
    have heq2 : ![u₂, v] = Function.update ![u₁, v] 0 u₂ := by
      ext i; fin_cases i <;> rfl
    rw [heq, ContinuousMultilinearMap.map_update_add, ← heq1, ← heq2]
  have h2b : iteratedFDeriv ℂ 2 h 0 ![v, u₁ + u₂] =
      iteratedFDeriv ℂ 2 h 0 ![v, u₁] + iteratedFDeriv ℂ 2 h 0 ![v, u₂] := by
    have heq : ![v, u₁ + u₂] = Function.update ![v, u₁] 1 (u₁ + u₂) := by
      ext i; fin_cases i <;> rfl
    have heq1 : ![v, u₁] = Function.update ![v, u₁] 1 u₁ := by
      ext i; fin_cases i <;> rfl
    have heq2 : ![v, u₂] = Function.update ![v, u₁] 1 u₂ := by
      ext i; fin_cases i <;> rfl
    rw [heq, ContinuousMultilinearMap.map_update_add, ← heq1, ← heq2]
  simp only [quadLogForm, h1, h2a, h2b]
  ring

private lemma quadLogForm_smul_left (h : (X → ℂ) → ℂ) (c : ℂ) (u v : X → ℂ) :
    quadLogForm h (c • u) v = c * quadLogForm h u v := by
  have h1 : iteratedFDeriv ℂ 1 h 0 ![c • u] = c * iteratedFDeriv ℂ 1 h 0 ![u] := by
    have heq : ![c • u] = Function.update ![u] 0 (c • u) := by
      ext i; fin_cases i; rfl
    have heq1 : ![u] = Function.update ![u] 0 u := by
      ext i; fin_cases i; rfl
    rw [heq, ContinuousMultilinearMap.map_update_smul, ← heq1, smul_eq_mul]
  have h2a : iteratedFDeriv ℂ 2 h 0 ![c • u, v] = c * iteratedFDeriv ℂ 2 h 0 ![u, v] := by
    have heq : ![c • u, v] = Function.update ![u, v] 0 (c • u) := by
      ext i; fin_cases i <;> rfl
    have heq1 : ![u, v] = Function.update ![u, v] 0 u := by
      ext i; fin_cases i <;> rfl
    rw [heq, ContinuousMultilinearMap.map_update_smul, ← heq1, smul_eq_mul]
  have h2b : iteratedFDeriv ℂ 2 h 0 ![v, c • u] = c * iteratedFDeriv ℂ 2 h 0 ![v, u] := by
    have heq : ![v, c • u] = Function.update ![v, u] 1 (c • u) := by
      ext i; fin_cases i <;> rfl
    have heq1 : ![v, u] = Function.update ![v, u] 1 u := by
      ext i; fin_cases i <;> rfl
    rw [heq, ContinuousMultilinearMap.map_update_smul, ← heq1, smul_eq_mul]
  simp only [quadLogForm, h1, h2a, h2b]
  ring

private lemma quadLogForm_add_right (h : (X → ℂ) → ℂ) (u v₁ v₂ : X → ℂ) :
    quadLogForm h u (v₁ + v₂) = quadLogForm h u v₁ + quadLogForm h u v₂ := by
  rw [quadLogForm_symm, quadLogForm_add_left, quadLogForm_symm, quadLogForm_symm h v₂ u]

private lemma quadLogForm_smul_right (h : (X → ℂ) → ℂ) (c : ℂ) (u v : X → ℂ) :
    quadLogForm h u (c • v) = c * quadLogForm h u v := by
  rw [quadLogForm_symm, quadLogForm_smul_left, quadLogForm_symm]

private lemma quadLogForm_sum_left {ι : Type*} (s : Finset ι) (h : (X → ℂ) → ℂ)
    (u : ι → X → ℂ) (v : X → ℂ) :
    quadLogForm h (∑ i ∈ s, u i) v = ∑ i ∈ s, quadLogForm h (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : quadLogForm h 0 v = 0 := by
      simpa using quadLogForm_smul_left h 0 0 v
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, quadLogForm_add_left, ih]

private lemma quadLogForm_sum_right {ι : Type*} (s : Finset ι) (h : (X → ℂ) → ℂ)
    (u : X → ℂ) (v : ι → X → ℂ) :
    quadLogForm h u (∑ i ∈ s, v i) = ∑ i ∈ s, quadLogForm h u (v i) := by
  rw [quadLogForm_symm, quadLogForm_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ quadLogForm_symm h (v i) u

private lemma coeff_one_taylorAtZero_line {h : (X → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (v : X → ℂ) :
    PowerSeries.coeff 1 (taylorAtZero fun c : ℂ ↦ h (c • v)) = iteratedFDeriv ℂ 1 h 0 ![v] := by
  rw [coeff_taylorAtZero_line_of_analytic hh v 1]
  have harg : (fun _ : Fin 1 ↦ v) = ![v] := by ext i; fin_cases i; rfl
  rw [harg]
  simp

private lemma quadLogCoeff_taylorAtZero_line {h : (X → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (v : X → ℂ) :
    quadLogCoeff (taylorAtZero fun c : ℂ ↦ h (c • v)) = quadLogForm h v v := by
  have h1 := coeff_one_taylorAtZero_line hh v
  have h2 : PowerSeries.coeff 2 (taylorAtZero fun c : ℂ ↦ h (c • v)) =
      (2 : ℂ)⁻¹ * iteratedFDeriv ℂ 2 h 0 ![v, v] := by
    rw [coeff_taylorAtZero_line_of_analytic hh v 2]
    have harg : (fun _ : Fin 2 ↦ v) = ![v, v] := by ext i; fin_cases i <;> rfl
    rw [harg]
    norm_num
  simp only [quadLogCoeff, quadLogForm, h1, h2]
  ring

/-- **1-variable Rosati quadratic-form extraction:**
for an analytic function `h : (X → ℂ) → ℂ` with `h 0 = 1`, if a normalized 1-variable Rosati
multiplier `H` (`constantCoeff H = 1`) satisfies
`f(b_u • u + v) * f(u) * f((-b_v) • v) = f(u + (-b_v) • v) * f(b_u • u) * f(v) * H`
where `f(w) := taylorAtZero (fun c ↦ h (c • w))`, then
`quadLogCoeff H = 2 * (b_u + b_v) * quadLogForm h u v`! -/
theorem rosati_quadLogCoeff_eq {h : (X → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hh0 : h 0 = 1)
    (u v : X → ℂ) (b_u b_v : ℂ) {H : PowerSeries ℂ} (hH : PowerSeries.constantCoeff H = 1)
    (hros :
      let f (w : X → ℂ) := taylorAtZero fun c : ℂ ↦ h (c • w)
      f (b_u • u + v) * f u * f ((-b_v) • v) =
        f (u + (-b_v) • v) * f (b_u • u) * f v * H) :
    quadLogCoeff H = 2 * (b_u + b_v) * quadLogForm h u v := by
  let f (w : X → ℂ) : PowerSeries ℂ := taylorAtZero fun c : ℂ ↦ h (c • w)
  have hf0 (w : X → ℂ) : PowerSeries.constantCoeff (f w) = 1 := by
    simp [f, constantCoeff_taylorAtZero, hh0]
  have hmul0 (a b : PowerSeries ℂ) (ha : PowerSeries.constantCoeff a = 1)
      (hb : PowerSeries.constantCoeff b = 1) : PowerSeries.constantCoeff (a * b) = 1 := by
    rw [map_mul, ha, hb, mul_one]
  have hq := congrArg quadLogCoeff hros
  dsimp only at hq
  rw [quadLogCoeff_mul (hmul0 _ _ (hf0 _) (hf0 _)) (hf0 _),
    quadLogCoeff_mul (hf0 _) (hf0 _),
    quadLogCoeff_mul (hmul0 _ _ (hmul0 _ _ (hf0 _) (hf0 _)) (hf0 _)) hH,
    quadLogCoeff_mul (hmul0 _ _ (hf0 _) (hf0 _)) (hf0 _),
    quadLogCoeff_mul (hf0 _) (hf0 _)] at hq
  simp only [f, quadLogCoeff_taylorAtZero_line hh] at hq
  have hexp1 : quadLogForm h (b_u • u + v) (b_u • u + v) =
      b_u ^ 2 * quadLogForm h u u + 2 * b_u * quadLogForm h u v + quadLogForm h v v := by
    rw [quadLogForm_add_left, quadLogForm_add_right, quadLogForm_add_right,
      quadLogForm_smul_left, quadLogForm_smul_right, quadLogForm_smul_left,
      quadLogForm_smul_right, quadLogForm_symm h v u]
    ring
  have hexp2 : quadLogForm h (u + (-b_v) • v) (u + (-b_v) • v) =
      quadLogForm h u u - 2 * b_v * quadLogForm h u v + b_v ^ 2 * quadLogForm h v v := by
    rw [quadLogForm_add_left, quadLogForm_add_right, quadLogForm_add_right,
      quadLogForm_smul_left, quadLogForm_smul_right, quadLogForm_smul_left,
      quadLogForm_smul_right, quadLogForm_symm h v u]
    ring
  have hexp3 : quadLogForm h (b_u • u) (b_u • u) = b_u ^ 2 * quadLogForm h u u := by
    rw [quadLogForm_smul_left, quadLogForm_smul_right]; ring
  have hexp4 : quadLogForm h ((-b_v) • v) ((-b_v) • v) = b_v ^ 2 * quadLogForm h v v := by
    rw [quadLogForm_smul_left, quadLogForm_smul_right]; ring
  rw [hexp1, hexp2, hexp3, hexp4] at hq
  linear_combination -hq

/-- **1-variable Rosati + degree-1 doubling discharge of origin quadratic-ray conjugation:**
given two analytic normalized origin basis functions `h : (X → ℂ) → ℂ`, `h' : (X' → ℂ) → ℂ`
(`h 0 = 1`, `h' 0 = 1`), scales `(s, s')`, and separating eigenvalues `(b, b')` (`σ (b i) = b' (e i)`,
`b i + b j ≠ 0` — e.g. `b i = Φ i.1 (P.rE s)`), if:
1. the degree-1 basis coefficients conjugate (`σ (coeff 1 (f (e_i))) = coeff 1 (f' (e'_{e i}))`,
   discharged directly by `coeff_one_eq_of_doubling` from `M.cubical 2`), and
2. for every pair `(i, j)` of basis vectors, the 1-variable Rosati multipliers `(H, H')` conjugate
   (`PowerSeries.map σ H = H'`),
then for **EVERY** rational/natural direction vector `n : X → ℕ`, the degree-2 ray coefficient
conjugates: `σ (coeff 2 (f (s * n))) = coeff 2 (f' (s' * (n ∘ e⁻¹)))`! -/
theorem coeff_two_map_eq_of_linear_and_rosati
    {X' : Type} [Fintype X'] [DecidableEq X] [DecidableEq X']
    (σ : ℂ ≃+* ℂ) (e : X ≃ X')
    {h : (X → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hh0 : h 0 = 1)
    {h' : (X' → ℂ) → ℂ} (hh' : AnalyticAt ℂ h' 0) (hh'0 : h' 0 = 1)
    (s : X → ℂ) (s' : X' → ℂ)
    (b : X → ℂ) (b' : X' → ℂ)
    (hb : ∀ i, σ (b i) = b' (e i)) (hb_ne : ∀ i j, b i + b j ≠ 0)
    (h_lin : ∀ i : X,
      σ (PowerSeries.coeff 1 (taylorAtZero fun c : ℂ ↦ h (c • Pi.single i (s i)))) =
        PowerSeries.coeff 1 (taylorAtZero fun c : ℂ ↦ h' (c • Pi.single (e i) (s' (e i)))))
    (h_ros : ∀ i j : X,
      let u := Pi.single i (s i)
      let v := Pi.single j (s j)
      let u' := Pi.single (e i) (s' (e i))
      let v' := Pi.single (e j) (s' (e j))
      let f (w : X → ℂ) := taylorAtZero fun c : ℂ ↦ h (c • w)
      let f' (w : X' → ℂ) := taylorAtZero fun c : ℂ ↦ h' (c • w)
      ∃ H H' : PowerSeries ℂ,
        PowerSeries.constantCoeff H = 1 ∧
        PowerSeries.constantCoeff H' = 1 ∧
        PowerSeries.map (σ : ℂ →+* ℂ) H = H' ∧
        f (b i • u + v) * f u * f ((-b j) • v) =
          f (u + (-b j) • v) * f (b i • u) * f v * H ∧
        f' (b' (e i) • u' + v') * f' u' * f' ((-b' (e j)) • v') =
          f' (u' + (-b' (e j)) • v') * f' (b' (e i) • u') * f' v' * H')
    (n : X → ℕ) :
    σ (PowerSeries.coeff 2 (taylorAtZero fun c : ℂ ↦ h (c • fun i ↦ s i * (n i : ℂ)))) =
      PowerSeries.coeff 2
        (taylorAtZero fun c : ℂ ↦ h' (c • fun j ↦ s' j * (n (e.symm j) : ℂ))) := by
  have hQ_pair (i j : X) :
      σ (quadLogForm h (Pi.single i (s i)) (Pi.single j (s j))) =
        quadLogForm h' (Pi.single (e i) (s' (e i))) (Pi.single (e j) (s' (e j))) := by
    obtain ⟨H, H', hH, hH', hmap, hros1, hros2⟩ := h_ros i j
    have h1 := rosati_quadLogCoeff_eq hh hh0 (Pi.single i (s i)) (Pi.single j (s j)) (b i) (b j) hH hros1
    have h2 := rosati_quadLogCoeff_eq hh' hh'0 (Pi.single (e i) (s' (e i))) (Pi.single (e j) (s' (e j)))
      (b' (e i)) (b' (e j)) hH' hros2
    have hσq : σ (quadLogCoeff H) = quadLogCoeff H' := by
      change (σ : ℂ →+* ℂ) (quadLogCoeff H) = quadLogCoeff H'
      rw [map_quadLogCoeff, hmap]
    rw [h1, map_mul, map_mul, map_ofNat, map_add, hb i, hb j, h2] at hσq
    have hfac_ne : 2 * (b' (e i) + b' (e j)) ≠ 0 := by
      have hne1 : (2 : ℂ) * (b i + b j) ≠ 0 := mul_ne_zero two_ne_zero (hb_ne i j)
      have hne2 : σ ((2 : ℂ) * (b i + b j)) ≠ 0 := (map_ne_zero (σ : ℂ →+* ℂ)).2 hne1
      simpa only [map_mul, map_ofNat, map_add, hb i, hb j] using hne2
    exact mul_left_cancel₀ hfac_ne hσq
  let w : X → ℂ := fun i ↦ s i * (n i : ℂ)
  let w' : X' → ℂ := fun j ↦ s' j * (n (e.symm j) : ℂ)
  have hw_eq : w = ∑ i : X, (n i : ℂ) • Pi.single i (s i) := by
    ext i
    simp [w, Finset.sum_apply, Pi.single_apply, mul_comm]
  have hw'_eq : w' = ∑ i : X, (n i : ℂ) • Pi.single (e i) (s' (e i)) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single (e.symm j)]
    · simp [w', mul_comm]
    · intro i _ hi
      have hne : e i ≠ j := fun h ↦ hi (e.injective (by simpa using h))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlin_sum (v : X → ℂ) (hv : v = ∑ i : X, (n i : ℂ) • Pi.single i (s i)) :
      iteratedFDeriv ℂ 1 h 0 ![v] = ∑ i : X, (n i : ℂ) * iteratedFDeriv ℂ 1 h 0 ![Pi.single i (s i)] := by
    let L : (X → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ iteratedFDeriv ℂ 1 h 0 ![x]
        map_add' := fun x y ↦ by
          have h1 : ![x + y] = Function.update ![x] 0 (x + y) := by ext i; fin_cases i; rfl
          have h2 : ![x] = Function.update ![x] 0 x := by ext i; fin_cases i; rfl
          have h3 : ![y] = Function.update ![x] 0 y := by ext i; fin_cases i; rfl
          rw [h1, ContinuousMultilinearMap.map_update_add, ← h2, ← h3]
        map_smul' := fun c x ↦ by
          have h1 : ![c • x] = Function.update ![x] 0 (c • x) := by ext i; fin_cases i; rfl
          have h2 : ![x] = Function.update ![x] 0 x := by ext i; fin_cases i; rfl
          rw [h1, ContinuousMultilinearMap.map_update_smul, ← h2]
          rfl }
    change L v = ∑ i : X, (n i : ℂ) * L (Pi.single i (s i))
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hlin'_sum :
      iteratedFDeriv ℂ 1 h' 0 ![w'] =
        ∑ i : X, (n i : ℂ) * iteratedFDeriv ℂ 1 h' 0 ![Pi.single (e i) (s' (e i))] := by
    let L' : (X' → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ iteratedFDeriv ℂ 1 h' 0 ![x]
        map_add' := fun x y ↦ by
          have h1 : ![x + y] = Function.update ![x] 0 (x + y) := by ext i; fin_cases i; rfl
          have h2 : ![x] = Function.update ![x] 0 x := by ext i; fin_cases i; rfl
          have h3 : ![y] = Function.update ![x] 0 y := by ext i; fin_cases i; rfl
          rw [h1, ContinuousMultilinearMap.map_update_add, ← h2, ← h3]
        map_smul' := fun c x ↦ by
          have h1 : ![c • x] = Function.update ![x] 0 (c • x) := by ext i; fin_cases i; rfl
          have h2 : ![x] = Function.update ![x] 0 x := by ext i; fin_cases i; rfl
          rw [h1, ContinuousMultilinearMap.map_update_smul, ← h2]
          rfl }
    change L' w' = ∑ i : X, (n i : ℂ) * L' (Pi.single (e i) (s' (e i)))
    rw [hw'_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hc1 : σ (PowerSeries.coeff 1 (taylorAtZero fun c : ℂ ↦ h (c • w))) =
      PowerSeries.coeff 1 (taylorAtZero fun c : ℂ ↦ h' (c • w')) := by
    rw [coeff_one_taylorAtZero_line hh, coeff_one_taylorAtZero_line hh', hlin_sum w hw_eq, hlin'_sum,
      map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_natCast, ← coeff_one_taylorAtZero_line hh, ← coeff_one_taylorAtZero_line hh',
      h_lin i]
  have hQ_w : σ (quadLogForm h w w) = quadLogForm h' w' w' := by
    rw [hw_eq, hw'_eq, quadLogForm_sum_left, quadLogForm_sum_left, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quadLogForm_sum_right, quadLogForm_sum_right, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [quadLogForm_smul_left, quadLogForm_smul_right, quadLogForm_smul_left, quadLogForm_smul_right,
      map_mul, map_mul, map_natCast, map_natCast, hQ_pair i j]
  have hq1 := quadLogCoeff_taylorAtZero_line hh w
  have hq2 := quadLogCoeff_taylorAtZero_line hh' w'
  have h2_eq1 : PowerSeries.coeff 2 (taylorAtZero fun c : ℂ ↦ h (c • w)) =
      quadLogForm h w w + PowerSeries.coeff 1 (taylorAtZero fun c : ℂ ↦ h (c • w)) ^ 2 / 2 := by
    unfold quadLogCoeff at hq1; linear_combination hq1
  have h2_eq2 : PowerSeries.coeff 2 (taylorAtZero fun c : ℂ ↦ h' (c • w')) =
      quadLogForm h' w' w' + PowerSeries.coeff 1 (taylorAtZero fun c : ℂ ↦ h' (c • w')) ^ 2 / 2 := by
    unfold quadLogCoeff at hq2; linear_combination hq2
  change σ (PowerSeries.coeff 2 (taylorAtZero fun c : ℂ ↦ h (c • w))) =
    PowerSeries.coeff 2 (taylorAtZero fun c : ℂ ↦ h' (c • w'))
  rw [h2_eq1, h2_eq2, map_add, map_div₀, map_pow, map_ofNat, hQ_w, hc1]

/-- On any 1-variable Taylor arc through `e 0`, a global frame `w : (L.mul N.inv).IsFrame w` of two
line bundles with equal Hermitian form `B` identifies the normalized coordinate ratio:
`taylorAtZero (η(c•v)/η(0)) = taylorAtZero (θ(c•v)/θ(0)) * (C d⁻¹ * w(i,j) t)` with constant term `1`. -/
theorem taylorArc_frame_ratio_eq
    {S : Scheme.{0}} {ι κ : Type}
    {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)} {Λ : Submodule ℤ (X → ℂ)} [IsFullRankLattice Λ]
    {L : LineBundle S ι} {N : LineBundle S κ} {B : ThetaTori.LatticeForm Λ}
    {χ ψ : (X → ℂ) → ℂ} {θ : (X → ℂ) → ι → ℂ} {η : (X → ℂ) → κ → ℂ}
    (H : HasThetaCoords Λ e L B χ θ) (K : HasThetaCoords Λ e N B ψ η)
    (hol : ∀ z, HolomorphicAt e z) (period : ∀ l ∈ Λ, ∀ z, e (z + l) = e z)
    {w : ι × κ → PointFn S} (hw : (L.mul N.inv).IsFrame w) (i : ι) (j : κ)
    (hi : θ 0 i ≠ 0) (hj : η 0 j ≠ 0)
    (v : X → ℂ) {t : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ S}
    (ht : ∀ (U : S.Opens) (g : PointFn S), g.IsRegularOn U → LandsIn (e 0) U →
      LandsIn t U ∧ g _ t = taylorAtZero fun c : ℂ ↦ g _ (e (c • v))) :
    let W : PowerSeries ℂ := w (i, j) _ t
    let H_ser : PowerSeries ℂ := PowerSeries.C (PowerSeries.constantCoeff W)⁻¹ * W
    LandsIn t ((L.mul N.inv).opens (i, j)) ∧
    PowerSeries.constantCoeff H_ser = 1 ∧
    taylorAtZero (fun c : ℂ ↦ η (c • v) j / η 0 j) =
      taylorAtZero (fun c : ℂ ↦ θ (c • v) i / θ 0 i) * H_ser := by
  obtain ⟨c₀, hcθ⟩ := (H.riemannForm_eq_of_isFrame K hw hol period).2.2
  let g := w (i, j)
  let d₀ : ℂ := g _ (e 0)
  have hz : LandsIn (e 0) ((L.mul N.inv).opens (i, j)) :=
    landsIn_inf.mpr ⟨(H.hasFieldCoords 0 i).1.2 hi.isUnit, (K.hasFieldCoords 0 j).1.2 hj.isUnit⟩
  have hd₀_ne : d₀ ≠ 0 := (hw.2 (i, j) _ (e 0) hz).ne_zero
  obtain ⟨ht_lands, ht_eq⟩ := ht _ g (hw.1.1 (i, j)) hz
  have hd_eq : PowerSeries.constantCoeff (g _ t) = d₀ := by
    rw [ht_eq, constantCoeff_taylorAtZero]
    simp [d₀]
  have hd_eq_val : d₀ = c₀ * η 0 j / θ 0 i := by
    have h0 := hcθ i j 0 hi hj
    simpa only [sub_self, zero_div, Complex.exp_zero, mul_one] using h0
  refine ⟨ht_lands, ?_, ?_⟩
  · change PowerSeries.constantCoeff (PowerSeries.C (PowerSeries.constantCoeff (g _ t))⁻¹ * g _ t) = 1
    rw [map_mul, PowerSeries.constantCoeff_C, hd_eq, inv_mul_cancel₀ hd₀_ne]
  · let path (c : ℂ) := c • v
    have hpath : AnalyticAt ℂ path 0 := by dsimp [path]; fun_prop
    have hreg : AnalyticAt ℂ (fun c ↦ g _ (e (path c))) 0 :=
      ((hol 0 (hw.1.1 (i, j)) hz).2).comp_of_eq hpath (by simp [path])
    have hθ : AnalyticAt ℂ (fun c ↦ θ (path c) i) 0 :=
      ((differentiable_of_mem_thetaSpace (H.mem_thetaSpace i)).comp
        (show Differentiable ℂ path by dsimp [path]; fun_prop)).analyticAt 0
    have hη : AnalyticAt ℂ (fun c ↦ η (path c) j) 0 :=
      ((differentiable_of_mem_thetaSpace (K.mem_thetaSpace j)).comp
        (show Differentiable ℂ path by dsimp [path]; fun_prop)).analyticAt 0
    have hmul_eq :
        taylorAtZero (fun c ↦ g _ (e (path c)) * (θ (path c) i / θ 0 i)) =
          taylorAtZero (fun c ↦ d₀ * (η (path c) j / η 0 j)) := by
      apply taylorAtZero_eq_of_germ
      filter_upwards [hθ.continuousAt.eventually_ne (by simpa [path] using hi),
        hη.continuousAt.eventually_ne (by simpa [path] using hj)] with z₀ hz₀ hη₀
      have h := hcθ i j (path z₀) hz₀ hη₀
      simp only [sub_self, zero_div, Complex.exp_zero, mul_one] at h
      change g _ (e (path z₀)) * (θ (path z₀) i / θ 0 i) = d₀ * (η (path z₀) j / η 0 j)
      change g _ (e (path z₀)) = _ at h
      rw [h, hd_eq_val]
      field_simp [hi, hj, hz₀, hη₀]
    rw [taylorAtZero_mul hreg hθ.div_const, taylorAtZero_mul analyticAt_const hη.div_const,
      taylorAtZero_const] at hmul_eq
    have hres := congrArg (PowerSeries.C d₀⁻¹ * ·) hmul_eq
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd₀_ne, map_one, one_mul] at hres
    change taylorAtZero (fun c ↦ η (path c) j / η 0 j) =
      taylorAtZero (fun c ↦ θ (path c) i / θ 0 i) * (PowerSeries.C (PowerSeries.constantCoeff (g _ t))⁻¹ * g _ t)
    rw [hd_eq, ht_eq]
    calc taylorAtZero (fun c ↦ η (path c) j / η 0 j)
        = PowerSeries.C d₀⁻¹ * taylorAtZero (fun c ↦ g _ (e (path c))) *
            taylorAtZero (fun c ↦ θ (path c) i / θ 0 i) := hres.symm
      _ = taylorAtZero (fun c ↦ θ (path c) i / θ 0 i) *
            (PowerSeries.C d₀⁻¹ * taylorAtZero (fun c ↦ g _ (e (path c)))) := by ring

private lemma pullForm_two_smul {Λ : Submodule ℤ (X → ℂ)} (B : ThetaTori.LatticeForm Λ) :
    pullForm (2 • ContinuousLinearMap.id ℂ (X → ℂ)) B = 4 • B := by
  ext z w
  change B (2 • z) (2 • w) = (4 : ℕ) • B z w
  rw [map_nsmul]
  simp only [FunLike.coe_smul, Pi.smul_apply, map_nsmul, smul_smul]
  rfl

private lemma map_normalized_frame_arc
    {S : Scheme.{0}} {U : S.Opens} {g : PointFn S} (hg : g.IsRegularOn U)
    (σ : ℂ ≃+* ℂ) {t : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ S} (ht : LandsIn t U) :
    PowerSeries.map (σ : ℂ →+* ℂ)
      (PowerSeries.C (PowerSeries.constantCoeff (g _ t))⁻¹ * g _ t) =
      PowerSeries.C (PowerSeries.constantCoeff
        (g _ (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t)))⁻¹ *
        g _ (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t) := by
  have hmap_W : PowerSeries.map (σ : ℂ →+* ℂ) (g _ t) =
      g _ (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t) :=
    (hg (CommRingCat.ofHom (PowerSeries.map (σ : ℂ →+* ℂ))) t ht).symm
  have hcc (p : PowerSeries ℂ) :
      (σ : ℂ →+* ℂ) (PowerSeries.constantCoeff p) =
        PowerSeries.constantCoeff (PowerSeries.map (σ : ℂ →+* ℂ) p) := by
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]
  rw [map_mul, PowerSeries.map_C, map_inv₀, hcc, hmap_W]

private lemma taylorAtZero_pow_four_arc {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    taylorAtZero (fun c : ℂ ↦ f c ^ 4) = (taylorAtZero f) ^ 4 := by
  have hm2 := taylorAtZero_mul hf hf
  have hm3 := taylorAtZero_mul (f := fun c ↦ f c * f c) (g := f) (hf.mul hf) hf
  have hm4 := taylorAtZero_mul (f := fun c ↦ f c * f c * f c) (g := f) ((hf.mul hf).mul hf) hf
  have h4fun : (fun c : ℂ ↦ f c ^ 4) = fun c ↦ ((f c * f c) * f c) * f c := by
    funext c; ring
  rw [h4fun, hm4, hm3, hm2]; ring

private lemma coeff_one_map_eq_of_doubling_arc
    {X X' O ι : Type} [Fintype X] [Fintype X'] [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] (σ : ℂ ≃+* ℂ)
    {U : Uniformisation A (X → ℂ)} {U' : Uniformisation A (X' → ℂ)}
    {N : LineBundle A.left ι}
    {B₀ : ThetaTori.LatticeForm U.lattice} {B₀' : ThetaTori.LatticeForm U'.lattice}
    {χ : (X → ℂ) → ℂ} {θ : (X → ℂ) → ι → ℂ}
    {χ' : (X' → ℂ) → ℂ} {θ' : (X' → ℂ) → ι → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N B₀ χ θ)
    (H' : HasThetaCoords U'.lattice (atGeneric U'.expMap) N B₀' χ' θ')
    (h_cub_pic : (N.pow 4).picClass = (N.pull (2 • 𝟙 A).left).picClass)
    (k : ι) (hk : θ 0 k ≠ 0) (hk' : θ' 0 k ≠ 0)
    (v : X → ℂ) (v' : X' → ℂ)
    {t : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ A.left}
    (ht : ∀ (U_op : A.left.Opens) (g : PointFn A.left), g.IsRegularOn U_op →
      LandsIn (atGeneric U.expMap 0) U_op →
      LandsIn t U_op ∧ g _ t = taylorAtZero fun c : ℂ ↦ g _ (atGeneric U.expMap (c • v)))
    (ht' : ∀ (U_op : A.left.Opens) (g : PointFn A.left), g.IsRegularOn U_op →
      LandsIn (atGeneric U'.expMap 0) U_op →
      LandsIn (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t) U_op ∧
        g _ (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t) =
          taylorAtZero fun c : ℂ ↦ g _ (atGeneric U'.expMap (c • v'))) :
    σ (PowerSeries.coeff 1 (taylorAtZero fun c : ℂ ↦ θ (c • v) k / θ 0 k)) =
      PowerSeries.coeff 1 (taylorAtZero fun c : ℂ ↦ θ' (c • v') k / θ' 0 k) := by
  obtain ⟨w₂, hw₂⟩ := LineBundle.picClass_eq_iff.mp h_cub_pic
  have hQ₂ (z : X → ℂ) :
      atGeneric U.expMap ((2 • ContinuousLinearMap.id ℂ _) z) =
        atGeneric U.expMap z ≫ (2 • 𝟙 A).left := by
    have hcomp : U.expMap (2 • z) = U.expMap z ≫ (2 • 𝟙 A) := by
      rw [map_nsmul, comp_nsmul, Category.comp_id]
    change atGeneric U.expMap (2 • z) = _
    simp only [atGeneric, hcomp, Over.comp_left, Category.assoc]
  have hQ₂' (z : X' → ℂ) :
      atGeneric U'.expMap ((2 • ContinuousLinearMap.id ℂ _) z) =
        atGeneric U'.expMap z ≫ (2 • 𝟙 A).left := by
    have hcomp : U'.expMap (2 • z) = U'.expMap z ≫ (2 • 𝟙 A) := by
      rw [map_nsmul, comp_nsmul, Category.comp_id]
    change atGeneric U'.expMap (2 • z) = _
    simp only [atGeneric, hcomp, Over.comp_left, Category.assoc]
  have hB₂ : pullForm (2 • ContinuousLinearMap.id ℂ (X → ℂ)) B₀ = 4 • B₀ := pullForm_two_smul B₀
  have hB₂' : pullForm (2 • ContinuousLinearMap.id ℂ (X' → ℂ)) B₀' = 4 • B₀' := pullForm_two_smul B₀'
  let H_pull₂ : HasThetaCoords U.lattice (atGeneric U.expMap) (N.pull (2 • 𝟙 A).left) (4 • B₀) _ _ :=
    hB₂ ▸ H.pull (2 • ContinuousLinearMap.id ℂ _) hQ₂ (fun l hl ↦ U.lattice.nsmul_mem hl 2)
  let H_pull₂' : HasThetaCoords U'.lattice (atGeneric U'.expMap) (N.pull (2 • 𝟙 A).left) (4 • B₀') _ _ :=
    hB₂' ▸ H'.pull (2 • ContinuousLinearMap.id ℂ _) hQ₂' (fun l hl ↦ U'.lattice.nsmul_mem hl 2)
  obtain ⟨ht_lands, hH1_cc, hH1_eq⟩ := taylorArc_frame_ratio_eq (H.pow 4) H_pull₂
    U.holomorphicAt U.atGeneric_add_of_mem hw₂ (fun _ ↦ k) k
    (by simpa [Finset.prod_const] using pow_ne_zero 4 hk) (by simpa using hk) v ht
  obtain ⟨_, hH1'_cc, hH1'_eq⟩ := taylorArc_frame_ratio_eq (H'.pow 4) H_pull₂'
    U'.holomorphicAt U'.atGeneric_add_of_mem hw₂ (fun _ ↦ k) k
    (by simpa [Finset.prod_const] using pow_ne_zero 4 hk') (by simpa using hk') v' ht'
  have hmap_H := map_normalized_frame_arc (hw₂.1.1 (fun _ ↦ k, k)) σ ht_lands
  have han : AnalyticAt ℂ (fun c : ℂ ↦ θ (c • v) k / θ 0 k) 0 :=
    (((differentiable_of_mem_thetaSpace (H.mem_thetaSpace k)).comp
      (show Differentiable ℂ (fun c : ℂ ↦ c • v) by fun_prop)).analyticAt 0).div_const
  have han' : AnalyticAt ℂ (fun c : ℂ ↦ θ' (c • v') k / θ' 0 k) 0 :=
    (((differentiable_of_mem_thetaSpace (H'.mem_thetaSpace k)).comp
      (show Differentiable ℂ (fun c : ℂ ↦ c • v') by fun_prop)).analyticAt 0).div_const
  have h_resc1 : taylorAtZero (fun c : ℂ ↦ θ ((2 • ContinuousLinearMap.id ℂ _) (c • v)) k /
      θ ((2 • ContinuousLinearMap.id ℂ _) 0) k) =
      PowerSeries.rescale 2 (taylorAtZero fun c : ℂ ↦ θ (c • v) k / θ 0 k) := by
    have harg : (fun c : ℂ ↦ θ ((2 • ContinuousLinearMap.id ℂ _) (c • v)) k /
        θ ((2 • ContinuousLinearMap.id ℂ _) 0) k) =
        fun c : ℂ ↦ θ ((2 * c) • v) k / θ 0 k := by
      funext c
      have h2 : (2 • ContinuousLinearMap.id ℂ _) (c • v) = (2 * c) • v := by
        change 2 • (c • v) = (2 * c) • v
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; norm_num
      rw [h2, map_zero]
    rw [harg]
    exact taylorAtZero_comp_mul (2 : ℂ) (fun c : ℂ ↦ θ (c • v) k / θ 0 k)
  have h_resc2 : taylorAtZero (fun c : ℂ ↦ θ' ((2 • ContinuousLinearMap.id ℂ _) (c • v')) k /
      θ' ((2 • ContinuousLinearMap.id ℂ _) 0) k) =
      PowerSeries.rescale 2 (taylorAtZero fun c : ℂ ↦ θ' (c • v') k / θ' 0 k) := by
    have harg : (fun c : ℂ ↦ θ' ((2 • ContinuousLinearMap.id ℂ _) (c • v')) k /
        θ' ((2 • ContinuousLinearMap.id ℂ _) 0) k) =
        fun c : ℂ ↦ θ' ((2 * c) • v') k / θ' 0 k := by
      funext c
      have h2 : (2 • ContinuousLinearMap.id ℂ _) (c • v') = (2 * c) • v' := by
        change 2 • (c • v') = (2 * c) • v'
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; norm_num
      rw [h2, map_zero]
    rw [harg]
    exact taylorAtZero_comp_mul (2 : ℂ) (fun c : ℂ ↦ θ' (c • v') k / θ' 0 k)
  have h_pow1 : taylorAtZero (fun c : ℂ ↦ (∏ _ : Fin 4, θ (c • v) k) / (∏ _ : Fin 4, θ 0 k)) =
      (taylorAtZero fun c : ℂ ↦ θ (c • v) k / θ 0 k) ^ 4 := by
    have harg : (fun c : ℂ ↦ (∏ _ : Fin 4, θ (c • v) k) / (∏ _ : Fin 4, θ 0 k)) =
        fun c : ℂ ↦ (θ (c • v) k / θ 0 k) ^ 4 := by
      funext c; simp [Finset.prod_const, div_pow]
    rw [harg]
    exact taylorAtZero_pow_four_arc han
  have h_pow2 : taylorAtZero (fun c : ℂ ↦ (∏ _ : Fin 4, θ' (c • v') k) / (∏ _ : Fin 4, θ' 0 k)) =
      (taylorAtZero fun c : ℂ ↦ θ' (c • v') k / θ' 0 k) ^ 4 := by
    have harg : (fun c : ℂ ↦ (∏ _ : Fin 4, θ' (c • v') k) / (∏ _ : Fin 4, θ' 0 k)) =
        fun c : ℂ ↦ (θ' (c • v') k / θ' 0 k) ^ 4 := by
      funext c; simp [Finset.prod_const, div_pow]
    rw [harg]
    exact taylorAtZero_pow_four_arc han'
  dsimp only [Function.comp_apply] at hH1_eq hH1'_eq
  rw [h_resc1, h_pow1] at hH1_eq
  rw [h_resc2, h_pow2] at hH1'_eq
  have hc1a := coeff_one_eq_of_doubling (by simp [constantCoeff_taylorAtZero, div_self hk]) hH1_cc hH1_eq
  have hc1b := coeff_one_eq_of_doubling (by simp [constantCoeff_taylorAtZero, div_self hk']) hH1'_cc hH1'_eq
  rw [hc1a, hc1b, map_neg, map_div₀, map_ofNat]
  have hcoeff1 : σ (PowerSeries.coeff 1
      (PowerSeries.C (PowerSeries.constantCoeff (w₂ (fun _ ↦ k, k) _ t))⁻¹ *
        w₂ (fun _ ↦ k, k) _ t)) =
      PowerSeries.coeff 1
        (PowerSeries.C (PowerSeries.constantCoeff
          (w₂ (fun _ ↦ k, k) _ (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t)))⁻¹ *
          w₂ (fun _ ↦ k, k) _ (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t)) := by
    change (σ : ℂ →+* ℂ) _ = _
    rw [← hmap_H, PowerSeries.coeff_map]
  rw [hcoeff1]

/-- **Geometric 1-variable Rosati + cubical discharge of origin quadratic-ray conjugation:**
given two complex uniformisations `(U, H)` on `(E, Φ)` and `(U', H')` on
`E' = WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding` of the SAME integral CM abelian
scheme `A` with product `T = A × A`, a symmetric cubical line bundle `N`
(`(N.pow 4).picClass = (N.pull (2 • 𝟙 A).left).picClass`) with Rosati symmetry for a purely
imaginary CM integer `b : 𝓞 E` (`star b = -b`, `∀ i j, Φ i b + Φ j b ≠ 0` — e.g. `b = P.rEInt`),
and conjugate 1-variable Taylor arcs along the basis rays on `A` and basis-pair rays on `T`,
proves that the **degree-2 origin basis Taylor coefficient conjugates along EVERY ray `n`:**
`σ (coeff 2 (taylorAtZero (fun c ↦ θ (c • (s * n)) k / θ 0 k))) =
  coeff 2 (taylorAtZero (fun c ↦ θ' (c • (s' * (n ∘ e⁻¹))) k / θ' 0 k))`! -/
theorem coeff_two_map_eq_of_hasThetaCoords_and_rosati
    {E n O ι : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [CommRing O] [ValuativeArc O]
    {A T : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [IsAbelianScheme T] [ModuleObj (𝓞 E) A]
    (σ : ℂ ≃+* ℂ)
    {U : Uniformisation A (InfinitePlace E × n → ℂ)}
    {V : Uniformisation T (Fin 2 × (InfinitePlace E × n) → ℂ)}
    {U' : Uniformisation A (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ)}
    {V' : Uniformisation T (Fin 2 × (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n) → ℂ)}
    {N : LineBundle A.left ι}
    {χ : (InfinitePlace E × n → ℂ) → ℂ} {θ : (InfinitePlace E × n → ℂ) → ι → ℂ}
    {χ' : (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ) → ℂ}
    {θ' : (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ) → ι → ℂ}
    {q : ℕ} {s : InfinitePlace E × n → ℂ}
    {s' : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (H' : HasThetaCoords U'.lattice (atGeneric U'.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ' θ')
    (px py : T ⟶ A)
    (hx : ∀ z, V.expMap z ≫ px = U.expMap (fun i ↦ z (0, i)))
    (hy : ∀ z, V.expMap z ≫ py = U.expMap (fun i ↦ z (1, i)))
    (hx' : ∀ z, V'.expMap z ≫ px = U'.expMap (fun i ↦ z (0, i)))
    (hy' : ∀ z, V'.expMap z ≫ py = U'.expMap (fun i ↦ z (1, i)))
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E n b z) = b • U.expMap z)
    (he' : ∀ (b : 𝓞 E) z,
      U'.expMap (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) n
        ⟨(b : E), b.2⟩ z) = b • U'.expMap z)
    (h_cub_pic : (N.pow 4).picClass = (N.pull (2 • 𝟙 A).left).picClass)
    (b : 𝓞 E) (hb_star : star b = -b)
    (hb_sum_ne : ∀ i j : InfinitePlace E, Φ i (b : E) + Φ j (b : E) ≠ 0)
    (h_ros_pic : N.picClass.pairing (b • px) py = N.picClass.pairing px (star b • py))
    (k : ι) (hk : θ 0 k ≠ 0) (hk' : θ' 0 k ≠ 0)
    -- Conjugate 1-variable basis arcs on `A`
    (h_arc₁ :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
      ∀ i : InfinitePlace E × n,
        ∃ (t : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ A.left),
          (∀ (U_op : A.left.Opens) (g : PointFn A.left), g.IsRegularOn U_op →
            LandsIn (atGeneric U.expMap 0) U_op →
            LandsIn t U_op ∧ g _ t = taylorAtZero fun c : ℂ ↦
              g _ (atGeneric U.expMap (c • Pi.single i (s i)))) ∧
          (∀ (U_op : A.left.Opens) (g : PointFn A.left), g.IsRegularOn U_op →
            LandsIn (atGeneric U'.expMap 0) U_op →
            LandsIn (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t) U_op ∧
              g _ (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t) =
                taylorAtZero fun c : ℂ ↦
                  g _ (atGeneric U'.expMap (c • Pi.single (e i.1, i.2) (s' (e i.1, i.2))))))
    -- Conjugate 1-variable basis-pair arcs on `T = A × A`
    (h_arc₂ :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
      ∀ i j : InfinitePlace E × n,
        let v_pair : Fin 2 × (InfinitePlace E × n) → ℂ := fun p ↦
          Fin.cases (Pi.single (M := fun _ : InfinitePlace E × n ↦ ℂ) i (s i) p.2)
            (fun _ ↦ Pi.single (M := fun _ : InfinitePlace E × n ↦ ℂ) j (s j) p.2) p.1
        let v_pair' : Fin 2 × (InfinitePlace E' × n) → ℂ := fun p ↦
          Fin.cases (Pi.single (M := fun _ : InfinitePlace E' × n ↦ ℂ) (e i.1, i.2) (s' (e i.1, i.2)) p.2)
            (fun _ ↦ Pi.single (M := fun _ : InfinitePlace E' × n ↦ ℂ) (e j.1, j.2) (s' (e j.1, j.2)) p.2) p.1
        ∃ (t : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ T.left),
          (∀ (U_op : T.left.Opens) (g : PointFn T.left), g.IsRegularOn U_op →
            LandsIn (atGeneric V.expMap 0) U_op →
            LandsIn t U_op ∧ g _ t = taylorAtZero fun c : ℂ ↦
              g _ (atGeneric V.expMap (c • v_pair))) ∧
          (∀ (U_op : T.left.Opens) (g : PointFn T.left), g.IsRegularOn U_op →
            LandsIn (atGeneric V'.expMap 0) U_op →
            LandsIn (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t) U_op ∧
              g _ (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t) =
                taylorAtZero fun c : ℂ ↦
                  g _ (atGeneric V'.expMap (c • v_pair'))))
    (m : InfinitePlace E × n → ℕ) :
    let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
    let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
    σ (PowerSeries.coeff 2
        (taylorAtZero fun c : ℂ ↦ θ (c • fun i ↦ s i * (m i : ℂ)) k / θ 0 k)) =
      PowerSeries.coeff 2
        (taylorAtZero fun c : ℂ ↦ θ' (c • fun j ↦ s' j * (m (e.symm j.1, j.2) : ℂ)) k / θ' 0 k) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let eU : InfinitePlace E × n ≃ InfinitePlace E' × n := Equiv.prodCongr e (Equiv.refl n)
  let h : (InfinitePlace E × n → ℂ) → ℂ := fun z ↦ θ z k / θ 0 k
  let h' : (InfinitePlace E' × n → ℂ) → ℂ := fun z ↦ θ' z k / θ' 0 k
  have hh : AnalyticAt ℂ h 0 :=
    (analyticAt_of_eventually_differentiableAt
      (.of_forall (differentiable_of_mem_thetaSpace (H.mem_thetaSpace k)))).div_const
  have hh' : AnalyticAt ℂ h' 0 :=
    (analyticAt_of_eventually_differentiableAt
      (.of_forall (differentiable_of_mem_thetaSpace (H'.mem_thetaSpace k)))).div_const
  have hh0 : h 0 = 1 := div_self hk
  have hh'0 : h' 0 = 1 := div_self hk'
  let b_val : InfinitePlace E × n → ℂ := fun i ↦ Φ i.1 (b : E)
  let b'_val : InfinitePlace E' × n → ℂ := fun i ↦ Φ i.1 ((b : E) : E')
  have hb_conj (i : InfinitePlace E × n) : σ (b_val i) = b'_val (eU i) :=
    CMType.conjBy_Phi σ i.1 (b : E)
  let B₀ : ThetaTori.LatticeForm U.lattice :=
    pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E × n → ℂ)) (fockForm (InfinitePlace E × n))
  let B₀' : ThetaTori.LatticeForm U'.lattice :=
    pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E' × n → ℂ)) (fockForm (InfinitePlace E' × n))
  have h_lin (i : InfinitePlace E × n) :
      σ (PowerSeries.coeff 1 (taylorAtZero fun c : ℂ ↦ h (c • Pi.single i (s i)))) =
        PowerSeries.coeff 1 (taylorAtZero fun c : ℂ ↦ h' (c • Pi.single (eU i) (s' (eU i)))) := by
    obtain ⟨t, ht, ht'⟩ := h_arc₁ i
    exact coeff_one_map_eq_of_doubling_arc σ H H' h_cub_pic k hk hk'
      (Pi.single i (s i)) (Pi.single (eU i) (s' (eU i))) ht ht'
  -- Step 2: Build the Rosati line bundles `L₁, L₂` on `T = A × A` and their global frame `w_ros`
  let D (a c : 𝓞 E) := rowMap (axis (n := n) a) (axis c)
  let D' (a c : 𝓞 E) := rowMap (axis (E := E') (n := n) ⟨(a : E), a.2⟩)
    (axis (E := E') (n := n) ⟨(c : E), c.2⟩)
  let d (a c : 𝓞 E) := a • px + c • py
  have heq (a c : 𝓞 E) (z) : U.expMap (D a c z) = V.expMap z ≫ d a c := by
    change U.expMap ((cmActionFock E n a) (fun i ↦ z (0, i)) +
      (cmActionFock E n c) (fun i ↦ z (1, i))) = _
    simp [d, map_add, he, comp_add, ModuleObj.comp_smul, hx, hy]
  have heq' (a c : 𝓞 E) (z) : U'.expMap (D' a c z) = V'.expMap z ≫ d a c := by
    change U'.expMap ((cmActionFock E' n ⟨(a : E), a.2⟩) (fun i ↦ z (0, i)) +
      (cmActionFock E' n ⟨(c : E), c.2⟩) (fun i ↦ z (1, i))) = _
    simp only [d, map_add, comp_add, ModuleObj.comp_smul, hx', hy']
    rw [he', he']
  have hrow (a c : 𝓞 E) := H.pull (D a c) (f := (d a c).left) (e' := atGeneric V.expMap)
    (fun z ↦ by simp [atGeneric, heq, ← Over.comp_left]) (fun l (hl : l ∈ V.lattice) ↦
      (U.eq_zero_iff _).mpr (by rw [heq, (V.eq_zero_iff _).mp hl]; simpa using (heq a c 0).symm))
  have hrow' (a c : 𝓞 E) := H'.pull (D' a c) (f := (d a c).left) (e' := atGeneric V'.expMap)
    (fun z ↦ by simp [atGeneric, heq', ← Over.comp_left]) (fun l (hl : l ∈ V'.lattice) ↦
      (U'.eq_zero_iff _).mpr (by rw [heq', (V'.eq_zero_iff _).mp hl]; simpa using (heq' a c 0).symm))
  let B₁ := pullForm (D 1 (star b)) B₀ + pullForm (D b 0) B₀ + pullForm (D 0 1) B₀
  let B₁' := pullForm (D' 1 (star b)) B₀' + pullForm (D' b 0) B₀' + pullForm (D' 0 1) B₀'
  have hform : pullForm (D b 1) B₀ + pullForm (D 1 0) B₀ + pullForm (D 0 (star b)) B₀ = B₁ := by
    apply ContinuousLinearMap.ext; intro z; apply ContinuousLinearMap.ext; intro w
    simp only [B₁, B₀, D, _root_.add_apply, form_row_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [axis, coe_star_ringOfIntegers, map_star_complex, mul_add, add_mul]; ring
  have hform' : pullForm (D' b 1) B₀' + pullForm (D' 1 0) B₀' + pullForm (D' 0 (star b)) B₀' = B₁' := by
    let b' : 𝓞 E' := ⟨(b : E), b.2⟩
    have hsb : (⟨((star b : 𝓞 E) : E), (star b).2⟩ : 𝓞 E') = star b' :=
      Subtype.ext (coe_star_ringOfIntegers b)
    have hD'b1 : D' b 1 = rowMap (axis (E := E') (n := n) b') (axis 1) := rfl
    have hD'10 : D' 1 0 = rowMap (axis (E := E') (n := n) 1) (axis 0) := rfl
    have hD'0sb : D' 0 (star b) = rowMap (axis (E := E') (n := n) 0) (axis (star b')) := by
      simp only [D', hsb]; rfl
    have hD'1sb : D' 1 (star b) = rowMap (axis (E := E') (n := n) 1) (axis (star b')) := by
      simp only [D', hsb]; rfl
    have hD'b0 : D' b 0 = rowMap (axis (E := E') (n := n) b') (axis 0) := rfl
    have hD'01 : D' 0 1 = rowMap (axis (E := E') (n := n) 0) (axis 1) := rfl
    simp only [B₁', hD'b1, hD'10, hD'0sb, hD'1sb, hD'b0, hD'01]
    apply ContinuousLinearMap.ext; intro z; apply ContinuousLinearMap.ext; intro w
    simp only [B₀', _root_.add_apply, form_row_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hst : (Φ j.1) ((star b' : 𝓞 E') : E') = star ((Φ j.1) (b' : E')) := by
      rw [coe_star_ringOfIntegers (E := E') b']
      exact map_star_complex (E := E') (Φ j.1) (b' : E')
    have h1 : (Φ j.1) ((1 : 𝓞 E') : E') = 1 := map_one (Φ j.1)
    have h0 : (Φ j.1) ((0 : 𝓞 E') : E') = 0 := map_zero (Φ j.1)
    simp only [axis, hst, h1, h0, star_add, star_mul', star_one, star_zero, star_star]
    ring
  let L₁ := ((N.pull (d 1 (star b)).left).mul (N.pull (d b 0).left)).mul (N.pull (d 0 1).left)
  let L₂ := ((N.pull (d b 1).left).mul (N.pull (d 1 0).left)).mul (N.pull (d 0 (star b)).left)
  have hcls : L₁.picClass = L₂.picClass := by
    simp only [L₁, L₂, LineBundle.picClass_mul, ← Pic.pull_picClass]
    simp only [Pic.pairing, Pic.atPoint] at h_ros_pic
    simp only [d, zero_smul, one_smul, zero_add, add_zero]
    linear_combination (norm := module) -h_ros_pic
  obtain ⟨w_ros, hw_ros⟩ := LineBundle.picClass_eq_iff.mp hcls
  let H₁ := ((hrow 1 (star b)).mul (hrow b 0)).mul (hrow 0 1)
  let H₂ : HasThetaCoords V.lattice (atGeneric V.expMap) L₂ B₁ _ _ :=
    hform ▸ ((hrow b 1).mul (hrow 1 0)).mul (hrow 0 (star b))
  let H₁' := ((hrow' 1 (star b)).mul (hrow' b 0)).mul (hrow' 0 1)
  let H₂' : HasThetaCoords V'.lattice (atGeneric V'.expMap) L₂ B₁' _ _ :=
    hform' ▸ ((hrow' b 1).mul (hrow' 1 0)).mul (hrow' 0 (star b))
  -- Step 3: Apply `coeff_two_map_eq_of_linear_and_rosati`
  refine coeff_two_map_eq_of_linear_and_rosati σ eU hh hh0 hh' hh'0 s s' b_val b'_val hb_conj
    (fun i j ↦ hb_sum_ne i.1 j.1) h_lin (fun i j ↦ ?_) m
  obtain ⟨t₂, ht₂, ht₂'⟩ := h_arc₂ i j
  let v_pair : Fin 2 × (InfinitePlace E × n) → ℂ := fun p ↦
    Fin.cases (Pi.single (M := fun _ : InfinitePlace E × n ↦ ℂ) i (s i) p.2)
      (fun _ ↦ Pi.single (M := fun _ : InfinitePlace E × n ↦ ℂ) j (s j) p.2) p.1
  let v_pair' : Fin 2 × (InfinitePlace E' × n) → ℂ := fun p ↦
    Fin.cases (Pi.single (M := fun _ : InfinitePlace E' × n ↦ ℂ) (eU i) (s' (eU i)) p.2)
      (fun _ ↦ Pi.single (M := fun _ : InfinitePlace E' × n ↦ ℂ) (eU j) (s' (eU j)) p.2) p.1
  obtain ⟨ht₂_lands, hH_cc, hH_eq⟩ := taylorArc_frame_ratio_eq H₁ H₂
    V.holomorphicAt V.atGeneric_add_of_mem hw_ros ((k, k), k) ((k, k), k)
    (by simp only [Function.comp_apply, map_zero]; exact mul_ne_zero (mul_ne_zero hk hk) hk)
    (by simp only [Function.comp_apply, map_zero]; exact mul_ne_zero (mul_ne_zero hk hk) hk)
    v_pair ht₂
  obtain ⟨_, hH'_cc, hH'_eq⟩ := taylorArc_frame_ratio_eq H₁' H₂'
    V'.holomorphicAt V'.atGeneric_add_of_mem hw_ros ((k, k), k) ((k, k), k)
    (by simp only [Function.comp_apply, map_zero]; exact mul_ne_zero (mul_ne_zero hk' hk') hk')
    (by simp only [Function.comp_apply, map_zero]; exact mul_ne_zero (mul_ne_zero hk' hk') hk')
    v_pair' ht₂'
  dsimp only [Function.comp_apply] at hH_eq hH'_eq
  have hmap_H := map_normalized_frame_arc (hw_ros.1.1 (((k, k), k), ((k, k), k))) σ ht₂_lands
  -- Evaluate `D a c (c • v_pair)` on basis vectors `u_i, u_j`
  have hf1 (x y : ℂ) : Fin.cases (motive := fun _ : Fin 2 ↦ ℂ) x (fun _ ↦ y) (1 : Fin 2) = y := rfl
  have hD_eval (a c_o : 𝓞 E) (c : ℂ) :
      D a c_o (c • v_pair) =
        c • (Φ i.1 (a : E) • Pi.single i (s i) + Φ j.1 (c_o : E) • Pi.single j (s j)) := by
    ext p
    simp only [D, rowMap, ContinuousLinearMap.pi_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, Pi.add_apply,
      v_pair, smul_eq_mul, axis, Pi.single_apply, Fin.cases_zero, hf1]
    by_cases hpi : p = i
    · rw [hpi]
      by_cases hij : i = j
      · rw [hij]; simp; ring
      · simp [hij]; ring
    · by_cases hpj : p = j
      · have hji : j ≠ i := fun h ↦ hpi (hpj.trans h)
        rw [hpj]; simp [hji]; ring
      · simp [hpi, hpj]
  have hD'_eval (a c_o : 𝓞 E) (c : ℂ) :
      D' a c_o (c • v_pair') =
        c • (Φ (eU i).1 ((a : E) : E') • Pi.single (eU i) (s' (eU i)) +
          Φ (eU j).1 ((c_o : E) : E') • Pi.single (eU j) (s' (eU j))) := by
    ext p
    simp only [D', rowMap, ContinuousLinearMap.pi_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, Pi.add_apply,
      v_pair', smul_eq_mul, axis, Pi.single_apply, Fin.cases_zero, hf1]
    change (Φ p.1) ((a : E) : E') * (c * if p = eU i then s' (eU i) else 0) +
        (Φ p.1) ((c_o : E) : E') * (c * if p = eU j then s' (eU j) else 0) = _
    by_cases hpi : p = eU i
    · subst hpi
      by_cases hij : eU i = eU j
      · rw [hij]; simp; ring
      · simp [hij]; ring
    · by_cases hpj : p = eU j
      · subst hpj; simp [hpi]; ring
      · simp [hpi, hpj]
  have hstar_E : ((star b : 𝓞 E) : E) = -(b : E) := by
    rw [hb_star]; simp
  have hΦ'_zero (w : InfinitePlace E') : Φ w (0 : E) = 0 := map_zero (Φ w)
  have hΦ'_one (w : InfinitePlace E') : Φ w (((1 : 𝓞 E) : E) : E') = 1 := map_one (Φ w)
  have hΦ'_star (w : InfinitePlace E') : Φ w (((star b : 𝓞 E) : E) : E') = -Φ w ((b : E) : E') := by
    have h1 : (((star b : 𝓞 E) : E) : E') = -((b : E) : E') := hstar_E
    rw [h1]
    exact map_neg (Φ w) ((b : E) : E')
  have h_triple (f_a f_b f_c : ℂ → ℂ) (ha : AnalyticAt ℂ f_a 0) (hb : AnalyticAt ℂ f_b 0)
      (hc : AnalyticAt ℂ f_c 0) :
      taylorAtZero (fun c : ℂ ↦ f_a c * f_b c * f_c c) =
        taylorAtZero f_a * taylorAtZero f_b * taylorAtZero f_c := by
    rw [taylorAtZero_mul (f := fun c ↦ f_a c * f_b c) (g := f_c) (ha.mul hb) hc,
      taylorAtZero_mul ha hb]
  have h_an (w : InfinitePlace E × n → ℂ) : AnalyticAt ℂ (fun c : ℂ ↦ h (c • w)) 0 :=
    hh.comp_of_eq (by fun_prop) (by simp)
  have h_an' (w : InfinitePlace E' × n → ℂ) : AnalyticAt ℂ (fun c : ℂ ↦ h' (c • w)) 0 :=
    hh'.comp_of_eq (by fun_prop) (by simp)
  refine ⟨PowerSeries.C (PowerSeries.constantCoeff (w_ros (((k, k), k), ((k, k), k)) _ t₂))⁻¹ *
      w_ros (((k, k), k), ((k, k), k)) _ t₂,
    PowerSeries.C (PowerSeries.constantCoeff
      (w_ros (((k, k), k), ((k, k), k)) _ (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t₂)))⁻¹ *
      w_ros (((k, k), k), ((k, k), k)) _ (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t₂),
    hH_cc, hH'_cc, hmap_H, ?_, ?_⟩
  · have hL : taylorAtZero (fun c : ℂ ↦
        (θ (D b 1 (c • v_pair)) k * θ (D 1 0 (c • v_pair)) k * θ (D 0 (star b) (c • v_pair)) k) /
          (θ (D b 1 0) k * θ (D 1 0 0) k * θ (D 0 (star b) 0) k)) =
        taylorAtZero (fun c ↦ h (c • (b_val i • Pi.single i (s i) + Pi.single j (s j)))) *
          taylorAtZero (fun c ↦ h (c • Pi.single i (s i))) *
          taylorAtZero (fun c ↦ h (c • ((-b_val j) • Pi.single j (s j)))) := by
      have hfun : (fun c : ℂ ↦
          (θ (D b 1 (c • v_pair)) k * θ (D 1 0 (c • v_pair)) k * θ (D 0 (star b) (c • v_pair)) k) /
            (θ (D b 1 0) k * θ (D 1 0 0) k * θ (D 0 (star b) 0) k)) =
          fun c ↦ h (c • (b_val i • Pi.single i (s i) + Pi.single j (s j))) *
            h (c • Pi.single i (s i)) * h (c • ((-b_val j) • Pi.single j (s j))) := by
        funext c
        simp only [hD_eval, map_zero, map_one, map_neg, hstar_E, one_smul, zero_smul, add_zero,
          zero_add, h, b_val]
        ring
      rw [hfun]
      exact h_triple _ _ _ (h_an _) (h_an _) (h_an _)
    have hR : taylorAtZero (fun c : ℂ ↦
        (θ (D 1 (star b) (c • v_pair)) k * θ (D b 0 (c • v_pair)) k * θ (D 0 1 (c • v_pair)) k) /
          (θ (D 1 (star b) 0) k * θ (D b 0 0) k * θ (D 0 1 0) k)) =
        taylorAtZero (fun c ↦ h (c • (Pi.single i (s i) + (-b_val j) • Pi.single j (s j)))) *
          taylorAtZero (fun c ↦ h (c • (b_val i • Pi.single i (s i)))) *
          taylorAtZero (fun c ↦ h (c • Pi.single j (s j))) := by
      have hfun : (fun c : ℂ ↦
          (θ (D 1 (star b) (c • v_pair)) k * θ (D b 0 (c • v_pair)) k * θ (D 0 1 (c • v_pair)) k) /
            (θ (D 1 (star b) 0) k * θ (D b 0 0) k * θ (D 0 1 0) k)) =
          fun c ↦ h (c • (Pi.single i (s i) + (-b_val j) • Pi.single j (s j))) *
            h (c • (b_val i • Pi.single i (s i))) * h (c • Pi.single j (s j)) := by
        funext c
        simp only [hD_eval, map_zero, map_one, map_neg, hstar_E, one_smul, zero_smul, add_zero,
          zero_add, h, b_val]
        ring
      rw [hfun]
      exact h_triple _ _ _ (h_an _) (h_an _) (h_an _)
    simpa only [← hL, ← hR] using hH_eq
  · have hL' : taylorAtZero (fun c : ℂ ↦
        (θ' (D' b 1 (c • v_pair')) k * θ' (D' 1 0 (c • v_pair')) k * θ' (D' 0 (star b) (c • v_pair')) k) /
          (θ' (D' b 1 0) k * θ' (D' 1 0 0) k * θ' (D' 0 (star b) 0) k)) =
        taylorAtZero (fun c ↦ h' (c • (b'_val (eU i) • Pi.single (eU i) (s' (eU i)) + Pi.single (eU j) (s' (eU j))))) *
          taylorAtZero (fun c ↦ h' (c • Pi.single (eU i) (s' (eU i)))) *
          taylorAtZero (fun c ↦ h' (c • ((-b'_val (eU j)) • Pi.single (eU j) (s' (eU j))))) := by
      have hfun : (fun c : ℂ ↦
          (θ' (D' b 1 (c • v_pair')) k * θ' (D' 1 0 (c • v_pair')) k * θ' (D' 0 (star b) (c • v_pair')) k) /
            (θ' (D' b 1 0) k * θ' (D' 1 0 0) k * θ' (D' 0 (star b) 0) k)) =
          fun c ↦ h' (c • (b'_val (eU i) • Pi.single (eU i) (s' (eU i)) + Pi.single (eU j) (s' (eU j)))) *
            h' (c • Pi.single (eU i) (s' (eU i))) *
            h' (c • ((-b'_val (eU j)) • Pi.single (eU j) (s' (eU j)))) := by
        funext c
        simp only [hD'_eval, map_zero, hΦ'_zero, hΦ'_one, hΦ'_star, one_smul, zero_smul, add_zero,
          zero_add, h', b'_val]
        ring
      rw [hfun]
      exact h_triple _ _ _ (h_an' _) (h_an' _) (h_an' _)
    have hR' : taylorAtZero (fun c : ℂ ↦
        (θ' (D' 1 (star b) (c • v_pair')) k * θ' (D' b 0 (c • v_pair')) k * θ' (D' 0 1 (c • v_pair')) k) /
          (θ' (D' 1 (star b) 0) k * θ' (D' b 0 0) k * θ' (D' 0 1 0) k)) =
        taylorAtZero (fun c ↦ h' (c • (Pi.single (eU i) (s' (eU i)) + (-b'_val (eU j)) • Pi.single (eU j) (s' (eU j))))) *
          taylorAtZero (fun c ↦ h' (c • (b'_val (eU i) • Pi.single (eU i) (s' (eU i))))) *
          taylorAtZero (fun c ↦ h' (c • Pi.single (eU j) (s' (eU j)))) := by
      have hfun : (fun c : ℂ ↦
          (θ' (D' 1 (star b) (c • v_pair')) k * θ' (D' b 0 (c • v_pair')) k * θ' (D' 0 1 (c • v_pair')) k) /
            (θ' (D' 1 (star b) 0) k * θ' (D' b 0 0) k * θ' (D' 0 1 0) k)) =
          fun c ↦ h' (c • (Pi.single (eU i) (s' (eU i)) + (-b'_val (eU j)) • Pi.single (eU j) (s' (eU j)))) *
            h' (c • (b'_val (eU i) • Pi.single (eU i) (s' (eU i)))) *
            h' (c • Pi.single (eU j) (s' (eU j))) := by
        funext c
        simp only [hD'_eval, map_zero, hΦ'_zero, hΦ'_one, hΦ'_star, one_smul, zero_smul, add_zero,
          zero_add, h', b'_val]
        ring
      rw [hfun]
      exact h_triple _ _ _ (h_an' _) (h_an' _) (h_an' _)
    simpa only [← hL', ← hR'] using hH'_eq

/-- **Unconditional `P.rEInt s` specialization of `coeff_two_map_eq_of_hasThetaCoords_and_rosati`:**
for every totally real `k`, `P : Parameters k`, and stage `s : ℕ`, discharges BOTH
`star (P.rEInt s) = -P.rEInt s` (`P.star_rEInt`) and
`∀ i j : P.Φ s, Φ i (P.rEInt s) + Φ j (P.rEInt s) ≠ 0` (from `0 < (Φ i (P.rE s)).im` at every
place `i : P.Φ s`!) unconditionally, deriving the degree-2 origin basis Taylor conjugation along
EVERY ray `m` directly from symmetric cubical + `P.rEInt s`-Rosati + 1-variable basis/pair arcs. -/
theorem coeff_two_map_eq_of_hasThetaCoords_and_rosati_rEInt
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ)
    {n O ι : Type} [Fintype n] [DecidableEq n] [CommRing O] [ValuativeArc O]
    {A T : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [IsAbelianScheme T] [ModuleObj (𝓞 (P.E s)) A]
    (σ : ℂ ≃+* ℂ)
    {U : Uniformisation A (P.Φ s × n → ℂ)}
    {V : Uniformisation T (Fin 2 × (P.Φ s × n) → ℂ)}
    {U' : Uniformisation A (InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ)}
    {V' : Uniformisation T (Fin 2 × (InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × n) → ℂ)}
    {N : LineBundle A.left ι}
    {χ : (P.Φ s × n → ℂ) → ℂ} {θ : (P.Φ s × n → ℂ) → ι → ℂ}
    {χ' : (InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ) → ℂ}
    {θ' : (InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ) → ι → ℂ}
    {q : ℕ} {sc : P.Φ s × n → ℂ}
    {sc' : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × n → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (H' : HasThetaCoords U'.lattice (atGeneric U'.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ' θ')
    (px py : T ⟶ A)
    (hx : ∀ z, V.expMap z ≫ px = U.expMap (fun i ↦ z (0, i)))
    (hy : ∀ z, V.expMap z ≫ py = U.expMap (fun i ↦ z (1, i)))
    (hx' : ∀ z, V'.expMap z ≫ px = U'.expMap (fun i ↦ z (0, i)))
    (hy' : ∀ z, V'.expMap z ≫ py = U'.expMap (fun i ↦ z (1, i)))
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) n b z) = b • U.expMap z)
    (he' : ∀ (b : 𝓞 (P.E s)) z,
      U'.expMap (cmActionFock (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) n
        ⟨(b : P.E s), b.2⟩ z) = b • U'.expMap z)
    (h_cub_pic : (N.pow 4).picClass = (N.pull (2 • 𝟙 A).left).picClass)
    (h_ros_pic : N.picClass.pairing (P.rEInt s • px) py = N.picClass.pairing px (star (P.rEInt s) • py))
    (k₀ : ι) (hk : θ 0 k₀ ≠ 0) (hk' : θ' 0 k₀ ≠ 0)
    (h_arc₁ :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      ∀ i : P.Φ s × n,
        ∃ (t : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ A.left),
          (∀ (U_op : A.left.Opens) (g : PointFn A.left), g.IsRegularOn U_op →
            LandsIn (atGeneric U.expMap 0) U_op →
            LandsIn t U_op ∧ g _ t = taylorAtZero fun c : ℂ ↦
              g _ (atGeneric U.expMap (c • Pi.single i (sc i)))) ∧
          (∀ (U_op : A.left.Opens) (g : PointFn A.left), g.IsRegularOn U_op →
            LandsIn (atGeneric U'.expMap 0) U_op →
            LandsIn (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t) U_op ∧
              g _ (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t) =
                taylorAtZero fun c : ℂ ↦
                  g _ (atGeneric U'.expMap (c • Pi.single (e i.1, i.2) (sc' (e i.1, i.2))))))
    (h_arc₂ :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      ∀ i j : P.Φ s × n,
        let v_pair : Fin 2 × (P.Φ s × n) → ℂ := fun p ↦
          Fin.cases (Pi.single (M := fun _ : P.Φ s × n ↦ ℂ) i (sc i) p.2)
            (fun _ ↦ Pi.single (M := fun _ : P.Φ s × n ↦ ℂ) j (sc j) p.2) p.1
        let v_pair' : Fin 2 × (InfinitePlace E' × n) → ℂ := fun p ↦
          Fin.cases (Pi.single (M := fun _ : InfinitePlace E' × n ↦ ℂ) (e i.1, i.2) (sc' (e i.1, i.2)) p.2)
            (fun _ ↦ Pi.single (M := fun _ : InfinitePlace E' × n ↦ ℂ) (e j.1, j.2) (sc' (e j.1, j.2)) p.2) p.1
        ∃ (t : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ T.left),
          (∀ (U_op : T.left.Opens) (g : PointFn T.left), g.IsRegularOn U_op →
            LandsIn (atGeneric V.expMap 0) U_op →
            LandsIn t U_op ∧ g _ t = taylorAtZero fun c : ℂ ↦
              g _ (atGeneric V.expMap (c • v_pair))) ∧
          (∀ (U_op : T.left.Opens) (g : PointFn T.left), g.IsRegularOn U_op →
            LandsIn (atGeneric V'.expMap 0) U_op →
            LandsIn (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t) U_op ∧
              g _ (specMap (PowerSeries.map (σ : ℂ →+* ℂ)) ≫ t) =
                taylorAtZero fun c : ℂ ↦
                  g _ (atGeneric V'.expMap (c • v_pair'))))
    (m : P.Φ s × n → ℕ) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
    σ (PowerSeries.coeff 2
        (taylorAtZero fun c : ℂ ↦ θ (c • fun i ↦ sc i * (m i : ℂ)) k₀ / θ 0 k₀)) =
      PowerSeries.coeff 2
        (taylorAtZero fun c : ℂ ↦ θ' (c • fun j ↦ sc' j * (m (e.symm j.1, j.2) : ℂ)) k₀ / θ' 0 k₀) :=
  coeff_two_map_eq_of_hasThetaCoords_and_rosati σ H H' px py hx hy hx' hy' he he'
    h_cub_pic (P.rEInt s) P.star_rEInt
    (fun i j h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.zero_im, P.coe_rEInt] at him
      linarith [P.phi_rE_im_pos s i, P.phi_rE_im_pos s j])
    h_ros_pic k₀ hk hk' h_arc₁ h_arc₂ m

end OneVariableRosatiQuadratic

end New.MarkedFrame
