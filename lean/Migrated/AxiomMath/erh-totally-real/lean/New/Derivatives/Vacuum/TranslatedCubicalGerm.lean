import New.Derivatives.Vacuum.MarkedDivisionTaylorArc

/-! # The translated signed basis along the formal arc of the CM model

Dividing the translated basis by the source basis leaves a unit. Its level-square
power is a quotient of two algebraic cubical frames, including at a zero of the
section. Both frames are evaluated on the marked complex uniformisation.
-/

noncomputable section
open New New.Space NumberField CategoryTheory AlgebraicGeometry Filter Topology
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L]
  {ι : L →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
local notation "V" => InfinitePlace E × Unit → ℂ

private theorem shift_mul_factor (γ : Unit → E) (f : V → ℂ) (z : V) :
    ratShift γ f z * (stdLattice.semichar (finiteImage γ) * ahMultiplier γ z) =
      f (z + realImage γ) := by
  rw [ratShift, thetaShift_apply_apply, ahMultiplier]
  rw [Complex.exp_neg]
  field_simp [semichar_ne_zero, Complex.exp_ne_zero]

/-- The transition from the basis at the origin chart to the translated basis. -/
def SignedCharts.shiftBasis (C : SignedCharts ι M E) (γ : Unit → E) (i k : M.chart) (z : V) : ℂ :=
  ratShift γ (fun u ↦ C.basis u i) z / C.basis z k

/-- The signed power of the translated transition is an algebraic frame quotient
on the entire common chart, with exactly the sign of the cleared period. -/
theorem SignedCharts.shiftBasis_pow_frame (C : SignedCharts ι M E) {N : ℕ} (γ : Unit → E)
    (hγ : (N : E) • γ ∈ idealLattice E Unit) (z : V) {i k j : M.chart}
    (hi : LandsIn (C.point (z + realImage γ)) (M.line.opens i))
    (hk : LandsIn (C.point z) (M.line.opens k))
    (hj : LandsIn (C.point (N • z)) (M.line.opens j)) :
    C.shiftBasis γ i k z ^ (N ^ 2) * stdLattice.semichar (finiteImage ((N : E) • γ)) *
        M.frame N (fun _ ↦ i, j) _ (C.point (z + realImage γ)) =
      M.frame N (fun _ ↦ k, j) _ (C.point z) := by
  have hN : (N : E) * star (N : E) = ((N ^ 2 : ℕ) : E) := by simp [pow_two]
  have hdiag : cmDiag (N : E) z = N • z := by ext u; simp [nsmul_eq_mul]
  have hplus : N • (z + realImage γ) = N • z + realImage ((N : E) • γ) := by
    rw [smul_add, Nat.cast_smul_eq_nsmul]
    exact congrArg (N • z + ·) ((realImageHom (E := E) (n := Unit)).map_nsmul N γ).symm
  have hj' : LandsIn (C.point (N • (z + realImage γ))) (M.line.opens j) := by
    simpa only [hplus, SignedCharts.point, map_add, C.period _ hγ, add_zero] using hj
  obtain ⟨c, hc⟩ := C.power_basis N
  have ht := hc _ i j hi hj'
  have ho := hc _ k j hk hj
  rw [hplus, C.automorphy _ hγ _ j hj, ← hdiag, ahMultiplier_smul_cmDiag_eq_pow hN, hdiag] at ht
  have h := congrArg (fun a : ℂ ↦ a ^ (N ^ 2))
    (shift_mul_factor γ (fun u ↦ C.basis u i) z)
  have hχ := semichar_finiteImage_smul_eq_pow hN γ
  have hA : ahMultiplier γ z ≠ 0 := mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
  unfold SignedCharts.shiftBasis
  rw [hχ, div_pow]
  field_simp [C.nonzero z k hk]
  simp only [mul_pow] at h
  apply mul_right_cancel₀ (pow_ne_zero (N ^ 2) hA)
  linear_combination ht + M.frame N (fun _ ↦ i, j) _ (C.point (z + realImage γ)) * h -
    ahMultiplier γ z ^ (N ^ 2) * ho

/-- Sections on the occupied chart use the same transition, even at their zeros. -/
theorem SignedCharts.ratShift_sectionFunction_eq (C : SignedCharts ι M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) (γ : Unit → E) (z : V) {i k : M.chart}
    (hi : LandsIn (C.point (z + realImage γ)) (M.line.opens i))
    (hk : LandsIn (C.point z) (M.line.opens k)) :
    ratShift γ (C.sectionFunction S) z =
      C.shiftBasis γ i k z * C.basis z k * S i _ (C.point (z + realImage γ)) := by
  simp only [SignedCharts.shiftBasis, div_mul_cancel₀ _ (C.nonzero z k hk), ratShift,
    thetaShift_apply_apply, C.sectionFunction_eq hS hi, mul_assoc]

private theorem near_taylor_eq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorAtZero f = taylorAtZero g := by
  ext d
  simp only [coeff_taylorAtZero, h.iteratedDeriv_eq]

private theorem SignedCharts.analytic_shiftBasis (C : SignedCharts ι M E) (γ : Unit → E)
    {z : V} {i k : M.chart} (hi : LandsIn (C.point (z + realImage γ)) (M.line.opens i))
    (hk : LandsIn (C.point z) (M.line.opens k)) : AnalyticAt ℂ (C.shiftBasis γ i k) z := by
  let d (u : V) := u + realImage γ
  have hd : AnalyticAt ℂ d z := analyticAt_id.add analyticAt_const
  have hb : AnalyticAt ℂ (C.basis · i) (d z) := C.analytic _ i hi
  have htrans : AnalyticAt ℂ (fun u ↦ C.basis (d u) i) z := hb.comp hd
  let Q := fockForm (InfinitePlace E × Unit) (realImage γ)
  have ha : AnalyticAt ℂ (fun u : V ↦ Complex.exp (-(Q u + Q (realImage γ) / 2))) z :=
    (((Q.analyticAt z).add analyticAt_const).neg).cexp
  exact (ha.mul htrans).div (C.analytic z k hk) (C.nonzero _ _ hk)

/-- The translation multiplier is a unit wherever both local frames are defined. -/
theorem SignedCharts.shiftBasis_ne_zero (C : SignedCharts ι M E) (γ : Unit → E) {z : V}
    {i k : M.chart} (hi : LandsIn (C.point (z + realImage γ)) (M.line.opens i))
    (hk : LandsIn (C.point z) (M.line.opens k)) : C.shiftBasis γ i k z ≠ 0 := by
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (C.nonzero _ _ hi)) (C.nonzero _ _ hk)

/-- Along an analytic parameter arc, the two algebraic formal points compute
the entire level-square power of the signed transition. -/
theorem SignedCharts.shiftBasisTaylor_pow_frame (C : SignedCharts ι M E) {N : ℕ}
    (γ : Unit → E) (hγ : (N : E) • γ ∈ idealLattice E Unit) {w : ℂ → V} (hw : AnalyticAt ℂ w 0)
    {i k j : M.chart} (hi : LandsIn (C.point (w 0 + realImage γ)) (M.line.opens i))
    (hk : LandsIn (C.point (w 0)) (M.line.opens k))
    (hj : LandsIn (C.point (N • w 0)) (M.line.opens j))
    {t u} (ht : IsTaylorArc (fun v ↦ C.point (w v)) t)
    (hu : IsTaylorArc (fun v ↦ C.point (w v + realImage γ)) u) :
    (taylorAtZero fun v ↦ C.shiftBasis γ i k (w v)) ^ (N ^ 2) *
        PowerSeries.C (stdLattice.semichar (finiteImage ((N : E) • γ))) *
        M.frame N (fun _ ↦ i, j) _ u = M.frame N (fun _ ↦ k, j) _ t := by
  let B (v : ℂ) := C.shiftBasis γ i k (w v)
  let a := stdLattice.semichar (finiteImage ((N : E) • γ))
  let W := M.frame N (fun _ ↦ k, j)
  let T := M.frame N (fun _ ↦ i, j)
  have hB : AnalyticAt ℂ B 0 := (C.analytic_shiftBasis γ hi hk).comp hw
  have hC := (C.holomorphic (w 0)).comp hw
  let vshift (v : ℂ) := w v + realImage γ
  have hshift : AnalyticAt ℂ vshift 0 := hw.add analyticAt_const
  have hD := (C.holomorphic (vshift 0)).comp (g := vshift) hshift
  have hnf := C.frame_lands hk hj
  have hmul : C.point (N • (w 0 + realImage γ)) = C.point (N • w 0) := by
    have he : N • realImage γ = realImage ((N : E) • γ) := by
      rw [Nat.cast_smul_eq_nsmul]
      exact ((realImageHom (E := E) (n := Unit)).map_nsmul N γ).symm
    simp only [smul_add, he, SignedCharts.point, map_add, C.period _ hγ, add_zero]
  have hnt := C.frame_lands hi (hmul ▸ hj)
  have rW := (M.cubical N).1.1 (fun _ ↦ k, j)
  have rT := (M.cubical N).1.1 (fun _ ↦ i, j)
  have near : (fun v ↦ (B v ^ (N ^ 2) * a) * T _ (C.point (w v + realImage γ))) =ᶠ[𝓝 0]
      fun v ↦ W _ (C.point (w v)) := by
    filter_upwards [(hC rW hnf).1, (hC (PointFn.isRegularOn_ofSection 0) hk).1,
      (hD (PointFn.isRegularOn_ofSection 0) hi).1] with v hv hkv hiv
    have hjv := landsIn_preimage.mp (landsIn_inf.mp hv).2
    rw [C.point_multiple] at hjv
    exact C.shiftBasis_pow_frame γ hγ _ hiv hkv hjv
  change (taylorAtZero B) ^ _ * PowerSeries.C a * T _ u = W _ t
  rw [(hu _ T rT hnt).2, (ht _ W rW hnf).2, ← near_taylor_eq near,
    taylorAtZero_mul (f := fun v ↦ B v ^ (N ^ 2) * a) (g := fun v ↦ T _ (C.point (vshift v)))
      ((hB.pow _).mul analyticAt_const) (hD rT hnt).2,
    taylorAtZero_mul (f := fun v ↦ B v ^ (N ^ 2)) (hB.pow _) (g := fun _ ↦ a) analyticAt_const, taylorAtZero_const, taylorAtZero_pow hB]

/-- The section coordinate at the translated formal point multiplies the two
analytic basis series. This requires no division by the section. -/
theorem SignedCharts.ratShift_sectionTaylor (C : SignedCharts ι M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) (γ : Unit → E)
    {w : ℂ → V} (hw : AnalyticAt ℂ w 0) {i k : M.chart}
    (hi : LandsIn (C.point (w 0 + realImage γ)) (M.line.opens i))
    (hk : LandsIn (C.point (w 0)) (M.line.opens k)) {u}
    (hu : IsTaylorArc (fun v ↦ C.point (w v + realImage γ)) u) :
    (taylorAtZero fun v ↦ ratShift γ (C.sectionFunction S) (w v)) =
      (taylorAtZero fun v ↦ C.shiftBasis γ i k (w v)) *
      (taylorAtZero fun v ↦ C.basis (w v) k) * S i _ u := by
  let d (v : ℂ) := w v + realImage γ
  have hd : AnalyticAt ℂ d 0 := hw.add analyticAt_const
  have hD := (C.holomorphic (d 0)).comp (g := d) hd
  have hC := (C.holomorphic (w 0)).comp hw
  have near : (fun v ↦ ratShift γ (C.sectionFunction S) (w v)) =ᶠ[𝓝 0]
      fun v ↦ C.shiftBasis γ i k (w v) * C.basis (w v) k * S i _ (C.point (d v)) := by
    filter_upwards [(hC (PointFn.isRegularOn_ofSection 0) hk).1,
      (hD (hS.1 i) hi).1] with v hkv hiv
    exact C.ratShift_sectionFunction_eq hS γ _ hiv hkv
  have ha := (C.analytic_shiftBasis γ hi hk).comp hw
  have hb := (C.analytic (w 0) k hk).comp hw
  rw [near_taylor_eq near, taylorAtZero_mul
    (f := fun v ↦ C.shiftBasis γ i k (w v) * C.basis (w v) k) (ha.mul hb) (hD (hS.1 i) hi).2,
    taylorAtZero_mul (f := fun v ↦ C.shiftBasis γ i k (w v)) (g := fun v ↦ C.basis (w v) k) ha hb,
    (hu _ _ (hS.1 i) hi).2]

private theorem normalized_eq_of_scalar_pow {f g : PowerSeries ℂ} {n : ℕ} (hn : n ≠ 0)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hf : PowerSeries.constantCoeff f ≠ 0)
    (hg : PowerSeries.constantCoeff g ≠ 0)
    (pow_eq : f ^ n * PowerSeries.C a = g ^ n * PowerSeries.C b) :
    PowerSeries.C (PowerSeries.constantCoeff f)⁻¹ * f =
      PowerSeries.C (PowerSeries.constantCoeff g)⁻¹ * g := by
  let U (q : PowerSeries ℂ) := PowerSeries.C (PowerSeries.constantCoeff q)⁻¹ * q
  have norm (q : PowerSeries ℂ) (c : ℂ) (hc : c ≠ 0) :
      U q ^ n = PowerSeries.C ((PowerSeries.constantCoeff q ^ n * c)⁻¹) *
        (q ^ n * PowerSeries.C c) := by
    have h : (PowerSeries.constantCoeff q)⁻¹ ^ n =
        (PowerSeries.constantCoeff q ^ n * c)⁻¹ * c := by
      rw [mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hc, one_mul, inv_pow]
    rw [show U q = _ from rfl, mul_pow, ← map_pow, h, map_mul]
    ring
  have c_eq := congrArg PowerSeries.constantCoeff pow_eq
  simp only [map_mul, map_pow, PowerSeries.constantCoeff_C] at c_eq
  have he : U f ^ n = U g ^ n := by rw [norm f a ha, norm g b hb, pow_eq, c_eq]
  have u1 : PowerSeries.constantCoeff (U f) = 1 := by simp [U, hf]
  have v1 : PowerSeries.constantCoeff (U g) = 1 := by simp [U, hg]
  let Z := ∑ i ∈ Finset.range n, U f ^ i * U g ^ (n - 1 - i)
  have hZ : Z * (U f - U g) = 0 := by rw [show Z = _ from rfl, (Commute.all _ _).geom_sum₂_mul, he, sub_self]
  have hnz : Z ≠ 0 := by
    intro hz
    have hc : PowerSeries.constantCoeff Z = n := by simp [Z, u1, v1]
    exact hn (by simpa [hz, eq_comm] using hc)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hZ).resolve_left hnz)

variable {E' : Type} [Field E'] [CMType E'] [WeilData E'] {η : L →+* ℂ}

/-- Conjugation of the two formal scheme points transports the normalized
translated basis in every degree. Its phase at the centre can be chosen
independently, and the two semicharacters can differ. -/
theorem SignedCharts.map_normalized_shiftBasisTaylor
    (C : SignedCharts ι M E) (C' : SignedCharts η M E') (τ : ℂ →+* ℂ)
    {N : ℕ} (hN : N ≠ 0) (γ : Unit → E) (δ : Unit → E')
    (hγ : (N : E) • γ ∈ idealLattice E Unit) (hδ : (N : E') • δ ∈ idealLattice E' Unit)
    {w : ℂ → V} {v : ℂ → (InfinitePlace E' × Unit → ℂ)}
    (hw : AnalyticAt ℂ w 0) (hv : AnalyticAt ℂ v 0) {i k j : M.chart}
    (hi : LandsIn (C.point (w 0 + realImage γ)) (M.line.opens i))
    (hk : LandsIn (C.point (w 0)) (M.line.opens k))
    (hj : LandsIn (C.point (N • w 0)) (M.line.opens j))
    (hi' : LandsIn (C'.point (v 0 + realImage δ)) (M.line.opens i))
    (hk' : LandsIn (C'.point (v 0)) (M.line.opens k))
    (hj' : LandsIn (C'.point (N • v 0)) (M.line.opens j))
    {t u} (ht : IsTaylorArc (fun x ↦ C.point (w x)) t)
    (hu : IsTaylorArc (fun x ↦ C.point (w x + realImage γ)) u)
    (ht' : IsTaylorArc (fun x ↦ C'.point (v x)) (specMap (PowerSeries.map τ) ≫ t))
    (hu' : IsTaylorArc (fun x ↦ C'.point (v x + realImage δ)) (specMap (PowerSeries.map τ) ≫ u)) :
    (PowerSeries.map τ) (PowerSeries.C (C.shiftBasis γ i k (w 0))⁻¹ *
      taylorAtZero (fun x ↦ C.shiftBasis γ i k (w x))) =
    PowerSeries.C (C'.shiftBasis δ i k (v 0))⁻¹ * taylorAtZero (fun x ↦ C'.shiftBasis δ i k (v x)) := by
  let F := PowerSeries.map τ
  let T := M.frame N (fun _ ↦ i, j)
  let W := M.frame N (fun _ ↦ k, j)
  have hmul : C.point (N • (w 0 + realImage γ)) = C.point (N • w 0) := by
    have e : N • realImage γ = realImage ((N : E) • γ) := by
      rw [Nat.cast_smul_eq_nsmul]
      exact ((realImageHom (E := E) (n := Unit)).map_nsmul N γ).symm
    simp only [smul_add, e, SignedCharts.point, map_add, C.period _ hγ, add_zero]
  have rT := (M.cubical N).1.1 (fun _ ↦ i, j)
  have rW := (M.cubical N).1.1 (fun _ ↦ k, j)
  have huT := (hu _ T rT (C.frame_lands hi (hmul ▸ hj))).1
  have htW := (ht _ W rW (C.frame_lands hk hj)).1
  have hT := rT (CommRingCat.ofHom F) u huT
  have hW := rW (CommRingCat.ofHom F) t htW
  have h0 := congrArg F (C.shiftBasisTaylor_pow_frame γ hγ hw hi hk hj ht hu)
  have h1 := C'.shiftBasisTaylor_pow_frame δ hδ hv hi' hk' hj' ht' hu'
  change _ * T _ (specMap F ≫ u) = W _ (specMap F ≫ t) at h1
  change T _ (specMap F ≫ u) = F (T _ u) at hT
  change W _ (specMap F ≫ t) = F (W _ t) at hW
  rw [hT, hW] at h1
  simp only [F, map_mul, map_pow, PowerSeries.map_C] at h0
  have pow_eq := mul_right_cancel₀ ((((M.cubical N).2 _ _ _ huT).map F).ne_zero) (h0.trans h1.symm)
  have coeff_map (q : PowerSeries ℂ) : PowerSeries.constantCoeff (PowerSeries.map τ q) =
      τ (PowerSeries.constantCoeff q) := rfl
  have hn := normalized_eq_of_scalar_pow (pow_ne_zero 2 hN)
    ((map_ne_zero τ).2 (semichar_ne_zero _)) (semichar_ne_zero _)
    (by simpa only [coeff_map, constantCoeff_taylorAtZero, ne_eq] using (map_ne_zero τ).2 (C.shiftBasis_ne_zero γ hi hk))
    (by simpa only [constantCoeff_taylorAtZero] using C'.shiftBasis_ne_zero δ hi' hk') pow_eq
  simpa only [map_mul, PowerSeries.map_C, map_inv₀, coeff_map, constantCoeff_taylorAtZero] using hn


/-- The translated section series transforms projectively for any matched pair of origin arcs. Both series use the displayed local origin basis. -/
theorem SignedCharts.map_ratShift_sectionTaylor_cross [NumberField L]
    (C : SignedCharts ι M E) (C' : SignedCharts η M E') (τ : ℂ →+* ℂ)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) (γ : Unit → E) (δ : Unit → E')
    {w : ℂ → V} {v : ℂ → (InfinitePlace E' × Unit → ℂ)}
    (hw : AnalyticAt ℂ w 0) (hv : AnalyticAt ℂ v 0) (hw0 : w 0 = 0) (hv0 : v 0 = 0)
    {i k : M.chart} (hi : LandsIn (C.point (realImage γ)) (M.line.opens i))
    (hk : LandsIn (C.point 0) (M.line.opens k))
    (origin : specMap τ ≫ C.point 0 = C'.point 0)
    (centre : specMap τ ≫ C.point (realImage γ) = C'.point (realImage δ))
    {t} (ht : IsTaylorArc (fun x ↦ C.point (w x)) t)
    (ht' : IsTaylorArc (fun x ↦ C'.point (v x)) (specMap (PowerSeries.map τ) ≫ t))
    {c : ℂ} (phase : τ (C.shiftBasis γ i k 0) = c * C'.shiftBasis δ i k 0) :
    PowerSeries.map τ (taylorAtZero fun x ↦ ratShift γ (C.sectionFunction S) (w x)) *
      taylorAtZero (fun x ↦ C'.basis (v x) k) =
      PowerSeries.C c * taylorAtZero (fun x ↦ ratShift δ (C'.sectionFunction S) (v x)) *
        PowerSeries.map τ (taylorAtZero fun x ↦ C.basis (w x) k) := by
  obtain ⟨a,ha,hγ⟩ := exists_nat_pos_smul_mem_idealLattice γ
  obtain ⟨b,hb,hδ⟩ := exists_nat_pos_smul_mem_idealLattice δ
  let N := a * b
  have hp : (N : E) • γ ∈ idealLattice E Unit := by
    simpa only [N, Nat.cast_mul, mul_comm (a : E) b, mul_smul, Nat.cast_smul_eq_nsmul] using
      (idealLattice E Unit).nsmul_mem hγ b
  have hp' : (N : E') • δ ∈ idealLattice E' Unit := by
    simpa only [N, Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul] using
      (idealLattice E' Unit).nsmul_mem hδ a
  have hN : N ≠ 0 := mul_ne_zero ha hb
  have hi' : LandsIn (C'.point (realImage δ)) (M.line.opens i) := centre ▸ hi.comp _
  have hk' : LandsIn (C'.point 0) (M.line.opens k) := origin ▸ hk.comp _
  let d (x : ℂ) := w x + realImage γ
  have hd : AnalyticAt ℂ d 0 := hw.add analyticAt_const
  obtain ⟨u,hu⟩ := exists_taylorArc ((C.holomorphic (d 0)).comp (g := d) hd)
  have hx : specMap τ ≫ C.point (w 0 + realImage γ) = C'.point (v 0 + realImage δ) := by
    simpa only [hw0, hv0, zero_add] using centre
  have hu' := C.map_shiftTaylorArc C' τ hN γ δ hp hp' hv ht hu ht' hx
  have hiw : LandsIn (C.point (w 0 + realImage γ)) (M.line.opens i) := by simpa [hw0] using hi
  have hiv : LandsIn (C'.point (v 0 + realImage δ)) (M.line.opens i) := by simpa [hv0] using hi'
  have hkw : LandsIn (C.point (w 0)) (M.line.opens k) := hw0 ▸ hk
  have hkv : LandsIn (C'.point (v 0)) (M.line.opens k) := hv0 ▸ hk'
  have hn := C.map_normalized_shiftBasisTaylor C' τ hN γ δ hp hp' hw hv hiw hkw
    (j := k) (by simpa only [hw0, nsmul_zero] using hk) hiv hkv
    (by simpa only [hv0, nsmul_zero] using hk') ht hu ht' hu'
  rw [map_mul, PowerSeries.map_C, map_inv₀, hw0, hv0] at hn
  have hb0 := C.shiftBasis_ne_zero γ (by simpa only [zero_add] using hi) hk
  have hb0' := C'.shiftBasis_ne_zero δ (by simpa only [zero_add] using hi') hk'
  have he := congrArg (PowerSeries.C (τ (C.shiftBasis γ i k 0)) * ·) hn
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ((map_ne_zero τ).2 hb0), map_one, one_mul,
    ← mul_assoc, ← map_mul, phase, mul_assoc, mul_inv_cancel₀ hb0', mul_one] at he
  have hs := hS.1 i (CommRingCat.ofHom (PowerSeries.map τ)) u (hu _ _ (hS.1 i) hiw).1
  change S i _ (specMap (PowerSeries.map τ) ≫ u) = PowerSeries.map τ (S i _ u) at hs
  rw [C.ratShift_sectionTaylor hS γ hw hiw hkw hu, C'.ratShift_sectionTaylor hS δ hv hiv hkv hu',
    map_mul, map_mul, he, ← hs]
  ring

/-- The raw section series at a marked point follows from the origin arc and
basis, the conjugated marked point, and the value of the basis transition there.
The single scalar may account for a signed period on the target. -/
theorem SignedCharts.map_ratShift_sectionTaylor [NumberField L]
    (C : SignedCharts ι M E) (C' : SignedCharts η M E') (τ : ℂ →+* ℂ)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) (γ : Unit → E) (δ : Unit → E')
    {w : ℂ → V} {v : ℂ → (InfinitePlace E' × Unit → ℂ)}
    (hw : AnalyticAt ℂ w 0) (hv : AnalyticAt ℂ v 0) (hw0 : w 0 = 0) (hv0 : v 0 = 0)
    {i k : M.chart} (hi : LandsIn (C.point (realImage γ)) (M.line.opens i))
    (hk : LandsIn (C.point 0) (M.line.opens k))
    (origin : specMap τ ≫ C.point 0 = C'.point 0)
    (centre : specMap τ ≫ C.point (realImage γ) = C'.point (realImage δ))
    {t} (ht : IsTaylorArc (fun x ↦ C.point (w x)) t)
    (ht' : IsTaylorArc (fun x ↦ C'.point (v x)) (specMap (PowerSeries.map τ) ≫ t))
    (basis : PowerSeries.map τ (taylorAtZero fun x ↦ C.basis (w x) k) =
      taylorAtZero fun x ↦ C'.basis (v x) k)
    {c : ℂ} (phase : τ (C.shiftBasis γ i k 0) = c * C'.shiftBasis δ i k 0) :
    PowerSeries.map τ (taylorAtZero fun x ↦ ratShift γ (C.sectionFunction S) (w x)) =
      PowerSeries.C c * taylorAtZero (fun x ↦ ratShift δ (C'.sectionFunction S) (v x)) := by
  have h := C.map_ratShift_sectionTaylor_cross C' τ hS γ δ hw hv hw0 hv0 hi hk origin centre ht ht' phase
  rw [basis] at h
  have hk' := origin ▸ hk.comp (specMap τ)
  have nz : taylorAtZero (fun x ↦ C'.basis (v x) k) ≠ 0 := by
    intro h0
    have hz := congrArg PowerSeries.constantCoeff h0
    exact C'.nonzero 0 k hk' (by simpa [constantCoeff_taylorAtZero,hv0] using hz)
  exact mul_right_cancel₀ nz h

end ERH.VacuumDescent.CubicalFibreModel
