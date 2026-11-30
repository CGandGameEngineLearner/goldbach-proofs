import New.Derivatives.Vacuum.CubicalHeightDivisor
import New.Derivatives.Vacuum.DivisionLatticeMarking
import New.Derivatives.Vacuum.IntegralVacuum
import New.Derivatives.Vacuum.PrincipalThetaModel
import Lib.General.Geometry.GeometricPoints
import Lib.Shimura.AbelianScheme.CubeLaw
import Lib.Shimura.Uniformisation.TorusModel

/-!
# Reading the signed principal divisor from projective theta coordinates

The trace-one graph of the polarization gives a rigidified symmetric line and determines
its signed lattice character. One projective presentation with the marked Riemann form
and an embedding by the preceding power identify the analytic divisor of the integral
generator. The two powers are compared on the same complex uniformisation.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.ThetaTori Filter Topology

namespace ERH.VacuumDescent.CubicalFibreModel

section Comparison

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The exponential quadratic relating two Appell–Humbert presentations with the
same alternating Riemann form is an analytic unit, including on the theta divisor. -/
private theorem analytic_gauge {W : Type} [FinComplexSpace W] {Λ' : Submodule ℤ W}
    {B C : RealComplexForm W} {α β : W → ℂ} (hB : IsAppellHumbert (L := Λ') B α)
    (hC : IsAppellHumbert (L := Λ') C β) (hr : B.riemannForm = C.riemannForm) (z : W) :
    AnalyticAt ℂ (fun w ↦ Complex.exp ((C w w - B w w) / 2)) z := by
  have hs (u v : W) : (C - B) u v = (C - B) v u := by
    have h := hB.sub_eq_riemannForm u v
    rw [hr] at h
    change C u v - B u v = C v u - B v u
    linear_combination hC.sub_eq_riemannForm u v - h
  have hd : Differentiable ℂ (fun w ↦ (C - B) w w) :=
    (differentiable_of_symm (C - B) hs).clm_apply differentiable_id
  have hd' : Differentiable ℂ (fun w ↦ C w w - B w w) := hd
  have hdg := (hd'.mul_const (2 : ℂ)⁻¹).cexp
  simpa only [div_eq_mul_inv] using analyticAt_of_eventually_differentiableAt (.of_forall hdg) (p := z)

variable {X Y : Scheme.{0}} {I J K : Type} {L : LineBundle X I} {S : I → PointFn X}
  {A : LineBundle Y J} {B : LineBundle Y K}
  {T U : RealComplexForm (InfinitePlace E × Unit → ℂ)} {α β : (InfinitePlace E × Unit → ℂ) → ℂ}
  {a : (InfinitePlace E × Unit → ℂ) → J → ℂ} {b : (InfinitePlace E × Unit → ℂ) → K → ℂ}
  {t : (InfinitePlace E × Unit → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Y)}

/-- A section of the difference of two projective theta systems, along the specified
complex cover. The alternating form and the lattice character are compared separately.
At every occupied physical chart the section coefficient differs from the *same*
multiple of the signed vacuum by a local analytic unit. This also holds for the zero
section, with scalar zero. -/
theorem exists_vacuumScalar_of_projective_difference
    (π : Y ⟶ X) (hclass : (A.mul B.inv).picClass = (L.pull π).picClass)
    (hA : HasThetaCoords (realLattice E Unit) t A T α a)
    (hB : HasThetaCoords (realLattice E Unit) t B U β b)
    (ht : ∀ z, HolomorphicAt t z) (hper : ∀ l ∈ realLattice E Unit, ∀ z, t (z + l) = t z)
    (hR : (T + -U).riemannForm = (fockForm (InfinitePlace E × Unit)).riemannForm)
    (hχ : ∀ l ∈ realLattice E Unit, (α * β⁻¹) l =
      canonicalMultiplier (fockForm (InfinitePlace E × Unit))
        (cmActionFock E Unit (traceOneStarInt E)) l)
    (hS : L.IsSection S) :
    ∃ c : ℂ, ∀ (z : (InfinitePlace E × Unit → ℂ)) i, LandsIn (t z ≫ π) (L.opens i) →
      ∃ q : (InfinitePlace E × Unit → ℂ) → ℂ, AnalyticAt ℂ q z ∧ q z ≠ 0 ∧
        ∀ᶠ w in 𝓝 z, c * entireTheta (stdSpace E Unit).vacElem w = q w * S i _ (t w ≫ π) := by
  obtain ⟨u, hu⟩ := LineBundle.picClass_eq_iff.mp hclass
  obtain ⟨s, hs, -, hval⟩ := LineBundle.exists_isSection_eq_mul (𝟙 Y)
    (M := A.mul B.inv) (L := L.pull π) hu.1 (hS.pull π) (h_fibre := by simp)
  obtain ⟨G, hG, hread⟩ := hA.exists_theta_of_isSection hB hs ht
    (fun l hl z _ ↦ by rw [hper l hl z])
  have hdiff := hA.isAppellHumbert.add hB.isAppellHumbert.neg
  have hstd := isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
  let gauge (w : (InfinitePlace E × Unit → ℂ)) :=
    Complex.exp (((fockForm (InfinitePlace E × Unit)) w w - (T + -U) w w) / 2)
  have hg (w : (InfinitePlace E × Unit → ℂ)) : AnalyticAt ℂ gauge w := analytic_gauge hdiff hstd hR w
  have hn : IsThetaFunction (idealLattice E Unit) (fun w ↦ gauge w * G w) :=
    (mem_thetaSpace_iff_isThetaFunction (cmActionFock_traceOneStarInt E Unit)).1
      (hdiff.exp_mul_mem_thetaSpace hstd hR hχ hG)
  obtain ⟨c, hc⟩ := (stdSpace E Unit).isThetaFunction_iff.1 hn
  refine ⟨c, fun z i hi ↦ ?_⟩
  obtain ⟨j, hj⟩ := A.exists_landsIn (t z)
  obtain ⟨k, hk⟩ := B.exists_landsIn (t z)
  let ij := ((j, k), i)
  have hz : LandsIn (t z) (((A.mul B.inv).mul (L.pull π).inv).opens ij) :=
    landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hj, hk⟩, landsIn_preimage.mpr hi⟩
  obtain ⟨hnear, hau⟩ := ht z (hu.1.1 ij) hz
  have hza := ((hA.hasFieldCoords z j).1.mp hj).ne_zero
  have hzb := ((hB.hasFieldCoords z k).1.mp hk).ne_zero
  have hana := analyticAt_of_eventually_differentiableAt (.of_forall (hA.mem_thetaSpace j).1) (p := z)
  have hanb := analyticAt_of_eventually_differentiableAt (.of_forall (hB.mem_thetaSpace k).1) (p := z)
  let q (w : (InfinitePlace E × Unit → ℂ)) := gauge w * u ij _ (t w) * a w j / b w k
  refine ⟨q, (((hg z).mul hau).mul hana).div hanb hzb,
    div_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hu.2 ij _ _ hz).ne_zero) hza) hzb, ?_⟩
  filter_upwards [hnear] with w hw
  obtain ⟨hab, hil⟩ := landsIn_inf.mp hw
  obtain ⟨haj, hbk⟩ := landsIn_inf.mp hab
  have ha' := ((hA.hasFieldCoords w j).1.mp haj).ne_zero
  have hb' := ((hB.hasFieldCoords w k).1.mp hbk).ne_zero
  have hcoef := hval (j, k) i _ (t w) (by simpa using hab) (by simpa using hil)
  change s (j, k) _ (t w) = u ij _ (t w) * S i _ (t w ≫ π) at hcoef
  have hh := hread j k w ha' hb'
  have hproduct := congrFun hc w
  change c * entireTheta (stdSpace E Unit).vacElem w = gauge w * G w at hproduct
  rw [hproduct]
  dsimp only [q]
  field_simp [ha', hb'] at hh ⊢
  linear_combination gauge w * (hh.symm.trans (congrArg (fun x ↦ x * a w j) hcoef))

end Comparison

section Divisor

variable {E : Type} [Field E] [CMType E] [WeilData E] {K : Type} [Field K] {σ : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))} {S : M.chart → PointFn M.X}

/-- Two projective systems on the same complex fibre representing consecutive
powers of the given line identify the divisor needed by the principal endpoint.
The characteristic comparison is on the period lattice, and the nonzero reading
of the integral section can occur anywhere on the cover. -/
theorem HasVacuumThetaDivisor.of_projective_powers {Y : Scheme.{0}} (π : Y ⟶ M.X)
    {J J' : Type} {A : LineBundle Y J} {B : LineBundle Y J'} (d : ℕ)
    (hAclass : A.picClass = (d + 1) • (M.line.pull π).picClass)
    (hBclass : B.picClass = d • (M.line.pull π).picClass)
    {e : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ M.group)}
    {t : (InfinitePlace E × Unit → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Y)}
    (htp : ∀ z, t z ≫ π = (e z).left)
    {T U : RealComplexForm (InfinitePlace E × Unit → ℂ)}
    {α β : (InfinitePlace E × Unit → ℂ) → ℂ}
    {a : (InfinitePlace E × Unit → ℂ) → J → ℂ} {b : (InfinitePlace E × Unit → ℂ) → J' → ℂ}
    (hA : HasThetaCoords (realLattice E Unit) t A T α a)
    (hB : HasThetaCoords (realLattice E Unit) t B U β b)
    (ht : ∀ z, HolomorphicAt t z) (hper : ∀ l ∈ realLattice E Unit, ∀ z, t (z + l) = t z)
    (hR : (T + -U).riemannForm = (fockForm (InfinitePlace E × Unit)).riemannForm)
    (hχ : ∀ l ∈ realLattice E Unit, (α * β⁻¹) l =
      canonicalMultiplier (fockForm (InfinitePlace E × Unit))
        (cmActionFock E Unit (traceOneStarInt E)) l)
    (hS : M.line.IsSection S) (hne : ∃ z i, LandsIn (e z).left (M.line.opens i) ∧ S i _ (e z).left ≠ 0) :
    HasVacuumThetaDivisor (E := E) (M := M) e S := by
  have hclass : (A.mul B.inv).picClass = (M.line.pull π).picClass := by
    change A.picClass + -B.picClass = _
    rw [hAclass, hBclass, succ_nsmul]
    abel
  obtain ⟨c, hc⟩ := exists_vacuumScalar_of_projective_difference π hclass hA hB ht hper hR hχ hS
  simp only [htp] at hc
  obtain ⟨w, j, hj, hs⟩ := hne
  have hcne : c ≠ 0 := by
    obtain ⟨q, -, hq, heq⟩ := hc w j hj
    intro h
    have hzero := heq.self_of_nhds
    rw [h, zero_mul] at hzero
    exact mul_ne_zero hq hs hzero.symm
  intro z
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (e z).left
  obtain ⟨q, hq, hqu, heq⟩ := hc z i hi
  refine ⟨i, hi, fun x ↦ q x / c, fun x ↦ c / q x, hq.div_const, analyticAt_const.div hq hqu, ?_⟩
  filter_upwards [heq, hq.continuousAt.eventually_ne hqu] with x hx hqx
  constructor
  · rw [div_mul_eq_mul_div, eq_div_iff hcne, mul_comm]
    exact hx
  · rw [div_mul_eq_mul_div, eq_div_iff hqx, mul_comm]
    exact hx.symm

end Divisor

section Principal

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}

/-- The generator of the rank-one section module has a nonzero reading on every
surjective complex uniformisation. Smoothness gives density over the generic
complex base point, so its chart coefficients detect a nonzero integral section. -/
theorem _root_.ERH.VacuumDescent.PrincipalThetaModel.exists_nonzero_complex_reading
    (D : PrincipalThetaModel K) {V : Type}
    (e : V → (Over.mk (complexBase σ) ⟶ D.group)) (hsurj : Function.Surjective e) :
    ∃ z i, LandsIn (e z).left (D.line.opens i) ∧ D.section i _ (e z).left ≠ 0 := by
  classical
  let f := σ.comp (algebraMap (𝓞 K) K)
  have hinj : Function.Injective f := σ.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have hdom : IsDominant (complexBase σ) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).2 (by
      rw [(RingHom.injective_iff_ker_eq_bot f).mp hinj]
      exact bot_le)⟩
  have hbase : IsDenseFamily (fun _ : Spec (CommRingCat.of ℂ) ↦ complexBase σ) := by
    convert (complexBase σ).denseRange
    exact congrArg _ (by subsingleton)
  have hsep : IsSeparatingFamily (fun z ↦ (e z).left) := by
    refine ⟨GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian D.group.hom,
      hbase.of_fibres D.group.hom ?_⟩
    intro _ y hy
    obtain ⟨z, hz⟩ := hsurj (Over.homMk y hy)
    exact ⟨z, congrArg (fun g ↦ g.left) hz⟩
  by_contra! hzero
  apply (D.basis.ne_zero ())
  apply Subtype.ext
  funext i R y
  by_cases hi : LandsIn y (D.line.opens i)
  · exact hsep.pointFn_ext (g := 0) (D.isSection.1 i) (by simp [PointFn.IsRegularOn])
      (fun z hz ↦ hzero z i hz) R y hi
  · exact (D.basis ()).property.2 i R y hi

end Principal

section Marked

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The two algebraic maps on the given fibre lift the trace-one CM operator and
its sum with the identity. Their Picard identity selects the theta characteristic. -/
def HasTraceOnePicardLaw {Y : Scheme.{0}} {I : Type} (L : LineBundle Y I)
    (t : (InfinitePlace E × Unit → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Y)) : Prop :=
  let β := cmActionFock E Unit (traceOneStarInt E)
  ∃ b c : Y ⟶ Y, (∀ z, t (β z) = t z ≫ b) ∧ (∀ z, t (z + β z) = t z ≫ c) ∧
    L.picClass + L.picClass + L.picClass.pull b = L.picClass.pull c

section Polarization

open CategoryTheory New.Variety

variable {S : Scheme.{0}} {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A]
  {c : Pic A.left} {T : Over S}

private theorem pairing_add_of_cube (cube : c.CubeLaw) (x y z : T ⟶ A) :
    c.pairing (x + y) z = c.pairing x z + c.pairing y z := by
  unfold Pic.pairing
  linear_combination (norm := abel) cube x y z

private theorem pairing_add_right_of_cube (cube : c.CubeLaw) (x y z : T ⟶ A) :
    c.pairing x (y + z) = c.pairing x y + c.pairing x z := by
  rw [pairing_comm x, pairing_add_of_cube cube, pairing_comm y, pairing_comm z]

/-- Class of the normalized Poincaré line of the polarization pulled back along
the graph of the trace-one CM endomorphism. -/
def traceOneGraphClass (c : Pic A.left) : Pic A.left :=
  c.pairing (traceOneStarInt E • 𝟙 A) (𝟙 A)

private theorem graph_at (x : T ⟶ A) :
    (traceOneGraphClass (E := E) c).atPoint x = c.pairing (traceOneStarInt E • x) x := by
  simp [traceOneGraphClass, Pic.atPoint, Pic.pairing, ← c.pull_comp, ← Over.comp_left, comp_add,
    ModuleObj.comp_smul]

/-- On the given group scheme the trace-one graph class has an integral line
representative with a rigidifying frame at zero and an isomorphism with its
pullback by inversion. These are the line and the two corresponding fields of
the principal model, before choosing a generator of its pushforward. -/
theorem exists_rigidified_symmetric_graphLine (cube : c.CubeLaw) :
    ∃ (I : Type) (L : LineBundle A.left I) (r : I → PointFn S),
      L.picClass = traceOneGraphClass (E := E) c ∧
      (L.pull (0 : Over.mk (𝟙 S) ⟶ A).left).IsFrame r ∧
      (L.pull (-𝟙 A).left).IsIsomorphic L := by
  obtain ⟨I, L, hL⟩ := (traceOneGraphClass (E := E) c).exists_picClass_eq
  have hz : (L.pull (0 : Over.mk (𝟙 S) ⟶ A).left).picClass = 0 := by
    rw [← Pic.pull_picClass, hL]
    change (traceOneGraphClass (E := E) c).atPoint (0 : Over.mk (𝟙 S) ⟶ A) = 0
    rw [graph_at, smul_zero]
    simp [Pic.pairing]
  obtain ⟨r, hr⟩ := LineBundle.exists_isFrame_of_picClass_eq_zero hz
  refine ⟨I, L, r, hL, hr, LineBundle.picClass_eq_iff.1 ?_⟩
  rw [← Pic.pull_picClass, hL]
  change (traceOneGraphClass (E := E) c).atPoint (-𝟙 A) = _
  have negLeft (x y : A ⟶ A) : c.pairing (-x) y = -c.pairing x y := by
    rw [eq_neg_iff_add_eq_zero, ← pairing_add_of_cube cube, neg_add_cancel]
    simp [Pic.pairing]
  rw [graph_at, smul_neg, negLeft, pairing_comm _ (-𝟙 A), negLeft, neg_neg, pairing_comm (𝟙 A)]
  rfl

/-- The graph line has the original polarization. The two cross terms in its
pairing sum to that polarization because the adjoint of β is 1 − β. -/
theorem traceOneGraphClass_pairing (cube : c.CubeLaw)
    (adj : ∀ {T : Over S} (x y : T ⟶ A), c.pairing (traceOneStarInt E • x) y =
      c.pairing x ((1 - traceOneStarInt E) • y)) (x y : T ⟶ A) :
    (traceOneGraphClass (E := E) c).pairing x y = c.pairing x y := by
  change (traceOneGraphClass (E := E) c).atPoint (x + y) - _ - _ + _ = _
  simp only [graph_at, smul_add, smul_zero, pairing_add_of_cube cube,
    pairing_add_right_of_cube cube]
  have cross : c.pairing (traceOneStarInt E • x) y + c.pairing (traceOneStarInt E • y) x =
      c.pairing x y := by
    rw [adj, pairing_comm (traceOneStarInt E • y), ← pairing_add_right_of_cube cube, ← add_smul]
    simp
  have hz : c.pairing (0 : T ⟶ A) 0 = 0 := by simp [Pic.pairing]
  linear_combination (norm := abel) cross + hz

/-- Choosing the physical line in the trace-one graph class gives the Picard identity
for its signed theta divisor. The diagrams refer to the specified exponential. -/
theorem HasTraceOnePicardLaw.of_polarizationGraph
    {I : Type} {L : LineBundle A.left I}
    {t : (InfinitePlace E × Unit → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ A.left)}
    (cube : c.CubeLaw) (adj : ∀ {T : Over S} (x y : T ⟶ A),
      c.pairing (traceOneStarInt E • x) y = c.pairing x ((1 - traceOneStarInt E) • y))
    (hL : L.picClass = traceOneGraphClass (E := E) c)
    (hb : ∀ z, t (cmActionFock E Unit (traceOneStarInt E) z) =
      t z ≫ (traceOneStarInt E • 𝟙 A).left)
    (hc : ∀ z, t (z + cmActionFock E Unit (traceOneStarInt E) z) =
      t z ≫ (𝟙 A + traceOneStarInt E • 𝟙 A).left) : HasTraceOnePicardLaw L t := by
  refine ⟨_, _, hb, hc, ?_⟩
  rw [hL]
  let g := traceOneGraphClass (E := E) c
  have he : g.pairing (traceOneStarInt E • 𝟙 A) (𝟙 A) = g :=
    traceOneGraphClass_pairing cube adj _ _
  have hz : g.atPoint (0 : A ⟶ A) = 0 := by
    change (traceOneGraphClass (E := E) c).atPoint _ = _
    rw [graph_at, smul_zero]
    simp [Pic.pairing]
  unfold Pic.pairing at he
  rw [hz, add_zero, add_comm (traceOneStarInt E • 𝟙 A)] at he
  simpa [Pic.atPoint, Over.id_left, Pic.pull_id] using (show
    g.atPoint (𝟙 A) + g + g.atPoint (traceOneStarInt E • 𝟙 A) =
      g.atPoint (𝟙 A + traceOneStarInt E • 𝟙 A) by linear_combination (norm := abel) -he)

/-- On the marked complex uniformisation, equivariance for the single trace-one
endomorphism gives both algebraic diagrams by additivity. -/
theorem HasTraceOnePicardLaw.of_cmUniformisation
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj (𝓞 E) A]
    {I : Type} {L : LineBundle A.left I} {c : Pic A.left}
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ)) (cube : c.CubeLaw)
    (adj : ∀ {T : Over (Spec (CommRingCat.of ℂ))} (x y : T ⟶ A), c.pairing (traceOneStarInt E • x) y =
      c.pairing x ((1 - traceOneStarInt E) • y))
    (hL : L.picClass = traceOneGraphClass (E := E) c)
    (hb : ∀ z, u.expMap (cmActionFock E Unit (traceOneStarInt E) z) = traceOneStarInt E • u.expMap z) :
    HasTraceOnePicardLaw L (atGeneric (O := ℂ) u.expMap) := by
  apply HasTraceOnePicardLaw.of_polarizationGraph cube adj hL
  · intro z
    simp [hb, ← Over.comp_left]
  · intro z
    simp [hb, ← Over.comp_left, comp_add]

section BaseChange

variable {S' : Scheme.{0}} {A' : Over S'} [AddObj A'] [ModuleObj (𝓞 E) A']
  {η : S' ⟶ S} {p : (Over.map η).obj A' ⟶ A}

/-- The normalized graph line commutes with group base change. In particular a
single integral choice determines the signed class at every complex embedding. -/
theorem traceOneGraphClass_pull (base : IsGroupBaseChange (R := 𝓞 E) η p) :
    (traceOneGraphClass (E := E) c).pull p.left =
      traceOneGraphClass (E := E) (A := A') (c.pull p.left) := by
  have point (x : A' ⟶ A') : Pic.atPoint (A := A') (c.pull p.left) x =
      Pic.atPoint (A := A) c (base.pointEquiv x) := by
    change Pic.pull x.left (Pic.pull p.left c) = Pic.pull (x.left ≫ p.left) c
    rw [Pic.pull_comp]
  have hid : base.pointEquiv (𝟙 A') = p := by
    apply Over.OverMorphism.ext
    simp [IsGroupBaseChange.pointEquiv_apply]
  change (traceOneGraphClass (E := E) c).atPoint p = _
  rw [graph_at]
  simp only [traceOneGraphClass, Pic.pairing, point, map_add, map_smul, map_zero, hid]

end BaseChange

end Polarization

/-- The trace-one Picard identity determines the semicharacter of every projective
power. Apply the identity to that power, compare the two coordinate systems and
cancel the two nonvanishing factors in the Appell–Humbert cocycle. -/
theorem HasTraceOnePicardLaw.multiplier {Y : Scheme.{0}} {I J : Type} {L : LineBundle Y I}
    {t : (InfinitePlace E × Unit → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Y)}
    (law : HasTraceOnePicardLaw L t) (ht : ∀ z, HolomorphicAt t z)
    (hper : ∀ l ∈ realLattice E Unit, ∀ z, t (z + l) = t z)
    {A : LineBundle Y J} {d : ℕ} (hclass : A.picClass = d • L.picClass)
    {T : RealComplexForm (InfinitePlace E × Unit → ℂ)}
    {α : (InfinitePlace E × Unit → ℂ) → ℂ} {a : (InfinitePlace E × Unit → ℂ) → J → ℂ}
    (h : HasThetaCoords (realLattice E Unit) t A T α a)
    (hR : T.riemannForm = d • (fockForm (InfinitePlace E × Unit)).riemannForm)
    (l : InfinitePlace E × Unit → ℂ) (hl : l ∈ realLattice E Unit) :
    α l = canonicalMultiplier (fockForm (InfinitePlace E × Unit))
      (cmActionFock E Unit (traceOneStarInt E)) l ^ d := by
  obtain ⟨b, c, hb, hc, hpic⟩ := law
  let β := cmActionFock E Unit (traceOneStarInt E)
  have hβ (v) (hv : v ∈ realLattice E Unit) : β v ∈ realLattice E Unit :=
    (isHermitianAction_realLattice E Unit).map_mem _ _ hv
  have hsum (v) : (1 + β) v = v + β v := rfl
  have h1 := h.pull β hb hβ
  have h2 := h.pull (1 + β) (fun z ↦ (hsum z) ▸ hc z)
    (fun v hv ↦ (hsum v) ▸ (realLattice E Unit).add_mem hv (hβ v hv))
  have hpicA : ((A.mul A).mul (A.pull b)).picClass = (A.pull c).picClass := by
    change A.picClass + A.picClass + A.picClass.pull b = A.picClass.pull c
    rw [hclass, map_nsmul, map_nsmul]
    simpa only [nsmul_add] using congrArg (d • ·) hpic
  have hchar := (((h.mul h).mul h1).riemannForm_eq_of_isFrame h2
    (LineBundle.picClass_eq_iff.mp hpicA).choose_spec ht hper).2.1 l hl
  change α l * α l * α (β l) = α (l + β l) at hchar
  have hadd := h.isAppellHumbert.semicharacter l hl (β l) (hβ l hl)
  have hne := mul_ne_zero (h.isAppellHumbert.ne_zero hl) (h.isAppellHumbert.ne_zero (hβ l hl))
  have hcanon : α l = canonicalMultiplier T β l := by
    apply mul_left_cancel₀ hne
    calc
      α l * α (β l) * α l = α l * α l * α (β l) := by ring
      _ = α (l + β l) := hchar
      _ = _ := hadd
  rw [hcanon, canonicalMultiplier, canonicalMultiplier, hR, ← Complex.exp_nat_mul]
  congr 1
  simp only [LinearMap.smul_apply, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

/-- A linear system for a prescribed tensor power on the given complex fibre, with
theta coordinates with the alternating Riemann form of that power. Its chart
cover can differ from the integral trivializing cover. -/
def HasPolarizedProjectivePower {Y : Scheme.{0}} {I : Type} (L : LineBundle Y I)
    (t : (InfinitePlace E × Unit → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Y)) (d : ℕ) : Prop :=
  ∃ (J : Type) (A : LineBundle Y J) (a : (InfinitePlace E × Unit → ℂ) → J → ℂ)
    (T : RealComplexForm (InfinitePlace E × Unit → ℂ)) (α : (InfinitePlace E × Unit → ℂ) → ℂ),
    A.picClass = d • L.picClass ∧ Nonempty (HasThetaCoords (realLattice E Unit) t A T α a) ∧
    T.riemannForm = d • (fockForm (InfinitePlace E × Unit)).riemannForm

/-- A marked morphism to a projective PEL theta object supplies the coordinates
of a power. The marking need only match the two rational trace pairings on the
half-ideal. Their real bilinear extensions determine the Riemann form. -/
theorem HasPolarizedProjectivePower.of_torusModel
    {F : Type} [Field F] [CMBase F] {D : PEL F} {S : Scheme.{0}}
    {τ : S ⟶ Spec (CommRingCat.of (𝓞 F))} {X : ThetaFamily D S τ}
    {O : Type} [CommRing O] [ValuativeArc O] {y : ThetaObject X (Spec (CommRingCat.of O))}
    {g : Matrix.GeneralLinearGroup D.Index (𝔸f F)} {ℓ : Matrix D.Index D.Index ℂ}
    {W : Type} [FinComplexSpace W] {Y : PeriodMap D g ℓ W} (m : y.TorusModel Y)
    {Z : Scheme.{0}} {I : Type} (L : LineBundle Z I)
    (t : (InfinitePlace E × Unit → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Z))
    (f : Z ⟶ y.groupScheme.left) (v : (InfinitePlace E × Unit → ℂ) →L[ℂ] W) (d : ℕ)
    (pic : (y.lineBundle.pull f).picClass = d • L.picClass)
    (points : ∀ x, atGeneric m.uniformisation.expMap (v x) = t x ≫ f)
    (periods : ∀ x ∈ realLattice E Unit, v x ∈ m.uniformisation.lattice)
    (tracePair : ∀ a ∈ idealLattice E Unit, ∀ b ∈ idealLattice E Unit,
      Variety.polarisationForm D Y.formMatrix (Y.realEquiv.symm (v (realImage a)))
        (Y.realEquiv.symm (v (realImage b))) = d * ratRiemannForm a b) :
    HasPolarizedProjectivePower L t d := by
  refine ⟨_, _, _, _, _, pic, ⟨m.hasThetaCoords.pull v points periods⟩, ?_⟩
  apply LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := realLattice E Unit))
  intro x hx
  apply LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := realLattice E Unit))
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_realLattice.1 hx
  obtain ⟨b, hb, rfl⟩ := mem_realLattice.1 hz
  have hp := Y.riemannForm_eq (Y.realEquiv.symm (v (realImage a)))
    (Y.realEquiv.symm (v (realImage b)))
  simpa only [riemannForm_pullForm, LinearMap.smul_apply, nsmul_eq_mul, ratRiemannForm,
    ContinuousLinearEquiv.apply_symm_apply] using
    (hp.trans (tracePair a ha b hb))

/-- Only one power needs its Riemann form identified. Appell–Humbert gives
coordinates on a projective presentation of the preceding power. Raising the two
presentations to the common degree identifies their alternating forms. -/
theorem HasPolarizedProjectivePower.previous {Y : Over (Spec (CommRingCat.of ℂ))} [AddObj Y]
    {I J : Type} [Finite J] {L : LineBundle Y.left I} {N : LineBundle Y.left J}
    (u : Uniformisation Y (InfinitePlace E × Unit → ℂ)) (lat : u.lattice = realLattice E Unit)
    {d : ℕ} (hn : N.picClass = d • L.picClass) (emb : N.IsProjEmbedding Y.hom)
    (par : N.picClass.ParallelogramLaw)
    (h : HasPolarizedProjectivePower L (atGeneric (O := ℂ) u.expMap) (d + 1)) :
    HasPolarizedProjectivePower L (atGeneric (O := ℂ) u.expMap) d := by
  obtain ⟨_, A, a, T, α, ha, ⟨hA⟩, hR⟩ := h
  obtain ⟨U, β, b, hB, _⟩ := u.appell_humbert emb par
  have hBn : HasThetaCoords (realLattice E Unit) (atGeneric (O := ℂ) u.expMap) N U β b := lat ▸ hB
  have hpic : (N.pow (d + 1)).picClass = (A.pow d).picClass := by
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow, hn, ha, smul_smul, smul_smul, Nat.mul_comm]
  have hp := u.atGeneric_add_of_mem
  rw [lat] at hp
  have hforms := ((hBn.pow (d + 1)).riemannForm_eq_of_isFrame (hA.pow d)
    (LineBundle.picClass_eq_iff.mp hpic).choose_spec u.holomorphicAt hp).1
  refine ⟨J, N, b, U, β, hn, ⟨hBn⟩, ?_⟩
  have hm : (d + 1) • U.riemannForm =
      (d + 1) • (d • (fockForm (InfinitePlace E × Unit)).riemannForm) := by
    simpa only [map_nsmul, hR, smul_smul, Nat.mul_comm d (d + 1)] using hforms
  apply LinearMap.ext₂
  intro x y
  have hv := congrArg (fun F : LinearMap.BilinForm ℝ (InfinitePlace E × Unit → ℂ) ↦ F x y) hm
  simp only [LinearMap.smul_apply, nsmul_eq_mul] at hv ⊢
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)) hv

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}

/-- On the specified complex fibre of the integral principal model, the graph
identification, cube and Rosati adjunction all descend from the same integral
polarization. Only equivariance of the marked exponential is checked on this fibre. -/
theorem HasTraceOnePicardLaw.of_integralGraph (D : PrincipalThetaModel K)
    [ModuleObj (𝓞 E) D.group] (c : Pic D.group.left) (cube : c.CubeLaw)
    (adj : ∀ {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y : T ⟶ D.group),
      c.pairing (traceOneStarInt E • x) y = c.pairing x ((1 - traceOneStarInt E) • y))
    (hL : D.line.picClass = traceOneGraphClass (E := E) c)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj D.group) (InfinitePlace E × Unit → ℂ))
    (hb : ∀ z, u.expMap (cmActionFock E Unit (traceOneStarInt E) z) = traceOneStarInt E • u.expMap z) :
    HasTraceOnePicardLaw (D.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app D.group).left)
      (atGeneric (O := ℂ) u.expMap) := by
  let base := New.Variety.isGroupBaseChange_counit (O := 𝓞 E) (complexBase σ) (A := D.group)
  let π := ((Over.mapPullbackAdj (complexBase σ)).counit.app D.group).left
  have point {T : Over (Spec (CommRingCat.of ℂ))}
      (x : T ⟶ (Over.pullback (complexBase σ)).obj D.group) :
      Pic.atPoint (A := (Over.pullback (complexBase σ)).obj D.group) (c.pull π) x =
        Pic.atPoint (A := D.group) c (base.pointEquiv x) := by
    change Pic.pull x.left (Pic.pull π c) = Pic.pull (x.left ≫ π) c
    rw [Pic.pull_comp]
  apply HasTraceOnePicardLaw.of_cmUniformisation (c := c.pull π) u _ _ _ hb
  · intro T x y z
    simp only [point, map_add, map_zero]
    exact cube (base.pointEquiv x) (base.pointEquiv y) (base.pointEquiv z)
  · intro T x y
    simpa only [Pic.pairing, point, map_add, map_smul, map_zero] using
      adj (base.pointEquiv x) (base.pointEquiv y)
  · rw [← Pic.pull_picClass, hL]
    exact traceOneGraphClass_pull (E := E) (A := D.group)
      (A' := (Over.pullback (complexBase σ)).obj D.group) (c := c) base

/-- Projective theta coordinates in consecutive powers of the physical line along
the specified uniformisation. The two coordinate systems may use different covers. -/
def HasMarkedThetaPowers (D : PrincipalThetaModel K)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj D.group)
      (InfinitePlace E × Unit → ℂ)) : Prop :=
  let Y := (Over.pullback (complexBase σ)).obj D.group
  let π := ((Over.mapPullbackAdj (complexBase σ)).counit.app D.group).left
  let t : _ → (Spec (CommRingCat.of ℂ) ⟶ Y.left) := atGeneric (O := ℂ) (A := (Over.pullback (complexBase σ)).obj D.group) u.expMap
  HasTraceOnePicardLaw (D.line.pull π) t ∧
    ∃ (d : ℕ) (J : Type) (_ : Finite J) (N : LineBundle Y.left J),
      N.picClass = d • (D.line.pull π).picClass ∧ N.IsProjEmbedding Y.hom ∧
      HasPolarizedProjectivePower (E := E) (D.line.pull π) t (d + 1)

/-- The projective comparison supplies the signed divisor at the exponential of
the specified uniformisation. Its surjectivity detects the integral generator. -/
theorem HasMarkedThetaPowers.signedDivisor {D : PrincipalThetaModel K}
    {u : Uniformisation ((Over.pullback (complexBase σ)).obj D.group)
      (InfinitePlace E × Unit → ℂ)}
    (h : HasMarkedThetaPowers (E := E) D u) (lat : u.lattice = realLattice E Unit)
    (par : D.line.picClass.ParallelogramLaw) :
    HasVacuumThetaDivisor (E := E) (M := D.model par)
      (markedExpMap (σ := σ) (M := D.model par) u) D.section := by
  obtain ⟨law, d, J, _, N, hN, emb, upper⟩ := h
  let π := ((Over.mapPullbackAdj (complexBase σ)).counit.app D.group).left
  have hbase := New.Variety.isGroupBaseChange_counit (complexBase σ) (A := D.group) (O := ℤ)
  have hpar : Pic.ParallelogramLaw (A := (Over.pullback (complexBase σ)).obj D.group)
      (D.line.pull π).picClass := by
    intro T x y
    have hpoint (v : T ⟶ (Over.pullback (complexBase σ)).obj D.group) :
        Pic.atPoint (A := (Over.pullback (complexBase σ)).obj D.group) (T := T)
          (D.line.pull π).picClass v =
        Pic.atPoint (A := D.group) (T := (Over.map (complexBase σ)).obj T)
          D.line.picClass (hbase.pointEquiv v) := hbase.atPoint_picClass_pull v
    simp only [hpoint, map_add, map_sub, map_zero]
    exact par (hbase.pointEquiv x) (hbase.pointEquiv y)
  have hnpar : Pic.ParallelogramLaw (A := (Over.pullback (complexBase σ)).obj D.group) N.picClass := by
    intro T x y
    rw [hN]
    simpa only [Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) d] using
      congrArg (d • ·) (hpar x y)
  obtain ⟨_, _, _, _, β, hBclass, ⟨hB⟩, hBform⟩ :=
    HasPolarizedProjectivePower.previous u lat hN emb hnpar upper
  obtain ⟨_, _, _, _, α, hAclass, ⟨hA⟩, hAform⟩ := upper
  let g := complexPointEquiv (M := D.model par)
    (New.Variety.isGroupBaseChange_counit (complexBase σ))
  let e := g.toAddMonoidHom.comp u.expMap
  have he (z) : atGeneric (O := ℂ) (A := (Over.pullback (complexBase σ)).obj D.group)
      u.expMap z ≫ π = (e z).left :=
    (complexPointEquiv_left (M := D.model par)
      (New.Variety.isGroupBaseChange_counit (complexBase σ)) (u.expMap z)).symm
  have hsurj : Function.Surjective e := g.surjective.comp u.surjective
  have hper := u.atGeneric_add_of_mem
  rw [lat] at hper
  apply HasVacuumThetaDivisor.of_projective_powers (M := D.model par) π d hAclass hBclass he
    hA hB u.holomorphicAt hper _ _ D.isSection (D.exists_nonzero_complex_reading e hsurj)
  · rw [map_add, map_neg, hAform, hBform, succ_nsmul]
    abel
  · intro l hl
    let χ := canonicalMultiplier (fockForm (InfinitePlace E × Unit))
      (cmActionFock E Unit (traceOneStarInt E))
    change α l * (β l)⁻¹ = χ l
    rw [law.multiplier u.holomorphicAt hper hAclass hA hAform l hl,
      law.multiplier u.holomorphicAt hper hBclass hB hBform l hl]
    change χ l ^ (d + 1) * (χ l ^ d)⁻¹ = χ l
    rw [pow_succ']
    have hne : χ l ≠ 0 := Complex.exp_ne_zero _
    field_simp [hne]

/-- Supply the physical or conjugate divisor on the given Weil field and embedding.
The retained uniformisation is the one used by the section metric at this place. -/
def HasMarkedThetaPowers.fibreDivisor {D : PrincipalThetaModel K}
    {u : Uniformisation ((Over.pullback (complexBase σ)).obj D.group)
      (InfinitePlace E × Unit → ℂ)}
    (h : HasMarkedThetaPowers (E := E) D u) (lat : u.lattice = realLattice E Unit)
    (par : D.line.picClass.ParallelogramLaw) : GeometricFibreDivisor σ (D.model par) E D.section :=
  ⟨u, lat, h.signedDivisor lat par⟩

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The chosen uniformisation of a conjugate fibre, with its periods and projective
marking in the actual Weil datum supplied by bottom reciprocity. -/
abbrev ActualClassThetaPowers (P : Parameters k) (n : ℕ) (ι η : K →+* ℂ)
    (D : PrincipalThetaModel K) (B : BottomCMTransport P (liftToEmbedding ι η)) :=
  let E' := WithPlaceEmbedding (P.E n) (CMType.conjBy (E := P.E n) (liftToEmbedding ι η)).toPlaceEmbedding
  letI : WeilData E' := (B.presentation n).val
  {u : Uniformisation ((Over.pullback (complexBase η)).obj D.group) (InfinitePlace E' × Unit → ℂ) //
    u.lattice = realLattice E' Unit ∧ HasMarkedThetaPowers (E := E') D u}

/-- Feed the projective comparison into the conjugate chart of the Bost metric. -/
def ActualClassThetaPowers.toDivisor {P : Parameters k} {n : ℕ} {ι η : K →+* ℂ}
    {D : PrincipalThetaModel K} {B : BottomCMTransport P (liftToEmbedding ι η)}
    (hp : ActualClassThetaPowers P n ι η D B) (par : D.line.picClass.ParallelogramLaw) :
    ActualClassDivisor P n ι η (D.model par) D.section B := by
  letI := (B.presentation n).val
  exact hp.property.2.fibreDivisor hp.property.1 par

/-- **Projective-powers constructor of `ThetaModelSection` taking `par : D.line.picClass.ParallelogramLaw`
directly (no `TheoremOfTheCube` premise).** -/
def ThetaModelSection.ofProjectiveThetaPowers_of_par {P : Parameters k} {s : ℕ}
    {T : ERH.ThetaModel P s} {H : SerreTensorHeight P.F}
    (D : PrincipalThetaModel T.K)
    (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase T.K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (vacuum_eq :
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)).sectionFunction
        D.section = T.F_vac)
    (pairing : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)).torsionCharts
        D.isSection).PrincipalWeilComparison q (if q = 2 then 3 else 2))
    (fibres : ∀ w : InfinitePlace T.K,
      ActualClassThetaPowers P s T.K.val.toRingHom w.embedding D (BottomCMTransport.canonical P _))
    (hv : T.v = 1)
    (degree :
      -(H.height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
        (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) ≤
        (vacuumMetric (M := D.model par) D.basis
          (fun w ↦ actualClassUniformization
            (((fibres w).toDivisor par).toFibreChart D.isSection))).normalizedDegree) :
    ThetaModelSection P s T H :=
  ThetaModelSection.ofPrincipalThetaModel_of_par D par u lat
    (powers.signedDivisor lat par) vacuum_eq pairing (fun w ↦ (fibres w).toDivisor par) hv degree

/-- **Projective-powers constructor of `ThetaModelSection` (ZERO `BottomCMTransport`, ZERO
`HasSignedThetaDivisor`, ZERO `primitive`, ZERO `parallelogram`, ZERO `content`, ZERO `arch`):**
derives both the physical and conjugate signed Cartier divisors from consecutive projective theta
powers (`HasMarkedThetaPowers`, `ActualClassThetaPowers`) and delegates directly to
`ThetaModelSection.ofPrincipalThetaModel`. -/
def ThetaModelSection.ofProjectiveThetaPowers {P : Parameters k} {s : ℕ}
    {T : ERH.ThetaModel P s} {H : SerreTensorHeight P.F}
    (D : PrincipalThetaModel T.K)
    (cube : TheoremOfTheCube (Spec (CommRingCat.of (𝓞 T.K))))
    (u : Uniformisation ((Over.pullback (complexBase T.K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (vacuum_eq :
      let par := cube.parallelogramLaw_of_isIsomorphic_pull_neg D.line D.symmetric;
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)).sectionFunction
        D.section = T.F_vac)
    (pairing : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      let par := cube.parallelogramLaw_of_isIsomorphic_pull_neg D.line D.symmetric;
      ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)).torsionCharts
        D.isSection).PrincipalWeilComparison q (if q = 2 then 3 else 2))
    (fibres : ∀ w : InfinitePlace T.K,
      ActualClassThetaPowers P s T.K.val.toRingHom w.embedding D (BottomCMTransport.canonical P _))
    (hv : T.v = 1)
    (degree :
      let par := cube.parallelogramLaw_of_isIsomorphic_pull_neg D.line D.symmetric;
      -(H.height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
        (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) ≤
        (vacuumMetric (M := D.model par) D.basis
          (fun w ↦ actualClassUniformization
            (((fibres w).toDivisor par).toFibreChart D.isSection))).normalizedDegree) :
    ThetaModelSection P s T H :=
  ThetaModelSection.ofProjectiveThetaPowers_of_par D
    (cube.parallelogramLaw_of_isIsomorphic_pull_neg D.line D.symmetric) u lat powers vacuum_eq
    pairing fibres hv degree

end Marked

end ERH.VacuumDescent.CubicalFibreModel
