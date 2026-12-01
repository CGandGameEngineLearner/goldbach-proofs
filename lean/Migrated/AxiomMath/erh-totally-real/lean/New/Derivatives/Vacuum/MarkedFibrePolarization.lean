import New.Derivatives.Vacuum.FibreWeilPairing
import New.Derivatives.Vacuum.EffectiveCubicalReference
import New.Derivatives.Vacuum.ReferenceCMGraphDescent

/-! # The signed graph frame from the algebraic polarization on division fibres -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.ThetaTori Complex FourierTransform
open ERH.VacuumDescent.AppellHumbertLine

namespace ERH.VacuumDescent.CubicalFibreModel

variable {E : Type} [Field E] [CMType E] [WeilData E] {A : Over (Spec (CommRingCat.of ℂ))}
    [IsAbelianScheme A] {I : Type} {R : LineBundle A.left I}

local notation "W" => InfinitePlace E × Unit → ℂ
local notation "H" => fockForm (InfinitePlace E × Unit)
local notation "Λ" => realLattice E Unit

/-- The geometric marked pairing on an unbounded set of division levels.
The equality compares algebraic maps of the fibres above the four division
points. It can be evaluated independently of global sections. -/
def HasMarkedFibrePairing (u : Uniformisation A W) (R : LineBundle A.left I) : Prop :=
  ∀ a ∈ idealLattice E Unit, ∀ b ∈ idealLattice E Unit, ∀ k : ℕ, ∃ m > k,
    HasFibreCommutator (R.pow m) (u.expMap ((m : ℝ)⁻¹ • realImage a)) (u.expMap ((m : ℝ)⁻¹ • realImage b))
      (Real.fourierChar (ratRiemannForm a b / (m : ℝ)) : ℂ)

/-- The algebraic pairing determines the reference form on its original
chart cover. A symmetric complex bilinear correction gives the Fock gauge
while preserving the semicharacter. -/
theorem exists_referenceFrame_of_fibrePairing (u : Uniformisation A W) (lat : u.lattice = Λ)
    (par : R.picClass.ParallelogramLaw) (mark : HasMarkedFibrePairing u R) :
    ∃ (χ : W → ℂ) (D : AnalyticPowerFrame R (atGeneric (O := ℂ) u.expMap) 1),
      IsAppellHumbert (L := Λ) H χ ∧ ∀ l ∈ Λ, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (R.opens i) →
        D.value (z+l) i = χ l * exp (H l z + H l l / 2) * D.value z i := by
  obtain ⟨B, χ, F, data, shift⟩ := exists_frame_of_parallelogram u R par
  have form : B.riemannForm = RealComplexForm.riemannForm H := by
    apply LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := Λ))
    intro x hx
    apply LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := Λ))
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_realLattice.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_realLattice.mp hy
    let r := B.riemannForm (realImage a) (realImage b)
    let s : ℝ := ratRiemannForm a b
    change r = s
    apply sub_eq_zero.mp
    apply eq_zero_of_unbounded_integral_quotients
    intro k
    obtain ⟨m, hm, comm⟩ := mark a ha b hb k
    have phase := power_riemannPhase_of_fibreCommutator u F data (fun l hl z i _ ↦ shift l hl z i) m comm
    have hm' : m ≠ 0 := ((Nat.zero_le k).trans_lt hm).ne'
    have rescale : (m • B).riemannForm ((m : ℝ)⁻¹ • realImage a) ((m : ℝ)⁻¹ • realImage b) = r / m := by
      simp [r, LinearMap.smul_apply, nsmul_eq_mul, field, Nat.cast_ne_zero.mpr hm']
    rw [RealComplexForm.riemannPhase, rescale] at phase
    refine ⟨m, hm, ?_⟩
    rw [sub_div, AddChar.map_sub_eq_div, div_eq_one]
    exact (Circle.ext phase).symm
  have marked : IsAppellHumbert (L := Λ) H χ :=
    ⟨(isHermitianAction_realLattice E Unit).isAppellHumbert.re_symm, lat ▸ data.norm_eq_one,
      fun l hl m hm ↦ form ▸ data.semicharacter l (lat ▸ hl) m (lat ▸ hm)⟩
  let Q := H - B
  have sym (x y : W) : Q x y = Q y x := by
    have h := data.sub_eq_riemannForm (u := x) (v := y)
    rw [form] at h
    change H x y - B x y = H y x - B y x
    linear_combination marked.sub_eq_riemannForm (u := x) (v := y) - h
  let g (z : W) := exp (Q z z / 2)
  have hQ : Differentiable ℂ (fun z : W ↦ Q z z) := (differentiable_of_symm Q sym).clm_apply differentiable_id
  have diff : Differentiable ℂ g := by simpa only [g, div_eq_mul_inv] using (hQ.mul_const (2 : ℂ)⁻¹).cexp
  have hol (z : W) : AnalyticAt ℂ g z := analyticAt_of_eventually_differentiableAt (.of_forall diff)
  refine ⟨χ, ⟨fun z i ↦ g z * F.value z i, fun z i hi ↦ mul_ne_zero (exp_ne_zero _) (F.unit z i hi),
    fun z i hi ↦ (hol z).mul (F.analytic z i hi),
    fun z i j hi hj ↦ by rw [mul_assoc, F.changeChart z i j hi hj]⟩, marked, ?_⟩
  intro l hl z i _
  change g (z+l) * F.value (z+l) i = _ * (g z * F.value z i)
  rw [shift l (lat ▸ hl)]
  have exponent : Q (z+l) (z+l) / 2 + (B l z + B l l / 2) = (H l z + H l l / 2) + Q z z / 2 := by
    simp only [map_add, _root_.add_apply, sym z l]
    simp only [Q, _root_.sub_apply]
    ring
  have e := congrArg exp exponent
  rw [exp_add (Q (z+l) (z+l) / 2), exp_add (H l z + H l l / 2)] at e
  dsimp only [g]
  linear_combination χ l * F.value z i * e

/-- The marked fibre pairing supplies the signed graph frame without any
effectivity or projective presentation of the reference. -/
theorem exists_signedFrame_of_fibrePairing [ModuleObj (𝓞 E) A]
    (u : Uniformisation A W) (lat : u.lattice = Λ)
    (cm : ∀ z, u.expMap (cmActionFock E Unit (traceOneStarInt E) z) = traceOneStarInt E • u.expMap z)
    (par : R.picClass.ParallelogramLaw) (mark : HasMarkedFibrePairing u R)
    {J : Type} (M : LineBundle A.left J) (graph : M.picClass = traceOneGraphClass (E := E) R.picClass) :
    ∃ C : AnalyticPowerFrame M (atGeneric (O := ℂ) u.expMap) 1, ∀ γ ∈ idealLattice E Unit, ∀ z i,
      LandsIn (atGeneric (O := ℂ) u.expMap z) (M.opens i) →
        C.value (z + realImage γ) i = ahMultiplier γ z * C.value z i := by
  obtain ⟨χ, D, data, shift⟩ := exists_referenceFrame_of_fibrePairing u lat par mark
  apply exists_signedFrame_of_referenceFrame u lat cm D _ M graph
  intro l hl
  refine ⟨χ l * exp (H l l / 2), mul_ne_zero (data.ne_zero hl) (exp_ne_zero _), fun z i hi ↦ ?_⟩
  rw [shift l hl z i hi, exp_add]
  ring

/-- The input to the marked-variety stage constructor follows from the
geometric pairing and one nonzero section of any positive reference power. -/
theorem HasPolarizedProjectivePower.of_effectiveFibrePairing (u : Uniformisation A W) (lat : u.lattice = Λ)
    (cube : R.picClass.CubeLaw) (par : R.picClass.ParallelogramLaw) (mark : HasMarkedFibrePairing u R)
    {J : Type} {N : LineBundle A.left J} {d : ℕ} (cls : N.picClass = d • R.picClass) (s : N.H0 ℂ) (hs : s ≠ 0) :
    HasPolarizedProjectivePower (E := E) R (atGeneric (O := ℂ) u.expMap) (2*d) := by
  obtain ⟨χ, F, data, shift⟩ := exists_referenceFrame_of_fibrePairing u lat par mark
  exact .of_effectivePower cube u lat F data.norm_eq_one shift cls s hs

variable {K : IntermediateField ℚ ℂ} {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}

/-- The arithmetic graph reads every torsion shift integrally as soon as
the geometric reference pairing is marked. No section of the reference is
required to construct or rigidify these charts. -/
theorem exists_signedCharts_of_fibrePairing (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    [ModuleObj (𝓞 E) M.group] (σ : K →+* ℂ)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) W) (lat : u.lattice = Λ)
    (cm : ∀ z, u.expMap (cmActionFock E Unit (traceOneStarInt E) z) = traceOneStarInt E • u.expMap z)
    {J : Type} (R : LineBundle ((Over.pullback (complexBase σ)).obj M.group).left J)
    (par : Pic.ParallelogramLaw (A := (Over.pullback (complexBase σ)).obj M.group) R.picClass)
    (mark : HasMarkedFibrePairing u R)
    (graph : (M.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left).picClass =
      traceOneGraphClass (E := E) R.picClass) :
    ∃ C : SignedCharts σ M E, C.expMap = markedExpMap u ∧ ∀ (S : M.chart → PointFn M.X), M.line.IsSection S →
      ∀ γ : Unit → E, IsIntegral ℤ (ratShift γ (C.sectionFunction S) 0) := by
  obtain ⟨F, shift⟩ := exists_signedFrame_of_fibrePairing u lat cm par mark _ graph
  exact exists_signedCharts_of_frame M u lat F shift

variable [NumberField K]

/-- In the presence of one effective reference power the same fibre pairing
also supplies T5's marked principalization on the actual integral graph. -/
theorem principalization_of_effectiveFibrePairing
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) [ModuleObj (𝓞 (P.E n)) M.group]
    (parM : M.line.picClass.ParallelogramLaw) (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group) (P.Φ n × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, u.expMap (cmActionFock (P.E n) Unit a z) = a • u.expMap z)
    {I J : Type} (R : LineBundle ((Over.pullback (complexBase K.val.toRingHom)).obj M.group).left I)
    (par : Pic.ParallelogramLaw (A := (Over.pullback (complexBase K.val.toRingHom)).obj M.group) R.picClass)
    (mark : HasMarkedFibrePairing u R)
    (graph : (M.line.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app M.group).left).picClass =
      traceOneGraphClass (E := P.E n) R.picClass)
    (N : LineBundle ((Over.pullback (complexBase K.val.toRingHom)).obj M.group).left J) {d : ℕ}
    (hd : d ≠ 0) (cls : N.picClass = d • R.picClass) (s : N.H0 ℂ) (hs : s ≠ 0)
    (cube : Pic.CubeLaw (A := (Over.pullback (complexBase K.val.toRingHom)).obj M.group) R.picClass) :
    HasMarkedCMPrincipalization (M := M) (P := P) (n := n) u symm := by
  exact principalization_of_complexReference M parM symm u lat cm R cube graph (Nat.mul_ne_zero (by decide) hd)
    (.of_effectiveFibrePairing u lat cube par mark cls s hs)

end ERH.VacuumDescent.CubicalFibreModel
