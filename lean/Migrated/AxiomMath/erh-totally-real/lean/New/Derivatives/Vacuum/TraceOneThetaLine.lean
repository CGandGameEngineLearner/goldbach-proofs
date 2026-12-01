import Lib.Shimura.ArcExtension
import Lib.Shimura.Uniformisation.AppellHumbert
import New.Derivatives.Vacuum.SignedVacuumTorus
import New.Derivatives.Vacuum.CubicalHeightDivisor

/-!
# The signed basis of the algebraic Poincaré line

On a marked exponential let `b` be the endomorphism lifting the conjugate trace-one
element. Pull the Poincaré line back along `(1,b)`. The three chart coefficients of
the pullback give the signed Weil factor, even if the characteristic of the inducing
line is unknown. Two projective presentations on the complex fibre give the
inducing line as their tensor quotient. The unsigned polarization can be tested
by the ratio of algebraic commutators on an unbounded set of division levels.
The calculation works at every point, including zeros of the theta section.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.ThetaTori Complex
open ERH.VacuumDescent.CubicalFibreModel

namespace ERH.VacuumDescent.AppellHumbertLine

section Frame

variable {V : Type} [FinComplexSpace V] {X : Scheme} {ι κ : Type}
  {p : V → (Spec (CommRingCat.of ℂ) ⟶ X)} {N : LineBundle X ι} {M : LineBundle X κ}

/-- Local coordinates of a nowhere vanishing frame along the universal cover. -/
structure CoverFrame (p : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (N : LineBundle X ι) where
  value : V → ι → ℂ
  nonzero : ∀ z i, LandsIn (p z) (N.opens i) → value z i ≠ 0
  analytic : ∀ z i, LandsIn (p z) (N.opens i) → AnalyticAt ℂ (value · i) z
  transition : ∀ z i j, LandsIn (p z) (N.opens i) → LandsIn (p z) (N.opens j) →
    value z i * N.transition i j _ (p z) = value z j

namespace CoverFrame

/-- The coordinates of a projective theta presentation give the local frame. -/
def ofThetaCoords {L : Submodule ℤ V} {B : LatticeForm L} {χ : V → ℂ} {θ : V → ι → ℂ}
    (T : HasThetaCoords L p N B χ θ) : CoverFrame p N where
  value := θ
  nonzero z i hi := ((T.hasFieldCoords z).landsIn_iff_isUnit i |>.mp hi).ne_zero
  analytic _ i _ := analyticAt_of_eventually_differentiableAt (.of_forall (T.mem_thetaSpace i).1)
  transition z i j hi _ := by
    have hu := ((T.hasFieldCoords z).landsIn_iff_isUnit i).mp hi
    rw [(T.hasFieldCoords z).transition_eq_mul_inverse hu j, Ring.inverse_eq_inv]
    field_simp [hu.ne_zero]

/-- A local frame for the tensor quotient, defined also on the complement of the
global theta section's divisor. On each open both frame coordinates are units. -/
def ratio (a : CoverFrame p N) (b : CoverFrame p M) : CoverFrame p (N.mul M.inv) where
  value z i := a.value z i.1 / b.value z i.2
  nonzero z i hi := div_ne_zero (a.nonzero z i.1 (landsIn_inf.mp hi).1)
    (b.nonzero z i.2 (landsIn_inf.mp hi).2)
  analytic z i hi := (a.analytic z i.1 (landsIn_inf.mp hi).1).div
    (b.analytic z i.2 (landsIn_inf.mp hi).2) (b.nonzero z i.2 (landsIn_inf.mp hi).2)
  transition z i j hi hj := by
    obtain ⟨hiN, hiM⟩ := landsIn_inf.mp hi
    obtain ⟨hjN, hjM⟩ := landsIn_inf.mp hj
    have ha := a.transition z i.1 j.1 hiN hjN
    have hb := b.transition z j.2 i.2 hjM hiM
    change a.value z i.1 / b.value z i.2 *
      (N.transition i.1 j.1 _ (p z) * M.transition j.2 i.2 _ (p z)) = _
    field_simp [b.nonzero z i.2 hiM, b.nonzero z j.2 hjM]
    linear_combination b.value z j.2 * M.transition j.2 i.2 _ (p z) * ha + a.value z j.1 * hb

/-- Pull a frame back along an algebraic endomorphism with a specified linear lift. -/
def pull (a : CoverFrame p N) (b : X ⟶ X) (F : V →L[ℂ] V) (hb : ∀ z, p z ≫ b = p (F z)) :
    CoverFrame p (N.pull b) where
  value z i := a.value (F z) i
  nonzero z i hi := a.nonzero _ i (hb z ▸ landsIn_preimage.mp hi)
  analytic z i hi := (a.analytic _ i (hb z ▸ landsIn_preimage.mp hi)).comp (F.analyticAt z)
  transition z i j hi hj := by
    have ht := a.transition (F z) i j (hb z ▸ landsIn_preimage.mp hi) (hb z ▸ landsIn_preimage.mp hj)
    simpa only [LineBundle.pull_transition, PointFn.pull, hb] using ht

/-- Adjust the holomorphic gauge of theta coordinates to a form with the same
Riemann form and symmetric real part. This leaves their projective point unchanged. -/
theorem changeForm {L : Submodule ℤ V} {B B' : LatticeForm L} {χ : V → ℂ} {θ : V → ι → ℂ}
    (T : HasThetaCoords L p N B χ θ) (hsym : ∀ x y, (B' x y).re = (B' y x).re)
    (hE : B.riemannForm = B'.riemannForm) :
    HasThetaCoords L p N B' χ (fun z ↦ exp ((B' z z - B z z) / 2) • θ z) := by
  let h : IsAppellHumbert B' χ := ⟨hsym, T.isAppellHumbert.norm_eq_one,
    fun l hl m hm ↦ hE ▸ T.isAppellHumbert.semicharacter l hl m hm⟩
  exact ⟨T.isLinearSystem, h, fun i ↦
    T.isAppellHumbert.exp_mul_mem_thetaSpace h hE (fun _ _ ↦ rfl) (T.mem_thetaSpace i),
    fun z ↦ (T.hasFieldCoords z).smul (exp_ne_zero _).isUnit⟩

/-- Transfer the cover frame across an algebraic line bundle isomorphism. The
coordinate used from the source cover depends only on the point of the scheme.
Consequently this operation preserves its multiplier under every period. -/
theorem exists_of_comparison (a : CoverFrame p N) {w : ι × κ → PointFn X} (hw : (N.mul M.inv).IsFrame w)
    (hp : ∀ z, HolomorphicAt p z) {Γ : Type} (l : Γ → V) (m : Γ → V → ℂ)
    (per : ∀ γ z, p (z + l γ) = p z)
    (ha : ∀ γ z i, LandsIn (p z) (N.opens i) →
      a.value (z + l γ) i = m γ z * a.value z i) :
    ∃ b : CoverFrame p M, (∀ γ z j, LandsIn (p z) (M.opens j) →
      b.value (z + l γ) j = m γ z * b.value z j) ∧
      ∀ z i j, LandsIn (p z) (N.opens i) → LandsIn (p z) (M.opens j) →
        b.value z j = a.value z i * w (i,j) (.of ℂ) (p z) := by
  classical
  choose J hJ using fun t : Spec (CommRingCat.of ℂ) ⟶ X ↦ N.exists_landsIn t
  let f z j := a.value z (J (p z)) * w (J (p z), j) _ (p z)
  have eqn z i j (hi : LandsIn (p z) (N.opens i)) (hj : LandsIn (p z) (M.opens j)) :
      f z j = a.value z i * w (i, j) _ (p z) := by
    have ht := hw.1.2 (J (p z), j) (i, j) _ (p z)
      (landsIn_inf.mpr ⟨hJ _, hj⟩) (landsIn_inf.mpr ⟨hi, hj⟩)
    change w (J (p z),j) _ (p z) = (N.transition (J (p z)) i _ (p z) * M.transition j j _ (p z)) * w (i,j) _ (p z) at ht
    rw [M.transition_self j _ _ hj, mul_one] at ht
    simp only [f, ht, ← mul_assoc, a.transition z _ i (hJ _) hi]
  refine ⟨⟨f, ?_, ?_, ?_⟩, ?_, eqn⟩
  · intro z j hj
    exact mul_ne_zero (a.nonzero z _ (hJ _)) (hw.2 _ _ _ (landsIn_inf.mpr ⟨hJ _, hj⟩)).ne_zero
  · intro z j hj
    let i := J (p z)
    have hz := hp z (hw.1.1 (i,j)) (landsIn_inf.mpr ⟨hJ _, hj⟩)
    apply ((a.analytic z i (hJ _)).mul hz.2).congr
    filter_upwards [hz.1] with v hv
    exact (eqn v i j (landsIn_inf.mp hv).1 (landsIn_inf.mp hv).2).symm
  · intro z j k hj hk
    let i := J (p z)
    have ht := hw.1.2 (i,k) (i,j) _ (p z) (landsIn_inf.mpr ⟨hJ _, hk⟩) (landsIn_inf.mpr ⟨hJ _, hj⟩)
    change w (i,k) _ (p z) = (N.transition i i _ (p z) * M.transition j k _ (p z)) * w (i,j) _ (p z) at ht
    rw [N.transition_self i _ _ (hJ _), one_mul] at ht
    change a.value z i * w (i,j) _ (p z) * _ = a.value z i * w (i,k) _ (p z)
    rw [ht]
    ring
  · intro γ z j _
    change a.value (z + l γ) (J (p (z + l γ))) * w _ _ (p (z + l γ)) = _
    simp only [per, ha γ z _ (hJ _), f, mul_assoc]

/-- Transport automorphy across an isomorphism of lines. -/
theorem exists_of_isomorphic (a : CoverFrame p N) (h : N.IsIsomorphic M)
    (hp : ∀ z, HolomorphicAt p z) {Γ : Type} (l : Γ → V) (m : Γ → V → ℂ)
    (per : ∀ γ z, p (z + l γ) = p z)
    (ha : ∀ γ z i, LandsIn (p z) (N.opens i) →
      a.value (z + l γ) i = m γ z * a.value z i) :
    ∃ b : CoverFrame p M, ∀ γ z j, LandsIn (p z) (M.opens j) →
      b.value (z + l γ) j = m γ z * b.value z j := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨b, shift, _⟩ := a.exists_of_comparison hw hp l m per ha
  exact ⟨b, shift⟩

/-- Read a frame of the complex pullback on the same algebraic charts downstairs. -/
def ofProjection {Y : Scheme} (π : X ⟶ Y) {L : LineBundle Y ι} (a : CoverFrame p (L.pull π))
    {q : V → (Spec (CommRingCat.of ℂ) ⟶ Y)} (hq : ∀ z, p z ≫ π = q z) : CoverFrame q L where
  value := a.value
  nonzero z i hi := a.nonzero z i (landsIn_preimage.mpr (hq z ▸ hi))
  analytic z i hi := a.analytic z i (landsIn_preimage.mpr (hq z ▸ hi))
  transition z i j hi hj := by
    simpa only [LineBundle.pull_transition, PointFn.pull, hq] using
      a.transition z i j (landsIn_preimage.mpr (hq z ▸ hi)) (landsIn_preimage.mpr (hq z ▸ hj))

end CoverFrame
end Frame

section Rigidification

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}
  {D : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
local notation "W" => InfinitePlace E × Unit → ℂ

/-- The rigidification divides out a single constant on every chart of the complex
fibre. No evaluation of the theta section at zero is needed. -/
def CoverFrame.rigidify (e : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ D.group))
    (he : ∀ z, HolomorphicAt (fun w ↦ (e w).left) z)
    (hper : ∀ γ ∈ idealLattice E Unit, e (realImage γ) = 0)
    (a : CoverFrame (fun z ↦ (e z).left) D.line)
    (ha : ∀ γ ∈ idealLattice E Unit, ∀ z i, LandsIn (e z).left (D.line.opens i) →
      a.value (z + realImage γ) i = ahMultiplier γ z * a.value z i) :
    SignedCharts σ D E := by
  let j := ((D.line.pull D.origin).exists_landsIn (complexBase σ)).choose
  have hj := ((D.line.pull D.origin).exists_landsIn (complexBase σ)).choose_spec
  have hzero : (e 0).left = complexBase σ ≫ D.origin := by
    let π : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
    change (e 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ D.group)).left
    rw [map_zero, comp_zero]
  have atZero (i : D.chart) (hi : LandsIn (complexBase σ) ((D.line.pull D.origin).opens i)) :
      LandsIn (e 0).left (D.line.opens i) := hzero ▸ landsIn_preimage.mp hi
  let r i := D.rigidification i _ (complexBase σ)
  let c := a.value 0 j * r j
  have hc : c ≠ 0 := mul_ne_zero (a.nonzero _ j (atZero _ hj)) (D.rigidified.2 j _ _ hj).ne_zero
  refine ⟨e, he, hper, fun z i ↦ a.value z i / c, fun z i hi ↦ div_ne_zero (a.nonzero z i hi) hc,
    fun z i hi ↦ (a.analytic z i hi).div_const, ?_, ?_, ?_⟩
  · intro z i k hi hk
    rw [div_mul_eq_mul_div, a.transition _ _ _ hi hk]
  · intro γ hγ z i hi
    rw [ha γ hγ z i hi, mul_div_assoc]
  · intro i hi
    have ht := a.transition 0 j i (atZero j hj) (atZero i hi)
    rw [hzero] at ht
    have hr := D.rigidified.1.2 j i _ _ hj hi
    change r j = D.line.transition j i _ (complexBase σ ≫ D.origin) * r i at hr
    change a.value 0 i / c * r i = 1
    rw [div_mul_eq_mul_div, ← ht, mul_assoc, ← hr]
    exact div_self hc

end Rigidification

section Line

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {base : Scheme} {s : Spec (CommRingCat.of ℂ) ⟶ base} {A : Over base} [AddObj A]
  {ι κ : Type} {N : LineBundle A.left ι} {M : LineBundle A.left κ}

local notation "W" => InfinitePlace E × Unit → ℂ
local notation "Λ" => realLattice E Unit
local notation "H" => fockForm (InfinitePlace E × Unit)
local notation "β" => cmActionFock E Unit (traceOneStarInt E)

/-- The integral line on the same group with trace-one characteristic. Over a field its
class is the normalized graph class, as proved in `traceLine_picClass`. -/
def traceLine (D : LineBundle A.left ι) (b : A ⟶ A) : LineBundle A.left ((ι × ι) × ι) :=
  (((D.pull (𝟙 A + b).left).mul D.inv).mul (D.pull b.left).inv)

/-- Over the complex field the constant zero pullback is trivial, so the class
is exactly the normalized graph of the polarization. -/
theorem traceLine_picClass {Y : Over (Spec (CommRingCat.of ℂ))} [AddObj Y]
    (D : LineBundle Y.left ι) (b : Y ⟶ Y) :
    (traceLine D b).picClass = D.picClass.pairing b (𝟙 Y) := by
  rw [Pic.pairing, Variety.atPoint_zero, add_zero, add_comm b]
  change D.picClass.atPoint (𝟙 Y + b) + -D.picClass + -D.picClass.atPoint b = _
  simp [Pic.atPoint, sub_eq_add_neg, add_comm, add_left_comm]

variable (e : (InfinitePlace E × Unit → ℂ) →+ (Over.mk s ⟶ A)) (b : A ⟶ A)
  (hb : ∀ z, e (cmActionFock E Unit (traceOneStarInt E) z) = e z ≫ b)

include hb in
private theorem lift_plus (z : W) : (e z).left ≫ (𝟙 A + b).left = (e (z + β z)).left := by
  rw [← Over.comp_left, comp_add, Category.comp_id, ← hb, map_add]

/-- The trace-one pullback of a presentation. Its chart covers all points where
the three algebraic local frames are defined, including zeros of a section. -/
def traceFrame {D : LineBundle A.left ι} (a : CoverFrame (fun z ↦ (e z).left) D) :
    CoverFrame (fun z ↦ (e z).left) (traceLine D b) :=
  ((a.pull _ (ContinuousLinearMap.id ℂ W + β) (lift_plus e b hb)).ratio a).ratio
    (a.pull b.left β fun z ↦ congrArg CommaMorphism.left (hb z).symm)

omit [WeilData E] in
private theorem factor_div_form (B : RealComplexForm W) (χ ψ : W → ℂ) (l z : W) :
    factor (H + B) χ l z / factor B ψ l z = factor H (χ / ψ) l z := by
  simp [factor, add_div, exp_add, field]

/-- Starting with two projective presentations whose difference induces the Fock
polarization, the ratio of local coordinates gives an unsigned frame with that exact
Hermitian form. Neither initial characteristic is prescribed. -/
private theorem exists_polarization_frame
    {B C : LatticeForm Λ} {χ ψ : W → ℂ} {θ : W → ι → ℂ} {η : W → κ → ℂ}
    (T : HasThetaCoords Λ (fun z ↦ (e z).left) N B χ θ)
    (U : HasThetaCoords Λ (fun z ↦ (e z).left) M C ψ η)
    (hpol : B.riemannForm = RealComplexForm.riemannForm (H + C)) :
    ∃ a : CoverFrame (fun z ↦ (e z).left) (N.mul M.inv), IsAppellHumbert (L := Λ) H (χ / ψ) ∧
      ∀ l ∈ Λ, ∀ (z : W) (i : ι × κ), a.value (z + l) i = factor H (χ / ψ) l z * a.value z i := by
  let T' := CoverFrame.changeForm T (B' := H + C) (fun x y ↦ by
    exact congrArg₂ (· + ·) (re_fockForm_comm x y) (U.isAppellHumbert.re_symm x y)) hpol
  have hd := T'.isAppellHumbert.add U.isAppellHumbert.neg
  have ha : IsAppellHumbert (L := Λ) H (χ / ψ) := by
    simpa [div_eq_mul_inv] using hd
  refine ⟨(CoverFrame.ofThetaCoords T').ratio (CoverFrame.ofThetaCoords U), ha, ?_⟩
  intro l hl z i
  let θ' := fun (z : W) ↦ exp (((H + C) z z - B z z) / 2) • θ z
  change θ' (z + l) i.1 / η (z + l) i.2 = _ * (θ' z i.1 / η z i.2)
  have ht : θ' (z + l) i.1 = factor (H + C) χ l z * θ' z i.1 :=
    (T'.mem_thetaSpace i.1).2 l hl z
  have hu : η (z + l) i.2 = factor C ψ l z * η z i.2 := (U.mem_thetaSpace i.2).2 l hl z
  rw [ht, hu]
  rw [mul_div_mul_comm, factor_div_form C χ ψ l z]

include hb in
/-- Under the CM lift, the algebraic trace-one pullback frame has the signed Weil
automorphy factor on the physical lattice, independently of all characteristics of
the original projective charts. -/
theorem exists_traceFrame
    {B C : LatticeForm Λ} {χ ψ : W → ℂ} {θ : W → ι → ℂ} {η : W → κ → ℂ}
    (T : HasThetaCoords Λ (fun z ↦ (e z).left) N B χ θ)
    (U : HasThetaCoords Λ (fun z ↦ (e z).left) M C ψ η)
    (hpol : B.riemannForm = RealComplexForm.riemannForm (H + C)) :
    ∃ a : CoverFrame (fun z ↦ (e z).left) (traceLine (N.mul M.inv) b),
      ∀ γ ∈ idealLattice E Unit, ∀ (z : W) i,
      a.value (z + realImage γ) i = ahMultiplier γ z * a.value z i := by
  obtain ⟨a, ha, h⟩ := exists_polarization_frame e T U hpol
  refine ⟨traceFrame e b hb a, ?_⟩
  intro γ hγ z i
  let l := realImage γ
  have hl : l ∈ Λ := mem_realLattice.mpr ⟨γ, hγ, rfl⟩
  have hβ := (isHermitianAction_realLattice E Unit).map_mem (traceOneStarInt E) l hl
  have hadd : z + l + β (z + l) = (z + β z) + (l + β l) := by rw [map_add]; abel
  change a.value (z + l + β (z + l)) i.1.1 / a.value (z + l) i.1.2 / a.value (β (z + l)) i.2 =
    ahMultiplier γ z * (a.value (z + β z) i.1.1 / a.value z i.1.2 / a.value (β z) i.2)
  rw [hadd, map_add, h _ (add_mem hl hβ), h l hl, h (β l) hβ, ← traceOne_factor E ha γ hγ z]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Line

section Projective

variable {V : Type} [FinComplexSpace V] {Y : Over (Spec (CommRingCat.of ℂ))} [AddObj Y]
  {ι : Type} [Finite ι] {N : LineBundle Y.left ι}

/-- The alternating form of a complex projective presentation along the chosen
uniformisation. It depends only on the Picard class, by `projectiveForm_eq`. -/
def projectiveForm (u : Uniformisation Y V) (emb : N.IsProjEmbedding Y.hom)
    (par : N.picClass.ParallelogramLaw) : LinearMap.BilinForm ℝ V :=
  (u.appell_humbert emb par).choose.riemannForm

/-- Every presentation of an isomorphic line gives the same alternating form.
This includes the Appell–Humbert choice used in `projectiveForm`. -/
theorem projectiveForm_eq (u : Uniformisation Y V) (emb : N.IsProjEmbedding Y.hom)
    (par : N.picClass.ParallelogramLaw) {κ : Type} {M : LineBundle Y.left κ}
    {B : LatticeForm u.lattice} {χ : V → ℂ} {θ : V → κ → ℂ}
    (t : HasThetaCoords u.lattice (atGeneric u.expMap) M B χ θ)
    (h : N.picClass = M.picClass) : projectiveForm u emb par = B.riemannForm := by
  obtain ⟨χ', θ', t', -⟩ := (u.appell_humbert emb par).choose_spec
  exact (t'.riemannForm_eq_of_isFrame t (LineBundle.picClass_eq_iff.mp h).choose_spec
    u.holomorphicAt u.atGeneric_add_of_mem).1

end Projective

section Pairing

open New.Variety FourierTransform

variable {V : Type} [FinComplexSpace V] {Y : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Y]
    {ι κ : Type} {N : LineBundle Y.left ι} {M : LineBundle Y.left κ}

/-- The algebraic commutator on the projective coordinates of a tensor power.
It refers only to translations by the two given points of the abelian variety. -/
def HasPowerCommutator (N : LineBundle Y.left ι) (n : ℕ) (x y : ComplexPoint Y) (c : ℂ) : Prop :=
  ∀ (F G : Module.End ℂ ((N.pow n).H0 ℂ)), IsTranslationLift (N.pow n) x F →
    IsTranslationLift (N.pow n) y G → ∀ (h : (N.pow n).IsLinearSystem) (i : Fin n → ι),
      F (G (coordSection h i)) = c • G (F (coordSection h i))

private theorem exists_lift_torsion (pn : N.picClass.ParallelogramLaw) {n : ℕ}
    {x : ComplexPoint Y} (hx : n • x = 0) :
    ∃ F : Module.End ℂ ((N.pow n).H0 ℂ), IsTranslationLift (N.pow n) x F := by
  apply exists_isTranslationLift_iff.mpr
  rw [LineBundle.picClass_pow, pn.nsmul_pairing_eq_pairing_nsmul, ← comp_nsmul, hx, comp_zero]
  simp [Pic.pairing]

private theorem nsmul_div_period (u : Uniformisation Y V) {n : ℕ} (hn : 0 < n) {x : V}
    (hx : x ∈ u.lattice) : n • u.expMap ((n : ℝ)⁻¹ • x) = 0 := by
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simpa [Nat.cast_ne_zero.mpr hn.ne'] using (u.eq_zero_iff x).mp hx

/-- At the marked division points the algebraic commutator is exactly the
Fourier character of the marked Riemann form divided by the level. -/
theorem hasPowerCommutator_iff_of_thetaCoords (u : Uniformisation Y V)
    {B : LatticeForm u.lattice} {χ : V → ℂ} {θ : V → ι → ℂ}
    (t : HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ) (pn : N.picClass.ParallelogramLaw) {n : ℕ} (hn : 0 < n)
    {x y : V} (hx : x ∈ u.lattice) (hy : y ∈ u.lattice) (c : ℂ) :
    HasPowerCommutator N n (u.expMap ((n : ℝ)⁻¹ • x)) (u.expMap ((n : ℝ)⁻¹ • y)) c ↔
      c = (Real.fourierChar (B.riemannForm x y / n) : ℂ) := by
  have phase : (n • B).riemannPhase ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y) =
      (Real.fourierChar (B.riemannForm x y / n) : ℂ) := by
    unfold RealComplexForm.riemannPhase
    congr 2
    simp [LinearMap.smul_apply, nsmul_eq_mul, field, Nat.cast_ne_zero.mpr hn.ne']
  constructor
  · intro h
    obtain ⟨F, hF⟩ := exists_lift_torsion pn (nsmul_div_period u hn hx)
    obtain ⟨G, hG⟩ := exists_lift_torsion pn (nsmul_div_period u hn hy)
    exact (show c = _ from (lift_commutator_iff_weil_pairing u t hF hG).mp (h F G hF hG)).trans phase
  · intro h F G hF hG
    exact (lift_commutator_iff_weil_pairing u t hF hG).mpr (h.trans phase.symm)

/-- At the marked division points the algebraic commutator is exactly the
Fourier character of the marked Riemann form divided by the level. -/
theorem hasPowerCommutator_iff [Finite ι] (u : Uniformisation Y V)
    (en : N.IsProjEmbedding Y.hom) (pn : N.picClass.ParallelogramLaw) {n : ℕ} (hn : 0 < n)
    {x y : V} (hx : x ∈ u.lattice) (hy : y ∈ u.lattice) (c : ℂ) :
    HasPowerCommutator N n (u.expMap ((n : ℝ)⁻¹ • x)) (u.expMap ((n : ℝ)⁻¹ • y)) c ↔
      c = (Real.fourierChar (projectiveForm u en pn x y / n) : ℂ) := by
  obtain ⟨χ, θ, t, _⟩ := (u.appell_humbert en pn).choose_spec
  exact hasPowerCommutator_iff_of_thetaCoords u t pn hn hx hy c

/-- An unbounded set of integral quotients detects zero. -/
theorem eq_zero_of_unbounded_integral_quotients (a : ℝ)
    (h : ∀ k : ℕ, ∃ n : ℕ, k < n ∧ Real.fourierChar (a / n) = 1) : a = 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt |a|
  obtain ⟨n, hn, hphase⟩ := h k
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hn
  obtain ⟨j, hj⟩ := fourierChar_eq_one_iff.mp hphase
  have small : |(j : ℝ)| < 1 := by
    rw [← hj, abs_div, abs_of_pos hn', div_lt_one hn']
    exact hk.trans (by exact_mod_cast hn)
  have hj0 : j = 0 := by
    have habs : |j| < 1 := by exact_mod_cast small
    rw [abs_lt] at habs
    omega
  simpa [hj0, hn'.ne', div_eq_zero_iff] using hj

/-- The commutator quotient on any unbounded set of division levels detects the
full alternating form of the tensor quotient. The levels may depend on each
pair of periods. In particular the powers of a single prime suffice. -/
theorem projectiveForm_eq_of_torsion [Finite ι] [Finite κ] (u : Uniformisation Y V)
    (en : N.IsProjEmbedding Y.hom) (pn : N.picClass.ParallelogramLaw)
    (em : M.IsProjEmbedding Y.hom) (pm : M.picClass.ParallelogramLaw)
    (R : LinearMap.BilinForm ℝ V)
    (marked : ∀ x ∈ u.lattice, ∀ y ∈ u.lattice, ∀ k : ℕ, ∃ n : ℕ, k < n ∧
      ∃ c : ℂ, let a := u.expMap ((n : ℝ)⁻¹ • x); let b := u.expMap ((n : ℝ)⁻¹ • y)
               HasPowerCommutator M n a b c ∧
               HasPowerCommutator N n a b ((Real.fourierChar (R x y / n) : ℂ) * c)) :
    projectiveForm u en pn = R + projectiveForm u em pm := by
  apply LinearMap.ext_on (IsZLattice.span_top (L := u.lattice))
  intro x hx
  apply LinearMap.ext_on (IsZLattice.span_top (L := u.lattice))
  intro y hy
  change projectiveForm u en pn x y = R x y + projectiveForm u em pm x y
  apply sub_eq_zero.mp
  apply eq_zero_of_unbounded_integral_quotients
  intro k
  obtain ⟨n, hn, c, hm, hN⟩ := marked x hx y hy k
  have hn' := (Nat.zero_le k).trans_lt hn
  have hc := (hasPowerCommutator_iff u em pm hn' hx hy c).mp hm
  have hphase := (hasPowerCommutator_iff u en pn hn' hx hy _).mp hN
  refine ⟨n, hn, ?_⟩
  rw [hc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul] at hphase
  rw [sub_div, add_div, AddChar.map_sub_eq_div, div_eq_one]
  exact (Circle.ext hphase).symm

end Pairing

section Marked

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}
  {D : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
local notation "W" => InfinitePlace E × Unit → ℂ
local notation "Λ" => realLattice E Unit
local notation "H" => fockForm (InfinitePlace E × Unit)
local notation "Y" => Functor.obj (Over.pullback (complexBase σ)) D.group
local notation "π" => Limits.pullback.fst D.group.hom (complexBase σ)

/-- The signed charts on the *given* integral line. Only the two unsigned
projective systems on the complex fibre must embed. Their difference induces the
marked polarization and its trace-one graph represents the complex pullback of
the given line. The charts require no algebraic section and also apply at its zeros. -/
theorem exists_signedCharts_of_projectiveGraph
    (u : Uniformisation Y W) (lat : u.lattice = Λ) (b : Y ⟶ Y)
    (hb : ∀ z, u.expMap (cmActionFock E Unit (traceOneStarInt E) z) = u.expMap z ≫ b)
    {ι κ : Type} [Finite ι] [Finite κ] {N : LineBundle (Y).left ι} {M : LineBundle (Y).left κ}
    (en : N.IsProjEmbedding (Y).hom) (pn : N.picClass.ParallelogramLaw)
    (em : M.IsProjEmbedding (Y).hom) (pm : M.picClass.ParallelogramLaw)
    (hpol : projectiveForm u en pn = RealComplexForm.riemannForm H + projectiveForm u em pm)
    (hclass : (traceLine (N.mul M.inv) b).picClass = (D.line.pull π).picClass) :
    ∃ chart : SignedCharts σ D E, chart.expMap = markedExpMap (M := D) u := by
  let B := (u.appell_humbert en pn).choose
  let C := (u.appell_humbert em pm).choose
  obtain ⟨χ, θ, t, -⟩ := (u.appell_humbert en pn).choose_spec
  obtain ⟨ψ, η, v, -⟩ := (u.appell_humbert em pm).choose_spec
  have t' : HasThetaCoords Λ (atGeneric u.expMap) N B χ θ := lat ▸ t
  have v' : HasThetaCoords Λ (atGeneric u.expMap) M C ψ η := lat ▸ v
  have hBC : B.riemannForm = RealComplexForm.riemannForm (H + C) := by
    rw [map_add]
    exact hpol
  obtain ⟨a, ha⟩ := exists_traceFrame u.expMap b hb t' v' hBC
  let Γ := idealLattice E Unit
  have per (γ : Γ) (z : W) : atGeneric u.expMap (z + realImage γ.val) = atGeneric u.expMap z :=
    u.atGeneric_add_of_mem _ (lat ▸ mem_realLattice.mpr ⟨_, γ.property, rfl⟩) z
  let c := a.exists_of_isomorphic (LineBundle.picClass_eq_iff.mp hclass) u.holomorphicAt
    (fun γ : Γ ↦ realImage γ.val) (fun γ ↦ ahMultiplier γ.val) per (fun γ z i _ ↦ ha _ γ.property z i)
  let base := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase σ) (A := D.group)
  have proj (z : W) : atGeneric u.expMap z ≫ π = (markedExpMap (M := D) u z).left :=
    (complexPointEquiv_left base (u.expMap z)).symm
  have spec := markedExpMapOfBaseChange_spec (M := D) base u
  refine ⟨CoverFrame.rigidify (markedExpMap u) spec.1
    (fun γ hγ ↦ (spec.2.1 _).mpr (lat ▸ mem_realLattice.mpr ⟨_, hγ, rfl⟩))
    (c.choose.ofProjection π proj) (fun γ hγ z j hj ↦
      c.choose_spec ⟨γ, hγ⟩ z j (landsIn_preimage.mpr (proj z ▸ hj))), rfl⟩

variable (σ D E) in
/-- Geometric input to the trace-one construction on a marked complex fibre.
The two embeddings represent the *inducing* polarization. They may have different
index sets. The integral line is specified by its graph class on this fibre. -/
structure ProjectivePolarizationGraph where
  uniformization : Uniformisation Y W
  periods : uniformization.lattice = Λ
  endomorphism : Y ⟶ Y
  equivariant : ∀ z, uniformization.expMap (cmActionFock E Unit (traceOneStarInt E) z) =
    uniformization.expMap z ≫ endomorphism
  upperIndex : Type
  lowerIndex : Type
  [finiteUpper : Finite upperIndex]
  [finiteLower : Finite lowerIndex]
  upper : LineBundle (Y).left upperIndex
  lower : LineBundle (Y).left lowerIndex
  upperEmbedding : upper.IsProjEmbedding (Y).hom
  lowerEmbedding : lower.IsProjEmbedding (Y).hom
  upperPar : upper.picClass.ParallelogramLaw
  lowerPar : lower.picClass.ParallelogramLaw
  polarization : projectiveForm uniformization upperEmbedding upperPar =
    RealComplexForm.riemannForm H + projectiveForm uniformization lowerEmbedding lowerPar
  graphClass : (D.line.pull π).picClass = (upper.mul lower.inv).picClass.pairing endomorphism (𝟙 Y)

attribute [instance] ProjectivePolarizationGraph.finiteUpper ProjectivePolarizationGraph.finiteLower

/-- Team C's geometric fibre chart, retaining the specified exponential for both
the central fibre and the conjugate fibres of the vacuum metric. -/
def ProjectivePolarizationGraph.fibreChart (G : ProjectivePolarizationGraph (E := E) (σ := σ) (D := D)) :
    GeometricFibreChart σ D E :=
  let t := exists_signedCharts_of_projectiveGraph G.uniformization G.periods G.endomorphism
    G.equivariant G.upperEmbedding G.upperPar G.lowerEmbedding G.lowerPar G.polarization
    ((traceLine_picClass _ _).trans G.graphClass.symm)
  ⟨G.uniformization, G.periods, t.choose, t.choose_spec⟩

/-- Two integral sections with the same analytic function on a surjective
signed uniformisation coincide. This tests nonvanishing even for a section
whose divisor contains the origin. -/
theorem sectionFunction_injective [NumberField K] (C : UniformizingChart σ D E) :
    Function.Injective (fun S : D.line.H0 (𝓞 K) ↦ C.sectionFunction S.val) := by
  let f := σ.comp (algebraMap (𝓞 K) K)
  have hinj : Function.Injective f := σ.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have : IsDominant (complexBase σ) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr (by
      rw [(RingHom.injective_iff_ker_eq_bot f).mp hinj]
      exact bot_le)⟩
  have base : IsDenseFamily (fun _ : Spec (CommRingCat.of ℂ) ↦ complexBase σ) := by
    convert (complexBase σ).denseRange
    exact congrArg _ (by subsingleton)
  have sep : IsSeparatingFamily (fun z ↦ (C.expMap z).left) := by
    refine ⟨GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian D.group.hom,
      base.of_fibres D.group.hom ?_⟩
    intro _ p hp
    obtain ⟨z, hz⟩ := C.surjective (Over.homMk p hp)
    exact ⟨z, congrArg CommaMorphism.left hz⟩
  intro S T eqn
  apply Variety.H0_ext
  intro i hs ht
  apply sep.pointFn_ext hs ht
  intro z hz
  apply mul_left_cancel₀ (C.nonzero z i hz)
  exact (C.sectionFunction_eq S.property.1 hz).symm.trans
    ((congrFun eqn z).trans (C.sectionFunction_eq T.property.1 hz))

/-- On the marked graph line each nonzero integral section has one nonzero
vacuum scalar. Applies in particular to the generator of the principal model. -/
theorem ProjectivePolarizationGraph.existsUnique_vacuumScalar [NumberField K]
    (G : ProjectivePolarizationGraph (E := E) (σ := σ) (D := D)) (S : D.line.H0 (𝓞 K)) (hS : S ≠ 0) :
    ∃! c : ℂ, c ≠ 0 ∧ c • entireTheta (stdSpace E Unit).vacElem = G.fibreChart.chart.sectionFunction S.val := by
  apply ERH.VacuumDescent.existsUnique_vacuumScalar_of_isThetaFunction _ (G.fibreChart.chart.isThetaFunction S.property.1)
  intro hzero
  apply hS
  apply sectionFunction_injective G.fibreChart.toUniformizingChart
  refine hzero.trans ?_
  funext z
  exact (mul_zero _).symm

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}

/-- The signed-divisor argument of the principal geometric vacuum caller, on
the prescribed uniformisation, proved for the basis section of the integral model. -/
theorem principal_signedDivisor [NumberField K] (A : PrincipalThetaModel K)
    (par : A.line.picClass.ParallelogramLaw)
    (G : ProjectivePolarizationGraph (E := P.E n) (σ := σ) (D := A.model par)) :
    HasSignedThetaDivisor (P := P) (n := n) (M := A.model par)
      (markedExpMap (M := A.model par) G.uniformization) A.section := by
  have he : G.fibreChart.chart.expMap = markedExpMap (M := A.model par) G.uniformization := G.fibreChart.exp_eq
  apply (congrArg (fun e ↦ HasSignedThetaDivisor (P := P) (n := n) (M := A.model par) e A.section) he).mp
  apply G.fibreChart.chart.hasSignedThetaDivisor A.isSection
  obtain ⟨c, ⟨hc, eqn⟩, _⟩ := G.existsUnique_vacuumScalar (A.basis ()) (A.basis.ne_zero ())
  exact eqn ▸ smul_ne_zero hc (stdSpace (P.E n) Unit).entireTheta_vacElem_ne_zero

end Marked

section Vacuum

open scoped nonZeroDivisors

/-- The principal integral vacuum on the specified trace-one graphs at all
stages. The graph constructs the signed bases and their exact automorphy, the
cube supplies the parallelogram law, and the integral generator supplies the
degree-one reduction used by the reduced theta structure. -/
theorem hasIntegralVacuum_of_principalProjectiveGraphs {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, NumberField (L n)] (ι : ∀ n, L n →ₐ[ℚ] ℂ)
    (A : ∀ n, PrincipalThetaModel (L n))
    (cube : ∀ n, New.TheoremOfTheCube (Spec (CommRingCat.of (𝓞 (L n)))))
    (G : ∀ n, ProjectivePolarizationGraph (σ := (ι n).toRingHom) (E := P.E n)
      (D := (A n).model ((cube n).parallelogramLaw_of_isIsomorphic_pull_neg (A n).line (A n).symmetric)))
    (theta : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty (((G n).fibreChart.chart.torsionCharts (A n).isSection).ReducedThetaStructure q
        (if q = 2 then 3 else 2)))
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0) (H : P.BottomCMType → SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (height : ∀ n, InfinitePlace (L n) → ℝ)
    (keyFormula : ∀ n, (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ((A n).model ((cube n).parallelogramLaw_of_isIsomorphic_pull_neg (A n).line (A n).symmetric)).NonzeroOnSpecialFibre
        (ι n).toRingHom (A n).section p) →
      (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) / Module.finrank ℚ (L n) ≤
        (H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) (halfIdealModule P n)) / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi))
    (arch : ∀ n (τ : ℂ ≃+* ℂ) (γ : Unit → P.E n),
      ‖τ (ratShift γ ((G n).fibreChart.chart.sectionFunction (A n).section) 0)‖ ≤
        Real.exp (height n (InfinitePlace.mk (τ.toRingHom.comp (ι n).toRingHom)) +
          ((Core.numInfPlaces (P.E n) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) : P.HasIntegralVacuum := by
  let par n := (cube n).parallelogramLaw_of_isIsomorphic_pull_neg (A n).line (A n).symmetric
  let C n := (G n).fibreChart.chart
  have mem (n : ℕ) (l : Unit → P.E n) := mem_idealLattice_unit_iff_mem_halfIdeal (P := P) l
  simp_rw [P.halfIdealDenom_eq_map_bottom_mul_rel] at mem
  exact hasIntegralVacuum_of_halfIdeal_translationLifts P L ι (fun n ↦ (A n).model (par n))
    (fun n ↦ (A n).section) (fun n ↦ (A n).isSection) (fun n ↦ (C n).expMap)
    (fun n ↦ (C n).holomorphic) (fun n l hl ↦ (C n).period l ((mem n l).mpr hl))
    (fun n ↦ (C n).basis) (fun n ↦ (C n).nonzero) (fun n ↦ (C n).analytic)
    (fun n ↦ (C n).transition) (fun n l hl ↦ (C n).automorphy l ((mem n l).mpr hl))
    (fun n ↦ (C n).rigidified) theta par (fun n p _ _ ↦ (A n).reduced_ne_zero _ _ p)
    J hJ H hAvg height keyFormula arch

end Vacuum

end ERH.VacuumDescent.AppellHumbertLine
