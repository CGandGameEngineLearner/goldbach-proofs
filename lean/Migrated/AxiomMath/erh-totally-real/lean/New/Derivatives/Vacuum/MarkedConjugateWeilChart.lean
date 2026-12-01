import Lib.Adelic.Adeles.LocalFactors
import New.Derivatives.Vacuum.MarkedConjugatePeriodIdeal

/-! # The period ideal in the conjugate Weil chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov New.Space
open scoped Classical nonZeroDivisors

namespace ERH.VacuumDescent.CubicalFibreModel

/-- A nonzero fractional ideal is the intersection of a finite idelic
lattice with the diagonal field, with the denominator kept in the idèle. -/
theorem exists_finiteGenerator_of_fractionalIdeal {E : Type} [Field E] [NumberField E]
    (J : FractionalIdeal (𝓞 E)⁰ E) (hJ : J ≠ 0) :
    ∃ α : (𝔸f E)ˣ, ∀ a : E, a ∈ J ↔ α.inv * algebraMap E (𝔸f E) a ∈ Ô E := by
  obtain ⟨d,I,hd,rfl⟩ := J.exists_eq_spanSingleton_mul
  have hI : I ≠ ⊥ := by rintro rfl; simp at hJ
  obtain ⟨ρ,hr,_,t,⟨ht,_,reduce⟩,_,_⟩ := exists_reduction_and_idele_generator hI
  have ideal (x : E) : x ∈ (I : FractionalIdeal (𝓞 E)⁰ E) ↔ t.inv * algebraMap E (𝔸f E) x ∈ Ô E := by
    have integral (hx : t.inv * algebraMap E (𝔸f E) x ∈ Ô E) : IsIntegral ℤ x := by
      apply algebraMap_mem_Ô.mp
      simpa using (Ô E).mul_mem ht hx
    have read (r : 𝓞 E) : r ∈ I ↔ t.inv * algebraMap E (𝔸f E) (r : E) ∈ Ô E := by
      have h := reduce (algebraMap (𝓞 E) (Ô E) r)
      rw [hr,Ideal.Quotient.eq_zero_iff_mem] at h
      exact h
    rw [FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact (read r).mp hr
    · intro h
      exact ⟨⟨x,integral h⟩,(read _).mpr h,rfl⟩
  let c : Eˣ := Units.mk0 (d : E) (by exact_mod_cast hd)
  let u := c.map (algebraMap E (𝔸f E)).toMonoidHom
  refine ⟨u⁻¹ * t,fun x ↦ ?_⟩
  have rewriteIdeal : x ∈ FractionalIdeal.spanSingleton (𝓞 E)⁰ (d : E)⁻¹ * (I : FractionalIdeal (𝓞 E)⁰ E) ↔
      ↑c * x ∈ (I : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [FractionalIdeal.mem_singleton_mul]
    change (∃ y ∈ _, x = c.inv * y) ↔ _
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro h
      exact ⟨_,h,(c.inv_mul_cancel_left x).symm⟩
  rw [rewriteIdeal,ideal,map_mul]
  change t.inv * (u.val * _) ∈ _ ↔ (t.inv * u.val) * _ ∈ _
  rw [mul_assoc]

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}

local notation "Eₛ" => P.E s
local notation "I" => P.Φ s

/-- The period lattice of a conjugate fibre in the native algebraic coordinates. -/
structure MarkedPrincipalCMStage.Periods (S : MarkedPrincipalCMStage P s TM.K)
    {U : S.principal.group.left.Opens} (w : I → Γ(S.principal.group.left,U)) (η : TM.K →+* ℂ)
    (lift : ℂ ≃+* ℂ := liftToEmbedding TM.K.val.toRingHom η) (tangent : Matrix I I ℂ := 1) where
  onBase : lift.toRingHom.comp TM.K.val.toRingHom = η
  uniformisation : Uniformisation ((Over.pullback (complexBase η)).obj S.principal.group) (I → ℂ)
  vector : I → ℂ
  idele : (𝔸f Eₛ)ˣ
  vector_ne : ∀ i, vector i ≠ 0
  deriv : ∀ x, chartDeriv w η (markedExpMap (M := S.principal.model S.parallelogram) uniformisation) x = tangent.mulVec x
  cm : let M := S.principal.model S.parallelogram
    letI : ModuleObj (𝓞 Eₛ) M.group := S.action
    let σ := lift
    ∀ (a : 𝓞 Eₛ) x, markedExpMap (M := M) uniformisation (fun i ↦ σ (Φ i (a : Eₛ)) * x i) =
      a • markedExpMap uniformisation x
  periods : let σ := lift
    ∀ z, z ∈ uniformisation.lattice ↔ ∃ a : Eₛ, idele.inv * algebraMap Eₛ (𝔸f Eₛ) a ∈ Ô Eₛ ∧
      z = fun i ↦ σ (Φ i a) * vector i

/-- The period vector and finite idèle are constructed on the conjugate fibre
using only native powers and the dual native Lie chart. -/
def MarkedPrincipalCMStage.conjugatePeriods (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : I → Γ(S.principal.group.left,U)}
    {m : 𝓞 Eₛ → Matrix I I (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : I → ℂ, S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (η : TM.K →+* ℂ) : S.Periods (TM := TM) w η := Classical.choice (by
  obtain ⟨u,b,J,hder,cm,hb,h1,lat⟩ := S.exists_conjugatePeriodIdeal powers hw dual η
  have hJ : J ≠ 0 := fun h ↦ one_ne_zero ((FractionalIdeal.mem_zero_iff _).mp (h ▸ h1))
  obtain ⟨α,hα⟩ := exists_finiteGenerator_of_fractionalIdeal J hJ
  exact ⟨⟨liftToEmbedding_comp _ _,u,b,α,hb,by simpa only [Matrix.one_mulVec] using hder,cm,by simpa only [← hα] using lat⟩⟩)

namespace MarkedPrincipalCMStage.Periods

variable {S : MarkedPrincipalCMStage P s TM.K} {U : S.principal.group.left.Opens}
  {w : (P.Φ s) → Γ(S.principal.group.left,U)} {η : TM.K →+* ℂ}
  {lift : ℂ ≃+* ℂ} {tangent : Matrix (P.Φ s) (P.Φ s) ℂ}

local notation "σ₀" => lift
local notation "Eη" => WithPlaceEmbedding (P.E s) (@CMType.toPlaceEmbedding (P.E s) _ (CMType.conjBy lift))
local notation "eη" => placeEquivOfRingEquiv (P.E s) lift

/-- The principal rescaling of the CM ideal and the archimedean factor of
the chosen polarizer convert Fock coordinates to algebraic Lie coordinates. -/
def fockCoordinates (T : S.Periods (TM := TM) w η lift tangent) [WeilData Eη] (c : (P.E s)ˣ) :
    (InfinitePlace Eη × Unit → ℂ) ≃L[ℂ] ((P.Φ s) → ℂ) :=
  let r := (placeEquivOfRingEquiv (P.E s) σ₀).trans (Equiv.prodUnique (P.Φ s) Unit).symm
  let d (i : (P.Φ s)) : ℂˣ := Units.mk0 (T.vector i * σ₀ (Φ i (c : (P.E s))) * (WeilData.scaleIdele Eη : 𝔸 Eη).1 (eη i))
    (mul_ne_zero (mul_ne_zero (T.vector_ne i) ((map_ne_zero _).mpr ((map_ne_zero _).mpr c.ne_zero)))
      (scaleIdele_fst_ne_zero _))
  ((LinearEquiv.funCongrLeft ℂ ℂ r).trans (LinearEquiv.piCongrRight fun i ↦
    LinearEquiv.smulOfUnit (M := ℂ) (d i))).toContinuousLinearEquiv

/-- The multiplier of a marked coordinate includes the archimedean component
of the same Weil scale that defines the finite lattice. -/
def multiplier (T : S.Periods (TM := TM) w η lift tangent) [WeilData Eη] (c : (P.E s)ˣ) (i : P.Φ s) : ℂ :=
  T.vector i * σ₀ (Φ i (c : P.E s)) * (WeilData.scaleIdele Eη : 𝔸 Eη).1 (eη i)

theorem fockCoordinates_apply (T : S.Periods (TM := TM) w η lift tangent) [WeilData Eη] (c : (P.E s)ˣ)
    (z : InfinitePlace Eη × Unit → ℂ) (i : P.Φ s) :
    T.fockCoordinates c z i = T.multiplier c i * z (eη i, ()) := rfl

/-- Rational periods in the Fock lattice are the same physical points after
the principal correction. -/
theorem fockCoordinates_realImage (T : S.Periods (TM := TM) w η lift tangent) [WeilData Eη] (c : (P.E s)ˣ) (γ : Unit → Eη) (i : (P.Φ s)) :
    T.fockCoordinates c (realImage γ) i = σ₀ (Φ i ((c : (P.E s)) * (show (P.E s) from γ ()))) * T.vector i := by
  change (T.vector i * σ₀ (Φ i (c : (P.E s))) * (WeilData.scaleIdele Eη : 𝔸 Eη).1 (eη i)) *
    realImage γ (eη i,()) = _
  erw [realImage_apply (E := Eη) γ (eη i,()), ← CMType.conjBy_Phi σ₀ i (show P.E s from γ ()), map_mul,map_mul]
  have cancel (b u x y : ℂ) (hy : y ≠ 0) : b * u * y * (x / y) = u * x * b := by
    field_simp
  exact cancel _ _ _ _ (scaleIdele_fst_ne_zero (E := Eη) (eη i))

/-- The two fractional ideals agree after multiplication by `c`. Only their
lattices matter here, so local units in the two generators are unrestricted. -/
def MatchesIdeal (T : S.Periods (TM := TM) w η lift tangent) [W : WeilData Eη] (c : (P.E s)ˣ) : Prop :=
  ∀ x : Eη, (show (𝔸f (P.E s))ˣ from W.α).inv * algebraMap (P.E s) _ x ∈ Ô (P.E s) ↔
    T.idele.inv * algebraMap (P.E s) _ ((c : P.E s) * (show P.E s from x)) ∈ Ô (P.E s)

/-- In Fock coordinates the period lattice is precisely the physical Weil lattice. -/
theorem fockLattice (T : S.Periods (TM := TM) w η lift tangent) [W : WeilData Eη] (c : (P.E s)ˣ)
    (matchIdeal : T.MatchesIdeal c) :
    (T.uniformisation.ofLinearEquiv (T.fockCoordinates c)).lattice = realLattice Eη Unit := by
  have mem (γ : Unit → Eη) : γ ∈ idealLattice Eη Unit ↔
      T.idele.inv * algebraMap (P.E s) _ ((c : P.E s) * (show P.E s from γ ())) ∈ Ô (P.E s) := by
    change (∀ i : Unit, (show (𝔸f (P.E s))ˣ from W.α).inv * algebraMap (P.E s) _ (γ i) ∈ Ô (P.E s)) ↔ _
    exact ⟨fun h ↦ (matchIdeal _).mp (h ()), fun h ⟨⟩ ↦ (matchIdeal _).mpr h⟩
  ext z
  rw [Uniformisation.mem_lattice_ofLinearEquiv,T.periods,mem_realLattice]
  constructor
  · rintro ⟨a,ha,eqn⟩
    let γ : Unit → Eη := fun _ ↦ c.inv * a
    have hc : (c : (P.E s)) * (show (P.E s) from γ ()) = a := c.mul_inv_cancel_left a
    refine ⟨γ,(mem γ).mpr (hc ▸ ha), (T.fockCoordinates c).injective ?_⟩
    funext i
    rw [T.fockCoordinates_realImage, hc, eqn]
  · rintro ⟨γ,hγ,rfl⟩
    exact ⟨_,(mem γ).mp hγ,funext (T.fockCoordinates_realImage c γ)⟩

/-- The reindexed physical exponential still intertwines the integral CM action. -/
theorem fockCM (T : S.Periods (TM := TM) w η lift tangent) [W : WeilData Eη] (c : (P.E s)ˣ) :
    let M := S.principal.model S.parallelogram
    letI : ModuleObj (𝓞 Eη) M.group := S.action
    let u := T.uniformisation.ofLinearEquiv (T.fockCoordinates c)
    ∀ (a : 𝓞 Eη) z, markedExpMap (M := M) u (cmActionFock Eη Unit a z) = a • markedExpMap u z := by
  intro M
  let : ModuleObj (𝓞 Eη) M.group := S.action
  intro u a z
  change markedExpMap (M := M) T.uniformisation (T.fockCoordinates c (cmActionFock Eη Unit a z)) = _
  apply Eq.trans _ (T.cm (show 𝓞 (P.E s) from a) (T.fockCoordinates c z))
  apply congrArg
  funext i
  rw [T.fockCoordinates_apply, T.fockCoordinates_apply, cmActionFock_apply]
  erw [← CMType.conjBy_Phi σ₀ i (show P.E s from (a : Eη))]
  exact mul_left_comm _ _ _

/-- The remaining line comparison is on this constructed map and the
existing integral section. The model, CM action and exponential are fixed. -/
structure SignedPresentation (T : S.Periods (TM := TM) w η lift tangent) where
  [weil : WeilData Eη]
  correction : (P.E s)ˣ
  ideal : T.MatchesIdeal correction
  divisor : HasVacuumThetaDivisor (E := Eη) (M := S.principal.model S.parallelogram)
    (markedExpMap (T.uniformisation.ofLinearEquiv (T.fockCoordinates correction))) S.principal.section

/-- The signed presentation gives a chart on the actual conjugate fibre. -/
def SignedPresentation.fibre {T : S.Periods (TM := TM) w η lift tangent} (Q : T.SignedPresentation) :
    letI := Q.weil
    GeometricFibreChart η (S.principal.model S.parallelogram) Eη := by
  let := Q.weil
  let M := S.principal.model S.parallelogram
  let u := T.uniformisation.ofLinearEquiv (T.fockCoordinates Q.correction)
  have lat := T.fockLattice Q.correction Q.ideal
  have h := markedExpMapOfBaseChange_spec (M := M)
    (Variety.isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase η)) u
  exact { uniformization := u, lattice_eq := lat,
          chart := SignedCharts.ofVacuumThetaDivisor h.1
            (fun l hl ↦ (h.2.1 _).mpr (lat ▸ mem_realLattice.mpr ⟨l,hl,rfl⟩))
            S.principal.isSection Q.divisor,
          exp_eq := rfl }

/-- The choice of the signed line leaves the stage's CM action unchanged. -/
theorem SignedPresentation.cm {T : S.Periods (TM := TM) w η lift tangent} (Q : T.SignedPresentation) :
    letI := Q.weil
    letI : ModuleObj (𝓞 Eη) (S.principal.model S.parallelogram).group := S.action
    Q.fibre.IsCMMarked := by
  let := Q.weil
  exact T.fockCM Q.correction

/-- In the chosen algebraic chart the derivative of the conjugate signed
exponential is the explicit diagonal period change of coordinates. -/
theorem SignedPresentation.coordinateDeriv {T : S.Periods (TM := TM) w η lift tangent} (Q : T.SignedPresentation) :
    letI := Q.weil
    ∀ z, Q.fibre.chart.coordinateDeriv w z = tangent.mulVec (T.fockCoordinates Q.correction z) := by
  let := Q.weil
  let M := S.principal.model S.parallelogram
  let A := T.fockCoordinates Q.correction
  intro z
  funext i
  let f (x : P.Φ s → ℂ) := PointFn.ofSection (w i) (of ℂ) (markedExpMap (M := M) T.uniformisation x).left
  change fderiv ℂ (f ∘ A) 0 z = tangent.mulVec (A z) i
  rw [A.comp_right_fderiv, map_zero]
  exact congrFun (T.deriv (A z)) i

variable {ι : TM.K →ₐ[ℚ] ℂ}

/-- The receiver's coefficient-field reading on this same principal fibre. -/
def SignedPresentation.embeddingChart {T : S.Periods (TM := TM) w ι.toRingHom} (Q : T.SignedPresentation) :
    IntrinsicWeil.EmbeddingCMChart TM (S.principal.model S.parallelogram) ι where
  weil := Q.weil
  fibre := Q.fibre

/-- The physical scale at an algebraic mark is the inverse of its Fock-to-Lie multiplier. -/
def SignedPresentation.periodScale {T : S.Periods (TM := TM) w η lift tangent} (Q : T.SignedPresentation)
    (i : P.Φ s) : ℂ :=
  letI := Q.weil
  (T.multiplier Q.correction i)⁻¹

/-- The logarithmic table used by the endpoint is read directly from the
reciprocal period factor on that axis. -/
theorem SignedPresentation.tangentScale {T : S.Periods (TM := TM) w ι.toRingHom} (Q : T.SignedPresentation)
    (i : P.Φ s) :
    Q.embeddingChart.tangentScale w i = Q.periodScale i := by
  let := Q.weil
  let e := placeEquivOfRingEquiv (P.E s) (liftToEmbedding TM.K.val.toRingHom ι.toRingHom)
  change (Q.fibre.chart.coordinateDeriv w (Pi.single (e i, ()) 1) i)⁻¹ = _
  rw [Q.coordinateDeriv, Matrix.one_mulVec, T.fockCoordinates_apply]
  simp [e, SignedPresentation.periodScale]

end MarkedPrincipalCMStage.Periods

end ERH.VacuumDescent.CubicalFibreModel
