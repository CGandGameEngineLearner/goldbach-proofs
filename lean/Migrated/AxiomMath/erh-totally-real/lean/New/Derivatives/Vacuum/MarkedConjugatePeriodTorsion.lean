import New.Derivatives.Vacuum.MarkedConjugateWeilChart

/-! # The Galois action on all divisions of the physical CM period ideal

The torsion of a conjugate fibre is labelled using its actual period ideal.
This labelling precedes the choice of a polarizer or a theta characteristic.
The source and target actions come from the same integral scheme.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space New.Arakelov
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.Periods

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s} {S : MarkedPrincipalCMStage P s TM.K}
  {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left,U)} {η : TM.K →+* ℂ}
  {lift : ℂ ≃+* ℂ} {tangent : Matrix (P.Φ s) (P.Φ s) ℂ}
local notation "Eₛ" => P.E s
local notation "σ₀" => lift

/-- The ordinary scalar adelic frame of the conjugate period ideal. -/
def idealFrame (T : S.Periods (TM := TM) w η lift tangent) : GL Unit (𝔸f Eₛ) :=
  Matrix.GeneralLinearGroup.scalar Unit T.idele

theorem idealCoords (T : S.Periods (TM := TM) w η lift tangent) (y : Unit → Eₛ) (i : Unit) :
    frameCoords T.idealFrame y i = T.idele.inv * algebraMap Eₛ (𝔸f Eₛ) (y i) := by
  cases i
  simp [idealFrame, frameCoords, ← map_inv, Matrix.GeneralLinearGroup.scalar, Matrix.mulVec,
    dotProduct, LinearMap.compLeft]
  rfl

private theorem idealFrame_ker (T : S.Periods (TM := TM) w η lift tangent) (y : Unit → Eₛ) :
    frameTorsionClass T.idealFrame y = 0 ↔ T.idele.inv * algebraMap Eₛ (𝔸f Eₛ) (y ()) ∈ Ô Eₛ := by
  rw [frameTorsionClass_apply, torsionClass_eq_zero]
  simp only [T.idealCoords]
  exact ⟨fun h ↦ h (), fun h ⟨⟩ ↦ h⟩

/-- Rational points of the Lie parameter space read in the conjugate CM type. -/
def periodVector (T : S.Periods (TM := TM) w η lift tangent) : (Unit → Eₛ) →+ (P.Φ s → ℂ) where
  toFun y i := σ₀ (Φ i (y ())) * T.vector i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_mul]

private theorem periodVector_injective (T : S.Periods (TM := TM) w η lift tangent) : Function.Injective T.periodVector := by
  intro x y h
  let i := Classical.arbitrary (P.Φ s)
  have r := mul_right_cancel₀ (T.vector_ne i) (congrFun h i)
  exact funext fun ⟨⟩ ↦ (Φ i).injective (lift.injective r)

/-- Rational classes evaluated on the physical scheme. -/
private def rationalPoint (T : S.Periods (TM := TM) w η lift tangent) :
    letI : ModuleObj (𝓞 Eₛ) (S.principal.model S.parallelogram).group := S.action
    (Unit → Eₛ) →ₗ[𝓞 Eₛ] (Over.mk (complexBase η) ⟶ (S.principal.model S.parallelogram).group) := by
  letI : ModuleObj (𝓞 Eₛ) (S.principal.model S.parallelogram).group := S.action
  let M := S.principal.model S.parallelogram
  let p := (markedExpMap (M := M) T.uniformisation).comp T.periodVector
  refine { __ := p, map_smul' := ?_ }
  intro a x
  change markedExpMap (M := M) T.uniformisation (T.periodVector (a • x)) =
    a • markedExpMap (M := M) T.uniformisation (T.periodVector x)
  refine Eq.trans (congrArg _ ?_) (T.cm a (T.periodVector x))
  funext i
  change σ₀ (Φ i ((a : Eₛ) * x ())) * _ = σ₀ (Φ i (a : Eₛ)) * (σ₀ (Φ i (x ())) * _)
  rw [map_mul,map_mul,mul_assoc]

private theorem rationalPoint_ker (T : S.Periods (TM := TM) w η lift tangent) (x : Unit → Eₛ) :
    T.rationalPoint x = 0 ↔ frameTorsionClass T.idealFrame x = 0 := by
  let M := S.principal.model S.parallelogram
  have ker := (markedExpMapOfBaseChange_spec (M := M)
    (isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase η)) T.uniformisation).2.1
  change markedExpMap (M := M) T.uniformisation (T.periodVector x) = 0 ↔ _
  rw [ker,T.periods,T.idealFrame_ker]
  constructor
  · rintro ⟨a,ha,h⟩
    have e := T.periodVector_injective (show T.periodVector x = T.periodVector (fun _ ↦ a) from h)
    simpa only [congrFun e ()] using ha
  · exact fun h ↦ ⟨_,h,rfl⟩

/-- The marked exponential on the full finite adelic torsion. -/
def idealTorsion (T : S.Periods (TM := TM) w η lift tangent) :
    letI : ModuleObj (𝓞 Eₛ) (S.principal.model S.parallelogram).group := S.action
    AdelicTorsion Eₛ Unit →ₗ[𝓞 Eₛ] (Over.mk (complexBase η) ⟶ (S.principal.model S.parallelogram).group) :=
  letI : ModuleObj (𝓞 Eₛ) (S.principal.model S.parallelogram).group := S.action
  LinearMap.liftOfSurjective frameTorsionClass_surjective
    ⟨T.rationalPoint,fun x hx ↦ (T.rationalPoint_ker x).2 hx⟩

theorem idealTorsion_apply (T : S.Periods (TM := TM) w η lift tangent) (y : Unit → Eₛ) :
    T.idealTorsion (frameTorsionClass T.idealFrame y) =
      markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation
        (fun i ↦ σ₀ (Φ i (y ())) * T.vector i) :=
  by
    let : ModuleObj (𝓞 Eₛ) (S.principal.model S.parallelogram).group := S.action
    exact (LinearMap.equivOfSurjective_apply (f := frameTorsionClass T.idealFrame) (g := T.rationalPoint)
    frameTorsionClass_surjective (fun x hx ↦ (T.rationalPoint_ker x).2 hx) (m := y))

theorem idealTorsion_injective (T : S.Periods (TM := TM) w η lift tangent) : Function.Injective T.idealTorsion := by
  let : ModuleObj (𝓞 Eₛ) (S.principal.model S.parallelogram).group := S.action
  apply (injective_iff_map_eq_zero _).2
  intro t ht
  obtain ⟨x,rfl⟩ := frameTorsionClass_surjective (g := T.idealFrame) t
  exact (T.rationalPoint_ker x).mp ((T.idealTorsion_apply x).symm.trans ht)

theorem mem_idealTorsion_range (T : S.Periods (TM := TM) w η lift tangent) (x : Over.mk (complexBase η) ⟶ (S.principal.model S.parallelogram).group) :
    letI : ModuleObj (𝓞 Eₛ) (S.principal.model S.parallelogram).group := S.action
    x ∈ T.idealTorsion.range ↔ ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  let : ModuleObj (𝓞 Eₛ) (S.principal.model S.parallelogram).group := S.action
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨n,hn,h⟩ := exists_nsmul_adelicTorsion_eq_zero t
    exact ⟨n,hn,by rw [← map_nsmul,h,map_zero]⟩
  · rintro ⟨n,hn,h⟩
    let M := S.principal.model S.parallelogram
    obtain ⟨_,ker,onto⟩ := markedExpMapOfBaseChange_spec (M := S.principal.model S.parallelogram)
      (isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (complexBase η)) T.uniformisation
    obtain ⟨z,rfl⟩ := onto x
    have hz := (ker _).mp ((map_nsmul (markedExpMap (M := M) T.uniformisation) n z).trans h)
    obtain ⟨a,_,ha⟩ := (T.periods _).mp hz
    refine ⟨frameTorsionClass T.idealFrame (fun _ ↦ a / n),?_⟩
    rw [T.idealTorsion_apply]
    apply congrArg
    funext i
    have e : (n : ℂ) * z i = σ₀ (Φ i a) * T.vector i := by simpa using congrFun ha i
    rw [map_div₀,map_natCast,map_div₀,map_natCast,div_mul_eq_mul_div,div_eq_iff (Nat.cast_ne_zero.mpr hn)]
    exact e.symm.trans (mul_comm _ _)

/-- On the specified integral stage the same automorphism acts on all
adelic division labels by a unique unit in the coordinate of the actual
conjugate period ideal. No signed presentation of the target occurs. -/
theorem existsUnique_conjugateIdealTorsionUnit (τ : ℂ ≃+* ℂ)
    (T : S.Periods (TM := TM) w (τ.toRingHom.comp TM.K.val.toRingHom) lift tangent) :
    ∃! a : (Ô (P.E s))ˣ, ∀ x : Unit → 𝔸f (P.E s),
      specMap τ.toRingHom ≫ (markedTorsionPoint (M := S.principal.model S.parallelogram) S.uniformisation S.lattice (torsionClass x)).left =
        (T.idealTorsion (torsionClass (a.val.val • x))).left := by
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  exact existsUnique_unit_of_conjugateTorsionLabelling τ S.geometricChart S.cm_marked
    T.idealTorsion T.idealTorsion_injective T.mem_idealTorsion_range

/-- Changing the finite generator by a local integral unit preserves the
period ideal and its archimedean vector. -/
def reframe (T : S.Periods (TM := TM) w η lift tangent) (b : (Ô Eₛ)ˣ) : S.Periods w η lift tangent :=
  let u := b.map (Ô Eₛ).subtype.toMonoidHom
  { T with
    idele := T.idele * u
    periods := by
      intro σ z
      rw [T.periods]
      refine exists_congr fun x ↦ and_congr_left fun _ ↦ ?_
      change T.idele.inv * _ ∈ _ ↔ u.inv * T.idele.inv * _ ∈ _
      rw [mul_assoc]
      constructor
      · exact fun h ↦ (Ô Eₛ).mul_mem b.inv.property h
      · intro h
        let y := T.idele.inv * algebraMap Eₛ (𝔸f Eₛ) x
        have prod : u.val * (u.inv * y) ∈ Ô Eₛ := (Ô Eₛ).mul_mem b.val.property h
        have cancel : u.val * (u.inv * y) = y := u.mul_inv_cancel_left y
        rw [cancel] at prod
        exact prod }

/-- The two adelic labellings differ by exactly the change of generator. -/
theorem reframe_idealTorsion (T : S.Periods (TM := TM) w η lift tangent) (b : (Ô Eₛ)ˣ) (x : Unit → 𝔸f Eₛ) :
    (T.reframe b).idealTorsion (torsionClass x) = T.idealTorsion (torsionClass (b.val.val • x)) := by
  obtain ⟨y,hy⟩ := frameTorsionClass_surjective (g := (T.reframe b).idealFrame) (torsionClass x)
  have hy' : frameTorsionClass T.idealFrame y = torsionClass (b.val.val • x) := by
    apply torsionClass_eq_iff.mpr
    intro i
    have h := (torsionClass_eq_iff.mp hy) i
    change frameCoords (T.reframe b).idealFrame y i - x i ∈ Ô Eₛ at h
    change frameCoords T.idealFrame y i - b.val.val * x i ∈ Ô Eₛ
    rw [(T.reframe b).idealCoords] at h
    rw [T.idealCoords]
    change b.inv.val * T.idele.inv * _ - x i ∈ Ô Eₛ at h
    let u := b.map (Ô Eₛ).subtype.toMonoidHom
    have h' := (Ô Eₛ).mul_mem b.val.property h
    change u.val * (u.inv * T.idele.inv * _ - x i) ∈ _ at h'
    rw [mul_sub, mul_assoc] at h'
    have cancel (z : 𝔸f Eₛ) : u.val * (u.inv * z) = z := u.mul_inv_cancel_left z
    rwa [cancel] at h'
  rw [← hy,← hy',(T.reframe b).idealTorsion_apply,T.idealTorsion_apply]
  rfl

/-- Calibrate the generator of the actual period ideal by the action of
the specified automorphism on all geometric division points. -/
theorem exists_calibrated (T : S.Periods (TM := TM) w η lift tangent) (τ : ℂ ≃+* ℂ)
    (h : τ.toRingHom.comp TM.K.val.toRingHom = η) :
    ∃ b : (Ô Eₛ)ˣ, ∀ x : Unit → 𝔸f Eₛ,
      specMap τ.toRingHom ≫ (markedTorsionPoint (M := S.principal.model S.parallelogram)
        S.uniformisation S.lattice (torsionClass x)).left =
        ((T.reframe b).idealTorsion (torsionClass x)).left := by
  subst η
  obtain ⟨b,hb,_⟩ := T.existsUnique_conjugateIdealTorsionUnit τ
  exact ⟨b, fun x ↦ (hb x).trans (congrArg Over.Hom.left (T.reframe_idealTorsion b x).symm)⟩

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.Periods

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}

/-- One physically calibrated period ideal at each coefficient embedding.
Its finite coordinates send each native division point to its conjugate
under the chosen lift, before a Weil datum for the target is selected. -/
def MarkedPrincipalCMStage.reciprocityPeriods (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left,U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (η : TM.K →+* ℂ) :
    { T : S.Periods (TM := TM) w η // ∀ x : Unit → 𝔸f (P.E s),
      specMap (liftToEmbedding TM.K.val.toRingHom η).toRingHom ≫
        (markedTorsionPoint (M := S.principal.model S.parallelogram) S.uniformisation S.lattice (torsionClass x)).left =
        (T.idealTorsion (torsionClass x)).left } :=
  let T := S.conjugatePeriods powers hw dual η
  let h := T.exists_calibrated (liftToEmbedding TM.K.val.toRingHom η) (liftToEmbedding_comp _ _)
  ⟨T.reframe h.choose, h.choose_spec⟩

end ERH.VacuumDescent.CubicalFibreModel
