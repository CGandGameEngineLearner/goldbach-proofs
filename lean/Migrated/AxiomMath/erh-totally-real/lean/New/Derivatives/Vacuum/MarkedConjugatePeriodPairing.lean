import New.Derivatives.Vacuum.MarkedConjugatePeriodTorsion

/-! # The physical polarization in conjugate period coordinates

The algebraic commutator of the integral theta line determines the alternating
form at each coefficient embedding. The finite pairing uses the native Weil
datum and the already calibrated period ideal of the target.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space New.Arakelov
open New.stdLattice Complex
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.Periods

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s} {S : MarkedPrincipalCMStage P s TM.K}
  {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left,U)} {η : TM.K →+* ℂ}
  {lift : ℂ ≃+* ℂ} {tangent : Matrix (P.Φ s) (P.Φ s) ℂ}
local notation "Eₛ" => P.E s

/-- Finite coordinates of a rational period in the calibrated ideal. -/
def numerator (T : S.Periods (TM := TM) w η lift tangent) (a : Eₛ)
    (ha : T.idele.inv * algebraMap Eₛ (𝔸f Eₛ) a ∈ Ô Eₛ) : Ô Eₛ := ⟨_,ha⟩

private theorem divisionLabel (T : S.Periods (TM := TM) w η lift tangent) (a : Eₛ)
    (ha : T.idele.inv * algebraMap Eₛ (𝔸f Eₛ) a ∈ Ô Eₛ) (n : ℕ) (hn : n ≠ 0) :
    frameTorsionClass T.idealFrame (fun _ ↦ a / n) =
      torsionClass (fun _ : Unit ↦ (isUnit_natCast_finAdele hn).unit.inv * (T.numerator a ha).val) := by
  rw [frameTorsionClass_apply]
  apply congrArg
  funext i
  change frameCoords T.idealFrame (fun _ ↦ a / n) i = _
  rw [T.idealCoords]
  let b := (isUnit_natCast_finAdele (E := Eₛ) hn).unit
  change T.idele.inv * algebraMap Eₛ (𝔸f Eₛ) (a / n) = b.inv * (T.idele.inv * _)
  have mulN : b.val * algebraMap Eₛ (𝔸f Eₛ) (a / n) = algebraMap Eₛ (𝔸f Eₛ) a := by
    change (n : 𝔸f Eₛ) * _ = _
    rw [← map_natCast (algebraMap Eₛ (𝔸f Eₛ)), ← map_mul]
    congr 1
    field_simp
  rw [← mulN, mul_left_comm b.inv]
  exact congrArg (T.idele.inv * ·) (b.inv_mul_cancel_left _).symm

/-- Read both divisions of a physical period with the same native torsion label. -/
private theorem nativeDivision (T : S.Periods (TM := TM) w η lift tangent) (σ : ℂ ≃+* ℂ)
    (cal : ∀ x : Unit → 𝔸f Eₛ, specMap σ.toRingHom ≫
      (markedTorsionPoint (M := S.principal.model S.parallelogram) S.uniformisation S.lattice (torsionClass x)).left =
      (T.idealTorsion (torsionClass x)).left)
    (a : Eₛ) (ha : T.idele.inv * algebraMap Eₛ (𝔸f Eₛ) a ∈ Ô Eₛ) (n : ℕ) (hn : n ≠ 0) :
    let b := (isUnit_natCast_finAdele (E := Eₛ) hn).unit
    ∃ γ : Unit → Eₛ, torsionClass (finiteImage γ) =
        torsionClass (fun _ : Unit ↦ b.inv * (T.numerator a ha).val) ∧
      (n : Eₛ) • γ ∈ idealLattice Eₛ Unit ∧
      specMap σ.toRingHom ≫ (markedExpMap (M := S.principal.model S.parallelogram) S.uniformisation (realImage γ)).left =
        (markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation
          (T.periodVector (fun _ ↦ a / n))).left := by
  intro b
  let x : Unit → 𝔸f Eₛ := fun _ ↦ b.inv * (T.numerator a ha).val
  obtain ⟨γ,hγ⟩ := exists_markedLabel (E := Eₛ) (torsionClass x)
  refine ⟨γ,hγ,?_,?_⟩
  · apply (CMReciprocity.nsmul_torsionClass_finiteImage_eq_zero_iff n γ).1
    rw [hγ,← map_nsmul,torsionClass_eq_zero]
    intro i
    change n • (b.inv * (T.numerator a ha).val) ∈ Ô Eₛ
    rw [nsmul_eq_mul,show (n : 𝔸f Eₛ) = b.val from rfl, ← mul_assoc, b.val_inv, one_mul]
    exact ha
  · have src := markedTorsionPoint_apply (M := S.principal.model S.parallelogram)
        (E := Eₛ) S.uniformisation S.lattice γ
    have dst := T.idealTorsion_apply (fun _ ↦ a / n)
    rw [hγ] at src
    rw [T.divisionLabel a ha n hn] at dst
    exact (congrArg (fun p ↦ specMap σ.toRingHom ≫ Over.Hom.left p) src.symm).trans
      ((cal x).trans (congrArg Over.Hom.left dst))

/-- The algebraic commutator of the actual conjugate line on all divisions of
a pair of rational periods. Its scalar is computed solely on the native fibre. -/
theorem divisionCommutator (T : S.Periods (TM := TM) w η lift tangent) (σ : ℂ ≃+* ℂ)
    (hη : σ.toRingHom.comp TM.K.val.toRingHom = η)
    (cal : ∀ x : Unit → 𝔸f Eₛ, specMap σ.toRingHom ≫
      (markedTorsionPoint (M := S.principal.model S.parallelogram) S.uniformisation S.lattice (torsionClass x)).left =
      (T.idealTorsion (torsionClass x)).left)
    (n : ℕ) (hn : n ≠ 0) (a b : Eₛ)
    (ha : T.idele.inv * algebraMap Eₛ (𝔸f Eₛ) a ∈ Ô Eₛ)
    (hb : T.idele.inv * algebraMap Eₛ (𝔸f Eₛ) b ∈ Ô Eₛ) :
    HasFibreCommutator ((S.principal.line.pull
      ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).pow n)
      (T.uniformisation.expMap (T.periodVector (fun _ ↦ a / n)))
      (T.uniformisation.expMap (T.periodVector (fun _ ↦ b / n)))
      (σ (markedDivisionPair Eₛ n hn (T.numerator b hb) (T.numerator a ha))) := by
  subst η
  obtain ⟨γ,hγ,hp,hx⟩ := T.nativeDivision σ cal a ha n hn
  obtain ⟨δ,hδ,hq,hy⟩ := T.nativeDivision σ cal b hb n hn
  have comm := conjugateFibreCommutator_of_division σ S.geometricChart S.parallelogram γ δ hx hy hp hq
  rwa [ratPhase_eq_markedDivisionPair hn (T.numerator b hb) (T.numerator a ha) δ γ hδ hγ] at comm

/-- The same period vector on a rational fractional multiple. -/
theorem periodVector_divNat (T : S.Periods (TM := TM) w η lift tangent) (a : Eₛ) (n : ℕ) :
    T.periodVector (fun _ ↦ a / n) = (n : ℝ)⁻¹ • T.periodVector (fun _ ↦ a) := by
  funext i
  let σ := lift
  change σ ((Φ i) (a / n)) * T.vector i = (n : ℝ)⁻¹ • (σ ((Φ i) a) * T.vector i)
  simp only [map_div₀, map_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [div_eq_mul_inv]
  ring

/-- The Riemann form of the actual theta line is computed modulo each positive
integer from the same generator of its conjugate period ideal. -/
theorem exists_polarization (T : S.Periods (TM := TM) w η lift tangent) (σ : ℂ ≃+* ℂ)
    (hη : σ.toRingHom.comp TM.K.val.toRingHom = η)
    (cal : ∀ x : Unit → 𝔸f Eₛ, specMap σ.toRingHom ≫
      (markedTorsionPoint (M := S.principal.model S.parallelogram) S.uniformisation S.lattice (torsionClass x)).left =
      (T.idealTorsion (torsionClass x)).left) :
    let L := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left
    let t := atGeneric (O := ℂ) T.uniformisation.expMap
    ∃ (B : RealComplexForm (P.Φ s → ℂ)) (χ : (P.Φ s → ℂ) → ℂ) (F : AnalyticPowerFrame L t 1),
      IsAppellHumbert (L := T.uniformisation.lattice) B χ ∧
      (∀ l ∈ T.uniformisation.lattice, ∀ z i, F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i) ∧
      ∀ (n : ℕ) (hn : n ≠ 0) (a b : Eₛ) (ha : T.idele.inv * algebraMap Eₛ _ a ∈ Ô Eₛ)
        (hb : T.idele.inv * algebraMap Eₛ _ b ∈ Ô Eₛ),
        (Real.fourierChar (B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b)) / n) : ℂ) =
          σ (markedDivisionPair Eₛ n hn (T.numerator b hb) (T.numerator a ha)) := by
  intro L t
  have par : Pic.ParallelogramLaw (A := (Over.pullback (complexBase η)).obj S.principal.group) L.picClass :=
    parallelogramLaw_baseChange (isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (complexBase η)) S.parallelogram
  obtain ⟨B,χ,F,data,shift⟩ := exists_frame_of_parallelogram T.uniformisation L par
  refine ⟨B,χ,F,data,shift,?_⟩
  intro n hn a b ha hb
  have comm := T.divisionCommutator σ hη cal n hn a b ha hb
  have phase := power_riemannPhase_of_fibreCommutator T.uniformisation F data (fun l hl z i _ ↦ shift l hl z i) n comm
  rw [RealComplexForm.riemannPhase, T.periodVector_divNat, T.periodVector_divNat] at phase
  have rescale (x y : P.Φ s → ℂ) :
      (n • B).riemannForm ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y) = B.riemannForm x y / n := by
    simp [LinearMap.smul_apply, nsmul_eq_mul, field, Nat.cast_ne_zero.mpr hn]
  rw [rescale] at phase
  exact phase.symm

/-- The finite adelic coefficient of the conjugate alternating form in the
rational coordinates of the period ideal. -/
def finitePolarizer (T : S.Periods (TM := TM) w η lift tangent) (σ : ℂ ≃+* ℂ) : 𝔸f Eₛ :=
  finAdeleIncl ℚ Eₛ (IntrinsicWeil.cyclotomicUnit σ).val.val *
    (algebraMap Eₛ (𝔸f Eₛ) (WeilData.j : Eₛ) * (WeilData.α : (𝔸f Eₛ)ˣ).val * star (WeilData.α : (𝔸f Eₛ)ˣ).val) *
    (T.idele.inv * star T.idele.inv)

private theorem rationalPhase (T : S.Periods (TM := TM) w η lift tangent) (σ : ℂ ≃+* ℂ)
    (B : RealComplexForm (P.Φ s → ℂ))
    (read : ∀ (n : ℕ) (hn : n ≠ 0) (a b : Eₛ) (ha : T.idele.inv * algebraMap Eₛ _ a ∈ Ô Eₛ)
        (hb : T.idele.inv * algebraMap Eₛ _ b ∈ Ô Eₛ),
        (Real.fourierChar (B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b)) / n) : ℂ) =
          σ (markedDivisionPair Eₛ n hn (T.numerator b hb) (T.numerator a ha))) (a b : Eₛ) :
    Real.fourierChar (B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b))) =
      ψf Eₛ (T.finitePolarizer σ * algebraMap Eₛ (𝔸f Eₛ) (star b * a)) := by
  let f := algebraMap Eₛ (𝔸f Eₛ)
  let g (x : Eₛ) := T.idele.inv * f x
  obtain ⟨d,hd,h⟩ := exists_forall_mul_mem_Ô ![g a,g b]
  have clear (x : Eₛ) (hx : (d : 𝔸f Eₛ) * g x ∈ Ô Eₛ) :
      T.idele.inv * f ((d : Eₛ) * x) ∈ Ô Eₛ := by
    simpa only [map_mul,map_natCast,mul_left_comm, g] using hx
  let ha := clear a (h 0)
  let hb := clear b (h 1)
  let m := d*d
  have hm : m ≠ 0 := mul_ne_zero hd hd
  let u := (isUnit_natCast_finAdele (E := Eₛ) hm).unit
  have eqn := read m hm _ _ ha hb
  have axis (x : Eₛ) : T.periodVector (fun _ ↦ (d : Eₛ)*x) = d • T.periodVector (fun _ ↦ x) := by
    rw [← map_nsmul]
    congr 1
    funext i
    simp
  rw [axis,axis] at eqn
  have cancel (x y : P.Φ s → ℂ) : B.riemannForm (d • x) (d • y) / (m : ℝ) = B.riemannForm x y := by
    simp only [map_nsmul, LinearMap.smul_apply]
    simp [m, nsmul_eq_mul, field]
  rw [cancel] at eqn
  apply Circle.ext
  refine eqn.trans ?_
  change σ (ψf Eₛ (_ * (u.inv * star (T.numerator _ hb).val * (T.numerator _ ha).val))) = _
  rw [IntrinsicWeil.map_ψf_eq_cyclotomicUnit]
  apply congrArg (fun x : 𝔸f Eₛ ↦ (ψf Eₛ x : ℂ))
  have inv : u.inv * ((d : 𝔸f Eₛ) * d) = 1 := by
    rw [← Nat.cast_mul]
    exact u.inv_val
  calc
    _ = (T.finitePolarizer σ * f (star b * a)) * (u.inv * ((d : 𝔸f Eₛ) * d)) := by
      simp only [numerator, finitePolarizer, f, map_mul, map_natCast, star_mul', star_natCast,
        ← star_algebraMap_finAdele]
      ring
    _ = _ := by rw [inv, mul_one]

/-- A real additive functional on a number field whose character agrees with a
single finite adelic multiplier is a trace against a global field element. -/
theorem exists_trace_of_finite_character {E : Type} [Field E] [NumberField E]
    (f : E →+ ℝ) (δ : 𝔸f E)
    (pairing : ∀ a : E, Real.fourierChar (f a) = ψf E (algebraMap E (𝔸f E) a * δ)) :
    ∃ j : E, algebraMap E (𝔸f E) j = δ ∧ ∀ a, (Algebra.trace ℚ E (j * a) : ℝ) = f a := by
  have rat (a : E) : ∃ q : ℚ, (q : ℝ) = f a := by
    obtain ⟨q,hq⟩ := exists_ψf_eq_fourierChar (algebraMap E (𝔸f E) a * δ)
    have e : Real.fourierChar (f a - q) = 1 := by rw [AddChar.map_sub_eq_div, pairing, hq, div_self']
    obtain ⟨n,hn⟩ := fourierChar_eq_one_iff.mp e
    exact ⟨n + q, mod_cast (eq_add_of_sub_eq hn).symm⟩
  choose v hv using rat
  let g : E →+ ℚ := AddMonoidHom.mk' v (by intro a b; exact_mod_cast
    (show ((v (a+b) : ℚ) : ℝ) = (v a : ℝ) + v b by rw [hv,hv,hv,map_add]))
  obtain ⟨j,hj⟩ := ((Algebra.traceForm ℚ E).toDual (traceForm_nondegenerate ℚ E)).surjective g.toRatLinearMap
  have trace (a : E) : Algebra.trace ℚ E (j * a) = v a := by
    simpa [LinearMap.BilinForm.toDual_def,g] using LinearMap.congr_fun hj a
  refine ⟨j,eq_of_forall_ψf_mul_eq (denseRange_algebraMap_finAdele.eq fun a ↦ ?_),fun a ↦ (trace a) ▸ hv a⟩
  rw [← map_mul, ψf_coe, mul_comm a j, trace, hv, pairing]

/-- The conjugate fibre itself supplies the global trace polarizer. Its finite
image and every rational value of its alternating form are determined by the
action of the specified automorphism on all divisions. -/
theorem exists_tracePolarizer (T : S.Periods (TM := TM) w η lift tangent) (σ : ℂ ≃+* ℂ)
    (hη : σ.toRingHom.comp TM.K.val.toRingHom = η)
    (cal : ∀ x : Unit → 𝔸f Eₛ, specMap σ.toRingHom ≫
      (markedTorsionPoint (M := S.principal.model S.parallelogram) S.uniformisation S.lattice (torsionClass x)).left =
      (T.idealTorsion (torsionClass x)).left) :
    let L := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left
    let t := atGeneric (O := ℂ) T.uniformisation.expMap
    ∃ (j : Eₛ) (B : RealComplexForm (P.Φ s → ℂ)) (χ : (P.Φ s → ℂ) → ℂ) (F : AnalyticPowerFrame L t 1),
      algebraMap Eₛ (𝔸f Eₛ) j = T.finitePolarizer σ ∧ IsAppellHumbert (L := T.uniformisation.lattice) B χ ∧
      (∀ l ∈ T.uniformisation.lattice, ∀ z i, F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i) ∧
      ∀ a b : Eₛ, B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b)) =
        (Algebra.trace ℚ Eₛ (j * star b * a) : ℝ) := by
  intro L t
  obtain ⟨B,χ,F,data,shift,read⟩ := T.exists_polarization σ hη cal
  let A := algebraMap Eₛ (𝔸f Eₛ)
  let R (b : Eₛ) : Eₛ →+ ℝ := AddMonoidHom.mk' (fun a ↦
    B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b))) (by
      intro a c
      rw [show (fun _ : Unit ↦ a + c) = (fun _ ↦ a) + (fun _ ↦ c) from rfl, map_add,map_add]
      rfl)
  have dual (b : Eₛ) := exists_trace_of_finite_character (R b) (T.finitePolarizer σ * A (star b)) (by
    intro a
    have h := T.rationalPhase σ B read a b
    exact h.trans (congrArg (ψf Eₛ) (by dsimp only [A]; rw [map_mul (algebraMap Eₛ (𝔸f Eₛ))]; ring)))
  obtain ⟨j,hj,_⟩ := dual 1
  rw [star_one,map_one,mul_one] at hj
  refine ⟨j,B,χ,F,hj,data,shift,?_⟩
  intro a b
  obtain ⟨c,hc,tr⟩ := dual b
  have eqc : j * star b = c := (algebraMap Eₛ (𝔸f Eₛ)).injective (by rw [map_mul,hj, hc])
  exact (eqc ▸ tr a).symm

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.Periods
