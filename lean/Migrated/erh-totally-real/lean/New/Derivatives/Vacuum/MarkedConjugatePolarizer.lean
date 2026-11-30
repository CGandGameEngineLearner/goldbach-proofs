import New.Derivatives.Vacuum.MarkedConjugatePeriodPairing
import New.Derivatives.Vacuum.ReferenceFrameCoordinates

/-! # Positivity of the trace polarizer on the conjugate type -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space New.Arakelov
open Complex
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

private theorem exists_thetaCoords_power {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V}
    {Y : Scheme.{0}} {t : V → (Spec (of ℂ) ⟶ Y)} {I J : Type} {L : LineBundle Y I} {N : LineBundle Y J}
    {B : RealComplexForm V} {χ : V → ℂ}
    (F : AnalyticPowerFrame L t 1) (ht : ∀ z, HolomorphicAt t z) (gen : N.IsLinearSystem)
    (hp : ∀ l ∈ Λ, ∀ z, t (z+l) = t z) (data : IsAppellHumbert (L := Λ) B χ)
    (shift : ∀ l ∈ Λ, ∀ z i, LandsIn (t z) (L.opens i) →
      F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i)
    {d : ℕ} (cls : N.picClass = d • L.picClass) :
    ∃ θ, Nonempty (HasThetaCoords Λ t N (d • B) (χ^d) θ) := by
  obtain ⟨D, w, _, hD⟩ := (F.pow d (by simp)).exists_transport
    (show d • L.picClass = 1 • N.picClass by simpa using cls.symm) ht
  have dshift (l) (hl : l ∈ Λ) (z) (i) (hi : LandsIn (t z) (N.opens i)) :
      D.value (z+l) i = (χ^d) l * exp ((d • B) l z + (d • B) l l / 2) * D.value z i := by
    obtain ⟨j, hj⟩ := L.exists_landsIn (t z)
    have eqn (v) (hj' : LandsIn (t v) (L.opens j)) (hi' : LandsIn (t v) (N.opens i)) :
        D.value v i = F.value v j ^ d * w (fun _ ↦ j, fun _ ↦ i) _ (t v) := hD v j i hj' hi'
    rw [eqn (z+l) ((hp l hl z).symm ▸ hj) ((hp l hl z).symm ▸ hi), hp l hl z, shift l hl z j hj, eqn z hj hi]
    simp only [mul_pow, Pi.pow_apply, ← exp_nat_mul, _root_.smul_apply, nsmul_eq_mul]
    rw [show (d : ℂ) * (B l z + B l l / 2) = d * B l z + d * B l l / 2 by ring]
    ring
  exact D.exists_thetaCoords ht gen hp (data.nsmul d) dshift

/-- An ample power of the physical line makes the alternating form of every
Appell–Humbert presentation positive. -/
theorem AnalyticPowerFrame.positive_of_projective_power {A : Over (Spec (of ℂ))} [AddObj A]
    {I J V : Type} [Finite J] [FinComplexSpace V] (u : Uniformisation A V)
    {L : LineBundle A.left I} {N : LineBundle A.left J} {d : ℕ}
    (cls : N.picClass = d • L.picClass) (projective : N.IsProjEmbedding A.hom)
    (par : L.picClass.ParallelogramLaw)
    {B : RealComplexForm V} {χ : V → ℂ} (F : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1)
    (data : IsAppellHumbert (L := u.lattice) B χ)
    (shift : ∀ l ∈ u.lattice, ∀ z i, F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i) :
    IsPosRiemann B := by
  have parN : N.picClass.ParallelogramLaw := by
    intro T x y
    rw [cls]
    simpa only [Pic.atPoint,map_nsmul,nsmul_add,smul_comm (2 : ℕ) d] using congrArg (d • ·) (par x y)
  obtain ⟨B',χ',θ',H',pos⟩ := u.appell_humbert projective parN
  obtain ⟨θ,⟨H⟩⟩ := exists_thetaCoords_power F u.holomorphicAt projective.isLinearSystem
    u.atGeneric_add_of_mem data (fun l hl z i _ ↦ shift l hl z i) cls
  have forms := (H.riemannForm_eq_of_isFrame H' (LineBundle.IsIsomorphic.refl N).choose_spec
    u.holomorphicAt u.atGeneric_add_of_mem).1
  refine ⟨fun v hv ↦ ?_⟩
  have positive := pos.riemannForm_pos v hv
  rw [← forms,map_nsmul] at positive
  simp only [LinearMap.smul_apply,nsmul_eq_mul] at positive
  exact pos_of_mul_pos_right positive (by positivity)

/-- A projective power and its class are preserved under every coefficient
embedding of the same principal integral theta model. -/
theorem HasMarkedThetaPowers.conjugateProjectivePower {K : IntermediateField ℚ ℂ} [NumberField K]
    {E : Type} [Field E] [CMType E] [WeilData E] {D : PrincipalThetaModel K} {ι : K →+* ℂ}
    {u : Uniformisation ((Over.pullback (complexBase ι)).obj D.group) (InfinitePlace E × Unit → ℂ)}
    (powers : HasMarkedThetaPowers (E := E) D u) (par : D.line.picClass.ParallelogramLaw) (η : K →+* ℂ) :
    let Y := (Over.pullback (complexBase η)).obj D.group
    let L := D.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app D.group).left
    ∃ (d : ℕ) (J : Type) (_ : Finite J) (N : LineBundle Y.left J),
      N.picClass = d • L.picClass ∧ N.IsProjEmbedding Y.hom := by
  let σ := liftToEmbedding ι η
  rw [← liftToEmbedding_comp ι η]
  intro Y L
  obtain ⟨f,H,fac,_⟩ := exists_conjugateFibreProjection (M := D.model par) (η := ι) σ
  obtain ⟨_,d,J,fin,N,cls,emb,_⟩ := powers
  refine ⟨d,J,fin,N.pull f.left,?_,emb.of_isPullback H.isPullback⟩
  change Pic.pull f.left N.picClass = d • L.picClass
  erw [cls, map_nsmul (Pic.pull f.left)]
  apply congrArg (d • ·)
  change ((D.line.pull _).pull f.left).picClass = (D.line.pull _).picClass
  erw [← LineBundle.pull_comp, fac]
  rfl

/-- Positivity on the individual complex axes detects the signs of the
global trace polarizer at all embeddings of the given CM type. -/
theorem im_pos_of_positive_trace {E V : Type} [Field E] [CMType E] [FinComplexSpace V]
    (p : (InfinitePlace E → ℂ) →L[ℂ] V) (ne : ∀ i, p (Pi.single i 1) ≠ 0)
    {B : RealComplexForm V} (pos : IsPosRiemann B) (j : E)
    (trace : ∀ a b : E, B.riemannForm (p (fun i ↦ Φ i a)) (p (fun i ↦ Φ i b)) =
      (Algebra.trace ℚ E (j * star b * a) : ℝ)) : ∀ i, 0 < (Φ i j).im := by
  classical
  let R (x y : InfinitePlace E → ℂ) := ∑ i, 2 * (Φ i j * star (y i) * x i).re
  have eqn (x y : InfinitePlace E → ℂ) : B.riemannForm (p x) (p y) = R x y := by
    let emb : E →+* (InfinitePlace E → ℂ) := RingHom.pi Φ
    have h (a : E) : ∀ v, B.riemannForm (p (emb a)) (p v) = R (emb a) v := by
      apply (denseRange_Φ (E := E)).eq
      · intro b
        change B.riemannForm (p (fun i ↦ Φ i a)) (p (fun i ↦ Φ i b)) =
          ∑ i, 2 * (Φ i j * star (Φ i b) * Φ i a).re
        simpa only [trace_eq_sum_Φ,map_mul,map_star_complex] using trace a b
    exact (denseRange_Φ (E := E)).eq (f := fun z ↦ B.riemannForm (p z) (p y)) (g := fun z ↦ R z y)
      (fun a ↦ h a y) ((B.riemannForm.flip (p y)).continuous_of_finiteDimensional.comp p.continuous)
      (by dsimp [R]; fun_prop) x
  intro i
  have h := pos.riemannForm_pos _ (ne i)
  rw [← map_smul,eqn] at h
  have val : R (Pi.single i 1) (Complex.I • Pi.single i 1) = 2 * (Φ i j).im := by
    unfold R
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ ne
      simp [Pi.single_eq_of_ne ne]
    · simp
  rw [val] at h
  linarith

namespace MarkedPrincipalCMStage.Periods

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s} {S : MarkedPrincipalCMStage P s TM.K}
  {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left,U)} {η : TM.K →+* ℂ}
  {lift : ℂ ≃+* ℂ} {tangent : Matrix (P.Φ s) (P.Φ s) ℂ}
local notation "Eₛ" => P.E s
local notation "σ₀" => lift
local notation "Eη" => WithPlaceEmbedding Eₛ (@CMType.toPlaceEmbedding Eₛ _ (CMType.conjBy σ₀))
local notation "eη" => placeEquivOfRingEquiv Eₛ σ₀

/-- The conjugate period ideal carries a purely imaginary polarizer in the
stage field with the required signs at every place of the conjugate type. -/
theorem exists_positivePolarizer (T : S.Periods (TM := TM) w η lift tangent)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    (cal : ∀ x : Unit → 𝔸f Eₛ, specMap (σ₀).toRingHom ≫
      (markedTorsionPoint (M := S.principal.model S.parallelogram) S.uniformisation S.lattice (torsionClass x)).left =
      (T.idealTorsion (torsionClass x)).left) :
    ∃ j : Eₛ, algebraMap Eₛ (𝔸f Eₛ) j = T.finitePolarizer σ₀ ∧ ∀ i, 0 < ((@Φ Eη _ _ i) j).im := by
  obtain ⟨j,B,χ,F,hj,data,shift,trace⟩ := T.exists_tracePolarizer σ₀ T.onBase cal
  obtain ⟨d,J,_,N,cls,emb⟩ := powers.conjugateProjectivePower S.parallelogram η
  have par := parallelogramLaw_baseChange (isGroupBaseChange_counit (A := S.principal.group) (O := ℤ)
    (complexBase η)) S.parallelogram
  have pos := F.positive_of_projective_power T.uniformisation cls emb par data shift
  let p : (InfinitePlace Eη → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
    (LinearMap.pi (fun i : P.Φ s ↦ T.vector i • LinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace Eη ↦ ℂ)
      (eη i))).toContinuousLinearMap
  have eval (z : InfinitePlace Eη → ℂ) (i : P.Φ s) : p z i = T.vector i * z (eη i) := rfl
  have axis (a : Eₛ) : p (fun i ↦ @Φ Eη _ _ i a) = T.periodVector (fun _ ↦ a) := by
    funext i
    rw [eval]
    change T.vector i * (@CMType.toPlaceEmbedding Eₛ _ (CMType.conjBy σ₀)).Φ (eη i) a = σ₀ (Φ i a) * T.vector i
    rw [CMType.conjBy_Phi]
    exact mul_comm _ _
  refine ⟨j,hj,im_pos_of_positive_trace (E := Eη) p ?_ pos j (fun a b ↦ ?_)⟩
  · intro i h
    obtain ⟨v,rfl⟩ := (eη).surjective i
    apply T.vector_ne v
    have h0 := congrFun h v
    change T.vector v * ((Pi.single (eη v) 1 : InfinitePlace Eη → ℂ) (eη v)) = 0 at h0
    have one : (Pi.single (eη v) 1 : InfinitePlace Eη → ℂ) (eη v) = 1 := Pi.single_eq_same ..
    rw [one,mul_one] at h0
    exact h0
  · erw [axis a,axis b]
    exact trace a b

/-- The Weil datum attached to the actual finite Galois action. The principal
correction matches its ideal to the conjugate period lattice. Its two finite
characters already act in the calibrated coordinates. -/
structure WeilPresentation (T : S.Periods (TM := TM) w η lift tangent) where
  [weil : WeilData Eη]
  correction : Eₛˣ
  finiteFrame : (show (𝔸f Eₛ)ˣ from weil.α) = principalIdele correction⁻¹ * T.idele
  traceModTwo : (2 : 𝓞 Eₛ) ∣ (show 𝓞 Eₛ from traceOneStarInt Eη) - traceOneStarInt Eₛ
  finiteCharacter : ∀ z : 𝔸f Eₛ, σ₀ (stdLattice.selfDualAddChar Eₛ z) = stdLattice.selfDualAddChar Eη z
  semichar : ∀ {n : Type} [Fintype n] (x : n → 𝔸f Eₛ), x ∈ stdLattice Eₛ n →
    σ₀ (stdLattice.semichar (E := Eₛ) x) = stdLattice.semichar (E := Eη) x

/-- Calibrated all-division reciprocity and ampleness determine a conjugate
Weil datum in the correct principal class. -/
def polarizedWeil (T : S.Periods (TM := TM) w η lift tangent)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    (cal : ∀ x : Unit → 𝔸f Eₛ, specMap (σ₀).toRingHom ≫
      (markedTorsionPoint (M := S.principal.model S.parallelogram) S.uniformisation S.lattice (torsionClass x)).left =
      (T.idealTorsion (torsionClass x)).left) : T.WeilPresentation := Classical.choice (by
  obtain ⟨j,hj,pos⟩ := T.exists_positivePolarizer powers cal
  let A := algebraMap Eₛ (𝔸f Eₛ)
  let α := P.α s
  let f := T.idele * α⁻¹
  let inc : Ô ℚ →+* Ô Eₛ := ((finAdeleIncl ℚ Eₛ).comp (Ô ℚ).subtype).codRestrict (Ô Eₛ)
    (fun x ↦ (adeleMap_mem_Ô (algebraMap ℚ Eₛ)).2 x.property)
  let κ := (IntrinsicWeil.cyclotomicUnit σ₀).map inc.toMonoidHom
  have hψ (z : 𝔸f Eₛ) : σ₀ (ψf Eₛ z) = ψf Eₛ (κ.val.val * z) :=
    IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ₀ Eₛ z
  have j_ne : j ≠ 0 := by
    intro zero
    have hi := pos (Classical.arbitrary (InfinitePlace Eη))
    erw [zero, map_zero] at hi
    exact lt_irrefl _ hi
  let J := Units.mk0 j j_ne
  let J₀ := Units.mk0 (WeilData.j : Eₛ) WeilData.j_ne_zero
  let π := J₀ * J⁻¹
  have hj' : A J.val * f.val * star f.val = κ.val.val * A J₀.val := by
    change A j * (T.idele.val * α.inv) * star (T.idele.val * α.inv) = _
    rw [hj,star_mul']
    change (κ.val.val * (A J₀.val * α.val * star α.val) * (T.idele.inv * star T.idele.inv)) *
      (T.idele.val * α.inv) * (star T.idele.val * star α.inv) = _
    calc
      _ = (κ.val.val * A J₀.val) * (T.idele.inv * T.idele.val) * star (T.idele.inv * T.idele.val) *
          (α.val * α.inv) * star (α.val * α.inv) := by simp only [star_mul']; ring
      _ = _ := by rw [T.idele.inv_val,α.val_inv,star_one]; simp
  have norm : f.val * star f.val = κ.val.val * A π.val := by
    have h := congrArg ((J.map A.toMonoidHom).inv * ·) hj'
    change (J.map A.toMonoidHom).inv * (A J.val * f.val * star f.val) = _ at h
    rw [← mul_assoc,← mul_assoc, show (J.map A.toMonoidHom).inv * A J.val = 1 from
      (J.map A.toMonoidHom).inv_val, one_mul] at h
    refine h.trans ?_
    change A J.inv * (κ.val.val * A J₀.val) = κ.val.val * A (J₀.val * J.inv)
    rw [map_mul]; ring
  have quotient : π.inv * algebraMap P.F Eₛ P.j₀ = j := by
    change J.val * J₀.inv * J₀.val = J.val
    rw [mul_assoc,J₀.inv_val,mul_one]
  let phi := (@CMType.toPlaceEmbedding Eₛ _ (CMType.conjBy σ₀))
  obtain ⟨a,π',W,_,_,hfour,hjW,hα,_,hchar,hsign⟩ :=
    IntrinsicWeil.exists_actualClass_weilData_conjBy P s σ₀ phi.Φ phi.mk_Φ eη
      (CMType.conjBy_Phi σ₀) hψ norm (quotient.symm ▸ pos)
  let : WeilData Eη := W
  refine ⟨⟨a⁻¹,?_,?_,hchar,hsign⟩⟩
  · rw [hα, inv_inv]
    change principalIdele a * (T.idele * α⁻¹) * α = _
    simp [mul_assoc]
  · obtain ⟨q,hq⟩ := hfour
    refine ⟨star (q * P.rEInt s), ?_⟩
    apply RingOfIntegers.coe_injective
    have hq' := congrArg (algebraMap (𝓞 Eₛ) Eₛ) hq
    simp only [map_sub,map_one,map_mul,map_ofNat] at hq'
    have hj₀ : (algebraMap P.F Eₛ P.j₀)⁻¹ = -(P.rEInt s : Eₛ) := by
      simp [Parameters.j₀,P.coe_rEInt]
    let tr' : Eₛ := WeilData.traceOne (E := Eη)
    let j' : Eₛ := W.j
    have j'_eq : j' = (π' : Eₛ)⁻¹ * algebraMap P.F Eₛ P.j₀ := hjW
    have diff : tr' - (WeilData.traceOne : Eₛ) =
        2 * ((q : Eₛ) * P.rEInt s) := by
      change (1 - j'⁻¹) / 2 - (1 - (algebraMap P.F Eₛ P.j₀)⁻¹) / 2 = _
      rw [j'_eq,mul_inv,inv_inv,hj₀]
      linear_combination (norm := ring) (P.rEInt s : Eₛ) * hq' / 2
    change star tr' - star (WeilData.traceOne : Eₛ) =
      2 * star ((q : Eₛ) * P.rEInt s)
    rw [← star_sub,diff,star_mul',star_ofNat])

theorem WeilPresentation.ideal {T : S.Periods (TM := TM) w η lift tangent} (W : T.WeilPresentation) :
    letI := W.weil
    T.MatchesIdeal W.correction := by
  let := W.weil
  intro x
  rw [W.finiteFrame]
  change (T.idele.inv * algebraMap Eₛ _ W.correction.val) * algebraMap Eₛ _ (show Eₛ from x) ∈ _ ↔
    T.idele.inv * algebraMap Eₛ (𝔸f Eₛ) (W.correction.val * (show Eₛ from x)) ∈ _
  rw [map_mul,mul_assoc]

/-- Equality of the signed Cartier divisor on the exponential of the computed
polarized lattice, for the section already present on the integral stage. -/
def WeilPresentation.HasSignedDivisor {T : S.Periods (TM := TM) w η lift tangent} (W : T.WeilPresentation) : Prop :=
  letI := W.weil
  HasVacuumThetaDivisor (E := Eη) (M := S.principal.model S.parallelogram)
    (markedExpMap (T.uniformisation.ofLinearEquiv (T.fockCoordinates W.correction))) S.principal.section

def WeilPresentation.signed {T : S.Periods (TM := TM) w η lift tangent} (W : T.WeilPresentation)
    (h : W.HasSignedDivisor) : T.SignedPresentation :=
  { weil := W.weil, correction := W.correction, ideal := W.ideal, divisor := h }

def WeilPresentation.scale {T : S.Periods (TM := TM) w η lift tangent} (W : T.WeilPresentation) (i : P.Φ s) : ℂ :=
  letI := W.weil
  (T.multiplier W.correction i)⁻¹

end MarkedPrincipalCMStage.Periods

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}

/-- The polarized period presentation determined by the geometry and the chosen
lift of the coefficient embedding. -/
def MarkedPrincipalCMStage.reciprocityWeil (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left,U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (η : TM.K →+* ℂ) : (S.reciprocityPeriods powers hw dual η).val.WeilPresentation :=
  let t := S.reciprocityPeriods powers hw dual η
  t.val.polarizedWeil powers t.property

end ERH.VacuumDescent.CubicalFibreModel
