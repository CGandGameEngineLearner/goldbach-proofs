import New.Derivatives.Vacuum.MarkedConjugatePolarizer
import New.Derivatives.Vacuum.MarkedFibrePolarization

/-! # The actual conjugate theta line has the computed Fock polarization -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space New.Arakelov
open Complex New.stdLattice
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.Periods

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s} {S : MarkedPrincipalCMStage P s TM.K}
  {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left,U)} {η : TM.K →+* ℂ}
  {lift : ℂ ≃+* ℂ} {tangent : Matrix (P.Φ s) (P.Φ s) ℂ}
local notation "Eₛ" => P.E s
local notation "σ₀" => lift
local notation "Eη" => WithPlaceEmbedding Eₛ (@CMType.toPlaceEmbedding Eₛ _ (CMType.conjBy σ₀))

private theorem finiteNumerator {T : S.Periods (TM := TM) w η lift tangent} (W : T.WeilPresentation) (γ : Unit → Eη) :
    letI := W.weil
    finiteImage γ () = T.idele.inv * algebraMap Eₛ (𝔸f Eₛ) (W.correction.val * (show Eₛ from γ ())) := by
  let := W.weil
  change (show (𝔸f Eₛ)ˣ from W.weil.α).inv * algebraMap Eₛ _ _ = _
  rw [W.finiteFrame]
  change (T.idele.inv * algebraMap Eₛ _ W.correction.val) * algebraMap Eₛ _ _ = _
  rw [map_mul,mul_assoc]

private theorem divisionCharacter {E : Type} [Field E] [CMType E] [WeilData E]
    (n : ℕ) (hn : n ≠ 0) (a b : Unit → E) (ha : a ∈ idealLattice E Unit) (hb : b ∈ idealLattice E Unit) :
    (Real.fourierChar (ratRiemannForm a b / n) : ℂ) =
      markedDivisionPair E n hn ⟨finiteImage b (), mem_idealLattice.mp hb ()⟩
        ⟨finiteImage a (),mem_idealLattice.mp ha ()⟩ := by
  let u := (isUnit_natCast_finAdele (E := E) hn).unit
  let a' := (n : E)⁻¹ • a
  let b' := (n : E)⁻¹ • b
  have lab (v : Unit → E) : torsionClass (finiteImage ((n : E)⁻¹ • v)) =
      torsionClass (fun _ : Unit ↦ u.inv * finiteImage v ()) := by
    apply congrArg
    funext i; cases i
    rw [finiteImage_smul_apply]
    congr 1
    apply (u.mul_right_inj).mp
    change u.val * algebraMap E (𝔸f E) (n : E)⁻¹ = u.val * u.inv
    rw [u.val_inv]
    change (n : 𝔸f E) * _ = 1
    rw [← map_natCast (algebraMap E (𝔸f E)), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), map_one]
  have pair := ratPhase_eq_markedDivisionPair hn
    (⟨finiteImage b (),mem_idealLattice.mp hb ()⟩ : Ô E)
    (⟨finiteImage a (),mem_idealLattice.mp ha ()⟩ : Ô E) b' a' (lab b) (lab a)
  have native : (n : E) • a' = a := smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn) a
  rw [native] at pair
  have realB : realImage b' = (n : ℝ)⁻¹ • realImage b := by
    funext p
    simp [b',realImage_smul_apply,Complex.real_smul]
  have rescale : ratRiemannForm a b' = ratRiemannForm a b / n := by
    simp only [ratRiemannForm,realB,map_smul,smul_eq_mul,div_eq_inv_mul]
  simpa only [ratPhase,rescale,coe_fourierChar_eq_exp] using pair

/-- The marked division-pairing tests on the conjugate fibre of the signed
line hold on every positive level in the computed Fock coordinates. -/
theorem WeilPresentation.fibrePairing {T : S.Periods (TM := TM) w η lift tangent} (W : T.WeilPresentation)
    (cal : ∀ x : Unit → 𝔸f Eₛ, specMap (σ₀).toRingHom ≫
      (markedTorsionPoint (M := S.principal.model S.parallelogram) S.uniformisation S.lattice (torsionClass x)).left =
      (T.idealTorsion (torsionClass x)).left) :
    letI := W.weil
    HasMarkedFibrePairing (E := Eη) (T.uniformisation.ofLinearEquiv (T.fockCoordinates W.correction))
      (S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left) := by
  let := W.weil
  intro a ha b hb k
  let n := k+1
  have hn : n ≠ 0 := Nat.succ_ne_zero k
  let c := W.correction
  let r (a : Unit → Eη) := c.val * (show Eₛ from a ())
  have mem (v : Unit → Eη) (hv : v ∈ idealLattice Eη Unit) :
      T.idele.inv * algebraMap Eₛ _ (r v) ∈ Ô Eₛ := W.ideal _ |>.mp (mem_idealLattice.mp hv ())
  have coord (v : Unit → Eη) :
      T.fockCoordinates c ((n : ℝ)⁻¹ • realImage v) = T.periodVector (fun _ ↦ r v / n) := by
    rw [T.periodVector_divNat]
    change (T.fockCoordinates c).toContinuousLinearMap.restrictScalars ℝ _ = _
    rw [map_smul]
    exact congrArg ((n : ℝ)⁻¹ • ·) (funext (T.fockCoordinates_realImage c v))
  refine ⟨n,Nat.lt_succ_self k,?_⟩
  change HasFibreCommutator _ (T.uniformisation.expMap (T.fockCoordinates c _))
    (T.uniformisation.expMap (T.fockCoordinates c _)) _
  rw [coord,coord,divisionCharacter n hn a b ha hb]
  have cmp := T.divisionCommutator σ₀ T.onBase cal n hn (r a) (r b) (mem a ha) (mem b hb)
  convert cmp using 1
  change selfDualAddChar Eη _ = σ₀ (selfDualAddChar Eₛ _)
  rw [W.finiteCharacter]
  apply congrArg
  simp only [numerator,finiteNumerator W,r,c]
  rfl

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.Periods
