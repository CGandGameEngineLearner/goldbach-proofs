import New.Derivatives.Vacuum.MarkedCMSection
import New.Derivatives.Vacuum.MarkedComparisonGerms

/-! # The integral rotation of the marked theta line -/

noncomputable section

namespace New.Variety

open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries Space Over

variable {V O ι : Type} [FinComplexSpace V] [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] (U : Uniformisation A V)
    {N : LineBundle A.left ι} [Finite ι] {B : ThetaTori.LatticeForm U.lattice}
    {χ : V → ℂ} {θ : V → ι → ℂ}

omit [Finite ι] in
/-- The theta evaluation of any integral section has the multiplier of its
coordinate system. Its value at the identity is allowed to vanish. -/
theorem thetaEval_add_period (H : HasThetaCoords U.lattice (atGeneric U.expMap) N B χ θ)
    (s : N.H0 O) (z l : V) (hl : l ∈ U.lattice) :
    thetaEval H s (z + l) = χ l * Complex.exp (B l z + B l l / 2) * thetaEval H s z := by
  obtain ⟨i,hi⟩ := (H.hasFieldCoords z).exists_ne_zero
  have ht : θ (z + l) i = χ l * Complex.exp (B l z + B l l / 2) * θ z i := (H.mem_thetaSpace i).2 l hl z
  have hi' : θ (z + l) i ≠ 0 := by
    rw [ht]
    exact mul_ne_zero (mul_ne_zero (H.isAppellHumbert.ne_zero hl) (Complex.exp_ne_zero _)) hi
  have val := (thetaEval_eq_iff H s _).mp rfl
  have hx := val i (z + l) hi'
  rw [U.atGeneric_add_of_mem l hl, val i z hi] at hx
  rw [(div_eq_iff hi').mp hx.symm, ht]
  field_simp

/-- A symmetry of the lattice, Hermitian form and period character of a tame
projective theta presentation lifts to an integral endomorphism preserving
the Picard class. Its action on every analytic point is prescribed. -/
theorem exists_picard_symmetry_of_theta [IsPosRiemann B]
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N B χ θ)
    (hemb : N.IsProjEmbedding A.hom) (hpar : N.picClass.ParallelogramLaw)
    {m : ℕ} (hm : IsUnit (m : O))
    (hlift : ∀ z ∈ B.dualLattice, m • z ∈ U.lattice ∧
      ∃ T : Module.End O (N.H0 O), IsTranslationLift N (U.expMap z) T)
    (Q : V →L[ℂ] V) (hΛ : ∀ l ∈ U.lattice, Q l ∈ U.lattice)
    (hB : B.pullForm Q = B) (hχ : ∀ l ∈ U.lattice, χ (Q l) = χ l) :
    ∃ r : A ⟶ A, IsAdditive r ∧ (∀ z, U.expMap z ≫ r = U.expMap (Q z)) ∧
      (N.pull r.left).picClass = N.picClass := by
  let s' := U.expMap.comp Q.toAddMonoidHom
  have hk (l) (hl : l ∈ U.lattice) : s' l = 0 := (U.eq_zero_iff _).mp (hΛ l hl)
  have K := H.pull (f := 𝟙 A.left) (e' := atGeneric s') Q (fun _ ↦ by simp [s', atGeneric]) hΛ
  have H' : HasThetaCoords U.lattice (atGeneric s') N (1 • B) (χ ^ 1) (θ ∘ Q) := by
    rw [one_smul, pow_one]
    refine ⟨H.isLinearSystem, H.isAppellHumbert, fun i ↦ ?_, fun z ↦ H.hasFieldCoords (Q z)⟩
    have h := K.mem_thetaSpace i
    rw [hB] at h
    refine ⟨h.1, fun l hl z ↦ ?_⟩
    simpa [hχ l hl] using h.2 l hl z
  obtain ⟨r,hr,he,hcls⟩ := exists_hom_of_hasThetaCoords U H hk hm hlift hemb hemb hpar hpar H'
  exact ⟨r,hr,he,by simpa [← Pic.pull_picClass] using hcls⟩

end New.Variety

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries Space Variety
open scoped MonoidalCategory

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {E n O κ ι Y : Type}
    [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype Y]
    [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (InfinitePlace E × n → ℂ)} {L : LineBundle A.left κ}
    {W : Space E n 1} {φ : 𝒮 W} {q : ℕ} {t : InfinitePlace E → ℂ}
    {f : (MvPowerSeries (InfinitePlace E × n) ℂ_[p])ˣ}

omit [WeilData E] [DecidableEq n] in
theorem pullForm_nsmul_id_eq (q : ℕ) (B : ThetaTori.LatticeForm U.lattice) :
    pullForm (q • ContinuousLinearMap.id ℂ _) B = q ^ 2 • B := by
  ext z w
  change B (q • z) (q • w) = q ^ 2 • B z w
  rw [map_nsmul]
  simp only [FunLike.coe_smul, Pi.smul_apply, map_nsmul, sq, mul_smul]

/-- Unimodularity of the native lattice and the Picard pairing produce the
translation lifts required for algebraizing symmetries at level q. -/
theorem dualLattice_lifts_of_pull {N : LineBundle A.left ι}
    (hpull : N.picClass = (L.pull (q • 𝟙 A).left).picClass)
    (hΛ : U.lattice = realLattice E n) (hpar : L.picClass.ParallelogramLaw) :
    let B : ThetaTori.LatticeForm U.lattice := pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)
    ∀ z ∈ B.dualLattice, q ^ 2 • z ∈ U.lattice ∧
      ∃ T : Module.End O (N.H0 O), IsTranslationLift N (U.expMap z) T := by
  let B := fockForm (InfinitePlace E × n)
  dsimp only
  intro z hz
  change z ∈ RealComplexForm.dualLattice (L := U.lattice) (pullForm (q • ContinuousLinearMap.id ℂ _) B) at hz
  rw [pullForm_nsmul_id_eq (U := U), ThetaTori.mem_dualLattice_nsmul, hΛ] at hz
  have ht : q ^ 2 • z ∈ U.lattice := hΛ ▸ dualLattice_fockForm_le_realLattice
    (isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E n)) hz
  refine ⟨ht,exists_isTranslationLift_iff.mpr ?_⟩
  rw [hpull]
  apply pairing_pull_multiple_eq_zero hpar
  rw [← map_nsmul, ← U.eq_zero_iff]
  exact ht


open ERH.VacuumDescent in
/-- Reading the unshifted Weil section on a single nonzero fibre determines
the period character at every period. The scalar of its normalization cancels. -/
theorem char_realImage_of_vacuumSection {N : LineBundle A.left ι}
    {χ : (InfinitePlace E × n → ℂ) → ℂ} {θ : (InfinitePlace E × n → ℂ) → ι → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hsec : (fun z ↦ Space.entireTheta φ (q • z)) ∈ LinearMap.range (thetaEval H))
    (hΛ : U.lattice = realLattice E n) (hq : q ≠ 0)
    (hφ : IsThetaFunction (idealLattice E n) (Space.entireTheta φ)) (hφ0 : Space.entireTheta φ ≠ 0)
    (γ : n → E) (hγ : γ ∈ idealLattice E n) :
    χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹ := by
  obtain ⟨s,hs⟩ := hsec
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hφ0
  let u := (q : ℂ)⁻¹ • z
  have hu : q • u = z := by simp [u, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hq]
  have hl : realImage γ ∈ U.lattice := hΛ ▸ mem_realLattice.mpr ⟨γ, hγ, rfl⟩
  have h1 := thetaEval_add_period U H s u (realImage γ) hl
  rw [hs] at h1
  have hqγ : realImage (q • γ) = q • realImage γ := map_nsmul realImageHom _ _
  change Space.entireTheta φ (q • (u + realImage γ)) = χ (realImage γ) *
    Complex.exp (fockForm _ (q • realImage γ) (q • u) + fockForm _ (q • realImage γ) (q • realImage γ) / 2) *
      Space.entireTheta φ (q • u) at h1
  rw [smul_add, ← hqγ, hu,
    (isThetaFunction_iff_ahMultiplier.mp hφ).2 _ ((idealLattice _ _).nsmul_mem hγ q) z] at h1
  exact (mul_right_cancel₀ (Complex.exp_ne_zero _)
    (mul_right_cancel₀ (show Space.entireTheta φ z ≠ 0 from hz) h1)).symm

open ERH.VacuumDescent in
omit [WeilData E] [DecidableEq n] in
theorem pullForm_rotation (q : ℕ) (r : 𝓞 E) (hr : r * star r = 1) :
    pullForm (cmActionFock E n r) (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) =
      pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _) := by
  have heq : cmActionFock E n r = cmDiag (n := n) (r : E) := by ext z x; rfl
  have hr' : (r : E) * star (r : E) = (1 : ℕ) := by exact_mod_cast hr
  ext z w
  change fockForm _ (q • cmActionFock E n r z) (q • cmActionFock E n r w) = fockForm _ (q • z) (q • w)
  rw [← map_nsmul, ← map_nsmul, heq]
  simpa using fockForm_cmDiag_eq_mul hr' (q • z) (q • w)

open ERH.VacuumDescent in
/-- The CM symmetry is algebraized on the same pointed presentation. The
unshifted physical section determines the character, and unimodularity
supplies the tame lifts used by the integral graph construction. -/
theorem ClearedThetaChart.exists_rotation [Finite ι] (C : ClearedThetaChart W φ U L q t f ι Y)
    (hΛ : U.lattice = realLattice E n) (hq : q ≠ 0) (hqO : IsUnit (q : O))
    (hemb : C.line.IsProjEmbedding A.hom) (hpar : L.picClass.ParallelogramLaw)
    (hφ : IsThetaFunction (idealLattice E n) (Space.entireTheta φ)) (hφ0 : Space.entireTheta φ ≠ 0)
    (r : 𝓞 E) (hr : r * star r = 1) :
    ∃ R : A ⟶ A, IsAdditive R ∧ (∀ z, U.expMap z ≫ R = U.expMap (cmActionFock E n r z)) ∧
      (C.line.pull R.left).picClass = C.line.picClass := by
  let Q := cmActionFock E n r
  let B : ThetaTori.LatticeForm U.lattice := pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)
  have hBr : B = q ^ 2 • fockForm _ := pullForm_nsmul_id_eq (U := U) _ _
  let _ : IsPosRiemann B := hBr ▸ (isPosRiemann_fockForm (X := InfinitePlace E × n)).nsmul (pow_ne_zero _ hq)
  have hL : ∀ l ∈ U.lattice, Q l ∈ U.lattice := hΛ ▸ (isHermitianAction_realLattice E n).map_mem r
  have hr' : (r : E) * star (r : E) = (1 : ℕ) := by exact_mod_cast hr
  have hB : B.pullForm Q = B := pullForm_rotation q r hr
  have hχ (l) (hl : l ∈ U.lattice) : C.char (Q l) = C.char l := by
    obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp (hΛ ▸ hl)
    change C.char (cmActionFock E n r (realImage γ)) = _
    rw [cmActionFock_realImage, char_realImage_of_vacuumSection C.coords C.baseSection hΛ hq hφ hφ0 _ (smul_mem_idealLattice (coe_mem_Ô r) hγ),
      char_realImage_of_vacuumSection C.coords C.baseSection hΛ hq hφ hφ0 _ hγ, smul_comm q (r : E), semichar_finiteImage_smul_eq_pow hr', pow_one]
  have hpar' : C.line.picClass.ParallelogramLaw := by
    rw [C.pulled, ← Pic.pull_picClass, pull_nsmul_eq_sq_smul hpar]
    intro T x y
    simpa [Pic.atPoint, smul_add, smul_comm (2 : ℕ) (q ^ 2)] using
      congrArg ((q ^ 2) • ·) (hpar x y)
  exact exists_picard_symmetry_of_theta U C.coords hemb hpar'
    (show IsUnit ((q ^ 2 : ℕ) : O) by simpa using hqO.pow 2) (dualLattice_lifts_of_pull C.pulled hΛ hpar) Q hL hB hχ

end New.MarkedFrame
