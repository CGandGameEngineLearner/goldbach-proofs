import Lib.Shimura.ArcExtension
import Lib.Weil.Construction.ThetaDictionary

/-! # The scalar of a torsion translation in the integral theta group

In an integral lift of translation, its torsion power acts through an invertible
frame on the identity. Reading the same power in Appell–Humbert coordinates
determines the valuation of its scalar even when the residue characteristic
divides the torsion order.
-/

noncomputable section
namespace New.Variety

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory Over ValuativeArc

variable {V κ O : Type} [FinComplexSpace V] [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] {L : LineBundle A.left κ}
    {u : Uniformisation A V} {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ}
    {θ : V → κ → ℂ} (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ)

/-- The analytic scalar raised to the torsion order, times the lattice
semicharacter, is the image of a unit of the model's valuation ring. -/
theorem thetaShift_scalar_pow_mul_period (a : V) {N : ℕ} (ha : N • a ∈ u.lattice)
    {Φ : Module.End O (L.H0 O)} (hΦ : IsTranslationLift L (u.expMap a) Φ)
    {c : ℂ} (hc : ∀ s, thetaEval h (Φ s) = c • B.thetaShift a (thetaEval h s)) :
    ∃ d : Oˣ, algebraMap O ℂ d = c ^ N * χ (N • a) := by
  have hpow (m : ℕ) (s : L.H0 O) :
      thetaEval h ((Φ ^ m) s) = c ^ m • B.thetaShift (m • a) (thetaEval h s) := by
    induction m with
    | zero => simp [thetaShift_zero]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, hc, ih, map_smul, h.isAppellHumbert.thetaShift_thetaShift]
      simp [succ_nsmul', pow_succ', smul_smul]
  have hz : N • u.expMap a = 0 := (u.expMap.map_nsmul N a).symm.trans ((u.eq_zero_iff _).mp ha)
  obtain ⟨i, hi⟩ := L.exists_landsIn (u.expMap 0).left
  have hθ : θ 0 i ≠ 0 := ((h.hasFieldCoords ..).1.1 (hi.comp _)).ne_zero
  let x := coordSection h.isLinearSystem i
  have hx : thetaEval h x = fun z ↦ θ z i := thetaEval_coordSection h i
  have hit : LandsIn (atGeneric u.expMap 0) (L.opens i) := hi.comp _
  have hl := hΦ.pow N
  rw [hz] at hl
  obtain ⟨w, hw, hwΦ⟩ := hl
  refine ⟨(hw.2 (i,i) _ (u.expMap 0).left (by simpa using hi)).unit, ?_⟩
  have hread := (thetaEval_eq_iff h ((Φ ^ N) x) _).mp rfl i 0 hθ
  rw [hpow, hx, thetaShift_of_mem (h.mem_thetaSpace i) ha] at hread
  have hframe := hwΦ x i i (CommRingCat.of ℂ) (atGeneric u.expMap 0) hit (by simpa using hit)
  have hir : LandsIn (u.expMap 0).left ((L.mul (L.pull (translation 0).left).inv).opens (i,i)) := by
    simpa using hi
  have hbase := hw.1.1 (i,i) (CommRingCat.ofHom (algebraMap O ℂ)) (u.expMap 0).left hir
  change w (i,i) _ (specMap (algebraMap O ℂ) ≫ (u.expMap 0).left) = _ at hbase
  simpa [x, coordSection, field, L.transition_self, hi.comp,
    ValuativeArc.genericPt_eq, atGeneric, -map_zero, hbase] using hframe.symm.trans hread

/-- With finite-order period multiplier the analytic translation differs from
its integral lift by a unit. The order of the point may be divisible by the
residue characteristic. -/
theorem exists_thetaEval_eq_unit_smul_thetaShift (a : V) {N : ℕ} (hN : N ≠ 0)
    (ha : N • a ∈ u.lattice) (hχ : IsOfFinOrder (χ (N • a)))
    {Φ : Module.End O (L.H0 O)} (hΦ : IsTranslationLift L (u.expMap a) Φ) :
    ∃ d : Oˣ, ∀ s, thetaEval h (Φ s) = algebraMap O ℂ d • B.thetaShift a (thetaEval h s) := by
  obtain ⟨c, hc⟩ := exists_thetaEval_eq_smul_thetaShift u h a Φ hΦ
  obtain ⟨d, hd⟩ := thetaShift_scalar_pow_mul_period h a ha hΦ hc
  obtain ⟨m, hm, hperiod⟩ := hχ.exists_pow_eq_one
  have hn := Nat.mul_ne_zero hN hm.ne'
  have heq : c ^ (N * m) = algebraMap O ℂ ((d : O) ^ m) := by
    rw [map_pow, hd, mul_pow, hperiod, mul_one, pow_mul]
  have hint : IsIntegral O c :=
    ⟨Polynomial.X ^ (N * m) - Polynomial.C ((d : O) ^ m),
      Polynomial.monic_X_pow_sub_C _ hn, by simp [heq]⟩
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hbpow : b ^ (N * m) = (d : O) ^ m := IsFractionRing.injective O ℂ (by simp [hb, heq])
  have hunit : IsUnit b := (isUnit_pow_iff hn).mp (hbpow ▸ d.isUnit.pow m)
  exact ⟨hunit.unit, by simpa [hb] using hc⟩

/-- A torsion displacement in the polarization kernel sends every integral
section to an integral section under the *unscaled* analytic theta shift. -/
theorem thetaShift_mem_range_thetaEval (a : V) {N : ℕ} (hN : N ≠ 0)
    (ha : N • a ∈ u.lattice) (hχ : IsOfFinOrder (χ (N • a)))
    (hker : L.picClass.pairing (toUnit A ≫ u.expMap a) (𝟙 A) = 0) (s : L.H0 O) :
    B.thetaShift a (thetaEval h s) ∈ LinearMap.range (thetaEval h) := by
  obtain ⟨Φ,hΦ⟩ := (exists_isTranslationLift_iff (L := L) (z := u.expMap a)).mpr hker
  obtain ⟨d,hd⟩ := exists_thetaEval_eq_unit_smul_thetaShift h a hN ha hχ hΦ
  refine ⟨(↑d⁻¹ : O) • Φ s, ?_⟩
  rw [map_smul, hd]
  funext z
  change (↑d⁻¹ : O) • (algebraMap O ℂ (d : O) * B.thetaShift a (thetaEval h s) z) = _
  rw [Algebra.smul_def, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

open NumberField in
/-- Apply a CM pullback to the literal signed finite Heisenberg translate.
An integral model of the pulled line, one integral representative of the
untranslated section and the polarization-kernel condition suffice for the
whole translated function. -/
theorem entireTheta_finHeisenbergOp_comp_mem_range {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (W : Space E n ε) [W.IsStd]
    (Q : V →L[ℂ] (InfinitePlace E × n → ℂ))
    (H : HasThetaCoords u.lattice (atGeneric u.expMap) L (pullForm Q (fockForm _)) χ θ)
    (γ : n → E) (a : V) (hQa : Q a = realImage (-γ))
    {N : ℕ} (hN : N ≠ 0) (ha : N • a ∈ u.lattice) (hχ : IsOfFinOrder (χ (N • a)))
    (hker : L.picClass.pairing (toUnit A ≫ u.expMap a) (𝟙 A) = 0)
    {φ : 𝒮 W} (hsec : Space.entireTheta φ ∘ Q ∈ LinearMap.range (thetaEval H)) :
    Space.entireTheta (W.finHeisenbergOp (finiteImage γ) φ) ∘ Q ∈ LinearMap.range (thetaEval H) := by
  obtain ⟨s,hs⟩ := hsec
  have hr := thetaShift_mem_range_thetaEval H a hN ha hχ hker s
  have heq : thetaShift (pullForm Q (fockForm _)) a (thetaEval H s) =
      (ratShift (-γ) (Space.entireTheta φ)) ∘ Q := by
    rw [hs]
    funext z
    simp [thetaShift_apply, ratShift, hQa]
  rw [heq] at hr
  rw [W.entireTheta_finHeisenbergOp, signedShift_apply]
  let phase := stdLattice.semichar (finiteImage (-γ))
  obtain ⟨m,hm,hpow⟩ := (stdLattice.isOfFinOrder_semichar (finiteImage (-γ))).exists_pow_eq_one
  have hp : IsIntegral O phase :=
    ⟨Polynomial.X ^ m - Polynomial.C (1 : O), Polynomial.monic_X_pow_sub_C _ hm.ne',
      by simp [phase, hpow, -map_neg]⟩
  obtain ⟨r,hr'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hp
  have hm := (LinearMap.range (thetaEval H)).smul_mem r hr
  convert hm using 1
  funext z
  change phase * ratShift (-γ) (Space.entireTheta φ) (Q z) = r • (ratShift (-γ) (Space.entireTheta φ) (Q z))
  rw [Algebra.smul_def, hr']

/-- On the pullback by multiplication by q, the polarization kills every
q²-torsion section. Both factors of q come from the original Picard pairing. -/
theorem pairing_pull_multiple_eq_zero {q : ℕ} (hpar : L.picClass.ParallelogramLaw)
    {z : MonoidalCategoryStruct.tensorUnit (Over (Spec ⟨O⟩)) ⟶ A} (hz : q ^ 2 • z = 0) :
    (L.pull (q • 𝟙 A).left).picClass.pairing (toUnit A ≫ z) (𝟙 A) = 0 := by
  have : IsAdditive (q • 𝟙 A) := isAdditive_of_universal (by simp [comp_nsmul, smul_add])
  let x := toUnit A ≫ z
  change (L.picClass.pull (q • 𝟙 A).left).pairing x (𝟙 A) = 0
  rw [pairing_comp, comp_nsmul, Category.comp_id, Category.id_comp,
    hpar.pairing_nsmul_left, pairing_comm x, hpar.pairing_nsmul_left, pairing_comm (𝟙 A)]
  rw [← mul_smul, ← sq, ← hpar.pairing_nsmul_left]
  simp [x, ← comp_nsmul, hz, Pic.pairing]

open NumberField in
/-- Only the cleared line needs a theta coordinate system. It may have its
own presentation on a different cover from the original principal line. -/
theorem exists_section_finHeisenbergOp_of_cleared_model {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (W : Space E n ε) [W.IsStd]
    (U : Uniformisation A (InfinitePlace E × n → ℂ)) (hΛ : U.lattice = realLattice E n)
    (q : ℕ) (hq : q ≠ 0) {ι : Type} {Lq : LineBundle A.left ι}
    {χq : (InfinitePlace E × n → ℂ) → ℂ} {θq : (InfinitePlace E × n → ℂ) → ι → ℂ}
    (Hq : HasThetaCoords U.lattice (atGeneric U.expMap) Lq
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χq θq)
    (hclass : Lq.picClass = (L.pull (q • 𝟙 A).left).picClass) (hpar : L.picClass.ParallelogramLaw)
    (hχq : ∀ l ∈ U.lattice, IsOfFinOrder (χq l)) {φ : 𝒮 W}
    (hbase : (fun z ↦ Space.entireTheta φ (q • z)) ∈ LinearMap.range (thetaEval Hq))
    (γ : n → E) (hγ : q • γ ∈ idealLattice E n) :
    ∃ s : Lq.H0 O, ∀ (i : ι) z, θq z i ≠ 0 →
      s.val i (CommRingCat.of ℂ) (atGeneric U.expMap z) =
        Space.entireTheta (W.finHeisenbergOp (finiteImage γ) φ) (q • z) / θq z i := by
  let Q := q • ContinuousLinearMap.id ℂ (InfinitePlace E × n → ℂ)
  let a := (q : ℂ)⁻¹ • realImage (-γ)
  have ha : q • a = realImage (-γ) := by
    simp [a, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hq]
  have htors : q ^ 2 • a ∈ U.lattice := by
    rw [sq, mul_smul, ha, hΛ]
    refine mem_realLattice.mpr ⟨-(q • γ), neg_mem hγ, ?_⟩
    change realImageHom (-(q • γ)) = q • realImageHom (-γ)
    simp only [map_neg, map_nsmul, smul_neg]
  have hkill : q ^ 2 • U.expMap a = 0 := by
    rw [← map_nsmul, ← U.eq_zero_iff]
    exact htors
  obtain ⟨s',hs'⟩ := entireTheta_finHeisenbergOp_comp_mem_range W Q Hq γ a ha
    (pow_ne_zero 2 hq) htors (hχq _ htors) (hclass ▸ pairing_pull_multiple_eq_zero hpar hkill) hbase
  exact ⟨s', (thetaEval_eq_iff Hq s' _).mp hs'⟩

open NumberField in
/-- On the literal Weil period lattice, qγ integral suffices for the pullback
of the signed translate by q to be an integral section of the pulled line.
The original section and theta coordinates stay fixed across translations. -/
theorem exists_section_finHeisenbergOp_multiple {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (W : Space E n ε) [W.IsStd]
    (U : Uniformisation A (InfinitePlace E × n → ℂ)) (hΛ : U.lattice = realLattice E n)
    {χ₀ : (InfinitePlace E × n → ℂ) → ℂ} {θ₀ : (InfinitePlace E × n → ℂ) → κ → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) L (fockForm _) χ₀ θ₀)
    (hχ₀ : ∀ l ∈ U.lattice, IsOfFinOrder (χ₀ l)) (hpar : L.picClass.ParallelogramLaw)
    {φ : 𝒮 W} (hsec : Space.entireTheta φ ∈ LinearMap.range (thetaEval H))
    (q : ℕ) (hq : q ≠ 0) (γ : n → E) (hγ : q • γ ∈ idealLattice E n) :
    ∃ s : (L.pull (q • 𝟙 A).left).H0 O, ∀ (i : κ) z, θ₀ (q • z) i ≠ 0 →
      s.val i (CommRingCat.of ℂ) (atGeneric U.expMap z) =
        Space.entireTheta (W.finHeisenbergOp (finiteImage γ) φ) (q • z) / θ₀ (q • z) i := by
  let Q := q • ContinuousLinearMap.id ℂ (InfinitePlace E × n → ℂ)
  have hQ (z) : Q z = q • z := rfl
  have hgen (z) : atGeneric U.expMap (Q z) = atGeneric U.expMap z ≫ (q • 𝟙 A).left := by
    simp only [hQ, map_nsmul, atGeneric, ← Over.comp_left, comp_nsmul, Category.comp_id]
  have hlat (l) (hl : l ∈ U.lattice) : Q l ∈ U.lattice := U.lattice.nsmul_mem hl q
  let Hq := H.pull Q hgen hlat
  obtain ⟨s,hs⟩ := hsec
  have hbase : Space.entireTheta φ ∘ Q ∈ LinearMap.range (thetaEval Hq) := by
    refine ⟨pullSections (f := (q • 𝟙 A).left) (RingHom.id O) (by simp) rfl s, ?_⟩
    apply (thetaEval_eq_iff Hq _ _).mpr
    intro i z hi
    change s.val i _ (atGeneric U.expMap z ≫ (q • 𝟙 A).left) = _
    rw [← hgen]
    exact (thetaEval_eq_iff H s _).mp hs i _ hi
  exact exists_section_finHeisenbergOp_of_cleared_model W U hΛ q hq Hq
    rfl hpar (fun l hl ↦ hχ₀ _ (hlat l hl)) hbase γ hγ

open NumberField WeilData ComplexConjugate in
/-- The native norm-form characteristic on a period has finite order, as
required in the translation theorem. -/
theorem isOfFinOrder_canonicalMultiplier_of_mem_realLattice {E n : Type}
    [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {b : (InfinitePlace E × n → ℂ) →L[ℂ] (InfinitePlace E × n → ℂ)}
    (hb : ∀ z x, b z x = conj (Φ x.1 (traceOne : E)) * z x)
    {l : InfinitePlace E × n → ℂ} (hl : l ∈ realLattice E n) :
    IsOfFinOrder (ThetaTori.canonicalMultiplier (fockForm _) b l) := by
  obtain ⟨γ, _, rfl⟩ := mem_realLattice.mp hl
  rw [canonicalMultiplier_realImage hb]
  obtain ⟨m,hm,heq⟩ := (stdLattice.isOfFinOrder_semichar (finiteImage γ)).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [inv_pow, heq, inv_one]⟩

end New.Variety
