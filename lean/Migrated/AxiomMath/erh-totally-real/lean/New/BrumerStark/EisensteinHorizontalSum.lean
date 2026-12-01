import New.BrumerStark.EisensteinCuspRows
import DedekindZetaZeroFree.LFunctions.Hecke.IdealCoefficientMellinSummation
import DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterFiniteOrder
import DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterOfGroupCharacter

/-!
# The horizontal rows of the Hilbert Eisenstein series

For D = (tλ 𝔡)⁻¹, B the cusp content, and r representing a wide class,
the nonzero horizontal coordinates v lie in rD/B modulo the congruence
units U. Sending v to (v)B/(rD) gives every nonzero integral ideal with
multiplicity [𝓞ˣ : U]. This is the ideal reindexing on p. 20 of
Dasgupta–Kakde, *On constant terms of Eisenstein series*.
-/

noncomputable section
open scoped NumberField nonZeroDivisors Classical
open FractionalIdeal

namespace New.BrumerStark.EisensteinCusp

variable {F : Type} [Field F] [NumberField F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "Cl" => ClassGroup (𝓞 F)
local notation "NId" => (Ideal (𝓞 F))⁰

private abbrev unitMap (F : Type) [Field F] [NumberField F] :=
  Units.map (algebraMap (𝓞 F) F).toMonoidHom

/-- Nonzero coordinates in F modulo the diagonal units in (35). -/
abbrev RowCoset (U : Subgroup (𝓞 F)ˣ) := Fˣ ⧸ U.map (unitMap F)

private theorem principal_unit_iff (v : Fˣ) :
    toPrincipalIdeal (𝓞 F) F v = 1 ↔ ∃ e : (𝓞 F)ˣ, unitMap F e = v := by
  rw [toPrincipalIdeal_eq_iff]
  change spanSingleton (𝓞 F)⁰ (v : F) = 1 ↔ _
  rw [← map_one (spanSingleton (𝓞 F)⁰ (P := F)), eq_comm, spanSingleton_eq_spanSingleton]
  apply exists_congr
  intro e
  rw [Units.ext_iff]
  change (e : 𝓞 F) • (1 : F) = v.val ↔ _
  simp only [Algebra.smul_def, mul_one]
  rfl

/-- The principal ideal of a nonzero coordinate modulo U. -/
def rowPrincipal (U : Subgroup (𝓞 F)ˣ) : RowCoset U →* FIˣ :=
  QuotientGroup.lift _ (toPrincipalIdeal (𝓞 F) F) (by
    rintro _ ⟨e, _, rfl⟩
    exact (principal_unit_iff _).mpr ⟨e, rfl⟩)

private def residueUnits (U : Subgroup (𝓞 F)ˣ) : (𝓞 F)ˣ ⧸ U →* RowCoset U :=
  QuotientGroup.map _ _ (unitMap F) (Subgroup.le_comap_map _ _)

private theorem unitMap_injective : Function.Injective (unitMap F) := by
  intro x y h
  exact Units.ext ((FaithfulSMul.algebraMap_injective (𝓞 F) F) (congrArg Units.val h))

private def unitsEquivKernel (U : Subgroup (𝓞 F)ˣ) :
    ((𝓞 F)ˣ ⧸ U) ≃ (rowPrincipal U).ker := by
  let f (e : (𝓞 F)ˣ ⧸ U) : (rowPrincipal U).ker :=
    ⟨residueUnits U e, QuotientGroup.induction_on e fun u ↦
      (principal_unit_iff _).mpr ⟨u, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    apply (QuotientGroup.map_injective_iff _ _ _ _).mpr _ (congrArg Subtype.val hab)
    exact (Subgroup.comap_map_eq_self_of_injective unitMap_injective _).le
  · rintro ⟨v, hv⟩
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective _ v
    obtain ⟨e, he⟩ := (principal_unit_iff v).mp hv
    exact ⟨QuotientGroup.mk e, Subtype.ext (congrArg QuotientGroup.mk he)⟩

theorem principal_range_iff (I : FIˣ) :
    I ∈ (toPrincipalIdeal (𝓞 F) F).range ↔ ClassGroup.mk F I = 1 := by
  rw [← (ClassGroup.equiv F).injective.eq_iff, map_one, ClassGroup.equiv_mk,
    canonicalEquiv_self]
  exact (QuotientGroup.eq_one_iff I).symm

private theorem rowPrincipal_class (U : Subgroup (𝓞 F)ˣ) (q : RowCoset U) :
    ClassGroup.mk F (rowPrincipal U q) = 1 :=
  QuotientGroup.induction_on q fun v ↦ (principal_range_iff _).mp ⟨v, rfl⟩

/-- A choice of wide ideal representatives for (34). -/
def wideRep (F : Type) [Field F] [NumberField F] (c : ClassGroup (𝓞 F)) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F (ClassGroup.mk0_surjective c).choose

@[simp] theorem wideRep_class (c : Cl) : ClassGroup.mk F (wideRep F c) = c := by
  rw [wideRep, ClassGroup.mk_mk0]
  exact (ClassGroup.mk0_surjective c).choose_spec

/-- The raw horizontal rows running through r and nonzero v ∈ rH modulo U,
where H = D/B. The principal-ideal inequality is membership of v in rH. -/
def HorizontalRow (U : Subgroup (𝓞 F)ˣ) (H : FIˣ) :=
  {p : Cl × RowCoset U // (rowPrincipal U p.2).val ≤ (wideRep F p.1 * H).val}

theorem mk_mem_horizontal_iff (U : Subgroup (𝓞 F)ˣ) (H : FIˣ) (c : Cl) (v : Fˣ) :
    (rowPrincipal U (QuotientGroup.mk v)).val ≤ (wideRep F c * H).val ↔
      (v : F) ∈ (wideRep F c * H).val :=
  spanSingleton_le_iff_mem

private theorem exists_rowIdeal {U : Subgroup (𝓞 F)ˣ} {H : FIˣ} (p : HorizontalRow U H) :
    ∃ a : NId, FractionalIdeal.mk0 F a = rowPrincipal U p.val.2 / (wideRep F p.val.1 * H) := by
  let J := wideRep F p.val.1 * H
  let I := rowPrincipal U p.val.2 / J
  have hI : I.val ≤ 1 := by
    change (rowPrincipal U p.val.2 / J).val ≤ 1
    rw [Units.val_div_eq_div_val, div_eq_mul_inv, ← mul_inv_cancel₀ J.ne_zero]
    exact mul_le_mul_of_nonneg_right p.property (FractionalIdeal.zero_le _)
  obtain ⟨a, ha⟩ := le_one_iff_exists_coeIdeal.mp hI
  have ha0 : a ≠ 0 := fun hz ↦ I.ne_zero (by simpa [hz] using ha.symm)
  exact ⟨⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha0⟩, Units.ext ha⟩

/-- The integral ideal (v)/(rH) attached to a row. -/
def rowIdeal {U : Subgroup (𝓞 F)ˣ} {H : FIˣ} (p : HorizontalRow U H) : NId :=
  (exists_rowIdeal p).choose

theorem rowIdeal_spec {U : Subgroup (𝓞 F)ˣ} {H : FIˣ} (p : HorizontalRow U H) :
    FractionalIdeal.mk0 F (rowIdeal p) * (wideRep F p.val.1 * H) = rowPrincipal U p.val.2 :=
  eq_div_iff_mul_eq'.mp (exists_rowIdeal p).choose_spec

private def component (H : FIˣ) (a : NId) : Cl := (ClassGroup.mk0 a * ClassGroup.mk F H)⁻¹

private theorem rowIdeal_component {U : Subgroup (𝓞 F)ˣ} {H : FIˣ} (p : HorizontalRow U H) :
    p.val.1 = component H (rowIdeal p) := by
  have h := congrArg (ClassGroup.mk F) (rowIdeal_spec p)
  rw [map_mul, map_mul, ClassGroup.mk_mk0, wideRep_class, rowPrincipal_class] at h
  apply eq_inv_of_mul_eq_one_left
  convert h using 1
  ac_rfl

/-- The first coordinate in rB determines the wide representative by its
ideal m = (u)/(rB) and the cusp ideal class of B. -/
theorem row_wide_class {U : Subgroup (𝓞 F)ˣ} {B : FIˣ} (p : HorizontalRow U B) :
    p.val.1 = (ClassGroup.mk0 (rowIdeal p) * ClassGroup.mk F B)⁻¹ := rowIdeal_component p

/-- For the first coordinates at infinity, the chosen wide representative
has class inverse to that of the integral row ideal. -/
theorem first_row_class {U : Subgroup (𝓞 F)ˣ} (p : HorizontalRow U 1) :
    p.val.1 = (ClassGroup.mk0 (rowIdeal p))⁻¹ := by
  simpa only [component, map_one, mul_one] using rowIdeal_component p

private def targetSpan (H : FIˣ) (a : NId) : FIˣ :=
  FractionalIdeal.mk0 F a * (wideRep F (component H a) * H)

private theorem targetSpan_principal (H : FIˣ) (a : NId) :
    targetSpan H a ∈ (toPrincipalIdeal (𝓞 F) F).range := by
  rw [principal_range_iff, targetSpan, map_mul, map_mul, ClassGroup.mk_mk0, wideRep_class,
    component, mul_inv_rev]
  simp [mul_comm]

private def rowFiber {U : Subgroup (𝓞 F)ˣ} {H : FIˣ} (a : NId) :
    {p : HorizontalRow U H // rowIdeal p = a} ≃
      {q : RowCoset U // rowPrincipal U q = targetSpan H a} where
  toFun x := ⟨x.val.val.2, by
    calc
      _ = targetSpan H (rowIdeal x.val) := by
        rw [targetSpan, ← rowIdeal_component x.val, rowIdeal_spec]
      _ = _ := congrArg (targetSpan H) x.property⟩
  invFun x := by
    have hx : (rowPrincipal U x.val).val ≤ (wideRep F (component H a) * H).val := by
      rw [x.property, targetSpan, Units.val_mul, FractionalIdeal.coe_mk0]
      simpa using mul_le_mul_of_nonneg_right
        (coeIdeal_le_one (I := a.val) (S := (𝓞 F)⁰) (P := F))
        (FractionalIdeal.zero_le (wideRep F (component H a) * H).val)
    let p : HorizontalRow U H := ⟨(component H a, x.val), hx⟩
    refine ⟨p, ?_⟩
    have he := (rowIdeal_spec p).trans x.property
    have he' : FractionalIdeal.mk0 F (rowIdeal p) = FractionalIdeal.mk0 F a :=
      mul_right_cancel he
    exact Subtype.ext (coeIdeal_injective (K := F) (congrArg Units.val he'))
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ((congrArg (component H) x.property.symm).trans (rowIdeal_component x.val).symm) rfl
  right_inv x := rfl

private def generatorsEquiv (U : Subgroup (𝓞 F)ˣ) (H : FIˣ) (a : NId) :
    {q : RowCoset U // rowPrincipal U q = targetSpan H a} ≃ ((𝓞 F)ˣ ⧸ U) := by
  let g := (targetSpan_principal H a).choose
  have hg : rowPrincipal U (QuotientGroup.mk g) = targetSpan H a :=
    (targetSpan_principal H a).choose_spec
  rw [← hg]
  exact ((rowPrincipal U).fiberEquivKer (QuotientGroup.mk g)).trans (unitsEquivKernel U).symm

/-- The multiplicity of every nonzero integral ideal in the horizontal rows
is the index of U, independent of the cusp and of the ideal class. -/
def horizontalEquiv (U : Subgroup (𝓞 F)ˣ) (H : FIˣ) :
    HorizontalRow U H ≃ NId × ((𝓞 F)ˣ ⧸ U) :=
  (Equiv.sigmaFiberEquiv rowIdeal).symm.trans <|
    (Equiv.sigmaCongrRight fun a ↦ (rowFiber a).trans (generatorsEquiv U H a)).trans
      (Equiv.sigmaEquivProd _ _)

@[simp] theorem horizontalEquiv_fst (U : Subgroup (𝓞 F)ˣ) (H : FIˣ) (p : HorizontalRow U H) :
    (horizontalEquiv U H p).1 = rowIdeal p := rfl


/-- The two finite conditions on diagonal units in equation (35). -/
def cuspUnitMap (n : Ideal (𝓞 F)) (k : ℕ) : (𝓞 F)ˣ →* (𝓞 F ⧸ n)ˣ × ℤˣ :=
  (Units.map (Ideal.Quotient.mk n).toMonoidHom).prod ((Units.map (Algebra.norm ℤ)) ^ k)

/-- U = {ε : ε ≡ 1 (mod n), N(ε)^k = 1}. -/
abbrev cuspUnits (n : Ideal (𝓞 F)) (k : ℕ) := (cuspUnitMap n k).ker

omit [NumberField F] in
theorem mem_cuspUnits (n : Ideal (𝓞 F)) (k : ℕ) (u : (𝓞 F)ˣ) :
    u ∈ cuspUnits n k ↔ Ideal.Quotient.mk n (u : 𝓞 F) = 1 ∧
      Algebra.norm ℤ (u : 𝓞 F) ^ k = 1 := by
  change (_, _) = ((1, 1) : (𝓞 F ⧸ n)ˣ × ℤˣ) ↔ _
  rw [Prod.mk.injEq, Units.ext_iff, Units.ext_iff]
  rfl

theorem finite_cuspUnits_quotient (n : Ideal (𝓞 F)) (hn : n ≠ 0) (k : ℕ) :
    Finite ((𝓞 F)ˣ ⧸ cuspUnits n k) := by
  let _ : Finite (𝓞 F ⧸ n) := n.finiteQuotientOfFreeOfNeBot hn
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (cuspUnitMap n k)).symm.toEquiv

private def idealEquiv : NId ≃ {a : Ideal (𝓞 F) // a ≠ ⊥} :=
  Equiv.subtypeEquivRight fun _ ↦ mem_nonZeroDivisors_iff_ne_zero

open DedekindZetaZeroFree DedekindZetaZeroFree.LargeSieve

/-- Each orbit of horizontal rows contributes its ideal-character coefficient.
This evaluates the absolutely convergent normalized horizontal sum, with
the unit index appearing in the denominator of Cλ in equation (34). -/
theorem hasSum_rowIdeal {n : Ideal (𝓞 F)} (hn : n ≠ 0) (η : RayClassCharacter F n)
    (k : ℕ) (H : FIˣ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : HorizontalRow (cuspUnits n k) H ↦
      η (rowIdeal p).val * (Ideal.absNorm (rowIdeal p).val : ℂ) ^ (-s))
      (idealCoefficientLSeries η s * ((cuspUnits n k).index : ℂ)) := by
  let U := cuspUnits n k
  let _ : Finite ((𝓞 F)ˣ ⧸ U) := finite_cuspUnits_quotient n hn k
  let _ := Fintype.ofFinite ((𝓞 F)ˣ ⧸ U)
  let f (a : NId) := η a.val * (Ideal.absNorm a.val : ℂ) ^ (-s)
  have hf : Summable fun a ↦ ‖f a‖ := idealEquiv.summable_iff.mpr
    (idealCoefficientLSeries_summable η (RayOperations.map_bot η) (RayOperations.norm_le_one η) hs).1
  have hf' : ∑' a, f a = idealCoefficientLSeries η s :=
    idealEquiv.tsum_eq (fun a : {a : Ideal (𝓞 F) // a ≠ ⊥} ↦
      η a.val * (Ideal.absNorm a.val : ℂ) ^ (-s))
  have hg : Summable fun _ : (𝓞 F)ˣ ⧸ U ↦ ‖(1 : ℂ)‖ := (hasSum_fintype _).summable
  have hprod := (summable_mul_of_summable_norm hf hg).hasSum
  rw [← tsum_mul_tsum_of_summable_norm hf hg, hf', tsum_fintype] at hprod
  have hcard : Fintype.card ((𝓞 F)ˣ ⧸ U) = U.index := (Nat.card_eq_fintype_card).symm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard] at hprod
  exact (horizontalEquiv U H).hasSum_iff.mpr hprod

/-- A representative of the nonzero second coordinate in the transformed row. -/
def coordinate {U : Subgroup (𝓞 F)ˣ} {H : FIˣ} (p : HorizontalRow U H) : Fˣ := p.val.2.out

theorem coordinate_span {U : Subgroup (𝓞 F)ˣ} {H : FIˣ} (p : HorizontalRow U H) :
    toPrincipalIdeal (𝓞 F) F (coordinate p) = rowPrincipal U p.val.2 :=
  congrArg (rowPrincipal U) (QuotientGroup.out_eq' p.val.2)

theorem coordinate_mem {U : Subgroup (𝓞 F)ˣ} {H : FIˣ} (p : HorizontalRow U H) :
    (coordinate p : F) ∈ (wideRep F p.val.1 * H).val := by
  apply spanSingleton_le_iff_mem.mp
  rw [← coe_toPrincipalIdeal, coordinate_span]
  exact p.property

/-- The field norm of the physical coordinate accounts for both the wide
representative and the lattice multiplier when passing to an integral ideal. -/
theorem coordinate_norm {U : Subgroup (𝓞 F)ˣ} {H : FIˣ} (p : HorizontalRow U H) :
    |Algebra.norm ℚ (coordinate p : F)| = (Ideal.absNorm (rowIdeal p).val : ℚ) *
      (FractionalIdeal.absNorm (wideRep F p.val.1).val * FractionalIdeal.absNorm H.val) := by
  have he := congrArg (fun J : FIˣ ↦ FractionalIdeal.absNorm J.val)
    ((coordinate_span p).trans (rowIdeal_spec p).symm)
  simpa only [coe_toPrincipalIdeal, absNorm_span_singleton, Units.val_mul, map_mul,
    FractionalIdeal.coe_mk0, coeIdeal_absNorm] using he

open DedekindZetaZeroFree.Hecke.Theta

/-- The a-coordinate in (35) for the transformed row (0,v). -/
def originalFirst (D : FIˣ) {α γ : F} (h : α ≠ 0 ∨ γ ≠ 0)
    {U : Subgroup (𝓞 F)ˣ} (p : HorizontalRow U (D / contentUnit D α γ h)) :
    (wideRep F p.val.1).val :=
  horizontalFirst D h _ ⟨coordinate p, by
    simpa only [div_eq_mul_inv, mul_assoc] using coordinate_mem p⟩

theorem originalFirst_ideal (D : FIˣ) {α γ : F} (h : α ≠ 0 ∨ γ ≠ 0)
    {U : Subgroup (𝓞 F)ˣ} (p : HorizontalRow U (D / contentUnit D α γ h)) :
    integralElementIdeal (wideRep F p.val.1) (originalFirst D h p) =
      cuspIdeal D h * (rowIdeal p).val := by
  rw [originalFirst, horizontal_ideal]
  congr 1
  apply coeIdeal_injective (K := F)
  dsimp only
  rw [integralElementIdeal_coe]
  change spanSingleton (𝓞 F)⁰ (coordinate p : F) * _ = _
  rw [← coe_toPrincipalIdeal, coordinate_span, ← rowIdeal_spec]
  have he : wideRep F p.val.1 * D / contentUnit D α γ h =
      wideRep F p.val.1 * (D / contentUnit D α γ h) := by simp [div_eq_mul_inv, mul_assoc]
  rw [he, Units.val_mul (FractionalIdeal.mk0 F _) _, FractionalIdeal.coe_mk0, mul_inv_cancel_right₀]
  exact (wideRep F p.val.1 * (D / contentUnit D α γ h)).ne_zero

/-- Product of archimedean signs of a nonzero field element, written as a rational. -/
def normSign (x : F) : ℚ := Algebra.norm ℚ x / |Algebra.norm ℚ x|

theorem normSign_mul (a b : F) :
    normSign (a * b) = normSign a * normSign b := by
  simp only [normSign, map_mul, abs_mul, mul_div_mul_comm]

/-- Odd weight cancels the sign of the field norm in the original denominator. -/
theorem sign_div_norm_pow (x : Fˣ) {k : ℕ} (hk : Odd k) :
    normSign (x : F) / (Algebra.norm ℚ (x : F)) ^ k = 1 / |Algebra.norm ℚ (x : F)| ^ k := by
  let N := Algebra.norm ℚ (x : F)
  have hN : N ≠ 0 := Algebra.norm_ne_zero_iff.mpr x.ne_zero
  change (N / |N|) / N ^ k = 1 / |N| ^ k
  rcases lt_or_gt_of_ne hN with hneg | hpos
  · rw [abs_of_neg hneg, hk.neg_pow]
    field_simp
  · rw [abs_of_pos hpos, div_self hN]

/-- The high odd weight horizontal contribution to (39) at s = 0, before
the prefactor Cλ. For γ ≠ 0 its sign, character, class-representative norm
and original field-norm denominator are retained on the left. -/
theorem hasSum_horizontal_odd (D : FIˣ) {α γ : F} (hγ : γ ≠ 0)
    {n : Ideal (𝓞 F)} (hn : n ≠ 0) (η : RayClassCharacter F n) {k : ℕ}
    (hk : Odd k) (hk' : 1 < k) :
    let h : α ≠ 0 ∨ γ ≠ 0 := Or.inr hγ
    let H := D / contentUnit D α γ h
    HasSum (fun p : HorizontalRow (cuspUnits n k) H ↦
      (((FractionalIdeal.absNorm (wideRep F p.val.1).val) ^ k *
        normSign ((originalFirst D h p : F)) / (Algebra.norm ℚ (coordinate p : F)) ^ k : ℚ) : ℂ) *
        η (integralElementIdeal (wideRep F p.val.1) (originalFirst D h p)))
      ((((normSign (-γ) / (FractionalIdeal.absNorm H.val) ^ k : ℚ) : ℂ) *
        η (cuspIdeal D h)) * (idealCoefficientLSeries η k * ((cuspUnits n k).index : ℂ))) := by
  intro h H
  apply HasSum.congr_fun ((hasSum_rowIdeal hn η k H (s := (k : ℂ)) (by exact_mod_cast hk')).mul_left _)
  intro p
  have hs : normSign (originalFirst D h p : F) = normSign (-γ) * normSign (coordinate p : F) := by
    change normSign (-((coordinate p : F) * γ)) = _
    rw [show -((coordinate p : F) * γ) = -γ * (coordinate p : F) by ring, normSign_mul]
  have hscalar : (FractionalIdeal.absNorm (wideRep F p.val.1).val) ^ k *
      normSign (originalFirst D h p : F) / (Algebra.norm ℚ (coordinate p : F)) ^ k =
      (normSign (-γ) / (FractionalIdeal.absNorm H.val) ^ k) / (Ideal.absNorm (rowIdeal p).val : ℚ)^k := by
    rw [hs, mul_div_assoc, mul_div_assoc, sign_div_norm_pow _ hk, coordinate_norm]
    have hr := FractionalIdeal.absNorm_eq_zero_iff.not.mpr (wideRep F p.val.1).ne_zero
    simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
    field_simp
  rw [hscalar, originalFirst_ideal, η.map_mul', Complex.cpow_neg, Complex.cpow_natCast]
  push_cast
  ring

open DedekindZetaZeroFree.AbelianQuotient ClassFieldTheory

/-- At finite modulus one every nonzero fractional ideal has a narrow ray class. -/
def unitLevelClass (F : Type) [Field F] [NumberField F] :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ →* RayIdealClass F 1 one_ne_zero :=
  let μ := narrowIdealModulus F 1 one_ne_zero
  let j : (FractionalIdeal (𝓞 F)⁰ F)ˣ →* rayClassPrimeToIdeals μ :=
    (MonoidHom.id _).codRestrict _ fun _ v hv ↦ by
      have hv' := Finsupp.mem_support_iff.mp hv
      simp [μ, narrowIdealModulus_finitePart] at hv'
  (QuotientGroup.mk' _).comp j

theorem unitLevelClass_integral (ψ : RayIdealClass F 1 one_ne_zero →* ℂˣ) (a : NId) :
    (ψ (unitLevelClass F (FractionalIdeal.mk0 F a)) : ℂ) =
      rayCharacterOfGroupCharacter F 1 one_ne_zero ψ a.val := by
  rw [rayCharacterOfGroupCharacter_apply, rayIdealClass_eq_some F 1 one_ne_zero _
    (mem_nonZeroDivisors_iff_ne_zero.mp a.property) (by simp [Ideal.one_eq_top])]
  rfl

/-- Equation (30) at γ = 0 and finite modulus one. The hypothesis on
principal ideals is the infinity type of the totally odd unramified
character. Its value on H = D/B gives the exceptional cusp factor. -/
theorem hasSum_horizontal_unitLevel (ψ : RayIdealClass F 1 one_ne_zero →* ℂˣ)
    (hodd : ∀ v : Fˣ, (ψ (unitLevelClass F (toPrincipalIdeal (𝓞 F) F v)) : ℂ) =
      (normSign (v : F) : ℂ))
    (H : FIˣ) {k : ℕ} (hk : Odd k) (hk' : 1 < k) :
    let η := rayCharacterOfGroupCharacter F 1 one_ne_zero ψ
    HasSum (fun p : HorizontalRow (cuspUnits 1 k) H ↦
      ((((FractionalIdeal.absNorm (wideRep F p.val.1).val) ^ k /
        (Algebra.norm ℚ (coordinate p : F)) ^ k : ℚ) : ℂ)) *
        (ψ (unitLevelClass F (wideRep F p.val.1)⁻¹) : ℂ))
      ((((ψ (unitLevelClass F H) : ℂ) / (FractionalIdeal.absNorm H.val : ℂ)^k)) *
        (idealCoefficientLSeries η k * ((cuspUnits (1 : Ideal (𝓞 F)) k).index : ℂ))) := by
  intro η
  apply HasSum.congr_fun ((hasSum_rowIdeal one_ne_zero η k H (s := (k : ℂ))
    (by exact_mod_cast hk')).mul_left _)
  intro p
  let r := wideRep F p.val.1
  let v := coordinate p
  let χ := ψ.comp (unitLevelClass F)
  have hchar : χ (FractionalIdeal.mk0 F (rowIdeal p)) * χ H =
      χ (toPrincipalIdeal (𝓞 F) F v) * χ r⁻¹ := by
    rw [coordinate_span, ← rowIdeal_spec]
    simp [r, map_mul, mul_comm, mul_left_comm, mul_assoc]
  have hc := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hchar
  simp only [Units.val_mul] at hc
  change (ψ (unitLevelClass F (FractionalIdeal.mk0 F (rowIdeal p))) : ℂ) *
      (χ H : ℂ) = (ψ (unitLevelClass F (toPrincipalIdeal (𝓞 F) F v)) : ℂ) *
      (χ r⁻¹ : ℂ) at hc
  rw [unitLevelClass_integral, hodd] at hc
  have hscalar : FractionalIdeal.absNorm r.val ^ k / (Algebra.norm ℚ (v : F)) ^ k =
      normSign (v : F) / ((FractionalIdeal.absNorm H.val) ^ k * (Ideal.absNorm (rowIdeal p).val : ℚ)^k) := by
    have hsq : normSign (v : F) * normSign (v : F) = 1 := by
      have hn : Algebra.norm ℚ (v : F) ≠ 0 := Algebra.norm_ne_zero_iff.mpr v.ne_zero
      dsimp [normSign]
      rw [div_mul_div_comm, abs_mul_abs_self, div_self (mul_ne_zero hn hn)]
    have hs := congrArg (fun a : ℚ ↦ normSign (v : F) * a) (sign_div_norm_pow v hk)
    simp only [← mul_div_assoc, hsq, mul_one] at hs
    rw [div_eq_mul_one_div, hs]
    change _ = normSign (coordinate p : F) / _
    rw [coordinate_norm, mul_pow, mul_pow]
    have hr := FractionalIdeal.absNorm_eq_zero_iff.not.mpr r.ne_zero
    change FractionalIdeal.absNorm r.val ^ k * _ = _
    field_simp
    rfl
  rw [hscalar, Complex.cpow_neg, Complex.cpow_natCast]
  push_cast
  change η (rowIdeal p).val * (χ H : ℂ) = _ at hc
  change (normSign (v : F) : ℂ) / (_ * _) * (χ r⁻¹ : ℂ) =
    (χ H : ℂ) / _ * (η (rowIdeal p).val * _)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  linear_combination -((FractionalIdeal.absNorm H.val : ℂ)^k)⁻¹ *
    ((Ideal.absNorm (rowIdeal p).val : ℂ)^k)⁻¹ * hc

end New.BrumerStark.EisensteinCusp
