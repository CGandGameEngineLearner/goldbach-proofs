import Lib.CM.TateFrobeniusCycles
import Lib.CM.TateSplittingArtin

/-! # Cycle formula for the reflex-field half-transfer

An automorphism fixing the reflex field permutes the selected embeddings.
In the product defining the half-transfer each selected cycle telescopes
to the first return at its representative. -/

noncomputable section
open NumberField Finset Subgroup MulAction
open scoped Classical
namespace New.CMType
variable (E : Type) [Field E] [CMType E] [Algebra E Ω]
local notation "G" => Gal(Ω/ℚ)
local notation "M" => E →ₐ[ℚ] Ω
local notation "Q" => G ⧸ tateFixer E
local notation "L" => galoisClosureC E
local notation "R" => reflexField E

local instance : Algebra L Ω := tateSplittingAlgebra E
/-- The reflex field inside the same fixed algebraic closure as the splitting field. -/
abbrev tateReflexAlgebra : Algebra R Ω := ((algebraMap L Ω).comp (algebraMap R L)).toAlgebra
local instance : Algebra R Ω := tateReflexAlgebra E
local instance : IsScalarTower ℚ R Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

omit [Algebra E Ω] in
/-- Absolute marked embeddings are precisely the image of the finite splitting-field type. -/
private theorem mem_marks_at_splitting (i : E →ₐ[ℚ] L) :
    (IsScalarTower.toAlgHom ℚ L Ω).comp i ∈ tateMarks E ↔ i ∈ marks E := by
  let ρ := (IsScalarTower.toAlgHom ℚ L Ω).comp i
  have hi (x : E) : isComplexConj_cmConj.choose (ρ x) = (i x : ℂ) :=
    tateComplexLift_on (galoisClosureC E).val (i x)
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (tateMarkEquiv E).surjective ⟨ρ,h⟩
    refine ⟨v,AlgHom.ext fun x ↦ ?_⟩
    have hx := DFunLike.congr_fun (congrArg Subtype.val hv) x
    apply Subtype.ext
    exact (tateComplexLift_on (Φ v).toRatAlgHom x).symm.trans
      ((congrArg isComplexConj_cmConj.choose hx).trans (hi x))
  · rintro ⟨v,rfl⟩
    have hρ : ρ = (tateMarkEquiv E v).val := by
      apply AlgHom.ext
      intro x
      apply isComplexConj_cmConj.choose.injective
      exact (hi x).trans (tateComplexLift_on (Φ v).toRatAlgHom x).symm
    change ρ ∈ tateMarks E
    rw [hρ]
    exact (tateMarkEquiv E v).prop

omit [Algebra E Ω] in
/-- Fixing the reflex field preserves exactly the Tate marks used by the arithmetic class. -/
theorem tateMarks_stable_reflex (g : Gal(Ω/R)) (ρ : M) :
    tateAction E (g.toRingEquiv.toRatAlgEquiv) ρ ∈ tateMarks E ↔ ρ ∈ tateMarks E := by
  let s := g.toRingEquiv.toRatAlgEquiv
  let t := s.restrictNormal L
  have ht : t ∈ (reflexField E).fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    apply (algebraMap L Ω).injective
    refine (s.restrictNormal_commutes L x).trans ?_
    let y : R := ⟨x,hx⟩
    have hxy : algebraMap R Ω y = algebraMap L Ω x := rfl
    rw [← hxy]
    exact g.commutes y
  change t ∈ (IntermediateField.fixedField (reflexStabilizer E)).fixingSubgroup at ht
  rw [IntermediateField.fixingSubgroup_fixedField] at ht
  let i := toGaloisClosureC E (isComplexConj_cmConj.choose.comp ρ.toRingHom)
  have hρ : (IsScalarTower.toAlgHom ℚ L Ω).comp i = ρ := by
    apply AlgHom.ext
    intro x
    apply isComplexConj_cmConj.choose.injective
    exact tateComplexLift_on (galoisClosureC E).val (i x)
  rw [← hρ, mem_marks_at_splitting]
  have he : tateAction E s ((IsScalarTower.toAlgHom ℚ L Ω).comp i) =
      (IsScalarTower.toAlgHom ℚ L Ω).comp (t.toAlgHom.comp i) :=
    AlgHom.ext fun x ↦ (s.restrictNormal_commutes L (i x)).symm
  rw [he, mem_marks_at_splitting]
  exact ht i

namespace TateLiftSystem
variable {E} (w : TateLiftSystem E)
private theorem finEquiv_val (n : ℕ) [NeZero n] (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rfl

private theorem correction_pow (g : G) (ρ : M) (n : ℕ) :
    QuotientGroup.mk (w.correction w (g^n) ρ) =
      ∏ i ∈ range n, (QuotientGroup.mk (w.correction w g (tateAction E (g^i) ρ)) : TopologicalAbelianization Gal(Ω/E)) := by
  induction n with
  | zero =>
    simp only [pow_zero, range_zero, prod_empty]
    have h : w.correction w 1 ρ = 1 := by
      ext x
      change (w.lift (tateAction E 1 ρ)).symm (w.lift ρ x) = x
      rw [tateAction_one,AlgEquiv.symm_apply_apply]
    rw [h,QuotientGroup.mk_one]
  | succ n ih =>
    rw [pow_succ',w.correction_mul w w,QuotientGroup.mk_mul,ih,prod_range_succ_comm]

/-- The selected product over embedding cosets, factored into its return maps. -/
theorem product_over_marked_cycles (g : G)
    (hg : ∀ ρ : M, tateAction E g ρ ∈ tateMarks E ↔ ρ ∈ tateMarks E) :
    let O := orbitRel.Quotient (zpowers g) Q
    let _ := Fintype.ofFinite O
    w.product (tateMarks E) g = ∏ o : O,
      if tateCosetEquiv E o.out ∈ tateMarks E then
        (QuotientGroup.mk (w.correction w (g ^ Function.minimalPeriod (g • ·) o.out)
          (tateCosetEquiv E o.out)) : TopologicalAbelianization Gal(Ω/E)) else 1 := by
  let O := orbitRel.Quotient (zpowers g) Q
  let _ := Fintype.ofFinite O
  let _ := (tateFixer E).fintypeQuotientOfFiniteIndex
  let d (q : Q) := Function.minimalPeriod (g • ·) q
  let h (q : Q) : TopologicalAbelianization Gal(Ω/E) :=
    if tateCosetEquiv E q ∈ tateMarks E then QuotientGroup.mk (w.correction w g (tateCosetEquiv E q)) else 1
  have hpow (i : ℕ) (q : Q) : tateCosetEquiv E (g^i • q) ∈ tateMarks E ↔ tateCosetEquiv E q ∈ tateMarks E := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',mul_smul,tateCosetEquiv_smul,hg,ih]
  have hfull : w.product (tateMarks E) g = ∏ q : Q, h q := by
    unfold product
    let f (ρ : M) : TopologicalAbelianization Gal(Ω/E) :=
      if ρ ∈ tateMarks E then QuotientGroup.mk (w.correction w g ρ) else 1
    have H : ∏ ρ : M, f ρ = ∏ ρ ∈ tateMarks E, QuotientGroup.mk (w.correction w g ρ) := by
      simp only [f, Finset.prod_ite_mem, univ_inter]
    exact H.symm.trans ((tateCosetEquiv E).prod_comp f).symm
  rw [hfull, ← (quotientEquivSigmaZMod (tateFixer E) g).symm.prod_comp h, Fintype.prod_sigma]
  apply prod_congr rfl
  intro o _
  have : NeZero (d o.out) := inferInstanceAs (NeZero (Function.minimalPeriod (g • ·) o.out))
  let e : Fin (d o.out) ≃ ZMod (d o.out) := (ZMod.finEquiv (d o.out)).toEquiv
  have val_e (i : Fin (d o.out)) : (e i).val = i.val := finEquiv_val _ i
  erw [← e.prod_comp]
  have hq (i : Fin (d o.out)) : (quotientEquivSigmaZMod (tateFixer E) g).symm ⟨o,e i⟩ =
      g^i.val • o.out := by
    rw [quotientEquivSigmaZMod_symm_apply,ZMod.cast_eq_val,val_e,zpow_natCast]
  simp only [hq,h,tateCosetEquiv_smul] 
  by_cases hm : tateCosetEquiv E o.out ∈ tateMarks E
  · rw [ite_eq_left hm,correction_pow,← Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl
    intro i _
    exact ite_eq_left (by rw [← tateCosetEquiv_smul]; exact (hpow i.val o.out).mpr hm)
  · rw [ite_eq_right hm]
    apply prod_eq_one
    intro i _
    exact ite_eq_right (by rw [← tateCosetEquiv_smul]; exact fun hh ↦ hm ((hpow i.val o.out).mp hh))

end TateLiftSystem
end New.CMType
