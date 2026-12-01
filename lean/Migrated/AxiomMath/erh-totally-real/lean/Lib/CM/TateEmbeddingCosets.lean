import Lib.CM.TateHalfTransfer
import Mathlib.GroupTheory.Transfer

/-! # Transfer on the embedding cosets of a CM field

Tate's product over all embeddings is the ordinary group-theoretic transfer
to the absolute Galois group of the embedded field (Milne, CM, 10.6). -/

noncomputable section
open NumberField Finset QuotientGroup Subgroup
open scoped Classical Pointwise
namespace New.CMType
variable (E : Type) [Field E] [CMType E] [Algebra E Ω]
local notation "M" => E →ₐ[ℚ] Ω
local notation "G" => Gal(Ω/ℚ)

/-- The subgroup of absolute automorphisms fixing the specified embedding of E. -/
def tateFixer : Subgroup G where
  carrier := {g | ∀ x : E, g (algebraMap E Ω x) = algebraMap E Ω x}
  one_mem' _ := rfl
  mul_mem' hg hh x := by rw [AlgEquiv.mul_apply, hh, hg]
  inv_mem' {g} hg x := g.symm_apply_eq.mpr (hg x).symm

local notation "H" => tateFixer E

/-- Restriction of scalars identifies the fixer with the absolute Galois group over E. -/
def tateFixerEquiv : H ≃* Gal(Ω/E) where
  toFun g := { g.val with commutes' := g.prop }
  invFun g := ⟨g.restrictScalars ℚ, g.commutes⟩
  map_mul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev atBase (g : G) : M := g.toAlgHom.comp (IsScalarTower.toAlgHom ℚ E Ω)

private theorem coset_eq_iff (g h : G) :
    (g : G ⧸ H) = h ↔ atBase E g = atBase E h := by
  rw [Quotient.eq'', QuotientGroup.leftRel_apply]
  constructor
  · intro hg
    exact AlgHom.ext fun x ↦ ((g.symm_apply_eq.mp (hg x))).symm
  · intro he x
    apply g.symm_apply_eq.mpr
    exact (DFunLike.congr_fun he x).symm

/-- Left cosets of the actual fixer, indexed by the restrictions to E. -/
def tateCosetEquiv : G ⧸ H ≃ M where
  toFun q := Quotient.liftOn' q (atBase E) fun g h he ↦ (coset_eq_iff E g h).mp (Quotient.sound' he)
  invFun ρ := QuotientGroup.mk (tateLift E ρ)
  left_inv := fun q ↦ Quotient.inductionOn' q fun g ↦
    (coset_eq_iff E _ g).mpr (AlgHom.ext (tateLift_on E _))
  right_inv ρ := AlgHom.ext (tateLift_on E ρ)

instance : (tateFixer E).FiniteIndex := by
  have : Finite (G ⧸ H) := Finite.of_equiv M (tateCosetEquiv E).symm
  exact Subgroup.finiteIndex_of_finite_quotient

theorem tateCosetEquiv_smul (g : G) (q : G ⧸ H) :
    tateCosetEquiv E (g • q) = tateAction E g (tateCosetEquiv E q) :=
  Quotient.inductionOn' q fun _ ↦ rfl

private theorem liftAtCoset_coe (w : TateLiftSystem E) (q : G ⧸ H) :
    (w.lift (tateCosetEquiv E q) : G ⧸ H) = q :=
  Quotient.inductionOn' q fun g ↦ (coset_eq_iff E _ g).mpr (AlgHom.ext (w.on_base _))

private def liftTransversal (w : TateLiftSystem E) : (tateFixer E).LeftTransversal :=
  ⟨_, Subgroup.isComplement_range_left (liftAtCoset_coe E w)⟩

private theorem liftTransversal_rep (w : TateLiftSystem E) (q : G ⧸ H) :
    ((liftTransversal E w).prop.leftQuotientEquiv q : G) = w.lift (tateCosetEquiv E q) :=
  IsComplement.leftQuotientEquiv_apply (liftAtCoset_coe E w) q

/-- The ordinary Verlagerung from the absolute Galois group of ℚ to the abelianized
absolute Galois group of the specified copy of E. -/
def tateTransfer : G →* TopologicalAbelianization Gal(Ω/E) :=
  MonoidHom.transfer ((QuotientGroup.mk' _).comp (tateFixerEquiv E).toMonoidHom)

/-- Full product formula with any coherent representatives, on the actual group transfer. -/
theorem tateTransfer_eq_product (w : TateLiftSystem E) (g : G) :
    tateTransfer E g = w.product univ g := by
  let T := liftTransversal E w
  let := (tateFixer E).fintypeQuotientOfFiniteIndex
  rw [tateTransfer, MonoidHom.transfer_def _ T, Subgroup.leftTransversals.diff]
  refine Fintype.prod_equiv ((tateCosetEquiv E).trans (tatePerm E g.symm)) _ _ (fun q ↦ ?_)
  apply congrArg QuotientGroup.mk
  ext x
  change ((T.prop.leftQuotientEquiv q : G)).symm (((g • T).prop.leftQuotientEquiv q : G) x) =
    (w.lift (tateAction E g (tateAction E g.symm (tateCosetEquiv E q)))).symm
      (g (w.lift (tateAction E g.symm (tateCosetEquiv E q)) x))
  rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, liftTransversal_rep,
    liftTransversal_rep, tateCosetEquiv_smul]
  have he : tateAction E g (tateAction E g.symm (tateCosetEquiv E q)) = tateCosetEquiv E q :=
    (tatePerm E g).right_inv _
  rw [he]
  rfl

end New.CMType
