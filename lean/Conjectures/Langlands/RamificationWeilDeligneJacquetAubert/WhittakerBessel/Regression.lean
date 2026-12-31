
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.WhittakerBessel.StandardS3
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.WhittakerBessel.BesselConvolution
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.WhittakerBessel.MackeyTwoChar
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.WhittakerBessel.ModFour

/-! Regressions for S₃ ≃ GL₂(𝔽₂), in its permutation model on three letters.
Use the sign on U = ⟨(01)⟩, and also the trivial weight for the Mackey test.
The imported mod-four regression exercises the non-field Gauss theorem. -/


noncomputable section
namespace LFInfra.WhittakerBessel.S3

open scoped Classical
open Mackey

def U : Subgroup Sym where
  carrier := {a | a = 1 ∨ a = s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [s, Equiv.swap_mul_self]
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp [s]

def u : U := ⟨s, Or.inr rfl⟩

lemma u_ne : u ≠ 1 := fun he => (show s ≠ (1 : Sym) by decide) (congrArg Subtype.val he)

lemma enumerate : (Finset.univ : Finset U) = {1, u} := by
  ext a
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact Or.imp Subtype.ext Subtype.ext a.prop

theorem card_U : Fintype.card U = 2 := by
  rw [← Finset.card_univ, enumerate, Finset.card_pair (Ne.symm u_ne)]

def ψ : U →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (Equiv.Perm.sign.comp U.subtype)

lemma sign_u : (ψ u : ℂ) = -1 := by
  change ((↑(Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1)) : ℤ) : ℂ) = -1
  rw [Equiv.Perm.sign_swap (by decide)]
  norm_num

def coeff : Plane →ₗ[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • (LinearMap.fst ℂ ℂ ℂ - LinearMap.snd ℂ ℂ ℂ)

/-- The sign projector sends (x,y) to ((x−y)/2,(y−x)/2). -/
theorem sign_projection : projection standard ψ = coeff.smulRight root := by
  rw [projection, card_U, enumerate, Finset.sum_pair (Ne.symm u_ne), map_one ψ, Units.val_one,
    sign_u, inv_neg, inv_one, Subgroup.coe_one, map_one, show (u : Sym) = s from rfl]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, standard_s,
    LinearMap.smulRight_apply, coeff, LinearMap.sub_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, root]
  ext <;> simp <;> ring

theorem sign_multiplicity : MultiplicityOne standard ψ := by
  have ht := (isProj_projection standard ψ).trace
  rw [sign_projection, LinearMap.trace_smulRight] at ht
  have e : coeff root = 1 := by norm_num [coeff, root]
  unfold MultiplicityOne
  rw [sign_projection]
  exact_mod_cast ht.symm.trans e

theorem bessel_formula (g : Sym) : bessel standard ψ g = coeff (standard g root) := by
  rw [bessel, sign_projection, trace_mul_rank_one]

theorem bessel_values : bessel standard ψ 1 = 1 ∧ bessel standard ψ s = -1 ∧
    bessel standard ψ t = 1 / 2 := by
  refine ⟨bessel_one _ _ sign_multiplicity, ?_, ?_⟩
  · rw [bessel_formula, standard_s]
    norm_num [coeff, root]
  · rw [bessel_formula, standard_t]
    norm_num [coeff, root]

theorem convolution (g h : Sym) :
    (∑ x : Sym, bessel standard ψ (g * x⁻¹) * bessel standard ψ (x * h)) =
      3 * bessel standard ψ (g * h) := by
  have := irreducible
  rw [bessel_convolution, order, dimension]
  norm_num

theorem convolution_at_t :
    (∑ x : Sym, bessel standard ψ (t * x⁻¹) * bessel standard ψ x) = 3 / 2 := by
  simpa [bessel_values.2.2, div_eq_mul_inv] using convolution t 1

def trivialRep := Representation.trivial ℂ Sym ℂ

theorem trivial_irreducible : Representation.IsIrreducible trivialRep := by
  have : Nontrivial (Subrepresentation trivialRep) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ ℂ)
      (congrArg Subrepresentation.toSubmodule h)⟩
  refine ⟨fun W => ?_⟩
  exact (IsSimpleOrder.eq_bot_or_eq_top W.toSubmodule).imp
    (fun h => Subrepresentation.toSubmodule_injective h)
    (fun h => Subrepresentation.toSubmodule_injective h)

theorem trivial_weight : MultiplicityOne trivialRep (1 : U →* ℂˣ) := by
  have e : projection trivialRep (1 : U →* ℂˣ) = 1 := by
    refine LinearMap.ext fun v => projection_fixes _ _ v ?_
    intro a
    simp [trivialRep]
  unfold MultiplicityOne
  rw [e, Module.End.one_eq_id, LinearMap.range_id, finrank_top, Module.finrank_self]

theorem orthogonality (g h : Sym) :
    (∑ x : Sym, bessel standard ψ (g * x⁻¹) *
      bessel trivialRep (1 : U →* ℂˣ) (x * h)) = 0 := by
  have := irreducible
  have := trivial_irreducible
  refine bessel_cross _ _ _ _ ⟨fun e => ?_⟩ g h
  have eq := e.toLinearEquiv.finrank_eq
  rw [dimension, Module.finrank_self] at eq
  contradiction

theorem incompatible : ¬ Compatible ψ (1 : U →* ℂˣ) 1 := by
  intro hc
  have he := hc u u (by simp)
  have e := sign_u
  rw [he, MonoidHom.one_apply, Units.val_one] at e
  norm_num at e

theorem small_intersection : intersection U U t = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a ha
  obtain ⟨h, hj⟩ := (mem_intersection U U t _).mp ha
  rcases (show a = 1 ∨ a = s from h) with e | rfl
  · exact e
  · exact False.elim ((show ¬ (t⁻¹ * s * t = 1 ∨ t⁻¹ * s * t = s) by decide) hj)

theorem compatible : Compatible ψ (1 : U →* ℂˣ) t := by
  rw [compatible_iff_intersection]
  intro a
  have ha : (a : Sym) = 1 := (Subgroup.eq_bot_iff_forall _).mp small_intersection a a.prop
  exact (congrArg ψ (Subtype.ext ha)).trans (map_one ψ)

theorem mackey_test : ∃ f : space ψ (1 : U →* ℂˣ), f.val 1 = 0 ∧ f.val t = 1 ∧
    (∑ x : DoubleCoset.doubleCoset t U U, ‖f.val x‖ ^ 2) = 4 := by
  obtain ⟨k, hk⟩ := (compatible_iff_nonzero _ _ _).mp compatible
  let f := (k.val t)⁻¹ • k
  have ht : f.val t = 1 := inv_mul_cancel₀ hk
  refine ⟨f, by_contra fun hn => incompatible (compatible_of_ne_zero f _ hn), ht, ?_⟩
  rw [counting_norm _ _ _ _ ht, small_intersection, Subgroup.card_bot,
    Nat.card_eq_fintype_card, card_U]
  norm_num

end LFInfra.WhittakerBessel.S3
