import Lib.GaloisRep.Main.SelmerModules
import Lib.CM.ReflexField

/-! # Tate's half-transfer on the marked CM type

Choose an extension of each marked embedding to the absolute Galois group
and extend the other half by complex conjugation. The correction at a
marked embedding fixes the initial copy of the field and hence has a
class in its abelianized absolute Galois group (Milne, CM, §10). -/

noncomputable section
open NumberField Finset QuotientGroup
open scoped Classical
namespace New.CMType
variable (E : Type) [Field E] [CMType E]
local notation "M" => E →ₐ[ℚ] Ω
local notation "G" => Gal(Ω/ℚ)

private abbrev reading (ρ : M) := isComplexConj_cmConj.choose.comp ρ.toRingHom

/-- The given complex CM type read in the fixed algebraic closure. -/
def tateMarks : Finset (E →ₐ[ℚ] Ω) :=
  univ.filter fun ρ ↦ reading E ρ = Φ (InfinitePlace.mk (reading E ρ))

/-- Postcomposition on embeddings by an absolute automorphism. -/
abbrev tateAction (g : G) (ρ : M) := g.toAlgHom.comp ρ

@[simp] theorem tateAction_one (ρ : M) : tateAction E 1 ρ = ρ := AlgHom.ext fun _ ↦ rfl

/-- Permutation of the embeddings induced by the automorphism. -/
def tatePerm (g : G) : Equiv.Perm M where
  toFun := tateAction E g
  invFun := tateAction E g.symm
  left_inv ρ := AlgHom.ext fun x ↦ g.symm_apply_apply (ρ x)
  right_inv ρ := AlgHom.ext fun x ↦ g.apply_symm_apply (ρ x)

private theorem flip_flip (ρ : M) : tateAction E cmConj (tateAction E cmConj ρ) = ρ :=
  AlgHom.ext fun x ↦ cmConj_cmConj (ρ x)

/-- At every embedding of a CM field, absolute conjugation induces its intrinsic involution. -/
theorem tateEmbedding_star (ρ : M) (x : E) : cmConj (ρ x) = ρ (star x) := by
  apply isComplexConj_cmConj.choose.injective
  exact (isComplexConj_cmConj.choose_spec (ρ x)).trans (map_star_complex (reading E ρ) x).symm

theorem tateAction_conjugate (g : G) (ρ : M) :
    tateAction E g (tateAction E cmConj ρ) = tateAction E cmConj (tateAction E g ρ) := by
  ext x
  exact (congrArg g (tateEmbedding_star E ρ x)).trans (tateEmbedding_star E (tateAction E g ρ) x).symm

private theorem reading_flip (ρ : M) :
    reading E (tateAction E cmConj ρ) = ComplexEmbedding.conjugate (reading E ρ) :=
  RingHom.ext fun x ↦ isComplexConj_cmConj.choose_spec (ρ x)

theorem mem_tateMarks_conjugate (ρ : M) :
    tateAction E cmConj ρ ∈ tateMarks E ↔ ρ ∉ tateMarks E := by
  simp only [tateMarks,mem_filter,mem_univ,true_and,reading_flip,InfinitePlace.mk_conjugate_eq]
  have hne : ComplexEmbedding.conjugate (reading E ρ) ≠ reading E ρ :=
    IsTotallyComplex.complexEmbedding_not_isReal _
  have hor := InfinitePlace.mk_eq_iff.mp (mk_Φ (InfinitePlace.mk (reading E ρ))).symm
  exact ⟨fun h h' ↦ hne (h.trans h'.symm),fun hn ↦ hor.resolve_left hn⟩

private def markOf (ρ : M) : ↥(tateMarks E) :=
  if h : ρ ∈ tateMarks E then ⟨ρ,h⟩ else ⟨tateAction E cmConj ρ,(mem_tateMarks_conjugate E ρ).mpr h⟩

private theorem markOf_flip (ρ : M) :
    markOf E (tateAction E cmConj ρ) = markOf E ρ := by
  apply Subtype.ext
  by_cases h : ρ ∈ tateMarks E
  · have hn := (mem_tateMarks_conjugate E ρ).not.mpr (not_not.mpr h)
    simp [markOf, h, hn, flip_flip]
  · have hy := (mem_tateMarks_conjugate E ρ).mpr h
    simp [markOf, h, hy]

private theorem markOf_action (g : G) (ρ : M) :
    markOf E (tateAction E g (markOf E ρ).val) = markOf E (tateAction E g ρ) := by
  by_cases h : ρ ∈ tateMarks E
  · simp [markOf, h]
  · simp only [markOf, dite_eq_right h, tateAction_conjugate] at *
    exact markOf_flip E (tateAction E g ρ)

private def markPerm (g : G) : Equiv.Perm ↥(tateMarks E) where
  toFun ρ := markOf E (tateAction E g ρ.val)
  invFun ρ := markOf E (tateAction E g.symm ρ.val)
  left_inv ρ := by
    dsimp only
    rw [markOf_action, show tateAction E g.symm (tateAction E g ρ.val) = ρ.val from (tatePerm E g).left_inv _]
    simp [markOf, ρ.prop]
  right_inv ρ := by
    dsimp only
    rw [markOf_action, show tateAction E g (tateAction E g.symm ρ.val) = ρ.val from (tatePerm E g).right_inv _]
    simp [markOf, ρ.prop]

private theorem prod_invariant {A : Type*} [CommMonoid A] (f : M → A)
    (hf : ∀ ρ, f (tateAction E cmConj ρ) = f ρ) (g : G) :
    (∏ ρ ∈ tateMarks E, f (tateAction E g ρ)) = ∏ ρ ∈ tateMarks E, f ρ := by
  rw [← prod_coe_sort (tateMarks E) (fun ρ ↦ f (tateAction E g ρ)), ← prod_coe_sort (tateMarks E) f]
  apply Fintype.prod_equiv (markPerm E g)
  intro ρ
  change f _ = f (markOf E _).val
  by_cases h : tateAction E g ρ.val ∈ tateMarks E <;> simp [markOf, h, hf]

variable [Algebra E Ω]

private def rawLift (ρ : M) : G :=
  AlgEquiv.ofBijective (ρ.liftNormal Ω) (AlgHom.normal_bijective ℚ Ω Ω _)

private theorem rawLift_on (ρ : M) (x : E) :
    rawLift E ρ (algebraMap E Ω x) = ρ x := ρ.liftNormal_commutes Ω x

/-- A simultaneous system of lifts satisfying the conjugate-pair condition. -/
def tateLift (ρ : M) : G := if ρ ∈ tateMarks E then rawLift E ρ else cmConj * rawLift E (tateAction E cmConj ρ)

theorem tateLift_on (ρ : M) (x : E) : tateLift E ρ (algebraMap E Ω x) = ρ x := by
  unfold tateLift
  split
  · exact rawLift_on E ρ x
  · rw [AlgEquiv.mul_apply,rawLift_on]
    exact cmConj_cmConj _

theorem tateLift_conjugate (ρ : M) :
    tateLift E (tateAction E cmConj ρ) = cmConj * tateLift E ρ := by
  by_cases h : ρ ∈ tateMarks E
  · have hn := (mem_tateMarks_conjugate E ρ).not.mpr (not_not.mpr h)
    simp [tateLift, h, hn, flip_flip]
  · have hy := (mem_tateMarks_conjugate E ρ).mpr h
    simp [tateLift, h, hy, ← mul_assoc, isComplexConj_cmConj.mul_self]

/-- A representative of every embedding, with conjugate representatives on conjugate pairs. -/
structure TateLiftSystem where
  lift : M → G
  on_base (ρ : M) (x : E) : lift ρ (algebraMap E Ω x) = ρ x
  conjugate (ρ : M) : lift (tateAction E cmConj ρ) = cmConj * lift ρ

/-- The lift system obtained by extending the actual marked embeddings. -/
def tateSystem : TateLiftSystem E := ⟨tateLift E, tateLift_on E, tateLift_conjugate E⟩

namespace TateLiftSystem
variable {E} (v w : TateLiftSystem E)

/-- The E-linear correction between a source lift and a transported target lift. -/
def correction (g : G) (ρ : M) : Gal(Ω/E) :=
  { (v.lift (tateAction E g ρ)).symm * g * w.lift ρ with
    commutes' := fun x ↦ by
      change (v.lift (tateAction E g ρ)).symm (g (w.lift ρ (algebraMap E Ω x))) = _
      rw [w.on_base]
      exact (v.lift (tateAction E g ρ)).symm_apply_eq.mpr (v.on_base (tateAction E g ρ) x).symm }

/-- Corrections compose along each actual transported embedding. -/
theorem correction_mul (u : TateLiftSystem E) (g h : G) (ρ : M) :
    v.correction u (g*h) ρ = v.correction w g (tateAction E h ρ) * w.correction u h ρ := by
  ext x
  change (v.lift (tateAction E g (tateAction E h ρ))).symm (g (h (u.lift ρ x))) =
    (v.lift (tateAction E g (tateAction E h ρ))).symm
      (g ((w.lift (tateAction E h ρ)) ((w.lift (tateAction E h ρ)).symm (h (u.lift ρ x)))))
  rw [AlgEquiv.apply_symm_apply]

private theorem correction_one_flip (ρ : M) :
    v.correction w 1 (tateAction E cmConj ρ) = v.correction w 1 ρ := by
  ext x
  change (v.lift (tateAction E cmConj ρ)).symm (w.lift (tateAction E cmConj ρ) x) =
    (v.lift ρ).symm (w.lift ρ x)
  rw [v.conjugate, w.conjugate]
  exact ((cmConj * v.lift ρ).symm_apply_eq).mpr
    (by simp only [AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply])

/-- Product for a finite set of embeddings, permitting a transported CM type. -/
def product (S : Finset M) (g : G) : TopologicalAbelianization Gal(Ω/E) :=
  ∏ ρ ∈ S, QuotientGroup.mk (w.correction w g ρ)

theorem product_mul (S : Finset M) (g h : G) :
    w.product S (g*h) = w.product (S.map (tatePerm E h).toEmbedding) g * w.product S h := by
  simp only [product, Finset.prod_map, correction_mul (w := w) (g := g) (h := h), QuotientGroup.mk_mul,
    Finset.prod_mul_distrib]
  rfl

theorem product_cmConj (S : Finset M) : w.product S cmConj = 1 := by
  apply Finset.prod_eq_one
  intro ρ _
  suffices he : w.correction w cmConj ρ = 1 by rw [he, QuotientGroup.mk_one]
  ext x
  change (w.lift (tateAction E cmConj ρ)).symm (cmConj (w.lift ρ x)) = x
  rw [w.conjugate]
  exact (cmConj * w.lift ρ).symm_apply_apply x

end TateLiftSystem

/-- Milne 10.4. Changing all coherent lifts leaves the half-transfer unchanged. -/
theorem TateLiftSystem.product_marks_eq (v w : TateLiftSystem E) (g : G) :
    v.product (tateMarks E) g = w.product (tateMarks E) g := by
  let d (ρ : M) : TopologicalAbelianization Gal(Ω/E) := QuotientGroup.mk (v.correction w 1 ρ)
  have hd := prod_invariant E d (fun ρ ↦ congrArg QuotientGroup.mk (v.correction_one_flip w ρ)) g
  apply mul_right_cancel (b := ∏ ρ ∈ tateMarks E, d ρ)
  calc v.product (tateMarks E) g * _ =
        ∏ ρ ∈ tateMarks E, QuotientGroup.mk (v.correction w g ρ) := by
          rw [TateLiftSystem.product, ← prod_mul_distrib]
          apply prod_congr rfl
          intro ρ _
          simpa only [d, ← QuotientGroup.mk_mul, mul_one, tateAction_one] using
            congrArg (QuotientGroup.mk (s := (commutator Gal(Ω/E)).topologicalClosure))
              (v.correction_mul v w g 1 ρ).symm
       _ = (∏ ρ ∈ tateMarks E, d (tateAction E g ρ)) * w.product (tateMarks E) g := by
          rw [TateLiftSystem.product, ← prod_mul_distrib]
          apply prod_congr rfl
          intro ρ _
          simpa only [d, ← QuotientGroup.mk_mul, one_mul] using
            congrArg (QuotientGroup.mk (s := (commutator Gal(Ω/E)).topologicalClosure))
              (v.correction_mul w w 1 g ρ)
       _ = _ := by rw [hd, mul_comm]

/-- The Tate half-transfer for every absolute automorphism, including those moving the type. -/
def tateHalfTransfer (g : G) : TopologicalAbelianization Gal(Ω/E) :=
  (tateSystem E).product (tateMarks E) g

end New.CMType
