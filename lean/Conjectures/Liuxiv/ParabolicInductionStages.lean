import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Normalized induction in stages

This is the algebraic change of model used in liuxiv:2612.0205v2,
Propositions 5.7 and 7.6, Step 4. The two normalizing characters are
supplied separately. Their product on the inverse image of the inner
subgroup is the normalization for direct induction.

Evaluation at the identity of the intermediate group does not use
surjectivity. For its inverse we choose lifts of individual elements.
The normalized value is independent of the choice, even if the outer
character is nontrivial on the kernel.
-/

namespace Liuxiv.ParabolicInductionStages

variable {k : Type*} [CommRing k]

section Induction

variable {H L W : Type*} [Group H] [Group L] [AddCommGroup W] [Module k W]
  {P : Subgroup H} (pr : P →* L) (δ : P →* kˣ) (ρ : L →* Module.End k W)

/-- The normalized transformation rule on the left, with no topology imposed. -/
def indSpace : Submodule k (H → W) where
  carrier := {f | ∀ (p : P) (g : H), f (p.1 * g) = (δ p : k) • ρ (pr p) (f g)}
  zero_mem' := by
    intro p g
    simp
  add_mem' := by
    intro f f' hf hf' p g
    simp only [Pi.add_apply, hf p g, hf' p g, map_add, smul_add]
  smul_mem' := by
    intro a f hf p g
    simp only [Pi.smul_apply, hf p g, map_smul]
    exact smul_comm _ _ _

/-- Right translations preserve the transformation rule. -/
def rightTranslateRep : H →* Module.End k (indSpace pr δ ρ) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (x * g), fun p x => by
        change f.1 (p.1 * x * g) = _
        rw [mul_assoc]
        exact f.2 p (x * g)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.1 (mul_one x)
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.1 (mul_assoc x g h).symm

/-- Sections invariant under right translations by the level subgroup. -/
def fixedLevel (K : Subgroup H) : Submodule k (indSpace pr δ ρ) where
  carrier := {f | ∀ x ∈ K, rightTranslateRep pr δ ρ x f = f}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hf hg x hx => by rw [map_add, hf x hx, hg x hx]
  smul_mem' := fun _ _ hf x hx => by rw [map_smul, hf x hx]

end Induction

variable {G M T V : Type*} [Group G] [Group M] [Group T] [AddCommGroup V] [Module k V]
  {P : Subgroup G} (prM : P →* M)

section Subgroups

/-- The preimage of the inner subgroup, viewed as a subgroup of the ambient group. -/
def stageSubgroup (BM : Subgroup M) : Subgroup G :=
  (BM.comap prM).map P.subtype

/-- Inclusion of the composite subgroup into the outer subgroup. -/
def stageSubgroupToP (BM : Subgroup M) : stageSubgroup prM BM →* P :=
  Subgroup.inclusion (by
    rintro _ ⟨p, _, rfl⟩
    exact p.property)

/-- Projection to the inner subgroup. -/
def stageSubgroupToBM (BM : Subgroup M) : stageSubgroup prM BM →* BM :=
  (prM.comp (stageSubgroupToP prM BM)).codRestrict BM (by
    rintro ⟨_, p, hp, rfl⟩
    exact hp)

/-- The composite inducing homomorphism. -/
def stageProjT {BM : Subgroup M} (prT : BM →* T) : stageSubgroup prM BM →* T :=
  prT.comp (stageSubgroupToBM prM BM)

/-- The product of the two half-modulus characters on the composite subgroup. -/
def stageModulus (δP : P →* kˣ) {BM : Subgroup M} (δBM : BM →* kˣ) :
    stageSubgroup prM BM →* kˣ :=
  (δBM.comp (stageSubgroupToBM prM BM)) * (δP.comp (stageSubgroupToP prM BM))

theorem stageModulus_apply (δP : P →* kˣ) {BM : Subgroup M} (δBM : BM →* kˣ)
    (b : stageSubgroup prM BM) :
    stageModulus prM δP δBM b =
      δBM (stageSubgroupToBM prM BM b) * δP (stageSubgroupToP prM BM b) := rfl

end Subgroups

variable (hsurj : Function.Surjective prM) (δP : P →* kˣ) {BM : Subgroup M}
  (prT : BM →* T) (δBM : BM →* kˣ) (τ : T →* Module.End k V)

/-- Evaluate each inner section at the identity of the intermediate group. -/
def evalOneStage :
    indSpace prM δP (rightTranslateRep prT δBM τ) →ₗ[k]
      indSpace (stageProjT prM prT) (stageModulus prM δP δBM) τ where
  toFun u := ⟨fun g => (u.1 g).1 1, by
    intro b g
    let p := stageSubgroupToP prM BM b
    let m := stageSubgroupToBM prM BM b
    change (u.1 (p.1 * g)).1 1 = _
    rw [u.2 p g]
    change (δP p : k) • (u.1 g).1 (1 * m.1) =
      ((δBM m * δP p : kˣ) : k) • τ (prT m) ((u.1 g).1 1)
    have e := (u.1 g).2 m 1
    rw [mul_one] at e
    rw [one_mul, e, Units.val_mul, mul_smul, smul_comm]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Lifting

variable (f : indSpace (stageProjT prM prT) (stageModulus prM δP δBM) τ)

/-- Compare arbitrary lifts. The factor from the outer character on `p * q⁻¹`
cancels against the change in normalization from `q` to `p`. -/
private theorem compare_lifts (g : G) (b : BM) (p q : P)
    (hp : prM p = b.1 * prM q) :
    (((δP p)⁻¹ : kˣ) : k) • f.1 (p.1 * g) =
      (δBM b : k) • τ (prT b) ((((δP q)⁻¹ : kˣ) : k) • f.1 (q.1 * g)) := by
  have he : prM (p * q⁻¹) = b.1 := by
    rw [map_mul, map_inv, hp, mul_inv_cancel_right]
  have hm : p * q⁻¹ ∈ BM.comap prM := by
    change prM (p * q⁻¹) ∈ BM
    rw [he]
    exact b.2
  let a : stageSubgroup prM BM := ⟨(p * q⁻¹).1, p * q⁻¹, hm, rfl⟩
  have ha : stageSubgroupToBM prM BM a = b := Subtype.ext he
  have t := f.2 a (q.1 * g)
  change f.1 (p.1 * q.1⁻¹ * (q.1 * g)) =
    ((δBM (stageSubgroupToBM prM BM a) * δP (p * q⁻¹) : kˣ) : k) •
      τ (prT (stageSubgroupToBM prM BM a)) (f.1 (q.1 * g)) at t
  rw [mul_assoc, inv_mul_cancel_left, ha, map_mul, map_inv] at t
  rw [t, map_smul, ← mul_smul, ← mul_smul, ← Units.val_mul, ← Units.val_mul,
    mul_left_comm (δP p)⁻¹, inv_mul_cancel_left]

private noncomputable def liftValue (g : G) (m : M) : V :=
  let p := (hsurj m).choose
  (((δP p)⁻¹ : kˣ) : k) • f.1 (p.1 * g)

/-- The special case `b = 1` shows independence of the lift. -/
private theorem liftValue_proj (g : G) (p : P) :
    liftValue prM hsurj δP prT δBM τ f g (prM p) =
      (((δP p)⁻¹ : kˣ) : k) • f.1 (p.1 * g) := by
  have h := compare_lifts prM δP prT δBM τ f g 1 (hsurj (prM p)).choose p
    (by rw [Subgroup.coe_one, one_mul]; exact (hsurj (prM p)).choose_spec)
  rw [map_one δBM, map_one prT, map_one τ, Units.val_one, one_smul, one_apply_eq_self] at h
  exact h

private noncomputable def liftInner (g : G) : indSpace prT δBM τ :=
  ⟨liftValue prM hsurj δP prT δBM τ f g, by
    intro b m
    apply compare_lifts prM δP prT δBM τ f g b (hsurj (b.1 * m)).choose (hsurj m).choose
    rw [(hsurj (b.1 * m)).choose_spec, (hsurj m).choose_spec]⟩

/-- Recover a section in two stages using only surjectivity of the outer projection. -/
noncomputable def liftStage :
    indSpace (stageProjT prM prT) (stageModulus prM δP δBM) τ →ₗ[k]
      indSpace prM δP (rightTranslateRep prT δBM τ) where
  toFun F := ⟨liftInner prM hsurj δP prT δBM τ F, by
    intro p g
    apply Subtype.ext
    funext m
    obtain ⟨q, rfl⟩ := hsurj m
    change liftValue prM hsurj δP prT δBM τ F (p.1 * g) (prM q) =
      (δP p : k) • liftValue prM hsurj δP prT δBM τ F g (prM q * prM p)
    rw [← map_mul, liftValue_proj, liftValue_proj, Subgroup.coe_mul, mul_assoc,
      map_mul, mul_inv_rev, ← mul_smul, ← Units.val_mul, mul_inv_cancel_left]⟩
  map_add' F F' := by
    apply Subtype.ext
    funext g
    apply Subtype.ext
    funext m
    let p := (hsurj m).choose
    exact smul_add (((δP p)⁻¹ : kˣ) : k) (F.1 (p.1 * g)) (F'.1 (p.1 * g))
  map_smul' c F := by
    apply Subtype.ext
    funext g
    apply Subtype.ext
    funext m
    let p := (hsurj m).choose
    exact smul_comm (((δP p)⁻¹ : kˣ) : k) c (F.1 (p.1 * g))

theorem liftStage_apply_of_proj (g : G) (p : P) :
    ((liftStage prM hsurj δP prT δBM τ f).1 g).1 (prM p) =
      (((δP p)⁻¹ : kˣ) : k) • f.1 (p.1 * g) :=
  liftValue_proj prM hsurj δP prT δBM τ f g p

end Lifting

/-- Identification of the two models of normalized induction. -/
noncomputable def stagesEquiv :
    indSpace prM δP (rightTranslateRep prT δBM τ) ≃ₗ[k]
      indSpace (stageProjT prM prT) (stageModulus prM δP δBM) τ where
  __ := evalOneStage prM δP prT δBM τ
  invFun := liftStage prM hsurj δP prT δBM τ
  left_inv u := by
    apply Subtype.ext
    funext g
    apply Subtype.ext
    funext m
    obtain ⟨p, rfl⟩ := hsurj m
    rw [liftStage_apply_of_proj]
    change (((δP p)⁻¹ : kˣ) : k) • (u.1 (p.1 * g)).1 1 = _
    rw [u.2 p g]
    change (((δP p)⁻¹ : kˣ) : k) • ((δP p : k) • (u.1 g).1 (1 * prM p)) = _
    rw [one_mul, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  right_inv f := by
    apply Subtype.ext
    funext g
    have h := liftStage_apply_of_proj prM hsurj δP prT δBM τ f g 1
    rw [map_one, map_one, inv_one, Units.val_one, one_smul, Subgroup.coe_one, one_mul] at h
    exact h

theorem stagesEquiv_rightTranslate (x : G) (u : indSpace prM δP (rightTranslateRep prT δBM τ)) :
    stagesEquiv prM hsurj δP prT δBM τ
        (rightTranslateRep prM δP (rightTranslateRep prT δBM τ) x u) =
      rightTranslateRep (stageProjT prM prT) (stageModulus prM δP δBM) τ x
        (stagesEquiv prM hsurj δP prT δBM τ u) := rfl

/-- The same equivalence restricts to right invariants at any level. -/
noncomputable def stagesFixedEquiv (K : Subgroup G) :
    fixedLevel prM δP (rightTranslateRep prT δBM τ) K ≃ₗ[k]
      fixedLevel (stageProjT prM prT) (stageModulus prM δP δBM) τ K := by
  let E := stagesEquiv prM hsurj δP prT δBM τ
  have h (u : indSpace prM δP (rightTranslateRep prT δBM τ)) :
      u ∈ fixedLevel prM δP (rightTranslateRep prT δBM τ) K ↔
        E u ∈ fixedLevel (stageProjT prM prT) (stageModulus prM δP δBM) τ K := by
    constructor
    · intro hu x hx
      exact (stagesEquiv_rightTranslate prM hsurj δP prT δBM τ x u).symm.trans
        (congrArg E (hu x hx))
    · intro hu x hx
      apply E.injective
      exact (stagesEquiv_rightTranslate prM hsurj δP prT δBM τ x u).trans (hu x hx)
  exact
    { toFun := fun u => ⟨E u, (h u).mp u.2⟩
      invFun := fun f => ⟨E.symm f, (h _).mpr (by rw [E.apply_symm_apply]; exact f.2)⟩
      left_inv := fun u => Subtype.ext (E.symm_apply_apply u.1)
      right_inv := fun f => Subtype.ext (E.apply_symm_apply f.1)
      map_add' := fun u v => Subtype.ext (E.map_add u.1 v.1)
      map_smul' := fun a u => Subtype.ext (E.map_smul a u.1) }

end Liuxiv.ParabolicInductionStages
