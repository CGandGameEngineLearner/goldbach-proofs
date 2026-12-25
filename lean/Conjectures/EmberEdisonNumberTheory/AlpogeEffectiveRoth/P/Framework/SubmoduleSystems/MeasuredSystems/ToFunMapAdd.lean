module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.MatrixActionAndDirectSum

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.CompLeftFromRowsTheory
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
  [AddCommGroup Q'] [Module R Q']

def aevalEqZero_3 (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem valuationLeOne_8 (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    aevalEqZero_3 j q S ≤ aevalEqZero_3 j q T ↔ S ≤ T := by
  rw [aevalEqZero_3, aevalEqZero_3, Submodule.map_le_map_iff_of_injective hj, Submodule.comap_le_comap_iff_of_surjective hq]

theorem aboveIdentity_2 (hj : Function.Injective j) (S T : Submodule R Q) :
    aevalEqZero_3 j q (S ⊓ T) = aevalEqZero_3 j q S ⊓ aevalEqZero_3 j q T := by
  rw [aevalEqZero_3, Submodule.comap_inf, Submodule.map_inf _ hj, aevalEqZero_3, aevalEqZero_3]

theorem botIdentity_31 (Z : Submodule R X) : aevalEqZero_3 j q (Z.map q) = Z.map j ⊔ aevalEqZero_3 j q ⊥ := by
  rw [aevalEqZero_3, Submodule.comap_map_eq, Submodule.map_sup, aevalEqZero_3, Submodule.comap_bot]

theorem aboveIdentity (hq : Function.Surjective q) (S T : Submodule R Q) :
    aevalEqZero_3 j q (S ⊔ T) = aevalEqZero_3 j q S ⊔ aevalEqZero_3 j q T := by
  have image : S ⊔ T = (S.comap q ⊔ T.comap q).map q := by
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective hq, Submodule.map_comap_eq_of_surjective hq]
  rw [image, botIdentity_31, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem comapEqBot (Z : Submodule R Y) : aevalEqZero_3 j q ((Z.comap j).map q) = Z ⊓ aevalEqZero_3 j q ⊤ ⊔ aevalEqZero_3 j q ⊥ := by
  rw [botIdentity_31, Submodule.map_comap_eq, inf_comm, aevalEqZero_3, aevalEqZero_3, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem subIdentity_7 (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : aevalEqZero_3 j' q' (S.map a) = (aevalEqZero_3 j q S).map c ⊔ aevalEqZero_3 j' q' ⊥ := by
  have image : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp, Submodule.map_comap_eq_of_surjective hq]
  rw [image, botIdentity_31, ← Submodule.map_comp, ← hcb, Submodule.map_comp, aevalEqZero_3, aevalEqZero_3]

theorem comapIdentity_8 (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q') : aevalEqZero_3 j q (S.comap a) = (aevalEqZero_3 j' q' S).comap c ⊓ aevalEqZero_3 j q ⊤ := by
  have preimage : (S.comap a).comap q = ((aevalEqZero_3 j' q' S).comap c).comap j := by
    rw [← Submodule.comap_comp, hab, ← Submodule.comap_comp, hcb, Submodule.comap_comp, Submodule.comap_comp, aevalEqZero_3,
      Submodule.comap_map_eq_of_injective hj']
  rw [aevalEqZero_3, preimage, Submodule.map_comap_eq, inf_comm, aevalEqZero_3, aevalEqZero_3, Submodule.comap_top, Submodule.map_top]
end Over

section TruncCarrier
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def toFunMapAdd_4 (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injectiveInProof_69 (A : Submodule R (κ → W)) : Function.Injective (toFunMapAdd_4 A ι) :=
  fun _ _ e => funext fun i => Subtype.ext (funext fun k => congrFun e (i, k))

theorem surjectiveCompLeft {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    {q : X →ₗ[R] Q} (hq : Function.Surjective q) : Function.Surjective (q.compLeft ι) :=
  hq.comp_left

theorem arithmeticActionEqCompLeft [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    (q : X →ₗ[R] Q) (t : Matrix ι' ι R) : arithmeticAction Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ arithmeticAction X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmeticActionEqSum]

open Classical in
theorem arithmeticActionIdentity_58 [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    arithmeticAction W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ toFunMapAdd_4 A ι = toFunMapAdd_4 A ι' ∘ₗ arithmeticAction A t := by
  refine LinearMap.ext fun x => funext fun p => ?_
  simp [arithmeticActionEqSum, toFunMapAdd_4, Fintype.sum_prod_type, Matrix.one_apply]

theorem arithmeticActionIdentity_23 [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => arithmeticAction (∀ i, V i) t x k i) = arithmeticAction (V i) t fun k => x k i := by
  funext k
  simp [arithmeticActionEqSum]
end TruncCarrier

end ArithmeticProofFramework.CompLeftFromRowsTheory
