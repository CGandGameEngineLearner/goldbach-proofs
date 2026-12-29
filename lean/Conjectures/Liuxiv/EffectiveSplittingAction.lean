import Conjectures.Liuxiv.FrobeniusCosetSemisimplicity
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Passing to the effective splitting action

A kernel in the splitting group can be discarded without changing twisted
conjugacy on a fixed coset. To compare two linear tests it suffices to
take a common positive power in the first factor. Finiteness is used only
in that last step.
-/

namespace Liuxiv.EffectiveSplittingAction
open SemidirectProduct Liuxiv.LGroupHomomorphism
variable {H Δ : Type*} [Group H] [Group Δ] (τ : Δ →* MulAut H)

abbrev effective := QuotientGroup.kerLift τ

theorem faithful : Function.Injective (effective τ) := QuotientGroup.kerLift_injective τ

theorem action_mk (δ : Δ) : effective τ (QuotientGroup.mk' τ.ker δ) = τ δ := rfl

def projection : (H ⋊[τ] Δ) →* (H ⋊[effective τ] (Δ ⧸ τ.ker)) :=
  FrobeniusCosetSemisimplicity.project (QuotientGroup.mk' τ.ker) (effective τ)

theorem project_pair (h : H) (δ : Δ) :
    projection τ ⟨h, δ⟩ = ⟨h, QuotientGroup.mk' τ.ker δ⟩ := rfl

theorem onto : Function.Surjective (projection τ) := by
  rintro ⟨h, q⟩
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective τ.ker q
  exact ⟨⟨h, δ⟩, project_pair τ h δ⟩

theorem kernel (x : H ⋊[τ] Δ) :
    projection τ x = 1 ↔ x.left = 1 ∧ τ x.right = 1 := by
  constructor
  · intro he
    have hl : x.left = 1 := congrArg SemidirectProduct.left he
    have hr : (QuotientGroup.mk' τ.ker) x.right = 1 :=
      congrArg SemidirectProduct.right he
    exact ⟨hl, (QuotientGroup.eq_one_iff x.right).mp hr⟩
  · rintro ⟨hl, hr⟩
    exact SemidirectProduct.ext hl ((QuotientGroup.eq_one_iff x.right).mpr hr)

theorem twisted_iff (δ : Δ) (x y : H) :
    TwistedConj τ δ x y ↔ TwistedConj (effective τ) (QuotientGroup.mk' τ.ker δ) x y := by
  unfold TwistedConj
  rw [action_mk]

def orbitRelation (δ : Δ) : Setoid H :=
  ⟨TwistedConj τ δ, twistedConj_equivalence τ δ⟩

def orbitEquiv (δ : Δ) :
    Quotient (orbitRelation τ δ) ≃
      Quotient (orbitRelation (effective τ) (QuotientGroup.mk' τ.ker δ)) :=
  Quotient.congr (Equiv.refl H) (twisted_iff τ δ)

theorem orbitEquiv_mk (δ : Δ) (x : H) :
    orbitEquiv τ δ (Quotient.mk _ x) = Quotient.mk _ x := rfl

theorem projected_inertia {W : Type*} [Group W] (ρ : W →* (H ⋊[τ] Δ)) (I : Subgroup W) :
    I ≤ ((projection τ).comp ρ).ker ↔ ∀ w ∈ I, (ρ w).left = 1 ∧ τ (ρ w).right = 1 := by
  constructor
  · intro h w hw
    exact (kernel τ (ρ w)).mp (h hw)
  · intro h w hw
    exact (kernel τ (ρ w)).mpr (h w hw)

theorem semisimple_iff [Finite Δ]
    {K V V' : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    (r : (H ⋊[τ] Δ) →* Module.End K V)
    (s : (H ⋊[effective τ] (Δ ⧸ τ.ker)) →* Module.End K V')
    (agree : ∀ h : H, (r (inl h)).IsSemisimple ↔ (s (inl h)).IsSemisimple)
    (x : H ⋊[τ] Δ) :
    (r x).IsSemisimple ↔ (s (projection τ x)).IsSemisimple := by
  let n := orderOf x.right
  have hn : 0 < n := orderOf_pos _
  have hpow : x ^ n = inl (x ^ n).left := by
    refine SemidirectProduct.ext rfl ?_
    have hr : (x ^ n).right = x.right ^ n := map_pow rightHom x n
    exact hr.trans (pow_orderOf_eq_one x.right)
  have hproj (h : H) : projection τ (inl h) = inl h := by
    exact SemidirectProduct.ext rfl (map_one (QuotientGroup.mk' τ.ker))
  have htest := agree (x ^ n).left
  rw [← SemisimplePowerCriterion.isSemisimple_pow_iff _ (IsUnit.map r (Group.isUnit x)) n hn,
      ← SemisimplePowerCriterion.isSemisimple_pow_iff _
        (IsUnit.map s (Group.isUnit (projection τ x))) n hn,
      ← map_pow, ← map_pow, ← map_pow]
  exact (show (r (x ^ n)).IsSemisimple ↔ (s (projection τ (x ^ n))).IsSemisimple by
    calc
      _ ↔ (r (inl (x ^ n).left)).IsSemisimple := by exact iff_of_eq (congrArg
        (fun a => (r a).IsSemisimple) hpow)
      _ ↔ (s (inl (x ^ n).left)).IsSemisimple := htest
      _ ↔ _ := iff_of_eq (congrArg (fun a => (s a).IsSemisimple)
        ((congrArg (projection τ) hpow).trans (hproj _)).symm))

end Liuxiv.EffectiveSplittingAction
