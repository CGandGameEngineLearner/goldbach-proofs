import Conjectures.Liuxiv.LGroupHomomorphism
import Conjectures.Liuxiv.SemisimplePowerCriterion
import Mathlib.GroupTheory.OrderOfElement

/-!
# Semisimplicity on Frobenius cosets

This combines the homomorphism over the Weil group with the positive-power
criterion in finite-dimensional representations over a field of characteristic
zero. Only the action factors through the auxiliary group. In particular, the
cocycle on the kernel of the action need not vanish.

Jihao Liu, liuxiv:2612.0205v1, pp. 9–10, proof of Theorem 3.1.
The same calculation occurs in liuxiv:2612.0205v2, Set-up 2.1(5), pp. 8–9,
and is used in Proposition 2.5, p. 16. The hypothesis on the first factor
keeps the algebraic-group input separate from the linear criterion.
-/

open Liuxiv.LGroupHomomorphism SemidirectProduct
namespace Liuxiv.FrobeniusCosetSemisimplicity
variable {W Δ G H : Type*} [Group W] [Group Δ] [Group G] [Group H]
    (p : W →* Δ) (σ : Δ →* MulAut G) (τ : Δ →* MulAut H)
    (d : WeilCocycleData (σ.comp p) (τ.comp p))

def project : (G ⋊[σ.comp p] W) →* (G ⋊[σ] Δ) where
  toFun x := ⟨x.left, p x.right⟩
  map_one' := SemidirectProduct.ext rfl (map_one p)
  map_mul' x y := SemidirectProduct.ext rfl (map_mul p x.right y.right)

def powerCoordinate (t : G) (w : W) (m : ℕ) : G :=
  ((⟨t, w⟩ : G ⋊[σ.comp p] W) ^ m).left

theorem source_power (t : G) (w : W) (m : ℕ) (hm : p w ^ m = 1) :
    (⟨t, p w⟩ : G ⋊[σ] Δ) ^ m = inl (powerCoordinate p σ t w m) := by
  let s : G ⋊[σ.comp p] W := ⟨t, w⟩
  have hr : (s ^ m).right = w ^ m := map_pow rightHom s m
  change project p σ s ^ m = _
  rw [← map_pow]
  refine SemidirectProduct.ext ?_ ?_
  · rfl
  change p (s ^ m).right = 1
  rw [hr, map_pow, hm]

theorem target_power (t : G) (w : W) (m : ℕ) (hm : p w ^ m = 1) :
    (⟨cosetMap d w t, p w⟩ : H ⋊[τ] Δ) ^ m =
      inl (d.f (powerCoordinate p σ t w m)) * inl (d.a (w ^ m)) := by
  let s : G ⋊[σ.comp p] W := ⟨t, w⟩
  change project p τ ((lHomEquiv d).val s) ^ m = _
  rw [← map_pow, ← map_mul]
  unfold s
  rw [toLHom_pow]
  refine SemidirectProduct.ext ?_ ?_
  · rfl
  change p (w ^ m) = 1
  rw [map_pow, hm]

theorem section_power (w : W) (m : ℕ) (hm : p w ^ m = 1) :
    (⟨d.a w, p w⟩ : H ⋊[τ] Δ) ^ m = inl (d.a (w ^ m)) := by
  have coord : powerCoordinate p σ 1 w m = 1 := by
    change ((inr w : G ⋊[σ.comp p] W) ^ m).left = 1
    rw [← map_pow]
    rfl
  simpa only [cosetMap, coord, map_one, one_mul] using target_power p σ τ d 1 w m hm

theorem factors_commute (w : W) (m : ℕ) (hm : p w ^ m = 1) (z : G) :
    Commute (inl (d.f z) : H ⋊[τ] Δ) (inl (d.a (w ^ m))) := by
  have h : Commute (d.f z) (d.a (w ^ m)) :=
    (cocycle_pow_comm d m w (by simp [hm]) (by simp [hm]) z).symm
  exact h.map inl

variable {K V U : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (ρ : (G ⋊[σ] Δ) →* Module.End K V) (η : (H ⋊[τ] Δ) →* Module.End K U)

theorem coset_semisimple_of_power (t : G) (w : W) (m : ℕ) (hpos : 0 < m)
    (hm : p w ^ m = 1)
    (hf : ∀ g : G, (ρ (inl g)).IsSemisimple → (η (inl (d.f g))).IsSemisimple)
    (ht : (ρ ⟨t, p w⟩).IsSemisimple) (ha : (η ⟨d.a w, p w⟩).IsSemisimple) :
    (η ⟨cosetMap d w t, p w⟩).IsSemisimple := by
  have first := ht.pow m
  rw [← map_pow, source_power p σ t w m hm] at first
  have second := ha.pow m
  rw [← map_pow, section_power p σ τ d w m hm] at second
  refine SemisimplePowerCriterion.isSemisimple_of_pow_eq_mul _
    (IsUnit.map η (Group.isUnit _)) m hpos _ _ ?_ (hf _ first) second
    ((factors_commute p σ τ d w m hm _).map η)
  rw [← map_pow, target_power p σ τ d t w m hm, map_mul]

theorem coset_semisimple [Finite Δ] (t : G) (w : W)
    (hf : ∀ g : G, (ρ (inl g)).IsSemisimple → (η (inl (d.f g))).IsSemisimple)
    (ht : (ρ ⟨t, p w⟩).IsSemisimple) (ha : (η ⟨d.a w, p w⟩).IsSemisimple) :
    (η ⟨cosetMap d w t, p w⟩).IsSemisimple := by
  exact coset_semisimple_of_power p σ τ d ρ η t w (orderOf (p w))
    (orderOf_pos _) (pow_orderOf_eq_one _) hf ht ha

theorem coset_semisimple_iff [Finite Δ] :
    (∀ (t : G) (w : W), (ρ ⟨t, p w⟩).IsSemisimple →
      (η ⟨cosetMap d w t, p w⟩).IsSemisimple) ↔
    (∀ g : G, (ρ (inl g)).IsSemisimple → (η (inl (d.f g))).IsSemisimple) ∧
    (∀ w : W, (η ⟨d.a w, p w⟩).IsSemisimple) := by
  constructor
  · intro h
    constructor
    · intro g hg
      have h₁ : (⟨g, p 1⟩ : G ⋊[σ] Δ) = inl g := by rw [map_one]; rfl
      have h₂ : (⟨cosetMap d 1 g, p 1⟩ : H ⋊[τ] Δ) = inl (d.f g) := by
        rw [cosetMap, cocycle_one, mul_one, map_one]
        rfl
      rw [← h₂]
      exact h g 1 (by rwa [h₁])
    · intro w
      have ht : (ρ ⟨1, p w⟩).IsSemisimple := by
        have hs : (inr (p w) : G ⋊[σ] Δ) ^ orderOf (p w) = 1 := by
          rw [← map_pow, pow_orderOf_eq_one, map_one]
        apply (SemisimplePowerCriterion.isSemisimple_pow_iff _
          (IsUnit.map ρ (Group.isUnit _)) _ (orderOf_pos (p w))).mp
        change (ρ (inr (p w)) ^ orderOf (p w)).IsSemisimple
        rw [← map_pow, hs, map_one]
        exact Module.End.isSemisimple_id
      simpa only [cosetMap, map_one, one_mul] using h 1 w ht
  · rintro ⟨hf, ha⟩ t w ht
    exact coset_semisimple p σ τ d ρ η t w hf ht (ha w)

end Liuxiv.FrobeniusCosetSemisimplicity
