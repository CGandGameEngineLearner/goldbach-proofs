import Conjectures.TriangleLogSaving.Oj02.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace OJ
open Finset

theorem vunique (f : ℕ → Finset ℕ) (hv : valid f) {d v i : ℕ}
    (hd : d ∈ G) (hdv : v ∈ f d) (hi : i ∈ G) (hiv : v ∈ f i) : i = d := by
  let p := fun a : Σ _ : ℕ, ℕ => a.2
  let A := G.sigma (α := fun _ => ℕ) f
  have he : A.image p = X := by
    rw [← hv.1]
    ext x
    rw [mem_image, mem_biUnion]
    constructor
    · rintro ⟨⟨k, y⟩, hk, rfl⟩
      exact ⟨k, (mem_sigma.mp hk).1, (mem_sigma.mp hk).2⟩
    · rintro ⟨k, hk, hx⟩
      exact ⟨⟨k, x⟩, mem_sigma.mpr ⟨hk, hx⟩, rfl⟩
  have hinj : Set.InjOn p (↑A : Set (Σ _ : ℕ, ℕ)) := by
    apply card_image_iff.mp
    rw [he, show A.card = G.card * 3 from (card_sigma (σ := fun _ => ℕ) G f).trans
      (sum_const_nat fun j hj => (hv.2 j hj).1)]
    decide +kernel
  have heq : (⟨i, v⟩ : Σ _ : ℕ, ℕ) = ⟨d, v⟩ :=
    hinj (mem_sigma.mpr ⟨hi, hiv⟩) (mem_sigma.mpr ⟨hd, hdv⟩) rfl
  exact congrArg Sigma.fst heq
end OJ
