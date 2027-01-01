import Mathlib

open Submodule Module

theorem HFD.rank {A : Type} (d : ℕ) (v : A → A → ℂ)
    (hd : ∀ x g : Fin (d + 1) → A, (Matrix.of fun i j => v (g j) (x i)).det = 0) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) ∧
    Module.finrank ℂ (Submodule.span ℂ (Set.range v)) ≤ d := by
  classical
  have no (g : Fin (d+1) → A) (li : LinearIndependent ℂ (v ∘ g)) : False := by
    let w := fun a : A => fun j => v (g j) a
    obtain ⟨κ,r,_,hsp,hl⟩ := exists_linearIndependent' ℂ w
    letI : Finite κ := hl.finite
    letI := Fintype.ofFinite κ
    obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin (d+1))
      (by simpa using hl.fintype_card_le_finrank)
    let x := Function.extend u r (fun _ => g 0)
    obtain ⟨z,hz,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hd x g)
    have hvan (y : Fin (d+1) → ℂ) (hy : y ∈ span ℂ (Set.range w)) : y ⬝ᵥ z = 0 := by
      rw [← hsp] at hy
      induction hy using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i,rfl⟩ := ha
        have hh : w (x (u i)) ⬝ᵥ z = 0 := congrFun h (u i)
        unfold x at hh
        rw [u.injective.extend_apply] at hh
        exact hh
      | zero => simp
      | add _ _ _ _ hx hy => rw [add_dotProduct,hx,hy,add_zero]
      | smul _ _ _ hx => rw [smul_dotProduct,hx,smul_zero]
    apply hz
    apply funext
    apply Fintype.linearIndependent_iff.mp li z
    funext a
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,Function.comp_apply]
    simpa only [w,dotProduct,mul_comm] using hvan (w a) (subset_span (Set.mem_range_self a))
  obtain ⟨κ,r,_,hsp,hl⟩ := exists_linearIndependent' ℂ v
  have none (e : Fin (d+1) ↪ κ) : False := no (r ∘ e) (hl.comp _ e.injective)
  haveI : Finite κ := by
    by_contra! hi
    exact none (Fin.valEmbedding.trans (Infinite.natEmbedding κ))
  letI := Fintype.ofFinite κ
  rw [← hsp]
  refine ⟨Module.Finite.span_of_finite ℂ (Set.finite_range _),?_⟩
  rw [finrank_span_eq_card hl]
  by_contra! hh
  exact none (Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hh)))
