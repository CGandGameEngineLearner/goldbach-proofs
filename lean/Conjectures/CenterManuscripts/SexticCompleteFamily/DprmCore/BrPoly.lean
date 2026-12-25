import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrHyp
import Mathlib.Algebra.MvPolynomial.Rename

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Bridge B0: a Diophantine set in the sense of Mathlib (arbitrary witness type,
`Poly` polynomials) is the solution projection of an integer `MvPolynomial`
with finitely many natural number witnesses.
-/

namespace DprmCore

open MvPolynomial

/-- Every `IsPoly` function is evaluation of an integer `MvPolynomial`. -/
theorem isPoly_exists_mv {α : Type*} {f : (α → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ q : MvPolynomial α ℤ, ∀ x : α → ℕ, f x = eval (fun a => (x a : ℤ)) q := by
  induction hf with
  | proj i => exact ⟨X i, fun x => by simp⟩
  | const n => exact ⟨C n, fun x => by simp⟩
  | sub _ _ ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨p - q, fun x => by simp [hp, hq]⟩
  | mul _ _ ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨p * q, fun x => by simp [hp, hq]⟩

/-- B0: Diophantine sets of `Fin k`-tuples have a polynomial representation with
finitely many natural witnesses. -/
theorem dioph_to_mv {k : ℕ} {S : Set (Fin k → ℕ)} (hS : Dioph S) :
    ∃ (m : ℕ) (Q : MvPolynomial (Fin k ⊕ Fin m) ℤ),
      ∀ v : Fin k → ℕ, v ∈ S ↔ ∃ t : Fin m → ℕ, eval (asg v t) Q = 0 := by
  classical
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨q0, hq0⟩ := isPoly_exists_mv p.2
  obtain ⟨T, q1, hq1⟩ := exists_finset_right_rename q0
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  refine ⟨Fintype.card T, rename (Sum.map id e) q1, fun v => ?_⟩
  rw [hp v]
  have key : ∀ t : β → ℕ, p (Sum.elim v t) =
      eval (fun s => ((Sum.elim v t) s : ℤ)) (rename (Sum.map id (↑)) q1) := by
    intro t
    rw [← hq1]
    exact hq0 _
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun j => t (e.symm j).1, ?_⟩
    rw [key, eval_rename] at ht
    rw [eval_rename]
    have hfun : (asg v fun j => t (e.symm j).1) ∘ Sum.map id e =
        (fun s => ((Sum.elim v t) s : ℤ)) ∘ Sum.map id Subtype.val := by
      funext s
      rcases s with i | b
      · rfl
      · simp [asg]
    rw [hfun]
    exact ht
  · rintro ⟨t, ht⟩
    refine ⟨fun b => if h : b ∈ T then t (e ⟨b, h⟩) else 0, ?_⟩
    rw [key, eval_rename]
    rw [eval_rename] at ht
    have hfun : (fun s => ((Sum.elim v (fun b => if h : b ∈ T then t (e ⟨b, h⟩) else 0)) s : ℤ))
        ∘ Sum.map id Subtype.val = asg v t ∘ Sum.map id e := by
      funext s
      rcases s with i | b
      · rfl
      · simp [asg]
    rw [hfun]
    exact ht

end DprmCore
