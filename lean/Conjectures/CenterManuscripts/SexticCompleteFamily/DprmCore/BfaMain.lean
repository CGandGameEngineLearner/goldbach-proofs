import Mathlib.NumberTheory.Dioph
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BfaStatement
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BfaPoly
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BfaChoose
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BfaProd
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BfaCrt

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Bounded universal quantification preserves Diophantine sets
(Davis–Putnam–Robinson), assembled from the arithmetic core `bfa_core`.
-/

namespace DprmCore

open Dioph

open scoped Nat

theorem dioph_forall_fintype {β ι : Type} [Fintype ι] (T : ι → Set (β → ℕ))
    (h : ∀ i, Dioph (T i)) : Dioph {v | ∀ i, v ∈ T i} := by
  classical
  have key : ∀ s : Finset ι, Dioph {v | ∀ i ∈ s, v ∈ T i} := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact Dioph.of_no_dummies _ 0 (fun v => by simp)
    · intro a s _ ih
      exact Dioph.ext ((h a).inter ih) (fun v => by simp)
  exact Dioph.ext (key Finset.univ) (fun v => by simp)

/-- Reindexing for the bound: `none ↦ n`, witnesses `↦ u`. -/
def bfaGQ {α γ : Type} : Option α ⊕ γ → α ⊕ (Fin 3 ⊕ γ)
  | Sum.inl none => Sum.inr (Sum.inl 0)
  | Sum.inl (some a) => Sum.inl a
  | Sum.inr _ => Sum.inr (Sum.inl 1)

/-- Reindexing for the polynomial: `none ↦ K`, witnesses `↦ a`. -/
def bfaGP {α γ : Type} : Option α ⊕ γ → α ⊕ (Fin 3 ⊕ γ)
  | Sum.inl none => Sum.inr (Sum.inl 2)
  | Sum.inl (some a) => Sum.inl a
  | Sum.inr b => Sum.inr (Sum.inr b)

theorem bfaGQ_comp {α γ : Type} (v : α → ℕ) (x : Fin 3 ⊕ γ → ℕ) :
    Sum.elim v x ∘ bfaGQ = bfaX v (x (Sum.inl 0)) (fun _ => x (Sum.inl 1)) := by
  funext z
  rcases z with (_ | a) | b <;> rfl

theorem bfaGP_comp {α γ : Type} (v : α → ℕ) (x : Fin 3 ⊕ γ → ℕ) :
    Sum.elim v x ∘ bfaGP = bfaX v (x (Sum.inl 2)) (fun b => x (Sum.inr b)) := by
  funext z
  rcases z with (_ | a) | b <;> rfl

theorem dioph_forall_lt {α : Type} {S : Set (Option α → ℕ)} (hS : Dioph S)
    {f : (α → ℕ) → ℕ} (hf : DiophFn f) :
    Dioph {v : α → ℕ | ∀ i < f v, Option.elim' i v ∈ S} := by
  obtain ⟨γ, hγ, p, hp⟩ := dioph_fintype_witness hS
  obtain ⟨B, dB, mB, hB⟩ := poly_bound p
  let E := Fin 3 ⊕ γ
  let tW : (α ⊕ E → ℕ) → ℕ := fun w =>
    (B (w ∘ bfaGQ) + w (Sum.inr (Sum.inl 1)) + w (Sum.inr (Sum.inl 0)) + 1)!
  let MW : (α ⊕ E → ℕ) → ℕ := fun w => prodFormula (w (Sum.inr (Sum.inl 0))) (tW w)
  have dt : DiophFn tW :=
    factorial_dioph (add_dioph (add_dioph (add_dioph (reindex_diophFn bfaGQ dB)
      (proj_dioph _)) (proj_dioph _)) (const_dioph 1))
  have dM : DiophFn MW := prodFormula_dioph (proj_dioph _) dt
  let T1 : Set (α ⊕ E → ℕ) := {w | f (w ∘ Sum.inl) = w (Sum.inr (Sum.inl 0))}
  let T2 : Set (α ⊕ E → ℕ) := {w | MW w ∣ 1 + tW w * (w (Sum.inr (Sum.inl 2)) + 1)}
  let T3 : Set (α ⊕ E → ℕ) :=
    {w | ∀ b : γ, MW w ∣ (w (Sum.inr (Sum.inr b))).descFactorial (w (Sum.inr (Sum.inl 1)) + 1)}
  let T4 : Set (α ⊕ E → ℕ) := {w | ((MW w : ℕ) : ℤ) ∣ (p.map bfaGP) w}
  have d1 : Dioph T1 := eq_dioph (reindex_diophFn Sum.inl hf) (proj_dioph _)
  have d2 : Dioph T2 := dvd_dioph dM (add_dioph (const_dioph 1)
    (mul_dioph dt (add_dioph (proj_dioph _) (const_dioph 1))))
  have d3 : Dioph T3 := dioph_forall_fintype _ (fun b =>
    dvd_dioph dM (descFactorial_dioph (proj_dioph _) (add_dioph (proj_dioph _) (const_dioph 1))))
  have d4 : Dioph T4 := Dioph.ext (dvd_dioph dM (abs_poly_dioph (p.map bfaGP)))
    (fun w => Int.natCast_dvd.symm)
  have dall := Dioph.ex_dioph (((d1.inter d2).inter d3).inter d4)
  refine Dioph.ext dall (fun v => ?_)
  show (∃ x : E → ℕ, Sum.elim v x ∈ ((T1 ∩ T2) ∩ T3) ∩ T4) ↔ ∀ i < f v, Option.elim' i v ∈ S
  have hS' : (∀ i < f v, Option.elim' i v ∈ S) ↔ ∀ k < f v, ∃ w : γ → ℕ, p (bfaX v k w) = 0 :=
    forall₂_congr fun k _ => hp _
  rw [hS', bfa_core p B mB hB v (f v)]
  constructor
  · rintro ⟨x, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    have h1' : f v = x (Sum.inl 0) := h1
    have htW : tW (Sum.elim v x) = bfaT B v (f v) (x (Sum.inl 1)) := by
      show (B (Sum.elim v x ∘ bfaGQ) + x (Sum.inl 1) + x (Sum.inl 0) + 1)! = _
      rw [bfaGQ_comp, h1']
      rfl
    have hMW : MW (Sum.elim v x) = modProd (f v) (bfaT B v (f v) (x (Sum.inl 1))) := by
      show prodFormula (x (Sum.inl 0)) (tW (Sum.elim v x)) = _
      rw [htW, ← h1']
      exact (modProd_eq_formula _ _ (Nat.factorial_pos _)).symm
    refine ⟨x (Sum.inl 1), x (Sum.inl 2), fun b => x (Sum.inr b), ?_, ?_, ?_⟩
    · have := h2
      simp only [T2, Set.mem_ofPred_eq] at this
      rw [hMW, htW] at this
      exact this
    · intro b
      have := h3 b
      rw [hMW] at this
      exact this
    · have := h4
      simp only [T4, Set.mem_ofPred_eq, Poly.map_apply] at this
      rw [hMW, bfaGP_comp] at this
      exact this
  · rintro ⟨u, K, a, h2, h3, h4⟩
    let x : E → ℕ := Sum.elim ![f v, u, K] a
    have htW : tW (Sum.elim v x) = bfaT B v (f v) u := by
      show (B (Sum.elim v x ∘ bfaGQ) + u + f v + 1)! = _
      rw [bfaGQ_comp]
      rfl
    have hMW : MW (Sum.elim v x) = modProd (f v) (bfaT B v (f v) u) := by
      show prodFormula (f v) (tW (Sum.elim v x)) = _
      rw [htW]
      exact (modProd_eq_formula _ _ (Nat.factorial_pos _)).symm
    refine ⟨x, ⟨⟨rfl, ?_⟩, ?_⟩, ?_⟩
    · show MW (Sum.elim v x) ∣ 1 + tW (Sum.elim v x) * (K + 1)
      rw [hMW, htW]
      exact h2
    · intro b
      show MW (Sum.elim v x) ∣ (a b).descFactorial (u + 1)
      rw [hMW]
      exact h3 b
    · show ((MW (Sum.elim v x) : ℕ) : ℤ) ∣ (p.map bfaGP) (Sum.elim v x)
      rw [hMW, Poly.map_apply, bfaGP_comp]
      exact h4

end DprmCore
