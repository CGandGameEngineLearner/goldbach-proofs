import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection

namespace SurfaceProjectionDecision

/-- The sole output certifying that the projection is empty. -/
def present (a : List ℤ ⊕ (ℤ × ℤ)) : Bool := if a = Sum.inl [] then false else true

lemma computable_present : Computable present :=
  (show Primrec present from Primrec.ite
    (Primrec.eq.comp Primrec.id (Primrec.const (Sum.inl []))) (Primrec.const false)
      (Primrec.const true)).to_comp

theorem of_projection {W : ℕ → Prop} (H : SFD.Tilt.Projection W) : SFD.Tilt.Decision W := by
  classical
  obtain ⟨G,hG,h,hh,hs⟩ := H
  refine ⟨G,hG,present ∘ h,computable_present.comp hh,?_⟩
  intro e b hb
  refine ⟨(hs e b hb).1,?_⟩
  intro ok D
  obtain ⟨hl,hr⟩ := (hs e b hb).2 D
  rw [Function.comp_apply]
  cases he : h (e,b,D) with
  | inl l =>
    cases l with
    | nil =>
      constructor
      · intro h
        simp [present] at h
      rintro ⟨t,p,hp⟩
      exact False.elim (List.not_mem_nil ((hl [] he t).mp ⟨p,hp⟩))
    | cons x l =>
      exact iff_of_true (by simp [present]) ⟨x,(hl _ he x).mpr (by simp)⟩
  | inr x =>
    obtain ⟨a,d⟩ := x
    exact iff_of_true (by simp [present]) ⟨_,(hr a d he).2 0⟩

end SurfaceProjectionDecision


theorem Conjectures.CenterManuscripts.SurfaceFilterDecision : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ let test := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (v : Fin 4 → ℤ) => ∃ row ∈ D, ∀ a ∈ row, let r := (a.2.2.map (fun p => p.1 * ∏ i : Fin 4, (v i)^(p.2 i))).sum; (a.1 = true ↔ if a.2.1 = 0 then 0 < r else (a.2.1 : ℤ) ∣ r); ∃ h : (ℕ × ℕ × List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) → Bool, Computable h ∧ ∀ (e b : ℕ), 2 ≤ b → let d := fun z : ℤ => if z = 0 then 0 else Nat.log b z.natAbs + 1; let f := fun t x y z : ℤ => MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ),(b : ℤ),t]) ![x,y,z] G = 0; (W e ↔ ∃ x y z : ℤ, f (d z) x y z) ∧ let ok := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (t : ℤ) (p : Fin 3 → ℤ) => f t (p 0) (p 1) (p 2) ∧ test D ![t,p 0,p 1,p 2]; ∀ D, (h (e,b,D) = true ↔ ∃ t p, ok D t p)) := by
  intro W h
  exact SurfaceProjectionDecision.of_projection (W:=W)
    (Conjectures.CenterManuscripts.SurfaceFilterProjection W h)
