import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Compact
import Conjectures.CenterManuscripts.SurfaceFilterProjection.GMove
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AMove

theorem Conjectures.CenterManuscripts.SurfaceFilterProjection : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ let test := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (v : Fin 4 → ℤ) => ∃ row ∈ D, ∀ a ∈ row, let r := (a.2.2.map (fun p => p.1 * ∏ i : Fin 4, (v i)^(p.2 i))).sum; (a.1 = true ↔ if a.2.1 = 0 then 0 < r else (a.2.1 : ℤ) ∣ r); ∃ h : (ℕ × ℕ × List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) → (List ℤ ⊕ (ℤ × ℤ)), Computable h ∧ ∀ (e b : ℕ), 2 ≤ b → let d := fun z : ℤ => if z = 0 then 0 else Nat.log b z.natAbs + 1; let f := fun t x y z : ℤ => MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ),(b : ℤ),t]) ![x,y,z] G = 0; (W e ↔ ∃ x y z : ℤ, f (d z) x y z) ∧ let ok := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (t : ℤ) (p : Fin 3 → ℤ) => f t (p 0) (p 1) (p 2) ∧ test D ![t,p 0,p 1,p 2]; ∀ D, (∀ l, h (e,b,D) = Sum.inl l → ∀ t, ((∃ p, ok D t p) ↔ t ∈ l)) ∧ ∀ a b₁, h (e,b,D) = Sum.inr (a,b₁) → b₁ ≠ 0 ∧ ∀ n : ℕ, ∃ p, ok D (a+b₁*n) p) := by
  intro W hW
  obtain ⟨S⟩ := SFP.chart_exists W hW.1
  obtain ⟨P⟩ := S.rows
  obtain ⟨c,r,hs,hl⟩ := S.lifts P
  obtain ⟨hm⟩ := (S.R P).movesOfTransport c r (SFP.Frame.general_move S P)
    (SFP.Frame.alternating_move S P)
  exact (S.R P).projection hs (S.complete P) hl hm
