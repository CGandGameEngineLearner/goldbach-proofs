import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Barrier

theorem Conjectures.CenterManuscripts.SurfaceFilterBarrier : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ let test := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (v : Fin 4 → ℤ) => ∃ row ∈ D, ∀ a ∈ row, let r := (a.2.2.map (fun p => p.1 * ∏ i : Fin 4, (v i)^(p.2 i))).sum; (a.1 = true ↔ if a.2.1 = 0 then 0 < r else (a.2.1 : ℤ) ∣ r); ∀ b : ℕ, 2 ≤ b → (∀ e : ℕ, let d := fun z : ℤ => if z = 0 then 0 else Nat.log b z.natAbs + 1; let f := fun t x y z : ℤ => MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ),(b : ℤ),t]) ![x,y,z] G = 0; (W e ↔ ∃ x y z : ℤ, f (d z) x y z)) ∧ ¬ ∃ h : ℕ → List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ)))), Computable h ∧ ∀ e : ℕ, let d := fun z : ℤ => if z = 0 then 0 else Nat.log b z.natAbs + 1; let f := fun t x y z : ℤ => MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ),(b : ℤ),t]) ![x,y,z] G = 0; let ok := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (t : ℤ) (p : Fin 3 → ℤ) => f t (p 0) (p 1) (p 2) ∧ test D ![t,p 0,p 1,p 2]; let count := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (t : ℤ) (H : ℕ) => Nat.card {p : Fin 3 → ℤ // ok D t p ∧ ∀ i, (p i).natAbs ≤ H}; (W e → ∃ z x y : ℤ, f (d z) x y z ∧ test (h e) ![(d z : ℤ),x,y,z]) ∧ (¬ W e → ∀ t : ℤ, Filter.Tendsto (fun H : ℕ => (count (h e) t H : ℝ)/(Real.log H)^2) Filter.atTop (nhds 0))) := by
  classical
  intro W hW
  obtain ⟨S⟩ := SFB.setup hW.1
  refine ⟨S.G,S.degree,?_⟩
  intro test b hb
  simp only [SFB.Setup.G,SurfaceDigitLength.eval_map_phi]
  constructor
  · intro e
    constructor
    · intro hw
      obtain ⟨p,hp⟩ := S.positive (e:=e) hb hw
      exact ⟨p 0,p 1,p 2,hp⟩
    · rintro ⟨x,y,z,hz⟩
      exact (S.digits hb e).mpr ⟨![x,y,z],hz⟩
  rintro ⟨f,hf,h⟩
  apply S.barrier hW.2 hb f hf
  intro e
  refine ⟨?_,(h e).2⟩
  intro hw
  obtain ⟨z,x,y,hs,ht⟩ := (h e).1 hw
  exact ⟨![x,y,z],hs,ht⟩
