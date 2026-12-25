import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterTrichotomy.AlgPR

theorem Conjectures.CenterManuscripts.SurfaceFilterTrichotomy : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ let test := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (v : Fin 4 → ℤ) => ∃ row ∈ D, ∀ a ∈ row, let r := (a.2.2.map (fun p => p.1 * ∏ i : Fin 4, (v i)^(p.2 i))).sum; (a.1 = true ↔ if a.2.1 = 0 then 0 < r else (a.2.1 : ℤ) ∣ r); ∃ h : (ℕ × ℕ × ℤ × List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) → (List (Fin 3 → ℤ) ⊕ Bool), Computable h ∧ ∀ (e b : ℕ), 2 ≤ b → let d := fun z : ℤ => if z = 0 then 0 else Nat.log b z.natAbs + 1; let f := fun t x y z : ℤ => MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ),(b : ℤ),t]) ![x,y,z] G = 0; (W e ↔ ∃ x y z : ℤ, f (d z) x y z) ∧ let ok := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (t : ℤ) (p : Fin 3 → ℤ) => f t (p 0) (p 1) (p 2) ∧ test D ![t,p 0,p 1,p 2]; let count := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (t : ℤ) (H : ℕ) => Nat.card {p : Fin 3 → ℤ // ok D t p ∧ ∀ i, (p i).natAbs ≤ H}; ∀ t D, (∀ l, h (e,b,t,D) = Sum.inl l → ∀ p, (ok D t p ↔ p ∈ l)) ∧ ∀ j, h (e,b,t,D) = Sum.inr j → ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∃ N : ℕ, ∀ H ≥ N, let L := (Real.log H)^(if j then 2 else 1 : ℕ); a*L ≤ (count D t H : ℝ) ∧ (count D t H : ℝ) ≤ c*L) := by
  classical
  intro W hW
  obtain ⟨S⟩ := SFB.setup hW.1
  refine ⟨S.G, S.degree, ?_⟩
  dsimp only
  refine ⟨SurfaceFilterTrichotomy.trichFun S, SurfaceFilterTrichotomy.PRHelpers.computable_trichFun S, ?_⟩
  intro e b hb
  simp only [SFB.Setup.G, SurfaceDigitLength.eval_map_phi]
  constructor
  · constructor
    · intro hw
      obtain ⟨p, hp⟩ := S.positive (e := e) hb hw
      exact ⟨p 0, p 1, p 2, hp⟩
    · rintro ⟨x, y, z, hz⟩
      exact (S.digits hb e).mpr ⟨![x, y, z], hz⟩
  · intro t D
    exact SurfaceFilterTrichotomy.trichFun_spec S e b t D
