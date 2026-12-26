import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Dense

theorem Conjectures.CenterManuscripts.SurfaceDigitResidueDensity : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ ∀ (e b : ℕ), 2 ≤ b → let d := fun z : ℤ => if z = 0 then 0 else Nat.log b z.natAbs + 1; let f := fun t x y z : ℤ => MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ),(b : ℤ),t]) ![x,y,z] G = 0; (W e ↔ ∃ x y z : ℤ, f (d z) x y z) ∧ let good := fun v : Fin 4 → ℤ => f (v 0) (v 1) (v 2) (v 3) ∧ v 0 = d (v 3); ∀ M : ℕ, 0 < M → (W e → ∀ a : ℤ, ∃ v, good v ∧ (M:ℤ) ∣ v 0-a) ∧ ∀ u, good u → let same := fun v => good v ∧ ∀ i, (M:ℤ) ∣ v i-u i; (∀ g : MvPolynomial (Fin 4) ℚ, (∀ v, same v → MvPolynomial.eval (fun i => (v i : ℚ)) g = 0) → ∀ v : Fin 4 → ℤ, f (v 0) (v 1) (v 2) (v 3) → MvPolynomial.eval (fun i => (v i : ℚ)) g = 0) ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ H ≥ N, c*Real.log H/Real.log (Real.log H) ≤ (Nat.card {v : Fin 4 → ℤ // same v ∧ ∀ i, (v i).natAbs ≤ H} : ℝ)) := by
  classical
  intro W hW
  obtain ⟨S,⟨L⟩,hB⟩ := SDR.init hW.1
  refine ⟨S.G,S.degree,?_⟩
  intro e b hb
  simp only [SFB.Setup.G,SurfaceDigitLength.eval_map_phi]
  constructor
  · constructor
    · intro hw
      obtain ⟨p,hp⟩ := S.positive (e:=e) hb hw
      exact ⟨p 0,p 1,p 2,hp⟩
    · rintro ⟨x,y,z,hz⟩
      exact (S.digits hb e).mpr ⟨![x,y,z],hz⟩
  intro M hm
  refine ⟨SDR.residues (e:=e) L hB hb hm,?_⟩
  intro u hu
  have h : SDR.Good S b e u := hu
  exact ⟨SDR.dense L hB hb hm h,SDR.lower_count L hB hb hm h⟩
