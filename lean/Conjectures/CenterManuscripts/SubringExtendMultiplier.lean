import Mathlib

theorem Conjectures.CenterManuscripts.SubringExtendMultiplier : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); (∃ f : A × B →. ℕ, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∃ c ∈ f (l,s), 0 < c ∧ ∀ x : K, IsIntegral ℤ x → (c : K)*x ∈ R a s) → (∃ f : A × B →. ℕ, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∃ c ∈ f (l,s), 0 < c ∧ ∀ x ∈ O a s, (c : K)*x ∈ R a s)) := by
  classical
  intro A P pol valid val Z B T S R O h
  obtain ⟨f,hf,H⟩ := h
  refine ⟨f,hf,?_⟩
  intro K _ _ a l ha s hs
  obtain ⟨c,hc,hp,h⟩ := H K a l ha s hs
  refine ⟨c,hc,hp,?_⟩
  let M := fun y : K => ∀ z : K, IsIntegral ℤ z → y * z ∈ R a s
  have step {x : K} (hX : x ∈ O a s) : ∀ y : K, M y → M (y*x) := by
    change x ∈ Algebra.adjoin ℤ (S a s ∪ {z : K | IsIntegral ℤ z}) at hX
    induction hX using Algebra.adjoin_induction with
    | mem x hx =>
      intro y hy z hz
      rcases hx with hx|hx
      · rw [mul_right_comm]
        exact (R a s).mul_mem (hy z hz) (Algebra.subset_adjoin hx)
      · rw [mul_assoc]
        exact hy _ (IsIntegral.mul hx hz)
    | algebraMap r =>
      intro y hy z hz
      rw [mul_right_comm]
      exact (R a s).mul_mem (hy z hz) ((R a s).algebraMap_mem r)
    | add x t _ _ h₁ h₂ =>
      intro y hy z hz
      rw [mul_add,add_mul]
      exact (R a s).add_mem (h₁ y hy z hz) (h₂ y hy z hz)
    | mul x t _ _ h₁ h₂ =>
      intro y hy
      rw [← mul_assoc]
      exact h₂ _ (h₁ _ hy)
  intro x hx
  simpa only [mul_one] using step hx (c : K) h 1 isIntegral_one
