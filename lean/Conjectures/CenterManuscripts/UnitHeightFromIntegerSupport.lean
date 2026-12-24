import Mathlib

theorem Conjectures.CenterManuscripts.UnitHeightFromIntegerSupport : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) => ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.aeval x f = 0 ∧ ∃ e : ℕ, e = f.natDegree ∧ e ≤ n ∧ ∃ (c : ℂ) (z : Fin e → ℂ), Polynomial.map (Int.castRingHom ℂ) f = Polynomial.C c * ∏ i, (Polynomial.X - Polynomial.C (z i)) ∧ ‖c‖ * (∏ i, max 1 ‖z i‖) ≤ Real.exp ((e : ℝ) * n); (∃ F : A × A →. ℕ, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → ∃ m ∈ F (l,b), 0 < m ∧ IsIntegral ℤ ((m : K) / val a b)) → (∃ G : A × ℕ →. ℕ, Partrec G ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ m : ℕ, 0 < m → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((m : K)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((m : K)^n*x⁻¹); ∃ n ∈ G (l,m), ∀ x : K, U x → U (1-x) → H x n) → (∃ G : A × A →. ℕ, Partrec G ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x⁻¹); ∃ n ∈ G (l,b), ∀ x : K, U x → U (1-x) → H x n)) := by
  classical
  intro A P pol valid val Z H
  rintro ⟨F,hF,hf⟩ ⟨G,hG,hg⟩
  refine ⟨fun p => (F p).bind (fun m => G (p.1,m)), hF.bind
    (hG.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)), ?_⟩
  intro K fld nf a l b hv hb ib U
  obtain ⟨m,hm,mp,hi⟩ := hf K a l b hv hb ib
  obtain ⟨n,hn,h⟩ := hg K a l hv m mp
  refine ⟨n,Part.mem_bind_iff.mpr ⟨m,hm,hn⟩,?_⟩
  have up (t : K) (ht : ∃ k : ℕ, IsIntegral ℤ (val a b ^ k * t)) :
      ∃ k : ℕ, IsIntegral ℤ ((m : K)^k*t) := by
    obtain ⟨k,hk⟩ := ht
    refine ⟨k, ?_⟩
    have he := (hi.pow k).mul hk
    rwa [← mul_assoc,← mul_pow,div_mul_cancel₀ _ hb] at he
  intro x hx hy
  exact h x ⟨hx.1,up _ hx.2.1,up _ hx.2.2⟩ ⟨hy.1,up _ hy.2.1,up _ hy.2.2⟩
