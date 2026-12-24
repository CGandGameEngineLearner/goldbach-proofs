import Mathlib

theorem Conjectures.CenterManuscripts.SubringBinaryDimension : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let N := List (A × List ℕ); let Inp := A × ℕ × List N; let poly := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (f : N) => (f.map (fun t => (MvPolynomial.C (val a t.1) : MvPolynomial (Fin n) K) * (t.2.map (fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod : A × List ℕ → MvPolynomial (Fin n) K)).sum; let ok := fun (n : ℕ) (s : List N) => ∀ f ∈ s, ∀ t ∈ f, ∀ i ∈ t.2, i < n; let dim := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => let L := AlgebraicClosure K; let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ poly a n) '' (↑s.toFinset : Set N)); ringKrullDim (MvPolynomial (Fin n) L ⧸ J); let X := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => {w : List K | ∃ u : Fin n → K, w = List.ofFn u ∧ ∀ f ∈ s, MvPolynomial.eval u (poly a n f) = 0}; ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (n : ℕ) (s : List N), ok n s → n = 2 → X a n s ≠ {w : List K | w.length = n} → dim a n s ≤ 1) := by
  classical
  intro A P pol valid val Z N Inp poly ok dim X K _ _ a l hl n s hs two proper
  have nonzero : ∃ f ∈ s, poly a n f ≠ 0 := by
    by_contra! zero
    apply proper
    ext w
    constructor
    · rintro ⟨u,rfl,_⟩
      exact List.length_ofFn
    · intro hw
      change w.length = n at hw
      clear two
      subst n
      refine ⟨w.get,(List.ofFn_get w).symm,?_⟩
      intro f hf
      rw [zero f hf,map_zero]
  obtain ⟨f,hf,nz⟩ := nonzero
  let L := AlgebraicClosure K
  let p := MvPolynomial.map (algebraMap K L) (poly a n f)
  let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ poly a n) '' (↑s.toFinset : Set N))
  have np : p ≠ 0 := by
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap K L).injective)).mpr nz
  have sub : Ideal.span {p} ≤ J :=
    J.span_singleton_le_iff_mem.mpr (Ideal.subset_span ⟨f,List.mem_toFinset.mpr hf,rfl⟩)
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero np)
  refine (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective sub)).trans ?_
  have up : ringKrullDim (MvPolynomial (Fin n) L ⧸ Ideal.span {p}) + 1 ≤ 1 + 1 := by
    simpa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field,Nat.card_eq_fintype_card,two,one_add_one_eq_two] using h
  generalize ringKrullDim (MvPolynomial (Fin n) L ⧸ Ideal.span {p}) = d at up ⊢
  cases d with
  | bot => exact bot_le
  | coe d =>
    rw [← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at up
    rw [← WithBot.coe_one,WithBot.coe_le_coe]
    exact (ENat.add_le_add_iff_right (k := 1) (by simp)).mp up
