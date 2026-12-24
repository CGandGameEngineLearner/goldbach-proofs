import Mathlib

set_option maxHeartbeats 1000000 in
theorem Conjectures.CenterManuscripts.IntegralGenusDispatch : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let dom := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (L : Subalgebra ℤ K) => {u : K × K | u ∈ U a c ∧ ∀ x ∈ φ a c u, x ∈ L}; let Ans := List (A × A) ⊕ (A × A); let ans := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set (K × K)) (z : Ans) => (match z with | .inl v => let w := v.map (fun t : A × A => (val a t.1,val a t.2)); w.Nodup ∧ (↑w.toFinset : Set (K × K)) = Y | .inr t => Y.Infinite ∧ (val a t.1,val a t.2) ∈ Y); let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); (∃ f : A × P →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → ∃ b ∈ f (l,p), (b = true ↔ Par a p)) → (∃ f : A × B × C →. Ans, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → Abs a c.1 → ¬ Par a c.1 → ∃ z ∈ f (l,s,c), ans a (dom a c (O a s)) z) → (∃ f : A × B × C →. Ans, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → Abs a c.1 → Par a c.1 → ∃ z ∈ f (l,s,c), ans a (dom a c (O a s)) z) → (∃ f : A × B × C →. Ans, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → Abs a c.1 → ∃ z ∈ f (l,s,c), ans a (dom a c (O a s)) z)) := by
  classical
  intro A P pol valid val Z B T S R O evalT legal C ev U φ good dom Ans ans H Abs Par hDec hNeg hPos
  obtain ⟨dec, hdecPart, hdecSpec⟩ := hDec
  obtain ⟨neg, hnegPart, hnegSpec⟩ := hNeg
  obtain ⟨pos, hposPart, hposSpec⟩ := hPos
  let select : A × B × C → Bool → Part Ans :=
    fun u b => cond b (pos u) (neg u)
  have hselect : Partrec₂ select :=
    Partrec.cond Computable.snd (hposPart.comp Computable.fst) (hnegPart.comp Computable.fst)
  let key : A × B × C → A × P := fun u => (u.1, u.2.2.1)
  have hkey : Computable key :=
    Computable.fst.pair (Computable.fst.comp (Computable.snd.comp Computable.snd))
  refine ⟨fun u => (dec (key u)).bind (select u), ?_, ?_⟩
  · exact Partrec.bind (hdecPart.comp hkey) hselect
  · intro K _ _ a l hvalid s htop c hgood hZne hAbs
    obtain ⟨b, hb, hbiff⟩ := hdecSpec K a l hvalid c.1 hAbs
    cases b with
    | false =>
        have hnot : ¬ Par a c.1 := by
          intro hp
          have htrue : (false : Bool) = true := hbiff.mpr hp
          contradiction
        obtain ⟨z, hz, hspec⟩ := hnegSpec K a l hvalid s htop c hgood hZne hAbs hnot
        refine ⟨z, Part.mem_bind hb ?_, hspec⟩
        simpa [select] using hz
    | true =>
        have hp : Par a c.1 := hbiff.mp rfl
        obtain ⟨z, hz, hspec⟩ := hposSpec K a l hvalid s htop c hgood hZne hAbs hp
        refine ⟨z, Part.mem_bind hb ?_, hspec⟩
        simpa [select] using hz
