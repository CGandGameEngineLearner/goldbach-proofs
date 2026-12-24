import Mathlib
import Conjectures.CenterManuscripts.FieldWholePlaneTest

/-!
# Task L-center-manuscripts-subring-include-plane

Source of the statement: Taoyu Zhu, Hilbert tenth problem in two variables: number fields and
finitely generated subrings, Section 7. The proof uses the verified community module
Conjectures.CenterManuscripts.FieldWholePlaneTest: a computable test that tells if the common
zero set of a list of plane equations over a number field is the whole plane.

Steps of the proof. For an input with two variables, change each term (a coefficient code and
a list of variable indices) into the plane form (a coefficient code and two exponents), and
run the whole plane test. If the test says that all points are solutions, return one chart:
the zero equation, the constant one as denominator, the two coordinates as numerators, and
the origin as the witness. The domain of this chart in the subring is infinite, because the
subring contains all integers. In all other cases, the first hypothesis gives dimension at
most one, and the given function for small dimension gives the answer.
-/

namespace SubringIncludePlaneAux

/-- The number of entries of a list that are equal to `k`. -/
def cnt (k : ℕ) (L : List ℕ) : ℕ := L.foldr (fun i acc => (if i = k then 1 else 0) + acc) 0

theorem cnt_cons (k i : ℕ) (L : List ℕ) :
    cnt k (i :: L) = (if i = k then 1 else 0) + cnt k L := rfl

theorem cnt_primrec (k : ℕ) : Primrec (cnt k) := by
  have h : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => (if p.1 = k then 1 else 0) + p.2) := by
    refine Primrec.nat_add.comp ?_ (Primrec.snd.comp Primrec.snd)
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const k))
      (Primrec.const 1) (Primrec.const 0)
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) h

/-- The plane form of a list of terms. -/
def conv (f : List (List ℚ × List ℕ)) : List (List ℚ × ℕ × ℕ) :=
  f.map (fun t => (t.1, cnt 0 t.2, cnt 1 t.2))

theorem conv_primrec : Primrec conv := by
  have ht : Primrec (fun t : List ℚ × List ℕ => (t.1, cnt 0 t.2, cnt 1 t.2)) :=
    Primrec.fst.pair (((cnt_primrec 0).comp Primrec.snd).pair ((cnt_primrec 1).comp Primrec.snd))
  exact Primrec.list_map Primrec.id (ht.comp Primrec.snd).to₂

theorem prod_eval {K : Type} [Field K] (u : Fin 2 → K) (L : List ℕ) (hL : ∀ i ∈ L, i < 2) :
    MvPolynomial.eval u ((L.map (fun i => if h : i < 2 then
      (MvPolynomial.X (⟨i, h⟩ : Fin 2) : MvPolynomial (Fin 2) K) else 0)).prod) =
      u 0 ^ cnt 0 L * u 1 ^ cnt 1 L := by
  induction L with
  | nil => simp [cnt]
  | cons i L ih =>
    have hi : i < 2 := hL i List.mem_cons_self
    have ih' := ih (fun j hj => hL j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons, List.prod_cons, map_mul, ih', dite_eq_left_of_eq_true (eq_true hi), MvPolynomial.eval_X,
      cnt_cons, cnt_cons]
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · simp
      ring
    · simp
      ring

theorem eval_poly {K : Type} [Field K] (c : List ℚ → K) (u : Fin 2 → K)
    (f : List (List ℚ × List ℕ)) (hf : ∀ t ∈ f, ∀ i ∈ t.2, i < 2) :
    MvPolynomial.eval u ((f.map (fun t => (MvPolynomial.C (c t.1) : MvPolynomial (Fin 2) K) *
      (t.2.map (fun i => if h : i < 2 then
        (MvPolynomial.X (⟨i, h⟩ : Fin 2) : MvPolynomial (Fin 2) K) else 0)).prod)).sum) =
      ((conv f).map (fun t => c t.1 * u 0 ^ t.2.1 * u 1 ^ t.2.2)).sum := by
  induction f with
  | nil => simp [conv]
  | cons t f ih =>
    have ih' := ih (fun s hs => hf s (List.mem_cons_of_mem _ hs))
    simp only [conv, List.map_cons, List.sum_cons, map_add, map_mul, MvPolynomial.eval_C]
      at ih' ⊢
    rw [ih', prod_eval u t.2 (hf t List.mem_cons_self)]
    ring

end SubringIncludePlaneAux

theorem Conjectures.CenterManuscripts.SubringIncludePlane : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let N := List (A × List ℕ); let Inp := A × ℕ × List N; let poly := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (f : N) => (f.map (fun t => (MvPolynomial.C (val a t.1) : MvPolynomial (Fin n) K) * (t.2.map (fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod : A × List ℕ → MvPolynomial (Fin n) K)).sum; let ok := fun (n : ℕ) (s : List N) => ∀ f ∈ s, ∀ t ∈ f, ∀ i ∈ t.2, i < n; let dim := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => let L := AlgebraicClosure K; let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ poly a n) '' (↑s.toFinset : Set N)); ringKrullDim (MvPolynomial (Fin n) L ⧸ J); let X := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => {w : List K | ∃ u : Fin n → K, w = List.ofFn u ∧ ∀ f ∈ s, MvPolynomial.eval u (poly a n f) = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let dom := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (L : Subalgebra ℤ K) => {u : K × K | u ∈ U a c ∧ ∀ x ∈ φ a c u, x ∈ L}; let Answer := List (List T) × List (C × A × A × List T); let spec := fun {K : Type} [Field K] [NumberField K] (a : K) (g : B) (Y : Set (List K)) (z : Answer) => let w := z.1.map (List.map (evalT a g)); w.Nodup ∧ (∀ b ∈ z.1, ∀ e ∈ b, legal g e) ∧ (∀ t ∈ z.2, let u := (val a t.2.1,val a t.2.2.1); good a t.1 ∧ (dom a t.1 (R a g)).Infinite ∧ u ∈ dom a t.1 (R a g) ∧ (∀ e ∈ t.2.2.2, legal g e) ∧ t.2.2.2.map (evalT a g) = φ a t.1 u) ∧ (Y = (↑w.toFinset : Set (List K)) ∪ ⋃ t ∈ z.2.toFinset, Set.image (φ a t.1) (dom a t.1 (R a g))) ∧ (z.2 = [] ↔ Y.Finite); (∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (n : ℕ) (s : List N), ok n s → n = 2 → X a n s ≠ {w : List K | w.length = n} → dim a n s ≤ 1) → (∃ f : A × B × ℕ × List N →. Answer, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (g : B) (n : ℕ) (s : List N), Algebra.adjoin ℚ (S a g) = ⊤ → ok n s → dim a n s ≤ 1 → ∃ z ∈ f (l,g,n,s), spec a g {w ∈ X a n s | ∀ x ∈ w, x ∈ R a g} z) → (∃ f : A × B × ℕ × List N →. Answer, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (g : B) (n : ℕ) (s : List N), Algebra.adjoin ℚ (S a g) = ⊤ → ok n s → (n = 2 ∨ dim a n s ≤ 1) → ∃ z ∈ f (l,g,n,s), spec a g {w ∈ X a n s | ∀ x ∈ w, x ∈ R a g} z)) := by
  classical
  intro A P pol valid val Z N Inp poly ok dim X B T S R O evalT legal C ev U φ good dom Answer
    spec h1 h2
  obtain ⟨f, hf, hfs⟩ := h2
  obtain ⟨fw, hfw, hfws⟩ := Conjectures.CenterManuscripts.FieldWholePlaneTest
  let tst : A × B × ℕ × List N → Bool := fun x =>
    decide (x.2.2.1 = 2) && fw (x.1, x.2.2.2.map SubringIncludePlaneAux.conv)
  let c₀ : C := ([], [([1], 0, 0)], [[([1], 1, 0)], [([1], 0, 1)]])
  let z₀ : Answer := ([], [(c₀, [], [], [[], []])])
  have htst : Computable tst := by
    have hc : Computable (fun x : A × B × ℕ × List N =>
        fw (x.1, x.2.2.2.map SubringIncludePlaneAux.conv)) :=
      hfw.comp (Computable.fst.pair ((Primrec.list_map Primrec.id
        (SubringIncludePlaneAux.conv_primrec.comp Primrec.snd).to₂).to_comp.comp
        (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    have hn : Computable (fun x : A × B × ℕ × List N => decide (x.2.2.1 = 2)) :=
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const 2)).decide.to_comp
    exact Primrec.and.to_comp.comp hn hc
  refine ⟨fun x => cond (tst x) (Part.some z₀) (f x), ?_, ?_⟩
  · exact Partrec.cond htst (Computable.const z₀).partrec hf
  · intro K _ _ a l hval g n s hgen hok hdim
    by_cases ht : tst (l, g, n, s) = true
    · have htt := ht
      simp only [tst, Bool.and_eq_true, decide_eq_true_eq] at htt
      obtain ⟨hn, hw⟩ := htt
      subst hn
      have hall := (hfws K a l hval (s.map SubringIncludePlaneAux.conv)).mp hw
      have hX : ∀ u : Fin 2 → K, ∀ f ∈ s, MvPolynomial.eval u (poly a 2 f) = 0 := by
        intro u f hfmem
        have h3 : ((u 0, u 1) : K × K) ∈
            {u : K × K | ∀ p ∈ s.map SubringIncludePlaneAux.conv, u ∈ Z a p} := by
          rw [hall]
          exact Set.mem_univ _
        have h4 := h3 (SubringIncludePlaneAux.conv f) (List.mem_map_of_mem hfmem)
        exact (SubringIncludePlaneAux.eval_poly (fun v => val a v) u f (hok f hfmem)).trans h4
      have hv1 : val a [1] = 1 := by simp [val, pol]
      have hv0 : val a [] = 0 := by simp [val, pol]
      have hφ : ∀ u : K × K, φ a c₀ u = [u.1, u.2] := by
        intro u
        simp [φ, ev, c₀, hv1]
      have hU : ∀ u : K × K, u ∈ U a c₀ := by
        intro u
        simp [U, Z, c₀, hv1]
      have hR0 : (0 : K) ∈ R a g := (R a g).zero_mem
      have hRn : ∀ k : ℕ, (k : K) ∈ R a g := fun k => natCast_mem (R a g) k
      refine ⟨z₀, ?_, ?_⟩
      · show z₀ ∈ cond (tst (l, g, 2, s)) (Part.some z₀) (f (l, g, 2, s))
        rw [ht]
        exact Part.mem_some _
      · refine ⟨List.nodup_nil, ?_, ?_, ?_, ?_⟩
        · intro b hb
          exact absurd hb List.not_mem_nil
        · intro t htm
          obtain rfl : t = (c₀, [], [], [[], []]) := List.mem_singleton.mp htm
          refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
          · have hemp : Z a c₀.1 ∩ Z a c₀.2.1 = ∅ := by
              ext u
              simp [Z, c₀, hv1]
            exact hemp ▸ Set.finite_empty
          · intro u _ v _ huv
            rw [hφ u, hφ v] at huv
            simp only [List.cons.injEq, and_true] at huv
            exact Prod.ext huv.1 huv.2
          · refine Set.infinite_of_injective_forall_mem
              (f := fun k : ℕ => (((k : K), (0 : K)) : K × K)) ?_ ?_
            · intro i j hij
              exact Nat.cast_injective (congrArg Prod.fst hij)
            · intro k
              refine ⟨hU _, ?_⟩
              intro x hx
              rw [hφ] at hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact hRn k
              · exact hR0
          · refine ⟨hU _, ?_⟩
            intro x hx
            rw [hφ] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hv0 ▸ hR0
            · exact hv0 ▸ hR0
          · intro e he t' ht'
            simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at he
            subst he
            exact absurd ht' List.not_mem_nil
          · rw [hφ]
            simp [evalT, hv0]
        · ext w
          constructor
          · rintro ⟨⟨u, rfl, _⟩, hRw⟩
            refine Or.inr (Set.mem_iUnion₂.mpr ⟨(c₀, [], [], [[], []]), by simp [z₀],
              (u 0, u 1), ⟨hU _, ?_⟩, ?_⟩)
            · intro x hx
              rw [hφ] at hx
              exact hRw x (by simpa [List.ofFn_succ] using hx)
            · rw [hφ]
              simp [List.ofFn_succ]
          · rintro (hw | hw)
            · simp [z₀] at hw
            · obtain ⟨t, htm, u, ⟨_, hmem⟩, rfl⟩ := Set.mem_iUnion₂.mp hw
              have ht0 : t = (c₀, [], [], [[], []]) := by simpa [z₀] using htm
              subst ht0
              refine ⟨⟨![u.1, u.2], ?_, fun f hfm => hX _ f hfm⟩, hmem⟩
              rw [hφ]
              simp [List.ofFn_succ]
        · constructor
          · intro h
            exact absurd h (List.cons_ne_nil _ _)
          · intro hfin
            exfalso
            refine Set.infinite_of_injective_forall_mem
              (f := fun k : ℕ => ([(k : K), (0 : K)] : List K)) ?_ ?_ hfin
            · intro i j hij
              simp only [List.cons.injEq, and_true] at hij
              exact Nat.cast_injective hij
            · intro k
              refine ⟨⟨![(k : K), 0], by simp [List.ofFn_succ], fun f hfm => hX _ f hfm⟩, ?_⟩
              intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact hRn k
              · exact hR0
    · have hd : dim a n s ≤ 1 := by
        rcases hdim with hn | hd
        · subst hn
          refine h1 K a l hval 2 s hok rfl ?_
          intro hXeq
          apply ht
          have hw : fw (l, s.map SubringIncludePlaneAux.conv) = true := by
            apply (hfws K a l hval (s.map SubringIncludePlaneAux.conv)).mpr
            ext u
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            intro p hp
            obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hp
            have hmem : [u.1, u.2] ∈ X a 2 s := by
              rw [hXeq]
              simp
            obtain ⟨u', hu', hz⟩ := hmem
            have h5 : [u.1, u.2] = [u' 0, u' 1] := by
              rw [hu']
              simp [List.ofFn_succ]
            simp only [List.cons.injEq, and_true] at h5
            have h6 := (SubringIncludePlaneAux.eval_poly (fun v => val a v) u' f'
              (hok f' hf')).symm.trans (hz f' hf')
            rw [← h5.1, ← h5.2] at h6
            exact h6
          simp [tst, hw]
        · exact hd
      obtain ⟨z, hz, hspec⟩ := hfs K a l hval g n s hgen hok hd
      refine ⟨z, ?_, hspec⟩
      show z ∈ cond (tst (l, g, n, s)) (Part.some z₀) (f (l, g, n, s))
      rw [Bool.not_eq_true] at ht
      rw [ht]
      exact hz
