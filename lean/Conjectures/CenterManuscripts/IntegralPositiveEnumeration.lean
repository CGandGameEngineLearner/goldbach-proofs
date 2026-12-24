import Mathlib
import Conjectures.CenterManuscripts.FieldBoundedRootTable

/-!
# Task L-center-manuscripts-integral-positive-enumeration

Source of the statement: Taoyu Zhu, Hilbert tenth problem in two variables: number fields and
finitely generated subrings, Section 7. The proof uses the verified community module
Conjectures.CenterManuscripts.FieldBoundedRootTable: a `Partrec` function that gives, for a
number field code and a bound `n`, a list of codes whose values are, without repetition, all
field elements that are roots of a nonzero integer polynomial of degree and height at most `n`.

Steps of the proof. Run the first given function to get the bound `n`. Run the root table for
the same bound. Make all pairs of table entries. Keep the pairs that the given membership
test accepts; the test is a `Part` valued function, so the filter is a recursion on the index with
`Part.bind`. The answer is always a finite list. Its decoded entries have no repetition,
because the decoded table has no repetition and the result is a sublist of the reversed list
of pairs. It is complete, because the two coordinates of each point of the domain are in the
decoded table by the first hypothesis.
-/

namespace IntegralPositiveEnumerationAux

/-- Filter the first `n` entries of a list with a test that is a `Part` valued function. -/
noncomputable def pf {β : Type} (g : β →. Bool) (d : β) (L : List β) : ℕ → Part (List β)
  | 0 => Part.some []
  | n + 1 => (pf g d L n).bind fun acc =>
      (g (L.getD n d)).map (fun t => cond t (L.getD n d :: acc) acc)

theorem pf_spec {β : Type} (g : β →. Bool) (d : β) (L : List β) (p : β → Prop)
    (hg : ∀ b ∈ L, ∃ t ∈ g b, (t = true ↔ p b)) :
    ∀ n, n ≤ L.length → ∃ acc ∈ pf g d L n,
      (∀ b, b ∈ acc ↔ b ∈ L.take n ∧ p b) ∧ acc.Sublist (L.take n).reverse
  | 0, _ => ⟨[], Part.mem_some _, by simp, by simp⟩
  | n + 1, hn => by
    have hlt : n < L.length := hn
    obtain ⟨acc, hacc, hmem, hsub⟩ := pf_spec g d L p hg n (Nat.le_of_lt hlt)
    have hget : L.getD n d = L[n] := List.getD_eq_getElem L d hlt
    have hb0 : L[n] ∈ L := List.getElem_mem hlt
    obtain ⟨t, ht, htp⟩ := hg L[n] hb0
    have htake : L.take (n + 1) = L.take n ++ [L[n]] := by
      rw [List.take_succ, List.getElem?_eq_getElem hlt, Option.toList_some]
    refine ⟨cond t (L[n] :: acc) acc, ?_, ?_, ?_⟩
    · show _ ∈ (pf g d L n).bind _
      refine Part.mem_bind hacc ?_
      rw [hget]
      exact Part.mem_map _ ht
    · intro b
      rw [htake]
      cases t with
      | true =>
        have hp : p L[n] := htp.mp rfl
        simp only [Bool.cond_true, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, hmem b]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inr rfl, hp⟩
          · exact ⟨Or.inl h1, h2⟩
        · rintro ⟨h1 | rfl, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl rfl
      | false =>
        have hp : ¬ p L[n] := fun h => Bool.false_ne_true (htp.mpr h)
        simp only [Bool.cond_false, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hmem b]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inl h1, h2⟩
        · rintro ⟨h1 | rfl, h2⟩
          · exact ⟨h1, h2⟩
          · exact absurd h2 hp
    · rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
      cases t with
      | true => exact hsub.cons_cons _
      | false => exact hsub.cons _

/-- All pairs of entries of a list. -/
def pairs {α : Type} (w : List α) : List (α × α) := w.flatMap (fun x => w.map (fun y => (x, y)))

theorem mem_pairs {α : Type} (w : List α) (x y : α) : (x, y) ∈ pairs w ↔ x ∈ w ∧ y ∈ w := by
  simp [pairs]

theorem pairs_primrec {α : Type} [Primcodable α] : Primrec (pairs : List α → List (α × α)) := by
  refine Primrec.list_flatMap Primrec.id ?_
  refine Primrec.list_map Primrec.fst ?_
  exact (Primrec.snd.comp Primrec.fst).pair Primrec.snd

theorem pairs_nodup {α γ : Type} (w : List α) (f : α → γ) (h : (w.map f).Nodup) :
    ((pairs w).map (fun t => (f t.1, f t.2))).Nodup := by
  have hw : w.Nodup := List.Nodup.of_map f h
  have hp : (pairs w).Nodup := List.Nodup.product hw hw
  refine List.Nodup.map_on ?_ hp
  rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' he
  have h1 := (mem_pairs w x y).mp hxy
  have h2 := (mem_pairs w x' y').mp hxy'
  have e1 : f x = f x' := congrArg Prod.fst he
  have e2 : f y = f y' := congrArg Prod.snd he
  exact Prod.ext (List.inj_on_of_nodup_map h h1.1 h2.1 e1) (List.inj_on_of_nodup_map h h1.2 h2.2 e2)

theorem pf_partrec {α β : Type} [Primcodable α] [Primcodable β] (g : α → β →. Bool)
    (hg : Partrec₂ g) (d : β) (Lf : α → List β) (hL : Computable Lf) :
    Partrec (fun a => pf (g a) d (Lf a) (Lf a).length) := by
  have hlen : Computable (fun a : α => (Lf a).length) := Computable.list_length.comp hL
  have hbase : Partrec (fun _ : α => Part.some ([] : List β)) :=
    (Computable.const ([] : List β)).partrec
  have hgetD : Computable (fun x : α × (ℕ × List β) => (Lf x.1).getD x.2.1 d) :=
    (Primrec.list_getD d).to_comp.comp (hL.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have hstep : Partrec₂ (fun (a : α) (p : ℕ × List β) =>
      (g a ((Lf a).getD p.1 d)).map (fun t => cond t ((Lf a).getD p.1 d :: p.2) p.2)) := by
    refine Partrec.map (hg.comp Computable.fst hgetD) ?_
    exact (Computable.cond Computable.snd
      (Computable.list_cons.comp (hgetD.comp Computable.fst)
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))
      (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
  refine (Partrec.nat_rec hlen hbase hstep).of_eq ?_
  intro a
  have key : ∀ n : ℕ, (Nat.rec (Part.some ([] : List β))
      (fun y IH => IH.bind fun i => (g a ((Lf a).getD (y, i).1 d)).map
        (fun t => cond t ((Lf a).getD (y, i).1 d :: (y, i).2) (y, i).2)) n : Part (List β)) =
      pf (g a) d (Lf a) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show Part.bind _ _ = Part.bind _ _
      rw [ih]
  exact key _

/-- The filter of the whole list that belongs to an index. -/
noncomputable def run {ι β : Type} (g : ι → β →. Bool) (d : β) (Lf : ι → List β) (i : ι) :
    Part (List β) := pf (g i) d (Lf i) (Lf i).length

theorem run_partrec {α β : Type} [Primcodable α] [Primcodable β] (g : α → β →. Bool)
    (hg : Partrec₂ g) (d : β) (Lf : α → List β) (hL : Computable Lf) :
    Partrec (run g d Lf) := pf_partrec g hg d Lf hL

theorem run_spec {ι β : Type} (g : ι → β →. Bool) (d : β) (Lf : ι → List β) (i : ι)
    (p : β → Prop) (hg : ∀ b ∈ Lf i, ∃ t ∈ g i b, (t = true ↔ p b)) :
    ∃ acc ∈ run g d Lf i, (∀ b, b ∈ acc ↔ b ∈ Lf i ∧ p b) ∧ acc.Sublist (Lf i).reverse := by
  obtain ⟨acc, hacc, hmem, hsub⟩ := pf_spec (g i) d (Lf i) p hg (Lf i).length le_rfl
  rw [List.take_length] at hmem hsub
  exact ⟨acc, hacc, hmem, hsub⟩

end IntegralPositiveEnumerationAux

theorem Conjectures.CenterManuscripts.IntegralPositiveEnumeration : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let dom := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (L : Subalgebra ℤ K) => {u : K × K | u ∈ U a c ∧ ∀ x ∈ φ a c u, x ∈ L}; let Ans := List (A × A) ⊕ (A × A); let ans := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set (K × K)) (z : Ans) => (match z with | .inl v => let w := v.map (fun t : A × A => (val a t.1,val a t.2)); w.Nodup ∧ (↑w.toFinset : Set (K × K)) = Y | .inr t => Y.Infinite ∧ (val a t.1,val a t.2) ∈ Y); let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let roots := fun {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) => ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree ≤ n ∧ (∀ j, (f.coeff j).natAbs ≤ n) ∧ Polynomial.aeval x f = 0; (∃ f : A × B × C →. ℕ, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → Abs a c.1 → ¬ Par a c.1 → ∃ n ∈ f (l,s,c), ∀ u ∈ dom a c (O a s), roots u.1 n ∧ roots u.2 n) → (∃ f : A × B × C × A × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ (c : C) (x y : A), ∃ b ∈ f (l,s,c,x,y), (b = true ↔ (val a x,val a y) ∈ dom a c (O a s))) → (∃ f : A × B × C →. Ans, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → Abs a c.1 → ¬ Par a c.1 → ∃ z ∈ f (l,s,c), ans a (dom a c (O a s)) z)) := by
  classical
  intro A P pol valid val Z B T S R O evalT legal C ev U φ good dom Ans ans H Abs Par roots
    h1 h2
  obtain ⟨f1, hf1, h1s⟩ := h1
  obtain ⟨f2, hf2, h2s⟩ := h2
  obtain ⟨F, hF, hFs⟩ := Conjectures.CenterManuscripts.FieldBoundedRootTable
  let G : (A × B × C) × List A → A × A →. Bool :=
    fun xw xy => f2 (xw.1.1, xw.1.2.1, xw.1.2.2, xy.1, xy.2)
  let Lf : (A × B × C) × List A → List (A × A) :=
    fun xw => IntegralPositiveEnumerationAux.pairs xw.2
  have hG : Partrec₂ G :=
    hf2.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
      ((Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
      ((Computable.fst.comp Computable.snd).pair (Computable.snd.comp Computable.snd)))))
  have hLf : Computable Lf :=
    IntegralPositiveEnumerationAux.pairs_primrec.to_comp.comp Computable.snd
  have hrun : Partrec (IntegralPositiveEnumerationAux.run G (([], []) : A × A) Lf) :=
    IntegralPositiveEnumerationAux.run_partrec G hG _ Lf hLf
  refine ⟨fun x => (f1 x).bind fun n => (F (x.1, n)).bind fun w =>
    (IntegralPositiveEnumerationAux.run G (([], []) : A × A) Lf (x, w)).map
      (Sum.inl : List (A × A) → Ans), ?_, ?_⟩
  · have hsnd : Computable₂ (fun (_ : ((A × B × C) × ℕ) × List A) (acc : List (A × A)) =>
        (Sum.inl acc : Ans)) := (Computable.sumInl.comp Computable.snd).to₂
    have hcomp : Partrec (fun q : ((A × B × C) × ℕ) × List A =>
        IntegralPositiveEnumerationAux.run G (([], []) : A × A) Lf (q.1.1, q.2)) :=
      hrun.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
    have hin : Partrec₂ (fun (p : (A × B × C) × ℕ) (w : List A) =>
        (IntegralPositiveEnumerationAux.run G (([], []) : A × A) Lf (p.1, w)).map
          (Sum.inl : List (A × A) → Ans)) :=
      Partrec.map hcomp hsnd
    have hF2 : Partrec (fun p : (A × B × C) × ℕ => F (p.1.1, p.2)) :=
      hF.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
    have hmid : Partrec₂ (fun (x : A × B × C) (n : ℕ) => (F (x.1, n)).bind fun w =>
        (IntegralPositiveEnumerationAux.run G (([], []) : A × A) Lf (x, w)).map
          (Sum.inl : List (A × A) → Ans)) :=
      Partrec.bind hF2 hin
    exact Partrec.bind hf1 hmid
  · intro K _ _ a l hval s hgen c hgood hne habs hnpar
    obtain ⟨n, hn, hroots⟩ := h1s K a l hval s hgen c hgood hne habs hnpar
    obtain ⟨w, hw, hwnd, hwmem⟩ := hFs K a l hval n
    obtain ⟨acc, hacc, hmemacc, hsub⟩ := IntegralPositiveEnumerationAux.run_spec G
      (([], []) : A × A) Lf ((l, s, c), w)
      (fun xy => (val a xy.1, val a xy.2) ∈ dom a c (O a s))
      (fun xy _ => h2s K a l hval s hgen c xy.1 xy.2)
    refine ⟨Sum.inl acc, Part.mem_bind hn (Part.mem_bind hw (Part.mem_map _ hacc)), ?_⟩
    refine ⟨?_, ?_⟩
    · have hnd := IntegralPositiveEnumerationAux.pairs_nodup w (fun v => val a v) hwnd
      have hnd2 : (((IntegralPositiveEnumerationAux.pairs w).reverse).map
          (fun t : A × A => (val a t.1, val a t.2))).Nodup := by
        rw [List.map_reverse]
        exact List.nodup_reverse.mpr hnd
      exact List.Nodup.sublist (hsub.map _) hnd2
    · ext u
      simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨xy, hxy, rfl⟩
        exact ((hmemacc xy).mp hxy).2
      · intro hu
        obtain ⟨hr1, hr2⟩ := hroots u hu
        obtain ⟨x, hx, hxe⟩ := List.mem_map.mp ((hwmem u.1).mpr hr1)
        obtain ⟨y, hy, hye⟩ := List.mem_map.mp ((hwmem u.2).mpr hr2)
        have hxe' : val a x = u.1 := hxe
        have hye' : val a y = u.2 := hye
        refine ⟨(x, y), (hmemacc (x, y)).mpr
          ⟨(IntegralPositiveEnumerationAux.mem_pairs w x y).mpr ⟨hx, hy⟩, ?_⟩, ?_⟩
        · show (val a x, val a y) ∈ dom a c (O a s)
          rw [hxe', hye']
          exact hu
        · show (val a x, val a y) = u
          rw [hxe', hye']
