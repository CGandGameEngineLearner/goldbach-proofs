import Mathlib
import Conjectures.CenterManuscripts.SparsePlaneEquality
import Conjectures.CenterManuscripts.SparsePlaneProduct

/-! Task L-center-manuscripts-plane-single-assembly.
The map `T` first tests `poly l = poly []` (the zero polynomial) and returns `[]` in that case.
Otherwise it runs a natural-number recursion over the list of irreducible factors of `l`:
it starts from the constant `1`, applies the given reduction to each factor and multiplies
the results, so the zero set of the output is the union of the zero sets of the reduced factors.
An induction on the number of factors already used gives the three claims, and the recursion
has a value on every input, so `Partrec.of_eq_tot` gives a computable function `T`.
Imported modules: `Conjectures.CenterManuscripts.SparsePlaneEquality` (the equality of two sparse
polynomials is a primitive recursive relation; used for the zero test) and
`Conjectures.CenterManuscripts.SparsePlaneProduct` (a primitive recursive product of sparse
polynomials; used for the accumulator). -/

namespace PlaneSingleAssemblyAux

abbrev L := List (ℤ × ℕ × ℕ)

noncomputable def poly (l : L) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

def Z (l : L) : Set (ℚ × ℚ) := {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}

noncomputable def q (l : L) : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (Int.castRingHom ℚ) (poly l)

lemma mem_Z (l : L) (u : ℚ × ℚ) : u ∈ Z l ↔ MvPolynomial.aeval ![u.1,u.2] (poly l) = 0 := Iff.rfl

lemma aeval_eq (l : L) (u : ℚ × ℚ) :
    MvPolynomial.aeval ![u.1,u.2] (poly l) = MvPolynomial.eval ![u.1,u.2] (q l) := by
  rw [q, MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]

lemma poly_nil : poly [] = 0 := by simp [poly]

lemma poly_one : poly [(1,0,0)] = 1 := by simp [poly]

lemma Z_nil : Z [] = Set.univ := by
  ext u
  simp [mem_Z, poly_nil]

lemma Z_one : Z [(1,0,0)] = ∅ := by
  ext u
  simp [mem_Z, poly_one]

lemma Z_mul {a b c : L} (h : poly c = poly a * poly b) : Z c = Z a ∪ Z b := by
  ext u
  simp only [mem_Z, Set.mem_union, h, map_mul, mul_eq_zero]

lemma q_eq_zero {l : L} (h : q l = 0) : poly l = 0 :=
  MvPolynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int (Int.castRingHom ℚ))
    (h.trans (map_zero _).symm)

lemma Z_factor {l : L} {c : ℚ} {bs : List L} (hc : c ≠ 0)
    (h : q l = MvPolynomial.C c * (bs.map q).prod) (u : ℚ × ℚ) :
    u ∈ Z l ↔ ∃ b ∈ bs, u ∈ Z b := by
  simp only [mem_Z, aeval_eq, h, map_mul, MvPolynomial.eval_C, mul_eq_zero, hc, false_or,
    map_list_prod, List.prod_eq_zero_iff, List.map_map, List.mem_map, Function.comp]

lemma inf_factor {l : L} {c : ℚ} {bs : List L} (hc : c ≠ 0)
    (h : q l = MvPolynomial.C c * (bs.map q).prod) :
    (Z l).Infinite ↔ ∃ b ∈ bs, (Z b).Infinite := by
  constructor
  · intro hinf
    by_contra hne
    apply hinf
    have hfin : (⋃ b ∈ {b | b ∈ bs}, Z b).Finite :=
      Set.Finite.biUnion (List.finite_toSet bs)
        (fun b hb => Set.not_infinite.mp (fun hi => hne ⟨b, hb, hi⟩))
    refine hfin.subset ?_
    intro u hu
    obtain ⟨b, hb, hub⟩ := (Z_factor hc h u).mp hu
    exact Set.mem_biUnion hb hub
  · rintro ⟨b, hb, hinf⟩
    refine hinf.mono ?_
    intro u hu
    exact (Z_factor hc h u).mpr ⟨b, hb, hu⟩

noncomputable def R (red : L →. L) (mul : L → L → L) (bs : List L) : ℕ → Part L
  | 0 => Part.some [(1,0,0)]
  | n+1 => (R red mul bs n).bind fun acc => (red (bs.getD n [])).map (fun w => mul acc w)

lemma R_inv {red : L →. L} {mul : L → L → L}
    (hmul : ∀ a b, poly (mul a b) = poly a * poly b) (M : ℕ) (bs : List L)
    (hbs : ∀ b ∈ bs, ∃ w ∈ red b, ((Z b).Infinite ↔ (Z w).Nonempty) ∧
      ((Z w).Nonempty ↔ (Z w).Infinite) ∧ (poly w).totalDegree ≤ (poly b).totalDegree * M) :
    ∀ n, n ≤ bs.length → ∃ acc ∈ R red mul bs n,
      ((Z acc).Nonempty ↔ ∃ b ∈ bs.take n, (Z b).Infinite) ∧
      ((Z acc).Nonempty → (Z acc).Infinite) ∧
      (poly acc).totalDegree ≤ ((bs.take n).map (fun b => (poly b).totalDegree)).sum * M := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨[(1,0,0)], Part.mem_some _, ?_, ?_, ?_⟩
    · simp [Z_one]
    · simp [Z_one]
    · simp [poly_one]
  | succ n ih =>
    intro hn
    have hlt : n < bs.length := hn
    obtain ⟨acc, hacc, ha, hb, hc⟩ := ih (Nat.le_of_lt hlt)
    obtain ⟨w, hw, hw1, hw2, hw3⟩ := hbs bs[n] (List.getElem_mem hlt)
    refine ⟨mul acc w, ?_, ?_, ?_, ?_⟩
    · show mul acc w ∈ (R red mul bs n).bind
        fun acc => (red (bs.getD n [])).map (fun w => mul acc w)
      rw [Part.mem_bind_iff]
      refine ⟨acc, hacc, ?_⟩
      rw [Part.mem_map_iff]
      refine ⟨w, ?_, rfl⟩
      rw [List.getD_eq_getElem _ _ hlt]
      exact hw
    · rw [Z_mul (hmul acc w), Set.union_nonempty, ha, ← hw1, List.take_succ_eq_append_getElem hlt]
      constructor
      · rintro (⟨b, hb', hbi⟩ | hbi)
        · exact ⟨b, List.mem_append_left _ hb', hbi⟩
        · exact ⟨bs[n], List.mem_append_right _ (List.mem_singleton.mpr rfl), hbi⟩
      · rintro ⟨b, hb', hbi⟩
        rcases List.mem_append.mp hb' with h | h
        · exact Or.inl ⟨b, h, hbi⟩
        · rw [List.mem_singleton] at h
          rw [h] at hbi
          exact Or.inr hbi
    · rw [Z_mul (hmul acc w), Set.union_nonempty]
      rintro (h | h)
      · exact (hb h).mono Set.subset_union_left
      · exact (hw2.mp h).mono Set.subset_union_right
    · rw [hmul, List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append, add_mul]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact Nat.add_le_add hc hw3

theorem main
    (hfac : ∃ f : L → ℚ × List L, Computable f ∧ ∀ l, q l ≠ 0 → (f l).1 ≠ 0 ∧ q l = MvPolynomial.C (f l).1 * (((f l).2.map q).prod) ∧ (∀ b ∈ (f l).2, Irreducible (q b)) ∧ (((f l).2.map (fun b => (poly b).totalDegree)).sum = (poly l).totalDegree))
    (hred : ∃ f : L →. L, Partrec f ∧ ∀ l, Irreducible (q l) → ∃ w ∈ f l, ((Z l).Infinite ↔ (Z w).Nonempty) ∧ ((Z w).Nonempty ↔ (Z w).Infinite) ∧ (poly w).totalDegree ≤ (poly l).totalDegree * (16 + ((poly l).totalDegree - 1).choose 2)) :
    ∃ T : L → L, Computable T ∧ ∀ l, (((Z l).Infinite ↔ (Z (T l)).Nonempty) ∧ ((Z (T l)).Nonempty ↔ (Z (T l)).Infinite) ∧ (0 < (poly l).totalDegree → (poly (T l)).totalDegree ≤ (poly l).totalDegree * (16 + ((poly l).totalDegree - 1).choose 2))) := by
  classical
  obtain ⟨fac, hfacC, hfacS⟩ := hfac
  obtain ⟨red, hredP, hredS⟩ := hred
  obtain ⟨mul, hmulP, hmul⟩ : ∃ mul : L → L → L, Primrec₂ mul ∧
      ∀ l r, poly (mul l r) = poly l * poly r :=
    Conjectures.CenterManuscripts.SparsePlaneProduct
  have heq : PrimrecRel (fun l r : L => poly l = poly r) :=
    Conjectures.CenterManuscripts.SparsePlaneEquality
  have hc : Computable (fun l : L => decide (poly l = poly [])) :=
    (PrimrecPred.decide (heq.comp Primrec.id (Primrec.const []))).to_comp
  have hrec : Partrec (fun l : L => R red mul (fac l).2 (fac l).2.length) := by
    have hlen : Computable (fun l : L => (fac l).2.length) :=
      Computable.list_length.comp (Computable.snd.comp hfacC)
    have hbase : Partrec (fun _ : L => Part.some ([(1,0,0)] : L)) :=
      (Computable.const ([(1,0,0)] : L)).partrec
    have hstep : Partrec₂ (fun (l : L) (p : ℕ × L) =>
        (red (((fac l).2).getD p.1 [])).map (fun w => mul p.2 w)) := by
      refine Partrec.map (hredP.comp ?_) ?_
      · exact (Primrec.list_getD ([] : L)).to_comp.comp
          (Computable.snd.comp (hfacC.comp Computable.fst)) (Computable.fst.comp Computable.snd)
      · exact (hmulP.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
          Computable.snd).to₂
    refine (Partrec.nat_rec hlen hbase hstep).of_eq ?_
    intro l
    have key : ∀ n : ℕ, (Nat.rec (Part.some ([(1,0,0)] : L))
        (fun y IH => IH.bind fun i => (red (((fac l).2).getD (y, i).1 [])).map
          (fun w => mul (y, i).2 w)) n : Part L) = R red mul (fac l).2 n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show Part.bind _ _ = Part.bind _ _
        rw [ih]
    exact key _
  have hg : Partrec (fun l : L => cond (decide (poly l = poly [])) (Part.some ([] : L))
      (R red mul (fac l).2 (fac l).2.length)) :=
    Partrec.cond hc (Computable.const ([] : L)).partrec hrec
  have spec : ∀ l : L, ∃ t : L,
      t ∈ cond (decide (poly l = poly [])) (Part.some ([] : L))
        (R red mul (fac l).2 (fac l).2.length) ∧
      (((Z l).Infinite ↔ (Z t).Nonempty) ∧ ((Z t).Nonempty ↔ (Z t).Infinite) ∧
        (0 < (poly l).totalDegree → (poly t).totalDegree ≤
          (poly l).totalDegree * (16 + ((poly l).totalDegree - 1).choose 2))) := by
    intro l
    by_cases h0 : poly l = poly []
    · have hZ : Z l = Set.univ := by
        ext u
        simp [mem_Z, h0, poly_nil]
      have hinf : (Set.univ : Set (ℚ × ℚ)).Infinite := Set.infinite_univ
      refine ⟨[], by simp [h0], ?_, ?_, ?_⟩
      · rw [hZ, Z_nil]
        exact ⟨fun _ => Set.univ_nonempty, fun _ => hinf⟩
      · rw [Z_nil]
        exact ⟨fun _ => hinf, fun _ => Set.univ_nonempty⟩
      · intro hD
        rw [h0, poly_nil] at hD
        simp at hD
    · have hq : q l ≠ 0 := fun h => h0 ((q_eq_zero h).trans poly_nil.symm)
      obtain ⟨hc0, hfact, hirr, hsum⟩ := hfacS l hq
      have hbs : ∀ b ∈ (fac l).2, ∃ w ∈ red b, ((Z b).Infinite ↔ (Z w).Nonempty) ∧
          ((Z w).Nonempty ↔ (Z w).Infinite) ∧ (poly w).totalDegree ≤
            (poly b).totalDegree * (16 + ((poly l).totalDegree - 1).choose 2) := by
        intro b hb
        obtain ⟨w, hw, h1, h2, h3⟩ := hredS b (hirr b hb)
        refine ⟨w, hw, h1, h2, h3.trans ?_⟩
        have hle : (poly b).totalDegree ≤ (poly l).totalDegree := by
          rw [← hsum]
          exact List.le_sum_of_mem (List.mem_map_of_mem hb)
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
          (Nat.choose_le_choose 2 (Nat.sub_le_sub_right hle 1)) 16)
      obtain ⟨acc, hacc, ha, hb, hc'⟩ := R_inv hmul _ (fac l).2 hbs (fac l).2.length le_rfl
      rw [List.take_length] at ha hc'
      refine ⟨acc, by simpa [h0] using hacc, ?_, ?_, ?_⟩
      · rw [ha]
        exact inf_factor hc0 hfact
      · exact ⟨hb, Set.Infinite.nonempty⟩
      · intro _
        rw [hsum] at hc'
        exact hc'
  exact ⟨fun l => Classical.choose (spec l),
    Partrec.of_eq_tot hg (fun l => (Classical.choose_spec (spec l)).1),
    fun l => (Classical.choose_spec (spec l)).2⟩

end PlaneSingleAssemblyAux

theorem Conjectures.CenterManuscripts.PlaneSingleAssembly : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let q := fun l => MvPolynomial.map (Int.castRingHom ℚ) (poly l); (∃ f : List (ℤ × ℕ × ℕ) → ℚ × List (List (ℤ × ℕ × ℕ)), Computable f ∧ ∀ l, q l ≠ 0 → (f l).1 ≠ 0 ∧ q l = MvPolynomial.C (f l).1 * (((f l).2.map q).prod) ∧ (∀ b ∈ (f l).2, Irreducible (q b)) ∧ (((f l).2.map (fun b => (poly b).totalDegree)).sum = (poly l).totalDegree)) → (∃ f : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l, Irreducible (q l) → ∃ w ∈ f l, ((Z l).Infinite ↔ (Z w).Nonempty) ∧ ((Z w).Nonempty ↔ (Z w).Infinite) ∧ (poly w).totalDegree ≤ (poly l).totalDegree * (16 + ((poly l).totalDegree - 1).choose 2)) → (∃ T : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable T ∧ ∀ l, (let D := (poly l).totalDegree; ((Z l).Infinite ↔ (Z (T l)).Nonempty) ∧ ((Z (T l)).Nonempty ↔ (Z (T l)).Infinite) ∧ (0 < D → (poly (T l)).totalDegree ≤ D * (16 + (D - 1).choose 2))))) := by
  intro poly Z q hfac hred
  exact PlaneSingleAssemblyAux.main hfac hred
