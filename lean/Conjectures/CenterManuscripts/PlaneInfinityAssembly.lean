import Mathlib

theorem Conjectures.CenterManuscripts.PlaneInfinityAssembly : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let q := fun l => MvPolynomial.map (Int.castRingHom ℚ) (poly l); (∃ f : List (ℤ × ℕ × ℕ) → ℚ × List (List (ℤ × ℕ × ℕ)), Computable f ∧ ∀ l, q l ≠ 0 → (f l).1 ≠ 0 ∧ q l = MvPolynomial.C (f l).1 * (((f l).2.map q).prod) ∧ (∀ b ∈ (f l).2, Irreducible (q b)) ∧ (((f l).2.map (fun b => (poly b).totalDegree)).sum = (poly l).totalDegree)) → (∃ b : List (ℤ × ℕ × ℕ) →. Bool, Partrec b ∧ ∀ l, Irreducible (q l) → ∃ v ∈ b l, (v = true ↔ (Z l).Infinite)) → (∃ f : List (ℤ × ℕ × ℕ) → Bool, Computable f ∧ ∀ l, (f l = true ↔ (Z l).Infinite))) := by
  classical
  intro poly Z q
  rintro ⟨f, hf, fac⟩ ⟨b, hb, spec⟩
  let A := ℤ × ℕ × ℕ
  let lift1 := fun t : A => (t.1, t.2.1.succ, t.2.2)
  let test := fun l : List A => (1,0,0) :: l.map lift1
  have compTest : Computable test := by
    have h : Primrec lift1 :=
      Primrec.fst.pair ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd))
    exact (Primrec.list_cons.comp (Primrec.const (1,0,0))
      (Primrec.list_map (g := fun (_ : List A) => lift1) Primrec.id (Primrec₂.mk (h.comp Primrec.snd)))).to_comp
  have shift (l : List A) : q (test l) = 1 + MvPolynomial.X 0 * q l := by
    have aux (w : List A) : poly (w.map lift1) = MvPolynomial.X 0 * poly w := by
      induction w with
      | nil => simp [poly]
      | cons t w ih =>
        simp only [List.map_cons, poly, List.sum_cons] at ih ⊢
        rw [ih, mul_add]
        simp only [lift1, pow_succ]
        ring
    unfold q
    have h : poly (test l) = 1 + MvPolynomial.X 0 * poly l := by
      rw [← aux l]
      simp [test, poly]
    rw [h]
    simp
  let zero := fun l => decide ((f (test l)).2 = [])
  have hzero : Computable zero := by
    have e : Primrec (fun w : List (List A) => decide (w = [])) :=
      (Primrec.eq.comp Primrec.id (Primrec.const [])).decide
    exact e.to_comp.comp (Computable.snd.comp (hf.comp compTest))
  have iszero (l : List A) : zero l = true ↔ q l = 0 := by
    have at0 : MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ)) (q (test l)) = 1 := by
      rw [shift]
      simp
    have hn : q (test l) ≠ 0 := by
      intro he
      rw [he, map_zero] at at0
      exact zero_ne_one at0
    obtain ⟨_, he, hi, _⟩ := fac (test l) hn
    simp only [zero, decide_eq_true_eq]
    constructor
    · intro hem
      rw [hem, List.map_nil, List.prod_nil, mul_one] at he
      rw [he, MvPolynomial.eval_C] at at0
      rw [at0, map_one] at he
      rw [shift, add_eq_left] at he
      exact (mul_eq_zero.mp he).resolve_left (MvPolynomial.X_ne_zero _)
    · intro hl
      by_contra h
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h
      apply (hi t ht).not_isUnit
      apply isUnit_of_dvd_one
      have hd : q t ∣ q (test l) := by
        rw [he]
        exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem ht)) _
      simpa [shift, hl] using hd
  let step := fun (w : List (List A)) (t : ℕ × Bool) =>
    Part.map (fun v => t.2 || v) (b (w.getD t.1 []))
  have stepComp : Partrec₂ step := by
    change Partrec (fun p : List (List A) × (ℕ × Bool) => step p.1 p.2)
    have get : Computable (fun p : List (List A) × (ℕ × Bool) => p.1.getD p.2.1 []) :=
      ((Primrec.list_getD []).comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to_comp
    apply Partrec.map (hb.comp get)
    exact (Primrec.or.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to_comp
  let run := fun (w : List (List A)) (i : ℕ) =>
    Nat.rec (motive := fun _ => Part Bool) (Part.some false)
      (fun k acc => acc.bind (fun x => step w (k,x))) i
  have rc : Partrec (fun w : List (List A) => run w w.length) :=
    Partrec.nat_rec Computable.list_length
      (Computable.const false).partrec stepComp
  let sols := fun w : List (List A) => {u : ℚ × ℚ |
    MvPolynomial.eval ![u.1,u.2] ((w.map q).prod) = 0}
  have ev (l : List A) (u : ℚ × ℚ) :
      MvPolynomial.eval ![u.1,u.2] (q l) = 0 ↔ u ∈ Z l := by
    rw [show q l = MvPolynomial.map (Int.castRingHom ℚ) (poly l) from rfl, MvPolynomial.eval_map]
    exact Iff.rfl
  have ok (w : List (List A)) (hw : ∀ t ∈ w, Irreducible (q t)) (i : ℕ)
      (hi : i ≤ w.length) : ∃ v ∈ run w i, v = true ↔ (sols (w.take i)).Infinite := by
    induction i with
    | zero =>
      refine ⟨false, Part.eq_some_iff.mp rfl, ?_⟩
      simp [sols]
    | succ i ih =>
      have lt : i < w.length := hi
      obtain ⟨a, ha, ea⟩ := ih lt.le
      obtain ⟨c, hc, ec⟩ := spec w[i] (hw _ (List.getElem_mem _))
      refine ⟨a || c, ?_, ?_⟩
      · change (a || c) ∈ (run w i).bind (fun x => step w (i,x))
        rw [Part.mem_bind_iff]
        refine ⟨a, ha, ?_⟩
        simp only [step, List.getD_eq_getElem _ _ lt]
        exact (Part.mem_map_iff _).mpr ⟨c, hc, rfl⟩
      · have he : sols (w.take (i+1)) = sols (w.take i) ∪ Z w[i] := by
          ext u
          rw [Set.mem_union, ← ev]
          rw [List.take_succ_eq_append_getElem lt]
          simp only [sols, Set.mem_ofPred_eq, List.map_append, List.prod_append,
            List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul, mul_eq_zero]
        rw [he, Set.infinite_union, Bool.or_eq_true, ea, ec]
  let ans := fun l => bif zero l then Part.some true else run (f l).2 (f l).2.length
  have ca : Partrec ans := Partrec.cond hzero (Computable.const true).partrec
    (rc.comp (Computable.snd.comp hf))
  have total (l : List A) : ∃ v ∈ ans l, v = true ↔ (Z l).Infinite := by
    by_cases h : q l = 0
    · have hu : Z l = Set.univ := by
        ext u
        rw [← ev, h, map_zero]
        simp
      refine ⟨true, ?_, ?_⟩
      · simp [ans, (iszero l).mpr h]
      · simp [hu, Set.infinite_univ]
    · obtain ⟨hc, he, hir, _⟩ := fac l h
      have heq : Z l = sols (f l).2 := by
        ext u
        rw [← ev, he, map_mul, MvPolynomial.eval_C]
        simp [sols, mul_eq_zero, hc]
      have hn : zero l = false := Bool.eq_false_iff.mpr (mt (iszero l).mp h)
      simpa [ans, hn, heq] using ok (f l).2 hir (f l).2.length le_rfl
  choose out hout using total
  refine ⟨out, ca.of_eq ?_, fun l => (hout l).2⟩
  intro l
  exact Part.eq_some_iff.mpr (hout l).1
