import Mathlib

namespace Conjectures.CenterManuscripts.HqqLocalizationCompilerAux

abbrev C := List (ℤ × List ℕ)

def evalC (x : ℕ → ℚ) (p : C) : ℚ :=
  (p.map fun t => (t.1 : ℚ) * (t.2.map x).prod).sum

def extend (n : ℕ) (x : Fin n → ℚ) : ℕ → ℚ :=
  fun i => if h : i < n then x ⟨i, h⟩ else 0

lemma aeval_poly_eq_evalC (n : ℕ) (p : C) (x : Fin n → ℚ) :
    MvPolynomial.aeval x
      ((p.map fun t => MvPolynomial.C t.1 *
        (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum) =
    evalC (extend n x) p := by
  induction p with
  | nil => simp [evalC]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_mul, MvPolynomial.aeval_C,
      map_list_prod, List.map_map, evalC, ih]
    congr 1
    simp only [eq_intCast]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    by_cases h : i < n <;> simp [extend, h]

lemma evalC_append (x : ℕ → ℚ) (p q : C) :
    evalC x (p ++ q) = evalC x p + evalC x q := by
  simp [evalC, List.map_append, List.sum_append]

lemma evalC_flatMap {α : Type*} (x : ℕ → ℚ) (l : List α) (f : α → C) :
    evalC x (l.flatMap f) = (l.map fun a => evalC x (f a)).sum := by
  induction l with
  | nil => simp [evalC]
  | cons a as ih => simp [evalC_append, ih]

def filterC (n : ℕ) (p : C) : C :=
  p.filter fun t => t.2.all (fun i => decide (i < n))

lemma evalC_filterC (n : ℕ) (p : C) (x : Fin n → ℚ) (y : ℕ → ℚ)
    (hxy : ∀ i : Fin n, y i.val = x i) :
    evalC y (filterC n p) = evalC (extend n x) p := by
  induction p with
  | nil => simp [filterC, evalC]
  | cons t ts ih =>
    have ih' := ih
    simp only [filterC, evalC] at ih'
    simp only [filterC, List.filter_cons, evalC, List.map_cons, List.sum_cons]
    by_cases h : t.2.all (fun i => decide (i < n)) = true
    · simp only [h, ↓reduceIte, List.map_cons, List.sum_cons]
      have hterm : (t.2.map y).prod = (t.2.map (extend n x)).prod := by
        congr 1
        refine List.map_congr_left ?_
        intro i hi
        have hin : i < n := of_decide_eq_true (List.all_eq_true.mp h i hi)
        simp [extend, hin, hxy ⟨i, hin⟩]
      rw [hterm, ih']
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hzero : (t.2.map (extend n x)).prod = 0 := by
        rw [List.all_eq_true] at h
        push Not at h
        obtain ⟨i, hi, hni⟩ := h
        have hge : ¬ i < n := fun hlt => hni (decide_eq_true hlt)
        exact List.prod_eq_zero (List.mem_map.mpr ⟨i, hi, by simp [extend, hge]⟩)
      rw [hzero, mul_zero, zero_add, ih']

def sqC (p : C) : C :=
  p.flatMap fun t1 => p.map fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2)

lemma evalC_sqC (x : ℕ → ℚ) (p : C) :
    evalC x (sqC p) = (evalC x p) ^ 2 := by
  have mul_sum_left : ∀ (c : ℚ) (l : C),
      (l.map fun t2 => c * ((t2.1 : ℚ) * (t2.2.map x).prod)).sum = c * evalC x l := by
    intro c l
    induction l with
    | nil => simp [evalC]
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, evalC, ih]
      ring
  have sum_mul_right : ∀ (l : C) (c : ℚ),
      (l.map fun t1 => ((t1.1 : ℚ) * (t1.2.map x).prod) * c).sum = evalC x l * c := by
    intro l c
    induction l with
    | nil => simp [evalC]
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, evalC, ih]
      ring
  rw [sq, sqC, evalC_flatMap]
  have h1 : ∀ t1 : ℤ × List ℕ,
      evalC x (p.map fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2)) =
      ((t1.1 : ℚ) * (t1.2.map x).prod) * evalC x p := by
    intro t1
    unfold evalC
    rw [List.map_map]
    have : (List.map ((fun t : ℤ × List ℕ => (t.1 : ℚ) * (t.2.map x).prod) ∘
        fun t2 : ℤ × List ℕ => (t1.1 * t2.1, t1.2 ++ t2.2)) p) =
        p.map fun t2 => ((t1.1 : ℚ) * (t1.2.map x).prod) * ((t2.1 : ℚ) * (t2.2.map x).prod) := by
      refine List.map_congr_left fun t2 _ => ?_
      simp [Int.cast_mul, List.map_append, List.prod_append]
      ring
    rw [this]
    exact mul_sum_left _ p
  simp_rw [h1]
  exact sum_mul_right p (evalC x p)

def substC (g : ℕ → ℕ) (p : C) : C :=
  p.map fun t => (t.1, t.2.map g)

lemma evalC_substC (x : ℕ → ℚ) (g : ℕ → ℕ) (p : C) :
    evalC x (substC g p) = evalC (x ∘ g) p := by
  simp [evalC, substC, List.map_map, Function.comp_def]

noncomputable def encodeMvPoly {k : ℕ} (P : MvPolynomial (Fin k) ℤ) : C :=
  P.support.toList.map fun d =>
    (P.coeff d, (List.finRange k).flatMap fun j => List.replicate (d j) j.val)

lemma evalC_encodeMvPoly {k : ℕ} (P : MvPolynomial (Fin k) ℤ) (x : ℕ → ℚ) :
    evalC x (encodeMvPoly P) = MvPolynomial.aeval (fun j : Fin k => x j.val) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [evalC, encodeMvPoly, List.map_map, Function.comp_def]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, ← Finset.sum_eq_multiset_sum]
  congr 1
  ext d
  congr 1
  · have prod_flatMap_eq : ∀ (l : List (Fin k)) (f : Fin k → List ℕ),
        ((l.flatMap f).map x).prod = (l.map fun a => ((f a).map x).prod).prod := by
      intro l f
      induction l with
      | nil => simp
      | cons a as ih => simp [List.map_append, List.prod_append, ih]
    have hprod : (((List.finRange k).flatMap fun j => List.replicate (d j) j.val).map x).prod =
        ∏ j : Fin k, x j.val ^ d j := by
      rw [prod_flatMap_eq]
      have : (List.finRange k).map (fun j => ((List.replicate (d j) j.val).map x).prod) =
          List.ofFn (fun j : Fin k => x j.val ^ d j) := by
        rw [List.ofFn_eq_map]
        congr 1
        ext j
        simp [List.map_replicate, List.prod_replicate]
      rw [this, List.prod_ofFn]
    rw [hprod]

lemma list_sum_sq_nonneg (l : List ℚ) : 0 ≤ (l.map (· ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have : 0 ≤ a ^ 2 := sq_nonneg a
    linarith

lemma sq_add_sum_sq_eq_zero {a : ℚ} {l : List ℚ} :
    a ^ 2 + (l.map (· ^ 2)).sum = 0 ↔ a = 0 ∧ ∀ b ∈ l, b = 0 := by
  constructor
  · intro h
    have h1 : 0 ≤ a ^ 2 := sq_nonneg a
    have h2 : 0 ≤ (l.map (· ^ 2)).sum := list_sum_sq_nonneg l
    have ha : a = 0 := by nlinarith
    refine ⟨ha, ?_⟩
    have hl : (l.map (· ^ 2)).sum = 0 := by linarith
    clear h h1 h2 ha a
    induction l with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons] at hl
      have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
      have hbs0 : 0 ≤ (bs.map (· ^ 2)).sum := list_sum_sq_nonneg bs
      have hb : b = 0 := by nlinarith
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact hb
      · exact ih (by linarith) c hmem
  · rintro ⟨rfl, hl⟩
    have : (l.map (· ^ 2)).sum = 0 := by
      induction l with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [hl b (List.mem_cons_self ..), zero_pow (by norm_num), zero_add]
        exact ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
    simp [this]

lemma primrec_filterC : Primrec₂ filterC := by
  have heq : ∀ (n : ℕ) (p : C), filterC n p =
      p.flatMap (fun t => bif t.2.all (fun i => decide (i < n)) then [t] else []) := by
    intro n p
    induction p with
    | nil => simp [filterC]
    | cons t ts ih =>
      simp only [filterC, List.filter_cons, List.flatMap_cons] at ih ⊢
      cases h : t.2.all (fun i => decide (i < n)) <;> simp [ih]
  refine Primrec.of_eq
    (f := fun x : ℕ × C =>
      x.2.flatMap (fun t => bif t.2.all (fun i => decide (i < x.1)) then [t] else []))
    ?_ (fun ⟨n, p⟩ => (heq n p).symm)
  refine Primrec.list_flatMap Primrec.snd ?_
  have hlt : Primrec (fun y : ((ℕ × C) × (ℤ × List ℕ)) × ℕ => decide (y.2 < y.1.1.1)) := by
    have hlt_ite : Primrec (fun y : ((ℕ × C) × (ℤ × List ℕ)) × ℕ =>
        if y.2 < y.1.1.1 then true else false) :=
      Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.const true) (Primrec.const false)
    exact Primrec.of_eq hlt_ite (fun y => by by_cases h : y.2 < y.1.1.1 <;> simp [h])
  have hall : Primrec (fun x : (ℕ × C) × (ℤ × List ℕ) =>
      x.2.2.all (fun i => decide (i < x.1.1))) :=
    Primrec.list_all (Primrec.snd.comp Primrec.snd) hlt
  exact Primrec.cond hall (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const [])

lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  let g : ℕ × ℕ → ℕ := fun p =>
    let sa := p.1 % 2
    let na := p.1 / 2
    let sb := p.2 % 2
    let nb := p.2 / 2
    if sa = 0 then
      if sb = 0 then 2 * (na * nb)
      else if na * (nb + 1) = 0 then 0 else 2 * (na * (nb + 1) - 1) + 1
    else
      if sb = 0 then if (na + 1) * nb = 0 then 0 else 2 * ((na + 1) * nb - 1) + 1
      else 2 * ((na + 1) * (nb + 1))
  have hg : Primrec g := by
    have hsa : Primrec (fun p : ℕ × ℕ => p.1 % 2) := Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)
    have hna : Primrec (fun p : ℕ × ℕ => p.1 / 2) := Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
    have hsb : Primrec (fun p : ℕ × ℕ => p.2 % 2) := Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)
    have hnb : Primrec (fun p : ℕ × ℕ => p.2 / 2) := Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
    have hneg : ∀ (u : ℕ × ℕ → ℕ), Primrec u →
        Primrec (fun p : ℕ × ℕ => if u p = 0 then 0 else 2 * (u p - 1) + 1) := fun u hu =>
      Primrec.ite (Primrec.eq.comp hu (Primrec.const 0)) (Primrec.const 0)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hu (Primrec.const 1))) (Primrec.const 1))
    refine Primrec.ite (Primrec.eq.comp hsa (Primrec.const 0)) ?_ ?_
    · refine Primrec.ite (Primrec.eq.comp hsb (Primrec.const 0)) ?_ ?_
      · exact Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hna hnb)
      · exact hneg _ (Primrec.nat_mul.comp hna (Primrec.nat_add.comp hnb (Primrec.const 1)))
    · refine Primrec.ite (Primrec.eq.comp hsb (Primrec.const 0)) ?_ ?_
      · exact hneg _ (Primrec.nat_mul.comp (Primrec.nat_add.comp hna (Primrec.const 1)) hnb)
      · exact Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_mul.comp (Primrec.nat_add.comp hna (Primrec.const 1)) (Primrec.nat_add.comp hnb (Primrec.const 1)))
  have hdec : Primrec (fun n : ℕ => (Encodable.decode (α := ℤ) n).getD 0) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const 0)
  have henc_ofNat : ∀ n : ℕ, Encodable.encode (Int.ofNat n) = 2 * n := by
    intro n
    simp only [Encodable.encode, Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.natSumNatEquivNat,
      Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.boolProdNatEquivNat, Equiv.boolProdEquivSum,
      Equiv.symm_mk, Sum.elim_inl, Function.uncurry, Nat.bit, Bool.cond_false, id_eq]
  have henc_negSucc : ∀ n : ℕ, Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
    intro n
    simp only [Encodable.encode, Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.natSumNatEquivNat,
      Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.boolProdNatEquivNat, Equiv.boolProdEquivSum,
      Equiv.symm_mk, Sum.elim_inr, Function.uncurry, Nat.bit, Bool.cond_true, id_eq]
  have hdec_even : ∀ n : ℕ, (Encodable.decode (α := ℤ) (2 * n)).getD 0 = Int.ofNat n := by
    intro n
    rw [← henc_ofNat n, Encodable.encodek]
    rfl
  have hdec_odd : ∀ n : ℕ, (Encodable.decode (α := ℤ) (2 * n + 1)).getD 0 = Int.negSucc n := by
    intro n
    rw [← henc_negSucc n, Encodable.encodek]
    rfl
  refine Primrec.of_eq
    (hdec.comp (hg.comp (Primrec.pair (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))) ?_
  intro ⟨a, b⟩
  cases a with
  | ofNat n =>
    cases b with
    | ofNat k =>
      rw [henc_ofNat n, henc_ofNat k]
      simp only [g, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [hdec_even]
      rfl
    | negSucc k =>
      rw [henc_ofNat n, henc_negSucc k]
      cases n with
      | zero =>
        simp only [g, Nat.mul_zero, Nat.zero_mod, ↓reduceIte, Nat.add_mod, Nat.mul_mod_right,
          Nat.zero_add, Nat.zero_div]
        have : (Encodable.decode (α := ℤ) 0).getD 0 = 0 := hdec_even 0
        simpa using this
      | succ n =>
        have h1 : (2 * (n + 1)) % 2 = 0 := by omega
        have h2 : (2 * (n + 1)) / 2 = n + 1 := by omega
        have h3 : (2 * k + 1) % 2 = 1 := by omega
        have h4 : (2 * k + 1) / 2 = k := by omega
        simp only [g, h1, h2, h3, h4, ↓reduceIte, one_ne_zero]
        have hne : (n + 1) * (k + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
        simp only [hne, ↓reduceIte]
        rw [hdec_odd]
        have hsub : ((n + 1) * (k + 1) - 1 : ℕ) + 1 = (n + 1) * (k + 1) :=
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)
        simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]
        have hsubZ : (((n + 1) * (k + 1) - 1 : ℕ) : ℤ) + 1 = (((n + 1) * (k + 1) : ℕ) : ℤ) := by
          exact_mod_cast hsub
        push_cast at hsubZ ⊢
        linarith
  | negSucc n =>
    cases b with
    | ofNat k =>
      rw [henc_negSucc n, henc_ofNat k]
      cases k with
      | zero =>
        have h1 : (2 * n + 1) % 2 = 1 := by omega
        have h2 : (2 * n + 1) / 2 = n := by omega
        simp only [g, h1, h2, Nat.mul_zero, Nat.zero_mod, Nat.zero_div, ↓reduceIte, one_ne_zero]
        have : (Encodable.decode (α := ℤ) 0).getD 0 = 0 := hdec_even 0
        simpa using this
      | succ k =>
        have h1 : (2 * n + 1) % 2 = 1 := by omega
        have h2 : (2 * n + 1) / 2 = n := by omega
        have h3 : (2 * (k + 1)) % 2 = 0 := by omega
        have h4 : (2 * (k + 1)) / 2 = k + 1 := by omega
        simp only [g, h1, h2, h3, h4, ↓reduceIte, one_ne_zero]
        have hne : (n + 1) * (k + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
        simp only [hne, ↓reduceIte]
        rw [hdec_odd]
        have hsub : ((n + 1) * (k + 1) - 1 : ℕ) + 1 = (n + 1) * (k + 1) :=
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)
        simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]
        have hsubZ : (((n + 1) * (k + 1) - 1 : ℕ) : ℤ) + 1 = (((n + 1) * (k + 1) : ℕ) : ℤ) := by
          exact_mod_cast hsub
        push_cast at hsubZ ⊢
        linarith
    | negSucc k =>
      rw [henc_negSucc n, henc_negSucc k]
      have h1 : (2 * n + 1) % 2 = 1 := by omega
      have h2 : (2 * n + 1) / 2 = n := by omega
      have h3 : (2 * k + 1) % 2 = 1 := by omega
      have h4 : (2 * k + 1) / 2 = k := by omega
      simp only [g, h1, h2, h3, h4, ↓reduceIte, one_ne_zero]
      rw [hdec_even]
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
      push_cast
      ring

lemma primrec_sqC : Primrec sqC := by
  refine Primrec.list_flatMap Primrec.id ?_
  refine Primrec.list_map (Primrec.fst) ?_
  have hc : Primrec (fun x : (C × (ℤ × List ℕ)) × (ℤ × List ℕ) => x.1.2.1 * x.2.1) :=
    primrec_int_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
  have hl : Primrec (fun x : (C × (ℤ × List ℕ)) × (ℤ × List ℕ) => x.1.2.2 ++ x.2.2) :=
    Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.pair hc hl

lemma primrec_substC (m : ℕ) (pcode : C) :
    Primrec (fun x : ℕ × ℕ => substC (fun j => if j = 0 then x.2 else x.1 + x.2 * m + (j - 1)) pcode) := by
  unfold substC
  refine Primrec.list_map (Primrec.const pcode) ?_
  refine Primrec.pair (Primrec.fst.comp Primrec.snd) ?_
  refine Primrec.list_map (Primrec.snd.comp Primrec.snd) ?_
  have hj : Primrec (fun y : ((ℕ × ℕ) × (ℤ × List ℕ)) × ℕ => y.2) := Primrec.snd
  have hn : Primrec (fun y : ((ℕ × ℕ) × (ℤ × List ℕ)) × ℕ => y.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun y : ((ℕ × ℕ) × (ℤ × List ℕ)) × ℕ => y.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  refine Primrec.ite (Primrec.eq.comp hj (Primrec.const 0)) hi ?_
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp hn (Primrec.nat_mul.comp hi (Primrec.const m)))
    (Primrec.nat_sub.comp hj (Primrec.const 1))

end Conjectures.CenterManuscripts.HqqLocalizationCompilerAux

theorem Conjectures.CenterManuscripts.HqqLocalizationCompiler : (by
  classical
  exact let C := List (ℤ × List ℕ); let poly := fun (n : ℕ) (p : C) => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; let Q := fun d : ℕ × C => ∃ x : Fin d.1 → ℚ, MvPolynomial.aeval x (poly d.1 d.2) = 0; ∀ S : ℕ → Prop, (∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, ∀ q : ℚ, ((∀ p ∈ q.den.primeFactors, S p) ↔ ∃ x : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q x : Fin (m+1) → ℚ) P = 0)) → ManyOneReducible (fun d : ℕ × C => ∃ x : Fin d.1 → ℚ, (∀ i, ∀ p ∈ (x i).den.primeFactors, S p) ∧ MvPolynomial.aeval x (poly d.1 d.2) = 0) Q) := by
  classical
  dsimp only
  intro S ⟨m, P, hP⟩
  let pcode : Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.C :=
    Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.encodeMvPoly P
  let pcodeSq := Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.sqC pcode
  let g (n i j : ℕ) : ℕ := if j = 0 then i else n + i * m + (j - 1)
  let f (d : ℕ × Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.C) :
      ℕ × Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.C :=
    (d.1 + d.1 * m,
      Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.sqC
        (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.filterC d.1 d.2) ++
      (List.range d.1).flatMap fun i =>
        Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.substC (g d.1 i) pcodeSq)
  refine ⟨f, ?_, ?_⟩
  · -- Computable f
    have h1 : Primrec (fun d : ℕ × Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.C => d.1 + d.1 * m) :=
      Primrec.nat_add.comp Primrec.fst (Primrec.nat_mul.comp Primrec.fst (Primrec.const m))
    have h2 : Primrec (fun d : ℕ × Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.C =>
        Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.sqC
          (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.filterC d.1 d.2)) :=
      Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.primrec_sqC.comp
        (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.primrec_filterC.comp Primrec.fst Primrec.snd)
    have h3 : Primrec (fun d : ℕ × Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.C =>
        (List.range d.1).flatMap fun i =>
          Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.substC (g d.1 i) pcodeSq) := by
      refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) ?_
      exact (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.primrec_substC m pcodeSq).comp
        (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
    exact (Primrec.pair h1 (Primrec.list_append.comp h2 h3)).to_comp
  · -- Equivalence
    intro ⟨n, p⟩
    dsimp only [f]
    let N := n + n * m
    constructor
    · rintro ⟨x, hxS, hx0⟩
      have hw : ∀ i : Fin n, ∃ w : Fin m → ℚ,
          MvPolynomial.aeval (Fin.cons (x i) w : Fin (m + 1) → ℚ) P = 0 :=
        fun i => (hP (x i)).mp (hxS i)
      choose w hweq using hw
      let y : Fin N → ℚ := fun k =>
        if hk : k.val < n then x ⟨k.val, hk⟩
        else if hm : 0 < m then
          have hdiv : (k.val - n) / m < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          have hmod : (k.val - n) % m < m := Nat.mod_lt _ hm
          w ⟨(k.val - n) / m, hdiv⟩ ⟨(k.val - n) % m, hmod⟩
        else 0
      refine ⟨y, ?_⟩
      rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.aeval_poly_eq_evalC]
      rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_append]
      rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_sqC]
      rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_flatMap]
      rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_filterC n p x
        (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend N y) (fun i => by
        simp [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend, y, i.isLt,
          show i.val < N by omega])]
      have hx0' : Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC
          (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend n x) p = 0 := by
        rwa [← Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.aeval_poly_eq_evalC]
      have hsum_zero : ((List.range n).map fun i =>
          Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC
            (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend N y)
            (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.substC (g n i) pcodeSq)).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        have hin : i < n := List.mem_range.mp hi
        rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_substC]
        rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_sqC]
        rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_encodeMvPoly]
        have harg : (fun j : Fin (m + 1) =>
            (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend N y ∘ g n i) j.val) =
            Fin.cons (x ⟨i, hin⟩) (w ⟨i, hin⟩) := by
          ext j
          refine Fin.cases ?_ ?_ j
          · simp [g, Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend, y, hin,
              show i < N by omega]
          · intro k
            have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
            have hlt : n + i * m + k.val < N := by
              have : i * m + k.val < n * m := by
                calc i * m + k.val < i * m + m := by omega
                  _ = (i + 1) * m := by ring
                  _ ≤ n * m := Nat.mul_le_mul_right m hin
              omega
            have hge : ¬ (n + i * m + k.val < n) := by omega
            have hsub : n + i * m + k.val - n = i * m + k.val := by omega
            have hdiv : (i * m + k.val) / m = i := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt k.isLt, zero_add]
            have hmod : (i * m + k.val) % m = k.val := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
            simp [g, Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend, y, hlt, hge, hm,
              hsub, hdiv, hmod]
        rw [harg, hweq ⟨i, hin⟩, zero_pow (by norm_num)]
      rw [hx0', hsum_zero]
      ring
    · rintro ⟨y, hy⟩
      rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.aeval_poly_eq_evalC] at hy
      rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_append] at hy
      rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_sqC] at hy
      rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_flatMap] at hy
      have hmap_eq : ((List.range n).map fun i =>
          Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC
            (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend N y)
            (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.substC (g n i) pcodeSq)) =
          ((List.range n).map fun i =>
            Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC
              (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend N y ∘ g n i) pcode).map (· ^ 2) := by
        simp only [List.map_map, Function.comp_def, pcodeSq,
          Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_substC,
          Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_sqC]
      rw [hmap_eq] at hy
      obtain ⟨hmain, hrest⟩ := Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.sq_add_sum_sq_eq_zero.mp hy
      let x : Fin n → ℚ := fun i => y ⟨i.val, by omega⟩
      refine ⟨x, ?_, ?_⟩
      · intro i
        apply (hP (x i)).mpr
        let w : Fin m → ℚ := fun k =>
          y ⟨n + i.val * m + k.val, by
            have : i.val * m + k.val < n * m := by
              calc i.val * m + k.val < i.val * m + m := by omega
                _ = (i.val + 1) * m := by ring
                _ ≤ n * m := Nat.mul_le_mul_right m i.isLt
            omega⟩
        refine ⟨w, ?_⟩
        have hzero_i := hrest _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
        rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_encodeMvPoly] at hzero_i
        have harg : (fun j : Fin (m + 1) =>
            (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend N y ∘ g n i.val) j.val) =
            Fin.cons (x i) w := by
          ext j
          refine Fin.cases ?_ ?_ j
          · simp [g, Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend, x,
              show i.val < N by omega]
          · intro k
            have hlt : n + i.val * m + k.val < N := by
              have : i.val * m + k.val < n * m := by
                calc i.val * m + k.val < i.val * m + m := by omega
                  _ = (i.val + 1) * m := by ring
                  _ ≤ n * m := Nat.mul_le_mul_right m i.isLt
              omega
            simp [g, Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend, w, hlt]
        rwa [harg] at hzero_i
      · rw [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.aeval_poly_eq_evalC]
        rw [← Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.evalC_filterC n p x
          (Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend N y) (fun i => by
          simp [Conjectures.CenterManuscripts.HqqLocalizationCompilerAux.extend, x,
            show i.val < N by omega])]
        exact hmain
