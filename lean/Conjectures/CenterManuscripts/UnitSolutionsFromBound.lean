import Conjectures.CenterManuscripts.UnitBoxEnumeration
import Conjectures.CenterManuscripts.FieldPowerCanonical
import Conjectures.CenterManuscripts.FieldPowerInverse
import Conjectures.CenterManuscripts.FieldLocalizedDecision

private theorem eqUnitMem : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A × A × A → Bool, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x⁻¹); ∀ x : A, (f (l,b,x) = true ↔ U (val a x))) := by
  intro A P pol valid val Z
  obtain ⟨c, cc, hc⟩ := Conjectures.CenterManuscripts.FieldPowerCanonical
  obtain ⟨i, ci, hi⟩ := Conjectures.CenterManuscripts.FieldPowerInverse
  obtain ⟨d, cd, hd⟩ := Conjectures.CenterManuscripts.FieldLocalizedDecision
  let z : A × A × A → Bool := fun t => decide (c (t.1,t.2.2) = c (t.1,[]))
  let j : A × A × A → A := fun t => i (t.1,t.2.2)
  have cj : Computable j := ci.comp (Computable.fst.pair (Computable.snd.comp Computable.snd))
  have ce : Primrec₂ (fun x y : List ℚ => decide (x = y)) := Primrec.eq.decide
  have cz : Computable z := ce.to_comp.comp
    (cc.comp (Computable.fst.pair (Computable.snd.comp Computable.snd)))
    (cc.comp (Computable.fst.pair (Computable.const [])))
  refine ⟨fun t => !z t && (d t && d (t.1, t.2.1, j t)), ?_, ?_⟩
  · exact Primrec.and.to_comp.comp (Primrec.not.to_comp.comp cz)
      (Primrec.and.to_comp.comp cd
        (cd.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair cj))))
  intro K _ _ a l b hl hb hbi U x
  have he : c (l,x) = c (l,[]) ↔ val a x = 0 := by
    have h0 : val a [] = 0 := by simp [val, pol]
    rw [← h0]
    exact (hc K a l hl x).2.2 []
  have hx := hd K a l hl b x hb hbi
  have hy := hd K a l hl b (i (l,x)) hb hbi
  dsimp only [z, j, U]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    he, hx, hy]
  by_cases hn : val a x = 0
  · simp [hn]
  · have hinv : val a (i (l,x)) = (val a x)⁻¹ := by
      apply mul_left_cancel₀ hn
      rw [mul_inv_cancel₀ hn]
      exact (hi K a l hl x hn).1
    rw [← hinv]

open FieldPowerCanonicalAux


private theorem localEquationTest : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A × A × A → Bool, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x⁻¹); ∀ x : A, (f (l,b,x) = true ↔ U (val a x) ∧ U (1-val a x))) := by
  intro A P pol valid val Z
  obtain ⟨f, cf, hf⟩ := eqUnitMem
  obtain ⟨c, cc, hc⟩ := Conjectures.CenterManuscripts.FieldPowerCanonical
  let g : A × A × A → A := fun t =>
    vecAdd (c (t.1,[1])) ((c (t.1,t.2.2)).map ((-1 : ℚ) * ·))
  have cg : Computable g := vecAddC.comp
    (cc.comp (Computable.fst.pair (Computable.const [1])))
    (scaleVecC.comp (Computable.const (-1))
      (cc.comp (Computable.fst.pair (Computable.snd.comp Computable.snd))))
  refine ⟨fun t => f t && f (t.1,t.2.1,g t), ?_, ?_⟩
  · exact Primrec.and.to_comp.comp cf
      (cf.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair cg)))
  intro K _ _ a l b hl hb hbi U x
  have he : val a (g (l,b,x)) = 1 - val a x := by
    have hlen : (c (l,[1])).length = ((c (l,x)).map ((-1 : ℚ) * ·)).length := by
      rw [List.length_map, (hc K a l hl [1]).2.1, (hc K a l hl x).2.1]
    have h1 : val a [1] = 1 := by simp [val, pol]
    change Polynomial.aeval a (FieldPowerCanonicalAux.pol (vecAdd _ _)) = _
    rw [pol_vecAdd hlen, pol_scale, map_add, map_mul, map_neg, map_one, map_neg, map_one, neg_one_mul]
    change val a (c (l,[1])) + - val a (c (l,x)) = _
    have hca : val a (c (l,[1])) = val a [1] := (hc K a l hl [1]).1
    have hcx : val a (c (l,x)) = val a x := (hc K a l hl x).1
    rw [hca, hcx, h1, sub_eq_add_neg]
  have hspec : ∀ y, f (l,b,y) = true ↔ U (val a y) := hf K a l b hl hb hbi
  change (f (l,b,x) && f (l,b,g (l,b,x))) = true ↔ _
  rw [Bool.and_eq_true, hspec, hspec, he]



open Computable

private theorem unitDedup : Primrec (List.dedup : List (List ℚ) → List (List ℚ)) := by
  let step := fun t : List ℚ × List (List ℚ) => if t.1 ∈ t.2 then t.2 else t.1 :: t.2
  have mem : PrimrecPred fun t : List ℚ × List (List ℚ) => t.1 ∈ t.2 :=
    (Primrec.eq.exists_mem_list.comp Primrec.snd Primrec.fst).of_eq (by intro t; simp)
  have cs : Primrec step := Primrec.ite mem Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)
  have hh : Primrec₂ (fun _ : List (List ℚ) => step) := (cs.comp Primrec.snd).to₂
  apply (Primrec.list_foldr Primrec.id (Primrec.const []) hh).of_eq
  intro l
  simp only [id_eq]
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih, List.dedup_cons']; simp [step]

theorem Conjectures.CenterManuscripts.UnitSolutionsFromBound : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let small := fun (n : ℕ) (v : A) => v.length ≤ n ∧ ∀ z ∈ v, z.num.natAbs ≤ n ∧ z.den ≤ n; (∃ B : A × A →. ℕ, Partrec B ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x⁻¹); ∃ n ∈ B (l,b), ∀ x : K, U x → U (1-x) → ∃ v : A, small n v ∧ val a v = x) → (∃ F : A × A →. List A, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x⁻¹); ∃ v ∈ F (l,b), let w := v.map (val a); w.Nodup ∧ ∀ x : K, (x ∈ w ↔ U x ∧ U (1-x)))) := by
  intro A P pol valid val Z small
  rintro ⟨B, cb, hb⟩
  obtain ⟨d, cd, hd⟩ := localEquationTest
  obtain ⟨c, cc, hc⟩ := Conjectures.CenterManuscripts.FieldPowerCanonical
  obtain ⟨e, ce, he⟩ := Conjectures.CenterManuscripts.UnitBoxEnumeration
  let step := fun (t : (A × A) × ℕ) (v : A × List A) =>
    cond (d (t.1.1,t.1.2,v.1)) (c (t.1.1,v.1) :: v.2) v.2
  let collect := fun t : (A × A) × ℕ =>
    (e t.2).foldr (fun x r => step t (x,r)) []
  have cs : Computable₂ step := by
    have cl : Computable (fun t : ((A × A) × ℕ) × (A × List A) => t.1.1.1) :=
      fst.comp (fst.comp fst)
    exact (Computable.cond
      (cd.comp (cl.pair ((snd.comp (fst.comp fst)).pair (fst.comp snd))))
      (list_cons.comp (cc.comp (cl.pair (fst.comp snd))) (snd.comp snd))
      (snd.comp snd)).to₂
  have cg : Computable collect :=
    FieldPowerCanonicalAux.foldC (ce.comp snd) (const []) cs
  refine ⟨fun t => (B t).map (fun n => (collect (t,n)).dedup),
    cb.map (unitDedup.to_comp.comp cg).to₂, ?_⟩
  intro K _ _ a l b hl hbn hbi U
  obtain ⟨n, hn, cover⟩ := hb K a l b hl hbn hbi
  refine ⟨(collect ((l,b),n)).dedup, Part.mem_map _ hn, ?_⟩
  have hm : ∀ v, v ∈ (collect ((l,b),n)).dedup ↔
      ∃ x ∈ e n, d (l,b,x) = true ∧ c (l,x) = v := by
    intro v
    rw [List.mem_dedup]
    change v ∈ (e n).foldr (fun x r => cond (d (l,b,x)) (c (l,x) :: r) r) [] ↔ _
    induction e n with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, List.mem_cons, or_and_right, exists_or, exists_eq_left]
      cases h : d (l,b,x) <;> simp only [Bool.cond_false, Bool.cond_true, Bool.false_eq_true, false_and, true_and, false_or, List.mem_cons, ih]
      exact or_congr eq_comm Iff.rfl
  have canon : ∀ v, val a (c (l,v)) = val a v := fun v => (hc K a l hl v).1
  have eqc : ∀ v w, c (l,v) = c (l,w) ↔ val a v = val a w := fun v => (hc K a l hl v).2.2
  have spec : ∀ v, d (l,b,v) = true ↔ U (val a v) ∧ U (1 - val a v) := hd K a l b hl hbn hbi
  constructor
  · apply (List.nodup_dedup _).map_on
    intro v hv w hw hvw
    obtain ⟨x, _, _, rfl⟩ := (hm v).mp hv
    obtain ⟨y, _, _, rfl⟩ := (hm w).mp hw
    apply (eqc x y).mpr
    change val a (c (l,x)) = val a (c (l,y)) at hvw
    rwa [canon,canon] at hvw
  intro x
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨y, _, hy, rfl⟩ := (hm v).mp hv
    rw [canon]
    exact (spec y).mp hy
  · rintro ⟨hx,hy⟩
    obtain ⟨v, hv, hva⟩ := cover x hx hy
    change val a v = x at hva
    refine ⟨c (l,v), (hm _).mpr ⟨v, ((he n).2 v).mpr hv, (spec v).mpr ?_, rfl⟩,
      (canon v).trans hva⟩
    rw [hva]
    exact ⟨hx,hy⟩
