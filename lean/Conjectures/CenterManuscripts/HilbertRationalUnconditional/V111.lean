import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V110
import Conjectures.CenterManuscripts.FieldBoundedRootTable

private def packTerms (l : List (ℤ × ℕ × ℕ)) :=
  l.map fun t => ([(t.1 : ℚ)], t.2)

private def atZero (v : List ℚ) : ℚ := v.head?.getD 0

private def unpackPairs (v : List (List ℚ × List ℚ)) :=
  v.map fun t => (atZero t.1, atZero t.2)

private lemma unpackZero (v : List ℚ) :
    Polynomial.aeval (0 : ℚ)
      (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum =
      atZero v := by
  cases v with
  | nil => simp [atZero]
  | cons x xs =>
    have h (t : List ℚ) (i : ℕ) : Polynomial.aeval (0 : ℚ)
        ((t.zipIdx (i+1)).map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 :
          ℚ × ℕ → Polynomial ℚ)).sum = 0 := by
      induction t generalizing i with
      | nil => simp
      | cons y ys ih =>
        rw [List.zipIdx_cons, List.map_cons, List.sum_cons, map_add, ih (i+1)]
        simp
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, map_add, h xs 0]
    simp [atZero]

set_option maxHeartbeats 3200000 in
theorem Conjectures.CenterManuscripts.HilbertRationalHighList : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; ∃ b : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec b ∧ ∀ l, high l → ∃ v ∈ b l, v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l)) := by
  classical
  intro poly Z high
  obtain ⟨F, cF, hF⟩ := Conjectures.CenterManuscripts.FieldHighPointList
  have cp : Primrec packTerms := by
    apply Primrec.list_map Primrec.id
    exact ((Primrec.list_cons.comp (RootC.castP.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.const [])).pair (Primrec.snd.comp Primrec.snd)).to₂
  have cz : Primrec atZero := Primrec.option_getD.comp Primrec.list_head? (Primrec.const 0)
  have cu : Primrec unpackPairs := by
    apply Primrec.list_map Primrec.id
    exact ((cz.comp (Primrec.fst.comp Primrec.snd)).pair
      (cz.comp (Primrec.snd.comp Primrec.snd))).to₂
  refine ⟨fun l => Part.map unpackPairs (F ([0,1], packTerms l)), ?_, ?_⟩
  · exact (cF.comp ((Primrec.const [0,1]).pair cp).to_comp).map
      (cu.comp Primrec.snd).to₂.to_comp
  intro l hl
  have hv : minpoly ℚ (0:ℚ) =
      (([0,1] : List ℚ).zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 :
        ℚ × ℕ → Polynomial ℚ)).sum ∧ Algebra.adjoin ℚ ({0} : Set ℚ) = ⊤ := by
    constructor
    · simp [minpoly.zero, List.zipIdx_cons]
    · exact Algebra.eq_top_iff.mpr fun x => (Algebra.adjoin ℚ ({0} : Set ℚ)).algebraMap_mem x
  specialize hF ℚ 0 [0,1] hv (packTerms l)
  simp only [unpackZero, packTerms, List.map_map, Function.comp_def, atZero,
    List.head?_cons, Option.getD_some] at hF
  dsimp only [high, Z, poly] at hl ⊢
  have intA {R : Type} [CommRing R] [Algebra ℤ R] (z : ℤ) :
      algebraMap ℤ R z = (z : R) := by
    simp
  simp only [intA, map_list_sum, List.map_map, Function.comp_def, map_mul, map_pow,
    MvPolynomial.map_C, MvPolynomial.map_X, map_intCast,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hl hF ⊢
  obtain ⟨w,hw,hd,he⟩ := hF hl.1 hl.2
  exact ⟨unpackPairs w, Part.mem_map _ hw, hd, he⟩
