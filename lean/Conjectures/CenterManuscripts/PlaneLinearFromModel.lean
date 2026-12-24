import Mathlib
import Conjectures.CenterManuscripts.PlaneLinearAssembly
import Conjectures.CenterManuscripts.PlaneRationalFactors
import Conjectures.CenterManuscripts.PlaneOneDegree
import Conjectures.CenterManuscripts.PlaneHighNoOracle


theorem Conjectures.CenterManuscripts.PlaneLinearFromModel : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; (∃ b : List (ℤ × ℕ × ℕ) → Bool, Computable b ∧ ∀ l, (b l = true ↔ one l)) → (∀ l, high l → (Z l).Finite) → (∃ F : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec F ∧ ∀ l, one l → ∃ q ∈ F l, one q ∧ (∀ u, ¬ bad q u) ∧ ((poly q).totalDegree = (poly l).totalDegree ∨ (3 ≤ (poly q).totalDegree ∧ (poly q).totalDegree ≤ 16)) ∧ ((Z l).Infinite ↔ (Z q).Nonempty) ∧ ((Z l).Infinite ↔ (Z q).Infinite)) → (∃ L : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable L ∧ ∀ l, (let D := (poly l).totalDegree; ((Z l).Infinite ↔ (Z (L l)).Nonempty) ∧ ((Z (L l)).Nonempty ↔ (Z (L l)).Infinite) ∧ (0 < D → 3 * (poly (L l)).totalDegree ≤ 16 * D)))) := by
  intro poly Z absq high K par one bad htest hfin hmodel
  refine Conjectures.CenterManuscripts.PlaneLinearAssembly
    Conjectures.CenterManuscripts.PlaneRationalFactors ?_
  obtain ⟨d, cd, hd⟩ := htest
  obtain ⟨g, cg, hg⟩ := hmodel
  obtain ⟨f, cf, hf⟩ := Conjectures.CenterManuscripts.PlaneHighNoOracle hfin
  let reply (b : Bool) : List (ℤ × ℕ × ℕ) := cond b [] [(1,0,0)]
  have cr : Partrec (fun l => (f l).map reply) := by
    exact cf.map (g := fun _ b => reply b)
      (Computable.cond Computable.snd (Computable.const _) (Computable.const _))
  refine ⟨fun l => cond (d l) (g l) ((f l).map reply), Partrec.cond cd cg cr, ?_⟩
  intro l hl
  by_cases h : one l
  · simp only [(hd l).mpr h, cond_true]
    obtain ⟨q, hq, _, _, deg, good, more⟩ := hg l h
    refine ⟨q, hq, good, good.symm.trans more, ?_⟩
    have lo : 3 ≤ (poly l).totalDegree := Conjectures.CenterManuscripts.PlaneOneDegree l h
    change 3 * (poly q).totalDegree ≤ 16 * (poly l).totalDegree
    rcases deg with e|⟨_, e⟩ <;> omega
  · simp only [Bool.eq_false_iff.mpr (mt (hd l).mp h), cond_false]
    have alt : ¬ absq l ∨ high l ∨ par l :=
      or_iff_not_imp_left.mpr (fun na => or_iff_not_imp_left.mpr (fun nh =>
        Classical.byContradiction (fun np => h ⟨Classical.byContradiction na,nh,np⟩)))
    obtain ⟨b,hb,he⟩ := hf l hl alt
    refine ⟨reply b,Part.mem_map reply hb,?_⟩
    change ((Z l).Infinite ↔ (Z (reply b)).Nonempty) ∧
      ((Z (reply b)).Nonempty ↔ (Z (reply b)).Infinite) ∧
      3 * (poly (reply b)).totalDegree ≤ 16 * (poly l).totalDegree
    cases b
    · have nz : ¬ (Z l).Infinite := fun hh => Bool.false_ne_true (he.mpr hh)
      have eq : Z (reply false) = ∅ := by ext u; simp [Z,poly,reply]
      rw [eq]
      simp [nz, poly, reply]
    · have hz : (Z l).Infinite := he.mp rfl
      have eq : Z (reply true) = Set.univ := by ext u; simp [Z,poly,reply]
      rw [eq]
      simp [hz, Set.infinite_univ, poly, reply]

