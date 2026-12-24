import Mathlib
import Conjectures.CenterManuscripts.SparseSingularEnumeration
import Conjectures.CenterManuscripts.FieldBoundedRootTable
import Conjectures.CenterManuscripts.PlaneGenusZeroOpen

theorem Conjectures.CenterManuscripts.SingleAbscissaMask : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; (∀ l, one l → {u | bad l u}.ncard < ((poly l).totalDegree - 1).choose 2) → (∃ f : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec f ∧ ∀ l, one l → ∃ v ∈ f l, v.Nodup ∧ v.length ≤ 16 ∧ (∀ u ∈ v, u ∈ Z l ∧ ¬ bad l u) ∧ ((Z l).Finite → ∀ u ∈ Z l, ¬ bad l u → u ∈ v)) → (∃ f : List (ℤ × ℕ × ℕ) →. List ℚ, Partrec f ∧ ∀ l, one l → ∃ v ∈ f l, v.Nodup ∧ v.length ≤ 15 + ((poly l).totalDegree - 1).choose 2 ∧ ((Z l).Finite → ∀ u ∈ Z l, u.1 ∈ v))) := by
  classical
  intro poly Z absq high K par one bad budget
  rintro ⟨f,hf,hf'⟩
  obtain ⟨g,hg,hg'⟩ := Conjectures.CenterManuscripts.SparseSingularEnumeration
  let join := fun p : (List (ℚ × ℚ) × List (ℚ × ℚ)) => ((p.1 ++ p.2).map Prod.fst).dedup
  have cj : Primrec join :=
    RootC.dedupP.comp (Primrec.list_map (Primrec.list_append.comp Primrec.fst Primrec.snd)
      (Primrec.fst.comp Primrec.snd).to₂)
  refine ⟨fun l => (f l).bind (fun a => (g l).map fun b => join (a,b)),
    hf.bind ((hg.comp Computable.fst).map
      ((cj.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to_comp.to₂)),?_⟩
  intro l hl
  obtain ⟨a,ha,_,len,_,good⟩ := hf' l hl
  obtain ⟨b,hb,nb,test⟩ := hg' l (PlaneG0.rational_irred (l := l) hl.1)
  have be (u) : u ∈ b ↔ bad l u := test u
  have eq : {u | bad l u} = (b.toFinset : Set (ℚ × ℚ)) := by
    ext u
    simp [be]
  have cb := budget l hl
  rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nb] at cb
  refine ⟨join (a,b),Part.mem_bind_iff.mpr ⟨a,ha,Part.mem_map (fun b => join (a,b)) hb⟩,
    List.nodup_dedup _,?_,?_⟩
  · have bd : (join (a,b)).length ≤ ((a++b).map Prod.fst).length := (List.dedup_sublist _).length_le
    rw [List.length_map,List.length_append] at bd
    omega
  intro z u hu
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨u,List.mem_append.mpr
    (if h : bad l u then .inr ((be u).mpr h) else .inl (good z u hu h)),rfl⟩)
