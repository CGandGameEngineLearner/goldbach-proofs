import Mathlib

namespace VerticalSlice
open MvPolynomial

noncomputable def slice (a : ℚ) (P : MvPolynomial (Fin 2) ℤ) :=
  aeval ![Polynomial.C a, Polynomial.X] P

lemma specialize (a : ℚ) (P : MvPolynomial (Fin 2) ℤ)
    {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℤ A] (y : A) :
    Polynomial.aeval y (slice a P) = aeval ![algebraMap ℚ A a,y] P := by
  unfold slice
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q ip iq => simp only [map_add,ip,iq]
  | mul_X p i ip =>
    rw [map_mul,map_mul,map_mul,ip,aeval_X,aeval_X]
    fin_cases i <;> simp

end VerticalSlice
open VerticalSlice

theorem Conjectures.CenterManuscripts.SingleGenusOneBranch : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; (∃ f : List (ℤ × ℕ × ℕ) →. List ℚ, Partrec f ∧ ∀ l, one l → ∃ v ∈ f l, v.Nodup ∧ v.length ≤ 15 + ((poly l).totalDegree - 1).choose 2 ∧ ((Z l).Finite → ∀ u ∈ Z l, u.1 ∈ v)) → (∃ g : List (ℤ × ℕ × ℕ) × List ℚ →. List (ℤ × ℕ × ℕ), Partrec g ∧ ∀ l, one l → ∀ v : List ℚ, v.Nodup → ∃ w ∈ g (l,v), (poly w).totalDegree ≤ (poly l).totalDegree * (1 + v.length) ∧ Nonempty (Z w ≃ {u : ℚ × ℚ | u ∈ Z l ∧ u.1 ∉ v})) → (∃ f : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l, one l → ∃ w ∈ f l, ((Z l).Infinite ↔ (Z w).Nonempty) ∧ ((Z w).Nonempty ↔ (Z w).Infinite) ∧ (poly w).totalDegree ≤ (poly l).totalDegree * (16 + ((poly l).totalDegree - 1).choose 2))) := by
  classical
  intro poly Z absq high K par one bad
  rintro ⟨f,hf,af⟩ ⟨g,hg,ag⟩
  refine ⟨fun l => (f l).bind fun v => g (l,v),hf.bind hg,?_⟩
  intro l hl
  obtain ⟨v,hv,nd,le,all⟩ := af l hl
  obtain ⟨w,hw,deg,⟨e⟩⟩ := ag l hl v nd
  have fiber (a : ℚ) : {u : ℚ × ℚ | u ∈ Z l ∧ u.1 = a}.Finite := by
    have nz : slice a (poly l) ≠ 0 := by
      intro eq
      apply hl.2.2
      refine ⟨algebraMap ℚ (RatFunc K) a,RatFunc.X,?_,fun t => RatFunc.transcendental_X t.2⟩
      exact (specialize a (poly l) (RatFunc.X : RatFunc K)).symm.trans (by rw [eq,map_zero])
    refine Set.Finite.of_injOn (f := Prod.snd) ?_ ?_ (Polynomial.finite_setOfPred_isRoot nz)
    · rintro ⟨b,c⟩ ⟨hc,rfl⟩
      change MvPolynomial.aeval ![b,c] (poly l) = 0 at hc
      simpa [Polynomial.IsRoot,Polynomial.aeval_def] using
        (specialize b (poly l) c).trans hc
    rintro u hu t ht et
    exact Prod.ext (hu.2.trans ht.2.symm) et
  have forward (hi : (Z l).Infinite) : (Z w).Infinite := by
    have fin := v.toFinset.finite_toSet.biUnion (fun a _ => fiber a)
    have rest : {u : ℚ × ℚ | u ∈ Z l ∧ u.1 ∉ v}.Infinite := by
      refine (hi.sdiff fin).mono ?_
      intro u hu
      exact ⟨hu.1,fun h => hu.2 (Set.mem_iUnion₂.mpr
        ⟨u.1,List.mem_toFinset.mpr h,hu.1,rfl⟩)⟩
    let _ : Infinite {u : ℚ × ℚ | u ∈ Z l ∧ u.1 ∉ v} := Set.infinite_coe_iff.mpr rest
    exact Set.infinite_coe_iff.mp (Infinite.of_injective e.symm e.symm.injective)
  have back (hn : (Z w).Nonempty) : (Z l).Infinite := by
    obtain ⟨u,hu⟩ := hn
    obtain ⟨t,ht,hout⟩ := e ⟨u,hu⟩
    exact fun fin => hout (all fin t ht)
  exact ⟨w,Part.mem_bind_iff.mpr ⟨v,hv,hw⟩,⟨fun h => (forward h).nonempty,back⟩,
    ⟨fun h => forward (back h),Set.Infinite.nonempty⟩,
    deg.trans (Nat.mul_le_mul_left _ (by omega))⟩
