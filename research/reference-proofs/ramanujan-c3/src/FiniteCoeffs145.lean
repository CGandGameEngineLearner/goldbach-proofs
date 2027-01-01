import SpecializedConsequence144
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

theorem poly (p : Polynomial L) : ∃ s : Set L, s.Finite ∧
    ∀ B : Subalgebra K L, s ⊆ B → ∃ q : Polynomial B, q.map B.val.toRingHom = p := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro x
    exact ⟨{x},Set.finite_singleton _,fun B h =>
      ⟨Polynomial.C ⟨x,h rfl⟩,by rw [Polynomial.map_C];rfl⟩⟩
  · rintro a b ⟨s,hs,u⟩ ⟨t,ht,v⟩
    refine ⟨s ∪ t,hs.union ht,fun B h => ?_⟩
    obtain ⟨c,hc⟩ := u B (Set.Subset.trans Set.subset_union_left h)
    obtain ⟨d,hd⟩ := v B (Set.Subset.trans Set.subset_union_right h)
    exact ⟨c+d,by rw [Polynomial.map_add,hc,hd]⟩
  intro k x ih
  obtain ⟨s,hs,u⟩ := ih
  refine ⟨s,hs,fun B h => ?_⟩
  obtain ⟨c,hc⟩ := u B h
  exact ⟨c * Polynomial.X,by rw [Polynomial.map_mul,Polynomial.map_X,hc,pow_succ,mul_assoc]⟩

theorem multi {σ : Type} (p : MvPolynomial σ L) : ∃ s : Set L, s.Finite ∧
    ∀ B : Subalgebra K L, s ⊆ B → ∃ q : MvPolynomial σ B, MvPolynomial.map B.val.toRingHom q = p := by
  refine MvPolynomial.induction_on (motive := fun z => ∃ s : Set L, s.Finite ∧
    ∀ B : Subalgebra K L, s ⊆ B → ∃ q : MvPolynomial σ B, MvPolynomial.map B.val.toRingHom q = z) p ?_ ?_ ?_
  · intro x
    exact ⟨{x},Set.finite_singleton _,fun B h =>
      ⟨MvPolynomial.C ⟨x,h rfl⟩,by rw [MvPolynomial.map_C];rfl⟩⟩
  · rintro a b ⟨s,hs,u⟩ ⟨t,ht,v⟩
    refine ⟨s ∪ t,hs.union ht,fun B h => ?_⟩
    obtain ⟨c,hc⟩ := u B (Set.Subset.trans Set.subset_union_left h)
    obtain ⟨d,hd⟩ := v B (Set.Subset.trans Set.subset_union_right h)
    exact ⟨c+d,by rw [map_add,hc,hd]⟩
  rintro a i ⟨s,hs,u⟩
  refine ⟨s,hs,fun B h => ?_⟩
  obtain ⟨c,hc⟩ := u B h
  exact ⟨c * MvPolynomial.X i,by rw [map_mul,MvPolynomial.map_X,hc]⟩

#print axioms poly
#print axioms multi

theorem joint [IsAlgClosed K] (P : Fin n → Fin n → Polynomial L)
    (Q : MvPolynomial (Fin n × Fin n) L) :
    ∃ B : Subalgebra K L, Nonempty (B →ₐ[K] K) ∧
      (∃ p : Fin n → Fin n → Polynomial B, ∀ i j, (p i j).map B.val.toRingHom = P i j) ∧
      ∃ q : MvPolynomial (Fin n × Fin n) B, MvPolynomial.map B.val.toRingHom q = Q := by
  choose s hs u using fun i j => poly (K := K) (P i j)
  obtain ⟨t,ht,v⟩ := multi (K := K) Q
  obtain ⟨B,hB,g⟩ := specialize (K := K) _ (ht.union
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => hs i j))
  refine ⟨B,g,?_,v B (Set.Subset.trans Set.subset_union_left hB)⟩
  have h (i j : Fin n) : s i j ⊆ B :=
    fun _ hx => hB (Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,hx⟩⟩))
  choose p hp using fun i j => u i j B (h i j)
  exact ⟨p,hp⟩

#print axioms joint
