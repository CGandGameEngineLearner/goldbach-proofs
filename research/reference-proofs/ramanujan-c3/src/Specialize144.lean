import AlignedConsequence143
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

theorem point [IsAlgClosed K] (E : Type) [Field E] [Algebra K E] [Module.Finite K E] :
    Nonempty (E →ₐ[K] K) := ⟨IsAlgClosed.lift⟩

theorem specialize [IsAlgClosed K] (s : Set L) (hs : s.Finite) :
    ∃ A : Subalgebra K L, s ⊆ A ∧ Nonempty (A →ₐ[K] K) := by
  classical
  let A := Algebra.adjoin K s
  have : Algebra.FiniteType K A := A.fg_iff_finiteType.mp ⟨hs.toFinset,by simp [A]⟩
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  obtain ⟨g⟩ := point (K := K) (A ⧸ m)
  exact ⟨A,Algebra.subset_adjoin,⟨g.comp (Ideal.Quotient.mkₐ K m)⟩⟩

def Rel (x : L) (y : K) : Prop := ∃ a : A, a.val = x ∧ f a = y

theorem base (x : K) : Rel f (algebraMap K L x) x :=
  ⟨algebraMap K A x,rfl,f.commutes x⟩

theorem unique {x : L} {y z : K} (h : Rel f x y) (g : Rel f x z) : y = z := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  rw [show b = a from Subtype.ext hb]

#print axioms specialize
#print axioms unique
