import Mat145
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable (g : L → Mat n L)
theorem substitute {ι : Type} (S : Subalgebra L (ι → L)) (hg : Regular (line L) g)
    (h : ι → L) (hh : h ∈ S) : Regular S (fun x => g (h x)) := by
  intro i j
  obtain ⟨p,hp⟩ := hg i j
  simp only [hp]
  exact poly_mem S p h hh

theorem ident : (fun x : L => x) ∈ line L :=
  ⟨Polynomial.X,fun _ => Polynomial.eval_X.symm⟩

theorem add_law [Infinite K] (hg : Regular (line L) g)
    (hm : ∀ x y : K, g (algebraMap K L x + algebraMap K L y) =
      g (algebraMap K L x) * g (algebraMap K L y)) :
    ∀ x y, g (x+y) = g x * g y := by
  have e (y : K) : ∀ x, g (x + algebraMap K L y) = g x * g (algebraMap K L y) := by
    refine compare_line (K := K) (substitute g _ hg (fun x => x + algebraMap K L y) ?_)
      (product _ hg (constant _ _)) (fun x => hm x y)
    exact (line L).add_mem ident (const_mem _ _)
  intro x
  refine compare_line (K := K) (substitute g _ hg (fun y => x+y) ?_)
    (product _ (constant _ _) hg) (fun y => e y x)
  exact (line L).add_mem (const_mem _ _) ident

#print axioms add_law
