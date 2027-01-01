import Line145
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable {ι : Type} (S : Subalgebra L (ι → L))
abbrev Mat (n : ℕ) (L : Type) := Matrix (Fin n) (Fin n) L

def Regular (g : ι → Mat n L) := ∀ i j, (fun x => g x i j) ∈ S

theorem constant (x : Mat n L) : Regular S (fun _ => x) := fun _ _ => const_mem S _

theorem product {g h : ι → Mat n L} (hg : Regular S g) (hh : Regular S h) :
    Regular S (fun x => g x * h x) := by
  intro i j
  have e : (fun x => (g x * h x) i j) =
      ∑ k : Fin n, (fun x => g x i k) * (fun x => h x k j) := by
    funext x
    simp only [Finset.sum_apply,Pi.mul_apply,Matrix.mul_apply]
  rw [e]
  exact S.sum_mem (fun k _ => S.mul_mem (hg i k) (hh k j))

theorem compare_line [Infinite K] {g h : L → Mat n L} (hg : Regular (line L) g)
    (hh : Regular (line L) h) (e : ∀ x : K, g (algebraMap K L x) = h (algebraMap K L x)) :
    ∀ x, g x = h x := by
  intro x
  apply Matrix.ext
  intro i j
  exact congrFun (line_eq (K := K) (hg i j) (hh i j) (fun y => by rw [e])) x

#print axioms compare_line
#print axioms product
