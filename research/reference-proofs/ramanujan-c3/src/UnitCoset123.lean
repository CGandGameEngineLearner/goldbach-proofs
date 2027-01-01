import Extract123
namespace ResearchSupport.Defs.Ramanujan.C3
open Module WordComparison
noncomputable section
variable {W Δ : Type} [Group W] [Group Δ] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {H : Type} [Group H] [TopologicalSpace H]

variable [IsTopologicalGroup H] (K : Subgroup H) (ho : IsOpen (K : Set H))
def unitCoset : (cosetModule K ho).V := Finsupp.single (↑(1 : H) : H ⧸ K) 1

theorem cyclic_compare (N : SmoothModule H)
    (f g : (cosetModule K ho).V →ₗ[ℂ] N.V)
    (hf : ∀ a x, f ((cosetModule K ho).π a x) = N.π a (f x))
    (hg : ∀ a x, g ((cosetModule K ho).π a x) = N.π a (g x))
    (he : f (unitCoset K ho) = g (unitCoset K ho)) : f = g := by
  apply Finsupp.lhom_ext
  intro q c
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  have ha : Finsupp.single (↑a : H ⧸ K) c =
      c • (cosetModule K ho).π a (unitCoset K ho) := by
    change _ = c • permute a (Finsupp.single (↑(1 : H) : H ⧸ K) (1 : ℂ))
    rw [permute_single,Finsupp.smul_single,smul_eq_mul,mul_one]
    change _ = Finsupp.single (↑(a*1) : H ⧸ K) c
    rw [mul_one]
  rw [ha]
  exact (map_smul f c ((cosetModule K ho).π a (unitCoset K ho))).trans
    ((congrArg (fun y : N.V => c • y) ((hf a _).trans
      ((congrArg (N.π a) he).trans (hg a _).symm))).trans
       (map_smul g c ((cosetModule K ho).π a (unitCoset K ho))).symm)

#print axioms cyclic_compare
