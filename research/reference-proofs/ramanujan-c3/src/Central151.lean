import Trial151
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
namespace JointSelection
variable {I J A : Type}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} (ho : IsOpen (K : Set G))
attribute [local instance] SmoothModule.add SmoothModule.linear

def kernel (Z : BernsteinOperator G) : G ⧸ K →₀ ℂ :=
  Z.op (cosetModule K ho) (Finsupp.single (↑(1 : G) : G ⧸ K) 1)

theorem kernel_action (Z : BernsteinOperator G) (M : SmoothModule G) (x : M.V)
    (hx : ∀ a ∈ K, M.π a x = x) :
    Z.op M x = ∑ q ∈ (kernel ho Z).support, kernel ho Z q • M.π q.out x := by
  have e := Z.naturality (cosetModule K ho) M (orbitPush K M.π x)
    (orbit_equivariant K M.π x hx) (Finsupp.single (↑(1 : G) : G ⧸ K) 1)
  have h : orbitPush K M.π x (Finsupp.single (↑(1 : G) : G ⧸ K) 1) = x := by
    rw [orbit_single K M.π x hx,map_one,one_smul]; rfl
  change orbitPush K M.π x (kernel ho Z) =
    Z.op M (orbitPush K M.π x (Finsupp.single (↑(1 : G) : G ⧸ K) 1)) at e
  rw [h] at e
  rw [← e,orbitPush,Finsupp.lift_apply]
  rfl

def matrixCoeff (M : SmoothModule G) (x : M.V) (l : Dual ℂ M.V) (g : G) : ℂ := l (M.π g x)

include ho in
theorem coeff_eigen (Z : BernsteinOperator G) (M : SmoothModule G) (x : M.V)
    (hx : ∀ a ∈ K, M.π a x = x) (l : Dual ℂ M.V) (c : ℂ) (hc : Z.op M x = c • x) (g : G) :
    (∑ q ∈ (kernel ho Z).support, kernel ho Z q • matrixCoeff M x l (g*q.out)) =
    c • matrixCoeff M x l g := by
  have h := congrArg (fun y => l (M.π g y)) ((kernel_action ho Z M x hx).symm.trans hc)
  simpa only [matrixCoeff,map_mul,mul_apply_eq_comp,map_sum,map_smul] using h

#print axioms kernel_action
#print axioms coeff_eigen
