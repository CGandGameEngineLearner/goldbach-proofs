import Central151
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
namespace JointSelection
variable {I J A : Type}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} (ho : IsOpen (K : Set G))
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped InnerProductSpace

structure Translation (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  eval : E →ₗ[ℂ] (G → ℂ)
  inj : Function.Injective eval
  R : G →* End ℂ E
  shift : ∀ a f g, eval (R a f) g = eval f (g*a)
  norm : ∀ a f, ‖R a f‖ = ‖f‖

def convolve (R : Translation G E) (Z : BernsteinOperator G) : End ℂ E :=
  ∑ q ∈ (kernel ho Z).support, kernel ho Z q • R.R q.out

theorem convolution_cont (R : Translation G E) (Z : BernsteinOperator G) :
    Continuous (convolve ho R Z) := by
  have h (a : G) : Continuous (R.R a) :=
    ((R.R a).mkContinuous 1 (fun x => by rw [R.norm,one_mul])).continuous
  change Continuous (fun x => convolve ho R Z x)
  simp only [convolve,LinearMap.sum_apply,LinearMap.smul_apply]
  exact continuous_finsetSum (kernel ho Z).support fun (q : G ⧸ K) _ => (continuous_const (y := kernel ho Z q)).smul (h q.out)

theorem convolution_eigen (R : Translation G E) (Z : BernsteinOperator G) (M : SmoothModule G)
    (x : M.V) (hx : ∀ a ∈ K, M.π a x = x) (l : Dual ℂ M.V) (c : ℂ) (hc : Z.op M x = c • x)
    {f : E} (hf : R.eval f = matrixCoeff M x l) :
    convolve ho R Z f = c • f := by
  apply R.inj
  funext g
  simp only [convolve,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,R.shift,hf]
  exact coeff_eigen ho Z M x hx l c hc g

omit [IsTopologicalGroup G] in
theorem coeff_nonzero (R : Translation G E) (M : SmoothModule G) (x : M.V)
    (l : Dual ℂ M.V) (hl : l x ≠ 0) {f : E} (hf : R.eval f = matrixCoeff M x l) :
    f ≠ 0 := by
  intro e
  have h := congrFun hf 1
  rw [e,map_zero,matrixCoeff,map_one] at h
  exact hl h.symm

#print axioms convolution_cont
#print axioms convolution_eigen
#print axioms coeff_nonzero
