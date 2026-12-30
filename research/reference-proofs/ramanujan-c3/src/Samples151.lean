import Convolution151
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
namespace JointSelection
variable {I J A : Type}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} (ho : IsOpen (K : Set G))
attribute [local instance] SmoothModule.add SmoothModule.linear

def Samples (M : SmoothModule G) (T : I → BernsteinOperator G)
    (target : Set (I → ℂ)) : Prop :=
  ∀ s : Finset I, ∃ (K : Subgroup G) (hk : IsOpen (K : Set G))
    (x : M.V) (l : Dual ℂ M.V)
    (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (R : Translation G E) (D : Set E) (f : E)
    (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
    (J : Type) (t : Finset J) (U : J → End ℂ L)
    (d : J → ℂ) (good : Set (J → ℂ)) (η : ℝ) (z : L),
    (∀ a ∈ K, M.π a x = x) ∧ l x ≠ 0 ∧ R.eval f = matrixCoeff M x l ∧
    f ∈ closure D ∧ 0 < η ∧ (∀ w, error t w d < η^2 → w ∈ good) ∧
    residual t U d z < (η/3)^2 * ‖z‖^2 ∧
    ∀ b ∈ D, b ≠ 0 → Lifts s (fun i => convolve hk R (T i)) b t U z good target

theorem trial_of_samples {M : SmoothModule G} {T : I → BernsteinOperator G}
    {target : Set (I → ℂ)} (h : Samples M T target)
    {c : I → ℂ} (hc : ∀ i x, (T i).op M x = c i • x)
    (s : Finset I) : Trial s c target := by
  obtain ⟨K,hk,x,l,E,_,_,R,D,f,L,_,_,J,t,U,d,G',η,z,hx,hl,hf,hd,hp,hg,hu,hm⟩ := h s
  refine ⟨E,_,_,L,_,_,J,t,(fun i => convolve hk R (T i)),U,D,f,d,G',η,z,
    fun i _ => convolution_cont hk R (T i),coeff_nonzero R M x l hl hf,
    fun i _ => ?_,hd,hp,hg,hu,hm⟩
  exact convolution_eigen hk R (T i) M x hx l (c i) (hc i x) hf

variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  (D : WeilFrame W) (B : DualFrame W V)

def pureValues : Set (ExcursionWord W B.G B.J → ℂ) :=
  {y | ∃ Q : LocalWD D B, PureZero Q ∧ jointValue (J := B.J) Q.r = y}

theorem p_one {M : SmoothModule G} {T : ExcursionWord W B.G B.J → BernsteinOperator G}
    (h : Samples M T (pureValues D B)) (P : LocalWD D B) (hr : LocalWordTest T M P)
    (s : Finset (ExcursionWord W B.G B.J)) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : LocalWD D B, PureZero Q ∧ error s (jointValue Q.r) (jointValue P.r) < ε^2 := by
  obtain ⟨_,⟨Q,hq,rfl⟩,hy⟩ := select_trial (trial_of_samples h hr s) he
  exact ⟨Q,hq,hy⟩

#print axioms p_one
