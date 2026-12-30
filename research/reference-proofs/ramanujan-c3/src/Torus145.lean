import Inverse145
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable {u : K → GLPoints n K} {w : L → GLPoints n L}
  {H : Subgroup (GLPoints n K)} {J : Subgroup (GLPoints n L)}
  (T : TorusChart r H) (U : TorusChart r J)

theorem covariance_up [IsAlgClosed K] (ht : Compatible T U) (hw : Extended u w)
    (a : Weight r)
    (he : ∀ t x, T.t t * u x * (T.t t)⁻¹ = u ((wtEval a t : K) * x)) :
    ∀ t x, U.t t * w x * (U.t t)⁻¹ = w ((wtEval a t : L) * x) := by
  have hx (t : SplitPoints r K) : ∀ x,
      (extendGL L (T.t t)).val * (w x).val * ((extendGL L (T.t t))⁻¹).val =
        (w (algebraMap K L (wtEval a t : K) * x)).val := by
    refine compare_line (K := K) (product _ (product _ (constant _ _) hw.1) (constant _ _))
      (substitute _ _ hw.1 (fun x => algebraMap K L (wtEval a t : K) * x)
        ((line L).mul_mem (const_mem _ _) ident)) ?_
    intro x
    rw [← map_mul,hw.2.1,hw.2.1,← he,map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul]
  intro t x
  have hl : Regular (modes L r) (fun s => (U.t s).val) :=
    fun i j => (U.regular i j).span_mem
  have hr : Regular (modes L r) (fun s => ((U.t s)⁻¹).val) := by
    simp only [← map_inv]
    exact fun i j => (U.regular i j).inv_mem
  have l := product _ (product _ hl (constant _ (w x).val)) hr
  have hm : (fun s : SplitPoints r L => (wtEval a s : L)) ∈ modes L r :=
    Submodule.subset_span ⟨a,rfl⟩
  have m := substitute _ (modes L r) hw.1 (fun s => (wtEval a s : L) * x)
    ((modes L r).mul_mem hm (const_mem _ x))
  apply Units.ext
  apply Matrix.ext
  intro i j
  refine congrFun (modes_eq (K := K) (l i j) (m i j) ?_) t
  intro s
  dsimp only
  rw [← ht s,← weight,hx]

#print axioms covariance_up
