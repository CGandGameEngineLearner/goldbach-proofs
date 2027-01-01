import Ray149
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


open scoped ComplexOrder
namespace CompactLie

def twins (g h : GLPoints m ℂ) (X : DoubleMat m) : DoubleMat m :=
  (actMatrix g X.1,(actMatrix h X.2ᴴ)ᴴ)

variable {b : Weight r} {u v : ℂ → GLPoints m ℂ} {T : TorusChart r (neutral B)}

theorem twin_deriv (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (z : ℂ) (X : DoubleMat m) (t : ℝ) :
    HasDerivAt (fun x : ℝ => twins (u (z*x)) (v (-star z*x)) X)
      (comm (z • (velocity u, (velocity v)ᴴ) : DoubleMat m)
        (twins (u (z*t)) (v (-star z*t)) X)) t := by
  have e := (ray_act hu z X.1 t).prodMk (deriv_sharp (ray_act hv (-star z) X.2ᴴ t))
  simpa only [twins,comm,Prod.fst_sub,Prod.snd_sub,Prod.fst_mul,Prod.snd_mul,
    Prod.smul_fst,Prod.smul_snd,br,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul,star_neg,star_star,neg_smul,Matrix.neg_mul,Matrix.mul_neg,
    neg_sub_neg] using! e

theorem twin_nil (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v) :
    IsNilpotent ((velocity u, (velocity v)ᴴ) : DoubleMat m) := by
  obtain ⟨a,ha⟩ := velocity_nilpotent hu
  obtain ⟨b,hb⟩ := velocity_nilpotent hv
  refine ⟨a+b,Prod.ext ?_ ?_⟩
  · change (velocity u)^(a+b) = 0
    rw [pow_add,ha,zero_mul]
  · change (velocity v)ᴴ^(a+b) = 0
    rw [← Matrix.conjTranspose_pow,pow_add,hb,mul_zero,Matrix.conjTranspose_zero]

#print axioms twin_deriv
#print axioms twin_nil
