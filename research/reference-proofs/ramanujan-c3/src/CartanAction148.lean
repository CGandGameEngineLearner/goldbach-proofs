import Trace148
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

attribute [local instance 100] LieRing.ofAssociativeRing

theorem cor_action (i j : SimpleIndex D) :
    ∃ d : ℂ, star d = d ∧ br (cor C i) (pos C j) = d • pos C j ∧
      br (cor C i) (neg C j) = (-d) • neg C j := by
  obtain ⟨t,ht⟩ := cor_torus C i
  have he (z) : asGL m (D.target.t (t z)) = exponentialUnit (lin (cor C i)) z := by
    rw [ht,expMatrix,MulEquiv.apply_symm_apply]
  obtain ⟨d,hd⟩ := torus_eigen_exists he (pinned_positive (C := C) j)
  obtain ⟨b,hb⟩ := torus_eigen_exists he ((lines C).root j)
  change br (cor C i) (pos C j) = d • pos C j at hd
  change br (cor C i) (neg C j) = b • neg C j at hb
  have e : d * (pos C j * neg C j).trace = (cor C i * cor C j).trace := by
    rw [← smul_eq_mul,← Matrix.trace_smul,← Matrix.smul_mul,← hd,trace_br]; rfl
  have f : b * (pos C j * neg C j).trace = -(cor C i * cor C j).trace := by
    rw [Matrix.trace_mul_comm (pos C j),← smul_eq_mul,← Matrix.trace_smul,
      ← Matrix.smul_mul,← hb,trace_br,show br (neg C j) (pos C j) = -cor C j from
        (neg_sub _ _).symm,Matrix.mul_neg,Matrix.trace_neg]
  have hn := (pos_trace C j).ne'
  obtain ⟨H,hp,ha⟩ := common_cartan D
  have hr := trace_reality (torus_transfer C i H ha) (torus_transfer C j H ha) hp
  have hs : star (pos C j * neg C j).trace = (pos C j * neg C j).trace :=
    Complex.conj_eq_iff_im.mpr (by have k := (Complex.pos_iff.mp (pos_trace C j)).2;simpa using k.symm)
  refine ⟨d,mul_right_cancel₀ hn ?_,hd,?_⟩
  · rw [← e,star_mul,hs,mul_comm] at hr
    exact hr
  · have eq : b = -d := mul_right_cancel₀ hn (by rw [f,neg_mul,e])
    rwa [eq] at hb

theorem cross (i j : SimpleIndex D) (h : i ≠ j) : br (pos C i) (neg C j) = 0 :=
  sub_eq_zero.mpr (distinct_commute (borel_signs D) h (pinned_positive (C := C) i)
    ((lines C).root j)).eq

#print axioms cor_action
#print axioms cross
