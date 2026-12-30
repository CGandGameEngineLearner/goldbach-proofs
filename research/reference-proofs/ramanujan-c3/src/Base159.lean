import Read159
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

theorem normalize (n : N) (a : Lattice r) :
    ∃ k : A.K, A.point n a = A.base (F.proj a n) * k.val := by
  have h : (F.rep (F.proj a n))⁻¹*n ∈ F.K a := (F.same _ _ _).mp (F.section_eq (F.proj a n))
  have e : (A.base (F.proj a n))⁻¹ * A.point n a ∈ A.K := by
    change (A.point _ a)⁻¹ * A.point n a ∈ A.K
    rw [A.diff,sub_self,point,A.zero,mul_one]
    exact A.integral _ h
  exact ⟨⟨_,e⟩,(mul_inv_cancel_left _ _).symm⟩

theorem normal (g : G) : ∃ k : A.K,
    g = A.base (A.idx g) * (A.parts g).z.val * k.val := by
  obtain ⟨k,hk⟩ := A.normalize (A.parts g).n (A.parts g).a
  refine ⟨k*(A.parts g).k,?_⟩
  calc
    g = _ := (A.parts g).eq
    _ = _ := by
      rw [hk,mul_assoc _ k.val,A.comm (A.parts g).z,Subgroup.coe_mul,idx]
      simp only [mul_assoc]

theorem base_idx (q : F.Index) : A.idx (A.base q) = q :=
  (A.clean _ _).1.trans (F.section_eq q)

theorem cov (g : G) (z : A.Z) (k : A.K) (v : CountingSpace F.Index) :
    A.eval v (g*z.val*k.val) = (A.χ z : ℂ) * A.eval v g := by
  have he : g*z.val*k.val = A.point (A.parts g).n (A.parts g).a *
      ((A.parts g).z*z).val * ((A.parts g).k*k).val := by
    conv => lhs; rw [(A.parts g).eq]
    rw [mul_assoc _ (A.parts g).k.val,A.comm z,Subgroup.coe_mul,Subgroup.coe_mul]
    simp only [mul_assoc]
  obtain ⟨hi,hz⟩ := A.spec he
  rw [eval,hi,hz,map_mul,Units.val_mul,eval,idx,mul_comm _ (A.χ z : ℂ),mul_assoc]

#print axioms normal
#print axioms cov
