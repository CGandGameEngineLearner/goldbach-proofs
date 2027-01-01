import Conjectures.LanglandsBridges.Assembly.Synthesis
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

namespace LiuSynthesis
variable {G A P : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup P] [Module ℂ P]
  {τ : Representation ℂ G A} {π : Representation ℂ G P}

theorem Occurs.centralScalar (h : Occurs τ π) (hs : CyclicSimple π)
    {x : P} (hx : x ≠ 0) (M : Subgroup G) (ho : IsOpen (M : Set G))
    (hc : IsCompact (M : Set G)) (z : Subgroup.center G) :
    ∃ c : ℂ, ∀ y, π z.val y = c • y := by
  let L : Subgroup G :=
    { carrier := {g | g ∈ M ∧ π g x = x}
      one_mem' := ⟨M.one_mem,by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨M.mul_mem ha.1 hb.1,by rw [map_mul,mul_apply_eq_comp,hb.2,ha.2]⟩
      inv_mem' := fun {a} ha => ⟨M.inv_mem ha.1,by
        calc
          π a⁻¹ x = π a⁻¹ (π a x) := by rw [ha.2]
          _ = x := by rw [← mul_apply_eq_comp,← map_mul]; simp⟩ }
  obtain ⟨D,hD,mem⟩ := h.2.2 L (ho.inter ((h.2.1 x).isOpen_fiber x))
    (hc.inter_right ((h.2.1 x).isClosed_fiber x))
  have xd := (mem x).mpr fun _ hg => hg.2
  let : Nontrivial D := ⟨⟨⟨x,xd⟩,0,fun e => hx (congrArg Subtype.val e)⟩⟩
  have comm (g : G) (v : P) : π g (π z.val v) = π z.val (π g v) := by
    rw [← mul_apply_eq_comp,← map_mul, Subgroup.mem_center_iff.mp z.property g, map_mul,mul_apply_eq_comp]
  let T : Module.End ℂ D := (π z.val).restrict (by
    intro y hy
    exact (mem _).mpr fun g hg => by rw [comm,(mem y).mp hy g hg])
  obtain ⟨c,hc'⟩ := T.exists_eigenvalue
  obtain ⟨y,hy⟩ := hc'.exists_hasEigenvector
  have ey : π z.val y.val = c • y.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy.1)
  have he : ⊤ ≤ Module.End.eigenspace (π z.val) c := by
    rw [← hs y.val (fun e => hy.2 (Subtype.ext e)),Submodule.span_le]
    rintro _ ⟨g,rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (by rw [← comm,ey,map_smul])
  exact ⟨c,fun v => Module.End.mem_eigenspace_iff.mp (he (show v ∈ (⊤ : Submodule ℂ P) from trivial))⟩
end LiuSynthesis
#print axioms LiuSynthesis.Occurs.centralScalar
