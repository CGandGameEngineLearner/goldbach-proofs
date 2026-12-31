import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.LevelMaps
import Mathlib.RingTheory.Ideal.Operations

namespace LanglandsBCKit.LocalInterfaces

/-! At a compact open level the delta vector generates the full
permutation module. Restriction to its fixed vectors is a right ideal
in the endomorphism algebra, written as a Mathlib left ideal of the
opposite algebra. -/

noncomputable section
namespace LanglandsBCLocal.Coset.Hecke

open Representation MulOpposite
variable {G : Type*} [Group G] [TopologicalSpace G] (K : Level G)

abbrev Space := (action K.val).asModule
abbrev End := Test K (action K.val)
abbrev KernelLattice := Submodule (MonoidAlgebra ℂ G) (Space K)

abbrev point : Space K := (action K.val).asModuleEquiv.symm (delta K.val)

abbrev linear (f : End K) : Space K →ₗ[MonoidAlgebra ℂ G] Space K :=
  IntertwiningMap.equivLinearMapAsModule _ _ f

theorem cyclic (x : Space K) : ∃ a : MonoidAlgebra ℂ G, a • point K = x := by
  obtain ⟨w, rfl⟩ := (action K.val).asModuleEquiv.symm.surjective x
  induction w using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by rw [zero_smul, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b, by rw [add_smul, ha, hb, map_add]⟩
  | single c r =>
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨MonoidAlgebra.single a r, ?_⟩
    apply (action K.val).asModuleEquiv.injective
    rw [Representation.single_smul, LinearEquiv.apply_symm_apply]
    change r • action K.val a (delta K.val) = _
    rw [action, delta, Representation.ofMulAction_single, MonoidAlgebra.smul_single]
    change MonoidAlgebra.single (QuotientGroup.mk (a*1)) (r*1) = _
    rw [mul_one, mul_one]
    rfl

def corner (P : KernelLattice K) : Ideal (End K)ᵐᵒᵖ where
  toAddSubsemigroup := ⟨{s | linear K s.unop (point K) ∈ P},fun {_ _} hx hy => P.add_mem hx hy⟩
  zero_mem' := P.zero_mem
  smul_mem' r s hs := by
    obtain ⟨a,ha⟩ := cyclic K (linear K r.unop (point K))
    change linear K s.unop (linear K r.unop (point K)) ∈ P
    rw [← ha, map_smul]
    exact P.smul_mem a hs

theorem proper (P : KernelLattice K) : corner K P = ⊤ ↔ P = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  change point K ∈ P ↔ _
  constructor
  · intro h
    refine top_unique (fun x _ => ?_)
    obtain ⟨a,rfl⟩ := cyclic K x
    exact P.smul_mem a h
  · intro h
    rw [h]
    exact Submodule.mem_top

theorem monotone : Monotone (corner K) :=
  fun _ _ h _ hs => h hs

end LanglandsBCLocal.Coset.Hecke
end

end LanglandsBCKit.LocalInterfaces
