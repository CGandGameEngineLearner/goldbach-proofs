import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeCorner

namespace LanglandsBCKit.LocalInterfaces

/-! For a compact averaging operator, extract the largest submodule
whose fixed-vector ideal lies in a prescribed right ideal. On maximal
proper subobjects the two operations are inverse. -/

noncomputable section
namespace LanglandsBCLocal.Coset.Hecke

open MulOpposite
variable {G : Type*} [Group G] [TopologicalSpace G] {K : Level G}

structure Compression (A : Space K →+ End K) : Prop where
  normalize : A (point K) = 1
  commute : ∀ s x, A (linear K s x) = s * A x
  inside : ∀ (P : KernelLattice K) (x : Space K), x ∈ P → op (A x) ∈ corner K P

variable (A : Space K →+ End K)

def recover (S : Ideal (End K)ᵐᵒᵖ) : KernelLattice K where
  toAddSubsemigroup := ⟨{x | ∀ a : MonoidAlgebra ℂ G, op (A (a • x)) ∈ S}, by
    intro x y hx hy a
    rw [smul_add, map_add, op_add]
    exact S.add_mem (hx a) (hy a)⟩
  zero_mem' a := by rw [smul_zero, map_zero, op_zero]; exact S.zero_mem
  smul_mem' r x hx a := by rw [← mul_smul]; exact hx (a*r)

variable {A}
namespace Compression

variable (h : Compression A)
include h

theorem retract (S : Ideal (End K)ᵐᵒᵖ) : corner K (recover A S) = S := by
  apply le_antisymm
  · intro s hs
    have e := hs (1 : MonoidAlgebra ℂ G)
    rw [one_smul, h.commute, h.normalize, mul_one, op_unop] at e
    exact e
  · intro s hs a
    rw [← map_smul, h.commute, op_mul, op_unop]
    exact S.mul_mem_left _ hs

theorem adjoint (P : KernelLattice K) (S : Ideal (End K)ᵐᵒᵖ) :
    corner K P ≤ S ↔ P ≤ recover A S := by
  constructor
  · exact fun hP x hx a => hP (h.inside P _ (P.smul_mem a hx))
  · intro hP
    exact (monotone K hP).trans_eq (h.retract S)

theorem atMaximal (P : KernelLattice K) (hp : IsCoatom P) : recover A (corner K P) = P :=
  (hp.le_iff_eq (by rw [ne_eq, ← proper, h.retract, proper]; exact hp.1)).mp
    ((h.adjoint _ _).mp le_rfl)

theorem maximalIdeal (P : KernelLattice K) (hp : IsCoatom P) : IsCoatom (corner K P) := by
  refine ⟨fun e => hp.1 ((proper K P).mp e), ?_⟩
  intro S hs
  have le := (h.adjoint _ _).mp hs.le
  by_contra hn
  have e := (hp.le_iff_eq (by rw [ne_eq, ← proper, h.retract]; exact hn)).mp le
  exact hs.ne (by rw [← e, h.retract])

theorem maximalKernel (S : Ideal (End K)ᵐᵒᵖ) (hs : IsCoatom S) :
    IsCoatom (recover A S) := by
  refine ⟨by rw [ne_eq, ← proper, h.retract]; exact hs.1, ?_⟩
  intro P hp
  have le : S ≤ corner K P := (h.retract S).symm.le.trans (monotone K hp.le)
  by_contra hn
  exact hp.not_ge ((h.adjoint P S).mp ((hs.le_iff_eq
    (fun e => hn ((proper K P).mp e))).mp le).le)

def equivalence : {P : KernelLattice K // IsCoatom P} ≃ {S : Ideal (End K)ᵐᵒᵖ // IsCoatom S} where
  toFun P := ⟨corner K P.val, h.maximalIdeal P.val P.property⟩
  invFun S := ⟨recover A S.val, h.maximalKernel S.val S.property⟩
  left_inv P := Subtype.ext (h.atMaximal P.val P.property)
  right_inv S := Subtype.ext (h.retract S.val)

end Compression
end LanglandsBCLocal.Coset.Hecke
end

end LanglandsBCKit.LocalInterfaces
