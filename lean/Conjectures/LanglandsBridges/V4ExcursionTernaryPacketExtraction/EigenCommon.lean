import Mathlib

namespace ETP
open Matrix Module.End
variable {k : Type} [Field k] {d : ℕ}

set_option maxHeartbeats 400000 in
theorem common [IsAlgClosed k] (M : Set (Matrix (Fin d) (Fin d) k))
    (hComm : ∀ a ∈ M, ∀ b ∈ M, a*b = b*a)
    (B : Matrix (Fin d) (Fin d) k) (hc : ∀ a ∈ M, a*B = B*a) (hs : B.det = 0) :
    ∃ x : Fin d → k, x ≠ 0 ∧ (∀ a ∈ M, ∃ c : k, a.mulVec x = c • x) ∧ B.mulVec x = 0 := by
  classical
  let stable (V : Submodule k (Fin d → k)) :=
    ∀ a ∈ M, ∀ v ∈ V, a.mulVec v ∈ V
  let K := LinearMap.ker B.mulVecLin
  have hK : stable K := by
    intro a ha v hv
    change B.mulVec v = 0 at hv
    change B.mulVec (a.mulVec v) = 0
    rw [mulVec_mulVec, ← hc a ha, ← mulVec_mulVec,hv,mulVec_zero]
  let goal := fun n : ℕ => ∃ V : Submodule k (Fin d → k),
    V ≤ K ∧ V ≠ ⊥ ∧ stable V ∧ Module.finrank k V = n
  have ex : ∃ n, goal n := by
    obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
    refine ⟨_,K,le_rfl,?_,hK,rfl⟩
    intro he
    have h' : v ∈ K := h
    rw [he,Submodule.mem_bot] at h'
    exact hv h'
  obtain ⟨V,hVK,hV,st,dim⟩ := Nat.find_spec ex
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  refine ⟨x,hn,?_,hVK hx⟩
  intro a ha
  letI : Nontrivial V := ⟨⟨⟨x,hx⟩,0,fun e => hn (congrArg Subtype.val e)⟩⟩
  let F : Module.End k V := a.mulVecLin.restrict (st a ha)
  obtain ⟨c,hc⟩ := F.exists_eigenvalue
  obtain ⟨v,hv,hvn⟩ := hc.exists_hasEigenvector
  let U := V ⊓ Module.End.eigenspace a.mulVecLin c
  have huv : v.val ∈ U :=
    ⟨v.property,mem_eigenspace_iff.mpr (congrArg Subtype.val (mem_eigenspace_iff.mp hv))⟩
  have hU : U ≠ ⊥ := by
    intro e
    rw [e,Submodule.mem_bot] at huv
    exact hvn (Subtype.ext huv)
  have stU : stable U := by
    intro b hb w hw
    refine ⟨st b hb w hw.1,mem_eigenspace_iff.mpr ?_⟩
    have hw' : a.mulVec w = c • w := mem_eigenspace_iff.mp hw.2
    change a.mulVec (b.mulVec w) = c • b.mulVec w
    rw [mulVec_mulVec,hComm a ha b hb,← mulVec_mulVec,hw',mulVec_smul]
  have he : U = V := Submodule.eq_of_le_of_finrank_le inf_le_left (by
    rw [dim]
    exact Nat.find_min' ex ⟨U,le_trans inf_le_left hVK,hU,stU,rfl⟩)
  have hxu : x ∈ U := he.symm ▸ hx
  exact ⟨c,mem_eigenspace_iff.mp hxu.2⟩

end ETP