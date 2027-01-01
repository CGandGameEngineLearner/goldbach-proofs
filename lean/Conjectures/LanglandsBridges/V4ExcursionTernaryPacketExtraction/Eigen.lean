import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.EigenCommon
import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.EigenCombine

namespace ETP
open Matrix

set_option maxHeartbeats 400000 in
theorem eigen (k : Type) [Field k] [IsAlgClosed k] [Infinite k] (d : ℕ) (hd : 0 < d)
    (M N : Set (Matrix (Fin d) (Fin d) k))
    (hComm : ∀ a ∈ M, ∀ b ∈ M, a*b = b*a)
    (hsub : N ⊆ Submodule.span k (M ∪ {1}))
    (hsing : ∀ a ∈ Submodule.span k N, a.det = 0) :
    ∃ x : Fin d → k, x ≠ 0 ∧ (∀ a ∈ M, ∃ c : k, a.mulVec x = c • x) ∧
      ∀ a ∈ N, a.mulVec x = 0 := by
  have le : Submodule.span k N ≤ Submodule.span k (M ∪ {1}) := Submodule.span_le.mpr hsub
  obtain ⟨B,hB,h⟩ := combine N
  have hc (a) (ha : a ∈ M) : a * B = B * a := by
    have hB' := le hB
    clear h hB
    induction hB' using Submodule.span_induction with
    | mem b hb =>
      rcases hb with hb | hb
      · exact hComm a ha b hb
      · rw [Set.mem_singleton_iff] at hb
        rw [hb,mul_one,one_mul]
    | zero => rw [mul_zero,zero_mul]
    | add b c _ _ hb hc => rw [mul_add,add_mul,hb,hc]
    | smul t b _ hb => rw [mul_smul_comm,smul_mul_assoc,hb]
  obtain ⟨x,hx,e,he⟩ := common M hComm B hc (hsing B hB)
  refine ⟨x,hx,e,h x hx ?_ he⟩
  intro b hb
  have hb' := le hb
  clear hb
  induction hb' using Submodule.span_induction with
  | mem b hb =>
    rcases hb with hb | hb
    · exact e b hb
    · rw [Set.mem_singleton_iff] at hb
      exact ⟨1,by rw [hb,one_mulVec,one_smul]⟩
  | zero => exact ⟨0,by rw [zero_mulVec,zero_smul]⟩
  | add b c _ _ hb hc =>
    obtain ⟨u,hu⟩ := hb
    obtain ⟨v,hv⟩ := hc
    exact ⟨u+v,by rw [add_mulVec,hu,hv,add_smul]⟩
  | smul t b _ hb =>
    obtain ⟨u,hu⟩ := hb
    exact ⟨t*u,by rw [smul_mulVec,hu,smul_smul]⟩

end ETP