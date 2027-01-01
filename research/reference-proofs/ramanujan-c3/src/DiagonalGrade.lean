import StringAction
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
open scoped Matrix
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (E H F : End ℂ V)
    (ef : ∀ v, E (F v) = F (E v) + H v)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
    (hf : ∀ v, H (F v) = F (H v) - (2 : ℂ) • F v)
    (n : ℕ) (ρ : SL →* End ℂ V)
    (hu : ∀ t, ρ (upper t) = truncated n E t)
    (hl : ∀ t, ρ (lower t) = truncated n F t)

include ef eh hf hu hl in
theorem diagonal_grade [Module.Finite ℂ V] (hn : E^n = 0) (z : ℂˣ)
    (x : V) (m : ℕ) (he : E x = 0) (hx : x ∈ LinearMap.range (E^m)) :
    ρ (diagonal z) x - (z : ℂ)^m • x ∈ LinearMap.range (E^(m+1)) := by
  have hs := primitiveFiltration E H F ef eh ⟨n,hn⟩ m x he hx
  clear he hx
  unfold primitiveSpan at hs
  induction hs using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add,smul_add,add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | smul c x _ ih =>
    rw [map_smul,smul_comm ((z : ℂ)^m),← smul_sub]
    exact Submodule.smul_mem _ c ih
  | mem v h =>
    obtain ⟨he,k,hk,hw⟩ := h
    by_cases hb : k < n
    · rw [string_diagonal E H F ef hf n ρ hu hl z v k hb he hw]
      rcases hk.eq_or_lt with rfl|hlt
      · simp
      obtain ⟨a,ha,heq⟩ := recoverPrimitive E H F ef hf v k he hw (m+1) hlt
      have hv : v ∈ LinearMap.range (E^(m+1)) :=
        ⟨a⁻¹ • (F^(m+1)) v,by rw [map_smul,heq,inv_smul_smul₀ ha]⟩
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hv)
    · obtain ⟨a,ha,heq⟩ := recoverPrimitive E H F ef hf v k he hw n (le_of_not_gt hb)
      rw [hn,LinearMap.zero_apply] at heq
      rw [(smul_eq_zero_iff_right ha).mp heq.symm]
      simp
