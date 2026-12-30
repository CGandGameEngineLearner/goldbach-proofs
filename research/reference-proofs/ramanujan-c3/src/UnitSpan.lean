import Jordan
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]
    (ρ : W →* End ℂ V)



theorem bounded_unit_span [FiniteDimensional ℂ V] (hb : UniformEntries ρ) (g : W) :
    UnitSpan (ρ g) := by
  unfold UnitSpan
  apply top_unique
  rw [← (ρ g).iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro z x hx
  obtain ⟨n,hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp hx
  let A := ρ g - z • 1
  have h (m : ℕ) (hm : (A ^ m) x = 0) : A x = 0 := by
    induction m with
    | zero => simp only [pow_zero,one_apply_eq_self] at hm;rw [hm,map_zero]
    | succ m ih =>
      cases m with
      | zero => simpa using hm
      | succ m =>
        apply ih
        rw [pow_succ',mul_apply_eq_comp]
        apply no_jordan ρ hb g z
        change (A ^ 2) ((A ^ m) x) = 0
        rw [← mul_apply_eq_comp,← pow_add,add_comm]
        exact hm
  have he := h n hn
  simp only [A,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero] at he
  by_cases hz : x = 0
  · rw [hz];exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨z,eigen_norm_eq ρ hb g hz he,he⟩

theorem eigen_int_norm (g : W) {x : V} (hx : x ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (h : ρ g x = z • x) (m : ℤ) (l : V →ₗ[ℂ] ℂ) :
    ‖l (ρ (g ^ m) x)‖ = ‖l x‖ := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast,eigen_pow_action ρ g x z h];simp [hz]
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow,eigen_pow_action ρ _ _ _ (inverse_eigen ρ g hx h).2]
    simp [hz]

theorem bounded_powers (g : W) (hs : UnitSpan (ρ g)) (x : V) (l : V →ₗ[ℂ] ℂ) :
    ∃ c : ℝ, ∀ m : ℤ, ‖l (ρ (g ^ m) x)‖ ≤ c := by
  have h : x ∈ Submodule.span ℂ {x | ∃ z : ℂ, ‖z‖ = 1 ∧ ρ g x = z • x} := by
    rw [show Submodule.span ℂ _ = ⊤ from hs];trivial
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,hz,he⟩ := hx
    refine ⟨‖l x‖,fun m => ?_⟩
    by_cases h : x = 0
    · simp [h]
    exact (eigen_int_norm ρ g h hz he m l).le
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    refine ⟨a+b,fun m => ?_⟩
    rw [map_add,map_add]
    exact (norm_add_le _ _).trans (add_le_add (ha m) (hb m))
  | smul z x _ ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨‖z‖ * c,fun m => ?_⟩
    rw [map_smul,map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hc m) (norm_nonneg _)
