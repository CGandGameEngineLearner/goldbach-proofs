import Mathlib
namespace IE
theorem count {Γ : Type} [Group Γ] {r h : ℕ} (H : Subgroup Γ) (u : Γ)
      (ρ : Γ →* ((Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ))) (e : Fin h → Fin r → ℂ) (L : Fin h → ℂ)
      (hc : ∀ g : Γ, ∃ y ∈ H, ∃ l : ℤ, g = y*u^l)
      (hl : LinearIndependent ℂ e)
      (hh : ∀ x, (∀ g ∈ H, ρ g x = x) ↔ x ∈ Submodule.span ℂ (Set.range e))
      (he : ∀ j, ρ u (e j) = L j • e j) :
    Module.finrank ℂ (Submodule.span ℂ {x : Fin r → ℂ | ∀ g, ρ g x = x}) =
      (Finset.univ.filter fun j => L j = 1).card := by
  classical
  let J := {j : Fin h // L j = 1}
  let v := e ∘ (Subtype.val : J → Fin h)
  have hv : LinearIndependent ℂ v := hl.comp _ Subtype.val_injective
  have eq : Submodule.span ℂ {x : Fin r → ℂ | ∀ g, ρ g x = x} = Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      change ∀ g, ρ g x = x at hx
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ((hh x).mp (fun g _ => hx g))
      have h := hx u
      rw [← hc] at h
      simp only [map_sum,map_smul,he,smul_smul] at h
      have hz : (∑ i, (c i * (L i - 1)) • e i) = 0 := by
        simp only [mul_sub,mul_one,sub_smul,Finset.sum_sub_distrib,h,sub_self]
      have hm := Fintype.linearIndependent_iff.mp hl _ hz
      rw [← hc]
      apply Submodule.sum_mem
      intro i _
      by_cases heq : L i = 1
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,heq⟩,rfl⟩)
      rw [(mul_eq_zero.mp (hm i)).resolve_right (sub_ne_zero.mpr heq),zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.subset_span
      intro g
      have hu : ρ u (v i) = v i := (he i.val).trans (by rw [i.property,one_smul]; try rfl)
      have hi : ρ u⁻¹ (v i) = v i := by
        apply (ρ u).injective
        rw [hu]
        change ρ u (ρ u⁻¹ (v i)) = _
        change (ρ u * ρ u⁻¹) (v i) = _
        rw [← map_mul,mul_inv_cancel,map_one];rfl
      have hp (x : Γ) (hx : ρ x (v i)=v i) (l : ℕ) : ρ (x^l) (v i) = v i := by
        induction l with
        | zero => rw [pow_zero,map_one];rfl
        | succ n ih =>
          rw [pow_succ,map_mul]
          change ρ (x^n) (ρ x (v i)) = v i
          rw [hx,ih]
      obtain ⟨y,hy,j,rfl⟩ := hc g
      have hz : ρ (u^j) (v i) = v i := by
        cases j with
        | ofNat n => simpa using hp u hu n
        | negSucc n => simpa [inv_pow] using hp u⁻¹ hi (n+1)
      rw [map_mul]
      change ρ y (ρ (u^j) (v i)) = v i
      rw [hz]
      exact (hh _).mpr (Submodule.subset_span ⟨i.val,rfl⟩) y hy
  rw [eq,finrank_span_eq_card hv]
  exact Fintype.card_subtype (fun j => L j = 1)
end IE