import CompleteZero
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  {B : DualFrame W V} {D : WeilFrame W}

theorem roots_of_frobenius_part {S A : End ℂ V} (h : FrobeniusPart S A) (hu : UnitRoots A) :
    UnitRoots S := by
  obtain ⟨_,u,⟨n,hn⟩,hc,rfl⟩ := h
  intro x hx z he
  have hh : ((u-1)^n) x = 0 := by rw [hn];rfl
  clear hn
  induction n generalizing x with
  | zero => exact (hx hh).elim
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hh
    by_cases h0 : (u-1) x = 0
    · simp only [LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero] at h0
      exact hu x hx z (by rw [mul_apply_eq_comp,h0,he])
    exact ih _ h0 (by rw [← mul_apply_eq_comp,(hc.sub_right (Commute.one_right S)).eq,
      mul_apply_eq_comp,he,map_smul]) hh

theorem monodromy_zero_of_roots [FiniteDimensional ℂ V] (P : LocalWD D B)
    (hu : UnitRoots (P.r D.frob).val.val) : P.N = 0 := by
  let S := (P.r D.frob).val.val
  let c := (D.half D.frob : ℂ)^2
  have hc : ‖c‖ < 1 := halfNorm_contracts _ _ _ _ D.degree_frob
  have he : S * P.N = (c • P.N) * S := by
    have hh := P.covariance D.frob
    rw [conj_apply] at hh
    change S * P.N * ((P.r D.frob).val⁻¹).val = c • P.N at hh
    rw [← hh,mul_assoc,show ((P.r D.frob).val⁻¹).val * S = 1 from Units.inv_mul _,mul_one]
  suffices ht : (⊤ : Submodule ℂ V) ≤ LinearMap.ker P.N from
    LinearMap.ext fun x => ht Submodule.mem_top
  rw [← P.frobeniusSemisimple.iSup_eigenspace_eq_top]
  apply iSup_le
  intro z x hx
  have hz := End.mem_eigenspace_iff.mp hx
  change P.N x = 0
  by_contra hn
  have hn' : x ≠ 0 := by rintro rfl;exact hn (map_zero _)
  have huv := hu x hn' z hz
  have e : S (P.N x) = (c*z) • P.N x := by
    rw [← mul_apply_eq_comp,he,mul_apply_eq_comp,LinearMap.smul_apply,
      show S x = z • x from hz,map_smul,smul_smul]
  have h := hu _ hn _ e
  rw [norm_mul,huv,mul_one] at h
  exact hc.ne h
