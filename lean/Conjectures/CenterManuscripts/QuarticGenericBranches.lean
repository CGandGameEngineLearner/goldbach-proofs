import Mathlib

open Polynomial

theorem Conjectures.CenterManuscripts.QuarticGenericBranches : (by
  classical
  exact ∀ (K L : Type) [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L] (t : L), Transcendental K t → let F := {s : L | s^4*(t+2)=t^4*(s+2)}; F.Finite ∧ F.ncard = 4 ∧ ∀ s ∈ F, s ≠ t → (s ≠ 0 ∧ s+2 ≠ 0 ∧ ∀ c : L, (s^2*(1+c*s)*(t+2)=t^2*(1+c*t)*(s+2) ↔ c = -1/t-1/s))) := by
  classical
  intro K L _ _ _ _ _ t ht F
  let _ : CharZero L := ⟨fun a b h => Nat.cast_injective (R:=K) ((algebraMap K L).injective (by simpa using h))⟩
  have tt := ht.ne_zero
  have t2 : t+2 ≠ 0 := by
    intro h
    apply ht
    exact ⟨X+C 2,ne_of_apply_ne natDegree (by simp),by simpa [map_ofNat] using h⟩
  have nz (s : L) (e : s^4*(t+2)=t^4*(s+2)) : s ≠ 0 ∧ s+2 ≠ 0 := by
    constructor
    · rintro rfl
      simp [tt] at e
    · intro h
      rw [h,mul_zero] at e
      have es := (mul_eq_zero.mp e).resolve_right t2
      have ns : s ≠ 0 := by intro z; simp [z] at h
      exact pow_ne_zero 4 ns es
  let P : Polynomial L := X^4*C (t+2)-C (t^4)*(X+C 2)
  have hd : P.natDegree = 4 := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_mul_C t2,natDegree_X_pow]
    rw [natDegree_mul_C t2,natDegree_C_mul (pow_ne_zero 4 tt),natDegree_X_add_C,natDegree_X_pow]
    decide
  have hp : P ≠ 0 := by intro z; simp [z] at hd
  have he : F = (P.roots.toFinset : Set L) := by
    ext s
    simp only [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hp]
    simp [F,IsRoot.def,P,sub_eq_zero]
  have sep : P.Separable := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L P (derivative P)).mpr
    intro s
    by_contra! h
    obtain ⟨e,d⟩ := h
    simp [P,sub_eq_zero] at e
    norm_num [P,derivative_pow,sub_eq_zero] at d
    have g : 3*s+8=0 := by
      apply mul_left_cancel₀ (pow_ne_zero 4 tt)
      linear_combination s*d - 4*e
    have ss : s = -8/3 := by linear_combination g/3
    rw [ss] at d
    apply ht
    refine ⟨X^4+C (2048/27)*(X+C 2),?_,?_⟩
    · intro z
      have v := congrArg (eval 0) z
      norm_num at v
    · norm_num [map_ofNat]
      linear_combination -d
  refine ⟨by rw [he]; exact Finset.finite_toSet _,?_,?_⟩
  · rw [he,Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots sep),
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots,hd]
  intro s hs st
  change s^4*(t+2)=t^4*(s+2) at hs
  obtain ⟨sn,s2⟩ := nz s hs
  refine ⟨sn,s2,fun c => ?_⟩
  have aux : s^2*(t+2)*(t-s)*(t+s+c*s*t) =
      t^2*(s^2*(1+c*s)*(t+2)-t^2*(1+c*t)*(s+2)) := by
    linear_combination -(1+c*t)*hs
  rw [← sub_eq_zero,← mul_right_inj' (pow_ne_zero 2 tt),← aux,mul_zero,
    mul_eq_zero,or_iff_right (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 sn) t2)
      (sub_ne_zero.mpr st.symm))]
  field_simp
  constructor <;> intro e <;> linear_combination e
