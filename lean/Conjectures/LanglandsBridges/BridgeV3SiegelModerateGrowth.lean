import Mathlib
theorem sgExp (G : Type) [Group G] (Z : Subgroup G) (C : G → ℂ) (h : ∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧ ∀ z : ↥Z, (fun x => C (z.val*x)) ∈ D) (B : Finset G) (S : Finset (↥Z)) : ∃ K : ℝ, 1 ≤ K ∧ ∀ b ∈ B, ∀ l : List (↥Z), (∀ a ∈ l, a ∈ S) → ‖C (l.prod.val * b)‖ ≤ K ^ (l.length + 1) := by
  classical
  obtain ⟨D, hf, hd⟩ := h
  obtain ⟨p, hp⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  let V := Fin (Module.finrank ℂ D) → ℂ
  let e : D ≃ₗ[ℂ] V := (Module.finBasis ℂ D).equivFun
  let u : Z → D := fun z => ⟨_, hd z⟩
  let v := fun z => e (u z)
  let R : Z → (G → ℂ) →ₗ[ℂ] (G → ℂ) := fun z => {
    toFun := fun f x => f (z.val * x)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let T : Z → V →L[ℂ] V := fun z =>
    (e.toLinearMap.comp (p.comp ((R z).comp (D.subtype.comp e.symm.toLinearMap)))).toContinuousLinearMap
  let E : G → V →L[ℂ] ℂ := fun x =>
    ((LinearMap.proj x).comp (D.subtype.comp e.symm.toLinearMap)).toContinuousLinearMap
  have ht (z a : Z) : T a (v z) = v (z*a) := by
    change e (p (R a (e.symm (e (u z))).val)) = e (u (z*a))
    rw [e.symm_apply_apply]
    have he : R a (u z).val = (u (z*a)).val := by
      funext x
      exact congrArg C (mul_assoc z.val a.val x).symm
    rw [he]
    exact congrArg e (DFunLike.congr_fun hp (u (z*a)))
  obtain ⟨K, hK⟩ := (insert (1:ℝ) (S.image (fun a => ‖T a‖) ∪ B.image (fun b => ‖E b‖ * ‖v 1‖))).exists_le
  have hk := hK 1 (Finset.mem_insert_self _ _)
  have hk' : 0 ≤ K := le_trans zero_le_one hk
  have hi (l : List Z) (hl : ∀ a ∈ l, a ∈ S) (z : Z) :
      ‖v (z * l.prod)‖ ≤ K^l.length * ‖v z‖ := by
    induction l generalizing z with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons, ← mul_assoc, List.length_cons, pow_succ, mul_assoc (K ^ l.length)]
      refine (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (z*a)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hk' _)
      rw [← ht]
      exact (T a |>.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (hK _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hl a (by simp)))))) (norm_nonneg _))
  refine ⟨K,hk,?_⟩
  intro b hb l hl
  have h1 := hi l hl 1
  rw [one_mul] at h1
  have he : E b (v l.prod) = C (l.prod.val * b) := by
    change (e.symm (e (u l.prod))).val b = _
    rw [e.symm_apply_apply]
  rw [← he, pow_succ]
  refine ((E b).le_opNorm _).trans ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (hK _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)))) (pow_nonneg hk' _)

theorem sgLog (K A : ℝ) (hk : 1 ≤ K) (ha : 0 ≤ A) :
    ∃ (N : ℕ) (c : ℝ), 0 < c ∧ ∀ (x : ℝ) (n : ℕ), 1 ≤ x →
      (n : ℝ) ≤ A * (1 + Real.log x) → K ^ (n + 1) ≤ c * x ^ N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (A * Real.log K)
  refine ⟨N, Real.exp ((A+1) * Real.log K), Real.exp_pos _, ?_⟩
  intro x n hx hn
  have hK : 0 < K := by linarith
  have hX : 0 < x := by linarith
  apply (Real.log_le_log_iff (pow_pos hK _) (mul_pos (Real.exp_pos _) (pow_pos hX _))).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hX _).ne', Real.log_exp, Real.log_pow,
    Real.log_pow, Nat.cast_add, Nat.cast_one]
  have h1 := mul_le_mul_of_nonneg_right hn (Real.log_nonneg hk)
  have h2 := mul_le_mul_of_nonneg_right hN.le (Real.log_nonneg hx)
  linarith only [h1,h2]


theorem Conjectures.LanglandsBridges.BridgeV3SiegelModerateGrowth : (by
  classical
  exact
    ∀ (G P : Type) [Group G] [Finite P] (Z : P → Subgroup G)
      (C : P → G → ℂ) (f : G → ℂ) (H : G → ℝ),
    (∀ x, 1 ≤ H x) →
    (∀ a, ∃ c : ℝ, 0 < c ∧ ∀ x, H (x*a) ≤ c * H x) →
    (∀ p, ∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
      ∀ z : ↥(Z p), (fun x => C p (z.val*x)) ∈ D) →
    ∀ (B : Finset G) (S : ∀ p, Finset (↥(Z p))) (A : ℝ), 0 ≤ A →
    (∀ x, (∃ b ∈ B, f x = f b) ∨
      ∃ (p : P) (b : G) (_ : b ∈ B) (l : List (↥(Z p))),
        (∀ a ∈ l, a ∈ S p) ∧ (l.length : ℝ) ≤ A * (1 + Real.log (H x)) ∧
        f x = C p (l.prod.val * b)) →
    ∃ N : ℕ, ∀ y ∈ Submodule.span ℂ (Set.range (fun a : G => fun x => f (x*a))),
      ∃ c : ℝ, 0 < c ∧ ∀ x, ‖y x‖ ≤ c * H x ^ N) := by
  classical
  intro G P _ _ Z C f H hH ht hd B S A ha hs
  choose K hk hK using fun p => sgExp G (Z p) (C p) (hd p) B (S p)
  obtain ⟨M,hM⟩ := (Set.finite_range K).bddAbove
  obtain ⟨R,hR⟩ := (B.finite_toSet.image (fun b => ‖f b‖)).bddAbove
  obtain ⟨N,c,hc,hc'⟩ := sgLog (max 1 M) A (le_max_left _ _) ha
  let D := max c R
  have hD : 0 < D := lt_of_lt_of_le hc (le_max_left _ _)
  have hw (x : G) : 0 ≤ H x := le_trans zero_le_one (hH x)
  have hf (x : G) : ‖f x‖ ≤ D * H x ^ N := by
    rcases hs x with ⟨b,hb,h⟩|⟨p,b,hb,l,hl,hlen,h⟩
    · rw [h]
      exact le_trans (show ‖f b‖ ≤ R from hR ⟨b,hb,rfl⟩)
        ((le_max_right c R).trans (le_mul_of_one_le_right hD.le (one_le_pow₀ (hH x))))
    · rw [h]
      exact (hK p b hb l hl).trans ((pow_le_pow_left₀ (zero_le_one.trans (hk p))
        ((show K p ≤ M from hM ⟨p,rfl⟩).trans (le_max_right 1 M)) _).trans
        ((hc' _ _ (hH x) hlen).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (hw x) _))))
  refine ⟨N,?_⟩
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,rfl⟩ := hz
    obtain ⟨d,hd,hd'⟩ := ht a
    refine ⟨D*d^N,by positivity,fun x => ?_⟩
    change ‖f (x*a)‖ ≤ D*d^N * H x ^ N
    rw [mul_assoc,← mul_pow]
    exact (hf _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw _) (hd' x) N) hD.le)
  | zero => exact ⟨1,one_pos,by intro x; simp [pow_nonneg (hw x)]⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,ha,ha'⟩ := hu
    obtain ⟨b,hb,hb'⟩ := hv
    refine ⟨a+b,by positivity,fun x => ?_⟩
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha' x) (hb' x))
  | smul r u _ hu =>
    obtain ⟨a,ha,ha'⟩ := hu
    refine ⟨(‖r‖+1)*a,by positivity,fun x => ?_⟩
    rw [Pi.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul (by linarith) (ha' x) (norm_nonneg _) (by positivity)
