import Mathlib

theorem ed_one {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ W V)
    (hss : ∀ U : Submodule ℂ V, (∀ w x, x ∈ U → ρ w x ∈ U) →
      ∃ U' : Submodule ℂ V, (∀ w x, x ∈ U' → ρ w x ∈ U') ∧ IsCompl U U')
    (hinv : ∀ x, (∀ w, ρ w x = x) → x = 0) :
    (1 : Module.End ℂ V) ∈ Submodule.span ℂ (Set.range fun w => ρ w - 1) := by
  let J := Submodule.span ℂ (Set.range fun w => ρ w - 1)
  let S : Subalgebra ℂ (Module.End ℂ V) := Algebra.adjoin ℂ (Set.range ρ)
  have hρS : ∀ w, ρ w ∈ S := fun w => Algebra.subset_adjoin ⟨w, rfl⟩
  have hJ : ∀ a ∈ S, ∀ T ∈ J, a * T ∈ J := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨g, rfl⟩ := ha
      intro T hT
      induction hT using Submodule.span_induction with
      | mem T hT =>
        obtain ⟨w, rfl⟩ := hT
        have h1 : ρ g * (ρ w - 1) = (ρ (g*w) - 1) - (ρ g - 1) := by
          rw [map_mul, mul_sub, mul_one]
          abel
        show ρ g * (ρ w - 1) ∈ J
        rw [h1]
        exact J.sub_mem (Submodule.subset_span ⟨g*w, rfl⟩) (Submodule.subset_span ⟨g, rfl⟩)
      | zero => rw [mul_zero]; exact J.zero_mem
      | add x y _ _ hx hy => rw [mul_add]; exact J.add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact J.smul_mem c hx
    | algebraMap r =>
      intro T hT
      rw [← Algebra.smul_def]
      exact J.smul_mem r hT
    | add x y _ _ hx hy =>
      intro T hT
      rw [add_mul]
      exact J.add_mem (hx T hT) (hy T hT)
    | mul x y _ _ hx hy =>
      intro T hT
      rw [mul_assoc]
      exact hx _ (hy T hT)
  have hsm : ∀ (a : S) (x : V), a • x = a.val x := fun a x => rfl
  have hSstab : ∀ U : Submodule ℂ V, (∀ w x, x ∈ U → ρ w x ∈ U) →
      ∀ a ∈ S, ∀ x ∈ U, a x ∈ U := by
    intro U hU a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨g, rfl⟩ := ha; exact fun x hx => hU g x hx
    | algebraMap r => exact fun x hx => U.smul_mem r hx
    | add a b _ _ ha hb => exact fun x hx => U.add_mem (ha x hx) (hb x hx)
    | mul a b _ _ ha hb => exact fun x hx => ha _ (hb x hx)
  have hsemi : IsSemisimpleModule S V := by
    refine (isSemisimpleModule_iff S V).2 ⟨fun N => ?_⟩
    obtain ⟨U', hU', hc⟩ := hss (N.restrictScalars ℂ) (fun w x hx => N.smul_mem ⟨ρ w, hρS w⟩ hx)
    let N' : Submodule S V :=
      { U'.toAddSubmonoid with smul_mem' := fun a x hx => hSstab U' hU' a.1 a.2 x hx }
    refine ⟨N', ?_⟩
    constructor
    · rw [Submodule.disjoint_def]
      exact fun x hx hx' => Submodule.disjoint_def.1 hc.disjoint x hx hx'
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      have h1 : x ∈ N.restrictScalars ℂ ⊔ U' := by
        rw [hc.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h1
      exact Submodule.mem_sup.2 ⟨y, hy, z, hz, rfl⟩
  let b := Module.finBasis ℂ V
  let β : Fin (Module.finrank ℂ V) → V := fun i => b i
  let d : W → S := fun w => ⟨ρ w - 1, S.sub_mem (hρS w) S.one_mem⟩
  let N : Submodule S (Fin (Module.finrank ℂ V) → V) :=
    Submodule.span S (Set.range fun w => d w • β)
  obtain ⟨M, hM⟩ := exists_isCompl N
  have hβ : β ∈ N ⊔ M := by
    rw [hM.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨j, hj, m, hm, hjm⟩ := Submodule.mem_sup.1 hβ
  have hm0 : m = 0 := by
    have h1 : ∀ w, d w • m = 0 := by
      intro w
      refine Submodule.disjoint_def.1 hM.disjoint _ ?_ (M.smul_mem _ hm)
      have h2 : d w • m = d w • β - d w • j := by rw [← hjm, smul_add, add_sub_cancel_left]
      rw [h2]
      exact N.sub_mem (Submodule.subset_span ⟨w, rfl⟩) (N.smul_mem _ hj)
    funext i
    refine hinv _ fun w => ?_
    have h3 : (ρ w - 1) (m i) = 0 := congrFun (h1 w) i
    exact sub_eq_zero.1 h3
  rw [hm0, add_zero] at hjm
  rw [hjm] at hj
  have hN : ∀ f ∈ N, ∃ T ∈ J, ∀ i, f i = T (b i) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨w, rfl⟩ := hf
      exact ⟨ρ w - 1, Submodule.subset_span ⟨w, rfl⟩, fun i => rfl⟩
    | zero => exact ⟨0, J.zero_mem, fun i => rfl⟩
    | add f g _ _ hf hg =>
      obtain ⟨T, hT, h1⟩ := hf
      obtain ⟨T', hT', h2⟩ := hg
      exact ⟨T + T', J.add_mem hT hT', fun i => by
        rw [Pi.add_apply, h1, h2, LinearMap.add_apply]⟩
    | smul a f _ hf =>
      obtain ⟨T, hT, h1⟩ := hf
      exact ⟨a.1 * T, hJ _ a.2 _ hT, fun i => by
        rw [Pi.smul_apply, h1]
        rfl⟩
  obtain ⟨T, hT, h⟩ := hN β hj
  have h1 : T = 1 := b.ext fun i => (h i).symm
  rwa [h1] at hT

theorem ed_cop {C : Type} [AddCommGroup C] [Module ℂ C] (S : Module.End ℂ C) (x : C) (r s : ℕ)
    (h1 : ((S - 1) ^ r) x = 0) (h2 : (S ^ s) x = 0) : x = 0 := by
  have h : IsCoprime ((Polynomial.X - 1 : Polynomial ℂ) ^ r) (Polynomial.X ^ s) :=
    IsCoprime.pow ⟨-1, 1, by ring⟩
  obtain ⟨a, b, hab⟩ := h
  have h3 := congrArg (fun q => Polynomial.aeval S q x) hab
  simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X, map_one, LinearMap.add_apply,
    Module.End.mul_apply, h1, h2, map_zero, add_zero, Module.End.one_apply] at h3
  exact h3.symm

theorem Conjectures.LanglandsBridges.BridgeV2ExcursionDeterminantSeparator : (by
  classical
  exact
    ∀ (W V : Type) [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ W V),
    let E := Module.End ℂ V
    let stable := fun U : Submodule ℂ V => ∀ w x, x ∈ U → ρ w x ∈ U
    (∀ U, stable U → ∃ U', stable U' ∧ IsCompl U U') →
    (∀ x, (∀ w, ρ w x = x) → x = 0) →
    ∃ (n : ℕ) (w : Fin n → W) (a : Fin n → ℂ),
      let A := fun y : Fin n → E => ∑ i, a i • (y i - 1)
      let F := fun y => LinearMap.det (A y)
      A (fun i => ρ (w i)) = 1 ∧
      F (fun i => ρ (w i)) = 1 ∧
      (∀ (u : Eˣ) (y : Fin n → E), F (fun i => u.val * y i * u.inv) = F y) ∧
      (∀ y : Fin n → E, (∃ x : V, x ≠ 0 ∧ ∀ i, y i x = x) → F y = 0) ∧
      ∀ (B C : Type) [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
        (T : Module.End ℂ B) (L : B →ₗ[ℂ] C) (S : Module.End ℂ C)
        (v : B) (y : Fin n → E),
        (∀ x, L (T x) = S (L x)) →
        (∃ x : V, x ≠ 0 ∧ ∀ i, y i x = x) →
        (∃ r : ℕ, ((T - F (fun i => ρ (w i)) • (1 : Module.End ℂ B)) ^ r) v = 0) →
        (∃ r : ℕ, ((S - F y • (1 : Module.End ℂ C)) ^ r) (L v) = 0) →
        L v = 0) := by
  classical
  intro W V _ _ _ _ ρ E stable hss hinv
  obtain ⟨n, a, g, hg⟩ := Submodule.mem_span_set'.1 (ed_one ρ hss hinv)
  choose w hw using fun i => (g i).2
  have hA1 : ∑ i, a i • (ρ (w i) - 1) = (1 : E) := by
    refine Eq.trans ?_ hg
    exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (hw i)
  refine ⟨n, w, a, ?_⟩
  intro A F
  have hF1 : F (fun i => ρ (w i)) = 1 := by
    show LinearMap.det (∑ i, a i • (ρ (w i) - 1)) = 1
    rw [hA1]
    exact LinearMap.det_id
  have hF0 : ∀ y : Fin n → E, (∃ x : V, x ≠ 0 ∧ ∀ i, y i x = x) → F y = 0 := by
    rintro y ⟨x, hx, hy⟩
    by_contra h
    have h1 : IsUnit (A y) := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
    obtain ⟨u, hu⟩ := h1
    have h2 : A y x = 0 := by
      show (∑ i, a i • (y i - 1)) x = 0
      rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [LinearMap.smul_apply, LinearMap.sub_apply, hy i, Module.End.one_apply, sub_self, smul_zero]
    apply hx
    have h3 : (u.inv * u.val) x = x := by rw [u.inv_val]; rfl
    rw [← h3, Module.End.mul_apply, hu, h2, map_zero]
  refine ⟨hA1, hF1, ?_, hF0, ?_⟩
  · intro u y
    have h1 : A (fun i => u.val * y i * u.inv) = u.val * A y * u.inv := by
      show ∑ i, a i • (u.val * y i * u.inv - 1) = u.val * (∑ i, a i • (y i - 1)) * u.inv
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, u.val_inv]
    show LinearMap.det (A _) = LinearMap.det (A y)
    rw [h1, map_mul, map_mul, mul_right_comm, ← map_mul, u.val_inv, map_one, one_mul]
  · intro B C _ _ _ _ T L S v y hL hy h1 h2
    obtain ⟨r, hr⟩ := h1
    obtain ⟨s, hs⟩ := h2
    rw [hF1, one_smul] at hr
    rw [hF0 y hy, zero_smul, sub_zero] at hs
    refine ed_cop S (L v) r s ?_ hs
    have h3 : ∀ (k : ℕ) x, L (((T - 1) ^ k) x) = ((S - 1) ^ k) (L x) := by
      intro k
      induction k with
      | zero => exact fun x => rfl
      | succ k ih =>
        intro x
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih,
          LinearMap.sub_apply, LinearMap.sub_apply, map_sub, hL]
        rfl
    rw [← h3, hr, map_zero]
