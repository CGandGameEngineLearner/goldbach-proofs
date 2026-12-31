import Conjectures.EdgePublic.FerroPermutationComparison.PathBounds

namespace FerroPermCmp

open Finset BigOperators

section EuclideanHelpers

abbrev ESpace (α : Type*) := EuclideanSpace ℝ α

noncomputable def toE {α : Type*} (f : α → ℝ) : ESpace α := WithLp.toLp 2 f

lemma inner_eq_sum {α : Type*} [Fintype α] (u v : ESpace α) :
    inner ℝ u v = ∑ x : α, u.ofLp x * v.ofLp x := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  simp [mul_comm]

lemma norm_sq_eq_sum {α : Type*} [Fintype α] (v : ESpace α) :
    ‖v‖ ^ 2 = ∑ x : α, (v.ofLp x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma spectral_projection_lower_bound {α : Type*} [Fintype α]
    {T : ESpace α →ₗ[ℝ] ESpace α} (hT : T.IsSymmetric)
    {c : ℝ} {V_prev V_cur : Submodule ℝ (ESpace α)}
    (hprev_inv : ∀ u ∈ V_prev, T u ∈ V_prev)
    (hcur_inv : ∀ u ∈ V_cur, T u ∈ V_cur)
    {ι : Type*} (U : ι → Submodule ℝ (ESpace α))
    (hU_inv : ∀ i, ∀ u ∈ U i, T u ∈ U i)
    (hU_lb : ∀ i, ∀ u ∈ U i, c * ‖u‖ ^ 2 ≤ inner ℝ u (T u))
    (hspan : V_cur ≤ V_prev ⊔ ⨆ i, U i) :
    ∀ v ∈ V_cur ⊓ V_prevᗮ, c * ‖v‖ ^ 2 ≤ inner ℝ v (T v) := by
  let b := hT.eigenvectorBasis rfl
  let μ := hT.eigenvalues rfl
  let P_lt : ESpace α →ₗ[ℝ] ESpace α :=
    ∑ j : Fin (Module.finrank ℝ (ESpace α)),
      if μ j < c then
        (LinearMap.smulRight (innerSL ℝ (b j)).toLinearMap (b j))
      else 0
  have hP_apply : ∀ u : ESpace α,
      P_lt u = ∑ j, if μ j < c then (b.repr u j) • b j else 0 := by
    intro u
    simp only [P_lt, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · simp only [LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      rw [b.repr_apply_apply]
    · simp
  have hP_eig : ∀ (u : ESpace α) (lam : ℝ), T u = lam • u →
      P_lt u = if lam < c then u else 0 := by
    intro u lam hTu
    have horth : ∀ j, μ j ≠ lam → b.repr u j = 0 := by
      intro j hne
      have h1 : μ j * b.repr u j = lam * b.repr u j := by
        have ha := hT.eigenvectorBasis_apply_self_apply rfl u j
        rw [hTu, map_smul, PiLp.smul_apply, smul_eq_mul] at ha
        exact ha.symm
      have h2 : (μ j - lam) * b.repr u j = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
    rw [hP_apply]
    split_ifs with hlt
    · have hsum : ∑ j, (if μ j < c then b.repr u j • b j else 0) = ∑ j, b.repr u j • b j := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs with hj
        · rfl
        · have hne : μ j ≠ lam := by linarith
          rw [horth j hne, zero_smul]
      rw [hsum, b.sum_repr]
    · apply Finset.sum_eq_zero
      intro j _
      split_ifs with hj
      · have hne : μ j ≠ lam := by linarith
        rw [horth j hne, zero_smul]
      · rfl
  have hP_preserves : ∀ (K : Submodule ℝ (ESpace α)), (∀ u ∈ K, T u ∈ K) →
      ∀ u ∈ K, P_lt u ∈ K := by
    intro K hK u hu
    let TK : K →ₗ[ℝ] K := LinearMap.restrict T (fun x hx => hK x hx)
    have hTK_symm : TK.IsSymmetric := by
      intro x y
      exact hT x.1 y.1
    let bK := hTK_symm.eigenvectorBasis rfl
    let μK := hTK_symm.eigenvalues rfl
    have hu_eq : (⟨u, hu⟩ : K) = ∑ j, (bK.repr ⟨u, hu⟩ j) • bK j := (bK.sum_repr ⟨u, hu⟩).symm
    have hu_val : u = ∑ j, (bK.repr ⟨u, hu⟩ j) • (bK j).1 := by
      have := congr_arg Subtype.val hu_eq
      simpa using this
    rw [hu_val, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    have heig : T (bK j).1 = μK j • (bK j).1 := by
      have h := hTK_symm.apply_eigenvectorBasis rfl j
      exact congr_arg Subtype.val h
    rw [hP_eig (bK j).1 (μK j) heig]
    split_ifs
    · exact (bK j).2
    · exact Submodule.zero_mem K
  have hP_kill : ∀ (K : Submodule ℝ (ESpace α)), (∀ u ∈ K, T u ∈ K) →
      (∀ u ∈ K, c * ‖u‖ ^ 2 ≤ inner ℝ u (T u)) → ∀ u ∈ K, P_lt u = 0 := by
    intro K hK hlb u hu
    let TK : K →ₗ[ℝ] K := LinearMap.restrict T (fun x hx => hK x hx)
    have hTK_symm : TK.IsSymmetric := fun x y => hT x.1 y.1
    let bK := hTK_symm.eigenvectorBasis rfl
    let μK := hTK_symm.eigenvalues rfl
    have hu_val : u = ∑ j, (bK.repr ⟨u, hu⟩ j) • (bK j).1 := by
      have := congr_arg Subtype.val (bK.sum_repr ⟨u, hu⟩).symm
      simpa using this
    rw [hu_val, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul]
    have heig : T (bK j).1 = μK j • (bK j).1 :=
      congr_arg Subtype.val (hTK_symm.apply_eigenvectorBasis rfl j)
    have hnorm : ‖(bK j).1‖ = 1 := bK.orthonormal.1 j
    have hge : c ≤ μK j := by
      have h := hlb (bK j).1 (bK j).2
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hnorm] at h
      linarith
    rw [hP_eig (bK j).1 (μK j) heig]
    simp [not_lt.mpr hge]
  have hP_range : ∀ u ∈ V_cur, P_lt u ∈ V_prev := by
    intro u hu
    have hu' : u ∈ V_prev ⊔ ⨆ i, U i := hspan hu
    rcases Submodule.mem_sup.mp hu' with ⟨x, hx, y, hy, rfl⟩
    rw [map_add]
    have hy0 : P_lt y = 0 := by
      have hker : ⨆ i, U i ≤ LinearMap.ker P_lt := by
        rw [iSup_le_iff]
        intro i w hw
        exact hP_kill (U i) (hU_inv i) (hU_lb i) w hw
      exact hker hy
    rw [hy0, add_zero]
    exact hP_preserves V_prev hprev_inv x hx
  intro v hv
  have horth_inv : ∀ u ∈ V_prevᗮ, T u ∈ V_prevᗮ := by
    intro u hu x hx
    rw [← hT x u]
    exact hu (T x) (hprev_inv x hx)
  have hPv_mem : P_lt v ∈ V_cur ⊓ V_prevᗮ :=
    ⟨hP_preserves V_cur hcur_inv v hv.1, hP_preserves V_prevᗮ horth_inv v hv.2⟩
  have hPv_prev : P_lt v ∈ V_prev := hP_range v hv.1
  have hPv_zero : P_lt v = 0 := by
    have h0 : inner ℝ (P_lt v) (P_lt v) = 0 := hPv_mem.2 (P_lt v) hPv_prev
    exact inner_self_eq_zero.mp h0
  have hrepr_zero : ∀ j, μ j < c → b.repr v j = 0 := by
    intro j hj
    have h1 := congr_arg (fun w => b.repr w j) hPv_zero
    rw [hP_apply, map_sum, map_zero] at h1
    have hsum_apply : ∀ (f : Fin (Module.finrank ℝ (ESpace α)) → ESpace (Fin (Module.finrank ℝ (ESpace α)))),
        (∑ k, f k).ofLp j = ∑ k, (f k).ofLp j := by
      intro f
      induction (Finset.univ : Finset (Fin (Module.finrank ℝ (ESpace α)))) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, WithLp.ofLp_add, Pi.add_apply, ih]
    have heval : (∑ k, b.repr (if μ k < c then b.repr v k • b k else 0)).ofLp j = (b.repr v).ofLp j := by
      rw [hsum_apply]
      rw [Finset.sum_eq_single j]
      · simp [hj, b.repr_self]
      · intro k _ hkj
        split_ifs
        · simp [b.repr_self, hkj.symm]
        · simp
      · intro h; exact absurd (Finset.mem_univ j) h
    have h1' : (∑ k, b.repr (if μ k < c then b.repr v k • b k else 0)).ofLp j = 0 := by
      simpa using h1
    rw [heval] at h1'
    exact h1'
  have hinner_T : inner ℝ v (T v) = ∑ j, μ j * ((b.repr v).ofLp j) ^ 2 := by
    rw [← b.repr.inner_map_map v (T v), inner_eq_sum]
    apply Finset.sum_congr rfl
    intro j _
    have ha : (b.repr (T v)).ofLp j = μ j * (b.repr v).ofLp j :=
      hT.eigenvectorBasis_apply_self_apply rfl v j
    rw [ha]
    ring
  have hnorm_v : ‖v‖ ^ 2 = ∑ j, ((b.repr v).ofLp j) ^ 2 := by
    rw [← b.repr.norm_map v, norm_sq_eq_sum]
  rw [hinner_T, hnorm_v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : μ j < c
  · rw [hrepr_zero j hj]; simp
  · have hge : c ≤ μ j := le_of_not_gt hj
    exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)

end EuclideanHelpers

section Rk3Perm

def permLeftAct (n : ℕ) : PermAction (Fin n) (Equiv.Perm (Fin n)) where
  act σ τ := σ * τ
  act_one τ := one_mul τ
  act_mul σ₁ σ₂ τ := mul_assoc σ₁ σ₂ τ

def permRightAct (n : ℕ) : PermAction (Fin n) (Equiv.Perm (Fin n)) where
  act σ τ := τ * σ⁻¹
  act_one τ := by simp
  act_mul σ₁ σ₂ τ := by simp [mul_inv_rev, mul_assoc]

lemma perm_K_left_eq_right (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, hForm (permLeftAct n) i j f =
      ∑ i : Fin n, ∑ j : Fin n, hForm (permRightAct n) i j f := by
  simp only [hForm, ← Finset.mul_sum]
  congr 1
  have hswap3 : ∀ g : Fin n → Fin n → Equiv.Perm (Fin n) → ℝ,
      ∑ i : Fin n, ∑ j : Fin n, ∑ τ : Equiv.Perm (Fin n), g i j τ =
      ∑ τ : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n, g i j τ := by
    intro g
    calc
      ∑ i, ∑ j, ∑ τ, g i j τ = ∑ i, ∑ τ, ∑ j, g i j τ :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ τ, ∑ i, ∑ j, g i j τ := Finset.sum_comm
  rw [hswap3, hswap3]
  apply Finset.sum_congr rfl
  intro τ _
  have hconj : ∀ i j : Fin n, τ * Equiv.swap i j = Equiv.swap (τ i) (τ j) * τ := by
    intro i j
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases h1 : x = i
    · subst h1; simp
    · by_cases h2 : x = j
      · subst h2; simp
      · have h3 : τ x ≠ τ i := fun h => h1 (τ.injective h)
        have h4 : τ x ≠ τ j := fun h => h2 (τ.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hbij : ∑ i : Fin n, ∑ j : Fin n, (f (Equiv.swap i j * τ) - f τ) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (f (Equiv.swap (τ i) (τ j) * τ) - f τ) ^ 2 := by
    symm
    refine Fintype.sum_equiv τ _ _ fun i => ?_
    exact Fintype.sum_equiv τ _ _ fun j => rfl
  calc
    ∑ i : Fin n, ∑ j : Fin n, (f ((permLeftAct n).act (Equiv.swap i j) τ) - f τ) ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, (f (Equiv.swap i j * τ) - f τ) ^ 2 := rfl
    _ = ∑ i : Fin n, ∑ j : Fin n, (f (Equiv.swap (τ i) (τ j) * τ) - f τ) ^ 2 := hbij
    _ = ∑ i : Fin n, ∑ j : Fin n, (f ((permRightAct n).act (Equiv.swap i j) τ) - f τ) ^ 2 := by
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
        dsimp [permRightAct]; rw [hconj i j]

noncomputable def KPermOp (n : ℕ) : ESpace (Equiv.Perm (Fin n)) →ₗ[ℝ] ESpace (Equiv.Perm (Fin n)) where
  toFun v := toE fun τ =>
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ))
  map_add' u v := by
    ext τ; simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
  map_smul' c v := by
    ext τ; simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [← mul_assoc, mul_comm c (1 / 2 : ℝ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

lemma KPermOp_isSymmetric (n : ℕ) : (KPermOp n).IsSymmetric := by
  intro u v
  rw [inner_eq_sum, inner_eq_sum]
  simp only [KPermOp, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp]
  have hswap : ∀ i j : Fin n,
      ∑ τ : Equiv.Perm (Fin n), u.ofLp τ * v.ofLp (Equiv.swap i j * τ) =
      ∑ τ : Equiv.Perm (Fin n), u.ofLp (Equiv.swap i j * τ) * v.ofLp τ := by
    intro i j
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _ fun τ => ?_
    simp
  have hL : ∑ τ : Equiv.Perm (Fin n), u.ofLp τ * ((1 / 2 : ℝ) * ∑ i, ∑ j, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ))) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (∑ τ : Equiv.Perm (Fin n), u.ofLp τ * v.ofLp τ -
         ∑ τ : Equiv.Perm (Fin n), u.ofLp τ * v.ofLp (Equiv.swap i j * τ)) := by
    have h1 : ∀ τ : Equiv.Perm (Fin n),
        u.ofLp τ * ((1 / 2 : ℝ) * ∑ i, ∑ j, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ))) =
        (1 / 2 : ℝ) * ∑ i, ∑ j, (u.ofLp τ * v.ofLp τ - u.ofLp τ * v.ofLp (Equiv.swap i j * τ)) := by
      intro τ; rw [← mul_assoc, mul_comm (u.ofLp τ), mul_assoc, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_sub_distrib]
  have hR : ∑ τ : Equiv.Perm (Fin n), ((1 / 2 : ℝ) * ∑ i, ∑ j, (u.ofLp τ - u.ofLp (Equiv.swap i j * τ))) * v.ofLp τ =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (∑ τ : Equiv.Perm (Fin n), u.ofLp τ * v.ofLp τ -
         ∑ τ : Equiv.Perm (Fin n), u.ofLp (Equiv.swap i j * τ) * v.ofLp τ) := by
    have h1 : ∀ τ : Equiv.Perm (Fin n),
        ((1 / 2 : ℝ) * ∑ i, ∑ j, (u.ofLp τ - u.ofLp (Equiv.swap i j * τ))) * v.ofLp τ =
        (1 / 2 : ℝ) * ∑ i, ∑ j, (u.ofLp τ * v.ofLp τ - u.ofLp (Equiv.swap i j * τ) * v.ofLp τ) := by
      intro τ; rw [mul_assoc, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_sub_distrib]
  rw [hL, hR]
  congr 1; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [hswap i j]

lemma inner_KPermOp_eq_sum_hForm (n : ℕ) (v : ESpace (Equiv.Perm (Fin n))) :
    inner ℝ v (KPermOp n v) = ∑ i : Fin n, ∑ j : Fin n, hForm (permLeftAct n) i j v.ofLp := by
  rw [inner_eq_sum]
  simp only [KPermOp, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp, hForm_eq_half_sub,
    permLeftAct, ← Finset.mul_sum]
  have hL : ∑ τ : Equiv.Perm (Fin n),
      v.ofLp τ * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ))) =
      (1 / 2 : ℝ) * ∑ τ : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n,
        v.ofLp τ * (v.ofLp τ - v.ofLp (Equiv.swap i j * τ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro τ _
    rw [← mul_assoc, mul_comm (v.ofLp τ), mul_assoc, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  rw [hL]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  exact Finset.sum_comm

def depSubspace (n : ℕ) (S : Finset (Fin n)) : Submodule ℝ (ESpace (Equiv.Perm (Fin n))) :=
  { carrier := {v | ∀ τ₁ τ₂ : Equiv.Perm (Fin n), (∀ x ∈ S, τ₁ x = τ₂ x) → v.ofLp τ₁ = v.ofLp τ₂}, add_mem' := fun hu hv τ₁ τ₂ h => by
      simp only [WithLp.ofLp_add, Pi.add_apply]; rw [hu τ₁ τ₂ h, hv τ₁ τ₂ h],
    zero_mem' := fun _ _ _ => by simp,
    smul_mem' := fun c v hv τ₁ τ₂ h => by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; rw [hv τ₁ τ₂ h] }

def VPerm (n k : ℕ) : Submodule ℝ (ESpace (Equiv.Perm (Fin n))) :=
  ⨆ (S : Finset (Fin n)) (_ : S.card ≤ k), depSubspace n S

noncomputable def WPerm (n k : ℕ) : Submodule ℝ (ESpace (Equiv.Perm (Fin n))) :=
  if k = 0 then VPerm n 0 else VPerm n k ⊓ (VPerm n (k - 1))ᗮ

lemma depSubspace_KPerm_inv (n : ℕ) (S : Finset (Fin n)) :
    ∀ v ∈ depSubspace n S, KPermOp n v ∈ depSubspace n S := by
  intro v hv τ₁ τ₂ hS
  simp only [KPermOp, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have h1 : v.ofLp τ₁ = v.ofLp τ₂ := hv τ₁ τ₂ hS
  have h2 : v.ofLp (Equiv.swap i j * τ₁) = v.ofLp (Equiv.swap i j * τ₂) := by
    apply hv
    intro x hx
    simp [hS x hx]
  rw [h1, h2]

lemma VPerm_KPerm_inv (n k : ℕ) : ∀ v ∈ VPerm n k, KPermOp n v ∈ VPerm n k := by
  intro v hv
  have hle : VPerm n k ≤ Submodule.comap (KPermOp n) (VPerm n k) := by
    unfold VPerm
    rw [iSup_le_iff]
    intro S
    rw [iSup_le_iff]
    intro hS u hu
    exact Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS (depSubspace_KPerm_inv n S u hu))
  exact hle hv

lemma VPerm_top_of_pred {n : ℕ} (hn : 1 ≤ n) : VPerm n (n - 1) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  let x₀ : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin n) := Finset.univ.erase x₀
  have hScard : S.card ≤ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin]
  apply Submodule.mem_iSup_of_mem S
  apply Submodule.mem_iSup_of_mem hScard
  intro τ₁ τ₂ hS
  have heq : τ₁ = τ₂ := by
    refine Equiv.ext fun x => ?_
    by_cases hx : x = x₀
    · subst hx
      by_contra hne
      let y : Fin n := τ₂⁻¹ (τ₁ x₀)
      have hy : τ₂ y = τ₁ x₀ := τ₂.apply_symm_apply (τ₁ x₀)
      by_cases hy0 : y = x₀
      · rw [hy0] at hy; exact hne hy.symm
      · have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩
        have h1 := hS y hyS
        rw [← h1] at hy
        exact hy0 (τ₁.injective hy)
    · exact hS x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
  rw [heq]

private lemma sum_over_unoccupied_eq_zero {n : ℕ} {S : Finset (Fin n)} {x₀ : Fin n} (hx₀ : x₀ ∈ S)
    {v : ESpace (Equiv.Perm (Fin n))} (hv : v ∈ depSubspace n S)
    (horth : v ∈ (depSubspace n (S.erase x₀))ᗮ) (τ : Equiv.Perm (Fin n)) :
    v.ofLp τ + ∑ j ∈ (S.image τ)ᶜ, v.ofLp (Equiv.swap (τ x₀) j * τ) = 0 := by
  let S' := S.erase x₀
  let g : ESpace (Equiv.Perm (Fin n)) := toE fun π =>
    if ∀ x ∈ S', π x = τ x then 1 else 0
  have hg_mem : g ∈ depSubspace n S' := by
    intro π₁ π₂ h
    simp only [g, toE, WithLp.ofLp_toLp]
    have hiff : (∀ x ∈ S', π₁ x = τ x) ↔ (∀ x ∈ S', π₂ x = τ x) :=
      ⟨fun hp x hx => by rw [← h x hx]; exact hp x hx,
       fun hp x hx => by rw [h x hx]; exact hp x hx⟩
    simp [hiff]
  have hinner0 : ∑ π : Equiv.Perm (Fin n), g.ofLp π * v.ofLp π = 0 := by
    have h := horth g hg_mem
    rw [inner_eq_sum] at h
    exact h
  let F : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => ∀ x ∈ S', π x = τ x
  have hsumF : ∑ π ∈ F, v.ofLp π = 0 := by
    have hrew : ∑ π : Equiv.Perm (Fin n), g.ofLp π * v.ofLp π = ∑ π ∈ F, v.ofLp π := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro π _
      simp [g, toE]
    rw [← hrew, hinner0]
  let avail : Finset (Fin n) := (S'.image τ)ᶜ
  have hmaps : ∀ π ∈ F, π x₀ ∈ avail := by
    intro π hπ
    have hπ' := (Finset.mem_filter.mp hπ).2
    simp only [avail, Finset.mem_compl, Finset.mem_image]
    rintro ⟨y, hy, hyEq⟩
    have hy_ne : y ≠ x₀ := (Finset.mem_erase.mp hy).1
    have h1 := hπ' y hy
    rw [hyEq] at h1
    exact hy_ne (π.injective h1)
  have hfiber : ∀ a ∈ avail,
      ∑ π ∈ F.filter (fun π => π x₀ = a), v.ofLp π =
        ((F.filter (fun π => π x₀ = a)).card : ℝ) *
          (if a = τ x₀ then v.ofLp τ else v.ofLp (Equiv.swap (τ x₀) a * τ)) := by
    intro a ha
    let π₀ : Equiv.Perm (Fin n) := if a = τ x₀ then τ else Equiv.swap (τ x₀) a * τ
    have hval : ∀ π ∈ F.filter (fun π => π x₀ = a), v.ofLp π = v.ofLp π₀ := by
      intro π hπ
      obtain ⟨hπF, hπx⟩ := Finset.mem_filter.mp hπ
      have hπS' := (Finset.mem_filter.mp hπF).2
      apply hv
      intro x hx
      by_cases hxx : x = x₀
      · subst hxx
        dsimp [π₀]
        split_ifs with ha0
        · rw [hπx, ha0]
        · simp [hπx]
      · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxx, hx⟩
        rw [hπS' x hxS']
        dsimp [π₀]
        split_ifs with ha0
        · rfl
        · have hne1 : τ x ≠ τ x₀ := fun h => hxx (τ.injective h)
          have hne2 : τ x ≠ a := by
            intro h
            have : a ∈ S'.image τ := Finset.mem_image.mpr ⟨x, hxS', h⟩
            exact (Finset.mem_compl.mp ha) this
          simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    dsimp [π₀]
    split_ifs <;> rfl
  have hcard_eq : ∀ a ∈ avail,
      (F.filter (fun π => π x₀ = a)).card = (F.filter (fun π => π x₀ = τ x₀)).card := by
    intro a ha
    refine Finset.card_bij (fun π _ => Equiv.swap (τ x₀) a * π) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hπF, hπx⟩ := Finset.mem_filter.mp hπ
      have hπS' := (Finset.mem_filter.mp hπF).2
      simp only [Finset.mem_filter, F, Finset.mem_univ, true_and]
      refine ⟨?_, by simp [hπx]⟩
      intro x hx
      have hxx : x ≠ x₀ := (Finset.mem_erase.mp hx).1
      have h1 := hπS' x hx
      have hne1 : τ x ≠ τ x₀ := fun h => hxx (τ.injective h)
      have hne2 : τ x ≠ a := fun h => (Finset.mem_compl.mp ha) (Finset.mem_image.mpr ⟨x, hx, h⟩)
      simp [h1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π hπ
      obtain ⟨hπF, hπx⟩ := Finset.mem_filter.mp hπ
      have hπS' := (Finset.mem_filter.mp hπF).2
      refine ⟨Equiv.swap (τ x₀) a * π, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, F, Finset.mem_univ, true_and]
      refine ⟨?_, by simp [hπx]⟩
      intro x hx
      have hxx : x ≠ x₀ := (Finset.mem_erase.mp hx).1
      have h1 := hπS' x hx
      have hne1 : τ x ≠ τ x₀ := fun h => hxx (τ.injective h)
      have hne2 : τ x ≠ a := fun h => (Finset.mem_compl.mp ha) (Finset.mem_image.mpr ⟨x, hx, h⟩)
      simp [h1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hcard_pos : 0 < (F.filter (fun π => π x₀ = τ x₀)).card := by
    apply Finset.card_pos.mpr
    exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ τ, fun _ _ => rfl⟩, rfl⟩⟩
  have hpart : ∑ π ∈ F, v.ofLp π =
      ∑ a ∈ avail, ∑ π ∈ F.filter (fun π => π x₀ = a), v.ofLp π := by
    rw [Finset.sum_fiberwise_of_maps_to hmaps]
  rw [hpart] at hsumF
  have hfactor : ∑ a ∈ avail, ∑ π ∈ F.filter (fun π => π x₀ = a), v.ofLp π =
      ((F.filter (fun π => π x₀ = τ x₀)).card : ℝ) *
        ∑ a ∈ avail, (if a = τ x₀ then v.ofLp τ else v.ofLp (Equiv.swap (τ x₀) a * τ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hfiber a ha, hcard_eq a ha]
  rw [hfactor] at hsumF
  have hsum_avail0 : ∑ a ∈ avail, (if a = τ x₀ then v.ofLp τ else v.ofLp (Equiv.swap (τ x₀) a * τ)) = 0 :=
    (mul_eq_zero.mp hsumF).resolve_left (by positivity)
  have hτx₀_mem : τ x₀ ∈ avail := by
    simp only [avail, Finset.mem_compl, Finset.mem_image]
    rintro ⟨y, hy, hyEq⟩
    exact (Finset.mem_erase.mp hy).1 (τ.injective hyEq)
  have herase_eq : avail.erase (τ x₀) = (S.image τ)ᶜ := by
    ext a
    simp only [avail, Finset.mem_erase, Finset.mem_compl, Finset.mem_image, S']
    constructor
    · rintro ⟨hne, hnot⟩ ⟨y, hy, rfl⟩
      by_cases hy0 : y = x₀
      · exact hne (by rw [hy0])
      · exact hnot ⟨y, ⟨hy0, hy⟩, rfl⟩
    · intro hnot
      refine ⟨fun h => hnot ⟨x₀, hx₀, h.symm⟩, ?_⟩
      rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hnot ⟨y, hy, rfl⟩
  rw [← Finset.add_sum_erase _ _ hτx₀_mem, herase_eq] at hsum_avail0
  simp only [ite_true] at hsum_avail0
  have hclean : ∑ j ∈ (S.image τ)ᶜ, (if j = τ x₀ then v.ofLp τ else v.ofLp (Equiv.swap (τ x₀) j * τ)) =
      ∑ j ∈ (S.image τ)ᶜ, v.ofLp (Equiv.swap (τ x₀) j * τ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne : j ≠ τ x₀ := fun h => (Finset.mem_compl.mp hj) (Finset.mem_image.mpr ⟨x₀, hx₀, h.symm⟩)
    simp [hne]
  rw [hclean] at hsum_avail0
  exact hsum_avail0

private lemma rk3_perm_on_fiber {n k : ℕ} {S : Finset (Fin n)} (hScard : S.card = k)
    {v : ESpace (Equiv.Perm (Fin n))} (hv : v ∈ depSubspace n S)
    (horth : ∀ x₀ ∈ S, v ∈ (depSubspace n (S.erase x₀))ᗮ) :
    ((k * (n - k + 1) : ℕ) : ℝ) * ‖v‖ ^ 2 ≤ inner ℝ v (KPermOp n v) := by
  have hkle : k ≤ n := by
    rw [← hScard]
    exact le_trans (Finset.card_le_univ S) (by simp)
  rw [inner_eq_sum]
  simp only [KPermOp, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp]
  have hsplit_inner : ∀ τ : Equiv.Perm (Fin n),
      ∑ i : Fin n, ∑ j : Fin n, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ)) =
      (∑ i ∈ S.image τ, ∑ j ∈ S.image τ, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ))) +
      2 * ((k * (n - k + 1) : ℕ) : ℝ) * v.ofLp τ := by
    intro τ
    let I := S.image τ
    have hIcard : I.card = k := by
      rw [Finset.card_image_of_injective S τ.injective, hScard]
    have hIc_card : Iᶜ.card = n - k := by
      rw [Finset.card_compl, Fintype.card_fin, hIcard]
    have hsplit1 : ∀ g : Fin n → Fin n → ℝ,
        ∑ i : Fin n, ∑ j : Fin n, g i j =
        (∑ i ∈ I, ∑ j ∈ I, g i j) +
        (∑ i ∈ I, ∑ j ∈ Iᶜ, g i j) +
        (∑ i ∈ Iᶜ, ∑ j ∈ I, g i j) +
        (∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, g i j) := by
      intro g
      rw [← Finset.sum_add_sum_compl I]
      have hA : ∑ i ∈ I, ∑ j : Fin n, g i j = (∑ i ∈ I, ∑ j ∈ I, g i j) + (∑ i ∈ I, ∑ j ∈ Iᶜ, g i j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl I (g i)).symm
      have hB : ∑ i ∈ Iᶜ, ∑ j : Fin n, g i j = (∑ i ∈ Iᶜ, ∑ j ∈ I, g i j) + (∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, g i j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl I (g i)).symm
      rw [hA, hB]; ring
    rw [hsplit1]
    have hcc : ∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ)) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      apply Finset.sum_eq_zero; intro j hj
      have heq : v.ofLp (Equiv.swap i j * τ) = v.ofLp τ := by
        apply hv
        intro x hx
        have hxI : τ x ∈ I := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hne1 : τ x ≠ i := fun h => (Finset.mem_compl.mp hi) (h ▸ hxI)
        have hne2 : τ x ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hxI)
        simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [heq, sub_self]
    have hsym : ∑ i ∈ Iᶜ, ∑ j ∈ I, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ)) =
        ∑ i ∈ I, ∑ j ∈ Iᶜ, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [Equiv.swap_comm]
    have hcross : ∑ i ∈ I, ∑ j ∈ Iᶜ, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ)) =
        ((k * (n - k + 1) : ℕ) : ℝ) * v.ofLp τ := by
      have hterm : ∀ i ∈ I, ∑ j ∈ Iᶜ, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ)) =
          ((n - k + 1 : ℕ) : ℝ) * v.ofLp τ := by
        intro i hi
        obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hi
        have h0 := sum_over_unoccupied_eq_zero hx₀ hv (horth x₀ hx₀) τ
        rw [Finset.sum_sub_distrib, Finset.sum_const, hIc_card, nsmul_eq_mul]
        push_cast
        linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hIcard, nsmul_eq_mul]
      push_cast
      ring
    rw [hcc, hsym, hcross]
    ring
  have hdiag_nn : 0 ≤ ∑ τ : Equiv.Perm (Fin n),
      v.ofLp τ * ∑ i ∈ S.image τ, ∑ j ∈ S.image τ, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ)) := by
    have hrew : ∑ τ : Equiv.Perm (Fin n),
        v.ofLp τ * ∑ i ∈ S.image τ, ∑ j ∈ S.image τ, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ)) =
        (1 / 2 : ℝ) * ∑ τ : Equiv.Perm (Fin n), ∑ x ∈ S, ∑ y ∈ S,
          (v.ofLp (Equiv.swap (τ x) (τ y) * τ) - v.ofLp τ) ^ 2 := by
      have h1 : ∀ τ : Equiv.Perm (Fin n),
          ∑ i ∈ S.image τ, ∑ j ∈ S.image τ, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ)) =
          ∑ x ∈ S, ∑ y ∈ S, (v.ofLp τ - v.ofLp (Equiv.swap (τ x) (τ y) * τ)) := by
        intro τ
        rw [Finset.sum_image (fun a _ b _ h => τ.injective h)]
        apply Finset.sum_congr rfl; intro x _
        exact Finset.sum_image (fun a _ b _ h => τ.injective h)
      have hswap_xy : ∀ x y : Fin n,
          ∑ τ : Equiv.Perm (Fin n), v.ofLp τ * (v.ofLp τ - v.ofLp (Equiv.swap (τ x) (τ y) * τ)) =
          (1 / 2 : ℝ) * ∑ τ : Equiv.Perm (Fin n), (v.ofLp (Equiv.swap (τ x) (τ y) * τ) - v.ofLp τ) ^ 2 := by
        intro x y
        have heq_act : ∀ τ : Equiv.Perm (Fin n), Equiv.swap (τ x) (τ y) * τ = τ * Equiv.swap x y := by
          intro τ; ext u
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          by_cases h1 : u = x
          · subst h1; simp
          · by_cases h2 : u = y
            · subst h2; simp
            · have h3 : τ u ≠ τ x := fun h => h1 (τ.injective h)
              have h4 : τ u ≠ τ y := fun h => h2 (τ.injective h)
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
        simp_rw [heq_act]
        have hsq : ∑ τ : Equiv.Perm (Fin n), (v.ofLp (τ * Equiv.swap x y)) ^ 2 =
            ∑ τ : Equiv.Perm (Fin n), (v.ofLp τ) ^ 2 :=
          Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x y)) _ _ fun _ => rfl
        have hexp : ∑ τ : Equiv.Perm (Fin n), (v.ofLp (τ * Equiv.swap x y) - v.ofLp τ) ^ 2 =
            ∑ τ : Equiv.Perm (Fin n), (v.ofLp (τ * Equiv.swap x y)) ^ 2 -
              2 * ∑ τ : Equiv.Perm (Fin n), v.ofLp τ * v.ofLp (τ * Equiv.swap x y) +
              ∑ τ : Equiv.Perm (Fin n), (v.ofLp τ) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro τ _; ring
        have hsub : ∑ τ : Equiv.Perm (Fin n), v.ofLp τ * (v.ofLp τ - v.ofLp (τ * Equiv.swap x y)) =
            ∑ τ : Equiv.Perm (Fin n), (v.ofLp τ) ^ 2 -
              ∑ τ : Equiv.Perm (Fin n), v.ofLp τ * v.ofLp (τ * Equiv.swap x y) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro τ _; ring
        rw [hexp, hsq, hsub]; ring
      calc
        ∑ τ : Equiv.Perm (Fin n),
            v.ofLp τ * ∑ i ∈ S.image τ, ∑ j ∈ S.image τ, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ))
            = ∑ τ : Equiv.Perm (Fin n), ∑ x ∈ S, ∑ y ∈ S,
                v.ofLp τ * (v.ofLp τ - v.ofLp (Equiv.swap (τ x) (τ y) * τ)) := by
              apply Finset.sum_congr rfl; intro τ _
              rw [h1 τ, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
        _ = ∑ x ∈ S, ∑ y ∈ S, ∑ τ : Equiv.Perm (Fin n),
              v.ofLp τ * (v.ofLp τ - v.ofLp (Equiv.swap (τ x) (τ y) * τ)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro x _
              exact Finset.sum_comm
        _ = ∑ x ∈ S, ∑ y ∈ S, (1 / 2 : ℝ) * ∑ τ : Equiv.Perm (Fin n),
              (v.ofLp (Equiv.swap (τ x) (τ y) * τ) - v.ofLp τ) ^ 2 := by
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro y _
              exact hswap_xy x y
        _ = (1 / 2 : ℝ) * ∑ τ : Equiv.Perm (Fin n), ∑ x ∈ S, ∑ y ∈ S,
              (v.ofLp (Equiv.swap (τ x) (τ y) * τ) - v.ofLp τ) ^ 2 := by
              simp only [← Finset.mul_sum]
              congr 1
              symm
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro x _
              exact Finset.sum_comm
    rw [hrew]
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcalc : ∑ τ : Equiv.Perm (Fin n),
      v.ofLp τ * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ))) =
      (1 / 2 : ℝ) * (∑ τ : Equiv.Perm (Fin n),
        v.ofLp τ * ∑ i ∈ S.image τ, ∑ j ∈ S.image τ, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ))) +
      ((k * (n - k + 1) : ℕ) : ℝ) * ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum]
    simp_rw [hsplit_inner]
    have h1 : ∀ τ : Equiv.Perm (Fin n),
        v.ofLp τ * ((1 / 2 : ℝ) * ((∑ i ∈ S.image τ, ∑ j ∈ S.image τ, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ))) +
          2 * ((k * (n - k + 1) : ℕ) : ℝ) * v.ofLp τ)) =
        (1 / 2 : ℝ) * (v.ofLp τ * ∑ i ∈ S.image τ, ∑ j ∈ S.image τ, (v.ofLp τ - v.ofLp (Equiv.swap i j * τ))) +
        ((k * (n - k + 1) : ℕ) : ℝ) * (v.ofLp τ) ^ 2 := by
      intro τ; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcalc]
  linarith

theorem rk3_perm_case1 {n k : ℕ} (hk1 : 1 ≤ k) (_hk2 : 2 * k ≤ n) :
    ∀ v ∈ WPerm n k, ((k * (n - k + 1) : ℕ) : ℝ) * ‖v‖ ^ 2 ≤ inner ℝ v (KPermOp n v) := by
  have hk0 : k ≠ 0 := by omega
  unfold WPerm
  simp only [hk0, ite_false]
  let idx := {S : Finset (Fin n) // S.card = k}
  let U : idx → Submodule ℝ (ESpace (Equiv.Perm (Fin n))) := fun S =>
    depSubspace n S.1 ⊓ (depSubspace n S.1 ⊓ VPerm n (k - 1))ᗮ
  have hU_inv : ∀ S : idx, ∀ u ∈ U S, KPermOp n u ∈ U S := by
    intro S u hu
    refine ⟨depSubspace_KPerm_inv n S.1 u hu.1, ?_⟩
    intro x hx
    rw [← KPermOp_isSymmetric n x u]
    exact hu.2 (KPermOp n x) ⟨depSubspace_KPerm_inv n S.1 x hx.1, VPerm_KPerm_inv n (k - 1) x hx.2⟩
  have hU_lb : ∀ S : idx, ∀ u ∈ U S, ((k * (n - k + 1) : ℕ) : ℝ) * ‖u‖ ^ 2 ≤ inner ℝ u (KPermOp n u) := by
    intro S u hu
    apply rk3_perm_on_fiber S.2 hu.1
    intro x₀ hx₀ y hy
    have hy_in_S : y ∈ depSubspace n S.1 := fun τ₁ τ₂ h =>
      hy τ₁ τ₂ fun x hx => h x (Finset.mem_of_mem_erase hx)
    have hy_in_prev : y ∈ VPerm n (k - 1) := by
      apply Submodule.mem_iSup_of_mem (S.1.erase x₀)
      have hcard : (S.1.erase x₀).card ≤ k - 1 := by
        rw [Finset.card_erase_of_mem hx₀, S.2]
      exact Submodule.mem_iSup_of_mem hcard hy
    exact hu.2 y ⟨hy_in_S, hy_in_prev⟩
  have hspan : VPerm n k ≤ VPerm n (k - 1) ⊔ ⨆ S : idx, U S := by
    unfold VPerm
    rw [iSup_le_iff]; intro S
    rw [iSup_le_iff]; intro hScard
    by_cases hlt : S.card ≤ k - 1
    · exact le_trans (le_iSup₂_of_le S hlt le_rfl) le_sup_left
    · have heq : S.card = k := by omega
      intro u hu
      let M : Submodule ℝ (ESpace (Equiv.Perm (Fin n))) := depSubspace n S ⊓ VPerm n (k - 1)
      have hdec : u = M.starProjection u + (u - M.starProjection u) := by abel
      rw [hdec]
      apply Submodule.add_mem_sup
      · exact (Submodule.starProjection_apply_mem M u).2
      · apply Submodule.mem_iSup_of_mem ⟨S, heq⟩
        refine ⟨Submodule.sub_mem _ hu (Submodule.starProjection_apply_mem M u).1, ?_⟩
        exact Submodule.sub_starProjection_mem_orthogonal u
  exact spectral_projection_lower_bound (KPermOp_isSymmetric n)
    (VPerm_KPerm_inv n (k - 1)) (VPerm_KPerm_inv n k) U hU_inv hU_lb hspan

private noncomputable def fiberLift {m : ℕ} (i a : Fin (m + 1))
    (e1 : {x : Fin (m + 1) // x ≠ i} ≃ Fin m)
    (e2 : {y : Fin (m + 1) // y ≠ a} ≃ Fin m)
    (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun x := if h : x = i then a else (e2.symm (σ (e1 ⟨x, h⟩))).1
  invFun y := if h : y = a then i else (e1.symm (σ⁻¹ (e2 ⟨y, h⟩))).1
  left_inv x := by
    by_cases h : x = i
    · simp [h]
    · have hne : (e2.symm (σ (e1 ⟨x, h⟩))).1 ≠ a := (e2.symm _).2
      simp [h, hne]
  right_inv y := by
    by_cases h : y = a
    · simp [h]
    · have hne : (e1.symm (σ.symm (e2 ⟨y, h⟩))).1 ≠ i := (e1.symm _).2
      simp [h, hne]

private noncomputable def permFiberEquiv {m : ℕ} (i a : Fin (m + 1))
    (e1 : {x : Fin (m + 1) // x ≠ i} ≃ Fin m)
    (e2 : {y : Fin (m + 1) // y ≠ a} ≃ Fin m) :
    {τ : Equiv.Perm (Fin (m + 1)) // τ i = a} ≃ Equiv.Perm (Fin m) where
  toFun τ :=
    { toFun := fun u => e2 ⟨τ.1 (e1.symm u).1, fun h => (e1.symm u).2 (τ.1.injective (h.trans τ.2.symm))⟩
      invFun := fun v => e1 ⟨τ.1⁻¹ (e2.symm v).1, fun h => (e2.symm v).2 (by
        have := congr_arg τ.1 h; simpa [τ.2] using this)⟩
      left_inv := fun u => by simp
      right_inv := fun v => by simp }
  invFun σ := ⟨fiberLift i a e1 e2 σ, by simp [fiberLift]⟩
  left_inv := fun ⟨τ, hτ⟩ => by
    ext x
    by_cases hx : x = i
    · simp [fiberLift, hx, hτ]
    · simp [fiberLift, hx]
  right_inv := fun σ => by
    ext u
    have hne : (e1.symm u).1 ≠ i := (e1.symm u).2
    simp only [fiberLift, Equiv.coe_fn_mk, hne, dite_false, Subtype.coe_eta,
      Equiv.apply_symm_apply]

private lemma fiberLift_mul_swap {m : ℕ} (i a : Fin (m + 1))
    (e1 : {x : Fin (m + 1) // x ≠ i} ≃ Fin m)
    (e2 : {y : Fin (m + 1) // y ≠ a} ≃ Fin m)
    (σ : Equiv.Perm (Fin m)) (u v : Fin m) :
    fiberLift i a e1 e2 (σ * Equiv.swap u v) =
      fiberLift i a e1 e2 σ * Equiv.swap (e1.symm u).1 (e1.symm v).1 := by
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, fiberLift, Equiv.coe_fn_mk]
  by_cases hx : x = i
  · rw [hx]
    have hne1 : i ≠ (e1.symm u).1 := (e1.symm u).2.symm
    have hne2 : i ≠ (e1.symm v).1 := (e1.symm v).2.symm
    simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · have hsw_ne : Equiv.swap (e1.symm u).1 (e1.symm v).1 x ≠ i := by
      rw [Equiv.swap_apply_def]
      split_ifs
      · exact (e1.symm v).2
      · exact (e1.symm u).2
      · exact hx
    simp only [hx, hsw_ne, dite_false]
    congr 3
    apply e1.symm.injective
    simp only [Equiv.symm_apply_apply]
    apply Subtype.ext
    dsimp only
    by_cases h1 : x = (e1.symm u).1
    · have hu : e1 ⟨x, hx⟩ = u := by
        apply e1.symm.injective; simp only [Equiv.symm_apply_apply]; exact Subtype.ext h1
      rw [hu, Equiv.swap_apply_left, h1, Equiv.swap_apply_left]
    · by_cases h2 : x = (e1.symm v).1
      · have hv : e1 ⟨x, hx⟩ = v := by
          apply e1.symm.injective; simp only [Equiv.symm_apply_apply]; exact Subtype.ext h2
        rw [hv, Equiv.swap_apply_right, h2, Equiv.swap_apply_right]
      · have hu : e1 ⟨x, hx⟩ ≠ u := fun h => h1 (by have := congr_arg (fun z => (e1.symm z).1) h; simpa using this)
        have hv : e1 ⟨x, hx⟩ ≠ v := fun h => h2 (by have := congr_arg (fun z => (e1.symm z).1) h; simpa using this)
        rw [Equiv.swap_apply_of_ne_of_ne hu hv, Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp

theorem rk3_perm_exact : ∀ (n : ℕ) (_hn : 1 ≤ n) (k : ℕ) (v : ESpace (Equiv.Perm (Fin n))),
    v ∈ WPerm n k →
    (if 2 * k ≤ n then ((k * (n - k + 1) : ℕ) : ℝ)
     else if k ≤ n - 1 then ((n * (n - 1) : ℕ) : ℝ) / 4
     else 0) * ‖v‖ ^ 2 ≤ inner ℝ v (KPermOp n v) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro _ k v hv
    by_cases hk0 : k = 0
    · subst hk0
      simp only [mul_zero, Nat.zero_le, ite_true, zero_mul, Nat.cast_zero]
      rw [inner_KPermOp_eq_sum_hForm]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hForm_nonneg _ _ _ _
    by_cases hsmall : 2 * k ≤ m + 1
    · simp only [hsmall, ite_true]
      exact rk3_perm_case1 (n := m + 1) (k := k) (by omega) hsmall v hv
    by_cases hkm : k ≤ m
    · have hcond : ¬ 2 * k ≤ m + 1 := hsmall
      have hcond2 : k ≤ m + 1 - 1 := by omega
      simp only [hcond, hcond2, ite_false, ite_true]
      have hm2 : 2 ≤ m := by omega
      have hih_m : ∀ (u : ESpace (Equiv.Perm (Fin m))),
          u ∈ (VPerm m (k - 2))ᗮ →
          (((m * (m - 1) : ℕ) : ℝ) / 4) * ‖u‖ ^ 2 ≤ inner ℝ u (KPermOp m u) := by
        intro u hu
        have hdecomp : ∀ (r : ℕ), r ≤ m →
            VPerm m r ≤ VPerm m (k - 2) ⊔ ⨆ (j : ℕ) (_ : k - 1 ≤ j ∧ j ≤ r), WPerm m j := by
          intro r
          induction r with
          | zero =>
            intro _
            by_cases hk2 : k - 2 = 0
            · rw [← hk2]; exact le_sup_left
            · have hle : VPerm m 0 ≤ VPerm m (k - 2) := by
                unfold VPerm; rw [iSup_le_iff]; intro S; rw [iSup_le_iff]; intro hS
                exact le_iSup₂_of_le S (by omega) le_rfl
              exact le_trans hle le_sup_left
          | succ r' ihr =>
            intro hr'
            by_cases hle : r' + 1 ≤ k - 2
            · have hsub : VPerm m (r' + 1) ≤ VPerm m (k - 2) := by
                unfold VPerm; rw [iSup_le_iff]; intro S; rw [iSup_le_iff]; intro hS
                exact le_iSup₂_of_le S (by omega) le_rfl
              exact le_trans hsub le_sup_left
            · intro x hx
              have hdec : x = (VPerm m r').starProjection x + (x - (VPerm m r').starProjection x) := by
                abel
              rw [hdec]
              have h1 : (VPerm m r').starProjection x ∈
                  VPerm m (k - 2) ⊔ ⨆ j, ⨆ (_ : k - 1 ≤ j ∧ j ≤ r' + 1), WPerm m j := by
                have hm1 := ihr (by omega) (Submodule.starProjection_apply_mem (VPerm m r') x)
                have hmono : (⨆ j, ⨆ (_ : k - 1 ≤ j ∧ j ≤ r'), WPerm m j) ≤
                    ⨆ j, ⨆ (_ : k - 1 ≤ j ∧ j ≤ r' + 1), WPerm m j := by
                  rw [iSup_le_iff]; intro j; rw [iSup_le_iff]; intro hj
                  exact le_iSup₂_of_le j ⟨hj.1, by omega⟩ le_rfl
                exact (sup_le_sup_left hmono _) hm1
              have h2 : x - (VPerm m r').starProjection x ∈ WPerm m (r' + 1) := by
                unfold WPerm
                simp only [Nat.succ_ne_zero r', ite_false]
                refine ⟨Submodule.sub_mem _ hx ?_, Submodule.sub_starProjection_mem_orthogonal x⟩
                have hsub : VPerm m r' ≤ VPerm m (r' + 1) := by
                  unfold VPerm; rw [iSup_le_iff]; intro S; rw [iSup_le_iff]; intro hS
                  exact le_iSup₂_of_le S (by omega) le_rfl
                exact hsub (Submodule.starProjection_apply_mem (VPerm m r') x)
              have h2' : x - (VPerm m r').starProjection x ∈
                  VPerm m (k - 2) ⊔ ⨆ j, ⨆ (_ : k - 1 ≤ j ∧ j ≤ r' + 1), WPerm m j :=
                Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (r' + 1)
                  (Submodule.mem_iSup_of_mem ⟨by omega, le_rfl⟩ h2))
              exact Submodule.add_mem _ h1 h2'
        have htop_m : (⊤ : Submodule ℝ (ESpace (Equiv.Perm (Fin m)))) ≤
            VPerm m (k - 2) ⊔ ⨆ (j : ℕ) (_ : k - 1 ≤ j ∧ j ≤ m - 1), WPerm m j := by
          rw [← VPerm_top_of_pred (n := m) (by omega)]
          exact hdecomp (m - 1) (by omega)
        let idx := {j : ℕ // k - 1 ≤ j ∧ j ≤ m - 1}
        let U : idx → Submodule ℝ (ESpace (Equiv.Perm (Fin m))) := fun j => WPerm m j.1
        have hU_inv : ∀ j : idx, ∀ w ∈ U j, KPermOp m w ∈ U j := by
          intro j w hw
          dsimp [U, WPerm] at hw ⊢
          have hj0 : j.1 ≠ 0 := by have := j.2.1; omega
          simp only [hj0, ite_false] at hw ⊢
          refine ⟨VPerm_KPerm_inv m j.1 w hw.1, ?_⟩
          intro y hy
          rw [← KPermOp_isSymmetric m y w]
          exact hw.2 (KPermOp m y) (VPerm_KPerm_inv m (j.1 - 1) y hy)
        have hU_lb : ∀ j : idx, ∀ w ∈ U j,
            (((m * (m - 1) : ℕ) : ℝ) / 4) * ‖w‖ ^ 2 ≤ inner ℝ w (KPermOp m w) := by
          intro j w hw
          have hj_ge : k - 1 ≤ j.1 := j.2.1
          have hj_le : j.1 ≤ m - 1 := j.2.2
          have h1 := ih (by omega) j.1 w hw
          by_cases h2j : 2 * j.1 ≤ m
          · simp only [h2j, ite_true] at h1
            have hcmp : ((m * (m - 1) : ℕ) : ℝ) / 4 ≤ ((j.1 * (m - j.1 + 1) : ℕ) : ℝ) := by
              have h2j_ge : m - 1 ≤ 2 * j.1 := by omega
              have h2m_le : m ≤ 2 * (m - j.1 + 1) := by omega
              have hleN : m * (m - 1) ≤ 4 * (j.1 * (m - j.1 + 1)) := by nlinarith
              have hcast : ((m * (m - 1) : ℕ) : ℝ) ≤ 4 * ((j.1 * (m - j.1 + 1) : ℕ) : ℝ) := by
                exact_mod_cast hleN
              linarith
            exact le_trans (mul_le_mul_of_nonneg_right hcmp (sq_nonneg _)) h1
          · simp only [h2j, hj_le, ite_false, ite_true] at h1
            exact h1
        have hspan' : (⊤ : Submodule ℝ (ESpace (Equiv.Perm (Fin m)))) ≤
            VPerm m (k - 2) ⊔ ⨆ j : idx, U j := by
          refine le_trans htop_m (sup_le_sup_left ?_ _)
          rw [iSup_le_iff]; intro j; rw [iSup_le_iff]; intro hj
          exact le_iSup_of_le ⟨j, hj⟩ le_rfl
        exact spectral_projection_lower_bound (KPermOp_isSymmetric m)
          (VPerm_KPerm_inv m (k - 2)) (fun _ _ => Submodule.mem_top) U hU_inv hU_lb hspan'
          u ⟨Submodule.mem_top, hu⟩
      have hfiber_i : ∀ i : Fin (m + 1),
          (((m * (m - 1) : ℕ) : ℝ) / 4) * ‖v‖ ^ 2 ≤
            ∑ x ∈ (Finset.univ.erase i), ∑ y ∈ (Finset.univ.erase i),
              hForm (permRightAct (m + 1)) x y v.ofLp := by
        intro i
        let e1 : {x : Fin (m + 1) // x ≠ i} ≃ Fin m :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
        have h_each_a : ∀ a : Fin (m + 1),
            let e2 : {y : Fin (m + 1) // y ≠ a} ≃ Fin m :=
              Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
            let va : ESpace (Equiv.Perm (Fin m)) := toE fun σ => v.ofLp (fiberLift i a e1 e2 σ)
            (((m * (m - 1) : ℕ) : ℝ) / 4) * ‖va‖ ^ 2 ≤ inner ℝ va (KPermOp m va) := by
          intro a e2 va
          apply hih_m va
          have horth_g : ∀ (S' : Finset (Fin m)), S'.card ≤ k - 2 →
              ∀ g ∈ depSubspace m S', inner ℝ g va = 0 := by
            intro S' hS' g hg
            let G : ESpace (Equiv.Perm (Fin (m + 1))) := toE fun τ =>
              if h : τ i = a then g.ofLp (permFiberEquiv i a e1 e2 ⟨τ, h⟩) else 0
            have hG_mem : G ∈ VPerm (m + 1) (k - 1) := by
              let S_big : Finset (Fin (m + 1)) := insert i (S'.image fun u => (e1.symm u).1)
              have hS_big_card : S_big.card ≤ k - 1 := by
                calc
                  S_big.card ≤ (S'.image fun u => (e1.symm u).1).card + 1 := Finset.card_insert_le _ _
                  _ ≤ S'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
                  _ ≤ k - 1 := by omega
              apply Submodule.mem_iSup_of_mem S_big
              apply Submodule.mem_iSup_of_mem hS_big_card
              intro τ₁ τ₂ hS
              have hi_eq : τ₁ i = τ₂ i := hS i (Finset.mem_insert_self i _)
              simp only [G, toE, WithLp.ofLp_toLp]
              by_cases h1 : τ₁ i = a
              · have h2 : τ₂ i = a := hi_eq.symm.trans h1
                simp only [h1, h2, dite_true]
                apply hg
                intro u hu
                have hx_mem : (e1.symm u).1 ∈ S_big :=
                  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
                have hτu : τ₁ (e1.symm u).1 = τ₂ (e1.symm u).1 := hS _ hx_mem
                simp only [permFiberEquiv, Equiv.coe_fn_mk]
                congr 1
                exact Subtype.ext hτu
              · have h2 : τ₂ i ≠ a := fun h => h1 (hi_eq.trans h)
                simp [h1, h2]
            have hv_orth : inner ℝ G v = 0 := by
              unfold WPerm at hv
              simp only [hk0, ite_false] at hv
              exact hv.2 G hG_mem
            rw [inner_eq_sum] at hv_orth ⊢
            have hsum_eq : ∑ τ : Equiv.Perm (Fin (m + 1)), G.ofLp τ * v.ofLp τ =
                ∑ σ : Equiv.Perm (Fin m), g.ofLp σ * va.ofLp σ := by
              have hfilt : ∑ τ : Equiv.Perm (Fin (m + 1)), G.ofLp τ * v.ofLp τ =
                  ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (m + 1)) => τ i = a),
                    G.ofLp τ * v.ofLp τ := by
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro τ _
                dsimp [G, toE]
                split_ifs <;> simp
              rw [hfilt]
              refine Finset.sum_bij (fun τ hτ => permFiberEquiv i a e1 e2 ⟨τ, (Finset.mem_filter.mp hτ).2⟩)
                (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro τ₁ h₁ τ₂ h₂ h
                exact congr_arg Subtype.val ((permFiberEquiv i a e1 e2).injective h)
              · intro σ _
                exact ⟨fiberLift i a e1 e2 σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fiberLift]⟩,
                  (permFiberEquiv i a e1 e2).apply_symm_apply σ⟩
              · intro τ hτ
                have hτa : τ i = a := (Finset.mem_filter.mp hτ).2
                simp only [G, va, toE, WithLp.ofLp_toLp, hτa, dite_true]
                have hτeq : fiberLift i a e1 e2 (permFiberEquiv i a e1 e2 ⟨τ, hτa⟩) = τ :=
                  congr_arg Subtype.val ((permFiberEquiv i a e1 e2).symm_apply_apply ⟨τ, hτa⟩)
                rw [hτeq]
            rw [← hsum_eq, hv_orth]
          intro g hg
          have hle : VPerm m (k - 2) ≤ LinearMap.ker (innerSL ℝ va).toLinearMap := by
            unfold VPerm
            rw [iSup_le_iff]; intro S'; rw [iSup_le_iff]; intro hS' u hu
            rw [LinearMap.mem_ker]
            change inner ℝ va u = 0
            rw [real_inner_comm]
            exact horth_g S' hS' u hu
          have h0 : inner ℝ va g = 0 := hle hg
          rw [real_inner_comm]
          exact h0
        have hsum_a_norm :
            ∑ a : Fin (m + 1),
              (let e2 : {y : Fin (m + 1) // y ≠ a} ≃ Fin m :=
                Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
              ‖(toE fun σ : Equiv.Perm (Fin m) => v.ofLp (fiberLift i a e1 e2 σ))‖ ^ 2) =
            ‖v‖ ^ 2 := by
          rw [norm_sq_eq_sum]
          have hpart : ∑ τ : Equiv.Perm (Fin (m + 1)), (v.ofLp τ) ^ 2 =
              ∑ a : Fin (m + 1), ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (m + 1)) => τ i = a),
                (v.ofLp τ) ^ 2 :=
            (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := fun τ : Equiv.Perm (Fin (m + 1)) => τ i)
              (f := fun τ => (v.ofLp τ) ^ 2) (fun _ _ => Finset.mem_univ _)).symm
          rw [hpart]
          apply Finset.sum_congr rfl
          intro a _
          let e2 : {y : Fin (m + 1) // y ≠ a} ≃ Fin m :=
            Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
          rw [norm_sq_eq_sum]
          symm
          refine Finset.sum_bij (fun τ hτ => permFiberEquiv i a e1 e2 ⟨τ, (Finset.mem_filter.mp hτ).2⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro τ₁ h₁ τ₂ h₂ h
            exact congr_arg Subtype.val ((permFiberEquiv i a e1 e2).injective h)
          · intro σ _
            exact ⟨fiberLift i a e1 e2 σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fiberLift]⟩,
              (permFiberEquiv i a e1 e2).apply_symm_apply σ⟩
          · intro τ hτ
            simp only [toE, WithLp.ofLp_toLp]
            have hτeq : fiberLift i a e1 e2 (permFiberEquiv i a e1 e2 ⟨τ, (Finset.mem_filter.mp hτ).2⟩) = τ :=
              congr_arg Subtype.val ((permFiberEquiv i a e1 e2).symm_apply_apply ⟨τ, (Finset.mem_filter.mp hτ).2⟩)
            rw [hτeq]
        have hsum_a_K :
            ∑ a : Fin (m + 1),
              (let e2 : {y : Fin (m + 1) // y ≠ a} ≃ Fin m :=
                Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
               let va : ESpace (Equiv.Perm (Fin m)) := toE fun σ => v.ofLp (fiberLift i a e1 e2 σ)
               inner ℝ va (KPermOp m va)) =
            ∑ x ∈ Finset.univ.erase i, ∑ y ∈ Finset.univ.erase i,
              hForm (permRightAct (m + 1)) x y v.ofLp := by
          have hterm : ∀ a : Fin (m + 1),
              (let e2 : {y : Fin (m + 1) // y ≠ a} ≃ Fin m :=
                Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
               let va : ESpace (Equiv.Perm (Fin m)) := toE fun σ => v.ofLp (fiberLift i a e1 e2 σ)
               inner ℝ va (KPermOp m va)) =
              (1 / 4 : ℝ) * ∑ u : Fin m, ∑ w : Fin m,
                ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (m + 1)) => τ i = a),
                  (v.ofLp (τ * Equiv.swap (e1.symm u).1 (e1.symm w).1) - v.ofLp τ) ^ 2 := by
            intro a
            dsimp only
            let e2 : {y : Fin (m + 1) // y ≠ a} ≃ Fin m :=
              Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
            rw [inner_KPermOp_eq_sum_hForm, perm_K_left_eq_right]
            simp only [hForm, permRightAct, Equiv.swap_inv, ← Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl; intro u _
            apply Finset.sum_congr rfl; intro w _
            symm
            refine Finset.sum_bij (fun τ hτ => permFiberEquiv i a e1 e2 ⟨τ, (Finset.mem_filter.mp hτ).2⟩)
              (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro τ₁ h₁ τ₂ h₂ h
              exact congr_arg Subtype.val ((permFiberEquiv i a e1 e2).injective h)
            · intro σ _
              exact ⟨fiberLift i a e1 e2 σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fiberLift]⟩,
                (permFiberEquiv i a e1 e2).apply_symm_apply σ⟩
            · intro τ hτ
              simp only [toE, WithLp.ofLp_toLp, fiberLift_mul_swap]
              have hτeq := congr_arg Subtype.val
                ((permFiberEquiv i a e1 e2).symm_apply_apply ⟨τ, (Finset.mem_filter.mp hτ).2⟩)
              change fiberLift i a e1 e2 (permFiberEquiv i a e1 e2 ⟨τ, (Finset.mem_filter.mp hτ).2⟩) = τ at hτeq
              rw [hτeq]
          simp_rw [hterm, ← Finset.mul_sum]
          have hswap1 : ∑ a : Fin (m + 1), ∑ u : Fin m, ∑ w : Fin m,
              ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (m + 1)) => τ i = a),
                (v.ofLp (τ * Equiv.swap (e1.symm u).1 (e1.symm w).1) - v.ofLp τ) ^ 2 =
              ∑ u : Fin m, ∑ w : Fin m, ∑ τ : Equiv.Perm (Fin (m + 1)),
                (v.ofLp (τ * Equiv.swap (e1.symm u).1 (e1.symm w).1) - v.ofLp τ) ^ 2 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro w _
            exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := fun τ : Equiv.Perm (Fin (m + 1)) => τ i)
              (f := fun τ => (v.ofLp (τ * Equiv.swap (e1.symm u).1 (e1.symm w).1) - v.ofLp τ) ^ 2)
              (fun _ _ => Finset.mem_univ _)
          rw [hswap1]
          simp only [hForm, permRightAct, Equiv.swap_inv, ← Finset.mul_sum]
          congr 1
          symm
          refine Finset.sum_bij (fun x hx => e1 ⟨x, (Finset.mem_erase.mp hx).1⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro x₁ hx₁ x₂ hx₂ h
            exact congr_arg Subtype.val (e1.injective h)
          · intro u _
            exact ⟨(e1.symm u).1, Finset.mem_erase.mpr ⟨(e1.symm u).2, Finset.mem_univ _⟩,
              by simp⟩
          · intro x hx
            refine Finset.sum_bij (fun y hy => e1 ⟨y, (Finset.mem_erase.mp hy).1⟩)
              (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro y₁ hy₁ y₂ hy₂ h
              exact congr_arg Subtype.val (e1.injective h)
            · intro w _
              exact ⟨(e1.symm w).1, Finset.mem_erase.mpr ⟨(e1.symm w).2, Finset.mem_univ _⟩,
                by simp⟩
            · intro y hy
              simp
        have hsum_ineq := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h_each_a a
        dsimp only at hsum_ineq
        rw [← Finset.mul_sum, hsum_a_norm, hsum_a_K] at hsum_ineq
        exact hsum_ineq
      have hsum_all_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hfiber_i i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all_i
      have hrhs_count :
          ∑ i : Fin (m + 1), ∑ x ∈ Finset.univ.erase i, ∑ y ∈ Finset.univ.erase i,
            hForm (permRightAct (m + 1)) x y v.ofLp =
          ((m - 1 : ℕ) : ℝ) * inner ℝ v (KPermOp (m + 1) v) := by
        rw [inner_KPermOp_eq_sum_hForm, perm_K_left_eq_right]
        have hind : ∀ i : Fin (m + 1),
            ∑ x ∈ Finset.univ.erase i, ∑ y ∈ Finset.univ.erase i,
              hForm (permRightAct (m + 1)) x y v.ofLp =
            ∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
              if i ≠ x ∧ i ≠ y then hForm (permRightAct (m + 1)) x y v.ofLp else 0 := by
          intro i
          have h1 : Finset.univ.filter (fun x : Fin (m + 1) => x ≠ i) = Finset.univ.erase i := by
            ext x; simp
          calc
            ∑ x ∈ Finset.univ.erase i, ∑ y ∈ Finset.univ.erase i,
                hForm (permRightAct (m + 1)) x y v.ofLp
                = ∑ x ∈ Finset.univ.erase i, ∑ y : Fin (m + 1),
                    if y ≠ i then hForm (permRightAct (m + 1)) x y v.ofLp else 0 := by
                  apply Finset.sum_congr rfl; intro x _
                  rw [← Finset.sum_filter, h1]
            _ = ∑ x : Fin (m + 1), if x ≠ i then
                  (∑ y : Fin (m + 1), if y ≠ i then hForm (permRightAct (m + 1)) x y v.ofLp else 0)
                else 0 := by
                  rw [← Finset.sum_filter, h1]
            _ = ∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
                  if i ≠ x ∧ i ≠ y then hForm (permRightAct (m + 1)) x y v.ofLp else 0 := by
                  apply Finset.sum_congr rfl; intro x _
                  split_ifs with hxi
                  · apply Finset.sum_congr rfl; intro y _
                    by_cases hyi : y ≠ i
                    · simp [hyi, hxi.symm, hyi.symm]
                    · simp [hyi, show ¬ (i ≠ x ∧ i ≠ y) by intro h; exact hyi h.2.symm]
                  · symm; apply Finset.sum_eq_zero; intro y _
                    simp [show ¬ (i ≠ x ∧ i ≠ y) by intro h; exact hxi h.1.symm]
        simp_rw [hind]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        by_cases hxy : x = y
        · subst hxy
          rw [hForm_self, mul_zero]
          apply Finset.sum_eq_zero; intro i _
          split_ifs <;> rfl
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : (Finset.univ.filter fun i : Fin (m + 1) => i ≠ x ∧ i ≠ y).card = m - 1 := by
            have heq : Finset.univ.filter (fun i : Fin (m + 1) => i ≠ x ∧ i ≠ y) =
                (Finset.univ.erase x).erase y := by
              ext i; simp [and_comm]
            rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩),
                Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
            omega
          exact_mod_cast hcard
      rw [hrhs_count] at hsum_all_i
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hcast_eq : ((m + 1 : ℕ) : ℝ) * (((m * (m - 1) : ℕ) : ℝ) / 4 * ‖v‖ ^ 2) =
          ((m - 1 : ℕ) : ℝ) * ((((m + 1) * (m + 1 - 1) : ℕ) : ℝ) / 4 * ‖v‖ ^ 2) := by
        have h1 : (m * (m - 1) : ℕ) = m * (m - 1) := rfl
        have h2 : ((m + 1) * (m + 1 - 1) : ℕ) = (m + 1) * m := by simp
        rw [h2]
        push_cast
        ring
      rw [hcast_eq] at hsum_all_i
      exact le_of_mul_le_mul_left hsum_all_i hm1_pos
    · have hcond3 : ¬ k ≤ m + 1 - 1 := by omega
      simp only [hsmall, hcond3, ite_false, zero_mul]
      rw [inner_KPermOp_eq_sum_hForm]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hForm_nonneg _ _ _ _

theorem rk3_perm_linear {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (v : ESpace (Equiv.Perm (Fin n)))
    (hv : v ∈ WPerm n k) :
    ((k * n : ℕ) : ℝ) / 4 * ‖v‖ ^ 2 ≤ inner ℝ v (KPermOp n v) := by
  by_cases hkn : k ≤ n - 1
  · have h := rk3_perm_exact n hn k v hv
    by_cases h2k : 2 * k ≤ n
    · simp only [h2k, ite_true] at h
      have hcmp : ((k * n : ℕ) : ℝ) / 4 ≤ ((k * (n - k + 1) : ℕ) : ℝ) := by
        have hleN : k * n ≤ 4 * (k * (n - k + 1)) := by
          have : n ≤ 4 * (n - k + 1) := by omega
          nlinarith
        have hcast : ((k * n : ℕ) : ℝ) ≤ 4 * ((k * (n - k + 1) : ℕ) : ℝ) := by exact_mod_cast hleN
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hcmp (sq_nonneg _)) h
    · simp only [h2k, hkn, ite_false, ite_true] at h
      have hcmp : ((k * n : ℕ) : ℝ) / 4 ≤ ((n * (n - 1) : ℕ) : ℝ) / 4 := by
        have hleN : k * n ≤ n * (n - 1) := by nlinarith
        have hcast : ((k * n : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hleN
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hcmp (sq_nonneg _)) h
  · have hv0 : v = 0 := by
      have hk0 : k ≠ 0 := by omega
      have htop : VPerm n (k - 1) = ⊤ := by
        have hle : VPerm n (n - 1) ≤ VPerm n (k - 1) := by
          unfold VPerm; rw [iSup_le_iff]; intro S; rw [iSup_le_iff]; intro hS
          exact le_iSup₂_of_le S (by omega) le_rfl
        rw [eq_top_iff, ← VPerm_top_of_pred hn]
        exact hle
      unfold WPerm at hv
      simp only [hk0, ite_false, htop] at hv
      exact inner_self_eq_zero.mp (hv.2 v Submodule.mem_top)
    rw [hv0]; simp

end Rk3Perm

end FerroPermCmp
