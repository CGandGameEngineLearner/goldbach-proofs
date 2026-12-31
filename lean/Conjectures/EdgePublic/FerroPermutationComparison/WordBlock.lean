import Conjectures.EdgePublic.FerroPermutationComparison.Rk3Perm

namespace FerroPermCmp

open Finset BigOperators

section WordBasics

abbrev Word (X : Type*) (N : ℕ) := X → Fin N

def wordAction (X : Type*) (N : ℕ) : PermAction X (Word X N) where
  act σ w x := w (σ⁻¹ x)
  act_one w := funext fun x => by simp
  act_mul σ₁ σ₂ w := funext fun x => by simp [mul_inv_rev]

def colorCount {X : Type*} [Fintype X] {N : ℕ} (w : Word X N) (a : Fin N) : ℕ :=
  (Finset.univ.filter fun x : X => w x = a).card

lemma colorCount_comp_perm {X : Type*} [Fintype X] {N : ℕ}
    (w : Word X N) (σ : Equiv.Perm X) (a : Fin N) :
    colorCount (w ∘ ⇑σ) a = colorCount w a := by
  unfold colorCount
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact σ.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨σ⁻¹ y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    simp [hy]

lemma sum_colorCount {X : Type*} [Fintype X] {N : ℕ} (w : Word X N) :
    ∑ a : Fin N, colorCount w a = Fintype.card X := by
  unfold colorCount
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset X))
    (t := (Finset.univ : Finset (Fin N))) (f := w) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

def WeightSpace (X : Type*) [Fintype X] (N : ℕ) (nu : Fin N → ℕ) :
    Submodule ℝ (ESpace (Word X N)) :=
  { carrier := {v | ∀ w : Word X N, colorCount w ≠ nu → v.ofLp w = 0}, add_mem' := fun hu hv w hw => by
      simp only [WithLp.ofLp_add, Pi.add_apply, hu w hw, hv w hw, add_zero],
    zero_mem' := fun _ _ => by simp,
    smul_mem' := fun c v hv w hw => by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hv w hw, mul_zero] }

noncomputable def actOp (X : Type*) (N : ℕ) (σ : Equiv.Perm X) :
    ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N) where
  toFun v := toE fun w => v.ofLp (w ∘ ⇑σ)
  map_add' u v := by ext w; simp [toE]
  map_smul' c v := by ext w; simp [toE]

lemma actOp_apply {X : Type*} {N : ℕ} (σ : Equiv.Perm X) (v : ESpace (Word X N)) (w : Word X N) :
    (actOp X N σ v).ofLp w = v.ofLp (w ∘ ⇑σ) := by
  simp [actOp, toE]

lemma actOp_mul {X : Type*} {N : ℕ} (σ₁ σ₂ : Equiv.Perm X) (v : ESpace (Word X N)) :
    actOp X N (σ₁ * σ₂) v = actOp X N σ₁ (actOp X N σ₂ v) := by
  ext w
  simp [actOp_apply, Function.comp_def]

lemma actOp_one {X : Type*} {N : ℕ} (v : ESpace (Word X N)) :
    actOp X N 1 v = v := by
  ext w
  simp [actOp_apply, Function.comp_def]

lemma actOp_adjoint {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (σ : Equiv.Perm X)
    (u v : ESpace (Word X N)) :
    inner ℝ u (actOp X N σ v) = inner ℝ (actOp X N σ⁻¹ u) v := by
  rw [inner_eq_sum, inner_eq_sum]
  simp only [actOp_apply]
  let e : Word X N ≃ Word X N :=
    { toFun := fun w => w ∘ ⇑σ
      invFun := fun w => w ∘ ⇑σ⁻¹
      left_inv := fun w => funext fun x => by simp [Function.comp_apply]
      right_inv := fun w => funext fun x => by simp [Function.comp_apply] }
  refine Fintype.sum_equiv e _ _ fun w => ?_
  have hw : (w ∘ ⇑σ) ∘ ⇑σ⁻¹ = w := funext fun x => by simp [Function.comp_apply]
  change u.ofLp w * v.ofLp (w ∘ ⇑σ) = u.ofLp ((w ∘ ⇑σ) ∘ ⇑σ⁻¹) * v.ofLp (w ∘ ⇑σ)
  rw [hw]

lemma actOp_preserves_WeightSpace {X : Type*} [Fintype X] {N : ℕ} (nu : Fin N → ℕ)
    (σ : Equiv.Perm X) (v : ESpace (Word X N)) (hv : v ∈ WeightSpace X N nu) :
    actOp X N σ v ∈ WeightSpace X N nu := by
  intro w hw
  rw [actOp_apply]
  apply hv
  intro h
  apply hw
  ext a
  have := congr_fun h a
  rw [colorCount_comp_perm] at this
  exact this

noncomputable def T_op (X : Type*) [Fintype X] [DecidableEq X] (N : ℕ) (a b : Fin N) :
    ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N) where
  toFun v := toE fun w => ∑ x : X, if w x = a then v.ofLp (Function.update w x b) else 0
  map_add' u v := by
    ext w
    simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    split_ifs <;> ring
  map_smul' c v := by
    ext w
    simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    split_ifs <;> ring

lemma T_op_apply {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (a b : Fin N)
    (v : ESpace (Word X N)) (w : Word X N) :
    (T_op X N a b v).ofLp w = ∑ x : X, if w x = a then v.ofLp (Function.update w x b) else 0 := by
  simp [T_op, toE]

lemma T_op_adjoint {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (a b : Fin N)
    (u v : ESpace (Word X N)) :
    inner ℝ u (T_op X N a b v) = inner ℝ (T_op X N b a u) v := by
  rw [inner_eq_sum, inner_eq_sum]
  simp only [T_op_apply]
  have hL : ∑ w : Word X N, u.ofLp w * ∑ x : X, (if w x = a then v.ofLp (Function.update w x b) else 0) =
      ∑ x : X, ∑ w : Word X N, if w x = a then u.ofLp w * v.ofLp (Function.update w x b) else 0 := by
    have h1 : ∀ w : Word X N,
        u.ofLp w * ∑ x : X, (if w x = a then v.ofLp (Function.update w x b) else 0) =
        ∑ x : X, if w x = a then u.ofLp w * v.ofLp (Function.update w x b) else 0 := by
      intro w; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      split_ifs <;> ring
    simp_rw [h1]
    exact Finset.sum_comm
  have hR : ∑ w : Word X N, (∑ x : X, if w x = b then u.ofLp (Function.update w x a) else 0) * v.ofLp w =
      ∑ x : X, ∑ w : Word X N, if w x = b then u.ofLp (Function.update w x a) * v.ofLp w else 0 := by
    have h1 : ∀ w : Word X N,
        (∑ x : X, if w x = b then u.ofLp (Function.update w x a) else 0) * v.ofLp w =
        ∑ x : X, if w x = b then u.ofLp (Function.update w x a) * v.ofLp w else 0 := by
      intro w; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      split_ifs <;> ring
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hL, hR]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun w _ => Function.update w x b) ?_ ?_ ?_ ?_
  · intro w _
    simp
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 : w₁ x = a := (Finset.mem_filter.mp hw₁).2
    have h2 : w₂ x = a := (Finset.mem_filter.mp hw₂).2
    funext y
    by_cases hy : y = x
    · rw [hy, h1, h2]
    · have := congr_fun heq y
      simpa [Function.update, hy] using this
  · intro w' hw'
    have hwb : w' x = b := (Finset.mem_filter.mp hw').2
    refine ⟨Function.update w' x a, by simp, ?_⟩
    funext y
    by_cases hy : y = x
    · simp [hy, hwb]
    · simp [Function.update, hy]
  · intro w hw
    have hwa : w x = a := (Finset.mem_filter.mp hw).2
    have hback : Function.update (Function.update w x b) x a = w := by
      funext y
      by_cases hy : y = x
      · simp [hy, hwa]
      · simp [Function.update, hy]
    rw [hback]

lemma T_op_comm_actOp {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}
    (a b : Fin N) (σ : Equiv.Perm X) (v : ESpace (Word X N)) :
    T_op X N a b (actOp X N σ v) = actOp X N σ (T_op X N a b v) := by
  ext w
  rw [T_op_apply, actOp_apply, T_op_apply]
  symm
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  simp only [actOp_apply, Function.comp_apply]
  by_cases h : w (σ x) = a
  · simp only [h, ite_true]
    apply congr_arg v.ofLp
    funext y
    by_cases hy : y = x
    · subst hy; simp
    · have hne : σ y ≠ σ x := fun he => hy (σ.injective he)
      simp [Function.update_of_ne hy, Function.update_of_ne hne]
  · simp [h]

def IsTopVec (X : Type*) [Fintype X] [DecidableEq X] (N : ℕ)
    (v : ESpace (Word X N)) (nu : Fin N → ℕ) : Prop :=
  v ∈ WeightSpace X N nu ∧ ∀ a b : Fin N, a < b → T_op X N a b v = 0

lemma IsTopVec_actOp {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}
    {v : ESpace (Word X N)} {nu : Fin N → ℕ} (hv : IsTopVec X N v nu) (σ : Equiv.Perm X) :
    IsTopVec X N (actOp X N σ v) nu := by
  refine ⟨actOp_preserves_WeightSpace nu σ v hv.1, fun a b hab => ?_⟩
  rw [T_op_comm_actOp, hv.2 a b hab, map_zero]

lemma starProjection_eq_zero_of_mem_orthogonal {α : Type*} [Fintype α]
    (M : Submodule ℝ (ESpace α)) {v : ESpace α} (hv : v ∈ Mᗮ) :
    M.starProjection v = 0 := by
  have hmem : M.starProjection v ∈ M := Submodule.starProjection_apply_mem M v
  have hsub : v - M.starProjection v ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have horth : M.starProjection v ∈ Mᗮ := by
    have heq : M.starProjection v = v - (v - M.starProjection v) := by abel
    rw [heq]; exact Submodule.sub_mem _ hv hsub
  exact inner_self_eq_zero.mp (horth _ hmem)

lemma starProjection_isSymmetric {α : Type*} [Fintype α] (M : Submodule ℝ (ESpace α))
    (u v : ESpace α) : inner ℝ u (M.starProjection v) = inner ℝ (M.starProjection u) v := by
  have hu : u = M.starProjection u + (u - M.starProjection u) := by abel
  have hv : v = M.starProjection v + (v - M.starProjection v) := by abel
  have h1 : inner ℝ (u - M.starProjection u) (M.starProjection v) = 0 := by
    rw [real_inner_comm]
    exact Submodule.sub_starProjection_mem_orthogonal u _ (Submodule.starProjection_apply_mem M v)
  have h2 : inner ℝ (M.starProjection u) (v - M.starProjection v) = 0 :=
    Submodule.sub_starProjection_mem_orthogonal v _ (Submodule.starProjection_apply_mem M u)
  calc
    inner ℝ u (M.starProjection v)
        = inner ℝ (M.starProjection u) (M.starProjection v) +
          inner ℝ (u - M.starProjection u) (M.starProjection v) := by
          conv_lhs => rw [hu]
          rw [inner_add_left]
    _ = inner ℝ (M.starProjection u) (M.starProjection v) := by rw [h1, add_zero]
    _ = inner ℝ (M.starProjection u) (M.starProjection v) +
        inner ℝ (M.starProjection u) (v - M.starProjection v) := by rw [h2, add_zero]
    _ = inner ℝ (M.starProjection u) v := by conv_rhs => rw [hv]; rw [inner_add_right]

lemma starProjection_comm_of_invariant {α : Type*} [Fintype α]
    (M : Submodule ℝ (ESpace α)) (L L_adj : ESpace α →ₗ[ℝ] ESpace α)
    (hadj : ∀ u v, inner ℝ u (L v) = inner ℝ (L_adj u) v)
    (hL : ∀ u ∈ M, L u ∈ M) (hL_adj : ∀ u ∈ M, L_adj u ∈ M) (v : ESpace α) :
    L (M.starProjection v) = M.starProjection (L v) := by
  let p := M.starProjection v
  let q := v - p
  have hp : p ∈ M := Submodule.starProjection_apply_mem M v
  have hq : q ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hv : v = p + q := by simp [q]
  have hLp : L p ∈ M := hL p hp
  have hLq : L q ∈ Mᗮ := by
    intro x hx
    rw [hadj x q]
    exact hq (L_adj x) (hL_adj x hx)
  have hproj_p : M.starProjection (L p) = L p := Submodule.starProjection_eq_self_iff.mpr hLp
  have hproj_q : M.starProjection (L q) = 0 := starProjection_eq_zero_of_mem_orthogonal M hLq
  calc
    L p = M.starProjection (L p) + M.starProjection (L q) := by rw [hproj_p, hproj_q, add_zero]
    _ = M.starProjection (L p + L q) := by rw [map_add]
    _ = M.starProjection (L v) := by rw [← map_add, ← hv]

end WordBasics

section Rk3Word

noncomputable def KWordOp (n N : ℕ) :
    ESpace (Word (Fin n) N) →ₗ[ℝ] ESpace (Word (Fin n) N) where
  toFun v := toE fun w =>
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (v.ofLp w - v.ofLp (w ∘ ⇑(Equiv.swap i j)))
  map_add' u v := by
    ext w
    simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply, ← mul_add,
      ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  map_smul' c v := by
    ext w
    simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [← mul_assoc, mul_comm c (1 / 2 : ℝ), mul_assoc]
    congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

lemma inner_KWordOp_eq_sum_hForm (n N : ℕ) (v : ESpace (Word (Fin n) N)) :
    inner ℝ v (KWordOp n N v) =
      ∑ i : Fin n, ∑ j : Fin n, hForm (wordAction (Fin n) N) i j v.ofLp := by
  rw [inner_eq_sum]
  simp only [KWordOp, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp, hForm_eq_half_sub,
    wordAction, Equiv.swap_inv, ← Finset.mul_sum]
  have hL : ∑ w : Word (Fin n) N,
      v.ofLp w * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (v.ofLp w - v.ofLp (w ∘ ⇑(Equiv.swap i j)))) =
      (1 / 2 : ℝ) * ∑ w : Word (Fin n) N, ∑ i : Fin n, ∑ j : Fin n,
        v.ofLp w * (v.ofLp w - v.ofLp (w ∘ ⇑(Equiv.swap i j))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [← mul_assoc, mul_comm (v.ofLp w), mul_assoc, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  rw [hL]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  exact Finset.sum_comm

def wordDepSubspace (n N : ℕ) (S : Finset (Fin n)) : Submodule ℝ (ESpace (Word (Fin n) N)) :=
  { carrier := {v | ∀ σ : Equiv.Perm (Fin n), (∀ i ∈ S, σ i = i) → ∀ w, v.ofLp (w ∘ ⇑σ) = v.ofLp w}, add_mem' := fun hu hv σ hS w => by
      simp only [WithLp.ofLp_add, Pi.add_apply, hu σ hS w, hv σ hS w],
    zero_mem' := fun _ _ _ => by simp,
    smul_mem' := fun c v hv σ hS w => by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hv σ hS w] }

def VWord (n N k : ℕ) : Submodule ℝ (ESpace (Word (Fin n) N)) :=
  ⨆ (S : Finset (Fin n)) (_ : S.card ≤ k), wordDepSubspace n N S

noncomputable def WWord (n N k : ℕ) : Submodule ℝ (ESpace (Word (Fin n) N)) :=
  if k = 0 then VWord n N 0 else VWord n N k ⊓ (VWord n N (k - 1))ᗮ

theorem rk3_word_linear {n N : ℕ} (hn : 1 ≤ n) (k : ℕ) (v : ESpace (Word (Fin n) N))
    (hv : v ∈ WWord n N k) :
    ((k * n : ℕ) : ℝ) / 4 * ‖v‖ ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, hForm (wordAction (Fin n) N) i j v.ofLp := by
  let Φ : Word (Fin n) N → ESpace (Word (Fin n) N) →ₗ[ℝ] ESpace (Equiv.Perm (Fin n)) :=
    fun w₀ =>
      { toFun := fun u => toE fun τ => u.ofLp (w₀ ∘ ⇑τ)
        map_add' := fun u₁ u₂ => by ext τ; simp [toE]
        map_smul' := fun c u => by ext τ; simp [toE] }
  have hΦ_dep : ∀ (w₀ : Word (Fin n) N) (S : Finset (Fin n)) (u : ESpace (Word (Fin n) N)),
      u ∈ wordDepSubspace n N S → Φ w₀ u ∈ depSubspace n S := by
    intro w₀ S u hu τ₁ τ₂ hS
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp]
    let σ : Equiv.Perm (Fin n) := τ₁⁻¹ * τ₂
    have hσS : ∀ i ∈ S, σ i = i := by
      intro i hi
      change τ₁⁻¹ (τ₂ i) = i
      rw [← hS i hi]
      simp
    have hcomp : w₀ ∘ ⇑τ₂ = (w₀ ∘ ⇑τ₁) ∘ ⇑σ := by
      funext i; simp [σ, Function.comp_apply]
    rw [hcomp]
    exact (hu σ hσS (w₀ ∘ ⇑τ₁)).symm
  have hΦ_V : ∀ (w₀ : Word (Fin n) N) (r : ℕ) (u : ESpace (Word (Fin n) N)),
      u ∈ VWord n N r → Φ w₀ u ∈ VPerm n r := by
    intro w₀ r u hu
    have hle : VWord n N r ≤ Submodule.comap (Φ w₀) (VPerm n r) := by
      unfold VWord
      rw [iSup_le_iff]; intro S; rw [iSup_le_iff]; intro hS x hx
      exact Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS (hΦ_dep w₀ S x hx))
    exact hle hu
  have hΦ_W : ∀ (w₀ : Word (Fin n) N), Φ w₀ v ∈ WPerm n k := by
    intro w₀
    by_cases hk0 : k = 0
    · subst hk0
      unfold WPerm
      unfold WWord at hv
      simp only [ite_true] at hv ⊢
      exact hΦ_V w₀ 0 v hv
    · unfold WPerm
      unfold WWord at hv
      simp only [hk0, ite_false] at hv ⊢
      refine ⟨hΦ_V w₀ k v hv.1, ?_⟩
      have horth_dep : ∀ (S : Finset (Fin n)), S.card ≤ k - 1 →
          ∀ g ∈ depSubspace n S, inner ℝ g (Φ w₀ v) = 0 := by
        intro S hS g hg
        let G : ESpace (Word (Fin n) N) := toE fun w =>
          ∑ τ : Equiv.Perm (Fin n), if w₀ ∘ ⇑τ = w then g.ofLp τ else 0
        have hG_mem : G ∈ wordDepSubspace n N S := by
          intro σ hσS w
          simp only [G, toE, WithLp.ofLp_toLp]
          symm
          refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
          have hiff : w₀ ∘ ⇑τ = w ↔ w₀ ∘ ⇑(τ * σ) = w ∘ ⇑σ := by
            constructor
            · intro h; funext i; simp [← h, Function.comp_apply]
            · intro h; funext i
              have := congr_fun h (σ⁻¹ i)
              simpa [Function.comp_apply] using this
          have hg_eq : g.ofLp τ = g.ofLp (τ * σ) := by
            apply hg
            intro i hi
            simp [hσS i hi]
          by_cases he : w₀ ∘ ⇑τ = w
          · have he2 : w₀ ∘ ⇑(τ * σ) = w ∘ ⇑σ := hiff.mp he
            simp only [he, ite_true, hg_eq]
            change g.ofLp (τ * σ) = if w₀ ∘ ⇑(τ * σ) = w ∘ ⇑σ then g.ofLp (τ * σ) else 0
            simp only [he2, ite_true]
          · have he2 : ¬ (w₀ ∘ ⇑(τ * σ) = w ∘ ⇑σ) := fun h => he (hiff.mpr h)
            simp only [he, ite_false]
            change (0 : ℝ) = if w₀ ∘ ⇑(τ * σ) = w ∘ ⇑σ then g.ofLp (τ * σ) else 0
            simp only [he2, ite_false]
        have hG_in_V : G ∈ VWord n N (k - 1) :=
          Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS hG_mem)
        have hGv0 : inner ℝ G v = 0 := hv.2 G hG_in_V
        have hinner_eq : inner ℝ G v = inner ℝ g (Φ w₀ v) := by
          rw [inner_eq_sum, inner_eq_sum]
          simp only [G, Φ, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp]
          have h1 : ∀ w : Word (Fin n) N,
              (∑ τ : Equiv.Perm (Fin n), if w₀ ∘ ⇑τ = w then g.ofLp τ else 0) * v.ofLp w =
              ∑ τ : Equiv.Perm (Fin n), if w₀ ∘ ⇑τ = w then g.ofLp τ * v.ofLp w else 0 := by
            intro w; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro τ _
            split_ifs <;> ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro τ _
          rw [Finset.sum_ite_eq Finset.univ (w₀ ∘ ⇑τ)]
          simp
        rw [← hinner_eq, hGv0]
      intro g hg
      have hle : VPerm n (k - 1) ≤ LinearMap.ker (innerSL ℝ (Φ w₀ v)).toLinearMap := by
        unfold VPerm
        rw [iSup_le_iff]; intro S; rw [iSup_le_iff]; intro hS u hu
        rw [LinearMap.mem_ker]
        change inner ℝ (Φ w₀ v) u = 0
        rw [real_inner_comm]
        exact horth_dep S hS u hu
      have h0 : inner ℝ (Φ w₀ v) g = 0 := hle hg
      rw [real_inner_comm]
      exact h0
  have hsum_ineq :
      ∑ w₀ : Word (Fin n) N, ((k * n : ℕ) : ℝ) / 4 * ‖Φ w₀ v‖ ^ 2 ≤
      ∑ w₀ : Word (Fin n) N, inner ℝ (Φ w₀ v) (KPermOp n (Φ w₀ v)) :=
    Finset.sum_le_sum fun w₀ _ => rk3_perm_linear hn k (Φ w₀ v) (hΦ_W w₀)
  have hL_sum :
      ∑ w₀ : Word (Fin n) N, ‖Φ w₀ v‖ ^ 2 =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ‖v‖ ^ 2 := by
    simp_rw [norm_sq_eq_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ τ : Equiv.Perm (Fin n),
        ∑ w₀ : Word (Fin n) N, ((Φ w₀ v).ofLp τ) ^ 2 = ∑ w : Word (Fin n) N, (v.ofLp w) ^ 2 := by
      intro τ
      let e : Word (Fin n) N ≃ Word (Fin n) N :=
        { toFun := fun w => w ∘ ⇑τ
          invFun := fun w => w ∘ ⇑τ⁻¹
          left_inv := fun w => funext fun i => by simp [Function.comp_apply]
          right_inv := fun w => funext fun i => by simp [Function.comp_apply] }
      refine Fintype.sum_equiv e _ _ fun w₀ => ?_
      simp [Φ, toE, e]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hR_sum :
      ∑ w₀ : Word (Fin n) N, inner ℝ (Φ w₀ v) (KPermOp n (Φ w₀ v)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          ∑ i : Fin n, ∑ j : Fin n, hForm (wordAction (Fin n) N) i j v.ofLp := by
    have hterm : ∀ w₀ : Word (Fin n) N,
        inner ℝ (Φ w₀ v) (KPermOp n (Φ w₀ v)) =
        (1 / 4 : ℝ) * ∑ τ : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n,
          (v.ofLp ((w₀ ∘ ⇑τ) ∘ ⇑(Equiv.swap i j)) - v.ofLp (w₀ ∘ ⇑τ)) ^ 2 := by
      intro w₀
      rw [inner_KPermOp_eq_sum_hForm, perm_K_left_eq_right]
      simp only [hForm, permRightAct, Equiv.swap_inv, ← Finset.mul_sum]
      congr 1
      have hswap3 : ∀ g : Fin n → Fin n → Equiv.Perm (Fin n) → ℝ,
          ∑ i : Fin n, ∑ j : Fin n, ∑ τ : Equiv.Perm (Fin n), g i j τ =
          ∑ τ : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n, g i j τ := by
        intro g
        calc
          ∑ i, ∑ j, ∑ τ, g i j τ = ∑ i, ∑ τ, ∑ j, g i j τ :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ τ, ∑ i, ∑ j, g i j τ := Finset.sum_comm
      rw [hswap3]
      apply Finset.sum_congr rfl; intro τ _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      simp [Φ, toE, Function.comp_def]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ τ : Equiv.Perm (Fin n),
        ∑ w₀ : Word (Fin n) N, ∑ i : Fin n, ∑ j : Fin n,
          (v.ofLp ((w₀ ∘ ⇑τ) ∘ ⇑(Equiv.swap i j)) - v.ofLp (w₀ ∘ ⇑τ)) ^ 2 =
        ∑ w : Word (Fin n) N, ∑ i : Fin n, ∑ j : Fin n,
          (v.ofLp (w ∘ ⇑(Equiv.swap i j)) - v.ofLp w) ^ 2 := by
      intro τ
      let e : Word (Fin n) N ≃ Word (Fin n) N :=
        { toFun := fun w => w ∘ ⇑τ
          invFun := fun w => w ∘ ⇑τ⁻¹
          left_inv := fun w => funext fun i => by simp [Function.comp_apply]
          right_inv := fun w => funext fun i => by simp [Function.comp_apply] }
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [hForm, wordAction, Equiv.swap_inv, ← Finset.mul_sum]
    have hswap3 : ∑ w : Word (Fin n) N, ∑ i : Fin n, ∑ j : Fin n,
        (v.ofLp (w ∘ ⇑(Equiv.swap i j)) - v.ofLp w) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ w : Word (Fin n) N,
          (v.ofLp (w ∘ ⇑(Equiv.swap i j)) - v.ofLp w) ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      exact Finset.sum_comm
    rw [hswap3]
    have hcomp_eq : ∀ i j : Fin n, ∀ w : Word (Fin n) N,
        (fun x => w (Equiv.swap i j x)) = w ∘ ⇑(Equiv.swap i j) := fun _ _ _ => rfl
    simp_rw [hcomp_eq]
    ring
  rw [← Finset.mul_sum, hL_sum, hR_sum] at hsum_ineq
  have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
  have hmul : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (((k * n : ℕ) : ℝ) / 4 * ‖v‖ ^ 2) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, hForm (wordAction (Fin n) N) i j v.ofLp := by
    linarith
  exact le_of_mul_le_mul_left hmul hpos

end Rk3Word

section BlockDecomp

noncomputable def embPerm {X : Type*} [DecidableEq X] {n : ℕ}
    (B : Fin n ↪ X) (σ : Equiv.Perm (Fin n)) : Equiv.Perm X where
  toFun x := if h : ∃ i : Fin n, B i = x then B (σ (Classical.choose h)) else x
  invFun x := if h : ∃ i : Fin n, B i = x then B (σ⁻¹ (Classical.choose h)) else x
  left_inv x := by
    by_cases h : ∃ i : Fin n, B i = x
    · simp only [h, dite_true]
      have h2 : ∃ i : Fin n, B i = B (σ (Classical.choose h)) := ⟨σ (Classical.choose h), rfl⟩
      simp only [h2, dite_true]
      have hc : Classical.choose h2 = σ (Classical.choose h) := B.injective (Classical.choose_spec h2)
      rw [hc]
      have hinv : σ⁻¹ (σ (Classical.choose h)) = Classical.choose h := by simp
      rw [hinv]
      exact Classical.choose_spec h
    · simp [h]
  right_inv x := by
    by_cases h : ∃ i : Fin n, B i = x
    · simp only [h, dite_true]
      have h2 : ∃ i : Fin n, B i = B (σ⁻¹ (Classical.choose h)) := ⟨σ⁻¹ (Classical.choose h), rfl⟩
      simp only [h2, dite_true]
      have hc : Classical.choose h2 = σ⁻¹ (Classical.choose h) := B.injective (Classical.choose_spec h2)
      rw [hc]
      have hinv : σ (σ⁻¹ (Classical.choose h)) = Classical.choose h := by simp
      rw [hinv]
      exact Classical.choose_spec h
    · simp [h]

lemma embPerm_apply_mem {X : Type*} [DecidableEq X] {n : ℕ}
    (B : Fin n ↪ X) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    embPerm B σ (B i) = B (σ i) := by
  have h : ∃ j : Fin n, B j = B i := ⟨i, rfl⟩
  simp only [embPerm, Equiv.coe_fn_mk, h, dite_true]
  have hc : Classical.choose h = i := B.injective (Classical.choose_spec h)
  rw [hc]

lemma embPerm_apply_not_mem {X : Type*} [DecidableEq X] {n : ℕ}
    (B : Fin n ↪ X) (σ : Equiv.Perm (Fin n)) {x : X} (hx : ∀ i : Fin n, B i ≠ x) :
    embPerm B σ x = x := by
  have h : ¬ ∃ i : Fin n, B i = x := fun ⟨i, hi⟩ => hx i hi
  simp [embPerm, h]

lemma embPerm_mul {X : Type*} [DecidableEq X] {n : ℕ}
    (B : Fin n ↪ X) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    embPerm B (σ₁ * σ₂) = embPerm B σ₁ * embPerm B σ₂ := by
  refine Equiv.ext fun x => ?_
  by_cases h : ∃ i : Fin n, B i = x
  · obtain ⟨i, rfl⟩ := h
    simp [embPerm_apply_mem]
  · have hx : ∀ i : Fin n, B i ≠ x := fun i hi => h ⟨i, hi⟩
    simp [embPerm_apply_not_mem B _ hx]

lemma embPerm_inv {X : Type*} [DecidableEq X] {n : ℕ}
    (B : Fin n ↪ X) (σ : Equiv.Perm (Fin n)) :
    (embPerm B σ)⁻¹ = embPerm B σ⁻¹ := by
  refine Equiv.ext fun x => ?_
  by_cases h : ∃ i : Fin n, B i = x
  · obtain ⟨i, rfl⟩ := h
    apply (embPerm B σ).injective
    simp [embPerm_apply_mem]
  · have hx : ∀ i : Fin n, B i ≠ x := fun i hi => h ⟨i, hi⟩
    apply (embPerm B σ).injective
    simp [embPerm_apply_not_mem B _ hx]

lemma embPerm_swap {X : Type*} [DecidableEq X] {n : ℕ}
    (B : Fin n ↪ X) (i j : Fin n) :
    embPerm B (Equiv.swap i j) = Equiv.swap (B i) (B j) := by
  refine Equiv.ext fun x => ?_
  by_cases h : ∃ k : Fin n, B k = x
  · obtain ⟨k, rfl⟩ := h
    rw [embPerm_apply_mem]
    by_cases h1 : k = i
    · subst h1; simp
    · by_cases h2 : k = j
      · subst h2; simp
      · have h1' : B k ≠ B i := fun he => h1 (B.injective he)
        have h2' : B k ≠ B j := fun he => h2 (B.injective he)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
  · have hx : ∀ k : Fin n, B k ≠ x := fun k hk => h ⟨k, hk⟩
    rw [embPerm_apply_not_mem B _ hx, Equiv.swap_apply_of_ne_of_ne (hx i).symm (hx j).symm]

lemma embPerm_comm_disjoint {X : Type*} [DecidableEq X] {n₁ n₂ : ℕ}
    (B₁ : Fin n₁ ↪ X) (B₂ : Fin n₂ ↪ X) (hdisj : ∀ i j, B₁ i ≠ B₂ j)
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) :
    embPerm B₁ σ₁ * embPerm B₂ σ₂ = embPerm B₂ σ₂ * embPerm B₁ σ₁ := by
  refine Equiv.ext fun x => ?_
  by_cases h1 : ∃ i, B₁ i = x
  · obtain ⟨i, rfl⟩ := h1
    have hnot2 : ∀ j, B₂ j ≠ B₁ i := fun j h => hdisj i j h.symm
    have hnot2' : ∀ j, B₂ j ≠ B₁ (σ₁ i) := fun j h => hdisj (σ₁ i) j h.symm
    simp [embPerm_apply_mem, embPerm_apply_not_mem B₂ _ hnot2, embPerm_apply_not_mem B₂ _ hnot2']
  · by_cases h2 : ∃ j, B₂ j = x
    · obtain ⟨j, rfl⟩ := h2
      have hnot1 : ∀ i, B₁ i ≠ B₂ j := fun i h => hdisj i j h
      have hnot1' : ∀ i, B₁ i ≠ B₂ (σ₂ j) := fun i h => hdisj i (σ₂ j) h
      simp [embPerm_apply_mem, embPerm_apply_not_mem B₁ _ hnot1, embPerm_apply_not_mem B₁ _ hnot1']
    · have hnot1 : ∀ i, B₁ i ≠ x := fun i h => h1 ⟨i, h⟩
      have hnot2 : ∀ j, B₂ j ≠ x := fun j h => h2 ⟨j, h⟩
      simp [embPerm_apply_not_mem B₁ _ hnot1, embPerm_apply_not_mem B₂ _ hnot2]

def blockDepSubspace {X : Type*} [DecidableEq X] {n : ℕ} (N : ℕ)
    (B : Fin n ↪ X) (S : Finset (Fin n)) : Submodule ℝ (ESpace (Word X N)) :=
  { carrier := {v | ∀ σ : Equiv.Perm (Fin n), (∀ i ∈ S, σ i = i) → ∀ w : Word X N,
      v.ofLp (w ∘ ⇑(embPerm B σ)) = v.ofLp w}, add_mem' := fun hu hv σ hS w => by
      simp only [WithLp.ofLp_add, Pi.add_apply, hu σ hS w, hv σ hS w],
    zero_mem' := fun _ _ _ => by simp,
    smul_mem' := fun c v hv σ hS w => by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hv σ hS w] }

def VBlock {X : Type*} [DecidableEq X] {n : ℕ} (N : ℕ)
    (B : Fin n ↪ X) (k : ℕ) : Submodule ℝ (ESpace (Word X N)) :=
  ⨆ (S : Finset (Fin n)) (_ : S.card ≤ k), blockDepSubspace N B S

noncomputable def WBlock {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (N : ℕ)
    (B : Fin n ↪ X) (k : ℕ) : Submodule ℝ (ESpace (Word X N)) :=
  if k = 0 then VBlock N B 0 else VBlock N B k ⊓ (VBlock N B (k - 1))ᗮ

noncomputable def PBlock {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (N : ℕ)
    (B : Fin n ↪ X) (k : ℕ) : ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N) :=
  (WBlock N B k).starProjection.toLinearMap

lemma VBlock_top_of_pred {X : Type*} [DecidableEq X] {n : ℕ} (hn : 1 ≤ n) (N : ℕ)
    (B : Fin n ↪ X) : VBlock N B (n - 1) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  let i₀ : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin n) := Finset.univ.erase i₀
  have hScard : S.card ≤ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  apply Submodule.mem_iSup_of_mem S
  apply Submodule.mem_iSup_of_mem hScard
  intro σ hS w
  have hσ1 : σ = 1 := by
    refine Equiv.ext fun i => ?_
    by_cases hi : i = i₀
    · subst hi
      by_contra hne
      have hmem : σ i₀ ∈ S := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      have h1 := hS (σ i₀) hmem
      exact hne (σ.injective h1)
    · exact hS i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hemb1 : embPerm B σ = 1 := by
    rw [hσ1]
    refine Equiv.ext fun x => ?_
    by_cases h : ∃ i, B i = x
    · obtain ⟨i, rfl⟩ := h; simp [embPerm_apply_mem]
    · simp [embPerm_apply_not_mem B _ (fun i hi => h ⟨i, hi⟩)]
  rw [hemb1]
  rfl

lemma blockDepSubspace_inv_of_comm {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {N : ℕ}
    (B : Fin n ↪ X) (S : Finset (Fin n)) (L : ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N))
    (hcomm : ∀ σ : Equiv.Perm (Fin n), ∀ v, L (actOp X N (embPerm B σ) v) = actOp X N (embPerm B σ) (L v)) :
    ∀ v ∈ blockDepSubspace N B S, L v ∈ blockDepSubspace N B S := by
  intro v hv σ hS w
  have hact : actOp X N (embPerm B σ) v = v := by
    ext w'; rw [actOp_apply]; exact hv σ hS w'
  have h1 := congr_arg (fun u => u.ofLp w) (hcomm σ v)
  rw [hact, actOp_apply] at h1
  exact h1.symm

lemma VBlock_inv_of_comm {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {N : ℕ}
    (B : Fin n ↪ X) (k : ℕ) (L : ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N))
    (hcomm : ∀ σ : Equiv.Perm (Fin n), ∀ v, L (actOp X N (embPerm B σ) v) = actOp X N (embPerm B σ) (L v)) :
    ∀ v ∈ VBlock N B k, L v ∈ VBlock N B k := by
  intro v hv
  have hle : VBlock N B k ≤ Submodule.comap L (VBlock N B k) := by
    unfold VBlock
    rw [iSup_le_iff]; intro S; rw [iSup_le_iff]; intro hS u hu
    exact Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS
      (blockDepSubspace_inv_of_comm B S L hcomm u hu))
  exact hle hv

lemma WBlock_inv_of_comm {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {N : ℕ}
    (B : Fin n ↪ X) (k : ℕ) (L L_adj : ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N))
    (hadj : ∀ u v, inner ℝ u (L v) = inner ℝ (L_adj u) v)
    (hcomm : ∀ σ : Equiv.Perm (Fin n), ∀ v, L (actOp X N (embPerm B σ) v) = actOp X N (embPerm B σ) (L v))
    (hcomm_adj : ∀ σ : Equiv.Perm (Fin n), ∀ v, L_adj (actOp X N (embPerm B σ) v) = actOp X N (embPerm B σ) (L_adj v)) :
    ∀ v ∈ WBlock N B k, L v ∈ WBlock N B k := by
  intro v hv
  by_cases hk0 : k = 0
  · subst hk0
    unfold WBlock at hv ⊢
    simp only [ite_true] at hv ⊢
    exact VBlock_inv_of_comm B 0 L hcomm v hv
  · unfold WBlock at hv ⊢
    simp only [hk0, ite_false] at hv ⊢
    refine ⟨VBlock_inv_of_comm B k L hcomm v hv.1, ?_⟩
    intro x hx
    rw [hadj x v]
    exact hv.2 (L_adj x) (VBlock_inv_of_comm B (k - 1) L_adj hcomm_adj x hx)

lemma PBlock_comm_of_comm {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {N : ℕ}
    (B : Fin n ↪ X) (k : ℕ) (L L_adj : ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N))
    (hadj : ∀ u v, inner ℝ u (L v) = inner ℝ (L_adj u) v)
    (hcomm : ∀ σ : Equiv.Perm (Fin n), ∀ v, L (actOp X N (embPerm B σ) v) = actOp X N (embPerm B σ) (L v))
    (hcomm_adj : ∀ σ : Equiv.Perm (Fin n), ∀ v, L_adj (actOp X N (embPerm B σ) v) = actOp X N (embPerm B σ) (L_adj v))
    (v : ESpace (Word X N)) :
    L (PBlock N B k v) = PBlock N B k (L v) := by
  have hadj' : ∀ u w, inner ℝ u (L_adj w) = inner ℝ (L u) w := by
    intro u w; rw [real_inner_comm, ← hadj w u, real_inner_comm]
  exact starProjection_comm_of_invariant (WBlock N B k) L L_adj hadj
    (WBlock_inv_of_comm B k L L_adj hadj hcomm hcomm_adj)
    (WBlock_inv_of_comm B k L_adj L hadj' hcomm_adj hcomm) v

lemma PBlock_preserves_IsTopVec {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {N : ℕ}
    (B : Fin n ↪ X) (k : ℕ) {v : ESpace (Word X N)} {nu : Fin N → ℕ}
    (hv : IsTopVec X N v nu) :
    IsTopVec X N (PBlock N B k v) nu := by
  let Pnu : ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N) :=
    { toFun := fun u => toE fun w => if colorCount w = nu then u.ofLp w else 0
      map_add' := fun u₁ u₂ => by ext w; simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c u => by ext w; simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hPnu_symm : ∀ u₁ u₂, inner ℝ u₁ (Pnu u₂) = inner ℝ (Pnu u₁) u₂ := by
    intro u₁ u₂; rw [inner_eq_sum, inner_eq_sum]
    apply Finset.sum_congr rfl; intro w _
    simp only [Pnu, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp]
    split_ifs <;> ring
  have hPnu_comm : ∀ σ : Equiv.Perm (Fin n), ∀ u,
      Pnu (actOp X N (embPerm B σ) u) = actOp X N (embPerm B σ) (Pnu u) := by
    intro σ u; ext w
    simp only [Pnu, LinearMap.coe_mk, AddHom.coe_mk, actOp_apply, toE, WithLp.ofLp_toLp]
    have hcc : colorCount (w ∘ ⇑(embPerm B σ)) = colorCount w :=
      funext fun a => colorCount_comp_perm w (embPerm B σ) a
    rw [hcc]
  have hPnu_v : Pnu v = v := by
    ext w
    simp only [Pnu, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp]
    split_ifs with h
    · rfl
    · exact (hv.1 w h).symm
  constructor
  · intro w hw
    have hcomm := PBlock_comm_of_comm B k Pnu Pnu hPnu_symm hPnu_comm hPnu_comm v
    rw [hPnu_v] at hcomm
    have := congr_arg (fun u => u.ofLp w) hcomm.symm
    simpa [Pnu, toE, hw] using this
  · intro a b hab
    rw [PBlock_comm_of_comm B k (T_op X N a b) (T_op X N b a) (T_op_adjoint a b)
      (fun σ u => T_op_comm_actOp a b (embPerm B σ) u)
      (fun σ u => T_op_comm_actOp b a (embPerm B σ) u) v]
    rw [hv.2 a b hab, map_zero]

lemma PBlock_comm_disjoint {X : Type*} [Fintype X] [DecidableEq X] {n₁ n₂ : ℕ} {N : ℕ}
    (B₁ : Fin n₁ ↪ X) (B₂ : Fin n₂ ↪ X) (hdisj : ∀ i j, B₁ i ≠ B₂ j)
    (k₁ k₂ : ℕ) (v : ESpace (Word X N)) :
    PBlock N B₁ k₁ (PBlock N B₂ k₂ v) = PBlock N B₂ k₂ (PBlock N B₁ k₁ v) := by
  have hP1_symm : ∀ u₁ u₂, inner ℝ u₁ (PBlock N B₁ k₁ u₂) = inner ℝ (PBlock N B₁ k₁ u₁) u₂ := by
    intro u₁ u₂
    exact starProjection_isSymmetric (WBlock N B₁ k₁) u₁ u₂
  have hP1_comm_act2 : ∀ σ₂ : Equiv.Perm (Fin n₂), ∀ u,
      PBlock N B₁ k₁ (actOp X N (embPerm B₂ σ₂) u) = actOp X N (embPerm B₂ σ₂) (PBlock N B₁ k₁ u) := by
    intro σ₂ u
    symm
    refine PBlock_comm_of_comm B₁ k₁ (actOp X N (embPerm B₂ σ₂)) (actOp X N (embPerm B₂ σ₂⁻¹)) ?_ ?_ ?_ u
    · intro x y; rw [← embPerm_inv]; exact actOp_adjoint (embPerm B₂ σ₂) x y
    · intro σ₁ x
      rw [← actOp_mul, ← actOp_mul, embPerm_comm_disjoint B₂ B₁ (fun j i => (hdisj i j).symm)]
    · intro σ₁ x
      rw [← actOp_mul, ← actOp_mul, embPerm_comm_disjoint B₂ B₁ (fun j i => (hdisj i j).symm)]
  exact PBlock_comm_of_comm B₂ k₂ (PBlock N B₁ k₁) (PBlock N B₁ k₁) hP1_symm hP1_comm_act2 hP1_comm_act2 v

lemma WBlock_orthogonal {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {N : ℕ}
    (B : Fin n ↪ X) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂)
    {u₁ u₂ : ESpace (Word X N)} (h₁ : u₁ ∈ WBlock N B k₁) (h₂ : u₂ ∈ WBlock N B k₂) :
    inner ℝ u₁ u₂ = 0 := by
  have hmono : ∀ {a b : ℕ}, a ≤ b → VBlock N B a ≤ VBlock N B b := by
    intro a b hab
    unfold VBlock
    rw [iSup_le_iff]; intro S; rw [iSup_le_iff]; intro hS
    exact le_iSup₂_of_le S (le_trans hS hab) le_rfl
  have hlt_case : ∀ {a b : ℕ}, a < b → ∀ {x y}, x ∈ WBlock N B a → y ∈ WBlock N B b → inner ℝ x y = 0 := by
    intro a b hab x y hx hy
    have hxV : x ∈ VBlock N B (b - 1) := by
      have hxVa : x ∈ VBlock N B a := by
        unfold WBlock at hx
        by_cases ha0 : a = 0
        · subst ha0; simp only [ite_true] at hx; exact hx
        · simp only [ha0, ite_false] at hx; exact hx.1
      exact hmono (by omega) hxVa
    have hyO : y ∈ (VBlock N B (b - 1))ᗮ := by
      unfold WBlock at hy
      have hb0 : b ≠ 0 := by omega
      simp only [hb0, ite_false] at hy
      exact hy.2
    exact hyO x hxV
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_case hlt h₁ h₂
  · rw [real_inner_comm]; exact hlt_case hgt h₂ h₁

lemma sum_PBlock_eq {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (hn : 1 ≤ n) (N : ℕ)
    (B : Fin n ↪ X) (v : ESpace (Word X N)) :
    ∑ k : Fin n, PBlock N B k.1 v = v := by
  have hproj_V : ∀ (r : ℕ), (VBlock N B r).starProjection v =
      ∑ k ∈ Finset.range (r + 1), PBlock N B k v := by
    intro r
    induction r with
    | zero =>
      simp [PBlock, WBlock]
    | succ r' ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hle : VBlock N B r' ≤ VBlock N B (r' + 1) := by
        unfold VBlock; rw [iSup_le_iff]; intro S; rw [iSup_le_iff]; intro hS
        exact le_iSup₂_of_le S (by omega) le_rfl
      let x := (VBlock N B (r' + 1)).starProjection v
      let y := (VBlock N B r').starProjection v
      have hx : x ∈ VBlock N B (r' + 1) := Submodule.starProjection_apply_mem _ v
      have hy : y ∈ VBlock N B r' := Submodule.starProjection_apply_mem _ v
      have hxy : x - y ∈ WBlock N B (r' + 1) := by
        unfold WBlock
        simp only [Nat.succ_ne_zero r', ite_false]
        refine ⟨Submodule.sub_mem _ hx (hle hy), ?_⟩
        intro z hz
        have h1 : inner ℝ z (v - x) = 0 :=
          (Submodule.sub_starProjection_mem_orthogonal v) z (hle hz)
        have h2 : inner ℝ z (v - y) = 0 :=
          (Submodule.sub_starProjection_mem_orthogonal v) z hz
        rw [inner_sub_right] at h1 h2 ⊢
        linarith
      have hdiff_orth : v - x ∈ (WBlock N B (r' + 1))ᗮ := by
        intro z hz
        unfold WBlock at hz; simp only [Nat.succ_ne_zero r', ite_false] at hz
        exact (Submodule.sub_starProjection_mem_orthogonal v) z hz.1
      have hy_orth : y ∈ (WBlock N B (r' + 1))ᗮ := by
        intro z hz
        unfold WBlock at hz; simp only [Nat.succ_ne_zero r', ite_false] at hz
        rw [real_inner_comm]
        exact hz.2 y hy
      have hP : PBlock N B (r' + 1) v = x - y := by
        have hdec : v = (x - y) + (y + (v - x)) := by abel
        change (WBlock N B (r' + 1)).starProjection v = x - y
        rw [hdec, map_add, map_add]
        have h1 : (WBlock N B (r' + 1)).starProjection (x - y) = x - y :=
          Submodule.starProjection_eq_self_iff.mpr hxy
        have h2 : (WBlock N B (r' + 1)).starProjection y = 0 :=
          starProjection_eq_zero_of_mem_orthogonal _ hy_orth
        have h3 : (WBlock N B (r' + 1)).starProjection (v - x) = 0 :=
          starProjection_eq_zero_of_mem_orthogonal _ hdiff_orth
        rw [h1, h2, h3, add_zero, add_zero]
      rw [hP]; abel
  have h1 := hproj_V (n - 1)
  rw [VBlock_top_of_pred hn N B, Submodule.starProjection_top, ContinuousLinearMap.id_apply] at h1
  have hrange : n - 1 + 1 = n := by omega
  rw [hrange] at h1
  rw [← Fin.sum_univ_eq_sum_range (fun k => PBlock N B k v) n] at h1
  exact h1.symm

lemma rk3_block_linear {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (hn : 1 ≤ n) (N : ℕ)
    (B : Fin n ↪ X) (k : ℕ) (v : ESpace (Word X N)) (hv : v ∈ WBlock N B k) :
    ((k * n : ℕ) : ℝ) / 4 * ‖v‖ ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, hForm (wordAction X N) (B i) (B j) v.ofLp := by
  let Out := {x : X // ∀ i : Fin n, B i ≠ x}
  let merge : (Out → Fin N) → Word (Fin n) N → Word X N := fun w_out w_in x =>
    if h : ∃ i : Fin n, B i = x then w_in (Classical.choose h)
    else w_out ⟨x, fun i hi => h ⟨i, hi⟩⟩
  let splitEquiv : Word X N ≃ (Out → Fin N) × Word (Fin n) N :=
    { toFun := fun w => (fun x => w x.1, fun i => w (B i))
      invFun := fun p => merge p.1 p.2
      left_inv := fun w => funext fun x => by
        dsimp [merge]
        split_ifs with h
        · rw [Classical.choose_spec h]
        · rfl
      right_inv := fun ⟨w_out, w_in⟩ => by
        apply Prod.ext
        · funext ⟨x, hx⟩
          have h : ¬ ∃ i : Fin n, B i = x := fun ⟨i, hi⟩ => hx i hi
          simp [merge, h]
        · funext i
          have h : ∃ j : Fin n, B j = B i := ⟨i, rfl⟩
          simp only [merge, h, dite_true]
          have hc : Classical.choose h = i := B.injective (Classical.choose_spec h)
          rw [hc] }
  have hmerge_perm : ∀ (w_out : Out → Fin N) (w_in : Word (Fin n) N) (σ : Equiv.Perm (Fin n)),
      merge w_out w_in ∘ ⇑(embPerm B σ) = merge w_out (w_in ∘ ⇑σ) := by
    intro w_out w_in σ
    funext x
    simp only [Function.comp_apply]
    by_cases h : ∃ i : Fin n, B i = x
    · obtain ⟨i, rfl⟩ := h
      rw [embPerm_apply_mem]
      have h1 : ∃ j : Fin n, B j = B (σ i) := ⟨σ i, rfl⟩
      have h2 : ∃ j : Fin n, B j = B i := ⟨i, rfl⟩
      simp only [merge, h1, h2, dite_true]
      have hc1 : Classical.choose h1 = σ i := B.injective (Classical.choose_spec h1)
      have hc2 : Classical.choose h2 = i := B.injective (Classical.choose_spec h2)
      rw [hc1, hc2]; rfl
    · have hx : ∀ i : Fin n, B i ≠ x := fun i hi => h ⟨i, hi⟩
      rw [embPerm_apply_not_mem B σ hx]
      simp [merge, h]
  let fiber : (Out → Fin N) → ESpace (Word X N) →ₗ[ℝ] ESpace (Word (Fin n) N) := fun w_out =>
    { toFun := fun u => toE fun w_in => u.ofLp (merge w_out w_in)
      map_add' := fun u₁ u₂ => by ext w_in; simp [toE]
      map_smul' := fun c u => by ext w_in; simp [toE] }
  have hfib_dep : ∀ (w_out : Out → Fin N) (S : Finset (Fin n)) (u : ESpace (Word X N)),
      u ∈ blockDepSubspace N B S → fiber w_out u ∈ wordDepSubspace n N S := by
    intro w_out S u hu σ hS w_in
    simp only [fiber, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp]
    rw [← hmerge_perm w_out w_in σ]
    exact hu σ hS (merge w_out w_in)
  have hfib_V : ∀ (w_out : Out → Fin N) (r : ℕ) (u : ESpace (Word X N)),
      u ∈ VBlock N B r → fiber w_out u ∈ VWord n N r := by
    intro w_out r u hu
    have hle : VBlock N B r ≤ Submodule.comap (fiber w_out) (VWord n N r) := by
      unfold VBlock
      rw [iSup_le_iff]; intro S; rw [iSup_le_iff]; intro hS x hx
      exact Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS (hfib_dep w_out S x hx))
    exact hle hu
  have hfib_W : ∀ (w_out : Out → Fin N), fiber w_out v ∈ WWord n N k := by
    intro w_out
    by_cases hk0 : k = 0
    · subst hk0
      unfold WWord
      unfold WBlock at hv
      simp only [ite_true] at hv ⊢
      exact hfib_V w_out 0 v hv
    · unfold WWord
      unfold WBlock at hv
      simp only [hk0, ite_false] at hv ⊢
      refine ⟨hfib_V w_out k v hv.1, ?_⟩
      have horth_dep : ∀ (S : Finset (Fin n)), S.card ≤ k - 1 →
          ∀ g ∈ wordDepSubspace n N S, inner ℝ g (fiber w_out v) = 0 := by
        intro S hS g hg
        let G : ESpace (Word X N) := toE fun w =>
          if (fun x : Out => w x.1) = w_out then g.ofLp (fun i => w (B i)) else 0
        have hG_mem : G ∈ blockDepSubspace N B S := by
          intro σ hσS w
          simp only [G, toE, WithLp.ofLp_toLp]
          have hout_eq : (fun x : Out => (w ∘ ⇑(embPerm B σ)) x.1) = (fun x : Out => w x.1) := by
            funext ⟨x, hx⟩; simp [Function.comp_apply, embPerm_apply_not_mem B σ hx]
          rw [hout_eq]
          split_ifs
          · have hin_eq : (fun i : Fin n => (w ∘ ⇑(embPerm B σ)) (B i)) = (fun i => w (B i)) ∘ ⇑σ := by
              funext i; simp [Function.comp_apply, embPerm_apply_mem]
            rw [hin_eq]
            exact hg σ hσS (fun i => w (B i))
          · rfl
        have hGv0 : inner ℝ G v = 0 :=
          hv.2 G (Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS hG_mem))
        have hinner_eq : inner ℝ G v = inner ℝ g (fiber w_out v) := by
          rw [inner_eq_sum, inner_eq_sum]
          have h1 : ∑ w : Word X N, G.ofLp w * v.ofLp w =
              ∑ p : (Out → Fin N) × Word (Fin n) N,
                G.ofLp (merge p.1 p.2) * v.ofLp (merge p.1 p.2) := by
            refine Fintype.sum_equiv splitEquiv _ _ fun w => ?_
            have hleft : merge (splitEquiv w).1 (splitEquiv w).2 = w := splitEquiv.left_inv w
            dsimp only [splitEquiv, Equiv.coe_fn_mk] at hleft ⊢
            rw [hleft]
          rw [h1, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single w_out]
          · apply Finset.sum_congr rfl; intro w_in _
            have hout : (fun x : Out => merge w_out w_in x.1) = w_out :=
              congr_arg Prod.fst (splitEquiv.right_inv (w_out, w_in))
            have hin : (fun i : Fin n => merge w_out w_in (B i)) = w_in :=
              congr_arg Prod.snd (splitEquiv.right_inv (w_out, w_in))
            simp [G, fiber, toE, hout, hin]
          · intro w_out' _ hne
            apply Finset.sum_eq_zero; intro w_in _
            have hout : (fun x : Out => merge w_out' w_in x.1) = w_out' :=
              congr_arg Prod.fst (splitEquiv.right_inv (w_out', w_in))
            simp [G, toE, hout, hne]
          · intro h; exact absurd (Finset.mem_univ w_out) h
        rw [← hinner_eq, hGv0]
      intro g hg
      have hle : VWord n N (k - 1) ≤ LinearMap.ker (innerSL ℝ (fiber w_out v)).toLinearMap := by
        unfold VWord
        rw [iSup_le_iff]; intro S; rw [iSup_le_iff]; intro hS u hu
        rw [LinearMap.mem_ker]
        change inner ℝ (fiber w_out v) u = 0
        rw [real_inner_comm]
        exact horth_dep S hS u hu
      have h0 : inner ℝ (fiber w_out v) g = 0 := hle hg
      rw [real_inner_comm]
      exact h0
  have hsum_ineq :
      ∑ w_out : Out → Fin N, ((k * n : ℕ) : ℝ) / 4 * ‖fiber w_out v‖ ^ 2 ≤
      ∑ w_out : Out → Fin N, ∑ i : Fin n, ∑ j : Fin n,
        hForm (wordAction (Fin n) N) i j (fiber w_out v).ofLp :=
    Finset.sum_le_sum fun w_out _ => rk3_word_linear hn k (fiber w_out v) (hfib_W w_out)
  have hnorm_sum : ∑ w_out : Out → Fin N, ‖fiber w_out v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp_rw [norm_sq_eq_sum]
    have hprod : ∑ w_out : Out → Fin N, ∑ w_in : Word (Fin n) N, ((fiber w_out v).ofLp w_in) ^ 2 =
        ∑ p : (Out → Fin N) × Word (Fin n) N, ((fiber p.1 v).ofLp p.2) ^ 2 :=
      (Fintype.sum_prod_type (fun p : (Out → Fin N) × Word (Fin n) N => ((fiber p.1 v).ofLp p.2) ^ 2)).symm
    rw [hprod]
    symm
    refine Fintype.sum_equiv splitEquiv _ _ fun w => ?_
    have hleft : merge (splitEquiv w).1 (splitEquiv w).2 = w := splitEquiv.left_inv w
    simp [fiber, toE, hleft]
  have hE_sum :
      ∑ w_out : Out → Fin N, ∑ i : Fin n, ∑ j : Fin n,
        hForm (wordAction (Fin n) N) i j (fiber w_out v).ofLp =
      ∑ i : Fin n, ∑ j : Fin n, hForm (wordAction X N) (B i) (B j) v.ofLp := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    simp only [hForm, wordAction, Equiv.swap_inv, ← Finset.mul_sum]
    congr 1
    have hprod : ∑ w_out : Out → Fin N, ∑ w_in : Word (Fin n) N,
          ((fiber w_out v).ofLp (fun t => w_in (Equiv.swap i j t)) - (fiber w_out v).ofLp w_in) ^ 2 =
        ∑ p : (Out → Fin N) × Word (Fin n) N,
          ((fiber p.1 v).ofLp (fun t => p.2 (Equiv.swap i j t)) - (fiber p.1 v).ofLp p.2) ^ 2 :=
      (Fintype.sum_prod_type (fun p : (Out → Fin N) × Word (Fin n) N =>
        ((fiber p.1 v).ofLp (fun t => p.2 (Equiv.swap i j t)) - (fiber p.1 v).ofLp p.2) ^ 2)).symm
    rw [hprod]
    symm
    refine Fintype.sum_equiv splitEquiv _ _ fun w => ?_
    have hleft : merge (splitEquiv w).1 (splitEquiv w).2 = w := splitEquiv.left_inv w
    simp only [fiber, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp]
    have hsw : merge (splitEquiv w).1 (fun t => (splitEquiv w).2 (Equiv.swap i j t)) =
        fun x => w (Equiv.swap (B i) (B j) x) := by
      have h1 := hmerge_perm (splitEquiv w).1 (splitEquiv w).2 (Equiv.swap i j)
      rw [hleft, embPerm_swap] at h1
      exact h1.symm
    rw [hsw, hleft]
  rw [← Finset.mul_sum, hnorm_sum, hE_sum] at hsum_ineq
  exact hsum_ineq

lemma block_energy_decomp {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (hn : 1 ≤ n) (N : ℕ)
    (B : Fin n ↪ X) (v : ESpace (Word X N)) :
    ∑ k : Fin n, ((k.1 * n : ℕ) : ℝ) / 4 * ‖PBlock N B k.1 v‖ ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, hForm (wordAction X N) (B i) (B j) v.ofLp := by
  let KB : ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N) :=
    { toFun := fun u => toE fun w =>
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (u.ofLp w - u.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j))))
      map_add' := fun u₁ u₂ => by
        ext w; simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply, ← mul_add,
          ← Finset.sum_add_distrib]
        congr 1; apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      map_smul' := fun c u => by
        ext w; simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [← mul_assoc, mul_comm c (1 / 2 : ℝ), mul_assoc]
        congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring }
  have hKB_inner : ∀ u : ESpace (Word X N),
      inner ℝ u (KB u) = ∑ i : Fin n, ∑ j : Fin n, hForm (wordAction X N) (B i) (B j) u.ofLp := by
    intro u
    rw [inner_eq_sum]
    simp only [KB, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp, hForm_eq_half_sub,
      wordAction, Equiv.swap_inv, ← Finset.mul_sum]
    have hL : ∑ w : Word X N,
        u.ofLp w * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (u.ofLp w - u.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j))))) =
        (1 / 2 : ℝ) * ∑ w : Word X N, ∑ i : Fin n, ∑ j : Fin n,
          u.ofLp w * (u.ofLp w - u.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j)))) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _
      rw [← mul_assoc, mul_comm (u.ofLp w), mul_assoc, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    rw [hL]; congr 1
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
  have hKB_symm : ∀ u₁ u₂, inner ℝ u₁ (KB u₂) = inner ℝ (KB u₁) u₂ := by
    intro u₁ u₂
    rw [inner_eq_sum, inner_eq_sum]
    simp only [KB, LinearMap.coe_mk, AddHom.coe_mk, toE, WithLp.ofLp_toLp]
    have hswap : ∀ i j : Fin n,
        ∑ w : Word X N, u₁.ofLp w * u₂.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j))) =
        ∑ w : Word X N, u₁.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j))) * u₂.ofLp w := by
      intro i j
      let e : Word X N ≃ Word X N :=
        { toFun := fun w => w ∘ ⇑(Equiv.swap (B i) (B j))
          invFun := fun w => w ∘ ⇑(Equiv.swap (B i) (B j))
          left_inv := fun w => funext fun x => by simp [Function.comp_apply]
          right_inv := fun w => funext fun x => by simp [Function.comp_apply] }
      refine Fintype.sum_equiv e _ _ fun w => ?_
      have hw : (w ∘ ⇑(Equiv.swap (B i) (B j))) ∘ ⇑(Equiv.swap (B i) (B j)) = w :=
        funext fun x => by simp [Function.comp_apply]
      change u₁.ofLp w * u₂.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j))) =
        u₁.ofLp ((w ∘ ⇑(Equiv.swap (B i) (B j))) ∘ ⇑(Equiv.swap (B i) (B j))) *
          u₂.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j)))
      rw [hw]
    have hL : ∑ w : Word X N, u₁.ofLp w * ((1 / 2 : ℝ) * ∑ i, ∑ j, (u₂.ofLp w - u₂.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j))))) =
        (1 / 2 : ℝ) * ∑ i, ∑ j, (∑ w, u₁.ofLp w * u₂.ofLp w - ∑ w, u₁.ofLp w * u₂.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j)))) := by
      have h1 : ∀ w, u₁.ofLp w * ((1 / 2 : ℝ) * ∑ i, ∑ j, (u₂.ofLp w - u₂.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j))))) =
          (1 / 2 : ℝ) * ∑ i, ∑ j, (u₁.ofLp w * u₂.ofLp w - u₁.ofLp w * u₂.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j)))) := by
        intro w; rw [← mul_assoc, mul_comm (u₁.ofLp w), mul_assoc, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [h1, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_sub_distrib]
    have hR : ∑ w : Word X N, ((1 / 2 : ℝ) * ∑ i, ∑ j, (u₁.ofLp w - u₁.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j))))) * u₂.ofLp w =
        (1 / 2 : ℝ) * ∑ i, ∑ j, (∑ w, u₁.ofLp w * u₂.ofLp w - ∑ w, u₁.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j))) * u₂.ofLp w) := by
      have h1 : ∀ w, ((1 / 2 : ℝ) * ∑ i, ∑ j, (u₁.ofLp w - u₁.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j))))) * u₂.ofLp w =
          (1 / 2 : ℝ) * ∑ i, ∑ j, (u₁.ofLp w * u₂.ofLp w - u₁.ofLp (w ∘ ⇑(Equiv.swap (B i) (B j))) * u₂.ofLp w) := by
        intro w; rw [mul_assoc, Finset.sum_mul]
        congr 1; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [h1, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_sub_distrib]
    rw [hL, hR]; congr 1; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [hswap i j]
  have hKB_comm : ∀ σ : Equiv.Perm (Fin n), ∀ u,
      KB (actOp X N (embPerm B σ) u) = actOp X N (embPerm B σ) (KB u) := by
    intro σ u; ext w
    simp only [KB, LinearMap.coe_mk, AddHom.coe_mk, actOp_apply, toE, WithLp.ofLp_toLp]
    congr 1
    symm
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    refine Fintype.sum_equiv σ _ _ fun j => ?_
    have hconj : embPerm B σ * Equiv.swap (B i) (B j) = Equiv.swap (B (σ i)) (B (σ j)) * embPerm B σ := by
      rw [← embPerm_swap, ← embPerm_swap, ← embPerm_mul, ← embPerm_mul]
      congr 1
      refine Equiv.ext fun x => ?_
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases h1 : x = i
      · subst h1; simp
      · by_cases h2 : x = j
        · subst h2; simp
        · have h3 : σ x ≠ σ i := fun h => h1 (σ.injective h)
          have h4 : σ x ≠ σ j := fun h => h2 (σ.injective h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
    have hcomp : (w ∘ ⇑(Equiv.swap (B (σ i)) (B (σ j)))) ∘ ⇑(embPerm B σ) =
        (w ∘ ⇑(embPerm B σ)) ∘ ⇑(Equiv.swap (B i) (B j)) := by
      funext x
      change w ((Equiv.swap (B (σ i)) (B (σ j)) * embPerm B σ) x) =
        w ((embPerm B σ * Equiv.swap (B i) (B j)) x)
      rw [hconj]
    rw [hcomp]
  have hdiag : inner ℝ v (KB v) = ∑ k : Fin n, inner ℝ (PBlock N B k.1 v) (KB (PBlock N B k.1 v)) := by
    conv_lhs => rw [← sum_PBlock_eq hn N B v]
    rw [map_sum, sum_inner]
    apply Finset.sum_congr rfl; intro k _
    rw [inner_sum]
    rw [Finset.sum_eq_single k]
    · intro k' _ hne
      have h1 : PBlock N B k.1 v ∈ WBlock N B k.1 := Submodule.starProjection_apply_mem _ v
      have h2 : KB (PBlock N B k'.1 v) ∈ WBlock N B k'.1 :=
        WBlock_inv_of_comm B k'.1 KB KB hKB_symm hKB_comm hKB_comm _ (Submodule.starProjection_apply_mem _ v)
      exact WBlock_orthogonal B (fun he => hne (Fin.ext he.symm)) h1 h2
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [← hKB_inner v, hdiag]
  apply Finset.sum_le_sum; intro k _
  rw [hKB_inner]
  exact rk3_block_linear hn N B k.1 (PBlock N B k.1 v) (Submodule.starProjection_apply_mem _ v)

private noncomputable def SymOp {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (N : ℕ)
    (B : Fin n ↪ X) (S : Finset (Fin n)) : ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N) :=
  let G : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => ∀ i ∈ S, σ i = i
  ((1 : ℝ) / (G.card : ℝ)) • ∑ σ ∈ G, actOp X N (embPerm B σ)

private lemma SymOp_mem {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (N : ℕ)
    (B : Fin n ↪ X) (S : Finset (Fin n)) (v : ESpace (Word X N)) :
    SymOp N B S v ∈ blockDepSubspace N B S := by
  let G : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => ∀ i ∈ S, σ i = i
  intro τ hτ w
  have h1 : actOp X N (embPerm B τ) (SymOp N B S v) = SymOp N B S v := by
    simp only [SymOp, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    have hmul : ∀ σ ∈ G, actOp X N (embPerm B τ) (actOp X N (embPerm B σ) v) =
        actOp X N (embPerm B (τ * σ)) v := by
      intro σ _; rw [← actOp_mul, ← embPerm_mul]
    rw [Finset.sum_congr rfl hmul]
    refine Finset.sum_bij (fun σ _ => τ * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      have hσS := (Finset.mem_filter.mp hσ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi; simp [hσS i hi, hτ i hi]
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro σ hσ
      have hσS := (Finset.mem_filter.mp hσ).2
      refine ⟨τ⁻¹ * σ, ?_, mul_inv_cancel_left τ σ⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      have hτinv : τ⁻¹ i = i := by
        apply τ.injective; rw [hτ i hi]
        change (τ * τ⁻¹) i = i; rw [mul_inv_cancel]; rfl
      change τ⁻¹ (σ i) = i
      rw [hσS i hi, hτinv]
    · intro _ _; rfl
  have := congr_arg (fun u => u.ofLp w) h1
  simpa [actOp_apply] using this

private lemma SymOp_self_of_mem {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (N : ℕ)
    (B : Fin n ↪ X) (S : Finset (Fin n)) {v : ESpace (Word X N)} (hv : v ∈ blockDepSubspace N B S) :
    SymOp N B S v = v := by
  let G : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => ∀ i ∈ S, σ i = i
  have hGpos : (0 : ℝ) < (G.card : ℝ) := by
    have : 1 ∈ G := by simp [G]
    exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
  have hsum : ∑ σ ∈ G, actOp X N (embPerm B σ) v = (G.card : ℝ) • v := by
    have hterm : ∀ σ ∈ G, actOp X N (embPerm B σ) v = v := by
      intro σ hσ; ext w; rw [actOp_apply]; exact hv σ (Finset.mem_filter.mp hσ).2 w
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.cast_smul_eq_nsmul ℝ]
  dsimp only [SymOp]
  rw [LinearMap.smul_apply, LinearMap.sum_apply, hsum, smul_smul]
  have hcancel : (1 : ℝ) / (G.card : ℝ) * (G.card : ℝ) = 1 := by field_simp
  rw [hcancel, one_smul]

private lemma SymOp_symm {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (N : ℕ)
    (B : Fin n ↪ X) (S : Finset (Fin n)) (u v : ESpace (Word X N)) :
    inner ℝ u (SymOp N B S v) = inner ℝ (SymOp N B S u) v := by
  let G : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => ∀ i ∈ S, σ i = i
  simp only [SymOp, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_smul_left,
    conj_trivial, inner_sum, sum_inner]
  congr 1
  have h1 : ∀ σ ∈ G, inner ℝ u (actOp X N (embPerm B σ) v) =
      inner ℝ (actOp X N (embPerm B σ⁻¹) u) v := by
    intro σ _; rw [← embPerm_inv]; exact actOp_adjoint (embPerm B σ) u v
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_bij (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_
  · intro σ hσ
    have hσS := (Finset.mem_filter.mp hσ).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi; apply σ.injective; change (σ * σ⁻¹) i = σ i; rw [hσS i hi, mul_inv_cancel]; rfl
  · intro σ₁ _ σ₂ _ h; exact inv_injective h
  · intro σ hσ
    have hσS := (Finset.mem_filter.mp hσ).2
    refine ⟨σ⁻¹, ?_, inv_inv σ⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    apply σ.injective; change (σ * σ⁻¹) i = σ i; rw [hσS i hi, mul_inv_cancel]; rfl
  · intro _ _; rfl

private lemma SymOp_preserves_IsTopVec {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (N : ℕ)
    (B : Fin n ↪ X) (S : Finset (Fin n)) {v : ESpace (Word X N)} {nu : Fin N → ℕ}
    (hv : IsTopVec X N v nu) :
    IsTopVec X N (SymOp N B S v) nu := by
  simp only [SymOp, LinearMap.smul_apply, LinearMap.sum_apply]
  refine ⟨Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => (IsTopVec_actOp hv _).1), ?_⟩
  intro a b hab
  rw [map_smul, map_sum]
  have h0 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i ∈ S, σ i = i),
      T_op X N a b (actOp X N (embPerm B σ) v) = 0 :=
    Finset.sum_eq_zero fun σ _ => (IsTopVec_actOp hv _).2 a b hab
  rw [h0, smul_zero]

private lemma SymOp_comm_actOp_disjoint {X : Type*} [Fintype X] [DecidableEq X] {n₁ n₂ : ℕ} (N : ℕ)
    (B₁ : Fin n₁ ↪ X) (B₂ : Fin n₂ ↪ X) (hdisj : ∀ i j, B₁ i ≠ B₂ j)
    (S₁ : Finset (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) (v : ESpace (Word X N)) :
    SymOp N B₁ S₁ (actOp X N (embPerm B₂ σ₂) v) = actOp X N (embPerm B₂ σ₂) (SymOp N B₁ S₁ v) := by
  simp only [SymOp, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl; intro σ₁ _
  rw [← actOp_mul, ← actOp_mul, embPerm_comm_disjoint B₁ B₂ hdisj]

private noncomputable def projPrefix {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}
    {m : ℕ} {n : Fin m → ℕ} (B : ∀ r : Fin m, Fin (n r) ↪ X)
    (k : ∀ r : Fin m, Fin (n r)) :
    ∀ (t : ℕ), t ≤ m → ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N)
  | 0, _ => LinearMap.id
  | t + 1, ht => (PBlock N (B ⟨t, by omega⟩) (k ⟨t, by omega⟩).1).comp (projPrefix B k t (by omega))

private lemma projPrefix_top {X : Type*} [Fintype X] [DecidableEq X] {N m : ℕ} {n : Fin m → ℕ}
    (B : ∀ r : Fin m, Fin (n r) ↪ X) (k : ∀ r : Fin m, Fin (n r))
    {v : ESpace (Word X N)} {nu : Fin N → ℕ} (hv : IsTopVec X N v nu) :
    ∀ (t : ℕ) (ht : t ≤ m), IsTopVec X N (projPrefix B k t ht v) nu := by
  intro t
  induction t with
  | zero => intro _; exact hv
  | succ t' ih =>
    intro ht
    dsimp only [projPrefix, LinearMap.comp_apply]
    exact PBlock_preserves_IsTopVec (B ⟨t', by omega⟩) (k ⟨t', by omega⟩).1 (ih (by omega))

private lemma projPrefix_mem_W {X : Type*} [Fintype X] [DecidableEq X] {N m : ℕ} {n : Fin m → ℕ}
    (B : ∀ r : Fin m, Fin (n r) ↪ X)
    (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ i j, B r₁ i ≠ B r₂ j)
    (k : ∀ r : Fin m, Fin (n r)) (v : ESpace (Word X N)) (r : Fin m) :
    ∀ (t : ℕ) (ht : t ≤ m), r.1 < t → projPrefix B k t ht v ∈ WBlock N (B r) (k r).1 := by
  intro t
  induction t with
  | zero => intro _ h; omega
  | succ t' ih =>
    intro ht hrt
    dsimp only [projPrefix, LinearMap.comp_apply]
    by_cases heq : r.1 = t'
    · have hr : r = ⟨t', by omega⟩ := Fin.ext heq
      rw [hr]
      exact Submodule.starProjection_apply_mem _ _
    · have hlt : r.1 < t' := by omega
      have hmem := ih (by omega) hlt
      have hne : (⟨t', by omega⟩ : Fin m) ≠ r := fun h => heq (congr_arg Fin.val h).symm
      have hP_symm : ∀ u₁ u₂, inner ℝ u₁ (PBlock N (B ⟨t', by omega⟩) (k ⟨t', by omega⟩).1 u₂) =
          inner ℝ (PBlock N (B ⟨t', by omega⟩) (k ⟨t', by omega⟩).1 u₁) u₂ :=
        fun u₁ u₂ => starProjection_isSymmetric _ u₁ u₂
      have hP_comm : ∀ σ : Equiv.Perm (Fin (n r)), ∀ u,
          PBlock N (B ⟨t', by omega⟩) (k ⟨t', by omega⟩).1 (actOp X N (embPerm (B r) σ) u) =
          actOp X N (embPerm (B r) σ) (PBlock N (B ⟨t', by omega⟩) (k ⟨t', by omega⟩).1 u) := by
        intro σ u; symm
        refine PBlock_comm_of_comm (B ⟨t', by omega⟩) _ (actOp X N (embPerm (B r) σ))
          (actOp X N (embPerm (B r) σ⁻¹)) ?_ ?_ ?_ u
        · intro x y; rw [← embPerm_inv]; exact actOp_adjoint _ x y
        · intro τ x; rw [← actOp_mul, ← actOp_mul, embPerm_comm_disjoint _ _ (hdisj r _ hne.symm)]
        · intro τ x; rw [← actOp_mul, ← actOp_mul, embPerm_comm_disjoint _ _ (hdisj r _ hne.symm)]
      exact WBlock_inv_of_comm (B r) (k r).1 _ _ hP_symm hP_comm hP_comm _ hmem

private lemma projPrefix_congr {X : Type*} [Fintype X] [DecidableEq X] {N m : ℕ} {n : Fin m → ℕ}
    (B : ∀ r : Fin m, Fin (n r) ↪ X) (u : ESpace (Word X N)) :
    ∀ (s : ℕ) (hs : s ≤ m) (k₁ k₂ : ∀ r : Fin m, Fin (n r)),
      (∀ r : Fin m, r.1 < s → k₁ r = k₂ r) →
      projPrefix B k₁ s hs u = projPrefix B k₂ s hs u := by
  intro s
  induction s with
  | zero => intro _ _ _ _; rfl
  | succ s' ihs =>
    intro hs k₁ k₂ hagree
    dsimp only [projPrefix, LinearMap.comp_apply]
    rw [hagree ⟨s', by omega⟩ (Nat.lt_succ_self s'),
        ihs (by omega) k₁ k₂ (fun r hr => hagree r (by omega))]

private lemma projPrefix_sum_eq {X : Type*} [Fintype X] [DecidableEq X] {N m : ℕ}
    {n : Fin m → ℕ} (hn : ∀ r, 1 ≤ n r) (B : ∀ r : Fin m, Fin (n r) ↪ X)
    (u : ESpace (Word X N)) :
    ∀ (t : ℕ) (ht : t ≤ m),
      ∑ k : (∀ r : Fin t, Fin (n ⟨r.1, by omega⟩)),
        projPrefix B (fun r => if hr : r.1 < t then k ⟨r.1, hr⟩ else ⟨0, by have := hn r; omega⟩) t ht u = u := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [Finset.sum_eq_single (fun r : Fin 0 => Fin.elim0 r)]
    · rfl
    · intro k _ hne; exfalso; exact hne (funext fun r => Fin.elim0 r)
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ t' ih =>
    intro ht
    let e : (∀ r : Fin (t' + 1), Fin (n ⟨r.1, by omega⟩)) ≃
        (∀ r : Fin t', Fin (n ⟨r.1, by omega⟩)) × Fin (n ⟨t', by omega⟩) :=
      { toFun := fun k => (fun r => k ⟨r.1, by omega⟩, k ⟨t', by omega⟩)
        invFun := fun p r => if h : r.1 < t' then p.1 ⟨r.1, h⟩ else
          (cast (by congr 1; congr 1; exact Fin.ext (show t' = r.1 by have := r.2; omega)) p.2)
        left_inv := fun k => funext fun r => by
          by_cases h : r.1 < t'
          · simp [h]
          · have hrt : r = ⟨t', Nat.lt_succ_self t'⟩ :=
              Fin.ext (show r.1 = t' by have := r.2; omega)
            rw [hrt]; simp
        right_inv := fun ⟨k', a⟩ => by
          apply Prod.ext
          · funext r; simp [r.2]
          · simp }
    have hrew : ∑ k : (∀ r : Fin (t' + 1), Fin (n ⟨r.1, by omega⟩)),
        projPrefix B (fun r => if hr : r.1 < t' + 1 then k ⟨r.1, hr⟩ else ⟨0, by have := hn r; omega⟩) (t' + 1) ht u =
        ∑ p : (∀ r : Fin t', Fin (n ⟨r.1, by omega⟩)) × Fin (n ⟨t', by omega⟩),
          PBlock N (B ⟨t', by omega⟩) p.2.1
            (projPrefix B (fun r => if hr : r.1 < t' then p.1 ⟨r.1, hr⟩ else ⟨0, by have := hn r; omega⟩) t' (by omega) u) := by
      refine Fintype.sum_equiv e _ _ fun k => ?_
      dsimp only [projPrefix, LinearMap.comp_apply, e, Equiv.coe_fn_mk]
      have hlt : t' < t' + 1 := Nat.lt_succ_self t'
      simp only [hlt, dite_true]
      congr 1
      exact projPrefix_congr B u t' (by omega) _ _ fun r hr => by
        have hr1 : r.1 < t' + 1 := by omega
        simp [hr, hr1]
    rw [hrew, Fintype.sum_prod_type]
    have hinner : ∀ k' : (∀ r : Fin t', Fin (n ⟨r.1, by omega⟩)),
        ∑ a : Fin (n ⟨t', by omega⟩),
          PBlock N (B ⟨t', by omega⟩) a.1
            (projPrefix B (fun r => if hr : r.1 < t' then k' ⟨r.1, hr⟩ else ⟨0, by have := hn r; omega⟩) t' (by omega) u) =
        projPrefix B (fun r => if hr : r.1 < t' then k' ⟨r.1, hr⟩ else ⟨0, by have := hn r; omega⟩) t' (by omega) u := by
      intro k'
      exact sum_PBlock_eq (hn ⟨t', by omega⟩) N (B ⟨t', by omega⟩) _
    simp_rw [hinner]
    exact ih (by omega)

private lemma sym_pick_blocks {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ)
    {m : ℕ} (n : Fin m → ℕ) (B : ∀ r : Fin m, Fin (n r) ↪ X)
    (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ i j, B r₁ i ≠ B r₂ j)
    (k_star : ∀ r : Fin m, Fin (n r))
    {u₀ : ESpace (Word X N)} {nu : Fin N → ℕ}
    (hu₀_ne : u₀ ≠ 0) (hu₀_top : IsTopVec X N u₀ nu)
    (hu₀_V : ∀ r : Fin m, u₀ ∈ VBlock N (B r) (k_star r).1) :
    ∀ (t : ℕ) (ht : t ≤ m),
      ∃ (S : ∀ r : Fin t, Finset (Fin (n ⟨r.1, by omega⟩))) (u : ESpace (Word X N)),
        u ≠ 0 ∧
        IsTopVec X N u nu ∧
        (∀ r : Fin t, (S r).card ≤ (k_star ⟨r.1, by omega⟩).1 ∧ u ∈ blockDepSubspace N (B ⟨r.1, by omega⟩) (S r)) ∧
        (∀ r : Fin m, t ≤ r.1 → u ∈ VBlock N (B r) (k_star r).1) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun r => Fin.elim0 r, u₀, hu₀_ne, hu₀_top, fun r => Fin.elim0 r, fun r _ => hu₀_V r⟩
  | succ t' ih =>
    intro ht
    obtain ⟨S_prev, u, hu_ne, hu_top, hS_prev, hu_rem⟩ := ih (by omega)
    let rt : Fin m := ⟨t', by omega⟩
    have hu_rt : u ∈ VBlock N (B rt) (k_star rt).1 := hu_rem rt le_rfl
    have hex_S : ∃ S_t : Finset (Fin (n rt)),
        S_t.card ≤ (k_star rt).1 ∧ SymOp N (B rt) S_t u ≠ 0 := by
      by_contra hall
      push Not at hall
      have hu_orth : u ∈ (VBlock N (B rt) (k_star rt).1)ᗮ := by
        have hle : VBlock N (B rt) (k_star rt).1 ≤ LinearMap.ker (innerSL ℝ u).toLinearMap := by
          unfold VBlock
          rw [iSup_le_iff]; intro S; rw [iSup_le_iff]; intro hS x hx
          rw [LinearMap.mem_ker]
          change inner ℝ u x = 0
          rw [real_inner_comm, ← SymOp_self_of_mem N (B rt) S hx, ← SymOp_symm, hall S hS, inner_zero_right]
        intro x hx
        have h0 : inner ℝ u x = 0 := hle hx
        rw [real_inner_comm]; exact h0
      exact hu_ne (inner_self_eq_zero.mp (hu_orth u hu_rt))
    obtain ⟨S_t, hSt_card, hSt_ne⟩ := hex_S
    let u' := SymOp N (B rt) S_t u
    let S_new : ∀ r : Fin (t' + 1), Finset (Fin (n ⟨r.1, by omega⟩)) := fun r =>
      if h : r.1 < t' then S_prev ⟨r.1, h⟩
      else cast (by congr 1; congr 1; congr 1; exact Fin.ext (show t' = r.1 by have := r.2; omega)) S_t
    refine ⟨S_new, u', hSt_ne, SymOp_preserves_IsTopVec N (B rt) S_t hu_top, ?_, ?_⟩
    · intro r
      by_cases h : r.1 < t'
      · simp only [S_new, h, dite_true]
        have hprev := hS_prev ⟨r.1, h⟩
        refine ⟨hprev.1, ?_⟩
        have hne : rt ≠ ⟨r.1, by omega⟩ := fun he => by
          have := congr_arg Fin.val he; dsimp [rt] at this; omega
        exact blockDepSubspace_inv_of_comm (B ⟨r.1, by omega⟩) (S_prev ⟨r.1, h⟩) (SymOp N (B rt) S_t)
          (fun σ x => SymOp_comm_actOp_disjoint N (B rt) (B ⟨r.1, by omega⟩) (hdisj _ _ hne) S_t σ x)
          u hprev.2
      · have hr_eq : r = ⟨t', Nat.lt_succ_self t'⟩ :=
          Fin.ext (show r.1 = t' by have := r.2; omega)
        rw [hr_eq]
        simp only [S_new, lt_irrefl, dite_false]
        exact ⟨hSt_card, SymOp_mem N (B rt) S_t u⟩
    · intro r hr
      have hne : rt ≠ r := fun he => by
        have := congr_arg Fin.val he; dsimp [rt] at this; omega
      exact VBlock_inv_of_comm (B r) (k_star r).1 (SymOp N (B rt) S_t)
        (fun σ x => SymOp_comm_actOp_disjoint N (B rt) (B r) (hdisj _ _ hne) S_t σ x)
        u (hu_rem r (by omega))

theorem block_sym_decomp {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ)
    {m : ℕ} (n : Fin m → ℕ) (hn : ∀ r, 1 ≤ n r)
    (B : ∀ r : Fin m, Fin (n r) ↪ X)
    (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ i j, B r₁ i ≠ B r₂ j)
    {v : ESpace (Word X N)} {nu : Fin N → ℕ} (hv_top : IsTopVec X N v nu) (hv_ne : v ≠ 0)
    (C_box : ℝ) (E_box : Fin m → ℝ)
    (hE_box : ∀ r : Fin m,
      ∑ i : Fin (n r), ∑ j : Fin (n r), hForm (wordAction X N) (B r i) (B r j) v.ofLp ≤
        C_box * (n r : ℝ) * E_box r) :
    ∃ (S : ∀ r : Fin m, Finset (Fin (n r))) (w : ESpace (Word X N)),
      w ≠ 0 ∧
      IsTopVec X N w nu ∧
      (∀ r : Fin m, w ∈ blockDepSubspace N (B r) (S r)) ∧
      ((∑ r : Fin m, (S r).card : ℕ) : ℝ) * ‖v‖ ^ 2 ≤ 4 * C_box * ∑ r : Fin m, E_box r := by
  let Q : (∀ r : Fin m, Fin (n r)) → ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N) :=
    fun k => projPrefix B k m le_rfl
  have hQ_top : ∀ k, IsTopVec X N (Q k v) nu := fun k => projPrefix_top B k hv_top m le_rfl
  have hQ_mem_W : ∀ (k : ∀ r : Fin m, Fin (n r)) (r : Fin m),
      Q k v ∈ WBlock N (B r) (k r).1 := fun k r => projPrefix_mem_W B hdisj k v r m le_rfl r.2
  have hQ_orth : ∀ k₁ k₂ : (∀ r : Fin m, Fin (n r)), k₁ ≠ k₂ →
      inner ℝ (Q k₁ v) (Q k₂ v) = 0 := by
    intro k₁ k₂ hne
    have hex : ∃ r : Fin m, k₁ r ≠ k₂ r := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨r, hr⟩ := hex
    exact WBlock_orthogonal (B r) (fun he => hr (Fin.ext he)) (hQ_mem_W k₁ r) (hQ_mem_W k₂ r)
  have hQ_sum_full : ∑ k : (∀ r : Fin m, Fin (n r)), Q k v = v := by
    have h := projPrefix_sum_eq hn B v m le_rfl
    simpa [Q] using h
  have hQ_norm_sum : ∑ k : (∀ r : Fin m, Fin (n r)), ‖Q k v‖ ^ 2 = ‖v‖ ^ 2 := by
    conv_rhs => rw [← hQ_sum_full, ← real_inner_self_eq_norm_sq]
    rw [sum_inner]
    apply Finset.sum_congr rfl; intro k _
    rw [inner_sum, Finset.sum_eq_single k]
    · exact (real_inner_self_eq_norm_sq (Q k v)).symm
    · intro k' _ hne; exact hQ_orth k k' (Ne.symm hne)
    · intro h; exact absurd (Finset.mem_univ k) h
  have hQ_marginal : ∀ (r : Fin m) (j : Fin (n r)),
      ∑ k ∈ Finset.univ.filter (fun k : (∀ r : Fin m, Fin (n r)) => k r = j), ‖Q k v‖ ^ 2 =
      ‖PBlock N (B r) j.1 v‖ ^ 2 := by
    intro r j
    have hP_Q : ∀ k : (∀ r : Fin m, Fin (n r)),
        PBlock N (B r) j.1 (Q k v) = if k r = j then Q k v else 0 := by
      intro k
      by_cases hkj : k r = j
      · simp only [hkj, ite_true]
        exact Submodule.starProjection_eq_self_iff.mpr (hkj ▸ hQ_mem_W k r)
      · simp only [hkj, ite_false]
        apply starProjection_eq_zero_of_mem_orthogonal
        intro x hx
        exact WBlock_orthogonal (B r) (fun he => hkj (Fin.ext he.symm)) hx (hQ_mem_W k r)
    have hsum_P : PBlock N (B r) j.1 v =
        ∑ k ∈ Finset.univ.filter (fun k : (∀ r : Fin m, Fin (n r)) => k r = j), Q k v := by
      conv_lhs => rw [← hQ_sum_full]
      rw [map_sum]
      simp_rw [hP_Q]
      rw [← Finset.sum_filter]
    rw [hsum_P, ← real_inner_self_eq_norm_sq, sum_inner]
    symm
    apply Finset.sum_congr rfl; intro k hk
    rw [inner_sum, Finset.sum_eq_single k]
    · exact real_inner_self_eq_norm_sq (Q k v)
    · intro k' _ hne; exact hQ_orth k k' (Ne.symm hne)
    · intro h; exact absurd hk h
  have hweighted_r : ∀ r : Fin m,
      ∑ k : (∀ r : Fin m, Fin (n r)), ((k r).1 : ℝ) * ‖Q k v‖ ^ 2 ≤ 4 * C_box * E_box r := by
    intro r
    have hfib : ∑ k : (∀ r : Fin m, Fin (n r)), ((k r).1 : ℝ) * ‖Q k v‖ ^ 2 =
        ∑ j : Fin (n r), (j.1 : ℝ) * ‖PBlock N (B r) j.1 v‖ ^ 2 := by
      have h1 : ∑ k : (∀ r : Fin m, Fin (n r)), ((k r).1 : ℝ) * ‖Q k v‖ ^ 2 =
          ∑ j : Fin (n r), ∑ k ∈ Finset.univ.filter (fun k : (∀ r : Fin m, Fin (n r)) => k r = j),
            ((k r).1 : ℝ) * ‖Q k v‖ ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun k : (∀ r : Fin m, Fin (n r)) => k r)
          (f := fun k => ((k r).1 : ℝ) * ‖Q k v‖ ^ 2) (fun _ _ => Finset.mem_univ _)).symm
      rw [h1]
      apply Finset.sum_congr rfl; intro j _
      have hterm : ∀ k ∈ Finset.univ.filter (fun k : (∀ r : Fin m, Fin (n r)) => k r = j),
          ((k r).1 : ℝ) * ‖Q k v‖ ^ 2 = (j.1 : ℝ) * ‖Q k v‖ ^ 2 := by
        intro k hk; rw [(Finset.mem_filter.mp hk).2]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hQ_marginal r j]
    rw [hfib]
    have hE := le_trans (block_energy_decomp (hn r) N (B r) v) (hE_box r)
    have hnr_pos : (0 : ℝ) < (n r : ℝ) / 4 := by
      have : (0 : ℝ) < (n r : ℝ) := by exact_mod_cast hn r
      linarith
    have hmul : ((n r : ℝ) / 4) * ∑ j : Fin (n r), (j.1 : ℝ) * ‖PBlock N (B r) j.1 v‖ ^ 2 ≤
        ((n r : ℝ) / 4) * (4 * C_box * E_box r) := by
      have hL : ((n r : ℝ) / 4) * ∑ j : Fin (n r), (j.1 : ℝ) * ‖PBlock N (B r) j.1 v‖ ^ 2 =
          ∑ j : Fin (n r), ((j.1 * n r : ℕ) : ℝ) / 4 * ‖PBlock N (B r) j.1 v‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        push_cast; ring
      rw [hL]
      linarith
    exact le_of_mul_le_mul_left hmul hnr_pos
  have hweighted_all :
      ∑ k : (∀ r : Fin m, Fin (n r)), (∑ r : Fin m, ((k r).1 : ℝ)) * ‖Q k v‖ ^ 2 ≤
        4 * C_box * ∑ r : Fin m, E_box r := by
    have hL : ∑ k : (∀ r : Fin m, Fin (n r)), (∑ r : Fin m, ((k r).1 : ℝ)) * ‖Q k v‖ ^ 2 =
        ∑ r : Fin m, ∑ k : (∀ r : Fin m, Fin (n r)), ((k r).1 : ℝ) * ‖Q k v‖ ^ 2 := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hL, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => hweighted_r r
  have hex_k : ∃ k : (∀ r : Fin m, Fin (n r)),
      Q k v ≠ 0 ∧ (∑ r : Fin m, ((k r).1 : ℝ)) * ‖v‖ ^ 2 ≤ 4 * C_box * ∑ r : Fin m, E_box r := by
    by_contra hall
    push Not at hall
    have hstrict : 4 * C_box * ∑ r : Fin m, E_box r <
        ∑ k : (∀ r : Fin m, Fin (n r)), (∑ r : Fin m, ((k r).1 : ℝ)) * ‖Q k v‖ ^ 2 := by
      have hv_pos : 0 < ‖v‖ ^ 2 := by
        have : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        positivity
      have hterm_le : ∀ k : (∀ r : Fin m, Fin (n r)),
          (4 * C_box * ∑ r : Fin m, E_box r) * ‖Q k v‖ ^ 2 ≤
            (∑ r : Fin m, ((k r).1 : ℝ)) * ‖Q k v‖ ^ 2 * ‖v‖ ^ 2 := by
        intro k
        by_cases hqk : Q k v = 0
        · simp [hqk]
        · have hk := hall k hqk
          have hnn : 0 ≤ ‖Q k v‖ ^ 2 := sq_nonneg _
          nlinarith
      have hne_exists : ∃ k : (∀ r : Fin m, Fin (n r)), Q k v ≠ 0 := by
        by_contra h0; push Not at h0
        have := hQ_norm_sum
        simp [h0] at this
        exact hv_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp this.symm))
      obtain ⟨k₀, hk₀⟩ := hne_exists
      have hlt₀ : (4 * C_box * ∑ r : Fin m, E_box r) * ‖Q k₀ v‖ ^ 2 <
          (∑ r : Fin m, ((k₀ r).1 : ℝ)) * ‖Q k₀ v‖ ^ 2 * ‖v‖ ^ 2 := by
        have hk := hall k₀ hk₀
        have hpos₀ : 0 < ‖Q k₀ v‖ ^ 2 := by
          have : 0 < ‖Q k₀ v‖ := norm_pos_iff.mpr hk₀; positivity
        nlinarith
      have hsum_lt := Finset.sum_lt_sum (fun k _ => hterm_le k) ⟨k₀, Finset.mem_univ k₀, hlt₀⟩
      rw [← Finset.mul_sum, hQ_norm_sum, ← Finset.sum_mul] at hsum_lt
      nlinarith
    linarith
  obtain ⟨k_star, hQk_ne, hQk_bd⟩ := hex_k
  have hQ_in_V : ∀ r : Fin m, Q k_star v ∈ VBlock N (B r) (k_star r).1 := by
    intro r
    have hmem := hQ_mem_W k_star r
    unfold WBlock at hmem
    by_cases h0 : (k_star r).1 = 0
    · simp only [h0, ite_true] at hmem; rwa [h0]
    · simp only [h0, ite_false] at hmem; exact hmem.1
  obtain ⟨S, w, hw_ne, hw_top, hS_all, _⟩ :=
    sym_pick_blocks N n B hdisj k_star hQk_ne (hQ_top k_star) hQ_in_V m le_rfl
  refine ⟨S, w, hw_ne, hw_top, fun r => (hS_all r).2, ?_⟩
  have hcard_le : ((∑ r : Fin m, (S r).card : ℕ) : ℝ) ≤ ∑ r : Fin m, ((k_star r).1 : ℝ) := by
    push_cast
    exact Finset.sum_le_sum fun r _ => by exact_mod_cast (hS_all r).1
  exact le_trans (mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)) hQk_bd

end BlockDecomp

end FerroPermCmp
