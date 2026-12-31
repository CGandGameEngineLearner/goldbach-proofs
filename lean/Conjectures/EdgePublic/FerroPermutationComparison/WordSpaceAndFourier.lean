import Conjectures.EdgePublic.FerroPermutationComparison.PolyTailBound

namespace FerroPermCmp

open Finset BigOperators

section JointEigenspace

noncomputable def swapFormOp {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (x y : X) :
    ESpace (Word X N) →ₗ[ℝ] ESpace (Word X N) :=
  (1 / 2 : ℝ) • (LinearMap.id - actOp X N (Equiv.swap x y))

lemma swapFormOp_isSymmetric {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (x y : X) :
    (swapFormOp N x y).IsSymmetric := by
  intro u v
  simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    inner_smul_right, inner_smul_left, conj_trivial, inner_sub_right, inner_sub_left]
  rw [actOp_adjoint, Equiv.swap_inv]

lemma inner_swapFormOp_eq_hForm {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (x y : X)
    (v : ESpace (Word X N)) :
    inner ℝ v (swapFormOp N x y v) = hForm (wordAction X N) x y v.ofLp := by
  rw [hForm_eq_half_sub]
  simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    inner_smul_right, inner_sub_right, inner_eq_sum, actOp_apply, wordAction, Equiv.swap_inv]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro w _
  change v.ofLp w * v.ofLp w - v.ofLp w * v.ofLp (w ∘ ⇑(Equiv.swap x y)) =
    v.ofLp w * (v.ofLp w - v.ofLp (w ∘ ⇑(Equiv.swap x y)))
  ring

lemma swapFormOp_comm_T_op {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (x y : X)
    (a b : Fin N) (v : ESpace (Word X N)) :
    swapFormOp N x y (T_op X N a b v) = T_op X N a b (swapFormOp N x y v) := by
  simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub]
  rw [T_op_comm_actOp]

lemma swapFormOp_comm_actOp_conj {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (x y : X)
    (σ : Equiv.Perm X) (v : ESpace (Word X N)) :
    swapFormOp N (σ x) (σ y) (actOp X N σ v) = actOp X N σ (swapFormOp N x y v) := by
  simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub]
  congr 2
  rw [← actOp_mul, ← actOp_mul]
  congr 1; congr 1
  refine Equiv.ext fun t => ?_
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases h1 : t = x
  · subst h1; simp
  · by_cases h2 : t = y
    · subst h2; simp
    · have h3 : σ t ≠ σ x := fun h => h1 (σ.injective h)
      have h4 : σ t ≠ σ y := fun h => h2 (σ.injective h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]

noncomputable def HPermOp (l : ℕ) :
    ESpace (Word (Torus l) ((l + 3) ^ 3)) →ₗ[ℝ] ESpace (Word (Torus l) ((l + 3) ^ 3)) :=
  ∑ e : Torus l × Fin 3, swapFormOp ((l + 3) ^ 3) e.1 (edgeTip e.1 e.2)

noncomputable def KFullOp (l : ℕ) :
    ESpace (Word (Torus l) ((l + 3) ^ 3)) →ₗ[ℝ] ESpace (Word (Torus l) ((l + 3) ^ 3)) :=
  ∑ x : Torus l, ∑ y : Torus l, swapFormOp ((l + 3) ^ 3) x y

lemma HPermOp_isSymmetric (l : ℕ) : (HPermOp l).IsSymmetric := by
  intro u v
  simp only [HPermOp, LinearMap.sum_apply, inner_sum, sum_inner]
  apply Finset.sum_congr rfl; intro e _
  exact swapFormOp_isSymmetric _ _ _ u v

lemma KFullOp_isSymmetric (l : ℕ) : (KFullOp l).IsSymmetric := by
  intro u v
  simp only [KFullOp, LinearMap.sum_apply, inner_sum, sum_inner]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  exact swapFormOp_isSymmetric _ _ _ u v

lemma inner_HPermOp_eq_torusEnergy (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    inner ℝ v (HPermOp l v) = torusEnergy l v := by
  unfold HPermOp torusEnergy
  simp only [LinearMap.sum_apply, inner_sum]
  apply Finset.sum_congr rfl; intro e _
  exact inner_swapFormOp_eq_hForm _ _ _ v

lemma inner_KFullOp_eq_sum_hForm (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    inner ℝ v (KFullOp l v) =
      ∑ x : Torus l, ∑ y : Torus l, hForm (wordAction (Torus l) ((l + 3) ^ 3)) x y v.ofLp := by
  unfold KFullOp
  simp only [LinearMap.sum_apply, inner_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  exact inner_swapFormOp_eq_hForm _ _ _ v

lemma KFullOp_comm_actOp (l : ℕ) (σ : Equiv.Perm (Torus l))
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    KFullOp l (actOp (Torus l) ((l + 3) ^ 3) σ v) =
      actOp (Torus l) ((l + 3) ^ 3) σ (KFullOp l v) := by
  unfold KFullOp
  simp only [LinearMap.sum_apply, map_sum]
  symm
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  refine Fintype.sum_equiv σ _ _ fun y => ?_
  exact (swapFormOp_comm_actOp_conj _ x y σ v).symm

lemma KFullOp_comm_HPermOp (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    KFullOp l (HPermOp l v) = HPermOp l (KFullOp l v) := by
  unfold HPermOp
  simp only [LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl; intro e _
  simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub]
  rw [KFullOp_comm_actOp]

lemma HPermOp_comm_T_op (l : ℕ) (a b : Fin ((l + 3) ^ 3))
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    HPermOp l (T_op (Torus l) ((l + 3) ^ 3) a b v) =
      T_op (Torus l) ((l + 3) ^ 3) a b (HPermOp l v) := by
  unfold HPermOp
  simp only [LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl; intro e _
  exact swapFormOp_comm_T_op _ _ _ a b v

lemma KFullOp_comm_T_op (l : ℕ) (a b : Fin ((l + 3) ^ 3))
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    KFullOp l (T_op (Torus l) ((l + 3) ^ 3) a b v) =
      T_op (Torus l) ((l + 3) ^ 3) a b (KFullOp l v) := by
  unfold KFullOp
  simp only [LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  exact swapFormOp_comm_T_op _ _ _ a b v

private noncomputable def weightProj (l : ℕ) (nu : Fin ((l + 3) ^ 3) → ℕ) :
    ESpace (Word (Torus l) ((l + 3) ^ 3)) →ₗ[ℝ] ESpace (Word (Torus l) ((l + 3) ^ 3)) where
  toFun v := toE fun w => if colorCount w = nu then v.ofLp w else 0
  map_add' v₁ v₂ := by
    ext w; simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    ext w; simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]; split_ifs <;> ring

private lemma weightProj_comm_actOp (l : ℕ) (nu : Fin ((l + 3) ^ 3) → ℕ)
    (σ : Equiv.Perm (Torus l)) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    weightProj l nu (actOp (Torus l) ((l + 3) ^ 3) σ v) =
      actOp (Torus l) ((l + 3) ^ 3) σ (weightProj l nu v) := by
  ext w
  simp only [weightProj, LinearMap.coe_mk, AddHom.coe_mk, actOp_apply, toE, WithLp.ofLp_toLp]
  have hcc : colorCount (w ∘ ⇑σ) = colorCount w := funext fun a => colorCount_comp_perm w σ a
  rw [hcc]

private lemma weightProj_comm_HPermOp (l : ℕ) (nu : Fin ((l + 3) ^ 3) → ℕ)
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    HPermOp l (weightProj l nu v) = weightProj l nu (HPermOp l v) := by
  unfold HPermOp
  simp only [LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl; intro e _
  simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub]
  rw [weightProj_comm_actOp]

private lemma weightProj_comm_KFullOp (l : ℕ) (nu : Fin ((l + 3) ^ 3) → ℕ)
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    KFullOp l (weightProj l nu v) = weightProj l nu (KFullOp l v) := by
  unfold KFullOp
  simp only [LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub]
  rw [weightProj_comm_actOp]

lemma exists_topVec_in_joint_eigenspace (l : ℕ) (E κ : ℝ)
    {u : ESpace (Word (Torus l) ((l + 3) ^ 3))} (hu_ne : u ≠ 0)
    (huH : HPermOp l u = E • u) (huK : KFullOp l u = κ • u) :
    ∃ (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) (nu : Fin ((l + 3) ^ 3) → ℕ),
      v ≠ 0 ∧ HPermOp l v = E • v ∧ KFullOp l v = κ • v ∧
      IsTopVec (Torus l) ((l + 3) ^ 3) v nu := by
  classical
  let N := (l + 3) ^ 3
  let Good : Finset (Fin N → Fin (N + 1)) :=
    Finset.univ.filter fun f =>
      ∃ v : ESpace (Word (Torus l) N), v ≠ 0 ∧ HPermOp l v = E • v ∧ KFullOp l v = κ • v ∧
        v ∈ WeightSpace (Torus l) N (fun a => (f a).1)
  have hGood_ne : Good.Nonempty := by
    have hex_w : ∃ w₀ : Word (Torus l) N, u.ofLp w₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hu_ne (by ext w; exact h0 w)
    obtain ⟨w₀, hw₀⟩ := hex_w
    let nu₀ := colorCount w₀
    have hnu₀_lt : ∀ a : Fin N, nu₀ a < N + 1 := by
      intro a
      have h1 : nu₀ a ≤ Fintype.card (Torus l) := Finset.card_le_univ _
      have hcard : Fintype.card (Torus l) = N := by simp [Torus, N]
      omega
    let f₀ : Fin N → Fin (N + 1) := fun a => ⟨nu₀ a, hnu₀_lt a⟩
    refine ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, weightProj l nu₀ u, ?_, ?_, ?_, ?_⟩⟩
    · intro h0
      have := congr_arg (fun x => x.ofLp w₀) h0
      simp [weightProj, toE, nu₀] at this
      exact hw₀ this
    · rw [weightProj_comm_HPermOp, huH, map_smul]
    · rw [weightProj_comm_KFullOp, huK, map_smul]
    · intro w hw
      have hne : colorCount w ≠ nu₀ := hw
      simp [weightProj, toE, hne]
  let score : (Fin N → Fin (N + 1)) → ℕ := fun f => ∑ a : Fin N, (f a).1 * (N + 1) ^ (N - 1 - a.1)
  obtain ⟨f_max, hf_mem, hf_max⟩ := Finset.exists_max_image Good score hGood_ne
  obtain ⟨v, hv_ne, hvH, hvK, hvW⟩ := (Finset.mem_filter.mp hf_mem).2
  refine ⟨v, fun a => (f_max a).1, hv_ne, hvH, hvK, hvW, ?_⟩
  intro a b hab
  by_contra hT_ne
  let wv := T_op (Torus l) N a b v
  have hwvH : HPermOp l wv = E • wv := by dsimp [wv]; rw [HPermOp_comm_T_op, hvH, map_smul]
  have hwvK : KFullOp l wv = κ • wv := by dsimp [wv]; rw [KFullOp_comm_T_op, hvK, map_smul]
  have hfb_pos : 1 ≤ (f_max b).1 := by
    have hex_w : ∃ w₀ : Word (Torus l) N, wv.ofLp w₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hT_ne (by ext w; exact h0 w)
    obtain ⟨w₀, hw₀⟩ := hex_w
    rw [T_op_apply] at hw₀
    have hex_x : ∃ x : Torus l, w₀ x = a ∧ v.ofLp (Function.update w₀ x b) ≠ 0 := by
      by_contra h0; push Not at h0
      apply hw₀; apply Finset.sum_eq_zero; intro x _
      split_ifs with hx
      · exact h0 x hx
      · rfl
    obtain ⟨x, _, hv_upd⟩ := hex_x
    have hcc : colorCount (Function.update w₀ x b) = fun c => (f_max c).1 := by
      by_contra hne; exact hv_upd (hvW _ hne)
    have hpos : 0 < colorCount (Function.update w₀ x b) b :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp⟩⟩
    have := congr_fun hcc b
    omega
  have hfa_lt : (f_max a).1 + 1 < N + 1 := by
    have hex_w : ∃ w₀ : Word (Torus l) N, v.ofLp w₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hv_ne (by ext w; exact h0 w)
    obtain ⟨w₀, hw₀⟩ := hex_w
    have hcc : colorCount w₀ = fun c => (f_max c).1 := by
      by_contra hne; exact hw₀ (hvW _ hne)
    have hsum : ∑ c : Fin N, (f_max c).1 = N := by
      have h1 := sum_colorCount w₀
      have hcard : Fintype.card (Torus l) = N := by simp [Torus, N]
      rw [hcard, hcc] at h1
      exact h1
    have hpair : (f_max a).1 + (f_max b).1 ≤ ∑ c : Fin N, (f_max c).1 := by
      have hsub : ({a, b} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun c : Fin N => (f_max c).1) hsub
      rw [Finset.sum_pair (ne_of_lt hab)] at hle
      exact hle
    omega
  let f' : Fin N → Fin (N + 1) := fun c =>
    if c = a then ⟨(f_max a).1 + 1, hfa_lt⟩
    else if c = b then ⟨(f_max b).1 - 1, by have := (f_max b).2; omega⟩
    else f_max c
  have hwv_W : wv ∈ WeightSpace (Torus l) N (fun c => (f' c).1) := by
    intro w hw
    rw [T_op_apply]
    apply Finset.sum_eq_zero; intro x _
    split_ifs with hx
    · apply hvW
      intro hcc
      apply hw
      funext c
      have hc_upd : colorCount (Function.update w x b) c = (f_max c).1 := congr_fun hcc c
      have hrel : ∀ c : Fin N, colorCount (Function.update w x b) c =
          if c = b then (if w x = b then colorCount w b else colorCount w b + 1)
          else if c = w x then colorCount w c - 1 else colorCount w c := by
        intro c
        unfold colorCount
        have hne_ab : a ≠ b := ne_of_lt hab
        by_cases hcb : c = b
        · subst hcb
          have hwx_ne : w x ≠ c := by rw [hx]; exact hne_ab
          simp only [ite_true, hwx_ne, ite_false]
          have hfilt : Finset.univ.filter (fun y : Torus l => Function.update w x c y = c) =
              insert x (Finset.univ.filter fun y : Torus l => w y = c) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hyx : y = x
            · subst hyx; simp
            · simp [hyx]
          have hxnot : x ∉ Finset.univ.filter (fun y : Torus l => w y = c) := by simp [hwx_ne]
          rw [hfilt, Finset.card_insert_of_notMem hxnot]
        · by_cases hca : c = w x
          · subst hca
            simp only [hcb, ite_false, ite_true]
            have hfilt : Finset.univ.filter (fun y : Torus l => Function.update w x b y = w x) =
                (Finset.univ.filter fun y : Torus l => w y = w x).erase x := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hyx : y = x
              · subst hyx; simp [Ne.symm hcb]
              · simp [hyx]
            rw [hfilt, Finset.card_erase_of_mem (by simp)]
          · simp only [hcb, hca, ite_false]
            congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hyx : y = x
            · subst hyx; simp [Ne.symm hcb, Ne.symm hca]
            · simp [Function.update_of_ne hyx]
      have hrel_c := hrel c
      rw [hc_upd] at hrel_c
      have hne_ab : a ≠ b := ne_of_lt hab
      by_cases hca : c = a
      · subst hca
        have hpos_a : 1 ≤ colorCount w c :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
        simp only [f', hne_ab, hx, ite_true, ite_false] at hrel_c ⊢
        omega
      · by_cases hcb : c = b
        · subst hcb
          have hwx_ne : w x ≠ c := by rw [hx]; exact hne_ab
          simp only [f', Ne.symm hne_ab, hwx_ne, ite_true, ite_false] at hrel_c ⊢
          omega
        · have hwx_ne : c ≠ w x := by rw [hx]; exact hca
          simp only [f', hca, hcb, hwx_ne, ite_false] at hrel_c ⊢
          omega
    · rfl
  have hf'_mem : f' ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, wv, hT_ne, hwvH, hwvK, hwv_W⟩
  have hscore_le := hf_max f' hf'_mem
  have hscore_gt : score f_max < score f' := by
    dsimp only [score]
    have hpow_lt : (N + 1) ^ (N - 1 - b.1) < (N + 1) ^ (N - 1 - a.1) := by
      apply Nat.pow_lt_pow_right (by omega)
      have := a.2; have := b.2; omega
    have hsplit : ∀ g : Fin N → Fin (N + 1),
        ∑ c : Fin N, (g c).1 * (N + 1) ^ (N - 1 - c.1) =
        (g a).1 * (N + 1) ^ (N - 1 - a.1) + (g b).1 * (N + 1) ^ (N - 1 - b.1) +
        ∑ c ∈ (Finset.univ.erase a).erase b, (g c).1 * (N + 1) ^ (N - 1 - c.1) := by
      intro g
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(ne_of_lt hab).symm, Finset.mem_univ b⟩)]
      ring
    rw [hsplit f_max, hsplit f']
    have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, (f' c).1 * (N + 1) ^ (N - 1 - c.1) =
        ∑ c ∈ (Finset.univ.erase a).erase b, (f_max c).1 * (N + 1) ^ (N - 1 - c.1) := by
      apply Finset.sum_congr rfl; intro c hc
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp [f', hca, hcb]
    rw [hrest]
    have hfa' : (f' a).1 = (f_max a).1 + 1 := by simp [f']
    have hfb' : (f' b).1 = (f_max b).1 - 1 := by simp [f', (ne_of_lt hab).symm]
    rw [hfa', hfb']
    have hsub_mul : ((f_max b).1 - 1) * (N + 1) ^ (N - 1 - b.1) + (N + 1) ^ (N - 1 - b.1) =
        (f_max b).1 * (N + 1) ^ (N - 1 - b.1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hfb_pos]
    nlinarith
  omega

end JointEigenspace

section Ty6AndFourier

lemma hAvg_nonneg {l : ℕ} {α : Type*} [Fintype α] (A : PermAction (Torus l) α)
    (z : Torus l) (v : α → ℝ) : 0 ≤ hAvg A z v :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hForm_nonneg _ _ _ _)

lemma hAvg_zero {l : ℕ} {α : Type*} [Fintype α] (A : PermAction (Torus l) α)
    (v : α → ℝ) : hAvg A 0 v = 0 := by
  unfold hAvg
  have h0 : ∑ x : Torus l, hForm A x (x + 0) v = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [add_zero]; exact hForm_self A x v
  rw [h0, mul_zero]

def torusDot {l : ℕ} (k x : Torus l) : ℝ :=
  (((k 0).val * (x 0).val + (k 1).val * (x 1).val + (k 2).val * (x 2).val : ℕ) : ℝ)

lemma torusDot_angle_add {l : ℕ} (k x y : Torus l) :
    Real.cos (2 * Real.pi * torusDot k (x + y) / ((l : ℝ) + 3)) =
      Real.cos (2 * Real.pi * (torusDot k x + torusDot k y) / ((l : ℝ) + 3)) ∧
    Real.sin (2 * Real.pi * torusDot k (x + y) / ((l : ℝ) + 3)) =
      Real.sin (2 * Real.pi * (torusDot k x + torusDot k y) / ((l : ℝ) + 3)) := by
  let R := l + 3
  have hmod : ∀ j : Fin 3, ∃ q : ℕ, (x j).val + (y j).val = (x j + y j).val + q * R := by
    intro j
    have hv : (x j + y j).val = ((x j).val + (y j).val) % R := ZMod.val_add (x j) (y j)
    refine ⟨((x j).val + (y j).val) / R, ?_⟩
    rw [hv, mul_comm]
    exact (Nat.mod_add_div _ _).symm
  obtain ⟨q0, hq0⟩ := hmod 0
  obtain ⟨q1, hq1⟩ := hmod 1
  obtain ⟨q2, hq2⟩ := hmod 2
  let Q : ℕ := (k 0).val * q0 + (k 1).val * q1 + (k 2).val * q2
  have hdiff : torusDot k x + torusDot k y = torusDot k (x + y) + (Q : ℝ) * ((l : ℝ) + 3) := by
    have hnat : ((k 0).val * (x 0).val + (k 1).val * (x 1).val + (k 2).val * (x 2).val) +
        ((k 0).val * (y 0).val + (k 1).val * (y 1).val + (k 2).val * (y 2).val) =
        ((k 0).val * ((x + y) 0).val + (k 1).val * ((x + y) 1).val + (k 2).val * ((x + y) 2).val) +
        Q * R := by
      have hm0 := congr_arg (fun t => (k 0).val * t) hq0
      have hm1 := congr_arg (fun t => (k 1).val * t) hq1
      have hm2 := congr_arg (fun t => (k 2).val * t) hq2
      change ((k 0).val * (x 0).val + (k 1).val * (x 1).val + (k 2).val * (x 2).val) +
        ((k 0).val * (y 0).val + (k 1).val * (y 1).val + (k 2).val * (y 2).val) =
        ((k 0).val * (x 0 + y 0).val + (k 1).val * (x 1 + y 1).val + (k 2).val * (x 2 + y 2).val) +
        Q * R
      dsimp only [Q]
      linarith
    unfold torusDot
    have hRcast : (R : ℝ) = (l : ℝ) + 3 := by dsimp [R]; push_cast; rfl
    have hcast : (((k 0).val * (x 0).val + (k 1).val * (x 1).val + (k 2).val * (x 2).val : ℕ) : ℝ) +
        (((k 0).val * (y 0).val + (k 1).val * (y 1).val + (k 2).val * (y 2).val : ℕ) : ℝ) =
        (((k 0).val * ((x + y) 0).val + (k 1).val * ((x + y) 1).val + (k 2).val * ((x + y) 2).val : ℕ) : ℝ) +
        (Q : ℝ) * (R : ℝ) := by exact_mod_cast hnat
    rw [hRcast] at hcast
    exact hcast
  have harg : 2 * Real.pi * (torusDot k x + torusDot k y) / ((l : ℝ) + 3) =
      2 * Real.pi * torusDot k (x + y) / ((l : ℝ) + 3) + (Q : ℤ) * (2 * Real.pi) := by
    rw [hdiff]
    have hRne : ((l : ℝ) + 3) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  rw [harg]
  exact ⟨(Real.cos_add_int_mul_two_pi _ Q).symm, (Real.sin_add_int_mul_two_pi _ Q).symm⟩

lemma torusDot_angle_neg {l : ℕ} (k x : Torus l) :
    Real.cos (2 * Real.pi * torusDot k (-x) / ((l : ℝ) + 3)) =
      Real.cos (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) ∧
    Real.sin (2 * Real.pi * torusDot k (-x) / ((l : ℝ) + 3)) =
      - Real.sin (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) := by
  have h := torusDot_angle_add k x (-x)
  have h0 : x + (-x) = 0 := add_neg_cancel x
  have hdot0 : torusDot k 0 = 0 := by simp [torusDot]
  rw [h0, hdot0] at h
  have hadd : 2 * Real.pi * (torusDot k x + torusDot k (-x)) / ((l : ℝ) + 3) =
      2 * Real.pi * torusDot k x / ((l : ℝ) + 3) + 2 * Real.pi * torusDot k (-x) / ((l : ℝ) + 3) := by ring
  rw [hadd, Real.cos_add, Real.sin_add] at h
  simp only [mul_zero, zero_div, Real.cos_zero, Real.sin_zero] at h
  have h1 : Real.cos (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) *
      Real.cos (2 * Real.pi * torusDot k (-x) / ((l : ℝ) + 3)) -
      Real.sin (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) *
      Real.sin (2 * Real.pi * torusDot k (-x) / ((l : ℝ) + 3)) = 1 := h.1.symm
  have h2 : Real.sin (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) *
      Real.cos (2 * Real.pi * torusDot k (-x) / ((l : ℝ) + 3)) +
      Real.cos (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) *
      Real.sin (2 * Real.pi * torusDot k (-x) / ((l : ℝ) + 3)) = 0 := h.2.symm
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * torusDot k x / ((l : ℝ) + 3))
  constructor
  · linear_combination Real.cos (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) * h1 +
      Real.sin (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) * h2 -
      Real.cos (2 * Real.pi * torusDot k (-x) / ((l : ℝ) + 3)) * hcs
  · linear_combination -Real.sin (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) * h1 +
      Real.cos (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) * h2 -
      Real.sin (2 * Real.pi * torusDot k (-x) / ((l : ℝ) + 3)) * hcs

lemma torus_cos_orth (l : ℕ) (y : Torus l) :
    ∑ k : Torus l, Real.cos (2 * Real.pi * torusDot k y / ((l : ℝ) + 3)) =
      if y = 0 then (((l + 3) ^ 3 : ℕ) : ℝ) else 0 := by
  let R := l + 3
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have h1d : ∀ a : ZMod R,
      ∑ m : ZMod R, Complex.exp (2 * Real.pi * Complex.I * ((m.val * a.val : ℕ) : ℝ) / (R : ℝ)) =
      if a = 0 then (R : ℂ) else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp only [ZMod.val_zero, mul_zero, Nat.cast_zero, Complex.ofReal_zero, zero_div,
        Complex.exp_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
        ite_true]
    · simp only [ha, ite_false]
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a.val : ℝ) / (R : ℝ))
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hreal : ((a.val : ℝ) / (R : ℝ) : ℂ) = (n : ℂ) := by
          have h2 : (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℝ) / (R : ℝ) : ℂ) =
              (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
            push_cast at hn ⊢
            linear_combination hn
          exact mul_left_cancel₀ (by simp [hpi, hI]) h2
        have hrealR : (a.val : ℝ) / (R : ℝ) = (n : ℝ) := by exact_mod_cast hreal
        have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha (ZMod.val_injective R (h0.trans ZMod.val_zero.symm))
        have ha_lt : a.val < R := ZMod.val_lt a
        have hgt0 : (0 : ℝ) < (n : ℝ) := by rw [← hrealR]; positivity
        have hlt1 : (n : ℝ) < 1 := by
          rw [← hrealR, div_lt_one hR_pos]; exact_mod_cast ha_lt
        have hn1 : (0 : ℤ) < n := by exact_mod_cast hgt0
        have hn2 : n < (1 : ℤ) := by exact_mod_cast hlt1
        omega
      have hζ_pow : ζ ^ R = 1 := by
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        have harg : (R : ℂ) * (2 * Real.pi * Complex.I * (a.val : ℝ) / (R : ℝ)) =
            (a.val : ℤ) * (2 * Real.pi * Complex.I) := by
          have hRne : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h1 : (R : ℂ) * (2 * Real.pi * Complex.I * (a.val : ℂ) / (R : ℂ)) =
              2 * Real.pi * Complex.I * (a.val : ℂ) := by
            rw [mul_div_cancel₀ _ hRne]
          push_cast at h1 ⊢
          rw [h1]; ring
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I a.val
      have hsum_eq : ∑ m : ZMod R, Complex.exp (2 * Real.pi * Complex.I * ((m.val * a.val : ℕ) : ℝ) / (R : ℝ)) =
          ∑ m ∈ Finset.range R, ζ ^ m := by
        refine Finset.sum_bij (fun m _ => m.val) (fun m _ => Finset.mem_range.mpr (ZMod.val_lt m))
          (fun _ _ _ _ h => ZMod.val_injective R h)
          (fun m hm => ⟨(m : ZMod R), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩) ?_
        intro m _
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hsum_eq, geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
  have hcomplex : ∑ k : Torus l, Complex.exp (2 * Real.pi * Complex.I * torusDot k y / ((l : ℝ) + 3)) =
      if y = 0 then ((((l + 3) ^ 3 : ℕ) : ℝ) : ℂ) else 0 := by
    let e3 : Torus l ≃ ZMod R × ZMod R × ZMod R :=
      { toFun := fun k => (k 0, k 1, k 2)
        invFun := fun p j => match j with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
        left_inv := fun k => funext fun j => by fin_cases j <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hrew : ∑ k : Torus l, Complex.exp (2 * Real.pi * Complex.I * torusDot k y / ((l : ℝ) + 3)) =
        (∑ m0 : ZMod R, Complex.exp (2 * Real.pi * Complex.I * ((m0.val * (y 0).val : ℕ) : ℝ) / (R : ℝ))) *
        (∑ m1 : ZMod R, Complex.exp (2 * Real.pi * Complex.I * ((m1.val * (y 1).val : ℕ) : ℝ) / (R : ℝ))) *
        (∑ m2 : ZMod R, Complex.exp (2 * Real.pi * Complex.I * ((m2.val * (y 2).val : ℕ) : ℝ) / (R : ℝ))) := by
      have h1 : ∑ k : Torus l, Complex.exp (2 * Real.pi * Complex.I * torusDot k y / ((l : ℝ) + 3)) =
          ∑ p : ZMod R × ZMod R × ZMod R,
            Complex.exp (2 * Real.pi * Complex.I * ((p.1.val * (y 0).val : ℕ) : ℝ) / (R : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((p.2.1.val * (y 1).val : ℕ) : ℝ) / (R : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((p.2.2.val * (y 2).val : ℕ) : ℝ) / (R : ℝ)) := by
        refine Fintype.sum_equiv e3 _ _ fun k => ?_
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp only [e3, Equiv.coe_fn_mk, torusDot]
        have hRc : ((l : ℂ) + 3) = (R : ℂ) := by dsimp [R]; push_cast; ring
        push_cast
        rw [hRc]
        ring
      rw [h1, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hrew, h1d (y 0), h1d (y 1), h1d (y 2)]
    by_cases hy : y = 0
    · subst hy; simp [R, pow_three, mul_assoc]
    · simp only [hy, ite_false]
      have hex : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 2 ≠ 0 := by
        by_contra h0; push Not at h0
        apply hy; funext j; fin_cases j <;> [exact h0.1; exact h0.2.1; exact h0.2.2]
      rcases hex with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2]
  have hre := congr_arg Complex.re hcomplex
  rw [Complex.re_sum] at hre
  have hterm_re : ∀ k : Torus l,
      (Complex.exp (2 * Real.pi * Complex.I * torusDot k y / ((l : ℝ) + 3))).re =
      Real.cos (2 * Real.pi * torusDot k y / ((l : ℝ) + 3)) := by
    intro k
    have harg : (2 * Real.pi * Complex.I * torusDot k y / ((l : ℝ) + 3) : ℂ) =
        ((2 * Real.pi * torusDot k y / ((l : ℝ) + 3) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
    ring
  simp_rw [hterm_re] at hre
  rw [hre]
  split_ifs
  · exact Complex.ofReal_re _
  · exact Complex.zero_re

lemma posDef_fourier_rep {l : ℕ} {α : Type*} [Fintype α] (g : Torus l → ESpace α) :
    ∃ c : Torus l → ℝ, (∀ k, 0 ≤ c k) ∧
      ∀ z : Torus l,
        ((((l + 3) ^ 3 : ℕ) : ℝ))⁻¹ * ∑ x : Torus l, inner ℝ (g x) (g (x + z)) =
          ∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) := by
  let N := (l + 3) ^ 3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by positivity : 0 < (l + 3) ^ 3)
  let cF : Torus l → ESpace α := fun k =>
    ∑ x : Torus l, Real.cos (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) • g x
  let sF : Torus l → ESpace α := fun k =>
    ∑ x : Torus l, Real.sin (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) • g x
  let c : Torus l → ℝ := fun k => (((N : ℝ) ^ 2)⁻¹) * (‖cF k‖ ^ 2 + ‖sF k‖ ^ 2)
  refine ⟨c, fun k => by positivity, fun z => ?_⟩
  have hnorm_sum : ∀ k : Torus l,
      ‖cF k‖ ^ 2 + ‖sF k‖ ^ 2 =
      ∑ x : Torus l, ∑ y : Torus l,
        Real.cos (2 * Real.pi * torusDot k (y - x) / ((l : ℝ) + 3)) * inner ℝ (g x) (g y) := by
    intro k
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [cF, sF, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    have hcos_sub : Real.cos (2 * Real.pi * torusDot k (y - x) / ((l : ℝ) + 3)) =
        Real.cos (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) *
          Real.cos (2 * Real.pi * torusDot k y / ((l : ℝ) + 3)) +
        Real.sin (2 * Real.pi * torusDot k x / ((l : ℝ) + 3)) *
          Real.sin (2 * Real.pi * torusDot k y / ((l : ℝ) + 3)) := by
      rw [sub_eq_add_neg, (torusDot_angle_add k y (-x)).1]
      have harg : 2 * Real.pi * (torusDot k y + torusDot k (-x)) / ((l : ℝ) + 3) =
          2 * Real.pi * torusDot k y / ((l : ℝ) + 3) + 2 * Real.pi * torusDot k (-x) / ((l : ℝ) + 3) := by ring
      rw [harg, Real.cos_add, (torusDot_angle_neg k x).1, (torusDot_angle_neg k x).2]
      ring
    rw [hcos_sub, real_inner_comm (g y) (g x)]; ring
  have hprod_cos : ∀ (x y : Torus l),
      ∑ k : Torus l, Real.cos (2 * Real.pi * torusDot k (y - x) / ((l : ℝ) + 3)) *
          Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
        ((N : ℝ) / 2) * ((if y = x + z then 1 else 0) + (if y = x - z then 1 else 0)) := by
    intro x y
    have hpt : ∀ k : Torus l,
        Real.cos (2 * Real.pi * torusDot k (y - x) / ((l : ℝ) + 3)) *
          Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
        (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * torusDot k (y - x - z) / ((l : ℝ) + 3)) +
          Real.cos (2 * Real.pi * torusDot k (y - x + z) / ((l : ℝ) + 3))) := by
      intro k
      have h1 := (torusDot_angle_add k (y - x) (-z)).1
      have h2 := (torusDot_angle_add k (y - x) z).1
      rw [← sub_eq_add_neg] at h1
      rw [h1, h2]
      have ha1 : 2 * Real.pi * (torusDot k (y - x) + torusDot k (-z)) / ((l : ℝ) + 3) =
          2 * Real.pi * torusDot k (y - x) / ((l : ℝ) + 3) + 2 * Real.pi * torusDot k (-z) / ((l : ℝ) + 3) := by ring
      have ha2 : 2 * Real.pi * (torusDot k (y - x) + torusDot k z) / ((l : ℝ) + 3) =
          2 * Real.pi * torusDot k (y - x) / ((l : ℝ) + 3) + 2 * Real.pi * torusDot k z / ((l : ℝ) + 3) := by ring
      rw [ha1, ha2, Real.cos_add, Real.cos_add, (torusDot_angle_neg k z).1, (torusDot_angle_neg k z).2]
      ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, torus_cos_orth]
    have hiff1 : (y - x - z = 0) ↔ (y = x + z) := by
      constructor
      · intro h; exact sub_eq_zero.mp (by rw [sub_sub] at h; exact h)
      · intro h; rw [h]; abel
    have hiff2 : (y - x + z = 0) ↔ (y = x - z) := by
      constructor
      · intro h; calc y = (y - x + z) + (x - z) := by abel
          _ = x - z := by rw [h, zero_add]
      · intro h; rw [h]; abel
    simp only [hiff1, hiff2]
    split_ifs <;> ring
  have hrhs : ∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
      (((N : ℝ) ^ 2)⁻¹) * ∑ x : Torus l, ∑ y : Torus l,
        (((N : ℝ) / 2) * ((if y = x + z then 1 else 0) + (if y = x - z then 1 else 0))) *
          inner ℝ (g x) (g y) := by
    have h1 : ∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
        (((N : ℝ) ^ 2)⁻¹) * ∑ k : Torus l, ∑ x : Torus l, ∑ y : Torus l,
          (Real.cos (2 * Real.pi * torusDot k (y - x) / ((l : ℝ) + 3)) *
            Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3))) * inner ℝ (g x) (g y) := by
      simp_rw [c, hnorm_sum, mul_assoc, ← Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y _; ring
    rw [h1]; congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [← Finset.sum_mul, hprod_cos x y]
  rw [hrhs]
  have hshift : ∑ x : Torus l, inner ℝ (g x) (g (x - z)) = ∑ x : Torus l, inner ℝ (g x) (g (x + z)) := by
    refine Fintype.sum_equiv (Equiv.subRight z) _ _ fun x => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
    exact real_inner_comm (g (x - z)) (g x)
  have heval : ∑ x : Torus l, ∑ y : Torus l,
      (((N : ℝ) / 2) * ((if y = x + z then 1 else 0) + (if y = x - z then 1 else 0))) *
        inner ℝ (g x) (g y) =
      (N : ℝ) * ∑ x : Torus l, inner ℝ (g x) (g (x + z)) := by
    have hinner : ∀ x : Torus l, ∑ y : Torus l,
        (((N : ℝ) / 2) * ((if y = x + z then 1 else 0) + (if y = x - z then 1 else 0))) *
          inner ℝ (g x) (g y) =
        ((N : ℝ) / 2) * (inner ℝ (g x) (g (x + z)) + inner ℝ (g x) (g (x - z))) := by
      intro x
      have h1 : ∀ y : Torus l,
          (((N : ℝ) / 2) * ((if y = x + z then 1 else 0) + (if y = x - z then 1 else 0))) *
            inner ℝ (g x) (g y) =
          ((N : ℝ) / 2) * ((if y = x + z then inner ℝ (g x) (g y) else 0) +
            (if y = x - z then inner ℝ (g x) (g y) else 0)) := by
        intro y; split_ifs <;> ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, hshift]
    ring
  rw [heval]
  dsimp only [N]
  field_simp

private noncomputable def eShift {l : ℕ} (i a : Fin ((l + 3) ^ 3)) (x : Torus l)
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) : ESpace (Word (Torus l) ((l + 3) ^ 3)) :=
  toE fun w => if w x = i then v.ofLp (Function.update w x a) else 0

private lemma ty6_m_avg (l : ℕ)
    {v : ESpace (Word (Torus l) ((l + 3) ^ 3))} {nu : Fin ((l + 3) ^ 3) → ℕ}
    (hv_W : v ∈ WeightSpace (Torus l) ((l + 3) ^ 3) nu) :
    let N := (l + 3) ^ 3
    let z0 : Fin N := ⟨0, by positivity⟩
    (((N - nu z0 : ℕ) : ℝ) / (N : ℝ)) * ‖v‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ x : Torus l, ∑ w : Word (Torus l) N,
        (if w x = z0 then 0 else (v.ofLp w) ^ 2) := by
  intro N z0
  rw [Finset.sum_comm, norm_sq_eq_sum, div_eq_inv_mul, mul_assoc, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro w _
  by_cases hcc : colorCount w = nu
  · have hsum_x : ∑ x : Torus l, (if w x = z0 then (0 : ℝ) else (v.ofLp w) ^ 2) =
        ((N - nu z0 : ℕ) : ℝ) * (v.ofLp w) ^ 2 := by
      rw [← Finset.sum_filter_not_add_sum_filter (s := Finset.univ) (p := fun x : Torus l => w x = z0)]
      have h1 : ∑ x ∈ Finset.univ.filter (fun x : Torus l => w x = z0),
          (if w x = z0 then (0 : ℝ) else (v.ofLp w) ^ 2) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      have h2 : ∑ x ∈ Finset.univ.filter (fun x : Torus l => ¬ w x = z0),
          (if w x = z0 then (0 : ℝ) else (v.ofLp w) ^ 2) =
          ((Finset.univ.filter (fun x : Torus l => ¬ w x = z0)).card : ℝ) * (v.ofLp w) ^ 2 := by
        have hc : ∀ x ∈ Finset.univ.filter (fun x : Torus l => ¬ w x = z0),
            (if w x = z0 then (0 : ℝ) else (v.ofLp w) ^ 2) = (v.ofLp w) ^ 2 :=
          fun x hx => by simp [(Finset.mem_filter.mp hx).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      rw [h1, add_zero, h2]
      congr 1
      have hcard : (Finset.univ.filter fun x : Torus l => ¬ w x = z0).card = N - nu z0 := by
        have hdisj : Disjoint (Finset.univ.filter fun x : Torus l => w x = z0)
            (Finset.univ.filter fun x : Torus l => ¬ w x = z0) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : (Finset.univ.filter fun x : Torus l => w x = z0) ∪
            (Finset.univ.filter fun x : Torus l => ¬ w x = z0) = Finset.univ := by
          ext x; simp [em]
        have htot : (Finset.univ.filter fun x : Torus l => w x = z0).card +
            (Finset.univ.filter fun x : Torus l => ¬ w x = z0).card = N := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
          simp [Torus, N]
        have hcz : (Finset.univ.filter fun x : Torus l => w x = z0).card = nu z0 := by
          simpa [colorCount] using congr_fun hcc z0
        omega
      exact_mod_cast hcard
    exact hsum_x.symm
  · have hv0 : v.ofLp w = 0 := hv_W w hcc
    simp [hv0]

private lemma ty6_d_avg (l : ℕ)
    {v : ESpace (Word (Torus l) ((l + 3) ^ 3))} {nu : Fin ((l + 3) ^ 3) → ℕ}
    (hv_W : v ∈ WeightSpace (Torus l) ((l + 3) ^ 3) nu) :
    let N : ℕ := (l + 3) ^ 3
    (d_weight nu / (N : ℝ)) * ‖v‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ x : Torus l, ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
        inner ℝ (eShift i a x v) (eShift i a x v) := by
  intro N
  have hterm : ∀ x : Torus l,
      ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
        inner ℝ (eShift i a x v) (eShift i a x v) =
      ∑ w : Word (Torus l) N, ((w x).1 : ℝ) * (v.ofLp w) ^ 2 := by
    intro x
    have hia : ∀ (i a : Fin N), inner ℝ (eShift i a x v) (eShift i a x v) =
        ∑ w : Word (Torus l) N, if w x = a then (v.ofLp w) ^ 2 else 0 := by
      intro i a
      rw [inner_eq_sum]
      simp only [eShift, toE, WithLp.ofLp_toLp]
      have hL_f : ∑ w : Word (Torus l) N,
          (if w x = i then v.ofLp (Function.update w x a) else 0) *
            (if w x = i then v.ofLp (Function.update w x a) else 0) =
          ∑ w ∈ Finset.univ.filter (fun w : Word (Torus l) N => w x = i),
            (v.ofLp (Function.update w x a)) ^ 2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro w _
        split_ifs <;> ring
      rw [hL_f, ← Finset.sum_filter]
      refine Finset.sum_bij (fun w _ => Function.update w x a) ?_ ?_ ?_ ?_
      · intro w _; simp
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        funext y
        by_cases hy : y = x
        · rw [hy, h1, h2]
        · have := congr_fun heq y; simpa [Function.update_of_ne hy] using this
      · intro w' hw'
        have hwa := (Finset.mem_filter.mp hw').2
        refine ⟨Function.update w' x i, by simp, ?_⟩
        funext y
        by_cases hy : y = x
        · simp [hy, hwa]
        · simp [Function.update_of_ne hy]
      · intro _ _; rfl
    simp_rw [hia]
    have hfilt : ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
        ∑ w : Word (Torus l) N, (if w x = a then (v.ofLp w) ^ 2 else 0) =
        ∑ w : Word (Torus l) N, ∑ i : Fin N, ∑ a : Fin N,
          if i < a ∧ w x = a then (v.ofLp w) ^ 2 else 0 := by
      have h1 : ∀ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
          ∑ w : Word (Torus l) N, (if w x = a then (v.ofLp w) ^ 2 else 0) =
          ∑ w : Word (Torus l) N, ∑ a : Fin N, if i < a ∧ w x = a then (v.ofLp w) ^ 2 else 0 := by
        intro i; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro a _
        split_ifs <;> simp_all
      simp_rw [h1]; exact Finset.sum_comm
    rw [hfilt]
    apply Finset.sum_congr rfl; intro w _
    have hinner : ∑ i : Fin N, ∑ a : Fin N, (if i < a ∧ w x = a then (v.ofLp w) ^ 2 else 0) =
        ∑ i : Fin N, if i < w x then (v.ofLp w) ^ 2 else 0 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single (w x)]
      · simp
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun i : Fin N => i < w x).card = (w x).1 := by
      rw [← Finset.card_range (w x).1]
      refine Finset.card_bij (fun (i : Fin N) _ => i.1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        have hk' : k < (w x).1 := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_trans hk' (w x).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
    rw [hcard]
  simp_rw [hterm]
  rw [Finset.sum_comm, norm_sq_eq_sum, div_eq_inv_mul, mul_assoc, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro w _
  by_cases hcc : colorCount w = nu
  · have hsum_x : ∑ x : Torus l, ((w x).1 : ℝ) * (v.ofLp w) ^ 2 = d_weight nu * (v.ofLp w) ^ 2 := by
      rw [← Finset.sum_mul]
      congr 1
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Torus l)))
        (t := Finset.univ) (g := w) (f := fun x : Torus l => ((w x).1 : ℝ))
        (fun _ _ => Finset.mem_univ _)).symm
      rw [hfib]
      unfold d_weight
      apply Finset.sum_congr rfl; intro a _
      have hc : ∀ x ∈ Finset.univ.filter (fun x : Torus l => w x = a), ((w x).1 : ℝ) = (a.1 : ℝ) :=
        fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hca : (Finset.univ.filter fun x : Torus l => w x = a).card = nu a := by
        simpa [colorCount] using congr_fun hcc a
      rw [hca]
    exact hsum_x.symm
  · simp [hv_W w hcc]

private lemma ty6_pair_nonzero (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3)))
    {x y : Torus l} (hxy : x ≠ y) :
    let N := (l + 3) ^ 3
    let z0 : Fin N := ⟨0, by positivity⟩
    let gn : Torus l → ESpace (Word (Torus l) N) := fun t => toE fun w => if w t = z0 then 0 else v.ofLp w
    let ga : Fin N → Torus l → ESpace (Word (Torus l) N) := fun a t => toE fun w => if w t = a then v.ofLp w else 0
    hForm (wordAction (Torus l) N) x y v.ofLp =
      (1 / 2 : ℝ) * (∑ w : Word (Torus l) N,
          ((if w x = z0 then 0 else (v.ofLp w) ^ 2) + (if w y = z0 then 0 else (v.ofLp w) ^ 2))) -
      ((1 / 2 : ℝ) * (inner ℝ (gn x) (gn y) + ∑ a ∈ Finset.univ.erase z0, inner ℝ (ga a x) (ga a y)) +
       ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
          inner ℝ (eShift i a x v) (eShift i a y v)) := by
  intro N z0 gn ga
  have hdiag_diff :
      (1 / 2 : ℝ) * (∑ w : Word (Torus l) N,
          ((if w x = z0 then 0 else (v.ofLp w) ^ 2) + (if w y = z0 then 0 else (v.ofLp w) ^ 2))) -
      (1 / 2 : ℝ) * (inner ℝ (gn x) (gn y) + ∑ a ∈ Finset.univ.erase z0, inner ℝ (ga a x) (ga a y)) =
      (1 / 2 : ℝ) * ∑ w : Word (Torus l) N, if w x = w y then 0 else (v.ofLp w) ^ 2 := by
    simp_rw [inner_eq_sum]
    simp only [gn, ga, toE, WithLp.ofLp_toLp]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro w _
    have hsum_a : ∑ a ∈ Finset.univ.erase z0,
        (if w x = a then v.ofLp w else 0) * (if w y = a then v.ofLp w else 0) =
        if w x = w y ∧ w x ≠ z0 then (v.ofLp w) ^ 2 else 0 := by
      by_cases hcond : w x = w y ∧ w x ≠ z0
      · rw [ite_eq_left_iff.mpr fun h => absurd hcond h, Finset.sum_eq_single (w x)]
        · rw [ite_eq_left_iff.mpr fun h => absurd rfl h,
            ite_eq_left_iff.mpr fun h => absurd hcond.1.symm h, sq]
        · intro a _ hne; rw [ite_eq_right_iff.mpr fun h => absurd h.symm hne, zero_mul]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hcond.2, Finset.mem_univ _⟩) h
      · rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
        apply Finset.sum_eq_zero; intro a ha
        have haz : a ≠ z0 := (Finset.mem_erase.mp ha).1
        by_cases h1 : w x = a
        · have h2 : w y ≠ a := fun h2 => hcond ⟨h1.trans h2.symm, h1.symm ▸ haz⟩
          rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
    rw [hsum_a]
    by_cases hx0 : w x = z0 <;> by_cases hy0 : w y = z0 <;> by_cases hxyw : w x = w y <;>
      simp_all
    ring
  have hoff_part :
      ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
          inner ℝ (eShift i a x v) (eShift i a y v) =
      (1 / 2 : ℝ) * ∑ w : Word (Torus l) N,
          if w x = w y then 0 else v.ofLp w * v.ofLp (w ∘ ⇑(Equiv.swap x y)) := by
    have hia : ∀ (i a : Fin N), i < a →
        inner ℝ (eShift i a x v) (eShift i a y v) =
        ∑ w : Word (Torus l) N,
          if w x = a ∧ w y = i then v.ofLp w * v.ofLp (w ∘ ⇑(Equiv.swap x y)) else 0 := by
      intro i a _
      rw [inner_eq_sum]
      simp only [eShift, toE, WithLp.ofLp_toLp]
      have hL_f : ∑ w : Word (Torus l) N,
          (if w x = i then v.ofLp (Function.update w x a) else 0) *
            (if w y = i then v.ofLp (Function.update w y a) else 0) =
          ∑ w ∈ Finset.univ.filter (fun w : Word (Torus l) N => w x = i ∧ w y = i),
            v.ofLp (Function.update w x a) * v.ofLp (Function.update w y a) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro w _
        by_cases h1 : w x = i
        · by_cases h2 : w y = i
          · simp [h1, h2]
          · simp [h1, h2]
        · simp [h1]
      rw [hL_f, ← Finset.sum_filter]
      refine Finset.sum_bij (fun w _ => Function.update w x a) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩
        rw [Function.update_of_ne hxy.symm]; exact h2
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := (Finset.mem_filter.mp hw₁).2.1
        have h2 := (Finset.mem_filter.mp hw₂).2.1
        funext t
        by_cases ht : t = x
        · rw [ht, h1, h2]
        · have := congr_fun heq t; simpa [Function.update_of_ne ht] using this
      · intro w' hw'
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hw').2
        refine ⟨Function.update w' x i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩, ?_⟩
        · rw [Function.update_of_ne hxy.symm]; exact h2
        · funext t
          by_cases ht : t = x
          · simp [ht, h1]
          · simp [Function.update_of_ne ht]
      · intro w hw
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2
        congr 1
        apply congr_arg v.ofLp
        funext t
        simp only [Function.comp_apply]
        by_cases ht1 : t = x
        · subst ht1; simp [Function.update_of_ne hxy, Function.update_of_ne hxy.symm, h1, h2]
        · by_cases ht2 : t = y
          · subst ht2; simp
          · rw [Equiv.swap_apply_of_ne_of_ne ht1 ht2, Function.update_of_ne ht1,
              Function.update_of_ne ht2]
    have hsum_gt : ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
        inner ℝ (eShift i a x v) (eShift i a y v) =
        ∑ w : Word (Torus l) N,
          if w y < w x then v.ofLp w * v.ofLp (w ∘ ⇑(Equiv.swap x y)) else 0 := by
      have h1 : ∀ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
          inner ℝ (eShift i a x v) (eShift i a y v) =
          ∑ w : Word (Torus l) N,
            if i < w x ∧ w y = i then v.ofLp w * v.ofLp (w ∘ ⇑(Equiv.swap x y)) else 0 := by
        intro i
        have hc : ∀ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
            inner ℝ (eShift i a x v) (eShift i a y v) =
            ∑ w : Word (Torus l) N,
              if w x = a ∧ w y = i then v.ofLp w * v.ofLp (w ∘ ⇑(Equiv.swap x y)) else 0 :=
          fun a ha => hia i a (Finset.mem_filter.mp ha).2
        rw [Finset.sum_congr rfl hc, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w _
        by_cases hcond : i < w x ∧ w y = i
        · rw [Finset.sum_eq_single (w x)]
          · simp [hcond]
          · intro a _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.1⟩) h
        · simp only [hcond, ite_false]
          apply Finset.sum_eq_zero; intro a ha
          have hia' : i < a := (Finset.mem_filter.mp ha).2
          have hnot : ¬ (w x = a ∧ w y = i) := fun h => hcond ⟨h.1 ▸ hia', h.2⟩
          simp [hnot]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_eq_single (w y)]
      · simp
      · intro i _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_lt : ∑ w : Word (Torus l) N,
          (if w x < w y then v.ofLp w * v.ofLp (w ∘ ⇑(Equiv.swap x y)) else 0) =
        ∑ w : Word (Torus l) N,
          (if w y < w x then v.ofLp w * v.ofLp (w ∘ ⇑(Equiv.swap x y)) else 0) := by
      let eqv : Word (Torus l) N ≃ Word (Torus l) N :=
        { toFun := fun w => w ∘ ⇑(Equiv.swap x y)
          invFun := fun w => w ∘ ⇑(Equiv.swap x y)
          left_inv := fun w => funext fun t => by simp [Function.comp_apply]
          right_inv := fun w => funext fun t => by simp [Function.comp_apply] }
      refine Fintype.sum_equiv eqv _ _ fun w => ?_
      have hcomp : (w ∘ ⇑(Equiv.swap x y)) ∘ ⇑(Equiv.swap x y) = w :=
        funext fun t => by simp [Function.comp_apply]
      simp only [eqv, Equiv.coe_fn_mk, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, hcomp]
      split_ifs <;> ring
    rw [hsum_gt]
    have hsplit : ∑ w : Word (Torus l) N,
        (if w x = w y then 0 else v.ofLp w * v.ofLp (w ∘ ⇑(Equiv.swap x y))) =
        (∑ w : Word (Torus l) N,
          if w y < w x then v.ofLp w * v.ofLp (w ∘ ⇑(Equiv.swap x y)) else 0) +
        (∑ w : Word (Torus l) N,
          if w x < w y then v.ofLp w * v.ofLp (w ∘ ⇑(Equiv.swap x y)) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro w _
      rcases lt_trichotomy (w x) (w y) with h1 | h2 | h3
      · have hne : w x ≠ w y := ne_of_lt h1
        have hng : ¬ w y < w x := not_lt.mpr (le_of_lt h1)
        simp [hne, h1, hng]
      · simp [h2]
      · have hne : w x ≠ w y := ne_of_gt h3
        have hnl : ¬ w x < w y := not_lt.mpr (le_of_lt h3)
        simp [hne, h3, hnl]
    rw [hsplit, hsum_lt]; ring
  have hform_eq : hForm (wordAction (Torus l) N) x y v.ofLp =
      (1 / 2 : ℝ) * ∑ w : Word (Torus l) N, (if w x = w y then 0 else (v.ofLp w) ^ 2) -
      (1 / 2 : ℝ) * ∑ w : Word (Torus l) N,
        (if w x = w y then 0 else v.ofLp w * v.ofLp (w ∘ ⇑(Equiv.swap x y))) := by
    rw [hForm_eq_half_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro w _
    dsimp only [wordAction]; rw [Equiv.swap_inv]
    by_cases hsame : w x = w y
    · have hw_eq : (fun t => w (Equiv.swap x y t)) = w := by
        funext t
        by_cases h1 : t = x
        · subst h1; simp [hsame]
        · by_cases h2 : t = y
          · subst h2; simp [hsame]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hw_eq]; simp [hsame]
    · simp only [hsame, ite_false]
      change v.ofLp w * (v.ofLp w - v.ofLp (w ∘ ⇑(Equiv.swap x y))) = _
      ring
  linarith

lemma ty6_fourier_decomp (l : ℕ)
    {v : ESpace (Word (Torus l) ((l + 3) ^ 3))} {nu : Fin ((l + 3) ^ 3) → ℕ}
    (hv_W : v ∈ WeightSpace (Torus l) ((l + 3) ^ 3) nu) :
    ∃ (c : Torus l → ℝ), (∀ k, 0 ≤ c k) ∧
      ∀ z : Torus l,
        hAvg (wordAction (Torus l) ((l + 3) ^ 3)) z v.ofLp =
          ((((l + 3) ^ 3 - nu ⟨0, by positivity⟩ : ℕ) : ℝ) / (((l + 3) ^ 3 : ℕ) : ℝ)) * ‖v‖ ^ 2 -
          (∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3))) +
          if z = 0 then (d_weight nu / (((l + 3) ^ 3 : ℕ) : ℝ)) * ‖v‖ ^ 2 else 0 := by
  let N := (l + 3) ^ 3
  let z0 : Fin N := ⟨0, by positivity⟩
  let gn : Torus l → ESpace (Word (Torus l) N) := fun x =>
    toE fun w => if w x = z0 then 0 else v.ofLp w
  let ga : Fin N → Torus l → ESpace (Word (Torus l) N) := fun a x =>
    toE fun w => if w x = a then v.ofLp w else 0
  let gs : Fin N → Fin N → Torus l → ESpace (Word (Torus l) N) := fun i a x =>
    eShift i a x v
  obtain ⟨cn, hcn_nn, hcn_eq⟩ := posDef_fourier_rep gn
  have hex_a : ∀ a : Fin N, ∃ ca : Torus l → ℝ, (∀ k, 0 ≤ ca k) ∧
      ∀ z : Torus l, (((N : ℝ))⁻¹ * ∑ x : Torus l, inner ℝ (ga a x) (ga a (x + z))) =
        ∑ k : Torus l, ca k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) :=
    fun a => posDef_fourier_rep (ga a)
  choose ca hca_nn hca_eq using hex_a
  have hex_s : ∀ i a : Fin N, ∃ cs : Torus l → ℝ, (∀ k, 0 ≤ cs k) ∧
      ∀ z : Torus l, (((N : ℝ))⁻¹ * ∑ x : Torus l, inner ℝ (gs i a x) (gs i a (x + z))) =
        ∑ k : Torus l, cs k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) :=
    fun i a => posDef_fourier_rep (gs i a)
  choose cs hcs_nn hcs_eq using hex_s
  let c : Torus l → ℝ := fun k =>
    (1 / 2 : ℝ) * cn k +
    (1 / 2 : ℝ) * (∑ a ∈ Finset.univ.erase z0, ca a k) +
    ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a), cs i a k
  have hc_nn : ∀ k : Torus l, 0 ≤ c k := fun k => by
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hcn_nn k))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => hca_nn a k)))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => hcs_nn i a k)
  refine ⟨c, hc_nn, fun z => ?_⟩
  have hK_eval :
      ∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
      (N : ℝ)⁻¹ * ∑ x : Torus l,
        ((1 / 2 : ℝ) * (inner ℝ (gn x) (gn (x + z)) +
            ∑ a ∈ Finset.univ.erase z0, inner ℝ (ga a x) (ga a (x + z))) +
         ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
            inner ℝ (gs i a x) (gs i a (x + z))) := by
    have h1 : ∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
        (1 / 2 : ℝ) * (∑ k, cn k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3))) +
        (1 / 2 : ℝ) * (∑ a ∈ Finset.univ.erase z0, ∑ k, ca a k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3))) +
        ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
          ∑ k, cs i a k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) := by
      simp only [c, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      congr 1
      · congr 1
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        exact Finset.sum_comm
    have hcn_eq' : (N : ℝ)⁻¹ * ∑ x : Torus l, inner ℝ (gn x) (gn (x + z)) =
        ∑ k, cn k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) := hcn_eq z
    have hsum_a : ∑ a ∈ Finset.univ.erase z0,
          ∑ k : Torus l, ca a k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
        (N : ℝ)⁻¹ * ∑ a ∈ Finset.univ.erase z0, ∑ x : Torus l, inner ℝ (ga a x) (ga a (x + z)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => (hca_eq a z).symm
    have hsum_s : ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
          ∑ k : Torus l, cs i a k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
          ∑ x : Torus l, inner ℝ (gs i a x) (gs i a (x + z)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => (hcs_eq i a z).symm
    rw [h1, ← hcn_eq', hsum_a, hsum_s]
    have hswap1 : ∑ a ∈ Finset.univ.erase z0, ∑ x : Torus l, inner ℝ (ga a x) (ga a (x + z)) =
        ∑ x : Torus l, ∑ a ∈ Finset.univ.erase z0, inner ℝ (ga a x) (ga a (x + z)) := Finset.sum_comm
    have hswap2 : ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
        ∑ x : Torus l, inner ℝ (gs i a x) (gs i a (x + z)) =
        ∑ x : Torus l, ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
          inner ℝ (gs i a x) (gs i a (x + z)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      exact Finset.sum_comm
    rw [hswap1, hswap2]
    have hmerge :
        (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ x : Torus l, inner ℝ (gn x) (gn (x + z))) +
        (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ x : Torus l, ∑ a ∈ Finset.univ.erase z0, inner ℝ (ga a x) (ga a (x + z))) +
        (N : ℝ)⁻¹ * ∑ x : Torus l, ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
          inner ℝ (gs i a x) (gs i a (x + z)) =
        (N : ℝ)⁻¹ * ∑ x : Torus l,
          ((1 / 2 : ℝ) * (inner ℝ (gn x) (gn (x + z)) +
              ∑ a ∈ Finset.univ.erase z0, inner ℝ (ga a x) (ga a (x + z))) +
           ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
              inner ℝ (gs i a x) (gs i a (x + z))) := by
      have hadd1 : ∑ x : Torus l, inner ℝ (gn x) (gn (x + z)) +
          ∑ x : Torus l, ∑ a ∈ Finset.univ.erase z0, inner ℝ (ga a x) (ga a (x + z)) =
          ∑ x : Torus l, (inner ℝ (gn x) (gn (x + z)) +
            ∑ a ∈ Finset.univ.erase z0, inner ℝ (ga a x) (ga a (x + z))) :=
        (Finset.sum_add_distrib).symm
      have hadd2 :
          (1 / 2 : ℝ) * ∑ x : Torus l, (inner ℝ (gn x) (gn (x + z)) +
            ∑ a ∈ Finset.univ.erase z0, inner ℝ (ga a x) (ga a (x + z))) +
          ∑ x : Torus l, ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
            inner ℝ (gs i a x) (gs i a (x + z)) =
          ∑ x : Torus l, ((1 / 2 : ℝ) * (inner ℝ (gn x) (gn (x + z)) +
            ∑ a ∈ Finset.univ.erase z0, inner ℝ (ga a x) (ga a (x + z))) +
            ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
              inner ℝ (gs i a x) (gs i a (x + z))) := by
        rw [Finset.mul_sum, Finset.sum_add_distrib]
      linear_combination (1 / 2 : ℝ) * (N : ℝ)⁻¹ * hadd1 + (N : ℝ)⁻¹ * hadd2
    exact hmerge
  rw [hK_eval]
  have hm_avg := ty6_m_avg l hv_W
  by_cases hz : z = 0
  · subst hz
    simp only [hAvg_zero, add_zero, ite_true]
    have hd_avg := ty6_d_avg l hv_W
    have hdiag_part : ∀ x : Torus l,
        (1 / 2 : ℝ) * (inner ℝ (gn x) (gn x) + ∑ a ∈ Finset.univ.erase z0, inner ℝ (ga a x) (ga a x)) =
        ∑ w : Word (Torus l) N, if w x = z0 then 0 else (v.ofLp w) ^ 2 := by
      intro x
      simp_rw [inner_eq_sum]
      simp only [gn, ga, toE, WithLp.ofLp_toLp]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w _
      by_cases hwz : w x = z0
      · simp only [hwz, ite_true, mul_zero, zero_add]
        have h0 : ∑ a ∈ Finset.univ.erase z0, (if z0 = a then v.ofLp w else 0) * (if z0 = a then v.ofLp w else 0) = 0 :=
          Finset.sum_eq_zero fun a ha => by simp [Ne.symm (Finset.mem_erase.mp ha).1]
        rw [h0, mul_zero]
      · simp only [hwz, ite_false]
        have h1 : ∑ a ∈ Finset.univ.erase z0, (if w x = a then v.ofLp w else 0) * (if w x = a then v.ofLp w else 0) =
            (v.ofLp w) ^ 2 := by
          rw [Finset.sum_eq_single (w x)]
          · simp [sq]
          · intro a _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ _⟩) h
        rw [h1]; ring
    simp_rw [hdiag_part, Finset.sum_add_distrib, mul_add]
    change (0 : ℝ) = (((N - nu z0 : ℕ) : ℝ) / (N : ℝ)) * ‖v‖ ^ 2 -
      ((N : ℝ)⁻¹ * ∑ x : Torus l, ∑ w : Word (Torus l) N, (if w x = z0 then 0 else (v.ofLp w) ^ 2) +
       (N : ℝ)⁻¹ * ∑ x : Torus l, ∑ i : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => i < a),
          inner ℝ (eShift i a x v) (eShift i a x v)) + (d_weight nu / (N : ℝ)) * ‖v‖ ^ 2
    rw [← hm_avg, ← hd_avg]
    ring
  · simp only [hz, ite_false, add_zero]
    have hm_sym : (((N - nu z0 : ℕ) : ℝ) / (N : ℝ)) * ‖v‖ ^ 2 =
        (N : ℝ)⁻¹ * ∑ x : Torus l, (1 / 2 : ℝ) * ∑ w : Word (Torus l) N,
          ((if w x = z0 then 0 else (v.ofLp w) ^ 2) + (if w (x + z) = z0 then 0 else (v.ofLp w) ^ 2)) := by
      have hshift : ∑ x : Torus l, ∑ w : Word (Torus l) N, (if w (x + z) = z0 then 0 else (v.ofLp w) ^ 2) =
          ∑ x : Torus l, ∑ w : Word (Torus l) N, (if w x = z0 then 0 else (v.ofLp w) ^ 2) :=
        Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ => rfl
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hshift]
      rw [hm_avg]; ring
    change hAvg (wordAction (Torus l) N) z v.ofLp =
      (((N - nu z0 : ℕ) : ℝ) / (N : ℝ)) * ‖v‖ ^ 2 - _
    rw [hm_sym]
    unfold hAvg
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro x _
    have hxy : x ≠ x + z := fun h => hz (by
      have := congr_arg (fun t => t - x) h
      simpa using this.symm)
    exact ty6_pair_nonzero l v hxy

end Ty6AndFourier

end FerroPermCmp
