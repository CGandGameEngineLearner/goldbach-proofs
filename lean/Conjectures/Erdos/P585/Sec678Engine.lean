import Mathlib

open scoped BigOperators Matrix
open Finset

namespace Conjectures.Erdos.P585

/-!
# Sections 6, 7, and 8 Core Engine for Erdos Problem 585

Self-contained complete formalization of the key probabilistic, spectral,
combinatorial, and Markov-chain engines from Sections 6, 7, and 8 of
Xiaolin Wang and Guangmiao Yu (2612.05410v1):

1. Section 6 (6.3): Exact weighted-matching switch cancellation identities
   (`weighted_matching_switch_cancellation`, `weighted_matching_ratio_switch_cancellation`,
   `lazy_cycle_switch_balance`), conditional edge inclusion bound
   (`conditional_edge_inclusion_bound`), and non-reversible lazy L2 contraction
   (`lazy_chain_l2_contraction`).
2. Section 7 Lemma 7.1: Principal submatrix escape (`principal_submatrix_escape`,
   `principal_submatrix_escape_one`), degree-weighted spectral-radius expansion
   (`principal_submatrix_spectral_norm_bound`, `principal_submatrix_spectral_expansion`),
   and Hall star / tree expansion (`hall_star_expansion`, `hall_star_disjoint_injections`,
   `hall_tree_leaf_growth`).
3. Section 8 Lemma 8.2: Doubly-stochastic L2 contraction (`doubly_stochastic_l2_contraction`),
   mean preservation (`doubly_stochastic_mean_preservation`), disjoint support sums
   (`doubly_stochastic_disjoint_sum`), and collision-bound preservation
   (`doubly_stochastic_pointwise_sum_preserved`).
4. Section 8 Lemma 8.1 and (6.4): Sequential exponential supermartingale bound
   (`sequential_exp_supermartingale_bound`), rejection-sampling conditional inflation
   (`rejection_sampling_conditional_inflation`), Markov survival and completion count
   (`rejection_sampling_survival`), and multi-tracker Lemma 8.1 survival
   (`lemma8_1_rejection_sampling_survival`).
-/

/-! ## Section 6: Exact Weighted-Matching Switch Identity (6.3) and Conditional Edge Bound -/

section Section6

/-- Paper matching weight `W(F) = prod_{e in F} p_e * (1 - p_e)` from Section 6 (Lemma 6.1). -/
def matchWeight {E : Type*} (p : E → ℝ) (F : Finset E) : ℝ :=
  ∏ e ∈ F, p e * (1 - p e)

/-- Odds-ratio matching weight `prod_{e in F} p_e / (1 - p_e)`. -/
noncomputable def matchRatioWeight {E : Type*} (p : E → ℝ) (F : Finset E) : ℝ :=
  ∏ e ∈ F, p e / (1 - p e)

/-- Forward transition kernel weight along a cycle switch in `Q_F`:
`(prod_{e in F_in} p_e) / (prod_{e in F_out} (1 - p_e))`. -/
noncomputable def switchKernelFwd {E : Type*} (p : E → ℝ) (F_out F_in : Finset E) : ℝ :=
  (∏ e ∈ F_in, p e) / (∏ e ∈ F_out, (1 - p e))

/-- Reverse transition kernel weight along the reversed cycle switch in `Q_{F'}`:
`(prod_{e in F_out} p_e) / (prod_{e in F_in} (1 - p_e))`. -/
noncomputable def switchKernelRev {E : Type*} (p : E → ℝ) (F_out F_in : Finset E) : ℝ :=
  (∏ e ∈ F_out, p e) / (∏ e ∈ F_in, (1 - p e))

/-- Forward polynomial switch step weight `(prod_{e in F_in} p_e) * (prod_{e in F_out} (1 - p_e))`. -/
def stepFwd {E : Type*} (p : E → ℝ) (F_out F_in : Finset E) : ℝ :=
  (∏ e ∈ F_in, p e) * (∏ e ∈ F_out, (1 - p e))

/-- Reverse polynomial switch step weight `(prod_{e in F_out} p_e) * (prod_{e in F_in} (1 - p_e))`. -/
def stepRev {E : Type*} (p : E → ℝ) (F_out F_in : Finset E) : ℝ :=
  (∏ e ∈ F_out, p e) * (∏ e ∈ F_in, (1 - p e))

lemma prod_one_sub_pos {E : Type*} {p : E → ℝ} {S : Finset E}
    (hp : ∀ e ∈ S, p e < 1) : 0 < ∏ e ∈ S, (1 - p e) :=
  Finset.prod_pos fun e he => sub_pos.mpr (hp e he)

lemma prod_one_sub_ne_zero {E : Type*} {p : E → ℝ} {S : Finset E}
    (hp : ∀ e ∈ S, p e < 1) : (∏ e ∈ S, (1 - p e)) ≠ 0 :=
  ne_of_gt (prod_one_sub_pos hp)

lemma matchWeight_pos {E : Type*} {p : E → ℝ} {F : Finset E}
    (hp : ∀ e ∈ F, 0 < p e ∧ p e < 1) : 0 < matchWeight p F := by
  unfold matchWeight
  exact Finset.prod_pos fun e he => mul_pos (hp e he).1 (sub_pos.mpr (hp e he).2)

lemma matchWeight_nonneg {E : Type*} {p : E → ℝ} {F : Finset E}
    (hp : ∀ e ∈ F, 0 ≤ p e ∧ p e ≤ 1) : 0 ≤ matchWeight p F := by
  unfold matchWeight
  exact Finset.prod_nonneg fun e he => mul_nonneg (hp e he).1 (sub_nonneg.mpr (hp e he).2)

lemma matchRatioWeight_pos {E : Type*} {p : E → ℝ} {F : Finset E}
    (hp : ∀ e ∈ F, 0 < p e ∧ p e < 1) : 0 < matchRatioWeight p F := by
  unfold matchRatioWeight
  exact Finset.prod_pos fun e he => div_pos (hp e he).1 (sub_pos.mpr (hp e he).2)

/-- Exact denominator cancellation for `matchWeight` when toggling `F_out` out and `F_in` in. -/
theorem matchWeight_mul_switchKernelFwd {E : Type*} [DecidableEq E]
    (p : E → ℝ) (F F_out F_in : Finset E)
    (hp : ∀ e, 0 < p e ∧ p e < 1)
    (h_sub : F_out ⊆ F) :
    matchWeight p F * switchKernelFwd p F_out F_in =
      matchWeight p (F \ F_out) * (∏ e ∈ F_out, p e) * (∏ e ∈ F_in, p e) := by
  unfold matchWeight switchKernelFwd
  have hden : (∏ e ∈ F_out, (1 - p e)) ≠ 0 :=
    prod_one_sub_ne_zero fun e _ => (hp e).2
  have hsplit :
      (∏ e ∈ F, p e * (1 - p e)) =
        (∏ e ∈ F \ F_out, p e * (1 - p e)) * ∏ e ∈ F_out, p e * (1 - p e) :=
    (Finset.prod_sdiff h_sub).symm
  have hmul_out :
      (∏ e ∈ F_out, p e * (1 - p e)) = (∏ e ∈ F_out, p e) * ∏ e ∈ F_out, (1 - p e) :=
    Finset.prod_mul_distrib
  rw [hsplit, hmul_out]
  field_simp [hden]

/-- Section 6 (6.3) exact weighted-matching switch cancellation identity:
with `F' = (F \ F_out) ∪ F_in`, the `(1 - p_e)` factors cancel identically between
`matchWeight p F * switchKernelFwd p F_out F_in` and
`matchWeight p F' * switchKernelRev p F_out F_in`. -/
theorem weighted_matching_switch_cancellation {E : Type*} [DecidableEq E]
    (p : E → ℝ) (F F_out F_in : Finset E)
    (hp : ∀ e, 0 < p e ∧ p e < 1)
    (h_sub : F_out ⊆ F) (h_disj : Disjoint F_in F) :
    matchWeight p F * switchKernelFwd p F_out F_in =
      matchWeight p ((F \ F_out) ∪ F_in) * switchKernelRev p F_out F_in := by
  have hdisj' : Disjoint (F \ F_out) F_in :=
    Disjoint.mono_left Finset.sdiff_subset h_disj.symm
  have h_in_sub : F_in ⊆ (F \ F_out) ∪ F_in := Finset.subset_union_right
  have h_sdiff_eq : ((F \ F_out) ∪ F_in) \ F_in = F \ F_out :=
    Finset.union_sdiff_cancel_right hdisj'
  have hlhs := matchWeight_mul_switchKernelFwd p F F_out F_in hp h_sub
  have hrhs := matchWeight_mul_switchKernelFwd p ((F \ F_out) ∪ F_in) F_in F_out hp h_in_sub
  rw [h_sdiff_eq] at hrhs
  have hrev_eq : switchKernelRev p F_out F_in = switchKernelFwd p F_in F_out := rfl
  rw [hrev_eq, hlhs, hrhs]
  ring

/-- Version of `(6.3)` including any common lazy-stay factor `stayFactor`. -/
theorem weighted_matching_switch_cancellation_with_stay {E : Type*} [DecidableEq E]
    (p : E → ℝ) (F F_out F_in : Finset E) (stayFactor : ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1)
    (h_sub : F_out ⊆ F) (h_disj : Disjoint F_in F) :
    matchWeight p F * (stayFactor * switchKernelFwd p F_out F_in) =
      matchWeight p ((F \ F_out) ∪ F_in) * (stayFactor * switchKernelRev p F_out F_in) := by
  have h := weighted_matching_switch_cancellation p F F_out F_in hp h_sub h_disj
  linarith [show matchWeight p F * (stayFactor * switchKernelFwd p F_out F_in) =
      stayFactor * (matchWeight p F * switchKernelFwd p F_out F_in) by ring,
    show matchWeight p ((F \ F_out) ∪ F_in) * (stayFactor * switchKernelRev p F_out F_in) =
      stayFactor * (matchWeight p ((F \ F_out) ∪ F_in) * switchKernelRev p F_out F_in) by ring,
    congrArg (stayFactor * ·) h]

/-- Exact detailed-balance cancellation for `matchRatioWeight` with `stepFwd` and `stepRev`. -/
theorem weighted_matching_ratio_switch_cancellation {E : Type*} [DecidableEq E]
    (p : E → ℝ) (F F_out F_in : Finset E)
    (hp : ∀ e, 0 < p e ∧ p e < 1)
    (h_sub : F_out ⊆ F) (h_disj : Disjoint F_in F) :
    matchRatioWeight p F * stepFwd p F_out F_in =
      matchRatioWeight p ((F \ F_out) ∪ F_in) * stepRev p F_out F_in := by
  unfold matchRatioWeight stepFwd stepRev
  have hdisj' : Disjoint (F \ F_out) F_in :=
    Disjoint.mono_left Finset.sdiff_subset h_disj.symm
  have hden_out : (∏ e ∈ F_out, (1 - p e)) ≠ 0 :=
    prod_one_sub_ne_zero fun e _ => (hp e).2
  have hden_in : (∏ e ∈ F_in, (1 - p e)) ≠ 0 :=
    prod_one_sub_ne_zero fun e _ => (hp e).2
  have hsplitF :
      (∏ e ∈ F, p e / (1 - p e)) =
        (∏ e ∈ F \ F_out, p e / (1 - p e)) * ∏ e ∈ F_out, p e / (1 - p e) :=
    (Finset.prod_sdiff h_sub).symm
  have hsplitF' :
      (∏ e ∈ (F \ F_out) ∪ F_in, p e / (1 - p e)) =
        (∏ e ∈ F \ F_out, p e / (1 - p e)) * ∏ e ∈ F_in, p e / (1 - p e) :=
    Finset.prod_union hdisj'
  have hout :
      (∏ e ∈ F_out, p e / (1 - p e)) = (∏ e ∈ F_out, p e) / ∏ e ∈ F_out, (1 - p e) :=
    Finset.prod_div_distrib (fun e => p e) (fun e => 1 - p e)
  have hin :
      (∏ e ∈ F_in, p e / (1 - p e)) = (∏ e ∈ F_in, p e) / ∏ e ∈ F_in, (1 - p e) :=
    Finset.prod_div_distrib (fun e => p e) (fun e => 1 - p e)
  rw [hsplitF, hsplitF', hout, hin]
  field_simp [hden_out, hden_in]

/-- Cleared-denominator switch identity for `matchWeight`:
`matchWeight p F * matchWeight p F_in = matchWeight p ((F \ F_out) ∪ F_in) * matchWeight p F_out`. -/
theorem weighted_matching_cleared_switch_identity {E : Type*} [DecidableEq E]
    (p : E → ℝ) (F F_out F_in : Finset E)
    (h_sub : F_out ⊆ F) (h_disj : Disjoint F_in F) :
    matchWeight p F * matchWeight p F_in =
      matchWeight p ((F \ F_out) ∪ F_in) * matchWeight p F_out := by
  unfold matchWeight
  have hdisj' : Disjoint (F \ F_out) F_in :=
    Disjoint.mono_left Finset.sdiff_subset h_disj.symm
  rw [← Finset.prod_sdiff h_sub, Finset.prod_union hdisj']
  ring

/-- Vertex-indexed transition kernel `Q_F` from Section 6 (Lemma 6.1):
for a matching `F : V → V`, `Q_F u v = p u (F v) / (1 - p u (F u))` for `u ≠ v`, and `0` on diagonal. -/
noncomputable def matchingChainKernel {V : Type*} [DecidableEq V]
    (p : V → V → ℝ) (F : V → V) (u v : V) : ℝ :=
  if u = v then 0 else p u (F v) / (1 - p u (F u))

/-- Matching weight for a vertex-indexed perfect matching `F : V → V`. -/
def vertexMatchWeight {V : Type*} [Fintype V] (p : V → V → ℝ) (F : V → V) : ℝ :=
  ∏ v : V, p v (F v) * (1 - p v (F v))

/-- Switched matching along an injective cycle `c : Fin k → V`:
each cycle vertex `c i` takes the old partner `F (c (i + 1))` of the next vertex on the cycle,
while all vertices outside the cycle keep their partner under `F`. -/
noncomputable def cycleSwitchMatching {V : Type*} [DecidableEq V] {k : ℕ} [NeZero k]
    (F : V → V) (c : Fin k → V) (v : V) : V :=
  if h : ∃ i : Fin k, c i = v then F (c (Classical.choose h + 1)) else F v

lemma cycleSwitchMatching_apply_cycle {V : Type*} [DecidableEq V] {k : ℕ} [NeZero k]
    (F : V → V) {c : Fin k → V} (hc : Function.Injective c) (i : Fin k) :
    cycleSwitchMatching F c (c i) = F (c (i + 1)) := by
  unfold cycleSwitchMatching
  have hex : ∃ j : Fin k, c j = c i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hchoose : Classical.choose hex = i := hc (Classical.choose_spec hex)
  rw [hchoose]

lemma cycleSwitchMatching_apply_off {V : Type*} [DecidableEq V] {k : ℕ} [NeZero k]
    (F : V → V) (c : Fin k → V) {v : V} (hv : ∀ i : Fin k, c i ≠ v) :
    cycleSwitchMatching F c v = F v := by
  unfold cycleSwitchMatching
  have hnex : ¬ ∃ i : Fin k, c i = v := by
    rintro ⟨i, hi⟩
    exact hv i hi
  simp only [hnex, ↓reduceDIte]

/-- Exact Section 6 (6.3) cycle-switch detailed balance on vertex-indexed matchings:
multiplying `vertexMatchWeight p F` by the forward `Q_F` cycle probability equals
multiplying `vertexMatchWeight p F'` by the reverse `Q_{F'}` cycle probability. -/
theorem lazy_cycle_switch_balance {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
    (hk : 2 ≤ k) (p : V → V → ℝ) (F : V → V) (c : Fin k → V)
    (hc : Function.Injective c)
    (hp : ∀ u v, 0 < p u v ∧ p u v < 1) :
    let F' := cycleSwitchMatching F c
    vertexMatchWeight p F * (∏ i : Fin k, matchingChainKernel p F (c i) (c (i + 1))) =
      vertexMatchWeight p F' * (∏ i : Fin k, matchingChainKernel p F' (c (i + 1)) (c i)) := by
  intro F'
  have hstep_ne : ∀ i : Fin k, c i ≠ c (i + 1) := by
    intro i heq
    have h1 : i = i + 1 := hc heq
    have h1' : (1 : Fin k) = 0 := by
      have := congrArg (fun x => x - i) h1
      simpa using this.symm
    have hval : (1 : Fin k).val = (0 : Fin k).val := congrArg Fin.val h1'
    have hmod : 1 % k = 0 := by simpa [Fin.val_ofNat] using hval
    rw [Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  have hstep_ne' : ∀ i : Fin k, c (i + 1) ≠ c i := fun i => (hstep_ne i).symm
  let S : Finset V := Finset.univ.image c
  have hF'_c : ∀ i : Fin k, F' (c i) = F (c (i + 1)) :=
    fun i => cycleSwitchMatching_apply_cycle F hc i
  have hF'_off : ∀ v ∈ Sᶜ, F' v = F v := by
    intro v hv
    apply cycleSwitchMatching_apply_off
    intro i hi
    have hmem : v ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    exact (Finset.mem_compl.mp hv) hmem
  have hprod_S : ∀ g : V → ℝ, (∏ v ∈ S, g v) = ∏ i : Fin k, g (c i) := by
    intro g
    exact Finset.prod_image (fun i _ j _ hij => hc hij)
  have hW_F :
      vertexMatchWeight p F =
        (∏ v ∈ Sᶜ, p v (F v) * (1 - p v (F v))) *
          ∏ i : Fin k, p (c i) (F (c i)) * (1 - p (c i) (F (c i))) := by
    unfold vertexMatchWeight
    rw [← Finset.prod_compl_mul_prod S, hprod_S]
  have hW_F' :
      vertexMatchWeight p F' =
        (∏ v ∈ Sᶜ, p v (F v) * (1 - p v (F v))) *
          ∏ i : Fin k, p (c i) (F (c (i + 1))) * (1 - p (c i) (F (c (i + 1)))) := by
    unfold vertexMatchWeight
    rw [← Finset.prod_compl_mul_prod S]
    congr 1
    · exact Finset.prod_congr rfl fun v hv => by rw [hF'_off v hv]
    · rw [hprod_S]
      exact Finset.prod_congr rfl fun i _ => by rw [hF'_c i]
  have hQF :
      (∏ i : Fin k, matchingChainKernel p F (c i) (c (i + 1))) =
        (∏ i : Fin k, p (c i) (F (c (i + 1)))) / ∏ i : Fin k, (1 - p (c i) (F (c i))) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => by simp [matchingChainKernel, hstep_ne i]
  have hQF' :
      (∏ i : Fin k, matchingChainKernel p F' (c (i + 1)) (c i)) =
        (∏ i : Fin k, p (c (i + 1)) (F (c (i + 1)))) /
          ∏ i : Fin k, (1 - p (c (i + 1)) (F (c (i + 1 + 1)))) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [matchingChainKernel, hstep_ne' i, hF'_c]
  have hshift_prod : ∀ g : Fin k → ℝ, (∏ i : Fin k, g (i + 1)) = ∏ i : Fin k, g i := by
    intro g
    exact Fintype.prod_equiv (Equiv.addRight (1 : Fin k)) _ _ (fun _ => rfl)
  have hQF'_shift :
      (∏ i : Fin k, matchingChainKernel p F' (c (i + 1)) (c i)) =
        (∏ i : Fin k, p (c i) (F (c i))) / ∏ i : Fin k, (1 - p (c i) (F (c (i + 1)))) := by
    rw [hQF']
    congr 1
    · exact hshift_prod (fun i => p (c i) (F (c i)))
    · exact hshift_prod (fun i => 1 - p (c i) (F (c (i + 1))))
  have hd1 : (∏ i : Fin k, (1 - p (c i) (F (c i)))) ≠ 0 :=
    prod_one_sub_ne_zero fun i _ => (hp (c i) (F (c i))).2
  have hd2 : (∏ i : Fin k, (1 - p (c i) (F (c (i + 1))))) ≠ 0 :=
    prod_one_sub_ne_zero fun i _ => (hp (c i) (F (c (i + 1)))).2
  rw [hW_F, hW_F', hQF, hQF'_shift]
  simp_rw [Finset.prod_mul_distrib]
  field_simp [hd1, hd2]

/-- General injective switch-reversibility mass ratio bound (Section 6, Lemma 6.1):
if every completion in `Ω_e` has forward admissible switch mass at least `α > 0`,
each pair `(F, ω)` maps injectively to a reversed pair `(swap F ω, rev F ω)` in `Ω_not_e`
satisfying detailed balance, and each `F' ∈ Ω_not_e` has total reverse mass at most `β`,
then `∑_{F ∈ Ω_e} W(F) ≤ (β / α) * ∑_{F' ∈ Ω_not_e} W(F')`. -/
theorem switch_conditional_mass_ratio
    {M T : Type*} [DecidableEq M] [DecidableEq T]
    (Ω_e Ω_not_e : Finset M)
    (W : M → ℝ) (hW : ∀ F, 0 ≤ W F)
    (A B : M → Finset T)
    (fwdProb revProb : M → T → ℝ)
    (hrev_nonneg : ∀ F' ω', 0 ≤ revProb F' ω')
    (swap : M → T → M) (rev : M → T → T)
    (α β : ℝ) (hα_pos : 0 < α)
    (hfwd_lb : ∀ F ∈ Ω_e, α ≤ ∑ ω ∈ A F, fwdProb F ω)
    (hrev_ub : ∀ F' ∈ Ω_not_e, ∑ ω' ∈ B F', revProb F' ω' ≤ β)
    (hmap_mem : ∀ F ∈ Ω_e, ∀ ω ∈ A F, swap F ω ∈ Ω_not_e ∧ rev F ω ∈ B (swap F ω))
    (hinj : ∀ F₁ ∈ Ω_e, ∀ ω₁ ∈ A F₁, ∀ F₂ ∈ Ω_e, ∀ ω₂ ∈ A F₂,
      swap F₁ ω₁ = swap F₂ ω₂ → rev F₁ ω₁ = rev F₂ ω₂ → F₁ = F₂ ∧ ω₁ = ω₂)
    (hbal : ∀ F ∈ Ω_e, ∀ ω ∈ A F,
      W F * fwdProb F ω ≤ W (swap F ω) * revProb (swap F ω) (rev F ω)) :
    ∑ F ∈ Ω_e, W F ≤ (β / α) * ∑ F' ∈ Ω_not_e, W F' := by
  let dom : Finset (Σ _ : M, T) := Ω_e.sigma A
  let cod : Finset (Σ _ : M, T) := Ω_not_e.sigma B
  let φ : (Σ _ : M, T) → (Σ _ : M, T) := fun p => ⟨swap p.1 p.2, rev p.1 p.2⟩
  have h1 : α * ∑ F ∈ Ω_e, W F ≤ ∑ p ∈ dom, W p.1 * fwdProb p.1 p.2 := by
    rw [Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_le_sum fun F hF => ?_
    simp only
    rw [← Finset.mul_sum, mul_comm α (W F)]
    exact mul_le_mul_of_nonneg_left (hfwd_lb F hF) (hW F)
  have h2 : ∑ p ∈ dom, W p.1 * fwdProb p.1 p.2 ≤
      ∑ p ∈ dom, W (φ p).1 * revProb (φ p).1 (φ p).2 := by
    refine Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_sigma.mp hp with ⟨hF, hω⟩
    exact hbal p.1 hF p.2 hω
  have h3 : ∑ p ∈ dom, W (φ p).1 * revProb (φ p).1 (φ p).2 ≤
      ∑ q ∈ cod, W q.1 * revProb q.1 q.2 := by
    have hsub : dom.image φ ⊆ cod := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rcases Finset.mem_sigma.mp hp with ⟨hF, hω⟩
      exact Finset.mem_sigma.mpr (hmap_mem p.1 hF p.2 hω)
    have hinj_dom : Set.InjOn φ (dom : Set (Σ _ : M, T)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨hF₁, hω₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨hF₂, hω₂⟩
      have h1_eq : swap p₁.1 p₁.2 = swap p₂.1 p₂.2 := congrArg Sigma.fst heq
      have h2_eq : rev p₁.1 p₁.2 = rev p₂.1 p₂.2 := by
        simpa [φ] using congrArg Sigma.snd heq
      have ⟨hF, hω⟩ := hinj p₁.1 hF₁ p₁.2 hω₁ p₂.1 hF₂ p₂.2 hω₂ h1_eq h2_eq
      cases p₁; cases p₂; simp only at hF hω; subst hF; subst hω; rfl
    have hsum_img :
        ∑ q ∈ dom.image φ, W q.1 * revProb q.1 q.2 =
          ∑ p ∈ dom, W (φ p).1 * revProb (φ p).1 (φ p).2 :=
      Finset.sum_image hinj_dom
    rw [← hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
      mul_nonneg (hW q.1) (hrev_nonneg q.1 q.2)
  have h4 : ∑ q ∈ cod, W q.1 * revProb q.1 q.2 ≤ β * ∑ F' ∈ Ω_not_e, W F' := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun F' hF' => ?_
    simp only
    rw [← Finset.mul_sum, mul_comm β (W F')]
    exact mul_le_mul_of_nonneg_left (hrev_ub F' hF') (hW F')
  have hcomb : α * ∑ F ∈ Ω_e, W F ≤ β * ∑ F' ∈ Ω_not_e, W F' :=
    le_trans h1 (le_trans h2 (le_trans h3 h4))
  calc
    ∑ F ∈ Ω_e, W F = (α * ∑ F ∈ Ω_e, W F) / α := by field_simp [ne_of_gt hα_pos]
    _ ≤ (β * ∑ F' ∈ Ω_not_e, W F') / α := div_le_div_of_nonneg_right hcomb (le_of_lt hα_pos)
    _ = (β / α) * ∑ F' ∈ Ω_not_e, W F' := by ring

/-- Conditional edge inclusion bound `Pr(e ∈ F | F₀ ⊆ F) ≤ β / (α + β) ≤ β / α`
deduced from switch detailed balance on `matchWeight p`. -/
theorem conditional_edge_inclusion_bound
    {E T : Type*} [DecidableEq E] [DecidableEq T]
    (Ω : Finset (Finset E)) (F₀ : Finset E) (e : E)
    (p : E → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1)
    (A B : Finset E → Finset T)
    (fwdProb revProb : Finset E → T → ℝ)
    (hrev_nonneg : ∀ F' ω', 0 ≤ revProb F' ω')
    (swap : Finset E → T → Finset E) (rev : Finset E → T → T)
    (α β : ℝ) (hα_pos : 0 < α) (hβ_nonneg : 0 ≤ β)
    (hfwd_lb : ∀ F ∈ (Ω.filter (fun F => F₀ ⊆ F)).filter (fun F => e ∈ F),
      α ≤ ∑ ω ∈ A F, fwdProb F ω)
    (hrev_ub : ∀ F' ∈ (Ω.filter (fun F => F₀ ⊆ F)).filter (fun F => e ∉ F),
      ∑ ω' ∈ B F', revProb F' ω' ≤ β)
    (hmap_mem : ∀ F ∈ (Ω.filter (fun F => F₀ ⊆ F)).filter (fun F => e ∈ F), ∀ ω ∈ A F,
      swap F ω ∈ (Ω.filter (fun F => F₀ ⊆ F)).filter (fun F => e ∉ F) ∧
        rev F ω ∈ B (swap F ω))
    (hinj : ∀ F₁ ∈ (Ω.filter (fun F => F₀ ⊆ F)).filter (fun F => e ∈ F), ∀ ω₁ ∈ A F₁,
      ∀ F₂ ∈ (Ω.filter (fun F => F₀ ⊆ F)).filter (fun F => e ∈ F), ∀ ω₂ ∈ A F₂,
      swap F₁ ω₁ = swap F₂ ω₂ → rev F₁ ω₁ = rev F₂ ω₂ → F₁ = F₂ ∧ ω₁ = ω₂)
    (hbal : ∀ F ∈ (Ω.filter (fun F => F₀ ⊆ F)).filter (fun F => e ∈ F), ∀ ω ∈ A F,
      matchWeight p F * fwdProb F ω ≤
        matchWeight p (swap F ω) * revProb (swap F ω) (rev F ω)) :
    (∑ F ∈ (Ω.filter (fun F => F₀ ⊆ F)).filter (fun F => e ∈ F), matchWeight p F) /
        (∑ F ∈ Ω.filter (fun F => F₀ ⊆ F), matchWeight p F) ≤ β / (α + β) ∧
    (∑ F ∈ (Ω.filter (fun F => F₀ ⊆ F)).filter (fun F => e ∈ F), matchWeight p F) /
        (∑ F ∈ Ω.filter (fun F => F₀ ⊆ F), matchWeight p F) ≤ β / α := by
  let Ω_cond := Ω.filter (fun F => F₀ ⊆ F)
  let Ω_e := Ω_cond.filter (fun F => e ∈ F)
  let Ω_not_e := Ω_cond.filter (fun F => e ∉ F)
  have hW_nonneg : ∀ F, 0 ≤ matchWeight p F := fun F =>
    matchWeight_nonneg fun x _ => ⟨le_of_lt (hp x).1, le_of_lt (hp x).2⟩
  have hratio :
      ∑ F ∈ Ω_e, matchWeight p F ≤ (β / α) * ∑ F' ∈ Ω_not_e, matchWeight p F' :=
    switch_conditional_mass_ratio Ω_e Ω_not_e (matchWeight p) hW_nonneg
      A B fwdProb revProb hrev_nonneg swap rev α β hα_pos
      hfwd_lb hrev_ub hmap_mem hinj hbal
  have hpart :
      ∑ F ∈ Ω_cond, matchWeight p F =
        (∑ F ∈ Ω_e, matchWeight p F) + ∑ F' ∈ Ω_not_e, matchWeight p F' :=
    (Finset.sum_filter_add_sum_filter_not Ω_cond (fun F => e ∈ F) (matchWeight p)).symm
  set M_e := ∑ F ∈ Ω_e, matchWeight p F
  set M_not := ∑ F' ∈ Ω_not_e, matchWeight p F'
  set M_tot := ∑ F ∈ Ω_cond, matchWeight p F
  have hM_e_nonneg : 0 ≤ M_e := Finset.sum_nonneg fun F _ => hW_nonneg F
  have hM_not_nonneg : 0 ≤ M_not := Finset.sum_nonneg fun F _ => hW_nonneg F
  have hαβ_pos : 0 < α + β := by linarith
  have hbound1 : M_e / M_tot ≤ β / (α + β) := by
    by_cases htot : M_tot = 0
    · rw [htot, div_zero]
      exact div_nonneg hβ_nonneg (le_of_lt hαβ_pos)
    · have htot_pos : 0 < M_tot := lt_of_le_of_ne (by linarith [hpart]) (Ne.symm htot)
      rw [div_le_div_iff₀ htot_pos hαβ_pos]
      have hαMe : α * M_e ≤ β * M_not := by
        have := mul_le_mul_of_nonneg_left hratio (le_of_lt hα_pos)
        field_simp [ne_of_gt hα_pos] at this
        linarith
      nlinarith [hpart]
  have hbound2 : β / (α + β) ≤ β / α := by
    rw [div_le_div_iff₀ hαβ_pos hα_pos]
    nlinarith
  exact ⟨hbound1, le_trans hbound1 hbound2⟩

/-- Non-reversible lazy-chain L2 variance contraction (Section 6, p. 10):
for any row-stochastic kernel `Q` with stationary weights `π`, the lazy operator `L = (I + Q)/2`
satisfies `‖L f‖_π^2 ≤ ‖f‖_π^2 - (1/4) ∑_{i, j} π_i Q(i, j) (f_i - f_j)^2`. -/
theorem lazy_chain_l2_contraction {V : Type*} [Fintype V]
    (Q : Matrix V V ℝ) (π f : V → ℝ)
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j)
    (hQ_row : ∀ i, ∑ j, Q i j = 1)
    (hπ_nonneg : ∀ i, 0 ≤ π i)
    (hπ_stat : ∀ j, ∑ i, π i * Q i j = π j) :
    ∑ i, π i * ((f i + ∑ j, Q i j * f j) / 2) ^ 2 ≤
      ∑ i, π i * (f i) ^ 2 - (1 / 4 : ℝ) * ∑ i, ∑ j, π i * Q i j * (f i - f j) ^ 2 := by
  have hjensen : ∀ i,
      ((f i + ∑ j, Q i j * f j) / 2) ^ 2 ≤
        ∑ j, Q i j * ((f i + f j) / 2) ^ 2 := by
    intro i
    have hmean : (f i + ∑ j, Q i j * f j) / 2 = ∑ j, Q i j * ((f i + f j) / 2) := by
      have h1 : f i = ∑ j, Q i j * f i := by rw [← Finset.sum_mul, hQ_row i, one_mul]
      calc
        (f i + ∑ j, Q i j * f j) / 2
            = ((∑ j, Q i j * f i) + ∑ j, Q i j * f j) / 2 := by rw [← h1]
        _ = (∑ j, (Q i j * f i + Q i j * f j)) / 2 := by rw [Finset.sum_add_distrib]
        _ = ∑ j, (Q i j * f i + Q i j * f j) / 2 := by rw [Finset.sum_div]
        _ = ∑ j, Q i j * ((f i + f j) / 2) := by
            refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hmean]
    let g : V → ℝ := fun j => (f i + f j) / 2
    have hnonneg :
        0 ≤ ∑ j, ∑ k, Q i j * Q i k * (g j - g k) ^ 2 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (hQ_nonneg i j) (hQ_nonneg i k)) (sq_nonneg _)
    have hexpand :
        ∑ j, ∑ k, Q i j * Q i k * (g j - g k) ^ 2 =
          2 * (∑ j, Q i j * (g j) ^ 2) - 2 * (∑ j, Q i j * g j) ^ 2 := by
      have hsub : ∀ j k,
          Q i j * Q i k * (g j - g k) ^ 2 =
            Q i j * (g j) ^ 2 * Q i k + Q i j * (Q i k * (g k) ^ 2) -
              2 * ((Q i j * g j) * (Q i k * g k)) := by
        intro j k; ring
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s1 : ∑ j, ∑ k, Q i j * (g j) ^ 2 * Q i k = ∑ j, Q i j * (g j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, hQ_row i, mul_one]
      have s2 : ∑ j, ∑ k, Q i j * (Q i k * (g k) ^ 2) = ∑ k, Q i k * (g k) ^ 2 := by
        rw [← Finset.sum_mul_sum, hQ_row i, one_mul]
      have s3 : ∑ j, ∑ k, 2 * ((Q i j * g j) * (Q i k * g k)) =
          2 * (∑ j, Q i j * g j) ^ 2 := by
        calc
          ∑ j, ∑ k, 2 * ((Q i j * g j) * (Q i k * g k))
              = 2 * ∑ j, ∑ k, (Q i j * g j) * (Q i k * g k) := by
                simp_rw [← Finset.mul_sum]
          _ = 2 * ((∑ j, Q i j * g j) * ∑ k, Q i k * g k) := by
                rw [Finset.sum_mul_sum]
          _ = 2 * (∑ j, Q i j * g j) ^ 2 := by rw [sq]
      rw [s1, s2, s3]
      ring
    linarith
  have hstep1 :
      ∑ i, π i * ((f i + ∑ j, Q i j * f j) / 2) ^ 2 ≤
        ∑ i, π i * ∑ j, Q i j * ((f i + f j) / 2) ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hjensen i) (hπ_nonneg i)
  have hident :
      ∑ i, π i * ∑ j, Q i j * ((f i + f j) / 2) ^ 2 =
        ∑ i, π i * (f i) ^ 2 - (1 / 4 : ℝ) * ∑ i, ∑ j, π i * Q i j * (f i - f j) ^ 2 := by
    have hpt : ∀ i j,
        π i * (Q i j * ((f i + f j) / 2) ^ 2) =
          (1 / 2 : ℝ) * (π i * (f i) ^ 2 * Q i j) +
            (1 / 2 : ℝ) * (π i * Q i j * (f j) ^ 2) -
            (1 / 4 : ℝ) * (π i * Q i j * (f i - f j) ^ 2) := by
      intro i j; ring
    have t1 : ∑ i, ∑ j, π i * (f i) ^ 2 * Q i j = ∑ i, π i * (f i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, hQ_row i, mul_one]
    have t2 : ∑ i, ∑ j, π i * Q i j * (f j) ^ 2 = ∑ j, π j * (f j) ^ 2 := by
      rw [Finset.sum_comm (f := fun i j => π i * Q i j * (f j) ^ 2)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hπ_stat j]
    calc
      ∑ i, π i * ∑ j, Q i j * ((f i + f j) / 2) ^ 2
          = ∑ i, ∑ j, π i * (Q i j * ((f i + f j) / 2) ^ 2) :=
            Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i, ∑ j,
            ((1 / 2 : ℝ) * (π i * (f i) ^ 2 * Q i j) +
              (1 / 2 : ℝ) * (π i * Q i j * (f j) ^ 2) -
              (1 / 4 : ℝ) * (π i * Q i j * (f i - f j) ^ 2)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
      _ = (1 / 2 : ℝ) * (∑ i, ∑ j, π i * (f i) ^ 2 * Q i j) +
            (1 / 2 : ℝ) * (∑ i, ∑ j, π i * Q i j * (f j) ^ 2) -
            (1 / 4 : ℝ) * (∑ i, ∑ j, π i * Q i j * (f i - f j) ^ 2) := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (1 / 2 : ℝ) * (∑ i, π i * (f i) ^ 2) +
            (1 / 2 : ℝ) * (∑ j, π j * (f j) ^ 2) -
            (1 / 4 : ℝ) * (∑ i, ∑ j, π i * Q i j * (f i - f j) ^ 2) := by
            rw [t1, t2]
      _ = ∑ i, π i * (f i) ^ 2 - (1 / 4 : ℝ) * ∑ i, ∑ j, π i * Q i j * (f i - f j) ^ 2 := by
            ring
  linarith

end Section6

/-! ## Section 7 (Lemma 7.1): Principal Submatrix Escape, Spectral Expansion, and Hall Stars -/

section Section7

/-- A finite matrix `P : Matrix V V ℝ` is row-stochastic if entries are nonnegative
and every row sums to `1`. -/
def IsRowStochastic {V : Type*} [Fintype V] (P : Matrix V V ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y = 1)

/-- Principal submatrix of `P` supported on `X : Finset V`, zero outside `X × X`. -/
def principalSubmatrix {V : Type*} [DecidableEq V]
    (P : Matrix V V ℝ) (X : Finset V) : Matrix V V ℝ :=
  fun x y => if x ∈ X ∧ y ∈ X then P x y else 0

/-- The `ℓ`-step escape probability from `x` to `Xᶜ` (sum over first-exit time `t < ℓ`). -/
def escapeProb {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (X : Finset V) (ℓ : ℕ) (x : V) : ℝ :=
  ∑ t ∈ Finset.range ℓ, ∑ z ∈ X, ((principalSubmatrix P X) ^ t) x z * (∑ y ∈ Xᶜ, P z y)

lemma IsRowStochastic.pow {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsRowStochastic P) :
    ∀ ℓ : ℕ, IsRowStochastic (P ^ ℓ)
  | 0 => by
    constructor
    · intro x y
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · intro x
      simp [pow_zero, Matrix.one_apply]
  | ℓ + 1 => by
    have ih := hP.pow ℓ
    rw [pow_succ]
    constructor
    · intro x y
      simp only [Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih.1 x z) (hP.1 z y)
    · intro x
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc
        ∑ z, ∑ y, (P ^ ℓ) x z * P z y
            = ∑ z, (P ^ ℓ) x z * ∑ y, P z y := by
                refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ z, (P ^ ℓ) x z * 1 := by simp_rw [hP.2]
        _ = 1 := by simpa using ih.2 x

lemma principalSubmatrix_nonneg {V : Type*} [DecidableEq V]
    {P : Matrix V V ℝ} (hP : ∀ x y, 0 ≤ P x y) (X : Finset V) (x y : V) :
    0 ≤ principalSubmatrix P X x y := by
  unfold principalSubmatrix
  split_ifs
  · exact hP x y
  · exact le_rfl

lemma principalSubmatrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : ∀ x y, 0 ≤ P x y) (X : Finset V) :
    ∀ ℓ x y, 0 ≤ ((principalSubmatrix P X) ^ ℓ) x y
  | 0, x, y => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | ℓ + 1, x, y => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ =>
      mul_nonneg (principalSubmatrix_pow_nonneg hP X ℓ x z)
        (principalSubmatrix_nonneg hP X z y)

lemma principalSubmatrix_pow_apply_succ {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (X : Finset V) (t : ℕ) (x : V) {y : V} (hy : y ∈ X) :
    ((principalSubmatrix P X) ^ (t + 1)) x y =
      ∑ z ∈ X, ((principalSubmatrix P X) ^ t) x z * P z y := by
  rw [pow_succ, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ X)]
  · refine Finset.sum_congr rfl fun z hz => ?_
    simp [principalSubmatrix, hz, hy]
  · intro z _ hz
    simp [principalSubmatrix, hz]

/-- Exact telescoping identity: for row-stochastic `P` and `x ∈ X`, the `ℓ`-step escape
probability equals `1 - ∑_{y ∈ X} (Q ^ ℓ)_{xy}`. -/
theorem escapeProb_eq_one_sub_stay {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsRowStochastic P) (X : Finset V) (ℓ : ℕ) {x : V} (hx : x ∈ X) :
    escapeProb P X ℓ x = 1 - ∑ y ∈ X, ((principalSubmatrix P X) ^ ℓ) x y := by
  induction ℓ with
  | zero =>
    unfold escapeProb
    rw [pow_zero]
    simp [Matrix.one_apply, hx]
  | succ t ih =>
    unfold escapeProb at ih ⊢
    rw [Finset.sum_range_succ, ih]
    have hstep :
        ∑ y ∈ X, ((principalSubmatrix P X) ^ (t + 1)) x y =
          ∑ z ∈ X, ((principalSubmatrix P X) ^ t) x z * ∑ y ∈ X, P z y := by
      calc
        ∑ y ∈ X, ((principalSubmatrix P X) ^ (t + 1)) x y
            = ∑ y ∈ X, ∑ z ∈ X, ((principalSubmatrix P X) ^ t) x z * P z y :=
                Finset.sum_congr rfl fun y hy => principalSubmatrix_pow_apply_succ P X t x hy
        _ = ∑ z ∈ X, ∑ y ∈ X, ((principalSubmatrix P X) ^ t) x z * P z y := Finset.sum_comm
        _ = ∑ z ∈ X, ((principalSubmatrix P X) ^ t) x z * ∑ y ∈ X, P z y :=
                Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    have hcompl : ∀ z : V, ∑ y ∈ Xᶜ, P z y = 1 - ∑ y ∈ X, P z y := by
      intro z
      have htot := hP.2 z
      rw [← Finset.sum_add_sum_compl X] at htot
      linarith
    have hdiff :
        ∑ z ∈ X, ((principalSubmatrix P X) ^ t) x z * ∑ y ∈ Xᶜ, P z y =
          (∑ z ∈ X, ((principalSubmatrix P X) ^ t) x z) -
            ∑ y ∈ X, ((principalSubmatrix P X) ^ (t + 1)) x y := by
      simp_rw [hcompl, mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [hstep]
    linarith

lemma escapeProb_one_eq {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (X : Finset V) {x : V} (hx : x ∈ X) :
    escapeProb P X 1 x = ∑ y ∈ Xᶜ, P x y := by
  unfold escapeProb
  simp [pow_zero, Matrix.one_apply, hx]

/-- Section 7 Lemma 7.1 principal-submatrix escape theorem:
if `Q = P[X, X]` has `ℓ`-step stay probability `≤ α` for all `x ∈ X`, then:
(1) every `x ∈ X` has `ℓ`-step escape probability `≥ 1 - α`,
(2) every nonempty `S ⊆ X` contains an element `x ∈ S` with escape probability `≥ 1 - α`,
(3) every `S ⊆ X` satisfies `∑_{x ∈ S} escapeProb P X ℓ x ≥ (1 - α) * S.card`. -/
theorem principal_submatrix_escape {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsRowStochastic P) (X : Finset V) (ℓ : ℕ) (α : ℝ)
    (hstay : ∀ x ∈ X, ∑ y ∈ X, ((principalSubmatrix P X) ^ ℓ) x y ≤ α) :
    (∀ x ∈ X, 1 - α ≤ escapeProb P X ℓ x) ∧
    (∀ S : Finset V, S ⊆ X → S.Nonempty → ∃ x ∈ S, 1 - α ≤ escapeProb P X ℓ x) ∧
    (∀ S : Finset V, S ⊆ X → (1 - α) * (S.card : ℝ) ≤ ∑ x ∈ S, escapeProb P X ℓ x) := by
  have hpt : ∀ x ∈ X, 1 - α ≤ escapeProb P X ℓ x := by
    intro x hx
    rw [escapeProb_eq_one_sub_stay hP X ℓ hx]
    linarith [hstay x hx]
  refine ⟨hpt, ?_, ?_⟩
  · intro S hS ⟨x, hx⟩
    exact ⟨x, hx, hpt x (hS hx)⟩
  · intro S hS
    calc
      (1 - α) * (S.card : ℝ) = ∑ _x ∈ S, (1 - α) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S, escapeProb P X ℓ x :=
        Finset.sum_le_sum fun x hx => hpt x (hS hx)

/-- One-step specialization (`ℓ = 1`) of `principal_submatrix_escape`:
if `∀ x ∈ X, ∑_{y ∈ X} Q x y ≤ α`, then for every `S ⊆ X`,
`(1 - α) * S.card ≤ ∑_{x ∈ S} ∑_{y ∈ Xᶜ} P x y`. -/
theorem principal_submatrix_escape_one {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsRowStochastic P) (X : Finset V) (α : ℝ)
    (hstay : ∀ x ∈ X, ∑ y ∈ X, principalSubmatrix P X x y ≤ α) :
    (∀ S : Finset V, S ⊆ X → (1 - α) * (S.card : ℝ) ≤ ∑ x ∈ S, ∑ y ∈ Xᶜ, P x y) ∧
    (∀ S : Finset V, S ⊆ X → S.Nonempty → ∃ x ∈ S, 1 - α ≤ ∑ y ∈ Xᶜ, P x y) := by
  have hstay1 : ∀ x ∈ X, ∑ y ∈ X, ((principalSubmatrix P X) ^ 1) x y ≤ α := by
    simpa [pow_one] using hstay
  have hesc := principal_submatrix_escape hP X 1 α hstay1
  constructor
  · intro S hS
    have hsum := hesc.2.2 S hS
    have hcongr : ∑ x ∈ S, escapeProb P X 1 x = ∑ x ∈ S, ∑ y ∈ Xᶜ, P x y :=
      Finset.sum_congr rfl fun x hx => escapeProb_one_eq P X (hS hx)
    linarith
  · intro S hS hne
    rcases hesc.2.1 S hS hne with ⟨x, hx, hle⟩
    rw [escapeProb_one_eq P X (hS hx)] at hle
    exact ⟨x, hx, hle⟩

lemma matrix_pow_mulVec_eigen {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (u : V → ℝ) (lam : ℝ) (hu : Q *ᵥ u = lam • u) :
    ∀ ℓ : ℕ, (Q ^ ℓ) *ᵥ u = (lam ^ ℓ) • u
  | 0 => by simp
  | ℓ + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, matrix_pow_mulVec_eigen Q u lam hu ℓ,
      Matrix.mulVec_smul, hu, smul_smul, mul_comm, pow_succ']

/-- Section 7 Lemma 7.1 degree-weighted spectral-radius operator norm bound:
if `Q` is nonnegative and self-adjoint in the positive degree inner product `d`
(`d_x Q_{xy} = d_y Q_{yx}`) and every row sum of `Q ^ ℓ` (`ℓ ≥ 1`) is at most `α ≥ 0`,
then `‖Q f‖_d^2 ≤ α^(2 / ℓ) ‖f‖_d^2` for all `f : V → ℝ`. -/
theorem principal_submatrix_spectral_norm_bound {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (d : V → ℝ) (ℓ : ℕ) (α : ℝ)
    (hℓ : 1 ≤ ℓ) (hα : 0 ≤ α)
    (hd : ∀ x, 0 < d x)
    (hQ_nonneg : ∀ x y, 0 ≤ Q x y)
    (hQ_symm : ∀ x y, d x * Q x y = d y * Q y x)
    (hrow : ∀ x, ∑ y, (Q ^ ℓ) x y ≤ α) (f : V → ℝ) :
    ∑ x, d x * (∑ y, Q x y * f y) ^ 2 ≤
      α ^ ((2 : ℝ) / (ℓ : ℝ)) * ∑ x, d x * (f x) ^ 2 := by
  let A : Matrix V V ℝ := fun x y => Real.sqrt (d x) * Q x y / Real.sqrt (d y)
  have hsq_pos : ∀ x, 0 < Real.sqrt (d x) := fun x => Real.sqrt_pos.mpr (hd x)
  have hsq_ne : ∀ x, Real.sqrt (d x) ≠ 0 := fun x => ne_of_gt (hsq_pos x)
  have hA_herm : A.IsHermitian := by
    change Aᴴ = A
    ext x y
    change star (A y x) = A x y
    simp only [star_trivial, A]
    have hdx : Real.sqrt (d x) ^ 2 = d x := Real.sq_sqrt (le_of_lt (hd x))
    have hdy : Real.sqrt (d y) ^ 2 = d y := Real.sq_sqrt (le_of_lt (hd y))
    have hs := hQ_symm y x
    field_simp [hsq_ne x, hsq_ne y]
    rw [hdx, hdy, hs]
  have hQpow_nonneg : ∀ t x y, 0 ≤ (Q ^ t) x y := by
    intro t
    induction t with
    | zero =>
      intro x y
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ t ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hQ_nonneg z y)
  have heig_bound : ∀ j : V, (hA_herm.eigenvalues j) ^ 2 ≤ α ^ ((2 : ℝ) / (ℓ : ℝ)) := by
    intro j
    set lam := hA_herm.eigenvalues j
    let v : V → ℝ := ⇑(hA_herm.eigenvectorBasis j)
    have hv_eq : A *ᵥ v = lam • v := hA_herm.mulVec_eigenvectorBasis j
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hnorm := hA_herm.eigenvectorBasis.orthonormal.1 j
      have hzero : hA_herm.eigenvectorBasis j = 0 := by
        ext x
        exact congrFun hv0 x
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    let u : V → ℝ := fun x => v x / Real.sqrt (d x)
    have hu_ne : ∃ x₀ : V, u x₀ ≠ 0 := by
      by_contra h
      push Not at h
      apply hv_ne
      ext x
      have hx := h x
      exact (div_eq_zero_iff.mp hx).resolve_right (hsq_ne x)
    have hu_eigen : Q *ᵥ u = lam • u := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u]
      have hxA : (A *ᵥ v) x = lam * v x := congrFun hv_eq x
      simp only [Matrix.mulVec, dotProduct, A] at hxA
      have hrewrite :
          ∑ y, Q x y * (v y / Real.sqrt (d y)) =
            (∑ y, Real.sqrt (d x) * Q x y / Real.sqrt (d y) * v y) / Real.sqrt (d x) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp [hsq_ne x, hsq_ne y]
      rw [hrewrite, hxA]
      ring
    have hu_pow : (Q ^ ℓ) *ᵥ u = (lam ^ ℓ) • u := matrix_pow_mulVec_eigen Q u lam hu_eigen ℓ
    rcases hu_ne with ⟨x₀, hx₀⟩
    have huniv_ne : (Finset.univ : Finset V).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
    obtain ⟨xm, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun x => |u x|) huniv_ne
    have hxm_pos : 0 < |u xm| := lt_of_lt_of_le (abs_pos.mpr hx₀) (hmax x₀ (Finset.mem_univ x₀))
    have hle_abs : |lam| ^ ℓ * |u xm| ≤ α * |u xm| := by
      calc
        |lam| ^ ℓ * |u xm| = |lam ^ ℓ * u xm| := by rw [abs_mul, abs_pow]
        _ = |((Q ^ ℓ) *ᵥ u) xm| := by rw [congrFun hu_pow xm]; simp
        _ = |∑ y, (Q ^ ℓ) xm y * u y| := rfl
        _ ≤ ∑ y, |(Q ^ ℓ) xm y * u y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y, (Q ^ ℓ) xm y * |u y| := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [abs_mul, abs_of_nonneg (hQpow_nonneg ℓ xm y)]
        _ ≤ ∑ y, (Q ^ ℓ) xm y * |u xm| :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hmax y (Finset.mem_univ y)) (hQpow_nonneg ℓ xm y)
        _ = (∑ y, (Q ^ ℓ) xm y) * |u xm| := (Finset.sum_mul _ _ _).symm
        _ ≤ α * |u xm| := mul_le_mul_of_nonneg_right (hrow xm) (le_of_lt hxm_pos)
    have habs_pow : |lam| ^ ℓ ≤ α := le_of_mul_le_mul_right hle_abs hxm_pos
    have hsq_pow : (lam ^ 2) ^ ℓ ≤ α ^ 2 := by
      calc
        (lam ^ 2) ^ ℓ = (|lam| ^ 2) ^ ℓ := by rw [sq_abs]
        _ = (|lam| ^ ℓ) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ α ^ 2 := pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) habs_pow 2
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_le : ((lam ^ 2) ^ (ℓ : ℝ)) ^ ((ℓ : ℝ)⁻¹) ≤ (α ^ (2 : ℝ)) ^ ((ℓ : ℝ)⁻¹) := by
      refine Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg _) _) ?_ (inv_nonneg.mpr (le_of_lt hℓ_pos))
      simpa only [Real.rpow_natCast, Real.rpow_two] using hsq_pow
    have hlhs : ((lam ^ 2) ^ (ℓ : ℝ)) ^ ((ℓ : ℝ)⁻¹) = lam ^ 2 := by
      rw [← Real.rpow_mul (sq_nonneg _), mul_inv_cancel₀ (ne_of_gt hℓ_pos), Real.rpow_one]
    have hrhs : (α ^ (2 : ℝ)) ^ ((ℓ : ℝ)⁻¹) = α ^ ((2 : ℝ) / (ℓ : ℝ)) := by
      rw [← Real.rpow_mul hα, div_eq_mul_inv]
    linarith
  let U : Matrix V V ℝ := (hA_herm.eigenvectorUnitary : Matrix V V ℝ)
  have hU_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * Matrix.diagonal hA_herm.eigenvalues * Uᵀ := by
    have h := hA_herm.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  have hU_iso : ∀ w : V → ℝ, ∑ x, ((U *ᵥ w) x) ^ 2 = ∑ x, (w x) ^ 2 := by
    intro w
    have hdot : dotProduct (U *ᵥ w) (U *ᵥ w) = dotProduct w w := by
      calc
        dotProduct (U *ᵥ w) (U *ᵥ w) = dotProduct ((U *ᵥ w) ᵥ* U) w :=
          Matrix.dotProduct_mulVec (U *ᵥ w) U w
        _ = dotProduct (Uᵀ *ᵥ (U *ᵥ w)) w := by rw [Matrix.mulVec_transpose]
        _ = dotProduct ((Uᵀ * U) *ᵥ w) w := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct w w := by rw [hU_mul, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  have hUt_iso : ∀ w : V → ℝ, ∑ x, ((Uᵀ *ᵥ w) x) ^ 2 = ∑ x, (w x) ^ 2 := by
    intro w
    have hU_mul' : U * Uᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hA_herm.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hdot : dotProduct (Uᵀ *ᵥ w) (Uᵀ *ᵥ w) = dotProduct w w := by
      calc
        dotProduct (Uᵀ *ᵥ w) (Uᵀ *ᵥ w) = dotProduct ((Uᵀ *ᵥ w) ᵥ* Uᵀ) w :=
          Matrix.dotProduct_mulVec (Uᵀ *ᵥ w) Uᵀ w
        _ = dotProduct (U *ᵥ (Uᵀ *ᵥ w)) w := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = dotProduct ((U * Uᵀ) *ᵥ w) w := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct w w := by rw [hU_mul', Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  let g : V → ℝ := fun x => Real.sqrt (d x) * f x
  have hAg : ∀ x, (A *ᵥ g) x = Real.sqrt (d x) * ∑ y, Q x y * f y := by
    intro x
    simp only [Matrix.mulVec, dotProduct, A, g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    field_simp [hsq_ne y]
  have hlhs_eq : ∑ x, d x * (∑ y, Q x y * f y) ^ 2 = ∑ x, ((A *ᵥ g) x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hAg x, mul_pow, Real.sq_sqrt (le_of_lt (hd x))]
  have hrhs_eq : ∑ x, d x * (f x) ^ 2 = ∑ x, (g x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [g, mul_pow, Real.sq_sqrt (le_of_lt (hd x))]
  rw [hlhs_eq, hrhs_eq]
  let z : V → ℝ := Uᵀ *ᵥ g
  have hA_mul : A *ᵥ g = U *ᵥ (Matrix.diagonal hA_herm.eigenvalues *ᵥ z) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hA_mul, hU_iso]
  calc
    ∑ j, ((Matrix.diagonal hA_herm.eigenvalues *ᵥ z) j) ^ 2
        = ∑ j, (hA_herm.eigenvalues j) ^ 2 * (z j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mulVec_diagonal, mul_pow]
    _ ≤ ∑ j, α ^ ((2 : ℝ) / (ℓ : ℝ)) * (z j) ^ 2 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (heig_bound j) (sq_nonneg _)
    _ = α ^ ((2 : ℝ) / (ℓ : ℝ)) * ∑ j, (z j) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = α ^ ((2 : ℝ) / (ℓ : ℝ)) * ∑ x, (g x) ^ 2 := by rw [hUt_iso g]

/-- Section 7 Lemma 7.1 spectral-radius expansion inequality:
from `c * ∑_{x ∈ S} d_x ≤ ∑_{x ∈ S} ∑_{y ∈ Y} d_x Q_{xy}` and `‖Q‖_{d→d}^2 ≤ α^(2/ℓ)`,
Cauchy-Schwarz yields `c^2 * (∑_{x ∈ S} d_x) ≤ α^(2/ℓ) * (∑_{y ∈ Y} d_y)`. -/
theorem principal_submatrix_spectral_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (d : V → ℝ) (ℓ : ℕ) (α c : ℝ)
    (hℓ : 1 ≤ ℓ) (hα : 0 ≤ α) (hc : 0 ≤ c)
    (hd : ∀ x, 0 < d x)
    (hQ_nonneg : ∀ x y, 0 ≤ Q x y)
    (hQ_symm : ∀ x y, d x * Q x y = d y * Q y x)
    (hrow : ∀ x, ∑ y, (Q ^ ℓ) x y ≤ α)
    (S Y : Finset V)
    (hcut : c * ∑ x ∈ S, d x ≤ ∑ x ∈ S, ∑ y ∈ Y, d x * Q x y) :
    c ^ 2 * ∑ x ∈ S, d x ≤ α ^ ((2 : ℝ) / (ℓ : ℝ)) * ∑ y ∈ Y, d y := by
  let f : V → ℝ := fun y => if y ∈ Y then 1 else 0
  have hQ_f : ∀ x, ∑ y, Q x y * f y = ∑ y ∈ Y, Q x y := by
    intro x
    simp [f, Finset.sum_ite_mem]
  have hnorm_f : ∑ y, d y * (f y) ^ 2 = ∑ y ∈ Y, d y := by
    have : ∀ y, d y * (f y) ^ 2 = if y ∈ Y then d y else 0 := by
      intro y; by_cases hy : y ∈ Y <;> simp [f, hy]
    simp_rw [this]
    simp
  have hcut' : c * ∑ x ∈ S, d x ≤ ∑ x ∈ S, d x * (∑ y, Q x y * f y) := by
    calc
      c * ∑ x ∈ S, d x ≤ ∑ x ∈ S, ∑ y ∈ Y, d x * Q x y := hcut
      _ = ∑ x ∈ S, d x * ∑ y ∈ Y, Q x y :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x ∈ S, d x * ∑ y, Q x y * f y :=
          Finset.sum_congr rfl fun x _ => by rw [hQ_f x]
  have hCS :
      (∑ x ∈ S, d x * (∑ y, Q x y * f y)) ^ 2 ≤
        (∑ x ∈ S, d x) * ∑ x ∈ S, d x * (∑ y, Q x y * f y) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun x => Real.sqrt (d x)) (fun x => Real.sqrt (d x) * ∑ y, Q x y * f y)
    have h1 : ∀ x ∈ S, Real.sqrt (d x) * (Real.sqrt (d x) * ∑ y, Q x y * f y) =
        d x * ∑ y, Q x y * f y := by
      intro x _
      rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (hd x))]
    have h2 : ∀ x ∈ S, (Real.sqrt (d x)) ^ 2 = d x :=
      fun x _ => Real.sq_sqrt (le_of_lt (hd x))
    have h3 : ∀ x ∈ S, (Real.sqrt (d x) * ∑ y, Q x y * f y) ^ 2 =
        d x * (∑ y, Q x y * f y) ^ 2 := by
      intro x _
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hd x))]
    simpa only [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3] using h
  have hsub :
      ∑ x ∈ S, d x * (∑ y, Q x y * f y) ^ 2 ≤ ∑ x, d x * (∑ y, Q x y * f y) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (le_of_lt (hd x)) (sq_nonneg _)
  have hspec := principal_submatrix_spectral_norm_bound Q d ℓ α hℓ hα hd hQ_nonneg hQ_symm hrow f
  rw [hnorm_f] at hspec
  set D_S := ∑ x ∈ S, d x
  set D_Y := ∑ y ∈ Y, d y
  by_cases hS : S.Nonempty
  · have hDS_pos : 0 < D_S := Finset.sum_pos (fun x _ => hd x) hS
    have hsq_le : (c * D_S) ^ 2 ≤ D_S * (α ^ ((2 : ℝ) / (ℓ : ℝ)) * D_Y) := by
      calc
        (c * D_S) ^ 2 ≤ (∑ x ∈ S, d x * ∑ y, Q x y * f y) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hc (le_of_lt hDS_pos)) hcut' 2
        _ ≤ D_S * ∑ x ∈ S, d x * (∑ y, Q x y * f y) ^ 2 := hCS
        _ ≤ D_S * ∑ x, d x * (∑ y, Q x y * f y) ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (le_of_lt hDS_pos)
        _ ≤ D_S * (α ^ ((2 : ℝ) / (ℓ : ℝ)) * D_Y) :=
          mul_le_mul_of_nonneg_left hspec (le_of_lt hDS_pos)
    have hmul : D_S * (c ^ 2 * D_S) ≤ D_S * (α ^ ((2 : ℝ) / (ℓ : ℝ)) * D_Y) := by
      linarith [show (c * D_S) ^ 2 = D_S * (c ^ 2 * D_S) by ring]
    exact le_of_mul_le_mul_left hmul hDS_pos
  · have hDS0 : D_S = 0 := by simp [D_S, Finset.not_nonempty_iff_eq_empty.mp hS]
    rw [hDS0, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hα _) (Finset.sum_nonneg fun y _ => le_of_lt (hd y))

/-- Section 7 Lemma 7.1 Hall `k`-star expansion on a type `A` via Mathlib's Hall Marriage Theorem:
if every finite `S : Finset A` satisfies `k * S.card ≤ (S.biUnion N).card`, then there exists
`f : A → Fin k → B` mapping every `(a, i)` into `N a` with all chosen neighbors pairwise distinct
(forming vertex-disjoint `k`-stars). -/
theorem hall_star_expansion_type {A B : Type*} [DecidableEq A] [DecidableEq B]
    (N : A → Finset B) (k : ℕ)
    (hexp : ∀ S : Finset A, k * S.card ≤ (S.biUnion N).card) :
    ∃ f : A → Fin k → B,
      (∀ a : A, ∀ i : Fin k, f a i ∈ N a) ∧
      (∀ a₁ : A, ∀ i₁ : Fin k, ∀ a₂ : A, ∀ i₂ : Fin k,
        f a₁ i₁ = f a₂ i₂ → a₁ = a₂ ∧ i₁ = i₂) := by
  let t : A × Fin k → Finset B := fun p => N p.1
  have hhall : ∀ U : Finset (A × Fin k), U.card ≤ (U.biUnion t).card := by
    intro U
    let S : Finset A := U.image Prod.fst
    have hU_le : U.card ≤ k * S.card := by
      have hsub : U ⊆ S ×ˢ (Finset.univ : Finset (Fin k)) := by
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_univ _⟩
      calc
        U.card ≤ (S ×ˢ (Finset.univ : Finset (Fin k))).card := Finset.card_le_card hsub
        _ = S.card * k := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ = k * S.card := mul_comm _ _
    have hbiU : S.biUnion N = U.biUnion t := by
      ext b
      simp only [Finset.mem_biUnion, S, Finset.mem_image, t]
      constructor
      · rintro ⟨a, ⟨p, hp, rfl⟩, hb⟩
        exact ⟨p, hp, hb⟩
      · rintro ⟨p, hp, hb⟩
        exact ⟨p.1, ⟨p, hp, rfl⟩, hb⟩
    rw [← hbiU]
    exact le_trans hU_le (hexp S)
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨fun a i => g (a, i), fun a i => hg_mem (a, i), ?_⟩
  intro a₁ i₁ a₂ i₂ heq
  have hp := hg_inj heq
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- Section 7 Lemma 7.1 Hall `k`-star expansion on a finite subset `A : Finset α`:
if every `S ⊆ A` satisfies `k * S.card ≤ (S.biUnion N).card`, then there exist vertex-disjoint
`k`-stars `f : {a // a ∈ A} → Fin k → β` inside the bipartite graph `(A, β)`. -/
theorem hall_star_expansion {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (N : α → Finset β) (k : ℕ)
    (hexp : ∀ S ⊆ A, k * S.card ≤ (S.biUnion N).card) :
    ∃ f : {a // a ∈ A} → Fin k → β,
      (∀ a : {a // a ∈ A}, ∀ i : Fin k, f a i ∈ N a.1) ∧
      (∀ a₁ : {a // a ∈ A}, ∀ i₁ : Fin k, ∀ a₂ : {a // a ∈ A}, ∀ i₂ : Fin k,
        f a₁ i₁ = f a₂ i₂ → a₁ = a₂ ∧ i₁ = i₂) := by
  let N' : {a // a ∈ A} → Finset β := fun a => N a.1
  have hexp' : ∀ U : Finset {a // a ∈ A}, k * U.card ≤ (U.biUnion N').card := by
    intro U
    let S : Finset α := U.image Subtype.val
    have hS_sub : S ⊆ A := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
      exact x.2
    have hcard : S.card = U.card := Finset.card_image_of_injective U Subtype.val_injective
    have hbiU : S.biUnion N = U.biUnion N' := by
      ext b
      simp only [Finset.mem_biUnion, S, Finset.mem_image, N']
      constructor
      · rintro ⟨a, ⟨x, hx, rfl⟩, hb⟩
        exact ⟨x, hx, hb⟩
      · rintro ⟨x, hx, hb⟩
        exact ⟨x.1, ⟨x, hx, rfl⟩, hb⟩
    rw [← hcard, ← hbiU]
    exact hexp S hS_sub
  exact hall_star_expansion_type N' k hexp'

/-- Equivalent `k`-injections formulation of `hall_star_expansion`:
there exist `k` pairwise-disjoint injections `g : Fin k → {a // a ∈ A} → β` with `g i a ∈ N a`. -/
theorem hall_star_disjoint_injections {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (N : α → Finset β) (k : ℕ)
    (hexp : ∀ S ⊆ A, k * S.card ≤ (S.biUnion N).card) :
    ∃ g : Fin k → {a // a ∈ A} → β,
      (∀ i a, g i a ∈ N a.1) ∧
      (∀ i, Function.Injective (g i)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → ∀ a₁ a₂, g i₁ a₁ ≠ g i₂ a₂) := by
  obtain ⟨f, hf_mem, hf_inj⟩ := hall_star_expansion A N k hexp
  refine ⟨fun i a => f a i, fun i a => hf_mem a i, ?_, ?_⟩
  · intro i a₁ a₂ heq
    exact (hf_inj a₁ i a₂ i heq).1
  · intro i₁ i₂ hne a₁ a₂ heq
    exact hne (hf_inj a₁ i₁ a₂ i₂ heq).2

/-- Total-function wrapper for `hall_star_expansion` when `β` is nonempty:
returns `f : α → Fin k → β`. -/
theorem hall_star_expansion_fun {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (A : Finset α) (N : α → Finset β) (k : ℕ)
    (hexp : ∀ S ⊆ A, k * S.card ≤ (S.biUnion N).card) :
    ∃ f : α → Fin k → β,
      (∀ a ∈ A, ∀ i : Fin k, f a i ∈ N a) ∧
      (∀ a₁ ∈ A, ∀ i₁ : Fin k, ∀ a₂ ∈ A, ∀ i₂ : Fin k,
        f a₁ i₁ = f a₂ i₂ → a₁ = a₂ ∧ i₁ = i₂) := by
  obtain ⟨f₀, hf_mem, hf_inj⟩ := hall_star_expansion A N k hexp
  refine ⟨fun a i => if h : a ∈ A then f₀ ⟨a, h⟩ i else Classical.arbitrary β, ?_, ?_⟩
  · intro a ha i
    simp [ha, hf_mem ⟨a, ha⟩ i]
  · intro a₁ ha₁ i₁ a₂ ha₂ i₂ heq
    simp only [ha₁, ha₂, ↓reduceDIte] at heq
    have ⟨ha, hi⟩ := hf_inj ⟨a₁, ha₁⟩ i₁ ⟨a₂, ha₂⟩ i₂ heq
    exact ⟨congrArg Subtype.val ha, hi⟩

/-- Iterated Hall `k`-star expansion (Lemma 7.1 tree leaf growth):
if every subset `S` of vertices within the `t`-step reachable layers expands by factor `k`,
then every root `a ∈ A` obtains a disjoint leaf set `L a` of cardinality `k ^ t`
consisting of `t`-step reachable vertices, pairwise disjoint across distinct roots in `A`. -/
theorem hall_tree_leaf_growth {V : Type*} [DecidableEq V]
    (A : Finset V) (N : V → Finset V) (k : ℕ) :
    ∀ t : ℕ,
      (∀ S : Finset V, k * S.card ≤ (S.biUnion N).card) →
      ∃ L : V → Finset V,
        (∀ a ∈ A, (L a).card = k ^ t) ∧
        (∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (L a₁) (L a₂)) := by
  intro t hexp
  induction t with
  | zero =>
    refine ⟨fun a => {a}, fun a _ => by simp, ?_⟩
    intro a₁ _ a₂ _ hne
    exact Finset.disjoint_singleton.mpr hne
  | succ t ih =>
    obtain ⟨L, hcard, hdisj⟩ := ih
    let U : Finset V := A.biUnion L
    obtain ⟨f, hf_mem, hf_inj⟩ := hall_star_expansion U N k (fun S _ => hexp S)
    let L' : V → Finset V := fun a =>
      (L a).biUnion (fun u =>
        if hu : u ∈ U then Finset.univ.image (fun i : Fin k => f ⟨u, hu⟩ i) else ∅)
    have hL'_eq : ∀ a ∈ A,
        L' a = (L a).biUnion (fun u =>
          if hu : u ∈ U then Finset.univ.image (fun i : Fin k => f ⟨u, hu⟩ i) else ∅) :=
      fun _ _ => rfl
    have hmem_U : ∀ a ∈ A, ∀ u ∈ L a, u ∈ U :=
      fun a ha u hu => Finset.mem_biUnion.mpr ⟨a, ha, hu⟩
    have hcard_L' : ∀ a ∈ A, (L' a).card = k ^ (t + 1) := by
      intro a ha
      rw [hL'_eq a ha, Finset.card_biUnion]
      · have hterm : ∀ u ∈ L a,
            (if hu : u ∈ U then Finset.univ.image (fun i : Fin k => f ⟨u, hu⟩ i) else ∅).card = k := by
          intro u hu
          have huU : u ∈ U := hmem_U a ha u hu
          simp only [huU, ↓reduceDIte]
          rw [Finset.card_image_of_injective]
          · simp
          · intro i₁ i₂ heq
            exact (hf_inj ⟨u, huU⟩ i₁ ⟨u, huU⟩ i₂ heq).2
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcard a ha, pow_succ]
      · intro u₁ hu₁ u₂ hu₂ hne
        have hu₁U : u₁ ∈ U := hmem_U a ha u₁ hu₁
        have hu₂U : u₂ ∈ U := hmem_U a ha u₂ hu₂
        dsimp only [Function.onFun]
        simp only [hu₁U, hu₂U, ↓reduceDIte]
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        rcases Finset.mem_image.mp hv₁ with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hv₂ with ⟨i₂, _, heq⟩
        have hsub := (hf_inj ⟨u₂, hu₂U⟩ i₂ ⟨u₁, hu₁U⟩ i₁ heq).1
        exact hne (congrArg Subtype.val hsub).symm
    have hdisj_L' : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (L' a₁) (L' a₂) := by
      intro a₁ ha₁ a₂ ha₂ hne
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_biUnion.mp hv₁ with ⟨u₁, hu₁, hv₁'⟩
      rcases Finset.mem_biUnion.mp hv₂ with ⟨u₂, hu₂, hv₂'⟩
      have hu₁U : u₁ ∈ U := hmem_U a₁ ha₁ u₁ hu₁
      have hu₂U : u₂ ∈ U := hmem_U a₂ ha₂ u₂ hu₂
      simp only [hu₁U, ↓reduceDIte] at hv₁'
      simp only [hu₂U, ↓reduceDIte] at hv₂'
      rcases Finset.mem_image.mp hv₁' with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hv₂' with ⟨i₂, _, heq⟩
      have hu_eq : u₂ = u₁ := congrArg Subtype.val (hf_inj ⟨u₂, hu₂U⟩ i₂ ⟨u₁, hu₁U⟩ i₁ heq).1
      subst hu_eq
      exact Finset.disjoint_left.mp (hdisj a₁ ha₁ a₂ ha₂ hne) hu₁ hu₂
    exact ⟨L', hcard_L', hdisj_L'⟩

end Section7

/-! ## Section 8 (Lemma 8.2): Doubly-Stochastic Collision and Support-Preservation Bounds -/

section Section8DoublyStochastic

/-- A finite matrix `Q : Matrix V V ℝ` is doubly stochastic if entries are nonnegative
and all row sums and column sums equal `1`. -/
def IsDoublyStochastic {V : Type*} [Fintype V] (Q : Matrix V V ℝ) : Prop :=
  (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j, Q i j = 1) ∧ (∀ j, ∑ i, Q i j = 1)

lemma IsDoublyStochastic.transpose {V : Type*} [Fintype V]
    {Q : Matrix V V ℝ} (hQ : IsDoublyStochastic Q) :
    IsDoublyStochastic Qᵀ :=
  ⟨fun i j => hQ.1 j i, fun i => hQ.2.2 i, fun j => hQ.2.1 j⟩

lemma IsDoublyStochastic.mul {V : Type*} [Fintype V]
    {Q₁ Q₂ : Matrix V V ℝ} (h₁ : IsDoublyStochastic Q₁) (h₂ : IsDoublyStochastic Q₂) :
    IsDoublyStochastic (Q₁ * Q₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h₁.1 i k) (h₂.1 k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ k, ∑ j, Q₁ i k * Q₂ k j = ∑ k, Q₁ i k * ∑ j, Q₂ k j :=
        Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k, Q₁ i k * 1 := by simp_rw [h₂.2.1]
      _ = 1 := by simpa using h₁.2.1 i
  · intro j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ k, ∑ i, Q₁ i k * Q₂ k j = ∑ k, (∑ i, Q₁ i k) * Q₂ k j :=
        Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ k, 1 * Q₂ k j := by simp_rw [h₁.2.2]
      _ = 1 := by simpa using h₂.2.2 j

lemma IsDoublyStochastic.pow {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} (hQ : IsDoublyStochastic Q) :
    ∀ n : ℕ, IsDoublyStochastic (Q ^ n)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · intro i; simp [pow_zero, Matrix.one_apply]
    · intro j; simp [pow_zero, Matrix.one_apply]
  | n + 1 => by
    rw [pow_succ]
    exact (hQ.pow n).mul hQ

/-- Section 8 Lemma 8.2: L2 contraction of any finite doubly stochastic matrix `Q`:
`∑_i (∑_j Q i j * f j)^2 ≤ ∑_j (f j)^2`. -/
theorem doubly_stochastic_l2_contraction {V : Type*} [Fintype V]
    (Q : Matrix V V ℝ) (hQ : IsDoublyStochastic Q) (f : V → ℝ) :
    ∑ i, (∑ j, Q i j * f j) ^ 2 ≤ ∑ j, (f j) ^ 2 := by
  have hjensen : ∀ i, (∑ j, Q i j * f j) ^ 2 ≤ ∑ j, Q i j * (f j) ^ 2 := by
    intro i
    have hnonneg : 0 ≤ ∑ j, ∑ k, Q i j * Q i k * (f j - f k) ^ 2 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (hQ.1 i j) (hQ.1 i k)) (sq_nonneg _)
    have hexpand :
        ∑ j, ∑ k, Q i j * Q i k * (f j - f k) ^ 2 =
          2 * (∑ j, Q i j * (f j) ^ 2) - 2 * (∑ j, Q i j * f j) ^ 2 := by
      have hsub : ∀ j k,
          Q i j * Q i k * (f j - f k) ^ 2 =
            Q i j * (f j) ^ 2 * Q i k + Q i j * (Q i k * (f k) ^ 2) -
              2 * ((Q i j * f j) * (Q i k * f k)) := by
        intro j k; ring
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s1 : ∑ j, ∑ k, Q i j * (f j) ^ 2 * Q i k = ∑ j, Q i j * (f j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, hQ.2.1 i, mul_one]
      have s2 : ∑ j, ∑ k, Q i j * (Q i k * (f k) ^ 2) = ∑ k, Q i k * (f k) ^ 2 := by
        rw [← Finset.sum_mul_sum, hQ.2.1 i, one_mul]
      have s3 : ∑ j, ∑ k, 2 * ((Q i j * f j) * (Q i k * f k)) =
          2 * (∑ j, Q i j * f j) ^ 2 := by
        calc
          ∑ j, ∑ k, 2 * ((Q i j * f j) * (Q i k * f k))
              = 2 * ∑ j, ∑ k, (Q i j * f j) * (Q i k * f k) := by
                simp_rw [← Finset.mul_sum]
          _ = 2 * ((∑ j, Q i j * f j) * ∑ k, Q i k * f k) := by
                rw [Finset.sum_mul_sum]
          _ = 2 * (∑ j, Q i j * f j) ^ 2 := by rw [sq]
      rw [s1, s2, s3]
      ring
    linarith
  calc
    ∑ i, (∑ j, Q i j * f j) ^ 2 ≤ ∑ i, ∑ j, Q i j * (f j) ^ 2 :=
      Finset.sum_le_sum fun i _ => hjensen i
    _ = ∑ j, ∑ i, Q i j * (f j) ^ 2 := Finset.sum_comm
    _ = ∑ j, (∑ i, Q i j) * (f j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j, (f j) ^ 2 := by simp_rw [hQ.2.2, one_mul]

/-- Section 8 Lemma 8.2: mean preservation of any finite doubly stochastic matrix `Q`:
`∑_i (∑_j Q i j * f j) = ∑_j f j`. -/
theorem doubly_stochastic_mean_preservation {V : Type*} [Fintype V]
    (Q : Matrix V V ℝ) (hQ : IsDoublyStochastic Q) (f : V → ℝ) :
    ∑ i, (∑ j, Q i j * f j) = ∑ j, f j := by
  rw [Finset.sum_comm]
  calc
    ∑ j, ∑ i, Q i j * f j = ∑ j, (∑ i, Q i j) * f j :=
      Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j, 1 * f j := by simp_rw [hQ.2.2]
    _ = ∑ j, f j := by simp

/-- Section 8 Lemma 8.2: for any family of pairwise disjoint subsets `D : ι → Finset V`
indexed by `s : Finset ι`:
(1) for every `v : V`, `∑ i ∈ s, ∑ y ∈ D i, Q v y ≤ 1`, and
(2) summed over all `v : V`, `∑ v, ∑ i ∈ s, ∑ y ∈ D i, Q v y = ∑ i ∈ s, (D i).card`. -/
theorem doubly_stochastic_disjoint_sum_finset {V ι : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (hQ : IsDoublyStochastic Q)
    (s : Finset ι) (D : ι → Finset V)
    (hdisj : Set.Pairwise (s : Set ι) (Function.onFun Disjoint D)) :
    (∀ v : V, ∑ i ∈ s, ∑ y ∈ D i, Q v y ≤ 1) ∧
    (∑ v : V, ∑ i ∈ s, ∑ y ∈ D i, Q v y = ∑ i ∈ s, ((D i).card : ℝ)) := by
  constructor
  · intro v
    rw [← Finset.sum_biUnion hdisj]
    calc
      ∑ y ∈ s.biUnion D, Q v y ≤ ∑ y : V, Q v y :=
        Finset.sum_le_univ_sum_of_nonneg (fun y => hQ.1 v y)
      _ = 1 := hQ.2.1 v
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (f := fun v y => Q v y)]
    calc
      ∑ y ∈ D i, ∑ v : V, Q v y = ∑ y ∈ D i, (1 : ℝ) :=
        Finset.sum_congr rfl fun y _ => hQ.2.2 y
      _ = ((D i).card : ℝ) := by simp

/-- Section 8 Lemma 8.2: `[Fintype ι]` version of `doubly_stochastic_disjoint_sum`.
For any pairwise disjoint family `D : ι → Finset V`:
(1) for every `v : V`, `∑ i, ∑ y ∈ D i, Q v y ≤ 1`, and
(2) `∑ v, ∑ i, ∑ y ∈ D i, Q v y = ∑ i, (D i).card`. -/
theorem doubly_stochastic_disjoint_sum {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (Q : Matrix V V ℝ) (hQ : IsDoublyStochastic Q)
    (D : ι → Finset V)
    (hdisj : Pairwise (Function.onFun Disjoint D)) :
    (∀ v : V, ∑ i : ι, ∑ y ∈ D i, Q v y ≤ 1) ∧
    (∑ v : V, ∑ i : ι, ∑ y ∈ D i, Q v y = ∑ i : ι, ((D i).card : ℝ)) := by
  exact doubly_stochastic_disjoint_sum_finset Q hQ Finset.univ D
    (fun i _ j _ hij => hdisj hij)

/-- Section 8 Lemma 8.2 pointwise sum preservation across doubly-stochastic evolution:
if nonnegative densities `p i y` satisfy `∑_{i ∈ s} p i y ≤ M` pointwise for all `y`,
then after evolving by `Q` (or any power `Q ^ t`), `∑_{i ∈ s} (∑_y p i y * Q y z) ≤ M`
holds pointwise for all `z`. -/
theorem doubly_stochastic_pointwise_sum_preserved {V ι : Type*} [Fintype V]
    (Q : Matrix V V ℝ) (hQ : IsDoublyStochastic Q)
    (s : Finset ι) (p : ι → V → ℝ) (M : ℝ)
    (hbound : ∀ y : V, ∑ i ∈ s, p i y ≤ M) (z : V) :
    ∑ i ∈ s, ∑ y : V, p i y * Q y z ≤ M := by
  rw [Finset.sum_comm]
  calc
    ∑ y : V, ∑ i ∈ s, p i y * Q y z
        = ∑ y : V, (∑ i ∈ s, p i y) * Q y z :=
          Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ y : V, M * Q y z :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hbound y) (hQ.1 y z)
    _ = M * ∑ y : V, Q y z := (Finset.mul_sum _ _ _).symm
    _ = M := by rw [hQ.2.2 z, mul_one]

/-- Section 8 Lemma 8.2 unique candidate end identification:
for pairwise disjoint sets `D : ι → Finset V`, every vertex `v : V` belongs to at most one `D i`. -/
theorem disjoint_sets_unique_end {V ι : Type*}
    (D : ι → Finset V) (hdisj : Pairwise (Function.onFun Disjoint D))
    (v : V) (i j : ι) (hi : v ∈ D i) (hj : v ∈ D j) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hne) hi hj

end Section8DoublyStochastic

/-! ## Section 8 (Lemma 8.1) and (6.4): Sequential Supermartingale and Rejection-Sampling Survival -/

section Section8RejectionSampling

/-- Elementary exponential bound on `[0, 1]` used in `(6.4)`:
`exp t ≤ 1 + 2 * t` for all `0 ≤ t ≤ 1`. -/
lemma s678_exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + 2 * t := by
  have he : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hconv : Real.exp ((1 - t) * 0 + t * 1) ≤ (1 - t) * Real.exp 0 + t * Real.exp 1 :=
    convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  nlinarith

/-- One-step exponential supermartingale inequality from `(6.4)`:
for any finite probability distribution `μ` on `Ω`, if `0 ≤ X ω ≤ b` (`b > 0`)
and `∑ ω, μ ω * X ω ≤ m`, then `∑ ω, μ ω * exp ((X ω - 2 * m) / b) ≤ 1`. -/
theorem exp_supermartingale_step {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (b m : ℝ) (hb : 0 < b)
    (hμ_nonneg : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω, μ ω = 1)
    (hX_nonneg : ∀ ω, 0 ≤ X ω) (hX_le : ∀ ω, X ω ≤ b)
    (hmean : ∑ ω, μ ω * X ω ≤ m) :
    ∑ ω, μ ω * Real.exp ((X ω - 2 * m) / b) ≤ 1 := by
  have h1 : ∑ ω, μ ω * Real.exp (X ω / b) ≤ 1 + 2 * m / b := by
    calc
      ∑ ω, μ ω * Real.exp (X ω / b)
          ≤ ∑ ω, μ ω * (1 + 2 * (X ω / b)) := by
            refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ_nonneg ω)
            exact s678_exp_le_one_add_two_mul
              (div_nonneg (hX_nonneg ω) (le_of_lt hb))
              ((div_le_one hb).mpr (hX_le ω))
      _ = ∑ ω, (μ ω + (2 / b) * (μ ω * X ω)) := by
            refine Finset.sum_congr rfl fun ω _ => ?_; ring
      _ = (∑ ω, μ ω) + (2 / b) * ∑ ω, μ ω * X ω := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 1 + (2 / b) * m := by
            rw [hμ_sum]
            gcongr
      _ = 1 + 2 * m / b := by ring
  have h2 : 1 + 2 * m / b ≤ Real.exp (2 * m / b) := by
    linarith [Real.add_one_le_exp (2 * m / b)]
  have hsplit : ∀ ω,
      Real.exp ((X ω - 2 * m) / b) = Real.exp (-(2 * m / b)) * Real.exp (X ω / b) := by
    intro ω
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    ∑ ω, μ ω * Real.exp ((X ω - 2 * m) / b)
        = ∑ ω, Real.exp (-(2 * m / b)) * (μ ω * Real.exp (X ω / b)) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [hsplit ω]; ring
    _ = Real.exp (-(2 * m / b)) * ∑ ω, μ ω * Real.exp (X ω / b) :=
            (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-(2 * m / b)) * Real.exp (2 * m / b) :=
            mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt (Real.exp_pos _))
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Rejection-sampling conditional expectation inflation (Section 8 Lemma 8.1):
conditioning on an acceptance event `A` of mass at least `c > 0` inflates the
normalized expectation of any nonnegative random variable `X` by at most `1 / c`. -/
theorem rejection_sampling_conditional_inflation {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ X : Ω → ℝ) (A : Finset Ω) (c : ℝ) (hc : 0 < c)
    (hμ_nonneg : ∀ ω, 0 ≤ μ ω)
    (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hacc : c ≤ ∑ ω ∈ A, μ ω) :
    (∑ ω ∈ A, μ ω * X ω) / (∑ ω ∈ A, μ ω) ≤ (1 / c) * ∑ ω, μ ω * X ω := by
  have hA_pos : 0 < ∑ ω ∈ A, μ ω := lt_of_lt_of_le hc hacc
  have hnum : ∑ ω ∈ A, μ ω * X ω ≤ ∑ ω, μ ω * X ω :=
    Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hμ_nonneg ω) (hX_nonneg ω)
  have htot_nonneg : 0 ≤ ∑ ω, μ ω * X ω :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hμ_nonneg ω) (hX_nonneg ω)
  calc
    (∑ ω ∈ A, μ ω * X ω) / (∑ ω ∈ A, μ ω)
        ≤ (∑ ω, μ ω * X ω) / (∑ ω ∈ A, μ ω) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hA_pos)
    _ ≤ (∑ ω, μ ω * X ω) / c :=
          div_le_div_of_nonneg_left htot_nonneg hc hacc
    _ = (1 / c) * ∑ ω, μ ω * X ω := by ring

/-- Exact `2/3` acceptance -> `3/2` conditional inflation specialization from Lemma 8.1. -/
theorem rejection_sampling_two_thirds_inflation {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ X : Ω → ℝ) (A : Finset Ω)
    (hμ_nonneg : ∀ ω, 0 ≤ μ ω)
    (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hacc : (2 / 3 : ℝ) ≤ ∑ ω ∈ A, μ ω) :
    (∑ ω ∈ A, μ ω * X ω) / (∑ ω ∈ A, μ ω) ≤ (3 / 2 : ℝ) * ∑ ω, μ ω * X ω := by
  have h := rejection_sampling_conditional_inflation μ X A (2 / 3) (by norm_num)
    hμ_nonneg hX_nonneg hacc
  norm_num at h
  exact h

/-- Finite-space Markov inequality: for nonnegative weights `μ` and nonnegative `X`,
the mass of `{ω | τ ≤ X ω}` is at most `(∑ ω, μ ω * X ω) / τ`. -/
theorem markov_finite_prob {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (τ : ℝ) (hτ : 0 < τ)
    (hμ_nonneg : ∀ ω, 0 ≤ μ ω) (hX_nonneg : ∀ ω, 0 ≤ X ω) :
    ∑ ω ∈ Finset.univ.filter (fun ω => τ ≤ X ω), μ ω ≤ (∑ ω, μ ω * X ω) / τ := by
  have hmul : τ * ∑ ω ∈ Finset.univ.filter (fun ω => τ ≤ X ω), μ ω ≤ ∑ ω, μ ω * X ω := by
    calc
      τ * ∑ ω ∈ Finset.univ.filter (fun ω => τ ≤ X ω), μ ω
          = ∑ ω ∈ Finset.univ.filter (fun ω => τ ≤ X ω), μ ω * τ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => mul_comm τ (μ ω)
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => τ ≤ X ω), μ ω * X ω := by
            refine Finset.sum_le_sum fun ω hω => ?_
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (hμ_nonneg ω)
      _ ≤ ∑ ω, μ ω * X ω :=
            Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hμ_nonneg ω) (hX_nonneg ω)
  exact (le_div_iff₀ hτ).mpr (by linarith)

/-- Prefix extraction on `Fin m → α` for sequential adaptive processes. -/
def histPrefix {α : Type*} {m : ℕ} (ω : Fin m → α) (t : Fin m) : Fin t.1 → α :=
  fun i => ω ⟨i.1, lt_trans i.2 t.2⟩

/-- Non-dependent append of one element to a length-`m` trajectory. -/
def snocVec {α : Type*} {m : ℕ} (h : Fin m → α) (a : α) : Fin (m + 1) → α :=
  fun i => if hi : i.1 < m then h ⟨i.1, hi⟩ else a

lemma snocVec_castSucc {α : Type*} {m : ℕ} (h : Fin m → α) (a : α) (t : Fin m) :
    snocVec h a t.castSucc = h t := by
  simp [snocVec, t.2]

lemma snocVec_last {α : Type*} {m : ℕ} (h : Fin m → α) (a : α) :
    snocVec h a (Fin.last m) = a := by
  simp [snocVec]

/-- Product-space equivalence `((Fin m → α) × α) ≃ (Fin (m + 1) → α)` via `snocVec`. -/
def finSnocEquiv (α : Type*) (m : ℕ) : ((Fin m → α) × α) ≃ (Fin (m + 1) → α) where
  toFun p := snocVec p.1 p.2
  invFun ω := (Fin.init ω, ω (Fin.last m))
  left_inv p := by
    refine Prod.ext ?_ (snocVec_last p.1 p.2)
    ext i
    exact snocVec_castSucc p.1 p.2 i
  right_inv ω := by
    ext i
    dsimp only [snocVec]
    split_ifs with hi
    · rfl
    · have hlast : i = Fin.last m := by
        ext
        simp only [Fin.val_last]
        omega
      rw [hlast]

lemma sum_fin_succ_eq_sum_snoc {α : Type*} [Fintype α] {m : ℕ}
    (G : (Fin (m + 1) → α) → ℝ) :
    ∑ ω : Fin (m + 1) → α, G ω = ∑ h : Fin m → α, ∑ a : α, G (snocVec h a) := by
  rw [← Fintype.sum_equiv (finSnocEquiv α m) (fun p => G (snocVec p.1 p.2)) G (fun _ => rfl)]
  exact Fintype.sum_prod_type _

lemma histPrefix_snoc_castSucc {α : Type*} {m : ℕ} (h : Fin m → α) (a : α) (t : Fin m) :
    histPrefix (snocVec h a) t.castSucc = histPrefix h t := by
  ext i
  simp [histPrefix, snocVec, lt_trans i.2 t.2]

lemma histPrefix_snoc_last {α : Type*} {m : ℕ} (h : Fin m → α) (a : α) :
    histPrefix (snocVec h a) (Fin.last m) = h := by
  ext i
  simp [histPrefix, snocVec]

/-- Joint path probability of a length-`m` trajectory under adaptive transition kernels `K`. -/
def pathProb {α : Type*} (K : (t : ℕ) → (Fin t → α) → α → ℝ) (m : ℕ) (ω : Fin m → α) : ℝ :=
  ∏ t : Fin m, K t.1 (histPrefix ω t) (ω t)

lemma pathProb_snoc {α : Type*} (K : (t : ℕ) → (Fin t → α) → α → ℝ) (m : ℕ)
    (h : Fin m → α) (a : α) :
    pathProb K (m + 1) (snocVec h a) = pathProb K m h * K m h a := by
  unfold pathProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [histPrefix_snoc_castSucc, snocVec_castSucc]
    rfl
  · rw [histPrefix_snoc_last, snocVec_last]
    rfl

lemma pathProb_nonneg {α : Type*} (K : (t : ℕ) → (Fin t → α) → α → ℝ)
    (hK_nonneg : ∀ t h a, 0 ≤ K t h a) (m : ℕ) (ω : Fin m → α) :
    0 ≤ pathProb K m ω :=
  Finset.prod_nonneg fun t _ => hK_nonneg t.1 (histPrefix ω t) (ω t)

lemma pathProb_sum_eq_one {α : Type*} [Fintype α]
    (K : (t : ℕ) → (Fin t → α) → α → ℝ)
    (hK_sum : ∀ t h, ∑ a : α, K t h a = 1) :
    ∀ m : ℕ, ∑ ω : Fin m → α, pathProb K m ω = 1
  | 0 => by simp [pathProb]
  | m + 1 => by
    rw [sum_fin_succ_eq_sum_snoc]
    simp_rw [pathProb_snoc, ← Finset.mul_sum, hK_sum, mul_one]
    exact pathProb_sum_eq_one K hK_sum m

/-- Exact Section 6 `(6.4)` exponential supermartingale expectation bound over `m` adaptive steps:
if `0 ≤ X t h a ≤ b` (`b > 0`) and `∑ a, K t h a * X t h a ≤ mu t h`, then
`E[exp ((∑_t (X_t - 2 * mu_t)) / b)] ≤ 1`. -/
theorem sequential_exp_supermartingale_expectation {α : Type*} [Fintype α]
    (K : (t : ℕ) → (Fin t → α) → α → ℝ)
    (X : (t : ℕ) → (Fin t → α) → α → ℝ)
    (mu : (t : ℕ) → (Fin t → α) → ℝ)
    (b : ℝ) (hb : 0 < b)
    (hK_nonneg : ∀ t h a, 0 ≤ K t h a)
    (hK_sum : ∀ t h, ∑ a : α, K t h a = 1)
    (hX_nonneg : ∀ t h a, 0 ≤ X t h a)
    (hX_le : ∀ t h a, X t h a ≤ b)
    (hmean : ∀ t h, ∑ a : α, K t h a * X t h a ≤ mu t h) :
    ∀ m : ℕ,
      ∑ ω : Fin m → α, pathProb K m ω *
        Real.exp ((∑ t : Fin m, (X t.1 (histPrefix ω t) (ω t) - 2 * mu t.1 (histPrefix ω t))) / b) ≤ 1
  | 0 => by simp [pathProb]
  | m + 1 => by
    rw [sum_fin_succ_eq_sum_snoc]
    have hsplit : ∀ (h : Fin m → α) (a : α),
        pathProb K (m + 1) (snocVec h a) *
          Real.exp ((∑ t : Fin (m + 1),
            (X t.1 (histPrefix (snocVec h a) t) (snocVec h a t) -
              2 * mu t.1 (histPrefix (snocVec h a) t))) / b) =
        (pathProb K m h *
          Real.exp ((∑ t : Fin m,
            (X t.1 (histPrefix h t) (h t) - 2 * mu t.1 (histPrefix h t))) / b)) *
        (K m h a * Real.exp ((X m h a - 2 * mu m h) / b)) := by
      intro h a
      rw [pathProb_snoc, Fin.sum_univ_castSucc]
      have hcast :
          ∑ t : Fin m,
            (X t.castSucc.1 (histPrefix (snocVec h a) t.castSucc) (snocVec h a t.castSucc) -
              2 * mu t.castSucc.1 (histPrefix (snocVec h a) t.castSucc)) =
          ∑ t : Fin m, (X t.1 (histPrefix h t) (h t) - 2 * mu t.1 (histPrefix h t)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [histPrefix_snoc_castSucc, snocVec_castSucc]
        rfl
      have hlast :
          X (Fin.last m).1 (histPrefix (snocVec h a) (Fin.last m)) (snocVec h a (Fin.last m)) -
            2 * mu (Fin.last m).1 (histPrefix (snocVec h a) (Fin.last m)) =
          X m h a - 2 * mu m h := by
        rw [histPrefix_snoc_last, snocVec_last]
        rfl
      rw [hcast, hlast, add_div, Real.exp_add]
      ring
    simp_rw [hsplit, ← Finset.mul_sum]
    have hstep : ∀ h : Fin m → α,
        ∑ a : α, K m h a * Real.exp ((X m h a - 2 * mu m h) / b) ≤ 1 := fun h =>
      exp_supermartingale_step (K m h) (X m h) b (mu m h) hb
        (hK_nonneg m h) (hK_sum m h) (hX_nonneg m h) (hX_le m h) (hmean m h)
    calc
      ∑ h : Fin m → α,
          (pathProb K m h *
            Real.exp ((∑ t : Fin m,
              (X t.1 (histPrefix h t) (h t) - 2 * mu t.1 (histPrefix h t))) / b)) *
          ∑ a : α, K m h a * Real.exp ((X m h a - 2 * mu m h) / b)
          ≤ ∑ h : Fin m → α,
              (pathProb K m h *
                Real.exp ((∑ t : Fin m,
                  (X t.1 (histPrefix h t) (h t) - 2 * mu t.1 (histPrefix h t))) / b)) * 1 := by
            refine Finset.sum_le_sum fun h _ => ?_
            exact mul_le_mul_of_nonneg_left (hstep h)
              (mul_nonneg (pathProb_nonneg K hK_nonneg m h) (le_of_lt (Real.exp_pos _)))
      _ = ∑ h : Fin m → α,
            pathProb K m h *
              Real.exp ((∑ t : Fin m,
                (X t.1 (histPrefix h t) (h t) - 2 * mu t.1 (histPrefix h t))) / b) := by
            simp
      _ ≤ 1 := sequential_exp_supermartingale_expectation K X mu b hb hK_nonneg hK_sum
            hX_nonneg hX_le hmean m

/-- Exact Section 6 `(6.4)` exponential supermartingale tail bound via Markov's inequality:
`Pr(∑_t X_t ≥ 2 ∑_t mu_t + a) ≤ exp (-a / b)`. -/
theorem sequential_exp_supermartingale_bound {α : Type*} [Fintype α]
    (K : (t : ℕ) → (Fin t → α) → α → ℝ)
    (X : (t : ℕ) → (Fin t → α) → α → ℝ)
    (mu : (t : ℕ) → (Fin t → α) → ℝ)
    (m : ℕ) (b a : ℝ) (hb : 0 < b)
    (hK_nonneg : ∀ t h a, 0 ≤ K t h a)
    (hK_sum : ∀ t h, ∑ a : α, K t h a = 1)
    (hX_nonneg : ∀ t h a, 0 ≤ X t h a)
    (hX_le : ∀ t h a, X t h a ≤ b)
    (hmean : ∀ t h, ∑ a : α, K t h a * X t h a ≤ mu t h) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → α =>
        a ≤ ∑ t : Fin m, (X t.1 (histPrefix ω t) (ω t) - 2 * mu t.1 (histPrefix ω t))),
      pathProb K m ω ≤ Real.exp (-a / b) := by
  let Z : (Fin m → α) → ℝ := fun ω =>
    Real.exp ((∑ t : Fin m, (X t.1 (histPrefix ω t) (ω t) - 2 * mu t.1 (histPrefix ω t))) / b)
  have hmarkov := markov_finite_prob (pathProb K m) Z (Real.exp (a / b)) (Real.exp_pos _)
    (pathProb_nonneg K hK_nonneg m) (fun ω => le_of_lt (Real.exp_pos _))
  have hexp_le := sequential_exp_supermartingale_expectation K X mu b hb hK_nonneg hK_sum
    hX_nonneg hX_le hmean m
  have hfilter :
      Finset.univ.filter (fun ω : Fin m → α =>
        a ≤ ∑ t : Fin m, (X t.1 (histPrefix ω t) (ω t) - 2 * mu t.1 (histPrefix ω t))) =
      Finset.univ.filter (fun ω : Fin m → α => Real.exp (a / b) ≤ Z ω) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z, Real.exp_le_exp]
    exact ⟨fun h => div_le_div_of_nonneg_right h (le_of_lt hb),
      fun h => (div_le_div_iff_of_pos_right hb).mp h⟩
  rw [hfilter]
  calc
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → α => Real.exp (a / b) ≤ Z ω), pathProb K m ω
        ≤ (∑ ω, pathProb K m ω * Z ω) / Real.exp (a / b) := hmarkov
    _ ≤ 1 / Real.exp (a / b) := div_le_div_of_nonneg_right hexp_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-a / b) := by rw [one_div, ← Real.exp_neg, neg_div]

/-- Rejection-conditioned kernel: when `¬ stopped t h`, conditions `K_raw t h` on `Acc t h`;
after stopping, falls back to `K_raw t h`. -/
noncomputable def rejectionKernel {α : Type*} [Fintype α] [DecidableEq α]
    (K_raw : (t : ℕ) → (Fin t → α) → α → ℝ)
    (stopped : (t : ℕ) → (Fin t → α) → Prop) [∀ t h, Decidable (stopped t h)]
    (Acc : (t : ℕ) → (Fin t → α) → Finset α)
    (t : ℕ) (h : Fin t → α) (a : α) : ℝ :=
  if stopped t h then K_raw t h a
  else if a ∈ Acc t h then K_raw t h a / (∑ x ∈ Acc t h, K_raw t h x) else 0

lemma rejectionKernel_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (K_raw : (t : ℕ) → (Fin t → α) → α → ℝ)
    (stopped : (t : ℕ) → (Fin t → α) → Prop) [∀ t h, Decidable (stopped t h)]
    (Acc : (t : ℕ) → (Fin t → α) → Finset α)
    (hK_nonneg : ∀ t h a, 0 ≤ K_raw t h a)
    (t : ℕ) (h : Fin t → α) (a : α) :
    0 ≤ rejectionKernel K_raw stopped Acc t h a := by
  unfold rejectionKernel
  split_ifs
  · exact hK_nonneg t h a
  · exact div_nonneg (hK_nonneg t h a) (Finset.sum_nonneg fun x _ => hK_nonneg t h x)
  · exact le_rfl

lemma rejectionKernel_sum_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (K_raw : (t : ℕ) → (Fin t → α) → α → ℝ)
    (stopped : (t : ℕ) → (Fin t → α) → Prop) [∀ t h, Decidable (stopped t h)]
    (Acc : (t : ℕ) → (Fin t → α) → Finset α)
    (hK_sum : ∀ t h, ∑ a : α, K_raw t h a = 1)
    (hacc : ∀ t h, ¬ stopped t h → (2 / 3 : ℝ) ≤ ∑ x ∈ Acc t h, K_raw t h x)
    (t : ℕ) (h : Fin t → α) :
    ∑ a : α, rejectionKernel K_raw stopped Acc t h a = 1 := by
  unfold rejectionKernel
  by_cases hs : stopped t h
  · simp [hs, hK_sum t h]
  · simp only [hs, ↓reduceIte]
    have hpos : 0 < ∑ x ∈ Acc t h, K_raw t h x := lt_of_lt_of_le (by norm_num) (hacc t h hs)
    have hrewrite :
        ∑ a : α, (if a ∈ Acc t h then K_raw t h a / ∑ x ∈ Acc t h, K_raw t h x else 0) =
          ∑ a ∈ Acc t h, (K_raw t h a / ∑ x ∈ Acc t h, K_raw t h x) := by
      simp [Finset.sum_ite_mem]
    rw [hrewrite, ← Finset.sum_div, div_self (ne_of_gt hpos)]

lemma rejectionKernel_mean_le {α : Type*} [Fintype α] [DecidableEq α]
    (K_raw : (t : ℕ) → (Fin t → α) → α → ℝ)
    (stopped : (t : ℕ) → (Fin t → α) → Prop) [∀ t h, Decidable (stopped t h)]
    (Acc : (t : ℕ) → (Fin t → α) → Finset α)
    (X : (t : ℕ) → (Fin t → α) → α → ℝ)
    (hK_nonneg : ∀ t h a, 0 ≤ K_raw t h a)
    (hX_nonneg : ∀ t h a, 0 ≤ X t h a)
    (hacc : ∀ t h, ¬ stopped t h → (2 / 3 : ℝ) ≤ ∑ x ∈ Acc t h, K_raw t h x)
    (t : ℕ) (h : Fin t → α) (hs : ¬ stopped t h) :
    ∑ a : α, rejectionKernel K_raw stopped Acc t h a * X t h a ≤
      (3 / 2 : ℝ) * ∑ a : α, K_raw t h a * X t h a := by
  unfold rejectionKernel
  simp only [hs, ↓reduceIte]
  have hrewrite :
      ∑ a : α, (if a ∈ Acc t h then K_raw t h a / ∑ x ∈ Acc t h, K_raw t h x else 0) * X t h a =
        (∑ a ∈ Acc t h, K_raw t h a * X t h a) / ∑ x ∈ Acc t h, K_raw t h x := by
    have hite : ∀ a : α,
        (if a ∈ Acc t h then K_raw t h a / ∑ x ∈ Acc t h, K_raw t h x else 0) * X t h a =
          if a ∈ Acc t h then (K_raw t h a * X t h a) / ∑ x ∈ Acc t h, K_raw t h x else 0 := by
      intro a; split_ifs <;> ring
    simp_rw [hite]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
  rw [hrewrite]
  exact rejection_sampling_two_thirds_inflation (K_raw t h) (X t h) (Acc t h)
    (hK_nonneg t h) (hX_nonneg t h) (hacc t h hs)

lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion :
        ∑ a ∈ t i ∪ s.biUnion t, f a ≤ (∑ a ∈ t i, f a) + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
      linarith
    linarith

/-- Section 8 Lemma 8.1 finite-step rejection-sampling survival and completion-count inequality:
consider `m` sequential rejection-sampling steps on a finite probability space `(Ω, w)` where
each step `i : Fin m` fails/stops on event `F i` whenever a nonnegative step cost `X i ω ≥ τ`
(`τ > 0`), and given acceptance probability `≥ 2/3` the conditioned expectation satisfies
`∑ ω, w ω * X i ω ≤ (3/2) * μ i`. Then:
(1) per-step failure probability is bounded via Markov by `(3 / (2 * τ)) * μ i`,
(2) all-`m`-step survival probability is at least `1 - (3 / (2 * τ)) * ∑ i, μ i`,
(3) expected completion count `E[compCount]` is at least
    `m * (1 - (3 / (2 * τ)) * ∑ i, μ i)`, and
(4) if `(3 / (2 * τ)) * ∑ i, μ i < 1`, there exists an outcome `ω` with `w ω > 0`
    completing all `m` steps (`compCount ω = m`). -/
theorem rejection_sampling_survival {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (m : ℕ) (w : Ω → ℝ) (X : Fin m → Ω → ℝ) (μ : Fin m → ℝ) (τ : ℝ)
    (hτ : 0 < τ)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1)
    (hX_nonneg : ∀ i ω, 0 ≤ X i ω)
    (hmean : ∀ i : Fin m, ∑ ω, w ω * X i ω ≤ (3 / 2 : ℝ) * μ i) :
    let F : Fin m → Finset Ω := fun i => Finset.univ.filter (fun ω => τ ≤ X i ω)
    let Surv : Finset Ω := Finset.univ.filter (fun ω => ∀ i : Fin m, ω ∉ F i)
    let compCount : Ω → ℕ := fun ω =>
      (Finset.univ.filter (fun i : Fin m => ∀ j : Fin m, j ≤ i → ω ∉ F j)).card
    (∀ i : Fin m, ∑ ω ∈ F i, w ω ≤ (3 / (2 * τ)) * μ i) ∧
    (1 - (3 / (2 * τ)) * ∑ i : Fin m, μ i ≤ ∑ ω ∈ Surv, w ω) ∧
    ((m : ℝ) * (1 - (3 / (2 * τ)) * ∑ i : Fin m, μ i) ≤ ∑ ω, w ω * (compCount ω : ℝ)) ∧
    ((3 / (2 * τ)) * ∑ i : Fin m, μ i < 1 → ∃ ω : Ω, 0 < w ω ∧ compCount ω = m) := by
  intro F Surv compCount
  have hstep_fail : ∀ i : Fin m, ∑ ω ∈ F i, w ω ≤ (3 / (2 * τ)) * μ i := by
    intro i
    have hm := markov_finite_prob w (X i) τ hτ hw_nonneg (hX_nonneg i)
    have hdiv : (∑ ω, w ω * X i ω) / τ ≤ ((3 / 2 : ℝ) * μ i) / τ :=
      div_le_div_of_nonneg_right (hmean i) (le_of_lt hτ)
    have hrw : ((3 / 2 : ℝ) * μ i) / τ = (3 / (2 * τ)) * μ i := by ring
    linarith
  have hsurv_compl : Survᶜ = Finset.univ.biUnion F := by
    ext ω
    simp [Surv, F]
  have hfail_union : ∑ ω ∈ Survᶜ, w ω ≤ (3 / (2 * τ)) * ∑ i : Fin m, μ i := by
    rw [hsurv_compl]
    calc
      ∑ ω ∈ Finset.univ.biUnion F, w ω ≤ ∑ i : Fin m, ∑ ω ∈ F i, w ω :=
        sum_biUnion_le_of_nonneg Finset.univ F w hw_nonneg
      _ ≤ ∑ i : Fin m, (3 / (2 * τ)) * μ i :=
        Finset.sum_le_sum fun i _ => hstep_fail i
      _ = (3 / (2 * τ)) * ∑ i : Fin m, μ i := (Finset.mul_sum _ _ _).symm
  have hsurv_prob : 1 - (3 / (2 * τ)) * ∑ i : Fin m, μ i ≤ ∑ ω ∈ Surv, w ω := by
    have hsplit : (∑ ω ∈ Surv, w ω) + ∑ ω ∈ Survᶜ, w ω = 1 := by
      rw [Finset.sum_add_sum_compl, hw_sum]
    linarith
  have hcomp_surv : ∀ ω ∈ Surv, compCount ω = m := by
    intro ω hω
    have hall : ∀ i : Fin m, ω ∉ F i := (Finset.mem_filter.mp hω).2
    have hfilt : Finset.univ.filter (fun i : Fin m => ∀ j : Fin m, j ≤ i → ω ∉ F j) =
        Finset.univ := by
      ext i
      simp [hall]
    simp [compCount, hfilt]
  have hexp_comp :
      (m : ℝ) * (1 - (3 / (2 * τ)) * ∑ i : Fin m, μ i) ≤ ∑ ω, w ω * (compCount ω : ℝ) := by
    have h1 : (m : ℝ) * ∑ ω ∈ Surv, w ω ≤ ∑ ω, w ω * (compCount ω : ℝ) := by
      calc
        (m : ℝ) * ∑ ω ∈ Surv, w ω = ∑ ω ∈ Surv, w ω * (m : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => mul_comm (m : ℝ) (w ω)
        _ = ∑ ω ∈ Surv, w ω * (compCount ω : ℝ) :=
          Finset.sum_congr rfl fun ω hω => by rw [hcomp_surv ω hω]
        _ ≤ ∑ ω, w ω * (compCount ω : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hw_nonneg ω) (Nat.cast_nonneg _)
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    exact le_trans (mul_le_mul_of_nonneg_left hsurv_prob hm_nonneg) h1
  refine ⟨hstep_fail, hsurv_prob, hexp_comp, ?_⟩
  intro hlt
  have hpos : 0 < ∑ ω ∈ Surv, w ω := by linarith
  have hex : ∃ ω ∈ Surv, 0 < w ω := by
    by_contra h
    push Not at h
    have hle : ∑ ω ∈ Surv, w ω ≤ 0 := Finset.sum_nonpos h
    linarith
  rcases hex with ⟨ω, hω, hwpos⟩
  exact ⟨ω, hwpos, hcomp_surv ω hω⟩

/-- Full Lemma 8.1 multi-tracker sequential rejection-sampling survival theorem:
under `rejectionKernel` with acceptance probability `≥ 2/3` before stopping,
if each tracked functional `y ∈ I` has bounded increments `0 ≤ Δ y t h a ≤ b` (`b > 0`),
zero increment after stopping, unconditioned conditional mean `≤ mu y t` with
`3 * (∑ t : Fin m, mu y t) + a ≤ τ`, then:
(1) the probability that all tracked sums stay below `τ` is at least `1 - I.card * exp (-a / b)`,
(2) whenever `I.card * exp (-a / b) < 1`, there exists an `m`-step trajectory `ω` with positive
    conditioned probability whose every tracked sum stays strictly below `τ`. -/
theorem lemma8_1_rejection_sampling_survival {α ι : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) (I : Finset ι)
    (K_raw : (t : ℕ) → (Fin t → α) → α → ℝ)
    (stopped : (t : ℕ) → (Fin t → α) → Prop) [∀ t h, Decidable (stopped t h)]
    (Acc : (t : ℕ) → (Fin t → α) → Finset α)
    (Δ : ι → (t : ℕ) → (Fin t → α) → α → ℝ)
    (mu : ι → ℕ → ℝ)
    (b a τ : ℝ) (hb : 0 < b)
    (hK_nonneg : ∀ t h x, 0 ≤ K_raw t h x)
    (hK_sum : ∀ t h, ∑ x : α, K_raw t h x = 1)
    (hacc : ∀ t h, ¬ stopped t h → (2 / 3 : ℝ) ≤ ∑ x ∈ Acc t h, K_raw t h x)
    (hΔ_nonneg : ∀ y ∈ I, ∀ t h x, 0 ≤ Δ y t h x)
    (hΔ_le : ∀ y ∈ I, ∀ t h x, Δ y t h x ≤ b)
    (hΔ_stop : ∀ y ∈ I, ∀ t h x, stopped t h → Δ y t h x = 0)
    (hmu_nonneg : ∀ y ∈ I, ∀ t, 0 ≤ mu y t)
    (hraw_mean : ∀ y ∈ I, ∀ t h, ∑ x : α, K_raw t h x * Δ y t h x ≤ mu y t)
    (hbudget : ∀ y ∈ I, 3 * (∑ t : Fin m, mu y t.1) + a ≤ τ) :
    let K := rejectionKernel K_raw stopped Acc
    let Surv : Finset (Fin m → α) := Finset.univ.filter (fun ω =>
      ∀ y ∈ I, ∑ t : Fin m, Δ y t.1 (histPrefix ω t) (ω t) < τ)
    (1 - (I.card : ℝ) * Real.exp (-a / b) ≤ ∑ ω ∈ Surv, pathProb K m ω) ∧
    ((I.card : ℝ) * Real.exp (-a / b) < 1 →
      ∃ ω : Fin m → α, 0 < pathProb K m ω ∧
        ∀ y ∈ I, ∑ t : Fin m, Δ y t.1 (histPrefix ω t) (ω t) < τ) := by
  intro K Surv
  have hK_nn : ∀ t h x, 0 ≤ K t h x := rejectionKernel_nonneg K_raw stopped Acc hK_nonneg
  have hK_one : ∀ t h, ∑ x : α, K t h x = 1 :=
    rejectionKernel_sum_eq_one K_raw stopped Acc hK_sum hacc
  have hK_mean : ∀ y ∈ I, ∀ t h,
      ∑ x : α, K t h x * Δ y t h x ≤ (3 / 2 : ℝ) * mu y t := by
    intro y hy t h
    by_cases hs : stopped t h
    · have hzero : ∑ x : α, K t h x * Δ y t h x = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hΔ_stop y hy t h x hs, mul_zero]
      rw [hzero]
      exact mul_nonneg (by norm_num) (hmu_nonneg y hy t)
    · have hinf := rejectionKernel_mean_le K_raw stopped Acc (Δ y)
        hK_nonneg (hΔ_nonneg y hy) hacc t h hs
      exact le_trans hinf (mul_le_mul_of_nonneg_left (hraw_mean y hy t h) (by norm_num))
  let Bad : ι → Finset (Fin m → α) := fun y =>
    Finset.univ.filter (fun ω => τ ≤ ∑ t : Fin m, Δ y t.1 (histPrefix ω t) (ω t))
  have hBad_bound : ∀ y ∈ I, ∑ ω ∈ Bad y, pathProb K m ω ≤ Real.exp (-a / b) := by
    intro y hy
    have htail := sequential_exp_supermartingale_bound K (Δ y) (fun t _ => (3 / 2 : ℝ) * mu y t)
      m b a hb hK_nn hK_one (hΔ_nonneg y hy) (hΔ_le y hy) (hK_mean y hy)
    have hsub : Bad y ⊆ Finset.univ.filter (fun ω : Fin m → α =>
        a ≤ ∑ t : Fin m, (Δ y t.1 (histPrefix ω t) (ω t) - 2 * ((3 / 2 : ℝ) * mu y t.1))) := by
      intro ω hω
      have hτ_le : τ ≤ ∑ t : Fin m, Δ y t.1 (histPrefix ω t) (ω t) := (Finset.mem_filter.mp hω).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ ω, ?_⟩
      have hrew :
          ∑ t : Fin m, (Δ y t.1 (histPrefix ω t) (ω t) - 2 * ((3 / 2 : ℝ) * mu y t.1)) =
            (∑ t : Fin m, Δ y t.1 (histPrefix ω t) (ω t)) - 3 * ∑ t : Fin m, mu y t.1 := by
        rw [Finset.sum_sub_distrib]
        congr 1
        have h3 : ∀ t : Fin m, 2 * ((3 / 2 : ℝ) * mu y t.1) = 3 * mu y t.1 := fun _ => by ring
        simp_rw [h3]
        rw [← Finset.mul_sum]
      rw [hrew]
      linarith [hbudget y hy]
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => pathProb_nonneg K hK_nn m ω)
      htail
  have hcompl : Survᶜ = I.biUnion Bad := by
    ext ω
    simp [Surv, Bad]
  have hunion : ∑ ω ∈ Survᶜ, pathProb K m ω ≤ (I.card : ℝ) * Real.exp (-a / b) := by
    rw [hcompl]
    calc
      ∑ ω ∈ I.biUnion Bad, pathProb K m ω
          ≤ ∑ y ∈ I, ∑ ω ∈ Bad y, pathProb K m ω :=
            sum_biUnion_le_of_nonneg I Bad (pathProb K m) (pathProb_nonneg K hK_nn m)
      _ ≤ ∑ _y ∈ I, Real.exp (-a / b) := Finset.sum_le_sum hBad_bound
      _ = (I.card : ℝ) * Real.exp (-a / b) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsurv : 1 - (I.card : ℝ) * Real.exp (-a / b) ≤ ∑ ω ∈ Surv, pathProb K m ω := by
    have htot : (∑ ω ∈ Surv, pathProb K m ω) + ∑ ω ∈ Survᶜ, pathProb K m ω = 1 := by
      rw [Finset.sum_add_sum_compl, pathProb_sum_eq_one K hK_one m]
    linarith
  refine ⟨hsurv, ?_⟩
  intro hlt
  have hpos : 0 < ∑ ω ∈ Surv, pathProb K m ω := by linarith
  have hex : ∃ ω ∈ Surv, 0 < pathProb K m ω := by
    by_contra h
    push Not at h
    have hle : ∑ ω ∈ Surv, pathProb K m ω ≤ 0 := Finset.sum_nonpos h
    linarith
  rcases hex with ⟨ω, hω, hω_pos⟩
  exact ⟨ω, hω_pos, (Finset.mem_filter.mp hω).2⟩

end Section8RejectionSampling

end Conjectures.Erdos.P585

