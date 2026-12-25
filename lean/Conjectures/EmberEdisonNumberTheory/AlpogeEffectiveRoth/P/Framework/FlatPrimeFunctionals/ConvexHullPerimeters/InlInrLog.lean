module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.BoxStartData

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (Vleft)

theorem startPolynomial {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (X v)]
    {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → EuclideanPlane),
      G.val (labelledTensor T y) + c * Vleft k - C * Vleft k ^ 2 ≤ G.val (labelledTensor (subalgebraInProof_23 T A) fun p => y p.1 + k p.2)) :
    PolynomialVleftCondition G T y c := by
  intro A _ _ _ k
  have start : G.val (labelledTensor (subalgebraInProof_23 T A) fun p => y p.1) ≤ G.val (labelledTensor T y) := by
    rw [polynomialEqEvalIdentity_2, polynomialEqEvalIdentity]
    exact polynomialBoundImpLe G _ fun p => .inr ⟨p.1, rfl, le_rfl⟩
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → G.val (labelledTensor T y) + c * Vleft k ≤
      G.val (labelledTensor (subalgebraInProof_23 T A) fun p => y p.1 + k p.2) + τ * (C * Vleft k ^ 2) := fun τ h0 h1 => by
    have conv := (G.polynomialGt (subalgebraInProof_23 T A)).2 (Set.mem_univ fun p => y p.1) (Set.mem_univ fun p => y p.1 + k p.2)
      (sub_nonneg.2 h1) h0.le (sub_add_cancel 1 τ)
    have e : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
        fun p => y p.1 + τ • k p.2 := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    have small := h A fun a => τ • k a
    rw [vleftIdentity_4 k h0.le] at small
    simp only [e, smul_eq_mul] at conv
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left start (sub_nonneg.2 h1)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < C * Vleft k ^ 2 + 1 := by positivity
  refine (key (min 1 (ε / (C * Vleft k ^ 2 + 1))) (lt_min one_pos (div_pos hε hpos)) (min_le_left ..)).trans ?_
  have h1 := (le_div_iff₀ hpos).1 (min_le_right 1 (ε / (C * Vleft k ^ 2 + 1)))
  linarith [lt_min one_pos (div_pos hε hpos)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem polynomialLeLog_3 (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (labelledTensor T (inlInr_23 ξ L)) ≤ (L - 1) * logInProof_26 T (.inl true) + logInProof_26 T (.inl false) + ioiLog T ξ +
      logInProof_26 T (.inl false) * Y ^ 2 / 4 := by
  classical
  have move := G.move T (inlInr_23 ξ 1) (.inl true) !₂[0, L] {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have e : Function.update (inlInr_23 ξ 1) (.inl true) !₂[0, L] = inlInr_23 ξ L := by
    funext v
    rcases v with (_ | _) | e <;> simp [inlInr_23]
  have hd : dist (inlInr_23 ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    simp [inlInr_23, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hL)]
  rw [e, G.d_eq_dist, hd] at move
  have hinImpl := polynomialLeLog_4 h G one_pos
  unfold logInProof_26 at hinImpl ⊢
  linarith

private theorem polynomialBound_35 (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (labelledTensor T (inlInr_23 ξ L)) ≤
      η * G.val (labelledTensor T (inlInr_23 ξ (L / 2))) + L / 2 * G.val (labelledTensor T (inlInr_23 ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by positivity
  have conv := (G.polynomialGt T).2 (Set.mem_univ (inlInr_23 ξ (L / 2))) (Set.mem_univ (inlInr_23 ξ (L + η)))
    (div_nonneg hη hs.le) (div_nonneg (half_pos hL).le hs.le) (by field_simp; ring)
  have e : (η / (L / 2 + η)) • inlInr_23 ξ (L / 2) + (L / 2 / (L / 2 + η)) • inlInr_23 ξ (L + η) =
      inlInr_23 ξ L := by
    ext ((_ | _) | e) i <;> fin_cases i <;> simp [inlInr_23] <;> field_simp <;> ring
  simp only [e, smul_eq_mul] at conv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at conv
  linarith

section sum
variable (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (inlInProof_59 : logInProof_26 T (.inl false) ≤ logInProof_26 T (.inl true) + δ) (hQ : ∀ s, logInProof_26 T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * logInProof_26 T (.inl true) + ioiLog T ξ - D ≤ G.val (labelledTensor T (inlInr_23 ξ L)))
include h hL hQ hf

include inlInProof_59 in
private theorem polynomialBound_53 {η : ℝ} (hη : 0 ≤ η) :
    G.val (labelledTensor T (inlInr_23 ξ L)) + (logInProof_26 T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (labelledTensor T (inlInr_23 ξ (L + η))) := by
  have hL0Impl : 0 < L := by linarith
  have mulMemOfReal : G.val (labelledTensor T (inlInr_23 ξ (L / 2))) ≤
      G.val (labelledTensor T (inlInr_23 ξ L)) - L / 2 * logInProof_26 T (.inl true) + L * ((D + δ + Q / 4) / L) := by
    rw [mul_div_cancel₀ _ hL0Impl.ne']
    linarith [polynomialLeLog_3 h G (L := L / 2) (by linarith), hQ false]
  refine le_of_mul_le_mul_left ?_ (half_pos hL0Impl)
  linarith [polynomialBound_35 (T := T) (ξ := ξ) G hL0Impl hη, mul_le_mul_of_nonneg_left mulMemOfReal hη]

private theorem logBound_405 (hAevalGtElim : 0 ≤ Q) : logInProof_26 T (.inl true) - (D + Q / 8) / L ≤ logInProof_26 T (.inl false) := by
  have hL0Impl : 0 < L := by linarith
  have h1 : logInProof_26 T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 :=
    div_le_div₀ hAevalGtElim (hQ false) (by norm_num) (by linarith)
  rw [sub_le_comm, le_div_iff₀ hL0Impl]
  linarith [polynomialLeLog_4 h G hL0Impl]

include inlInProof_59 in
private theorem polynomialBound_42 (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A] {k : A → EuclideanPlane} {q : A}
    {ϖ : ℝ} (hk : BoxStartData k q ϖ) (hlowImpl : ∃ a, k a 1 = 0) :
    G.val (labelledTensor T (inlInr_23 ξ L)) + (logInProof_26 T (.inl true) - 4 * (D + δ + Q) / L) * Vleft k -
        logInProof_26 T (.inl true) / L * Vleft k ^ 2 ≤ G.val (labelledTensor (subalgebraInProof_23 T A) fun p => inlInr_23 ξ L p.1 + k p.2) := by
  have hL0Impl : 0 < L := by linarith
  have hout := logNonneg_9 T (.inl true)
  have hAevalGtElim : 0 ≤ Q := (mul_nonneg hout (sq_nonneg Y)).trans (hQ true)
  have hη := (hk.box q).2.2
  have hsplit := rangeEqVleft k
  have hupImpl := rangeBound_15 k q
  have hlowImpl : 0 ≤ rangeInProof_18 k := by simpa [hlowImpl.choose_spec] using rangeBound_21 k hlowImpl.choose
  have hV := vleftNonneg k
  have hϖ : ϖ ≤ Vleft k := by
    obtain ⟨a, ha⟩ := hk.left
    have h1 := PiLp.dist_apply_le (k q) (k a) 0
    rw [hk.right, ha, Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg hk.valueNonneg_3] at h1
    exact h1.trans (vleftEqRange k ▸ distBound_47 (Set.finite_range k).isBounded ⟨q, rfl⟩ ⟨a, rfl⟩)
  have e1 : (D + δ + Q / 4) / L * k q 1 ≤ (D + δ + Q / 4) / L * Vleft k := by gcongr; linarith
  have e2 : (D + Q / 8) / L * rangeInProof_18 k ≤ (D + Q / 8) / L * Vleft k := by gcongr; linarith
  have e3Impl : Vleft k * (Y / L) ^ 2 * logInProof_26 T (.inl true) ≤ Q / 2 / L * Vleft k := by
    have : logInProof_26 T (.inl true) * Y ^ 2 / L / L ≤ Q / 2 / L := by gcongr; exact hQ true
    calc _ = logInProof_26 T (.inl true) * Y ^ 2 / L / L * Vleft k := by ring
      _ ≤ _ := by gcongr
  have e4 : Vleft k * (ϖ / L) * logInProof_26 T (.inl true) ≤ logInProof_26 T (.inl true) / L * Vleft k ^ 2 :=
    calc _ ≤ Vleft k * (Vleft k / L) * logInProof_26 T (.inl true) := by gcongr
      _ = _ := by ring
  have total : (2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L) * Vleft k ≤ 4 * (D + δ + Q) / L * Vleft k := by
    have : 2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L = (3 * D + 2 * δ + 9 * Q / 8) / L := by ring
    rw [this]
    gcongr
    linarith
  have hVleftEqRange : Vleft k * logInProof_26 T (.inl true) = (rangeInProof_19 k + rangeInProof_18 k) * logInProof_26 T (.inl true) := by rw [hsplit]
  linarith [polynomialBound_8 h G hk hL0Impl, polynomialBound_53 h G hL inlInProof_59 hQ hf hη,
    mul_le_mul_of_nonneg_left (logBound_405 h G hL hQ hf hAevalGtElim) hlowImpl]

include inlInProof_59 in
theorem inlInrLog (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    PolynomialVleftCondition G T (inlInr_23 ξ L) (logInProof_26 T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine startPolynomial (C := logInProof_26 T (.inl true) / L) (div_nonneg (logNonneg_9 ..) (by linarith))
    fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨l, hl⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 1
  let c : EuclideanPlane := !₂[-k q 0, -k b 1]
  have hk : BoxStartData (fun a => k a + c) q (k q 0 - k l 0) :=
    ⟨fun a => by simp [c, hq a, hl a, hb a], ⟨l, by simp [c]; ring⟩, by simp [c]⟩
  have h1 := polynomialBound_42 h G hL inlInProof_59 hQ hf hD hδ hk ⟨b, by simp [c]⟩
  have h2 := G.evalIdentity_10 (labelledTensor (subalgebraInProof_23 T A) fun p => inlInr_23 ξ L p.1 + k p.2) c
  simp only [vleftIdentity_3, ← add_assoc] at h1
  exact h1.trans h2.le

end sum

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
