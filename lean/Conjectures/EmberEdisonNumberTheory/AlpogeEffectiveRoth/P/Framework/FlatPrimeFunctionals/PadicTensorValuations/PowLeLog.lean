module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.TypePerm

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory

section setoidMembership
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}

theorem logNonneg_9 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logInProof_26 T v := Real.log_natCast_nonneg _

theorem logLeC_3 (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) : logInProof_26 T v ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  rw [logInProof_26, Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x₀ v, by simpa using ⟨x₀, hx₀, rfl⟩⟩))]
  refine le_trans (Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)) hc
  obtain ⟨x, hx, rfl⟩ := (mem_filter.1 ha).2
  exact h x hx

theorem logBound_642 {v : Bool ⊕ E} {α : Type} [Fintype α] (f : α → X v) (hf : Function.Injective f)
    (h : ∀ a, ∃ x, T x ≠ 0 ∧ x v = f a) : Real.log (Fintype.card α) ≤ logInProof_26 T v :=
  logBound_125 (card_le_card_of_injOn f (fun a _ => by simpa using h a) hf.injOn)

end setoidMembership

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

theorem expIdentity_110 (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp

theorem cMFieldProperties_9 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (UniformDyadicSample I j) :=
  let ⟨r, i, ω, _⟩ := existsCMFieldProperties h
  ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem logBound_179 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    logInProof_26 (moveCarrier s I E j n τ) (.inl false) ≤ n * submoduleRatFunc I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, _, _⟩ := cMFieldProperties_9 hn h
  refine logLeC_3 h (univ : Finset ((Fin n → UniformDyadicSample I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).lab ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, -, rfl⟩ := evalIdentityIdentity_5 hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [card_univ, Fintype.card_prod, Nat.cast_mul, expIdentity_110, expIdentity_110, Real.exp_add, submoduleRatFunc]

private theorem logLeAdd_17 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) (W : Finset (Fin n → ρ))
    (hW : ∀ r, logLeFinrank (fun a => a) r = inlInr_15 τ → r ∈ W) {c : ℝ} (hc : #W ≤ Real.exp c) :
    logInProof_26 (moveCarrier s I E j n τ) (.inl true) ≤ n * submoduleRatFunc I j + c := by
  obtain ⟨-, -, _⟩ := cMFieldProperties_9 hn h
  refine logLeC_3 h ((univ : Finset (Fin n → UniformDyadicSample I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).lab ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := evalIdentityIdentity_5 hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r ho.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, expIdentity_110, Real.exp_add, submoduleRatFunc]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem logLeNegMulLog (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    logInProof_26 (moveCarrier s I E j n τ) (.inl true) ≤ n * submoduleRatFunc I j + n * ∑ r, Real.negMulLog (inlInr_15 τ r / n) := by
  classical
  exact logLeAdd_17 hn h {r | logLeFinrank (fun a => a) r = inlInr_15 τ} (by simp)
    (expBound_59 hn _ _ fun _ hr => (mem_filter.1 hr).2)

theorem logBound_189 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    logInProof_26 (moveCarrier s I E j n τ) (.inl true) ≤ n * submoduleRatFunc I j + n * Real.log (Fintype.card ρ) := by
  classical
  obtain ⟨_, -, -⟩ := cMFieldProperties_9 hn h
  exact logLeAdd_17 hn h univ (by simp) (expIdentity_110 ρ n).le

theorem mulLeLog_5 (h : moveCarrier s I E j n τ ≠ 0) : n * submoduleRatFunc I j ≤ logInProof_26 (moveCarrier s I E j n τ) (.inl true) := by
  obtain ⟨r, i, -, ho⟩ := existsCMFieldProperties h
  have := logBound_642 (T := moveCarrier s I E j n τ) (fun ω : Fin n → UniformDyadicSample I j => evalIdentity_2 s E r i ω (.inl true))
    (fun _ _ e => (rIdentity e).2) fun ω => ⟨_, ho.evalIdentityNeZero_6 ω, rfl⟩
  simpa [submoduleRatFunc] using this

theorem logBound_136 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) (e : E) :
    logInProof_26 (moveCarrier s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, inlInr_17 τ c * logUniv_2 (s.x c e) I j := by
  classical
  obtain ⟨-, _, _⟩ := cMFieldProperties_9 hn h
  let lab : κ → Finset (OnePointZModCondition I j) := fun c => univ.image (UniformDyadicSample.lab (s.x c e))
  let W : Finset (Fin n → κ) := {i | logLeFinrank (fun a => a) i = inlInr_17 τ}
  refine logLeC_3 h (W.sigma fun i => Fintype.piFinset fun k => lab (i k))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := evalIdentityIdentity_5 hx
    refine ⟨⟨i, fun k => (ω k).lab (s.x (i k) e)⟩, mem_sigma.2 ⟨by simpa [W] using ho.scalarColumnImage, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ _)
  · have hlab (c : κ) : (#(lab c) : ℝ) = Real.exp (logUniv_2 (s.x c e) I j) :=
      (Real.exp_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _)))).symm
    have htermImpl : ∀ i ∈ W, (#(Fintype.piFinset fun k => lab (i k)) : ℝ) =
        Real.exp (∑ c, inlInr_17 τ c * logUniv_2 (s.x c e) I j) := fun i hi => by
      rw [Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun k _ => hlab (i k), ← Real.exp_sum,
        sumIdentity_28 (fun a => a) i fun c => logUniv_2 (s.x c e) I j, (mem_filter.1 hi).2]
      simp only [mul_comm]
    rw [card_sigma, Nat.cast_sum, sum_congr rfl htermImpl, sum_const, nsmul_eq_mul, Real.exp_add, ← expIdentity_110]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Real.exp_pos _).le

theorem powIdentity_43 (j : ℕ) : derivMemW j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem powBoundInProof_307 (j : ℕ) : derivMemW j ^ 2 ≤ 2 := by
  rw [powIdentity_43]
  exact div_le_self zero_le_two (one_le_pow₀ one_le_two)

theorem expBound_2 (j : ℕ) : derivMemW j ≤ 2 := by nlinarith [powBoundInProof_307 j, valuePos_10 j]

theorem powLeLog_6 (I : Finset BinaryIndex) (j : ℕ) : submoduleRatFunc I j * derivMemW j ^ 2 ≤ 2 * Real.log (Fintype.card (MatrixAckData I)) := by
  have h : submoduleRatFunc I j ≤ 2 ^ j * Real.log (Fintype.card (MatrixAckData I)) := by
    have := logBound_125 (Fintype.card_le_of_injective (fun ω : UniformDyadicSample I j => ω.1) Subtype.val_injective)
    rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_two] at this
  rw [powIdentity_43]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
