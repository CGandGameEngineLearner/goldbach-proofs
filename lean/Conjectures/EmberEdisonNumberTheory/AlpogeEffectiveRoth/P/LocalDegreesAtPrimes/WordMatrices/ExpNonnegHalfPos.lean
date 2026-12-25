module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

structure UltrafilterFilterAtTopExpNonnegData where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tendstoGtHyperfilter : Tendsto u 𝒰 atTop

def expInProof_19 (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹

namespace WordFromColsTheory

theorem expStrictBound_14 (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem expPos_2 (u ϑ : ℝ) : 0 < expInProof_19 u ϑ := by
  unfold expInProof_19
  split_ifs
  exacts [expStrictBound_14 _, inv_pos.2 (expStrictBound_14 _)]

theorem logBound_392 {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith

theorem logBound_138 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expInProof_19 u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold expInProof_19
  split_ifs with h
  · simpa using logBound_392 (mul_nonneg h hu)
  · have := logBound_392 (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring

variable {σ : UltrafilterFilterAtTopExpNonnegData}

theorem lamBound_2 (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := σ.tendstoGtHyperfilter.eventually_gt_atTop 0

theorem cLeMul (σ : UltrafilterFilterAtTopExpNonnegData) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tendstoGtHyperfilter.const_mul_atTop hε).eventually_ge_atTop C

def FilterCondition_4 (σ : UltrafilterFilterAtTopExpNonnegData) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section FilterCondition_4
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem FilterCondition_4.aInProof {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    FilterCondition_4 σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J hJImpl => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at hJImpl

theorem FilterCondition_4.trans (h₁ : FilterCondition_4 σ f g) (h₂ : FilterCondition_4 σ g h) : FilterCondition_4 σ f h :=
  .aInProof two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith

theorem FilterCondition_4.addBound_22 (H : FilterCondition_4 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, lamBound_2 σ] with J hJImpl pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]

theorem FilterCondition_4.limBound (H : FilterCondition_4 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.addBound_22 hε)

theorem tendstoGt_20 (h₁ : FilterCondition_4 σ f g) (h₂ : FilterCondition_4 σ g h) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendstoTendstoGt σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.addBound_22 one_pos, h₂.addBound_22 one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendstoGt_13 (h₁ : FilterCondition_4 σ f g) (h₂ : FilterCondition_4 σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendstoGt_20 h₁ h₂ hf hf
  rwa [le_antisymm (h₁.limBound hf hg) (h₂.limBound hg hf)]

theorem tendstoGtMul_2 (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((lamBound_2 σ).mono fun _ hJImpl => (mul_div_cancel_right₀ _ hJImpl.ne').symm)

theorem tendstoGtLog_9 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expInProof_19 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine tendstoGt_13 (fun ε hε => ?_) (fun ε hε => ?_) (tendstoGtMul_2 σ ϑ) <;>
  filter_upwards [lamBound_2 σ, cLeMul σ (Real.log 2) hε] with J pos hJImpl <;>
  linarith [abs_le.1 (logBound_138 pos.le ϑ)]
end FilterCondition_4

def SubmoduleSubmoduleConditionCondition_2 (σ : UltrafilterFilterAtTopExpNonnegData) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section SubmoduleSubmoduleConditionCondition_2
variable {m m' : ℕ → ℕ}

theorem kGt (σ : UltrafilterFilterAtTopExpNonnegData) (k : ℕ) : SubmoduleSubmoduleConditionCondition_2 σ fun _ => k :=
  ⟨1, cLeMul σ _ one_pos⟩

theorem SubmoduleSubmoduleConditionCondition_2.add (h : SubmoduleSubmoduleConditionCondition_2 σ m) (h' : SubmoduleSubmoduleConditionCondition_2 σ m') : SubmoduleSubmoduleConditionCondition_2 σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith

theorem SubmoduleSubmoduleConditionCondition_2.mprInProof {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, SubmoduleSubmoduleConditionCondition_2 σ (m i)) :
    SubmoduleSubmoduleConditionCondition_2 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using kGt σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem mulLePow_70 {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * lamBinEntropy m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * lamBinEntropy k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (valueNonneg_22 k)
    rw [lamBinEntropy]
    nlinarith
  · have : (m : ℝ) * lamBinEntropy m ≤ k * lamBinEntropy k :=
      mul_le_mul (by exact_mod_cast h) (monotoneInProof_4 h) (valueNonneg_22 m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith

theorem SubmoduleSubmoduleConditionCondition_2.filterConditionGtZero (h : SubmoduleSubmoduleConditionCondition_2 σ m) : FilterCondition_4 σ (fun J => m J * lamBinEntropy (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .aInProof (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := mulLePow_70 hε
  filter_upwards [h, lamBound_2 σ, cLeMul σ C hε] with J hJImpl pos hMulEqMulLeMulOfNonnegRight
  have := mul_le_mul_of_nonneg_left (hJImpl.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]

theorem SubmoduleSubmoduleConditionCondition_2.logBound_25 (h : SubmoduleSubmoduleConditionCondition_2 σ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lamBinEntropy (m J) ≤ ε * σ.u J := by
  filter_upwards [h.filterConditionGtZero ε hε] with J hJImpl
  refine le_trans ?_ (hJImpl.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, lamBinEntropy]
  · exact le_mul_of_one_le_left (valueNonneg_22 _) (by exact_mod_cast pos)

theorem SubmoduleSubmoduleConditionCondition_2.expBound_9 (h : SubmoduleSubmoduleConditionCondition_2 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.logBound_25 hε, lamBound_2 σ] with J hJImpl pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) hJImpl
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
end SubmoduleSubmoduleConditionCondition_2

def FilterExpCondition_4 (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def FilterExpCondition (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (g J) (Real.exp ((a + ε) * σ.u J))

section FilterExpCondition
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem cLeExp (σ : UltrafilterFilterAtTopExpNonnegData) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (cLeMul σ C hε).mono fun J hJImpl => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem expIdentity_92 (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  ring_nf

theorem xGt (σ : UltrafilterFilterAtTopExpNonnegData) (x : ℚ) : FilterExpCondition_4 σ 0 fun _ => x := fun ε hε => by
  simpa using cLeExp σ _ hε

theorem FilterExpCondition_4.mul (h : FilterExpCondition_4 σ a c) (h' : FilterExpCondition_4 σ b c') : FilterExpCondition_4 σ (a + b) fun J => c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← expIdentity_92]
  gcongr

theorem filterUpwardsLog_2 (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    FilterExpCondition_4 σ a c := fun ε hε => by
  filter_upwards [h, cLeMul σ (Real.log 2) hε] with J h hJImpl
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith

theorem expGt_9 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) : FilterExpCondition_4 σ ϑ fun J => expInProof_19 (σ.u J) ϑ :=
  filterUpwardsLog_2 (fun _ => expPos_2 _ _) <| (lamBound_2 σ).mono fun J hJImpl => by
    linarith [(abs_le.1 (logBound_138 hJImpl.le ϑ)).2]

theorem expGt_7 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) : FilterExpCondition_4 σ (-ϑ) fun J => (expInProof_19 (σ.u J) ϑ)⁻¹ :=
  filterUpwardsLog_2 (fun _ => inv_pos.2 (expPos_2 _ _)) <| (lamBound_2 σ).mono fun J hJImpl => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (logBound_138 hJImpl.le ϑ)).1]

theorem FilterExpCondition.mono (h : FilterExpCondition σ a g) (le : a ≤ b) : FilterExpCondition σ b g := fun ε hε => by
  filter_upwards [h ε hε, lamBound_2 σ] with J h pos k i
  exact (h k i).trans (by gcongr)

theorem filterUpwardsLamBound (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (g J) (Real.exp (a * σ.u J))) : FilterExpCondition σ a g :=
  fun ε hε => by
    filter_upwards [h, lamBound_2 σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)

theorem filterUpwardsZeroAdd {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : FilterExpCondition σ 0 g := fun ε hε => by
  filter_upwards [cLeExp σ C hε] with J hJImpl k i
  rw [zero_add]
  exact (h J k i).trans hJImpl

theorem matrixGt_19 : FilterExpCondition σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]

theorem selGt_2 (f : ∀ J, κ J → ι J) : FilterExpCondition σ 0 fun J => selImpl ℚ (f J) :=
  filterUpwardsZeroAdd (C := 1) fun J k i => by unfold selImpl; split_ifs <;> simp

theorem pGt {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : FilterExpCondition σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact filterUpwardsZeroAdd fun _ k i => hC ⟨(k, i), rfl⟩

theorem FilterExpCondition.transposeGt (h : FilterExpCondition σ a g) : FilterExpCondition σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ hJImpl k i => hJImpl i k

theorem FilterExpCondition.smul (hc : FilterExpCondition_4 σ a c) (h : FilterExpCondition σ b g) : FilterExpCondition σ (a + b) fun J => c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← expIdentity_92]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)

theorem FilterExpCondition.add (h : FilterExpCondition σ a g) (h' : FilterExpCondition σ a g') : FilterExpCondition σ a fun J => g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), cLeExp σ 2 (half_pos hε)] with J h h' two k i
  have e := expIdentity_92 a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]

theorem FilterExpCondition.mul [∀ J, Fintype (κ J)] (cardGt_2 : SubmoduleSubmoduleConditionCondition_2 σ fun J => Fintype.card (κ J)) {s : ∀ J, Matrix (μ J) (κ J) ℚ}
    (hs : FilterExpCondition σ a s) (h : FilterExpCondition σ b g) : FilterExpCondition σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', cardGt_2.expBound_9 (half_pos hε)] with J hs h hm k i
  have e := expIdentity_92 (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← expIdentity_92]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr

theorem FilterExpCondition.matrixGt_21 {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : FilterExpCondition σ a g) (h' : FilterExpCondition σ a g') :
    FilterExpCondition σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]

theorem FilterExpCondition.matrixGt_2 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, FilterExpCondition σ a (g i)) : FilterExpCondition σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ hJImpl k p => hJImpl p.1 k p.2
end FilterExpCondition

end WordFromColsTheory
end ArithmeticProofFramework
