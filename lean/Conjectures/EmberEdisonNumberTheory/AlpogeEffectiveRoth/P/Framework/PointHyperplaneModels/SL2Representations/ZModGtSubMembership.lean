module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SSupIsCoprime

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ExpandEvenTheory

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

section ContainsSpecialLinearTopCondition
theorem expandEqPow (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : matrixIdentityOnePoint (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * matrixIdentityOnePoint a N f g := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := expandEqMul (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g)
    simp only [expand_expand, ← mul_assoc, ← pow_succ', ih] at h
    exact h

theorem expandIdentity (f g : (ZMod p)[X]) (j : ℕ) :
    onePoint_4 (expand _ (p ^ j) f) (expand _ (p ^ j) g) = onePoint_4 f g := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', ← expand_expand, ← expand_expand, expandIdentity_2, ih]

theorem isMaxOrderIndexSetGtExpand_2 (ha : ∀ v, Even (a v)) (h : IsMaxOrderIndexSet a N f g) (j : ℕ) :
    IsMaxOrderIndexSet (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h := isMaxOrderIndexSetGtExpand (fun v => (ha v).mul_left (p ^ j)) ih
    simp only [expand_expand, ← mul_assoc, ← pow_succ'] at h
    exact h

theorem powIdentity_231 (ha : ∀ v, Even (a v)) (j : ℕ) : sSupIsCoprime (fun v => p ^ j * a v) N = p ^ j * sSupIsCoprime a N := by
  obtain ⟨f, g, h, -⟩ := isMaxOrderIndexSetBound a ha N
  rw [isGreatestCsSupEqEq (isMaxOrderIndexSetGtExpand_2 ha h j), expandEqPow, isGreatestCsSupEqEq h]
end ContainsSpecialLinearTopCondition

section metricSpaceDist
theorem powStrictBound_2 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem absOfPosAbsDiv {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have he := powStrictBound_2 (p := p) e
  have hj := powStrictBound_2 (p := p) j
  have hs : ∀ s t : ℝ, |s / p ^ (e + j) - t / p ^ e| = |s - p ^ j * t| / p ^ (e + j) := fun s t => by
    rw [← abs_of_pos (powStrictBound_2 (p := p) (e + j)), ← abs_div, abs_of_pos (powStrictBound_2 (p := p) (e + j)), pow_add]
    congr 1
    field_simp
  simp only [hs, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (powStrictBound_2 _).le
  exact_mod_cast h

theorem haMulLeft (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(sSupIsCoprime a' N : ℝ) / p ^ (e + j) - sSupIsCoprime a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine absOfPosAbsDiv ?_
  rw [← powIdentity_231 ha j]
  exact haAbsLe ha' fun v => (ha v).mul_left _

theorem expandInProof (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(matrixIdentityOnePoint a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - matrixIdentityOnePoint a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine absOfPosAbsDiv ?_
  rw [← expandEqPow]
  exact subSubSubCancelRightSumSubDistrib _ _ N _ _
end metricSpaceDist

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem evenInProof (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

theorem eNNRealLeMul (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [div_le_iff₀ (powStrictBound_2 e), wt]
  push_cast at h ⊢
  linarith

theorem powBoundInProof_504 (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  have h : (((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (powStrictBound_2 e), wt]
  push_cast at h ⊢
  linarith

theorem tendstoPeriodic (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem tendstoGtAtTop_42 (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) := by
  have h : Tendsto (fun e : ℕ => (ω v : ℝ) - 2 / p ^ e) atTop (𝓝 (ω v)) := by
    simpa using tendsto_const_nhds.sub (tendstoPeriodic (p := p) 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun e => powBoundInProof_504 ω e v) fun e => eNNRealLeMul ω e v

omit [Fact p.Prime] in
theorem submoduleInProof_176 (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v
  simp only [wt, pow_succ, mul_assoc]

theorem tendstoGtLam_6 (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem tendstoGtAtTop_83 (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) := by
  refine tendsto_finsetSum _ fun v _ => Tendsto.abs (Tendsto.sub_const ?_ _)
  exact (tendstoGtAtTop_42 ω v).comp (tendstoGtLam_6 e)

theorem tendstoGtAtTop_40 (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum _ fun v _ => ((tendstoGtAtTop_42 ω v).sub (tendstoGtAtTop_42 ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

theorem tendstoGtAtTop_32 (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (sSupIsCoprime (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (sSupIsCoprime (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0' (fun e => (N.card * 2 : ℝ) / p ^ e) (fun e m hm => ?_) (tendstoPeriodic _)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [dist_comm, Real.dist_eq]
    refine (haMulLeft (evenInProof ω e) (evenInProof ω (e + j)) e j).trans ?_
    rw [mul_div_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_le.2 ?_
    have h2 : (2 : ℝ) / p ^ (e + j) ≤ 2 / p ^ e :=
      div_le_div_of_nonneg_left zero_le_two (powStrictBound_2 e)
        (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) hm)
    constructor <;> linarith [eNNRealLeMul ω e v, powBoundInProof_504 ω e v, eNNRealLeMul ω (e + j) v, powBoundInProof_504 ω (e + j) v]
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  have h0 : 0 ≤ δ := by
    refine ge_of_tendsto' hδ fun e => div_nonneg ?_ (powStrictBound_2 e).le
    obtain ⟨f, g, h, h0⟩ := isMaxOrderIndexSetBound _ (evenInProof ω e) N
    rw [isGreatestCsSupEqEq h]
    exact_mod_cast h0
  exact ⟨⟨δ, h0⟩, hδ⟩

theorem atTopInProof_26 (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < matrixIdentityOnePoint a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, IsMaxOrderIndexSet (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, onePoint_4 (F m) (G m) = onePoint_4 f g := by
  obtain ⟨j₀, hMulLeAdd⟩ := eventually_atTop.1 ((tendstoGtAtTop_83 ω _ e).eventually_lt_const hlt)
  refine eventually_atTop.2 ⟨e + j₀, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hm)
  have h1 := hMulLeAdd j (by omega)
  have h2 := (abs_le.1 (expandInProof (N := N) a (wt p ω (e + j)) f g e j)).1
  have h3 : (0 : ℝ) < (matrixIdentityOnePoint (wt p ω (e + j)) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) := by
    linarith
  rw [← expandIdentity f g j]
  refine resolveRightEq (evenInProof ω _) (hFG _) (h.map (expand (ZMod p) (p ^ j)).toRingHom) ?_
  exact_mod_cast (div_pos_iff_of_pos_right (powStrictBound_2 _)).1 h3

theorem zModIdentity_73 {δ : ℝ} (hδ : Tendsto (fun e => (sSupIsCoprime (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, IsMaxOrderIndexSet (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, onePoint_4 (F m) (G m) = φ := by
  have hz : Tendsto (fun e => ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e|) atTop (𝓝 0) := by
    simpa [abs_sub_comm] using tendstoGtAtTop_83 (N := N) ω (fun v => ω v) 0
  obtain ⟨e, he⟩ := (hz.eventually_lt hδ h0).exists
  obtain ⟨f, g, h, -⟩ := isMaxOrderIndexSetBound _ (evenInProof ω e) N
  rw [isGreatestCsSupEqEq h] at he
  exact ⟨onePoint_4 f g, fun F G hFG => atTopInProof_26 ω h.1 he hFG⟩

theorem zModGtSubMembership (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, IsMaxOrderIndexSet (wt p ω m) N (F m) (G m) := by
  choose F G h _ using fun m => isMaxOrderIndexSetBound _ (evenInProof ω m) N
  exact ⟨F, G, h⟩
end Limit

end ArithmeticProofFramework.ResidueGeometry.ExpandEvenTheory
