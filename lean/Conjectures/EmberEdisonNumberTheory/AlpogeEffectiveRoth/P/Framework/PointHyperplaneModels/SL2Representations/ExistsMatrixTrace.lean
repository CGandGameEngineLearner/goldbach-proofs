module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SubSubSubCancelRightSumSubDistrib
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.ZModGtSubMembership

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry

section Real
variable {p : ℕ} [Fact p.Prime]
theorem existsOnePointZMod_2 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, IsMaxOrderIndexSet (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (matrixIdentityOnePoint (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, onePoint_4 (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := ExpandEvenTheory.tendstoGtAtTop_32 ω N
  have ht : ∀ f g : ℕ → (ZMod p)[X], (∀ e, IsMaxOrderIndexSet (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (matrixIdentityOnePoint (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) := fun f g h =>
    hδ.congr fun e => by rw [ExpandEvenTheory.isGreatestCsSupEqEq (h e)]
  by_cases h0 : 0 < δ
  · obtain ⟨φ, hφ⟩ := ExpandEvenTheory.zModIdentity_73 ω hδ h0
    exact ⟨δ, φ, fun f g h => ⟨ht f g h, fun _ => hφ f g h⟩⟩
  · exact ⟨δ, id, fun f g h => ⟨ht f g h, fun h => absurd h h0⟩⟩
def onePointZMod_7 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 := (existsOnePointZMod_2 N ω).choose
def onePointZMod_14 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (existsOnePointZMod_2 N ω).choose_spec.choose
abbrev onePointZMod_10 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := onePointZMod_7 N fun _ => ω
abbrev existsMatrixTrace (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) := onePointZMod_14 N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem tendstoAtTop_3 (f g : ℕ → (ZMod p)[X]) (h : ∀ e, IsMaxOrderIndexSet (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (matrixIdentityOnePoint (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (onePointZMod_7 N ω)) ∧
      (0 < onePointZMod_7 N ω → ∀ᶠ e in atTop, onePoint_4 (f e) (g e) = onePointZMod_14 N ω) :=
  (existsOnePointZMod_2 N ω).choose_spec.choose_spec f g h
private theorem tendstoGtAtTop_68 : Tendsto (fun e => (ExpandEvenTheory.sSupIsCoprime (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (onePointZMod_7 N ω)) := by
  obtain ⟨F, G, h⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  exact (tendstoAtTop_3 N ω F G h).1.congr fun e => by rw [ExpandEvenTheory.isGreatestCsSupEqEq (h e)]
theorem isCoprimeExpandEq {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (matrixIdentityOnePoint (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) / p ^ e)
      atTop (𝓝 δ)) : (onePointZMod_7 N ω : ℝ) = δ ∧ onePointZMod_14 N ω = onePoint_4 f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hp : ∀ᶠ e in atTop, 0 < matrixIdentityOnePoint (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) := by
    filter_upwards [hl.eventually_const_lt hδ] with e he
    exact_mod_cast (div_pos_iff_of_pos_right (ExpandEvenTheory.powStrictBound_2 e)).1 he
  have hLe_2 : (onePointZMod_7 N ω : ℝ) = δ := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendstoGtAtTop_68 N ω) hl ?_
    filter_upwards [hp] with e he
    rw [ExpandEvenTheory.isGreatestCsSupEqEq (ExpandEvenTheory.isMaxOrderIndexSet (ExpandEvenTheory.evenInProof ω e) (hc e) he)]
  refine ⟨hLe_2, ?_⟩
  obtain ⟨F, G, hFG⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  have h0 : 0 < onePointZMod_7 N ω := NNReal.coe_pos.1 (hLe_2 ▸ hδ)
  obtain ⟨e, h1, h2⟩ := (((tendstoAtTop_3 N ω F G hFG).2 h0).and hp).exists
  rw [← h1, ExpandEvenTheory.resolveRightEq (ExpandEvenTheory.evenInProof ω e) (hFG e) (hc e) h2, ExpandEvenTheory.expandIdentity]
theorem subLeSum : |(onePointZMod_7 N ω : ℝ) - onePointZMod_7 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| :=
  le_of_tendsto_of_tendsto' ((tendstoGtAtTop_68 N ω).sub (tendstoGtAtTop_68 N ω')).abs (ExpandEvenTheory.tendstoGtAtTop_40 ω ω')
    fun e => ExpandEvenTheory.haMulLeft (ExpandEvenTheory.evenInProof ω' e) (ExpandEvenTheory.evenInProof ω e) e 0
theorem minEqSum (h : onePointZMod_14 N ω ≠ onePointZMod_14 N ω') :
    min (onePointZMod_7 N ω) (onePointZMod_7 N ω') = 0 ∨ (onePointZMod_7 N ω : ℝ) + onePointZMod_7 N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hFG⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  obtain ⟨F', G', hIsMaxOrderIndexSetEqHbest⟩ := ExpandEvenTheory.zModGtSubMembership ω' N
  obtain ⟨t, hφ⟩ := tendstoAtTop_3 N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendstoAtTop_3 N ω' F' G' hIsMaxOrderIndexSetEqHbest
  refine le_of_tendsto_of_tendsto (t.add t') (ExpandEvenTheory.tendstoGtAtTop_40 ω ω') ?_
  filter_upwards [hφ h1, hφ' h2] with e he heImpl
  have hle := (ExpandEvenTheory.mulIdentityInlLe (ExpandEvenTheory.evenInProof ω' e) (hIsMaxOrderIndexSetEqHbest e) (hFG e).1).resolve_left
    fun hvImpl => h (he.symm.trans (hvImpl.symm.trans heImpl))
  have hle' : (matrixIdentityOnePoint (wt p ω' e) N (F e) (G e) : ℝ) / p ^ e ≤ -(matrixIdentityOnePoint (wt p ω' e) N (F' e) (G' e) / p ^ e) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (ExpandEvenTheory.powStrictBound_2 e).le
  have hlip := ExpandEvenTheory.expandInProof (N := N) (wt p ω' e) (wt p ω e) (F e) (G e) e 0
  simp only [pow_zero, expand_one, add_zero] at hlip
  linarith [(abs_le.1 hlip).2]
theorem sumBound_6 : onePointZMod_7 N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hFG⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto' (tendstoAtTop_3 N ω F G hFG).1 fun e => ?_
  have h : (matrixIdentityOnePoint (wt p ω e) N (F e) (G e) : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) := by
    exact_mod_cast ExpandEvenTheory.sumBound_36 (wt p ω e) N (F e) (G e)
  refine (div_le_div_of_nonneg_right h (ExpandEvenTheory.powStrictBound_2 e).le).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun v _ => ExpandEvenTheory.eNNRealLeMul ω e v
theorem mulIdentity_116 : onePointZMod_7 N (fun v => p * ω v) = p * onePointZMod_7 N ω ∧
    (0 < onePointZMod_7 N ω → onePointZMod_14 N (fun v => p * ω v) = onePointZMod_14 N ω) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, G, hFG⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  obtain ⟨t, hφ⟩ := tendstoAtTop_3 N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendstoAtTop_3 N (fun v => p * ω v) (fun e => F (e + 1)) (fun e => G (e + 1))
    fun e => ExpandEvenTheory.submoduleInProof_176 ω e ▸ hFG (e + 1)
  have hδ : onePointZMod_7 N (fun v => p * ω v) = p * onePointZMod_7 N ω := by
    refine NNReal.coe_injective (tendsto_nhds_unique t' ?_)
    refine ((t.comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    simp only [ExpandEvenTheory.submoduleInProof_176, Function.comp, pow_succ]
    field_simp
  refine ⟨hδ, fun h0 => ?_⟩
  have h1 := hφ' (hδ ▸ mul_pos (Nat.cast_pos.2 hp) h0)
  obtain ⟨e, h2, h3⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually (hφ h0))).exists
  exact h2.symm.trans h3
end Real

end ArithmeticProofFramework.ResidueGeometry
