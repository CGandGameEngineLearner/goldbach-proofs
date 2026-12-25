module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev zModQ (i : ℕ) (E : σ → MixedSampleSpace → ZMod (p ^ n)) : MixedSampleSpace → σ → ZMod (p ^ i) := fun ω α => lowDigits p i (E α ω)
abbrev submoduleZMod_39 (i : ℕ) (E : σ → MixedSampleSpace → ZMod (p ^ n)) : MixedSampleSpace → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => digitAt p a.1.2 (E a.1.1 ω)

structure SubmoduleZModFlatFlatData (D : PrimeDigitModel W) (E : σ → MixedSampleSpace → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : SmulBoxMatrixInfixlData 𝒦
  indicatorIdentity : ∀ {γ}, IsBoundedWeight p γ → ∀ α, ∀ i < n, D.weightedFiltration γ (digitAt p i ∘ E α) ∈ 𝒦
  topInProof_2 : ∀ x ∈ 𝒦, IsPolarToInvariants x
  fix : ∀ x ∈ 𝒦, IsFixedByStabilizer (fun ω α => E α ω) x
  filterLocal : ∀ {Δ : Type} (Z : MixedSampleSpace → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → digitAt p i (E α ω) = digitAt p i (E α ω')) → entropyFiltration W Z ∈ 𝒦

namespace SubmoduleZModFlatFlatData
variable {D : PrimeDigitModel W} {E : σ → MixedSampleSpace → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : SubmoduleZModFlatFlatData D E 𝒦)
include h
omit [Fintype σ] in
theorem polynomialIdentity (α : σ) {i : ℕ} (hi : i ≤ n) : entropyFiltration W (lowDigits p i ∘ E α) ∈ 𝒦 :=
  h.filterLocal _ (fun β k => β = α ∧ k < i) fun _ _ => (polynomialIdentityIffZMod_2 hi _ _).trans
    ⟨fun e _ k _ hk => hk.1 ▸ e k hk.2, fun e k hk => e α k (hk.trans_le hi) ⟨rfl, hk⟩⟩
omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : entropyFiltration W (zModQ i E) ∈ 𝒦 :=
  h.filterLocal _ (fun _ k => k < i) fun _ _ => funext_iff.trans (forall_congr' fun _ => (polynomialIdentityIffZMod_2 hi _ _).trans
    ⟨fun e k _ hk => e k hk, fun e k hk => e k (hk.trans_le hi) hk⟩)
omit [Fintype σ] in
theorem high (i : ℕ) : entropyFiltration W (submoduleZMod_39 i E) ∈ 𝒦 :=
  h.filterLocal _ (fun _ k => i ≤ k) fun _ _ => funext_iff.trans
    ⟨fun e α k hk hi => e ⟨(α, ⟨k, hk⟩), hi⟩, fun e a => e _ _ a.1.2.2 a.2⟩
omit [Fintype σ] in
theorem xiImpl (α : σ) : truncEntropySum W n (E α) ∈ 𝒦 := h.flat.spanMembership fun _ hi => h.polynomialIdentity α (Finset.mem_range.1 hi).le
theorem subgroupInProof_22 : spanUniv_4 W n E ∈ 𝒦 := h.flat.spanMembership fun α _ => h.xiImpl α
omit [Fintype σ] in
theorem spanRange_2 {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) (α : σ) : digitFiltration D n γ (E α) ∈ 𝒦 :=
  h.flat.spanMembership fun i hi => h.indicatorIdentity (hγ i) α i (Finset.mem_range.1 hi)
end SubmoduleZModFlatFlatData

variable [W.IsDense] [DecidableEq σ] {E L : σ → MixedSampleSpace → ZMod (p ^ n)}
theorem existsFlatIndicatorIdentity (D : PrimeDigitModel W) (hE : IsUniformLocal fun ω α => E α ω) : ∃ 𝒦, SubmoduleZModFlatFlatData D E 𝒦 := by
  classical
  have hd := zModGt hE
  obtain ⟨𝒦, flat, indicatorIdentity, mem, -⟩ := D.flat (E := fun a : σ × Fin n => digitAt p a.2 ∘ E a.1) hd
  refine ⟨𝒦, flat, fun hγ α i hi => indicatorIdentity _ (α, ⟨i, hi⟩) hγ, fun x hx => (mem x hx).1,
    fun x hx => (mem x hx).2.mono fun ω ω' e => funext fun a => congrArg (digitAt p a.2) (congrFun e a.1), fun Z P hZImpl => ?_⟩
  rw [spanIdentity_18 hd (Finset.univ.filter fun a => P a.1 a.2) fun ω ω' => (hZImpl ω ω').trans
    ⟨fun e a ha => e _ _ a.2.2 (Finset.mem_filter.1 ha).2, fun e α i hi hP => e (α, ⟨i, hi⟩) (by simpa using hP)⟩]
  refine flat.spanMembership fun a _ => ?_
  rw [← D.one _ ((iffCardSubmoduleIndep.1 hd).1 a)]
  exact indicatorIdentity _ a (IsBoundedWeight.const 1)

omit [W.IsDense] in
theorem zModCastHom (hE : IsUniformLocal fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : IsUniformLocal (zModQ i E) := by
  have := hE.comp (cardEqFintypeCardCardSubtype ((ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).toAddMonoidHom.compLeft σ)
    (ZMod.castHom_surjective (pow_dvd_pow p hi)).comp_left)
  convert this using 1
  funext ω α
  exact polynomialIdentityEqZMod hi _

theorem spanUnivEqSpan (hE : IsUniformLocal fun ω α => E α ω) : spanUniv_4 W n E = boxSum (Finset.range n) fun i => entropyFiltration W (zModQ i E) := by
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  obtain ⟨𝒦, h⟩ := existsFlatIndicatorIdentity D hE
  refine (h.flat.spanIdentity_33 fun α _ i hi => h.polynomialIdentity α (Finset.mem_range.1 hi).le).trans (spanIdentity fun i hi => ?_)
  exact (spanIdentity_18 (e := fun α => lowDigits p i ∘ E α) (zModCastHom hE (Finset.mem_range.1 hi).le) Finset.univ
    fun _ _ => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem PolynomialIdentityCondition_2.flatEq (h : PolynomialIdentityCondition_2 E L) {i : ℕ} (hi : i ≤ n) : entropyFiltration W (zModQ i L) = entropyFiltration W (zModQ i E) :=
  leAntisymmSetoidBoundEq (fun ω ω' e => funext ((h i hi ω ω').1 (congrFun e))) fun ω ω' e => funext ((h i hi ω ω').2 (congrFun e))

theorem PolynomialIdentityCondition_2.subgroupInProof_22 (h : PolynomialIdentityCondition_2 E L) (hE : IsUniformLocal fun ω α => E α ω) : spanUniv_4 W n L = spanUniv_4 W n E := by
  rw [spanUnivEqSpan hE, spanUnivEqSpan (h.valuationIdentity_2 hE)]
  exact spanIdentity fun i hi => h.flatEq (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem indepSubmoduleZMod (hE : IsUniformLocal fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (zModQ i E) (submoduleZMod_39 i E) :=
  indepGt_3 (zModGt hE) (fun a => a.2 < i)
    (fun _ _ e => funext fun α => (polynomialIdentityIffZMod_2 hi _ _).2 fun k hk => e (α, ⟨k, hk.trans_le hi⟩) hk)
    fun _ _ e => funext fun a => e a.1 a.2.not_gt

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem submoduleZModIdentity_9 {i : ℕ} (hi : i ≤ n) : entropyFiltration W (pairVariables (zModQ i E) (submoduleZMod_39 i E)) = entropyFiltration W fun ω α => E α ω := by
  refine leAntisymmSetoidBoundEq (fun ω ω' e => Prod.ext (funext fun α => congrArg (lowDigits p i) (congrFun e α))
    (funext fun a => congrArg (digitAt p a.1.2) (congrFun e a.1.1))) fun ω ω' e => funext fun α => (bijectiveGtZMod n).1 ?_
  funext k
  rcases lt_or_ge k.1 i with hk | hk
  · exact (polynomialIdentityIffZMod_2 hi _ _).1 (congrFun (congrArg Prod.fst e) α) k hk
  · exact congrFun (congrArg Prod.snd e) ⟨(α, k), hk⟩

theorem pointSubmoduleMatrixCondition {B : FamElimInrDepNilData} {x pointSubmodule : W.M.F} (hxc : IsPolarToInvariants pointSubmodule ∧ B.subringInProof_3 pointSubmodule) (hx : B.subringInProof_3 x) {ϱ : ℝ≥0}
    (h : x ⊞₂ pointSubmodule = ϱ • B.top W) : L2Filtration.IsOpposite x (pointSubmodule ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W) ∧ IsPolarToInvariants (pointSubmodule ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W) ∧
      B.subringInProof_3 (pointSubmodule ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W) ∧
      ∀ u, B.subringInProof_3 u → ϱ * conePairing u (B.top W) ≤ conePairing u x + conePairing u pointSubmodule → L2Filtration.PairingsCancelOnSteps x (pointSubmodule ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W) u := by
  have topInProof : ϱ • B.existsCharZeroIsAlgClosed W ⊞₂ ϱ • B.top W = 0 := valueEqZero_12 ((boxMidIdentityEq _ _).trans B.topInProof) ϱ
  have par : ∀ u : W.M.F, B.subringInProof_3 u → RadialMetricAction.IdealIndRenameBindData (ϱ • B.existsCharZeroIsAlgClosed W) (ϱ • B.top W) u := fun u hu =>
    (RadialMetricAction.IdealIndRenameBindData.symm ((B.topInProof.sEqStep u).1 (FamElimInrDepNilData.topInProof_3 hu))).stepCondition ϱ
  have valueEqZero_32 : L2Filtration.IsOpposite x (pointSubmodule ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W) := by
    rw [L2Filtration.IsOpposite, ← RadialMetricAction.IdealIndRenameBindData.elimInProof topInProof (par x hx) (par pointSubmodule hxc.2), h, boxMidIdentityEq]
    exact topInProof
  refine ⟨valueEqZero_32, (matrixCondition_5 B.topInProof ⟨B.topInProof_2.1, B.subringTop.1.monoSubsetUnionLeft⟩ ⟨B.topInProof_2.2, B.subringTop.2.monoSubsetUnionLeft⟩ hxc.1
    (FamElimInrDepNilData.topInProof_3 hxc.2) ϱ).2, (subringIsClosed B).1.box _ hxc.2 _ ((subringIsClosed B).1.smul _ _ B.subringTop.2), fun u hu e => ?_⟩
  have h₁ := matrixBound u x pointSubmodule
  have h₂ : conePairing u (ϱ • B.existsCharZeroIsAlgClosed W) + conePairing u (ϱ • B.top W) = 0 := par u hu
  rw [h] at h₁
  rw [valueEqZero_32.sEqStep, RadialMetricAction.IdealIndRenameBindData.matrixBound topInProof (par pointSubmodule hxc.2) (par u hu)]
  rw [matrixIdentity_2 _ u (B.top W)] at h₁ h₂
  linarith

theorem existsSpanUnivMatrixCondition (hE : IsUniformLocal fun ω α => E α ω) {B : FamElimInrDepNilData} (hB : B.Is fun ω α => E α ω) :
    ∃ hyInProof_2, L2Filtration.IsOpposite (spanUniv_4 W n E) hyInProof_2 ∧ (IsPolarToInvariants (spanUniv_4 W n E) ∧ B.subringInProof_3 (spanUniv_4 W n E)) ∧
      (IsPolarToInvariants hyInProof_2 ∧ B.subringInProof_3 hyInProof_2) ∧ (∀ y, B.subalgebraMvPolynomial W y → L2Filtration.PairingsCancelOnSteps (spanUniv_4 W n E) hyInProof_2 y) ∧
      ∀ i < n, ∀ y, IsFixedByStabilizer (fun ω α => digitAt p i (E α ω)) y → L2Filtration.PairingsCancelOnSteps (spanUniv_4 W n E) hyInProof_2 y := by
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  obtain ⟨𝒦, h⟩ := existsFlatIndicatorIdentity D hE
  have le : ∀ i ∈ Finset.range n, i ≤ n := fun i hi => (Finset.mem_range.1 hi).le
  have on : ∀ x ∈ 𝒦, IsPolarToInvariants x ∧ B.subringInProof_3 x := fun x hx => ⟨h.topInProof_2 x hx, (h.fix x hx).on hB.ge⟩
  have high : (boxSum (Finset.range n) fun i => entropyFiltration W (submoduleZMod_39 i E)) ∈ 𝒦 := h.flat.spanMembership fun i _ => h.high i
  have sum : spanUniv_4 W n E ⊞₂ (boxSum (Finset.range n) fun i => entropyFiltration W (submoduleZMod_39 i E)) = (n : ℝ≥0) • B.top W := by
    rw [spanUnivEqSpan hE, ← h.flat.spanIdentity_5 (fun i hi => h.low (le i hi)) fun i _ => h.high i,
      spanIdentity fun i hi => (entropyFiltration_pair_and_orthogonal_of_indep (indepSubmoduleZMod hE (le i hi))).1.symm.trans (submoduleZModIdentity_9 (le i hi)),
      spanEqCard, Finset.card_range, hB.top]
  obtain ⟨topInProof, topInProof_2, hcovInProof, comapBound⟩ := pointSubmoduleMatrixCondition (on _ high) (on _ h.subgroupInProof_22).2 sum
  refine ⟨_, topInProof, on _ h.subgroupInProof_22, ⟨topInProof_2, hcovInProof⟩, fun y hy => (matrixIdentity_58 topInProof (on _ h.subgroupInProof_22) ⟨topInProof_2, hcovInProof⟩ hy).1, fun i hi y hy => ?_⟩
  refine comapBound y ((hy.mono fun ω ω' e => funext fun α => congrArg _ (congrFun e α)).on hB.ge) ?_
  have powNeZero : ∀ k ∈ Finset.range n, conePairing y (B.top W) = conePairing y (entropyFiltration W (zModQ k E)) + conePairing y (entropyFiltration W (submoduleZMod_39 k E)) := by
    intro k hk
    have ind := indepSubmoduleZMod hE (le k hk)
    rw [hB.top, ← submoduleZModIdentity_9 (le k hk)]
    rcases lt_or_ge i k with hik | hik
    · obtain ⟨e₁, e₂⟩ := matrixIdentity_19 ind (hy.mono fun ω ω' e => funext fun α =>
        (polynomialIdentityIffZMod_2 (le k hk) _ _).1 (congrFun e α) i hik)
      rw [e₁, e₂, add_zero]
    · obtain ⟨e₁, e₂⟩ := matrixIdentity_19 ind.symm (hy.mono fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      rw [e₂, zero_add, ← e₁]
      exact congrArg _ (leAntisymmSetoidBoundEq (fun _ _ e => congrArg Prod.swap e) fun _ _ e => congrArg Prod.swap e)
  rw [spanUnivEqSpan hE]
  refine le_trans (le_of_eq ?_) (add_le_add (matrixBound_2 y _ _) (matrixBound_2 y _ _))
  rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl powNeZero]
  simp

end ArithmeticProofFramework.ResidueGeometry
