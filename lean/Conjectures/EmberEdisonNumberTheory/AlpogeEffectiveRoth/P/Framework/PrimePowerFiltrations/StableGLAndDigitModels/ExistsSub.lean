module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ToFunInvFun
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SubmoduleSystemSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.NonemptyOfIsPushforward

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
open RadialMetricAction
variable {p : ℕ} [Fact p.Prime]

theorem xMembership_7 {M M' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) (B' : WeightedProjectiveModel p M') {𝒦 : Set (M.F × M'.F)}
    (spanInProof_19 : SmulBoxClosedConeData 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦) (hH : ∀ φ, IsNonzeroFinitelySupported p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦)
    {γ} (hγ : IsBoundedWeight p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (coordFunctional p 0), B'.H γ (coordFunctional p 0)) ∈ 𝒦 :=
  have h := B.toLinearMapMembership B' spanInProof_19 1 0 (fun d hd => hF d fun e => hd (by simp [e, IsSupportedBelow])) (fun φ hφ _ => hH φ hφ) hγ
  ⟨h.1 _ (valueNeZero_3 0), h.2 _ (eventuallyGtAtTopMono 0) (by simp [FinsuppSingleCondition_2])⟩

theorem memComapBoundGe {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {σ : Type} [Fintype σ] [DecidableEq σ] {n : σ → ℕ}
    (hn : Function.Injective n) : L2Filtration.TopComapBoundConstData (fun j : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (coordFunctional p (n j.1)) := by
  obtain ⟨𝒦, -, mem, comapBound⟩ := B.flatIdentity (fun α => e p (n α)) (fun α => coordFunctional p (n α))
    (fun _ => eventuallyGtAtTopMono _) (by simp [hn.eq_iff])
  exact ⟨fun j => B.topInProof j.2.2 (eventuallyGtAtTopMono _) (by simp),
    fun i j => ⟨comapBound _ _ i.2.2 _ (mem _ _ j.2.2).1, comapBound _ _ i.2.2 _ (mem _ _ j.2.2).2⟩⟩

theorem existsExistsInjectiveNatPair (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, OrderDualCondition t := by
  obtain ⟨c, hc⟩ := exists_injective_nat L
  refine ⟨fun l => ⟨Nat.pair (c l), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩, fun a b ne => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', e⟩
  exact ne (hc (Nat.pair_eq_pair.1 e).1).symm
theorem OrderDualCondition.injectiveAlgebraMap {L : Type} {t : L → ℕ ↪ ℕ} (h : OrderDualCondition t) : Function.Injective fun l => t l 0 :=
  fun _ _ e => by_contra fun ne => Set.disjoint_left.1 (h ne) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : ResidueGaussianGeometry p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : OrderDualCondition s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : OrderDualCondition t)
include hq hs ht

theorem existsSub_7 : ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
    (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, FilterLocalRangeImageAllEventually i y) → ∃ x, FiniteMassSubmoduleSystem.mapFiltration φ hφ x = y (s α) ∧
      FiniteMassSubmoduleSystem.mapFiltration ψ hψ x = (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => y (t ⟨α, l⟩) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := existsSub_2 (M := W.M) (N := W.M)
    {z | ∀ᶠ i in atTop, z = (0, 0) ∨ ∃ α y, FilterLocalRangeImageAllEventually i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => y (t ⟨α, l⟩))}
    (.of_forall fun _ => .inl rfl) fun v z a hz => by
      obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
      have c : ∀ α l, SupportMonomialCondition i (s α) (t ⟨α, l⟩) := fun α l => (SupportMonomialCondition.nonempty_of_isPushforward ..).some
      refine equivFinCardGt (I := fun α => coordIndices p (s α) i) (fun _ _ ne => disjointInProof (hs ne)) hq
        (fun α l => (c α l).move) (fun _ _ ne => disjointInProof (ht ne)) v z a fun k => (hi k).imp_right ?_
      rintro ⟨α, y, hy, e⟩
      obtain ⟨x, on, hx⟩ := hy.rangeImageIdentity_2 (s α)
      exact ⟨α, x, on, by simp only [e, hx, hy.carry]⟩
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => h _ (hy.mono fun i hi => .inr ⟨α, y, hi, rfl⟩)⟩

theorem existsSub_3 [DecidableEq σ] (D : PrimeDigitModel W) : ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
    (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ} → M₀.F), L2Filtration.TopComapBoundConstData x x' ∧ ∀ α γ,
      FiniteMassSubmoduleSystem.mapFiltration φ hφ (x (α, γ)) = D.weightedFiltration γ.1 (coordVar p (s α 0)) ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => D.weightedFiltration (γ.1 ∘ aevalIdentity_12 p √(q α)) (coordVar p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := existsSub_7 (W := W) hq hs ht
  have link : ∀ γ, IsBoundedWeight p γ → ∀ n, (D.B all).F γ (e p n) = D.weightedFiltration γ (coordVar p n) := fun γ hγ n => by
    rw [D.link all γ _ hγ (valueNeZero_3 n), e, finsuppEqCoord]; rfl
  have key : ∀ j : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ}, ∃ x x', FiniteMassSubmoduleSystem.mapFiltration φ hφ x = (D.B all).F j.2.1 (e p (s j.1 0)) ∧
      FiniteMassSubmoduleSystem.mapFiltration φ hφ x' = (D.B all).H j.2.1 (coordFunctional p (s j.1 0)) ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ x = (NNReal.sqrt (q j.1))⁻¹ •
        boxSum Finset.univ fun l => D.weightedFiltration (j.2.1 ∘ aevalIdentity_12 p √(q j.1)) (coordVar p (t ⟨j.1, l⟩ 0)) := by
    rintro ⟨α, γ, hγ⟩
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    have pos : 0 < NNReal.sqrt (q α) := by simpa using hq α
    obtain ⟨B, hB⟩ := subgroupEquivEqApp (D.B all) (s α)
    obtain ⟨B', hB'⟩ := spanIdentity_40 (D.B all) (t := fun l => t ⟨α, l⟩) (fun _ _ ne => ht (by simpa using ne)) pos
    have one : IsBoundedWeight p 1 := IsBoundedWeight.const 1
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := xMembership_7 B B' (rangeGt_3 φ ψ hφ hψ)
      (fun d hd => (h α _ (allGt_2 D hd)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).1 d).symm) (hx.2.trans ((hB' 1 one).1 d hd).symm))
      (fun χ hχ => (h α _ (allGt D hχ)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).2 χ).symm) (hx.2.trans ((hB' 1 one).2 χ hχ).symm)) hγ
    rw [(hB γ hγ).1, (hB' γ hγ).1 _ (valueNeZero_3 0), zModIdentity_10, Prod.mk.injEq] at hx
    rw [(hB γ hγ).2, finsuppLapplyIdentity, Prod.mk.injEq] at hx'
    refine ⟨x, x', hx.1, hx'.1, hx.2.trans ?_⟩
    simp only [zModIdentity_10, link _ (aevalIdentity_72 hγ (NNReal.coe_pos.2 pos))]
    rw [Real.coe_sqrt, NNReal.coe_natCast]
  choose x x' hx hx' hIdealIdentity_3 using key
  have comm := memComapBoundGe (D.B all) hs.injectiveAlgebraMap
  refine ⟨M₀, φ, ψ, hφ, hψ, x, x', ⟨fun j => (coneInProof_5 φ hφ).1 ?_, fun i j => ?_⟩,
    fun α γ => ⟨(hx _).trans (link _ γ.2 _), hIdealIdentity_3 _⟩⟩
  · rw [hx, hx']; exact comm.topInProof j
  · rw [← coneInProof_4 φ hφ, ← coneInProof_4 φ hφ, hx, hx', hx, hx']; exact comm.comapBound i j

end ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
