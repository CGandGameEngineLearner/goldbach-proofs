module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DescentIsClosedRangeTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel ZeroNeOneOnePointTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}

theorem finsuppLapplyIdentity_10 {d : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ toLinearMapOnePoint g (coordFunctional p 0) = φ := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![(φ d)⁻¹ • d] ![φ] (by simpa using hφ) (by simp [hd])
  exact ⟨g, hg 0⟩

theorem limTendstoMem (Y : PointHyperplaneModel a) {𝒦 : Set M.F} (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ) (h : ∀ l > n, ∀ s, a.smul (subgroupZMod_5 p 1 l) (Y.pointFiltration s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  have lim : ∀ s z, Tendsto (distLimUnder fun l => a.smul (subgroupZMod_5 p 1 (l + n + 1)) (Y.pointFiltration s)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • z)) → z ∈ 𝒦 := fun s z hz => by
    have mulMemOfReal := hc.mem_of_tendsto hz (.of_forall fun k =>
      kMembership_4 (projIdentity_7 hs hb) k fun l _ => h _ (by omega) s)
    simpa [← mul_smul] using hs 2 _ mulMemOfReal
  exact ⟨lim _ _ (Y.tendstoGtSetoid n).1, lim _ _ (Y.tendstoGtSetoid n).2⟩

theorem matrixMembership_16 (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ conePairing z u}, c • z ∈ {z | 0 ≤ conePairing z u} := fun z hz => by
  rw [Set.mem_ofPred_eq, matrixIdentity_4]
  exact mul_nonneg c.2 hz
theorem matrixMembership_19 (u : M.F) : ∀ z ∈ {z | 0 ≤ conePairing z u}, ∀ w ∈ {z | 0 ≤ conePairing z u}, z ⊞₂ w ∈ {z | 0 ≤ conePairing z u} :=
  fun _ hz _ hw => kMembership_10 (matrixBound_55 u).2 (matrixMembership_16 u) hz hw

theorem matrixEqZero_12 (X : PointHyperplaneModel a) (g : eventuallyFixingGL p) {u : M.F}
    (h : ∀ s t, s ≠ t → conePairing u (X.F (g.1 (pointVector s))) + conePairing u (X.H (toLinearMapOnePoint g (pointCovector t))) = 0) (s) :
    conePairing u (a.smul g (X.pointFiltration s)) = 0 := by
  have pair : ∀ s t, s ≠ t → conePairing u (a.smul g (X.pointFiltration s)) + conePairing u (a.smul g (X.pointFiltration t)) = 0 := fun s t hst => by
    refine le_antisymm (L2Filtration.IsOpposite.matrixNonpos ((coneInProof_5 _ _).2 (X.setoidInProof_4 hst)) u) ?_
    rw [setoidIdentity_6, setoidIdentity_6, matrixIdentity_2, matrixIdentity_2, ← mul_add]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    linarith [h s t hst, h t s hst.symm, matrixBound u (X.F (g.1 (pointVector s))) (X.H (toLinearMapOnePoint g (pointCovector s))),
      matrixBound u (X.F (g.1 (pointVector t))) (X.H (toLinearMapOnePoint g (pointCovector t)))]
  obtain ⟨t, v, h₁, h₂, h₃⟩ := sDistinct_2 s
  linarith [pair _ _ h₁, pair _ _ h₂, pair _ _ h₃]

theorem atTopIdentity (g : eventuallyFixingGL p) {n : ℕ} (hn : ∀ i < n, toLinearMapOnePoint g (coordFunctional p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, toLinearMapOnePoint (g * subgroupZMod_5 p 1 l) (pointCovector s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventuallyFixingGL.finsuppLapplyIdentity_4 g)
  refine ⟨N + n, fun l hl s i hi => ?_⟩
  have mul : ∀ j, toLinearMapOnePoint (g * subgroupZMod_5 p 1 l) (coordFunctional p j) = toLinearMapOnePoint g (coordFunctional p (Equiv.swap 1 l j)) := fun j => by
    rw [← subgroupZMod_10 _ (equivEqN 1 l)]
    rfl
  have h₀ : toLinearMapOnePoint (g * subgroupZMod_5 p 1 l) (coordFunctional p 0) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega), hn i hi]
  have h₁ : toLinearMapOnePoint (g * subgroupZMod_5 p 1 l) (coordFunctional p 1) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_left, hN l (by omega), finsuppLapplyIdentity_2, ite_eq_right (by omega)]
  rcases s with _ | s
  · exact h₀
  · change s • toLinearMapOnePoint (g * subgroupZMod_5 p 1 l) (coordFunctional p 0) (e p i) - toLinearMapOnePoint (g * subgroupZMod_5 p 1 l) (coordFunctional p 1) (e p i) = 0
    rw [h₀, h₁, _root_.smul_zero, sub_zero]

section Descent
variable (i : SubAppZModLeComapData a b)
theorem injectiveInProof_59 : Function.Injective i.linearMapIff := (isometryCone_2 _ _).injective
theorem rangeMembership_20 {z : N.F} (h : z ∈ Set.range i.linearMapIff) (g : eventuallyFixingGL p) : b.smul g z ∈ Set.range i.linearMapIff := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, i.zModEq g x⟩
theorem isClosedRange : IsClosed (Set.range i.linearMapIff) := (isometryCone_2 _ _).isClosedEmbedding.isClosed_range
theorem rangeMembership_5 (c : ℝ≥0) : ∀ z ∈ Set.range i.linearMapIff, c • z ∈ Set.range i.linearMapIff := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, coneIdentity_2 _ _ c x⟩
theorem rangeMembership_7 : ∀ z ∈ Set.range i.linearMapIff, ∀ w ∈ Set.range i.linearMapIff, z ⊞₂ w ∈ Set.range i.linearMapIff := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, coneIdentity _ _ x y⟩
variable {Y : PointHyperplaneModel b} (hf : Y.f 0 ∈ Set.range i.linearMapIff) (hh : Y.h 0 ∈ Set.range i.linearMapIff)
include hf in
theorem rangeMembership_25 {v : FpSpace p} (hvImpl : v ≠ 0) : Y.F v ∈ Set.range i.linearMapIff := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hvImpl
  obtain ⟨g, hg, -⟩ := finsuppLapplyIdentity_10 (d := v) (eventuallyGtAtTopMono j) hj
  rw [← Y.F_smul _ v (inv_ne_zero hj), show (v j)⁻¹ • v = g.1 (e p 0) from hg.symm, ← Y.smul_F g _ (valueNeZero_3 0)]
  exact rangeMembership_20 i hf g
include hh in
theorem rangeMembership_21 {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) : Y.H φ ∈ Set.range i.linearMapIff := by
  obtain ⟨v, hvImpl⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := finsuppLapplyIdentity_10 (d := v) hφ hvImpl
  rw [← hg, ← Y.smul_H g _ (eventuallyGtAtTopMono 0)]
  exact rangeMembership_20 i hh g
include hf hh in
theorem invFunGt :
    IsPointHyperplaneModel a (fun v => Function.invFun i.linearMapIff (Y.F v)) fun φ => Function.invFun i.linearMapIff (Y.H φ) := by
  have F : ∀ {v}, v ≠ 0 → i.linearMapIff (Function.invFun i.linearMapIff (Y.F v)) = Y.F v := fun hvImpl =>
    Function.invFun_eq (rangeMembership_25 i hf hvImpl)
  have H : ∀ {φ}, IsNonzeroFinitelySupported p φ → i.linearMapIff (Function.invFun i.linearMapIff (Y.H φ)) = Y.H φ := fun hφ =>
    Function.invFun_eq (rangeMembership_21 i hh hφ)
  have lowIdentity : ∀ x y, conePairing x y = conePairing (i.linearMapIff x) (i.linearMapIff y) := fun x y => (matrixIdentity_20 _ _ x y).symm
  have box : ∀ x y, i.linearMapIff (x ⊞₂ y) = i.linearMapIff x ⊞₂ i.linearMapIff y := coneIdentity _ _
  have F₀ := F (valueNeZero_3 0)
  have F₁ := F (valueNeZero_3 1)
  have H₀ := H (eventuallyGtAtTopMono 0)
  have H₁ := H (eventuallyGtAtTopMono 1)
  have F₀₁ : e p 0 + e p 1 ≠ 0 := zModEqAdd_3 (p := p) ▸ valueNeZero_5 _
  have hFinsuppLapplyEqAddIdentity : IsNonzeroFinitelySupported p (coordFunctional p 0 + coordFunctional p 1) := by simpa [addIdentity_67] using injectiveMono F₀₁
  refine ⟨fun g d hd => injectiveInProof_59 i ?_, fun g φ hφ => injectiveInProof_59 i ?_, fun c d hc => by rw [Y.F_smul c d hc],
    fun c φ hc => by rw [Y.H_smul c φ hc], ?_, ?_, ?_, ?_, ?_, injectiveInProof_59 i ?_, injectiveInProof_59 i ?_⟩
  · rw [i.zModEq, F hd, F (g.1.map_ne_zero_iff.2 hd), Y.smul_F g d hd]
  · rw [i.zModEq, H hφ, H (hφ.toLinearMapOnePoint g), Y.smul_H g φ hφ]
  · exact (coneIdentity_5 _ (i.logLeNatAbs Unit) _).symm.trans (F₀.symm ▸ Y.mean :)
  · exact (coneInProof_5 _ (i.logLeNatAbs Unit)).1 (F₀.symm ▸ H₀.symm ▸ Y.antipodal :)
  · rw [lowIdentity, F₀, F₁, Y.conePairing_F_F_eq_zero]
  · rw [lowIdentity, F₀, H₁, Y.conePairing_F_H_eq_zero]
  · rw [lowIdentity, H₀, H₁, Y.conePairing_H_H_eq_zero]
  · rw [box, box, F F₀₁, F₀, F₁, Y.box_F_add_self_left]
  · rw [box, box, H hFinsuppLapplyEqAddIdentity, H₀, H₁, Y.box_H_add_self_left]
end Descent
theorem existsEqv (i : SubAppZModLeComapData a b) {Y : PointHyperplaneModel b} (h : ∀ s, Y.pointFiltration s ∈ Set.range i.linearMapIff) :
    ∃ Z : PointHyperplaneModel a, (Z.topNullCondition i).Eqv Y := by
  obtain ⟨hf, hh⟩ := limTendstoMem Y (isClosedRange i) (rangeMembership_5 i) (rangeMembership_7 i) 0
    fun l _ s => rangeMembership_20 i (h s) _
  exact ⟨(invFunGt i hf hh).toModel, Function.invFun_eq hf, Function.invFun_eq hh⟩

end ArithmeticProofFramework.ResidueGeometry.DescentIsClosedRangeTheory
