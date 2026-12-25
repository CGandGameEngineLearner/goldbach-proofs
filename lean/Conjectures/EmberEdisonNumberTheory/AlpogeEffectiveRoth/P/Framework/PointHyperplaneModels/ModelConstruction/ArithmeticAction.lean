module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.SuppBack

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N M' N' : FiniteMassSubmoduleSystem.{0} K}

variable (p) in
structure ClosedIsClosedSmulMemSpanPairData (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (frobeniusLimitFp z (onePointEmbedding p s), frobeniusLimitFp z' (onePointEmbedding p s)) ∈ 𝒦

theorem appOnePoint_3 (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (h : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    frobeniusLimitFp (fun v => FiniteMassSubmoduleSystem.mapFiltration φ h (z v)) t = FiniteMassSubmoduleSystem.mapFiltration φ h (frobeniusLimitFp z t) :=
  appRangeCondition p _ (fun v => z (Function.invFun (onePointEmbedding p) v)) t φ h

namespace ClosedIsClosedSmulMemSpanPairData
variable {𝒦 : Set (M.F × N.F)} (spanInProof_19 : ClosedIsClosedSmulMemSpanPairData p 𝒦)
include spanInProof_19
theorem comapSubmodule (φ : M'.toSubmoduleSystem.Hom M.toSubmoduleSystem) (h : ∀ A : M'.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
    (ψ : N'.toSubmoduleSystem.Hom N.toSubmoduleSystem) (k : ∀ A : N'.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (ψ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    ClosedIsClosedSmulMemSpanPairData p {x : M'.F × N'.F | (FiniteMassSubmoduleSystem.mapFiltration φ h x.1, FiniteMassSubmoduleSystem.mapFiltration ψ k x.2) ∈ 𝒦} where
  closed := spanInProof_19.closed.preimage ((isometryCone_2 φ h).continuous.prodMap (isometryCone_2 ψ k).continuous)
  smul c x hx := by simpa only [Set.mem_ofPred_eq, coneIdentity_2] using spanInProof_19.smul c _ hx
  box x hx y hy := by simpa only [Set.mem_ofPred_eq, coneIdentity] using spanInProof_19.box _ hx _ hy
  fib z z' s hz := by simpa only [Set.mem_ofPred_eq, appOnePoint_3] using spanInProof_19.fib _ _ s hz

theorem kMembership_4 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (distLimUnder x n, distLimUnder y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    rw [distLimUnder, distLimUnder, toNNRealIdentity_2 _ _ ht, toNNRealIdentity_2 _ _ ht]
    exact spanInProof_19.box (_, _) (spanInProof_19.smul _ (distLimUnder x n, distLimUnder y n) ih) (_, _) (spanInProof_19.smul _ (x _, y _) (h (n + 1)))

theorem closedMemOfTendstoMem {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F} {v : N.F}
    (hx : Tendsto (distLimUnder x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (distLimUnder y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have mulMemOfReal := spanInProof_19.closed.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall (spanInProof_19.kMembership_4 h))
  simpa [← mul_smul] using spanInProof_19.smul 2 _ mulMemOfReal

variable {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
theorem arithmeticActionImpl (g g' : eventuallyFixingGL p) : ClosedIsClosedSmulMemSpanPairData p {x : M.F × N.F | (a.smul g x.1, b.smul g' x.2) ∈ 𝒦} :=
  spanInProof_19.comapSubmodule _ (a.rank_hom_app g Unit) _ (b.rank_hom_app g' Unit)

variable [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1) {X : PointHyperplaneModel a} {X' : PointHyperplaneModel b}
  (B : SpectralRepresentation X) (B' : SpectralRepresentation X')
include hM hN
theorem setoidMembership (g : eventuallyFixingGL p) (hF : ∀ s, (X.F (g.1 (pointVector s)), X'.F (g.1 (pointVector s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (toLinearMapOnePoint g (pointCovector s)), X'.H (toLinearMapOnePoint g (pointCovector s))) ∈ 𝒦) (γ s) :
    (a.smul g ((B.ofWeight γ).pointFiltration s), b.smul g ((B'.ofWeight γ).pointFiltration s)) ∈ 𝒦 := by
  have h := spanInProof_19.arithmeticActionImpl (a := a) (b := b) g g
  have setoidInProof : ∀ s, (X.pointFiltration s, X'.pointFiltration s) ∈ {x : M.F × N.F | (a.smul g x.1, b.smul g x.2) ∈ 𝒦} := fun s => by
    refine h.smul _ (_, _) (h.box (_, _) ?_ (_, _) ?_)
    · simpa only [Set.mem_ofPred_eq, PointHyperplaneModel.smul_F _ g _ (valueNeZero_5 s)] using hF s
    · simpa only [Set.mem_ofPred_eq, PointHyperplaneModel.smul_H _ g _ (linearMapZeroApply s)] using hH s
  exact B.toLinearMapMembership hM hN B' _ h.closed h.smul h.box setoidInProof
    (fun l s => h.fib _ _ s fun v => h.smul l _ (setoidInProof v)) γ s

theorem fieldIdentity (g : eventuallyFixingGL p) (n : ℕ)
    (hF : ∀ m > n, ∀ s, (X.F ((g * subgroupZMod_5 p 1 m).1 (pointVector s)), X'.F ((g * subgroupZMod_5 p 1 m).1 (pointVector s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s, (X.H (toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (pointCovector s)), X'.H (toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (pointCovector s))) ∈ 𝒦)
    (γ) : ((B.ofWeight γ).F (g.1 (e p 0)), (B'.ofWeight γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.ofWeight γ).H (toLinearMapOnePoint g (coordFunctional p 0)), (B'.ofWeight γ).H (toLinearMapOnePoint g (coordFunctional p 0))) ∈ 𝒦 := by
  have h := spanInProof_19.arithmeticActionImpl (a := a) (b := b) g g
  have setoidInProof : ∀ s l, (a.smul (subgroupZMod_5 p 1 (l + n + 1)) ((B.ofWeight γ).pointFiltration s), b.smul (subgroupZMod_5 p 1 (l + n + 1))
      ((B'.ofWeight γ).pointFiltration s)) ∈ {x : M.F × N.F | (a.smul g x.1, b.smul g x.2) ∈ 𝒦} := fun s l => by
    simpa only [Set.mem_ofPred_eq, ← Action.mulIdentity_47] using
      spanInProof_19.setoidMembership hM hN B B' _ (hF (l + n + 1) (by omega)) (hH (l + n + 1) (by omega)) γ s
  constructor
  · simpa only [Set.mem_ofPred_eq, PointHyperplaneModel.smul_F _ g _ (valueNeZero_3 0)] using
      h.closedMemOfTendstoMem (setoidInProof _) ((B.ofWeight γ).tendstoGtSetoid n).1 ((B'.ofWeight γ).tendstoGtSetoid n).1
  · simpa only [Set.mem_ofPred_eq, PointHyperplaneModel.smul_H _ g _ (eventuallyGtAtTopMono 0)] using
      h.closedMemOfTendstoMem (setoidInProof _) ((B.ofWeight γ).tendstoGtSetoid n).2 ((B'.ofWeight γ).tendstoGtSetoid n).2
end ClosedIsClosedSmulMemSpanPairData

private theorem zModIdentity_346 (g : eventuallyFixingGL p) {m : ℕ} (hm : 0 < m) (h : g.1 (e p m) = e p m)
    (h' : toLinearMapOnePoint g (coordFunctional p m) = coordFunctional p m) :
    (∀ s : ZMod p, (g * subgroupZMod_5 p 1 m).1 (pointVector s) = g.1 (e p 0) + s • e p m) ∧
    (g * subgroupZMod_5 p 1 m).1 (pointVector OnePoint.infty) = e p m ∧
    (∀ s : ZMod p, toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (pointCovector s) = s • toLinearMapOnePoint g (coordFunctional p 0) - coordFunctional p m) ∧
    toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (pointCovector OnePoint.infty) = toLinearMapOnePoint g (coordFunctional p 0) := by
  have s0 : Equiv.swap 1 m 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have v : ∀ i, (g * subgroupZMod_5 p 1 m).1 (e p i) = g.1 (e p (Equiv.swap 1 m i)) := fun i => by
    rw [← subgroupZMod_9 _ (equivEqN 1 m)]; rfl
  have f : ∀ i, toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (coordFunctional p i) = toLinearMapOnePoint g (coordFunctional p (Equiv.swap 1 m i)) := fun i => by
    rw [← subgroupZMod_10 _ (equivEqN 1 m)]; rfl
  refine ⟨fun s => ?_, ?_, fun s => ?_, ?_⟩
  · change (g * subgroupZMod_5 p 1 m).1 (e p 0 + s • e p 1) = _
    rw [map_add, _root_.map_smul, v, v, s0, Equiv.swap_apply_left, h]
  · change (g * subgroupZMod_5 p 1 m).1 (e p 1) = _
    rw [v, Equiv.swap_apply_left, h]
  · change s • toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (coordFunctional p 0) - toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (coordFunctional p 1) = _
    rw [f, f, s0, Equiv.swap_apply_left, h']
  · change toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (coordFunctional p 0) = _
    rw [f, s0]

theorem ClosedIsClosedSmulMemSpanPairData.evalEqZero {𝒦 : Set (M.F × N.F)} (spanInProof_19 : ClosedIsClosedSmulMemSpanPairData p 𝒦) {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
    [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1) {X : PointHyperplaneModel a} {X' : PointHyperplaneModel b}
    (B : SpectralRepresentation X) (B' : SpectralRepresentation X') {d : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - coordFunctional p m), X'.H (s • φ - coordFunctional p m)) ∈ 𝒦)
    (memSpanPair : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.ofWeight γ).F d, (B'.ofWeight γ).F d) ∈ 𝒦 ∧ ((B.ofWeight γ).H φ, (B'.ofWeight γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity (n := 1) (fun _ => d) (fun _ => φ) (fun _ => hφ) fun i j => by
    rw [hd, Subsingleton.elim i j, ite_eq_left rfl]
  obtain ⟨rfl, rfl⟩ : g.1 (e p 0) = d ∧ toLinearMapOnePoint g (coordFunctional p 0) = φ := hg 0
  have signIdentity : ∀ᶠ m in atTop, g.1 (e p m) = e p m := g.2
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((signIdentity.and (eventuallyFixingGL.finsuppLapplyIdentity_4 g)).and (hF.and hH))
  refine spanInProof_19.fieldIdentity hM hN B B' g n (fun m hm s => ?_) (fun m hm s => ?_) γ
  all_goals
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hn m hm.le
    obtain ⟨p₁, p₂, p₃, p₄⟩ := zModIdentity_346 g (Nat.zero_lt_of_lt hm) h₁ h₂
  · induction s using OnePoint.rec with
    | infty => rwa [p₂]
    | coe s => rw [p₁]; exact h₄ s
  · induction s using OnePoint.rec with
    | infty => rwa [p₄]
    | coe s => rw [p₃]; exact h₅ s

theorem IsNonzeroFinitelySupported.univLeAdd {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra! h0
  exact h.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h0 l))

private theorem zModEqZero_22 {i : ℕ} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hi : ∀ l < i, φ (e p l) = 0) :
    ∀ᶠ m in atTop, ∀ s : ZMod p, IsNonzeroFinitelySupported p (s • φ - coordFunctional p m) ∧ ∀ l < i, (s • φ - coordFunctional p m) (e p l) = 0 := by
  filter_upwards [hφ.2, eventually_ge_atTop i] with m hm himImpl s
  refine ⟨⟨fun h => ?_, ?_⟩, fun l hl => ?_⟩
  · simpa [hm] using LinearMap.congr_fun h (e p m)
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n hn hmn
    simp [hn, hmn.ne]
  · simp [hi l hl, (hl.trans_le himImpl).ne']

private theorem valueEqZero_909 {i l : ℕ} (h : i ≤ l) (c : ZMod p) : ∀ k < i, (c • coordFunctional p l) (e p k) = 0 :=
  fun k hk => by simp [(hk.trans_le h).ne']

private theorem memSpanPairEq (l m : ℕ) : e p l m = if m = l then 1 else 0 := finsuppLapplyIdentity_2 m l

private theorem addNeSupport {i m : ℕ} (h : i < m) (s : ZMod p) :
    e p i + s • e p m ≠ 0 ∧ ∀ l ∈ (e p i + s • e p m).support, i ≤ l := by
  refine ⟨fun h0 => ?_, fun l hl => ?_⟩
  · simpa [memSpanPairEq, h.ne] using DFunLike.congr_fun h0 i
  · by_contra hlt
    have hlt := not_le.1 hlt
    simp [memSpanPairEq, hlt.ne, (hlt.trans h).ne] at hl

private theorem iLeL {i m : ℕ} (h : i ≤ m) : ∀ l ∈ (e p m).support, i ≤ l := fun l hl => by
  have : l = m := by simpa [memSpanPairEq] using hl
  omega

private theorem linearIndependentZMod_12 {i : ℕ} {d : FpSpace p} (h₀ : d ≠ 0) (hi : d.support ⊆ Finset.range i) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  have hd : d i = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have ht : t = 0 := by simpa [memSpanPairEq, hd] using DFunLike.congr_fun h i
  exact ⟨by simpa [ht, h₀] using h, ht⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem PointHyperplaneModel.addIdentity_303 {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) {d d' : FpSpace p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' :=
  (X.smulEqCongEq h <| Submodule.span_eq_span
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, -1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))).symm

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem addIdentity_872 {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) {i : ℕ} {d : FpSpace p} (h₀ : d ≠ 0)
    (hi : d.support ⊆ Finset.range i) : X.F d = X.F (d + e p i) ⊞₂ X.f i ⊞₂ X.h i := by
  have hd : coordFunctional p i d = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have hNeInProof : coordFunctional p i (e p i) ≠ 0 := by simp
  have topInProof := X.valueEqZero_32 (eventuallyGtAtTopMono i) hNeInProof
  rw [X.addIdentity_303 (linearIndependentZMod_12 h₀ hi)]
  exact (IdealIndRenameBindData.equivEqZero topInProof ((topInProof.sEqStep _).1 (X.topConstSmul.impTopSmulEq (eventuallyGtAtTopMono i) hNeInProof h₀ (.inl hd)))).symm

namespace ClosedIsClosedSmulMemSpanPairData
variable {𝒦 : Set (M.F × N.F)} (spanInProof_19 : ClosedIsClosedSmulMemSpanPairData p 𝒦) {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
  [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1) {X : PointHyperplaneModel a} {X' : PointHyperplaneModel b}
  (B : SpectralRepresentation X) (B' : SpectralRepresentation X') {i : ℕ}
  (hH : ∀ φ, IsNonzeroFinitelySupported p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)
include spanInProof_19 hM hN hH

theorem monoMem {d : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hi : ∀ l < i, φ (e p l) = 0) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.ofWeight γ).F d, (B'.ofWeight γ).F d) ∈ 𝒦 ∧ ((B.ofWeight γ).H φ, (B'.ofWeight γ).H φ) ∈ 𝒦 :=
  spanInProof_19.evalEqZero hM hN B B' hφ hd hF ((zModEqZero_22 hφ hi).mono fun _ h s => hH _ (h s).1 (h s).2) (hH φ hφ hi) γ

theorem aevalNeIdeal {d₀ : FpSpace p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : FpSpace p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.ofWeight γ).F d₀, (B'.ofWeight γ).F d₀) ∈ 𝒦 := by
  have hd : coordFunctional p i d₀ = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have main : ∀ c : ZMod p, ((B.ofWeight γ).F (c • d₀ + e p i), (B'.ofWeight γ).F (c • d₀ + e p i)) ∈ 𝒦 ∧
      ((B.ofWeight γ).h i, (B'.ofWeight γ).h i) ∈ 𝒦 := fun c => by
    refine spanInProof_19.monoMem hM hN B B' hH (eventuallyGtAtTopMono i) (by simpa using valueEqZero_909 (p := p) (le_refl i) 1)
      (by simp [hd]) ?_ γ
    filter_upwards [eventually_gt_atTop i] with m hm
    refine ⟨by simpa using hF 0 _ (valueNeZero_3 m) (iLeL hm.le), fun s => ?_⟩
    rw [add_assoc]
    exact hF c _ (addNeSupport hm s).1 (addNeSupport hm s).2
  have m₀ := main 0
  have m₁ := main 1
  simp only [_root_.zero_smul, zero_add, one_smul] at m₀ m₁
  rw [addIdentity_872 (B.ofWeight γ) h₀ hi, addIdentity_872 (B'.ofWeight γ) h₀ hi]
  exact spanInProof_19.box (_, _) (spanInProof_19.box (_, _) m₁.1 (_, _) m₀.1) (_, _) m₀.2

theorem all (hF : ∀ d : FpSpace p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.ofWeight γ).F d, (B'.ofWeight γ).F d) ∈ 𝒦) ∧
      ∀ φ, IsNonzeroFinitelySupported p φ → (∀ l < i, φ (e p l) = 0) → ((B.ofWeight γ).H φ, (B'.ofWeight γ).H φ) ∈ 𝒦 := by
  have out : ∀ (d : FpSpace p) (l : ℕ), i ≤ l → d l ≠ 0 → (X.F d, X'.F d) ∈ 𝒦 := fun d l hl h => hF d fun hs => by
    have := Finset.mem_range.1 (hs (Finsupp.mem_support_iff.2 h))
    omega
  have signIdentity : ∀ (d : FpSpace p) (l : ℕ), i ≤ l → d l ≠ 0 → ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦 := fun d l hl h => by
    filter_upwards [eventually_gt_atTop l] with m hm
    exact ⟨out _ m (by omega) (by simp [memSpanPairEq]), fun s => out _ l hl (by simpa [memSpanPairEq, hm.ne] using h)⟩
  refine ⟨fun d hd => ?_, fun φ hφ hi => ?_⟩
  · by_cases hi : d.support ⊆ Finset.range i
    · refine spanInProof_19.aevalNeIdeal hM hN B B' hH hd hi (fun c v hvImpl hv' => ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hvImpl
      have hdl : d l = 0 := by
        by_contra h
        exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hv' l hl)
      exact out _ l (hv' l hl) (by simpa [hdl] using hl)
    · obtain ⟨l, hl, hilImpl⟩ := Finset.not_subset.1 hi
      have hl := Finsupp.mem_support_iff.1 hl
      have hilImpl : i ≤ l := by simpa using hilImpl
      exact (spanInProof_19.monoMem hM hN B B' hH ((eventuallyGtAtTopMono l).smul (inv_ne_zero hl)) (valueEqZero_909 hilImpl _)
        (inv_mul_cancel₀ hl) (signIdentity d l hilImpl hl) γ).1
  · obtain ⟨l, hl⟩ := hφ.univLeAdd
    have hilImpl : i ≤ l := not_lt.1 fun h => hl (hi l h)
    exact (spanInProof_19.monoMem hM hN B B' hH hφ hi (d := (φ (e p l))⁻¹ • e p l) (by simp [hl])
      (signIdentity _ l hilImpl (by simp [memSpanPairEq, hl])) γ).2
end ClosedIsClosedSmulMemSpanPairData

end ArithmeticProofFramework.ResidueGeometry
