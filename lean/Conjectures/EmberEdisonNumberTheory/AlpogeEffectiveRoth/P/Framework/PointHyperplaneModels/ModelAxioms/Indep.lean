module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.FpSpace

@[expose] public section

open Filter
namespace ArithmeticProofFramework.ResidueGeometry.PairSmulSmulIffPairAddSmulAddSmulTheory

section Plane
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V} {B : V → V → X}
  (symm : ∀ u v, B u v = B v u) (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (mvPolynomialDvdAeval : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale mvPolynomialDvdAeval

theorem addIdentity_430 {u v : V} (hu : u ∈ P) (hvImpl : v ∈ P) (h : LinearIndependent k ![u, v]) {a : k} (ha : a ≠ 0)
    (b : k) : B (a • u + b • v) v = B u v := by
  obtain rfl | hb := eq_or_ne b 0
  · rw [zero_smul, add_zero, scale a u v ha]
  have h' : LinearIndependent k ![a • u, b • v] := (LinearIndependent.pair_smul_smul_iff ha.isUnit hb.isUnit).2 h
  have := mvPolynomialDvdAeval _ (P.smul_mem a hu) _ (P.smul_mem b hvImpl) h'
  rwa [symm _ (b • v), scale b v _ hb, symm _ (b • v), scale b v _ hb, symm v, symm v, scale a u v ha] at this

theorem addIdentity_432 {u v : V} (hu : u ∈ P) (hvImpl : v ∈ P) (h : LinearIndependent k ![u, v]) {a b c d : k}
    (ha : a ≠ 0) (det : a * d ≠ b * c) : B (a • u + b • v) (c • u + d • v) = B u v := by
  have h' : LinearIndependent k ![v, a • u + b • v] := by
    have := LinearIndependent.pair_add_smul_add_smul_iff (a := 0) (b := 1) (c := a) (d := b) |>.2
      ⟨h, by simpa using ha.symm⟩
    simpa using this
  have e : c • u + d • v = ((a * d - b * c) / a) • v + (c / a) • (a • u + b • v) := by
    match_scalars <;> (field_simp; try ring)
  rw [← addIdentity_430 symm scale mvPolynomialDvdAeval hu hvImpl h ha b, symm _ v, symm, e]
  exact addIdentity_430 symm scale mvPolynomialDvdAeval hvImpl (P.add_mem (P.smul_mem a hu) (P.smul_mem b hvImpl)) h'
    (div_ne_zero (sub_ne_zero.2 det) ha) _

theorem spanIdentity_32 {u v u' v' : V} (hu : u ∈ P) (hvImpl : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert u' _)))
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨a', b', e₁⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert u _)))
  obtain ⟨c', d', e₂⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨h₁, h₂⟩ := h.eq_of_pair (s := a' * a + b' * c) (t := a' * b + b' * d) (s' := 1) (t' := 0)
    (by rw [one_smul, zero_smul, add_zero]; refine Eq.trans ?_ e₁; module)
  obtain ⟨h₃, h₄⟩ := h.eq_of_pair (s := c' * a + d' * c) (t := c' * b + d' * d) (s' := 0) (t' := 1)
    (by rw [one_smul, zero_smul, zero_add]; refine Eq.trans ?_ e₂; module)
  have det : a * d ≠ b * c := fun e => one_ne_zero (α := k) (by
    linear_combination (a' * d' - b' * c') * e - (c' * b + d' * d) * h₁ - h₄ + (c' * a + d' * c) * h₂)
  obtain rfl | ha := eq_or_ne a 0
  · have hb : b ≠ 0 := fun e => det (by simp [e])
    rw [add_comm _ (b • v), add_comm _ (d • v), symm u v,
      addIdentity_432 symm scale mvPolynomialDvdAeval hvImpl hu (LinearIndependent.pair_symm_iff.1 h) hb det.symm]
  · rw [addIdentity_432 symm scale mvPolynomialDvdAeval hu hvImpl h ha det]
end Plane

variable {p : ℕ} [Fact p.Prime] {u v : FpSpace p} {φ ψ : FpDual p}

structure frameInProof (u v : FpSpace p) (φ ψ : FpDual p) : Prop where
  hIntegrableOnGtRel_2 : IsNonzeroFinitelySupported p φ
  hIntegrableOnGtRel : IsNonzeroFinitelySupported p ψ
  hValueNeZero_3 : φ u ≠ 0
  hValueNeZero_6 : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0

theorem frameInProof.symm (h : frameInProof u v φ ψ) : frameInProof v u ψ φ := ⟨h.hIntegrableOnGtRel, h.hIntegrableOnGtRel_2, h.hValueNeZero_6, h.hValueNeZero_3, h.eq₂, h.eq₁⟩

theorem frameInProof_53 {i j : ℕ} (h : i ≠ j) : frameInProof (e p i) (e p j) (coordFunctional p i) (coordFunctional p j) :=
  ⟨eventuallyGtAtTopMono i, eventuallyGtAtTopMono j, by simp, by simp, by simp [h], by simp [h.symm]⟩

theorem frameInProof_56 {s t : OnePoint (ZMod p)} (h : s ≠ t) : frameInProof (pointVector s) (pointVector t) (pointCovector t) (pointCovector s) :=
  ⟨linearMapZeroApply t, linearMapZeroApply s, mt iffSubgroupZModAtTop.1 h.symm, mt iffSubgroupZModAtTop.1 h, iffSubgroupZModAtTop.2 rfl,
    iffSubgroupZModAtTop.2 rfl⟩

theorem submoduleIdentity_98 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> refine Submodule.mem_span_pair.2 ?_
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]

theorem submoduleIdentity_67 (c : ZMod p) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {pointVector c, pointVector OnePoint.infty} :=
  submoduleIdentity_98 _ _ c

theorem submoduleIdentity_60 (c : ZMod p) :
    Submodule.span (ZMod p) {coordFunctional p 0, coordFunctional p 1} = Submodule.span (ZMod p) {pointCovector OnePoint.infty, pointCovector c} := by
  have e : pointCovector c = -(coordFunctional p 1 + -c • coordFunctional p 0) := by
    change c • coordFunctional p 0 - coordFunctional p 1 = _
    module
  rw [Set.pair_comm, submoduleIdentity_98 _ _ (-c), Set.pair_comm, e, Submodule.span_insert, Submodule.span_insert,
    ← Set.neg_singleton, Submodule.span_neg]
  rfl

theorem frameInProof.existsDerivationIdentityForallFinTwo (h : frameInProof u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : eventuallyFixingGL p, g.1 (e p 0) = u ∧
    g.1 (e p 1) = v ∧ toLinearMapOnePoint g (coordFunctional p 0) = φ ∧ toLinearMapOnePoint g (coordFunctional p 1) = ψ := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨h.hIntegrableOnGtRel_2, h.hIntegrableOnGtRel⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h.eq₁, h.eq₂])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 0).2, (hg 1).2⟩

theorem frameIdentity_3 (h : LinearIndependent (ZMod p) ![u, v]) : ∃ φ ψ, frameInProof u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, fin, dual⟩ := ringHomEqLamSubmodule _ h
  have h₁ : φ 0 u = 1 := dual 0 0
  have h₂ : φ 1 v = 1 := dual 1 1
  exact ⟨φ 0, φ 1, ⟨fin 0, fin 1, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem frameIdentity (hφ : IsNonzeroFinitelySupported p φ) (hψ : IsNonzeroFinitelySupported p ψ) (h : LinearIndependent (ZMod p) ![φ, ψ]) :
    ∃ u v, frameInProof u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨v, dual⟩ := existsSubgroupZModOnePoint _ h
  have h₁ : φ (v 0) = 1 := dual 0 0
  have h₂ : ψ (v 1) = 1 := dual 1 1
  exact ⟨v 0, v 1, ⟨hφ, hψ, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem linearIndependentInProof_19 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have hs : s = 0 := by simpa [h, hx] using congrArg l e
  exact ⟨hs, by simpa [hs, hy] using e⟩

theorem frameInProof.pEqZero (h : frameInProof u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  linearIndependentInProof_19 φ h.hValueNeZero_3 (fun e => h.hValueNeZero_6 (by simp [e])) h.eq₁

theorem frameInProof.indep' (h : frameInProof u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  linearIndependentInProof_19 (LinearMap.applyₗ u) h.hValueNeZero_3 h.hIntegrableOnGtRel.1 h.eq₂

theorem existsFrame_3 (hφ : IsNonzeroFinitelySupported p φ) (hu : φ u ≠ 0) (hvImpl : v ≠ 0) (h : φ v = 0) : ∃ ψ, frameInProof u v φ ψ := by
  obtain ⟨_, ψ, fr, -⟩ := frameIdentity_3 (linearIndependentInProof_19 φ hu hvImpl h)
  exact ⟨ψ, hφ, fr.hIntegrableOnGtRel, hu, fr.hValueNeZero_6, h, fr.eq₂⟩

theorem existsFrame_5 (hφ : IsNonzeroFinitelySupported p φ) (hu : φ u ≠ 0) (hψ : IsNonzeroFinitelySupported p ψ) (h : ψ u = 0) :
    ∃ v, frameInProof u v φ ψ := by
  obtain ⟨_, v, fr, -⟩ := frameIdentity hφ hψ (linearIndependentInProof_19 (LinearMap.applyₗ u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, fr.hValueNeZero_6, fr.eq₁, h⟩

theorem existsFrame_4 (hφ : IsNonzeroFinitelySupported p φ) (hu : φ u ≠ 0) : ∃ v ψ, frameInProof u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, existsFrame_3 hφ hu (valueNeZero_3 n) hn⟩

theorem valueNeZero_163 (hφ : IsNonzeroFinitelySupported p φ) : ∃ u, φ u ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem existsFrame_7 (hu : u ≠ 0) : ∃ v φ ψ, frameInProof u v φ ψ := by
  obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := existsFrame_4 (u := u) (eventuallyGtAtTopMono n) hn
  exact ⟨v, _, ψ, h⟩

theorem existsFrame_8 (hφ : IsNonzeroFinitelySupported p φ) : ∃ u v ψ, frameInProof u v φ ψ :=
  (valueNeZero_163 hφ).imp fun _ hu => existsFrame_4 hφ hu

theorem existsFrame_6 (hφ : IsNonzeroFinitelySupported p φ) (hvImpl : v ≠ 0) (h : φ v = 0) : ∃ u ψ, frameInProof u v φ ψ :=
  (valueNeZero_163 hφ).imp fun _ hu => existsFrame_3 hφ hu hvImpl h

def submoduleZMod_84 (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (FpDual p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]

theorem atTopIdentity {χ : FpDual p} (hχ : χ = 0 ∨ IsNonzeroFinitelySupported p χ) (hψ : IsNonzeroFinitelySupported p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', IsNonzeroFinitelySupported p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  have h₁ : ∀ᶠ n in atTop, χ (e p n) = 0 := hχ.elim (fun e => e ▸ .of_forall fun _ => rfl) And.right
  have h₂ : ∀ᶠ n in atTop, v n = 0 := by
    simpa only [Nat.cofinite_eq_atTop, Finsupp.mem_support_iff, not_not, Finset.mem_coe] using
      v.support.finite_toSet.eventually_cofinite_notMem
  refine eventually_atTop.1 ?_
  filter_upwards [h₁, h₂, hψ.2] with n hn hvImpl hNormIdentity_22
  have ne : (ψ + coordFunctional p n) v ≠ 0 := by rwa [LinearMap.add_apply, coordFunctional, Finsupp.lapply_apply, hvImpl, add_zero]
  exact ⟨hn, ψ + coordFunctional p n, ⟨fun e => ne (by simp [e]), (submoduleZMod_84 p).add_mem hψ.2 (eventuallyGtAtTopMono n).2⟩, ne,
    by simp [hNormIdentity_22]⟩

end ArithmeticProofFramework.ResidueGeometry.PairSmulSmulIffPairAddSmulAddSmulTheory
