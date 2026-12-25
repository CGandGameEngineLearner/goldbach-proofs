module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.FilterLab

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory
open ResidueGeometry

section IsUniformLocal
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem submoduleIndep {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (e : Γ ≃ Δ) : IsUniformLocal fun ω => e (E ω) := h.comp (uniqueApplySymmApply e)
theorem singleSumEqSingleGt {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) : IsUniformLocal fun ω (_ : Unit) => E ω :=
  submoduleIndep h (Equiv.funUnique Unit Γ).symm
theorem coordGt_2 {E : Fin 2 → MixedSampleSpace → Γ} : (IsUniformLocal fun ω α => E α ω) ↔ IsUniformLocal (pairVariables (E 0) (E 1)) := by
  refine ⟨fun h => submoduleIndep h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert submoduleIndep h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
theorem addGt_2 [AddCommGroup Γ] {A B : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables A B)) : IsUniformLocal (pairVariables (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := indepIff.1 h
  obtain ⟨h₁, h₂⟩ := hi.mvPolynomialDvdAeval hA fun b => Equiv.addRight b
  exact indepIff.2 ⟨h₁, hB, h₂⟩
theorem cardBound_28 {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (A : Finset Γ) :
    eventProbability (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, productUniformMeasure.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [eventProbability, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
theorem logBound_28 [AddCommGroup Γ] {Z : MixedSampleSpace → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨E, hE, hi⟩ := isRatLeSqrt Γ h
  have hS : IsUniformLocal fun ω => E ω + Z ω := (hi.mvPolynomialDvdAeval hE fun z => Equiv.addRight z).1
  have h₁ : H (pairVariables E Z) ≤ H (pairVariables E fun ω => E ω + Z ω) := logIdentityCardBoundLe (hE.1.evalEqZero hS.1) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_left_cancel (e₂.trans (congrArg (· + Z ω') e₁.symm)))
  have h₂ := addBound_24 hE.1 hS.1
  rw [hi.H, hE.H] at h₁
  rw [hE.H, hS.H] at h₂
  linarith
end IsUniformLocal

theorem valueNonneg_6 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := measureReal_nonneg
theorem measureRealMonoSubmoduleLe {A A' : MixedSampleSpace → Prop} (h : ∀ ω, A ω → A' ω) : eventProbability A ≤ eventProbability A' := measureReal_mono h

theorem subLeLog_3 {S : MixedSampleSpace → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have hLocIdentity_63 : Loc fun ω => S ω % q := h.comp (· % q)
  have locGt : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (pairVariables (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) :=
    logIdentityCardBoundLe (hLocIdentity_63.evalEqZero locGt) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := addBound_24 hLocIdentity_63 locGt
  have h₃ := logBound_28 locGt
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith

theorem powLeBinEntropy {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))

theorem sigmaLtQ {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MixedSampleSpace) : sigmaInProof q l ω < q :=
  (ω (coordIndex q l)).2.trans_eq (Nat.sub_add_cancel hq)
def zMod_115 (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def wfDvdMonoidComap {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MixedSampleSpace) : Fin q := ⟨sigmaInProof q l ω, sigmaLtQ hq l ω⟩
theorem neZeroInj {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : IsUniformLocal (pairVariables (wfDvdMonoidComap hq l₁) (wfDvdMonoidComap hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, zMod_115 q (coordVar q l ω) = wfDvdMonoidComap hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (sigmaLtQ hq l ω))
  have := submoduleIndep (coordGt_2.1 (coordGt hq ⟨_, inj⟩)) ((zMod_115 q).prodCongr (zMod_115 q))
  simpa [he] using this

def zModInr {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem pderivEqAeval {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : MixedSampleSpace → Γ} {X : MixedSampleSpace → Fin q}
    {Z : MixedSampleSpace → Δ} (hu : IsUniformLocal (pairVariables X Z)) (hi : Indep E (pairVariables X Z)) :
    ∃ Y : MixedSampleSpace → Fin M, IsUniformLocal (pairVariables Y Z) ∧ Indep E (pairVariables Y Z) ∧ eventProbability (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, hIndepEqAlgebraicIndependent⟩ := isRatLeSqrt (Fin M) (hi.1.evalEqZero hu.1)
  have h₁ : IsUniformLocal (pairVariables U (pairVariables X Z)) :=
    indepIff.2 ⟨hU, hu, hIndepEqAlgebraicIndependent.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (zModInr h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (zModInr h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (indepIff (E' := fun ω => (zModInr h (X ω, U ω)).2).1 (submoduleIndep h₁ e)).1
  · refine (hIndepEqAlgebraicIndependent.elimInProof hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [pairVariables, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (indepIff.1 hu).1
    refine (measureRealMonoSubmoduleLe fun ω hω => ?_).trans ((cardBound_28 hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [zModInr, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn

theorem flatLeCard {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q) {E : MixedSampleSpace → Γ}
    (hi : Indep E (pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂))) : ∃ Y : MixedSampleSpace → ℕ, (∀ ω, Y ω < q) ∧ IsUniformLocal (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (pairVariables (fun ω => Y ω / N) (sigmaInProof q l₂)) ∧ Indep E (pairVariables Y (sigmaInProof q l₂)) ∧
      eventProbability (fun ω => sigmaInProof q l₁ ω ≠ Y ω) ≤ N / q := by
  have inlInr := NeZero.pos N
  obtain ⟨Y, hu, hY, isOpenMemTarget⟩ := pderivEqAeval (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN inlInr) inlInr)
    (Nat.div_mul_le_self q N) (neZeroInj hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [pairVariables, Prod.mk.injEq, wfDvdMonoidComap, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q :=
    ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((zMod_115 N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (zMod_115 N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (indepIff (E := fun ω => (zMod_115 N).symm (Y ω).modNat)
    (E' := pairVariables (fun ω => (Y ω).divNat) (wfDvdMonoidComap hq l₂))).1 (submoduleIndep hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, isOpenMemTarget.trans ?_⟩
  · simpa only [pairVariables, Prod.mk.injEq, wfDvdMonoidComap, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [pairVariables, Prod.mk.injEq, wfDvdMonoidComap, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) inlInr
    omega

end ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory
