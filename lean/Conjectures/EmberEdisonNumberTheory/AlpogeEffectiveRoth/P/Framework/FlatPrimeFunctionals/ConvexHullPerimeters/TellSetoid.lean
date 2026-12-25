module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.IntegralIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (Vleft)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ) (y : P → EuclideanPlane)
  {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem quotientIdentity_3 {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out (s := s) x))

open Classical in
private theorem quotientIdentity_2 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    rationalInProof S q (fun _ a => Quotient.mk σ a.out) (elimPos w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x) then w x else 0 := by
  simp only [rationalInProof, elimPos]
  rw [← sum_const_zero (s := (univ : Finset Ω)), ← sum_ite_irrel]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const_zero, ← ite_and]
  obtain ⟨o, ho⟩ := hS
  refine hqEq ⟨fun hz p => ⟨hz.2 p, ?_⟩, fun hz => ⟨fun u hu => ?_, fun p => (hz p).1⟩⟩
  · rw [(hz u).1, (hz q).2 rfl, quotientIdentity_3 (h u hu)]
  · rintro rfl
    rw [← hz.1 o ho, hz.2 o, quotientIdentity_3 (h o ho)]

omit [Fintype P] in
theorem integralIdentityIdentity_15 {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = integralIdentity y S := by
  have := hS.coe_sort
  rw [G.vleftIdentity, vleftEqIntegralIdentity]

private theorem integralIdentityBound_4 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    polynomialElimPos G w y (setoidInProof_8 κ {q} σ) ≤ polynomialElimPos G w y κ + (integralIdentity y (insert q S) - integralIdentity y S) * submoduleCard_2 σ := by
  classical
  have tell := G.polynomialBound (elimPos w fun p => Quotient.mk (κ p)) y S hS (fun _ a => Quotient.mk σ a.out)
    (fun z hz u hu v hvImpl => by
      obtain ⟨x, hx⟩ := existsExistsNeZeroOfSumNeZeroIteEq hz
      rw [hx u, hx v, quotientIdentity_3 (h u hu), quotientIdentity_3 (h v hvImpl)]) q
  rw [integralIdentityIdentity_15 G y hS, integralIdentityIdentity_15 G y (insert_nonempty q S), ← Nat.card_eq_fintype_card] at tell
  refine le_trans (G.finrankBound (IsRationalTensorRestriction.sub' (fun p (a : Quotient (setoidInProof_8 κ {q} σ p)) =>
    (Quotient.mk (κ p) a.out, Quotient.mk σ a.out)) fun z => Eq.symm ?_) y) tell
  refine (quotientIdentity_2 w hS h q _).trans (sum_congr rfl fun x _ => hqEq (forall_congr' fun p => ?_))
  have hz : z p = Quotient.mk _ x ↔ setoidInProof_8 κ {q} σ p (z p).out x := Quotient.eq_mk_iff_out
  dsimp only
  rw [hz, Quotient.eq, Quotient.eq]
  generalize (z p).out = x'
  by_cases hp : p = q
  · rw [setoidIdentity_8 κ σ (mem_singleton.2 hp)]
    exact and_congr_right fun _ => imp_iff_right hp
  · rw [setoidIdentity_3 κ σ (notMem_singleton.2 hp)]
    simp [hp]

theorem integralIdentityBound_2 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    polynomialElimPos G w y (setoidInProof_8 κ N σ) ≤ polynomialElimPos G w y κ + (integralIdentity y (N ∪ S) - integralIdentity y S) * submoduleCard_2 σ := by
  induction N using Finset.induction_on with
  | empty => simp [setoidIdentity_12]
  | insert q N _ ih =>
    have step := integralIdentityBound_4 G w y (κ := setoidInProof_8 κ N σ) (σ := σ) (hS.mono (subset_union_right (s₁ := N)))
      (fun u hu => (mem_union.1 hu).elim (fun hN => by simp [setoidInProof_8, hN]) fun hu => (setoidBound_3 ..).trans (h u hu)) q
    rw [setoidIdentity_15, insert_union]
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def TellCondition (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def TellCondition_2 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem setoidInProof_11 : TellCondition Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] in
theorem TellCondition.degreeOfLeN {s s' : Setoid Ω} (h : TellCondition Γ s) (h' : TellCondition Γ s') : TellCondition Γ (s ⊓ s') :=
  fun g x x' hx => ⟨h g x x' hx.1, h' g x x' hx.2⟩

omit [Fintype Ω] [Fintype P] in
theorem TellCondition.setoidInProof_8 (h : ∀ p, TellCondition Γ (κ p)) (hσ : TellCondition Γ σ) (N : Finset P) (p : P) : TellCondition Γ (setoidInProof_8 κ N σ p) := by
  unfold SetoidSubsetConvexHullTheory.setoidInProof_8
  split_ifs
  exacts [(h p).degreeOfLeN hσ, h p]

omit [Fintype Ω] in
theorem TellCondition_2.mono {s s' : Setoid Ω} (h : TellCondition_2 Γ s) (hs : s ≤ s') : TellCondition_2 Γ s' :=
  fun x x' => (h x x').imp fun _ hg => hs hg

@[reducible] def TellCondition.mulActionQuotient {s : Setoid Ω} (h : TellCondition Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def TellCondition.cardLeFactorial {s : Setoid Ω} (h : TellCondition Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.mulActionQuotient
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem TellCondition.quotientIdentity {s : Setoid Ω} (h : TellCondition Γ s) (g : Γ) (x : Ω) :
    h.cardLeFactorial g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem integralIdentityLeSetoid_2 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, TellCondition Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : TellCondition Γ σ) (hσ' : TellCondition_2 Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (q : P) :
    polynomialElimPos G w y κ + (integralIdentity y (insert q S) - integralIdentity y S) * submoduleCard_2 σ ≤ polynomialElimPos G w y (setoidInProof_8 κ {q} σ) := by
  classical
  let := hσ.mulActionQuotient
  have : MulAction.IsPretransitive Γ (Quotient σ) := ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
    (hσ' x x').imp fun _ hg => Quotient.sound hg⟩
  have key := polynomialBound_4 G (I := Quotient σ) (fun p => (hκ p).cardLeFactorial) (elimPos w fun p => Quotient.mk (κ p))
    (elimPosNeZero h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g z => ?_) S (fun p hp z a => ?_)
    hu (fun _ a => Quotient.mk σ a.out) (fun g a => ?_) y q
  · rw [vleftEqIntegralIdentity, vleftEqIntegralIdentity, ← Nat.card_eq_fintype_card] at key
    refine key.trans (G.finrankBound (elimPos_6 w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
      z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' hx hz => ?_) fun z => ?_) y)
    · have hx' := Quotient.exact hx
      refine ⟨hz.1.trans (Quotient.sound (setoidBound_3 κ {q} σ p hx')), fun hp => (hz.2 hp).trans (Quotient.sound ?_)⟩
      have hle : setoidInProof_8 κ {q} σ p ≤ σ := by simp [setoidInProof_8, hp]
      exact hle hx'
    · rw [quotientIdentity_2 w (singleton_nonempty u) (by simpa using h)]
      exact sum_congr rfl fun x _ => hqEq Iff.rfl
  · rw [elimPos, elimPos, ← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x _ => ?_
    rw [MulAction.toPerm_apply, hw]
    exact hqEq (forall_congr' fun p => by rw [← (hκ p).quotientIdentity, Equiv.apply_eq_iff_eq])
  · congr 1
    refine Function.update_eq_self_iff.2 (Quotient.inductionOn₂ a (z p) fun x x' => Quotient.sound ?_)
    rw [hS p hp]
    trivial
  · induction a using Quotient.inductionOn
    rw [(hκ u).quotientIdentity, quotientIdentity_3 h, quotientIdentity_3 h]
    rfl

theorem integralIdentityLeSetoid (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, TellCondition Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : TellCondition Γ σ) (hσ' : TellCondition_2 Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (N : Finset P) :
    polynomialElimPos G w y κ + (integralIdentity y (N ∪ S) - integralIdentity y S) * submoduleCard_2 σ ≤ polynomialElimPos G w y (setoidInProof_8 κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [setoidIdentity_12]
  | insert q N _ ih =>
    have step := integralIdentityLeSetoid_2 G y (κ := setoidInProof_8 κ N σ) hw h0 (TellCondition.setoidInProof_8 hκ hσ N)
      (fun x x' hx => hsep x x' fun p => setoidBound_3 κ N σ p (hx p)) hσ hσ' (S := N ∪ S)
      (fun p hp => by rw [mem_union, not_or] at hp; simp [setoidInProof_8, hp.1, hS p hp.2])
      (mem_union_right _ hu) ((setoidBound_3 ..).trans h) q
    rw [setoidIdentity_15, insert_union]
    linarith

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
