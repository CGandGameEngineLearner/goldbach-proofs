module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.SideRow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.NormLeSingle

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l : ℕ} {Λ Λ' : Type}

def submoduleInProof_381 (V : Val) (φ : @MatrixOverCondition V) (u : @NumberFieldFinrankCondition_4 V → submoduleInProof_6 l) : submoduleInProof_3 := ∏ p, @MatrixOverCondition.ev V φ fun r => u r p

def RelativeInequalityAtSubmodule (𝓜 : IntermediateFieldBaseSubmoduleSum l) (V : Val) : Prop := ∀ φ : @MatrixOverCondition V, 𝓜.RelativeInequalityAt (@NumberFieldFinrankCondition_4 V) (submoduleInProof_381 V φ)

lemma relativeInequalityAtGtElim {𝓜 : IntermediateFieldBaseSubmoduleSum l} {f : (Λ → submoduleInProof_6 l) → submoduleInProof_3} (h : 𝓜.RelativeInequalityAt Λ f) (r : Λ → Option Λ') (t : Λ → zMod l) :
    𝓜.RelativeInequalityAt Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨k, fun i => (arg i).bind r, fun i => sh i + (arg i).elim 0 t, fun a => (h _).trans ?_⟩
  congr 1
  funext i p
  dsimp only
  cases arg i with
  | none => rfl
  | some j => simp [add_assoc]

lemma relativeInequalityAtBase (𝓜 : IntermediateFieldBaseSubmoduleSum l) (k : 𝓜.intermediateFieldInProof_6) : 𝓜.RelativeInequalityAt (𝓜.NumberFieldFinrankCondition_4 k) (𝓜.base k) := ⟨k, some, fun _ => 0, fun a => by simp⟩

lemma submoduleInProof_353 (V : Val) (φ : @MatrixOverCondition V) : @submoduleBinaryPolynomial V _ l (2 ^ l) (submoduleInProof_381 V φ) := by
  refine ⟨Empty, zMod l, inferInstance, inferInstance, fun p r => .inl (r, p), fun _ => φ, by simp, by simp,
    fun x => ?_⟩
  simp [submoduleInProof_381]

lemma RelativeInequalityAtSubmodule.starIdentity {𝓜 : IntermediateFieldBaseSubmoduleSum l} {V : Val} (h : RelativeInequalityAtSubmodule 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.RelativeInequalityAt Λ fun a => adjoinEqTop (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  have := relativeInequalityAtGtElim (h (.inl fun w => if q (w 0) (w 1) then 1 else 0)) (Sum.elim ![i, j, none] fun _ => none) 0
  convert this using 2 with a
  simp only [submoduleInProof_381, MatrixOverCondition.ev, ← prodIdentity, Sum.elim_inl, Pi.zero_apply, add_zero]
  refine prod_congr rfl fun p _ => ?_
  by_cases e : q (i.elim 0 a p) (j.elim 0 a p) <;> simp [e]

def RelativeInequalityAtCondition_3 (𝓜 : IntermediateFieldBaseSubmoduleSum l) (D finsuppAntidiagIffDegree i : ℕ) (Λ : Type) (f : (Λ → submoduleInProof_6 l) → submoduleInProof_3) : Prop :=
  (f = 1 ∨ 𝓜.RelativeInequalityAt Λ f) ∧ (∀ a, CoeffSupportCondition 0 i (f a)) ∧ ∀ a, idealEqLog D (f a) ≤ 2 ^ finsuppAntidiagIffDegree

section
variable {𝓜 : IntermediateFieldBaseSubmoduleSum l} {D finsuppAntidiagIffDegree i : ℕ} {V : Val}
lemma RelativeInequalityAtCondition_3.supportEqAlgebraMap {f : (Λ → submoduleInProof_6 l) → submoduleInProof_3} (h : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ f) (r : Λ → Option Λ') :
    RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ' fun a => f fun j => (r j).elim 0 a := by
  refine ⟨h.1.imp (fun e => by rw [e]; rfl) fun h => ?_, fun a => h.2.1 _, fun a => h.2.2 _⟩
  simpa using relativeInequalityAtGtElim h r 0
lemma RelativeInequalityAtCondition_3.iccBound {f : (Λ → submoduleInProof_6 l) → submoduleInProof_3} (h : f = 1 ∨ 𝓜.RelativeInequalityAt Λ f) (hs : ∀ a, SignTypeExactsCondition (f a)) : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ f :=
  ⟨h, fun a => (hs a).epImpl, fun a => (hs a).filterLeB.trans (one_le_pow₀ one_le_two)⟩
lemma RelativeInequalityAtCondition_3.ackMembership : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ 1 := .iccBound (.inl rfl) fun _ => .ackMembership
lemma RelativeInequalityAtCondition_3.eq (h : RelativeInequalityAtSubmodule 𝓜 V) (j k : Λ) : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ fun a => adjoinEqTop (a j = a k) :=
  .iccBound (.inr (by simpa [funext_iff] using h.starIdentity Eq (some j) (some k))) fun _ => .adjoinEqTop _
lemma RelativeInequalityAtCondition_3.coeffEqSupport (h : RelativeInequalityAtSubmodule 𝓜 V) (c : submoduleInProof_3) (hc : c = 0 ∨ c = 1) : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .iccBound (.inr (by simpa using h.starIdentity (fun _ _ => False) none none)) fun _ => .aevalIff
  · exact .ackMembership
lemma RelativeInequalityAtCondition_3.mono {i'} {f : (Λ → submoduleInProof_6 l) → submoduleInProof_3} (e : i ≤ i') (h : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ f) : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma RelativeInequalityAtCondition_3.cardEqAlgebraMap (h : RelativeInequalityAtSubmodule 𝓜 V) (hV : V.SubringLamCondition D 0 i) (hm : 2 * 2 ^ l ≤ finsuppAntidiagIffDegree) (φ : @MatrixOverCondition V) (r : @NumberFieldFinrankCondition_4 V → Λ)
    (t : @NumberFieldFinrankCondition_4 V → zMod l) : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ fun a => submoduleInProof_381 V φ fun j p => a (r j) (p + t j) :=
  ⟨.inr (relativeInequalityAtGtElim (h φ) (fun j => some (r j)) t),
    fun a => submoduleInProof_14.epImpl (submoduleInProof_353 V φ) hV fun q => a (r q.1) (q.2 + t q.1),
    fun a => (submoduleInProof_14.filterLeB (submoduleInProof_353 V φ) hV fun q => a (r q.1) (q.2 + t q.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma cardLePow_51 : card (submoduleInProof_6 l) ≤ 2 ^ 2 ^ l := by simp
end

abbrev relativeInequalityAtMono {𝓜 : IntermediateFieldBaseSubmoduleSum l} {V : Val} (h : RelativeInequalityAtSubmodule 𝓜 V) (D finsuppAntidiagIffDegree : ℕ) : ZeroRelativeInequalityAtSubmodule_2 where
  W := submoduleInProof_6 l
  RelativeInequalityAt := RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree
  supportEqAlgebraMap := RelativeInequalityAtCondition_3.supportEqAlgebraMap
  eq := RelativeInequalityAtCondition_3.eq h
  coeffEqSupport := RelativeInequalityAtCondition_3.coeffEqSupport h
  mono := RelativeInequalityAtCondition_3.mono
  D := D
  finsuppAntidiagIffDegree := finsuppAntidiagIffDegree
  lw := 2 ^ l
  epImpl h := h.2.1
  idealEqLog h := h.2.2
  card := cardLePow_51

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev subgroupZModInl (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × addMonoidAlgebra × H
def subgroupZMod (H G : Type) [Fintype H] (β ld : ℕ) : subgroupZModInl H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (elimRow k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (elimCard_5 (card H) β ld k.2.1)
instance : ∀ k, Fintype (subgroupZMod H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def subgroupZModSubmodule_3 (A : IsCompactIsOpenCondition (submoduleInProof_6 l)) (B : H → LogHeightCondition (submoduleInProof_6 l) H G β ld) : ∀ k, (subgroupZMod H G β ld k → submoduleInProof_6 l) → submoduleInProof_3
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma cardBound_192 (k : subgroupZModInl H) : card (subgroupZMod H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with ⟨x, y, w⟩ | ⟨q, s, v⟩
  · show card (Bool × Fin 4 ⊕ Fin (elimRow x y)) ≤ _
    have : elimRow x y ≤ 8 := by revert x y; decide
    simp; omega
  · show card (Bool × Fin β ⊕ (Bool × G) × Fin (elimCard_5 (card H) β ld s)) ≤ _
    have : elimCard_5 (card H) β ld s ≤ ld + 1 + 2 * β * card H := by cases s <;> simp [elimCard_5]
    have := Nat.mul_le_mul_left (2 * card G) this
    simp; omega

def aevalEqZero (V : Val) {J : Type} [Fintype J] (A : J → IsCompactIsOpenCondition (submoduleInProof_6 l)) (B : J → H → LogHeightCondition (submoduleInProof_6 l) H G β ld) : IntermediateFieldBaseSubmoduleSum l where
  intermediateFieldInProof_6 := @MatrixOverCondition V ⊕ J × subgroupZModInl H
  NumberFieldFinrankCondition_4 := Sum.elim (fun _ => @NumberFieldFinrankCondition_4 V) fun k => subgroupZMod H G β ld k.2
  i2Impl := fun | .inl _ => inferInstanceAs (Fintype (@NumberFieldFinrankCondition_4 V)) | .inr k => inferInstanceAs (Fintype (subgroupZMod H G β ld k.2))
  base := fun | .inl φ => submoduleInProof_381 V φ | .inr k => subgroupZModSubmodule_3 (A k.1) (B k.1) k.2
end

theorem existsCardIntermediateField {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ)
    {vanishingIdealMvPolynomial V : Val} {D i₀ s m : ℕ} {p : AddMonoidAlgebraData} (hD : 0 < D) (hle : vanishingIdealMvPolynomial.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m → @RowSideCondition V D j p l s ∧ @SubmoduleCondition_16 V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : IntermediateFieldBaseSubmoduleSum l) (h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial), card 𝓜.intermediateFieldInProof_6 ≤ card (@MatrixOverCondition vanishingIdealMvPolynomial) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.NumberFieldFinrankCondition_4 k) ≤ vanishingIdealMvPolynomial.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @submoduleBinaryPolynomial V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m → submoduleZModIdentity (relativeInequalityAtMono h D' (2 * s)) p j ∧ RelativeInequalityAtEquivCondition (relativeInequalityAtMono h D' (2 * s)) p j fl β ld := by
  have hg' := fun j : Fin m => hg (i₀ + j) (Nat.le_add_right ..) (by omega)
  choose A a1 a2 using fun j => (hg' j).1
  choose B b1Impl b2Impl using fun j => (hg' j).2
  refine ⟨aevalEqZero vanishingIdealMvPolynomial A B, fun φ => relativeInequalityAtBase (aevalEqZero vanishingIdealMvPolynomial A B) (.inl φ), ?_, ?_, ?_, fun D' hD' j h1 h2 => ?_⟩
  · refine Fintype.card_sum.trans_le (Nat.add_le_add_left ?_ _)
    simp [addMonoidAlgebra, sq, mul_comm, mul_assoc]
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin vanishingIdealMvPolynomial.a) ≤ _
      simp; omega
    · exact (cardBound_192 k.2).trans (Nat.le_add_left ..)
  · rintro (φ | ⟨j, k | k⟩)
    exacts [@submoduleInProof_27 V _ _ _ _ (submoduleInProof_14.lift' hle (submoduleInProof_353 vanishingIdealMvPolynomial φ)) hs, (a2 j ..).1, (b2Impl j ..).1]
  · obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    have key : ∀ k : subgroupZModInl H, (∀ a, CoeffSupportCondition (i₀ + j) (i₀ + j + 1) (subgroupZModSubmodule_3 (A j) (B j) k a) ∧
        idealEqLog D (subgroupZModSubmodule_3 (A j) (B j) k a) ≤ 2 ^ (2 * s)) → RelativeInequalityAtCondition_3 (aevalEqZero vanishingIdealMvPolynomial A B) D' (2 * s) (i₀ + j + 1) _ (subgroupZModSubmodule_3 (A j) (B j) k) :=
      fun k h => ⟨.inr (relativeInequalityAtBase (aevalEqZero vanishingIdealMvPolynomial A B) (.inr (j, k))), fun a => (h a).1.mono zero_le le_rfl,
        fun a => (unfoldFinsuppLe hD hD' _).trans (h a).2⟩
    exact ⟨⟨A j, (a1 j).imp fun ψ h => ⟨fun x => (h.1 x).normLeSingle hD hD', h.2⟩,
        fun row st side => key (.inl (row, st, side)) (a2 j row st side).2⟩,
      fun q => ⟨B j q, fun x => (b1Impl j q x).normLeSingle hD hD', fun st v => key (.inr (q, st, v)) (b2Impl j q st v).2⟩⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
