module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ArithmeticAction
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.Isomorphic

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin (a + 1)) (cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F)
variable {X Λ C T matrixSubmodule_2 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype matrixSubmodule_2] {J M : ℕ} (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → submoduleInProof_6 l) → submoduleInProof_3)

abbrev MatrixSubmoduleArithmeticAction (matrixSubmodule_2 : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := matrixSubmodule_2 × Fin (2 ^ (M - j))
def arithmeticActionMatrixSubmodule (v : X) : Bool → C ⊕ Λ → Prop := arithmeticActionImpl (st v) (op v)
def equivFinMatrixSubmodule (j : matrixSubmodule_2) (p : lstCardFactorial_2 J M) : Option X := equivFinInProof_2 γ (arithmeticActionMatrixSubmodule st op) (MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M) ⟨p.1, j, p.2⟩
def bindCanonicalHeights (j : matrixSubmodule_2) (s : lstCardFactorial J M) : Option T :=
  (equivFinMatrixSubmodule γ st op j s.1).bind fun v => (canonicalHeights_9 (arithmeticActionMatrixSubmodule st op v true) s.2).bind (integrableOnGtNorm (st v))
def elimCanonicalHeights (cl : Option Λ ↪ (Fin J → F)) (j : matrixSubmodule_2) (y : Lst J M γ cardFactorial l (a + 1)) : F :=
  (equivFinMatrixSubmodule γ st op j y.1).elim 0 fun v => (canonicalHeights_9 (arithmeticActionMatrixSubmodule st op v y.2.1) y.2.2.1).elim 0 (cardFactorial_9 e cd (st v) (op v) cl) y.2.2.2
def MatrixSubmoduleCondition_13 (matrixSubmodule_2 : Type) [Fintype matrixSubmodule_2] (J M : ℕ) : Prop := ∀ v, ∃! p : matrixSubmodule_2 × lstCardFactorial_2 J M, equivFinMatrixSubmodule γ st op p.1 p.2 = some v

variable {γ st op}

lemma cardIdentity_60 (h : J ≤ M) (j : Fin (J + 1)) : card (MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M j) * 2 ^ j.1 = card matrixSubmodule_2 * 2 ^ M := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

lemma matrixSubmodule_7 (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + distBound_5 (arithmeticActionMatrixSubmodule st op v true)) + distBound_5 (arithmeticActionMatrixSubmodule st op v false)) ≤ card matrixSubmodule_2 * (2 ^ M * γ)) :
    MatrixSubmoduleCondition_13 γ st op matrixSubmodule_2 J M := fun v => by
  obtain ⟨⟨c, j, p⟩, hp, hu⟩ := equivFinIdentity_2 (Pl := MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M) hγ h1
    (fun j => by rwa [← mul_assoc, cardIdentity_60 hM, mul_assoc]) v
  exact ⟨(j, ⟨c, p⟩), hp, fun ⟨j', c', p'⟩ h => by cases hu ⟨c', j', p'⟩ h; rfl⟩

lemma distBoundLeCond_2 {j : matrixSubmodule_2} {p : lstCardFactorial_2 J M} {v : X} (h : equivFinMatrixSubmodule γ st op j p = some v) (b : Bool) :
    distBound_5 (arithmeticActionMatrixSubmodule st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ := distBoundLeCond h b

lemma canonicalHeightsIff_3 {j : matrixSubmodule_2} {s : lstCardFactorial J M} {t : T} : bindCanonicalHeights γ st op j s = some t ↔ ∃ v i, equivFinMatrixSubmodule γ st op j s.1 = some v ∧
    canonicalHeights_9 (arithmeticActionMatrixSubmodule st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [bindCanonicalHeights, Option.bind_eq_some_iff, integrableOnGtNorm, Option.join_eq_some_iff]

lemma sIdentity_51 (h : MatrixSubmoduleCondition_13 γ st op matrixSubmodule_2 J M) {s s' : matrixSubmodule_2 × lstCardFactorial J M} {v : X} {i : C ⊕ Λ}
    (c : equivFinMatrixSubmodule γ st op s.1 s.2.1 = some v) (d : canonicalHeights_9 (arithmeticActionMatrixSubmodule st op v true) s.2.2 = some i)
    (c' : equivFinMatrixSubmodule γ st op s'.1 s'.2.1 = some v) (d' : canonicalHeights_9 (arithmeticActionMatrixSubmodule st op v true) s'.2.2 = some i) : s = s' := by
  obtain ⟨j, p, s⟩ := s
  obtain ⟨j', p', s'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  rw [show s = s' from Fin.ext (iIdentity d d')]

lemma matrixSubmoduleIff_2 (h : MatrixSubmoduleCondition_13 γ st op matrixSubmodule_2 J M) (t : T) :
    (∃ (j : matrixSubmodule_2) (s : lstCardFactorial J M), bindCanonicalHeights γ st op j s = some t) ↔ ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨j, s, h⟩ => let ⟨v, i, h⟩ := canonicalHeightsIff_3.1 h; ⟨v, i, h.2.2⟩, fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨s, hs⟩ := (canonicalHeightsIff_2 (distBoundLeCond_2 hp true) (.inr i)).1 (by simp [arithmeticActionMatrixSubmodule, arithmeticActionImpl, integrableOnGtNorm, hi])
  exact ⟨j, ⟨p, s⟩, canonicalHeightsIff_3.2 ⟨v, i, hp, hs, hi⟩⟩

lemma matrixSubmoduleIff (h : MatrixSubmoduleCondition_13 γ st op matrixSubmodule_2 J M) (t : T) :
    (∀ (j : matrixSubmodule_2) (s : lstCardFactorial J M), bindCanonicalHeights γ st op j s ≠ some t) ↔ ∀ v i, st v i ≠ some (some t) := by
  simp only [ne_eq, ← not_exists, matrixSubmoduleIff_2 h]

lemma existsMatrixSubmodule (h : MatrixSubmoduleCondition_13 γ st op matrixSubmodule_2 J M) {t : T} (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : matrixSubmodule_2 × lstCardFactorial J M, bindCanonicalHeights γ st op s.1 s.2 = some t := by
  obtain ⟨p, hp, hu⟩ := ht
  obtain ⟨j, s, hs⟩ := (matrixSubmoduleIff_2 h t).2 ⟨_, _, hp⟩
  refine ⟨(j, s), hs, fun s' hs' => ?_⟩
  obtain ⟨v, i, c1, c2, c3Impl⟩ := canonicalHeightsIff_3.1 hs
  obtain ⟨v', i', d1, d2, d3⟩ := canonicalHeightsIff_3.1 hs'
  cases (hu (v, i) c3Impl).trans (hu (v', i') d3).symm
  exact sIdentity_51 h d1 d2 c1 c2

lemma matrixSubmoduleBound (h : MatrixSubmoduleCondition_13 γ st op matrixSubmodule_2 J M) {A : Type} (S : A → T) :
    #{s : matrixSubmodule_2 × lstCardFactorial J M | ∃ t, bindCanonicalHeights γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton' (fun (p : X × Λ) (s : matrixSubmodule_2 × lstCardFactorial J M) => equivFinMatrixSubmodule γ st op s.1 s.2.1 = some p.1 ∧
    canonicalHeights_9 (arithmeticActionMatrixSubmodule st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_) fun p _ s hs s' hs' => ?_
  · obtain ⟨t, ht⟩ := (mem_filter.1 hs).2
    obtain ⟨v, i, c1, c2, c3Impl⟩ := canonicalHeightsIff_3.1 ht
    exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, t, c3Impl⟩, c1, c2⟩
  · exact sIdentity_51 h hs.2.1 hs.2.2 hs'.2.1 hs'.2.2

lemma ofNatEqS (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
  Nat.mod_eq_of_lt (s.2.trans (Nat.lt_succ_of_le (Nat.mul_le_mul (subInProof_7 (by omega)) (by cases b <;> simp [hγ]))))

def submoduleInProof_240 (st : X → Λ → Option (Option T)) (op : X → C → (Λ → submoduleInProof_6 l) → submoduleInProof_3) (x : T → submoduleInProof_6 l) (v : X) : submoduleInProof_3 :=
  ∑ w : Λ → submoduleInProof_6 l, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i) (w i)) * ∏ c, op v c w

lemma elimIdentity_68 {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (hopImpl : ∀ v c, op v c = 1 ∨ 𝓜.RelativeInequalityAt Λ (op v c)) (x : T → submoduleInProof_6 l) (j : matrixSubmodule_2) :
    submoduleInProof_138 e cd J M γ (Sum.elim (elimCanonicalHeights e cd γ st op cl j) fun p => (bindCanonicalHeights γ st op j p.1).elim 0 x p.2) =
      ∏ p : lstCardFactorial_2 J M, (equivFinMatrixSubmodule γ st op j p).elim 1 (submoduleInProof_240 st op x) := by
  simp only [submoduleInProof_138, Sum.elim_inl, Sum.elim_inr, elimCanonicalHeights, bindCanonicalHeights, ofNatEqS hγ _ true, ofNatEqS hγ _ false]
  refine prod_congr rfl fun p _ => ?_
  rcases hp : equivFinMatrixSubmodule γ st op j p with _ | v
  · refine (subringEqIsSaturated e cd (C := C) (fun _ => none) (fun _ => 1) (fun _ => none) (fun _ => none) hl hc h0
      (fun _ => .inl rfl) (by rintro (_ | _) <;> simp [arithmeticActionImpl]) (by rintro (_ | _) <;> simp [arithmeticActionImpl, integrableOnGtNorm]) (by simp)
      x).trans ?_
    simpa [IsSaturatedImpl, funext_iff] using sumIdentity_4 (K := submoduleInProof_3) (0 : Λ → submoduleInProof_6 l) fun _ => 1
  · simp only [Option.elim_some, Option.bind_some]
    exact subringEqIsSaturated e cd (st v) (op v) (fun s : Fin (2 ^ p.1.1 * γ) => canonicalHeights_9 (arithmeticActionMatrixSubmodule st op v false) s)
      (fun s : Fin (2 ^ p.1.1 * 1) => canonicalHeights_9 (arithmeticActionMatrixSubmodule st op v true) s) hl hc h0 (hopImpl v) (canonicalHeightsIff_2 (distBoundLeCond_2 hp false))
      (canonicalHeightsIff_2 (distBoundLeCond_2 hp true)) (fun _ _ _ p q => Fin.ext (iIdentity p q)) x

lemma matrixSubmoduleEqSubmodule (h : MatrixSubmoduleCondition_13 γ st op matrixSubmodule_2 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (hopImpl : ∀ v c, op v c = 1 ∨ 𝓜.RelativeInequalityAt Λ (op v c)) (x : T → submoduleInProof_6 l) :
    ∏ j : matrixSubmodule_2, submoduleInProof_138 e cd J M γ (Sum.elim (elimCanonicalHeights e cd γ st op cl j) fun p => (bindCanonicalHeights γ st op j p.1).elim 0 x p.2) =
      ∏ v, submoduleInProof_240 st op x v := by
  simp only [elimIdentity_68 e cd hl hc h0 hγ hopImpl]
  rw [← Fintype.prod_prod_type']
  exact elimEqProd_2 (fun q : matrixSubmodule_2 × lstCardFactorial_2 J M => equivFinMatrixSubmodule γ st op q.1 q.2) _ fun v _ => h v

lemma distBoundEqAdd : ∑ v, distBound_5 (arithmeticActionMatrixSubmodule st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [distBound_5, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib]
  rw [add_comm]
  congr!

lemma distBoundIdentity_4 : ∑ v, distBound_5 (arithmeticActionMatrixSubmodule st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [distBound_5, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp [arithmeticActionMatrixSubmodule, arithmeticActionImpl, integrableOnGtNorm, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma cardBound_87 {submoduleInProof_23 submoduleInProof_49 : Type} [Fintype submoduleInProof_23] {st : X → Λ → Option (Option (submoduleInProof_23 ⊕ submoduleInProof_49))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card submoduleInProof_23 + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine le_trans (card_le_card fun p hp => ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le (s := univ) (f := fun o => (h o).choose)) _))
  obtain ⟨o | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨o, mem_univ _, ((h o).choose_spec.2 p ht).symm⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma distBoundLeCard_2 {Z : ℕ} (hγ : 1 ≤ γ) (hZImpl : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + distBound_5 (arithmeticActionMatrixSubmodule st op v true)) + distBound_5 (arithmeticActionMatrixSubmodule st op v false)) ≤ card X * (5 * Z * γ) := by
  refine sum_le_card_nsmul univ _ _ fun v _ => ?_
  have h1 : distBound_5 (arithmeticActionMatrixSubmodule st op v true) ≤ 2 * Z := (card_le_univ _).trans h
  have h2 : distBound_5 (arithmeticActionMatrixSubmodule st op v false) ≤ 2 * Z := (card_le_univ _).trans h
  nlinarith [Nat.mul_le_mul_left γ h1, Nat.mul_le_mul_right Z hγ, Nat.mul_le_mul_left γ hZImpl]

end
end ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
