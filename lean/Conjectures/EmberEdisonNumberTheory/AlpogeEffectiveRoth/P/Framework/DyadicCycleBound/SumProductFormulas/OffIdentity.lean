module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpace_2
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma submoduleGt_98 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (c : ℕ) :
    submoduleInProof_14 (5 * w + 1) fun x => adjoinEqTop (normedFieldEqNorm (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · refine submoduleInProof_40 (DyadicCycleBound.submoduleSubmoduleGt_5.submoduleGt_7 w ha (fun i => CompCondition.const (valuationLeOne w c i)) (CompCondition.const 0) (CompCondition.const 1)) fun x => ?_
    simp [kIdentity hc]
  · exact submoduleInProof_40 oneGt fun x => oneIdentity_2 ((powStrictBound _).trans_le (not_lt.1 hc))

lemma submoduleGt_86 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (c : ℕ) :
    submoduleInProof_14 (5 * w + 1) fun x => adjoinEqTop (c ≤ normedFieldEqNorm (a x)) := by
  by_cases hc : c < 2 ^ w
  · refine submoduleInProof_40 (DyadicCycleBound.submoduleSubmoduleGt_5.submoduleGt_7 w ha (fun i => CompCondition.const (valuationLeOne w c i)) (CompCondition.const 0) (CompCondition.const 0)) fun x => ?_
    simp [kIdentity hc]
  · refine submoduleInProof_40 (submoduleInProof_27 (submoduleGt_2 (CompCondition.const 0) (CompCondition.const 0) (CompCondition.const 0) fun _ _ _ => False) (by omega))
      fun x => propextExactsEq (iff_false_intro fun h => hc (h.trans_lt (powStrictBound _)))

lemma submoduleGtOff [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (h off H : ℕ) :
    submoduleInProof_14 (10 * w + 2) fun x => adjoinEqTop (off < h + normedFieldEqNorm (a x) ∧ h + normedFieldEqNorm (a x) ≤ H + off) :=
  (submoduleGt_3 (submoduleGt_86 ha (off + 1 - h)) (submoduleGt_98 ha (H + off + 1 - h))).mono (by omega)
    fun x => propextExactsEq (by omega)

omit [Val] in
lemma submoduleIdentity_119 (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (adjoinEqTop (adjoinEqTop (k.1 < m) = (0 : F) → z k = 0) : submoduleInProof_3) =
    2 ^ min n m := by
  have one : ∀ k : ℕ, ∑ y : F, (adjoinEqTop (adjoinEqTop (k < m) = (0 : F) → y = 0) : submoduleInProof_3) = if k < m then 2 else 1 := fun k => by
    rw [show (univ : Finset F) = {0, 1} from rfl]
    by_cases h : k < m <;> simp [h, one_add_one_eq_two]
  rw [sumIdentity_8 fun (k : Fin n) (y : F) => (adjoinEqTop (adjoinEqTop (k.1 < m) = (0 : F) → y = 0) : submoduleInProof_3)]
  simp only [one]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < m then (2 : submoduleInProof_3) else 1), prod_ite, prod_const_one, mul_one,
    prod_const]
  congr 1
  rw [← card_range (min n m)]
  congr 1
  ext k; simp

lemma submoduleGtMin [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (n : ℕ) :
    submoduleInProof_14 (1003 * (n + w + 1)) fun x => 2 ^ min n (normedFieldEqNorm (a x)) := by
  have submoduleGt_24 := submoduleGt_28 (ι := ι ⊕ Fin n) (o := fun x k => x (.inr k)) (fun i => (ha i).supportEqAlgebraMap Sum.inl)
    fun _ => CompCondition.existsArithmeticAbelianHeights _
  have free := submoduleCard (ι := ι ⊕ Fin n) (B := Fin n) (submoduleGtProd fun k : Fin n =>
    submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (.inl (.inr k))) (CompCondition.existsArithmeticAbelianHeights (.inr k)) (CompCondition.existsArithmeticAbelianHeights (.inr k)) fun m z _ => m = 0 → z = 0)
  refine (submoduleCard (submoduleGt_24.mul free)).mono (by simp; omega) fun x => ?_
  rw [← submoduleIdentity_119, ← sumIdentity_4 (fun k : Fin n => (adjoinEqTop (k.1 < normedFieldEqNorm (a x)) : F))
    fun o => ∑ z : Fin n → F, ∏ k, (adjoinEqTop (o k = 0 → z k = 0) : submoduleInProof_3)]
  exact sum_congr rfl fun o _ => congrArg (· * _) (propextExactsEq funext_iff.symm)

omit [Val] in
lemma natAddEqPow (z : Fin (T + w) → F) : normedFieldEqNorm (fun k => z (Fin.natAdd T k)) = normedFieldEqNorm z / 2 ^ T := by
  have e : normedFieldEqNorm z = normedFieldEqNorm (fun k => z (Fin.castAdd w k)) + 2 ^ T * normedFieldEqNorm fun k => z (Fin.natAdd T k) := by
    simp only [sumIdentity, Fin.sum_univ_add, mul_sum, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (powStrictBound _), zero_add]

lemma minIdentity_5 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, CompCondition (a · i))
    (hd : ∀ i, CompCondition (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → submoduleInProof_3, submoduleInProof_14 (1100 * (n + T + w + 1)) f ∧
      ∀ x, normedFieldEqNorm (a x) ≤ off → f x = 2 ^ min n ((off - normedFieldEqNorm (a x) + normedFieldEqNorm (ad x)) / 2 ^ T) := by
  let B := Bool × Fin (T + w)
  have v : ∀ t, CompCondition fun x : ι ⊕ B → F => x (.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
  have addBound_37 := submoduleGtAdd (T + w) (ι := ι ⊕ B) (a := fun _ => valuationLeOne (T + w) off)
    (b := fun x => mvPolynomialIdentity_6 (T + w) (ad fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => CompCondition.const _) (constGt fun i => (hd i).supportEqAlgebraMap Sum.inl) (fun _ => v _) (CompCondition.const 0)
  have addBound_103 := submoduleGtAdd (T + w) (ι := ι ⊕ B) (a := fun x k => x (.inr (true, k)))
    (b := fun x => mvPolynomialIdentity_6 (T + w) (a fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => v _) (constGt fun i => (ha i).supportEqAlgebraMap Sum.inl) (fun _ => v _) (CompCondition.const 0)
  have pow := submoduleGtMin (ι := ι ⊕ B) (a := fun x k => x (.inr (true, Fin.natAdd T k))) (fun _ => v _) n
  refine ⟨_, submoduleInProof_27 (submoduleCard ((submoduleGt_3 addBound_37 addBound_103).mul pow)) (by simp [B]; omega), fun x hx => ?_⟩
  have factorialBound : off + normedFieldEqNorm (ad x) < 2 ^ (T + w) := by
    have := powStrictBound (ad x)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos T)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos w)
    rw [pow_add, hp, hq]; nlinarith [Nat.zero_le (p * q)]
  let b₀ : B → F := fun t => valuationLeOne (T + w) (cond t.1 (off - normedFieldEqNorm (a x) + normedFieldEqNorm (ad x)) (off + normedFieldEqNorm (ad x))) t.2
  have h0 : normedFieldEqNorm (fun k => b₀ (false, k)) = off + normedFieldEqNorm (ad x) := kIdentity factorialBound
  have h1 : normedFieldEqNorm (fun k => b₀ (true, k)) = off - normedFieldEqNorm (a x) + normedFieldEqNorm (ad x) :=
    kIdentity (k := off - normedFieldEqNorm (a x) + normedFieldEqNorm (ad x)) (by omega)
  simp only [Sum.elim_inl, Sum.elim_inr, sumFinEqSumRangeSumSubsetEq (Nat.le_add_right T w), sumFinEqSumRangeSumSubsetEq (Nat.le_add_left w T),
    kIdentity (show off < 2 ^ (T + w) by omega), ZMod.val_zero, add_zero]
  rw [← h1, ← natAddEqPow, ← sumIdentity_4 b₀ fun b => (2 : submoduleInProof_3) ^ min n (normedFieldEqNorm fun k => b (true, Fin.natAdd T k))]
  refine sum_congr rfl fun b _ => congrArg (· * _) (propextExactsEq ?_)
  change normedFieldEqNorm (fun k => b (false, k)) = off + normedFieldEqNorm (ad x) ∧
    normedFieldEqNorm (fun k => b (false, k)) = normedFieldEqNorm (fun k => b (true, k)) + normedFieldEqNorm (a x) ↔ _
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro ⟨_ | _, k⟩
    · exact congrFun (aIdentity_2 h.1) k
    · exact congrFun (aIdentity_2 (show normedFieldEqNorm (fun k => b (true, k)) = off - normedFieldEqNorm (a x) + normedFieldEqNorm (ad x) by omega)) k
  · rintro rfl
    omega

omit [Val] in
lemma rangeEqQ {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  induction q with
  | zero => exact sum_eq_zero fun g hg => by simpa using Or.inr (mem_range.1 hg)
  | succ q ih =>
    have h1 := sum_range_succ (fun g => (q + g) / N) N
    have h2 := sum_range_succ' (fun g => (q + g) / N) N
    simp only [Nat.add_div_right _ hN, add_zero, ih] at h1 h2
    have : ∀ g, q + 1 + g = q + (g + 1) := fun g => by omega
    simp only [this]; omega

omit [Val] in
lemma minEqQ {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : zMod T, min n ((q + normedFieldEqNorm g) / 2 ^ T) = q := by
  have h : ∀ g : zMod T, min n ((q + normedFieldEqNorm g) / 2 ^ T) = (q + normedFieldEqNorm g) / 2 ^ T := fun g => by
    refine min_eq_right (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_))
    have := powStrictBound g
    rw [Nat.succ_mul]; omega
  simp only [h]
  refine Eq.trans ?_ (rangeEqQ (Nat.two_pow_pos T) q)
  rw [← Fin.sum_univ_eq_sum_range fun g => (q + g) / 2 ^ T]
  exact Fintype.sum_equiv (finFunctionFinEquiv (m := 2)) _ _ fun _ => rfl

lemma offIdentity [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, CompCondition (a · i))
    (hd : ∀ i, CompCondition (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (zMod T → ι → F) → submoduleInProof_3, subalgebraInProof_7 (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, normedFieldEqNorm (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, e⟩ := minIdentity_5 ha hd n hoff
  refine ⟨_, matrixInProof_12.loc hf, fun x S h1 h2 h3 h4 => ?_⟩
  rw [prod_congr rfl fun g _ => e (x g) (h2 g ▸ h3), prod_pow_eq_pow_sum]
  simp only [h1, h2]
  rw [minEqQ (by omega)]

end
end ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpace_2
