module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.CastSuccCharTwo

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

lemma MatrixOverCondition.filterLeB (f : MatrixOverCondition) (hV : V.SubringLamCondition D lo hi) (v) : idealEqLog D (f.ev v) ≤ 2 := by
  rcases f with f | c
  · exact (SignTypeExactsCondition.coe _).filterLeB.trans one_le_two
  · simp only [MatrixOverCondition.ev, Sum.elim_inr]
    split_ifs
    exacts [monoBound ((hV _).2.2 _), by simp]
lemma MatrixOverCondition.epImpl (f : MatrixOverCondition) (hV : V.SubringLamCondition D lo hi) (v) : CoeffSupportCondition lo hi (f.ev v) := by
  rcases f with f | c
  · exact (SignTypeExactsCondition.coe _).epImpl
  · simp only [MatrixOverCondition.ev, Sum.elim_inr]
    split_ifs
    exacts [monoInProof_3 _ (hV _).1 (hV _).2.1, SignTypeExactsCondition.ackMembership.epImpl]

lemma submoduleInProof_14.filterLeB {Φ : (ι → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) (hV : V.SubringLamCondition D lo hi) (x) : idealEqLog D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have term : ∀ a : A → F, idealEqLog D (∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)) ≤ 2 ^ s := fun a =>
    calc _ ≤ _ := prodBound ..
      _ ≤ ∏ _c : C, (2 : ℝ) := prod_le_prod₀ (fun _ _ => valueNonneg ..) fun c _ => (rel c).filterLeB hV _
      _ ≤ 2 ^ s := by rw [prod_const, card_univ]; exact pow_le_pow_right₀ one_le_two h2
  rw [h3]
  calc _ ≤ _ := sumBound_2 ..
    _ ≤ ∑ _a : A → F, (2 : ℝ) ^ s := sum_le_sum fun a _ => term a
    _ = 2 ^ card A * 2 ^ s := by simp
    _ ≤ 2 ^ s * 2 ^ s := by gcongr; exact one_le_two
    _ = _ := by rw [← pow_add, two_mul]
lemma submoduleInProof_14.epImpl {Φ : (ι → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) (hV : V.SubringLamCondition D lo hi) (x) : CoeffSupportCondition lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, h3⟩ := h
  rw [h3]
  exact CoeffSupportCondition.mprInProof fun a _ => CoeffSupportCondition.inlMemInr fun c _ => (rel c).epImpl hV _
omit V in
lemma Val.valInProof_9 : Val.aevalEqZero_2.SubringLamCondition D lo hi := fun t => t.elim

lemma submoduleGt_15 [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F}
    (ha : ∀ j, CompCondition (a · j)) (ho : ∀ i, CompCondition (o · i)) :
    submoduleInProof_14 (1000 * (card J + w + 1)) fun x => adjoinEqTop (normedFieldEqNorm (o x) = wt (a x)) :=
  submoduleInProof_27 (CardNatAbsCondition.countImpl ha ho) (by omega)
lemma submoduleGtSum_2 [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, CompCondition (a · j i)) (ho : ∀ i, CompCondition (o · i)) :
    submoduleInProof_14 (1000 * (card J * (v + 1) + w + 1)) fun x => adjoinEqTop (normedFieldEqNorm (o x) = ∑ j, normedFieldEqNorm (a x j)) :=
  submoduleInProof_27 (CardNatAbsCondition.submoduleGtSum_3 ha ho) (by omega)
lemma sumGt_7 {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, CompCondition (a · j)) (σ : ℕ)
    (hJImpl : card J ≤ 2 ^ T) : subalgebraInProof_7 (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : zMod T → ι → F =>
      adjoinEqTop (∑ g, wt (a (x g)) ≤ σ) := matrixInProof_12.mono (CardNatAbsCondition.sqrtLeAdd ha σ hJImpl) (by omega)
lemma submoduleGt_28 [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, CompCondition (a · i))
    (ho : ∀ i, CompCondition (o · i)) : submoduleInProof_14 (1000 * (n + w + 1)) fun x => adjoinEqTop (∀ j, o x j = adjoinEqTop (j.1 < normedFieldEqNorm (a x))) :=
  submoduleInProof_27 (CardNatAbsCondition.submoduleGt_24 ha ho) (by omega)

namespace StarCastGtCondition
variable {Φ Ψ : I → (zMod T → ι → F) → submoduleInProof_3}
lemma subringLinearMap {Θ : (zMod T → ι → F) → submoduleInProof_3} (h : subalgebraInProof_7 s Θ) : StarCastGtCondition s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, 0, by simp, matrixInProof_12.comp (f := fun x i => x (.inr i)) h fun _ => .existsArithmeticAbelianHeights _, fun _ _ => rfl⟩
lemma detLog {f : (ι → F) → submoduleInProof_3} (h : submoduleInProof_14 s f) : StarCastGtCondition s 0 fun (_ : I) (x : zMod T → ι → F) => ∏ g, f (x g) := subringLinearMap (matrixInProof_12.loc h)
lemma mono (h : StarCastGtCondition s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : StarCastGtCondition s' α' Ψ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := h
  ⟨D, i, Θ, d, p.trans b, matrixInProof_12.mono q a, fun i x => (r i x).trans (e i x)⟩
lemma evalEqZero_3 {I' : Type} (h : StarCastGtCondition s α Φ) (r : I' → I) : StarCastGtCondition s α fun i => Φ (r i) :=
  let ⟨D, i, Θ, d, p, q, e⟩ := h
  ⟨D, i, Θ, fun i => d (r i), p, q, fun i => e (r i)⟩
lemma comp (h : StarCastGtCondition s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, CompCondition (f · i)) :
    StarCastGtCondition s α fun i x => Φ i fun g => f (x g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, matrixInProof_12.comp (f := fun x => Sum.elim (fun i => x (.inl i)) (f fun i => x (.inr i))) q
    (by rintro (i | i); exacts [.existsArithmeticAbelianHeights _, (hf i).supportEqAlgebraMap _]), fun _ _ => by exact r _ _⟩
lemma supportEqAlgebraMap (h : StarCastGtCondition s α Φ) (r : ι → κ) : StarCastGtCondition s α fun i x => Φ i fun g j => x g (r j) := h.comp _ fun _ => .existsArithmeticAbelianHeights _
lemma mul (h : StarCastGtCondition s α Φ) (h' : StarCastGtCondition s' α' Ψ) : StarCastGtCondition (s + s') (α + α') fun i x => Φ i x * Ψ i x :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  let ⟨D', _, _, d', p', q', r'⟩ := h'
  ⟨D ⊕ D', inferInstance, _, fun i g => Sum.elim (d i g) (d' i g), by simp; omega, matrixInProof_12.mul
    (matrixInProof_12.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) fun i => x (.inr i)) q
      (by rintro (_ | _) <;> exact .existsArithmeticAbelianHeights _))
    (matrixInProof_12.comp (f := fun x => Sum.elim (fun i => x (.inl (.inr i))) fun i => x (.inr i)) q'
      (by rintro (_ | _) <;> exact .existsArithmeticAbelianHeights _)),
    fun i x => by exact congrArg₂ (· * ·) (r i x) (r' i x)⟩
lemma inlMemInr {J : Type} [Fintype J] {Φ : J → I → (zMod T → ι → F) → submoduleInProof_3} (h : ∀ j, StarCastGtCondition s α (Φ j)) :
    StarCastGtCondition (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key : ∀ S : Finset J, StarCastGtCondition (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (detLog (s := 0) oneGt).mono (by simp) (by simp) fun _ _ => by simp
    | insert j S hj ih =>
      exact ((h j).mul ih).mono (by rw [card_insert_of_notMem hj]; linarith)
        (by rw [card_insert_of_notMem hj]; linarith) fun _ _ => by rw [prod_insert hj]
  exact key univ
lemma mprInProof [Fintype κ] {Φ : I → (zMod T → ι ⊕ κ → F) → submoduleInProof_3} (h : StarCastGtCondition s α Φ) :
    StarCastGtCondition (card κ + s) α fun i x => ∑ b : zMod T → κ → F, Φ i fun g => Sum.elim (x g) (b g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, matrixInProof_12.sum (matrixInProof_12.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) (Sum.elim
    (fun i => x (.inl (.inr i))) fun i => x (.inr i))) q (by rintro (_ | _ | _) <;> exact .existsArithmeticAbelianHeights _)),
    fun _ _ => sum_congr rfl fun _ _ => by exact r _ _⟩
lemma fullEqSingle [Fintype κ] {Φ : I → (zMod T → ι ⊕ κ → F) → submoduleInProof_3} (h : StarCastGtCondition s α Φ) (c : I → zMod T → κ → F) :
    StarCastGtCondition s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  ⟨D ⊕ κ, inferInstance, _, fun i g => Sum.elim (d i g) (c i g), by simpa,
    matrixInProof_12.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i)))
      (Sum.elim (fun i => x (.inr i)) fun i => x (.inl (.inr i)))) q (by rintro (_ | _ | _) <;> exact .existsArithmeticAbelianHeights _),
    fun _ _ => by exact r _ _⟩
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @StarCastGtCondition V _ _ _ s α Φ) : @StarCastGtCondition V' _ _ _ s α Φ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := H
  ⟨D, i, Θ, d, p, @subalgebraInProof_7.lift' V _ _ _ V V' h Θ q, r⟩
lemma subInProof_9 [Fintype κ] (powerSeries : 10 ^ 8 ≤ T) {f : I → (zMod T × κ → F) → submoduleInProof_3} (h : ∀ i, SubmoduleValCondition (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    StarCastGtCondition (x * T ^ 4) (x * T ^ 2) fun i (y : zMod T → κ → F) => f i fun p => y p.1 p.2 := by
  obtain ⟨D, i, Θ, a, b, c⟩ := matrixInProof_403 κ T x (T + 2)
    (by have := @Nat.lt_two_pow_self T; rw [pow_add]; omega) (by omega)
  choose d hd using fun i => c (f i) (h i)
  refine ⟨D, i, Θ, d, a.trans ?_, matrixInProof_12.mono b ?_, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T), Nat.mul_le_mul_left (x * T) powerSeries]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T ^ 3), Nat.mul_le_mul_left (x * T ^ 3) powerSeries]
lemma instMulIdentityCard [Fintype κ] (powerSeries : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ] {Φ : I → (zMod T → ι ⊕ κ → F) → submoduleInProof_3} (H : StarCastGtCondition s α Φ)
    (r : μ → ι) (G : I → (zMod T × μ → F) → zMod T × κ → F) (h : ∀ i, submoduleInProof_4 (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : StarCastGtCondition (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) :=
  (((subInProof_9 powerSeries (fun i => @submoduleGt_5 Val.aevalEqZero_2 _ _ _ _ (h i) (Equiv.prodSumDistrib _ μ κ).symm) (by simpa) h2).supportEqAlgebraMap
    (Sum.map r id)).mul H).mprInProof.mono (by omega) le_rfl fun i y =>
    (sum_congr rfl fun b _ => congrArg (· * _) (propextExactsEq (by simp [funext_iff]))).trans
      (sumIdentity_4 (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) _)
end StarCastGtCondition

end
end ArithmeticProofFramework.DyadicCycleBound
