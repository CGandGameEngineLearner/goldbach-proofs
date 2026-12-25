module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.NormFlags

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
attribute [local instance] Val.aevalEqZero_2
structure IntermediateFieldBaseSubmoduleSum (l : ℕ) where
  intermediateFieldInProof_6 : Type
  NumberFieldFinrankCondition_4 : intermediateFieldInProof_6 → Type
  [i1Impl : Fintype intermediateFieldInProof_6] [i2Impl : ∀ k, Fintype (NumberFieldFinrankCondition_4 k)]
  base : ∀ k, (NumberFieldFinrankCondition_4 k → submoduleInProof_6 l) → submoduleInProof_3
attribute [instance] IntermediateFieldBaseSubmoduleSum.i1Impl IntermediateFieldBaseSubmoduleSum.i2Impl
def IntermediateFieldBaseSubmoduleSum.RelativeInequalityAt {l} (𝓜 : IntermediateFieldBaseSubmoduleSum l) (Λ : Type) (f : (Λ → submoduleInProof_6 l) → submoduleInProof_3) : Prop :=
  ∃ (k : 𝓜.intermediateFieldInProof_6) (arg : 𝓜.NumberFieldFinrankCondition_4 k → Option Λ) (sh : 𝓜.NumberFieldFinrankCondition_4 k → zMod l),
    ∀ a, f a = 𝓜.base k fun r p => (arg r).elim 0 a (p + sh r)
def DecCardCondition {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ submoduleInProof_4 S μ
def IsSaturatedImpl {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace LevelReduction
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def idealMvPowerSeries (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ submoduleInProof_4 S μ
lemma idealMvPowerSeries.mono (h : idealMvPowerSeries M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : idealMvPowerSeries M' S' ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, d, a.trans h1, b, submoduleInProof_27 c h2⟩
lemma idealMvPowerSeries.map (h : idealMvPowerSeries M S ν) (g : N → α) : idealMvPowerSeries M S fun ω => g (ν ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, g ∘ d, a, fun ω => congrArg g (b ω), c⟩
lemma idealMvPowerSeries.comp (h : idealMvPowerSeries M S ν) (r : R → R') : idealMvPowerSeries M S fun ω => ν fun i => ω (r i) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, _, d, a, fun ω => b _, submoduleGt_5 c (Sum.map r id)⟩
lemma idealMvPowerSeries.const (n : N) : idealMvPowerSeries 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => n, by simp, fun _ => rfl,
    submoduleInProof_40 oneGt fun _ => by simp [funext_iff]⟩
lemma idealMvPowerSeries.productSubmodules [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, idealMvPowerSeries M S (ν i)) :
    idealMvPowerSeries (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun u i => dec i fun k => u ⟨i, k⟩, ?_,
    fun ω => funext fun i => h2 i ω, submoduleInProof_40 (submoduleGt fun i => submoduleGt_5 (h3 i) (Sum.map id (Sigma.mk i)))
      fun x => by simp [funext_iff, Sigma.forall]⟩
  rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
  exact prod_le_pow_card _ _ _ fun i _ => h1 i
lemma idealMvPowerSeries.evalEqZero {ν' : (R → F) → α} (h : idealMvPowerSeries M S ν) (h' : idealMvPowerSeries M' S' ν') :
    idealMvPowerSeries (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  obtain ⟨I', _, μ', d', a', b', c'⟩ := h'
  exact ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω), fun u => (d fun k => u (.inl k),
    d' fun k => u (.inr k)), by rw [Fintype.card_sum, pow_add]; gcongr, fun ω => by simp [b, b'],
    submoduleInProof_40 (submoduleGt_3 (submoduleGt_5 c (Sum.map id .inl)) (submoduleGt_5 c' (Sum.map id .inr)))
      fun x => by simp [funext_iff]⟩
lemma idealMvPowerSeries.mprInProof [Fintype ι] (h : idealMvPowerSeries M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    idealMvPowerSeries (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => valuationLeOne _ (∑ j, f j (ν ω) ((r j).elim 0 ω)), normedFieldEqNorm, by simp,
    fun ω => (kIdentity (hw _ _)).symm, ?_⟩
  have k := submoduleInProof_4.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (submoduleGt_5 c (Sum.map Sum.inl id))
    (submoduleGt_13 (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) ((r j).elim 0 fun i => x (.inl (.inl i))))
      (p := fun x v => normedFieldEqNorm (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _)
      (submoduleGt fun j => submoduleCard_3 (K := Option (I ⊕ Fin (w + 1))) (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k => k.elim ((r j).elim 0 fun i =>
        x (.inl (.inl (.inl i)))) fun k => x (k.map Sum.inr (j, ·))) (by
          rintro (_ | k)
          · cases r j; exacts [CompCondition.const _, CompCondition.existsArithmeticAbelianHeights _]
          · exact CompCondition.existsArithmeticAbelianHeights _)
        fun u => adjoinEqTop (normedFieldEqNorm (fun i => u (some (.inr i))) = f j (d fun i => u (some (.inl i))) (u none)))
      (submoduleGtSum (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _))
  refine submoduleInProof_40 (submoduleInProof_27 k ?_) fun x => propextExactsEq ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ _ (_ + (w + 1)), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have h3 : t ≤ M * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M ≤ M * t := Nat.le_mul_of_pos_right _ (by omega)
    have h5 := Nat.mul_le_mul_right t a
    rw [mul_assoc (400 * _)]
    generalize M * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← b]
    exact ⟨fun h => h ▸ kIdentity (hw _ _), aIdentity_2⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : RealDepData (Fin z) z}
lemma powBoundLe (h : c ≤ c') : Γ.logHeightLeFinrank_2 c ≤ Γ.logHeightLeFinrank_2 c' := rangePolynomialIdentityLe h
lemma monomialLeK (n) : n * Γ.logHeightLeFinrank_2 c ≤ Γ.logHeightLeFinrank_2 (n + c) := mulLeAdd_9 n
lemma addBound_80 {a b} (h : a ≤ Γ.logHeightLeFinrank_2 c) (h' : b ≤ Γ.logHeightLeFinrank_2 c') : a + b ≤ Γ.logHeightLeFinrank_2 (2 + (c + c')) := addBound_14 h h'
lemma powBoundInProof_79 : z ^ c ≤ Γ.logHeightLeFinrank_2 c := powBoundInProof_65
def MonoCondition (Γ : RealDepData (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := idealMvPowerSeries (z ^ (c + 2)) (Γ.logHeightLeFinrank_2 c) ν
def subringAlgebraicNumbers (Γ : RealDepData (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := idealMvPowerSeries (Γ.logHeightLeFinrank_2 c) (Γ.logHeightLeFinrank_2 c) ν
lemma MonoCondition.mono (h : MonoCondition Γ c ν) (hc : c ≤ c') : MonoCondition Γ c' ν := idealMvPowerSeries.mono h (powBoundInProof_46 (by omega)) (powBoundLe hc)
lemma subringAlgebraicNumbers.mono (h : subringAlgebraicNumbers Γ c ν) (hc : c ≤ c') : subringAlgebraicNumbers Γ c' ν := idealMvPowerSeries.mono h (powBoundLe hc) (powBoundLe hc)
lemma MonoCondition.optionEquivLeftEqPolynomial (h : MonoCondition Γ c ν) : subringAlgebraicNumbers Γ (c + 2) ν := idealMvPowerSeries.mono h powBoundInProof_79 (powBoundLe (by omega))
lemma subringAlgebraicNumbers.up (h : subringAlgebraicNumbers Γ c ν) : subringAlgebraicNumbers (Γ.up c) 0 ν :=
  idealMvPowerSeries.mono h (by simp [RealDepData.up, RealDepData.logHeightLeFinrank_2]) (by simp [RealDepData.up, RealDepData.logHeightLeFinrank_2])
lemma MonoCondition.map (h : MonoCondition Γ c ν) (g : N → α) : MonoCondition Γ c fun ω => g (ν ω) := idealMvPowerSeries.map h g
lemma MonoCondition.congr (h : MonoCondition Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : MonoCondition Γ c ν' := by rwa [funext e]
lemma MonoCondition.comp (h : MonoCondition Γ c ν) (r : R → R') : MonoCondition Γ c fun ω => ν fun i => ω (r i) := idealMvPowerSeries.comp h r
lemma MonoCondition.const (n : N) : MonoCondition Γ c fun _ : R → F => n := (idealMvPowerSeries.const n).mono (powBoundInProof_46 (c := 0) zero_le) zero_le
lemma MonoCondition.productSubmodules [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, MonoCondition Γ c (ν i)) :
    MonoCondition Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (idealMvPowerSeries.productSubmodules h).mono (by rw [← pow_mul]; exact powBoundInProof_46 (by nlinarith)) ((monomialLeK _).trans (powBoundLe (by nlinarith)))
lemma MonoCondition.evalEqZero {ν' : (R → F) → α} (h : MonoCondition Γ c ν) (h' : MonoCondition Γ c' ν') :
    MonoCondition Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (idealMvPowerSeries.evalEqZero h h').mono ((castMatrix_2 le_rfl le_rfl).trans (powBoundInProof_46 (by omega))) (addBound_80 le_rfl le_rfl)
lemma MonoCondition.sum' [Fintype ι] (h : MonoCondition Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ) (hι : subringInProof_5 z c' ι) {m : ℕ}
    (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m) (h0 : 0 < m) :
    idealMvPowerSeries (2 * m) (Γ.logHeightLeFinrank_2 (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have k : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  refine (idealMvPowerSeries.mprInProof h r f (Nat.log 2 m) fun n b => (hw n b).trans_lt
    (Nat.lt_pow_succ_log_self one_lt_two _)).mono k ((addBound_80 le_rfl ((castMatrix_2 (castMatrix_2 (castMatrix_2 (aLePow_3 400)
    (addLePow_4 hι (powBoundInProof_46 (c := 0) le_rfl))) le_rfl) (k.trans (castMatrix_2 (aLePow_3 2) hm))).trans powBoundInProof_79)).trans (powBoundLe (by omega)))
lemma MonoCondition.logLeFinrank [Fintype ι] (h : MonoCondition Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : subringInProof_5 z c' ι) :
    MonoCondition Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} := by
  simp only [card_filter]
  exact (h.sum' (fun j => some (r j)) (fun j n t => if p j n t then 1 else 0) hι le_rfl (fun n b => by
    rw [← card_filter]; exact (card_le_univ _).trans hι) (powBoundInProof_46 (c := 0) zero_le)).mono
    ((castMatrix_2 (aLePow_3 2) le_rfl).trans (powBoundInProof_46 (by omega))) le_rfl
lemma MonoCondition.subInProof_8 (r : R) : MonoCondition Γ 412 fun ω => ω r :=
  (((MonoCondition.const (c := 0) ()).logLeFinrank (fun _ : Unit => r) (fun _ _ t => t = 1) (subringInProof_5.coeffEqSupport _)).map
    fun n => (n : F)).congr fun ω => by
      have : ∀ a : F, a = ((if a = 1 then 1 else 0 : ℕ) : F) := by decide
      rw [card_filter, Fintype.sum_unique]; convert this _
lemma MonoCondition.up {n : (R → F) → ℕ} (h : MonoCondition Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    MonoCondition (Γ.up c') 0 n := by
  have := hz.out
  refine MonoCondition.congr ((h.sum' (fun _ : Unit => none) (fun _ n _ => min n z) (subringInProof_5.coeffEqSupport _) (m := z) (by simp)
    (by simp) (by omega)).mono (by simp; nlinarith) ((powBoundLe hc).trans (by simp [RealDepData.up, RealDepData.logHeightLeFinrank_2]))) (by simp [hn])
lemma subringAlgebraicNumbers.computableGt_2 {p : (R → F) → Prop} (h : subringAlgebraicNumbers Γ c ν) (hp : MonoCondition Γ c' p) (g : N → α) (d : α) :
    subringAlgebraicNumbers Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have := (((hp.sum' (fun _ : Unit => none) (fun _ n _ => if n then 1 else 0) (subringInProof_5.coeffEqSupport _) (m := 1)
    (powBoundInProof_46 (c := 0) zero_le) (fun n _ => by by_cases n <;> simp [*]) one_pos).evalEqZero h).map
    fun s => if s.1 = 1 then g s.2 else d).mono ((monomialLeK 2).trans (powBoundLe (by omega : _ ≤ c + 2 * c' + 414)))
    ((addBound_80 le_rfl le_rfl).trans (powBoundLe (by simp; omega : _ ≤ c + 2 * c' + 414)))
  simpa [subringAlgebraicNumbers] using this

end LevelReduction
end
end ArithmeticProofFramework.DyadicCycleBound
