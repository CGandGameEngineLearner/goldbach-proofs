module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ElimComp
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ValLeftNeZeroOfMul

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma pIff_2 {p : Prop} : (adjoinEqTop p : F) = 1 ↔ p := by by_cases q : p <;> simp [q]
lemma iffR {p : Prop} : (adjoinEqTop p : F) = 0 ↔ ¬ p := by by_cases q : p <;> simp [q]

def elimInProof_36 (t : addMonoidAlgebra) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => adjoinEqTop (t = some c)) fun r => adjoinEqTop (∃ j, e j = r)

lemma elimIff_3 {t t' : addMonoidAlgebra} {e : J → R} : InlCondition_2 (elimInProof_36 t e) t' ↔ t = t' := by
  refine ⟨fun h => ?_, fun h c => h ▸ rfl⟩
  have k : ∀ c, t = some c ↔ t' = some c := fun c => by
    rw [← pIff_2 (p := t = some c), ← pIff_2 (p := t' = some c), ← h c]; rfl
  rcases t with _ | c
  · rcases t' with _ | c
    exacts [rfl, (k c).2 rfl]
  · exact ((k c).1 rfl).symm
lemma tIdentity_4 {J' : Type} {t t' : addMonoidAlgebra} {e : J → R} {e' : J' → R} (h : elimInProof_36 t e = elimInProof_36 t' e') : t = t' :=
  (elimIff_3 (e := e)).1 (by rw [h]; exact elimIff_3.2 rfl)
lemma elimEqZero_3 (e : J → R) : hvImpl (elimInProof_36 none e) = 0 := by simp [hvImpl, wt, elimInProof_36]
lemma elimEqOne (b : Bool) (e : J → R) : hvImpl (elimInProof_36 (some b) e) = 1 := by
  simp [hvImpl, wt, elimInProof_36, pIff_2, filter_eq]
lemma elimIdentity_10 [Fintype R] [Fintype J] (t : addMonoidAlgebra) {e : J → R} (he : e.Injective) :
    wt (elimInProof_36 t e) = hvImpl (elimInProof_36 t e) + card J := by
  have : #{r | ∃ j, e j = r} = card J := by
    rw [← card_univ, ← card_image_of_injective univ he]; congr 1; ext; simp
  rw [hvImpl, wt, wt, ← this, card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  simp only [elimInProof_36, Sum.elim_inr, pIff_2]

def IsLeftCondition (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma subgroupGt_2 [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, CompCondition (a · k))
    (hθ : ∀ k, CompCondition (θ · k)) : subgroupInProof_3 D i ((2 + card R) * w) fun z => adjoinEqTop (IsLeftCondition (a z) (θ z)) :=
  .fderivBound ((submoduleGt fun q => submoduleGt_2 (ha q.1) (hθ q) (hθ q) fun a b _ => a = 0 ∨ q.1.isLeft → b = 0).mono (by simp)
    fun _ => rfl)

def inrInProof_2 (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma elimEqSum [Fintype R] [Fintype J] (t : addMonoidAlgebra) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → submoduleInProof_3) :
    ∑ θ, adjoinEqTop (IsLeftCondition (elimInProof_36 t e) θ) * H (inrInProof_2 e θ) = ∑ z, H z := by
  rw [← rangeIdentity_6 0 (fun q : J × Fin w => ((.inr (e q.1), q.2) : (Bool ⊕ R) × Fin w))
    fun q q' h => Prod.ext (he (by simpa using congrArg Prod.fst h)) (Prod.ext_iff.1 h).2]
  refine sum_congr rfl fun θ _ => congrArg (· * _) (propextExactsEq (forall_congr' ?_))
  rintro ⟨c | r, k⟩ <;> simp [elimInProof_36, iffR]

def comapEqValuation [Fintype M] (maskSubmodule : M → K → F) (a : K → F) (B : M → submoduleInProof_3) : submoduleInProof_3 := ∑ m, adjoinEqTop (a = maskSubmodule m) * B m

section
variable [Fintype M] {maskSubmodule : M → K → F} {a : K → F} {B : M → submoduleInProof_3}
lemma maskSubmoduleIdentity (h : maskSubmodule.Injective) (m : M) : comapEqValuation maskSubmodule (maskSubmodule m) B = B m := by
  simp only [comapEqValuation, h.eq_iff, sumEqCountP]
lemma aEqMaskSubmodule (h : comapEqValuation maskSubmodule a B ≠ 0) : ∃ m, a = maskSubmodule m :=
  (exists_ne_zero_of_sum_ne_zero h).imp fun _ k => prodIdentityIndep (left_ne_zero_of_mul k.2)
lemma subgroupGtMaskSubmodule [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → submoduleInProof_3} (ha : ∀ k, CompCondition (a · k))
    (h : ∀ m, subgroupInProof_3 D i s (B · m)) :
    subgroupInProof_3 D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => comapEqValuation maskSubmodule (a z) (B z) :=
  .xGtFromCols fun m => (subgroupInProof_3.fderivBound ((submoduleGt fun k => submoduleGt_2 (ha k) (ha k) (ha k) fun u _ _ => u = maskSubmodule m k).mono (by simp)
    fun _ => propextExactsEq funext_iff.symm)).mul (h m)
lemma sumEqMaskSubmodule [Fintype K] (h : maskSubmodule.Injective) {f : (K → F) → submoduleInProof_3} (hf : ∀ a, f a ≠ 0 → ∃ m, a = maskSubmodule m) :
    ∑ a, f a = ∑ m, f (maskSubmodule m) :=
  (Fintype.sum_of_injective maskSubmodule h _ _ (fun a ha => by_contra fun k => ha ((hf a k).imp fun _ => Eq.symm))
    fun _ => rfl).symm
end

lemma sumEqElim_2 {n : ℕ} (t : addMonoidAlgebra) (f : Fin n → submoduleInProof_3) (g : Bool → submoduleInProof_3) :
    ∑ c, adjoinEqTop (none = t) * f c + ∑ b, adjoinEqTop (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma cutOutInWeightGtSum [Fintype A] {T : (A → F) → (Λ → F) → submoduleInProof_3} (h : ∀ u, CutOutInWeightImpl sd b (T u)) :
    CutOutInWeightImpl sd (b + card A) fun x => ∑ u, T u x := CutOutInWeightImpl.algebraMapIff (by simp) h
lemma cutOutInWeightGt_4 (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → submoduleInProof_3) :
    CutOutInWeightImpl sd 0 fun x => T fun a => x (r a) := .detLog p fun _ _ h => congrArg T (funext fun a => h _ (hr a))
lemma cutOutInWeightGt_3 {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → submoduleInProof_3) : CutOutInWeightImpl sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) :=
  .detLog p fun _ _ h => congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a))
lemma cutOutInWeightGtR {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (rInProof_3 : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → submoduleInProof_3) :
    CutOutInWeightImpl sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) :=
  .detLog p fun _ _ h => congr (congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a)))
    (funext fun a => h _ (rInProof_3 a))
lemma cutOutInWeightGt_2 [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → submoduleInProof_3}
    (h : ∀ u, CutOutInWeightImpl sd 0 (T u)) : CutOutInWeightImpl sd (card A) fun x => T (fun a => x (r a)) x :=
  ((cutOutInWeightGtSum fun u => (cutOutInWeightGt_4 r p hr fun v => adjoinEqTop (u = v)).mul (h u)).mono (by simp)).congr fun x =>
    (sumIdentity_4 _ (T · x)).symm
end

end
end ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
