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
variable {ι : Type} {T s s' : ℕ}

lemma cardGt_7 {B : Type} [Fintype B] {p : (zMod T → ι ⊕ B → F) → Prop} {q : (zMod T → ι → F) → Prop}
    (h : subalgebraInProof_7 s fun x => adjoinEqTop (p x)) (f : (zMod T → ι → F) → zMod T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : subalgebraInProof_7 (card B + s) fun x => adjoinEqTop (q x) :=
  submoduleArg (elimGt_2 h) le_rfl fun x => (DyadicCycleBound.submoduleSubmoduleGt_5.sumEqCountP _ (e x)).symm

lemma addGt_40 {p q : (zMod T → ι → F) → Prop} (h : subalgebraInProof_7 s fun x => adjoinEqTop (p x)) (h' : subalgebraInProof_7 s' fun x => adjoinEqTop (q x)) :
    subalgebraInProof_7 (s + s') fun x => adjoinEqTop (p x ∧ q x) :=
  submoduleArg (matrixIdentity_25 h h') le_rfl fun _ => submoduleEqMul _ _

lemma subalgebraGtProd {J : Type} [Fintype J] {Θ : J → (zMod T → ι → F) → submoduleInProof_3} (h : ∀ j, subalgebraInProof_7 s (Θ j)) :
    subalgebraInProof_7 (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, subalgebraInProof_7 (#S * s) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact submoduleArg (matrixInProof_12.loc (oneGt (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih =>
      exact submoduleArg (matrixIdentity_25 (h j) ih) (by rw [card_insert_of_notMem hj]; linarith) fun _ => prod_insert hj
  exact key univ

lemma cardGt_8 {J : Type} [Fintype J] {p : J → (zMod T → ι → F) → Prop} (h : ∀ j, subalgebraInProof_7 s fun x => adjoinEqTop (p j x)) :
    subalgebraInProof_7 (card J * s) fun x => adjoinEqTop (∀ j, p j x) :=
  submoduleArg (subalgebraGtProd h) le_rfl fun _ => submoduleEqProd _

lemma subalgebraInProof_81 {p : (ι → F) → Prop} (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) :
    subalgebraInProof_7 s fun x : zMod T → ι → F => adjoinEqTop (∀ g, p (x g)) :=
  submoduleArg (matrixInProof_12.loc h) le_rfl fun _ => submoduleEqProd _

lemma addGt_33 {p : (zMod T × ι → F) → Prop} (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) :
    subalgebraInProof_7 s fun x : zMod T → ι → F => adjoinEqTop (∀ g, p fun q => x (g + q.1) q.2) :=
  submoduleArg (prodGt_3 h) le_rfl fun _ => submoduleEqProd _

def powersetSingle (f : zMod T → ℕ) (S : Finset (Fin T)) (g : zMod T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma powersetSingleIdentity_2 (f : zMod T → ℕ) (g : zMod T) : powersetSingle f ∅ g = f g := by simp [powersetSingle]

omit [Val] in
lemma powersetSingleIdentity (f : zMod T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : zMod T) :
    powersetSingle f (insert i S) g = powersetSingle f S g + powersetSingle f S (g + Pi.single i 1) := by
  rw [powersetSingle, sum_powerset_insert hi]
  refine congrArg _ (sum_congr rfl fun U hU => ?_)
  rw [sum_insert fun h => hi (mem_powerset.1 hU h), add_assoc]

omit [Val] in
lemma powersetSingleEqSum (f : zMod T → ℕ) (g : zMod T) : powersetSingle f univ g = ∑ g', f g' := by
  have val : ∀ (U : Finset (Fin T)) (k : Fin T), (∑ i ∈ U, Pi.single i 1 : zMod T) k = if k ∈ U then 1 else 0 :=
    fun U k => by simp [Finset.sum_apply, Pi.single_apply]
  have inj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, Pi.single i 1 := fun U U' h => by
    ext k
    have := congrFun (add_left_cancel h) k
    rw [val, val] at this
    by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ U' <;> simp_all
  rw [powersetSingle, powerset_univ]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩).sum_comp f

lemma powersetSingleGt {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, CompCondition (a · i)) → (∀ i, CompCondition (o · i)) → subalgebraInProof_7 (#S * (7 * w + 1) + w) fun x : zMod T → ι → F =>
      adjoinEqTop (∀ g, normedFieldEqNorm (o (x g)) = powersetSingle (fun g => normedFieldEqNorm (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine submoduleArg (subalgebraInProof_81 (submoduleGt_8 ho ha)) (by simp) fun x => propextExactsEq ?_
    simp only [powersetSingleIdentity_2, injectiveInProof.eq_iff]
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have add := submoduleGtAdd w (ι := zMod T × (ι ⊕ Fin w)) (a := fun x k => x (0, .inr k))
      (b := fun x k => x (Pi.single i 1, .inr k)) (c := fun x => o fun j => x (0, .inl j))
      (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun k => (ho k).supportEqAlgebraMap fun j => ((0 : zMod T), Sum.inl j)) (CompCondition.const 0)
    refine submoduleArg (cardGt_7 (addGt_40 (ih (a := fun x => a fun j => x (.inl j)) (o := fun x k => x (.inr k))
      (fun k => (ha k).supportEqAlgebraMap Sum.inl) fun _ => CompCondition.existsArithmeticAbelianHeights _) (addGt_33 add))
      (fun x g => valuationLeOne w (powersetSingle (fun g => normedFieldEqNorm (a (x g))) S g)) fun x b => ?_) ?_ fun _ => rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero, powersetSingleIdentity _ hi]
      refine ⟨fun h => ⟨funext fun g => aIdentity_2 (h.1 g), fun g => by rw [h.2, h.1, h.1]⟩, fun h => ?_⟩
      have hb : ∀ g, normedFieldEqNorm (b g) = powersetSingle (fun g => normedFieldEqNorm (a (x g))) S g := fun g => by
        have := powStrictBound (o (x g))
        rw [h.1]; exact kIdentity (by rw [h.2] at this; omega)
      exact ⟨hb, fun g => by rw [h.2, ← hb, ← hb]⟩
    · rw [card_insert_of_notMem hi, Fintype.card_fin]; linarith

lemma sumGt_26 [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (ho : ∀ i, CompCondition (o · i)) :
    subalgebraInProof_7 (T * (7 * w + 1) + w) fun x : zMod T → ι → F => adjoinEqTop (∀ g, normedFieldEqNorm (o (x g)) = ∑ g', normedFieldEqNorm (a (x g'))) :=
  submoduleArg (powersetSingleGt univ ha ho) (by simp) fun x => by simp only [powersetSingleEqSum]

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sumIdentity_296 (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter (· ≤ j)) (g := vr) (by simp),
    sum_subtype (p := (· ≤ j)) _ (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) _).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma submoduleGtSum_4 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, CompCondition (y · c i)) (ho : ∀ k i, CompCondition (o · k i)) : submoduleInProof_14 (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      adjoinEqTop (∀ k, normedFieldEqNorm (o x k) = ∑ c : {c // vr c = k}, normedFieldEqNorm (y x c)) := by
  refine (submoduleInProof_14.prodMemCard fun k => submoduleGtSum_2 (J := {c // vr c = k}) (fun c => hy c.1) (ho k)).mono (le_of_eq ?_)
    fun x => prodIdentity _
  have : ∑ k, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv vr)
  simp only [add_assoc, ← mul_sum, sum_add_distrib, ← sum_mul, this]
  simp [mul_add]

lemma submoduleGtSum_6 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, CompCondition (y · c i)) (ho : ∀ k i, CompCondition (o · k i)) :
    submoduleInProof_14 (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      adjoinEqTop (∀ j, normedFieldEqNorm (o x j) = ∑ c with vr c ≤ j, normedFieldEqNorm (y x c)) := by
  have tree := fun j : Fin r => submoduleInProof_27 (s' := 1000 * (r * (w + 1) + w + 1))
    (submoduleGtSum_2 (ι := ι ⊕ Fin r × Fin w) (J := {k // k ≤ j}) (a := fun x k i => x (.inr (k.1, i)))
      (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) fun i => (ho j i).supportEqAlgebraMap Sum.inl) (by
        gcongr; exact (Fintype.card_subtype_le _).trans (by simp))
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGtSum_4 vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
    (fun c i => (hy c i).supportEqAlgebraMap Sum.inl) fun _ _ => CompCondition.existsArithmeticAbelianHeights _) (submoduleGt tree))
    (fun x p => valuationLeOne w (∑ c : {c // vr c = p.1}, normedFieldEqNorm (y x c)) p.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← sumIdentity_296]
    refine ⟨fun h => ⟨funext fun p => congrFun (aIdentity_2 (h.1 p.1)) p.2, fun j => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ k, normedFieldEqNorm (fun i => b (k, i)) = ∑ c : {c // vr c = k}, normedFieldEqNorm (y x c) := fun k => by
      rw [h.1]
      refine kIdentity (k := ∑ c : {c // vr c = k}, normedFieldEqNorm (y x c)) (lt_of_le_of_lt ?_ (powStrictBound (o x k)))
      rw [h.2]
      exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, normedFieldEqNorm (y x c))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
    exact ⟨hb, fun j => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w)]

lemma sumGt_14 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, CompCondition (y · c i)) (ho : ∀ k i, CompCondition (o · k i)) :
    subalgebraInProof_7 (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : zMod T → ι → F =>
      adjoinEqTop (∀ j g, normedFieldEqNorm (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, normedFieldEqNorm (y (x g') c)) := by
  refine submoduleArg (cardGt_7 (addGt_40
    (subalgebraInProof_81 (submoduleGtSum_6 vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
      (fun c i => (hy c i).supportEqAlgebraMap Sum.inl) fun _ _ => CompCondition.existsArithmeticAbelianHeights _))
    (cardGt_8 fun j : Fin r => sumGt_26 (ι := ι ⊕ Fin r × Fin w) (a := fun x i => x (.inr (j, i)))
      (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun i => (ho j i).supportEqAlgebraMap Sum.inl))
    (fun x g p => valuationLeOne w (∑ c with vr c ≤ p.1, normedFieldEqNorm (y (x g) c)) p.2) fun x b => ?_) ?_ fun _ => rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun h => ⟨funext₂ fun g p => congrFun (aIdentity_2 (h.1 g p.1)) p.2, fun j g => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ g j, normedFieldEqNorm (fun i => b g (j, i)) = ∑ c with vr c ≤ j, normedFieldEqNorm (y (x g) c) := fun g j => by
      rw [h.1]
      refine kIdentity (k := ∑ c with vr c ≤ j, normedFieldEqNorm (y (x g) c)) (lt_of_le_of_lt ?_ (powStrictBound (o (x g) j)))
      rw [h.2]
      exact single_le_sum (f := fun g' => ∑ c with vr c ≤ j, normedFieldEqNorm (y (x g') c)) (fun _ _ => Nat.zero_le _)
        (mem_univ g)
    exact ⟨hb, fun j g => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w)]

end
end ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpace_2
