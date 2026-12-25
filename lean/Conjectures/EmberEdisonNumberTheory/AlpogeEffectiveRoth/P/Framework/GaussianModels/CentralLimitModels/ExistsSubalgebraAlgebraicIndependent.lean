module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.MoveMulCarry

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → PartitionPath MixedAlphabetIndex)

theorem infinitePlaceIdentity_3 {ξ : ℝ} (hξ : 0 < ξ) : (PartitionPath.mprInProof s y).dilate ξ = PartitionPath.mprInProof s fun a => (y a).dilate ξ := by
  funext t
  simp only [PartitionPath.dilate, PartitionPath.mprInProof, div_le_iff₀ hξ, zero_mul]

theorem finsuppEqSum_10 (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) : (PartitionPath.mprInProof s y).move g = PartitionPath.mprInProof s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [PartitionPath.emptyEqAevalIff, PartitionPath.emptyEqAevalIff, PartitionPath.aevalIffIdentity_2]
  | insert a s _ ih => rw [PartitionPath.insertIdentity, PartitionPath.insertIdentity, PartitionPath.move_add, ih]

theorem supCongrInfCongrEq {s : Finset A} {y y' : A → PartitionPath MixedAlphabetIndex} (h : ∀ a ∈ s, y a = y' a) :
    PartitionPath.mprInProof s y = PartitionPath.mprInProof s y' := by
  funext t
  rw [PartitionPath.mprInProof, PartitionPath.mprInProof, sup_congr rfl fun a ha => congrFun (h a ha) t,
    inf_congr rfl fun a ha => congrFun (h a ha) t]

theorem unionIdentity_11 [DecidableEq A] (s' : Finset A) :
    PartitionPath.mprInProof (s ∪ s') y = (PartitionPath.mprInProof s y).add (PartitionPath.mprInProof s' y) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp only [PartitionPath.mprInProof, PartitionPath.add, ht, ite_true, ite_false, sup_union, inf_union]

theorem imageIdentity_3 [DecidableEq A'] (e : A → A') (y : A' → PartitionPath MixedAlphabetIndex) :
    PartitionPath.mprInProof (s.image e) y = PartitionPath.mprInProof s fun a => y (e a) := by
  funext t
  simp only [PartitionPath.mprInProof, sup_image, inf_image, Function.comp_def]

theorem rangeIdentity_74 {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → PartitionPath MixedAlphabetIndex) :
    PartitionPath.mprInProof (s.sigma t) y = PartitionPath.mprInProof s fun a => PartitionPath.mprInProof (t a) fun b => y ⟨a, b⟩ := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [PartitionPath.mprInProof, hr, ite_true, ite_false, sup_sigma, inf_sigma]

theorem iteTrueIteFalseGt (t : Finset A') (y : A × A' → PartitionPath MixedAlphabetIndex) :
    PartitionPath.mprInProof (s ×ˢ t) y = PartitionPath.mprInProof s fun a => PartitionPath.mprInProof t fun b => y (a, b) := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [PartitionPath.mprInProof, hr, ite_true, ite_false, sup_product_left, inf_product_left]

variable {s y} {B : A → Finset MixedAlphabetIndex}

private theorem inductionOnEmpty_6 [DecidableEq A] (h : ∀ a ∈ s, (y a).IsFiltrationOn (B a)) (hd : (s : Set A).PairwiseDisjoint B)
    {p : Finset A → Prop} (empty : p ∅) (step : ∀ a s I I', a ∉ s → (y a).IsFiltrationOn I → (PartitionPath.mprInProof s y).IsFiltrationOn I' →
      Disjoint I I' → p s → p (insert a s)) : p s := by
  induction s using Finset.induction_on with
  | empty => exact empty
  | insert a s ha ih =>
    have h' := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    exact step a s _ _ ha (h a (mem_insert_self _ _)) (PartitionPath.biUnionInProof s y B h' hd')
      ((disjoint_biUnion_right _ _ _).2 fun b hb => hd (by simp) (by simp [hb]) fun e => ha (e ▸ hb)) (ih h' hd')

theorem normIdentity_21 (h : ∀ a ∈ s, (y a).IsFiltrationOn (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (PartitionPath.mprInProof s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := by
  classical
  refine inductionOnEmpty_6 h hd (p := fun s => (PartitionPath.mprInProof s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2) ?_ ?_
  · rw [PartitionPath.emptyEqAevalIff, (PartitionPath.IsFinitelySupportedFiltration.normIff_4 ⟨∅, PartitionPath.aevalIff_6⟩).2 rfl]
    simp
  · intro a s I I' ha on hcovInProof hd ih
    rw [PartitionPath.insertIdentity, PartitionPath.normIdentity_10 on hcovInProof hd, ih, sum_insert ha]

theorem matrixIdentity_413 (W : PosMoveAddData) (h : ∀ a ∈ s, (y a).IsFiltrationOn (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.matrixInProof_44 (PartitionPath.mprInProof s y) = PartitionPath.mprInProof s fun a => W.matrixInProof_44 (y a) := by
  classical
  refine inductionOnEmpty_6 h hd (p := fun s => W.matrixInProof_44 (PartitionPath.mprInProof s y) = PartitionPath.mprInProof s fun a => W.matrixInProof_44 (y a)) ?_ ?_
  · rw [PartitionPath.emptyEqAevalIff, PartitionPath.emptyEqAevalIff, W.matrixEqZero_19]
  · intro a s I I' _ on hcovInProof hd ih
    rw [PartitionPath.insertIdentity, PartitionPath.insertIdentity, W.matrixIdentity_224 on hcovInProof hd, ih]
end Sum

variable {m : ℕ}

structure MvPolynomialDenCondition (I : Fin m → Finset MixedAlphabetIndex) (A : Type) where
  s : Finset A
  j : A → Fin m
  w : A → ℝ
  φ : A → PartitionPath MixedAlphabetIndex → PartitionPath MixedAlphabetIndex
  B : A → Finset MixedAlphabetIndex
  pos : ∀ a ∈ s, 0 < w a
  copy : ∀ a ∈ s, NullConditionMoveCondition (φ a) (I (j a)) (B a)
  disjointSpan : (s : Set A).PairwiseDisjoint B

namespace MvPolynomialDenCondition
variable {I : Fin m → Finset MixedAlphabetIndex} {A A' : Type} (𝓕 : MvPolynomialDenCondition I A) {t : Finset A} {x : Fin m → PartitionPath MixedAlphabetIndex}

def matrixInProof_44 (t : Finset A) (x : Fin m → PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex :=
  PartitionPath.mprInProof t fun a => (𝓕.φ a (x (𝓕.j a))).dilate (𝓕.w a)

private theorem evalIff_41 (hx : ∀ j, (x j).IsFiltrationOn (I j)) {a : A} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).dilate (𝓕.w a)).IsFiltrationOn (𝓕.B a) := ((𝓕.copy a ha).moveInProof (hx _)).evalIff (𝓕.pos a ha)

theorem matrixBiUnion (hx : ∀ j, (x j).IsFiltrationOn (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.matrixInProof_44 t x).IsFiltrationOn (t.biUnion 𝓕.B) :=
  PartitionPath.biUnionInProof t _ _ (fun _ ha => 𝓕.evalIff_41 hx (ht ha)) (𝓕.disjointSpan.subset ht)

theorem matrixEqNorm_2 (hx : ∀ j, (x j).IsFiltrationOn (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.matrixInProof_44 t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  rw [matrixInProof_44, normIdentity_21 (fun _ ha => 𝓕.evalIff_41 hx (ht ha)) (𝓕.disjointSpan.subset ht)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [PartitionPath.IsFinitelySupportedFiltration.evalIffEqNorm ⟨_, (𝓕.copy a (ht ha)).moveInProof (hx _)⟩ (𝓕.pos a (ht ha)), (𝓕.copy a (ht ha)).norm (hx _),
    mul_pow]

theorem matrixIdentity_290 [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → PartitionPath MixedAlphabetIndex) :
    𝓕.matrixInProof_44 𝓕.s x = (𝓕.matrixInProof_44 t x).add (𝓕.matrixInProof_44 (𝓕.s \ t) x) := by
  rw [matrixInProof_44, matrixInProof_44, matrixInProof_44, ← unionIdentity_11, union_sdiff_of_subset ht]

theorem disjointBiUnion [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) :=
  (disjoint_biUnion_left _ _ _).2 fun _ ha => (disjoint_biUnion_right _ _ _).2 fun _ hb =>
    𝓕.disjointSpan (ht ha) (mem_sdiff.1 hb).1 fun e => (mem_sdiff.1 hb).2 (e ▸ ha)

theorem moveIdentity_8 [DecidableEq A'] (𝓖 : MvPolynomialDenCondition I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, IsRenaming g ∧ ∀ x : Fin m → PartitionPath MixedAlphabetIndex, (∀ j, (x j).IsFiltrationOn (I j)) →
      (𝓕.matrixInProof_44 t x).move g = 𝓖.matrixInProof_44 (t.image e) x := by
  have mem' : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, supportEqAlgebraMap, hg⟩ := moveIdentity_22 (I := fun a => I (𝓕.j a)) (φ' := fun a => 𝓖.φ (e a))
    (B' := fun a => 𝓖.B (e a)) (fun a ha => 𝓕.copy a (ht ha)) (fun a ha => hj a ha ▸ 𝓖.copy _ (mem' a ha))
    (𝓕.disjointSpan.subset ht) fun a ha b hb ne => 𝓖.disjointSpan (mem' a ha) (mem' b hb) (inj.ne ne)
  refine ⟨g, supportEqAlgebraMap, fun x hx => ?_⟩
  rw [matrixInProof_44, matrixInProof_44, finsuppEqSum_10, imageIdentity_3]
  exact supCongrInfCongrEq fun a ha => by rw [PartitionPath.evalIffEqMove, hg a ha _ (hx _), hj a ha, hw a ha]
end MvPolynomialDenCondition

private theorem disjointImage {I I' : Finset MixedAlphabetIndex} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (MixedAlphabetIndex.supIdentity c)) (I'.image (MixedAlphabetIndex.supIdentity c')) := by
  simp only [disjoint_left, mem_image]
  rintro _ ⟨n, hn, rfl⟩ ⟨n', hn', e⟩
  obtain ⟨rfl, rfl⟩ := MixedAlphabetIndex.supIdentityIff e
  exact h.elim (fun h => disjoint_left.1 h hn hn') fun h => h rfl

variable (W : PosMoveAddData) (c : BlockCopies m) {x : Fin m → PartitionPath MixedAlphabetIndex}

theorem univGtImage : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (MixedAlphabetIndex.supIdentity a.2) := by
  rintro ⟨j, n⟩ - ⟨j', n'⟩ - ne
  exact disjointImage (or_iff_not_imp_right.2 fun e => c.pairwise_disjoint_blocks fun e' => ne (Prod.ext e' (not_not.1 e)))

def subInProof_9 : MvPolynomialDenCondition c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := PartitionPath.mvPolynomialIffAeval_2 a.2
  B a := (c.I a.1).image (MixedAlphabetIndex.supIdentity a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := imageSupIdentity_2 _ _
  disjointSpan := univGtImage W c

theorem matrixIdentity_354 (hx : ∀ j, (x j).IsFiltrationOn (c.I j)) :
    W.matrixInProof_44 (PartitionPath.listSum (List.ofFn x)) = (subInProof_9 W c).matrixInProof_44 (subInProof_9 W c).s x := by
  rw [PartitionPath.ofFnEqUniv, matrixIdentity_413 W (fun j _ => hx j) fun _ _ _ _ ne => c.pairwise_disjoint_blocks ne]
  exact (iteTrueIteFalseGt univ W.s fun a => ((x a.1).mvPolynomialIffAeval_2 a.2).dilate (W.w a.2)).symm

theorem pairwiseDisjointGtImage_2 (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (MixedAlphabetIndex.supIdentity a.2.2) := by
  rintro ⟨j, k, n⟩ - ⟨j', k', n'⟩ - ne
  refine disjointImage (or_iff_not_imp_right.2 fun e => c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e' => ne ?_)
  cases e'
  cases not_not.1 e
  rfl

theorem valuePos_112 (j : Fin m) : 0 < 1 / √(c.q j) := one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def existsSubalgebraAlgebraicIndependent : MvPolynomialDenCondition c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).mvPolynomialIffAeval_2 a.2.2
  B a := (c.I' a.1 a.2.1).image (MixedAlphabetIndex.supIdentity a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (valuePos_112 c _)
  copy _ _ := (imageSupIdentity_2 _ _).comp (moveInProof_4 c _ _)
  disjointSpan := pairwiseDisjointGtImage_2 c _

theorem matrixIdentity_338 (hx : ∀ j, (x j).IsFiltrationOn (c.I j)) : W.matrixInProof_44 (c.pow x) = (existsSubalgebraAlgebraicIndependent W c).matrixInProof_44 (existsSubalgebraAlgebraicIndependent W c).s x := by
  have on : ∀ j k, ((x j).move (c.g j k).1).IsFiltrationOn (c.I' j k) := fun j k => (moveInProof_4 c j k).moveInProof (hx j)
  have disjointSpan : ∀ j, ((univ : Finset (Fin (c.q j))) : Set (Fin (c.q j))).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by cases e; rfl)
  have hPairwiseGtDisjoint : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun j => univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (disjoint_biUnion_left _ _ _).2 fun k _ => (disjoint_biUnion_right _ _ _).2 fun k' _ =>
      c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
  simp only [BlockCopies.pow, PartitionPath.ofFnEqUniv]
  rw [matrixIdentity_413 W (fun j _ => (PartitionPath.biUnionInProof _ _ _ (fun k _ => on j k) (disjointSpan j)).evalIff (valuePos_112 c j)) hPairwiseGtDisjoint]
  refine Eq.trans (supCongrInfCongrEq fun j _ => ?_) (rangeIdentity_74 _ _ _).symm
  rw [W.matrixIdentity_210 (valuePos_112 c j), matrixIdentity_413 W (fun k _ => on j k) (disjointSpan j), infinitePlaceIdentity_3 _ _ (valuePos_112 c j),
    iteTrueIteFalseGt]
  refine supCongrInfCongrEq fun k _ => ?_
  rw [PosMoveAddData.matrixInProof_44, infinitePlaceIdentity_3 _ _ (valuePos_112 c j)]
  exact supCongrInfCongrEq fun n _ => by rw [PartitionPath.evalIffIdentity, mul_comm]; rfl

end ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory
