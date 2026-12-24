import Conjectures.TriangleLogSaving.Kt02.Common
import Mathlib.Order.Interval.Finset.Nat

/- 本文件依据 Amaori 在哥德巴赫研究台的 KT04 证明修改，原作采用 Apache-2.0。
   原作校验值 5394c9a96cee7b92aa8119e86c703789545c412e83e8fc5b54ef4b7bbaf620f6。
   本题改用三组偶交的构造，重新计算见证及其有限证书，并调整模块及命名空间。 -/

/- 组合条件沿用 KT01 的设计要求，见 E005-TLS-KT01，许可为 Apache-2.0。
   参考 cyrofan 的 JR11/Clique，用相交图排除四个两两相交的父行。
   具体做法是检查每个三角形的三个开邻域没有共同顶点。 -/
namespace KTTwo
open Finset

private def kids : Finset ℕ := Ico 28 175
private def missed (p : ℕ) := r p \ ((kids.filter fun i => owner i = p).biUnion r)

private def stamp (U : Finset ℕ) : ℕ := ∑ x ∈ U, 2^x

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private lemma stampCount : (I.image (stamp ∘ r)).card = I.card := by decide +kernel

lemma rowInjective : Set.InjOn r (↑I : Set ℕ) := by
  intro i hi j hj he
  exact injOn_of_card_image_eq stampCount hi hj (congrArg stamp he)

private lemma rowCount : (I.image r).card = 175 :=
  (card_image_of_injOn rowInjective).trans (card_range _)

private def links (i : ℕ) : ℕ := ([267432962, 268388353, 268434432, 268434432, 268434432, 268434432, 268434432, 268434432, 268434432, 268434432, 7867389, 260048894, 267912189, 267912189, 267912190, 267912189, 267912190, 267912190, 267912190, 522238, 522239, 522239, 522239, 523263, 523263, 523263, 523263, 523263] : List ℕ).getD i 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private lemma adjacent : ∀ i ∈ parents, ∀ j ∈ parents,
    i ≠ j → ¬ Disjoint (r i) (r j) → (links i).testBit j = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private lemma triangles : ∀ i ∈ parents, ∀ j ∈ parents, (links i).testBit j = true →
    ∀ k ∈ parents, (links i).testBit k = true → (links j).testBit k = true →
    links i &&& links j &&& links k = 0 := by decide +kernel

private lemma fourParents : ∀ W ∈ parents.powersetCard 4,
    ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j) := by
  intro W hW
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hW
  by_contra! h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ :=
    three_lt_card_iff.mp (show 3 < W.card by omega)
  have edge {i j} (hi : i ∈ W) (hj : j ∈ W) (hne : i ≠ j) :=
    adjacent i (sub hi) j (sub hj) hne (h i hi j hj hne)
  have zero := triangles a (sub ha) b (sub hb) (edge ha hb ab)
    c (sub hc) (edge ha hc ac) (edge hb hc bc)
  have hd' : (links a &&& links b &&& links c).testBit d = true := by
    rw [Nat.testBit_and,Nat.testBit_and,edge ha hd ad,edge hb hd bd,edge hc hd cd]
    rfl
  simp [zero] at hd'

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
private lemma degrees : ∀ x ∈ D, (parents.filter fun p => x ∈ r p).card = 3 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
private lemma parentSizes : ∀ p ∈ parents, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧
    1 ≤ (missed p).card ∧ (missed p).card ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
private lemma doubleGaps : (parents.filter fun p => (missed p).card = 2).card = 11 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
private lemma childSizes : ∀ i ∈ kids, owner i ∈ parents ∧ r i ⊆ r (owner i) ∧
    2 ≤ (r i).card ∧ (r i).card ≤ 7 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
private lemma siblings : ∀ i ∈ kids, ∀ j ∈ kids, i ≠ j → owner i = owner j → Disjoint (r i) (r j) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
private lemma leaks : ∀ i ∈ kids, ¬ Disjoint (r i) (parents.biUnion missed) → (r i).card = 2 := by
  decide +kernel

lemma structureOK :
  let P := parents
  let K := Ico 28 175
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card = 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) := by
  exact ⟨fun i hi => (rowOK i hi).1, rowCount, degrees, fourParents,
    parentSizes, doubleGaps, childSizes, siblings, leaks⟩

/- 对照冻结命题分别验证两个编码条件和最后一组的偶性。 -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma coded : ∀ i ∈ I,
    Even (r i ∩ (Ico 51 91 ∪ Ico 131 171)).card ∧
    Even (r i ∩ Ico 91 171).card := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma lastEven : ∀ i ∈ I, Even (r i ∩ Ico 131 171).card := by decide +kernel

end KTTwo
