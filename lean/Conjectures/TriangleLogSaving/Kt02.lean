import Conjectures.TriangleLogSaving.Kt02.Structure
import Conjectures.TriangleLogSaving.Kt02.Recover
import Conjectures.TriangleLogSaving.Kt02.Pairs
import Conjectures.TriangleLogSaving.Kt02.Sweep
import Conjectures.TriangleLogSaving.Kt02.Checks

/- 本文件依据 Amaori 在哥德巴赫研究台的 KT04 证明修改，原作采用 Apache-2.0。
   原作校验值 5394c9a96cee7b92aa8119e86c703789545c412e83e8fc5b54ef4b7bbaf620f6。
   本题改用三组偶交的构造，重新计算见证及其有限证书，并调整模块及命名空间。 -/

/- 见证数据在 Data。Structure 核验组合与偶交要求。
   两个信号的平方测量相等时，每个未擦除行上，和与差的测量至少有一个为零。
   Separate 借助 Pairs、Sweep 排除差异落在两条不交行上的情形。
   余下的活跃行构成相交团，由 Checks 的有限检验和 Recover 的线性论证处理。 -/
theorem Conjectures.TriangleLogSaving.Kt02 : (open scoped Classical in
let D := Finset.range 171
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let I := Finset.range 175
let P := Finset.range 28
let K := Finset.Ico 28 175
let enc := fun U : Finset ℕ =>
  Even (U ∩ (Finset.Ico 51 91 ∪ Finset.Ico 131 171)).card ∧
  Even (U ∩ Finset.Ico 91 171).card
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card = 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  (∀ i ∈ I, Even (r i ∩ Finset.Ico 131 171).card) ∧
  robust D (I.image r)
∃ (r : ℕ → Finset ℕ) (owner : ℕ → ℕ), design r owner) := by
  obtain ⟨a,b,c,d,e,f,g,h,j⟩ := KTTwo.structureOK
  exact ⟨KTTwo.r, KTTwo.owner, a,b,c,d,e,f,g,h,j,KTTwo.coded,KTTwo.lastEven,
    KTTwo.bridge KTTwo.rootOK KTTwo.emptyOK KTTwo.pairDone KTTwo.sweepDone⟩
