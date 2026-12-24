import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskPartitions
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.BlockDecomposition
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.OrderedJoinComplex
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.StaircaseCount

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### StaircaseMap -/
section PortStaircaseMap
/-! The sum-of-positions simplicial map on the triangulated product. The
deletion identity below proves its cochain-map property. The signed top-cell
staircase sum is also defined explicitly; compatibility of that sum with the
cellular product boundary is a separate shuffle-cancellation target. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An ordered simplex of the staircase triangulation of a product of joins.
Positions are monotone in every factor and distinct globally; a repeated
factor position carries the same color. -/
structure OrderedProductFace (n : I → ℕ) (q : ℕ) (H : I → Type*) where
  positions : Fin (q+1) → ((i : I) → Fin (n i+1))
  monotone_positions : ∀ i, Monotone (fun t => positions t i)
  injective_positions : Function.Injective positions
  colors : (i : I) → Fin (q+1) → H i
  colors_eq : ∀ i s t, positions s i = positions t i → colors i s = colors i t

namespace OrderedProductFace
variable {n : I → ℕ} {q : ℕ} {H : I → Type*}

/-- The inherited ordered face obtained by deleting a vertex. -/
def delete (σ : OrderedProductFace n (q+1) H) (j : Fin (q+2)) :
    OrderedProductFace n q H where
  positions t := σ.positions (j.succAbove t)
  monotone_positions i := (σ.monotone_positions i).comp (Fin.strictMono_succAbove j).monotone
  injective_positions := σ.injective_positions.comp j.succAbove_right_injective
  colors i t := σ.colors i (j.succAbove t)
  colors_eq i _s _t h := σ.colors_eq i _ _ h

omit [DecidableEq I] in
theorem strictMono_positionSum (σ : OrderedProductFace n q H) :
    StrictMono (fun t => ∑ i, (σ.positions t i).val) := by
  intro s t hst
  have hle (i : I) : (σ.positions s i).val ≤ (σ.positions t i).val :=
    σ.monotone_positions i hst.le
  have hne : σ.positions s ≠ σ.positions t := fun h =>
    (ne_of_lt hst) (σ.injective_positions h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  apply Finset.sum_lt_sum (fun i _ => hle i)
  exact ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) (fun h => hi (Fin.ext h))⟩

/-- The manuscript's vertex formula defines an honest ordered join simplex. -/
def toJoin (σ : OrderedProductFace n q H) :
    OrderedJoinFace (∑ i, n i) q ((i : I) → H i) where
  positions := OrderEmbedding.ofStrictMono
    (fun t => ⟨∑ i, (σ.positions t i).val,
      Nat.lt_succ_of_le (Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (σ.positions t i).isLt))⟩)
    (σ.strictMono_positionSum)
  colors t i := σ.colors i t

omit [DecidableEq I] in
/-- Summed positions commute exactly with deleting a vertex. -/
@[simp]
theorem toJoin_delete (σ : OrderedProductFace n (q+1) H) (j : Fin (q+2)) :
    (σ.delete j).toJoin = σ.toJoin.delete j := by
  rfl

/-- A full path with chosen factor colors is a simplex of the product triangulation. -/
def staircase (w : StaircaseWord n) (c : (i : I) → Fin (n i+1) → H i) :
    OrderedProductFace n (∑ i, n i) H where
  positions := staircaseVertex w
  monotone_positions i := by
    intro s t hst
    exact staircasePosition_mono w i hst
  injective_positions := by
    intro s t h
    apply Fin.ext
    have he := congrArg (fun v : (i : I) → Fin (n i+1) => ∑ i, (v i).val) h
    simpa only [staircaseVertex, sum_staircasePosition w s.val (Nat.le_of_lt_succ s.isLt),
      sum_staircasePosition w t.val (Nat.le_of_lt_succ t.isLt)] using he
  colors i t := c i (staircaseVertex w t i)
  colors_eq i s t h := congrArg (c i) h

@[simp]
theorem staircase_toJoin (w : StaircaseWord n)
    (c : (i : I) → Fin (n i+1) → H i) :
    (staircase w c).toJoin = OrderedJoinFace.top
      (fun t i => c i (staircaseVertex w t i)) := by
  apply OrderedJoinFace.ext
  · ext t
    exact congrArg Fin.val (staircaseImagePosition_eq w t)
  · rfl

variable [∀ i, AddCommGroup (H i)]

/-- Simultaneous translation by the product color group. -/
def translate (σ : OrderedProductFace n q H) (a : (i : I) → H i) :
    OrderedProductFace n q H where
  positions := σ.positions
  monotone_positions := σ.monotone_positions
  injective_positions := σ.injective_positions
  colors i t := σ.colors i t+a i
  colors_eq i s t h := congrArg (· + a i) (σ.colors_eq i s t h)

omit [DecidableEq I] in
@[simp]
theorem toJoin_translate (σ : OrderedProductFace n q H) (a : (i : I) → H i) :
    (σ.translate a).toJoin = σ.toJoin.translate a := rfl

end OrderedProductFace

variable (F : Type*) [Field F]
variable (n : I → ℕ) (H : I → Type*)

/-- Precomposition with the actual simplicial map, on ordered product cochains. -/
def staircaseSimplicialPullback (q : ℕ) :
    (OrderedJoinFace (∑ i, n i) q ((i : I) → H i) → F) →ₗ[F]
      (OrderedProductFace n q H → F) where
  toFun u σ := u σ.toJoin
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The alternating cochain differential on the product triangulation. -/
def productSimplicialCoboundary {q : ℕ} (u : OrderedProductFace n q H → F)
    (σ : OrderedProductFace n (q+1) H) : F :=
  ∑ j : Fin (q+2), (-1 : F)^j.val * u (σ.delete j)

variable [∀ i, AddCommGroup (H i)]

omit [DecidableEq I] [∀ i, AddCommGroup (H i)] in
/-- The sum-of-positions pullback commutes with the genuine signed face differential. -/
theorem staircaseSimplicialPullback_coboundary (q : ℕ)
    (u : OrderedJoinFace (∑ i, n i) q ((i : I) → H i) → F) :
    staircaseSimplicialPullback F n H (q+1) (joinCoboundaryRaw F ((i : I) → H i) u) =
      productSimplicialCoboundary F n H (staircaseSimplicialPullback F n H q u) := by
  rfl

omit [DecidableEq I] in
/-- Orbit cochains pull back to orbit cochains for the product color group. -/
theorem staircaseSimplicialPullback_invariant (q : ℕ)
    (u : OrderedJoinCochain F ((i : I) → H i) (∑ i, n i) q)
    (σ : OrderedProductFace n q H) (a : (i : I) → H i) :
    staircaseSimplicialPullback F n H q u (σ.translate a) =
      staircaseSimplicialPullback F n H q u σ := by
  exact u.property σ.toJoin a

end AsymptoticSierksma
end
end PortStaircaseMap

/-! ### StaircaseSigns -/
section PortStaircaseSigns
/-! The usual shuffle orientation: one sign change for each inversion of
factor labels. Adjacent unequal steps have opposite orientations. -/


open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [LinearOrder I]

/-- The inversion number of a factor-label word, including repeated labels. -/
def staircaseInversions : List I → ℕ
  | [] => 0
  | a :: l => l.countP (fun b => decide (b < a)) + staircaseInversions l

/-- The orientation of a shuffle relative to the ordered product orientation. -/
def staircaseListSign (l : List I) : ℤ := (-1)^staircaseInversions l

theorem staircaseListSign_cons (a : I) (l : List I) :
    staircaseListSign (a :: l) =
      (-1)^(l.countP (fun b => decide (b< a))) * staircaseListSign l := by
  simp [staircaseListSign, staircaseInversions, pow_add]

/-- Swapping two consecutive different factors reverses the orientation. -/
theorem staircaseListSign_swap (pre post : List I) (a b : I) (hab : a ≠ b) :
    staircaseListSign (pre ++ a :: b :: post) =
      -staircaseListSign (pre ++ b :: a :: post) := by
  induction pre with
  | nil =>
    rcases lt_or_gt_of_ne hab with h | h
    · simp [staircaseListSign, staircaseInversions,
        h, not_lt_of_gt h, pow_add]
      ring
    · simp [staircaseListSign, staircaseInversions,
        h, not_lt_of_gt h, pow_add]
      ring
  | cons c pre ih =>
    simp only [List.cons_append, staircaseListSign_cons, ih, mul_neg]
    congr 2
    simp only [List.countP_append, List.countP_cons]
    congr 1
    omega

/-- Inserting a factor step creates exactly the inversions on either side of it. -/
theorem staircaseListSign_insert (pre post : List I) (a : I) :
    staircaseListSign (pre ++ a :: post) =
      (-1)^((pre.countP (fun b => decide (a< b))) +
        post.countP (fun b => decide (b< a))) * staircaseListSign (pre ++ post) := by
  induction pre with
  | nil => simp [staircaseListSign_cons]
  | cons b pre ih =>
    simp only [List.cons_append, staircaseListSign_cons, List.countP_append,
      List.countP_cons, ih, pow_add]
    ring

theorem staircase_count_trichotomy (l : List I) (a : I) :
    l.length = l.countP (fun b => decide (b< a)) + l.count a +
      l.countP (fun b => decide (a< b)) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rcases lt_trichotomy b a with h | h | h
    · simp [List.countP_cons, List.count_cons, h, not_lt_of_gt h, ne_of_lt h, ih]
      omega
    · subst b
      simp [List.countP_cons, List.count_cons, ih]
      omega
    · simp [List.countP_cons, List.count_cons, h, not_lt_of_gt h, ne_of_gt h, ih]
      omega

/-- The surviving face has exactly the Koszul sign of the product boundary.
The factor boundary index is the number of preceding occurrences of that factor. -/
theorem staircaseListSign_boundary (pre post : List I) (a : I) :
    staircaseListSign (pre ++ a :: post) * (-1 : ℤ)^pre.length =
      (-1)^((pre ++ a :: post).countP (fun b => decide (b< a)) + pre.count a) *
        staircaseListSign (pre ++ post) := by
  rw [staircaseListSign_insert, staircase_count_trichotomy pre a]
  simp only [List.countP_append, List.countP_cons, lt_self_iff_false, decide_false,
    Bool.false_eq_true, ite_false, add_zero, pow_add]
  have hs : (-1 : ℤ)^(pre.countP (fun b => decide (a< b))) *
      (-1 : ℤ)^(pre.countP (fun b => decide (a< b))) = 1 := by
    rw [← pow_two, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num
  linear_combination
    ((-1 : ℤ)^(pre.countP (fun b => decide (b< a))) *
      (-1 : ℤ)^(post.countP (fun b => decide (b< a))) *
      (-1 : ℤ)^(pre.count a) * staircaseListSign (pre ++ post)) * hs

theorem staircaseListSign_ne_zero (l : List I) : staircaseListSign l ≠ 0 := by
  exact pow_ne_zero _ (by norm_num)

theorem staircaseListSign_sq (l : List I) : staircaseListSign l ^ 2 = 1 := by
  unfold staircaseListSign
  rw [← pow_mul, Nat.mul_comm (staircaseInversions l) 2, pow_mul]
  norm_num

variable [Fintype I]

/-- The sign assigned to an actual full staircase path. -/
def staircaseSign {n : I → ℕ} (w : StaircaseWord n) : ℤ :=
  staircaseListSign (List.ofFn w.val)

theorem staircaseSign_ne_zero {n : I → ℕ} (w : StaircaseWord n) :
    staircaseSign w ≠ 0 := staircaseListSign_ne_zero _

theorem staircaseSign_sq {n : I → ℕ} (w : StaircaseWord n) :
    staircaseSign w ^ 2 = 1 := staircaseListSign_sq _

end AsymptoticSierksma
end PortStaircaseSigns

/-! ### StaircaseCancellation -/
section PortStaircaseCancellation
/-! The local interior-face cancellation of two staircase simplices whose
step words differ by swapping adjacent distinct factor labels. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [LinearOrder I]

/-- The full sequence of lattice vertices visited by a step word. -/
def listStaircaseVertices : List I → List (I → ℕ)
  | [] => [0]
  | a :: l => 0 :: (listStaircaseVertices l).map (fun v => v + Pi.single a 1)

@[simp]
theorem length_listStaircaseVertices (l : List I) :
    (listStaircaseVertices l).length = l.length+1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listStaircaseVertices, ih]

/-- The list formulation records exactly the number of preceding steps in each factor. -/
theorem getElem_listStaircaseVertices (l : List I) (t : ℕ) (ht : t ≤ l.length) (i : I) :
    ((listStaircaseVertices l)[t]'(by simpa using Nat.lt_succ_of_le ht)) i =
      (l.take t).count i := by
  induction l generalizing t with
  | nil =>
    have : t = 0 := by simpa using ht
    subst t
    rfl
  | cons a l ih =>
    cases t with
    | zero => rfl
    | succ t =>
      have ht' : t ≤ l.length := by simpa using ht
      change ((((listStaircaseVertices l).map (fun v : I → ℕ => v + Pi.single a 1))[t]'(by
        simpa using Nat.lt_succ_of_le ht')) : I → ℕ) i = _
      rw [List.getElem_map]
      simp only [Pi.add_apply, List.take_succ_cons, List.count_cons]
      rw [ih t ht']
      congr 1
      by_cases ha : a = i
      · subst a
        simp only [Pi.single_eq_same, beq_self_eq_true, ite_true]
      · rw [Pi.single_eq_of_ne (Ne.symm ha)]
        simp only [beq_iff_eq, ha, ite_false]

/-- The two adjacent shuffles have exactly the same interior face. -/
theorem listStaircaseVertices_swap_eraseIdx (pre post : List I) (a b : I) :
    (listStaircaseVertices (pre ++ a :: b :: post)).eraseIdx (pre.length+1) =
      (listStaircaseVertices (pre ++ b :: a :: post)).eraseIdx (pre.length+1) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.length_nil, zero_add, listStaircaseVertices,
      List.map_cons, List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons,
      List.map_map]
    congr 2
    funext v
    simp [add_comm, add_left_comm]
  | cons c pre ih =>
    simp only [List.cons_append, List.length_cons, listStaircaseVertices,
      List.eraseIdx_cons_succ, List.eraseIdx_map, ih]

/-- The signed contributions of that common interior face cancel integrally. -/
theorem staircase_interior_face_cancellation (pre post : List I) (a b : I)
    (hab : a ≠ b) :
    staircaseListSign (pre ++ a :: b :: post) •
      Finsupp.single
        ((listStaircaseVertices (pre ++ a :: b :: post)).eraseIdx (pre.length+1))
        ((-1 : ℤ)^(pre.length+1)) +
    staircaseListSign (pre ++ b :: a :: post) •
      Finsupp.single
        ((listStaircaseVertices (pre ++ b :: a :: post)).eraseIdx (pre.length+1))
        ((-1 : ℤ)^(pre.length+1)) = 0 := by
  rw [listStaircaseVertices_swap_eraseIdx pre post a b,
    staircaseListSign_swap pre post a b hab, neg_smul, neg_add_cancel]

variable [Fintype I]

/-- An actual interior-face term, restricted to the prescribed word multiplicities. -/
def staircaseInteriorTerm (n : I → ℕ) (pre post : List I) (a b : I) :
    List (I → ℕ) →₀ ℤ :=
  if a ≠ b ∧ ∀ i, (pre ++ a :: b :: post).count i = n i then
    staircaseListSign (pre ++ a :: b :: post) •
      Finsupp.single
        ((listStaircaseVertices (pre ++ a :: b :: post)).eraseIdx (pre.length+1))
        ((-1 : ℤ)^(pre.length+1))
  else 0

theorem staircaseInteriorTerm_add_swap (n : I → ℕ) (pre post : List I) (a b : I) :
    staircaseInteriorTerm n pre post a b + staircaseInteriorTerm n pre post b a = 0 := by
  have hc : (∀ i, (pre ++ a :: b :: post).count i = n i) ↔
      (∀ i, (pre ++ b :: a :: post).count i = n i) := by
    simp only [List.count_append, List.count_cons, add_comm, add_left_comm]
  by_cases h : a ≠ b ∧ ∀ i, (pre ++ a :: b :: post).count i = n i
  · have h' : b ≠ a ∧ ∀ i, (pre ++ b :: a :: post).count i = n i :=
      ⟨Ne.symm h.1, hc.mp h.2⟩
    simpa only [staircaseInteriorTerm, ite_eq_left h, ite_eq_left h'] using
      staircase_interior_face_cancellation pre post a b h.1
  · have h' : ¬(b ≠ a ∧ ∀ i, (pre ++ b :: a :: post).count i = n i) :=
      fun hb => h ⟨Ne.symm hb.1, hc.mpr hb.2⟩
    simp only [staircaseInteriorTerm, ite_eq_right h, ite_eq_right h', add_zero]

/-- All interior contributions cancel, by a fixed-point-free swap involution. -/
theorem sum_staircaseInteriorTerm (n : I → ℕ) (pre post : List I) :
    (∑ a : I, ∑ b : I, staircaseInteriorTerm n pre post a b) = 0 := by
  rw [← Fintype.sum_prod_type (fun ab : I × I => staircaseInteriorTerm n pre post ab.1 ab.2)]
  apply Finset.sum_involution (fun ab _ => (ab.2, ab.1))
  · intro ab hab
    exact staircaseInteriorTerm_add_swap n pre post ab.1 ab.2
  · intro ab hab hne he
    have heq : ab.1 = ab.2 := congrArg Prod.snd he
    exact hne (by simp [staircaseInteriorTerm, heq])
  · simp
  · simp

end AsymptoticSierksma
end
end PortStaircaseCancellation

/-! ### StaircaseSubdivision -/
section PortStaircaseSubdivision
/-! The explicit signed subdivision of each ordered product cell, and its
dual pullback in that degree. The full cellular boundary compatibility is
not asserted here; the certified simplicial-map and local cancellation
lemmas are in `StaircaseMap` and `StaircaseCancellation`. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {n q : I → ℕ} {H : I → Type*}

/-- A staircase simplex in an arbitrary product cell, including proper faces. -/
def staircaseCell (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i))
    (w : StaircaseWord q) : OrderedProductFace n (∑ i, q i) H where
  positions t i := (σ i).positions (staircaseVertex w t i)
  monotone_positions i := (σ i).positions.monotone.comp (by
    intro s t hst
    exact staircasePosition_mono w i hst)
  injective_positions := by
    intro s t h
    apply (OrderedProductFace.staircase w (fun i => (σ i).colors)).injective_positions
    funext i
    exact (σ i).positions.injective (congrFun h i)
  colors i t := (σ i).colors (staircaseVertex w t i)
  colors_eq i s t h := congrArg (σ i).colors ((σ i).positions.injective h)

@[simp]
theorem staircaseCell_top (w : StaircaseWord n)
    (c : (i : I) → Fin (n i+1) → H i) :
    staircaseCell (fun i => OrderedJoinFace.top (c i)) w =
      OrderedProductFace.staircase w c := rfl

variable (F : Type*) [Field F]

/-- The integral shuffle signs give the actual signed sum of staircase simplices. -/
def staircaseSubdivisionCell (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i)) :
    OrderedJoinFace (∑ i, n i) (∑ i, q i) ((i : I) → H i) →₀ F :=
  ∑ w : StaircaseWord q, (staircaseSign w : F) •
    Finsupp.single (staircaseCell σ w).toJoin 1

/-- Extend the signed cell subdivision linearly on chains in this product multidegree. -/
def staircaseSubdivision :
    (((i : I) → OrderedJoinFace (n i) (q i) (H i)) →₀ F) →ₗ[F]
      (OrderedJoinFace (∑ i, n i) (∑ i, q i) ((i : I) → H i) →₀ F) :=
  Finsupp.linearCombination F (staircaseSubdivisionCell F)

@[simp]
theorem staircaseSubdivision_single (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i)) :
    staircaseSubdivision F (Finsupp.single σ 1) = staircaseSubdivisionCell F σ := by
  simp [staircaseSubdivision]

/-- The signed sum has at most the manuscript's multinomial number of supported simplices. -/
theorem staircaseSubdivisionCell_support_card_le
    (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i)) :
    (staircaseSubdivisionCell F σ).support.card ≤ Nat.multinomial Finset.univ q := by
  classical
  have hsub : (staircaseSubdivisionCell F σ).support ⊆
      Finset.univ.image (fun w : StaircaseWord q => (staircaseCell σ w).toJoin) := by
    intro τ hτ
    by_contra hn
    have hne (w : StaircaseWord q) : (staircaseCell σ w).toJoin ≠ τ := by
      intro he
      exact hn (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, he⟩)
    have hz : staircaseSubdivisionCell F σ τ = 0 := by
      simp [staircaseSubdivisionCell, Finsupp.sum_apply, Finsupp.single_apply, hne]
    exact (Finsupp.mem_support_iff.mp hτ) hz
  calc
    _ ≤ (Finset.univ.image (fun w : StaircaseWord q => (staircaseCell σ w).toJoin)).card :=
      Finset.card_le_card hsub
    _ ≤ Fintype.card (StaircaseWord q) := Finset.card_image_le
    _ = Nat.multinomial Finset.univ q := card_staircaseWord q

/-- Evaluation on the signed subdivision, i.e. the actual degreewise cellular pullback. -/
def staircaseCellularPullback :
    (OrderedJoinFace (∑ i, n i) (∑ i, q i) ((i : I) → H i) → F) →ₗ[F]
      (((i : I) → OrderedJoinFace (n i) (q i) (H i)) → F) where
  toFun u σ := ∑ w : StaircaseWord q, (staircaseSign w : F) * u (staircaseCell σ w).toJoin
  map_add' u v := by
    funext σ
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    funext σ
    simp [Finset.mul_sum, mul_left_comm]

/-- The cochain formula is exactly evaluation of the chain formula. -/
theorem staircaseCellularPullback_eq_evaluate
    (u : OrderedJoinFace (∑ i, n i) (∑ i, q i) ((i : I) → H i) → F)
    (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i)) :
    staircaseCellularPullback F u σ =
      Finsupp.linearCombination F u (staircaseSubdivisionCell F σ) := by
  simp [staircaseCellularPullback, staircaseSubdivisionCell]

variable [∀ i, AddCommGroup (H i)]

@[simp]
theorem staircaseCell_translate (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i))
    (w : StaircaseWord q) (a : (i : I) → H i) :
    (staircaseCell (fun i => (σ i).translate (a i)) w).toJoin =
      (staircaseCell σ w).toJoin.translate a := rfl

/-- The signed degreewise pullback descends to product orbit cochains. -/
theorem staircaseCellularPullback_invariant
    (u : OrderedJoinCochain F ((i : I) → H i) (∑ i, n i) (∑ i, q i))
    (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i)) (a : (i : I) → H i) :
    staircaseCellularPullback F u (fun i => (σ i).translate (a i)) =
      staircaseCellularPullback F u σ := by
  change (∑ w : StaircaseWord q, _) = ∑ w : StaircaseWord q, _
  apply Finset.sum_congr rfl
  intro w hw
  rw [staircaseCell_translate, u.property]

end AsymptoticSierksma
end
end PortStaircaseSubdivision

/-! ### StaircaseCounting -/
section PortStaircaseCounting
/-! The exact expanded staircase count, with an explicit single-factor-norm bridge. -/


noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [LinearOrder I] (k : I → ℕ)

/-- One actual signed staircase term and its rooted factor color words. -/
abbrev StaircaseRootedTerm :=
  StaircaseWord (fun i => 2*k i) × (∀ i, Fin (2*k i) → ZMod p)

/-- The exact number of expanded terms, including multiplicities. -/
theorem card_staircaseRootedTerm :
    Fintype.card (StaircaseRootedTerm p k) =
      Nat.multinomial Finset.univ (fun i => 2*k i) * p^(∑ i, 2*k i) := by
  simp only [StaircaseRootedTerm, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, card_staircaseWord, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

/-- The image colors on original nonroot positions of an actual staircase.
The path visits every original position once, by the certified sum-of-positions map. -/
def staircaseRootedWord (q : StaircaseRootedTerm p k) :
    Fin (∑ i, 2*k i) → (I → ZMod p) :=
  fun t i => Fin.cons (α := fun _ : Fin (2*k i+1) => ZMod p) (0 : ZMod p) (q.2 i) (staircaseVertex q.1 t.succ i)

/-- Restoring the fixed root gives precisely the colors of the actual
staircase simplex under the sum-of-positions map. -/
theorem staircaseRootedWord_cons (q : StaircaseRootedTerm p k) :
    Fin.cons (α := fun _ : Fin ((∑ i, 2*k i)+1) => I → ZMod p) (0 : I → ZMod p) (staircaseRootedWord p k q) =
      fun t i => Fin.cons (α := fun _ : Fin (2*k i+1) => ZMod p) (0 : ZMod p) (q.2 i) (staircaseVertex q.1 t i) := by
  funext t i
  cases t using Fin.cases with
  | zero => simp
  | succ t => rfl

/-- The actual signed coefficient read from the original orbit-facet cochain
following an independent shift at each nonroot original position. -/
def staircaseShiftCoefficient
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (t : Fin (∑ i, 2*k i) → (I → ZMod p)) (q : StaircaseRootedTerm p k) : ZMod p :=
  (staircaseSign q.1 : ZMod p) *
    A (OrderedJoinFace.top (Fin.cons 0 (staircaseRootedWord p k q+t)))

/-- Rooted signed subdivision, expanded as its actual finite family of words. -/
def staircaseExpandedRoot
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (t : Fin (∑ i, 2*k i) → (I → ZMod p)) : RootedProductSpace p k :=
  ∑ q : StaircaseRootedTerm p k,
    staircaseShiftCoefficient p k A t q • rootedProductWord p k q.2

/-- Full finite counting from the explicit supported-cochain/single-factor-norm
bridge. The partition cardinal is the actual common-image partition count
of the original labeled simplex, and all staircase multiplicities are proved. -/
theorem staircase_partition_count_of_norm_bridge (hp : 2 < p) {D : Type*}
    (f : RealSimplex (Fin ((∑ i, 2*k i)+1)) → D)
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (hsupport : ∀ c, A (OrderedJoinFace.top c) ≠ 0 →
      SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (I → ZMod p) f c)
    (η : (Fin (∑ i, 2*k i) → (I → ZMod p)) → ZMod p) (hη : ∀ t, η t ≠ 0)
    (hbridge : ∀ t, ∃ z ∈ rootedProductErrors p k,
      staircaseExpandedRoot p k A t = η t • rootedProductReference p k + z) :
    (p^Fintype.card I : ℚ)^(∑ i, 2*k i) * ((p : ℚ)/4)^(∑ i, 2*k i) ≤
      (Nat.multinomial Finset.univ (fun i => 2*k i) : ℚ) * p^(∑ i, 2*k i) *
        Nat.factorial (p^Fintype.card I-1) *
          (successfulColoringPartitions (0 : Fin ((∑ i, 2*k i)+1)) (0 : I → ZMod p)
            (SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (I → ZMod p) f)).card := by
  classical
  let support := successfulNonrootWords (∑ i, 2*k i)
    (SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (I → ZMod p) f)
  have hL (t : Fin (∑ i, 2*k i) → (I → ZMod p)) :
      ((p : ℚ)/4)^(∑ i, 2*k i) ≤
        (shiftedHitCount (staircaseRootedWord p k) support t : ℚ) := by
    have h := rooted_product_support_lower_bound p k hp (fun q : StaircaseRootedTerm p k => q.2)
      (staircaseShiftCoefficient p k A t) (η t) (hη t) (hbridge t)
    have hrat := (nat_rank_bound_iff_rational p (∑ i, 2*k i) _).mp h
    have hc := coefficientSupport_card_le_shiftedHitCount (staircaseRootedWord p k) support t
      (staircaseShiftCoefficient p k A t) (by
        intro q hq
        have ha : A (OrderedJoinFace.top (Fin.cons 0 (staircaseRootedWord p k q+t))) ≠ 0 :=
          (mul_ne_zero_iff.mp hq).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupport _ ha⟩)
    exact hrat.trans (by exact_mod_cast hc)
  have h := independent_shift_count (I → ZMod p) (∑ i, 2*k i)
    (staircaseRootedWord p k) support (((p : ℚ)/4)^(∑ i, 2*k i)) hL
  dsimp only [support] at h
  rw [successfulNonrootWords_geometric_card, card_staircaseRootedTerm] at h
  simpa only [Fintype.card_fun, ZMod.card, Nat.cast_mul, Nat.cast_pow, mul_assoc] using h

/-- The same full product count with every denominator removed: the prime
powers contributed by random shifts cancel exactly, leaving the manuscript's
factor `4^N` and its actual multinomial staircase count. -/
theorem staircase_partition_count_cleared (hp : 2 < p) {D : Type*}
    (f : RealSimplex (Fin ((∑ i, 2*k i)+1)) → D)
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (hsupport : ∀ c, A (OrderedJoinFace.top c) ≠ 0 →
      SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (I → ZMod p) f c)
    (η : (Fin (∑ i, 2*k i) → (I → ZMod p)) → ZMod p) (hη : ∀ t, η t ≠ 0)
    (hbridge : ∀ t, ∃ z ∈ rootedProductErrors p k,
      staircaseExpandedRoot p k A t = η t • rootedProductReference p k + z) :
    (p^Fintype.card I)^(∑ i, 2*k i) ≤
      4^(∑ i, 2*k i) * Nat.multinomial Finset.univ (fun i => 2*k i) *
        Nat.factorial (p^Fintype.card I-1) *
          (successfulColoringPartitions (0 : Fin ((∑ i, 2*k i)+1)) (0 : I → ZMod p)
            (SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (I → ZMod p) f)).card := by
  have h := staircase_partition_count_of_norm_bridge p k hp f A hsupport η hη hbridge
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (by norm_num : (0:ℚ)<4) _)] at h
  have hpos : (0 : ℚ) < (p : ℚ)^(∑ i, 2*k i) :=
    pow_pos (by exact_mod_cast (show 0< p by omega)) _
  have hc := (mul_le_mul_iff_right₀ hpos).mp
    (show (p : ℚ)^(∑ i, 2*k i) * (p^Fintype.card I : ℚ)^(∑ i, 2*k i) ≤
      (p : ℚ)^(∑ i, 2*k i) *
        (4^(∑ i, 2*k i) * (Nat.multinomial Finset.univ (fun i => 2*k i) : ℚ) *
          Nat.factorial (p^Fintype.card I-1) *
            (successfulColoringPartitions (0 : Fin ((∑ i, 2*k i)+1)) (0 : I → ZMod p)
              (SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (I → ZMod p) f)).card) from by
      convert h using 1 <;> ring)
  exact_mod_cast hc

end AsymptoticSierksma
end
end PortStaircaseCounting

/-! ### StaircaseCochainBridge -/
section PortStaircaseCochainBridge
/-! The actual signed cellular pullback, as a cochain on product orbit cells. -/


noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable (F H : Type*) [Field F] [AddCommGroup H]
  {I : Type*} [Fintype I] [LinearOrder I]

/-- Signed staircase pullback into all invariant product-cell cochains. -/
def staircaseProductPullback (N q : I → ℕ) :
    OrderedJoinCochain F (I → H) (∑ i, N i) (∑ i, q i) →ₗ[F]
      ProductJoinCochain F H I N q where
  toFun u := ⟨staircaseCellularPullback F u,
    staircaseCellularPullback_invariant F u⟩
  map_add' u v := by
    apply Subtype.ext
    exact (staircaseCellularPullback F).map_add u.val v.val
  map_smul' c u := by
    apply Subtype.ext
    exact (staircaseCellularPullback F).map_smul c u.val

@[simp] theorem staircaseProductPullback_apply (N q : I → ℕ)
    (u : OrderedJoinCochain F (I → H) (∑ i, N i) (∑ i, q i))
    (σ : ProductJoinCell N q H) :
    staircaseProductPullback F H N q u σ =
      ∑ path : StaircaseWord q, (staircaseSign path : F) * u (staircaseCell σ path).toJoin := rfl

/-- Apply the root-fixed independent original-position shift before taking
the actual signed cellular staircase pullback. -/
def shiftedStaircaseProductCochain (p : ℕ) [Fact p.Prime] (k : I → ℕ)
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (t : Fin (∑ i, 2*k i) → (I → ZMod p)) :
    ProductJoinCochain (ZMod p) (ZMod p) I (fun i => 2*k i) (fun i => 2*k i) :=
  staircaseProductPullback (ZMod p) (ZMod p) (fun i => 2*k i) (fun i => 2*k i)
    (positionShiftCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i) (Fin.cons 0 t) A)

/-- Every rooted product-cell coefficient is exactly the signed sum of
original cochain values already used in the finite counting argument. -/
theorem shiftedStaircaseProductCochain_rooted (p : ℕ) [Fact p.Prime] (k : I → ℕ)
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (t : Fin (∑ i, 2*k i) → (I → ZMod p)) (w : ∀ i, Fin (2*k i) → ZMod p) :
    shiftedStaircaseProductCochain p k A t
      (fun i => OrderedJoinFace.top (Fin.cons (0 : ZMod p) (w i))) =
      ∑ path : StaircaseWord (fun i => 2*k i), staircaseShiftCoefficient p k A t (path,w) := by
  unfold shiftedStaircaseProductCochain
  rw [staircaseProductPullback_apply]
  apply Finset.sum_congr rfl
  intro path hpath
  rw [staircaseCell_top, OrderedProductFace.staircase_toJoin]
  have he := staircaseRootedWord_cons p k (path,w)
  rw [← he, positionShiftCochain_rooted_top]
  rfl

/-- Rooting the actual shifted cellular pullback is exactly the expanded
signed word family used in the finite double count. -/
theorem productRoot_shiftedStaircase (p : ℕ) [Fact p.Prime] (k : I → ℕ)
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (t : Fin (∑ i, 2*k i) → (I → ZMod p)) :
    productRoot (ZMod p) (ZMod p) I (fun i => 2*k i)
      (shiftedStaircaseProductCochain p k A t) = staircaseExpandedRoot p k A t := by
  rw [productRoot_apply]
  simp_rw [shiftedStaircaseProductCochain_rooted, Finset.sum_smul]
  rw [Finset.sum_comm]
  unfold staircaseExpandedRoot
  rw [Fintype.sum_prod_type]
  rfl

/-- The actual product cochain of the explicit winding cup factors. -/
def productCarryCochain (p : ℕ) [Fact p.Prime] (k : I → ℕ) :
    ProductJoinCochain (ZMod p) (ZMod p) I (fun i => 2*k i) (fun i => 2*k i) :=
  productCochainEquiv (ZMod p) (ZMod p) I (fun i => 2*k i) (fun i => 2*k i)
    (PiTensorProduct.tprod (ZMod p) (fun i => carryCupCochain p (k i)))

/-- The product reference is identified before applying any evaluator. -/
theorem productRoot_productCarryCochain (p : ℕ) [Fact p.Prime] (k : I → ℕ) :
    productRoot (ZMod p) (ZMod p) I (fun i => 2*k i) (productCarryCochain p k) =
      rootedProductReference p k :=
  productRoot_reference (ZMod p) (ZMod p) I (fun i => 2*k i) (fun i => carryCupCochain p (k i))

/-- Full product counting conditional only on a precise supported-cochain
bridge: the actual shifted cellular pullback is cohomologous, by the genuine
signed product-cell differential, to a nonzero multiple of the winding product.
The conclusion counts actual unordered geometric partitions of original labels. -/
theorem staircase_partition_count_of_product_cohomology (p m : ℕ) [Fact p.Prime]
    (k : Fin m → ℕ) (hp : 2 < p) (hk : ∀ i, 0 < k i) {D : Type*}
    (f : RealSimplex (Fin ((∑ i, 2*k i)+1)) → D)
    (A : OrderedJoinCochain (ZMod p) (Fin m → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (hsupport : ∀ c, A (OrderedJoinFace.top c) ≠ 0 →
      SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (Fin m → ZMod p) f c)
    (η : (Fin (∑ i, 2*k i) → (Fin m → ZMod p)) → ZMod p) (hη : ∀ t, η t ≠ 0)
    (hcohomology : ∀ t, ∃ v : ∀ i, ProductJoinCochain (ZMod p) (ZMod p) (Fin m)
        (fun j => 2*k j) (productDeficientDegree (Fin m) (fun j => 2*k j) i),
      shiftedStaircaseProductCochain p k A t = η t • productCarryCochain p k +
        productTopCoboundary (ZMod p) (ZMod p) m (fun i => 2*k i)
          (fun i => Nat.mul_pos (Nat.succ_pos 1) (hk i)) v) :
    (p^m)^(∑ i, 2*k i) ≤
      4^(∑ i, 2*k i) * Nat.multinomial Finset.univ (fun i => 2*k i) *
        Nat.factorial (p^m-1) *
          (successfulColoringPartitions (0 : Fin ((∑ i, 2*k i)+1)) (0 : Fin m → ZMod p)
            (SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (Fin m → ZMod p) f)).card := by
  have h := staircase_partition_count_cleared p k hp f A hsupport η hη (by
    intro t
    obtain ⟨v,hv⟩ := hcohomology t
    let δv := productTopCoboundary (ZMod p) (ZMod p) m (fun i => 2*k i)
      (fun i => Nat.mul_pos (Nat.succ_pos 1) (hk i)) v
    refine ⟨productRoot (ZMod p) (ZMod p) (Fin m) (fun i => 2*k i) δv, ?_, ?_⟩
    · exact productRoot_coboundary_mem_errors (ZMod p) (ZMod p) m (fun i => 2*k i)
        (fun i => Nat.mul_pos (Nat.succ_pos 1) (hk i)) v
    · rw [← productRoot_shiftedStaircase, hv, map_add, map_smul, productRoot_productCarryCochain]
  )
  simpa only [Fintype.card_fin] using h

end AsymptoticSierksma
end
end PortStaircaseCochainBridge

/-! ### BinaryCounting -/
section PortBinaryCounting
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [LinearOrder I] (n : I → ℕ)

/-- Actual binary staircase terms, with arbitrary factor degrees. -/
abbrev BinaryStaircaseTerm := StaircaseWord n × (∀ i, Fin (n i) → ZMod 2)

theorem card_binaryStaircaseTerm : Fintype.card (BinaryStaircaseTerm n) =
    Nat.multinomial Finset.univ n * 2^(∑ i,n i) := by
  simp only [BinaryStaircaseTerm,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,
    ZMod.card,card_staircaseWord,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]

def binaryStaircaseWord (q : BinaryStaircaseTerm n) : Fin (∑ i,n i) → (I → ZMod 2) :=
  fun t i => Fin.cons (α:=fun _ : Fin (n i+1)=>ZMod 2) 0 (q.2 i) (staircaseVertex q.1 t.succ i)

theorem binaryStaircaseWord_cons (q : BinaryStaircaseTerm n) :
    Fin.cons (α:=fun _ : Fin ((∑ i,n i)+1)=>I→ ZMod 2) 0 (binaryStaircaseWord n q) =
      fun t i => Fin.cons (α:=fun _ : Fin (n i+1)=>ZMod 2) 0 (q.2 i) (staircaseVertex q.1 t i) := by
  funext t i
  cases t using Fin.cases with
  | zero => simp
  | succ t => rfl

def binaryStaircaseCoefficient
    (A : OrderedJoinCochain (ZMod 2) (I→ ZMod 2) (∑ i,n i) (∑ i,n i))
    (t : Fin (∑ i,n i)→(I→ ZMod 2)) (q : BinaryStaircaseTerm n) : ZMod 2 :=
  (staircaseSign q.1 : ZMod 2) *
    A (OrderedJoinFace.top (Fin.cons 0 (binaryStaircaseWord n q+t)))

def binaryStaircaseRoot
    (A : OrderedJoinCochain (ZMod 2) (I→ ZMod 2) (∑ i,n i) (∑ i,n i))
    (t : Fin (∑ i,n i)→(I→ ZMod 2)) : BinaryProductSpace n :=
  ∑ q : BinaryStaircaseTerm n, binaryStaircaseCoefficient n A t q • binaryProductWord n q.2

/-- Exact binary finite count. The one-dimensional evaluator gives a stronger
factor `2^N` than the requested uniform factor `4^N`. -/
theorem binary_staircase_partition_count_of_norm_bridge {D : Type*}
    (f : RealSimplex (Fin ((∑ i,n i)+1)) → D)
    (A : OrderedJoinCochain (ZMod 2) (I→ ZMod 2) (∑ i,n i) (∑ i,n i))
    (hsupport : ∀ c,A (OrderedJoinFace.top c)≠0 →
      SuccessfulColoring (Fin ((∑ i,n i)+1)) (I→ ZMod 2) f c)
    (η : (Fin (∑ i,n i)→(I→ ZMod 2))→ ZMod 2) (hη : ∀ t,η t≠0)
    (hbridge : ∀ t,∃ z∈productRootErrors (ZMod 2) (ZMod 2) I n,
      binaryStaircaseRoot n A t = η t • binaryProductReference n + z) :
    (2^Fintype.card I)^(∑ i,n i) ≤
      2^(∑ i,n i) * Nat.multinomial Finset.univ n *
        Nat.factorial (2^Fintype.card I-1) *
          (successfulColoringPartitions (0:Fin ((∑ i,n i)+1)) (0:I→ ZMod 2)
            (SuccessfulColoring (Fin ((∑ i,n i)+1)) (I→ ZMod 2) f)).card := by
  letI : AddCommGroup (BinaryProductSpace n) := Module.addCommMonoidToAddCommGroup (ZMod 2)
  have h := evaluated_shift_partition_count (∑ i,n i) 1 f (binaryProductEvaluation n)
    (fun q : BinaryStaircaseTerm n => binaryProductWord n q.2)
    (fun q => binaryProductEvaluation_word_rank n q.2)
    (binaryStaircaseWord n) (binaryStaircaseCoefficient n A) η hη (by
      intro t
      obtain ⟨z,hz,he⟩ := hbridge t
      have hz' : binaryProductEvaluation n z = 0 := binaryProductEvaluation_errors n hz
      rw [show (∑ q : BinaryStaircaseTerm n,
        binaryStaircaseCoefficient n A t q • binaryProductWord n q.2) =
          binaryStaircaseRoot n A t from rfl, he,map_add,map_smul,
          binaryProductEvaluation_reference,hz',add_zero]) (by
      intro t q hq
      exact hsupport _ (mul_ne_zero_iff.mp hq).2)
  rw [card_binaryStaircaseTerm] at h
  simpa only [Fintype.card_fun,ZMod.card,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using h

/-- The same bound in the uniform `4^N` form used for all primes. -/
theorem binary_staircase_partition_count_uniform {D : Type*}
    (f : RealSimplex (Fin ((∑ i,n i)+1)) → D)
    (A : OrderedJoinCochain (ZMod 2) (I→ ZMod 2) (∑ i,n i) (∑ i,n i))
    (hsupport : ∀ c,A (OrderedJoinFace.top c)≠0 →
      SuccessfulColoring (Fin ((∑ i,n i)+1)) (I→ ZMod 2) f c)
    (η : (Fin (∑ i,n i)→(I→ ZMod 2))→ ZMod 2) (hη : ∀ t,η t≠0)
    (hbridge : ∀ t,∃ z∈productRootErrors (ZMod 2) (ZMod 2) I n,
      binaryStaircaseRoot n A t = η t • binaryProductReference n + z) :
    (2^Fintype.card I)^(∑ i,n i) ≤
      4^(∑ i,n i) * Nat.multinomial Finset.univ n *
        Nat.factorial (2^Fintype.card I-1) *
          (successfulColoringPartitions (0:Fin ((∑ i,n i)+1)) (0:I→ ZMod 2)
            (SuccessfulColoring (Fin ((∑ i,n i)+1)) (I→ ZMod 2) f)).card := by
  apply (binary_staircase_partition_count_of_norm_bridge n f A hsupport η hη hbridge).trans
  gcongr
  norm_num

/-- The binary signed pullback of the actual independently shifted original cochain. -/
def shiftedBinaryProductCochain
    (A : OrderedJoinCochain (ZMod 2) (I→ ZMod 2) (∑ i,n i) (∑ i,n i))
    (t : Fin (∑ i,n i)→(I→ ZMod 2)) : ProductJoinCochain (ZMod 2) (ZMod 2) I n n :=
  staircaseProductPullback (ZMod 2) (ZMod 2) n n
    (positionShiftCochain (ZMod 2) (I→ ZMod 2) (∑ i,n i) (∑ i,n i) (Fin.cons 0 t) A)

theorem shiftedBinaryProductCochain_rooted
    (A : OrderedJoinCochain (ZMod 2) (I→ ZMod 2) (∑ i,n i) (∑ i,n i))
    (t : Fin (∑ i,n i)→(I→ ZMod 2)) (w : ∀ i,Fin (n i)→ ZMod 2) :
    shiftedBinaryProductCochain n A t
      (fun i=>OrderedJoinFace.top (Fin.cons (0:ZMod 2) (w i))) =
      ∑ path : StaircaseWord n,binaryStaircaseCoefficient n A t (path,w) := by
  unfold shiftedBinaryProductCochain
  rw [staircaseProductPullback_apply]
  apply Finset.sum_congr rfl
  intro path hpath
  rw [staircaseCell_top,OrderedProductFace.staircase_toJoin,
    ← binaryStaircaseWord_cons n (path,w),positionShiftCochain_rooted_top]
  rfl

theorem productRoot_shiftedBinary
    (A : OrderedJoinCochain (ZMod 2) (I→ ZMod 2) (∑ i,n i) (∑ i,n i))
    (t : Fin (∑ i,n i)→(I→ ZMod 2)) :
    productRoot (ZMod 2) (ZMod 2) I n (shiftedBinaryProductCochain n A t) =
      binaryStaircaseRoot n A t := by
  rw [productRoot_apply]
  simp_rw [shiftedBinaryProductCochain_rooted,Finset.sum_smul]
  rw [Finset.sum_comm]
  unfold binaryStaircaseRoot
  rw [Fintype.sum_prod_type]
  rfl

def productSignCochain : ProductJoinCochain (ZMod 2) (ZMod 2) I n n :=
  productCochainEquiv (ZMod 2) (ZMod 2) I n n
    (PiTensorProduct.tprod (ZMod 2) (fun i=>signCupCochain (n i)))

theorem productRoot_productSignCochain :
    productRoot (ZMod 2) (ZMod 2) I n (productSignCochain n) = binaryProductReference n :=
  productRoot_reference (ZMod 2) (ZMod 2) I n (fun i=>signCupCochain (n i))

/-- Binary geometric count conditional only on support and genuine signed
product-cell cohomology of the actual shifted staircase pullbacks. -/
theorem binary_staircase_partition_count_of_product_cohomology (m : ℕ)
    (n : Fin m→ℕ) (hn : ∀i,0< n i) {D : Type*}
    (f : RealSimplex (Fin ((∑ i,n i)+1))→ D)
    (A : OrderedJoinCochain (ZMod 2) (Fin m→ ZMod 2) (∑ i,n i) (∑ i,n i))
    (hsupport : ∀c,A (OrderedJoinFace.top c)≠0→
      SuccessfulColoring (Fin ((∑ i,n i)+1)) (Fin m→ ZMod 2) f c)
    (η : (Fin (∑ i,n i)→(Fin m→ ZMod 2))→ ZMod 2) (hη : ∀t,η t≠0)
    (hcohomology : ∀t,∃v:∀i,ProductJoinCochain (ZMod 2) (ZMod 2) (Fin m)
        n (productDeficientDegree (Fin m) n i),
      shiftedBinaryProductCochain n A t = η t • productSignCochain n +
        productTopCoboundary (ZMod 2) (ZMod 2) m n hn v) :
    (2^m)^(∑ i,n i) ≤
      2^(∑ i,n i) * Nat.multinomial Finset.univ n * Nat.factorial (2^m-1) *
        (successfulColoringPartitions (0:Fin ((∑ i,n i)+1)) (0:Fin m→ ZMod 2)
          (SuccessfulColoring (Fin ((∑ i,n i)+1)) (Fin m→ ZMod 2) f)).card := by
  have h := binary_staircase_partition_count_of_norm_bridge n f A hsupport η hη (by
    intro t
    obtain ⟨v,hv⟩ := hcohomology t
    refine ⟨productRoot (ZMod 2) (ZMod 2) (Fin m) n
      (productTopCoboundary (ZMod 2) (ZMod 2) m n hn v), ?_, ?_⟩
    · exact productRoot_coboundary_mem_errors (ZMod 2) (ZMod 2) m n hn v
    · rw [← productRoot_shiftedBinary,hv,map_add,map_smul,productRoot_productSignCochain])
  simpa only [Fintype.card_fin] using h

end AsymptoticSierksma
end
end PortBinaryCounting

/-! ### ProductDifferential -/
section PortProductDifferential
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- Delete one vertex of an actual positive-dimensional top face. -/
def deleteTopFace {H : Type*} {b : ℕ} (hb : 0< b)
    (σ : OrderedJoinFace b b H) (j : Fin (b+1)) : OrderedJoinFace b (b-1) H :=
  (σ.castDegree (by omega : b=(b-1)+1)).delete (j.cast (by omega : b+1=(b-1)+2))

/-- The top differential is exactly the usual oriented face-deletion sum. -/
theorem topCoboundary_apply (F H : Type*) [Field F] [AddCommGroup H]
    (b : ℕ) (hb : 0< b) (v : OrderedJoinCochain F H b (b-1)) (σ : OrderedJoinFace b b H) :
    topCoboundary F H b hb v σ =
      ∑ j : Fin (b+1), (-1:F)^j.val * v (deleteTopFace hb σ j) := by
  cases b with
  | zero => omega
  | succ b => rfl

variable (F H I : Type*) [Field F] [AddCommGroup H] [Fintype H]
  [Fintype I] [DecidableEq I] (n : I → ℕ)

/-- The actual codimension-one tuple obtained by deleting one vertex in
exactly one factor; all other factor faces remain unchanged. -/
def productDeleteTopCell (hn : ∀i,0< n i) (σ : ProductJoinCell n n H) (i : I)
    (j : Fin (n i+1)) : ProductJoinCell n (productDeficientDegree I n i) H := by
  intro l
  by_cases h : l=i
  · subst l
    exact (deleteTopFace (hn i) (σ i) j).castDegree (by simp [productDeficientDegree])
  · exact (σ l).castDegree (by simp [productDeficientDegree,Function.update_of_ne h])

omit [AddCommGroup H] [Fintype H] [Fintype I] in
@[simp]
theorem productDeleteTopCell_self (hn : ∀i,0< n i) (σ : ProductJoinCell n n H) (i : I)
    (j : Fin (n i+1)) :
    productDeleteTopCell H I n hn σ i j i =
      (deleteTopFace (hn i) (σ i) j).castDegree (by simp [productDeficientDegree]) := by
  simp [productDeleteTopCell]

omit [AddCommGroup H] [Fintype H] [Fintype I] in
@[simp]
theorem productDeleteTopCell_ne (hn : ∀i,0< n i) (σ : ProductJoinCell n n H) (i : I)
    (j : Fin (n i+1)) (l : I) (hl : l≠i) :
    productDeleteTopCell H I n hn σ i j l =
      (σ l).castDegree (by simp [productDeficientDegree,Function.update_of_ne hl]) := by
  simp [productDeleteTopCell,hl]

/-- Evaluation at one actual tuple cell. -/
def productCochainEval {q : I → ℕ} (σ : ProductJoinCell n q H) :
    ProductJoinCochain F H I n q →ₗ[F] F where
  toFun v := v σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Factor expansion at one coordinate, used for the product differential. -/
theorem prod_eq_sum_prod_of_one_coordinate {J : Type*} [Fintype J]
    (i : I) (g : I → F) (c : J → F) (h : J → I → F)
    (hi : g i = ∑j,c j*h j i) (hother : ∀j l,l≠i → h j l=g l) :
    (∏l,g l) = ∑j,c j*∏l,h j l := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i),hi,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_prod_erase Finset.univ (h j) (Finset.mem_univ i)]
  rw [mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro l hl
  exact (hother j l (Finset.ne_of_mem_erase hl)).symm

/-- The unsigned factor differential has the genuine alternating deletion
formula first on pure factor cochains. -/
theorem productCoboundaryAt_tprod_apply (hn : ∀i,0< n i) (i : I)
    (u : ∀l,OrderedJoinCochain F H (n l) (productDeficientDegree I n i l))
    (σ : ProductJoinCell n n H) :
    productCoboundaryAt F H I n hn i
      (productCochainEquiv F H I n (productDeficientDegree I n i) (PiTensorProduct.tprod F u)) σ =
      ∑ j : Fin (n i+1), (-1:F)^j.val *
        ∏l,u l (productDeleteTopCell H I n hn σ i j l) := by
  simp only [productCoboundaryAt,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply,PiTensorProduct.map_tprod,productCochainEquiv_tprod]
  apply prod_eq_sum_prod_of_one_coordinate F I i
  · simp [productFactorCoboundary,topCoboundary_apply,cochainDegreeEquiv_apply,
      productDeleteTopCell]
  · intro j l hl
    simp [productFactorCoboundary,productDeleteTopCell,hl,cochainDegreeEquiv_apply]

/-- The actual factor differential on arbitrary product-cell cochains is
exactly the signed deletion sum in the deficient factor. -/
theorem productCoboundaryAt_apply (hn : ∀i,0< n i) (i : I)
    (v : ProductJoinCochain F H I n (productDeficientDegree I n i)) (σ : ProductJoinCell n n H) :
    productCoboundaryAt F H I n hn i v σ =
      ∑ j : Fin (n i+1), (-1:F)^j.val * v (productDeleteTopCell H I n hn σ i j) := by
  let e := productCochainEquiv F H I n (productDeficientDegree I n i)
  let L := (productCochainEval F H I n σ).comp (productCoboundaryAt F H I n hn i)
  let R : ProductJoinCochain F H I n (productDeficientDegree I n i) →ₗ[F] F :=
    ∑ j : Fin (n i+1), (-1:F)^j.val • productCochainEval F H I n (productDeleteTopCell H I n hn σ i j)
  have he : L.comp e.toLinearMap = R.comp e.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro u
    simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,L,R]
    change productCoboundaryAt F H I n hn i (e (PiTensorProduct.tprod F u)) σ =
      ∑ j : Fin (n i+1), (-1:F)^j.val * e (PiTensorProduct.tprod F u)
        (productDeleteTopCell H I n hn σ i j)
    simp only [e,productCochainEquiv_tprod,productCoboundaryAt_tprod_apply]
  have h := LinearMap.congr_fun he (e.symm v)
  simpa [L,R,productCochainEval] using h

/-- The complete signed product differential, evaluated on an actual
product cell, including both Koszul and vertex-deletion signs. -/
theorem productTopCoboundary_apply (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (k : ℕ) (n : Fin k → ℕ) (hn : ∀i,0< n i)
    (v : ∀i,ProductJoinCochain F H (Fin k) n (productDeficientDegree (Fin k) n i))
    (σ : ProductJoinCell n n H) :
    productTopCoboundary F H k n hn v σ =
      ∑ i : Fin k, ∑ j : Fin (n i+1),
        (-1:F)^((∑ l : Fin k, if l < i then n l else 0)+j.val) *
          v i (productDeleteTopCell H (Fin k) n hn σ i j) := by
  change (∑ i, productKoszulSign F k n i • productCoboundaryAt F H (Fin k) n hn i (v i)) σ = _
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
  simp_rw [productCoboundaryAt_apply,Finset.mul_sum,productKoszulSign,pow_add,mul_assoc]

end AsymptoticSierksma
end
end PortProductDifferential

/-! ### ProductCountingStatements -/
section PortProductCountingStatements
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- The explicit signed deletion formula on an actual product top cell. -/
def signedProductDeletion (F H : Type*) [Field F] [AddCommGroup H]
    (m : ℕ) (n : Fin m→ℕ) (hn : ∀i,0< n i)
    (v : ∀i,ProductJoinCochain F H (Fin m) n (productDeficientDegree (Fin m) n i))
    (σ : ProductJoinCell n n H) : F :=
  ∑ i : Fin m, ∑ j : Fin (n i+1),
    (-1:F)^((∑ l : Fin m,if l < i then n l else 0)+j.val) *
      v i (productDeleteTopCell H (Fin m) n hn σ i j)

/-- Rooting the genuine signed deletion formula puts arbitrary product-cell
coboundaries in the exact sum of single-factor cyclic norm images. -/
theorem signedProductDeletion_root_mem (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (m : ℕ) (n : Fin m→ℕ) (hn : ∀i,0< n i)
    (v : ∀i,ProductJoinCochain F H (Fin m) n (productDeficientDegree (Fin m) n i)) :
    (∑ w : ∀i,Fin (n i)→ H,
      signedProductDeletion F H m n hn v (fun i=>OrderedJoinFace.top (Fin.cons (0:H) (w i))) •
        PiTensorProduct.tprod F (fun i=>wordTensor F (Fin (n i)) H (w i))) ∈
      productRootErrors F H (Fin m) n := by
  simpa only [productRoot_apply,productTopCoboundary_apply,signedProductDeletion] using
    productRoot_coboundary_mem_errors F H m n hn v

/-- The complete odd-prime count with its remaining bridge displayed
coefficient by coefficient on actual rooted product cells. The right-hand
error is the genuine signed deletion of arbitrary invariant product cochains. -/
theorem odd_staircase_count_from_signed_cells (p m : ℕ) [Fact p.Prime]
    (k : Fin m→ℕ) (hp : 2< p) (hk : ∀i,0< k i) {D : Type*}
    (f : RealSimplex (Fin ((∑ i,2*k i)+1))→ D)
    (A : OrderedJoinCochain (ZMod p) (Fin m→ ZMod p) (∑ i,2*k i) (∑ i,2*k i))
    (hsupport : ∀c,A (OrderedJoinFace.top c)≠0→
      SuccessfulColoring (Fin ((∑ i,2*k i)+1)) (Fin m→ ZMod p) f c)
    (η : (Fin (∑ i,2*k i)→(Fin m→ ZMod p))→ ZMod p) (hη : ∀t,η t≠0)
    (hcohomology : ∀t,∃v:∀i,ProductJoinCochain (ZMod p) (ZMod p) (Fin m)
        (fun j=>2*k j) (productDeficientDegree (Fin m) (fun j=>2*k j) i),
      ∀w:∀i,Fin (2*k i)→ ZMod p,
        (∑ path : StaircaseWord (fun i=>2*k i),staircaseShiftCoefficient p k A t (path,w)) =
          η t * (∏ i,carryCupCoefficient p (k i) (Fin.cons 0 (w i))) +
            signedProductDeletion (ZMod p) (ZMod p) m (fun i=>2*k i)
              (fun i=>Nat.mul_pos (Nat.succ_pos 1) (hk i)) v
                (fun i=>OrderedJoinFace.top (Fin.cons (0:ZMod p) (w i)))) :
    (p^m)^(∑ i,2*k i) ≤
      4^(∑ i,2*k i) * Nat.multinomial Finset.univ (fun i=>2*k i) * Nat.factorial (p^m-1) *
        (successfulColoringPartitions (0:Fin ((∑ i,2*k i)+1)) (0:Fin m→ ZMod p)
          (SuccessfulColoring (Fin ((∑ i,2*k i)+1)) (Fin m→ ZMod p) f)).card := by
  have h := staircase_partition_count_cleared p k hp f A hsupport η hη (by
    intro t
    obtain ⟨v,hv⟩ := hcohomology t
    let δv := productTopCoboundary (ZMod p) (ZMod p) m (fun i=>2*k i)
      (fun i=>Nat.mul_pos (Nat.succ_pos 1) (hk i)) v
    refine ⟨productRoot (ZMod p) (ZMod p) (Fin m) (fun i=>2*k i) δv,?_,?_⟩
    · exact productRoot_coboundary_mem_errors (ZMod p) (ZMod p) m (fun i=>2*k i)
        (fun i=>Nat.mul_pos (Nat.succ_pos 1) (hk i)) v
    · rw [←productRoot_shiftedStaircase]
      have he : productRoot (ZMod p) (ZMod p) (Fin m) (fun i=>2*k i)
          (shiftedStaircaseProductCochain p k A t) =
          productRoot (ZMod p) (ZMod p) (Fin m) (fun i=>2*k i)
            (η t • productCarryCochain p k + δv) := by
        rw [productRoot_apply,productRoot_apply]
        apply Finset.sum_congr rfl
        intro w hw
        congr 1
        rw [shiftedStaircaseProductCochain_rooted]
        trans (∑ path : StaircaseWord (fun i=>2*k i),staircaseShiftCoefficient p k A t (path,w))
        · apply Finset.sum_congr
          · ext path; simp
          · intro path hpath; rfl
        rw [hv w]
        simp only [Submodule.coe_add,Pi.add_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,
          productCarryCochain,productCochainEquiv_tprod,carryCupCochain,OrderedJoinFace.top,
          δv,productTopCoboundary_apply,signedProductDeletion]
      rw [he,map_add,map_smul,productRoot_productCarryCochain])
  simpa only [Fintype.card_fin] using h

/-- The binary count with the same explicit genuine deletion bridge, for
arbitrary positive factor dimensions and with the stronger factor `2^N`. -/
theorem binary_staircase_count_from_signed_cells (m : ℕ)
    (n : Fin m→ℕ) (hn : ∀i,0< n i) {D : Type*}
    (f : RealSimplex (Fin ((∑ i,n i)+1))→ D)
    (A : OrderedJoinCochain (ZMod 2) (Fin m→ ZMod 2) (∑ i,n i) (∑ i,n i))
    (hsupport : ∀c,A (OrderedJoinFace.top c)≠0→
      SuccessfulColoring (Fin ((∑ i,n i)+1)) (Fin m→ ZMod 2) f c)
    (η : (Fin (∑ i,n i)→(Fin m→ ZMod 2))→ ZMod 2) (hη : ∀t,η t≠0)
    (hcohomology : ∀t,∃v:∀i,ProductJoinCochain (ZMod 2) (ZMod 2) (Fin m)
        n (productDeficientDegree (Fin m) n i),
      ∀w:∀i,Fin (n i)→ ZMod 2,
        (∑ path : StaircaseWord n,binaryStaircaseCoefficient n A t (path,w)) =
          η t * (∏ i,signCupCoefficient (n i) (Fin.cons 0 (w i))) +
            signedProductDeletion (ZMod 2) (ZMod 2) m n hn v
              (fun i=>OrderedJoinFace.top (Fin.cons (0:ZMod 2) (w i)))) :
    (2^m)^(∑ i,n i) ≤
      2^(∑ i,n i) * Nat.multinomial Finset.univ n * Nat.factorial (2^m-1) *
        (successfulColoringPartitions (0:Fin ((∑ i,n i)+1)) (0:Fin m→ ZMod 2)
          (SuccessfulColoring (Fin ((∑ i,n i)+1)) (Fin m→ ZMod 2) f)).card := by
  have h := binary_staircase_partition_count_of_norm_bridge n f A hsupport η hη (by
    intro t
    obtain ⟨v,hv⟩ := hcohomology t
    let δv := productTopCoboundary (ZMod 2) (ZMod 2) m n hn v
    refine ⟨productRoot (ZMod 2) (ZMod 2) (Fin m) n δv,?_,?_⟩
    · exact productRoot_coboundary_mem_errors (ZMod 2) (ZMod 2) m n hn v
    · rw [←productRoot_shiftedBinary]
      have he : productRoot (ZMod 2) (ZMod 2) (Fin m) n (shiftedBinaryProductCochain n A t) =
          productRoot (ZMod 2) (ZMod 2) (Fin m) n (η t • productSignCochain n + δv) := by
        rw [productRoot_apply,productRoot_apply]
        apply Finset.sum_congr rfl
        intro w hw
        congr 1
        rw [shiftedBinaryProductCochain_rooted]
        trans (∑ path : StaircaseWord n,binaryStaircaseCoefficient n A t (path,w))
        · apply Finset.sum_congr
          · ext path; simp
          · intro path hpath; rfl
        rw [hv w]
        simp only [Submodule.coe_add,Pi.add_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,
          productSignCochain,productCochainEquiv_tprod,signCupCochain,OrderedJoinFace.top,
          δv,productTopCoboundary_apply,signedProductDeletion]
      rw [he,map_add,map_smul,productRoot_productSignCochain])
  simpa only [Fintype.card_fin] using h

end AsymptoticSierksma
end
end PortProductCountingStatements
