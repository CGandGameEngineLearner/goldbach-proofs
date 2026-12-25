import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Topology.ContinuousMap.Compact
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.PriceView
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedGaussianAbsolute
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorLayout
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorPrice
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B01

/-!
Coarse module `B02` for `Conjectures.Bsd.UpperFlatsBarrierOfEucV1`
(`L-bsd-upper-flats-barrier-of-euc-v1`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI.NumberTheory.HeckeWeil.T.Core.Local
  OAI.NumberTheory.HeckeWeil.T.Core.Book
  OAI.NumberTheory.HeckeWeil.T.Core.View
  OAI.NumberTheory.HeckeWeil.T.Core.Times
  OAI.NumberTheory.HeckeWeil.T.Core.Project
  OAI.NumberTheory.HeckeWeil.T.Core.Move
  OAI.NumberTheory.HeckeWeil.T.Core.Shared
  OAI.NumberTheory.HeckeWeil.T.Core.Tag
  OAI.NumberTheory.HeckeWeil.T.Core.Fold
  OAI.NumberTheory.HeckeWeil.T.Core.Words
  OAI.NumberTheory.HeckeWeil.T.Core.Direct
  OAI.NumberTheory.Transcendence.TensorRate.Width
  OAI.NumberTheory.Transcendence.TensorRate.MeanWidth
-/


/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Local -/
/-!
# Local maps

Basic constructions for sitewise linear operations. Also `match_local`:
extend a sitewise matching of sparse entries to a cheap local map.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open scoped Classical Kronecker

variable {K E X Y Z X' Y' : Type} [Field K]
variable {L : Layout E X} {M : Layout E Y} {N : Layout E Z}
variable {L' : Layout E X'} {M' : Layout E Y'}
variable {A : Matrix Y X K}

namespace IsLocal

lemma raw (h : IsLocal L M A) : (M.prod L).Pure (fun i => A i.1 i.2) := h

lemma zero (L : Layout E X) (M : Layout E Y) :
    IsLocal L M (0 : Matrix Y X K) :=
  (M.prod L).pure_const 0

lemma atom (a : E) (A : Matrix Y X K) :
    IsLocal (Layout.atom a X) (Layout.atom a Y) A :=
  Layout.At.pure (s := a) fun i j h => by rw [h.1 rfl, h.2 rfl]

lemma transpose (h : IsLocal L M A) : IsLocal M L A.transpose :=
  h.raw.pull (f := Prod.swap) (M := L.prod M) fun _ _ _ r => r.symm

lemma submatrix (h : IsLocal L M A) {i : Y' → Y} {j : X' → X}
    (hi : M'.Local M i) (hj : L'.Local L j) :
    IsLocal L' M' (A.submatrix i j) :=
  h.raw.pull (M := M'.prod L') (f := Prod.map i j)
    fun _ _ _ r => ⟨hi _ r.1, hj _ r.2⟩

lemma map {E' : Type} (h : IsLocal L M A) (f : E → E') :
    IsLocal (L.map f) (M.map f) A := by
  rw [IsLocal, ← Layout.map_prod]
  exact h.raw.map f

lemma hom {F : Type} [Field F] (h : IsLocal L M A) (f : K →+* F) :
    IsLocal L M (A.map f) :=
  h.raw.hom f

lemma one [Finite X] [DecidableEq X] (L : Layout E X) :
    IsLocal L L (1 : Matrix X X K) := by
  unfold IsLocal
  simp_rw [Matrix.one_apply]
  exact Layout.pure_eq (L.local_fst L) (L.local_snd L)

lemma diagonal [Finite X] [DecidableEq X] {d : X → K} (h : L.Pure d) :
    IsLocal L L (Matrix.diagonal d) := by
  rw [IsLocal, show (fun i : X × X => Matrix.diagonal d i.1 i.2) =
    fun i => d i.1 * (1 : Matrix X X K) i.1 i.2 by
      ext; simp [Matrix.diagonal_apply, Matrix.one_apply]]
  exact (h.pull (L.local_fst L)).mul (one L).raw

lemma kron (h : IsLocal L M A) {B : Matrix Y' X' K} (h' : IsLocal L' M' B) :
    IsLocal (L.prod L') (M.prod M') (A ⊗ₖ B) :=
  (h.submatrix (M.local_fst M') (L.local_fst L')).raw.mul
    (h'.submatrix (M.local_snd M') (L.local_snd L')).raw

lemma mul [Fintype Y] {B : Matrix Z Y K} (h' : IsLocal M N B) (h : IsLocal L M A) :
    IsLocal L N (B * A) := by
  let O := (N.prod L).prod M
  have h1 : O.Pure (fun i => B i.1.1 i.2) :=
    h'.raw.pull (M := O) (f := fun i => (i.1.1, i.2)) fun _ _ _ r => ⟨r.1.1, r.2⟩
  have h2 : O.Pure (fun i => A i.2 i.1.2) :=
    h.raw.pull (M := O) (f := fun i => (i.2, i.1.2)) fun _ _ _ r => ⟨r.2, r.1.2⟩
  exact (h1.mul h2).contract

end IsLocal

lemma mv_diagonal [Finite X] [DecidableEq X] (d T : X → K) :
    mv (Matrix.diagonal d) T = fun x => d x * T x := by
  let := Fintype.ofFinite X
  ext; simp [mv_apply, Matrix.diagonal_apply]

lemma Tariff.feeOp_diagonal [Finite X] [DecidableEq X] (C : Tariff K)
    {d : X → K} {c} (h : ∀ x, C.scalar (d x) ≤ c) :
    C.feeOp (Matrix.diagonal d) ≤ c := by
  have hz {i j} (h : Matrix.diagonal d i j ≠ 0) : i = j :=
    by_contra fun e => h (by simp [e])
  refine C.feeOp_sparse (A := Matrix.diagonal d) (fun _ _ _ i j => (hz i).symm.trans (hz j))
    (fun _ _ _ i j => (hz i).trans (hz j).symm) ?_
  intro y x; rw [Matrix.diagonal_apply]; split
  · exact h _
  · simp

lemma box_pure [Finite X] {B : Set X} (h : Box L.view B) :
    L.Pure (B.indicator (fun _ => (1 : K))) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa using L.pure_const (0 : K)
  let P a x := ∃ y ∈ B, L.rel a x y
  refine ⟨L.finite_supp.toFinset, 1, fun a x => if P a x then 1 else 0, ?_, ?_⟩
  · intro a x y e
    have he : P a x ↔ P a y := exists_congr fun _ => and_congr_right' (Iff.intro
      (L.trans (L.symm e)) (L.trans e))
    simp only [he]
  · intro x
    rw [one_mul]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact (Finset.prod_eq_one fun _ _ => ite_eq_left ⟨x, hx, L.refl ..⟩).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨a, ha⟩ : ∃ a, ¬ P a x := not_forall.mp (mt (h x) hx)
      have ham : a ∈ L.supp := ⟨x, x₀, fun e => ha ⟨x₀, hx₀, e⟩⟩
      exact (Finset.prod_eq_zero (L.finite_supp.mem_toFinset.mpr ham) (ite_eq_right ha)).symm

/-- A matching. Extend sitewise via the box hull; still row and column sparse. -/
lemma match_local [Finite X] [Finite Y] [DecidableEq Y] (f : Z → X) (g : Z → Y) (s : Set Z)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ a, L.rel a (f i) (f j) ↔ M.rel a (g i) (g j))
    (C : Tariff K) :
    ∃ A : Matrix Y X K, IsLocal L M A ∧ C.feeOp A ≤ 0 ∧
      ∀ i ∈ s, ∀ y, A y (f i) = if g i = y then 1 else 0 := by
  let B : Set (Y × X) := {p | ∀ a, ∃ i ∈ s, M.rel a p.1 (g i) ∧ L.rel a p.2 (f i)}
  have hb : Box (M.prod L).view B := by
    intro p hp a
    obtain ⟨q, hq, h1, h2⟩ := hp a
    obtain ⟨i, hi, u, v⟩ := hq a
    exact ⟨i, hi, M.trans h1 u, L.trans h2 v⟩
  let A : Matrix Y X K := Matrix.of fun y x => B.indicator (fun _ => 1) (y, x)
  have hz {y x} (hn : A y x ≠ 0) : (y, x) ∈ B :=
    by_contra fun n => hn (Set.indicator_of_notMem n (fun _ => (1 : K)))
  have hc {y z x} (u : (y, x) ∈ B) (v : (z, x) ∈ B) : y = z := by
    refine M.separate fun a => ?_
    obtain ⟨i, hi, u1, u2⟩ := u a
    obtain ⟨j, hj, v1, v2⟩ := v a
    exact M.trans u1 (M.trans ((h i hi j hj a).mp (L.trans (L.symm u2) v2)) (M.symm v1))
  refine ⟨A, box_pure (K := K) hb, C.feeOp_sparse (A := A) ?_
    (fun _ _ _ u v => hc (hz u) (hz v)) ?_, ?_⟩
  · intro y x z u v
    refine L.separate fun a => ?_
    obtain ⟨i, hi, u1, u2⟩ := hz u a
    obtain ⟨j, hj, v1, v2⟩ := hz v a
    exact L.trans u2 (L.trans ((h i hi j hj a).mpr (M.trans (M.symm u1) v1)) (L.symm v2))
  · intro y x; simp only [A, Matrix.of_apply, Set.indicator]; split <;> simp
  · intro i hi y
    have u : (g i, f i) ∈ B := fun a => ⟨i, hi, M.refl .., L.refl ..⟩
    split
    · subst y; exact Set.indicator_of_mem u (fun _ => (1 : K))
    · rename_i e; exact by_contra fun hn => e (hc u (hz hn))

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Book -/
/-!
# Unbundled rules

We often construct prices in stages. Separate pricing itself (`Book`),
basic `Rules`, and direct sum law (`Direct`).
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View IsBlock soft)
open scoped Classical

variable {E K X Y : Type}

/-- Bare pricing data. -/
structure Book (E K : Type) where
  val {X : Type} [Finite X] (L : Layout E X) (T : X → K) : WithBot ℝ

lemma Book.ext {p q : Book E K}
    (h : ∀ {X : Type} [Finite X] (L : Layout E X) (T : X → K), p.val L T = q.val L T) : p = q := by
  have : @p.val = @q.val := by funext X _ L T; exact h L T
  cases p; cases q; congr

/-- Quote in ℝ (dummy zero for bottom). -/
def Book.real (p : Book E K) [Finite X] (L : Layout E X) (T) := (p.val L T).unbotD 0

/-- Quote for sparse tensor. -/
def Book.vval [Field K] (p : Book E K) [Finite X] (V : View E X) (T) :=
  p.val V.layout (V.expand T)

/-- Pull back by site map. -/
def Book.map {E' : Type} (p : Book E K) (f : E' → E) : Book E' K where
  val L T := p.val (L.map f) T

variable [Field K] [NormedAddCommGroup E]

/-- All rules except direct sum. -/
structure Rules (C : Tariff K) (p : Book E K) : Prop where
  val_eq_bot {X : Type} [Finite X] {L : Layout E X} {T : X → K} : p.val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    p.val (L.prod M) (tmul T U) = p.val L T + p.val M U
  val_smul {X : Type} [Finite X] (L : Layout E X) (a : K) (T) :
    p.val L (a • T) = C.scalar a + p.val L T
  val_mv {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y}
      {A : Matrix Y X K} (h : IsLocal L M A) (T) :
    p.val M (mv A T) ≤ p.val L T + C.feeOp A
  move {X Y : Type} [Finite X] [Finite Y] (L : Layout E Y) (a b : E) (T) :
    p.val ((Layout.atom b X).prod L) T ≤
      p.val ((Layout.atom a X).prod L) T + ↑(dist a b * Real.log (Nat.card X))

variable {C : Tariff K}

section Price
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Direct sum rule. -/
structure Direct (C : Tariff K) (p : Book E K) : Prop where
  rule {X I : Type} [Finite X] [Fintype I] {s : Finset E} {L : Layout E X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    p.val L (∑ i, T i) = soft (width s + C.c) (fun i => p.val L (T i))

/-- Bundle back up. -/
def Rules.price {p : Book E K} (h : Rules C p) (d : Direct C p) : Price E C where
  val := p.val
  val_eq_bot := h.val_eq_bot
  val_tmul := h.val_tmul
  val_smul := h.val_smul
  val_mv ha T := by rw [← Tariff.feeOp]; exact h.val_mv ha T
  direct := d.rule
  move := h.move

/-- Forget rules. -/
def Price.book (P : Price E C) : Book E K := ⟨P.val⟩

lemma Price.rules (P : Price E C) : Rules C P.book where
  val_eq_bot := P.val_eq_bot
  val_tmul := P.val_tmul
  val_smul := P.val_smul
  val_mv ha T := by rw [Tariff.feeOp]; exact P.val_mv ha T
  move := P.move

lemma Price.direct_book (P : Price E C) : Direct C P.book := ⟨P.direct⟩

@[simp] lemma Price.book_val (P : Price E C) [Finite X] (L : Layout E X) (T) :
    P.book.val L T = P.val L T := rfl

@[simp] lemma Price.book_real (P : Price E C) [Finite X] (L : Layout E X) (T) :
    P.book.real L T = P.real L T := rfl

@[simp] lemma Price.book_vval (P : Price E C) [Finite X] (V : View E X) (T) :
    P.book.vval V T = P.vval V T := rfl

end Price

variable [Finite X] [Finite Y]

lemma log_natCard_nonneg (I : Type) : 0 ≤ Real.log (Nat.card I) := by
  by_cases h : Nat.card I = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

/-- Just charge mass, ignoring geometry. -/
def Tariff.massBook (C : Tariff K) (E : Type) : Book E K where
  val _ T := C.mass T

lemma Tariff.massRules (C : Tariff K) (E : Type) [NormedAddCommGroup E] :
    Rules C (C.massBook E) where
  val_eq_bot := C.mass_eq_bot
  val_tmul _ _ := C.mass_tmul
  val_smul _ := C.mass_smul
  val_mv _ T := C.mass_mv _ T
  move _ _ _ _ := le_add_of_nonneg_right
    (WithBot.coe_nonneg.mpr (mul_nonneg dist_nonneg (log_natCard_nonneg _)))

namespace Rules

variable {p : Book E K} (h : Rules C p)

include h

lemma map {F : Type} [NormedAddCommGroup F] {f : F → E}
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) : Rules C (p.map f) where
  val_eq_bot := h.val_eq_bot
  val_tmul _ _ _ _ := by simp only [Book.map, Layout.map_prod, h.val_tmul]
  val_smul _ := h.val_smul _
  val_mv ha := h.val_mv (ha.map f)
  move _ _ _ _ := by
    simp only [Book.map, Layout.map_prod, Layout.map_atom]
    exact (h.move ..).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_right (hf ..) (log_natCard_nonneg _))))

lemma val_zero (L : Layout E X) : p.val L 0 = ⊥ := h.val_eq_bot.mpr rfl

lemma val_ne (L : Layout E X) {T} (hT : T ≠ 0) : p.val L T ≠ ⊥ :=
  mt h.val_eq_bot.mp hT

lemma coe_real (L : Layout E X) {T} (hT : T ≠ 0) : ↑(p.real L T) = p.val L T := by
  rw [Book.real]
  cases e : p.val L T with
  | bot => exact (h.val_ne L hT e).elim
  | coe _ => rfl

lemma real_zero (L : Layout E X) : p.real L 0 = 0 := by rw [Book.real, h.val_zero]; rfl

lemma mono_mv {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K}
    (hA : IsLocal L M A) (ha : C.feeOp A ≤ 0) (T) :
    p.val M (mv A T) ≤ p.val L T :=
  (h.val_mv hA T).trans (add_le_of_nonpos_right ha)

end Rules

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Core.View -/
/-!
# Sparse view values

Sparse tensors are priced via expansion onto a layout. Invariance under
sitewise matching (including zero padding/reindexing and pushing along
a map preserving site information on support).
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K X Y Z : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y] [Finite Z]

namespace Rules

variable (h : Rules C p)
include h

private lemma match_le {L : Layout E X} {M : Layout E Y} {f : Z → X} {g : Z → Y}
    {T : Z → K} (r : ∀ i, T i ≠ 0 → ∀ j, T j ≠ 0 → ∀ a,
      L.rel a (f i) (f j) ↔ M.rel a (g i) (g j)) :
    p.val M (View.push g T) ≤ p.val L (View.push f T) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  obtain ⟨A, hA, ha, e⟩ := match_local f g (Function.support T) r C
  have hm : View.push g T = mv A (View.push f T) := by
    ext y
    rw [View.push_apply, mv_apply, Finset.sum_congr rfl (fun x _ => mul_comm (A y x) _),
      View.sum_push_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h0 : T z = 0
    · simp [h0]
    · simp [e z h0]
  rw [hm]
  exact h.mono_mv hA ha _

lemma val_match {L : Layout E X} {M : Layout E Y} {f : Z → X} {g : Z → Y}
    {T : Z → K} (r : ∀ i, T i ≠ 0 → ∀ j, T j ≠ 0 → ∀ a,
      L.rel a (f i) (f j) ↔ M.rel a (g i) (g j)) :
    p.val L (View.push f T) = p.val M (View.push g T) :=
  le_antisymm (h.match_le fun i hi j hj a => (r i hi j hj a).symm) (h.match_le r)

lemma vval_encode (f : X → Y) {V : View E X} {M : Layout E Y}
    (r : ∀ a x y, V.rel a x y ↔ M.rel a (f x) (f y)) (T) :
    p.vval V T = p.val M (View.push f T) :=
  h.val_match fun _ _ _ _ _ => (V.rel_layout_encode ..).trans (r ..)

lemma vval_view (L : Layout E X) (T) : p.vval L.view T = p.val L T := by
  rw [h.vval_encode (M := L) id (fun _ _ _ => Iff.rfl), View.push_id]

lemma vval_push {V : View E X} {W : View E Y} {f : X → Y} {T : X → K}
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a (f x) (f y)) :
    p.vval V T = p.vval W (View.push f T) := by
  unfold Book.vval View.expand
  rw [View.push_push]
  exact h.val_match fun x hx y hy a => by
    simp only [Function.comp_apply, View.rel_layout_encode, r x hx y hy]

lemma vval_comap (W : View E Y) (f : X → Y) (T) :
    p.vval (W.comap f) T = p.vval W (View.push f T) :=
  h.vval_push fun _ _ _ _ _ => Iff.rfl

lemma vval_congr {V W : View E X} {T : X → K}
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a x y) :
    p.vval V T = p.vval W T := by
  rw [h.vval_push (W := W) (f := id) r, View.push_id]

lemma vval_embed {V : View E X} {W : View E Y} {T : X → K} {U : Y → K}
    (f : X → Y) (hf : Function.Injective f)
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a (f x) (f y))
    (hm : ∀ x, T x = U (f x)) (hc : ∀ y, U y ≠ 0 → ∃ x, f x = y) :
    p.vval V T = p.vval W U := by
  rw [h.vval_push r]
  congr 1; ext y
  by_cases he : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := he
    rw [View.push_injective _ hf, hm]
  · rw [View.push_of_notMem _ _ he]
    exact (by_contra fun hn => he (hc y (Ne.symm hn)))

lemma vval_iso {V : View E X} {W : View E Y} {T : X → K} {U : Y → K}
    (f : X ≃ Y)
    (r : ∀ a x y, V.rel a x y ↔ W.rel a (f x) (f y))
    (hm : ∀ x, T x = U (f x)) :
    p.vval V T = p.vval W U :=
  h.vval_embed f f.injective (fun _ _ _ _ _ => r ..) hm fun y _ => f.surjective y

lemma val_iso {L : Layout E X} {M : Layout E Y} {T : X → K} {U : Y → K}
    (f : X ≃ Y)
    (r : ∀ a x y, L.rel a x y ↔ M.rel a (f x) (f y))
    (hm : ∀ x, T x = U (f x)) :
    p.val L T = p.val M U := by
  rw [← h.vval_view, ← h.vval_view]
  exact h.vval_iso f r hm

lemma vval_tmul (V : View E X) (W : View E Y) (T U) :
    p.vval (V.prod W) (tmul T U) = p.vval V T + p.vval W U := by
  rw [h.vval_encode (M := V.layout.prod W.layout) (Prod.map V.encode W.encode),
    View.push_tmul, h.val_tmul]
  · rfl
  · simp

lemma vval_smul (V : View E X) (a) (T) :
    p.vval V (a • T) = C.scalar a + p.vval V T := by
  rw [Book.vval, View.expand_smul, h.val_smul]; rfl

lemma vval_zero (V : View E X) : p.vval V 0 = ⊥ := by
  rw [Book.vval, View.expand_zero, h.val_zero]

lemma vval_eq_bot {V : View E X} (hv : V.Separates) {T} : p.vval V T = ⊥ ↔ T = 0 := by
  rw [Book.vval, h.val_eq_bot, hv.expand_eq_zero]

lemma vval_ne {V : View E X} (hv : V.Separates) {T} (hT : T ≠ 0) : p.vval V T ≠ ⊥ :=
  mt (h.vval_eq_bot hv).mp hT

lemma vval_map {F : Type} (f : F → E) (V : View F X) (T) :
    p.vval (V.map f) T = (p.map f).vval V T :=
  h.vval_encode (M := V.layout.map f) V.encode (by simp) T

lemma vval_subsingleton [Unique X] (V : View E X) (T) :
    p.vval V T = C.scalar (T default) := by
  have vs : V.Separates := fun _ _ _ => Subsingleton.elim ..
  have hu : p.vval V 1 = 0 := by
    have hm := h.vval_tmul V V 1 1
    have he : p.vval (V.prod V) (tmul (1 : X → K) 1) = p.vval V 1 := by
      apply h.vval_iso (Equiv.prodUnique _ _)
      · intro a x y; rw [Subsingleton.elim x y]; exact iff_of_true (View.refl ..) (View.refl ..)
      · simp
    rw [he] at hm
    exact (WithBot.add_left_inj (h.vval_ne vs one_ne_zero)).mp (hm.symm.trans (add_zero _).symm)
  have ht : T default • (1 : X → K) = T := by ext x; simp [Unique.eq_default x]
  calc
    _ = p.vval V (T default • 1) := by rw [ht]
    _ = _ := by rw [h.vval_smul, hu, add_zero]

lemma vval_single [DecidableEq X] (V : View E X) (x : X) (a : K) :
    p.vval V (Pi.single x a) = C.scalar a := by
  symm
  rw [← h.vval_subsingleton (⊥ : View E Unit) (fun _ => a)]
  refine h.vval_embed (fun _ => x) (fun _ _ _ => rfl) (by simp) (by simp) ?_
  intro y hy
  simp only [Pi.single_apply] at hy
  split at hy
  · exact ⟨(), by symm; assumption⟩
  · contradiction

lemma val_single [DecidableEq X] (L : Layout E X) (x : X) (a : K) :
    p.val L (Pi.single x a) = C.scalar a := by
  rw [← h.vval_view, h.vval_single]

end Rules

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Times -/
/-!
# Many products

Many-factor multiplicativity (adapting `ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.Price.Basic`).
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [Field K] {p : Book E K} {I X : Type}
variable [Finite X]

/-- Multiplicativity and local reindexing invariance. -/
structure Times (p : Book E K) : Prop where
  val_iso {X Y : Type} [Finite X] [Finite Y]
      {L : Layout E X} {M : Layout E Y} {T : X → K} {U : Y → K} (f : X ≃ Y)
      (r : ∀ a x y, L.rel a x y ↔ M.rel a (f x) (f y))
      (hm : ∀ x, T x = U (f x)) : p.val L T = p.val M U
  val_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    p.val (L.prod M) (tmul T U) = p.val L T + p.val M U
  one {X : Type} [Finite X] [Unique X] (L : Layout E X) : p.val L 1 = 0

namespace Times

variable (h : Times p)
include h

-- As in ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout E (A i)) (T) :
    p.val (Layout.pi L) (tpi T) = ∑ i, p.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with hem | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty, show tpi T = 1 by ext; simp]
    exact h.one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← h.val_tmul]
  refine h.val_iso (Equiv.piSplitAt i A) ?_
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
  refine fun a x y => ⟨fun r => ⟨r i, fun j => r j⟩, fun r j => ?_⟩
  by_cases e : j = i
  · subst j; exact r.1
  · exact r.2 ⟨j, e⟩
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma val_tpow (L : Layout E X) (T) (n : ℕ) :
    p.val (L.pow n) (tpow T n) = n • p.val L T := by
  simp [Layout.pow, tpow, h.val_tpi]

end Times

variable [NormedAddCommGroup E] {C : Tariff K}
variable [Fintype I] {A : I → Type} [∀ i, Finite (A i)]

namespace Rules

variable (h : Rules C p)
include h

lemma times : Times p where
  val_iso := h.val_iso
  val_tmul := h.val_tmul
  one _ := by rw [← h.vval_view, h.vval_subsingleton, Pi.one_apply, C.scalar_one]

lemma val_tpi (L : ∀ i, Layout E (A i)) (T) :
    p.val (Layout.pi L) (tpi T) = ∑ i, p.val (L i) (T i) :=
  h.times.val_tpi ..

lemma val_tpow (L : Layout E X) (T) (n : ℕ) :
    p.val (L.pow n) (tpow T n) = n • p.val L T :=
  h.times.val_tpow ..

lemma vval_pi (V : ∀ i, View E (A i)) (T) :
    p.vval (View.pi V) (tpi T) = ∑ i, p.vval (V i) (T i) := by
  rw [h.vval_encode (M := Layout.pi fun i => (V i).layout)
      (fun x i => (V i).encode (x i)) (by simp),
    View.push_tpi (fun i => (V i).encode), h.val_tpi]
  rfl

lemma vval_pow (V : View E X) (T) (n : ℕ) :
    p.vval (V.pow n) (tpow T n) = n • p.vval V T := by
  simp [View.pow, tpow, h.vval_pi]

lemma real_tmul {Y : Type} [Finite Y] (L : Layout E X) (M : Layout E Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    p.real (L.prod M) (tmul T U) = p.real L T + p.real M U := by
  apply WithBot.coe_injective
  rw [WithBot.coe_add, h.coe_real _ (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero hT hU),
    h.coe_real _ hT, h.coe_real _ hU, h.val_tmul]

lemma real_tpi (L : ∀ i, Layout E (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    p.real (Layout.pi L) (tpi T) = ∑ i, p.real (L i) (T i) := by
  apply WithBot.coe_injective
  rw [WithBot.coe_sum, h.coe_real _ (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.tpi_ne_zero hT), h.val_tpi]
  exact Finset.sum_congr rfl fun i _ => (h.coe_real _ (hT i)).symm

end Rules

lemma Tariff.mass_pi (C : Tariff K) (T : ∀ i, A i → K) :
    C.mass (tpi T) = ∑ i, C.mass (T i) :=
  (C.massRules ℝ).val_tpi (fun _ => Layout.atom 0 _) T

lemma Tariff.mass_pow (C : Tariff K) (T : X → K) (n : ℕ) :
    C.mass (tpow T n) = n • C.mass T :=
  (C.massRules ℝ).val_tpow (Layout.atom 0 _) T n

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Project -/
/-!
# Projections and atoms

Boxes give cheap projections; lower bound by charge of any entry.
Tensors on one site, in fact all pure tensors, cost at most mass.
For one site and full tariff derive matching lower bound by norming.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

section Box

variable {S X Y : Type} {V : View S X} {W : View S Y} {A B : Set X}

/-- Box hull. -/
def hull (V : View S X) (A : Set X) : Set X :=
  {x | ∀ a, ∃ y ∈ A, V.rel a x y}

lemma subset_hull (V : View S X) (A : Set X) : A ⊆ hull V A :=
  fun x hx _ => ⟨x, hx, V.refl ..⟩

lemma box_hull (V : View S X) (A : Set X) : Box V (hull V A) := by
  intro x hx a
  obtain ⟨y, hy, hxy⟩ := hx a
  obtain ⟨z, hz, hyz⟩ := hy a
  exact ⟨z, hz, V.trans hxy hyz⟩

lemma Box.hull_subset (h : Box V B) (hab : A ⊆ B) : hull V A ⊆ B :=
  fun x hx => h x fun a => (hx a).imp fun _ => And.imp_left (@hab _)

lemma box_univ (V : View S X) : Box V Set.univ :=
  fun x _ => Set.mem_univ x

lemma Box.inter (h : Box V A) (k : Box V B) : Box V (A ∩ B) :=
  fun _ hx => ⟨h.hull_subset Set.inter_subset_left hx, k.hull_subset Set.inter_subset_right hx⟩

lemma Box.pull (h : Box V B) {f : Y → X} (hf : V.comap f ≤ W) : Box W (f ⁻¹' B) := by
  intro x hx
  refine h (f x) fun a => ?_
  obtain ⟨y, hy, hxy⟩ := hx a
  exact ⟨f y, hy, hf hxy⟩

lemma Box.extend (h : Box V B) {f : X → Y} (hf : V ≤ W.comap f) :
    ∃ D, Box W D ∧ B = f ⁻¹' D := by
  refine ⟨_, box_hull W (f '' B), Set.Subset.antisymm
    (fun x hx => subset_hull W _ (Set.mem_image_of_mem f hx)) (fun x hx => h x (fun a => ?_))⟩
  change f x ∈ hull W (f '' B) at hx
  obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hx a
  exact ⟨y, hy, hf hxy⟩

lemma box_singleton (hv : V.Separates) (x : X) : Box V {x} := by
  intro y hy
  apply hv
  intro a
  obtain ⟨z, hz, hyz⟩ := hy a
  rwa [← Set.mem_singleton_iff.mp hz]

lemma box_at (a : S) (h : ∀ x y, V.rel a x y → y ∈ A → x ∈ A) : Box V A := by
  intro x hx
  obtain ⟨y, hy, e⟩ := hx a
  exact h _ _ e hy

lemma box_has {Z : Type*} {a : S} {f : X → Z} (h : V.Has a f) (b : Set Z) :
    Box V (f ⁻¹' b) :=
  box_at a fun _ _ e => by simp [h e]

lemma box_fiber {Z : Type*} {a : S} {f : X → Z} (h : V.Has a f) (z : Z) :
    Box V {x | f x = z} :=
  box_has h {z}

end Box

variable {E K X Y : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X]

lemma push_indicator (f : X → Y) (B : Set Y) (T : X → K) :
    View.push f ((f ⁻¹' B).indicator T) = B.indicator (View.push f T) := by
  let := Fintype.ofFinite X
  ext y
  by_cases h : y ∈ B
  · rw [Set.indicator_of_mem h, View.push_apply, View.push_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases e : f x = y
    · simp [e, h]
    · simp [e]
  · rw [Set.indicator_of_notMem h, View.push_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases e : f x = y
    · rw [ite_eq_left e, Set.indicator_of_notMem (by simpa [e] using h)]
    · simp [e]

namespace Rules

variable (h : Rules C p)
include h

lemma val_mul {L : Layout E X} {d : X → K} (hd : L.Pure d)
    {c} (he : ∀ x, C.scalar (d x) ≤ c) (T : X → K) :
    p.val L (fun x => d x * T x) ≤ p.val L T + c := by
  rw [← mv_diagonal]
  exact (h.val_mv (.diagonal hd) T).trans (add_le_add le_rfl (C.feeOp_diagonal he))

lemma project {L : Layout E X} {B : Set X} (hb : Box L.view B) (T) :
    p.val L (B.indicator T) ≤ p.val L T := by
  rw [show B.indicator T = fun x => B.indicator (fun _ => (1 : K)) x * T x by
    ext; simp [Set.indicator]]
  apply (h.val_mul (box_pure hb) (c := 0) _ T).trans (add_zero _).le
  intro x; simp only [Set.indicator]; split <;> simp

lemma vproject {V : View E X} {B : Set X} (hb : Box V B) (T) :
    p.vval V (B.indicator T) ≤ p.vval V T := by
  obtain ⟨D, hd, rfl⟩ := hb.extend (W := V.layout.view) (f := V.encode)
    (fun _ _ _ e => (V.rel_layout_encode ..).mp e)
  unfold Book.vval View.expand
  rw [push_indicator]
  exact h.project hd _

lemma ventry {V : View E X} (hv : V.Separates) (T : X → K) (x) :
    C.scalar (T x) ≤ p.vval V T := by
  have eq : ({x} : Set X).indicator T = Pi.single x (T x) := by
    ext y
    by_cases e : y = x <;> simp [e]
  simpa only [eq, h.vval_single] using h.vproject (box_singleton hv x) T

lemma entry (L : Layout E X) (T : X → K) (x) : C.scalar (T x) ≤ p.val L T := by
  rw [← h.vval_view]
  exact h.ventry L.separates_view ..

lemma pure_upper {L : Layout E X} {T : X → K} (hT : L.Pure T) :
    p.val L T ≤ C.mass T := by
  let M := Layout.subsingle E Unit
  let A : Matrix X Unit K := Matrix.of fun x _ => T x
  have ha : IsLocal M L A := hT.pull (L.local_fst M)
  have e : mv A 1 = T := by ext; simp [mv_apply, A]
  have g := h.val_mv ha 1
  rw [e, h.times.one, zero_add] at g
  exact g.trans ((C.feeOp_bound _).trans (C.mass_equiv (Equiv.prodUnique X Unit) T).le)

lemma atom_upper (a : E) (T : X → K) : p.val (Layout.atom a X) T ≤ C.mass T :=
  h.pure_upper (Layout.at_atom a T).pure

lemma atom [C.Full] (a : E) (T : X → K) : p.val (Layout.atom a X) T = C.mass T := by
  apply le_antisymm (h.atom_upper ..)
  by_cases ht : T = 0
  · simp [ht]
  obtain ⟨U, hu, he⟩ := C.exists_norming ht
  let A : Matrix Unit X K := Matrix.of fun _ x => U x
  have hf : C.feeOp A ≤ C.mass U :=
    C.feeOp_rows (fun _ _ _ _ _ => rfl) fun _ => le_rfl
  apply (WithBot.add_le_add_iff_left (show C.mass U ≠ ⊥ by simpa)).mp
  rw [he, add_comm]
  exact (h.entry (Layout.atom a Unit) (mv A T) ()).trans
    ((h.val_mv (.atom ..) T).trans (add_le_add le_rfl hf))

lemma vatom [C.Full] (a : E) (T : X → K) : p.vval (View.atom a X) T = C.mass T := by
  rw [← Layout.view_atom, h.vval_view, h.atom]

end Rules

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Move -/
/-!
# Changes of information including movement

Costs robust to arbitrary additional information add when merging
signals. Apply to movement, erasure and (in nonarch case) monotonicity.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical Kronecker

variable {E K X Y Z : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y]

/-- Cost for changing information, allowing arbitrary other information. -/
def Change (p : Book E K) (V W : View E X) (c : ℝ) : Prop :=
  ∀ (B : View E X) (T : X → K),
    p.vval (W ⊔ B) T ≤ p.vval (V ⊔ B) T + ↑c

namespace Change

variable {V W V' W' : View E X} {c c' : ℝ}
omit [NormedAddCommGroup E]

lemma bound (h : Change p V W c) (T) : p.vval W T ≤ p.vval V T + ↑c := by simpa using h ⊥ T

lemma refl (p : Book E K) (V : View E X) : Change p V V 0 := fun _ _ => by simp

lemma sup (h : Change p V W c) (h' : Change p V' W' c') :
    Change p (V ⊔ V') (W ⊔ W') (c + c') := by
  intro B T
  rw [WithBot.coe_add, ← add_assoc, sup_assoc V]
  refine le_trans ?_ (add_le_add (h _ T) le_rfl)
  rw [sup_assoc W, sup_left_comm W W', sup_left_comm W V']
  exact h' ..

lemma finset_sup {I : Type} (s : Finset I) (v w : I → View E X) (r : I → ℝ)
    (h : ∀ i ∈ s, Change p (v i) (w i) (r i)) :
    Change p (s.sup v) (s.sup w) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using refl p ⊥
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    exact (h i (by simp)).sup (ih (fun j hj => h j (by simp [hj])))

end Change

lemma mv_push [DecidableEq Z] (f : X → Y) (g : X → Z) (A : Matrix Z Y K) (T : X → K)
    (h : ∀ x z, A z (f x) = if g x = z then 1 else 0) :
    mv A (View.push f T) = View.push g T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext z
  rw [mv_apply, Finset.sum_congr rfl (fun y _ => mul_comm (A z y) _), View.sum_push_mul,
    View.push_apply]
  simp [h]

lemma Tariff.mass_one_bound (C : Tariff K) :
    C.mass (1 : X → K) ≤ ↑(C.c * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  cases isEmpty_or_nonempty X with
  | inl => simp [mass_eq]
  | inr => simp [mass_eq, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]

namespace Rules

variable (h : Rules C p)
include h

lemma change_copy (a b : E) (f : X → Y) :
    Change p (View.copy a f) (View.copy b f) (dist a b * Real.log (Nat.card Y)) := by
  intro B T
  have e d : p.vval (View.copy d f ⊔ B) T = p.val ((Layout.atom d Y).prod B.layout)
      (View.push (fun x => (f x, B.encode x)) T) :=
    h.vval_encode _ (by simp) T
  rw [e, e]; exact h.move ..

lemma drop_copy (a : E) (f : X → Y) :
    Change p (View.copy a f) ⊥ (C.c * Real.log (Nat.card Y)) := by
  intro B T
  rw [bot_sup_eq]
  let A : Matrix Unit Y K := Matrix.of fun _ _ => 1
  let A' := A ⊗ₖ (1 : Matrix B.Space B.Space K)
  have ha : IsLocal ((Layout.atom a Y).prod B.layout)
      ((Layout.atom a Unit).prod B.layout) A' :=
    (IsLocal.atom a A).kron (.one _)
  have hc : C.feeOp A' ≤ ↑(C.c * Real.log (Nat.card Y)) :=
    (C.feeOp_kron_one A).trans (C.feeOp_rows (fun _ _ _ _ _ => rfl) fun _ => C.mass_one_bound)
  rw [h.vval_encode (V := B) (M := (Layout.atom a Unit).prod B.layout)
      (fun x => ((), B.encode x)) (by simp),
    h.vval_encode (M := (Layout.atom a Y).prod B.layout) (fun x => (f x, B.encode x))
      (by simp),
    ← mv_push (fun x => (f x, B.encode x)) _ A']
  · exact (h.val_mv ha _).trans (add_le_add le_rfl hc)
  · rintro x ⟨⟨⟩, z⟩; simp [A', A, Matrix.one_apply, eq_comm]

lemma drop_copies (s : Finset E) (f : X → Y) :
    Change p (View.copies s f) ⊥ (s.card * C.c * Real.log (Nat.card Y)) := by
  rw [View.copies_eq_sup, mul_assoc]
  simpa using Change.finset_sup s _ _ _ (fun a _ => h.drop_copy a f)

end Rules

variable {S : Type}

/-- Log leg alphabet size at one site. -/
def logLeg (V : View S X) (a : S) : ℝ :=
  Real.log (Nat.card (Quotient (V.setoid a)))

/-- Distance-times-log-alphabet movement charge. -/
def freight (V : View S X) (f g : S → E) : ℝ :=
  ∑ a ∈ V.finite_supp.toFinset, dist (f a) (g a) * logLeg V a

omit [Finite X] in
lemma freight_continuous (V : View S X) :
    Continuous (fun fg : (S → E) × (S → E) => freight V fg.1 fg.2) := by
  unfold freight; fun_prop

omit [Finite X] in
lemma freight_comm (V : View S X) (f g : S → E) : freight V f g = freight V g f := by
  unfold freight; exact Finset.sum_congr rfl fun _ _ => by rw [dist_comm]

omit [Finite X] in
lemma freight_self (V : View S X) (f : S → E) : freight V f f = 0 := by simp [freight]

omit [NormedAddCommGroup E] [Finite X] in
lemma map_signals (V : View S X) (f : S → E) :
    V.map f = V.finite_supp.toFinset.sup (fun a => View.copy (f a) (Quotient.mk (V.setoid a))) := by
  refine View.ext fun b x y => ?_
  rw [View.rel_map, View.rel_finset_sup]
  exact ⟨fun h a _ e => Quotient.sound (h a e.symm), fun h a e => by
    by_cases ha : a ∈ V.supp
    · exact Quotient.exact (h a (V.finite_supp.mem_toFinset.mpr ha) e.symm)
    · exact V.rel_of_notMem ha ..⟩

namespace Rules

variable (h : Rules C p)
include h

lemma change_map (V : View S X) (f g : S → E) :
    Change p (V.map f) (V.map g) (freight V f g) := by
  rw [map_signals V f, map_signals V g]
  unfold freight logLeg
  exact Change.finset_sup _ _ _ _ (fun a _ => h.change_copy _ _ _)

lemma vmove (V : View S X) (f g : S → E) (T) :
    p.vval (V.map g) T ≤ p.vval (V.map f) T + ↑(freight V f g) :=
  (h.change_map V f g).bound _

lemma map_move (L : Layout S X) (f g : S → E) (T) :
    p.val (L.map g) T ≤ p.val (L.map f) T + ↑(freight L.view f g) := by
  rw [← h.vval_view, ← h.vval_view]; exact h.vmove L.view f g T

lemma upper (L : Layout E X) (T) :
    p.val L T ≤ C.mass T + ↑(freight L.view (fun _ => 0) id) := by
  have hm := h.map_move L (fun _ => 0) id T
  have e : L.map (fun _ => 0) = Layout.atom (0 : E) X := by
    refine Layout.ext fun a x y => ?_
    exact ⟨fun r e => L.separate (fun _ => r _ e.symm), fun r _ e =>
      (r e.symm).symm ▸ L.refl ..⟩
  rw [Layout.map_id, e] at hm
  exact hm.trans (add_le_add (h.atom_upper ..) le_rfl)

lemma ultra_drop (hc : ¬ C.arch) (V : View E X) : Change p V ⊥ 0 := by
  rw [← V.map_id, map_signals]
  have hd (a : E) := h.drop_copy (id a) (Quotient.mk (V.setoid a))
  simpa [C.c_nonarch hc] using Change.finset_sup V.finite_supp.toFinset _ _ _ (fun a _ => hd a)

lemma vmono (hc : ¬ C.arch) {V W : View E X} (hv : V ≤ W) (T) :
    p.vval V T ≤ p.vval W T := by
  simpa [sup_eq_left.mpr hv] using h.ultra_drop hc W V T

end Rules

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Shared -/
/-!
# Shared label slope

GHZ (shared label) quote is the rate times log alphabet size,
by powering and monotonicity. Not yet assuming direct sum rule.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K X Y : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y]

/-- GHZ has an identity label at each site of s. -/
abbrev ghzView (s : Finset E) (X : Type) := View.copies s (id : X → X)

/-- GHZ quote. -/
def Book.ghz (p : Book E K) (s : Finset E) (X : Type) [Finite X] :=
  p.vval (ghzView s X) 1

/-- Rate per log alphabet size. -/
def Book.rate (p : Book E K) (s : Finset E) : ℝ :=
  (p.ghz s Bool).unbotD 0 / Real.log 2

omit [NormedAddCommGroup E] [Finite X] in
lemma ghz_sep {s : Finset E} (hs : s.Nonempty) : (ghzView s X).Separates :=
  fun _ _ r => hs.elim fun a ha => r a ha

namespace Rules

variable (h : Rules C p)
include h

variable {s : Finset E}

lemma ghz_nonneg (hs : s.Nonempty) [Nonempty X] : 0 ≤ p.ghz s X := by
  simpa [Book.ghz] using h.ventry (ghz_sep hs) 1 (Classical.ofNonempty : X)

lemma ghz_mono (hs : s.Nonempty) (hle : Nat.card X ≤ Nat.card Y) :
    p.ghz s X ≤ p.ghz s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
  unfold Book.ghz
  obtain ⟨f⟩ := (Function.Embedding.nonempty_of_card_le hle)
  obtain ⟨a, ha⟩ := hs
  have b := box_has (V := ghzView s Y)
    (View.has_copies ha id) (Set.range f)
  simp only [Set.preimage_id] at b
  apply le_trans _ (h.vproject b 1)
  apply le_of_eq
  apply h.vval_embed f f.injective
  · simp [ghzView]
  · simp
  · exact fun y ne => not_not.mp (fun (hn : y ∉ Set.range f) => ne (Set.indicator_of_notMem hn _))

lemma ghz_pow (s : Finset E) (X : Type) [Finite X] (n : ℕ) :
    p.ghz s (Fin n → X) = n • p.ghz s X := by
  rw [Book.ghz, Book.ghz, ← h.vval_pow]
  congr 1
  · refine View.ext fun _ _ _ => ?_
    simp only [ghzView, View.rel_copies, id_eq, funext_iff, View.rel_pow]
    exact forall_comm
  · ext; simp

lemma compare_ghz (hs : s.Nonempty) [Nonempty X] [Nonempty Y] (m n : ℕ)
    (hle : m * bits X ≤ n * bits Y) :
    m • p.ghz s X ≤ n • p.ghz s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [← h.ghz_pow, ← h.ghz_pow]
  apply h.ghz_mono hs
  have hb : bits (Fin m → X) ≤ bits (Fin n → Y) := by simpa [bits_fun] using hle
  rw [bits_le_iff, rpow_bits] at hb
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact_mod_cast hb

omit h in
private lemma squeeze {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hu : ∀ m n : ℕ, m * c ≤ n → m * x ≤ n * y)
    (hl : ∀ m n : ℕ, (n : ℝ) ≤ m * c → n * y ≤ m * x) :
    x = y * c := by
  by_contra ne
  obtain ⟨m, hm⟩ := exists_nat_gt (y / |x - y * c|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))] at hm
  rw [← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ _), ← abs_mul, lt_abs] at hm
  have hmc := mul_nonneg (Nat.cast_nonneg m) hc
  rcases hm with hm | hm
  · linarith only [hm, hu m _ (Nat.le_ceil _),
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hmc).le hy]
  · linarith only [hm, hl m _ (Nat.floor_le hmc),
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (m * c)).le hy]

lemma ghz_coe (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    ↑((p.ghz s X).unbotD 0) = p.ghz s X := by
  have h0 : 0 ≤ p.ghz s X := h.ghz_nonneg hs
  generalize p.ghz s X = z at *
  cases z with
  | bot => simp at h0
  | coe => rfl

lemma rate_nonneg (hs : s.Nonempty) : 0 ≤ p.rate s := by
  apply div_nonneg _ (Real.log_pos (by norm_num)).le
  rw [← WithBot.coe_nonneg, h.ghz_coe hs]
  exact h.ghz_nonneg hs

lemma ghz_eq (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    p.ghz s X = ↑(p.rate s * Real.log (Nat.card X)) := by
  rw [← h.ghz_coe hs, WithBot.coe_eq_coe, Book.rate, div_mul_eq_mul_div, mul_div_assoc]
  change _ = _ * bits X
  apply squeeze _ (bits_nonneg X)
  · intro m n hn
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← WithBot.coe_le_coe, WithBot.coe_nsmul,
      WithBot.coe_nsmul, h.ghz_coe hs, h.ghz_coe hs]
    exact h.compare_ghz hs _ _ (by simpa)
  · intro m n hn
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← WithBot.coe_le_coe, WithBot.coe_nsmul,
      WithBot.coe_nsmul, h.ghz_coe hs, h.ghz_coe hs]
    exact h.compare_ghz hs _ _ (by simpa)
  · rw [← WithBot.coe_nonneg, h.ghz_coe hs]
    exact h.ghz_nonneg hs

end Rules

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Tag -/
/-!
# Shared tags and disjoint sums

Connect disjoint sums to tagged lists; relabel within tags independently
if tags visible at all occupied sites.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K X : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X]

variable {I J : Type} [Fintype I] [Fintype J]

/-- Price of list tagged by all sites in `s`. -/
def Book.tag (p : Book E K) (s : Finset E) (V : View E X) (T : I → X → K) :=
  p.vval ((ghzView s I).prod V) (Function.uncurry T)

/-- Sitewise disjoint supports (sparse version of `IsBlock`). -/
def DisjointFamily (s : Finset E) (V : View E X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, V.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j

variable {s : Finset E} {V : View E X} {T : I → X → K}

namespace Rules

variable (h : Rules C p)
include h

lemma vval_disjoint (hd : DisjointFamily s V T) :
    p.vval V (∑ i, T i) = p.tag s V T := by
  symm
  rw [Book.tag, h.vval_push (W := V) (f := Prod.snd)]
  · congr 1
    ext x; simp [View.push_snd]
  · exact fun _ hx _ hy a => ⟨fun r => r.2, fun r => ⟨fun ha => hd a ha _ _ _ _ r hx hy, r⟩⟩

lemma vval_tag_le (s : Finset E) (V : View E X) (T : I → X → K) :
    p.vval V (∑ i, T i) ≤ p.tag s V T + ↑(s.card * C.c * Real.log (Nat.card I)) := by
  have b := h.drop_copies s (Prod.fst : I × X → I) (V.comap Prod.snd) (Function.uncurry T)
  rw [bot_sup_eq, h.vval_comap] at b
  rw [show ∑ i, T i = View.push Prod.snd (Function.uncurry T) by ext; simp [View.push_snd]]
  exact b

lemma tag_embed (hs : s.Nonempty) (V : View E X) (T : I → X → K)
    (f : J → I) (hf : Function.Injective f) :
    p.tag s V (T ∘ f) ≤ p.tag s V T := by
  obtain ⟨a, ha⟩ := hs
  have h1 : ((ghzView s I).prod V).Has a Prod.fst :=
    fun _ _ r => r.1 ha
  unfold Book.tag
  apply le_trans _ (h.vproject (box_has h1 (Set.range f)) _)
  apply le_of_eq
  apply h.vval_embed (fun i => (f i.1, i.2))
  · rintro ⟨i, x⟩ ⟨j, y⟩ e; simp_all only [Prod.mk.injEq, hf.eq_iff]
  · simp [ghzView, hf.eq_iff]
  · rintro ⟨i, x⟩; rw [Set.indicator_of_mem (by simp)]; rfl
  · rintro ⟨i, x⟩ ne
    have hi : (i, x) ∈ Prod.fst ⁻¹' Set.range f :=
      by_contra fun hn => ne (Set.indicator_of_notMem hn _)
    obtain ⟨j, hj⟩ := hi
    exact ⟨(j, x), Prod.ext hj rfl⟩

lemma tag_constant (s : Finset E) (V : View E X) (U : X → K) :
    p.tag s V (fun _ : I => U) = p.vval V U + p.ghz s I := by
  rw [Book.tag, add_comm, Book.ghz, ← h.vval_tmul]
  congr 1
  ext; simp [Function.uncurry]

lemma tag_iso (hv : V.supp ⊆ s) {U : I → X → K} (f : I → X ≃ X)
    (hr : ∀ i a x y, V.rel a x y ↔ V.rel a (f i x) (f i y))
    (hm : ∀ i x, T i x = U i (f i x)) :
    p.tag s V T = p.tag s V U := by
  let e : I × X ≃ I × X :=
    { toFun := fun (i, x) => (i, f i x)
      invFun := fun (i, x) => (i, (f i).symm x)
      left_inv := by rintro ⟨i, x⟩; simp
      right_inv := by rintro ⟨i, x⟩; simp }
  refine h.vval_iso e ?_ (fun _ => hm ..)
  rintro a ⟨i, x⟩ ⟨j, y⟩
  refine and_congr_right fun hij => ?_
  by_cases ha : a ∈ V.supp
  · have ej : i = j := hij (hv ha)
    subst j; exact hr ..
  · exact iff_of_true (V.rel_of_notMem ha ..) (V.rel_of_notMem ha ..)

end Rules

omit [Finite X] [NormedAddCommGroup E] [Fintype I] [Fintype J] in
lemma DisjointFamily.restrict (hd : DisjointFamily s V T)
    {f : J → I} (hf : Function.Injective f) :
    DisjointFamily s V (T ∘ f) :=
  fun a ha _ _ _ _ r hx hy => hf (hd a ha _ _ _ _ r hx hy)

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Fold -/
/-!
# Sum assertions

In particular how direct sum rule gives ordinary sum bound by erasing tags.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View IsBlock soft)
open scoped Classical

variable {E K X I : Type} [Field K] {p : Book E K}
variable [Finite X] [Fintype I]

/-- Soft sum upper bound at width w. -/
structure Fold (p : Book E K) (s : Finset E) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  bound {X I : Type} [Finite X] [Fintype I] {L : Layout E X}
      (hL : L.supp ⊆ s) (T : I → X → K) :
    p.val L (∑ i, T i) ≤ soft w (fun i => p.val L (T i))

/-- Cheaper-to-check version with a maximum and log-cardinality penalty. -/
structure Crude (p : Book E K) (s : Finset E) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  bound {X I : Type} [Finite X] [Fintype I] {L : Layout E X}
      (hL : L.supp ⊆ s) (T : I → X → K) {c} (hb : ∀ i, p.val L (T i) ≤ c) :
    p.val L (∑ i, T i) ≤ c + ↑(w * Real.log (Nat.card I))

/-- Equality for disjoint sums. -/
structure Split (p : Book E K) (s : Finset E) (w : ℝ) : Prop where
  direct {X I : Type} [Finite X] [Fintype I] {L : Layout E X}
      (hL : L.supp ⊆ s) {T : I → X → K} (hd : IsBlock s L T) :
    p.val L (∑ i, T i) = soft w (fun i => p.val L (T i))

variable {s : Finset E} {w : ℝ} {V : View E X}

lemma Fold.crude (h : Fold p s w) : Crude p s w :=
  ⟨h.nonneg, fun hl T _ hb => (h.bound hl _).trans (by
    rw [Nat.card_eq_fintype_card]
    exact ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card h.nonneg hb)⟩

lemma Fold.mono (h : Fold p s w) {w' : ℝ} (hw : w ≤ w') : Fold p s w' :=
  ⟨h.nonneg.trans hw, fun hL T => (h.bound hL T).trans (soft_mono_width h.nonneg hw _)⟩

lemma Fold.vbound (h : Fold p s w) (hv : V.supp ⊆ s) (T : I → X → K) :
    p.vval V (∑ i, T i) ≤ soft w (fun i => p.vval V (T i)) := by
  rw [Book.vval, View.expand_sum]
  exact h.bound (V.supp_layout.subset.trans hv) _

lemma Crude.vbound (h : Crude p s w) (hv : V.supp ⊆ s) (T : I → X → K) {c}
    (hb : ∀ i, p.vval V (T i) ≤ c) :
    p.vval V (∑ i, T i) ≤ c + ↑(w * Real.log (Nat.card I)) := by
  rw [Book.vval, View.expand_sum]
  exact h.bound (V.supp_layout.subset.trans hv) _ hb

lemma Split.vdirect (h : Split p s w) (hv : V.supp ⊆ s)
    {T : I → X → K} (hd : DisjointFamily s V T) :
    p.vval V (∑ i, T i) = soft w (fun i => p.vval V (T i)) := by
  rw [Book.vval, View.expand_sum]
  refine h.direct (V.supp_layout.subset.trans hv) ?_
  intro a ha i j x y r hx hy
  obtain ⟨u, rfl, hu⟩ := V.expand_apply_ne_zero hx
  obtain ⟨v, rfl, hv'⟩ := V.expand_apply_ne_zero hy
  exact hd a ha i j _ _ ((V.rel_layout_encode ..).mp r) hu hv'

omit [Finite X] in
lemma sum_bucket (f : X → I) (T : X → K) :
    ∑ i, ({x | f x = i}.indicator T) = T := by
  ext x
  rw [Finset.sum_apply, Fintype.sum_eq_single (f x)]
  · exact Set.indicator_of_mem (by simp) _
  · exact fun i hi => Set.indicator_of_notMem (by simpa using Ne.symm hi) T

lemma Split.fiber (h : Split p s w) (hv : V.supp ⊆ s) {f : X → I}
    (hf : ∀ a ∈ s, V.Has a f) (T : X → K) :
    p.vval V T = soft w (fun i => p.vval V ({x | f x = i}.indicator T)) := by
  have hd : DisjointFamily s V (fun i => ({x | f x = i}.indicator T)) := by
    intro a ha i j x y r hx hy
    have hi : f x = i := by
      simpa only [Set.mem_ofPred_eq] using Set.mem_of_indicator_ne_zero hx
    have hj : f y = j := by
      simpa only [Set.mem_ofPred_eq] using Set.mem_of_indicator_ne_zero hy
    rw [← hi, ← hj]
    exact hf a ha r
  rw [← h.vdirect hv hd, sum_bucket]

variable [NormedAddCommGroup E] {C : Tariff K}

lemma Split.ghz (h : Split p s w) (r : Rules C p) (T : I → K) :
    p.vval (ghzView s I) T = soft w (fun i => C.scalar (T i)) := by
  rw [h.fiber (View.supp_copies s id) (f := id) (fun _ ha => View.has_copies ha _)]
  refine soft_congr fun i => ?_
  rw [← r.vval_single (ghzView s I) i (T i)]
  congr 1; ext x; by_cases e : x = i <;> simp [e]

lemma Split.rate (h : Split p s w) (r : Rules C p) : p.rate s = w := by
  simp [Book.rate, Book.ghz, h.ghz r, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const,
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

lemma Split.tag (h : Split p s w) (r : Rules C p) (hv : V.supp ⊆ s) (T : I → X → K) :
    p.tag s V T = soft w (fun i => p.vval V (T i)) := by
  rw [Book.tag, h.fiber
    (((ghzView s I).supp_prod V).trans (Set.union_subset (View.supp_copies s id) hv))
    (f := Prod.fst) (fun _ ha _ _ e => e.1 ha)]
  refine soft_congr fun i => ?_
  symm
  apply r.vval_embed (Prod.mk i) (fun _ _ e => congrArg Prod.snd e)
  · simp
  · simp
  · rintro ⟨j, x⟩ ne
    have e : j = i := by
      simpa only [Set.mem_ofPred_eq] using Set.mem_of_indicator_ne_zero ne
    exact ⟨x, by rw [e]⟩

lemma Split.crude (h : Split p s w) (r : Rules C p) (hs : s.Nonempty) :
    Crude p s (w + s.card * C.c) := by
  have hw := (h.rate r) ▸ r.rate_nonneg hs
  refine ⟨add_nonneg hw (mul_nonneg (by positivity) C.c_nonneg), ?_⟩
  intro X J _ _ L hL T c hb
  have ht := r.vval_tag_le s L.view T
  rw [h.tag (V := L.view) r hL] at ht
  simp only [r.vval_view] at ht
  apply ht.trans
  rw [Nat.card_eq_fintype_card, add_mul, WithBot.coe_add, ← add_assoc]
  exact add_le_add (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card hw hb) le_rfl

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma Direct.split (h : Direct C p) (hs : s.Nonempty) :
    Split p s (width s + C.c) :=
  ⟨fun hL _ hd => h.rule hs hL hd⟩

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Words -/
/-!
# Method of types for soft sums

Cf. ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.Price.Direct for nonarchimedean case.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View soft scaleBot)
open Filter
open scoped Classical

lemma nsmul_bot {n : ℕ} (h : 0 < n) : n • (⊥ : WithBot ℝ) = ⊥ := by
  cases n with
  | zero => simp at h
  | succ n => rw [succ_nsmul, WithBot.add_bot]

lemma nsmul_eq_scaleBot {n : ℕ} (h : 0 < n) (x : WithBot ℝ) :
    n • x = scaleBot n x := by
  induction x with
  | bot => exact nsmul_bot h
  | coe x => rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, ← WithBot.coe_nsmul, nsmul_eq_mul]

lemma le_of_dilute {x y : WithBot ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ n • x ≤ n • y + ↑((n : ℝ) * ε)) :
    x ≤ y := by
  have h' (ε : ℝ) (he : 0 < ε) : x ≤ y + ↑ε := by
    obtain ⟨n, hn, hxy⟩ := h ε he
    rwa [nsmul_eq_scaleBot hn, nsmul_eq_scaleBot hn, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe,
      ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot (by positivity)] at hxy
  cases y with
  | bot => simpa using h' 1 one_pos
  | coe y =>
    cases x with
    | bot => exact bot_le
    | coe x => exact WithBot.coe_le_coe.mpr (le_of_forall_pos_le_add
        (fun ε he => WithBot.coe_le_coe.mp (h' ε he)))

/-- Formal letter counts. -/
abbrev Counts (I : Type) (n : ℕ) := I → Fin (n + 1)

variable {I : Type} {n : ℕ}

/-- Words with those counts. -/
abbrev Cell (a : Counts I n) := {f // wordType f = a}

lemma slowCounts (I : Type) [Finite I] (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, c * Real.log (Nat.card (Counts I n)) ≤ n * ε := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_bits_types I
    (show 0 < ε / ((|c| + 1) * Real.log 2) by positivity)] with n hn
  apply (mul_le_mul_of_nonneg_right (show c ≤ |c| + 1 by linarith [le_abs_self c])
    (log_natCard_nonneg _)).trans
  rw [bits, Real.logb, div_le_iff₀ hp] at hn
  refine (mul_le_mul_of_nonneg_left hn (show 0 ≤ |c| + 1 by positivity)).trans ?_
  apply le_of_eq; field_simp

lemma le_of_counts (I : Type) [Finite I] (c : ℝ) {x y : WithBot ℝ}
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Nat.card (Counts I n)))) :
    x ≤ y := by
  refine le_of_dilute fun ε he => ?_
  obtain ⟨n, hn, hle⟩ := ((eventually_gt_atTop 0).and (slowCounts I c he)).exists
  exact ⟨n, hn, (h n).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr hle))⟩

variable [Fintype I] [DecidableEq I]

/-- Part of soft sum expansion at one type. -/
def bill (w : ℝ) (x : I → WithBot ℝ) (a : Counts I n) :=
  soft w (fun f : Cell a => ∑ i, x (f.val i))

lemma bills (w : ℝ) (x : I → WithBot ℝ) (n : ℕ) :
    n • soft w x = soft w (bill (n := n) w x) := by
  rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.nsmul_soft, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_fiberwise w wordType]; rfl

omit [Fintype I] [DecidableEq I] in
lemma Cell.sum_eq {M : Type*} [AddCommMonoid M] {a : Counts I n}
    (f g : Cell a) (x : I → M) :
    ∑ i, x (f.val i) = ∑ i, x (g.val i) := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq (f.2.trans g.2.symm)
  exact Fintype.sum_equiv e _ _ fun i => congrArg x (he i).symm

omit [DecidableEq I] in
lemma bill_eq (w : ℝ) (x : I → WithBot ℝ) {a : Counts I n} (f : Cell a) :
    bill w x a = (∑ i, x (f.val i)) + ↑(w * Real.log (Nat.card (Cell a))) := by
  have : Nonempty (Cell a) := ⟨f⟩
  rw [Nat.card_eq_fintype_card, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const]
  exact soft_congr fun _ => Cell.sum_eq _ f x

variable {K X : Type} [Field K]

/-- Word tensor. -/
abbrev word (T : I → X → K) (f : Fin n → I) :=
  tpi (fun i => T (f i))

/-- Sum of word tensors at one type. -/
def groupWord (T : I → X → K) (a : Counts I n) :=
  ∑ f : Cell a, word T f.val

omit [DecidableEq I] in
lemma sum_word (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f : Fin n → I, word T f := by
  ext
  simp [word, tpow, Fintype.prod_sum]

lemma sum_groupWord (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ a, groupWord T a := by
  rw [sum_word]
  exact (Fintype.sum_fiberwise wordType _).symm

variable {E : Type}

omit [DecidableEq I] [Fintype I] in
lemma DisjointFamily.word_pow {s : Finset E} {V : View E X} {T : I → X → K}
    (hd : DisjointFamily s V T) (n : ℕ) :
    DisjointFamily s (V.pow n) (word T) := by
  intro a ha f g x y r hx hy
  exact funext fun i => hd a ha _ _ _ _ (r i)
    (fun z => hx (Finset.prod_eq_zero (Finset.mem_univ i) z))
    (fun z => hy (Finset.prod_eq_zero (Finset.mem_univ i) z))

omit [DecidableEq I] [Fintype I] in
lemma Cell.word_iso {a : Counts I n} (f g : Cell a)
    (V : View E X) (T : I → X → K) :
    ∃ e : (Fin n → X) ≃ (Fin n → X),
      (∀ b x y, (V.pow n).rel b x y ↔ (V.pow n).rel b (e x) (e y)) ∧
        ∀ x, word T f.val x = word T g.val (e x) := by
  obtain ⟨d, hd⟩ := perm_of_wordType_eq (g.2.trans f.2.symm)
  refine ⟨d.symm.arrowCongr (Equiv.refl X), fun b x y => ?_, fun x => ?_⟩
  · exact (d.forall_congr_right).symm
  · symm; exact Fintype.prod_equiv d _ _ fun i => by dsimp only; rw [hd]; rfl

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Direct -/
noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

variable {E K X : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X]

variable {s : Finset E} {w : ℝ} {V : View E X} {n : ℕ}
variable {I : Type} [Fintype I] {T : I → X → K}

namespace Rules

variable (h : Rules C p)
include h

lemma groupWord_bill (hs : s.Nonempty) (hv : V.supp ⊆ s) (hd : DisjointFamily s V T)
    (a : Counts I n) :
    p.vval (V.pow n) (groupWord T a) =
      bill (p.rate s) (fun i => p.vval V (T i)) a := by
  cases isEmpty_or_nonempty (Cell a) with
  | inl => simp [groupWord, h.vval_zero, bill]
  | inr hn =>
    let f : Cell a := Classical.choice hn
    have hpow := (V.supp_pow n).trans hv
    choose e he hm using fun g => Cell.word_iso g f V T
    rw [groupWord, h.vval_disjoint (T := fun g : Cell a => word T g.val)
      ((hd.word_pow n).restrict Subtype.val_injective),
      h.tag_iso hpow (T := fun g => word T g.val) (U := fun _ => word T f.val) e he hm,
      h.tag_constant, h.ghz_eq hs, bill_eq _ _ f]
    exact congrArg (· + _) (h.vval_pi _ _)

lemma le_disjoint (hs : s.Nonempty) (hv : V.supp ⊆ s) (hd : DisjointFamily s V T) :
    soft (p.rate s) (fun i => p.vval V (T i)) ≤ p.vval V (∑ i, T i) := by
  refine le_of_counts I (p.rate s) fun n => ?_
  rw [bills, ← h.vval_pow, sum_word, h.vval_disjoint (hd.word_pow n),
    Nat.card_eq_fintype_card]
  refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card (h.rate_nonneg hs) fun a => ?_
  rw [← h.groupWord_bill hs hv hd, groupWord,
    h.vval_disjoint (T := fun g : Cell a => word T g.val)
      ((hd.word_pow n).restrict Subtype.val_injective)]
  exact h.tag_embed hs (V.pow n) (word T) (Subtype.val : Cell a → _) Subtype.val_injective

lemma le_of_groupWord (hw : 0 ≤ w) {u : ℝ} (hc : Crude p s u) (hv : V.supp ⊆ s)
    (hb : ∀ n (a : Counts I n), p.vval (V.pow n) (groupWord T a) ≤
      bill w (fun i => p.vval V (T i)) a) :
    p.vval V (∑ i, T i) ≤ soft w (fun i => p.vval V (T i)) := by
  refine le_of_counts I u fun n => ?_
  rw [bills, ← h.vval_pow, sum_groupWord]
  exact hc.vbound ((V.supp_pow n).trans hv) _ fun a =>
    (hb n a).trans (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.le_soft hw _ a)

lemma split (hs : s.Nonempty) (hc : Crude p s w) :
    Split p s (p.rate s) := by
  constructor
  intro X I _ _ L hv T hd
  have e := le_antisymm
    (h.le_of_groupWord (T := T) (V := L.view) (h.rate_nonneg hs) hc hv
      (fun _ a => (h.groupWord_bill (V := L.view) hs hv hd a).le))
    (h.le_disjoint (V := L.view) hs hv hd)
  simpa only [h.vval_view] using e

lemma fold (hc : Crude p s w) : Fold p s w := by
  refine ⟨hc.nonneg, ?_⟩
  intro X I _ _ L hL T
  simp_rw [← h.vval_view]
  apply h.le_of_groupWord (V := L.view) hc.nonneg hc hL
  intro n a
  cases isEmpty_or_nonempty (Cell a) with
  | inl => simp [groupWord, h.vval_zero]
  | inr hn =>
    let f : Cell a := Classical.choice hn
    rw [bill_eq _ _ f]
    refine hc.vbound ((L.view.supp_pow n).trans hL) (fun g : Cell a => word T g.val)
      (fun g => le_of_eq ?_)
    exact (h.vval_pi _ _).trans (Cell.sum_eq g f (fun i => p.vval L.view (T i)))

lemma endogenous_fold (hs : s.Nonempty) (hc : Crude p s w) :
    Fold p s (p.rate s + s.card * C.c) :=
  h.fold ((h.split hs hc).crude h hs)

end Rules

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Padded width: block-sum width plus erasure allowance. -/
def Tariff.pad (C : Tariff K) (s : Finset E) := width s + C.c + s.card * C.c

lemma Price.split (P : Price E C) (hs : s.Nonempty) : Split P.book s (width s + C.c) :=
  P.direct_book.split hs

lemma Price.fold (P : Price E C) (hs : s.Nonempty) : Fold P.book s (C.pad s) :=
  P.rules.fold ((P.split hs).crude P.rules hs)

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Width -/
/-!
# Normalized Gaussian mean width

Small definition module. Generalizes the existing `ErhDzBsd.NumberTheory.Transcendence.Tensor.Flat.width`;
cf. also the existing `SpectralBooks.meanWidth` on nonempty configurations in
`OAI/LinearAlgebra/SpectralBooks/Width.lean`.
-/


namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open ProbabilityTheory
open scoped RealInnerProductSpace Classical

/-- Gaussian mean width, normalized to return the length on a segment.
Returns zero also on the empty set. -/
noncomputable def W {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (S : Finset E) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian E)
  else 0

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.MeanWidth -/
/-
Modified port from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
OAI/LinearAlgebra/SpectralBooks/{Width,TriangleWidth,MinkowskiSupport}.lean
-/


namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-!
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

namespace DiagonalPrice

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function of a finite nonempty set of sites. -/
def support (S : Finset E) (hS : S.Nonempty) (u : E) : ℝ :=
  S.sup' hS (fun x ↦ ⟪u, x⟫)

theorem support_insert (S : Finset E) (hS : S.Nonempty) (v u : E) :
    support (insert v S) (Finset.insert_nonempty v S) u =
      max ⟪u, v⟫ (support S hS u) :=
  Finset.sup'_insert hS _

theorem support_smul (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support (S.image (a • ·)) (hS.image _) u = a * support S hS u := by
  unfold support
  rw [Finset.sup'_image]
  simpa only [Function.comp_apply, real_inner_smul_right] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

theorem support_nonneg_of_zero_mem {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    0 ≤ support S ⟨0, h0⟩ u := by
  simpa only [support, inner_zero_right] using S.le_sup' (fun x ↦ ⟪u, x⟫) h0

/-- Directions at which the origin supports the given configuration. -/
def normalConeAtZero (S : Finset E) : Set E :=
  {u | ∀ x ∈ S, ⟪u, x⟫ ≤ 0}

theorem mem_normalConeAtZero_iff {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    u ∈ normalConeAtZero S ↔ support S ⟨0, h0⟩ u = 0 := by
  change (∀ x ∈ S, ⟪u, x⟫ ≤ 0) ↔ _
  rw [← Finset.sup'_le_iff ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)]
  exact ⟨(le_antisymm · (support_nonneg_of_zero_mem h0 u)), Eq.le⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_normalConeAtZero (S : Finset E) : MeasurableSet (normalConeAtZero S) := by
  have heq : normalConeAtZero S = ⋂ x ∈ (S : Set E), {u : E | ⟪u, x⟫ ≤ 0} := by
    ext
    simp [normalConeAtZero]
  rw [heq]
  exact .biInter S.countable_toSet fun x _ ↦
    measurableSet_le (f := fun u : E ↦ ⟪u, x⟫) (by fun_prop) measurable_const

/-- Gaussian mean width, normalized to give a segment its Euclidean length. -/
def meanWidth (S : Finset E) (hS : S.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u, support S hS u ∂stdGaussian E

theorem integrable_support (S : Finset E) (hS : S.Nonempty) :
    Integrable (support S hS) (stdGaussian E) := by
  have heq : support S hS = S.sup' hS (fun x u ↦ ⟪u, x⟫) := by
    funext u
    exact (Finset.sup'_apply hS (fun (x u : E) ↦ ⟪u, x⟫) u).symm
  rw [heq]
  refine Finset.sup'_induction hS _ (p := fun f : E → ℝ ↦ Integrable f (stdGaussian E))
    (fun _ hf _ hg ↦ hf.sup hg) (fun x _ ↦ ?_)
  exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const x

omit [BorelSpace E] in
theorem meanWidth_smul (S : Finset E) (hS : S.Nonempty) {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (S.image (a • ·)) (hS.image _) = a * meanWidth S hS := by
  simp only [meanWidth, support_smul S hS _ ha, integral_const_mul, ← mul_assoc]
  rw [mul_comm (Real.sqrt _)]

/-- The exact width increment upon adjoining a site to a dilation. -/
theorem meanWidth_insert_smul_sub (S : Finset E) (hS : S.Nonempty) (v : E)
    {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
      meanWidth (S.image (a • ·)) (hS.image _) =
    Real.sqrt (2 * Real.pi) *
      ∫ u, max (⟪u, v⟫ - a * support S hS u) 0 ∂stdGaussian E := by
  unfold meanWidth
  rw [← mul_sub, ← integral_sub (integrable_support _ _) (integrable_support _ _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [support_insert _ (hS.image _), support_smul S hS u ha]
  rcases le_total ⟪u, v⟫ (a * support S hS u) with h | h
  · simp [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  · simp [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]

private theorem tendsto_max_sub_mul (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun a : ℝ ↦ max (b - a * s) 0) atTop
      (𝓝 (if s = 0 then max b 0 else 0)) := by
  by_cases h : s = 0
  · simp [h]
  · simp only [h, ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (b / s)] with a ha
    exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm h))).mp ha))).symm

/-- The large-dilation limit in the width-marginal formula, using the equivalent
Gaussian integral of the support function. -/
theorem tendsto_meanWidth_insert_smul_sub {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    Tendsto (fun a : ℝ ↦
      meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
        meanWidth (S.image (a • ·)) (Finset.Nonempty.image ⟨0, h0⟩ _)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E)) := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have hv : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  rw [← integral_indicator (measurableSet_normalConeAtZero S)]
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (fun u : E ↦ max ⟪u, v⟫ 0)
      (μ := stdGaussian E) (F := fun (a : ℝ) u ↦ max (⟪u, v⟫ - a * support S hS u) 0)
      ?_ ?_ (hv.sup (integrable_const 0)) ?_))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact (meanWidth_insert_smul_sub S hS v ha).symm
  · exact .of_forall fun a ↦
      ((hv.sub ((integrable_support S hS).const_mul a)).sup (integrable_const 0)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (mul_nonneg ha (support_nonneg_of_zero_mem h0 u))) le_rfl
  · refine ae_of_all _ fun u ↦ ?_
    simpa only [Set.indicator_apply, mem_normalConeAtZero_iff h0] using
      tendsto_max_sub_mul ⟪u, v⟫ (support_nonneg_of_zero_mem h0 u)

/-- Right derivative at the instant when the added site separates from the origin. -/
theorem hasDerivWithinAt_meanWidth_insert {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    HasDerivWithinAt
      (fun h : ℝ ↦ meanWidth (insert (h • v) S) (Finset.insert_nonempty _ _))
      (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E) (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
  apply ((tendsto_meanWidth_insert_smul_sub h0 v).comp tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : (0 : ℝ) < h := hh
  have hS : S.Nonempty := ⟨0, h0⟩
  have hmove := meanWidth_smul (insert (h • v) S) (Finset.insert_nonempty _ _)
    (inv_nonneg.mpr hp.le)
  simp only [Finset.image_insert, inv_smul_smul₀ hp.ne'] at hmove
  simp only [Function.comp_apply, slope_def_field, zero_smul, Finset.insert_eq_of_mem h0,
    sub_zero, hmove, meanWidth_smul S hS (inv_nonneg.mpr hp.le)]
  ring

end

end

end DiagonalPrice

/-! # Gaussian mean width of segments and triangles -/

namespace DiagonalPrice

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalized_integral_abs_inner (x : E) :
    Real.sqrt (2 * Real.pi) * ∫ u, |⟪u, x⟫| ∂(stdGaussian E) = 2 * ‖x‖ := by
  let L := innerSL ℝ x
  have hmap : (stdGaussian E).map L = (gaussianReal 0 1).map (‖x‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hi : (∫ u, |⟪u, x⟫| ∂(stdGaussian E)) =
      ‖x‖ * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ t : ℝ, |t| ∂((stdGaussian E).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
        simp only [L, innerSL_apply_apply, real_inner_comm x]
      _ = ∫ t : ℝ, |‖x‖ * t| ∂(gaussianReal 0 1) := by
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by simp [abs_mul, integral_const_mul]
  rw [hi, mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

private theorem twice_range_of_three (a b c : ℝ) :
    2 * (max a (max b c) + max (-a) (max (-b) (-c))) =
      |a - b| + |b - c| + |c - a| := by
  grind [abs_eq_max_neg]

private theorem integral_precomp_neg (f : E → ℝ) (hf : AEStronglyMeasurable f (stdGaussian E)) :
    (∫ u, f (-u) ∂(stdGaussian E)) = ∫ u, f u ∂(stdGaussian E) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  calc
    _ = ∫ u, f u ∂((stdGaussian E).map e) :=
      (integral_map e.continuous.aemeasurable (by simpa only [he] using hf)).symm
    _ = _ := by rw [he]

/-- The Gaussian mean width of three vertices equals their half-perimeter, allowing
repeated or collinear vertices. -/
theorem meanWidth_triangle [DecidableEq E] (a b c : E) :
    meanWidth {a, b, c} (Finset.insert_nonempty _ _) =
      (dist a b + dist b c + dist c a) / 2 := by
  let f (u : E) := max ⟪u, a⟫ (max ⟪u, b⟫ ⟪u, c⟫)
  have hproj (v : E) : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  have hf : Integrable f (stdGaussian E) := (hproj a).sup ((hproj b).sup (hproj c))
  have hf' : Integrable (fun u ↦ f (-u)) (stdGaussian E) := by
    simp only [f, inner_neg_left]
    exact (hproj a).neg.sup ((hproj b).neg.sup (hproj c).neg)
  have hwidth (u : E) :
      2 * (f u + f (-u)) = |⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫| := by
    simpa only [f, inner_neg_left, inner_sub_right] using
      twice_range_of_three ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫
  have heq := congrArg (fun g : E → ℝ ↦ ∫ u, g u ∂(stdGaussian E)) (funext hwidth)
  rw [integral_const_mul, integral_add hf hf', integral_precomp_neg f hf.aestronglyMeasurable,
    integral_add ((hproj (a - b)).abs.fun_add (hproj (b - c)).abs) (hproj (c - a)).abs,
    integral_add (hproj (a - b)).abs (hproj (b - c)).abs] at heq
  have hs : support {a, b, c} (Finset.insert_nonempty _ _) = f := by
    funext u
    simp only [support, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, f]
  unfold meanWidth
  rw [hs]
  simp only [dist_eq_norm]
  linarith only [congrArg (Real.sqrt (2 * Real.pi) * ·) heq,
    normalized_integral_abs_inner (a - b), normalized_integral_abs_inner (b - c),
    normalized_integral_abs_inner (c - a)]

/-- A segment has normalized mean width equal to its length. -/
theorem meanWidth_pair [DecidableEq E] (a b : E) :
    meanWidth {a, b} (Finset.insert_nonempty _ _) = dist a b := by
  simpa [dist_comm b a] using meanWidth_triangle a b b

end

end DiagonalPrice

/-! # Support functions of Minkowski sums and continuity of Gaussian mean width -/

namespace DiagonalPrice

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support functions add under Minkowski addition of finite configurations. -/
theorem support_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) (u : E) :
    support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (S.le_sup' (fun v ↦ ⟪u, v⟫) hx) (T.le_sup' (fun v ↦ ⟪u, v⟫) hy)
  · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_sup' hS (fun v ↦ ⟪u, v⟫)
    obtain ⟨y, hy, ey⟩ := Finset.exists_mem_eq_sup' hT (fun v ↦ ⟪u, v⟫)
    rw [ex, ey, ← inner_add_right]
    exact (S + T).le_sup' (fun v ↦ ⟪u, v⟫) (Finset.add_mem_add hx hy)

/-- Support function restricted to the unit sphere, with its uniform topology. -/
def sphereSupport (S : Finset E) (hS : S.Nonempty) : C(sphere (0 : E) 1, ℝ) where
  toFun u := support S hS u
  continuous_toFun := Continuous.finset_sup'_apply hS (fun _ _ ↦
    continuous_subtype_val.inner continuous_const)

/-- The continuous functions generating the triangle approximation space. -/
def triangleSupports (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set C(sphere (0 : E) 1, ℝ) :=
  {f | ∃ a b c : E, f = sphereSupport {a, b, c} (Finset.insert_nonempty _ _)}

theorem sphereSupport_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    sphereSupport (S + T) (hS.add hT) = sphereSupport S hS + sphereSupport T hT := by
  ext u
  exact support_add S T hS hT u

theorem sphereSupport_zero : sphereSupport ({0} : Finset E) (Finset.singleton_nonempty _) = 0 := by
  ext u
  simp [sphereSupport, support]

theorem support_smul_direction (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support S hS (a • u) = a * support S hS u := by
  unfold support
  simpa only [real_inner_smul_left, Function.comp_def] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

/-- Adjoining sites in the convex hull preserves the support function. -/
theorem support_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) (u : E) :
    support (S ∪ T) (hS.mono Finset.subset_union_left) u = support S hS u := by
  have hc : Convex ℝ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
  have hbound : (S : Set E) ⊆ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    fun _ hx ↦ Finset.le_sup' (fun w : E ↦ ⟪u, w⟫) hx
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hbound h
    · exact convexHull_min hbound hc (hT h)
  · apply Finset.sup'_le
    intro x hx
    exact Finset.le_sup' _ (Finset.mem_union_left T hx)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Adjoining finitely many points in the convex hull preserves mean width. -/
theorem meanWidth_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    meanWidth (S ∪ T) (hS.mono Finset.subset_union_left) = meanWidth S hS := by
  simp only [meanWidth, funext (support_union_of_subset_convexHull hS hT)]

theorem meanWidth_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth (S + T) (hS.add hT) = meanWidth S hS + meanWidth T hT := by
  simp only [meanWidth, support_add S T hS hT, integral_add (integrable_support S hS) (integrable_support T hT),
    mul_add]

/-- Uniform error on unit directions bounds the error in Gaussian mean width. -/
theorem abs_meanWidth_sub_le (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ}
    (hclose : ∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) :
    |meanWidth S hS - meanWidth T hT| ≤
      (Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E) * ε := by
  have pointwise (u : E) : |support S hS u - support T hT u| ≤ ε * ‖u‖ := by
    by_cases hu : u = 0
    · simp [hu, support]
    let w := NormedSpace.normalize u
    have hw : w ∈ sphere (0 : E) 1 := by simp [w, NormedSpace.norm_normalize hu]
    have heq : ‖u‖ • w = u := NormedSpace.norm_smul_normalize u
    calc
      _ = ‖u‖ * |support S hS w - support T hT w| := by
        conv_lhs => rw [← heq]
        rw [support_smul_direction _ _ _ (norm_nonneg u), support_smul_direction _ _ _ (norm_nonneg u),
          ← mul_sub, abs_mul, abs_norm]
      _ ≤ ε * ‖u‖ := (mul_le_mul_of_nonneg_left (hclose w hw) (norm_nonneg u)).trans_eq (mul_comm _ _)
  have integralBound := norm_integral_le_of_norm_le
    (f := fun u ↦ support S hS u - support T hT u)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.const_mul ε)
    (Eventually.of_forall pointwise)
  simp only [Real.norm_eq_abs, integral_const_mul] at integralBound
  rw [meanWidth, meanWidth, ← mul_sub, ← integral_sub (integrable_support S hS) (integrable_support T hT),
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left integralBound (Real.sqrt_nonneg _)).trans_eq (by ring)

end

end DiagonalPrice

/-! ## Additional API -/

open MeasureTheory ProbabilityTheory DiagonalPrice
open scoped Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  {S T : Finset E}

theorem W_eq (h : S.Nonempty) : W S = meanWidth S h :=
  dite_eq_left h

@[simp] theorem W_empty : W (∅ : Finset E) = 0 :=
  dite_eq_right Finset.not_nonempty_empty

variable [BorelSpace E]

theorem W_triangle [DecidableEq E] (a b c : E) :
    W {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
  rw [W_eq (Finset.insert_nonempty ..), meanWidth_triangle]

theorem W_pair [DecidableEq E] (a b : E) : W {a, b} = dist a b := by
  rw [W_eq (Finset.insert_nonempty ..), meanWidth_pair]

@[simp] theorem W_singleton (a : E) : W {a} = 0 := by
  classical
  simpa using W_pair a a

theorem W_le_support (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ g, support S hs g ≤ support T ht g) : W S ≤ W T := by
  rw [W_eq hs, W_eq ht]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_support ..) (integrable_support ..) h) (Real.sqrt_nonneg _)

private theorem W_le (hs : S.Nonempty) (h : S ⊆ T) : W S ≤ W T :=
  W_le_support hs (hs.mono h) fun _ =>
    Finset.sup'_le _ _ fun _ hx => Finset.le_sup' _ (h hx)

theorem W_nonneg (S : Finset E) : 0 ≤ W S := by
  rcases S.eq_empty_or_nonempty with rfl|⟨a, ha⟩
  · exact le_of_eq W_empty.symm
  · rw [← W_singleton a]
    exact W_le (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr ha)

theorem W_mono (h : S ⊆ T) : W S ≤ W T := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rw [W_empty]
    exact W_nonneg T
  · exact W_le hs h

variable [dec : DecidableEq E]

theorem W_add (hs : S.Nonempty) (ht : T.Nonempty) : W (S + T) = W S + W T := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rw [W_eq (hs.add ht), W_eq hs, W_eq ht]
  exact meanWidth_add ..

omit [BorelSpace E] in
theorem W_image_smul (S : Finset E) {a : ℝ} (ha : 0 ≤ a) :
    W (S.image (a • ·)) = a * W S := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  · rw [W_eq (hs.image _), W_eq hs]
    exact meanWidth_smul _ _ ha

theorem W_translate (S : Finset E) (a : E) : W (S.image (a + ·)) = W S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  rw [show S.image (a + ·) = {a} + S by
    ext; simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton, exists_eq_left],
    W_add (Finset.singleton_nonempty _) hs, W_singleton, zero_add]

omit [BorelSpace E] in
theorem W_union_of_subset (hs : S.Nonempty)
    (ht : (T : Set E) ⊆ convexHull ℝ (S : Set E)) : W (S ∪ T) = W S := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rw [W_eq (hs.mono Finset.subset_union_left), W_eq hs]
  exact meanWidth_union_of_subset_convexHull _ ht

end ErhDzBsd.NumberTheory.Transcendence.TensorRate
