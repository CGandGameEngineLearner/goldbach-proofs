import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book000
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a : Wire} [LinearOrder (Val a)]

private abbrev Frame (a : Wire) := Wire.pair (.pair a a) .bit

private def join (x : Val (.pair (Frame a) (Frame a))) : Val (Frame a) :=
  ((x.1.1.1, x.2.1.2), (x.1.2 && x.2.2) && !decide (x.2.1.1 < x.1.1.2))

private def frame : (w : ℕ) → Val (tree w a) → Val (Frame a)
  | 0, x => ((x, x), true)
  | w + 1, x => join (frame w x.1, frame w x.2)

private theorem frame_correct (w : ℕ) (x : Val (tree w a)) :
    let q := frame w x
    let L := flatten w x
    q.1.1 ∈ L ∧ q.1.2 ∈ L ∧ (q.2 = true ↔ L.Pairwise (· ≤ ·)) ∧
      (q.2 = true → ∀ z ∈ L, q.1.1 ≤ z ∧ z ≤ q.1.2) := by
  induction w with
  | zero => simp [frame, flatten]
  | succ w ih =>
    obtain ⟨h₁, h₂, hl, bl⟩ := ih x.1
    obtain ⟨h₃, h₄, hr, br⟩ := ih x.2
    simp only [frame, join, flatten, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt, List.pairwise_append]
    refine ⟨List.mem_append_left _ h₁, List.mem_append_right _ h₄, ?_, ?_⟩
    · constructor
      · rintro ⟨⟨l, r⟩, q⟩
        exact ⟨hl.mp l, hr.mp r, fun y hy z hz => ((bl l y hy).2.trans q).trans (br r z hz).1⟩
      · rintro ⟨l, r, q⟩
        exact ⟨⟨hl.mpr l, hr.mpr r⟩, q _ h₂ _ h₃⟩
    · rintro ⟨⟨l, r⟩, q⟩ z hz
      rcases List.mem_append.mp hz with h | h
      · exact ⟨(bl l z h).1, ((bl l z h).2.trans q).trans (br r _ h₃).2⟩
      · exact ⟨((bl l _ h₂).1.trans q).trans (br r z h).1, (br r z h).2⟩

variable {k : ℕ} (p : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) k)

include p in
private theorem join_net : DNet F (.pair (Frame a) (Frame a)) (Frame a) join (2 * wd a + k + 2) := by
  let e := Wire.pair a a
  let b := Wire.pair .bit .bit
  have ends := (((Rewire.id e).par (.swap a a)).comp (.middle a a a a)).comp
    ((Rewire.id e).par (.swap a a))
  have r := ((Rewire.middle e .bit e .bit).comp (ends.par (.id b))).comp (.assoc e e b)
  have both := DNet.table F b .bit (fun x => x.1 && x.2) (by decide)
  have ok := DNet.table F b .bit (fun x => x.2 && !x.1) (by decide)
  exact (((DNet.id F e).par ((p.par both).comp ok)).pre r).mono (by simp [e, wd]; omega)

include p in
private theorem frame_net (w : ℕ) :
    ∃ m, DNet F (tree w a) (Frame a) (frame w) m ∧
      m + (2 * wd a + k + 2) ≤ 2 ^ w * (3 * wd a + k + 3) := by
  induction w with
  | zero =>
    have yes := DNet.table F .unit .bit (fun _ => true) (by decide)
    exact ⟨_, ((DNet.dup F a).par yes).pre (.unit' a), by simp; omega⟩
  | succ w ih =>
    obtain ⟨m, h, hm⟩ := ih
    refine ⟨_, (h.par h).comp (join_net p), ?_⟩
    rw [pow_succ, mul_two, add_mul]
    omega

include p in
theorem check_order (w : ℕ) :
    DNet F (tree w a) .bit (fun x => decide ((flatten w x).Pairwise (· ≤ ·)))
      (2 ^ w * (3 * wd a + k + 3)) := by
  obtain ⟨m, h, hm⟩ := frame_net p w
  have net := h.comp (DNet.snd F (.pair a a) .bit)
  have eq (x : Val (tree w a)) : (frame w x).2 = decide ((flatten w x).Pairwise (· ≤ ·)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (frame_correct w x).2.2.1
  simpa only [eq] using net.mono (n := 2 ^ w * (3 * wd a + k + 3)) (by simp only [wd]; omega)

include p in

theorem lex_compare {b : Wire} [LinearOrder (Val b)] {l : ℕ}
    (q : DNet F (.pair b b) .bit (fun x => decide (x.1 < x.2)) l) :
    DNet F (.pair (.pair a b) (.pair a b)) .bit (fun x => decide (toLex x.1 < toLex x.2))
      (2 * wd a + 2 * k + l + 3) := by
  have cmp := ((p.pair (p.pre (.swap a a))).par q).pre (.middle a b a b)
  have h := DNet.table F (.pair .bit .bit) .bit (fun x => !x.1 && x.2) (by decide)
  have g := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 || x.2) (by decide)
  have net := (cmp.post (.assoc .bit .bit .bit)).comp (((DNet.id F .bit).par h).comp g)
  convert net.mono (n := 2 * wd a + 2 * k + l + 3) (by simp only [wd]; omega) using 1
  funext ⟨x, y⟩
  clear cmp h g net p q
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, Prod.Lex.toLex_lt_toLex]
  grind

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent

structure Layout (a b : Wire) (I : Type) where
  positions : I × slots a ≃ slots b

namespace Layout

variable {a b c : Wire} {I J : Type} {m n : ℕ}

def read (L : Layout a b I) (x : Val b) (i : I) : Val a :=
  (bits a).symm (fun k => bits b x (L.positions (i, k)))

theorem injective (L : Layout a b I) : Function.Injective L.read := by
  intro x y h
  apply (bits b).injective
  funext j
  obtain ⟨⟨i, k⟩, rfl⟩ := L.positions.surjective j
  exact congrFun ((bits a).symm.injective (congrFun h i)) k

theorem rewire (L : Layout a b I) (M : Layout a c J) (e : J ≃ I) :
    ∃ f, Rewire b c f ∧ ∀ x, M.read (f x) = L.read x ∘ e := by
  let p := M.positions.symm.trans ((e.prodCongr (.refl _)).trans L.positions)
  refine ⟨reindex p, rewire_reindex p, fun x => ?_⟩
  funext i
  simp [read, p]

def nest (L : Layout b c I) (M : Layout a b J) : Layout a c (I × J) :=
  ⟨(Equiv.prodAssoc _ _ _).trans (((Equiv.refl I).prodCongr M.positions).trans L.positions)⟩

theorem read_nest (L : Layout b c I) (M : Layout a b J) (x : Val c) (i : I) (j : J) :
    (L.nest M).read x (i, j) = M.read (L.read x i) j := by
  simp [read, nest]

private def one (a : Wire) : Layout a a (Fin 1) := ⟨Equiv.uniqueProd _ _⟩

private theorem read_one (x : Val a) (i : Fin 1) : (one a).read x i = x :=
  (bits a).symm_apply_apply x

private def pair (L : Layout a b (Fin m)) (M : Layout a c (Fin n)) :
    Layout a (.pair b c) (Fin (m + n)) :=
  ⟨(finSumFinEquiv.symm.prodCongr (.refl _)).trans
    ((Equiv.sumProdDistrib _ _ _).trans (L.positions.sumCongr M.positions))⟩

private theorem read_pair_left (L : Layout a b (Fin m)) (M : Layout a c (Fin n))
    (x : Val (.pair b c)) (i : Fin m) :
    (L.pair M).read x (i.castAdd n) = L.read x.1 i := by
  unfold read
  apply congrArg
  funext k
  change bits (.pair b c) x ((L.pair M).positions (finSumFinEquiv (.inl i), k)) = _
  simp only [pair, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  rfl

private theorem read_pair_right (L : Layout a b (Fin m)) (M : Layout a c (Fin n))
    (x : Val (.pair b c)) (i : Fin n) :
    (L.pair M).read x (i.natAdd m) = M.read x.2 i := by
  unfold read
  apply congrArg
  funext k
  change bits (.pair b c) x ((L.pair M).positions (finSumFinEquiv (.inr i), k)) = _
  simp only [pair, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  rfl

theorem exists_tree (a : Wire) (w : ℕ) :
    ∃ L : Layout a (tree w a) (Fin (2 ^ w)), ∀ x, List.ofFn (L.read x) = flatten w x := by
  induction w with
  | zero =>
    refine ⟨one a, fun x => ?_⟩
    change List.ofFn ((one a).read x) = [x]
    simp [read_one]
  | succ w ih =>
    obtain ⟨L, hL⟩ := ih
    rw [pow_succ, mul_two]
    refine ⟨L.pair L, fun x => ?_⟩
    rw [List.ofFn_add]
    change List.ofFn (fun i => (L.pair L).read x (Fin.castAdd _ i)) ++
      List.ofFn (fun i => (L.pair L).read x (Fin.natAdd _ i)) = _
    simp only [read_pair_left, read_pair_right, hL, flatten]

theorem read_sort [LinearOrder (Val a)] {w : ℕ} (L : Layout a (tree w a) (Fin n))
    (hL : ∀ x, List.ofFn (L.read x) = flatten w x) (x : Val (tree w a)) :
    L.read (sortTree w x) = L.read x ∘ Tuple.sort (L.read x) := by
  apply List.ofFn_injective
  rw [hL]
  apply List.Perm.eq_of_pairwise' (sortTree_sorted ..)
    (Tuple.monotone_sort _).sortedLE_ofFn.pairwise
  exact (sortTree_perm ..).trans (by rw [← hL]; exact (Equiv.Perm.ofFn_comp_perm ..).symm)

theorem exists_copies (a : Wire) (n : ℕ) :
    ∃ L : Layout a (copies a n) (Fin n),
      ∀ (f : Val a → Val a) x, L.read (mapCopies f n x) = f ∘ L.read x := by
  induction n with
  | zero => exact ⟨⟨Equiv.equivEmpty _⟩, fun _ _ => funext fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    have h : ∃ K : Layout a (copies a (n + 1)) (Fin (1 + n)),
        ∀ (f : Val a → Val a) x, K.read (mapCopies f (n + 1) x) = f ∘ K.read x := by
      refine ⟨(one a).pair L, fun f x => ?_⟩
      funext i
      induction i using Fin.addCases with
      | left i => simp only [Function.comp_apply, mapCopies, read_pair_left, read_one]
      | right i => simp only [Function.comp_apply, mapCopies, read_pair_right, hL]
    rwa [Nat.add_comm 1 n] at h

end Layout
end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a b c d : Wire}

def Batch (k : Val a → Val b → F) (t m : ℕ) : Prop :=
  ∃ v ≤ m, Net F (copies a t) (copies b t) (power k t) v

namespace Batch

variable {k : Val a → Val b → F} {m n t : ℕ}

theorem mono (h : Batch k t m) (hm : m ≤ n) : Batch k t n := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv.trans hm, h⟩

theorem of_net (h : Net F a b k m) (t : ℕ) : Batch k t (t * m) :=
  ⟨_, le_rfl, h.power t⟩

theorem comp {l : Val b → Val c → F} (h : Batch k t m) (g : Batch l t n) :
    Batch (fun x z => ∑ y, k x y * l y z) t (m + n) := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨u, hu, g⟩ := g
  exact ⟨v + u, Nat.add_le_add hv hu, by simpa only [← power_comp] using h.comp g⟩

theorem par {l : Val c → Val d → F} (h : Batch k t m) (g : Batch l t n) :
    Batch (a := .pair a c) (b := .pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) t (m + n) := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨u, hu, g⟩ := g
  exact ⟨v + u, Nat.add_le_add hv hu,
    (h.par g).rewire (.zipCopies _ _ _) (.zipCopies _ _ _) (power_zip k l t)⟩

theorem pullback {f : Val c → Val a} (h : Batch k t m) (g : DNet F c a f n) :
    Batch (fun x y => k (f x) y) t (t * n + m) := by
  obtain ⟨u, hu, g⟩ := g
  have h' := ((of_net g t).mono (Nat.mul_le_mul_left t hu)).comp h
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h'

theorem par_pred {k : Val a → Val .unit → F} {l : Val b → Val .unit → F}
    (h : Batch k t m) (g : Batch l t n) :
    Batch (a := .pair a b) (b := .unit) (fun x y => k x.1 y * l x.2 y) t (m + n) := by
  obtain ⟨v, hv, h⟩ := h.par g
  exact ⟨v, hv, h.rewire ((Rewire.id _).mapCopies t) ((Rewire.unit .unit).mapCopies t)
    (power_map (fun _ _ => rfl) t)⟩

end Batch
end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a b c : Wire} {m : ℕ}

theorem literal_net (F : Type) [Field F] (a : Wire) (x : Val a) :
    DNet F .unit a (fun _ => x) (wd a) := by
  induction a with
  | bit => exact .table F .unit .bit _ (by decide)
  | unit => exact DNet.id F .unit
  | pair a b ha hb => exact ((ha x.1).par (hb x.2)).pre (.unit' _)

theorem mapRows_net {f : Val a → Val b} (h : DNet F a b f m) (w : ℕ) :
    DNet F (tree w a) (tree w b) (mapRows f w) (2 ^ w * m) := by
  induction w with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ w ih =>
    rw [pow_succ, mul_two, add_mul]
    exact ih.par ih

theorem zipRows_net {f : Val a → Val b → Val c} (h : DNet F (.pair a b) c (Function.uncurry f) m)
    (w : ℕ) : DNet F (.pair (tree w a) (tree w b)) (tree w c)
      (fun x => zipRows f w x.1 x.2) (2 ^ w * m) := by
  induction w with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ w ih =>
    rw [pow_succ, mul_two, add_mul]
    exact (ih.par ih).pre (.middle _ _ _ _)

theorem label_net (F : Type) [Field F] (w : ℕ) (a : Wire) :
    DNet F (tree w a) (tree w (row w a)) (label w) (2 ^ w * (2 * (w + wd a))) := by
  have h := ((DNet.id F (tree w a)).par (literal_net F _ (indices w))).pre (.unit' _)
  have k := (DNet.id F (.pair a (word w))).post (.swap _ _)
  refine (h.comp (zipRows_net (c := row w a) (f := fun y i => (i, y)) k w)).mono ?_
  simp only [wd_tree, wd_word, wd]
  exact le_of_eq (by ring)

theorem sign_net (F : Type) [Field F] (w : ℕ) :
    Net F .unit (tree w .bit) (fun _ z => sign F w z) (2 ^ w) := by
  induction w with
  | zero => exact .table _ _ _ (by decide)
  | succ w ih =>
    rw [pow_succ, mul_two]
    exact (ih.par ih).pre (.unit' _)

variable {w : ℕ} (E : Val .bit → Val (row w a) → Val b)

private theorem test_net (h : Rewire (.pair .bit (row w a)) b (Function.uncurry E)) :
    DNet F (.pair (tree w .bit) (inputs w a)) (tree (w + 1) b)
      (fun y => tested E w (label w y.2.1) y.2.2 y.1)
      (2 ^ w * (4 * (w + wd a) + 3)) := by
  have mark := (DNet.id F _).post h
  have zero := (literal_net F .bit false).par (DNet.id F (row w a))
  have real := (zero.pre ((Rewire.unit' _).comp (.swap _ _))).post h
  have left := mapRows_net real w
  have right := ((DNet.id F (tree w .bit)).par (label_net F w a)).comp (zipRows_net mark w)
  refine ((left.par right).pre ((Rewire.assoc' _ _ _).comp (.swap _ _))).mono ?_
  simp only [wd_tree, wd, wd_word]
  exact le_of_eq (by ring)

def prepare (F : Type) [Field F] (x : Val (inputs w a)) (y : Val (tree (w + 1) b)) : F :=
  ∑ z : Val (tree w .bit), sign F w z * if tested E w (label w x.1) x.2 z = y then 1 else 0

theorem prepare_net (h : Rewire (.pair .bit (row w a)) b (Function.uncurry E)) :
    ∃ v ≤ 2 ^ w * (5 * w + 6 * wd a + 4), Net F (inputs w a) (tree (w + 1) b) (prepare E F) v := by
  obtain ⟨m, hm, ht⟩ := test_net (F := F) E h
  obtain ⟨v, hv, hid⟩ := DNet.id F (inputs w a)
  have k := ((sign_net F w).par hid).pre ((Rewire.unit' _).comp (.swap _ _))
  refine ⟨2 ^ w + v + m, ?_, ?_⟩
  · refine (Nat.add_le_add (Nat.add_le_add_left hv (2 ^ w)) hm).trans ?_
    simp only [wd, wd_tree, row, wd_word]
    exact le_of_eq (by ring)
  · convert k.comp ht using 1
    funext x y
    rw [Fintype.sum_prod_type]
    unfold prepare
    apply Finset.sum_congr rfl
    intro z _
    rw [Fintype.sum_eq_single x]
    · simp
    · intro x2 hne; simp [hne.symm]

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a b : Wire} {t m w k : ℕ}

private theorem cup (b : Wire) :
    Net F .unit (.pair b b) (fun _ y => if y.1 = y.2 then 1 else 0) (wd b) := by
  induction b with
  | bit => exact .table _ _ _ (by decide)
  | unit => exact Net.empty.post (.unit _)
  | pair b c ih ij =>
    have h := ((ih.par ij).pre (.unit' _)).post (.middle b c b c)
    simpa only [wd, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul] using h

theorem Batch.openInput {l : Val (.pair a b) → Val .unit → F} (h : Batch l t m) :
    Batch (a := a) (b := b) (fun x y => l (x, y) ()) t (m + t * wd b) := by
  obtain ⟨v, hv, h⟩ := h
  have e (d : ℕ) (x : Val (copies a d)) (y : Val (copies b d)) :
      power l d (zipCopies a b d (x, y)) (unitCopies d) =
        power (a := a) (b := b) (fun u z => l (u, z) ()) d x y := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [power, zipCopies, unitCopies, ih]
  have h₁ := (h.pre (.zipCopies a b t)).post (.unitCopies t)
  have h₂ := (h₁.par (cup (F := F) (copies b t))).pre (.unit' _)
  have h₃ := (h₂.post ((Rewire.unit' _).comp (.swap _ _))).trace
  refine ⟨v + wd (copies b t), by rw [wd_copies]; omega, ?_⟩
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, e] using h₃

private theorem Batch.graph {f : Val a → Val b}
    (h : Batch (fun x y => if f x = y then (1 : F) else 0) t m) :
    DNet F (copies a t) (copies b t) (mapCopies f t) m := by
  obtain ⟨v, hv, h⟩ := h
  have e (d : ℕ) (x : Val (copies a d)) (y : Val (copies b d)) :
      power (fun s u => if f s = u then (1 : F) else 0) d x y =
        if mapCopies f d x = y then 1 else 0 := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [power, mapCopies, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul, ih]
  exact ⟨v, hv, by convert h using 1; funext x y; exact (e ..).symm⟩

theorem flatten_inj (w : ℕ) : Function.Injective (flatten (a := a) w) := by
  induction w with
  | zero => intro x y h; simpa [flatten] using h
  | succ w ih =>
    intro x y h
    obtain ⟨hl, hr⟩ := List.append_inj h (by rw [length_flatten, length_flatten])
    exact Prod.ext (ih hl) (ih hr)

variable [LinearOrder (Val a)]

theorem unique_sort (w : ℕ) (x y : Val (tree w a))
    (h : (flatten w y).Perm (flatten w x)) (hs : (flatten w y).Pairwise (· ≤ ·)) :
    y = sortTree w x :=
  flatten_inj w (List.Perm.eq_of_pairwise' hs (sortTree_sorted ..) (h.trans (sortTree_perm ..).symm))

private local instance rowOrder (w : ℕ) : LinearOrder (Val (row w a)) :=
  LinearOrder.lift' (fun z => toLex (z.2, z.1)) Prod.swap_injective

private local instance rowLT (w : ℕ) : LT (Val (row w a)) := (rowOrder w).toLT
private local instance rowLE (w : ℕ) : LE (Val (row w a)) := (rowOrder w).toLE

private theorem payload_le (x y : Val (row w a)) (h : x ≤ y) : x.2 ≤ y.2 := by
  rcases (Prod.Lex.toLex_le_toLex (x := x.swap) (y := y.swap)).mp h with h | h
  · exact h.le
  · exact h.1.le

private theorem row_compare (p : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) k)
    (w : ℕ) : DNet F (.pair (row w a) (row w a)) .bit (fun x => decide (x.1 < x.2))
      (2 * wd a + 2 * k + 100 * (w + 1) + 3) := by
  exact (lex_compare p (compare_lt F w)).pre ((Rewire.swap _ _).par (.swap _ _))

def payloads (w : ℕ) : Val (tree w (row w a)) → Val (tree w a) :=
  mapRows (a := row w a) Prod.snd w

omit [LinearOrder (Val a)] in
theorem label_payloads (w : ℕ) (x : Val (tree w a)) : payloads w (label w x) = x := by
  have aux (n : ℕ) (y : Val (tree n a)) (i : Val (tree n (word w))) :
      mapRows (a := row w a) (b := a) Prod.snd n
        (zipRows (c := row w a) (fun u v => (v, u)) n y i) = y := by
    induction n with
    | zero => rfl
    | succ n ih => exact Prod.ext (ih _ _) (ih _ _)
  exact aux w x (indices w)

private theorem sorted_payloads (w : ℕ) (x : Val (tree w a)) :
    payloads w (sortTree w (label w x)) = sortTree w x := by
  apply unique_sort
  · have h := (sortTree_perm w (label w x)).map Prod.snd
    simp only [payloads, flatten_mapRows]
    have he := congrArg (flatten w) (label_payloads w x)
    simp only [payloads, flatten_mapRows] at he
    rwa [he] at h
  · simp only [payloads, flatten_mapRows]
    exact (sortTree_sorted w (label w x)).map Prod.snd payload_le

private def keep (F : Type) [Field F] (w : ℕ) (a : Wire) [LinearOrder (Val a)]
    (x : Val (tree w (row w a))) (y : Val (tree w a)) : F :=
  if (flatten w x).Pairwise (· ≤ ·) ∧ payloads w x = y then 1 else 0

private theorem sort_sum (x y : Val (tree w a)) :
    (∑ z, tag F w a (x, z) () * keep F w a z y) = if sortTree w x = y then 1 else 0 := by
  rw [Fintype.sum_eq_single (sortTree w (label w x))]
  · simp only [tag, permuted, sortTree_perm w (label w x), ite_true, one_mul, keep,
      sortTree_sorted w (label w x), true_and,
      sorted_payloads]
  · intro z hz
    by_cases hp : (flatten w z).Perm (flatten w (label w x))
    · have hs : ¬ (flatten w z).Pairwise (· ≤ ·) :=
        fun hs => hz (unique_sort w _ z hp hs)
      simp [keep, hs]
    · simp [tag, permuted, hp]

private theorem keep_net (p : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) k)
    (w : ℕ) :
    ∃ v ≤ 500 * 2 ^ w * (wd a + w + k + 1), Net F (tree w (row w a)) (tree w a) (keep F w a) v := by
  have test := check_order (row_compare p w) w
  have proj := mapRows_net (DNet.snd F (word w) a) w
  obtain ⟨v, hv, h⟩ := proj.pair test
  have pin := Net.table (F := F) .bit .unit (fun x _ => if x = true then 1 else 0) (by decide)
  obtain ⟨u, hu, hid⟩ := DNet.id F (tree w a)
  have net := h.comp ((hid.par pin).post (.unit' _))
  refine ⟨v + (u + 1), ?_, ?_⟩
  · simp only [wd_tree, wd, wd_word] at hv hu
    have hp := Nat.one_le_pow w 2 (by decide)
    nlinarith
  · convert net using 1
    funext x y
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [decide_eq_true_eq, keep, payloads, ← ite_and, and_comm]
    rfl

theorem sort_of_tag (h : Batch (tag F w a) t m)
    (p : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) k) :
    DNet F (copies (tree w a) t) (copies (tree w a) t) (mapCopies (sortTree w) t)
      (m + 1000 * t * 2 ^ w * (wd a + w + k + 1)) := by
  obtain ⟨v, hv, hkeep⟩ := keep_net p w
  have hh := h.openInput.comp (Batch.of_net hkeep t)
  simp only [sort_sum] at hh
  apply hh.graph.mono
  simp only [wd_tree, wd, wd_word]
  calc
    _ = m + t * (2 ^ w * (w + wd a) + v) := by ring
    _ ≤ m + t * (2 ^ w * (w + wd a) + 500 * 2 ^ w * (wd a + w + k + 1)) := by gcongr
    _ = m + t * 2 ^ w * ((w + wd a) + 500 * (wd a + w + k + 1)) := by ring
    _ ≤ m + t * 2 ^ w * (1000 * (wd a + w + k + 1)) := by gcongr; omega
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {a b : Wire}

def project (w : ℕ) (f : Val a → Val b) (x : Val (inputs w a)) : Val (inputs w b) :=
  (mapRows f w x.1,
   mapRows (a := row w a) (b := row w b) (Prod.map id f) w x.2)

private theorem flatten_label_map (w : ℕ) (f : Val a → Val b) (x : Val (tree w a)) :
    flatten w (label w (mapRows f w x)) =
      (flatten w (label w x)).map (Prod.map id f) := by
  have aux (n : ℕ) (y : Val (tree n a)) (i : Val (tree n (word w))) :
      flatten n (zipRows (c := row w b) (fun u v => (v, u)) n (mapRows f n y) i) =
        (flatten n (zipRows (c := row w a) (fun u v => (v, u)) n y i)).map (Prod.map id f) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [flatten, zipRows, mapRows, List.map_append, ih]
  exact aux w x (indices w)

theorem label_tags (w : ℕ) (x : Val (tree w a)) :
    (flatten w (label w x)).map Prod.fst = flatten w (indices w) := by
  have aux (n : ℕ) (y : Val (tree n a)) (i : Val (tree n (word w))) :
      (flatten n (zipRows (c := row w a) (fun u v => (v, u)) n y i)).map Prod.fst =
        flatten n i := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [flatten, zipRows, List.map_append, ih]
  exact aux w x (indices w)

private theorem perm_slices {ι α β : Type} (A B : List (ι × α × β))
    (hA : (A.map Prod.fst).Nodup) :
    B.Perm A ↔
      (B.map (Prod.map id Prod.fst)).Perm (A.map (Prod.map id Prod.fst)) ∧
      (B.map (Prod.map id Prod.snd)).Perm (A.map (Prod.map id Prod.snd)) := by
  constructor
  · exact fun h => ⟨h.map _, h.map _⟩
  rintro ⟨hl, hr⟩
  have hp : (B.map Prod.fst).Perm (A.map Prod.fst) := by
    simpa [List.map_map, Function.comp_def] using hl.map Prod.fst
  have hb := List.Nodup.of_map Prod.fst (hp.symm.nodup hA)
  have hi := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hA)).mp hA
  have sub : B ⊆ A := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (hl.subset (List.mem_map_of_mem hx))
    obtain ⟨z, hz, hxz⟩ := List.mem_map.mp (hr.subset (List.mem_map_of_mem hx))
    simp only [Prod.map, id_eq, Prod.mk.injEq] at hxy hxz
    have h : y = z := hi y hy z hz (hxy.1.trans hxz.1.symm)
    subst z
    have h : y = x := Prod.ext hxy.1 (Prod.ext hxy.2 hxz.2)
    exact h ▸ hy
  exact (hb.subperm sub).perm_of_length_le (by simpa using hl.length_eq.ge)

variable (F : Type) [Field F] (w : ℕ)

theorem tag_project (f : Val a → Val b) (hf : Function.Injective f)
    (x : Val (inputs w a)) (u : Val .unit) :
    tag F w b (project w f x) u = tag F w a x u := by
  have h : Function.Injective (Prod.map (id : Val (word w) → _) f) := by
    intro p q he
    simp only [Prod.map, id_eq, Prod.mk.injEq] at he
    exact Prod.ext he.1 (hf he.2)
  simp only [tag, permuted, project, flatten_mapRows, flatten_label_map, List.map_perm_map_iff h]

theorem tag_pair (a b : Wire) (x : Val (inputs w (.pair a b))) (u : Val .unit) :
    tag F w (.pair a b) x u =
      tag F w a (project (a := .pair a b) w Prod.fst x) u *
      tag F w b (project (a := .pair a b) w Prod.snd x) u := by
  have h := perm_slices (flatten w (label w x.1)) (flatten w x.2)
    (by rw [label_tags w x.1]; exact indices_nodup w)
  simp only [tag, permuted, project, flatten_mapRows, flatten_label_map, h, ite_and,
    ite_mul, one_mul, zero_mul]

end OAI.LinearAlgebra.MatrixExponent.Tagged
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a b : Wire} {w t m : ℕ}

private theorem project_net {f : Val a → Val b} (h : DNet F a b f m) (w : ℕ) :
    DNet F (inputs w a) (inputs w b) (project w f) (2 ^ w * (w + 2 * m)) := by
  have htag := (DNet.id F (word w)).par h
  refine ((mapRows_net h w).par (mapRows_net htag w)).mono ?_
  rw [wd_word]
  exact le_of_eq (by ring)

private theorem pad_net (F : Type) [Field F] (ha : wd b ≤ wd a) :
    ∃ f, DNet F b a f (wd a) ∧ Function.Injective f := by
  let p := word (wd a - wd b)
  have hw : wd (.pair b p) = wd a := by simp [p, wd, ha]
  obtain ⟨f, hf, hi⟩ := Rewire.exists_of_width hw
  let z := (bits p).symm (fun _ => false)
  have h := ((DNet.id F b).par (literal_net F p z)).pre (.unit' _)
  refine ⟨fun x => f (x, z), (h.post hf).mono hw.le, ?_⟩
  exact fun _ _ he => congrArg Prod.fst (hi he)

theorem tag_shrink (h : Batch (tag F w a) t m) (ha : wd b ≤ wd a) :
    Batch (tag F w b) t (m + t * 2 ^ w * (w + 2 * wd a)) := by
  obtain ⟨f, hf, hi⟩ := pad_net F ha
  have k := h.pullback (project_net hf w)
  simp only [tag_project F w f hi] at k
  exact k.mono (le_of_eq (by ring))

private theorem tag_double (h : Batch (tag F w a) t m) :
    Batch (tag F w (.pair a a)) t (2 * m + t * 2 ^ w * (3 * w + 12 * wd a)) := by
  have k := (h.par_pred h).pullback
    ((project_net (DNet.fst F a a) w).pair (project_net (DNet.snd F a a) w))
  simp only [← tag_pair] at k
  refine k.mono ?_
  simp only [wd, wd_tree, row, wd_word]
  exact le_of_eq (by ring)

theorem tag_slices (h : Batch (tag F w a) t m) (k : ℕ) (ha : wd b ≤ 2 ^ k * wd a) :
    Batch (tag F w b) t (2 ^ k * m + (6 * k + 2) * 2 ^ k * t * 2 ^ w * (w + wd a)) := by
  have aux (j : ℕ) : Batch (tag F w (tree j a)) t (2 ^ j * m + 6 * j * 2 ^ j * t * 2 ^ w * (w + wd a)) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      apply (tag_double ih).mono
      rw [wd_tree, pow_succ]
      have hw := Nat.mul_le_mul_right (t * 2 ^ w * w) (Nat.one_le_pow j 2 (by decide))
      ring_nf at hw ⊢
      omega
  refine (tag_shrink (aux k) (by simpa [wd_tree] using ha)).mono ?_
  rw [wd_tree]
  have hw := Nat.mul_le_mul_right (t * 2 ^ w * w) (Nat.one_le_pow k 2 (by decide))
  ring_nf at hw ⊢
  omega

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a : Wire} {w m k : ℕ}

theorem sort_one [LinearOrder (Val a)]
    (h : Net F (inputs w (word w)) .unit (tag F w (word w)) m) (hw : wd a ≤ 4 * w)
    (comp : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) k) :
    DNet F (tree w a) (tree w a) (sortTree w) (4 * m + 10000 * 2 ^ w * (w + k + 1)) := by
  have ha := tag_slices (b := a) (Batch.of_net h 1) 2 (by simpa using hw)
  have hs := sort_of_tag ha comp
  apply ((hs.pre (.unit' _)).post (.unit _)).mono
  rw [wd_word]
  have he := Nat.mul_le_mul_left (2 ^ w) hw
  ring_nf at he ⊢
  omega

end OAI.LinearAlgebra.MatrixExponent.Tagged
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a : Wire} {w m : ℕ}

theorem cap (a : Wire) :
    Net F (.pair a a) .unit (fun x _ => if x.1 = x.2 then 1 else 0) (wd a) := by
  induction a with
  | bit => exact .table _ _ _ (by decide)
  | unit => exact Net.empty.pre (.unit _)
  | pair a b ha hb =>
    have h := ((ha.par hb).pre (.middle a b a b)).post (.unit' _)
    simpa only [wd, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul] using h

private theorem sort_eq_iff [LinearOrder (Val a)] (x y : Val (tree w a)) :
    sortTree w x = sortTree w y ↔ (flatten w y).Perm (flatten w x) := by
  constructor
  · intro h
    exact (sortTree_perm w y).symm.trans (h ▸ sortTree_perm w x)
  · intro h
    apply flatten_inj w
    exact List.Perm.eq_of_pairwise' (sortTree_sorted w x) (sortTree_sorted w y)
      ((sortTree_perm w x).trans (h.symm.trans (sortTree_perm w y).symm))

theorem tag_of_sort [LinearOrder (Val (row w a))]
    (h : DNet F (tree w (row w a)) (tree w (row w a)) (sortTree w) m) :
    ∃ v ≤ 2 * m + 3 * 2 ^ w * (w + wd a), Net F (inputs w a) .unit (tag F w a) v := by
  obtain ⟨v, hv, g⟩ := ((label_net F w a).comp h).par h
  refine ⟨v + wd (tree w (row w a)), ?_, ?_⟩
  · refine (Nat.add_le_add_right hv _).trans ?_
    rw [wd_tree, wd, wd_word]
    exact le_of_eq (by ring)
  · convert g.comp (cap _) using 1
    funext x y
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      sort_eq_iff, tag, permuted]

theorem exists_comparator (F : Type) [Field F] (a : Wire) :
    ∃ o : LinearOrder (Val a),
      DNet F (.pair a a) .bit (fun x => decide (@LT.lt _ o.toLT x.1 x.2)) (100 * (wd a + 1)) := by
  obtain ⟨f, hf, hi⟩ := Rewire.exists_of_width (wd_word (wd a)).symm
  refine ⟨LinearOrder.lift' f hi, ?_⟩
  exact (compare_lt F _).pre (hf.par hf)

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent

theorem nodup_net (F : Type) [Field F] (j n : ℕ) :
    DNet F (tree j (word n)) .bit (fun x => decide (flatten j x).Nodup)
      (400 * 2 ^ j * (j + 1) ^ 2 * (n + 1)) := by
  have sort := sortTree_net (compare_exchange F n) j
  have test := adjacent_net (compare_lt F n) j
  have ok (x : Val (tree j (word n))) :
      adjacent j (sortTree j x) = decide (flatten j x).Nodup := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, adjacent_iff _ _ (sortTree_sorted j x), (sortTree_perm j x).nodup_iff]
  have hn := sort.comp test
  simp only [ok] at hn
  apply hn.mono
  rw [wd_word]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Columns

variable {α : Type*} [LinearOrder α] {c n : ℕ}

abbrev Grid (c n : ℕ) := Fin c × Fin n

def pass (x : Grid c n → α) (z : Grid c n) : α :=
  x (z.1, Tuple.sort (fun i => x (z.1, i)) z.2)

private theorem sorted (x : Grid c n → α) (a : Fin c) :
    Monotone (fun i => pass x (a, i)) :=
  Tuple.monotone_sort (fun i => x (a, i))

theorem pass_perm (x : Grid c n → α) :
    ∃ e : Equiv.Perm (Grid c n), pass x = x ∘ e :=
  ⟨Equiv.prodCongrRight (fun a => Tuple.sort (fun i => x (a, i))), rfl⟩

private theorem reaches (f : Fin n → ℕ) (hf : Function.Injective f) (i : Fin n) :
    ∃ j ≤ i, i.val ≤ f j := by
  by_contra! h
  let g (j : Fin (i.val + 1)) : Fin i.val :=
    ⟨f ⟨j, by omega⟩, h _ (by change j.val ≤ i.val; omega)⟩
  have hg : Function.Injective g := by
    intro j k e
    apply Fin.ext
    exact congrArg (fun u : Fin n => u.val) (hf (Fin.val_eq_of_eq e))
  have := Fintype.card_le_of_injective _ hg
  simp only [Fintype.card_fin] at this
  omega

private theorem witnesses (x : Grid c n → α) (a : Fin c) (i : Fin n) :
    (∃ j ≤ i, pass x (a, i) ≤ x (a, j)) ∧ (∃ j ≥ i, x (a, j) ≤ pass x (a, i)) := by
  let σ := Tuple.sort (fun k => x (a, k))
  constructor
  · obtain ⟨j, hj, hj'⟩ := reaches _ (Fin.val_injective.comp σ.symm.injective) i
    refine ⟨j, hj, (sorted x a (show i ≤ σ.symm j from hj')).trans_eq ?_⟩
    exact congrArg (fun k => x (a, k)) (σ.apply_symm_apply j)
  · obtain ⟨j, hj, hj'⟩ := reaches _ (Fin.val_injective.comp σ.injective) i
    exact ⟨σ j, hj', sorted x a hj⟩

private def back (d : ℕ) (i : Fin n) : Fin n := ⟨i.val - d, by omega⟩

private theorem interlace (x : Grid c n → α) (a b : Fin c) (d : ℕ)
    (h : ∀ k : Fin n, d ≤ k.val → x (a, back d k) ≤ x (b, k))
    (i j : Fin n) (hij : i.val + d ≤ j.val) : pass x (a, i) ≤ pass x (b, j) := by
  let σ := Tuple.sort (fun k => x (a, k))
  let τ := Tuple.sort (fun k => x (b, k))
  let f (k : Fin n) := if k.val < d then k.val else (σ.symm (back d k)).val + d
  have hf : Function.Injective f := by
    intro k l e
    unfold f at e
    split at e <;> split at e
    · exact Fin.ext e
    · omega
    · omega
    · have hb := σ.symm.injective (Fin.ext (Nat.add_right_cancel e))
      simp only [back, Fin.mk.injEq] at hb
      omega
  obtain ⟨k, hkj, hk⟩ := reaches _ (hf.comp τ.injective) j
  change j.val ≤ f (τ k) at hk
  have hdk : d ≤ (τ k).val := by unfold f at hk; split at hk <;> omega
  dsimp only [f] at hk
  rw [ite_eq_right (by omega : ¬ (τ k).val < d)] at hk
  calc
    pass x (a, i) ≤ pass x (a, σ.symm (back d (τ k))) := sorted x a (by omega)
    _ = x (a, back d (τ k)) := congrArg (fun l => x (a, l)) (σ.apply_symm_apply _)
    _ ≤ pass x (b, k) := h _ hdk
    _ ≤ pass x (b, j) := sorted x b hkj

private def pack (c d : ℕ) : Fin c × Fin d × Fin c ≃ Grid c (d * c) :=
  Equiv.prodCongr (.refl _) finProdFinEquiv

private def swapEnds (c d : ℕ) : Equiv.Perm (Fin c × Fin d × Fin c) where
  toFun z := (z.2.2, z.2.1, z.1)
  invFun z := (z.2.2, z.2.1, z.1)
  left_inv _ := rfl
  right_inv _ := rfl

def deal (c d : ℕ) : Equiv.Perm (Grid c (d * c)) :=
  (pack c d).symm.trans ((swapEnds c d).trans (pack c d))

def align (c d : ℕ) : Equiv.Perm (Grid c (d * c)) :=
  (pack c d).symm.trans <| (swapEnds c d).trans <|
    Equiv.prodCongr (.refl _) ((Equiv.prodComm _ _).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm c d))))

private theorem deal_at {d : ℕ} (a b : Fin c) (k : Fin d) :
    deal c d (a, finProdFinEquiv (k, b)) = (b, finProdFinEquiv (k, a)) := by
  change pack c d (swapEnds c d ((pack c d).symm (pack c d (a, k, b)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem align_at {d : ℕ} (a b : Fin c) (k : Fin d) :
    align c d (a, finProdFinEquiv (k, b)) =
      (b, Fin.cast (Nat.mul_comm c d) (finProdFinEquiv (a, k))) := by
  unfold align
  simp [pack, swapEnds]

private theorem spread {d : ℕ} (x : Grid c (d * c) → α) (a b : Fin c)
    (i j : Fin (d * c)) (hij : i.val + c ≤ j.val) :
    pass (pass x ∘ deal c d) (a, i) ≤ pass (pass x ∘ deal c d) (b, j) := by
  refine interlace _ _ _ _ ?_ _ _ hij
  intro k hk
  obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hu : 0 < u.val := by
    change c ≤ v.val + c * u.val at hk
    by_contra! h
    rw [show u.val = 0 by omega, Nat.mul_zero, Nat.add_zero] at hk
    omega
  have hm : c * u.val = c * (u.val - 1) + c := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hu]
  have he : back c (finProdFinEquiv (u, v)) = finProdFinEquiv (back 1 u, v) := by
    apply Fin.ext
    change v.val + c * u.val - c = v.val + c * (u.val - 1)
    omega
  simp only [Function.comp_apply, he, deal_at]
  apply sorted
  change a.val + c * (u.val - 1) ≤ b.val + c * u.val
  omega

variable {r : ℕ}

private def firstTwo (x : Grid c (2 * r * c) → α) :=
  pass (pass x ∘ deal c (2 * r)) ∘ align c (2 * r)

private theorem crossing (hc : c ≤ r) (x : Grid c (2 * r * c) → α)
    {a b : Fin c} {i j : Fin (2 * r * c)} (hab : a < b)
    (h : firstTwo x (b, j) < firstTwo x (a, i)) :
    a.val + 1 = b.val ∧ r * c ≤ i.val ∧ j.val < r * c := by
  obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨y, z⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [firstTwo, Function.comp_apply, align_at] at h
  have near : y.val + 2 * r * b.val < u.val + 2 * r * a.val + c := by
    by_contra! hh
    exact h.not_ge (spread x _ _ _ _ hh)
  have reach (k : ℕ) (hk : a.val + k ≤ b.val) :
      2 * r * a.val + 2 * r * k ≤ 2 * r * b.val := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hk
  have hnext : a.val + 1 = b.val := by
    by_contra! hh
    have := reach 2 (by omega)
    omega
  have := reach 1 hnext.le
  have hu : r ≤ u.val := by omega
  have hy : y.val + 1 ≤ r := by omega
  change _ ∧ r * c ≤ v.val + c * u.val ∧ z.val + c * y.val < r * c
  have hlo := Nat.mul_le_mul_left c hu
  have hhi := Nat.mul_le_mul_left c hy
  rw [Nat.mul_add] at hhi
  rw [Nat.mul_comm r c]
  omega

private def staggerAt (z : Grid c (2 * r * c)) : Grid c (2 * r * c) :=
  if h : z.2.val < r * c then
    if z.1.val = 0 then z else
      (z.1, ⟨z.2.val + r * c, by have := Nat.mul_assoc 2 r c; omega⟩)
  else if k : z.1.val + 1 < c then
    (⟨z.1.val + 1, k⟩, back (r * c) z.2)
  else (⟨0, by have := z.1.isLt; omega⟩, z.2)

private theorem stagger_le (u v : Grid c (2 * r * c))
    (h : (staggerAt u).1 = (staggerAt v).1) :
    (staggerAt u).2 ≤ (staggerAt v).2 ↔ toLex u ≤ toLex v := by
  have he : 2 * r * c = 2 * (r * c) := Nat.mul_assoc ..
  rw [Prod.Lex.toLex_le_toLex]
  simp only [staggerAt, back] at h ⊢
  split_ifs at * <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at h ⊢ <;> omega

noncomputable def stagger (c r : ℕ) : Equiv.Perm (Grid c (2 * r * c)) :=
  Equiv.ofBijective staggerAt <| (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro u v h
    have e := congrArg Prod.fst h
    exact toLex.injective (le_antisymm ((stagger_le _ _ e).1 (by rw [h]))
      ((stagger_le _ _ e.symm).1 (by rw [h]))), rfl⟩

private theorem afterThree (hc : c ≤ r) (x : Grid c (2 * r * c) → α)
    (u v : Grid c (2 * r * c)) (hle : toLex u ≤ toLex v)
    (hne : (staggerAt u).1 ≠ (staggerAt v).1) :
    pass (firstTwo x) u ≤ pass (firstTwo x) v := by
  obtain ⟨a, i⟩ := u
  obtain ⟨b, j⟩ := v
  rcases Prod.Lex.toLex_le_toLex.mp hle with hab | ⟨he, hij⟩
  · by_contra! inv
    obtain ⟨k, hk, hk'⟩ := (witnesses (firstTwo x) a i).1
    obtain ⟨l, hl, hl'⟩ := (witnesses (firstTwo x) b j).2
    obtain ⟨he, hhi, hlo⟩ := crossing hc x hab ((hl'.trans_lt inv).trans_le hk')
    change a.val + 1 = b.val at he
    apply hne
    simp only [staggerAt, dite_eq_left (by omega : j.val < r * c),
      dite_eq_right (by omega : ¬ i.val < r * c), dite_eq_left (by omega : a.val + 1 < c),
      ite_eq_right (by omega : ¬ b.val = 0)]
    exact Fin.ext he
  · change a = b at he
    subst b
    exact sorted _ _ hij

private theorem cleanup (y : Grid c n → α) (g : Equiv.Perm (Grid c n))
    (hg : ∀ u v, (g u).1 = (g v).1 → ((g u).2 ≤ (g v).2 ↔ toLex u ≤ toLex v))
    (hy : ∀ u v, toLex u ≤ toLex v → (g u).1 ≠ (g v).1 → y u ≤ y v)
    (u v : Grid c n) (h : toLex u ≤ toLex v) :
    pass (y ∘ g.symm) (g u) ≤ pass (y ∘ g.symm) (g v) := by
  by_cases he : (g u).1 = (g v).1
  · have := sorted (y ∘ g.symm) (g u).1 ((hg u v he).2 h)
    change pass _ (g u) ≤ pass _ ((g u).1, (g v).2) at this
    rwa [he] at this
  · obtain ⟨i, hi, hi'⟩ := (witnesses (y ∘ g.symm) (g u).1 (g u).2).1
    obtain ⟨j, hj, hj'⟩ := (witnesses (y ∘ g.symm) (g v).1 (g v).2).2
    let a := g.symm ((g u).1, i)
    let b := g.symm ((g v).1, j)
    have ha : g a = ((g u).1, i) := g.apply_symm_apply _
    have hb : g b = ((g v).1, j) := g.apply_symm_apply _
    have ha' := (hg a u (by rw [ha])).1 (by rwa [ha])
    have hb' := (hg v b (by rw [hb])).1 (by rwa [hb])
    exact hi'.trans ((hy a b (ha'.trans (h.trans hb')) (by rwa [ha, hb])).trans hj')

noncomputable def fourPass (x : Grid c (2 * r * c) → α) : Grid c (2 * r * c) → α :=
  pass (pass (pass (pass x ∘ deal c (2 * r)) ∘ align c (2 * r)) ∘ (stagger c r).symm) ∘
    stagger c r

theorem fourPass_sorted (hc : c ≤ r) (x : Grid c (2 * r * c) → α)
    (u v : Grid c (2 * r * c)) (h : toLex u ≤ toLex v) : fourPass x u ≤ fourPass x v :=
  cleanup _ (stagger c r) stagger_le (afterThree hc x) u v h

theorem fourPass_perm (x : Grid c (2 * r * c) → α) :
    ∃ e : Equiv.Perm (Grid c (2 * r * c)), fourPass x = x ∘ e := by
  obtain ⟨e₁, h₁⟩ := pass_perm x
  obtain ⟨e₂, h₂⟩ := pass_perm (pass x ∘ deal c (2 * r))
  obtain ⟨e₃, h₃⟩ := pass_perm (firstTwo x)
  obtain ⟨e₄, h₄⟩ := pass_perm (pass (firstTwo x) ∘ (stagger c r).symm)
  refine ⟨(stagger c r).trans (e₄.trans ((stagger c r).symm.trans
    (e₃.trans ((align c (2 * r)).trans (e₂.trans ((deal c (2 * r)).trans e₁)))))), ?_⟩
  change pass (pass (firstTwo x) ∘ (stagger c r).symm) ∘ stagger c r = _
  rw [h₄, h₃, firstTwo, h₂, h₁]
  rfl

private theorem unpack_monotone {i j : Fin (c * n)} (h : i ≤ j) :
    toLex (finProdFinEquiv.symm i) ≤ toLex (finProdFinEquiv.symm j) := by
  obtain ⟨⟨a, u⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, v⟩, rfl⟩ := finProdFinEquiv.surjective j
  change u.val + n * a.val ≤ v.val + n * b.val at h
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Prod.Lex.toLex_le_toLex]
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact .inl hab
  · exact .inr ⟨rfl, by change u ≤ v; omega⟩
  · have := Nat.mul_le_mul_left n (show b.val + 1 ≤ a.val by omega)
    rw [Nat.mul_add] at this
    omega

private theorem tuple_eq (x : Fin (c * n) → α) (y : Grid c n → α)
    (hs : ∀ u v, toLex u ≤ toLex v → y u ≤ y v)
    (he : ∃ e : Equiv.Perm (Grid c n), y = (x ∘ finProdFinEquiv) ∘ e) :
    y = (x ∘ Tuple.sort x) ∘ finProdFinEquiv := by
  let p := @finProdFinEquiv c n
  have hm : Monotone (y ∘ p.symm) :=
    fun i j h => hs _ _ (unpack_monotone h)
  obtain ⟨e, he⟩ := he
  rw [he] at hm ⊢
  change Monotone (x ∘ (p.symm.trans (e.trans p))) at hm
  have h := Tuple.unique_monotone hm (Tuple.monotone_sort x)
  funext z
  simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    using congrFun h (p z)

theorem factor (hc : c ≤ r) (hn : n = 2 * r * c) :
    ∃ D A S : Equiv.Perm (Grid c n), ∀ x : Fin (c * n) → α,
      pass (pass (pass (pass (x ∘ finProdFinEquiv) ∘ D) ∘ A) ∘ S.symm) ∘ S =
        (x ∘ Tuple.sort x) ∘ finProdFinEquiv := by
  subst n
  refine ⟨deal c (2 * r), align c (2 * r), stagger c r, fun x => ?_⟩
  let p := @finProdFinEquiv c (2 * r * c)
  change fourPass (x ∘ p) = (x ∘ Tuple.sort x) ∘ p
  exact tuple_eq x _ (fourPass_sorted hc _) (fourPass_perm _)

end OAI.LinearAlgebra.MatrixExponent.Columns
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Columns

structure Model where
  Runs : (a b : Wire) → (Val a → Val b) → ℕ → Prop
  pre {a b c f g m} : Runs b c g m → Rewire a b f → Runs a c (fun x => g (f x)) m
  post {a b c f g m} : Runs a b f m → Rewire b c g → Runs a c (fun x => g (f x)) m
  comp {a b c f g m n} : Runs a b f m → Runs b c g n → Runs a c (fun x => g (f x)) (m + n)
  mono {a b f m n} : Runs a b f m → m ≤ n → Runs a b f n

def trivalent (F : Type) [Field F] : Model :=
  ⟨DNet F, DNet.pre, DNet.post, DNet.comp, DNet.mono⟩

namespace Model

variable (M : Model) {a b u : Wire} [LinearOrder (Val a)] {c n m t : ℕ}

private theorem assemble (B : Layout a b (Grid c n)) (U : Layout a u (Fin (c * n)))
    {f : Val b → Val b} {g : Val u → Val u} (h : M.Runs (copies b t) (copies b t) (mapCopies f t) m)
    (hf : ∀ x, B.read (f x) = pass (B.read x))
    (hg : ∀ x, U.read (g x) = U.read x ∘ Tuple.sort (U.read x))
    {r : ℕ} (hc : c ≤ r) (hn : n = 2 * r * c) :
    M.Runs (copies u t) (copies u t) (mapCopies g t) (4 * m) := by
  obtain ⟨D, A, S, he⟩ := factor (α := Val a) hc hn
  obtain ⟨pre, hpre, epre⟩ := U.rewire B finProdFinEquiv
  obtain ⟨d, hd, ed⟩ := B.rewire B D
  obtain ⟨j, hj, ej⟩ := B.rewire B A
  obtain ⟨s, hs, es⟩ := B.rewire B S.symm
  obtain ⟨post, hpost, epost⟩ := B.rewire U (finProdFinEquiv.symm.trans S)
  have eqn : (fun x => post (f (s (f (j (f (d (f (pre x))))))))) = g := by
    funext x
    apply U.injective
    rw [epost, hf, es, hf, ej, hf, ed, hf, epre, hg]
    funext i
    simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
      using congrFun (he (U.read x)) (finProdFinEquiv.symm i)
  have lifted (k : ℕ) (x : Val (copies u k)) :
      mapCopies post k (mapCopies f k (mapCopies s k (mapCopies f k
        (mapCopies j k (mapCopies f k (mapCopies d k (mapCopies f k (mapCopies pre k x)))))))) =
        mapCopies g k x := by
    induction k with
    | zero => rfl
    | succ k ih => exact Prod.ext (congrFun eqn x.1) (ih x.2)
  rw [← funext (lifted t), show 4 * m = ((m + m) + m) + m by omega]
  have h₁ := M.pre h (hpre.mapCopies t)
  have h₂ := M.comp h₁ (M.pre h (hd.mapCopies t))
  have h₃ := M.comp h₂ (M.pre h (hj.mapCopies t))
  have hr := M.post (M.comp h₃ (M.pre h (hs.mapCopies t))) (hpost.mapCopies t)
  exact hr

private theorem read_parallel {w : ℕ} (L : Layout (tree w a) (copies (tree w a) c) (Fin c))
    (T : Layout a (tree w a) (Fin n))
    (hL : ∀ (f : Val (tree w a) → Val (tree w a)) x, L.read (mapCopies f c x) = f ∘ L.read x)
    (hT : ∀ x, List.ofFn (T.read x) = flatten w x) (x : Val (copies (tree w a) c)) :
    (L.nest T).read (mapCopies (sortTree w) c x) = pass ((L.nest T).read x) := by
  funext ⟨i, j⟩
  simp only [pass, Layout.read_nest, hL, Function.comp_apply, T.read_sort hT]

private theorem map_append (f : Val b → Val b) (d n : ℕ)
    (x : Val (copies b d)) (y : Val (copies b n)) :
    mapCopies f (n + d) (appendCopies b d n (x, y)) =
      appendCopies b d n (mapCopies f d x, mapCopies f n y) := by
  induction d with
  | zero => rfl
  | succ d ih => exact Prod.ext rfl (ih x.2)

private theorem map_join (f : Val b → Val b) (d t : ℕ) (x : Val (copies (copies b d) t)) :
    mapCopies f (d * t) (joinCopies b d t x) =
      joinCopies b d t (mapCopies (mapCopies f d) t x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change mapCopies f (d * t + d) (appendCopies b d (d * t) _) = _
    rw [map_append, ih]
    rfl

private theorem regroup {f : Val b → Val b} {d : ℕ}
    (h : M.Runs (copies b (d * t)) (copies b (d * t)) (mapCopies f (d * t)) m) :
    M.Runs (copies (copies b d) t) (copies (copies b d) t)
      (mapCopies (mapCopies f d) t) m := by
  have j := Rewire.joinCopies b d t
  obtain ⟨s, hs, he⟩ := j.inverse
  have eqn : (fun x => s (mapCopies f (d * t) (joinCopies b d t x))) =
      mapCopies (mapCopies f d) t := by
    funext x
    exact ((he _ _).mp (map_join f d t x).symm).symm
  rw [← eqn]
  exact M.post (M.pre h j) hs

theorem sort_lift_batch {v w : ℕ} (hw : 2 * v + 1 ≤ w)
    (h : M.Runs (copies (tree w a) (2 ^ v * t)) (copies (tree w a) (2 ^ v * t))
      (mapCopies (sortTree w) (2 ^ v * t)) m) :
    M.Runs (copies (tree (w + v) a) t) (copies (tree (w + v) a) t)
      (mapCopies (sortTree (w + v)) t) (4 * m) := by
  let r := 2 ^ (w - v - 1)
  have hc : 2 ^ v ≤ r := Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 2 ^ w = 2 * r * 2 ^ v := by
    unfold r
    rw [← pow_succ', ← pow_add, show w - v - 1 + 1 + v = w by omega]
  have hU := Layout.exists_tree a (w + v)
  rw [pow_add, Nat.mul_comm (2 ^ w)] at hU
  obtain ⟨U, hU⟩ := hU
  obtain ⟨T, hT⟩ := Layout.exists_tree a w
  obtain ⟨L, hL⟩ := Layout.exists_copies (tree w a) (2 ^ v)
  exact M.assemble (L.nest T) U (M.regroup h) (read_parallel L T hL hT) (U.read_sort hU) hc hn

private theorem single {f : Val b → Val b}
    (h : M.Runs (copies b 1) (copies b 1) (mapCopies f 1) m) : M.Runs b b f m :=
  by
    have he := M.post (M.pre h (.unit' _)) (.unit _)
    exact he

theorem sort_lift {v w : ℕ} (hw : 2 * v + 1 ≤ w)
    (h : M.Runs (copies (tree w a) (2 ^ v)) (copies (tree w a) (2 ^ v))
      (mapCopies (sortTree w) (2 ^ v)) m) :
    M.Runs (tree (w + v) a) (tree (w + v) a) (sortTree (w + v)) (4 * m) := by
  apply M.single
  apply M.sort_lift_batch hw
  rwa [mul_one]

theorem sort_lift_iterate {v w : ℕ} (hw : 2 ≤ w) (k : ℕ)
    (hv : 2 ^ k * (w + v - 2) ≤ 3 ^ k * (w - 2))
    (h : M.Runs (copies (tree w a) (2 ^ v)) (copies (tree w a) (2 ^ v))
      (mapCopies (sortTree w) (2 ^ v)) m) :
    M.Runs (tree (w + v) a) (tree (w + v) a) (sortTree (w + v)) (4 ^ k * m) := by
  induction k generalizing v w m with
  | zero =>
    have : v = 0 := by simp only [pow_zero, one_mul] at hv; omega
    subst v
    simpa using M.single h
  | succ k ih =>
    by_cases small : 2 * v + 1 ≤ w
    · apply M.mono (M.sort_lift small h)
      exact Nat.mul_le_mul_right m (by rw [pow_succ]; have := Nat.one_le_pow k 4 (by decide); omega)
    let d := (w - 1) / 2
    have hi : 2 * d + 1 ≤ w := by omega
    have he : d + (v - d) = v := by omega
    have ha : w + d + (v - d) = w + v := by omega
    have hb : 3 * (w - 2) ≤ 2 * (w + d - 2) := by omega
    have hbound : 2 ^ k * (w + d + (v - d) - 2) ≤ 3 ^ k * (w + d - 2) := by
      rw [ha, ← Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
      calc
        _ = 2 ^ (k + 1) * (w + v - 2) := by rw [pow_succ', mul_assoc]
        _ ≤ 3 ^ (k + 1) * (w - 2) := hv
        _ ≤ 3 ^ k * (2 * (w + d - 2)) := by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ hb
        _ = _ := by rw [mul_left_comm]
    have h₁ := sort_lift_batch (t := 2 ^ (v - d)) (M := M) (a := a) (m := m) hi (by
      rwa [← pow_add, he])
    have h₂ := ih (by omega : 2 ≤ w + d) hbound h₁
    rwa [ha, ← mul_assoc, ← pow_succ] at h₂

end Model

variable {F : Type} [Field F] {a : Wire} [LinearOrder (Val a)] {m t : ℕ}

theorem sort_lift_batch {v w : ℕ} (hw : 2 * v + 1 ≤ w)
    (h : DNet F (copies (tree w a) (2 ^ v * t)) (copies (tree w a) (2 ^ v * t))
      (mapCopies (sortTree w) (2 ^ v * t)) m) :
    DNet F (copies (tree (w + v) a) t) (copies (tree (w + v) a) t)
      (mapCopies (sortTree (w + v)) t) (4 * m) :=
  (trivalent F).sort_lift_batch hw h

theorem sort_lift {v w : ℕ} (hw : 2 * v + 1 ≤ w)
    (h : DNet F (copies (tree w a) (2 ^ v)) (copies (tree w a) (2 ^ v))
      (mapCopies (sortTree w) (2 ^ v)) m) :
    DNet F (tree (w + v) a) (tree (w + v) a) (sortTree (w + v)) (4 * m) :=
  (trivalent F).sort_lift hw h

theorem sort_lift_iterate {v w : ℕ} (hw : 2 ≤ w) (k : ℕ)
    (hv : 2 ^ k * (w + v - 2) ≤ 3 ^ k * (w - 2))
    (h : DNet F (copies (tree w a) (2 ^ v)) (copies (tree w a) (2 ^ v))
      (mapCopies (sortTree w) (2 ^ v)) m) :
    DNet F (tree (w + v) a) (tree (w + v) a) (sortTree (w + v)) (4 ^ k * m) :=
  (trivalent F).sort_lift_iterate hw k hv h

theorem sort_lift_three {v w : ℕ} (hw : 40 ≤ w) (hv : v ≤ 3 * w / 2)
    (h : DNet F (copies (tree w a) (2 ^ v)) (copies (tree w a) (2 ^ v))
      (mapCopies (sortTree w) (2 ^ v)) m) :
    DNet F (tree (w + v) a) (tree (w + v) a) (sortTree (w + v)) (64 * m) :=
  sort_lift_iterate (by omega) 3 (by omega) h

end OAI.LinearAlgebra.MatrixExponent.Columns
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

open Filter

private theorem lift_range {w v k : ℕ} (hw : 5 ≤ w) (h : 2 * (w + v) ≤ 2 ^ k * (w + 1)) :
    2 ^ (2 * k) * (w + v - 2) ≤ 3 ^ (2 * k) * (w - 2) := by
  have hb : w + v - 2 ≤ 2 ^ k * (w - 2) := by
    have hm := h.trans (Nat.mul_le_mul_left (2 ^ k) (show w + 1 ≤ 2 * (w - 2) by omega))
    rw [mul_left_comm (2 ^ k)] at hm
    omega
  calc
    _ ≤ 2 ^ (2 * k) * (2 ^ k * (w - 2)) := Nat.mul_le_mul_left _ hb
    _ = 8 ^ k * (w - 2) := by rw [pow_mul, ← mul_assoc, ← mul_pow]; rfl
    _ ≤ 3 ^ (2 * k) * (w - 2) := by rw [pow_mul]; gcongr; decide

theorem parameters {s : ℝ} (hs : 0 < s) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in atTop, ∀ v : ℕ,
      (v : ℝ) ≤ ((w + 1 : ℕ) : ℝ) ^ (1 + η) →
      ∃ k j : ℕ, 2 * (w + v) ≤ 2 ^ k * (w + 1) ∧ 2 ^ j * (w + v - 2) ≤ 3 ^ j * (w - 2) ∧
        (4 : ℝ) ^ k * 4 ^ j * 100000000 * ((w + 1 : ℕ) : ℝ) ^ η ≤ (w : ℝ) ^ s := by
  let η := s / 15
  have hη : 0 < η := by positivity
  refine ⟨η, hη, ?_⟩
  have ht : Tendsto (fun w : ℕ => (w : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 5, ht.eventually_ge_atTop (8 ^ 6 * 100000000)] with w hw hlarge
  intro v hv
  have hw' : 5 ≤ (w : ℝ) := by exact_mod_cast hw
  let A := ((w + 1 : ℕ) : ℝ) ^ η
  let z := (w : ℝ) ^ η
  have hA : 1 ≤ A := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ w + 1)) hη.le
  have hAz : A ≤ z ^ 2 := by
    calc
      A ≤ ((w : ℝ) ^ 2) ^ η := Real.rpow_le_rpow (by positivity) (by push_cast; nlinarith) hη.le
      _ = z ^ 2 := by
        rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
  obtain ⟨l, hlo, hhi⟩ := exists_nat_pow_near (by linarith : 1 ≤ 4 * A) (by norm_num : 1 < (2 : ℝ))
  let k := l + 1
  have hk : (2 : ℝ) ^ k ≤ 8 * A := by unfold k; rw [pow_succ]; linarith
  have hwidth : 2 * (w + v) ≤ 2 ^ k * (w + 1) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one] at hv
    change (v : ℝ) ≤ ((w + 1 : ℕ) : ℝ) * A at hv
    have hp := mul_le_mul_of_nonneg_right hhi.le (by positivity : (0 : ℝ) ≤ w + 1)
    have : (2 : ℝ) * (w + v) ≤ (2 : ℝ) ^ k * (w + 1) := by
      push_cast at hv
      unfold k
      nlinarith only [hw', hv, hp, hA]
    exact_mod_cast this
  refine ⟨k, 2 * k, hwidth, lift_range hw hwidth, ?_⟩
  calc
    _ = ((2 : ℝ) ^ k) ^ 6 * 100000000 * A := by
      rw [pow_mul, ← mul_pow, pow_right_comm]
      norm_num [A]
    _ ≤ (8 * z ^ 2) ^ 6 * 100000000 * z ^ 2 := by
      gcongr
      exact hk.trans (by gcongr)
    _ = (8 ^ 6 * 100000000) * z ^ 14 := by ring
    _ ≤ z * z ^ 14 := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = (w : ℝ) ^ s := by
      rw [← pow_succ', ← Real.rpow_mul_natCast (by positivity : 0 ≤ (w : ℝ))]
      congr 1
      unfold η
      ring

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable (F : Type) [Field F] {a b : Wire} (E : Val .bit → Val a → Val b)
  (hE : Function.Injective (Function.uncurry E))

include hE in
private theorem enc_eq (p q : Bool) (x y : Val a) :
    E p x = E q y ↔ p = q ∧ x = y := by
  exact (hE.eq_iff (a := (p, x)) (b := (q, y))).trans Prod.ext_iff

open Classical in
private noncomputable def term (B : List (Val a)) (w : ℕ) (A : Val (tree w a)) (z : Val (tree w .bit)) : F :=
  sign F w z * if (B.map (E false)).Disjoint (flatten w (zipRows E w z A)) then 1 else 0

open Classical in
include hE in
private theorem sum_term (B : List (Val a)) (w : ℕ) (A : Val (tree w a)) :
    (∑ z, term F E B w A z) = if flatten w A ⊆ B then 1 else 0 := by
  induction w with
  | zero =>
    rw [Fintype.sum_bool]
    by_cases h : A ∈ B <;>
      simp [term, sign, flatten, zipRows, List.disjoint_singleton, enc_eq E hE, h]
  | succ w ih =>
    have split (z : Val (tree (w + 1) .bit)) :
        term F E B (w + 1) A z = term F E B w A.1 z.1 * term F E B w A.2 z.2 := by
      simp only [term, sign, flatten, zipRows, List.disjoint_append_right, ite_and,
        mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
      simp only [← ite_and, and_comm]
    simp_rw [split]
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, ih, ih]
    simp only [flatten, List.append_subset, ite_and, ite_mul, one_mul, zero_mul]

include hE in

theorem cancel (w : ℕ) (A B : Val (tree w a)) (hA : (flatten w A).Nodup) :
    (∑ z : Val (tree w .bit), sign F w z *
      (if (flatten (w + 1) (tested E w A B z)).Nodup then 1 else 0)) = permuted F w A B := by
  classical
  have row (p q : Bool) (x y : Val a) (h : E p x = E q y) : x = y :=
    ((enc_eq E hE p q x y).mp h).2
  have inj : Function.Injective (E false) := row false false
  have hd (z : Val (tree w .bit)) := nodup_zipRows E row w z A hA
  simp only [tested, flatten, flatten_mapRows, List.nodup_append', List.nodup_map_iff inj,
    hd, true_and, permuted]
  by_cases hB : (flatten w B).Nodup
  · have hp : (flatten w B).Perm (flatten w A) ↔ flatten w A ⊆ flatten w B :=
      ⟨fun h => h.symm.subset,
       fun h => ((hA.subperm h).perm_of_length_le (by simp [length_flatten])).symm⟩
    simpa only [hB, true_and, hp, term] using sum_term F E hE (flatten w B) w A
  · have hp : ¬ (flatten w B).Perm (flatten w A) := fun h => hB (h.symm.nodup hA)
    simp [hB, hp]

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a b : Wire} {w t m : ℕ}

private def distinct (F : Type) [Field F] (w : ℕ) (a : Wire) (x : Val (tree w a))
    (_ : Val .unit) : F :=
  if (flatten w x).Nodup then 1 else 0

private theorem batch_distinct (h : Realizes F w t m) :
    Batch (distinct F w (word (2 * w))) t m := by
  obtain ⟨v, hv, rfl⟩ := h
  refine ⟨v, Nat.le_add_right _ _, hv.rewire (.listCopies w t) (.unitCopies t) ?_⟩
  intro x y
  exact power_distinct F w t x _

private theorem prepare_comp (E : Val .bit → Val (row w a) → Val b)
    (h : Function.Injective (Function.uncurry E)) :
    (fun x y => ∑ z, prepare E F x z * distinct F (w + 1) b z y) = tag F w a := by
  funext x y
  simp only [prepare, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ite_mul, one_mul, zero_mul, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact cancel F E h w _ _ (label_nodup w x.1)

theorem tag_of_distinct (h : Realizes F (w + 1) t m) :
    Batch (tag F w (word (w + 1))) t (m + 3 * t * listBits (w + 1)) := by
  obtain ⟨f, hf, hi⟩ := Rewire.exists_of_width
    (a := .pair .bit (row w (word (w + 1)))) (b := word (2 * (w + 1)))
    (by simp only [wd, wd_word]; omega)
  let E : Val .bit → Val (row w (word (w + 1))) → Val (word (2 * (w + 1))) := fun i x => f (i, x)
  obtain ⟨v, hv, hg⟩ := prepare_net (F := F) E hf
  have hp := (Batch.of_net hg t).comp (batch_distinct h)
  rw [prepare_comp E hi] at hp
  apply hp.mono
  calc
    t * v + m ≤ t * (2 ^ w * (5 * w + 6 * wd (word (w + 1)) + 4)) + m :=
      Nat.add_le_add_right (Nat.mul_le_mul_left t hv) m
    _ ≤ m + 3 * t * listBits (w + 1) := by
      rw [wd_word, listBits, pow_succ]
      ring_nf
      omega

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a : Wire} {s t m : ℕ}

private def repeatRow (x : Val a) : (n : ℕ) → Val (copies a n)
  | 0 => ()
  | n + 1 => (x, repeatRow x n)

private theorem repeat_ok {k : Val a → Val .unit → F} {x : Val a} (h : k x () = 1)
    (n : ℕ) : power k n (repeatRow x n) (unitCopies n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power, repeatRow, unitCopies, h, ih, mul_one]

theorem Batch.truncate {k : Val a → Val .unit → F} (h : Batch k t m) (hst : s ≤ t)
    (x : Val a) (hx : k x () = 1) : Batch k s (m + t * wd a) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hst
  obtain ⟨v, hv, h⟩ := h
  let z := repeatRow x u
  have p := ((literal_net F _ z).par (DNet.id F (copies a s))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  obtain ⟨n, hn, g⟩ := p.post (.appendCopies a u s)
  have out := (Rewire.copiesUnit s).comp (Rewire.unitCopies (s + u))
  refine ⟨n + v, ?_, ?_⟩
  · simp only [wd_copies, add_mul] at hn ⊢
    omega
  · convert g.comp (h.post out) using 1
    funext y r
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← eq_unitCopies _ (appendCopies .unit u s (unitCopies u, r)), power_append]
    rw [repeat_ok hx, one_mul]

theorem tag_truncate {w : ℕ} (h : Batch (tag F w a) t m) (hst : s ≤ t) :
    Batch (tag F w a) s (m + t * 2 ^ w * (w + 2 * wd a)) := by
  let A := (bits (tree w a)).symm (fun _ => false)
  have h' := h.truncate hst (A, label w A) (by simp [tag, permuted])
  apply h'.mono
  simp only [wd, wd_tree, row, wd_word]
  exact le_of_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {w t m v k j : ℕ}

private theorem bit_cost (h : Realizes F (w + 1) t m) :
    t * 2 ^ w * (w + 1) ≤ m := by
  obtain ⟨z, _, rfl⟩ := h
  rw [listBits, pow_succ]
  ring_nf
  omega

private theorem small_tags (h : Realizes F (w + 1) t m) (ht : 2 ^ v ≤ t) :
    Batch (tag F w (word (w + 1))) (2 ^ v) (5 * m) := by
  apply (tag_truncate (tag_of_distinct h) ht).mono
  obtain ⟨z, _, rfl⟩ := h
  rw [wd_word, listBits, pow_succ]
  ring_nf
  omega

private theorem slice_cost (k : ℕ) : (6 * k + 2) * 2 ^ k ≤ 8 * 4 ^ k := by
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  calc
    _ ≤ (8 * 2 ^ k) * 2 ^ k := by gcongr; omega
    _ = _ := by rw [mul_assoc, ← mul_pow]; rfl

theorem transfer (h : Realizes F (w + 1) t m) (hw : 2 ≤ w) (ht : 2 ^ v ≤ t)
    (hk : 2 * (w + v) ≤ 2 ^ k * (w + 1)) (hj : 2 ^ j * (w + v - 2) ≤ 3 ^ j * (w - 2)) :
    ∃ l ≤ 1000000 * 4 ^ k * 4 ^ j * m,
      Net F (inputs (w + v) (word (w + v))) .unit (tag F (w + v) (word (w + v))) l := by
  let a := row (w + v) (word (w + v))
  have hwidth : wd a = 2 * (w + v) := by simp only [a, wd, wd_word]; omega
  have hpow : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
  have hunit : w + 1 ≤ 4 ^ k * (w + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hwide : wd a ≤ 4 ^ k * (w + 1) := hwidth.le.trans
    (hk.trans (Nat.mul_le_mul_right _ hpow))
  have hbits : 2 ^ v * 2 ^ w * (w + 1) ≤ m :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans (bit_cost h)
  have htag : Batch (tag F w a) (2 ^ v) (21 * 4 ^ k * m) := by
    refine (tag_slices (small_tags h ht) k (by rw [wd_word, hwidth]; exact hk)).mono ?_
    rw [wd_word]
    calc
      _ ≤ 4 ^ k * (5 * m) + (8 * 4 ^ k) * 2 ^ v * 2 ^ w * (2 * (w + 1)) := by
        have := slice_cost k
        gcongr
        omega
      _ = 4 ^ k * (5 * m) + 16 * 4 ^ k * (2 ^ v * 2 ^ w * (w + 1)) := by ring
      _ ≤ 4 ^ k * (5 * m) + 16 * 4 ^ k * m := by gcongr
      _ = _ := by ring
  obtain ⟨o, cmp⟩ := exists_comparator F a
  let : LinearOrder (Val a) := o
  have hs := Columns.sort_lift_iterate hw j hj (sort_of_tag htag cmp)
  have H : wd a + w + 100 * (wd a + 1) + 1 ≤ 203 * (4 ^ k * (w + 1)) := by omega
  have hs' := hs.mono (n := 203021 * 4 ^ k * 4 ^ j * m) (by
    calc
      _ ≤ 4 ^ j * (21 * 4 ^ k * m + 1000 * 2 ^ v * 2 ^ w * (203 * (4 ^ k * (w + 1)))) := by gcongr
      _ = 4 ^ j * (21 * 4 ^ k * m + 203000 * 4 ^ k * (2 ^ v * 2 ^ w * (w + 1))) := by ring
      _ ≤ 4 ^ j * (21 * 4 ^ k * m + 203000 * 4 ^ k * m) := by gcongr
      _ = _ := by ring)
  obtain ⟨l, hl, hl'⟩ := tag_of_sort hs'
  refine ⟨l, hl.trans ?_, hl'⟩
  have he : w + v + wd (word (w + v)) ≤ 4 ^ k * (w + 1) := by rw [wd_word]; omega
  calc
    _ ≤ 2 * (203021 * 4 ^ k * 4 ^ j * m) + 3 * 2 ^ (w + v) * (4 ^ k * (w + 1)) := by gcongr
    _ = 2 * (203021 * 4 ^ k * 4 ^ j * m) + 3 * 4 ^ k * (2 ^ v * 2 ^ w * (w + 1)) := by rw [pow_add]; ring
    _ ≤ 2 * (203021 * 4 ^ k * 4 ^ j * m) + 3 * 4 ^ k * (4 ^ j * m) := by
      have : m ≤ 4 ^ j * m := Nat.le_mul_of_pos_left _ (by positivity)
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hbits.trans this)) _
    _ ≤ _ := by ring_nf; omega

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

open Filter

private theorem space {w v t : ℕ} (hw : 2 ≤ w) (ht : t < 2 ^ (v + 1)) :
    t * listBits (w + 1) < 100 * 2 ^ (w + v) * (w + v) := by
  calc
    _ < 2 ^ (v + 1) * listBits (w + 1) := Nat.mul_lt_mul_of_pos_right ht (by unfold listBits; positivity)
    _ = 2 ^ (w + v) * (8 * (w + 1)) := by unfold listBits; rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ (w + v) * (100 * (w + v)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

variable {F : Type} [Field F]

theorem manyList_full (h : Hard F) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in atTop, ∀ t m : ℕ,
      1 ≤ t → (t : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) → Realizes F w t m →
      (t : ℝ) * listBits w * (w : ℝ) ^ η < m := by
  obtain ⟨σ, hs, hlower⟩ := h
  obtain ⟨η, hη, hparam⟩ := parameters hs
  obtain ⟨W, hW⟩ := eventually_atTop.mp (hlower.and hparam)
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_ge_atTop (W + 3)] with n hn t m ht hmax hnet
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let v := Nat.log 2 t
  have hv : 2 ^ v ≤ t := Nat.pow_log_le_self _ (by omega)
  have hv' : (v : ℝ) ≤ ((w + 1 : ℕ) : ℝ) ^ (1 + η) := by
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
    rw [Real.rpow_natCast]
    exact (show (2 : ℝ) ^ v ≤ t by exact_mod_cast hv).trans hmax
  obtain ⟨k, j, hk, hj, he⟩ := (hW w (by omega)).2 v hv'
  obtain ⟨l, hl, hperm⟩ := transfer hnet (by omega) hv hk hj
  have hsize : (t : ℝ) * listBits (w + 1) < 100 * (2 : ℝ) ^ (w + v) * (w + v : ℕ) := by
    exact_mod_cast space (by omega : 2 ≤ w) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t)
  let C := 1000000 * (4 : ℝ) ^ k * 4 ^ j
  have hC : 0 < C := by unfold C; positivity
  apply (mul_lt_mul_iff_right₀ hC).mp
  calc
    _ < C * (100 * (2 : ℝ) ^ (w + v) * (w + v : ℕ) * ((w + 1 : ℕ) : ℝ) ^ η) := by gcongr
    _ = (2 : ℝ) ^ (w + v) * (w + v : ℕ) *
        ((4 : ℝ) ^ k * 4 ^ j * 100000000 * ((w + 1 : ℕ) : ℝ) ^ η) := by unfold C; ring
    _ ≤ (2 : ℝ) ^ (w + v) * (w + v : ℕ) * (w : ℝ) ^ σ := by gcongr
    _ ≤ (2 : ℝ) ^ (w + v) * (w + v : ℕ) * ((w + v : ℕ) : ℝ) ^ σ := by gcongr; omega
    _ ≤ l := (hW (w + v) (by omega)).1 l hperm
    _ ≤ C * m := by unfold C; exact_mod_cast hl

theorem manyList_of_tag (h : Hard F) : ManyList (Realizes F) := by
  obtain ⟨η, he, hl⟩ := manyList_full h
  refine ⟨η, he, ?_⟩
  have grow := (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [hl, eventually_ge_atTop 1, grow.eventually_ge_atTop 3] with w hlow hw hg t m ht hi hr
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  have ht' : t ≤ 2 ^ (w + w + w) := by
    apply hi.trans
    unfold listBits
    rw [pow_add, pow_add]
    gcongr
    · exact Nat.le_pow hw
    · exact Nat.lt_two_pow_self.le
  have hmax : (t : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) := by
    calc
      _ ≤ (2 : ℝ) ^ (w + w + w) := by exact_mod_cast ht'
      _ ≤ _ := by
        rw [← Real.rpow_natCast, Real.rpow_add hw', Real.rpow_one]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        change 3 ≤ (w : ℝ) ^ η at hg
        nlinarith
  exact (hlow t m ht hmax hr).trans_le (by linarith)

end OAI.LinearAlgebra.MatrixExponent.Tagged
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent
namespace Net

variable {F : Type} [Field F]

theorem cup (F : Type) [Field F] (a : Wire) :
    Net F .unit (.pair a a) (fun _ y => if y.1 = y.2 then 1 else 0) (wd a) := by
  induction a with
  | bit => exact .table _ _ _ (by decide)
  | unit => exact (Net.empty (F := F)).post (.unit _)
  | pair a b ha hb =>
    simpa only [wd, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul] using
      ((ha.par hb).pre (.unit' _)).post (.middle a b a b)

theorem curry {a b : Wire} {k : Val a → Val b → F} {m : ℕ}
    (h : Net F (.pair a b) .unit (fun x _ => k x.1 x.2) m) :
    Net F a b k (m + wd b) := by
  have g := ((h.par (cup F b)).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using g.trace

private def Enabled (F : Type) [Field F] (a : Wire) : Prop :=
  ∀ k : Val a → F, ∃ m, Net F (.pair .bit a) .unit (fun x _ => if x.1 then k x.2 else 1) m ∧
    m + wd a + 5 ≤ 6 * 2 ^ wd a

private theorem enabled_bit {a : Wire} (h : Enabled F a) : Enabled F (.pair .bit a) := by
  intro k
  obtain ⟨m, lo, hm⟩ := h (fun x => k (false, x))
  obtain ⟨n, hi, hn⟩ := h (fun x => k (true, x))
  have zero := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && !x.2) (by decide)
  have one := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide)
  obtain ⟨v, hv, split⟩ :=
    (((zero.pair one).par (DNet.dup F a)).pre (.assoc' .bit .bit a)).post (.middle .bit .bit a a)
  refine ⟨v + (m + n), ?_, ?_⟩
  · have H := (split.comp (lo.par hi)).post (.unit' _)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at H
    convert H using 1
    funext ⟨b, c, x⟩ y
    cases b <;> cases c <;> simp
  · simp only [wd, pow_add, pow_one] at hv ⊢
    omega

private theorem enabled_extend (a : Wire) {b : Wire} (h : Enabled F b) :
    Enabled F (.pair a b) := by
  induction a generalizing b with
  | bit => exact enabled_bit h
  | unit =>
    intro k
    obtain ⟨m, H, hm⟩ := h (fun x => k ((), x))
    exact ⟨m, H.pre ((Rewire.id _).par ((Rewire.swap _ _).comp (.unit _))),
      by simpa only [wd, Nat.zero_add] using hm⟩
  | pair a c ha hc =>
    intro k
    obtain ⟨m, H, hm⟩ := ha (hc h) (fun x => k ((x.1, x.2.1), x.2.2))
    exact ⟨m, H.pre ((Rewire.id _).par (.assoc _ _ _)),
      by simpa only [wd, Nat.add_assoc] using hm⟩

private theorem dense_weight (a : Wire) (k : Val a → F) :
    ∃ m, Net F a .unit (fun x _ => k x) m ∧ m ≤ 6 * 2 ^ wd a := by
  have base : Enabled F .unit := fun _ => ⟨1, .table _ _ _ (by decide), by decide⟩
  obtain ⟨m, H, hm⟩ := enabled_extend a base (fun x => k x.1)
  have pin := DNet.table F .unit .bit (fun _ => true) (by decide)
  obtain ⟨v, hv, G⟩ := (pin.par (DNet.id F a)).pre ((Rewire.unit' a).comp (.swap _ _))
  refine ⟨v + m, ?_, by simp only [wd, Nat.add_zero] at hm; omega⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using
    G.comp (H.pre ((Rewire.id _).par (.unit' _)))

theorem dense (a b : Wire) (k : Val a → Val b → F) :
    ∃ m, Net F a b k m ∧ m ≤ 8 * 2 ^ (wd a + wd b) := by
  obtain ⟨m, H, hm⟩ := dense_weight (.pair a b) (fun x => k x.1 x.2)
  refine ⟨m + wd b, H.curry, ?_⟩
  have := Nat.lt_two_pow_self (n := wd a + wd b)
  simp only [wd] at hm
  omega

end Net
end OAI.LinearAlgebra.MatrixExponent
end

section
section
namespace OAI.LinearAlgebra.MatrixExponent

structure Representation (F L : Type) [Field F] [Field L] [Algebra F L] where
  wire : Wire
  root : Val wire
  M : L →ₗ[F] Matrix (Val wire) (Val wire) F
  mul : ∀ u v, M (u * v) = M u * M v
  scalar : ∀ x, M (algebraMap F L x) root root = x
  width : 2 ^ wd wire ≤ 2 * Module.finrank F L

private theorem card_word (n : ℕ) : Fintype.card (Val (word n)) = 2 ^ n := by
  induction n with
  | zero => change Fintype.card Unit = 1; simp
  | succ n ih =>
    change Fintype.card (Bool × Val (word n)) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ']

theorem exists_representation (F L : Type) [Field F] [Field L] [Algebra F L]
    [Module.Finite F L] : Nonempty (Representation F L) := by
  classical
  let d := Module.finrank F L
  have hd : 0 < d := Module.finrank_pos
  let c := Nat.clog 2 d
  have hl : d ≤ 2 ^ c := Nat.le_pow_clog (by decide) d
  have hu : 2 ^ c ≤ 2 * d := by
    cases hc : c with
    | zero => simp only [pow_zero]; omega
    | succ n =>
      have hn : n < Nat.clog 2 d := by change n < c; omega
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_lt_of_lt_clog hn).le
  let I := Fin d ⊕ Fin (2 ^ c - d)
  let e : I ≃ Val (word c) := Fintype.equivOfCardEq (by
    rw [card_word]
    simp only [I, Fintype.card_sum, Fintype.card_fin]
    omega)
  let A := Algebra.leftMulMatrix (Module.finBasis F L)
  let B : L →ₗ[F] Matrix I I F :=
    { toFun := fun x => Matrix.fromBlocks (A x) 0 0 0
      map_add' := by intros; simp [I, Matrix.fromBlocks_add]
      map_smul' := by intros; simp [I, Matrix.fromBlocks_smul] }
  let E := Matrix.reindexAlgEquiv F F e
  let i : Fin d := ⟨0, hd⟩
  refine ⟨⟨word c, e (.inl i), E.toLinearMap.comp B, ?_, ?_, ?_⟩⟩
  · intro x y
    change E (B (x * y)) = E (B x) * E (B y)
    rw [← map_mul]
    apply congrArg E
    simp [B, I, Matrix.fromBlocks_multiply]
  · intro x
    change B (algebraMap F L x) (e.symm (e (.inl i))) (e.symm (e (.inl i))) = x
    rw [Equiv.symm_apply_apply]
    change A (algebraMap F L x) i i = x
    rw [A.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  · rw [wd_word]
    exact hu

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a b c d : Wire} {m n : ℕ}

namespace Representation

variable (R : Representation F L)

private def cost : ℕ := 8 * 2 ^ (wd R.wire + wd R.wire)

private def lifted (k : Val a → Val b → L) :
    Val (.pair a R.wire) → Val (.pair b R.wire) → F :=
  fun x y => R.M (k x.1 y.1) x.2 y.2

private def Chain (a b : Wire) (k : Val a → Val b → L) (m : ℕ) : Prop :=
  (∃ g, Net F a b g 0 ∧ k = fun x y => algebraMap F L (g x y)) ∨
    ∃ v, Net F (.pair a R.wire) (.pair b R.wire) (R.lifted k) v ∧
      v + R.cost ≤ 9 * R.cost * m

variable {R}

private theorem Chain.pre {f : Val a → Val b} {k : Val b → Val c → L}
    (h : R.Chain b c k m) (hf : Rewire a b f) : R.Chain a c (fun x y => k (f x) y) m := by
  rcases h with ⟨g, hg, rfl⟩ | ⟨v, hv, hbound⟩
  · exact .inl ⟨_, hg.pre hf, rfl⟩
  · exact .inr ⟨v, hv.pre (hf.par (.id _)), hbound⟩

private theorem Chain.post {f : Val c → Val b} {k : Val a → Val b → L}
    (h : R.Chain a b k m) (hf : Rewire c b f) : R.Chain a c (fun x y => k x (f y)) m := by
  rcases h with ⟨g, hg, rfl⟩ | ⟨v, hv, hbound⟩
  · exact .inl ⟨_, hg.post hf, rfl⟩
  · exact .inr ⟨v, hv.post (hf.par (.id _)), hbound⟩

private theorem swapTail (a b c : Wire) :
    Rewire (.pair (.pair a b) c) (.pair (.pair a c) b)
      (fun x => ((x.1.1, x.2), x.1.2)) :=
  (Rewire.assoc a b c).comp (((Rewire.id a).par (.swap b c)).comp (.assoc' _ _ _))

private theorem Chain.trace {k : Val (.pair a c) → Val (.pair b c) → L}
    (h : R.Chain (.pair a c) (.pair b c) k m) :
    R.Chain a b (fun x y => ∑ z : Val c, k (x, z) (y, z)) m := by
  rcases h with ⟨g, hg, rfl⟩ | ⟨v, hv, hbound⟩
  · exact .inl ⟨_, hg.trace, by simp only [map_sum]⟩
  · refine .inr ⟨v, ?_, hbound⟩
    unfold lifted
    simpa only [lifted, map_sum, Matrix.sum_apply] using
      ((hv.pre (swapTail a R.wire c)).post (swapTail b R.wire c)).trace

private theorem Chain.par {k : Val a → Val b → L} {l : Val c → Val d → L}
    (h : R.Chain a b k m) (i : R.Chain c d l n) :
    R.Chain (.pair a c) (.pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) (m + n) := by
  rcases h with ⟨g, hg, rfl⟩ | ⟨u, hu, hbound⟩ <;>
    rcases i with ⟨f, hf, rfl⟩ | ⟨v, hv, ibound⟩
  · exact .inl ⟨_, hg.par hf, by simp only [map_mul]⟩
  · refine .inr ⟨0 + v, ?_, by rw [mul_add]; omega⟩
    unfold lifted
    simpa only [lifted, ← Algebra.smul_def, map_smul, Matrix.smul_apply, smul_eq_mul] using
      ((hg.par hv).pre (.assoc a c R.wire)).post (.assoc b d R.wire)
  · refine .inr ⟨u + 0, ?_, by rw [mul_add]; omega⟩
    have aux (s : L) (t : F) (x y : Val R.wire) :
        R.M (s * algebraMap F L t) x y = R.M s x y * t := by
      rw [mul_comm, ← Algebra.smul_def, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
    unfold lifted
    simpa only [lifted, aux] using
      ((hu.par hf).pre (swapTail a c R.wire)).post (swapTail b d R.wire)
  · refine .inr ⟨u + v, ?_, by rw [mul_add]; omega⟩
    let i := R.wire
    have left (p q : Wire) := (Rewire.assoc (.pair p q) i i).comp (.middle p q i i)
    have right := (swapTail (.pair b d) i i).comp (left b d)
    unfold lifted
    simpa only [lifted, R.mul, Matrix.mul_apply] using
      (((hu.par hv).pre (left a c)).post right).trace

variable (R)

private theorem chain {k : Val a → Val b → L} (h : Net L a b k m) : R.Chain a b k m := by
  induction h with
  | empty => exact .inl ⟨_, .empty, by simp⟩
  | table a b k hk =>
    obtain ⟨v, hv, hb⟩ := Net.dense (.pair a R.wire) (.pair b R.wire) (R.lifted k)
    refine .inr ⟨v, hv, ?_⟩
    have ht : v ≤ 8 * R.cost := calc
      v ≤ 8 * 2 ^ (3 + (wd R.wire + wd R.wire)) := hb.trans (by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right (by decide)
        simp only [wd]
        omega)
      _ = 8 * R.cost := by rw [pow_add]; rfl
    omega
  | par _ _ h i => exact h.par i
  | comp _ _ h i => exact ((h.par i).post (.swap _ _)).trace
  | trace _ h => exact h.trace
  | pre _ hf h => exact h.pre hf
  | post _ hf h => exact h.post hf

private theorem descend {k : Val a → Val b → F}
    (h : Net L a b (fun x y => algebraMap F L (k x y)) m) :
    ∃ v, Net F a b k v ∧ v ≤ 9 * R.cost * m := by
  rcases R.chain h with ⟨g, hg, he⟩ | ⟨v, hv, hb⟩
  · have : k = g := funext fun x => funext fun y =>
      (algebraMap F L).injective (congrFun (congrFun he x) y)
    exact ⟨0, this.symm ▸ hg, Nat.zero_le _⟩
  · obtain ⟨p, hp, hp'⟩ := Net.dense R.wire R.wire
      (fun x y => if x = R.root ∧ y = R.root then (1 : F) else 0)
    refine ⟨v + p, ?_, (Nat.add_le_add_left hp' v).trans hb⟩
    have g := ((hv.par hp).post (swapTail b R.wire R.wire)).trace.trace
    simpa only [lifted, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, R.scalar] using g

private theorem cost_le : R.cost ≤ 32 * Module.finrank F L ^ 2 := by
  unfold cost
  rw [pow_add]
  calc
    _ ≤ 8 * ((2 * Module.finrank F L) * (2 * Module.finrank F L)) :=
      Nat.mul_le_mul_left 8 (Nat.mul_le_mul R.width R.width)
    _ = _ := by ring

end Representation

theorem Net.descend [Module.Finite F L] {k : Val a → Val b → F}
    (h : Net L a b (fun x y => algebraMap F L (k x y)) m) :
    ∃ v, Net F a b k v ∧ v ≤ 288 * Module.finrank F L ^ 2 * m := by
  obtain ⟨R⟩ := exists_representation F L
  obtain ⟨v, hv, hb⟩ := R.descend h
  refine ⟨v, hv, hb.trans ?_⟩
  calc
    _ ≤ 9 * (32 * Module.finrank F L ^ 2) * m :=
      Nat.mul_le_mul_right m (Nat.mul_le_mul_left 9 R.cost_le)
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Install

def Depends {I J : Type} (f : (I → Bool) → (J → Bool)) (R : ℕ) : Prop :=
  ∀ i : J, ∃ S : Finset I, S.card ≤ R ∧ ∀ x y, (∀ j ∈ S, x j = y j) → f x i = f y i

def BNet (F : Type) [Field F] {I J : Type} (f : (I → Bool) → (J → Bool)) (m : ℕ) : Prop :=
  ∀ (a b : Wire) (i : I ≃ slots a) (j : J ≃ slots b),
    DNet F a b (fun x => (bits b).symm (f (bits a x ∘ i) ∘ j.symm)) m

namespace BNet

variable {F I J K : Type} [Field F] {f : (I → Bool) → (J → Bool)} {m n : ℕ}

theorem mono (h : BNet F f m) (le : m ≤ n) : BNet F f n :=
  fun a b i j => (h a b i j).mono le

private noncomputable def names (I : Type) [Fintype I] : I ≃ slots (word (Fintype.card I)) :=
  Fintype.equivOfCardEq (by simp)

theorem comp [Fintype J] {g : (J → Bool) → (K → Bool)} (h : BNet F f m) (k : BNet F g n) :
    BNet F (g ∘ f) (m + n) := by
  intro a c i l
  let b := word (Fintype.card J)
  let j : J ≃ slots b := names J
  simpa only [Function.comp_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
    (h a b i j).comp (k b c j l)

theorem of_layout {a b : Wire} (i : I ≃ slots a) (j : J ≃ slots b)
    (h : DNet F a b (fun x => (bits b).symm (f (bits a x ∘ i) ∘ j.symm)) m) :
    BNet F f m := by
  intro c d k l
  have hp := (h.pre (rewire_reindex (i.symm.trans k))).post (rewire_reindex (l.symm.trans j))
  simpa [reindex, Function.comp_def] using hp

theorem parallel [Fintype I] [Fintype J] [Fintype K] {L : Type} [Fintype L]
    {g : (K → Bool) → (L → Bool)} (h : BNet F f m) (k : BNet F g n) :
    BNet F (fun x => Sum.elim (f (x ∘ Sum.inl)) (g (x ∘ Sum.inr))) (m + n) := by
  let a := word (Fintype.card I)
  let b := word (Fintype.card J)
  let c := word (Fintype.card K)
  let d := word (Fintype.card L)
  apply of_layout (a := .pair a c) (b := .pair b d)
    ((names I).sumCongr (names K)) ((names J).sumCongr (names L))
  exact (h a b (names I) (names J)).par (k c d (names K) (names L))

theorem id (F I : Type) [Field F] [Fintype I] :
    BNet F ((fun x => x) : (I → Bool) → _) (Fintype.card I) := by
  intro a b i j
  rw [Fintype.card_congr i, card_slots]
  exact (DNet.id F a).post (rewire_reindex (j.symm.trans i))

end BNet
end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {F : Type} [Field F] {a b c : Wire}

def project (f : slots b → slots a) (x : Val a) : Val b :=
  (bits b).symm (bits a x ∘ f)

@[simp] theorem bits_project (f : slots b → slots a) (x : Val a) (i : slots b) :
    bits b (project f x) i = bits a x (f i) :=
  congrFun ((bits b).apply_symm_apply _) i

private theorem split {U V : Type} (b : Wire) (f : slots b → U ⊕ V) :
    ∃ (l r : Wire) (e : slots b ≃ slots l ⊕ slots r)
      (u : slots l → U) (v : slots r → V), ∀ j, f j = Sum.map u v (e j) := by
  induction b with
  | unit => exact ⟨.unit, .unit, (Equiv.sumEmpty Empty Empty).symm,
      Empty.elim, Empty.elim, fun j => j.elim⟩
  | bit =>
    rcases h : f () with x | y
    · exact ⟨.bit, .unit, (Equiv.sumEmpty Unit Empty).symm,
        fun _ => x, Empty.elim, fun _ => h⟩
    · exact ⟨.unit, .bit, (Equiv.emptySum Empty Unit).symm,
        Empty.elim, fun _ => y, fun _ => h⟩
  | pair a b ha hb =>
    obtain ⟨l, r, e, u, v, h⟩ := ha (f ∘ Sum.inl)
    obtain ⟨l', r', e', u', v', h'⟩ := hb (f ∘ Sum.inr)
    refine ⟨.pair l l', .pair r r', (e.sumCongr e').trans (Equiv.sumSumSumComm _ _ _ _),
      Sum.elim u u', Sum.elim v v', ?_⟩
    rintro (j | j)
    · specialize h j
      cases he : e j <;> simp_all
    · specialize h' j
      cases he : e' j <;> simp_all

private theorem broadcast (F : Type) [Field F] (n : ℕ) :
    DNet F .bit (word n) (fun x => (bits (word n)).symm (fun _ => x)) (1 + 2 * n) := by
  induction n with
  | zero => exact DNet.discard F .bit
  | succ n ih =>
    exact ((DNet.id F .bit).pair ih).mono (by simp [wd]; omega)

theorem project_net (F : Type) [Field F] (f : slots b → slots a) :
    DNet F a b (project f) (wd a + 2 * wd b) := by
  induction a generalizing b with
  | unit =>
    let e : slots b ≃ slots .unit :=
      ⟨f, Empty.elim, fun i => (f i).elim, fun i => i.elim⟩
    exact ((DNet.id F .unit).post (rewire_reindex e)).mono (Nat.zero_le _)
  | bit =>
    let e : slots b ≃ slots (word (wd b)) := Fintype.equivOfCardEq (by simp)
    have h := (broadcast F (wd b)).post (rewire_reindex e)
    convert h using 1 <;> try rfl
    funext x
    apply (bits b).injective
    funext j
    simp [bits_project, bits_reindex]
    rfl
  | pair a c ha hc =>
    obtain ⟨l, r, e, u, v, h⟩ := split b f
    have hp := ((ha u).par (hc v)).post (rewire_reindex (a := .pair l r) e)
    have hw : wd b = wd l + wd r := by simpa using Fintype.card_congr e
    convert hp.mono (n := wd (.pair a c) + 2 * wd b) (by simp [wd, hw]; omega) using 1
    funext x
    apply (bits b).injective
    funext j
    simp only [bits_project, bits_reindex, h j]
    cases e j with
    | inl i => exact (bits_project u x.1 i).symm
    | inr i => exact (bits_project v x.2 i).symm

private theorem assemble {I : Type} (F : Type) [Field F] (R : ℕ)
    (b : Wire) (f : (I → Bool) → slots b → Bool) (h : Depends f R) :
    ∃ (u : Wire) (p : slots u → I) (g : Val u → Val b),
      wd u ≤ R * wd b ∧ DNet F u b g (8 * 2 ^ (R + 1) * wd b) ∧
      ∀ x, bits b (g ((bits u).symm (x ∘ p))) = f x := by
  classical
  induction b with
  | unit =>
    refine ⟨.unit, Empty.elim, id, ?_, ?_, fun x => funext fun j => j.elim⟩
    · exact Nat.zero_le _
    · exact (DNet.id F .unit).mono (Nat.zero_le _)
  | bit =>
    obtain ⟨S, hs, he⟩ := h ()
    let u := word S.card
    let e : slots u ≃ S := @Fintype.equivOfCardEq (slots u) S (slotsFintype u) _
      ((card_slots u).trans ((wd_word _).trans (Fintype.card_coe S).symm))
    let g (v : Val u) := f (fun i => if hi : i ∈ S then bits u v (e.symm ⟨i, hi⟩) else false) ()
    refine ⟨u, fun j => ↑(e j), g, by simpa [wd, u], ?_, ?_⟩
    · obtain ⟨v, hv, hm⟩ := Net.dense u .bit (fun x y => if g x = y then (1 : F) else 0)
      refine ⟨v, hm.trans ?_, hv⟩
      simp only [u, wd_word, wd, mul_one]
      gcongr
    · intro x
      funext j
      apply he
      intro i hi
      simp [hi]
  | pair b c hb hc =>
    obtain ⟨u, p, g, hu, hg, he⟩ := hb (fun x i => f x (.inl i)) (fun i => h (.inl i))
    obtain ⟨v, r, l, hv, hl, hd⟩ := hc (fun x i => f x (.inr i)) (fun i => h (.inr i))
    refine ⟨.pair u v, Sum.elim p r, _, ?_, (hg.par hl).mono ?_, ?_⟩
    · simpa only [wd, mul_add] using Nat.add_le_add hu hv
    · simp [wd, mul_add]
    · intro x
      funext j
      rcases j with j | j
      · exact congrFun (he x) j
      · exact congrFun (hd x) j

def localCost (R : ℕ) := 2 * R + 8 * 2 ^ (R + 1)

theorem Depends.bnet {I J : Type} [Fintype I] [Fintype J] {R : ℕ}
    {f : (I → Bool) → J → Bool} (h : Depends f R) (F : Type) [Field F] :
    BNet F f (Fintype.card I + localCost R * Fintype.card J) := by
  intro a b i j
  obtain ⟨u, p, g, hu, hg, he⟩ := assemble F R b (fun x => f x ∘ j.symm) (fun z => h (j.symm z))
  have hn := (project_net F (i ∘ p)).comp hg
  have hcost : wd a + 2 * wd u + 8 * 2 ^ (R + 1) * wd b ≤
      Fintype.card I + localCost R * Fintype.card J := by
    rw [Fintype.card_congr i, Fintype.card_congr j, card_slots, card_slots,
      localCost, add_mul, mul_assoc 2 R]
    omega
  convert hn.mono hcost using 1
  funext x
  apply (bits b).injective
  rw [Equiv.apply_symm_apply]
  exact (he (bits a x ∘ i)).symm

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install.BNet

variable {F I J K L : Type} [Field F] {f : (I → Bool) → (J → Bool)} {m n : ℕ}

theorem rename (h : BNet F f m) (e : I ≃ K) (d : J ≃ L) :
    BNet F (fun x => f (x ∘ e) ∘ d.symm) m := fun a b i j => h a b (e.trans i) (d.trans j)

theorem pull [Fintype I] [Fintype K] (h : BNet F f m) (e : I → K) :
    BNet F (fun x => f (x ∘ e)) (Fintype.card K + 2 * Fintype.card I + m) := by
  have hp : BNet F (fun x => x ∘ e) (Fintype.card K + 2 * Fintype.card I) := by
    intro a b i j
    rw [Fintype.card_congr i, Fintype.card_congr j, card_slots, card_slots]
    exact project_net F (i ∘ e ∘ j.symm)
  exact hp.comp h

theorem pair [Fintype I] [Fintype J] [Fintype K] {g : (I → Bool) → (K → Bool)}
    (h : BNet F f m) (k : BNet F g n) :
    BNet F (fun x => Sum.elim (f x) (g x)) (5 * Fintype.card I + m + n) := by
  have t := (h.parallel k).pull (Sum.elim (fun x => x) (fun x => x))
  exact t.mono (by rw [Fintype.card_sum]; omega)

theorem family [Fintype I] [Fintype J] (t : ℕ)
    (f : Fin (2 ^ t) → (I → Bool) → (J → Bool)) (h : ∀ i, BNet F (f i) m) :
    BNet F (fun (x : Fin (2 ^ t) × I → Bool) (p : Fin (2 ^ t) × J) =>
      f p.1 (fun j => x (p.1, j)) p.2) (2 ^ t * m) := by
  induction t with
  | zero =>
    have k := (h 0).rename (Equiv.uniqueProd I (Fin 1)).symm (Equiv.uniqueProd J (Fin 1)).symm
    convert k using 1
    · funext x ⟨i, j⟩
      rw [Fin.eq_zero i]
      rfl
    · simp
  | succ t ih =>
    generalize he : 2 ^ (t + 1) = r at *
    rw [pow_succ, mul_two] at he
    subst r
    let e (M : Type) := (Equiv.sumProdDistrib (Fin (2 ^ t)) (Fin (2 ^ t)) M).symm.trans
      (finSumFinEquiv.prodCongr (.refl M))
    have l := ih (fun i => f (Fin.castAdd _ i)) fun i => h _
    have r := ih (fun i => f (Fin.natAdd _ i)) fun i => h _
    rw [add_mul]
    convert (l.parallel r).rename (e I) (e J) using 1
    funext x y
    obtain ⟨⟨i, j⟩ | ⟨i, j⟩, rfl⟩ := (e J).surjective y <;>
      simp only [Function.comp_apply, Equiv.symm_apply_apply] <;> rfl

theorem share [Fintype I] [Fintype J] (t : ℕ)
    (f : Fin (2 ^ t) → (I → Bool) → (J → Bool)) (h : ∀ i, BNet F (f i) m) :
    BNet F (fun x (p : Fin (2 ^ t) × J) => f p.1 x p.2)
      (2 ^ t * (3 * Fintype.card I + m)) := by
  apply ((family t f h).pull Prod.snd).mono
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_right (Fintype.card I) (Nat.one_le_pow t 2 (by decide))]

private theorem any_word (F : Type) [Field F] (n : ℕ) :
    DNet F (word n) .bit (fun x => decide (∃ j, bits (word n) x j = true)) (2 * n + 1) := by
  induction n with
  | zero => exact .table _ _ _ _ (by decide)
  | succ n ih =>
    have gate := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 || x.2) (by decide)
    convert ((DNet.id F .bit).par ih).comp gate using 1
    · funext x
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨j | j, hj⟩
        · exact .inl hj
        · exact .inr ⟨j, hj⟩
      · rintro (hj | ⟨j, hj⟩)
        · exact ⟨.inl (), hj⟩
        · exact ⟨.inr j, hj⟩
    · simp [wd]; omega

theorem any (F I : Type) [Field F] [Fintype I] :
    BNet F (fun (x : I → Bool) (_ : Unit) => decide (∃ i, x i = true)) (2 * Fintype.card I + 1) := by
  let n := Fintype.card I
  let i : I ≃ slots (word (Fintype.card I)) := Fintype.equivOfCardEq (by simp)
  apply of_layout (a := word n) (b := .bit) i (.refl Unit)
  convert any_word F n using 1
  funext x
  change decide (∃ j, bits (word n) x (i j) = true) = _
  simp only [decide_eq_decide]
  exact ⟨fun ⟨j, hj⟩ => ⟨_, hj⟩, fun ⟨j, hj⟩ => ⟨i.symm j, by simpa⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Install.BNet
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

def Weight (F : Type) [Field F] {I : Type} (f : (I → Bool) → F) (m : ℕ) : Prop :=
  ∀ (a : Wire) (i : I ≃ slots a), ∃ v ≤ m, Net F a .unit (fun x _ => f (bits a x ∘ i)) v

variable {F I J : Type} [Field F] {m n : ℕ}

theorem BNet.weight [Fintype J] {f : (I → Bool) → J → Bool} {g : (J → Bool) → F}
    (h : BNet F f m) (k : Weight F g n) : Weight F (g ∘ f) (m + n) := by
  intro a i
  let b := word (Fintype.card J)
  let j : J ≃ slots (word (Fintype.card J)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, h⟩ := h a b i j
  obtain ⟨w, hw, k⟩ := k b j
  refine ⟨v + w, Nat.add_le_add hv hw, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Function.comp_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using h.comp k

namespace Weight

variable {f : (I → Bool) → F}

theorem mono (h : Weight F f m) (le : m ≤ n) : Weight F f n := by
  intro a i
  obtain ⟨v, hv, h⟩ := h a i
  exact ⟨v, hv.trans le, h⟩

theorem of_layout {a : Wire} (i : I ≃ slots a)
    (h : ∃ v ≤ m, Net F a .unit (fun x _ => f (bits a x ∘ i)) v) : Weight F f m := by
  intro b j
  obtain ⟨v, hv, h⟩ := h
  refine ⟨v, hv, ?_⟩
  simpa [Function.comp_def] using h.pre (rewire_reindex (i.symm.trans j))

theorem rename (h : Weight F f m) (e : I ≃ J) : Weight F (fun x => f (x ∘ e)) m :=
  fun a i => h a (e.trans i)

private theorem twice [Fintype I] (h : Weight F f m) :
    Weight F (fun x => f (x ∘ Sum.inl) * f (x ∘ Sum.inr)) (m + m) := by
  let a := word (Fintype.card I)
  let i : I ≃ slots (word (Fintype.card I)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, h⟩ := h a i
  apply of_layout (a := .pair a a) (i.sumCongr i)
  exact ⟨v + v, Nat.add_le_add hv hv, (h.par h).post (.unit' _)⟩

theorem prod [Fintype I] (h : Weight F f m) (w : ℕ) :
    Weight F (fun x : Fin (2 ^ w) × I → Bool => ∏ i : Fin (2 ^ w), f (fun j => x (i, j)))
      (2 ^ w * m) := by
  induction w with
  | zero =>
    rw [pow_zero, one_mul]
    simpa [Function.comp_def] using h.rename (Equiv.uniqueProd I (Fin 1)).symm
  | succ w ih =>
    rw [pow_succ, mul_two, add_mul]
    let e := (Equiv.sumProdDistrib (Fin (2 ^ w)) (Fin (2 ^ w)) I).symm.trans
      (finSumFinEquiv.prodCongr (.refl I))
    convert ih.twice.rename e using 1
    funext x
    rw [Fin.prod_univ_add]
    rfl

end Weight
end OAI.LinearAlgebra.MatrixExponent.Install
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Lookup

abbrev count (a : Wire) := word (wd a + 1)
abbrev row (a : Wire) := Wire.pair a (.pair .bit (count a))
abbrev state (a : Wire) := Wire.pair .bit (count a)

def zero : (n : ℕ) → Val (word n)
  | 0 => ()
  | n + 1 => (false, zero n)

def inc : (n : ℕ) → Val (word n) → Val (word n)
  | 0, _ => ()
  | n + 1, x => (!x.1, if x.1 then inc n x.2 else x.2)

def value : (n : ℕ) → Val (word n) → ℕ
  | 0, _ => 0
  | n + 1, x => x.1.toNat + 2 * value n x.2

def bits (n k : ℕ) : Val (word n) := (inc n)^[k] (zero n)

def step (a : Wire) (s : Val (state a)) (r : Val (row a)) : Val (state a) :=
  if r.2.1 then (s.1 && decide (s.2 = r.2.2), zero _) else (s.1, inc _ s.2)

def scan (a : Wire) (l : ℕ) (x : Val (tree l (row a))) : Bool :=
  ((flatten l x).foldl (step a) (true, zero _)).1

def query (a : Wire) (x : Val a) : Val (row a) := (x, false, zero _)

def queries (a : Wire) : (l : ℕ) → Val (tree l a) → Val (tree l (row a))
  | 0, x => query a x
  | l + 1, x => (queries a l x.1, queries a l x.2)

def dict (a : Wire) :
    (l : ℕ) → Val (tree l a) → Val (tree l (count a)) → Val (tree l (row a))
  | 0, z, c => (z, true, c)
  | l + 1, z, c => (dict a l z.1 c.1, dict a l z.2 c.2)

def group (a : Wire) (xs : List (Val a)) (r : Val (row a)) : List (Val (row a)) :=
  List.replicate (xs.count r.1) (query a r.1) ++ [r]

def Sorting (F : Type) [Field F] (p : ℝ) : Prop :=
  ∃ C : ℝ, ∀ a : Wire, let t := wd a
    ∃ (keys : Val (tree t a))
      (sort : Val (tree (t + 1) (row a)) → Val (tree (t + 1) (row a))) (m : ℕ),
      (flatten t keys).Nodup ∧ (∀ z : Val a, z ∈ flatten t keys) ∧
      DNet F (tree (t + 1) (row a)) (tree (t + 1) (row a)) sort m ∧
      (m : ℝ) ≤ C * (2 : ℝ) ^ t * (1 + (t : ℝ)) ^ p ∧
      ∀ (x : Val (tree t a)) (c : Val (tree t (count a))),
        flatten (t + 1) (sort (queries a t x, dict a t keys c)) =
          (flatten t (dict a t keys c)).flatMap (group a (flatten t x))

end OAI.LinearAlgebra.MatrixExponent.Lookup
end

section

namespace OAI.LinearAlgebra.MatrixExponent

theorem DNet.plug {F : Type} [Field F] {a b c d e : Wire} {m n : ℕ}
    {f : Val a → Val (.pair b c)} {g : Val (.pair c d) → Val e}
    (h : DNet F a (.pair b c) f m) (k : DNet F (.pair c d) e g n) :
    DNet F (.pair a d) (.pair b e) (fun x => ((f x.1).1, g ((f x.1).2, x.2))) (m + n) := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨w, hw, k⟩ := k
  refine ⟨_, Nat.add_le_add hv hw, ?_⟩
  have rin := (Rewire.assoc a d c).comp ((Rewire.id a).par (Rewire.swap d c))
  have rout := ((Rewire.assoc b e c).comp
    ((Rewire.id b).par (Rewire.swap e c))).comp (Rewire.assoc' b c e)
  have ht := (((h.par k).pre rin).post rout).trace
  convert ht using 1
  funext x y
  simp only [Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul]
  by_cases he : (f x.1).1 = y.1 <;> simp [he]

namespace Lookup

private theorem value_zero (n : ℕ) : value n (zero n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [value, zero, ih]

private theorem value_inc (n : ℕ) (x : Val (word n)) (h : value n x + 1 < 2 ^ n) :
    value n (inc n x) = value n x + 1 := by
  induction n with
  | zero => simp [value] at h
  | succ n ih =>
    obtain ⟨b, y⟩ := x
    cases b
    · simp [inc, value, Nat.add_comm]
    · have hy : value n y + 1 < 2 ^ n := by
        simp [value, pow_succ] at h
        omega
      simp [inc, value, ih y hy]
      omega

theorem value_bits {n k : ℕ} (h : k < 2 ^ n) : value n (bits n k) = k := by
  induction k with
  | zero => exact value_zero n
  | succ k ih =>
    have he := ih (by omega)
    rw [bits, Function.iterate_succ_apply', ← bits, value_inc _ _ (by omega), he]

variable (F : Type) [Field F]

private theorem carry_net (n : ℕ) :
    DNet F (.pair .bit (word n)) (word n)
      (fun x => if x.1 then inc n x.2 else x.2) (4 * n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih =>
    have sum := DNet.table F (.pair .bit .bit) .bit
      (fun x => if x.1 then !x.2 else x.2) (by decide)
    have carry := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide)
    have h := ((sum.pair carry).plug ih).pre (Rewire.assoc' .bit .bit (word n))
    convert h.mono (n := 4 * (n + 1) + 1) (by simp only [wd]; omega) using 1
    funext ⟨c, b, x⟩
    cases c <;> cases b <;> rfl

theorem inc_net (n : ℕ) : DNet F (word n) (word n) (inc n) (100 * (1 + n)) := by
  cases n with
  | zero => exact (DNet.table F _ _ _ (by decide)).mono (by decide)
  | succ n =>
    have h := DNet.table F .bit (.pair .bit .bit) (fun b => (!b, b)) (by decide)
    exact (h.plug (carry_net F n)).mono (by omega)

theorem weight_net (n : ℕ) (z : F) :
    Net F .unit (word n) (fun _ y => z ^ value n y) n := by
  induction n generalizing z with
  | zero => simpa [value] using (Net.empty (F := F))
  | succ n ih =>
    have h := Net.table (F := F) .unit .bit (fun _ b => z ^ b.toNat) (by decide)
    have hh := (h.par (ih (z ^ 2))).pre (Rewire.unit' .unit)
    simpa [value, pow_add, pow_mul, Nat.add_comm] using hh

end Lookup
end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Control

theorem value_lt (h : ℕ) (x : Val (word h)) : Lookup.value h x < 2 ^ h := by
  induction h with
  | zero => simp [Lookup.value]
  | succ h ih =>
    obtain ⟨b, y⟩ := x
    have := ih y
    cases b <;> simp [Lookup.value, pow_succ] <;> omega

theorem value_injective (h : ℕ) : Function.Injective (Lookup.value h) := by
  induction h with
  | zero => exact fun _ _ _ => rfl
  | succ h ih =>
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    cases i <;> cases j <;> simp [Lookup.value] at he <;> first | omega | exact Prod.ext rfl (ih he)

def index (w : ℕ) : Val (word w) ≃ Fin (2 ^ w) where
  toFun k := ⟨Lookup.value w k, value_lt w k⟩
  invFun k := Lookup.bits w k
  left_inv k := value_injective w (Lookup.value_bits (value_lt w k))
  right_inv k := Fin.ext (Lookup.value_bits k.isLt)

def decode (w : ℕ) : (slots (word w) → Bool) ≃ Fin (2 ^ w) :=
  (bits (word w)).symm.trans (index w)

def read (w : ℕ) (x : Fin (2 ^ w) ⊕ (Fin (2 ^ w) × slots (word w)) → Bool) (i : Fin (2 ^ w)) : Bool :=
  x (.inl (decode w (fun j => x (.inr (i, j)))))

end OAI.LinearAlgebra.MatrixExponent.Control
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

open Install
abbrev B (h : ℕ) := Fin (2 ^ h)

structure Format where
  obj : Type
  pins : Type
  [finite : Fintype pins]
  code : obj ≃ (pins → Bool)

instance proofInstance004_1 : ProjectionType (@Format.finite) := @Format.finite

namespace Format

abbrev width (A : Format) := Fintype.card A.pins

abbrev wire (a : Wire) : Format := ⟨Val a, slots a, bits a⟩

abbrev bit := wire .bit
abbrev addr (h : ℕ) : Format := ⟨B h, slots (word h), (Control.decode h).symm⟩

abbrev pair (A D : Format) : Format :=
  ⟨A.obj × D.obj, A.pins ⊕ D.pins,
    (A.code.prodCongr D.code).trans (Equiv.sumPiEquivProdPi (fun _ => Bool)).symm⟩

abbrev vec (h : ℕ) (A : Format) : Format :=
  ⟨B h → A.obj, B h × A.pins,
    (Equiv.piCongrRight (fun _ => A.code)).trans (Equiv.curry _ _ _).symm⟩

@[simp] theorem width_bit : bit.width = 1 := rfl
@[simp] theorem width_addr (h : ℕ) : (addr h).width = h := by simp [width]
@[simp] theorem width_pair (A D : Format) : (pair A D).width = A.width + D.width :=
  Fintype.card_sum
@[simp] theorem width_vec (h : ℕ) (A : Format) : (vec h A).width = 2 ^ h * A.width := by
  simp [width, Fintype.card_prod]

end Format

abbrev Perm (h : ℕ) := Format.vec h (.addr h)

def Circuit (F : Type) [Field F] (A D : Format) (f : A.obj → D.obj) (m : ℕ) : Prop :=
  BNet F (D.code ∘ f ∘ A.code.symm) m

def Cheap (F : Type) [Field F] (h k : ℕ) (A D : Format) (f : A.obj → D.obj) (c : ℕ) : Prop :=
  ∃ m, Circuit F A D f m ∧ A.width + D.width + m ≤ 2 ^ h * (100 + k) ^ c

namespace Circuit

variable {F : Type} [Field F] {A D E G : Format} {m n h : ℕ} {f : A.obj → D.obj}

theorem mono (hf : Circuit F A D f m) (h : m ≤ n) : Circuit F A D f n :=
  BNet.mono hf h

theorem comp {g : D.obj → E.obj} (hf : Circuit F A D f m) (hg : Circuit F D E g n) :
    Circuit F A E (g ∘ f) (m + n) := by
  simpa only [Circuit, Function.comp_def, Equiv.symm_apply_apply] using BNet.comp hf hg

theorem pair {g : A.obj → E.obj} (hf : Circuit F A D f m) (hg : Circuit F A E g n) :
    Circuit F A (.pair D E) (fun x => (f x, g x)) (5 * A.width + m + n) :=
  BNet.pair hf hg

theorem par {g : E.obj → G.obj} (hf : Circuit F A D f m) (hg : Circuit F E G g n) :
    Circuit F (.pair A E) (.pair D G) (Prod.map f g) (m + n) :=
  BNet.parallel hf hg

theorem map (f : B h → A.obj → D.obj) (hf : ∀ i, Circuit F A D (f i) m) :
    Circuit F (.vec h A) (.vec h D) (fun x i => f i (x i)) (2 ^ h * m) :=
  BNet.family h _ hf

theorem id (F : Type) [Field F] (A : Format) : Circuit F A A (fun x => x) A.width := by
  simp only [Circuit, Function.comp_def, Equiv.apply_symm_apply]
  exact BNet.id F A.pins

theorem project (e : D.pins → A.pins) (he : ∀ x i, D.code (f x) i = A.code x (e i)) :
    Circuit F A D f (A.width + 2 * D.width) := by
  intro a b i j
  unfold Format.width
  rw [Fintype.card_congr i, Fintype.card_congr j, card_slots, card_slots]
  convert Install.project_net F (i ∘ e ∘ j.symm) using 1
  funext x
  apply (bits b).injective
  funext k
  simp only [bits_project, Function.comp_apply, Equiv.apply_symm_apply, he]

theorem of_dnet {a b : Wire} (i : A.pins ≃ slots a) (j : D.pins ≃ slots b)
    {g : Val a → Val b} (hg : DNet F a b g m)
    (he : ∀ x, bits b (g x) ∘ j = D.code (f (A.code.symm (bits a x ∘ i)))) :
    Circuit F A D f m := by
  apply BNet.of_layout i j
  convert hg using 1
  funext x
  apply (bits b).injective
  rw [Equiv.apply_symm_apply]
  funext k
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using (congrFun (he x) (j.symm k)).symm

end Circuit
end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Coloring

def lowerHalf (h : ℕ) : B h ↪ B (h + 1) := Fin.castLEEmb (by rw [pow_succ]; omega)

def inflate (h : ℕ) (x : (Perm h).obj) (a : B (h + 1)) : B (h + 1) :=
  if ha : a.val < 2 ^ h then lowerHalf h (x ⟨a, ha⟩) else a

end OAI.LinearAlgebra.MatrixExponent.Routing
end
