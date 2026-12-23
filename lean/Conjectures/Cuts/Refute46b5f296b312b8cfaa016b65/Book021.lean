import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book014
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book019
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.ModEq
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Plant

variable {R α β γ : Type*} [CommRing R] {k : α → α → R}

private theorem contract_tail (f : α → R) (P Q : List α → R) (xs ys : List α)
    (h : ∀ y ∈ ys, f y = 0)
    (e : ∀ zs : List α, zs.Sublist xs → zs.length + 1 = xs.length → P (zs ++ ys) = Q zs) :
    contract f P (xs ++ ys) = contract f Q xs := by
  induction xs generalizing P Q with
  | nil => exact contract_vanish f P ys h
  | cons x xs ih =>
    rw [List.cons_append, contract_cons, contract_cons, e xs (by simp) rfl]
    congr 1
    exact ih _ _ (fun zs hz he => e (x :: zs) (hz.cons_cons x) (by simp [he]))

theorem wick_append (xs ys : List α) (h : ∀ x ∈ xs, ∀ y ∈ ys, k x y = 0) :
    wick k (xs ++ ys) = wick k xs * wick k ys := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at hn
      simp only [List.forall_mem_cons] at h
      rw [List.cons_append, wick_cons, wick_cons, mul_comm, ← contract_scale]
      exact contract_tail _ _ _ _ _ h.1 fun zs hz he =>
        (ih zs.length (by omega) zs (fun z ht => h.2 z (hz.subset ht)) rfl).trans (mul_comm _ _)

private theorem parity_length (l : List β) (f : β → List α) (a : β → ℕ)
    (h : ∀ i, (f i).length % 2 = a i % 2) :
    (l.flatMap f).length % 2 = (l.map a).sum % 2 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.ModEq.add (h x) ih

def interlace (a b : β → ℕ) : List β → ℕ
  | [] => 0
  | j :: js => (js.map a).sum * b j + interlace a b js

theorem wick_interlace (sk : ∀ x y, k y x = -k x y) (f g : β → List α) (a b : β → ℕ)
    (hf : ∀ i, (f i).length % 2 = a i % 2) (hg : ∀ i, (g i).length % 2 = b i % 2)
    (l : List β) (p q : List α) :
    wick k (p ++ l.flatMap f ++ l.flatMap g ++ q) = (-1 : R) ^ interlace a b l *
      wick k (p ++ l.flatMap (fun i => f i ++ g i) ++ q) := by
  induction l generalizing p with
  | nil => simp [interlace]
  | cons j js ih =>
    have e := wick_swap_blocks sk (p ++ f j) (js.flatMap f) (g j) (js.flatMap g ++ q)
    have t := ih (p ++ f j ++ g j)
    have hs : (-1 : R) ^ ((js.flatMap f).length * (g j).length) = (-1) ^ ((js.map a).sum * b j) := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two ((js.map a).sum * b j)]
      congr 1
      exact Nat.ModEq.mul (parity_length js f a hf) (hg j)
    rw [hs] at e
    simp only [List.flatMap_cons, List.append_assoc, interlace, pow_add, mul_assoc] at e t ⊢
    rw [e, t]

def shuffle (a : β → γ → ℕ) (cols : List γ) : List β → ℕ
  | [] => 0
  | i :: is => shuffle a cols is + interlace (a i) (fun j => (is.map (a · j)).sum) cols

theorem wick_shuffle (sk : ∀ x y, k y x = -k x y) (f : β → γ → List α) (a : β → γ → ℕ)
    (h : ∀ i j, (f i j).length % 2 = a i j % 2)
    (rows : List β) (cols : List γ) (p q : List α) :
    wick k (p ++ rows.flatMap (fun i => cols.flatMap (f i)) ++ q) =
      (-1 : R) ^ shuffle a cols rows *
        wick k (p ++ cols.flatMap (fun j => rows.flatMap (f · j)) ++ q) := by
  induction rows generalizing p with
  | nil =>
    have e : cols.flatMap (fun _ => ([] : List α)) = [] := by
      induction cols with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    simp [shuffle, e]
  | cons i is ih =>
    have e := ih (p ++ cols.flatMap (f i))
    have t := wick_interlace sk (f i) (fun j => is.flatMap (f · j))
      (a i) (fun j => (is.map (a · j)).sum) (h i)
      (fun j => parity_length is _ _ (fun s => h s j)) cols p q
    simp only [List.flatMap_cons, List.append_assoc, shuffle, pow_add, mul_assoc] at e t ⊢
    rw [e, t]

@[simp] theorem interlace_zero (b : β → ℕ) (l : List β) : interlace (fun _ => 0) b l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [interlace, ih]

@[simp] theorem shuffle_zero (rows : List β) (cols : List γ) : shuffle (fun _ _ => 0) cols rows = 0 := by
  induction rows with
  | nil => rfl
  | cons x xs ih => simp [shuffle, ih]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Plant
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Plant

variable {A B D : Type*}

private theorem interlace_append (a b : A → ℕ) (x y : List A) :
    interlace a b (x ++ y) = interlace a b x + interlace a b y +
      (y.map a).sum * (x.map b).sum := by
  induction x with
  | nil => simp [interlace]
  | cons i x ih => simp [interlace, ih]; ring

private theorem interlace_map (a b : A → ℕ) (f : B → A) (x : List B) :
    interlace a b (x.map f) = interlace (a ∘ f) (b ∘ f) x := by
  induction x with
  | nil => rfl
  | cons i x ih => simp [interlace, ih]

private theorem interlace_blocks (d k : ℕ) (a b : Fin (d * k) → ℕ) :
    interlace a b (List.finRange (d * k)) =
      interlace (fun i => ∑ j, a (finProdFinEquiv (i, j))) (fun i => ∑ j, b (finProdFinEquiv (i, j)))
        (List.finRange d) +
      ∑ i, interlace (fun j => a (finProdFinEquiv (i, j))) (fun j => b (finProdFinEquiv (i, j)))
        (List.finRange k) := by
  let f (i : Fin d) (j : Fin k) := finProdFinEquiv (i, j)
  let v (i : Fin d) := (List.finRange k).map (f i)
  have hv : List.finRange (d * k) = (List.finRange d).flatMap v := by
    have h := List.ofFn_mul (id : Fin (d * k) → Fin (d * k))
    simp only [List.ofFn_eq_map, List.map_id, id_eq] at h
    rw [h]
    congr 2
    funext i
    apply List.map_congr_left
    intro j _
    apply Fin.ext
    simp [f, mul_comm, add_comm]
  have hs (u : Fin (d * k) → ℕ) (i : Fin d) : ((v i).map u).sum = ∑ j, u (f i j) := by
    simp only [v, List.map_map, Function.comp_def]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  have ht (l : List (Fin d)) : ((l.flatMap v).map a).sum = (l.map (fun i => ∑ j, a (f i j))).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih, hs]
  have he (l : List (Fin d)) :
      interlace a b (l.flatMap v) =
        interlace (fun i => ∑ j, a (f i j)) (fun i => ∑ j, b (f i j)) l +
          (l.map (fun i => interlace (a ∘ f i) (b ∘ f i) (List.finRange k))).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, interlace_append, ih, ht, hs]
      simp only [interlace, List.map_cons, List.sum_cons, v, interlace_map]
      omega
  rw [hv, he]
  simp only [← List.ofFn_eq_map, List.sum_ofFn, Function.comp_def, f]

theorem shuffle_blocks (d b : ℕ) (ε : A → Fin (d * b) → ℕ) (rows : List A) :
    shuffle ε (List.finRange (d * b)) rows =
      shuffle (fun i c => ∑ j : Fin b, ε i (finProdFinEquiv (c, j))) (List.finRange d) rows +
      ∑ c : Fin d, shuffle (fun i j => ε i (finProdFinEquiv (c, j))) (List.finRange b) rows := by
  have commute (f : A → Fin b → ℕ) (l : List A) :
      (∑ j, (l.map (f · j)).sum) = (l.map (fun i => ∑ j, f i j)).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  induction rows with
  | nil => simp [shuffle]
  | cons i rows ih =>
    simp only [shuffle, ih, interlace_blocks d b, Finset.sum_add_distrib]
    have h (c : Fin d) := commute (fun i j => ε i (finProdFinEquiv (c, j))) rows
    simp only [h]
    omega

end OAI.LinearAlgebra.MatrixExponent.Sphere.Plant
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Plant

open Finset

theorem probe_basis {F : Type*} [Field F] {m n : ℕ} (z : Fin m ↪ F) (y : Fin n ↪ F)
    (hz : ∀ i j, y j ≠ z i) (b : Fin m → ℕ) (hn : (∑ i, 4 * b i) ≤ n) (v : Mode m → F) :
    ∃ c : Fin n → F, ∀ i : Mode m, i.2 < 4 * b i.1 →
      (∑ j, c j * (y j - z i.1)⁻¹ ^ (i.2 + 1)) = v i := by
  classical
  let T := Σ i, Fin (4 * b i)
  let h : T ↪ F × ℕ := ⟨fun x => (z x.1, x.2.val), by
    rintro ⟨i, k⟩ ⟨j, l⟩ e
    have : i = j := z.injective (congrArg Prod.fst e)
    subst j
    rw [show k = l from Fin.ext (congrArg Prod.snd e)]⟩
  let q (x : F) := ∑ i, if z i = x then 4 * b i else 0
  have hq (i) : q (z i) = 4 * b i := by simp [q, z.injective.eq_iff]
  have hd : ∑ x ∈ univ.image z, q x ≤ Fintype.card (Fin n) := by
    simpa only [sum_image z.injective.injOn, hq, Fintype.card_fin] using hn
  let p (j : Fin n) (x : T) := (y j - z x.1)⁻¹ ^ (x.2.val + 1)
  have he : Submodule.span F (Set.range p) = ⊤ :=
    cauchy_span_degrees h y (univ.image z) q
      (fun i => mem_image_of_mem _ (mem_univ i.1))
      (fun i => by change i.2.val < q (z i.1); rw [hq]; exact i.2.isLt)
      (fun j i => hz i.1 j) hd
  have hm : (fun x : T => v (x.1, x.2.val)) ∈ Submodule.span F (Set.range p) := by simp [he]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hm
  refine ⟨c, fun i hi => ?_⟩
  simpa [p, Finset.sum_apply] using congrFun hc ⟨i.1, ⟨i.2, hi⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Plant
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Plant

variable {r : ℕ}

def place (i : Fin r) (x : Mode 1) : Mode r := (i, x.2)

private theorem lt_one {x y : Mode 1} : toLex x < toLex y ↔ x.2 < y.2 := by
  rw [Prod.Lex.toLex_lt_toLex, Subsingleton.elim x.1 y.1]
  simp

def pack (u : Fin r → Wedge 1) : Wedge r := by
  refine ⟨(List.finRange r).flatMap (fun i => (u i).val.map (place i)), ?_⟩
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    refine (u i).property.imp ?_
    intro x y h
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, lt_one.mp h⟩)
  · refine (List.sortedLT_finRange r).pairwise.imp ?_
    intro i j h x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)

def slice (u : Wedge r) (i : Fin r) : Wedge 1 := by
  refine ⟨(u.val.filter (fun x => x.1 = i)).map (fun x => (0, x.2)), ?_⟩
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (u.property.filter _)
  intro x y hx hy h
  apply lt_one.mpr
  simp only [List.mem_filter, decide_eq_true_eq] at hx hy
  simpa [Prod.Lex.toLex_lt_toLex, hx.2, hy.2] using h

theorem wedge_perm {u v : Wedge r} (h : u.val.Perm v.val) : u = v :=
  Subtype.ext (h.eq_of_pairwise (fun _ _ _ _ h ht => (h.asymm ht).elim) u.property v.property)

theorem mem_pack (u : Fin r → Wedge 1) (i : Fin r) (m : ℕ) :
    (i, m) ∈ (pack u).val ↔ (0, m) ∈ (u i).val := by
  simp only [pack, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨j, ⟨k, n⟩, h, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact Subsingleton.elim k 0 ▸ h
  · exact fun h => ⟨i, (0, m), h, rfl⟩

theorem mem_slice (u : Wedge r) (i : Fin r) (m : ℕ) :
    (0, m) ∈ (slice u i).val ↔ (i, m) ∈ u.val := by
  simp [slice]

@[simp] theorem pack_slice (u : Wedge r) : pack (slice u) = u := by
  apply wedge_perm
  apply (List.perm_ext_iff_of_nodup (pack _).nodup u.nodup).mpr
  rintro ⟨i, m⟩
  rw [mem_pack, mem_slice]

@[simp] theorem slice_pack (u : Fin r → Wedge 1) (i : Fin r) : slice (pack u) i = u i := by
  apply wedge_perm
  apply (List.perm_ext_iff_of_nodup (slice _ _).nodup (u i).nodup).mpr
  rintro ⟨j, m⟩
  rw [Subsingleton.elim j 0, mem_slice, mem_pack]

theorem sum_pack {M : Type*} [AddCommMonoid M] (f : Mode r → M) (u : Fin r → Wedge 1) :
    ((pack u).val.map f).sum = ∑ i, ((u i).val.map (fun x => f (place i x))).sum := by
  have h (l : List (Fin r)) :
      ((l.flatMap (fun i => (u i).val.map (place i))).map f).sum =
        (l.map (fun i => ((u i).val.map (fun x => f (place i x))).sum)).sum := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [List.map_map, Function.comp_def, ih]
  simp only [pack, h, ← List.ofFn_eq_map, List.sum_ofFn]

theorem energy_pack (u : Fin r → Wedge 1) : energy (pack u).val = ∑ i, energy (u i).val := by
  unfold energy
  rw [sum_pack]
  rfl

theorem length_pack (u : Fin r → Wedge 1) : (pack u).val.length = ∑ i, (u i).val.length := by
  simp [pack, List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Plant
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Plant

variable {F A : Type*} [Field F] {r : ℕ}

def put (j : Fin r) (x : Site F 1) : Site F r := (x.1, place j x.2)

private theorem kernel_put (j : Fin r) (x y : Site F 1) :
    fieldKernel (put j x) (put j y) = fieldKernel x y := by
  simp [fieldKernel, coeff, put, place, Subsingleton.elim x.2.1 y.2.1]

private theorem columns (xs : Fin r → List (Site F 1)) :
    wick fieldKernel ((List.finRange r).flatMap (fun j => (xs j).map (put j))) =
      ∏ j, wick fieldKernel (xs j) := by
  have aux (l : List (Fin r)) (h : l.Nodup) :
      wick fieldKernel (l.flatMap (fun j => (xs j).map (put j))) =
        (l.map (fun j => wick fieldKernel (xs j))).prod := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.flatMap_cons, wick_append, ih (List.nodup_cons.mp h).2, wick_map]
      · simp only [kernel_put, List.map_cons, List.prod_cons]
      · intro x hx y hy
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨i, hi, hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hy
        have hn : j ≠ i := fun e => (List.nodup_cons.mp h).1 (e ▸ hi)
        simp [put, place, fieldKernel, coeff, hn]
  simpa only [← List.ofFn_eq_map, List.prod_ofFn] using aux _ (List.nodup_finRange r)

def bundle (z : A → F) (X : A → Wedge r) (l : List A) : List (Site F r) :=
  l.flatMap (fun i => (X i).val.map (z i, ·))

private theorem bundle_shuffle (z : A → F) (X : A → Fin r → Wedge 1) (e : A → Fin r → ℕ)
    (h : ∀ i j, (X i j).val.length % 2 = e i j % 2) (l : List A) (p q : List (Site F r)) :
    wick fieldKernel (p ++ bundle z (fun i => pack (X i)) l ++ q) =
      (-1 : F) ^ shuffle e (List.finRange r) l *
        wick fieldKernel (p ++ (List.finRange r).flatMap
          (fun j => (bundle z (X · j) l).map (put j)) ++ q) := by
  let f i j := (X i j).val.map (fun x => (z i, place j x))
  have hm (i j) : (f i j).length % 2 = e i j % 2 := by simpa [f] using h i j
  simpa [bundle, pack, f, put, List.map_flatMap, List.map_map, Function.comp_def] using
    wick_shuffle fieldKernel_skew f e hm l (List.finRange r) p q

theorem wick_species (z : A → F) (X : A → Fin r → Wedge 1) (e : A → Fin r → ℕ)
    (h : ∀ i j, (X i j).val.length % 2 = e i j % 2) (l : List A) :
    wick fieldKernel (l.flatMap (fun i => (pack (X i)).val.map (z i, ·))) =
      (-1 : F) ^ shuffle e (List.finRange r) l *
        ∏ j, wick fieldKernel (l.flatMap (fun i => (X i j).val.map (z i, ·))) := by
  have he := bundle_shuffle z X e h l [] []
  simp only [List.nil_append, List.append_nil, columns] at he
  exact he

theorem wick_two_groups {B : Type*} (z : A → F) (y : B → F)
    (X : A → Fin r → Wedge 1) (Y : B → Fin r → Wedge 1) (l : List A) (m : List B)
    (a : A → Fin r → ℕ) (b : B → Fin r → ℕ)
    (ha : ∀ i j, (X i j).val.length % 2 = a i j % 2)
    (hb : ∀ i j, (Y i j).val.length % 2 = b i j % 2)
    (he : ∀ j, (bundle z (X · j) l).length % 2 = 0) :
    wick fieldKernel (bundle z (fun i => pack (X i)) l ++ bundle y (fun i => pack (Y i)) m) =
      (-1 : F) ^ shuffle a (List.finRange r) l * (-1) ^ shuffle b (List.finRange r) m *
        ∏ j, wick fieldKernel (bundle z (X · j) l ++ bundle y (Y · j) m) := by
  let f j := (bundle z (X · j) l).map (put j)
  let g j := (bundle y (Y · j) m).map (put j)
  have h₁ := bundle_shuffle z X a ha l [] (bundle y (fun i => pack (Y i)) m)
  have h₂ := bundle_shuffle y Y b hb m ((List.finRange r).flatMap f) []
  have h₃ := wick_interlace fieldKernel_skew f g (fun _ => 0) (fun j => (g j).length)
    (fun j => by simp [f, he]) (fun _ => rfl) (List.finRange r) [] []
  simp only [List.nil_append, List.append_nil, interlace_zero, pow_zero, one_mul] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, mul_assoc]
  simp only [f, g, ← List.map_append, columns]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Plant
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Plant

open Finset
open scoped Classical
variable {F : Type*} [Field F] {m n d : ℕ}

instance : Fintype (Probe n d) := by
  refine Fintype.ofInjective (fun x : Probe n d => (x.val.val.map Prod.fst).toFinset) ?_
  intro x y h
  apply Subtype.ext
  apply wedge_perm
  apply (List.perm_ext_iff_of_nodup x.val.nodup y.val.nodup).mpr
  have he (x : Probe n d) (i : Fin n) (j : ℕ) :
      (i, j) ∈ x.val.val ↔ i ∈ (x.val.val.map Prod.fst).toFinset ∧ j = 0 := by
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · exact fun h => ⟨⟨_, h, rfl⟩, x.property.1 _ h⟩
    · rintro ⟨⟨⟨k, j⟩, h, rfl⟩, rfl⟩
      exact (show j = 0 from x.property.1 _ h) ▸ h
  rintro ⟨i, j⟩
  dsimp only at h
  rw [he, he, h]

abbrev Bits (b : Fin m → ℕ) := ∀ i, Fin (b i) → Bool

def coded (b : Fin m → ℕ) (x : Bits b) : Wedge m :=
  pack (fun i => (bitCode (b i) (x i)).val)

def unitCost (n : ℕ) : ℝ := if n = 0 then 9 else (n : ℝ)⁻¹

def price (b : Fin m → ℕ) (x : Mode m) : ℝ := (2 * x.2 + 1) * unitCost (b x.1)

def cost (b : Fin m → ℕ) (x : Wedge m) : ℝ := (x.val.map (price b)).sum

def budget (b : Fin m → ℕ) : ℝ := ∑ i, (8 * b i ^ 2 : ℕ) * unitCost (b i)

private theorem price_pos (b : Fin m → ℕ) (x : Mode m) : 0 < price b x := by
  unfold price unitCost
  split_ifs <;> positivity

private theorem small (b : Fin m → ℕ) (x : Mode m) : price b x ≤ 8 ↔ x.2 < 4 * b x.1 := by
  unfold price unitCost
  split_ifs with h
  · have := Nat.cast_nonneg (α := ℝ) x.2
    simp only [h, mul_zero, Nat.not_lt_zero, iff_false]
    linarith
  · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : 2 * x.2 + 1 ≤ 8 * b x.1 ↔ x.2 < 4 * b x.1 := by omega
    exact_mod_cast this

theorem cost_pack (b : Fin m → ℕ) (x : Fin m → Wedge 1) :
    cost b (pack x) = ∑ i, energy (x i).val * unitCost (b i) := by
  unfold cost
  rw [sum_pack]
  refine sum_congr rfl fun i _ => ?_
  induction (x i).val with
  | nil => simp [energy]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp [energy, place, price, add_mul]

theorem cost_coded (b : Fin m → ℕ) (x : Bits b) : cost b (coded b x) = budget b := by
  rw [coded, cost_pack]
  exact sum_congr rfl fun i _ => by rw [(bitCode _ (x i)).property]

def slots (z : Fin m → F) (i : Mode m) : F × ℕ := (z i.1, i.2)

variable (z : Fin m ↪ F) (y : Fin n ↪ F) (hz : ∀ i j, y j ≠ z i)
variable (b : Fin m → ℕ) (hn : (∑ i, 4 * b i) ≤ n)

include hz hn in
theorem selector (x : Bits b) :
    ∃ c : Probe n (∑ i, 2 * b i) → F, ∀ w : Wedge m, cost b w ≤ budget b →
      ∑ p, c p * probeEval (slots z) y p w.val = if coded b x = w then 1 else 0 := by
  let delta (i j : Mode m) : F := if i = j then -1 else 0
  choose t ht using fun i => probe_basis z y hz b hn (delta i)
  let row (i j : Mode m) := if price b i ≤ 8 then
    ∑ k, t i k * (y k - z j.1)⁻¹ ^ (j.2 + 1) else delta i j
  have tri (i j) (h : price b j ≤ price b i) : -row i j = if i = j then 1 else 0 := by
    have he : row i j = delta i j := by
      unfold row
      split_ifs with hi
      · exact ht i j ((small b j).mp (h.trans hi))
      · rfl
    rw [he]
    simp only [delta, neg_ite, neg_neg, neg_zero]
  let u := coded b x
  have len : u.val.length = ∑ i, 2 * b i := by simp [u, coded, length_pack, bitCode_length]
  have even : u.val.length % 2 = 0 := by rw [len, ← mul_sum]; omega
  have hc (i : Mode m) (hi : i ∈ u.val) : ∃ c : Fin n → F,
      ∀ j, ∑ k, c k * (y k - (slots z j).1)⁻¹ ^ ((slots z j).2 + 1) = row i j := by
    have hp : price b i ≤ 8 := by
      apply (small b i).mpr
      rcases i with ⟨l, j⟩
      exact bitCode_support (x l) (0, j) ((mem_pack _ l j).mp hi)
    exact ⟨t i, fun j => (ite_eq_left hp).symm⟩
  obtain ⟨c, he⟩ := weighted_probe (slots z) y (price b) (price_pos b) _ u.nodup len.le even row tri hc
  refine ⟨c, fun w hw => ?_⟩
  have h : cost b w ≤ cost b u := by rw [cost_coded]; exact hw
  have key := he w.val (fun h => congrArg Subtype.val (wedge_perm h)) h
  rw [sum_subset (subset_univ _) (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, zero_mul])] at key
  simpa only [show u.val = w.val ↔ u = w from Subtype.ext_iff.symm] using key

def decoded (L : Bits b → F) (w : Wedge m) : F :=
  ∑ x, if coded b x = w then L x else 0

theorem coded_injective : Function.Injective (coded b) := by
  intro x y h
  funext i
  apply (bitCode _).injective
  apply Subtype.ext
  simpa only [coded, slice_pack] using congrArg (fun z => slice z i) h

@[simp] theorem decoded_coded (L : Bits b → F) (x : Bits b) :
    decoded b L (coded b x) = L x := by
  simp [decoded, (coded_injective b).eq_iff]

theorem exists_code {L : Bits b → F} {w : Wedge m} (h : decoded b L w ≠ 0) :
    ∃ x, coded b x = w := by
  by_contra! hn
  simp [decoded, hn] at h

include hz hn in
theorem plant_one (L : Bits b → F) :
    ∃ c : Probe n (∑ i, 2 * b i) → F, ∀ w : Wedge m, cost b w ≤ budget b →
      ∑ p, c p * probeEval (slots z) y p w.val = decoded b L w := by
  choose t ht using selector z y hz b hn
  refine ⟨fun p => ∑ x, L x * t x p, fun w hw => ?_⟩
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, ht _ w hw, mul_ite, mul_one, mul_zero, decoded]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Plant
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Plant

open Finset
open scoped Classical
variable {m n d r : ℕ} {F : Type*} [Field F]

def lowest : Bool → Wedge 1
  | false => ⟨[], by simp⟩
  | true => ⟨[(0, 0)], by simp⟩

@[simp] theorem energy_lowest (x : Bool) : energy (lowest x).val = x.toNat := by cases x <;> rfl
@[simp] theorem length_lowest (x : Bool) : (lowest x).val.length = x.toNat := by cases x <;> rfl

def occupancy (x : Fin r → Bool) : Wedge r := pack (fun j => lowest (x j))

theorem energy_occupancy (x : Fin r → Bool) : energy (occupancy x).val = ∑ j, (x j).toNat := by
  rw [occupancy, energy_pack]
  simp only [energy_lowest]

theorem length_occupancy (x : Fin r → Bool) : (occupancy x).val.length = ∑ j, (x j).toNat := by
  rw [occupancy, length_pack]
  simp only [length_lowest]

theorem occupancy_injective : Function.Injective (occupancy (r := r)) := by
  intro x y h
  funext j
  have he := congrArg (fun p => (slice p j).val.length) h
  simp only [occupancy, slice_pack, length_lowest] at he
  cases hx : x j <;> cases hy : y j <;> simp_all

def probeBit (p : Probe n d) (i : Fin n) := decide ((i, 0) ∈ p.val.val)

theorem occupancy_probe (p : Probe n d) : occupancy (probeBit p) = p.val := by
  apply wedge_perm
  apply (List.perm_ext_iff_of_nodup (occupancy _).nodup p.val.nodup).mpr
  rintro ⟨i, j⟩
  rw [occupancy, mem_pack]
  by_cases h : (i, 0) ∈ p.val.val
  · simp [probeBit, h, lowest]
    exact ⟨fun he => he ▸ h, fun he => p.property.1 _ he⟩
  · simp [probeBit, h, lowest]
    exact fun he => h ((show j = 0 from p.property.1 _ he) ▸ he)

omit [Field F] in
theorem bundle_pack (z : Fin m → F) (x : Fin m → Wedge 1) :
    bundle z x (List.finRange m) = (pack x).val.map (mark (slots z)) := by
  simp only [bundle, pack, List.map_flatMap, List.map_map, Function.comp_def, mark, slots, place]
  congr 1
  funext i
  refine List.map_congr_left fun j _ => ?_
  exact congrArg (z i, ·) (Prod.ext (Subsingleton.elim _ _) rfl)

def response (z : Fin m → F) (y : Fin n → F) (J : (Fin n → Bool) → F) (w : Wedge m) : F :=
  ∑ x, J x * wick fieldKernel
    ((occupancy x).val.map (mark (slots y)) ++ w.val.map (mark (slots z)))

theorem plant_bits (z : Fin m ↪ F) (y : Fin n ↪ F) (hz : ∀ i j, y j ≠ z i)
    (b : Fin m → ℕ) (hn : (∑ i, 4 * b i) ≤ n) (L : Bits b → F) :
    ∃ J : (Fin n → Bool) → F,
      (∀ x, J x ≠ 0 → (∑ j, (x j).toNat) ≤ (∑ i, 2 * b i) ∧ (∑ j, (x j).toNat) % 2 = 0) ∧
      ∀ w, cost b w ≤ budget b → response z y J w = decoded b L w := by
  obtain ⟨c, hc⟩ := plant_one z y hz b hn L
  let J x := ∑ p, if x = probeBit p then c p else 0
  refine ⟨J, ?_, fun w hw => ?_⟩
  · intro x hx
    obtain ⟨p, _, h⟩ := exists_ne_zero_of_sum_ne_zero hx
    have : x = probeBit p := by by_contra hn; simp [hn] at h
    rw [← length_occupancy, this, occupancy_probe]
    exact p.property.2
  unfold response J
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, occupancy_probe]
  exact hc w hw

end OAI.LinearAlgebra.MatrixExponent.Sphere.Plant
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Plant

open Finset
open scoped Classical
variable {F : Type*} [Field F] {r m n : ℕ}

def column (X : Fin m → Wedge r) (j : Fin r) := pack (fun i => slice (X i) j)

private theorem total_cost (b : Fin m → ℕ) (X : Fin m → Wedge r)
    (hX : ∀ i, energy (X i).val = r * (8 * b i ^ 2)) :
    ∑ j, cost b (column X j) = ∑ _ : Fin r, budget b := by
  simp only [column, cost_pack]
  rw [sum_comm]
  simp only [← sum_mul, ← Nat.cast_sum, ← energy_pack, pack_slice, hX, Nat.cast_mul, budget,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum, mul_assoc]

private theorem budget_guard (b : Fin m → ℕ) (L : Bits b → F) (f : Wedge m → F)
    (hf : ∀ x, cost b x ≤ budget b → f x = decoded b L x)
    (X : Fin m → Wedge r) (hX : ∀ i, energy (X i).val = r * (8 * b i ^ 2)) :
    ∏ j, f (column X j) = ∏ j, decoded b L (column X j) := by
  by_cases he : ∀ j, cost b (column X j) ≤ budget b
  · exact prod_congr rfl fun j _ => hf _ (he j)
  push Not at he
  obtain ⟨j, hj⟩ := he
  obtain ⟨i, hi⟩ : ∃ i, cost b (column X i) < budget b := by
    by_contra! nh
    have h := sum_lt_sum (s := univ) (fun i _ => nh i) ⟨j, mem_univ j, hj⟩
    exact (total_cost b X hX).not_gt h
  have z : decoded b L (column X i) = 0 := by
    by_contra hn
    obtain ⟨v, hv⟩ := exists_code b hn
    rw [← hv, cost_coded] at hi
    exact hi.false
  rw [prod_eq_zero (mem_univ i) ((hf _ hi.le).trans z), prod_eq_zero (mem_univ i) z]

def auxSign (x : Fin n → Fin r → Bool) :=
  shuffle (fun i j => (x i j).toNat) (List.finRange r) (List.finRange n)

private def originalSign (X : Fin m → Wedge r) :=
  shuffle (fun i j => (slice (X i) j).val.length % 2) (List.finRange r) (List.finRange m)

private theorem on_codes (b : Fin m → ℕ) (L : Bits b → F) (X : Fin m → Wedge r)
    (h : ∏ j, decoded b L (column X j) ≠ 0) : originalSign X = 0 := by
  have e (i j) : (slice (X i) j).val.length % 2 = 0 := by
    obtain ⟨v, hv⟩ := exists_code b (prod_ne_zero_iff.mp h j (mem_univ _))
    have ht := congrArg (fun x => slice x i) hv
    simp only [coded, column, slice_pack] at ht
    rw [← ht, bitCode_length]
    omega
  simp only [originalSign, e, shuffle_zero]

def joint (J : (Fin n → Bool) → F) (x : Fin n → Fin r → Bool) : F :=
  (-1) ^ auxSign x * ∏ j, J (x · j)

private theorem joint_sphere (J : (Fin n → Bool) → F)
    (hJ : ∀ x, J x ≠ 0 → (∑ i, (x i).toNat) % 2 = 0)
    (z : Fin m → F) (y : Fin n → F) (X : Fin m → Wedge r) :
    (∑ x : Fin n → Fin r → Bool, joint J x * wick fieldKernel
      (bundle y (fun i => occupancy (x i)) (List.finRange n) ++ bundle z X (List.finRange m))) =
      (-1 : F) ^ originalSign X * ∏ j, response z y J (column X j) := by
  let k (j : Fin r) (v : Fin n → Bool) := wick fieldKernel
    ((occupancy v).val.map (mark (slots y)) ++ (column X j).val.map (mark (slots z)))
  have term (x : Fin n → Fin r → Bool) :
      joint J x * wick fieldKernel
        (bundle y (fun i => occupancy (x i)) (List.finRange n) ++ bundle z X (List.finRange m)) =
        (-1 : F) ^ originalSign X * ∏ j, J (x · j) * k j (x · j) := by
    rw [joint, prod_mul_distrib]
    by_cases h : ∏ j, J (x · j) = 0
    · simp [h]
    let U i j := lowest (x i j)
    let V i j := slice (X i) j
    have even (j) : (bundle y (U · j) (List.finRange n)).length % 2 = 0 := by
      rw [bundle_pack, List.length_map, length_pack]
      simp only [U, length_lowest]
      exact hJ (x · j) (prod_ne_zero_iff.mp h j (mem_univ _))
    have he := wick_two_groups y z U V (List.finRange n) (List.finRange m)
      (fun i j => (x i j).toNat) (fun i j => (slice (X i) j).val.length % 2)
      (fun i j => by simp [U]) (fun i j => by simp [V]) even
    simp only [V, pack_slice, bundle_pack] at he
    change wick fieldKernel
      (bundle y (fun i => occupancy (x i)) (List.finRange n) ++ bundle z X (List.finRange m)) =
      (-1 : F) ^ auxSign x * (-1) ^ originalSign X * ∏ j, k j (x · j) at he
    rw [he, mul_mul_mul_comm, ← mul_assoc ((-1 : F) ^ auxSign x) ((-1 : F) ^ auxSign x),
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  simp only [term, ← mul_sum]
  congr 1
  change _ = ∏ j, ∑ v, J v * k j v
  rw [Fintype.prod_sum]
  let E : (Fin n → Fin r → Bool) ≃ (Fin r → Fin n → Bool) := ⟨fun x j i => x i j,
    fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩
  exact E.sum_comp (fun x => ∏ j, J (x j) * k j (x j))

theorem plant_joint (z : Fin m ↪ F) (y : Fin n ↪ F) (hz : ∀ i j, y j ≠ z i)
    (b : Fin m → ℕ) (hn : (∑ i, 4 * b i) ≤ n) (L : Bits b → F) :
    ∃ J : (Fin n → Bool) → F,
      (∀ x, J x ≠ 0 → (∑ j, (x j).toNat) ≤ (∑ i, 2 * b i) ∧ (∑ j, (x j).toNat) % 2 = 0) ∧
      ∀ (r : ℕ) (X : Fin m → Wedge r), (∀ i, energy (X i).val = r * (8 * b i ^ 2)) →
      (∑ x : Fin n → Fin r → Bool, joint J x * wick fieldKernel
        (bundle y (fun i => occupancy (x i)) (List.finRange n) ++ bundle z X (List.finRange m))) =
        ∏ j, decoded b L (column X j) := by
  obtain ⟨J, hJ, he⟩ := plant_bits z y hz b hn L
  refine ⟨J, hJ, fun r X hX => ?_⟩
  rw [joint_sphere J (fun x hx => (hJ x hx).2), budget_guard b L _ he X hX]
  by_cases h : ∏ j, decoded b L (column X j) = 0
  · rw [h, mul_zero]
  · rw [on_codes b L X h, pow_zero, one_mul]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Plant
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Plant

open Finset
open scoped Classical
variable {F : Type*} [Field F] {m n r : ℕ}

abbrev bitsAt (n r : ℕ) := Fin r → Fin n → Bool

def markCode (n r : ℕ) : bitsAt n r ↪ Level r (r * (8 * n ^ 2)) where
  toFun x := ⟨pack (fun j => (bitCode n (x j)).val), by
    rw [energy_pack]
    have h (j : Fin r) := (bitCode n (x j)).property
    simp [h]⟩
  inj' x y h := coded_injective (fun _ => n) (congrArg Subtype.val h)

private theorem eq_pack (u : Fin r → Wedge 1) (w : Wedge r) :
    pack u = w ↔ ∀ i, u i = slice w i := by
  constructor
  · rintro rfl i
    exact (slice_pack u i).symm
  · intro h
    rw [funext h, pack_slice]

private theorem code_iff (b : Fin m → ℕ) (X : ∀ i, Level r (r * (8 * b i ^ 2)))
    (σ : ∀ i, bitsAt (b i) r) :
    (∀ i, markCode (b i) r (σ i) = X i) ↔
      ∀ j, coded b (fun i => σ i j) = column (fun i => (X i).val) j := by
  have e (i) : markCode (b i) r (σ i) = X i ↔
      ∀ j, (bitCode (b i) (σ i j)).val = slice (X i).val j := by
    rw [Subtype.ext_iff]
    exact eq_pack _ _
  simp only [e, coded, eq_pack, column, slice_pack]
  exact forall_comm

theorem joint_decoded (z : Fin m ↪ F) (y : Fin n ↪ F) (hz : ∀ i j, y j ≠ z i)
    (b : Fin m → ℕ) (hn : (∑ i, 4 * b i) ≤ n) (L : Bits b → F) :
    ∃ J : (Fin n → Bool) → F,
      (∀ x, J x ≠ 0 → (∑ j, (x j).toNat) ≤ (∑ i, 2 * b i) ∧ (∑ j, (x j).toNat) % 2 = 0) ∧
      ∀ (r : ℕ) (X : ∀ i, Level r (r * (8 * b i ^ 2))),
      (∑ x : Fin n → Fin r → Bool, joint J x * wick fieldKernel
        (bundle y (fun i => occupancy (x i)) (List.finRange n) ++
          bundle z (fun i => (X i).val) (List.finRange m))) =
        ∑ σ : (i : Fin m) → bitsAt (b i) r,
          if ∀ i, markCode (b i) r (σ i) = X i then ∏ j, L (fun i => σ i j) else 0 := by
  obtain ⟨J, hJ, h⟩ := plant_joint z y hz b hn L
  refine ⟨J, hJ, fun r X => ?_⟩
  rw [h _ _ (fun i => (X i).property)]
  unfold decoded
  rw [Fintype.prod_sum]
  let E : (∀ i, bitsAt (b i) r) ≃ (Fin r → Bits b) :=
    ⟨fun x j i => x i j, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩
  rw [← E.sum_comp]
  refine sum_congr rfl fun σ _ => ?_
  simp only [code_iff b X σ]
  change (∏ j, if coded b (fun i => σ i j) = column (fun i => (X i).val) j
    then L (fun i => σ i j) else 0) = _
  split_ifs with hσ
  · exact prod_congr rfl fun j _ => ite_eq_left (hσ j)
  · push Not at hσ
    obtain ⟨j, hj⟩ := hσ
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Plant
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped NNReal

variable {K S I J : Type} [Field K] [Fintype S] [Nonempty S]

structure Replacement (D : Tensor K S) (T : I → Tensor K S)
    (p : I → ℝ) (L H : ℝ) where
  block : ℕ
  positive : 0 < block
  letter : Type
  [finiteLetter : Fintype letter]
  length : ℕ
  bits : ℕ
  fits : Fintype.card letter ≤ 2 ^ bits
  good : letter → Fin length → I
  count : letter → Fin length → ℕ
  cheaper : ∀ j, (∑ i, (count j i : ℝ) * p (good j i)) + bits * H < block * L
  covers : D ^ block ≤ ∑ j, ∏ i, T (good j i) ^ count j i

instance proofInstance021_1 : ProjectionType (@Replacement.finiteLetter) := @Replacement.finiteLetter

private theorem scale_margin [Fintype J] (g : J → ℝ) (hg : ∀ j, 0 < g j) (H : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ j, H < g j * k := by
  choose a ha using fun j => exists_nat_gt (H / g j)
  refine ⟨(∑ j, a j) + 1, Nat.zero_lt_succ _, fun j => ?_⟩
  rw [mul_comm, ← div_lt_iff₀ (hg j)]
  apply (ha j).trans_le
  exact_mod_cast (Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
    (Finset.mem_univ j)).trans (Nat.le_succ _)

omit [Nonempty S] in
private theorem expand_word [Fintype J] (V : J → Tensor K S) (C r : ℕ) :
    (C : Tensor K S) * (∑ j, V j) ^ r =
      ∑ j : Fin C × (Fin r → J), ∏ i, V (j.2 i) := by
  simp only [Fintype.sum_prod_type, ← Fintype.sum_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem replace_aux [Fintype J] (D : Tensor K S) (T : I → Tensor K S)
    (p : I → ℝ) (L H : ℝ) (t : J → I) (n : J → ℕ) (b : ℕ) (hb : 0 < b)
    (hmargin : ∀ j, (n j : ℝ) * p (t j) < (b : ℝ) * L)
    (hspec : ∀ v : Tensor K S →+* ℝ≥0, Monotone v → ∃ j, v D ^ b < v (T (t j)) ^ n j)
    (hunit : ∃ j, n j = 0) : Nonempty (Replacement D T p L H) := by
  classical
  let m := Fintype.card J
  obtain ⟨k, hk, hg⟩ := scale_margin (fun j => (b : ℝ) * L - n j * p (t j))
    (fun j => sub_pos.mpr (hmargin j)) (m * H + 1)
  let V j := T (t j) ^ (n j * k)
  have hn : (∑ j, V j) ≠ 0 := by
    obtain ⟨j, hj⟩ := hunit
    have hv : V j = 1 := by simp [V, hj]
    have hs : 1 ≤ ∑ i, V i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hv]
      have h := Tensor.add_le_add_right 0 (∑ i ∈ Finset.univ.erase j, V i) 1 (Tensor.zero_le _)
      rw [zero_add] at h
      exact h
    intro h
    rw [h] at hs
    exact one_ne_zero (le_antisymm hs (Tensor.zero_le _))
  have hstrict (v : Tensor K S →+* ℝ≥0) (hv : Monotone v) :
      v (D ^ (b * k)) < v (∑ j, V j) := by
    obtain ⟨j, hj⟩ := hspec v hv
    rw [map_sum, map_pow, pow_mul]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
    simp only [V, map_pow, pow_mul]
    exact pow_lt_pow_left₀ hj zero_le hk.ne'
  obtain ⟨C, hC⟩ := Spectrum.strictComparison Tensor.add_le_add_right Tensor.mul_le_mul_left
    Tensor.zero_le Tensor.one_le Tensor.exists_bound hn hstrict
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 ((C : ℝ) * H))
  have hr0 : 0 < r := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hr)
  let W := Fin C × (Fin r → J)
  refine ⟨{ block := b * k * r, positive := by positivity, letter := W, length := r, bits := C + m * r
            fits := ?_, good := fun j i => t (j.2 i), count := fun j i => n (j.2 i) * k,
            cheaper := ?_, covers := ?_ }⟩
  · simp only [W, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le r)
  · intro j
    have hs : (∑ i : Fin r, ((n (j.2 i) * k : ℕ) : ℝ) * p (t (j.2 i))) ≤
        ∑ _ : Fin r, ((b : ℝ) * k * L - (m * H + 1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Nat.cast_mul]
      linarith only [hg (j.2 i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    push_cast at hs ⊢
    linarith only [hs, (le_max_right _ _).trans_lt hr]
  · have he := hC r
    rw [← pow_mul, expand_word] at he
    exact he

theorem failed_replacement [Nonempty I]
    (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (s : Finset I) (hL : 0 < ∑ i ∈ s, p i)
    (hpos : ∀ v : Tensor K S →+* ℝ, Monotone v → ∃ i, 1 < v (T i))
    (hfail : ¬ Consistent T p s) (H : ℝ) :
    Nonempty (Replacement (∏ i ∈ s, T i) T p (∑ i ∈ s, p i) H) := by
  obtain ⟨J, _, b, t, n, hb, hc, hv⟩ := failed_offers T hT p hp s hL hpos hfail
  refine replace_aux _ _ _ _ _ (fun j : Option J => j.elim (Classical.arbitrary I) t)
    (fun j => j.elim 0 n) b hb ?_ ?_ ⟨none, rfl⟩
  · rintro (_ | j)
    · simpa using mul_pos (Nat.cast_pos.mpr hb) hL
    · exact hc j
  · intro v h
    obtain ⟨j, hj⟩ := hv v h
    exact ⟨some j, hj⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral Set

variable {K S I : Type} [Field K] [Fintype S]

structure Proposal (T : I → Tensor K S) (H : ℝ) where
  demand : Finset I
  posted : I → ℝ
  move : Replacement (∏ i ∈ demand, T i) T posted (∑ i ∈ demand, posted i) H

variable {T : I → Tensor K S} {H : ℝ}

namespace Proposal

def cost (q : Proposal T H) (j : q.move.letter) (p : I → ℝ) : ℝ :=
  (∑ i, (q.move.count j i : ℝ) * p (q.move.good j i)) + q.move.bits * H

def Works (q : Proposal T H) (δ : ℝ) (p : I → ℝ) : Prop :=
  (∀ i ∈ q.demand, δ < p i) ∧ ∀ j, q.cost j p < q.move.block * ((∑ i ∈ q.demand, p i) - δ)

theorem Works.mono {q : Proposal T H} {δ ε : ℝ} {p : I → ℝ} (h : q.Works ε p)
    (hδε : δ ≤ ε) : q.Works δ p :=
  ⟨fun i hi => hδε.trans_lt (h.1 i hi), fun j => (h.2 j).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hδε _) (Nat.cast_nonneg _))⟩

private theorem open_works (q : Proposal T H) :
    IsOpen {x : ℝ × (I → ℝ) | q.Works x.1 x.2} := by
  simp only [Works, ofPred_and, ofPred_forall]
  apply IsOpen.inter
  · exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_fst ((continuous_apply i).comp continuous_snd)
  · refine isOpen_iInter_of_finite fun j => isOpen_lt ?_ (by fun_prop)
    unfold cost
    fun_prop

private theorem positive_margin (q : Proposal T H)
    (hp : ∀ i ∈ q.demand, 0 < q.posted i) : ∃ δ : ℝ, 0 < δ ∧ q.Works δ q.posted := by
  have ho : IsOpen {δ : ℝ | q.Works δ q.posted} :=
    q.open_works.preimage (continuous_id.prodMk continuous_const)
  have h0 : q.Works 0 q.posted := ⟨hp, fun j => by simpa [cost] using q.move.cheaper j⟩
  obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨δ / 2, half_pos hδ, hs ?_⟩
  simpa [Metric.mem_ball, abs_of_pos hδ] using half_lt_self hδ

end Proposal

theorem uniform_move_bound (menu : Finset (Proposal T H)) :
    ∃ C : ℕ, ∀ q ∈ menu, q.move.block ≤ C ∧ ∀ j, ∑ k, q.move.count j k ≤ C := by
  let size (q : Proposal T H) := q.move.block + ∑ j, ∑ k, q.move.count j k
  refine ⟨∑ q ∈ menu, size q, fun q hq => ?_⟩
  have h := Finset.single_le_sum (fun i _ => Nat.zero_le (size i)) hq
  refine ⟨(Nat.le_add_right _ _).trans h, fun j => ?_⟩
  exact (Finset.single_le_sum (f := fun i => ∑ k, q.move.count i k)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((Nat.le_add_left _ _).trans h)

variable [Nonempty S] [Nonempty I]

theorem finite_menu (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0) (s : Finset I)
    (hpos : ∀ v : Tensor K S →+* ℝ, Monotone v → ∃ i, 1 < v (T i))
    (Q : Set (I → ℝ)) (hc : IsCompact Q) (hp : ∀ p ∈ Q, ∀ i, 0 ≤ p i)
    (hn : ∀ p ∈ Q, ∃ i ∈ s, 0 < p i) (hf : ∀ p ∈ Q, ¬ Consistent T p s) (H : ℝ) :
    ∃ menu : Finset (Proposal T H), ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Q, ∃ q ∈ menu, q.demand ⊆ s ∧ q.demand.Nonempty ∧ q.Works δ p := by
  classical
  let J := {q : Proposal T H // q.demand ⊆ s ∧ q.demand.Nonempty} × {δ : ℝ // 0 < δ}
  let U (j : J) := {p : I → ℝ | j.1.val.Works j.2 p}
  have ho (j : J) : IsOpen (U j) :=
    j.1.val.open_works.preimage (continuous_const.prodMk continuous_id)
  have hu : Q ⊆ ⋃ j, U j := by
    intro p h
    let t := s.filter fun i => 0 < p i
    have ht : t.Nonempty := by
      obtain ⟨i, hi, hpi⟩ := hn p h
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpi⟩⟩
    have ht' : ∀ i ∈ t, 0 < p i := fun i hi => (Finset.mem_filter.mp hi).2
    have bad : ¬ Consistent T p t := by
      rintro ⟨d, v, hd, hv, hcap, he⟩
      refine hf p h ⟨d, v, hd, hv, hcap, fun i hi => ?_⟩
      by_cases hpi : 0 < p i
      · exact he i (Finset.mem_filter.mpr ⟨hi, hpi⟩)
      · exact le_antisymm (hcap i) ((le_of_not_gt hpi).trans (Tensor.values_nonneg hd hv _))
    obtain ⟨R⟩ := failed_replacement T hT p (hp p h) t (Finset.sum_pos ht' ht) hpos bad H
    let q : Proposal T H := ⟨t, p, R⟩
    obtain ⟨δ, hδ, hq⟩ := q.positive_margin ht'
    exact mem_iUnion.mpr ⟨(⟨q, Finset.filter_subset _ _, ht⟩, ⟨δ, hδ⟩), hq⟩
  obtain ⟨u, h⟩ := hc.elim_finite_subcover U ho hu
  let v := insert 1 (u.image fun j => j.2.val)
  have hv : v.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨u.image (fun j => j.1.val), v.min' hv, ?_, fun p hp => ?_⟩
  · rcases Finset.mem_insert.mp (v.min'_mem hv) with he | he
    · rw [he]; exact zero_lt_one
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
      exact hj ▸ j.2.property
  · obtain ⟨j, hj, hh⟩ := mem_iUnion₂.mp (h hp)
    have hδ : j.2.val ∈ v := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)
    exact ⟨_, Finset.mem_image_of_mem _ hj, j.1.property.1, j.1.property.2,
      Proposal.Works.mono hh (v.min'_le _ hδ)⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral Set

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] [Fintype I]

def NearPrices (T : I → Tensor K S) (s : Finset I) (ρ : ℝ) (p : I → ℝ) : Prop :=
  ∃ P, (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K S D) ∧
    (∀ i, P (T i) < p i + ρ) ∧ ∀ i ∈ s, |p i - P (T i)| < ρ

omit [Nonempty S] in
private theorem near_open (T : I → Tensor K S) (s : Finset I) (ρ : ℝ) :
    IsOpen {p | NearPrices T s ρ p} := by
  let J := {P // P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K S D}
  let U (j : J) := {p : I → ℝ | (∀ i, j.val (T i) < p i + ρ) ∧
    ∀ i ∈ s, |p i - j.val (T i)| < ρ}
  have he : {p | NearPrices T s ρ p} = ⋃ j, U j := by
    ext p
    rw [mem_iUnion]
    exact ⟨fun ⟨P, hP, h⟩ => ⟨⟨P, hP⟩, h⟩, fun ⟨j, h⟩ => ⟨j.val, j.property, h⟩⟩
  rw [he]
  refine isOpen_iUnion fun j => ?_
  simp only [U, ofPred_and, ofPred_forall]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_biInter_finset fun i _ => isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const)

theorem menu_dichotomy [Nonempty I] (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0)
    (s : Finset I) (hpos : ∀ v : Tensor K S →+* ℝ, Monotone v → ∃ i, 1 < v (T i))
    (a : I → ℝ) (H : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ menu : Finset (Proposal T H), ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Icc 0 a, NearPrices T s ρ p ∨
        ∃ q ∈ menu, q.demand ⊆ s ∧ q.demand.Nonempty ∧ q.Works δ p := by
  let Q := Icc 0 a ∩ {p | NearPrices T s ρ p}ᶜ
  have hc : IsCompact Q := isCompact_Icc.inter_right (near_open T s ρ).isClosed_compl
  have hp : ∀ p ∈ Q, ∀ i, 0 ≤ p i := fun _ h => h.1.1
  have hn (p) (h : p ∈ Q) : ∃ i ∈ s, 0 < p i := by
    by_contra! hz
    refine h.2 ⟨0, .inl rfl, fun i => add_pos_of_nonneg_of_pos (hp p h i) hρ, fun i hi => ?_⟩
    simpa [le_antisymm (hz i hi) (hp p h i)] using hρ
  have hf (p) (h : p ∈ Q) : ¬ Consistent T p s := by
    rintro ⟨d, v, hd, hv, hb, he⟩
    refine h.2 ⟨Tensor.values d v, .inr ⟨d, d, ⟨hd, le_rfl⟩, v, hv, rfl⟩,
      fun i => (hb i).trans_lt (lt_add_of_pos_right _ hρ), fun i hi => ?_⟩
    simpa [he i hi] using hρ
  obtain ⟨m, δ, hd, hm⟩ := finite_menu T hT s hpos Q hc hp hn hf H
  exact ⟨m, δ, hd, fun p hp => (em (NearPrices T s ρ p)).imp_right fun h => hm p ⟨hp, h⟩⟩

variable [DecidableEq S]

theorem positive_link (c : S → S → Prop) (hc : ∀ x y, Relation.EqvGen c x y)
    (v : Tensor K S →+* ℝ) (hv : Monotone v) :
    ∃ x y, c x y ∧ 1 < v (Tensor.wire K x y 2) := by
  by_contra! hh
  have hz {x y : S} (h : Relation.EqvGen c x y) : Tensor.dist v x y = 0 := by
    induction h with
    | rel x y h =>
      have he : v (Tensor.wire K x y 2) = 1 := le_antisymm (hh x y h) (by
        simpa using hv (Tensor.one_le_wire K x y (n := 2) (by decide)))
      simp [Tensor.dist, he]
    | refl x => exact Tensor.dist_self _ _
    | symm x y _ ih => rw [Tensor.dist_comm, ih]
    | trans x y z _ _ ih ij =>
      exact le_antisymm (by simpa [ih, ij] using Tensor.dist_triangle v hv x y z)
        (Tensor.dist_nonneg v hv _ _)
  let x := Classical.arbitrary S
  have he := Tensor.price_place_eq v hv id (fun _ => x) (fun s => hz (hc s x))
    (Tensor.shared K Finset.univ 2)
  have h : (Finset.univ.image (fun _ : S => x)) = {x, x} := by ext t; simp [eq_comm]
  rw [Tensor.place_id, Tensor.place_shared, h, Tensor.shared_all] at he
  change v (2 : Tensor K S) = v (Tensor.wire K x x 2) at he
  rw [Tensor.wire_self K x (by decide), map_one, map_ofNat] at he
  norm_num at he

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset Spectral Stock

def histograms (A : Type) [Fintype A] (m : ℕ) : Finset (A → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : A => range (m + 1))).filter (fun t => ∑ i, t i = m)

theorem mem_histograms {A : Type} [Fintype A] {m : ℕ} {t : A → ℕ} :
    t ∈ histograms A m ↔ ∑ i, t i = m := by
  classical
  rw [histograms, mem_filter]
  refine ⟨And.right, fun h => ⟨Fintype.mem_piFinset.mpr fun i => ?_, h⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le
    ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq h))

theorem card_histograms (A : Type) [Fintype A] (m : ℕ) :
    (histograms A m).card ≤ (m + 1) ^ Fintype.card A := by
  classical
  unfold histograms
  refine (card_filter_le _ _).trans_eq ?_
  simp

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S]

omit [Nonempty S] in

theorem word_bound {A : Type} [Fintype A] (V : A → Tensor K S) (m : ℕ)
    {X : Tensor K S} (hX : ∀ h ∈ histograms A m, bundle V h ≤ X) :
    (∑ i, V i) ^ m ≤ (Fintype.card A : Tensor K S) ^ m * X := by
  classical
  let : AddLeftMono (Tensor K S) :=
    ⟨fun c a b h => by rw [add_comm c a, add_comm c b]; exact Tensor.add_le_add_right _ _ _ h⟩
  calc
    _ = ∑ f : Fin m → A, ∏ j, V (f j) := Fintype.sum_pow _ _
    _ ≤ ∑ _ : Fin m → A, X := sum_le_sum fun f _ => by
      let t (i : A) := (univ.filter (fun j => f j = i)).card
      have ht : t ∈ histograms A m := by
        apply mem_histograms.mpr
        simpa only [card_univ, Fintype.card_fin] using
          (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (by simp)).symm
      have h : (∏ j, V (f j)) = bundle V t := by
        rw [← prod_fiberwise' univ f V]
        simp only [prod_const, bundle, t]
      rw [h]
      exact hX t ht
    _ = _ := by simp [nsmul_eq_mul]

namespace Proposal

variable {T : I → Tensor K S} {H : ℝ} [DecidableEq I] (q : Proposal T H)

def orders (j : q.move.letter) : I → ℕ := collect (q.move.good j) (q.move.count j)

def output (u : Finset I) (m : ℕ) (h : q.move.letter → ℕ) (i : I) : ℕ :=
  Stock.copies u (q.move.bits * m) i + ∑ j, q.orders j i * h j

variable [Fintype I]

theorem batch_scaled (u : Finset I) (hu : (2 : Tensor K S) ≤ ∏ i ∈ u, T i)
    (m n z : ℕ) (hmn : m ≤ n)
    (hcover : ∀ t ∈ histograms q.move.letter (m * z), ∃ h ∈ histograms q.move.letter n,
      bundle (fun j => bundle T (q.orders j)) t ≤ (bundle (fun j => bundle T (q.orders j)) h) ^ z) :
    (bundle T (Stock.copies q.demand (q.move.block * m))) ^ z ≤
      ∑ h ∈ histograms q.move.letter n, (bundle T (q.output u n h)) ^ z := by
  classical
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left _ _ _ h⟩
  let : AddLeftMono (Tensor K S) :=
    ⟨fun c a b h => by rw [add_comm c a, add_comm c b]; exact Tensor.add_le_add_right _ _ _ h⟩
  let V j := bundle T (q.orders j)
  have hv (j) : V j = ∏ k, T (q.move.good j k) ^ q.move.count j k :=
    bundle_collect T (q.move.good j) (q.move.count j)
  have h : (∏ i ∈ q.demand, T i) ^ q.move.block ≤ ∑ j, V j := by
    simp only [hv]
    exact q.move.covers
  have hc : (Fintype.card q.move.letter : Tensor K S) ≤ (∏ i ∈ u, T i) ^ q.move.bits := by
    refine (Tensor.natCast_le q.move.fits).trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_left' hu _
  let X := ∑ h ∈ histograms q.move.letter n, (bundle V h) ^ z
  have hX (t) (ht : t ∈ histograms q.move.letter (m * z)) : bundle V t ≤ X := by
    obtain ⟨r, hr, htr⟩ := hcover t ht
    exact htr.trans (single_le_sum (f := fun h => (bundle V h) ^ z) (fun _ _ => Tensor.zero_le _) hr)
  have h₁ : 1 ≤ ∏ i ∈ u, T i := by
    have h₂ := Tensor.natCast_le (K := K) (S := S) (by decide : 1 ≤ 2)
    rw [Nat.cast_one, Nat.cast_ofNat] at h₂
    exact h₂.trans hu
  have hp := pow_le_pow_left' h₁ q.move.bits
  rw [one_pow] at hp
  rw [bundle_copies, pow_mul, ← pow_mul _ m z]
  refine ((pow_le_pow_left' h (m * z)).trans (word_bound V (m * z) hX)).trans ?_
  have hh := (pow_le_pow_left' hc (m * z)).trans (pow_le_pow_right' hp (Nat.mul_le_mul_right z hmn))
  refine (mul_le_mul_left hh X).trans_eq ?_
  unfold X
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  unfold output
  rw [bundle_add, bundle_copies, bundle_sum, mul_pow, pow_mul, pow_mul]
  rfl

theorem batch (u : Finset I) (hu : (2 : Tensor K S) ≤ ∏ i ∈ u, T i) (m : ℕ) :
    bundle T (Stock.copies q.demand (q.move.block * m)) ≤
      ∑ h ∈ histograms q.move.letter m, bundle T (q.output u m h) := by
  simpa only [pow_one] using q.batch_scaled u hu m m 1 le_rfl
    (fun t ht => ⟨t, by simpa using ht, by rw [pow_one]; exact le_refl _⟩)

omit [Nonempty S] in
theorem batch_cost (u : Finset I) (p : I → ℝ) {δ : ℝ}
    (hw : q.Works δ p) (hu : ∑ i ∈ u, p i ≤ H)
    {m : ℕ} {h : q.move.letter → ℕ} (hh : h ∈ histograms q.move.letter m) :
    total p (q.output u m h) ≤ (q.move.block * m : ℕ) * ((∑ i ∈ q.demand, p i) - δ) := by
  have hh' : ∑ j, (h j : ℝ) = m := by exact_mod_cast mem_histograms.mp hh
  let v := (∑ i ∈ q.demand, p i) - δ
  have hj (j : q.move.letter) : total p (q.orders j) ≤ q.move.block * v - q.move.bits * H := by
    rw [orders, total_collect]
    exact (le_sub_iff_add_le).mpr (hw.2 j).le
  unfold output
  rw [total_add, total_copies, total_sum]
  calc
    _ ≤ (q.move.bits * m : ℕ) * H + ∑ j, (q.move.block * v - q.move.bits * H) * (h j : ℝ) := add_le_add (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
        (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hj j) (Nat.cast_nonneg _))
    _ = _ := by rw [← mul_sum, hh']; unfold v; push_cast; ring

end Proposal
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

structure Intervention (I E : Type) where
  choice : Type
  [finiteChoice : Fintype choice]
  take : I → ℕ
  put : choice → I → ℕ
  core : choice → E → ℕ

instance proofInstance021_2 : ProjectionType (@Intervention.finiteChoice) := @Intervention.finiteChoice

namespace Intervention

variable {I E : Type} (q : Intervention I E)

def next (z : I → ℕ) (j : q.choice) (i : I) := z i - q.take i + q.put j i

def cost [Fintype E] (j : q.choice) : ℕ := ∑ e, q.core j e

open Spectral Stock

variable {K S : Type} [Field K] [Fintype S] [Fintype I] [Fintype E]

def Covers (T : I → Tensor K S) (V : E → Tensor K S) : Prop :=
  bundle T q.take ≤ ∑ j, bundle T (q.put j) * bundle V (q.core j)

theorem covers_next {T : I → Tensor K S} {V : E → Tensor K S} (h : q.Covers T V)
    (z : I → ℕ) (hz : q.take ≤ z) :
    bundle T z ≤ ∑ j, bundle T (q.next z j) * bundle V (q.core j) := by
  let x := fun i => z i - q.take i
  calc
    _ = bundle T x * bundle T q.take := by
      rw [← bundle_add, show (fun i => x i + q.take i) = z from funext fun i => Nat.sub_add_cancel (hz i)]
    _ ≤ bundle T x * ∑ j, bundle T (q.put j) * bundle V (q.core j) := Tensor.mul_le_mul_left _ _ _ h
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, ← bundle_add]
      rfl

end Intervention
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral Stock Finset

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J]

namespace Intervention

def Efficient (q : Intervention I E) (p : I → ℝ) (δ : ℝ) (B m : ℕ) : Prop :=
  (∀ i, q.take i ≤ B * m ∧ (q.take i ≠ 0 → δ ≤ p i)) ∧
  ∀ j, (∀ i, q.put j i ≤ B * m) ∧
    total p (q.put j) + q.cost j + m * δ ≤ total p q.take

def affects (q : Intervention I E) (i : I) : Prop :=
  q.take i ≠ 0 ∨ ∃ j, q.put j i ≠ 0

end Intervention

namespace Stock

omit [Fintype I] in
theorem collect_nonzero [DecidableEq I] {g : J → I} {x : J → ℕ} {i : I}
    (h : collect g x i ≠ 0) : ∃ j, g j = i ∧ x j ≠ 0 := by
  obtain ⟨j, hj, hn⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨j, (mem_filter.mp hj).2, hn⟩

omit [Fintype I] in
theorem collect_inj [DecidableEq I] {g : J → I} (hg : Function.Injective g)
    (x : J → ℕ) (j : J) : collect g x (g j) = x j := by
  unfold collect
  exact sum_eq_single j (fun k hk hn => (hn (hg (mem_filter.mp hk).2)).elim) (by simp)

theorem total_split (p : I → ℝ) (x : I ⊕ E → ℕ) :
    total (Sum.elim p (fun _ => 1)) x = total p (x ∘ Sum.inl) + (∑ e, x (.inr e) : ℕ) := by
  simp [total, Fintype.sum_sum_type]

theorem bundle_split {R : Type*} [CommMonoid R] (T : I ⊕ E → R) (x : I ⊕ E → ℕ) :
    bundle T x = bundle (T ∘ Sum.inl) (x ∘ Sum.inl) * bundle (T ∘ Sum.inr) (x ∘ Sum.inr) :=
  Fintype.prod_sum_type _

end Stock

namespace Proposal

variable {K S : Type} [Field K] [Fintype S] {T : J → Tensor K S} {H : ℝ}
  [DecidableEq I] [DecidableEq E] [DecidableEq J]
  (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m : ℕ)

def trade : Intervention I E where
  choice := ↥(histograms q.move.letter m)
  take := collect g (Stock.copies q.demand (q.move.block * m)) ∘ Sum.inl
  put j := collect g (q.output u m j.val) ∘ Sum.inl
  core j := collect g (q.output u m j.val) ∘ Sum.inr

omit [Fintype I] [Fintype E] in
theorem trade_support {i : I} (h : (q.trade g u m).affects i) : ∃ j, g j = .inl i := by
  rcases h with h | ⟨_, h⟩ <;>
    obtain ⟨j, hj, _⟩ := collect_nonzero h <;> exact ⟨j, hj⟩

omit [Fintype I] [Fintype E] in
theorem take_core (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i) (e : E) :
    collect g (Stock.copies q.demand (q.move.block * m)) (.inr e) = 0 := by
  by_contra h
  obtain ⟨j, hj, hn⟩ := collect_nonzero h
  obtain ⟨i, hi⟩ := hd j (by by_contra h; simp [Stock.copies, h] at hn)
  rw [hi] at hj
  contradiction

theorem trade_efficient (hg : Function.Injective g)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i)
    (hu : ∀ j ∈ u, ∃ e, g j = .inr e) (hc : (u.card : ℝ) ≤ H)
    {p : I → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : q.Works δ (Sum.elim p (fun _ => 1) ∘ g))
    {B : ℕ} (hb : q.move.block ≤ B) (ho : ∀ j, ∑ k, q.move.count j k ≤ B) :
    (q.trade g u m).Efficient p δ B m := by
  let P : I ⊕ E → ℝ := Sum.elim p (fun _ => 1)
  have hcore : ∑ i ∈ u, (P ∘ g) i ≤ H := by
    refine le_trans ?_ hc
    rw [show (u.card : ℝ) = ∑ _ ∈ u, (1 : ℝ) by simp]
    apply sum_le_sum
    intro j hj
    obtain ⟨e, he⟩ := hu j hj
    simp [P, he]
  constructor
  · intro i
    by_cases hz : (q.trade g u m).take i = 0
    · simp [hz]
    obtain ⟨j, hj, hne⟩ := collect_nonzero hz
    have hjd : j ∈ q.demand := by by_contra h; simp [Stock.copies, h] at hne
    refine ⟨?_, fun _ => ?_⟩
    · change collect g _ (.inl i) ≤ _
      rw [← hj, collect_inj hg, Stock.copies, ite_eq_left hjd]
      exact Nat.mul_le_mul_right m hb
    · simpa [hj] using (hw.1 j hjd).le
  intro h
  constructor
  · intro i
    by_cases hz : (q.trade g u m).put h i = 0
    · simp [hz]
    obtain ⟨j, hj, _⟩ := collect_nonzero hz
    have hju : j ∉ u := by
      intro hj'
      obtain ⟨e, he⟩ := hu j hj'
      rw [hj] at he
      contradiction
    change collect g _ (.inl i) ≤ _
    rw [← hj, collect_inj hg, output, Stock.copies, ite_eq_right hju, zero_add]
    calc
      _ ≤ ∑ k, B * h.val k := by
        apply sum_le_sum
        intro k _
        apply Nat.mul_le_mul_right
        exact (sum_le_sum_of_subset (filter_subset _ _)).trans (ho k)
      _ = _ := by rw [← mul_sum, mem_histograms.mp h.property]
  · have hs := q.batch_cost u (P ∘ g) hw hcore h.property
    have hy : total p (q.trade g u m).take = (q.move.block * m : ℕ) * ∑ j ∈ q.demand, (P ∘ g) j := by
      rw [← total_copies, ← total_collect, total_split]
      simp only [q.take_core g m hd, sum_const_zero, Nat.cast_zero, add_zero]
      rfl
    rw [← total_collect, total_split] at hs
    change total p ((q.trade g u m).put h) + (q.trade g u m).cost h ≤ _ at hs
    have hm : (m : ℝ) ≤ (q.move.block * m : ℕ) := by
      exact_mod_cast Nat.le_mul_of_pos_left m q.move.positive
    linarith only [hs, hy, mul_le_mul_of_nonneg_right hm hδ]

end Proposal
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Intervention

open Stock Spectral Finset

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J] [DecidableEq J]
variable (q : J → Intervention I E)

def parallel : Intervention I E where
  choice := ∀ j, (q j).choice
  take i := ∑ j, (q j).take i
  put u i := ∑ j, (q j).put (u j) i
  core u e := ∑ j, (q j).core (u j) e

def Overlap (N : ℕ) : Prop :=
  ∀ i, ∃ U : Finset J, U.card ≤ N ∧ ∀ j, (q j).affects i → j ∈ U

theorem parallel_covers {K S : Type} [Field K] [Fintype S]
    {T : I → Tensor K S} {V : E → Tensor K S} (h : ∀ j, (q j).Covers T V) :
    (parallel q).Covers T V := by
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left _ _ _ h⟩
  have hb {A : Type} [Fintype A] (t : A → Tensor K S) (z : J → A → ℕ) :
      bundle t (fun i => ∑ j, z j i) = ∏ j, bundle t (z j) := by
    simpa only [mul_one, pow_one] using bundle_sum t z (fun _ => 1)
  unfold Covers parallel
  simp only [hb, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j c => bundle T ((q j).put c) * bundle V ((q j).core c))]
  exact prod_le_prod fun j _ => h j

theorem parallel_bounds {N B m : ℕ} {p : I → ℝ} {δ : ℝ}
    (ho : Overlap q N) (h : ∀ j, (q j).Efficient p δ B m) (i : I) :
    (parallel q).take i ≤ N * (B * m) ∧ ((parallel q).take i ≠ 0 → δ ≤ p i) ∧
      ∀ u, (parallel q).put u i ≤ N * (B * m) := by
  obtain ⟨U, hu, hl⟩ := ho i
  have bound (f : J → ℕ) (hf : ∀ j, f j ≤ B * m) (hs : ∀ j, f j ≠ 0 → (q j).affects i) :
      ∑ j, f j ≤ N * (B * m) := by
    rw [← sum_subset (subset_univ U) (fun j _ hj => Classical.byContradiction
      (fun h => hj (hl j (hs j h))))]
    refine (sum_le_sum (fun j _ => hf j)).trans ?_
    simpa using Nat.mul_le_mul_right (B * m) hu
  refine ⟨bound _ (fun j => ((h j).1 i).1) (fun _ => Or.inl), ?_, ?_⟩
  · intro ht
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero ht
    exact ((h j).1 i).2 hj
  · intro u
    exact bound _ (fun j => ((h j).2 (u j)).1 i) (fun j h => .inr ⟨u j, h⟩)

theorem parallel_saving {B m : ℕ} {p : I → ℝ} {δ : ℝ}
    (h : ∀ j, (q j).Efficient p δ B m) (u : (parallel q).choice) :
    total p ((parallel q).put u) + (parallel q).cost u + Fintype.card J * ((m : ℝ) * δ) ≤
      total p (parallel q).take := by
  have hp (z : J → I → ℕ) : total p (fun i => ∑ j, z j i) = ∑ j, total p (z j) := by
    simpa using total_sum p z (fun _ => 1)
  have hc : (parallel q).cost u = ∑ j, (q j).cost (u j) := sum_comm
  rw [hc, Nat.cast_sum]
  change total p (fun i => ∑ j, (q j).put (u j) i) + _ + _ ≤ total p (fun i => ∑ j, (q j).take i)
  rw [hp, hp]
  simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => ((h j).2 (u j)).2)

theorem parallel_change {N B m M : ℕ} (d : I → ℕ) (hd : ∀ i, d i ≤ M) {a : I → ℝ} {z : I → ℕ} {μ δ : ℝ} (hμ : 0 < μ)
    (ho : Overlap q N) (h : ∀ j, (q j).Efficient (fun i => price μ (a i) (z i)) δ B m)
    (hs : (N * (B * m) : ℕ) ≤ μ * δ) :
    (parallel q).take ≤ z ∧ ∀ u,
      potential μ a ((parallel q).next z u + d) + (parallel q).cost u +
        Fintype.card J * ((m : ℝ) * δ) ≤
        potential μ a z + total (fun i => price μ (a i) (z i)) d +
          Fintype.card I * (((N * (B * m) : ℕ) : ℝ) + M) ^ 2 / (2 * μ) := by
  let Q := parallel q
  let t : ℝ := (N * (B * m) : ℕ)
  have ht (i) : (Q.take i : ℝ) ≤ t := Nat.cast_le.mpr (parallel_bounds q ho h i).1
  have hz : Q.take ≤ z := by
    intro i
    by_cases he : Q.take i = 0
    · simp [he]
    apply (Nat.cast_le (α := ℝ)).mp
    refine (ht i).trans (hs.trans ?_)
    exact (mul_le_mul_of_nonneg_left ((parallel_bounds q ho h i).2.1 he) hμ.le).trans
      (mul_price_le hμ)
  refine ⟨hz, fun u => ?_⟩
  let p i := price μ (a i) (z i)
  let y := Q.next z u + d
  have diff (i) : (y i : ℝ) - z i = (Q.put u i : ℝ) - Q.take i + d i := by
    simp only [y, Pi.add_apply, next, Nat.cast_add, Nat.cast_sub (hz i)]
    ring
  have linear : (∑ i, p i * ((y i : ℝ) - z i)) = total p (Q.put u) - total p Q.take + total p d := by
    simp only [diff, total, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have error : (∑ i, ((y i : ℝ) - z i) ^ 2) ≤ Fintype.card I * (t + M) ^ 2 := by
    rw [show (Fintype.card I : ℝ) * (t + M) ^ 2 = ∑ _ : I, (t + M) ^ 2 by simp]
    apply sum_le_sum
    intro i _
    rw [diff]
    have hk : (Q.put u i : ℝ) ≤ t := Nat.cast_le.mpr ((parallel_bounds q ho h i).2.2 u)
    have hi : (d i : ℝ) ≤ M := Nat.cast_le.mpr (hd i)
    nlinarith only [hk, ht i, hi, Nat.cast_nonneg (α := ℝ) (Q.take i), Nat.cast_nonneg (α := ℝ) (Q.put u i),
      Nat.cast_nonneg (α := ℝ) (d i)]
  have inc := potential_increment (z := z) (y := y) (a := a) hμ
  rw [linear] at inc
  have red := parallel_saving q h u
  change total p (Q.put u) + Q.cost u + _ ≤ total p Q.take at red
  change potential μ a y + Q.cost u + _ ≤ potential μ a z + total p d + Fintype.card I * (t + M) ^ 2 / (2 * μ)
  linarith only [inc, red, div_le_div_of_nonneg_right error (by positivity : 0 ≤ 2 * μ)]

theorem parallel_gain {N B m : ℕ} {a : I → ℝ} {z : I → ℕ} {μ δ : ℝ} (hμ : 0 < μ)
    (ho : Overlap q N) (h : ∀ j, (q j).Efficient (fun i => price μ (a i) (z i)) δ B m)
    (hs : (N * (B * m) : ℕ) ≤ μ * δ) :
    (parallel q).take ≤ z ∧ ∀ u,
      potential μ a ((parallel q).next z u) + (parallel q).cost u +
        Fintype.card J * ((m : ℝ) * δ) ≤
        potential μ a z + Fintype.card I * (N * (B * m) : ℕ) ^ 2 / (2 * μ) := by
  simpa [total] using parallel_change q 0 (M := 0) (fun _ => le_rfl) hμ ho h hs

end OAI.LinearAlgebra.MatrixExponent.Routing.Intervention
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset Stock

variable {I E : Type} [Fintype I] [Fintype E]

inductive Plan (a : I → ℝ) (P : Intervention I E → Prop) (budget : ℝ) :
    ℕ → (I → ℕ) → ℝ → Prop
  | close {k z u} : u + total a z ≤ budget → Plan a P budget k z u
  | step {k z u} (q : Intervention I E) : P q → q.take ≤ z →
      (∀ j, Plan a P budget k (q.next z j) (u + q.cost j)) → Plan a P budget (k + 1) z u

variable [DecidableEq I] {a : I → ℝ} {μ C : ℝ} (L : Finset I)

private theorem injection (z : I → ℕ) (n : ℕ) (hμ : 0 < μ) (hn : (n : ℝ) ≤ μ)
    (hp : ∑ i ∈ L, price μ (a i) (z i) ≤ C * L.card) :
    potential μ a (z + Stock.copies L n) ≤ potential μ a z + (C + 1) * L.card * n := by
  let p i := price μ (a i) (z i)
  have hi (i : I) : value μ (a i) ((z + Stock.copies L n) i) ≤
      value μ (a i) (z i) + (if i ∈ L then (p i + 1) * n else 0) := by
    by_cases h : i ∈ L
    · simp only [Pi.add_apply, Stock.copies, ite_eq_left h, Nat.cast_add]
      refine (value_increment (z := (z i : ℝ)) hμ).trans ?_
      have he : (n : ℝ) ^ 2 / (2 * μ) ≤ n := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      simp only [add_sub_cancel_left]
      unfold p
      linarith
    · simp [Stock.copies, h]
  have h := sum_le_sum (s := univ) fun i _ => hi i
  simp only [sum_add_distrib, sum_ite_mem, univ_inter, ← sum_mul, sum_const,
    nsmul_eq_mul, mul_one] at h
  change potential μ a _ ≤ potential μ a _ + _ at h
  exact h.trans (by gcongr; linarith)

theorem plan {P : Intervention I E → Prop} (w k : ℕ) (hμ : 1 ≤ μ)
    (ha : ∀ i, 0 ≤ a i) (hC : 0 ≤ C) {s : ℝ}
    (hcap : μ * (∑ i, a i ^ 2) ≤ 2 * L.card * w)
    (hk : (C + 1) * L.card * w < k * s)
    (act : ∀ z : I → ℕ, C * L.card < ∑ i ∈ L, price μ (a i) (z i) →
      ∃ q, P q ∧ q.take ≤ z ∧ ∀ j,
        potential μ a (q.next z j) + q.cost j + s ≤ potential μ a z) :
    Plan a P ((C + 2) * L.card * w) k (Stock.copies L w) 0 := by
  let r := (C + 1) * (L.card : ℝ)
  have hμ' : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have aux (t : ℕ) : ∀ v : ℕ, ∀ (z : I → ℕ) (u : ℝ),
      potential μ a z + r * v < t * s →
      u + potential μ a z + r * v ≤ r * w →
      Plan a P ((C + 2) * L.card * w) t (z + Stock.copies L v) u := by
    induction t with
    | zero =>
      intro v z u h _
      simp only [Nat.cast_zero, zero_mul] at h
      exact (h.not_ge (add_nonneg (potential_nonneg hμ' ha) (by unfold r; positivity))).elim
    | succ t ih =>
      intro v
      induction v using Nat.strong_induction_on with
      | ind v prev =>
        intro z u ht hu
        by_cases hv : v = 0
        · subst v
          rw [show Stock.copies L 0 = 0 by ext i; simp [Stock.copies], add_zero]
          apply Plan.close
          have h : total a z ≤ potential μ a z + μ * (∑ i, a i ^ 2) / 2 := by
            simpa only [total, mul_comm] using potential_close (z := z) (a := a) hμ'
          simp only [Nat.cast_zero, mul_zero, add_zero, r] at hu
          linarith only [hu, h, hcap]
        by_cases hp : ∑ i ∈ L, price μ (a i) (z i) ≤ C * L.card
        · let n := min v ⌊μ⌋₊
          have hn0 : 0 < n := lt_min (by omega) (Nat.floor_pos.mpr hμ)
          have hnv : n ≤ v := min_le_left _ _
          have hn : (n : ℝ) ≤ μ := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hμ'.le)
          have hin := injection L z n hμ' hn hp
          change _ ≤ potential μ a z + r * n at hin
          have he : z + Stock.copies L v = (z + Stock.copies L n) + Stock.copies L (v - n) := by
            funext i
            by_cases e : i ∈ L <;> simp [Stock.copies, e]
            omega
          rw [he]
          apply prev (v - n) (by omega)
          · rw [Nat.cast_sub hnv]
            linarith only [hin, ht]
          · rw [Nat.cast_sub hnv]
            linarith only [hin, hu]
        · obtain ⟨q, hq, hz, hd⟩ := act z (lt_of_not_ge hp)
          apply Plan.step (z := z + Stock.copies L v) q hq (fun i => (hz i).trans (Nat.le_add_right _ _))
          intro j
          have he : q.next (z + Stock.copies L v) j = q.next z j + Stock.copies L v := by
            funext i
            have htake : q.take i ≤ z i := hz i
            simp only [Intervention.next, Pi.add_apply]
            omega
          rw [he]
          apply ih
          · rw [Nat.cast_succ] at ht
            linarith only [ht, hd j, Nat.cast_nonneg (α := ℝ) (q.cost j)]
          · have hs : 0 ≤ s := by
              by_contra! bad
              have : 0 ≤ (C + 1) * (L.card : ℝ) * w := by positivity
              exact (this.trans_lt hk).not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) bad.le)
            linarith only [hu, hd j, hs]
  simpa using aux k w 0 0 (by simpa only [potential_zero ha, zero_add] using hk)
    (by simp [potential_zero ha])

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical

structure Root (G : Type) [Group G] where
  site : Type
  [act : MulAction G site]
  center : site

instance proofInstance021_3 : ProjectionType (@Root.act) := @Root.act

namespace Root

variable {G : Type} [Group G] {X Y : Type*}

def label (r : Root G) (a : G) : r.site := a • r.center

def shift (a : G) (r : Root G) : Root G := ⟨r.site, r.label a⟩

def see (r : Root G) (a b : G) : Bool := decide (r.label a = r.label b)

def Agree (E : Finset G) (r s : Root G) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, r.see a b = s.see a b

def Local (f : Root G → X) : Prop :=
  ∃ E : Finset G, ∀ r s, Agree E r s → f r = f s

theorem Agree.mono {E D : Finset G} {r s : Root G} (h : Agree E r s) (hd : D ⊆ E) :
    Agree D r s := fun _ ha _ hb => h _ (hd ha) _ (hd hb)

theorem local_see (a b : G) : Local (fun r : Root G => r.see a b) :=
  ⟨{a, b}, fun _ _ h => h a (by simp) b (by simp)⟩

theorem Local.map {f : Root G → X} (h : Local f) (g : X → Y) : Local (g ∘ f) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, fun r s he => congrArg g (hE r s he)⟩

theorem Local.pair {f : Root G → X} {g : Root G → Y} (h : Local f) (k : Local g) :
    Local (fun r => (f r, g r)) := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨D, hD⟩ := k
  exact ⟨E ∪ D, fun r s he => Prod.ext (hE r s (he.mono Finset.subset_union_left))
    (hD r s (he.mono Finset.subset_union_right))⟩

theorem local_pi {J : Type*} [Finite J] {V : J → Type*} {f : Root G → ∀ j, V j}
    (h : ∀ j, Local (fun r => f r j)) : Local f := by
  let _ := Fintype.ofFinite J
  choose E hE using h
  exact ⟨Finset.univ.biUnion E, fun r s he => funext fun j =>
    hE j r s (he.mono (Finset.subset_biUnion_of_mem _ (Finset.mem_univ j)))⟩

theorem Local.shift {f : Root G → X} (h : Local f) (a : G) : Local (f ∘ Root.shift a) := by
  obtain ⟨E, hE⟩ := h
  refine ⟨E.image (· * a), fun r s he => hE _ _ ?_⟩
  intro x hx y hy
  have hh := he _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
  simp only [see, label, Root.shift, mul_smul] at hh ⊢
  exact hh

theorem Local.of_eq {f : Root G → X} {g : Root G → Y}
    (h : Local f) (hg : ∀ r s, f r = f s → g r = g s) : Local g := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, fun r s he => hg r s (hE r s he)⟩

end Root
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical

structure Decor (G : Type) [Group G] (q : ℕ) extends Root G where
  mark : site → Fin (2 ^ q)

namespace Decor

variable {G : Type} [Group G] {q : ℕ} {X Y : Type*}

def Local (f : Decor G q → X) : Prop :=
  ∃ E : Finset G, ∀ x y, Root.Agree E x.toRoot y.toRoot →
    (∀ a ∈ E, x.mark (x.label a) = y.mark (y.label a)) → f x = f y

theorem local_root {f : Root G → X} (h : Root.Local f) :
    Local (fun x : Decor G q => f x.toRoot) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, fun x y he _ => hE x.toRoot y.toRoot he⟩

theorem local_mark (a : G) : Local (fun x : Decor G q => x.mark (x.label a)) :=
  ⟨{a}, fun _ _ _ h => h a (Finset.mem_singleton_self _)⟩

theorem Local.map {f : Decor G q → X} (h : Local f) (g : X → Y) : Local (g ∘ f) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, fun x y he hv => congrArg g (hE x y he hv)⟩

theorem Local.pair {f : Decor G q → X} {g : Decor G q → Y} (h : Local f) (k : Local g) :
    Local (fun r => (f r, g r)) := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨D, hD⟩ := k
  exact ⟨E ∪ D, fun r s he hv =>
    Prod.ext (hE _ _ (he.mono Finset.subset_union_left) fun a ha => hv a (Finset.mem_union_left _ ha))
      (hD _ _ (he.mono Finset.subset_union_right) fun a ha => hv a (Finset.mem_union_right _ ha))⟩

theorem local_pi {J : Type*} [Finite J] {V : J → Type*} {f : Decor G q → ∀ j, V j}
    (h : ∀ j, Local (fun r => f r j)) : Local f := by
  let _ := Fintype.ofFinite J
  choose E hE using h
  refine ⟨Finset.univ.biUnion E, fun r s he hv => funext fun j => ?_⟩
  have hj := Finset.subset_biUnion_of_mem E (Finset.mem_univ j)
  exact hE j r s (he.mono hj) (fun a ha => hv a (hj ha))

end Decor
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped Classical

structure BallShape (B : Type) where
  src : B
  dst : B
  edges : Finset (B × B)
  flip : ∀ a b, (a, b) ∈ edges → (b, a) ∈ edges
  connected : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ edges) a b

namespace BallShape

variable {B S K : Type} [Fintype B] [Fintype S] [Field K]

instance : Finite (BallShape B) :=
  Finite.of_injective (fun b => (b.src, b.dst, b.edges)) (by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
    cases h
    rfl)

variable [DecidableEq B] [DecidableEq S] (b : BallShape B) (A : Finset (Tensor K S))

abbrev Requests (B : Type) (A : Finset (Tensor K S)) := Option ((S → B) × Fin A.card)
abbrev Goods := Requests B A ⊕ b.edges

def tensor : b.Goods A → Tensor K B
  | .inl none => Tensor.wire K b.src b.dst 2
  | .inl (some (z, i)) => Tensor.place z (A.equivFin.symm i).val
  | .inr e => Tensor.wire K e.val.1 e.val.2 2

def rates (v : ℝ) (x : (S → B) → Tensor K S → ℝ) : b.Goods A → ℝ
  | .inl none => v
  | .inl (some (z, i)) => x z (A.equivFin.symm i).val
  | .inr _ => 1

def demands : Finset (b.Goods A) := Finset.univ.map Function.Embedding.inl
def links : Finset (b.Goods A) := Finset.univ.map Function.Embedding.inr

theorem broadcast : (2 : Tensor K B) ≤ ∏ i ∈ b.links A, b.tensor A i := by
  let _ : Nonempty B := ⟨b.src⟩
  simp only [links, Finset.prod_map]
  apply Tensor.connected K (fun e : b.edges => e.val.1) (fun e => e.val.2)
  intro U hn hu
  by_contra! hh
  have stable (x y : B) (h : (x, y) ∈ b.edges) : x ∈ U → y ∈ U := hh ⟨(x, y), h⟩
  have eqv {x y : B} (h : Relation.EqvGen (fun x y => (x, y) ∈ b.edges) x y) :
      x ∈ U ↔ y ∈ U := by
    induction h with
    | rel x y h => exact ⟨stable x y h, stable y x (b.flip x y h)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨x, hx⟩ := hn
  exact hu (Finset.eq_univ_of_forall fun y => (eqv (b.connected x y)).mp hx)

theorem nonzero [Nonempty S] (ha : 0 ∉ A) (i : b.Goods A) : b.tensor A i ≠ 0 := by
  let _ : Nonempty B := ⟨b.src⟩
  suffices 1 ≤ b.tensor A i from fun he =>
    one_ne_zero (le_antisymm (he ▸ this) (Tensor.zero_le _))
  rcases i with (_ | ⟨z, j⟩) | e
  · exact Tensor.one_le_wire K _ _ (by decide)
  · have h : (A.equivFin.symm j).val ≠ 0 := ne_of_mem_of_not_mem (A.equivFin.symm j).property ha
    exact (Tensor.place_one z).symm.le.trans (Tensor.place_mono z (Tensor.one_le _ h))
  · exact Tensor.one_le_wire K _ _ (by decide)

theorem menu [Nonempty S] (ha : 0 ∉ A) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : Finset (Proposal (b.tensor A) b.edges.card), ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Set.Icc 0 (fun _ => M), NearPrices (b.tensor A) (b.demands A) ρ p ∨
        ∃ q ∈ m, q.demand ⊆ b.demands A ∧ q.demand.Nonempty ∧ q.Works δ p := by
  let _ : Nonempty B := ⟨b.src⟩
  apply menu_dichotomy (b.tensor A) (b.nonzero A ha) (b.demands A) _ _ _ hρ
  intro v hv
  obtain ⟨i, j, h, h'⟩ := positive_link _ b.connected v hv
  exact ⟨.inr ⟨(i, j), h⟩, h'⟩

end BallShape
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped Classical

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]

abbrev Shape (N : ℕ) := Σ n : Fin (N + 1), BallShape (Fin n.val)

namespace Shape
variable {N : ℕ} (b : Shape N) (A : Finset (Tensor K S))

abbrev Move := Proposal (b.2.tensor A) b.2.edges.card

def small (C : ℕ) (q : b.Move A) : Prop :=
  q.move.block ≤ C ∧ ∀ j, ∑ i, q.move.count j i ≤ C

end Shape

structure Atlas (N : ℕ) (A : Finset (Tensor K S)) (M ρ : ℝ) where
  menu : (b : Shape N) → Finset (b.Move A)
  margin : ℝ
  positive : 0 < margin
  capacity : ℕ
  small : ∀ b, ∀ q ∈ menu b, b.small A capacity q
  detect : ∀ b, ∀ p ∈ Set.Icc 0 (fun _ => M), NearPrices (b.2.tensor A) (b.2.demands A) ρ p ∨
    ∃ q ∈ menu b, q.demand ⊆ b.2.demands A ∧ q.demand.Nonempty ∧ q.Works margin p

theorem atlas [Nonempty S] (N : ℕ) (A : Finset (Tensor K S)) (hA : 0 ∉ A) (M : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) : Nonempty (Atlas N A M ρ) := by
  let _ : Fintype (Shape N) := Fintype.ofFinite _
  choose m d hd hm using fun b : Shape N => b.2.menu A hA M hρ
  choose c hc using fun b : Shape N => uniform_move_bound (m b)
  let s := insert 1 (Finset.univ.image d)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨⟨m, s.min' hs, ?_, ∑ b, c b, ?_, ?_⟩⟩
  · rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · rw [h]; exact zero_lt_one
    · obtain ⟨b, _, e⟩ := Finset.mem_image.mp h
      exact e ▸ hd b
  · intro b q hq
    have h := Finset.single_le_sum (fun i _ => Nat.zero_le (c i)) (Finset.mem_univ b)
    exact ⟨(hc b q hq).1.trans h, fun j => ((hc b q hq).2 j).trans h⟩
  · intro b p hp
    rcases hm b p hp with h | ⟨q, hq, h₁, h₂, h₃⟩
    · exact .inl h
    have h : d b ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))
    exact .inr ⟨q, hq, h₁, h₂, h₃.mono (s.min'_le _ h)⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Proposal

open Spectral Stock Finset

variable {K S B I E J : Type} [Field K] [Fintype S] [Fintype B] [DecidableEq S]
  [DecidableEq B] [Nonempty S] [Fintype I] [Fintype E] [Fintype J]
  [DecidableEq I] [DecidableEq E] [DecidableEq J] {T : J → Tensor K S} {H : ℝ}

theorem place_trade (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m l : ℕ)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i)
    (T' : J → Tensor K S) (n : S → B) (U : I ⊕ E → Tensor K B)
    (he : ∀ j, Tensor.place n (T' j) = U (g j))
    (cmp : bundle T' (Stock.copies q.demand (q.move.block * m)) ≤
      ∑ h ∈ histograms q.move.letter l, bundle T' (q.output u l h)) :
    ({ q.trade g u l with take := (q.trade g u m).take } : Intervention I E).Covers
      (U ∘ Sum.inl) (U ∘ Sum.inr) := by
  classical
  let F : Tensor K S →* Tensor K B :=
    { toFun := Tensor.place n
      map_one' := Tensor.place_one n
      map_mul' := Tensor.place_mul n }
  have hs (v : Finset (q.move.letter → ℕ)) (z : (q.move.letter → ℕ) → Tensor K S) :
      F (∑ i ∈ v, z i) ≤ ∑ i ∈ v, F (z i) := by
    induction v using Finset.induction_on with
    | empty => rw [sum_empty, sum_empty]; exact (Tensor.place_zero n).le
    | insert i v hi ih =>
      rw [sum_insert hi, sum_insert hi, add_comm (z i), add_comm (F (z i))]
      exact (Tensor.place_add_le n _ _).trans (Tensor.add_le_add_right _ _ _ ih)
  have hb (z : J → ℕ) :
      F (bundle T' z) = bundle (U ∘ Sum.inl) (collect g z ∘ Sum.inl) *
        bundle (U ∘ Sum.inr) (collect g z ∘ Sum.inr) := by
    rw [← bundle_split, bundle_collect, bundle, map_prod]
    apply prod_congr rfl
    intro j _
    rw [map_pow]
    exact congrArg (· ^ z j) (he j)
  have ht : bundle (U ∘ Sum.inl) (q.trade g u m).take =
      F (bundle T' (Stock.copies q.demand (q.move.block * m))) := by
    rw [hb, show bundle (U ∘ Sum.inr) (collect g (Stock.copies q.demand (q.move.block * m)) ∘ Sum.inr)
      = 1 by simp [bundle, q.take_core g m hd], mul_one]
    rfl
  unfold Intervention.Covers
  rw [ht]
  refine ((Tensor.place_mono n cmp).trans (hs _ _)).trans_eq ?_
  rw [← sum_coe_sort]
  exact sum_congr rfl fun h _ => hb _

theorem trade_covers (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m : ℕ)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i) (hu : (2 : Tensor K S) ≤ ∏ j ∈ u, T j)
    (n : S → B) (U : I ⊕ E → Tensor K B) (he : ∀ j, Tensor.place n (T j) = U (g j)) :
    (q.trade g u m).Covers (U ∘ Sum.inl) (U ∘ Sum.inr) := by
  exact q.place_trade g u m m hd T n U he (q.batch u hu m)

end OAI.LinearAlgebra.MatrixExponent.Routing.Proposal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.BallShape

open Spectral
open scoped Classical

variable {K S I B : Type} [Field K] [Fintype S] [DecidableEq S] [DecidableEq I]
  [Fintype B] [DecidableEq B] {V : Finset I}

def chart (e : V ≃ B) (a b : V) (c : I → I → Prop)
    (h : ∀ x y : V, Relation.EqvGen (fun u v : V => c u.val v.val) x y) : BallShape B where
  src := e a
  dst := e b
  edges := Finset.univ.filter fun xy =>
    c (e.symm xy.1) (e.symm xy.2) ∨ c (e.symm xy.2) (e.symm xy.1)
  flip := by simp [or_comm]
  connected x y := by
    have hp (u v : V) (huv : Relation.EqvGen (fun z w : V => c z.val w.val) u v) :
        Relation.EqvGen (fun z w => c (e.symm z) (e.symm w) ∨ c (e.symm w) (e.symm z))
          (e u) (e v) := by
      induction huv with
      | rel u v h => exact .rel _ _ (by simp [h])
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    simpa using hp _ _ (h (e.symm x) (e.symm y))

variable (A : Finset (Tensor K S)) (b : BallShape B) (e : V ≃ B)

def localRates (v : ℝ) (x : (S → I) → Tensor K S → ℝ) : b.Goods A → ℝ :=
  b.rates A v (fun z => x (Subtype.val ∘ e.symm ∘ z))

omit [DecidableEq S] [DecidableEq I] [Fintype B] [DecidableEq B] in
theorem localRates_mem {v M : ℝ} (hM : 1 ≤ M) (hv : v ∈ Set.Icc 0 M)
    (x : (S → I) → Tensor K S → ℝ) (hx : ∀ z a, a ∈ A → x z a ∈ Set.Icc 0 M) :
    localRates A b e v x ∈ Set.Icc 0 (fun _ => M) := by
  have h (i : b.Goods A) : localRates A b e v x i ∈ Set.Icc 0 M := by
    rcases i with (_ | ⟨z, j⟩) | k
    · exact hv
    · exact hx _ _ (A.equivFin.symm j).property
    · exact ⟨zero_le_one, hM⟩
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem near_passes (c : I → I → Prop)
    (hc : ∀ i j : V, c i.val j.val → (e i, e j) ∈ b.edges)
    (v : ℝ) (x : (S → I) → Tensor K S → ℝ) (ρ : ℝ)
    (hp : NearPrices (b.tensor A) (b.demands A) ρ (localRates A b e v x)) :
    ∃ P, (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K V D) ∧
      Passes A V c (e.symm b.src) (e.symm b.dst) v x ρ P := by
  obtain ⟨P, hP, hs, hd⟩ := hp
  have price : P ∘ Tensor.place e = 0 ∨ ∃ D, P ∘ Tensor.place e ∈ Tensor.ordinary K V D := by
    rcases hP with rfl | ⟨D, d, h, f, hf, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨D, d, h, f.comp (Tensor.group _ e.surjective),
        hf.comp (Tensor.group_mono _ e.surjective), rfl⟩
  have hd' (i : Requests B A) := hd (.inl i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  refine ⟨P ∘ Tensor.place e, price, ?_, ?_, ?_⟩
  · intro i j hi hj
    rw [Subtype.ext hi, Subtype.ext hj]
    simp only [Function.comp_apply, Tensor.place_wire, Equiv.apply_symm_apply]
    exact (hd' none).le
  · intro i j h
    rw [Function.comp_apply, Tensor.place_wire]
    exact (hs (.inr ⟨(e i, e j), hc i j h⟩)).le
  · intro z u hu
    rw [Function.comp_apply, ← Tensor.place_comp]
    have h := hd' (some (e ∘ z, A.equivFin ⟨u, hu⟩))
    have he : e.symm ∘ (e ∘ z) = z := funext fun s => e.symm_apply_apply _
    simpa only [localRates, rates, tensor, Equiv.symm_apply_apply, he] using h.le

end OAI.LinearAlgebra.MatrixExponent.Routing.BallShape
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical

structure Market (I : Type) (N : ℕ) where
  size : I → Fin (N + 1)
  shape : (i : I) → BallShape (Fin (size i).val)
  name : (i : I) → Fin (size i).val ↪ I
  origin : ∀ i, name i (shape i).src = i
  overlap : ∀ x, ∃ U : Finset I, U.card ≤ N ∧ ∀ i t, name i t = x → i ∈ U

namespace Market

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] {N : ℕ}

variable (b : Market I N) (A : Finset (Tensor K S))

abbrev Site (i : I) := Fin (b.size i).val

def tuple (w : Σ i, S → b.Site i) : S → I := b.name w.1 ∘ w.2

abbrev Request := I ⊕ (Set.range (b.tuple (S := S)) × Fin A.card)
abbrev Edge := Σ i, (b.shape i).edges
abbrev Good := b.Request A ⊕ b.Edge

def request (i : I) : BallShape.Requests (b.Site i) A → b.Request A
  | none => .inl i
  | some (z, j) => .inr (⟨b.name i ∘ z, ⟨⟨i, z⟩, rfl⟩⟩, j)

def assign (i : I) : (b.shape i).Goods A → b.Good A :=
  Sum.map (b.request A i) (fun e => ⟨i, e⟩)

def tensor : b.Good A → Tensor K I
  | .inl (.inl i) => Tensor.wire K i (b.name i (b.shape i).dst) 2
  | .inl (.inr (z, j)) => Tensor.place z.val (A.equivFin.symm j).val
  | .inr ⟨i, e⟩ => Tensor.wire K (b.name i e.val.1) (b.name i e.val.2) 2

theorem place_tensor (i : I) (a : (b.shape i).Goods A) :
    Tensor.place (b.name i) ((b.shape i).tensor A a) = b.tensor A (b.assign A i a) := by
  rcases a with (_ | ⟨z, j⟩) | e
  · simp only [BallShape.tensor, Tensor.place_wire, b.origin]
    rfl
  · exact (Tensor.place_comp _ _ _).symm
  · exact Tensor.place_wire _ _ _ _

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem assign_injective (i : I) : Function.Injective (b.assign A i) := by
  unfold assign
  apply Sum.map_injective.mpr
  constructor
  · rintro (_ | ⟨z, j⟩) (_ | ⟨w, k⟩) h
    · rfl
    · contradiction
    · contradiction
    · have e := Sum.inr.inj h
      have he : b.name i ∘ z = b.name i ∘ w := congrArg (fun p => p.1.val) e
      have hj : j = k := congrArg Prod.snd e
      have hw : z = w := funext fun s => (b.name i).injective (congrFun he s)
      rw [hj, hw]
  · exact fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

def rates (p : b.Request A → ℝ) : b.Good A → ℝ := Sum.elim p fun _ => 1

def quote (p : b.Request A → ℝ) (z : S → I) (a : Tensor K S) : ℝ :=
  if h : z ∈ Set.range b.tuple ∧ a ∈ A then p (.inr (⟨z, h.1⟩, A.equivFin ⟨a, h.2⟩)) else 0

theorem rates_assign (p : b.Request A → ℝ) (i : I) :
    b.rates A p ∘ b.assign A i =
      (b.shape i).rates A (p (.inl i)) (fun z => b.quote A p (b.name i ∘ z)) := by
  funext a
  rcases a with (_ | ⟨z, j⟩) | e
  · rfl
  · have h : b.name i ∘ z ∈ Set.range b.tuple ∧ (A.equivFin.symm j).val ∈ A :=
      ⟨⟨⟨i, z⟩, rfl⟩, (A.equivFin.symm j).property⟩
    change _ = b.quote A p (b.name i ∘ z) (A.equivFin.symm j).val
    simp only [quote, dite_eq_left h, Subtype.eta, Equiv.apply_symm_apply]
    rfl
  · rfl

def home [Nonempty S] : b.Request A → I
  | .inl i => i
  | .inr (z, _) => z.val (Classical.arbitrary S)

def support (i : I) := Finset.univ.map (b.name i)

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem home_mem [Nonempty S] (i : I) (j : (b.shape i).Goods A) (x : b.Request A)
    (h : b.assign A i j = .inl x) : b.home A x ∈ b.support i := by
  rcases j with (_ | ⟨z, k⟩) | e
  · rw [← Sum.inl.inj h]
    exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, b.origin i⟩
  · rw [← Sum.inl.inj h]
    exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · contradiction

omit [Fintype I] [DecidableEq I] in
theorem card_support (i : I) : (b.support i).card ≤ N := by
  simp only [support, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact Nat.lt_succ_iff.mp (b.size i).isLt

theorem count_support (x : I) : (Finset.univ.filter fun i => x ∈ b.support i).card ≤ N := by
  obtain ⟨U, hU, hu⟩ := b.overlap x
  refine (Finset.card_le_card ?_).trans hU
  intro i hi
  obtain ⟨t, _, ht⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hi).2
  exact hu i t ht

theorem card_request :
    Fintype.card (b.Request A) ≤ Fintype.card I * (1 + N ^ Fintype.card S * A.card) := by
  have ht : Fintype.card (Set.range (b.tuple (S := S))) ≤ Fintype.card I * N ^ Fintype.card S := by
    refine (Fintype.card_le_of_surjective (Set.rangeFactorization b.tuple) ?_).trans ?_
    · rintro ⟨_, j, rfl⟩
      exact ⟨j, rfl⟩
    · simp only [Fintype.card_sigma, Fintype.card_fun, Site, Fintype.card_fin]
      calc
        _ ≤ ∑ _ : I, N ^ Fintype.card S := Finset.sum_le_sum fun i _ =>
          Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (b.size i).isLt) _
        _ = _ := by simp
  simp only [Request, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    mul_add, mul_one, ← mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market
open Spectral
open scoped Classical

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] {N : ℕ} {M ρ : ℝ}
  (b : Market I N) (A : Finset (Tensor K S))

abbrev code (i : I) : Shape N := ⟨b.size i, b.shape i⟩

def Fails (p : b.Request A → ℝ) (ρ : ℝ) (i : I) : Prop :=
  ¬ NearPrices ((b.shape i).tensor A) ((b.shape i).demands A) ρ (b.rates A p ∘ b.assign A i)

def batch (i : I) (q : (b.code i).Move A) (m : ℕ) : Intervention (b.Request A) b.Edge :=
  q.trade (b.assign A i) ((b.shape i).links A) m

variable {A}

theorem choose_batch (a : Atlas N A M ρ) (hM : 1 ≤ M)
    (p : b.Request A → ℝ) (hp : ∀ j, p j ∈ Set.Icc 0 M)
    (i : I) (hi : b.Fails A p ρ i) :
    ∃ q ∈ a.menu (b.code i), ∀ m,
      (b.batch A i q m).Covers (b.tensor A ∘ Sum.inl) (b.tensor A ∘ Sum.inr) ∧
      (b.batch A i q m).Efficient p a.margin a.capacity m := by
  let _ : Nonempty (b.Site i) := ⟨(b.shape i).src⟩
  let E := b.shape i
  let g := b.assign A i
  have h (j : E.Goods A) : b.rates A p (g j) ∈ Set.Icc 0 M := by
    cases g j with
    | inl x => exact hp x
    | inr x => exact ⟨zero_le_one, hM⟩
  obtain ⟨q, hq, hd, _, hw⟩ := (a.detect (b.code i) (b.rates A p ∘ g)
    ⟨fun j => (h j).1, fun j => (h j).2⟩).resolve_left hi
  have h₁ : ∀ j ∈ q.demand, ∃ l, g j = .inl l := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (hd hj)
    exact ⟨_, rfl⟩
  have h₂ : ∀ j ∈ E.links A, ∃ l, g j = .inr l := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨_, rfl⟩
  have h₃ : ((E.links A).card : ℝ) ≤ E.edges.card := by simp [BallShape.links]
  obtain ⟨hb, ho⟩ := a.small _ q hq
  refine ⟨q, hq, fun m => ⟨?_, ?_⟩⟩
  · exact q.trade_covers g (E.links A) m h₁ (E.broadcast A) (b.name i) (b.tensor A)
      (b.place_tensor A i)
  · exact q.trade_efficient g (E.links A) m (b.assign_injective A i)
      h₁ h₂ h₃ a.positive.le hw hb ho

theorem batch_overlap [Nonempty S] (J : Finset I)
    (q : (i : J) → (b.code i).Move A) (m : ℕ) (x : b.Request A) :
    ∃ U : Finset J, U.card ≤ N ∧ ∀ j, (b.batch A j.val (q j) m).affects x → j ∈ U := by
  let U := Finset.univ.filter fun j : J => b.home A x ∈ b.support j
  have h : U.map (Function.Embedding.subtype _) ⊆
      Finset.univ.filter (fun j => b.home A x ∈ b.support j) := by
    rintro _ hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  refine ⟨U, ?_, fun j he => ?_⟩
  · simpa only [Finset.card_map] using (Finset.card_le_card h).trans (b.count_support _)
  · obtain ⟨k, hk⟩ := (q j).trade_support _ _ _ he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.home_mem A j k x hk⟩

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical Pointwise

variable {G : Type} [Group G] (H : Finset G) (r : ℕ)

abbrev Board := Σ s : Shape (H ^ r).card, Fin s.1.val → ↥(H ^ r)

namespace Board
variable {H r}

abbrev Site (b : Board H r) := Fin b.1.1.val

def word (b : Board H r) (i : b.Site) : G := (b.2 i).val⁻¹

def Valid (g : G) (x : Root G) (b : Board H r) : Prop :=
  (∀ i j, x.see (b.word i) (b.word j) = true → i = j) ∧
  (∀ t : ↥(H ^ r), ∃ i, x.see (b.word i) t.val⁻¹ = true) ∧
  x.see (b.word b.1.2.src) 1 = true ∧ x.see (b.word b.1.2.dst) g⁻¹ = true ∧
  ∀ i j, (i, j) ∈ b.1.2.edges ↔ ∃ t : H,
    x.see (t.val⁻¹ * b.word i) (b.word j) = true ∨
    x.see (t.val⁻¹ * b.word j) (b.word i) = true

def name (x : Root G) (b : Board H r) (i : b.Site) : ball H r x.center :=
  ⟨x.label (b.word i), mem_ball _ (b.2 i).property⟩

theorem valid_iff (g : G) (x : Root G) (b : Board H r) :
    Valid g x b ↔ Function.Bijective (name x b) ∧
      (name x b b.1.2.src).val = x.center ∧ (name x b b.1.2.dst).val = g⁻¹ • x.center ∧
      ∀ i j, (i, j) ∈ b.1.2.edges ↔ link H (name x b i).val (name x b j).val ∨
        link H (name x b j).val (name x b i).val := by
  simp only [Valid, Root.see, decide_eq_true_eq]
  simp only [Root.label, one_smul, mul_smul]
  have hi : (∀ i j, b.word i • x.center = b.word j • x.center → i = j) ↔
      Function.Injective (name x b) :=
    ⟨fun h _ _ he => h _ _ (congrArg Subtype.val he), fun h _ _ he => h (Subtype.ext he)⟩
  have hs : (∀ t : ↥(H ^ r), ∃ i, b.word i • x.center = t.val⁻¹ • x.center) ↔
      Function.Surjective (name x b) := by
    constructor
    · rintro h ⟨y, hy⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i, hi⟩ := h ⟨t, ht⟩
      exact ⟨i, Subtype.ext hi⟩
    · intro h t
      obtain ⟨i, hi⟩ := h ⟨_, mem_ball _ t.property⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  rw [hi, hs, ← and_assoc]
  simp only [Function.Bijective, name, Root.label, link, exists_or, Subtype.exists, exists_prop]

variable (H) (hH : 1 ∈ H) (r) (g : G) (hg : g ∈ H ^ r)

include hH hg in
theorem exists_valid (x : Root G) : ∃ b : Board H r, Valid g x b := by
  let V := ball H r x.center
  let e := V.equivFin
  let s := BallShape.chart e ⟨x.center, center_mem_ball hH r x.center⟩
    ⟨g⁻¹ • x.center, mem_ball _ hg⟩ (link H) (ball_connected hH r _)
  have hs (i : Fin V.card) : ∃ a : ↥(H ^ r), a.val⁻¹ • x.center = (e.symm i).val := by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (e.symm i).property
    exact ⟨⟨a, ha⟩, he⟩
  choose w hw using hs
  let b : Board H r := ⟨⟨⟨V.card, Nat.lt_succ_of_le Finset.card_image_le⟩, s⟩, w⟩
  have he : name x b = e.symm := funext fun i => Subtype.ext (hw i)
  refine ⟨b, (valid_iff _ _ _).mpr ?_⟩
  rw [he]
  exact ⟨e.symm.bijective, congrArg Subtype.val (e.symm_apply_apply _),
    congrArg Subtype.val (e.symm_apply_apply _), fun _ _ => by simp [b, s, BallShape.chart]⟩

def choose (x : Root G) : Board H r := Classical.choose (exists_valid H r hH g hg x)

theorem valid_choose (x : Root G) : Valid g x (choose H r hH g hg x) :=
  Classical.choose_spec (exists_valid H r hH g hg x)

theorem local_choose : Root.Local (choose H r hH g hg) := by
  let V := (H ^ r)⁻¹
  let W := insert 1 (insert g⁻¹ (V ∪ H⁻¹ * V))
  have hV (t : ↥(H ^ r)) : t.val⁻¹ ∈ V := by simp [V]
  have hv (t : ↥(H ^ r)) : t.val⁻¹ ∈ W := by simp [W, hV t]
  have hw (t : H) (u : ↥(H ^ r)) : t.val⁻¹ * u.val⁻¹ ∈ W := by
    have h : t.val⁻¹ * u.val⁻¹ ∈ H⁻¹ * V := Finset.mul_mem_mul (by simp) (hV u)
    simp [W, h]
  refine ⟨W, fun x y he => ?_⟩
  have same : Valid (H := H) (r := r) g x = Valid g y := by
    funext b
    have h (i : b.Site) (u : ↥(H ^ r)) : x.see (b.word i) u.val⁻¹ = y.see (b.word i) u.val⁻¹ :=
      he _ (hv (b.2 i)) _ (hv u)
    have h' (i j : b.Site) : x.see (b.word i) (b.word j) = y.see (b.word i) (b.word j) :=
      h i (b.2 j)
    have hm (i j : b.Site) (t : H) :
        x.see (t.val⁻¹ * b.word i) (b.word j) = y.see (t.val⁻¹ * b.word i) (b.word j) :=
      he _ (hw t (b.2 i)) _ (hv (b.2 j))
    have h₀ := he (b.word b.1.2.src) (hv _) 1 (by simp [W])
    have h₁ := he (b.word b.1.2.dst) (hv _) g⁻¹ (by simp [W])
    simp only [Valid, h, h', hm, h₀, h₁]
  unfold choose
  congr

end Board
end OAI.LinearAlgebra.MatrixExponent.Routing
end
end
