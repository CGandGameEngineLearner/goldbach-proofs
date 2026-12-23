import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book039
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book047
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.PackCode

open Install Control
abbrev Index (w : ℕ) := Fin (2 ^ w)

def scatter (w : ℕ) (x : Index w ⊕ Index w → Bool) (i : Index w) : Bool :=
  x (.inr (Fin.ofNat (2 ^ w) (histogram (x ∘ Sum.inl) true (some i))))

private def low (w : ℕ) (i : Index (w + 1)) : Index w := Fin.ofNat (2 ^ w) i.val

private def high (w : ℕ) (i : Index w) : Index (w + 1) :=
  i.castLE (by rw [pow_succ]; omega)

@[simp] private theorem low_high (w : ℕ) (i : Index w) : low w (high w i) = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem decode_bits (w u : ℕ) (hu : u < 2 ^ w) :
    decode w (bits (word w) (Lookup.bits w u)) = ⟨u, hu⟩ :=
  (decode w).apply_symm_apply ⟨u, hu⟩

theorem scatter_net (F : Type) [Field F] (w : ℕ) :
    BNet F (scatter w) (200000 * 2 ^ w * (w + 1) ^ 3) := by
  let A := Option (Index w) × slots (word (w + 1))
  have counts := (prefix_bnet F w).parallel (BNet.id F (Index w))
  let addr : Index (w + 1) ⊕ Index (w + 1) × slots (word (w + 1)) → A ⊕ Index w
    | .inl i => .inr (low w i)
    | .inr (i, j) => .inl (some (low w i), j)
  have h := (counts.comp ((read_net F (w + 1)).pull addr)).comp
    ((BNet.id F (Index w)).pull (high w))
  convert h.mono (n := 200000 * 2 ^ w * (w + 1) ^ 3) (by
    simp only [A, Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option, card_slots, wd_word, Fintype.card_unit, slots]
    have hp : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
    have := Nat.le_mul_of_pos_right w hp
    ring_nf
    omega) using 1
  funext x i
  have hu : histogram (x ∘ Sum.inl) true (some i) < 2 ^ (w + 1) := by
    have := histogram_le (x ∘ Sum.inl) true (some i)
    have := Nat.one_le_pow w 2 (by decide)
    rw [pow_succ]
    omega
  change scatter w x i = x (.inr (low w (decode (w + 1)
    (bits (word (w + 1)) (Lookup.bits (w + 1) (histogram (x ∘ Sum.inl) true (some (low w (high w i)))))))))
  rw [low_high, decode_bits _ _ hu]
  rfl

def Matches (w : ℕ) (v marks data : Index w → Bool) : Prop :=
  ∀ i, marks i = true → v i = scatter w (Sum.elim marks data) i

open Classical in
theorem matches_net (F : Type) [Field F] (w : ℕ) :
    Weight F (fun x : Index w ⊕ Index w ⊕ Index w → Bool =>
      if Matches w (x ∘ Sum.inl) (fun j => x (.inr (.inl j))) (fun j => x (.inr (.inr j)))
      then 1 else 0) (210000 * 2 ^ w * (w + 1) ^ 3) := by
  let I := Index w ⊕ Index w ⊕ Index w
  have gather := (BNet.id F I).pair ((scatter_net F w).pull (Sum.inr : Index w ⊕ Index w → I))
  let row (x : Fin 3 → Bool) : F := if x 0 = true → x 1 = x 2 then 1 else 0
  let addr (p : Index w × Fin 3) : I ⊕ Index w :=
    if p.2 = 0 then .inl (.inr (.inl p.1)) else if p.2 = 1 then .inl (.inl p.1) else .inr p.1
  have h := gather.weight (((Weight.dense F (Fin 3) row).prod w).pull addr)
  convert h.mono (n := 210000 * 2 ^ w * (w + 1) ^ 3) (by
    simp only [I, Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring_nf
    omega) using 1
  funext x
  have he : Sum.elim (fun j => x (.inr (.inl j))) (fun j => x (.inr (.inr j))) =
      x ∘ Sum.inr := by funext j; cases j <;> rfl
  simp only [Matches, he]
  change _ = ∏ i, if x (.inr (.inl i)) = true → x (.inl i) = scatter w (x ∘ Sum.inr) i
    then 1 else 0
  simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const, Finset.prod_const_one, Function.comp_apply]

end OAI.LinearAlgebra.MatrixExponent.Processor.PackCode
end

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.PackCode

open Finset Diagonal.Expansion
variable {w l : ℕ} {marks values data : Index w → Bool}

theorem rank_image {f : Fin l → Index w} (hf : StrictMono f)
    (hm : ∀ i, marks i = true ↔ ∃ j, f j = i) (j : Fin l) :
    Control.histogram marks true (some (f j)) = j.val := by
  rw [Control.histogram_some]
  have h : (univ.filter fun i => marks i = true ∧ i < f j) = (Iio j).image f := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_Iio, hm]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      exact ⟨k, hf.lt_iff_lt.mp hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, hf hk⟩
  rw [h, card_image_of_injective _ hf.injective, Fin.card_Iio]

theorem matches_image {f : Fin l → Index w} (hf : StrictMono f)
    (hm : ∀ i, marks i = true ↔ ∃ j, f j = i) (hl : l ≤ 2 ^ w) :
    Matches w values marks data ↔ ∀ j, values (f j) = data (Fin.castLE hl j) := by
  have h (j : Fin l) : scatter w (Sum.elim marks data) (f j) = data (Fin.castLE hl j) := by
    change data (Fin.ofNat _ (Control.histogram marks true (some (f j)))) = _
    rw [rank_image hf hm]
    exact congrArg data (Fin.ext (Nat.mod_eq_of_lt (j.isLt.trans_le hl)))
  constructor
  · exact fun hs j => (hs _ ((hm _).mpr ⟨j, rfl⟩)).trans (h j)
  · intro hs i hi
    obtain ⟨j, rfl⟩ := (hm i).mp hi
    exact (hs j).trans (h j).symm

theorem matches_pack {P : Type} [LinearOrder P] [Fintype P] (f : P → ℕ)
    (x : (p : P) → Fin (f p) → Bool) (hl : ∑ p, f p = l) (hw : l ≤ 2 ^ w)
    (addr : Lex (Σ p, Fin (f p)) → Index w) (ha : StrictMono addr)
    (hm : ∀ i, marks i = true ↔ ∃ z, addr z = i)
    (hx : ∀ z, values (addr z) = x z.1 z.2) :
    Matches w values marks data ↔ pack f hl.le x = data ∘ Fin.castLE hw := by
  subst l
  let e := packOrder f
  have h : ∀ i, marks i = true ↔ ∃ j, (addr ∘ e) j = i := by
    intro i
    rw [hm]
    exact ⟨fun ⟨z, hz⟩ => ⟨e.symm z, by simpa using hz⟩, fun ⟨j, hj⟩ => ⟨e j, hj⟩⟩
  rw [matches_image (ha.comp e.strictMono) h hw, funext_iff]
  apply forall_congr'
  intro j
  have he := pack_at f le_rfl x (e j)
  change pack f le_rfl x (e.symm (e j)) = _ at he
  rw [e.symm_apply_apply] at he
  simp only [Function.comp_apply, hx, he]

variable {P : Type} [LinearOrder P] [Fintype P] {s : ℕ}

noncomputable def grid (cap : P → ℕ) (hc : s + ∑ p, cap p ≤ 2 ^ w) (p : P) (j : Fin (cap p)) :
    Index w :=
  Fin.castLE hc (Fin.natAdd s ((packOrder cap).symm ⟨p, j⟩))

private theorem grid_mono {f cap : P → ℕ} (hf : ∀ p, f p ≤ cap p)
    (hc : s + ∑ p, cap p ≤ 2 ^ w) :
    StrictMono (fun z : Lex (Σ p, Fin (f p)) => grid cap hc z.1 (Fin.castLE (hf _) z.2)) := by
  intro x y h
  change s + _ < s + _
  apply Nat.add_lt_add_left
  apply (packOrder cap).symm.strictMono
  rcases Sigma.Lex.lt_def.mp h with h | ⟨he, h⟩
  · exact Sigma.Lex.lt_def.mpr (.inl h)
  · obtain ⟨p, i⟩ := x
    obtain ⟨q, j⟩ := y
    change p = q at he
    subst q
    exact Sigma.Lex.lt_def.mpr (.inr ⟨rfl, h⟩)

private theorem mono_append {m : ℕ} (hs : s ≤ 2 ^ w)
    (g : Fin m → Index w) (hg : StrictMono g) (hstart : ∀ i, s ≤ (g i).val) :
    StrictMono (Fin.append (Fin.castLE hs) g) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [Fin.append_left, Fin.append_right]
  · exact h
  · exact (Fin.isLt (n := s) _).trans_le (hstart _)
  · simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at h
    omega
  · apply hg
    simpa only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left] using h

theorem matches_grid {f cap : P → ℕ} (hf : ∀ p, f p ≤ cap p)
    (hl : ∑ p, f p = l) (hc : s + ∑ p, cap p ≤ 2 ^ w) (hw : s + l ≤ 2 ^ w)
    (head : Fin s → Bool) (x : (p : P) → Fin (f p) → Bool)
    (hm : ∀ i, marks i = true ↔ i.val < s ∨
      ∃ (p : P) (j : Fin (cap p)), j.val < f p ∧ grid cap hc p j = i)
    (hhead : ∀ (i : Fin s), values (Fin.castLE (by omega) i) = head i)
    (htail : ∀ (p : P) (j : Fin (f p)), values (grid cap hc p (j.castLE (hf p))) = x p j) :
    Matches w values marks data ↔ Fin.append head (pack f hl.le x) = data ∘ Fin.castLE hw := by
  subst l
  have hs : s ≤ 2 ^ w := by omega
  let addr (z : Lex (Σ p, Fin (f p))) := grid cap hc z.1 (Fin.castLE (hf _) z.2)
  let e := packOrder f
  let loc := Fin.append (Fin.castLE hs) (addr ∘ e)
  have hmono : StrictMono loc := mono_append hs _ ((grid_mono hf hc).comp e.strictMono)
    (fun i => Nat.le_add_right _ _)
  have hmark (i) : marks i = true ↔ ∃ j, loc j = i := by
    rw [hm]
    constructor
    · rintro (hi | ⟨p, j, hj, rfl⟩)
      · exact ⟨Fin.castAdd _ ⟨i, hi⟩, by dsimp only [loc]; rw [Fin.append_left]; rfl⟩
      · refine ⟨Fin.natAdd s (e.symm (toLex ⟨p, ⟨j, hj⟩⟩)), ?_⟩
        dsimp only [loc]; rw [Fin.append_right, Function.comp_apply, e.apply_symm_apply]
        rfl
    · rintro ⟨j, rfl⟩
      induction j using Fin.addCases with
      | left i => dsimp only [loc]; rw [Fin.append_left]; exact .inl i.isLt
      | right i =>
        dsimp only [loc]; rw [Fin.append_right]
        exact .inr ⟨(e i).1, Fin.castLE (hf _) (e i).2, (e i).2.isLt, rfl⟩
  rw [matches_image hmono hmark hw, funext_iff]
  apply forall_congr'
  intro i
  induction i using Fin.addCases with
  | left j => simp only [loc, Fin.append_left, Function.comp_apply, hhead]
  | right j =>
    have he := pack_at f le_rfl x (e j)
    change pack f le_rfl x (e.symm (e j)) = _ at he
    rw [e.symm_apply_apply] at he
    simp only [loc, Fin.append_right, Function.comp_apply, he, addr, htail]

end OAI.LinearAlgebra.MatrixExponent.Processor.PackCode

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Processor.PackCode
local instance proofInstance070_1 : ProjectionType (@memberOrder) := @memberOrder

variable {F : Type} [Field F] {n r d h N w : ℕ} (A : Expansion F n h)
  {hn : 2 ≤ n} {R : A.Report r d} {c : Class r} {marks values data : Index w → Bool}

abbrev crossLen (z : A.Alphabet hn N R c) (p : A.Members hn R c) :=
  A.width (z.1.val p) R.1 (A.shared N R c)

theorem matches_alphabet (z : A.Alphabet hn N R c) (hsh : A.shared N R c = true)
    (cap : A.Members hn R c → ℕ) (hf : ∀ p, A.crossLen z p ≤ cap p)
    (hc : A.selectorWidth hn R c + ∑ p, cap p ≤ 2 ^ w) (hw : A.classWidth R c ≤ 2 ^ w)
    (hm : ∀ i, marks i = true ↔ i.val < A.selectorWidth hn R c ∨
      ∃ (p : A.Members hn R c) (j : Fin (cap p)),
        j.val < A.crossLen z p ∧ grid cap hc p j = i)
    (hhead : ∀ i : Fin (A.selectorWidth hn R c),
      values (Fin.castLE (by omega) i) = A.selectorPrefix z.1 i)
    (htail : ∀ (p : A.Members hn R c) (j : Fin (A.crossLen z p)),
      values (grid cap hc p (j.castLE (hf p))) = z.2 p j) :
    Matches w values marks data ↔ A.alphabetCode hn N R c z = data ∘ Fin.castLE hw := by
  have hlen : A.classWidth R c = A.selectorWidth hn R c + ∑ p, A.crossLen z p := by
    simpa only [crossLen, width, hsh, ite_true] using A.classWidth_split z.1
  have hl : ∑ p, A.crossLen z p = A.classWidth R c - A.selectorWidth hn R c := by omega
  have hw' : A.selectorWidth hn R c + (A.classWidth R c - A.selectorWidth hn R c) ≤ 2 ^ w := by omega
  rw [matches_grid hf hl hc hw' (A.selectorPrefix z.1) z.2 hm hhead htail]
  constructor
  · intro h
    funext j
    exact congrFun h (A.codeSplit z.1 j)
  · intro h
    funext j
    exact congrFun h ((A.codeSplit z.1).symm j)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Diagonal Finset Classical
variable {F : Type} [Field F] {n h p w t : ℕ} (A : Expansion F n h)

inductive Mode where
  | joint
  | both
  | side (b : Bool)
  deriving Fintype, DecidableEq

def Mode.cut : Mode → Bool
  | .joint => false
  | _ => true

def Mode.share : Mode → Bool
  | .side _ => true
  | _ => false

abbrev prefixSize := Nat.clog 2 (Fintype.card A.I)
def reserve := ∑ s, ∑ i, A.cross s i

theorem width_le (s : A.I) (i : Fin n) (b : Bool) : A.width s i b ≤ reserve A := by
  cases b
  · exact Nat.zero_le _
  · exact (single_le_sum (f := A.cross s) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (single_le_sum (f := fun z => ∑ j, A.cross z j) (fun _ _ => Nat.zero_le _) (mem_univ s))

abbrev Code := Fin (prefixSize A) ⊕ Fin (reserve A)
abbrev Row := (Bool × Spectral.Cube n × Fin h) ⊕ Code A
abbrev Inputs (p w t : ℕ) := (Fin p × Row A) ⊕ (A.I × Fin w) ⊕ PackCode.Index t

private theorem inhabited : Nonempty A.I := by
  by_contra hempty
  have : IsEmpty A.I := not_nonempty_iff.mp hempty
  have := A.full (fun _ => false) (fun _ => false)
  simp at this

def selector (z : Code A → Bool) : A.I :=
  letI := inhabited A
  Function.invFun A.selectorCode (z ∘ Sum.inl)

def used (i : Fin n) (b : Bool) (z : Code A → Bool) := A.width (selector A z) i b

def crossing (i : Fin n) (b : Bool) (z : Code A → Bool) (j : Fin (used A i b z)) :=
  z (.inr (j.castLE (width_le A _ _ _)))

def encode (i : Fin n) (b : Bool) (s : A.I) (v : Fin (A.width s i b) → Bool) : Code A → Bool :=
  Sum.elim (A.selectorCode s) (fun j => if hj : j.val < A.width s i b then v ⟨j, hj⟩ else false)

@[simp] theorem selector_encode (i : Fin n) (b : Bool) (s : A.I) (v : Fin (A.width s i b) → Bool) :
    selector A (encode A i b s v) = s := by
  have := inhabited A
  exact Function.leftInverse_invFun A.selectorCode.injective s

def ok (i : Fin n) (b : Bool) (z : Code A → Bool) : Prop :=
  encode A i b (selector A z) (crossing A i b z) = z

private theorem apply_encode {X : Type} (i : Fin n) (b : Bool)
    (s : A.I) (v : Fin (A.width s i b) → Bool)
    (g : (t : A.I) → (Fin (A.width t i b) → Bool) → X) :
    g (selector A (encode A i b s v)) (crossing A i b (encode A i b s v)) = g s v := by
  let k (t : A.I) (j : Fin (A.width t i b)) := encode A i b s v (.inr (j.castLE (width_le A t i b)))
  change g _ (k _) = _
  rw [selector_encode]
  apply congrArg (g s)
  funext j
  simp [k, encode, j.isLt]

@[simp] theorem ok_encode (i : Fin n) (b : Bool) (s : A.I) (v : Fin (A.width s i b) → Bool) :
    ok A i b (encode A i b s v) :=
  apply_encode A i b s v (encode A i b)

def modeValue (mode : Mode) (s : A.I) (i : Fin n) (x y : Block n h) :
    (cut : Bool) → (Fin (A.width s i cut) → Bool) → F
  | false, _ => A.weight s x y
  | true, z => match mode with
    | .side b => A.side s i b x y z
    | _ => A.value s i x y true z

def entry (i : Fin n) (mode : Mode) (u : Row A → Bool) : F :=
  let z := u ∘ Sum.inr
  if ok A i mode.cut z then
    modeValue A mode (selector A z) i (fun j => u (.inl (false, j))) (fun j => u (.inl (true, j)))
      mode.cut (crossing A i mode.cut z)
  else 0

theorem entry_encode (i : Fin n) (mode : Mode) (b : Bool) (hb : mode.cut = b)
    (s : A.I) (v : Fin (A.width s i b) → Bool) (u : Row A → Bool)
    (hu : u ∘ Sum.inr = encode A i b s v) :
    entry A i mode u =
      modeValue A mode s i (fun j => u (.inl (false, j))) (fun j => u (.inl (true, j))) b v := by
  unfold entry
  dsimp only
  rw [hu, hb, ite_eq_left (ok_encode A i b s v)]
  exact apply_encode A i b s v (fun t v =>
    modeValue A mode t i (fun j => u (.inl (false, j))) (fun j => u (.inl (true, j))) b v)

def row (x : Inputs A p w t → Bool) (j : Fin p) (u : Row A) := x (.inl (j, u))
def raw (x : Inputs A p w t → Bool) (j : Fin p) := row A x j ∘ Sum.inr
def expected (x : Inputs A p w t → Bool) (s : A.I) := number (fun j => x (.inr (.inl (s, j))))
def compact (x : Inputs A p w t → Bool) (j : PackCode.Index t) := x (.inr (.inr j))

def tally (x : Inputs A p w t → Bool) (s : A.I) := multiplicity (selector A ∘ raw A x) s

def address (p : ℕ) : Fin p × Code A ≃ Fin (p * prefixSize A + p * reserve A) :=
  (Equiv.prodSumDistrib _ _ _).trans ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)

def position (p : ℕ) (z : Fin p × Code A) := (address A p z).val

theorem position_inj (p : ℕ) : Function.Injective (position A p) :=
  Fin.val_injective.comp (address A p).injective

def valueAt (x : Inputs A p w t → Bool) (k : PackCode.Index t) : Bool :=
  Function.extend (position A p) (fun z => raw A x z.1 z.2) (fun _ => false) k.val

def markAt (i : Fin n) (mode : Mode) (x : Inputs A p w t → Bool) (k : PackCode.Index t) : Bool :=
  Function.extend (position A p) (fun z => Sum.elim (fun _ => true)
    (fun j => decide (j.val < used A i mode.cut (raw A x z.1))) z.2) (fun _ => false) k.val

def kernel (i : Fin n) (mode : Mode) (x : Inputs A p w t → Bool) : F :=
  if (∀ s, tally A x s = expected A x s) ∧
      (mode.share = true → PackCode.Matches t (valueAt A x) (markAt A i mode x) (compact A x)) then
    ∏ j, entry A i mode (row A x j)
  else 0

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
open Install Classical Diagonal Finset
variable {F : Type} [Field F] {n h p w t v : ℕ} (A : Expansion F n h)

private theorem regValue_eq {I : Type} [Fintype I] {f g : (I → Bool) → ℕ} {a b : ℕ}
    (hf : Register F v f a) (hg : Register F v g b)
    (h₁ : ∀ x, f x < 2 ^ v) (h₂ : ∀ x, g x < 2 ^ v) :
    Weight F (fun x => if f x = g x then 1 else 0)
      (15 * Fintype.card I + 2 * a + 2 * b + 2100 * (1 + v)) := by
  have h := (hf.less hg h₁ h₂).pair (hg.less hf h₂ h₁)
  have k := h.weight (Weight.dense F (Unit ⊕ Unit)
    (fun x => if x (.inl ()) = false ∧ x (.inr ()) = false then 1 else 0))
  convert k.mono (n := 15 * Fintype.card I + 2 * a + 2 * b + 2100 * (1 + v)) (by simp; omega) using 1
  funext x
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, decide_eq_false_iff_not, not_lt,
    ← le_antisymm_iff]
  simp only [eq_comm]

theorem raw_support (j : Fin p) :
    ∃ S : Finset (Inputs A p w t), S.card ≤ Fintype.card (Code A) ∧
      ∀ x y, (∀ u ∈ S, x u = y u) → raw A x j = raw A y j := by
  let k : Code A → Inputs A p w t := fun u => .inl (j, .inr u)
  exact ⟨univ.image k, card_image_le,
    fun x y he => funext (fun i => he _ (mem_image_of_mem k (mem_univ i)))⟩

private theorem tally_net (s : A.I) (v : ℕ) :
    Register F v (fun x : Inputs A p w t → Bool => tally A x s)
      (Fintype.card (Inputs A p w t) + localCost (Fintype.card (Code A)) * p +
        20000 * (1 + p) * (1 + v)) := by
  let f (x : Inputs A p w t → Bool) (j : Fin p) := decide (selector A (raw A x j) = s)
  have dep : Depends f (Fintype.card (Code A)) := by
    intro j
    obtain ⟨S, hS, h⟩ := raw_support A (w := w) (t := t) j
    exact ⟨S, hS, fun x y he => by simp only [f, h x y he]⟩
  have hh := (dep.bnet F).comp (Register.weighted F v (fun _ : Fin p => 1))
  rw [Fintype.card_fin] at hh
  unfold Register
  convert hh using 1
  funext x
  congr 1
  simp [f, tally, Diagonal.multiplicity, Fintype.card_subtype]

private theorem expected_net (s : A.I) (v : ℕ) :
    Register F v (fun x : Inputs A p w t → Bool => expected A x s)
      (Fintype.card (Inputs A p w t) + 2 * w + 20000 * (1 + w) * (1 + v)) := by
  have h := BNet.pull (Register.weighted F v (fun j : Fin w => 2 ^ j.val))
    (fun j => (.inr (.inl (s, j)) : Inputs A p w t))
  rw [Fintype.card_fin] at h
  exact h

def countCost (p w t : ℕ) :=
  30 * Fintype.card (Inputs A p w t) + 2 * localCost (Fintype.card (Code A)) * p +
    100000 * (1 + p + w) * (2 + t + w)

theorem checked_counts (hp : p ≤ 2 ^ t) :
    Weight F (fun x : Inputs A p w t → Bool => if ∀ s, tally A x s = expected A x s then 1 else 0)
      ((1 + Fintype.card A.I) * countCost A p w t) := by
  let v := 1 + t + w
  let I := Inputs A p w t
  let test (s : A.I) (x : I → Bool) := if tally A x s = expected A x s then (1 : F) else 0
  have hh (s : A.I) : Weight F (test s) (countCost A p w t - 5 * Fintype.card I) := by
    have ht (x : I → Bool) : tally A x s < 2 ^ v := calc
      tally A x s ≤ Fintype.card (Fin p) := Fintype.card_subtype_le (fun j => selector A (raw A x j) = s)
      _ ≤ 2 ^ t := by simpa using hp
      _ < 2 ^ v := Nat.pow_lt_pow_right (by decide) (by omega)
    have he (x : I → Bool) : expected A x s < 2 ^ v :=
      (number_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    apply (regValue_eq (tally_net A s v) (expected_net A s v) ht he).mono
    unfold countCost I v
    ring_nf
    omega
  have net := Weight.finite_product test hh
  simp only [test, prod_ite_zero, mem_univ, forall_const, prod_const_one] at net
  apply net.mono
  have ht : 5 * Fintype.card I ≤ countCost A p w t := by unfold countCost I; omega
  rw [Nat.add_sub_of_le ht, add_mul, one_mul]
  omega

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Install Classical Diagonal Finset PackCode
variable {F : Type} [Field F] {n h p w t : ℕ} (A : Expansion F n h) (i : Fin n) (mode : Mode)

private def requests (x : Inputs A p w t → Bool) : Index t ⊕ Index t ⊕ Index t → Bool :=
  Sum.elim (valueAt A x) (Sum.elim (fun j => mode.share && markAt A i mode x j) (compact A x))

private theorem request_dep :
    Depends (requests (p := p) (w := w) (t := t) A i mode) (1 + Fintype.card (Code A)) := by
  have both (j : Index t) :
      ∃ S : Finset (Inputs A p w t), S.card ≤ 1 + Fintype.card (Code A) ∧
        ∀ x y, (∀ u ∈ S, x u = y u) →
          valueAt A x j = valueAt A y j ∧ markAt A i mode x j = markAt A i mode y j := by
    by_cases hj : ∃ k, position A p k = j.val
    · obtain ⟨⟨u, k⟩, he⟩ := hj
      obtain ⟨S, hS, hs⟩ := raw_support A (w := w) (t := t) u
      refine ⟨S, by omega, fun x y h => ?_⟩
      simp only [valueAt, markAt, ← he, (position_inj A p).extend_apply, hs x y h, and_self]
    · refine ⟨∅, by simp, fun x y _ => ?_⟩
      simp only [valueAt, markAt, Function.extend_apply' _ _ _ hj, and_self]
  rintro (j|j|j)
  · obtain ⟨S, hS, he⟩ := both j
    exact ⟨S, hS, fun x y h => (he x y h).1⟩
  · obtain ⟨S, hS, he⟩ := both j
    exact ⟨S, hS, fun x y h => congrArg (mode.share && ·) (he x y h).2⟩
  · exact ⟨{.inr (.inr j)}, by simp, fun x y h => h _ (mem_singleton_self _)⟩

private theorem checked_stream :
    Weight F (fun x : Inputs A p w t → Bool =>
      if mode.share = true → Matches t (valueAt A x) (markAt A i mode x) (compact A x) then 1 else 0)
      (Fintype.card (Inputs A p w t) + localCost (1 + Fintype.card (Code A)) * (3 * 2 ^ t) +
        210000 * 2 ^ t * (t + 1) ^ 3) := by
  have hr := (request_dep (p := p) (w := w) (t := t) A i mode).bnet F
  have hs := hr.weight (matches_net F t)
  convert hs using 1
  · funext x
    cases he : mode.share <;> simp [requests, Matches, he]
  · simp only [Fintype.card_sum, Fintype.card_fin, Index]
    ring

private theorem entries_net :
    Weight F (fun x : Inputs A p w t → Bool => ∏ j, entry A i mode (row A x j))
      (Fintype.card (Inputs A p w t) + 2 * (p * Fintype.card (Row A)) +
        p * (8 * 2 ^ Fintype.card (Row A))) := by
  have h := Weight.sigma_prod (fun _ : Fin p => entry A i mode)
    (fun _ => Weight.dense F (Row A) (entry A i mode))
  let addr (z : Σ _ : Fin p, Row A) : Inputs A p w t := .inl (z.1, z.2)
  convert h.pull addr using 1 <;> try rfl
  simp only [Fintype.card_sigma, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin]

private def rawCost (p w t : ℕ) :=
  12 * Fintype.card (Inputs A p w t) + (1 + Fintype.card A.I) * countCost A p w t +
    localCost (1 + Fintype.card (Code A)) * (3 * 2 ^ t) + 210000 * 2 ^ t * (t + 1) ^ 3 +
    2 * (p * Fintype.card (Row A)) + p * (8 * 2 ^ Fintype.card (Row A))

private theorem raw_net (hp : p ≤ 2 ^ t) :
    Weight F (kernel (p := p) (w := w) (t := t) A i mode) (rawCost A p w t) := by
  have h := (checked_counts (w := w) A hp).mul ((checked_stream A i mode).mul (entries_net A i mode))
  convert h using 1
  · funext x
    simp only [kernel, ite_and, ite_mul, one_mul, zero_mul]
  · unfold rawCost
    ring

def cost :=
  let M := 1 + Fintype.card (Row A) + Fintype.card A.I
  12 * M + (1 + Fintype.card A.I) * (30 * M + 2 * localCost (Fintype.card (Code A)) + 400000) +
    3 * localCost (1 + Fintype.card (Code A)) + 210000 +
    2 * Fintype.card (Row A) + 8 * 2 ^ Fintype.card (Row A)

theorem kernel_net (hp : p ≤ 2 ^ t) :
    Weight F (kernel (p := p) (w := w) (t := t) A i mode) (cost A * 2 ^ t * (1 + w + t) ^ 3) := by
  apply (raw_net A i mode hp).mono
  let M := 1 + Fintype.card (Row A) + Fintype.card A.I
  let v := 1 + w + t
  let U := 2 ^ t * v ^ 3
  have hB : 0 < 2 ^ t := by positivity
  have hv : 0 < v := by omega
  have ht : 2 ^ t ≤ U := Nat.le_mul_of_pos_right _ (by positivity)
  have hp' := hp.trans ht
  have hv' : v ≤ U := (Nat.le_pow (by decide : 0 < 3)).trans (Nat.le_mul_of_pos_left _ hB)
  have hi : Fintype.card (Inputs A p w t) ≤ M * U := by
    rw [Fintype.card_sum, Fintype.card_sum (α := A.I × Fin w),
      Fintype.card_prod (Fin p) (Row A), Fintype.card_prod A.I (Fin w),
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    calc
      _ ≤ U * Fintype.card (Row A) + (Fintype.card A.I * U + U) := by gcongr; omega
      _ = _ := by unfold M; ring
  have hw : (1 + p + w) * (2 + t + w) ≤ 4 * U := by
    calc
      _ ≤ (2 ^ t + v) * (2 * v) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (2 ^ t * v + 2 ^ t * v) * (2 * v) := by
        gcongr
        · exact Nat.le_mul_of_pos_right _ hv
        · exact Nat.le_mul_of_pos_left _ hB
      _ = 4 * 2 ^ t * v ^ 2 := by ring
      _ ≤ _ := by unfold U; rw [← mul_assoc]; gcongr; decide
  have hh : countCost A p w t ≤ (30 * M + 2 * localCost (Fintype.card (Code A)) + 400000) * U := by
    unfold countCost
    rw [mul_assoc 100000]
    calc
      _ ≤ 30 * (M * U) + 2 * localCost (Fintype.card (Code A)) * U + 100000 * (4 * U) := by gcongr
      _ = _ := by ring
  have hh' : 210000 * 2 ^ t * (t + 1) ^ 3 ≤ 210000 * U := by unfold U; rw [← mul_assoc]; gcongr; omega
  unfold rawCost
  calc
    _ ≤ 12 * (M * U) + (1 + Fintype.card A.I) * ((30 * M + 2 * localCost (Fintype.card (Code A)) + 400000) * U) +
        localCost (1 + Fintype.card (Code A)) * (3 * U) + 210000 * U +
        2 * (U * Fintype.card (Row A)) + U * (8 * 2 ^ Fintype.card (Row A)) := by gcongr
    _ = cost A * U := by unfold cost; dsimp only [M]; ring
    _ = _ := by rw [mul_assoc]

def rowSize := prefixSize A + reserve A + 1
def height (p : ℕ) := Nat.clog 2 ((p + 1) * rowSize A)

theorem height_bounds (p : ℕ) :
    (p + 1) * rowSize A ≤ 2 ^ height A p ∧ 2 ^ height A p ≤ 2 * ((p + 1) * rowSize A) := by
  let k := (p + 1) * rowSize A
  have hk : 0 < k := by unfold k rowSize; positivity
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  have hu : height A p ≤ Nat.log 2 k + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  calc
    _ ≤ 2 ^ (Nat.log 2 k + 1) := Nat.pow_le_pow_right (by decide) hu
    _ ≤ 2 * k := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hk.ne')

theorem capacity (p : ℕ) : p * (prefixSize A + reserve A) ≤ 2 ^ height A p :=
  (Nat.mul_le_mul (Nat.le_succ p) (Nat.le_succ _)).trans (height_bounds A p).1

def rate :=
  Weight.switchCost 2 * (Fintype.card (Row A) + Fintype.card A.I + 2 * rowSize A +
    cost A * (2 * rowSize A) * (2 + Nat.clog 2 (rowSize A)) ^ 3 + 1)

theorem switched_net (pick : (Fin 2 → Bool) → Mode) (hp : p < 2 ^ w) :
    Weight F (fun x : Fin 2 ⊕ Inputs A p w (height A p) → Bool =>
      kernel A i (pick (x ∘ Sum.inl)) (x ∘ Sum.inr)) (rate A * (1 + p) * (1 + w) ^ 3) := by
  let t := height A p
  have hs : 0 < rowSize A := by unfold rowSize; omega
  obtain ⟨hlo, hhi⟩ := height_bounds A p
  have hpt : p ≤ 2 ^ t := ((Nat.le_succ p).trans (Nat.le_mul_of_pos_right _ hs)).trans hlo
  have ht : t ≤ w + Nat.clog 2 (rowSize A) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul hp (Nat.le_pow_clog (by decide) _)
  let v := 2 + Nat.clog 2 (rowSize A)
  have hlen : 1 + w + t ≤ v * (1 + w) := by unfold v; ring_nf; omega
  have hc : Fintype.card (Inputs A p w t) ≤
      p * Fintype.card (Row A) + Fintype.card A.I * w + 2 * ((p + 1) * rowSize A) := by
    rw [Fintype.card_sum, Fintype.card_sum (α := A.I × Fin w),
      Fintype.card_prod (Fin p) (Row A), Fintype.card_prod A.I (Fin w),
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← add_assoc]
    exact Nat.add_le_add_left hhi _
  apply (Weight.switch _ (fun z => kernel_net A i (pick z) (w := w) hpt)).mono
  rw [Fintype.card_fin, rate, mul_assoc _ (1 + p), mul_assoc (Weight.switchCost 2)]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ p * Fintype.card (Row A) + Fintype.card A.I * w + 2 * ((p + 1) * rowSize A) +
        cost A * (2 * ((p + 1) * rowSize A)) * (v * (1 + w)) ^ 3 + 1 := by gcongr
    _ ≤ _ := by rw [show 2 + Nat.clog 2 (rowSize A) = v from rfl]; ring_nf; omega

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Classical Diagonal
variable {F : Type} [Field F] {n h p w t r N d : ℕ} (A : Expansion F n h)
  {hn : 2 ≤ n} {R : A.Report r d} {c : Class r}

local instance proofInstance070_2 : ProjectionType (@Expansion.memberOrder) := @Expansion.memberOrder

scoped instance memberLE : LE (A.Members hn R c) := (A.memberOrder hn R c).toLE
scoped instance memberLT : LT (A.Members hn R c) := (A.memberOrder hn R c).toLT

abbrev MemberOrder (hn : 2 ≤ n) (R : A.Report r d) (c : Class r) (p : ℕ) :=
  @OrderIso (Fin p) (A.Members hn R c) _ (A.memberOrder hn R c).toLE

def enumerate (hp : Fintype.card (A.Members hn R c) = p) : MemberOrder A hn R c p :=
  Fintype.orderIsoFinOfCardEq _ hp

def symbol (e : MemberOrder A hn R c p) (z : A.Alphabet hn N R c) (j : Fin p) : Code A → Bool :=
  encode A R.1 (A.shared N R c) (z.1.val (e j)) (z.2 (e j))

theorem symbol_injective (e : MemberOrder A hn R c p) :
    Function.Injective (symbol A (N := N) e) := by
  rintro ⟨s, x⟩ ⟨s', y⟩ he
  have hs : s = s' := by
    apply Subtype.ext
    funext j
    obtain ⟨k, rfl⟩ := e.surjective j
    simpa only [symbol, selector_encode] using congrArg (selector A) (congrFun he k)
  subst s'
  congr 1
  funext j k
  obtain ⟨l, rfl⟩ := e.surjective j
  have h' := congrFun (congrFun he l) (.inr (k.castLE (width_le A _ _ _)))
  simpa [symbol, encode, k.isLt] using h'

private theorem multiplicity_equiv {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq Z]
    (e : I ≃ J) (f : J → Z) (z : Z) : multiplicity (f ∘ e) z = multiplicity f z :=
  Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem symbol_iff (e : MemberOrder A hn R c p) (x : Inputs A p w t → Bool) :
    (∀ j, ok A R.1 (A.shared N R c) (raw A x j)) ∧
      (∀ s, tally A x s = (R.2 (c, s)).val) ↔ ∃ z : A.Alphabet hn N R c, symbol A e z = raw A x := by
  constructor
  · rintro ⟨hraw, ht⟩
    let f := selector A ∘ raw A x
    let s : A.Selectors hn R c :=
      ⟨f ∘ e.symm, fun k => (multiplicity_equiv e.symm.toEquiv f k).trans (ht k)⟩
    let z : A.Alphabet hn N R c :=
      ⟨s, fun j => crossing A R.1 (A.shared N R c) (raw A x (e.symm j))⟩
    refine ⟨z, funext fun j => ?_⟩
    exact (hraw (e.symm (e j))).trans (by rw [e.symm_apply_apply])
  · rintro ⟨z, hz⟩
    constructor
    · rw [← hz]
      exact fun j => ok_encode A _ _ _ _
    · intro s
      have hf : selector A ∘ raw A x = z.1.val ∘ e := by
        funext j
        rw [← hz]
        exact selector_encode A _ _ _ _
      rw [tally, hf]
      exact (multiplicity_equiv e.toEquiv _ _).trans (z.1.2 s)

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Finset Diagonal Diagonal.Expansion PackCode
variable {F : Type} [Field F] {n h p w t r N d : ℕ} (A : Expansion F n h)
  {hn : 2 ≤ n} {R : A.Report r d} {c : Class r}

local instance proofInstance070_3 : ProjectionType (@memberOrder) := @memberOrder

private theorem fixed_rank {P : Type} [LinearOrder P] [Fintype P] (e : Fin p ≃o P)
    (D : ℕ) (j : Fin p) (k : Fin D) :
    ((packOrder (fun _ : P => D)).symm (toLex ⟨e j, k⟩)).val = (finProdFinEquiv (j, k)).val := by
  rw [packOrder, serial_rank]
  change start (fun _ => D) (e j) + k.val = k.val + D * j.val
  rw [start, sum_filter, ← e.toEquiv.sum_comp]
  change (∑ i, if e i < e j then D else 0) + k.val = _
  simp only [e.lt_iff_lt, ← sum_filter]
  rw [show univ.filter (fun i => i < j) = Iio j by ext; simp]
  simp [Fin.card_Iio, mul_comm, add_comm]

theorem symbol_width (e : MemberOrder A hn R c p) (z : A.Alphabet hn N R c) :
    A.classWidth R c ≤ p * (prefixSize A + reserve A) := by
  have hp : Fintype.card (A.Members hn R c) = p := (Fintype.card_congr e.symm.toEquiv).trans (Fintype.card_fin _)
  rw [A.classWidth_spec z.1]
  calc
    _ ≤ ∑ _ : A.Members hn R c, (prefixSize A + reserve A) := by
      apply sum_le_sum
      intro j _
      rw [add_comm]
      exact Nat.add_le_add_left (width_le A _ _ true) _
    _ = _ := by simp only [sum_const, card_univ, hp, nsmul_eq_mul, Nat.cast_id]

private theorem value_at (x : Inputs A p w t → Bool) (j : Fin p) (k : Code A)
    (i : Index t) (hi : position A p (j, k) = i.val) :
    valueAt A x i = raw A x j k := by
  unfold valueAt
  rw [← hi, (position_inj A p).extend_apply]

private theorem mark_at (i : Fin n) (mode : Mode) (x : Inputs A p w t → Bool) (j : Fin p)
    (k : Code A) (u : Index t) (hu : position A p (j, k) = u.val) :
    markAt A i mode x u = Sum.elim (fun _ => true)
      (fun b => decide (b.val < used A i mode.cut (raw A x j))) k := by
  unfold markAt
  rw [← hu, (position_inj A p).extend_apply]

theorem match_code (e : MemberOrder A hn R c p) (z : A.Alphabet hn N R c) (mode : Mode)
    (x : Inputs A p w t → Bool) (hz : symbol A e z = raw A x)
    (hcut : mode.cut = A.shared N R c) (hsh : A.shared N R c = true)
    (hcap : p * (prefixSize A + reserve A) ≤ 2 ^ t) :
    Matches t (valueAt A x) (markAt A R.1 mode x) (compact A x) ↔
      A.alphabetCode hn N R c z = compact A x ∘ Fin.castLE ((symbol_width A e z).trans hcap) := by
  let P := A.Members hn R c
  let : LT P := (A.memberOrder hn R c).toLT
  let D := fun _ : P => reserve A
  let H := fun _ : P => prefixSize A
  have hp : Fintype.card P = p := (Fintype.card_congr e.symm.toEquiv).trans (Fintype.card_fin _)
  have hs : A.selectorWidth hn R c = p * prefixSize A := by
    change (∑ _j : P, prefixSize A) = _
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, hp]
  have hc : A.selectorWidth hn R c + ∑ j, D j ≤ 2 ^ t := by
    simpa only [D, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, hp, hs, ← mul_add] using hcap
  have hu (j) : used A R.1 mode.cut (raw A x j) = A.crossLen z (e j) := by
    simp only [← hz, used, symbol, selector_encode, hcut, crossLen]
  have hpos (j : Fin p) (k : Fin (reserve A)) :
      position A p (j, .inr k) = (grid D hc (e j) k).val := by
    change p * prefixSize A + (finProdFinEquiv (j, k)).val =
      A.selectorWidth hn R c + ((packOrder D).symm (toLex ⟨e j, k⟩)).val
    rw [hs]
    exact congrArg _ (fixed_rank e (reserve A) j k).symm
  refine A.matches_alphabet z hsh D (fun _ => width_le A _ _ _) hc _ ?_ ?_ ?_
  · intro i
    constructor
    · intro hm
      have hex : ∃ y, position A p y = i.val := by
        by_contra! hh
        unfold markAt at hm
        rw [Function.extend_apply' _ _ _ (not_exists.mpr hh)] at hm
        contradiction
      obtain ⟨⟨j, k|k⟩, he⟩ := hex
      · left
        rw [hs, ← he]
        exact (finProdFinEquiv (j, k)).isLt
      · right
        rw [mark_at A R.1 mode x j (.inr k) i he] at hm
        refine ⟨e j, k, ?_, Fin.ext ((hpos j k).symm.trans he)⟩
        simpa only [Sum.elim_inr, decide_eq_true_eq, hu] using hm
    · rintro (hi | ⟨j, k, hk, rfl⟩)
      · rw [hs] at hi
        obtain ⟨⟨j, k⟩, hh⟩ := finProdFinEquiv.surjective (⟨i.val, hi⟩ : Fin (p * prefixSize A))
        exact mark_at A R.1 mode x j (.inl k) i (congrArg Fin.val hh)
      · obtain ⟨u, rfl⟩ := e.surjective j
        rw [mark_at A R.1 mode x u (.inr k) _ (hpos u k)]
        simp only [Sum.elim_inr, decide_eq_true_eq, hu, hk]
  · intro i
    obtain ⟨⟨j, k⟩, rfl⟩ := (packOrder H).symm.surjective i
    obtain ⟨u, rfl⟩ := e.surjective j
    have hh := pack_at H le_rfl (fun j => A.selectorCode (z.1.val j)) (toLex ⟨e u, k⟩)
    calc
      _ = raw A x u (.inl k) := by
        apply value_at
        exact (fixed_rank e (prefixSize A) u k).symm
      _ = _ := by rw [← hz]; exact hh.symm
  · intro j k
    obtain ⟨u, rfl⟩ := e.surjective j
    rw [value_at A x u (.inr _) _ (hpos u _), ← hz]
    simp [symbol, encode, k.isLt]

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

section Grouping
variable {α β : Type} [LinearOrder β] [DecidableEq β]

private theorem split_first (f : α → β) (k : β) (xs : List α)
    (ho : xs.Pairwise (fun x y => f x ≤ f y)) (hle : ∀ x ∈ xs, k ≤ f x) :
    xs = xs.filter (fun x => f x = k) ++ xs.filter (fun x => f x ≠ k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h, hs⟩ := List.pairwise_cons.mp ho
    by_cases hx : f x = k
    · simpa [hx] using ih hs (fun y hy => hle y (by simp [hy]))
    · have hne : ∀ y ∈ x :: xs, f y ≠ k := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact ((lt_of_le_of_ne (hle x (by simp)) (Ne.symm hx)).trans_le (h y hy)).ne'
      rw [List.filter_eq_nil_iff.mpr (by simpa using hne), List.nil_append,
        List.filter_eq_self.mpr (by simpa using hne)]

private theorem group_prefix (f : α → β) (tail : α → Bool) (ks : List β)
    (hk : ks.Pairwise (· < ·)) (ht : ∀ k ∈ ks, ∀ x, tail x = true → k < f x)
    (xs : List α) (ho : xs.Pairwise (fun x y => f x ≤ f y))
    (hc : ∀ x ∈ xs, f x ∈ ks ∨ tail x = true) :
    xs = ks.flatMap (fun k => xs.filter (fun x => f x = k)) ++ xs.filter tail := by
  induction ks generalizing xs with
  | nil => simpa using (List.filter_eq_self.mpr (by simpa using hc)).symm
  | cons k ks ih =>
    obtain ⟨hmin, hk⟩ := List.pairwise_cons.mp hk
    have hle (x : α) (hx : x ∈ xs) : k ≤ f x := by
      rcases hc x hx with he | h
      · rcases List.mem_cons.mp he with h | h
        · exact h.ge
        · exact (hmin _ h).le
      · exact (ht k (by simp) x h).le
    let zs := xs.filter (fun x => f x ≠ k)
    have hc' : ∀ x ∈ zs, f x ∈ ks ∨ tail x = true := by
      intro x hx
      obtain ⟨hx, hne⟩ := List.mem_filter.mp hx
      simpa [of_decide_eq_true hne] using hc x hx
    have keep (p : α → Bool) (h : ∀ x, p x = true → f x ≠ k) :
        zs.filter p = xs.filter p := by
      unfold zs
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      cases hx : p x
      · simp
      · simp [h x hx]
    have hh := ih hk (fun i hi => ht i (by simp [hi])) zs (ho.filter _) hc'
    rw [keep tail (fun x hx => (ht k (by simp) x hx).ne')] at hh
    have he : ks.flatMap (fun j => zs.filter (fun x => f x = j)) =
        ks.flatMap (fun j => xs.filter (fun x => f x = j)) := by
      apply List.flatMap_congr
      intro j hj
      exact keep _ (fun _ he => (of_decide_eq_true he) ▸ (hmin j hj).ne')
    rw [he] at hh
    rw [List.flatMap_cons, List.append_assoc, ← hh]
    exact split_first f k xs ho hle

end Grouping

private theorem filter_groups {α β : Type} [DecidableEq β] (f : α → β) (g : β → List α)
    (h : ∀ k x, x ∈ g k → f x = k) (ks : List β) (hn : ks.Nodup) (k : β) :
    (ks.flatMap g).filter (fun x => f x = k) = if k ∈ ks then g k else [] := by
  induction ks with
  | nil => simp
  | cons i ks ih =>
    rw [List.flatMap_cons, List.filter_append, ih hn.of_cons]
    by_cases he : i = k
    · subst i
      rw [List.filter_eq_self.mpr (by simpa using h k)]
      simp [(List.nodup_cons.mp hn).1]
    · rw [List.filter_eq_nil_iff.mpr (by
        intro x hx
        simp [h i x hx, he])]
      simp [Ne.symm he]

variable {α : Type} {s : ℕ} (d : α → Val (word s))

private theorem real_subset {xs ys : List (Bool × α)} (h : xs.Sublist ys) :
    (real xs).Sublist (real ys) := (h.filter _).map _

private def Windows (P : ℕ) (xs : List (Bool × α)) : Prop :=
  ∀ i r, r ≤ P → homogeneous d (real ((xs.drop i).take r))

private theorem windows_blank {P : ℕ} {xs : List (Bool × α)} (hx : real xs = []) :
    Windows d P xs := by
  intro i r _
  have h := real_subset ((xs.drop i).take_sublist r |>.trans (xs.drop_sublist i))
  simp only [hx, List.sublist_nil] at h
  simp [h, homogeneous]

private theorem windows_cons {P : ℕ} {xs : List (Bool × α)} (junk : α)
    (h : Windows d P xs) : Windows d P ((true, junk) :: xs) := by
  rintro (_ | i) (_ | r) hr
  · simp [real, homogeneous]
  · simpa [real] using h 0 r (by omega)
  · simp [real, homogeneous]
  · exact h i (r + 1) hr

private theorem windows_group {P : ℕ} {xs : List (Bool × α)} (h : Windows d P xs)
    (junk : α) (ys : List (Bool × α)) (hy : homogeneous d (real ys)) :
    Windows d P (ys ++ List.replicate P (true, junk) ++ xs) := by
  induction ys with
  | nil =>
    have pad (n : ℕ) : Windows d P (List.replicate n (true, junk) ++ xs) := by
      induction n with
      | zero => exact h
      | succ n ih => simpa only [List.replicate_succ, List.cons_append] using windows_cons d junk ih
    exact pad P
  | cons y ys ih =>
    rintro (_ | i) r hr
    · let buf := (y :: ys) ++ List.replicate P (true, junk)
      change homogeneous d (real ((buf ++ xs).take r))
      rw [List.take_append_of_le_length (by simp [buf]; omega)]
      have hs := (real_subset (List.take_sublist r buf)).subset
      have hb : real buf = real (y :: ys) := by unfold buf; rw [real_append]; simp [real]
      rw [hb] at hs
      exact fun _ hu _ hv => hy _ (hs hu) _ (hs hv)
    · have hs := (real_subset (List.sublist_cons_self y ys)).subset
      exact ih (fun _ hu _ hv => hy _ (hs hu) _ (hs hv)) i r hr

private theorem windows_chunk {P : ℕ} {bs : List (List (Bool × α))}
    (h : Windows d P bs.flatten) (b : List (Bool × α)) (hb : b ∈ bs) (hl : b.length = P) :
    homogeneous d (real b) := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hb
  simpa only [List.flatten_append, List.flatten_cons, List.drop_left, List.take_left] using
    h l.flatten.length b.length hl.le

private theorem no_live {bs : List (List (Bool × α))} (h : real bs.flatten = []) :
    bs.filter live = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatten_cons, real_append, List.append_eq_nil_iff] at h
    simp [live, h.1, ih h.2]

private theorem live_bound {P : ℕ} (bs : List (List (Bool × α)))
    (hl : ∀ b ∈ bs, b.length = P) (xs zs : List (Bool × α))
    (hz : real zs = []) (he : bs.flatten = xs ++ zs) :
    (bs.filter live).length * P ≤ xs.length + P := by
  induction bs generalizing xs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hb, hl⟩ := List.forall_mem_cons.mp hl
    have hh : bs.flatten = (xs ++ zs).drop P := by
      rw [← he, List.flatten_cons, ← hb, List.drop_left]
    have ht : (bs.filter live).length * P ≤ xs.length := by
      by_cases hp : P ≤ xs.length
      · rw [List.drop_append_of_le_length hp] at hh
        simpa [Nat.sub_add_cancel hp] using ih hl _ hh
      · rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append] at hh
        have hs := real_subset (List.drop_sublist (P - xs.length) zs)
        rw [← hh, hz, List.sublist_nil] at hs
        simp [no_live hs]
    rw [List.filter_cons]
    split
    · rw [List.length_cons, Nat.succ_mul]; omega
    · omega

private def digitBlock (xs : List α) (junk : α) (P : ℕ) (k : Val (word s)) :
    List (Bool × α) :=
  (xs.filter (fun x => d x = k)).map (false, ·) ++ List.replicate P (true, junk)

private theorem real_mark (xs : List α) : real (xs.map (false, ·)) = xs := by
  simp [real, List.filter_map, Function.comp_def]

private theorem real_pad (junk : α) (P : ℕ) :
    real (List.replicate P (true, junk)) = [] := by simp [real]

private theorem block_bounds (xs : List α) (junk : α) (P : ℕ) (ks : List (Val (word s)))
    (tail : List (Bool × α)) (ht : real tail = []) :
    let body := ks.flatMap (digitBlock d xs junk P)
    Windows d P (body ++ tail) ∧ body.length = (real body).length + ks.length * P ∧
      real body = ks.flatMap (fun k => xs.filter (fun x => d x = k)) := by
  induction ks with
  | nil => simpa [real] using windows_blank d ht
  | cons k ks ih =>
    obtain ⟨hh, hl, hr⟩ := ih
    simp only [List.flatMap_cons, List.append_assoc, digitBlock, real_append, real_mark, real_pad,
      List.length_append, List.length_cons, List.length_map, List.length_replicate,
      Nat.succ_mul, List.nil_append]
    refine ⟨?_, by omega, by rw [hr]⟩
    rw [← List.append_assoc]
    apply windows_group d hh junk
    rw [real_mark]
    intro x hx y hy
    exact (of_decide_eq_true (List.mem_filter.mp hx).2).trans
      (of_decide_eq_true (List.mem_filter.mp hy).2).symm

private abbrev Row (s : ℕ) (α : Type) := Val (word (s + 1)) × (Bool × α)

private theorem filter_decorate (xs : List (Bool × α)) (k : Val (word s)) :
    ((xs.map (decorate d)).filter (fun x => x.1 = (false, k))).map Prod.snd =
      ((real xs).filter (fun x => d x = k)).map (false, ·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f, x⟩ := x
    cases f <;> by_cases h : d x = k <;> simp_all [decorate, real]

private theorem filter_filler (junk : α) (keys : List (Val (word s))) (hn : keys.Nodup)
    (P e : ℕ) (k : Val (word s)) (hk : k ∈ keys) :
    ((filler junk keys P e).filter (fun x => x.1 = (false, k))).map Prod.snd =
      List.replicate P (true, junk) := by
  let mark (i : Val (word s)) : Val (word (s + 1)) := (false, i)
  have hm : Function.Injective mark := fun _ _ h => congrArg Prod.snd h
  let pads (i : Val (word (s + 1))) := List.replicate P (i, true, junk)
  have hx := filter_groups Prod.fst pads (by simp [pads]) (keys.map mark)
    (hn.map hm) (mark k)
  rw [ite_eq_left (List.mem_map.mpr ⟨k, hk, rfl⟩)] at hx
  simp only [List.flatMap_map, mark, pads] at hx
  simp [filler, hx]

private theorem blank_tail (ys : List (Row s α)) (xs : List (Bool × α)) (junk : α)
    (keys : List (Val (word s))) (P e : ℕ)
    (h : ys.Perm (xs.map (decorate d) ++ filler junk keys P e)) :
    real ((ys.filter (fun y => y.1.1)).map Prod.snd) = [] := by
  unfold real
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hy, ht⟩ := List.mem_filter.mp hy
  rcases List.mem_append.mp (h.mem_iff.mp hy) with hy | hy
  · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    simpa [decorate] using ht
  · simp [filler] at hy
    grind

private theorem real_perm (ys : List (Row s α)) (xs : List (Bool × α)) (junk : α)
    (keys : List (Val (word s))) (P e : ℕ)
    (h : ys.Perm (xs.map (decorate d) ++ filler junk keys P e)) :
    (real (ys.map Prod.snd)).Perm (real xs) := by
  have he : real ((filler junk keys P e).map Prod.snd) = [] := by
    simp [filler, real, List.filter_flatMap, List.map_flatMap]
  have hp : (real (ys.map Prod.snd)).Perm
      (real ((xs.map (decorate d) ++ filler junk keys P e).map Prod.snd)) :=
    ((h.map _).filter _).map _
  simpa [real_append, he, decorate, Function.comp_def] using hp

private theorem layout (xs : List (Bool × α)) (junk : α)
    (keys ks : List (Val (word s))) (hn : keys.Nodup) (ha : ∀ k, k ∈ keys)
    (hk : ks.Pairwise (· < ·)) (hall : ∀ k, k ∈ ks) (P e : ℕ) (ys : List (Row s α))
    (hs : Stable (s := s + 1) Prod.fst (xs.map (decorate d) ++ filler junk keys P e) ys) :
    ys.map Prod.snd = ks.flatMap (digitBlock d (real xs) junk P) ++
      (ys.filter (fun y => y.1.1)).map Prod.snd := by
  let mark (k : Val (word s)) : Val (word (s + 1)) := (false, k)
  have ho : (ks.map mark).Pairwise (wordOrder (s + 1)).lt := by
    apply List.pairwise_map.mpr
    refine hk.imp fun {a b} h => ?_
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, h⟩)
  have ht (k) (hm : k ∈ ks.map mark) (x : Row s α) (hx : x.1.1 = true) :
      (wordOrder (s + 1)).lt k x.1 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by simp [hx]))
  have hc (x : Row s α) (_ : x ∈ ys) : x.1 ∈ ks.map mark ∨ x.1.1 = true := by
    obtain ⟨⟨_ | _, k⟩, _⟩ := x
    · exact .inl (List.mem_map.mpr ⟨k, hall k, rfl⟩)
    · exact .inr rfl
  have eq := @group_prefix _ _ (wordOrder (s + 1)) (valDecidableEq _) Prod.fst
    (fun y : Row s α => y.1.1) (ks.map mark) ho ht ys hs.2.1 hc
  conv_lhs => rw [eq]
  rw [List.map_append, List.flatMap_map, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro k _
  rw [hs.2.2 (mark k), List.filter_append, List.map_append]
  exact congrArg₂ (· ++ ·) (filter_decorate d xs k) (filter_filler junk keys hn P e k (ha k))

private theorem ordered_groups (xs : List α) (ks : List (Val (word s)))
    (hk : ks.Pairwise (· < ·)) :
    (ks.flatMap (fun k => xs.filter (fun x => d x = k))).Pairwise (fun x y => d x ≤ d y) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    refine List.pairwise_iff_get.mpr fun x y _ => ?_
    have he (j) : d ((xs.filter (fun x => d x = i)).get j) = i :=
      of_decide_eq_true (List.mem_filter.mp (List.get_mem _ j)).2
    rw [he, he]
  · refine hk.imp fun h x hx y hy => ?_
    rw [of_decide_eq_true (List.mem_filter.mp hx).2, of_decide_eq_true (List.mem_filter.mp hy).2]
    exact h.le

theorem packing (xs : List (Bool × α)) (junk : α) (keys : List (Val (word s)))
    (hn : keys.Nodup) (ha : ∀ k, k ∈ keys) (P e : ℕ) (_hp : 0 < P)
    (ys : List (Val (word (s + 1)) × (Bool × α)))
    (hs : Stable (s := s + 1) Prod.fst (xs.map (decorate d) ++ filler junk keys P e) ys)
    (bs : List (List (Bool × α))) (hl : ∀ b ∈ bs, b.length = P) (hf : bs.flatten = ys.map Prod.snd) :
    (∀ b ∈ bs, homogeneous d (real b)) ∧
      (bs.filter live).length * P ≤ (real xs).length + (keys.length + 1) * P ∧
      Stable d (real xs) (real bs.flatten) := by
  let ks := keys.insertionSort (· ≤ ·)
  have hk : ks.Perm keys := List.perm_insertionSort _ _
  have hall := fun k => hk.mem_iff.mpr (ha k)
  have hnodup := hk.nodup_iff.mpr hn
  have hord : ks.Pairwise (· < ·) :=
    ((List.pairwise_insertionSort (· ≤ ·) keys).and hnodup).imp (fun h => lt_of_le_of_ne h.1 h.2)
  let body := ks.flatMap (digitBlock d (real xs) junk P)
  let tail := (ys.filter (fun y => y.1.1)).map Prod.snd
  have hey : bs.flatten = body ++ tail :=
    hf.trans (layout d xs junk keys ks hn ha hord hall P e ys hs)
  have ht : real tail = [] := blank_tail d ys xs junk keys P e hs.1
  obtain ⟨hw, hm, hg⟩ := block_bounds d (real xs) junk P ks tail ht
  have hp : (real bs.flatten).Perm (real xs) := by
    rw [hf]
    exact real_perm d ys xs junk keys P e hs.1
  have hr : real bs.flatten = real body := by rw [hey, real_append, ht, List.append_nil]
  refine ⟨(fun b hb => windows_chunk d (hey ▸ hw) b hb (hl b hb)), ?_, hp, ?_, ?_⟩
  · calc
      _ ≤ body.length + P := live_bound bs hl body tail ht hey
      _ = _ := by rw [hm, ← hr, hp.length_eq, hk.length_eq, Nat.succ_mul, Nat.add_assoc]
  · rw [hr, hg]
    exact ordered_groups d (real xs) ks hord
  · intro k
    rw [hr, hg, filter_groups d _ (by simp) _ hnodup, ite_eq_left (hall k)]

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix
open Tagged

variable {a : Wire} {s w : ℕ}

theorem indices_sorted (w : ℕ) : (flatten w (indices w)).Pairwise (· < ·) := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    simp only [indices, flatten, flatten_mapRows, List.pairwise_append, List.pairwise_map]
    refine ⟨?_, ?_, ?_⟩
    · refine ih.imp fun h => ?_
      exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, h⟩)
    · refine ih.imp fun h => ?_
      exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, h⟩)
    · intro x hx y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact Prod.Lex.toLex_lt_toLex.mpr (.inl (show false < true by decide))

private theorem label_values (w : ℕ) (x : Val (tree w a)) :
    (flatten w (label w x)).map Prod.snd = flatten w x := by
  have h (n : ℕ) (y : Val (tree n a)) (i : Val (tree n (word w))) :
      (flatten n (zipRows (c := row w a) (fun u v => (v, u)) n y i)).map Prod.snd =
        flatten n y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [flatten, zipRows, List.map_append, ih]
  exact h w x (indices w)

private abbrev priority [LinearOrder (Val a)] (d : Val a → Val (word s)) (w : ℕ) :
    LinearOrder (Val (row w a)) :=
  LinearOrder.lift' (fun z : Val (row w a) => toLex (d z.2, toLex z))
    (fun _ _ h => congrArg Prod.snd h)

private theorem stable_label [LinearOrder (Val a)] (d : Val a → Val (word s))
    (x : Val (tree w a)) (ys : List (Val (row w a)))
    (hp : ys.Perm (flatten w (label w x))) (hs : ys.Pairwise (priority d w).le) :
    Stable d (flatten w x) (ys.map Prod.snd) := by
  rw [← label_values w x]
  refine ⟨hp.map _, List.pairwise_map.mpr ?_, ?_⟩
  · refine hs.imp fun {i j} h => ?_
    rcases (Prod.Lex.toLex_le_toLex (x := (d i.2, toLex i)) (y := (d j.2, toLex j))).mp h with h | h
    · exact h.le
    · exact h.1.le
  · intro k
    let p : Val (row w a) → Bool := fun i => decide (d i.2 = k)
    have hi : (flatten w (label w x)).Pairwise (fun i j => i.1 < j.1) :=
      List.pairwise_map.mp (by rw [label_tags]; exact indices_sorted w)
    have hx : ((flatten w (label w x)).filter p).Pairwise (priority d w).le := by
      refine List.pairwise_filter.mpr (hi.imp fun {i j} h h₁ h₂ => ?_)
      exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨(of_decide_eq_true h₁).trans (of_decide_eq_true h₂).symm,
        Prod.Lex.toLex_le_toLex.mpr (.inl h)⟩)
    let _ := priority d w
    have he := List.Perm.eq_of_pairwise' (hs.filter p) hx (hp.filter p)
    rw [List.filter_map, List.filter_map]
    exact congrArg (List.map Prod.snd) he

variable {F : Type} [Field F] {W m c : ℕ}

theorem stable_net {digit : Val a → Val (word s)} (hd : DNet F a (word s) digit c)
    (hW : 1 + w + wd a + s ≤ W) (h : Net F (inputs w (word W)) .unit (tag F w (word W)) m) :
    ∃ f : Val (tree w a) → Val (tree w a),
      DNet F (tree w a) (tree w a) f (4 * m + 1000000 * 2 ^ w * (W + c)) ∧
      ∀ x, Stable digit (flatten w x) (flatten w (f x)) := by
  obtain ⟨encode, he, hi⟩ := Rewire.exists_of_width (wd_word (wd a)).symm
  let _ : LinearOrder (Val a) := LinearOrder.lift' encode hi
  have acmp : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) (100 * (wd a + 1)) :=
    (compare_lt F (wd a)).pre (he.par he)
  have cmp : letI := priority digit w
      letI : LT (Val (row w a)) := (priority digit w).toLT
      DNet F (.pair (row w a) (row w a)) .bit (fun x => decide (x.1 < x.2)) (800 * W + 2 * c) := by
    let _ : LinearOrder (Val (row w a)) :=
      @Prod.Lex.instLinearOrder _ _ (wordOrder w) inferInstance
    have key := ((DNet.snd F (word w) a).comp hd).pair (DNet.id F (row w a))
    have pos := lex_compare (compare_lt F w) acmp
    have all := (key.par key).comp (lex_compare (compare_lt F s) pos)
    exact all.mono (n := 800 * W + 2 * c) (by simp only [wd, wd_word]; omega)
  let _ := priority digit w
  have ha := tag_slices (b := row w a) (Batch.of_net h 1) 0
    (by simp only [wd, wd_word]; omega)
  have hs := sort_of_tag ha cmp
  have net := ((label_net F w a).comp ((hs.pre (.unit' _)).post (.unit _))).comp
    (mapRows_net (DNet.snd F (word w) a) w)
  refine ⟨_, net.mono ?_, ?_⟩
  · simp only [wd, wd_word]
    have hm := Nat.mul_le_mul_left (2 ^ w) hW
    ring_nf at hm ⊢
    omega
  · intro x
    rw [flatten_mapRows]
    exact stable_label digit x _ (sortTree_perm ..) (sortTree_sorted ..)

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

variable {α β : Type} {s : ℕ} (d : α → Val (word s))
    (key : β → Val (word (s + 1))) (load : β → List α)

def packSpec (b : β) : Prop :=
  ((key b).1 = true ↔ load b = []) ∧ ∀ x ∈ load b, key b = (false, d x)

private theorem filter_load (z : Val (word s)) (bs : List β)
    (hm : ∀ b ∈ bs, packSpec d key load b) :
    (bs.flatMap load).filter (fun x => d x = z) =
      (bs.filter (fun b => key b = (false, z))).flatMap load := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := (hm b (by simp)).2
    have he := ih (fun i hi => hm i (by simp [hi]))
    by_cases h : key b = (false, z)
    · have hs : (load b).filter (fun x => d x = z) = load b :=
        List.filter_eq_self.mpr fun x hx => by
          simp only [decide_eq_true_eq]
          exact congrArg Prod.snd ((hb x hx).symm.trans h)
      simp [h, he, hs]
    · have hs : (load b).filter (fun x => d x = z) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by
          simp only [decide_eq_true_eq]
          exact fun e => h (by rw [hb x hx, e])
      simp [h, he, hs]

private theorem unpack_order (xs : List β) (hm : ∀ b ∈ xs, packSpec d key load b)
    (hs : xs.Pairwise (fun b c => (wordOrder (s + 1)).le (key b) (key c))) :
    (xs.flatMap load).Pairwise (fun x y => d x ≤ d y) := by
  have transfer (b c : β) (hb : b ∈ xs) (hc : c ∈ xs)
      (he : (wordOrder (s + 1)).le (key b) (key c)) (x : α) (hx : x ∈ load b)
      (y : α) (hy : y ∈ load c) : d x ≤ d y := by
    rw [(hm b hb).2 x hx, (hm c hc).2 y hy] at he
    exact ((Prod.Lex.toLex_le_toLex.mp he).resolve_left (lt_irrefl false)).2
  apply List.pairwise_flatMap.mpr
  refine ⟨?_, hs.imp_of_mem (fun hb hc he => transfer _ _ hb hc he)⟩
  intro b hb
  exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ =>
    transfer _ _ hb hb ((wordOrder (s + 1)).le_refl _) _ (List.getElem_mem _) _ (List.getElem_mem _)

theorem sort_packs (xs ys zs : List β) (hm : ∀ b ∈ xs, packSpec d key load b)
    (hs : Stable (s := s + 1) key xs (ys ++ zs))
    (hcap : (xs.filter (fun b => !(load b).isEmpty)).length ≤ ys.length) :
    Stable d (xs.flatMap load) (ys.flatMap load) := by
  obtain ⟨hp, ho, hf⟩ := hs
  have ht : ∀ b ∈ ys ++ zs, packSpec d key load b := fun b hb => hm b (hp.subset hb)
  have hz : zs.flatMap load = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro z hz
    by_contra hload
    have hkey := (ht z (List.mem_append_right _ hz)).1
    have hz' : (key z).1 = false := Bool.eq_false_iff.mpr (mt hkey.mp hload)
    have hy : ys.filter (fun b => !(load b).isEmpty) = ys := by
      apply List.filter_eq_self.mpr
      intro y hy
      have hc := (List.pairwise_append.mp ho).2.2 y hy z hz
      have hx := (ht y (List.mem_append_left _ hy)).1
      have hl : load y ≠ [] := by
        intro e
        have := Prod.Lex.toLex_le_toLex.mp hc
        simp [hx.mpr e, hz'] at this
        exact (by decide : ¬ (true < false)) this
      simp [hl]
    have hp' := (hp.filter (fun b => !(load b).isEmpty)).length_eq
    rw [List.filter_append, hy, List.length_append] at hp'
    have hv : z ∈ zs.filter (fun b => !(load b).isEmpty) := by simp [hz, hload]
    have := List.length_pos_of_mem hv
    omega
  have he : (ys ++ zs).flatMap load = ys.flatMap load := by simp [hz]
  rw [← he]
  refine ⟨hp.flatMap (fun _ _ => .refl _), unpack_order d key load _ ht ho, fun z => ?_⟩
  rw [filter_load d key load z _ ht, filter_load d key load z _ hm, hf]

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

variable {a : Wire} {s : ℕ} (d : Val a → Val (word s))

abbrev pack (q : ℕ) (a : Wire) := tree q (slot a)

def content (q : ℕ) (x : Val (pack q a)) : List (Val a) :=
  real (flatten q x)

private def readDigit (k : Val (word (s + 1))) (x : Val (slot a)) : Val (word (s + 1)) :=
  if x.1 then k else (false, d x.2)

def packKey (q : ℕ) (x : Val (pack q a)) : Val (word (s + 1)) :=
  (flatten q x).foldl (readDigit d) (true, Lookup.zero s)

private theorem scan_key (xs : List (Val (slot a))) (k : Val (word (s + 1))) :
    (real xs = [] ∧ xs.foldl (readDigit d) k = k) ∨
      ∃ x ∈ real xs, xs.foldl (readDigit d) k = (false, d x) := by
  induction xs generalizing k with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons x xs ih =>
    rcases x with ⟨_ | _, x⟩
    · right
      change ∃ y ∈ x :: real xs, xs.foldl (readDigit d) (false, d x) = (false, d y)
      rcases ih (false, d x) with ⟨_, he⟩ | ⟨y, hy, he⟩
      · exact ⟨x, .head _, he⟩
      · exact ⟨y, .tail _ hy, he⟩
    · exact ih k

theorem packKey_spec (q : ℕ) (x : Val (pack q a)) (h : homogeneous d (content q x)) :
    packSpec d (packKey d q) (content q) x := by
  rcases scan_key d (flatten q x) (true, Lookup.zero s) with ⟨hx, he⟩ | ⟨y, hy, he⟩
  · simp [packSpec, packKey, he, content, hx]
  · have hk : packKey d q x = (false, d y) := he
    have hl : content q x ≠ [] := List.ne_nil_of_mem hy
    refine ⟨by simp [hk, hl], fun z hz => ?_⟩
    rw [hk, h _ hy _ hz]

variable {F : Type} [Field F] {d}

theorem packKey_net (hd : DNet F a (word s) d (100 * (1 + wd a + s))) (q : ℕ) :
    DNet F (pack q a) (word (s + 1)) (packKey d q) (1000 * 2 ^ q * (1 + wd a + s)) := by
  let k := word (s + 1)
  have old := DNet.fst F k (slot a)
  have slotNet := DNet.snd F k (slot a)
  have flag := slotNet.comp (DNet.fst F .bit a)
  have get := (slotNet.comp (DNet.snd F .bit a)).comp hd
  have key := ((Lookup.const_net F .bit false).par get).pre ((Rewire.unit' _).comp (.swap _ _))
  have step : DNet F (.pair k (slot a)) k (fun x => readDigit d x.1 x.2)
      (500 * (1 + wd a + s)) :=
    (((old.pair key).pair flag).comp (selectWord F (s + 1))).mono
      (by simp only [wd, k, wd_word]; omega)
  have start := Lookup.const_net F k (true, Lookup.zero s)
  have seed := (start.par (DNet.id F (pack q a))).pre ((Rewire.unit' _).comp (.swap _ _))
  apply (seed.comp (Lookup.fold_net F step q)).mono
  simp only [k, wd, wd_tree, wd_word]
  have h := Nat.one_le_pow q 2 (by decide)
  nlinarith [Nat.mul_le_mul_right s h]

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

variable {a : Wire} {s : ℕ}

def gather (q : ℕ) : (b : ℕ) → Val (tree (q + b) a) → Val (tree b (tree q a))
  | 0, x => x
  | b + 1, x => (gather q b x.1, gather q b x.2)

def scatter (q : ℕ) : (b : ℕ) → Val (tree b (tree q a)) → Val (tree (q + b) a)
  | 0, x => x
  | b + 1, x => (scatter q b x.1, scatter q b x.2)

theorem gather_wire (q b : ℕ) : Rewire (tree (q + b) a) (tree b (tree q a)) (gather q b) := by
  induction b with
  | zero => exact .id _
  | succ b ih => exact ih.par ih

theorem scatter_wire (q b : ℕ) : Rewire (tree b (tree q a)) (tree (q + b) a) (scatter q b) := by
  induction b with
  | zero => exact .id _
  | succ b ih => exact ih.par ih

theorem flatten_gather (q b : ℕ) (x : Val (tree (q + b) a)) :
    (flatten b (gather q b x)).flatMap (flatten q) = flatten (q + b) x := by
  induction b with
  | zero => simp [gather, flatten]
  | succ b ih =>
    change (flatten b (gather q b x.1) ++ flatten b (gather q b x.2)).flatMap (flatten q) = flatten (q + b) x.1 ++ flatten (q + b) x.2
    exact List.flatMap_append.trans (congrArg₂ (· ++ ·) (ih x.1) (ih x.2))

theorem scatter_content (q b : ℕ) (x : Val (tree b (pack q a))) :
    real (flatten (q + b) (scatter q b x)) = (flatten b x).flatMap (content q) := by
  induction b with
  | zero => simp [scatter, flatten, content]
  | succ b ih =>
    change real (flatten (q + b) (scatter q b x.1) ++ flatten (q + b) (scatter q b x.2)) =
      (flatten b x.1 ++ flatten b x.2).flatMap (content q)
    rw [real_append, List.flatMap_append, ih, ih]

structure Blocked (d : Val a → Val (word s)) (q k : ℕ)
    (xs : List (Val a)) (bs : List (Val (pack q a))) : Prop where
  homo : ∀ b ∈ bs, homogeneous d (content q b)
  bound : (bs.filter (fun b => !(content q b).isEmpty)).length * 2 ^ q ≤
    xs.length + 2 ^ k * ((2 ^ s + 1) * 2 ^ q)
  perm : (bs.flatMap (content q)).Perm xs
  keep : ∀ z, (bs.flatMap (content q)).filter (fun x => d x = z) = xs.filter (fun x => d x = z)

variable {q k : ℕ} {d : Val a → Val (word s)}

theorem Blocked.append {xs ys : List (Val a)} {bs cs : List (Val (pack q a))}
    (h : Blocked d q k xs bs) (g : Blocked d q k ys cs) :
    Blocked d q (k + 1) (xs ++ ys) (bs ++ cs) where
  homo b hb := (List.mem_append.mp hb).elim (h.homo b) (g.homo b)
  bound := by
    rw [List.filter_append, List.length_append, List.length_append, add_mul, pow_succ, mul_two, add_mul]
    exact (Nat.add_le_add h.bound g.bound).trans_eq (by omega)
  perm := by rw [List.flatMap_append]; exact h.perm.append g.perm
  keep z := by rw [List.flatMap_append, List.filter_append, List.filter_append, h.keep, g.keep]

theorem Blocked.finish {xs : List (Val a)} {bs cs es : List (Val (pack q a))}
    (h : Blocked d q k xs bs)
    (hg : Stable (packKey d q) bs (cs ++ es))
    (hc : xs.length + 2 ^ k * ((2 ^ s + 1) * 2 ^ q) ≤ cs.length * 2 ^ q) :
    Stable d xs (cs.flatMap (content q)) := by
  have hm := fun i hi => packKey_spec d q i (h.homo i hi)
  have hb := Nat.le_of_mul_le_mul_right (h.bound.trans hc) (pow_pos (by decide) q)
  obtain ⟨hp, ho, he⟩ := sort_packs d (packKey d q) (content q) bs cs es hm hg hb
  exact ⟨hp.trans h.perm, ho, fun z => (he z).trans (h.keep z)⟩

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

variable {F : Type} [Field F] {a : Wire} {s q b U x : ℕ} {d : Val a → Val (word s)}

private theorem filler_length (junk : Val a) (keys : List (Val (word s))) (P e : ℕ) :
    (filler junk keys P e).length = keys.length * P + e := by
  simp [filler, List.length_flatMap]

private theorem packs_content (bs : List (Val (pack q a))) :
    real (bs.map (flatten q)).flatten = bs.flatMap (content q) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.flatten_cons, real_append, ih, List.flatMap_cons, content]

private theorem blocked_of_packing (xs : List (Val (slot a))) (junk : Val a)
    (keys : List (Val (word s))) (hn : keys.Nodup) (ha : ∀ k, k ∈ keys) (hk : keys.length = 2 ^ s)
    (e : ℕ) (ys : List (Val (aug s a)))
    (hs : Stable (s := s + 1) Prod.fst (xs.map (decorate d) ++ filler junk keys (2 ^ q) e) ys)
    (bs : List (Val (pack q a))) (hf : bs.flatMap (flatten q) = ys.map Prod.snd) :
    Blocked d q 0 (real xs) bs := by
  have hl : ∀ b ∈ bs.map (flatten q), b.length = 2 ^ q := by
    intro b hb
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hb
    exact Tagged.length_flatten q z
  obtain ⟨hh, hb, ho⟩ := packing d xs junk keys hn ha (2 ^ q) e (by positivity) ys hs
    (bs.map (flatten (a := slot a) q)) hl hf
  rw [packs_content] at ho
  refine ⟨fun z hz => hh _ (List.mem_map.mpr ⟨z, hz, rfl⟩), ?_, ho.1, ho.2.2⟩
  simpa only [List.filter_map, List.length_map, Function.comp_def, live, content, hk, pow_zero,
    one_mul] using hb

theorem local_net (hd : DNet F a (word s) d (100 * (1 + wd a + s)))
    (hb : s + 2 ≤ b) (hU : 6 + q + b + wd a + 2 * s ≤ U) (hT : Tag F (q + b + 1) U x) :
    ∃ f, DNet F (tree (q + b) (slot a)) (tree (b + 1) (pack q a)) f
      (4 * x + 10000000 * 2 ^ (q + b + 1) * U) ∧
      ∀ y, Blocked d q 0 (real (flatten (q + b) y)) (flatten (b + 1) (f y)) := by
  obtain ⟨z, hn, ha, _⟩ := Lookup.ordered_keys (word s)
  let keys := flatten (wd (word s)) z
  have hk : keys.length = 2 ^ s := by simp [keys, Tagged.length_flatten]
  let junk := (bits a).symm (fun _ => false)
  let e := 2 ^ (q + b) - 2 ^ s * 2 ^ q
  have hlen : (filler junk keys (2 ^ q) e).length = 2 ^ (q + b) := by
    rw [filler_length, hk, Nat.add_sub_of_le]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨pad, hp⟩ := Lookup.as_tree (a := aug s a) (q + b) _ hlen
  have hx : DNet F (slot a) (aug s a) (decorate d) (200 * U) :=
    (((DNet.id F .bit).par hd).pair (DNet.id F (slot a))).mono (by simp only [wd]; omega)
  have prepared := ((Tagged.mapRows_net hx (q + b)).par (Tagged.literal_net F _ pad)).pre (.unit' _)
  obtain ⟨sort, hsort, ok⟩ := stable_net (s := s + 1) (DNet.fst F (word (s + 1)) (slot a))
    (by simp only [wd, wd_word]; omega) hT
  have proj := Tagged.mapRows_net (DNet.snd F (word (s + 1)) (slot a)) (q + b + 1)
  have net := ((prepared.comp hsort).comp proj).post (gather_wire q (b + 1))
  refine ⟨_, net.mono ?_, fun y => ?_⟩
  · simp only [wd_tree, wd, wd_word, pow_succ]
    have he := Nat.mul_le_mul_left (2 ^ (q + b)) hU
    ring_nf at he ⊢
    omega
  · have hs := ok (Tagged.mapRows (a := slot a) (b := aug s a) (decorate d) (q + b) y, pad)
    change Stable (s := s + 1) Prod.fst
      (flatten (q + b) (Tagged.mapRows (a := slot a) (b := aug s a) (decorate d) (q + b) y) ++
        flatten (q + b) pad) _ at hs
    rw [Tagged.flatten_mapRows, hp] at hs
    apply blocked_of_packing _ junk keys hn ha hk e _ hs
    rw [flatten_gather]
    exact Tagged.flatten_mapRows (a := aug s a) (b := slot a) Prod.snd (q + b + 1) _

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

def passCost (q b k U V x y : ℕ) : ℕ :=
  2 ^ k * (4 * x + 10000000 * 2 ^ (q + b + 1) * U) + (4 * y + 2000000000 * 2 ^ (b + k + 1) * V)

def budget (w s q b k U V x y : ℕ) : ℕ :=
  (2 * w / s + 1) * passCost q b k U V x y + 200000 * 2 ^ w * (w + 1)

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

private theorem blocks_net {F : Type} [Field F] {a : Wire} {q b s m : ℕ}
    {d : Val a → Val (word s)} (k : ℕ)
    (h : ∃ f, DNet F (tree (q + b) (slot a)) (tree (b + 1) (pack q a)) f m ∧
      ∀ y, Blocked d q 0 (real (flatten (q + b) y)) (flatten (b + 1) (f y))) :
    ∃ f, DNet F (tree (q + (b + k)) (slot a)) (tree (b + k + 1) (pack q a)) f (2 ^ k * m) ∧
      ∀ y, Blocked d q k (real (flatten (q + (b + k)) y)) (flatten (b + k + 1) (f y)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨f, hf, he⟩ := ih
    rw [pow_succ, mul_two, add_mul]
    refine ⟨fun y => (f y.1, f y.2), hf.par hf, fun y => ?_⟩
    change Blocked _ _ _ (real (flatten (q + (b + k)) y.1 ++ flatten (q + (b + k)) y.2))
      (flatten (b + k + 1) (f y.1) ++ flatten (b + k + 1) (f y.2))
    rw [real_append]
    exact (he y.1).append (he y.2)

private theorem capacity {s q b k n : ℕ} (hb : s + 2 ≤ b) (hn : 2 * n ≤ 2 ^ (q + (b + k))) :
    n + 2 ^ k * ((2 ^ s + 1) * 2 ^ q) ≤ 2 ^ (b + k) * 2 ^ q := by
  have h : 2 * (2 ^ s + 1) ≤ 2 ^ b := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    have := (pow_pos (by decide : 0 < 2) s)
    rw [pow_add] at *
    omega
  have h' := Nat.mul_le_mul_right (2 ^ k * 2 ^ q) h
  simp only [pow_add] at hn ⊢
  ring_nf at hn h' ⊢
  omega

private theorem finish_net {F : Type} [Field F] {a : Wire} {q b k s V y : ℕ}
    {d : Val a → Val (word s)} (hd : DNet F a (word s) d (100 * (1 + wd a + s)))
    (hV : (4 + b + k + s + wd a) * 2 ^ q ≤ V) (hT : Tag F (b + k + 1) V y) (hb : s + 2 ≤ b) :
    ∃ f, DNet F (tree (b + k + 1) (pack q a)) (tree (q + (b + k)) (slot a)) f
        (4 * y + 2000000000 * 2 ^ (b + k + 1) * V) ∧
      ∀ z xs, 2 * xs.length ≤ 2 ^ (q + (b + k)) → Blocked d q k xs (flatten (b + k + 1) z) →
        Stable d xs (real (flatten (q + (b + k)) (f z))) := by
  have hw : 1 + (b + k + 1) + wd (pack q a) + (s + 1) ≤ V := by
    have h := Nat.mul_le_mul_left (3 + b + k + s) (Nat.one_le_pow q 2 (by decide))
    simp only [wd_tree, wd]
    nlinarith only [hV, h]
  obtain ⟨f, hf, he⟩ := stable_net (packKey_net hd q) hw hT
  let half := tree (b + k) (pack q a)
  have net := ((hf.comp (DNet.fst F half half)).post (scatter_wire q (b + k)))
  refine ⟨_, net.mono ?_, fun z xs hn hz => ?_⟩
  · have h := Nat.mul_le_mul_left (2 ^ (b + k + 1)) hV
    simp only [wd, wd_tree, half, pow_succ] at h ⊢
    ring_nf at h ⊢
    omega
  · rw [scatter_content]
    exact hz.finish (es := flatten (b + k) (f z).2) (he z)
      (by rw [Tagged.length_flatten]; exact capacity hb hn)

theorem one_pass (F : Type) [Field F] (w s q b k U V x y : ℕ)
    (_hs : 1 ≤ s) (hb : s + 2 ≤ b) (he : q + (b + k) = w + 2)
    (hU : 10 * (w + 2) ≤ U) (hV : 10 * (w + 2) * 2 ^ q ≤ V)
    (h1 : Tag F (q + b + 1) U x) (h2 : Tag F (b + k + 1) V y)
    (a : Wire) (ha : wd a ≤ 2 * w + 1) (d : Val a → Val (word s))
    (hd : DNet F a (word s) d (100 * (1 + wd a + s))) :
    ∃ f, DNet F (tree (w + 2) (slot a)) (tree (w + 2) (slot a)) f (passCost q b k U V x y) ∧
      ∀ z, 2 * (real (flatten (w + 2) z)).length ≤ 2 ^ (w + 2) →
        Stable d (real (flatten (w + 2) z)) (real (flatten (w + 2) (f z))) := by
  rw [← he]
  have hu : 6 + q + b + wd a + 2 * s ≤ U := by omega
  have hv : (4 + b + k + s + wd a) * 2 ^ q ≤ V :=
    (Nat.mul_le_mul_right _ (by omega)).trans hV
  obtain ⟨f, hf, ef⟩ := blocks_net k (local_net hd hb hu h1)
  obtain ⟨g, hg, eg⟩ := finish_net hd hv h2 hb
  exact ⟨_, hf.comp hg, fun z hz => eg (f z) _ hz (ef z)⟩

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

theorem tag_exists (F : Type) [Field F] (w : ℕ) : ∃ v, Tag F w w v := by
  obtain ⟨v, hv, _⟩ := Net.dense _ _ (Tagged.tag F w (word w))
  exact ⟨v, hv⟩

theorem budget_net (F : Type) [Field F] (w s q b k U V x y : ℕ)
    (hs : 1 ≤ s) (hb : s + 2 ≤ b) (he : q + (b + k) = w + 2)
    (hU : 10 * (w + 2) ≤ U) (hV : 10 * (w + 2) * 2 ^ q ≤ V)
    (h1 : Tag F (q + b + 1) U x) (h2 : Tag F (b + k + 1) V y) :
    ∃ v ≤ budget w s q b k U V x y, Tag F w w v := by
  have one := one_pass F w s q b k U V x y hs hb he hU hV h1 h2
  let a := word (2 * w + 1)
  have ha : wd a = 2 * w + 1 := wd_word _
  obtain ⟨f, hf, hsort⟩ := radix F a (w + 2) s _ hs (one a ha.le)
    (show 2 * w ≤ wd a by omega) Prod.snd (DNet.snd F .bit (word (2 * w)))
  obtain ⟨v, hv, net⟩ := tag_of_sort hf (fun z hz =>
    hsort z (show 2 * (real (flatten (w + 2) z)).length ≤ 2 ^ (w + 2) by rw [pow_succ]; omega))
  refine ⟨v, hv.trans ?_, net⟩
  rw [ha, budget, pow_add]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Radix
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix
open Filter

private theorem scales {t : ℝ} (ht : 0 < t) (ht' : t < 1) (B : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∃ s : ℕ, 3 ≤ s ∧ 2 * s ≤ w ∧
      (s : ℝ) ≤ (w : ℝ) ^ t ∧ (w : ℝ) ^ t ≤ 2 * s ∧ w ^ B ≤ 2 ^ s := by
  have hn : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr := (tendsto_rpow_atTop ht).comp hn
  have he := isLittleO_rpow_exp_pos_mul_atTop ((B : ℝ) / t)
    (by positivity : 0 < Real.log 2 / 2)
  filter_upwards [eventually_ge_atTop 1, hr.eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (sub_pos.mpr ht')).comp hn).eventually_ge_atTop 2,
    hr.eventually he.eventuallyLE] with w hw hl hu hx
  change 4 ≤ (w : ℝ) ^ t at hl
  change 2 ≤ (w : ℝ) ^ (1 - t) at hu
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  let s := ⌊(w : ℝ) ^ t⌋₊
  have hs : (s : ℝ) ≤ (w : ℝ) ^ t := Nat.floor_le (by positivity)
  have hh : (w : ℝ) ^ t < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  have htwo : (w : ℝ) ^ t ≤ 2 * s := by linarith
  refine ⟨s, by exact_mod_cast (show 3 ≤ (s : ℝ) by linarith), ?_, hs, htwo, ?_⟩
  · have h : 2 * (s : ℝ) ≤ w := calc
      _ ≤ (w : ℝ) ^ (1 - t) * (w : ℝ) ^ t := mul_le_mul hu hs (by positivity) (by positivity)
      _ = w := by rw [← Real.rpow_add hw', sub_add_cancel, Real.rpow_one]
    exact_mod_cast h
  · have h : (w : ℝ) ^ B ≤ (2 : ℝ) ^ s := calc
      _ = ((w : ℝ) ^ t) ^ ((B : ℝ) / t) := by
        rw [← Real.rpow_mul hw'.le, mul_div_cancel₀ _ ht.ne', Real.rpow_natCast]
      _ ≤ Real.exp (Real.log 2 / 2 * (w : ℝ) ^ t) := by
        simpa only [Function.comp_apply, Real.norm_of_nonneg
          (by positivity : 0 ≤ ((w : ℝ) ^ t) ^ ((B : ℝ) / t)),
          Real.norm_of_nonneg (Real.exp_nonneg _)] using hx
      _ ≤ Real.exp (s * Real.log 2) := Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ Real.log 2)])
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    exact_mod_cast h

private theorem local_width {s w A : ℕ} {t : ℝ}
    (ht : t * (A : ℝ) = 1) (hs : 3 ≤ s) (hu : (s : ℝ) ≤ (w : ℝ) ^ t) :
    (s + (s + 2) + 1) ^ A ≤ 3 ^ A * w ∧
      ((s + (s + 2) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ 3 * (w : ℝ) ^ (t / 2) := by
  have hl : ((s + (s + 2) + 1 : ℕ) : ℝ) ≤ 3 * (w : ℝ) ^ t := by
    have : (3 : ℝ) ≤ s := by exact_mod_cast hs
    push_cast
    linarith
  constructor
  · have hh := pow_le_pow_left₀ (by positivity) hl A
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ht, Real.rpow_one] at hh
    exact_mod_cast hh
  · calc
      _ ≤ (3 * (w : ℝ) ^ t) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hl (by norm_num)
      _ = (3 : ℝ) ^ (1 / 2 : ℝ) * (w : ℝ) ^ (t / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)

private theorem pass_bound {q b k w U x y : ℕ} {L : ℝ} (he : q + (b + k) = w + 2)
    (hL : 1 ≤ L) (hx : (x : ℝ) ≤ L * (2 : ℝ) ^ (q + b + 1) * U)
    (hy : (y : ℝ) ≤ L * (2 : ℝ) ^ (b + k + 1) * ((U : ℝ) * 2 ^ q)) :
    (passCost q b k U (U * 2 ^ q) x y : ℝ) ≤ 20000000000 * L * (2 : ℝ) ^ w * U := by
  have h₁ : (2 : ℝ) ^ k * 2 ^ (q + b + 1) = 8 * 2 ^ w := by
    rw [← pow_add, show k + (q + b + 1) = 3 + w by omega, pow_add]; norm_num
  have h₂ : (2 : ℝ) ^ (b + k + 1) * 2 ^ q = 8 * 2 ^ w := by
    rw [← pow_add, show b + k + 1 + q = 3 + w by omega, pow_add]; norm_num
  unfold passCost
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ k * (4 * (L * 2 ^ (q + b + 1) * U) + 10000000 * 2 ^ (q + b + 1) * U) +
        (4 * (L * 2 ^ (b + k + 1) * (U * 2 ^ q)) + 2000000000 * 2 ^ (b + k + 1) * (U * 2 ^ q)) := by gcongr
    _ = (2 ^ k * 2 ^ (q + b + 1)) * (4 * L + 10000000) * U +
        (2 ^ (b + k + 1) * 2 ^ q) * (4 * L + 2000000000) * U := by ring
    _ = 8 * (8 * L + 2010000000) * (2 : ℝ) ^ w * U := by rw [h₁, h₂]; ring
    _ ≤ _ := by
      have : 8 * (8 * L + 2010000000) ≤ 20000000000 * L := by linarith
      gcongr

private theorem budget_bound {w s q b k U V x y : ℕ} {D t : ℝ}
    (hw : 1 ≤ w) (ht : t < 1) (hs : (w : ℝ) ^ t ≤ 2 * s)
    (hp : (passCost q b k U V x y : ℝ) ≤ D * (2 : ℝ) ^ w * w * (w : ℝ) ^ (t / 2)) :
    (budget w s q b k U V x y : ℝ) ≤ (5 * D + 400000) * (2 : ℝ) ^ w * (w : ℝ) ^ (2 - t / 2) := by
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast hw
  have hw0 : 0 < (w : ℝ) := zero_lt_one.trans_le hw'
  have hdiv : ((2 * w / s : ℕ) : ℝ) * s ≤ 2 * w := by exact_mod_cast Nat.div_mul_le_self (2 * w) s
  have hcnt : ((2 * w / s + 1 : ℕ) : ℝ) ≤ 5 * (w : ℝ) ^ (1 - t) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hw0 t)
    rw [mul_assoc, ← Real.rpow_add hw0, sub_add_cancel, Real.rpow_one, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (2 * w / s)),
      Real.rpow_le_self_of_one_le hw' ht.le]
  have hsum : (w : ℝ) ^ (1 - t) * w * (w : ℝ) ^ (t / 2) = (w : ℝ) ^ (2 - t / 2) := by
    rw [show (2 : ℝ) - t / 2 = (1 - t + 1) + t / 2 by ring, Real.rpow_add hw0, Real.rpow_add hw0, Real.rpow_one]
  have hl : (w : ℝ) + 1 ≤ 2 * (w : ℝ) ^ (2 - t / 2) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hw' (show 1 ≤ 2 - t / 2 by linarith)
    rw [Real.rpow_one] at hh
    linarith
  unfold budget
  rw [Nat.cast_add, Nat.cast_mul]
  calc
    _ ≤ 5 * (w : ℝ) ^ (1 - t) * (D * (2 : ℝ) ^ w * w * (w : ℝ) ^ (t / 2)) +
        200000 * (2 : ℝ) ^ w * (2 * (w : ℝ) ^ (2 - t / 2)) := by
      apply add_le_add (mul_le_mul hcnt hp (by positivity) (by positivity))
      push_cast
      gcongr
    _ = _ := by rw [← hsum]; ring

private theorem extend_bound {F : Type} [Field F] {C p : ℝ} (hp : 0 ≤ p)
    (h : ∀ᶠ w : ℕ in atTop, ∃ v, Tag F w w v ∧ (v : ℝ) ≤ C * (2 : ℝ) ^ w * (w : ℝ) ^ p) :
    Lookup.ShortTag F p := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  choose v hv using tag_exists F
  let D := max C (∑ i ∈ Finset.range N, (v i : ℝ))
  refine ⟨D, fun w hw => ?_⟩
  by_cases h : N ≤ w
  · obtain ⟨m, hm, hm'⟩ := hN w h
    exact ⟨m, hm, hm'.trans (by gcongr; exact le_max_left _ _)⟩
  have hh : (v w : ℝ) ≤ D :=
    (Finset.single_le_sum (f := fun i => (v i : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (lt_of_not_ge h))).trans (le_max_right _ _)
  refine ⟨_, hv w, ?_⟩
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans hh
  calc
    (v w : ℝ) ≤ D * 1 * 1 := by simpa using hh
    _ ≤ D * (2 : ℝ) ^ w * (w : ℝ) ^ p :=
      mul_le_mul (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hD)
        (Real.one_le_rpow (by exact_mod_cast hw) hp) (by norm_num) (by positivity)

theorem short_of_wide {F : Type} [Field F]
    (wide : WideTag F) : ∃ p : ℝ, 1 < p ∧ p < 2 ∧ Lookup.ShortTag F p := by
  obtain ⟨A, hA, C, hC⟩ := wide (1 / 2) (by norm_num)
  have hA' : 1 < (A : ℝ) := by exact_mod_cast hA
  let t := 1 / (A : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by linarith)).mpr hA'
  have htA : t * (A : ℝ) = 1 := div_mul_cancel₀ _ (by linarith)
  obtain ⟨B, _, E, hE⟩ := wide (t / 2) (by linarith)
  let D := max 1 (max C E)
  have hD : 1 ≤ D := le_max_left _ _
  have hCD : C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hED : E ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  let T : ℕ := 30 * 3 ^ A
  let R : ℝ := 20000000000 * 3 * D * T
  refine ⟨2 - t / 2, by linarith, by linarith, ?_⟩
  apply extend_bound (C := 5 * R + 400000) (by linarith)
  filter_upwards [scales ht ht' B] with w h
  obtain ⟨s, hs, hs2, hsu, hsl, hexp⟩ := h
  let b := s + 2
  let k := w - 2 * s
  let U := T * w
  have he : s + (b + k) = w + 2 := by omega
  have hg : b + k + 1 ≤ w := by omega
  have hw : 1 ≤ w := by omega
  have hU : 10 * (w + 2) ≤ U := calc
    _ ≤ 30 * w := by omega
    _ ≤ (30 * 3 ^ A) * w := Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right 30 (by positivity))
  obtain ⟨hwidth, hlocal⟩ := local_width htA hs hsu
  obtain ⟨x, hx, hx'⟩ := hC (s + b + 1) U (by omega)
    (hwidth.trans (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_left _ (by decide))))
  obtain ⟨y, hy, hy'⟩ := hE (b + k + 1) (U * 2 ^ s) (by omega)
    ((Nat.pow_le_pow_left hg B).trans (hexp.trans (Nat.le_mul_of_pos_left _ (by omega))))
  obtain ⟨v, hv, hv'⟩ := budget_net F w s s b k U (U * 2 ^ s) x y (by omega) le_rfl he hU
    (Nat.mul_le_mul_right _ hU) hx hy
  refine ⟨v, hv', (Nat.cast_le.mpr hv).trans (budget_bound hw ht' hsl ?_)⟩
  have hρ : 1 ≤ (w : ℝ) ^ (t / 2) := Real.one_le_rpow (by exact_mod_cast hw) (by linarith)
  have hglobal : ((b + k + 1 : ℕ) : ℝ) ^ (t / 2) ≤ 3 * (w : ℝ) ^ (t / 2) := by
    have hh : ((b + k + 1 : ℕ) : ℝ) ^ (t / 2) ≤ (w : ℝ) ^ (t / 2) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hg) (by linarith)
    linarith
  let L := 3 * D * (w : ℝ) ^ (t / 2)
  have hL : 1 ≤ L := by unfold L; nlinarith
  have hx'' : (x : ℝ) ≤ L * (2 : ℝ) ^ (s + b + 1) * U := calc
    _ ≤ _ := hx'
    _ ≤ D * (2 : ℝ) ^ (s + b + 1) * U * (3 * (w : ℝ) ^ (t / 2)) := by gcongr
    _ = _ := by unfold L; ring
  have hy'' : (y : ℝ) ≤ L * (2 : ℝ) ^ (b + k + 1) * ((U : ℝ) * 2 ^ s) := calc
    _ ≤ _ := hy'
    _ ≤ D * (2 : ℝ) ^ (b + k + 1) * (U * 2 ^ s : ℕ) * (3 * (w : ℝ) ^ (t / 2)) := by gcongr
    _ = _ := by unfold L; push_cast; ring
  refine (pass_bound he hL hx'' hy'').trans_eq ?_
  unfold L U R
  rw [Nat.cast_mul]
  ring

end OAI.LinearAlgebra.MatrixExponent.Radix
end
