import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book078
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Diagonal
variable {N l r : ℕ}

def value (y : Pin N l l r → Bool) (u : Fin (3 * r)) : Machine.Ports N l l → Bool :=
  Sum.elim (Pin.literal y u) (Sum.elim (Pin.broadcast y) (Links.view u (Pin.link y)))

def number (k : Kind r) (u : Fin (3 * r)) : Option (Fin (3 * r)) :=
  match k with
  | .empty => none
  | .literal => some u
  | .broadcast => some ⟨0, u.pos⟩
  | .link a => if u = a - u then none else some (min u (a - u))

private theorem match_of_address (e : Links.Slot (3 * r) N) (h : Fin (N / 4))
    (he : Links.address e = h) : kind (r := r) (l := l) (some (.inr (.inr h))) =
      .link (e.1.val.1 + e.1.val.2) := by
  subst h
  let k := finProdFinEquiv (e.1.val.1 + e.1.val.2, e.2)
  have hp : (Links.address e).val < 3 * r * (N / (4 * (3 * r))) := k.isLt
  have hk : (⟨(Links.address e).val, hp⟩ : Fin _) = k := rfl
  simp [kind, hp, hk, k]

private theorem covered (u : Fin (3 * r)) (e : Links.Slot (3 * r) N) (he : Links.sees u e.1) :
    number (kind (l := l) (some (.inr (.inr (Links.address e))))) u = some e.1.val.1 := by
  let _ : NeZero (3 * r) := ⟨u.pos.ne'⟩
  rw [match_of_address e _ rfl]
  have h := e.1.property
  rcases he with rfl | rfl <;> simp [number, h.ne, h.ne', min_eq_left h.le, min_eq_right h.le]

private theorem has_position (u j : Fin (3 * r)) (p : Fin (N / 4))
    (he : number (kind (l := l) (some (.inr (.inr p)))) u = some j) :
    ∃ e : Links.Slot (3 * r) N, Links.sees u e.1 ∧ Links.address e = p ∧ e.1.val.1 = j := by
  let _ : NeZero (3 * r) := ⟨u.pos.ne'⟩
  by_cases hp : p.val < 3 * r * (N / (4 * (3 * r)))
  swap; · simp [kind, hp, number] at he
  let z := finProdFinEquiv.symm (⟨p.val, hp⟩ : Fin (3 * r * (N / (4 * (3 * r)))))
  let v := z.1 - u
  simp only [kind, dite_eq_left hp, number] at he
  change (if u = v then none else some (min u v)) = some j at he
  have hn : u ≠ v := by intro h; rw [ite_eq_left h] at he; contradiction
  rw [ite_eq_right hn, Option.some.injEq] at he
  have hi : min u v < max u v := by grind
  let e : Links.Slot (3 * r) N := (⟨(min u v, max u v), hi⟩, z.2)
  refine ⟨e, ?_, Fin.ext ?_, he⟩
  · change u = min u v ∨ u = max u v
    grind
  · change (finProdFinEquiv (min u v + max u v, z.2)).val = p.val
    rw [min_add_max, show u + v = z.1 by simp [v]]
    exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)

theorem number_spec (y : Pin N l l r → Bool) (u : Fin (3 * r)) (p : Machine.Ports N l l) :
    match number (kind (some p)) u with
    | none => value y u p = false
    | some j => ∃ q, prior p j = some q ∧ value y u p = y q := by
  rcases p with k | k | k
  · exact ⟨.inl (u, k), rfl, rfl⟩
  · exact ⟨.inr (.inl k), rfl, rfl⟩
  · cases he : number (kind (l := l) (some (.inr (.inr k)))) u with
    | some j =>
      obtain ⟨e, hu, rfl, rfl⟩ := has_position u j k he
      exact ⟨.inr (.inr e), prior_old (l := l) (.inr (.inr e)) _ rfl, Links.view_address u (Pin.link y) e hu⟩
    | none =>
      have hh : ¬∃ s : {s : Links.Slot (3 * r) N // Links.sees u s.1}, Links.address s.val = k := by
        rintro ⟨s, rfl⟩
        rw [covered u s.val s.property] at he
        contradiction
      change Links.view u (Pin.link y) k = false
      exact Function.extend_apply' (fun s => Pin.link y s.val) (fun _ => false) _ hh

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Controller Diagonal Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n} (hw : Limits A N r (B * P.count) w)
  (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w) (hb : 100 * N ≤ 2 ^ w)
  [NeZero r] [NeZero (3 * r)] [NeZero (N / 4)] [LinearOrder (Name n r)]
  (idx : Name n r ↪ Coloring.B w) (cell : Coloring.B w → Domain N l r)

include hw hi hb idx in
theorem packed_pins :
    packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => (decode s (cell j)).isSome.toNat) 512 ∧
    packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => (shared s (cell j)).toNat) 512 ∧
    packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => (expected C s (cell j)).toNat) 512 := by
  let k (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j := query s (cell j)
  let off (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j := placeInClass P.colors (cellPort s (cell j))
  have hk := packed_query (i := i) C hw hi hb cell idx
  have ho := packed_port (i := i) C hw hi hb cell (placeInClass P.colors)
  have hget := C.packed_get hw hi k idx off hk (ho.mono (by decide))
  have hstatus : packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => status s (cell j)) 188 :=
    C.packed_pair hw hi k idx hk state
  have hm := packed_mark (i := i) C hw hi hb cell
  have hw' : 12 ≤ 2 ^ w := by have := hw.large; have := Nat.lt_two_pow_self (n := w); omega
  have hmark (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j : mark s (cell j) < 4 := by
    unfold mark
    rw [mode_spec]
    split
    · decide
    · unfold tag; split <;> decide
  have hstate (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j : status s (cell j) < 3 := by
    simp only [status, state]
    split_ifs <;> decide
  have H := packed.binary activity (m := 4) (n := 3) hw' hm hstatus hmark hstate
  have val (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j : activity (mark s (cell j)) (status s (cell j)) < 3 := by
    rw [activity_eq]
    split_ifs <;> decide
  have hfit : fits (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => activity (mark s (cell j)) (status s (cell j))) :=
    fun s j => (val s j).trans_le (by omega)
  have hs (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j : (decode s (cell j)).isSome = false → shared s (cell j) = false := by
    unfold shared
    cases decode s (cell j) <;> simp
  refine ⟨?_, ?_, ?_⟩
  · convert (H.unary hfit (fun k => if k = 0 then 0 else 1)).mono (n := 512) (by decide) using 1
    funext s j
    rw [activity_eq]
    cases (decode s (cell j)).isSome <;> cases shared s (cell j) <;> rfl
  · convert (H.unary hfit (fun k => if k = 2 then 1 else 0)).mono (n := 512) (by decide) using 1
    funext s j
    rw [activity_eq]
    cases he : (decode s (cell j)).isSome
    · rw [hs s j he]; rfl
    · cases shared s (cell j) <;> rfl
  · have hl := packed.binary (fun k x => if k = 2 then x else 0) (m := 3) (n := 2)
      (by omega) H hget val (fun s j => by cases get w s (k s j) (off s j) <;> decide)
    convert hl.mono (n := 512) (by decide) using 1
    funext s j
    rw [expected_eq s C hw.bits, activity_eq]
    cases he : (decode s (cell j)).isSome
    · rw [hs s j he]; rfl
    · cases shared s (cell j) <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.SlotKey
open Diagonal Controller Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}

def edge (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (t : (SlotKey.Domain n r (B * P.count) h)) : Edge P B := .inr (.inl (expand hn i (workerAt s) t))

def active (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (t : (SlotKey.Domain n r (B * P.count) h)) := decide (incident s (edge s t))

def shared (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (t : (SlotKey.Domain n r (B * P.count) h)) := decide (incident s (edge s t) ∧ source s (edge s t) ≠ target s (edge s t))

variable [LinearOrder (Name n r)] [NeZero (N / 4)] [NeZero (3 * r)]

def expected (w : ℕ) (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (t : (SlotKey.Domain n r (B * P.count) h)) : Bool :=
  Controller.get w s (Controller.key P B (edge s t)) (t.2.2.val + h * t.2.1.val)

omit [NeZero (3 * r)] in
theorem expected_eq (hw : N ≤ 2 ^ w) (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (t : (SlotKey.Domain n r (B * P.count) h)) (hs : shared s t = true) :
    expected w s t = C.numberInOrder.physicalBit s (edge s t) 0 := by
  obtain ⟨hi, hn⟩ := of_decide_eq_true hs
  have he : width s (edge s t) = 1 := rfl
  have hf : source s (edge s t) ≠ target s (edge s t) ∧ incident s (edge s t) ∧ 0 < width s (edge s t) :=
    ⟨hn, hi, he.ge⟩
  rw [physicalBit, dite_eq_left hf, C.get_eq hw]
  simp only [he, mul_one, add_zero]
  rfl

theorem packed_slots (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w) (hc : 3 * r * Fintype.card (Name n r) ≤ 2 ^ w)
    (idx : Name n r ↪ Coloring.B w) (cell : Coloring.B w → (SlotKey.Domain n r (B * P.count) h)) :
    packed (U := raw _) F (C.input (i := i)) (fun s j => (active s (cell j)).toNat) 129 ∧
    packed (U := raw _) F (C.input (i := i)) (fun s j => (shared s (cell j)).toNat) 129 ∧
    packed (U := raw _) F (C.input (i := i)) (fun s j => (expected w s (cell j)).toNat) (37 + 250) := by
  let keys (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (j : Coloring.B w) := Controller.key P B (edge s (cell j))
  have hsize : 3 * r * Fintype.card (Fin (count n r)) ≤ 2 ^ w := by
    apply le_trans _ hc
    apply Nat.mul_le_mul_left
    rw [Fintype.card_fin]
    refine (Nat.div_le_self _ _).trans ?_
    exact Fintype.card_le_of_injective (fun k : SlotKey n r => (Sum.inr (.inl k) : Name n r))
      (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
  have hk : packed (U := raw _) F (C.input (i := i)) (fun s j => (idx (keys s j)).val) 37 :=
    C.workerTable hw hi (fun j => (cell j).1) hsize
      (fun u t => (idx (.inr (.inl (enumerate hn i ((Worker.index r).symm u) t).val))).val)
  have ht := C.packed_pair hw hi keys idx hk
  have ha := ht (fun u x y => (decide (x = u ∨ y = u)).toNat)
  have hs := ht (fun u x y => (decide ((x = u ∨ y = u) ∧ x ≠ y)).toNat)
  simp only [keys, ends_eq] at ha hs
  refine ⟨ha, hs, ?_⟩
  have he := packed.const (U := raw _) F (C.input (i := i)) (fun j => (cell j).2.2.val + h * (cell j).2.1.val)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  exact C.packed_get hw hi keys idx _ hk (he.mono (by decide))

end OAI.LinearAlgebra.MatrixExponent.Processor.SlotKey
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Diagonal Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w k : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}

abbrev Guess (P : Format N l d n r h) (B : ℕ) :=
  PinIndex.Domain N l r ⊕ SlotKey.Domain n r (B * P.count) h

abbrev XIn (P : Format N l d n r h) (B : ℕ) := Machine.Ports N l l ⊕ Guess P B

abbrev WithGuess (P : Format N l d n r h) (A : Expansion F n h) (hn : 2 ≤ n)
    (M : Bank (Fin n)) (B : ℕ) (i : Fin n) :=
  Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i × (Guess P B → Bool)

def tapeIn (z : WithGuess P A hn M B i) : XIn P B → Bool := Sum.elim (C.input z.1) z.2

theorem lift (hx : Fintype.card (XIn P B) ≤ 2 ^ w) {f : Array (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) w}
    (hf : packed (U := raw _) F C.input f k) :
    packed (U := raw _) F C.tapeIn (fun z => f z.1) (k + 2) :=
  hf.lift C.tapeIn Prod.fst Sum.inl hx (fun _ => rfl)

def collect (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (p : {e : Pin N l l r // incident s (.inl e)} ↪ PinIndex.Domain N l r) :
    LocalBit s ↪ Guess P B :=
  Equiv.subtypeSum.toEmbedding.trans (p.sumMap (SlotKey.encode s))

abbrev gather (hfa : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N) (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) : LocalBit s ↪ Guess P B :=
  collect s (PinIndex.encode hfa s)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal Finset

variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}

variable (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)
  (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

def used : Guess P B → Bool := Sum.elim (fun j => (PinIndex.decode s j).isSome) (SlotKey.active s)

def sent : Guess P B → Bool := Sum.elim (PinIndex.shared s) (SlotKey.shared s)

omit [Fintype F] in
theorem used_iff (j : Guess P B) : used s j = true ↔ ∃ e, gather hf s e = j := by
  constructor
  · intro hu
    cases j with
    | inl j =>
      obtain ⟨q, h⟩ := Option.isSome_iff_exists.mp hu
      obtain ⟨hq, he⟩ := (PinIndex.decode_eq hf s j q).mp h
      exact ⟨⟨.inl q, hq⟩, congrArg Sum.inl he⟩
    | inr j =>
      obtain ⟨q, he⟩ := (SlotKey.range_encode s j).mpr (of_decide_eq_true hu)
      exact ⟨⟨.inr q.1, q.2⟩, congrArg Sum.inr he⟩
  · rintro ⟨⟨q|q, h⟩, rfl⟩
    · change (PinIndex.decode s (PinIndex.encode hf s ⟨q, h⟩)).isSome = true
      rw [PinIndex.decode_encode]; rfl
    · change decide (incident s (.inr (.inl (SlotKey.expand hn i (workerAt s)
        (SlotKey.encode s ⟨q, h⟩))))) = true
      rw [SlotKey.expand_encode, decide_eq_true_eq]
      exact h

omit [Fintype F] in
theorem sent_iff (e : LocalBit s) :
    sent s (gather hf s e) = true ↔ source s (wrap e.1) ≠ target s (wrap e.1) := by
  rcases e with ⟨q|q, h⟩
  · change PinIndex.shared s (PinIndex.encode hf s ⟨q, h⟩) = true ↔ _
    simp only [PinIndex.shared, PinIndex.decode_encode, Option.any_some, decide_eq_true_eq, wrap]
  · change SlotKey.shared s (SlotKey.encode s ⟨q, h⟩) = true ↔ _
    have he : incident s (.inr (.inl q)) := h
    simp only [SlotKey.shared, SlotKey.edge, SlotKey.expand_encode, decide_eq_true_eq, he, true_and, wrap]

omit [Fintype F] in
theorem literal_eq (x : Guess P B → Bool) :
    Pin.literal (localPins s (x ∘ gather hf s)) s.site = fun j => x (.inl (.inl j)) := by
  funext j
  obtain ⟨he, hv⟩ := (PinIndex.decode_eq hf s _ _).mp (PinIndex.decode_left s j)
  change fullBit s _ (.inl (.inl (s.site, j))) = _
  have ht : incident s (wrap (.inl (.inl (s.site, j)))) := he
  rw [fullBit, dite_eq_left ht]
  exact congrArg (fun i => x (.inl i)) hv

variable [LinearOrder (Name n r)] [NeZero (N / 4)]

def expected (w : ℕ) : Guess P B → Bool := Sum.elim (PinIndex.expected C s) (SlotKey.expected w s)

private theorem assigned (hw : N ≤ 2 ^ w) (e : LocalBit s) (he : sent s (gather hf s e) = true) :
    C.expected s w (gather hf s e) = C.numberInOrder.physicalBit s (wrap e.1) 0 := by
  rcases e with ⟨q|q, h⟩
  · change PinIndex.expected C s (PinIndex.encode hf s ⟨q, h⟩) = _
    simp only [PinIndex.expected, PinIndex.decode_encode, Option.any_some, wrap]
  · let v : SlotKey.Here s := ⟨q, h⟩
    exact (SlotKey.expected_eq C hw s (SlotKey.encode s v) he).trans
      (congrArg (fun t => C.numberInOrder.physicalBit s (.inr (.inl t)) 0)
        (SlotKey.expand_encode s v))

def accept (used sent expected bit : Bool) : Bool :=
  if used then (!sent || (expected == bit)) else !bit

def pass (w : ℕ) (x : Guess P B → Bool) : Prop :=
  ∀ j, accept (used s j) (sent s j) (C.expected s w j) (x j) = true

private theorem pass_iff (hw : N ≤ 2 ^ w) (x : Guess P B → Bool) :
    C.pass s w x ↔ C.numberInOrder.Matches s (x ∘ gather hf s) ∧
      ∀ j, x j = false ∨ ∃ e, gather hf s e = j := by
  have h₁ (e : LocalBit s) := (used_iff hf s _).mpr ⟨e, rfl⟩
  constructor
  · intro hp
    constructor
    · intro e he
      have he' := (sent_iff hf s e).mpr he
      have ht := hp (gather hf s e)
      simp only [accept, h₁, he', ite_true, Bool.not_true, Bool.false_or, beq_iff_eq] at ht
      exact ht.symm.trans (C.assigned hf s hw e he')
    · intro j
      by_cases h : used s j = true
      · exact .inr ((used_iff hf s j).mp h)
      · left
        simpa [accept, h] using hp j
  · rintro ⟨hm, hx⟩ j
    by_cases h : used s j = true
    · obtain ⟨e, rfl⟩ := (used_iff hf s j).mp h
      by_cases hp : sent s (gather hf s e) = true
      · have he := hm e ((sent_iff hf s e).mp hp)
        simp [accept, h, hp, C.assigned hf s hw e hp, ←he]
      · simp [accept, h, hp]
    · have he := (hx j).resolve_right (mt (used_iff hf s j).mpr h)
      simp [accept, h, he]

theorem sum_pass (hw : N ≤ 2 ^ w) (f : (LocalBit s → Bool) → F) :
    (∑ x : Guess P B → Bool, if C.pass s w x then f (x ∘ gather hf s) else 0) =
      ∑ x, if C.numberInOrder.Matches s x then f x else 0 := by
  rw [← sum_padded (gather hf s) (fun x => if C.numberInOrder.Matches s x then f x else 0)]
  apply sum_congr rfl
  intro x _
  simp only [C.pass_iff hf s hw, unused, prod_ite_zero, prod_const_one, mem_univ, forall_const,
    ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal Classical Install OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] {w : ℕ}

private theorem bit_lt (b : Bool) : b.toNat < 2 := by cases b <;> decide

private theorem packed_accept {S I : Type} [Fintype I] {inp : S → I → Bool}
    {a b c d : S → Coloring.B w → Bool} {k : ℕ} (hw : 16 ≤ 2 ^ w)
    (ha : packed (U := raw _) F inp (fun s j => (a s j).toNat) k)
    (hb : packed (U := raw _) F inp (fun s j => (b s j).toNat) k)
    (hc : packed (U := raw _) F inp (fun s j => (c s j).toNat) k)
    (hd : packed (U := raw _) F inp (fun s j => (d s j).toNat) k) :
    packed (U := raw _) F inp
      (fun s j => (accept (a s j) (b s j) (c s j) (d s j)).toNat) (k + 64) := by
  let pair (x y : ℕ) := 2 * x + y
  have h (x y : Bool) : pair x.toNat y.toNat < 4 := by cases x <;> cases y <;> decide
  have h₁ := packed.binary pair (m := 2) (n := 2) (by omega) ha hb
    (fun _ _ => bit_lt _) (fun _ _ => bit_lt _)
  have h₂ := packed.binary pair (m := 2) (n := 2) (by omega) hc hd
    (fun _ _ => bit_lt _) (fun _ _ => bit_lt _)
  let join (x y : ℕ) := (accept (x / 2 == 1) (x % 2 == 1) (y / 2 == 1) (y % 2 == 1)).toNat
  have H := packed.binary join (m := 4) (n := 4) hw h₁ h₂ (fun _ _ => h _ _) (fun _ _ => h _ _)
  convert H.mono (n := k + 64) (by omega) using 1
  funext s j
  cases a s j <;> cases b s j <;> cases c s j <;> cases d s j <;> simp [join, pair, accept]

variable [Fintype F] {N l d B n r h : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}
  [NeZero r] [NeZero (3 * r)] [NeZero (N / 4)] [LinearOrder (Name n r)]

private abbrev Test (P : Format N l d n r h) (B : ℕ) := Guess P B ⊕ Fin l

private def checkCell (w : ℕ) (z : (WithGuess P A hn M B i)) : Test P B → Bool
  | .inl q => accept (used z.1 q) (sent z.1 q) (C.expected z.1 w q) (z.2 q)
  | .inr j => z.2 (.inl (.inl j)) == C.code (some (z.1.site, z.1.script)) j

variable (hw : Limits A N r (B * P.count) w)
  (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w) (hb : 100 * N ≤ 2 ^ w)
  (hx : Fintype.card (XIn P B) ≤ 2 ^ w) (hc : 3 * r * Fintype.card (Name n r) ≤ 2 ^ w)
  (idx : Name n r ↪ Coloring.B w) (hf : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N)

include hw hi hb hx hc idx in
private theorem packed_cells (p : Coloring.B w → Test P B) :
    packed (U := raw _) F C.tapeIn (fun (z : (WithGuess P A hn M B i)) j => (C.checkCell w z (p j)).toNat) 606 := by
  have hw' : 16 ≤ 2 ^ w := by have := hw.large; have := Nat.lt_two_pow_self (n := w); omega
  have hw1 : 1 ≤ w := by have := hw.large; omega
  have read (f : Coloring.B w → XIn P B) :
      packed (U := raw _) F C.tapeIn (fun (z : (WithGuess P A hn M B i)) j => (C.tapeIn z (f j)).toNat) 514 :=
    (packed.named F C.tapeIn f (c := 0) (by rwa [pow_zero, mul_one])).mono (by decide)
  have H (p : Coloring.B w → Guess P B)
      (hu : packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => (used s (p j)).toNat) 512)
      (hs : packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => (sent s (p j)).toNat) 512)
      (he : packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => (C.expected s w (p j)).toNat) 512) :
      packed (U := raw _) F C.tapeIn (fun (z : (WithGuess P A hn M B i)) j => (C.checkCell w z (.inl (p j))).toNat) 578 :=
    packed_accept hw' (C.lift hx hu) (C.lift hx hs) (C.lift hx he) (read (Sum.inr ∘ p))
  apply packed.casesOn (c := 592) hw1 (fun z (_ : Unit) j => (C.checkCell w z j).toNat)
    (fun _ => ()) p
  · intro f
    apply packed.casesOn (c := 578) hw1 (fun z (_ : Unit) j => (C.checkCell w z (.inl j)).toNat)
      (fun _ => ()) f
    · intro a
      obtain ⟨hu, hs, he⟩ := PinIndex.packed_pins (i := i) C hw hi hb idx a
      exact H (Sum.inl ∘ a) hu hs he
    · intro a
      obtain ⟨hu, hs, he⟩ := SlotKey.packed_slots (i := i) C hw hi hc idx a
      exact H (Sum.inr ∘ a) (hu.mono (by decide)) (hs.mono (by decide)) (he.mono (by decide))
  · intro a
    have h₁ := read (fun j => .inr (.inl (.inl (a j))))
    have h₂ := read (fun j => .inl (.inl (a j)))
    have hsame := packed.binary (fun x y => (x == y).toNat) (m := 2) (n := 2) (by omega)
      h₁ h₂ (fun _ _ => bit_lt _) (fun _ _ => bit_lt _)
    convert hsame.mono (n := 592) (by decide) using 1
    funext z j
    change (_ == _).toNat = ((z.2 (.inl (.inl (a j)))).toNat ==
      (C.code (some (z.1.site, z.1.script)) (a j)).toNat).toNat
    cases z.2 (.inl (.inl (a j))) <;> cases C.code (some (z.1.site, z.1.script)) (a j) <;> rfl

include hw hi hb hx hc idx in
theorem private_net :
    ∃ f, Weight F f (2 ^ w * (100 + w) ^ 650) ∧ ∀ z : (WithGuess P A hn M B i), f (C.tapeIn z) =
      if C.pass z.1 w z.2 then Pin.mask F (workerAt z.1) (C.code (some (z.1.site, z.1.script)))
        (localPins z.1 (z.2 ∘ gather hf z.1)) else 0 := by
  have hl : 0 < l := by have := C.literal; omega
  let _ : Nonempty (Test P B) := ⟨.inr ⟨0, hl⟩⟩
  obtain ⟨e⟩ : Nonempty (Test P B ↪ Coloring.B w) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    apply le_trans _ hx
    simp only [Test, XIn, Machine.Ports, Fintype.card_sum, Fintype.card_fin]
    omega)
  let p := Function.invFun e
  have hp : Function.Surjective p := (Function.leftInverse_invFun e.injective).surjective
  have hw' : 16 ≤ 2 ^ w := by have := hw.large; have := Nat.lt_two_pow_self (n := w); omega
  have h := C.packed_cells (i := i) hw hi hb hx hc idx p
  obtain ⟨b, hb, he⟩ := packed.conjunction (by have := hw.large; omega) h
    (fun _ _ => (bit_lt _).trans_le (by omega))
  have hout := hb.weight (Weight.dense F Unit (fun x => if x () then 1 else 0))
  refine ⟨_, hout.mono ?_, fun z => ?_⟩
  · rw [Fintype.card_unit]
    let T := 2 ^ w * (100 + w) ^ 608
    have ht : 16 ≤ T := hw'.trans (Nat.le_mul_of_pos_right _ (by positivity))
    calc
      _ ≤ T * 2 := by
        rw [show 606 + 2 = 608 by decide, show (8 : ℕ) * 2 ^ 1 = 16 by decide]
        exact (Nat.add_le_add_left ht T).trans_eq (mul_two T).symm
      _ ≤ T * (100 + w) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ w * (100 + w) ^ 609 := by unfold T; rw [mul_assoc, ← pow_succ]
      _ ≤ _ := by gcongr; omega
  · have ht : (∀ j, (C.checkCell w z (p j)).toNat = 1) ↔
        C.pass z.1 w z.2 ∧ (fun j => z.2 (.inl (.inl j))) = C.code (some (z.1.site, z.1.script)) := by
      have hu : (∀ j, (C.checkCell w z (p j)).toNat = 1) ↔
          ∀ t, C.checkCell w z t = true := by
        simp only [Bool.toNat_eq_one]
        constructor
        · intro h t; obtain ⟨j, rfl⟩ := hp t; exact h j
        · exact fun h _ => h _
      rw [hu, Sum.forall]
      simp only [checkCell, beq_iff_eq, pass, funext_iff]
    simp only [Function.comp_apply, he, decide_eq_true_eq, ht, Pin.mask, workerAt,
      Equiv.apply_symm_apply, literal_eq, ite_and]

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Controller Diagonal Classical
variable {F : Type} [Field F] {N l d B n r h : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)} {i : Fin n}
  (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)

def read (z : (WithGuess P A hn M B i)) (j u : ℕ) : Bool :=
  if hj : j < Fintype.card (Selected P.colors (axis z.1) (symbol z.1)) then
    if hu : u < 3 * r then
      let p := ((Fintype.equivFin (Selected P.colors (axis z.1) (symbol z.1))).symm ⟨j, hj⟩).val
      if A.owner hn N z.1.report.val (P.colors p) = workerAt z.1 then
        value (localPins z.1 (z.2 ∘ gather hf z.1)) ⟨u, hu⟩ p else false
    else false
  else false

private theorem pin_read (z : (WithGuess P A hn M B i)) (e : Domain N l r) {q : Pin N l l r}
    (he : decode z.1 e = some q) :
    localPins z.1 (z.2 ∘ gather hf z.1) q = z.2 (.inl e) := by
  obtain ⟨hq, rfl⟩ := (decode_eq hf z.1 e q).mp he
  change fullBit z.1 _ (.inl q) = _
  rw [fullBit_at _ _ _ hq]
  rfl

def direct : Option (Machine.Ports N l l) → Option (Domain N l r)
  | some (.inl k) => some (.inl k)
  | _ => none

variable [NeZero r]

def access (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (k : Fin (4 * N / r)) (u : Fin (3 * r)) : Option (Domain N l r) :=
  let e := .inr (k, u)
  let p := cellPort s e
  let st := status s e
  if st = 0 then none else
  if st = 1 ∧ (direct (r := r) p).isSome then direct p else
    (number (kind p) u).map (fun j => .inr (k, j))

private theorem status_port (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (k : Fin (4 * N / r)) (u : Fin (3 * r)) (p : Machine.Ports N l l)
    (hp : cellPort s (.inr (k, u)) = some p) :
    status s (.inr (k, u)) = state s.site u (Worker.index r (A.owner hn N s.report.val (P.colors p))) := by
  unfold status query
  rw [hp]
  change state _ ((Worker.index r) ((Worker.index r).symm _)) _ = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem read_access (z : (WithGuess P A hn M B i)) (k : Fin (4 * N / r)) (u : Fin (3 * r)) :
    read hf z k.val u.val = (access z.1 k u).any (fun e => z.2 (.inl e)) := by
  let s := z.1
  let t := Selected P.colors (axis s) (symbol s)
  let y := localPins s (z.2 ∘ gather hf s)
  unfold read
  by_cases hk : k.val < Fintype.card t
  swap
  · have he : cellPort s (.inr (k, u)) = none := dite_eq_right hk
    rw [dite_eq_right hk]
    simp [access, show cellPort z.1 (.inr (k, u)) = none from he, direct, kind, number]
  rw [dite_eq_left hk, dite_eq_left u.isLt]
  let p := ((Fintype.equivFin t).symm ⟨k.val, hk⟩).val
  let dest := A.owner hn N s.report.val (P.colors p)
  change (if dest = workerAt s then value y u p else false) =
    (access s k u).any _
  have hp : cellPort s (.inr (k, u)) = some p := dite_eq_left hk
  have hs : status s (.inr (k, u)) = state s.site u (Worker.index r dest) :=
    status_port s k u p hp
  unfold access
  dsimp only
  rw [hs, hp]
  by_cases hd : dest = workerAt s
  swap
  · have he : s.site ≠ Worker.index r dest :=
      fun h => hd ((Worker.index r).eq_symm_apply.mpr h.symm)
    simp [hd, state, he]
  have he : s.site = Worker.index r dest := ((Worker.index r).eq_symm_apply.mp hd).symm
  rw [ite_eq_left hd, state, ite_eq_left he]
  have dir : (direct (r := r) (some p)).isSome = true ↔ ∃ j, p = .inl j := by
    rcases p with j|j <;> simp [direct]
  by_cases own : s.site = u ∧ (direct (r := r) (some p)).isSome
  · obtain ⟨u', hj⟩ := dir.mp own.2
    rw [ite_eq_left own.1, hj]
    simp only [direct, Option.isSome_some, and_self, ite_true, one_ne_zero, ite_false, Option.any_some]
    rw [← own.1]
    exact pin_read hf z _ (decode_left s _)
  have hn' : (if s.site = u then 1 else 2) ≠ 0 := by split <;> decide
  have hd' : ¬ ((if s.site = u then 1 else 2) = 1 ∧ (direct (r := r) (some p)).isSome) := by
    split <;> grind
  rw [ite_eq_right hn', ite_eq_right hd']
  have ht := number_spec y u p
  cases hnum : number (kind (some p)) u with
  | none => rwa [hnum] at ht
  | some j =>
    rw [hnum] at ht
    obtain ⟨q, hq, hv⟩ := ht
    obtain ⟨hq', hj⟩ := prior_spec hq
    have hi : target s (.inl q) = s.site := by
      change Worker.index r (A.owner hn N s.report.val (P.colors q.position)) = _
      rw [hq']; exact he.symm
    have ho : ¬ PinIndex.own s q := by
      rintro ⟨x, rfl⟩
      have hx : p = .inl x := hq'.symm
      rw [hx] at hnum
      have hu : u = j := Option.some.inj hnum
      exact own ⟨(Fin.ext hj).trans hu.symm, dir.mpr ⟨x, hx⟩⟩
    have hi' := (decode_right s k j q).mpr ⟨hq' ▸ hp, hj, hi, ho⟩
    exact hv.trans (pin_read hf z _ hi')

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Controller Diagonal Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n} (hw : Limits A N r (B * P.count) w)
  (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w) (hb : 100 * N ≤ 2 ^ w)
  (hx : Fintype.card (XIn P B) ≤ 2 ^ w) [NeZero r] [LinearOrder (Name n r)]
  (idx : Name n r ↪ Coloring.B w) (hf : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N)

include hw hi hb idx in
private theorem packed_access (k : Coloring.B w → Fin (4 * N / r)) (u : Coloring.B w → Fin (3 * r))
    (fn : Option (Domain N l r) → ℕ) :
    packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => fn (access s (k j) (u j))) 300 := by
  let cell (j : Coloring.B w) : Domain N l r := .inr (k j, u j)
  let f (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j := number (kind (cellPort s (cell j))) (u j)
  let e := Fintype.equivFin (Option (Fin (3 * r)))
  have hf : packed (U := raw _) F C.input (fun s j => (e (f s j)).val) 96 :=
    packed_kind C hw hi hb cell (fun a b => (e (number a b)).val)
  have hcap : Fintype.card (Option (Fin (3 * r))) * Fintype.card (Fin (4 * N / r)) ≤ 2 ^ w := by
    rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
    have := Nat.mul_div_le (4 * N) r
    have := Nat.div_le_self (4 * N) r
    nlinarith
  have H (v : Coloring.B w → ℕ) : packed (U := raw _) F (C.input (i := i)) (fun _ => v) 2 :=
    packed.const (U := raw _) F _ _ (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  let _ : Nonempty (Fin (4 * N / r)) := ⟨k 0⟩
  let e' := Fintype.equivFin (Fin (4 * N / r))
  let g (v : Option (Fin (3 * r))) (j : Fin (4 * N / r)) := fn (v.map (fun x => .inr (j, x)))
  have right := packed.named_table g hcap f (fun _ j => k j) e e' hf (H (fun j => (e' (k j)).val))
  have left := packed_port (i := i) C hw hi hb cell (fun p => fn (direct p))
  have lit := packed_port (i := i) C hw hi hb cell (fun p => (direct (r := r) p).isSome.toNat)
  have hstat : packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => status s (cell j)) 188 :=
    C.packed_pair hw hi _ idx (packed_query C hw hi hb cell idx) state
  have h2 : 2 < 2 ^ w := by have := hw.large; have := Nat.lt_two_pow_self (n := w); omega
  have ht : fits (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => status s (cell j)) := by
    intro s j
    simp only [status, state]
    split_ifs <;> omega
  have hl : fits (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => (direct (r := r) (cellPort s (cell j))).isSome.toNat) := by
    intro s j
    dsimp only
    cases (direct (r := r) (cellPort s (cell j))).isSome <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have hone : fits (fun (_ : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (_ : Coloring.B w) => 1) := fun _ _ => (by omega : 1 < 2 ^ w)
  have a := lit.choose_eq (H (fun _ => 1)) left right hl hone
  have b := hstat.choose_eq (H (fun _ => 1)) a right ht hone
  have c := hstat.choose_eq (H (fun _ => 0)) (H (fun _ => fn none)) b ht
    (fun _ _ => Nat.two_pow_pos w)
  convert c.mono (n := 300) (by decide) using 1
  funext s j
  unfold access f g
  change fn (if status s (cell j) = 0 then none else
    if status s (cell j) = 1 ∧ (direct (r := r) (cellPort s (cell j))).isSome
      then _ else _) = _
  cases (direct (r := r) (cellPort s (cell j))).isSome <;>
    simp only [Bool.false_eq_true, and_false, and_true, ite_false, Bool.toNat_true, Bool.toNat_false] <;>
    split_ifs <;> first | rfl | contradiction

include hw hi hb hx idx in
private theorem bounded_read (k : Coloring.B w → Fin (4 * N / r)) (u : Coloring.B w → Fin (3 * r)) :
    packed (U := raw _) F C.tapeIn (fun (z : (WithGuess P A hn M B i)) j => (read hf z (k j).val (u j).val).toNat) 400 := by
  let D := Domain N l r
  let o : D := .inr (k 0, u 0)
  let _ : Nonempty D := ⟨o⟩
  have hcard : Fintype.card D ≤ Fintype.card (Coloring.B w) := by
    rw [Fintype.card_fin]
    apply le_trans _ hx
    exact Fintype.card_le_of_injective (fun j : D => (Sum.inr (.inl j) : XIn P B))
      (fun _ _ he => Sum.inl.inj (Sum.inr.inj he))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let choice (z : (WithGuess P A hn M B i)) j := access z.1 (k j) (u j)
  have H (f : Option D → ℕ) : packed (U := raw _) F C.tapeIn (fun z j => f (choice z j)) 302 :=
    C.lift hx (packed_access C hw hi hb idx k u f)
  have named (p : Coloring.B w → D) :
      packed (U := raw _) F C.tapeIn (fun (z : (WithGuess P A hn M B i)) j => (z.2 (.inl (p j))).toNat) 2 :=
    packed.named F (C.tapeIn (i := i)) (fun j => .inr (.inl (p j))) (c := 0)
      (by rw [pow_zero, mul_one]; exact hx)
  have hget := packed.fetch (fun z j => (choice z j).getD o) e
    (fun z t => (z.2 (.inl t)).toNat) (H (fun p => (e (p.getD o)).val)) named
  have hk := H (fun p => p.isSome.toNat)
  have hbool (b : Bool) : b.toNat < 2 := by cases b <;> decide
  have ht := packed.binary (fun k x => if k = 1 then x else 0) (m := 2) (n := 2)
    (by have := hw.large; have := Nat.lt_two_pow_self (n := w); omega) hk hget
    (fun _ _ => hbool _) (fun _ _ => hbool _)
  convert ht.mono (n := 400) (by decide) using 1
  funext z j
  rw [read_access]
  unfold choice
  cases access z.1 (k j) (u j) <;> rfl

include hw hi hb hx idx in
theorem packed_read (j u : Coloring.B w → ℕ) :
    packed (U := raw _) F C.tapeIn (fun (z : (WithGuess P A hn M B i)) t => (read hf z (j t) (u t)).toNat) 512 := by
  have hR := hw.pos
  have hN := C.links
  let _ : NeZero (3 * r) := ⟨by omega⟩
  let _ : NeZero (4 * N / r) := ⟨(Nat.div_pos (by nlinarith) hR).ne'⟩
  have h := bounded_read (i := i) C hw hi hb hx idx hf (fun t => Fin.ofNat _ (j t))
    (fun t => Fin.ofNat _ (u t))
  let ok (t : Coloring.B w) := j t < 4 * N / r ∧ u t < 3 * r
  have hv := packed.const (U := raw _) F (C.tapeIn (i := i)) (fun t => if ok t then 1 else 0)
    (m := 0) (by rw [pow_zero, mul_one]; exact hx)
  have ht := packed.binary (fun k x => if k = 1 then x else 0) (m := 2) (n := 2)
    (by have := hw.large; have := Nat.lt_two_pow_self (n := w); omega) hv h
    (by intro z t; split <;> decide)
    (fun _ _ => (show ∀ b : Bool, b.toNat < 2 from fun b => by cases b <;> decide) _)
  convert ht.mono (n := 512) (by decide) using 1
  funext z t
  by_cases H : ok t
  · simp only [ite_eq_left H, ite_true, Fin.val_ofNat, Nat.mod_eq_of_lt H.1, Nat.mod_eq_of_lt H.2]
  · rw [ite_eq_right H, ite_eq_right (by decide : 0 ≠ 1)]
    have hp : Fintype.card (Selected P.colors (axis z.1) (symbol z.1)) ≤ 4 * N / r :=
      (Nat.le_div_iff_mul_le hR).mpr (project_bound _ hf _ _)
    unfold read
    split
    · rename_i hj
      rw [dite_eq_right (fun ht => H ⟨hj.trans_le hp, ht⟩)]
      rfl
    · rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w c : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}

private def colNumber (hn : 2 ≤ n) (i : Fin n) (u : Worker r) : Name n r → ℕ
  | .inr (.inl k) =>
    if he : SlotKey.focus hn i u k = Layout.symbol u then
      ((SlotKey.enumerate hn i u).symm ⟨k, he⟩).val
    else 0
  | _ => 0

omit [Fintype F] in
private theorem encode_col (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (e : SlotKey.Here s) :
    (SlotKey.encode s e).1.val = colNumber hn i (workerAt s) (key P B (.inr (.inl e.val))) := by
  rw [← SlotKey.expand_encode s e]
  let k := SlotKey.enumerate hn i (workerAt s) (SlotKey.encode s e).1
  change _ = colNumber hn i (workerAt s) (.inr (.inl k.val))
  rw [colNumber, dite_eq_left k.property]
  exact congrArg Fin.val ((SlotKey.enumerate hn i (workerAt s)).symm_apply_apply _).symm

private def slotCode (hc : Fintype.card (SlotKey.Domain n r (B * P.count) h) ≤ 2 ^ w) : (SlotKey.Domain n r (B * P.count) h) ↪ Coloring.B w :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).toEmbedding.trans
    (Fin.castLEEmb (by simpa [SlotKey.Domain] using hc))

omit [Fintype F] in
private theorem encode_offset (hc : Fintype.card (SlotKey.Domain n r (B * P.count) h) ≤ 2 ^ w) (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (e : SlotKey.Here s) :
    (slotCode hc (SlotKey.encode s e)).val =
      e.val.1.2.2.val + h * e.val.1.1.2.val +
        (B * P.count * h) * colNumber hn i (workerAt s) (key P B (.inr (.inl e.val))) := by
  rw [← encode_col]
  rfl

variable [LinearOrder (Name n r)]

theorem packed_slot (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (XIn P B) ≤ 2 ^ w) (hc : 3 * r * Fintype.card (Name n r) ≤ 2 ^ w)
    (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)
    (slot : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) → Coloring.B w → (Position n r (B * P.count) h × Bool)) (idx : Name n r ↪ Coloring.B w)
    (hk : packed (U := raw _) F C.input (fun s j => (idx (key P B (.inr (.inl (slot s j))))).val) c)
    (low : Coloring.B w → ℕ)
    (hlow : ∀ s j, (slot s j).1.2.2.val + h * (slot s j).1.1.2.val = low j) :
    packed (U := raw _) F C.tapeIn
      (fun z j => (fullBit z.1 (z.2 ∘ gather hf z.1) (.inr (slot z.1 j))).toNat) (c + 128) := by
  have : Nonempty (Name n r) := ⟨.inl (.inr (fun _ => ⟨0, hw.pos⟩))⟩
  have hI : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w := by
    rw [Fintype.card_sum] at hi
    omega
  have hD : Fintype.card (SlotKey.Domain n r (B * P.count) h) ≤ 2 ^ w := by
    rw [Fintype.card_sum, Fintype.card_sum (α := PinIndex.Domain N l r)] at hi
    omega
  let keys (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j := key P B (.inr (.inl (slot s j)))
  let K (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j := low j + (B * P.count * h) * colNumber hn i (workerAt s) (keys s j)
  have hb := C.packed_workerLookup hw hI hc keys idx hk (fun u k => (B * P.count * h) * colNumber hn i u k)
  have ha := packed.const (U := raw _) F (C.input (i := i)) low (m := 0) (by rw [pow_zero, mul_one]; exact hI)
  have hK : packed (U := raw _) F C.input K (c + 51) := (ha.add hb).mono (by omega)
  let p : Coloring.B w → XIn P B := Function.extend (slotCode hD)
    (fun j => .inr (.inr j)) (fun _ => .inl (.inl ⟨0, by have := C.literal; omega⟩))
  have hv := packed.named F (C.tapeIn (i := i)) p (c := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hget := hv.lookup (C.lift hi hK)
  let f (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (j : Coloring.B w) := if incident s (.inr (.inl (slot s j))) then 1 else 0
  have hflag : packed (U := raw _) F C.input f (c + 92) := by
    have h := C.packed_pair hw hI keys idx hk (fun u a b => if a = u ∨ b = u then 1 else 0)
    simpa only [keys, ends_eq] using h
  have z0 := packed.const (U := raw _) F (C.tapeIn (i := i)) (fun _ : Coloring.B w => 0)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hsize : 1 < 2 ^ w := Nat.one_lt_pow (by have := hw.large; omega) (by decide)
  have H := z0.select (C.lift hi hflag) hget z0
    (fun _ _ => pow_pos (by decide) _) (fun _ _ => by unfold f; split <;> omega)
  convert H.mono (n := c + 128) (by omega) using 1
  funext z j
  by_cases he : incident z.1 (.inr (.inl (slot z.1 j)))
  · let e : SlotKey.Here z.1 := ⟨slot z.1 j, he⟩
    have eq : Fin.ofNat (2 ^ w) (K z.1 j) = slotCode hD (SlotKey.encode z.1 e) := by
      have ho := encode_offset hD z.1 e
      have ho' : (slotCode hD (SlotKey.encode z.1 e)).val = K z.1 j := by
        simpa only [e, hlow, K, keys] using ho
      rw [← ho']
      exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
    have ht : incident z.1 (wrap (.inr (slot z.1 j))) := he
    unfold fullBit
    rw [dite_eq_left ht]
    simp only [f, he, ite_true, zero_lt_one, eq, p, (slotCode hD).injective.extend_apply]
    rfl
  · simp [f, he, fullBit, wrap]

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Classical Diagonal
variable {F : Type} [Field F] [Fintype F] {N l n d r h B : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}
  (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

private def localCoeff (v : Local s) :=
  Encoded.localize (source s) (target s) (A.ExtraSymbol hn N s.report.1)
    (fun j x => C.joint s.report s.script (C.code (some (s.site, s.script))) ((Worker.index r).symm j)
      (fun e => x (.inl e)) (fun e => x (.inr e))) s.site v

private theorem localCoeff_eq (hw : P.which = (Format.prescribed d h P.count P.colors).which)
    (x : LocalBit s → Bool) (z : Symbols s) :
    C.localCoeff s (localEquiv s (x, z)) =
      Pin.mask F (workerAt s) (C.code (some (s.site, s.script))) (localPins s x) *
        (M.result F (Sum.elim (C.bankData s x) s.script) * A.factor (localAssignment s x z) (workerAt s)) := by
  unfold localCoeff Encoded.localize
  rw [dite_eq_left (symbols_exist s)]
  exact C.joint_eq s hw x z

private theorem site_local :
    C.site s.site s.script s.report s.physical =
      if C.relay s then ∑ v : Local s, if C.Received s v then C.localCoeff s v else 0 else 0 := by
  unfold site Expansion.extraProcessor
  rw [Encoded.worker_eq]
  apply if_congr
  · exact Iff.rfl
  · refine Finset.sum_congr ?_ ?_
    · ext; simp
    intro z _
    exact if_congr Iff.rfl rfl rfl
  · rfl

theorem site_eq (hw : P.which = (Format.prescribed d h P.count P.colors).which) :
    C.site s.site s.script s.report s.physical =
      if C.relay s then ∑ x : LocalBit s → Bool, if C.Matches s x then
        Pin.mask F (workerAt s) (C.code (some (s.site, s.script))) (localPins s x) *
          (M.result F (Sum.elim (C.bankData s x) s.script) * PacketKernel.batch A i (C.frames s x))
        else 0 else 0 := by
  rw [C.site_local s]
  split_ifs
  · rw [← (localEquiv s).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    simp only [C.received_split, C.localCoeff_eq s hw, C.batch_frames]
    by_cases he : C.Matches s x
    · simp only [he, true_and, ite_true, Finset.mul_sum, mul_ite, mul_zero]
    · simp only [he, false_and, ite_false, Finset.sum_const_zero]
  · rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Cells

open Diagonal Classical
variable {N l n d r h : ℕ} (P : Format N l d n r h)
  (hn : 2 ≤ n) (i : Fin n) (g : Fin r)

abbrev Domain := Fin (r ^ n / r) ⊕ SlotKey.Domain n r P.count h ⊕ (Fin (4 * N / r) × Fin d)

def labels : Fin (r ^ n / r) ≃ {z : Label n r // z i = g} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← label_uniform i g, Nat.mul_div_cancel _ g.pos]
    rfl)

def read : Domain P → Option (Tape N l d n r h P.count)
  | .inl s => some (.inl (labels i g s).val)
  | .inr (.inl s) => some (.inr (.inl (SlotKey.expand hn i (.home g) s)))
  | .inr (.inr (j, k)) => (PinIndex.readPort P.colors i g j).map (fun t =>
      .inr (.inr (.inl ((port (Machine.tape N l l) d).symm (k, (Machine.address N l l).symm t)))))

variable (he : P.which = (Format.prescribed d h P.count P.colors).which)
  (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)

def write : P.LocalTape i g → Domain P
  | ⟨.inl z, hz⟩ => .inl ((labels i g).symm ⟨z, by rw [he] at hz; exact hz⟩)
  | ⟨.inr (.inl s), hs⟩ =>
    let k : SlotKey.Visible hn i (.home g) := ⟨SlotKey.key s, by rw [he] at hs; exact hs⟩
    .inr (.inl ((SlotKey.enumerate hn i (.home g)).symm k, s.1.1.2, s.1.2.2))
  | ⟨.inr (.inr (.inl j)), hj⟩ =>
    let p := port (Machine.tape N l l) d j
    let t : PinIndex.Selected P.colors i g := ⟨Machine.address N l l p.2, by rw [he] at hj; exact hj⟩
    .inr (.inr (PinIndex.portIndex _ hf i g t, p.1))
  | ⟨.inr (.inr (.inr j)), _⟩ => (port .unit d j).2.elim

theorem read_write (t : P.LocalTape i g) :
    read P hn i g (write P hn i g he hf t) = some t.val := by
  rcases t with ⟨z|⟨p, b⟩|j|j, ht⟩
  · simp only [read, write, Equiv.apply_symm_apply]
  · simp only [read, write, SlotKey.expand, Equiv.apply_symm_apply]
    rfl
  · simp only [read, write, PinIndex.readPort_index, Option.map_some, Equiv.symm_apply_apply, Prod.mk.eta]
  · exact (port .unit d j).2.elim

def encode : P.LocalTape i g ↪ Domain P :=
  ⟨write P hn i g he hf, fun x y h => Subtype.ext <| Option.some.inj <|
    (read_write P hn i g he hf x).symm.trans ((congrArg (read P hn i g) h).trans
      (read_write P hn i g he hf y))⟩

theorem read_hit (q : Domain P) {t} (ht : read P hn i g q = some t) :
    ∃ v, (encode P hn i g he hf v = q) ∧ v.1 = t := by
  rcases q with s | k | ⟨j, k⟩
  · obtain rfl := Option.some.inj ht
    refine ⟨⟨_, by rw [he]; exact (labels i g s).2⟩, ?_, rfl⟩
    change Sum.inl ((labels i g).symm (labels i g s)) = _
    rw [Equiv.symm_apply_apply]
  · obtain rfl := Option.some.inj ht
    refine ⟨⟨_, by rw [he]; exact (SlotKey.enumerate hn i (.home g) k.1).2⟩, ?_, rfl⟩
    change Sum.inr (Sum.inl (((SlotKey.enumerate hn i (.home g)).symm
      (SlotKey.enumerate hn i (.home g) k.1)), k.2)) = _
    rw [Equiv.symm_apply_apply]
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ht
    have hh : P.colors p i = g := by
      unfold PinIndex.readPort at hp
      split at hp
      · rw [← Option.some.inj hp]
        rename_i hj
        exact ((Fintype.equivFin (PinIndex.Selected P.colors i g)).symm ⟨j.val, hj⟩).2
      · contradiction
    have hi := PinIndex.index_readPort P.colors hf i g ⟨p, hh⟩ j hp
    let v : P.LocalTape i g := ⟨.inr (.inr (.inl
        ((port (Machine.tape N l l) d).symm (k, (Machine.address N l l).symm p)))), by
      rw [he]
      simpa only [Format.prescribed, Equiv.apply_symm_apply] using hh⟩
    have hv : write P hn i g he hf v = .inr (.inr (j, k)) := by
      simp only [v, write, Equiv.apply_symm_apply, hi]
    exact ⟨v, hv, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Processor.Cells
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Cells
open Classical Diagonal

variable {N l n d r h : ℕ} {P : Format N l d n r h} {M : Bank (Fin n)}

abbrev Address (P : Format N l d n r h) (M : Bank (Fin n)) :=
  ∀ i, Domain P ↪ Fin (2 ^ M.width i)

variable (hn : 2 ≤ n) (he : P.which = (Format.prescribed d h P.count P.colors).which)
  (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N) (addr : Address P M)

def index : P.Index M := fun i g => (encode P hn i g he hf).trans (addr i)

def lookup (i : Fin n) := Function.extend (addr i) some (fun _ => none)

private theorem expand (i : Fin n) (g : Fin r) (k : Fin (2 ^ M.width i))
    (f : Tape N l d n r h P.count → Bool) :
    Function.extend (index hn he hf addr i g) (fun t => f t.val) (fun _ => false) k =
      ((lookup addr i k).bind (read P hn i g)).any f := by
  by_cases hq : ∃ q, addr i q = k
  · obtain ⟨q, rfl⟩ := hq
    rw [lookup, (addr i).injective.extend_apply, Option.bind_some]
    cases hq : read P hn i g q with
    | none =>
      apply Function.extend_apply'
      rintro ⟨v, hv⟩
      have ht := (addr i).injective hv
      change write P hn i g he hf v = q at ht
      rw [← ht, read_write] at hq
      contradiction
    | some t =>
      obtain ⟨v, rfl, rfl⟩ := read_hit P hn i g he hf q hq
      exact (index hn he hf addr i g).injective.extend_apply (fun x => f x.val) (fun _ => false) v
  · rw [lookup, Function.extend_apply' _ _ _ hq, Option.bind_none]
    apply Function.extend_apply'
    exact fun ⟨v, hv⟩ => hq ⟨_, hv⟩

variable {F : Type} [Field F] [Fintype F] {A : Expansion F n h} {B : ℕ}
  (C : Controller P A hn M B)

def install : Controller P A hn M B := { C with index := index hn he hf addr }

open Controller
variable {i : Fin n} (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)
  (x : LocalBit s → Bool)

def probe (j : Fin B) (v : Domain P) :=
  (read P hn (PinIndex.axis s) (PinIndex.symbol s) v).any (fun t =>
    if A.owner hn N s.report.val (P.which t) = workerAt s then
      P.raw A hn B s.report (localRows s x) (Pin.input C.pad (localPins s x)) (workerAt s) j t
    else false)

theorem bank_read (hc : C.index = index hn he hf addr) (k : M.Data) :
    C.bankData s x k = if hv : k.2.1.val < B ∧ k.1 = PinIndex.axis s then
        (lookup addr k.1 k.2.2).any (probe hn C s x ⟨k.2.1.val, hv.1⟩)
      else false := by
  unfold bankData Format.fill
  have hax : Layout.axis hn s.report.val.1 (workerAt s) = PinIndex.axis s :=
    congrArg (fun i => Layout.axis hn i (workerAt s)) s.cut
  simp only [hc, hax]
  by_cases hv : k.2.1.val < B ∧ k.1 = PinIndex.axis s
  · rw [dite_eq_left hv, dite_eq_left hv]
    let f t := if A.owner hn N s.report.val (P.which t) = workerAt s then
      P.raw A hn B s.report (localRows s x) (Pin.input C.pad (localPins s x))
        (workerAt s) ⟨k.2.1.val, hv.1⟩ t else false
    refine (expand hn he hf addr k.1 (PinIndex.symbol s) k.2.2 f).trans ?_
    cases lookup addr k.1 k.2.2 with
    | none => rfl
    | some v =>
      exact congrArg (fun t => (read P hn t (PinIndex.symbol s) v).any f) hv.2
  · rw [dite_eq_right hv, dite_eq_right hv]

end OAI.LinearAlgebra.MatrixExponent.Processor.Cells
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Cells

open Classical Diagonal Controller
variable {F : Type} [Field F] [Fintype F] {N l d B n r h : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}
  (he : P.which = (Format.prescribed d h P.count P.colors).which)
  (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)

def owns (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (z : Label n r) := decide (A.owner hn N s.report.1 z = workerAt s)

def slot (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (j : Fin B) (p : SlotKey.Domain n r P.count h) : Position n r (B * P.count) h × Bool :=
  let k := SlotKey.enumerate hn (PinIndex.axis s) (.home (PinIndex.symbol s)) p.1
  SlotKey.atRow k.val (finProdFinEquiv (j, p.2.1)) p.2.2

def value (z : (WithGuess P A hn M B i)) (j : Fin B) : Domain P → Bool
  | .inl k => owns z.1 (labels (PinIndex.axis z.1) (PinIndex.symbol z.1) k).val
  | .inr (.inl v) =>
    let t := slot z.1 j v
    if owns z.1 (Expansion.endpoint t.1 t.2) then
      fullBit z.1 (z.2 ∘ gather hf z.1) (.inr t) else false
  | .inr (.inr (k, t)) => PinIndex.read hf z k.val (finProdFinEquiv (j, t)).val

private theorem pad_zero (k : slots (Machine.tape N l l)) :
    bits (Machine.tape N l l) C.pad k = false := by
  rw [Controller.pad, Machine.bits_feed]
  rcases Machine.address N l l k with s|s|s <;> simp [Controller.code]

include he in
theorem probe_value (z : (WithGuess P A hn M B i)) (j : Fin B) (v : Domain P) :
    probe hn C z.1 (z.2 ∘ gather hf z.1) j v = value hf z j v := by
  unfold probe
  rw [he]
  rcases v with k | q | ⟨k, t⟩
  · simp only [value, read, Option.any_some, Format.prescribed, Format.raw, owns]
    have ha (p : Prop) [Decidable p] : (if p then decide p else false) = decide p := by by_cases hp : p <;> simp [hp]
    exact ha _
  · simp only [value, read, Option.any_some, Format.prescribed, Format.raw, owns, decide_eq_true_eq]
    rfl
  · simp only [value, read, PinIndex.read, PinIndex.readPort]
    split
    · rename_i hk
      simp only [Option.map_some, Option.any_some, Format.prescribed, Equiv.apply_symm_apply, Format.raw]
      simp only [Pin.input, Machine.inputs, bits_bundle, Equiv.apply_symm_apply, Machine.padded]
      split_ifs with h₁ h₂
      all_goals first | rfl | simp only [Machine.bits_feed, Equiv.apply_symm_apply, PinIndex.value] | exact pad_zero C _
    · rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Cells
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}

private abbrev Col (n r : ℕ) :=
  PacketKernel.Spot r × Fin (PacketKernel.templates n r) × Spectral.Cube n × Bool

private theorem col_card (hr : 3 ≤ r) : Fintype.card (Col n r) ≤ Fintype.card (Name n r) := by
  have h : PacketKernel.templates n r * r ^ 3 ≤ (r ^ n) ^ 2 := Nat.div_mul_le_self _ _
  rw [name_card]
  have he : Fintype.card (Col n r) = (3 * r ^ 2 * PacketKernel.templates n r) * (2 ^ n * 2) := by
    simp [Col, PacketKernel.Spot, Spectral.Cube]; ring
  rw [he]
  have hu : 3 * r ^ 2 * PacketKernel.templates n r ≤ (r ^ n) ^ 2 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)).trans (by
      simpa only [← pow_succ', mul_comm] using h)
  have hv := Nat.mul_le_mul_right (2 ^ n * 2) hu
  rw [mul_assoc ((r ^ n) ^ 2)]
  omega

abbrev RowSlot (P : Format N l d n r h) (B : ℕ) :=
  Fin (packetRows P B) × Bool × Spectral.Cube n × Fin h

def frameSlot (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (j : PacketKernel.Spot r) (b : RowSlot P B) : Position n r (B * P.count) h × Bool :=
  (((PacketKernel.memberIndex A hn s.report.1 (chosen s j) b.1).val, b.2.2), b.2.1)

theorem packed_frame_slot [LinearOrder (Name n r)] (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (XIn P B) ≤ 2 ^ w) (hc : 3 * r * Fintype.card (Name n r) ≤ 2 ^ w)
    (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N) (hr : 3 ≤ r)
    (idx : Name n r ↪ Coloring.B w) (a : Coloring.B w → PacketKernel.Spot r)
    (b : Coloring.B w → RowSlot P B) :
    packed (U := raw _) F (C.tapeIn (i := i)) (fun z j =>
      (fullBit z.1 (z.2 ∘ gather hf z.1) (.inr (frameSlot z.1 (a j) (b j)))).toNat) 165 := by
  let col (j) : Col n r := (a j, (b j).1.divNat, (b j).2.2.1, (b j).2.1)
  let k (u : Fin (3 * r)) (c : Col n r) : Name n r :=
    .inr (.inl ((PacketKernel.templateIndex hn i (PacketKernel.candidate ((Worker.index r).symm u) c.1) c.2.1).val, c.2.2))
  have hI : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w := by rw [Fintype.card_sum] at hi; omega
  have hb := C.workerTable (i := i) hw hI col ((Nat.mul_le_mul_left _ (col_card hr)).trans hc)
    (fun u c => (idx (k u c)).val)
  let slot (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (j : Coloring.B w) := frameSlot s (a j) (b j)
  have he (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (j) : key P B (.inr (.inl (slot s j))) = k s.site (col j) := by
    let name (v : Fin n) : Name n r := .inr (.inl
      ((PacketKernel.templateIndex hn v (chosen s (a j)) (b j).1.divNat).val, (b j).2.2.1, (b j).2.1))
    exact congrArg name s.cut
  have hk : packed (U := raw _) F C.input (fun s j => (idx (key P B (.inr (.inl (slot s j))))).val) 37 := by
    simpa only [he] using hb
  exact C.packed_slot hw hi hc hf slot idx hk
    (fun j => (b j).2.2.2.val + h * (b j).1.modNat.val) (fun _ _ => rfl)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}

theorem packed_frames [LinearOrder (Name n r)] [NeZero (N / 4)]
    (hw : Limits A N r (B * P.count) w) (hi : Fintype.card (XIn P B) ≤ 2 ^ w)
    (hc : 3 * r * Fintype.card (Name n r) ≤ 2 ^ w) (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)
    (hr : 3 ≤ r) (hn' : 9 * Fintype.card (A.CountBit r (B * P.count)) ≤ 2 ^ w)
    (ht : 2 ^ PacketKernel.height A (packetRows P B) < 2 ^ w) (idx : Coloring.B w → FrameSlot P A B) :
    packed (U := raw _) F (C.tapeIn (i := i)) (fun z j =>
      (C.numberInOrder.frames z.1 (z.2 ∘ gather hf z.1) (idx j)).toNat) 400 := by
  have hI : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w := by rw [Fintype.card_sum] at hi; omega
  obtain ⟨e⟩ : Nonempty (Name n r ↪ Coloring.B w) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact (Nat.le_mul_of_pos_left _ (by omega)).trans hc)
  have hpos : 1 ≤ w := by have := hw.large; omega
  let a := fun j => (idx j).1
  let b := fun j => (idx j).2
  let f (z : WithGuess P A hn M B i) (u : PacketKernel.Spot r)
      (v : PacketKernel.Frame A (packetRows P B) (countWidth P B)) :=
    (C.numberInOrder.frames z.1 (z.2 ∘ gather hf z.1) (u, v)).toNat
  apply packed.casesOn (c := 386) hpos f a b
  · intro j
    exact (C.lift hi (C.packed_enabled hw hI e a)).mono (by decide)
  intro j
  apply packed.casesOn (c := 372) hpos (fun z u v => f z u (.inr v)) a j
  · intro j
    exact (C.lift hi (C.packed_mode hw hI e a j)).mono (by decide)
  intro j
  apply packed.casesOn (c := 358) hpos (fun z u v => f z u (.inr (.inr v))) a j
  · intro j
    exact (C.packed_frame_slot hw hi hc hf hr e a j).mono (by decide)
  intro j
  apply packed.casesOn (c := 344) hpos (fun z u v => f z u (.inr (.inr (.inr v)))) a j
  · intro j
    exact (C.lift hi (C.packed_counts_frame hw hI a hn' j)).mono (by decide)
  · intro j
    exact (C.lift hi (C.packed_frame_stream hw hI ht e a j)).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Cells
open Diagonal

variable {N l n d r h : ℕ} (P : Format N l d n r h)

theorem domain_size {C : ℕ} (hl : r ^ n ≤ C * N * d) (hc : 1 ≤ C)
    (hp : Fintype.card (Position n r P.count h) ≤ 13 * C * N * d) :
    Fintype.card (Domain P) * r ≤ 100 * C * N * d := by
  have h₁ : (r ^ n / r) * r ≤ C * N * d := (Nat.div_mul_le_self ..).trans hl
  have h₂ : (SlotKey.count n r) * (P.count * h) * r ≤ 2 * (13 * C * N * d) := by
    calc
      _ = (SlotKey.count n r * r) * (P.count * h) := by ring
      _ ≤ Fintype.card (SlotKey n r) * (P.count * h) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ = 2 * Fintype.card (Position n r P.count h) := by
        simp only [SlotKey, Position, Packet, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  have h₃ : (4 * N / r) * d * r ≤ 4 * (C * N * d) := by
    calc
      _ = ((4 * N / r) * r) * d := by ring
      _ ≤ 4 * N * d := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ ≤ 4 * (C * N * d) := by
        rw [mul_assoc, mul_assoc C]
        exact Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ hc)
  simp only [Domain, SlotKey.Domain, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith only [h₁, h₂, h₃, Nat.zero_le (C * N * d)]

end OAI.LinearAlgebra.MatrixExponent.Processor.Cells
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Diagonal Controller
variable {F : Type} [Field F] [Fintype F] {N l d n r h : ℕ}

structure Window (P : Format N l d n r h) (A : Expansion F n h)
    (M : Bank (Fin n)) (B C Q w W : ℕ) : Prop where
  small : W ≤ 2 * w
  cost : 2 ^ W ≤ N * w ^ (Q + 10)
  limits : Limits A N r (B * P.count) W
  three : 3 ≤ r
  big : 100 * N ≤ 2 ^ W
  names : 3 * r * Fintype.card (Name n r) ≤ 2 ^ W
  counts : 9 * Fintype.card (A.CountBit r (B * P.count)) ≤ 2 ^ W
  stream : 2 ^ PacketKernel.height A (packetRows P B) < 2 ^ W
  frames : Fintype.card (FrameSlot P A B) ≤ 2 ^ W
  guess : Fintype.card (XIn P B) ≤ 2 ^ W
  data : Fintype.card M.Data ≤ 2 ^ W
  bits : Fintype.card (M.Bits F) ≤ 2 ^ W
  axes : 3 * r * n ≤ 2 ^ W
  rate : PacketKernel.rate A + PacketKernel.batchRate A ≤ W
  positions : Fintype.card (Position n r P.count h) ≤ 13 * C * N * d

end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Cells
open Diagonal Controller Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector

variable {F : Type} [Field F] [Fintype F] {N l n d r h B c Q w W : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) [LinearOrder (Name n r)] {i : Fin n}
  (H : Window P A M B c Q w W) (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)

omit [LinearOrder (Name n r)] in
theorem input_le (H : Window P A M B c Q w W) :
    Fintype.card (Machine.Ports N l l) ≤ 2 ^ W := by
  have hx := H.guess
  rw [Fintype.card_sum] at hx
  omega

omit [LinearOrder (Name n r)] in
theorem name_le (H : Window P A M B c Q w W) : Nonempty (Name n r ↪ Coloring.B W) :=
  Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    exact (Nat.le_mul_of_pos_left _ (by have := H.three; omega)).trans H.names)

include H in
private theorem packed_owns {J : Type} [Fintype J] (hJ : Fintype.card J ≤ Fintype.card (Name n r))
    (j : Coloring.B W → J) (z : Worker r → J → Label n r) :
    packed (U := raw _) F (C.tapeIn (i := i))
      (fun s p => (owns s.1 (z (workerAt s.1) (j p))).toNat) 131 := by
  obtain ⟨idx⟩ := name_le H
  let key (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (p : Coloring.B W) : Name n r := .inl (.inr (z (workerAt s) (j p)))
  have hk : packed (U := raw _) F (C.input (i := i)) (fun s p => (idx (key s p)).val) 37 :=
    C.workerTable H.limits (input_le H) j ((Nat.mul_le_mul_left _ hJ).trans H.names)
      (fun u t => (idx (.inl (.inr (z ((Worker.index r).symm u) t)))).val)
  have hh := C.packed_pair H.limits (input_le H) key idx hk (fun u x _ => (decide (x = u)).toNat)
  simp only [key, request, descriptor, ← Equiv.eq_symm_apply] at hh
  exact C.lift H.guess hh

include H in
theorem packed_label (j : Coloring.B W → Fin B) (g : Coloring.B W → Fin (r ^ n / r)) :
    packed (U := raw _) F (C.tapeIn (i := i)) (fun z p => (value hf z (j p) (.inl (g p))).toNat) 131 := by
  have hs : Fintype.card (Fin (r ^ n / r)) ≤ Fintype.card (Name n r) := by
    rw [Fintype.card_fin, name_card]
    have := Nat.div_le_self (r ^ n) r
    omega
  exact packed_owns C H hs g (fun u t => (labels (Layout.axis hn i u) (Layout.symbol u) t).val)

include H in
theorem packed_position (j : Coloring.B W → Fin B)
    (g : Coloring.B W → SlotKey.Domain n r P.count h) :
    packed (U := raw _) F (C.tapeIn (i := i))
      (fun z p => (value hf z (j p) (.inr (.inl (g p)))).toNat) 180 := by
  have hs : Fintype.card (Fin (SlotKey.count n r)) ≤ Fintype.card (Name n r) := by
    rw [Fintype.card_fin]
    refine (Nat.div_le_self _ _).trans ?_
    exact Fintype.card_le_of_injective (fun k : SlotKey n r => (Sum.inr (.inl k) : Name n r))
      (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
  let arg (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (p : Coloring.B W) := slot s (j p) (g p)
  let num (u : Worker r) (q : Fin (SlotKey.count n r)) :=
    (SlotKey.enumerate hn (Layout.axis hn i u) (.home (Layout.symbol u)) q).val
  let lab (u : Worker r) (q : Fin (SlotKey.count n r)) := (num u q).label
  let active (s : (WithGuess P A hn M B i)) p := owns s.1 (lab (workerAt s.1) (g p).1)
  have ha : packed (U := raw _) F C.tapeIn (fun s p => (active s p).toNat) 131 :=
    packed_owns C H hs (fun p => (g p).1) lab
  obtain ⟨idx⟩ := name_le H
  have hk : packed (U := raw _) F C.input (fun s p => (idx (key P B (.inr (.inl (arg s p))))).val) 37 :=
    C.workerTable H.limits (input_le H) (fun p => (g p).1)
      ((Nat.mul_le_mul_left _ hs).trans H.names)
      (fun u t => (idx (.inr (.inl (num ((Worker.index r).symm u) t)))).val)
  let off p := (g p).2.2.val + h * (finProdFinEquiv (j p, (g p).2.1)).val
  have hd := C.packed_slot H.limits H.guess H.names hf arg idx hk off (fun _ _ => rfl)
  have hb := packed.const (U := raw _) F (C.tapeIn (i := i)) (fun _ : Coloring.B W => 0)
    (m := 0) (by rw [pow_zero, mul_one]; exact H.guess)
  have h1 : 1 < 2 ^ W := Nat.one_lt_pow (by have := H.limits.large; omega) (by decide)
  have ht := hb.select ha hd hb (fun _ _ => pow_pos (by decide) _)
    (fun s p => by cases active s p <;> simp [h1])
  convert ht.mono (n := 180) (by decide) using 1
  funext z p
  change (if active z p then fullBit z.1 (z.2 ∘ gather hf z.1) (.inr (arg z.1 p)) else false).toNat = _
  cases active z p <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Cells
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Cells
open Diagonal Controller Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector

variable {F : Type} [Field F] [Fintype F] {N l n d r h B c Q w W : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) [LinearOrder (Name n r)] [NeZero r]
  {i : Fin n} (H : Window P A M B c Q w W) (he : P.which = (Format.prescribed d h P.count P.colors).which)
  (hf : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N)

include H in
private theorem packed_value (j : Coloring.B W → Fin B) (t : Coloring.B W → Domain P) :
    packed (U := raw _) F (C.tapeIn (i := i)) (fun z p => (value hf z (j p) (t p)).toNat) 540 := by
  have hw : 1 ≤ W := by have := H.limits.large; omega
  apply packed.casesOn (c := 526) hw (fun (z : (WithGuess P A hn M B i)) j t => (value hf z j t).toNat) j t
  · exact fun g => (packed_label C H hf j g).mono (by decide)
  · intro g
    apply packed.casesOn (c := 512) hw (fun (z : (WithGuess P A hn M B i)) j t => (value hf z j (.inr t)).toNat) j g
    · exact fun t => (packed_position C H hf j t).mono (by decide)
    · intro t
      obtain ⟨idx⟩ := name_le H
      exact PinIndex.packed_read C H.limits (input_le H) H.big H.guess idx hf
        (fun p => (t p).1.val) (fun p => (finProdFinEquiv (j p, (t p).2)).val)

private def findCell (addr : Address P M) (k : M.Data) : Unit ⊕ (Fin B × Domain P) :=
  if hj : k.2.1.val < B then
    match lookup addr k.1 k.2.2 with
    | some p => .inr (⟨k.2.1.val, hj⟩, p)
    | none => .inl ()
  else .inl ()

private def found (z : (WithGuess P A hn M B i)) : Unit ⊕ (Fin B × Domain P) → Bool
  | .inl _ => false
  | .inr t => value hf z t.1 t.2

variable (addr : Address P M) (hidx : C.index = index hn he hf addr)

omit [LinearOrder (Name n r)] [NeZero r] in
include hidx in
private theorem active_cell (z : (WithGuess P A hn M B i)) (k : M.Data) :
    C.bankData z.1 (z.2 ∘ gather hf z.1) k =
      if k.1 = PinIndex.axis z.1 then found hf z (findCell addr k) else false := by
  rw [bank_read hn he hf addr C _ _ hidx]
  by_cases haxis : k.1 = PinIndex.axis z.1
  · rw [ite_eq_left haxis]
    unfold findCell
    by_cases hj : k.2.1.val < B
    · rw [dite_eq_left ⟨hj, haxis⟩, dite_eq_left hj]
      cases lookup addr k.1 k.2.2
      · rfl
      · exact probe_value C he hf _ _ _
    · rw [dite_eq_right (fun h => hj h.1), dite_eq_right hj]; rfl
  · rw [dite_eq_right (fun h => haxis h.2), ite_eq_right haxis]

include H hidx in
theorem packed_bank (k : Coloring.B W → M.Data) :
    packed (U := raw _) F (C.tapeIn (i := i)) (fun z j =>
      (C.bankData z.1 (z.2 ∘ gather hf z.1) (k j)).toNat) 570 := by
  have hw : 1 ≤ W := by have := H.limits.large; omega
  have z0 := packed.const (U := raw _) F (C.tapeIn (i := i)) (fun _ : Coloring.B W => 0)
    (m := 0) (by rw [pow_zero, mul_one]; exact H.guess)
  have ht : packed (U := raw _) F (C.tapeIn (i := i))
      (fun z j => (found hf z (findCell addr (k j))).toNat) 554 := by
    apply packed.casesOn (c := 540) hw (fun (z : (WithGuess P A hn M B i)) (_ : Unit) t => (found hf z t).toNat)
      (fun _ => ()) (fun j => findCell addr (k j))
    · exact fun _ => z0.mono (by decide)
    · exact fun t => packed_value C H hf (fun j => (t j).1) (fun j => (t j).2)
  let m (z : (WithGuess P A hn M B i)) j := if (k j).1 = PinIndex.axis z.1 then 1 else 0
  have hm : packed (U := raw _) F (C.tapeIn (i := i)) m 39 :=
    C.lift H.guess (C.workerTable H.limits (input_le H) (fun j => (k j).1)
      (by rw [Fintype.card_fin]; exact H.axes)
      (fun u j => if j = Layout.axis hn i ((Worker.index r).symm u) then 1 else 0))
  have h1 : 1 < 2 ^ W := Nat.one_lt_pow (by omega) (by decide)
  have hg := z0.select hm ht z0
    (fun _ _ => pow_pos (by decide) _) (fun _ _ => by unfold m; split <;> omega)
  convert hg.mono (n := 570) (by decide) using 1
  funext z j
  rw [active_cell C he hf addr hidx]
  by_cases hv : (k j).1 = PinIndex.axis z.1 <;> simp [m, hv]

end OAI.LinearAlgebra.MatrixExponent.Processor.Cells
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Controller Install
variable {F : Type} [Field F] [Fintype F] {N l n d r h B K Q w W : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h} {hn : 2 ≤ n}

private theorem rows_fit : packetRows P B < 2 ^ countWidth P B := by
  apply lt_of_lt_of_le _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  apply Nat.lt_succ_of_le
  calc
    _ ≤ (r ^ n) ^ 2 * (B * P.count) := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    _ = _ := by simp [Packet, Template, Label, pow_two]

private theorem Window.batch (H : Window P A M B K Q w W) (i : Fin n) :
    Weight F (PacketKernel.batch (p := packetRows P B) (w := countWidth P B) (r := r) A i)
      (2 ^ W * (100 + W) ^ 7) := by
  let p := packetRows P B
  have hb : countWidth P B ≤ W * 8 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact H.limits.packets
  have hn : 1 + p ≤ 2 ^ PacketKernel.height A p := by
    rw [add_comm]
    exact (Nat.le_mul_of_pos_right _ (by unfold PacketKernel.rowSize; omega)).trans
      (PacketKernel.height_bounds A p).1
  have hframe : 1 + p ≤ Fintype.card (PacketKernel.Frame A p (countWidth P B)) := by
    apply hn.trans
    simp only [PacketKernel.Frame, PacketKernel.Given, Fintype.card_sum, PackCode.Index,
      Fintype.card_fin]
    omega
  have hdim : r ^ 2 * (1 + p) ≤ 2 ^ W := by
    refine le_trans ?_ H.frames
    rw [Fintype.card_prod, PacketKernel.card_spot]
    exact Nat.mul_le_mul (by omega) hframe
  have hr : PacketKernel.batchRate A ≤ 100 + W := by have := H.rate; omega
  have hw : 1 + countWidth P B ≤ (100 + W) ^ 2 := by nlinarith
  refine (PacketKernel.batch_net A i (rows_fit (P := P) (B := B))).mono ?_
  calc
    _ = (r ^ 2 * (1 + p)) * PacketKernel.batchRate A * (1 + countWidth P B) ^ 3 := by unfold p; ring
    _ ≤ 2 ^ W * (100 + W) * ((100 + W) ^ 2) ^ 3 := by gcongr
    _ = _ := by ring

private theorem frame_budget {a b c W : ℕ} (h : b ≤ a) (hc : a < c) :
    2 ^ W * (100 + W) ^ a + 2 ^ W * (100 + W) ^ b ≤ 2 ^ W * (100 + W) ^ c := by
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (100 + W) ^ a * 2 := by rw [mul_two]; gcongr
    _ ≤ (100 + W) ^ (a + 1) := by rw [pow_succ]; gcongr; omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hc

namespace Controller
open OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable (C : Controller P A hn M B) [LinearOrder (Name n r)] [NeZero (N / 4)]

theorem frame_cost (H : Window P A M B K Q w W) (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)
    (i : Fin n) :
    ∃ f, Weight F f (2 ^ W * (100 + W) ^ 403) ∧ ∀ z : WithGuess P A hn M B i,
      f (C.tapeIn z) = PacketKernel.batch A i (C.numberInOrder.frames z.1 (z.2 ∘ gather hf z.1)) := by
  have hW : 1 ≤ W := by have := H.limits.large; omega
  obtain ⟨f, hnet, he⟩ := packed.output hW H.guess H.frames
    (fun z : WithGuess P A hn M B i => C.numberInOrder.frames z.1 (z.2 ∘ gather hf z.1))
    (C.packed_frames H.limits H.guess H.names hf H.three H.counts H.stream)
  refine ⟨_, (hnet.weight (H.batch i)).mono ?_, fun z => congrArg (PacketKernel.batch A i) (he z)⟩
  exact frame_budget (by decide) (by decide)

end Controller
end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal Classical Install OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B c Q w W : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) [LinearOrder (Name n r)] [NeZero r]

private theorem bank_bound {D X Y Z p : ℕ} (hx : X ≤ 2 ^ D) (hy : Y ≤ 2 ^ D)
    (hb : Z ≤ 2 ^ D * (100 + D) ^ Q) (hp : p < 650) :
    5 * X + 2 ^ D * (100 + D) ^ p + (X + 2 * Y + Y) + Z ≤ 2 ^ D * (100 + D) ^ (Q + 650) := by
  let K := 2 ^ D * (100 + D) ^ (Q + 649)
  have ht (j : ℕ) (hj : j ≤ Q + 649) : 2 ^ D * (100 + D) ^ j ≤ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)
  have h₁ : 2 ^ D ≤ K := by simpa only [pow_zero, mul_one] using ht 0 (by omega)
  have h₂ := ht p (by omega)
  have h₃ := ht Q (by omega)
  calc
    _ ≤ K * 11 := by omega
    _ ≤ K * (100 + D) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold K; rw [mul_assoc, ←pow_succ]

theorem bank_net (H : Window P A M B c Q w W)
    (he : P.which = (Format.prescribed d h P.count P.colors).which)
    (hf : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N)
    (addr : Cells.Address P M) (hidx : C.index = Cells.index hn he hf addr)
    (hM : M.budget F ≤ 2 ^ W * (100 + W) ^ Q) (i : Fin n) :
    ∃ g, Weight F g (2 ^ W * (100 + W) ^ (Q + 650)) ∧ ∀ z : WithGuess P A hn M B i,
      g (C.tapeIn z) = M.result F (Sum.elim (C.bankData z.1 (z.2 ∘ gather hf z.1)) z.1.script) := by
  let f (z : WithGuess P A hn M B i) := C.bankData z.1 (z.2 ∘ gather hf z.1)
  obtain ⟨g, hg, heq⟩ := packed.output (by have := H.limits.large; omega) H.guess H.data f
    (Cells.packed_bank C H he hf addr hidx)
  let p (j : M.Bits F) : XIn P B := .inl (.inl (M.literalPort F l r C.literal (.inr (.inr j))))
  have hv := (hg.pair ((BNet.id F _).pull p)).weight (M.net F)
  refine ⟨_, hv.mono (bank_bound H.guess H.bits hM (by decide)), fun z => ?_⟩
  have hs : C.tapeIn z ∘ p = z.1.script := by
    funext j
    exact M.literalCode_script F l r C.literal _ j
  change M.result F (Sum.elim (g (C.tapeIn z)) (C.tapeIn z ∘ p)) = _
  rw [hs, heq]

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Classical Diagonal Install Finset
variable {F : Type} [Field F] [Fintype F] {N l n d r h B K Q w W : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) [LinearOrder (Name n r)] [NeZero (N / 4)] [NeZero (3 * r)]
  (hf : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N) {i : Fin n}

def checked (W : ℕ) (z : (WithGuess P A hn M B i)) : F :=
  if C.pass z.1 W z.2 then
    Pin.mask F (workerAt z.1) (C.code (some (z.1.site, z.1.script))) (localPins z.1 (z.2 ∘ gather hf z.1))
  else 0

def bankValue (z : (WithGuess P A hn M B i)) : F :=
  M.result F (Sum.elim (C.bankData z.1 (z.2 ∘ gather hf z.1)) z.1.script)

private def packetValue (z : (WithGuess P A hn M B i)) : F :=
  PacketKernel.batch A i (C.numberInOrder.frames z.1 (z.2 ∘ gather hf z.1))

omit [NeZero (3 * r)] in
private theorem expanded (hw : N ≤ 2 ^ W)
    (hP : P.which = (Format.prescribed d h P.count P.colors).which) (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) :
    (if C.relay s then 1 else 0) * (∑ x : Guess P B → Bool,
      C.checked hf W (s, x) * (C.bankValue hf (s, x) * C.packetValue hf (s, x))) =
      C.numberInOrder.site s.site s.script s.report s.physical := by
  rw [C.numberInOrder.site_eq s hP]
  have he : C.numberInOrder.relay s ↔ C.relay s := Iff.rfl
  simp only [he, ite_mul, one_mul, zero_mul]
  apply if_congr Iff.rfl _ rfl
  rw [← C.sum_pass hf s hw]
  apply sum_congr rfl
  intro x _
  simp only [checked, ite_mul, zero_mul]
  rfl

private theorem combined_budget {x y z a b c t e : ℕ} (hx : x ≤ 2 ^ W) (hy : y ≤ 2 ^ W)
    (hz : z ≤ 2 ^ W) (ha : a ≤ t) (hb : b ≤ t) (hc : c ≤ t) (he : t < e) :
    5 * x + (2 ^ W * (100 + W) ^ a + 16) +
      (5 * y + 2 ^ W * (100 + W) ^ b + (5 * y + 2 ^ W * (100 + W) ^ t + 2 ^ W * (100 + W) ^ c) + z) ≤
      2 ^ W * (100 + W) ^ e := by
  let m := 2 ^ W * (100 + W) ^ t
  have hm : 0 < m := by unfold m; positivity
  have hh : 2 ^ W ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
  have h (j : ℕ) (hj : j ≤ t) : 2 ^ W * (100 + W) ^ j ≤ m :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)
  have := h _ ha
  have := h _ hb
  have := h _ hc
  calc
    _ ≤ m * 100 := by omega
    _ ≤ m * (100 + W) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ W * (100 + W) ^ (t + 1) := by rw [pow_succ, ← mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)

theorem handles [NeZero r] (H : Window P A M B K Q w W)
    (he : P.which = (Format.prescribed d h P.count P.colors).which)
    (hf : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N)
    (addr : Cells.Address P M) (hidx : C.index = Cells.index hn he hf addr)
    (hM : M.budget F ≤ 2 ^ W * (100 + W) ^ Q) (i : Fin n) :
    ∃ g, Weight F g (2 ^ W * (100 + W) ^ (Q + 660)) ∧ C.numberInOrder.Handles i g := by
  have hi := H.guess
  rw [Fintype.card_sum] at hi
  have hi' : Fintype.card (Machine.Ports N l l) ≤ 2 ^ W := by omega
  have hu : Fintype.card (Guess P B) ≤ 2 ^ W := by omega
  obtain ⟨idx⟩ : Nonempty (Name n r ↪ Coloring.B W) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact (Nat.le_mul_of_pos_left _ (by have := H.three; omega)).trans H.names)
  obtain ⟨g, hg, hg'⟩ := C.relay_net H.limits hi' i
  obtain ⟨a, ha, ha'⟩ := C.private_net (i := i) H.limits hi' H.big H.guess H.names idx hf
  obtain ⟨b, hb, hb'⟩ := C.bank_net H he hf addr hidx hM i
  obtain ⟨c, hc, hc'⟩ := C.frame_cost H hf i
  have hpublic := hg.weight (Weight.dense F Unit (fun x => if x () then 1 else 0))
  have htotal := hpublic.mul (ha.mul (hb.mul hc)).sum_right
  refine ⟨_, htotal.mono ?_, ?_⟩
  · rw [Fintype.card_unit]
    exact combined_budget hi' H.guess hu (by omega) (by omega) (by omega) (by omega)
  · intro j script R y hcut hfeas
    let s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i :=
      ⟨j, script, R, y, hcut, hfeas⟩
    change (if g (C.input s) () then 1 else 0) *
      (∑ x : Guess P B → Bool, a (C.tapeIn (s, x)) * (b (C.tapeIn (s, x)) * c (C.tapeIn (s, x)))) =
        C.numberInOrder.site s.site s.script s.report s.physical
    simp only [hg', decide_eq_true_eq, ha', hb', hc']
    exact C.expanded hf H.limits.bits he s

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Diagonal Controller
variable {F : Type} [Field F] [Fintype F] {N l d B n r h C : ℕ}

theorem Bank.data_le_budget (M : Bank (Fin n)) (F : Type) [Field F] [Fintype F] :
    Fintype.card M.Data ≤ M.budget F := by
  simp only [Bank.Data, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Bank.budget]
  apply Finset.sum_le_sum
  intro i _
  have : 0 < templateCost F := by unfold templateCost; positivity
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ this)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

namespace Window

theorem position_card (n r a h : ℕ) :
    Fintype.card (Position n r a h) = (r ^ n) ^ 2 * 2 ^ n * h * a := by
  simp [Position, Packet, Template, Label, Spectral.Cube]
  ring

theorem position_bound (hp : (r ^ n) ^ 2 * 2 ^ n * h ≤ C * N * d) :
    Fintype.card (Position n r (rounds n r h (12 * (C * N * d))) h) ≤ 13 * C * N * d := by
  let M := (r ^ n) ^ 2 * 2 ^ n * h
  rw [position_card]
  have he : rounds n r h (12 * (C * N * d)) = 12 * (C * N * d) / M + 1 := by
    simp [rounds, Label, Spectral.Cube, M]
  rw [he]
  change M * (12 * (C * N * d) / M + 1) ≤ _
  rw [mul_add, mul_one]
  exact (Nat.add_le_add (Nat.mul_div_le _ _) hp).trans_eq (by ring)

variable (P : Format N l d n r h)

theorem total_positions (hpos : Fintype.card (Position n r P.count h) ≤ 13 * C * N * d)
    (hB : B * d ≤ 4 * r) : Fintype.card (Position n r (B * P.count) h) ≤ 52 * C * N * r := by
  calc
    _ = B * Fintype.card (Position n r P.count h) := by rw [position_card, position_card]; ring
    _ ≤ B * (13 * C * N * d) := Nat.mul_le_mul_left _ hpos
    _ = 13 * C * N * (B * d) := by ring
    _ ≤ 13 * C * N * (4 * r) := Nat.mul_le_mul_left _ hB
    _ = _ := by ring

variable (hp : Fintype.card (Position n r (B * P.count) h) ≤ 52 * C * N * r)

include hp in
theorem packet_bound (hh : 0 < h) : Fintype.card (Packet n r (B * P.count)) ≤ 52 * C * N * r := by
  refine le_trans ?_ hp
  rw [Fintype.card_prod (Packet n r (B * P.count))]
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  exact Nat.le_mul_of_pos_right _ Fintype.card_pos

include hp in
theorem rows_bound (hh : 0 < h) (hr : 0 < r) : r ^ 2 * packetRows P B ≤ 52 * C * N := by
  apply Nat.le_of_mul_le_mul_right _ hr
  calc
    _ = (PacketKernel.templates n r * r ^ 3) * (B * P.count) := by unfold packetRows; ring
    _ ≤ (r ^ n) ^ 2 * (B * P.count) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = Fintype.card (Packet n r (B * P.count)) := by simp [Packet, Template, Label, pow_two]
    _ ≤ _ := packet_bound P hp hh

include hp in
theorem guess_bound (hl : l ≤ N) (hr : 0 < r) :
    Fintype.card (XIn P B) ≤ (16 + 104 * C) * N := by
  have hs : Fintype.card (SlotKey.Domain n r (B * P.count) h) ≤ 104 * C * N := by
    apply Nat.le_of_mul_le_mul_right _ hr
    calc
      _ = (Fintype.card (SlotKey n r) / r * r) * (B * P.count * h) := by
        simp only [SlotKey.Domain, Fintype.card_prod, Fintype.card_fin, SlotKey.count]
        ring
      _ ≤ Fintype.card (SlotKey n r) * (B * P.count * h) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = 2 * Fintype.card (Position n r (B * P.count) h) := by
        simp only [SlotKey, Position, Packet, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        ring
      _ ≤ 2 * (52 * C * N * r) := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  have hi : Fintype.card (PinIndex.Domain N l r) ≤ l + 12 * N := by
    simp only [PinIndex.Domain, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [show 4 * N / r * (3 * r) = 3 * (4 * N / r * r) by ring]
    have := Nat.div_mul_le_self (4 * N) r
    omega
  rw [Fintype.card_sum, Fintype.card_sum (α := PinIndex.Domain N l r), add_mul]
  have ht : Fintype.card (Machine.Ports N l l) ≤ 3 * N := by simp [Machine.Ports]; omega
  omega

end Window
end OAI.LinearAlgebra.MatrixExponent.Processor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Diagonal Controller Filter
variable {F : Type} [Field F] [Fintype F] {N l d B n r h C Q w W : ℕ}

private theorem rough_keys (hn : 2 ≤ n) (hr : 1 ≤ r) (hp : r ^ (16 * n) ≤ N) :
    3 * r * Fintype.card (Name n r) ≤ 9 * (6 + 2 * 2 ^ n) * N ∧
    Fintype.card (Query n r) ≤ 9 * (6 + 2 * 2 ^ n) * N := by
  let T := (r ^ n) ^ 2
  have ht (j : ℕ) (hj : j ≤ n * 2) : r ^ j ≤ T := by
    unfold T; rw [← pow_mul]
    exact Nat.pow_le_pow_right hr hj
  have h₁ : r * r ^ n ≤ T := by rw [← pow_succ']; exact ht _ (by omega)
  have h₂ : r ^ n ≤ T := ht _ (by omega)
  have h₃ : r ^ 3 ≤ T := ht _ (by omega)
  have h₄ : 1 ≤ T := ht 0 (by omega)
  have h₅ : r ^ 2 * T ≤ N := by
    unfold T
    rw [← pow_mul, ← pow_add]
    exact (Nat.pow_le_pow_right hr (by omega)).trans hp
  have ha : Fintype.card (Name n r) + 1 ≤ (6 + 2 * 2 ^ n) * T := by
    rw [name_card]
    change 3 * r * r ^ n + r ^ n + T * 2 ^ n * 2 + r ^ 3 + 1 ≤ _
    nlinarith only [h₁, h₂, h₃, h₄]
  have hb : (3 * r) * (3 * r) * (Fintype.card (Name n r) + 1) ≤ 9 * (6 + 2 * 2 ^ n) * N := by
    calc
      _ ≤ (3 * r) * (3 * r) * ((6 + 2 * 2 ^ n) * T) := Nat.mul_le_mul_left _ ha
      _ = 9 * (6 + 2 * 2 ^ n) * (r ^ 2 * T) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₅
  constructor
  · exact (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_succ _)).trans hb
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, ← mul_assoc]
    exact hb

private def threshold (A : Expansion F n h) (C : ℕ) :=
  100000000 + 3 * n + 9 * (6 + 2 * 2 ^ n) + (16 + 104 * C) +
  PacketKernel.rate A + PacketKernel.batchRate A + 512 * PacketKernel.rowSize A +
  36 * Fintype.card A.I + 15 * PacketKernel.frameRate A * (52 * C + 1) +
  2 * PacketKernel.rowSize A * (52 * C + 1)

private theorem finite_window (P : Format N l d n r h) (A : Expansion F n h) (hn : 2 ≤ n)
    (M : Bank (Fin n)) (S : Controller P A hn M B) (hh : 0 < h)
    (hN : N = 2 ^ w) (hr : 3 ≤ r) (hp : r ^ (16 * n) ≤ N) (hl : l ≤ N)
    (hpos : Fintype.card (Position n r P.count h) ≤ 13 * C * N * d) (hB : B * d ≤ 4 * r)
    (hM : M.budget F ≤ N * w ^ Q) (hT : threshold A C ≤ w)
    (hW : w ≤ W) (hs : W ≤ 2 * w) (hu : 2 ^ W ≤ N * w ^ (Q + 10)) (hd : N * w ^ (Q + 4) ≤ 2 ^ W) :
    Window P A M B C Q w W := by
  unfold threshold at hT
  have hw : 100000000 ≤ w := by omega
  have hNr : 0 < N := by rw [hN]; positivity
  have hNw : w < N := by rw [hN]; exact Nat.lt_two_pow_self
  have hr' : 0 < r := by omega
  have hpow (j : ℕ) (hj : j ≤ 16 * n) : r ^ j ≤ N := (Nat.pow_le_pow_right hr' hj).trans hp
  have hrN : r ≤ N := by simpa using hpow 1 (by omega)
  have hr₂ := hpow 2 (by omega)
  have hr₃ := hpow 3 (by omega)
  have spaces (k : ℕ) (hk : k < Q + 4) : N * w ^ k < 2 ^ W :=
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) hk) hNr).trans_le hd
  have hcap : N * w < 2 ^ W := by simpa using spaces 1 (by omega)
  have constant (k : ℕ) (hk : k ≤ w) : k * N ≤ 2 ^ W :=
    (Nat.mul_le_mul_right N hk).trans (by rw [mul_comm]; exact hcap.le)
  have hNV : N ≤ 2 ^ W := by simpa using constant 1 (by omega)
  have htot := Window.total_positions P hpos hB
  have hpack := Window.packet_bound P htot hh
  have hrow := Window.rows_bound P htot hh hr'
  have hrow' : r ^ 2 * (1 + packetRows P B) ≤ (52 * C + 1) * N := by rw [mul_add, add_mul]; omega
  have hpack' : Fintype.card (Packet n r (B * P.count)) < N ^ 3 := by
    apply hpack.trans_lt
    calc
      _ ≤ 52 * C * N * N := Nat.mul_le_mul_left _ hrN
      _ < N * N * N := by gcongr; omega
      _ = _ := by ring
  have hcnt : countWidth P B ≤ 3 * w := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm 3, pow_mul, ← hN]
    exact hpack'
  have hc : 9 * Fintype.card (A.CountBit r (B * P.count)) ≤ 2 ^ W := by
    rw [Fintype.card_prod, Fintype.card_prod (Class r) A.I, Fintype.card_fin,
      show Fintype.card (Class r) = r ^ 3 by simp [Class]; ring]
    calc
      _ ≤ 9 * (N * Fintype.card A.I * (3 * w)) := by gcongr
      _ = (27 * Fintype.card A.I) * N * w := by ring
      _ ≤ w * N * w := by gcongr; omega
      _ ≤ _ := by rw [show w * N * w = N * w ^ 2 by ring]; exact (spaces 2 (by omega)).le
  have hkeys := rough_keys hn (by omega) hp
  have hkey := constant (9 * (6 + 2 * 2 ^ n)) (by omega)
  refine ⟨hs, hu, ?_, hr, constant _ (by omega), hkeys.1.trans hkey, hc, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega, hpos⟩
  · refine ⟨by omega, by omega, hNV, hr', hp.trans hNV, ?_, by omega, ?_, ?_, hkeys.2.trans hkey,
      by omega⟩
    · rw [mul_pow]
      exact (Nat.mul_le_mul_left _ (hpow 5 (by omega))).trans (constant _ (by omega))
    · intro i z
      have hz : A.cross z i ≤ PacketKernel.reserve A := PacketKernel.width_le A z i true
      unfold Expansion.chargeBits PacketKernel.rowSize PacketKernel.prefixSize at *
      omega
    · exact hpack'.trans_le ((Nat.pow_le_pow_left hNV 3).trans
        (Nat.pow_le_pow_right (by positivity) (by decide)))
  · have hsl : 1 + packetRows P B ≤ (52 * C + 1) * N :=
      (Nat.le_mul_of_pos_left _ (by positivity)).trans hrow'
    calc
      _ ≤ 2 * ((packetRows P B + 1) * PacketKernel.rowSize A) := (PacketKernel.height_bounds A _).2
      _ ≤ 2 * (((52 * C + 1) * N) * PacketKernel.rowSize A) := by gcongr; omega
      _ = N * (2 * PacketKernel.rowSize A * (52 * C + 1)) := by ring
      _ ≤ N * w := by gcongr; omega
      _ < _ := hcap
  · rw [Fintype.card_prod, PacketKernel.card_spot]
    calc
      _ ≤ 3 * r ^ 2 * (PacketKernel.frameRate A * (1 + packetRows P B) * (1 + countWidth P B)) :=
        Nat.mul_le_mul_left _ (PacketKernel.frame_width A)
      _ = 3 * PacketKernel.frameRate A * (r ^ 2 * (1 + packetRows P B)) * (1 + countWidth P B) := by ring
      _ ≤ 3 * PacketKernel.frameRate A * ((52 * C + 1) * N) * (5 * w) := by gcongr; omega
      _ = (15 * PacketKernel.frameRate A * (52 * C + 1)) * N * w := by ring
      _ ≤ w * N * w := by gcongr; omega
      _ ≤ _ := by rw [show w * N * w = N * w ^ 2 by ring]; exact (spaces 2 (by omega)).le
  · exact (Window.guess_bound P htot hl hr').trans (constant _ (by omega))
  · exact (M.data_le_budget F).trans (hM.trans (spaces Q (by omega)).le)
  · have := S.literal
    omega
  · rw [mul_right_comm]
    exact (Nat.mul_le_mul_left _ hrN).trans (constant _ (by omega))

theorem window (n h C Q : ℕ) (hn : 2 ≤ n) (hh : 0 < h) (hC : 4 ≤ C)
    (A : Expansion F n h) :
    ∀ᶠ w : ℕ in atTop,
      let N := 2 ^ w
      let r := 2 ^ (w / (16 * n))
      let d := 2 ^ (w / (32 * n))
      let l := N / 2048
      let B := (3 * r + d - 1) / d
      ∀ fa : Machine.Ports N l l → Label n r,
        let P := Format.prescribed d h (rounds n r h (12 * (C * N * d))) fa
        ∀ M : Bank (Fin n), M.budget F ≤ N * w ^ Q → Nonempty (Controller P A hn M B) →
          ∃ W, Window P A M B C Q w W := by
  obtain ⟨δ, _, hs⟩ := Diagonal.scales C n h (Fintype.card A.I) hC hn
  filter_upwards [hs, eventually_ge_atTop (threshold A C), eventually_ge_atTop (32 * n),
    poly_bound (Q + 4) 1 (by decide)] with w hs hT hw he
  intro N r d l B fa P M hM hS
  obtain ⟨hd, hd', _⟩ := batch_floor w n
  have sc : Scales C n h (Fintype.card A.I) N r l l d 0 B :=
    hs.2 d 0 hd hd' (by simp)
  have hr : 3 ≤ r := by
    have h₁ : 2 ≤ w / (16 * n) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact (show 3 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) h₁)
  have hp : r ^ (16 * n) ≤ N := by
    unfold r N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self w (16 * n))
  have hw' : 2 ≤ w := by omega
  let j := Nat.clog 2 (w ^ (Q + 4))
  have hj : j ≤ w := Nat.clog_le_of_le_pow (by simpa only [Nat.div_one] using he)
  have hlog := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w ^ (Q + 4))).le
  have hhigh : 2 ^ j ≤ w ^ (Q + 10) := calc
    _ ≤ 2 ^ (Nat.log 2 (w ^ (Q + 4)) + 1) := Nat.pow_le_pow_right (by decide) hlog
    _ ≤ w ^ (Q + 4) * w := by rw [pow_succ]; exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) hw'
    _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨w + j, finite_window P A hn M hS.some hh rfl hr hp (Nat.div_le_self _ _)
    (Window.position_bound sc.padding) sc.copies hM hT (by omega) (by omega) ?_ ?_⟩
  · rw [pow_add]; exact Nat.mul_le_mul_left N hhigh
  · rw [pow_add (2 : ℕ)]; exact Nat.mul_le_mul_left N (Nat.le_pow_clog (by decide) _)

end OAI.LinearAlgebra.MatrixExponent.Processor
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Filter

variable {F : Type} [Field F] [Fintype F]

private theorem fit_window {N w W Q s : ℕ} (hs : W ≤ 2 * w) (hb : 2 ^ W ≤ N * w ^ (Q + 10))
    (hw : 200 ≤ w) : 2 ^ W * (100 + W) ^ (Q + s) ≤ N * w ^ ((Q + 10) + 2 * (Q + s)) := by
  rw [pow_add w, pow_mul, ← mul_assoc]
  exact Nat.mul_le_mul hb (Nat.pow_le_pow_left (by nlinarith : 100 + W ≤ w ^ 2) _)

theorem control (F : Type) [Field F] [Fintype F] : ControlBound F := by
  classical
  intro n h K Q hn hh hK A
  let t := (Q + 10) + 2 * (Q + 660)
  refine ⟨max t 5 + 1, ?_⟩
  filter_upwards [window n h K Q hn hh hK A, dispatch_scale A hn K t,
    eventually_ge_atTop 200] with w getW dispatch hw
  intro N r d l B fa hf _ P M hm hlabel hroom hex
  obtain ⟨W, H⟩ := getW fa M hm hex
  have hr : 0 < r := lt_of_lt_of_le (by decide) H.three
  let _ : NeZero r := ⟨hr.ne'⟩
  let _ : NeZero (3 * r) := ⟨by omega⟩
  have hn4 : 0 < N / 4 := by have := hex.some.links; have := Nat.le_pow (a := 3 * r) (by decide : 0 < 2); omega
  let _ : NeZero (N / 4) := ⟨hn4.ne'⟩
  let e := Fintype.equivFin (Name n r)
  let _ : LinearOrder (Name n r) := LinearOrder.lift' e e.injective
  have he : P.which = (Format.prescribed d h P.count P.colors).which := rfl
  have hg : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N := hf
  have hc (i) : Nonempty (Cells.Domain P ↪ Fin (2 ^ M.width i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    apply (Nat.mul_le_mul_right_iff hr).mp
    exact (Cells.domain_size P hlabel (by omega) H.positions).trans (hroom i)
  let a : Cells.Address P M := fun i => (hc i).some
  let C := Cells.install hn he hg a hex.some
  have hwW : w ≤ W := by
    by_contra! hlt
    have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    exact hh.not_ge H.limits.bits
  have hM : M.budget F ≤ 2 ^ W * (100 + W) ^ Q :=
    hm.trans (Nat.mul_le_mul H.limits.bits (Nat.pow_le_pow_left (by omega) _))
  refine ⟨C.numberInOrder, dispatch fa M C.numberInOrder ?_⟩
  intro i
  obtain ⟨f, hf, he⟩ := C.handles H he hg a rfl hM i
  exact ⟨f, hf.mono (fit_window H.small H.cost hw), he⟩

theorem resists (F : Type) [Field F] [Finite F] (K q : ℕ) :
    Diagonal.Resists F (Cheap F K q) := by
  let _ := Fintype.ofFinite F
  exact resists_of_programmable (programmable_of_control (control F) K q)

theorem hard_of_descent {F : Type} [Field F] [Finite F] {K q : ℕ}
    (h : Diagonal.Descent F (Cheap F K q)) : Tagged.Hard F :=
  hard_of_resists (resists F K q) h

end OAI.LinearAlgebra.MatrixExponent.Processor
end
