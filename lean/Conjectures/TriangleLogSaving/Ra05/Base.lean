import Mathlib
import Conjectures.TriangleLogSaving.Rg01
import Conjectures.TriangleLogSaving.Rg02


namespace Ra05Aux

open Finset PhaseRows JR11Code JG11 Conjectures.TriangleLogSaving.Rg01Aux
open scoped Classical

private local instance : Std.Commutative (fun a b : ℕ => a ^^^ b) := ⟨Nat.xor_comm⟩
private local instance : Std.Associative (fun a b : ℕ => a ^^^ b) := ⟨Nat.xor_assoc⟩

def BijD (f : ℕ → ℕ) : Prop :=
  D.image f = rowset ∧ Set.InjOn f (↑D : Set ℕ)

def matchR (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) : Prop :=
  cut V = (row i).image f ∨ cut V = rowset \ (row i).image f

def masks : Finset (Finset ℕ) := (range 169).powerset

def EncM (f : ℕ → ℕ) (m : ℕ → Finset ℕ) : Prop :=
  BijD f ∧ (∀ i ∈ range 175, m i ∈ masks ∧ matchR f i (m i)) ∧
    ((range 175).image m).card = 175

def Enc (f : ℕ → ℕ) : Prop := ∃ m, EncM f m

def rel : Finset (Finset ℕ) :=
  D.powerset.filter fun U => U.card = 80 ∧ ∀ i ∈ range 175, Even ((row i ∩ U).card)

def R1 : Finset ℕ := D.filter fun x => jrU1.testBit x
def R2 : Finset ℕ := D.filter fun x => jrU2.testBit x

def code (x : ℕ) : ℕ :=
  (if jrU1.testBit x then 2 else 0) + (if jrU2.testBit x then 1 else 0)

def swp (k : ℕ) : ℕ := if k = 1 then 2 else if k = 2 then 1 else k

abbrev Lab := Fin 171 → Fin 16814

def fn (a : Lab) (x : ℕ) : ℕ :=
  if h : x < 171 then (a ⟨x, h⟩).val else 0

def short (a : Lab) (i : ℕ) : Prop :=
  ∃ V ∈ masks, matchR (fn a) i V ∧ V.card ≤ 80


lemma row_eq_rowBits {i : ℕ} (hi : i < 175) :
    row i = D.filter fun x => (rowBits.getD i 0).testBit x := by
  ext x
  rw [JG11.row, mem_filter, mem_filter]
  refine and_congr_right fun hx => ?_
  have hx' : x < 171 := mem_range.mp hx
  have htape : JG11.tape = jrTape := rfl
  simp only [JG11.byteAt, htape]
  exact (rowBits_testBit_eq_tape i x hi hx').symm

lemma row_card_eq {i : ℕ} (hi : i < 175) :
    (row i).card = popcnt171 (rowBits.getD i 0) := by
  rw [row_eq_rowBits hi, popcnt171_eq, JR11Code.D]

lemma rg01_data :
    rel.card = 2 ∧
    ∃ g : ℕ → ℕ, (BijD g ∧ ∀ x ∈ D, ∀ y ∈ D, x < y → g x < g y) ∧
    ∀ f : ℕ → ℕ, BijD f →
      (Enc f ↔ rel.image (fun U => U.image f) = rel.image (fun U => U.image g)) ∧
      (Enc f → ∀ i ∈ range 175,
        ∀ (S : Finset (Finset ℕ)), (∀ s, s ∈ S ↔ s ∈ masks ∧ matchR f i s) → S.card = 2) := by
  have h := Conjectures.TriangleLogSaving.Rg01
  simp only [ite_not] at h
  obtain ⟨h1, g, hg, hall⟩ := h
  refine ⟨h1, g, hg, fun f hf => ⟨(hall f hf).1, fun he i hi S hS => ?_⟩⟩
  have hcard := ((hall f hf).2 he i hi).1
  have heq : S = ((Finset.range 169).powerset.filter fun V =>
      cut V = (row i).image f ∨ cut V = rowset \ (row i).image f) := by
    ext s
    rw [hS s, mem_filter]
    rfl
  rw [heq]
  exact hcard

lemma R1_mem_rel : R1 ∈ rel := by
  rw [rel, mem_filter, mem_powerset]
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · rw [R1, JR11Code.D, ← popcnt171_eq, popcnt_U1]
  · intro i hi
    have hi' : i < 175 := mem_range.mp hi
    have heq : row i ∩ R1 = D.filter fun x => (rowBits.getD i 0 &&& jrU1).testBit x := by
      ext x
      simp only [mem_inter, row_eq_rowBits hi', R1, mem_filter, Nat.testBit_and, Bool.and_eq_true]
      tauto
    rw [heq, JR11Code.D, ← popcnt171_eq]
    have hp := rowBits_orth_U1 i hi'
    simp only [parity171, beq_eq_false_iff_ne] at hp
    exact Nat.even_iff.mpr (by omega)

lemma R2_mem_rel : R2 ∈ rel := by
  rw [rel, mem_filter, mem_powerset]
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · rw [R2, JR11Code.D, ← popcnt171_eq, popcnt_U2]
  · intro i hi
    have hi' : i < 175 := mem_range.mp hi
    have heq : row i ∩ R2 = D.filter fun x => (rowBits.getD i 0 &&& jrU2).testBit x := by
      ext x
      simp only [mem_inter, row_eq_rowBits hi', R2, mem_filter, Nat.testBit_and, Bool.and_eq_true]
      tauto
    rw [heq, JR11Code.D, ← popcnt171_eq]
    have hp := rowBits_orth_U2 i hi'
    simp only [parity171, beq_eq_false_iff_ne] at hp
    exact Nat.even_iff.mpr (by omega)

lemma R1_ne_R2 : R1 ≠ R2 := by
  intro h
  have h2 : 167 ∈ R2 := mem_filter.mpr ⟨mem_range.mpr (by omega), free_bits_U2.2.1⟩
  rw [← h, R1, mem_filter] at h2
  have h1 := free_bits_U1.2.1
  rw [h1] at h2
  exact Bool.false_ne_true h2.2

lemma rel_eq : rel = {R1, R2} := by
  symm
  apply eq_of_subset_of_card_le
  · intro U hU
    rcases mem_insert.mp hU with rfl | hU
    · exact R1_mem_rel
    · rw [mem_singleton.mp hU]; exact R2_mem_rel
  · rw [rg01_data.1, card_pair R1_ne_R2]

lemma enc_iff {f : ℕ → ℕ} (hf : BijD f) :
    Enc f ↔ ({R1.image f, R2.image f} : Finset (Finset ℕ)) = {R1.image q, R2.image q} := by
  obtain ⟨-, g, hg, hall⟩ := rg01_data
  have hgq : ∀ x ∈ D, g x = q x := fun x hx => identify hg.1.1 hg.2 hx
  have i1 : R1.image g = R1.image q :=
    image_congr (fun x hx => hgq x (mem_filter.mp (mem_coe.mp hx)).1)
  have i2 : R2.image g = R2.image q :=
    image_congr (fun x hx => hgq x (mem_filter.mp (mem_coe.mp hx)).1)
  rw [(hall f hf).1, rel_eq, image_insert, image_singleton, image_insert, image_singleton, i1, i2]

lemma enc_bij {f : ℕ → ℕ} (he : Enc f) : BijD f := by
  obtain ⟨m, hm⟩ := he
  exact hm.1

lemma pair_cases {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b} : Finset α) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h' := congrArg (fun s : Finset α => (s : Set α)) h
  simp only [coe_pair] at h'
  exact Set.pair_eq_pair_iff.mp h'

lemma classMap {f : ℕ → ℕ} (hf : BijD f) (he : Enc f) :
    (∀ x ∈ D, ∀ y ∈ D, q y = f x → code y = code x) ∨
    (∀ x ∈ D, ∀ y ∈ D, q y = f x → code y = swp (code x)) := by
  have h := (enc_iff hf).mp he
  have mf : ∀ (R : Finset ℕ), R ⊆ D → ∀ x ∈ D, (f x ∈ R.image f ↔ x ∈ R) := by
    intro R hR x hx
    exact ⟨fun h' => by
      obtain ⟨x', hx', e⟩ := mem_image.mp h'
      rw [← hf.2 (hR hx') hx e]; exact hx', mem_image_of_mem f⟩
  have mq : ∀ (R : Finset ℕ), R ⊆ D → ∀ y ∈ D, (q y ∈ R.image q ↔ y ∈ R) := by
    intro R hR y hy
    exact ⟨fun h' => by
      obtain ⟨y', hy', e⟩ := mem_image.mp h'
      rw [← distinct (hR hy') hy e]; exact hy', mem_image_of_mem q⟩
  have s1 : R1 ⊆ D := filter_subset _ _
  have s2 : R2 ⊆ D := filter_subset _ _
  rcases pair_cases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left
    intro x hx y hy hxy
    have t1 : jrU1.testBit y = true ↔ jrU1.testBit x = true := by
      simpa only [R1, mem_filter, hx, hy, true_and] using
        (by rw [← mq R1 s1 y hy, ← mf R1 s1 x hx, hxy, e1] : y ∈ R1 ↔ x ∈ R1)
    have t2 : jrU2.testBit y = true ↔ jrU2.testBit x = true := by
      simpa only [R2, mem_filter, hx, hy, true_and] using
        (by rw [← mq R2 s2 y hy, ← mf R2 s2 x hx, hxy, e2] : y ∈ R2 ↔ x ∈ R2)
    simp only [code, t1, t2]
  · right
    intro x hx y hy hxy
    have t1 : jrU2.testBit y = true ↔ jrU1.testBit x = true := by
      simpa only [R1, R2, mem_filter, hx, hy, true_and] using
        (by rw [← mq R2 s2 y hy, ← mf R1 s1 x hx, hxy, e1] : y ∈ R2 ↔ x ∈ R1)
    have t2 : jrU1.testBit y = true ↔ jrU2.testBit x = true := by
      simpa only [R1, R2, mem_filter, hx, hy, true_and] using
        (by rw [← mq R1 s1 y hy, ← mf R2 s2 x hx, hxy, e2] : y ∈ R1 ↔ x ∈ R2)
    have b1 : jrU2.testBit y = jrU1.testBit x := Bool.eq_iff_iff.mpr t1
    have b2 : jrU1.testBit y = jrU2.testBit x := Bool.eq_iff_iff.mpr t2
    unfold code swp
    rw [b1, b2]
    clear b1 b2 t1 t2
    cases jrU1.testBit x <;> cases jrU2.testBit x <;> decide

lemma enc_of_perm {π : ℕ → ℕ} (hD : ∀ x ∈ D, π x ∈ D)
    (hinj : Set.InjOn π (↑D : Set ℕ))
    (hcode : ∀ x ∈ D, code (π x) = code x) : Enc (q ∘ π) := by
  have hbits : ∀ x ∈ D, jrU1.testBit (π x) = jrU1.testBit x ∧ jrU2.testBit (π x) = jrU2.testBit x := by
    intro x hx
    have hc := hcode x hx
    unfold code at hc
    cases h1 : jrU1.testBit x <;> cases h2 : jrU2.testBit x <;>
      cases h3 : jrU1.testBit (π x) <;> cases h4 : jrU2.testBit (π x) <;>
      simp [h1, h2, h3, h4] at hc ⊢
  have imD : D.image π = D := by
    apply eq_of_subset_of_card_le
    · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hD x hx
    · rw [card_image_of_injOn hinj]
  have im1 : R1.image π = R1 := by
    have hs : R1 ⊆ D := filter_subset _ _
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hxD := hs hx
      exact mem_filter.mpr ⟨hD x hxD, by rw [(hbits x hxD).1]; exact (mem_filter.mp hx).2⟩
    · rw [card_image_of_injOn (hinj.mono (coe_subset.mpr hs))]
  have im2 : R2.image π = R2 := by
    have hs : R2 ⊆ D := filter_subset _ _
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hxD := hs hx
      exact mem_filter.mpr ⟨hD x hxD, by rw [(hbits x hxD).2]; exact (mem_filter.mp hx).2⟩
    · rw [card_image_of_injOn (hinj.mono (coe_subset.mpr hs))]
  have hbij : BijD (q ∘ π) :=
    ⟨by rw [← image_image, imD, imageQ], distinct.comp hinj (fun x hx => hD x hx)⟩
  rw [enc_iff hbij, ← image_image, ← image_image, im1, im2]

def tagSum (S : Finset ℕ) : ℕ := S.fold (· ^^^ ·) 0 JG11.tag

lemma tagSum_empty : tagSum ∅ = 0 := rfl

lemma tagSum_insert {y : ℕ} {S : Finset ℕ} (hy : y ∉ S) :
    tagSum (insert y S) = JG11.tag y ^^^ tagSum S :=
  Finset.fold_insert hy

lemma dig_tagSum (S : Finset ℕ) (i : ℕ) :
    JG11.dig (tagSum S) i = ∑ y ∈ S, JG11.dig (JG11.tag y) i := by
  induction S using Finset.induction with
  | empty => simp [tagSum_empty, JG11.digit_zero]
  | insert y S hy ih =>
    rw [tagSum_insert hy, JG11.digit_xor, sum_insert hy, ih]

lemma tag_lt (y : ℕ) (hy : y < 171) : JG11.tag y < 2 ^ 169 := by
  have h := all_171 (fun x => decide (JG11.tag x < 2 ^ 169))
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) y hy
  exact of_decide_eq_true h

lemma tagSum_lt {S : Finset ℕ} (hS : S ⊆ D) : tagSum S < 2 ^ 169 := by
  induction S using Finset.induction with
  | empty => simp [tagSum_empty]
  | insert y S hy ih =>
    rw [tagSum_insert hy]
    exact Nat.xor_lt_two_pow
      (tag_lt y (mem_range.mp (hS (mem_insert_self y S))))
      (ih (Subset.trans (subset_insert y S) hS))

lemma subsetCosts {S : Finset ℕ} (hS : S ⊆ D)
    {s : Finset ℕ} (hs : s ⊆ range 169)
    (h : cut s = S.image q ∨ cut s = rowset \ S.image q) :
    s = JG11.decode (tagSum S) ∨ s = JG11.decode (tagSum S ^^^ JG11.ker) := by
  let a := tagSum S
  have test (i : ℕ) : JG11.dig a i =
      (if i ∈ s then 1 else 0) + (if 167 ∈ s then JG11.dig JG11.ker i else 0) := by
    rw [← JG11.projected_slice JG11.ker JG11.slice JG11.slsub JG11.sleven JG11.dual hs h i]
    have hc : JG11.slice i ∩ S.image q = (S.image q).filter (· ∈ JG11.slice i) := by
      ext z; simp [and_comm]
    have hsum : (∑ t ∈ S.image q, if t ∈ JG11.slice i then (1 : JG11.K) else 0) =
        ((JG11.slice i ∩ S.image q).card : JG11.K) := by rw [hc, sum_boole]
    rw [← hsum, sum_image (fun x hx y hy e => distinct (hS hx) (hS hy) e), dig_tagSum]
    exact sum_congr rfl fun y hy => (RGTwo.stripeIndicator (hS hy) i).symm
  by_cases hb : 167 ∈ s
  · right
    change s = JG11.decode (a ^^^ JG11.ker)
    ext i
    by_cases hi : i ∈ range 169
    · have t := test i
      rw [ite_eq_left hb] at t
      simp only [JG11.dig] at t
      simp only [JG11.decode, mem_filter, hi, true_and, Nat.testBit_xor]
      by_cases hh : i ∈ s <;> cases ha : a.testBit i <;> cases hk : JG11.ker.testBit i <;>
        simp [ha, hk, hh, CharTwo.add_self_eq_zero] at t ⊢
    · exact iff_of_false (fun h' => hi (hs h')) (fun h' => hi (mem_filter.mp h').1)
  · left
    change s = JG11.decode a
    ext i
    by_cases hi : i ∈ range 169
    · have t := test i
      simp only [ite_eq_right hb, add_zero, JG11.dig] at t
      simp only [JG11.decode, mem_filter, hi, true_and]
      by_cases hh : i ∈ s <;> cases ha : a.testBit i <;> simp [ha, hh] at t ⊢
    · exact iff_of_false (fun h' => hi (hs h')) (fun h' => hi (mem_filter.mp h').1)

lemma short_iff {b : Lab} (hb : Enc (fn b)) {π : ℕ → ℕ}
    (hπD : ∀ x ∈ D, π x ∈ D) (hπq : ∀ x ∈ D, q (π x) = fn b x)
    {i : ℕ} (hi : i ∈ range 175) :
    short b i ↔
      popcnt169 (tagSum ((row i).image π)) ≤ 80 ∨
      popcnt169 (tagSum ((row i).image π) ^^^ JG11.ker) ≤ 80 := by
  let S := (row i).image π
  have hrowD : row i ⊆ D := filter_subset _ _
  have hS : S ⊆ D := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hπD x (hrowD hx)
  have him : S.image q = (row i).image (fn b) := by
    rw [image_image]
    exact image_congr fun x hx => hπq x (hrowD hx)
  let W := masks.filter (matchR (fn b) i)
  have hWcard : W.card = 2 := by
    obtain ⟨-, g, -, hall⟩ := rg01_data
    exact (hall (fn b) (enc_bij hb)).2 hb i hi W (fun s => mem_filter)
  let P : Finset (Finset ℕ) := {JG11.decode (tagSum S), JG11.decode (tagSum S ^^^ JG11.ker)}
  have hWsub : W ⊆ P := by
    intro s hs
    obtain ⟨hsm, hmr⟩ := mem_filter.mp hs
    dsimp only [matchR] at hmr
    rw [← him] at hmr
    rcases subsetCosts hS (mem_powerset.mp hsm) hmr with rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
  have hWeq : W = P := by
    apply eq_of_subset_of_card_le hWsub
    rw [hWcard]
    exact card_le_two
  have hshortW : short b i ↔ ∃ V ∈ W, V.card ≤ 80 := by
    simp only [short, W, mem_filter, and_assoc]
  rw [hshortW, hWeq]
  simp only [P, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
    JG11.decode, popcnt169_eq, S]

lemma tagSum_eq_xorSelect171 (L : List ℕ) (v : ℕ) (π : ℕ → ℕ)
    (hπD : ∀ x < 171, π x < 171)
    (hπinj : Set.InjOn π (↑D : Set ℕ))
    (hL : ∀ x < 171, L.getD x 0 = JG11.tag (π x)) :
    tagSum ((D.filter fun x => v.testBit x).image π) = xorSelect171 L v := by
  have hsub : (D.filter fun x => v.testBit x).image π ⊆ D := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (hπD x (mem_range.mp (mem_filter.mp hx).1))
  have hl : tagSum ((D.filter fun x => v.testBit x).image π) < 2 ^ 169 := tagSum_lt hsub
  have hr : xorSelect171 L v < 2 ^ 169 := by
    rw [xorSelect171_eq]
    refine xorSelectRange_lt L v 0 171 169 fun t ht => ?_
    simp only [Nat.zero_add]
    rw [hL t ht]
    exact tag_lt (π t) (hπD t ht)
  apply eq_of_testBit_eq_lt hl hr
  intro k _
  apply Bool.eq_iff_iff.mpr
  have hdig : JG11.dig (tagSum ((D.filter fun x => v.testBit x).image π)) k =
      (((D.filter fun x => v.testBit x && (L.getD x 0).testBit k).card : ℕ) : JG11.K) := by
    rw [dig_tagSum, sum_image (hπinj.mono (coe_subset.mpr (filter_subset _ _)))]
    have h1 : (∑ x ∈ D.filter fun x => v.testBit x, JG11.dig (JG11.tag (π x)) k) =
        ∑ x ∈ D.filter fun x => v.testBit x, if (L.getD x 0).testBit k = true then (1 : JG11.K) else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [JG11.dig, hL x (mem_range.mp (mem_filter.mp hx).1)]
    rw [h1, sum_boole, filter_filter]
    refine congrArg (fun S : Finset ℕ => (S.card : JG11.K)) ?_
    ext x; simp [Bool.and_eq_true]
  have hlhs : (tagSum ((D.filter fun x => v.testBit x).image π)).testBit k = true ↔
      Odd (D.filter fun x => v.testBit x && (L.getD x 0).testBit k).card := by
    have h2 : JG11.dig (tagSum ((D.filter fun x => v.testBit x).image π)) k = 1 ↔
        (tagSum ((D.filter fun x => v.testBit x).image π)).testBit k = true := by
      unfold JG11.dig
      cases (tagSum ((D.filter fun x => v.testBit x).image π)).testBit k <;> simp
    rw [← h2, hdig, JG11.odd_count_cast]
    by_cases ho : Odd (D.filter fun x => v.testBit x && (L.getD x 0).testBit k).card <;> simp [ho]
  rw [hlhs, xorSelect171_eq, testBit_xorSelectRange]
  simp only [Nat.zero_add, beq_iff_eq, JR11Code.D, Nat.odd_iff]

lemma q_lt {y : ℕ} (hy : y < 171) : q y < 16814 :=
  Nat.lt_trans (JR11Code.pOk y (mem_range.mpr hy)).2.1 (by omega)

def labOf (π : ℕ → ℕ) (hπ : ∀ x < 171, π x < 171) : Lab :=
  fun x => ⟨q (π x.val), q_lt (hπ x.val x.isLt)⟩

lemma fn_labOf (π : ℕ → ℕ) (hπ : ∀ x < 171, π x < 171) {x : ℕ} (hx : x ∈ D) :
    fn (labOf π hπ) x = q (π x) := by
  have hx' : x < 171 := mem_range.mp hx
  simp only [fn, labOf, hx', ↓reduceDIte]

def fList : List ℕ :=
  [130, 105, 2, 140, 23, 114, 20, 91, 28, 13, 9, 33, 38, 88, 26, 71, 79, 90, 34, 142, 141, 136, 24, 60, 35, 166, 41, 97, 3, 68, 21, 40, 113, 100, 118, 117, 164, 52, 72, 148, 149, 19, 59, 75, 10, 143, 67, 93, 84, 147, 107, 110, 156, 157, 36, 94, 56, 57, 159, 104, 7, 165, 83, 133, 169, 89, 37, 5, 29, 163, 43, 86, 65, 1, 16, 168, 76, 151, 99, 145, 128, 108, 6, 102, 138, 69, 80, 22, 152, 27, 31, 63, 161, 70, 54, 64, 111, 106, 85, 131, 78, 30, 50, 103, 44, 25, 11, 18, 95, 109, 134, 101, 92, 126, 121, 116, 8, 53, 66, 155, 129, 45, 144, 119, 139, 125, 32, 127, 137, 48, 81, 162, 55, 150, 98, 82, 58, 42, 77, 51, 120, 47, 12, 61, 122, 146, 74, 73, 39, 17, 158, 124, 112, 14, 49, 167, 62, 170, 4, 123, 96, 15, 132, 115, 46, 153, 154, 160, 135, 0, 87]

def fInv : List ℕ :=
  [169, 73, 2, 28, 158, 67, 82, 60, 116, 10, 44, 106, 142, 9, 153, 161, 74, 149, 107, 41, 6, 30, 87, 4, 22, 105, 14, 89, 8, 68, 101, 90, 126, 11, 18, 24, 54, 66, 12, 148, 31, 26, 137, 70, 104, 121, 164, 141, 129, 154, 102, 139, 37, 117, 94, 132, 56, 57, 136, 42, 23, 143, 156, 91, 95, 72, 118, 46, 29, 85, 93, 15, 38, 147, 146, 43, 76, 138, 100, 16, 86, 130, 135, 62, 48, 98, 71, 170, 13, 65, 17, 7, 112, 47, 55, 108, 160, 27, 134, 78, 33, 111, 83, 103, 59, 1, 97, 50, 81, 109, 51, 96, 152, 32, 5, 163, 115, 35, 34, 123, 140, 114, 144, 159, 151, 125, 113, 127, 80, 120, 0, 99, 162, 63, 110, 168, 21, 128, 84, 124, 3, 20, 19, 45, 122, 79, 145, 49, 39, 40, 133, 77, 88, 165, 166, 119, 52, 53, 150, 58, 167, 92, 131, 69, 36, 61, 25, 155, 75, 64, 157]

def tagsF : List ℕ := [
  0x1078d0cf155095345643fdc93b59afa71382d0c5f9, 0x76720743a7fdf88c639704bbabc3d7745512d5b279, 0x6893176704c5cbda9bcf508f0914ec519723f4f01c,
  0x158f822224bdeffebcd1993245a45f6453857cdf186, 0x14ea0003c74498ab49921735dc5bfa1e3be6a433d43, 0x264705f06efa9a0a6014e08a3bf13ca54246179649,
  0x6a3fb92e3421de0181e2b1a15ed51bc456347739db, 0x5c612bef6eec03938cff62ff3ee0228b6397d23c83, 0x2eeab9b41caccfb9281e6e9dbda517d260127fc050,
  0x177ec53fa16e9617c9841f6ce8c2ac7df11df144e22, 0x15624a48ef39f13b75faef26869b5ea4aab9193352e, 0x16ef94ddc11888b50e25e68b4941aeb29731bcb05f9,
  0x2fd3fd37e9c35a7d5cb1dc4d7b4459ea206b34f3af, 0x1003d5425f963a17efb8a0c705184b39d0500a23489, 0x6dd9608dddf4546a284b09e6e542e2e671def6732f,
  0x1307c635c838a62ed8fe428b9f8d5fc5f2eee9d105c, 0x144931f9d97bef69a561199d817ff3dc4111e434d3e, 0x16a3a77fdbd7f3780bd79c655d46858f4e9edb1b5a1,
  0x1274ff069132e02399b2f89300e337bd3dd5cbcf8c, 0x130134744984e005a3ccbc7ac1e2676fc908f50a75e, 0x151e7775a667ab65e345f4fa67e61f105287e49d379,
  0x145ae8a34f02bd200c529acc8e30a0ea2169bf500e2, 0x4fdd283355f9d0aeb17ac0699b46ec9152ec161da2, 0x142e6ecd5d85e139ce1620dc86f5791224c8297733f,
  0x22d539ce56b972250014a1ccab53ae94abe0fdd9b7, 0x11bdbaa32cc88e1fcc06f0703fe8312472d46368db3, 0x103ed36bdb5e58a0b683232187e589f5e5dd68a3c0f,
  0x55f0ae3b8e42151f7b3ebaeff6b6d647299ed2d48f, 0x109961f53da87b841c08c9d94977b352f13a48e3f0f, 0x10db022a54bd23a83c0227566efa227d7127ec03f70,
  0x1156282a864594bdb190bbaeaebd3a7a024ed6eeffa, 0x164a86a952acfa5cf742f918fbd85a01f01e75c8119, 0x394661931a6cc73efc4a15374a789a2e0684cb9af0,
  0x15cd5c23b5bc79874e692a6fa9bc474f44affefc8c0, 0x1de87551d5975b93320025bfb6ccd9bdd6b85e9d28, 0x51e63614e8b6832d88121f9f7ccc18fbdc13d2a15c,
  0x66f5f79adcc9b2318a9029e36c685c22b17c906f3f, 0x16ea7d818061ccf1d7984523be75d6ae802cdfa752a, 0x3b7f731b86bc9720c2ffc9eef768f1824572cdfabb,
  0x161a1880edc170aa589f688186889c6b09bf0acf939, 0x30d969974354885db5fd45afe87011f6763077585f, 0x374a63497da25e94b21848e508d4c1f37ab540281c,
  0x11e59782aff8bff0af82158cdacdbc7b419a6d7ef8f, 0x1135e5de1bc0d0740ff72a387be20e0fcc4dbc7ce90, 0x1793b5773f6ad607a70fb49272cfc514dfec30be98e,
  0x417110f79fcf1190b307ec5c0fcea4e8a8e5e36adc, 0x171aa12e0d8e39d881e2b0e811ceb340b35f730c3b8, 0x11108afe0875e9112f0dcb6ef700584fd4b7f5fcf3c,
  0x165c2ea57eb0f6d73d1ae57ec25fc1d20a3e33b3236, 0x1038020f28a505ecec1a4c168f432c57813fa4d47a2, 0x2bca2014fe9f76416e897c817e1fb9ce410d94fc37,
  0x1338bf5f0da821db3f1c37759ff9786018f91650b05, 0x6f9cdbfaf56bf225eb7b8768a7176bd82a0f53be6f, 0x149ce16c25fa361114e8710a8274d2614ecdaaf6e9b,
  0x1380b3048df8436e3d99e4f5c3fa8a6567f614120e, 0x3be585267d4e75603d802c7256e4894417aa888d56, 0x116bbd1f130e98f08ce3538e88e4e0918a7cf7ffc76,
  0x109ad20616b2dd6c39cdefdc9ece39a9fd796f3b1b4, 0x12866ef6238cb2a3019abb6bf8e1b5f25bfb0b6881f, 0x14beabdae08ea862cf5d9df036ffad91a5743d462f4,
  0xcab16a377a26f3b1c9396d8ec9d4823dc7d19617e, 0x6e4e8036bab2ccdeec07e060d769873561c35e8cf7, 0x138e56fa515f23a9a97f5ba67df7ab59eac76fad8b9,
  0x70fa213b3aa838513cfb715ae1396e9d1a307df99c, 0x1265234d499b59ace760d59635f4b72ab521fc8b55b, 0x315be577693fceacc4acb6b5f7e02a1b933c442184,
  0x16fbeb07f36332c6569a2442db9c7dbfd8ea2d3f306, 0x0, 0x15dfd12e7a671da9ed797b8b5bff9599e2f34e7c88f,
  0x12a08195251f9c30b85a2134dd5337617b531e32e24, 0x111f29e5e3b03f25fd92d1c77019abd4dc6c3717241, 0x133eff85114df5cd12cdbeef3e82c915f749464fc5a,
  0x8b7b00570fac13ec618cf873319c0c70b8e476ef, 0x158574baf1e1cb888915ae42e313b2d8b89752a8667, 0x17b89d562b3e50cd3e244dcdec0956c71981fe4cc66,
  0x41b2d24a1f8cd9b27cbb3fc23c208b08b4ad576540, 0x6e9104af98f072fa50c3e79d959c5184d2e5022c56, 0x2b0cb4f9d0546e8cbb88c67e336123757d1bc908ee,
  0x65e4c04080cd998d01a8cdfd7aa540ba7b1b4f6eb8, 0x1232691ea5ac1cbc39885fc337c1e3e09094775dcea, 0x118ec52c0c873908c5a1a3d53d3cbf3ae480805867a,
  0x110146e91553e2b267048f85cd38fe6ecdf627dceee, 0x5d2ec18ebd17d1ec08ac7d375afbfa77211f6b92e7, 0x154b2dda713824b9083466bcde07f381c19970ce1da,
  0x15194390b4a23fc5ec84c705fc6b7e76585313bf66b, 0x11514bba978f86c69078164ef451548a39a5d0eadbb, 0x5dc2be9afe323aba2c47dc2a0b7774144c3c95a15e,
  0x158b83d213ee05839a9cf6dc47b3ddda8d2d879d5a7, 0x7d0062bcbb04b54d6f07dc74e530ed5d0598d26a96, 0x104d0004bdd1f4816f147e28606d06daef950a4e9e6,
  0x1532e5bb152e08f445cb3ebe91c12565538ddf6e7f7, 0x6367a1d27a957a0c26c16f4eaddc274756ad0611bb, 0x6fd2f925f637c25661982f32724f702a0ecd4ea3a0,
  0x55ad835707d673e13a6ae3f913943cbda39a86c77c, 0x13bc545a7832743c3ef2bcc1cf795795e3feda6daf3, 0x3245b960f6a942590b0eebae06974da14745f184ec,
  0x2265f7f5773f1494a82ac4f73219373b48c9498ea1, 0x12aca6ac19bbfb31998ef7feeaedbdcf8c42841dd45, 0x17c8e8fd52cb4c5fa10614ce6f77f7c24b789e7bf25,
  0x7a03d9806ebe9e78fede36ce78fbf3ad6117eff5fc, 0x153de5850c8c95a5877020c3a2efbe6551eb4c7c036, 0x3f91f7d5f15247bf4cbabbb9b77634a68bab91153a,
  0x14bdd0c8de85f76491cad3d5901fc4e4ea0aa083362, 0x4c184abb5c83564e2bcc34e8871e91e0b0f43dca52, 0x14ec1c6b3389bffb31071f0ea9c3e1559225cf90bc2,
  0x10faac0a6d80f27baaa0c798910af548a231cd6c9ff, 0x76184cfd905d1ed53fbe3a1b2f176f4582f052454a, 0x10035f5cf3f08cb504d01abca12e293e210459014a,
  0x2513f9c25dd6e1f86cd742a663ba5b3f19e0d8144a, 0x413facf70252de70cf1891a80e5c7a0fba60f1cfe9, 0x5c240e782de480d96e1984e854410a3830bda5639b,
  0x147d7c240954de6131b06d8ca2e207b59c789219052, 0x42d76707bf0c7c18375731cf6efd1ea7f08625f6b6, 0x14b93da58cf601dbaa6782fe83903cf3e187495d5ca,
  0x5fb43db9140b98150217cf6543a1f902b2e2d74a44, 0x42609cbd16a000c972bd7681546fca1a7ce4f051a4, 0x1e3115e3178bb8fb3c422a06c910a25e7342a602b1,
  0x173237a6e2a4ff1620d7cf505f1b1cb4c87b974ea69, 0x7dc924f8c7b2c5357a8e6278c44f4633fbaf11a042, 0x1229f212cd051714297b7973819b3fa304ac9fc6061,
  0x7a7737cbb3481e73c3d28be0650bc39a49d3ed4493, 0x1252414917773c410aa822ac931a145b953af3499b0, 0x165ea102cd3f3a1bdd30e816a5d26f91b542123e6be,
  0x36299525cfb00804b51e66c6baaeffc9350492695f, 0x28217f3c6415b574bc94be1d4c2fd54d85f633bf2e, 0x178063690662a5628703568be12652f3ed2d7e359c1,
  0x496304f9a8d8c926d2d6e290ec6aa6727b6c3456b1, 0x11e9f0aa13f145814d692e599a5f29dfbfb5ae81661, 0x142e9706723526e31e0a69ae078c9761d4076a60ed1,
  0x380bf21b3b55c5d5049650bd441701ec2387bc28e3, 0x1251cd0475398ce677afd62a92599ad8156cb33ad7b, 0x2f950835b93b39741d491dec51f1641cb9071ceecd,
  0x1271e1390693bdc03a48fc9626495597054c450ced1, 0x2c17d6face538e0a034197c4fb2d34ed31e667632f, 0x117e0ca708643b246663cd3b7c4c5af736101bf9847,
  0x324e56c8247aa34c8d73e85f917159bcfb30f41d24, 0x6420a7ce42dba3eac669b168b25db6f60d34d2419f, 0x27e9b03e736b9bb760af40abfaa0d0bc89744f554b,
  0x13cfcf4a2671d62a371a0aaa2942c81d0d410b5a43a, 0x15e9deb3f6c14b6afb18999e2bd62c68b19b3727f07, 0x6536e22c0765c4e098166ca57ff86bfc80ebdb46bc,
  0x3a4ea1c36d11b3124a896fde583750b0eaf01f779c, 0x15d0078a491767687f3b1087871ee0b1c61c047e3a9, 0x1399128748a86d0984fb9327431cd15e8d2a051292f,
  0x2329c912b54d30b732364e5ee72cbcc0b3a7f79cbe, 0x10c59a8b86f58c7dea33db0590a4b0e2acde839c797, 0x17001dc499e3f06a3174330deffa0018559bb2d7e2b,
  0x1639b826add8c2dbe0d9512a31e6415fbafa15dd513, 0x65afd3dd1283feb6b27e11628a0a42ceb68f03c50f, 0x284d4e299582700fcd43745a17625b3f2f9a0499f8,
  0x1270682f3bac26adf1af926caf490a3ebe4e4ff612, 0x191567989d34533f08234c847c0222958851252fc8, 0x6ad41a3c7fbb94f77c22518d47d1d77db2a05aea53,
  0x70ed3363aacbc6f180bdf000fa2d06c86d5c07a45b, 0x46555ebc0132916bd6771b5bb1e6c1b5e6db944d02, 0x62e13f6193c4b644ea7e7c8506f511a601435ba279,
  0x2352b96d885671f26842347fc818ee8f6f8e6bf594, 0x56f710aedcb534cde41e4c748e81df1a235c0a8c51, 0x0,
  0x4a5ecfaf9772f58c7d866c0c8768905ba57c9f0281, 0x10b0653abcdbe8a157cf119abe6e5e7326fa140f47, 0xe608bb55fc2d4f221b52eb71c55c67eff73a035eb,
  0x13b1f22d6a4f154013f121f5bc0353384114f81d9a6, 0x13585bcf525f592bb3cb42b4804b605b37d43838cf6, 0x4e7dfb23b937225d3764101e41590d611270644212,
  0x14d97e6421d480b61e5766f168f45462c0753975d41, 0x10cd4977d382d7f74c55fd4c1687d468e50ade062b1, 0x7ba1b3123461cbd00e98a1df716a0263aaa0df21fe,
  0x162d09ddaf374a7888f020056974899b01309779845, 0x7f0d2725ecb1e2b4626a0a3b2d73683b992b1fdb65, 0x3b2b218319c40a97695e390089121dcefc1025703e
]
def fFun (x : ℕ) : ℕ := fList.getD x 0

lemma fFun_ok (x : ℕ) (hx : x < 171) :
    fFun x < 171 ∧ fInv.getD (fFun x) 0 = x ∧ code (fFun x) = code x := by
  have h := all_171
    (fun x => decide (fFun x < 171) && (fInv.getD (fFun x) 0 == x) && (code (fFun x) == code x))
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma tagsF_eq (x : ℕ) (hx : x < 171) : tagsF.getD x 0 = JG11.tag (fFun x) := by
  have h := all_171 (fun x => tagsF.getD x 0 == JG11.tag (fFun x))
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) x hx
  simpa using h

lemma fFun_inj : Set.InjOn fFun (↑D : Set ℕ) := by
  intro x hx y hy e
  have hx' : x < 171 := mem_range.mp hx
  have hy' : y < 171 := mem_range.mp hy
  rw [← (fFun_ok x hx').2.1, e, (fFun_ok y hy').2.1]

def a0 : Lab := labOf fFun (fun x hx => (fFun_ok x hx).1)

lemma a0_enc : Enc (fn a0) := by
  have h1 : Enc (q ∘ fFun) := enc_of_perm
    (fun x hx => mem_range.mpr (fFun_ok x (mem_range.mp hx)).1)
    fFun_inj
    (fun x hx => (fFun_ok x (mem_range.mp hx)).2.2)
  obtain ⟨m, hm⟩ := h1
  refine ⟨m, ⟨?_, ?_⟩, ?_, hm.2.2⟩
  · rw [← hm.1.1]
    exact image_congr fun x hx => fn_labOf fFun _ hx
  · intro x hx y hy e
    dsimp only [a0] at e
    rw [fn_labOf fFun _ (mem_coe.mp hx), fn_labOf fFun _ (mem_coe.mp hy)] at e
    exact hm.1.2 hx hy e
  · intro i hi
    refine ⟨(hm.2.1 i hi).1, ?_⟩
    have hri : (row i).image (fn a0) = (row i).image (q ∘ fFun) :=
      image_congr fun x hx => fn_labOf fFun _ ((filter_subset _ _) hx)
    simpa only [matchR, hri] using (hm.2.1 i hi).2

def shortTag (t : ℕ) : Bool :=
  decide (popcnt169 t ≤ 80) || decide (popcnt169 (t ^^^ JG11.ker) ≤ 80)

def rowShortF (i : ℕ) : Bool :=
  shortTag (xorSelect171 tagsF (rowBits.getD i 0))

lemma short_a0_of_true {i : ℕ} (hi : i < 175) (h : rowShortF i = true) : short a0 i := by
  rw [short_iff a0_enc
    (fun x hx => mem_range.mpr (fFun_ok x (mem_range.mp hx)).1)
    (fun x hx => (fn_labOf fFun _ hx).symm)
    (mem_range.mpr hi)]
  rw [row_eq_rowBits hi,
    tagSum_eq_xorSelect171 tagsF (rowBits.getD i 0) fFun
      (fun x hx => (fFun_ok x hx).1) fFun_inj tagsF_eq]
  simpa only [rowShortF, shortTag, Bool.or_eq_true, decide_eq_true_eq] using h

lemma isPair_iff {i : ℕ} (hi : i < 175) :
    popcnt171 (rowBits.getD i 0) = 2 ↔ 28 ≤ i ∧ i < 108 := by
  let p : ℕ → Bool := fun j => (popcnt171 (rowBits.getD j 0) == 2) == (decide (28 ≤ j) && decide (j < 108))
  have hp : p i = true := by
    by_cases h0 : i < 20
    · exact allRange_sound (p := p) (lo := 0) (k := 20) (by rfl) i (by omega) (by omega)
    · by_cases h1 : i < 40
      · exact allRange_sound (p := p) (lo := 20) (k := 20) (by rfl) i (by omega) (by omega)
      · by_cases h2 : i < 60
        · exact allRange_sound (p := p) (lo := 40) (k := 20) (by rfl) i (by omega) (by omega)
        · by_cases h3 : i < 80
          · exact allRange_sound (p := p) (lo := 60) (k := 20) (by rfl) i (by omega) (by omega)
          · by_cases h4 : i < 100
            · exact allRange_sound (p := p) (lo := 80) (k := 20) (by rfl) i (by omega) (by omega)
            · by_cases h5 : i < 120
              · exact allRange_sound (p := p) (lo := 100) (k := 20) (by rfl) i (by omega) (by omega)
              · by_cases h6 : i < 140
                · exact allRange_sound (p := p) (lo := 120) (k := 20) (by rfl) i (by omega) (by omega)
                · by_cases h7 : i < 160
                  · exact allRange_sound (p := p) (lo := 140) (k := 20) (by rfl) i (by omega) (by omega)
                  · exact allRange_sound (p := p) (lo := 160) (k := 15) (by rfl) i (by omega) (by omega)
  simp only [p, beq_iff_eq] at hp
  have hiff : (popcnt171 (rowBits.getD i 0) == 2) = true ↔ (decide (28 ≤ i) && decide (i < 108)) = true := by
    rw [hp]
  simpa only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] using hiff

lemma a0_pairs : ∀ i ∈ range 175, (row i).card = 2 → short a0 i := by
  intro i hi hcard
  have hi' : i < 175 := mem_range.mp hi
  rw [row_card_eq hi', isPair_iff hi'] at hcard
  have hs : rowShortF i = true := by
    by_cases h1 : i < 55
    · exact allRange_sound (p := rowShortF) (lo := 28) (k := 27) (by rfl) i (by omega) (by omega)
    · by_cases h2 : i < 82
      · exact allRange_sound (p := rowShortF) (lo := 55) (k := 27) (by rfl) i (by omega) (by omega)
      · exact allRange_sound (p := rowShortF) (lo := 82) (k := 26) (by rfl) i (by omega) (by omega)
  exact short_a0_of_true hi' hs


lemma enc_of_perm_swp {π : ℕ → ℕ} (hD : ∀ x ∈ D, π x ∈ D)
    (hinj : Set.InjOn π (↑D : Set ℕ))
    (hcode : ∀ x ∈ D, code (π x) = swp (code x)) : Enc (q ∘ π) := by
  have hbits : ∀ x ∈ D, jrU1.testBit (π x) = jrU2.testBit x ∧ jrU2.testBit (π x) = jrU1.testBit x := by
    intro x hx
    have hc := hcode x hx
    unfold code swp at hc
    cases h1 : jrU1.testBit x <;> cases h2 : jrU2.testBit x <;>
      cases h3 : jrU1.testBit (π x) <;> cases h4 : jrU2.testBit (π x) <;>
      simp [h1, h2, h3, h4] at hc ⊢
  have imD : D.image π = D := by
    apply eq_of_subset_of_card_le
    · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hD x hx
    · rw [card_image_of_injOn hinj]
  have im1 : R1.image π = R2 := by
    have hs : R1 ⊆ D := filter_subset _ _
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hxD := hs hx
      exact mem_filter.mpr ⟨hD x hxD, by rw [(hbits x hxD).2]; exact (mem_filter.mp hx).2⟩
    · rw [card_image_of_injOn (hinj.mono (coe_subset.mpr hs))]
      rw [R1, R2, JR11Code.D, ← popcnt171_eq, ← popcnt171_eq, popcnt_U1, popcnt_U2]
  have im2 : R2.image π = R1 := by
    have hs : R2 ⊆ D := filter_subset _ _
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hxD := hs hx
      exact mem_filter.mpr ⟨hD x hxD, by rw [(hbits x hxD).1]; exact (mem_filter.mp hx).2⟩
    · rw [card_image_of_injOn (hinj.mono (coe_subset.mpr hs))]
      rw [R1, R2, JR11Code.D, ← popcnt171_eq, ← popcnt171_eq, popcnt_U1, popcnt_U2]
  have hbij : BijD (q ∘ π) :=
    ⟨by rw [← image_image, imD, imageQ], distinct.comp hinj (fun x hx => hD x hx)⟩
  rw [enc_iff hbij]
  rw [← image_image, ← image_image, im1, im2]
  exact Finset.pair_comm _ _

lemma enc_of_labOf_perm {π : ℕ → ℕ} (hπ : ∀ x < 171, π x < 171)
    (hinj : Set.InjOn π (↑D : Set ℕ))
    (hcode : (∀ x ∈ D, code (π x) = code x) ∨ (∀ x ∈ D, code (π x) = swp (code x))) :
    Enc (fn (labOf π hπ)) := by
  have hD : ∀ x ∈ D, π x ∈ D := fun x hx => mem_range.mpr (hπ x (mem_range.mp hx))
  have h1 : Enc (q ∘ π) := by
    rcases hcode with hc | hc
    · exact enc_of_perm hD hinj hc
    · exact enc_of_perm_swp hD hinj hc
  obtain ⟨m, hm⟩ := h1
  refine ⟨m, ⟨?_, ?_⟩, ?_, hm.2.2⟩
  · rw [← hm.1.1]
    exact image_congr fun x hx => fn_labOf π hπ hx
  · intro x hx y hy e
    rw [fn_labOf π hπ (mem_coe.mp hx), fn_labOf π hπ (mem_coe.mp hy)] at e
    exact hm.1.2 hx hy e
  · intro i hi
    refine ⟨(hm.2.1 i hi).1, ?_⟩
    have hri : (row i).image (fn (labOf π hπ)) = (row i).image (q ∘ π) :=
      image_congr fun x hx => fn_labOf π hπ ((filter_subset _ _) hx)
    simpa only [matchR, hri] using (hm.2.1 i hi).2

end Ra05Aux

