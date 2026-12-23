import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book015
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book016
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section
section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring
open Finset
open scoped Classical

abbrev RowFmt (h k : ℕ) := Format.pair (.vec h .bit) (.pair (.vec h .bit)
  (.pair (.vec h (.addr k)) (.pair (.vec h (.addr k)) (.vec h (.addr k)))))

abbrev Rows (h k : ℕ) :=
  (B h → Bool) × (B h → Bool) × (B h → B k) × (B h → B k) × (B h → B k)

namespace Rows
variable {h k : ℕ} (x : Rows h k)

abbrev active := x.1
abbrev thick := x.2.1
abbrev src := x.2.2.1
abbrev item := x.2.2.2.1
abbrev dest := x.2.2.2.2

def isThin (i : B h) : Prop := x.active i = true ∧ x.thick i = false
def isThick (i : B h) : Prop := x.active i = true ∧ x.thick i = true

def key (i : B h) := (x.active i, x.thick i, x.src i)

structure sorted : Prop where
  source : ∀ i j k, i ≤ j → j ≤ k →
    x.isThin i → x.isThin k → x.src i = x.src k → x.isThin j ∧ x.src j = x.src i
  item : ∀ i j k, i ≤ j → j ≤ k →
    x.isThin i → x.isThin k → x.src i = x.src k → x.item i = x.item k → x.item j = x.item i
  bin : ∀ i j k, i ≤ j → j ≤ k →
    x.isThick i → x.isThick k → x.src i = x.src k → x.dest i = x.dest k → x.dest j = x.dest i

def friends (friend : B h → B h) : Prop :=
  ∀ i, x.isThin i →
    (∀ j, x.isThick j → x.src j = x.src i → Control.rank x.key j = Control.rank x.key i →
      friend i = j) ∧
    (friend i ≠ i → x.isThick (friend i) ∧ x.src (friend i) = x.src i ∧
      Control.rank x.key (friend i) = Control.rank x.key i)

def passes (friend : B h → B h) (i : B h) : Prop :=
  x.isThin i ∧ friend i ≠ i ∧
    ∀ j, x.isThin j → x.src j = x.src i → x.item j = x.item i →
      friend j ≠ j ∧ x.dest (friend j) = x.dest (friend i)

variable {friend : B h → B h}

theorem eligible_iff (hf : x.friends friend) {i : B h} (hi : x.isThin i) :
    friend i ≠ i ↔ Control.rank x.key i < Control.histogram x.key (true, true, x.src i) none := by
  rw [← Control.rank_range]
  constructor
  · intro he
    obtain ⟨ht, hs, hr⟩ := (hf i hi).2 he
    exact ⟨friend i, Prod.ext ht.1 (Prod.ext ht.2 hs), hr⟩
  · rintro ⟨j, he, hr⟩
    obtain ⟨ha, ht, hs⟩ := by simpa only [key, Prod.mk.injEq] using he
    rw [(hf i hi).1 j ⟨ha, ht⟩ hs hr]
    intro e
    rw [e, hi.2] at ht
    cases ht

theorem friend_injective (hf : x.friends friend) : Set.InjOn friend {i | x.passes friend i} := by
  intro i hi j hj he
  obtain ⟨_, si, ri⟩ := (hf i hi.1).2 hi.2.1
  obtain ⟨_, sj, rj⟩ := (hf j hj.1).2 hj.2.1
  rw [he] at si ri
  apply Control.rank_injective x.key
  exact Prod.ext (Prod.ext (hi.1.1.trans hj.1.1.symm)
    (Prod.ext (hi.1.2.trans hj.1.2.symm) (si.symm.trans sj))) (ri.symm.trans rj)

def small (b : ℕ) : Prop :=
  ∀ s t, (univ.filter fun i => x.isThin i ∧ x.src i = s ∧ x.item i = t).card ≤ b

theorem item_span (hs : x.sorted) {b : ℕ} (hb : x.small b) {i j : B h}
    (hi : x.isThin i) (hj : x.isThin j) (he : x.src i = x.src j) (ht : x.item i = x.item j) :
    j.val < i.val + b := by
  by_cases hle : i ≤ j
  · have bound : (Icc i j).card ≤ b := by
      refine le_trans (card_le_card ?_) (hb (x.src i) (x.item i))
      intro p hp
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hp
      obtain ⟨htp, hep⟩ := hs.source _ _ _ h₁ h₂ hi hj he
      exact mem_filter.mpr ⟨mem_univ _, htp, hep, hs.item _ _ _ h₁ h₂ hi hj he ht⟩
    rw [Fin.card_Icc] at bound
    omega
  · exact (Nat.lt_of_not_ge hle).trans_le (Nat.le_add_right _ _)

end Rows
end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
open Finset Control
open scoped Classical

variable {h k : ℕ} (x : Rows h k) {friend : B h → B h}

theorem eligible_count (hf : x.friends friend) (s : B k) :
    min (univ.filter (fun i => x.isThin i ∧ x.src i = s)).card
      (univ.filter (fun i => x.isThick i ∧ x.src i = s)).card =
      (univ.filter (fun i => (x.isThin i ∧ friend i ≠ i) ∧ x.src i = s)).card := by
  let S := univ.filter fun i => (x.isThin i ∧ friend i ≠ i) ∧ x.src i = s
  let n (t : Bool) := histogram x.key (true, t, s) none
  have hm (i : B h) : i ∈ S ↔ x.key i = (true, false, s) ∧ rank x.key i < n true := by
    simp only [S, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hi, he⟩, hs⟩
      exact ⟨Prod.ext hi.1 (Prod.ext hi.2 hs), by simpa [n, hs] using (x.eligible_iff hf hi).mp he⟩
    · rintro ⟨hk, hr⟩
      obtain ⟨ha, ht, hs⟩ := by simpa only [key, Prod.mk.injEq] using hk
      exact ⟨⟨⟨ha, ht⟩, (x.eligible_iff hf ⟨ha, ht⟩).mpr (by simpa [hs, n] using hr)⟩, hs⟩
  have hi : Set.InjOn (rank x.key) ↑S := by
    intro i hi j hj e
    exact rank_injective x.key (Prod.ext (((hm i).mp hi).1.trans ((hm j).mp hj).1.symm) e)
  have he : S.image (rank x.key) = range (min (n false) (n true)) := by
    ext r
    simp only [mem_image, hm, mem_range, lt_min_iff]
    constructor
    · rintro ⟨i, ⟨hk, hb⟩, rfl⟩
      exact ⟨(rank_range _ _ _).mp ⟨i, hk, rfl⟩, hb⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨i, hk, rfl⟩ := (rank_range _ _ _).mpr ha
      exact ⟨i, ⟨hk, hb⟩, rfl⟩
  change _ = S.card
  rw [← card_image_of_injOn hi, he, card_range]
  simp only [n, histogram_none, key, Prod.mk.injEq, isThin, isThick, and_assoc]

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
open Packing

variable {E P : Type} {r h k : ℕ}

structure Represents (x : Rows h k) (src dst : E → P) (ix : E → Cell r)
    (c : Color r) (p : P) (pos : E → B h) (tag : B k) : Prop where
  inj : ∀ e f, src e = p → src f = p → pos e = pos f → e = f
  active : ∀ e, src e = p → x.active (pos e) = true
  onto : ∀ i, x.active i = true → x.src i = tag → ∃ e, src e = p ∧ pos e = i
  source : ∀ e, src e = p → x.src (pos e) = tag
  thick : ∀ e, src e = p → (x.thick (pos e) = true ↔ Packing.thick c (ix e))
  dest : ∀ e f, src e = p → src f = p → (x.dest (pos e) = x.dest (pos f) ↔ dst e = dst f)
  item : ∀ e f, src e = p → src f = p → (x.item (pos e) = x.item (pos f) ↔ ix e = ix f)

namespace Represents
variable {x : Rows h k} {src dst : E → P} {ix : E → Cell r} {c : Color r}
  {p : P} {pos : E → B h} {tag : B k} (z : x.Represents src dst ix c p pos tag)

include z

theorem isThin (e : E) (he : src e = p) : x.isThin (pos e) ↔ ¬Packing.thick c (ix e) := by
  simp only [Rows.isThin, z.active e he, true_and, ← z.thick e he]
  cases x.thick (pos e) <;> decide

theorem isThick (e : E) (he : src e = p) : x.isThick (pos e) ↔ Packing.thick c (ix e) := by
  simp only [Rows.isThick, z.active e he, true_and, z.thick e he]

end Represents
end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
open Finset
open scoped Classical

variable {h k : ℕ} (x : Rows h k) {friend : B h → B h}

private theorem earlier (hf : x.friends friend) {i j : B h} (hij : i ≤ j)
    (hi : x.isThin i) (hj : x.isThin j) (he : x.src i = x.src j) (hne : friend j ≠ j) :
    friend i ≠ i ∧ friend i ≤ friend j := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact ⟨hne, le_rfl⟩
  have hk : x.key i = x.key j := Prod.ext (hi.1.trans hj.1.symm) (Prod.ext (hi.2.trans hj.2.symm) he)
  have hr := Control.rank_mono x.key hk hlt
  have hni : friend i ≠ i := by
    rw [x.eligible_iff hf hi, he]
    exact hr.trans ((x.eligible_iff hf hj).mp hne)
  refine ⟨hni, le_of_not_gt ?_⟩
  intro hji
  obtain ⟨ti, si, ri⟩ := (hf i hi).2 hni
  obtain ⟨tj, sj, rj⟩ := (hf j hj).2 hne
  have hfkey : x.key (friend i) = x.key (friend j) :=
    Prod.ext (ti.1.trans tj.1.symm) (Prod.ext (ti.2.trans tj.2.symm) (si.trans (he.trans sj.symm)))
  exact (Control.rank_mono x.key hfkey.symm hji).not_ge (ri.trans_le (hr.le.trans_eq rj.symm))

private abbrev Thin (s : B k) := {i // x.isThin i ∧ x.src i = s}

variable {s : B k}

private def block (i : x.Thin s) := (x.src i.val, x.item i.val)

private def bucket (friend : B h → B h) (i : x.Thin s) :=
  if friend i.val ≠ i.val then some (x.src i.val, x.dest (friend i.val)) else none

private theorem bucket_some (i : x.Thin s) : (x.bucket friend i).isSome ↔ friend i.val ≠ i.val := by
  by_cases he : friend i.val = i.val <;> simp [bucket, he]

private theorem bucket_interval (hs : x.sorted) (hf : x.friends friend)
    (i j k : x.Thin s) (hij : i ≤ j) (hjk : j ≤ k)
    (he : x.bucket friend i = x.bucket friend k) (hi : (x.bucket friend i).isSome) :
    x.bucket friend j = x.bucket friend i := by
  have ni := (x.bucket_some i).mp hi
  have nk := (x.bucket_some k).mp (he ▸ hi)
  simp only [bucket, ite_eq_left ni, ite_eq_left nk, Option.some.injEq, Prod.mk.injEq] at he
  have sj := (hs.source _ _ _ hij hjk i.property.1 k.property.1 he.1).2
  obtain ⟨nj, fjk⟩ := x.earlier hf hjk j.property.1 k.property.1 (sj.trans he.1) nk
  have fij := (x.earlier hf hij i.property.1 j.property.1 sj.symm nj).2
  obtain ⟨ti, si, _⟩ := (hf _ i.property.1).2 ni
  obtain ⟨tk, sk, _⟩ := (hf _ k.property.1).2 nk
  have d := hs.bin _ _ _ fij fjk ti tk (si.trans (he.1.trans sk.symm)) he.2
  simp only [bucket, ite_eq_left ni, ite_eq_left nj, sj, d]

private theorem pass_of_plan (i : x.Thin s) (hp : (Packing.plan x.block (x.bucket friend) i).isSome) :
    x.passes friend i.val := by
  unfold Packing.plan at hp
  split_ifs at hp with hg
  · have hi := (x.bucket_some i).mp hp
    refine ⟨i.property.1, hi, ?_⟩
    intro j hj hs ht
    have e := hg ⟨j, hj, hs.trans i.property.2⟩ (Prod.ext hs ht)
    have hn := (x.bucket_some ⟨j, hj, hs.trans i.property.2⟩).mp (e.symm ▸ hp)
    simp only [bucket, ite_eq_left hi, ite_eq_left hn, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨hn, e.2⟩
  · cases hp

theorem matching_count (hs : x.sorted) (hf : x.friends friend) (s : B k) {b : ℕ}
    (hb : ∀ t, (univ.filter fun i => x.isThin i ∧ x.src i = s ∧ x.item i = t).card ≤ b) :
    min (univ.filter fun i => x.isThin i ∧ x.src i = s).card
      (univ.filter fun i => x.isThick i ∧ x.src i = s).card ≤
      (univ.filter fun i => x.passes friend i ∧ x.src i = s).card +
        b * ((univ.filter fun i => x.isThick i ∧ x.src i = s).image
          fun i => (x.src i, x.dest i)).card := by
  let bins := (univ.filter fun i => x.isThick i ∧ x.src i = s).image fun i => (x.src i, x.dest i)
  let eligible := univ.filter fun i : x.Thin s => (x.bucket friend i).isSome
  have block_interval (i j k : x.Thin s) (hij : i ≤ j) (hjk : j ≤ k)
      (he : x.block i = x.block k) : x.block j = x.block i :=
    Prod.ext (hs.source _ _ _ hij hjk i.property.1 k.property.1 (congrArg Prod.fst he)).2
      (hs.item _ _ _ hij hjk i.property.1 k.property.1 (congrArg Prod.fst he) (congrArg Prod.snd he))
  have pre (i j : x.Thin s) (hij : i ≤ j) (he : x.block i = x.block j)
      (hj : (x.bucket friend j).isSome) : (x.bucket friend i).isSome :=
    (x.bucket_some i).mpr (x.earlier hf hij i.property.1 j.property.1
      (congrArg Prod.fst he) ((x.bucket_some j).mp hj)).1
  have size (p : B k × B k) : (univ.filter fun i : x.Thin s => x.block i = p).card ≤ b := by
    apply le_trans _ (hb p.2)
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro i hi
    have he := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, i.property.1, i.property.2, congrArg Prod.snd he⟩
  have H := Packing.straddles x.block (x.bucket friend) block_interval (x.bucket_interval hs hf)
    pre b size
  have elig : eligible.card = (univ.filter fun i => (x.isThin i ∧ friend i ≠ i) ∧ x.src i = s).card := by
    apply card_bij (fun i _ => i.val)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, ⟨i.property.1, (x.bucket_some i).mp (mem_filter.mp hi).2⟩, i.property.2⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    · intro i hi
      obtain ⟨_, ⟨ht, hn⟩, hh⟩ := mem_filter.mp hi
      exact ⟨⟨i, ht, hh⟩, mem_filter.mpr ⟨mem_univ _, (x.bucket_some _).mpr hn⟩, rfl⟩
  have passed : (univ.filter fun i : x.Thin s => (Packing.plan x.block (x.bucket friend) i).isSome).card ≤
      (univ.filter fun i => x.passes friend i ∧ x.src i = s).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, x.pass_of_plan i (mem_filter.mp hi).2, i.property.2⟩
  have used : (eligible.image (x.bucket friend)).card ≤ bins.card := by
    apply le_trans _ (card_image_le (s := bins) (f := some))
    apply card_le_card
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    have hn := (x.bucket_some i).mp (mem_filter.mp hi).2
    obtain ⟨ht, he, _⟩ := (hf _ i.property.1).2 hn
    rw [bucket, ite_eq_left hn, ← he]
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, ht, he.trans i.property.2⟩))
  rw [x.eligible_count hf s, ← elig]
  exact H.trans (Nat.add_le_add passed (Nat.mul_le_mul_left b used))

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows.Represents
open Finset Packing
open scoped Classical

variable {E P : Type} [Fintype E] {r h k : ℕ} {src dst : E → P}
  {ix : E → Cell r} {c : Color r} {p : P} {pos : E → B h} {x : Rows h k}
  {tag : B k} (z : x.Represents src dst ix c p pos tag)

include z

private theorem count (q : B h → Prop) (t : E → Prop) [DecidablePred q] [DecidablePred t]
    (active : ∀ i, q i → x.active i = true ∧ x.src i = tag)
    (spec : ∀ e, src e = p → (q (pos e) ↔ t e)) :
    (univ.filter q).card = (univ.filter fun e => src e = p ∧ t e).card := by
  symm
  apply card_bij (fun e _ => pos e)
  · intro e he
    obtain ⟨_, hs, ht⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, (spec e hs).mpr ht⟩
  · exact fun e he f hf eq => z.inj _ _ (mem_filter.mp he).2.1 (mem_filter.mp hf).2.1 eq
  · intro i hi
    obtain ⟨e, he, rfl⟩ := z.onto _ (active _ (mem_filter.mp hi).2).1
      (active _ (mem_filter.mp hi).2).2
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, he, (spec e he).mp (mem_filter.mp hi).2⟩, rfl⟩

theorem small (b : ℕ)
    (hsize : ∀ t, (univ.filter fun e => src e = p ∧ ix e = t).card ≤ b) :
    ∀ t, (univ.filter fun i => x.isThin i ∧ x.src i = tag ∧ x.item i = t).card ≤ b := by
  intro t
  let q := fun i => x.isThin i ∧ x.src i = tag ∧ x.item i = t
  change (univ.filter q).card ≤ b
  rw [z.count q (q ∘ pos) (fun _ hi => ⟨hi.1.1, hi.2.1⟩) (fun _ _ => Iff.rfl)]
  by_cases he : ∃ e, src e = p ∧ q (pos e)
  · obtain ⟨e, he, hq⟩ := he
    refine le_trans (card_le_card ?_) (hsize (ix e))
    intro f hf
    obtain ⟨_, hf, hq'⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_univ _, hf, (z.item _ _ hf he).mp (hq'.2.2.trans hq.2.2.symm)⟩
  · simp only [not_exists] at he
    simp [he]

private theorem bins :
    ((univ.filter fun i => x.isThick i ∧ x.src i = tag).image fun i => (x.src i, x.dest i)).card ≤
      ((univ.filter fun e => src e = p).image dst).card := by
  let A := (univ.filter fun i => x.isThick i ∧ x.src i = tag).image fun i => (x.src i, x.dest i)
  let D := (univ.filter fun e => src e = p).image dst
  have repr (a : A) : ∃ e, src e = p ∧ (tag, x.dest (pos e)) = a.val := by
    obtain ⟨i, hi, heq⟩ := mem_image.mp a.property
    obtain ⟨e, he, rfl⟩ := z.onto _ (mem_filter.mp hi).2.1.1 (mem_filter.mp hi).2.2
    exact ⟨e, he, by simpa only [z.source e he] using heq⟩
  choose e he hval using repr
  let f (a : A) : D := ⟨dst (e a), mem_image_of_mem dst (mem_filter.mpr ⟨mem_univ _, he a⟩)⟩
  have hinj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    rw [← hval a, ← hval b, (z.dest _ _ (he a) (he b)).mpr (congrArg Subtype.val eq)]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

theorem local_count {fr : B h → B h} (hs : x.sorted) (hf : x.friends fr) (b K : ℕ)
    (hsize : ∀ t, (univ.filter fun e => src e = p ∧ ix e = t).card ≤ b)
    (hd : ((univ.filter fun e => src e = p).image dst).card ≤ K) :
    min (univ.filter fun e => src e = p ∧ ¬Packing.thick c (ix e)).card
        (univ.filter fun e => src e = p ∧ Packing.thick c (ix e)).card ≤
      (univ.filter fun e => src e = p ∧ x.passes fr (pos e)).card + b * K := by
  have H := x.matching_count hs hf tag (z.small b hsize)
  have thin := z.count (fun i => x.isThin i ∧ x.src i = tag) (fun e => ¬Packing.thick c (ix e))
    (fun _ hi => ⟨hi.1.1, hi.2⟩) (fun e he => by simp only [z.source e he, and_true, z.isThin e he])
  have thick := z.count (fun i => x.isThick i ∧ x.src i = tag) (fun e => Packing.thick c (ix e))
    (fun _ hi => ⟨hi.1.1, hi.2⟩) (fun e he => by simp only [z.source e he, and_true, z.isThick e he])
  have passed := z.count (fun i => x.passes fr i ∧ x.src i = tag) (fun e => x.passes fr (pos e))
    (fun _ hi => ⟨hi.1.1.1, hi.2⟩) (fun e he => by simp [z.source e he])
  rw [thin, thick, passed] at H
  exact H.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (z.bins.trans hd)) _)

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows.Represents
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring
open Finset

variable {h k : ℕ}

def previous (i : B h) : B h := ⟨i.val - 1, by have := i.isLt; omega⟩

def back (f : B h → B k) (i : B h) := if f (previous i) = f i then previous i else i

def leader (f : B h → B k) : B h → B h := (fun g : B h → B h => g ∘ g)^[h] (back f)

theorem leader_eq (f : B h → B k) : leader f = (back f)^[2 ^ h] := by
  have go (n : ℕ) : (fun g : B h → B h => g ∘ g)^[n] (back f) = (back f)^[2 ^ n] := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_two, Function.iterate_add]
  exact go h

theorem leader_spec (f : B h → B k) (hf : Monotone f) (i : B h) :
    f (leader f i) = f i ∧ ∀ j, f j = f i → leader f i ≤ j := by
  let s := univ.filter fun j => f j = f i
  have hn : s.Nonempty := ⟨i, by simp [s]⟩
  let l := s.min' hn
  have he : f l = f i := (mem_filter.mp (min'_mem _ hn)).2
  have hl (j : B h) (hj : f j = f i) : l ≤ j := min'_le _ _ (by simpa [s])
  have range (j : B h) (lo : l ≤ j) (hi : j ≤ i) : f j = f i :=
    le_antisymm (hf hi) (he ▸ hf lo)
  have hb (j : B h) (lo : l ≤ j) (hi : j ≤ i) :
      (back f j).val = max l.val (j.val - 1) := by
    unfold back
    split_ifs with hj
    · have h := hl (previous j) (hj.trans (range j lo hi))
      exact (max_eq_right (show l.val ≤ j.val - 1 from h)).symm
    · have h : previous j < l := by
        by_contra! h
        exact hj ((range (previous j) h (le_trans (show previous j ≤ j from Nat.sub_le _ _) hi)).trans (range j lo hi).symm)
      have hl : l.val ≤ j.val := lo
      have ht : j.val - 1 < l.val := h
      omega
  have li := hl i rfl
  have go (n : ℕ) : ((back f)^[n] i).val = max l.val (i.val - n) := by
    induction n with
    | zero => simpa using (max_eq_right (show l.val ≤ i.val from li)).symm
    | succ n ih =>
      have h₁ : l.val ≤ ((back f)^[n] i).val := ih.symm ▸ le_max_left _ _
      have h₂ : ((back f)^[n] i).val ≤ i.val := ih.symm ▸ max_le li (Nat.sub_le _ _)
      rw [Function.iterate_succ_apply', hb _ h₁ h₂, ih]
      omega
  have eq : leader f i = l := by
    apply Fin.ext
    rw [leader_eq, go]
    have := i.isLt
    omega
  exact eq.symm ▸ ⟨he, hl⟩

theorem rank_sorted (f : B h → B k) (hf : Monotone f) (i : B h) :
    (i - leader f i).val = Control.rank f i := by
  obtain ⟨he, hl⟩ := leader_spec f hf i
  have hz : (univ.filter fun j => f j = f i ∧ j < i) = Ico (leader f i) i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Ico]
    exact ⟨fun h => ⟨hl j h.1, h.2⟩, fun h => ⟨le_antisymm (hf h.2.le) (he ▸ hf h.1), h.2⟩⟩
  rw [Control.rank, Control.histogram_some, hz, Fin.card_Ico]
  exact Fin.sub_val_of_le (hl _ rfl)

abbrev order (f : B h → B k) := permutation f (fun _ => true)

theorem order_le (f : B h → B k) {i j : B h} (h : i ≤ j) :
    f (order f i) < f (order f j) ∨ (f (order f i) = f (order f j) ∧ order f i ≤ order f j) := by
  have e := Tuple.monotone_sort (fun i => toLex (false, toLex (f i, i))) h
  rcases Prod.Lex.toLex_le_toLex.mp e with he | ⟨_, he⟩
  · exact (lt_irrefl _ he).elim
  · exact Prod.Lex.toLex_le_toLex.mp he

theorem order_mono (f : B h → B k) : Monotone (f ∘ order f) :=
  fun _ _ h => (order_le f h).elim LT.lt.le (fun e => e.1.le)

theorem rank_order (f : B h → B k) (i : B h) :
    Control.rank (f ∘ order f) i = Control.rank f (order f i) := by
  simp only [Control.rank, Control.histogram_some]
  apply card_equiv (order f)
  intro j
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨e, h⟩
    have hle := ((order_le f h.le).resolve_left (not_lt.mpr e.ge)).2
    exact ⟨e, hle.lt_of_ne ((order f).injective.ne h.ne)⟩
  · rintro ⟨e, h⟩
    refine ⟨e, lt_of_not_ge fun hj => ?_⟩
    exact h.not_ge ((order_le f hj).resolve_left (not_lt.mpr e.le)).2

def groupRank (f : B h → B k) : B h → B h :=
  (fun i => i - leader (f ∘ order f) i) ∘ (order f).symm

theorem groupRank_val (f : B h → B k) (i : B h) : (groupRank f i).val = Control.rank f i := by
  simp only [groupRank, Function.comp_apply, rank_sorted _ (order_mono f), rank_order,
    Equiv.apply_symm_apply]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows

variable {h k : ℕ}

def gather (x : Rows h k) (f : B h → B h) : Rows h k :=
  (x.active ∘ f, x.thick ∘ f, x.src ∘ f, x.item ∘ f, x.dest ∘ f)

private abbrev row (h k : ℕ) :=
  Format.lex (.lex .bit (.lex .bit (.addr k))) (.lex (.addr k) (.addr h))

private def entry (x : Rows h k) (i : B h) : (row h k).obj :=
  toLex (toLex (x.active i, toLex (x.thick i, x.src i)),
    toLex (if x.thick i then x.dest i else x.item i, i))

def perm (x : Rows h k) : Equiv.Perm (B h) := Tuple.sort (entry x)

theorem gather_sorted (x : Rows h k) : (x.gather x.perm).sorted := by
  let z := x.gather x.perm
  let key i := toLex (z.active i, toLex (z.thick i, z.src i))
  let val i := if z.thick i then z.dest i else z.item i
  have order {i j} (hij : i ≤ j) : key i < key j ∨ (key i = key j ∧ val i ≤ val j) := by
    have e := Tuple.monotone_sort (entry x) hij
    rcases Prod.Lex.toLex_le_toLex.mp e with a | ⟨a, b⟩
    · exact .inl a
    · exact .inr ⟨a, (Prod.Lex.toLex_le_toLex.mp b).elim LT.lt.le (fun hb => hb.1.le)⟩
  have between {i j p} (ij : i ≤ j) (jp : j ≤ p)
      (ha : z.active i = z.active p) (hb : z.thick i = z.thick p) (hs : z.src i = z.src p) :
      z.active j = z.active i ∧ z.thick j = z.thick i ∧ z.src j = z.src i ∧
        val i ≤ val j ∧ val j ≤ val p := by
    have e : key i = key p := by unfold key; rw [ha, hb, hs]
    have h₁ := order ij
    have h₂ := order jp
    have he : key j = key i := by grind
    have h₃ : z.key j = z.key i := he
    exact ⟨congrArg Prod.fst h₃, congrArg (fun t => t.2.1) h₃,
      congrArg (fun t => t.2.2) h₃, by grind, by grind⟩
  change z.sorted
  constructor
  · intro i j p ij jp hi hp hs
    obtain ⟨ha, hb, he, _⟩ := between ij jp (hi.1.trans hp.1.symm) (hi.2.trans hp.2.symm) hs
    exact ⟨⟨ha.trans hi.1, hb.trans hi.2⟩, he⟩
  · intro i j p ij jp hi hp hs ht
    obtain ⟨_, hb, _, lo, up⟩ := between ij jp (hi.1.trans hp.1.symm) (hi.2.trans hp.2.symm) hs
    simp [val, hb, hi.2, hp.2, ←ht] at lo up
    exact le_antisymm up lo
  · intro i j p ij jp hi hp hs ht
    obtain ⟨_, hb, _, lo, up⟩ := between ij jp (hi.1.trans hp.1.symm) (hi.2.trans hp.2.symm) hs
    simp [val, hb, hi.2, hp.2, ←ht] at lo up
    exact le_antisymm up lo

private theorem prepared (F : Type) [Field F] (h k : ℕ) :
    Circuit F (RowFmt h k) (.vec h (row h k)) entry
      ((RowFmt h k).width + 134 * (Format.vec h (row h k)).width) := by
  classical
  let enc := (Format.vec h (row h k)).code ∘ entry ∘ (RowFmt h k).code.symm
  have t : Install.Depends enc 3 := by
    rintro ⟨i, (j | j | j) | (j | j)⟩
    · refine ⟨{.inl (i, j)}, by simp, fun x y e => ?_⟩
      exact e (.inl (i, j)) (by simp)
    · refine ⟨{.inr (.inl (i, j))}, by simp, fun x y e => ?_⟩
      exact e (.inr (.inl (i, j))) (by simp)
    · refine ⟨{.inr (.inr (.inl (i, j)))}, by simp, fun x y e => ?_⟩
      change (Format.addr k).code ((Format.addr k).code.symm _) _ =
        (Format.addr k).code ((Format.addr k).code.symm _) _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e (.inr (.inr (.inl (i, j)))) (by simp)
    · let flag : (RowFmt h k).pins := .inr (.inl (i, ()))
      let data (b : Bool) (l : (Format.addr k).pins) : (RowFmt h k).pins :=
        .inr (.inr (.inr (if b then .inr (i, l) else .inl (i, l))))
      have value (x : (RowFmt h k).pins → Bool) :
          enc x (i, .inr (.inl j)) = x (data (x flag) j) := by
        change (Format.addr k).code (if x flag then (Format.addr k).code.symm (x ∘ data true)
          else (Format.addr k).code.symm (x ∘ data false)) j = _
        cases x flag <;> simp
      refine ⟨{flag, data false j, data true j}, Finset.card_le_three, fun x y e => ?_⟩
      rw [value, value, e flag (by simp)]
      cases y flag <;> exact e _ (by simp)
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  exact t.bnet F

theorem cheap_perm (F : Type) [Field F] (h k : ℕ) :
    Cheap F h (h + k + 1) (RowFmt h k) (Perm h) (fun x => ⇑(perm x)) 5 := by
  have flag := Coloring.small (F := F) (A := .pair .bit .bit) (by simp) (fun x => decide (x.1 < x.2))
  have cmp := lex_lt (lex_lt flag (lex_lt flag (numeric_lt F k))) (lex_lt (numeric_lt F k) (numeric_lt F h))
  have out := Circuit.project (F := F) (A := .vec h (row h k)) (D := Perm h)
    (f := fun x i => (x i).2.2) (fun z => (z.1, .inr (.inr z.2))) (fun _ _ => rfl)
  have hs := cmp.sort h
  have net := ((prepared F h k).comp hs).comp out
  refine ⟨_, net, ?_⟩
  simp only [Format.width_pair, Format.width_lex, Format.width_addr, Format.width_vec]
  rw [Format.width_bit]
  ring_nf
  omega

theorem cheap_gather (F : Type) [Field F] (h k : ℕ) :
    Cheap F h (h + k + 1) (.pair (RowFmt h k) (Perm h)) (RowFmt h k)
      (fun x => gather x.1 x.2) 20 := by
  let A := Format.pair (RowFmt h k) (Perm h)
  have hw : A.width ≤ 2 ^ h * (100 + (h + k + 1)) ^ 2 := by
    simp only [A, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [Format.width_bit]
    ring_nf
    omega
  have x := Cheap.id F hw
  have bit := Cheap.lookup F h (h + k + 1) .bit (by omega) (by simp)
  have addr := Cheap.lookup F h (h + k + 1) (.addr k) (by omega) (by simp; omega)
  have a := (x.fst.fst.pair x.snd).comp bit
  have b := (x.fst.snd.fst.pair x.snd).comp bit
  have c := (x.fst.snd.snd.fst.pair x.snd).comp addr
  have d := (x.fst.snd.snd.snd.fst.pair x.snd).comp addr
  have e := (x.fst.snd.snd.snd.snd.pair x.snd).comp addr
  exact (a.pair (b.pair (c.pair (d.pair e)))).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable (F : Type) [Field F] {h k t : ℕ}

abbrev Column (h k : ℕ) := Format.vec h (.addr k)

theorem column_width (h : ℕ) (hk : k ≤ t) : (Column h k).width ≤ 2 ^ h * (100 + t) ^ 1 := by
  simp only [Column, Format.width_vec, Format.width_addr, pow_one]
  exact Nat.mul_le_mul_left _ (by omega)

theorem cheap_eq (hk : k ≤ t) :
    Cheap F 0 t (.pair (.addr k) (.addr k)) .bit (fun z => decide (z.1 = z.2)) 2 := by
  refine ⟨_, numeric_eq F k, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  rw [Format.width_bit]
  ring_nf
  omega

private theorem cheap_back (hh : h ≤ t) (hk : k ≤ t) :
    Cheap F h t (Column h k) (Perm h) back 10 := by
  let A := Format.pair (.addr k) (.addr k)
  let D := Format.pair (.addr h) (.addr h)
  have ha : A.width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [A]; ring_nf; omega
  have hd : D.width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [D]; ring_nf; omega
  have pick (i : B h) : Cheap F 0 t A (.addr h)
      (fun z => if z.1 = z.2 then previous i else i) 6 := by
    have H := ((Cheap.const F ha hd (previous i, i)).pair (cheap_eq F hk)).comp ((cheap_select F h).widen hh)
    convert H.mono (d := 6) (by decide) using 1
    funext z
    simp
  have hw := column_width h hk
  have prev : Cheap F h t (Column h k) (Column h k) (fun f => f ∘ previous) 2 :=
    Cheap.project F hw hw (fun i => (previous i.1, i.2)) (fun _ _ => rfl)
  exact (((prev.pair (Cheap.id F hw)).zip.comp (Cheap.map _ pick)).mono (by decide))

theorem cheap_leader (hh : h ≤ t) (hk : k ≤ t) :
    Cheap F h t (Column h k) (Perm h) leader 15 := by
  have a := Cheap.id F (column_width h hh)
  have square := (a.pair a).comp (Cheap.lookup F h t (.addr h) hh (by simpa))
  exact ((cheap_back F hh hk).comp (square.iterate hh)).mono (by decide)

private theorem cheap_offset (hh : h ≤ t) :
    Cheap F h t (Perm h) (Perm h) (fun a i => i - a i) 15 := by
  have width := column_width h hh
  have base := Cheap.id F width
  have get := Cheap.lookup F h t (.addr h) hh (by simpa)
  have neg := ((Cheap.const F width width (fun i => -i)).pair base).comp get
  have inp := ((Cheap.const F width width id).pair neg).zip
  have add : Cheap F 0 t (.pair (.addr h) (.addr h)) (.addr h) (fun x => x.1 + x.2) 4 := by
    refine ⟨_, numeric_add F h, ?_⟩
    simp only [Format.width_pair, Format.width_addr]
    ring_nf
    omega
  convert (inp.comp (Cheap.map (fun _ => _) (fun _ => add))).mono (d := 15) (by decide) using 1
  funext a i
  exact sub_eq_add_neg _ _

theorem cheap_order (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) (fun f => ⇑(order f)) 41 := by
  have ha := column_width h (Nat.le_add_left k h)
  have hb : (Format.vec h .bit).width ≤ 2 ^ h * (100 + (h + k)) ^ 1 := by
    rw [Format.width_vec, Format.width_bit, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have H := ((Cheap.id F ha).pair (Cheap.const F ha hb (fun _ => true))).comp (cheap_permutation F h k)
  exact H.mono (by decide)

theorem cheap_sorted_leader (h k : ℕ) : Cheap F h (h + k) (Column h k) (Perm h)
    (fun f => leader (f ∘ order f)) 44 := by
  have hh := Nat.le_add_right h k
  have hk := Nat.le_add_left k h
  have sorted := ((Cheap.id F (column_width h hk)).pair (cheap_order F h k)).comp
    (Cheap.lookup F h (h + k) (.addr k) hh (by simp))
  exact (sorted.comp (cheap_leader F hh hk)).mono (by decide)

theorem cheap_inverse_order (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) (fun f => ⇑(order f).symm) 101 := by
  obtain ⟨g, hg, he⟩ := cheap_inverse F h
  have H := (cheap_order F h k).comp (hg.widen (Nat.le_add_right h k))
  have eq : g ∘ (fun f : B h → B k => ⇑(order f)) = fun f => ⇑(order f).symm := funext fun f => he _
  rwa [eq] at H

theorem cheap_groupRank (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) groupRank 103 := by
  have hh := Nat.le_add_right h k
  have a := (cheap_sorted_leader F h k).comp (cheap_offset F hh)
  have H := (a.pair (cheap_inverse_order F h k)).comp (Cheap.lookup F h (h + k) (.addr h) hh (by simp))
  exact H.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring
variable {h k : ℕ} (f : B h → B k)

def groupFirst := order f ∘ leader (f ∘ order f) ∘ (order f).symm

def groupLast := Fin.rev ∘ groupFirst (f ∘ Fin.rev) ∘ Fin.rev

def other (i : B h) := if groupFirst f i = i then groupLast f i else groupFirst f i

theorem first_spec (i : B h) :
    f (groupFirst f i) = f i ∧ ∀ j, f j = f i → groupFirst f i ≤ j := by
  let e := order f
  obtain ⟨he, hl⟩ := leader_spec (f ∘ e) (order_mono f) (e.symm i)
  have ht : f (groupFirst f i) = f i := he.trans (congrArg f (e.apply_symm_apply i))
  refine ⟨ht, fun j hj => ?_⟩
  have hle := hl (e.symm j) (by simpa using hj)
  have h := order_le f hle
  change f (groupFirst f i) < f (e (e.symm j)) ∨
    f (groupFirst f i) = f (e (e.symm j)) ∧ groupFirst f i ≤ e (e.symm j) at h
  rw [Equiv.apply_symm_apply, ht, hj] at h
  exact (h.resolve_left (lt_irrefl _)).2

theorem last_spec (i : B h) :
    f (groupLast f i) = f i ∧ ∀ j, f j = f i → j ≤ groupLast f i := by
  obtain ⟨he, hl⟩ := first_spec (f ∘ Fin.rev) i.rev
  refine ⟨by simpa [groupLast] using he, fun j hj => ?_⟩
  simpa [groupLast] using Fin.rev_le_rev.mpr (hl j.rev (by simpa using hj))

theorem other_spec (i : B h) :
    f (other f i) = f i ∧ ∀ j, f j = f i → j ≠ i → other f i ≠ i := by
  obtain ⟨he, hl⟩ := first_spec f i
  obtain ⟨he', hr⟩ := last_spec f i
  unfold other
  split_ifs with h
  · exact ⟨he', fun j hj hn h' => hn (le_antisymm ((hr j hj).trans_eq h')
      (h.symm.trans_le (hl j hj)))⟩
  · exact ⟨he, fun _ _ _ => h⟩

def lastRank := groupRank f ∘ groupLast f

theorem lastRank_val (i : B h) : (lastRank f i).val + 1 = Control.histogram f (f i) none := by
  obtain ⟨he, hr⟩ := last_spec f i
  rw [lastRank, Function.comp_apply, groupRank_val, Control.rank, Control.histogram_some, he,
    Control.histogram_none]
  let S := Finset.univ.filter fun j => f j = f i
  have hi : groupLast f i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  change _ = S.card
  rw [← Finset.card_erase_add_one hi]
  congr 2
  ext j
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun h => ⟨h.2.ne, h.1⟩, fun h => ⟨h.2, (hr j h.2).lt_of_ne h.1⟩⟩

variable (F : Type) [Field F]

theorem cheap_first (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) groupFirst 103 := by
  have get := Cheap.lookup F h (h + k) (.addr h) (by omega) (by simp)
  have a := ((cheap_order F h k).pair (cheap_sorted_leader F h k)).comp get
  exact ((a.pair (cheap_inverse_order F h k)).comp get).mono (by decide)

theorem cheap_last (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) groupLast 110 := by
  have hw := column_width h (Nat.le_add_left k h)
  have hi := column_width h (Nat.le_add_right h k)
  have get := Cheap.lookup F h (h + k) (.addr h) (by omega) (by simp)
  have rev : Cheap F h (h + k) (Column h k) (Column h k) (fun f => f ∘ Fin.rev) 2 :=
    Cheap.project F hw hw (fun i => (i.1.rev, i.2)) (fun _ _ => rfl)
  have a := rev.comp (cheap_first F h k)
  have r := Cheap.const F hw hi Fin.rev
  have b := (a.pair r).comp get
  exact ((r.pair b).comp get).mono (by decide)

theorem cheap_other (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) other 120 := by
  have hh := Nat.le_add_right h k
  have i := Cheap.const F (column_width h (Nat.le_add_left k h)) (column_width h hh) id
  have a := cheap_first F h k
  have b := cheap_last F h k
  have eq := (a.pair i).zip.comp (Cheap.map (fun _ => _) (fun _ => cheap_eq F hh))
  have H := (((b.pair a).zip.pair eq).zip.comp (Cheap.map (fun _ => _) (fun _ => (cheap_select F h).widen hh)))
  convert H.mono (d := 120) (by decide) using 1
  funext x i
  simp [other]

theorem cheap_lastRank (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) lastRank 112 :=
  (((cheap_groupRank F h k).pair (cheap_last F h k)).comp
    (Cheap.lookup F h (h + k) (.addr h) (by omega) (by simp))).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {h k : ℕ} (A : Format)

private def layout : slots (word A.width) ≃ A.pins :=
  @Fintype.equivOfCardEq _ _ (slotsFintype _) A.finite
    ((card_slots _).trans (wd_word _))

def Format.serial : A.obj ≃ B A.width :=
  (A.code.trans ((layout A).symm.arrowCongr (Equiv.refl _))).trans (Format.addr _).code.symm

def Format.keys (f : B h → A.obj) := A.serial ∘ f

theorem cheap_keys (F : Type) [Field F] (h : ℕ) (ha : A.width ≤ k) :
    Cheap F h k (.vec h A) (Column h A.width) A.keys 2 := by
  have b : (Format.vec h A).width ≤ 2 ^ h * (100 + k) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  apply Cheap.project F b (column_width h ha) (fun i => (i.1, layout A i.2))
  intro f i
  change (Format.addr A.width).code (A.serial (f i.1)) i.2 = _
  rw [Format.serial, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem keys_rank [DecidableEq A.obj] (f : B h → A.obj) (i : B h) :
    (groupRank (A.keys f) i).val = Control.rank f i := by
  rw [groupRank_val, Control.rank, Control.rank, Control.histogram_some, Control.histogram_some]
  congr 1
  ext j
  simp [Format.keys]

theorem keys_last [DecidableEq A.obj] (f : B h → A.obj) (i : B h) :
    (lastRank (A.keys f) i).val + 1 = (Finset.univ.filter fun j => f j = f i).card := by
  rw [lastRank_val, Control.histogram_none]
  congr 1
  ext j
  simp [Format.keys]

theorem same_group {D : Format} [DecidableEq A.obj] [DecidableEq D.obj]
    (f : B h → A.obj) (g : B h → D.obj) (i : B h) :
    lastRank (A.keys f) i = lastRank ((A.pair D).keys (fun j => (f j, g j))) i ↔
      ∀ j, f j = f i → g j = g i := by
  have hl := keys_last A f i
  have hr := keys_last (A.pair D) (fun j => (f j, g j)) i
  let s := Finset.univ.filter fun j => f j = f i
  let t := Finset.univ.filter fun j => (f j, g j) = (f i, g i)
  have sub : t ⊆ s := fun j h => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, congrArg Prod.fst (Finset.mem_filter.mp h).2⟩
  constructor
  · intro h j he
    rw [h] at hl
    have eq : t = s := Finset.eq_of_subset_of_card_le sub (hl.symm.trans hr).le
    have hm : j ∈ t := eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    exact congrArg Prod.snd (Finset.mem_filter.mp hm).2
  · intro h
    have eq : s = t := Finset.Subset.antisymm (fun j he => by
      obtain ⟨_, he⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext he (h j he)⟩) sub
    exact Fin.ext (Nat.succ_inj.mp (hl.trans ((congrArg Finset.card eq).trans hr.symm)))

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows

variable {h k : ℕ} (x : Rows h k)

abbrev ColorKey (k : ℕ) := Format.pair .bit (.pair .bit (.addr k))
abbrev RankKey (h k : ℕ) := Format.pair .bit (.pair (.addr k) (.addr h))
abbrev ItemKey (k : ℕ) := (ColorKey k).pair (.addr k)
abbrev BinKey (k : ℕ) := Format.pair .bit (.addr k)

def ordinal := groupRank ((ColorKey k).keys x.key)

def rankKey (i : B h) : (RankKey h k).obj := (x.active i, x.src i, x.ordinal i)

def friend := other ((RankKey h k).keys x.rankKey)

theorem friend_spec : x.friends x.friend := by
  intro i hi
  let f := (RankKey h k).keys x.rankKey
  let a := x.friend i
  have ord j : (x.ordinal j).val = Control.rank x.key j := keys_rank (ColorKey k) x.key j
  have eqn (j : B h) : f j = f i ↔ x.active j = true ∧ x.src j = x.src i ∧
      Control.rank x.key j = Control.rank x.key i := by
    simp only [f, Format.keys, Function.comp_apply, Equiv.apply_eq_iff_eq, rankKey,
      Prod.mk.injEq, hi.1, Fin.ext_iff, ord]
  have ho := other_spec f i
  obtain ⟨active, src, rank⟩ := (eqn a).mp ho.1
  have thick (ha : a ≠ i) : x.isThick a := by
    refine ⟨active, ?_⟩
    cases h : x.thick a
    · apply False.elim
      apply ha
      apply Control.rank_injective x.key
      exact Prod.ext (Prod.ext (active.trans hi.1.symm) (Prod.ext (h.trans hi.2.symm) src)) rank
    · rfl
  refine ⟨?_, fun h => ⟨thick h, src, rank⟩⟩
  intro j hj hs hr
  have ne : j ≠ i := by intro eq; subst j; simp [isThin, isThick] at hi hj; grind
  have ha := thick (ho.2 j ((eqn _).mpr ⟨hj.1, hs, hr⟩) ne)
  apply Control.rank_injective x.key
  exact Prod.ext (Prod.ext (ha.1.trans hj.1.symm) (Prod.ext (ha.2.trans hj.2.symm) (src.trans hs.symm)))
    (rank.trans hr.symm)

def itemKey (i : B h) : (ItemKey k).obj := (x.key i, x.item i)

def binKey (i : B h) : (BinKey k).obj := (decide (x.friend i = i), x.dest (x.friend i))

def sameBin (i : B h) :=
  decide (lastRank ((ItemKey k).keys x.itemKey) i =
    lastRank (((ItemKey k).pair (BinKey k)).keys (fun j => (x.itemKey j, x.binKey j))) i)

def mask (i : B h) := x.active i && !x.thick i && !(x.binKey i).1 && x.sameBin i

theorem mask_iff (i : B h) : x.mask i = true ↔ x.passes x.friend i := by
  have he : x.sameBin i = true ↔ ∀ j, x.itemKey j = x.itemKey i → x.binKey j = x.binKey i := by
    rw [sameBin, decide_eq_true_eq, same_group]
  simp only [mask, Bool.and_eq_true, Bool.not_eq_true', he, itemKey, key, binKey,
    decide_eq_false_iff_not, Prod.mk.injEq, passes, isThin]
  grind

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
variable (F : Type) [Field F] (h k : ℕ)

def overhead (h k : ℕ) := 2 * h + 4 * k + 4

private theorem widths :
    h + (ColorKey k).width ≤ overhead h k ∧
    h + (RankKey h k).width ≤ overhead h k ∧
    h + (ItemKey k).width ≤ overhead h k ∧
    h + ((ItemKey k).pair (BinKey k)).width ≤ overhead h k := by
  simp only [ColorKey, RankKey, ItemKey, BinKey, Format.width_pair, Format.width_addr, overhead]
  rw [Format.width_bit]
  omega

theorem row_width : (RowFmt h k).width ≤ 2 ^ h * (100 + overhead h k) ^ 1 := by
  simp only [RowFmt, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_one]
  rw [Format.width_bit]
  exact Nat.mul_le_mul_left _ (by unfold overhead; omega)

private theorem cheap_color :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h (ColorKey k)) key 10 := by
  have x := Cheap.id F (row_width h k)
  exact ((x.fst.pair (x.snd.fst.pair x.snd.snd.fst).zip).zip).mono (by decide)

theorem cheap_friend : Cheap F h (overhead h k) (RowFmt h k) (Perm h) friend 122 := by
  have hc := (widths h k).1
  have hr := (widths h k).2.1
  have x := Cheap.id F (row_width h k)
  have key := (cheap_color F h k).comp (cheap_keys (ColorKey k) F h (by omega))
  have rank := key.comp ((cheap_groupRank F h _).widen hc)
  have row := (x.fst.pair (x.snd.snd.fst.pair rank).zip).zip
  have keys := row.comp (cheap_keys (RankKey h k) F h (by omega))
  exact (keys.comp ((cheap_other F h _).widen hr)).mono (by decide)

private theorem cheap_missed :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h .bit) (fun x i => decide (friend x i = i)) 125 := by
  have hh : h ≤ overhead h k := by unfold overhead; omega
  have idx := Cheap.const F (row_width h k) (column_width h hh) id
  have eq := Cheap.map (h := h) (fun _ => _) (fun _ => cheap_eq F hh)
  exact (((cheap_friend F h k).pair idx).zip.comp eq).mono (by decide)

private theorem cheap_item :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h (ItemKey k)) itemKey 12 := by
  have x := Cheap.id F (row_width h k)
  exact ((cheap_color F h k).pair x.snd.snd.snd.fst).zip.mono (by decide)

private theorem cheap_bin :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h (BinKey k)) binKey 127 := by
  have hh : h ≤ overhead h k := by unfold overhead; omega
  have hk : k ≤ overhead h k := by unfold overhead; omega
  have x := Cheap.id F (row_width h k)
  have addr := (x.snd.snd.snd.snd.pair (cheap_friend F h k)).comp
    (Cheap.lookup F h (overhead h k) (.addr k) hh (by simpa))
  exact ((cheap_missed F h k).pair addr).zip.mono (by decide)

private theorem cheap_sameBin :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h .bit) sameBin 135 := by
  have hh : h ≤ overhead h k := by unfold overhead; omega
  have count (A : Format) (hw : h + A.width ≤ overhead h k) :=
    (cheap_keys A F h (by omega)).comp ((cheap_lastRank F h _).widen hw)
  have first := cheap_item F h k
  have both := (first.pair (cheap_bin F h k)).zip
  have a := first.comp (count _ (widths h k).2.2.1)
  have b := both.comp (count _ (widths h k).2.2.2)
  have eq := Cheap.map (h := h) (fun _ => _) (fun _ => cheap_eq F hh)
  exact ((a.pair b).zip.comp eq).mono (by decide)

private theorem cheap_bool (f : Bool × Bool → Bool) :
    Cheap F 0 (overhead h k) (.pair .bit .bit) .bit f 2 := by
  refine ⟨_, Coloring.small (A := .pair .bit .bit) (by simp) f, ?_⟩
  change 2 + 1 + 200 ≤ _
  ring_nf
  omega

theorem cheap_mask : Cheap F h (overhead h k) (RowFmt h k) (.vec h .bit) mask 140 := by
  have x := Cheap.id F (row_width h k)
  have notAnd := Cheap.map (h := h) (fun _ => _) (fun _ => cheap_bool F h k (fun z => z.1 && !z.2))
  have andNet := Cheap.map (h := h) (fun _ => _) (fun _ => cheap_bool F h k (fun z => z.1 && z.2))
  have thin := (x.fst.pair x.snd.fst).zip.comp notAnd
  have matched := (thin.pair (cheap_missed F h k)).zip.comp notAnd
  exact ((matched.pair (cheap_sameBin F h k)).zip.comp andNet).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
variable {h k : ℕ}

def control (x : Rows h k) : (B h → Bool) × (B h → B h) :=
  let y := x.gather x.perm
  (y.mask ∘ x.perm.symm, x.perm ∘ y.friend ∘ x.perm.symm)

theorem cheap_control (F : Type) [Field F] (h k : ℕ) :
    Cheap F h (overhead h k) (RowFmt h k) (.pair (.vec h .bit) (Perm h)) control 150 := by
  have hh : h ≤ overhead h k := by unfold overhead; omega
  have hk : h + k + 1 ≤ overhead h k := by unfold overhead; omega
  have forward := (cheap_perm F h k).widen hk
  have backward : Cheap F h (overhead h k) (RowFmt h k) (Perm h)
      (fun x => ⇑(perm x).symm) 101 := by
    obtain ⟨g, hg, he⟩ := cheap_inverse F h
    have H := forward.comp (hg.widen hh)
    have eq : g ∘ (fun x : Rows h k => ⇑(perm x)) = fun x => ⇑(perm x).symm := funext fun x => he _
    rwa [eq] at H
  have sorted := ((Cheap.id F (row_width h k)).pair forward).comp ((cheap_gather F h k).widen hk)
  have bit := Cheap.lookup F h (overhead h k) .bit hh (by rw [Format.width_bit]; omega)
  have addr := Cheap.lookup F h (overhead h k) (.addr h) hh (by simpa)
  have keep := ((sorted.comp (cheap_mask F h k)).pair backward).comp bit
  have mate := ((sorted.comp (cheap_friend F h k)).pair backward).comp addr
  exact (keep.pair ((forward.pair mate).comp addr)).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
open Packing Finset
open scoped Classical

variable {E P : Type} {r h k : ℕ} {src dst : E → P} {ix : E → Cell r}
  (x : P → Rows h k) (pos : E → B h) {tag : P → B k}

private structure SortedControls (m : Matching src dst ix) : Prop where
  mask : ∀ e, (m.plan (src e) (ix e)).isSome = (x (src e)).mask (pos e)
  mate : ∀ e, pos (m.mate e) = (x (src e.val)).friend (pos e.val)

private theorem decode {c : Color r} (enc : ∀ p, (x p).Represents src dst ix c p pos (tag p)) :
    ∃ m : Matching src dst ix, m.color = c ∧ SortedControls x pos m := by
  let take e := (x (src e)).passes (x (src e)).friend (pos e)
  have pick (e : E) : ∃ d : E, take e → src d = src e ∧
      pos d = (x (src e)).friend (pos e) ∧ Packing.thick c (ix d) := by
    by_cases he : take e
    · have ht := ((x (src e)).friend_spec _ he.1).2 he.2.1
      obtain ⟨d, hd, hp⟩ := (enc _).onto _ ht.1.1 (ht.2.1.trans ((enc _).source e rfl))
      exact ⟨d, fun _ => ⟨hd, hp, ((enc _).isThick d hd).mp (hp.symm ▸ ht.1)⟩⟩
    · exact ⟨e, fun h => (he h).elim⟩
  choose mate hm using pick
  have same (e d : E) (he : take e) (hs : src d = src e) (hi : ix d = ix e) :
      take d ∧ dst (mate d) = dst (mate e) := by
    let z := enc (src e)
    have ht := (z.isThin d hs).mpr (hi.symm ▸ (z.isThin e rfl).mp he.1)
    have hsrc := (z.source d hs).trans (z.source e rfl).symm
    have hit := (z.item d e hs rfl).mpr hi
    obtain ⟨hne, hdst⟩ := he.2.2 (pos d) ht hsrc hit
    have hd : take d := by
      unfold take
      rw [hs]
      refine ⟨ht, hne, fun j hj h₁ h₂ => ?_⟩
      obtain ⟨hn, h⟩ := he.2.2 j hj (h₁.trans hsrc) (h₂.trans hit)
      exact ⟨hn, h.trans hdst.symm⟩
    refine ⟨hd, (z.dest _ _ ((hm d hd).1.trans hs) (hm e he).1).mp ?_⟩
    rw [(hm d hd).2.1, (hm e he).2.1, hs]
    exact hdst
  let plan p t :=
    if h : ∃ e, src e = p ∧ ix e = t ∧ take e then some (dst (mate h.choose)) else none
  have used p t (h : (plan p t).isSome) : ∃ e, src e = p ∧ ix e = t ∧ take e := by
    by_contra hn
    simp only [plan, dite_eq_right hn, Option.isSome_none, Bool.false_eq_true] at h
  have spec (e : E) (he : take e) : plan (src e) (ix e) = some (dst (mate e)) := by
    have h : ∃ d, src d = src e ∧ ix d = ix e ∧ take d := ⟨e, rfl, rfl, he⟩
    unfold plan
    rw [dite_eq_left h, (same e _ he h.choose_spec.1 h.choose_spec.2.1).2]
  have selected (e : E) : (plan (src e) (ix e)).isSome ↔ take e := by
    constructor
    · intro h
      obtain ⟨d, hs, hi, hd⟩ := used _ _ h
      exact (same d e hd hs.symm hi.symm).1
    · intro he
      simp [spec e he]
  let f : {e // (plan (src e) (ix e)).isSome} ↪ E := ⟨fun e => mate e.val, by
    rintro ⟨e, he⟩ ⟨d, hd⟩ eq
    have te := (selected e).mp he
    have td := (selected d).mp hd
    have hs := (hm d td).1.symm.trans ((congrArg src eq.symm).trans (hm e te).1)
    have hp := (hm e te).2.1.symm.trans ((congrArg pos eq).trans (hm d td).2.1)
    unfold take at td
    rw [hs] at hp td
    exact Subtype.ext ((enc _).inj e d rfl hs ((x _).friend_injective (x _).friend_spec te td hp))⟩
  let m : Matching src dst ix := {
    color := c
    plan := plan
    thin p t h := by
      obtain ⟨e, _, rfl, he⟩ := used p t h
      exact ((enc _).isThin e rfl).mp he.1
    used p t h := by
      obtain ⟨e, hs, hi, _⟩ := used p t h
      exact ⟨e, hs, hi⟩
    mate := f
    spec e := by
      have he := (selected e.val).mp e.property
      exact ⟨(hm _ he).2.2, (hm _ he).1, spec _ he⟩ }
  refine ⟨m, rfl, ?_, fun e => (hm _ ((selected _).mp e.property)).2.1⟩
  intro e
  exact Bool.eq_iff_iff.mpr ((selected e).trans ((x _).mask_iff _).symm)

private theorem decoded_count [Fintype E] [Fintype P] {c : Color r}
    (enc : ∀ p, (x p).Represents src dst ix c p pos (tag p)) (sorted : ∀ p, (x p).sorted)
    (b K : ℕ) (size : ∀ p t, (univ.filter fun e => src e = p ∧ ix e = t).card ≤ b)
    (deg : ∀ p, ((univ.filter fun e => src e = p).image dst).card ≤ K)
    {m : Matching src dst ix} (hm : SortedControls x pos m) :
    (∑ p, min (univ.filter fun e => src e = p ∧ ¬Packing.thick c (ix e)).card
        (univ.filter fun e => src e = p ∧ Packing.thick c (ix e)).card) ≤
      m.count + b * K * Fintype.card P := by
  let selected := univ.filter fun e => (m.plan (src e) (ix e)).isSome
  have ht (p : P) :
      (univ.filter fun e => src e = p ∧ (x p).passes (x p).friend (pos e)) =
        selected.filter fun e => src e = p := by
    ext e
    simp only [selected, mem_filter, mem_univ, true_and, hm.mask, mask_iff]
    by_cases hp : src e = p <;> simp [hp]
  have h := sum_le_sum (s := univ) fun p _ =>
    (enc p).local_count (sorted p) (x p).friend_spec b K (size p) (deg p)
  simp_rw [ht] at h
  rw [sum_add_distrib, ← card_eq_sum_card_fiberwise (fun e _ => mem_univ (src e)),
    sum_const, card_univ, Nat.nsmul_eq_mul, mul_comm (Fintype.card P)] at h
  exact h

private theorem gather_enc {c : Color r} (enc : ∀ p, (x p).Represents src dst ix c p pos (tag p))
    (p : P) : ((x p).gather (x p).perm).Represents src dst ix c p
      (fun e => (x (src e)).perm.symm (pos e)) (tag p) := by
  let z := enc p
  constructor
  · intro e f he hf eq
    rw [he, hf] at eq
    exact z.inj e f he hf ((x p).perm.symm.injective eq)
  · intro e he
    simpa only [gather, active, he, Function.comp_apply, Equiv.apply_symm_apply] using z.active e he
  · intro i hi ht
    obtain ⟨e, he, hp⟩ := z.onto _ hi ht
    exact ⟨e, he, by rw [he, hp, Equiv.symm_apply_apply]⟩
  · intro e he
    simpa only [gather, Rows.src, he, Function.comp_apply, Equiv.apply_symm_apply] using z.source e he
  · intro e he
    simpa only [gather, Rows.thick, he, Function.comp_apply, Equiv.apply_symm_apply] using z.thick e he
  · intro e f he hf
    simpa only [gather, dest, he, hf, Function.comp_apply, Equiv.apply_symm_apply] using z.dest e f he hf
  · intro e f he hf
    simpa only [gather, item, he, hf, Function.comp_apply, Equiv.apply_symm_apply] using z.item e f he hf

structure Controls (m : Matching src dst ix) : Prop where
  mask : ∀ e, (m.plan (src e) (ix e)).isSome = (x (src e)).control.1 (pos e)
  mate : ∀ e, pos (m.mate e) = (x (src e.val)).control.2 (pos e.val)

theorem controlled_matching [Fintype E] [Fintype P] {c : Color r}
    (enc : ∀ p, (x p).Represents src dst ix c p pos (tag p))
    (b K : ℕ) (size : ∀ p t, (univ.filter fun e => src e = p ∧ ix e = t).card ≤ b)
    (deg : ∀ p, ((univ.filter fun e => src e = p).image dst).card ≤ K) :
    ∃ m : Matching src dst ix, m.color = c ∧ Controls x pos m ∧
      (∑ p, min (univ.filter fun e => src e = p ∧ ¬Packing.thick c (ix e)).card
        (univ.filter fun e => src e = p ∧ Packing.thick c (ix e)).card) ≤
        m.count + b * K * Fintype.card P := by
  let row p := (x p).gather (x p).perm
  let loc e := (x (src e)).perm.symm (pos e)
  have rep := gather_enc x pos enc
  obtain ⟨m, hc, hm⟩ := decode row loc rep
  refine ⟨m, hc, ⟨hm.mask, ?_⟩, decoded_count row loc rep (fun p => (x p).gather_sorted)
    b K size deg hm⟩
  intro e
  have he := hm.mate e
  unfold loc at he
  rw [(m.spec e).2.1] at he
  exact (x _).perm.symm_apply_eq.mp he

theorem controlled_subround [Fintype E] [Fintype P] (src dst : E → P) (ix : E → Cell r)
    (rows : Color r → P → Rows h k) (loc : Color r → E → B h) (key : Color r → P → B k)
    (enc : ∀ c p, (rows c p).Represents src dst ix c p (loc c) (key c p))
    (u L : ℝ) (K : ℕ) (hu : 0 < u) (hL : 0 ≤ L)
    (hs : ∀ p t, u * (univ.filter fun e => src e = p ∧ ix e = t).card ≤ L)
    (hd : ∀ p, ((univ.filter fun e => src e = p).image dst).card ≤ K) :
    ∃ m : Matching src dst ix, Controls (rows m.color) (loc m.color) m ∧
      u * Fintype.card E * (3 / 8) ≤ u * m.count + L * (K + 1) * Fintype.card P := by
  apply subround_of_matching src dst ix u L K hu hL hs
  intro c b hb
  obtain ⟨m, hm, hc, hn⟩ := controlled_matching (rows c) (loc c) (enc c) b K hb hd
  exact ⟨m, by rw [hm]; exact hc, hn⟩

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows

variable {h k : ℕ} (x : Rows h k)

private theorem equal_of_rankKey {i j : B h}
    (eq : x.rankKey i = x.rankKey j) (he : x.thick i = x.thick j) : i = j := by
  obtain ⟨ha, hs⟩ := Prod.mk.inj eq
  obtain ⟨hs, hr⟩ := Prod.mk.inj hs
  have ord i : (x.ordinal i).val = Control.rank x.key i := keys_rank (ColorKey k) x.key i
  exact Control.rank_injective x.key (Prod.ext (Prod.ext ha (Prod.ext he hs))
    ((ord i).symm.trans ((congrArg Fin.val hr).trans (ord j))))

private theorem friend_key (i : B h) : x.rankKey (x.friend i) = x.rankKey i :=
  (RankKey h k).serial.injective (other_spec ((RankKey h k).keys x.rankKey) i).1

private theorem friend_involutive : Function.Involutive x.friend := by
  intro i
  by_cases he : x.friend i = i
  · rw [he, he]
  let j := x.friend i
  have h₁ := x.friend_key i
  have h₂ := x.friend_key j
  have hn : x.friend j ≠ j :=
    (other_spec ((RankKey h k).keys x.rankKey) j).2 i
      (congrArg (RankKey h k).serial h₁.symm) (Ne.symm he)
  apply x.equal_of_rankKey (h₂.trans h₁)
  have hi : x.thick j ≠ x.thick i := mt (x.equal_of_rankKey h₁) he
  have hj : x.thick (x.friend j) ≠ x.thick j := mt (x.equal_of_rankKey h₂) hn
  cases ha : x.thick j <;> simp [ha] at hi hj <;> exact hj.trans hi.symm

theorem control_involutive : Function.Involutive x.control.2 := by
  intro i
  simp only [control, Function.comp_apply, Equiv.symm_apply_apply,
    friend_involutive (x.gather x.perm) _, Equiv.apply_symm_apply]

theorem control_source (i : B h) :
    x.active (x.control.2 i) = x.active i ∧ x.src (x.control.2 i) = x.src i := by
  let y := x.gather x.perm
  obtain ⟨ha, hs⟩ := Prod.mk.inj (y.friend_key (x.perm.symm i))
  have h := And.intro ha (Prod.mk.inj hs).1
  simpa only [control, y, gather, active, src, Function.comp_apply, Equiv.apply_symm_apply] using h

variable {E P : Type} {r : ℕ} {src dst : E → P} {ix : E → Packing.Cell r}
  {rows : P → Rows h k} {pos : E → B h} {m : Packing.Matching src dst ix}
  (ctl : Controls rows pos m)

include ctl

theorem Controls.back (i : {e // (m.plan (src e) (ix e)).isSome}) :
    (rows (src i.val)).control.2 (pos (m.mate i)) = pos i.val := by
  rw [ctl.mate]
  exact (rows _).control_involutive _

theorem Controls.used_iff {tag : P → B k}
    (enc : ∀ p, (rows p).Represents src dst ix m.color p pos (tag p)) (e : E) :
    (rows (src e)).control.1 ((rows (src e)).control.2 (pos e)) = true ↔
      ∃ i, m.mate i = e := by
  let x := rows (src e)
  constructor
  · intro h
    obtain ⟨ha, hs⟩ := x.control_source (pos e)
    obtain ⟨t, ht, hi⟩ := (enc _).onto _ (ha.trans ((enc _).active e rfl)) (hs.trans ((enc _).source e rfl))
    have hp : (m.plan (src t) (ix t)).isSome := by rw [ctl.mask, ht, hi]; exact h
    refine ⟨⟨t, hp⟩, (enc _).inj _ _ ((m.spec ⟨t, hp⟩).2.1.trans ht) rfl ?_⟩
    rw [ctl.mate]
    change (rows (src t)).control.2 (pos t) = _
    rw [ht, hi]
    exact x.control_involutive _
  · rintro ⟨i, rfl⟩
    rw [(m.spec i).2.1, ctl.back, ← ctl.mask]
    exact i.property

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Finset Packing Transcript
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h u n : ℕ}

abbrev tensor (B : Table F) (u : ℕ) : Table F :=
  ⟨copies B.1 u, copies B.2.1 u, fun x y => ∏ i : Fin u,
    B.2.2 ((bits B.1).symm (fun k => bits (copies B.1 u) x ((Diagonal.port B.1 u).symm (i, k))))
      ((bits B.2.1).symm (fun k => bits (copies B.2.1 u) y ((Diagonal.port B.2.1 u).symm (i, k))))⟩

def pin (B : Table F) (u : ℕ) : Ports (tensor B u) ≃ Fin u × Ports B :=
  ((Diagonal.port B.1 u).sumCongr (Diagonal.port B.2.1 u)).trans
    (Equiv.prodSumDistrib _ _ _).symm

theorem sample_tensor (B : Table F) (u : ℕ) (z : Ports (tensor B u) → Bool) :
    sample (tensor B u) z = ∏ i : Fin u, sample B (fun p => z ((pin B u).symm (i, p))) := by
  unfold sample tensor
  simp only [Equiv.apply_symm_apply]
  rfl

variable (G : Diagram F a b) (c : Cell h × Fin u ≃ Fin n)

private def unpack (W : G.V → Wire) :
    (Σ v : Cell h × G.V, slots (copies (W v.2) u)) ≃
      (Σ v : (Cell h × Fin u) × G.V, slots (W v.2)) where
  toFun q :=
    let p := Diagonal.port (W q.1.2) u q.2
    ⟨((q.1.1, p.1), q.1.2), p.2⟩
  invFun q := ⟨(q.1.1.1, q.1.2), (Diagonal.port (W q.1.2) u).symm (q.1.1.2, q.2)⟩
  left_inv q := by simp
  right_inv q := by obtain ⟨⟨⟨i, t⟩, v⟩, k⟩ := q; simp

abbrev gathered : Diagram F (copies a n) (copies b n) where
  V := Cell h × G.V
  E := (G.replicate c).E
  table v := tensor (G.table v.2) u
  src := (unpack G (fun v => (G.table v).1)).trans (G.replicate c).src
  dst := (unpack G (fun v => (G.table v).2.1)).trans (G.replicate c).dst

private theorem gather_src (i : Cell h) (t : Fin u) (v : G.V) (p : slots (G.table v).1) :
    (gathered G c).src ⟨(i, v), (Diagonal.port (G.table v).1 u).symm (t, p)⟩ =
      (G.replicate c).src ⟨((i, t), v), p⟩ := by simp [gathered, unpack, Equiv.trans_apply]

private theorem gather_dst (i : Cell h) (t : Fin u) (v : G.V) (p : slots (G.table v).2.1) :
    (gathered G c).dst ⟨(i, v), (Diagonal.port (G.table v).2.1 u).symm (t, p)⟩ =
      (G.replicate c).dst ⟨((i, t), v), p⟩ := by simp [gathered, unpack, Equiv.trans_apply]

private theorem vertex_gathered (x : Val (copies a n)) (y : Val (copies b n))
    (z : (G.replicate c).E → Bool) (i : Cell h) (v : G.V) :
    (gathered G c).vertex x y z (i, v) = ∏ t, (G.replicate c).vertex x y z ((i, t), v) := by
  unfold Diagram.vertex
  dsimp only [gathered, tensor]
  simp only [Equiv.apply_symm_apply]
  refine prod_congr rfl fun t _ => ?_
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext p
  · exact congrArg _ (gather_src G c i t v p)
  · exact congrArg _ (gather_dst G c i t v p)

theorem eval_gathered : (gathered G c).eval = (G.replicate c).eval := by
  funext x y
  unfold Diagram.eval
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.prod_prod_type, vertex_gathered]
  exact prod_congr rfl fun _ _ => prod_comm

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

variable (F : Type) [Field F]

def Fast (a : Wire) [L : LinearOrder (Val a)] : Prop :=
  DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) (10000 * (wd a + 1))

theorem select_net (a : Wire) :
    DNet F (.pair (.pair a a) .bit) a (fun x => if x.2 then x.1.1 else x.1.2) (10 * wd a + 2) := by
  obtain ⟨f, hf, _⟩ := Rewire.exists_of_width (a := a) (b := word (wd a)) (wd_word _).symm
  obtain ⟨g, hg, he⟩ := hf.inverse
  have k := ((selectWord F (wd a)).pre ((hf.par hf).par (.id _))).post hg
  convert k using 1
  funext ⟨⟨x, y⟩, b⟩
  cases b <;> exact (he _ _).mp rfl

variable (a : Wire) [LinearOrder (Val a)]

theorem Fast.exchange (h : Fast F a) :
    DNet F (.pair a a) (.pair a a) (fun x => (min x.1 x.2, max x.1 x.2)) (11000 * (wd a + 1)) := by
  have lo := select_net F a
  have hi := lo.pre ((Rewire.swap a a).par (.id .bit))
  have k := ((DNet.id F (.pair a a)).pair h).comp (lo.pair hi)
  convert k.mono (n := 11000 * (wd a + 1)) (by simp only [wd]; omega) using 1
  funext ⟨x, y⟩
  by_cases hh : x < y
  · simp [hh, min_eq_left hh.le, max_eq_right hh.le]
  · simp [hh, min_eq_right (le_of_not_gt hh), max_eq_left (le_of_not_gt hh)]

def sorter (j : ℕ) : Table F :=
  ⟨tree j a, tree j a, fun x y => if sortTree j x = y then 1 else 0⟩

@[simp] theorem arity_sorter (j : ℕ) : Processor.arity (sorter F a j) = 2 * 2 ^ j * wd a := by
  simp [Processor.arity, sorter, wd_tree]
  ring

theorem sort_cheap (hf : Fast F a) (j : ℕ) (hb : 1 ≤ wd a) :
    sorter F a j ∈ Processor.Cheap F 50000 2 := by
  obtain ⟨m, hm, h⟩ := sortTree_net (Fast.exchange F a hf) j
  refine ⟨m, ?_, h⟩
  simp only [arity_sorter]
  have hj : j ≤ Nat.clog 2 (1 + 2 * 2 ^ j * wd a) := by
    calc
      _ = Nat.clog 2 (2 ^ j) := (Nat.clog_pow 2 j (by decide)).symm
      _ ≤ _ := Nat.clog_mono_right 2 (by have := Nat.le_mul_of_pos_right (2 * 2 ^ j) hb; omega)
  calc
    _ ≤ 2 ^ j * (j + 1) ^ 2 * (50000 * wd a) := hm.trans (by gcongr; omega)
    _ = (2 ^ j * wd a) * 50000 * (1 + j) ^ 2 := by ring
    _ ≤ _ := by gcongr; nlinarith [Nat.zero_le (2 ^ j)]

theorem sort_wide (hf : Fast F a) (j l D k : ℕ) (hb : 1 ≤ wd a) (hj : 2 ≤ j)
    (harity : 2 * 2 ^ j * wd a ≤ D) (hl : 2 ^ k * (j + l - 2) ≤ 3 ^ k * (j - 2)) :
    DWide F D (Processor.Cheap F 50000 2) (tree (j + l) a) (tree (j + l) a)
      (sortTree (j + l)) (4 ^ k * (2 ^ l * (1 + 2 * 2 ^ j * wd a))) := by
  have h : DWide F D (Processor.Cheap F 50000 2) (tree j a) (tree j a)
      (sortTree j) (1 + 2 * 2 ^ j * wd a) := by
    have ha := arity_sorter F a j
    change wd (tree j a) + wd (tree j a) = _ at ha
    rw [← ha]
    exact ⟨_, le_rfl, Wide.table _ _ _ (ha.trans_le harity) (.inr (sort_cheap F a hf j hb))⟩
  exact (DWide.columnModel F D (Processor.Cheap F 50000 2)).sort_lift_iterate hj k hl (h.many (2 ^ l))

theorem sort_trivalent (hf : Fast F a) (w l m k : ℕ) (hw : 2 ≤ w) (hb : wd a ≤ 4 * w)
    (tag : Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) m)
    (hl : 2 ^ k * (w + l - 2) ≤ 3 ^ k * (w - 2)) :
    DNet F (tree (w + l) a) (tree (w + l) a)
      (sortTree (w + l)) (4 ^ k * (2 ^ l * (4 * m + 10000 * 2 ^ w * (w + 10000 * (wd a + 1) + 1)))) := by
  have h := Tagged.sort_one tag hb hf
  let n := 4 * m + 10000 * 2 ^ w * (w + 10000 * (wd a + 1) + 1)
  have many (t : ℕ) : DNet F (copies (tree w a) t) (copies (tree w a) t)
      (mapCopies (sortTree w) t) (t * n) := by
    induction t with
    | zero => exact ⟨0, Nat.zero_le _, Net.empty⟩
    | succ t ih => rw [Nat.succ_mul, Nat.add_comm (t * n)]; exact h.par ih
  exact Columns.sort_lift_iterate hw k hl (many (2 ^ l))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Classical Finset Packing Rounds.Stack

variable {F : Type} {a b : Wire} (G : Diagram F a b)

private theorem other_other (e : G.End) : other G (other G e) = e := by
  rcases e with (i|e)|(i|e) <;> rfl

def near (v : G.V) : Finset G.V :=
  insert v ((univ.filter (fun e => G.station e = v)).image (fun e => G.station (other G e)))

theorem near_symm (v w : G.V) (h : w ∈ near G v) : v ∈ near G w := by
  simp only [near, mem_insert, mem_image, mem_filter, mem_univ, true_and] at h ⊢
  rcases h with rfl|⟨e, hv, hw⟩
  · exact .inl rfl
  · exact .inr ⟨other G e, hw, by rw [other_other, hv]⟩

theorem card_near (v : G.V) : (near G v).card ≤ G.arity v + 1 := by
  rw [← G.degree, Fintype.card_subtype]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

theorem target_mem (e : G.E) : G.target e ∈ near G (G.source e) :=
  mem_insert_of_mem (mem_image.mpr ⟨.inl (.inr e), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)

def adjacent (v : G.V × Bool) := (near G v.1) ×ˢ (univ : Finset Bool)

theorem adj_symm (v w) (h : w ∈ adjacent G v) : v ∈ adjacent G w :=
  mem_product.mpr ⟨near_symm G _ _ (mem_product.mp h).1, mem_univ _⟩

theorem adj_size (ht : G.Trivalent) (v) : (adjacent G v).card ≤ 8 := by
  rw [adjacent, card_product, card_univ, Fintype.card_bool]
  exact Nat.mul_le_mul_right 2 ((card_near G v.1).trans (Nat.add_le_add_right (ht v.1) 1))

abbrev Outer (a b : Wire) := slots a ⊕ slots b

def fringe (a b : Wire) : Fringe a b (Outer a b) where
  tensor := id
  charge _ := 1
  cover t := by simp
  scale := 1
  pos := zero_lt_one
  le := le_rfl

theorem fringe_total (a b : Wire) : (fringe a b).Z = wd a + wd b := by
  simp [Fringe.Z, Fringe.reserve, fringe, Outer]

variable [Field F] {h n u : ℕ} (c : Cell h × Fin u ≃ Fin n)

def locate (s : Bool) (v : (gathered G c).V) : (G.V × Bool) × Cell h := ((v.2, s), v.1)

def groups : HostNet F (fringe (copies a n) (copies b n)) h u where
  diagram := gathered G c
  V := G.V × Bool
  E := G.E × Cell h
  src e := (G.source e.1, false)
  dst e := (G.target e.1, false)
  ix := Prod.snd
  units := {
    place := locate G c false
    bits := (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm
    left := fun ⟨_, _⟩ => rfl
    right := fun ⟨_, _⟩ => rfl }
  park := locate G c true ∘ portEnd (gathered G c)
  frozen p := p.2 = true
  N := adjacent G
  C := adjacent G
  ns := adj_symm G
  cs := adj_symm G
  sub _ := Subset.rfl
  kept _ := rfl
  core _ := ⟨Bool.false_ne_true, Bool.false_ne_true⟩
  edge e := mem_product.mpr ⟨target_mem G e.1, mem_univ _⟩
  tether _ := ⟨Bool.false_ne_true, rfl, mem_product.mpr ⟨mem_insert_self _ _, mem_univ _⟩⟩

private theorem arity_sum (ht : G.Trivalent) (s : Bool) (v : (G.V × Bool) × Cell h) :
    push (locate G c s) (fun i => ((gathered G c).arity i : ℝ)) v ≤
      if s = v.1.2 then 3 * u else 0 := by
  have bound (i : (gathered G c).V) : ((gathered G c).arity i : ℝ) ≤ 3 * u := by
    have he : (gathered G c).arity i = u * G.arity i.2 := by
      simp only [Diagram.arity, wd_copies, mul_add]
    rw [he, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht i.2)) (Nat.cast_nonneg _)
  refine (push_le_push _ bound v).trans ?_
  unfold push
  change (∑ i : Cell h × G.V, @ite ℝ (((i.2, s), i.1) = v) (propDecidable _) (3 * u) 0) ≤ _
  obtain ⟨⟨z, r⟩, i⟩ := v
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  by_cases eq : s = r <;> simp [eq, ite_and]

theorem bounded (ht : G.Trivalent) : (groups G c).Bounded 8 8 (3 * u) := by
  refine ⟨adj_size G ht, adj_size G ht, fun v i => ?_⟩
  rw [(groups G c).load_eq (v, i)]
  simp only [show (groups G c).past (v, i) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero]
  change push (locate G c false) _ (v, i) +
    1 * push (locate G c true ∘ portEnd (gathered G c)) (fun _ => 1) (v, i) ≤ _
  rw [one_mul, ← port_load]
  have h₁ := arity_sum G c ht false (v, i)
  have h₂ := arity_sum G c ht true (v, i)
  rw [site_arity] at h₂
  refine (add_le_add h₁ ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans h₂)).trans_eq ?_
  cases v.2 <;> simp

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Filter

variable {F : Type} [Field F]

def Service (F : Type) [Field F] (w : ℕ) (C : ℝ) (a b : Wire)
    (k : Val a → Val b → F) (budget : ℕ) : Prop :=
  (∃ v, Net F a b k v ∧ (v : ℝ) ≤ C * budget) ∧
    ∃ s ≤ budget, Wide F (2 ^ (w / 2)) (Processor.Cheap F 50000 2) a b k s

theorem arity_cap (w : ℕ) : (2 ^ (w / 2)) ^ 2 ≤ 2 ^ w := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

private theorem row_cap {w : ℕ} (hw : 64 ≤ w) : 8 * w ≤ 2 ^ (w / 4) := by
  have aux (n : ℕ) (hn : 16 ≤ n) : 32 * (n + 1) ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k _ ih => rw [pow_succ]; omega
  have := aux (w / 4) (by omega)
  omega

theorem cheap_arity {w b : ℕ} (hw : 64 ≤ w) (hb : b ≤ 4 * w) :
    2 * 2 ^ (w / 4) * b ≤ 2 ^ (w / 2) := by
  calc
    _ ≤ 2 ^ (w / 4) * (8 * w) := by
      rw [show 2 * 2 ^ (w / 4) * b = 2 ^ (w / 4) * (2 * b) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2 ^ (w / 4) * 2 ^ (w / 4) := Nat.mul_le_mul_left _ (row_cap hw)
    _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); omega

theorem sort_service {a : Wire} [LinearOrder (Val a)] (hf : Fast F a) {w j m : ℕ} {C : ℝ} (hw : 64 ≤ w) (hj : w ≤ j) (hj' : j ≤ 2 * w)
    (hb : 1 ≤ wd a) (hb' : wd a ≤ 4 * w) (hC : 1 ≤ C)
    (tag : Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) m)
    (hc : (m : ℝ) ≤ C * (2 : ℝ) ^ w * w) :
    Service F w C (tree j a) (tree j a) (sorter F a j).2.2 (10 ^ 12 * 2 ^ j * w) := by
  have hp (k : ℕ) (hk : k ≤ j) : 2 ^ (j - k) * 2 ^ k = (2 ^ j : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  constructor
  · have ht := sort_trivalent F a hf w (j - w) m 2 (by omega) hb' tag (by omega)
    rw [Nat.add_sub_of_le hj] at ht
    obtain ⟨v, hv, hv'⟩ := ht
    refine ⟨v, hv', ?_⟩
    have hp' : (2 : ℝ) ^ (j - w) * 2 ^ w = 2 ^ j := by exact_mod_cast hp w hj
    have hs : (w + 10000 * (wd a + 1) + 1 : ℕ) ≤ C * (50000 * (w : ℝ)) := by
      have : w + 10000 * (wd a + 1) + 1 ≤ 50000 * w := by omega
      exact (show (w + 10000 * (wd a + 1) + 1 : ℕ) ≤ 50000 * (w : ℝ) by exact_mod_cast this).trans
        (le_mul_of_one_le_left (by positivity) hC)
    calc
      _ ≤ (4 : ℝ) ^ 2 * (2 ^ (j - w) * (4 * m + 10000 * 2 ^ w * (w + 10000 * (wd a + 1) + 1 : ℕ))) := by exact_mod_cast hv
      _ ≤ 4 ^ 2 * (2 ^ (j - w) * (4 * (C * 2 ^ w * w) + 10000 * 2 ^ w * (C * (50000 * w)))) := by gcongr
      _ = C * (8000000064 * 2 ^ j * w) := by rw [← hp']; ring
      _ ≤ _ := by push_cast; gcongr; norm_num
  · have hle : w / 4 ≤ j := by omega
    have ht := sort_wide F a hf (w / 4) (j - w / 4) (2 ^ (w / 2)) 6 hb (by omega)
      (cheap_arity hw hb') (by omega)
    rw [Nat.add_sub_of_le hle] at ht
    obtain ⟨v, hv, hv'⟩ := ht
    refine ⟨v, hv.trans ?_, hv'⟩
    have hs : 1 + 2 * 2 ^ (w / 4) * wd a ≤ 9 * 2 ^ (w / 4) * w := by
      have : 0 < 2 ^ (w / 4) := by positivity
      nlinarith
    calc
      _ ≤ 4 ^ 6 * (2 ^ (j - w / 4) * (9 * 2 ^ (w / 4) * w)) := by gcongr
      _ = (4 ^ 6 * 9) * 2 ^ j * w := by rw [← hp _ hle]; ring
      _ ≤ _ := by gcongr; norm_num

theorem frequent_tags (bad : ¬ Tagged.Hard F) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ w : ℕ in atTop, ∃ m, Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) m ∧
      (m : ℝ) ≤ (w : ℝ) ^ ε * (2 : ℝ) ^ w * w := by
  by_contra! h
  refine bad ⟨ε, hε, ?_⟩
  filter_upwards [h] with w hw m hm
  simpa only [mul_comm, mul_left_comm, mul_assoc] using (hw m hm).le

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Finset

variable {F : Type} [Field F] {a b : Wire} {w : ℕ} {C : ℝ}

theorem Service.mono {k : Val a → Val b → F} {m n : ℕ}
    (h : Service F w C a b k m) (hmn : m ≤ n) (hc : 0 ≤ C) : Service F w C a b k n := by
  obtain ⟨⟨v, hv, hcost⟩, s, hs, hw⟩ := h
  exact ⟨⟨v, hv, hcost.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hc)⟩, s, hs.trans hmn, hw⟩

def SortTables (F : Type) [Field F] (w : ℕ) : Set (Table F) :=
  {T | ∃ (j : ℕ) (a : Wire) (_ : LinearOrder (Val a)), Fast F a ∧
    w ≤ j ∧ j ≤ 2 * w ∧ w ≤ wd a ∧ wd a ≤ 4 * w ∧ T = sorter F a j}

def Allowed (F : Type) [Field F] (w : ℕ) : Set (Table F) :=
  SortTables F w ∪ {T | T ∈ Processor.Cheap F 50000 2 ∧
    Processor.arity T ≤ 2 ^ ((Nat.clog 2 w) ^ 3) ∧ Processor.arity T ≤ 2 ^ (w / 2)}

theorem sort_allowed : SortTables F w ⊆ Allowed F w := fun _ h => Or.inl h

theorem service_of_diagram (G : Diagram F a b) (cost : G.V → ℕ)
    (h : ∀ v, Service F w C (G.table v).1 (G.table v).2.1 (G.table v).2.2 (cost v)) :
    Service F w C a b G.eval (∑ v, cost v) := by
  classical
  constructor
  · choose v hv hcost using fun i => (h i).1
    refine ⟨∑ i, v i, Diagram.realize (Net F) Net.empty Net.par Net.pre Net.post Net.trace G v hv, ?_⟩
    simp only [Nat.cast_sum, mul_sum]
    exact sum_le_sum fun i _ => hcost i
  · choose s hs hw using fun i => (h i).2
    exact ⟨∑ i, s i, sum_le_sum (fun i _ => hs i),
      Diagram.realize _ Wide.empty Wide.par Wide.pre Wide.post Wide.trace G s hw⟩

theorem expand {u v m : ℕ} {k : Val a → Val b → F} (hw : 64 ≤ w) (hC : 1 ≤ C)
    (tag : Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) m)
    (hc : (m : ℝ) ≤ C * (2 : ℝ) ^ w * w)
    (hl : ((2 + (Nat.clog 2 w) ^ 3) ^ 2 : ℕ) ≤ C)
    (h : Wide F u (Allowed F w) a b k v) : Service F w C a b k (10 ^ 12 * v) := by
  have table (T : Table F) (ht : Processor.arity T ≤ 3 ∨ T ∈ Allowed F w) :
      Service F w C T.1 T.2.1 T.2.2 (10 ^ 12 * (1 + Processor.arity T)) := by
    rcases ht with ht | ⟨j, b, _, hf, hj, hj', hb, hb', rfl⟩ | ⟨hcheap, hsmall, hD⟩
    · have hk := Net.table (F := F) T.1 T.2.1 T.2.2 ht
      have hu : 3 ≤ 2 ^ (w / 2) := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ w / 2 by omega)
        omega
      obtain ⟨s, hs, h⟩ := hk.includeWide (L := Processor.Cheap F 50000 2) hu
      have h' : Service F w C T.1 T.2.1 T.2.2 4 := ⟨⟨1, hk, by norm_num; linarith⟩, s, hs, h⟩
      exact h'.mono (by omega) (by linarith)
    · refine (sort_service hf hw hj hj' (by omega) hb' hC tag hc).mono ?_ (by linarith)
      rw [arity_sorter, mul_assoc (10 ^ 12)]
      apply Nat.mul_le_mul_left
      have := Nat.mul_le_mul_left (2 ^ j) hb
      rw [mul_assoc 2]
      omega
    · let n := Processor.arity T
      have hlog : Nat.clog 2 (1 + n) ≤ (Nat.clog 2 w) ^ 3 + 1 := by
        apply (Nat.clog_le_iff_le_pow (by decide)).mpr
        rw [pow_succ]
        have := Nat.two_pow_pos ((Nat.clog 2 w) ^ 3)
        omega
      obtain ⟨v, hv, hnet⟩ := show T ∈ Processor.Cheap F 50000 2 from hcheap
      refine ⟨⟨v, hnet, ?_⟩, 1 + n, by omega, Wide.table _ _ _ hD (.inr hcheap)⟩
      have hv' : v ≤ 10 ^ 12 * (1 + n) * ((2 + (Nat.clog 2 w) ^ 3) ^ 2) := calc
        _ ≤ (1 + n) * 50000 * (1 + Nat.clog 2 (1 + n)) ^ 2 := hv
        _ ≤ _ := by
          rw [mul_comm (1 + n) 50000]
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_right _ (by norm_num)
          · exact Nat.pow_le_pow_left (by omega) 2
      rw [mul_comm C]
      exact (Nat.cast_le.mpr hv').trans (by rw [Nat.cast_mul]; gcongr)
  obtain ⟨G, he, had, hs⟩ := h.diagram
  have hv := service_of_diagram G (fun i => 10 ^ 12 * (1 + G.arity i)) (fun i => table _ (had i).2)
  rw [he, ← mul_sum] at hv
  rw [← hs]
  exact hv

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Lookup

variable {F : Type} [Field F] {w u : ℕ}

theorem lookup (a : Wire) (f : Val a → F) (hbig : w ≤ wd a)
    (hsmall : wd a + 1 ≤ 2 * w)
    (harity : 2 * 2 ^ (wd a + 1) * (2 * wd a + 2) ≤ u) (hu : 3 ≤ u) :
    ∃ s ≤ 10000 * 2 ^ (wd a) * (1 + wd a),
      Wide F u (SortTables F w) (tree (wd a) a) .unit
        (fun x _ => ((flatten (wd a) x).map f).prod) s := by
  let t := wd a
  let L := SortTables F w
  let _ := keyOrder a
  let _ := rowOrder a
  obtain ⟨z, hn, hall, he⟩ := sort_dict a (row_query a) (row_key a)
  have hr : wd (row a) = 2 * t + 2 := by simp [wd, t]; omega
  have cmp : Fast F (row a) := (row_compare F a).mono (by rw [hr]; omega)
  have hd : Processor.arity (sorter F (row a) (t + 1)) = 2 * 2 ^ (t + 1) * (2 * t + 2) := by
    rw [arity_sorter, hr]
  have ok : sorter F (row a) (t + 1) ∈ L :=
    ⟨t + 1, row a, inferInstance, cmp, by omega, hsmall, by omega, by omega, rfl⟩
  have hs : DWide F u L (tree (t + 1) (row a)) (tree (t + 1) (row a))
      (sortTree (t + 1)) (1 + 2 * 2 ^ (t + 1) * (2 * t + 2)) := by
    rw [← hd]
    exact ⟨_, le_rfl, Wide.table _ _ _ (hd.trans_le harity) (.inr ok)⟩
  have prep := (queries_net F a t).par (dict_net F a t z)
  have accept := ((DWide.of_dnet hu prep).comp hs).comp (DWide.of_dnet hu (scan_net F a (t + 1)))
  obtain ⟨v, hv, check⟩ := accept
  have pin := Wide.table (K := F) (labels := L) .bit .unit (fun b _ => if b then 1 else 0)
    (show wd .bit + wd .unit ≤ u by simp only [wd]; omega) (.inl (by decide))
  have valid : Wide F u L (.pair (tree t a) (tree t (count a))) .unit
      (fun y _ => if expected a (flatten t y.1) t z = y.2 then 1 else 0) (v + 2) := by
    convert check.comp pin using 1 <;> try rfl
    funext y _
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have eqn : scan a (t + 1) (sortTree (t + 1) (queries a t y.1, dict a t z y.2)) =
        decide (expected a (flatten t y.1) t z = y.2) := by
      unfold scan
      rw [he, fold_dict a (flatten t y.1) t z y.2 true, Bool.true_and]
    simp only [eqn, decide_eq_true_eq]
  obtain ⟨r, hc, weights⟩ := (weights_net F a f t z).includeWide (L := L) hu
  have out := ((valid.par weights).pre (.unit' _)).trace
  refine ⟨v + 2 + r, ?_, ?_⟩
  · have h2 : 0 < 2 ^ t := pow_pos (by decide) _
    simp only [hr, pow_succ] at hv
    change v + 2 + r ≤ 10000 * 2 ^ t * (1 + wd a)
    dsimp only [t] at *
    nlinarith only [h2, hv, hc]
  · simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      t, weight_lookup a f _ z hn hall] using out

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Classical Finset Install Transcript

variable {F X I R : Type} [Field F] [Fintype X] [Fintype I] [Fintype R]

omit [Fintype X] in
theorem tap_depends {Y : Type} (read : Y → X ⊕ Bool) :
    Depends (fun x => Sum.elim x id ∘ read) 1 := by
  intro i
  cases h : read i with
  | inl t => exact ⟨{t}, by simp, fun x y he => by simp [h, he t (by simp)]⟩
  | inr v => exact ⟨∅, by simp, fun x y _ => by simp [h]⟩

theorem dictionary {w j u : ℕ} (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (hI : Fintype.card I < j) (hR : Fintype.card R ≤ 2 ^ j)
    (k : (I → Bool) → F) (r : R → I → X ⊕ Bool) :
    WideWeight F u (SortTables F w)
      (fun x => ∏ p, k (Sum.elim x id ∘ r p))
      (4 * Fintype.card X + 11000 * 2 ^ j * (1 + j)) := by
  let b := word j
  let names : Option I ↪ slots (word j) :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hI)).some
  let row : R ↪ Fin (2 ^ j) := (Function.Embedding.nonempty_of_card_le (by simpa using hR)).some
  let data (p : R) (i : Option I) : X ⊕ Bool := i.elim (.inr true) (r p)
  let taps := Function.extend row
    (fun p => Function.extend names (data p) (fun _ => .inr false)) (fun _ _ => .inr false)
  let f (x : Val (word j)) := if bits b x (names none) then k (fun i => bits b x (names (some i))) else 1
  have all (x : X → Bool) :
      (∏ i : Fin (2 ^ j), f ((bits b).symm (Sum.elim x id ∘ taps i))) =
        ∏ p, k (Sum.elim x id ∘ r p) := by
    rw [← prod_subset (subset_univ (univ.image row))]
    · rw [prod_image row.injective.injOn]
      refine prod_congr rfl fun p _ => ?_
      simp only [f, taps, Equiv.apply_symm_apply, Function.comp_apply,
        row.injective.extend_apply, names.injective.extend_apply, data, Option.elim_none,
        Option.elim_some, Sum.elim_inr, id_eq, ite_true]
      rfl
    · intro i _ hi
      have hn : ¬∃ p, row p = i := by simpa only [mem_image, mem_univ, true_and] using hi
      simp [taps, Function.extend_apply' _ _ _ hn, f]
  have hlookup := lookup (word j) f (w := w) (u := u)
    (by simpa using hj) (by simpa using hj') (by simpa using ha) hu
  rw [wd_word] at hlookup
  obtain ⟨m, hm, hnet⟩ := hlookup
  obtain ⟨L, hL⟩ := Layout.exists_tree (word j) j
  let read : Fin (2 ^ j) × slots (word j) → X ⊕ Bool := Function.uncurry taps
  intro a ix
  have g := (tap_depends read).bnet F a (tree j (word j)) ix L.positions
  obtain ⟨n, hn, net⟩ := DWide.of_dnet (L := SortTables F w) hu g
  refine ⟨n + m, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, MatrixExponent.card_slots, wd_word, localCost] at hn
    change n ≤ 4 * (Fintype.card X + 34 * (2 ^ j * j)) at hn
    nlinarith only [hn, hm, Nat.zero_le (2 ^ j * j), Nat.zero_le (2 ^ j)]
  · have comp := net.comp hnet
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at comp
    convert comp using 1
    funext x _
    rw [← hL, List.map_ofFn, List.prod_ofFn]
    refine (all _).symm.trans ?_
    refine prod_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Layout.read, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rfl

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Packing

variable {F : Type} [Field F] {x y : Wire} {u h : ℕ}

def ordinal (h u : ℕ) : Cell h × Fin u ≃ Fin (2 ^ h * u) :=
  Fintype.equivOfCardEq (by simp [Cell])

abbrev start (G : Diagram F x y) (h u : ℕ) := groups G (ordinal h u)

theorem start_seats (G : Diagram F x y) :
    (start G h u).seats = 2 * Fintype.card G.V * 2 ^ h := by
  change Fintype.card (G.V × Bool) * 2 ^ h = _
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm (Fintype.card G.V)]

theorem start_width (G : Diagram F x y) :
    (start G h u).X = 2 ^ h * u * Fintype.card G.E := by
  change Fintype.card (G.E × Cell h) * u = _
  rw [Fintype.card_prod, card_cell]
  ring

theorem start_exact (G : Diagram F x y) :
    (start G h u).diagram.eval = power G.eval (2 ^ h * u) :=
  (eval_gathered G _).trans (G.eval_replicate _)

theorem reduce {b n e K : ℕ} {ρ C : ℝ} (R : Reduction F 8 3 b n e K ρ C) (hρ : ρ ≤ 1)
    (G : Diagram F x y) (hg : G.Trivalent) (M r a z : ℕ)
    (hsize : Fintype.card G.V + wd x + wd y ≤ M) (hz : 0 < z) (hu : u = b * z)
    (hh : a + n * r ≤ h) (hsl : 12 * K ≤ ρ * (2 : ℝ) ^ r) :
    let d := 2 ^ h * u
    (start G h u).Expands (K * (5 * 2 ^ h * M * b)) (fun Q : HostNet F _ a z =>
      Q.seats ≤ K * (2 * M * 2 ^ h) ∧ Q.Bounded 3 (8 ^ e) (K * (6 * (u : ℝ))) ∧
      Q.X ≤ (d : ℝ) * ((3 + C) * ρ * M + C * (wd x + wd y : ℕ)) ∧
      Q.seats ≤ K * (start G h u).seats ∧ Q.mass ≤ 10 * K * d * M ∧
      (∀ p, Q.past p ≤ 6 * u * K * 2 ^ r) ∧ (start G h u).Tracks Q K) := by
  let d := 2 ^ h * u
  let cap := 10 * K * d * M
  let H := (start G h u).reserve cap (r + 1)
  let L := { (fringe (copies x d) (copies y d)) with cap, discount := r + 1 }
  let σ := ρ * d * M / 2
  have hp := R.factor
  have hc := R.loss
  have hσ : 0 ≤ σ := by unfold σ; positivity
  have hV : Fintype.card G.V ≤ M := by omega
  have hE : Fintype.card G.E ≤ 3 * M := by have := G.volume_trivalent hg; omega
  have hS : H.seats ≤ 2 * M * 2 ^ h := by
    change (start G h u).seats ≤ _
    rw [start_seats]
    gcongr
  have hX : (H.X : ℝ) ≤ d * (3 * M : ℕ) := by
    change ((start G h u).X : ℝ) ≤ _
    rw [start_width, Nat.cast_mul]
    gcongr

  have reserve : L.reserve ≤ σ := by
    change (cap : ℝ) / (2 : ℝ) ^ (r + 1) ≤ ρ * d * M / 2
    rw [div_le_iff₀ (by positivity), pow_succ]
    have he : 10 * (K : ℝ) ≤ ρ * (2 : ℝ) ^ r := by linarith [Nat.cast_nonneg (α := ℝ) K]
    unfold cap
    push_cast
    linarith only [mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ d * M by positivity)]
  have hZ : L.Z + σ ≤ d * (wd x + wd y : ℕ) + ρ * d * M := by
    have he : L.Z = (fringe (copies x d) (copies y d)).Z + L.reserve := by
      unfold Fringe.Z
      rw [show (fringe (copies x d) (copies y d)).reserve = 0 by simp [Fringe.reserve, fringe], add_zero]
    rw [he, fringe_total, wd_copies, wd_copies]
    push_cast
    unfold σ at reserve ⊢
    linarith only [reserve]
  have hk : K ≤ 2 ^ r := by
    have : (K : ℝ) ≤ (2 : ℝ) ^ r := calc
      _ ≤ (12 : ℝ) * K := by linarith [Nat.cast_nonneg (α := ℝ) K]
      _ ≤ _ := hsl.trans (mul_le_of_le_one_left (by positivity) hρ)
    exact_mod_cast this
  have hslack : (K : ℝ) * (3 * u) * H.seats ≤ σ * (2 : ℝ) ^ r := calc
    _ ≤ (K : ℝ) * (3 * u) * (2 * M * 2 ^ h : ℕ) := by gcongr
    _ = (12 * K) * (d : ℝ) * M / 2 := by unfold d; push_cast; ring
    _ ≤ (ρ * (2 : ℝ) ^ r) * (d : ℝ) * M / 2 := by gcongr
    _ = _ := by unfold σ; ring
  have enough : H.X + (L.Z + σ) ≤ 5 * (d : ℝ) * M := calc
    _ ≤ (d : ℝ) * (3 * M : ℕ) + (d * (wd x + wd y : ℕ) + ρ * d * M) := add_le_add hX hZ
    _ ≤ (d : ℝ) * (3 * M : ℕ) + (d * (M : ℝ) + 1 * d * M) := by
      have hxy : wd x + wd y ≤ M := by omega
      gcongr
    _ = _ := by push_cast; ring
  have budget : H.X + (L.Z + σ) ≤ ((5 * 2 ^ h * M * b : ℕ) : ℝ) * z :=
    enough.trans_eq (by unfold d; rw [hu]; push_cast; ring)
  have empty : (start G h u).mass = 0 := by
    change ∑ _ : (start G h u).V × Cell h, (0 : ℕ) = 0
    simp
  have hb : H.Bounded 8 8 (3 * u) :=
    (bounded G (ordinal h u) hg).start_budget _ empty cap (r + 1)
  obtain ⟨I, _, Q, num, ev, ok⟩ := R.run H z r a 8 (5 * 2 ^ h * M * b) (3 * u) σ hz hu
    (by linarith [Nat.cast_nonneg (α := ℝ) u]) le_rfl hb hσ hh hk hslack budget

  refine ⟨I, inferInstance, fun i => (Q i).reserve 0 0, num, ev, fun i => ?_⟩
  obtain ⟨same, hs, hb, hx, hm, tk⟩ := ok i
  have hcap : (Q i).mass ≤ cap := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ (H.mass : ℝ) + 2 * (K : ℝ) * (H.X + (L.Z + σ)) := hm
      _ ≤ 0 + 2 * (K : ℝ) * (5 * (d : ℝ) * M) := by
        rw [show H.mass = 0 from empty, Nat.cast_zero]
        gcongr
      _ = (cap : ℝ) := by unfold cap; push_cast; ring
  have hpast (p : (Q i).V × Cell a) : (Q i).past p ≤ 6 * u * K * 2 ^ r := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ ((K : ℝ) * (3 * u)) * (2 : ℝ) ^ (r + 1) := hb.past _ hcap p
      _ = _ := by push_cast; ring
  refine ⟨same, hs.trans (Nat.mul_le_mul_left K hS),
    (hb.drop_budget _ 0).mono le_rfl le_rfl (by gcongr; norm_num), hx.trans ?_, hs, hcap, hpast, tk⟩
  calc
    _ ≤ ρ * ((d : ℝ) * (3 * M : ℕ)) + C * (d * (wd x + wd y : ℕ) + ρ * d * M) := add_le_add (mul_le_mul_of_nonneg_left hX hp) (mul_le_mul_of_nonneg_left hZ hc)
    _ = _ := by unfold d; push_cast; ring

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

theorem Preserves.code {F T : Type} {x y : Wire} {L : Fringe x y T} {h a u z K : ℕ}
    {G : HostNet F L h u} {Q : HostNet F L a z}
    (p : G.Preserves Q) (size : Q.seats ≤ K * G.seats) :
    ∃ f : Q.V ↪ G.V × Fin (K * 2 ^ (h - a)), ∀ t, (f (Q.park t).1).1 = (G.park t).1 := by
  obtain ⟨_, _, _, ⟨m, hm, _⟩, B, _, e, he⟩ := p
  by_cases hn : Nonempty G.V
  swap
  · let f : Q.V ↪ G.V × Fin (K * 2 ^ (h - a)) :=
      ⟨fun v => (hn ⟨(e v).1⟩).elim, fun v _ _ => (hn ⟨(e v).1⟩).elim⟩
    exact ⟨f, fun t => (hn ⟨(G.park t).1⟩).elim⟩
  have ha : a ≤ h := by
    have ht := Fintype.card_le_of_surjective m hm
    simpa only [card_cell, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] using ht
  have lim : Fintype.card B ≤ K * 2 ^ (h - a) := by
    unfold seats at size
    rw [Fintype.card_congr e, Fintype.card_prod, show (2 : ℕ) ^ h = 2 ^ (h - a) * 2 ^ a by
      rw [← pow_add, Nat.sub_add_cancel ha]] at size
    have hv : 0 < Fintype.card G.V * 2 ^ a := by
      exact Nat.mul_pos (Fintype.card_pos_iff.mpr hn) (by positivity)
    apply Nat.le_of_mul_le_mul_left _ hv
    simpa only [mul_assoc, mul_left_comm, mul_comm] using size
  obtain ⟨g⟩ : Nonempty (B ↪ Fin (K * 2 ^ (h - a))) := Function.Embedding.nonempty_of_card_le (by simpa)
  exact ⟨e.toEmbedding.trans ((Function.Embedding.refl _).prodMap g), he⟩

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Packing Finset
open scoped Classical

def bit (h u : ℕ) (x y : Wire) :
    ((Cell h × Fin u) × Outer x y) ≃ Outer (copies x (2 ^ h * u)) (copies y (2 ^ h * u)) :=
  ((ordinal h u).prodCongr (.refl _)).trans <|
    (Equiv.prodSumDistrib _ _ _).trans ((Diagonal.port x _).symm.sumCongr (Diagonal.port y _).symm)

variable {F : Type} [Field F] {x y : Wire} {h u a z K : ℕ} (G : Diagram F x y)

private theorem start_locate (side : Bool) (i : Outer x y) (s : Cell h) (t : Fin u) :
    locate G (ordinal h u) side (portEnd (start G h u).diagram (bit h u x y ((s, t), i))) = ((portEnd G i, side), s) := by
  cases i with
  | inl i =>
    let q := (Diagonal.port x (2 ^ h * u)) ((Diagonal.port x (2 ^ h * u)).symm ((ordinal h u) (s, t), i))
    change (((G.src.symm (.inl q.2)).1, side), ((ordinal h u).symm q.1).1) = _
    simp [q, portEnd]
  | inr i =>
    let q := (Diagonal.port y (2 ^ h * u)) ((Diagonal.port y (2 ^ h * u)).symm ((ordinal h u) (s, t), i))
    change (((G.dst.symm (.inl q.2)).1, side), ((ordinal h u).symm q.1).1) = _
    simp [q, portEnd]

theorem start_far (i : Outer x y) (s : Cell h) (t : Fin u) :
    (start G h u).units.place (portEnd (start G h u).diagram (bit h u x y ((s, t), i))) =
      ((portEnd G i, false), s) :=
  start_locate G false i s t

theorem start_park (i : Outer x y) (s : Cell h) (t : Fin u) :
    (start G h u).park (bit h u x y ((s, t), i)) = ((portEnd G i, true), s) :=
  start_locate G true i s t

variable (Q : HostNet F (fringe (copies x (2 ^ h * u)) (copies y (2 ^ h * u))) a z)

structure Holders (K : ℕ) where
  block : Cell h →ₗ[ZMod 2] Cell a
  onto : Function.Surjective block
  host : Outer x y → Cell h → Q.V
  core : Outer x y → Cell h → Q.V
  code : Q.V ↪ (G.V × Bool) × Fin (K * 2 ^ (h - a))
  park : ∀ i s t, Q.park (bit h u x y ((s, t), i)) = (host i s, block s)
  tip : ∀ i s t, Q.units.place (portEnd Q.diagram (bit h u x y ((s, t), i))) = (core i s, block s)
  original : ∀ i s, (code (host i s)).1 = (portEnd G i, true)

theorem holders (hu : 0 < u) (same : (start G h u).Preserves Q)
    (size : Q.seats ≤ K * (start G h u).seats) : Nonempty (Holders G Q K) := by
  obtain ⟨code, hcode⟩ := same.code size
  obtain ⟨o, ho, ht, ⟨b, hb, he⟩, _⟩ := same
  let core i s := (o ((portEnd G i, false), s)).1
  let host i s := (o ((portEnd G i, true), s)).1
  have park i s t : Q.park (bit h u x y ((s, t), i)) = (host i s, b s) := by
    rw [ho, Function.comp_apply, start_park]
    exact Prod.ext rfl (he _)
  have tip i s t : Q.units.place (portEnd Q.diagram (bit h u x y ((s, t), i))) = (core i s, b s) := by
    rw [ht, show (start G h u).units.place _ = _ from start_locate G false i s t]
    exact Prod.ext rfl (he _)
  refine ⟨⟨b, hb, host, core, code, park, tip, fun i s => ?_⟩⟩
  have eq := hcode (bit h u x y ((s, ⟨0, hu⟩), i))
  rw [park, start_park] at eq
  exact eq

omit [Field F] in
private theorem original_names (w : G.V) :
    (univ.filter fun i : Outer x y => portEnd G i = w).card ≤ G.arity w := by
  have ha := site_arity G id w
  rw [port_load] at ha
  simp only [Function.id_comp, push, sum_boole, id_eq, sum_ite_eq', mem_univ, ite_true] at ha
  exact_mod_cast le_trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) _)) ha.ge

omit [Field F] in
theorem Holders.names (p : Holders G Q K) (ht : G.Trivalent) (v : Q.V) :
    (univ.filter fun i : Outer x y => ∃ s, p.host i s = v).card ≤ 3 := by
  let w := (p.code v).1.1
  have sub : (univ.filter fun i : Outer x y => ∃ s, p.host i s = v) ⊆
      univ.filter (fun i => portEnd G i = w) := by
    intro i hi
    obtain ⟨s, h⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst ((p.original i s).symm.trans
      (congrArg (fun v => (p.code v).1) h))⟩
  refine (card_le_card sub).trans (le_trans ?_ (ht w))
  exact original_names G w

variable {G Q} {k : ℕ} (p : Holders G Q K)

private theorem Holders.pair (i : Outer x y) (s : Cell h) (t : Fin u) :
    let e := bit h u x y ((s, t), i)
    (start G h u).tip e = (portEnd G i, false) ∧ Q.tip e = p.core i s :=
  ⟨congrArg Prod.fst (start_locate G false i s t), congrArg Prod.fst (p.tip i s t)⟩

theorem Holders.reach (hu : 0 < u) (tk : (start G h u).Tracks Q k) (i : Outer x y) :
    (univ.image (p.core i)).card ≤ k * 2 ^ (h - a) := by
  refine (card_le_card ?_).trans (tk.2 (portEnd G i, false))
  intro v hv
  obtain ⟨s, _, rfl⟩ := mem_image.mp hv
  exact (HostNet.mem_reach _ _).mpr ⟨_, p.pair i s ⟨0, hu⟩⟩

theorem Holders.origins (hg : G.Trivalent) (hu : 0 < u) (tk : (start G h u).Tracks Q k)
    (v : Q.V) :
    (univ.filter fun i : Outer x y => ∃ s, p.core i s = v).card ≤ 3 * k := by
  let names (w : (start G h u).V) := univ.filter fun i : Outer x y => portEnd G i = w.1
  have bound w : (names w).card ≤ 3 := (original_names G w.1).trans (hg _)
  have sub : (univ.filter fun i : Outer x y => ∃ s, p.core i s = v) ⊆
      (Q.reach (start G h u) v).biUnion names := by
    intro i hi
    obtain ⟨s, hs⟩ := (mem_filter.mp hi).2
    have he := p.pair i s ⟨0, hu⟩
    have hit : (portEnd G i, false) ∈ Q.reach (start G h u) v :=
      (HostNet.mem_reach _ _).mpr ⟨_, he.2.trans hs, he.1⟩
    exact mem_biUnion.mpr ⟨_, hit, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum (fun q _ => bound q)).trans ?_))
  rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (tk.1 v)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {h k : ℕ}

def retired (S : Finset (B k)) (d : ℕ) (L R : B h → B k)
    (x : B h → Bool) : B h → Bool :=
  if d % 2 = 0 then fun _ => false else matching S d L R x

def rest (x y : B h → Bool) (i : B h) := x i && !y i

def enlarge (S : Finset (B k)) : Finset (B (k + 1)) :=
  (S ×ˢ Finset.univ).image (Function.uncurry double)

def nextEnd (L : B h → B k) (b : B h → Bool) (i : B h) :=
  double (L i) (b i)

def combine (d : ℕ) (z b : Bool) (j : B h) : B h :=
  ⟨(if z then d - 1 else 2 * j.val + b.toNat) % 2 ^ h, Nat.mod_lt _ (Nat.two_pow_pos h)⟩

def recurse {k : ℕ} (fuel : ℕ) (S : Finset (B k)) (d : ℕ) (L R : B h → B k)
    (x : B h → Bool) : B h → B h :=
  match fuel with
  | 0 => fun _ => 0
  | n + 1 =>
    let y := retired S d L R x
    let a := rest x y
    let b := split L R a
    let c := recurse n (enlarge S) (d / 2) (nextEnd L b) (nextEnd R b) a
    fun i => combine d (y i) (b i) (c i)

def colours (S : Finset (B k)) (d : ℕ) (L R : B h → B k)
    (x : B h → Bool) : B h → B h :=
  recurse (h + 1) S d L R x

variable {S : Finset (B k)} {d : ℕ} {L R : B h → B k}
variable {x y : B h → Bool} {i j : B h}

private theorem degree_pos (hi : x i = true) : 0 < degree L x (L i) :=
  Finset.card_pos.mpr ⟨i, by simp [hi]⟩

private theorem Regular.degree_pos (he : Regular S d L R x) (hi : x i = true) : 0 < d := by
  have hp := Coloring.degree_pos (L := L) hi
  rw [he.1] at hp
  split_ifs at hp <;> omega

private theorem Regular.unique (he : Regular S d L R x) (hd : d ≤ 1)
    (hi : x i = true) (hj : x j = true) (hp : L i = L j ∨ R i = R j) : i = j := by
  have aux (f : B h → B k) (hf : ∀ u, degree f x u = if u ∈ S then d else 0)
      (eq : f i = f j) : i = j := by
    have hn : degree f x (f i) ≤ 1 := by rw [hf]; split <;> omega
    exact Finset.card_le_one.mp hn i (by simp [hi]) j (by simp [hj, eq])
  exact hp.elim (aux L he.1) (aux R he.2)

private theorem outgoing (he : Regular S d L R x) (hs : S.card * d ≤ 2 ^ h) :
    Regular S (d % 2) L R (retired S d L R x) ∧ ∀ i, retired S d L R x i = true → x i = true := by
  by_cases hd : d % 2 = 0
  · simp [retired, hd, Regular, degree]
  · rw [retired, ite_eq_right hd, show d % 2 = 1 by omega]
    exact he.matching (by omega) hs

private theorem remaining (he : Regular S d L R x) (hy : Regular S (d % 2) L R y)
    (hsub : ∀ i, y i = true → x i = true) :
    Regular S (2 * (d / 2)) L R (rest x y) := by
  have aux (f : B h → B k) (j : B k) :
      degree f (rest x y) j + degree f y j = degree f x j := by
    let U := Finset.univ.filter (fun i => x i = true ∧ f i = j)
    let V := Finset.univ.filter (fun i => y i = true ∧ f i = j)
    have h : V ⊆ U := by
      intro i hi
      obtain ⟨hi, he⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub i hi, he⟩
    have hz : Finset.univ.filter (fun i => rest x y i = true ∧ f i = j) = U \ V := by
      ext i
      cases e : y i <;> simp [U, V, rest, e]
    unfold degree
    rw [hz]
    exact Finset.card_sdiff_add_card_eq_card h
  constructor
  · intro j
    have := aux L j
    rw [he.1, hy.1] at this
    split_ifs at * <;> omega
  · intro j
    have := aux R j
    rw [he.2, hy.2] at this
    split_ifs at * <;> omega

private theorem double_eq {i j : B k} {a b : Bool} :
    double i a = double j b ↔ i = j ∧ a = b := by
  rw [Fin.ext_iff]
  cases a <;> cases b <;> simp [double, Fin.ext_iff] <;> omega

private theorem double_surj (i : B (k + 1)) : ∃ j : B k, ∃ b, double j b = i := by
  have hi := i.isLt
  simp only [pow_succ] at hi
  refine ⟨⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1), Fin.ext ?_⟩
  by_cases e : i.val % 2 = 1 <;> simp [double, e] <;> omega

private theorem mem_enlarge (u : B k) (b : Bool) : double u b ∈ enlarge S ↔ u ∈ S := by
  simp only [enlarge, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨i, z⟩, hi, he⟩
    exact (double_eq.mp he).1 ▸ hi
  · exact fun h => ⟨(u, b), h, rfl⟩

private theorem enlarge_cost (hs : S.card * d ≤ 2 ^ h) : (enlarge S).card * (d / 2) ≤ 2 ^ h := by
  have he : (enlarge S).card ≤ S.card * 2 :=
    Finset.card_image_le.trans_eq (by simp)
  calc
    _ ≤ S.card * 2 * (d / 2) := Nat.mul_le_mul_right _ he
    _ ≤ S.card * d := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := hs

private theorem bisect (he : Regular S (2 * d) L R x) :
    Regular (enlarge S) d (nextEnd L (split L R x)) (nextEnd R (split L R x)) x := by
  have even (f : B h → B k) (hf : ∀ j, degree f x j = if j ∈ S then 2 * d else 0) :
      EvenFibers f x := by
    intro j
    change Even (degree f x j)
    rw [hf]
    split
    · exact ⟨d, two_mul d⟩
    · exact ⟨0, rfl⟩
  have eq (u : B (k + 1)) :
      degree (nextEnd L (split L R x)) x u = (if u ∈ enlarge S then d else 0) ∧
      degree (nextEnd R (split L R x)) x u = (if u ∈ enlarge S then d else 0) := by
    obtain ⟨j, b, rfl⟩ := double_surj u
    obtain ⟨hl, hr⟩ := split_balanced (even L he.1) (even R he.2) j b
    change _ = degree L x j at hl
    change _ = degree R x j at hr
    rw [he.1] at hl
    rw [he.2] at hr
    simp only [degree, nextEnd, mem_enlarge, double_eq]
    split_ifs at * <;> omega
  exact ⟨fun u => (eq u).1, fun u => (eq u).2⟩

private def Proper (d : ℕ) (L R : B h → B k) (x : B h → Bool) (c : B h → B h) :=
  ∀ i, x i = true → (c i).val < d ∧
    ∀ j, x j = true → c i = c j → (L i = L j ∨ R i = R j) → i = j

private theorem merge_proper {b : B h → Bool} {c : B h → B h} (hd : d ≤ 2 ^ h)
    (hy : Regular S (d % 2) L R y)
    (hc : Proper (d / 2) (nextEnd L b) (nextEnd R b) (rest x y) c) :
    Proper d L R x (fun i => combine d (y i) (b i) (c i)) := by
  let out i := combine d (y i) (b i) (c i)
  have literal (i : B h) (hi : x i = true) :
      (y i = true ∧ d % 2 = 1 ∧ (out i).val = d - 1) ∨
      (rest x y i = true ∧ (out i).val = 2 * (c i).val + (b i).toNat ∧
        (out i).val < 2 * (d / 2)) := by
    cases ey : y i
    · have hi' : rest x y i = true := by simp [rest, hi, ey]
      have hb : (b i).toNat < 2 := by cases b i <;> decide
      have ht := (hc i hi').1
      have he : (out i).val = 2 * (c i).val + (b i).toNat := by
        simp only [out, combine, ey, Bool.false_eq_true, ite_false]
        exact Nat.mod_eq_of_lt (by omega)
      exact .inr ⟨hi', he, by omega⟩
    · have ht := hy.degree_pos ey
      refine .inl ⟨rfl, by omega, ?_⟩
      simp only [out, combine, ey, ite_true]
      exact Nat.mod_eq_of_lt (by omega)
  intro i hi
  change (out i).val < d ∧ _
  refine ⟨by rcases literal i hi with h | h <;> omega, ?_⟩
  intro j hj he eq
  change out i = out j at he
  have hv := congrArg Fin.val he
  rcases literal i hi with ⟨hi, hdi, ei⟩ | ⟨hi, ei, hdi⟩ <;>
    rcases literal j hj with ⟨hj, hdj, ej⟩ | ⟨hj, ej, hdj⟩
  · exact hy.unique (by omega) hi hj eq
  · omega
  · omega
  · have ee : double (c i) (b i) = double (c j) (b j) :=
      Fin.ext (ei.symm.trans (hv.trans ej))
    obtain ⟨ec, eb⟩ := double_eq.mp ee
    apply (hc i hi).2 j hj ec
    exact eq.imp (fun h => double_eq.mpr ⟨h, eb⟩) (fun h => double_eq.mpr ⟨h, eb⟩)

private theorem proper (fuel : ℕ) (hd : d ≤ 2 ^ h) (hf : d < 2 ^ fuel)
    (hs : S.card * d ≤ 2 ^ h) (he : Regular S d L R x) :
    Proper d L R x (recurse fuel S d L R x) := by
  induction fuel generalizing k d x with
  | zero =>
    intro i hi
    have := he.degree_pos hi
    simp only [pow_zero] at hf
    omega
  | succ fuel ih =>
    obtain ⟨hy, hsub⟩ := outgoing he hs
    have hr := bisect (remaining he hy hsub)
    rw [pow_succ] at hf
    have hp := ih (d := d / 2) (by omega) (by omega) (enlarge_cost hs) hr
    rw [recurse]
    exact merge_proper hd hy hp

theorem edge_coloring {h k : ℕ} (S : Finset (B k)) (d : ℕ) (hd : d ≤ 2 ^ h)
    (hs : S.card * d ≤ 2 ^ h) (L R : B h → B k) (x : B h → Bool) (he : Regular S d L R x) :
    ∀ i, x i = true → (colours S d L R x i).val < d ∧
      ∀ j, x j = true → colours S d L R x i = colours S d L R x j →
        (L i = L j ∨ R i = R j) → i = j :=
  proper (h + 1) hd (by rw [pow_succ]; have := Nat.two_pow_pos h; omega) hs he

end OAI.LinearAlgebra.MatrixExponent.Coloring
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sums
open Spectral Filter

structure Shape where
  i : ℕ
  j : ℕ
  k : ℕ
  hi : 0 < i
  hj : 0 < j
  hk : 0 < k

abbrev Weights (F : Type) (v : Shape) := Fin v.i → Fin v.j → Fin v.k → F
abbrev Three (F : Type) [Field F] := Tensor F (Fin 3)

variable {F : Type} [Field F] {n : ℕ}

def rank (A : Three F) : ℕ := sInf {r : ℕ | A ≤ (r : Three F)}

def asymptotic (A : Three F) : ℝ :=
  limUnder atTop fun t : ℕ => (rank (A ^ t) : ℝ) ^ (t : ℝ)⁻¹

def blocks (v : Fin n → Shape) (w : ∀ t, Weights F (v t)) : Three F :=
  ∑ t, weightedTensor (w t)

def unweighted (F : Type) [Field F] (v : Fin n → Shape) : ∀ t, Weights F (v t) :=
  fun _ _ _ _ => 1

def entropy (p : Fin n → ℝ) := -(∑ i, p i * Real.log (p i))

def mean (v : Fin n → Shape) (p : Fin n → ℝ) (q : Shape → ℕ) :=
  ∑ i, p i * Real.log (q (v i))

def objective (L : ℝ → ℝ → ℝ → ℝ) (v : Fin n → Shape) (p : Fin n → ℝ) :=
  entropy p + L (mean v p Shape.i) (mean v p Shape.j) (mean v p Shape.k)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sums
end
end
