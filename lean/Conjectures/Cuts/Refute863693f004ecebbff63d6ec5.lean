import Mathlib
import Conjectures.TriangleLogSaving.Oh01
import Conjectures.TriangleLogSaving.Oi03

/-!
# The obstruction to one-erasure recovery in OE04

The generic rank bound below is used on the normalized short sides of
the measurements. A forced second separator has to be one of the repairs
classified by OI03, each of which costs a rank that cannot be spared.

Dependencies from the Single-Point Zero Analysis desk:
* OH01 supplies the retained-row alignment and the column parity checks.
* OI03 supplies the table decoder and the span certificate for every repair.
-/


namespace EchoRank

open Finset
open scoped Classical

noncomputable section

def lin (D U : Finset ℕ) (w : ℕ → ℝ) := ∑ i ∈ D, if i ∈ U then -w i else w i

def good (D : Finset ℕ) (w : ℕ → ℝ) :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

private def extend (D : Finset ℕ) (x : D → ℝ) (i : ℕ) : ℝ :=
  if hi : i ∈ D then x ⟨i, hi⟩ else 0

/-- Restrict the measurement operator to the coordinates in D. -/
private def rows (D : Finset ℕ) (F : Finset (Finset ℕ)) : (D → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun x U := lin D U (extend D x)
  map_add' x y := by
    funext U
    change lin D U (extend D (x+y)) = lin D U (extend D x) + lin D U (extend D y)
    unfold lin
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    by_cases hu : i ∈ U.val <;> simp [extend, hi, hu, add_comm]
  map_smul' c x := by
    funext U
    change lin D U (extend D (c • x)) = c * lin D U (extend D x)
    unfold lin
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    by_cases hu : i ∈ U.val <;> simp [extend, hi, hu]

private lemma lin_shift (D U : Finset ℕ) (m d : ℕ → ℝ) (t : ℝ) :
    lin D U (fun i => m i + t * d i) = lin D U m + t * lin D U d := by
  unfold lin
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  by_cases hu : i ∈ U <;> simp [hu, add_comm]

private lemma good_of_pos {D : Finset ℕ} (hd : 3 ≤ D.card) {w : ℕ → ℝ}
    (hw : ∀ i ∈ D, 0 < w i) : good D w := by
  refine ⟨fun i hi => (hw i hi).le, ?_⟩
  rwa [filter_eq_self.mpr hw]

/-- A single strictly positive step works in both directions on the finite domain. -/
private lemma step {D : Finset ℕ} {m : ℕ → ℝ}
    (hd : 3 ≤ D.card) (hp : ∀ i ∈ D, 0 < m i) (d : ℕ → ℝ) :
    ∃ t : ℝ, 0 < t ∧ good D (fun i => m i + t * d i) ∧
      good D (fun i => m i + -t * d i) := by
  let r (i : ℕ) := m i / (|d i| + 1)
  obtain ⟨j, hj, hmin⟩ := D.exists_min_image r (card_pos.mp (by omega))
  have ht : 0 < r j := div_pos (hp j hj) (by positivity)
  have hsmall (i : ℕ) (hi : i ∈ D) : r j * |d i| < m i := by
    have hle := (le_div_iff₀ (by positivity : 0 < |d i| + 1)).mp (hmin i hi)
    linarith
  refine ⟨r j, ht, good_of_pos hd ?_, good_of_pos hd ?_⟩
  · intro i hi
    have hle := mul_le_mul_of_nonneg_left (neg_abs_le (d i)) ht.le
    linarith [hsmall i hi]
  · intro i hi
    have hle := mul_le_mul_of_nonneg_left (le_abs_self (d i)) ht.le
    linarith [hsmall i hi]

/-- If signed recovery is unique near a strictly positive vector, the ordinary
measurements alone must have full column rank. -/
theorem bound {D : Finset ℕ} {F : Finset (Finset ℕ)} {m : ℕ → ℝ}
    (hd : 3 ≤ D.card) (hp : ∀ i ∈ D, 0 < m i)
    (h : ∀ w v, good D w → good D v → (∀ U ∈ F, lin D U w = lin D U v) →
      (∀ U : Finset ℕ, lin D U m = 0 → lin D U w = -lin D U v) →
      ∀ i ∈ D, w i = v i) : D.card ≤ F.card := by
  suffices hinj : Function.Injective (rows D F) by
    simpa only [Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective hinj
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  let d := extend D x
  obtain ⟨t, ht, hw, hv⟩ := step hd hp d
  have heq : ∀ i ∈ D, m i + t * d i = m i + -t * d i := by
    refine h _ _ hw hv ?_ ?_
    · intro U hU
      have hz : lin D U d = 0 := congrFun hx ⟨U, hU⟩
      rw [lin_shift, lin_shift, hz, mul_zero, mul_zero]
    · intro U hz
      rw [lin_shift, lin_shift, hz]
      ring
  funext i
  have hz : t * d i = 0 := by linarith only [heq i i.property]
  have hd0 := (mul_eq_zero.mp hz).resolve_left ht.ne'
  simpa [d, extend] using hd0

end

end EchoRank

namespace EchoRank

open Finset
open scoped Classical

/-- Recovery must work after any one measurement is lost. -/
def Safe (D : Finset ℕ) (H : Finset (Finset ℕ)) (a : Finset ℕ → Finset ℕ) :=
  ∀ E ∈ H, ∀ w v, good D w → good D v →
    (∀ i ∈ H.erase E, (lin D (a i) w)^2 = (lin D (a i) v)^2) → ∀ x ∈ D, w x = v x

/-- All measurements in T vanish at the same strictly positive mass vector. -/
def Mass (D : Finset ℕ) (T : Finset (Finset ℕ)) :=
  ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ ∀ U ∈ T, lin D U m = 0

variable {D : Finset ℕ} {H T : Finset (Finset ℕ)} {a : Finset ℕ → Finset ℕ}

private theorem lin_sub (D U : Finset ℕ) (w v : ℕ → ℝ) :
    lin D U (w-v) = lin D U w - lin D U v := by
  unfold lin
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  by_cases hu : i ∈ U <;> simp [hu]
  ring

/-- Rows outside T may be recovered by linear dependence. On T the two
perturbations already have opposite signs, hence the same square. -/
private theorem reduced_bound (hd : D.card = 171) (hs : Safe D H a) (hm : Mass D T)
    {E : Finset ℕ} (he : E ∈ H) {F : Finset (Finset ℕ)}
    (recover : ∀ w, (∀ V ∈ F, lin D V w = 0) →
      ∀ U ∈ (H.erase E).image a \ T, lin D U w = 0) : 171 ≤ F.card := by
  obtain ⟨m, hp, hz⟩ := hm
  rw [← hd]
  refine bound (by omega) hp ?_
  intro w v hw hv agree opp
  apply hs E he w v hw hv
  intro i hi
  by_cases ht : a i ∈ T
  · rw [opp (a i) (hz _ ht), neg_sq]
  have hsub : ∀ V ∈ F, lin D V (w-v) = 0 := by
    intro V hV
    rw [lin_sub, agree V hV, sub_self]
  have hrow := recover (w-v) hsub (a i) (mem_sdiff.mpr ⟨mem_image_of_mem a hi, ht⟩)
  rw [lin_sub, sub_eq_zero] at hrow
  rw [hrow]

/-- Even before deletion, at least 171 distinct masks lie outside T. -/
private theorem outside (hd : D.card = 171) (hh : H.card = 175)
    (hs : Safe D H a) (hm : Mass D T) : 171 ≤ (H.image a \ T).card := by
  obtain ⟨E, he⟩ := card_pos.mp (by omega : 0 < H.card)
  refine reduced_bound hd hs hm he ?_
  intro w hw U hU
  obtain ⟨hmem, hn⟩ := mem_sdiff.mp hU
  exact hw U (mem_sdiff.mpr ⟨image_subset_image (erase_subset E H) hmem, hn⟩)

private theorem survives {E U : Finset ℕ} (hu : U ∈ H.image a) (hne : U ≠ a E) :
    U ∈ (H.erase E).image a := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨i, mem_erase.mpr ⟨fun e => hne (congrArg a e), hi⟩, rfl⟩

private theorem after_delete (ht : T ⊆ H.image a) {E : Finset ℕ} (hne : a E ∉ T) :
    T ⊆ (H.erase E).image a := by
  intro U hu
  exact survives (ht hu) (fun e => hne (e ▸ hu))

theorem noFour (hd : D.card = 171) (hh : H.card = 175)
    (hs : Safe D H a) (ht : T ⊆ H.image a) (hm : Mass D T)
    (hn : T.card = 4) : False := by
  obtain ⟨U, hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 171) (outside hd hh hs hm))
  obtain ⟨hu, hnU⟩ := mem_sdiff.mp hu
  obtain ⟨E, he, rfl⟩ := mem_image.mp hu
  have h := reduced_bound hd hs hm he (F := (H.erase E).image a \ T) (fun _ hw => hw)
  rw [card_sdiff_of_subset (after_delete ht hnU)] at h
  have hc : ((H.erase E).image a).card ≤ (H.erase E).card := card_image_le
  rw [card_erase_of_mem he] at hc
  omega

theorem inject (hd : D.card = 171) (hh : H.card = 175)
    (hs : Safe D H a) (ht : T ⊆ H.image a) (hm : Mass D T)
    (hn : T.card = 3) (hb : 8 ≤ (H.image a).card) : Set.InjOn a ↑H := by
  intro i hi j hj hij
  have hnsub : ¬ H.image a ⊆ insert (a i) T := by
    intro h
    have := (card_le_card h).trans (card_insert_le (a i) T)
    omega
  obtain ⟨U, hu, hU⟩ := not_subset.mp hnsub
  obtain ⟨E, he, rfl⟩ := mem_image.mp hu
  have hei : a E ≠ a i := fun e => hU (mem_insert.mpr (Or.inl e))
  have het : a E ∉ T := fun h => hU (mem_insert_of_mem h)
  have h := reduced_bound hd hs hm he (F := (H.erase E).image a \ T) (fun _ hw => hw)
  rw [card_sdiff_of_subset (after_delete ht het)] at h
  have hc : (H.erase E).card = 174 := by rw [card_erase_of_mem he, hh]
  have hinj : Set.InjOn a ↑(H.erase E) :=
    card_image_iff.mp (le_antisymm card_image_le (by omega))
  apply hinj _ _ hij
  · exact mem_erase.mpr ⟨fun e => hei (congrArg a e.symm), hi⟩
  · exact mem_erase.mpr ⟨fun e => hei ((congrArg a e.symm).trans hij.symm), hj⟩

theorem noSpan (hd : D.card = 171) (hh : H.card = 175)
    (hs : Safe D H a) (ht : T ⊆ H.image a) (hm : Mass D T)
    (hn : T.card = 3) {U : Finset ℕ} (hu : U ∈ H.image a) (hu' : U ∉ T)
    {B : Finset (Finset ℕ)} (hb : B ⊆ H.image a) (huB : U ∉ B) (hc : B.card ≤ 169)
    (span : ∀ w, (∀ V ∈ B \ T, lin D V w = 0) → lin D U w = 0) : False := by
  have hnsub : ¬ H.image a \ T ⊆ insert U B := by
    intro h
    have := (outside hd hh hs hm).trans ((card_le_card h).trans (card_insert_le U B))
    omega
  obtain ⟨V, hV, hnot⟩ := not_subset.mp hnsub
  obtain ⟨hV, hnt⟩ := mem_sdiff.mp hV
  obtain ⟨E, he, rfl⟩ := mem_image.mp hV
  have heu : a E ≠ U := fun e => hnot (mem_insert.mpr (Or.inl e))
  have heb : a E ∉ B := fun h => hnot (mem_insert_of_mem h)
  have hus : U ∈ (H.erase E).image a \ T := mem_sdiff.mpr ⟨survives hu heu.symm, hu'⟩
  have h := reduced_bound hd hs hm he (F := ((H.erase E).image a \ T).erase U) (by
    intro w hw W hW
    by_cases h : W = U
    · rw [h]
      apply span w
      intro Z hZ
      obtain ⟨hz, hzt⟩ := mem_sdiff.mp hZ
      have hsurv := survives (hb hz) (show Z ≠ a E from fun e => heb (e ▸ hz))
      exact hw Z (mem_erase.mpr ⟨fun e => huB (e ▸ hz), mem_sdiff.mpr ⟨hsurv, hzt⟩⟩)
    · exact hw W (mem_erase.mpr ⟨h, hW⟩))
  rw [card_erase_of_mem hus, card_sdiff_of_subset (after_delete ht hnt)] at h
  have hle : ((H.erase E).image a).card ≤ (H.erase E).card := card_image_le
  rw [card_erase_of_mem he] at hle
  omega

end EchoRank

namespace EchoRank

open Finset
open scoped Classical

/-- The mask puts x on one side of the cut, and y and z on the other. -/
def splitAt (U : Finset ℕ) (x y z : ℕ) := (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)

private def triple (x y z : ℕ) (p q : ℝ) (i : ℕ) : ℝ :=
  if i = x then p else if i = y then q else if i = z then 1 else 0

section

variable {D : Finset ℕ} {x y z : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
  (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)

include hx hy hz hxy hxz hyz

private theorem good_triple {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    good D (triple x y z p q) := by
  constructor
  · intro i _
    unfold triple
    split_ifs <;> linarith
  have hsub : ({x, y, z} : Finset ℕ) ⊆ D.filter (fun i => 0 < triple x y z p q i) := by
    rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    refine ⟨mem_filter.mpr ⟨hx, ?_⟩, mem_filter.mpr ⟨hy, ?_⟩, mem_filter.mpr ⟨hz, ?_⟩⟩
    · simpa [triple] using hp
    · simpa [triple, hxy.symm] using hq
    · simp [triple, hxz.symm, hyz.symm]
  simpa [hxy, hxz, hyz] using card_le_card hsub

private theorem lin_triple (U : Finset ℕ) (p q : ℝ) :
    lin D U (triple x y z p q) =
      (if x ∈ U then -p else p) + (if y ∈ U then -q else q) + (if z ∈ U then -1 else 1) := by
  unfold lin
  have hsub : ({x, y, z} : Finset ℕ) ⊆ D := by simp [insert_subset_iff, hx, hy, hz]
  rw [← sum_subset hsub (by
    intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [triple, hi.1, hi.2.1, hi.2.2])]
  simp [triple, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, add_assoc]

end

/-- After any prescribed mask is deleted, the masses (1,3,1) and (2,2,1)
on x, y, z must still be distinguishable. Only a cut separating x from
both of the other coordinates can do this. -/
theorem two {D : Finset ℕ} {H : Finset (Finset ℕ)} {a : Finset ℕ → Finset ℕ}
    (hs : Safe D H a) (hi : Set.InjOn a ↑H) {x y z : ℕ}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {V : Finset ℕ} (hv : V ∈ H.image a) :
    ∃ U ∈ H.image a, U ≠ V ∧ splitAt U x y z := by
  obtain ⟨E, he, rfl⟩ := mem_image.mp hv
  by_contra! h
  have heq := hs E he (triple x y z 1 3) (triple x y z 2 2)
    (good_triple hx hy hz hxy hxz hyz (by norm_num) (by norm_num))
    (good_triple hx hy hz hxy hxz hyz (by norm_num) (by norm_num)) (by
      intro i hi'
      obtain ⟨hne, hmem⟩ := mem_erase.mp hi'
      have hn := h (a i) (mem_image_of_mem a hmem) (fun e => hne (hi hmem he e))
      rw [lin_triple hx hy hz hxy hxz hyz, lin_triple hx hy hz hxy hxz hyz]
      by_cases h₁ : x ∈ a i <;> by_cases h₂ : y ∈ a i <;> by_cases h₃ : z ∈ a i <;>
        norm_num [splitAt, h₁, h₂, h₃] at hn <;> norm_num [h₁, h₂, h₃]) x hx
  norm_num [triple] at heq

theorem nonempty {D : Finset ℕ} {H T : Finset (Finset ℕ)} {a : Finset ℕ → Finset ℕ}
    (hd : D.card = 171) (hh : H.card = 175) (hs : Safe D H a)
    (ht : T ⊆ H.image a) (hm : Mass D T) (hn : T.card = 3)
    {B : Finset (Finset ℕ)} (hb : B ⊆ H.image a) (hc : B.card ≤ 169)
    (t : ∀ w, (∀ V ∈ B \ T, lin D V w = 0) → lin D ∅ w = 0)
    (hT : ∅ ∉ T) (hB : ∅ ∉ B) : ∅ ∉ H.image a :=
  fun he => noSpan hd hh hs ht hm hn he hT hb hB hc t

end EchoRank

namespace EchoRank

open Finset JR11Code OHOne

def series : Finset (Finset ℕ) := OHOne.keep.image OHOne.row

def trio : Finset (Finset ℕ) := ({27,124,137} : Finset ℕ).image OHOne.row

private theorem as_cells {i : ℕ} (hi : i ∈ OHOne.I) :
    row i = Orchard.cells (Orchard.rowCode i) :=
  Orchard.actual i hi

/- A column pair at distance 66 or 132 cannot occur together in a row
numbered 26 or above. Thus reduction modulo 66 is injective on that row.
The only numerical checks here are two bitwise intersections per row. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem offsets : ∀ i ∈ OHOne.I, 26 ≤ i →
    let u := Orchard.rowCode i
    u &&& (u >>> 66) = 0 ∧ u &&& (u >>> 132) = 0 := by decide +kernel

private theorem separated {u n x y : ℕ} (h : u &&& (u >>> n) = 0)
    (hx : u.testBit x = true) (hy : u.testBit y = true) (he : y = n + x) : False := by
  have hz := congrArg (fun z : ℕ => z.testBit x) h
  simp [Nat.testBit_and, Nat.testBit_shiftRight, hx, ← he, hy] at hz

private theorem small_row (i : ℕ) (hi : i ∈ OHOne.keep) : (row i).card ≤ 85 := by
  have hI : i ∈ OHOne.I := (mem_sdiff.mp hi).1
  by_cases he : i < 26
  · exact Orchard.parent_bound Orchard.actual i (mem_range.mpr he)
  obtain ⟨s, t⟩ := offsets i hI (by omega)
  rw [as_cells hI]
  let S := Orchard.cells (Orchard.rowCode i)
  have lt : ∀ x ∈ S, ∀ y ∈ S, x < y → x % 66 ≠ y % 66 := by
    intro x hx y hy hxy hmod
    obtain ⟨hxd, hxb⟩ := Orchard.mem_cells.mp hx
    obtain ⟨hyd, hyb⟩ := Orchard.mem_cells.mp hy
    have : x < 171 := mem_range.mp hxd
    have : y < 171 := mem_range.mp hyd
    have hsep : y = 66+x ∨ y = 132+x := by omega
    exact hsep.elim (separated s hxb hyb) (separated t hxb hyb)
  change S.card ≤ 85
  suffices h : S.card ≤ (range 66).card by rw [card_range] at h; omega
  refine card_le_card_of_injOn (fun x => x % 66) (fun x _ => mem_range.mpr ?_) ?_
  · exact Nat.mod_lt _ (by decide)
  · intro x hx y hy e
    exact le_antisymm (le_of_not_gt fun h => lt y hy x hx h e.symm)
      (le_of_not_gt fun h => lt x hx y hy h e)

private def mark (i : ℕ) := ([10,0,1,2,105,28,74,67] : List ℕ).getD i 0

private theorem marked : ∀ i ∈ range 8, mark i ∈ D ∧
    ∀ j ∈ range 8, (incident (mark i)).testBit j = true ↔ j = i := by decide +kernel

private theorem series_lower : 8 ≤ series.card := by
  have hinj : Set.InjOn row ↑(range 8) := by
    intro i hi j hj h
    obtain ⟨hd, pattern⟩ := marked i hi
    have hmem := (incident_iff hd i).mp ((pattern i hi).mpr rfl)
    rw [h] at hmem
    exact ((pattern j hj).mp ((incident_iff hd j).mpr hmem)).symm
  have hle := card_le_card (image_subset_image (f := row) (by decide : range 8 ⊆ OHOne.keep))
  rw [card_image_iff.mpr hinj, card_range] at hle
  exact hle

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem trio_rows :
    row 27 = {103,167} ∧ row 124 = {6,14,103,110,126} ∧
      row 137 = {59,61,72,89,103,114} := by
  rw [as_cells (i := 27) (by decide), as_cells (i := 124) (by decide),
    as_cells (i := 137) (by decide)]
  decide +kernel

private theorem trio_sets :
    trio = {{103,167},{6,14,103,110,126},{59,61,72,89,103,114}} := by
  rw [trio, image_insert, image_insert, image_singleton,
    trio_rows.1, trio_rows.2.1, trio_rows.2.2]

/- On kept rows, exactly one index can separate coordinate 164 from 99 and 121. -/
set_option maxRecDepth 8192 in
private theorem separating_index : ∀ i ∈ OHOne.keep,
    ((incident 164).testBit i = true ↔ ¬ (incident 99).testBit i = true) →
    ((incident 164).testBit i = true ↔ ¬ (incident 121).testBit i = true) →
    i = 13 := by decide +kernel

private theorem only_separator (U : Finset ℕ) (hu : U ∈ series)
    (hs : splitAt U 164 99 121) : U = row 13 := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  unfold splitAt at hs
  rw [← incident_iff (x := 164) (by decide), ← incident_iff (x := 99) (by decide),
    ← incident_iff (x := 121) (by decide)] at hs
  exact congrArg row (separating_index i hi hs.1 hs.2)

set_option maxRecDepth 8192 in
private theorem distinguishes : ∀ i ∈ OHOne.keep \ {27,124,137},
    (incident 103).testBit i = true → (incident 0).testBit i = true ∨
      (incident 5).testBit i = true ∨ (incident 32).testBit i = true := by decide +kernel

private theorem outside_trio (i : ℕ) (hi : i ∈ OHOne.keep \ {27,124,137}) :
    row i ∈ series \ trio := by
  refine mem_sdiff.mpr ⟨mem_image_of_mem row (mem_sdiff.mp hi).1, ?_⟩
  intro ht
  have key : ∀ U ∈ trio, 103 ∈ U ∧ 0 ∉ U ∧ 5 ∉ U ∧ 32 ∉ U := by
    rw [trio_sets]
    decide
  have h := distinguishes i hi
  rw [incident_iff (x := 103) (by decide), incident_iff (x := 0) (by decide),
    incident_iff (x := 5) (by decide), incident_iff (x := 32) (by decide)] at h
  obtain ⟨hx, ha, hb, hc⟩ := key _ ht
  exact (h hx).elim ha (fun e => e.elim hb hc)

theorem facts : 8 ≤ series.card ∧ series.card ≤ 169 ∧ trio ⊆ series ∧ trio.card = 3 ∧
    row 13 ∈ series ∧ (∀ U ∈ series, splitAt U 164 99 121 → U = row 13) ∧
    (∀ i ∈ OHOne.keep, (row i).card ≤ 85) ∧
    (∀ i ∈ OHOne.keep \ {27,124,137}, row i ∈ series \ trio) := by
  have hs : series.card ≤ 169 :=
    (card_image_le (f := row) (s := OHOne.keep)).trans (by decide +kernel)
  have ht : trio ⊆ series := image_subset_image (f := row)
    (by decide +kernel : ({27,124,137} : Finset ℕ) ⊆ OHOne.keep)
  have hc : trio.card = 3 := by rw [trio_sets]; decide
  have hi : row 13 ∈ series := mem_image_of_mem row (by decide : 13 ∈ OHOne.keep)
  exact ⟨series_lower, hs, ht, hc, hi, only_separator, small_row, outside_trio⟩

private def weights (i : ℕ) : ℝ :=
  1 + (if i = 103 then 164 else 0) + (if i = 167 then 4 else 0) + (if i = 6 then 1 else 0)

private theorem total : (∑ i ∈ D, weights i) = 340 := by
  norm_num [weights, sum_add_distrib, JR11Code.D]

private theorem half (U : Finset ℕ) (hu : U ∈ trio) : (∑ i ∈ U, weights i) = 170 := by
  rw [trio_sets] at hu
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;> norm_num [weights]

theorem trio_mass : Mass D trio := by
  refine ⟨weights, ?_, ?_⟩
  · intro i _
    unfold weights
    split_ifs <;> norm_num
  intro U hu
  have sub : U ⊆ D := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact filter_subset _ _
  have hf : D.filter (fun i => i ∈ U) = U := by
    ext i
    simp only [mem_filter, and_iff_right_of_imp (show i ∈ U → i ∈ D from @sub i)]
  calc
    lin D U weights = ∑ i ∈ D, (weights i - 2 * (if i ∈ U then weights i else 0)) := by
      refine sum_congr rfl ?_
      intro i _
      by_cases hi : i ∈ U <;> simp [hi]
      ring
    _ = 0 := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter, hf, total, half U hu]
      norm_num

end EchoRank

namespace EchoRank

open Finset JR11Code OHOne PhaseRows
open scoped Classical

noncomputable section

/-- Choose the smaller side of each pulled-back cut. -/
def pull (f : ℕ → ℕ) (V : Finset ℕ) := D.filter fun x => f x ∈ cut V

def short (f : ℕ → ℕ) (V : Finset ℕ) : Finset ℕ :=
  if (pull f V).card ≤ 85 then pull f V else D \ pull f V

lemma fullImage {f : ℕ → ℕ} (hf : Bij f) : D.image f = rowset := by
  apply coe_injective
  rw [coe_image]
  exact hf.image_eq

lemma pull_sub (f : ℕ → ℕ) (V : Finset ℕ) : pull f V ⊆ D :=
  filter_subset _ _

lemma small (f : ℕ → ℕ) (V : Finset ℕ) :
    short f V ⊆ D ∧ (short f V).card ≤ 85 := by
  unfold short
  split
  · exact ⟨pull_sub ..,by assumption⟩
  refine ⟨sdiff_subset,?_⟩
  rw [card_sdiff_of_subset (pull_sub ..)]
  have he : D.card = 171 := card_range _
  omega

lemma short_image {f : ℕ → ℕ} (hf : Bij f) (V : Finset ℕ) :
    (short f V).image f = cut V ∨ (short f V).image f = rowset \ cut V := by
  have p : (pull f V).image f = cut V := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := hf.surjOn (show y ∈ rowset from (mem_filter.mp hy).1)
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx,hy⟩, rfl⟩
  unfold short
  split
  · exact .inl p
  right
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hf.mapsTo hx, fun he => hn (mem_filter.mpr ⟨hx,he⟩)⟩
  · intro hy
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,rfl⟩ := hf.surjOn ht
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun he => hn (mem_filter.mp he).2⟩,rfl⟩

lemma short_eq {f : ℕ → ℕ} (hf : Bij f) {V R : Finset ℕ}
    (hr : R ⊆ D) (hc : R.card ≤ 85)
    (h : cut V = R.image f ∨ cut V = rowset \ R.image f) :
    short f V = R := by
  have he (x : ℕ) (hx : x ∈ D) : f x ∈ R.image f ↔ x ∈ R := by
    constructor
    · intro h
      obtain ⟨y,hy,eq⟩ := mem_image.mp h
      exact hf.injOn (hr hy) hx eq ▸ hy
    exact mem_image_of_mem _
  unfold short
  rcases h with h|h
  · have t : pull f V = R := by
      ext x
      simp only [pull,mem_filter,h]
      exact ⟨fun a => (he x a.1).mp a.2,fun a => ⟨hr a,(he x (hr a)).mpr a⟩⟩
    simp [t,hc]
  have t : pull f V = D \ R := by
    ext x
    simp only [pull,mem_filter,h,mem_sdiff]
    exact ⟨fun a => ⟨a.1,mt (he x a.1).mpr a.2.2⟩,
      fun a => ⟨a.1,hf.mapsTo a.1,mt (he x a.1).mp a.2⟩⟩
  have z : ¬(D \ R).card ≤ 85 := by
    rw [card_sdiff_of_subset hr]
    have : D.card = 171 := card_range _
    omega
  simp only [t, z, ↓reduceIte, Finset.sdiff_sdiff_eq_self hr]

private def push (f : ℕ → ℕ) (w : ℕ → ℝ) : ℕ → ℝ :=
  w ∘ Function.invFunOn f (D : Set ℕ)

private lemma push_on {f : ℕ → ℕ} (hf : Bij f) (w : ℕ → ℝ) {x} (hx : x ∈ D) :
    push f w (f x) = w x := congrArg w (hf.injOn.leftInvOn_invFunOn hx)

private lemma push_good {f : ℕ → ℕ} (hf : Bij f) {w} (hw : EchoRank.good D w) :
    EchoRank.good rowset (push f w) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hf.surjOn hy
    rw [push_on hf w hx]
    exact hw.1 x hx
  refine hw.2.trans ?_
  rw [← card_image_of_injOn (hf.injOn.mono (coe_subset.mpr (filter_subset (fun x => 0 < w x) D)))]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,hw⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hf.mapsTo hx,by rwa [push_on hf w hx]⟩

lemma comp_lin {U D₀ : Finset ℕ} (w : ℕ → ℝ) :
    lin D₀ (D₀ \ U) w = -lin D₀ U w := by
  unfold lin
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun x hx => ?_
  by_cases h : x ∈ U <;> simp [hx,h]

lemma transport {f : ℕ → ℕ} (hf : Bij f) (V : Finset ℕ) (w : ℕ → ℝ) :
    (lin rowset (cut V) (push f w)) ^ 2 = (lin D (short f V) w)^2 := by
  have h : lin rowset (cut V) (push f w) = lin D (pull f V) w := by
    unfold lin
    rw [←fullImage hf, sum_image hf.injOn]
    refine sum_congr rfl fun x hx => ?_
    simp [push_on hf w hx,pull,hx]
  rw [h,short]
  split
  · rfl
  rw [comp_lin,neg_sq]

lemma transfer_safe {f : ℕ → ℕ} (hf : Bij f) {H : Finset (Finset ℕ)}
    (hs : Safe rowset H cut) : Safe D H (short f) := by
  intro E he w v hw hv e x hx
  have r := hs E he _ _ (push_good hf hw) (push_good hf hv) (fun U hu => by
    rw [transport hf,transport hf,e U hu]) (f x) (hf.mapsTo hx)
  rwa [push_on hf w hx,push_on hf v hx] at r

def rectXor (P Q : Finset ℕ) := (P \ Q) ∪ (Q \ P)

lemma even_xor {U A B : Finset ℕ} (ha : Even (U ∩ A).card)
    (hb : Even (U ∩ B).card) : Even (U ∩ rectXor A B).card := by
  have eq : U ∩ rectXor A B = ((U ∩ A) \ (U ∩ B)) ∪ ((U ∩ B) \ (U ∩ A)) := by
    unfold rectXor
    ext
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  rw [eq,card_union_of_disjoint (disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp k).1)]
  have e := card_sdiff_add_card_inter (U ∩ A) (U ∩ B)
  have f := card_sdiff_add_card_inter (U ∩ B) (U ∩ A)
  rw [inter_comm (U ∩ B)] at f
  rw [Nat.even_iff] at *
  omega

private lemma checkedSide {t : Finset ℕ} (ht : t ⊆ range 166) {V : Finset ℕ}
    (hv : V ∈ t.powerset) (b : Bool) : Checks (enc (V,b)) := by
  have h : (V,b) ∈ domain t := by
    rw [domain,mem_product]
    exact ⟨hv,mem_univ _⟩
  exact (encValid (m := t) (p := (V,b)) ht h).2

lemma law14 {f : ℕ → ℕ} (hf : Bij f) (ha : Aligned f) {V : Finset ℕ}
    (hv : V ∈ (range 166).powerset) :
    Even (short f V ∩ pattern 14).card := by
  have aux (j : ℕ) (hj : j ∈ range 4) : Even (short f V ∩ pattern (2^j)).card := by
    rw [←ha _ hj,pbCard hf (small f V).1]
    rcases short_image hf V with h|h
    · rw [h]
      have t := checkedSide (t := range 166) (Subset.refl _) (V := V) hv false j hj
      simpa only [enc,Bool.false_eq_true,↓reduceIte] using t
    · rw [h]
      have t := checkedSide (t := range 166) (Subset.refl _) (V := V) hv true j hj
      simpa only [enc,Bool.false_eq_true,↓reduceIte] using t
  have eq : pattern 14 = rectXor (pattern 2) (rectXor (pattern 4) (pattern 8)) := by decide +kernel
  rw [eq]
  exact even_xor (aux 1 (by decide)) (even_xor (aux 2 (by decide)) (aux 3 (by decide)))

set_option maxRecDepth 8192 in
private theorem same_pattern : pattern 14 = Orchard.W := by decide +kernel

/-- Any signed system of 175 labels on 171 points containing the retained
rows, normalized to short sides satisfying the W parity check, fails after
one erasure. In particular this step is independent of the prime encoding. -/
theorem obstruction (mass : Mass D trio) {H : Finset (Finset ℕ)}
    {a : Finset ℕ → Finset ℕ} (hH : H.card = 175)
    (smallA : ∀ i ∈ H, a i ⊆ D ∧ (a i).card ≤ 85)
    (par : ∀ i ∈ H, Even (a i ∩ Orchard.W).card)
    (b : series ⊆ H.image a) (sd : Safe D H a) : False := by
  obtain ⟨lo,hi,tb,tc,r13,uniq,_,subT⟩ := facts
  have t := tb.trans b
  have hd : D.card = 171 := card_range _
  have inj := EchoRank.inject hd hH sd t mass tc (lo.trans (card_le_card b))
  obtain ⟨U,hu,ne,sep⟩ := two sd inj (x := 164) (y := 99) (z := 121)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (b r13)
  have nb : U ∉ series := fun h => ne (uniq _ h sep)
  have nt : U ∉ trio := fun h => nb (tb h)
  have une : U.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at sep
    simp [splitAt] at sep
  obtain ⟨V,hv,hvu⟩ := mem_image.mp hu
  have spec : U ⊆ D ∧ U.card ≤ 85 := by rw [← hvu]; exact smallA V hv
  have he : Even (U ∩ Orchard.W).card := by rw [← hvu]; exact par V hv
  have hp : U ∈ Orchard.pool := by
    unfold Orchard.pool
    refine mem_filter.mpr ⟨mem_powerset.mpr spec.1,une,spec.2,nb,?_⟩
    rintro ⟨F,hF,m,hm,hz⟩
    obtain ⟨sub,hc⟩ := mem_powersetCard.mp hF
    have incl : insert U series ⊆ H.image a := insert_subset hu b
    exact noFour hd hH sd (sub.trans incl) ⟨m,hm,hz⟩ hc
  have fix : U ∈ Orchard.fixes := by
    unfold Orchard.fixes
    exact mem_filter.mpr ⟨hp,he,sep⟩
  have sp : Orchard.spanTest Orchard.keep3 U := Orchard.result.2 U fix
  apply noSpan hd hH sd t mass tc hu nt b nb hi
  intro w hw
  exact sp w fun i hi => hw _ (subT i hi)

theorem barrier (mass : Mass D trio) {f : ℕ → ℕ} (hf : Bij f) (hr : RightRows f)
    {H : Finset (Finset ℕ)} (hV : H ⊆ (range 166).powerset) (hH : H.card = 175)
    (hh : ∀ i ∈ OHOne.keep, ∃ V ∈ H, cut V = (row i).image f ∨ cut V = rowset \ (row i).image f)
    (hs : Safe rowset H cut) : False := by
  have smallr := facts.2.2.2.2.2.2.1
  have b : series ⊆ H.image (short f) := by
    intro A h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨V,hv,he⟩ := hh i hi
    exact mem_image.mpr ⟨V,hv,short_eq hf (filter_subset _ _) (smallr i hi) he⟩
  refine obstruction mass hH (fun V _ => small f V) ?_ b (transfer_safe hf hs)
  intro V hv
  rw [← same_pattern]
  exact law14 hf (OHOne.necessary hf hr) (hV hv)

end
end EchoRank

set_option maxRecDepth 8192 in
open Finset OHOne PhaseRows in
theorem Conjectures.Cuts.Refute863693f004ecebbff63d6ec5 : ¬ (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let bij := fun f : ℕ → ℕ => Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ)
let hit := fun (f : ℕ → ℕ) i V => cut V = (r i).image f ∨ cut V = Q \ ((r i).image f)
let firstCols := Finset.range 166
let miss := fun f => I.filter fun i => ¬ ∃ V ∈ firstCols.powerset, hit f i V
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
∃ f, bij f ∧ miss f = {30,37,47,103,121,173} ∧
  ∃ H : Finset (Finset ℕ), H ⊆ firstCols.powerset ∧ H.card = 175 ∧
    (∀ i ∈ I \ miss f, ∃ V ∈ H, hit f i V) ∧
    ∀ E ∈ H, ∀ w v : ℕ → ℝ, good Q w → good Q v →
      (∀ U ∈ H.erase E, sq Q (cut U) w = sq Q (cut U) v) → ∀ i ∈ Q, w i = v i) := by
  classical
  let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
  let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
  let cut := fun V : Finset ℕ => rowset.filter fun q => Odd (∑ j ∈ V, bit q j)
  let hit := fun (f : ℕ → ℕ) i V =>
    cut V = (OHOne.row i).image f ∨ cut V = rowset \ (OHOne.row i).image f
  let miss := fun f => OHOne.I.filter fun i => ¬ ∃ V ∈ (range 166).powerset, hit f i V
  intro bad
  dsimp only at bad
  revert bad
  have d : (fun x y : ℕ => Classical.propDecidable (x = y)) = instDecidableEqNat := Subsingleton.elim _ _
  have dF : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  rw [d,dF]
  have fc (p : ℕ → Prop) [h : DecidablePred p] (X : Finset ℕ) :
      @Finset.filter ℕ p (fun x => Classical.propDecidable (p x)) X = X.filter p := by
    rw [show (fun x => Classical.propDecidable (p x)) = h from Subsingleton.elim _ _]
  have it {α : Type} (p : Prop) [h : Decidable p] (x y : α) :
      @ite α p (Classical.propDecidable p) x y = if p then x else y := by
    rw [show Classical.propDecidable p = h from Subsingleton.elim _ _]
  simp only [fc,it]
  change ¬ ∃ f, OHOne.Bij f ∧ miss f = OHOne.lost ∧
    ∃ H : Finset (Finset ℕ), H ⊆ (range 166).powerset ∧ H.card = 175 ∧
      (∀ i ∈ OHOne.I \ miss f, ∃ V ∈ H, hit f i V) ∧ EchoRank.Safe rowset H cut
  rintro ⟨f,hf,hm,H,sub,hc,hrep,hs⟩
  have hcut : cut = JR11Code.cut := by
    have he : bit = PhaseRows.bit := by
      funext q j
      simp only [bit,nonres,PhaseRows.bit,ite_not]
    dsimp only [cut]
    rw [he]
    rfl
  rw [hm] at hrep
  dsimp only [hit] at hrep
  rw [hcut] at hrep hs
  have right : OHOne.RightRows f := by
    intro i hi
    have q : i ∈ OHOne.lost ↔ ¬ ∃ V ∈ (range 166).powerset, hit f i V := by
      rw [←hm]
      dsimp only [miss]
      rw [mem_filter]
      exact and_iff_right hi
    simp only [hit,hcut] at q
    change i ∈ OHOne.lost ↔ ¬ OHOne.Realized ((OHOne.row i).image f) at q
    tauto
  exact EchoRank.barrier EchoRank.trio_mass hf right sub hc hrep hs
