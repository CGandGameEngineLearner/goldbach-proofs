import Conjectures.Cuts.Refute88fc595bf73f151211950368.Rows
import Conjectures.TriangleLogSaving.Rg02

/- RG02 supplies two parity checks on the primes, including the constant
column. We identify their coordinates with the prescribed increasing
numbering. The decoder from JG11 also determines the selected mask
once bit 167 is fixed. This gives the converse by a finite count. -/

noncomputable section
namespace KC03Encode

open Finset PhaseRows
open JR11Code (q D)

private def idx (u : ℕ) := (rowset.filter fun x => x < u).card

open scoped Classical in
def enc (U : Finset ℕ) : Prop :=
  let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
  let b := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
  let realCut := fun V : Finset ℕ =>
    (rowset.filter fun q => Odd (∑ j ∈ V, b q j)).image idx
  ∃ V ∈ (range 169).powerset, realCut V = U ∨ realCut V = D \ U

private theorem idx_q {x : ℕ} (hx : x ∈ D) : idx (q x) = x := by
  have sub : range x ⊆ JR11Code.D := by
    intro y hy
    exact mem_range.mpr ((mem_range.mp hy).trans (mem_range.mp hx))
  have h : rowset.filter (· < q x) = (range x).image q := by
    ext t
    constructor
    · intro ht
      obtain ⟨ht, htx⟩ := mem_filter.mp ht
      rw [← JR11Code.imageQ] at ht
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
      refine mem_image.mpr ⟨y, mem_range.mpr ?_, rfl⟩
      rcases lt_trichotomy y x with l | e | g
      · exact l
      · exact False.elim (htx.ne (congrArg q e))
      · exact False.elim (htx.asymm (JG11.incQ x hx y hy g))
    · intro ht
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨(JR11Code.points y (sub hy)).2,
        JG11.incQ y (sub hy) x hx (mem_range.mp hy)⟩
  rw [idx, h, card_image_of_injOn (JR11Code.distinct.mono sub), card_range]

private theorem idx_inj : Set.InjOn idx (↑rowset : Set ℕ) := by
  rw [← JR11Code.imageQ]
  intro s hs t ht h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
  obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
  rw [idx_q hx, idx_q hy] at h
  exact congrArg q h

private theorem stripe_bit {t : ℕ} (ht : t ∈ rowset) (b : ℕ) :
    (RGTwo.code (idx t)).testBit b = true ↔ t ∈ RGTwo.stripe b := by
  rw [← JR11Code.imageQ] at ht
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  rw [idx_q hx]
  constructor
  · exact fun h => mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩, rfl⟩
  · intro h
    obtain ⟨y, hy, e⟩ := mem_image.mp h
    obtain ⟨hy, hb⟩ := mem_filter.mp hy
    rwa [← JR11Code.distinct hy hx e]

private def label (b x : ℕ) := JG11.dig (RGTwo.code x) b

private theorem all_zero (b : ℕ) : ∑ x ∈ D, label b x = 0 := by
  have h := RGTwo.tagFold_eq b (List.range 171) List.nodup_range
  rw [RGTwo.tagCancel, JG11.digit_zero, List.toFinset_range] at h
  exact h.symm

private theorem image_zero {s : Finset ℕ} (hs : s ⊆ range 169) (b : ℕ) :
    ∑ x ∈ (JR11Code.cut s).image idx, label b x = 0 := by
  have sub : JR11Code.cut s ⊆ rowset := filter_subset _ _
  rw [sum_image (idx_inj.mono sub)]
  simp only [label, JG11.dig]
  rw [sum_boole]
  have h : ((JR11Code.cut s).filter fun t => (RGTwo.code (idx t)).testBit b) =
      RGTwo.stripe b ∩ JR11Code.cut s := by
    ext t
    rw [mem_filter, mem_inter]
    exact ⟨fun h => ⟨(stripe_bit (sub h.1) b).mp h.2, h.1⟩,
      fun h => ⟨h.2, (stripe_bit (sub h.2) b).mpr h.1⟩⟩
  rw [h]
  exact RGTwo.nullCut hs (Or.inl rfl) b

private theorem enc_zero {U : Finset ℕ} (hU : U ⊆ D) (hu : enc U) (b : ℕ) :
    ∑ x ∈ U, label b x = 0 := by
  obtain ⟨s, hs, h⟩ := hu
  simp only [ite_not] at h
  change (JR11Code.cut s).image idx = U ∨ (JR11Code.cut s).image idx = D \ U at h
  have hsum := image_zero (mem_powerset.mp hs) b
  rcases h with he | he
  · rwa [he] at hsum
  · rw [he] at hsum
    have e := sum_sdiff (f := label b) hU
    rwa [hsum, zero_add, all_zero] at e


/- On sets satisfying both parity checks, all but two coordinates
determine the set. The omitted labels are 1 and 2. -/
def Check (U : Finset ℕ) : Prop := ∀ b ∈ range 2, ∑ x ∈ U, label b x = 0

private def strip (U : Finset ℕ) := (U.erase 4).erase 6

private theorem erase_sum (U : Finset ℕ) (b j : ℕ) :
    (∑ x ∈ U.erase j, label b x) + (if j ∈ U then label b j else 0) =
    ∑ x ∈ U, label b x := by
  by_cases hj : j ∈ U
  · rw [ite_eq_left hj, sum_erase_add _ _ hj]
  rw [ite_eq_right hj, erase_eq_of_notMem hj, add_zero]

private theorem strip_zero {U : Finset ℕ} (h : Check U) (b : ℕ) (hb : b ∈ range 2) :
    (∑ x ∈ strip U, label b x) + (if 6 ∈ U then label b 6 else 0) +
      (if 4 ∈ U then label b 4 else 0) = 0 := by
  have t := h b hb
  rw [← erase_sum U b 4, ← erase_sum (U.erase 4) b 6] at t
  simpa [strip] using t

private theorem strip_inj {U V : Finset ℕ} (hu : Check U) (hv : Check V)
    (he : strip U = strip V) : U = V := by
  have eqn (b : ℕ) (hb : b ∈ range 2) := (strip_zero hu b hb).trans (strip_zero hv b hb).symm
  have e0 := eqn 0 (by decide)
  have e1 := eqn 1 (by decide)
  simp only [he, show label 0 6 = 0 by decide, show label 0 4 = 1 by decide,
    ite_self, add_zero, add_right_inj] at e0
  simp only [he, show label 1 4 = 0 by decide, show label 1 6 = 1 by decide,
    ite_self, add_zero, add_right_inj] at e1
  ext x
  by_cases h4 : x = 4
  · subst x
    by_cases a : 4 ∈ U <;> by_cases b : 4 ∈ V <;> simp [a,b] at e0 ⊢
  by_cases h6 : x = 6
  · subst x
    by_cases a : 6 ∈ U <;> by_cases b : 6 ∈ V <;> simp [a,b] at e1 ⊢
  have hmem : x ∈ strip U ↔ x ∈ strip V := by rw [he]
  simpa [strip, h4, h6] using hmem

/- Reserve position 169 as a complement bit and omit column 167. -/
private def freeBits := (range 170).erase 167

private def raw (s : Finset ℕ) : Finset ℕ :=
  let U := JR11Code.cut (s.erase 169)
  if 169 ∈ s then rowset \ U else U

private def result (s : Finset ℕ) := (raw s).image idx

private theorem valid {s : Finset ℕ} (hs : s ⊆ freeBits) : s.erase 169 ⊆ range 169 := by
  intro x hx
  obtain ⟨hne, hx⟩ := mem_erase.mp hx
  have hlt := mem_range.mp (mem_erase.mp (hs hx)).2
  exact mem_range.mpr (by omega)

private theorem raw_sub (s : Finset ℕ) : raw s ⊆ rowset := by
  unfold raw
  split
  · exact sdiff_subset
  · exact filter_subset _ _

private theorem raw_cut (s : Finset ℕ) :
    JR11Code.cut (s.erase 169) = raw s ∨ JR11Code.cut (s.erase 169) = rowset \ raw s := by
  unfold raw
  split
  · exact Or.inr (Finset.sdiff_sdiff_eq_self (show JR11Code.cut (s.erase 169) ⊆ rowset from filter_subset _ _)).symm
  · exact Or.inl rfl

private theorem idx_all : rowset.image idx = D := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    rw [← JR11Code.imageQ] at hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    rw [idx_q hy]
    exact hy
  · intro hx
    exact mem_image.mpr ⟨q x, (JR11Code.points x hx).2, idx_q hx⟩

private theorem result_sub (s : Finset ℕ) : result s ⊆ D :=
  (image_mono idx (raw_sub s)).trans (le_of_eq idx_all)

private theorem result_enc {s : Finset ℕ} (hs : s ⊆ freeBits) : enc (result s) := by
  refine ⟨s.erase 169, mem_powerset.mpr (valid hs), ?_⟩
  simp only [ite_not]
  change (JR11Code.cut (s.erase 169)).image idx = result s ∨
    (JR11Code.cut (s.erase 169)).image idx = D \ result s
  rcases raw_cut s with h | h
  · exact Or.inl (congrArg (image idx) h)
  · right
    rw [h, image_sdiff_of_injOn idx_inj (raw_sub s), idx_all]
    rfl

private theorem result_inj {s t : Finset ℕ} (hs : s ⊆ freeBits) (ht : t ⊆ freeBits)
    (he : result s = result t) : s = t := by
  have sub {a b : Finset ℕ} (h : result a = result b) : raw a ⊆ raw b := by
    intro x hx
    have hm : idx x ∈ result a := mem_image_of_mem idx hx
    rw [h] at hm
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hm
    exact idx_inj (raw_sub b hy) (raw_sub a hx) hyx ▸ hy
  have hr := Subset.antisymm (sub he) (sub he.symm)
  have raw' := raw_cut t
  rw [← hr] at raw'
  have hbits : s.erase 169 = t.erase 169 := by
    have h1 : 167 ∉ s.erase 169 := fun h => (mem_erase.mp (hs (mem_erase.mp h).2)).1 rfl
    have h2 : 167 ∉ t.erase 169 := fun h => (mem_erase.mp (ht (mem_erase.mp h).2)).1 rfl
    ext j
    have eqn := (JG11.projected_slice JG11.ker JG11.slice JG11.slsub JG11.sleven
      JG11.dual (valid hs) (raw_cut s) j).symm.trans
      (JG11.projected_slice JG11.ker JG11.slice JG11.slsub JG11.sleven JG11.dual
        (valid ht) raw' j)
    by_cases a : j ∈ s.erase 169 <;> by_cases b : j ∈ t.erase 169 <;>
      simp [a,b,h1,h2] at eqn ⊢
  have hcomp : 169 ∈ s ↔ 169 ∈ t := by
    have hz : q 0 ∈ rowset := (JR11Code.points 0 (mem_range.mpr (by decide))).2
    have hm : q 0 ∈ raw s ↔ q 0 ∈ raw t := by rw [hr]
    simp only [raw, hbits] at hm
    by_cases a : 169 ∈ s <;> by_cases b : 169 ∈ t <;>
      simp [a,b,hz] at hm ⊢
  ext x
  by_cases h : x = 169
  · exact h.symm ▸ hcomp
  have hm : x ∈ s.erase 169 ↔ x ∈ t.erase 169 := by rw [hbits]
  simpa [h] using hm

private theorem passes {s : Finset ℕ} (hs : s ⊆ freeBits) : Check (result s) :=
  fun b _ => enc_zero (result_sub s) (result_enc hs) b

private theorem strip_sub {U : Finset ℕ} (h : U ⊆ D) : strip U ⊆ strip D :=
  erase_subset_erase 6 (erase_subset_erase 4 h)

private theorem all_patterns :
    freeBits.powerset.image (strip ∘ result) = (strip D).powerset := by
  have hi : Set.InjOn (strip ∘ result) (↑freeBits.powerset : Set (Finset ℕ)) := by
    intro s hs t ht he
    have a := mem_powerset.mp hs
    have b := mem_powerset.mp ht
    exact result_inj a b (strip_inj (passes a) (passes b) he)
  apply eq_of_subset_of_card_le
  · intro U hU
    obtain ⟨s, _, rfl⟩ := mem_image.mp hU
    exact mem_powerset.mpr (strip_sub (result_sub s))
  · rw [card_image_of_injOn hi, card_powerset, card_powerset]
    rw [show (strip D).card = 169 by decide +kernel, show freeBits.card = 169 by decide +kernel]

theorem enc_of_zero {U : Finset ℕ} (hU : U ⊆ D)
    (hz : ∀ b ∈ range 2, ∑ x ∈ U, JG11.dig (RGTwo.code x) b = 0) : enc U := by
  have hm : strip U ∈ (strip D).powerset := mem_powerset.mpr (strip_sub hU)
  rw [← all_patterns] at hm
  obtain ⟨s, hs, h⟩ := mem_image.mp hm
  have h' := strip_inj (passes (mem_powerset.mp hs)) (U := result s) (V := U) hz h
  rw [← h']
  exact result_enc (mem_powerset.mp hs)

end KC03Encode
end

namespace KC03Frame
open Finset KC03Encode

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem label_check :
    ∀ j : Fin 175, (rows j).Nodup ∧ RGTwo.tagFold (rows j) = 0 := by
  decide +kernel

theorem all_enc : ∀ i ∈ Puncture.I, enc (R i) := by
  intro i hi
  apply enc_of_zero (inside i)
  intro b _
  obtain ⟨hnd, hz⟩ := label_check ⟨i, mem_range.mp hi⟩
  have e := RGTwo.tagFold_eq b (rows i) hnd
  rw [show RGTwo.tagFold (rows i) = 0 from hz, JG11.digit_zero, tab hi] at e
  exact e.symm

private theorem chosen_labels :
    ∀ x ∈ (rows 174).toFinset, RGTwo.code x = 0 := by decide +kernel

theorem chosen_enc : ∀ x ∈ R 174, enc {x} := by
  intro x hx
  have he := chosen_labels x (by rwa [tab (i := 174) (mem_range.mpr (by decide))])
  apply enc_of_zero (singleton_subset_iff.mpr (inside 174 hx))
  intro b _
  rw [sum_singleton, he, JG11.digit_zero]

end KC03Frame
