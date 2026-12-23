import Mathlib
import Conjectures.TriangleLogSaving.Jg07

/- The decoder separates all masks omitting index 167. Complementation supplies a final free bit. The two parity checks recover two deleted coordinates uniquely, so counting gives surjectivity. -/

namespace JD
open Finset JG11 PhaseRows RGTwo
noncomputable section

def label (i p : ℕ) : K := if p ∈ stripe i then 1 else 0
lemma onq (i : ℕ) {x : ℕ} (hx : x ∈ JR11Code.D) :
    label i (JR11Code.q x) = dig (RGTwo.code x) i := by
  have hv : JR11Code.q x ∈ stripe i ↔ (RGTwo.code x).testBit i = true := by
    constructor
    · intro h
      obtain ⟨z,hz,e⟩ := mem_image.mp h
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      rwa [← JR11Code.distinct hz hx e]
    · exact fun h => mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  simp only [label,hv,dig]

lemma split_pair : ∃ a ∈ rowset, ∃ b ∈ rowset, a ∈ stripe 0 ∧ b ∉ stripe 0 ∧
    a ∉ stripe 1 ∧ b ∈ stripe 1 := by
  have ha : 4 ∈ JR11Code.D := mem_range.mpr (by decide)
  have hb : 6 ∈ JR11Code.D := mem_range.mpr (by decide)
  refine ⟨JR11Code.q 4,(JR11Code.points 4 ha).2,JR11Code.q 6,(JR11Code.points 6 hb).2,?_⟩
  have a0 := onq 0 ha
  have b0 := onq 0 hb
  have a1 := onq 1 ha
  have b1 := onq 1 hb
  rw [show RGTwo.code 4 = 1 by decide] at a0 a1
  rw [show RGTwo.code 6 = 2 by decide] at b0 b1
  simp [dig,label,show Nat.testBit 1 1 = false by decide,show Nat.testBit 2 1 = true by decide] at a0 a1 b0 b1
  exact ⟨a0,b0,a1,b1⟩

def zeroAt (r U : Finset ℕ) : Prop := ((r ∩ U).card : K) = 0

lemma last_one {a : ℕ} {R U V : Finset ℕ} (ha : a ∈ R)
    (hu : zeroAt R U) (hv : zeroAt R V)
    (h : ∀ x ∈ R, x ≠ a → (x ∈ U ↔ x ∈ V)) : a ∈ U ↔ a ∈ V := by
  have f (W : Finset ℕ) : (∑ x ∈ R, if x ∈ W then (1:K) else 0) = ((R ∩ W).card:K) := by
    rw [sum_boole,filter_mem_eq_inter]
  have e : (∑ x ∈ R, if x ∈ U then (1:K) else 0) =
           (∑ x ∈ R, if x ∈ V then (1:K) else 0) := by rw [f,f];exact hu.trans hv.symm
  have er : (∑ x ∈ R.erase a, if x ∈ U then (1:K) else 0) =
           (∑ x ∈ R.erase a, if x ∈ V then (1:K) else 0) := by
    refine sum_congr rfl fun x hx => ?_
    simp only [h x (mem_erase.mp hx).2 (mem_erase.mp hx).1]
  rw [← sum_erase_add _ (fun x => if x ∈ U then (1:K) else 0) ha,
      ← sum_erase_add _ (fun x => if x ∈ V then (1:K) else 0) ha,er] at e
  have e' := add_left_cancel e
  by_cases h1 : a ∈ U <;> by_cases h2 : a ∈ V <;> simp [h1,h2] at e' ⊢

lemma restore {R P Q U V : Finset ℕ} {a b : ℕ}
    (hp : P ⊆ R) (hq : Q ⊆ R) (ha : a ∈ P) (ha' : a ∉ Q)
    (hb : b ∈ Q) (hb' : b ∉ P) (hu : U ⊆ R) (hv : V ⊆ R)
    (hu0 : zeroAt P U) (hv0 : zeroAt P V) (hu1 : zeroAt Q U) (hv1 : zeroAt Q V)
    (e : (R.erase a |>.erase b) ∩ U = (R.erase a |>.erase b) ∩ V) : U = V := by
  have rest (x : ℕ) (h : x ∈ R) (h1 : x ≠ a) (h2 : x ≠ b) : x ∈ U ↔ x ∈ V := by
    have hx : x ∈ (R.erase a).erase b := mem_erase.mpr ⟨h2,mem_erase.mpr ⟨h1,h⟩⟩
    exact (and_iff_right hx).symm.trans (mem_inter.symm.trans
      ((show x ∈ (R.erase a).erase b ∩ U ↔ x ∈ (R.erase a).erase b ∩ V by rw [e]).trans
      (mem_inter.trans (and_iff_right hx))))
  ext x
  by_cases hx : x ∈ R
  · by_cases hx' : x = a
    · subst x
      exact last_one ha hu0 hv0 fun y hy h => rest y (hp hy) h (by rintro rfl;contradiction)
    by_cases hx'' : x = b
    · subst x
      exact last_one hb hu1 hv1 fun y hy h => rest y (hq hy) (by rintro rfl;contradiction) h
    exact rest x hx hx' hx''
  exact iff_of_false (fun h => hx (hu h)) (fun h => hx (hv h))

end
end JD

namespace JD
open PhaseRows JG11 Finset RGTwo JR11Code
noncomputable section

def output (s : Finset ℕ) :=
  if 167 ∈ s then rowset \ cut (s.erase 167) else cut (s.erase 167)

lemma cutsub (s : Finset ℕ) : cut s ⊆ rowset := filter_subset _ _

lemma outsub (s : Finset ℕ) : output s ⊆ rowset := by
  unfold output
  split
  · exact sdiff_subset
  · exact cutsub _

lemma outreal (s : Finset ℕ) :
    cut (s.erase 167) = output s ∨ cut (s.erase 167) = rowset \ output s := by
  unfold output
  split
  · right
    exact (Finset.sdiff_sdiff_eq_self (cutsub _)).symm
  · exact .inl rfl

lemma outzero (s : Finset ℕ) (hs : s ⊆ range 169) (i : ℕ) :
    zeroAt (stripe i) (output s) :=
  nullCut ((erase_subset 167 s).trans hs) (outreal s) i

lemma outCoord (s : Finset ℕ) (hs : s ⊆ range 169) (i : ℕ) :
    ((slice i ∩ output s).card : K) = if i ∈ s.erase 167 then 1 else 0 := by
  have h := projected_slice ker slice slsub sleven dual ((erase_subset 167 s).trans hs) (outreal s) i
  simpa using h

lemma noComplement {P R : Finset ℕ} (h : P = R \ P) (x : ℕ) (hx : x ∈ R) : False := by
  have ha := show x ∈ P ↔ x ∈ R \ P from by rw [← h]
  by_cases hm : x ∈ P <;> simp [hx,hm] at ha

lemma out_unique {s t : Finset ℕ} (hs : s ⊆ range 169) (ht : t ⊆ range 169)
    (e : output s = output t) (x : ℕ) (hx : x ∈ rowset) : s = t := by
  have h : s.erase 167 = t.erase 167 := by
    ext i
    have he := outCoord s hs i
    rw [e,outCoord t ht i] at he
    by_cases a : i ∈ s.erase 167 <;> by_cases b : i ∈ t.erase 167 <;> simp [a,b] at he ⊢
  have key : 167 ∈ s ↔ 167 ∈ t := by
    unfold output at e
    rw [h] at e
    by_cases a : 167 ∈ s
    · by_cases b : 167 ∈ t
      · exact iff_of_true a b
      · rw [ite_eq_left a,ite_eq_right b] at e
        exact (noComplement (P := cut (t.erase 167)) (R := rowset) e.symm x hx).elim
    · by_cases b : 167 ∈ t
      · rw [ite_eq_right a,ite_eq_left b] at e
        exact (noComplement (P := cut (t.erase 167)) (R := rowset) e x hx).elim
      · exact iff_of_false a b
  ext i
  by_cases hi : i = 167
  · exact hi.symm ▸ key
  have e' : i ∈ s.erase 167 ↔ i ∈ t.erase 167 := by rw [h]
  simpa [hi] using e'

lemma masks_complete (U : Finset ℕ) (hu : U ⊆ rowset)
    (hu0 : zeroAt (stripe 0) U) (hu1 : zeroAt (stripe 1) U) :
    ∃ s ∈ (range 169).powerset, cut s = U ∨ cut s = rowset \ U := by
  obtain ⟨a,ha,b,hb,ha0,hb0,ha1,hb1⟩ := split_pair
  let R := (rowset.erase a).erase b
  have hne : b ≠ a := fun h => hb0 (h.symm ▸ ha0)
  have hc : R.card = 169 := by
    have hc0 : rowset.card = 171 := by
      rw [← JR11Code.imageQ,card_image_of_injOn JR11Code.distinct]
      exact card_range 171
    rw [show R = (rowset.erase a).erase b by rfl,card_erase_of_mem (mem_erase.mpr ⟨hne,hb⟩),
      card_erase_of_mem ha,hc0]
  let d := fun s => R ∩ output s
  have inj : Set.InjOn d (↑(range 169).powerset : Set (Finset ℕ)) := by
    intro s hs t ht h
    have es := mem_powerset.mp hs
    have et := mem_powerset.mp ht
    exact out_unique es et (restore (stripeSub 0) (stripeSub 1) ha0 ha1 hb1 hb0 (outsub s)
      (outsub t) (outzero s es 0) (outzero t et 0) (outzero s es 1) (outzero t et 1) h) a ha
  have im : (range 169).powerset.image d = R.powerset := by
    apply eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨s,_,rfl⟩ := mem_image.mp hq
      exact mem_powerset.mpr inter_subset_left
    rw [card_image_of_injOn inj,card_powerset,card_powerset,card_range,hc]
  have he : R ∩ U ∈ (range 169).powerset.image d := by
    rw [im]; exact mem_powerset.mpr inter_subset_left
  obtain ⟨s,hs,es⟩ := mem_image.mp he
  have hsub := mem_powerset.mp hs
  have e := restore (stripeSub 0) (stripeSub 1) ha0 ha1 hb1 hb0 (outsub s)
    hu (outzero s hsub 0) hu0 (outzero s hsub 1) hu1 es
  refine ⟨s.erase 167,mem_powerset.mpr ((erase_subset 167 s).trans hsub),?_⟩
  rw [← e]
  exact outreal s
end
end JD
