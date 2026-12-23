import Mathlib
import Conjectures.TriangleLogSaving.Jd01.Linear
import Conjectures.TriangleLogSaving.Jd01.Decode

/- Equality in the bound for 84 singletons forces nine disjoint sets of four. If all three projections are nonempty, their sizes sum to 18 and one is ruled out by the two checked tables. -/

namespace JD
open Finset JRSeven JG11
noncomputable section
open scoped Classical

def supp (X : ℕ → K) := I.filter fun i => totalY X i = 1

def common (X Y : ℕ → K) := JRSeven.D.filter fun i => X i = 0 ∧ Y i = 0

lemma supp_iff (X : ℕ → K) {i : ℕ} (hi : i ∈ I) :
    i ∈ supp X ↔ totalY X i = 1 := by
  simp only [supp,mem_filter,hi,true_and]

lemma supp_zero (X : ℕ → K) {i : ℕ} (hi : i ∈ I) (hh : i ∉ supp X) :
    totalY X i = 0 := (bit_cases _).resolve_right fun h => hh ((supp_iff X hi).mpr h)

lemma affected_bound {T : Finset ℕ} (h : T ⊆ I) :
    (T.biUnion affected).card ≤ T.card * 4 := by
  calc
    _ ≤ ∑ i ∈ T, (affected i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ T, 4 := sum_le_sum (fun i hi => four i (h hi))
    _ = _ := by simp

structure Form (X Y : ℕ → K) (B : Finset ℕ) : Prop where
  exact_rows : supp X ∪ supp Y = B
  count : B.card = 9
  bounds : ∀ i ∈ B, 28 ≤ i ∧ i < 84
  apart : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (affected i) (affected j)
  outside : ∀ x ∈ JRSeven.D, x ∉ F → X x = 0 → Y x = 1

lemma common_subset (X Y : ℕ → K) (T : Finset ℕ) (U : Finset ℕ)
    (hu : U = T.biUnion affected) (ht : T = supp X ∪ supp Y) :
    F \ U ⊆ common X Y := by
  intro x hx
  have hz : x ∈ F ∧ x ∉ U := mem_sdiff.mp hx
  have kill (Z : ℕ → K) (hz' : supp Z ⊆ T) : Z x = 0 := by
    apply force_zero Z hz.1
    intro i hi he
    apply supp_zero Z hi
    intro hh
    apply hz.2
    rw [hu]
    exact mem_biUnion.mpr ⟨i,hz' hh,mem_filter.mpr ⟨(mem_filter.mp hz.1).1,he⟩⟩
  exact mem_filter.mpr ⟨(mem_filter.mp hz.1).1,kill X (by rw [ht];exact subset_union_left),
      kill Y (by rw [ht];exact subset_union_right)⟩

lemma size_lower (P U : Finset ℕ) : P.card ≤ (P \ U).card + U.card := by
  apply le_trans _ (card_union_le (P \ U) U)
  apply card_le_card
  intro x hx
  by_cases hu : x ∈ U
  · exact mem_union_right _ hu
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hu⟩)

set_option maxHeartbeats 7000000 in
lemma range_four : ∀ i ∈ I, (affected i).card = 4 → 28 ≤ i ∧ i < 84 := by decide +kernel

lemma geometry
    (X Y : ℕ → K) (B T : Finset ℕ) (hte : T = supp X ∪ supp Y)
    (hc : (common X Y).card = 48) (hn : B.card = 9) (hs : T ⊆ B) : Form X Y B := by
  have hi : T ⊆ I := by rw [hte];exact union_subset (filter_subset _ _) (filter_subset _ _)
  have hcov := common_subset X Y T _ rfl hte
  have hsml := card_le_card hcov
  have h1 := size_lower F (T.biUnion affected)
  have h2 := affected_bound hi
  have h3 : T.card ≤ B.card := card_le_card hs
  have h4 := many
  have ht : T.card = 9 := by omega
  have heq : T = B := eq_of_subset_of_card_le hs (by omega)
  have hcvr : F \ T.biUnion affected = common X Y := eq_of_subset_of_card_le hcov (by omega)
  have hbig (i : ℕ) (hit : i ∈ T) :
      (affected i).card = 4 ∧ Disjoint (affected i) ((T.erase i).biUnion affected) := by
    have he : T.biUnion affected = affected i ∪ (T.erase i).biUnion affected := by
      rw [← biUnion_insert,insert_erase hit]
    have h6 := affected_bound ((erase_subset i T).trans hi)
    rw [card_erase_of_mem hit,ht] at h6
    have h7 := four i (hi hit)
    have h8 := card_union_le (affected i) ((T.erase i).biUnion affected)
    have h9 : 36 ≤ (T.biUnion affected).card := by omega
    rw [he] at h9
    exact ⟨by omega,card_union_eq_card_add_card.mp (by omega)⟩
  subst B
  refine ⟨hte.symm,hn,fun i hit => range_four i (hi hit) (hbig i hit).1,?_,?_⟩
  · intro i hit j hjt hij
    apply Disjoint.mono_right _ (hbig i hit).2
    exact fun x hx => mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm hij,hjt⟩,hx⟩
  · intro x hx hn' hz
    refine (bit_cases _).resolve_left fun hy => hn' ?_
    apply (show common X Y ⊆ F by rw [← hcvr];exact sdiff_subset)
    exact mem_filter.mpr ⟨hx,hz,hy⟩
end
end JD

namespace JD
open Finset JRSeven JG11
noncomputable section
open scoped Classical

def lowerRows (s : Finset ℕ) := s.image (· - 28)

lemma lower_info {X Y : ℕ → K} {B s : Finset ℕ} (form : Form X Y B) (hs : s ⊆ B) :
    (lowerRows s).image (· + 28) = s ∧ (lowerRows s).card = s.card ∧
     ∀ i ∈ lowerRows s, i < 56 ∧ i+28 ∈ s := by
  have e (i : ℕ) (hi : i ∈ s) : i-28+28 = i := Nat.sub_add_cancel (form.bounds i (hs hi)).1
  refine ⟨?_,?_,?_⟩
  · unfold lowerRows
    rw [image_image]
    refine (image_congr (g := id) (fun i hi => e i hi)).trans image_id
  · apply card_image_of_injOn
    intro i hi j hj h
    have ea := e i hi
    have eb := e j hj
    dsimp at h
    omega
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have hh := (form.bounds u (hs hu)).2
    rw [e u hu]
    exact ⟨by omega,hu⟩

lemma ruleout {X Y : ℕ → K} {B : Finset ℕ} (form : Form X Y B)
    (ht : ∑ x ∈ JRSeven.D, X x = 0) (ht' : ∑ x ∈ JRSeven.D, Y x = 0)
    (hw : weight X = 86 ∨ ((supp X).card ≠ 6 ∧ weight X = 80))
    (hb : 0 < (supp X).card) (hu : (supp X).card ≤ 6) : False := by
  have hs : supp X ⊆ B := by rw [← form.exact_rows]; exact subset_union_left
  obtain ⟨ei,ec,em⟩ := lower_info form hs
  obtain ⟨yi,yc,ym⟩ := lower_info form (sdiff_subset : B \ supp X ⊆ B)
  let l := (lowerRows (supp X)).sort (· ≤ ·)
  have ef : l.toFinset = lowerRows (supp X) := sort_toFinset _ _
  have eo : l.Pairwise (· < ·) := (sortedLT_sort _).pairwise
  have el : l.length = (supp X).card := by unfold l; rw [length_sort,ec]
  have hhi (i : ℕ) (hi : i ∈ l) : i < 56 ∧ i+28 ∈ supp X :=
    em i (by rw [← ef]; exact List.mem_toFinset.mpr hi)
  have hl : supportList X l := by
    refine ⟨sort_nodup _ _,fun i h => (hhi i h).1,?_⟩
    intro i hi
    rw [ef,ei]
    split
    · rename_i hh; exact (supp_iff X hi).mp hh
    · rename_i hh; exact supp_zero X hi hh
  refine pass X Y l hl eo ?_ ht ht' (by rw [el]; exact hw) (by rw [el];exact hb) (by rw [el];exact hu)
    form.outside (lowerRows (B \ supp X)) ?_ ?_ ?_
  · intro i hi j hj hn
    exact form.apart _ (hs (hhi i hi).2) _ (hs (hhi j hj).2) (by omega)
  · intro i hi
    obtain ⟨h1,h2⟩ := ym i hi
    refine ⟨h1,fun j hj => form.apart _ (mem_sdiff.mp h2).1 _ (hs (hhi j hj).2) ?_⟩
    intro h
    exact (mem_sdiff.mp h2).2 (h.symm ▸ (hhi j hj).2)
  · rw [yc,card_sdiff_of_subset hs,form.count,el]
  · intro i hi hn
    rw [ef,ei] at hn
    rw [yi,← form.exact_rows]
    by_cases hy : i ∈ supp Y
    · rw [(supp_iff Y hi).mp hy]
      simp [hy,hn]
    · rw [supp_zero Y hi hy]
      simp [hy,hn]
end
end JD

namespace JD
open Finset JRSeven JG11
noncomputable section
open scoped Classical

lemma row_add (X Y : ℕ → K) (i : ℕ) :
    totalY (X + Y) i = totalY X i + totalY Y i := by
  simp [totalY,sum_add_distrib]

lemma rows_join (X Y : ℕ → K) : supp (X+Y) ∪ supp X = supp X ∪ supp Y := by
  ext i
  have h : ∀ a b : K, a+b=1 ∨ a=1 ↔ a=1 ∨ b=1 := by decide
  by_cases hi : i ∈ I
  · simp only [mem_union,supp_iff _ hi,row_add,h]
  · simp [supp,hi]

lemma sumcount (X Y : ℕ → K) (B : Finset ℕ) (form : Form X Y B) :
    (supp X).card+(supp Y).card+(supp (X+Y)).card=18 := by
  let R := I.filter fun i => totalY X i = 1 ∨ totalY Y i = 1
  have he : R = B := by rw [← form.exact_rows];ext i;simp [R,supp,and_or_left]
  have h : ∀ a b : K, (if a=1 then 1 else 0)+(if b=1 then 1 else 0)+
      (if a+b=1 then 1 else 0)=(if a=1 ∨ b=1 then (2:ℕ) else 0) := by decide
  have hr : R.card = 9 := by rw [he,form.count]
  calc
    _ = R.card * 2 := by
      simp only [supp,R,card_filter,row_add,← sum_add_distrib,h,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp
    _ = 18 := by omega

lemma vector_const (X Y : ℕ → K) (B : Finset ℕ) (hc : (common X Y).card=48)
    (hn : B.card=9) (hs : supp X ∪ supp Y ⊆ B)
    (ht : ∑ x ∈ JRSeven.D, X x = 0) (ht' : ∑ x ∈ JRSeven.D, Y x = 0)
    (hw : weight X = 86) (hw' : weight Y = 80) (hw'' : weight (X+Y) = 80)
    (i : ℕ) (hi : i ∈ B) (j : ℕ) (hj : j ∈ B) :
    totalY X i = totalY X j ∧ totalY Y i = totalY Y j := by
  have f := geometry X Y B _ rfl hc hn hs
  have h' : common Y X = common X Y := by ext x;simp [common,and_comm]
  have g := geometry Y X B _ rfl (by rw [h',hc]) hn (by rw [union_comm];exact hs)
  have he : common (X+Y) X = common X Y := by
    ext x
    have h : ∀ a b : K, a+b=0 ∧ a=0 ↔ a=0 ∧ b=0 := by decide
    simp only [common,mem_filter,Pi.add_apply,h]
  have k := geometry (X+Y) X B _ rfl (by rw [he,hc]) hn (by rw [rows_join];exact hs)
  have hT : ∑ x ∈ JRSeven.D, (X+Y) x = 0 := by simp [sum_add_distrib,ht,ht']
  have counts := sumcount X Y B f
  have h0 : (supp X).card = 0 ∨ (supp Y).card = 0 ∨ (supp (X+Y)).card = 0 := by
    by_contra! h
    have hx : 6 < (supp X).card := by
      by_contra! he
      exact ruleout f ht ht' (.inl hw) (by omega) he
    have hy : 6 ≤ (supp Y).card := by
      by_contra! he
      exact ruleout g ht' ht (.inr ⟨by omega,hw'⟩) (by omega) (by omega)
    have hz : 6 ≤ (supp (X+Y)).card := by
      by_contra! he
      exact ruleout k hT ht (.inr ⟨by omega,hw''⟩) (by omega) (by omega)
    omega
  have val (a : ℕ) (ha : a ∈ B) :
      a ∈ I ∧ (totalY X a = 1 ∨ totalY Y a = 1) := by
    rw [← f.exact_rows] at ha
    rcases mem_union.mp ha with h|h
    · exact ⟨(mem_filter.mp h).1,.inl (mem_filter.mp h).2⟩
    · exact ⟨(mem_filter.mp h).1,.inr (mem_filter.mp h).2⟩
  have zero (V : ℕ → K) (h : (supp V).card = 0) (a : ℕ) (ha : a ∈ B) : totalY V a = 0 :=
    supp_zero V (val a ha).1 (by rw [card_eq_zero.mp h];simp)
  have h : ∀ a b c d : K, (a=1 ∨ b=1) → (c=1 ∨ d=1) →
      ((a=0 ∧ c=0) ∨ (b=0 ∧ d=0) ∨ (a+b=0 ∧ c+d=0)) → a=c ∧ b=d := by
    intro a b c d
    rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
      rcases bit_cases c with rfl|rfl <;> rcases bit_cases d with rfl|rfl <;> norm_num
  apply h _ _ _ _ (val i hi).2 (val j hj).2
  rcases h0 with h0|h0|h0
  · exact .inl ⟨zero _ h0 i hi,zero _ h0 j hj⟩
  · exact .inr (.inl ⟨zero _ h0 i hi,zero _ h0 j hj⟩)
  · right;right
    rw [← row_add,← row_add]
    exact ⟨zero _ h0 i hi,zero _ h0 j hj⟩
end
end JD

namespace JD
open PhaseRows JG11 Finset JRSeven RGTwo
noncomputable section

def line (f : ℕ → ℕ) (i : ℕ) := fun x => label i (f x)

lemma pull (f : ℕ → ℕ) (hQ : JRSeven.D.image f = rowset) (hin : Set.InjOn f (↑JRSeven.D : Set ℕ))
    (P : ℕ → Prop) [DecidablePred P] :
    (JRSeven.D.filter (fun x => P (f x))).card = (JR11Code.D.filter (fun x => P (JR11Code.q x))).card := by
  have hv (R : Finset ℕ) (g : ℕ → ℕ) (he : R.image g = rowset)
      (ht : Set.InjOn g (↑R : Set ℕ)) :
      (R.filter fun x => P (g x)).card = (rowset.filter P).card := by
    rw [← he,filter_image,card_image_of_injOn (ht.mono (filter_subset _ _))]
  exact (hv JRSeven.D f hQ hin).trans (hv JR11Code.D JR11Code.q JR11Code.imageQ JR11Code.distinct).symm

def tags (i x : ℕ) := dig (RGTwo.code x) i
set_option maxHeartbeats 4000000 in
lemma measures : (JR11Code.D.filter fun x => tags 0 x = 1).card = 86 ∧
    (JR11Code.D.filter fun x => tags 1 x = 1).card = 80 ∧
    (JR11Code.D.filter fun x => tags 0 x + tags 1 x = 1).card = 80 ∧
    (JR11Code.D.filter fun x => tags 0 x = 0 ∧ tags 1 x = 0).card = 48 := by decide +kernel

lemma profile (f : ℕ → ℕ) (hQ : JRSeven.D.image f = rowset) (hin : Set.InjOn f (↑JRSeven.D : Set ℕ)) :
    weight (line f 0) = 86 ∧ weight (line f 1) = 80 ∧ weight (line f 0 + line f 1) = 80 ∧
    (common (line f 0) (line f 1)).card = 48 := by
  have hr (i : ℕ) {x : ℕ} (hx : x ∈ JR11Code.D) :
      label i (JR11Code.q x) = tags i x := onq i hx
  have ha (i : ℕ) : weight (line f i) = (JR11Code.D.filter fun x => tags i x = 1).card := by
    refine (pull f hQ hin (fun y => label i y = 1)).trans ?_
    exact congrArg Finset.card (filter_congr fun x hx => by rw [hr i hx])
  refine ⟨(ha 0).trans measures.1,(ha 1).trans measures.2.1,?_,?_⟩
  · refine (pull f hQ hin (fun y => label 0 y + label 1 y = 1)).trans
      (Eq.trans ?_ measures.2.2.1)
    exact congrArg Finset.card (filter_congr fun x hx => by rw [hr 0 hx,hr 1 hx])
  · refine (pull f hQ hin (fun y => label 0 y = 0 ∧ label 1 y = 0)).trans
      (Eq.trans ?_ measures.2.2.2)
    exact congrArg Finset.card (filter_congr fun x hx => by rw [hr 0 hx,hr 1 hx])

lemma by_image {T : Finset ℕ} {f : ℕ → ℕ} (hin : Set.InjOn f (↑T : Set ℕ)) (i : ℕ) :
    ∑ x ∈ T, line f i x = ((stripe i ∩ T.image f).card : K) := by
  have he : stripe i ∩ T.image f = (T.image f).filter (· ∈ stripe i) := by
    ext y; simp [and_comm]
  rw [he,← sum_boole,sum_image hin]
  rfl

lemma whole (f : ℕ → ℕ) (hQ : JRSeven.D.image f = rowset) (hin : Set.InjOn f (↑JRSeven.D : Set ℕ))
    (i : ℕ) : ∑ x ∈ JRSeven.D, line f i x = 0 := by
  rw [by_image hin,hQ,inter_eq_left.mpr (stripeSub i),ZMod.natCast_eq_zero_iff]
  exact even_iff_two_dvd.mp (stripeEven i)

end
end JD

namespace JD
open PhaseRows Finset JRSeven
open JG11 (K)
noncomputable section
open scoped Classical

lemma vanish {U V : Finset ℕ} {w : ℕ → K}
    (he : ∑ x ∈ U, w x = ∑ x ∈ V, w x) :
    ∑ x ∈ (U \ V) ∪ (V \ U), w x = 0 := by
  have hd : Disjoint (U \ V) (V \ U) := by
    exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have a : (U \ (U ∩ V)) = U \ V := by ext x; simp
  have b : (V \ (U ∩ V)) = V \ U := by ext x; simp
  have e1 := sum_sdiff (f := w) (show U ∩ V ⊆ U from inter_subset_left)
  have e2 := sum_sdiff (f := w) (show U ∩ V ⊆ V from inter_subset_right)
  rw [a] at e1
  rw [b] at e2
  rw [sum_union hd]
  exact CharTwo.add_eq_zero.mpr (add_right_cancel (e1.trans (he.trans e2.symm)))

lemma subset_bad (f : ℕ → ℕ) (hin : Set.InjOn f (↑D : Set ℕ)) (k : ℕ) :
    supp (line f k) ⊆ flaws f := by
  intro i hi
  have hi' : i ∈ I := (mem_filter.mp hi).1
  have he := (supp_iff (line f k) hi').mp hi
  apply (isFlaw f i).mpr
  refine ⟨hi',?_⟩
  rintro ⟨s,hs,h⟩
  have hsum : totalY (line f k) i = 0 :=
    (by_image (T := row i) (hin.mono (filter_subset _ _)) k).trans
      (RGTwo.nullCut (u := (row i).image f) (mem_powerset.mp hs) h k)
  exact one_ne_zero (he.symm.trans hsum)

lemma conclude (f : ℕ → ℕ) (hQ : D.image f = rowset) (hf : Set.InjOn f (↑D : Set ℕ))
    (hn : (flaws f).card = 9) (i : ℕ) (hi : i ∈ flaws f) (j : ℕ) (hj : j ∈ flaws f) :
    ∃ s ∈ (range 169).powerset, cut s = ((row i \ row j) ∪ (row j \ row i)).image f ∨
         cut s = rowset \ ((row i \ row j) ∪ (row j \ row i)).image f := by
  obtain ⟨hx,hy,hz,hc⟩ := profile f hQ hf
  have h := vector_const (line f 0) (line f 1) (flaws f) hc hn
    (union_subset (subset_bad f hf 0) (subset_bad f hf 1))
    (whole f hQ hf 0) (whole f hQ hf 1) hx hy hz i hi j hj
  let R := (row i \ row j) ∪ (row j \ row i)
  have sub : R ⊆ D := union_subset (sdiff_subset.trans (filter_subset _ _))
    (sdiff_subset.trans (filter_subset _ _))
  have clear (k : ℕ) (e : totalY (line f k) i = totalY (line f k) j) :
      zeroAt (RGTwo.stripe k) (R.image f) :=
    (by_image (hf.mono sub) k).symm.trans (vanish (U := row i) (V := row j) (w := line f k) e)
  exact masks_complete (R.image f) (by rw [← hQ];exact image_mono f sub)
    (clear 0 h.1) (clear 1 h.2)
end
end JD
