import Mathlib
import Conjectures.TriangleLogSaving.Nx08.Unique
import Conjectures.TriangleLogSaving.Nx08.Pairs
import Conjectures.TriangleLogSaving.Ob03

/- Use the published NX06 obstruction list (OB03) and certify the necessary
   NX08 triples via the left kernel and a graph cover. The same data cannot
   support both failures because a changed row must have smaller magnitude
   than any disjoint row in its own table. -/
namespace OcTriples
open Finset NX08Cert

section
def Positive (a : ℕ → ℝ) : Prop := ∀ x ∈ D, 0 < a x
def Pair (a b : ℕ → ℝ) : Prop := Positive a ∧ Positive b ∧
  (∀ i ∈ I, score a i ^ 2 = score b i ^ 2) ∧ ¬ ∀ x ∈ D, a x = b x
noncomputable def flip (a b : ℕ → ℝ) := I.filter fun i => score a i ≠ score b i
def Occurs (s : Finset ℕ) := ∃ a b, Pair a b ∧ flip a b = s

variable {a b : ℕ → ℝ} {i j k : ℕ}

lemma flipSub (a b) : flip a b ⊆ I := filter_subset ..

lemma measure (a : ℕ → ℝ) (hi : i ∈ I) :
    score a i = (∑ x ∈ D, a x) - 2 * ∑ x ∈ r i, a x := by
  unfold score
  rw [filter_mem_eq_inter,inter_eq_right.mpr (inside i hi)]

lemma sizeAct (ab : Pair a b) (hi : i ∈ flip a b) :
    2 * ∑ x ∈ r i, (a+b) x = ∑ x ∈ D, (a+b) x := by
  have ii := flipSub _ _ hi
  have he := (sq_eq_sq_iff_eq_or_eq_neg.mp (ab.2.2.1 i ii)).resolve_left (mem_filter.mp hi).2
  rw [eq_comm,← sub_eq_zero,←measure _ ii,score_sum,he,neg_add_cancel]

/- The next two arguments adapt XFour.Positive (NX06, via Kc05). -/
lemma rigid (m : ℕ → ℝ) (pos : ∀ x ∈ D, 0 < m x)
    {A B : Finset ℕ} (ab : A ⊆ B) (bd : B ⊆ D)
    (eq : ∑ x ∈ A, m x = ∑ x ∈ B, m x) : A = B := by
  apply Subset.antisymm ab
  intro z hz
  by_contra out
  have hh := sum_sdiff_eq_sub (f:=m) ab
  rw [eq,sub_self] at hh
  have h0 := (sum_eq_zero_iff_of_nonneg (fun x hx => (pos x (bd (mem_sdiff.mp hx).1)).le)).mp hh
  exact (pos z (bd hz)).ne' (h0 z (mem_sdiff.mpr ⟨hz,out⟩))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
lemma home : ∀ i ∈ I, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ (r i).card ≤ 26 ∧
  (i = owner i ∨ i ∈ K) := by decide +kernel

lemma near (ab : Pair a b) (hi : i ∈ flip a b) (hj : j ∈ flip a b) (ne : i ≠ j) :
    ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i := by
  have ii := flipSub _ _ hi
  have jj := flipSub _ _ hj
  have x := sizeAct ab hi
  have y := sizeAct ab hj
  have hpos (x) (hx : x ∈ D) : 0 < (a+b) x := by
    rw [Pi.add_apply]
    linarith only [ab.1 x hx,ab.2.1 x hx]
  have h := mul_left_cancel₀ two_ne_zero (x.trans y.symm)
  refine ⟨?_,fun s => ne (distinct ii jj (rigid _ hpos s (inside j jj) h)),
    fun s => ne (distinct ii jj (rigid _ hpos s (inside i ii) h.symm).symm)⟩
  intro dis
  have full : r i ∪ r j = D := by
    apply rigid _ hpos (union_subset (inside i ii) (inside j jj)) Subset.rfl
    rw [sum_union dis]
    linarith only [x,y]
  have p := (home i ii).2.2.1
  have q := (home j jj).2.2.1
  have c := card_union_le (r i) (r j)
  rw [full,D,card_range] at c
  omega

lemma sizeThree (ab : Pair a b) : (flip a b).card = 3 := by
  have lt : ¬ (flip a b).card ≤ 2 := by
    intro le
    exact ab.2.2.2 (unique_signal pair_check _ _ (fun x hx => ⟨ab.1 x hx,ab.2.1 x hx⟩) ab.2.2.1 le)
  have hp (i) (hi : i ∈ flip a b) := home i (flipSub _ _ hi)
  have inj : Set.InjOn owner (↑(flip a b) : Set ℕ) := by
    intro i hi j hj he
    by_contra ne
    obtain ⟨dis,s,t⟩ := near ab hi hj ne
    rcases (hp i hi).2.2.2 with pi|ci
    · exact t (by simpa only [← he,← pi] using (hp j hj).2.1)
    rcases (hp j hj).2.2.2 with pj|cj
    · exact s (by simpa only [he,← pj] using (hp i hi).2.1)
    exact dis (siblings i ci j cj ne he)
  have small : ¬ 4 ≤ ((flip a b).image owner).card := by
    intro h4
    obtain ⟨t,sub,hc⟩ := exists_subset_card_eq h4
    have sp : t ⊆ P := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp (sub hi)
      exact (hp k hk).1
    obtain ⟨p,hp',q,hq,ne,dis⟩ := four t (mem_powersetCard.mpr ⟨sp,hc⟩)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hp')
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub hq)
    exact (near ab hi hj (fun he => ne (congrArg owner he))).1
      (Disjoint.mono (hp i hi).2.1 (hp j hj).2.1 dis)
  rw [card_image_iff.mpr inj] at small
  omega
end

section
/- Cover argument adapted from NX06.Edges; adjacency recomputed for NX08. -/
def nextRows : List (List ℕ) := [
  [1,10,12,13,14,20,21,22,23,24,25,26,27,31,41,75,76,77,78,100,101,130,132,133,138,140,158,168,169,170,171,173],
  [11,15,16,17,18,19,20,21,22,23,24,25,26,27,30,40,58,73,74,87,88,99,102,105,141,144,145,146,168,169,170,172,173],
  [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,32,33,37,54,82,86,92,94,96,131,133,134,135,136,138,139,140,141,142,143,145,146,147,151,152,153,155,159,160,161,163,164,165,166,167,174],
  [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,37,42,59,60,67,68,87,88,128,129,134,135,136,137,141,142,143,144,145,146,147,148,149,150,151,152,153,160,161,162,163,164,165,168,169,170,174],
  [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,34,35,62,65,66,69,70,75,76,94,128,129,132,133,136,141,142,144,153,155,157,158,160,161,164,169,171,173,174],
  [11,12,13,14,15,16,17,18,20,21,22,23,24,25,26,27,38,39,54,69,70,72,82,84,98,130,131,138,139,140,143,145,146,147,148,149,150,154,157,158,159,160,162,165,166,167,168,169,170,171,172],
  [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,27,43,44,46,48,56,59,60,63,64,67,68,86,104,130,131,134,137,140,146,148,149,150,151,152,156,158,159,162,163,164,166],
  [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,32,33,50,51,52,56,72,80,90,98,104,130,132,134,135,136,137,142,144,148,149,150,156,157,159,161,165,167,170,171,172,174],
  [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,38,39,42,43,44,46,50,51,52,62,63,64,77,78,92,96,128,129,130,131,132,135,136,137,138,139,140,141,142,143,144,154,155,156,157,159,161,163,164,168,172,173],
  [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,34,35,48,58,65,66,73,74,80,84,90,102,130,133,134,135,136,138,139,140,141,142,143,147,148,149,152,154,155,156,157,160,161,162,165,167,168,170,172,173],
  [11,19,20,21,22,35,64,78,79,80,85,86,87,111,113,114,122,123,124,129,153,155,156,157],
  [23,24,25,26,27,34,52,68,77,88,95,96,97,98,109,110,111,113,114,122,123,128,164,168,169,170,174],
  [19,20,21,22,23,24,25,27,36,39,40,42,55,56,60,66,78,81,83,91,92,99,105,107,108,113,114,115,116,118,120,121,122,123,125,127,152,153,154,155,156,157,158,165,166,168,169,170,174],
  [19,20,21,22,23,24,25,26,27,28,29,44,47,48,49,50,53,54,74,76,95,96,103,106,108,109,110,111,112,113,114,118,119,120,121,122,123,124,125,126,127,152,156,157,159,160,161,162,163,164,165,166,167,171,172,173,174],
  [19,20,21,22,23,24,25,26,27,28,29,30,45,52,60,61,66,70,83,105,106,107,108,115,116,117,118,119,122,123,124,125,126,127,151,152,154,155,157,158,159,160,161,162,164,165,167,171,172,173],
  [19,20,21,22,23,24,25,26,27,31,39,55,56,57,61,64,68,71,88,93,94,106,107,109,111,113,114,122,123,124,125,126,127,159,161,162,163,168,169,170,171,172,173,174],
  [19,20,21,22,23,24,25,26,27,33,36,41,42,47,48,53,54,71,76,89,100,106,107,108,110,111,112,113,115,117,120,121,123,124,126,153,154,155,157,158,159,160,161,162,163,164,168,170],
  [19,20,22,23,24,25,26,27,44,49,50,57,70,81,85,86,89,101,107,108,111,112,115,116,117,118,119,127,151,152,160,161,165,166,167,168,169,170,171,172],
  [19,20,21,22,23,24,25,26,27,33,45,74,79,80,91,92,93,94,97,98,103,109,110,112,115,117,118,119,120,121,125,126,127,151,156,158,159,160,161,163,164,165,167,168,169,170,172],
  [43,47,61,62,65,71,72,73,85,106,108,110,112,118,119,125,126,127,130,133,134,137,138,140,146,147,149],
  [34,63,77,83,84,91,93,101,102,103,104,106,107,108,112,113,114,115,122,123,124,126,128,130,131,133,138,139,141,142,143,144,145],
  [28,32,49,53,55,57,58,59,63,105,113,114,117,118,119,121,122,124,126,127,128,130,131,132,133,135,136,138,140,143,144,145,148,149],
  [36,37,38,40,41,59,71,72,73,75,79,89,90,95,106,107,109,110,111,113,114,115,116,117,118,119,120,122,123,124,125,126,127,134,135,136,138,139,140,141,142,143,144,146,147,148,149,150],
  [35,45,46,51,75,81,82,83,84,87,106,108,109,110,111,113,114,118,122,123,124,135,136,140,141,142,143,144,145,148,150],
  [30,31,43,47,55,65,69,79,81,82,85,97,103,104,107,108,111,115,116,117,118,119,120,121,125,126,127,130,131,132,134,135,136,137,139,140,146,147,148,149,150],
  [32,40,41,45,46,51,53,57,58,67,69,99,100,105,107,109,110,112,114,115,116,117,120,122,125,127,129,130,132,133,141,142,143,144,145,146,147,149,150],
  [30,31,36,37,61,62,93,95,97,101,102,105,113,115,120,121,123,124,125,127,134,135,136,137,138,139,140,141,142,146,148],
  [28,38,49,67,89,90,91,99,100,107,108,109,111,112,113,121,122,123,129,130,131,132,134,136,137,141,142],
  [29,135,156],
  [109,136],
  [31,138,171],
  [141,172],
  [33,120,170],
  [121,144],
  [35,113,153],
  [114,164],
  [37,42],
  [106,160],
  [39,122,161],
  [123,132],
  [41,130,168],
  [145,170],
  [124,143],
  [44,119,151],
  [118,134],
  [46,148,164],
  [52,124],
  [48,137,152],
  [125,136],
  [50,136,157],
  [122,137],
  [52,122,168],
  [124],
  [54,145,158],
  [107,143],
  [56,131,156],
  [120,132],
  [58,146,169],
  [125,170],
  [60,119,159],
  [118,130],
  [62,139,172],
  [113,171],
  [64,122,157],
  [124,142],
  [66,126,165],
  [125,130],
  [68,110,170],
  [111,141],
  [70,116,168],
  [115,139],
  [72,142,159],
  [115,162],
  [74,80,125],
  [126,134],
  [76,114,160],
  [113,144],
  [78,123,129],
  [122,131],
  [80,148,167],
  [125],
  [82,130,166],
  [107,167],
  [84,139,155],
  [115,154],
  [86,147,165],
  [118,146],
  [88,111,128],
  [109,142],
  [90,147,160],
  [120,161],
  [92,130,155],
  [108,131],
  [94,142,173],
  [106,141],
  [96,134,159],
  [124,136],
  [98,148,172],
  [121,149],
  [100,133,169],
  [144,168],
  [102,105,173],
  [127,172],
  [104,150,165],
  [119,166],
  [132,140,158,170,173],
  [135,138,141,151,160,164],
  [133,139,142,143,153,161,167,174],
  [131,136,140,145,146,152,155,163,166],
  [129,136,142,148,160,169],
  [135,143,149,151,162,163,170],
  [128,137,141,145,146,161,164,165],
  [134,144,147,150,152,153,168,174],
  [129,133,136,144,153,158,161,171,174],
  [128,132,141,155,157,160,164,169],
  [139,146,149,154,162,169,171],
  [131,138,160,165,168],
  [140,143,147,150,157,159,167,170],
  [130,134,140,146,150,162,163],
  [149,151,158,159,166],
  [132,134,161,170,171],
  [130,137,144,149,172,174],
  [131,137,140,157,161,164,168],
  [129,132,135,138,141,144,154,159,163,173],
  [128,136,142,143,156],
  [130,136,140,170,173],
  [134,141,143,148,154,156,162,165],
  [133,135,138,142,149,152,157,161,167,168,172],
  [155,156],
  [169,174],
  [155,166,168,174],
  [156,165],
  [157,170],
  [152,153,158,169],
  [159,171,174],
  [156,162,164,167,173],
  [157,161,163],
  [152,165,172],
  [151,154,157,160,171],
  [155,161,172],
  [152,158,162,164,167,173],
  [162,163,169,172],
  [159,168,173,174],
  [154,157,163],
  [153,159,168],
  [155,158,164,170],
  [161,166,169,171],
  [152,160,165,170],
  [156,160,164,167,172],
  [151,158,161,169],
  [159,163,165,168],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]
def nbr (i : ℕ) : Finset ℕ := (nextRows.getD i []).toFinset
abbrev coveredTest (x : ℕ) := ∀ i ∈ points x, ∀ j ∈ points x, i < j →
    j ∈ nbr i ∨ r i ⊆ r j ∨ r j ⊆ r i

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma covered0 : ∀ t : Fin 44, coveredTest (0 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma covered1 : ∀ t : Fin 43, coveredTest (44 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma covered2 : ∀ t : Fin 43, coveredTest (87 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma covered3 : ∀ t : Fin 41, coveredTest (130 + t.val) := by decide +kernel

lemma covered : ∀ x ∈ D, ∀ i ∈ points x, ∀ j ∈ points x, i < j →
    j ∈ nbr i ∨ r i ⊆ r j ∨ r j ⊆ r i := by
  intro x hmem
  have bound : x < 171 := mem_range.mp hmem
  change coveredTest x
  by_cases small0 : x < 44
  · have aux := covered0 ⟨x,by omega⟩
    simpa only [Nat.zero_add] using aux
  by_cases small1 : x < 87
  · have aux := covered1 ⟨x - 44,by omega⟩
    change coveredTest (44 + (x - 44)) at aux
    rwa [Nat.add_sub_of_le (show 44 ≤ x by omega)] at aux
  by_cases small2 : x < 130
  · have aux := covered2 ⟨x - 87,by omega⟩
    change coveredTest (87 + (x - 87)) at aux
    rwa [Nat.add_sub_of_le (show 87 ≤ x by omega)] at aux
  have aux := covered3 ⟨x - 130,by omega⟩
  change coveredTest (130 + (x - 130)) at aux
  rwa [Nat.add_sub_of_le (show 130 ≤ x by omega)] at aux


lemma fromRows {a b : ℕ → ℝ} (ab : Pair a b) {i j : ℕ}
    (hi : i ∈ flip a b) (hj : j ∈ flip a b) (lt : i < j) : j ∈ nbr i := by
  obtain ⟨hd,hn,hm⟩ := near ab hi hj lt.ne
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hd
  have ii := flipSub _ _ hi
  have jj := flipSub _ _ hj
  have xd := inside i ii hx
  have hp : i ∈ points x := by rw [←point_eq xd]; exact mem_filter.mpr ⟨ii,hx⟩
  have hq : j ∈ points x := by rw [←point_eq xd]; exact mem_filter.mpr ⟨jj,hy⟩
  exact (covered x xd i hp j hq lt).resolve_right (not_or.mpr ⟨hn,hm⟩)
end

section
structure Key where
  i : ℕ
  j : ℕ
  k : ℕ
  code : ℕ
  deriving DecidableEq

def keys : List Key := [
  ⟨13,24,108,135272370442037⟩,
  ⟨29,109,136,13334899102468544512⟩,
  ⟨34,113,153,13405271321239558152⟩,
  ⟨35,114,164,13333774353595045896⟩,
  ⟨37,106,160,13412587437286365194⟩,
  ⟨38,122,161,13198665376910874637⟩,
  ⟨42,124,143,13334055867224430611⟩,
  ⟨43,119,151,13548542410832877588⟩,
  ⟨44,118,134,13332648595418060820⟩,
  ⟨45,148,164,13339966708594120727⟩,
  ⟨47,137,152,13480986964724881434⟩,
  ⟨48,125,136,13264530332500891674⟩,
  ⟨50,122,137,13337716055515404318⟩,
  ⟨53,145,158,13486053621681297444⟩,
  ⟨59,119,159,13403298750165030957⟩,
  ⟨63,122,157,13284797668972107868⟩,
  ⟨64,124,142,13285078160418543708⟩,
  ⟨65,126,165,13357981386275362911⟩,
  ⟨68,111,141,13286766924383852642⟩,
  ⟨70,115,139,13431447338744027237⟩,
  ⟨72,115,162,13417373641451378738⟩,
  ⟨73,80,125,13565146732962584640⟩,
  ⟨74,126,134,13349255365644589120⟩,
  ⟨75,114,160,13349818435854080067⟩,
  ⟨76,113,144,13278042333955823683⟩,
  ⟨77,123,129,13422722894348949574⟩,
  ⟨82,107,167,13435388095791503474⟩,
  ⟨83,139,155,13508290247920785525⟩,
  ⟨85,147,165,13424128096013391947⟩,
  ⟨86,118,146,13352351676284082251⟩,
  ⟨87,111,128,13497032438544865358⟩,
  ⟨88,109,142,13353195104799496270⟩,
  ⟨89,147,160,13447208777815693468⟩,
  ⟨94,106,141,13367831717690415234⟩,
  ⟨95,134,159,13354884843700688981⟩,
  ⟨104,119,166,13593859517011073189⟩,
  ⟨105,140,158,13292398661581215546⟩,
  ⟨106,135,164,13209643794373154339⟩,
  ⟨106,138,151,13369523758694209059⟩,
  ⟨106,138,160,178716309430582⟩,
  ⟨107,139,161,13131111313817277738⟩,
  ⟨107,142,174,13149691161917723946⟩,
  ⟨108,136,163,13156728126527444277⟩,
  ⟨108,140,152,13146031596382262581⟩,
  ⟨108,145,155,13288176876262004021⟩,
  ⟨108,146,166,13273541259787179369⟩,
  ⟨109,148,160,13227095346009675279⟩,
  ⟨110,135,162,13289021013410846307⟩,
  ⟨110,143,163,13296621189969221219⟩,
  ⟨110,149,151,13374027358325446243⟩,
  ⟨111,137,165,13227658472072811855⟩,
  ⟨111,145,164,13216680668809401679⟩,
  ⟨111,146,161,13073690418550084943⟩,
  ⟨112,134,174,13299998799495108152⟩,
  ⟨112,144,153,13348131673349756472⟩,
  ⟨112,147,152,13346441779831641662⟩,
  ⟨113,129,174,13301687649393120265⟩,
  ⟨113,136,161,12932952930177192969⟩,
  ⟨113,144,153,176220931728190⟩,
  ⟨114,128,155,13366145384700646667⟩,
  ⟨116,138,160,13273820192143382375⟩,
  ⟨117,140,167,13221467113479018088⟩,
  ⟨117,143,157,13215836299695232636⟩,
  ⟨117,150,159,13306189672755762792⟩,
  ⟨118,140,162,13145187300301346049⟩,
  ⟨118,150,163,13306472814179783937⟩,
  ⟨119,149,151,178772175659930⟩,
  ⟨119,149,158,13301124385874646530⟩,
  ⟨122,140,164,13010640985828168709⟩,
  ⟨123,138,154,13227379114498659372⟩,
  ⟨123,141,163,13080166937158161452⟩,
  ⟨123,144,159,13089735415641347116⟩,
  ⟨124,128,156,13370085643532571916⟩,
  ⟨126,141,162,13131676501413926201⟩,
  ⟨126,143,154,13274667172577940797⟩,
  ⟨126,148,156,13225688980443436345⟩,
  ⟨127,135,167,13137869045406503996⟩,
  ⟨127,138,157,13059336212645221459⟩,
  ⟨127,149,161,13001351349539443772⟩]

def Key.rows (s : Key) : Finset ℕ := {s.i,s.j,s.k}

def di (j k : ℕ) : ℤ := vec j 0 * vec k 1 - vec k 0 * vec j 1
def cross (i j k : ℕ) (l : Fin 4) : ℤ :=
  vec i l * di j k + vec j l * di k i + vec k l * di i j

def kept (i : ℕ) : Prop :=
  ∀ j ∈ nbr i, ∀ k ∈ nbr i ∩ nbr j, cross i j k 2 = 0 → cross i j k 3 = 0 →
    ∃ s ∈ keys, s.i = i ∧ s.j = j ∧ s.k = k
instance (i : ℕ) : Decidable (kept i) := by unfold kept; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt0 : ∀ i : Fin 2, kept (0+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt1 : ∀ i : Fin 1, kept (2+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt2 : ∀ i : Fin 1, kept (3+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt3 : ∀ i : Fin 1, kept (4+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt4 : ∀ i : Fin 1, kept (5+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt5 : ∀ i : Fin 1, kept (6+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt6 : ∀ i : Fin 1, kept (7+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt7 : ∀ i : Fin 1, kept (8+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt8 : ∀ i : Fin 1, kept (9+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt9 : ∀ i : Fin 3, kept (10+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt10 : ∀ i : Fin 2, kept (13+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt11 : ∀ i : Fin 2, kept (15+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt12 : ∀ i : Fin 3, kept (17+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt13 : ∀ i : Fin 8, kept (20+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma kt14 : ∀ i : Fin 147, kept (28+i.val) := by decide +kernel

set_option maxHeartbeats 1200000 in
lemma allKept (i : ℕ) (hi : i ∈ I) : kept i := by
  have h : i < 175 := mem_range.mp hi
  by_cases hx0 : i < 2
  · exact Eq.mp (congrArg kept (show 0+(i-0)=i by omega)) (kt0 ⟨i-0,by omega⟩)
  by_cases hx1 : i < 3
  · exact Eq.mp (congrArg kept (show 2+(i-2)=i by omega)) (kt1 ⟨i-2,by omega⟩)
  by_cases hx2 : i < 4
  · exact Eq.mp (congrArg kept (show 3+(i-3)=i by omega)) (kt2 ⟨i-3,by omega⟩)
  by_cases hx3 : i < 5
  · exact Eq.mp (congrArg kept (show 4+(i-4)=i by omega)) (kt3 ⟨i-4,by omega⟩)
  by_cases hx4 : i < 6
  · exact Eq.mp (congrArg kept (show 5+(i-5)=i by omega)) (kt4 ⟨i-5,by omega⟩)
  by_cases hx5 : i < 7
  · exact Eq.mp (congrArg kept (show 6+(i-6)=i by omega)) (kt5 ⟨i-6,by omega⟩)
  by_cases hx6 : i < 8
  · exact Eq.mp (congrArg kept (show 7+(i-7)=i by omega)) (kt6 ⟨i-7,by omega⟩)
  by_cases hx7 : i < 9
  · exact Eq.mp (congrArg kept (show 8+(i-8)=i by omega)) (kt7 ⟨i-8,by omega⟩)
  by_cases hx8 : i < 10
  · exact Eq.mp (congrArg kept (show 9+(i-9)=i by omega)) (kt8 ⟨i-9,by omega⟩)
  by_cases hx9 : i < 13
  · exact Eq.mp (congrArg kept (show 10+(i-10)=i by omega)) (kt9 ⟨i-10,by omega⟩)
  by_cases hx10 : i < 15
  · exact Eq.mp (congrArg kept (show 13+(i-13)=i by omega)) (kt10 ⟨i-13,by omega⟩)
  by_cases hx11 : i < 17
  · exact Eq.mp (congrArg kept (show 15+(i-15)=i by omega)) (kt11 ⟨i-15,by omega⟩)
  by_cases hx12 : i < 20
  · exact Eq.mp (congrArg kept (show 17+(i-17)=i by omega)) (kt12 ⟨i-17,by omega⟩)
  by_cases hx13 : i < 28
  · exact Eq.mp (congrArg kept (show 20+(i-20)=i by omega)) (kt13 ⟨i-20,by omega⟩)
  exact Eq.mp (congrArg kept (show 28+(i-28)=i by omega)) (kt14 ⟨i-28,by omega⟩)
end

section
def Ready (s : Key) : Prop :=
  s.i < s.j ∧ s.j < s.k ∧ s.k < 175 ∧
  di s.j s.k ≠ 0 ∧ di s.k s.i ≠ 0 ∧ di s.i s.j ≠ 0 ∧
  (∀ l : Fin 4, cross s.i s.j s.k l = 0)
set_option synthInstance.maxSize 500 in
instance (s : Key) : Decidable (Ready s) := by unfold Ready; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
lemma pass : ∀ s ∈ keys, Ready s := by decide +kernel

def allSets : Finset (Finset ℕ) := (keys.map Key.rows).toFinset
lemma inSets (G : Finset ℕ) : G ∈ allSets ↔ ∃ s ∈ keys, s.rows = G := by
  simp only [allSets,List.mem_toFinset,List.mem_map]


variable {s : Key}

lemma Ready.sub (h : Ready s) : s.rows ⊆ I := by
  obtain ⟨ij,jk,hk,_⟩ := h
  intro x hx
  simp only [Key.rows,mem_insert,mem_singleton] at hx
  exact mem_range.mpr (by omega : x < 175)
end

section
variable {a b : ℕ → ℝ} {i j k : ℕ}

lemma ordered3 (G : Finset ℕ) (h : G.card = 3) :
    ∃ i j k, i < j ∧ j < k ∧ G = {i,j,k} := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp h
  rcases lt_or_gt_of_ne xy with h|h <;> rcases lt_or_gt_of_ne xz with g|g <;>
    rcases lt_or_gt_of_ne yz with e|e
  · exact ⟨x,y,z,h,e,rfl⟩
  · exact ⟨x,z,y,g,e,by ext; simp [or_left_comm,or_comm,or_assoc]⟩
  · omega
  · exact ⟨z,x,y,g,h,by ext; simp [or_left_comm,or_comm,or_assoc]⟩
  · exact ⟨y,x,z,h,g,by ext; simp [or_left_comm,or_comm,or_assoc]⟩
  · omega
  · exact ⟨y,z,x,e,g,by ext; simp [or_left_comm,or_comm,or_assoc]⟩
  · exact ⟨z,y,x,e,h,by ext; simp [or_left_comm,or_comm,or_assoc]⟩

lemma triangleEq (ij : i < j) (jk : j < k) (h : flip a b = {i,j,k}) (l : Fin 4) :
    (vec i l:ℝ) * score (a-b) i + (vec j l:ℝ) * score (a-b) j +
      (vec k l:ℝ) * score (a-b) k = 0 := by
  have e := annihilate (a-b) l
  rw [← sum_subset (flipSub a b)] at e
  · rw [h,sum_insert (by simp [ij.ne,(ij.trans jk).ne]),sum_insert (by simp [jk.ne]),
      sum_singleton,←add_assoc] at e
    exact e
  · intro t ht hn
    have he : score a t = score b t := by_contra fun ne => hn (mem_filter.mpr ⟨ht,ne⟩)
    rw [score_diff,he,sub_self,mul_zero]

set_option maxHeartbeats 1500000 in
lemma necessity (ij : i < j) (jk : j < k) (h : flip a b = {i,j,k}) (l : Fin 4) :
    cross i j k l = 0 := by
  have hi : i ∈ flip a b := by rw [h]; simp
  have hn : score (a-b) i ≠ 0 := by
    rw [score_diff]; exact sub_ne_zero.mpr (mem_filter.mp hi).2
  have e := triangleEq ij jk h
  have z : (cross i j k l : ℝ) = 0 := by
    apply mul_right_cancel₀ hn
    simp only [cross,di,Int.cast_add,Int.cast_mul,Int.cast_sub]
    linear_combination
      ((vec j 1:ℝ)*vec k l-(vec k 1:ℝ)*vec j l)*(e 0) +
      ((vec k 0:ℝ)*vec j l-(vec j 0:ℝ)*vec k l)*(e 1) +
      ((vec j 0:ℝ)*vec k 1-(vec k 0:ℝ)*vec j 1)*(e l)
  exact_mod_cast z

lemma necessitySet (ab : Pair a b) : flip a b ∈ allSets := by
  obtain ⟨i,j,k,ij,jk,h⟩ := ordered3 _ (sizeThree ab)
  have hi : i ∈ flip a b := by rw [h]; simp
  have hj : j ∈ flip a b := by rw [h]; simp
  have hk : k ∈ flip a b := by rw [h]; simp
  have jk' := mem_inter.mpr ⟨fromRows ab hi hk (ij.trans jk),fromRows ab hj hk jk⟩
  obtain ⟨s,hs,e1,e2,e3⟩ := allKept i (flipSub _ _ hi) j (fromRows ab hi hj ij)
    k jk' (necessity ij jk h 2) (necessity ij jk h 3)
  exact (inSets _).mpr ⟨s,hs,by rw [Key.rows,e1,e2,e3,h]⟩
end

section
/- Adapted from NX06.Tape to compare the literal statement with NX08. -/
def tape : ℕ := 45959180122458850824264489642639112495715737178210841147084406045072186493789106686546492742633422984881043557048435199002130415590474513310817495718879228397179341638765565844842007521320988819034294274157274548125756202080943301157050122987050221063712221033842417996115456241362747141886783119991195445041236496491502294114003272072590257859703287965751943041055267777788594452711193534156636598899060331327174785777703616733142435624525322175525396462909545804293087869970245163714067802642415812460836710638467373455121978209163703050724838465964452258063032091005582442640692992739220050546915615887364825373011460717026901312078947911378449313023559840919551361153783153449737348165361751195365295305091843037193853639440420650145612656033768832596903615853328811878309781447637184187575446453403661695032526039738660662136023908763178521578868437825809662457144429530762603162346669240312360570613936652433238831803124563764671547882369918228349704153269466204622897102080247503902713815346729379523137400088801844827080636468153120859224679409711405488078487108213313107908861627332689872256542693232297176077911412070803489482528644514349315558670461681309441587268687159543377689334810682765862028394944452992181608902368175445026121549243190327654979877064609583053456491599295954815265419786427431474547926297624149052111236012578421472004490174467927783831068326499371712329332440965821627618017553173211991174176633058800493918323846523209435014809214273424901167695021473222550230877500285508563079140347285517750612756042547315271851443473586851860568155738399850239927241044534200025987825809623719166395703252221526639326814858337943440105899497653327312982005581682198356729417510411422766757505282114997604737949635970991030872934718081600577184069352153246889925202166994691160693194007869219980809546776618736046515821624703791065385912768212140869582529946343430965372913911771223189275744788422504348145432660419505936315571557467818258406205935519430986653080387933343819942141963889629329017302861243203922877155976877435000168047097269952039260248064573198370329591607547695509319004507759348287562174164353400851232406519185281468305621477064378342334360093527299624053180579734164868480093842383455684347506907700409831259414413119705002162950203650111899151449884088735797350338619629328011153086101448948202243411278281934321442814419701145087828709623079917639259842177764122430798109703527067314635131915300198831073575834290467735605000

def tapeRow (i : ℕ) : Finset ℕ :=
  D.filter fun x => ∃ j ∈ range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1

def tapeCol (x : ℕ) :=
  ((range 6).image fun j => (tape / 2^(8*(6*x+j))) % 256).erase 0

def oldCol (x : ℕ) :=
  ((points x).filter fun i => i < 175).image fun i => i+1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma tapeCols : ∀ x ∈ D, tapeCol x = oldCol x := by decide +kernel

lemma tapeOK (i : ℕ) (hi : i ∈ range 175) : tapeRow i = r i := by
  have lt : i < 175 := mem_range.mp hi
  have inI : i ∈ I := mem_range.mpr (by omega)
  ext x
  constructor
  · intro h
    obtain ⟨hx,hj⟩ := mem_filter.mp h
    have hy : i+1 ∈ tapeCol x :=
      mem_erase.mpr ⟨Nat.succ_ne_zero i, mem_image.mpr hj⟩
    rw [tapeCols x hx, oldCol, ← point_eq hx] at hy
    obtain ⟨k,hk,e⟩ := mem_image.mp hy
    have eq : k = i := Nat.add_right_cancel e
    subst k
    exact (mem_filter.mp (mem_filter.mp hk).1).2
  · intro h
    have hx := (inside i inI) h
    have hy : i+1 ∈ oldCol x := by
      rw [oldCol, ← point_eq hx]
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨inI,h⟩,lt⟩,rfl⟩
    rw [← tapeCols x hx] at hy
    exact mem_filter.mpr ⟨hx,mem_image.mp (mem_erase.mp hy).2⟩
end

section
noncomputable def sc (a : ℕ → ℝ) (C : Finset ℕ) := ∑ x ∈ D, if x ∈ C then -a x else a x
def Works (C : Finset ℕ) := ∀ a b, Pair a b → sc a C ^ 2 ≠ sc b C ^ 2


def mult (x : ℕ) : ℤ := if x < 48 then 2 else 1
def coord (x i : ℕ) := mult x * adj x i
def observe (x y i : ℕ) : ℤ := (if i < 28 then 1 else 0) - 11*(coord x i + coord y i)
def proj (s : Key) (z : ℕ → ℤ) : ℤ :=
  z s.i * di s.j s.k + z s.j * di s.k s.i + z s.k * di s.i s.j

lemma factorsOK : ∀ x ∈ D, mult x * factor x = 4 := by decide +kernel

variable {x y i : ℕ} {s : Key} {a b c d : ℕ → ℝ}

lemma coordSum (d : ℕ → ℝ) (hx : x ∈ D) :
    (∑ i ∈ I, (coord x i:ℝ) * score d i) = 4*d x := by
  have hi : x ∈ I := mem_range.mpr (lt_trans (mem_range.mp hx) (by decide : 171 < 175))
  simp only [coord,Int.cast_mul,mul_assoc,←mul_sum]
  rw [expansion d hi,sum_ite_eq,ite_eq_left hx,←mul_assoc,←Int.cast_mul,factorsOK x hx]
  norm_num

lemma parentSum (d : ℕ → ℝ) : ∑ i ∈ P, score d i = 22 * ∑ x ∈ D, d x := by
  simp_rw [←lin_score]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x hx
  have e (i : ℕ) : (if x ∈ r i then -d x else d x) =
      d x - 2 * (if x ∈ r i then d x else 0) := by split <;> ring
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,sum_const,three x hx]
  norm_num [P]
  ring

lemma scOn (d : ℕ → ℝ) (C : Finset ℕ) (sub : C ⊆ D) :
    sc d C = (∑ x ∈ D, d x) - 2 * ∑ x ∈ C, d x := by
  unfold sc
  have h (x : ℕ) : (if x ∈ C then -d x else d x) = d x - 2*(if x ∈ C then d x else 0) := by
    split <;> ring
  simp_rw [h]
  rw [sum_sub_distrib,←mul_sum,sum_ite_mem,inter_eq_right.mpr sub]

lemma scPair (d : ℕ → ℝ) (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    sc d {x,y} = (∑ t ∈ D, d t) - 2*(d x+d y) := by
  rw [scOn d _ (insert_subset hx (singleton_subset_iff.mpr hy)),
    sum_insert (by simp [ne]),sum_singleton]

lemma observeSum (d : ℕ → ℝ) (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    (∑ i ∈ I, (observe x y i:ℝ)*score d i) = 22*sc d {x,y} := by
  have hp : I.filter (fun i => i<28) = P := by
    ext i
    simp only [I,P,mem_filter,mem_range]
    omega
  simp only [observe,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_add,apply_ite Int.cast,
    Int.cast_zero,Int.cast_one,sub_mul,sum_sub_distrib,mul_assoc,add_mul,ite_mul,zero_mul,one_mul]
  rw [← sum_filter,hp,parentSum,← mul_sum,sum_add_distrib,coordSum d hx,coordSum d hy,
    scPair d hx hy ne]
  ring

lemma scMinus (a b : ℕ → ℝ) (C : Finset ℕ) : sc (a-b) C = sc a C - sc b C := by
  unfold sc
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.sub_apply]
  split <;> ring

lemma scPlus (a b : ℕ → ℝ) (C : Finset ℕ) : sc (a+b) C = sc a C + sc b C := by
  unfold sc
  rw [←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.add_apply]
  split <;> ring
end

section
variable {s : Key} {a b : ℕ → ℝ} {x y i : ℕ}

set_option maxHeartbeats 1500000 in
lemma project (h : Ready s) (hf : flip a b = s.rows) (z : ℕ → ℤ) :
    (∑ i ∈ I, (z i:ℝ) * score (a-b) i) = 0 ↔ proj s z = 0 := by
  have ij := h.1
  have jk := h.2.1
  have e : flip a b = {s.i,s.j,s.k} := hf
  have hi : s.i ∈ flip a b := by rw [e]; simp
  have hn : score (a-b) s.i ≠ 0 := by
    rw [score_diff]
    exact sub_ne_zero.mpr (mem_filter.mp hi).2
  have ht : (di s.j s.k : ℝ) ≠ 0 := by exact_mod_cast h.2.2.2.1
  have eq := triangleEq ij jk e
  rw [←sum_subset (flipSub a b)]
  · rw [e,sum_insert (by simp [ij.ne,(ij.trans jk).ne]),sum_insert (by simp [jk.ne]),
      sum_singleton,←add_assoc]
    have id : (di s.j s.k:ℝ) * ((z s.i:ℝ)*score (a-b) s.i +
        (z s.j:ℝ)*score (a-b) s.j+(z s.k:ℝ)*score (a-b) s.k) =
        (proj s z:ℝ) * score (a-b) s.i := by
      simp only [proj,di,Int.cast_add,Int.cast_mul,Int.cast_sub]
      linear_combination
        ((vec s.k 1:ℝ) * z s.j - (vec s.j 1:ℝ)*z s.k)*(eq 0) +
        ((vec s.j 0:ℝ) * z s.k - (vec s.k 0:ℝ)*z s.j)*(eq 1)
    constructor
    · intro e0
      rw [e0,mul_zero] at id
      have hz := (mul_eq_zero.mp id.symm).resolve_right hn
      exact_mod_cast hz
    · intro hz
      rw [hz,Int.cast_zero,zero_mul] at id
      exact (mul_eq_zero.mp id).resolve_left ht
  · intro i hi out
    have ne : score a i = score b i := by_contra fun e => out (mem_filter.mpr ⟨hi,e⟩)
    rw [score_diff,ne,sub_self,mul_zero]

lemma sameTest (h : Ready s) (hf : flip a b = s.rows) (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    sc a {x,y} = sc b {x,y} ↔ proj s (observe x y) = 0 := by
  rw [←project h hf,observeSum _ hx hy ne,scMinus]
  simp [sub_eq_zero]
end

section
def splits (x y i : ℕ) : Prop := x ∈ r i ↔ y ∉ r i
instance (x y i : ℕ) : Decidable (splits x y i) := by unfold splits; infer_instance
def separatesKey (x y : ℕ) (s : Key) : Prop :=
  proj s (observe x y) ≠ 0 ∧ ¬ (splits x y s.i ∧ splits x y s.j ∧ splits x y s.k)
instance (x y : ℕ) (s : Key) : Decidable (separatesKey x y s) := by
  unfold separatesKey; infer_instance

variable {x y i : ℕ} {s : Key} {a b : ℕ → ℝ}

lemma mustSplit (ab : Pair a b) (hi : i ∈ flip a b) (hx : x ∈ D) (hy : y ∈ D)
    (ne : x ≠ y) (notCopy : r i ≠ {x,y}) (h : sc a {x,y} = -sc b {x,y}) :
    splits x y i := by
  have ii := flipSub _ _ hi
  have hs := sizeAct ab hi
  have sub : ({x,y} : Finset ℕ) ⊆ D := insert_subset hx (singleton_subset_iff.mpr hy)
  have ht : 2 * ∑ t ∈ ({x,y} : Finset ℕ), (a+b) t = ∑ t ∈ D, (a+b) t := by
    rw [eq_comm,←sub_eq_zero,←scOn _ _ sub,scPlus,h,neg_add_cancel]
  have pos (z) (hz : z ∈ D) : 0 < (a+b) z := by
    rw [Pi.add_apply];linarith only [ab.1 z hz,ab.2.1 z hz]
  constructor
  · intro mx my
    exact notCopy (rigid _ pos (insert_subset mx (singleton_subset_iff.mpr my)) (inside i ii)
      (mul_left_cancel₀ two_ne_zero (ht.trans hs.symm))).symm
  intro my
  by_contra mx
  have dis : Disjoint (r i) ({x,y} : Finset ℕ) := by
    exact disjoint_left.mpr (fun t hmem hu => by
      rcases mem_insert.mp hu with rfl|e
      · exact mx hmem
      · exact my (mem_singleton.mp e ▸ hmem))
  have full : r i ∪ {x,y} = D := by
    apply rigid _ pos (union_subset (inside i ii) sub) Subset.rfl
    rw [sum_union dis];linarith only [ht,hs]
  have sz := card_union_le (r i) ({x,y} : Finset ℕ)
  rw [full,D,card_range,card_pair ne] at sz
  have := (home _ ii).2.2.1
  omega

lemma yesTest (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y)
    (notCopy : ∀ i ∈ points x, r i ≠ {x,y}) (hh : ∀ s ∈ keys, separatesKey x y s) :
    Works {x,y} := by
  intro a b ab he
  obtain ⟨s,hs,eq⟩ := (inSets _).mp (necessitySet ab)
  obtain ⟨h1,h2⟩ := hh s hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with q|q
  · exact h1 ((sameTest (pass _ hs) eq.symm hx hy ne).mp q)
  have t (i) (hi : i ∈ s.rows) : splits x y i := by
    refine mustSplit ab (eq ▸ hi) hx hy ne ?_ q
    intro hr
    exact notCopy i (by
      rw [← point_eq hx]
      exact mem_filter.mpr ⟨(pass s hs).sub hi,by rw [hr]; simp⟩) hr
  exact h2 ⟨t _ (by simp [Key.rows]),t _ (by simp [Key.rows]),t _ (by simp [Key.rows])⟩
end

end OcTriples

namespace MeetTwo
open Finset

def Far (s : LateProbe.Key) (t : OcTriples.Key) : Prop :=
  ∃ i ∈ LateProbe.S s, ∃ j ∈ t.rows,
    Disjoint (XFour.r i) (XFour.r j) ∧ Disjoint (NX08Cert.r i) (NX08Cert.r j)

instance (s : LateProbe.Key) (t : OcTriples.Key) : Decidable (Far s t) := by
  unfold Far
  infer_instance

def ClearOf (s : LateProbe.Key) := ∀ t ∈ OcTriples.keys, Far s t
instance (s : LateProbe.Key) : Decidable (ClearOf s) := by unfold ClearOf; infer_instance
def batch0 := ((LateProbe.shapes 67).drop 0).take 9
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma sep0 : ∀ s ∈ batch0, ClearOf s := by decide +kernel

def batch1 := ((LateProbe.shapes 67).drop 9).take 9
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma sep1 : ∀ s ∈ batch1, ClearOf s := by decide +kernel

def batch2 := ((LateProbe.shapes 67).drop 18).take 9
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma sep2 : ∀ s ∈ batch2, ClearOf s := by decide +kernel

def batch3 := ((LateProbe.shapes 67).drop 27).take 9
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma sep3 : ∀ s ∈ batch3, ClearOf s := by decide +kernel

def batch4 := ((LateProbe.shapes 67).drop 36).take 9
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma sep4 : ∀ s ∈ batch4, ClearOf s := by decide +kernel

def batch5 := ((LateProbe.shapes 67).drop 45).take 9
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma sep5 : ∀ s ∈ batch5, ClearOf s := by decide +kernel

def batch6 := ((LateProbe.shapes 67).drop 54).take 9
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma sep6 : ∀ s ∈ batch6, ClearOf s := by decide +kernel

lemma allClear {s : LateProbe.Key} (hs : s ∈ LateProbe.shapes 67) : ClearOf s := by
  have tab : LateProbe.shapes 67 = batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 := by rfl
  rw [tab] at hs
  simp only [List.mem_append] at hs
  rcases hs with (((((h0|h1)|h2)|h3)|h4)|h5)|h6
  · exact sep0 s h0
  · exact sep1 s h1
  · exact sep2 s h2
  · exact sep3 s h3
  · exact sep4 s h4
  · exact sep5 s h5
  · exact sep6 s h6

end MeetTwo


namespace MeetTwo
open XFour Finset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
lemma bottom : OcTriples.Works {48,67} := by
  apply OcTriples.yesTest (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma positiveSum {a : ℕ → ℝ} {U V : Finset ℕ}
    (pa : ∀ x ∈ D, 0 < a x) (us : U ⊆ D) (vs : V ⊆ D)
    (uc : U.card ≤ 26) (vc : V.card ≤ 26) (dis : Disjoint U V) :
    0 < sc a U + sc a V := by
  have sd := union_subset us vs
  have hc : (U ∪ V).card < D.card := by
    have h := card_union_le U V
    rw [D,card_range]
    omega
  have ne : (D \ (U ∪ V)).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset sd]
    omega
  have ht := sum_pos (f:=a) (fun x hx => pa x (mem_sdiff.mp hx).1) ne
  rw [sum_sdiff_eq_sub sd,sum_union dis] at ht
  rw [measure a U us,measure a V vs]
  linarith only [ht]

lemma oppose {a b c d : ℝ} (he : a^2=b^2) (hne : a≠b)
    (hf : c^2=d^2) (p : 0<a+c) (q : 0<b+d) : a^2<c^2 := by
  have ha := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hne
  have hc : c = d := (sq_eq_sq_iff_eq_or_eq_neg.mp hf).resolve_right (by
    intro h; linarith only [p,q,h,ha])
  have hp : 0 < c-a := by linarith only [q,ha,hc]
  nlinarith only [mul_pos hp p]

def Above (u a : ℕ → ℝ) := ∀ i ∈ I, sc a (r i)^2 = u i
def Below (u a : ℕ → ℝ) := ∀ i ∈ I, NX08Cert.score a i ^ 2 = u i
variable {u a b c d : ℕ → ℝ} {i j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma topLt (ab : duo a b) (ha : Above u a) (hi : i ∈ delta a b)
    (hj : j ∈ I) (dis : Disjoint (r i) (r j)) : u i < u j := by
  have ii := deltaSub _ _ hi
  obtain ⟨isub,ic⟩ := rowOK _ ii
  obtain ⟨js,jc⟩ := rowOK _ hj
  rw [←ha _ ii,←ha _ hj]
  exact oppose (ab.2.2.1 i ii) (mem_filter.mp hi).2 (ab.2.2.1 j hj)
    (positiveSum ab.1 isub js ic jc dis) (positiveSum ab.2.1 isub js ic jc dis)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma bottomLt (cd : OcTriples.Pair c d) (hc : Below u c) (hj : j ∈ OcTriples.flip c d)
    (hi : i ∈ I) (dis : Disjoint (NX08Cert.r i) (NX08Cert.r j)) : u j < u i := by
  have jj := OcTriples.flipSub _ _ hj
  have ic := (OcTriples.home _ hi).2.2.1
  have jc := (OcTriples.home _ jj).2.2.1
  have isub := NX08Cert.inside _ hi
  have jsub := NX08Cert.inside _ jj
  rw [←hc _ jj,←hc _ hi]
  apply oppose (cd.2.2.1 j jj) (mem_filter.mp hj).2 (cd.2.2.1 i hi)
  · rw [←NX08Cert.lin_score,←NX08Cert.lin_score]
    exact positiveSum cd.1 jsub isub jc ic dis.symm
  · rw [←NX08Cert.lin_score,←NX08Cert.lin_score]
    exact positiveSum cd.2.1 jsub isub jc ic dis.symm

end MeetTwo

namespace MeetTwo
open XFour Finset

variable {u a b c d : ℕ → ℝ}

lemma conflict (h : LateProbe.Miss 67 a b) (ha : Above u a)
    (cd : OcTriples.Pair c d) (hc : Below u c) : False := by
  obtain ⟨s,hs,es,_⟩ := LateProbe.classifyMiss h (Or.inr rfl)
  obtain ⟨t,ht,et⟩ := (OcTriples.inSets _).mp (OcTriples.necessitySet cd)
  obtain ⟨i,hi,j,hj,f,g⟩ := allClear hs t ht
  rw [←es] at hi
  rw [et] at hj
  exact (topLt h.1 ha hi (OcTriples.flipSub _ _ hj) f).not_ge
    (bottomLt cd hc hj (deltaSub _ _ hi) g).le

def Combined (u : ℕ → ℝ) (C : Finset ℕ) :=
  (∀ a b, duo a b → Above u a → sc a C^2 ≠ sc b C^2) ∧
  (∀ c d, OcTriples.Pair c d → Below u c → sc c C^2 ≠ sc d C^2)

lemma choose (u : ℕ → ℝ) : ∃ C ∈ ({{48,49},{48,67}} : Finset (Finset ℕ)), Combined u C := by
  by_cases h : ∃ a b, LateProbe.Miss 67 a b ∧ Above u a
  · obtain ⟨a,b,m,ha⟩ := h
    have adaptive : ∃ C ∈ ({{48,49},{48,67}} : Finset (Finset ℕ)), resolves a C := by
      have self : LateProbe.Quasi 0 a a := ⟨m.1.1,fun _ _ => rfl⟩
      rcases LateProbe.solve 0 a with win|win
      · exact ⟨{48,49},mem_insert_self _ _,win a self⟩
      · exact ⟨{48,67},mem_insert_of_mem (mem_singleton_self _),win a self⟩
    obtain ⟨C,hC,sol⟩ := adaptive
    refine ⟨C,hC,?_,fun c d cd hc => (conflict m ha cd hc).elim⟩
    intro x y xy hx he
    have ax : good a x := ⟨xy.1,fun i hi => (ha i hi).trans (hx i hi).symm⟩
    have ay : good a y := ⟨xy.2.1,fun i hi => (ax.2 i hi).trans (xy.2.2.1 i hi)⟩
    exact xy.2.2.2 (sol x y ax ay he)
  · refine ⟨{48,67},mem_insert_of_mem (mem_singleton_self _),?_,fun c d cd _ => bottom c d cd⟩
    intro a b ab ha e
    exact h ⟨a,b,⟨ab,e⟩,ha⟩

end MeetTwo

theorem Conjectures.TriangleLogSaving.Oc05 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let t : ℕ := 38086905657974679416458459674960642042429604120152930183427235069972042300920925141034520202509965471485292652143646161443788466431523250817845715439930498404139966620442262521391409417795854279646471003676840593361650723822663047211708165098205435044696935734712669698861355319560043588680053307588839762779885607883872277115220015422263550403027910391043838676820041846917164321207792012864154890817809877823718064224323343506369236982840436377248957602840987153077147395844441996667105443432536383469341163271596971347547999138285646030552434514289175899600496269371469068060223653812260960369047337954418916910255918424157098862818725971794474900279963005477665295674036957694401812506280164649153218900730101162953749033016669277461528140867097412997980097344947530945273450686232756486828975655568204309247125866653146153806465574783830421459882376476535782992209760649814539352212899388958148131178564374916188577961437752485512317206058673548559580180457488421571576339531660856056594346846818239245353258620697921255807274620932800005210190506375138340582177254891512535149821853910244466139700447347599321271147447109790518162710473711088249556043201798914409733885825942602913696044705160358396730981486766056937194722679184985831070009804025703372439067357435640346492012459996044377718936346873798427575872674483837027320934713545850076708495233188167261691052956512001525176331132641451049403160974627526644165111531423514806158617631391558873843290738024963705171399031118879786599010689962533842466908104341673920260572119829812205449829874233380089852564678587919544297505569614045147100899043121358428000742250342624994168587031324246354216706361254363419423792134347764930931390522489799052983077938678806287866743335286773416161278137627609524934947776904972900506114115647276031689794237010516109127986561372466357745711553133688228773728456046509756294916752955508304999960300572486969596975274119589165751107034614962947260936075614731943057549765567255109004170758677907358461739768616145275253924687660849817658548180307007120735875449651485472375152815752049182453987047636749045647096738700843483699315921344443440133012986188455459044718225646896366259179279234449733147083050852267502337223332566753642464822917263769867134541100928841686672712420589545165252591873364515828145100650036990024874926141634305524099412308268264414506656503808530953202132515831762829838201608127182145996901353565837823656255975277468890266128414567861917060872
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (t / 2^(8*(6*x+j))) % 256 = i+1
let u : ℕ := 45959180122458850824264489642639112495715737178210841147084406045072186493789106686546492742633422984881043557048435199002130415590474513310817495718879228397179341638765565844842007521320988819034294274157274548125756202080943301157050122987050221063712221033842417996115456241362747141886783119991195445041236496491502294114003272072590257859703287965751943041055267777788594452711193534156636598899060331327174785777703616733142435624525322175525396462909545804293087869970245163714067802642415812460836710638467373455121978209163703050724838465964452258063032091005582442640692992739220050546915615887364825373011460717026901312078947911378449313023559840919551361153783153449737348165361751195365295305091843037193853639440420650145612656033768832596903615853328811878309781447637184187575446453403661695032526039738660662136023908763178521578868437825809662457144429530762603162346669240312360570613936652433238831803124563764671547882369918228349704153269466204622897102080247503902713815346729379523137400088801844827080636468153120859224679409711405488078487108213313107908861627332689872256542693232297176077911412070803489482528644514349315558670461681309441587268687159543377689334810682765862028394944452992181608902368175445026121549243190327654979877064609583053456491599295954815265419786427431474547926297624149052111236012578421472004490174467927783831068326499371712329332440965821627618017553173211991174176633058800493918323846523209435014809214273424901167695021473222550230877500285508563079140347285517750612756042547315271851443473586851860568155738399850239927241044534200025987825809623719166395703252221526639326814858337943440105899497653327312982005581682198356729417510411422766757505282114997604737949635970991030872934718081600577184069352153246889925202166994691160693194007869219980809546776618736046515821624703791065385912768212140869582529946343430965372913911771223189275744788422504348145432660419505936315571557467818258406205935519430986653080387933343819942141963889629329017302861243203922877155976877435000168047097269952039260248064573198370329591607547695509319004507759348287562174164353400851232406519185281468305621477064378342334360093527299624053180579734164868480093842383455684347506907700409831259414413119705002162950203650111899151449884088735797350338619629328011153086101448948202243411278281934321442814419701145087828709623079917639259842177764122430798109703527067314635131915300198831073575834290467735605000
let s := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (u / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let tab := fun b : Bool => if b then r else s
let data := fun (b : Bool) (p : ℕ → ℝ) (i : ℕ) => (lin (tab b i) p)^2
let cuts : Finset (Finset ℕ) := {{48,49},{48,67}}
∀ b p, pos p → ∃ C ∈ cuts, ∀ a w v, pos w → pos v →
  (∀ i ∈ I, data a w i = data b p i ∧ data a v i = data b p i) →
  (lin C w)^2 = (lin C v)^2 → eqD w v) := by
  intro D I t r u s lin eqD pos tab data cuts b p _
  have dn : (fun i j : ℕ => Classical.propDecidable (i = j)) = instDecidableEqNat := Subsingleton.elim _ _
  have df : (fun i j : Finset ℕ => Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  have ec : cuts = ({{48,49},{48,67}} : Finset (Finset ℕ)) := by
    unfold cuts
    rw [dn,df]
  have er : r = XFour.tapeRow := by
    funext i
    apply Finset.ext
    intro x
    simp only [r,XFour.tapeRow,Finset.mem_filter]
    rfl
  have el (U w) : lin U w = XFour.sc w U := by
    unfold lin XFour.sc
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x ∈ U <;> simp only [h, ite_true,ite_false]
  have getT (i) (hi : i ∈ I) (w) : lin (r i) w = XFour.sc w (XFour.r i) := by
    rw [el,er,XFour.tapeOK i hi]
  have es : s = OcTriples.tapeRow := by
    funext i
    apply Finset.ext
    intro x
    simp only [s,OcTriples.tapeRow,Finset.mem_filter]
    rfl
  have getS (i) (hi : i ∈ I) (w) : lin (s i) w = NX08Cert.score w i := by
    rw [el,es,OcTriples.tapeOK i hi,← NX08Cert.lin_score]
    rfl
  obtain ⟨C,hC,sol⟩ := MeetTwo.choose (data b p)
  refine ⟨C,ec.symm ▸ hC,?_⟩
  intro a w v pw pv h hcut
  rw [el,el] at hcut
  by_contra ne
  cases a
  · have both (i) (hi : i ∈ I) : NX08Cert.score w i ^ 2 = data b p i ∧
        NX08Cert.score v i ^ 2 = data b p i := by
      rw [←getS i hi,←getS i hi]
      simpa only [data,tab,Bool.false_eq_true,ite_true,ite_false] using h i hi
    have cd : OcTriples.Pair w v :=
      ⟨pw,pv,fun i hi => (both i hi).1.trans (both i hi).2.symm,ne⟩
    exact sol.2 w v cd (fun i hi => (both i hi).1) hcut
  · have both (i) (hi : i ∈ I) : XFour.sc w (XFour.r i) ^ 2 = data b p i ∧
        XFour.sc v (XFour.r i) ^ 2 = data b p i := by
      rw [←getT i hi,←getT i hi]
      simpa only [data,tab,Bool.false_eq_true,ite_true,ite_false] using h i hi
    have ab : XFour.duo w v :=
      ⟨pw,pv,fun i hi => (both i hi).1.trans (both i hi).2.symm,ne⟩
    exact sol.1 w v ab (fun i hi => (both i hi).1) hcut
