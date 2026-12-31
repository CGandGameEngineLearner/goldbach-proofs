import Conjectures.TriangleLogSaving.Lp08.Shift
import Conjectures.TriangleLogSaving.Lc02.Perm

namespace LP08

open Finset LP01
abbrev Bags := Fin 12 → List ℕ
abbrev Switches := Fin 12 → Finset ℕ
abbrev Proofs := ℕ → List (ℕ × ℕ)

noncomputable def vector (S T : Switches) (h : ℕ) : Word := univ.filter fun i => b (S i) h ≠ b (T i) h

def Compatible (l : Bags) (S T : Switches) : Prop := ∀ i,
  (l i).Nodup ∧ (l i).toFinset = S i ∪ T i ∧ S i ∪ T i ⊆ A ∧ Disjoint (S i) (T i)

lemma vector_symm {l : Bags} {S T : Switches} (hc : Compatible l S T)
    {h : ℕ} (hh : h ≤ k) : vector S T h = vector S T (k-h) := by
  ext i
  obtain ⟨hS,hT⟩ := union_subset_iff.mp (hc i).2.2.1
  have hb := Nat.sub_le k h
  simp only [vector,mem_filter,mem_univ,true_and,reading hS hh,reading hT hh,
    reading hS hb,reading hT hb,Nat.sub_sub_self hh]
  omega

def slices (a : Window) (l : Bags) (s : ℕ) : Tracks := fun i => lane a (l i) s

lemma slice_exact {a : Window} {l : Bags} {S T : Switches} (ha : Accurate a) (hc : Compatible l S T)
    {s t : ℕ} (hs : s < 15015) (ht : t ≤ last s) :
    read (slices a l s) t = vector S T (s+15015*t) := by
  ext i
  obtain ⟨hn,hl,he,hd⟩ := hc i
  simp only [mem_read,slices,vector,mem_filter,mem_univ,true_and,lane_at ha hs ht hn hl he hd]

def orient (s h : ℕ) := if h % 15015 = s then h else 3486784401-h

def seat (s : ℕ) (v : Tracks) (p : ℕ × ℕ) : Bool :=
  let u := orient s p.1
  decide (1 ≤ p.1 ∧ p.1 ≤ 1743392200 ∧ u % 15015 = s ∧ p.2 < 4096) &&
  (List.finRange 12).all (fun i => (v i).testBit (u/15015) == p.2.testBit i.val)

def inspect (a : Window) (l : Bags) (q : Rule) (d : Proofs) (s : ℕ) :=
  if s ≤ mate s then
    let v := slices a l s
    noMiss q v (last s) && (d s).all (seat s v)
  else true

def Passed (a : Window) (l : Bags) (q : Rule) (d : Proofs) (lo hi : ℕ) :=
  ∀ s, lo ≤ s → s < hi → inspect a l q d s = true

lemma testBlock {a l q d lo hi} (h : (List.range' lo (hi-lo)).all (inspect a l q d) = true) :
    Passed a l q d lo hi :=
  fun s hs ht => List.all_eq_true.mp h s (List.mem_range'_1.mpr ⟨hs,by omega⟩)

lemma glue {a l q d lo mid hi} (h : Passed a l q d lo mid) (e : Passed a l q d mid hi) :
    Passed a l q d lo hi := by
  intro s hs ht
  by_cases hm : s < mid
  · exact h s hs hm
  exact e s (by omega) ht

lemma decode_seat {a l S T q d} (ha : Accurate a) (hc : Compatible l S T)
    (hf : Passed a l q d 0 15015) {s : ℕ} (hs : s < 15015) (hm : s ≤ mate s)
    {p : ℕ × ℕ} (hp : p ∈ d s) :
    p.1 ∈ I ∧ p.2 < 4096 ∧ vector S T p.1 = decode p.2 := by
  have hh := hf s (Nat.zero_le _) hs
  simp only [inspect,hm,ite_true,Bool.and_eq_true] at hh
  have z := List.all_eq_true.mp hh.2 _ hp
  simp only [seat,Bool.and_eq_true,decide_eq_true_eq] at z
  obtain ⟨⟨hl,hu,hr,hb⟩,ht⟩ := z
  have hu' : p.1 ≤ k := by unfold k; omega
  have hx : vector S T p.1 = vector S T (orient s p.1) := by
    unfold orient
    split
    · rfl
    exact vector_symm hc hu'
  have hlim : orient s p.1 ≤ k := by
    unfold orient k at *
    split <;> omega
  have e : s + 15015*(orient s p.1/15015) = orient s p.1 := by
    have hEq := Nat.mod_add_div (orient s p.1) 15015
    rw [hr] at hEq
    exact hEq
  have hl' : orient s p.1/15015 ≤ last s := (last_index hs).mpr (by rw [e]; exact hlim)
  have hr' := slice_exact ha hc hs hl'
  rw [e] at hr'
  refine ⟨mem_Icc.mpr ⟨hl,hu⟩,hb,?_⟩
  rw [hx,← hr']
  ext i
  rw [mem_read,mem_decode,beq_iff_eq.mp (List.all_eq_true.mp ht i (List.mem_finRange _))]

lemma every_vector {a l S T q d} (ha : Accurate a) (hc : Compatible l S T)
    (hf : Passed a l q d 0 15015) : I.image (vector S T) ⊆ (limits q).image decode := by
  have main (u : ℕ) (hu : u ≤ k) (hx : u % 15015 ≤ mate (u % 15015)) :
      vector S T u ∈ (limits q).image decode := by
    have hs := Nat.mod_lt u (by decide : 0 < 15015)
    have h := hf _ (Nat.zero_le _) hs
    simp only [inspect,hx,ite_true,Bool.and_eq_true] at h
    have ht : u / 15015 ≤ last (u % 15015) :=
      (last_index hs).mpr (by rw [Nat.mod_add_div]; exact hu)
    have he := upper_of_noMiss (last_bound _) ht h.1
    rw [slice_exact ha hc hs ht,Nat.mod_add_div] at he
    exact he
  rintro w hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  have hu' := (mem_Icc.mp hu).2
  have hle : u ≤ k := by omega
  by_cases h : u % 15015 ≤ mate (u % 15015)
  · exact main u hle h
  rw [vector_symm hc hle]
  apply main _ (Nat.sub_le _ _)
  have rev (v : ℕ) (hv : v ≤ k) : (k-v) % 15015 = mate (v % 15015) := by
    have hs := Nat.mod_lt v (by decide : 0 < 15015)
    have ht : v/15015 ≤ last (v % 15015) := (last_index hs).mpr
      (by rw [Nat.mod_add_div]; exact hv)
    have e := reflect_index hs ht
    rw [Nat.mod_add_div] at e
    rw [← e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mate_lt _)]
  rw [← rev (k-u) (Nat.sub_le _ _),Nat.sub_sub_self hle,rev _ hle]
  exact le_of_not_ge h

def collected (d : Proofs) (classes : List ℕ) : List ℕ :=
  classes.flatMap (fun s => (d s).map Prod.snd)

def countOK (d : Proofs) (classes : List ℕ) :=
  let cs := collected d classes
  (classes.all (fun s => decide (s < 15015 ∧ s ≤ mate s))) &&
    (cs.length == 3117) && LC02.nodupCheck cs

lemma lower_bound {a l S T q d classes} (ha : Accurate a) (hc : Compatible l S T)
    (hf : Passed a l q d 0 15015) (h : countOK d classes = true) :
    3117 ≤ (I.image (vector S T)).card := by
  simp only [countOK,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hk,hl⟩,hn⟩ := h
  let A' := (collected d classes).toFinset
  have sub (n : ℕ) (hn' : n ∈ A') : n < 4096 ∧ decode n ∈ I.image (vector S T) := by
    obtain ⟨s,hs,hp⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hn')
    obtain ⟨p,hpm,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hu,hm⟩ := of_decide_eq_true (List.all_eq_true.mp hk s hs)
    obtain ⟨hh,hb,he⟩ := decode_seat ha hc hf hu hm hpm
    exact ⟨hb,mem_image.mpr ⟨p.1,hh,he⟩⟩
  have hi : A'.image decode ⊆ I.image (vector S T) :=
    image_subset_iff.mpr (fun n hn => (sub n hn).2)
  have he : (A'.image decode).card = 3117 := by
    rw [card_image_of_injOn (fun _ hx _ hy e => decode_inj (sub _ hx).1 (sub _ hy).1 e)]
    exact (List.toFinset_card_of_nodup (LC02.nodup_ok hn)).trans hl
  exact he ▸ card_le_card hi

theorem spectrum {a l S T q d classes}
    (ha : Accurate a) (hc : Compatible l S T) (hf : Passed a l q d 0 15015)
    (hu : testUpper q = true) (hl : countOK d classes = true)
    (h0 : permitted q 0 = true) (h10 : permitted q 4061 = true) :
    let F := I.image (vector S T)
    F.card = 3117 ∧ ∅ ∈ F ∧ (∀ w ∈ F, w.card ≤ 10) ∧ (∃ w ∈ F, w.card = 10) ∧
      ∀ t : Word, ∃ w ∈ F, ∃ c ∈ F, t = (w \ c) ∪ (c \ w) := by
  intro F
  obtain ⟨hcnt,hwt⟩ := limits_ok hu
  have he := every_vector ha hc hf
  have lb : 3117 ≤ F.card := lower_bound ha hc hf hl
  have ub : ((limits q).image decode).card ≤ 3117 := card_image_le.trans hcnt.le
  have eq : F = (limits q).image decode := eq_of_subset_of_card_le he (ub.trans lb)
  have hcard : F.card = 3117 := le_antisymm ((card_le_card he).trans ub) lb
  refine ⟨hcard,?_,?_,?_,xor_cover F hcard⟩
  · rw [eq]
    exact mem_image.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr (by decide),h0⟩,by decide⟩
  · rw [eq]
    intro w hw
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
    exact hwt n hn
  · rw [eq]
    exact ⟨decode 4061,mem_image.mpr ⟨4061,mem_filter.mpr ⟨mem_range.mpr (by decide),h10⟩,rfl⟩,by decide⟩

end LP08
