import Conjectures.TriangleLogSaving.Lp08.Blocks
import Conjectures.TriangleLogSaving.Lp08.Reverse
import Conjectures.TriangleLogSaving.Lp08.Words
import Conjectures.TriangleLogSaving.Lp01.Affine

namespace LP08

open Finset LP01

def last (s : ℕ) := (3486784401-s)/15015
def mate (s : ℕ) := (3486784401-s) % 15015

lemma reflect_index {s t : ℕ} (hs : s < 15015) (ht : t ≤ last s) :
    mate s + 15015*(last s-t) = k-(s+15015*t) := by
  unfold last at ht
  unfold mate last k
  omega

lemma last_bound (s : ℕ) : last s ≤ 262143 := by unfold last; omega

lemma mate_lt (s : ℕ) : mate s < 15015 := Nat.mod_lt _ (by decide)

lemma last_index {s t : ℕ} (hs : s < 15015) :
    t ≤ last s ↔ s+15015*t ≤ k := by unfold last k; omega

def pulse (a : Window) (s j : ℕ) : ℕ :=
  let x := j + s
  let y := x + 15015*232221 - 3486784401
  (a (x % 15015) >>> (x/15015)) ^^^ (a (y % 15015) <<< (232221-y/15015))

private lemma xor_iff {x y : Bool} : (x ^^ y) = true ↔ x ≠ y := by cases x <;> cases y <;> decide

lemma pulse_at {a : Window} (ha : Accurate a) {s t j : ℕ} (hs : s < 15015) (ht : t ≤ last s)
    (hj : j ∈ A) :
    (pulse a s j).testBit t = true ↔ (j+(s+15015*t)) % k ∈ A := by
  let x := j+s
  let y := x + 15015*232221 - 3486784401
  let m := x + 15015*t
  have hk : k = 3486784401 := rfl
  have hn := (DN03.coverA hj).1
  unfold DN03.width at hn
  have hx : x < k := by unfold x; omega
  have hm : m < k+k := by
    have := (last_index hs).mp ht
    dsimp only [m,x]
    omega
  have hy : y/15015 ≤ 232221 := by dsimp only [y]; omega
  have h1 : (a (x % 15015) >>> (x/15015)).testBit t = true ↔ m ∈ A := by
    rw [Nat.testBit_shiftRight,ha _ (Nat.mod_lt _ (by decide)),Nat.mul_add,
      ← Nat.add_assoc,Nat.mod_add_div]
    rfl
  have h2 : (a (y % 15015) <<< (232221-y/15015)).testBit t = true ↔
      k ≤ m ∧ m-k ∈ A := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,ha _ (Nat.mod_lt _ (by decide))]
    by_cases h : k ≤ m
    · have hp : t ≥ 232221-y/15015 := by unfold y; unfold m at h; omega
      have he : y % 15015 + 15015*(t-(232221-y/15015)) = m-k := by
        dsimp only [y,m] at *
        omega
      rw [he]
      exact ⟨fun hh => ⟨h,hh.2⟩,fun hh => ⟨hp,hh.2⟩⟩
    have hp : ¬ t ≥ 232221-y/15015 := by unfold y; unfold m at h; omega
    simp [h,hp]
  rw [pulse,Nat.testBit_xor,xor_iff]
  change ((a (x % 15015) >>> (x/15015)).testBit t ≠
    (a (y % 15015) <<< (232221-y/15015)).testBit t) ↔ _
  rw [← Nat.add_assoc]
  change _ ↔ m % k ∈ A
  rw [ne_eq,Bool.eq_iff_iff,h1,h2]
  by_cases h : k ≤ m
  · have hn' : m ∉ A := fun hm' => (in_range hm').not_ge h
    rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (show m-k < k by omega)]
    simp [h,hn']
  rw [Nat.mod_eq_of_lt (by omega : m < k)]
  simp [h]

def forward (a : Window) (s : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun j z => pulse a s j ^^^ z) 0

noncomputable def tally (R : Finset ℕ) (h : ℕ) :=
  (R.filter fun j => (j+h) % k ∈ A).card

lemma forward_at {a : Window} (ha : Accurate a) {s t : ℕ} (hs : s < 15015) (ht : t ≤ last s)
    {l : List ℕ} (hn : l.Nodup) (hl : l.toFinset ⊆ A) :
    (forward a s l).testBit t = true ↔ tally l.toFinset (s+15015*t) % 2 = 1 := by
  induction l with
  | nil => simp [forward,tally]
  | cons j l ih =>
    obtain ⟨hj,hn'⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,insert_subset_iff] at hl
    have hh := ih hn' hl.2
    change (pulse a s j ^^^ forward a s l).testBit t = true ↔ _
    rw [Nat.testBit_xor,xor_iff,ne_eq,Bool.eq_iff_iff,hh,pulse_at ha hs ht hl.1,
      List.toFinset_cons]
    have hn'' : j ∉ l.toFinset := by simpa
    unfold tally
    rw [filter_insert]
    split
    next h =>
      rw [card_insert_of_notMem (fun e => hn'' (mem_filter.mp e).1)]
      simp only [h,true_iff]
      omega
    next h => simp [h]

private lemma back_inv {x h : ℕ} (hx : x < k) (hh : h ≤ k) :
    ((x+h) % k + (k-h)) % k = x := by
  rw [Nat.mod_add_mod,add_assoc,Nat.add_sub_of_le hh,Nat.add_mod_right,Nat.mod_eq_of_lt hx]

lemma reading {S : Finset ℕ} (hs : S ⊆ A) {h : ℕ} (hh : h ≤ k) :
    b S h = ((edges h).card + tally S h + tally S (k-h)) % 2 := by
  rw [b_sum hs,sum_add_distrib]
  have h1 : ∑ j ∈ edges h, χ S j = tally S h := by
    have e : S.filter (fun j => (j+h) % k ∈ A) =
        (edges h).filter (fun j => j ∈ S) := by
      ext j
      simp only [edges,mem_filter]
      exact ⟨fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
    rw [tally,e,card_filter]
    rfl
  have h2 : ∑ j ∈ edges h, χ S ((j+h) % k) = tally S (k-h) := by
    unfold χ tally
    rw [← card_filter]
    apply card_bij (fun j _ => (j+h) % k)
    · intro j hj
      obtain ⟨hj,hm⟩ := mem_filter.mp hj
      have ha := (mem_filter.mp hj).1
      exact mem_filter.mpr ⟨hm,by rw [back_inv (in_range ha) hh]; exact ha⟩
    · intro i hi j hj e
      have h1 := (mem_filter.mp (mem_filter.mp hi).1).1
      have h2 := (mem_filter.mp (mem_filter.mp hj).1).1
      rw [← back_inv (in_range h1) hh, e,back_inv (in_range h2) hh]
    · intro j hj
      obtain ⟨hj,hb⟩ := mem_filter.mp hj
      have hinv := back_inv (in_range (hs hj)) (Nat.sub_le k h)
      rw [Nat.sub_sub_self hh] at hinv
      exact ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨hb,by rw [hinv]; exact hs hj⟩,
        by rw [hinv]; exact hj⟩,hinv⟩
  rw [h1,h2,add_assoc]

lemma split_tally {S T : Finset ℕ} (hd : Disjoint S T) (h : ℕ) :
    tally (S ∪ T) h = tally S h + tally T h := by
  rw [tally,tally,tally,filter_union,card_union_of_disjoint
    (hd.mono (filter_subset _ _) (filter_subset _ _))]

def lane (a : Window) (l : List ℕ) (s : ℕ) : ℕ :=
  forward a s l ^^^ backwards (forward a (mate s) l) (last s)

lemma lane_at {a : Window} (ha : Accurate a) {s t : ℕ} (hs : s < 15015) (ht : t ≤ last s)
    {l : List ℕ} {S T : Finset ℕ} (hn : l.Nodup) (hl : l.toFinset = S ∪ T)
    (he : S ∪ T ⊆ A) (hd : Disjoint S T) :
    (lane a l s).testBit t = true ↔ b S (s+15015*t) ≠ b T (s+15015*t) := by
  have eh := reflect_index hs ht
  have hu := (last_index hs).mp ht
  have ht' : last s-t ≤ last (mate s) := (last_index (mate_lt s)).mpr
    (by rw [eh]; exact Nat.sub_le _ _)
  have sub : l.toFinset ⊆ A := hl.symm ▸ he
  rw [lane,Nat.testBit_xor,backwards_at _ _ _ (last_bound _) ht,xor_iff,ne_eq,Bool.eq_iff_iff,
    forward_at ha hs ht hn sub,forward_at ha (mate_lt _) ht' hn sub,hl,eh,split_tally hd,
    split_tally hd,reading (union_subset_iff.mp he).1 hu,reading (union_subset_iff.mp he).2 hu]
  omega

end LP08
