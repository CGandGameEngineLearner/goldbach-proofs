import Conjectures.TriangleLogSaving.Jg13.PairData

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K.SweepCert
open Finset PairCert

def labels : List (List ℕ) := [[1, 11, 21, 121, 147, 170],
[2, 10, 19, 128, 140, 160],
[3, 10, 22, 95, 131, 143],
[2, 10, 18, 129, 142, 158],
[1, 11, 21, 123, 149, 174],
[3, 9, 19, 131, 136, 160],
[1, 12, 20, 124, 151, 167],
[3, 9, 21, 134, 135, 174],
[1, 12, 24, 89, 122, 150],
[2, 11, 21, 125, 148, 172],
[0, 9, 18, 120, 135, 156],
[1, 10, 19, 122, 143, 164],
[2, 11, 21, 127, 146, 173],
[0, 12, 21, 119, 151, 174],
[1, 10, 19, 124, 141, 163],
[0, 11, 19, 118, 147, 163],
[1, 9, 20, 123, 138, 166],
[1, 12, 24, 75, 121, 152],
[3, 10, 19, 132, 144, 162],
[3, 11, 18, 133, 146, 156],
[3, 12, 19, 133, 152, 163],
[2, 11, 18, 126, 147, 157],
[3, 11, 18, 134, 148, 159],
[0, 11, 19, 116, 148, 162],
[3, 12, 21, 131, 154, 171],
[0, 10, 22, 83, 120, 141],
[3, 17, 20, 107, 134, 167],
[3, 12, 21, 130, 153, 172],
[5, 12, 19, 61, 151, 160],
[3, 10, 20, 133, 140, 165],
[1, 9, 19, 121, 139, 162],
[3, 14, 21, 81, 133, 170],
[2, 12, 23, 59, 128, 152],
[0, 16, 18, 115, 118, 158],
[0, 10, 18, 116, 143, 155],
[1, 10, 18, 123, 144, 157],
[0, 16, 18, 105, 117, 159],
[0, 12, 20, 117, 153, 168],
[2, 9, 25, 93, 126, 136],
[2, 12, 24, 91, 125, 154],
[3, 10, 22, 55, 134, 142],
[2, 15, 19, 113, 126, 164],
[2, 9, 21, 128, 139, 171],
[2, 12, 19, 129, 153, 162],
[0, 10, 19, 119, 142, 161],
[0, 11, 25, 87, 117, 145],
[2, 12, 19, 47, 127, 150],
[0, 12, 20, 116, 150, 166],
[0, 9, 22, 57, 116, 136],
[3, 11, 23, 43, 130, 147],
[1, 11, 20, 122, 145, 165],
[0, 11, 25, 53, 119, 146],
[2, 10, 20, 127, 144, 167],
[0, 10, 22, 79, 117, 140],
[2, 12, 24, 85, 126, 151],
[0, 9, 22, 37, 119, 138],
[2, 9, 25, 77, 125, 135],
[0, 11, 19, 120, 149, 164],
[3, 9, 19, 130, 138, 164],
[3, 9, 22, 99, 132, 137],
[0, 9, 25, 97, 118, 139],
[2, 9, 25, 35, 129, 137],
[3, 17, 20, 69, 132, 166],
[1, 15, 18, 111, 121, 155],
[8, 10, 20, 94, 142, 166],
[3, 9, 22, 45, 133, 139],
[0, 16, 20, 67, 120, 167],
[7, 11, 18, 114, 145, 155],
[2, 16, 20, 65, 126, 165],
[0, 10, 22, 41, 118, 144],
[3, 10, 20, 51, 130, 141],
[0, 17, 21, 73, 116, 171],
[8, 9, 20, 106, 137, 168],
[1, 14, 21, 39, 122, 172],
[6, 11, 19, 112, 145, 160],
[2, 15, 18, 63, 127, 159],
[6, 12, 18, 88, 151, 155],
[2, 9, 25, 33, 127, 138],
[0, 16, 18, 86, 119, 157],
[2, 15, 19, 84, 125, 161],
[5, 12, 21, 109, 152, 173],
[1, 12, 24, 31, 123, 153],
[2, 11, 24, 49, 128, 149],
[0, 17, 21, 78, 120, 173],
[0, 17, 21, 82, 117, 170],
[3, 13, 18, 80, 130, 155],
[3, 14, 21, 71, 132, 173],
[8, 9, 20, 68, 135, 165],
[8, 9, 20, 98, 139, 169],
[7, 9, 18, 104, 137, 157],
[8, 10, 21, 54, 140, 173],
[3, 17, 20, 103, 131, 168],
[5, 12, 21, 101, 150, 170],
[2, 16, 20, 76, 128, 168],
[7, 9, 18, 92, 139, 159],
[1, 15, 19, 74, 123, 160],
[2, 11, 24, 29, 129, 145],
[6, 12, 18, 90, 153, 156],
[7, 11, 20, 52, 147, 167],
[6, 12, 18, 46, 152, 157],
[0, 17, 20, 36, 118, 169],
[7, 9, 18, 96, 138, 158],
[7, 11, 20, 64, 148, 169],
[1, 9, 23, 27, 124, 137],
[8, 10, 21, 72, 141, 174],
[4, 9, 19, 60, 135, 163],
[2, 16, 20, 34, 125, 166],
[7, 11, 20, 66, 146, 168],
[0, 17, 20, 40, 119, 165],
[6, 12, 18, 110, 154, 159],
[1, 13, 18, 38, 124, 156],
[4, 10, 21, 108, 143, 170],
[8, 9, 20, 102, 136, 167],
[5, 12, 19, 58, 154, 164],
[0, 9, 21, 44, 137, 172],
[2, 16, 20, 32, 129, 169],
[8, 9, 21, 56, 138, 170],
[8, 10, 21, 50, 144, 171],
[6, 11, 19, 48, 146, 161],
[4, 9, 21, 100, 136, 173],
[3, 13, 18, 42, 132, 158],
[8, 17, 19, 106, 107],
[8, 17, 24, 68, 69],
[2, 15, 18, 28, 128, 156],
[8, 11, 22, 94, 95],
[6, 11, 18, 62, 149, 158],
[1, 11, 21, 30, 124, 171],
[2, 17, 22, 82, 83],
[4, 10, 21, 70, 142, 172],
[6, 9, 24, 88, 89],
[0, 15, 24, 74, 75],
[7, 16, 19, 104, 105],
[7, 16, 21, 114, 115],
[1, 13, 18, 26, 122, 159],
[4, 5, 22, 60, 61],
[1, 17, 22, 78, 79],
[8, 12, 22, 98, 99],
[7, 12, 25, 96, 97],
[2, 13, 14, 80, 81],
[5, 17, 23, 58, 59],
[8, 15, 22, 54, 55],
[1, 16, 25, 76, 77],
[6, 15, 21, 112, 113],
[7, 10, 25, 92, 93],
[7, 16, 23, 64, 65],
[3, 16, 25, 86, 87],
[3, 15, 24, 84, 85],
[7, 15, 25, 52, 53],
[6, 17, 22, 36, 37],
[8, 16, 22, 56, 57],
[6, 15, 20, 110, 111],
[8, 13, 23, 42, 43],
[4, 5, 20, 108, 109],
[6, 16, 25, 34, 35],
[7, 17, 22, 40, 41],
[8, 17, 25, 72, 73],
[7, 16, 24, 66, 67],
[6, 15, 23, 62, 63],
[8, 17, 18, 102, 103],
[4, 14, 25, 70, 71],
[4, 5, 18, 100, 101],
[4, 15, 24, 28, 29],
[6, 10, 24, 90, 91],
[7, 13, 14, 38, 39],
[6, 13, 19, 46, 47],
[0, 13, 22, 44, 45],
[5, 16, 25, 32, 33],
[4, 13, 23, 26, 27],
[8, 14, 20, 50, 51],
[5, 11, 24, 30, 31],
[6, 14, 24, 48, 49]]
def candidates (x : ℕ) := labels.getD x []

abbrev Clash (S A : Finset ℕ) (e : ℕ) := clash e S A
def iso (a x i : ℕ) : Bool := decide (i < 175) && ((rb i &&& a) == 2 ^ x)

lemma iso_ok {A : List ℕ} {x i : ℕ} (h : iso (mask A) x i = true) :
    i ∈ I ∧ r i ∩ A.toFinset = {x} := by
  simp only [iso, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hi : i ∈ I := mem_range.mpr h.1
  refine ⟨hi, ?_⟩
  ext y
  have hz := congrArg (fun n : ℕ => n.testBit y = true) h.2
  simp only [Nat.testBit_and, Bool.and_eq_true, bit hi, mark, Nat.testBit_two_pow,
    decide_eq_true_eq] at hz
  rw [mem_inter, List.mem_toFinset, mem_singleton, eq_comm (a := y)]
  exact Iff.of_eq hz

lemma mask_append (a b : List ℕ) : mask (a ++ b) = mask a ||| mask b := by
  induction a with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [List.cons_append, mask, List.foldr_cons] at ih ⊢
    rw [ih, Nat.or_assoc]

def opts (a : ℕ) (xs : List ℕ) :=
  xs.flatMap fun x => (candidates x).filter (iso a x)

def hasDisjAvoid (s e : ℕ) (v : List ℕ) : Bool :=
  v.any fun i => i != e && v.any fun j => j != e && ((rb i &&& rb j &&& s) == 0)

def firstDisj (s : ℕ) (v : List ℕ) : Option (ℕ × ℕ) :=
  v.findSome? fun i => (v.find? fun j => (rb i &&& rb j &&& s) == 0).map fun j => (i, j)

def readyFast (s a : ℕ) (keep : List ℕ) : Bool :=
  let v := opts a keep
  match firstDisj s v with
  | none => false
  | some (i, j) => hasDisjAvoid s i v && hasDisjAvoid s j v

lemma readyFast_pick {s a : ℕ} {keep : List ℕ}
    (h : readyFast s a keep = true) (e : ℕ) :
    ∃ i ∈ opts a keep, ∃ j ∈ opts a keep, i ≠ e ∧ j ≠ e ∧ (rb i &&& rb j &&& s) = 0 := by
  have hav : ∀ k, hasDisjAvoid s k (opts a keep) = true →
      ∃ i ∈ opts a keep, ∃ j ∈ opts a keep, i ≠ k ∧ j ≠ k ∧ (rb i &&& rb j &&& s) = 0 := by
    intro k hk
    unfold hasDisjAvoid at hk
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hk
    rcases hk with ⟨i, hi, hne1, j, hj, hne2, hd⟩
    exact ⟨i, hi, j, hj, hne1, hne2, hd⟩
  unfold readyFast at h
  cases hf : firstDisj s (opts a keep) with
  | none => simp [hf] at h
  | some pq =>
    rcases pq with ⟨p, q⟩
    simp only [hf, Bool.and_eq_true] at h
    by_cases ep : e = p
    · subst ep; exact hav e h.1
    by_cases eq : e = q
    · subst eq; exact hav e h.2
    unfold firstDisj at hf
    obtain ⟨l1, i, l2, hsplit, hmap, _⟩ := List.findSome?_eq_some_iff.mp hf
    have hi : i ∈ opts a keep := by rw [hsplit]; simp
    obtain ⟨j, hjf, hpair⟩ := Option.map_eq_some_iff.mp hmap
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    have hj := List.mem_of_find?_eq_some hjf
    have hd0 := @List.find?_some _ (fun j : ℕ => (rb i &&& rb j &&& s) == 0) _ _ hjf
    exact ⟨i, hi, j, hj, Ne.symm ep, Ne.symm eq, eq_of_beq hd0⟩

lemma readyFast_ok {S more keep : List ℕ} {A : Finset ℕ}
    (h : readyFast (mask S) (mask (more ++ keep)) keep = true) (e : ℕ)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    Clash S.toFinset A e := by
  obtain ⟨a, ha, b, hb, hne1, hne2, hd⟩ := readyFast_pick h e
  have alone (k : ℕ) (hk : k ∈ opts (mask (more ++ keep)) keep) :
      k ∈ I ∧ (r k ∩ A).card = 1 := by
    obtain ⟨x, hx, hh⟩ := List.mem_flatMap.mp hk
    obtain ⟨hk', he⟩ := iso_ok (List.mem_filter.mp hh).2
    have sub : A ⊆ (more ++ keep).toFinset := by
      intro y hy
      exact List.mem_toFinset.mpr (List.mem_append.mpr (hi y hy))
    have eq : r k ∩ A = {x} := by
      refine Subset.antisymm ?_ ?_
      · rw [← he]
        exact inter_subset_inter Subset.rfl sub
      · have h1 : x ∈ r k ∩ (more ++ keep).toFinset := by rw [he]; simp
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1, lo _ hx⟩)
    exact ⟨hk', by rw [eq, card_singleton]⟩
  obtain ⟨hi', hiCard⟩ := alone _ ha
  obtain ⟨hj', hjCard⟩ := alone _ hb
  refine ⟨_, hi', hne1, _, hj', hne2, hiCard, hjCard, disjoint_left.mpr ?_⟩
  intro x hx hy
  have hz : (rb a &&& rb b &&& mask S).testBit x = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
      bit hi', bit hj', mark]
    exact ⟨⟨(mem_inter.mp hx).1, (mem_inter.mp hy).1⟩, List.mem_toFinset.mp (mem_inter.mp hx).2⟩
  rw [hd] at hz
  simp at hz

def exposed (s x : ℕ) := (candidates x).any (iso s x)

lemma expose {S : List ℕ} {x : ℕ} (h : exposed (mask S) x = true) :
    ∃ i ∈ I, r i ∩ S.toFinset = {x} := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
  exact ⟨i, iso_ok hi⟩

def sufMask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, m) :: _ => m

def withSuf : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs =>
    let r := withSuf xs
    (x, 2 ^ x ||| sufMask r) :: r

lemma sufMask_withSuf (l : List ℕ) : sufMask (withSuf l) = mask l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [withSuf, sufMask, ih]; rfl

def pruneFast (s : ℕ) : List (ℕ × ℕ) → List ℕ → ℕ → ℕ → Bool
  | [], keep, mKeep, lk => lk < 2 || readyFast s mKeep keep
  | (x, mm) :: xs, keep, mKeep, lk =>
    (decide (2 ≤ lk) && readyFast s (mm ||| mKeep) keep) ||
    (pruneFast s xs keep mKeep lk && pruneFast s xs (x :: keep) (2 ^ x ||| mKeep) (lk + 1))

lemma pruneFast_ok {S : List ℕ} {A : Finset ℕ} (e : ℕ) (hc : 1 < A.card)
    (more keep : List ℕ) (h : pruneFast (mask S) (withSuf more) keep (mask keep) keep.length = true)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    Clash S.toFinset A e := by
  induction more generalizing keep with
  | nil =>
    have sub : A ⊆ keep.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr ((hi x hx).resolve_left (by simp))
    have len := (card_le_card sub).trans (List.toFinset_card_le keep)
    have hs : ¬ keep.length < 2 := by omega
    have h1 : readyFast (mask S) (mask ([] ++ keep)) keep = true := by
      simpa [withSuf, pruneFast, hs] using h
    exact readyFast_ok h1 e lo hi
  | cons x xs ih =>
    have hws : withSuf (x :: xs) = (x, mask (x :: xs)) :: withSuf xs := by
      simp [withSuf, sufMask_withSuf, mask]
    rw [hws, pruneFast, Bool.or_eq_true] at h
    rcases h with cert | branches
    · have hrc := (Bool.and_eq_true_iff.mp cert).2
      rw [← mask_append] at hrc
      exact readyFast_ok hrc e lo hi
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp branches
    by_cases hx : x ∈ A
    · have hmk : 2 ^ x ||| mask keep = mask (x :: keep) := rfl
      have hlk : keep.length + 1 = (x :: keep).length := rfl
      rw [hmk, hlk] at right
      refine ih (x :: keep) right ?_ ?_
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact lo y hy
      · intro y hy
        have h' := hi y hy
        simp only [List.mem_cons] at h' ⊢
        tauto
    · refine ih keep left lo ?_
      intro y hy
      rcases hi y hy with h' | h'
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact (hx hy).elim
        · exact .inl h'
      · exact .inr h'

def zCustom : ℕ → ℕ → List ℕ
  | 0, 1 => [13, 15, 34, 47, 57, 114, 0, 6, 14, 16, 30, 35, 50, 130, 135, 4, 11]
  | 0, 3 => [10, 15, 34, 37, 114, 7, 18, 19, 22, 29, 58, 65, 165, 145, 23, 27]
  | 0, 7 => [36, 51, 66, 67, 89, 94, 98, 101, 102, 107, 131, 132, 137, 147, 154, 156, 33, 60]
  | 2, 3 => [3, 9, 12, 42, 52, 5, 18, 19, 22, 24, 29, 58, 138, 146, 1, 43, 27]
  | 3, 8 => [29, 70, 91, 90, 104, 112, 116, 117, 121, 122, 124, 136, 140, 151, 158, 168, 7, 26, 40, 59, 62, 64, 72, 87]
  | 9, 11 => [42, 58, 0, 4, 9, 12, 15, 19, 21, 22, 23, 126, 7, 10, 30, 57]
  | 10, 11 => [1, 3, 14, 29, 34, 35, 44, 52, 4, 12, 15, 23, 50, 57, 126, 124, 11]
  | 11, 12 => [0, 4, 9, 12, 19, 21, 23, 126, 6, 13, 20, 27, 37, 43, 169, 81]
  | 18, 19 => [3, 10, 19, 21, 34, 35, 11, 15, 18, 23, 30, 43, 44, 57, 58, 131, 164, 99, 20]
  | 19, 20 => [1, 5, 15, 18, 23, 43, 44, 46, 58, 6, 16, 29, 50, 70, 121, 14, 47, 52]
  | 19, 21 => [1, 5, 11, 14, 18, 20, 23, 44, 46, 57, 58, 0, 4, 9, 12, 13, 24, 27, 142, 30, 42]
  | 20, 21 => [6, 16, 29, 37, 47, 70, 7, 9, 12, 13, 42, 152, 168, 52, 27, 117]
  | 20, 22 => [64, 25, 40, 48, 53, 55, 59, 65, 69, 124, 136, 148, 154, 29, 88, 100, 108]
  | 21, 22 => [114, 2, 25, 40, 48, 55, 59, 65, 127, 135, 140, 149, 83, 84, 90, 116, 53]
  | _, _ => []

def screen (s zc : List ℕ) : Bool :=
  let ms := mask s
  let b := s.dedup
  let p := exposed ms
  let y := b.filter p
  let z := b.filter fun x => !p x
  let zo := if zc.isEmpty then z else zc
  let zs := withSuf zo
  z.all (fun x => zo.contains x) &&
  pruneFast ms zs [] 0 0 &&
  y.all fun u => pruneFast ms zs [u] (2 ^ u) 1

lemma screen_ok {s zc : List ℕ} (h : screen s zc = true) {A : Finset ℕ}
    (ha : A ⊆ s.toFinset) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, r i ∩ s.toFinset = {x} → i = e) : Clash s.toFinset A e := by
  let ms := mask s
  let p := exposed ms
  let y := s.dedup.filter p
  let z := s.dedup.filter fun x => !p x
  let zo := if zc.isEmpty then z else zc
  unfold screen at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hsubz, h0⟩, h1⟩ := h
  have hzin : ∀ x ∈ z, x ∈ zo := fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp hsubz x hx)
  let keep := fun x => decide (x ∈ A)
  let u := y.filter keep
  have hu : ∀ x ∈ u, x ∈ A ∧ exposed ms x = true := by
    simp [u, y, keep, p]
  have hle : u.toFinset.card ≤ 1 := by
    by_contra! hbig
    obtain ⟨x, y', hx, hy', hxy⟩ := one_lt_card_iff.mp hbig
    obtain ⟨ax, ex⟩ := hu x (List.mem_toFinset.mp hx)
    obtain ⟨ay, ey⟩ := hu y' (List.mem_toFinset.mp hy')
    obtain ⟨i, hi, ui⟩ := expose ex
    obtain ⟨j, hj, uj⟩ := expose ey
    rw [light _ ax _ hi ui] at ui
    rw [light _ ay _ hj uj] at uj
    exact hxy (singleton_inj.mp (ui.symm.trans uj))
  have hn : u.Nodup := (List.nodup_dedup _).filter _ |>.filter _
  have len : u.length < 2 := by rw [← List.toFinset_card_of_nodup hn]; omega
  have hall : ∀ x ∈ A, x ∈ zo ∨ x ∈ u := by
    intro x hx
    have hx' := List.mem_toFinset.mp (ha hx)
    by_cases hpx : p x = true
    · right; simp [u, y, keep, List.mem_filter, List.mem_dedup, hx, hx', hpx]
    · left; apply hzin; simp [z, List.mem_filter, List.mem_dedup, hx', hpx]
  cases hu_eq : u with
  | nil =>
    refine pruneFast_ok e hc zo [] h0 (by simp) ?_
    intro x hx; rw [hu_eq] at hall; exact hall x hx
  | cons y0 tl =>
    have htl : tl = [] := by rw [hu_eq] at len; cases tl <;> simp_all
    subst htl
    have hy0_u : y0 ∈ u := by rw [hu_eq]; exact List.mem_cons_self
    have hy0_y : y0 ∈ y := (List.mem_filter.mp hy0_u).1
    have hy0_A : y0 ∈ A := (hu y0 hy0_u).1
    have h1' := List.all_eq_true.mp h1 y0 hy0_y
    have hmk1 : mask [y0] = 2 ^ y0 := by simp [mask]
    have h1'' : pruneFast ms (withSuf zo) [y0] (mask [y0]) [y0].length = true := by rw [hmk1]; exact h1'
    refine pruneFast_ok e hc zo [y0] h1'' ?_ ?_
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hy0_A; simp at hx
    · intro x hx; rw [hu_eq] at hall; exact hall x hx

def board (p q : ℕ) := rowList p ++ rowList q
def indices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

set_option maxRecDepth 16384 in
lemma indices_ok : indices.toFinset = parents ∧ parents ⊆ I := by decide +kernel

def safeRow (p : ℕ) : Bool :=
  indices.all fun q => decide (q < p) || screen (board p q) (zCustom p q)

lemma safe_ok {p q : ℕ} (hp : p ∈ parents) (hq : q ∈ parents) (hle : p ≤ q)
    (h : safeRow p = true) (A : Finset ℕ) (ha : A ⊆ r p ∪ r q) (hc : 1 < A.card)
    (e : ℕ) (ne : ∀ x ∈ A, ∀ i ∈ I, i ≠ e → r i ∩ (r p ∪ r q) ≠ {x}) : clash e (r p ∪ r q) A := by
  have mem : q ∈ indices := List.mem_toFinset.mp (indices_ok.1.symm ▸ hq)
  have hs := List.all_eq_true.mp h q mem
  simp only [not_lt.mpr hle, decide_false, Bool.false_or] at hs
  have eq : (board p q).toFinset = r p ∪ r q := by
    rw [board, List.toFinset_append, (tableOk p (indices_ok.2 hp)).1,
        (tableOk q (indices_ok.2 hq)).1]
  rw [← eq] at ha ne ⊢
  exact screen_ok hs ha hc e (fun x hx i hi he => Classical.byContradiction fun h => ne x hx i hi h he)

lemma sweep_all (h : ∀ p ∈ parents, safeRow p = true) : sweepOK := by
  intro p hp q hq A ha hc e ne
  rcases le_total p q with hle | hle
  · exact safe_ok hp hq hle (h p hp) A ha hc e ne
  · rw [union_comm] at ha ne ⊢
    exact safe_ok hq hp hle (h q hq) A ha hc e ne

end JG13K.SweepCert
