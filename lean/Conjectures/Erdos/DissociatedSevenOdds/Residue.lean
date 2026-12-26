import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CountT

/-! Residue restrictions on one or two points outside a balanced-free set. -/

namespace SevenOdd

open Finset
open scoped Pointwise

variable {S X Y P A B : ZS} {r x y z d k m : ℤ}

/-- A difference of two subset sums. The common summands can be cancelled later. -/
def SubDiff (P : ZS) (d : ℤ) : Prop :=
  ∃ A ⊆ P, ∃ B ⊆ P, A.sum id - B.sum id = d

theorem SubDiff.of_mem (hx : x ∈ P) : SubDiff P x :=
  ⟨{x}, singleton_subset_iff.mpr hx, ∅, empty_subset _, by simp⟩

theorem SubDiff.neg (h : SubDiff P x) : SubDiff P (-x) := by
  obtain ⟨A, ha, B, hb, rfl⟩ := h
  exact ⟨B, hb, A, ha, (neg_sub _ _).symm⟩

private lemma erased_sum (A : ZS) (x : ℤ) :
    (A.erase x).sum id = A.sum id - (if x ∈ A then x else 0) := by
  by_cases h : x ∈ A
  · rw [sum_erase_eq_sub h, id_eq, ite_eq_left h]
  · rw [erase_eq_of_notMem h, ite_eq_right h, sub_zero]

/-- A new element preserves independence unless it is a subset-sum difference. -/
theorem independent_insert (hi : Independent P) (hn : ¬ SubDiff P x) :
    Independent (insert x P) := by
  intro A ha B hb he
  have ea := subset_insert_iff.mp ha
  have eb := subset_insert_iff.mp hb
  have align : x ∈ A ↔ x ∈ B := by
    constructor
    · intro hx
      by_contra hy
      apply hn
      refine ⟨B.erase x, eb, A.erase x, ea, ?_⟩
      rw [erased_sum, erased_sum, ite_eq_left hx, ite_eq_right hy, he]
      ring
    · intro hx
      by_contra hy
      apply hn
      refine ⟨A.erase x, ea, B.erase x, eb, ?_⟩
      rw [erased_sum, erased_sum, ite_eq_left hx, ite_eq_right hy, he]
      ring
  have eq := hi _ ea _ eb (by simp only [erased_sum, he, align])
  ext z
  by_cases hz : z = x
  · rwa [hz]
  · simpa [hz] using (show z ∈ A.erase x ↔ z ∈ B.erase x by rw [eq])

theorem SubDiff.insert_cases (h : SubDiff (insert x P) y) :
    SubDiff P y ∨ SubDiff P (y+x) ∨ SubDiff P (y-x) := by
  obtain ⟨A, ha, B, hb, he⟩ := h
  have h' : SubDiff P ((A.erase x).sum id - (B.erase x).sum id) :=
    ⟨_, subset_insert_iff.mp ha, _, subset_insert_iff.mp hb, rfl⟩
  rw [erased_sum, erased_sum] at h'
  split_ifs at h' <;> simp only [sub_zero, sub_sub_sub_cancel_right] at h'
  · exact Or.inl (by rwa [he] at h')
  · exact Or.inr (Or.inr (by convert h' using 1; omega))
  · exact Or.inr (Or.inl (by convert h' using 1; omega))
  · exact Or.inl (by rwa [he] at h')

/-- Once six independent entries have been chosen, every other entry
of a set of rank at most six must be a difference on those six. -/
theorem subDiff_six (hs : Small S 6) (hP : P ⊆ S) (hc : P.card = 6)
    (hi : Independent P) (hx : x ∈ S) : SubDiff P x := by
  by_contra hn
  have hx' : x ∉ P := fun h => hn (SubDiff.of_mem h)
  have small := hs _ (insert_subset hx hP) (independent_insert hi hn)
  rw [card_insert_of_notMem hx', hc] at small
  omega

/-- Two outsiders leave just four possible differences. -/
theorem subDiff_pair (hs : Small S 6) (hP : P ⊆ S) (hc : P.card = 5)
    (hi : Independent P) (hx : x ∈ S) (hy : y ∈ S) :
    SubDiff P x ∨ SubDiff P y ∨ SubDiff P (y+x) ∨ SubDiff P (y-x) := by
  by_cases hd : SubDiff P x
  · exact Or.inl hd
  have hx' : x ∉ P := fun h => hd (SubDiff.of_mem h)
  have hh : (insert x P).card = 6 := by rw [card_insert_of_notMem hx', hc]
  exact Or.inr (subDiff_six hs (insert_subset hx hP) hh (independent_insert hi hd) hy).insert_cases


/-- For r congruent to 1 modulo 4, its inverse modulo 16 is 2-r. -/
private lemma cancel_residue (hr : r % 4 = 1) (hm : m ∣ 16) (hd : m ∣ d*r) : m ∣ d := by
  obtain ⟨u, hu⟩ : (4 : ℤ) ∣ r-1 := by omega
  have hsq : (16 : ℤ) ∣ (r-1)^2 := ⟨u^2, by rw [hu]; ring⟩
  have h := dvd_add (dvd_mul_of_dvd_right hd (2-r))
    (dvd_mul_of_dvd_right (dvd_trans hm hsq) d)
  convert h using 1
  ring

/-- A difference of subset sums determines the cardinality difference
modulo any divisor of 16 on which P is homogeneous. -/
theorem difference_residue (hr : r % 4 = 1) (hm : m ∣ 16) (hp : residue P r m)
    (ha : A ⊆ P) (hb : B ⊆ P) (he : A.sum id - B.sum id = d) (hd : m ∣ d - k*r) :
    m ∣ (A.card : ℤ) - B.card - k := by
  have h := dvd_sub hd (dvd_sub (hp.mono ha).sum (hp.mono hb).sum)
  apply cancel_residue hr hm
  rw [← he] at h
  convert h using 1
  ring

/-- Equal sums on a short homogeneous set have equal cardinalities. -/
theorem BF.independent_of_residue (h : BF P) (hr : r % 4 = 1) (hp : residue P r m)
    (hm : m ∣ 16) (hc : (P.card : ℤ) < m) : Independent P := by
  intro A ha B hb he
  have hd := difference_residue (k := 0) hr hm hp ha hb (sub_eq_zero.mpr he) (by simp)
  apply h _ ha _ hb _ he
  have hleft := card_le_card ha
  have hright := card_le_card hb
  by_contra hne
  have hn : (A.card : ℤ) - B.card ≠ 0 := by omega
  rw [sub_zero] at hd
  rcases lt_or_gt_of_ne hn with hn | hn
  · have := Int.le_of_dvd (neg_pos.mpr hn) (dvd_neg.mpr hd)
    omega
  · have := Int.le_of_dvd hn hd
    omega

/-- On at most seven points in one odd class modulo eight, balance suffices. -/
theorem BF.independent_eight (h : BF P) (hr : r % 4 = 1) (hp : residue P r 8)
    (hc : P.card ≤ 7) : Independent P :=
  h.independent_of_residue hr hp (by decide) (by omega)

/-- With the outsiders removed, cancellation and the class modulo 16
leave a short disjoint difference and a congruence for its signed size. -/
theorem SubDiff.decompose (h : SubDiff P d) (hr : r % 4 = 1) (hp : residue P r 16)
    (hd : 16 ∣ d-k*r) :
    ∃ A ⊆ P, ∃ B ⊆ P, Disjoint A B ∧ A.card + B.card ≤ P.card ∧
      A.sum id - B.sum id = d ∧ 16 ∣ (A.card : ℤ) - B.card - k := by
  obtain ⟨A, ha, B, hb, he⟩ := h
  have ha' : A \ B ⊆ P := sdiff_subset.trans ha
  have hb' : B \ A ⊆ P := sdiff_subset.trans hb
  have hdis : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hn := card_le_card (union_subset ha' hb')
  rw [card_union_of_disjoint hdis] at hn
  have he' : (A \ B).sum id - (B \ A).sum id = d := sum_sdiff_sub_sum_sdiff.trans he
  exact ⟨_, ha', _, hb', hdis, hn, he', difference_residue hr (dvd_refl 16) hp ha' hb' he' hd⟩

/-- A short difference with nonnegative signed size k either has k positive
summands or has k+1 positive summands and one negative summand. -/
theorem SubDiff.layer {k : ℕ} (h : SubDiff P d) (hr : r % 4 = 1) (hp : residue P r 16)
    (hk : k ≤ 5) (hn : P.card ≤ k+3) (hd : 16 ∣ d-(k : ℤ)*r) :
    d ∈ sums k P ∨ d ∈ minusTwice (k+2) P := by
  obtain ⟨A, ha, B, hb, hdis, nc, he, hmod⟩ := h.decompose hr hp hd
  have hb' : B.card = 0 ∨ B.card = 1 := by omega
  rcases hb' with hz | ho
  · have ha' : A.card = k := by omega
    rw [card_eq_zero.mp hz, sum_empty, sub_zero] at he
    exact Or.inl (mem_sums.mpr ⟨A, ha, ha', he⟩)
  · obtain ⟨x,rfl⟩ := card_eq_one.mp ho
    refine Or.inr (mem_minusTwice.mpr ⟨A ∪ {x}, union_subset ha hb, ?_, x,
      mem_union_right _ (mem_singleton_self _), ?_⟩)
    · rw [card_union_of_disjoint hdis]
      omega
    · rw [sum_union hdis, sum_singleton, id_eq]
      rw [sum_singleton, id_eq] at he
      rw [← he]
      ring

theorem SubDiff.ordinary {k : ℕ} (h : SubDiff P d) (hr : r % 4 = 1)
    (hp : residue P r 16) (hk : k ≤ 5) (hn : P.card ≤ k+1)
    (hd : 16 ∣ d-(k : ℤ)*r) : d ∈ sums k P := by
  refine (h.layer hr hp hk (by omega) hd).resolve_right ?_
  rw [minusTwice_eq_empty (by omega : P.card < k+2)]
  exact notMem_empty _

/-- With five points no signed size from 6 through 10 modulo 16 occurs. -/
theorem SubDiff.impossible (h : SubDiff P d) (hr : r % 4 = 1) (hp : residue P r 16)
    (hc : P.card = 5) (hd : 16 ∣ d-k*r) (lo : 6 ≤ k) (hi : k ≤ 10) : False := by
  obtain ⟨A, _, B, _, _, nc, _, hmod⟩ := h.decompose hr hp hd
  omega

theorem SubDiff.multiple (h : SubDiff P d) (hr : r % 4 = 1) (hp : residue P r 16)
    (hc : P.card = 5) (hm : OneClass P m) (hd : 16 ∣ d) : m ∣ d := by
  obtain ⟨A, ha, B, hb, _, nc, he, hmod⟩ :=
    h.decompose (k := 0) hr hp (by simpa using hd)
  have hcard : A.card = B.card := by omega
  obtain ⟨p, hp'⟩ := card_pos.mp (show 0 < P.card by omega)
  have H := hm.residue_of_mem hp'
  have hz := dvd_sub (H.mono ha).sum (H.mono hb).sum
  rwa [hcard, sub_sub_sub_cancel_right, he] at hz

theorem SubDiff.triple (h : SubDiff P y) (hr : r % 4 = 1) (hp : residue P r 16)
    (hc : P.card ≤ 6) (hy : 16 ∣ y-(-3*r)) : -y ∈ T P :=
  mem_T.mpr (h.neg.layer (k := 3) hr hp (by decide) hc (by norm_num; omega))

theorem SubDiff.total (h : SubDiff P y) (hr : r % 4 = 1) (hp : residue P r 16)
    (hc : P.card = 5) (hy : 16 ∣ y-5*r) : P.sum id = y :=
  (mem_sums_of_card hc).mp
    (h.ordinary hr hp (by decide) (by omega) (by norm_num; omega))

/-- In the residue class -3r a single outsider forces a signed triple. -/
theorem outsiderT (hs : Small S 6) (hr : r % 4 = 1)
    (hP : P ⊆ S) (hp : residue P r 16) (hc : P.card = 6) (hb : BF P)
    (hy : y ∈ S) (hy' : 16 ∣ y-(-3*r)) : -y ∈ T P := by
  have hi := hb.independent_of_residue hr hp (dvd_refl 16) (by omega)
  exact (subDiff_six hs hP hc hi hy).triple hr hp hc.le hy'

/-- In the residue class 5r a single outsider forces an ordinary five-sum. -/
theorem outsiderFive (hs : Small S 6) (hr : r % 4 = 1)
    (hP : P ⊆ S) (hp : residue P r 16) (hc : P.card = 6) (hb : BF P)
    (hy : y ∈ S) (hy' : 16 ∣ y-5*r) : y ∈ sums 5 P := by
  have hi := hb.independent_of_residue hr hp (dvd_refl 16) (by omega)
  exact (subDiff_six hs hP hc hi hy).ordinary hr hp (by decide) hc.le (by norm_num; omega)

/-- Outsiders in the classes 9r and -3r, tested against five points. -/
theorem outsiderB (hs : Small S 6) (hr : r % 4 = 1)
    (hP : P ⊆ S) (hp : residue P r 16) (hc : P.card = 5) (hb : BF P)
    (hx : x ∈ S) (hx' : 16 ∣ x-9*r) (hy : y ∈ S) (hy' : 16 ∣ y-(-3*r)) :
    -y ∈ T P ∨ y-x ∈ V P := by
  have hi := hb.independent_of_residue hr hp (dvd_refl 16) (by omega)
  rcases subDiff_pair hs hP hc hi hx hy with h | h | h | h
  · exact (h.impossible hr hp hc hx' (by decide) (by decide)).elim
  · exact Or.inl (h.triple hr hp (by omega) hy')
  · exact (h.impossible (k := 6) hr hp hc (by omega) (by decide) (by decide)).elim
  · exact Or.inr (h.ordinary (k := 4) hr hp (by decide) hc.le (by norm_num; omega))

/-- Outsiders in the classes 9r and 5r, tested against five points. -/
theorem outsiderD (hs : Small S 6) (hr : r % 4 = 1)
    (hP : P ⊆ S) (hp : residue P r 16) (hc : P.card = 5) (hb : BF P)
    (hx : x ∈ S) (hx' : 16 ∣ x-9*r) (hy : y ∈ S) (hy' : 16 ∣ y-5*r) :
    -y-x ∈ W P ∨ x-y ∈ V P ∨ y = P.sum id := by
  have hi := hb.independent_of_residue hr hp (dvd_refl 16) (by omega)
  rcases subDiff_pair hs hP hc hi hx hy with h | h | h | h
  · exact (h.impossible hr hp hc hx' (by decide) (by decide)).elim
  · exact Or.inr (Or.inr (h.total hr hp hc hy').symm)
  · left
    rw [show -y-x = -(y+x) by ring]
    exact mem_W.mpr (h.neg.layer (k := 2) hr hp (by decide) hc.le (by norm_num; omega))
  · right
    left
    rw [← neg_sub]
    exact h.neg.ordinary (k := 4) hr hp (by decide) hc.le (by norm_num; omega)

/-- Two points lying in one of the two neighboring classes, neither
representable alone, must differ by an equal-cardinality difference. -/
private theorem neighbor_difference (hs : Small S 6) (hr : r % 4 = 1)
    (hP : P ⊆ S) (hp : residue P r 16) (hc : P.card = 5) (hb : BF P)
    (hm : OneClass P m) (hx : x ∈ S) (hy : y ∈ S)
    (hxn : ¬ SubDiff P x) (hyn : ¬ SubDiff P y)
    (h10 : 16 ∣ y+x-10*r) (h0 : 16 ∣ y-x) : m ∣ y-x := by
  have hi := hb.independent_of_residue hr hp (dvd_refl 16) (by omega)
  rcases subDiff_pair hs hP hc hi hx hy with h | h | h | h
  · exact (hxn h).elim
  · exact (hyn h).elim
  · exact (h.impossible hr hp hc h10 (by decide) (by decide)).elim
  · exact h.multiple hr hp hc hm h0

/-- Congruence passes from a class to the class of its five-sums.
A third point can avoid both exceptional totals simultaneously. -/
theorem forward (hs : Small S 6) (hr : r % 4 = 1)
    (hx : X ⊆ S) (hy : Y ⊆ S)
    (rx : residue X r 16) (ry : residue Y (5*r) 16)
    (nx : 8 ≤ X.card) (ny : 3 ≤ Y.card) (hc : OneClass X m) :
    OneClass Y m := by
  have diff : ∀ P ⊆ X, P.card = 5 → BF P → ∀ y ∈ Y, ∀ z ∈ Y,
      P.sum id ≠ y → P.sum id ≠ z → m ∣ y-z := by
    intro P hp np hb y hY z hZ ey ez
    have yy := ry _ hY
    have zz := ry _ hZ
    have rp := rx.mono hp
    exact neighbor_difference hs hr (hp.trans hx) rp np hb (hc.mono hp)
      (hy hZ) (hy hY) (fun h => ez (h.total hr rp np zz))
      (fun h => ey (h.total hr rp np yy)) (by omega) (by omega)
  intro y hY z hZ
  obtain ⟨P, hp, np, bp, ey⟩ := selectB X nx y
  obtain ⟨Q, hq, nq, bq, ez⟩ := selectB X nx z
  obtain ⟨t, ht, ht'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({P.sum id, Q.sum id} : ZS).card < Y.card from lt_of_le_of_lt card_le_two ny)
  simp only [mem_insert, mem_singleton, not_or] at ht'
  have h1 := diff P hp np bp y hY t ht ey (Ne.symm ht'.1)
  have h2 := diff Q hq nq bq z hZ t ht ez (Ne.symm ht'.2)
  simpa only [sub_sub_sub_cancel_right] using dvd_sub h1 h2

/-- Reverse congruence after discarding the possible common triples.
If all points fall into the exceptional congruence class we keep them all. -/
theorem reverse_of_commonT
    (boundT : ∀ {S L : ZS}, 9 ≤ S.card → Common 5 T S L → L.card ≤ f S.card)
    (hs : Small S 6) (hr : r % 4 = 1)
    (hx : X ⊆ S) (hy : Y ⊆ S)
    (rx : residue X r 16) (ry : residue Y (5*r) 16)
    (ny : 9 ≤ Y.card) (hc : OneClass Y m) :
    ∃ X' ⊆ X, X.card ≤ X'.card + f Y.card ∧ OneClass X' m := by
  have hr' : 5*r % 4 = 1 := by omega
  have diff : ∀ P ⊆ Y, P.card = 5 → BF P → ∀ x ∈ X, ∀ z ∈ X,
      -x ∉ T P → -z ∉ T P → m ∣ x-z := by
    intro P hp np hb x hX z hZ ex ez
    have xx := rx _ hX
    have zz := rx _ hZ
    have rp := ry.mono hp
    exact neighbor_difference hs hr' (hp.trans hy) rp np hb (hc.mono hp)
      (hx hZ) (hx hX) (fun h => ez (h.triple hr' rp (by omega) (by omega)))
      (fun h => ex (h.triple hr' rp (by omega) (by omega))) (by omega) (by omega)
  obtain ⟨y, hy'⟩ := card_pos.mp (show 0 < Y.card by omega)
  have hm := hc.residue_of_mem hy'
  let R := X.filter (fun x => m ∣ -x-3*y)
  have hR : R ⊆ X := filter_subset _ _
  have hres : residue R (-(3*y)) m := by
    intro x hx'
    have hmem := (mem_filter.mp hx').2
    convert dvd_neg.mpr hmem using 1
    ring
  rcases (X \ R).eq_empty_or_nonempty with he | hne
  · exact ⟨X, Subset.rfl, by omega, hres.oneClass.mono (sdiff_eq_empty_iff_subset.mp he)⟩
  have avoid : ∀ x ∈ X \ R, ∀ P ⊆ Y, -x ∉ T P := by
    intro x hx' P hp ht
    have e := mem_sdiff.mp hx'
    exact e.2 (mem_filter.mpr ⟨e.1, (hm.mono hp).T _ ht⟩)
  have comm : Common 5 T Y (-R) := by
    intro P hp np hb v hv
    obtain ⟨x, hx', rfl⟩ := mem_neg.mp hv
    obtain ⟨t, ht⟩ := hne
    obtain ⟨htX, htR⟩ := mem_sdiff.mp ht
    by_contra ex
    have hd := diff P hp np hb x (hR hx') t htX ex (avoid t ht P hp)
    apply htR
    refine mem_filter.mpr ⟨htX, ?_⟩
    convert dvd_add (mem_filter.mp hx').2 hd using 1
    ring
  have ub := boundT ny comm
  rw [card_neg] at ub
  have nc := card_sdiff_add_card_eq_card hR
  refine ⟨X \ R, sdiff_subset, by omega, ?_⟩
  intro x hx' z hz'
  obtain ⟨P, hp, np, hb, _⟩ := selectB Y (by omega) 0
  exact diff P hp np hb x (sdiff_subset hx') z (sdiff_subset hz')
    (avoid x hx' P hp) (avoid z hz' P hp)

end SevenOdd
