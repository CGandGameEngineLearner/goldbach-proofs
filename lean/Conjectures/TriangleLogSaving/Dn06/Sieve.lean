import Conjectures.TriangleLogSaving.Dn06.Base

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

def bad (j c : ℕ) : Bool :=
  if c = 0 then decide (N ≤ 2 * cell j 2)
  else
    let x := cell j (c % 3)
    let d := c / 6
    if c % 6 < 3 then decide (1 < d ∧ d < N-x ∧ (N-x) % d = 0)
    else decide (1 < d ∧ d < 4363 ∧ x % d = 0 ∧ d ^ 3 ≤ N)

lemma genuine {j : ℕ} (hj : j ∈ A) (c : ℕ) : bad j c ≠ true := by
  have ok (i : ℕ) (hi : i < 3) :=
    (mem_filter.mp hj).2 (cell j i) (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  by_cases hc : c = 0
  · rw [bad, ite_eq_left hc]
    exact fun h => (not_le.mpr (ok 2 (by decide)).2.1) (of_decide_eq_true h)
  simp only [bad,ite_eq_right hc,ne_eq]
  split
  · intro h
    obtain ⟨_,_,hd⟩ := of_decide_eq_true h
    have hp := (ok (c % 3) (Nat.mod_lt _ (by decide))).2.2.1
    have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hd)
    omega
  · intro h
    obtain ⟨hl,_,hd,hu⟩ := of_decide_eq_true h
    have he := Nat.minFac_le_of_dvd hl (Nat.dvd_of_mod_eq_zero hd)
    exact (not_le.mpr (ok (c % 3) (Nat.mod_lt _ (by decide))).2.2.2.1)
      ((Nat.pow_le_pow_left he 3).trans hu)

def front (R : Rows) (r : ℕ) := (R r).front

def plausible (R : Rows) (j : ℕ) : Bool :=
  (word false).testBit (j % 15015) && (front R (j % 15015)).testBit (j/15015)

abbrev RowsOK (R : Rows) := GoodBlock lowOK 0 15015 R

lemma plausible_of {R : Rows} (htab : RowsOK R) {j : ℕ} (hj : j ∈ A) : plausible R j = true :=
  by rw [plausible, Bool.and_eq_true]; exact ⟨(onWord (Nat.mod_lt _ (by decide)) (wheelA hj)).1, (readBits htab hj).1⟩

def watch (d m : ℕ) := ((d*(2*m+1)-20747636911)/2) % k

def testRow (R : Rows) (d : ℕ) (keys : List ℕ) (errs : List (ℕ × ℕ)) (m : ℕ) : Bool :=
  let x := watch d m
  !(plausible R x) || keys.contains x || errs.any fun z => z.1 == x && bad x z.2

def mlo (d : ℕ) := 20747636911/d/2
def mhi (d : ℕ) := 41495273819/d/2 + 1

def swept (R : Rows) (d : ℕ) (keys : List ℕ) (errs : List (ℕ × ℕ)) : Bool :=
  (List.range' (mlo d) (mhi d - mlo d)).all (testRow R d keys errs)

def hits (d : ℕ) (keys : List ℕ) : Prop :=
  ∀ j ∈ A, ∀ i < 3, d ∣ cell j i → j ∈ keys

lemma sweep_ok {R : Rows} (htab : RowsOK R) {d : ℕ} {keys : List ℕ} {errs : List (ℕ × ℕ)}
    (hd : 0 < d) (h : swept R d keys errs = true) : hits d keys := by
  intro j hj i hi hdiv
  obtain ⟨t,ht⟩ := hdiv
  have hk : j < k := mem_range.mp (mem_filter.mp hj).1
  have htodd : t % 2 = 1 := by
    by_contra hn
    have he : t = 2*(t/2) := by omega
    have hh : cell j i = 2*(d*(t/2)) := by
      calc
        _ = d*t := ht
        _ = d*(2*(t/2)) := congrArg (d*·) he
        _ = _ := by ring
    change 20747636911 + 2*(j+k*i) = _ at hh
    omega
  have ht' : watch d (t/2) = j := by
    rw [watch, show 2*(t/2)+1 = t by omega, ← ht]
    change ((20747636911+2*(j+k*i)-20747636911)/2) % k = j
    rw [show (20747636911+2*(j+k*i)-20747636911)/2 = j+k*i by omega,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  have hu := ((mem_filter.mp hj).2 _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)).2.1
  change 2 * cell j i < 82990547640 at hu
  have hlow : 20747636911 ≤ cell j i := Nat.le_add_right _ _
  have h1 := Nat.div_le_div_right (c := d) hlow
  have h2 := Nat.div_le_div_right (c := d) (show cell j i ≤ 41495273819 by omega)
  rw [ht, Nat.mul_div_cancel_left _ hd] at h1 h2
  have h3 : t/2 ∈ List.range' (mlo d) (mhi d - mlo d) :=
    List.mem_range'_1.mpr (by unfold mlo mhi; omega)
  have h4 := List.all_eq_true.mp h _ h3
  simp only [testRow, ht', plausible_of htab hj, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, List.contains_iff_mem,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h4
  rcases h4 with h4 | ⟨z,_,_,hz⟩
  · exact h4
  · exact (genuine hj z.2 hz).elim
def possible (R : Rows) (s i : ℕ) :=
  front R i &&& (front R ((s+i) % 15015) >>> ((s+i)/15015))

lemma possible_ok {R : Rows} (htab : RowsOK R) {x s : ℕ}
    (hx : x ∈ A) (hy : x+s ∈ A) :
    (DN03.active false false s s).testBit (x % 15015) = true ∧
    (possible R s (x % 15015)).testBit (x/15015) = true := by
  obtain ⟨w,t⟩ := Bool.and_eq_true_iff.mp (plausible_of htab hx)
  obtain ⟨v,u⟩ := Bool.and_eq_true_iff.mp (plausible_of htab hy)
  have h : (spread false >>> (s % 15015)).testBit (x % 15015) = true := by
    rw [Nat.testBit_shiftRight,spread,Nat.testBit_or,Bool.or_eq_true]
    by_cases he : s % 15015 + x % 15015 < 15015
    · left
      rwa [show s % 15015 + x % 15015 = (x+s) % 15015 by omega]
    · right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        show s % 15015 + x % 15015 - 15015 = (x+s) % 15015 by omega]
      exact ⟨by omega,v⟩
  constructor
  · rw [DN03.active,Nat.testBit_and,Nat.testBit_and,w,h]
    rfl
  · rw [possible,Nat.testBit_and,Nat.testBit_shiftRight,
        show (s+x % 15015) % 15015 = (x+s) % 15015 by omega,
        show (s+x % 15015)/15015+x/15015 = (x+s)/15015 by omega, Bool.and_eq_true]
    exact ⟨t,u⟩

def clearPair (s a e : ℕ) (wr : Bool) (x c : ℕ) : Bool :=
  if c = 0 then
    let z := if wr then x+s else x
    z == a || z == e
  else if c % 2 = 1 then bad x ((c-1)/2) else bad (x+s) ((c-2)/2)

def coverRow (s a e : ℕ) (wr : Bool) (i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (x,c)::ys =>
    let r := coverRow s a e wr i ys
    if x % 15015 == i && clearPair s a e wr x c then (1 <<< (x/15015)) ||| r else r

lemma cover_ok {s a e : ℕ} {wr : Bool} {x : ℕ} (hx : x ∈ A) (hy : x+s ∈ A)
    (xs : List (ℕ × ℕ))
    (h : (coverRow s a e wr (x % 15015) xs).testBit (x/15015) = true) :
    (if wr then x+s else x) = a ∨ (if wr then x+s else x) = e := by
  induction xs with
  | nil => simp [coverRow] at h
  | cons z ys ih =>
    obtain ⟨y,c⟩ := z
    simp only [coverRow] at h
    split at h
    · rename_i hg
      rw [Bool.and_eq_true,beq_iff_eq] at hg
      rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with h|h
      · obtain ⟨hm,hc⟩ := hg
        have : y = x := by omega
        subst y
        unfold clearPair at hc
        split at hc
        · simpa only [Bool.or_eq_true,beq_iff_eq] using hc
        · split at hc
          · exact (genuine hx _ hc).elim
          · exact (genuine hy _ hc).elim
      · exact ih h
    · exact ih h

def screen (R : Rows) (s a e : ℕ) (wr : Bool) (xs : List (ℕ × ℕ)) : Bool :=
  eachRow (fun i =>
    let z := possible R s i
    z == 0 || z &&& coverRow s a e wr i xs == z)
    1500 (DN03.active false false s s)

lemma screen_ok {R : Rows} (htab : RowsOK R) {s a e : ℕ} {wr : Bool}
    {xs : List (ℕ × ℕ)} (h : screen R s a e wr xs = true)
    {x : ℕ} (hx : x ∈ A) (hy : x+s ∈ A) :
    (if wr then x+s else x) = a ∨ (if wr then x+s else x) = e := by
  obtain ⟨hm,hn⟩ := possible_ok htab hx hy
  have hv := eachRow_sound h hm
  simp only [Bool.or_eq_true,beq_iff_eq] at hv
  rcases hv with hv|hv
  · simp [hv] at hn
  · apply cover_ok hx hy xs
    have q := congrArg (fun v : ℕ => v.testBit (x/15015)) hv
    simpa only [Nat.testBit_and,hn,Bool.true_and] using q

def restricted (h a e : ℕ) := ∀ x y, links h x y → x = a ∨ x = e

lemma certify {R : Rows} (htab : RowsOK R) {h a e : ℕ} (hh : h < k)
    {xs ys : List (ℕ × ℕ)} (h₀ : screen R h a e false xs = true)
    (h₁ : screen R (k-h) a e true ys = true) : restricted h a e := by
  rintro x y ⟨hx,hy,rfl⟩
  have hxk := mem_range.mp (mem_filter.mp hx).1
  by_cases ht : x+h < k
  · rw [Nat.mod_eq_of_lt ht] at hy
    exact screen_ok htab h₀ hx hy
  · have he : (x+h) % k + (k-h) = x := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (show x+h-k < k by omega)]
      omega
    have hb := screen_ok htab h₁ hy (by rwa [he])
    simpa only [↓reduceIte,he] using hb

end JDN
end
