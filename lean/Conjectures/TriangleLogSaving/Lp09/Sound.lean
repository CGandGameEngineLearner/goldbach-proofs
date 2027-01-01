import Mathlib
import Conjectures.TriangleLogSaving.Lp09.Scan
import Conjectures.TriangleLogSaving.Dn03.BoundAll

namespace LP09
open DN03

/- A successful rejection has an explicit witness in one of the three cells. -/
private theorem reject {j v : Nat} (hj : j ∈ A)
    (flag : eligible (j % 15015) v = true) : v % 262144 ≠ j / 15015 := by
  intro he
  let i := v / 262144
  let d := i / 6
  let x := cell j (i % 3)
  have hx : x ∈ col j :=
    Finset.mem_image.mpr ⟨i % 3, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩
  obtain ⟨_,_,hp,hf,_⟩ := (Finset.mem_filter.mp hj).2 x hx
  simp only [eligible,he,Nat.mod_add_div,Bool.and_eq_true,decide_eq_true_eq] at flag
  have hd : 1 < d := flag.1.1
  have h := flag.2
  change (if i % 6 < 3 then decide (d < 82990547640 - x ∧ (82990547640 - x) % d = 0)
    else decide (d ^ 3 ≤ 82990547640 ∧ x % d = 0)) = true at h
  split at h
  · obtain ⟨hl,hz⟩ := of_decide_eq_true h
    exact (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hz)).elim hd.ne' hl.ne
  · obtain ⟨hl,hz⟩ := of_decide_eq_true h
    have hm : x.minFac ≤ d := Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero hz)
    exact (not_lt_of_ge ((Nat.pow_le_pow_left hm 3).trans hl)) hf

def coord (rev : Bool) (j : Nat) := if rev then 3400251854 - j else j

private theorem oriented {j : Nat} (hj : j ∈ A) (rev : Bool) :
    (if rev then 15014 - coord rev j % 15015 else coord rev j % 15015) = j % 15015 ∧
    coord rev j / 15015 = (if rev then 226456 - j / 15015 else j / 15015) := by
  have hw : j / 15015 < 226457 := (coverA hj).1
  cases rev
  · exact ⟨rfl,rfl⟩
  · change 15014 - (3400251854 - j) % 15015 = j % 15015 ∧ (3400251854 - j) / 15015 = 226456 - j / 15015
    constructor <;> omega

private theorem live {j : Nat} (hj : j ∈ A) (rev : Bool) (l : List Nat) :
    (deletions (j % 15015) rev l).testBit (coord rev j / 15015) = false := by
  induction l with
  | nil => simp [deletions]
  | cons v vs ih =>
    rw [deletions]
    by_cases flag : eligible (j % 15015) v = true
    · have ne := reject hj flag
      simp only [flag,ite_true,Nat.testBit_or,ih,Bool.or_false]
      apply Bool.eq_false_iff.mpr
      intro he
      have hm := DN03.one_of_bit he
      rw [(oriented hj rev).2] at hm
      have hw : j / 15015 < 226457 := (coverA hj).1
      simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at flag
      have hl := flag.1.2
      split at hm <;> omega
    · simpa only [flag,Bool.false_eq_true,ite_false] using ih

theorem bits_ok {j : Nat} (hj : j ∈ A) (D : Cut) (i : Nat) (rev : Bool) :
    (bits D i rev (coord rev j % 15015)).testBit (coord rev j / 15015) = true := by
  have tab (r : Nat) : table r = allRows r := by cases r <;> rfl
  have h := readBits checkedRows hj
  have hb : (if rev then (table (j % 15015)).back else
      (table (j % 15015)).front).testBit (coord rev j / 15015) = true := by
    rw [tab,(oriented hj rev).2]
    cases rev
    · exact h.1
    · exact h.2.1
  unfold bits
  dsimp only
  rw [(oriented hj rev).1]
  split
  · exact hb
  · rw [Nat.testBit_xor,Nat.testBit_and,hb,live hj]
    rfl
/-- A route encodes a displacement and an orientation in its bottom bit. -/
theorem track_ok {j h r t i : Nat} {rev : Bool} (hj : j ∈ A) (D : Cut)
    (rep : h = r + 15015*t)
    (hr : (route i &&& 1 == 1) = rev)
    (he : (route i >>> 1) + h = coord rev j + 3753750000) :
    (track D r i).testBit t = true := by
  let u := (route i >>> 1) + r
  let z := coord rev j
  have eq : u + 15015*t = z + 3753750000 := by unfold u z; omega
  have rem : u % 15015 = z % 15015 := by omega
  have qu : u / 15015 + t = z / 15015 + 250000 := by omega
  unfold track
  dsimp only
  rw [hr]
  change (if u / 15015 < 250000 then bits D i rev (u % 15015) <<< (250000 - u / 15015)
    else bits D i rev (u % 15015) >>> (u / 15015 - 250000)).testBit t = true
  rw [rem]
  split
  · have ge : t ≥ 250000 - u / 15015 := by omega
    have sub : t - (250000 - u / 15015) = z / 15015 := by omega
    rw [Nat.testBit_shiftLeft,sub,decide_eq_true ge,Bool.true_and]
    exact bits_ok hj _ _ _
  · have add : u / 15015 - 250000 + t = z / 15015 := by omega
    rw [Nat.testBit_shiftRight,add]
    exact bits_ok hj _ _ _

theorem sweep_ok {D : Cut} {r off t z i : Nat} (fuel : Nat) (ht : t ≤ 116110)
    (hz : z.testBit i = true) (hx : (track D r (off+i)).testBit t = true) :
    (accum D r off fuel z).testBit t = true := by
  have all : full.testBit t = true := by
    have mask (n : Nat) (hn : t < n) : ((1 <<< n : Nat) - 1).testBit t = true := by
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact hn
    exact mask 116111 (by omega)
  induction fuel generalizing z with
  | zero => exact all
  | succ n ih =>
    rw [accum]
    split
    · rename_i h
      rw [beq_iff_eq.mp h] at hz
      simp at hz
    · dsimp only
      split
      · rename_i he
        rw [← beq_iff_eq.mp he, Nat.testBit_or,Bool.or_eq_true] at hz
        rw [Nat.testBit_or,Bool.or_eq_true]
        rcases hz with hz|hz
        · exact .inl (by rw [one_of_bit hz]; exact hx)
        · exact .inr (ih hz)
      · exact all

theorem lane_bit {w g i : Nat} (hi : i < 256) (hw : w.testBit (256*g+i) = true) :
    (lane w g).testBit i = true := by
  rw [lane,Nat.testBit_and,Nat.testBit_shiftRight,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    hw,decide_eq_true hi]
  rfl
private theorem adder (a b c x : Bool) (he : (c && (b && (a && x))) = false) :
    x.toNat + a.toNat + 2*b.toNat + 4*c.toNat =
      (a ^^ x).toNat + 2*(b ^^ (a && x)).toNat + 4*(c ^^ (b && (a && x))).toNat := by
  cases a <;> cases b <;> cases c <;> cases x <;> first | rfl | contradiction

theorem total_bound (D : Cut) (r t n a b c : Nat)
    (ok : (total D r n a b c).testBit t = false) :
    (∑ g ∈ Finset.range n, ((contacts D r g).testBit t).toNat) +
      (a.testBit t).toNat + 2 * (b.testBit t).toNat + 4 * (c.testBit t).toNat ≤ 7 := by
  induction n generalizing a b c with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    cases a.testBit t <;> cases b.testBit t <;> cases c.testBit t <;> decide
  | succ k ih =>
    simp only [total, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at ok
    have hi := ih _ _ _ ok.2
    simp only [Nat.testBit_xor,Nat.testBit_and] at hi
    have ha := adder _ _ _ _ ok.1
    rw [Finset.sum_range_succ]
    omega

private theorem active_bit {h r t : Nat} (hh : 1 ≤ h) (hu : h ≤ 1743392200)
    (rep : h = r + 15015*t) : (interval r).testBit t = true := by
  unfold interval
  rw [Nat.one_shiftLeft]
  split
  · cases t with
    | zero => simp_all only [beq_iff_eq]; omega
    | succ t =>
      rw [Nat.testBit_succ,pow_succ]
      have q : 1 ≤ 2 ^ ((1743392200 - r) / 15015) := Nat.one_le_two_pow
      rw [show (2 ^ ((1743392200 - r) / 15015) * 2 - 2) / 2 =
        2 ^ ((1743392200 - r) / 15015) - 1 by omega,
        Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      omega
  · rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega

theorem counted (h : Nat) (hh : h ∈ Finset.Icc 1 (k / 2)) (hv : Verified 0 15015) :
    ∃ D : Cut, (∑ g ∈ Finset.range 17,
       ((contacts D (h % 15015) g).testBit (h / 15015)).toNat) ≤ 7 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hh
  have rep : h = h % 15015 + 15015 * (h / 15015) := (Nat.mod_add_div _ _).symm
  obtain ⟨D,hd⟩ := hv _ (Nat.zero_le _) (Nat.mod_lt h (by decide))
  rw [tested,beq_iff_eq] at hd
  have ht := congrArg (fun z : Nat => z.testBit (h / 15015)) hd
  simp only [Nat.testBit_and,active_bit hl hu rep,Bool.true_and,Nat.zero_testBit] at ht
  refine ⟨D,?_⟩
  simpa using total_bound _ _ _ _ _ _ _ ht
-- Test the small-prime conditions only when the bit is absent.
def valid (p : Nat) (f : Nat → Nat) (i : Nat) (rev : Bool) (y : Nat) : Bool :=
  (List.range p).all fun a =>
    (f a).testBit i ||
    let u := (y+a) % 15015
    let v := if rev then 15014 - u else u
    !([0,1,2].all fun b => decide (cell v b % p ≠ 0))

def laneOK (g w : Nat) (rev : Bool) (y : Nat) : Bool :=
  if y + 1743392200 < 3753750000 then true else
    let i := 256*g + w % 256
    decide (route i >>> 1 = y ∧ (route i &&& 1 == 1) = rev) &&
    valid 3 val3 i rev y && valid 5 val5 i rev y && valid 7 val7 i rev y &&
    valid 11 val11 i rev y && valid 13 val13 i rev y

def nodeOK (g x u : Nat) : Bool :=
    laneOK g u false (3753750000+x) &&
    laneOK g (u >>> 8) false (3753750000+x-3486784401) &&
    laneOK g (u >>> 16) true (3753750000+3400251854-x) &&
    laneOK g (u >>> 24) true (3753750000+3400251854-x-3486784401)

private theorem valid_bit {r y j i p : Nat} {rev : Bool} {f : Nat → Nat}
    (hj : j ∈ A) (hp : p ∈ [3,5,7,11,13]) (hp0 : 0 < p) (hpw : p ∣ 15015)
    (rem : (y+r) % 15015 = coord rev j % 15015)
    (hv : valid p f i rev y = true) : (f (r % p)).testBit i = true := by
  let u := (y + r % p) % 15015
  let v := if rev then 15014-u else u
  have ueq : u ≡ coord rev j % 15015 [MOD p] := by
    rw [← rem]
    unfold u Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ hpw, Nat.mod_mod_of_dvd _ hpw, Nat.add_mod y (r % p),
      Nat.mod_mod, ← Nat.add_mod y r]
  have veq : v ≡ j % 15015 [MOD p] := by
    have hc := (oriented hj rev).1
    unfold v
    rw [← hc]
    split
    · apply Nat.ModEq.sub _ _ (Nat.ModEq.refl _) ueq
      · unfold u; omega
      · omega
    · exact ueq
  have good : ([0,1,2].all fun b => decide (cell v b % p ≠ 0)) = true := by
    rw [List.all_eq_true]
    intro b hb
    rw [decide_eq_true_eq]
    have h := (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (wheelA hj) _ hp) _ hb)).1
    have cm : cell v b ≡ cell (j % 15015) b [MOD p] :=
      ((veq.add_right _).mul_left _).add_left _
    exact ne_of_eq_of_ne cm h
  have hh := List.all_eq_true.mp hv (r % p) (List.mem_range.mpr (Nat.mod_lt _ hp0))
  change (_ || !([0,1,2].all fun b => decide (cell v b % p ≠ 0))) = true at hh
  simpa only [good,Bool.not_true,Bool.or_false] using hh

theorem lane_contact {h j g y w : Nat} {rev : Bool} (D : Cut)
    (hh : h ≤ 1743392200) (hj : j ∈ A)
    (he : y+h = coord rev j + 3753750000)
    (hok : laneOK g w rev y = true) :
    (contacts D (h % 15015) g).testBit (h / 15015) = true := by
  let r := h % 15015
  let i := 256*g + w % 256
  have rem : (y + r) % 15015 = coord rev j % 15015 := by unfold r; omega
  have hy : ¬y + 1743392200 < 3753750000 := by omega
  simp only [laneOK,ite_eq_right hy,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,a⟩,b⟩,c⟩,d⟩,e⟩ := hok
  have act : (atR r).testBit i = true := by
    simp only [atR,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨⟨⟨valid_bit hj (by decide) (by decide) (by decide) rem a,
              valid_bit hj (by decide) (by decide) (by decide) rem b⟩,
              valid_bit hj (by decide) (by decide) (by decide) rem c⟩,
              valid_bit hj (by decide) (by decide) (by decide) rem d⟩,
              valid_bit hj (by decide) (by decide) (by decide) rem e⟩
  exact sweep_ok _ (by omega) (lane_bit (Nat.mod_lt w (by decide)) act)
    (track_ok hj D (Nat.mod_add_div _ _).symm h2 (by rw [h1,he]))

def Hit (h x : Nat) : Prop :=
  ∃ j ∈ A, (x+h) % k = j ∨ (j+h) % k = x

theorem hit_contact {h x g w : Nat} (D : Cut) (hh : h ≤ 1743392200)
    (hx : x ∈ A) (he : Hit h x) (ok : nodeOK g x w = true) :
    (contacts D (h % 15015) g).testBit (h / 15015) = true := by
  obtain ⟨j,hj,he⟩ := he
  have hu : x / 15015 < 226457 := (coverA hx).1
  have hv : j / 15015 < 226457 := (coverA hj).1
  simp only [nodeOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨t1,t2⟩,t3⟩,t4⟩ := ok
  change (x+h) % 3486784401 = j ∨ (j+h) % 3486784401 = x at he
  rcases he with he|he
  · by_cases hit : x+h < 3486784401
    · exact lane_contact D hh hj (by change 3753750000+x+h = j+3753750000; omega) t1
    · exact lane_contact D hh hj (by change 3753750000+x-3486784401+h = j+3753750000; omega) t2
  · by_cases hit : j+h < 3486784401
    · refine lane_contact D hh hj ?_ t3
      change 3753750000+3400251854-x+h = 3400251854-j+3753750000
      omega
    · refine lane_contact D hh hj ?_ t4
      change 3753750000+3400251854-x-3486784401+h = 3400251854-j+3753750000
      omega

end LP09
