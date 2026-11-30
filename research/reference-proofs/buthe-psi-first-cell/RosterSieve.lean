import RowBase

namespace ButheSieve

/-- Decode a roster as a binary tree and combine its divisor masks. An empty
subtree takes constant time. No list of trial primes is trusted. -/
def ones (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 n) 1

theorem ones_eq (n : ℕ) : ones n = 2^n-1 := by simp [ones,Nat.shiftLeft_eq]

noncomputable def draw (lo len k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun start bits => if bits.testBit 0 then combK lo len (3+2*start) else 0)
    (fun r next start bits =>
      Bool.rec
        (let s := 2^r
         (next start (bits &&& ones s)) ||| (next (start+s) (bits >>> s)))
        0 (Nat.beq bits 0)) k

private theorem draw_succ (lo len k start bits : ℕ) :
    draw lo len (k+1) start bits =
    (if bits = 0 then 0 else
      (draw lo len k start (bits &&& (2^(2^k)-1))) |||
        (draw lo len k (start+2^k) (bits >>> 2^k))) := by
  change Bool.rec (motive := fun _ => ℕ)
    ((draw lo len k start (bits &&& ones (2^k))) |||
      draw lo len k (start+2^k) (bits >>> 2^k)) 0 (Nat.beq bits 0) = _
  by_cases h : bits = 0
  · subst bits; rfl
  · have hb : Nat.beq bits 0 = false := by cases he : Nat.beq bits 0 <;> simp_all [Nat.eq_of_beq_eq_true]
    simp only [hb,ite_eq_right h]
    change (draw lo len k start (bits &&& ones (2^k))) ||| _ = _
    rw [ones_eq]

private theorem draw_spec (lo len i k start bits : ℕ) :
    (draw lo len k start bits).testBit i = true ↔
    ∃ j < 2^k, bits.testBit j = true ∧ (combK lo len (3+2*(start+j))).testBit i = true := by
  induction k generalizing bits start with
  | zero =>
    change (if bits.testBit 0 then combK lo len (3+2*start) else 0).testBit i = true ↔ _
    cases h : bits.testBit 0 <;> simp [h]
  | succ k ih =>
    by_cases hz : bits = 0
    · simp [draw_succ,hz]
    · simp only [draw_succ, ite_eq_right hz, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_and,
        Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight]
      rw [pow_succ]
      constructor
      · rintro (⟨j,hj,⟨ht,_⟩,hb⟩ | ⟨j,hj,ht,hb⟩)
        · exact ⟨j,by omega,ht,hb⟩
        · exact ⟨2^k+j,by omega,ht,by simpa only [Nat.add_assoc] using hb⟩
      · rintro ⟨j,hj,ht,hb⟩
        by_cases small : j < 2^k
        · exact Or.inl ⟨j,small,⟨ht,small⟩,hb⟩
        · refine Or.inr ⟨j-2^k,by omega,?_,?_⟩
          · simpa only [show 2^k+(j-2^k) = j by omega] using ht
          · simpa only [show start+2^k+(j-2^k) = start+j by omega] using hb

noncomputable def rowBits (lo len : ℕ) : ℕ :=
  let all := ones len
  Nat.xor all (Nat.land all (draw lo len 20 0 baseMask))

theorem rowBits_spec {lo len : ℕ} (hlo : lo % 2 = 1) (h3 : 3 ≤ lo)
    (hhi : ∀ i < len, lo+2*i ≤ 2000000000000) (i : ℕ) :
    (rowBits lo len).testBit i = true ↔ i < len ∧ (lo+2*i).Prime := by
  unfold rowBits
  rw [ones_eq]
  change ((2^len-1) ^^^ ((2^len-1) &&& draw lo len 20 0 baseMask)).testBit i = true ↔ _
  rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < len
  · have marked : (draw lo len 20 0 baseMask).testBit i = true ↔ ¬(lo+2*i).Prime := by
      rw [draw_spec]
      simp only [Nat.zero_add]
      constructor
      · rintro ⟨j,_,_,hc⟩ hp
        obtain ⟨hd,hq⟩ := (startPos_spec hlo (show (3+2*j)%2=1 by omega) i).mpr
          ((combK_testBit (by omega) hi).mp hc)
        rcases hp.eq_one_or_self_of_dvd _ hd with hh|hh
        · omega
        · nlinarith
      · intro hn
        let n := lo+2*i
        let p := n.minFac
        have hn3 : 3 ≤ n := by dsimp [n]; omega
        have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
        have hd : p ∣ n := Nat.minFac_dvd _
        have hs : p*p ≤ n := by
          simpa only [p, sq] using (Nat.minFac_sq_le_self (show 0 < n by omega) hn)
        have ho : p%2=1 := by
          rcases hp.eq_two_or_odd with he | he
          · rw [he] at hd
            dsimp [n] at hd
            omega
          · exact he
        have hb := row_factor_coverage hp ho (hs.trans (hhi i hi))
        have hindex := ((base_lookup _).mp hb).1
        have hrestore : 3+2*((p-3)/2)=p := by have := hp.two_le; omega
        refine ⟨(p-3)/2,by omega,hb,?_⟩
        rw [hrestore]
        exact (combK_testBit hp.pos hi).mpr ((startPos_spec hlo ho i).mp ⟨hd,hs⟩)
    cases he : (draw lo len 20 0 baseMask).testBit i <;> simp_all
  · simp [hi]

end ButheSieve
