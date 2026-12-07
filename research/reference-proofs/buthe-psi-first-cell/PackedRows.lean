import PointScore
import KnotTable

open Finset
namespace ButheAnchor.Seven

def fastScore (q : ℕ) : ℤ :=
  let k := Nat.log2 q+1
  let d := 2^k
  let m := (4096*q+d-1)/d
  let f := (281474976710656*(m*d-4096*q))/(m*d)
  let h := fastKnot m+f+f^2/562949953421312
  12*(Int.ofNat (2*q+1))*(Int.ofNat (k*195103586504545)-Int.ofNat h) -
    6755399441055744*(Int.ofNat q) + 6473924464345088

theorem fastScore_eq {q : ℕ} (hp : 0<q) : fastScore q=score q := by
  obtain ⟨hlo,hhi,_⟩ := node_geometry hp
  have h := fastKnot_eq hlo hhi
  simp only [fastScore,score,logQ,cost,frac,offset,node,denom,
    exponent,grid,unitQ] at h ⊢
  rw [h]
  rfl

def lane (w bits bias j : ℕ) : ℤ :=
  Int.ofNat ((w >>> (bits*j)) % 2^bits) - Int.ofNat bias
def decode (w bits bias start i : ℕ) : ℤ := lane w bits bias (i-start)
def splitAt (cut : ℕ) (l r : ℕ→ℤ) (i : ℕ) := if i<cut then l i else r i

def blockScore (c : ℕ → ℤ) (a n : ℕ) := ∑ j ∈ range n, c (a+j)*score (arg (a+j))
def blockError (c : ℕ → ℤ) (a n : ℕ) := ∑ j ∈ range n, (c (a+j)).natAbs*error (arg (a+j))
def HasTotals (c : ℕ→ℤ) (a n : ℕ) (v : ℤ) (e : ℕ) : Prop :=
  blockScore c a n=v ∧ blockError c a n=e

theorem totals_join {l r : ℕ→ℤ} {a n m : ℕ} {v w : ℤ} {e f : ℕ}
    (hl : HasTotals l a n v e) (hr : HasTotals r (a+n) m w f) :
    HasTotals (splitAt (a+n) l r) a (n+m) (v+w) (e+f) := by
  obtain ⟨lv,le⟩ := hl
  obtain ⟨rv,re⟩ := hr
  constructor
  · unfold blockScore at *
    rw [sum_range_add,←lv,←rv]
    apply congrArg₂ (·+·) <;> apply sum_congr rfl <;> intro i hi
    · simp [splitAt,mem_range.mp hi]
    · simp [splitAt,Nat.add_assoc]
  · unfold blockError at *
    rw [sum_range_add,←le,←re]
    apply congrArg₂ (·+·) <;> apply sum_congr rfl <;> intro i hi
    · simp [splitAt,mem_range.mp hi]
    · simp [splitAt,Nat.add_assoc]

def roll (bits bias : ℕ) : ℕ → ℕ → ℕ → ℤ → ℕ → ℤ×ℕ
  | 0,_,_,v,e => (v,e)
  | n+1,a,w,v,e =>
    let h := w % 2^bits
    let c := Int.ofNat h-Int.ofNat bias
    if h==bias then roll bits bias n (a+1) (w >>> bits) v e
    else
      let q := arg a
      roll bits bias n (a+1) (w >>> bits) (v+c*fastScore q) (e+c.natAbs*error q)

private theorem lane_succ (w bits bias j : ℕ) :
    lane (w >>> bits) bits bias j=lane w bits bias (j+1) := by
  simp only [lane, ←Nat.shiftRight_add, Nat.mul_add,Nat.mul_one,Nat.add_comm bits (bits*j)]

private theorem roll_spec (bits bias n a w : ℕ) (v : ℤ) (e : ℕ) (hb : a+n≤1999999) :
    roll bits bias n a w v e =
    (v+∑ j ∈ range n, lane w bits bias j*score (arg (a+j)),
     e+∑ j ∈ range n, (lane w bits bias j).natAbs*error (arg (a+j))) := by
  induction n generalizing a w v e with
  | zero => simp [roll]
  | succ n ih =>
    simp only [roll, sum_range_succ', Nat.add_zero]
    have hq := (arg_bounds (i:=a) (by omega)).1
    have reidx (j : ℕ) : a+1+j=a+(j+1) := by omega
    have zeroLane : lane w bits bias 0=Int.ofNat (w%2^bits)-Int.ofNat bias := by simp [lane]
    split_ifs with h
    · have eq := Nat.eq_of_beq_eq_true h
      rw [ih (a+1) (w >>> bits) v e (by omega)]
      simp [lane_succ,reidx,zeroLane,eq]
    · rw [ih _ _ _ _ (by omega)]
      simp only [lane_succ,reidx,zeroLane,fastScore_eq hq]
      congr 1 <;> abel

theorem totals_of_roll {bits bias n a w : ℕ} {v : ℤ} {e : ℕ} (hb : a+n≤1999999)
    (h : roll bits bias n a w 0 0 = (v,e)) : HasTotals (decode w bits bias a) a n v e := by
  rw [roll_spec _ _ _ _ _ _ _ hb] at h
  simpa [HasTotals,blockScore,blockError,decode,Prod.mk.injEq] using h

end ButheAnchor.Seven
