import Conjectures.Collatz.InverseSegmentCounts.Base.Actual

/- The affine remainder of a sparse suffix is small.  Its budget
is multiplied by four each time an odd step is used. -/
namespace IRAD
open Finset Branch26 IEB

variable {k l n m z y H r x : ℕ}

theorem block (a b x : ℕ) :
    X (a+b) x = X b (X a x) ∧ W (a+b) x = W a x + W b (X a x) := by
  induction b with
  | zero => simp [xz,wz]
  | succ b ih =>
    rw [Nat.add_succ,xs,xs,ws,ws,ih.1,ih.2]
    split <;> simp [Nat.add_assoc]

theorem wmono (x : ℕ) : Monotone (fun n => W n x) := by
  exact monotone_nat_of_le_succ fun n => by
    change W n x ≤ W (n+1) x
    rw [ws]
    split <;> omega

theorem wle (n x : ℕ) : W n x ≤ n :=
  (card_filter_le _ _).trans (card_range _).le

theorem xpos (n : ℕ) (hx : 0 < x) : 0 < X n x := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [xs,T]; split <;> omega

theorem zunit (b : ℕ) (hy : y % 3 ≠ 0) : 2^b * y % 3 ≠ 0 := by
  induction b with
  | zero => simpa
  | succ b ih => rw [pow_succ',mul_assoc];omega

theorem remainder (hw : W l x = k)
    (hs : ∀ r, 1 ≤ r → r ≤ k → k < W (l-2*r) x + r) : R l x < 2^l := by
  suffices h : ∀ i ≤ l, R i x * 4^(k-W i x) < 2^l by
    simpa [hw] using h l le_rfl
  intro i hi
  induction i with
  | zero => simp [rz]
  | succ i ih =>
    specialize ih (by omega)
    rw [rs,ws]
    split
    next h =>
      have hw' := wmono x hi
      change W (i+1) x ≤ W l x at hw'
      rw [ws,ite_eq_left h,hw] at hw'
      have hr := hs (k-W i x) (by omega) (by omega)
      have hl : i < l-2*(k-W i x) := by
        by_contra! hh
        have hm : W (l-2*(k-W i x)) x ≤ W i x := wmono x hh
        omega
      have ht : 2^i * 4^(k-W i x) ≤ 2^l := by
        rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [show k-W i x = k-(W i x+1)+1 by omega, pow_succ,
        ← Nat.mul_assoc] at ih ht
      rw [add_mul,mul_assoc]
      omega
    · exact ih

theorem freeze_tail (hj : l ≤ n) (hr : R n x < 2^l) :
    X l x = 2^(n-l) * X n x ∧ W l x = W n x := by
  induction n with
  | zero => simp [Nat.eq_zero_of_le_zero hj]
  | succ n ih =>
    by_cases h : l = n+1
    · simp [h]
    have hl : l ≤ n := by omega
    rw [rs] at hr
    have hs := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    have he : X n x % 2 ≠ 1 := by
      intro he
      rw [ite_eq_left he] at hr
      omega
    rw [ite_eq_right he] at hr
    rw [ws,ite_eq_right he,show n+1-l=n-l+1 by omega,pow_succ,mul_assoc,xs,
      show 2*T (X n x) = X n x by rw [T]; split <;> omega]
    exact ih hl hr

end IRAD
