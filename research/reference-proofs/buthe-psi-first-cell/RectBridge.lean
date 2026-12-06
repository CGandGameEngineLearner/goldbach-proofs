import RectOps
import PackedArithmetic
import SparseClosure

open Finset
namespace ButheAnchor.Seven.PackProof

private theorem sum_result {f : ℕ→ℤ} {a n : ℕ} {z : ℤ} (hit : ButheNumeric.Rect.Sum f a n z) :
    (∑ j ∈ range n,f (a+j))=z := by
  let h := fun m => ∑ k ∈ range m,f k
  have step (k : ℕ) : h (k+1)=h k+f k := sum_range_succ f k
  have eq := hit h step
  simp only [h,sum_range_add] at eq
  exact add_left_cancel eq
private theorem ioc_as_range (f : ℕ→ℤ) (n : ℕ) :
    ∑ k ∈ Ioc 0 n,f k=∑ j ∈ range n,f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Ioc_succ_top (Nat.zero_le _),sum_range_succ,ih]

private theorem rectangles (i blocks : ℕ) (ip : 0 < i) (ir : i≤R) (cap : blocks≤976) :
    (∑ j ∈ range blocks,ButheNumeric.Rect.page i j)=
    ∑ d ∈ range (blocks*1024),muValue (d+1)*((A/(d+1))/i:ℕ) := by
  induction blocks with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,Nat.succ_mul,sum_range_add,ih (by omega)]
    congr 1
    have h := signed_part (b*1024+1) 1024 i ip ir (by omega) (by dsimp [R]; omega) (by decide)
    change ((ButheNumeric.Pack.part _ _ _:ℕ):ℤ)-((ButheNumeric.Pack.part _ _ _:ℕ):ℤ) = _ 
    rw [h]
    apply sum_congr rfl
    intro j _
    rw [show b*1024+1+j=b*1024+j+1 by omega]

theorem error_from_rectangle {i : ℕ} (ip : 0 < i) (ir : i≤R) (cert : ButheNumeric.Rect.Certified i) :
    multipleError i=0 := by
  obtain ⟨K,b,s,t,cap,kv,within,area,cut,m,p,c⟩ := cert
  apply rectangular_error ip ir kv within area cut (by dsimp [R]; omega)
  have candidate (k : ℕ) : ButheNumeric.Rect.candidate i k=lookupM (A/i) i k := by
    simp only [ButheNumeric.Rect.candidate,lookupM,ButheNumeric.Fast.big_eq,ButheNumeric.Fast.small_eq]; rfl
  have left := sum_result m
  simp only [candidate,Nat.add_comm 1] at left
  have right := sum_result p
  simp only [Nat.zero_add] at right
  rw [rectangles i b ip ir cap] at right
  have small : ButheNumeric.Fast.small (b*1024)=smallValue (b*1024) :=
    (ButheNumeric.Fast.small_eq _).trans rfl
  rw [ioc_as_range,ioc_as_range,left,right]
  rw [small] at c
  exact c

theorem mixed_endpoint {c : ℕ} (upper : ∀ q, c≤q → q≤R → TrueAt q)
    (rows : ButheNumeric.Rect.Mixed 2 c) : |Chebyshev.psi (A:ℝ)-(A:ℝ)| ≤ 500000 := by
  apply anchor_from_prime_powers upper
  intro i ip ic ir hp
  have two : 2 ≤ i := by
    by_contra! h
    obtain rfl : i=1 := by omega
    exact not_isPrimePow_one hp
  rcases rows i two ic with old|rect
  · rcases old with split|e|cert
    · exact (split_excludes_power split hp).elim
    · subst i; exact discrepancy_from_row ip ir DiagPilot16384.r16384
    · exact discrepancy_from_row ip ir (certified_row cert)
  · exact error_from_rectangle ip ir rect

end ButheAnchor.Seven.PackProof
