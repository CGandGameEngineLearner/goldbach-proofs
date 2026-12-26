import Conjectures.Collatz.InverseSegmentCounts.Base.Actual
import Conjectures.Collatz.InverseSegmentCounts.Base.Mixed
import Conjectures.Collatz.FourthFibreDecay

/- The restriction at a segment boundary is necessary precisely when
some odd step occurs earlier. Identify the restricted fibre with the
all-constrained count in the mixed difference estimate. -/
namespace ISEG
open Finset Branch26

def units (k n y : ℕ) := FourthLift.fiber (fun x => x % 3 ≠ 0) k n y

theorem mem_units {k n y x : ℕ} : x ∈ units k n y ↔
    0 < x ∧ x % 3 ≠ 0 ∧ W n x = k ∧ X n x = y := FourthLift.mem

theorem unit_zero (n y : ℕ) (hy : y % 3 ≠ 0) : (units 0 n y).card = 1 := by
  have he : units 0 n y = {2^n*y} := by
    ext x
    rw [mem_units,mem_singleton]
    constructor
    · exact fun h => IEB.no_odd.mp ⟨h.2.2.2,h.2.2.1⟩
    · rintro rfl
      obtain ⟨h0,h1⟩ := IEB.no_odd.mpr (rfl : 2^n*y = 2^n*y)
      have hpos : 0 < y := by omega
      exact ⟨by positivity,MX.pow_unit n y hy,h1,h0⟩
  rw [he,card_singleton]

private theorem restricted_step (k n y : ℕ) :
    (units (k+1) n y).card =
      ∑ i ∈ range n, if MX.valid (i+1) y then
        (units k (n-(i+1)) (MX.nxt (i+1) y)).card else 0 := by
  rw [show (units (k+1) n y).card = FourthLift.size (fun x => x % 3 ≠ 0) (k+1) n y
    from rfl,FourthLift.tails]
  symm
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩
  · intro i _ j _ he
    exact Nat.succ.inj he
  · intro b hb
    obtain ⟨hp,hq⟩ := mem_Icc.mp hb
    exact ⟨b-1,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    by_cases ha : MX.valid (i+1) y
    · have hi' : FourthLift.ok k y (i+1) := by
        simp only [MX.valid,mem_insert,mem_singleton] at ha
        unfold FourthLift.ok
        omega
      rw [ite_eq_left ha,ite_eq_left hi']; rfl
    rw [ite_eq_right ha]
    split
    next hv =>
      simp only [MX.valid,mem_insert,mem_singleton] at ha
      unfold FourthLift.ok at hv
      have hk : k = 0 := by omega
      have h0 : FourthLift.D y (i+1) % 3 = 0 := by unfold FourthLift.D; omega
      rw [hk]
      symm
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,hu,hw,hx'⟩ := FourthLift.mem.mp hx
      have he : x = 2^(n-(i+1))*FourthLift.D y (i+1) := IEB.no_odd.mp ⟨hx',hw⟩
      exact hu (by rw [he,Nat.mul_mod,h0,mul_zero]; rfl)
    · rfl

theorem unit_eq (k n y : ℕ) (hy : y % 3 ≠ 0) :
    MX.F k 0 n y = (3:ℤ)^k * (units k n y).card := by
  induction k generalizing n y with
  | zero => rw [MX.F,unit_zero n y hy]; simp
  | succ k ih =>
    rw [MX.F,restricted_step,pow_succ',mul_assoc,Nat.cast_sum,mul_sum _ _ ((3:ℤ)^k)]
    apply congrArg ((3:ℤ)*·)
    refine sum_congr rfl (fun i _ => ?_)
    split
    next he =>
      have h : MX.nxt (i+1) y % 3 ≠ 0 := by
        simp only [MX.valid,mem_insert,mem_singleton] at he
        unfold MX.nxt
        omega
      exact ih _ _ h
    · simp

end ISEG
