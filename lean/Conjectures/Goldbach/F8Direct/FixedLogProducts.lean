import Conjectures.Goldbach.F8Direct.FixedPointIntervals

namespace F8Direct.FixedLogProducts
open FixedPoint

def sumBounds : List Bounds → Bounds
  | [] => ⟨0,0⟩
  | b::bs => ⟨b.lo+(sumBounds bs).lo, b.hi+(sumBounds bs).hi⟩

theorem empty_log (D : Int) : Contains D (sumBounds []) (Real.log (1:ℝ)) := by
  simp [Contains,sumBounds]

theorem product_step {D : Int} {n m : Nat} {a b : Bounds}
    (hn : 0 < n) (hm : 0 < m)
    (ha : Contains D a (Real.log (n:ℝ)))
    (hb : Contains D b (Real.log (m:ℝ))) :
    Contains D ⟨a.lo+b.lo,a.hi+b.hi⟩ (Real.log ((n*m:Nat):ℝ)) := by
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  exact add_sound ha hb ⟨le_rfl,le_rfl⟩

theorem product_sound {D : Int} {ps : List (Nat × Bounds)}
    (hp : ∀ e ∈ ps, 0 < e.1 ∧ Contains D e.2 (Real.log (e.1:ℝ))) :
    0 < (ps.map Prod.fst).prod ∧
    Contains D (sumBounds (ps.map Prod.snd))
      (Real.log (((ps.map Prod.fst).prod:Nat):ℝ)) := by
  induction ps with
  | nil => exact ⟨by decide,empty_log D⟩
  | cons e ps ih =>
    have he := hp e (by simp)
    have ht := ih (fun a ha => hp a (by simp [ha]))
    constructor
    · simpa using Nat.mul_pos he.1 ht.1
    · simpa [sumBounds] using product_step he.1 ht.1 he.2 ht.2

end F8Direct.FixedLogProducts
