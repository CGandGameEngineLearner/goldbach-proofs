module

public import EHP.AnalyticTaylorSeries

@[expose] public section
noncomputable section
open Polynomial Finset Metric Set
open scoped Topology BigOperators

namespace EHP.Certificates.SexticDeformation

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

/-- The first thirteen coefficients of a power of a series with constant
term one and linear term zero; the exponent is polynomial in s. -/
def powerCoeff (s : ℂ) (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => s*(g 2)
  | 3 => s*(g 3)
  | 4 => s*(s-1)*(g 2)^2/2 + s*(g 4)
  | 5 => s*(s-1)*(g 2)*(g 3) + s*(g 5)
  | 6 => s*(s-1)*(s-2)*(g 2)^3/6 + s*(s-1)*(g 2)*(g 4) + s*(s-1)*(g 3)^2/2 + s*(g 6)
  | 7 => s*(s-1)*(s-2)*(g 2)^2*(g 3)/2 + s*(s-1)*(g 2)*(g 5) + s*(s-1)*(g 3)*(g 4) + s*(g 7)
  | 8 => s*(s-1)*(s-2)*(s-3)*(g 2)^4/24 + s*(s-1)*(s-2)*(g 2)^2*(g 4)/2 + s*(s-1)*(s-2)*(g 2)*(g 3)^2/2 + s*(s-1)*(g 2)*(g 6) + s*(s-1)*(g 3)*(g 5) + s*(s-1)*(g 4)^2/2 + s*(g 8)
  | 9 => s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 3)/6 + s*(s-1)*(s-2)*(g 2)^2*(g 5)/2 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 4) + s*(s-1)*(g 2)*(g 7) + s*(s-1)*(s-2)*(g 3)^3/6 + s*(s-1)*(g 3)*(g 6) + s*(s-1)*(g 4)*(g 5) + s*(g 9)
  | 10 => s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^5/120 + s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 4)/6 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 3)^2/4 + s*(s-1)*(s-2)*(g 2)^2*(g 6)/2 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 5) + s*(s-1)*(s-2)*(g 2)*(g 4)^2/2 + s*(s-1)*(g 2)*(g 8) + s*(s-1)*(s-2)*(g 3)^2*(g 4)/2 + s*(s-1)*(g 3)*(g 7) + s*(s-1)*(g 4)*(g 6) + s*(s-1)*(g 5)^2/2 + s*(g 10)
  | 11 => s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^4*(g 3)/24 + s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 5)/6 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 3)*(g 4)/2 + s*(s-1)*(s-2)*(g 2)^2*(g 7)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)*(g 3)^3/6 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 6) + s*(s-1)*(s-2)*(g 2)*(g 4)*(g 5) + s*(s-1)*(g 2)*(g 9) + s*(s-1)*(s-2)*(g 3)^2*(g 5)/2 + s*(s-1)*(s-2)*(g 3)*(g 4)^2/2 + s*(s-1)*(g 3)*(g 8) + s*(s-1)*(g 4)*(g 7) + s*(s-1)*(g 5)*(g 6) + s*(g 11)
  | 12 => s*(s-1)*(s-2)*(s-3)*(s-4)*(s-5)*(g 2)^6/720 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^4*(g 4)/24 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^3*(g 3)^2/12 + s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 6)/6 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 3)*(g 5)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 4)^2/4 + s*(s-1)*(s-2)*(g 2)^2*(g 8)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)*(g 3)^2*(g 4)/2 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 7) + s*(s-1)*(s-2)*(g 2)*(g 4)*(g 6) + s*(s-1)*(s-2)*(g 2)*(g 5)^2/2 + s*(s-1)*(g 2)*(g 10) + s*(s-1)*(s-2)*(s-3)*(g 3)^4/24 + s*(s-1)*(s-2)*(g 3)^2*(g 6)/2 + s*(s-1)*(s-2)*(g 3)*(g 4)*(g 5) + s*(s-1)*(g 3)*(g 9) + s*(s-1)*(s-2)*(g 4)^3/6 + s*(s-1)*(g 4)*(g 8) + s*(s-1)*(g 5)*(g 7) + s*(s-1)*(g 6)^2/2 + s*(g 12)
  | _ => 0

private theorem powerCoeff_succ (s : ℂ) (g : ℕ → ℂ) (h0 : g 0=1) (h1 : g 1=0)
    (k : ℕ) (hk : k≤12) :
    (∑ j∈range (k+1), powerCoeff s g j * g (k-j)) = powerCoeff (s+1) g k := by
  interval_cases k <;> norm_num [sum_range_succ,powerCoeff,h0,h1] <;> ring

theorem coeff_power (G : PowerSeries ℂ) (g0 : PowerSeries.coeff 0 G=1)
    (g1 : PowerSeries.coeff 1 G=0) (m k : ℕ) (hk : k≤12) :
    PowerSeries.coeff k (G^m) = powerCoeff (m:ℂ) (fun j => PowerSeries.coeff j G) k := by
  induction m generalizing k with
  | zero => interval_cases k <;> norm_num [PowerSeries.coeff_one,powerCoeff]
  | succ m ih =>
    rw [pow_succ,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    rw [← powerCoeff_succ _ _ g0 g1 k hk]
    apply sum_congr rfl
    intro j hj
    rw [ih j (by have := mem_range.mp hj; omega)]

end EHP.Certificates.SexticDeformation
