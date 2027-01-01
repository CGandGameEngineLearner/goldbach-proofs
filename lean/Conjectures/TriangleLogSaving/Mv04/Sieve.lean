import Conjectures.TriangleLogSaving.Mv04.SieveScale

open Finset Filter
open scoped Classical
noncomputable section
namespace MVFour
open Sieve ErdosStraus.PrimeEstimates.Mertens

theorem sieve : SieveBound := by
  filter_upwards [eventually_ge_atTop 1, Outer.scales, divisor_loss,
    Outer.par_top.eventually_ge_atTop 128, Outer.par_top.eventually prime_growth]
    with n hn hs hloss hr hg
  intro he r
  let z := Outer.radius r
  let S := primes n z
  have h1 : 1 ≤ r := hs.1
  have h2 : 2 ≤ r := le_trans (by decide : 2 ≤ 128) hr
  have h3 : 1 ≤ z := le_trans (by decide : 1 ≤ 2) (Outer.radius_two h1)
  have hv : Valid n S := primes_valid n z
  have hlo := (Outer.par_bounds (zero_le_one.trans hs.2.1) h1).1
  have hreserve := reserve_le hn hr hlo
  have hz : z^3 ≤ n := radius_small h1 hreserve
  refine ⟨mass n S,(n:ℝ) * main S,fun q _ => mass_nn hv q,
    fun _ hq => major hq hz hloss,mul_nonneg (Nat.cast_nonneg _) (main_pos hv).le,
    main_bound hn h1 he hloss,?_⟩
  intro m hm hmn
  have hp : S ⊆ primesUpTo z := primes_sub n z
  apply (finite_bound hv hm h3 (fun _ h => (mem_primesUpTo.mp (hp h)).2) (10*r)).trans
  apply (add_le_add le_rfl (boundary_le hreserve hm hmn)).trans
  exact error_reduce h2 (by positivity) (hg S hp)

end MVFour
