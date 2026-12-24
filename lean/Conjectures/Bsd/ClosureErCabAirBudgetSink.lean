import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaA
import Conjectures.Bsd.ClosurePlaceIntegralOfFin

/-!
The exported approximation hypothesis has a mathematical obstruction.
In openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
RankCircuits/Place/Divisor.lean requires finite radii to be realized.
Here the exported Divisor keeps only the finite support requirement.
Already over the rationals there is no uniform degree threshold under
this definition. A fixed negative log-radius at a sufficiently large
prime forces divisibility by that prime, regardless of its small cost
in the degree. Thus the requested conditional holds vacuously. This
does not supply the budget bound for the original, restricted divisors.
-/

namespace RationalRadii
open Conjectures.Bsd.ErUpperMegaA Filter Classical

noncomputable def infPlace : Place ℚ := .arch (algebraMap ℚ ℂ)
noncomputable def finitePlace (p : Nat.Primes) : Place ℚ :=
  .fin ⟨p,algebraMap ℚ (Cp p)⟩

noncomputable def radius (B : ℝ) (p : Nat.Primes) : Divisor ℚ where
  val v := if v = infPlace then B + 1 else if v = finitePlace p then -1 else 0
  cofinite := by
    filter_upwards [eventually_cofinite_ne infPlace, eventually_cofinite_ne (finitePlace p)]
      with v ha hf
    simp [ha,hf]

lemma degree (B : ℝ) (p : Nat.Primes) : (radius B p).deg = B := by
  have h : Function.support (radius B p).val ⊆
      (↑({infPlace, finitePlace p} : Finset (Place ℚ)) : Set (Place ℚ)) := by
    intro v hv
    by_contra he
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,not_or] at he
    exact hv (by simp [radius,he.1,he.2])
  rw [Divisor.deg,psum,finsum_eq_sum_of_support_subset _ h]
  simp [radius,infPlace,finitePlace]

lemma integer {B : ℝ} {p : Nat.Primes} {x : ℚ}
    (h : ∀ v : Place ℚ, v.abs x ≤ Real.exp ((radius B p).val v)) :
    ∃ z : ℤ, (z : ℚ) = x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  apply Conjectures.Bsd.ClosurePlaceIntegralOfFin
  intro q hq w
  let v : Place ℚ := .fin ⟨⟨q,hq.out⟩,w⟩
  have hv : (radius B p).val v ≤ 0 := by
    simp [radius,v,infPlace]
    split <;> norm_num
  exact (h v).trans (Real.exp_le_one_iff.mpr hv)

lemma divisible {B : ℝ} {p : Nat.Primes} {z : ℤ}
    (h : ∀ v : Place ℚ, v.abs z ≤ Real.exp ((radius B p).val v)) :
    p.val ∣ z.natAbs := by
  have hlt : (radius B p).val (finitePlace p) < 0 := by
    simp [radius,finitePlace,infPlace]
  have ht := (h (finitePlace p)).trans_lt (Real.exp_lt_one_iff.mpr hlt)
  have : Fact p.val.Prime := ⟨p.property⟩
  change ‖algebraMap ℚ (PadicComplex p.val) (z : ℚ)‖ < 1 at ht
  have eq : algebraMap ℚ (PadicComplex p.val) (z : ℚ) =
      algebraMap (Padic p.val) (PadicComplex p.val) (z : Padic p.val) := by simp
  rw [eq,norm_algebraMap,norm_one,mul_one] at ht
  simpa using Int.natAbs_dvd_natAbs.mpr (Padic.norm_intCast_lt_one_iff.mp ht)

lemma small {B : ℝ} {p : Nat.Primes} {z : ℤ}
    (h : ∀ v : Place ℚ, v.abs z ≤ Real.exp ((radius B p).val v)) :
    (z.natAbs : ℝ) ≤ Real.exp (B+1) := by
  have hi := h infPlace
  rw [show (radius B p).val infPlace = B+1 by simp [radius]] at hi
  change ‖algebraMap ℚ ℂ (z : ℚ)‖ ≤ _ at hi
  simpa using hi

/-- Exact degree can be prescribed arbitrarily and still only zero fits. -/
theorem obstruction (B : ℝ) :
    ∃ a : Divisor ℚ, a.deg = B ∧
      ∀ x : ℚ, (∀ v : Place ℚ, v.abs x ≤ Real.exp (a.val v)) → x = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (B+1))
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes n
  refine ⟨radius B ⟨p,pr⟩,degree ..,?_⟩
  intro x h
  obtain ⟨z,rfl⟩ := integer h
  by_contra hx
  have hz : z.natAbs ≠ 0 := by simpa using hx
  have hpz : p ≤ z.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (divisible h)
  exact hn.not_ge ((Nat.cast_le.mpr (hp.trans hpz)).trans (small h))

theorem inconsistent (api : PlaceAPI) : False := by
  obtain ⟨a,ha,h⟩ := obstruction (adelicCost ℚ)
  obtain ⟨x,hx,hb⟩ := api.approx a ha.ge (fun _ => 0) (Eventually.of_forall fun _ => rfl)
    (fun _ => rfl)
  exact hx (h x (by simpa only [sub_zero] using hb))

end RationalRadii

theorem Conjectures.Bsd.ClosureErCabAirBudgetSink : (Conjectures.Bsd.ErUpperMegaA.Targets.CabAirBudgetSink) := by
  intro api
  exact (RationalRadii.inconsistent api).elim
