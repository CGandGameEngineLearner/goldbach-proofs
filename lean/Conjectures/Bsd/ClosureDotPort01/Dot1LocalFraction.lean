import Conjectures.Bsd.ClosureDotPort01.Dot1IntegralInertiaLift
import Conjectures.Bsd.ClosureDotPort01.Dot1IntegralTable
import Mathlib.RingTheory.DedekindDomain.Dvr

noncomputable section
namespace Dot1Sha.LocalFraction
open NumberField OAI.NumberTheory.RankCircuits
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} [Fact p.val.Prime]

theorem local_fraction (v : FinEmb K p)
    (hnorm : ∀ a : 𝓞 K, ‖v (a : K)‖ ≤ 1) (x : K) (hx : ‖v x‖ ≤ 1) :
    ∃ a b : 𝓞 K, x * (b : K) = (a : K) ∧ ‖v (b : K)‖ = 1 := by
  classical
  let R := 𝓞 K
  let P : Ideal R := {
    carrier := {a | ‖v (a : K)‖ < 1},
    zero_mem' := by simp, add_mem' := by
      intro a b ha hb
      change ‖v ((a+b : R) : K)‖ < 1
      change ‖v ((a : K)+(b : K))‖ < 1
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb),
    smul_mem' := by
      intro a b hb
      change ‖v ((a • b : R) : K)‖ < 1
      rw [smul_eq_mul]
      change ‖v ((a : K)*(b : K))‖ < 1
      rw [map_mul,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hnorm a)).trans_lt hb }
  have hP (a : R) : a ∈ P ↔ ‖v (a : K)‖ < 1 := Iff.rfl
  haveI : P.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro he
      have h := (hP 1).mp (he.symm ▸ (show (1:R) ∈ (⊤ : Ideal R) from by simp))
      simpa using h
    · intro a b hab
      by_contra! h
      have ha : 1 ≤ ‖v (a : K)‖ := le_of_not_gt (fun hlt => h.1 ((hP a).mpr hlt))
      have hb : 1 ≤ ‖v (b : K)‖ := le_of_not_gt (fun hlt => h.2 ((hP b).mpr hlt))
      have hc := (hP (a*b)).mp hab
      change ‖v ((a : K)*(b : K))‖ < 1 at hc
      rw [map_mul,norm_mul] at hc
      exact (not_lt_of_ge (one_le_mul_of_one_le_of_one_le ha hb)) hc
  obtain ⟨a, b, hab⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) x
  have hxb : x * (b.val : K) = (a : K) := by
    rw [← hab]; exact IsLocalization.mk'_spec K a b
  by_cases hP0 : P = ⊥
  · refine ⟨a,b.val,hxb, le_antisymm (hnorm _) ?_⟩
    by_contra! hb
    have hm := (hP b.val).mpr hb
    rw [hP0, Ideal.mem_bot] at hm
    exact (nonZeroDivisors.ne_zero b.property) hm
  · let L := Localization.AtPrime P
    letI : IsDiscreteValuationRing L := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hP0 L
    let i : R →+* L := algebraMap R L
    have hu (t : P.primeCompl) : IsUnit (algebraMap R K t.val) := by
      apply isUnit_iff_ne_zero.mpr
      intro hz
      have ht0 : t.val = 0 := Subtype.ext hz
      exact t.property (ht0.symm ▸ P.zero_mem)
    let f : L →+* K := IsLocalization.lift hu
    have hf (z : R) : f (i z) = (z : K) := IsLocalization.lift_eq hu z
    have rep (c : L) : ∃ d e : R, f c * (e : K) = (d : K) ∧ ‖v (e : K)‖ = 1 := by
      obtain ⟨d,e,rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl c
      refine ⟨d,e.val,?_, le_antisymm (hnorm _) ?_⟩
      · calc
          f (IsLocalization.mk' L d e) * (e.val : K) = (e.val : K) * f (IsLocalization.mk' L d e) := mul_comm _ _
          _ = (d : K) := ((IsLocalization.lift_mk'_spec hu d (f (IsLocalization.mk' L d e)) e).mp rfl).symm
      · exact le_of_not_gt (fun hlt => e.property ((hP e.val).mpr hlt))
    obtain ⟨c,hc|hc⟩ := ValuationRing.cond (i b.val) (i a)
    · have heq : (b.val : K) * f c = (a : K) := by
        simpa only [map_mul,hf] using congrArg f hc
      have hb0 : (b.val : K) ≠ 0 := fun h => nonZeroDivisors.ne_zero b.property (Subtype.ext h)
      have hxc : x = f c := by
        apply mul_right_cancel₀ hb0
        calc
          x * (b.val : K) = (a : K) := hxb
          _ = (b.val : K) * f c := heq.symm
          _ = f c * (b.val : K) := mul_comm ..
      rw [hxc]; exact rep c
    · have heq : (a : K) * f c = (b.val : K) := by
        simpa only [map_mul,hf] using congrArg f hc
      have hb0 : (b.val : K) ≠ 0 := fun h => nonZeroDivisors.ne_zero b.property (Subtype.ext h)
      have hunit : x * f c = 1 := by
        apply mul_right_cancel₀ hb0
        calc
          (x*f c)*(b.val:K) = (x*(b.val:K))*f c := by ring
          _ = (b.val:K) := by rw [hxb]; exact heq
          _ = 1*(b.val:K) := (one_mul _).symm
      obtain ⟨d,e,hde,he⟩ := rep c
      have hc1 : ‖v (f c)‖ ≤ 1 := by
        have h := congrArg (fun z => ‖v z‖) hde
        rw [map_mul,norm_mul,he,mul_one] at h
        exact h.trans_le (hnorm d)
      have hv1 : ‖v (f c)‖ = 1 := by
        have h := congrArg (fun z => ‖v z‖) hunit
        rw [map_mul,norm_mul,map_one,norm_one] at h
        apply le_antisymm hc1
        have hle := mul_le_of_le_one_left (norm_nonneg (v (f c))) hx
        rwa [h] at hle
      refine ⟨e,d,?_,?_⟩
      · rw [← hde,← mul_assoc,hunit,one_mul]
      · have h := congrArg (fun z => ‖v z‖) hde
        rw [map_mul,norm_mul,hv1,he,one_mul] at h
        exact h.symm

end Dot1Sha.LocalFraction
