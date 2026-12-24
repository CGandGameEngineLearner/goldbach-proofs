import Conjectures.CenterManuscripts.PlaneHighDecision.PrincipalParts

namespace Conjectures.CenterManuscripts.PlaneHighAux

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem overlap_pow {t h : F} (ha : overlap K t h) (m : ℕ) : overlap K t (h ^ m) := by
  obtain ⟨n, h₀, h₁⟩ := ha
  refine ⟨n * m, ?_, ?_⟩
  · intro V hK ht
    rw [pow_mul, ← mul_pow]
    exact V.toSubring.pow_mem (h₀ V hK ht) _
  · intro V hK ht
    rw [pow_mul, ← inv_pow, ← mul_pow]
    exact V.toSubring.pow_mem (h₁ V hK ht) _

namespace SimplePole

variable (P : SimplePole K F)

def leading (n : ℕ) (x : F) : Prop :=
  x ∈ P.S ∧ P.limit n (x - P.h ^ (n + 1))

theorem power (n : ℕ) : P.limit n (P.h ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact P.R.one_mem
  | succ n ih => rw [pow_succ]; exact P.times_h ih

theorem bound_of_leading {n : ℕ} {x : F} (hx : P.leading n x) : P.limit (n + 1) x := by
  simpa only [sub_add_cancel] using P.plus (P.step hx.2) (P.power (n + 1))

theorem product {n m : ℕ} {x y : F} (hx : P.leading n x) (hy : P.leading m y) :
    P.leading (n + m + 1) (x * y) := by
  refine ⟨P.S.mul_mem hx.1 hy.1, ?_⟩
  have ha := P.times hx.2 (P.bound_of_leading hy)
  have hb := P.times (P.power (n + 1)) hy.2
  rw [show n + 1 + m = n + m + 1 by omega] at hb
  rw [show x * y - P.h ^ (n + m + 1 + 1) =
      (x - P.h ^ (n + 1)) * y + P.h ^ (n + 1) * (y - P.h ^ (m + 1)) by
      rw [show n + m + 1 + 1 = n + 1 + (m + 1) by omega, pow_add]
      ring]
  exact P.plus ha hb

theorem lower {n : ℕ} {x z : F} (hx : P.leading n x) (hz : P.limit (n + 1) z)
    (hs : z ∈ P.S) : ∃ c : K, z - algebraMap K F c * x ∈ P.S ∧
      P.limit n (z - algebraMap K F c * x) := by
  obtain ⟨c, hc⟩ := P.lead hz
  refine ⟨c, P.S.sub_mem hs (P.S.mul_mem (P.S.algebraMap_mem c) hx.1), ?_⟩
  have hh := P.times_base hx.2 (P.R.algebraMap_mem c)
  rw [mul_comm, mul_sub] at hh
  simpa only [sub_sub_sub_cancel_right] using P.minus hc hh

theorem simple_iff : correctable K P.t P.h ↔ ∃ x, P.leading 0 x := by
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, by rw [pow_one, ← neg_sub]; exact P.R.neg_mem hy⟩
  · rintro ⟨x, hx, hy⟩
    rw [pow_one] at hy
    exact ⟨x, hx, by rw [← neg_sub]; exact P.R.neg_mem hy⟩

theorem raised {n : ℕ} (hn : 0 < n) (c : K)
    (hc : correctable K P.t (c • P.h + P.h ^ (n + 1))) : ∃ x, P.leading n x := by
  obtain ⟨x, hx, ha⟩ := hc
  have hh : P.limit n P.h := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hm, Nat.succ_eq_add_one, add_comm, ← pow_one P.h]
    exact P.up (P.power 1) m
  have hb := P.times_base hh (P.R.algebraMap_mem c)
  rw [mul_comm, ← Algebra.smul_def] at hb
  refine ⟨x, hx, ?_⟩
  have he := P.minus hb (P.base ha n)
  rw [show x - P.h ^ (n + 1) = c • P.h - (c • P.h + P.h ^ (n + 1) - x) by abel]
  exact he

theorem pole_cases (hn : ¬obstructionCert K F) :
    (∃ x, P.leading 0 x) ∨ ∃ x y, P.leading 1 x ∧ P.leading 2 y := by
  rcases three_parts P.tr P.bound (overlap_pow P.bound 2) (overlap_pow P.bound 3) hn with
    h | ⟨c, d, hc, hd⟩
  · exact Or.inl (P.simple_iff.mp h)
  · obtain ⟨x, hx⟩ := P.raised (n := 1) (by decide) c hc
    obtain ⟨y, hy⟩ := P.raised (n := 2) (by decide) d hd
    exact Or.inr ⟨x, y, hx, hy⟩

theorem first_gap [IsAlgClosed K] (hg : ¬∃ x, P.leading 0 x)
    {z : F} (hz : z ∈ P.S) (hl : P.limit 1 z) : ∃ c : K, algebraMap K F c = z := by
  obtain ⟨c, hc⟩ := P.lead hl
  rw [pow_one] at hc
  by_cases he : c = 0
  · rw [he, map_zero, zero_mul, sub_zero] at hc
    exact constant_of_regular hc hz
  · exfalso
    apply hg
    refine ⟨algebraMap K F c⁻¹ * z, P.S.mul_mem (P.S.algebraMap_mem _) hz, ?_⟩
    have hm := P.R.mul_mem (P.R.algebraMap_mem c⁻¹) hc
    rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ he, map_one, one_mul] at hm
    rw [pow_one]
    exact hm

end SimplePole
end Conjectures.CenterManuscripts.PlaneHighAux
