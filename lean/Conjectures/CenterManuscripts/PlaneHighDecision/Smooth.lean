import Conjectures.CenterManuscripts.PlaneHighDecision.Model
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

namespace Conjectures.CenterManuscripts.PlaneHighAux.SimplePole

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (P : SimplePole K F)

theorem square_mem (V : ValuationSubring F) {z : F} (h : z ^ 2 ∈ V) : z ∈ V := by
  rw [← V.valuation_le_one_iff, map_pow] at h
  rw [← V.valuation_le_one_iff]
  exact le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) zero_le (by simpa using h)

theorem quotient_simple {x y : F} (hx : P.leading 1 x) (hy : P.leading 2 y)
    (c : K) (he : (y / x) ^ 2 = x + algebraMap K F c) :
    P.leading 0 (y / x) := by
  have hs := P.translate hx c
  refine ⟨?_, ?_⟩
  · change regular K P.t⁻¹ (y / x)
    intro V hK ht
    apply square_mem V
    rw [he]
    exact (show regular K P.t⁻¹ _ from hs.1) V hK ht
  · rw [pow_one]
    change regular K P.t (y / x - P.h)
    intro V hK ht
    by_cases hh : P.h ∈ V
    · have hm (n : ℕ) (z : F) (hz : P.limit n z) : z ∈ V := by
        induction n generalizing z with
        | zero => exact (show regular K P.t z from hz) V hK ht
        | succ n ih =>
          obtain ⟨w, hw, hd⟩ := hz
          have h := (show regular K P.t _ from hd) V hK ht
          simpa using V.add_mem _ _ h (V.mul_mem _ _ (ih _ hw) hh)
      apply V.toSubring.sub_mem _ hh
      apply square_mem V
      rw [he]
      exact hm _ _ (P.bound_of_leading hs)
    · have hv : 1 < V.valuation P.h :=
        lt_of_not_ge (fun h => hh ((V.valuation_le_one_iff _).mp h))
      have hd : P.limit 2 (y - x * P.h) := by
        have hb := P.times_h hx.2
        rw [sub_mul, ← pow_succ] at hb
        simpa only [sub_sub_sub_cancel_right] using P.minus hy.2 hb
      have hx0 := (P.leading_transcendental hx).ne_zero
      rw [show y / x - P.h = (y - x * P.h) / x by field_simp, ← V.valuation_le_one_iff,
        map_div₀, P.pole_value V hK ht hv hx]
      exact div_le_one_of_le₀ (P.bound_value V hK ht hv hd) zero_le

theorem double_root [CharZero K] (p q : K) (h : 4 * p ^ 3 + 27 * q ^ 2 = 0) :
    ∃ r : K, p = -3 * r ^ 2 ∧ q = 2 * r ^ 3 := by
  by_cases hp : p = 0
  · rw [hp, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add] at h
    have hq := (mul_eq_zero.mp h).resolve_left (by norm_num)
    exact ⟨0, by simp [hp], by simp [sq_eq_zero_iff.mp hq]⟩
  · refine ⟨-3 * q / (2 * p), ?_, ?_⟩
    · field_simp
      linear_combination h
    · field_simp
      linear_combination q * h

def shortCurve (p q : K) : WeierstrassCurve K := ⟨0, 0, 0, p, q⟩

theorem smooth [CharZero K] (hg : ¬∃ x, P.leading 0 x)
    {x y : F} {p q : K} (hx : P.leading 1 x) (hy : P.leading 2 y)
    (h : y ^ 2 = x ^ 3 + algebraMap K F p * x + algebraMap K F q) :
    (shortCurve p q).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have he : (shortCurve p q).Δ = -16 * (4 * p ^ 3 + 27 * q ^ 2) := by
    simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [he]
  apply mul_ne_zero (by norm_num)
  intro hd
  obtain ⟨r, hp, hq⟩ := double_root p q hd
  have hx' := P.translate hx (-r)
  have hn := (P.leading_transcendental hx').ne_zero
  apply hg
  refine ⟨_, P.quotient_simple hx' hy (3 * r) ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hn), h, hp, hq]
  simp only [map_neg, map_mul, map_pow, map_ofNat]
  ring

end Conjectures.CenterManuscripts.PlaneHighAux.SimplePole
