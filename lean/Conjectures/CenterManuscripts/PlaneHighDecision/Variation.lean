import Conjectures.CenterManuscripts.PlaneHighDecision.Rows

namespace Conjectures.CenterManuscripts.PlaneHighAux.Code

open Polynomial WeierstrassCurve

noncomputable def diff (r : FracData Ground) (u w t : Ground) :=
  (r.p.eval w + r.q.eval w * t) * r.d.eval u - r.p.eval u * r.d.eval w

theorem diff_iff (r : FracData Ground) {u : Ground} (hu : r.d.eval u ≠ 0) :
    r.varying ↔ ∃ w t, diff r u w t ≠ 0 := by
  have hd : r.d ≠ 0 := by intro e; simp [e] at hu
  constructor
  · intro hv
    by_contra hn
    push Not at hn
    apply (r.fixed_iff hd).mpr _ hv
    have he (w : Ground) : r.p.eval w * r.d.eval u = r.p.eval u * r.d.eval w := by
      simpa [diff, sub_eq_zero] using hn w 0
    refine ⟨r.p.eval u / r.d.eval u, Polynomial.funext fun w => ?_,
      Polynomial.funext fun w => ?_⟩
    · rw [eval_mul, eval_C, div_mul_eq_mul_div, eq_div_iff hu, he]
    · rw [eval_zero]
      apply mul_right_cancel₀ hu
      have h := hn w 1
      simp only [diff, mul_one, add_mul, he] at h
      linear_combination h
  · rintro ⟨w, t, hw⟩
    by_contra hn
    obtain ⟨c, hp, hq⟩ := (r.fixed_iff hd).mp hn
    apply hw
    simp only [diff, hp, hq, eval_mul, eval_C, eval_zero]
    ring

noncomputable def testVal (r s : FracData Ground) (a b u v w t z : Ground) :=
  (4 * a ^ 3 + 27 * b ^ 2) * r.d.eval u * s.d.eval v *
    (diff r u w t + z * diff s v w t)

def regular (a b : Ground) (r s : FracData Ground) :=
  (curve a b).Δ ≠ 0 ∧ r.d ≠ 0 ∧ s.d ≠ 0 ∧ (r.varying ∨ s.varying)

theorem delta_short (a b : Ground) : (curve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [curve, SimplePole.shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem test_iff (a b : Ground) (r s : FracData Ground) :
    regular a b r s ↔ ∃ u v w t z, testVal r s a b u v w t z ≠ 0 := by
  have h (p : Ground[X]) (hp : p ≠ 0) : ∃ u, p.eval u ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hp (Polynomial.funext fun i => by rw [eval_zero, hn])
  rw [regular, delta_short, mul_ne_zero_iff, and_iff_right (by norm_num : (-16 : Ground) ≠ 0)]
  constructor
  · rintro ⟨he, hr, hs, hv⟩
    obtain ⟨u, hu⟩ := h _ hr
    obtain ⟨v, hv'⟩ := h _ hs
    refine ⟨u, v, ?_⟩
    have hd := mul_ne_zero (mul_ne_zero he hu) hv'
    rcases hv with hv | hv
    · obtain ⟨w, t, ht⟩ := (diff_iff r hu).mp hv
      exact ⟨w, t, 0, mul_ne_zero hd (by simpa using ht)⟩
    · obtain ⟨w, t, ht⟩ := (diff_iff s hv').mp hv
      by_cases hz : diff r u w t = 0
      · exact ⟨w, t, 1, mul_ne_zero hd (by simpa [hz] using ht)⟩
      · exact ⟨w, t, 0, mul_ne_zero hd (by simpa using hz)⟩
  · rintro ⟨u, v, w, t, z, hne⟩
    simp only [testVal, mul_ne_zero_iff] at hne
    obtain ⟨⟨⟨he, hu⟩, hv⟩, hwt⟩ := hne
    refine ⟨he, fun e => hu (by rw [e, eval_zero]), fun e => hv (by rw [e, eval_zero]), ?_⟩
    by_cases hz : diff r u w t = 0
    · exact Or.inr ((diff_iff s hv).mpr ⟨w, t, fun h0 => hwt (by rw [hz, h0, mul_zero, zero_add])⟩)
    · exact Or.inl ((diff_iff r hu).mpr ⟨w, t, hz⟩)

end Conjectures.CenterManuscripts.PlaneHighAux.Code
