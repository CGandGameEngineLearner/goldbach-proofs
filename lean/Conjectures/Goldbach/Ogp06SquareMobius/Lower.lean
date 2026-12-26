import Conjectures.Goldbach.Ogp06SquareMobius.Geometry
import Conjectures.Goldbach.Ogp06SquareMobius.Mean

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Lower.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-!
SPDX-License-Identifier: Apache-2.0
The integral comparison uses the pattern in Goldbach-Proofs, Anon06Mobius.Mean.
We replace nonvanishing on the whole upper half plane by a band at the cusp.
-/
noncomputable section
open Filter MeasureTheory
open scoped Real
namespace OGP.Wave
variable {N k : ℕ} {a : ℕ → ℂ}

lemma first_term (f : Wave N k a) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    Real.exp (-(4*π)) ≤ E a y hy := by
  have h := f.parseval y hy
  rw [← h.tsum_eq]
  refine le_trans ?_ (h.summable.le_tsum 1 (fun n _ => by positivity))
  rw [f.one, norm_one, one_pow, one_mul, Nat.cast_one, mul_one]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right (by positivity) hy'))

lemma at_small_height (f : Wave N k a) {J : ℕ} {B c y : ℝ}
    (hf : Arcs.Fits N J B y) (hB : 1 ≤ B) (hc : 0 < c) (hy : 0 < y)
    (hb : ∀ z : UpperHalfPlane, B^2/2 ≤ z.im → z.im ≤ (8*B)^2 → c ≤ energy k a z) :
    (c/(8*N*B)^2) / y^k ≤ E a y hy := by
  have hN := f.level
  have hp : 0 < B := by linarith
  have hs := hf.small hB hy
  have hsub := Arcs.subset hy hs
  let F (x : ℝ) := ‖waveFun a (line y hy x)‖^2
  have hF : Continuous F := (f.cont.comp (line_continuous y hy)).norm.pow _
  have hint : IntegrableOn F (Set.Ioc 0 1) volume := hF.integrableOn_Ioc
  have hvol : 1/(8*N*B)^2 ≤ volume.real (Arcs.union N J y) :=
    ((div_le_iff₀ (by positivity)).mpr hf.2).trans (Arcs.measure hN hy hs)
  rw [E,intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = 1/(8*N*B)^2 * (c/y^k) := by ring
    _ ≤ volume.real (Arcs.union N J y) * (c/y^k) :=
      mul_le_mul_of_nonneg_right hvol (by positivity)
    _ = ∫ _ in Arcs.union N J y, c/y^k := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ x in Arcs.union N J y, F x := by
      refine setIntegral_mono_on (integrableOn_const
        (measure_ne_top_of_subset hsub (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)))
        (hint.mono_set hsub) (Arcs.measurable N J y) ?_
      intro x hx
      obtain ⟨z,hz1,hz2,he⟩ := Arcs.map_to_band hf hy hx f
      exact (div_le_iff₀ (by positivity)).mpr ((hb z hz1 hz2).trans_eq he)
    _ ≤ _ := setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => hsub hx)

theorem lineLower (f : Wave N k a) : LineLower k a := by
  obtain ⟨B,hB,c,hc,h⟩ := f.band
  have hN := f.level
  have hp : 0 < B := by linarith
  refine ⟨min (Real.exp (-(4*π)) * (1/(4*N*B)^2)^k) (c/(8*N*B)^2), by positivity, fun y hy hy' => ?_⟩
  rcases Arcs.choose hN hB hy with h1|⟨J,hf⟩
  · rw [div_le_iff₀ (by positivity)]
    exact (min_le_left _ _).trans (mul_le_mul (f.first_term hy hy')
      (pow_le_pow_left₀ (by positivity) h1 _) (by positivity) ((Real.exp_pos _).le.trans (f.first_term hy hy')))
  · exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (f.at_small_height hf hB hc hy h)

theorem linear (f : Wave N k a) : RawLower (wt k a) := f.rawLower f.lineLower

theorem harmonic (f : Wave N k a) : Lower (wt k a) := f.linear.harmonic wt_nonneg

end OGP.Wave
