import New.Congruences.BrumerStark.HilbertRapidDecay

/-! # The height of a real Hilbert frame and decay of the normalized vector -/

noncomputable section

open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix Filter UpperHalfPlane
open scoped Classical Pointwise Topology

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "Gℝ" => GL (Fin 2) ℝ

/-- Product of absolute imaginary parts of the real frames applied to i. -/
def hilbertCuspHeight (x : V → Gℝ) : ℝ :=
  ∏ v, |(num (x v) Complex.I / denom (x v) Complex.I).im|

omit [NumberField F] [IsTotallyReal F] in
private theorem point_im (x : V → Gℝ) (v : V) :
    (num (x v) Complex.I / denom (x v) Complex.I).im =
      (x v).det.val / ‖denom (x v) Complex.I‖ ^ 2 := by
  rw [moebius_im, Complex.I_im, mul_one, Complex.normSq_eq_norm_sq]

/-- The norm of the normalized group vector at a positive frame in terms of its
Hilbert point, product height and finite determinant. -/
theorem hilbertFullGroupValue_positive_norm (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → Gℝ) (hx : ∀ v, 0 < (x v).det.val) (g : G) :
    let z (v : V) := num (x v) Complex.I / denom (x v) Complex.I
    z ∈ hilbertTube V ∧ hilbertCuspHeight x = ∏ v, (z v).im ∧
      ‖hilbertFullGroupValue H hN x g‖ = (hilbertCuspHeight x * finIdeleAbs g.det) ^ ((k : ℝ) / 2) *
        ‖hilbertOrdinaryAdelicForm H hN g z‖ := by
  intro z
  have hn (v : V) : 0 < ‖denom (x v) Complex.I‖ :=
    norm_pos_iff.mpr (denom_ne_zero_of_im _ (by simp))
  have hz (v : V) : 0 < (z v).im := (point_im x v).symm ▸ div_pos (hx v) (sq_pos_of_pos (hn v))
  have ht : hilbertCuspHeight x = ∏ v, (z v).im := Finset.prod_congr rfl fun v _ ↦ abs_of_pos (hz v)
  refine ⟨hz,ht,?_⟩
  let D := ∏ v, ‖denom (x v) Complex.I‖
  have hD : 0 < D := Finset.prod_pos fun v _ ↦ hn v
  have hh : hilbertCuspHeight x = (∏ v, (x v).det.val) / D ^ 2 := by
    rw [ht]; simp only [z, point_im, Finset.prod_div_distrib, Finset.prod_pow, D]
  let A := (∏ v, (x v).det.val) * finIdeleAbs g.det
  have hA : 0 < A := mul_pos (Finset.prod_pos fun v _ ↦ hx v) (show 0 < finIdeleAbs g.det from ideleAbs_pos)
  have hpow : (D ^ 2) ^ ((k : ℝ) / 2) = D ^ k := by
    rw [← Real.rpow_natCast_mul hD.le, show (2 : ℕ) * ((k : ℝ) / 2) = k by push_cast; ring, Real.rpow_natCast]
  rw [hilbertFullGroupValue_positive H hN x hx, hilbertGroupValue]
  change ‖((A ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (∏ v, denom (x v) Complex.I) ^ (-(k : ℤ)) *
    hilbertOrdinaryAdelicForm H hN g z‖ = _
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hA.le _), _root_.zpow_neg, zpow_natCast,
    norm_inv, norm_pow, norm_prod, hh, div_mul_eq_mul_div, Real.div_rpow hA.le (sq_nonneg _), hpow]
  rfl

/-- Decay after the archimedean weight and finite determinant normalization,
uniformly over every compact set of finite frames and all positive real frames. -/
theorem hilbertFullGroupValue_rapid_decay_positive (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (S : Set G) (hS : IsCompact S) (s ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ g ∈ S, ∀ x : V → Gℝ, (∀ v, 0 < (x v).det.val) →
      hilbertCuspHeight x = t → t ^ s * ‖hilbertFullGroupValue H hN x g‖ < ε := by
  let e := (k : ℝ) / 2
  have hcont : Continuous (fun g : G ↦ finIdeleAbs g.det ^ e) := by
    have hi : Continuous (MonoidHom.inr (InfinitePlace F → ℂ) (𝔸f F)) :=
      continuous_const.prodMk continuous_id
    have hf : Continuous (finIdeleIncl (K := F)) := hi.units_map _
    apply Continuous.rpow_const _ (fun _ ↦ Or.inr (by dsimp [e]; positivity))
    exact continuous_ideleAbs.comp (hf.comp (by fun_prop))
  obtain ⟨b,hb⟩ := hS.bddAbove_image hcont.continuousOn
  let B := max 1 b
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hilbertOrdinaryAdelicForm_rapid_decay H hN S hS
    (s+e) (ε/B) (div_pos hε hB)] with t ht h
  intro g hg x hx he
  obtain ⟨hz, hheight, hn⟩ := hilbertFullGroupValue_positive_norm H hN x hx g
  have hsmall := h g hg _ hz (hheight.symm.trans he)
  have hD : 0 ≤ finIdeleAbs g.det := (show 0 < finIdeleAbs g.det from ideleAbs_pos).le
  rw [hn, he, Real.mul_rpow ht.le hD]
  calc
    _ = (t ^ (s + e) * ‖hilbertOrdinaryAdelicForm H hN g _‖) * finIdeleAbs g.det ^ e := by
      rw [Real.rpow_add ht]; ring
    _ ≤ _ * B := mul_le_mul_of_nonneg_left ((hb ⟨g,hg,rfl⟩).trans (le_max_right _ _))
      (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))
    _ < ε := (lt_div_iff₀ hB).mp hsmall

end ERH.DKRibet
