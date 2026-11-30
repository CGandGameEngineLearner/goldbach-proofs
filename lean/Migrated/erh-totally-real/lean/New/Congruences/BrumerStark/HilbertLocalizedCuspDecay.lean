import New.Congruences.BrumerStark.HilbertCuspFrameHeight
import New.Congruences.BrumerStark.HilbertLocalizedCuspidalVector

/-! # Uniform rapid decay of the actual localized vector on every real component -/

noncomputable section

open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix Filter UpperHalfPlane
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped Classical Pointwise Topology

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "Gℝ" => GL (Fin 2) ℝ
local notation "rat" => GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))

omit [IsTotallyReal F] in
private theorem height_diagonal (u : Fˣ) (x : V → Gℝ) :
    hilbertCuspHeight (hilbertRealTranslate (diagGL ![u,1]) x) =
      (∏ v, |realEmb F v u.val|) * hilbertCuspHeight x := by
  unfold hilbertCuspHeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  let g := x v
  have h : num (hilbertRealTranslate (diagGL ![u,1]) x v) Complex.I / denom
      (hilbertRealTranslate (diagGL ![u,1]) x v) Complex.I =
      (realEmb F v u.val : ℂ) * (num g Complex.I / denom g Complex.I) := by
    simp [hilbertRealTranslate, num, denom, Matrix.mul_apply, Fin.sum_univ_two,
      g]
    ring
  rw [h, Complex.im_ofReal_mul, abs_mul]

/-- Decay uniformly on compact sets at the finite places, without a sign
restriction at infinity. All heights are taken on the original frames. -/
theorem hilbertFullGroupValue_rapid_decay (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (S : Set G) (hS : IsCompact S) (s ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ g ∈ S, ∀ x : V → Gℝ, hilbertCuspHeight x = t →
      t ^ s * ‖hilbertFullGroupValue H hN x g‖ < ε := by
  let sig (x : V → Gℝ) (v : V) : ℤˣ := if 0 < (x v).det.val then 1 else -1
  have per (e : V → ℤˣ) : ∀ᶠ t : ℝ in atTop, ∀ g ∈ S, ∀ x : V → Gℝ,
      sig x = e → hilbertCuspHeight x = t → t ^ s * ‖hilbertFullGroupValue H hN x g‖ < ε := by
    let places := EisensteinCusp.realPlaceEmbedding (F := F)
    obtain ⟨u, hu⟩ := exists_sign_eq_real (fun σ ↦ e (places.symm σ))
    let γ := diagGL (![u,1] : Fin 2 → Fˣ)
    let D := ∏ v, |realEmb F v u.val|
    have hD : 0 < D := Finset.prod_pos fun v _ ↦ abs_pos.mpr ((map_ne_zero _).mpr u.ne_zero)
    have hpos := hilbertFullGroupValue_rapid_decay_positive H hN ((fun g ↦ rat γ * g) '' S)
      (hS.image (continuous_const_mul _)) s (D ^ s * ε) (mul_pos (Real.rpow_pos_of_pos hD _) hε)
    filter_upwards [(tendsto_id.const_mul_atTop hD).eventually hpos, eventually_gt_atTop (0 : ℝ)]
      with t ht htpos
    intro g hg x hsig he
    have hx (v : V) : 0 < (hilbertRealTranslate γ x v).det.val := by
      have hdet : γ.det = u := by apply Units.ext; simp [γ,GeneralLinearGroup.val_det_apply]
      have hv := hu (places v)
      rw [places.symm_apply_apply, ← hsig] at hv
      change 0 < (sig x v : ℝ) * realEmb F v u.val at hv
      simp only [hilbertRealTranslate, map_mul, Units.val_mul, GeneralLinearGroup.map_det, hdet,
        Units.coe_map, MonoidHom.coe_ofClass]
      by_cases h : 0 < (x v).det.val
      · rw [show sig x v = 1 from ite_eq_left h] at hv
        exact mul_pos (by simpa using hv) h
      · rw [show sig x v = -1 from ite_eq_right h] at hv
        exact mul_pos_of_neg_of_neg (by simpa using hv) (lt_of_le_of_ne (le_of_not_gt h) (x v).det.ne_zero)
    have b := ht (rat γ * g) ⟨g,hg,rfl⟩ (hilbertRealTranslate γ x) hx
      ((height_diagonal u x).trans (congrArg (D * ·) he))
    change (D*t)^s * ‖hilbertFullGroupValue H hN _ _‖ < _ at b
    change (D*t)^s * ‖hilbertFullGroupValue H hN (fun v ↦ GeneralLinearGroup.map (realEmb F v) γ * x v) (rat γ * g)‖ < _ at b
    rw [hilbertFullGroupValue_rational, Real.mul_rpow hD.le htpos.le, mul_assoc] at b
    exact lt_of_mul_lt_mul_left b (Real.rpow_nonneg hD.le s)
  filter_upwards [Filter.eventually_all.mpr per] with t ht
  intro g hg x
  exact ht (sig x) g hg x rfl

/-- The normalized nonzero cuspidal Hecke vector coming from the actual
localized point has rapid decay at the Hilbert cusps. -/
theorem hilbert_localized_rapidly_decaying_hecke_vector
    {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {η χ : RayIdealClass F n hn →* K}
    (H : localizedPoint ι p k η χ a) (hk : 0 < k) :
    ∃ (L : Ideal (𝓞 F)) (hL : L ≠ ⊥)
      (h : stabilizedPoint ι p k L (hilbertLocalizedWeight (ι.toMonoidHom.comp η)) a),
      L ∣ n * primeProduct (above F p \ atLevel p n) ∧ IsHilbertCuspidalHeckeVector L hL h ∧
      ∀ S : Set G, IsCompact S → ∀ s ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
        ∀ g ∈ S, ∀ x : V → Gℝ, hilbertCuspHeight x = t → t ^ s * ‖hilbertFullGroupValue h hL x g‖ < ε := by
  obtain ⟨L,hL,h,hd,hv⟩ := hilbert_localized_cuspidal_hecke_vector H hk
  exact ⟨L,hL,h,hd,hv,hilbertFullGroupValue_rapid_decay h hL⟩

end ERH.DKRibet
