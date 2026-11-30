import New.Congruences.BrumerStark.HilbertSiegelRepresentatives

/-! # The actual Hilbert cusp vector attains its global sup norm -/

noncomputable section

open New NumberField Matrix New.BrumerStark New.BrumerStark.OrdinaryFamily UpperHalfPlane Set Filter
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped Classical Pointwise Topology Matrix.Norms.Elementwise ContDiff

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ} {N : Ideal (𝓞 F)}
  {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "Gℝ" => GL (Fin 2) ℝ
local notation "Q" => ((V → ℝ) × (V → ℝ) × G)
local notation "rat" => GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))

private def bandMatrix (r y : V → ℝ) (v : V) : Matrix (Fin 2) (Fin 2) ℝ := !![y v,r v;0,1]

private def bandValue (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥) (q : Q) : ℝ :=
  ‖hilbertMatrixChart (fun x ↦ hilbertFullGroupValue H hN x q.2.2) (bandMatrix q.1 q.2.1)‖

omit [NumberField F] [IsTotallyReal F] in
private theorem affine_val {r y : V → ℝ} (hy : ∀ v, 0 < y v) :
    let Y := hilbertRealAffine (fun v ↦ Units.mk0 (y v) (hy v).ne') r
    ∀ v, (Y v).val = bandMatrix r y v := by
  intro Y v
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Y,hilbertRealAffine,bandMatrix,Matrix.mul_apply,Fin.sum_univ_two]

private theorem bandValue_realized (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (q : Q) (hq : ∀ v, 0 < q.2.1 v) :
    bandValue H hN q = ‖hilbertFullGroupValue H hN
      (hilbertRealAffine (fun v ↦ Units.mk0 _ (hq v).ne') q.1) q.2.2‖ := by
  simp only [bandValue, ← funext (affine_val (r := q.1) hq), hilbertMatrixChart_units]

private theorem bandValue_continuousAt (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (q : Q) (hq : ∀ v, 0 < q.2.1 v) : ContinuousAt (bandValue H hN) q := by
  let X := hilbertRealAffine (fun v ↦ Units.mk0 _ (hq v).ne') q.1
  let U := hilbertFrameLevel N (![0,1] : Fin 2 → 𝔸f F)
  have hU := isOpen_hilbertFrameLevel N hN (![0,1] : Fin 2 → 𝔸f F)
  have hn : ∀ᶠ w : Q in 𝓝 q, q.2.2⁻¹ * w.2.2 ∈ U :=
    ((hU.preimage (show Continuous (fun w : Q ↦ q.2.2⁻¹ * w.2.2) by fun_prop))).mem_nhds (by simp)
  have he : bandValue H hN =ᶠ[𝓝 q] fun w : Q ↦
      ‖hilbertMatrixChart (fun x ↦ hilbertFullGroupValue H hN x q.2.2) (bandMatrix w.1 w.2.1)‖ := by
    filter_upwards [hn] with w hw
    have hf : (fun x ↦ hilbertFullGroupValue H hN x w.2.2) = (fun x ↦ hilbertFullGroupValue H hN x q.2.2) := by
      funext x
      simpa only [mul_inv_cancel_left] using hilbertFullGroupValue_level H hN x q.2.2 _ hw
    simp only [bandValue,hf]
  apply (continuousAt_congr he).mpr
  have hX := (hilbertFullGroupValue_contDiffAt H hN q.2.2 X).continuousAt
  have heq : (fun v ↦ (X v).val) = bandMatrix q.1 q.2.1 := funext (affine_val hq)
  rw [heq] at hX
  have hcont : Continuous (fun w : Q ↦ bandMatrix w.1 w.2.1) := by
    apply continuous_pi; intro v
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> simp [bandMatrix] <;> fun_prop
  exact (hX.comp (f := fun w : Q ↦ bandMatrix w.1 w.2.1) (x := q) hcont.continuousAt).norm

private theorem bandValue_of_frame (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → Gℝ) (g : G) (hp : ∀ v, 0 < (hilbertFramePoint (x v)).im) :
    ‖hilbertFullGroupValue H hN x g‖ =
      bandValue H hN (fun v ↦ (hilbertFramePoint (x v)).re, fun v ↦ (hilbertFramePoint (x v)).im, g) := by
  let z (v : V) := hilbertFramePoint (x v)
  let r (v : V) := (z v).re
  let y (v : V) := Units.mk0 (z v).im (hp v).ne'
  let X := hilbertRealAffine y r
  have hpos (v : V) : 0 < (x v).det.val := by
    have := hp v
    rw [hilbertFramePoint, moebius_im,Complex.I_im,mul_one] at this
    exact (div_pos_iff_of_pos_right (normSq_denom_pos _ (by simp))).mp this
  have hp' (v : V) : 0 < (X v).det.val := (hilbertRealAffine_det y r v) ▸ hp v
  have hz (v : V) : hilbertFramePoint (X v) = z v := by
    change num (X v) Complex.I / denom (X v) Complex.I = _
    simp [num, denom, show (X v).val = _ from affine_val (r := r) hp v,bandMatrix,r]
    simpa only [add_comm] using Complex.re_add_im (z v)
  obtain ⟨-,hh,hn⟩ := hilbertFullGroupValue_positive_norm H hN x hpos g
  obtain ⟨-,hh',hn'⟩ := hilbertFullGroupValue_positive_norm H hN X hp' g
  rw [bandValue_realized _ _ _ hp]
  change ‖hilbertFullGroupValue H hN x g‖ = ‖hilbertFullGroupValue H hN X g‖
  change hilbertCuspHeight X = ∏ v, (hilbertFramePoint (X v)).im at hh'
  simp only [hz] at hh'
  change _ = _ * ‖hilbertOrdinaryAdelicForm H hN g (fun v ↦ hilbertFramePoint (X v))‖ at hn'
  simp only [hz] at hn'
  rw [hn,hn',hh,hh']
  rfl

omit [IsTotallyReal F] in
private theorem coordinate_le {b T : ℝ} (hb : 0 < b) {y : V → ℝ} (hy : ∀ v, b ≤ y v)
    (hY : ∏ v, y v ≤ T) (i : V) : y i ≤ T / b^(Fintype.card V - 1) := by
  apply (le_div_iff₀ (pow_pos hb _)).mpr
  have h := Finset.prod_le_prod₀ (s := Finset.univ.erase i) (f := fun _ : V ↦ b) (g := y)
    (fun _ _ ↦ hb.le) (fun v _ ↦ hy v)
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h
  exact (mul_le_mul_of_nonneg_left h (hb.le.trans (hy i))).trans
    ((Finset.mul_prod_erase _ _ (Finset.mem_univ _)).le.trans hY)

/-- The norm attains a positive global maximum over the full adelic group. -/
theorem hilbertFullGroupValue_exists_max (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥) :
    ∃ (x₀ : V → Gℝ) (g₀ : G), 0 < ‖hilbertFullGroupValue H hN x₀ g₀‖ ∧
      ∀ x g, ‖hilbertFullGroupValue H hN x g‖ ≤ ‖hilbertFullGroupValue H hN x₀ g₀‖ := by
  obtain ⟨w,t,hw⟩ := hilbertFullGroupValue_nonzero H hN
  let e := ‖hilbertFullGroupValue H hN w t‖
  have he : 0 < e := norm_pos_iff.mpr hw
  obtain ⟨b,B,S,hb,hB,hS,rep⟩ := hilbert_exists_siegel_representatives F
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hilbertFullGroupValue_rapid_decay H hN S hS 0 e he)
  let R := T / b^(Fintype.card V - 1)
  let D : Set Q := B ×ˢ (Icc (fun _ ↦ b) (fun _ ↦ R) ×ˢ S)
  have hd : IsCompact D := hB.prod (isCompact_Icc.prod hS)
  have hypos (q : Q) (hq : q ∈ D) (v : V) : 0 < q.2.1 v := hb.trans_le (hq.2.1.1 v)
  have cover (x : V → Gℝ) (g : G) : ‖hilbertFullGroupValue H hN x g‖ < e ∨
      ∃ q ∈ D, ‖hilbertFullGroupValue H hN x g‖ = bandValue H hN q := by
    obtain ⟨γ,hg,hr,hy⟩ := rep x g
    let X := hilbertRealTranslate γ x
    let G' := rat γ * g
    let y (v : V) := (hilbertFramePoint (X v)).im
    have hpos (v : V) : 0 < y v := hb.trans_le (hy v)
    have height : hilbertCuspHeight X = ∏ v, y v := Finset.prod_congr rfl fun v _ ↦ abs_of_pos (hpos v)
    have ht : hilbertFullGroupValue H hN X G' = hilbertFullGroupValue H hN x g :=
      hilbertFullGroupValue_rational H hN γ x g
    rw [← ht]
    by_cases h : T ≤ hilbertCuspHeight X
    · exact Or.inl (by simpa only [Real.rpow_zero,one_mul] using hT _ h G' hg X rfl)
    · refine Or.inr ⟨(fun v ↦ (hilbertFramePoint (X v)).re, y, G'), ⟨hr,⟨hy,?_⟩,hg⟩,
        bandValue_of_frame H hN X G' hpos⟩
      exact coordinate_le hb hy (height ▸ (le_of_not_ge h))
  obtain ⟨q₀,hq₀,heq⟩ := (cover w t).resolve_left (lt_irrefl e)
  obtain ⟨q,hq,hmax⟩ := hd.exists_isMaxOn ⟨q₀,hq₀⟩
    (fun q hq ↦ (bandValue_continuousAt H hN q (hypos q hq)).continuousWithinAt)
  let X := hilbertRealAffine (fun v ↦ Units.mk0 _ (hypos q hq v).ne') q.1
  have hx : bandValue H hN q = ‖hilbertFullGroupValue H hN X q.2.2‖ := bandValue_realized H hN q (hypos q hq)
  have hlarge : e ≤ bandValue H hN q := heq.le.trans (hmax hq₀)
  refine ⟨X, q.2.2, hx ▸ he.trans_le hlarge, fun x g ↦ ?_⟩
  rw [← hx]
  rcases cover x g with h | ⟨u,hu,huv⟩
  · exact h.le.trans hlarge
  · exact huv.le.trans (hmax hu)

/-- The global maximum belongs to the very vector carrying the localized
point's double coset eigenvalues and its good arithmetic Hecke polynomials. -/
theorem hilbert_localized_cuspidal_hecke_maximum
    {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {η χ : RayIdealClass F n hn →* K}
    (H : localizedPoint ι p k η χ a) (hk : 0 < k) :
    ∃ (L : Ideal (𝓞 F)) (hL : L ≠ ⊥) (h : stabilizedPoint ι p k L (hilbertLocalizedWeight (ι.toMonoidHom.comp η)) a),
      L ∣ n * primeProduct (above F p \ atLevel p n) ∧ IsHilbertCuspidalHeckeVector L hL h ∧
      ∃ x₀ g₀, 0 < ‖hilbertFullGroupValue h hL x₀ g₀‖ ∧
        ∀ x g, ‖hilbertFullGroupValue h hL x g‖ ≤ ‖hilbertFullGroupValue h hL x₀ g₀‖ := by
  obtain ⟨L,hL,h,hd,hv⟩ := hilbert_localized_cuspidal_hecke_vector H hk
  exact ⟨L,hL,h,hd,hv,hilbertFullGroupValue_exists_max h hL⟩

end ERH.DKRibet
