import Lib.ClassField.Global.CMSplittingCharacters
import Lib.Weil.Construction.FiniteMultiplier

/-!
# Hasse CM-norm join for two actual-class CM targets (Item A3)

This file supplies the Hasse norm step of the two-target lower-bound comparison
(`tools/crux/codex6/two-target-lower-witness.md`, §§2–3; `out/research/two-target-check.md`,
Item A3; `tools/crux/codex6/lower-supplier-joins.md`, §§1–4): given two actual-class transport
presentations on a CM field `E` (or on `WithPlaceEmbedding E pe'`), it produces a global unit
`r : Eˣ` with `r * star r = π₁ / π₂` (hence `W₁.j * (r * star r) = W₂.j`) via Hasse's norm theorem
`New.hasse_norm` over `E / maximalRealSubfield E`.

The character, unitary-ratio, and semicharacter lemmas (Items A1, A4, A5) live in
`Lib.Weil.DualPair.TwoTargetsCharacters`, and the canonical `New.WeilDataChange` constructors live
in `Lib.Weil.Construction.CrossWeilData`.

## Main results

* **Hasse norm (Item A3):** `New.exists_mul_star_eq_of_local_norm`,
  `New.exists_norm_eq_div_of_actualClass`, `New.exists_norm_eq_div_of_actualClass_im_pos`, and
  `New.exists_mul_star_eq_j_div_of_weilData`.
-/

noncomputable section

namespace New

open NumberField InfinitePlace Complex Algebra

section HasseCMNorm

/-- **Hasse norm theorem for a CM field over its maximal real subfield:**
Let `E` be a CM field. If `t : Eˣ` is fixed by complex conjugation (`star t = t`), strictly
positive in every complex embedding (`∀ φ : E →+* ℂ, 0 < (φ t).re`), and equal in `𝔸f E` to
`y * star y` for some finite adele `y : 𝔸f E`, then `t = r * star r` for some global unit
`r : Eˣ`. -/
theorem exists_mul_star_eq_of_local_norm {E : Type} [Field E] [NumberField E] [IsCMField E]
    {t : Eˣ} (ht_star : star t.val = t.val)
    {y : 𝔸f E} (h_loc : algebraMap E (𝔸f E) t.val = y * star y)
    (h_pos : ∀ φ : E →+* ℂ, 0 < (φ t.val).re) :
    ∃ r : Eˣ, r.val * star r.val = t.val := by
  let K : Subfield E := maximalRealSubfield E
  have ht_mem : t.val ∈ K := mem_maximalRealSubfield_iff_star_eq.mpr ht_star
  have ht_inv_mem : t⁻¹.val ∈ K := mem_maximalRealSubfield_iff_star_eq.mpr <| by
    rw [Units.val_inv_eq_inv_val, star_inv₀, ht_star]
  let x : Kˣ :=
    Units.mkOfMulEqOne ⟨t.val, ht_mem⟩ ⟨t⁻¹.val, ht_inv_mem⟩ (Subtype.ext t.mul_inv)
  have h_local (v : FinPlace K) :
      algebraMap K (LocField v) x.val ∈
        closure (Set.range fun z : E ↦ algebraMap K (LocField v) (Algebra.norm K z)) := by
    obtain ⟨u, hu⟩ := FinPlace.comap_surjective (algebraMap K E) v
    have h_norm : adeleNorm K E y v = algebraMap K (LocField v) x.val := by
      apply (locMap (algebraMap K E) hu).injective
      have h_u : (algebraMap E (𝔸f E) t.val) u =
          algebraMap E (u.adicCompletion E) (algebraMap K E x.val) := rfl
      rw [← adeleMap_apply]
      change finAdeleIncl (maximalRealSubfield E) E (adeleNorm (maximalRealSubfield E) E y) u =
        locMap (algebraMap K E) hu (algebraMap K (LocField v) x.val)
      rw [Cohomology.finAdeleIncl_adeleNorm_eq_mul_star, ← h_loc, h_u]
      simp
    rw [← h_norm]
    exact adeleNorm_mem_closure
  have h_real (φ : K →+* ℝ) (_ : ∀ ψ : E →+* ℝ, ψ.comp (algebraMap K E) ≠ φ) : 0 < φ x.val := by
    obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (k := K) (K := E)
      (InfinitePlace.mk (Complex.ofRealHom.comp φ))
    have h_mk : InfinitePlace.mk (w.embedding.comp K.subtype) =
        InfinitePlace.mk (Complex.ofRealHom.comp φ) := by
      have hw' : w.comap K.subtype = InfinitePlace.mk (Complex.ofRealHom.comp φ) := hw
      rw [← InfinitePlace.mk_embedding w, InfinitePlace.comap_mk] at hw'
      exact hw'
    have h_re : (w.embedding t.val).re = φ x.val := by
      rcases InfinitePlace.mk_eq_iff.1 h_mk with h1 | h2
      · have h_at := RingHom.congr_fun h1 x.val
        simpa [x] using congrArg Complex.re h_at
      · have h_at := RingHom.congr_fun h2 x.val
        simpa [x, ComplexEmbedding.conjugate_coe_eq] using congrArg Complex.re h_at
    rw [← h_re]
    exact h_pos w.embedding
  have : IsCyclic Gal(E / K) := (IsCMField.isQuadraticExtension E).isCyclic
  obtain ⟨r, hr⟩ := hasse_norm (K := K) (L := E) x h_local h_real
  refine ⟨r, ?_⟩
  have hr' : (Algebra.norm K r.val : E) = (x.val : E) :=
    congrArg Subtype.val (congrArg Units.val hr)
  rwa [norm_maximalRealSubfield_eq_mul_star] at hr'

/-- **Actual-class global norm comparison (`two-target-lower-witness.md` eq. (2), check item A3):**
On a CM field `E`, given two actual-class transport presentations `f₁ * star f₁ = κ * π₁` and
`f₂ * star f₂ = κ * π₂` with the same cyclotomic unit `κ : (𝔸f E)ˣ`, star-fixed `π₁, π₂ : Eˣ`,
and `π₁ / π₂` totally positive (`∀ φ : E →+* ℂ, 0 < (φ (π₁ / π₂)).re`), there exists
`r : Eˣ` with `r * star r = π₁ / π₂`. No mod-4 congruence is needed. -/
theorem exists_norm_eq_div_of_actualClass {E : Type} [Field E] [NumberField E] [IsCMField E]
    {π₁ π₂ : Eˣ} {f₁ f₂ κ : (𝔸f E)ˣ}
    (hπ₁ : star π₁.val = π₁.val) (hπ₂ : star π₂.val = π₂.val)
    (hf₁ : f₁.val * star f₁.val = κ.val * algebraMap E (𝔸f E) π₁.val)
    (hf₂ : f₂.val * star f₂.val = κ.val * algebraMap E (𝔸f E) π₂.val)
    (h_pos : ∀ φ : E →+* ℂ, 0 < (φ (π₁.val / π₂.val)).re) :
    ∃ r : Eˣ, r.val * star r.val = π₁.val / π₂.val := by
  let t : Eˣ := π₁ * π₂⁻¹
  have ht_val : t.val = π₁.val / π₂.val := by
    simp [t, div_eq_mul_inv]
  have ht_star : star t.val = t.val := by
    rw [ht_val, star_div₀, hπ₁, hπ₂]
  have h_loc : algebraMap E (𝔸f E) t.val = (f₁ * f₂⁻¹).val * star (f₁ * f₂⁻¹).val := by
    have h_mul : (κ.val * algebraMap E (𝔸f E) π₂.val) * algebraMap E (𝔸f E) t.val =
        (κ.val * algebraMap E (𝔸f E) π₂.val) * ((f₁ * f₂⁻¹).val * star (f₁ * f₂⁻¹).val) := by
      have h_lhs : (κ.val * algebraMap E (𝔸f E) π₂.val) * algebraMap E (𝔸f E) t.val =
          f₁.val * star f₁.val := by
        rw [ht_val, mul_assoc, ← map_mul, mul_div_cancel₀ _ π₂.ne_zero, hf₁]
      have h_rhs : (κ.val * algebraMap E (𝔸f E) π₂.val) *
          ((f₁ * f₂⁻¹).val * star (f₁ * f₂⁻¹).val) = f₁.val * star f₁.val := by
        rw [← hf₂, Units.val_mul, star_mul]
        have h2 : f₂.val * f₂⁻¹.val = 1 := f₂.mul_inv
        have h2s : star f₂.val * star f₂⁻¹.val = 1 := by
          rw [← star_mul, f₂.inv_mul, star_one]
        calc (f₂.val * star f₂.val) * (f₁.val * f₂⁻¹.val * (star f₂⁻¹.val * star f₁.val))
          _ = (f₂.val * f₂⁻¹.val) * (star f₂.val * star f₂⁻¹.val) * (f₁.val * star f₁.val) := by
              ring
          _ = f₁.val * star f₁.val := by rw [h2, h2s, one_mul, one_mul]
      rw [h_lhs, h_rhs]
    have h_inv : (κ⁻¹.val * algebraMap E (𝔸f E) π₂⁻¹.val) *
        (κ.val * algebraMap E (𝔸f E) π₂.val) = 1 := by
      calc (κ⁻¹.val * algebraMap E (𝔸f E) π₂⁻¹.val) * (κ.val * algebraMap E (𝔸f E) π₂.val)
        _ = (κ⁻¹.val * κ.val) * algebraMap E (𝔸f E) (π₂⁻¹.val * π₂.val) := by
            rw [map_mul]; ring
        _ = 1 := by rw [κ.inv_mul, π₂.inv_mul, map_one, one_mul]
    calc algebraMap E (𝔸f E) t.val
      _ = (κ⁻¹.val * algebraMap E (𝔸f E) π₂⁻¹.val) *
            ((κ.val * algebraMap E (𝔸f E) π₂.val) * algebraMap E (𝔸f E) t.val) := by
          rw [← mul_assoc, h_inv, one_mul]
      _ = (κ⁻¹.val * algebraMap E (𝔸f E) π₂⁻¹.val) *
            ((κ.val * algebraMap E (𝔸f E) π₂.val) * ((f₁ * f₂⁻¹).val * star (f₁ * f₂⁻¹).val)) := by
          rw [h_mul]
      _ = (f₁ * f₂⁻¹).val * star (f₁ * f₂⁻¹).val := by rw [← mul_assoc, h_inv, one_mul]
  obtain ⟨r, hr⟩ := exists_mul_star_eq_of_local_norm ht_star h_loc (by simpa [ht_val] using h_pos)
  exact ⟨r, by simpa [ht_val] using hr⟩

/-- Positivity of `j₂ / j₁` in every complex embedding from `star jᵢ = -jᵢ` and
`0 < (Φ w jᵢ).im` on a CM field `E` with `[CMType E]`. -/
private lemma re_div_pos_of_im_pos {E : Type} [Field E] [CMType E]
    {j₁ j₂ : E} (hj₁ : star j₁ = -j₁) (hj₂ : star j₂ = -j₂)
    (h_im₁ : ∀ w : InfinitePlace E, 0 < (Φ w j₁).im)
    (h_im₂ : ∀ w : InfinitePlace E, 0 < (Φ w j₂).im)
    (φ : E →+* ℂ) : 0 < (φ (j₂ / j₁)).re := by
  let w : InfinitePlace E := InfinitePlace.mk φ
  have h_re_eq : (φ (j₂ / j₁)).re = (Φ w (j₂ / j₁)).re := by
    rcases Φ_mk_eq_or_star_eq φ with h1 | h2
    · exact congrArg Complex.re (RingHom.congr_fun h1 (j₂ / j₁)).symm
    · have h_at : (starRingEnd ℂ) (Φ w (j₂ / j₁)) = φ (j₂ / j₁) := RingHom.congr_fun h2 (j₂ / j₁)
      rw [← h_at, Complex.conj_re]
  have h_pure (j : E) (hj : star j = -j) : Φ w j = ((Φ w j).im : ℂ) * I := by
    have hre : (Φ w j).re = 0 := by
      have h1 : (Φ w (star j)).re = (Φ w (-j)).re := congrArg (fun z ↦ (Φ w z).re) hj
      rw [map_star_complex, Complex.star_def, Complex.conj_re, map_neg, Complex.neg_re] at h1
      exact self_eq_neg.mp h1
    exact Complex.ext (by simp [hre]) (by simp)
  have h_div : Φ w (j₂ / j₁) = (((Φ w j₂).im / (Φ w j₁).im : ℝ) : ℂ) := by
    conv_lhs => rw [map_div₀, h_pure j₁ hj₁, h_pure j₂ hj₂]
    rw [mul_div_mul_right _ _ I_ne_zero, Complex.ofReal_div]
  rw [h_re_eq, h_div, Complex.ofReal_re]
  exact div_pos (h_im₂ w) (h_im₁ w)

/-- **Actual-class global norm comparison from CM-type positivity (`two-target-check.md` S3):**
Specialization of `New.exists_norm_eq_div_of_actualClass` to a CM field `E` with `[CMType E]`
(in particular `WithPlaceEmbedding (P.E s) pe'`) where total positivity of `π₁ / π₂` is supplied
directly by `0 < (Φ w (πᵢ⁻¹ * j₀)).im` for a skew element `j₀` (`star j₀ = -j₀`). Also records
`(π₁⁻¹ * j₀) * (r * star r) = π₂⁻¹ * j₀`. -/
theorem exists_norm_eq_div_of_actualClass_im_pos {E : Type} [Field E] [CMType E]
    {j₀ : E} (hj₀ : star j₀ = -j₀)
    {π₁ π₂ : Eˣ} {f₁ f₂ κ : (𝔸f E)ˣ}
    (hπ₁ : star π₁.val = π₁.val) (hπ₂ : star π₂.val = π₂.val)
    (hf₁ : f₁.val * star f₁.val = κ.val * algebraMap E (𝔸f E) π₁.val)
    (hf₂ : f₂.val * star f₂.val = κ.val * algebraMap E (𝔸f E) π₂.val)
    (h_im₁ : ∀ w : InfinitePlace E, 0 < (Φ w (π₁⁻¹.val * j₀)).im)
    (h_im₂ : ∀ w : InfinitePlace E, 0 < (Φ w (π₂⁻¹.val * j₀)).im) :
    ∃ r : Eˣ, r.val * star r.val = π₁.val / π₂.val ∧
      (π₁⁻¹.val * j₀) * (r.val * star r.val) = π₂⁻¹.val * j₀ := by
  have hj₀_ne : j₀ ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    intro h0
    simpa [h0] using h_im₁ w
  have hj₁_star : star (π₁⁻¹.val * j₀) = -(π₁⁻¹.val * j₀) := by
    rw [star_mul', Units.val_inv_eq_inv_val, star_inv₀, hπ₁, hj₀]
    ring
  have hj₂_star : star (π₂⁻¹.val * j₀) = -(π₂⁻¹.val * j₀) := by
    rw [star_mul', Units.val_inv_eq_inv_val, star_inv₀, hπ₂, hj₀]
    ring
  have h_div_eq : (π₂⁻¹.val * j₀) / (π₁⁻¹.val * j₀) = π₁.val / π₂.val := by
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    field_simp [hj₀_ne, π₁.ne_zero, π₂.ne_zero]
  have h_pos (φ : E →+* ℂ) : 0 < (φ (π₁.val / π₂.val)).re := by
    rw [← h_div_eq]
    exact re_div_pos_of_im_pos hj₁_star hj₂_star h_im₁ h_im₂ φ
  obtain ⟨r, hr⟩ := exists_norm_eq_div_of_actualClass hπ₁ hπ₂ hf₁ hf₂ h_pos
  refine ⟨r, hr, ?_⟩
  rw [hr, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  field_simp [π₁.ne_zero, π₂.ne_zero]

/-- **Two-`WeilData` Hasse norm existence:**
Given two `WeilData` instances `W₁, W₂` on the same `[CMType E]` such that `W₂.j / W₁.j` equals a
finite adelic norm `y * star y`, there exists `r : Eˣ` with `W₁.j * (r * star r) = W₂.j`. -/
theorem exists_mul_star_eq_j_div_of_weilData {E : Type} [Field E] [CMType E]
    (W₁ W₂ : WeilData E) {y : 𝔸f E}
    (h_loc : algebraMap E (𝔸f E) (W₂.j / W₁.j) = y * star y) :
    ∃ r : Eˣ, W₁.j * (r.val * star r.val) = W₂.j := by
  have hj₁_ne : W₁.j ≠ 0 := @WeilData.j_ne_zero E _ _ W₁
  have hj₂_ne : W₂.j ≠ 0 := @WeilData.j_ne_zero E _ _ W₂
  let t : Eˣ := Units.mk0 (W₂.j / W₁.j) (div_ne_zero hj₂_ne hj₁_ne)
  have ht_star : star t.val = t.val := by
    change star (W₂.j / W₁.j) = W₂.j / W₁.j
    rw [star_div₀, W₁.star_j, W₂.star_j, neg_div_neg_eq]
  have h_pos (φ : E →+* ℂ) : 0 < (φ t.val).re :=
    re_div_pos_of_im_pos W₁.star_j W₂.star_j W₁.im_pos W₂.im_pos φ
  obtain ⟨r, hr⟩ := exists_mul_star_eq_of_local_norm ht_star h_loc h_pos
  refine ⟨r, ?_⟩
  change r.val * star r.val = W₂.j / W₁.j at hr
  rw [hr, mul_div_cancel₀ _ hj₁_ne]

end HasseCMNorm

end New

end
