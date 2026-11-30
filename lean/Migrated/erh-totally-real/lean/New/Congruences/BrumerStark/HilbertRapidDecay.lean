import New.Congruences.BrumerStark.HilbertCuspDecay
import New.Congruences.BrumerStark.HilbertCuspUnitReduction

/-! # Rapid decay on the Hilbert cusps of the localized Hecke point

The finite frames vary over an arbitrary compact set. Rational translates by
square units balance the imaginary coordinates, while their finite matrices
belong to the integral maximal compact. Local constancy then leaves only
finitely many Fourier expansions.
-/

noncomputable section

open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix Filter
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped Classical Pointwise Topology

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)

private theorem decay_of_exponential {f : (V → ℂ) → ℂ} {C c : ℝ} (hc : 0 < c)
    (h : ∀ z : V → ℂ, (∀ v, 2 ≤ (z v).im) →
      ‖f z‖ ≤ C * Real.exp (-c * (∏ v, (z v).im) ^ ((Fintype.card V : ℝ)⁻¹)))
    (s ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ z : V → ℂ, (∀ v, 2 ≤ (z v).im) → (∏ v, (z v).im) = t →
      t ^ s * ‖f z‖ < ε := by
  let r := (Fintype.card V : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / r) c hc).comp
    (tendsto_rpow_atTop hr)
  have hlim : Tendsto (fun t : ℝ ↦ C * ((t ^ r) ^ (s / r) * Real.exp (-c * t ^ r))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using ht.const_mul C
  filter_upwards [hlim.eventually_lt_const hε, eventually_gt_atTop (0 : ℝ)] with t ht' htpos
  intro z hz he
  have hb := h z hz
  rw [he] at hb
  rw [← Real.rpow_mul htpos.le, mul_div_cancel₀ s hr.ne'] at ht'
  calc
    t ^ s * ‖f z‖ ≤ t ^ s * (C * Real.exp (-c * t ^ r)) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg htpos.le _)
    _ = _ := mul_left_comm _ _ _
    _ < ε := ht'

private theorem compact_frame_decay (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (S : Set G) (hS : IsCompact S) (s ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ g ∈ S, ∀ z : V → ℂ, (∀ v, 2 ≤ (z v).im) → (∏ v, (z v).im) = t →
      t ^ s * ‖hilbertOrdinaryAdelicForm H hN g z‖ < ε := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let f : S → (V → ℂ) → ℂ := fun g ↦ hilbertOrdinaryAdelicForm H hN g.val
  have hloc : IsLocallyConstant f :=
    (hilbertOrdinaryAdelicForm_cuspidal H hN).2.1.comp_continuous continuous_subtype_val
  have hfin := hloc.range_finite
  have he : ∀ᶠ t : ℝ in atTop, ∀ φ ∈ Set.range f, ∀ z : V → ℂ, (∀ v, 2 ≤ (z v).im) →
      (∏ v, (z v).im) = t → t ^ s * ‖φ z‖ < ε := by
    apply hfin.eventually_all.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨C,c,-,hc,h⟩ := hilbertOrdinaryAdelicForm_decay H hN g.val
    exact decay_of_exponential hc h s ε hε
  filter_upwards [he] with t ht
  intro g hg
  exact ht _ ⟨⟨g,hg⟩,rfl⟩

omit [IsTotallyReal F] in
private theorem unit_translate (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (g : G) {z : V → ℂ} (hz : z ∈ hilbertTube V) (u : (𝓞 F)ˣ) :
    ∃ γ ∈ intGL (Fin 2) (Ô F), hilbertOrdinaryAdelicForm H hN g z =
      hilbertOrdinaryAdelicForm H hN (γ * g) (fun v ↦ ((realEmb F v (u : F)) ^ 2 : ℝ) * z v) := by
  let w := u ^ 2
  let U : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom w
  let γ := diagGL (![U,1] : Fin 2 → Fˣ)
  let A := GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))
  have hint : A γ ∈ intGL (Fin 2) (Ô F) := by
    let v : (Ô F)ˣ := Units.map (algebraMap (𝓞 F) (Ô F)).toMonoidHom w
    refine ⟨diagGL (![v,1] : Fin 2 → (Ô F)ˣ), ?_⟩
    apply Units.ext
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [A,γ,v,U,GeneralLinearGroup.map_apply]
  obtain ⟨-,b,hlev,-⟩ := H.2.2.choose_spec.1
  have he := hilbertAdelicValue_rational hlev hN γ g hz
  have hpt : hilbertMobius (realEmb F) γ z = fun v ↦ ((realEmb F v (u : F)) ^ 2 : ℝ) * z v := by
    funext i
    simp [hilbertMobius, chartVec, γ, U, w, ← RingOfIntegers.coe_eq_algebraMap]
  refine ⟨A γ,hint,?_⟩
  simpa [hilbertOrdinaryAdelicForm,hpt,γ,chartVec,A] using he

/-- At arbitrary positive imaginary coordinates the entire form decays faster
than any real power of the product height, uniformly on compact finite frames. -/
theorem hilbertOrdinaryAdelicForm_rapid_decay (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (S : Set G) (hS : IsCompact S) (s ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ g ∈ S, ∀ z ∈ hilbertTube V, (∏ v, (z v).im) = t →
      t ^ s * ‖hilbertOrdinaryAdelicForm H hN g z‖ < ε := by
  let U : Set G := intGL (Fin 2) (Ô F)
  obtain ⟨T,-,hb⟩ := hilbert_exists_balancing_unit F
  filter_upwards [eventually_ge_atTop T, compact_frame_decay H hN (U * S)
    ((isCompact_intGL isCompact_Ô).mul hS) s ε hε] with t ht h
  intro g hg z hz he
  obtain ⟨u,hu,he'⟩ := hb (fun v ↦ (z v).im) hz (he.symm ▸ ht)
  obtain ⟨γ,hγ,eq⟩ := unit_translate H hN g hz u
  rw [eq]
  apply h _ (Set.mul_mem_mul hγ hg)
  · simpa only [Complex.im_ofReal_mul] using hu
  · simpa only [Complex.im_ofReal_mul] using he'.trans he

end ERH.DKRibet
