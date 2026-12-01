import New.Congruences.BrumerStark.HilbertIdealFrame
import New.Congruences.BrumerStark.HilbertRationalFrame
import New.BrumerStark.HilbertExpansionUnique

/-!
# Finite adelization of the actual ordinary Hilbert cusp point

At an ideal-class frame the evaluation agrees with the original marked form for
all parameters. For the chart of the different, uniqueness of the Fourier
expansion and normalization at the unit ideal imply nonvanishing on the tube.
-/

noncomputable section
open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix FractionalIdeal
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "GL₂" => GL (Fin 2)

/-- A finite frame for the component with fractional ideal A. -/
def hilbertComponentFrame (A : FIˣ) : GL₂ (𝔸f F) := (exists_hilbert_chart_frame A).choose

/-- The marked evaluation on any frame with the given chart lattice and exact mark. -/
theorem hilbertAdelicValue_chart {ι : Type} [Fintype ι] {emb : ι → F →+* ℝ}
    {N : Ideal (𝓞 F)} {D : FI} {k : ℤ} {χ : Ideal (𝓞 F) → ℂ}
    {Φ : Submodule (𝓞 F) (EmbSpace emb) → EmbSpace emb → ℂ} {c c₀ : FI → ℂ}
    (hΦ : IsLevelForm emb N D k χ Φ c c₀) (hN : N ≠ ⊥) (A : FIˣ)
    (g : GL₂ (𝔸f F))
    (hL : ∀ x : Fin 2 → F, x ∈ hilbertFrameLattice g ↔ x 0 ∈ A.val ∧ x 1 ∈ (1 : FI))
    (he : hilbertFrameCoordinates g ![0,1] = ![0,1]) (z : ι → ℂ) :
    hilbertAdelicValue emb hN Φ g z = Φ (chartLattice emb A.val 1 z) (oneVec emb) := by
  have hx : hilbertFrameCoordinates g ![0,1] - ![0,1] ∈ N • hilbertIntegralRows F (Fin 2) := by
    rw [he, sub_self]; exact zero_mem _
  rw [hilbertAdelicValue_eq_of_lift hΦ hN g z hx]
  congr 1
  · ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x 0, ((hL x).1 hx).1, x 1, ((hL x).1 hx).2, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨![a,b], (hL _).2 ⟨ha, hb⟩, rfl⟩
  · exact chartVec_zero_one emb z

/-- On every ideal component the adelic evaluation recovers the original marked chart. -/
theorem hilbertAdelicValue_component {ι : Type} [Fintype ι] {emb : ι → F →+* ℝ}
    {N : Ideal (𝓞 F)} {D : FI} {k : ℤ} {χ : Ideal (𝓞 F) → ℂ}
    {Φ : Submodule (𝓞 F) (EmbSpace emb) → EmbSpace emb → ℂ} {c c₀ : FI → ℂ}
    (hΦ : IsLevelForm emb N D k χ Φ c c₀) (hN : N ≠ ⊥) (A : FIˣ) (z : ι → ℂ) :
    hilbertAdelicValue emb hN Φ (hilbertComponentFrame A) z =
      Φ (chartLattice emb A.val 1 z) (oneVec emb) :=
  hilbertAdelicValue_chart hΦ hN A _ (exists_hilbert_chart_frame A).choose_spec.1
    (exists_hilbert_chart_frame A).choose_spec.2 z

variable [IsTotallyReal F] {K : Type*} [NormedField K] {ι : K →+* ℂ}
  {p k : ℕ} {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}

/-- Finite adelization of the form in stabilizedPoint, using precisely its marking and level. -/
def hilbertOrdinaryAdelicForm (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥) :
    GL₂ (𝔸f F) → (V → ℂ) → ℂ :=
  hilbertAdelicValue (realEmb F) hN H.2.2.choose

/-- The stabilized ordinary Hilbert eigensystem has a nonzero adelic realization. Its
finite variable is locally constant of level Γ₁(N); each ideal-class component is the
original holomorphic cusp form after every rational cusp change. -/
theorem hilbertOrdinaryAdelicForm_cuspidal (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥) :
    (∃ g z, z ∈ hilbertTube V ∧ hilbertOrdinaryAdelicForm H hN g z ≠ 0) ∧
    IsLocallyConstant (hilbertOrdinaryAdelicForm H hN) ∧
    ∀ A : FIˣ, let f := hilbertOrdinaryAdelicForm H hN (hilbertComponentFrame A)
      DifferentiableOn ℂ f (hilbertTube V) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) F, (∀ v, 0 < realEmb F v M.det) →
        ∃ (J : FIˣ) (b : F → ℂ), HasExpansion (realEmb F) (slash k M f) b ∧
          ∀ ξ, b ξ ≠ 0 → ξ ∈ J.val ∧ ∀ v, 0 < realEmb F v ξ := by
  let Φ := H.2.2.choose
  obtain ⟨hcusp, c, hlev, hc⟩ := H.2.2.choose_spec.1
  have component (A : FIˣ) : hilbertOrdinaryAdelicForm H hN (hilbertComponentFrame A) =
      fun z ↦ Φ (chartLattice (realEmb F) A.val 1 z) (oneVec (realEmb F)) :=
    funext fun z ↦ hilbertAdelicValue_component hlev hN A z
  refine ⟨?_, ?_, fun A ↦ ?_⟩
  · let D := dual ℤ ℚ (1 : FI)
    have hD : D ≠ 0 := dual_ne_zero ℤ ℚ one_ne_zero
    let A : FIˣ := (Units.mk0 D hD)⁻¹
    have hDA : D * A.val = 1 := mul_inv_cancel₀ hD
    by_contra! h
    have he : HasExpansion (realEmb F) (fun _ ↦ 0) (stdCoeff (realEmb F) D c 0 A.val) := by
      intro z hz
      have ez := h (hilbertComponentFrame A) z hz
      rw [component] at ez
      exact ez ▸ hlev.expansion A.val A.ne_zero z hz
    let v : FinPlace F := Classical.ofNonempty
    let := v.isMaximal
    let := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    have hcoeff := HasExpansion.eq_zero_of_support (realEmb F) v.asIdeal v.ne_bot hD
      (fun _ hb ξ ↦ mem_dual_mul_inv_iff F hb ξ) A.ne_zero he
      (stdCoeff_support (realEmb F) D c 0 A.val) 1
    have hm : (1 : F) ∈ D * A.val := by rw [hDA]; exact one_mem_one _
    rw [stdCoeff_of_mem _ _ _ _ _ one_ne_zero ⟨hm, fun i ↦ by simp⟩, hDA, map_one,
      inv_one, one_mul] at hcoeff
    have h1 := hc 1 one_ne_zero
    change c ((1 : Ideal (𝓞 F)) : FI) = ι (a 1) at h1
    rw [H.1, map_one, Ideal.one_eq_top, coeIdeal_top, hcoeff] at h1
    exact zero_ne_one h1
  · apply isLocallyConstant_of_eventually_mul
    filter_upwards [(isOpen_hilbertFrameLevel N hN (![0,1] : Fin 2 → 𝔸f F)).mem_nhds (one_mem _)]
      with t ht g
    exact funext (hilbertAdelicValue_mul hlev hN g t ht)
  · simpa only [component] using hcusp A

end ERH.DKRibet
