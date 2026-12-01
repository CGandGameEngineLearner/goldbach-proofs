import New.Congruences.BrumerStark.HilbertFullAdelicGroup

/-! # Simultaneous evaluation of finitely many Hilbert translates

Strong approximation for SL₂ on the intersection of conjugate marked levels puts
the entire list of finite translates on one determinant component. A single rational
change of archimedean frame works for the whole list and for every sign pattern.
-/

noncomputable section
open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix
open scoped Classical

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "GL₂" => GL (Fin 2)
local notation "rat" => GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))

/-- A common positive archimedean frame and determinant idele suffice to evaluate
all of the specified translates of the localized vector at an arbitrary group element. -/
theorem hilbertFullGroupValue_simultaneous (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    {I : Type*} [Finite I] (b : I → GL₂ (𝔸f F)) (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) :
    ∃ (y : V → GL₂ ℝ) (u : (𝔸f F)ˣ), (∀ v, 0 < (y v).det.val) ∧
      ∀ i, hilbertFullGroupValue H hN x (g * b i) =
        hilbertFullGroupValue H hN y (diagGL ![u,1] * b i) := by
  let J := hilbertFrameLevel N (![0,1] : Fin 2 → 𝔸f F)
  let U := ⨅ i, J.comap (MulAut.conj (b i)⁻¹).toMonoidHom
  have hU : U.IsOpen := by
    change IsOpen (U : Set (GL₂ (𝔸f F)))
    dsimp only [U]
    rw [Subgroup.coe_iInf]
    apply isOpen_iInter_of_finite
    intro i
    apply (isOpen_hilbertFrameLevel N hN ![0,1]).preimage
    change Continuous (fun j : GL₂ (𝔸f F) ↦ (b i)⁻¹ * j * ((b i)⁻¹)⁻¹)
    fun_prop
  obtain ⟨δ, hδ⟩ := hilbert_exists_positive_translate x
  let X := hilbertRealTranslate δ x
  let g' := rat δ * g
  let d := diagGL (![g'.det,1] : Fin 2 → (𝔸f F)ˣ)
  have hd : g'.det = d.det := by apply Units.ext; simp [d, GeneralLinearGroup.val_det_apply]
  obtain ⟨γ, hγ, t, ht, hg⟩ := hilbert_rational_level_decomposition g' d hd U hU
  let y := hilbertRealTranslate γ⁻¹ X
  have hy (v : V) : 0 < (y v).det.val := by
    have hX : 0 < (X v).det.val := hδ v
    simpa only [y, hilbertRealTranslate, map_mul, GeneralLinearGroup.map_det, map_inv, hγ,
      inv_one, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one, map_one, one_mul] using! hX
  refine ⟨y, g'.det, hy, fun i ↦ ?_⟩
  have hx : (fun v ↦ GeneralLinearGroup.map (realEmb F v) γ * y v) = X := by
    funext v
    simp [y, hilbertRealTranslate]
  have hk : (b i)⁻¹ * t * b i ∈ J := by
    simpa only [Subgroup.mem_comap, MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv] using!
      (Subgroup.mem_iInf.mp ht i)
  calc hilbertFullGroupValue H hN x (g * b i) =
        hilbertFullGroupValue H hN X (g' * b i) := by
          simpa only [g', mul_assoc] using! (hilbertFullGroupValue_rational H hN δ x (g * b i)).symm
    _ = hilbertFullGroupValue H hN X ((rat γ * (d * b i)) * ((b i)⁻¹ * t * b i)) := by
          rw [hg]
          congr 1
          group
    _ = hilbertFullGroupValue H hN X (rat γ * (d * b i)) := hilbertFullGroupValue_level H hN _ _ _ hk
    _ = hilbertFullGroupValue H hN y (d * b i) := by
          simpa only [hx] using hilbertFullGroupValue_rational H hN γ y (d * b i)

end ERH.DKRibet
