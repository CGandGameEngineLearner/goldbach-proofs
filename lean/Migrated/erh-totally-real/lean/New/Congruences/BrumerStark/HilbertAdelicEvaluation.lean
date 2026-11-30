import New.Congruences.BrumerStark.HilbertAdelicMark
import New.BrumerStark.OrdinaryCuspFamily

/-!
# Evaluation of a marked Hilbert form in a finite adelic frame

The mark lifts the last standard row modulo the level. Congruence of the original
form gives independence of the rational lift and right invariance under Γ₁(N).
-/

noncomputable section

open New New.BrumerStark NumberField Matrix
open scoped Classical Pointwise nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] (emb : ι → F →+* ℝ)

/-- The O-linear evaluation of a rational row in the Hilbert chart. -/
def hilbertChartRow (z : ι → ℂ) : (Fin 2 → F) →ₗ[𝓞 F] EmbSpace emb where
  toFun x := chartVec emb z (x 0) (x 1)
  map_add' _ _ := chartVec_add emb z _ _ _ _
  map_smul' a _ := chartVec_smul emb z a _ _

private theorem lastRow_integral :
    (![0, 1] : Fin 2 → 𝔸f F) ∈ hilbertIntegralRows F (Fin 2) := by
  intro j
  fin_cases j <;> simp

/-- The finite adelic evaluation of the marked lattice form at the holomorphic parameter z. -/
def hilbertAdelicValue {N : Ideal (𝓞 F)} (hN : N ≠ ⊥)
    (Φ : Submodule (𝓞 F) (EmbSpace emb) → EmbSpace emb → ℂ)
    (g : GL (Fin 2) (𝔸f F)) (z : ι → ℂ) : ℂ :=
  Φ ((hilbertFrameLattice g).map (hilbertChartRow emb z))
    (hilbertChartRow emb z (exists_hilbert_level_representative g hN lastRow_integral).choose)

variable {emb} {N : Ideal (𝓞 F)} {D : FractionalIdeal (𝓞 F)⁰ F} {k : ℤ}
  {χ : Ideal (𝓞 F) → ℂ} {Φ : Submodule (𝓞 F) (EmbSpace emb) → EmbSpace emb → ℂ}
  {c c₀ : FractionalIdeal (𝓞 F)⁰ F → ℂ}

/-- Evaluate at any rational representative of the congruence class of the last row. -/
theorem hilbertAdelicValue_eq_of_lift (hΦ : IsLevelForm emb N D k χ Φ c c₀) (hN : N ≠ ⊥)
    (g : GL (Fin 2) (𝔸f F)) (z : ι → ℂ) {x : Fin 2 → F}
    (hx : hilbertFrameCoordinates g x - ![0,1] ∈ N • hilbertIntegralRows F (Fin 2)) :
    hilbertAdelicValue emb hN Φ g z =
      Φ ((hilbertFrameLattice g).map (hilbertChartRow emb z)) (chartVec emb z (x 0) (x 1)) := by
  let h := exists_hilbert_level_representative g hN lastRow_integral
  apply hΦ.congr
  change hilbertChartRow emb z h.choose - hilbertChartRow emb z x ∈ _
  rw [← map_sub, ← Submodule.map_smul'']
  refine ⟨_, (hilbert_frame_mem_level_iff g hN _).2 ?_, rfl⟩
  rw [map_sub]
  simpa only [sub_sub_sub_cancel_right] using sub_mem h.choose_spec.2 hx

/-- The finite variable has the full Γ₁(N) stabilizer for every nonzero ideal level. -/
theorem hilbertAdelicValue_mul (hΦ : IsLevelForm emb N D k χ Φ c c₀) (hN : N ≠ ⊥)
    (g t : GL (Fin 2) (𝔸f F)) (ht : t ∈ hilbertFrameLevel N ![0,1]) (z : ι → ℂ) :
    hilbertAdelicValue emb hN Φ (g * t) z = hilbertAdelicValue emb hN Φ g z := by
  obtain ⟨x, -, hx⟩ := exists_hilbert_level_representative g hN lastRow_integral
  obtain ⟨y, -, hy⟩ := exists_hilbert_level_representative (g*t) hN lastRow_integral
  rw [hilbertAdelicValue_eq_of_lift hΦ hN _ _ hy, hilbertAdelicValue_eq_of_lift hΦ hN _ _ hx,
    hilbertFrameLattice_mul _ _ ht.1]
  apply hΦ.congr
  change hilbertChartRow emb z y - hilbertChartRow emb z x ∈ _
  rw [← map_sub, ← Submodule.map_smul'']
  have hxy : y - x ∈ N • hilbertFrameLattice g := by
    simpa only [neg_sub] using neg_mem (hilbert_mark_right_congr hN g t ht hx hy)
  exact ⟨_, hxy, rfl⟩

end ERH.DKRibet
