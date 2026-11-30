import New.Congruences.BrumerStark.HilbertCuspFiniteComponents
import New.Congruences.BrumerStark.HilbertCuspReduction

/-! # Positive representatives for the Hilbert adelic quotient -/

noncomputable section

open New NumberField Matrix New.BrumerStark
open scoped Classical Pointwise

namespace ERH.DKRibet
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "Gℝ" => GL (Fin 2) ℝ
local notation "rat" => GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))

private theorem finite_positive_translates :
    ∃ B : Set G, B.Finite ∧ ∀ x : V → Gℝ, ∃ δ : GL (Fin 2) F,
      rat δ ∈ B ∧ ∀ v, 0 < (hilbertRealTranslate δ x v).det.val := by
  let places := EisensteinCusp.realPlaceEmbedding (F := F)
  choose u hu using fun e : V → ℤˣ ↦ exists_sign_eq_real (fun σ ↦ e (places.symm σ))
  let d (e : V → ℤˣ) := diagGL (![u e,1] : Fin 2 → Fˣ)
  refine ⟨Set.range (fun e ↦ rat (d e)), Set.finite_range _, fun x ↦ ?_⟩
  let e (v : V) : ℤˣ := if 0 < (x v).det.val then 1 else -1
  refine ⟨d e,Set.mem_range_self e,fun v ↦ ?_⟩
  have hdet : (d e).det = u e := by apply Units.ext; simp [d, GeneralLinearGroup.val_det_apply]
  have hv := hu e (places v)
  rw [places.symm_apply_apply] at hv
  change 0 < (e v : ℝ) * realEmb F v (u e).val at hv
  simp only [hilbertRealTranslate, map_mul, Units.val_mul, GeneralLinearGroup.map_det, hdet, Units.coe_map,
    MonoidHom.coe_ofClass]
  by_cases h : 0 < (x v).det.val
  · rw [show e v = 1 from ite_eq_left h] at hv
    exact mul_pos (by simpa using hv) h
  · rw [show e v = -1 from ite_eq_right h] at hv
    exact mul_pos_of_neg_of_neg (by simpa using hv) (lt_of_le_of_ne (le_of_not_gt h) (x v).det.ne_zero)

/-- A rational translate brings every adelic frame to the positive real
component, a fixed compact finite set, and uniformly positive product height. -/
theorem hilbert_adelic_cusp_representatives :
    ∃ (c : ℝ) (S : Set G), 0 < c ∧ IsCompact S ∧ ∀ (x : V → Gℝ) (t : G),
      ∃ δ : GL (Fin 2) F, rat δ * t ∈ S ∧
        (∀ v, 0 < (hilbertRealTranslate δ x v).det.val) ∧ c ≤ hilbertCuspHeight (hilbertRealTranslate δ x) := by
  obtain ⟨Q,hQ,finiteRep⟩ := hilbert_exists_compact_finite_representatives F
  obtain ⟨B,hB,correct⟩ := finite_positive_translates F
  obtain ⟨m,c,S,hm,hc,hS,reduce⟩ := hilbert_exists_cusp_reduction (F := F)
  refine ⟨c,S * (B * Q),hc,hS.mul (hB.isCompact.mul hQ),fun x t ↦ ?_⟩
  obtain ⟨α,hα⟩ := finiteRep t
  obtain ⟨β,hβ,pos⟩ := correct (hilbertRealTranslate α x)
  let X := hilbertRealTranslate β (hilbertRealTranslate α x)
  obtain ⟨γ,hdet,hγ,hx⟩ := reduce X
  have hre : hilbertRealTranslate (γ * (β * α)) x = hilbertRealTranslate γ X := by
    funext v
    simp [X, hilbertRealTranslate, mul_assoc]
  refine ⟨γ * (β * α), ?_,hre ▸ ?_, hre ▸ hx⟩
  · simp only [map_mul, mul_assoc]
    exact Set.mul_mem_mul hγ (Set.mul_mem_mul hβ hα)
  · intro v
    have hp : 0 < (X v).det.val := pos v
    simpa only [hilbertRealTranslate, map_mul, GeneralLinearGroup.map_det, Units.val_mul,
      Units.coe_map, MonoidHom.coe_ofClass, hdet, map_natCast] using!
      mul_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m) hp

end ERH.DKRibet
