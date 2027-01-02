import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralWordRep
import Conjectures.EdgePublic.FerroThermalTraceUniformBound.DyadicBound

/-
Weight-space representation, 2-color fixed-particle sector representation,
heat-kernel trace monotonicity, and fixed-particle Clebsch-Gordan basis
for FerroCoolingBridgeWindow.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Matrix
open scoped Classical ComplexOrder

open Conjectures.EdgePublic.FerroThermalTraceUniformBound
  (MergeTree ChainIdx BasisIdx chainD chainM
   treeBasisVec treeOrthonormalBasis treeSpinChain
   treeEnergy treeGeomProd sum_exp_neg_treeEnergy_le
   two_mul_chainD_add_chainM sZ)

/-! ### Weight-space representation and embedding -/

/-- Subtype of words of exact color-count profile `nu`. -/
abbrev WeightWord (X : Type*) [Fintype X] (N : ℕ) (nu : Fin N → ℕ) :=
  {w : FerroPermCmp.Word X N // FerroPermCmp.colorCount w = nu}

lemma colorCount_comp_perm {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}
    (w : FerroPermCmp.Word X N) (σ : Equiv.Perm X) :
    FerroPermCmp.colorCount (w ∘ ⇑σ) = FerroPermCmp.colorCount w := by
  funext c
  unfold FerroPermCmp.colorCount
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h; exact σ.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨σ⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hy]⟩, by simp⟩

/-- Unitary permutation representation of `Perm X` on words of exact weight `nu`. -/
def weightRep (X : Type*) [Fintype X] [DecidableEq X] {N : ℕ} (_hN : 1 ≤ N)
    (nu : Fin N → ℕ) (hne : Nonempty (WeightWord X N nu)) :
    URep (Equiv.Perm X) :=
  let e : Fin (Fintype.card (WeightWord X N nu)) ≃ WeightWord X N nu :=
    (Fintype.equivFin (WeightWord X N nu)).symm
  { dim := Fintype.card (WeightWord X N nu)
    dim_pos := Fintype.card_pos
    mat := fun σ => Matrix.of fun i j => if (e j).1 = (e i).1 ∘ ⇑σ then (1 : ℂ) else 0
    map_one := by
      ext i j
      simp only [Matrix.of_apply, Equiv.Perm.coe_one, Function.comp_id, Matrix.one_apply]
      have hiff : (e j).1 = (e i).1 ↔ i = j := by
        constructor
        · intro h; exact (e.injective (Subtype.ext h)).symm
        · intro h; subst h; rfl
      simp [hiff]
    map_mul := fun σ₁ σ₂ => by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply]
      let mid : WeightWord X N nu := ⟨(e i).1 ∘ ⇑σ₁, by rw [colorCount_comp_perm, (e i).2]⟩
      rw [Finset.sum_eq_single (e.symm mid)]
      · simp only [e.apply_symm_apply, mid, ite_true, one_mul]
        have hcomp : ((e i).1 ∘ ⇑σ₁) ∘ ⇑σ₂ = (e i).1 ∘ ⇑(σ₁ * σ₂) := by funext x; rfl
        rw [hcomp]
      · intro k _ hk
        have hne' : (e k).1 ≠ (e i).1 ∘ ⇑σ₁ := fun h =>
          hk (e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext h))
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    unitary := fun σ => by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      let mid : WeightWord X N nu := ⟨(e i).1 ∘ ⇑σ⁻¹, by rw [colorCount_comp_perm, (e i).2]⟩
      rw [Finset.sum_eq_single (e.symm mid)]
      · have h1 : (e (e.symm mid)).1 ∘ ⇑σ = (e i).1 := by
          rw [e.apply_symm_apply]; funext x; simp [mid, Function.comp_apply]
        rw [h1, ite_eq_left_iff.mpr (fun h => absurd rfl h), star_one, one_mul]
        have hiff : ((e j).1 = (e i).1) ↔ i = j :=
          ⟨fun h => (e.injective (Subtype.ext h)).symm, fun h => by subst h; rfl⟩
        rw [if_congr hiff rfl rfl]
      · intro k _ hk
        have hne' : (e i).1 ≠ (e k).1 ∘ ⇑σ := fun h =>
          hk (e.injective (by
            rw [e.apply_symm_apply]; apply Subtype.ext
            funext x; have hx := congr_fun h (σ⁻¹ x); simpa [mid, Function.comp_apply] using hx.symm))
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h }

/-- Canonical equivalence `Fin (weightRep ...).dim ≃ WeightWord X N nu`. -/
def weightEquiv (X : Type*) [Fintype X] [DecidableEq X] {N : ℕ} (hN : 1 ≤ N)
    (nu : Fin N → ℕ) (hne : Nonempty (WeightWord X N nu)) :
    Fin (weightRep X hN nu hne).dim ≃ WeightWord X N nu :=
  (Fintype.equivFin (WeightWord X N nu)).symm

lemma weightRep_mat_apply {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (hN : 1 ≤ N)
    (nu : Fin N → ℕ) (hne : Nonempty (WeightWord X N nu))
    (σ : Equiv.Perm X) (i j : Fin (weightRep X hN nu hne).dim) :
    (weightRep X hN nu hne).mat σ i j =
      if (weightEquiv X hN nu hne j).1 = (weightEquiv X hN nu hne i).1 ∘ ⇑σ then (1 : ℂ) else 0 := rfl

lemma weightRep_trace_mat {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (hN : 1 ≤ N)
    (nu : Fin N → ℕ) (hne : Nonempty (WeightWord X N nu)) (σ : Equiv.Perm X) :
    ((weightRep X hN nu hne).mat σ).trace =
      ((Finset.univ.filter fun w : FerroPermCmp.Word X N =>
        FerroPermCmp.colorCount w = nu ∧ w = w ∘ ⇑σ).card : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, weightRep_mat_apply]
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun i _ => (weightEquiv X hN nu hne i).1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨(weightEquiv X hN nu hne i).2, hi⟩
  · intro i₁ _ i₂ _ h
    exact (weightEquiv X hN nu hne).injective (Subtype.ext h)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    let sw : WeightWord X N nu := ⟨w, hw.1⟩
    refine ⟨(weightEquiv X hN nu hne).symm sw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [(weightEquiv X hN nu hne).apply_symm_apply]; exact hw.2
    · rw [(weightEquiv X hN nu hne).apply_symm_apply]

/-- Isometric intertwiner embedding `weightRep` into `wordRep`. -/
def weightRepEmbed (X : Type*) [Fintype X] [DecidableEq X] {N : ℕ} (hN : 1 ≤ N)
    (nu : Fin N → ℕ) (hne : Nonempty (WeightWord X N nu)) :
    Matrix (Fin (wordRep X N hN).dim) (Fin (weightRep X hN nu hne).dim) ℂ :=
  Matrix.of fun r c =>
    if wordEquiv X N hN r = (weightEquiv X hN nu hne c).1 then (1 : ℂ) else 0

lemma weightRepEmbed_orth {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (hN : 1 ≤ N)
    (nu : Fin N → ℕ) (hne : Nonempty (WeightWord X N nu)) :
    (weightRepEmbed X hN nu hne)ᴴ * weightRepEmbed X hN nu hne = 1 := by
  ext c₁ c₂
  simp only [weightRepEmbed, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ((wordEquiv X N hN).symm (weightEquiv X hN nu hne c₁).1)]
  · simp only [(wordEquiv X N hN).apply_symm_apply, ite_true, star_one, one_mul]
    have hiff : (weightEquiv X hN nu hne c₁).1 = (weightEquiv X hN nu hne c₂).1 ↔ c₁ = c₂ :=
      ⟨fun h => (weightEquiv X hN nu hne).injective (Subtype.ext h), fun h => by subst h; rfl⟩
    rw [if_congr hiff rfl rfl]
  · intro r _ hr
    have hne' : wordEquiv X N hN r ≠ (weightEquiv X hN nu hne c₁).1 := fun h =>
      hr ((wordEquiv X N hN).injective (by rw [h, (wordEquiv X N hN).apply_symm_apply]))
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma weightRepEmbed_intertwine {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (hN : 1 ≤ N)
    (nu : Fin N → ℕ) (hne : Nonempty (WeightWord X N nu)) (σ : Equiv.Perm X) :
    (wordRep X N hN).mat σ * weightRepEmbed X hN nu hne =
      weightRepEmbed X hN nu hne * (weightRep X hN nu hne).mat σ := by
  ext r c
  simp only [Matrix.mul_apply, weightRepEmbed, Matrix.of_apply]
  rw [Finset.sum_eq_single ((wordEquiv X N hN).symm (wordEquiv X N hN r ∘ ⇑σ))]
  · rw [wordRep_mat_apply]
    simp only [(wordEquiv X N hN).apply_symm_apply, ite_true, one_mul]
    by_cases hmem : FerroPermCmp.colorCount (wordEquiv X N hN r) = nu
    · let sw : WeightWord X N nu := ⟨wordEquiv X N hN r, hmem⟩
      rw [Finset.sum_eq_single ((weightEquiv X hN nu hne).symm sw)]
      · rw [weightRep_mat_apply]
        simp only [(weightEquiv X hN nu hne).apply_symm_apply, sw, ite_true, one_mul]
        have hiff : (wordEquiv X N hN r ∘ ⇑σ = (weightEquiv X hN nu hne c).1) ↔
            ((weightEquiv X hN nu hne c).1 = wordEquiv X N hN r ∘ ⇑σ) := eq_comm
        rw [if_congr hiff rfl rfl]
      · intro k _ hk
        have hne' : wordEquiv X N hN r ≠ (weightEquiv X hN nu hne k).1 := fun h =>
          hk ((weightEquiv X hN nu hne).injective (by rw [(weightEquiv X hN nu hne).apply_symm_apply]; exact Subtype.ext h.symm))
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hL : wordEquiv X N hN r ∘ ⇑σ ≠ (weightEquiv X hN nu hne c).1 := fun h =>
        hmem (by rw [← colorCount_comp_perm (wordEquiv X N hN r) σ, h, (weightEquiv X hN nu hne c).2])
      simp only [hL, ite_false]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne' : wordEquiv X N hN r ≠ (weightEquiv X hN nu hne k).1 := fun h =>
        hmem (h ▸ (weightEquiv X hN nu hne k).2)
      simp [hne']
  · intro k _ hk
    rw [wordRep_mat_apply]
    have hne' : wordEquiv X N hN k ≠ wordEquiv X N hN r ∘ ⇑σ := fun h =>
      hk ((wordEquiv X N hN).injective (by rw [h, (wordEquiv X N hN).apply_symm_apply]))
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma weightRepEmbed_wt {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (hN : 1 ≤ N)
    (nu : Fin N → ℕ) (hne : Nonempty (WeightWord X N nu))
    (r : Fin (wordRep X N hN).dim) (c : Fin (weightRep X hN nu hne).dim)
    (h : FerroPermCmp.colorCount (wordEquiv X N hN r) ≠ nu) :
    weightRepEmbed X hN nu hne r c = 0 := by
  simp only [weightRepEmbed, Matrix.of_apply]
  have hne' : wordEquiv X N hN r ≠ (weightEquiv X hN nu hne c).1 := fun heq =>
    h (heq ▸ (weightEquiv X hN nu hne c).2)
  simp [hne']

/-- Any isometric intertwiner `Φ : ρ → wordRep` supported on `colorCount = nu` factors
isometrically through `weightRep X hN nu hne`. -/
lemma weightRep_factor_embed {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (hN : 1 ≤ N)
    (nu : Fin N → ℕ) (hne : Nonempty (WeightWord X N nu))
    {ρ : URep (Equiv.Perm X)}
    (Φ : Matrix (Fin (wordRep X N hN).dim) (Fin ρ.dim) ℂ)
    (hΦ_orth : Φᴴ * Φ = 1)
    (hΦ_int : ∀ σ : Equiv.Perm X, (wordRep X N hN).mat σ * Φ = Φ * ρ.mat σ)
    (hΦ_wt : ∀ (r : Fin (wordRep X N hN).dim) (c : Fin ρ.dim),
      FerroPermCmp.colorCount (wordEquiv X N hN r) ≠ nu → Φ r c = 0) :
    let Ψ := (weightRepEmbed X hN nu hne)ᴴ * Φ
    Ψᴴ * Ψ = 1 ∧ ∀ σ : Equiv.Perm X, (weightRep X hN nu hne).mat σ * Ψ = Ψ * ρ.mat σ := by
  intro Ψ
  let E := weightRepEmbed X hN nu hne
  let eW := wordEquiv X N hN
  let eν := weightEquiv X hN nu hne
  have hEEΦ : E * Eᴴ * Φ = Φ := by
    ext r c
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    by_cases hmem : FerroPermCmp.colorCount (wordEquiv X N hN r) = nu
    · let sw : WeightWord X N nu := ⟨wordEquiv X N hN r, hmem⟩
      rw [Finset.sum_eq_single ((weightEquiv X hN nu hne).symm sw)]
      · simp only [E, weightRepEmbed, Matrix.of_apply, (weightEquiv X hN nu hne).apply_symm_apply,
          sw, ite_true, one_mul]
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · simp [Matrix.conjTranspose_apply, (weightEquiv X hN nu hne).apply_symm_apply, sw]
        · intro r' _ hr'
          have hne' : wordEquiv X N hN r' ≠ wordEquiv X N hN r := fun h =>
            hr' ((wordEquiv X N hN).injective h)
          simp [Matrix.conjTranspose_apply, (weightEquiv X hN nu hne).apply_symm_apply, sw, hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        have hne' : wordEquiv X N hN r ≠ (weightEquiv X hN nu hne k).1 := fun h =>
          hk ((weightEquiv X hN nu hne).injective (by rw [(weightEquiv X hN nu hne).apply_symm_apply]; exact Subtype.ext h.symm))
        simp [E, weightRepEmbed, Matrix.of_apply, hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hΦ_wt r c hmem]
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only [E]
      rw [weightRepEmbed_wt hN nu hne r k hmem, zero_mul]
  refine ⟨?_, fun σ => ?_⟩
  · simp only [Ψ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Φᴴ * E * (Eᴴ * Φ) = Φᴴ * (E * Eᴴ * Φ) := by simp only [Matrix.mul_assoc]
      _ = Φᴴ * Φ := by rw [hEEΦ]
      _ = 1 := hΦ_orth
  · have hEstar : Eᴴ * (wordRep X N hN).mat σ = (weightRep X hN nu hne).mat σ * Eᴴ := by
      have h1 := congrArg Matrix.conjTranspose (weightRepEmbed_intertwine hN nu hne σ⁻¹)
      simp only [Matrix.conjTranspose_mul, (wordRep X N hN).mat_inv,
        (weightRep X hN nu hne).mat_inv, Matrix.conjTranspose_conjTranspose] at h1
      exact h1
    calc (weightRep X hN nu hne).mat σ * (Eᴴ * Φ)
        = ((weightRep X hN nu hne).mat σ * Eᴴ) * Φ := by simp only [Matrix.mul_assoc]
      _ = (Eᴴ * (wordRep X N hN).mat σ) * Φ := by rw [hEstar]
      _ = Eᴴ * ((wordRep X N hN).mat σ * Φ) := by simp only [Matrix.mul_assoc]
      _ = (Eᴴ * Φ) * ρ.mat σ := by rw [hΦ_int σ]; simp only [Matrix.mul_assoc]

/-! ### Two-color fixed-particle representation -/

/-- Spin configurations on `X` with exactly `p` sites taking value `false`. -/
abbrev TwoColorSector (X : Type*) [Fintype X] (p : ℕ) :=
  {η : X → Bool // (Finset.univ.filter fun x : X => η x = false).card = p}

lemma twoColorSector_nonempty {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ}
    (hp : p ≤ Fintype.card X) : Nonempty (TwoColorSector X p) := by
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset X)) (by simpa using hp)
  refine ⟨⟨fun x => decide (x ∉ S), ?_⟩⟩
  have heq : (Finset.univ.filter fun x : X => decide (x ∉ S) = false) = S := by
    ext x; simp
  rw [heq, hScard]

lemma falseCount_comp_perm {X : Type*} [Fintype X] [DecidableEq X]
    (η : X → Bool) (σ : Equiv.Perm X) :
    (Finset.univ.filter fun x : X => (η ∘ ⇑σ) x = false).card =
      (Finset.univ.filter fun x : X => η x = false).card := by
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h; exact σ.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨σ⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hy]⟩, by simp⟩

/-- Unitary permutation representation of `Perm X` on `TwoColorSector X p`. -/
def twoColorSectorRep (X : Type*) [Fintype X] [DecidableEq X] (p : ℕ)
    (hp : p ≤ Fintype.card X) : URep (Equiv.Perm X) :=
  haveI : Nonempty (TwoColorSector X p) := twoColorSector_nonempty hp
  let e : Fin (Fintype.card (TwoColorSector X p)) ≃ TwoColorSector X p :=
    (Fintype.equivFin (TwoColorSector X p)).symm
  { dim := Fintype.card (TwoColorSector X p)
    dim_pos := Fintype.card_pos
    mat := fun σ => Matrix.of fun i j => if (e j).1 = (e i).1 ∘ ⇑σ then (1 : ℂ) else 0
    map_one := by
      ext i j
      simp only [Matrix.of_apply, Equiv.Perm.coe_one, Function.comp_id, Matrix.one_apply]
      have hiff : (e j).1 = (e i).1 ↔ i = j :=
        ⟨fun h => (e.injective (Subtype.ext h)).symm, fun h => by subst h; rfl⟩
      simp [hiff]
    map_mul := fun σ₁ σ₂ => by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply]
      let mid : TwoColorSector X p := ⟨(e i).1 ∘ ⇑σ₁, by rw [falseCount_comp_perm, (e i).2]⟩
      rw [Finset.sum_eq_single (e.symm mid)]
      · simp only [e.apply_symm_apply, mid, ite_true, one_mul]
        have hcomp : ((e i).1 ∘ ⇑σ₁) ∘ ⇑σ₂ = (e i).1 ∘ ⇑(σ₁ * σ₂) := by funext x; rfl
        rw [hcomp]
      · intro k _ hk
        have hne' : (e k).1 ≠ (e i).1 ∘ ⇑σ₁ := fun h =>
          hk (e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext h))
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    unitary := fun σ => by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      let mid : TwoColorSector X p := ⟨(e i).1 ∘ ⇑σ⁻¹, by rw [falseCount_comp_perm, (e i).2]⟩
      rw [Finset.sum_eq_single (e.symm mid)]
      · have h1 : (e (e.symm mid)).1 ∘ ⇑σ = (e i).1 := by
          rw [e.apply_symm_apply]; funext x; simp [mid, Function.comp_apply]
        rw [h1, ite_eq_left_iff.mpr (fun h => absurd rfl h), star_one, one_mul]
        have hiff : ((e j).1 = (e i).1) ↔ i = j :=
          ⟨fun h => (e.injective (Subtype.ext h)).symm, fun h => by subst h; rfl⟩
        rw [if_congr hiff rfl rfl]
      · intro k _ hk
        have hne' : (e i).1 ≠ (e k).1 ∘ ⇑σ := fun h =>
          hk (e.injective (by
            rw [e.apply_symm_apply]; apply Subtype.ext
            funext x; have hx := congr_fun h (σ⁻¹ x); simpa [mid, Function.comp_apply] using hx.symm))
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h }

def twoColorSectorEquiv (X : Type*) [Fintype X] [DecidableEq X] (p : ℕ)
    (hp : p ≤ Fintype.card X) :
    Fin (twoColorSectorRep X p hp).dim ≃ TwoColorSector X p :=
  (Fintype.equivFin (TwoColorSector X p)).symm

lemma twoColorSectorRep_mat_apply {X : Type*} [Fintype X] [DecidableEq X] (p : ℕ)
    (hp : p ≤ Fintype.card X) (σ : Equiv.Perm X) (i j : Fin (twoColorSectorRep X p hp).dim) :
    (twoColorSectorRep X p hp).mat σ i j =
      if (twoColorSectorEquiv X p hp j).1 = (twoColorSectorEquiv X p hp i).1 ∘ ⇑σ then (1 : ℂ) else 0 := rfl

lemma twoColorSectorRep_trace_mat {X : Type*} [Fintype X] [DecidableEq X] (p : ℕ)
    (hp : p ≤ Fintype.card X) (σ : Equiv.Perm X) :
    ((twoColorSectorRep X p hp).mat σ).trace =
      ((Finset.univ.filter fun η : X → Bool =>
        (Finset.univ.filter fun x : X => η x = false).card = p ∧ η = η ∘ ⇑σ).card : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, twoColorSectorRep_mat_apply]
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun i _ => (twoColorSectorEquiv X p hp i).1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨(twoColorSectorEquiv X p hp i).2, hi⟩
  · intro i₁ _ i₂ _ h
    exact (twoColorSectorEquiv X p hp).injective (Subtype.ext h)
  · intro η hη
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη
    let sη : TwoColorSector X p := ⟨η, hη.1⟩
    refine ⟨(twoColorSectorEquiv X p hp).symm sη, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [(twoColorSectorEquiv X p hp).apply_symm_apply]; exact hη.2
    · rw [(twoColorSectorEquiv X p hp).apply_symm_apply]

/-! ### Heat-kernel series expansion and trace monotonicity -/

/-- Product of edge swaps along a sequence `seq : Fin m → ι`. -/
def swapWord {X ι : Type*} [DecidableEq X] (edge : ι → X × X) {m : ℕ} (seq : Fin m → ι) :
    Equiv.Perm X :=
  (List.finRange m).foldl
    (fun (a : Equiv.Perm X) i => a * Equiv.swap (edge (seq i)).1 (edge (seq i)).2) 1

private lemma list_finRange_succ_last' (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_finRange]
  by_cases hi : i < n
  · rw [List.getElem_append_left (by simp [hi]), List.getElem_map, List.getElem_finRange]
    ext; rfl
  · have hieq : i = n := by simp at hi1; omega
    subst hieq
    rw [List.getElem_append_right (by simp)]
    simp [Fin.last]

private lemma sum_mat_swapWord {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (ρ : URep (Equiv.Perm X)) (edge : ι → X × X) (m : ℕ) :
    ∑ seq : Fin m → ι, ρ.mat (swapWord edge seq) =
      (∑ e : ι, ρ.mat (Equiv.swap (edge e).1 (edge e).2)) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, Finset.univ_unique, Finset.sum_singleton]
    simp [swapWord, ρ.map_one]
  | succ m ih =>
    rw [pow_succ, ← ih]
    have hsplit : ∀ seq : Fin (m + 1) → ι,
        ρ.mat (swapWord edge seq) =
          ρ.mat (swapWord edge (fun i : Fin m => seq i.castSucc)) *
          ρ.mat (Equiv.swap (edge (seq (Fin.last m))).1 (edge (seq (Fin.last m))).2) := by
      intro seq
      unfold swapWord
      rw [list_finRange_succ_last', List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map, ρ.map_mul]
    simp_rw [hsplit]
    let φ : (Fin (m + 1) → ι) ≃ ((Fin m → ι) × ι) :=
      { toFun := fun seq => (fun i => seq i.castSucc, seq (Fin.last m))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun seq => by
          funext i
          exact Fin.lastCases (by simp [Fin.snoc]) (fun j => by simp [Fin.snoc]) i
        right_inv := fun ⟨f, x⟩ => by ext i <;> simp [Fin.snoc] }
    rw [Fintype.sum_equiv φ
      (fun seq => ρ.mat (swapWord edge (fun i : Fin m => seq i.castSucc)) *
        ρ.mat (Equiv.swap (edge (seq (Fin.last m))).1 (edge (seq (Fin.last m))).2))
      (fun p => ρ.mat (swapWord edge p.1) * ρ.mat (Equiv.swap (edge p.2).1 (edge p.2).2))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only; rw [← Finset.mul_sum]

private lemma graphLapAlg_swapWord_trace_sum {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (ρ : URep (Equiv.Perm X)) (edge : ι → X × X) (m : ℕ) :
    ∑ seq : Fin m → ι, (ρ.mat (swapWord edge seq)).trace.re =
      ∑ i : Fin ρ.dim,
        ((Fintype.card ι : ℝ) - 2 * (URep.evalAlg_isHermitian ρ (graphLapAlg_symm edge)).eigenvalues i) ^ m := by
  let hH := URep.evalAlg_isHermitian ρ (graphLapAlg_symm edge)
  let ev : Fin ρ.dim → ℝ := hH.eigenvalues
  let U : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := (hH.eigenvectorUnitary : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)
  have hU1 : U * Uᴴ = 1 := eigenvectorUnitary_mul_conjTranspose hH
  have hU2 : Uᴴ * U = 1 := eigenvectorUnitary_conjTranspose_mul hH
  let A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ :=
    ∑ e : ι, ρ.mat (Equiv.swap (edge e).1 (edge e).2)
  have hA_eq : A = ((Fintype.card ι : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) -
      (2 : ℂ) • URep.evalAlg ρ (graphLapAlg edge) := by
    rw [evalAlg_graphLapAlg, Finset.smul_sum]
    have hterm : ∀ e : ι,
        (2 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 - ρ.mat (Equiv.swap (edge e).1 (edge e).2))) =
        1 - ρ.mat (Equiv.swap (edge e).1 (edge e).2) := fun e => by
      rw [smul_smul]; norm_num
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    have hsm : (Fintype.card ι) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) =
        ((Fintype.card ι : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ]; simp
    rw [hsm]; dsimp only [A]; abel
  have hA_diag : A = U * Matrix.diagonal (fun i => (((Fintype.card ι : ℝ) - 2 * ev i : ℝ) : ℂ)) * Uᴴ := by
    rw [hA_eq, (hermFunc_id hH).symm]
    have h1 : ((Fintype.card ι : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) =
        U * Matrix.diagonal (fun _ => ((Fintype.card ι : ℝ) : ℂ)) * Uᴴ := by
      calc ((Fintype.card ι : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)
          = ((Fintype.card ι : ℝ) : ℂ) • (U * 1 * Uᴴ) := by rw [Matrix.mul_one, hU1]
        _ = U * (((Fintype.card ι : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * Uᴴ := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = U * Matrix.diagonal (fun _ => ((Fintype.card ι : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext i j; by_cases h : i = j <;> simp [h]
    have h2 : (2 : ℂ) • hermFunc hH id =
        U * Matrix.diagonal (fun i => (2 : ℂ) * (ev i : ℂ)) * Uᴴ := by
      unfold hermFunc
      change (2 : ℂ) • (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ) = _
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases h : i = j <;> simp [h]
    rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have hA_pow : ∀ k : ℕ, A ^ k =
      U * Matrix.diagonal (fun i => ((((Fintype.card ι : ℝ) - 2 * ev i) ^ k : ℝ) : ℂ)) * Uᴴ := by
    intro k; induction k with
    | zero =>
      simp only [pow_zero, Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
      exact hU1.symm
    | succ k ih =>
      rw [pow_succ, ih, hA_diag]
      calc U * Matrix.diagonal (fun i => ((((Fintype.card ι : ℝ) - 2 * ev i) ^ k : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (((Fintype.card ι : ℝ) - 2 * ev i : ℝ) : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i => ((((Fintype.card ι : ℝ) - 2 * ev i) ^ k : ℝ) : ℂ)) *
            (Uᴴ * U) * Matrix.diagonal (fun i => (((Fintype.card ι : ℝ) - 2 * ev i : ℝ) : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((((Fintype.card ι : ℝ) - 2 * ev i) ^ k : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => (((Fintype.card ι : ℝ) - 2 * ev i : ℝ) : ℂ))) * Uᴴ := by
              rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((((Fintype.card ι : ℝ) - 2 * ev i) ^ (k + 1) : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i j; by_cases h : i = j <;> simp [h, pow_succ]
  have hsum : (∑ seq : Fin m → ι, (ρ.mat (swapWord edge seq)).trace).re = (A ^ m).trace.re := by
    rw [← Matrix.trace_sum, sum_mat_swapWord]
  rw [← Complex.re_sum, hsum, hA_pow m, Matrix.trace_mul_cycle, hU2, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

/-- Series expansion of `Tr(exp(-t * H_ρ))` for any graph Laplacian and unitary rep `ρ`. -/
lemma graphLapAlg_exp_trace_eq_tsum {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (ρ : URep (Equiv.Perm X)) (edge : ι → X × X) (t : ℝ) :
    (hermFunc (URep.evalAlg_isHermitian ρ (graphLapAlg_symm edge))
      (fun x => Real.exp (-t * x))).trace.re =
      Real.exp (-(Fintype.card ι : ℝ) * t / 2) *
        ∑' m : ℕ, (t / 2) ^ m / (m.factorial : ℝ) *
          ∑ seq : Fin m → ι, (ρ.mat (swapWord edge seq)).trace.re := by
  let hH := URep.evalAlg_isHermitian ρ (graphLapAlg_symm edge)
  let ev : Fin ρ.dim → ℝ := hH.eigenvalues
  have htsum : ∑' m : ℕ, (t / 2) ^ m / (m.factorial : ℝ) *
        ∑ seq : Fin m → ι, (ρ.mat (swapWord edge seq)).trace.re =
      ∑ i : Fin ρ.dim, Real.exp ((t / 2) * ((Fintype.card ι : ℝ) - 2 * ev i)) := by
    have hterm : ∀ m : ℕ,
        (t / 2) ^ m / (m.factorial : ℝ) *
          ∑ seq : Fin m → ι, (ρ.mat (swapWord edge seq)).trace.re =
        ∑ i : Fin ρ.dim, ((t / 2) * ((Fintype.card ι : ℝ) - 2 * ev i)) ^ m / (m.factorial : ℝ) := by
      intro m; rw [graphLapAlg_swapWord_trace_sum ρ edge m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (fun i _ => Real.summable_pow_div_factorial _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [htsum, hermFunc_trace_re, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_add]
  congr 1; ring

/-- Active colors of an antitone weight `nu` with `∑ nu = N` satisfy `c < (N - nu 0) + 1`. -/
lemma antitone_active_color_lt {N : ℕ} (hN : 1 ≤ N) {nu : Fin N → ℕ}
    (hanti : Antitone nu) (hsum : ∑ c : Fin N, nu c = N)
    {c : Fin N} (hc : 0 < nu c) :
    c.val < (N - nu ⟨0, hN⟩) + 1 := by
  by_contra hge
  push Not at hge
  let z0 : Fin N := ⟨0, hN⟩
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N => 0 < j.val ∧ j.val ≤ c.val
  have hS_sub : S ⊆ Finset.univ.erase z0 := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq; rw [heq] at hj; simp [z0] at hj
  have hS_card : S.card = c.val := by
    have hbij : S.card = (Finset.Icc 1 c.val).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Icc.mpr ⟨by omega, hj.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hlt : k < N := lt_of_le_of_lt hk.2 c.isLt
        exact ⟨⟨k, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1, hk.2⟩, rfl⟩
    rw [hbij, Nat.card_Icc]; omega
  have hge_one : ∀ j ∈ S, 1 ≤ nu j := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hle : j ≤ c := hj.2
    have := hanti hle
    omega
  have hsum_tail : ∑ j ∈ Finset.univ.erase z0, nu j = N - nu ⟨0, hN⟩ := by
    have h1 := Finset.add_sum_erase Finset.univ nu (Finset.mem_univ z0)
    rw [hsum] at h1
    change nu ⟨0, hN⟩ + ∑ j ∈ Finset.univ.erase z0, nu j = N at h1
    omega
  have hlow : c.val ≤ ∑ j ∈ Finset.univ.erase z0, nu j := by
    calc c.val = S.card := hS_card.symm
      _ = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ j ∈ S, nu j := Finset.sum_le_sum hge_one
      _ ≤ ∑ j ∈ Finset.univ.erase z0, nu j :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => Nat.zero_le _
  omega

/-- Fiber-size bound comparing fixed words of weight `nu` to fixed 2-color configurations of
`p = N - nu 0` particles. -/
lemma card_weight_fix_le_twoColor_fix {X : Type*} [Fintype X] [DecidableEq X]
    {N : ℕ} (hN : 1 ≤ N) (hcard : Fintype.card X = N)
    {nu : Fin N → ℕ} (hanti : Antitone nu) (hsum : ∑ c : Fin N, nu c = N)
    (σ : Equiv.Perm X) :
    (Finset.univ.filter fun w : FerroPermCmp.Word X N =>
      FerroPermCmp.colorCount w = nu ∧ w = w ∘ ⇑σ).card ≤
      ((N - nu ⟨0, hN⟩) + 1) ^ (N - nu ⟨0, hN⟩) *
        (Finset.univ.filter fun η : X → Bool =>
          (Finset.univ.filter fun x : X => η x = false).card = N - nu ⟨0, hN⟩ ∧
          η = η ∘ ⇑σ).card := by
  let z0 : Fin N := ⟨0, hN⟩
  let p : ℕ := N - nu z0
  let Wfix := Finset.univ.filter fun w : FerroPermCmp.Word X N =>
    FerroPermCmp.colorCount w = nu ∧ w = w ∘ ⇑σ
  let Sfix := Finset.univ.filter fun η : X → Bool =>
    (Finset.univ.filter fun x : X => η x = false).card = p ∧ η = η ∘ ⇑σ
  let forget : FerroPermCmp.Word X N → (X → Bool) := fun w x => decide (w x = z0)
  have hmaps : ∀ w ∈ Wfix, forget w ∈ Sfix := by
    intro w hw
    simp only [Wfix, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · have h1 : (Finset.univ.filter fun x : X => forget w x = false) =
          Finset.univ.filter fun x : X => ¬ (w x = z0) := by
        ext x; simp [forget]
      rw [h1]
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
        (p := fun x => w x = z0)
      have h0 : (Finset.univ.filter fun x : X => w x = z0).card = nu z0 := congr_fun hw.1 z0
      rw [h0, Finset.card_univ, hcard] at htot
      omega
    · ext x
      simp only [forget, Function.comp_apply]
      have hwx : w x = w (σ x) := congr_fun hw.2 x
      rw [hwx]
  have hfiber : ∀ η ∈ Sfix, (Wfix.filter fun w => forget w = η).card ≤ (p + 1) ^ p := by
    intro η hη
    simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and] at hη
    let A := Finset.univ.filter fun x : X => η x = false
    have hA_card : A.card = p := hη.1
    have hcol_lt : ∀ w ∈ Wfix.filter (fun w => forget w = η), ∀ x : A, (w x.1).val < p + 1 := by
      intro w hw x
      have hwW : w ∈ Wfix := (Finset.mem_filter.mp hw).1
      have hcc : FerroPermCmp.colorCount w = nu := (Finset.mem_filter.mp hwW).2.1
      have hpos : 0 < nu (w x.1) := by
        rw [← hcc]
        exact Finset.card_pos.mpr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact antitone_active_color_lt hN hanti hsum hpos
    let φ : {w // w ∈ Wfix.filter (fun w => forget w = η)} → (A → Fin (p + 1)) :=
      fun w x => ⟨(w.1 x.1).val, hcol_lt w.1 w.2 x⟩
    have hφ_inj : Function.Injective φ := by
      intro w₁ w₂ heq
      apply Subtype.ext
      funext x
      have hf1 : forget w₁.1 = η := (Finset.mem_filter.mp w₁.2).2
      have hf2 : forget w₂.1 = η := (Finset.mem_filter.mp w₂.2).2
      by_cases hx : η x = false
      · have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        have hval := congr_arg Fin.val (congr_fun heq ⟨x, hxA⟩)
        exact Fin.ext hval
      · have hxt : η x = true := Bool.eq_true_of_not_eq_false hx
        have h1 : w₁.1 x = z0 := by
          have := congr_fun hf1 x; simp [forget, hxt] at this; exact this
        have h2 : w₂.1 x = z0 := by
          have := congr_fun hf2 x; simp [forget, hxt] at this; exact this
        rw [h1, h2]
    calc (Wfix.filter fun w => forget w = η).card
        = Fintype.card {w // w ∈ Wfix.filter (fun w => forget w = η)} := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (A → Fin (p + 1)) := Fintype.card_le_of_injective φ hφ_inj
      _ = (p + 1) ^ p := by simp [Fintype.card_fun, Fintype.card_coe, hA_card]
  have hpart : Wfix.card = ∑ η ∈ Sfix, (Wfix.filter fun w => forget w = η).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hw => ⟨forget w, hmaps w hw, hw, rfl⟩, fun ⟨_, _, hw, _⟩ => hw⟩
    · intro η₁ _ η₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  calc ∑ η ∈ Sfix, (Wfix.filter fun w => forget w = η).card
      ≤ ∑ _ ∈ Sfix, (p + 1) ^ p := Finset.sum_le_sum hfiber
    _ = (p + 1) ^ p * Sfix.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Heat-kernel trace monotonicity: for any `t ≥ 0` and any antitone weight `nu`,
`Tr_{weightRep nu}(exp(-t H)) ≤ (p + 1)^p * Tr_{twoColorSectorRep p}(exp(-t H))`
where `p = N - nu 0`. -/
theorem weightRep_exp_trace_le_twoColor {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    {N : ℕ} (hN : 1 ≤ N) (hcard : Fintype.card X = N)
    (edge : ι → X × X)
    {nu : Fin N → ℕ} (hanti : Antitone nu) (hsum : ∑ c : Fin N, nu c = N)
    (hne : Nonempty (WeightWord X N nu))
    {t : ℝ} (ht : 0 ≤ t) :
    have hp : N - nu ⟨0, hN⟩ ≤ Fintype.card X := by omega
    (hermFunc (URep.evalAlg_isHermitian (weightRep X hN nu hne) (graphLapAlg_symm edge))
      (fun x => Real.exp (-t * x))).trace.re ≤
      ((((N - nu ⟨0, hN⟩) + 1) ^ (N - nu ⟨0, hN⟩) : ℕ) : ℝ) *
        (hermFunc (URep.evalAlg_isHermitian (twoColorSectorRep X (N - nu ⟨0, hN⟩) hp)
          (graphLapAlg_symm edge)) (fun x => Real.exp (-t * x))).trace.re := by
  intro hp
  rw [graphLapAlg_exp_trace_eq_tsum, graphLapAlg_exp_trace_eq_tsum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← tsum_mul_left]
  let C : ℝ := ((((N - nu ⟨0, hN⟩) + 1) ^ (N - nu ⟨0, hN⟩) : ℕ) : ℝ)
  have hterm : ∀ m : ℕ,
      (t / 2) ^ m / (m.factorial : ℝ) *
        ∑ seq : Fin m → ι, ((weightRep X hN nu hne).mat (swapWord edge seq)).trace.re ≤
      C * ((t / 2) ^ m / (m.factorial : ℝ) *
        ∑ seq : Fin m → ι, ((twoColorSectorRep X (N - nu ⟨0, hN⟩) hp).mat (swapWord edge seq)).trace.re) := by
    intro m
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (t / 2) ^ m / (m.factorial : ℝ))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun seq _ => ?_
    rw [weightRep_trace_mat, twoColorSectorRep_trace_mat, Complex.natCast_re, Complex.natCast_re]
    dsimp only [C]
    exact_mod_cast card_weight_fix_le_twoColor_fix hN hcard hanti hsum (swapWord edge seq)
  have hsumm : ∀ (ρ : URep (Equiv.Perm X)),
      Summable fun m : ℕ =>
        (t / 2) ^ m / (m.factorial : ℝ) *
          ∑ seq : Fin m → ι, (ρ.mat (swapWord edge seq)).trace.re := by
    intro ρ
    have htr : ∀ m : ℕ,
        (t / 2) ^ m / (m.factorial : ℝ) *
          ∑ seq : Fin m → ι, (ρ.mat (swapWord edge seq)).trace.re =
        ∑ i : Fin ρ.dim,
          ((t / 2) * ((Fintype.card ι : ℝ) -
            2 * (URep.evalAlg_isHermitian ρ (graphLapAlg_symm edge)).eigenvalues i)) ^ m /
            (m.factorial : ℝ) := by
      intro m
      rw [graphLapAlg_swapWord_trace_sum ρ edge m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    simp_rw [htr]
    exact summable_sum fun i _ => Real.summable_pow_div_factorial _
  exact Summable.tsum_le_tsum hterm (hsumm _) ((hsumm _).mul_left C)

/-! ### Fixed-particle Clebsch-Gordan basis -/

/-- Every `treeBasisVec T hT ⟨i, k⟩` is supported on configurations with exactly
`chainD T i + k.val` false spins. -/
lemma treeBasisVec_support_falseCount {α : Type*} [DecidableEq α]
    (T : MergeTree α) (hT : T.Valid) (idx : BasisIdx T)
    (η : T.leaves → Bool)
    (hne : (Finset.univ.filter fun x : T.leaves => η x = false).card ≠
      chainD T idx.1 + idx.2.val) :
    treeBasisVec T hT idx η = 0 := by
  have hz := congr_fun ((treeSpinChain T hT idx.1).sZ_apply idx.2) η
  simp only [sZ, Pi.smul_apply, smul_eq_mul] at hz
  have hDm := two_mul_chainD_add_chainM T hT idx.1
  have hDm_r : 2 * (chainD T idx.1 : ℝ) + (chainM T idx.1 : ℝ) = (T.leaves.card : ℝ) := by
    exact_mod_cast hDm
  have hdiff : ((chainD T idx.1 + idx.2.val : ℕ) : ℝ) -
      ((Finset.univ.filter fun x : T.leaves => η x = false).card : ℝ) ≠ 0 := by
    intro h0
    have heq : ((chainD T idx.1 + idx.2.val : ℕ) : ℝ) =
        ((Finset.univ.filter fun x : T.leaves => η x = false).card : ℝ) := sub_eq_zero.mp h0
    exact hne (Nat.cast_injective heq).symm
  have hmul0 : (((chainD T idx.1 + idx.2.val : ℕ) : ℝ) -
      ((Finset.univ.filter fun x : T.leaves => η x = false).card : ℝ)) *
      treeBasisVec T hT idx η = 0 := by
    change (((chainD T idx.1 + idx.2.val : ℕ) : ℝ) -
      ((Finset.univ.filter fun x : T.leaves => η x = false).card : ℝ)) *
      (treeSpinChain T hT idx.1).vec idx.2 η = 0
    have hlin : ((chainD T idx.1 + idx.2.val : ℕ) : ℝ) -
        ((Finset.univ.filter fun x : T.leaves => η x = false).card : ℝ) =
        ((T.leaves.card : ℝ) / 2 - ((Finset.univ.filter fun x : T.leaves => η x = false).card : ℝ)) -
        ((chainM T idx.1 : ℝ) / 2 - (idx.2.val : ℝ)) := by
      push_cast; linarith [hDm_r]
    rw [hlin, sub_mul, hz, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left hdiff

/-- Sum of `exp (-treeEnergy w T idx.1)` restricted to a fixed particle sector `p`
drops the `(n + 1)` prefactor completely: at most ONE `k` per `ChainIdx T`! -/
lemma sum_sector_exp_neg_treeEnergy_le {α : Type*} [DecidableEq α]
    (w : MergeTree α → ℝ) (hw : ∀ S, 0 < w S) (T : MergeTree α) (p : ℕ) :
    ∑ idx : {idx : BasisIdx T // chainD T idx.1 + idx.2.val = p},
      Real.exp (-treeEnergy w T idx.1.1) ≤ treeGeomProd w T := by
  let f : {idx : BasisIdx T // chainD T idx.1 + idx.2.val = p} → ChainIdx T := fun idx => idx.1.1
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨i₁, k₁⟩, h₁⟩ ⟨⟨i₂, k₂⟩, h₂⟩ heq
    dsimp only [f] at heq
    subst heq
    dsimp only at h₁ h₂
    apply Subtype.ext
    dsimp only
    congr 1
    exact Fin.ext (by omega)
  have hsum : ∑ idx : {idx : BasisIdx T // chainD T idx.1 + idx.2.val = p},
        Real.exp (-treeEnergy w T idx.1.1) =
      ∑ i ∈ Finset.univ.image f, Real.exp (-treeEnergy w T i) :=
    (Finset.sum_image (f := fun i : ChainIdx T => Real.exp (-treeEnergy w T i))
      (fun a _ b _ h => hf_inj h)).symm
  rw [hsum]
  exact (Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans
    (sum_exp_neg_treeEnergy_le w hw T)

/-- Restrict `treeOrthonormalBasis T hT` to the fixed-particle sector `TwoColorSector T.leaves p`. -/
def sectorTreeBasis {α : Type*} [DecidableEq α] (T : MergeTree α) (hT : T.Valid) (p : ℕ) :
    OrthonormalBasis {idx : BasisIdx T // chainD T idx.1 + idx.2.val = p} ℝ
      (EuclideanSpace ℝ (TwoColorSector T.leaves p)) :=
  let bVec : {idx : BasisIdx T // chainD T idx.1 + idx.2.val = p} →
      EuclideanSpace ℝ (TwoColorSector T.leaves p) :=
    fun idx => WithLp.toLp 2 (fun η => treeBasisVec T hT idx.1 η.1)
  have hzero_out : ∀ (idx : {idx : BasisIdx T // chainD T idx.1 + idx.2.val = p})
      (η : T.leaves → Bool),
      (Finset.univ.filter fun x : T.leaves => η x = false).card ≠ p →
      treeBasisVec T hT idx.1 η = 0 := fun idx η hne =>
    treeBasisVec_support_falseCount T hT idx.1 η (by rw [idx.2]; exact hne)
  have horth : Orthonormal ℝ bVec := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change ∑ η : TwoColorSector T.leaves p,
        treeBasisVec T hT a.1 η.1 * treeBasisVec T hT b.1 η.1 = _
    have hfull : ∑ η : TwoColorSector T.leaves p,
          treeBasisVec T hT a.1 η.1 * treeBasisVec T hT b.1 η.1 =
        dotProduct (treeBasisVec T hT a.1) (treeBasisVec T hT b.1) := by
      unfold dotProduct
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun η : T.leaves → Bool =>
            (Finset.univ.filter fun x : T.leaves => η x = false).card = p))]
      · refine Finset.sum_bij (fun η _ => η.1)
          (fun η _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, η.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun η hη => ⟨⟨η, (Finset.mem_filter.mp hη).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      · intro η _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [hzero_out a η hnot, zero_mul]
    rw [hfull]
    have hb_orth := (orthonormal_iff_ite.mp (treeOrthonormalBasis T hT).orthonormal) a.1 b.1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hb_orth
    have htb : dotProduct (treeBasisVec T hT a.1) (treeBasisVec T hT b.1) =
        if a.1 = b.1 then 1 else 0 := by
      simpa [treeOrthonormalBasis, star_trivial] using hb_orth
    rw [htb]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      simp [hab, hne]
  OrthonormalBasis.mkOfOrthogonalEqBot horth (by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [Submodule.mem_orthogonal] at hu
    let u_ext : EuclideanSpace ℝ (T.leaves → Bool) :=
      WithLp.toLp 2 (fun η =>
        if h : (Finset.univ.filter fun x : T.leaves => η x = false).card = p then
          u.ofLp ⟨η, h⟩
        else 0)
    have hu_ext0 : ∀ idx : BasisIdx T, inner ℝ (treeOrthonormalBasis T hT idx) u_ext = 0 := by
      intro idx
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      have htb : star (treeOrthonormalBasis T hT idx).ofLp ⬝ᵥ u_ext.ofLp =
          ∑ η : T.leaves → Bool, treeBasisVec T hT idx η * u_ext.ofLp η := by
        simp only [dotProduct, star_trivial, treeOrthonormalBasis, OrthonormalBasis.coe_mk,
          WithLp.ofLp_toLp]
      rw [htb]
      by_cases hp : chainD T idx.1 + idx.2.val = p
      · have h1 : ∑ η : T.leaves → Bool, treeBasisVec T hT idx η * u_ext.ofLp η =
            inner ℝ (bVec ⟨idx, hp⟩) u := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          change ∑ η : T.leaves → Bool, treeBasisVec T hT idx η * u_ext.ofLp η =
            ∑ η : TwoColorSector T.leaves p, treeBasisVec T hT idx η.1 * u.ofLp η
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun η : T.leaves → Bool =>
                (Finset.univ.filter fun x : T.leaves => η x = false).card = p))]
          · refine Finset.sum_bij (fun η _ => η.1)
              (fun η _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, η.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun η hη => ⟨⟨η, (Finset.mem_filter.mp hη).2⟩, Finset.mem_univ _, rfl⟩)
              (fun η _ => by simp only [u_ext, WithLp.ofLp_toLp, η.2, ↓reduceDIte])
          · intro η _ hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            simp only [u_ext, WithLp.ofLp_toLp, hnot, ↓reduceDIte, mul_zero]
        rw [h1]
        exact hu (bVec ⟨idx, hp⟩) (Submodule.subset_span ⟨⟨idx, hp⟩, rfl⟩)
      · refine Finset.sum_eq_zero fun η _ => ?_
        by_cases hη : (Finset.univ.filter fun x : T.leaves => η x = false).card = p
        · rw [treeBasisVec_support_falseCount T hT idx η (by omega), zero_mul]
        · simp only [u_ext, WithLp.ofLp_toLp, hη, ↓reduceDIte, mul_zero]
    have hu_ext_zero : u_ext = 0 := by
      rw [← (treeOrthonormalBasis T hT).sum_repr' u_ext]
      exact Finset.sum_eq_zero fun idx _ => by rw [hu_ext0 idx, zero_smul]
    ext η
    have hη := congr_arg (fun v : EuclideanSpace ℝ (T.leaves → Bool) => v.ofLp η.1) hu_ext_zero
    simp only [u_ext, WithLp.ofLp_toLp, Pi.zero_apply, η.2, ↓reduceDIte] at hη
    exact hη)

end FerroBridge
