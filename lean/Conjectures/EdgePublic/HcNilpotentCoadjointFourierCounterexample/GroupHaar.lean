import Mathlib
import Conjectures.EdgePublic.HcNilpotentCoadjointFourierCounterexample.HaarLinear

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators Matrix Classical

namespace HcNilCoadj

section OrbitMeasure

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

private lemma ennreal_coe_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0) :
    ((∏ i ∈ s, f i : ℝ≥0) : ℝ≥0∞) = ∏ i ∈ s, (f i : ℝ≥0∞) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.coe_mul, ih]

private lemma ennreal_prod_inv_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0) :
    (∏ i ∈ s, (f i : ℝ≥0∞))⁻¹ = ∏ i ∈ s, (f i : ℝ≥0∞)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.mul_inv (Or.inr (ENNReal.prod_ne_top fun _ _ => ENNReal.coe_ne_top))
        (Or.inl ENNReal.coe_ne_top), ih]

private lemma units_val_prod {M : Type*} [CommMonoid M] {ι : Type*} (s : Finset ι) (f : ι → Mˣ) :
    ((∏ i ∈ s, f i : Mˣ) : M) = ∏ i ∈ s, (f i : M) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih]

/-- Standard regular nilpotent Jordan block of size `a`. -/
def Jmat (F : Type) [Zero F] [One F] (a : ℕ) : Mat F a :=
  fun i j => if j.val = i.val + 1 then 1 else 0

/-- Conjugation action of `GL_a(F)` on `Mat F a`. -/
def AdMat {a : ℕ} (g : (Mat F a)ˣ) (X : Mat F a) : Mat F a :=
  (g : Mat F a) * X * (↑g⁻¹ : Mat F a)

/-- Regular nilpotent orbit `O = {Ad g J | g ∈ GL_a(F)}`. -/
def regOrbit (F : Type) [NontriviallyNormedField F] (a : ℕ) : Set (Mat F a) :=
  Set.range (fun g : (Mat F a)ˣ => AdMat g (Jmat F a))

abbrev IdxM (a : ℕ) := Fin a × Fin a
abbrev IdxU (a : ℕ) := {p : Fin a × Fin a // p.1 ≤ p.2}
abbrev IdxN (a : ℕ) := {p : Fin a × Fin a // p.1 < p.2}

/-- Homeomorphism identifying `Mat F a` with `IdxM a → F`. -/
def matEquivPi (F : Type) [TopologicalSpace F] (a : ℕ) : Mat F a ≃ₜ (IdxM a → F) where
  toFun := fun A p => A p.1 p.2
  invFun := fun v i j => v (i, j)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
  continuous_invFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)

scoped instance instSecondCountableMat (a : ℕ) : SecondCountableTopology (Mat F a) :=
  (matEquivPi F a).isInducing.secondCountableTopology

scoped instance instLocallyCompactMat (a : ℕ) : LocallyCompactSpace (Mat F a) :=
  (matEquivPi F a).isClosedEmbedding.locallyCompactSpace

/-- Embed upper triangular coordinates into `Mat F a`. -/
def toMatU {a : ℕ} (v : IdxU a → F) : Mat F a :=
  fun i j => if h : i ≤ j then v ⟨(i, j), h⟩ else 0

/-- Embed strictly upper triangular coordinates into `Mat F a`. -/
def toMatN {a : ℕ} (v : IdxN a → F) : Mat F a :=
  fun i j => if h : i < j then v ⟨(i, j), h⟩ else 0

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma continuous_toMatU (a : ℕ) : Continuous (toMatU (F := F) (a := a)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases h : i ≤ j
  · simpa [toMatU, h] using continuous_apply (⟨(i, j), h⟩ : IdxU a)
  · simpa [toMatU, h] using continuous_const

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma continuous_toMatN (a : ℕ) : Continuous (toMatN (F := F) (a := a)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases h : i < j
  · simpa [toMatN, h] using continuous_apply (⟨(i, j), h⟩ : IdxN a)
  · simpa [toMatN, h] using continuous_const

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma det_ne_zero_of_unit {a : ℕ} (g : (Mat F a)ˣ) : Matrix.det (g : Mat F a) ≠ 0 := by
  have hdm : Matrix.det (g : Mat F a) * Matrix.det (↑g⁻¹ : Mat F a) = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdm

/-- Determinant of a unit matrix as a unit of `F`. -/
noncomputable def detUnit {a : ℕ} (g : (Mat F a)ˣ) : Fˣ :=
  Units.mk0 (Matrix.det (g : Mat F a)) (det_ne_zero_of_unit g)

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma detUnit_mul {a : ℕ} (g₁ g₂ : (Mat F a)ˣ) :
    detUnit (g₁ * g₂) = detUnit g₁ * detUnit g₂ := by
  ext; simp [detUnit, Matrix.det_mul]

/-- Diagonal entries of `b ∈ Bsub F a` as units in `Fˣ`. -/
noncomputable def bDiag {a : ℕ} (b : Bsub F a) (i : Fin a) : Fˣ :=
  have hdet : Matrix.det (b.1 : Mat F a) ≠ 0 := det_ne_zero_of_unit b.1
  have hne : (b.1 : Mat F a) i i ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular (fun r s hrs => b.2 r s hrs)] at hdet
    exact Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)
  Units.mk0 ((b.1 : Mat F a) i i) hne

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma bDiag_mul {a : ℕ} (b₁ b₂ : Bsub F a) (i : Fin a) :
    bDiag (b₁ * b₂) i = bDiag b₁ i * bDiag b₂ i := by
  ext
  change ((b₁.1 : Mat F a) * (b₂.1 : Mat F a)) i i = (b₁.1 : Mat F a) i i * (b₂.1 : Mat F a) i i
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [b₁.2 i k hlt, zero_mul]
    · rw [b₂.2 k i hgt, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma bDiag_inv {a : ℕ} (b : Bsub F a) (i : Fin a) :
    bDiag b⁻¹ i = (bDiag b i)⁻¹ := by
  have h := bDiag_mul b b⁻¹ i
  rw [mul_inv_cancel] at h
  have h1 : bDiag (1 : Bsub F a) i = 1 := by ext; simp [bDiag]
  rw [h1] at h
  exact eq_inv_of_mul_eq_one_right h.symm

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma detUnit_eq_prod_bDiag {a : ℕ} (b : Bsub F a) :
    detUnit b.1 = ∏ i : Fin a, bDiag b i := by
  ext
  rw [units_val_prod]
  simp only [detUnit, Units.val_mk0, bDiag]
  exact Matrix.det_of_isUpperTriangular (fun r s hrs => b.2 r s hrs)

omit [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma bDiag_norm_eq_one_of_mem_Ksub {a : ℕ} (b : Bsub F a) (hb : b.1 ∈ Ksub F a) (i : Fin a) :
    ‖(bDiag b i : F)‖ = 1 := by
  have h1 : ‖(bDiag b i : F)‖ ≤ 1 := hb.1 i i
  have h2 : ‖(↑(bDiag b i)⁻¹ : F)‖ ≤ 1 := by
    rw [← bDiag_inv]
    exact hb.2 i i
  have hmul : ‖(bDiag b i : F)‖ * ‖(↑(bDiag b i)⁻¹ : F)‖ = 1 := by
    rw [← norm_mul, Units.mul_inv, norm_one]
  exact le_antisymm h1 (by nlinarith [norm_nonneg (bDiag b i : F), norm_nonneg (↑(bDiag b i)⁻¹ : F)])

/-- Modular character `ΔB b = ∏_{i < j} modF(b_{ii} / b_{jj})` on `Bsub F a`. -/
noncomputable def deltaB {a : ℕ} (b : Bsub F a) : ℝ≥0 :=
  ∏ p : IdxN a, modF (bDiag b p.1.1 * (bDiag b p.1.2)⁻¹)

omit [IsUltrametricDist F] in
lemma deltaB_ne_zero {a : ℕ} (b : Bsub F a) : deltaB b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => modF_ne_zero _

lemma deltaB_eq_one_of_mem_Ksub {a : ℕ} (b : Bsub F a) (hb : b.1 ∈ Ksub F a) :
    deltaB b = 1 := by
  refine Finset.prod_eq_one fun p _ => ?_
  apply modF_eq_one_of_norm_eq_one
  rw [Units.val_mul, norm_mul, bDiag_norm_eq_one_of_mem_Ksub b hb p.1.1, one_mul]
  have hi : ‖(bDiag b p.1.2 : F)‖ = 1 := bDiag_norm_eq_one_of_mem_Ksub b hb p.1.2
  have h1 : ‖(bDiag b p.1.2 : F) * (↑(bDiag b p.1.2)⁻¹ : F)‖ = 1 := by simp
  rw [norm_mul, hi, one_mul] at h1
  exact h1

omit [IsUltrametricDist F] in
lemma deltaB_eq_ratio {a : ℕ} (b : Bsub F a) :
    (∏ p : IdxU a, (modF (bDiag b p.1.1) : ℝ≥0∞)⁻¹) *
      (∏ p : IdxU a, (modF (bDiag b p.1.2) : ℝ≥0∞)) =
    (deltaB b : ℝ≥0∞)⁻¹ := by
  have h1 : (∏ p : IdxU a, (modF (bDiag b p.1.1) : ℝ≥0∞)⁻¹) *
      (∏ p : IdxU a, (modF (bDiag b p.1.2) : ℝ≥0∞)) =
      ∏ p : IdxU a, ((modF (bDiag b p.1.1) : ℝ≥0∞)⁻¹ * (modF (bDiag b p.1.2) : ℝ≥0∞)) := by
    rw [← Finset.prod_mul_distrib]
  rw [h1]
  have hsplit : ∏ p : IdxU a, ((modF (bDiag b p.1.1) : ℝ≥0∞)⁻¹ * (modF (bDiag b p.1.2) : ℝ≥0∞)) =
      ∏ p ∈ Finset.univ.filter (fun p : IdxU a => p.1.1 < p.1.2),
        ((modF (bDiag b p.1.1) : ℝ≥0∞)⁻¹ * (modF (bDiag b p.1.2) : ℝ≥0∞)) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    have hnot : ¬ p.1.1 < p.1.2 := fun hlt => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have heq : p.1.1 = p.1.2 := le_antisymm p.2 (le_of_not_gt hnot)
    rw [heq, ENNReal.inv_mul_cancel (by exact_mod_cast modF_ne_zero _) ENNReal.coe_ne_top]
  rw [hsplit]
  have hdelta : (deltaB b : ℝ≥0∞)⁻¹ =
      ∏ p : IdxN a, ((modF (bDiag b p.1.1) : ℝ≥0∞)⁻¹ * (modF (bDiag b p.1.2) : ℝ≥0∞)) := by
    simp only [deltaB]
    rw [ennreal_coe_prod, ennreal_prod_inv_coe]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [modF_mul, modF_inv, ENNReal.coe_mul, ENNReal.coe_inv (modF_ne_zero _),
      ENNReal.mul_inv (Or.inl (by exact_mod_cast modF_ne_zero _)) (Or.inl ENNReal.coe_ne_top),
      inv_inv]
  rw [hdelta]
  symm
  refine Finset.prod_nbij (fun p : IdxN a => (⟨p.1, le_of_lt p.2⟩ : IdxU a)) ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
  · intro p₁ _ p₂ _ h
    exact Subtype.ext (Subtype.mk.inj h)
  · intro p hp
    have hlt : p.1.1 < p.1.2 := (Finset.mem_filter.mp hp).2
    exact ⟨⟨p.1, hlt⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  · intro p _; rfl

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
/-- Regular nilpotent criterion in `Nstrict`: if all superdiagonal entries are nonzero, `toMatN v ∈ regOrbit F a`. -/
lemma toMatN_mem_regOrbit {a : ℕ} (ha : 1 ≤ a) (v : IdxN a → F)
    (hreg : ∀ i : Fin a, (h : i.val + 1 < a) →
      v ⟨(i, ⟨i.val + 1, h⟩), by simp [Fin.lt_def]⟩ ≠ 0) :
    toMatN v ∈ regOrbit F a := by
  let X : Mat F a := toMatN v
  have hX_tri : ∀ i j : Fin a, j ≤ i → X i j = 0 := by
    intro i j hij
    have hnot : ¬ i < j := not_lt_of_ge hij
    simp [X, toMatN, hnot]
  have hX_sup : ∀ (i : Fin a) (h : i.val + 1 < a), X i ⟨i.val + 1, h⟩ ≠ 0 := by
    intro i h
    have hlt : i < ⟨i.val + 1, h⟩ := by simp [Fin.lt_def]
    simpa [X, toMatN, hlt] using hreg i h
  have hpow_zero : ∀ (k : ℕ) (i j : Fin a), j.val < i.val + k → (X ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      simp only [pow_zero, Matrix.one_apply]
      have hne : i ≠ j := fun h => by subst h; omega
      simp [hne]
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases h1 : r.val < i.val + k
      · rw [ih i r h1, zero_mul]
      · have h2 : j ≤ r := by rw [Fin.le_def]; omega
        rw [hX_tri r j h2, mul_zero]
  have hpow_diag : ∀ (k : ℕ) (i j : Fin a), j.val = i.val + k → (X ^ k) i j ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      have heq : i = j := Fin.ext (by omega)
      subst heq
      simp
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      have hr_lt : i.val + k < a := by omega
      let r0 : Fin a := ⟨i.val + k, hr_lt⟩
      have hr0_val : r0.val = i.val + k := rfl
      rw [Finset.sum_eq_single r0]
      · have h1 : (X ^ k) i r0 ≠ 0 := ih i r0 rfl
        have h2 : X r0 j ≠ 0 := by
          have hj_eq : j = ⟨r0.val + 1, by omega⟩ := Fin.ext (by omega)
          rw [hj_eq]
          exact hX_sup r0 (by omega)
        exact mul_ne_zero h1 h2
      · intro r _ hr
        by_cases hlt : r.val < i.val + k
        · rw [hpow_zero k i r hlt, zero_mul]
        · have hne : r.val ≠ i.val + k := fun h => hr (Fin.ext h)
          have hle : j ≤ r := by rw [Fin.le_def]; omega
          rw [hX_tri r j hle, mul_zero]
      · intro h; exact absurd (Finset.mem_univ r0) h
  let last : Fin a := ⟨a - 1, by omega⟩
  let gm : Mat F a := fun i j => (X ^ (a - 1 - j.val)) i last
  have hgm_tri : Matrix.BlockTriangular gm id := by
    intro i j hij
    have hlt : last.val < i.val + (a - 1 - j.val) := by
      simp only [last]
      have : j.val < i.val := hij
      omega
    exact hpow_zero (a - 1 - j.val) i last hlt
  have hgm_det : Matrix.det gm ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hgm_tri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact hpow_diag (a - 1 - i.val) i last (by simp only [last]; omega)
  let g : (Mat F a)ˣ := Matrix.nonsingInvUnit gm (isUnit_iff_ne_zero.mpr hgm_det)
  refine ⟨g, ?_⟩
  have hcomm : X * gm = gm * Jmat F a := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hlhs : ∑ r : Fin a, X i r * gm r j = (X ^ (a - j.val)) i last := by
      have hexp : a - j.val = (a - 1 - j.val) + 1 := by omega
      rw [hexp, pow_succ', Matrix.mul_apply]
    rw [hlhs]
    by_cases hj0 : j.val = 0
    · have hzero_lhs : (X ^ (a - j.val)) i last = 0 :=
        hpow_zero (a - j.val) i last (by simp only [last]; omega)
      rw [hzero_lhs]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : j.val ≠ r.val + 1 := by omega
      simp only [Jmat, hne, ↓reduceIte, mul_zero]
    · let jprev : Fin a := ⟨j.val - 1, by omega⟩
      rw [Finset.sum_eq_single jprev]
      · have heq : j.val = jprev.val + 1 := by simp [jprev]; omega
        simp only [Jmat, heq, ↓reduceIte, mul_one]
        change (X ^ (a - (jprev.val + 1))) i last = (X ^ (a - 1 - jprev.val)) i last
        exact congrArg (fun k => (X ^ k) i last) (by omega)
      · intro r _ hr
        have hne : j.val ≠ r.val + 1 := fun h => hr (Fin.ext (by simp [jprev]; omega))
        simp only [Jmat, hne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ jprev) h
  change (g : Mat F a) * Jmat F a * (↑g⁻¹ : Mat F a) = X
  have hg_val : (g : Mat F a) = gm := rfl
  rw [hg_val, ← hcomm, mul_assoc, show gm * (↑g⁻¹ : Mat F a) = 1 from g.mul_inv, mul_one]

/-- Generic order-preserving bijection from a finite type with an injective `ℕ`-key. -/
noncomputable def equivOfNatKey {ι : Type*} [Fintype ι] [DecidableEq ι]
    (key : ι → ℕ) (hkey : Function.Injective key) :
    Fin (Fintype.card ι) ≃ ι := by
  let S : Finset ℕ := Finset.univ.image key
  have hScard : S.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hkey, Finset.card_univ]
  let e1 : Fin (Fintype.card ι) ≃ S :=
    (Fin.castOrderIso hScard.symm).toEquiv.trans (S.orderIsoOfFin rfl).toEquiv
  let e2 : ι ≃ S := Equiv.ofBijective (fun p => ⟨key p, Finset.mem_image_of_mem key (Finset.mem_univ p)⟩)
    ⟨fun p₁ p₂ h => hkey (congr_arg Subtype.val h), fun y => by
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp y.2
      exact ⟨p, Subtype.ext hp⟩⟩
  exact e1.trans e2.symm

lemma equivOfNatKey_symm_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (key : ι → ℕ) (hkey : Function.Injective key) {p₁ p₂ : ι} (hlt : key p₁ < key p₂) :
    (equivOfNatKey key hkey).symm p₁ < (equivOfNatKey key hkey).symm p₂ := by
  let S : Finset ℕ := Finset.univ.image key
  have hScard : S.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hkey, Finset.card_univ]
  let iso : Fin (Fintype.card ι) ≃o S :=
    (Fin.castOrderIso hScard.symm).trans (S.orderIsoOfFin rfl)
  change iso.symm ⟨key p₁, _⟩ < iso.symm ⟨key p₂, _⟩
  exact iso.symm.strictMono hlt

lemma key_pair_injective (a : ℕ) :
    Function.Injective (fun p : Fin a × Fin a => p.1.val * (a + 1) + p.2.val) := by
  intro p₁ p₂ h
  have h1 : p₁.2.val < a + 1 := Nat.lt_succ_of_lt p₁.2.isLt
  have h2 : p₂.2.val < a + 1 := Nat.lt_succ_of_lt p₂.2.isLt
  have hd : p₁.1.val = p₂.1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (p₁.1.val + 1) * (a + 1) ≤ p₂.1.val * (a + 1) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (p₂.1.val + 1) * (a + 1) ≤ p₁.1.val * (a + 1) := Nat.mul_le_mul_right _ hgt
      nlinarith
  have hr : p₁.2.val = p₂.2.val := by nlinarith
  exact Prod.ext (Fin.ext hd) (Fin.ext hr)

lemma key_gap_injective (a : ℕ) :
    Function.Injective (fun p : IdxN a => (p.1.2.val - p.1.1.val) * (a + 1) + p.1.1.val) := by
  intro p₁ p₂ h
  have h1 : p₁.1.1.val < a + 1 := Nat.lt_succ_of_lt p₁.1.1.isLt
  have h2 : p₂.1.1.val < a + 1 := Nat.lt_succ_of_lt p₂.1.1.isLt
  have hd : p₁.1.2.val - p₁.1.1.val = p₂.1.2.val - p₂.1.1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (p₁.1.2.val - p₁.1.1.val + 1) * (a + 1) ≤ (p₂.1.2.val - p₂.1.1.val) * (a + 1) :=
        Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (p₂.1.2.val - p₂.1.1.val + 1) * (a + 1) ≤ (p₁.1.2.val - p₁.1.1.val) * (a + 1) :=
        Nat.mul_le_mul_right _ hgt
      nlinarith
  have hr : p₁.1.1.val = p₂.1.1.val := by nlinarith
  have hlt1 : p₁.1.1.val < p₁.1.2.val := p₁.2
  have hlt2 : p₂.1.1.val < p₂.1.2.val := p₂.2
  exact Subtype.ext (Prod.ext (Fin.ext hr) (Fin.ext (by omega)))

/-- Conjugation by `b ∈ Bsub F a` on `IdxN a → F`. -/
def adN {a : ℕ} (b : Bsub F a) (v : IdxN a → F) : IdxN a → F :=
  fun p => (AdMat b.1 (toMatN v)) p.1.1 p.1.2

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma toMatN_adN {a : ℕ} (b : Bsub F a) (v : IdxN a → F) :
    toMatN (adN b v) = AdMat b.1 (toMatN v) := by
  ext i j
  by_cases hij : i < j
  · simp [toMatN, hij, adN]
  · simp only [toMatN, hij, ↓reduceDIte]
    symm
    change ((b.1 : Mat F a) * toMatN v * (↑b.1⁻¹ : Mat F a)) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Matrix.mul_apply]
    by_cases hsj : j < s
    · rw [(Bsub F a).inv_mem b.2 s j hsj, mul_zero]
    · suffices h0 : ∑ r : Fin a, (b.1 : Mat F a) i r * toMatN v r s = 0 by rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hri : r < i
      · rw [b.2 i r hri, zero_mul]
      · have hrs : ¬ r < s := by
          have hji : j ≤ i := le_of_not_gt hij
          have hsj' : s ≤ j := le_of_not_gt hsj
          have hir : i ≤ r := le_of_not_gt hri
          exact not_lt_of_ge (le_trans hsj' (le_trans hji hir))
        simp [toMatN, hrs]

/-- Conjugation by `b ∈ Bsub F a` scales product Haar measure on `Nstrict` by `(deltaB b)⁻¹`. -/
lemma map_adN_pi {a : ℕ} (b : Bsub F a) :
    Measure.map (adN b) (Measure.pi fun _ : IdxN a => (Measure.addHaar : Measure F)) =
      (deltaB b : ℝ≥0∞)⁻¹ • (Measure.pi fun _ : IdxN a => (Measure.addHaar : Measure F)) := by
  let key : IdxN a → ℕ := fun p => (p.1.2.val - p.1.1.val) * (a + 1) + p.1.1.val
  let e : Fin (Fintype.card (IdxN a)) ≃ IdxN a := equivOfNatKey key (key_gap_injective a)
  let d : IdxN a → Fˣ := fun p => bDiag b p.1.1 * (bDiag b p.1.2)⁻¹
  let c : IdxN a → IdxN a → F := fun p q =>
    (b.1 : Mat F a) p.1.1 q.1.1 * (↑b.1⁻¹ : Mat F a) q.1.2 p.1.2
  have had_eq : adN b = fun (v : IdxN a → F) (p : IdxN a) =>
      (d p : F) * v p + ∑ q ∈ Finset.univ.filter (fun q => e.symm q < e.symm p), c p q * v q := by
    funext v p
    rcases p with ⟨⟨i, j⟩, hij⟩
    change ((b.1 : Mat F a) * toMatN v * (↑b.1⁻¹ : Mat F a)) i j = _
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hprod : ∑ r : Fin a, ∑ s : Fin a, (b.1 : Mat F a) i r * toMatN v r s * (↑b.1⁻¹ : Mat F a) s j =
        ∑ q : IdxN a, c ⟨(i, j), hij⟩ q * v q := by
      rw [← Fintype.sum_prod_type']
      have hfilt : ∑ rs : Fin a × Fin a, (b.1 : Mat F a) i rs.1 * toMatN v rs.1 rs.2 * (↑b.1⁻¹ : Mat F a) rs.2 j =
          ∑ rs ∈ Finset.univ.filter (fun rs : Fin a × Fin a => rs.1 < rs.2),
            (b.1 : Mat F a) i rs.1 * toMatN v rs.1 rs.2 * (↑b.1⁻¹ : Mat F a) rs.2 j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun rs _ hrs => ?_
        have hnot : ¬ rs.1 < rs.2 := fun hlt => hrs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        simp [toMatN, hnot]
      rw [hfilt]
      symm
      refine Finset.sum_nbij (fun q : IdxN a => q.1) ?_ ?_ ?_ ?_
      · intro q _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩
      · intro q₁ _ q₂ _ h; exact Subtype.ext h
      · intro rs hrs
        exact ⟨⟨rs, (Finset.mem_filter.mp hrs).2⟩, Finset.mem_univ _, rfl⟩
      · intro q _
        simp only [toMatN, q.2, ↓reduceDIte, c]
        ring
    rw [hprod]
    let p0 : IdxN a := ⟨(i, j), hij⟩
    have hsplit := Finset.add_sum_erase Finset.univ (fun q : IdxN a => c p0 q * v q) (Finset.mem_univ p0)
    rw [← hsplit]
    congr 1
    · have hbi : (b.1 : Mat F a) i i = (bDiag b i : F) := rfl
      have hbj : (↑b.1⁻¹ : Mat F a) j j = (↑(bDiag b j)⁻¹ : F) := by
        rw [← bDiag_inv]; rfl
      simp only [c, d, p0, hbi, hbj, Units.val_mul]
    · symm
      refine Finset.sum_subset ?_ ?_
      · intro q hq
        have hlt : e.symm q < e.symm p0 := (Finset.mem_filter.mp hq).2
        exact Finset.mem_erase.mpr ⟨fun heq => lt_irrefl _ (heq ▸ hlt), Finset.mem_univ q⟩
      · intro q hq hnot
        have hne : q ≠ p0 := (Finset.mem_erase.mp hq).1
        by_cases h1 : q.1.1 < i
        · simp [c, b.2 i q.1.1 h1]
        · by_cases h2 : j < q.1.2
          · have h0 : (↑b.1⁻¹ : Mat F a) q.1.2 j = 0 := (Bsub F a).inv_mem b.2 q.1.2 j h2
            rw [show c ⟨(i, j), hij⟩ q = (b.1 : Mat F a) i q.1.1 * (↑b.1⁻¹ : Mat F a) q.1.2 j from rfl,
              h0, mul_zero, zero_mul]
          · exfalso
            have hiq : i ≤ q.1.1 := le_of_not_gt h1
            have hqj : q.1.2 ≤ j := le_of_not_gt h2
            have hgap_lt : q.1.2.val - q.1.1.val < j.val - i.val := by
              have hq_lt : q.1.1.val < q.1.2.val := q.2
              have hij_lt : i.val < j.val := hij
              have hle1 : i.val ≤ q.1.1.val := hiq
              have hle2 : q.1.2.val ≤ j.val := hqj
              have hne_pair : q.1.1.val ≠ i.val ∨ q.1.2.val ≠ j.val := by
                by_contra hboth
                push Not at hboth
                exact hne (Subtype.ext (Prod.ext (Fin.ext hboth.1) (Fin.ext hboth.2)))
              omega
            have hkey_lt : key q < key p0 := by
              simp only [key, p0]
              have h1' : q.1.1.val < a + 1 := Nat.lt_succ_of_lt q.1.1.isLt
              have hmul : (q.1.2.val - q.1.1.val + 1) * (a + 1) ≤ (j.val - i.val) * (a + 1) :=
                Nat.mul_le_mul_right _ hgap_lt
              nlinarith
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, equivOfNatKey_symm_lt key (key_gap_injective a) hkey_lt⟩)
  rw [had_eq, map_lowerTri_equiv e d c]
  congr 1
  simp only [deltaB, d]
  rw [ennreal_coe_prod, ennreal_prod_inv_coe]

/-- Product additive Haar measure on `Mat F a`. -/
noncomputable def nuM (a : ℕ) : Measure (Mat F a) :=
  Measure.map (matEquivPi F a).symm (Measure.pi fun _ : IdxM a => (Measure.addHaar : Measure F))

lemma isAddLeftInvariant_nuM (a : ℕ) : (nuM (F := F) a).IsAddLeftInvariant := by
  have hcont : Continuous (matEquivPi F a).symm := (matEquivPi F a).symm.continuous
  refine ⟨fun A => ?_⟩
  have hma : Measurable (fun X : Mat F a => A + X) := (continuous_const.add continuous_id).measurable
  have hma' : Measurable (fun v : IdxM a → F => (matEquivPi F a A) + v) :=
    (continuous_const.add continuous_id).measurable
  have hcomp : ((fun X : Mat F a => A + X) ∘ (matEquivPi F a).symm) =
      (matEquivPi F a).symm ∘ (fun v : IdxM a → F => (matEquivPi F a A) + v) := by
    funext v; ext i j; rfl
  simp only [nuM]
  rw [Measure.map_map hma hcont.measurable, hcomp, ← Measure.map_map hcont.measurable hma',
    map_add_left_eq_self]

lemma isFiniteMeasureOnCompacts_nuM (a : ℕ) : IsFiniteMeasureOnCompacts (nuM (F := F) a) := by
  refine ⟨fun C hC => ?_⟩
  simp only [nuM]
  rw [Measure.map_apply (matEquivPi F a).symm.continuous.measurable hC.measurableSet]
  have hpre : (matEquivPi F a).symm ⁻¹' C = (matEquivPi F a) '' C := by
    ext v; simp [Set.mem_image]; exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨X, hX, hXv⟩ => hXv ▸ hX⟩
  rw [hpre]
  exact (hC.image (matEquivPi F a).continuous).measure_lt_top

lemma isOpenPosMeasure_nuM (a : ℕ) : (nuM (F := F) a).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  simp only [nuM]
  rw [Measure.map_apply (matEquivPi F a).symm.continuous.measurable hU.measurableSet]
  have hopen : IsOpen ((matEquivPi F a).symm ⁻¹' U) := hU.preimage (matEquivPi F a).symm.continuous
  obtain ⟨X, hX⟩ := hne
  have hne' : ((matEquivPi F a).symm ⁻¹' U).Nonempty := ⟨matEquivPi F a X, by simpa using hX⟩
  exact hopen.measure_ne_zero _ hne'

lemma isAddHaarMeasure_nuM (a : ℕ) : (nuM (F := F) a).IsAddHaarMeasure := by
  have := isAddLeftInvariant_nuM (F := F) a
  have := isFiniteMeasureOnCompacts_nuM (F := F) a
  have := isOpenPosMeasure_nuM (F := F) a
  exact {}

omit [IsUltrametricDist F] [SecondCountableTopology F] [BorelSpace F] in
private lemma sigmaFinite_of_compact_fin_mat {a : ℕ} (μ : Measure (Mat F a))
    [IsFiniteMeasureOnCompacts μ] : SigmaFinite μ := by
  let S : ℕ → Set (Mat F a) := fun n =>
    (matEquivPi F a).symm '' Set.univ.pi (fun _ : IdxM a => Metric.closedBall (0 : F) (n : ℝ))
  have hS_fin : ∀ n, μ (S n) < ⊤ := fun n =>
    ((isCompact_univ_pi fun _ => isCompact_closedBall (0 : F) (n : ℝ)).image
      (matEquivPi F a).symm.continuous).measure_lt_top
  have hS_univ : ⋃ n : ℕ, S n = Set.univ := by
    ext X; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_image, Set.mem_pi,
      Metric.mem_closedBall, dist_zero_right]
    obtain ⟨n, hn⟩ := exists_nat_gt (∑ p : IdxM a, ‖X p.1 p.2‖)
    refine ⟨n, matEquivPi F a X, fun p _ => ?_, rfl⟩
    have h1 : ‖X p.1 p.2‖ ≤ ∑ q : IdxM a, ‖X q.1 q.2‖ :=
      Finset.single_le_sum (fun q _ => norm_nonneg (X q.1 q.2)) (Finset.mem_univ p)
    exact h1.trans hn.le
  exact ⟨⟨{ set := S, set_mem := fun _ => trivial, finite := hS_fin, spanning := hS_univ }⟩⟩

lemma sigmaFinite_nuM (a : ℕ) : SigmaFinite (nuM (F := F) a) := by
  have := isFiniteMeasureOnCompacts_nuM (F := F) a
  exact sigmaFinite_of_compact_fin_mat (nuM (F := F) a)

/-- Left multiplication by `k ∈ Ksub F a` preserves `nuM`. -/
lemma map_mulLeft_Ksub_nuM {a : ℕ} {k : (Mat F a)ˣ} (hk : k ∈ Ksub F a) :
    Measure.map (fun X : Mat F a => (k : Mat F a) * X) (nuM (F := F) a) = nuM (F := F) a := by
  have := isAddHaarMeasure_nuM (F := F) a
  have hmc : Measurable (fun X : Mat F a => (k : Mat F a) * X) :=
    (continuous_const.mul continuous_id).measurable
  have hinv : (Measure.map (fun X : Mat F a => (k : Mat F a) * X) (nuM (F := F) a)).IsAddLeftInvariant := by
    refine ⟨fun A => ?_⟩
    have hma : Measurable (fun X : Mat F a => A + X) := (continuous_const.add continuous_id).measurable
    have hma' : Measurable (fun X : Mat F a => (↑k⁻¹ : Mat F a) * A + X) :=
      (continuous_const.add continuous_id).measurable
    rw [Measure.map_map hma hmc]
    have hcomp : ((fun X : Mat F a => A + X) ∘ fun X => (k : Mat F a) * X) =
        (fun X => (k : Mat F a) * X) ∘ (fun X => (↑k⁻¹ : Mat F a) * A + X) := by
      funext X; simp [mul_add, ← mul_assoc]
    rw [hcomp, ← Measure.map_map hmc hma', map_add_left_eq_self]
  have hfin : IsFiniteMeasureOnCompacts (Measure.map (fun X : Mat F a => (k : Mat F a) * X) (nuM (F := F) a)) := by
    refine ⟨fun C hC => ?_⟩
    rw [Measure.map_apply hmc hC.measurableSet]
    have hpre : (fun X : Mat F a => (k : Mat F a) * X) ⁻¹' C =
        (fun X : Mat F a => (↑k⁻¹ : Mat F a) * X) '' C := by
      ext X; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun h => ⟨_, h, by simp [← mul_assoc]⟩, fun ⟨Y, hY, hYX⟩ => by rw [← hYX]; simpa [← mul_assoc] using hY⟩
    rw [hpre]
    exact (hC.image (continuous_const.mul continuous_id)).measure_lt_top
  have hsf : SigmaFinite (Measure.map (fun X : Mat F a => (k : Mat F a) * X) (nuM (F := F) a)) :=
    sigmaFinite_of_compact_fin_mat _
  have hsmul := Measure.isAddLeftInvariant_eq_smul
    (Measure.map (fun X : Mat F a => (k : Mat F a) * X) (nuM (F := F) a)) (nuM (F := F) a)
  let O_M : Set (Mat F a) := {X | ∀ i j, ‖X i j‖ ≤ 1}
  have hO_open : IsOpen O_M := by
    have hball : IsOpen {x : F | ‖x‖ ≤ 1} := by
      have : {x : F | ‖x‖ ≤ 1} = Metric.closedBall (0 : F) 1 := by ext x; simp [Metric.mem_closedBall]
      rw [this]; exact IsUltrametricDist.isOpen_closedBall (0 : F) one_ne_zero
    have heq : O_M = ⋂ i : Fin a, ⋂ j : Fin a, (fun X : Mat F a => X i j) ⁻¹' {x : F | ‖x‖ ≤ 1} := by
      ext X; simp [O_M]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hball.preimage ((continuous_apply j).comp (continuous_apply i))
  have hO_compact : IsCompact O_M := by
    have himg : O_M = (matEquivPi F a).symm '' Set.univ.pi (fun _ : IdxM a => Metric.closedBall (0 : F) 1) := by
      ext X; simp only [O_M, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies,
        Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun h => ⟨matEquivPi F a X, fun p => h p.1 p.2, rfl⟩, fun ⟨v, hv, hvX⟩ i j => by rw [← hvX]; exact hv (i, j)⟩
    rw [himg]
    exact (isCompact_univ_pi fun _ => isCompact_closedBall (0 : F) 1).image (matEquivPi F a).symm.continuous
  have hO_pre : (fun X : Mat F a => (k : Mat F a) * X) ⁻¹' O_M = O_M := by
    ext X
    simp only [Set.mem_preimage, O_M, Set.mem_ofPred_eq]
    constructor
    · intro h
      have h1 := norm_matrix_mul_le_one hk.2 h
      simpa [← mul_assoc] using h1
    · intro h; exact norm_matrix_mul_le_one hk.1 h
  have hpos : 0 < nuM (F := F) a O_M := hO_open.measure_pos _ ⟨0, fun _ _ => by simp⟩
  have hlt : nuM (F := F) a O_M < ⊤ := hO_compact.measure_lt_top
  have heq := congr_arg (fun μ : Measure (Mat F a) => μ O_M) hsmul
  rw [Measure.map_apply hmc hO_open.measurableSet, hO_pre, FunLike.coe_smul, Pi.smul_apply,
    ENNReal.smul_def, smul_eq_mul] at heq
  have h1 : (Measure.addHaarScalarFactor (Measure.map (fun X : Mat F a => (k : Mat F a) * X) (nuM (F := F) a))
      (nuM (F := F) a) : ℝ≥0∞) = 1 :=
    (ENNReal.mul_eq_right hpos.ne' hlt.ne).mp heq.symm
  have h1' : Measure.addHaarScalarFactor (Measure.map (fun X : Mat F a => (k : Mat F a) * X) (nuM (F := F) a))
      (nuM (F := F) a) = 1 := by exact_mod_cast h1
  rw [hsmul, h1', one_smul]

/-- Right multiplication by `k ∈ Ksub F a` preserves `nuM`. -/
lemma map_mulRight_Ksub_nuM {a : ℕ} {k : (Mat F a)ˣ} (hk : k ∈ Ksub F a) :
    Measure.map (fun X : Mat F a => X * (k : Mat F a)) (nuM (F := F) a) = nuM (F := F) a := by
  have := isAddHaarMeasure_nuM (F := F) a
  have hmc : Measurable (fun X : Mat F a => X * (k : Mat F a)) :=
    (continuous_id.mul continuous_const).measurable
  have hinv : (Measure.map (fun X : Mat F a => X * (k : Mat F a)) (nuM (F := F) a)).IsAddLeftInvariant := by
    refine ⟨fun A => ?_⟩
    have hma : Measurable (fun X : Mat F a => A + X) := (continuous_const.add continuous_id).measurable
    have hma' : Measurable (fun X : Mat F a => A * (↑k⁻¹ : Mat F a) + X) :=
      (continuous_const.add continuous_id).measurable
    rw [Measure.map_map hma hmc]
    have hcomp : ((fun X : Mat F a => A + X) ∘ fun X => X * (k : Mat F a)) =
        (fun X => X * (k : Mat F a)) ∘ (fun X => A * (↑k⁻¹ : Mat F a) + X) := by
      funext X; simp [add_mul, mul_assoc]
    rw [hcomp, ← Measure.map_map hmc hma', map_add_left_eq_self]
  have hfin : IsFiniteMeasureOnCompacts (Measure.map (fun X : Mat F a => X * (k : Mat F a)) (nuM (F := F) a)) := by
    refine ⟨fun C hC => ?_⟩
    rw [Measure.map_apply hmc hC.measurableSet]
    have hpre : (fun X : Mat F a => X * (k : Mat F a)) ⁻¹' C =
        (fun X : Mat F a => X * (↑k⁻¹ : Mat F a)) '' C := by
      ext X; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun h => ⟨_, h, by simp [mul_assoc]⟩, fun ⟨Y, hY, hYX⟩ => by rw [← hYX]; simpa [mul_assoc] using hY⟩
    rw [hpre]
    exact (hC.image (continuous_id.mul continuous_const)).measure_lt_top
  have hsf : SigmaFinite (Measure.map (fun X : Mat F a => X * (k : Mat F a)) (nuM (F := F) a)) :=
    sigmaFinite_of_compact_fin_mat _
  have hsmul := Measure.isAddLeftInvariant_eq_smul
    (Measure.map (fun X : Mat F a => X * (k : Mat F a)) (nuM (F := F) a)) (nuM (F := F) a)
  let O_M : Set (Mat F a) := {X | ∀ i j, ‖X i j‖ ≤ 1}
  have hO_open : IsOpen O_M := by
    have hball : IsOpen {x : F | ‖x‖ ≤ 1} := by
      have : {x : F | ‖x‖ ≤ 1} = Metric.closedBall (0 : F) 1 := by ext x; simp [Metric.mem_closedBall]
      rw [this]; exact IsUltrametricDist.isOpen_closedBall (0 : F) one_ne_zero
    have heq : O_M = ⋂ i : Fin a, ⋂ j : Fin a, (fun X : Mat F a => X i j) ⁻¹' {x : F | ‖x‖ ≤ 1} := by
      ext X; simp [O_M]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hball.preimage ((continuous_apply j).comp (continuous_apply i))
  have hO_compact : IsCompact O_M := by
    have himg : O_M = (matEquivPi F a).symm '' Set.univ.pi (fun _ : IdxM a => Metric.closedBall (0 : F) 1) := by
      ext X; simp only [O_M, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies,
        Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun h => ⟨matEquivPi F a X, fun p => h p.1 p.2, rfl⟩, fun ⟨v, hv, hvX⟩ i j => by rw [← hvX]; exact hv (i, j)⟩
    rw [himg]
    exact (isCompact_univ_pi fun _ => isCompact_closedBall (0 : F) 1).image (matEquivPi F a).symm.continuous
  have hO_pre : (fun X : Mat F a => X * (k : Mat F a)) ⁻¹' O_M = O_M := by
    ext X
    simp only [Set.mem_preimage, O_M, Set.mem_ofPred_eq]
    constructor
    · intro h
      have h1 := norm_matrix_mul_le_one h hk.2
      simpa [mul_assoc] using h1
    · intro h; exact norm_matrix_mul_le_one h hk.1
  have hpos : 0 < nuM (F := F) a O_M := hO_open.measure_pos _ ⟨0, fun _ _ => by simp⟩
  have hlt : nuM (F := F) a O_M < ⊤ := hO_compact.measure_lt_top
  have heq := congr_arg (fun μ : Measure (Mat F a) => μ O_M) hsmul
  rw [Measure.map_apply hmc hO_open.measurableSet, hO_pre, FunLike.coe_smul, Pi.smul_apply,
    ENNReal.smul_def, smul_eq_mul] at heq
  have h1 : (Measure.addHaarScalarFactor (Measure.map (fun X : Mat F a => X * (k : Mat F a)) (nuM (F := F) a))
      (nuM (F := F) a) : ℝ≥0∞) = 1 :=
    (ENNReal.mul_eq_right hpos.ne' hlt.ne).mp heq.symm
  have h1' : Measure.addHaarScalarFactor (Measure.map (fun X : Mat F a => X * (k : Mat F a)) (nuM (F := F) a))
      (nuM (F := F) a) = 1 := by exact_mod_cast h1
  rw [hsmul, h1', one_smul]

/-- Left multiplication by `b ∈ Bsub F a` scales `nuM` by `(modF (det b)^a)⁻¹`. -/
lemma map_mulLeft_Bsub_nuM {a : ℕ} (b : Bsub F a) :
    Measure.map (fun X : Mat F a => (b.1 : Mat F a) * X) (nuM (F := F) a) =
      (((modF (detUnit b.1)) ^ a : ℝ≥0) : ℝ≥0∞)⁻¹ • nuM (F := F) a := by
  let key : IdxM a → ℕ := fun p => p.1.val * (a + 1) + p.2.val
  let e : Fin (Fintype.card (IdxM a)) ≃ IdxM a := equivOfNatKey key (key_pair_injective a)
  let d : IdxM a → Fˣ := fun p => bDiag b p.1
  let c : IdxM a → IdxM a → F := fun p q => if p.2 = q.2 then (b.1 : Mat F a) p.1 q.1 else 0
  let T : (IdxM a → F) → (IdxM a → F) := fun v p =>
    (d p : F) * v p + ∑ q ∈ Finset.univ.filter (fun q => e.symm p < e.symm q), c p q * v q
  have hT_meas : Measurable T := by
    refine Measurable.of_eval fun p => ?_
    exact ((continuous_const.mul (continuous_apply p)).measurable).add
      (Finset.measurable_sum _ fun q _ => (continuous_const.mul (continuous_apply q)).measurable)
  have hT_eq : (fun X : Mat F a => (b.1 : Mat F a) * X) ∘ (matEquivPi F a).symm =
      (matEquivPi F a).symm ∘ T := by
    funext v; ext i j
    change ((b.1 : Mat F a) * (matEquivPi F a).symm v) i j = T v (i, j)
    rw [Matrix.mul_apply]
    change ∑ r : Fin a, (b.1 : Mat F a) i r * v (r, j) = T v (i, j)
    simp only [T, d, c]
    have h1 := Finset.add_sum_erase Finset.univ (fun r : Fin a => (b.1 : Mat F a) i r * v (r, j)) (Finset.mem_univ i)
    rw [← h1]
    congr 1
    have hfiltL : ∑ r ∈ Finset.univ.erase i, (b.1 : Mat F a) i r * v (r, j) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin a => i < r), (b.1 : Mat F a) i r * v (r, j) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro r hr
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hr).2.ne', Finset.mem_univ r⟩
      · intro r hr hnot
        have hne : r ≠ i := (Finset.mem_erase.mp hr).1
        have hlt : r < i := lt_of_le_of_ne (le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)) hne
        rw [b.2 i r hlt, zero_mul]
    rw [hfiltL]
    let S' : Finset (IdxM a) := (Finset.univ.filter (fun r : Fin a => i < r)).image (fun r => (r, j))
    have hfiltR : ∑ q ∈ Finset.univ.filter (fun q => e.symm (i, j) < e.symm q),
          (if j = q.2 then (b.1 : Mat F a) i q.1 else 0) * v q =
        ∑ q ∈ S', (if j = q.2 then (b.1 : Mat F a) i q.1 else 0) * v q := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro q hq
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
        have hir : i < r := (Finset.mem_filter.mp hr).2
        have hklt : key (i, j) < key (r, j) := by
          simp only [key]
          have : i.val * (a + 1) < r.val * (a + 1) := Nat.mul_lt_mul_of_pos_right hir (Nat.succ_pos a)
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, equivOfNatKey_symm_lt key (key_pair_injective a) hklt⟩
      · intro q hq hnot
        by_cases hj : j = q.2
        · exfalso
          have hlt : e.symm (i, j) < e.symm q := (Finset.mem_filter.mp hq).2
          have hnotlt : ¬ i < q.1 := fun hir =>
            hnot (Finset.mem_image.mpr ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩, Prod.ext rfl hj⟩)
          rcases eq_or_lt_of_le (le_of_not_gt hnotlt) with heq | hql
          · have hqeq : q = (i, j) := Prod.ext heq hj.symm
            exact lt_irrefl _ (hqeq ▸ hlt)
          · have hklt : key q < key (i, j) := by
              simp only [key, ← hj]
              have : q.1.val * (a + 1) < i.val * (a + 1) := Nat.mul_lt_mul_of_pos_right hql (Nat.succ_pos a)
              omega
            exact lt_asymm hlt (equivOfNatKey_symm_lt key (key_pair_injective a) hklt)
        · simp [hj]
    rw [hfiltR, Finset.sum_image (fun r₁ _ r₂ _ h => congr_arg Prod.fst h)]
    refine Finset.sum_congr rfl fun r _ => by simp
  have hmc : Measurable (fun X : Mat F a => (b.1 : Mat F a) * X) :=
    (continuous_const.mul continuous_id).measurable
  simp only [nuM]
  rw [Measure.map_map hmc (matEquivPi F a).symm.continuous.measurable, hT_eq,
    ← Measure.map_map (matEquivPi F a).symm.continuous.measurable hT_meas,
    map_upperTri_equiv e d c, Measure.map_smul]
  · congr 1
    rw [detUnit_eq_prod_bDiag, show modF (∏ i : Fin a, bDiag b i) = ∏ i : Fin a, modF (bDiag b i) from by
      clear hT_eq hT_meas T c d e key hmc
      induction (Finset.univ : Finset (Fin a)) using Finset.induction_on with
      | empty => simpa using modF_one (F := F)
      | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, modF_mul, ih]]
    rw [Fintype.prod_prod_type]
    simp only [d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.coe_pow, ennreal_coe_prod, ← Finset.prod_pow,
      show (∏ i : Fin a, ((modF (bDiag b i) : ℝ≥0∞) ^ a)) = ∏ i : Fin a, (((modF (bDiag b i) ^ a : ℝ≥0) : ℝ≥0∞)) from
        Finset.prod_congr rfl fun i _ => (ENNReal.coe_pow _ _).symm,
      ennreal_prod_inv_coe]
    refine Finset.prod_congr rfl fun i _ => by rw [ENNReal.coe_pow, ENNReal.inv_pow]
  · exact (matEquivPi F a).symm.continuous.measurable.aemeasurable

/-- Right multiplication by `b ∈ Bsub F a` scales `nuM` by `(modF (det b)^a)⁻¹`. -/
lemma map_mulRight_Bsub_nuM {a : ℕ} (b : Bsub F a) :
    Measure.map (fun X : Mat F a => X * (b.1 : Mat F a)) (nuM (F := F) a) =
      (((modF (detUnit b.1)) ^ a : ℝ≥0) : ℝ≥0∞)⁻¹ • nuM (F := F) a := by
  let key : IdxM a → ℕ := fun p => p.1.val * (a + 1) + p.2.val
  let e : Fin (Fintype.card (IdxM a)) ≃ IdxM a := equivOfNatKey key (key_pair_injective a)
  let d : IdxM a → Fˣ := fun p => bDiag b p.2
  let c : IdxM a → IdxM a → F := fun p q => if p.1 = q.1 then (b.1 : Mat F a) q.2 p.2 else 0
  let T : (IdxM a → F) → (IdxM a → F) := fun v p =>
    (d p : F) * v p + ∑ q ∈ Finset.univ.filter (fun q => e.symm q < e.symm p), c p q * v q
  have hT_meas : Measurable T := by
    refine Measurable.of_eval fun p => ?_
    exact ((continuous_const.mul (continuous_apply p)).measurable).add
      (Finset.measurable_sum _ fun q _ => (continuous_const.mul (continuous_apply q)).measurable)
  have hT_eq : (fun X : Mat F a => X * (b.1 : Mat F a)) ∘ (matEquivPi F a).symm =
      (matEquivPi F a).symm ∘ T := by
    funext v; ext i j
    change ((matEquivPi F a).symm v * (b.1 : Mat F a)) i j = T v (i, j)
    rw [Matrix.mul_apply]
    change ∑ s : Fin a, v (i, s) * (b.1 : Mat F a) s j = T v (i, j)
    simp only [T, d, c]
    have h1 := Finset.add_sum_erase Finset.univ (fun s : Fin a => v (i, s) * (b.1 : Mat F a) s j) (Finset.mem_univ j)
    rw [← h1, mul_comm (v (i, j))]
    congr 1
    have hfiltL : ∑ s ∈ Finset.univ.erase j, v (i, s) * (b.1 : Mat F a) s j =
        ∑ s ∈ Finset.univ.filter (fun s : Fin a => s < j), (b.1 : Mat F a) s j * v (i, s) := by
      have hcomm : ∑ s ∈ Finset.univ.erase j, v (i, s) * (b.1 : Mat F a) s j =
          ∑ s ∈ Finset.univ.erase j, (b.1 : Mat F a) s j * v (i, s) :=
        Finset.sum_congr rfl fun s _ => mul_comm _ _
      rw [hcomm]
      symm
      refine Finset.sum_subset ?_ ?_
      · intro s hs
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hs).2.ne, Finset.mem_univ s⟩
      · intro s hs hnot
        have hne : s ≠ j := (Finset.mem_erase.mp hs).1
        have hgt : j < s := lt_of_le_of_ne (le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)) hne.symm
        rw [b.2 s j hgt, zero_mul]
    rw [hfiltL]
    let S' : Finset (IdxM a) := (Finset.univ.filter (fun s : Fin a => s < j)).image (fun s => (i, s))
    have hfiltR : ∑ q ∈ Finset.univ.filter (fun q => e.symm q < e.symm (i, j)),
          (if i = q.1 then (b.1 : Mat F a) q.2 j else 0) * v q =
        ∑ q ∈ S', (if i = q.1 then (b.1 : Mat F a) q.2 j else 0) * v q := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro q hq
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
        have hsj : s < j := (Finset.mem_filter.mp hs).2
        have hklt : key (i, s) < key (i, j) := by
          simp only [key]; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, equivOfNatKey_symm_lt key (key_pair_injective a) hklt⟩
      · intro q hq hnot
        by_cases hi : i = q.1
        · exfalso
          have hlt : e.symm q < e.symm (i, j) := (Finset.mem_filter.mp hq).2
          have hnotlt : ¬ q.2 < j := fun hqj =>
            hnot (Finset.mem_image.mpr ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqj⟩, Prod.ext hi rfl⟩)
          rcases eq_or_lt_of_le (le_of_not_gt hnotlt) with heq | hql
          · have hqeq : q = (i, j) := Prod.ext hi.symm heq.symm
            exact lt_irrefl _ (hqeq ▸ hlt)
          · have hklt : key (i, j) < key q := by
              simp only [key, ← hi]; omega
            exact lt_asymm hlt (equivOfNatKey_symm_lt key (key_pair_injective a) hklt)
        · simp [hi]
    rw [hfiltR, Finset.sum_image (fun s₁ _ s₂ _ h => congr_arg Prod.snd h)]
    refine Finset.sum_congr rfl fun s _ => by simp
  have hmc : Measurable (fun X : Mat F a => X * (b.1 : Mat F a)) :=
    (continuous_id.mul continuous_const).measurable
  simp only [nuM]
  rw [Measure.map_map hmc (matEquivPi F a).symm.continuous.measurable, hT_eq,
    ← Measure.map_map (matEquivPi F a).symm.continuous.measurable hT_meas,
    map_lowerTri_equiv e d c, Measure.map_smul]
  · congr 1
    rw [detUnit_eq_prod_bDiag, show modF (∏ i : Fin a, bDiag b i) = ∏ i : Fin a, modF (bDiag b i) from by
      clear hT_eq hT_meas T c d e key hmc
      induction (Finset.univ : Finset (Fin a)) using Finset.induction_on with
      | empty => simpa using modF_one (F := F)
      | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, modF_mul, ih]]
    rw [Fintype.prod_prod_type_right]
    simp only [d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.coe_pow, ennreal_coe_prod, ← Finset.prod_pow,
      show (∏ j : Fin a, ((modF (bDiag b j) : ℝ≥0∞) ^ a)) = ∏ j : Fin a, (((modF (bDiag b j) ^ a : ℝ≥0) : ℝ≥0∞)) from
        Finset.prod_congr rfl fun j _ => (ENNReal.coe_pow _ _).symm,
      ennreal_prod_inv_coe]
    refine Finset.prod_congr rfl fun j _ => by rw [ENNReal.coe_pow, ENNReal.inv_pow]
  · exact (matEquivPi F a).symm.continuous.measurable.aemeasurable

/-- Left multiplication by any `g : (Mat F a)ˣ` scales `nuM` by `(modF (det g)^a)⁻¹`. -/
lemma map_mulLeft_nuM {a : ℕ} (g : (Mat F a)ˣ) :
    Measure.map (fun X : Mat F a => (g : Mat F a) * X) (nuM (F := F) a) =
      (((modF (detUnit g)) ^ a : ℝ≥0) : ℝ≥0∞)⁻¹ • nuM (F := F) a := by
  obtain ⟨k, hk, b, hb, rfl⟩ := iwasawa_exists g
  let bs : Bsub F a := ⟨b, hb⟩
  have hcomp : (fun X : Mat F a => ((k * b : (Mat F a)ˣ) : Mat F a) * X) =
      (fun X : Mat F a => (k : Mat F a) * X) ∘ (fun X : Mat F a => (bs.1 : Mat F a) * X) := by
    funext X; simp [bs, mul_assoc]
  have hmk : Measurable (fun X : Mat F a => (k : Mat F a) * X) := (continuous_const.mul continuous_id).measurable
  have hmb : Measurable (fun X : Mat F a => (bs.1 : Mat F a) * X) := (continuous_const.mul continuous_id).measurable
  rw [hcomp, ← Measure.map_map hmk hmb, map_mulLeft_Bsub_nuM bs, Measure.map_smul,
    map_mulLeft_Ksub_nuM hk]
  · congr 2
    rw [detUnit_mul, modF_mul, modF_eq_one_of_norm_eq_one (detUnit k) (det_norm_eq_one_of_mem_Ksub hk), one_mul]
  · exact hmk.aemeasurable

/-- Right multiplication by any `g : (Mat F a)ˣ` scales `nuM` by `(modF (det g)^a)⁻¹`. -/
lemma map_mulRight_nuM {a : ℕ} (g : (Mat F a)ˣ) :
    Measure.map (fun X : Mat F a => X * (g : Mat F a)) (nuM (F := F) a) =
      (((modF (detUnit g)) ^ a : ℝ≥0) : ℝ≥0∞)⁻¹ • nuM (F := F) a := by
  obtain ⟨k, hk, b, hb, hgi⟩ := iwasawa_exists g⁻¹
  have hg : g = b⁻¹ * k⁻¹ := by
    calc g = (g⁻¹)⁻¹ := (inv_inv g).symm
      _ = (k * b)⁻¹ := by rw [hgi]
      _ = b⁻¹ * k⁻¹ := mul_inv_rev k b
  have hk' : k⁻¹ ∈ Ksub F a := (Ksub F a).inv_mem hk
  have hb' : b⁻¹ ∈ Bsub F a := (Bsub F a).inv_mem hb
  let bs : Bsub F a := ⟨b⁻¹, hb'⟩
  rw [hg]
  have hcomp : (fun X : Mat F a => X * ((b⁻¹ * k⁻¹ : (Mat F a)ˣ) : Mat F a)) =
      (fun X : Mat F a => X * (↑k⁻¹ : Mat F a)) ∘ (fun X : Mat F a => X * (bs.1 : Mat F a)) := by
    funext X; simp [bs, mul_assoc]
  have hmk : Measurable (fun X : Mat F a => X * (↑k⁻¹ : Mat F a)) := (continuous_id.mul continuous_const).measurable
  have hmb : Measurable (fun X : Mat F a => X * (bs.1 : Mat F a)) := (continuous_id.mul continuous_const).measurable
  rw [hcomp, ← Measure.map_map hmk hmb, map_mulRight_Bsub_nuM bs, Measure.map_smul,
    map_mulRight_Ksub_nuM hk']
  · congr 2
    rw [detUnit_mul, modF_mul, modF_eq_one_of_norm_eq_one (detUnit k⁻¹) (det_norm_eq_one_of_mem_Ksub hk'), mul_one]
  · exact hmk.aemeasurable

/-- Conjugation by any `g : (Mat F a)ˣ` preserves additive Haar measure `nuM`. -/
lemma map_AdMat_nuM {a : ℕ} (g : (Mat F a)ˣ) :
    Measure.map (AdMat g) (nuM (F := F) a) = nuM (F := F) a := by
  have hcomp : AdMat g =
      (fun X : Mat F a => X * (↑g⁻¹ : Mat F a)) ∘ (fun X : Mat F a => (g : Mat F a) * X) := by
    funext X; rfl
  have hmR : Measurable (fun X : Mat F a => X * (↑g⁻¹ : Mat F a)) := (continuous_id.mul continuous_const).measurable
  have hmL : Measurable (fun X : Mat F a => (g : Mat F a) * X) := (continuous_const.mul continuous_id).measurable
  rw [hcomp, ← Measure.map_map hmR hmL, map_mulLeft_nuM g, Measure.map_smul, map_mulRight_nuM g⁻¹, smul_smul]
  · have hdet : detUnit g⁻¹ = (detUnit g)⁻¹ := by
      have h := detUnit_mul g g⁻¹
      rw [mul_inv_cancel] at h
      have h1 : detUnit (1 : (Mat F a)ˣ) = 1 := by ext; simp [detUnit]
      rw [h1] at h
      exact eq_inv_of_mul_eq_one_right h.symm
    rw [hdet, modF_inv, inv_pow, ENNReal.coe_inv (pow_ne_zero a (modF_ne_zero _)), inv_inv,
      ENNReal.inv_mul_cancel (by exact_mod_cast pow_ne_zero a (modF_ne_zero _)) ENNReal.coe_ne_top, one_smul]
  · exact hmR.aemeasurable

/-- Extended modulus `modF0 : F → ℝ≥0∞` (equals `modF` on `Fˣ`, `0` at `0`). -/
noncomputable def modF0 (x : F) : ℝ≥0∞ :=
  if h : x ≠ 0 then (modF (Units.mk0 x h) : ℝ≥0∞) else 0

omit [IsUltrametricDist F] [SecondCountableTopology F] in
lemma modF0_of_ne_zero {x : F} (hx : x ≠ 0) :
    modF0 (F := F) x = (modF (Units.mk0 x hx) : ℝ≥0∞) := by
  unfold modF0; split_ifs; rfl

omit [IsUltrametricDist F] [SecondCountableTopology F] in
lemma modF0_unit (c : Fˣ) : modF0 (c : F) = (modF c : ℝ≥0∞) := by
  rw [modF0_of_ne_zero c.ne_zero]
  have h : Units.mk0 (c : F) c.ne_zero = c := Units.ext rfl
  rw [h]

lemma continuousOn_modF0 : ContinuousOn (modF0 (F := F)) ({0}ᶜ : Set F) := by
  intro y hy
  have hy0 : y ≠ 0 := Set.mem_compl_singleton_iff.mp hy
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hconst : ∀ x ∈ Metric.ball y ‖y‖, modF0 x = modF0 y := by
    intro x hx
    have hlt : ‖x - y‖ < ‖y‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hnorm : ‖x‖ = ‖y‖ := by
      have hle1 : ‖x‖ ≤ ‖y‖ := by
        have hx' : x = (x - y) + y := by abel
        rw [hx']
        exact (IsUltrametricDist.norm_add_le_max (x - y) y).trans (max_le hlt.le le_rfl)
      have hle2 : ‖y‖ ≤ ‖x‖ := by
        by_contra hlt'
        have hy' : y = x + (-(x - y)) := by abel
        have h1 : ‖x + (-(x - y))‖ ≤ max ‖x‖ ‖-(x - y)‖ := IsUltrametricDist.norm_add_le_max x (-(x - y))
        rw [← hy', norm_neg] at h1
        exact not_lt_of_ge h1 (max_lt (lt_of_not_ge hlt') hlt)
      exact le_antisymm hle1 hle2
    have hx0 : x ≠ 0 := norm_pos_iff.mp (hnorm ▸ hpos)
    let cx : Fˣ := Units.mk0 x hx0
    let cy : Fˣ := Units.mk0 y hy0
    have hratio : ‖((cx * cy⁻¹ : Fˣ) : F)‖ = 1 := by
      have : ((cx * cy⁻¹ : Fˣ) : F) = x * y⁻¹ := rfl
      rw [this, norm_mul, norm_inv, hnorm, mul_inv_cancel₀ hpos.ne']
    have hmod : modF cx = modF cy := by
      have h1 := modF_eq_one_of_norm_eq_one (cx * cy⁻¹) hratio
      rw [modF_mul, modF_inv] at h1
      have := congr_arg (· * modF cy) h1
      simpa [mul_assoc, inv_mul_cancel₀ (modF_ne_zero cy)] using this
    rw [modF0_of_ne_zero hx0, modF0_of_ne_zero hy0]
    exact congr_arg ((↑) : ℝ≥0 → ℝ≥0∞) hmod
  have hmem : Metric.ball y ‖y‖ ∈ 𝓝[({0}ᶜ : Set F)] y :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds y hpos)
  exact continuousWithinAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem hmem hconst) rfl

lemma measurable_modF0 : Measurable (modF0 (F := F)) := by
  refine measurable_of_isOpen fun U hU => ?_
  have h1 : IsOpen (({0}ᶜ : Set F) ∩ modF0 ⁻¹' U) :=
    continuousOn_modF0.isOpen_inter_preimage isOpen_compl_singleton hU
  have heq : modF0 ⁻¹' U = (({0}ᶜ : Set F) ∩ modF0 ⁻¹' U) ∪ (if (0 : ℝ≥0∞) ∈ U then {0} else ∅) := by
    ext x
    by_cases hx : x = 0
    · subst hx
      simp [modF0]
    · simp [hx]
  rw [heq]
  refine h1.measurableSet.union ?_
  split_ifs
  · exact measurableSet_singleton 0
  · exact MeasurableSet.empty

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
private lemma continuous_finset_sum_aux {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → X → F) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
private lemma continuous_finset_prod_aux {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → X → F) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma continuous_matrix_det (a : ℕ) : Continuous (Matrix.det : Mat F a → F) := by
  have heq : (Matrix.det : Mat F a → F) = fun A =>
      ∑ σ : Equiv.Perm (Fin a), (Equiv.Perm.sign σ : F) * ∏ j : Fin a, A (σ j) j := by
    funext A; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact continuous_finset_sum_aux _ _ fun σ _ =>
    continuous_const.mul (continuous_finset_prod_aux _ _ fun j _ =>
      (continuous_apply j).comp (continuous_apply (σ j)))

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma continuous_matrix_adjugate (a : ℕ) : Continuous (Matrix.adjugate : Mat F a → Mat F a) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have heq : (fun A : Mat F a => Matrix.adjugate A i j) =
      fun A => Matrix.det (A.updateRow j (Pi.single i (1 : F))) := by
    funext A; exact Matrix.adjugate_apply A i j
  rw [heq]
  refine (continuous_matrix_det (F := F) a).comp (continuous_pi fun r => continuous_pi fun c => ?_)
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne hr]; exact (continuous_apply c).comp (continuous_apply r)

/-- Open subset of invertible matrices inside `Mat F a`. -/
def glSet (F : Type) [Field F] (a : ℕ) : Set (Mat F a) := {X | Matrix.det X ≠ 0}

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma isOpen_glSet (a : ℕ) : IsOpen (glSet F a) :=
  isOpen_compl_singleton.preimage (continuous_matrix_det (F := F) a)

/-- Homeomorphism between `glSet F a` and `(Mat F a)ˣ`. -/
noncomputable def glOpenEquiv (a : ℕ) : glSet F a ≃ₜ (Mat F a)ˣ where
  toFun := fun X => Matrix.nonsingInvUnit X.1 (isUnit_iff_ne_zero.mpr X.2)
  invFun := fun g => ⟨(g : Mat F a), det_ne_zero_of_unit g⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => Units.ext rfl
  continuous_toFun := by
    rw [Units.continuous_iff]
    refine ⟨continuous_subtype_val, ?_⟩
    have hinv : (fun X : glSet F a => (((Matrix.nonsingInvUnit X.1 (isUnit_iff_ne_zero.mpr X.2))⁻¹ : (Mat F a)ˣ) : Mat F a)) =
        fun X => (Matrix.det X.1)⁻¹ • Matrix.adjugate X.1 := by
      funext X
      change X.1⁻¹ = (Matrix.det X.1)⁻¹ • Matrix.adjugate X.1
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv]
    exact (((continuous_matrix_det (F := F) a).comp continuous_subtype_val).inv₀ (fun X => X.2)).smul
      ((continuous_matrix_adjugate (F := F) a).comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk Units.continuous_val _

scoped instance instSecondCountableUnits (a : ℕ) : SecondCountableTopology (Mat F a)ˣ :=
  (glOpenEquiv (F := F) a).symm.isInducing.secondCountableTopology

scoped instance instMeasurableSpaceUnits (a : ℕ) : MeasurableSpace (Mat F a)ˣ := borel (Mat F a)ˣ
scoped instance instBorelSpaceUnits (a : ℕ) : BorelSpace (Mat F a)ˣ := ⟨rfl⟩

/-- Measurable map sending invertible matrices to `(Mat F a)ˣ` (and singular matrices to `1`). -/
noncomputable def toGL {a : ℕ} (X : Mat F a) : (Mat F a)ˣ :=
  if h : X ∈ glSet F a then glOpenEquiv (F := F) a ⟨X, h⟩ else 1

omit [IsUltrametricDist F] [ProperSpace F] in
lemma measurable_toGL (a : ℕ) : Measurable (toGL (F := F) (a := a)) := by
  refine measurable_of_isOpen fun U hU => ?_
  have h1 : IsOpen ((Subtype.val : glSet F a → Mat F a) '' ((glOpenEquiv (F := F) a) ⁻¹' U)) :=
    (isOpen_glSet (F := F) a).isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage (glOpenEquiv (F := F) a).continuous)
  have heq : toGL ⁻¹' U =
      ((Subtype.val : glSet F a → Mat F a) '' ((glOpenEquiv (F := F) a) ⁻¹' U)) ∪
      (if (1 : (Mat F a)ˣ) ∈ U then (glSet F a)ᶜ else ∅) := by
    ext X
    by_cases hX : X ∈ glSet F a
    · simp only [Set.mem_preimage, toGL, hX, ↓reduceDIte, Set.mem_union, Set.mem_image]
      constructor
      · intro h; exact Or.inl ⟨⟨X, hX⟩, h, rfl⟩
      · rintro (⟨⟨Y, hY⟩, hYU, rfl⟩ | h2)
        · exact hYU
        · split_ifs at h2 <;> simp_all
    · simp only [Set.mem_preimage, toGL, hX, ↓reduceDIte, Set.mem_union, Set.mem_image]
      constructor
      · intro h; exact Or.inr (by simp [h, hX])
      · rintro (⟨⟨Y, hY⟩, _, rfl⟩ | h2)
        · exact absurd hY hX
        · split_ifs at h2 with h1U
          · exact h1U
          · simp at h2
  rw [heq]
  refine h1.measurableSet.union ?_
  split_ifs
  · exact (isOpen_glSet (F := F) a).measurableSet.compl
  · exact MeasurableSet.empty

/-- Weight `|det X|^{-a}` on `glSet F a`, zero outside. -/
noncomputable def wG {a : ℕ} (X : Mat F a) : ℝ≥0∞ :=
  (glSet F a).indicator (fun Y => ((modF0 (Matrix.det Y)) ^ a)⁻¹) X

lemma measurable_wG (a : ℕ) : Measurable (wG (F := F) (a := a)) :=
  (((measurable_modF0 (F := F)).comp (continuous_matrix_det (F := F) a).measurable).pow_const a).inv.indicator
    (isOpen_glSet (F := F) a).measurableSet

/-- Unnormalized unimodular Haar measure on `(Mat F a)ˣ`. -/
noncomputable def muGRaw (a : ℕ) : Measure (Mat F a)ˣ :=
  Measure.map (toGL (F := F) (a := a)) ((nuM (F := F) a).withDensity (wG (F := F) (a := a)))

lemma muGRaw_map_mulLeft {a : ℕ} (g₀ : (Mat F a)ˣ) :
    Measure.map (fun g : (Mat F a)ˣ => g₀ * g) (muGRaw (F := F) a) = muGRaw (F := F) a := by
  have hmL : Measurable (fun g : (Mat F a)ˣ => g₀ * g) := (continuous_const.mul continuous_id).measurable
  have hmX : Measurable (fun X : Mat F a => (g₀ : Mat F a) * X) := (continuous_const.mul continuous_id).measurable
  ext s hs
  rw [Measure.map_apply hmL hs, muGRaw, Measure.map_apply (measurable_toGL (F := F) a) (hmL hs),
    Measure.map_apply (measurable_toGL (F := F) a) hs,
    withDensity_apply _ ((measurable_toGL (F := F) a) (hmL hs)),
    withDensity_apply _ ((measurable_toGL (F := F) a) hs)]
  have hfn : ∀ X : Mat F a,
      (toGL ⁻¹' ((fun g => g₀ * g) ⁻¹' s)).indicator wG X =
      (((modF (detUnit g₀)) ^ a : ℝ≥0) : ℝ≥0∞) *
        (toGL ⁻¹' s).indicator wG ((g₀ : Mat F a) * X) := by
    intro X
    by_cases hX : X ∈ glSet F a
    · have hX' : (g₀ : Mat F a) * X ∈ glSet F a := by
        simp only [glSet, Set.mem_ofPred_eq, Matrix.det_mul]
        exact mul_ne_zero (det_ne_zero_of_unit g₀) hX
      have hgl : g₀ * toGL X = toGL ((g₀ : Mat F a) * X) := by
        apply Units.ext
        unfold toGL
        split_ifs
        rfl
      have hw : wG ((g₀ : Mat F a) * X) =
          (((modF (detUnit g₀)) ^ a : ℝ≥0) : ℝ≥0∞)⁻¹ * wG X := by
        simp only [wG, Set.indicator_of_mem hX, Set.indicator_of_mem hX', Matrix.det_mul]
        have hmod : modF0 (Matrix.det (g₀ : Mat F a) * Matrix.det X) =
            (modF (detUnit g₀) : ℝ≥0∞) * modF0 (Matrix.det X) := by
          have h1 : Matrix.det (g₀ : Mat F a) * Matrix.det X =
              ((detUnit g₀ * Units.mk0 (Matrix.det X) hX : Fˣ) : F) := rfl
          rw [h1, modF0_unit, modF_mul, ENNReal.coe_mul, modF0_of_ne_zero hX]
        rw [hmod, mul_pow, ENNReal.mul_inv (Or.inl (by exact_mod_cast pow_ne_zero a (modF_ne_zero _)))
          (Or.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top)), ENNReal.coe_pow]
      by_cases hs' : g₀ * toGL X ∈ s
      · have hs'' : toGL ((g₀ : Mat F a) * X) ∈ s := hgl ▸ hs'
        rw [Set.indicator_of_mem (show X ∈ toGL ⁻¹' ((fun g => g₀ * g) ⁻¹' s) from hs'),
          Set.indicator_of_mem (show ((g₀ : Mat F a) * X) ∈ toGL ⁻¹' s from hs''),
          hw, ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast pow_ne_zero a (modF_ne_zero _))
          ENNReal.coe_ne_top, one_mul]
      · have hs'' : toGL ((g₀ : Mat F a) * X) ∉ s := fun h => hs' (hgl.symm ▸ h)
        rw [Set.indicator_of_notMem (show X ∉ toGL ⁻¹' ((fun g => g₀ * g) ⁻¹' s) from hs'),
          Set.indicator_of_notMem (show ((g₀ : Mat F a) * X) ∉ toGL ⁻¹' s from hs''),
          mul_zero]
    · have hX' : (g₀ : Mat F a) * X ∉ glSet F a := by
        simp only [glSet, Set.mem_ofPred_eq, Matrix.det_mul, not_not] at hX ⊢
        rw [hX, mul_zero]
      have hw1 : wG X = 0 := Set.indicator_of_notMem hX _
      have hw2 : wG ((g₀ : Mat F a) * X) = 0 := Set.indicator_of_notMem hX' _
      simp [Set.indicator, hw1, hw2]
  rw [← lintegral_indicator ((measurable_toGL (F := F) a) (hmL hs)),
    ← lintegral_indicator ((measurable_toGL (F := F) a) hs)]
  have hfn' : Set.indicator (toGL ⁻¹' ((fun g => g₀ * g) ⁻¹' s)) (wG (F := F) (a := a)) =
      fun X => (((modF (detUnit g₀)) ^ a : ℝ≥0) : ℝ≥0∞) *
        Set.indicator (toGL ⁻¹' s) (wG (F := F) (a := a)) ((g₀ : Mat F a) * X) := by
    funext X; exact hfn X
  rw [hfn']
  have hmeas_comp : Measurable (fun X : Mat F a =>
      Set.indicator (toGL ⁻¹' s) (wG (F := F) (a := a)) ((g₀ : Mat F a) * X)) :=
    ((measurable_wG (F := F) a).indicator ((measurable_toGL (F := F) a) hs)).comp hmX
  rw [lintegral_const_mul _ hmeas_comp]
  have hch := lintegral_map ((measurable_wG (F := F) a).indicator ((measurable_toGL (F := F) a) hs)) hmX
    (μ := nuM (F := F) a)
  rw [← hch, map_mulLeft_nuM g₀, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast pow_ne_zero a (modF_ne_zero _)) ENNReal.coe_ne_top, one_mul]

lemma muGRaw_map_mulRight {a : ℕ} (g₀ : (Mat F a)ˣ) :
    Measure.map (fun g : (Mat F a)ˣ => g * g₀) (muGRaw (F := F) a) = muGRaw (F := F) a := by
  have hmR : Measurable (fun g : (Mat F a)ˣ => g * g₀) := (continuous_id.mul continuous_const).measurable
  have hmX : Measurable (fun X : Mat F a => X * (g₀ : Mat F a)) := (continuous_id.mul continuous_const).measurable
  ext s hs
  rw [Measure.map_apply hmR hs, muGRaw, Measure.map_apply (measurable_toGL (F := F) a) (hmR hs),
    Measure.map_apply (measurable_toGL (F := F) a) hs,
    withDensity_apply _ ((measurable_toGL (F := F) a) (hmR hs)),
    withDensity_apply _ ((measurable_toGL (F := F) a) hs)]
  have hfn : ∀ X : Mat F a,
      (toGL ⁻¹' ((fun g => g * g₀) ⁻¹' s)).indicator wG X =
      (((modF (detUnit g₀)) ^ a : ℝ≥0) : ℝ≥0∞) *
        (toGL ⁻¹' s).indicator wG (X * (g₀ : Mat F a)) := by
    intro X
    by_cases hX : X ∈ glSet F a
    · have hX' : X * (g₀ : Mat F a) ∈ glSet F a := by
        simp only [glSet, Set.mem_ofPred_eq, Matrix.det_mul]
        exact mul_ne_zero hX (det_ne_zero_of_unit g₀)
      have hgl : toGL X * g₀ = toGL (X * (g₀ : Mat F a)) := by
        apply Units.ext
        unfold toGL
        split_ifs
        rfl
      have hw : wG (X * (g₀ : Mat F a)) =
          (((modF (detUnit g₀)) ^ a : ℝ≥0) : ℝ≥0∞)⁻¹ * wG X := by
        simp only [wG, Set.indicator_of_mem hX, Set.indicator_of_mem hX', Matrix.det_mul]
        have hmod : modF0 (Matrix.det X * Matrix.det (g₀ : Mat F a)) =
            (modF (detUnit g₀) : ℝ≥0∞) * modF0 (Matrix.det X) := by
          have h1 : Matrix.det X * Matrix.det (g₀ : Mat F a) =
              ((detUnit g₀ * Units.mk0 (Matrix.det X) hX : Fˣ) : F) := by
            change Matrix.det X * Matrix.det (g₀ : Mat F a) = Matrix.det (g₀ : Mat F a) * Matrix.det X
            exact mul_comm _ _
          rw [h1, modF0_unit, modF_mul, ENNReal.coe_mul, modF0_of_ne_zero hX]
        rw [hmod, mul_pow, ENNReal.mul_inv (Or.inl (by exact_mod_cast pow_ne_zero a (modF_ne_zero _)))
          (Or.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top)), ENNReal.coe_pow]
      by_cases hs' : toGL X * g₀ ∈ s
      · have hs'' : toGL (X * (g₀ : Mat F a)) ∈ s := hgl ▸ hs'
        rw [Set.indicator_of_mem (show X ∈ toGL ⁻¹' ((fun g => g * g₀) ⁻¹' s) from hs'),
          Set.indicator_of_mem (show (X * (g₀ : Mat F a)) ∈ toGL ⁻¹' s from hs''),
          hw, ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast pow_ne_zero a (modF_ne_zero _))
          ENNReal.coe_ne_top, one_mul]
      · have hs'' : toGL (X * (g₀ : Mat F a)) ∉ s := fun h => hs' (hgl.symm ▸ h)
        rw [Set.indicator_of_notMem (show X ∉ toGL ⁻¹' ((fun g => g * g₀) ⁻¹' s) from hs'),
          Set.indicator_of_notMem (show (X * (g₀ : Mat F a)) ∉ toGL ⁻¹' s from hs''),
          mul_zero]
    · have hX' : X * (g₀ : Mat F a) ∉ glSet F a := by
        simp only [glSet, Set.mem_ofPred_eq, Matrix.det_mul, not_not] at hX ⊢
        rw [hX, zero_mul]
      have hw1 : wG X = 0 := Set.indicator_of_notMem hX _
      have hw2 : wG (X * (g₀ : Mat F a)) = 0 := Set.indicator_of_notMem hX' _
      simp [Set.indicator, hw1, hw2]
  rw [← lintegral_indicator ((measurable_toGL (F := F) a) (hmR hs)),
    ← lintegral_indicator ((measurable_toGL (F := F) a) hs)]
  have hfn' : Set.indicator (toGL ⁻¹' ((fun g => g * g₀) ⁻¹' s)) (wG (F := F) (a := a)) =
      fun X => (((modF (detUnit g₀)) ^ a : ℝ≥0) : ℝ≥0∞) *
        Set.indicator (toGL ⁻¹' s) (wG (F := F) (a := a)) (X * (g₀ : Mat F a)) := by
    funext X; exact hfn X
  rw [hfn']
  have hmeas_comp : Measurable (fun X : Mat F a =>
      Set.indicator (toGL ⁻¹' s) (wG (F := F) (a := a)) (X * (g₀ : Mat F a))) :=
    ((measurable_wG (F := F) a).indicator ((measurable_toGL (F := F) a) hs)).comp hmX
  rw [lintegral_const_mul _ hmeas_comp]
  have hch := lintegral_map ((measurable_wG (F := F) a).indicator ((measurable_toGL (F := F) a) hs)) hmX
    (μ := nuM (F := F) a)
  rw [← hch, map_mulRight_nuM g₀, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast pow_ne_zero a (modF_ne_zero _)) ENNReal.coe_ne_top, one_mul]

lemma muGRaw_open_pos {a : ℕ} {U : Set (Mat F a)ˣ} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < muGRaw (F := F) a U := by
  have := isOpenPosMeasure_nuM (F := F) a
  obtain ⟨g₀, hg₀⟩ := hne
  rw [muGRaw, Measure.map_apply (measurable_toGL (F := F) a) hU.measurableSet,
    withDensity_apply _ ((measurable_toGL (F := F) a) hU.measurableSet)]
  let V : Set (Mat F a) := (Subtype.val : glSet F a → Mat F a) '' ((glOpenEquiv (F := F) a) ⁻¹' U)
  have hV_open : IsOpen V :=
    (isOpen_glSet (F := F) a).isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage (glOpenEquiv (F := F) a).continuous)
  have hV_sub : V ⊆ toGL ⁻¹' U := by
    rintro X ⟨⟨Y, hY⟩, hYU, rfl⟩
    simpa [toGL, hY] using hYU
  have hX0 : (g₀ : Mat F a) ∈ V := ⟨⟨(g₀ : Mat F a), det_ne_zero_of_unit g₀⟩, by
    change glOpenEquiv (F := F) a ⟨(g₀ : Mat F a), det_ne_zero_of_unit g₀⟩ ∈ U
    have heq : glOpenEquiv (F := F) a ⟨(g₀ : Mat F a), det_ne_zero_of_unit g₀⟩ = g₀ := Units.ext rfl
    rwa [heq], rfl⟩
  have hpos_w : ∀ X ∈ V, 0 < wG X := by
    rintro X ⟨⟨Y, hY⟩, _, rfl⟩
    rw [wG, Set.indicator_of_mem hY, modF0_of_ne_zero hY]
    exact ENNReal.inv_pos.mpr (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  refine lt_of_lt_of_le ?_ (lintegral_mono_set hV_sub)
  rw [setLIntegral_pos_iff (measurable_wG (F := F) a)]
  have hsupp : V ⊆ Function.support (wG (F := F) (a := a)) := fun X hX => (hpos_w X hX).ne'
  rw [Set.inter_eq_right.mpr hsupp]
  exact hV_open.measure_pos _ ⟨(g₀ : Mat F a), hX0⟩

lemma muGRaw_Ksub_pos (a : ℕ) : 0 < muGRaw (F := F) a (Ksub F a : Set (Mat F a)ˣ) :=
  muGRaw_open_pos (isOpen_Ksub (F := F) a) ⟨1, (Ksub F a).one_mem⟩

lemma muGRaw_Ksub_lt_top (a : ℕ) : muGRaw (F := F) a (Ksub F a : Set (Mat F a)ˣ) < ⊤ := by
  have := isFiniteMeasureOnCompacts_nuM (F := F) a
  rw [muGRaw, Measure.map_apply (measurable_toGL (F := F) a) (isOpen_Ksub (F := F) a).measurableSet,
    withDensity_apply _ ((measurable_toGL (F := F) a) (isOpen_Ksub (F := F) a).measurableSet)]
  let O_M : Set (Mat F a) := {X | ∀ i j, ‖X i j‖ ≤ 1}
  have hO_compact : IsCompact O_M := by
    have himg : O_M = (matEquivPi F a).symm '' Set.univ.pi (fun _ : IdxM a => Metric.closedBall (0 : F) 1) := by
      ext X; simp only [O_M, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies,
        Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun h => ⟨matEquivPi F a X, fun p => h p.1 p.2, rfl⟩, fun ⟨v, hv, hvX⟩ i j => by rw [← hvX]; exact hv (i, j)⟩
    rw [himg]
    exact (isCompact_univ_pi fun _ => isCompact_closedBall (0 : F) 1).image (matEquivPi F a).symm.continuous
  have hle : ∀ X ∈ toGL ⁻¹' (Ksub F a : Set (Mat F a)ˣ), wG X ≤ O_M.indicator 1 X := by
    intro X hX
    by_cases hgl : X ∈ glSet F a
    · have hk : glOpenEquiv (F := F) a ⟨X, hgl⟩ ∈ Ksub F a := by
        simpa [Set.mem_preimage, toGL, hgl] using hX
      have hXO : X ∈ O_M := hk.1
      have hdet1 : ‖Matrix.det X‖ = 1 := det_norm_eq_one_of_mem_Ksub hk
      have hmod1 : modF0 (Matrix.det X) = 1 := by
        rw [modF0_of_ne_zero hgl]
        have h1 := modF_eq_one_of_norm_eq_one (Units.mk0 (Matrix.det X) hgl) hdet1
        rw [h1, ENNReal.coe_one]
      simp [wG, hgl, hmod1, Set.indicator_of_mem hXO]
    · simp [wG, hgl]
  calc ∫⁻ X in toGL ⁻¹' (Ksub F a : Set (Mat F a)ˣ), wG X ∂nuM (F := F) a
      ≤ ∫⁻ X in toGL ⁻¹' (Ksub F a : Set (Mat F a)ˣ), O_M.indicator 1 X ∂nuM (F := F) a :=
        setLIntegral_mono' ((measurable_toGL (F := F) a) (isOpen_Ksub (F := F) a).measurableSet) hle
    _ ≤ ∫⁻ X, O_M.indicator 1 X ∂nuM (F := F) a := setLIntegral_le_lintegral _ _
    _ = nuM (F := F) a O_M := by rw [lintegral_indicator_one hO_compact.measurableSet]
    _ < ⊤ := hO_compact.measure_lt_top

/-- Normalized unimodular Haar measure on `(Mat F a)ˣ` with `muG (Ksub F a) = 1`. -/
noncomputable def muG (a : ℕ) : Measure (Mat F a)ˣ :=
  (muGRaw (F := F) a (Ksub F a : Set (Mat F a)ˣ))⁻¹ • muGRaw (F := F) a

lemma muG_Ksub (a : ℕ) : muG (F := F) a (Ksub F a : Set (Mat F a)ˣ) = 1 := by
  simp only [muG, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (muGRaw_Ksub_pos (F := F) a).ne' (muGRaw_Ksub_lt_top (F := F) a).ne

lemma muG_map_mulLeft {a : ℕ} (g₀ : (Mat F a)ˣ) :
    Measure.map (fun g : (Mat F a)ˣ => g₀ * g) (muG (F := F) a) = muG (F := F) a := by
  have hm : Measurable (fun g : (Mat F a)ˣ => g₀ * g) := (continuous_const.mul continuous_id).measurable
  simp only [muG]
  rw [Measure.map_smul, muGRaw_map_mulLeft g₀]
  exact hm.aemeasurable

lemma muG_map_mulRight {a : ℕ} (g₀ : (Mat F a)ˣ) :
    Measure.map (fun g : (Mat F a)ˣ => g * g₀) (muG (F := F) a) = muG (F := F) a := by
  have hm : Measurable (fun g : (Mat F a)ˣ => g * g₀) := (continuous_id.mul continuous_const).measurable
  simp only [muG]
  rw [Measure.map_smul, muGRaw_map_mulRight g₀]
  exact hm.aemeasurable

/-- Projection `(Mat F a)ˣ → Ksub F a` sending elements outside `Ksub F a` to `1`. -/
noncomputable def toK {a : ℕ} (g : (Mat F a)ˣ) : Ksub F a :=
  if h : g ∈ Ksub F a then ⟨g, h⟩ else 1

omit [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma measurable_toK (a : ℕ) : Measurable (toK (F := F) (a := a)) := by
  refine measurable_of_isOpen fun U hU => ?_
  have h1 : IsOpen ((Subtype.val : Ksub F a → (Mat F a)ˣ) '' U) :=
    (isOpen_Ksub (F := F) a).isOpenEmbedding_subtypeVal.isOpenMap _ hU
  have heq : toK ⁻¹' U = ((Subtype.val : Ksub F a → (Mat F a)ˣ) '' U) ∪
      (if (1 : Ksub F a) ∈ U then (Ksub F a : Set (Mat F a)ˣ)ᶜ else ∅) := by
    ext g
    by_cases hg : g ∈ Ksub F a
    · simp only [Set.mem_preimage, toK, hg, ↓reduceDIte, Set.mem_union, Set.mem_image]
      constructor
      · intro h; exact Or.inl ⟨⟨g, hg⟩, h, rfl⟩
      · rintro (⟨⟨k, hk⟩, hkU, rfl⟩ | h2)
        · exact hkU
        · split_ifs at h2 <;> simp_all
    · simp only [Set.mem_preimage, toK, hg, ↓reduceDIte, Set.mem_union, Set.mem_image]
      constructor
      · intro h; exact Or.inr (by simp [h, hg])
      · rintro (⟨⟨k, hk⟩, _, rfl⟩ | h2)
        · exact absurd hk hg
        · split_ifs at h2 with h1U
          · exact h1U
          · simp at h2
  rw [heq]
  refine h1.measurableSet.union ?_
  split_ifs
  · exact (isOpen_Ksub (F := F) a).measurableSet.compl
  · exact MeasurableSet.empty

/-- Normalized Haar probability measure `ηK` on `Ksub F a`. -/
noncomputable def etaK (a : ℕ) : Measure (Ksub F a) :=
  Measure.map (toK (F := F) (a := a)) ((muG (F := F) a).restrict (Ksub F a : Set (Mat F a)ˣ))

lemma etaK_univ (a : ℕ) : etaK (F := F) a Set.univ = 1 := by
  rw [etaK, Measure.map_apply (measurable_toK (F := F) a) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, muG_Ksub]

lemma isProbabilityMeasure_etaK (a : ℕ) : IsProbabilityMeasure (etaK (F := F) a) :=
  ⟨etaK_univ (F := F) a⟩

omit [SecondCountableTopology F] in
lemma etaK_apply {a : ℕ} {s : Set (Ksub F a)} (hs : MeasurableSet s) :
    etaK (F := F) a s = muG (F := F) a ((Subtype.val : Ksub F a → (Mat F a)ˣ) '' s) := by
  rw [etaK, Measure.map_apply (measurable_toK (F := F) a) hs,
    Measure.restrict_apply ((measurable_toK (F := F) a) hs)]
  congr 1
  ext g
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨hg1, hg2⟩
    exact ⟨⟨g, hg2⟩, by simpa [toK, hg2] using hg1, rfl⟩
  · rintro ⟨⟨k, hk⟩, hks, rfl⟩
    exact ⟨by simpa [toK, hk] using hks, hk⟩

lemma etaK_map_mulRight {a : ℕ} (k₀ : Ksub F a) :
    Measure.map (fun k : Ksub F a => k * k₀) (etaK (F := F) a) = etaK (F := F) a := by
  have hm : Measurable (fun k : Ksub F a => k * k₀) := (continuous_id.mul continuous_const).measurable
  ext s hs
  rw [Measure.map_apply hm hs, etaK_apply (hm hs), etaK_apply hs]
  have hpre : (Subtype.val : Ksub F a → (Mat F a)ˣ) '' ((fun k : Ksub F a => k * k₀) ⁻¹' s) =
      (fun g : (Mat F a)ˣ => g * k₀.1) ⁻¹' ((Subtype.val : Ksub F a → (Mat F a)ˣ) '' s) := by
    ext g
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k * k₀, hk, rfl⟩
    · rintro ⟨k, hk, hkg⟩
      have hgK : g ∈ Ksub F a := by
        have : g = k.1 * k₀.1⁻¹ := by rw [hkg, mul_assoc, mul_inv_cancel, mul_one]
        rw [this]; exact (Ksub F a).mul_mem k.2 ((Ksub F a).inv_mem k₀.2)
      refine ⟨⟨g, hgK⟩, ?_, rfl⟩
      have heq : (⟨g, hgK⟩ : Ksub F a) * k₀ = k := Subtype.ext hkg.symm
      rwa [heq]
  rw [hpre]
  have hms : MeasurableSet ((Subtype.val : Ksub F a → (Mat F a)ˣ) '' s) :=
    (MeasurableEmbedding.subtype_coe (isOpen_Ksub (F := F) a).measurableSet).measurableSet_image.mpr hs
  have hmG : Measurable (fun g : (Mat F a)ˣ => g * k₀.1) := (continuous_id.mul continuous_const).measurable
  rw [← Measure.map_apply hmG hms, muG_map_mulRight k₀.1]

lemma etaK_open_pos {a : ℕ} {U : Set (Ksub F a)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < etaK (F := F) a U := by
  rw [etaK_apply hU.measurableSet, muG, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hopen : IsOpen ((Subtype.val : Ksub F a → (Mat F a)ˣ) '' U) :=
    (isOpen_Ksub (F := F) a).isOpenEmbedding_subtypeVal.isOpenMap _ hU
  obtain ⟨k, hk⟩ := hne
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (muGRaw_Ksub_lt_top (F := F) a).ne).ne'
    (muGRaw_open_pos hopen ⟨k.1, k, hk, rfl⟩).ne'


end OrbitMeasure

end HcNilCoadj
