import Mathlib
import Conjectures.EdgePublic.HcNilpotentCoadjointFourierCounterexample.GroupHaar

open MeasureTheory Filter Topology Function
open scoped ENNReal NNReal BigOperators Matrix HcNilCoadj Classical

namespace HcNilCoadj

section OrbitMeasure

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

/-- Product additive Haar measure on upper triangular coordinates `IdxU a → F`. -/
noncomputable abbrev nuU (a : ℕ) : Measure (IdxU a → F) :=
  Measure.pi fun _ : IdxU a => (Measure.addHaar : Measure F)

/-- Open set of invertible upper triangular coordinate vectors. -/
def bSet (F : Type) [Field F] (a : ℕ) : Set (IdxU a → F) :=
  {v | ∀ i : Fin a, v ⟨(i, i), le_rfl⟩ ≠ 0}

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma isOpen_bSet (a : ℕ) : IsOpen (bSet F a) := by
  have heq : bSet F a = ⋂ i : Fin a, (fun v : IdxU a → F => v ⟨(i, i), le_rfl⟩) ⁻¹' ({0}ᶜ : Set F) := by
    ext v; simp [bSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_compl_singleton.preimage (continuous_apply _)

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma toMatU_det {a : ℕ} (v : IdxU a → F) :
    Matrix.det (toMatU v) = ∏ i : Fin a, v ⟨(i, i), le_rfl⟩ := by
  have htri : (toMatU v).IsUpperTriangular := by
    intro i j hij
    have hnot : ¬ i ≤ j := not_le_of_gt hij
    simp [toMatU, hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_congr rfl fun i _ => by simp [toMatU]

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma toMatU_mem_Bsub {a : ℕ} {v : IdxU a → F} (hv : v ∈ bSet F a) :
    Matrix.nonsingInvUnit (toMatU v) (isUnit_iff_ne_zero.mpr (by
      rw [toMatU_det]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hv i)) ∈ Bsub F a := by
  intro i j hij
  have hnot : ¬ i ≤ j := not_le_of_gt hij
  change toMatU v i j = 0
  simp [toMatU, hnot]

/-- Homeomorphism between `bSet F a` and `Bsub F a`. -/
noncomputable def bOpenEquiv (a : ℕ) : bSet F a ≃ₜ Bsub F a where
  toFun := fun v => ⟨Matrix.nonsingInvUnit (toMatU v.1) (isUnit_iff_ne_zero.mpr (by
    rw [toMatU_det]; exact Finset.prod_ne_zero_iff.mpr fun i _ => v.2 i)), toMatU_mem_Bsub v.2⟩
  invFun := fun b => ⟨fun p => (b.1 : Mat F a) p.1.1 p.1.2, fun i => (bDiag b i).ne_zero⟩
  left_inv := fun v => by
    ext p
    change toMatU v.1 p.1.1 p.1.2 = v.1 p
    simp [toMatU, p.2]
  right_inv := fun b => by
    apply Subtype.ext; apply Units.ext; ext i j
    change toMatU (fun p : IdxU a => (b.1 : Mat F a) p.1.1 p.1.2) i j = (b.1 : Mat F a) i j
    by_cases h : i ≤ j
    · simp [toMatU, h]
    · simp only [toMatU, h, ↓reduceDIte]
      exact (b.2 i j (lt_of_not_ge h)).symm
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcomp : (fun v : bSet F a => Matrix.nonsingInvUnit (toMatU v.1)
        (isUnit_iff_ne_zero.mpr (by rw [toMatU_det]; exact Finset.prod_ne_zero_iff.mpr fun i _ => v.2 i))) =
        (glOpenEquiv (F := F) a) ∘ fun v => ⟨toMatU v.1, by
          simp only [glSet, Set.mem_ofPred_eq, toMatU_det]
          exact Finset.prod_ne_zero_iff.mpr fun i _ => v.2 i⟩ := rfl
    rw [hcomp]
    exact (glOpenEquiv (F := F) a).continuous.comp
      (Continuous.subtype_mk ((continuous_toMatU (F := F) a).comp continuous_subtype_val) _)
  continuous_invFun := by
    have hval : Continuous (fun g : (Mat F a)ˣ => (g : Mat F a)) := Units.continuous_val
    exact Continuous.subtype_mk (continuous_pi fun p : IdxU a =>
      ((continuous_apply p.1.2).comp ((continuous_apply p.1.1).comp
        (hval.comp continuous_subtype_val)))) _

local instance instSecondCountableBsub (a : ℕ) : SecondCountableTopology (Bsub F a) :=
  (bOpenEquiv (F := F) a).symm.isInducing.secondCountableTopology

local instance instSecondCountableKsub (a : ℕ) : SecondCountableTopology (Ksub F a) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Measurable map sending upper triangular coordinate vectors to `Bsub F a`. -/
noncomputable def toB {a : ℕ} (v : IdxU a → F) : Bsub F a :=
  if h : v ∈ bSet F a then bOpenEquiv (F := F) a ⟨v, h⟩ else 1

omit [IsUltrametricDist F] [ProperSpace F] in
lemma measurable_toB (a : ℕ) : Measurable (toB (F := F) (a := a)) := by
  refine measurable_of_isOpen fun U hU => ?_
  have h1 : IsOpen ((Subtype.val : bSet F a → (IdxU a → F)) '' ((bOpenEquiv (F := F) a) ⁻¹' U)) :=
    (isOpen_bSet (F := F) a).isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage (bOpenEquiv (F := F) a).continuous)
  have heq : toB ⁻¹' U =
      ((Subtype.val : bSet F a → (IdxU a → F)) '' ((bOpenEquiv (F := F) a) ⁻¹' U)) ∪
      (if (1 : Bsub F a) ∈ U then (bSet F a)ᶜ else ∅) := by
    ext v
    by_cases hv : v ∈ bSet F a
    · simp only [Set.mem_preimage, toB, hv, ↓reduceDIte, Set.mem_union, Set.mem_image]
      constructor
      · intro h; exact Or.inl ⟨⟨v, hv⟩, h, rfl⟩
      · rintro (⟨⟨w, hw⟩, hwU, rfl⟩ | h2)
        · exact hwU
        · split_ifs at h2 <;> simp_all
    · simp only [Set.mem_preimage, toB, hv, ↓reduceDIte, Set.mem_union, Set.mem_image]
      constructor
      · intro h; exact Or.inr (by simp [h, hv])
      · rintro (⟨⟨w, hw⟩, _, rfl⟩ | h2)
        · exact absurd hw hv
        · split_ifs at h2 with h1U
          · exact h1U
          · simp at h2
  rw [heq]
  refine h1.measurableSet.union ?_
  split_ifs
  · exact (isOpen_bSet (F := F) a).measurableSet.compl
  · exact MeasurableSet.empty

/-- Right Haar density on `IdxU a → F`. -/
noncomputable def wB {a : ℕ} (v : IdxU a → F) : ℝ≥0∞ :=
  (bSet F a).indicator (fun w => ∏ p : IdxU a, (modF0 (w ⟨(p.1.2, p.1.2), le_rfl⟩))⁻¹) v

lemma measurable_wB (a : ℕ) : Measurable (wB (F := F) (a := a)) :=
  (Finset.measurable_prod Finset.univ fun p _ =>
    ((measurable_modF0 (F := F)).comp (continuous_apply (⟨(p.1.2, p.1.2), le_rfl⟩ : IdxU a)).measurable).inv).indicator
    (isOpen_bSet (F := F) a).measurableSet

/-- Right multiplication on `IdxU a → F` by `b₀ ∈ Bsub F a`. -/
def mulRightU {a : ℕ} (b₀ : Bsub F a) (v : IdxU a → F) : IdxU a → F :=
  fun p => (toMatU v * (b₀.1 : Mat F a)) p.1.1 p.1.2

/-- Left multiplication on `IdxU a → F` by `b₀ ∈ Bsub F a`. -/
def mulLeftU {a : ℕ} (b₀ : Bsub F a) (v : IdxU a → F) : IdxU a → F :=
  fun p => ((b₀.1 : Mat F a) * toMatU v) p.1.1 p.1.2

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma toMatU_mulRightU {a : ℕ} (b₀ : Bsub F a) (v : IdxU a → F) :
    toMatU (mulRightU b₀ v) = toMatU v * (b₀.1 : Mat F a) := by
  ext i j
  by_cases h : i ≤ j
  · simp [toMatU, h, mulRightU]
  · simp only [toMatU, h, ↓reduceDIte]
    symm
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases his : i ≤ s
    · have hjs : j < s := lt_of_lt_of_le (lt_of_not_ge h) his
      rw [b₀.2 s j hjs, mul_zero]
    · simp [toMatU, his]

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma toMatU_mulLeftU {a : ℕ} (b₀ : Bsub F a) (v : IdxU a → F) :
    toMatU (mulLeftU b₀ v) = (b₀.1 : Mat F a) * toMatU v := by
  ext i j
  by_cases h : i ≤ j
  · simp [toMatU, h, mulLeftU]
  · simp only [toMatU, h, ↓reduceDIte]
    symm
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hri : r < i
    · rw [b₀.2 i r hri, zero_mul]
    · have hrj : ¬ r ≤ j := not_le_of_gt (lt_of_lt_of_le (lt_of_not_ge h) (le_of_not_gt hri))
      simp [toMatU, hrj]

lemma map_mulRightU_nuU {a : ℕ} (b₀ : Bsub F a) :
    Measure.map (mulRightU b₀) (nuU (F := F) a) =
      (∏ p : IdxU a, (modF (bDiag b₀ p.1.2) : ℝ≥0∞)⁻¹) • nuU (F := F) a := by
  let key : IdxU a → ℕ := fun p => p.1.1.val * (a + 1) + p.1.2.val
  have hkey : Function.Injective key := fun p₁ p₂ h => Subtype.ext (key_pair_injective a h)
  let e : Fin (Fintype.card (IdxU a)) ≃ IdxU a := equivOfNatKey key hkey
  let d : IdxU a → Fˣ := fun p => bDiag b₀ p.1.2
  let c : IdxU a → IdxU a → F := fun p q => if p.1.1 = q.1.1 then (b₀.1 : Mat F a) q.1.2 p.1.2 else 0
  have heq : mulRightU b₀ = fun (v : IdxU a → F) (p : IdxU a) =>
      (d p : F) * v p + ∑ q ∈ Finset.univ.filter (fun q => e.symm q < e.symm p), c p q * v q := by
    funext v p
    rcases p with ⟨⟨i, j⟩, hij⟩
    simp only [mulRightU, Matrix.mul_apply, d, c]
    have h1 := Finset.add_sum_erase Finset.univ (fun s : Fin a => toMatU v i s * (b₀.1 : Mat F a) s j) (Finset.mem_univ j)
    rw [← h1, show toMatU v i j = v ⟨(i, j), hij⟩ by simp [toMatU, hij], mul_comm (v ⟨(i, j), hij⟩)]
    congr 1
    have hfiltL : ∑ s ∈ Finset.univ.erase j, toMatU v i s * (b₀.1 : Mat F a) s j =
        ∑ s ∈ Finset.univ.filter (fun s : Fin a => i ≤ s ∧ s < j), (b₀.1 : Mat F a) s j * toMatU v i s := by
      have hcomm : ∑ s ∈ Finset.univ.erase j, toMatU v i s * (b₀.1 : Mat F a) s j =
          ∑ s ∈ Finset.univ.erase j, (b₀.1 : Mat F a) s j * toMatU v i s :=
        Finset.sum_congr rfl fun s _ => mul_comm _ _
      rw [hcomm]; symm
      refine Finset.sum_subset ?_ ?_
      · intro s hs; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hs).2.2.ne, Finset.mem_univ s⟩
      · intro s hs hnot
        have hne : s ≠ j := (Finset.mem_erase.mp hs).1
        by_cases hsj : s < j
        · have his : ¬ i ≤ s := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h, hsj⟩)
          simp [toMatU, his]
        · rw [b₀.2 s j (lt_of_le_of_ne (le_of_not_gt hsj) hne.symm), zero_mul]
    rw [hfiltL]
    let S' : Finset (IdxU a) := (Finset.univ.filter (fun q : IdxU a => q.1.1 = i ∧ q.1.2 < j))
    have hfiltR : ∑ q ∈ Finset.univ.filter (fun q => e.symm q < e.symm ⟨(i, j), hij⟩),
          (if i = q.1.1 then (b₀.1 : Mat F a) q.1.2 j else 0) * v q =
        ∑ q ∈ S', (if i = q.1.1 then (b₀.1 : Mat F a) q.1.2 j else 0) * v q := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro q hq
        have ⟨hq1, hq2⟩ := (Finset.mem_filter.mp hq).2
        have hklt : key q < key ⟨(i, j), hij⟩ := by simp only [key, hq1]; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, equivOfNatKey_symm_lt key hkey hklt⟩
      · intro q hq hnot
        by_cases hi : i = q.1.1
        · exfalso
          have hlt : e.symm q < e.symm ⟨(i, j), hij⟩ := (Finset.mem_filter.mp hq).2
          have hnotlt : ¬ q.1.2 < j := fun hqj =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm, hqj⟩)
          rcases eq_or_lt_of_le (le_of_not_gt hnotlt) with heq' | hql
          · have hqeq : q = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext hi.symm heq'.symm)
            exact lt_irrefl _ (hqeq ▸ hlt)
          · have hklt : key ⟨(i, j), hij⟩ < key q := by simp only [key, ← hi]; omega
            exact lt_asymm hlt (equivOfNatKey_symm_lt key hkey hklt)
        · simp [hi]
    rw [hfiltR]
    refine Finset.sum_nbij' (fun s => if h : i ≤ s then (⟨(i, s), h⟩ : IdxU a) else ⟨(i, j), hij⟩)
      (fun q => q.1.2) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have ⟨his, hsj⟩ := (Finset.mem_filter.mp hs).2
      simp only [his, ↓reduceDIte, S', Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsj
    · intro q hq
      have ⟨hq1, hq2⟩ := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1 ▸ q.2, hq2⟩
    · intro s hs
      have ⟨his, _⟩ := (Finset.mem_filter.mp hs).2
      simp [his]
    · intro q hq
      have ⟨hq1, _⟩ := (Finset.mem_filter.mp hq).2
      have his : i ≤ q.1.2 := hq1 ▸ q.2
      simp only [his, ↓reduceDIte]
      exact Subtype.ext (Prod.ext hq1.symm rfl)
    · intro s hs
      have ⟨his, _⟩ := (Finset.mem_filter.mp hs).2
      simp [toMatU, his]
  rw [heq]; exact map_lowerTri_equiv e d c

lemma map_mulLeftU_nuU {a : ℕ} (b₀ : Bsub F a) :
    Measure.map (mulLeftU b₀) (nuU (F := F) a) =
      (∏ p : IdxU a, (modF (bDiag b₀ p.1.1) : ℝ≥0∞)⁻¹) • nuU (F := F) a := by
  let key : IdxU a → ℕ := fun p => p.1.1.val * (a + 1) + p.1.2.val
  have hkey : Function.Injective key := fun p₁ p₂ h => Subtype.ext (key_pair_injective a h)
  let e : Fin (Fintype.card (IdxU a)) ≃ IdxU a := equivOfNatKey key hkey
  let d : IdxU a → Fˣ := fun p => bDiag b₀ p.1.1
  let c : IdxU a → IdxU a → F := fun p q => if p.1.2 = q.1.2 then (b₀.1 : Mat F a) p.1.1 q.1.1 else 0
  have heq : mulLeftU b₀ = fun (v : IdxU a → F) (p : IdxU a) =>
      (d p : F) * v p + ∑ q ∈ Finset.univ.filter (fun q => e.symm p < e.symm q), c p q * v q := by
    funext v p
    rcases p with ⟨⟨i, j⟩, hij⟩
    simp only [mulLeftU, Matrix.mul_apply, d, c]
    have h1 := Finset.add_sum_erase Finset.univ (fun r : Fin a => (b₀.1 : Mat F a) i r * toMatU v r j) (Finset.mem_univ i)
    rw [← h1, show toMatU v i j = v ⟨(i, j), hij⟩ by simp [toMatU, hij]]
    congr 1
    have hfiltL : ∑ r ∈ Finset.univ.erase i, (b₀.1 : Mat F a) i r * toMatU v r j =
        ∑ r ∈ Finset.univ.filter (fun r : Fin a => i < r ∧ r ≤ j), (b₀.1 : Mat F a) i r * toMatU v r j := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro r hr; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hr).2.1.ne', Finset.mem_univ r⟩
      · intro r hr hnot
        have hne : r ≠ i := (Finset.mem_erase.mp hr).1
        by_cases hir : i < r
        · have hrj : ¬ r ≤ j := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hir, h⟩)
          simp [toMatU, hrj]
        · rw [b₀.2 i r (lt_of_le_of_ne (le_of_not_gt hir) hne), zero_mul]
    rw [hfiltL]
    let S' : Finset (IdxU a) := Finset.univ.filter (fun q : IdxU a => q.1.2 = j ∧ i < q.1.1)
    have hfiltR : ∑ q ∈ Finset.univ.filter (fun q => e.symm ⟨(i, j), hij⟩ < e.symm q),
          (if j = q.1.2 then (b₀.1 : Mat F a) i q.1.1 else 0) * v q =
        ∑ q ∈ S', (if j = q.1.2 then (b₀.1 : Mat F a) i q.1.1 else 0) * v q := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro q hq
        have ⟨hq2, hq1⟩ := (Finset.mem_filter.mp hq).2
        have hklt : key ⟨(i, j), hij⟩ < key q := by
          simp only [key, hq2]
          have : i.val * (a + 1) < q.1.1.val * (a + 1) := Nat.mul_lt_mul_of_pos_right hq1 (Nat.succ_pos a)
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, equivOfNatKey_symm_lt key hkey hklt⟩
      · intro q hq hnot
        by_cases hj : j = q.1.2
        · exfalso
          have hlt : e.symm ⟨(i, j), hij⟩ < e.symm q := (Finset.mem_filter.mp hq).2
          have hnotlt : ¬ i < q.1.1 := fun hiq =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm, hiq⟩)
          rcases eq_or_lt_of_le (le_of_not_gt hnotlt) with heq' | hql
          · have hqeq : q = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext heq' hj.symm)
            exact lt_irrefl _ (hqeq ▸ hlt)
          · have hklt : key q < key ⟨(i, j), hij⟩ := by
              simp only [key, ← hj]
              have : q.1.1.val * (a + 1) < i.val * (a + 1) := Nat.mul_lt_mul_of_pos_right hql (Nat.succ_pos a)
              omega
            exact lt_asymm hlt (equivOfNatKey_symm_lt key hkey hklt)
        · simp [hj]
    rw [hfiltR]
    refine Finset.sum_nbij' (fun r => if h : r ≤ j then (⟨(r, j), h⟩ : IdxU a) else ⟨(i, j), hij⟩)
      (fun q => q.1.1) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      have ⟨hir, hrj⟩ := (Finset.mem_filter.mp hr).2
      simp only [hrj, ↓reduceDIte, S', Finset.mem_filter, Finset.mem_univ, true_and]
      exact hir
    · intro q hq
      have ⟨hq2, hq1⟩ := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1, hq2 ▸ q.2⟩
    · intro r hr
      have ⟨_, hrj⟩ := (Finset.mem_filter.mp hr).2
      simp [hrj]
    · intro q hq
      have ⟨hq2, _⟩ := (Finset.mem_filter.mp hq).2
      have hrj : q.1.1 ≤ j := hq2 ▸ q.2
      simp only [hrj, ↓reduceDIte]
      exact Subtype.ext (Prod.ext rfl hq2.symm)
    · intro r hr
      have ⟨_, hrj⟩ := (Finset.mem_filter.mp hr).2
      simp [toMatU, hrj]
  rw [heq]; exact map_upperTri_equiv e d c

/-- Compact open subgroup `H = K ∩ B` inside `Bsub F a`. -/
def Hsub (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] (a : ℕ) : Subgroup (Bsub F a) :=
  (Ksub F a).comap (Bsub F a).subtype

omit [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma isOpen_Hsub (a : ℕ) : IsOpen (Hsub F a : Set (Bsub F a)) :=
  (isOpen_Ksub (F := F) a).preimage continuous_subtype_val

/-- Unnormalized right Haar measure on `Bsub F a`. -/
noncomputable def muBRaw (a : ℕ) : Measure (Bsub F a) :=
  Measure.map (toB (F := F) (a := a)) ((nuU (F := F) a).withDensity (wB (F := F) (a := a)))

private lemma ennreal_prod_inv_coe' {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0) :
    (∏ i ∈ s, (f i : ℝ≥0∞))⁻¹ = ∏ i ∈ s, (f i : ℝ≥0∞)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.mul_inv (Or.inr (ENNReal.prod_ne_top fun _ _ => ENNReal.coe_ne_top))
        (Or.inl ENNReal.coe_ne_top), ih]

lemma muBRaw_map_mulRight {a : ℕ} (b₀ : Bsub F a) :
    Measure.map (fun b : Bsub F a => b * b₀) (muBRaw (F := F) a) = muBRaw (F := F) a := by
  have hmR : Measurable (fun b : Bsub F a => b * b₀) := (continuous_id.mul continuous_const).measurable
  have hmU : Measurable (mulRightU b₀) := by
    refine Measurable.of_eval fun p => ?_
    exact Finset.measurable_sum Finset.univ fun s _ =>
      (((continuous_apply s).comp ((continuous_apply p.1.1).comp (continuous_toMatU (F := F) a))).mul
        continuous_const).measurable
  let lamR : ℝ≥0∞ := ∏ p : IdxU a, (modF (bDiag b₀ p.1.2) : ℝ≥0∞)
  have hlamR_ne0 : lamR ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by exact_mod_cast modF_ne_zero _
  have hlamR_top : lamR ≠ ⊤ := ENNReal.prod_ne_top fun p _ => ENNReal.coe_ne_top
  ext s hs
  rw [Measure.map_apply hmR hs, muBRaw, Measure.map_apply (measurable_toB (F := F) a) (hmR hs),
    Measure.map_apply (measurable_toB (F := F) a) hs,
    withDensity_apply _ ((measurable_toB (F := F) a) (hmR hs)),
    withDensity_apply _ ((measurable_toB (F := F) a) hs),
    ← lintegral_indicator ((measurable_toB (F := F) a) (hmR hs)),
    ← lintegral_indicator ((measurable_toB (F := F) a) hs)]
  have hfn : ∀ v : IdxU a → F,
      (toB ⁻¹' ((fun b => b * b₀) ⁻¹' s)).indicator (wB (F := F) (a := a)) v =
      lamR * (toB ⁻¹' s).indicator (wB (F := F) (a := a)) (mulRightU b₀ v) := by
    intro v
    have hdiag : ∀ i : Fin a, mulRightU b₀ v ⟨(i, i), le_rfl⟩ = v ⟨(i, i), le_rfl⟩ * (bDiag b₀ i : F) := by
      intro i
      simp only [mulRightU, Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · simp [toMatU, bDiag]
      · intro s _ hsi
        rcases lt_or_gt_of_ne hsi with hlt | hgt
        · simp [toMatU, not_le_of_gt hlt]
        · rw [b₀.2 s i hgt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    by_cases hv : v ∈ bSet F a
    · have hv' : mulRightU b₀ v ∈ bSet F a := fun i => by
        rw [hdiag i]; exact mul_ne_zero (hv i) (bDiag b₀ i).ne_zero
      have htoB : toB v * b₀ = toB (mulRightU b₀ v) := by
        apply Subtype.ext; apply Units.ext
        unfold toB; split_ifs
        change toMatU v * (b₀.1 : Mat F a) = toMatU (mulRightU b₀ v)
        exact (toMatU_mulRightU b₀ v).symm
      have hw : lamR * wB (mulRightU b₀ v) = wB v := by
        simp only [wB, Set.indicator_of_mem hv, Set.indicator_of_mem hv', lamR]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [hdiag p.1.2]
        have hmod : modF0 (v ⟨(p.1.2, p.1.2), le_rfl⟩ * (bDiag b₀ p.1.2 : F)) =
            (modF (bDiag b₀ p.1.2) : ℝ≥0∞) * modF0 (v ⟨(p.1.2, p.1.2), le_rfl⟩) := by
          have h1 : v ⟨(p.1.2, p.1.2), le_rfl⟩ * (bDiag b₀ p.1.2 : F) =
              ((bDiag b₀ p.1.2 * Units.mk0 (v ⟨(p.1.2, p.1.2), le_rfl⟩) (hv p.1.2) : Fˣ) : F) := by
            change v ⟨(p.1.2, p.1.2), le_rfl⟩ * (bDiag b₀ p.1.2 : F) =
              (bDiag b₀ p.1.2 : F) * v ⟨(p.1.2, p.1.2), le_rfl⟩
            exact mul_comm _ _
          rw [h1, modF0_unit, modF_mul, ENNReal.coe_mul, modF0_of_ne_zero (hv p.1.2)]
        rw [hmod, ENNReal.mul_inv (Or.inl (by exact_mod_cast modF_ne_zero _)) (Or.inl ENNReal.coe_ne_top),
          ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast modF_ne_zero _) ENNReal.coe_ne_top, one_mul]
      by_cases hs' : toB v * b₀ ∈ s
      · have hs'' : toB (mulRightU b₀ v) ∈ s := htoB ▸ hs'
        rw [Set.indicator_of_mem (show v ∈ toB ⁻¹' ((fun b => b * b₀) ⁻¹' s) from hs'),
          Set.indicator_of_mem (show mulRightU b₀ v ∈ toB ⁻¹' s from hs''), hw]
      · have hs'' : toB (mulRightU b₀ v) ∉ s := fun h => hs' (htoB.symm ▸ h)
        rw [Set.indicator_of_notMem (show v ∉ toB ⁻¹' ((fun b => b * b₀) ⁻¹' s) from hs'),
          Set.indicator_of_notMem (show mulRightU b₀ v ∉ toB ⁻¹' s from hs''), mul_zero]
    · have hv' : mulRightU b₀ v ∉ bSet F a := by
        intro h; apply hv; intro i
        have hi := h i; rw [hdiag i] at hi
        exact left_ne_zero_of_mul hi
      simp [Set.indicator, wB, hv, hv']
  have hfn' : Set.indicator (toB ⁻¹' ((fun b => b * b₀) ⁻¹' s)) (wB (F := F) (a := a)) =
      fun v => lamR * Set.indicator (toB ⁻¹' s) (wB (F := F) (a := a)) (mulRightU b₀ v) := funext hfn
  rw [hfn']
  have hmeas_comp : Measurable (fun v : IdxU a → F =>
      Set.indicator (toB ⁻¹' s) (wB (F := F) (a := a)) (mulRightU b₀ v)) :=
    ((measurable_wB (F := F) a).indicator ((measurable_toB (F := F) a) hs)).comp hmU
  rw [lintegral_const_mul _ hmeas_comp]
  have hch := lintegral_map ((measurable_wB (F := F) a).indicator ((measurable_toB (F := F) a) hs)) hmU
    (μ := nuU (F := F) a)
  rw [← hch, map_mulRightU_nuU b₀, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
  have hinv : lamR * (∏ p : IdxU a, (modF (bDiag b₀ p.1.2) : ℝ≥0∞)⁻¹) = 1 := by
    simp only [lamR, ← ennreal_prod_inv_coe']
    exact ENNReal.mul_inv_cancel hlamR_ne0 hlamR_top
  rw [hinv, one_mul]

lemma muBRaw_map_mulLeft {a : ℕ} (b₀ : Bsub F a) :
    Measure.map (fun b : Bsub F a => b₀ * b) (muBRaw (F := F) a) =
      (deltaB b₀ : ℝ≥0∞)⁻¹ • muBRaw (F := F) a := by
  have hmL : Measurable (fun b : Bsub F a => b₀ * b) := (continuous_const.mul continuous_id).measurable
  have hmU : Measurable (mulLeftU b₀) := by
    refine Measurable.of_eval fun p => ?_
    exact Finset.measurable_sum Finset.univ fun r _ =>
      (continuous_const.mul
        ((continuous_apply p.1.2).comp ((continuous_apply r).comp (continuous_toMatU (F := F) a)))).measurable
  let lamR : ℝ≥0∞ := ∏ p : IdxU a, (modF (bDiag b₀ p.1.2) : ℝ≥0∞)
  ext s hs
  rw [Measure.map_apply hmL hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    muBRaw, Measure.map_apply (measurable_toB (F := F) a) (hmL hs),
    Measure.map_apply (measurable_toB (F := F) a) hs,
    withDensity_apply _ ((measurable_toB (F := F) a) (hmL hs)),
    withDensity_apply _ ((measurable_toB (F := F) a) hs),
    ← lintegral_indicator ((measurable_toB (F := F) a) (hmL hs)),
    ← lintegral_indicator ((measurable_toB (F := F) a) hs)]
  have hfn : ∀ v : IdxU a → F,
      (toB ⁻¹' ((fun b => b₀ * b) ⁻¹' s)).indicator (wB (F := F) (a := a)) v =
      lamR * (toB ⁻¹' s).indicator (wB (F := F) (a := a)) (mulLeftU b₀ v) := by
    intro v
    have hdiag : ∀ i : Fin a, mulLeftU b₀ v ⟨(i, i), le_rfl⟩ = (bDiag b₀ i : F) * v ⟨(i, i), le_rfl⟩ := by
      intro i
      simp only [mulLeftU, Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · simp [toMatU, bDiag]
      · intro r _ hri
        rcases lt_or_gt_of_ne hri with hlt | hgt
        · rw [b₀.2 i r hlt, zero_mul]
        · simp [toMatU, not_le_of_gt hgt]
      · intro h; exact absurd (Finset.mem_univ i) h
    by_cases hv : v ∈ bSet F a
    · have hv' : mulLeftU b₀ v ∈ bSet F a := fun i => by
        rw [hdiag i]; exact mul_ne_zero (bDiag b₀ i).ne_zero (hv i)
      have htoB : b₀ * toB v = toB (mulLeftU b₀ v) := by
        apply Subtype.ext; apply Units.ext
        unfold toB; split_ifs
        change (b₀.1 : Mat F a) * toMatU v = toMatU (mulLeftU b₀ v)
        exact (toMatU_mulLeftU b₀ v).symm
      have hw : lamR * wB (mulLeftU b₀ v) = wB v := by
        simp only [wB, Set.indicator_of_mem hv, Set.indicator_of_mem hv', lamR]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [hdiag p.1.2]
        have hmod : modF0 ((bDiag b₀ p.1.2 : F) * v ⟨(p.1.2, p.1.2), le_rfl⟩) =
            (modF (bDiag b₀ p.1.2) : ℝ≥0∞) * modF0 (v ⟨(p.1.2, p.1.2), le_rfl⟩) := by
          have h1 : (bDiag b₀ p.1.2 : F) * v ⟨(p.1.2, p.1.2), le_rfl⟩ =
              ((bDiag b₀ p.1.2 * Units.mk0 (v ⟨(p.1.2, p.1.2), le_rfl⟩) (hv p.1.2) : Fˣ) : F) := rfl
          rw [h1, modF0_unit, modF_mul, ENNReal.coe_mul, modF0_of_ne_zero (hv p.1.2)]
        rw [hmod, ENNReal.mul_inv (Or.inl (by exact_mod_cast modF_ne_zero _)) (Or.inl ENNReal.coe_ne_top),
          ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast modF_ne_zero _) ENNReal.coe_ne_top, one_mul]
      by_cases hs' : b₀ * toB v ∈ s
      · have hs'' : toB (mulLeftU b₀ v) ∈ s := htoB ▸ hs'
        rw [Set.indicator_of_mem (show v ∈ toB ⁻¹' ((fun b => b₀ * b) ⁻¹' s) from hs'),
          Set.indicator_of_mem (show mulLeftU b₀ v ∈ toB ⁻¹' s from hs''), hw]
      · have hs'' : toB (mulLeftU b₀ v) ∉ s := fun h => hs' (htoB.symm ▸ h)
        rw [Set.indicator_of_notMem (show v ∉ toB ⁻¹' ((fun b => b₀ * b) ⁻¹' s) from hs'),
          Set.indicator_of_notMem (show mulLeftU b₀ v ∉ toB ⁻¹' s from hs''), mul_zero]
    · have hv' : mulLeftU b₀ v ∉ bSet F a := by
        intro h; apply hv; intro i
        have hi := h i; rw [hdiag i] at hi
        exact right_ne_zero_of_mul hi
      simp [Set.indicator, wB, hv, hv']
  have hfn' : Set.indicator (toB ⁻¹' ((fun b => b₀ * b) ⁻¹' s)) (wB (F := F) (a := a)) =
      fun v => lamR * Set.indicator (toB ⁻¹' s) (wB (F := F) (a := a)) (mulLeftU b₀ v) := funext hfn
  rw [hfn']
  have hmeas_comp : Measurable (fun v : IdxU a → F =>
      Set.indicator (toB ⁻¹' s) (wB (F := F) (a := a)) (mulLeftU b₀ v)) :=
    ((measurable_wB (F := F) a).indicator ((measurable_toB (F := F) a) hs)).comp hmU
  rw [lintegral_const_mul _ hmeas_comp]
  have hch := lintegral_map ((measurable_wB (F := F) a).indicator ((measurable_toB (F := F) a) hs)) hmU
    (μ := nuU (F := F) a)
  rw [← hch, map_mulLeftU_nuU b₀, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, mul_comm lamR]
  rw [deltaB_eq_ratio b₀]

lemma muBRaw_Hsub_pos (a : ℕ) : 0 < muBRaw (F := F) a (Hsub F a : Set (Bsub F a)) := by
  rw [muBRaw, Measure.map_apply (measurable_toB (F := F) a) (isOpen_Hsub (F := F) a).measurableSet,
    withDensity_apply _ ((measurable_toB (F := F) a) (isOpen_Hsub (F := F) a).measurableSet)]
  let V : Set (IdxU a → F) := (Subtype.val : bSet F a → (IdxU a → F)) ''
    ((bOpenEquiv (F := F) a) ⁻¹' (Hsub F a : Set (Bsub F a)))
  have hV_open : IsOpen V :=
    (isOpen_bSet (F := F) a).isOpenEmbedding_subtypeVal.isOpenMap _
      ((isOpen_Hsub (F := F) a).preimage (bOpenEquiv (F := F) a).continuous)
  have hV_sub : V ⊆ toB ⁻¹' (Hsub F a : Set (Bsub F a)) := by
    rintro v ⟨⟨w, hw⟩, hwH, rfl⟩
    simpa [toB, hw] using hwH
  have h1V : (fun p : IdxU a => if p.1.1 = p.1.2 then (1 : F) else 0) ∈ V := by
    have h1b : (fun p : IdxU a => if p.1.1 = p.1.2 then (1 : F) else 0) ∈ bSet F a := fun i => by simp
    refine ⟨⟨_, h1b⟩, ?_, rfl⟩
    have heq : bOpenEquiv (F := F) a ⟨_, h1b⟩ = 1 := by
      apply Subtype.ext; apply Units.ext; ext i j
      change toMatU (fun p : IdxU a => if p.1.1 = p.1.2 then (1 : F) else 0) i j = (1 : Mat F a) i j
      by_cases h : i = j
      · subst h; simp [toMatU]
      · by_cases hle : i ≤ j <;> simp [toMatU, h, hle]
    simp [Set.mem_preimage, heq, (Hsub F a).one_mem]
  have hpos_w : ∀ v ∈ V, 0 < wB v := by
    rintro v ⟨⟨w, hw⟩, _, rfl⟩
    rw [wB, Set.indicator_of_mem hw]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p _ => by
      rw [modF0_of_ne_zero (hw p.1.2)]
      exact (ENNReal.inv_pos.mpr ENNReal.coe_ne_top).ne')
  refine lt_of_lt_of_le ?_ (lintegral_mono_set hV_sub)
  rw [setLIntegral_pos_iff (measurable_wB (F := F) a)]
  have hsupp : V ⊆ Function.support (wB (F := F) (a := a)) := fun v hv => (hpos_w v hv).ne'
  rw [Set.inter_eq_right.mpr hsupp]
  exact hV_open.measure_pos _ ⟨_, h1V⟩

lemma muBRaw_Hsub_lt_top (a : ℕ) : muBRaw (F := F) a (Hsub F a : Set (Bsub F a)) < ⊤ := by
  rw [muBRaw, Measure.map_apply (measurable_toB (F := F) a) (isOpen_Hsub (F := F) a).measurableSet,
    withDensity_apply _ ((measurable_toB (F := F) a) (isOpen_Hsub (F := F) a).measurableSet)]
  let O_U : Set (IdxU a → F) := Set.univ.pi (fun _ : IdxU a => Metric.closedBall (0 : F) 1)
  have hO_compact : IsCompact O_U := isCompact_univ_pi fun _ => isCompact_closedBall (0 : F) 1
  have hle : ∀ v ∈ toB ⁻¹' (Hsub F a : Set (Bsub F a)), wB v ≤ O_U.indicator 1 v := by
    intro v hv
    by_cases hvb : v ∈ bSet F a
    · have hh : bOpenEquiv (F := F) a ⟨v, hvb⟩ ∈ Hsub F a := by
        simpa [Set.mem_preimage, toB, hvb] using hv
      have hmat : ((bOpenEquiv (F := F) a ⟨v, hvb⟩).1 : Mat F a) = toMatU v := rfl
      have hvO : v ∈ O_U := by
        intro p _
        simp only [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖((bOpenEquiv (F := F) a ⟨v, hvb⟩).1 : Mat F a) p.1.1 p.1.2‖ ≤ 1 := hh.1 p.1.1 p.1.2
        rw [hmat] at h1
        simpa [toMatU, p.2] using h1
      have hw1 : wB v = 1 := by
        rw [wB, Set.indicator_of_mem hvb]
        refine Finset.prod_eq_one fun p _ => ?_
        have hnorm : ‖v ⟨(p.1.2, p.1.2), le_rfl⟩‖ = 1 := by
          have h1 := bDiag_norm_eq_one_of_mem_Ksub (bOpenEquiv (F := F) a ⟨v, hvb⟩) hh p.1.2
          change ‖((bOpenEquiv (F := F) a ⟨v, hvb⟩).1 : Mat F a) p.1.2 p.1.2‖ = 1 at h1
          rw [hmat] at h1
          simpa [toMatU] using h1
        have hmod : modF0 (v ⟨(p.1.2, p.1.2), le_rfl⟩) = 1 := by
          rw [modF0_of_ne_zero (hvb p.1.2)]
          have h2 := modF_eq_one_of_norm_eq_one (Units.mk0 (v ⟨(p.1.2, p.1.2), le_rfl⟩) (hvb p.1.2)) hnorm
          rw [h2, ENNReal.coe_one]
        simp [hmod]
      simp [hw1, Set.indicator_of_mem hvO]
    · simp [wB, hvb]
  calc ∫⁻ v in toB ⁻¹' (Hsub F a : Set (Bsub F a)), wB v ∂nuU (F := F) a
      ≤ ∫⁻ v in toB ⁻¹' (Hsub F a : Set (Bsub F a)), O_U.indicator 1 v ∂nuU (F := F) a :=
        setLIntegral_mono' ((measurable_toB (F := F) a) (isOpen_Hsub (F := F) a).measurableSet) hle
    _ ≤ ∫⁻ v, O_U.indicator 1 v ∂nuU (F := F) a := setLIntegral_le_lintegral _ _
    _ = nuU (F := F) a O_U := by rw [lintegral_indicator_one hO_compact.measurableSet]
    _ < ⊤ := hO_compact.measure_lt_top

/-- Normalized right Haar measure on `Bsub F a` with `muB Hsub = 1`. -/
noncomputable def muB (a : ℕ) : Measure (Bsub F a) :=
  (muBRaw (F := F) a (Hsub F a : Set (Bsub F a)))⁻¹ • muBRaw (F := F) a

lemma muB_Hsub (a : ℕ) : muB (F := F) a (Hsub F a : Set (Bsub F a)) = 1 := by
  simp only [muB, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (muBRaw_Hsub_pos (F := F) a).ne' (muBRaw_Hsub_lt_top (F := F) a).ne

lemma muB_map_mulRight {a : ℕ} (b₀ : Bsub F a) :
    Measure.map (fun b : Bsub F a => b * b₀) (muB (F := F) a) = muB (F := F) a := by
  have hm : Measurable (fun b : Bsub F a => b * b₀) := (continuous_id.mul continuous_const).measurable
  simp only [muB]
  rw [Measure.map_smul, muBRaw_map_mulRight b₀]
  exact hm.aemeasurable

lemma muB_map_mulLeft {a : ℕ} (b₀ : Bsub F a) :
    Measure.map (fun b : Bsub F a => b₀ * b) (muB (F := F) a) =
      (deltaB b₀ : ℝ≥0∞)⁻¹ • muB (F := F) a := by
  have hm : Measurable (fun b : Bsub F a => b₀ * b) := (continuous_const.mul continuous_id).measurable
  simp only [muB]
  rw [Measure.map_smul, muBRaw_map_mulLeft b₀, smul_smul, mul_comm, ← smul_smul]
  exact hm.aemeasurable

/-- Right coset setoid of `Hsub F a` in `Bsub F a`: `b₁ ~ b₂ ↔ b₁ * b₂⁻¹ ∈ Hsub F a`. -/
def hRightRel (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] (a : ℕ) :
    Setoid (Bsub F a) where
  r := fun b₁ b₂ => b₁ * b₂⁻¹ ∈ Hsub F a
  iseqv :=
    { refl := fun b => by simp [(Hsub F a).one_mem]
      symm := fun {b₁ b₂} h => by simpa [mul_inv_rev] using (Hsub F a).inv_mem h
      trans := fun {b₁ b₂ b₃} h₁ h₂ => by
        have := (Hsub F a).mul_mem h₁ h₂
        simpa [mul_assoc] using this }

omit [ProperSpace F] [MeasurableSpace F] [BorelSpace F] in
lemma countable_hRightQuot (a : ℕ) : Countable (Quotient (hRightRel F a)) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Bsub F a)
  have : Countable D := hD_count.to_subtype
  have hsurj : Function.Surjective (fun d : D => Quotient.mk (hRightRel F a) d.1) := by
    intro q
    induction q using Quotient.ind with
    | _ b =>
      let U : Set (Bsub F a) := (fun x : Bsub F a => x * b⁻¹) ⁻¹' (Hsub F a : Set (Bsub F a))
      have hU_open : IsOpen U := (isOpen_Hsub (F := F) a).preimage (continuous_id.mul continuous_const)
      have hU_ne : U.Nonempty := ⟨b, by simp [U, (Hsub F a).one_mem]⟩
      obtain ⟨d, hdU, hdD⟩ := hD_dense.inter_open_nonempty U hU_open hU_ne
      exact ⟨⟨d, hdD⟩, Quotient.sound hdU⟩
  exact hsurj.countable

lemma sigmaFinite_muB (a : ℕ) : SigmaFinite (muB (F := F) a) := by
  let Q := Quotient (hRightRel F a)
  have : Countable Q := countable_hRightQuot (F := F) a
  have : Nonempty Q := ⟨Quotient.mk (hRightRel F a) 1⟩
  let rep : Q → Bsub F a := fun q => Quotient.out q
  obtain ⟨e, he⟩ := exists_surjective_nat Q
  let S : ℕ → Set (Bsub F a) := fun n =>
    (fun b : Bsub F a => b * (rep (e n))⁻¹) ⁻¹' (Hsub F a : Set (Bsub F a))
  have hS_fin : ∀ n, muB (F := F) a (S n) < ⊤ := fun n => by
    have hm : Measurable (fun b : Bsub F a => b * (rep (e n))⁻¹) :=
      (continuous_id.mul continuous_const).measurable
    have h1 : muB (F := F) a (S n) =
        (Measure.map (fun b : Bsub F a => b * (rep (e n))⁻¹) (muB (F := F) a)) (Hsub F a : Set (Bsub F a)) :=
      (Measure.map_apply hm (isOpen_Hsub (F := F) a).measurableSet).symm
    rw [h1, muB_map_mulRight, muB_Hsub]
    exact ENNReal.one_lt_top
  have hS_univ : ⋃ n : ℕ, S n = Set.univ := by
    ext b; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := he (Quotient.mk (hRightRel F a) b)
    refine ⟨n, ?_⟩
    have hq : Quotient.mk (hRightRel F a) b = Quotient.mk (hRightRel F a) (rep (e n)) := by
      rw [← hn, Quotient.out_eq]
    exact Quotient.exact hq
  exact ⟨⟨{ set := S, set_mem := fun _ => trivial, finite := hS_fin, spanning := hS_univ }⟩⟩

/-- Iwasawa product integration: `(k, b) ↦ k * b` pushes `etaK × muB` forward to `muG`. -/
lemma iwasawa_product (a : ℕ) :
    Measure.map (fun p : Ksub F a × Bsub F a => p.1.1 * p.2.1)
      ((etaK (F := F) a).prod (muB (F := F) a)) = muG (F := F) a := by
  have := isProbabilityMeasure_etaK (F := F) a
  have := sigmaFinite_muB (F := F) a
  let Q := Quotient (hRightRel F a)
  have : Countable Q := countable_hRightQuot (F := F) a
  let rep : Q → Bsub F a := fun q => Quotient.out q
  let Bq : Q → Set (Bsub F a) := fun q =>
    (fun b : Bsub F a => b * (rep q)⁻¹) ⁻¹' (Hsub F a : Set (Bsub F a))
  let Gq : Q → Set (Mat F a)ˣ := fun q =>
    (fun g : (Mat F a)ˣ => g * (rep q).1⁻¹) ⁻¹' (Ksub F a : Set (Mat F a)ˣ)
  have hBq_meas : ∀ q, MeasurableSet (Bq q) := fun q =>
    ((isOpen_Hsub (F := F) a).preimage (continuous_id.mul continuous_const)).measurableSet
  have hGq_meas : ∀ q, MeasurableSet (Gq q) := fun q =>
    ((isOpen_Ksub (F := F) a).preimage (continuous_id.mul continuous_const)).measurableSet
  have hBq_disj : Pairwise (Disjoint on Bq) := by
    intro q₁ q₂ hne
    change Disjoint (Bq q₁) (Bq q₂)
    rw [Set.disjoint_left]
    intro b hb₁ hb₂
    have h1 : Quotient.mk (hRightRel F a) b = q₁ := by
      have : Quotient.mk (hRightRel F a) b = Quotient.mk (hRightRel F a) (rep q₁) := Quotient.sound hb₁
      rwa [Quotient.out_eq] at this
    have h2 : Quotient.mk (hRightRel F a) b = q₂ := by
      have : Quotient.mk (hRightRel F a) b = Quotient.mk (hRightRel F a) (rep q₂) := Quotient.sound hb₂
      rwa [Quotient.out_eq] at this
    exact hne (h1.symm.trans h2)
  have hBq_union : ⋃ q : Q, Bq q = Set.univ := by
    ext b; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨Quotient.mk (hRightRel F a) b, ?_⟩
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (hRightRel F a) b)).symm
  have hGq_disj : Pairwise (Disjoint on Gq) := by
    intro q₁ q₂ hne
    change Disjoint (Gq q₁) (Gq q₂)
    rw [Set.disjoint_left]
    intro g hg₁ hg₂
    have h1 : g * (rep q₁).1⁻¹ ∈ Ksub F a := hg₁
    have h2 : g * (rep q₂).1⁻¹ ∈ Ksub F a := hg₂
    have hK : (rep q₁).1 * (rep q₂).1⁻¹ ∈ Ksub F a := by
      have heq : (rep q₁).1 * (rep q₂).1⁻¹ = (g * (rep q₁).1⁻¹)⁻¹ * (g * (rep q₂).1⁻¹) := by
        simp [mul_inv_rev, mul_assoc]
      rw [heq]; exact (Ksub F a).mul_mem ((Ksub F a).inv_mem h1) h2
    have hrel : rep q₁ * (rep q₂)⁻¹ ∈ Hsub F a := hK
    have hq : Quotient.mk (hRightRel F a) (rep q₁) = Quotient.mk (hRightRel F a) (rep q₂) :=
      Quotient.sound hrel
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    exact hne hq
  have hGq_union : ⋃ q : Q, Gq q = Set.univ := by
    ext g; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hk, b, hb, rfl⟩ := iwasawa_exists g
    let bsub : Bsub F a := ⟨b, hb⟩
    let q : Q := Quotient.mk (hRightRel F a) bsub
    refine ⟨q, ?_⟩
    have hrel : bsub * (rep q)⁻¹ ∈ Hsub F a :=
      Quotient.exact (Quotient.out_eq q).symm
    have hK : b * (rep q).1⁻¹ ∈ Ksub F a := hrel
    change k * b * (rep q).1⁻¹ ∈ Ksub F a
    rw [mul_assoc]
    exact (Ksub F a).mul_mem hk hK
  have hmul_meas : Measurable (fun p : Ksub F a × Bsub F a => p.1.1 * p.2.1) :=
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  ext s hs
  rw [Measure.map_apply hmul_meas hs]
  have hprod_eq : ((etaK (F := F) a).prod (muB (F := F) a))
      ((fun p : Ksub F a × Bsub F a => p.1.1 * p.2.1) ⁻¹' s) =
      ∫⁻ b, etaK (F := F) a {k : Ksub F a | k.1 * b.1 ∈ s} ∂muB (F := F) a := by
    rw [Measure.prod_apply_symm (hmul_meas hs)]
    rfl
  rw [hprod_eq]
  have hslice_const : ∀ (q : Q) (b : Bsub F a), b ∈ Bq q →
      etaK (F := F) a {k : Ksub F a | k.1 * b.1 ∈ s} =
      etaK (F := F) a {k : Ksub F a | k.1 * (rep q).1 ∈ s} := by
    intro q b hb
    let h0 : Ksub F a := ⟨(b * (rep q)⁻¹).1, hb⟩
    have hpre : {k : Ksub F a | k.1 * b.1 ∈ s} =
        (fun k : Ksub F a => k * h0) ⁻¹' {k : Ksub F a | k.1 * (rep q).1 ∈ s} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, h0, Subgroup.coe_mul, Subgroup.coe_inv,
        mul_assoc, inv_mul_cancel, mul_one]
    rw [hpre]
    have hms : MeasurableSet {k : Ksub F a | k.1 * (rep q).1 ∈ s} :=
      ((continuous_subtype_val.mul continuous_const).measurable) hs
    have hmk : Measurable (fun k : Ksub F a => k * h0) := (continuous_id.mul continuous_const).measurable
    rw [← Measure.map_apply hmk hms, etaK_map_mulRight h0]
  have hLHS : ∫⁻ b, etaK (F := F) a {k : Ksub F a | k.1 * b.1 ∈ s} ∂muB (F := F) a =
      ∑' q : Q, etaK (F := F) a {k : Ksub F a | k.1 * (rep q).1 ∈ s} := by
    have huniv : ∫⁻ b, etaK (F := F) a {k : Ksub F a | k.1 * b.1 ∈ s} ∂muB (F := F) a =
        ∫⁻ b in ⋃ q : Q, Bq q, etaK (F := F) a {k : Ksub F a | k.1 * b.1 ∈ s} ∂muB (F := F) a := by
      rw [hBq_union, Measure.restrict_univ]
    rw [huniv, lintegral_iUnion hBq_meas hBq_disj]
    refine tsum_congr fun q => ?_
    rw [setLIntegral_congr_fun (hBq_meas q) (fun b hb => hslice_const q b hb),
      setLIntegral_const]
    have hmBq : muB (F := F) a (Bq q) = 1 := by
      have hm : Measurable (fun b : Bsub F a => b * (rep q)⁻¹) := (continuous_id.mul continuous_const).measurable
      rw [show Bq q = (fun b : Bsub F a => b * (rep q)⁻¹) ⁻¹' (Hsub F a : Set (Bsub F a)) from rfl,
        ← Measure.map_apply hm (isOpen_Hsub (F := F) a).measurableSet, muB_map_mulRight, muB_Hsub]
    rw [hmBq, mul_one]
  have hRHS : muG (F := F) a s =
      ∑' q : Q, etaK (F := F) a {k : Ksub F a | k.1 * (rep q).1 ∈ s} := by
    have hs_eq : s = ⋃ q : Q, (s ∩ Gq q) := by
      rw [← Set.inter_iUnion, hGq_union, Set.inter_univ]
    have hdisj' : Pairwise (Disjoint on fun q : Q => s ∩ Gq q) := fun q₁ q₂ hne =>
      (hGq_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    conv_lhs => rw [hs_eq, measure_iUnion hdisj' (fun q => hs.inter (hGq_meas q))]
    refine tsum_congr fun q => ?_
    have hms : MeasurableSet {k : Ksub F a | k.1 * (rep q).1 ∈ s} :=
      ((continuous_subtype_val.mul continuous_const).measurable) hs
    rw [etaK_apply hms]
    have hmR : Measurable (fun g : (Mat F a)ˣ => g * (rep q).1⁻¹) :=
      (continuous_id.mul continuous_const).measurable
    have hpre : s ∩ Gq q = (fun g : (Mat F a)ˣ => g * (rep q).1⁻¹) ⁻¹'
        ((Subtype.val : Ksub F a → (Mat F a)ˣ) '' {k : Ksub F a | k.1 * (rep q).1 ∈ s}) := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, Gq]
      constructor
      · rintro ⟨hgs, hgK⟩
        refine ⟨⟨g * (rep q).1⁻¹, hgK⟩, ?_, rfl⟩
        simpa [mul_assoc] using hgs
      · rintro ⟨k, hks, hkg⟩
        have hg : g = k.1 * (rep q).1 := by rw [hkg, mul_assoc, inv_mul_cancel, mul_one]
        exact ⟨hg ▸ hks, hkg ▸ k.2⟩
    have hms' : MeasurableSet ((Subtype.val : Ksub F a → (Mat F a)ˣ) '' {k : Ksub F a | k.1 * (rep q).1 ∈ s}) :=
      (MeasurableEmbedding.subtype_coe (isOpen_Ksub (F := F) a).measurableSet).measurableSet_image.mpr hms
    rw [hpre, ← Measure.map_apply hmR hms', muG_map_mulRight]
  rw [hLHS, hRHS]

/-- Product additive Haar measure on strictly upper triangular coordinates `IdxN a → F`. -/
noncomputable abbrev nuN (a : ℕ) : Measure (IdxN a → F) :=
  Measure.pi fun _ : IdxN a => (Measure.addHaar : Measure F)

/-- Regular nilpotent orbit measure `μO` on `Mat F a` (with its Borel σ-algebra). -/
noncomputable def orbitMeasure (a : ℕ) : @Measure (Mat F a) (borel (Mat F a)) :=
  letI : MeasurableSpace (Mat F a) := borel (Mat F a)
  letI : BorelSpace (Mat F a) := ⟨rfl⟩
  Measure.map (fun p : Ksub F a × (IdxN a → F) => AdMat p.1.1 (toMatN p.2))
    ((etaK (F := F) a).prod (nuN (F := F) a))

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma continuous_AdMat_pair (a : ℕ) :
    Continuous (fun p : (Mat F a)ˣ × Mat F a => AdMat p.1 p.2) :=
  ((Units.continuous_val.comp continuous_fst).mul continuous_snd).mul
    ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)))

omit [MeasurableSpace F] [BorelSpace F] in
lemma measurableSet_regOrbit_borel (a : ℕ) :
    @MeasurableSet (Mat F a) (borel (Mat F a)) (regOrbit F a) := by
  let _ : MeasurableSpace (Mat F a) := borel (Mat F a)
  have : BorelSpace (Mat F a) := ⟨rfl⟩
  let Q := Quotient (hRightRel F a)
  have : Countable Q := countable_hRightQuot (F := F) a
  let rep : Q → Bsub F a := fun q => Quotient.out q
  have hunion : regOrbit F a = ⋃ q : Q,
      (fun g : (Mat F a)ˣ => AdMat (g * (rep q).1) (Jmat F a)) '' (Ksub F a : Set (Mat F a)ˣ) := by
    ext X
    simp only [regOrbit, Set.mem_range, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨k, hk, b, hb, rfl⟩ := iwasawa_exists g
      let q : Q := Quotient.mk (hRightRel F a) ⟨b, hb⟩
      have hrel : (⟨b, hb⟩ : Bsub F a) * (rep q)⁻¹ ∈ Hsub F a :=
        Quotient.exact (Quotient.out_eq q).symm
      have hk' : k * (b * (rep q).1⁻¹) ∈ Ksub F a := (Ksub F a).mul_mem hk hrel
      refine ⟨q, k * (b * (rep q).1⁻¹), hk', ?_⟩
      congr 1; simp [mul_assoc]
    · rintro ⟨q, k, _, rfl⟩
      exact ⟨k * (rep q).1, rfl⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun q => ?_
  have hcont : Continuous (fun g : (Mat F a)ˣ => AdMat (g * (rep q).1) (Jmat F a)) :=
    (continuous_AdMat_pair (F := F) a).comp
      (Continuous.prodMk (continuous_id.mul continuous_const) continuous_const)
  exact ((isCompact_Ksub (F := F) a).image hcont).isClosed.measurableSet

lemma orbitMeasure_compl_regOrbit {a : ℕ} (ha : 1 ≤ a) :
    orbitMeasure (F := F) a (regOrbit F a)ᶜ = 0 := by
  let _ : MeasurableSpace (Mat F a) := borel (Mat F a)
  have : BorelSpace (Mat F a) := ⟨rfl⟩
  have := isProbabilityMeasure_etaK (F := F) a
  let Φ : Ksub F a × (IdxN a → F) → Mat F a := fun p => AdMat p.1.1 (toMatN p.2)
  have hΦ_cont : Continuous Φ :=
    (continuous_AdMat_pair (F := F) a).comp
      (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
        ((continuous_toMatN (F := F) a).comp continuous_snd))
  let Z : Set (IdxN a → F) :=
    ⋃ i : {i : Fin a // i.val + 1 < a},
      {v : IdxN a → F | v ⟨(i.1, ⟨i.1.val + 1, i.2⟩), by simp [Fin.lt_def]⟩ = 0}
  have hsub : Φ ⁻¹' (regOrbit F a)ᶜ ⊆ Set.univ ×ˢ Z := by
    rintro ⟨k, v⟩ hkv
    refine ⟨trivial, ?_⟩
    by_contra hvZ
    apply hkv
    have hreg : ∀ (i : Fin a) (h : i.val + 1 < a),
        v ⟨(i, ⟨i.val + 1, h⟩), by simp [Fin.lt_def]⟩ ≠ 0 := by
      intro i h h0
      exact hvZ (Set.mem_iUnion.mpr ⟨⟨i, h⟩, h0⟩)
    obtain ⟨g, hg⟩ := toMatN_mem_regOrbit ha v hreg
    refine ⟨k.1 * g, ?_⟩
    change AdMat (k.1 * g) (Jmat F a) = AdMat k.1 (toMatN v)
    rw [← hg]
    simp [AdMat, mul_assoc]
  have hZ_zero : nuN (F := F) a Z = 0 := by
    refine measure_iUnion_null fun i => ?_
    let p₀ : IdxN a := ⟨(i.1, ⟨i.1.val + 1, i.2⟩), by simp [Fin.lt_def]⟩
    have hrect : {v : IdxN a → F | v p₀ = 0} =
        Set.univ.pi (fun p : IdxN a => if p = p₀ then ({0} : Set F) else Set.univ) := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h p; split_ifs with hp
        · subst hp; exact h
        · trivial
      · intro h; simpa using h p₀
    rw [hrect, nuN, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
    simp
  have hmeas : MeasurableSet (regOrbit F a)ᶜ := (measurableSet_regOrbit_borel (F := F) a).compl
  rw [orbitMeasure, Measure.map_apply hΦ_cont.measurable hmeas]
  refine le_antisymm ?_ bot_le
  calc ((etaK (F := F) a).prod (nuN (F := F) a)) (Φ ⁻¹' (regOrbit F a)ᶜ)
      ≤ ((etaK (F := F) a).prod (nuN (F := F) a)) (Set.univ ×ˢ Z) := measure_mono hsub
    _ = etaK (F := F) a Set.univ * nuN (F := F) a Z := Measure.prod_prod _ _
    _ = 0 := by rw [hZ_zero, mul_zero]

lemma orbitMeasure_compact_lt_top {a : ℕ} {C : Set (Mat F a)} (hC : IsCompact C) :
    orbitMeasure (F := F) a C < ⊤ := by
  let _ : MeasurableSpace (Mat F a) := borel (Mat F a)
  have : BorelSpace (Mat F a) := ⟨rfl⟩
  have := isProbabilityMeasure_etaK (F := F) a
  let Φ : Ksub F a × (IdxN a → F) → Mat F a := fun p => AdMat p.1.1 (toMatN p.2)
  have hΦ_cont : Continuous Φ :=
    (continuous_AdMat_pair (F := F) a).comp
      (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
        ((continuous_toMatN (F := F) a).comp continuous_snd))
  have hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ X ∈ C, ∀ i j : Fin a, ‖X i j‖ ≤ R := by
    have hCpi : IsCompact ((matEquivPi F a) '' C) := hC.image (matEquivPi F a).continuous
    obtain ⟨R, hR⟩ := hCpi.isBounded.subset_closedBall (0 : IdxM a → F)
    refine ⟨max R 0, le_max_right _ _, fun X hX i j => ?_⟩
    have h1 : ‖matEquivPi F a X‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨X, hX, rfl⟩
    have h2 : ‖X i j‖ ≤ ‖matEquivPi F a X‖ := norm_le_pi_norm (matEquivPi F a X) (i, j)
    exact h2.trans (h1.trans (le_max_left _ _))
  obtain ⟨R, hR0, hR⟩ := hbd
  let B_R : Set (IdxN a → F) := Set.univ.pi (fun _ : IdxN a => Metric.closedBall (0 : F) R)
  have hBR_compact : IsCompact B_R := isCompact_univ_pi fun _ => isCompact_closedBall (0 : F) R
  have hsub : Φ ⁻¹' C ⊆ Set.univ ×ˢ B_R := by
    rintro ⟨k, v⟩ hkv
    refine ⟨trivial, fun p _ => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hX : AdMat k.1 (toMatN v) ∈ C := hkv
    have hrec : toMatN v = (↑k.1⁻¹ : Mat F a) * (AdMat k.1 (toMatN v)) * (k.1 : Mat F a) := by
      simp [AdMat, mul_assoc]
    have hmul1 : ∀ i j, ‖((↑k.1⁻¹ : Mat F a) * AdMat k.1 (toMatN v)) i j‖ ≤ R := fun i j => by
      rw [Matrix.mul_apply]
      refine norm_finset_sum_le_of_le _ _ hR0 fun r _ => ?_
      rw [norm_mul]
      have h1 : ‖(↑k.1⁻¹ : Mat F a) i r‖ ≤ 1 := k.2.2 i r
      have h2 : ‖AdMat k.1 (toMatN v) r j‖ ≤ R := hR _ hX r j
      nlinarith [norm_nonneg ((↑k.1⁻¹ : Mat F a) i r), norm_nonneg (AdMat k.1 (toMatN v) r j)]
    have hmul2 : ∀ i j, ‖(toMatN v) i j‖ ≤ R := fun i j => by
      rw [hrec, Matrix.mul_apply]
      refine norm_finset_sum_le_of_le _ _ hR0 fun r _ => ?_
      rw [norm_mul]
      have h1 : ‖((↑k.1⁻¹ : Mat F a) * AdMat k.1 (toMatN v)) i r‖ ≤ R := hmul1 i r
      have h2 : ‖(k.1 : Mat F a) r j‖ ≤ 1 := k.2.1 r j
      nlinarith [norm_nonneg (((↑k.1⁻¹ : Mat F a) * AdMat k.1 (toMatN v)) i r), norm_nonneg ((k.1 : Mat F a) r j)]
    simpa [toMatN, p.2] using hmul2 p.1.1 p.1.2
  rw [orbitMeasure, Measure.map_apply hΦ_cont.measurable hC.isClosed.measurableSet]
  calc ((etaK (F := F) a).prod (nuN (F := F) a)) (Φ ⁻¹' C)
      ≤ ((etaK (F := F) a).prod (nuN (F := F) a)) (Set.univ ×ˢ B_R) := measure_mono hsub
    _ = etaK (F := F) a Set.univ * nuN (F := F) a B_R := Measure.prod_prod _ _
    _ = nuN (F := F) a B_R := by rw [etaK_univ, one_mul]
    _ < ⊤ := hBR_compact.measure_lt_top

lemma orbitMeasure_open_pos {a : ℕ} {U : Set (Mat F a)} (hU : IsOpen U)
    (hne : (U ∩ regOrbit F a).Nonempty) : 0 < orbitMeasure (F := F) a U := by
  let _ : MeasurableSpace (Mat F a) := borel (Mat F a)
  have : BorelSpace (Mat F a) := ⟨rfl⟩
  have := isProbabilityMeasure_etaK (F := F) a
  let Φ : Ksub F a × (IdxN a → F) → Mat F a := fun p => AdMat p.1.1 (toMatN p.2)
  have hΦ_cont : Continuous Φ :=
    (continuous_AdMat_pair (F := F) a).comp
      (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
        ((continuous_toMatN (F := F) a).comp continuous_snd))
  obtain ⟨X₀, hX₀U, g, rfl⟩ := hne
  obtain ⟨k, hk, b, hb, rfl⟩ := iwasawa_exists g
  let jVec : IdxN a → F := fun p => if p.1.2.val = p.1.1.val + 1 then 1 else 0
  have hjVec : toMatN jVec = Jmat F a := by
    ext i j
    by_cases hij : i < j
    · simp [toMatN, hij, jVec, Jmat]
    · simp only [toMatN, hij, ↓reduceDIte, Jmat]
      have hne' : j.val ≠ i.val + 1 := by
        have : j.val ≤ i.val := not_lt.mp hij
        omega
      simp [hne']
  let v₀ : IdxN a → F := adN ⟨b, hb⟩ jVec
  have hΦ_eq : Φ (⟨k, hk⟩, v₀) = AdMat (k * b) (Jmat F a) := by
    change AdMat k (toMatN (adN ⟨b, hb⟩ jVec)) = _
    rw [toMatN_adN, hjVec]
    simp [AdMat, mul_assoc]
  have hmem : ((⟨k, hk⟩ : Ksub F a), v₀) ∈ Φ ⁻¹' U := by
    change Φ (⟨k, hk⟩, v₀) ∈ U
    rw [hΦ_eq]; exact hX₀U
  have hopen : IsOpen (Φ ⁻¹' U) := hU.preimage hΦ_cont
  obtain ⟨VK, VN, hVK_open, hVN_open, hk_VK, hv_VN, hprod_sub⟩ :=
    isOpen_prod_iff.mp hopen ⟨k, hk⟩ v₀ hmem
  rw [orbitMeasure, Measure.map_apply hΦ_cont.measurable hU.measurableSet]
  refine lt_of_lt_of_le ?_ (measure_mono hprod_sub)
  rw [Measure.prod_prod]
  have hposK : 0 < etaK (F := F) a VK := etaK_open_pos hVK_open ⟨⟨k, hk⟩, hk_VK⟩
  have hposN : 0 < nuN (F := F) a VN := hVN_open.measure_pos _ ⟨v₀, hv_VN⟩
  exact ENNReal.mul_pos hposK.ne' hposN.ne'

omit [IsUltrametricDist F] in
lemma deltaB_mul {a : ℕ} (b₁ b₂ : Bsub F a) : deltaB (b₁ * b₂) = deltaB b₁ * deltaB b₂ := by
  simp only [deltaB, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [bDiag_mul, bDiag_mul, mul_inv_rev, ← modF_mul]
  congr 1; ac_rfl

omit [IsUltrametricDist F] in
lemma deltaB_one (a : ℕ) : deltaB (1 : Bsub F a) = 1 := by
  refine Finset.prod_eq_one fun p _ => ?_
  have h1 : ∀ i : Fin a, bDiag (1 : Bsub F a) i = 1 := fun i => by ext; simp [bDiag]
  simp [h1, modF_one]

omit [IsUltrametricDist F] in
lemma deltaB_inv {a : ℕ} (b : Bsub F a) : deltaB b⁻¹ = (deltaB b)⁻¹ := by
  have h := deltaB_mul b b⁻¹
  rw [mul_inv_cancel, deltaB_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma orbitMeasure_map_Ad {a : ℕ} (g₀ : (Mat F a)ˣ) :
    letI : MeasurableSpace (Mat F a) := borel (Mat F a)
    Measure.map (AdMat g₀) (orbitMeasure (F := F) a) = orbitMeasure (F := F) a := by
  let _ : MeasurableSpace (Mat F a) := borel (Mat F a)
  have : BorelSpace (Mat F a) := ⟨rfl⟩
  have := isProbabilityMeasure_etaK (F := F) a
  have := sigmaFinite_muB (F := F) a
  let Φ : Ksub F a × (IdxN a → F) → Mat F a := fun p => AdMat p.1.1 (toMatN p.2)
  have hΦ_cont : Continuous Φ :=
    (continuous_AdMat_pair (F := F) a).comp
      (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
        ((continuous_toMatN (F := F) a).comp continuous_snd))
  have hAd_cont : Continuous (AdMat g₀) :=
    (continuous_AdMat_pair (F := F) a).comp (Continuous.prodMk continuous_const continuous_id)
  ext S hS
  rw [Measure.map_apply hAd_cont.measurable hS, orbitMeasure,
    Measure.map_apply hΦ_cont.measurable (hAd_cont.measurable hS),
    Measure.map_apply hΦ_cont.measurable hS]
  let psi : (Mat F a)ˣ → ℝ≥0∞ := fun g =>
    ∫⁻ v : IdxN a → F, S.indicator 1 (AdMat g (toMatN v)) ∂nuN (F := F) a
  have hpsi_meas : Measurable psi := by
    have hcomp_meas : Measurable (fun p : (Mat F a)ˣ × (IdxN a → F) =>
        S.indicator (1 : Mat F a → ℝ≥0∞) (AdMat p.1 (toMatN p.2))) :=
      (measurable_const.indicator hS).comp
        ((continuous_AdMat_pair (F := F) a).comp
          (Continuous.prodMk continuous_fst ((continuous_toMatN (F := F) a).comp continuous_snd))).measurable
    exact hcomp_meas.lintegral_prod_right
  let Ffun : (Mat F a)ˣ → ℝ≥0∞ := (Ksub F a : Set (Mat F a)ˣ).indicator psi
  have hF_meas : Measurable Ffun := hpsi_meas.indicator (isOpen_Ksub (F := F) a).measurableSet
  have hpsi_mulB : ∀ (g : (Mat F a)ˣ) (b : Bsub F a),
      psi (g * b.1) = (deltaB b : ℝ≥0∞)⁻¹ * psi g := by
    intro g b
    simp only [psi]
    have hfn : ∀ v : IdxN a → F,
        S.indicator (1 : Mat F a → ℝ≥0∞) (AdMat (g * b.1) (toMatN v)) =
        S.indicator (1 : Mat F a → ℝ≥0∞) (AdMat g (toMatN (adN b v))) := by
      intro v; rw [toMatN_adN]; simp [AdMat, mul_assoc]
    simp_rw [hfn]
    have hm1 : Measurable (fun w : IdxN a → F => S.indicator (1 : Mat F a → ℝ≥0∞) (AdMat g (toMatN w))) :=
      (measurable_const.indicator hS).comp
        (((continuous_AdMat_pair (F := F) a).comp
          (Continuous.prodMk continuous_const (continuous_toMatN (F := F) a))).measurable)
    have hm2 : Measurable (adN b) := by
      refine Measurable.of_eval fun p => ?_
      exact ((continuous_apply p.1.2).comp ((continuous_apply p.1.1).comp
        ((continuous_AdMat_pair (F := F) a).comp
          (Continuous.prodMk continuous_const (continuous_toMatN (F := F) a))))).measurable
    rw [← lintegral_map hm1 hm2, nuN, map_adN_pi b, lintegral_smul_measure, smul_eq_mul]
  have hRHS_eq : ((etaK (F := F) a).prod (nuN (F := F) a)) (Φ ⁻¹' S) =
      ∫⁻ g, Ffun g ∂muG (F := F) a := by
    rw [Measure.prod_apply (hΦ_cont.measurable hS)]
    have h1 : ∫⁻ k : Ksub F a, nuN (F := F) a (Prod.mk k ⁻¹' (Φ ⁻¹' S)) ∂etaK (F := F) a =
        ∫⁻ k : Ksub F a, psi k.1 ∂etaK (F := F) a := by
      refine lintegral_congr fun k => ?_
      have hms : MeasurableSet (Prod.mk k ⁻¹' (Φ ⁻¹' S)) :=
        ((hΦ_cont.comp (Continuous.prodMk continuous_const continuous_id)).measurable) hS
      rw [← lintegral_indicator_one hms]
      refine lintegral_congr fun v => ?_
      by_cases hv : Φ (k, v) ∈ S <;> simp [Set.indicator, hv, Φ]
    have hpsiK_meas : Measurable (fun k : Ksub F a => psi k.1) :=
      hpsi_meas.comp continuous_subtype_val.measurable
    rw [h1, etaK, lintegral_map hpsiK_meas (measurable_toK (F := F) a),
      ← lintegral_indicator (isOpen_Ksub (F := F) a).measurableSet]
    refine lintegral_congr fun g => ?_
    by_cases hg : g ∈ Ksub F a
    · simp [Ffun, toK, hg]
    · simp [Ffun, Set.indicator_of_notMem hg]
  have hLHS_eq : ((etaK (F := F) a).prod (nuN (F := F) a)) (Φ ⁻¹' (AdMat g₀ ⁻¹' S)) =
      ∫⁻ k : Ksub F a, psi (g₀ * k.1) ∂etaK (F := F) a := by
    rw [Measure.prod_apply (hΦ_cont.measurable (hAd_cont.measurable hS))]
    refine lintegral_congr fun k => ?_
    have hms : MeasurableSet (Prod.mk k ⁻¹' (Φ ⁻¹' (AdMat g₀ ⁻¹' S))) :=
      ((hAd_cont.comp (hΦ_cont.comp (Continuous.prodMk continuous_const continuous_id))).measurable) hS
    rw [← lintegral_indicator_one hms]
    refine lintegral_congr fun v => ?_
    have heq : AdMat g₀ (Φ (k, v)) = AdMat (g₀ * k.1) (toMatN v) := by
      simp [Φ, AdMat, mul_assoc]
    by_cases hv : AdMat g₀ (Φ (k, v)) ∈ S
    · have hv' : AdMat (g₀ * k.1) (toMatN v) ∈ S := heq ▸ hv
      simp [Set.indicator, hv, hv']
    · have hv' : AdMat (g₀ * k.1) (toMatN v) ∉ S := fun h => hv (heq.symm ▸ h)
      simp [Set.indicator, hv, hv']
  rw [hRHS_eq, hLHS_eq]
  have hmG : Measurable (fun g : (Mat F a)ˣ => g₀ * g) := (continuous_const.mul continuous_id).measurable
  have hshift : ∫⁻ g, Ffun g ∂muG (F := F) a = ∫⁻ g, Ffun (g₀ * g) ∂muG (F := F) a := by
    rw [← lintegral_map hF_meas hmG, muG_map_mulLeft g₀]
  rw [hshift, ← iwasawa_product (F := F) a]
  have hmul_meas : Measurable (fun p : Ksub F a × Bsub F a => p.1.1 * p.2.1) :=
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  have hFcomp : Measurable (fun g : (Mat F a)ˣ => Ffun (g₀ * g)) := hF_meas.comp hmG
  rw [lintegral_map hFcomp hmul_meas,
    lintegral_prod (fun p : Ksub F a × Bsub F a => Ffun (g₀ * (p.1.1 * p.2.1))) (hFcomp.comp hmul_meas).aemeasurable]
  refine lintegral_congr fun k => ?_
  obtain ⟨k', hk', b₀, hb₀, hkb⟩ := iwasawa_exists (g₀ * k.1)
  let b₀s : Bsub F a := ⟨b₀, hb₀⟩
  have hinner : ∀ b : Bsub F a,
      Ffun (g₀ * (k.1 * b.1)) =
      (Hsub F a : Set (Bsub F a)).indicator (fun _ => psi k') (b₀s * b) := by
    intro b
    have hmul : g₀ * (k.1 * b.1) = k' * (b₀s * b).1 := by
      rw [← mul_assoc, hkb, mul_assoc]; rfl
    rw [hmul]
    by_cases hbH : b₀s * b ∈ Hsub F a
    · have hK : k' * (b₀s * b).1 ∈ Ksub F a := (Ksub F a).mul_mem hk' hbH
      dsimp only [Ffun]
      rw [Set.indicator_of_mem hK, Set.indicator_of_mem hbH, hpsi_mulB k' (b₀s * b),
        deltaB_eq_one_of_mem_Ksub (b₀s * b) hbH, ENNReal.coe_one, inv_one, one_mul]
    · have hnotK : k' * (b₀s * b).1 ∉ Ksub F a := fun hK =>
        hbH (by
          have : (b₀s * b).1 = k'⁻¹ * (k' * (b₀s * b).1) := by simp [← mul_assoc]
          rw [Hsub, Subgroup.mem_comap, Subgroup.coe_subtype, this]
          exact (Ksub F a).mul_mem ((Ksub F a).inv_mem hk') hK)
      dsimp only [Ffun]
      rw [Set.indicator_of_notMem hnotK, Set.indicator_of_notMem hbH]
  simp_rw [hinner]
  have hmB : Measurable (fun b : Bsub F a => b₀s * b) := (continuous_const.mul continuous_id).measurable
  rw [← lintegral_map (measurable_const.indicator (isOpen_Hsub (F := F) a).measurableSet) hmB,
    muB_map_mulLeft b₀s, lintegral_smul_measure, lintegral_indicator_const (isOpen_Hsub (F := F) a).measurableSet,
    muB_Hsub, mul_one, smul_eq_mul]
  have hpsi_k' : psi k' = (deltaB b₀s : ℝ≥0∞) * psi (g₀ * k.1) := by
    have hk'eq : k' = (g₀ * k.1) * (b₀s⁻¹).1 := by
      rw [hkb, mul_assoc]; simp [b₀s]
    rw [hk'eq, hpsi_mulB (g₀ * k.1) b₀s⁻¹, deltaB_inv, ENNReal.coe_inv (deltaB_ne_zero b₀s), inv_inv]
  rw [hpsi_k', ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast deltaB_ne_zero b₀s) ENNReal.coe_ne_top,
    one_mul]

lemma orbitMeasure_map_smul {a : ℕ} (c : Fˣ) :
    letI : MeasurableSpace (Mat F a) := borel (Mat F a)
    Measure.map (fun X : Mat F a => (c : F) • X) (orbitMeasure (F := F) a) =
      (((modF c) ^ Fintype.card (IdxN a) : ℝ≥0) : ℝ≥0∞)⁻¹ • orbitMeasure (F := F) a := by
  let _ : MeasurableSpace (Mat F a) := borel (Mat F a)
  have : BorelSpace (Mat F a) := ⟨rfl⟩
  have := isProbabilityMeasure_etaK (F := F) a
  let Φ : Ksub F a × (IdxN a → F) → Mat F a := fun p => AdMat p.1.1 (toMatN p.2)
  have hΦ_cont : Continuous Φ :=
    (continuous_AdMat_pair (F := F) a).comp
      (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
        ((continuous_toMatN (F := F) a).comp continuous_snd))
  have hsmul_cont : Continuous (fun X : Mat F a => (c : F) • X) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
  let sc : (IdxN a → F) → (IdxN a → F) := fun v p => (c : F) * v p
  have hsc_meas : Measurable sc := Measurable.of_eval fun p => (continuous_const.mul (continuous_apply p)).measurable
  have hcomp : (fun X : Mat F a => (c : F) • X) ∘ Φ = Φ ∘ Prod.map id sc := by
    funext ⟨k, v⟩
    change (c : F) • AdMat k.1 (toMatN v) = AdMat k.1 (toMatN (sc v))
    have hto : toMatN (sc v) = (c : F) • toMatN v := by
      ext i j; by_cases h : i < j <;> simp [toMatN, sc, h]
    rw [hto]
    simp [AdMat]
  have hsc_map : Measure.map sc (nuN (F := F) a) =
      (((modF c) ^ Fintype.card (IdxN a) : ℝ≥0) : ℝ≥0∞)⁻¹ • nuN (F := F) a := by
    let e : Fin (Fintype.card (IdxN a)) ≃ IdxN a := Fintype.equivFin (IdxN a) |>.symm
    have heq : sc = fun (v : IdxN a → F) (p : IdxN a) =>
        (c : F) * v p + ∑ q ∈ Finset.univ.filter (fun q => e.symm p < e.symm q), (0 : F) * v q := by
      funext v p; simp [sc]
    rw [heq, nuN, map_upperTri_equiv e (fun _ => c) (fun _ _ => 0)]
    congr 1
    rw [Finset.prod_const, Finset.card_univ, ENNReal.coe_pow, ENNReal.inv_pow]
  rw [orbitMeasure, Measure.map_map hsmul_cont.measurable hΦ_cont.measurable, hcomp,
    ← Measure.map_map hΦ_cont.measurable (measurable_id.prodMap hsc_meas),
    ← Measure.map_prod_map (etaK (F := F) a) (nuN (F := F) a) measurable_id hsc_meas,
    Measure.map_id, hsc_map, Measure.prod_smul_right, Measure.map_smul]
  exact hΦ_cont.measurable.aemeasurable

end OrbitMeasure

end HcNilCoadj
