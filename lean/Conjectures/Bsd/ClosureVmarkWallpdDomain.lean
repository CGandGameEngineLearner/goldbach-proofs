import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureP03TowerExistence.Supports

noncomputable section

open scoped Quaternion
open Conjectures.Bsd
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified

namespace WallpdDomain

/-! ## Transport between the SeedC03 and SeedEcTower matrix layers -/

lemma seedC04_qRat_iff (x : ℍ) :
    x ∈ Conjectures.Bsd.SeedC04.qRat ↔ x ∈ SeedEcTower.qRat := by
  rw [Conjectures.Bsd.SeedC04.mem_qRat, SeedEcTower.mem_qRat]

lemma symm_entriesIn_qRat_iff (A : SeedEcTower.HMat ℕ) :
    ((HMatEquiv ℕ).symm A).EntriesIn Conjectures.Bsd.SeedC04.qRat ↔
      A.EntriesIn SeedEcTower.qRat := by
  constructor
  · intro h i j
    exact (seedC04_qRat_iff _).mp (by simpa using h i j)
  · intro h i j
    exact (seedC04_qRat_iff _).mpr (by simpa using h i j)

lemma symm_add (A B : SeedEcTower.HMat ℕ) :
    (HMatEquiv ℕ).symm (A + B) =
      (HMatEquiv ℕ).symm A + (HMatEquiv ℕ).symm B := by
  apply (HMatEquiv ℕ).injective
  rw [Equiv.apply_symm_apply, hmatEquiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma symm_sub (A B : SeedEcTower.HMat ℕ) :
    (HMatEquiv ℕ).symm (A - B) =
      (HMatEquiv ℕ).symm A - (HMatEquiv ℕ).symm B := by
  apply (HMatEquiv ℕ).injective
  rw [Equiv.apply_symm_apply]
  rfl

lemma symm_rat_smul (q : ℚ) (A : SeedEcTower.HMat ℕ) :
    (HMatEquiv ℕ).symm (q • A) = q • (HMatEquiv ℕ).symm A := by
  apply (HMatEquiv ℕ).injective
  rw [Equiv.apply_symm_apply, hmatEquiv_smul_rat, Equiv.apply_symm_apply]

lemma symm_real_smul (q : ℝ) (A : SeedEcTower.HMat ℕ) :
    (HMatEquiv ℕ).symm (q • A) = q • (HMatEquiv ℕ).symm A := by
  apply (HMatEquiv ℕ).injective
  rw [Equiv.apply_symm_apply, hmatEquiv_smul_real, Equiv.apply_symm_apply]

@[simp] lemma symm_diagId (s : Finset ℕ) :
    (HMatEquiv ℕ).symm (SeedEcTower.HMat.diagId s) =
      Conjectures.Bsd.SeedC03.HMat.diagId s := by
  apply (HMatEquiv ℕ).injective
  rw [Equiv.apply_symm_apply]
  exact (hmatEquiv_diagId s).symm

lemma symm_on_iff (A : SeedEcTower.HMat ℕ) (s : Finset ℕ) :
    ((HMatEquiv ℕ).symm A).On s ↔ A.On s := by
  simpa using (hmat_on_iff ((HMatEquiv ℕ).symm A) s).symm

lemma symm_allowed_iff (A : SeedEcTower.HMat ℕ) :
    ((HMatEquiv ℕ).symm A).Allowed ↔ A.Allowed := by
  simpa using (hmat_allowed_iff ((HMatEquiv ℕ).symm A)).symm

/-! ## Basic closure of `Allowed` and `On` for SeedEcTower matrices -/

lemma allowed_add {A B : SeedEcTower.HMat ℕ}
    (hA : A.Allowed) (hB : B.Allowed) : (A + B).Allowed := by
  rcases hA with ⟨hAc, hAm⟩
  rcases hB with ⟨hBc, hBm⟩
  refine ⟨fun i j h0 => ?_, fun i j => ?_⟩
  · simp only [HMat.mat_add, QMat.add_apply] at h0
    by_cases ha : A.mat i j = 0
    · exact hBc (i := i) (j := j) (by
        intro hb
        exact h0 (by simp [ha, hb]))
    · exact hAc (i := i) (j := j) ha
  · simp only [HMat.mat_add, QMat.add_apply]
    exact (Color.coeff (color i)).toSubfield.add_mem (hAm i j) (hBm i j)

lemma allowed_neg {A : SeedEcTower.HMat ℕ} (hA : A.Allowed) : (-A).Allowed := by
  rcases hA with ⟨hAc, hAm⟩
  refine ⟨fun i j h0 => ?_, fun i j => ?_⟩
  · simp only [HMat.mat_neg, QMat.neg_apply, neg_ne_zero] at h0
    exact hAc h0
  · simp only [HMat.mat_neg, QMat.neg_apply]
    exact neg_mem (hAm i j)

lemma allowed_sub {A B : SeedEcTower.HMat ℕ}
    (hA : A.Allowed) (hB : B.Allowed) : (A - B).Allowed := by
  simpa [sub_eq_add_neg] using allowed_add hA (allowed_neg hB)

lemma allowed_rat_smul (q : ℚ) {A : SeedEcTower.HMat ℕ} (hA : A.Allowed) :
    (q • A).Allowed := by
  rcases hA with ⟨hAc, hAm⟩
  refine ⟨fun i j h0 => ?_, fun i j => ?_⟩
  · simp only [HMat.mat_rat_smul, QMat.rat_smul_apply] at h0
    have hne : A.mat i j ≠ 0 := by
      intro hz
      apply h0
      rw [← scalar_rat_real_smul q (A.mat i j), ← Quaternion.coe_mul_eq_smul, hz, mul_zero]
    exact hAc (i := i) (j := j) hne
  · simp only [HMat.mat_rat_smul, QMat.rat_smul_apply]
    have hmul : q • A.mat i j = (((q : ℚ) : ℝ) : ℍ) * A.mat i j := by
      rw [← scalar_rat_real_smul q (A.mat i j), ← Quaternion.coe_mul_eq_smul]
    rw [hmul, Quaternion.coe_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem (Color.coeff (color i)) q) (hAm i j)

lemma on_add {A B : SeedEcTower.HMat ℕ} {s : Finset ℕ}
    (hA : A.On s) (hB : B.On s) : (A + B).On s := by
  rcases hA with ⟨hA1, hA2⟩
  rcases hB with ⟨hB1, hB2⟩
  refine ⟨fun i j h0 => ?_, fun i j h0 => ?_⟩
  · simp only [HMat.mat_add, QMat.add_apply] at h0
    by_cases ha : A.mat i j = 0
    · exact hB1 (i := i) (j := j) (by
        intro hb
        exact h0 (by simp [ha, hb]))
    · exact hA1 (i := i) (j := j) ha
  · simp only [HMat.mat_add, QMat.add_apply] at h0
    by_cases ha : A.mat i j = 0
    · exact hB2 (i := i) (j := j) (by
        intro hb
        exact h0 (by simp [ha, hb]))
    · exact hA2 (i := i) (j := j) ha

lemma allowed_diagId (s : Finset ℕ) :
    (SeedEcTower.HMat.diagId s).Allowed := by
  refine ⟨fun i j h0 => ?_, fun i j => ?_⟩
  · rw [HMat.mat_diagId, QMat.diagId_apply] at h0
    by_cases h : i ∈ s ∧ i = j
    · exact congrArg color h.2
    · exact (h0 (by simp [h])).elim
  · rw [HMat.mat_diagId, QMat.diagId_apply]
    by_cases h : i ∈ s ∧ i = j
    · rw [if_pos h]
      exact (Color.coeff (color i)).one_mem
    · rw [if_neg h]
      exact (Color.coeff (color i)).zero_mem

lemma on_diagId (s : Finset ℕ) : (SeedEcTower.HMat.diagId s).On s := by
  constructor
  · intro i j h0
    rw [HMat.mat_diagId, QMat.diagId_apply] at h0
    by_cases hij : i ∈ s ∧ i = j
    · exact hij.1
    · exact (h0 (by simp [hij])).elim
  · intro i j h0
    rw [HMat.mat_diagId, QMat.diagId_apply] at h0
    by_cases hij : i ∈ s ∧ i = j
    · exact hij.2 ▸ hij.1
    · exact (h0 (by simp [hij])).elim

lemma on_neg {A : SeedEcTower.HMat ℕ} {s : Finset ℕ} (h : A.On s) : (-A).On s := by
  rcases h with ⟨h1, h2⟩
  refine ⟨fun i j h0 => ?_, fun i j h0 => ?_⟩
  · simp only [HMat.mat_neg, QMat.neg_apply, neg_ne_zero] at h0
    exact h1 h0
  · simp only [HMat.mat_neg, QMat.neg_apply, neg_ne_zero] at h0
    exact h2 h0

lemma on_rat_smul (q : ℚ) {A : SeedEcTower.HMat ℕ} {s : Finset ℕ}
    (h : A.On s) : (q • A).On s := by
  rcases h with ⟨h1, h2⟩
  refine ⟨fun i j h0 => ?_, fun i j h0 => ?_⟩
  · simp only [HMat.mat_rat_smul, QMat.rat_smul_apply] at h0
    have hne : A.mat i j ≠ 0 := by
      intro hz
      apply h0
      rw [← scalar_rat_real_smul q (A.mat i j), ← Quaternion.coe_mul_eq_smul, hz, mul_zero]
    exact h1 (i := i) (j := j) hne
  · simp only [HMat.mat_rat_smul, QMat.rat_smul_apply] at h0
    have hne : A.mat i j ≠ 0 := by
      intro hz
      apply h0
      rw [← scalar_rat_real_smul q (A.mat i j), ← Quaternion.coe_mul_eq_smul, hz, mul_zero]
    exact h2 (i := i) (j := j) hne

/-! ## Rational entries of rational diagonal matrices after `HMatEquiv` -/

lemma diagId_entriesIn_qRat (s : Finset ℕ) :
    (Conjectures.Bsd.SeedC03.HMat.diagId s).EntriesIn Conjectures.Bsd.SeedC04.qRat := by
  intro i j
  have h : (Conjectures.Bsd.SeedC03.HMat.diagId s).mat i j =
      if i ∈ s ∧ i = j then (1 : ℍ) else 0 := by
    rw [Conjectures.Bsd.SeedC03.HMat.mat_diagId, Conjectures.Bsd.SeedC03.QMat.diagId_apply]
  rw [h]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

lemma symm_rat_smul_diagId_entries (q : ℚ) (s : Finset ℕ) :
    ((HMatEquiv ℕ).symm (q • SeedEcTower.HMat.diagId s)).EntriesIn
      Conjectures.Bsd.SeedC04.qRat := by
  rw [symm_rat_smul, symm_diagId]
  intro i j
  rw [Conjectures.Bsd.SeedC03.HMat.mat_rat_smul, Conjectures.Bsd.SeedC03.QMat.rat_smul_apply]
  have hmul : q • (Conjectures.Bsd.SeedC03.HMat.diagId s).mat i j =
      (((q : ℚ) : ℝ) : ℍ) * (Conjectures.Bsd.SeedC03.HMat.diagId s).mat i j := by
    rw [← scalar_rat_real_smul q ((Conjectures.Bsd.SeedC03.HMat.diagId s).mat i j),
      ← Quaternion.coe_mul_eq_smul]
  rw [hmul, Quaternion.coe_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ q) (diagId_entriesIn_qRat s i j)

/-! ## The rational positive definite domain is a grid -/

def D (s : Finset ℕ) : Set (SeedEcTower.HMat ℕ) :=
  {A | A ∈ Conjectures.Bsd.RadcomMegaC07C08.PenExt.pdDom s ∧
    ((HMatEquiv ℕ).symm A).EntriesIn Conjectures.Bsd.SeedC04.qRat}

lemma pdDom_upper {s : Finset ℕ} {A B : SeedEcTower.HMat ℕ}
    (hA : A ∈ Conjectures.Bsd.RadcomMegaC07C08.PenExt.pdDom s)
    (hBw : B.Width s) (hAB : A ≤ B) :
    B ∈ Conjectures.Bsd.RadcomMegaC07C08.PenExt.pdDom s := by
  refine ⟨hBw, ?_⟩
  intro x hx hne
  exact (hA.2 hx hne).trans_le (hAB x)

theorem grid (s : Finset ℕ) : Pen.Grid s (D s) := by
  refine { width := ?_, lower := ?_, step := ?_ }
  · intro u hu
    exact hu.1.1
  · intro u hu
    obtain ⟨q, hq, hsub⟩ :=
      SeedEcTower.HMat.PosDefOn.exists_sub_rat_smul hu.1.2
        (SeedEcTower.HMat.diagId s)
    refine ⟨q, hq, ?_⟩
    rw [Rat.cast_smul_eq_qsmul ℝ q]
    refine ⟨⟨?_, hsub⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [sub_eq_add_neg]
        exact allowed_add hu.1.1.1
          (allowed_neg (allowed_rat_smul q (allowed_diagId s)))
      · rw [sub_eq_add_neg]
        exact on_add hu.1.1.2
          (on_neg (on_rat_smul q (on_diagId s)))
    · have e : (HMatEquiv ℕ).symm (u - q • SeedEcTower.HMat.diagId s) =
          (HMatEquiv ℕ).symm u -
            (HMatEquiv ℕ).symm (q • SeedEcTower.HMat.diagId s) := symm_sub _ _
      intro i j
      have hdiff : ((HMatEquiv ℕ).symm (u - q • SeedEcTower.HMat.diagId s)).mat i j =
          ((HMatEquiv ℕ).symm u).mat i j -
            ((HMatEquiv ℕ).symm (q • SeedEcTower.HMat.diagId s)).mat i j := by
        rw [e, Conjectures.Bsd.SeedC03.HMat.mat_sub, Conjectures.Bsd.SeedC03.QMat.sub_apply]
      change ((HMatEquiv ℕ).symm (u - q • SeedEcTower.HMat.diagId s)).mat i j ∈
        Conjectures.Bsd.SeedC04.qRat
      rw [hdiff]
      exact sub_mem (hu.2 i j) (symm_rat_smul_diagId_entries q s i j)
  · intro u i hu hi q hq
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine ⟨?_allowed, ?_on⟩
      · rw [Rat.cast_smul_eq_qsmul ℝ q]
        exact allowed_add hu.1.1.1
          (allowed_rat_smul q (allowed_diagId {i}))
      · rw [Rat.cast_smul_eq_qsmul ℝ q]
        exact on_add hu.1.1.2
          (on_rat_smul q ((on_diagId {i}).mono (Finset.singleton_subset_iff.mpr hi)))
    · have hnn : 0 ≤ (q : ℝ) • SeedEcTower.HMat.diagId {i} := by
        rw [Rat.cast_smul_eq_qsmul ℝ q]
        exact smul_nonneg (by exact_mod_cast hq) (SeedEcTower.HMat.diagId_nonneg _)
      exact hu.1.2.of_le (le_add_of_nonneg_right hnn)
    · have e : (HMatEquiv ℕ).symm (u + (q : ℝ) • SeedEcTower.HMat.diagId {i}) =
          (HMatEquiv ℕ).symm u +
            (HMatEquiv ℕ).symm (q • SeedEcTower.HMat.diagId {i}) := by
        rw [Rat.cast_smul_eq_qsmul ℝ q, symm_add]
      intro a b
      have hadd : ((HMatEquiv ℕ).symm (u + (q : ℝ) • SeedEcTower.HMat.diagId {i})).mat a b =
          ((HMatEquiv ℕ).symm u).mat a b +
            ((HMatEquiv ℕ).symm (q • SeedEcTower.HMat.diagId {i})).mat a b := by
        rw [e, Conjectures.Bsd.SeedC03.HMat.mat_add, Conjectures.Bsd.SeedC03.QMat.add_apply]
      change ((HMatEquiv ℕ).symm (u + (q : ℝ) • SeedEcTower.HMat.diagId {i})).mat a b ∈
        Conjectures.Bsd.SeedC04.qRat
      rw [hadd]
      exact add_mem (hu.2 a b) (symm_rat_smul_diagId_entries q {i} a b)

theorem hull_eq (s : Finset ℕ) :
    Pen.hull s (D s) = Conjectures.Bsd.RadcomMegaC07C08.PenExt.pdDom s := by
  ext v
  constructor
  · rintro ⟨hvW, u, hu, huv⟩
    exact pdDom_upper hu.1 hvW huv
  · intro hv
    refine ⟨hv.1, ?_⟩
    obtain ⟨q, hq, hle⟩ := hv.2.exists_rat_pos_lower hv.1.2
    refine ⟨(q : ℝ) • SeedEcTower.HMat.diagId s, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [Rat.cast_smul_eq_qsmul ℝ q]
          exact allowed_rat_smul q (allowed_diagId s)
        · rw [Rat.cast_smul_eq_qsmul ℝ q]
          exact on_rat_smul q (on_diagId s)
      · rw [Rat.cast_smul_eq_qsmul ℝ q]
        exact (SeedEcTower.HMat.posDefOn_diagId s).rat_smul hq
      · have e : (HMatEquiv ℕ).symm ((q : ℝ) • SeedEcTower.HMat.diagId s) =
            (HMatEquiv ℕ).symm (q • SeedEcTower.HMat.diagId s) := by
          rw [Rat.cast_smul_eq_qsmul ℝ q]
        intro a b
        change ((HMatEquiv ℕ).symm ((q : ℝ) • SeedEcTower.HMat.diagId s)).mat a b ∈
          Conjectures.Bsd.SeedC04.qRat
        rw [e]
        exact symm_rat_smul_diagId_entries q s a b
    · rw [Rat.cast_smul_eq_qsmul ℝ q]
      exact hle

/-! ## Determinant positivity on the rational PD domain -/

lemma restr_equiv_gen {ι : Type} (A : Conjectures.Bsd.SeedC03.HMat ι) (s : Finset ι) :
    (HMatEquiv ι A).restr s = HMatEquiv ↥s (A.restr s) := by
  apply SeedEcTower.HMat.ext
  apply SeedEcTower.QMat.ext
  intro i j
  rfl

lemma quad_equiv_gen {ι : Type} (A : Conjectures.Bsd.SeedC03.HMat ι)
    (v : SeedEcTower.QCol ι) :
    (HMatEquiv ι A).quad v = A.quad ((QMatEquiv ι Unit).symm v) := by
  let w := (QMatEquiv ι Unit).symm v
  change (v.adj * (HMatEquiv ι A).mat * v).tr = (w.adj * A.mat * w).tr
  have hvw : QMatEquiv ι Unit w = v := (QMatEquiv ι Unit).apply_symm_apply v
  rw [← hvw, hmatEquiv_mat, ← qmatEquiv_adj, ← qmatEquiv_mul, ← qmatEquiv_mul]
  rfl

lemma posDef_equiv_gen {ι : Type} (A : Conjectures.Bsd.SeedC03.HMat ι) :
    (HMatEquiv ι A).PosDef ↔ A.PosDef := by
  constructor
  · intro h x hx
    have hv : QMatEquiv ι Unit x ≠ 0 := by
      intro h0
      apply hx
      apply (QMatEquiv ι Unit).injective
      rw [h0]
      rfl
    have hq := quad_equiv_gen A (QMatEquiv ι Unit x)
    have hsymm : (QMatEquiv ι Unit).symm (QMatEquiv ι Unit x) = x :=
      (QMatEquiv ι Unit).symm_apply_apply x
    rw [hsymm] at hq
    rw [← hq]
    exact h hv
  · intro h v hv
    let x := (QMatEquiv ι Unit).symm v
    have hxv : QMatEquiv ι Unit x = v := (QMatEquiv ι Unit).apply_symm_apply v
    have hx : x ≠ 0 := by
      intro h0
      apply hv
      rw [← hxv, h0]
      rfl
    rw [quad_equiv_gen A v]
    exact h hx

lemma det_equiv_gen {ι : Type} [Finite ι] (A : Conjectures.Bsd.SeedC03.HMat ι) :
    (HMatEquiv ι A).det = A.det := by
  change Real.sqrt (Real.sqrt |LinearMap.det (HMatEquiv ι A).mat.colMap|) =
    Real.sqrt (Real.sqrt |LinearMap.det (Conjectures.Bsd.SeedC03.QMat.colMap A.mat)|)
  let e : Conjectures.Bsd.SeedC03.QMat ι Unit ≃ₗ[ℝ] SeedEcTower.QMat ι Unit :=
    { toEquiv := QMatEquiv ι Unit
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hconj : (HMatEquiv ι A).mat.colMap = e.conj (Conjectures.Bsd.SeedC03.QMat.colMap A.mat) := by
    apply LinearMap.ext
    intro x
    apply SeedEcTower.QMat.ext
    intro i j
    rfl
  rw [hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

lemma detP_pos_seedC03 {ι : Type} [Finite ι] {C : Conjectures.Bsd.SeedC03.HMat ι}
    (hC : (HMatEquiv ι C).PosDef) :
    0 < C.detP := by
  have hpos : C.PosDef := (posDef_equiv_gen C).mp hC
  rw [Conjectures.Bsd.SeedC03.HMat.PosDef.detP_eq hpos]
  have hdet : C.det = (HMatEquiv ι C).det := (det_equiv_gen C).symm
  rw [hdet]
  exact hC.det_pos

end WallpdDomain

open WallpdDomain

theorem Conjectures.Bsd.ClosureVmarkWallpdDomain : (∀ (s : Finset ℕ), Conjectures.Bsd.TowerUnified.Pen.Grid s {A : Conjectures.Bsd.SeedEcTower.HMat ℕ | A ∈ Conjectures.Bsd.RadcomMegaC07C08.PenExt.pdDom s ∧ ((Conjectures.Bsd.TowerUnified.HMatEquiv ℕ).symm A).EntriesIn Conjectures.Bsd.SeedC04.qRat} ∧ Conjectures.Bsd.TowerUnified.Pen.hull s {A : Conjectures.Bsd.SeedEcTower.HMat ℕ | A ∈ Conjectures.Bsd.RadcomMegaC07C08.PenExt.pdDom s ∧ ((Conjectures.Bsd.TowerUnified.HMatEquiv ℕ).symm A).EntriesIn Conjectures.Bsd.SeedC04.qRat} = Conjectures.Bsd.RadcomMegaC07C08.PenExt.pdDom s ∧ ∀ A ∈ {A : Conjectures.Bsd.SeedEcTower.HMat ℕ | A ∈ Conjectures.Bsd.RadcomMegaC07C08.PenExt.pdDom s ∧ ((Conjectures.Bsd.TowerUnified.HMatEquiv ℕ).symm A).EntriesIn Conjectures.Bsd.SeedC04.qRat}, 0 < (((Conjectures.Bsd.TowerUnified.HMatEquiv ℕ).symm A).restr s).detP) := by
  intro s
  refine ⟨grid s, hull_eq s, ?_⟩
  intro A hA
  have hAeq : HMatEquiv ℕ ((HMatEquiv ℕ).symm A) = A := Equiv.apply_symm_apply _ A
  have hpos : (HMatEquiv ↥s (((HMatEquiv ℕ).symm A).restr s)).PosDef := by
    rw [← restr_equiv_gen ((HMatEquiv ℕ).symm A) s, hAeq]
    exact SeedEcTower.HMat.posDef_restr_iff.mpr hA.1.2
  exact detP_pos_seedC03 hpos
