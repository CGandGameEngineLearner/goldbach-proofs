import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.SectorLimit

/-
Operator norm bounds, exact/asymptotic plane-wave actions of `create`, `ann`, `dens`, `topMat`,
and the exact L² grid embedding `J_l : (HSec l p → ℂ) → (C p → ℂ)` with `J_l (psi α) → Φ_α`.
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Matrix Classical

namespace FerroDQSTL

/-! ### Sector block operators -/

def createSec (l p : ℕ) (f : Tor3 → ℂ) : Matrix (FerroSpinGap.HSec l (p + 1)) (FerroSpinGap.HSec l p) ℂ :=
  fun A B => (Real.sqrt (V l : ℝ) : ℂ)⁻¹ *
    ∑ x : X l, if x ∉ B.1 ∧ A.1 = insert x B.1 then f (sample x) else 0

def annSec (l p : ℕ) (f : Tor3 → ℂ) : Matrix (FerroSpinGap.HSec l p) (FerroSpinGap.HSec l (p + 1)) ℂ :=
  (createSec l p f).conjTranspose

def densSec (l p : ℕ) (f : Tor3 → ℂ) : Matrix (FerroSpinGap.HSec l p) (FerroSpinGap.HSec l p) ℂ :=
  fun A B => if A = B then ∑ x ∈ A.1, f (sample x) else 0

def topSec (l p : ℕ) : Matrix (FerroSpinGap.HSec l p) (FerroSpinGap.HSec l p) ℂ :=
  fun A B => (topMat l p A B : ℂ)

lemma op_create_block {l p : ℕ} (f : Tor3 → ℂ) (A B : Q l) (hB : B.card = p) :
    op l 0 f A B = if hA : A.card = p + 1 then createSec l p f ⟨A, hA⟩ ⟨B, hB⟩ else 0 := by
  unfold op create createSec; simp only [↓reduceIte, Matrix.of_apply]
  by_cases hA : A.card = p + 1
  · simp [hA]
  · simp only [hA, ↓reduceDIte]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
    split_ifs with hx
    · exfalso; apply hA
      rw [hx.2, Finset.card_insert_of_notMem hx.1, hB]
    · rfl

lemma create_zero_of_card_ne {l : ℕ} (f : Tor3 → ℂ) {A B : Q l} (h : A.card ≠ B.card + 1) :
    op l 0 f A B = 0 := by
  unfold op create; simp only [↓reduceIte, Matrix.of_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
  split_ifs with hx
  · exfalso; apply h; rw [hx.2, Finset.card_insert_of_notMem hx.1]
  · rfl

lemma ann_zero_of_card_ne {l : ℕ} (f : Tor3 → ℂ) {A B : Q l} (h : A.card + 1 ≠ B.card) :
    op l 1 f A B = 0 := by
  unfold op; simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.conjTranspose_apply]
  have : op l 0 f B A = 0 := create_zero_of_card_ne f (fun he => h he.symm)
  unfold op at this; simp only [↓reduceIte] at this
  rw [this, star_zero]

lemma dens_zero_of_card_ne {l : ℕ} (f : Tor3 → ℂ) {A B : Q l} (h : A.card ≠ B.card) :
    op l 2 f A B = 0 := by
  unfold op dens; simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
  exact ite_eq_right fun he => h (congrArg Finset.card he)

lemma create_block_eq {l p : ℕ} (f : Tor3 → ℂ) (A : FerroSpinGap.HSec l (p + 1)) (B : FerroSpinGap.HSec l p) :
    op l 0 f A.1 B.1 = createSec l p f A B := by
  unfold op create createSec; simp

lemma ann_block_eq {l p : ℕ} (f : Tor3 → ℂ) (A : FerroSpinGap.HSec l p) (B : FerroSpinGap.HSec l (p + 1)) :
    op l 1 f A.1 B.1 = annSec l p f A B := by
  unfold op annSec
  simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.conjTranspose_apply]
  congr 1

lemma dens_block_eq {l p : ℕ} (f : Tor3 → ℂ) (A B : FerroSpinGap.HSec l p) :
    op l 2 f A.1 B.1 = densSec l p f A B := by
  unfold op densSec dens
  simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, Matrix.of_apply, Subtype.ext_iff]

lemma createSec_mulVec_apply {l p : ℕ} (f : Tor3 → ℂ) (v : FerroSpinGap.HSec l p → ℂ)
    (A : FerroSpinGap.HSec l (p + 1)) :
    (createSec l p f *ᵥ v) A =
      (Real.sqrt (V l : ℝ) : ℂ)⁻¹ * ∑ x ∈ A.1.attach, f (sample x.1) * v ⟨A.1.erase x.1, by
        rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, createSec]
  calc ∑ B : FerroSpinGap.HSec l p,
        ((Real.sqrt (V l : ℝ) : ℂ)⁻¹ * ∑ x : X l, if x ∉ B.1 ∧ A.1 = insert x B.1 then f (sample x) else 0) * v B
      = (Real.sqrt (V l : ℝ) : ℂ)⁻¹ * ∑ x : X l, ∑ B : FerroSpinGap.HSec l p,
          (if x ∉ B.1 ∧ A.1 = insert x B.1 then f (sample x) else 0) * v B := by
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; congr 1; exact Finset.sum_comm
    _ = _ := by
        congr 1; rw [← Finset.sum_subset (Finset.subset_univ A.1)]
        · rw [← Finset.sum_attach A.1]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single ⟨A.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩]
          · simp only [Finset.notMem_erase, not_false_eq_true, Finset.insert_erase x.2, and_self, ↓reduceIte]
          · intro B _ hne
            have : ¬ (x.1 ∉ B.1 ∧ A.1 = insert x.1 B.1) := by
              rintro ⟨hxB, hA⟩; apply hne; apply Subtype.ext; change B.1 = A.1.erase x.1
              ext y; simp only [Finset.mem_erase]; constructor
              · intro hy; exact ⟨fun h => hxB (h ▸ hy), hA.symm ▸ Finset.mem_insert_of_mem hy⟩
              · rintro ⟨hyne, hy⟩; exact (Finset.mem_insert.mp (hA ▸ hy)).resolve_left hyne
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hxA
          refine Finset.sum_eq_zero fun B _ => ?_
          have : ¬ (x ∉ B.1 ∧ A.1 = insert x B.1) := fun ⟨_, hA⟩ => hxA (hA ▸ Finset.mem_insert_self _ _)
          simp [this]

lemma annSec_mulVec_apply {l p : ℕ} (f : Tor3 → ℂ) (v : FerroSpinGap.HSec l (p + 1) → ℂ)
    (B : FerroSpinGap.HSec l p) :
    (annSec l p f *ᵥ v) B =
      (Real.sqrt (V l : ℝ) : ℂ)⁻¹ * ∑ x ∈ B.1ᶜ.attach, star (f (sample x.1)) * v ⟨insert x.1 B.1, by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp x.2), B.2]⟩ := by
  simp only [Matrix.mulVec, dotProduct, annSec, Matrix.conjTranspose_apply, createSec,
    star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal, star_sum]
  calc ∑ A : FerroSpinGap.HSec l (p + 1),
        ((∑ x : X l, (starRingEnd ℂ) (if x ∉ B.1 ∧ A.1 = insert x B.1 then f (sample x) else 0)) *
          (Real.sqrt (V l : ℝ) : ℂ)⁻¹) * v A
      = (Real.sqrt (V l : ℝ) : ℂ)⁻¹ * ∑ x : X l, ∑ A : FerroSpinGap.HSec l (p + 1),
          (starRingEnd ℂ) (if x ∉ B.1 ∧ A.1 = insert x B.1 then f (sample x) else 0) * v A := by
        simp_rw [show ∀ (s : ℂ) (c : ℂ) (u : ℂ), s * c * u = c * (s * u) from fun _ _ _ => by ring,
          ← Finset.mul_sum, Finset.sum_mul]; congr 1; exact Finset.sum_comm
    _ = _ := by
        congr 1; rw [← Finset.sum_subset (Finset.subset_univ B.1ᶜ)]
        · rw [← Finset.sum_attach B.1ᶜ]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hxB : x.1 ∉ B.1 := Finset.mem_compl.mp x.2
          rw [Finset.sum_eq_single ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem hxB, B.2]⟩]
          · simp [hxB]
          · intro A _ hne
            have : ¬ (x.1 ∉ B.1 ∧ A.1 = insert x.1 B.1) := fun ⟨_, hA⟩ => hne (Subtype.ext hA)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx
          have hxB : x ∈ B.1 := by simpa using hx
          refine Finset.sum_eq_zero fun A _ => by simp [hxB]

/-! ### Sector operator norm bounds -/

lemma createSec_norm_le {l p : ℕ} {f : Tor3 → ℂ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M)
    (v : FerroSpinGap.HSec l p → ℂ) :
    secNorm (createSec l p f *ᵥ v) ≤ Real.sqrt ((p : ℝ) + 1) * M * secNorm v := by
  have hsq : secNormSq (createSec l p f *ᵥ v) ≤ ((p : ℝ) + 1) * M ^ 2 * secNormSq v := by
    unfold secNormSq
    have hpt : ∀ A : FerroSpinGap.HSec l (p + 1),
        ‖(createSec l p f *ᵥ v) A‖ ^ 2 ≤
        ((p : ℝ) + 1) * M ^ 2 / (V l : ℝ) * ∑ x ∈ A.1.attach, ‖v ⟨A.1.erase x.1, by
          rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩‖ ^ 2 := fun A => by
      rw [createSec_mulVec_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (V_real_pos l).le]
      have hsum : ‖∑ x ∈ A.1.attach, f (sample x.1) * v ⟨A.1.erase x.1, by
            rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩‖ ^ 2 ≤
          ((p : ℝ) + 1) * M ^ 2 * ∑ x ∈ A.1.attach, ‖v ⟨A.1.erase x.1, by
            rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩‖ ^ 2 := by
        have h1 : ‖∑ x ∈ A.1.attach, f (sample x.1) * v ⟨A.1.erase x.1, by
              rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩‖ ≤
            M * ∑ x ∈ A.1.attach, ‖v ⟨A.1.erase x.1, by
              rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩‖ := by
          rw [Finset.mul_sum]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _))
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq A.1.attach (fun _ => (1 : ℝ))
          (fun x => ‖v ⟨A.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_attach, A.2, Nat.cast_add, Nat.cast_one] at hcs
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow] at hsq1
        calc _ ≤ M ^ 2 * (∑ x ∈ A.1.attach, ‖v ⟨A.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩‖) ^ 2 := hsq1
          _ ≤ M ^ 2 * (((p : ℝ) + 1) * ∑ x ∈ A.1.attach, ‖v ⟨A.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
          _ = _ := by ring
      calc (V l : ℝ)⁻¹ * _ ≤ (V l : ℝ)⁻¹ * (((p : ℝ) + 1) * M ^ 2 * _) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by ring
    calc ∑ A : FerroSpinGap.HSec l (p + 1), ‖(createSec l p f *ᵥ v) A‖ ^ 2
        ≤ ((p : ℝ) + 1) * M ^ 2 / (V l : ℝ) *
            ∑ A : FerroSpinGap.HSec l (p + 1), ∑ x ∈ A.1.attach,
              ‖v ⟨A.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun A _ => hpt A
      _ ≤ ((p : ℝ) + 1) * M ^ 2 / (V l : ℝ) * ((V l : ℝ) * ∑ B : FerroSpinGap.HSec l p, ‖v B‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcnt : ∑ A : FerroSpinGap.HSec l (p + 1), ∑ x ∈ A.1.attach,
              ‖v ⟨A.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩‖ ^ 2 =
              ∑ B : FerroSpinGap.HSec l p, (B.1ᶜ.card : ℝ) * ‖v B‖ ^ 2 := by
            have hl : ∑ A : FerroSpinGap.HSec l (p + 1), ∑ x ∈ A.1.attach,
                ‖v ⟨A.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, A.2]; omega⟩‖ ^ 2 =
                ∑ B : FerroSpinGap.HSec l p, ∑ x ∈ B.1ᶜ, ‖v B‖ ^ 2 := by
              rw [Finset.sum_sigma', Finset.sum_sigma']
              exact Finset.sum_bij
                (fun (q : Σ A : FerroSpinGap.HSec l (p + 1), {x // x ∈ A.1}) _ =>
                  (⟨⟨q.1.1.erase q.2.1, by rw [Finset.card_erase_of_mem q.2.2, q.1.2]; omega⟩, q.2.1⟩ :
                    Σ B : FerroSpinGap.HSec l p, X l))
                (fun ⟨A, x⟩ _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr (Finset.notMem_erase _ _)⟩)
                (fun ⟨A1, x1⟩ _ ⟨A2, x2⟩ _ heq => by
                  have h1 : x1.1 = x2.1 := by simpa using congrArg Sigma.snd heq
                  have h2 : A1.1.erase x1.1 = A2.1.erase x2.1 := by
                    simpa using congrArg (fun q : Σ B : FerroSpinGap.HSec l p, X l => q.1.1) heq
                  have hA : A1 = A2 := Subtype.ext (by
                    rw [← Finset.insert_erase x1.2, h2, h1, Finset.insert_erase x2.2])
                  subst hA; congr 1; exact Subtype.ext h1)
                (fun ⟨B, x⟩ hp => by
                  have hxB : x ∉ B.1 := Finset.mem_compl.mp (Finset.mem_sigma.mp hp).2
                  refine ⟨⟨⟨insert x B.1, by rw [Finset.card_insert_of_notMem hxB, B.2]⟩,
                    ⟨x, Finset.mem_insert_self _ _⟩⟩,
                    Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩, ?_⟩
                  apply Sigma.ext
                  · exact Subtype.ext (Finset.erase_insert hxB)
                  · simp)
                (fun _ _ => rfl)
            rw [hl]; exact Finset.sum_congr rfl fun B _ => by rw [Finset.sum_const, nsmul_eq_mul]
          rw [hcnt, Finset.mul_sum]
          refine Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast (Finset.card_le_univ B.1ᶜ).trans_eq (card_X l)
      _ = ((p : ℝ) + 1) * M ^ 2 * secNormSq v := by
          unfold secNormSq; field_simp [(V_real_pos l).ne']
  unfold secNorm
  rw [show Real.sqrt ((p : ℝ) + 1) * M * Real.sqrt (secNormSq v) =
      Real.sqrt (((p : ℝ) + 1) * M ^ 2 * secNormSq v) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hM]]
  exact Real.sqrt_le_sqrt hsq

lemma annSec_norm_le {l p : ℕ} {f : Tor3 → ℂ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M)
    (v : FerroSpinGap.HSec l (p + 1) → ℂ) :
    secNorm (annSec l p f *ᵥ v) ≤ Real.sqrt ((p : ℝ) + 1) * M * secNorm v := by
  have hadj : secInner (annSec l p f *ᵥ v) (annSec l p f *ᵥ v) =
      secInner v (createSec l p f *ᵥ (annSec l p f *ᵥ v)) := by
    have hadj_gen : ∀ (M : Matrix (FerroSpinGap.HSec l (p + 1)) (FerroSpinGap.HSec l p) ℂ),
        secInner (Mᴴ *ᵥ v) (Mᴴ *ᵥ v) = secInner v (M *ᵥ (Mᴴ *ᵥ v)) := fun M => by
      unfold secInner; simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      calc ∑ B : FerroSpinGap.HSec l p,
            star (∑ A : FerroSpinGap.HSec l (p + 1), star (M A B) * v A) *
              ∑ C : FerroSpinGap.HSec l (p + 1), star (M C B) * v C
          = ∑ B : FerroSpinGap.HSec l p, ∑ C : FerroSpinGap.HSec l (p + 1), ∑ A : FerroSpinGap.HSec l (p + 1),
              star (v A) * (M A B * (star (M C B) * v C)) :=
            Finset.sum_congr rfl fun B _ => by
              rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun A _ => by
                rw [star_mul, star_star]; ring
        _ = ∑ B : FerroSpinGap.HSec l p, ∑ A : FerroSpinGap.HSec l (p + 1), ∑ C : FerroSpinGap.HSec l (p + 1),
              star (v A) * (M A B * (star (M C B) * v C)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ A : FerroSpinGap.HSec l (p + 1), ∑ B : FerroSpinGap.HSec l p, ∑ C : FerroSpinGap.HSec l (p + 1),
              star (v A) * (M A B * (star (M C B) * v C)) :=
            Finset.sum_comm
        _ = ∑ A : FerroSpinGap.HSec l (p + 1), star (v A) *
              ∑ B : FerroSpinGap.HSec l p, M A B * ∑ C : FerroSpinGap.HSec l (p + 1), star (M C B) * v C :=
            Finset.sum_congr rfl fun A _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun B _ => by rw [Finset.mul_sum, Finset.mul_sum]
    exact hadj_gen (createSec l p f)
  have hsq : secNorm (annSec l p f *ᵥ v) ^ 2 ≤
      secNorm v * (Real.sqrt ((p : ℝ) + 1) * M * secNorm (annSec l p f *ᵥ v)) := by
    have hre : secNorm (annSec l p f *ᵥ v) ^ 2 = (secInner (annSec l p f *ᵥ v) (annSec l p f *ᵥ v)).re := by
      rw [secNorm_sq]; unfold secNormSq secInner
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun B _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre, hadj]
    exact (Complex.re_le_norm _).trans ((secInner_norm_le _ _).trans
      (mul_le_mul_of_nonneg_left (createSec_norm_le hM hf _) (secNorm_nonneg v)))
  by_cases hz : secNorm (annSec l p f *ᵥ v) = 0
  · rw [hz]; exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) (secNorm_nonneg _)
  · have hpos : 0 < secNorm (annSec l p f *ᵥ v) := lt_of_le_of_ne (secNorm_nonneg _) (Ne.symm hz)
    nlinarith

lemma densSec_norm_le {l p : ℕ} {f : Tor3 → ℂ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M)
    (v : FerroSpinGap.HSec l p → ℂ) :
    secNorm (densSec l p f *ᵥ v) ≤ (p : ℝ) * M * secNorm v := by
  have hsq : secNormSq (densSec l p f *ᵥ v) ≤ ((p : ℝ) * M) ^ 2 * secNormSq v := by
    unfold secNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun A _ => ?_
    have happ : (densSec l p f *ᵥ v) A = (∑ x ∈ A.1, f (sample x)) * v A := by
      simp [Matrix.mulVec, dotProduct, densSec]
    rw [happ, norm_mul, mul_pow]
    have hbd : ‖∑ x ∈ A.1, f (sample x)‖ ≤ (p : ℝ) * M :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hf _).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, A.2]))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (sq_nonneg _)
  unfold secNorm
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (p : ℝ) * M), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

lemma topSec_norm_le {l p : ℕ} (hp : 2 * p ≤ V l) (v : FerroSpinGap.HSec l p → ℂ) :
    secNorm (topSec l p *ᵥ v) ≤ secNorm v := by
  have hreal : ∀ u : FerroSpinGap.HSec l p → ℝ,
      ∑ A : FerroSpinGap.HSec l p, (topMat l p *ᵥ u) A ^ 2 ≤ ∑ A : FerroSpinGap.HSec l p, u A ^ 2 :=
    fun u => by
      let ue := FerroSpinGap.toEuc l p u
      let pe := FerroSpinGap.toEuc l p (topMat l p *ᵥ u)
      have hp_mem : pe ∈ FerroSpinGap.KEuc l p := ⟨topMat l p *ᵥ u, topMat_mulVec_mem_KSub hp u, rfl⟩
      have hfix : topMat l p *ᵥ (topMat l p *ᵥ u) = topMat l p *ᵥ u :=
        topMat_mulVec_of_mem_KSub hp _ (topMat_mulVec_mem_KSub hp u)
      have hinner : inner ℝ pe (ue - pe) = 0 := by
        rw [inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, pe, ue, FerroSpinGap.toEuc_ofLp]
        have hdot : dotProduct (topMat l p *ᵥ u) u = dotProduct (topMat l p *ᵥ u) (topMat l p *ᵥ u) := by
          have ht : (topMat l p)ᵀ = topMat l p := by
            ext A B; exact congrFun (congrFun (topMat_isHermitian l p) A) B
          calc dotProduct (topMat l p *ᵥ u) u
              = dotProduct (topMat l p *ᵥ (topMat l p *ᵥ u)) u := by rw [hfix]
            _ = dotProduct (topMat l p *ᵥ u) ((topMat l p)ᵀ *ᵥ u) := by
                simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
            _ = dotProduct (topMat l p *ᵥ u) (topMat l p *ᵥ u) := by rw [ht]
        rw [dotProduct_comm] at hdot; linarith
      have hpyth : ‖ue‖ ^ 2 = ‖pe‖ ^ 2 + ‖ue - pe‖ ^ 2 := by
        have : ue = pe + (ue - pe) := by abel
        conv_lhs => rw [this]
        rw [norm_add_sq_real, hinner]; ring
      have hn : ∀ g : FerroSpinGap.HSec l p → ℝ, ‖FerroSpinGap.toEuc l p g‖ ^ 2 = ∑ A, g A ^ 2 :=
        fun g => by rw [FerroSpinGap.euc_norm_sq_eq_dot]; simp [dotProduct, sq]
      rw [← hn (topMat l p *ᵥ u), ← hn u]
      linarith [sq_nonneg ‖ue - pe‖]
  unfold secNorm; refine Real.sqrt_le_sqrt ?_
  unfold secNormSq
  have hsp : ∀ w : FerroSpinGap.HSec l p → ℂ,
      ∑ A, ‖w A‖ ^ 2 = (∑ A, (w A).re ^ 2) + ∑ A, (w A).im ^ 2 := fun w => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun A _ => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hsp (topSec l p *ᵥ v), hsp v]
  have hre : (fun A => ((topSec l p *ᵥ v) A).re) = topMat l p *ᵥ (fun B => (v B).re) := by
    funext A; simp [Matrix.mulVec, dotProduct, topSec, Complex.re_sum]
  have him : (fun A => ((topSec l p *ᵥ v) A).im) = topMat l p *ᵥ (fun B => (v B).im) := by
    funext A; simp [Matrix.mulVec, dotProduct, topSec, Complex.im_sum]
  change (∑ A, ((fun A => ((topSec l p *ᵥ v) A).re) A) ^ 2) + ∑ A, ((fun A => ((topSec l p *ᵥ v) A).im) A) ^ 2 ≤ _
  rw [hre, him]
  exact add_le_add (hreal _) (hreal _)

/-! ### Exact & asymptotic action of `topMat` and `create/ann/dens` on `psi l α` -/

lemma topSec_psi_eq_zero_of_zero_pos {l p : ℕ} (hp : 2 * p ≤ V l) (α : O) (hα : number α = p)
    (h0 : 1 ≤ α 0) (_hl : ∀ k ∈ α.support, ∀ i : Fin 3, (k i).natAbs < l + 3) :
    topSec l p *ᵥ psi l α hα = 0 := by
  cases p with
  | zero =>
    have := Finset.single_le_sum (fun m _ => Nat.zero_le (α m))
      (Finsupp.mem_support_iff.mpr (by omega : α 0 ≠ 0))
    change α 0 ≤ number α at this; omega
  | succ q =>
    -- Factor `psi α = √(α 0)⁻¹ * createSec (1) *ᵥ psi (α - single 0 1)` (`= Sm`!).
    let β : O := α - Finsupp.single 0 1
    have hβ : number β = q := by
      have : α = β + Finsupp.single 0 1 := by
        ext m; by_cases hm : m = 0 <;> simp [β, hm]; omega
      have h1 := congrArg number this
      rw [number_add, number_single] at h1; omega
    have hrel : psi l α hα = ((Real.sqrt (α 0 : ℝ))⁻¹ : ℂ) • (createSec l q (fun _ => 1) *ᵥ psi l β hβ) := by
      funext A; simp only [Pi.smul_apply, smul_eq_mul, createSec_mulVec_apply, one_mul]
      unfold psi
      have hfac : occFact α = α 0 * occFact β := by
        have ha : α = β + Finsupp.single 0 1 := by
          ext m; by_cases hm : m = 0 <;> simp [β, hm]; omega
        rw [ha]; unfold occFact Finsupp.prod
        have hsup : (β + Finsupp.single 0 1).support = insert 0 β.support := by
          ext m; by_cases hm : m = 0 <;> simp [hm, Finsupp.mem_support_iff]
        rw [hsup]
        by_cases h0s : (0 : K) ∈ β.support
        · rw [Finset.insert_eq_of_mem h0s, ← Finset.mul_prod_erase β.support _ h0s,
            ← Finset.mul_prod_erase β.support (fun k => (β k).factorial) h0s]
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
          have hrest : ∏ x ∈ β.support.erase 0, (β x + (Finsupp.single (0 : K) 1 : O) x).factorial =
              ∏ x ∈ β.support.erase 0, (β x).factorial :=
            Finset.prod_congr rfl fun x hx => by
              rw [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hx).1, add_zero]
          rw [hrest]; ring
        · rw [Finset.prod_insert h0s]
          have hb0 : β 0 = 0 := Finsupp.notMem_support_iff.mp h0s
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hb0, zero_add, Nat.factorial_one, one_mul]
          have hrest : ∏ x ∈ β.support, (β x + (Finsupp.single (0 : K) 1 : O) x).factorial =
              ∏ x ∈ β.support, (β x).factorial :=
            Finset.prod_congr rfl fun x hx => by
              have hne : x ≠ 0 := fun h => h0s (h ▸ hx)
              rw [Finsupp.single_eq_of_ne hne, add_zero]
          rw [hrest]
      have hsc : ((Real.sqrt (α 0 : ℝ))⁻¹ : ℂ) * ((Real.sqrt (V l : ℝ) : ℂ)⁻¹ *
          (Real.sqrt ((V l : ℝ) ^ q * (occFact β : ℝ)) : ℂ)⁻¹) =
          (Real.sqrt ((V l : ℝ) ^ (q + 1) * (occFact α : ℝ)) : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
        congr 1; rw [← mul_inv, ← mul_inv]; congr 1
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; rw [hfac, pow_succ]; push_cast; ring
      rw [← hsc, mul_assoc, mul_assoc]
      have hpull_eq :
          ∑ x ∈ A.1.attach,
            (Real.sqrt ((V l : ℝ) ^ q * (occFact β : ℝ)) : ℂ)⁻¹ *
              ∑ y : {y : Fin q → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase x.1},
                ∏ s : Fin q, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple β (s.cast hβ.symm) i : ℝ) * sample (y.1 s) i : ℝ) : ℂ)) =
          (Real.sqrt ((V l : ℝ) ^ q * (occFact β : ℝ)) : ℂ)⁻¹ *
            ∑ x ∈ A.1.attach,
              ∑ y : {y : Fin q → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase x.1},
                ∏ s : Fin q, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple β (s.cast hβ.symm) i : ℝ) * sample (y.1 s) i : ℝ) : ℂ)) :=
        (Finset.mul_sum _ _ _).symm
      rw [hpull_eq]
      congr 1; congr 1; congr 1
      -- Pick a slot `r₀` with `occTuple α r₀ = 0`, bijection `(x, y) ↔ z ∈ enum A`!
      have hex0 : ∃ r0 : Fin (number α), occTuple α r0 = 0 := by
        have hpos : 0 < (Finset.univ.filter fun r => occTuple α r = 0).card := by rw [occTuple_count]; omega
        obtain ⟨r0, hr0⟩ := Finset.card_pos.mp hpos
        exact ⟨r0, (Finset.mem_filter.mp hr0).2⟩
      obtain ⟨r0, hr0⟩ := hex0
      let r0' : Fin (q + 1) := r0.cast hα
      have hmiss : ∀ s : Fin q, occTuple α ((r0'.succAbove s).cast hα.symm) = occTuple β (s.cast hβ.symm) ∨ True :=
        fun _ => Or.inr trivial
      -- Actually the multisets match, so there is a bijection `e : Fin q ≃ Fin (q+1) \ {r0'}` matching `occTuple`!
      have hmatch_tup : ∃ f : Fin q → Fin (q + 1), Function.Injective f ∧ (∀ s, f s ≠ r0') ∧
          ∀ s, occTuple α ((f s).cast hα.symm) = occTuple β (s.cast hβ.symm) := by
        have hcnt : ∀ m : K, (Finset.univ.filter fun r : {r : Fin (q + 1) // r ≠ r0'} =>
            occTuple α (r.1.cast hα.symm) = m).card =
            (Finset.univ.filter fun s : Fin q => occTuple β (s.cast hβ.symm) = m).card := fun m => by
          have hl : (Finset.univ.filter fun r : {r : Fin (q + 1) // r ≠ r0'} =>
              occTuple α (r.1.cast hα.symm) = m).card =
              ((Finset.univ.filter fun r : Fin (number α) => occTuple α r = m).erase r0).card :=
            Finset.card_bij (fun r _ => r.1.cast hα.symm)
              (fun r hr => Finset.mem_erase.mpr ⟨fun he => r.2 (Fin.ext (by simpa [r0'] using congrArg Fin.val he)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩⟩)
              (fun _ _ _ _ h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h)))
              (fun r hr => ⟨⟨r.cast hα, fun he => (Finset.mem_erase.mp hr).1 (Fin.ext (by simpa [r0'] using congrArg Fin.val he))⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2⟩, by ext; simp⟩)
          have hr : (Finset.univ.filter fun s : Fin q => occTuple β (s.cast hβ.symm) = m).card = β m := by
            rw [← occTuple_count β m]
            exact Finset.card_bij (fun s _ => s.cast hβ.symm)
              (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun s hs => ⟨s.cast hβ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, by ext; simp⟩)
          rw [hl, hr]
          by_cases hm : m = 0
          · subst hm
            have hmem0 : r0 ∈ Finset.univ.filter (fun r : Fin (number α) => occTuple α r = 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩
            rw [Finset.card_erase_of_mem hmem0, occTuple_count α 0]
            simp only [β, Finsupp.tsub_apply, Finsupp.single_eq_same]
          · have hnot0 : r0 ∉ Finset.univ.filter (fun r : Fin (number α) => occTuple α r = m) := by
              simp [Ne.symm hm, hr0]
            rw [Finset.erase_eq_of_notMem hnot0, occTuple_count α m]
            simp only [β, Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hm), Nat.sub_zero]
        have heq_m : ∀ m : K, Nonempty ({s : Fin q // occTuple β (s.cast hβ.symm) = m} ≃
            {r : {r : Fin (q + 1) // r ≠ r0'} // occTuple α (r.1.cast hα.symm) = m}) := fun m =>
          ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hcnt m])⟩
        let em : ∀ m : K, {s : Fin q // occTuple β (s.cast hβ.symm) = m} ≃
            {r : {r : Fin (q + 1) // r ≠ r0'} // occTuple α (r.1.cast hα.symm) = m} :=
          fun m => Classical.choice (heq_m m)
        refine ⟨fun s => (em (occTuple β (s.cast hβ.symm)) ⟨s, rfl⟩).1.1, ?_, ?_, ?_⟩
        · intro s1 s2 heq
          have hm : occTuple β (s1.cast hβ.symm) = occTuple β (s2.cast hβ.symm) := by
            have h1 := (em (occTuple β (s1.cast hβ.symm)) ⟨s1, rfl⟩).2
            have h2 := (em (occTuple β (s2.cast hβ.symm)) ⟨s2, rfl⟩).2
            rw [← h1, ← h2]
            exact congrArg (fun r => occTuple α (r.cast hα.symm)) heq
          have hsub_gen : ∀ (k1 k2 : K), k1 = k2 →
              ∀ (u1 : {s : Fin q // occTuple β (s.cast hβ.symm) = k1})
                (u2 : {s : Fin q // occTuple β (s.cast hβ.symm) = k2}),
              (em k1 u1).1.1 = (em k2 u2).1.1 → u1.1 = u2.1 := by
            rintro k _ rfl u1 u2 he
            exact congrArg Subtype.val ((em k).injective (Subtype.ext (Subtype.ext he)))
          exact hsub_gen _ _ hm ⟨s1, rfl⟩ ⟨s2, rfl⟩ heq
        · intro s; exact (em (occTuple β (s.cast hβ.symm)) ⟨s, rfl⟩).1.2
        · intro s; exact (em (occTuple β (s.cast hβ.symm)) ⟨s, rfl⟩).2
      obtain ⟨f, hfi, hfne, hfeq⟩ := hmatch_tup
      have hsub : Finset.univ.image f = Finset.univ.erase r0' :=
        Finset.eq_of_subset_of_card_le
          (fun w hw => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw; exact Finset.mem_erase.mpr ⟨hfne s, Finset.mem_univ _⟩)
          (by rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
      have hmem_of_eq : ∀ {γ : Type _} {s t : Finset γ} {a : γ}, s = t → a ∈ s → a ∈ t := by
        rintro _ _ _ _ rfl h; exact h
      have hsig_mk_eq : ∀ (a1 a2 : {u // u ∈ A.1})
          (y1 : {y : Fin q → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase a1.1})
          (y2 : {y : Fin q → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase a2.1}),
          a1.1 = a2.1 → (∀ s, y1.1 s = y2.1 s) →
          (⟨a1, y1⟩ : Σ u : {u // u ∈ A.1}, {y : Fin q → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase u.1}) = ⟨a2, y2⟩ := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ y1 y2 hab hys; subst hab
        simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]; exact Subtype.ext (funext hys)
      rw [Finset.sum_sigma']
      refine Finset.sum_bij
        (fun z _ =>
          (⟨⟨z.1 r0', hmem_of_eq z.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩,
            ⟨fun s => z.1 (f s), fun s1 s2 h => hfi (z.2.1 h), by
              ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]; constructor
              · rintro ⟨s, rfl⟩
                exact ⟨fun h => hfne s (z.2.1 h), hmem_of_eq z.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
              · rintro ⟨hne, hu⟩
                obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hmem_of_eq z.2.2.symm hu)
                have hrne : r ≠ r0' := fun h => hne (by rw [h])
                obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hmem_of_eq hsub.symm (Finset.mem_erase.mpr ⟨hrne, Finset.mem_univ _⟩))
                exact ⟨s, by rw [hs]⟩⟩⟩ :
            Σ x : {x // x ∈ A.1}, {y : Fin q → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase x.1}))
        (fun _ _ => Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩)
        (fun z1 _ z2 _ heq => Subtype.ext (funext fun r => by
          have h0e : z1.1 r0' = z2.1 r0' := congrArg (fun p => p.1.1) heq
          by_cases h : r = r0'
          · rwa [h]
          · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (hmem_of_eq hsub.symm (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩))
            have h1 : ∀ (a1 a2 : {x // x ∈ A.1}) (y1 : {y : Fin q → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase a1.1})
                (y2 : {y : Fin q → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase a2.1}),
                (⟨a1, y1⟩ : Σ x : {x // x ∈ A.1}, {y : Fin q → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase x.1}) = ⟨a2, y2⟩ →
                y1.1 s = y2.1 s := by rintro a _ y1 y2 hh; cases hh; rfl
            exact h1 _ _ _ _ heq))
        (fun ⟨⟨x, hxA⟩, y⟩ _ => by
          let g_inv : {r : Fin (q + 1) // r ≠ r0'} → Fin q := fun r =>
            Classical.choose (Finset.mem_image.mp (hmem_of_eq hsub.symm (Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)))
          have hg_spec : ∀ r : {r : Fin (q + 1) // r ≠ r0'}, f (g_inv r) = r.1 := fun r =>
            (Classical.choose_spec (Finset.mem_image.mp (hmem_of_eq hsub.symm (Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)))).2
          let z : Fin (q + 1) → X l := fun r => if hr : r = r0' then x else y.1 (g_inv ⟨r, hr⟩)
          have hzi : Function.Injective z := fun r1 r2 he => by
            by_cases h1 : r1 = r0' <;> by_cases h2 : r2 = r0'
            · rw [h1, h2]
            · exfalso; simp only [z, dite_eq_left h1, dite_eq_right h2] at he
              have hm : y.1 (g_inv ⟨r2, h2⟩) ∈ A.1.erase x := hmem_of_eq y.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              rw [← he] at hm; exact (Finset.mem_erase.mp hm).1 rfl
            · exfalso; simp only [z, dite_eq_right h1, dite_eq_left h2] at he
              have hm : y.1 (g_inv ⟨r1, h1⟩) ∈ A.1.erase x := hmem_of_eq y.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              rw [he] at hm; exact (Finset.mem_erase.mp hm).1 rfl
            · simp only [z, dite_eq_right h1, dite_eq_right h2] at he
              have := congrArg f (y.2.1 he)
              rwa [hg_spec, hg_spec] at this
          have hzm : Finset.univ.image z = A.1 := by
            ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
            · rintro ⟨r, rfl⟩
              by_cases h : r = r0'
              · simp only [z, dite_eq_left h]; exact hxA
              · simp only [z, dite_eq_right h]
                have hm : y.1 (g_inv ⟨r, h⟩) ∈ A.1.erase x := hmem_of_eq y.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
                exact (Finset.mem_erase.mp hm).2
            · intro hu
              by_cases hux : u = x
              · exact ⟨r0', by simp only [z, dite_eq_left rfl, hux]⟩
              · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hmem_of_eq y.2.2.symm (Finset.mem_erase.mpr ⟨hux, hu⟩))
                exact ⟨f s, by simp only [z, dite_eq_right (hfne s)]; rw [hfi (hg_spec ⟨f s, hfne s⟩), hs]⟩
          refine ⟨⟨z, hzi, hzm⟩, Finset.mem_univ _, hsig_mk_eq _ _ _ _ (dite_eq_left rfl) fun s => ?_⟩
          dsimp only [z]; rw [dite_eq_right (hfne s), hfi (hg_spec ⟨f s, hfne s⟩)])
        (fun z _ => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0')]
          have hr0v : occTuple α (r0'.cast hα.symm) = 0 := by
            rw [show r0'.cast hα.symm = r0 by ext; rfl]; exact hr0
          rw [hr0v]; simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
            Complex.ofReal_zero, Complex.exp_zero, one_mul]
          have hsub : Finset.univ.image f = Finset.univ.erase r0' :=
            Finset.eq_of_subset_of_card_le
              (fun w hw => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw; exact Finset.mem_erase.mpr ⟨hfne s, Finset.mem_univ _⟩)
              (by rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
          rw [← hsub, Finset.prod_image (fun s1 _ s2 _ h => hfi h)]
          exact Finset.prod_congr rfl fun s _ => by rw [hfeq s])
    rw [hrel]
    -- `topMat *ᵥ (Sm φ) = 0` because `topMat` is symmetric and `Sp *ᵥ (topMat *ᵥ u) = 0`!
    have htop_Sm : ∀ φ : FerroSpinGap.HSec l q → ℝ,
        topMat l (q + 1) *ᵥ (FerroSpinGap.Sm l q φ) = 0 := fun φ => by
      have hdot_zero : ∀ u : FerroSpinGap.HSec l (q + 1) → ℝ,
          dotProduct u (topMat l (q + 1) *ᵥ FerroSpinGap.Sm l q φ) = 0 := fun u => by
        calc dotProduct u (topMat l (q + 1) *ᵥ FerroSpinGap.Sm l q φ)
            = dotProduct (topMat l (q + 1) *ᵥ u) (FerroSpinGap.Sm l q φ) := by
                simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by
                  have hsym : topMat l (q + 1) B A = topMat l (q + 1) A B := by
                    have h := congrFun (congrFun (topMat_isHermitian l (q + 1)) B) A
                    simpa [Matrix.conjTranspose_apply] using h.symm
                  rw [hsym]; ring
          _ = dotProduct (FerroSpinGap.Sp l q (topMat l (q + 1) *ᵥ u)) φ := by
                have hadj := FerroSpinGap.Sp_Sm_adjoint l q (topMat l (q + 1) *ᵥ u) φ
                simpa [dotProduct] using hadj.symm
          _ = 0 := by
                have hker : FerroSpinGap.Sp l q (topMat l (q + 1) *ᵥ u) = 0 :=
                  topMat_mulVec_mem_KSub hp u
                rw [hker]; simp
      have h0 := hdot_zero (topMat l (q + 1) *ᵥ FerroSpinGap.Sm l q φ)
      ext A
      have hnn : ∀ B ∈ Finset.univ, 0 ≤ (topMat l (q + 1) *ᵥ FerroSpinGap.Sm l q φ) B ^ 2 :=
        fun _ _ => sq_nonneg _
      have hs : ∑ B : FerroSpinGap.HSec l (q + 1), (topMat l (q + 1) *ᵥ FerroSpinGap.Sm l q φ) B ^ 2 = 0 := by
        simpa [dotProduct, sq] using h0
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs A (Finset.mem_univ A))
    have hsm_def : ∀ (g : FerroSpinGap.HSec l q → ℝ) (B : FerroSpinGap.HSec l (q + 1)),
        (∑ x ∈ B.1.attach, g ⟨B.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, B.2]; omega⟩) =
        FerroSpinGap.Sm l q g B := fun g B => by
      unfold FerroSpinGap.Sm; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_bij (fun x _ => ⟨x.1, x.2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
        (fun x _ => ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ => rfl)
    funext A; simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, topSec]
    calc ∑ B : FerroSpinGap.HSec l (q + 1), (topMat l (q + 1) A B : ℂ) *
            (((Real.sqrt (α 0 : ℝ))⁻¹ : ℂ) * (createSec l q (fun _ => 1) *ᵥ psi l β hβ) B)
        = (((Real.sqrt (α 0 : ℝ))⁻¹ : ℂ) * (Real.sqrt (V l : ℝ) : ℂ)⁻¹) *
            ∑ B : FerroSpinGap.HSec l (q + 1), (topMat l (q + 1) A B : ℂ) *
              ∑ x ∈ B.1.attach, psi l β hβ ⟨B.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, B.2]; omega⟩ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => ?_
          rw [createSec_mulVec_apply]; simp only [one_mul]; ring
      _ = 0 := by
          refine mul_eq_zero_of_right _ (Complex.ext ?_ ?_)
          · simp only [Complex.zero_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]
            have h1 := congrFun (htop_Sm fun C => (psi l β hβ C).re) A
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
            rw [← h1]; refine Finset.sum_congr rfl fun B _ => congrArg (topMat l (q + 1) A B * ·) ?_
            rw [← hsm_def]
          · simp only [Complex.zero_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero]
            have h1 := congrFun (htop_Sm fun C => (psi l β hβ C).im) A
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
            rw [← h1]; refine Finset.sum_congr rfl fun B _ => congrArg (topMat l (q + 1) A B * ·) ?_
            rw [← hsm_def]

/-! ### Exact and asymptotic action of Fourier modes `eMode m` -/

def eMode (m : K) : Tor3 → ℂ := fun x =>
  Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (m i : ℝ) * x i : ℝ) : ℂ))

lemma norm_eMode (m : K) (x : Tor3) : ‖eMode m x‖ = 1 := by
  unfold eMode; rw [Complex.norm_exp]; simp

lemma occFact_add_single (α : O) (m : K) :
    occFact (α + Finsupp.single m 1) = (α m + 1) * occFact α := by
  unfold occFact Finsupp.prod
  have hsup : (α + Finsupp.single m 1).support = insert m α.support := by
    ext k; by_cases hk : k = m <;> simp [hk, Finsupp.mem_support_iff]
  rw [hsup]
  by_cases hms : m ∈ α.support
  · rw [Finset.insert_eq_of_mem hms, ← Finset.mul_prod_erase α.support _ hms,
      ← Finset.mul_prod_erase α.support (fun k => (α k).factorial) hms]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
    have hrest : ∏ x ∈ α.support.erase m, (α x + (Finsupp.single m 1 : O) x).factorial =
        ∏ x ∈ α.support.erase m, (α x).factorial :=
      Finset.prod_congr rfl fun x hx => by
        rw [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hx).1, add_zero]
    rw [hrest]; ring
  · rw [Finset.prod_insert hms]
    have hm0 : α m = 0 := Finsupp.notMem_support_iff.mp hms
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, hm0, zero_add, Nat.factorial_one, one_mul]
    have hrest : ∏ x ∈ α.support, (α x + (Finsupp.single m 1 : O) x).factorial =
        ∏ x ∈ α.support, (α x).factorial :=
      Finset.prod_congr rfl fun x hx => by
        rw [Finsupp.single_eq_of_ne (fun h : x = m => hms (h ▸ hx)), add_zero]
    rw [hrest]

lemma exists_match_add_single {α β : O} {p : ℕ} {m : K}
    (hβ_eq : β = α + Finsupp.single m 1) (hα : number α = p) (hβ : number β = p + 1) :
    ∃ (r0 : Fin (p + 1)) (f : Fin p → Fin (p + 1)),
      occTuple β (r0.cast hβ.symm) = m ∧
      Function.Injective f ∧ (∀ s, f s ≠ r0) ∧
      ∀ s, occTuple β ((f s).cast hβ.symm) = occTuple α (s.cast hα.symm) := by
  have hpos : 0 < (Finset.univ.filter fun r => occTuple β r = m).card := by
    rw [occTuple_count, hβ_eq]; simp
  obtain ⟨r0', hr0'⟩ := Finset.card_pos.mp hpos
  let r0 : Fin (p + 1) := r0'.cast hβ
  have hr0m : occTuple β (r0.cast hβ.symm) = m := by
    rw [show r0.cast hβ.symm = r0' by ext; rfl]; exact (Finset.mem_filter.mp hr0').2
  have hcnt : ∀ k : K, (Finset.univ.filter fun r : {r : Fin (p + 1) // r ≠ r0} =>
      occTuple β (r.1.cast hβ.symm) = k).card =
      (Finset.univ.filter fun s : Fin p => occTuple α (s.cast hα.symm) = k).card := fun k => by
    have hl : (Finset.univ.filter fun r : {r : Fin (p + 1) // r ≠ r0} =>
        occTuple β (r.1.cast hβ.symm) = k).card =
        ((Finset.univ.filter fun r : Fin (number β) => occTuple β r = k).erase r0').card :=
      Finset.card_bij (fun r _ => r.1.cast hβ.symm)
        (fun r hr => Finset.mem_erase.mpr ⟨fun he => r.2 (Fin.ext (by simpa [r0] using congrArg Fin.val he)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩⟩)
        (fun _ _ _ _ h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h)))
        (fun r hr => ⟨⟨r.cast hβ, fun he => (Finset.mem_erase.mp hr).1 (Fin.ext (by simpa [r0] using congrArg Fin.val he))⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2⟩, by ext; simp⟩)
    have hr : (Finset.univ.filter fun s : Fin p => occTuple α (s.cast hα.symm) = k).card = α k := by
      rw [← occTuple_count α k]
      exact Finset.card_bij (fun s _ => s.cast hα.symm)
        (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun s hs => ⟨s.cast hα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, by ext; simp⟩)
    rw [hl, hr]
    by_cases hk : k = m
    · subst hk
      have hmem : r0' ∈ Finset.univ.filter (fun r : Fin (number β) => occTuple β r = k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr0').2⟩
      rw [Finset.card_erase_of_mem hmem, occTuple_count, hβ_eq]; simp
    · have hnot : r0' ∉ Finset.univ.filter (fun r : Fin (number β) => occTuple β r = k) := by
        simp [Ne.symm hk, (Finset.mem_filter.mp hr0').2]
      rw [Finset.erase_eq_of_notMem hnot, occTuple_count, hβ_eq]; simp [hk]
  let em : ∀ k : K, {s : Fin p // occTuple α (s.cast hα.symm) = k} ≃
      {r : {r : Fin (p + 1) // r ≠ r0} // occTuple β (r.1.cast hβ.symm) = k} :=
    fun k => Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hcnt k])
  refine ⟨r0, fun s => (em (occTuple α (s.cast hα.symm)) ⟨s, rfl⟩).1.1, hr0m, ?_,
    fun s => (em (occTuple α (s.cast hα.symm)) ⟨s, rfl⟩).1.2,
    fun s => (em (occTuple α (s.cast hα.symm)) ⟨s, rfl⟩).2⟩
  intro s1 s2 heq
  have hk : occTuple α (s1.cast hα.symm) = occTuple α (s2.cast hα.symm) := by
    have h1 := (em (occTuple α (s1.cast hα.symm)) ⟨s1, rfl⟩).2
    have h2 := (em (occTuple α (s2.cast hα.symm)) ⟨s2, rfl⟩).2
    rw [← h1, ← h2]
    exact congrArg (fun r => occTuple β (r.cast hβ.symm)) heq
  have hsub_gen : ∀ (k1 k2 : K), k1 = k2 → ∀ (u1 : {s : Fin p // occTuple α (s.cast hα.symm) = k1})
      (u2 : {s : Fin p // occTuple α (s.cast hα.symm) = k2}),
      (em k1 u1).1.1 = (em k2 u2).1.1 → u1.1 = u2.1 := by
    rintro k _ rfl u1 u2 he
    exact congrArg Subtype.val ((em k).injective (Subtype.ext (Subtype.ext he)))
  exact hsub_gen _ _ hk ⟨s1, rfl⟩ ⟨s2, rfl⟩ heq

lemma createSec_eMode_psi (l : ℕ) {p : ℕ} (α : O) (hα : number α = p) (m : K) :
    createSec l p (eMode m) *ᵥ psi l α hα =
      (Real.sqrt ((α m : ℝ) + 1) : ℂ) •
        psi l (α + Finsupp.single m 1) (by rw [number_add, number_single, hα]) := by
  let β : O := α + Finsupp.single m 1
  have hβ : number β = p + 1 := by rw [number_add, number_single, hα]
  obtain ⟨r0, f, hr0m, hfi, hfne, hfeq⟩ := exists_match_add_single rfl hα hβ
  have hsub : Finset.univ.image f = Finset.univ.erase r0 :=
    Finset.eq_of_subset_of_card_le
      (fun w hw => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw; exact Finset.mem_erase.mpr ⟨hfne s, Finset.mem_univ _⟩)
      (by rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
  funext A; simp only [createSec_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  unfold psi
  have hsc : (Real.sqrt (V l : ℝ) : ℂ)⁻¹ * (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹ =
      (Real.sqrt ((α m : ℝ) + 1) : ℂ) * (Real.sqrt ((V l : ℝ) ^ (p + 1) * (occFact β : ℝ)) : ℂ)⁻¹ := by
    have hfac : occFact β = (α m + 1) * occFact α := occFact_add_single α m
    have h1 : Real.sqrt ((V l : ℝ) ^ (p + 1) * (occFact β : ℝ)) =
        Real.sqrt ((α m : ℝ) + 1) * (Real.sqrt (V l : ℝ) * Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ))) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; rw [hfac, pow_succ]; push_cast; ring
    have hpos : (Real.sqrt ((α m : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [h1]; push_cast; rw [mul_inv, mul_inv]; field_simp [hpos]
  rw [show (Real.sqrt (V l : ℝ) : ℂ)⁻¹ * ∑ x ∈ A.1.attach, eMode m (sample x.1) *
      ((Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹ *
        ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase x.1},
          ∏ s : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α (s.cast hα.symm) i : ℝ) * sample (y.1 s) i : ℝ) : ℂ))) =
      ((Real.sqrt (V l : ℝ) : ℂ)⁻¹ * (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹) *
        ∑ x ∈ A.1.attach, eMode m (sample x.1) *
          ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase x.1},
            ∏ s : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α (s.cast hα.symm) i : ℝ) * sample (y.1 s) i : ℝ) : ℂ)) by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
    hsc, mul_assoc]
  congr 1
  simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
  symm
  have hmem_of_eq : ∀ {γ : Type _} {s t : Finset γ} {a : γ}, s = t → a ∈ s → a ∈ t := by
    rintro _ _ _ _ rfl h; exact h
  have hsig_mk_eq : ∀ (a1 a2 : {u // u ∈ A.1})
      (y1 : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase a1.1})
      (y2 : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase a2.1}),
      a1.1 = a2.1 → (∀ s, y1.1 s = y2.1 s) →
      (⟨a1, y1⟩ : Σ u : {u // u ∈ A.1}, {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase u.1}) = ⟨a2, y2⟩ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ y1 y2 hab hys; subst hab
    simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]; exact Subtype.ext (funext hys)
  refine Finset.sum_bij
    (fun z _ =>
      (⟨⟨z.1 r0, hmem_of_eq z.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩,
        ⟨fun s => z.1 (f s), fun s1 s2 h => hfi (z.2.1 h), by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]; constructor
          · rintro ⟨s, rfl⟩; exact ⟨fun h => hfne s (z.2.1 h), hmem_of_eq z.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
          · rintro ⟨hne, hu⟩
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hmem_of_eq z.2.2.symm hu)
            have hrne : r ≠ r0 := fun h => hne (by rw [h])
            obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hmem_of_eq hsub.symm (Finset.mem_erase.mpr ⟨hrne, Finset.mem_univ _⟩))
            exact ⟨s, by rw [hs]⟩⟩⟩ :
        Σ x : {x // x ∈ A.1}, {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase x.1}))
    (fun _ _ => Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩)
    (fun z1 _ z2 _ heq => Subtype.ext (funext fun r => by
      by_cases h : r = r0
      · rw [h]; exact congrArg (fun p => p.1.1) heq
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (hmem_of_eq hsub.symm (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩))
        have h1 : ∀ (a1 a2 : {x // x ∈ A.1}) (y1 : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase a1.1})
            (y2 : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase a2.1}),
            (⟨a1, y1⟩ : Σ x : {x // x ∈ A.1}, {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = A.1.erase x.1}) = ⟨a2, y2⟩ →
            y1.1 s = y2.1 s := by rintro a _ y1 y2 hh; cases hh; rfl
        exact h1 _ _ _ _ heq))
    (fun ⟨⟨x, hxA⟩, y⟩ _ => by
      let g_inv : {r : Fin (p + 1) // r ≠ r0} → Fin p := fun r =>
        Classical.choose (Finset.mem_image.mp (hmem_of_eq hsub.symm (Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)))
      have hg_spec : ∀ r : {r : Fin (p + 1) // r ≠ r0}, f (g_inv r) = r.1 := fun r =>
        (Classical.choose_spec (Finset.mem_image.mp (hmem_of_eq hsub.symm (Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)))).2
      let z : Fin (p + 1) → X l := fun r => if hr : r = r0 then x else y.1 (g_inv ⟨r, hr⟩)
      have hzi : Function.Injective z := fun r1 r2 he => by
        by_cases h1 : r1 = r0 <;> by_cases h2 : r2 = r0
        · rw [h1, h2]
        · exfalso; simp only [z, dite_eq_left h1, dite_eq_right h2] at he
          have hm : y.1 (g_inv ⟨r2, h2⟩) ∈ A.1.erase x := hmem_of_eq y.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          rw [← he] at hm; exact (Finset.mem_erase.mp hm).1 rfl
        · exfalso; simp only [z, dite_eq_right h1, dite_eq_left h2] at he
          have hm : y.1 (g_inv ⟨r1, h1⟩) ∈ A.1.erase x := hmem_of_eq y.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          rw [he] at hm; exact (Finset.mem_erase.mp hm).1 rfl
        · simp only [z, dite_eq_right h1, dite_eq_right h2] at he
          have := congrArg f (y.2.1 he); rwa [hg_spec, hg_spec] at this
      have hzm : Finset.univ.image z = A.1 := by
        ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
        · rintro ⟨r, rfl⟩
          by_cases h : r = r0
          · simp only [z, dite_eq_left h]; exact hxA
          · simp only [z, dite_eq_right h]
            have hm : y.1 (g_inv ⟨r, h⟩) ∈ A.1.erase x := hmem_of_eq y.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            exact (Finset.mem_erase.mp hm).2
        · intro hu
          by_cases hux : u = x
          · exact ⟨r0, by simp only [z, dite_eq_left rfl, hux]⟩
          · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hmem_of_eq y.2.2.symm (Finset.mem_erase.mpr ⟨hux, hu⟩))
            exact ⟨f s, by simp only [z, dite_eq_right (hfne s)]; rw [hfi (hg_spec ⟨f s, hfne s⟩), hs]⟩
      refine ⟨⟨z, hzi, hzm⟩, Finset.mem_univ _, hsig_mk_eq _ _ _ _ (dite_eq_left rfl) fun s => ?_⟩
      dsimp only [z]; rw [dite_eq_right (hfne s), hfi (hg_spec ⟨f s, hfne s⟩)])
    (fun z _ => by
      dsimp only
      refine congrArg ((Real.sqrt ((V l : ℝ) ^ (p + 1) * (occFact β : ℝ)) : ℂ)⁻¹ * ·) ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
      refine congrArg₂ (· * ·)
        (by unfold eMode; rw [hr0m, Finset.mul_sum])
        (by
          rw [← hsub, Finset.prod_image (fun s1 _ s2 _ h => hfi h)]
          exact Finset.prod_congr rfl fun s _ => by rw [hfeq s]))

lemma annSec_eMode_psi_approx (l : ℕ) {p : ℕ} (α : O) (hα : number α = p + 1) (m : K)
    (hl : ∀ k ∈ α.support, ∀ i : Fin 3, (k i - m i).natAbs < l + 3) :
    secNorm (annSec l p (eMode m) *ᵥ psi l α hα -
      (if hm : α m = 0 then (0 : FerroSpinGap.HSec l p → ℂ)
       else (Real.sqrt (α m : ℝ) : ℂ) •
         psi l (α - Finsupp.single m 1) (by
           have hadd : α = (α - Finsupp.single m 1) + Finsupp.single m 1 := by
             have hpos : 1 ≤ α m := Nat.pos_of_ne_zero hm
             ext k; by_cases hk : k = m <;> simp [hk]; omega
           have := congrArg number hadd; rw [number_add, number_single] at this; omega))) ≤
      ((p : ℝ) + 1) ^ 2 * (p.factorial : ℝ) / (V l : ℝ) := by
  have hnorm_sum : ∀ (B : FerroSpinGap.HSec l p),
      ‖(annSec l p (eMode m) *ᵥ psi l α hα -
        (if hm : α m = 0 then (0 : FerroSpinGap.HSec l p → ℂ)
         else (Real.sqrt (α m : ℝ) : ℂ) •
           psi l (α - Finsupp.single m 1) (by
             have hadd : α = (α - Finsupp.single m 1) + Finsupp.single m 1 := by
               have hpos : 1 ≤ α m := Nat.pos_of_ne_zero hm
               ext k; by_cases hk : k = m <;> simp [hk]; omega
             have := congrArg number hadd; rw [number_add, number_single] at this; omega))) B‖ ≤
      ((p : ℝ) + 1) * (p.factorial : ℝ) * (p : ℝ) / ((V l : ℝ) * Real.sqrt ((V l : ℝ) ^ p)) := by
    intro B
    rw [Pi.sub_apply, annSec_mulVec_apply]
    let Ephase : ∀ (r : Fin (p + 1)), (Fin p → X l) → ℂ := fun r y =>
      ∏ s : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
        (occTuple α ((r.succAbove s).cast hα.symm) i : ℝ) * sample (y s) i : ℝ) : ℂ))
    -- Decompose `∑_{z ∈ enum(insert x B)} E(z)` by the unique `r` with `z r = x`!
    have hsplit : ∀ x ∈ B.1ᶜ.attach,
        star (eMode m (sample x.1)) * psi l α hα ⟨insert x.1 B.1, by
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp x.2), B.2]⟩ =
        (Real.sqrt ((V l : ℝ) ^ (p + 1) * (occFact α : ℝ)) : ℂ)⁻¹ *
          ∑ r : Fin (p + 1),
            Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
              ((occTuple α (r.cast hα.symm) i - m i : ℤ) : ℝ) * sample x.1 i : ℝ) : ℂ)) *
            ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}, Ephase r y.1 :=
      fun x _ => by
        have hxB : x.1 ∉ B.1 := Finset.mem_compl.mp x.2
        unfold psi
        have hpull : ∀ (S : ℂ), star (eMode m (sample x.1)) *
            ((Real.sqrt ((V l : ℝ) ^ (p + 1) * (occFact α : ℝ)) : ℂ)⁻¹ * S) =
            (Real.sqrt ((V l : ℝ) ^ (p + 1) * (occFact α : ℝ)) : ℂ)⁻¹ * (star (eMode m (sample x.1)) * S) :=
          fun _ => by ring
        rw [hpull]
        congr 1
        have hmul : star (eMode m (sample x.1)) * ∑ z : {z : Fin (p + 1) → X l // Function.Injective z ∧ Finset.univ.image z = insert x.1 B.1},
            ∏ r : Fin (p + 1), Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α (r.cast hα.symm) i : ℝ) * sample (z.1 r) i : ℝ) : ℂ)) =
            ∑ z : {z : Fin (p + 1) → X l // Function.Injective z ∧ Finset.univ.image z = insert x.1 B.1},
              star (eMode m (sample x.1)) * ∏ r : Fin (p + 1), Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α (r.cast hα.symm) i : ℝ) * sample (z.1 r) i : ℝ) : ℂ)) :=
          Finset.mul_sum _ _ _
        rw [hmul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
        have hsig_mk : ∀ (a1 a2 : Fin (p + 1))
            (y1 y2 : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}),
            a1 = a2 → (∀ s, y1.1 s = y2.1 s) →
            (⟨a1, y1⟩ : Σ _ : Fin (p + 1), {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}) = ⟨a2, y2⟩ := by
          rintro a _ y1 y2 rfl hy; simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]; exact Subtype.ext (funext hy)
        refine Finset.sum_bij
          (fun z _ =>
            let r := Classical.choose (Finset.mem_image.mp (by rw [z.2.2]; exact Finset.mem_insert_self x.1 B.1))
            ⟨r, ⟨fun s => z.1 (r.succAbove s), fun s1 s2 h => r.succAbove_right_injective (z.2.1 h), by
              have hzrx : z.1 r = x.1 := (Classical.choose_spec (Finset.mem_image.mp (by rw [z.2.2]; exact Finset.mem_insert_self x.1 B.1))).2
              ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
              · rintro ⟨s, rfl⟩
                have hm := Finset.mem_insert.mp (by rw [← z.2.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (r.succAbove s)))
                exact hm.resolve_left fun he => (Fin.succAbove_ne r s) (z.2.1 (he.trans hzrx.symm))
              · intro hu
                obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (by rw [z.2.2]; exact Finset.mem_insert_of_mem hu)
                have hne : t ≠ r := fun he => hxB (by rw [he, hzrx] at ht; exact ht ▸ hu)
                obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hne
                exact ⟨s, ht⟩⟩⟩)
          (fun _ _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
          (fun z1 _ z2 _ heq => Subtype.ext (funext fun t => by
            set r1 := Classical.choose (Finset.mem_image.mp (by rw [z1.2.2]; exact Finset.mem_insert_self x.1 B.1))
            set r2 := Classical.choose (Finset.mem_image.mp (by rw [z2.2.2]; exact Finset.mem_insert_self x.1 B.1))
            have hr : r1 = r2 := congrArg Sigma.fst heq
            have h1x : z1.1 r1 = x.1 := (Classical.choose_spec (Finset.mem_image.mp (by rw [z1.2.2]; exact Finset.mem_insert_self x.1 B.1))).2
            have h2x : z2.1 r2 = x.1 := (Classical.choose_spec (Finset.mem_image.mp (by rw [z2.2.2]; exact Finset.mem_insert_self x.1 B.1))).2
            by_cases ht : t = r1
            · rw [ht, h1x, hr, h2x]
            · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq ht
              have hfun : ∀ (a1 a2 : Fin (p + 1)) (y1 y2 : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}),
                  (⟨a1, y1⟩ : Σ _ : Fin (p + 1), _) = ⟨a2, y2⟩ → y1.1 s = y2.1 s := by
                rintro a _ y1 y2 hh; cases hh; rfl
              have hs := hfun r1 r2 _ _ heq
              exact hs.trans (congrArg z2.1 (by rw [hr]))))
          (fun ⟨r, y⟩ _ => by
            have hmem_of_eq : ∀ {γ : Type _} {s t : Finset γ} {a : γ}, s = t → a ∈ s → a ∈ t := by
              rintro _ _ _ _ rfl h; exact h
            let z : Fin (p + 1) → X l := r.insertNth x.1 y.1
            have hzi : Function.Injective z := fun t1 t2 he => by
              cases t1 using Fin.succAboveCases r with
              | x =>
                cases t2 using Fin.succAboveCases r with
                | x => rfl
                | p s2 =>
                  exfalso; simp only [z, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at he
                  exact hxB (hmem_of_eq y.2.2 (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
              | p s1 =>
                cases t2 using Fin.succAboveCases r with
                | x =>
                  exfalso; simp only [z, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at he
                  exact hxB (hmem_of_eq y.2.2 (he.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                | p s2 =>
                  simp only [z, Fin.insertNth_apply_succAbove] at he; rw [y.2.1 he]
            have hzm : Finset.univ.image z = insert x.1 B.1 := by
              ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]; constructor
              · rintro ⟨t, rfl⟩; cases t using Fin.succAboveCases r with
                | x => left; simp only [z, Fin.insertNth_apply_same]
                | p s => right; simp only [z, Fin.insertNth_apply_succAbove]; exact hmem_of_eq y.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              · rintro (rfl | hu)
                · exact ⟨r, by simp only [z, Fin.insertNth_apply_same]⟩
                · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (hmem_of_eq y.2.2.symm hu)
                  exact ⟨r.succAbove s, by simp only [z, Fin.insertNth_apply_succAbove]⟩
            refine ⟨⟨z, hzi, hzm⟩, Finset.mem_univ _, ?_⟩
            have hch : Classical.choose (Finset.mem_image.mp (by rw [hzm]; exact Finset.mem_insert_self x.1 B.1)) = r := by
              have hspec := (Classical.choose_spec (Finset.mem_image.mp (by rw [hzm]; exact Finset.mem_insert_self x.1 B.1))).2
              exact hzi (by simpa only [z, Fin.insertNth_apply_same] using hspec)
            exact hsig_mk _ _ _ _ hch fun s => by dsimp only [z]; rw [hch, Fin.insertNth_apply_succAbove])
          (fun z _ => by
            have hterm_eq : ∀ (r : Fin (p + 1)), z.1 r = x.1 →
                star (eMode m (sample x.1)) *
                  ∏ t : Fin (p + 1), Complex.exp (Complex.I * ((∑ i : Fin 3, 2 * Real.pi * ((occTuple α (t.cast hα.symm) i : ℝ) * sample (z.1 t) i) : ℝ) : ℂ)) =
                Complex.exp (Complex.I * ((∑ i : Fin 3, 2 * Real.pi * (((occTuple α (r.cast hα.symm) i - m i : ℤ) : ℝ) * sample x.1 i) : ℝ) : ℂ)) *
                  Ephase r (fun s => z.1 (r.succAbove s)) := fun r hzr => by
              rw [Fin.prod_univ_succAbove _ r, hzr, ← mul_assoc]
              refine congrArg₂ (· * ·) ?_ ?_
              · unfold eMode; rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
                congr 1; push_cast; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ => by ring
              · dsimp only [Ephase]; refine Finset.prod_congr rfl fun s _ => ?_
                congr 3; rw [Finset.mul_sum]
            exact hterm_eq _ (Classical.choose_spec (Finset.mem_image.mp (by rw [z.2.2]; exact Finset.mem_insert_self x.1 B.1))).2)
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, Finset.sum_comm]
    -- Factor out `(V * √(V^p * occFact α))⁻¹` and sum over `x ∈ Bᶜ`!
    have hcoeff : (Real.sqrt (V l : ℝ) : ℂ)⁻¹ * (Real.sqrt ((V l : ℝ) ^ (p + 1) * (occFact α : ℝ)) : ℂ)⁻¹ =
        ((V l : ℝ) : ℂ)⁻¹ * (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹ := by
      have h1 : Real.sqrt ((V l : ℝ) ^ (p + 1) * (occFact α : ℝ)) =
          Real.sqrt (V l : ℝ) * Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) := by
        rw [← Real.sqrt_mul (V_real_pos l).le]; congr 1; rw [pow_succ]; ring
      have hsq : (Real.sqrt (V l : ℝ) : ℂ) * (Real.sqrt (V l : ℝ) : ℂ) = ((V l : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (V_real_pos l).le]
      rw [h1, Complex.ofReal_mul, mul_inv, ← mul_assoc, ← mul_inv, hsq]
    rw [← mul_assoc, hcoeff]
    have hsum_x : ∀ r : Fin (p + 1),
        ∑ x ∈ B.1ᶜ, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
          ((occTuple α (r.cast hα.symm) i - m i : ℤ) : ℝ) * sample x i : ℝ) : ℂ)) =
        (if occTuple α (r.cast hα.symm) = m then ((V l : ℝ) : ℂ) else 0) -
        ∑ x ∈ B.1, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
          ((occTuple α (r.cast hα.symm) i - m i : ℤ) : ℝ) * sample x i : ℝ) : ℂ)) := fun r => by
      have hfull := sum_torus_exp l (fun i => occTuple α (r.cast hα.symm) i - m i)
      have hv_ne : ((V l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (V_real_pos l).ne'
      have htot := congrArg (((V l : ℝ) : ℂ) * ·) hfull
      rw [← mul_assoc, mul_inv_cancel₀ hv_ne, one_mul] at htot
      have hiff : (∀ i : Fin 3, (l + 3 : ℤ) ∣ occTuple α (r.cast hα.symm) i - m i) ↔
          occTuple α (r.cast hα.symm) = m := by
        constructor
        · intro hall; funext i; by_contra hne
          have hpos : 0 < (occTuple α (r.cast hα.symm) i - m i).natAbs :=
            Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
          have hle : l + 3 ≤ (occTuple α (r.cast hα.symm) i - m i).natAbs :=
            Nat.le_of_dvd hpos (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr (hall i))
          have hlt : (occTuple α (r.cast hα.symm) i - m i).natAbs < l + 3 :=
            hl _ (occTuple_mem_support α (r.cast hα.symm)) i
          exact absurd hle (not_le.mpr hlt)
        · intro he; rw [he]; intro i; simp
      have htot' : ∑ x : X l, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
          ((occTuple α (r.cast hα.symm) i - m i : ℤ) : ℝ) * sample x i : ℝ) : ℂ)) =
          if occTuple α (r.cast hα.symm) = m then ((V l : ℝ) : ℂ) else 0 := by
        rw [htot]; by_cases h : occTuple α (r.cast hα.symm) = m <;> simp [hiff, h]
      rw [← htot', ← Finset.sum_add_sum_compl B.1]; ring
    rw [show ∑ r : Fin (p + 1), ∑ x ∈ B.1ᶜ.attach,
        Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
          ((occTuple α (r.cast hα.symm) i - m i : ℤ) : ℝ) * sample x.1 i : ℝ) : ℂ)) *
        ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}, Ephase r y.1 =
        ∑ r : Fin (p + 1), ∑ x ∈ B.1ᶜ,
        Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
          ((occTuple α (r.cast hα.symm) i - m i : ℤ) : ℝ) * sample x i : ℝ) : ℂ)) *
        ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}, Ephase r y.1 from
      Finset.sum_congr rfl fun r _ => Finset.sum_attach B.1ᶜ fun x =>
        Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
          ((occTuple α (r.cast hα.symm) i - m i : ℤ) : ℝ) * sample x i : ℝ) : ℂ)) *
        ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}, Ephase r y.1]
    simp_rw [← Finset.sum_mul, hsum_x, sub_mul, Finset.sum_sub_distrib]
    have hmain : ((V l : ℝ) : ℂ)⁻¹ * (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹ *
        ∑ r : Fin (p + 1), (if occTuple α (r.cast hα.symm) = m then ((V l : ℝ) : ℂ) else 0) *
          ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}, Ephase r y.1 =
        (if hm : α m = 0 then (0 : FerroSpinGap.HSec l p → ℂ)
         else (Real.sqrt (α m : ℝ) : ℂ) •
           psi l (α - Finsupp.single m 1) (by
             have hadd : α = (α - Finsupp.single m 1) + Finsupp.single m 1 := by
               have hpos : 1 ≤ α m := Nat.pos_of_ne_zero hm
               ext k; by_cases hk : k = m <;> simp [hk]; omega
             have := congrArg number hadd; rw [number_add, number_single] at this; omega)) B := by
      by_cases hm0 : α m = 0
      · rw [dite_eq_left hm0, Pi.zero_apply]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
        have hne : occTuple α (r.cast hα.symm) ≠ m := fun he => by
          have hpos : 0 < (Finset.univ.filter fun t => occTuple α t = m).card :=
            Finset.card_pos.mpr ⟨r.cast hα.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
          rw [occTuple_count] at hpos; omega
        simp [hne]
      · rw [dite_eq_right hm0, Pi.smul_apply, smul_eq_mul]
        let β : O := α - Finsupp.single m 1
        have hα_eq : α = β + Finsupp.single m 1 := by
          ext k; by_cases hk : k = m <;> simp [β, hk]; omega
        have hβ : number β = p := by
          have := congrArg number hα_eq; rw [number_add, number_single] at this; omega
        -- Every slot `r` with `occTuple α r = m` gives the SAME sum `∑_{y ∈ enum B} E_β(y)`!
        have heach_r : ∀ r : Fin (p + 1), occTuple α (r.cast hα.symm) = m →
            ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}, Ephase r y.1 =
            ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1},
              ∏ s : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
                (occTuple β (s.cast hβ.symm) i : ℝ) * sample (y.1 s) i : ℝ) : ℂ)) := fun r hrm => by
          have hcnt : ∀ k : K, (Finset.univ.filter fun s : Fin p => occTuple α ((r.succAbove s).cast hα.symm) = k).card =
              (Finset.univ.filter fun s : Fin p => occTuple β (s.cast hβ.symm) = k).card := fun k => by
            have hl : (Finset.univ.filter fun s : Fin p => occTuple α ((r.succAbove s).cast hα.symm) = k).card =
                ((Finset.univ.filter fun t : Fin (number α) => occTuple α t = k).erase (r.cast hα.symm)).card :=
              Finset.card_bij (fun s _ => (r.succAbove s).cast hα.symm)
                (fun s hs => Finset.mem_erase.mpr ⟨fun he => Fin.succAbove_ne r s (Fin.ext (by simpa using congrArg Fin.val he)),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩⟩)
                (fun _ _ _ _ h => r.succAbove_right_injective (Fin.ext (by simpa using congrArg Fin.val h)))
                (fun t ht => by
                  have hne : t.cast hα ≠ r := fun he => (Finset.mem_erase.mp ht).1 (Fin.ext (by simpa using congrArg Fin.val he))
                  obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hne
                  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have : (r.succAbove s).cast hα.symm = t := Fin.ext (by simpa using congrArg Fin.val hs)
                    rw [this]; exact (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2⟩,
                    Fin.ext (by simpa using congrArg Fin.val hs)⟩)
            have hr' : (Finset.univ.filter fun s : Fin p => occTuple β (s.cast hβ.symm) = k).card = β k := by
              rw [← occTuple_count β k]
              exact Finset.card_bij (fun s _ => s.cast hβ.symm)
                (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun s hs => ⟨s.cast hβ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, by ext; simp⟩)
            rw [hl, hr']
            by_cases hk : k = m
            · subst hk
              have hmemk : r.cast hα.symm ∈ Finset.univ.filter (fun t : Fin (number α) => occTuple α t = k) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
              rw [Finset.card_erase_of_mem hmemk, occTuple_count α k]
              simp only [β, Finsupp.tsub_apply, Finsupp.single_eq_same]
            · have hnotk : r.cast hα.symm ∉ Finset.univ.filter (fun t : Fin (number α) => occTuple α t = k) := by
                simp [Ne.symm hk, hrm]
              rw [Finset.erase_eq_of_notMem hnotk, occTuple_count α k]
              simp only [β, Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hk), Nat.sub_zero]
          let em : ∀ k : K, {s : Fin p // occTuple β (s.cast hβ.symm) = k} ≃
              {s : Fin p // occTuple α ((r.succAbove s).cast hα.symm) = k} :=
            fun k => Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hcnt k])
          let perm_fun : Fin p → Fin p := fun s => (em (occTuple β (s.cast hβ.symm)) ⟨s, rfl⟩).1
          have hperm_inj : Function.Injective perm_fun := fun s1 s2 heq => by
            have hk : occTuple β (s1.cast hβ.symm) = occTuple β (s2.cast hβ.symm) := by
              have h1 := (em (occTuple β (s1.cast hβ.symm)) ⟨s1, rfl⟩).2
              have h2 := (em (occTuple β (s2.cast hβ.symm)) ⟨s2, rfl⟩).2
              rw [← h1, ← h2]
              exact congrArg (fun t => occTuple α ((r.succAbove t).cast hα.symm)) heq
            have hsub_gen : ∀ (k1 k2 : K), k1 = k2 →
                ∀ (u1 : {s : Fin p // occTuple β (s.cast hβ.symm) = k1})
                  (u2 : {s : Fin p // occTuple β (s.cast hβ.symm) = k2}),
                (em k1 u1).1 = (em k2 u2).1 → u1.1 = u2.1 := by
              rintro k _ rfl u1 u2 he
              exact congrArg Subtype.val ((em k).injective (Subtype.ext he))
            exact hsub_gen _ _ hk ⟨s1, rfl⟩ ⟨s2, rfl⟩ heq
          let perm : Equiv.Perm (Fin p) := Equiv.ofBijective perm_fun (Finite.injective_iff_bijective.mp hperm_inj)
          have hperm_eq : ∀ s : Fin p, occTuple α ((r.succAbove (perm s)).cast hα.symm) = occTuple β (s.cast hβ.symm) :=
            fun s => (em (occTuple β (s.cast hβ.symm)) ⟨s, rfl⟩).2
          have hmem_of_eq : ∀ {δ : Type _} {s t : Finset δ} {a : δ}, s = t → a ∈ s → a ∈ t := by
            rintro _ _ _ _ rfl h; exact h
          refine Finset.sum_bij
            (fun y _ => ⟨y.1 ∘ perm, y.2.1.comp perm.injective, by
              ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]; constructor
              · rintro ⟨s, rfl⟩; exact hmem_of_eq y.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              · intro hu; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (hmem_of_eq y.2.2.symm hu); exact ⟨perm.symm s, by simp⟩⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun y1 _ y2 _ heq => Subtype.ext (funext fun s => by
              have := congrArg (fun z : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1} => z.1 (perm.symm s)) heq
              simpa using this))
            (fun y _ => ⟨⟨y.1 ∘ perm.symm, y.2.1.comp perm.symm.injective, by
              ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]; constructor
              · rintro ⟨s, rfl⟩; exact hmem_of_eq y.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              · intro hu; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (hmem_of_eq y.2.2.symm hu); exact ⟨perm s, by simp⟩⟩,
              Finset.mem_univ _, Subtype.ext (funext fun s => by simp)⟩)
            (fun y _ => by
              dsimp [Ephase]
              rw [← Equiv.prod_comp perm]
              exact Finset.prod_congr rfl fun s _ => by rw [hperm_eq s])
        have hcnt_r : (Finset.univ.filter fun r : Fin (p + 1) => occTuple α (r.cast hα.symm) = m).card = α m := by
          rw [← occTuple_count α m]
          exact Finset.card_bij (fun r _ => r.cast hα.symm)
            (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun r hr => ⟨r.cast hα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, by ext; simp⟩)
        have hsum_r : ∑ r : Fin (p + 1), (if occTuple α (r.cast hα.symm) = m then ((V l : ℝ) : ℂ) else 0) *
            ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}, Ephase r y.1 =
            ((α m : ℝ) : ℂ) * ((V l : ℝ) : ℂ) *
            ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1},
              ∏ s : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
                (occTuple β (s.cast hβ.symm) i : ℝ) * sample (y.1 s) i : ℝ) : ℂ)) := by
          simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
          rw [Finset.sum_congr rfl fun r hr => by rw [heach_r r (Finset.mem_filter.mp hr).2],
            Finset.sum_const, hcnt_r, nsmul_eq_mul]; push_cast; ring
        rw [hsum_r]; unfold psi
        have hfac : occFact α = α m * occFact β := by
          have := occFact_add_single β m; rw [← hα_eq] at this
          rw [this]; congr 1; have := congrFun (congrArg DFunLike.coe hα_eq) m; simp at this; omega
        have hsc : ((V l : ℝ) : ℂ)⁻¹ * (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹ *
            (((α m : ℝ) : ℂ) * ((V l : ℝ) : ℂ)) =
            (Real.sqrt (α m : ℝ) : ℂ) * (Real.sqrt ((V l : ℝ) ^ p * (occFact β : ℝ)) : ℂ)⁻¹ := by
          have h1 : Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) =
              Real.sqrt (α m : ℝ) * Real.sqrt ((V l : ℝ) ^ p * (occFact β : ℝ)) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg _)]; congr 1; rw [hfac]; push_cast; ring
          have hv : ((V l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (V_real_pos l).ne'
          have hsm : (Real.sqrt (α m : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hm0)).ne'
          have hsq : (Real.sqrt (α m : ℝ) : ℂ) * (Real.sqrt (α m : ℝ) : ℂ) = ((α m : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          rw [h1, Complex.ofReal_mul, mul_inv, ← hsq]; field_simp [hv, hsm]
        rw [show ((V l : ℝ) : ℂ)⁻¹ * (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹ *
              (((α m : ℝ) : ℂ) * ((V l : ℝ) : ℂ) *
                ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1},
                  ∏ s : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
                    (occTuple β (s.cast hβ.symm) i : ℝ) * sample (y.1 s) i : ℝ) : ℂ))) =
            (((V l : ℝ) : ℂ)⁻¹ * (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹ *
              (((α m : ℝ) : ℂ) * ((V l : ℝ) : ℂ))) *
              ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1},
                ∏ s : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
                  (occTuple β (s.cast hβ.symm) i : ℝ) * sample (y.1 s) i : ℝ) : ℂ)) by ring, hsc, mul_assoc]
    rw [mul_sub, hmain, sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, norm_inv, norm_inv,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (V_real_pos l), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hcard_enum : (Finset.univ : Finset {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}).card =
        p.factorial := by
      have heq_c : Fintype.card (Fin p) = Fintype.card B.1 := by rw [Fintype.card_fin, Fintype.card_coe, B.2]
      let e0 : Fin p ≃ B.1 := Fintype.equivOfCardEq heq_c
      let x0 : Fin p → X l := fun r => (e0 r).1
      have hx0i : Function.Injective x0 := fun r1 r2 h => e0.injective (Subtype.ext h)
      have hx0m : Finset.univ.image x0 = B.1 := by
        ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, x0]; constructor
        · rintro ⟨r, rfl⟩; exact (e0 r).2
        · intro hu; exact ⟨e0.symm ⟨u, hu⟩, by simp⟩
      have h := Finset.card_bij (s := (Finset.univ : Finset (Equiv.Perm (Fin p))))
        (t := (Finset.univ : Finset {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}))
        (fun τ _ => ⟨x0 ∘ τ, hx0i.comp τ.injective, by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]; constructor
          · rintro ⟨r, rfl⟩; exact hx0m ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · intro hu; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hx0m.symm ▸ hu); exact ⟨τ.symm r, by simp⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun τ1 _ τ2 _ heq => Equiv.ext fun r => hx0i (congrFun (congrArg Subtype.val heq) r))
        (fun y _ => by
          have hmem_of_eq : ∀ {δ : Type _} {s t : Finset δ} {a : δ}, s = t → a ∈ s → a ∈ t := by
            rintro _ _ _ _ rfl h; exact h
          let ey : Fin p ≃ B.1 := Equiv.ofBijective
            (fun r => ⟨y.1 r, hmem_of_eq y.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩)
            ⟨fun r1 r2 he => y.2.1 (congrArg Subtype.val he),
             fun ⟨u, hu⟩ => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hmem_of_eq y.2.2.symm hu); exact ⟨r, rfl⟩⟩
          exact ⟨ey.trans e0.symm, Finset.mem_univ _, Subtype.ext (funext fun r => by
            change (e0 (e0.symm (ey r))).1 = y.1 r; rw [Equiv.apply_symm_apply]; rfl)⟩)
      rw [← h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hsum_bd : ‖∑ r : Fin (p + 1), (∑ x ∈ B.1,
        Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
          ((occTuple α (r.cast hα.symm) i - m i : ℤ) : ℝ) * sample x i : ℝ) : ℂ))) *
        ∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = B.1}, Ephase r y.1‖ ≤
        ((p : ℝ) + 1) * ((p : ℝ) * (p.factorial : ℝ)) := by
      calc _ ≤ ∑ r : Fin (p + 1), (p : ℝ) * (p.factorial : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => by
              rw [norm_mul]
              refine mul_le_mul ?_ ?_ (norm_nonneg _) (Nat.cast_nonneg p)
              · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ =>
                  le_of_eq (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])).trans_eq (by rw [Finset.sum_const, B.2, nsmul_eq_mul, mul_one]))
              · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ =>
                  (norm_prod _ _).le.trans (le_of_eq (Finset.prod_eq_one fun _ _ => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]))).trans_eq
                  (by rw [Finset.sum_const, hcard_enum, nsmul_eq_mul, mul_one])))
        _ = ((p : ℝ) + 1) * ((p : ℝ) * (p.factorial : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
    have hden : (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)))⁻¹ ≤ (Real.sqrt ((V l : ℝ) ^ p))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by have := V_real_pos l; positivity))
        (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) (by exact_mod_cast occFact_pos α)))
    calc (V l : ℝ)⁻¹ * (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)))⁻¹ * _
        ≤ (V l : ℝ)⁻¹ * (Real.sqrt ((V l : ℝ) ^ p))⁻¹ * (((p : ℝ) + 1) * ((p : ℝ) * (p.factorial : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hsum_bd (norm_nonneg _) (by positivity)
      _ = ((p : ℝ) + 1) * (p.factorial : ℝ) * (p : ℝ) / ((V l : ℝ) * Real.sqrt ((V l : ℝ) ^ p)) := by
          field_simp [(V_real_pos l).ne', (Real.sqrt_pos.mpr (by have := V_real_pos l; positivity : (0 : ℝ) < (V l : ℝ) ^ p)).ne']
  -- Square and sum over `B : HSec l p` (`card ≤ V^p / p! ≤ V^p`)!
  have hcard_HSec : (Fintype.card (FerroSpinGap.HSec l p) : ℝ) ≤ (V l : ℝ) ^ p := by
    have h1 : Fintype.card (FerroSpinGap.HSec l p) = (V l).choose p := by
      have he : Fintype.card (FerroSpinGap.HSec l p) = ((Finset.univ : Finset (X l)).powersetCard p).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun A => ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩⟩
            invFun := fun A => ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [he, Finset.card_powersetCard, Finset.card_univ, card_X]
    rw [h1]; exact_mod_cast (by
      calc (V l).choose p ≤ (V l).choose p * p.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos p)
        _ = (V l).descFactorial p := by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ V l ^ p := Nat.descFactorial_le_pow _ _)
  unfold secNorm
  refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  unfold secNormSq
  calc ∑ B : FerroSpinGap.HSec l p, ‖_‖ ^ 2
      ≤ ∑ _B : FerroSpinGap.HSec l p, (((p : ℝ) + 1) * (p.factorial : ℝ) * (p : ℝ) / ((V l : ℝ) * Real.sqrt ((V l : ℝ) ^ p))) ^ 2 :=
        Finset.sum_le_sum fun B _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm_sum B) 2
    _ = (Fintype.card (FerroSpinGap.HSec l p) : ℝ) *
          ((((p : ℝ) + 1) * (p.factorial : ℝ) * (p : ℝ)) ^ 2 / ((V l : ℝ) ^ 2 * (V l : ℝ) ^ p)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, mul_pow (V l : ℝ) (Real.sqrt _),
          Real.sq_sqrt (pow_nonneg (V_real_pos l).le p)]
    _ ≤ (V l : ℝ) ^ p * ((((p : ℝ) + 1) * (p.factorial : ℝ) * (p : ℝ)) ^ 2 / ((V l : ℝ) ^ 2 * (V l : ℝ) ^ p)) :=
        mul_le_mul_of_nonneg_right hcard_HSec (by positivity)
    _ = (((p : ℝ) + 1) * (p.factorial : ℝ) * (p : ℝ) / (V l : ℝ)) ^ 2 := by
        have hv : (V l : ℝ) ≠ 0 := (V_real_pos l).ne'
        field_simp [hv]
    _ ≤ (((p : ℝ) + 1) ^ 2 * (p.factorial : ℝ) / (V l : ℝ)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        apply div_le_div_of_nonneg_right _ (V_real_pos l).le
        have : (p : ℝ) ≤ (p : ℝ) + 1 := by linarith
        have hf : 0 ≤ (p.factorial : ℝ) := Nat.cast_nonneg _
        nlinarith

/-! ### Exact action of `densSec (eMode m)` and asymptotic action of `topSec` -/

lemma densSec_eMode_psi (l : ℕ) {p : ℕ} (α : O) (hα : number α = p) (m : K) :
    densSec l p (eMode m) *ᵥ psi l α hα =
      ∑ h ∈ α.support.attach,
        ((Real.sqrt (α h.1 : ℝ) : ℂ) *
          (Real.sqrt (((α - Finsupp.single h.1 1 : O) (h.1 + m) : ℝ) + 1) : ℂ)) •
          psi l (α - Finsupp.single h.1 1 + Finsupp.single (h.1 + m) 1) (by
            have hh : 1 ≤ α h.1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h.2)
            have hsub : number (α - Finsupp.single h.1 1) + 1 = number α := by
              have ha : α = (α - Finsupp.single h.1 1) + Finsupp.single h.1 1 :=
                Finsupp.ext fun k => by
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                  by_cases hk : h.1 = k
                  · subst hk; simp only [↓reduceIte]; omega
                  · simp only [hk, ↓reduceIte, Nat.sub_zero, add_zero]
              have hna := congrArg number ha; rw [number_add, number_single] at hna; exact hna.symm
            rw [number_add, number_single]; omega) := by
  funext A
  simp only [Matrix.mulVec, dotProduct, densSec, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  unfold psi
  rw [show (∑ x ∈ A.1, eMode m (sample x)) * ((Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹ * _) =
      (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹ *
      ∑ z : {z : Fin p → X l // Function.Injective z ∧ Finset.univ.image z = A.1},
        (∑ r : Fin p, eMode m (sample (z.1 r))) *
          ∏ s : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α (s.cast hα.symm) i : ℝ) * sample (z.1 s) i : ℝ) : ℂ)) by
    rw [mul_left_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun z _ => congrArg (· * _) ?_
    have hz_im : A.1 = Finset.univ.image z.1 := z.2.2.symm
    conv_lhs => rw [hz_im]
    rw [Finset.sum_image (fun r1 _ r2 _ he => z.2.1 he)]]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
  -- Group `r : Fin p` by `h = occTuple α (r.cast hα.symm) ∈ α.support`!
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := α.support)
    (g := fun r : Fin p => occTuple α (r.cast hα.symm))
    (fun r _ => occTuple_mem_support α _) _]
  rw [← Finset.sum_attach α.support (fun h => _)]
  refine Finset.sum_congr rfl fun ⟨h, hh⟩ _ => ?_
  have hh_pos : 1 ≤ α h := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hh)
  let γ : O := α - Finsupp.single h 1
  let β : O := γ + Finsupp.single (h + m) 1
  have hα_eq : α = γ + Finsupp.single h 1 := by
    ext k; by_cases hk : k = h <;> simp [γ, hk]; omega
  have hγ_num : number γ + 1 = p := by
    have := congrArg number hα_eq; rw [number_add, number_single, hα] at this; omega
  have hβ_num : number β = p := by rw [number_add, number_single]; omega
  have heach : ∀ r ∈ Finset.univ.filter (fun r : Fin p => occTuple α (r.cast hα.symm) = h),
      ∑ z : {z : Fin p → X l // Function.Injective z ∧ Finset.univ.image z = A.1},
        eMode m (sample (z.1 r)) *
          ∏ s : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α (s.cast hα.symm) i : ℝ) * sample (z.1 s) i : ℝ) : ℂ)) =
      ∑ z : {z : Fin p → X l // Function.Injective z ∧ Finset.univ.image z = A.1},
        ∏ s : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple β (s.cast hβ_num.symm) i : ℝ) * sample (z.1 s) i : ℝ) : ℂ)) :=
    fun r hr => by
      have hrh : occTuple α (r.cast hα.symm) = h := (Finset.mem_filter.mp hr).2
      let tup1 : Fin p → K := fun s => if s = r then h + m else occTuple α (s.cast hα.symm)
      have hcnt : ∀ k : K, (Finset.univ.filter fun s : Fin p => tup1 s = k).card =
          (Finset.univ.filter fun s : Fin p => occTuple β (s.cast hβ_num.symm) = k).card := fun k => by
        have h1 : (Finset.univ.filter fun s : Fin p => tup1 s = k).card =
            (if h + m = k then 1 else 0) +
            ((Finset.univ.filter fun t : Fin (number α) => occTuple α t = k).erase (r.cast hα.symm)).card := by
          have hsp : (Finset.univ.filter fun s : Fin p => tup1 s = k) =
              (if h + m = k then {r} else ∅) ∪
              (Finset.univ.filter fun s : Fin p => s ≠ r ∧ occTuple α (s.cast hα.symm) = k) := by
            ext s; by_cases hs : s = r <;> by_cases hk : h + m = k <;> simp [tup1, hs, hk]
          rw [hsp, Finset.card_union_of_disjoint (by by_cases hk : h + m = k <;> simp [hk, Finset.disjoint_left])]
          congr 1
          · by_cases hk : h + m = k <;> simp [hk]
          · exact Finset.card_bij (fun s _ => s.cast hα.symm)
              (fun s hs => Finset.mem_erase.mpr ⟨fun he => (Finset.mem_filter.mp hs).2.1 (Fin.ext (by simpa using congrArg Fin.val he)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.2⟩⟩)
              (fun _ _ _ _ he => Fin.ext (by simpa using congrArg Fin.val he))
              (fun t ht => ⟨t.cast hα, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun he => (Finset.mem_erase.mp ht).1 (Fin.ext (by simpa using congrArg Fin.val he)),
                (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2⟩, by ext; simp⟩)
        have h2 : (Finset.univ.filter fun s : Fin p => occTuple β (s.cast hβ_num.symm) = k).card = β k := by
          rw [← occTuple_count β k]
          exact Finset.card_bij (fun s _ => s.cast hβ_num.symm)
            (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
            (fun _ _ _ _ he => Fin.ext (by simpa using congrArg Fin.val he))
            (fun t ht => ⟨t.cast hβ_num, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, by ext; simp⟩)
        rw [h1, h2]
        by_cases hkh : k = h
        · subst hkh
          have hmemh : r.cast hα.symm ∈ Finset.univ.filter (fun t : Fin (number α) => occTuple α t = k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrh⟩
          rw [Finset.card_erase_of_mem hmemh, occTuple_count α k]
          by_cases hm0 : m = 0
          · subst hm0; simp [β, γ, Nat.sub_add_cancel hh_pos]; omega
          · have hne : k + m ≠ k := fun he => hm0 (by simpa using he)
            simp [β, γ, hne]
        · rw [Finset.erase_eq_of_notMem (by simp [Ne.symm hkh, hrh]), occTuple_count α k]
          by_cases hkm : k = h + m
          · subst hkm; simp only [β, γ, ↓reduceIte, Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne hkh, Finsupp.single_eq_same, Nat.sub_zero]; omega
          · simp only [β, γ, Ne.symm hkm, ↓reduceIte, Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne hkh, Finsupp.single_eq_of_ne hkm, Nat.sub_zero, add_zero, zero_add]
      let em : ∀ k : K, {s : Fin p // occTuple β (s.cast hβ_num.symm) = k} ≃
          {s : Fin p // tup1 s = k} :=
        fun k => Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hcnt k])
      let perm_fun : Fin p → Fin p := fun s => (em (occTuple β (s.cast hβ_num.symm)) ⟨s, rfl⟩).1
      have hperm_inj : Function.Injective perm_fun := fun s1 s2 heq => by
        have hk : occTuple β (s1.cast hβ_num.symm) = occTuple β (s2.cast hβ_num.symm) := by
          have h1 := (em (occTuple β (s1.cast hβ_num.symm)) ⟨s1, rfl⟩).2
          have h2 := (em (occTuple β (s2.cast hβ_num.symm)) ⟨s2, rfl⟩).2
          rw [← h1, ← h2]
          exact congrArg tup1 heq
        have hsub_gen : ∀ (k1 k2 : K), k1 = k2 →
            ∀ (u1 : {s : Fin p // occTuple β (s.cast hβ_num.symm) = k1})
              (u2 : {s : Fin p // occTuple β (s.cast hβ_num.symm) = k2}),
            (em k1 u1).1 = (em k2 u2).1 → u1.1 = u2.1 := by
          rintro k _ rfl u1 u2 he
          exact congrArg Subtype.val ((em k).injective (Subtype.ext he))
        exact hsub_gen _ _ hk ⟨s1, rfl⟩ ⟨s2, rfl⟩ heq
      let perm : Equiv.Perm (Fin p) := Equiv.ofBijective perm_fun (Finite.injective_iff_bijective.mp hperm_inj)
      have hperm_eq : ∀ s : Fin p, tup1 (perm s) = occTuple β (s.cast hβ_num.symm) :=
        fun s => (em (occTuple β (s.cast hβ_num.symm)) ⟨s, rfl⟩).2
      have hfac : ∀ z : Fin p → X l,
          eMode m (sample (z r)) *
            ∏ s : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α (s.cast hα.symm) i : ℝ) * sample (z s) i : ℝ) : ℂ)) =
          ∏ s : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (tup1 s i : ℝ) * sample (z s) i : ℝ) : ℂ)) :=
        fun z => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
            ← Finset.mul_prod_erase Finset.univ (fun s => Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (tup1 s i : ℝ) * sample (z s) i : ℝ) : ℂ))) (Finset.mem_univ r)]
          rw [← mul_assoc]
          exact congrArg₂ (· * ·)
            (by unfold eMode; rw [← Complex.exp_add]; congr 1; push_cast
                simp only [tup1, ↓reduceIte, hrh, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]; ring)
            (Finset.prod_congr rfl fun s hs => by simp [tup1, (Finset.mem_erase.mp hs).1])
      simp_rw [hfac]
      have hmem_of_eq : ∀ {δ : Type _} {s t : Finset δ} {a : δ}, s = t → a ∈ s → a ∈ t := by
        rintro _ _ _ _ rfl h; exact h
      refine Finset.sum_bij
        (fun z _ => ⟨z.1 ∘ perm, z.2.1.comp perm.injective, by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]; constructor
          · rintro ⟨s, rfl⟩; exact hmem_of_eq z.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · intro hu; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (hmem_of_eq z.2.2.symm hu); exact ⟨perm.symm s, by simp⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun z1 _ z2 _ heq => Subtype.ext (funext fun s => by
          have := congrArg (fun w : {w : Fin p → X l // Function.Injective w ∧ Finset.univ.image w = A.1} => w.1 (perm.symm s)) heq
          simpa using this))
        (fun z _ => ⟨⟨z.1 ∘ perm.symm, z.2.1.comp perm.symm.injective, by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]; constructor
          · rintro ⟨s, rfl⟩; exact hmem_of_eq z.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · intro hu; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (hmem_of_eq z.2.2.symm hu); exact ⟨perm s, by simp⟩⟩,
          Finset.mem_univ _, Subtype.ext (funext fun s => by simp)⟩)
        (fun z _ => by rw [← Equiv.prod_comp perm]; exact Finset.prod_congr rfl fun s _ => by rw [hperm_eq s]; rfl)
  have hcnt_r : (Finset.univ.filter fun r : Fin p => occTuple α (r.cast hα.symm) = h).card = α h := by
    rw [← occTuple_count α h]
    exact Finset.card_bij (fun r _ => r.cast hα.symm)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ _ _ he => Fin.ext (by simpa using congrArg Fin.val he))
      (fun t ht => ⟨t.cast hα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, by ext; simp⟩)
  rw [← Finset.mul_sum, Finset.sum_congr rfl heach, Finset.sum_const, hcnt_r, nsmul_eq_mul]
  have hfac1 : occFact α = α h * occFact γ := by
    have := occFact_add_single γ h; rw [← hα_eq] at this
    rw [this]; congr 1; have := congrFun (congrArg DFunLike.coe hα_eq) h; simp at this; omega
  have hfac2 : occFact β = (γ (h + m) + 1) * occFact γ := occFact_add_single γ (h + m)
  have hsc : (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹ * (α h : ℂ) =
      (Real.sqrt (α h : ℝ) : ℂ) * (Real.sqrt ((γ (h + m) : ℝ) + 1) : ℂ) *
        (Real.sqrt ((V l : ℝ) ^ p * (occFact β : ℝ)) : ℂ)⁻¹ := by
    have hα_pos : (0 : ℝ) < (α h : ℝ) := by exact_mod_cast hh_pos
    have h1 : Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) =
        Real.sqrt (α h : ℝ) * Real.sqrt ((V l : ℝ) ^ p * (occFact γ : ℝ)) := by
      rw [← Real.sqrt_mul hα_pos.le]; congr 1; rw [hfac1]; push_cast; ring
    have h2 : Real.sqrt ((V l : ℝ) ^ p * (occFact β : ℝ)) =
        Real.sqrt ((γ (h + m) : ℝ) + 1) * Real.sqrt ((V l : ℝ) ^ p * (occFact γ : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; rw [hfac2]; push_cast; ring
    have hs1 : (Real.sqrt (α h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα_pos).ne'
    have hs2 : (Real.sqrt ((γ (h + m) : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : (Real.sqrt (α h : ℝ) : ℂ) * (Real.sqrt (α h : ℝ) : ℂ) = (α h : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hα_pos.le]; push_cast; rfl
    rw [h1, h2]; push_cast; rw [mul_inv, mul_inv, ← hsq]; field_simp [hs1, hs2]
  rw [← mul_assoc, hsc, mul_assoc]

lemma topSec_psi_approx_of_zero_eq {l p : ℕ} (hp : 2 * p ≤ V l) (α : O) (hα : number α = p)
    (h0 : α 0 = 0) (hl : ∀ k ∈ α.support, ∀ i : Fin 3, (k i).natAbs < l + 3) :
    secNorm (topSec l p *ᵥ psi l α hα - psi l α hα) ≤
      (p : ℝ) ^ 2 * ((p - 1).factorial : ℝ) / Real.sqrt ((V l : ℝ) * ((V l : ℝ) - 2 * (p : ℝ) + 2)) := by
  cases p with
  | zero =>
    have htop0 : topSec l 0 *ᵥ psi l α hα = psi l α hα := by
      have h1 := topMat_mulVec_of_mem_KSub hp (fun A => (psi l α hα A).re) Submodule.mem_top
      have h2 := topMat_mulVec_of_mem_KSub hp (fun A => (psi l α hα A).im) Submodule.mem_top
      funext A; apply Complex.ext
      · simpa [Matrix.mulVec, dotProduct, topSec, Complex.re_sum] using congrFun h1 A
      · simpa [Matrix.mulVec, dotProduct, topSec, Complex.im_sum] using congrFun h2 A
    rw [htop0, sub_self]; unfold secNorm secNormSq; simp
  | succ q =>
    have hperp_le : ∀ v : FerroSpinGap.HSec l (q + 1) → ℝ,
        ((V l : ℝ) - 2 * (q : ℝ)) * dotProduct (v - topMat l (q + 1) *ᵥ v) (v - topMat l (q + 1) *ᵥ v) ≤
        dotProduct (FerroSpinGap.Sp l q v) (FerroSpinGap.Sp l q v) := fun v => by
      have hmem_range : v - topMat l (q + 1) *ᵥ v ∈ LinearMap.range (FerroSpinGap.Sm l q) := by
        let SmE : FerroSpinGap.Vec l q →ₗ[ℝ] FerroSpinGap.Vec l (q + 1) :=
          (WithLp.linearEquiv 2 ℝ (FerroSpinGap.HSec l (q + 1) → ℝ)).symm.toLinearMap.comp
            ((FerroSpinGap.Sm l q).comp (WithLp.linearEquiv 2 ℝ (FerroSpinGap.HSec l q → ℝ)).toLinearMap)
        have hW_orth : (LinearMap.range SmE)ᗮ = FerroSpinGap.KEuc l (q + 1) := by
          ext u; constructor
          · intro hu
            refine ⟨u.ofLp, ?_, rfl⟩
            change FerroSpinGap.Sp l q u.ofLp = 0
            have h0 := hu (SmE (FerroSpinGap.toEuc l q (FerroSpinGap.Sp l q u.ofLp))) ⟨_, rfl⟩
            rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
            simp only [star_trivial, SmE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              WithLp.linearEquiv_apply, WithLp.linearEquiv_symm_apply] at h0
            have hadj := FerroSpinGap.Sp_Sm_adjoint l q u.ofLp (FerroSpinGap.Sp l q u.ofLp)
            have hs : dotProduct (FerroSpinGap.Sp l q u.ofLp) (FerroSpinGap.Sp l q u.ofLp) = 0 := by
              rw [hadj]; exact h0
            ext B
            have hsum : ∑ C : FerroSpinGap.HSec l q, (FerroSpinGap.Sp l q u.ofLp C) ^ 2 = 0 := by
              simpa [dotProduct, sq] using hs
            exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum B (Finset.mem_univ B))
          · rintro ⟨w, hw, rfl⟩
            intro y hy; rcases hy with ⟨φ, rfl⟩
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [star_trivial, SmE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              WithLp.linearEquiv_apply, WithLp.linearEquiv_symm_apply]
            have hadj := FerroSpinGap.Sp_Sm_adjoint l q w φ.ofLp
            change dotProduct w (FerroSpinGap.Sm l q φ.ofLp) = 0
            rw [← hadj, show FerroSpinGap.Sp l q w = 0 from hw]; simp
        have hu_mem : FerroSpinGap.toEuc l (q + 1) (v - topMat l (q + 1) *ᵥ v) ∈ (FerroSpinGap.KEuc l (q + 1))ᗮ := by
          intro y hy; rcases hy with ⟨w, hw, rfl⟩
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, FerroSpinGap.toEuc_ofLp]
          have hfix : topMat l (q + 1) *ᵥ w = w := topMat_mulVec_of_mem_KSub hp w hw
          have hdot : dotProduct (topMat l (q + 1) *ᵥ v) w = dotProduct v (topMat l (q + 1) *ᵥ w) := by
            simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by
              have hsym : topMat l (q + 1) B A = topMat l (q + 1) A B := by
                have h := congrFun (congrFun (topMat_isHermitian l (q + 1)) B) A
                simpa [Matrix.conjTranspose_apply] using h.symm
              rw [hsym]; ring
          change dotProduct (v - topMat l (q + 1) *ᵥ v) w = 0
          rw [sub_dotProduct, hdot, hfix, sub_self]
        rw [← hW_orth, Submodule.orthogonal_orthogonal] at hu_mem
        rcases hu_mem with ⟨φ, hφ⟩
        exact ⟨φ.ofLp, by simpa [SmE, FerroSpinGap.toEuc_ofLp] using congrArg WithLp.ofLp hφ⟩
      refine FerroSpinGap.norm_sq_proj_perp_le hp v (v - topMat l (q + 1) *ᵥ v) hmem_range ?_
      rw [show v - (v - topMat l (q + 1) *ᵥ v) = topMat l (q + 1) *ᵥ v by abel]
      exact topMat_mulVec_mem_KSub hp v
    have hsp_eq : ∀ v : FerroSpinGap.HSec l (q + 1) → ℂ,
        secNorm (fun B => (FerroSpinGap.Sp l q (fun A => (v A).re) B : ℂ) +
          Complex.I * (FerroSpinGap.Sp l q (fun A => (v A).im) B : ℂ)) =
        Real.sqrt (V l : ℝ) * secNorm (annSec l q (eMode 0) *ᵥ v) := fun v => by
      have heq : (fun B => (FerroSpinGap.Sp l q (fun A => (v A).re) B : ℂ) +
          Complex.I * (FerroSpinGap.Sp l q (fun A => (v A).im) B : ℂ)) =
          (Real.sqrt (V l : ℝ) : ℂ) • (annSec l q (eMode 0) *ᵥ v) := by
        funext B; rw [Pi.smul_apply, smul_eq_mul, annSec_mulVec_apply, ← mul_assoc,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (V_real_pos l)).ne'), one_mul]
        unfold FerroSpinGap.Sp eMode; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
          Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
          star_one, one_mul]
        rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_bij (fun (x : {x : X l // x ∉ B.1}) _ => (⟨x.1, Finset.mem_compl.mpr x.2⟩ : {x : X l // x ∈ B.1ᶜ}))
          (fun _ _ => Finset.mem_attach _ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun u : {x : X l // x ∈ B.1ᶜ} => u.1) h))
          (fun x _ => ⟨⟨x.1, Finset.mem_compl.mp x.2⟩, Finset.mem_univ _, rfl⟩)
          fun x _ => by rw [mul_comm Complex.I, Complex.re_add_im]
      rw [heq, secNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hann := annSec_eMode_psi_approx l α hα 0 (by intro k hk i; simpa using hl k hk i)
    rw [dite_eq_left h0, sub_zero] at hann
    have hv_sub : 0 < (V l : ℝ) - 2 * (q : ℝ) := by
      have : (2 * (q + 1) : ℝ) ≤ V l := by exact_mod_cast hp
      linarith
    have hre := hperp_le fun A => (psi l α hα A).re
    have him := hperp_le fun A => (psi l α hα A).im
    have hsum_sq : ((V l : ℝ) - 2 * (q : ℝ)) * secNormSq (topSec l (q + 1) *ᵥ psi l α hα - psi l α hα) ≤
        (V l : ℝ) * secNormSq (annSec l q (eMode 0) *ᵥ psi l α hα) := by
      have hl_eq : secNormSq (topSec l (q + 1) *ᵥ psi l α hα - psi l α hα) =
          dotProduct ((fun A => (psi l α hα A).re) - topMat l (q + 1) *ᵥ fun A => (psi l α hα A).re)
            ((fun A => (psi l α hα A).re) - topMat l (q + 1) *ᵥ fun A => (psi l α hα A).re) +
          dotProduct ((fun A => (psi l α hα A).im) - topMat l (q + 1) *ᵥ fun A => (psi l α hα A).im)
            ((fun A => (psi l α hα A).im) - topMat l (q + 1) *ᵥ fun A => (psi l α hα A).im) := by
        unfold secNormSq dotProduct; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have h1 : ((topSec l (q + 1) *ᵥ psi l α hα - psi l α hα) A).re =
            (topMat l (q + 1) *ᵥ fun B => (psi l α hα B).re) A - (psi l α hα A).re := by
          simp [Matrix.mulVec, dotProduct, topSec, Complex.re_sum]
        have h2 : ((topSec l (q + 1) *ᵥ psi l α hα - psi l α hα) A).im =
            (topMat l (q + 1) *ᵥ fun B => (psi l α hα B).im) A - (psi l α hα A).im := by
          simp [Matrix.mulVec, dotProduct, topSec, Complex.im_sum]
        rw [h1, h2]; simp only [Pi.sub_apply]; ring
      have hr_eq : (V l : ℝ) * secNormSq (annSec l q (eMode 0) *ᵥ psi l α hα) =
          dotProduct (FerroSpinGap.Sp l q fun A => (psi l α hα A).re) (FerroSpinGap.Sp l q fun A => (psi l α hα A).re) +
          dotProduct (FerroSpinGap.Sp l q fun A => (psi l α hα A).im) (FerroSpinGap.Sp l q fun A => (psi l α hα A).im) := by
        have h := congrArg (· ^ 2) (hsp_eq (psi l α hα))
        rw [secNorm_sq, mul_pow, Real.sq_sqrt (V_real_pos l).le, secNorm_sq] at h
        rw [← h]; unfold secNormSq dotProduct; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
      rw [hl_eq, hr_eq]; linarith
    have hsq_bd : secNormSq (topSec l (q + 1) *ᵥ psi l α hα - psi l α hα) ≤
        (((q + 1 : ℕ) : ℝ) ^ 2 * (q.factorial : ℝ) / Real.sqrt ((V l : ℝ) * ((V l : ℝ) - 2 * ((q + 1 : ℕ) : ℝ) + 2))) ^ 2 := by
      have hann_sq : secNormSq (annSec l q (eMode 0) *ᵥ psi l α hα) ≤
          (((q : ℝ) + 1) ^ 2 * (q.factorial : ℝ) / (V l : ℝ)) ^ 2 := by
        rw [← secNorm_sq]; exact pow_le_pow_left₀ (secNorm_nonneg _) hann 2
      have hd_eq : (V l : ℝ) - 2 * ((q + 1 : ℕ) : ℝ) + 2 = (V l : ℝ) - 2 * (q : ℝ) := by push_cast; ring
      rw [div_pow, Real.sq_sqrt (by rw [hd_eq]; positivity), hd_eq]
      calc secNormSq _
          ≤ (V l : ℝ) * secNormSq (annSec l q (eMode 0) *ᵥ psi l α hα) / ((V l : ℝ) - 2 * (q : ℝ)) := by
            rw [le_div_iff₀ hv_sub]; linarith
        _ ≤ (V l : ℝ) * (((q : ℝ) + 1) ^ 2 * (q.factorial : ℝ) / (V l : ℝ)) ^ 2 / ((V l : ℝ) - 2 * (q : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hann_sq (V_real_pos l).le) hv_sub.le
        _ = _ := by
            have hv : (V l : ℝ) ≠ 0 := (V_real_pos l).ne'
            have hdv : (V l : ℝ) - 2 * (q : ℝ) ≠ 0 := hv_sub.ne'
            push_cast; field_simp [hv, hdv]
    unfold secNorm
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simpa [Nat.add_sub_cancel] using hsq_bd

/-! ### Strong approximation of `opSec l j f` on `psi l α` for smooth periodic `f` -/

def opSec (l : ℕ) (j : Fin 3) (f : Tor3 → ℂ) : M l := op l j f

lemma norm_sup_smoothPer {f : Tor3 → ℂ} (hf : smoothPer f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Tor3, ‖f x‖ ≤ M := by
  have hsum := summable_hat hf
  refine ⟨∑' k : K, ‖hat f k‖, tsum_nonneg fun _ => norm_nonneg _, fun x => ?_⟩
  have hhs := fourier_inversion_smoothPer hf x
  rw [← hhs.tsum_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun k => by
    rw [norm_mul, show ‖Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ))‖ = 1 by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I], mul_one])
  exact hsum.congr fun k => by
    rw [norm_mul, show ‖Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ))‖ = 1 by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I], mul_one]

lemma smoothPer_tail_sup {f : Tor3 → ℂ} (hf : smoothPer f) (S : Finset K) (x : Tor3) :
    ‖f x - ∑ m ∈ S, hat f m * eMode m x‖ ≤ ∑' m : K, if m ∈ S then 0 else ‖hat f m‖ := by
  have hsum := summable_hat hf
  have hhs := fourier_inversion_smoothPer hf x
  have hst : Summable (fun m : K => hat f m * eMode m x) := hhs.summable
  have hdiff : f x - ∑ m ∈ S, hat f m * eMode m x = ∑' m : K, if m ∈ S then 0 else hat f m * eMode m x := by
    rw [← hhs.tsum_eq]
    have hsp := hst.sum_add_tsum_compl (s := S)
    have h1 : ∑' m : K, (if m ∈ S then (0 : ℂ) else hat f m * eMode m x) =
        ∑' m : ↥(Sᶜ : Set K), hat f m.1 * eMode m.1 x := by
      rw [← tsum_subtype_eq_of_support_subset (f := fun m => if m ∈ S then 0 else hat f m * eMode m x)
        (s := (Sᶜ : Set K)) fun m hm => by
          by_contra hms; simp at hms; simp [hms] at hm]
      exact tsum_congr fun m => by simp [show m.1 ∉ S from m.2]
    rw [h1]
    have hst_sp : (∑ m ∈ S, hat f m * eMode m x) + ∑' m : ↥(Sᶜ : Set K), hat f m.1 * eMode m.1 x =
        ∑' m : K, hat f m * eMode m x := hst.sum_add_tsum_compl
    have : (∑' m : K, hat f m * Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (m i : ℝ) * x i : ℝ) : ℂ))) =
        (∑ m ∈ S, hat f m * eMode m x) + ∑' m : ↥(Sᶜ : Set K), hat f m.1 * eMode m.1 x := hst_sp.symm
    rw [this]; ring
  rw [hdiff]
  have hs_n : Summable (fun m : K => if m ∈ S then (0 : ℝ) else ‖hat f m‖) :=
    hsum.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => by split_ifs <;> simp [norm_nonneg])
  refine (norm_tsum_le_tsum_norm (hs_n.congr fun m => by split_ifs <;> simp [norm_eMode])).trans_eq ?_
  exact tsum_congr fun m => by split_ifs <;> simp [norm_eMode]

end FerroDQSTL