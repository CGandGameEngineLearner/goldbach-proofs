import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.GL2Iwasawa

/-! The q+1 right K-cosets in K diag(π,1) K, via the reduced second column. -/
noncomputable section
open Matrix ValuativeRel IsNonarchimedeanLocalField WithZero
namespace LFInfra.RepAuto.RankOne

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

structure Uniformizer (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  unit : Fˣ
  value : v F unit = exp (-1 : ℤ)

variable (F) in
def uniformizer : Uniformizer F := by
  let e := ((valueGroupWithZeroIsoInt F).surjective.comp
    (valuation_surjective (K := F))) (exp (-1 : ℤ))
  let x := e.choose
  have hx : v F x = exp (-1 : ℤ) := e.choose_spec
  exact ⟨Units.mk0 x (by intro h; simp [h] at hx; exact exp_ne_zero hx.symm), hx⟩

def diag (p : Fˣ) : G F :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : F), 0; 0, 1] (by simp [det_fin_two])

def upper (x : F) : G F :=
  GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [det_fin_two])

def lift (r : 𝓀[F]) : 𝒪[F] := (IsLocalRing.residue_surjective r).choose

lemma upper_K (x : 𝒪[F]) : upper (x : F) ∈ K F := by
  apply mem_K
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [upper, GeneralLinearGroup.mkOfDetNeZero]
  · simp [upper, GeneralLinearGroup.mkOfDetNeZero, det_fin_two]

def line : Option 𝓀[F] → K F
  | none => ⟨swap F, swap_K⟩
  | some r => ⟨upper (lift r : F), upper_K _⟩

variable (p : Uniformizer F)

def rep (i : Option 𝓀[F]) : G F := (line i).val * diag p.unit

lemma pi_cut (x : F) : v F x ≤ v F p.unit ↔ v F x < 1 := by
  rw [p.value]
  by_cases h : v F x = 0
  · simp [h, pos_iff_ne_zero]
  rw [← log_le_iff_le_exp h, ← exp_zero (M := ℤ), ← log_lt_iff_lt_exp h]
  omega

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma conj_diag (u : Fˣ) (k : G F) : ((diag u)⁻¹ * k * diag u).val =
    !![k 0 0, (u : F)⁻¹ * k 0 1; k 1 0 * (u : F), k 1 1] := by
  simp only [Units.val_mul, inv_formula, diag, GeneralLinearGroup.mkOfDetNeZero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, det_fin_two]
  field_simp

lemma conj_iff {k : G F} (hk : k ∈ K F) :
    (diag p.unit)⁻¹ * k * diag p.unit ∈ K F ↔ v F (k 0 1) < 1 := by
  have hr : (p.unit : F)⁻¹ * k 0 1 ∈ 𝒪[F] ↔ v F (k 0 1) < 1 := by
    rw [← integral_iff, map_mul, map_inv₀,
      inv_mul_le_iff₀ (show 0 < v F p.unit by simp [pos_iff_ne_zero]), mul_one, pi_cut]
  constructor
  · intro h
    apply hr.mp
    have hh : ((diag p.unit)⁻¹ * k * diag p.unit).val ∈ integral F := h.1
    rw [conj_diag] at hh
    exact hh 0 1
  · intro h
    apply mem_K
    · rw [conj_diag]
      intro i j
      have hp : (p.unit : F) ∈ 𝒪[F] := (integral_iff _).mp ((pi_cut p _).mp le_rfl).le
      fin_cases i <;> fin_cases j
      · exact hk.1 0 0
      · exact hr.mpr h
      · exact mul_mem (hk.1 1 0) hp
      · exact hk.1 1 1
    · rw [← GeneralLinearGroup.val_det_apply, map_mul, map_mul, map_inv,
        mul_comm _ (GeneralLinearGroup.det k), mul_assoc, inv_mul_cancel, mul_one,
        GeneralLinearGroup.val_det_apply, det_K hk]

def entry (k : K F) (i j : Fin 2) : 𝒪[F] := ⟨k.val i j, k.property.1 i j⟩

def red (k : K F) (i : Fin 2) := IsLocalRing.residue 𝒪[F] (entry k i 1)

lemma primitive (k : K F) (h : red k 1 = 0) : red k 0 ≠ 0 := by
  intro h0
  have he : IsLocalRing.residue 𝒪[F]
      (entry k 0 0 * entry k 1 1 - entry k 0 1 * entry k 1 0) = 0 := by
    unfold red at h h0
    rw [map_sub, map_mul, map_mul, h, h0, mul_zero, zero_mul, sub_zero]
  have hd := (residue_zero _).mp he
  have hd' : v F k.val.val.det < 1 := by rw [det_fin_two]; exact hd
  exact hd'.ne (det_K k.property)

lemma infinity_iff (k : K F) :
    v F (((line (F := F) none).val⁻¹ * k.val) 0 1) < 1 ↔ red k 1 = 0 := by
  rw [red, residue_zero]
  change v F ((((swap F)⁻¹).val * k.val.val) 0 1) < 1 ↔ v F (k.val 1 1) < 1
  rw [inv_formula]
  simp [swap, GeneralLinearGroup.mkOfDetNeZero, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

lemma affine_iff (k : K F) (r : 𝓀[F]) :
    v F (((line (some r)).val⁻¹ * k.val) 0 1) < 1 ↔ red k 0 = r * red k 1 := by
  have he : (((line (some r)).val⁻¹ * k.val) 0 1) =
      ((entry k 0 1 - lift r * entry k 1 1 : 𝒪[F]) : F) := by
    change (((upper (lift r : F))⁻¹).val * k.val.val) 0 1 =
      k.val 0 1 - (lift r : F) * k.val 1 1
    rw [inv_formula]
    simp [upper, GeneralLinearGroup.mkOfDetNeZero, det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, sub_eq_add_neg]
  rw [he, ← residue_zero, map_sub, map_mul, sub_eq_zero,
    show IsLocalRing.residue 𝒪[F] (lift r) = r from (IsLocalRing.residue_surjective r).choose_spec]
  rfl

/-- Exactly one representative after reducing an arbitrary left translate. -/
theorem cover_unique (k : K F) :
    ∃! i, (rep p i)⁻¹ * (k.val * diag p.unit) ∈ K F := by
  have he (i : Option 𝓀[F]) : (rep p i)⁻¹ * (k.val * diag p.unit) ∈ K F ↔
      v F (((line i).val⁻¹ * k.val) 0 1) < 1 := by
    rw [rep, DivisionMonoid.mul_inv_rev, mul_assoc, ← mul_assoc (line i).val⁻¹, ← mul_assoc]
    exact conj_iff p ((K F).mul_mem ((K F).inv_mem (line i).property) k.property)
  simp_rw [he]
  by_cases h : red k 1 = 0
  · refine ⟨none, (infinity_iff k).mpr h, ?_⟩
    rintro (_ | i) hi
    · rfl
    · exact (primitive k h (by simpa [h] using (affine_iff k i).mp hi)).elim
  · refine ⟨some (red k 0 / red k 1), (affine_iff _ _).mpr (div_mul_cancel₀ _ h).symm, ?_⟩
    rintro (_ | i) hi
    · exact (h ((infinity_iff k).mp hi)).elim
    · exact congrArg some ((eq_div_iff h).mpr ((affine_iff k i).mp hi).symm)

theorem permute (k : K F) : ∃ e : Equiv.Perm (Option 𝓀[F]),
    ∀ i, ∃ a ∈ K F, k.val * rep p i = rep p (e i) * a := by
  have h (i : Option 𝓀[F]) : ∃ j, ∃ a ∈ K F, k.val * rep p i = rep p j * a := by
    obtain ⟨j, hj, -⟩ := cover_unique p (k * line i)
    change (rep p j)⁻¹ * (k.val * (line i).val * diag p.unit) ∈ K F at hj
    rw [mul_assoc] at hj
    exact ⟨j, _, hj, (mul_inv_cancel_left _ _).symm⟩
  choose e a ha he using h
  have hi : Function.Injective e := by
    intro i j hij
    apply (cover_unique p (line j)).unique _ (show (rep p j)⁻¹ * rep p j ∈ K F by simp)
    change (rep p i)⁻¹ * rep p j ∈ K F
    rw [← inv_mul_cancel_left k.val (rep p i), ← inv_mul_cancel_left k.val (rep p j),
      he, he, hij, DivisionMonoid.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
      DivisionMonoid.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact (K F).mul_mem ((K F).inv_mem (ha i)) (ha j)
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hi), fun i => ⟨_, ha i, he i⟩⟩

end LFInfra.RepAuto.RankOne
