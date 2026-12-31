import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.FirstAdjointness
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.GL2PrincipalSeries
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.BlockLocal

/-! The split Borel as an input to first adjointness. Its positive half twist
squares to the actual Haar modulus on the root subgroup. -/
noncomputable section
private lemma rzpow_mul (a : ℂ) (m n : ℤ) : a ^ (m * n) = (a ^ m) ^ n := zpow_mul a m n
private lemma rzpow_neg (a : ℂ) (n : ℤ) : a ^ (-n) = (a ^ n)⁻¹ := zpow_neg a n
private lemma rinv_zpow (a : ℂ) (n : ℤ) : a⁻¹ ^ n = (a ^ n)⁻¹ := inv_zpow a n
private lemma rinv_pow (a : ℂ) (n : ℕ) : a⁻¹ ^ n = (a ^ n)⁻¹ := inv_pow a n
open Matrix ValuativeRel IsNonarchimedeanLocalField WithZero
namespace LFInfra.RepAuto.RankOne

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open MeasureTheory Representation

variable (F) in
def torus : Subgroup (G F) where
  carrier := {g | g 1 0 = 0 ∧ g 0 1 = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    obtain ⟨ha, ha'⟩ := ha
    obtain ⟨hb, hb'⟩ := hb
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, ha', hb']
  inv_mem' {a} ha := by
    obtain ⟨ha, ha'⟩ := ha
    change (a⁻¹).val 1 0 = 0 ∧ (a⁻¹).val 0 1 = 0
    rw [inv_formula]
    simp [ha, ha']

theorem closed_torus : IsClosed (torus F : Set (G F)) :=
  (isClosed_eq (show Continuous fun a : G F => a 1 0 by fun_prop) continuous_const).inter
    (isClosed_eq (show Continuous fun a : G F => a 0 1 by fun_prop) continuous_const)

def diagonalPart (b : B F) : torus F :=
  ⟨GeneralLinearGroup.mkOfDetNeZero !![b.val 0 0, 0; 0, b.val 1 1]
    (by simpa [det_fin_two] using diagonal_ne b), rfl, rfl⟩

variable (F) in
def splitB : Parabolic (B F) (torus F) where
  le _ h := h.1
  proj := {
    toFun := diagonalPart
    map_one' := by
      apply Subtype.ext
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    map_mul' b c := by
      have hb : b.val 1 0 = 0 := b.property
      have hc : c.val 1 0 = 0 := c.property
      apply Subtype.ext
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagonalPart, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply,
          Fin.sum_univ_two, hb, hc] }
  retraction m := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact m.property.2.symm
    · exact m.property.1.symm
    · rfl

variable (F) in
abbrev eta := chi F 1 1

theorem eta_radical : (splitB F).proj.ker ≤ (eta F).ker := by
  intro b hb
  have h := MonoidHom.mem_ker.mp hb
  have ha : b.val 0 0 = 1 := congrArg (fun t : torus F => t.val 0 0) h
  have hd : b.val 1 1 = 1 := congrArg (fun t : torus F => t.val 1 1) h
  change weight 1 1 (b.val 0 0) (b.val 1 1) = 1
  simp [ha, hd, weight]

lemma sqrtQ_zpow (j : ℤ) : ((sqrtQ F : ℂ) ^ j) ^ 2 = (q F : ℂ) ^ j := by
  rw [← zpow_natCast, ← rzpow_mul, mul_comm, rzpow_mul, zpow_natCast, sqrtQ_sq]

theorem eta_square (b : B F) :
    (eta F b : ℂ) ^ 2 =
      ((distribHaarChar F (Units.mk0 (b.val 0 0) (diagonal_ne b).1) : ℝ) : ℂ) /
      ((distribHaarChar F (Units.mk0 (b.val 1 1) (diagonal_ne b).2) : ℝ) : ℂ) := by
  rw [BlockLocal.haar_val, BlockLocal.haar_val, NNReal.coe_zpow, NNReal.coe_zpow,
    Complex.ofReal_zpow, Complex.ofReal_zpow]
  change (weight 1 1 (b.val 0 0) (b.val 1 1) : ℂ) ^ 2 = _
  simp only [weight, one_mul, rzpow_neg, rinv_zpow, inv_inv, Units.val_mul,
    Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, mul_pow, rinv_pow,
    sqrtQ_zpow, NNReal.coe_natCast, Complex.ofReal_natCast, div_eq_mul_inv]
  rfl

variable (z₁ z₂ : ℂˣ)

variable (F) in
def torusChar : torus F →* ℂˣ := ((chi F z₁ z₂) / eta F).comp (splitB F).incl

lemma torusChar_apply (t : torus F) :
    torusChar F z₁ z₂ t =
      z₁ ^ (-(v F (t.val 0 0)).log) * z₂ ^ (-(v F (t.val 1 1)).log) := by
  change weight z₁ z₂ (t.val 0 0) (t.val 1 1) / weight 1 1 (t.val 0 0) (t.val 1 1) = _
  simp only [weight, mul_zpow, div_eq_mul_inv, one_mul]
  apply (mul_inv_eq_iff_eq_mul).mpr
  ac_rfl

variable (F) in
def unramified := twist (torusChar F z₁ z₂) (Representation.trivial ℂ (torus F) ℂ)

theorem torus_fixed (t : torus F) (ht : t.val ∈ K F) : torusChar F z₁ z₂ t = 1 := by
  rw [torusChar, MonoidHom.comp_apply, MonoidHom.div_apply, eta, chi_K _ _ _ ht,
    chi_K _ _ _ ht, div_one]

theorem smooth_unramified : Smooth (unramified F z₁ z₂) := by
  intro w
  refine ⟨(K F).comap (torus F).subtype,
    closed_torus.isClosedEmbedding_subtypeVal.isCompact_preimage compact_K,
    open_K.preimage continuous_subtype_val, ?_⟩
  intro t ht
  rw [unramified, twist_apply, torus_fixed _ _ t ht, Units.val_one, one_smul]
  rfl

theorem normalized_action : (splitB F).inflate (eta F) (unramified F z₁ z₂) =
    twist (chi F z₁ z₂) (Representation.trivial ℂ (B F) ℂ) := by
  apply MonoidHom.ext
  intro b
  apply LinearMap.ext
  intro x
  have he : torusChar F z₁ z₂ ((splitB F).proj b) = chi F z₁ z₂ b / eta F b := rfl
  rw [Parabolic.inflate_apply, unramified, twist_apply, he, smul_smul, ← Units.val_mul,
    mul_div_cancel, twist_apply]
  rfl

/-- The same principal series as in the spherical computation. -/
def principalAdjunction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (G F) V) (hρ : Smooth ρ) :
    IntertwiningMap ρ (principal F z₁ z₂) ≃ₗ[ℂ]
      IntertwiningMap ((splitB F).jacquet (eta F) ρ) (unramified F z₁ z₂) := by
  have e := (splitB F).firstAdjointness (eta F) ρ (unramified F z₁ z₂) eta_radical hρ
  unfold Parabolic.parabolicInduction at e
  rw [normalized_action] at e
  exact e

theorem smooth_borel_jacquet {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (G F) V) (hρ : Smooth ρ) :
    Smooth ((splitB F).jacquet (eta F) ρ) :=
  (splitB F).smooth_jacquet _ _ hρ closed_torus (chi_smooth 1 1)

end LFInfra.RepAuto.RankOne
