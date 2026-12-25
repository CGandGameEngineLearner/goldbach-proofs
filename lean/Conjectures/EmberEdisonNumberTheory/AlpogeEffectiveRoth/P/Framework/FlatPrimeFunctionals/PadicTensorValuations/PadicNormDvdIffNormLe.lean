module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.SInfIntegral

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m k : ℤ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

set_option linter.unusedSectionVars false

private theorem outOneLtLt : (1 : ℚ) < ℓ := by exact_mod_cast hℓ.out.one_lt

private theorem powStrictBound_119 (m : ℤ) : (0 : ℚ) < (ℓ : ℚ) ^ (-m) := zpow_pos (one_pos.trans outOneLtLt) _

private theorem powIdentity_755 (m k : ℤ) : (ℓ : ℚ) ^ (-(m + k)) = (ℓ : ℚ) ^ (-m) * (ℓ : ℚ) ^ (-k) := by
  rw [neg_add, zpow_add₀ (one_pos.trans outOneLtLt).ne']

private theorem padicNormLePadicValRat (c : ℚ) : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (padicNorm.eq_zpow_of_nonzero hc).le

namespace PadicNormCondition

theorem mono (h : PadicNormCondition ℓ m S) (hk : k ≤ m) : PadicNormCondition ℓ k S := fun x =>
  (h x).trans (zpow_le_zpow_right₀ outOneLtLt.le (neg_le_neg hk))

theorem mapNeZeroPowNeZero (h : Integral S) : PadicNormCondition ℓ 0 S := fun x => by
  obtain ⟨n, hn⟩ := h x
  simpa [hn] using padicNorm.of_int n

theorem mprInProof {ι : Type} {s : Finset ι} {t : ι → (∀ v, X v) → ℚ} (h : ∀ j ∈ s, PadicNormCondition ℓ m (t j)) :
    PadicNormCondition ℓ m (∑ j ∈ s, t j) := fun x => by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj => h j hj x) (powStrictBound_119 m).le

theorem add {S' : (∀ v, X v) → ℚ} (h : PadicNormCondition ℓ m S) (h' : PadicNormCondition ℓ m S') : PadicNormCondition ℓ m (S + S') := fun x =>
  padicNorm.nonarchimedean.trans (max_le (h x) (h' x))

theorem intermediateFieldGt {S' : (∀ v, X v) → ℚ} (h : PadicNormCondition ℓ m S) (h' : PadicNormCondition ℓ m S') : PadicNormCondition ℓ m (S - S') := fun x =>
  padicNorm.sub.trans (max_le (h x) (h' x))

protected theorem kroneckerMapEqTrace (hS : PadicNormCondition ℓ m S) (hT : PadicNormCondition ℓ k T) : PadicNormCondition ℓ (m + k) (tensorKroneckerProduct S T) := fun x => by
  rw [tensorKroneckerProduct, padicNorm.mul, powIdentity_755]
  exact mul_le_mul (hS _) (hT _) (padicNorm.nonneg _) (powStrictBound_119 m).le

theorem smulApplySmulEqMul_4 (h : PadicNormCondition ℓ m S) {c : ℚ} (hc : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-k)) : PadicNormCondition ℓ (m + k) (c • S) :=
  fun x => by
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, padicNorm.mul, powIdentity_755]
    exact mul_le_mul (h _) hc (padicNorm.nonneg _) (powStrictBound_119 m).le

theorem smul (h : PadicNormCondition ℓ m S) (c : ℚ) : PadicNormCondition ℓ (m + padicValRat ℓ c) (c • S) := h.smulApplySmulEqMul_4 (padicNormLePadicValRat c)

theorem padicNormSumLe (h : PadicNormCondition ℓ m T) (a : (∀ v, X v) → (∀ v, Y v) → ℤ) (hS : ∀ x, S x = ∑ z, a x z * T z) :
    PadicNormCondition ℓ m S := fun x => by
  rw [hS]
  refine padicNorm.sum_le' (fun z _ => ?_) (powStrictBound_119 m).le
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)

protected theorem maxInProof_3 (h : PadicNormCondition ℓ m T) (A : ∀ v, X v → Y v → ℤ) :
    PadicNormCondition ℓ m (applyTensorMaps (fun v a b => (A v a b : ℚ)) T) :=
  h.padicNormSumLe (fun x z => ∏ v, A v (x v) (z v)) fun x => by simp [applyTensorMaps]

theorem natAbsIff {b : ℕ} (h : PadicNormCondition ℓ b S) (hS : Integral S) (x : ∀ v, X v) : ∃ k : ℤ, S x = ℓ ^ b * k := by
  obtain ⟨n, hn⟩ := hS x
  obtain ⟨k, hk⟩ := padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k, by rw [hn, hk]; push_cast; rfl⟩

end PadicNormCondition

theorem existsExistsGePadicValRat (S : (∀ v, X v) → ℚ) : ∃ m, PadicNormCondition ℓ m S := by
  obtain ⟨m, hm⟩ := Finite.exists_ge fun x => padicValRat ℓ (S x)
  exact ⟨m, fun x => (padicNormLePadicValRat _).trans (zpow_le_zpow_right₀ outOneLtLt.le (neg_le_neg (hm x)))⟩

theorem padicValRatBound {ι : Type} [Fintype ι] {t : ι → (∀ v, X v) → ℚ} {m : ι → ℤ} (h : ∀ j, PadicNormCondition ℓ (m j) (t j))
    {x : ∀ v, X v} (hx : (∑ j, t j) x ≠ 0) : ∃ j, m j ≤ padicValRat ℓ ((∑ j, t j) x) := by
  by_contra hlt
  have := PadicNormCondition.mprInProof (s := univ) (fun j _ => (h j).mono (Int.add_one_le_of_lt (not_le.1 (not_exists.1 hlt j)))) x
  rw [padicNorm.eq_zpow_of_nonzero hx, zpow_le_zpow_iff_right₀ outOneLtLt] at this
  omega

private theorem denCoprime_2 {c : ℚ} (h : padicNorm ℓ c ≤ 1) : c.den.Coprime ℓ := by
  refine ((Nat.Prime.coprime_iff_not_dvd hℓ.out).2 fun hd => ?_).symm
  have hnum : padicNorm ℓ (c.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 fun hn =>
    hℓ.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes c.reduced (Int.natCast_dvd.1 hn) hd)
  rw [← Rat.mul_den_eq_num, padicNorm.mul] at hnum
  have := (mul_le_of_le_one_left (padicNorm.nonneg _) h).trans_lt ((padicNorm.nat_lt_one_iff _).2 hd)
  exact this.ne hnum

theorem PadicNormCondition.cNeNatAbs (h : PadicNormCondition ℓ 0 S) (b : ℕ) :
    ∃ M : ℕ, Integral ((M : ℚ) • S) ∧ PadicNormCondition ℓ b (S - (M : ℚ) • S) := by
  set d := ∏ x, (S x).den
  have hd : d.Coprime (ℓ ^ b) :=
    (Nat.Coprime.prod_left fun x _ => denCoprime_2 (by simpa using h x)).pow_right b
  have hφ : (ℓ ^ b).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hℓ.out.pos b)).ne'
  refine ⟨d ^ (ℓ ^ b).totient, fun x => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (dvd_prod_of_mem (fun x => (S x).den) (mem_univ x)).trans (dvd_pow_self d hφ)
    refine ⟨k * (S x).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hk, Int.cast_mul, ← Rat.den_mul_eq_num]
    push_cast
    ring
  · have hdvd := padicNorm.dvd_iff_norm_le.1 (Nat.ModEq.pow_totient hd).dvd
    simpa [sub_smul] using h.smulApplySmulEqMul_4 hdvd

end ArithmeticProofFramework.FlatRealization
