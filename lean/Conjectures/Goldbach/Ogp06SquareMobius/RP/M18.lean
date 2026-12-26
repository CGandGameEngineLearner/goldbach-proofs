import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M02
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M17

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M18.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open RamanujanPetersson
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Nebentypus.LevelRaiseGamma1
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open CongruenceSubgroup ModularForm
open RamanujanPeterssonGeneral
open scoped MatrixGroups ModularForm
private theorem zmod_intCast_eq_of_dvd {N M : ℕ} (hNM : N ∣ M)
    {a b : ℤ} (h : (a : ZMod M) = (b : ZMod M)) :
    (a : ZMod N) = (b : ZMod N) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  exact (Int.natCast_dvd_natCast.mpr hNM).trans h
theorem Gamma1_le_of_dvd {N M : ℕ} (hNM : N ∣ M) :
    Gamma1 M ≤ Gamma1 N := by
  intro A hA
  rw [Gamma1_mem] at hA ⊢
  constructor
  · have hM : ((A 0 0 : ℤ) : ZMod M) = ((1 : ℤ) : ZMod M) := by
      simpa only [Int.cast_one] using hA.1
    have hN := zmod_intCast_eq_of_dvd hNM hM
    simpa only [Int.cast_one] using hN
  constructor
  · have hM : ((A 1 1 : ℤ) : ZMod M) = ((1 : ℤ) : ZMod M) := by
      simpa only [Int.cast_one] using hA.2.1
    have hN := zmod_intCast_eq_of_dvd hNM hM
    simpa only [Int.cast_one] using hN
  · have hM : ((A 1 0 : ℤ) : ZMod M) = ((0 : ℤ) : ZMod M) := by
      simpa only [Int.cast_zero] using hA.2.2
    have hN := zmod_intCast_eq_of_dvd hNM hM
    simpa only [Int.cast_zero] using hN
theorem Gamma1_mapGL_le_of_dvd {N M : ℕ} (hNM : N ∣ M) :
    (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) ≤
      (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) := by
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨A, Gamma1_le_of_dvd hNM hA, rfl⟩
def restrictCFGamma1 {N M : ℕ} (hNM : N ∣ M) {k : ℤ}
    (f : CuspForm (Gamma1 N) k) : CuspForm (Gamma1 M) k :=
  restrictCF (Gamma1_mapGL_le_of_dvd hNM) f
@[simp] theorem restrictCFGamma1_apply {N M : ℕ} (hNM : N ∣ M) {k : ℤ}
    (f : CuspForm (Gamma1 N) k) (z : UpperHalfPlane) :
    restrictCFGamma1 hNM f z = f z := rfl
@[simp] theorem coeff_restrictCFGamma1 {N M : ℕ} (hNM : N ∣ M) {k : ℤ}
    (f : CuspForm (Gamma1 N) k) (n : ℕ) :
    coeff (restrictCFGamma1 hNM f) n = coeff f n := rfl
private theorem lower_right_isCoprime_level {M : ℕ} (A : SL(2, ℤ))
    (hA : A ∈ Gamma0 M) : IsCoprime (A 1 1 : ℤ) (M : ℤ) := by
  have hMc : (M : ℤ) ∣ (A 1 0 : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (Gamma0_mem.mp hA)
  obtain ⟨r, hr⟩ := hMc
  have hcd : IsCoprime (A 1 0 : ℤ) (A 1 1 : ℤ) :=
    ModularGroup.bottom_row_coprime A
  rcases hcd with ⟨a, b, hab⟩
  refine (show IsCoprime (M : ℤ) (A 1 1 : ℤ) from ⟨a * r, b, ?_⟩).symm
  rw [hr] at hab
  linear_combination hab
private theorem Gamma0_le_of_dvd {N M : ℕ} (hNM : N ∣ M) :
    Gamma0 M ≤ Gamma0 N := by
  intro A hA
  rw [Gamma0_mem] at hA ⊢
  have hM : (M : ℤ) ∣ (A 1 0 : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hA
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
    ((Int.natCast_dvd_natCast.mpr hNM).trans hM)
def restrictNebentypusCuspForm {N M : ℕ} [NeZero M] (hNM : N ∣ M)
    {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N k χ) :
    NebentypusCuspForm M k (DirichletCharacter.changeLevel hNM χ) where
  toCuspForm := restrictCFGamma1 hNM f.toCuspForm
  nebentypus := by
    intro A hA
    have hold := f.nebentypus A (Gamma0_le_of_dvd hNM hA)
    have hcop : IsCoprime (A 1 1 : ℤ) (M : ℤ) :=
      lower_right_isCoprime_level A hA
    have hχ := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hNM hcop
    rw [hχ]
    exact hold
@[simp] theorem coeffχ_restrictNebentypusCuspForm {N M : ℕ} [NeZero M]
    (hNM : N ∣ M) {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N k χ) (n : ℕ) :
    coeffχ (restrictNebentypusCuspForm hNM f) n = coeffχ f n := rfl
theorem isHeckeEigenformAtχ_restrict {N M : ℕ} [NeZero M]
    (hNM : N ∣ M) {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N k χ) (p : ℕ) (c : ℂ)
    (hpM : p.Coprime M) (he : IsHeckeEigenformAtχ f p c) :
    IsHeckeEigenformAtχ (restrictNebentypusCuspForm hNM f) p c := by
  have hcopZ : IsCoprime (p : ℤ) (M : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hpM
  have hχ := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hNM hcopZ
  have hχNat :
      (DirichletCharacter.changeLevel hNM χ) (p : ZMod M) =
        χ (p : ZMod N) := by
    exact_mod_cast hχ
  intro n
  simp only [coeffχ_restrictNebentypusCuspForm]
  rw [hχNat]
  exact he n
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.Parity
section
section
namespace RamanujanPeterssonNebentypus
open ModularForm UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
lemma neg_one_slash (f : UpperHalfPlane → ℂ) (k : ℤ) :
    (f ∣[k] (-1 : SL(2, ℤ))) = ((-1 : ℂ) ^ (-k)) • f := by
  ext z
  simp [ModularForm.SL_slash_apply, UpperHalfPlane.denom, mul_comm]
lemma parity_scalar_eq {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : HolomorphicNewform N k χ) :
    ((-1 : ℂ) ^ (-k)) = χ (-1) := by
  have hf0 : f.toCuspForm ≠ 0 := by
    intro hf
    have h1 := f.normalized
    rw [hf] at h1
    change (qExpansion 1 (0 : UpperHalfPlane → ℂ)).coeff 1 = 1 at h1
    simp [UpperHalfPlane.qExpansion_zero] at h1
  have hex : ∃ z : UpperHalfPlane, f.toCuspForm z ≠ 0 := by
    by_contra h
    push Not at h
    apply hf0
    ext z
    simpa using h z
  obtain ⟨z, hz⟩ := hex
  have hneb := congrFun (f.nebentypus (-1) (by simp [Gamma0])) z
  rw [neg_one_slash] at hneb
  simp only [Pi.smul_apply, smul_eq_mul] at hneb
  simpa [mul_left_cancel₀ hz] using (mul_right_cancel₀ hz hneb)
lemma even_weight_of_even_character {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : HolomorphicNewform N k χ) (hχ : χ.Even) : Even k := by
  rcases Int.even_or_odd k with hk | hk
  · exact hk
  · have h := parity_scalar_eq f
    rw [hχ, hk.neg.neg_one_zpow] at h
    norm_num at h
lemma odd_weight_of_odd_character {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : HolomorphicNewform N k χ) (hχ : χ.Odd) : Odd k := by
  rcases Int.even_or_odd k with hk | hk
  · have h := parity_scalar_eq f
    rw [hχ, hk.neg.neg_one_zpow] at h
    norm_num at h
  · exact hk
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.NebentypusParity
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open ModularForm UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
theorem character_neg_one_eq_weight_sign
    {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N k χ)
    (hf : f.toCuspForm ≠ 0) :
    χ (-1) = ((-1 : ℂ) ^ (-k)) := by
  have hex : ∃ z : UpperHalfPlane, f.toCuspForm z ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    ext z
    simpa using h z
  obtain ⟨z, hz⟩ := hex
  have hneb :=
    congrFun (f.nebentypus (-1) (by simp [Gamma0])) z
  rw [neg_one_slash] at hneb
  simp only [Pi.smul_apply, smul_eq_mul] at hneb
  simpa using (mul_right_cancel₀ hz hneb).symm
theorem character_neg_one_eq_centralScalar
    {N : ℕ} {χ : DirichletCharacter ℂ N}
    (w : ℕ)
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hf : f.toCuspForm ≠ 0) :
    χ (-1) = centralScalar w := by
  rw [character_neg_one_eq_weight_sign f hf]
  unfold centralScalar
  rw [neg_one_zpow_eq_ite, neg_one_pow_eq_ite]
  congr 1
  apply propext
  constructor
  · rintro ⟨a, ha⟩
    have hi : Even (w : ℤ) := by
      refine ⟨-a - 1, ?_⟩
      omega
    exact_mod_cast hi
  · rintro ⟨a, rfl⟩
    refine ⟨-(a : ℤ) - 1, ?_⟩
    push_cast
    ring
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.LinearAlgebra.HeckeSeqAux
section
section
namespace RamanujanPeterssonGeneral
def hsScalar (q t d : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => t
  | (n + 2) => t * hsScalar q t d (n + 1) - q * d * hsScalar q t d n
theorem hsScalar_eq_pow_add_pow (q t d α β : ℂ) (h1 : α + β = t) (h2 : α * β = q * d) (n : ℕ) :
    hsScalar q t d n = α ^ n + β ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hsScalar]; norm_num
  | one => simp [hsScalar, h1]
  | more n ih1 ih2 =>
    rw [hsScalar, ih1, ih2, ← h1, ← h2]; ring
theorem exists_roots (q t d : ℂ) : ∃ y : ℂ × ℂ, y.1 + y.2 = t ∧ y.1 * y.2 = q * d := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (t ^ 2 - 4 * (q * d))
  refine ⟨((t + s) / 2, (t - s) / 2), by ring, ?_⟩
  simp only
  linear_combination (1 / 4 : ℂ) * hs
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem heckeSeq_intertwine (φ : V →ₗ[ℂ] W) (T D : V →ₗ[ℂ] V) (T' D' : W →ₗ[ℂ] W) (p : ℕ) (k : ℤ)
    (hT : φ ∘ₗ T = T' ∘ₗ φ) (hD : φ ∘ₗ D = D' ∘ₗ φ) (n : ℕ) :
    φ ∘ₗ heckeSeq T D p k n = heckeSeq T' D' p k n ∘ₗ φ := by
  induction n using Nat.twoStepInduction with
  | zero => ext x; simp [heckeSeq]
  | one => simpa [heckeSeq] using hT
  | more n ih1 ih2 =>
    rw [heckeSeq, heckeSeq]
    ext x
    have a := congr($ih1 x)
    have b := congr($ih2 x)
    have c := congr($hT (heckeSeq T D p k (n + 1) x))
    have d := congr($hD (heckeSeq T D p k n x))
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
      map_smul] at a b c d ⊢
    rw [c, d, a, b]
theorem heckeSeq_scalar (c d : ℂ) (p : ℕ) (k : ℤ) (n : ℕ) :
    heckeSeq (c • (LinearMap.id : V →ₗ[ℂ] V)) (d • LinearMap.id) p k n
      = hsScalar ((p : ℂ) ^ (k - 1)) c d n • LinearMap.id := by
  induction n using Nat.twoStepInduction with
  | zero => simp [heckeSeq, hsScalar]
  | one => simp [heckeSeq, hsScalar]
  | more n ih1 ih2 =>
    rw [heckeSeq, ih1, ih2, hsScalar]
    ext x
    simp [mul_smul, sub_smul]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.LinearAlgebra.HeckeSeqTrace
section
section
namespace RamanujanPeterssonGeneral
open Module Submodule
section aux
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
theorem span_le_comap_of_eigen (T : V →ₗ[ℂ] V) {v : V} {c : ℂ} (h : T v = c • v) :
    span ℂ {v} ≤ (span ℂ {v}).comap T := by
  intro x hx
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
  rw [mem_comap, map_smul, h, smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_span_singleton_self v))
theorem commute_mapQ {N : Submodule ℂ V} {T D : V →ₗ[ℂ] V} (hc : Commute T D)
    (hT : N ≤ N.comap T) (hD : N ≤ N.comap D) :
    Commute (N.mapQ N T hT) (N.mapQ N D hD) := by
  have : ∀ x : V, (N.mapQ N T hT * N.mapQ N D hD) (N.mkQ x) = (N.mapQ N D hD * N.mapQ N T hT) (N.mkQ x) := by
    intro x
    have := LinearMap.congr_fun hc.eq x
    simp only [Module.End.mul_apply, mapQ_apply, mkQ_apply] at this ⊢
    rw [this]
  exact LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    exact this x
theorem exists_common_eigenvector [FiniteDimensional ℂ V] [Nontrivial V] (T D : V →ₗ[ℂ] V)
    (hc : Commute T D) : ∃ w : V, w ≠ 0 ∧ ∃ t d : ℂ, T w = t • w ∧ D w = d • w := by
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue T
  let E := Module.End.eigenspace T t
  have hE : ∀ x ∈ E, D x ∈ E := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have := LinearMap.congr_fun hc.eq x
    simp only [Module.End.mul_apply] at this
    rw [this, hx, map_smul]
  haveI : Nontrivial E := ht.exists_hasEigenvector.elim fun w hw =>
    ⟨⟨w, hw.1⟩, 0, fun h => hw.2 (congrArg Subtype.val h)⟩
  obtain ⟨d, hd⟩ := Module.End.exists_eigenvalue (D.restrict hE)
  obtain ⟨w, hw⟩ := hd.exists_hasEigenvector
  refine ⟨(w : V), fun h => hw.2 (Subtype.ext h), t, d, Module.End.mem_eigenspace_iff.mp w.2, ?_⟩
  have := congrArg Subtype.val hw.apply_eq_smul
  simpa using this
end aux
variable (p : ℕ) (k : ℤ)
theorem trace_heckeSeq_split {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Tp D : V →ₗ[ℂ] V) (v : V) (hv : v ≠ 0) (c d : ℂ) (hT : Tp v = c • v) (hD : D v = d • v)
    (n : ℕ) :
    LinearMap.trace ℂ V (heckeSeq Tp D p k n) =
      hsScalar ((p : ℂ) ^ (k - 1)) c d n +
        LinearMap.trace ℂ (V ⧸ span ℂ {v})
          (heckeSeq ((span ℂ {v}).mapQ _ Tp (span_le_comap_of_eigen Tp hT))
            ((span ℂ {v}).mapQ _ D (span_le_comap_of_eigen D hD)) p k n) := by
  set N := span ℂ {v} with hN
  have hT' := span_le_comap_of_eigen Tp hT
  have hD' := span_le_comap_of_eigen D hD
  have rT : ∀ x ∈ N, Tp x = c • x := by
    intro x hx
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
    rw [map_smul, hT, smul_comm]
  have rD : ∀ x ∈ N, D x = d • x := by
    intro x hx
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
    rw [map_smul, hD, smul_comm]
  have h1 : Tp ∘ₗ N.subtype = N.subtype ∘ₗ (c • LinearMap.id) := by
    ext x; simp [rT x x.2]
  have h2 : D ∘ₗ N.subtype = N.subtype ∘ₗ (d • LinearMap.id) := by
    ext x; simp [rD x x.2]
  have h3 : N.mkQ ∘ₗ Tp = N.mapQ N Tp hT' ∘ₗ N.mkQ := by ext x; simp
  have h4 : N.mkQ ∘ₗ D = N.mapQ N D hD' ∘ₗ N.mkQ := by ext x; simp
  have e1 := heckeSeq_intertwine N.subtype (c • LinearMap.id) (d • LinearMap.id) Tp D p k
    h1.symm h2.symm n
  have e2 := heckeSeq_intertwine N.mkQ Tp D (N.mapQ N Tp hT') (N.mapQ N D hD') p k h3 h4 n
  haveI : Nontrivial N := ⟨⟨⟨v, mem_span_singleton_self v⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have hfr : finrank ℂ N = 1 := finrank_span_singleton hv
  rw [LinearMap.trace_eq_add_of_exact (R := ℂ) (i := N.subtype) (π := N.mkQ)
    N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
    (fN := heckeSeq (c • LinearMap.id) (d • LinearMap.id) p k n)
    (fQ := heckeSeq (N.mapQ N Tp hT') (N.mapQ N D hD') p k n) e1.symm e2]
  congr 1
  rw [heckeSeq_scalar, map_smul, LinearMap.trace_id, hfr]
  simp
theorem exists_multiset_trace_aux : ∀ (m : ℕ) {V : Type _} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V], finrank ℂ V = m → ∀ (Tp D : V →ₗ[ℂ] V), Commute Tp D →
    ∃ M : Multiset (ℂ × ℂ), ∀ n, LinearMap.trace ℂ V (heckeSeq Tp D p k n) =
      (M.map fun x => hsScalar ((p : ℂ) ^ (k - 1)) x.1 x.2 n).sum := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ _ _ hm Tp D hc
    rcases subsingleton_or_nontrivial V with hs | hnt
    · refine ⟨0, fun n => ?_⟩
      have : heckeSeq Tp D p k n = 0 := Subsingleton.elim _ _
      simp [this]
    · obtain ⟨w, hw, t, d, hT, hD⟩ := exists_common_eigenvector Tp D hc
      have hlt : finrank ℂ (V ⧸ span ℂ {w}) < m := by
        rw [← hm]
        have := Submodule.finrank_quotient_add_finrank (span ℂ {w}) (R := ℂ)
        have h1 : finrank ℂ (span ℂ {w}) = 1 := finrank_span_singleton hw
        omega
      obtain ⟨M, hM⟩ := ih _ hlt rfl
        ((span ℂ {w}).mapQ _ Tp (span_le_comap_of_eigen Tp hT))
        ((span ℂ {w}).mapQ _ D (span_le_comap_of_eigen D hD))
        (commute_mapQ hc _ _)
      refine ⟨(t, d) ::ₘ M, fun n => ?_⟩
      rw [trace_heckeSeq_split p k Tp D w hw t d hT hD n, hM n]
      simp
theorem exists_multiset_trace_heckeSeq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (Tp D : V →ₗ[ℂ] V) (hc : Commute Tp D) (p : ℕ) (k : ℤ) (c : ℂ)
    (v : V) (hv : v ≠ 0) (hTv : Tp v = c • v) (hDv : D v = v) :
    ∃ A : Multiset ℂ, (∀ n, LinearMap.trace ℂ V (heckeSeq Tp D p k n) = (A.map (· ^ n)).sum) ∧
      ∃ α β : ℂ, α + β = c ∧ α * β = (p : ℂ) ^ (k - 1) ∧ ({α, β} : Multiset ℂ) ≤ A := by
  have hD1 : D v = (1 : ℂ) • v := by rw [hDv, one_smul]
  set N := span ℂ {v} with hN
  obtain ⟨M, hM⟩ := exists_multiset_trace_aux p k (finrank ℂ (V ⧸ N)) (V := V ⧸ N) rfl
    (N.mapQ _ Tp (span_le_comap_of_eigen Tp hTv)) (N.mapQ _ D (span_le_comap_of_eigen D hD1))
    (commute_mapQ hc _ _)
  have hr : ∀ x : ℂ × ℂ, ∃ y : ℂ × ℂ, y.1 + y.2 = x.1 ∧ y.1 * y.2 = (p : ℂ) ^ (k - 1) * x.2 :=
    fun x => exists_roots _ x.1 x.2
  choose r hr1 hr2 using hr
  refine ⟨{(r (c, 1)).1, (r (c, 1)).2} +
    M.bind (fun x => ({(r x).1, (r x).2} : Multiset ℂ)), ?_, (r (c, 1)).1, (r (c, 1)).2,
    hr1 (c, 1), by simpa using hr2 (c, 1), Multiset.le_add_right _ _⟩
  intro n
  rw [trace_heckeSeq_split p k Tp D v hv c 1 hTv hD1 n, hM n,
    hsScalar_eq_pow_add_pow _ c 1 _ _ (hr1 (c, 1)) (hr2 (c, 1))]
  have key : (M.map fun x => hsScalar ((p : ℂ) ^ (k - 1)) x.1 x.2 n).sum =
      (M.map fun x => (r x).1 ^ n + (r x).2 ^ n).sum :=
    congrArg Multiset.sum (Multiset.map_congr rfl fun x _ =>
      hsScalar_eq_pow_add_pow _ x.1 x.2 _ _ (hr1 x) (hr2 x) n)
  rw [key]
  simp [Multiset.map_bind, Multiset.sum_bind]
  ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.HeckeSeqTrace
section
section
namespace RamanujanPeterssonNebentypus
open Module Submodule
open RamanujanPeterssonGeneral
theorem exists_multiset_trace_heckeSeq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (Tp D : V →ₗ[ℂ] V) (hc : Commute Tp D) (p : ℕ) (k : ℤ)
    (c d : ℂ) (v : V) (hv : v ≠ 0) (hTv : Tp v = c • v) (hDv : D v = d • v) :
    ∃ A : Multiset ℂ,
      (∀ n, LinearMap.trace ℂ V (heckeSeq Tp D p k n) = (A.map (· ^ n)).sum) ∧
      ∃ α β : ℂ, α + β = c ∧ α * β = (p : ℂ) ^ (k - 1) * d ∧
        ({α, β} : Multiset ℂ) ≤ A := by
  set S := span ℂ {v} with hS
  obtain ⟨M, hM⟩ := RamanujanPeterssonGeneral.exists_multiset_trace_aux p k
    (finrank ℂ (V ⧸ S)) (V := V ⧸ S) rfl
    (S.mapQ _ Tp (RamanujanPeterssonGeneral.span_le_comap_of_eigen Tp hTv))
    (S.mapQ _ D (RamanujanPeterssonGeneral.span_le_comap_of_eigen D hDv))
    (RamanujanPeterssonGeneral.commute_mapQ hc _ _)
  have hr : ∀ x : ℂ × ℂ, ∃ y : ℂ × ℂ,
      y.1 + y.2 = x.1 ∧ y.1 * y.2 = (p : ℂ) ^ (k - 1) * x.2 :=
    fun x => RamanujanPeterssonGeneral.exists_roots _ x.1 x.2
  choose r hr1 hr2 using hr
  refine ⟨{(r (c, d)).1, (r (c, d)).2} +
    M.bind (fun x => ({(r x).1, (r x).2} : Multiset ℂ)), ?_,
    (r (c, d)).1, (r (c, d)).2, hr1 (c, d), hr2 (c, d),
    Multiset.le_add_right _ _⟩
  intro n
  rw [RamanujanPeterssonGeneral.trace_heckeSeq_split p k Tp D v hv c d hTv hDv n, hM n,
    RamanujanPeterssonGeneral.hsScalar_eq_pow_add_pow _ c d _ _ (hr1 (c, d)) (hr2 (c, d))]
  have key : (M.map fun x => RamanujanPeterssonGeneral.hsScalar
      ((p : ℂ) ^ (k - 1)) x.1 x.2 n).sum =
      (M.map fun x => (r x).1 ^ n + (r x).2 ^ n).sum :=
    congrArg Multiset.sum (Multiset.map_congr rfl fun x _ =>
      RamanujanPeterssonGeneral.hsScalar_eq_pow_add_pow _ x.1 x.2 _ _
        (hr1 x) (hr2 x) n)
  rw [key]
  simp [Multiset.map_bind, Multiset.sum_bind]
  ring
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.NebentypusRootScale
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open Module Submodule
open RamanujanPeterssonGeneral
theorem exists_multiset_trace_heckeSeq_nebentypus_scaled
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Tp D : V →ₗ[ℂ] V) (hc : Commute Tp D)
    (p : ℕ) (hcop : p.Coprime N) (k : ℤ) (c : ℂ)
    (v : V) (hv : v ≠ 0)
    (hTv : Tp v = ((χ p)⁻¹ * c) • v)
    (hDv : D v = (χ p)⁻¹ • v) :
    ∃ (B : Multiset ℂ) (α β α₀ β₀ : ℂ),
      (∀ n,
        (B.map (· ^ n)).sum =
          (χ p) ^ n * LinearMap.trace ℂ V (heckeSeq Tp D p k n)) ∧
      α = χ p * α₀ ∧ β = χ p * β₀ ∧
      α + β = c ∧
      α * β = χ p * (p : ℂ) ^ (k - 1) ∧
      ‖α‖ = ‖α₀‖ ∧ ‖β‖ = ‖β₀‖ ∧
      ({α, β} : Multiset ℂ) ≤ B := by
  have hunit : IsUnit ((p : ℕ) : ZMod N) :=
    (ZMod.isUnit_iff_coprime p N).2 hcop
  have hχ0 : χ p ≠ 0 := (hunit.map χ).ne_zero
  have hχnorm : ‖χ p‖ = 1 := by
    simpa [ZMod.coe_unitOfCoprime] using
      χ.unit_norm_eq_one (ZMod.unitOfCoprime p hcop)
  obtain ⟨A, htrace, α₀, β₀, hsum, hprod, hsub⟩ :=
    exists_multiset_trace_heckeSeq Tp D hc p k
      ((χ p)⁻¹ * c) ((χ p)⁻¹) v hv hTv hDv
  let B : Multiset ℂ := A.map (fun z => χ p * z)
  refine ⟨B, χ p * α₀, χ p * β₀, α₀, β₀, ?_, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hscale (S : Multiset ℂ) :
        ((S.map (fun z => χ p * z)).map (· ^ n)).sum =
          (χ p) ^ n * (S.map (· ^ n)).sum := by
      induction S using Multiset.induction_on with
      | empty => simp
      | @cons a S ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_pow]
          ring
    rw [show B = A.map (fun z => χ p * z) from rfl, hscale A, htrace n]
  · calc
      χ p * α₀ + χ p * β₀ = χ p * (α₀ + β₀) := by ring
      _ = χ p * ((χ p)⁻¹ * c) := by rw [hsum]
      _ = c := by field_simp
  · calc
      (χ p * α₀) * (χ p * β₀) =
          (χ p) ^ 2 * (α₀ * β₀) := by ring
      _ = (χ p) ^ 2 * ((p : ℂ) ^ (k - 1) * (χ p)⁻¹) := by rw [hprod]
      _ = χ p * (p : ℂ) ^ (k - 1) := by field_simp
  · rw [norm_mul, hχnorm, one_mul]
  · rw [norm_mul, hχnorm, one_mul]
  · change ({χ p * α₀, χ p * β₀} : Multiset ℂ) ≤
      A.map (fun z => χ p * z)
    simpa using Multiset.map_le_map hsub
theorem exists_nebentypus_roots_of_raw_bounds
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (p : ℕ) (hcop : p.Coprime N) (k : ℤ) (c : ℂ)
    (α₀ β₀ r : ℂ)
    (hsum : α₀ + β₀ = (χ p)⁻¹ * c)
    (hprod : α₀ * β₀ = (p : ℂ) ^ (k - 1) * (χ p)⁻¹)
    (hα : ‖α₀‖ ≤ ‖r‖) (hβ : ‖β₀‖ ≤ ‖r‖) :
    ∃ α β : ℂ,
      α + β = c ∧ α * β = χ p * (p : ℂ) ^ (k - 1) ∧
      ‖α‖ ≤ ‖r‖ ∧ ‖β‖ ≤ ‖r‖ := by
  have hunit : IsUnit ((p : ℕ) : ZMod N) :=
    (ZMod.isUnit_iff_coprime p N).2 hcop
  have hχ0 : χ p ≠ 0 := (hunit.map χ).ne_zero
  have hχnorm : ‖χ p‖ = 1 := by
    simpa [ZMod.coe_unitOfCoprime] using
      χ.unit_norm_eq_one (ZMod.unitOfCoprime p hcop)
  refine ⟨χ p * α₀, χ p * β₀, ?_, ?_, ?_, ?_⟩
  · calc
      χ p * α₀ + χ p * β₀ = χ p * (α₀ + β₀) := by ring
      _ = χ p * ((χ p)⁻¹ * c) := by rw [hsum]
      _ = c := by field_simp
  · calc
      (χ p * α₀) * (χ p * β₀) =
          (χ p) ^ 2 * (α₀ * β₀) := by ring
      _ = (χ p) ^ 2 * ((p : ℂ) ^ (k - 1) * (χ p)⁻¹) := by rw [hprod]
      _ = χ p * (p : ℂ) ^ (k - 1) := by field_simp
  · simpa [norm_mul, hχnorm] using hα
  · simpa [norm_mul, hχnorm] using hβ
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Analysis.PowerSumPolyAux
section
section
namespace RamanujanPeterssonGeneral
open Finset
theorem norm_sum_pow_le (A : Multiset ℂ) (ρ : ℝ) (hA : ∀ γ ∈ A, ‖γ‖ ≤ ρ) (n : ℕ) :
    ‖(A.map (· ^ n)).sum‖ ≤ Multiset.card A * ρ ^ n := by
  induction A using Multiset.induction with
  | empty => simp
  | cons a A ih =>
    have h1 := ih (fun γ hγ => hA γ (Multiset.mem_cons_of_mem hγ))
    have h2 : ‖a ^ n‖ ≤ ρ ^ n := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hA a (Multiset.mem_cons_self _ _)) n
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    calc _ ≤ ‖a ^ n‖ + ‖(A.map (· ^ n)).sum‖ := norm_add_le _ _
      _ ≤ _ := by nlinarith
theorem exists_lt_bound (s : ℝ) (T : Multiset ℂ) (hT : ∀ γ ∈ T, ‖γ‖ < s) :
    ∃ ρ < s, ∀ γ ∈ T, ‖γ‖ ≤ ρ := by
  induction T using Multiset.induction with
  | empty => exact ⟨s - 1, by linarith, by simp⟩
  | cons a T ih =>
    obtain ⟨ρ, hρ, h⟩ := ih (fun γ hγ => hT γ (Multiset.mem_cons_of_mem hγ))
    refine ⟨max ρ ‖a‖, max_lt hρ (hT a (Multiset.mem_cons_self _ _)), ?_⟩
    intro γ hγ
    rcases Multiset.mem_cons.1 hγ with rfl | hγ
    · exact le_max_right _ _
    · exact (h γ hγ).trans (le_max_left _ _)
theorem sum_pow_mul_geom (W : Multiset ℂ) (c : ℂ) (N : ℕ) :
    ∑ n ∈ range N, (W.map (· ^ (n + 1))).sum * c ^ (n + 1)
      = (W.map fun w => ∑ n ∈ range N, (w * c) ^ (n + 1)).sum := by
  induction W using Multiset.induction with
  | empty => simp
  | cons a W ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, Finset.sum_add_distrib, ih,
      mul_pow]
theorem sum_ite_eq (W : Multiset ℂ) (w0 : ℂ) (N : ℕ) :
    (W.map fun w => if w = w0 then (N : ℂ) else 0).sum = (Multiset.count w0 W : ℂ) * N := by
  induction W using Multiset.induction with
  | empty => simp
  | cons a W ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : a = w0
    · subst h; simp; ring
    · simp [h, Ne.symm h]
theorem norm_geom_le (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, z ^ (n + 1)‖ ≤ 2 / ‖1 - z‖ := by
  have hne : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz1))
  have : ∑ n ∈ range N, z ^ (n + 1) = z * ((z ^ N - 1) / (z - 1)) := by
    simp_rw [pow_succ', ← Finset.mul_sum, geom_sum_eq hz1]
  have hb : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [hz]; norm_num
  rw [this, norm_mul, hz, one_mul, norm_div, norm_sub_rev z 1]
  gcongr
theorem false_of_unimodular_powerSum_poly (W : Multiset ℂ) (hW : ∀ w ∈ W, ‖w‖ = 1) (w0 : ℂ)
    (hw0 : w0 ∈ W) (K q : ℝ) (d : ℕ) (hK0 : 0 ≤ K) (hq : q < 1) (hq0 : 0 ≤ q)
    (h : ∀ n : ℕ, 1 ≤ n → ‖(W.map (· ^ n)).sum‖ ≤ K * ((n : ℝ) + 1) ^ d * q ^ n) : False := by
  have hw0n : ‖w0‖ = 1 := hW w0 hw0
  have hw00 : w0 ≠ 0 := by intro h; simp [h] at hw0n
  set c := w0⁻¹ with hc
  have hSsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d * q ^ (n + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ d * q ^ n) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one d (by
        rw [Real.norm_of_nonneg hq0]; exact hq))
  obtain ⟨S, hSle⟩ : ∃ S : ℝ, ∀ N : ℕ,
      ∑ n ∈ range N, (((n + 1 : ℕ) : ℝ) ^ d * q ^ (n + 1)) ≤ S :=
    ⟨_, fun N => hSsum.sum_le_tsum _ (fun n _ => by positivity)⟩
  set B : ℝ := (W.map fun w => 2 / ‖1 - w * c‖).sum with hB
  have hcnt : 1 ≤ Multiset.count w0 W := Multiset.one_le_count_iff_mem.2 hw0
  have hK : ∀ N : ℕ, ‖∑ n ∈ range N, (W.map (· ^ (n + 1))).sum * c ^ (n + 1)‖ ≤ K * 2 ^ d * S := by
    intro N
    calc _ ≤ ∑ n ∈ range N, ‖(W.map (· ^ (n + 1))).sum * c ^ (n + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ range N, K * 2 ^ d * (((n + 1 : ℕ) : ℝ) ^ d * q ^ (n + 1)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, norm_pow, hc, norm_inv, hw0n]
        have h1 := h (n + 1) (by omega)
        have h2 : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
        have h3 : (((n + 1 : ℕ) : ℝ) + 1) ^ d ≤ 2 ^ d * ((n + 1 : ℕ) : ℝ) ^ d := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 d
        have hq' : 0 ≤ q ^ (n + 1) := by positivity
        calc _ ≤ K * (((n + 1 : ℕ) : ℝ) + 1) ^ d * q ^ (n + 1) := by simpa using h1
          _ ≤ K * (2 ^ d * ((n + 1 : ℕ) : ℝ) ^ d) * q ^ (n + 1) := by gcongr
          _ = _ := by ring
      _ = K * 2 ^ d * ∑ n ∈ range N, (((n + 1 : ℕ) : ℝ) ^ d * q ^ (n + 1)) := by
        rw [Finset.mul_sum]
      _ ≤ K * 2 ^ d * S := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hSle N
  obtain ⟨N, hN⟩ := exists_nat_gt (K * 2 ^ d * S + B)
  have hdiff : ‖(W.map fun w => ∑ n ∈ range N, (w * c) ^ (n + 1)).sum
      - (W.map fun w => if w = w0 then (N : ℂ) else 0).sum‖ ≤ B := by
    rw [← Multiset.sum_map_sub]
    refine (norm_multiset_sum_le _).trans ?_
    rw [hB, Multiset.map_map]
    refine Multiset.sum_map_le_sum_map _ _ fun w hw => ?_
    simp only [Function.comp_apply]
    by_cases hww : w = w0
    · subst hww
      have : w * c = 1 := by rw [hc]; field_simp
      simp [this]
    · simp only [hww, ite_false, sub_zero]
      apply norm_geom_le
      · rw [norm_mul, hc, norm_inv, hW w hw, hw0n]; simp
      · intro h1
        apply hww
        have : w = w0 := by
          calc w = w * c * w0 := by rw [hc]; field_simp
            _ = w0 := by rw [h1, one_mul]
        exact this
  rw [← sum_pow_mul_geom, sum_ite_eq] at hdiff
  have h3 : ‖((Multiset.count w0 W : ℂ) * N)‖ ≤ ‖∑ n ∈ range N, (W.map (· ^ (n + 1))).sum * c ^ (n + 1)‖
      + ‖∑ n ∈ range N, (W.map (· ^ (n + 1))).sum * c ^ (n + 1) - (Multiset.count w0 W : ℂ) * N‖ := by
    have := norm_sub_le (∑ n ∈ range N, (W.map (· ^ (n + 1))).sum * c ^ (n + 1))
      (∑ n ∈ range N, (W.map (· ^ (n + 1))).sum * c ^ (n + 1) - (Multiset.count w0 W : ℂ) * N)
    simpa using this
  have h4 : ‖((Multiset.count w0 W : ℂ) * N)‖ = Multiset.count w0 W * N := by
    rw [norm_mul]; simp
  have h5 : (1 : ℝ) ≤ Multiset.count w0 W := by exact_mod_cast hcnt
  have := hK N
  have h6 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h7 : (N : ℝ) ≤ Multiset.count w0 W * N := by nlinarith
  generalize K * 2 ^ d * S = A at hN this
  linarith
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Analysis.PowerSumPoly
section
section
namespace RamanujanPeterssonGeneral
theorem norm_le_of_powerSum_poly (L M : Multiset ℂ) (R : ℕ → ℂ) (C r : ℝ) (d : ℕ) (hr : 0 ≤ r)
    (hM : ∀ γ ∈ M, ‖γ‖ ≤ r) (hR : ∀ n, 1 ≤ n → ‖R n‖ ≤ C * (n + 1) ^ d * r ^ n)
    (h : ∀ n, 1 ≤ n → (L.map (· ^ n)).sum = (M.map (· ^ n)).sum + R n) :
    ∀ γ ∈ L, ‖γ‖ ≤ r := by
  intro γ0 hγ0
  by_contra hlt
  push Not at hlt
  set C' := max C 0 with hC'
  have hC : 0 ≤ C' := le_max_right _ _
  obtain ⟨γ1, hγ1, hmax⟩ := Finset.exists_max_image L.toFinset (fun γ => ‖γ‖)
    ⟨γ0, Multiset.mem_toFinset.2 hγ0⟩
  rw [Multiset.mem_toFinset] at hγ1
  have hmax' : ∀ γ ∈ L, ‖γ‖ ≤ ‖γ1‖ := fun γ hγ => hmax γ (Multiset.mem_toFinset.2 hγ)
  set s := ‖γ1‖ with hs
  have hsr : r < s := hlt.trans_le (hmax' γ0 hγ0)
  have hs0 : 0 < s := hr.trans_lt hsr
  set Ls := L.filter (fun γ => ‖γ‖ = s) with hLs
  set T := L.filter (fun γ => ¬ ‖γ‖ = s) with hT
  have hLT : Ls + T = L := Multiset.filter_add_not _ _
  obtain ⟨ρ, hρ, hρT⟩ := exists_lt_bound s T (fun γ hγ => by
    rw [hT, Multiset.mem_filter] at hγ
    exact lt_of_le_of_ne (hmax' γ hγ.1) hγ.2)
  set ρ' := max ρ r with hρ'
  have hρ's : ρ' < s := max_lt hρ hsr
  have hrρ : r ≤ ρ' := le_max_right _ _
  have hρ'0 : 0 ≤ ρ' := hr.trans hrρ
  set W := Ls.map (fun γ => γ / (s : ℂ)) with hW
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  refine false_of_unimodular_powerSum_poly W ?_ (γ1 / s) ?_
    (Multiset.card M + C' + Multiset.card T) (ρ' / s) d (by positivity) ((div_lt_one hs0).2 hρ's)
    (by positivity) ?_
  · intro w hw
    obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 hw
    rw [hLs, Multiset.mem_filter] at hγ
    rw [norm_div, hγ.2, Complex.norm_real, Real.norm_of_nonneg hs0.le]; exact div_self hs0.ne'
  · exact Multiset.mem_map.2 ⟨γ1, by rw [hLs, Multiset.mem_filter]; exact ⟨hγ1, rfl⟩, rfl⟩
  · intro n hn
    have e1 : (W.map (· ^ n)).sum = (Ls.map (· ^ n)).sum / (s : ℂ) ^ n := by
      rw [hW, Multiset.map_map]
      have e : ∀ a : ℂ, (a / (s : ℂ)) ^ n = a ^ n * ((s : ℂ) ^ n)⁻¹ := by
        intro a; rw [div_pow, div_eq_mul_inv]
      simp only [Function.comp_apply, e]
      rw [Multiset.sum_map_mul_right, div_eq_mul_inv]
    have e2 : (Ls.map (· ^ n)).sum = (M.map (· ^ n)).sum + R n - (T.map (· ^ n)).sum := by
      have := h n hn
      rw [← hLT, Multiset.map_add, Multiset.sum_add] at this
      linear_combination this
    have b1 := norm_sum_pow_le M ρ' (fun γ hγ => (hM γ hγ).trans hrρ) n
    have b2 := norm_sum_pow_le T ρ' (fun γ hγ => (hρT γ hγ).trans (le_max_left _ _)) n
    have hp : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
    have hρn : 0 ≤ ρ' ^ n := by positivity
    have b1' : ‖(M.map (· ^ n)).sum‖ ≤ Multiset.card M * (((n : ℝ) + 1) ^ d * ρ' ^ n) :=
      b1.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have b2' : ‖(T.map (· ^ n)).sum‖ ≤ Multiset.card T * (((n : ℝ) + 1) ^ d * ρ' ^ n) :=
      b2.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have b3 : ‖R n‖ ≤ C' * (((n : ℝ) + 1) ^ d * ρ' ^ n) := by
      calc ‖R n‖ ≤ C * ((n + 1) ^ d * r ^ n) := by simpa [mul_assoc] using hR n hn
        _ ≤ C' * ((n + 1) ^ d * r ^ n) := by gcongr; exact le_max_left _ _
        _ ≤ _ := by gcongr
    have b4 : ‖(Ls.map (· ^ n)).sum‖ ≤
        (Multiset.card M + C' + Multiset.card T) * (((n : ℝ) + 1) ^ d * ρ' ^ n) := by
      rw [e2]
      calc _ ≤ ‖(M.map (· ^ n)).sum‖ + ‖R n‖ + ‖(T.map (· ^ n)).sum‖ :=
            (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ _ := by linarith
    rw [e1, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le, div_pow,
      ← mul_div_assoc, mul_assoc]
    gcongr
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.NebentypusAssembly
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open Module Submodule
open RamanujanPeterssonGeneral
theorem norm_nebentypus_eigenvalue_le_of_powerSum_comparison
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Tp D : V →ₗ[ℂ] V) (hcomm : Commute Tp D)
    (p : ℕ) (hcop : p.Coprime N) (k : ℤ) (c : ℂ)
    (v : V) (hv : v ≠ 0)
    (hTv : Tp v = ((χ p)⁻¹ * c) • v)
    (hDv : D v = (χ p)⁻¹ • v)
    (oriented : ℕ → ℂ) (K L M : Multiset ℂ)
    (Cmod Cgeom r : ℝ) (dmod dgeom : ℕ)
    (hCmod : 0 ≤ Cmod) (hCgeom : 0 ≤ Cgeom) (hr : 0 ≤ r)
    (hK : K ≤ L)
    (hM : ∀ γ ∈ M, ‖γ‖ ≤ r)
    (hmod : ∀ n, 1 ≤ n →
      ‖LinearMap.trace ℂ V (heckeSeq Tp D p k n) + 2 * oriented n -
          2 * (K.map (· ^ n)).sum‖ ≤
        Cmod * (n + 1) ^ dmod * r ^ n)
    (hgeom : ∀ n, 1 ≤ n →
      ‖oriented n -
          ((L.map (· ^ n)).sum - (M.map (· ^ n)).sum)‖ ≤
        Cgeom * (n + 1) ^ dgeom * r ^ n) :
    ‖c‖ ≤ 2 * r := by
  obtain ⟨B, α, β, α₀, β₀, htrace, hα, hβ, hsum, hprod,
      hnormα, hnormβ, hsub⟩ :=
    exists_multiset_trace_heckeSeq_nebentypus_scaled χ Tp D hcomm p hcop k c
      v hv hTv hDv
  obtain ⟨L', rfl⟩ := Multiset.le_iff_exists_add.mp hK
  have hχnorm : ‖χ p‖ = 1 := by
    simpa [ZMod.coe_unitOfCoprime] using
      χ.unit_norm_eq_one (ZMod.unitOfCoprime p hcop)
  have hscale (S : Multiset ℂ) (n : ℕ) :
      (((S.map (fun z => χ p * z)).map (· ^ n)).sum) =
        (χ p) ^ n * (S.map (· ^ n)).sum := by
    induction S using Multiset.induction_on with
    | empty => simp
    | @cons z S ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_pow]
        ring
  have hMscaled : ∀ γ ∈ M.map (fun z => χ p * z), ‖γ‖ ≤ r := by
    intro γ hγ
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hγ
    simpa [norm_mul, hχnorm] using hM z hz
  let rawTrace : ℕ → ℂ := fun n =>
    (χ p) ^ n *
      (LinearMap.trace ℂ V (heckeSeq Tp D p k n) +
        2 * ((L'.map (· ^ n)).sum - (M.map (· ^ n)).sum))
  have hR : ∀ n, 1 ≤ n →
      ‖rawTrace n‖ ≤ (Cmod + 2 * Cgeom) *
        (n + 1) ^ (max dmod dgeom) * r ^ n := by
    intro n hn
    have hm := hmod n hn
    have hg := hgeom n hn
    have he :
        LinearMap.trace ℂ V (heckeSeq Tp D p k n) +
            2 * ((L'.map (· ^ n)).sum - (M.map (· ^ n)).sum) =
          (LinearMap.trace ℂ V (heckeSeq Tp D p k n) +
              2 * oriented n - 2 * (K.map (· ^ n)).sum) -
            2 * (oriented n -
              (((K + L').map (· ^ n)).sum - (M.map (· ^ n)).sum)) := by
      simp only [Multiset.map_add, Multiset.sum_add]
      ring
    have hn1 : (1 : ℝ) ≤ n + 1 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hpwmod : ((n : ℝ) + 1) ^ dmod ≤
        ((n : ℝ) + 1) ^ (max dmod dgeom) :=
      pow_le_pow_right₀ hn1 (le_max_left _ _)
    have hpwgeom : ((n : ℝ) + 1) ^ dgeom ≤
        ((n : ℝ) + 1) ^ (max dmod dgeom) :=
      pow_le_pow_right₀ hn1 (le_max_right _ _)
    have hrn : 0 ≤ r ^ n := pow_nonneg hr n
    dsimp only [rawTrace]
    rw [norm_mul, norm_pow, hχnorm, one_pow, one_mul, he]
    calc
      _ ≤ ‖LinearMap.trace ℂ V (heckeSeq Tp D p k n) +
              2 * oriented n - 2 * (K.map (· ^ n)).sum‖ +
            ‖2 * (oriented n -
              (((K + L').map (· ^ n)).sum - (M.map (· ^ n)).sum))‖ :=
        norm_sub_le _ _
      _ = ‖LinearMap.trace ℂ V (heckeSeq Tp D p k n) +
              2 * oriented n - 2 * (K.map (· ^ n)).sum‖ +
            2 * ‖oriented n -
              (((K + L').map (· ^ n)).sum - (M.map (· ^ n)).sum)‖ := by
        rw [norm_mul]
        norm_num
      _ ≤ Cmod * (n + 1) ^ dmod * r ^ n +
            2 * (Cgeom * (n + 1) ^ dgeom * r ^ n) := by
        gcongr
      _ ≤ (Cmod + 2 * Cgeom) *
            (n + 1) ^ (max dmod dgeom) * r ^ n := by
        have hm' : Cmod * (n + 1) ^ dmod * r ^ n ≤
            Cmod * (n + 1) ^ (max dmod dgeom) * r ^ n := by
          gcongr
        have hg' : Cgeom * (n + 1) ^ dgeom * r ^ n ≤
            Cgeom * (n + 1) ^ (max dmod dgeom) * r ^ n := by
          gcongr
        nlinarith
  have hpowers : ∀ n, 1 ≤ n →
      (((B + L'.map (fun z => χ p * z) +
          L'.map (fun z => χ p * z)).map (· ^ n)).sum) =
        (((M.map (fun z => χ p * z) +
          M.map (fun z => χ p * z)).map (· ^ n)).sum) + rawTrace n := by
    intro n hn
    simp only [Multiset.map_add, Multiset.sum_add, htrace n,
      hscale, rawTrace]
    ring
  have hbound := norm_le_of_powerSum_poly
    (B + L'.map (fun z => χ p * z) + L'.map (fun z => χ p * z))
    (M.map (fun z => χ p * z) + M.map (fun z => χ p * z)) rawTrace
    (Cmod + 2 * Cgeom) r (max dmod dgeom) hr
    (fun γ hγ => by
      rcases Multiset.mem_add.mp hγ with hγ | hγ <;>
        exact hMscaled γ hγ)
    hR hpowers
  have hαr : ‖α‖ ≤ r := hbound α (by
    apply Multiset.mem_add.mpr
    left
    apply Multiset.mem_add.mpr
    left
    exact Multiset.mem_of_le hsub (by simp))
  have hβr : ‖β‖ ≤ r := hbound β (by
    apply Multiset.mem_add.mpr
    left
    apply Multiset.mem_add.mpr
    left
    exact Multiset.mem_of_le hsub (by simp))
  rw [← hsum]
  calc
    ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
    _ ≤ 2 * r := by linarith
end RamanujanPeterssonNebentypus
end
end
