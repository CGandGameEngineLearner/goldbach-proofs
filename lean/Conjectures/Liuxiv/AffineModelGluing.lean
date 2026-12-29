import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Tower

/-!
# Prototype verification for AffineModelGluing
(Jihao Liu, liuxiv:2612.0205v1, §4 Theorem 4.1, p. 22: gluing affine models C = C₀ ∩ C_v)
-/

namespace Liuxiv.AffineModelGluing

open scoped TensorProduct

section GluingData

variable {R Rhat Rz Rhatz : Type*}
variable [CommRing R] [CommRing Rhat] [CommRing Rz] [CommRing Rhatz]
variable [Algebra R Rhat] [Algebra R Rz] [Algebra R Rhatz]
variable [Algebra Rhat Rhatz] [Algebra Rz Rhatz]
variable [IsScalarTower R Rhat Rhatz] [IsScalarTower R Rz Rhatz]

/-- Axioms for a formal gluing pair `(R, R̂)` along an element `z : R` (liuxiv:2612.0205v1, p. 22):
`z` is regular on `R` and `R̂`, `R → R̂` is injective, and `R/z^n R ≃ R̂/z^n R̂` for all `n`. -/
structure IsGluingPair (z : R) (Rhat : Type*) [CommRing Rhat] [Algebra R Rhat] : Prop where
  reg_base : IsSMulRegular R z
  reg_hat : IsSMulRegular Rhat (algebraMap R Rhat z)
  inj_base : Function.Injective (algebraMap R Rhat)
  mod_surj : ∀ (n : ℕ) (r : Rhat), ∃ (a : R) (b : Rhat),
    r = algebraMap R Rhat a + (algebraMap R Rhat z) ^ n * b
  mod_inj : ∀ (n : ℕ) (a : R) (b : Rhat),
    algebraMap R Rhat a = (algebraMap R Rhat z) ^ n * b → z ^ n ∣ a

variable {z : R} [IsLocalization.Away z Rz] [IsLocalization.Away (algebraMap R Rhat z) Rhatz]

omit [Algebra R Rhatz] [IsScalarTower R Rhat Rhatz] in
private lemma algebraMap_hat_injective (h : IsGluingPair z Rhat) :
    Function.Injective (algebraMap Rhat Rhatz) := by
  refine IsLocalization.injective (M := Submonoid.powers (algebraMap R Rhat z)) (S := Rhatz) ?_
  rintro _ ⟨n, rfl⟩
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro y hy; exact h.reg_hat.pow n (by simpa [mul_comm] using hy)
  · intro y hy; exact h.reg_hat.pow n (by simpa [mul_comm] using hy)

/-- Exactness at the middle of `0 → R → R[1/z] ⊕ R̂ → R̂[1/z] → 0`:
an element of `R[1/z]` and an element of `R̂` agree in `R̂[1/z]` iff they come from a unique `a : R`
(liuxiv:2612.0205v1, §4 Theorem 4.1, p. 22). -/
theorem ring_gluing_exact_iff (h : IsGluingPair z Rhat) (x : Rz) (y : Rhat) :
    algebraMap Rz Rhatz x = algebraMap Rhat Rhatz y ↔
      ∃! a : R, algebraMap R Rz a = x ∧ algebraMap R Rhat a = y := by
  constructor
  · intro heq
    obtain ⟨a₀, n, hx⟩ : ∃ (a₀ : R) (n : ℕ), x * algebraMap R Rz (z ^ n) = algebraMap R Rz a₀ := by
      obtain ⟨⟨a₀, ⟨_, n, rfl⟩⟩, hmk⟩ := IsLocalization.surj (Submonoid.powers z) x
      exact ⟨a₀, n, hmk⟩
    have hmul_Rhatz :
        algebraMap Rhat Rhatz (y * (algebraMap R Rhat z) ^ n) =
        algebraMap Rhat Rhatz (algebraMap R Rhat a₀) := by
      have h1 : algebraMap Rz Rhatz (x * algebraMap R Rz (z ^ n)) =
          algebraMap Rz Rhatz (algebraMap R Rz a₀) := congrArg (algebraMap Rz Rhatz) hx
      rw [map_mul, heq, ← IsScalarTower.algebraMap_apply R Rz Rhatz,
        ← IsScalarTower.algebraMap_apply R Rz Rhatz,
        IsScalarTower.algebraMap_apply R Rhat Rhatz,
        IsScalarTower.algebraMap_apply R Rhat Rhatz, map_pow, ← map_mul] at h1
      exact h1
    have hmul_Rhat : y * (algebraMap R Rhat z) ^ n = algebraMap R Rhat a₀ :=
      algebraMap_hat_injective (R := R) (Rhat := Rhat) (Rhatz := Rhatz) h hmul_Rhatz
    obtain ⟨a, ha⟩ := h.mod_inj n a₀ y (by rw [← hmul_Rhat, mul_comm])
    have hy_eq : algebraMap R Rhat a = y := by
      apply (h.reg_hat.pow n)
      change (algebraMap R Rhat z) ^ n * algebraMap R Rhat a = (algebraMap R Rhat z) ^ n * y
      rw [← map_pow, ← map_mul, ← ha, ← hmul_Rhat, mul_comm, map_pow]
    refine ⟨a, ⟨?_, hy_eq⟩, ?_⟩
    · have hreg_z : IsUnit (algebraMap R Rz (z ^ n)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (S := Rz) z).pow n
      apply hreg_z.mul_right_cancel
      rw [hx, ha, map_mul, mul_comm]
    · rintro a' ⟨_, ha'⟩
      exact h.inj_base (ha'.trans hy_eq.symm)
  · rintro ⟨a, ⟨rfl, rfl⟩, _⟩
    rw [← IsScalarTower.algebraMap_apply R Rz Rhatz,
      ← IsScalarTower.algebraMap_apply R Rhat Rhatz]

/-- Surjectivity of `R[1/z] ⊕ R̂ → R̂[1/z]` (liuxiv:2612.0205v1, §4 Theorem 4.1, p. 22). -/
theorem ring_gluing_surj (h : IsGluingPair z Rhat) (w : Rhatz) :
    ∃ (x : Rz) (y : Rhat), algebraMap Rz Rhatz x - algebraMap Rhat Rhatz y = w := by
  obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hw⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R Rhat z)) w
  obtain ⟨a, b, hab⟩ := h.mod_surj n r
  let x : Rz := IsLocalization.mk' Rz a (⟨z ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers z)
  refine ⟨x, -b, ?_⟩
  have hunit : IsUnit (algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Rhatz) (algebraMap R Rhat z)).pow n
  apply hunit.mul_right_cancel
  have hw' : w * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ n) = algebraMap Rhat Rhatz r := hw
  rw [sub_mul, hw', map_neg, neg_mul, sub_neg_eq_add, ← map_mul]
  have hx_mul : algebraMap Rz Rhatz x * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ n) =
      algebraMap Rhat Rhatz (algebraMap R Rhat a) := by
    have hxspec : x * algebraMap R Rz (z ^ n) = algebraMap R Rz a := by
      have hsp := IsLocalization.mk'_spec' Rz a (⟨z ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers z)
      simpa [x, mul_comm] using hsp
    have := congrArg (algebraMap Rz Rhatz) hxspec
    rw [map_mul, ← IsScalarTower.algebraMap_apply R Rz Rhatz,
      ← IsScalarTower.algebraMap_apply R Rz Rhatz,
      IsScalarTower.algebraMap_apply R Rhat Rhatz,
      IsScalarTower.algebraMap_apply R Rhat Rhatz, map_pow] at this
    exact this
  rw [hx_mul, ← map_add, hab, mul_comm b]

end GluingData

section ModuleGluing

variable {R Rhat Rz Rhatz L : Type*}
variable [CommRing R] [CommRing Rhat] [CommRing Rz] [CommRing Rhatz]
variable [Algebra R Rhat] [Algebra R Rz] [Algebra R Rhatz]
variable [Algebra Rhat Rhatz] [Algebra Rz Rhatz]
variable [IsScalarTower R Rhat Rhatz] [IsScalarTower R Rz Rhatz]
variable [AddCommGroup L] [Module R L] [Module Rhat L] [Module Rz L] [Module Rhatz L]
variable [IsScalarTower R Rhat L] [IsScalarTower R Rz L] [IsScalarTower R Rhatz L]
variable [IsScalarTower Rhat Rhatz L] [IsScalarTower Rz Rhatz L]

/-- The glued `R`-submodule `C = C₀ ∩ C_v` inside the ambient `R̂[1/z]`-module `L`. -/
def gluedSubmodule (M₀ : Submodule Rz L) (Mv : Submodule Rhat L) : Submodule R L :=
  M₀.restrictScalars R ⊓ Mv.restrictScalars R

/-- Canonical inclusion `gluedSubmodule M₀ Mv →ₗ[R] M₀`. -/
def gluedToAway (M₀ : Submodule Rz L) (Mv : Submodule Rhat L) :
    gluedSubmodule (R := R) M₀ Mv →ₗ[R] M₀ where
  toFun x := ⟨x.1, x.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Clearing denominators: every element of `M₀` lands in `M₀ ∩ Mv` after multiplying by `z^n`
(liuxiv:2612.0205v1, p. 22). -/
theorem clear_denom_mem {z : R} (M₀ : Submodule Rz L) (Mv : Submodule Rhat L)
    (hMv_clear : ∀ w : L, ∃ n : ℕ, z ^ n • w ∈ Mv) (x : M₀) :
    ∃ n : ℕ, z ^ n • x.1 ∈ gluedSubmodule (R := R) M₀ Mv := by
  obtain ⟨n, hn⟩ := hMv_clear x.1
  refine ⟨n, ?_, hn⟩
  have : z ^ n • x.1 = algebraMap R Rz (z ^ n) • x.1 := (algebraMap_smul Rz (z ^ n) x.1).symm
  rw [this]
  exact M₀.smul_mem _ x.2

/-- `M₀` is the localization of `C = M₀ ∩ Mv` away from `z` (`C[1/z] = C₀`, p. 22). -/
theorem isLocalizedModule_away_glued {z : R} [IsLocalization.Away z Rz]
    (M₀ : Submodule Rz L) (Mv : Submodule Rhat L)
    (hMv_clear : ∀ w : L, ∃ n : ℕ, z ^ n • w ∈ Mv) :
    IsLocalizedModule.Away z (gluedToAway (R := R) M₀ Mv) := by
  refine IsLocalizedModule.Away.mk ?_ ?_ ?_
  · obtain ⟨u, hu'⟩ := IsLocalization.Away.algebraMap_isUnit (S := Rz) z
    refine ⟨⟨algebraMap R (Module.End R M₀) z,
      { toFun := fun x => ((u⁻¹ : Rzˣ) : Rz) • x
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun r x => by
          change ((u⁻¹ : Rzˣ) : Rz) • (r • x) = r • (((u⁻¹ : Rzˣ) : Rz) • x)
          rw [smul_comm] }, ?_, ?_⟩, rfl⟩
    · ext x
      change z • (((u⁻¹ : Rzˣ) : Rz) • x.1) = x.1
      rw [← algebraMap_smul Rz z, ← hu', ← mul_smul, Units.mul_inv, one_smul]
    · ext x
      change ((u⁻¹ : Rzˣ) : Rz) • (z • x.1) = x.1
      rw [← algebraMap_smul Rz z, ← hu', ← mul_smul, Units.inv_mul, one_smul]
  · intro x
    obtain ⟨n, hn⟩ := clear_denom_mem (R := R) M₀ Mv hMv_clear x
    exact ⟨n, ⟨z ^ n • x.1, hn⟩, Subtype.ext rfl⟩
  · intro x y hxy
    refine ⟨0, ?_⟩
    simp only [pow_zero, one_smul]
    exact Subtype.ext (congrArg (fun t : M₀ => t.1) hxy)

/-- Canonical `R̂`-linear base-change map `R̂ ⊗[R] (M₀ ∩ Mv) →ₗ[R̂] Mv`. -/
def baseChangeMap (M₀ : Submodule Rz L) (Mv : Submodule Rhat L) :
    Rhat ⊗[R] gluedSubmodule (R := R) M₀ Mv →ₗ[Rhat] Mv :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r =>
        { toFun := fun x => ⟨r • x.1, Mv.smul_mem r x.2.2⟩
          map_add' := fun x y => Subtype.ext (smul_add r x.1 y.1)
          map_smul' := fun a x => Subtype.ext (by
            change r • (a • x.1) = a • (r • x.1)
            rw [smul_comm]) }
      map_add' := fun r₁ r₂ => by
        ext x
        exact add_smul r₁ r₂ x.1
      map_smul' := fun r₁ r₂ => by
        ext x
        exact mul_smul r₁ r₂ x.1 }

@[simp]
lemma baseChangeMap_tmul (M₀ : Submodule Rz L) (Mv : Submodule Rhat L)
    (r : Rhat) (x : gluedSubmodule (R := R) M₀ Mv) :
    (baseChangeMap (R := R) M₀ Mv (r ⊗ₜ[R] x) : L) = r • x.1 := rfl

/-- Canonical `R̂[1/z]`-linear map `R̂[1/z] ⊗[R[1/z]] M₀ →ₗ[R̂[1/z]] L`. -/
def awayBaseChangeMap (M₀ : Submodule Rz L) :
    Rhatz ⊗[Rz] M₀ →ₗ[Rhatz] L :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun w =>
        { toFun := fun x => w • x.1
          map_add' := fun x y => smul_add w x.1 y.1
          map_smul' := fun s x => by
            change w • (s • x.1) = s • (w • x.1)
            rw [smul_comm] }
      map_add' := fun w₁ w₂ => by ext x; exact add_smul w₁ w₂ x.1
      map_smul' := fun w₁ w₂ => by ext x; exact mul_smul w₁ w₂ x.1 }

@[simp]
lemma awayBaseChangeMap_tmul (M₀ : Submodule Rz L) (w : Rhatz) (x : M₀) :
    awayBaseChangeMap (Rhatz := Rhatz) M₀ (w ⊗ₜ[Rz] x) = w • x.1 := rfl

/-- Surjectivity of `R̂ ⊗[R] (M₀ ∩ Mv) → Mv` by mod-`z^N` approximation (liuxiv:2612.0205v1, p. 22). -/
theorem baseChangeMap_surjective {z : R} [IsLocalization.Away z Rz]
    [IsLocalization.Away (algebraMap R Rhat z) Rhatz]
    (h : IsGluingPair z Rhat) (M₀ : Submodule Rz L) (Mv : Submodule Rhat L)
    (hM0_span : Submodule.span Rhatz (M₀ : Set L) = ⊤)
    (hMv_clear : ∀ w : L, ∃ n : ℕ, z ^ n • w ∈ Mv) :
    Function.Surjective (baseChangeMap (R := R) M₀ Mv) := by
  classical
  intro y
  have hy_mem : y.1 ∈ Submodule.span Rhatz ((gluedSubmodule (R := R) M₀ Mv : Submodule R L) : Set L) := by
    have hle : Submodule.span Rhatz (M₀ : Set L) ≤
        Submodule.span Rhatz ((gluedSubmodule (R := R) M₀ Mv : Submodule R L) : Set L) := by
      rw [Submodule.span_le]
      intro x hxM0
      obtain ⟨n, hzn⟩ := clear_denom_mem (R := R) M₀ Mv hMv_clear ⟨x, hxM0⟩
      have hu : IsUnit (algebraMap R Rhatz (z ^ n)) := by
        rw [map_pow, IsScalarTower.algebraMap_apply R Rhat Rhatz]
        exact (IsLocalization.Away.algebraMap_isUnit (S := Rhatz) (algebraMap R Rhat z)).pow n
      obtain ⟨u, hu'⟩ := hu
      have hx_eq : x = ((u⁻¹ : Rhatzˣ) : Rhatz) • (z ^ n • x) := by
        rw [← algebraMap_smul Rhatz (z ^ n) x, ← hu', ← mul_smul, Units.inv_mul, one_smul]
      rw [hx_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hzn)
    exact hle (hM0_span.symm ▸ Submodule.mem_top)
  rw [Submodule.mem_span_set] at hy_mem
  obtain ⟨f, hsupp, hsum⟩ := hy_mem
  have hcoeff : ∀ c ∈ f.support, ∃ (r : Rhat) (n : ℕ),
      f c * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ n) = algebraMap Rhat Rhatz r := by
    intro c _
    obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R Rhat z)) (f c)
    exact ⟨r, n, hr⟩
  choose r_of n_of hr_of using hcoeff
  let N : ℕ := f.support.sup (fun c => if hc : c ∈ f.support then n_of c hc else 0)
  let s_of : ∀ c ∈ f.support, Rhat := fun c hc =>
    r_of c hc * (algebraMap R Rhat z) ^ (N - n_of c hc)
  have hs_spec : ∀ c (hc : c ∈ f.support),
      f c * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ N) = algebraMap Rhat Rhatz (s_of c hc) := by
    intro c hc
    have hle : n_of c hc ≤ N := by
      have h1 : (if hc' : c ∈ f.support then n_of c hc' else 0) ≤ N :=
        Finset.le_sup (f := fun c => if hc : c ∈ f.support then n_of c hc else 0) hc
      split_ifs at h1
      exact h1
    have hN : N = n_of c hc + (N - n_of c hc) := (Nat.add_sub_cancel' hle).symm
    conv_lhs => rw [hN, pow_add, map_mul, ← mul_assoc, hr_of c hc]
    rw [← map_mul]
  have happrox : ∀ c (hc : c ∈ f.support), ∃ (a : R) (b : Rhat),
      s_of c hc = algebraMap R Rhat a + (algebraMap R Rhat z) ^ N * b :=
    fun c hc => h.mod_surj N (s_of c hc)
  choose a_of b_of hab_of using happrox
  let u_z : Rzˣ := (IsLocalization.Away.algebraMap_isUnit (S := Rz) z).unit
  let invzN_Rz : Rz := ((u_z⁻¹ : Rzˣ) : Rz) ^ N
  have hinvzN_Rz : invzN_Rz * algebraMap R Rz (z ^ N) = 1 := by
    simp only [invzN_Rz, map_pow, ← mul_pow]
    have h1 : ((u_z⁻¹ : Rzˣ) : Rz) * algebraMap R Rz z = 1 := by
      have hu : (u_z : Rz) = algebraMap R Rz z :=
        (IsLocalization.Away.algebraMap_isUnit (S := Rz) z).unit_spec
      rw [← hu]
      exact Units.inv_mul u_z
    rw [h1, one_pow]
  let cstar : L := ∑ c ∈ f.support.attach,
    (algebraMap R Rz (a_of c.1 c.2) * invzN_Rz) • c.1
  have hterm_eq : ∀ c (hc : c ∈ f.support),
      f c • c = (algebraMap R Rz (a_of c hc) * invzN_Rz) • c + (b_of c hc) • c := by
    intro c hc
    have hu : IsUnit (algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ N)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Rhatz) (algebraMap R Rhat z)).pow N
    have hscalar : f c = algebraMap Rz Rhatz (algebraMap R Rz (a_of c hc) * invzN_Rz) +
        algebraMap Rhat Rhatz (b_of c hc) := by
      apply hu.mul_right_cancel
      rw [hs_spec c hc, hab_of c hc, map_add, add_mul, map_mul]
      congr 1
      · have hmap : algebraMap Rz Rhatz (algebraMap R Rz (z ^ N)) =
            algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ N) := by
          rw [← IsScalarTower.algebraMap_apply R Rz Rhatz,
            IsScalarTower.algebraMap_apply R Rhat Rhatz, map_pow]
        rw [← hmap, ← map_mul, mul_assoc, hinvzN_Rz, mul_one,
          ← IsScalarTower.algebraMap_apply R Rz Rhatz,
          IsScalarTower.algebraMap_apply R Rhat Rhatz]
      · rw [mul_comm]
    rw [hscalar, add_smul, algebraMap_smul, algebraMap_smul]
  have hy_decomp : y.1 = cstar + ∑ c ∈ f.support.attach, (b_of c.1 c.2) • c.1 := by
    rw [← hsum, Finsupp.sum]
    rw [← Finset.sum_attach (s := f.support) (f := fun c => f c • c)]
    simp only [cstar, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => hterm_eq c.1 c.2
  have hcstar_M0 : cstar ∈ M₀ := by
    refine M₀.sum_mem fun c _ => ?_
    exact M₀.smul_mem _ (hsupp c.2).1
  have hcstar_Mv : cstar ∈ Mv := by
    have hsub : cstar = y.1 - ∑ c ∈ f.support.attach, (b_of c.1 c.2) • c.1 := by
      rw [hy_decomp, add_sub_cancel_right]
    rw [hsub]
    refine Mv.sub_mem y.2 (Mv.sum_mem fun c _ => ?_)
    exact Mv.smul_mem _ (hsupp c.2).2
  let cstar_glued : gluedSubmodule (R := R) M₀ Mv := ⟨cstar, hcstar_M0, hcstar_Mv⟩
  refine ⟨(1 : Rhat) ⊗ₜ[R] cstar_glued +
    ∑ c ∈ f.support.attach, (b_of c.1 c.2) ⊗ₜ[R] ⟨c.1, hsupp c.2⟩, ?_⟩
  apply Subtype.ext
  rw [map_add, Submodule.coe_add, baseChangeMap_tmul, one_smul, map_sum, Submodule.coe_sum]
  simpa [cstar_glued] using hy_decomp.symm

/-- Flatness of `C` over `R` together with `z`-regularity on `R̂` implies `z`-regularity on `R̂ ⊗[R] C`
(liuxiv:2612.0205v1, p. 22). -/
theorem isSMulRegular_baseChange_of_flat {z : R} (hreg : IsSMulRegular Rhat (algebraMap R Rhat z))
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Flat R M] :
    IsSMulRegular (Rhat ⊗[R] M) z := by
  intro t₁ t₂ ht
  have hlin : LinearMap.rTensor M (LinearMap.lsmul R Rhat z) t₁ =
      LinearMap.rTensor M (LinearMap.lsmul R Rhat z) t₂ := by
    have h1 : ∀ t : Rhat ⊗[R] M, LinearMap.rTensor M (LinearMap.lsmul R Rhat z) t = z • t := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul r m =>
        simp [LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
      | add x y ihx ihy => simp [map_add, smul_add, ihx, ihy]
    rwa [h1 t₁, h1 t₂]
  have hinj_base : Function.Injective (LinearMap.lsmul R Rhat z) := by
    intro r₁ r₂ hr
    apply hreg
    simpa [Algebra.smul_def] using hr
  exact Module.Flat.rTensor_preserves_injective_linearMap _ hinj_base hlin

omit [IsScalarTower R Rhatz L] in
/-- Injectivity of `R̂ ⊗[R] (M₀ ∩ Mv) → Mv` when `R̂ ⊗[R] (M₀ ∩ Mv)` is `z`-torsion-free and
`R̂[1/z] ⊗[R[1/z]] M₀ → L` is injective (liuxiv:2612.0205v1, p. 22). -/
theorem baseChangeMap_injective {z : R} [IsLocalization.Away z Rz]
    [IsLocalization.Away (algebraMap R Rhat z) Rhatz]
    (M₀ : Submodule Rz L) (Mv : Submodule Rhat L)
    (hMv_clear : ∀ w : L, ∃ n : ℕ, z ^ n • w ∈ Mv)
    (hreg_tensor : IsSMulRegular (Rhat ⊗[R] gluedSubmodule (R := R) M₀ Mv) z)
    (hM0_inj : Function.Injective (awayBaseChangeMap (Rhatz := Rhatz) M₀)) :
    Function.Injective (baseChangeMap (R := R) M₀ Mv) := by
  let C := gluedSubmodule (R := R) M₀ Mv
  let T := Rhat ⊗[R] C
  let Tloc := LocalizedModule (Submonoid.powers z) T
  let ι : T →ₗ[R] (Rhatz ⊗[Rz] M₀) :=
    TensorProduct.lift
      { toFun := fun r =>
          { toFun := fun c => (algebraMap Rhat Rhatz r) ⊗ₜ[Rz] (⟨c.1, c.2.1⟩ : M₀)
            map_add' := fun c₁ c₂ => by
              change (algebraMap Rhat Rhatz r) ⊗ₜ[Rz] ((⟨c₁.1, c₁.2.1⟩ : M₀) + ⟨c₂.1, c₂.2.1⟩) = _
              rw [TensorProduct.tmul_add]
            map_smul' := fun a c => by
              have hsub : (⟨(a • c).1, (a • c).2.1⟩ : M₀) = algebraMap R Rz a • (⟨c.1, c.2.1⟩ : M₀) :=
                Subtype.ext (algebraMap_smul Rz a c.1).symm
              change (algebraMap Rhat Rhatz r) ⊗ₜ[Rz] (⟨(a • c).1, (a • c).2.1⟩ : M₀) =
                a • ((algebraMap Rhat Rhatz r) ⊗ₜ[Rz] (⟨c.1, c.2.1⟩ : M₀))
              rw [hsub, TensorProduct.tmul_smul, algebraMap_smul] }
        map_add' := fun r₁ r₂ => by
          ext c
          change (algebraMap Rhat Rhatz (r₁ + r₂)) ⊗ₜ[Rz] (⟨c.1, c.2.1⟩ : M₀) =
            (algebraMap Rhat Rhatz r₁) ⊗ₜ[Rz] (⟨c.1, c.2.1⟩ : M₀) +
            (algebraMap Rhat Rhatz r₂) ⊗ₜ[Rz] (⟨c.1, c.2.1⟩ : M₀)
          rw [map_add, TensorProduct.add_tmul]
        map_smul' := fun a r => by
          ext c
          change (algebraMap Rhat Rhatz (a • r)) ⊗ₜ[Rz] (⟨c.1, c.2.1⟩ : M₀) =
            a • ((algebraMap Rhat Rhatz r) ⊗ₜ[Rz] (⟨c.1, c.2.1⟩ : M₀))
          rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R Rhat Rhatz,
            ← Algebra.smul_def, TensorProduct.smul_tmul'] }
  have hcomp_L : ∀ t : T, awayBaseChangeMap (Rhatz := Rhatz) M₀ (ι t) =
      (baseChangeMap (R := R) M₀ Mv t : L) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul r c =>
      change (algebraMap Rhat Rhatz r) • c.1 = r • c.1
      rw [algebraMap_smul]
    | add x y ihx ihy =>
      rw [map_add, map_add, map_add, Submodule.coe_add, ihx, ihy]
  have hRhatz_surj : ∀ w : Rhatz, ∃ (r : Rhat) (k : ℕ),
      w * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ k) = algebraMap Rhat Rhatz r := by
    intro w
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R Rhat z)) w
    exact ⟨r, k, hr⟩
  let pairFn : Rhatz → M₀ → Tloc := fun w x =>
    let r := Classical.choose (hRhatz_surj w)
    let k := Classical.choose (Classical.choose_spec (hRhatz_surj w))
    let n := Classical.choose (clear_denom_mem (R := R) M₀ Mv hMv_clear x)
    let c : C := ⟨z ^ n • x.1, Classical.choose_spec (clear_denom_mem (R := R) M₀ Mv hMv_clear x)⟩
    LocalizedModule.mk (r ⊗ₜ[R] c) (⟨z ^ (k + n), ⟨k + n, rfl⟩⟩ : Submonoid.powers z)
  have hpair_eq : ∀ (w : Rhatz) (x : M₀) (r : Rhat) (k n : ℕ) (c : C),
      w * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ k) = algebraMap Rhat Rhatz r →
      c.1 = z ^ n • x.1 →
      pairFn w x = LocalizedModule.mk (r ⊗ₜ[R] c) (⟨z ^ (k + n), ⟨k + n, rfl⟩⟩ : Submonoid.powers z) := by
    intro w x r k n c hr hc
    dsimp only [pairFn]
    set r' := Classical.choose (hRhatz_surj w)
    set k' := Classical.choose (Classical.choose_spec (hRhatz_surj w))
    set hr' := Classical.choose_spec (Classical.choose_spec (hRhatz_surj w))
    set n' := Classical.choose (clear_denom_mem (R := R) M₀ Mv hMv_clear x)
    set c' : C := ⟨z ^ n' • x.1, Classical.choose_spec (clear_denom_mem (R := R) M₀ Mv hMv_clear x)⟩
    have hrr : algebraMap Rhat Rhatz (r' * (algebraMap R Rhat z) ^ k) =
        algebraMap Rhat Rhatz (r * (algebraMap R Rhat z) ^ k') := by
      rw [map_mul, map_mul, ← hr', ← hr]
      ring
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (algebraMap R Rhat z)) Rhatz).mp hrr
    rw [LocalizedModule.mk_eq]
    refine ⟨⟨z ^ m, ⟨m, rfl⟩⟩, ?_⟩
    have hC_eq : (z ^ n : R) • c' = (z ^ n' : R) • c := by
      apply Subtype.ext
      change z ^ n • (z ^ n' • x.1) = z ^ n' • c.1
      rw [hc, smul_comm]
    have hRhat_eq : (z ^ m : R) • ((z ^ k : R) • r') = (z ^ m : R) • ((z ^ k' : R) • r) := by
      simp only [Algebra.smul_def, map_pow]
      calc (algebraMap R Rhat z) ^ m * ((algebraMap R Rhat z) ^ k * r')
          = (algebraMap R Rhat z) ^ m * (r' * (algebraMap R Rhat z) ^ k) := by ring
        _ = (algebraMap R Rhat z) ^ m * (r * (algebraMap R Rhat z) ^ k') := hm
        _ = (algebraMap R Rhat z) ^ m * ((algebraMap R Rhat z) ^ k' * r) := by ring
    calc (z ^ m : R) • ((z ^ (k + n) : R) • (r' ⊗ₜ[R] c'))
        = (z ^ m : R) • ((z ^ k : R) • ((z ^ n : R) • (r' ⊗ₜ[R] c'))) := by
            rw [pow_add, mul_smul]
      _ = (z ^ m : R) • ((z ^ k : R) • (r' ⊗ₜ[R] ((z ^ n : R) • c'))) := by
            rw [TensorProduct.tmul_smul]
      _ = ((z ^ m : R) • ((z ^ k : R) • r')) ⊗ₜ[R] ((z ^ n' : R) • c) := by
            rw [hC_eq, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      _ = ((z ^ m : R) • ((z ^ k' : R) • r)) ⊗ₜ[R] ((z ^ n' : R) • c) := by
            rw [hRhat_eq]
      _ = (z ^ m : R) • ((z ^ k' : R) • (r ⊗ₜ[R] ((z ^ n' : R) • c))) := by
            rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      _ = (z ^ m : R) • ((z ^ (k' + n') : R) • (r ⊗ₜ[R] c)) := by
            rw [TensorProduct.tmul_smul, pow_add, mul_smul]
  have hunit_z_end : IsUnit (algebraMap R (Module.End R Tloc) z) :=
    IsLocalizedModule.Away.isUnit_algebraMap
      (LocalizedModule.mkLinearMap (Submonoid.powers z) T) z
  let eRz : Rz ≃ₐ[R] Localization (Submonoid.powers z) :=
    IsLocalization.algEquiv (Submonoid.powers z) Rz (Localization (Submonoid.powers z))
  let _instModRz : Module Rz Tloc := Module.compHom Tloc eRz.toRingHom
  have hact_R : ∀ (r : R) (u : Tloc), algebraMap R Rz r • u = r • u := by
    intro r u
    change eRz (algebraMap R Rz r) • u = r • u
    rw [eRz.commutes]
    exact algebraMap_smul (Localization (Submonoid.powers z)) r u
  have hRz_smul_mk : ∀ (a : R) (m : ℕ) (t : T) (d : Submonoid.powers z),
      IsLocalization.mk' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z) • LocalizedModule.mk t d =
      LocalizedModule.mk (a • t) ((⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z) * d) := by
    intro a m t d
    have hreg_Tloc : Function.Injective (fun u : Tloc => (z ^ m : R) • u) := by
      have hu := hunit_z_end.pow m
      intro u₁ u₂ hu12
      change (algebraMap R (Module.End R Tloc) (z ^ m)) u₁ =
        (algebraMap R (Module.End R Tloc) (z ^ m)) u₂ at hu12
      rw [map_pow] at hu12
      obtain ⟨v, hv⟩ := hu
      have h1 : ((v⁻¹ : (Module.End R Tloc)ˣ) : Module.End R Tloc)
            (((v : (Module.End R Tloc)ˣ) : Module.End R Tloc) u₁) =
          ((v⁻¹ : (Module.End R Tloc)ˣ) : Module.End R Tloc)
            (((v : (Module.End R Tloc)ˣ) : Module.End R Tloc) u₂) := by
        rw [hv]; exact congrArg ((v⁻¹ : (Module.End R Tloc)ˣ) : Module.End R Tloc) hu12
      have hmul_id : ((v⁻¹ : (Module.End R Tloc)ˣ) : Module.End R Tloc).comp
          ((v : (Module.End R Tloc)ˣ) : Module.End R Tloc) = LinearMap.id := by
        change ((v⁻¹ * v : (Module.End R Tloc)ˣ) : Module.End R Tloc) = 1
        rw [inv_mul_cancel]; rfl
      have h1' : (((v⁻¹ : (Module.End R Tloc)ˣ) : Module.End R Tloc).comp
          ((v : (Module.End R Tloc)ˣ) : Module.End R Tloc)) u₁ =
          (((v⁻¹ : (Module.End R Tloc)ˣ) : Module.End R Tloc).comp
          ((v : (Module.End R Tloc)ˣ) : Module.End R Tloc)) u₂ := h1
      simpa [hmul_id] using h1'
    apply hreg_Tloc
    have hspec : algebraMap R Rz (z ^ m) *
        IsLocalization.mk' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z) =
        algebraMap R Rz a := by
      exact IsLocalization.mk'_spec' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z)
    have hL : (z ^ m : R) • (IsLocalization.mk' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z) •
        LocalizedModule.mk t d) = a • LocalizedModule.mk t d := by
      rw [← hact_R (z ^ m), ← mul_smul, hspec, hact_R a]
    dsimp only
    rw [hL]
    rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk]
    rw [LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, mul_smul]
    exact smul_comm (z ^ m) (d : R) (a • t)
  have hpair_add_left : ∀ (w₁ w₂ : Rhatz) (x : M₀),
      pairFn (w₁ + w₂) x = pairFn w₁ x + pairFn w₂ x := by
    intro w₁ w₂ x
    obtain ⟨r₁, k₁, hr₁⟩ := hRhatz_surj w₁
    obtain ⟨r₂, k₂, hr₂⟩ := hRhatz_surj w₂
    obtain ⟨n, hn⟩ := clear_denom_mem (R := R) M₀ Mv hMv_clear x
    let c : C := ⟨z ^ n • x.1, hn⟩
    rw [hpair_eq w₁ x r₁ k₁ n c hr₁ rfl, hpair_eq w₂ x r₂ k₂ n c hr₂ rfl]
    have hsum : (w₁ + w₂) * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ (k₁ + k₂)) =
        algebraMap Rhat Rhatz (r₁ * (algebraMap R Rhat z) ^ k₂ + r₂ * (algebraMap R Rhat z) ^ k₁) := by
      calc (w₁ + w₂) * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ (k₁ + k₂))
          = (w₁ * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ k₁)) *
              algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ k₂) +
            (w₂ * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ k₂)) *
              algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ k₁) := by
                rw [pow_add, map_mul]; ring
        _ = algebraMap Rhat Rhatz r₁ * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ k₂) +
            algebraMap Rhat Rhatz r₂ * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ k₁) := by
                rw [hr₁, hr₂]
        _ = algebraMap Rhat Rhatz (r₁ * (algebraMap R Rhat z) ^ k₂ + r₂ * (algebraMap R Rhat z) ^ k₁) := by
                rw [map_add, map_mul, map_mul]
    rw [hpair_eq (w₁ + w₂) x (r₁ * (algebraMap R Rhat z) ^ k₂ + r₂ * (algebraMap R Rhat z) ^ k₁)
      (k₁ + k₂) n c hsum rfl]
    rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul]
    rw [TensorProduct.add_tmul]
    have h1 : (z ^ (k₁ + n) * z ^ (k₂ + n) : R) •
        ((r₁ * (algebraMap R Rhat z) ^ k₂) ⊗ₜ[R] c) =
        (z ^ (k₁ + k₂ + n) : R) • ((z ^ (k₂ + n) : R) • (r₁ ⊗ₜ[R] c)) := by
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      congr 1
      simp only [Algebra.smul_def, map_mul, map_pow]
      ring
    have h2 : (z ^ (k₁ + n) * z ^ (k₂ + n) : R) •
        ((r₂ * (algebraMap R Rhat z) ^ k₁) ⊗ₜ[R] c) =
        (z ^ (k₁ + k₂ + n) : R) • ((z ^ (k₁ + n) : R) • (r₂ ⊗ₜ[R] c)) := by
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      congr 1
      simp only [Algebra.smul_def, map_mul, map_pow]
      ring
    rw [smul_add, smul_add, h1, h2]
  have hpair_add_right : ∀ (w : Rhatz) (x₁ x₂ : M₀),
      pairFn w (x₁ + x₂) = pairFn w x₁ + pairFn w x₂ := by
    intro w x₁ x₂
    obtain ⟨r, k, hr⟩ := hRhatz_surj w
    obtain ⟨n₁, hn₁⟩ := clear_denom_mem (R := R) M₀ Mv hMv_clear x₁
    obtain ⟨n₂, hn₂⟩ := clear_denom_mem (R := R) M₀ Mv hMv_clear x₂
    let c₁ : C := ⟨z ^ n₁ • x₁.1, hn₁⟩
    let c₂ : C := ⟨z ^ n₂ • x₂.1, hn₂⟩
    rw [hpair_eq w x₁ r k n₁ c₁ hr rfl, hpair_eq w x₂ r k n₂ c₂ hr rfl]
    let c₁₂ : C := (z ^ n₂ : R) • c₁ + (z ^ n₁ : R) • c₂
    have hc₁₂ : c₁₂.1 = z ^ (n₁ + n₂) • (x₁ + x₂).1 := by
      change z ^ n₂ • (z ^ n₁ • x₁.1) + z ^ n₁ • (z ^ n₂ • x₂.1) = _
      rw [Submodule.coe_add, smul_add, pow_add, mul_comm (z ^ n₁), mul_smul, mul_comm (z ^ n₂), mul_smul]
    rw [hpair_eq w (x₁ + x₂) r k (n₁ + n₂) c₁₂ hr hc₁₂]
    rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, c₁₂, TensorProduct.tmul_add, smul_add]
    congr 1
    · rw [TensorProduct.tmul_smul, ← mul_smul, ← mul_smul]
      congr 1; simp only [pow_add]; ring
    · rw [TensorProduct.tmul_smul, ← mul_smul, ← mul_smul]
      congr 1; simp only [pow_add]; ring
  have hpair_smul_left : ∀ (s : Rz) (w : Rhatz) (x : M₀),
      pairFn (s • w) x = s • pairFn w x := by
    intro s w x
    obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers z) s
    have hs_eq : s = IsLocalization.mk' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z) :=
      IsLocalization.eq_mk'_iff_mul_eq.mpr hs
    obtain ⟨r, k, hr⟩ := hRhatz_surj w
    obtain ⟨n, hn⟩ := clear_denom_mem (R := R) M₀ Mv hMv_clear x
    let c : C := ⟨z ^ n • x.1, hn⟩
    rw [hpair_eq w x r k n c hr rfl, hs_eq, hRz_smul_mk]
    have hsw : (IsLocalization.mk' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z) • w) *
        algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ (m + k)) =
        algebraMap Rhat Rhatz (algebraMap R Rhat a * r) := by
      rw [Algebra.smul_def, pow_add, map_mul, mul_assoc, ← mul_assoc w, mul_comm w,
        mul_assoc, hr, ← mul_assoc]
      have hmk : algebraMap Rz Rhatz (IsLocalization.mk' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z)) *
          algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ m) =
          algebraMap Rhat Rhatz (algebraMap R Rhat a) := by
        have hsp := congrArg (algebraMap Rz Rhatz)
          (IsLocalization.mk'_spec' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z))
        rw [map_mul, ← IsScalarTower.algebraMap_apply R Rz Rhatz,
          ← IsScalarTower.algebraMap_apply R Rz Rhatz,
          IsScalarTower.algebraMap_apply R Rhat Rhatz,
          IsScalarTower.algebraMap_apply R Rhat Rhatz, map_pow, mul_comm] at hsp
        exact hsp
      rw [hmk, map_mul]
    rw [hpair_eq _ x (algebraMap R Rhat a * r) (m + k) n c hsw rfl]
    rw [LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, ← Algebra.smul_def,
      ← pow_add, add_assoc]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  have hpair_smul_right : ∀ (s : Rz) (w : Rhatz) (x : M₀),
      pairFn w (s • x) = s • pairFn w x := by
    intro s w x
    obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers z) s
    have hs_eq : s = IsLocalization.mk' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z) :=
      IsLocalization.eq_mk'_iff_mul_eq.mpr hs
    obtain ⟨r, k, hr⟩ := hRhatz_surj w
    obtain ⟨n, hn⟩ := clear_denom_mem (R := R) M₀ Mv hMv_clear x
    let c : C := ⟨z ^ n • x.1, hn⟩
    rw [hpair_eq w x r k n c hr rfl, hs_eq, hRz_smul_mk]
    let c' : C := a • c
    have hc' : c'.1 = z ^ (m + n) • (IsLocalization.mk' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z) • x).1 := by
      have hspec : algebraMap R Rz (z ^ m) *
          IsLocalization.mk' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z) =
          algebraMap R Rz a :=
        IsLocalization.mk'_spec' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z)
      change a • (z ^ n • x.1) =
        z ^ (m + n) • (IsLocalization.mk' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z) • x.1)
      have hsm : (algebraMap R Rz (z ^ m)) •
          (IsLocalization.mk' Rz a (⟨z ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers z) • x.1) =
          a • x.1 := by
        rw [← mul_smul, hspec, algebraMap_smul]
      rw [pow_add, mul_comm (z ^ m), mul_smul, ← algebraMap_smul Rz (z ^ m), hsm, smul_comm]
    rw [hpair_eq w _ r k (m + n) c' hr hc']
    rw [LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, c', TensorProduct.tmul_smul, ← pow_add]
    congr 1; ring
  let ψ : Rhatz ⊗[Rz] M₀ →ₗ[Rz] Tloc :=
    TensorProduct.lift
      { toFun := fun w =>
          { toFun := fun x => pairFn w x
            map_add' := hpair_add_right w
            map_smul' := fun s x => hpair_smul_right s w x }
        map_add' := fun w₁ w₂ => by ext x; exact hpair_add_left w₁ w₂ x
        map_smul' := fun s w => by ext x; exact hpair_smul_left s w x }
  have hψι : ∀ t : T, ψ (ι t) = LocalizedModule.mk t 1 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul r c =>
      change pairFn (algebraMap Rhat Rhatz r) ⟨c.1, c.2.1⟩ = LocalizedModule.mk (r ⊗ₜ[R] c) 1
      have h0 : algebraMap Rhat Rhatz r * algebraMap Rhat Rhatz ((algebraMap R Rhat z) ^ 0) =
          algebraMap Rhat Rhatz r := by simp
      have hc0 : c.1 = z ^ 0 • c.1 := by simp
      rw [hpair_eq _ _ r 0 0 c h0 hc0]
      apply congrArg (LocalizedModule.mk (r ⊗ₜ[R] c))
      apply Subtype.ext
      simp
    | add x y ihx ihy =>
      rw [map_add, map_add, ihx, ihy, LocalizedModule.mk_add_mk]
      simp
  intro t₁ t₂ ht
  have hdiff_mv : baseChangeMap (R := R) M₀ Mv (t₁ - t₂) = 0 := by
    rw [map_sub, ht, sub_self]
  have hdiff_L : awayBaseChangeMap (Rhatz := Rhatz) M₀ (ι (t₁ - t₂)) = 0 := by
    rw [hcomp_L, hdiff_mv]; rfl
  have hι0 : ι (t₁ - t₂) = 0 := hM0_inj (by simpa using hdiff_L)
  have hmk0 : LocalizedModule.mk (t₁ - t₂) (1 : Submonoid.powers z) =
      LocalizedModule.mk (0 : T) (1 : Submonoid.powers z) := by
    rw [← hψι (t₁ - t₂), hι0, map_zero, LocalizedModule.zero_mk]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := LocalizedModule.mk_eq.mp hmk0
  simp only [one_smul, smul_zero, Submonoid.smul_def] at hm
  have hzero : t₁ - t₂ = 0 := (hreg_tensor.pow m) (by simpa using hm)
  exact sub_eq_zero.mp hzero

/-- Combined `R̂`-linear isomorphism `R̂ ⊗[R] (M₀ ∩ Mv) ≃ₗ[R̂] Mv` (liuxiv:2612.0205v1, p. 22). -/
noncomputable def baseChangeEquiv {z : R} [IsLocalization.Away z Rz]
    [IsLocalization.Away (algebraMap R Rhat z) Rhatz]
    (h : IsGluingPair z Rhat) (M₀ : Submodule Rz L) (Mv : Submodule Rhat L)
    (hM0_span : Submodule.span Rhatz (M₀ : Set L) = ⊤)
    (hMv_clear : ∀ w : L, ∃ n : ℕ, z ^ n • w ∈ Mv)
    (hreg_tensor : IsSMulRegular (Rhat ⊗[R] gluedSubmodule (R := R) M₀ Mv) z)
    (hM0_inj : Function.Injective (awayBaseChangeMap (Rhatz := Rhatz) M₀)) :
    Rhat ⊗[R] gluedSubmodule (R := R) M₀ Mv ≃ₗ[Rhat] Mv :=
  LinearEquiv.ofBijective (baseChangeMap (R := R) M₀ Mv)
    ⟨baseChangeMap_injective (R := R) M₀ Mv hMv_clear hreg_tensor hM0_inj,
     baseChangeMap_surjective (R := R) h M₀ Mv hM0_span hMv_clear⟩

end ModuleGluing

section AlgebraGluing

variable {R Rhat Rz Rhatz A B : Type*}
variable [CommRing R] [CommRing Rhat] [CommRing Rz] [CommRing Rhatz]
variable [Algebra R Rhat] [Algebra R Rz] [Algebra R Rhatz]
variable [CommRing A] [Algebra R A] [Algebra Rhat A] [Algebra Rz A] [Algebra Rhatz A]
variable [IsScalarTower R Rhat A] [IsScalarTower R Rz A] [IsScalarTower R Rhatz A]
variable [CommRing B] [Algebra R B] [Algebra Rhat B] [Algebra Rz B] [Algebra Rhatz B]
variable [IsScalarTower R Rhat B] [IsScalarTower R Rz B] [IsScalarTower R Rhatz B]

/-- The glued `R`-subalgebra `C = C₀ ∩ C_v` inside the ambient `R̂[1/z]`-algebra `A`
(liuxiv:2612.0205v1, §4 Theorem 4.1, p. 22). -/
def gluedSubalgebra (C₀ : Subalgebra Rz A) (Cv : Subalgebra Rhat A) : Subalgebra R A :=
  C₀.restrictScalars R ⊓ Cv.restrictScalars R

/-- Gluing compatible algebra (and Hopf) morphisms: an `R̂[1/z]`-algebra homomorphism preserving
both `C₀ → D₀` and `Cv → Dv` restricts uniquely to an `R`-algebra homomorphism `C → D` (p. 22). -/
theorem existsUnique_gluedAlgHom
    (C₀ : Subalgebra Rz A) (Cv : Subalgebra Rhat A)
    (D₀ : Subalgebra Rz B) (Dv : Subalgebra Rhat B)
    (Φ : A →ₐ[Rhatz] B)
    (h0 : ∀ x ∈ C₀, Φ x ∈ D₀) (hv : ∀ x ∈ Cv, Φ x ∈ Dv) :
    ∃! φ : gluedSubalgebra (R := R) C₀ Cv →ₐ[R] gluedSubalgebra (R := R) D₀ Dv,
      ∀ x : gluedSubalgebra (R := R) C₀ Cv, (φ x : B) = Φ x.1 := by
  refine ⟨{
    toFun := fun x => ⟨Φ x.1, h0 x.1 x.2.1, hv x.1 x.2.2⟩
    map_one' := Subtype.ext (map_one Φ)
    map_mul' := fun x y => Subtype.ext (map_mul Φ x.1 y.1)
    map_zero' := Subtype.ext (map_zero Φ)
    map_add' := fun x y => Subtype.ext (map_add Φ x.1 y.1)
    commutes' := fun r => Subtype.ext (by
      change Φ (algebraMap R A r) = algebraMap R B r
      rw [IsScalarTower.algebraMap_apply R Rhatz A, IsScalarTower.algebraMap_apply R Rhatz B,
        Φ.commutes]) }, fun _ => rfl, ?_⟩
  intro φ' hφ'
  ext x
  exact hφ' x

end AlgebraGluing

end Liuxiv.AffineModelGluing
