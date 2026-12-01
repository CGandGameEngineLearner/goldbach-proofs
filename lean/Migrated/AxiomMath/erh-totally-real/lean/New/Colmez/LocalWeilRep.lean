import New.Colmez.WeilScalars
import New.Colmez.ScaleStable

/-!
# The operators of the local Weil representation and their relations

For a finite place `w` of a number field `K`, a *Weil datum* on `K_w^n` (`WeilDatum K w n`) is a
diagonal quadratic form `q(x) = ∑ s i · x i²` of even dimension `n = 2m` together with a quadratic
character `χ` of `K_w^×` such that the stable Gauss integrals satisfy

`∏ i, weilGauss d (t · s i) = χ(t) · |t|⁻ᵐ · ∏ i, weilGauss d (s i)`   (`WeilDatum.scal`).

(For a binary form with coefficients in `K` this is `ERH.Colmez.weilGauss_mul_pair`, with `χ` the
Hilbert symbol.) For such a datum the operators

* `opN b φ (x) = ψ_w(b q(x)) φ(x)`,
* `opM a φ (x) = χ(a) |a|ᵐ φ(a x)`,
* `opW φ (x) = κ · ℱφ(2 s x)`, `κ = χ(-1) / ∏ i, weilGauss d (s i)`,

map the Schwartz–Bruhat space into itself and satisfy the defining relations of `SL₂(K_w)`:
`opN_add`, `opM_mul`, `opM_opN` (`m(a) n(b) = n(a² b) m(a)`), `opW_opM` (`w m(a) = m(a⁻¹) w`),
`opW_opW` (`w² = m(-1)`), `opW_opN_opW` (`w n(b) w = m(-b⁻¹) n(-b) w n(-b⁻¹)`).

Source: the Weil representation `r` of Yuan–Zhang §6.1 (formulas of YZZ §2.1.3) at a finite
place, restricted to `SL₂`. Consumer: `New/Colmez/LocalWeilHom.lean` (the homomorphism
`SL₂(K_w) → End(S(V(K_w)))`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory
open scoped ComplexConjugate

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- A diagonal quadratic form of even dimension on `K_w^n` with its quadratic character. -/
structure WeilDatum (n : Type*) [Fintype n] where
  /-- the coefficients of the form `∑ s i · x i²` -/
  s : n → (LocField w)ˣ
  /-- a generator of the dual lattice of `O_w` -/
  d : (LocField w)ˣ
  hd : IsDualGen K w d
  /-- the quadratic character of the form -/
  χ : (LocField w)ˣ →* ℤˣ
  /-- half the dimension -/
  m : ℕ
  card : Fintype.card n = 2 * m
  scal : ∀ t : (LocField w)ˣ, ∏ i, weilGauss K w d (t * s i) =
    (((χ t : ℤˣ) : ℤ) : ℂ) * (((haarMod K w t)⁻¹ : ℝ) : ℂ) ^ m * ∏ i, weilGauss K w d (s i)

namespace WeilDatum

variable {K w} {n : Type*} [Fintype n] (D : WeilDatum K w n)

/-- The product of the stable Gauss integrals of the coefficients. -/
def gam : ℂ := ∏ i, weilGauss K w D.d (D.s i)

/-- The character with complex values. -/
def chiC (t : (LocField w)ˣ) : ℂ := (((D.χ t : ℤˣ) : ℤ) : ℂ)

/-- The modulus with complex values. -/
def modC (t : (LocField w)ˣ) : ℂ := ((haarMod K w t : ℝ) : ℂ)

omit [Fintype n] in
lemma modC_ne_zero (t : (LocField w)ˣ) : modC (K := K) t ≠ 0 := by
  unfold modC
  exact_mod_cast (haarMod_pos K w t).ne'

lemma modC_mul (t t' : (LocField w)ˣ) : modC (K := K) (t * t') = modC t * modC t' := by
  simp only [modC, haarMod_mul]
  push_cast
  rfl

lemma modC_inv (t : (LocField w)ˣ) : modC (K := K) t⁻¹ = (modC t)⁻¹ := by
  simp only [modC, haarMod_inv]
  push_cast
  rfl

lemma modC_neg (t : (LocField w)ˣ) : modC (K := K) (-t) = modC t := by
  simp only [modC, haarMod_neg]

lemma modC_one : modC (K := K) (1 : (LocField w)ˣ) = 1 := by
  simp only [modC, haarMod_one]
  norm_num

lemma chiC_mul (t t' : (LocField w)ˣ) : D.chiC (t * t') = D.chiC t * D.chiC t' := by
  simp only [chiC, map_mul, Units.val_mul]
  push_cast
  rfl

lemma chiC_one : D.chiC 1 = 1 := by simp [chiC]

lemma chiC_mul_self (t : (LocField w)ˣ) : D.chiC t * D.chiC t = 1 := by
  rw [chiC, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

lemma chiC_inv (t : (LocField w)ˣ) : D.chiC t⁻¹ = D.chiC t := by
  rw [chiC, chiC, map_inv, Int.units_inv_eq_self]

lemma chiC_neg (t : (LocField w)ˣ) : D.chiC (-t) = D.chiC (-1) * D.chiC t := by
  rw [← chiC_mul, neg_one_mul]

lemma gam_ne_zero : D.gam ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ ↦ weilGauss_ne_zero D.hd (D.s i)

lemma scal' (t : (LocField w)ˣ) :
    ∏ i, weilGauss K w D.d (t * D.s i) = D.chiC t * (modC t)⁻¹ ^ D.m * D.gam := by
  rw [D.scal t]
  simp only [chiC, modC, gam, Complex.ofReal_inv]

lemma gam_conj : conj D.gam = D.chiC (-1) * D.gam := by
  rw [gam, map_prod]
  simp_rw [weilGauss_conj D.hd]
  have h := D.scal' (-1)
  simp only [neg_one_mul] at h
  rw [h, modC_neg, modC_one, inv_one, one_pow, mul_one]
  rfl

lemma gam_sq : D.gam * D.gam = D.chiC (-1) *
    ∏ i, (modC D.d * (modC (twoUnit K w * D.s i))⁻¹) := by
  have h1 : D.gam * conj D.gam = ∏ i, (modC D.d * (modC (twoUnit K w * D.s i))⁻¹) := by
    rw [gam, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [weilGauss_mul_conj D.hd (D.s i)]
    simp only [modC, Complex.ofReal_inv]
  rw [gam_conj] at h1
  linear_combination D.chiC (-1) * h1 - D.gam * D.gam * D.chiC_mul_self (-1)

/-- The constant of the Weyl operator. -/
def kap : ℂ := D.chiC (-1) * D.gam⁻¹

/-- `r(n(b))`: multiplication by `ψ_w(b q(x))`. -/
def opN (b : LocField w) (φ : (n → LocField w) → ℂ) : (n → LocField w) → ℂ :=
  fun x ↦ localAddCharC K w (∑ i, b * (D.s i : LocField w) * x i * x i) * φ x

/-- `r(m(a))`: `φ ↦ χ(a) |a|ᵐ φ(a x)`. -/
def opM (a : (LocField w)ˣ) (φ : (n → LocField w) → ℂ) : (n → LocField w) → ℂ :=
  fun x ↦ D.chiC a * modC a ^ D.m * φ fun i ↦ (a : LocField w) * x i

/-- `r(w)`: `φ ↦ κ ℱφ(2 s x)`. -/
def opW (φ : (n → LocField w) → ℂ) : (n → LocField w) → ℂ :=
  fun x ↦ D.kap * fourierPi K w φ fun i ↦ ((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) * x i

lemma opN_mem (b : LocField w) {φ : (n → LocField w) → ℂ} (hφ : φ ∈ schwartzSpace K w n) :
    D.opN b φ ∈ schwartzSpace K w n :=
  quad_mul_mem_schwartzSpace' K w (fun i ↦ b * (D.s i : LocField w)) hφ

lemma opM_mem (a : (LocField w)ˣ) {φ : (n → LocField w) → ℂ} (hφ : φ ∈ schwartzSpace K w n) :
    D.opM a φ ∈ schwartzSpace K w n :=
  (schwartzSpace K w n).smul_mem (D.chiC a * modC a ^ D.m)
    (scale_mem_schwartzSpace K w (fun _ ↦ a) hφ)

lemma opW_mem {φ : (n → LocField w) → ℂ} (hφ : φ ∈ schwartzSpace K w n) :
    D.opW φ ∈ schwartzSpace K w n :=
  (schwartzSpace K w n).smul_mem D.kap
    (scale_mem_schwartzSpace K w (fun i ↦ twoUnit K w * D.s i)
      (fourierPi_mem_schwartzSpace D.hd hφ))

lemma opN_zero (φ : (n → LocField w) → ℂ) : D.opN 0 φ = φ := by
  funext x
  simp [opN]

lemma opN_add (b b' : LocField w) (φ : (n → LocField w) → ℂ) :
    D.opN (b + b') φ = D.opN b (D.opN b' φ) := by
  funext x
  simp only [opN]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

lemma opM_one (φ : (n → LocField w) → ℂ) : D.opM 1 φ = φ := by
  funext x
  simp [opM, chiC_one, modC_one]

lemma opM_mul (a a' : (LocField w)ˣ) (φ : (n → LocField w) → ℂ) :
    D.opM (a * a') φ = D.opM a (D.opM a' φ) := by
  funext x
  simp only [opM]
  have harg : (fun i ↦ ((a * a' : (LocField w)ˣ) : LocField w) * x i) =
      fun i ↦ (a' : LocField w) * ((a : LocField w) * x i) := by
    funext i
    rw [Units.val_mul]
    ring
  rw [harg, chiC_mul, modC_mul, mul_pow]
  ring

lemma opM_opN (a : (LocField w)ˣ) (b : LocField w) (φ : (n → LocField w) → ℂ) :
    D.opM a (D.opN b φ) = D.opN ((a : LocField w) * a * b) (D.opM a φ) := by
  funext x
  simp only [opM, opN]
  have harg : ∑ i, b * (D.s i : LocField w) * ((a : LocField w) * x i) * ((a : LocField w) * x i) =
      ∑ i, (a : LocField w) * a * b * (D.s i : LocField w) * x i * x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [harg]
  ring

lemma opM_eq_smul (a : (LocField w)ˣ) (φ : (n → LocField w) → ℂ) :
    D.opM a φ = (D.chiC a * modC a ^ D.m) • fun x : n → LocField w ↦ φ fun i ↦ (a : LocField w) * x i :=
  rfl

lemma opW_eq_smul (φ : (n → LocField w) → ℂ) :
    D.opW φ = D.kap • fun x : n → LocField w ↦ fourierPi K w φ fun i ↦
      ((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) * x i :=
  rfl

/-- `w m(a) = m(a⁻¹) w`. -/
lemma opW_opM (a : (LocField w)ˣ) (φ : (n → LocField w) → ℂ) :
    D.opW (D.opM a φ) = D.opM a⁻¹ (D.opW φ) := by
  funext x
  have hμ := modC_ne_zero (K := K) a
  have h1 : D.opW (D.opM a φ) x = D.kap * ((D.chiC a * modC a ^ D.m) *
      ((modC a ^ (2 * D.m))⁻¹ * fourierPi K w φ fun i ↦ ((a⁻¹ : (LocField w)ˣ) : LocField w) *
        (((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) * x i))) := by
    change D.kap * fourierPi K w (D.opM a φ) _ = _
    rw [opM_eq_smul, fourierPi_smul, Pi.smul_apply, smul_eq_mul, fourierPi_scale K w (fun _ ↦ a)]
    simp only [Finset.prod_const, Finset.card_univ, D.card, modC]
    push_cast
    rfl
  have h2 : D.opM a⁻¹ (D.opW φ) x = D.chiC a⁻¹ * modC a⁻¹ ^ D.m * (D.kap *
      fourierPi K w φ fun i ↦ ((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) *
        (((a⁻¹ : (LocField w)ˣ) : LocField w) * x i)) := rfl
  have harg : (fun i ↦ ((a⁻¹ : (LocField w)ˣ) : LocField w) *
      (((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) * x i)) =
      fun i ↦ ((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) *
        (((a⁻¹ : (LocField w)ˣ) : LocField w) * x i) := by
    funext i
    ring
  rw [h1, h2, harg, chiC_inv, modC_inv]
  have hpow : modC (K := K) a ^ (2 * D.m) = modC a ^ D.m * modC a ^ D.m := by
    rw [two_mul, pow_add]
  have hμm : modC (K := K) a ^ D.m ≠ 0 := pow_ne_zero _ hμ
  rw [hpow, inv_pow, mul_inv]
  generalize fourierPi K w φ (fun i ↦ ((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) *
    (((a⁻¹ : (LocField w)ˣ) : LocField w) * x i)) = X
  have e : modC (K := K) a ^ D.m * ((modC a ^ D.m)⁻¹ * (modC a ^ D.m)⁻¹ * X) =
      (modC a ^ D.m)⁻¹ * X := by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hμm, one_mul]
  linear_combination (D.kap * D.chiC a) * e

/-- `w² = m(-1)`. -/
lemma opW_opW {φ : (n → LocField w) → ℂ} (hφ : φ ∈ schwartzSpace K w n) :
    D.opW (D.opW φ) = D.opM (-1) φ := by
  funext x
  have h1 : D.opW (D.opW φ) x = D.kap * (D.kap *
      ((∏ i, modC (K := K) (twoUnit K w * D.s i))⁻¹ *
        (modC D.d ^ Fintype.card n * φ (-x)))) := by
    change D.kap * fourierPi K w (D.opW φ) _ = _
    rw [opW_eq_smul, fourierPi_smul, Pi.smul_apply, smul_eq_mul,
      fourierPi_scale K w (fun i ↦ twoUnit K w * D.s i)]
    have harg : (fun i ↦ (((twoUnit K w * D.s i)⁻¹ : (LocField w)ˣ) : LocField w) *
        (((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) * x i)) = x := by
      funext i
      rw [Units.inv_mul_cancel_left]
    rw [harg, fourierPi_fourierPi_of_mem D.hd hφ x]
    simp only [modC]
    push_cast
    rfl
  have h2 : D.opM (-1) φ x = D.chiC (-1) * modC (K := K) (w := w) (-1) ^ D.m * φ (-x) := by
    change D.chiC (-1) * modC (K := K) (w := w) (-1) ^ D.m * φ _ = _
    congr 2
    funext i
    simp
  rw [h1, h2, modC_neg, modC_one, one_pow, mul_one]
  have hQ : modC D.d ^ Fintype.card n * (∏ i, modC (K := K) (twoUnit K w * D.s i))⁻¹ =
      D.chiC (-1) * (D.gam * D.gam) := by
    rw [gam_sq, ← mul_assoc, chiC_mul_self, one_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Finset.prod_inv_distrib]
  have hg := D.gam_ne_zero
  have hχ := D.chiC_mul_self (-1)
  calc D.kap * (D.kap * ((∏ i, modC (K := K) (twoUnit K w * D.s i))⁻¹ *
        (modC D.d ^ Fintype.card n * φ (-x))))
      = D.kap * D.kap * (modC D.d ^ Fintype.card n *
          (∏ i, modC (K := K) (twoUnit K w * D.s i))⁻¹) * φ (-x) := by ring
    _ = D.chiC (-1) * φ (-x) := by
      have e : D.gam⁻¹ * D.gam = 1 := inv_mul_cancel₀ hg
      rw [hQ, kap]
      linear_combination (D.chiC (-1) ^ 3 * φ (-x) * (D.gam⁻¹ * D.gam + 1)) * e +
        D.chiC (-1) * φ (-x) * hχ

/-- `w n(b) w = m(-b⁻¹) n(-b) w n(-b⁻¹)`. -/
lemma opW_opN_opW (b : (LocField w)ˣ) {φ : (n → LocField w) → ℂ}
    (hφ : φ ∈ schwartzSpace K w n) :
    D.opW (D.opN (b : LocField w) (D.opW φ)) =
      D.opM (-b⁻¹) (D.opN (-(b : LocField w))
        (D.opW (D.opN (-((b⁻¹ : (LocField w)ˣ) : LocField w)) φ))) := by
  funext x
  have hb0 : (b : LocField w) ≠ 0 := b.ne_zero
  have h20 : (2 : LocField w) ≠ 0 := (twoUnit K w).ne_zero
  have hs0 (i : n) : (D.s i : LocField w) ≠ 0 := (D.s i).ne_zero
  let σ : n → (LocField w)ˣ := fun i ↦ b * (twoUnit K w * twoUnit K w * D.s i)⁻¹
  let g : (n → LocField w) → ℂ := fun y ↦ fourierPi K w φ y *
    localAddCharC K w (∑ i, (σ i : LocField w) * y i * y i)
  -- the inner function is a scaling of `g`
  have hinner : D.opN (b : LocField w) (D.opW φ) = D.kap • fun y : n → LocField w ↦
      g fun i ↦ ((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) * y i := by
    funext y
    change localAddCharC K w (∑ i, (b : LocField w) * (D.s i : LocField w) * y i * y i) *
      (D.kap * fourierPi K w φ _) = D.kap * (fourierPi K w φ _ * localAddCharC K w _)
    have harg : ∑ i, (b : LocField w) * (D.s i : LocField w) * y i * y i =
        ∑ i, (σ i : LocField w) *
          (((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) * y i) *
          (((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) * y i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := hs0 i
      simp only [σ, Units.val_mul, Units.val_inv_eq_inv_val, coe_twoUnit]
      field_simp
    rw [harg]
    ring
  have h1 : D.opW (D.opN (b : LocField w) (D.opW φ)) x = D.kap * (D.kap *
      ((∏ i, modC (K := K) (twoUnit K w * D.s i))⁻¹ * fourierPi K w g x)) := by
    change D.kap * fourierPi K w (D.opN (b : LocField w) (D.opW φ)) _ = _
    rw [hinner, fourierPi_smul, Pi.smul_apply, smul_eq_mul,
      fourierPi_scale K w (fun i ↦ twoUnit K w * D.s i)]
    have harg : (fun i ↦ (((twoUnit K w * D.s i)⁻¹ : (LocField w)ˣ) : LocField w) *
        (((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) * x i)) = x := by
      funext i
      rw [Units.inv_mul_cancel_left]
    rw [harg]
    simp only [modC]
    push_cast
    rfl
  have h2 := fourierPi_quad_mul_fourierPi D.hd σ hφ x
  -- the scalar `∏ weilGauss d (σ i)`
  have h3 : ∏ i, weilGauss K w D.d (σ i) = (∏ i, modC (K := K) (twoUnit K w * D.s i)) *
      (D.chiC b * (modC b)⁻¹ ^ D.m * D.gam) := by
    rw [← D.scal' b, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hσ : σ i = b * D.s i * (twoUnit K w * D.s i)⁻¹ * (twoUnit K w * D.s i)⁻¹ := by
      ext
      have := hs0 i
      simp only [σ, Units.val_mul, Units.val_inv_eq_inv_val, coe_twoUnit]
      field_simp
    rw [hσ, weilGauss_mul_sq D.hd, haarMod_inv, inv_inv]
    rfl
  -- the right side
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = localAddCharC K w (∑ i, -(b : LocField w) * (D.s i : LocField w) *
      (((-b⁻¹ : (LocField w)ˣ) : LocField w) * x i) *
      (((-b⁻¹ : (LocField w)ˣ) : LocField w) * x i)) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = fourierPi K w
      (fun u ↦ localAddCharC K w (∑ i, -((b⁻¹ : (LocField w)ˣ) : LocField w) *
        (D.s i : LocField w) * u i * u i) * φ u)
      (fun i ↦ ((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) *
        (((-b⁻¹ : (LocField w)ˣ) : LocField w) * x i)) := ⟨_, rfl⟩
  have h4 : D.opM (-b⁻¹) (D.opN (-(b : LocField w))
      (D.opW (D.opN (-((b⁻¹ : (LocField w)ˣ) : LocField w)) φ))) x =
      D.chiC (-b⁻¹) * modC (K := K) (-b⁻¹) ^ D.m * (E * (D.kap * X)) := by
    rw [hE, hX]
    rfl
  have hA : localAddCharC K w (-∑ i, x i * x i *
      (((twoUnit K w * twoUnit K w * σ i)⁻¹ : (LocField w)ˣ) : LocField w)) = E := by
    rw [hE, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hs0 i
    simp only [σ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, coe_twoUnit, mul_inv_rev,
      inv_inv]
    field_simp
  have hf : (fun u : n → LocField w ↦ φ u * localAddCharC K w (-∑ i, u i * u i *
      (((twoUnit K w * twoUnit K w * σ i)⁻¹ : (LocField w)ˣ) : LocField w))) =
      fun u ↦ localAddCharC K w (∑ i, -((b⁻¹ : (LocField w)ˣ) : LocField w) *
        (D.s i : LocField w) * u i * u i) * φ u := by
    funext u
    rw [mul_comm]
    congr 2
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hs0 i
    simp only [σ, Units.val_mul, Units.val_inv_eq_inv_val, coe_twoUnit, mul_inv_rev, inv_inv]
    field_simp
  have harg : (fun i ↦ -(x i * (((twoUnit K w * σ i)⁻¹ : (LocField w)ˣ) : LocField w))) =
      fun i ↦ ((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) *
        (((-b⁻¹ : (LocField w)ˣ) : LocField w) * x i) := by
    funext i
    have := hs0 i
    simp only [σ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, coe_twoUnit, mul_inv_rev,
      inv_inv]
    field_simp
  rw [hA, hf, harg, ← hX] at h2
  rw [h1, h4, h2, h3, chiC_neg, chiC_inv, modC_neg, modC_inv, kap]
  have hg := D.gam_ne_zero
  have hP : (∏ i, modC (K := K) (twoUnit K w * D.s i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ modC_ne_zero _
  have e1 : D.gam⁻¹ * D.gam = 1 := inv_mul_cancel₀ hg
  have e2 : (∏ i, modC (K := K) (twoUnit K w * D.s i))⁻¹ *
      ∏ i, modC (K := K) (twoUnit K w * D.s i) = 1 := inv_mul_cancel₀ hP
  linear_combination
    (D.chiC (-1) ^ 2 * D.gam⁻¹ * D.chiC b * (modC b)⁻¹ ^ D.m * E * X * (D.gam⁻¹ * D.gam)) * e2 +
      (D.chiC (-1) ^ 2 * D.gam⁻¹ * D.chiC b * (modC b)⁻¹ ^ D.m * E * X) * e1

end WeilDatum

end ERH.Colmez
