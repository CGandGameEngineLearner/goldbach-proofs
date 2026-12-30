import Conjectures.Liuxiv.QuasiSplitReciprocityReduction
import Conjectures.Liuxiv.TypeAReciprocityRecognition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Rat.Defs

/-!
# Type B (`Spin_{2n+1}`) reciprocity recognition: Construction 5.6, Prop. 5.7(4), Lemma 5.9 & Prop. 5.10

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`, §5, Construction 5.6, Proposition 5.7(4), Construction 5.8,
Lemma 5.9, and Proposition 5.10 (pp. 43–51).

Reusing `Liuxiv.QuasiSplitReciprocityReduction` (`T000101`), this module formalizes the
algebraic, root-datum, twisted-Jacquet descent, and assembly engine of the Type B
(`Spin_{2n+1}`) reciprocity branch, directly discharging `Part2ClassicalHypotheses.hProp5_10`:

1. **Spinor similitude & central involution on `GSpin` (Construction 5.6(3), Prop. 5.7(4),
   Prop. 5.10 Step 2, pp. 43, 47, 51)**:
   - `siegelSimilitude` (`(x, z) ↦ det(x) * z²`) on the Siegel Levi `GL_{2n} × G_m`, proving
     `siegelSimilitude_on_center` and `siegelSimilitude_twist_factors` (`ζ ∘ sim` splits as
     `(ζ ∘ det) ⊠ ζ²`, eq. (5.4), p. 47).
   - `simInvAut : G ≃* G` (`g ↦ zMap(sim g)⁻¹ * g`), proved to be an involutive automorphism
     (`simInvAut_involutive`) acting as `z ↦ z⁻¹` on the central `G_m` (`simInvAut_on_center`),
     as the identity on the unipotent radical `N` (`simInvAut_on_unipotent`), inverting `sim`
     (`simInvAut_comp_sim`), and normalizing any pinning isomorphism `G ≃* G_λ` to the identity
     on `G_m` (`normalize_center_iso_typeB`, p. 51).
2. **Type `B_n` (`GSpin_{2n+1}`) coroot datum & symplectic Satake pairing (Prop. 5.7(4),
   Lemma 5.9 proof, pp. 44, 49, 51)**:
   - `longCorootMinus`, `longCorootPlus`, `shortCorootB` in `Option (Fin (2 * n)) → ℤ`, proving
     `shortCorootB_eq_sum`: `(ϵ*_a - ϵ*_{2n}) + (ϵ*_a + ϵ*_{2n} - ϵ*₀) = 2ϵ*_a - ϵ*₀` (p. 49).
   - `symplecticEigenvalues` (`z_1, ..., z_n, c/z_1, ..., c/z_n`), proving
     `symplecticEigenvalues_prod` (`∏ = c^n`, matching `det V = χ^n` on p. 50) and
     `symplecticEigenvalues_twist` (twisting by `ζ` preserves pairing with multiplier `c * ζ²`).
3. **Twisted Jacquet descent `f ↦ f_λ` (Construction 5.8(6) & Lemma 5.9(1)–(2), pp. 49–50)**:
   - `descentFunc` modeling `f_λ(g) = ∫ f(y g) ψ_λ(y)⁻¹ dy` via a `ψ_λ`-equivariant linear
     functional `I_ψ : (Nd → k) →ₗ[k] k`.
   - Prove `lemma5_9_right_translate_comm`, `lemma5_9_left_rational_inv`,
     `lemma5_9_central_char`, `lemma5_9_twisted_jacquet_formula`
     (`f(· · y₀)_λ(g) = ψ_λ(y₀) · f_λ(g)`), and `lemma5_9_sim_twist_comm`
     (twisting by `ζ ∘ sim` commutes with descent when `sim|_{Nd} = 1`).
4. **Proposition 5.10 assembly & `T000101.Part2ClassicalHypotheses.hProp5_10` wiring (pp. 50–51)**:
   - `Prop510Data` (all fields explicit), `prop5_10_spin_occurrence`, and
     `part2_hProp5_10_of_prop510Data` directly producing the `hProp5_10` field of
     `T000101.Part2ClassicalHypotheses`.
5. **Nontrivial concrete instance**:
   - Concrete non-abelian Siegel Levi `GL₂(ℚ) × ℚˣ` with `sim (A, z) = det(A) · z²`,
     subgroup `SL₂(ℚ) × {1}` and the B₂ short coroot in `sample_typeB_concrete_checks`.
-/

open Liuxiv.QuasiSplitReciprocityReduction

namespace Liuxiv.TypeBReciprocityRecognition

section SpinorSimilitudeAndInvolution

/-- Construction 5.6(3) (v2, p. 43): the spinor similitude character on the Siegel Levi
`GL_{2n} × G_m` given by `(x, z) ↦ det(x) * z²`. -/
def siegelSimilitude {G Z : Type*} [Group G] [CommGroup Z] (detHom : G →* Z) :
    G × Z →* Z where
  toFun p := detHom p.1 * p.2 ^ 2
  map_one' := by simp
  map_mul' p q := by
    change detHom (p.1 * q.1) * (p.2 * q.2) ^ 2 = (detHom p.1 * p.2 ^ 2) * (detHom q.1 * q.2 ^ 2)
    rw [map_mul, mul_pow]
    ac_rfl

theorem siegelSimilitude_apply {G Z : Type*} [Group G] [CommGroup Z] (detHom : G →* Z)
    (x : G) (z : Z) :
    siegelSimilitude detHom (x, z) = detHom x * z ^ 2 :=
  rfl

theorem siegelSimilitude_on_center {G Z : Type*} [Group G] [CommGroup Z] (detHom : G →* Z)
    (z : Z) :
    siegelSimilitude detHom (1, z) = z ^ 2 := by
  simp [siegelSimilitude_apply]

/-- Proposition 5.7(4), eq. (5.4) (v2, p. 47): twisting by `ζ ∘ sim` on the Siegel Levi splits
as `(x, z) ↦ ζ(det x) · ζ(z)²`. -/
theorem siegelSimilitude_twist_factors {G Z A : Type*} [Group G] [CommGroup Z] [CommGroup A]
    (detHom : G →* Z) (ζ : Z →* A) (x : G) (z : Z) :
    ζ (siegelSimilitude detHom (x, z)) = ζ (detHom x) * ζ z ^ 2 := by
  rw [siegelSimilitude_apply, map_mul, map_pow]

/-- Proposition 5.10, Step 2 (v2, p. 51): on `G = GSpin_{2n+1}` with central `zMap : Z →* G`
and spinor similitude `sim : G →* Z` satisfying `sim (zMap z) = z²`, the map
`g ↦ zMap (sim g)⁻¹ * g` is an involutive group automorphism of `G`. -/
def simInvAut {G Z : Type*} [Group G] [CommGroup Z]
    (zMap : Z →* G) (sim : G →* Z)
    (hcent : ∀ z g, zMap z * g = g * zMap z)
    (hsim_z : ∀ z, sim (zMap z) = z ^ 2) : G ≃* G where
  toFun g := (zMap (sim g))⁻¹ * g
  invFun g := (zMap (sim g))⁻¹ * g
  left_inv g := by
    dsimp only
    have hsim_img : sim ((zMap (sim g))⁻¹ * g) = (sim g)⁻¹ := by
      rw [map_mul, map_inv, hsim_z, sq, mul_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [hsim_img, map_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  right_inv g := by
    dsimp only
    have hsim_img : sim ((zMap (sim g))⁻¹ * g) = (sim g)⁻¹ := by
      rw [map_mul, map_inv, hsim_z, sq, mul_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [hsim_img, map_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  map_mul' g h := by
    have hcomm : g * (zMap (sim h))⁻¹ = (zMap (sim h))⁻¹ * g := by
      rw [← map_inv, hcent]
    rw [map_mul, map_mul, mul_inv_rev]
    calc
      (zMap (sim h))⁻¹ * (zMap (sim g))⁻¹ * (g * h)
          = (zMap (sim g))⁻¹ * ((zMap (sim h))⁻¹ * g) * h := by
            have hzc : (zMap (sim h))⁻¹ * (zMap (sim g))⁻¹ =
                (zMap (sim g))⁻¹ * (zMap (sim h))⁻¹ := by
              rw [← map_inv, ← map_inv, hcent]
            rw [hzc]; simp [mul_assoc]
      _ = (zMap (sim g))⁻¹ * (g * (zMap (sim h))⁻¹) * h := by rw [← hcomm]
      _ = (zMap (sim g))⁻¹ * g * ((zMap (sim h))⁻¹ * h) := by simp [mul_assoc]

theorem simInvAut_apply {G Z : Type*} [Group G] [CommGroup Z]
    (zMap : Z →* G) (sim : G →* Z)
    (hcent : ∀ z g, zMap z * g = g * zMap z)
    (hsim_z : ∀ z, sim (zMap z) = z ^ 2) (g : G) :
    simInvAut zMap sim hcent hsim_z g = (zMap (sim g))⁻¹ * g :=
  rfl

theorem simInvAut_involutive {G Z : Type*} [Group G] [CommGroup Z]
    (zMap : Z →* G) (sim : G →* Z)
    (hcent : ∀ z g, zMap z * g = g * zMap z)
    (hsim_z : ∀ z, sim (zMap z) = z ^ 2) (g : G) :
    simInvAut zMap sim hcent hsim_z (simInvAut zMap sim hcent hsim_z g) = g :=
  (simInvAut zMap sim hcent hsim_z).left_inv g

theorem simInvAut_on_center {G Z : Type*} [Group G] [CommGroup Z]
    (zMap : Z →* G) (sim : G →* Z)
    (hcent : ∀ z g, zMap z * g = g * zMap z)
    (hsim_z : ∀ z, sim (zMap z) = z ^ 2) (z : Z) :
    simInvAut zMap sim hcent hsim_z (zMap z) = zMap z⁻¹ := by
  rw [simInvAut_apply, hsim_z, sq, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
    map_inv]

theorem simInvAut_on_unipotent {G Z : Type*} [Group G] [CommGroup Z]
    (zMap : Z →* G) (sim : G →* Z)
    (hcent : ∀ z g, zMap z * g = g * zMap z)
    (hsim_z : ∀ z, sim (zMap z) = z ^ 2)
    (N : Subgroup G) (hsimN : ∀ u ∈ N, sim u = 1) {u : G} (hu : u ∈ N) :
    simInvAut zMap sim hcent hsim_z u = u := by
  rw [simInvAut_apply, hsimN u hu, map_one, inv_one, one_mul]

theorem simInvAut_comp_sim {G Z : Type*} [Group G] [CommGroup Z]
    (zMap : Z →* G) (sim : G →* Z)
    (hcent : ∀ z g, zMap z * g = g * zMap z)
    (hsim_z : ∀ z, sim (zMap z) = z ^ 2) (g : G) :
    sim (simInvAut zMap sim hcent hsim_z g) = (sim g)⁻¹ := by
  rw [simInvAut_apply, map_mul, map_inv, hsim_z, sq, mul_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- Proposition 5.10, Step 2 (v2, p. 51): composing an isomorphism `φ : G ≃* GLam` carrying `N`
to `NLam` with `simInvAut` if necessary normalizes `φ` to act as the identity on the central
`Z` (`G_m`) while still carrying `N` to `NLam`. -/
theorem normalize_center_iso_typeB {G GLam Z : Type*} [Group G] [Group GLam] [CommGroup Z]
    (zMap : Z →* G) (zMapLam : Z →* GLam) (sim : G →* Z)
    (hcent : ∀ z g, zMap z * g = g * zMap z)
    (hsim_z : ∀ z, sim (zMap z) = z ^ 2)
    (N : Subgroup G) (NLam : Subgroup GLam) (hsimN : ∀ u ∈ N, sim u = 1)
    (φ : G ≃* GLam) (hφN : ∀ u, u ∈ N ↔ φ u ∈ NLam)
    (hφZ : (∀ z, φ (zMap z) = zMapLam z) ∨ (∀ z, φ (zMap z) = zMapLam z⁻¹)) :
    ∃ φ' : G ≃* GLam, (∀ u, u ∈ N ↔ φ' u ∈ NLam) ∧ (∀ z, φ' (zMap z) = zMapLam z) := by
  rcases hφZ with hid | hinv
  · exact ⟨φ, hφN, hid⟩
  · refine ⟨(simInvAut zMap sim hcent hsim_z).trans φ, ?_, ?_⟩
    · intro u
      constructor
      · intro hu
        change φ (simInvAut zMap sim hcent hsim_z u) ∈ NLam
        rw [simInvAut_on_unipotent zMap sim hcent hsim_z N hsimN hu]
        exact (hφN u).mp hu
      · intro huLam
        change φ (simInvAut zMap sim hcent hsim_z u) ∈ NLam at huLam
        have hmem : simInvAut zMap sim hcent hsim_z u ∈ N := (hφN _).mpr huLam
        have heq := simInvAut_on_unipotent zMap sim hcent hsim_z N hsimN hmem
        rw [simInvAut_involutive] at heq
        rwa [heq]
    · intro z
      change φ (simInvAut zMap sim hcent hsim_z (zMap z)) = zMapLam z
      rw [simInvAut_on_center, hinv, inv_inv]

end SpinorSimilitudeAndInvolution

section CorootDatumAndSymplecticSatake

/-- Cocharacter lattice `X_*(T̃) = ℤ · ϵ*₀ ⊕ ⨁_{a : Fin (2n)} ℤ · ϵ*_a` of `GSpin_{4n}`
(v2 Lemma 5.9 proof, p. 49). `none` indexes the central cocharacter `ϵ*₀`. -/
def cocharBasis {n : ℕ} (idx : Option (Fin (2 * n))) : Option (Fin (2 * n)) → ℤ :=
  fun j => if j = idx then 1 else 0

/-- Long coroot `ϵ*_a - ϵ*_b` of `GSpin_{4n}` (v2, p. 49). -/
def longCorootMinus {n : ℕ} (a b : Fin (2 * n)) : Option (Fin (2 * n)) → ℤ :=
  fun j => cocharBasis (some a) j - cocharBasis (some b) j

/-- Long coroot `ϵ*_a + ϵ*_b - ϵ*₀` of `GSpin_{4n}` (v2, p. 49). -/
def longCorootPlus {n : ℕ} (a b : Fin (2 * n)) : Option (Fin (2 * n)) → ℤ :=
  fun j => cocharBasis (some a) j + cocharBasis (some b) j - cocharBasis none j

/-- Short coroot `2 ϵ*_a - ϵ*₀` of `GSpin_{2n+1}` (v2, p. 49). -/
def shortCorootB {n : ℕ} (a : Fin (2 * n)) : Option (Fin (2 * n)) → ℤ :=
  fun j => 2 * cocharBasis (some a) j - cocharBasis none j

/-- Lemma 5.9 root datum identity (v2, p. 49):
`(ϵ*_a - ϵ*_b) + (ϵ*_a + ϵ*_b - ϵ*₀) = 2 ϵ*_a - ϵ*₀`, matching the short coroots of
`GSpin_{2n+1}` when `b = 2n` (last index). -/
theorem shortCorootB_eq_sum {n : ℕ} (a b : Fin (2 * n)) (j : Option (Fin (2 * n))) :
    longCorootMinus a b j + longCorootPlus a b j = shortCorootB a j := by
  dsimp [longCorootMinus, longCorootPlus, shortCorootB]
  omega

/-- Symplectic eigenvalue family `z_1, ..., z_n, c/z_1, ..., c/z_n` in a commutative group `A`
(v2 Prop. 5.7(4) & Prop. 5.10 Step 2, pp. 44, 51). -/
def symplecticEigenvalues {n : ℕ} {A : Type*} [CommGroup A] (z : Fin n → A) (c : A) :
    Fin n ⊕ Fin n → A
  | Sum.inl i => z i
  | Sum.inr i => c * (z i)⁻¹

/-- Proposition 5.10, Step 1 (v2, p. 50): the product of all `2n` symplectic eigenvalues equals
`c^n` (matching `det V = χ^n` for an alternating representation of dimension `2n`). -/
theorem symplecticEigenvalues_prod {n : ℕ} {A : Type*} [CommGroup A] (z : Fin n → A) (c : A) :
    (∏ i : Fin n, symplecticEigenvalues z c (Sum.inl i)) *
      (∏ i : Fin n, symplecticEigenvalues z c (Sum.inr i)) = c ^ n := by
  rw [← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin n,
      symplecticEigenvalues z c (Sum.inl i) * symplecticEigenvalues z c (Sum.inr i) = c := by
    intro i
    dsimp [symplecticEigenvalues]
    rw [mul_comm c (z i)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
  simp [hterm]

/-- Proposition 5.7(4) & Lemma 5.9(3) (v2, pp. 44, 49): twisting every symplectic eigenvalue by
a scalar `ζ` preserves the symplectic pairing with updated multiplier `c * ζ²`. -/
theorem symplecticEigenvalues_twist {n : ℕ} {A : Type*} [CommGroup A]
    (z : Fin n → A) (c ζ : A) (x : Fin n ⊕ Fin n) :
    symplecticEigenvalues z c x * ζ =
      symplecticEigenvalues (fun i => z i * ζ) (c * ζ ^ 2) x := by
  cases x with
  | inl i => rfl
  | inr i =>
    dsimp [symplecticEigenvalues]
    rw [mul_inv, sq]
    calc
      c * (z i)⁻¹ * ζ = c * (ζ * (ζ * ζ⁻¹)) * (z i)⁻¹ := by
        rw [mul_inv_cancel, mul_one]; ac_rfl
      _ = c * (ζ * ζ) * ((z i)⁻¹ * ζ⁻¹) := by ac_rfl

end CorootDatumAndSymplecticSatake

section TwistedJacquetDescent

variable {Gtilde GLam Nd Z k : Type*} [Group Gtilde] [Group GLam] [Group Nd] [Group Z] [CommRing k]

/-- Construction 5.8(6) (v2, p. 49): abstract twisted-Jacquet descent operator
`f_λ(g) = I_ψ (y ↦ f (ιNd y * ιGLam g))` modeling `∫_{N_d(F)\N_d(𝔸)} f(y g) ψ_λ(y)⁻¹ dy`. -/
def descentFunc (ιNd : Nd →* Gtilde) (ιGLam : GLam →* Gtilde)
    (Iψ : (Nd → k) →ₗ[k] k) (f : Gtilde → k) : GLam → k :=
  fun g => Iψ (fun y => f (ιNd y * ιGLam g))

theorem descentFunc_apply (ιNd : Nd →* Gtilde) (ιGLam : GLam →* Gtilde)
    (Iψ : (Nd → k) →ₗ[k] k) (f : Gtilde → k) (g : GLam) :
    descentFunc ιNd ιGLam Iψ f g = Iψ (fun y => f (ιNd y * ιGLam g)) :=
  rfl

/-- Lemma 5.9(1) (v2, p. 50): `f ↦ f_λ` commutes with right translation by `G_λ`. -/
theorem lemma5_9_right_translate_comm (ιNd : Nd →* Gtilde) (ιGLam : GLam →* Gtilde)
    (Iψ : (Nd → k) →ₗ[k] k) (f : Gtilde → k) (g h : GLam) :
    descentFunc ιNd ιGLam Iψ (fun x => f (x * ιGLam h)) g =
      descentFunc ιNd ιGLam Iψ f (g * h) := by
  dsimp [descentFunc]
  congr 1
  funext y
  rw [map_mul, mul_assoc]

/-- Lemma 5.9(1) (v2, p. 50): only rational conjugators are needed to change variables
on `N_d(F) ∖ N_d(𝔸)`. The change of variables below uses the rational point `γ⁻¹`. -/
theorem lemma5_9_left_rational_inv (ιNd : Nd →* Gtilde) (ιGLam : GLam →* Gtilde)
    (Iψ : (Nd → k) →ₗ[k] k) (Gtilde_rat : Subgroup Gtilde) (GLam_rat : Subgroup GLam)
    (hrat : ∀ γ ∈ GLam_rat, ιGLam γ ∈ Gtilde_rat)
    (conjNd : GLam →* MulAut Nd)
    (hconj : ∀ g y, ιGLam g * ιNd y = ιNd (conjNd g y) * ιGLam g)
    (hIconj : ∀ g ∈ GLam_rat, ∀ h : Nd → k, Iψ (fun y => h (conjNd g y)) = Iψ h)
    (f : Gtilde → k) (hleft : ∀ γ ∈ Gtilde_rat, ∀ x : Gtilde, f (γ * x) = f x)
    {γ : GLam} (hγ : γ ∈ GLam_rat) (g : GLam) :
    descentFunc ιNd ιGLam Iψ f (γ * g) = descentFunc ιNd ιGLam Iψ f g := by
  dsimp [descentFunc]
  have heq : (fun y => f (ιNd y * ιGLam (γ * g))) =
      (fun y => f (ιNd ((conjNd γ)⁻¹ y) * ιGLam g)) := by
    funext y
    have hc := hconj γ ((conjNd γ)⁻¹ y)
    have hinv : conjNd γ ((conjNd γ)⁻¹ y) = y := (conjNd γ).apply_symm_apply y
    rw [hinv] at hc
    rw [map_mul, ← mul_assoc, ← hc, mul_assoc]
    exact hleft (ιGLam γ) (hrat γ hγ) _
  rw [heq]
  have hinv_conj : (fun y => f (ιNd ((conjNd γ)⁻¹ y) * ιGLam g)) =
      (fun y => f (ιNd (conjNd γ⁻¹ y) * ιGLam g)) := by
    funext y
    rw [map_inv]
  rw [hinv_conj]
  exact hIconj γ⁻¹ (GLam_rat.inv_mem hγ) (fun y => f (ιNd y * ιGLam g))

/-- Lemma 5.9(1) (v2, p. 50): the central character `χ` of `f` under `G_m(𝔸)` transfers
unchanged to `f_λ`. -/
theorem lemma5_9_central_char (ιNd : Nd →* Gtilde) (ιGLam : GLam →* Gtilde)
    (Iψ : (Nd → k) →ₗ[k] k) (zMapLam : Z →* GLam) (χ : Z →* kˣ)
    (f : Gtilde → k)
    (hχ : ∀ (z : Z) (x : Gtilde), f (x * ιGLam (zMapLam z)) = (χ z : k) * f x)
    (z : Z) (g : GLam) :
    descentFunc ιNd ιGLam Iψ f (g * zMapLam z) = (χ z : k) * descentFunc ιNd ιGLam Iψ f g := by
  rw [← lemma5_9_right_translate_comm]
  dsimp [descentFunc]
  have hfun : (fun y => f (ιNd y * ιGLam g * ιGLam (zMapLam z))) =
      (χ z : k) • (fun y => f (ιNd y * ιGLam g)) := by
    funext y
    exact hχ z (ιNd y * ιGLam g)
  rw [hfun, map_smul, smul_eq_mul]

/-- Lemma 5.9(2) (v2, p. 50): exact twisted Jacquet transformation identity
`∫ f(y g y₀) ψ_λ(y)⁻¹ dy = ψ_λ(g y₀ g⁻¹) f_λ(g) = ψ_λ(y₀) f_λ(g)`. -/
theorem lemma5_9_twisted_jacquet_formula (ιNd : Nd →* Gtilde) (ιGLam : GLam →* Gtilde)
    (Iψ : (Nd → k) →ₗ[k] k) (ψLam : Nd →* kˣ)
    (conjNd : GLam →* MulAut Nd)
    (hconj : ∀ g y, ιGLam g * ιNd y = ιNd (conjNd g y) * ιGLam g)
    (hfix : ∀ g y, ψLam (conjNd g y) = ψLam y)
    (hIψ_right : ∀ (y₀ : Nd) (h : Nd → k), Iψ (fun y => h (y * y₀)) = (ψLam y₀ : k) * Iψ h)
    (f : Gtilde → k) (y₀ : Nd) (g : GLam) :
    descentFunc ιNd ιGLam Iψ (fun x => f (x * ιNd y₀)) g =
      (ψLam y₀ : k) * descentFunc ιNd ιGLam Iψ f g := by
  dsimp [descentFunc]
  have heq : (fun y => f (ιNd y * ιGLam g * ιNd y₀)) =
      (fun y => f (ιNd (y * conjNd g y₀) * ιGLam g)) := by
    funext y
    rw [mul_assoc, hconj g y₀, ← mul_assoc, map_mul]
  rw [heq, hIψ_right (conjNd g y₀) (fun y => f (ιNd y * ιGLam g)), hfix g y₀]

/-- Lemma 5.9(2) last sentence (v2, p. 50): since `sim` is trivial on `N_d`, twisting `f` by
`ζ ∘ sim` commutes with `f ↦ f_λ`. -/
theorem lemma5_9_sim_twist_comm {A : Type*} [Group A]
    (ιNd : Nd →* Gtilde) (ιGLam : GLam →* Gtilde)
    (Iψ : (Nd → k) →ₗ[k] k) (sim : Gtilde →* A) (hsimNd : ∀ y : Nd, sim (ιNd y) = 1)
    (ζ : A →* kˣ) (f : Gtilde → k) (g : GLam) :
    descentFunc ιNd ιGLam Iψ (fun x => (ζ (sim x) : k) * f x) g =
      (ζ (sim (ιGLam g)) : k) * descentFunc ιNd ιGLam Iψ f g := by
  dsimp [descentFunc]
  have hfun : (fun y => (ζ (sim (ιNd y * ιGLam g)) : k) * f (ιNd y * ιGLam g)) =
      (ζ (sim (ιGLam g)) : k) • (fun y => f (ιNd y * ιGLam g)) := by
    funext y
    rw [map_mul, hsimNd y, one_mul]
    rfl
  rw [hfun, map_smul, smul_eq_mul]

end TwistedJacquetDescent

section Proposition510Assembly

open Liuxiv.TypeAReciprocityRecognition

/-- Explicit packaging of the remaining global/analytic inputs of Proposition 5.10 Steps 1–3
(v2, pp. 50–51) for Type B (`Spin_{2n+1}`): lift `σ : π₁(U') → GSp_{2n}` (Lemma 4.5),
residual descent space `eπ_λ` on `G = GSpin_{2n+1}` conjugated by `Ad(t)` (Lemma 4.3(2)),
level `ζ₀ ∘ sim` function `f` with `W_ψ(f) ≠ 0` (Lemma 4.3(1)), and Proposition 4.7(3)–(5)
recognition `ι⁻¹ f ∈ V_G(σ)` plus Set-up 2.1(8.c) restriction to `V_{Spin}(δ)`.
Does NOT presuppose `Spin_{2n+1}`-side level invariance or nonvanishing. -/
structure Prop510Data {SimpleTriple Place ParamG ParamSpin G G₁ A N k : Type*}
    [Group G] [Group G₁] [Group A] [Group N] [CommRing k]
    (simpleType : SimpleTriple → SimpleQuasiSplitType) where
  hasFinCent : SimpleTriple → ParamSpin → Prop
  goodU : SimpleTriple → Set Place
  auxPlace : SimpleTriple → Place
  KG : SimpleTriple → Place → Subgroup G
  KSpin : SimpleTriple → Place → Subgroup G₁
  G_rat : SimpleTriple → Subgroup G
  Spin_rat : SimpleTriple → Subgroup G₁
  ιG : SimpleTriple → (G₁ →* G)
  sim : SimpleTriple → (G →* A)
  sim_Spin : ∀ x (g : G₁), sim x (ιG x g) = 1
  K_compat : ∀ x, ∀ v ∈ goodU x, ∀ u ∈ KSpin x v, ιG x u ∈ KG x v
  rat_compat : ∀ x, ∀ γ ∈ Spin_rat x, ιG x γ ∈ G_rat x
  ιN_Spin : SimpleTriple → (N →* G₁)
  ιN_G : SimpleTriple → (N →* G)
  N_compat : ∀ x (u : N), ιG x (ιN_Spin x u) = ιN_G x u
  Wψ : SimpleTriple → (N → k) → k
  Wψ_zero : ∀ x, Wψ x (fun _ => 0) = 0
  VG : SimpleTriple → ParamG → Set (G → k)
  VSpin : SimpleTriple → ParamSpin → Set (G₁ → k)
  descent_lift_and_whittaker :
    ∀ x n (hn : 2 ≤ n) (_ : simpleType x = .typeB n hn) (δ : ParamSpin),
      hasFinCent x δ →
      ∃ (σ : ParamG) (ζ₀ : A →* kˣ) (f : G → k),
        f ∈ VG x σ ∧
        (∀ γ ∈ G_rat x, ∀ g : G, f (γ * g) = f g) ∧
        (∀ v ∈ goodU x, v ≠ auxPlace x → ∀ u ∈ KG x v, ∀ g : G, f (g * u) = f g) ∧
        (auxPlace x ∈ goodU x → ∀ u ∈ KG x (auxPlace x), ∀ g : G,
          f (g * u) = (((ζ₀ (sim x u))⁻¹ : kˣ) : k) * f g) ∧
        Wψ x (fun u => f (ιN_G x u)) ≠ 0 ∧
        (∀ h ∈ VG x σ, (fun g : G₁ => h (ιG x g)) ∈ VSpin x δ)

/-- Proposition 5.10 (v2, pp. 50–51): from `Prop510Data`, restricting `f` along
`ιG : Spin_{2n+1} →* GSpin_{2n+1}` automatically cancels the `ζ₀ ∘ sim` level twist (even at
`v = v₀`) since `sim ∘ ιG = 1`, producing a nonzero `K_{Spin}(U)`-fixed automorphic function in
`V_{Spin_{2n+1}}(δ)` with nonzero Whittaker coefficient. -/
theorem prop5_10_spin_occurrence {SimpleTriple Place ParamG ParamSpin G G₁ A N k : Type*}
    [Group G] [Group G₁] [Group A] [Group N] [CommRing k]
    {simpleType : SimpleTriple → SimpleQuasiSplitType}
    (ctx : Prop510Data (Place := Place) (ParamG := ParamG) (ParamSpin := ParamSpin)
      (G := G) (G₁ := G₁) (A := A) (N := N) (k := k) simpleType)
    (x : SimpleTriple) (n : ℕ) (hn : 2 ≤ n) (hx : simpleType x = .typeB n hn)
    (δ : ParamSpin) (hδ : ctx.hasFinCent x δ) :
    ∃ f₁ : G₁ → k,
      f₁ ∈ ctx.VSpin x δ ∧
      f₁ ≠ 0 ∧
      (∀ γ ∈ ctx.Spin_rat x, ∀ g : G₁, f₁ (γ * g) = f₁ g) ∧
      (∀ v ∈ ctx.goodU x, ∀ u ∈ ctx.KSpin x v, ∀ g : G₁, f₁ (g * u) = f₁ g) ∧
      ctx.Wψ x (fun u => f₁ (ctx.ιN_Spin x u)) ≠ 0 := by
  obtain ⟨σ, ζ₀, f, hfV, hfleft, hflevel_ne, hflevel_aux, hfW, hres⟩ :=
    ctx.descent_lift_and_whittaker x n hn hx δ hδ
  have hlevel : HasLevelOnU (ctx.goodU x) (ctx.auxPlace x) (ctx.KG x) (ctx.sim x) ζ₀ f :=
    ⟨hflevel_ne, hflevel_aux⟩
  obtain ⟨hne, hW⟩ := lemma5_4_nonzero_of_whittaker (ctx.ιG x) (ctx.ιN_Spin x)
    (ctx.ιN_G x) (ctx.N_compat x) (ctx.Wψ x) (ctx.Wψ_zero x) f hfW
  refine ⟨restrictToDerived (ctx.ιG x) f, hres f hfV, hne, ?_, ?_, hW⟩
  · exact lemma5_4_left_rational_inv (ctx.ιG x) (ctx.G_rat x) (ctx.Spin_rat x)
      (ctx.rat_compat x) f hfleft
  · exact lemma5_4_level_descent (ctx.goodU x) (ctx.auxPlace x) (ctx.KG x) (ctx.KSpin x)
      (ctx.ιG x) (ctx.sim x) (ctx.sim_Spin x) (ctx.K_compat x) ζ₀ f hlevel

/-- Direct interface wiring into `T000101.Part2ClassicalHypotheses.hProp5_10`
(exact signature `∀ x, (simpleType x).branch = .prop5_10 → Occurrence x`). -/
theorem part2_hProp5_10_of_prop510Data {SimpleTriple Place ParamG ParamSpin G G₁ A N k : Type*}
    [Group G] [Group G₁] [Group A] [Group N] [CommRing k]
    {simpleType : SimpleTriple → SimpleQuasiSplitType}
    (ctx : Prop510Data (Place := Place) (ParamG := ParamG) (ParamSpin := ParamSpin)
      (G := G) (G₁ := G₁) (A := A) (N := N) (k := k) simpleType)
    (Occurrence : SimpleTriple → Prop)
    (hocc : ∀ x,
      (∀ δ, ctx.hasFinCent x δ →
        ∃ f₁ : G₁ → k,
          f₁ ∈ ctx.VSpin x δ ∧
          f₁ ≠ 0 ∧
          (∀ γ ∈ ctx.Spin_rat x, ∀ g : G₁, f₁ (γ * g) = f₁ g) ∧
          (∀ v ∈ ctx.goodU x, ∀ u ∈ ctx.KSpin x v, ∀ g : G₁, f₁ (g * u) = f₁ g) ∧
          ctx.Wψ x (fun u => f₁ (ctx.ιN_Spin x u)) ≠ 0) →
      Occurrence x) :
    ∀ x, (simpleType x).branch = .prop5_10 → Occurrence x := by
  intro x hbranch
  have recover (t : SimpleQuasiSplitType) :
      t.branch = .prop5_10 → ∃ (n : ℕ) (hn : 2 ≤ n), t = .typeB n hn := by
    cases t using SimpleQuasiSplitType.byTag
    case typeB n hn => exact fun _ => ⟨n, hn, rfl⟩
    all_goals exact fun h => nomatch h
  obtain ⟨n, hn, hx⟩ := recover (simpleType x) hbranch
  exact hocc x (fun δ hδ => prop5_10_spin_occurrence ctx x n hn hx δ hδ)

end Proposition510Assembly

section NontrivialInstance

/-- Concrete non-abelian Siegel Levi `GL₂(ℚ) × ℚˣ` with central embedding `z ↦ (1, z)` and
spinor similitude `sim (A, z) = det(A) * z²`. -/
def sampleGL2Center : ℚˣ →* Matrix.GeneralLinearGroup (Fin 2) ℚ × ℚˣ where
  toFun z := (1, z)
  map_one' := rfl
  map_mul' _ _ := Prod.ext (mul_one 1).symm rfl

def sampleGL2Sim : Matrix.GeneralLinearGroup (Fin 2) ℚ × ℚˣ →* ℚˣ :=
  siegelSimilitude (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin 2) ℚ →* ℚˣ)

def sampleGL2SpecialLinear : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ × ℚˣ) where
  carrier := {p | p.2 = 1 ∧ Matrix.GeneralLinearGroup.det p.1 = 1}
  one_mem' := ⟨rfl, map_one _⟩
  mul_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  inv_mem' {a} ha := ⟨by simp [ha.1], by simp [ha.2]⟩

/-- Concrete verification of the center and similitude hypotheses on `GL₂(ℚ) × ℚˣ`.
The subgroup `SL₂(ℚ) × {1}` lies in the similitude kernel,
and `(ϵ*_0 - ϵ*_3) + (ϵ*_0 + ϵ*_3 - ϵ*₀) = 2 ϵ*_0 - ϵ*₀` holds on `B₂` (`n = 2`). -/
theorem sample_typeB_concrete_checks :
    (∀ (z : ℚˣ) (g : Matrix.GeneralLinearGroup (Fin 2) ℚ × ℚˣ),
      sampleGL2Center z * g = g * sampleGL2Center z) ∧
    (∀ z : ℚˣ, sampleGL2Sim (sampleGL2Center z) = z ^ 2) ∧
    (∀ u ∈ sampleGL2SpecialLinear, sampleGL2Sim u = 1) ∧
    (∀ j : Option (Fin (2 * 2)),
      longCorootMinus (n := 2) ⟨0, by omega⟩ ⟨3, by omega⟩ j +
        longCorootPlus (n := 2) ⟨0, by omega⟩ ⟨3, by omega⟩ j =
      shortCorootB (n := 2) ⟨0, by omega⟩ j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z g
    exact Prod.ext (by simp [sampleGL2Center]) (mul_comm z g.2)
  · intro z
    exact siegelSimilitude_on_center _ z
  · intro u hu
    change Matrix.GeneralLinearGroup.det u.1 * u.2 ^ 2 = 1
    rw [hu.1, hu.2]
    simp
  · intro j
    exact shortCorootB_eq_sum (n := 2) ⟨0, by omega⟩ ⟨3, by omega⟩ j

end NontrivialInstance

end Liuxiv.TypeBReciprocityRecognition
