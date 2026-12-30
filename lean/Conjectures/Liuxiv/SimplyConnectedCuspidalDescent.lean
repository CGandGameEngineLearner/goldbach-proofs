import Conjectures.Liuxiv.SimpleSubquotientDirectSum
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

/-!
# Simply connected cover extension, central cocycle twist, and quotient descent (Prop. 3.3)

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`, Proposition 3.3 (Steps 0–5 and Claims 3.4–3.6, pp. 20–27).

Reusing `Liuxiv.SimpleSubquotientDirectSum` (`T000022`), this module formalizes the four
pure group-theoretic and representation-theoretic engines of Proposition 3.3:

1. **Step 1 — Coset extension `φ_i(y x k ξ) := f_i(x)` (p. 22)**: for a normal subgroup
   `D = ker ab ≤ E` with subgroups `E_F, K, Ξ ≤ E`, a quotient map `degA : A →* Q` killing
   `ab(E_F)` and `ab(K)` and injective on `Ξ`, and `ab(K) ∩ ab(E_F) = {1}`, prove exact
   well-definedness of extending any `(E_F ∩ D)`-left-invariant, `(K ∩ D)`-right-invariant
   function `f : D → V` to `E → V` (`cosetExtension`), preserving restriction to `D`,
   nonvanishing, and `E_F` / `K` / `Ξ` invariance.
2. **Step 3 & Claim 3.6 — Central difference cocycle `σ̃ = z · σ'` and Jordan power identity
   (pp. 24–25)**: for a `Δ`-equivariant homomorphism `res : M̃ →* D` with central kernel,
   extract the central 1-cocycle `diffCocycle` between two parameters agreeing under `res`;
   for any central 1-cocycle `z`, prove `cocycleTwistParam` is a homomorphism over `p`,
   transports commuting Jordan decompositions, and satisfies the exact `m`-th power formula
   `(⟨z w * s₀, δ⟩ ^ m).left = (∏ j < m, φ (δ ^ j) (z w)) * (⟨s₀, δ⟩ ^ m).left` used in
   Claim 3.6.
3. **Step 5 — Quotient descent along `pr₁ : M̃ →* M` (p. 26)**: for a surjective homomorphism
   `pr₁ : M̃ →* M` with kernel `Z`, prove unique descent of `Z`-invariant functions
   `φ₁ = φ_M ∘ pr₁` (`descendAlongSurj`), preserving nonvanishing, `M(F)`-left-invariance,
   `K_M(U)`-right-invariance, central characters, and Hecke eigenfunction eigenvalues under
   fiber-compatible Hecke operators.
4. **Proposition 3.3 assembly (`prop3_3_of_descent_data`)**: explicitly package the remaining
   global/analytic inputs (Steps 0–5, including the torus special case `D = 1`) and use
   `T000022` to extract an irreducible (simple) `R`-subquotient `π_M` retaining a nonzero
   `K_M(U)`-invariant simultaneous `H_v`-eigenvector for all `v ∈ U`.
-/

open Liuxiv.SimpleSubquotientDirectSum SemidirectProduct

namespace Liuxiv.SimplyConnectedCuspidalDescent

section CosetExtension

variable {E A Q V : Type*} [Group E] [Group A] [Group Q] [Zero V]

/-- Hypothesis bundle for Proposition 3.3, Step 1 (v2, p. 22): extending a function on
`D = ker ab` to `E` via `φ(y x k ξ) := f(x)` with `y ∈ E_F`, `x ∈ D`, `k ∈ K`, `ξ ∈ Ξ`. -/
structure CosetExtensionData (ab : E →* A) (degA : A →* Q)
    (EF K Xi : Subgroup E) : Prop where
  degA_EF : ∀ y ∈ EF, degA (ab y) = 1
  degA_K : ∀ k ∈ K, degA (ab k) = 1
  degA_Xi_inj : ∀ ξ₁ ∈ Xi, ∀ ξ₂ ∈ Xi, degA (ab ξ₁) = degA (ab ξ₂) → ξ₁ = ξ₂
  disjoint_ab : ∀ y ∈ EF, ∀ k ∈ K, ab y = ab k → ab y = 1

omit [Zero V] in
/-- Step 1 well-definedness (v2, p. 22): if `y x k ξ = y' x' k' ξ'` under
`CosetExtensionData`, then `ξ = ξ'`, `y'⁻¹ y ∈ ker ab`, `k k'⁻¹ ∈ ker ab`, and
`x' = (y'⁻¹ y) x (k k'⁻¹)`, so any `(EF ∩ ker ab)`-left-invariant and `(K ∩ ker ab)`-right-
invariant function `f` satisfies `f x' = f x`. -/
theorem cosetExtension_well_defined {ab : E →* A} {degA : A →* Q}
    {EF K Xi : Subgroup E} (hdata : CosetExtensionData ab degA EF K Xi)
    (f : ab.ker → V)
    (hf_left : ∀ (y : ab.ker), y.1 ∈ EF → ∀ x : ab.ker, f (y * x) = f x)
    (hf_right : ∀ (k : ab.ker), k.1 ∈ K → ∀ x : ab.ker, f (x * k) = f x)
    {y y' : E} (hy : y ∈ EF) (hy' : y' ∈ EF)
    {x x' : ab.ker}
    {k k' : E} (hk : k ∈ K) (hk' : k' ∈ K)
    {ξ ξ' : E} (hξ : ξ ∈ Xi) (hξ' : ξ' ∈ Xi)
    (heq : y * x.1 * k * ξ = y' * x'.1 * k' * ξ') :
    ξ = ξ' ∧ y'⁻¹ * y ∈ ab.ker ∧ k * k'⁻¹ ∈ ab.ker ∧ f x' = f x := by
  have hab_eq : ab y * ab k * ab ξ = ab y' * ab k' * ab ξ' := by
    have h := congrArg ab heq
    simp only [map_mul, MonoidHom.mem_ker.mp x.2, MonoidHom.mem_ker.mp x'.2, mul_one] at h
    exact h
  have hdeg_eq : degA (ab ξ) = degA (ab ξ') := by
    have h := congrArg degA hab_eq
    simp only [map_mul, hdata.degA_EF y hy, hdata.degA_EF y' hy',
      hdata.degA_K k hk, hdata.degA_K k' hk', one_mul] at h
    exact h
  have hξ_eq : ξ = ξ' := hdata.degA_Xi_inj ξ hξ ξ' hξ' hdeg_eq
  subst hξ_eq
  have hab_yk : ab (y'⁻¹ * y) = ab (k' * k⁻¹) := by
    have h1 : ab y * ab k = ab y' * ab k' := mul_right_cancel hab_eq
    calc ab (y'⁻¹ * y) = (ab y')⁻¹ * ab y := by rw [map_mul, map_inv]
      _ = (ab y')⁻¹ * (ab y' * ab k') * (ab k)⁻¹ := by
          rw [← h1, mul_assoc, mul_inv_cancel_right]
      _ = ab k' * (ab k)⁻¹ := by group
      _ = ab (k' * k⁻¹) := by rw [map_mul, map_inv]
  have hy_ker : y'⁻¹ * y ∈ ab.ker := by
    change ab (y'⁻¹ * y) = 1
    exact hdata.disjoint_ab (y'⁻¹ * y) (EF.mul_mem (EF.inv_mem hy') hy)
      (k' * k⁻¹) (K.mul_mem hk' (K.inv_mem hk)) hab_yk
  have hk_ker : k * k'⁻¹ ∈ ab.ker := by
    have hkk' : ab (k' * k⁻¹) = 1 := hab_yk.symm.trans hy_ker
    change ab (k * k'⁻¹) = 1
    have hinv : (k' * k⁻¹)⁻¹ = k * k'⁻¹ := by group
    rw [← hinv, map_inv, hkk', inv_one]
  have hyxk : y * x.1 * k = y' * x'.1 * k' := mul_right_cancel heq
  have hx'_val : x'.1 = (y'⁻¹ * y) * x.1 * (k * k'⁻¹) := by
    calc x'.1 = y'⁻¹ * (y' * x'.1 * k') * k'⁻¹ := by group
      _ = y'⁻¹ * (y * x.1 * k) * k'⁻¹ := by rw [hyxk]
      _ = (y'⁻¹ * y) * x.1 * (k * k'⁻¹) := by group
  let yD : ab.ker := ⟨y'⁻¹ * y, hy_ker⟩
  let kD : ab.ker := ⟨k * k'⁻¹, hk_ker⟩
  have hx'_eq : x' = yD * x * kD := Subtype.ext hx'_val
  have hfx : f x' = f x := by
    rw [hx'_eq, hf_right kD (K.mul_mem hk (K.inv_mem hk')),
      hf_left yD (EF.mul_mem (EF.inv_mem hy') hy)]
  exact ⟨rfl, hy_ker, hk_ker, hfx⟩

/-- Step 1 coset extension `φ(y x k ξ) := f(x)` (and `0` outside `EF · ker ab · K · Xi`). -/
noncomputable def cosetExtension {ab : E →* A}
    (EF K Xi : Subgroup E) (f : ab.ker → V) (g : E) : V :=
  open Classical in
  if h : ∃ (y : E) (x : ab.ker) (k ξ : E),
      y ∈ EF ∧ k ∈ K ∧ ξ ∈ Xi ∧ g = y * x.1 * k * ξ then
    f h.choose_spec.choose
  else 0

theorem cosetExtension_apply {ab : E →* A} {degA : A →* Q}
    {EF K Xi : Subgroup E} (hdata : CosetExtensionData ab degA EF K Xi)
    (f : ab.ker → V)
    (hf_left : ∀ (y : ab.ker), y.1 ∈ EF → ∀ x : ab.ker, f (y * x) = f x)
    (hf_right : ∀ (k : ab.ker), k.1 ∈ K → ∀ x : ab.ker, f (x * k) = f x)
    {y : E} (hy : y ∈ EF) (x : ab.ker) {k : E} (hk : k ∈ K) {ξ : E} (hξ : ξ ∈ Xi) :
    cosetExtension EF K Xi f (y * x.1 * k * ξ) = f x := by
  classical
  have hex : ∃ (y₁ : E) (x₁ : ab.ker) (k₁ ξ₁ : E),
      y₁ ∈ EF ∧ k₁ ∈ K ∧ ξ₁ ∈ Xi ∧ y * x.1 * k * ξ = y₁ * x₁.1 * k₁ * ξ₁ :=
    ⟨y, x, k, ξ, hy, hk, hξ, rfl⟩
  unfold cosetExtension
  split
  · rename_i h
    obtain ⟨k₁, ξ₁, hy₁, hk₁, hξ₁, heq⟩ := h.choose_spec.choose_spec
    exact (cosetExtension_well_defined hdata f hf_left hf_right hy hy₁ hk hk₁ hξ hξ₁ heq).2.2.2
  · rename_i h
    exact (h hex).elim

theorem cosetExtension_restrict {ab : E →* A} {degA : A →* Q}
    {EF K Xi : Subgroup E} (hdata : CosetExtensionData ab degA EF K Xi)
    (f : ab.ker → V)
    (hf_left : ∀ (y : ab.ker), y.1 ∈ EF → ∀ x : ab.ker, f (y * x) = f x)
    (hf_right : ∀ (k : ab.ker), k.1 ∈ K → ∀ x : ab.ker, f (x * k) = f x)
    (x : ab.ker) :
    cosetExtension EF K Xi f x.1 = f x := by
  have h := cosetExtension_apply hdata f hf_left hf_right
    EF.one_mem x K.one_mem Xi.one_mem
  simpa only [one_mul, mul_one] using h

theorem cosetExtension_ne_zero {ab : E →* A} {degA : A →* Q}
    {EF K Xi : Subgroup E} (hdata : CosetExtensionData ab degA EF K Xi)
    (f : ab.ker → V)
    (hf_left : ∀ (y : ab.ker), y.1 ∈ EF → ∀ x : ab.ker, f (y * x) = f x)
    (hf_right : ∀ (k : ab.ker), k.1 ∈ K → ∀ x : ab.ker, f (x * k) = f x)
    (hf_ne : ∃ x : ab.ker, f x ≠ 0) :
    ∃ g : E, cosetExtension EF K Xi f g ≠ 0 := by
  obtain ⟨x, hx⟩ := hf_ne
  exact ⟨x.1, by rw [cosetExtension_restrict hdata f hf_left hf_right x]; exact hx⟩

theorem cosetExtension_left_EF_inv {ab : E →* A} {degA : A →* Q}
    {EF K Xi : Subgroup E} (hdata : CosetExtensionData ab degA EF K Xi)
    (f : ab.ker → V)
    (hf_left : ∀ (y : ab.ker), y.1 ∈ EF → ∀ x : ab.ker, f (y * x) = f x)
    (hf_right : ∀ (k : ab.ker), k.1 ∈ K → ∀ x : ab.ker, f (x * k) = f x)
    {y₀ : E} (hy₀ : y₀ ∈ EF) (g : E) :
    cosetExtension EF K Xi f (y₀ * g) = cosetExtension EF K Xi f g := by
  classical
  by_cases hg : ∃ (y : E) (x : ab.ker) (k ξ : E),
      y ∈ EF ∧ k ∈ K ∧ ξ ∈ Xi ∧ g = y * x.1 * k * ξ
  · obtain ⟨y, x, k, ξ, hy, hk, hξ, rfl⟩ := hg
    have hassoc : y₀ * (y * x.1 * k * ξ) = (y₀ * y) * x.1 * k * ξ := by group
    rw [hassoc, cosetExtension_apply hdata f hf_left hf_right (EF.mul_mem hy₀ hy) x hk hξ,
      cosetExtension_apply hdata f hf_left hf_right hy x hk hξ]
  · have hnot : ¬ ∃ (y : E) (x : ab.ker) (k ξ : E),
        y ∈ EF ∧ k ∈ K ∧ ξ ∈ Xi ∧ y₀ * g = y * x.1 * k * ξ := by
      rintro ⟨y, x, k, ξ, hy, hk, hξ, heq⟩
      apply hg
      refine ⟨y₀⁻¹ * y, x, k, ξ, EF.mul_mem (EF.inv_mem hy₀) hy, hk, hξ, ?_⟩
      calc g = y₀⁻¹ * (y₀ * g) := by group
        _ = y₀⁻¹ * (y * x.1 * k * ξ) := by rw [heq]
        _ = (y₀⁻¹ * y) * x.1 * k * ξ := by group
    simp only [cosetExtension, hnot, hg, ↓reduceDIte]

theorem cosetExtension_right_Xi_inv {ab : E →* A} {degA : A →* Q}
    {EF K Xi : Subgroup E} (hdata : CosetExtensionData ab degA EF K Xi)
    (f : ab.ker → V)
    (hf_left : ∀ (y : ab.ker), y.1 ∈ EF → ∀ x : ab.ker, f (y * x) = f x)
    (hf_right : ∀ (k : ab.ker), k.1 ∈ K → ∀ x : ab.ker, f (x * k) = f x)
    {ξ₀ : E} (hξ₀ : ξ₀ ∈ Xi) (g : E) :
    cosetExtension EF K Xi f (g * ξ₀) = cosetExtension EF K Xi f g := by
  classical
  by_cases hg : ∃ (y : E) (x : ab.ker) (k ξ : E),
      y ∈ EF ∧ k ∈ K ∧ ξ ∈ Xi ∧ g = y * x.1 * k * ξ
  · obtain ⟨y, x, k, ξ, hy, hk, hξ, rfl⟩ := hg
    have hassoc : y * x.1 * k * ξ * ξ₀ = y * x.1 * k * (ξ * ξ₀) := by group
    rw [hassoc, cosetExtension_apply hdata f hf_left hf_right hy x hk (Xi.mul_mem hξ hξ₀),
      cosetExtension_apply hdata f hf_left hf_right hy x hk hξ]
  · have hnot : ¬ ∃ (y : E) (x : ab.ker) (k ξ : E),
        y ∈ EF ∧ k ∈ K ∧ ξ ∈ Xi ∧ g * ξ₀ = y * x.1 * k * ξ := by
      rintro ⟨y, x, k, ξ, hy, hk, hξ, heq⟩
      apply hg
      refine ⟨y, x, k, ξ * ξ₀⁻¹, hy, hk, Xi.mul_mem hξ (Xi.inv_mem hξ₀), ?_⟩
      calc g = (g * ξ₀) * ξ₀⁻¹ := by group
        _ = (y * x.1 * k * ξ) * ξ₀⁻¹ := by rw [heq]
        _ = y * x.1 * k * (ξ * ξ₀⁻¹) := by group
    simp only [cosetExtension, hnot, hg, ↓reduceDIte]

end CosetExtension

section CentralCocycleAndClaim36

variable {W Δ M D : Type*} [Group W] [Group Δ] [Group M] [Group D]
  (p : W →* Δ) (φM : Δ →* MulAut M) (φD : Δ →* MulAut D)

/-- Difference `z(w) = (σTilde w).left * ((σ' w).left)⁻¹` between two parameters into `M ⋊ Δ`
over `p` (Proposition 3.3, Step 3, p. 24). -/
def diffCocycle (σ' σTilde : W →* M ⋊[φM] Δ) (w : W) : M :=
  (σTilde w).left * ((σ' w).left)⁻¹

theorem diffCocycle_mul (σ' σTilde : W →* M ⋊[φM] Δ) (w : W) :
    (σTilde w).left = diffCocycle φM σ' σTilde w * (σ' w).left := by
  simp [diffCocycle]

theorem diffCocycle_mem_ker (res : M →* D)
    (σ' σTilde : W →* M ⋊[φM] Δ)
    (hres : ∀ w, res (σ' w).left = res (σTilde w).left) (w : W) :
    diffCocycle φM σ' σTilde w ∈ res.ker := by
  change res ((σTilde w).left * ((σ' w).left)⁻¹) = 1
  rw [map_mul, map_inv, hres w, mul_inv_cancel]

theorem diffCocycle_cocycle (res : M →* D)
    (hker_central : ∀ z ∈ res.ker, ∀ m : M, z * m = m * z)
    (σ' σTilde : W →* M ⋊[φM] Δ)
    (hσ' : ∀ w, (σ' w).right = p w) (hσTilde : ∀ w, (σTilde w).right = p w)
    (hres : ∀ w, res (σ' w).left = res (σTilde w).left) (w u : W) :
    diffCocycle φM σ' σTilde (w * u) =
      diffCocycle φM σ' σTilde w * φM (p w) (diffCocycle φM σ' σTilde u) := by
  have hz_u : diffCocycle φM σ' σTilde u ∈ res.ker := diffCocycle_mem_ker φM res σ' σTilde hres u
  have hφ_central : ∀ m : M, φM (p w) (diffCocycle φM σ' σTilde u) * m =
      m * φM (p w) (diffCocycle φM σ' σTilde u) := by
    intro m
    have h1 := congrArg (φM (p w)) (hker_central _ hz_u ((φM (p w))⁻¹ m))
    simpa [map_mul] using h1
  have hmul_tilde : (σTilde (w * u)).left = (σTilde w).left * φM (p w) (σTilde u).left := by
    rw [map_mul, SemidirectProduct.mul_left, hσTilde w]
  have hmul_prime : (σ' (w * u)).left = (σ' w).left * φM (p w) (σ' u).left := by
    rw [map_mul, SemidirectProduct.mul_left, hσ' w]
  unfold diffCocycle
  rw [hmul_tilde, hmul_prime, mul_inv_rev, map_mul, map_inv]
  have hcomm := hφ_central ((σ' w).left)⁻¹
  unfold diffCocycle at hcomm
  rw [map_mul, map_inv] at hcomm
  calc (σTilde w).left * (φM (p w)) (σTilde u).left * (((φM (p w)) (σ' u).left)⁻¹ * ((σ' w).left)⁻¹)
      = (σTilde w).left * (((φM (p w)) (σTilde u).left * ((φM (p w)) (σ' u).left)⁻¹) * ((σ' w).left)⁻¹) := by
          simp only [mul_assoc]
    _ = (σTilde w).left * (((σ' w).left)⁻¹ * ((φM (p w)) (σTilde u).left * ((φM (p w)) (σ' u).left)⁻¹)) := by
          rw [hcomm]
    _ = (σTilde w).left * ((σ' w).left)⁻¹ * ((φM (p w)) (σTilde u).left * ((φM (p w)) (σ' u).left)⁻¹) := by
          simp only [mul_assoc]

theorem diffCocycle_unramified (σ' σTilde : W →* M ⋊[φM] Δ) (I : Subgroup W)
    (hσ' : ∀ w ∈ I, σ' w = 1) (hσTilde : ∀ w ∈ I, σTilde w = 1) :
    ∀ w ∈ I, diffCocycle φM σ' σTilde w = 1 := by
  intro w hw
  change (σTilde w).left * ((σ' w).left)⁻¹ = 1
  rw [hσTilde w hw, hσ' w hw]
  simp

/-- A central 1-cocycle `z : W → Z(M)` for the action `φM ∘ p`. -/
structure CentralCocycle where
  toFun : W → M
  central : ∀ w (m : M), toFun w * m = m * toFun w
  cocycle : ∀ w u, toFun (w * u) = toFun w * φM (p w) (toFun u)

theorem CentralCocycle.map_one {p : W →* Δ} {φM : Δ →* MulAut M}
    (z : CentralCocycle p φM) : z.toFun 1 = 1 := by
  have h := z.cocycle 1 1
  rw [mul_one, _root_.map_one p, _root_.map_one φM, MulAut.one_apply] at h
  exact mul_left_cancel (h.symm.trans (mul_one (z.toFun 1)).symm)

/-- Twist a parameter `σ' : W →* M ⋊ Δ` by a central 1-cocycle `z : W → Z(M)` (Step 3 &
Claim 3.6, pp. 24–25). -/
def cocycleTwistParam (z : CentralCocycle p φM)
    (σ' : W →* M ⋊[φM] Δ) (hσ' : ∀ w, (σ' w).right = p w) :
    W →* M ⋊[φM] Δ where
  toFun w := ⟨z.toFun w * (σ' w).left, p w⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ (map_one p)
    simp [z.map_one]
  map_mul' w u := by
    refine SemidirectProduct.ext ?_ (map_mul p w u)
    have hmul : (σ' (w * u)).left = (σ' w).left * φM (p w) (σ' u).left := by
      rw [map_mul, SemidirectProduct.mul_left, hσ' w]
    have hcomm : φM (p w) (z.toFun u) * (σ' w).left = (σ' w).left * φM (p w) (z.toFun u) := by
      have h1 := congrArg (φM (p w)) (z.central u ((φM (p w))⁻¹ (σ' w).left))
      simpa [map_mul] using h1
    change z.toFun (w * u) * (σ' (w * u)).left =
      z.toFun w * (σ' w).left * φM (p w) (z.toFun u * (σ' u).left)
    rw [z.cocycle w u, hmul, map_mul]
    calc z.toFun w * φM (p w) (z.toFun u) * ((σ' w).left * φM (p w) (σ' u).left)
        = z.toFun w * (φM (p w) (z.toFun u) * (σ' w).left) * φM (p w) (σ' u).left := by
            simp only [mul_assoc]
      _ = z.toFun w * ((σ' w).left * φM (p w) (z.toFun u)) * φM (p w) (σ' u).left := by
            rw [hcomm]
      _ = z.toFun w * (σ' w).left * (φM (p w) (z.toFun u) * φM (p w) (σ' u).left) := by
            simp only [mul_assoc]

theorem cocycleTwistParam_apply (z : CentralCocycle p φM)
    (σ' : W →* M ⋊[φM] Δ) (hσ' : ∀ w, (σ' w).right = p w) (w : W) :
    cocycleTwistParam p φM z σ' hσ' w = ⟨z.toFun w * (σ' w).left, p w⟩ :=
  rfl

/-- Claim 3.6 (v2, p. 25), Jordan transport: twisting by a central 1-cocycle preserves
commuting Jordan decompositions `σ'(w) = ⟨s₀, p w⟩ * inl u₀`. -/
theorem cocycleTwistParam_jordan_decomp (z : CentralCocycle p φM)
    (σ' : W →* M ⋊[φM] Δ) (hσ' : ∀ w, (σ' w).right = p w)
    (w : W) (s₀ u₀ : M)
    (hdecomp : σ' w = (⟨s₀, p w⟩ : M ⋊[φM] Δ) * SemidirectProduct.inl u₀)
    (hcomm : Commute (⟨s₀, p w⟩ : M ⋊[φM] Δ) (SemidirectProduct.inl u₀)) :
    cocycleTwistParam p φM z σ' hσ' w =
        (⟨z.toFun w * s₀, p w⟩ : M ⋊[φM] Δ) * SemidirectProduct.inl u₀ ∧
      Commute (⟨z.toFun w * s₀, p w⟩ : M ⋊[φM] Δ) (SemidirectProduct.inl u₀) := by
  have hleft : (σ' w).left = s₀ * φM (p w) u₀ := by
    have h := congrArg SemidirectProduct.left hdecomp
    simpa [SemidirectProduct.mul_left, SemidirectProduct.left_inl] using h
  have hcomm_left : s₀ * φM (p w) u₀ = u₀ * s₀ := by
    have h := congrArg SemidirectProduct.left hcomm.eq
    simpa [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl] using h
  constructor
  · refine SemidirectProduct.ext ?_ (mul_one (p w)).symm
    change z.toFun w * (σ' w).left = z.toFun w * s₀ * φM (p w) u₀
    rw [hleft, mul_assoc]
  · refine SemidirectProduct.ext ?_ (by simp)
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply]
    rw [mul_assoc, hcomm_left, ← mul_assoc, z.central w u₀, mul_assoc]

/-- Norm element `N_m(c, δ) = c · φ(δ)(c) · … · φ(δ^{m-1})(c)` appearing in the `m`-th power
of `(c * s, δ)` inside `M ⋊ Δ` (Claim 3.6, p. 25). -/
def centralTwistedNorm (c : M) (δ : Δ) : ℕ → M
  | 0 => 1
  | m + 1 => centralTwistedNorm c δ m * φM (δ ^ m) c

theorem centralTwistedNorm_central (c : M) (hc : ∀ m : M, c * m = m * c) (δ : Δ) (n : ℕ) :
    ∀ m : M, centralTwistedNorm φM c δ n * m = m * centralTwistedNorm φM c δ n := by
  induction n with
  | zero =>
    intro m
    simp [centralTwistedNorm]
  | succ n ih =>
    intro m
    have hφ : ∀ x : M, φM (δ ^ n) c * x = x * φM (δ ^ n) c := by
      intro x
      have h1 := congrArg (φM (δ ^ n)) (hc ((φM (δ ^ n))⁻¹ x))
      simpa [map_mul] using h1
    change centralTwistedNorm φM c δ n * φM (δ ^ n) c * m =
      m * (centralTwistedNorm φM c δ n * φM (δ ^ n) c)
    rw [mul_assoc, hφ m, ← mul_assoc, ih m, mul_assoc]

/-- Claim 3.6 power formula (v2, p. 25): for any central `c ∈ Z(M)` and `s ∈ M`,
`(⟨c * s, δ⟩ ^ n).left = centralTwistedNorm φM c δ n * (⟨s, δ⟩ ^ n).left`, where the
first factor is central in `M` (hence commutes with `(⟨s, δ⟩ ^ n).left`). -/
theorem central_mul_pow_left (c : M) (hc : ∀ m : M, c * m = m * c) (s : M) (δ : Δ) (n : ℕ) :
    ((⟨c * s, δ⟩ : M ⋊[φM] Δ) ^ n).left =
      centralTwistedNorm φM c δ n * ((⟨s, δ⟩ : M ⋊[φM] Δ) ^ n).left ∧
      ((⟨c * s, δ⟩ : M ⋊[φM] Δ) ^ n).right = δ ^ n := by
  induction n with
  | zero =>
    simp [centralTwistedNorm]
  | succ n ih =>
    obtain ⟨ihl, ihr⟩ := ih
    have hs_right : ((⟨s, δ⟩ : M ⋊[φM] Δ) ^ n).right = δ ^ n := by
      clear ihl ihr
      induction n with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, SemidirectProduct.mul_right, ihk, pow_succ]
    have hφ : ∀ x : M, φM (δ ^ n) c * x = x * φM (δ ^ n) c := by
      intro x
      have h1 := congrArg (φM (δ ^ n)) (hc ((φM (δ ^ n))⁻¹ x))
      simpa [map_mul] using h1
    constructor
    · rw [pow_succ, SemidirectProduct.mul_left, ihr, ihl, map_mul,
        pow_succ (⟨s, δ⟩ : M ⋊[φM] Δ), SemidirectProduct.mul_left, hs_right]
      change centralTwistedNorm φM c δ n * ((⟨s, δ⟩ : M ⋊[φM] Δ) ^ n).left *
          (φM (δ ^ n) c * φM (δ ^ n) s) =
        centralTwistedNorm φM c δ n * φM (δ ^ n) c *
          (((⟨s, δ⟩ : M ⋊[φM] Δ) ^ n).left * φM (δ ^ n) s)
      rw [← mul_assoc (centralTwistedNorm φM c δ n * ((⟨s, δ⟩ : M ⋊[φM] Δ) ^ n).left),
        mul_assoc (centralTwistedNorm φM c δ n), ← hφ ((⟨s, δ⟩ : M ⋊[φM] Δ) ^ n).left]
      simp only [mul_assoc]
    · rw [pow_succ, SemidirectProduct.mul_right, ihr, pow_succ]

end CentralCocycleAndClaim36

section QuotientDescentStep5

variable {Mtilde M V : Type*} [Group Mtilde] [Group M]

/-- Step 5 descent (v2, p. 26): given a surjective homomorphism `pr₁ : M̃ →* M`, any
`ker pr₁`-left-invariant function `φ₁ : M̃ → V` descends to a unique `φ_M : M → V`
satisfying `φ_M ∘ pr₁ = φ₁`. -/
noncomputable def descendAlongSurj (pr₁ : Mtilde →* M) (hsurj : Function.Surjective pr₁)
    (φ₁ : Mtilde → V) : M → V :=
  fun m => φ₁ (hsurj m).choose

theorem descendAlongSurj_comp (pr₁ : Mtilde →* M) (hsurj : Function.Surjective pr₁)
    (φ₁ : Mtilde → V) (hinv : ∀ z ∈ pr₁.ker, ∀ g : Mtilde, φ₁ (z * g) = φ₁ g)
    (g : Mtilde) :
    descendAlongSurj pr₁ hsurj φ₁ (pr₁ g) = φ₁ g := by
  unfold descendAlongSurj
  let g₀ := (hsurj (pr₁ g)).choose
  have hg₀ : pr₁ g₀ = pr₁ g := (hsurj (pr₁ g)).choose_spec
  have hmem : g₀ * g⁻¹ ∈ pr₁.ker := by
    change pr₁ (g₀ * g⁻¹) = 1
    rw [map_mul, map_inv, hg₀, mul_inv_cancel]
  have hrewrite : g₀ = (g₀ * g⁻¹) * g := by group
  change φ₁ g₀ = φ₁ g
  rw [hrewrite, hinv _ hmem g]

theorem descendAlongSurj_unique (pr₁ : Mtilde →* M) (hsurj : Function.Surjective pr₁)
    (φ₁ : Mtilde → V) {φM₁ φM₂ : M → V}
    (h₁ : ∀ g, φM₁ (pr₁ g) = φ₁ g) (h₂ : ∀ g, φM₂ (pr₁ g) = φ₁ g) :
    φM₁ = φM₂ := by
  funext m
  obtain ⟨g, rfl⟩ := hsurj m
  exact (h₁ g).trans (h₂ g).symm

theorem descendAlongSurj_ne_zero [Zero V] (pr₁ : Mtilde →* M) (hsurj : Function.Surjective pr₁)
    (φ₁ : Mtilde → V) (hinv : ∀ z ∈ pr₁.ker, ∀ g : Mtilde, φ₁ (z * g) = φ₁ g)
    (hne : ∃ g : Mtilde, φ₁ g ≠ 0) :
    ∃ m : M, descendAlongSurj pr₁ hsurj φ₁ m ≠ 0 := by
  obtain ⟨g, hg⟩ := hne
  exact ⟨pr₁ g, by rw [descendAlongSurj_comp pr₁ hsurj φ₁ hinv g]; exact hg⟩

/-- Left invariance transfers from `Htilde` to `pr₁ '' Htilde` (e.g., `M̃(F) ↠ M(F)`). -/
theorem descendAlongSurj_left_inv (pr₁ : Mtilde →* M) (hsurj : Function.Surjective pr₁)
    (φ₁ : Mtilde → V) (hinv : ∀ z ∈ pr₁.ker, ∀ g : Mtilde, φ₁ (z * g) = φ₁ g)
    (Htilde : Set Mtilde) (H : Set M)
    (hsurj_H : ∀ h ∈ H, ∃ ht ∈ Htilde, pr₁ ht = h)
    (hleft : ∀ ht ∈ Htilde, ∀ g : Mtilde, φ₁ (ht * g) = φ₁ g) :
    ∀ h ∈ H, ∀ m : M, descendAlongSurj pr₁ hsurj φ₁ (h * m) = descendAlongSurj pr₁ hsurj φ₁ m := by
  intro h hh m
  obtain ⟨ht, hht, rfl⟩ := hsurj_H h hh
  obtain ⟨g, rfl⟩ := hsurj m
  rw [← map_mul, descendAlongSurj_comp pr₁ hsurj φ₁ hinv,
    descendAlongSurj_comp pr₁ hsurj φ₁ hinv, hleft ht hht g]

/-- Right invariance transfers from `Ktilde` to `pr₁ '' Ktilde` (e.g., `M̃(𝒪_v) ↠ M(𝒪_v)`). -/
theorem descendAlongSurj_right_inv (pr₁ : Mtilde →* M) (hsurj : Function.Surjective pr₁)
    (φ₁ : Mtilde → V) (hinv : ∀ z ∈ pr₁.ker, ∀ g : Mtilde, φ₁ (z * g) = φ₁ g)
    (Ktilde : Set Mtilde) (K : Set M)
    (hsurj_K : ∀ k ∈ K, ∃ kt ∈ Ktilde, pr₁ kt = k)
    (hright : ∀ kt ∈ Ktilde, ∀ g : Mtilde, φ₁ (g * kt) = φ₁ g) :
    ∀ k ∈ K, ∀ m : M, descendAlongSurj pr₁ hsurj φ₁ (m * k) = descendAlongSurj pr₁ hsurj φ₁ m := by
  intro k hk m
  obtain ⟨kt, hkt, rfl⟩ := hsurj_K k hk
  obtain ⟨g, rfl⟩ := hsurj m
  rw [← map_mul, descendAlongSurj_comp pr₁ hsurj φ₁ hinv,
    descendAlongSurj_comp pr₁ hsurj φ₁ hinv, hright kt hkt g]

/-- Step 5 Hecke eigenfunction descent (v2, p. 26): if a Hecke operator `Ttilde` on `M̃`
intertwines pullback along `pr₁` with a Hecke operator `T` on `M`, then `Ttilde φ₁ = c • φ₁`
descends to `T (descendAlongSurj pr₁ hsurj φ₁) = c • descendAlongSurj pr₁ hsurj φ₁`. -/
theorem descendAlongSurj_hecke_eigen {Mtilde M V k : Type*}
    [Group Mtilde] [Group M] [SMul k V]
    (pr₁ : Mtilde →* M) (hsurj : Function.Surjective pr₁)
    (φ₁ : Mtilde → V) (hinv : ∀ z ∈ pr₁.ker, ∀ g : Mtilde, φ₁ (z * g) = φ₁ g)
    (Ttilde : (Mtilde → V) → (Mtilde → V)) (T : (M → V) → (M → V))
    (hcompat : ∀ ψ : M → V, ∀ g : Mtilde, Ttilde (ψ ∘ pr₁) g = T ψ (pr₁ g))
    (c : k) (heig : ∀ g : Mtilde, Ttilde φ₁ g = c • φ₁ g) :
    ∀ m : M, T (descendAlongSurj pr₁ hsurj φ₁) m = c • descendAlongSurj pr₁ hsurj φ₁ m := by
  intro m
  obtain ⟨g, rfl⟩ := hsurj m
  have hcomp : descendAlongSurj pr₁ hsurj φ₁ ∘ pr₁ = φ₁ := by
    funext x
    exact descendAlongSurj_comp pr₁ hsurj φ₁ hinv x
  rw [← hcompat (descendAlongSurj pr₁ hsurj φ₁) g, hcomp, heig g,
    descendAlongSurj_comp pr₁ hsurj φ₁ hinv g]

end QuotientDescentStep5

section Prop3_3Assembly

/-- Explicit packaging of the remaining global/analytic inputs for Proposition 3.3
(v2, Steps 0–5, pp. 20–27), connecting `descendAlongSurj` and `T000022` to produce an
irreducible cuspidal representation `π_M` on `M` (handling both general `M` and the torus
case `D = 1`). -/
structure Prop33DescentData (k R ModM Mtilde M V Place : Type*)
    [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup ModM] [Module R ModM] [Module k ModM] [IsScalarTower k R ModM]
    [Group Mtilde] [Group M] [AddCommGroup V] [Module k V]
    (U : Set Place) (HAlg : Place → Type*) where
  pr₁ : Mtilde →* M
  pr₁_surj : Function.Surjective pr₁
  Ktilde : Set Mtilde
  KM : Set M
  pr₁_K_surj : ∀ u ∈ KM, ∃ ut ∈ Ktilde, pr₁ ut = u
  heckeMtilde : ∀ v, HAlg v → (Mtilde → V) → (Mtilde → V)
  heckeM : ∀ v, HAlg v → (M → V) → (M → V)
  hecke_compat : ∀ v ∈ U, ∀ a : HAlg v, ∀ ψ : M → V, ∀ g : Mtilde,
    heckeMtilde v a (ψ ∘ pr₁) g = heckeM v a ψ (pr₁ g)
  targetEigen : ∀ v, HAlg v → k
  /-- Steps 1–4 + Step 5 weak approximation output: a nonzero `Z(D̃)`-invariant cuspidal
  function `φ₁` on `M̃` which is `K_M̃(U)`-invariant and a Hecke eigenfunction at all `v ∈ U`. -/
  φ₁ : Mtilde → V
  φ₁_ne_zero : ∃ g : Mtilde, φ₁ g ≠ 0
  φ₁_ker_inv : ∀ z ∈ pr₁.ker, ∀ g : Mtilde, φ₁ (z * g) = φ₁ g
  φ₁_K_inv : ∀ ut ∈ Ktilde, ∀ g : Mtilde, φ₁ (g * ut) = φ₁ g
  φ₁_hecke : ∀ v ∈ U, ∀ a : HAlg v, ∀ g : Mtilde,
    heckeMtilde v a φ₁ g = targetEigen v a • φ₁ g
  /-- Realization of the descended function `φ_M` inside the cuspidal `R`-module `ModM`. -/
  KFix : Set R
  heckeElem : ∀ v, HAlg v → R
  realize : (M → V) →ₗ[k] ModM
  realize_ne_zero : ∀ ψ : M → V, (∃ m, ψ m ≠ 0) → realize ψ ≠ 0
  realize_inv : ∀ ψ : M → V, (∀ u ∈ KM, ∀ m : M, ψ (m * u) = ψ m) →
    ∀ r ∈ KFix, r • realize ψ = realize ψ
  realize_hecke : ∀ v ∈ U, ∀ a : HAlg v, ∀ ψ : M → V,
    heckeElem v a • realize ψ = realize (heckeM v a ψ)

/-- Proposition 3.3 assembly (v2, pp. 20–27): descend `φ₁` along `pr₁ : M̃ ↠ M` via
`descendAlongSurj` and extract a simple (irreducible) `R`-subquotient `π_M` via `T000022`
retaining a nonzero `K_M(U)`-invariant simultaneous `H_v`-eigenvector at every `v ∈ U`. -/
theorem prop3_3_of_descent_data {k R ModM Mtilde M V Place : Type*}
    [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup ModM] [Module R ModM] [Module k ModM] [IsScalarTower k R ModM]
    [Group Mtilde] [Group M] [AddCommGroup V] [Module k V]
    {U : Set Place} {HAlg : Place → Type*}
    (ctx : Prop33DescentData k R ModM Mtilde M V Place U HAlg) :
    let φM : M → V := descendAlongSurj ctx.pr₁ ctx.pr₁_surj ctx.φ₁
    let fM : ModM := ctx.realize φM
    ∃ N : Submodule R (Submodule.span R ({fM} : Set ModM)),
      IsSimpleModule R (Submodule.span R ({fM} : Set ModM) ⧸ N) ∧
      let v₀ : Submodule.span R ({fM} : Set ModM) ⧸ N :=
        Submodule.Quotient.mk (p := N) ⟨fM, Submodule.mem_span_singleton_self fM⟩
      v₀ ≠ 0 ∧
      (∀ r ∈ ctx.KFix, r • v₀ = v₀) ∧
      (∀ v ∈ U, ∀ a : HAlg v, ctx.heckeElem v a • v₀ = ctx.targetEigen v a • v₀) := by
  intro φM fM
  have hφM_ne : ∃ m : M, φM m ≠ 0 :=
    descendAlongSurj_ne_zero ctx.pr₁ ctx.pr₁_surj ctx.φ₁ ctx.φ₁_ker_inv ctx.φ₁_ne_zero
  have hfM_ne : fM ≠ 0 := ctx.realize_ne_zero φM hφM_ne
  have hφM_K : ∀ u ∈ ctx.KM, ∀ m : M, φM (m * u) = φM m :=
    descendAlongSurj_right_inv ctx.pr₁ ctx.pr₁_surj ctx.φ₁ ctx.φ₁_ker_inv
      ctx.Ktilde ctx.KM ctx.pr₁_K_surj ctx.φ₁_K_inv
  have hfM_K : ∀ r ∈ ctx.KFix, r • fM = fM := ctx.realize_inv φM hφM_K
  have hfM_eig : ∀ v ∈ U, ∀ a : HAlg v, ctx.heckeElem v a • fM = ctx.targetEigen v a • fM := by
    intro v hv a
    have hfun : ctx.heckeM v a φM = ctx.targetEigen v a • φM := by
      funext m
      exact descendAlongSurj_hecke_eigen ctx.pr₁ ctx.pr₁_surj ctx.φ₁ ctx.φ₁_ker_inv
        (ctx.heckeMtilde v a) (ctx.heckeM v a) (ctx.hecke_compat v hv a)
        (ctx.targetEigen v a) (ctx.φ₁_hecke v hv a) m
    change ctx.heckeElem v a • ctx.realize φM = ctx.targetEigen v a • ctx.realize φM
    rw [ctx.realize_hecke v hv a φM, hfun, map_smul]
  obtain ⟨N, hsimple, hne⟩ := exists_simple_quotient_of_ne_zero (R := R) fM hfM_ne
  refine ⟨N, hsimple, hne, ?_, ?_⟩
  · intro r hr
    have hsub : r • (⟨fM, Submodule.mem_span_singleton_self fM⟩ : Submodule.span R ({fM} : Set ModM)) =
        ⟨fM, Submodule.mem_span_singleton_self fM⟩ :=
      Subtype.ext (hfM_K r hr)
    rw [← Submodule.Quotient.mk_smul (p := N) r, hsub]
  · intro v hv a
    have hsub :
        ctx.heckeElem v a •
            (⟨fM, Submodule.mem_span_singleton_self fM⟩ : Submodule.span R ({fM} : Set ModM)) =
          ctx.targetEigen v a •
            (⟨fM, Submodule.mem_span_singleton_self fM⟩ : Submodule.span R ({fM} : Set ModM)) :=
      Subtype.ext (hfM_eig v hv a)
    exact quotient_mk_smul_eq_smul_of_algebra (R := R) (k := k) N hsub

end Prop3_3Assembly

section NontrivialInstance

/-- Concrete product model `E = Multiplicative ℤ × Multiplicative ℤ` for Step 1 (`CosetExtensionData`)
with `ab = fst`, `degA = id`, `EF = ⊥`, `K = ⊥`, and `Xi = range (inl)` (`ℤ × {1}`). -/
def prodXi : Subgroup (Multiplicative ℤ × Multiplicative ℤ) where
  carrier := {g | g.2 = 1}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change a.2 * b.2 = 1
    rw [ha, hb, mul_one]
  inv_mem' := by
    intro a ha
    change a.2⁻¹ = 1
    rw [ha, inv_one]

theorem prodCosetExtensionData :
    CosetExtensionData (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      (MonoidHom.id (Multiplicative ℤ)) ⊥ ⊥ prodXi where
  degA_EF _ hy := by
    rw [Subgroup.mem_bot.mp hy]
    simp
  degA_K _ hk := by
    rw [Subgroup.mem_bot.mp hk]
    simp
  degA_Xi_inj ξ₁ hξ₁ ξ₂ hξ₂ h := by
    exact Prod.ext h (hξ₁.trans hξ₂.symm)
  disjoint_ab _ hy _ _ _ := by
    rw [Subgroup.mem_bot.mp hy]
    simp

/-- Concrete Step 5 descent check along `snd : Multiplicative ℤ × Multiplicative ℤ ↠ Multiplicative ℤ`. -/
theorem prodDescent_check (f : Multiplicative ℤ → ℚ) :
    descendAlongSurj (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ))
      (fun m => ⟨(1, m), rfl⟩) (fun p => f p.2) = f := by
  apply descendAlongSurj_unique (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ))
    (fun m => ⟨(1, m), rfl⟩) (fun p => f p.2)
  · intro g
    exact descendAlongSurj_comp (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ))
      (fun m => ⟨(1, m), rfl⟩) (fun p => f p.2)
      (fun z hz g => by
        change f (z.2 * g.2) = f g.2
        have hz2 : z.2 = 1 := hz
        rw [hz2, one_mul]) g
  · intro g
    rfl

end NontrivialInstance

end Liuxiv.SimplyConnectedCuspidalDescent
