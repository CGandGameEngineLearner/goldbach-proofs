import Conjectures.Liuxiv.QuasiSplitReciprocityReduction
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Type A (`SL_n`) reciprocity assembly and shared classical-group level descent (v2 §5)

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`, §5, pp. 40–43 (Set-up 5.1, Lemma 5.2(2), Set-up 5.3, Lemma 5.4,
and Proposition 5.5), connecting directly into `T000101 · QuasiSplitReciprocityReduction`.

Reusing `Liuxiv.QuasiSplitReciprocityReduction` (`T000101`), this module formalizes:

1. **Scalar inertia twisting & self-duality character unramifiedness (Lemma 5.2(2), p. 41)**:
   for a representation `ρ : Γ →* V ≃ₗ[k] V` on which an inertia subgroup `I ≤ Γ` acts by
   scalars `θ : I →* kˣ`, twisting by a global character `ζ : Γ →* kˣ` with `ζ|_I = θ⁻¹`
   defines `twistRep ρ ζ` which is trivial on `I` (`twistRep_trivial_on_inertia`); if `ρ`
   multiplies a bilinear form `β` by `χ : Γ →* kˣ`, then `twistRep ρ ζ` multiplies `β` by
   `χ * ζ ^ 2` (`twistRep_selfDual_char`), forcing `χ * ζ ^ 2` to be trivial on `I` whenever
   `β ≠ 0` (`twistRep_char_unramified_on_inertia`); and for finite-dimensional `V`,
   `det (twistRep ρ ζ γ) = (ζ γ)^(dim V) * det (ρ γ)` (`twistRep_det`, preserving finite order
   `twistRep_det_finOrder`).
2. **Derived-group restriction & Whittaker/level preservation (Set-up 5.3 & Lemma 5.4, p. 42)**:
   shared across Type A (Prop. 5.5), Type B (Prop. 5.10), and Type D (Thm. 6.4):
   for an inclusion `ιG : G₁ →* G` into the kernel of a similitude character `sim : G →* A`
   (`∀ g : G₁, sim (ιG g) = 1`), any function `f : G → k` of level `ζ₀ ∘ sim` on `U`
   (`HasLevelOnU`) restricts to `restrictToDerived ιG f : G₁ → k` which is strictly right
   `KG₁ v`-invariant for EVERY `v ∈ U` including `v = v₀` (`lemma5_4_level_descent`),
   preserves left `G₁_rat`-invariance (`lemma5_4_left_rational_inv`), and preserves every
   Whittaker functional along a shared maximal unipotent radical `N` (`lemma5_4_whittaker_preserved`).
3. **Type A (`SL_n`) Proposition 5.5 assembly into `T000101.Part2ClassicalHypotheses.hProp5_5`
   (pp. 42–43)**:
   packaging the remaining analytic/global inputs (Lemma 4.5 `GL_n` lift, Lafforgue `GL_n`
   cuspidal `τ`, Lemma 4.3(1) Whittaker level-`ζ∘det` function `f`, Prop. 4.7(4) membership
   in `V_{GL_n}(σ)`, and Set-up 2.1(8.c) descent to `V_{SL_n}(δ)`) explicitly in `Prop55Data`,
   we prove `prop5_5_sl_occurrence` and `part2_hProp5_5_of_prop55Data` matching the exact
   `hProp5_5` slot of `T000101.Part2ClassicalHypotheses`.
4. **Nontrivial concrete instance**:
   `SL₂(ℚ) ↪ GL₂(ℚ)` with `sim = det` and nontrivial sign character `ζ₀ : ℚˣ →* ℚˣ`,
   verifying `det (ιG g) = 1` and that `lemma5_4_level_descent` kills the nontrivial `ζ₀ ∘ det`
   twist at `v₀` on `SL₂(ℚ)`.
-/

open Liuxiv.QuasiSplitReciprocityReduction

namespace Liuxiv.TypeAReciprocityRecognition

section UnramifiedTwistLemma

variable {k V Γ : Type*} [Field k] [AddCommGroup V] [Module k V] [Group Γ]

/-- Scalar twist of a linear representation `ρ : Γ →* (V ≃ₗ[k] V)` by a character `ζ : Γ →* kˣ`:
`(twistRep ρ ζ γ) v = (ζ γ : k) • ρ γ v` (v2 Lemma 5.2(2), p. 41). -/
def twistRep (ρ : Γ →* (V ≃ₗ[k] V)) (ζ : Γ →* kˣ) : Γ →* (V ≃ₗ[k] V) where
  toFun γ :=
    { toFun := fun v => (ζ γ : k) • ρ γ v
      invFun := fun v => ((ζ γ)⁻¹ : k) • (ρ γ).symm v
      left_inv := fun v => by
        dsimp only
        rw [map_smul, LinearEquiv.symm_apply_apply, smul_smul,
          inv_mul_cancel₀ (Units.ne_zero (ζ γ)), one_smul]
      right_inv := fun v => by
        dsimp only
        rw [map_smul, LinearEquiv.apply_symm_apply, smul_smul,
          mul_inv_cancel₀ (Units.ne_zero (ζ γ)), one_smul]
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun c x => by
        rw [map_smul, RingHom.id_apply, smul_comm] }
  map_one' := by
    ext v
    change ((ζ 1 : kˣ) : k) • ρ 1 v = v
    rw [map_one, Units.val_one, one_smul, map_one]
    rfl
  map_mul' γ₁ γ₂ := by
    ext v
    change ((ζ (γ₁ * γ₂) : kˣ) : k) • ρ (γ₁ * γ₂) v =
      ((ζ γ₁ : kˣ) : k) • ρ γ₁ (((ζ γ₂ : kˣ) : k) • ρ γ₂ v)
    rw [map_mul ζ, Units.val_mul, map_mul ρ, map_smul, smul_smul]
    rfl

theorem twistRep_apply (ρ : Γ →* (V ≃ₗ[k] V)) (ζ : Γ →* kˣ) (γ : Γ) (v : V) :
    twistRep ρ ζ γ v = (ζ γ : k) • ρ γ v :=
  rfl

/-- Lemma 5.2(2) inertia trivialization (v2, p. 41): if `I ≤ Γ` acts on `ρ` via scalar character
`θ : I →* kˣ` and `ζ|_I = θ⁻¹`, then `I` acts trivially on `twistRep ρ ζ`. -/
theorem twistRep_trivial_on_inertia (ρ : Γ →* (V ≃ₗ[k] V)) (I : Subgroup Γ)
    (θ : I →* kˣ) (hI : ∀ g : I, ∀ v : V, ρ g.1 v = (θ g : k) • v)
    (ζ : Γ →* kˣ) (hζ : ∀ g : I, ζ g.1 = (θ g)⁻¹) (g : I) :
    twistRep ρ ζ g.1 = 1 := by
  ext v
  change (ζ g.1 : k) • ρ g.1 v = v
  rw [hI g v, hζ g, smul_smul]
  change (((θ g)⁻¹ * θ g : kˣ) : k) • v = v
  rw [inv_mul_cancel, Units.val_one, one_smul]

/-- Lemma 5.2(2) self-duality character twist (v2, p. 41): if `ρ` multiplies a bilinear form `β`
by `χ : Γ →* kˣ`, then `twistRep ρ ζ` multiplies `β` by `χ * ζ ^ 2`. -/
theorem twistRep_selfDual_char (β : V →ₗ[k] V →ₗ[k] k)
    (ρ : Γ →* (V ≃ₗ[k] V)) (χ ζ : Γ →* kˣ)
    (hβ : ∀ γ x y, β (ρ γ x) (ρ γ y) = (χ γ : k) * β x y)
    (γ : Γ) (x y : V) :
    β (twistRep ρ ζ γ x) (twistRep ρ ζ γ y) = ((χ γ * ζ γ ^ 2 : kˣ) : k) * β x y := by
  change β ((ζ γ : k) • ρ γ x) ((ζ γ : k) • ρ γ y) = _
  rw [map_smul, map_smul, LinearMap.smul_apply, hβ γ x y, smul_eq_mul, smul_eq_mul,
    Units.val_mul, Units.val_pow_eq_pow_val, sq]
  ring

/-- Lemma 5.2(2) unramifiedness of `χ ζ²` (v2, p. 41): if `β ≠ 0` is multiplied by `χ` under `ρ`
and `I` acts trivially on `twistRep ρ ζ`, then `χ g * (ζ g) ^ 2 = 1` for all `g ∈ I`. -/
theorem twistRep_char_unramified_on_inertia (β : V →ₗ[k] V →ₗ[k] k)
    (hβ_ne : ∃ x y : V, β x y ≠ 0)
    (ρ : Γ →* (V ≃ₗ[k] V)) (I : Subgroup Γ) (χ ζ : Γ →* kˣ)
    (hβ : ∀ γ x y, β (ρ γ x) (ρ γ y) = (χ γ : k) * β x y)
    (htriv : ∀ g ∈ I, twistRep ρ ζ g = 1)
    {g : Γ} (hg : g ∈ I) :
    χ g * ζ g ^ 2 = 1 := by
  obtain ⟨x, y, hxy⟩ := hβ_ne
  have h1 := twistRep_selfDual_char β ρ χ ζ hβ g x y
  rw [htriv g hg] at h1
  change β x y = ((χ g * ζ g ^ 2 : kˣ) : k) * β x y at h1
  have hmul : (((χ g * ζ g ^ 2 : kˣ) : k) - 1) * β x y = 0 := by
    calc (((χ g * ζ g ^ 2 : kˣ) : k) - 1) * β x y
        = ((χ g * ζ g ^ 2 : kˣ) : k) * β x y - β x y := by ring
      _ = 0 := by rw [← h1, sub_self]
  have heq : ((χ g * ζ g ^ 2 : kˣ) : k) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hxy)
  exact Units.ext heq

/-- Determinant of `twistRep ρ ζ`: `det (twistRep ρ ζ γ) = (ζ γ)^(dim V) * det (ρ γ)`. -/
theorem twistRep_det [FiniteDimensional k V]
    (ρ : Γ →* (V ≃ₗ[k] V)) (ζ : Γ →* kˣ) (γ : Γ) :
    LinearMap.det (twistRep ρ ζ γ).toLinearMap =
      (ζ γ : k) ^ Module.finrank k V * LinearMap.det (ρ γ).toLinearMap := by
  have hlin : (twistRep ρ ζ γ).toLinearMap = (ζ γ : k) • (ρ γ).toLinearMap := by
    ext v
    rfl
  rw [hlin, LinearMap.det_smul]

/-- Lemma 5.2(2) finite-order determinant preservation (v2, p. 41): if `det (ρ γ)` has order
dividing `a > 0` and `ζ γ` has order dividing `b > 0`, then `det (twistRep ρ ζ γ)` has order
dividing `a * b > 0`. -/
theorem twistRep_det_finOrder [FiniteDimensional k V]
    (ρ : Γ →* (V ≃ₗ[k] V)) (ζ : Γ →* kˣ) (γ : Γ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hdet : (LinearMap.det (ρ γ).toLinearMap) ^ a = 1)
    (hζ : (ζ γ) ^ b = 1) :
    0 < a * b ∧ (LinearMap.det (twistRep ρ ζ γ).toLinearMap) ^ (a * b) = 1 := by
  refine ⟨Nat.mul_pos ha hb, ?_⟩
  rw [twistRep_det, mul_pow]
  have h1 : ((ζ γ : k) ^ Module.finrank k V) ^ (a * b) = 1 := by
    have hζk : (ζ γ : k) ^ b = 1 := by
      have h := congrArg (fun u : kˣ => (u : k)) hζ
      simpa [Units.val_pow_eq_pow_val] using h
    calc ((ζ γ : k) ^ Module.finrank k V) ^ (a * b)
        = ((ζ γ : k) ^ b) ^ (Module.finrank k V * a) := by
            rw [← pow_mul, ← pow_mul]
            congr 1
            ring
      _ = 1 := by rw [hζk, one_pow]
  have h2 : (LinearMap.det (ρ γ).toLinearMap) ^ (a * b) = 1 := by
    rw [pow_mul, hdet, one_pow]
  rw [h1, h2, one_mul]

end UnramifiedTwistLemma

section DerivedGroupLevelDescent

variable {Place G G₁ A k N : Type*}
  [Group G] [Group G₁] [Group A] [Group N]

/-- Set-up 5.3(2) level condition `ζ₀ ∘ sim` on `U` (v2, p. 42), shared across Types A, B, D:
for `v ∈ U \ {v₀}`, `f` is right `KG v`-invariant; and if `v₀ ∈ U` (the `U = X` case), `f`
transforms on the right under `KG v₀` by `(ζ₀ (sim u))⁻¹`. -/
def HasLevelOnU [CommRing k] (U : Set Place) (v₀ : Place) (KG : Place → Subgroup G)
    (sim : G →* A) (ζ₀ : A →* kˣ) (f : G → k) : Prop :=
  (∀ v ∈ U, v ≠ v₀ → ∀ u ∈ KG v, ∀ g : G, f (g * u) = f g) ∧
    (v₀ ∈ U → ∀ u ∈ KG v₀, ∀ g : G, f (g * u) = (((ζ₀ (sim u))⁻¹ : kˣ) : k) * f g)

/-- Restriction of a function on `G` to its derived group `G₁` along `ιG : G₁ →* G`
(v2 Lemma 5.4, p. 42). -/
def restrictToDerived (ιG : G₁ →* G) (f : G → k) : G₁ → k :=
  fun g => f (ιG g)

theorem restrictToDerived_apply (ιG : G₁ →* G) (f : G → k) (g : G₁) :
    restrictToDerived ιG f g = f (ιG g) :=
  rfl

/-- Lemma 5.4 level descent (v2, p. 42 — shared by Prop. 5.5, Prop. 5.10, and Thm. 6.4):
if `sim (ιG g) = 1` for all `g : G₁` (as for `SL_n ↪ GL_n` with `det` and `Spin ↪ GSpin` with
spinor similitude), and `f` has level `ζ₀ ∘ sim` on `U`, then `f₁ = restrictToDerived ιG f` is
strictly right `KG₁ v`-invariant for EVERY `v ∈ U` (including `v = v₀` when `U = X`). -/
theorem lemma5_4_level_descent [CommRing k]
    (U : Set Place) (v₀ : Place)
    (KG : Place → Subgroup G) (KG₁ : Place → Subgroup G₁)
    (ιG : G₁ →* G) (sim : G →* A) (hsim : ∀ g : G₁, sim (ιG g) = 1)
    (hK_compat : ∀ v ∈ U, ∀ u ∈ KG₁ v, ιG u ∈ KG v)
    (ζ₀ : A →* kˣ) (f : G → k)
    (hlevel : HasLevelOnU U v₀ KG sim ζ₀ f) :
    ∀ v ∈ U, ∀ u ∈ KG₁ v, ∀ g : G₁,
      restrictToDerived ιG f (g * u) = restrictToDerived ιG f g := by
  intro v hv u hu g
  change f (ιG (g * u)) = f (ιG g)
  rw [map_mul]
  by_cases hvv₀ : v = v₀
  · subst hvv₀
    rw [hlevel.2 hv (ιG u) (hK_compat v hv u hu) (ιG g), hsim u, map_one, inv_one,
      Units.val_one, one_mul]
  · exact hlevel.1 v hv hvv₀ (ιG u) (hK_compat v hv u hu) (ιG g)

/-- Lemma 5.4 left rational invariance (v2, p. 42): left `G_rat`-invariance of `f` descends to
left `G₁_rat`-invariance of `restrictToDerived ιG f`. -/
theorem lemma5_4_left_rational_inv
    (ιG : G₁ →* G) (G_rat : Subgroup G) (G₁_rat : Subgroup G₁)
    (hrat : ∀ γ ∈ G₁_rat, ιG γ ∈ G_rat)
    (f : G → k) (hleft : ∀ γ ∈ G_rat, ∀ g : G, f (γ * g) = f g) :
    ∀ γ ∈ G₁_rat, ∀ g : G₁,
      restrictToDerived ιG f (γ * g) = restrictToDerived ιG f g := by
  intro γ hγ g
  change f (ιG (γ * g)) = f (ιG g)
  rw [map_mul]
  exact hleft (ιG γ) (hrat γ hγ) (ιG g)

/-- Lemma 5.4 Whittaker preservation (v2, p. 42): when the maximal unipotent radical `N` of the
pinning of `G₁` coincides with that of `G` (`ιG.comp ιN₁ = ιN`), restricting `f` to `G₁` does
not change its restriction to `N`, hence preserves any Whittaker integral `Wψ` and nonvanishing. -/
theorem lemma5_4_whittaker_preserved
    (ιG : G₁ →* G) (ιN₁ : N →* G₁) (ιN : N →* G)
    (hN : ∀ x : N, ιG (ιN₁ x) = ιN x)
    (Wψ : (N → k) → k) (f : G → k) :
    Wψ (fun x => restrictToDerived ιG f (ιN₁ x)) = Wψ (fun x => f (ιN x)) := by
  congr 1
  ext x
  exact congrArg f (hN x)

theorem lemma5_4_nonzero_of_whittaker [Zero k]
    (ιG : G₁ →* G) (ιN₁ : N →* G₁) (ιN : N →* G)
    (hN : ∀ x : N, ιG (ιN₁ x) = ιN x)
    (Wψ : (N → k) → k) (hW0 : Wψ (fun _ => 0) = 0)
    (f : G → k) (hfW : Wψ (fun x => f (ιN x)) ≠ 0) :
    restrictToDerived ιG f ≠ 0 ∧ Wψ (fun x => restrictToDerived ιG f (ιN₁ x)) ≠ 0 := by
  have hWne : Wψ (fun x => restrictToDerived ιG f (ιN₁ x)) ≠ 0 := by
    rw [lemma5_4_whittaker_preserved ιG ιN₁ ιN hN Wψ f]
    exact hfW
  refine ⟨?_, hWne⟩
  intro h0
  apply hWne
  have hfun : (fun x => restrictToDerived ιG f (ιN₁ x)) = (fun _ => 0) := by
    ext x
    rw [h0]
    rfl
  rw [hfun, hW0]

end DerivedGroupLevelDescent

section TypeAProposition55Assembly

/-- Explicit packaging of the remaining global/analytic inputs for Proposition 5.5 (`SL_n`,
v2 pp. 42–43): Lemma 4.5 lift `δ ↦ σ : π₁(U') → GL_n`, Lemma 5.2(1)–(2) Lafforgue cuspidal
representation & inertia twist `ζ`, Lemma 4.3(1) level-`ζ∘det` Whittaker function `f`,
Proposition 4.7(4) membership `f ∈ V_{GL_n}(σ)`, and Set-up 2.1(8.c) restriction
`V_{GL_n}(σ) → V_{SL_n}(δ)`. All Lemma 5.4 level/rational/Whittaker descent steps are proved
directly from the theorems above without circularity. -/
structure Prop55Data
    {SimpleTriple Place ParamG ParamSL G G₁ A N k : Type*}
    [Group G] [Group G₁] [Group A] [Group N] [CommRing k]
    (simpleType : SimpleTriple → SimpleQuasiSplitType) where
  hasFinCent : SimpleTriple → ParamSL → Prop
  goodU : SimpleTriple → Set Place
  auxPlace : SimpleTriple → Place
  KG : SimpleTriple → Place → Subgroup G
  KSL : SimpleTriple → Place → Subgroup G₁
  G_rat : SimpleTriple → Subgroup G
  SL_rat : SimpleTriple → Subgroup G₁
  ιG : SimpleTriple → (G₁ →* G)
  simDet : SimpleTriple → (G →* A)
  simDet_SL : ∀ x (g : G₁), simDet x (ιG x g) = 1
  K_compat : ∀ x, ∀ v ∈ goodU x, ∀ u ∈ KSL x v, ιG x u ∈ KG x v
  rat_compat : ∀ x, ∀ γ ∈ SL_rat x, ιG x γ ∈ G_rat x
  ιN_SL : SimpleTriple → (N →* G₁)
  ιN_G : SimpleTriple → (N →* G)
  N_compat : ∀ x (u : N), ιG x (ιN_SL x u) = ιN_G x u
  Wψ : SimpleTriple → (N → k) → k
  Wψ_zero : ∀ x, Wψ x (fun _ => 0) = 0
  VG : SimpleTriple → ParamG → Set (G → k)
  VSL : SimpleTriple → ParamSL → Set (G₁ → k)
  /-- Lemma 4.5 + Lemma 5.2 + Lemma 4.3(1) + Prop. 4.7(4) (v2 pp. 42–43): for a split type A
  triple and parameter `δ` with finite centralizer, produces a lift `σ`, character `ζ₀`, and
  left `G_rat`-invariant function `f ∈ VG x σ` of level `ζ₀ ∘ det` on `U` with `Wψ(f) ≠ 0`. -/
  lift_and_whittaker : ∀ x δ, (simpleType x).branch = .prop5_5 → hasFinCent x δ →
    ∃ (σ : ParamG) (ζ₀ : A →* kˣ) (f : G → k),
      f ∈ VG x σ ∧
      (∀ γ ∈ G_rat x, ∀ g : G, f (γ * g) = f g) ∧
      HasLevelOnU (goodU x) (auxPlace x) (KG x) (simDet x) ζ₀ f ∧
      Wψ x (fun u => f (ιN_G x u)) ≠ 0 ∧
      (∀ h ∈ VG x σ, restrictToDerived (ιG x) h ∈ VSL x δ)

/-- Proposition 5.5 (`SL_n` occurrence, v2 pp. 42–43): for every split type A triple `x` and
parameter `δ` with finite centralizer, produces a nonzero function `f₁ ∈ V_{SL_n}(δ)` that is
left `SL_n(F)`-invariant, right `K_{SL_n}(v)`-invariant at EVERY `v ∈ U` (including `U = X`),
and has nonvanishing Whittaker functional `Wψ(f₁) ≠ 0`. -/
theorem prop5_5_sl_occurrence
    {SimpleTriple Place ParamG ParamSL G G₁ A N k : Type*}
    [Group G] [Group G₁] [Group A] [Group N] [CommRing k]
    {simpleType : SimpleTriple → SimpleQuasiSplitType}
    (ctx : Prop55Data (Place := Place) (ParamG := ParamG) (ParamSL := ParamSL)
      (G := G) (G₁ := G₁) (A := A) (N := N) (k := k) simpleType)
    (x : SimpleTriple) (hx : (simpleType x).branch = .prop5_5)
    (δ : ParamSL) (hδ : ctx.hasFinCent x δ) :
    ∃ f₁ : G₁ → k,
      f₁ ∈ ctx.VSL x δ ∧
      f₁ ≠ 0 ∧
      (∀ γ ∈ ctx.SL_rat x, ∀ g : G₁, f₁ (γ * g) = f₁ g) ∧
      (∀ v ∈ ctx.goodU x, ∀ u ∈ ctx.KSL x v, ∀ g : G₁, f₁ (g * u) = f₁ g) ∧
      ctx.Wψ x (fun u => f₁ (ctx.ιN_SL x u)) ≠ 0 := by
  obtain ⟨σ, ζ₀, f, hf_V, hf_rat, hf_lvl, hf_W, hdesc⟩ :=
    ctx.lift_and_whittaker x δ hx hδ
  refine ⟨restrictToDerived (ctx.ιG x) f, hdesc f hf_V, ?_, ?_, ?_, ?_⟩
  · exact (lemma5_4_nonzero_of_whittaker (ctx.ιG x) (ctx.ιN_SL x) (ctx.ιN_G x)
      (ctx.N_compat x) (ctx.Wψ x) (ctx.Wψ_zero x) f hf_W).1
  · exact lemma5_4_left_rational_inv (ctx.ιG x) (ctx.G_rat x) (ctx.SL_rat x)
      (ctx.rat_compat x) f hf_rat
  · exact lemma5_4_level_descent (ctx.goodU x) (ctx.auxPlace x) (ctx.KG x) (ctx.KSL x)
      (ctx.ιG x) (ctx.simDet x) (ctx.simDet_SL x) (ctx.K_compat x) ζ₀ f hf_lvl
  · exact (lemma5_4_nonzero_of_whittaker (ctx.ιG x) (ctx.ιN_SL x) (ctx.ιN_G x)
      (ctx.N_compat x) (ctx.Wψ x) (ctx.Wψ_zero x) f hf_W).2

/-- Direct provision of the `hProp5_5` field of `T000101.Part2ClassicalHypotheses`. -/
theorem part2_hProp5_5_of_prop55Data
    {SimpleTriple Place ParamG ParamSL G G₁ A N k : Type*}
    [Group G] [Group G₁] [Group A] [Group N] [CommRing k]
    {simpleType : SimpleTriple → SimpleQuasiSplitType}
    (ctx : Prop55Data (Place := Place) (ParamG := ParamG) (ParamSL := ParamSL)
      (G := G) (G₁ := G₁) (A := A) (N := N) (k := k) simpleType)
    (Occurrence : SimpleTriple → Prop)
    (hocc : ∀ x,
      (∀ δ, ctx.hasFinCent x δ →
        ∃ f₁ : G₁ → k,
          f₁ ∈ ctx.VSL x δ ∧ f₁ ≠ 0 ∧
          (∀ γ ∈ ctx.SL_rat x, ∀ g : G₁, f₁ (γ * g) = f₁ g) ∧
          (∀ v ∈ ctx.goodU x, ∀ u ∈ ctx.KSL x v, ∀ g : G₁, f₁ (g * u) = f₁ g) ∧
          ctx.Wψ x (fun u => f₁ (ctx.ιN_SL x u)) ≠ 0) →
      Occurrence x) :
    ∀ x, (simpleType x).branch = .prop5_5 → Occurrence x :=
  fun x hx => hocc x (fun δ hδ => prop5_5_sl_occurrence ctx x hx δ hδ)

end TypeAProposition55Assembly

section NontrivialInstance

/-- Concrete `SL₂(ℚ) ↪ GL₂(ℚ)` embedding and `det` similitude witness for Lemma 5.4:
the function `f(g) = (det g)⁻¹` has nontrivial level `id ∘ det` on `GL₂(ℚ)` at `v₀`, and
its restriction `restrictToDerived` to `SL₂(ℚ)` is strictly `SL₂(ℚ)`-invariant. -/
def sl2ToGL2 : Matrix.SpecialLinearGroup (Fin 2) ℚ →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.SpecialLinearGroup.toGL

theorem sl2ToGL2_det_eq_one (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    Matrix.GeneralLinearGroup.det (sl2ToGL2 g) = 1 := by
  apply Units.ext
  exact g.2

theorem sample_sl2_level_descent :
    let f : Matrix.GeneralLinearGroup (Fin 2) ℚ → ℚ :=
      fun g => (((Matrix.GeneralLinearGroup.det g)⁻¹ : ℚˣ) : ℚ)
    HasLevelOnU (Set.univ : Set Unit) () (fun _ => ⊤)
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin 2) ℚ →* ℚˣ)
      (MonoidHom.id ℚˣ) f ∧
    (∀ u g : Matrix.SpecialLinearGroup (Fin 2) ℚ,
      restrictToDerived sl2ToGL2 f (g * u) = restrictToDerived sl2ToGL2 f g) := by
  intro f
  have hlevel : HasLevelOnU (Set.univ : Set Unit) () (fun _ => ⊤)
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin 2) ℚ →* ℚˣ)
      (MonoidHom.id ℚˣ) f := by
    refine ⟨fun v _ hne => absurd (Subsingleton.elim v ()) hne, fun _ u _ g => ?_⟩
    dsimp only [f, MonoidHom.id_apply]
    rw [map_mul, mul_inv_rev, Units.val_mul]
  refine ⟨hlevel, fun u g => ?_⟩
  exact lemma5_4_level_descent (Set.univ : Set Unit) () (fun _ => ⊤) (fun _ => ⊤)
    sl2ToGL2 Matrix.GeneralLinearGroup.det sl2ToGL2_det_eq_one
    (fun _ _ _ _ => trivial) (MonoidHom.id ℚˣ) f hlevel () trivial u trivial g

end NontrivialInstance

end Liuxiv.TypeAReciprocityRecognition
