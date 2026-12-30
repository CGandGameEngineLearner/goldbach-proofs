import Conjectures.Liuxiv.E6OppositionRootLattice
import Conjectures.Liuxiv.SplitExceptionalCartanData
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# Connected-center reductive group `J`, torus splitting `T_J = S × G_m^m`, and `2κ = 2ϱ^∨ + ζ` (Part 3, §11 Lemma 11.1)

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`, Part 3, §11, Lemma 11.1(1)–(4) (pp. 125–127).

Reusing already-merged `Liuxiv.E6OppositionRootLattice` (`T000082`) and
`Liuxiv.SplitExceptionalCartanData` (`T000089`), this module formalizes the complete general
lattice, root-datum, `Δ`-equivariant torus splitting, and cocharacter shift theory of Lemma 11.1,
which underpins the connected-center group scheme `J` and the cocharacter `κ` used throughout
Part 3 (§11–12, including Set-up 12.1, Proposition 12.2, Definition-Proposition 12.3, and
Theorem 12.9) and Part 5:

1. **General character lattice `X^*(T_J)` and `Δ`-invariant basis (Lemma 11.1(2), p. 126)**:
   - `charLatticeJ C m := {(μ, e) | μ - ∑_{i ∈ m} e_i ϖ_i ∈ Q}` inside
     `X^*(T_G) × ℤ^m`, with simple root characters `alphaChar` and twisted characters
     `chiChar` (`χ_i = (ϖ_i - n_i α_i, ϵ_i)`).
   - `charLatticeJ_basisEquiv`: exact `ℤ`-linear equivalence proving `{α_i} ∪ {χ_i}` is a
     `ℤ`-basis of `X^*(T_J)` whenever `C.vecMul` is injective.
   - `deltaActChar` & `deltaActChar_basis`: any diagram permutation `δ` preserving `C`, `m`,
     and `nVec` preserves `X^*(T_J)` and permutes `{α_i}` and `{χ_i}`.
2. **Cocharacter lattice `X_*(T_J)`, splitting `T_J = S × G_m^m`, unique `κ`, and
   `2κ = 2ϱ^∨ + ζ` (Lemma 11.1(1)–(4), pp. 125–127)**:
   - `cocharLatticeJ`, `cocharGToJ`, `centerCocharToJ`, `cocharS`.
   - `cochar_splitting_isCompl` (`IsCompl (cocharS C m nVec) (range (centerCocharToJ C m))`)
     and `cocharS_equiv_ad` (`cocharS ≃ₗ[ℤ] (Fin r → ℤ)`, i.e. `S ≃ T_{G^{ad}}`).
   - `kappaCochar` & `kappaCochar_unique_and_delta_fixed`: unique `Δ`-fixed `κ ∈ X_*(S)`
     with `⟨α_i, κ⟩ = 1`.
   - `two_kappa_eq_twoRhoV_add_zeta`: exact identity `2 • κ = 2ϱ^∨ + ζ` with
     `ζ_i = 2 ⌈⟨ϖ_i, ϱ^∨⟩⌉ - 2⟨ϖ_i, ϱ^∨⟩ ∈ {0, 1}` (`= 0 ↔ Even (twoRhoV i)`).
   - `cocharGToJ_injective_and_torsionFree`: whenever `{ϖ_i | i ∈ m}` generates
     `X^*(Z(G)) = X^*(T_G)/Q` (equivalently `projG : X^*(T_J) → X^*(T_G)` is surjective),
     `X_*(T_G) → X_*(T_J)` is injective, `X_*(T_J)/X_*(T_G)` is torsion-free, every simple
     coroot is primitive in `X_*(T_J)`, and `κ ∈ X_*(T_G) ↔ ϱ^∨ ∈ X_*(T_G)`.
3. **Exact verification of types `D₄`, `E₆`, and `E₇` (Lemma 11.1(3), p. 127)**:
   - `lemma11_1_typeD4` (`n_i = 3`, `ζ = 0`, `κ = ϱ^∨ ∈ X_*(T_G)`),
   - `lemma11_1_typeE6` reusing `T000082.cartanE6` & `T000082.oppIndex` (`n_i = 8`, `ζ = 0`,
     `κ = ϱ^∨ ∈ X_*(T_G)`),
   - `lemma11_1_typeE7` reusing `T000089.cartanE7`, `T000089.adjE7`, &
     `T000089.not_integrality_rhoDualE7` (`twoRhoV 6 = 27`, `n_6 = 14`, `ζ_6 = 1`,
     `2κ = 2ϱ^∨ + ζ` with `κ ∉ X_*(T_G)`).
-/

open Matrix Liuxiv.E6OppositionRootLattice Liuxiv.SplitExceptionalCartanData

namespace Liuxiv.ConnectedCenterRootDatum

section CeilingHalf

/-- Integer ceiling of `x / 2`: `ceilHalf x = ⌈x / 2⌉` (for `n_i = ⌈⟨ϖ_i, ϱ^∨⟩⌉`,
where `x = 2⟨ϖ_i, ϱ^∨⟩ ∈ ℤ`, v2 Lemma 11.1(2)–(3), p. 126). -/
def ceilHalf (x : ℤ) : ℤ := (x + 1) / 2

theorem two_mul_ceilHalf_sub (x : ℤ) :
    (2 * ceilHalf x - x = 0 ∨ 2 * ceilHalf x - x = 1) ∧
      (2 * ceilHalf x - x = 0 ↔ Even x) := by
  dsimp [ceilHalf]
  constructor
  · omega
  · constructor
    · intro h
      refine ⟨(x + 1) / 2, ?_⟩
      omega
    · rintro ⟨k, hk⟩
      omega

end CeilingHalf

section GeneralLatticeAndSplitting

variable {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (m : Finset (Fin r))

/-- Character lattice `X^*(T_J) ⊆ X^*(T_G) × ℤ^m` (v2 Lemma 11.1(2), p. 126):
`(μ, e) ∈ X^*(T_J)` iff `μ - ∑_{j ∈ m} e_j ϖ_j ∈ Q`, where `Q = range (C.vecMul)`. -/
def charLatticeJ : Submodule ℤ ((Fin r → ℤ) × ({i : Fin r // i ∈ m} → ℤ)) where
  carrier := {p | ∃ c : Fin r → ℤ,
    p.1 - (∑ j : {i : Fin r // i ∈ m}, p.2 j • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)) = C.vecMul c}
  zero_mem' := ⟨0, by simp⟩; add_mem' := by
    rintro ⟨μ₁, e₁⟩ ⟨μ₂, e₂⟩ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    have hsum :
        (∑ j : {i : Fin r // i ∈ m}, (e₁ j + e₂ j) • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)) =
          (∑ j : {i : Fin r // i ∈ m}, e₁ j • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)) +
          (∑ j : {i : Fin r // i ∈ m}, e₂ j • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => add_smul _ _ _)
    change (μ₁ + μ₂) - (∑ j : {i : Fin r // i ∈ m},
        (e₁ j + e₂ j) • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)) =
      C.vecMul (c₁ + c₂)
    rw [hsum, Matrix.add_vecMul, ← hc₁, ← hc₂]
    ext k
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  smul_mem' := by
    rintro a ⟨μ, e⟩ ⟨c, hc⟩
    refine ⟨a • c, ?_⟩
    have hsum :
        (∑ j : {i : Fin r // i ∈ m}, (a • e j) • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)) =
          a • (∑ j : {i : Fin r // i ∈ m}, e j • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => smul_assoc _ _ _)
    change (a • μ) - (∑ j : {i : Fin r // i ∈ m},
        (a • e j) • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)) =
      C.vecMul (a • c)
    rw [hsum, Matrix.smul_vecMul, ← hc, smul_sub]

/-- Simple root character `α_i = (row_i(C), 0) ∈ X^*(T_J)` (v2 Lemma 11.1(2), p. 126). -/
def alphaChar (i : Fin r) : charLatticeJ C m :=
  ⟨(fun k => C i k, 0), ⟨Pi.single i 1, by
    ext k
    simp [Matrix.vecMul, single_dotProduct]⟩⟩

/-- Twisted basis character `χ_j = (ϖ_j - n_j α_j, ϵ_j) ∈ X^*(T_J)` for `j ∈ m`
(v2 Lemma 11.1(2), p. 126). -/
def chiChar (nVec : Fin r → ℤ) (j : {i : Fin r // i ∈ m}) : charLatticeJ C m :=
  ⟨((Pi.single j.1 (1 : ℤ) : Fin r → ℤ) - nVec j.1 • (fun k => C j.1 k),
      (Pi.single j (1 : ℤ) : {i : Fin r // i ∈ m} → ℤ)),
    ⟨-(nVec j.1) • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ), by
      have hsum : (∑ t : {i : Fin r // i ∈ m},
          ((Pi.single j (1 : ℤ) : {i : Fin r // i ∈ m} → ℤ) t) •
            (Pi.single t.1 (1 : ℤ) : Fin r → ℤ)) =
          (Pi.single j.1 (1 : ℤ) : Fin r → ℤ) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro t _ ht
          simp [Pi.single_eq_of_ne ht]
        · intro h; exact (h (Finset.mem_univ j)).elim
      change ((Pi.single j.1 (1 : ℤ) : Fin r → ℤ) - nVec j.1 • (fun k => C j.1 k)) -
          (∑ t : {i : Fin r // i ∈ m},
            ((Pi.single j (1 : ℤ) : {i : Fin r // i ∈ m} → ℤ) t) •
              (Pi.single t.1 (1 : ℤ) : Fin r → ℤ)) =
        C.vecMul (-(nVec j.1) • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ))
      rw [hsum, sub_sub_cancel_left]
      ext k
      change -(nVec j.1 * C j.1 k) =
        (-(nVec j.1) • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)) ⬝ᵥ fun i => C i k
      rw [smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul, neg_mul]⟩⟩

/-- Lemma 11.1(2) (v2, p. 126): when `C.vecMul` is injective (every non-singular Cartan matrix),
the simple roots `{α_i}` and twisted characters `{χ_j}` form an exact `ℤ`-basis of `X^*(T_J)`. -/
noncomputable def charLatticeJ_basisEquiv (hC : Function.Injective C.vecMul) (nVec : Fin r → ℤ) :
    ((Fin r → ℤ) × ({i : Fin r // i ∈ m} → ℤ)) ≃ₗ[ℤ] charLatticeJ C m := by
  let toLin : ((Fin r → ℤ) × ({i : Fin r // i ∈ m} → ℤ)) →ₗ[ℤ] charLatticeJ C m :=
    { toFun := fun ab =>
        (∑ i : Fin r, ab.1 i • alphaChar C m i) +
        (∑ j : {i : Fin r // i ∈ m}, ab.2 j • chiChar C m nVec j)
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun t x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_add,
          Finset.smul_sum, smul_assoc] }
  let proj1 : charLatticeJ C m →ₗ[ℤ] (Fin r → ℤ) :=
    (LinearMap.fst ℤ (Fin r → ℤ) ({i : Fin r // i ∈ m} → ℤ)).comp (charLatticeJ C m).subtype
  let proj2 : charLatticeJ C m →ₗ[ℤ] ({i : Fin r // i ∈ m} → ℤ) :=
    (LinearMap.snd ℤ (Fin r → ℤ) ({i : Fin r // i ∈ m} → ℤ)).comp (charLatticeJ C m).subtype
  have hto_fst : ∀ ab : (Fin r → ℤ) × ({i : Fin r // i ∈ m} → ℤ),
      (toLin ab).1.1 =
        C.vecMul (ab.1 - ∑ j : {i : Fin r // i ∈ m},
          (ab.2 j * nVec j.1) • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)) +
        (∑ j : {i : Fin r // i ∈ m}, ab.2 j • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)) := by
    intro ⟨a, b⟩
    have hval1 : (toLin (a, b)).1.1 =
        (∑ i : Fin r, a i • (fun k => C i k)) +
        (∑ j : {i : Fin r // i ∈ m},
          b j • ((Pi.single j.1 (1 : ℤ) : Fin r → ℤ) - nVec j.1 • (fun k => C j.1 k))) := by
      change proj1 ((∑ i : Fin r, a i • alphaChar C m i) +
        (∑ j : {i : Fin r // i ∈ m}, b j • chiChar C m nVec j)) = _
      simp only [map_add, map_sum, map_smul]
      rfl
    rw [hval1]
    ext k
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_sub,
      Finset.sum_sub_distrib, Matrix.vecMul, dotProduct, smul_eq_mul, mul_assoc]
    have hC2 : (∑ i : Fin r, (∑ j : {i : Fin r // i ∈ m},
        b j * (nVec j.1 * (Pi.single j.1 (1 : ℤ) : Fin r → ℤ) i)) * C i k) =
        ∑ j : {i : Fin r // i ∈ m}, b j * (nVec j.1 * C j.1 k) := by
      calc
        (∑ i : Fin r, (∑ j : {i : Fin r // i ∈ m},
            b j * (nVec j.1 * (Pi.single j.1 (1 : ℤ) : Fin r → ℤ) i)) * C i k)
            = ∑ i : Fin r, ∑ j : {i : Fin r // i ∈ m},
                b j * (nVec j.1 * (Pi.single j.1 (1 : ℤ) : Fin r → ℤ) i) * C i k := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_mul _ _ _)
        _ = ∑ j : {i : Fin r // i ∈ m}, ∑ i : Fin r,
              b j * (nVec j.1 * (Pi.single j.1 (1 : ℤ) : Fin r → ℤ) i) * C i k := Finset.sum_comm
        _ = ∑ j : {i : Fin r // i ∈ m}, b j * (nVec j.1 * C j.1 k) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.sum_eq_single j.1]
              · simp [mul_assoc]
              · intro i _ hi
                simp [Pi.single_eq_of_ne hi]
              · intro h; exact (h (Finset.mem_univ j.1)).elim
    rw [Finset.sum_congr rfl (fun i _ => sub_mul _ _ _), Finset.sum_sub_distrib, hC2]
    omega
  have hto_snd : ∀ ab : (Fin r → ℤ) × ({i : Fin r // i ∈ m} → ℤ), (toLin ab).1.2 = ab.2 := by
    intro ⟨a, b⟩
    have hval2 : (toLin (a, b)).1.2 =
        ∑ j : {i : Fin r // i ∈ m}, b j • (Pi.single j (1 : ℤ) : {i : Fin r // i ∈ m} → ℤ) := by
      change proj2 ((∑ i : Fin r, a i • alphaChar C m i) +
        (∑ j : {i : Fin r // i ∈ m}, b j • chiChar C m nVec j)) = _
      rw [map_add, map_sum, map_sum]
      have h0 : (∑ i : Fin r, proj2 (a i • alphaChar C m i)) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [map_smul]; exact smul_zero _
      rw [h0, zero_add]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_smul]; rfl
    rw [hval2]
    ext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · intro h; exact (h (Finset.mem_univ t)).elim
  refine LinearEquiv.ofBijective toLin ⟨?_, ?_⟩
  · intro x y hxy
    have h2 : x.2 = y.2 := by
      have := congrArg (fun p : charLatticeJ C m => p.1.2) hxy
      simpa [hto_snd] using this
    have h1 := congrArg (fun p : charLatticeJ C m => p.1.1) hxy
    rw [hto_fst x, hto_fst y, h2] at h1
    have hvec := add_right_cancel h1
    have hsub := hC hvec
    have ha : x.1 = y.1 := sub_left_inj.mp hsub
    exact Prod.ext ha h2
  · intro p
    obtain ⟨c, hc⟩ := p.2
    let a : Fin r → ℤ := c + ∑ j : {i : Fin r // i ∈ m},
      (p.1.2 j * nVec j.1) • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)
    refine ⟨(a, p.1.2), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rw [hto_fst (a, p.1.2)]
      have hsub : a - ∑ j : {i : Fin r // i ∈ m},
          (p.1.2 j * nVec j.1) • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ) = c :=
        _root_.add_sub_cancel_right c _
      rw [hsub, ← hc, sub_add_cancel]
    · exact hto_snd (a, p.1.2)

/-- Diagram automorphism action on `charLatticeJ C m` induced by `δ : Equiv.Perm (Fin r)`
preserving `C` and `m` (v2 Lemma 11.1(2), p. 126). -/
def deltaActChar (δ : Equiv.Perm (Fin r))
    (hCδ : ∀ i j : Fin r, C (δ i) (δ j) = C i j)
    (hmδ : ∀ i : Fin r, δ i ∈ m ↔ i ∈ m) :
    charLatticeJ C m →ₗ[ℤ] charLatticeJ C m where
  toFun p :=
    ⟨(fun k => p.1.1 (δ.symm k), fun j => p.1.2 ⟨δ.symm j.1, (hmδ _).mp (by simp [j.2])⟩), by
      obtain ⟨c, hc⟩ := p.2
      refine ⟨fun i => c (δ.symm i), ?_⟩
      ext k
      have hck := congrFun hc (δ.symm k)
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul,
        dotProduct] at hck ⊢
      have hsum :
          (∑ j : {i : Fin r // i ∈ m},
            p.1.2 ⟨δ.symm j.1, (hmδ _).mp (by simp [j.2])⟩ *
              (Pi.single j.1 (1 : ℤ) : Fin r → ℤ) k) =
          ∑ j : {i : Fin r // i ∈ m}, p.1.2 j * (Pi.single j.1 (1 : ℤ) : Fin r → ℤ) (δ.symm k) := by
        let e : {i : Fin r // i ∈ m} ≃ {i : Fin r // i ∈ m} :=
          { toFun := fun j => ⟨δ.symm j.1, (hmδ _).mp (by simp [j.2])⟩
            invFun := fun j => ⟨δ j.1, (hmδ _).mpr j.2⟩
            left_inv := fun j => Subtype.ext (δ.apply_symm_apply j.1)
            right_inv := fun j => Subtype.ext (δ.symm_apply_apply j.1) }
        refine Fintype.sum_equiv e _ _ (fun j => ?_)
        congr 1
        by_cases h : k = j.1
        · subst h
          simp [e]
        · have h' : δ.symm k ≠ δ.symm j.1 := fun he => h (δ.symm.injective he)
          simp [e, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
      have hmul : (∑ i : Fin r, c (δ.symm i) * C i k) =
          ∑ i : Fin r, c i * C i (δ.symm k) := by
        refine Fintype.sum_equiv δ.symm _ _ (fun i => ?_)
        have hC' := hCδ (δ.symm i) (δ.symm k)
        simp only [Equiv.apply_symm_apply] at hC'
        rw [hC']
      rw [hsum, hmul, hck]⟩
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext <;> ext k <;> rfl
  map_smul' a x := by
    apply Subtype.ext
    apply Prod.ext <;> ext k <;> rfl

/-- Lemma 11.1(2) (v2, p. 126): `δ` permutes `{alphaChar i}` and `{chiChar j}` whenever
`nVec (δ i) = nVec i`. -/
theorem deltaActChar_basis (δ : Equiv.Perm (Fin r))
    (hCδ : ∀ i j : Fin r, C (δ i) (δ j) = C i j)
    (hmδ : ∀ i : Fin r, δ i ∈ m ↔ i ∈ m)
    (nVec : Fin r → ℤ) (hnδ : ∀ i : Fin r, nVec (δ i) = nVec i) :
    (∀ i : Fin r, deltaActChar C m δ hCδ hmδ (alphaChar C m i) = alphaChar C m (δ i)) ∧
    (∀ j : {i : Fin r // i ∈ m},
      deltaActChar C m δ hCδ hmδ (chiChar C m nVec j) =
        chiChar C m nVec ⟨δ j.1, (hmδ j.1).mpr j.2⟩) := by
  constructor
  · intro i
    apply Subtype.ext
    apply Prod.ext
    · ext k
      change C i (δ.symm k) = C (δ i) k
      have h := hCδ i (δ.symm k)
      simpa using h.symm
    · ext j; rfl
  · intro j
    apply Subtype.ext
    apply Prod.ext
    · ext k
      change (Pi.single j.1 (1 : ℤ) : Fin r → ℤ) (δ.symm k) - nVec j.1 * C j.1 (δ.symm k) =
        (Pi.single (δ j.1) (1 : ℤ) : Fin r → ℤ) k - nVec (δ j.1) * C (δ j.1) k
      have hC' : C j.1 (δ.symm k) = C (δ j.1) k := by
        have h := hCδ j.1 (δ.symm k)
        simpa using h.symm
      rw [hnδ j.1, hC']
      congr 1
      by_cases h : k = δ j.1
      · subst h; simp
      · have h' : δ.symm k ≠ j.1 := fun he => h (by rw [← he, Equiv.apply_symm_apply])
        simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
    · ext t
      change (Pi.single j (1 : ℤ) : {i : Fin r // i ∈ m} → ℤ)
          ⟨δ.symm t.1, (hmδ _).mp (by simp [t.2])⟩ =
        (Pi.single (⟨δ j.1, (hmδ j.1).mpr j.2⟩ : {i : Fin r // i ∈ m}) (1 : ℤ) :
          {i : Fin r // i ∈ m} → ℤ) t
      by_cases h : t.1 = δ j.1
      · have ht : t = ⟨δ j.1, (hmδ j.1).mpr j.2⟩ := Subtype.ext h
        have hs : (⟨δ.symm t.1, (hmδ _).mp (by simp [t.2])⟩ : {i : Fin r // i ∈ m}) = j := by
          apply Subtype.ext
          change δ.symm t.1 = j.1
          rw [h, Equiv.symm_apply_apply]
        rw [hs, ht]
        simp
      · have ht : t ≠ ⟨δ j.1, (hmδ j.1).mpr j.2⟩ := fun he => h (congrArg Subtype.val he)
        have hs : (⟨δ.symm t.1, (hmδ _).mp (by simp [t.2])⟩ : {i : Fin r // i ∈ m}) ≠ j := by
          intro he
          apply h
          have := congrArg Subtype.val he
          dsimp only at this
          rw [← this, Equiv.apply_symm_apply]
        simp [Pi.single_eq_of_ne ht, Pi.single_eq_of_ne hs]

/-- Cocharacter lattice `X_*(T_J) = Hom_ℤ(X^*(T_J), ℤ)` (v2 Lemma 11.1, pp. 125–127). -/
abbrev cocharLatticeJ := charLatticeJ C m →ₗ[ℤ] ℤ

/-- Canonical inclusion `X_*(T_G) → X_*(T_J)`, `v ↦ ((μ, e) ↦ ⟨μ, v⟩)`. -/
def cocharGToJ : (Fin r → ℤ) →ₗ[ℤ] cocharLatticeJ C m where
  toFun v :=
    { toFun := fun p => dotProduct p.1.1 v
      map_add' := fun x y => add_dotProduct x.1.1 y.1.1 v
      map_smul' := fun a x => smul_dotProduct a x.1.1 v }
  map_add' u v := by ext p; exact dotProduct_add p.1.1 u v
  map_smul' a v := by ext p; exact dotProduct_smul a p.1.1 v

/-- Canonical center inclusion `X_*(G_m^m) → X_*(T_J)`, `w ↦ ((μ, e) ↦ ⟨e, w⟩)`. -/
def centerCocharToJ : ({i : Fin r // i ∈ m} → ℤ) →ₗ[ℤ] cocharLatticeJ C m where
  toFun w :=
    { toFun := fun p => dotProduct p.1.2 w
      map_add' := fun x y => add_dotProduct x.1.2 y.1.2 w
      map_smul' := fun a x => smul_dotProduct a x.1.2 w }
  map_add' u w := by ext p; exact dotProduct_add p.1.2 u w
  map_smul' a w := by ext p; exact dotProduct_smul a p.1.2 w

/-- Subtorus cocharacter lattice `X_*(S) = {λ ∈ X_*(T_J) | ∀ j ∈ m, ⟨χ_j, λ⟩ = 0}`
(v2 Lemma 11.1(2), p. 126). -/
def cocharS (nVec : Fin r → ℤ) : Submodule ℤ (cocharLatticeJ C m) where
  carrier := {lam | ∀ j : {i : Fin r // i ∈ m}, lam (chiChar C m nVec j) = 0}
  zero_mem' := fun _ => rfl; add_mem' := fun {a b} ha hb j => by simp [ha j, hb j]
  smul_mem' := fun t {a} ha j => by simp [ha j]

/-- Lemma 11.1(2) (v2, p. 126): direct sum splitting `X_*(T_J) = X_*(S) ⊕ X_*(G_m^m)`
(i.e. `T_J = S × G_m^m`). -/
theorem cochar_splitting_isCompl (nVec : Fin r → ℤ) :
    IsCompl (cocharS C m nVec) (LinearMap.range (centerCocharToJ C m)) := by
  have heval_chi_center : ∀ (w : {i : Fin r // i ∈ m} → ℤ) (j : {i : Fin r // i ∈ m}),
      centerCocharToJ C m w (chiChar C m nVec j) = w j := by
    intro w j
    change dotProduct (Pi.single j (1 : ℤ)) w = w j
    simp [single_dotProduct]
  constructor
  · rw [Submodule.disjoint_def]
    rintro lam hS ⟨w, rfl⟩
    have hw : w = 0 := by
      ext j
      have := hS j
      rwa [heval_chi_center] at this
    rw [hw, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro lam _
    let w : {i : Fin r // i ∈ m} → ℤ := fun j => lam (chiChar C m nVec j)
    let lamS : cocharLatticeJ C m := lam - centerCocharToJ C m w
    have hlamS : lamS ∈ cocharS C m nVec := by
      intro j
      change lam (chiChar C m nVec j) - centerCocharToJ C m w (chiChar C m nVec j) = 0
      rw [heval_chi_center]
      exact sub_self _
    have hdecomp : lam = lamS + centerCocharToJ C m w := (sub_add_cancel _ _).symm
    rw [hdecomp]
    exact Submodule.add_mem_sup hlamS ⟨w, rfl⟩

/-- Lemma 11.1(2) (v2, p. 126): the simple roots identify `X_*(S)` with `X_*(T_{G^{ad}}) = ℤ^r`. -/
noncomputable def cocharS_equiv_ad (hC : Function.Injective C.vecMul) (nVec : Fin r → ℤ) :
    cocharS C m nVec ≃ₗ[ℤ] (Fin r → ℤ) := by
  let e := charLatticeJ_basisEquiv C m hC nVec
  let toAd : cocharS C m nVec →ₗ[ℤ] (Fin r → ℤ) :=
    { toFun := fun lam i => lam.1 (alphaChar C m i)
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun t x => by ext i; rfl }
  have he_alpha : ∀ i : Fin r, e (Pi.single i 1, 0) = alphaChar C m i := by
    intro i
    change (∑ k : Fin r, (Pi.single i (1 : ℤ) : Fin r → ℤ) k • alphaChar C m k) +
      (∑ j : {i : Fin r // i ∈ m}, (0 : ℤ) • chiChar C m nVec j) = alphaChar C m i
    simp only [zero_smul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have he_chi : ∀ j : {i : Fin r // i ∈ m}, e (0, Pi.single j 1) = chiChar C m nVec j := by
    intro j
    change (∑ k : Fin r, (0 : ℤ) • alphaChar C m k) +
      (∑ t : {i : Fin r // i ∈ m},
        (Pi.single j (1 : ℤ) : {i : Fin r // i ∈ m} → ℤ) t • chiChar C m nVec t) =
      chiChar C m nVec j
    simp only [zero_smul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ ht; simp [Pi.single_eq_of_ne ht]
    · intro h; exact (h (Finset.mem_univ j)).elim
  refine LinearEquiv.ofBijective toAd ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    ext p
    have hp : p = e (e.symm p) := (e.apply_symm_apply p).symm
    rw [hp]
    set ab := e.symm p
    have hab : e ab = (∑ i : Fin r, ab.1 i • alphaChar C m i) +
        (∑ j : {i : Fin r // i ∈ m}, ab.2 j • chiChar C m nVec j) := rfl
    rw [hab, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : x.1 (alphaChar C m i) = y.1 (alphaChar C m i) := congrFun hxy i
      rw [map_smul, map_smul, hi]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_smul, map_smul, x.2 j, y.2 j]
  · intro v
    let lam : cocharLatticeJ C m :=
      { toFun := fun p => dotProduct (e.symm p).1 v
        map_add' := fun x y => by rw [map_add]; exact add_dotProduct (e.symm x).1 (e.symm y).1 v
        map_smul' := fun t x => by rw [map_smul]; exact smul_dotProduct t (e.symm x).1 v }
    have hlamS : lam ∈ cocharS C m nVec := by
      intro j
      change dotProduct (e.symm (chiChar C m nVec j)).1 v = 0
      rw [← he_chi j, e.symm_apply_apply]
      simp
    refine ⟨⟨lam, hlamS⟩, ?_⟩
    ext i
    change dotProduct (e.symm (alphaChar C m i)).1 v = v i
    rw [← he_alpha i, e.symm_apply_apply]
    simp [single_dotProduct]

/-- Lemma 11.1(3) (v2, p. 126): the unique cocharacter `κ ∈ X_*(S)` with `⟨α_i, κ⟩ = 1`
for every simple root `α_i`. -/
noncomputable def kappaCochar (hC : Function.Injective C.vecMul) (nVec : Fin r → ℤ) :
    cocharS C m nVec :=
  (cocharS_equiv_ad C m hC nVec).symm (fun _ => 1)

theorem kappaCochar_unique_and_delta_fixed (hC : Function.Injective C.vecMul) (nVec : Fin r → ℤ) :
    (∀ i : Fin r, (kappaCochar C m hC nVec).1 (alphaChar C m i) = 1) ∧
    (∀ lam : cocharS C m nVec, (∀ i : Fin r, lam.1 (alphaChar C m i) = 1) →
      lam = kappaCochar C m hC nVec) ∧
    (∀ (δ : Equiv.Perm (Fin r)) (hCδ : ∀ i j, C (δ i) (δ j) = C i j)
      (hmδ : ∀ i, δ i ∈ m ↔ i ∈ m) (_ : ∀ i, nVec (δ i) = nVec i)
      (x : charLatticeJ C m),
      (kappaCochar C m hC nVec).1 (deltaActChar C m δ hCδ hmδ x) =
        (kappaCochar C m hC nVec).1 x) := by
  have heval : ∀ i : Fin r, (kappaCochar C m hC nVec).1 (alphaChar C m i) = 1 := by
    intro i
    have h := (cocharS_equiv_ad C m hC nVec).apply_symm_apply (fun _ : Fin r => (1 : ℤ))
    exact congrFun h i
  have huniq : ∀ lam : cocharS C m nVec, (∀ i : Fin r, lam.1 (alphaChar C m i) = 1) →
      lam = kappaCochar C m hC nVec := by
    intro lam hlam
    apply (cocharS_equiv_ad C m hC nVec).injective
    dsimp [kappaCochar]
    rw [(cocharS_equiv_ad C m hC nVec).apply_symm_apply]
    ext i
    exact hlam i
  refine ⟨heval, huniq, ?_⟩
  intro δ hCδ hmδ hnδ x
  let κ := kappaCochar C m hC nVec
  let κδ : cocharLatticeJ C m := κ.1.comp (deltaActChar C m δ hCδ hmδ)
  have hbasis := deltaActChar_basis C m δ hCδ hmδ nVec hnδ
  have hκδS : κδ ∈ cocharS C m nVec := by
    intro j
    change κ.1 (deltaActChar C m δ hCδ hmδ (chiChar C m nVec j)) = 0
    rw [hbasis.2 j]
    exact κ.2 _
  have hκδ_eq : (⟨κδ, hκδS⟩ : cocharS C m nVec) = κ := by
    apply huniq
    intro i
    change κ.1 (deltaActChar C m δ hCδ hmδ (alphaChar C m i)) = 1
    rw [hbasis.1 i]
    exact heval (δ i)
  exact congrArg (fun u : cocharS C m nVec => u.1 x) hκδ_eq

/-- Central shift cocharacter `ζ : G_m → G_m^m` with `i`-th coordinate
`2 ⌈⟨ϖ_i, ϱ^∨⟩⌉ - 2⟨ϖ_i, ϱ^∨⟩ ∈ {0, 1}` (v2 Lemma 11.1(3), p. 126). -/
def zetaCochar (twoRhoV : Fin r → ℤ) : {i : Fin r // i ∈ m} → ℤ :=
  fun j => 2 * ceilHalf (twoRhoV j.1) - twoRhoV j.1

/-- Lemma 11.1(3) (v2, pp. 126–127): exact identity `2 • κ = 2ϱ^∨ + ζ` in `X_*(T_J)`,
where `ζ_j ∈ {0, 1}` and `ζ_j = 0 ↔ Even (twoRhoV j.1)` (i.e. `⟨ϖ_j, ϱ^∨⟩ ∈ ℤ`). -/
theorem two_kappa_eq_twoRhoV_add_zeta (hC : Function.Injective C.vecMul)
    (twoRhoV : Fin r → ℤ) (htwo : ∀ i : Fin r, (C *ᵥ twoRhoV) i = 2) :
    let nVec : Fin r → ℤ := fun i => ceilHalf (twoRhoV i)
    (2 : ℤ) • (kappaCochar C m hC nVec).1 =
      cocharGToJ C m twoRhoV + centerCocharToJ C m (zetaCochar m twoRhoV) ∧
    (∀ j : {i : Fin r // i ∈ m},
      (zetaCochar m twoRhoV j = 0 ∨ zetaCochar m twoRhoV j = 1) ∧
      (zetaCochar m twoRhoV j = 0 ↔ Even (twoRhoV j.1))) := by
  intro nVec
  refine ⟨?_, fun j => two_mul_ceilHalf_sub (twoRhoV j.1)⟩
  let e := charLatticeJ_basisEquiv C m hC nVec
  have hκ := (kappaCochar_unique_and_delta_fixed C m hC nVec).1
  have hκS := (kappaCochar C m hC nVec).2
  ext p
  have hp : p = e (e.symm p) := (e.apply_symm_apply p).symm
  rw [hp]
  set ab := e.symm p
  have hab : e ab = (∑ i : Fin r, ab.1 i • alphaChar C m i) +
      (∑ j : {i : Fin r // i ∈ m}, ab.2 j • chiChar C m nVec j) := rfl
  rw [hab]
  have halpha : ∀ i : Fin r,
      ((2 : ℤ) • (kappaCochar C m hC nVec).1) (alphaChar C m i) =
        (cocharGToJ C m twoRhoV + centerCocharToJ C m (zetaCochar m twoRhoV)) (alphaChar C m i) := by
    intro i
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, hκ i, mul_one]
    change (2 : ℤ) = dotProduct (fun k => C i k) twoRhoV + dotProduct 0 (zetaCochar m twoRhoV)
    have hi := htwo i
    change dotProduct (fun k => C i k) twoRhoV = 2 at hi
    rw [hi, zero_dotProduct, add_zero]
  have hchi : ∀ j : {i : Fin r // i ∈ m},
      ((2 : ℤ) • (kappaCochar C m hC nVec).1) (chiChar C m nVec j) =
        (cocharGToJ C m twoRhoV + centerCocharToJ C m (zetaCochar m twoRhoV))
          (chiChar C m nVec j) := by
    intro j
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, hκS j, mul_zero]
    change (0 : ℤ) =
      dotProduct (Pi.single j.1 (1 : ℤ) - nVec j.1 • (fun k => C j.1 k)) twoRhoV +
      dotProduct (Pi.single j (1 : ℤ)) (zetaCochar m twoRhoV)
    rw [sub_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
    have hj := htwo j.1
    change dotProduct (fun k => C j.1 k) twoRhoV = 2 at hj
    rw [hj]
    dsimp [zetaCochar, nVec]
    omega
  simp only [map_add, map_sum, map_smul]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => congrArg (ab.1 i • ·) (halpha i))
  · refine Finset.sum_congr rfl (fun j _ => congrArg (ab.2 j • ·) (hchi j))

/-- Lemma 11.1(1), (3), (4) (v2, pp. 125–127): when `{ϖ_i | i ∈ m}` generates
`X^*(Z(G)) = X^*(T_G)/Q` (i.e. `projG : X^*(T_J) → X^*(T_G)` is surjective):
(a) `cocharGToJ : X_*(T_G) → X_*(T_J)` is injective;
(b) `X_*(T_J) / X_*(T_G)` is torsion-free (`d ≠ 0 → d • lam ∈ range(cocharGToJ) → lam ∈ range`);
(c) every simple coroot `Pi.single k 1` is primitive in `X_*(T_J)`;
(d) `κ ∈ X_*(T_G) ↔ ∃ rhoV, 2 • rhoV = twoRhoV` (`κ = ϱ^∨ ↔ ϱ^∨ ∈ X_*(T_G)`). -/
theorem cocharGToJ_injective_and_torsionFree (hC : Function.Injective C.vecMul)
    (hC_mul : Function.Injective C.mulVec)
    (hsurj : ∀ μ : Fin r → ℤ, ∃ p : charLatticeJ C m, p.1.1 = μ) :
    Function.Injective (cocharGToJ C m) ∧
    (∀ (d : ℤ) (lam : cocharLatticeJ C m), d ≠ 0 →
      d • lam ∈ LinearMap.range (cocharGToJ C m) →
      lam ∈ LinearMap.range (cocharGToJ C m)) ∧
    (∀ (k : Fin r) (d : ℤ) (lam : cocharLatticeJ C m),
      d • lam = cocharGToJ C m (Pi.single k 1) → d = 1 ∨ d = -1) ∧
    (∀ (twoRhoV : Fin r → ℤ), (∀ i : Fin r, (C *ᵥ twoRhoV) i = 2) →
      ((kappaCochar C m hC (fun i => ceilHalf (twoRhoV i))).1 ∈
          LinearMap.range (cocharGToJ C m) ↔
        ∃ rhoV : Fin r → ℤ, (2 : ℤ) • rhoV = twoRhoV)) := by
  have hinj : Function.Injective (cocharGToJ C m) := by
    intro u v huv
    ext k
    obtain ⟨p, hp⟩ := hsurj (Pi.single k 1)
    have hval := congrArg (fun f : cocharLatticeJ C m => f p) huv
    change dotProduct p.1.1 u = dotProduct p.1.1 v at hval
    rw [hp, single_dotProduct, single_dotProduct, one_mul, one_mul] at hval
    exact hval
  have htors : ∀ (d : ℤ) (lam : cocharLatticeJ C m), d ≠ 0 →
      d • lam ∈ LinearMap.range (cocharGToJ C m) →
      lam ∈ LinearMap.range (cocharGToJ C m) := by
    rintro d lam hd ⟨v, hv⟩
    have hdvd : ∀ k : Fin r, d ∣ v k := by
      intro k
      obtain ⟨p, hp⟩ := hsurj (Pi.single k 1)
      have hval := congrArg (fun f : cocharLatticeJ C m => f p) hv
      change dotProduct p.1.1 v = d * lam p at hval
      rw [hp, single_dotProduct, one_mul] at hval
      exact ⟨lam p, hval⟩
    let w : Fin r → ℤ := fun k => v k / d
    have hdw : d • w = v := by
      ext k
      rcases hdvd k with ⟨q, hq⟩
      change d * (v k / d) = v k
      rw [hq, Int.mul_ediv_cancel_left _ hd]
    refine ⟨w, ?_⟩
    have hmul : d • cocharGToJ C m w = d • lam := by
      rw [← map_smul, hdw, hv]
    ext p
    have hp := congrArg (fun f : cocharLatticeJ C m => f p) hmul
    exact mul_left_cancel₀ hd hp
  have hprim : ∀ (k : Fin r) (d : ℤ) (lam : cocharLatticeJ C m),
      d • lam = cocharGToJ C m (Pi.single k 1) → d = 1 ∨ d = -1 := by
    intro k d lam hdl
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hdl
      have h0 : (0 : Fin r → ℤ) = Pi.single k 1 := hinj (by rw [map_zero]; exact hdl)
      have := congrFun h0 k
      simp at this
    obtain ⟨w, hw⟩ := htors d lam hd0 ⟨Pi.single k 1, hdl.symm⟩
    rw [← hw, ← map_smul] at hdl
    have hdw := hinj hdl
    have hdk := congrFun hdw k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at hdk
    exact Int.eq_one_or_neg_one_of_mul_eq_one hdk
  refine ⟨hinj, htors, hprim, ?_⟩
  intro twoRhoV htwo
  let nVec : Fin r → ℤ := fun i => ceilHalf (twoRhoV i)
  have h2k := (two_kappa_eq_twoRhoV_add_zeta C m hC twoRhoV htwo).1
  constructor
  · rintro ⟨rhoV, hrho⟩
    have hzeta_zero : centerCocharToJ C m (zetaCochar m twoRhoV) =
        cocharGToJ C m ((2 : ℤ) • rhoV - twoRhoV) := by
      rw [map_sub, map_smul, hrho, h2k]
      abel
    have hdiff_zero : ∀ i : Fin r, (C *ᵥ ((2 : ℤ) • rhoV - twoRhoV)) i = 0 := by
      intro i
      have hα := congrArg (fun f : cocharLatticeJ C m => f (alphaChar C m i)) hzeta_zero
      have hL : centerCocharToJ C m (zetaCochar m twoRhoV) (alphaChar C m i) = 0 := by
        change dotProduct 0 _ = 0; simp
      rw [hL] at hα
      exact hα.symm
    have hzero : (2 : ℤ) • rhoV - twoRhoV = 0 := hC_mul (by
      ext i
      rw [hdiff_zero i]
      simp)
    exact ⟨rhoV, sub_eq_zero.mp hzero⟩
  · rintro ⟨rhoV, hrho⟩
    have heven : ∀ i : Fin r, Even (twoRhoV i) := fun i => ⟨rhoV i, by
      have := congrFun hrho i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      omega⟩
    have hzeta0 : zetaCochar m twoRhoV = 0 := by
      ext j
      exact (two_mul_ceilHalf_sub (twoRhoV j.1)).2.mpr (heven j.1)
    rw [hzeta0, map_zero, add_zero] at h2k
    exact htors 2 (kappaCochar C m hC nVec).1 (by decide) ⟨twoRhoV, h2k.symm⟩

end GeneralLatticeAndSplitting

section ExceptionalAndD4Verification

private theorem sum_single_subtype {r : ℕ} (m : Finset (Fin r))
    (e : {i : Fin r // i ∈ m} → ℤ) (k : Fin r) :
    (∑ j : {i : Fin r // i ∈ m}, e j • (Pi.single j.1 (1 : ℤ) : Fin r → ℤ)) k =
      if hk : k ∈ m then e ⟨k, hk⟩ else 0 := by
  rw [Finset.sum_apply]
  by_cases hk : k ∈ m
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have hne : k ≠ j.1 := fun h => hj (Subtype.ext h.symm)
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hne : k ≠ j.1 := fun h => hk (h ▸ j.2)
    simp [Pi.single_eq_of_ne hne]

/-- Cartan matrix of `D₄` (central node `1`, three outer nodes `0, 2, 3`, v2 Lemma 11.1, p. 127). -/
def cartanD4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 2, -1,  0,  0;
     -1,  2, -1, -1;
      0, -1,  2,  0;
      0, -1,  0,  2]

def twoRhoVD4 : Fin 4 → ℤ := ![6, 10, 6, 6]

def mD4 : Finset (Fin 4) := {0, 2, 3}

/-- Lemma 11.1(3) for `D₄` (v2, pp. 126–127): `2ϱ^∨ = (6, 10, 6, 6)`, `n_i = 3` at the three
outer nodes `mD4 = {0, 2, 3}`, `ζ = 0`, `projG` is surjective, and `κ = ϱ^∨ ∈ X_*(T_G)`. -/
theorem lemma11_1_typeD4 :
    (∀ i : Fin 4, (cartanD4 *ᵥ twoRhoVD4) i = 2) ∧
    (∀ j : {i : Fin 4 // i ∈ mD4}, ceilHalf (twoRhoVD4 j.1) = 3 ∧ zetaCochar mD4 twoRhoVD4 j = 0) ∧
    (Function.Injective cartanD4.vecMul ∧ Function.Injective cartanD4.mulVec) ∧
    (∀ μ : Fin 4 → ℤ, ∃ p : charLatticeJ cartanD4 mD4, p.1.1 = μ) ∧
    (∀ (hC : Function.Injective cartanD4.vecMul),
      (kappaCochar cartanD4 mD4 hC (fun i => ceilHalf (twoRhoVD4 i))).1 =
        cocharGToJ cartanD4 mD4 ![3, 5, 3, 3]) := by
  have hmul : ∀ i : Fin 4, (cartanD4 *ᵥ twoRhoVD4) i = 2 := by
    intro i; fin_cases i <;> decide
  have hnz : ∀ j : {i : Fin 4 // i ∈ mD4},
      ceilHalf (twoRhoVD4 j.1) = 3 ∧ zetaCochar mD4 twoRhoVD4 j = 0 := by
    rintro ⟨i, hi⟩
    dsimp [zetaCochar, ceilHalf]
    fin_cases i <;> simp [mD4] at hi <;> decide
  let adjD4 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![2, 2, 1, 1;
       2, 4, 2, 2;
       1, 2, 2, 1;
       1, 2, 1, 2]
  have hprod : cartanD4 * adjD4 = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hprod' : adjD4 * cartanD4 = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hinj : Function.Injective cartanD4.vecMul := by
    intro u v huv
    have := congrArg (fun w => adjD4.vecMul w) huv
    simpa [Matrix.vecMul_vecMul, hprod] using this
  have hinjMul : Function.Injective cartanD4.mulVec := by
    intro u v huv
    have h2 : (2 : ℤ) • u = (2 : ℤ) • v := by
      have := congrArg (fun w => adjD4.mulVec w) huv
      simpa [Matrix.mulVec_mulVec, hprod'] using this
    ext k
    have hk := congrFun h2 k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    omega
  have hsurj : ∀ μ : Fin 4 → ℤ, ∃ p : charLatticeJ cartanD4 mD4, p.1.1 = μ := by
    intro μ
    let e : {i : Fin 4 // i ∈ mD4} → ℤ := fun j =>
      if j.1 = 0 then μ 0 + 2 * μ 1
      else if j.1 = 2 then μ 2
      else μ 3
    let c : Fin 4 → ℤ := ![-(μ 1), 0, 0, 0]
    refine ⟨⟨(μ, e), ⟨c, ?_⟩⟩, rfl⟩
    ext k
    simp only [Pi.sub_apply, sum_single_subtype]
    fin_cases k <;>
      simp [e, c, cartanD4, mD4, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    omega
  have hkappa : ∀ (hC : Function.Injective cartanD4.vecMul),
      (kappaCochar cartanD4 mD4 hC (fun i => ceilHalf (twoRhoVD4 i))).1 =
        cocharGToJ cartanD4 mD4 ![3, 5, 3, 3] := by
    intro hC
    have h2k := (two_kappa_eq_twoRhoV_add_zeta cartanD4 mD4 hC twoRhoVD4 hmul).1
    have hzeta0 : zetaCochar mD4 twoRhoVD4 = 0 := by ext j; exact (hnz j).2
    have hrho : twoRhoVD4 = (2 : ℤ) • (![3, 5, 3, 3] : Fin 4 → ℤ) := by
      ext i; fin_cases i <;> decide
    have h2k' : (2 : ℤ) • (kappaCochar cartanD4 mD4 hC (fun i => ceilHalf (twoRhoVD4 i))).1 =
        (2 : ℤ) • cocharGToJ cartanD4 mD4 ![3, 5, 3, 3] := by
      calc (2 : ℤ) • (kappaCochar cartanD4 mD4 hC (fun i => ceilHalf (twoRhoVD4 i))).1
          = cocharGToJ cartanD4 mD4 twoRhoVD4 +
              centerCocharToJ cartanD4 mD4 (zetaCochar mD4 twoRhoVD4) := h2k
        _ = cocharGToJ cartanD4 mD4 twoRhoVD4 := by rw [hzeta0, map_zero, add_zero]
        _ = cocharGToJ cartanD4 mD4 ((2 : ℤ) • ![3, 5, 3, 3]) := by rw [hrho]
        _ = (2 : ℤ) • cocharGToJ cartanD4 mD4 ![3, 5, 3, 3] := map_smul _ _ _
    ext p
    have hp := congrArg (fun f : cocharLatticeJ cartanD4 mD4 => f p) h2k'
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hp
  exact ⟨hmul, hnz, ⟨hinj, hinjMul⟩, hsurj, hkappa⟩

def twoRhoVE6 : Fin 6 → ℤ := ![16, 22, 30, 42, 30, 16]

def mE6 : Finset (Fin 6) := {0, 5}

/-- Lemma 11.1(3) for `E₆` reusing `T000082.cartanE6`, `T000082.adjE6`, & `T000082.oppIndex`
(v2, pp. 126–127): `2ϱ^∨ = (16, 22, 30, 42, 30, 16)`, `n_i = 8` at the pair of end nodes
`mE6 = {0, 5}` exchanged by `oppIndex`, `ζ = 0`, `projG` is surjective, and
`κ = ϱ^∨ ∈ X_*(T_G)`. -/
theorem lemma11_1_typeE6 :
    (∀ i : Fin 6, (cartanE6 *ᵥ twoRhoVE6) i = 2) ∧
    (∀ i : Fin 6, oppIndex i ∈ mE6 ↔ i ∈ mE6) ∧
    (∀ j : {i : Fin 6 // i ∈ mE6}, ceilHalf (twoRhoVE6 j.1) = 8 ∧ zetaCochar mE6 twoRhoVE6 j = 0) ∧
    (Function.Injective cartanE6.vecMul ∧ Function.Injective cartanE6.mulVec) ∧
    (∀ μ : Fin 6 → ℤ, ∃ p : charLatticeJ cartanE6 mE6, p.1.1 = μ) ∧
    (∀ (hC : Function.Injective cartanE6.vecMul),
      (kappaCochar cartanE6 mE6 hC (fun i => ceilHalf (twoRhoVE6 i))).1 =
        cocharGToJ cartanE6 mE6 ![8, 11, 15, 21, 15, 8]) := by
  have hmul : ∀ i : Fin 6, (cartanE6 *ᵥ twoRhoVE6) i = 2 := by
    intro i; fin_cases i <;> decide
  have hopp : ∀ i : Fin 6, oppIndex i ∈ mE6 ↔ i ∈ mE6 := by
    intro i; fin_cases i <;> decide
  have hnz : ∀ j : {i : Fin 6 // i ∈ mE6},
      ceilHalf (twoRhoVE6 j.1) = 8 ∧ zetaCochar mE6 twoRhoVE6 j = 0 := by
    rintro ⟨i, hi⟩
    dsimp [zetaCochar, ceilHalf]
    fin_cases i <;> simp [mE6] at hi <;> decide
  have hinj : Function.Injective cartanE6.vecMul := by
    have hsymm : cartanE6 * adjE6 = (3 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    intro u v huv
    have := congrArg (fun w => adjE6.vecMul w) huv
    simpa [Matrix.vecMul_vecMul, hsymm] using this
  have hinjMul : Function.Injective cartanE6.mulVec := by
    intro u v huv
    have h3 : (3 : ℤ) • u = (3 : ℤ) • v := by
      have := congrArg (fun w => adjE6.mulVec w) huv
      simpa [Matrix.mulVec_mulVec, adjE6_mul_cartanE6] using this
    ext k
    have hk := congrFun h3 k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    omega
  have hsurj : ∀ μ : Fin 6 → ℤ, ∃ p : charLatticeJ cartanE6 mE6, p.1.1 = μ := by
    intro μ
    let e : {i : Fin 6 // i ∈ mE6} → ℤ := fun j =>
      if j.1 = 0 then 0 else 2 * μ 0 + μ 2 + 2 * μ 4 + μ 5
    let c : Fin 6 → ℤ :=
      ![μ 1 + μ 2 + 2 * μ 3,
        -μ 0 + 2 * μ 1 + μ 2 + 3 * μ 3,
        -μ 0 + 2 * μ 1 + 2 * μ 2 + 4 * μ 3,
        -2 * μ 0 + 3 * μ 1 + 2 * μ 2 + 6 * μ 3,
        -2 * μ 0 + 2 * μ 1 + μ 2 + 4 * μ 3,
        -2 * μ 0 + μ 1 + 2 * μ 3 - μ 4]
    refine ⟨⟨(μ, e), ⟨c, ?_⟩⟩, rfl⟩
    ext k
    simp only [Pi.sub_apply, sum_single_subtype]
    fin_cases k <;>
      simp [e, c, cartanE6, mE6, Matrix.vecMul, dotProduct, Fin.sum_univ_six] <;> omega
  have hkappa : ∀ (hC : Function.Injective cartanE6.vecMul),
      (kappaCochar cartanE6 mE6 hC (fun i => ceilHalf (twoRhoVE6 i))).1 =
        cocharGToJ cartanE6 mE6 ![8, 11, 15, 21, 15, 8] := by
    intro hC
    have h2k := (two_kappa_eq_twoRhoV_add_zeta cartanE6 mE6 hC twoRhoVE6 hmul).1
    have hzeta0 : zetaCochar mE6 twoRhoVE6 = 0 := by ext j; exact (hnz j).2
    have hrho : twoRhoVE6 = (2 : ℤ) • (![8, 11, 15, 21, 15, 8] : Fin 6 → ℤ) := by
      ext i; fin_cases i <;> decide
    have h2k' : (2 : ℤ) • (kappaCochar cartanE6 mE6 hC (fun i => ceilHalf (twoRhoVE6 i))).1 =
        (2 : ℤ) • cocharGToJ cartanE6 mE6 ![8, 11, 15, 21, 15, 8] := by
      calc (2 : ℤ) • (kappaCochar cartanE6 mE6 hC (fun i => ceilHalf (twoRhoVE6 i))).1
          = cocharGToJ cartanE6 mE6 twoRhoVE6 +
              centerCocharToJ cartanE6 mE6 (zetaCochar mE6 twoRhoVE6) := h2k
        _ = cocharGToJ cartanE6 mE6 twoRhoVE6 := by rw [hzeta0, map_zero, add_zero]
        _ = cocharGToJ cartanE6 mE6 ((2 : ℤ) • ![8, 11, 15, 21, 15, 8]) := by rw [hrho]
        _ = (2 : ℤ) • cocharGToJ cartanE6 mE6 ![8, 11, 15, 21, 15, 8] := map_smul _ _ _
    ext p
    have hp := congrArg (fun f : cocharLatticeJ cartanE6 mE6 => f p) h2k'
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hp
  exact ⟨hmul, hopp, hnz, ⟨hinj, hinjMul⟩, hsurj, hkappa⟩

def twoRhoVE7 : Fin 7 → ℤ := adjE7 *ᵥ (fun _ => 1)

def mE7 : Finset (Fin 7) := {6}

/-- Lemma 11.1(3) for `E₇` reusing `T000089.cartanE7`, `T000089.adjE7`, and
`T000089.not_integrality_rhoDualE7` (v2, pp. 126–127): at the minuscule node `6 ∈ mE7`,
`twoRhoVE7 6 = 27`, `n_6 = 14`, `ζ_6 = 1`, `projG` is surjective, `2κ = 2ϱ^∨ + ζ`, and
`κ ∉ range (cocharGToJ)` (so `ζ` is the nontrivial inclusion of the center `G_m`). -/
theorem lemma11_1_typeE7 :
    (∀ i : Fin 7, (cartanE7 *ᵥ twoRhoVE7) i = 2) ∧
    twoRhoVE7 6 = 27 ∧
    (∀ j : {i : Fin 7 // i ∈ mE7}, ceilHalf (twoRhoVE7 j.1) = 14 ∧ zetaCochar mE7 twoRhoVE7 j = 1) ∧
    (Function.Injective cartanE7.vecMul ∧ Function.Injective cartanE7.mulVec) ∧
    (∀ μ : Fin 7 → ℤ, ∃ p : charLatticeJ cartanE7 mE7, p.1.1 = μ) ∧
    (∀ (hC : Function.Injective cartanE7.vecMul),
      (2 : ℤ) • (kappaCochar cartanE7 mE7 hC (fun i => ceilHalf (twoRhoVE7 i))).1 =
        cocharGToJ cartanE7 mE7 twoRhoVE7 +
          centerCocharToJ cartanE7 mE7 (zetaCochar mE7 twoRhoVE7) ∧
      (kappaCochar cartanE7 mE7 hC (fun i => ceilHalf (twoRhoVE7 i))).1 ∉
        LinearMap.range (cocharGToJ cartanE7 mE7)) := by
  have hmul : ∀ i : Fin 7, (cartanE7 *ᵥ twoRhoVE7) i = 2 := by
    intro i; fin_cases i <;> decide
  have h27 : twoRhoVE7 6 = 27 := by decide
  have hnz : ∀ j : {i : Fin 7 // i ∈ mE7},
      ceilHalf (twoRhoVE7 j.1) = 14 ∧ zetaCochar mE7 twoRhoVE7 j = 1 := by
    rintro ⟨i, hi⟩
    dsimp [zetaCochar, ceilHalf]
    fin_cases i <;> simp [mE7] at hi
    decide
  have hinj : Function.Injective cartanE7.vecMul := by
    have hsymm : cartanE7 * adjE7 = (2 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    intro u v huv
    have := congrArg (fun w => adjE7.vecMul w) huv
    simpa [Matrix.vecMul_vecMul, hsymm] using this
  have hinjMul : Function.Injective cartanE7.mulVec := by
    have hsymm' : adjE7 * cartanE7 = (2 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    intro u v huv
    have h2 : (2 : ℤ) • u = (2 : ℤ) • v := by
      have := congrArg (fun w => adjE7.mulVec w) huv
      simpa [Matrix.mulVec_mulVec, hsymm'] using this
    ext k
    have hk := congrFun h2 k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    omega
  have hsurj : ∀ μ : Fin 7 → ℤ, ∃ p : charLatticeJ cartanE7 mE7, p.1.1 = μ := by
    intro μ
    let e : {i : Fin 7 // i ∈ mE7} → ℤ := fun _ => μ 1 + μ 4 + μ 6
    let c : Fin 7 → ℤ :=
      ![2 * μ 0 + μ 1 + 3 * μ 2 + 4 * μ 3 + 2 * μ 4 + 2 * μ 5,
        2 * μ 0 + 2 * μ 1 + 4 * μ 2 + 6 * μ 3 + 3 * μ 4 + 3 * μ 5,
        3 * μ 0 + 2 * μ 1 + 6 * μ 2 + 8 * μ 3 + 4 * μ 4 + 4 * μ 5,
        4 * μ 0 + 3 * μ 1 + 8 * μ 2 + 12 * μ 3 + 6 * μ 4 + 6 * μ 5,
        3 * μ 0 + 2 * μ 1 + 6 * μ 2 + 9 * μ 3 + 5 * μ 4 + 5 * μ 5,
        2 * μ 0 + μ 1 + 4 * μ 2 + 6 * μ 3 + 3 * μ 4 + 4 * μ 5,
        μ 0 + 2 * μ 2 + 3 * μ 3 + μ 4 + 2 * μ 5]
    refine ⟨⟨(μ, e), ⟨c, ?_⟩⟩, rfl⟩
    ext k
    simp only [Pi.sub_apply, sum_single_subtype]
    fin_cases k <;>
      simp [e, c, cartanE7, mE7, Matrix.vecMul, dotProduct, Fin.sum_univ_seven] <;> omega
  have hnotint : ¬ ∃ rhoV : Fin 7 → ℤ, (2 : ℤ) • rhoV = twoRhoVE7 := by
    rintro ⟨rhoV, hrho⟩
    apply not_integrality_rhoDualE7
    refine ⟨rhoV, fun k => ?_⟩
    have hk := hmul k
    rw [← hrho, Matrix.mulVec_smul] at hk
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    omega
  have hkappa : ∀ (hC : Function.Injective cartanE7.vecMul),
      (2 : ℤ) • (kappaCochar cartanE7 mE7 hC (fun i => ceilHalf (twoRhoVE7 i))).1 =
        cocharGToJ cartanE7 mE7 twoRhoVE7 +
          centerCocharToJ cartanE7 mE7 (zetaCochar mE7 twoRhoVE7) ∧
      (kappaCochar cartanE7 mE7 hC (fun i => ceilHalf (twoRhoVE7 i))).1 ∉
        LinearMap.range (cocharGToJ cartanE7 mE7) := by
    intro hC
    refine ⟨(two_kappa_eq_twoRhoV_add_zeta cartanE7 mE7 hC twoRhoVE7 hmul).1, ?_⟩
    have hiff := (cocharGToJ_injective_and_torsionFree cartanE7 mE7 hC hinjMul hsurj).2.2.2
      twoRhoVE7 hmul
    exact fun hmem => hnotint (hiff.mp hmem)
  exact ⟨hmul, h27, hnz, ⟨hinj, hinjMul⟩, hsurj, hkappa⟩

end ExceptionalAndD4Verification

end Liuxiv.ConnectedCenterRootDatum
