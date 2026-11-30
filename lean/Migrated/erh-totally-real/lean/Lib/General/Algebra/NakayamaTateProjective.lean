import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Nakayama–Tate projectivity criterion for arbitrary finite `p`-groups and `O[G]`-modules

Proves the general (not necessarily cyclic) Nakayama–Tate freeness and projectivity criterion
(Serre, *Local Fields*, Ch. IX, §5, Theorem 5), covering in particular the non-cyclic `2`-Sylow
subgroups of `Gal(H_b / E⁺)` at `ℓ = 2` as well as all odd primes `ℓ`:

* **Explicit cocycle vanishing (`H1Vanishes`, `H2Vanishes`):** `H¹(P, M) = 0` and `H²(P, M) = 0`
  stated directly on `MonoidAlgebra R P`-modules (no cohomology library required), together with
  the exact-sequence transfer `h1Vanishes_of_surjective_ker_smul` (`H¹(P, M) = H²(P, M) = 0 ⟹
  H¹(P, M ⧸ ϖ • ⊤) = 0` for any `M`-regular `ϖ : R`).
* **Fixed-point theorem for finite `p`-groups in characteristic `p`**
  (`exists_fixed_ne_zero_of_isPGroup`): every nonzero `k[P]`-module over a field `k` of
  characteristic `p` has a nonzero `P`-fixed vector (proved by strong induction on `|P|` via a
  central element of order `p`).
* **Nakayama–Tate over a field of characteristic `p`** (`exists_linearEquiv_free_of_h1Vanishes`):
  for ANY finite `p`-group `P` (abelian or non-abelian, cyclic or non-cyclic) and finite-dimensional
  `k[P]`-module `A`, `H1Vanishes k P A` implies `A` is free over `k[P]`
  (`A ≃ₗ[k[P]] (Fin s → k[P])`), via the coinduced embedding `A ↪ k[P]^s` surjective on
  `P`-invariants.
* **Lift to any local integral domain `O` with residue field `k` of characteristic `p`**
  (`exists_linearEquiv_free_of_h1Vanishes_mod_maximalIdeal`, `exists_linearEquiv_free_of_h1_h2`):
  for a finite free `O`-module `M` with `O[P]`-action, `H¹(P, M / 𝔪 M) = 0` (in particular
  `H¹(P, M) = H²(P, M) = 0` when `O` is a DVR) implies `M` is free over `O[P]`.
* **Subgroup-index Maschke averaging** (`projective_of_subgroup_projective`,
  `projective_of_sylow_h1_h2`): for ANY finite group `G`, subgroup `P ≤ G` with
  `IsUnit (P.index : O)` (in particular any Sylow `p`-subgroup `P : Sylow p G` over a DVR `O` of
  residue characteristic `p`), projectivity over `O[P]` implies
  `Module.Projective (MonoidAlgebra O G) M` — feeding directly into
  `New.nonempty_basis_of_projective_of_away` (`ProjectiveFreeOfGenericRank.lean`) and
  `RitterWeissLowerKernel.lean` at BOTH odd `ℓ` and `ℓ = 2`.
-/

noncomputable section

namespace New.Selmer

open Module Submodule LinearMap

/-! ### Explicit 1-cocycle and 2-cocycle vanishing -/

section Cocycles

variable (R P : Type*) [CommRing R] [Group P]

/-- Explicit `H¹(P, A) = 0`: every 1-cocycle `z : P → A` is a 1-coboundary `g ↦ [g] • a - a`. -/
def H1Vanishes (A : Type*) [AddCommGroup A] [Module (MonoidAlgebra R P) A] : Prop :=
  ∀ z : P → A, (∀ g h : P, z (g * h) = z g + MonoidAlgebra.single g (1 : R) • z h) →
    ∃ a : A, ∀ g : P, z g = MonoidAlgebra.single g (1 : R) • a - a

/-- Explicit `H²(P, M) = 0`: every 2-cocycle `f : P × P → M` is a 2-coboundary. -/
def H2Vanishes (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra R P) M] : Prop :=
  ∀ f : P × P → M,
    (∀ g h k : P, MonoidAlgebra.single g (1 : R) • f (h, k) - f (g * h, k) +
        f (g, h * k) - f (g, h) = 0) →
    ∃ c : P → M, ∀ g h : P,
      f (g, h) = MonoidAlgebra.single g (1 : R) • c h - c (g * h) + c g

variable {R P}

/-- Helper: multiplying by `single g 1` and `single h 1` composes as `single (g * h) 1`. -/
lemma single_one_smul_single_one {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra R P) M]
    (g h : P) (m : M) :
    MonoidAlgebra.single g (1 : R) • (MonoidAlgebra.single h (1 : R) • m) =
      MonoidAlgebra.single (g * h) (1 : R) • m := by
  rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

/-- Helper: `algebraMap R (MonoidAlgebra R P) c = MonoidAlgebra.single 1 c`. -/
lemma algebraMap_monoidAlgebra_eq_single (c : R) :
    algebraMap R (MonoidAlgebra R P) c = MonoidAlgebra.single (1 : P) c := by
  rw [Algebra.algebraMap_eq_smul_one]
  change c • MonoidAlgebra.single (1 : P) (1 : R) = MonoidAlgebra.single 1 c
  rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Helper: scalar multiplication by `c : R` commutes with `MonoidAlgebra.single g 1 • ·`. -/
lemma single_one_smul_scalar {M : Type*} [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R P) M] [IsScalarTower R (MonoidAlgebra R P) M]
    (g : P) (c : R) (m : M) :
    MonoidAlgebra.single g (1 : R) • (c • m) = c • (MonoidAlgebra.single g (1 : R) • m) := by
  rw [← algebraMap_smul (MonoidAlgebra R P) c m,
    ← algebraMap_smul (MonoidAlgebra R P) c (MonoidAlgebra.single g (1 : R) • m),
    ← mul_smul, ← mul_smul,
    algebraMap_monoidAlgebra_eq_single, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, mul_one, one_mul, one_mul, mul_one]

/-- Helper: `MonoidAlgebra.single g c • m = c • (MonoidAlgebra.single g 1 • m)`. -/
lemma single_smul_eq_scalar_smul {M : Type*} [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R P) M] [IsScalarTower R (MonoidAlgebra R P) M]
    (g : P) (c : R) (m : M) :
    MonoidAlgebra.single g c • m = c • (MonoidAlgebra.single g (1 : R) • m) := by
  rw [← algebraMap_smul (MonoidAlgebra R P) c, ← mul_smul,
    algebraMap_monoidAlgebra_eq_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]

/-- The `R`-linear action of `g : P` on a `MonoidAlgebra R P`-module `M`. -/
def groupActionLin {M : Type*} [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R P) M] [IsScalarTower R (MonoidAlgebra R P) M]
    (g : P) : M →ₗ[R] M where
  toFun m := MonoidAlgebra.single g (1 : R) • m
  map_add' _ _ := smul_add _ _ _
  map_smul' c m := single_one_smul_scalar g c m

/-- Exact-sequence transfer: if `π : M →ₗ[R[P]] Q` is surjective with kernel `ϖ • ⊤` where
`ϖ : R` is `M`-regular, then `H¹(P, M) = 0` and `H²(P, M) = 0` imply `H¹(P, Q) = 0`. -/
theorem h1Vanishes_of_surjective_ker_smul {M Q : Type*} [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R P) M] [IsScalarTower R (MonoidAlgebra R P) M]
    [AddCommGroup Q] [Module (MonoidAlgebra R P) Q]
    (π : M →ₗ[MonoidAlgebra R P] Q) (hπ : Function.Surjective π)
    (ϖ : R) (hϖ : ∀ m : M, ϖ • m = 0 → m = 0)
    (hker : ∀ m : M, π m = 0 ↔ ∃ m' : M, ϖ • m' = m)
    (h1 : H1Vanishes R P M) (h2 : H2Vanishes R P M) :
    H1Vanishes R P Q := by
  intro zQ hzQ
  choose z hz using fun g : P ↦ hπ (zQ g)
  have hdiff_ker (g h : P) :
      π (MonoidAlgebra.single g (1 : R) • z h - z (g * h) + z g) = 0 := by
    rw [map_add, map_sub, map_smul, hz, hz, hz, hzQ g h]
    abel
  choose f hf using fun p : P × P ↦ (hker _).1 (hdiff_ker p.1 p.2)
  have hf_cocycle : ∀ g h k : P,
      MonoidAlgebra.single g (1 : R) • f (h, k) - f (g * h, k) + f (g, h * k) - f (g, h) = 0 := by
    intro g h k
    apply hϖ
    rw [smul_sub, smul_add, smul_sub, ← single_one_smul_scalar, hf (h, k), hf (g * h, k),
      hf (g, h * k), hf (g, h), smul_add, smul_sub, single_one_smul_single_one, mul_assoc]
    abel
  obtain ⟨c, hc⟩ := h2 f hf_cocycle
  let z' : P → M := fun g ↦ z g - ϖ • c g
  have hz'_cocycle : ∀ g h : P,
      z' (g * h) = z' g + MonoidAlgebra.single g (1 : R) • z' h := by
    intro g h
    have hstep : MonoidAlgebra.single g (1 : R) • z h - z (g * h) + z g =
        MonoidAlgebra.single g (1 : R) • (ϖ • c h) - ϖ • c (g * h) + ϖ • c g := by
      rw [← hf (g, h), hc g h, smul_add, smul_sub, ← single_one_smul_scalar]
    dsimp only [z']
    rw [smul_sub]
    have h0 := sub_eq_zero.2 hstep
    calc z (g * h) - ϖ • c (g * h)
        = (z g - ϖ • c g) + (MonoidAlgebra.single g (1 : R) • z h -
            MonoidAlgebra.single g (1 : R) • (ϖ • c h)) -
          ((MonoidAlgebra.single g (1 : R) • z h - z (g * h) + z g) -
            (MonoidAlgebra.single g (1 : R) • (ϖ • c h) - ϖ • c (g * h) + ϖ • c g)) := by abel
      _ = (z g - ϖ • c g) + (MonoidAlgebra.single g (1 : R) • z h -
            MonoidAlgebra.single g (1 : R) • (ϖ • c h)) := by rw [h0, sub_zero]
  obtain ⟨m, hm⟩ := h1 z' hz'_cocycle
  refine ⟨π m, fun g ↦ ?_⟩
  have hπc : π (ϖ • c g) = 0 := (hker _).2 ⟨c g, rfl⟩
  have hπz' : π (z' g) = zQ g := by
    dsimp only [z']
    rw [map_sub, hπc, sub_zero, hz g]
  rw [← hπz', hm g, map_sub, map_smul]

end Cocycles

/-! ### Fixed-point theorem for arbitrary finite `p`-groups in characteristic `p` -/

section PGroupFixedPoint

/-- In characteristic `p`, if `z : P` satisfies `z ^ p = 1`, then `(single z 1 - 1) ^ p = 0` in
`MonoidAlgebra k P`. -/
lemma single_sub_one_pow_eq_zero {k P : Type*} [Field k] [Group P] {p : ℕ} [Fact p.Prime]
    [CharP k p] {z : P} (hz : z ^ p = 1) :
    (MonoidAlgebra.single z (1 : k) - 1 : MonoidAlgebra k P) ^ p = 0 := by
  let a : MonoidAlgebra k P := MonoidAlgebra.single z (1 : k)
  have hpow : a ^ p = 1 := by
    change (MonoidAlgebra.single z (1 : k)) ^ p = 1
    rw [MonoidAlgebra.single_pow, hz, one_pow]
    rfl
  let ev : Polynomial k →ₐ[k] MonoidAlgebra k P := Polynomial.aeval a
  have hpoly : (Polynomial.X - 1 : Polynomial k) ^ p = Polynomial.X ^ p - 1 := by
    rw [sub_pow_char, one_pow]
  have hev := congrArg ev hpoly
  simp only [ev, map_pow, map_sub, map_one, Polynomial.aeval_X] at hev
  rw [hev, hpow, sub_self]

/-- **Fixed-point theorem for finite `p`-groups in characteristic `p`:** every nonzero
`k[P]`-module over a field `k` of characteristic `p` has a nonzero `P`-invariant vector. Works
for arbitrary finite `p`-groups `P` (abelian or non-abelian, cyclic or non-cyclic). -/
theorem exists_fixed_ne_zero_of_isPGroup {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ∀ {n : ℕ} {P : Type*} [Group P] [Fintype P],
      Fintype.card P = n → IsPGroup p P →
      ∀ {V : Type*} [AddCommGroup V] [Module (MonoidAlgebra k P) V] {v₀ : V}, v₀ ≠ 0 →
        ∃ v : V, v ≠ 0 ∧ ∀ g : P, MonoidAlgebra.single g (1 : k) • v = v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P _ _ hcard hP V _ _ v₀ hv₀
    by_cases h1 : n ≤ 1
    · have hsub : Subsingleton P := Fintype.card_le_one_iff_subsingleton.1 (hcard.le.trans h1)
      refine ⟨v₀, hv₀, fun g ↦ ?_⟩
      rw [Subsingleton.elim g 1]
      exact one_smul (MonoidAlgebra k P) v₀
    · have hlt : 1 < Fintype.card P := by omega
      have hnt : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.1 hlt
      have hcenter_nt : Nontrivial (Subgroup.center P) := hP.center_nontrivial
      have hcenter_p : IsPGroup p (Subgroup.center P) := hP.to_subgroup (Subgroup.center P)
      classical
      obtain ⟨z₀, hz₀_ne⟩ := exists_ne (1 : Subgroup.center P)
      have hz₀_ex : ∃ e : ℕ, z₀ ^ (p ^ e) = 1 := hcenter_p z₀
      let e := Nat.find hz₀_ex
      have he_spec : z₀ ^ (p ^ e) = 1 := Nat.find_spec hz₀_ex
      have he_pos : 0 < e := by
        by_contra h0
        have he0 : e = 0 := Nat.eq_zero_of_not_pos h0
        rw [he0, pow_zero, pow_one] at he_spec
        exact hz₀_ne he_spec
      let z : Subgroup.center P := z₀ ^ (p ^ (e - 1))
      have hz_ne_sub : z ≠ 1 := Nat.find_min hz₀_ex (Nat.sub_lt he_pos Nat.one_pos)
      have hz_ne : (z : P) ≠ 1 := fun h ↦ hz_ne_sub (Subtype.ext h)
      have hz_pow : (z : P) ^ p = 1 := by
        have h : z ^ p = 1 := by
          dsimp only [z]
          rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel he_pos]
          exact he_spec
        exact congrArg Subtype.val h
      -- Find a nonzero vector fixed by `z`.
      let T : MonoidAlgebra k P := MonoidAlgebra.single (z : P) (1 : k) - 1
      have hTp : T ^ p • v₀ = 0 := by
        rw [single_sub_one_pow_eq_zero hz_pow, zero_smul]
      have hex : ∃ m : ℕ, T ^ m • v₀ = 0 := ⟨p, hTp⟩
      let m := Nat.find hex
      have hm_zero : T ^ m • v₀ = 0 := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, pow_zero, one_smul] at hm_zero
        exact hv₀ hm_zero
      let w : V := T ^ (m - 1) • v₀
      have hw_ne : w ≠ 0 := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
      have hw_fix : MonoidAlgebra.single (z : P) (1 : k) • w = w := by
        have hTw : T • w = 0 := by
          dsimp only [w]
          rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hm_pos]
          exact hm_zero
        have hsub : MonoidAlgebra.single (z : P) (1 : k) • w - w = 0 := by
          simpa [T, sub_smul, one_smul] using hTw
        exact sub_eq_zero.1 hsub
      -- Pass to `W = V^⟨z⟩` with action of `Q = P ⧸ Subgroup.zpowers z.1`.
      let Z : Subgroup P := Subgroup.zpowers (z : P)
      have hZ_normal : Z.Normal :=
        Subgroup.normal_of_le_center (Subgroup.zpowers_le.2 z.2)
      let W : AddSubgroup V :=
        { carrier := {v : V | ∀ g ∈ Z, MonoidAlgebra.single g (1 : k) • v = v}
          zero_mem' := fun _ _ ↦ smul_zero _
          add_mem' := fun hx hy g hg ↦ by rw [smul_add, hx g hg, hy g hg]
          neg_mem' := fun hx g hg ↦ by rw [smul_neg, hx g hg] }
      have hw_mem : w ∈ W := by
        rintro _ ⟨r, rfl⟩
        have hz_act (k' : ℕ) : MonoidAlgebra.single ((z : P) ^ k') (1 : k) • w = w := by
          induction k' with
          | zero => rw [pow_zero]; exact one_smul (MonoidAlgebra k P) w
          | succ k' ihk =>
            rw [pow_succ', ← single_one_smul_single_one, ihk, hw_fix]
        have hz_inv : MonoidAlgebra.single (z : P)⁻¹ (1 : k) • w = w := by
          have h := congrArg (MonoidAlgebra.single (z : P)⁻¹ (1 : k) • ·) hw_fix
          rw [single_one_smul_single_one, inv_mul_cancel] at h
          exact (one_smul (MonoidAlgebra k P) w).symm.trans h |>.symm
        have hz_zpow (r : ℤ) : MonoidAlgebra.single ((z : P) ^ r) (1 : k) • w = w := by
          cases r with
          | ofNat k' => simpa using hz_act k'
          | negSucc k' =>
            rw [zpow_negSucc, ← inv_pow]
            induction k' with
            | zero => simpa using hz_inv
            | succ k' ihk =>
              rw [pow_succ', ← single_one_smul_single_one, ihk, hz_inv]
        exact hz_zpow r
      have hW_stable (g : P) {v : V} (hv : v ∈ W) : MonoidAlgebra.single g (1 : k) • v ∈ W := by
        intro u hu
        have hcomm : u * g = g * u := by
          obtain ⟨r, rfl⟩ := hu
          exact (Subgroup.mem_center_iff.1 (Subgroup.zpowers_le.2 z.2 ⟨r, rfl⟩) g).symm
        rw [single_one_smul_single_one, hcomm, ← single_one_smul_single_one, hv u hu]
      let Q := P ⧸ Z
      let modW_k : Module k W :=
        { smul := fun c v ↦ ⟨MonoidAlgebra.single (1 : P) c • v.1, fun u hu ↦ by
            rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
            have h1 : MonoidAlgebra.single u c = MonoidAlgebra.single (1 : P) c *
                MonoidAlgebra.single u (1 : k) := by
              rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
            rw [h1, mul_smul, v.2 u hu]⟩
          one_smul := fun v ↦ Subtype.ext (one_smul (MonoidAlgebra k P) v.1)
          mul_smul := fun c d v ↦ Subtype.ext (by
            change MonoidAlgebra.single 1 (c * d) • v.1 =
              MonoidAlgebra.single 1 c • (MonoidAlgebra.single 1 d • v.1)
            rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul])
          smul_zero := fun c ↦ Subtype.ext (smul_zero _)
          smul_add := fun c x y ↦ Subtype.ext (smul_add _ _ _)
          add_smul := fun c d v ↦ Subtype.ext (by
            change MonoidAlgebra.single 1 (c + d) • v.1 =
              MonoidAlgebra.single 1 c • v.1 + MonoidAlgebra.single 1 d • v.1
            rw [MonoidAlgebra.single_add, add_smul])
          zero_smul := fun v ↦ Subtype.ext (by
            change MonoidAlgebra.single (1 : P) (0 : k) • v.1 = 0
            rw [MonoidAlgebra.single_zero, zero_smul]) }
      let _ : Module k W := modW_k
      let actP_hom : P →* Module.End k W :=
        { toFun := fun g ↦
            { toFun := fun v ↦ ⟨MonoidAlgebra.single g (1 : k) • v.1, hW_stable g v.2⟩
              map_add' := fun x y ↦ Subtype.ext (smul_add _ _ _)
              map_smul' := fun c v ↦ Subtype.ext (by
                change MonoidAlgebra.single g (1 : k) • (MonoidAlgebra.single (1 : P) c • v.1) =
                  MonoidAlgebra.single (1 : P) c • (MonoidAlgebra.single g (1 : k) • v.1)
                rw [← mul_smul, ← mul_smul, MonoidAlgebra.single_mul_single,
                  MonoidAlgebra.single_mul_single, mul_one, one_mul, one_mul, mul_one]) }
          map_one' := LinearMap.ext fun v ↦ Subtype.ext (one_smul (MonoidAlgebra k P) v.1)
          map_mul' := fun g h ↦ LinearMap.ext fun v ↦
            Subtype.ext (single_one_smul_single_one g h v.1).symm }
      let actQ_hom : Q →* Module.End k W :=
        QuotientGroup.lift Z actP_hom (fun g hg ↦ LinearMap.ext fun v ↦ Subtype.ext (v.2 g hg))
      let ρQ : MonoidAlgebra k Q →+* Module.End k W :=
        MonoidAlgebra.liftNCRingHom (algebraMap k (Module.End k W)) actQ_hom
          (fun c q ↦ LinearMap.ext fun v ↦ by
            obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
            apply Subtype.ext
            change MonoidAlgebra.single (1 : P) c • (MonoidAlgebra.single g (1 : k) • v.1) =
              MonoidAlgebra.single g (1 : k) • (MonoidAlgebra.single (1 : P) c • v.1)
            rw [← mul_smul, ← mul_smul, MonoidAlgebra.single_mul_single,
              MonoidAlgebra.single_mul_single, mul_one, one_mul, one_mul, mul_one])
      let _ : Module (MonoidAlgebra k Q) W := Module.compHom W ρQ
      have hQ_lt : Fintype.card Q < n := by
        have hmul : Fintype.card Q * Fintype.card Z = Fintype.card P := by
          simpa [Q] using (Subgroup.card_eq_card_quotient_mul_card_subgroup Z).symm
        have hZ_gt : 1 < Fintype.card Z :=
          Fintype.one_lt_card_iff_nontrivial.2 ⟨⟨⟨(z : P), Subgroup.mem_zpowers _⟩, ⟨1, Z.one_mem⟩,
            fun h ↦ hz_ne (congrArg Subtype.val h)⟩⟩
        have hQ_pos : 0 < Fintype.card Q := Fintype.card_pos
        rw [← hcard, ← hmul]
        exact lt_mul_of_one_lt_right hQ_pos hZ_gt
      have hQ_p : IsPGroup p Q := hP.to_quotient Z
      have hw_W_ne : (⟨w, hw_mem⟩ : W) ≠ 0 := fun h ↦ hw_ne (congrArg Subtype.val h)
      obtain ⟨⟨v, hvW⟩, hv_ne, hv_fix⟩ := ih (Fintype.card Q) hQ_lt rfl hQ_p hw_W_ne
      refine ⟨v, fun h ↦ hv_ne (Subtype.ext h), fun g ↦ ?_⟩
      have hq := congrArg Subtype.val (hv_fix (QuotientGroup.mk g))
      change (MonoidAlgebra.liftNC (algebraMap k (Module.End k W)).toAddMonoidHom actQ_hom
        (MonoidAlgebra.single (QuotientGroup.mk g) (1 : k)) ⟨v, hvW⟩).1 = v at hq
      rw [MonoidAlgebra.liftNC_single] at hq
      change ((algebraMap k (Module.End k W) 1 * actQ_hom (QuotientGroup.mk g)) ⟨v, hvW⟩).1 = v at hq
      rw [map_one, one_mul] at hq
      exact hq

/-- An orbit indexed by a finite `p`-group in characteristic `p` is linearly
independent if its full orbit sum is nonzero. Each left translation of the
index need only be induced by some linear endomorphism of the ambient space. -/
theorem linearIndependent_of_permuted_orbit_sum_ne_zero
    {k P V : Type*} [Field k] [Group P] [Fintype P] [AddCommGroup V] [Module k V]
    {p : ℕ} [Fact p.Prime] [CharP k p] (hP : IsPGroup p P) (b : P → V)
    (shift : P → Module.End k V) (perm : ∀ h g, shift h (b g) = b (h * g))
    (nonzero : ∑ g, b g ≠ 0) : LinearIndependent k b := by
  classical
  let ev (c : MonoidAlgebra k P) := ∑ g, c.coeff g • b g
  have add (c d) : ev (c + d) = ev c + ev d := by simp [ev, add_smul, Finset.sum_add_distrib]
  have translate (h : P) (a : k) (c : MonoidAlgebra k P) :
      ev (MonoidAlgebra.single h a * c) = a • shift h (ev c) := by
    simp only [ev, map_sum, Finset.smul_sum, map_smul, perm, smul_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft h).symm _ _ fun g ↦ ?_
    simp
  let K : Submodule (MonoidAlgebra k P) (MonoidAlgebra k P) :=
    { carrier := {c | ev c = 0}
      zero_mem' := by simp [ev]
      add_mem' := fun {c d} hc hd ↦ (add c d).trans (by rw [hc, hd, add_zero])
      smul_mem' := by
        intro r c hc
        change ev c = 0 at hc
        change ev (r * c) = 0
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp [ev]
        | add r s hr hs => rw [add_mul, add, hr, hs, add_zero]
        | single h a => rw [translate, hc, map_zero, smul_zero] }
  refine Fintype.linearIndependent_iff.mpr fun c hc g ↦ ?_
  let d : MonoidAlgebra k P := ⟨Finsupp.equivFunOnFinite.symm c⟩
  have hd : d ∈ K := hc
  by_contra hg
  have dn : (⟨d, hd⟩ : K) ≠ 0 := fun eq ↦ hg (congrArg (fun w : K ↦ w.val.coeff g) eq)
  obtain ⟨⟨w, hw⟩, wn, fixed⟩ := exists_fixed_ne_zero_of_isPGroup (k := k) (P := P) rfl hP dn
  have constant (h : P) : w.coeff 1 = w.coeff h := by
    have he := congrArg (fun t : K ↦ t.val.coeff h) (fixed h)
    change (MonoidAlgebra.single h (1 : k) * w).coeff h = w.coeff h at he
    simpa using he
  have kill : w.coeff 1 • ∑ h, b h = 0 := by
    rw [Finset.smul_sum]
    exact (Finset.sum_congr rfl fun h _ ↦ congrArg (· • b h) (constant h)).trans hw
  have zero := (smul_eq_zero.mp kill).resolve_right nonzero
  exact wn (Subtype.ext (MonoidAlgebra.ext (Finsupp.ext fun h ↦ (constant h).symm.trans zero)))

end PGroupFixedPoint

/-! ### Nakayama–Tate over a field of characteristic `p` -/

section FieldNakayamaTate

variable {k P : Type*} [Field k] [Group P] [Fintype P] [DecidableEq P]
  {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **Nakayama–Tate over a field of characteristic `p` (Serre, *Local Fields*, IX §5, Thm. 5):**
for ANY finite `p`-group `P` and ANY finite-dimensional `k[P]`-module `A` with `H¹(P, A) = 0`,
`A` is free over `k[P]` of rank `dim_k (A^P)`. -/
theorem exists_linearEquiv_free_of_h1Vanishes (hP : IsPGroup p P)
    {A : Type*} [AddCommGroup A] [Module k A] [Module (MonoidAlgebra k P) A]
    [IsScalarTower k (MonoidAlgebra k P) A] [Module.Finite k A]
    (hH1 : H1Vanishes k P A) :
    ∃ s : ℕ, Nonempty (A ≃ₗ[MonoidAlgebra k P] (Fin s → MonoidAlgebra k P)) := by
  let A_inv : Submodule k A :=
    { carrier := {a : A | ∀ g : P, MonoidAlgebra.single g (1 : k) • a = a}
      zero_mem' := fun _ ↦ smul_zero _
      add_mem' := fun ha hb g ↦ by rw [smul_add, ha g, hb g]
      smul_mem' := fun c a ha g ↦ by
        rw [single_one_smul_scalar, ha g] }
  let b := Module.finBasis k A_inv
  let s := Module.finrank k A_inv
  -- Extend `b.equivFun : A_inv ≃ₗ[k] (Fin s → k)` to `lam : A →ₗ[k] (Fin s → k)`.
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl A_inv
  let eCompl : (A_inv × C) ≃ₗ[k] A := Submodule.prodEquivOfIsCompl A_inv C hC
  let proj : A →ₗ[k] A_inv := (LinearMap.fst k A_inv C).comp eCompl.symm.toLinearMap
  let lam : A →ₗ[k] (Fin s → k) := b.equivFun.toLinearMap.comp proj
  have hlam_inv (x : A_inv) : lam x.1 = b.equivFun x := by
    have hpx : proj x.1 = x := by
      have hx : x.1 = eCompl (x, 0) := (add_zero x.1).symm
      rw [hx]
      exact congrArg Prod.fst (eCompl.symm_apply_apply (x, 0))
    change b.equivFun (proj x.1) = b.equivFun x
    rw [hpx]
  -- Coinduced `k[P]`-linear map `ι : A →ₗ[k[P]] (Fin s → k[P])`.
  let ι_fun : A → (Fin s → MonoidAlgebra k P) := fun a i ↦
    ∑ g : P, MonoidAlgebra.single g (lam (MonoidAlgebra.single g⁻¹ (1 : k) • a) i)
  have hι_single (h : P) (c : k) (a : A) :
      ι_fun (MonoidAlgebra.single h c • a) = MonoidAlgebra.single h c • ι_fun a := by
    funext i
    dsimp only [ι_fun, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    have hreidx : ∑ g : P, MonoidAlgebra.single g
        (lam (MonoidAlgebra.single g⁻¹ (1 : k) • (MonoidAlgebra.single h c • a)) i) =
        ∑ u : P, MonoidAlgebra.single (h * u)
          (lam (MonoidAlgebra.single (h * u)⁻¹ (1 : k) • (MonoidAlgebra.single h c • a)) i) :=
      (Equiv.sum_comp (Equiv.mulLeft h) _).symm
    rw [hreidx]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, ← mul_smul, MonoidAlgebra.single_mul_single,
      mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, one_mul,
      single_smul_eq_scalar_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  let ι : A →ₗ[MonoidAlgebra k P] (Fin s → MonoidAlgebra k P) :=
    { toFun := ι_fun
      map_add' := fun a₁ a₂ ↦ funext fun i ↦ by
        dsimp only [ι_fun, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [smul_add, map_add, Pi.add_apply, MonoidAlgebra.single_add]
      map_smul' := fun r a ↦ by
        induction r using MonoidAlgebra.induction_linear with
        | zero =>
          funext i
          simp [ι_fun]
        | add r₁ r₂ hr₁ hr₂ =>
          have hadd : ι_fun (r₁ • a + r₂ • a) = ι_fun (r₁ • a) + ι_fun (r₂ • a) := by
            funext j
            dsimp only [ι_fun, Pi.add_apply]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [smul_add, map_add, Pi.add_apply, MonoidAlgebra.single_add]
          simp only [RingHom.id_apply] at hr₁ hr₂ ⊢
          rw [add_smul, hadd, hr₁, hr₂, add_smul]
        | single h c =>
          exact hι_single h c a }
  -- Step 1: `ι` is injective (any nonzero kernel element gives a nonzero `P`-fixed kernel element).
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    by_contra ha_ne
    obtain ⟨⟨a₀, ha₀_ker⟩, ha₀_ne, ha₀_fix⟩ :=
      exists_fixed_ne_zero_of_isPGroup (k := k) (p := p) (P := P) rfl hP (V := LinearMap.ker ι)
        (v₀ := ⟨a, ha⟩) (fun h ↦ ha_ne (congrArg Subtype.val h))
    have ha₀_inv : a₀ ∈ A_inv := fun g ↦ congrArg Subtype.val (ha₀_fix g)
    have hcoeff (i : Fin s) : b.equivFun ⟨a₀, ha₀_inv⟩ i = 0 := by
      have h1 : (ι a₀ i).coeff (1 : P) = 0 := by
        rw [LinearMap.mem_ker.1 ha₀_ker]
        simp
      have h2 : (ι a₀ i).coeff (1 : P) = lam a₀ i := by
        change (∑ g : P, MonoidAlgebra.single g (lam (MonoidAlgebra.single g⁻¹ (1 : k) • a₀) i)).coeff
          (1 : P) = lam a₀ i
        rw [MonoidAlgebra.coeff_sum]
        change (Finsupp.applyAddHom (1 : P)) _ = _
        rw [map_sum, Finset.sum_eq_single (1 : P)]
        · rw [inv_one, show MonoidAlgebra.single (1 : P) (1 : k) = 1 from rfl, one_smul]
          exact Finsupp.single_eq_same
        · intro g _ hg
          exact Finsupp.single_eq_of_ne hg.symm
        · intro h1m
          exact absurd (Finset.mem_univ (1 : P)) h1m
      rw [← hlam_inv ⟨a₀, ha₀_inv⟩, ← h2, h1]
    have ha₀_zero : (⟨a₀, ha₀_inv⟩ : A_inv) = 0 :=
      b.equivFun.injective (by rw [map_zero]; exact funext hcoeff)
    have ha0 : a₀ = 0 := congrArg Subtype.val ha₀_zero
    exact ha₀_ne (Subtype.ext ha0)
  -- Step 2: `ι` maps `A_inv` surjectively onto `(Fin s → k[P])^P`.
  have hcoeff_single_mul (g h : P) (x : MonoidAlgebra k P) :
      (MonoidAlgebra.single g (1 : k) * x).coeff h = x.coeff (g⁻¹ * h) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp [mul_add, MonoidAlgebra.coeff_add, h₁, h₂]
    | single u c =>
      rw [MonoidAlgebra.single_mul_single, one_mul]
      change Finsupp.single (g * u) c h = Finsupp.single u c (g⁻¹ * h)
      simp only [Finsupp.single_apply, eq_inv_mul_iff_mul_eq]
  have hι_inv_surj : ∀ w : Fin s → MonoidAlgebra k P,
      (∀ g : P, MonoidAlgebra.single g (1 : k) • w = w) →
      ∃ a₀ : A, ι a₀ = w := by
    intro w hw
    let a₀ : A_inv := b.equivFun.symm (fun i ↦ (w i).coeff (1 : P))
    refine ⟨a₀.1, funext fun i ↦ ?_⟩
    apply MonoidAlgebra.ext
    ext g
    have h1 : (ι a₀.1 i).coeff g = (w i).coeff (1 : P) := by
      change (∑ u : P, MonoidAlgebra.single u (lam (MonoidAlgebra.single u⁻¹ (1 : k) • a₀.1) i)).coeff g = _
      rw [MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom g) _ = _
      rw [map_sum, Finset.sum_eq_single g]
      · change (MonoidAlgebra.single g (lam (MonoidAlgebra.single g⁻¹ (1 : k) • a₀.1) i)).coeff g = _
        have hsing : (MonoidAlgebra.single g (lam (MonoidAlgebra.single g⁻¹ (1 : k) • a₀.1) i)).coeff g =
            lam (MonoidAlgebra.single g⁻¹ (1 : k) • a₀.1) i := Finsupp.single_eq_same
        rw [hsing, a₀.2 g⁻¹, hlam_inv a₀, LinearEquiv.apply_symm_apply]
      · intro u _ hug
        exact Finsupp.single_eq_of_ne hug.symm
      · intro hgm
        exact absurd (Finset.mem_univ g) hgm
    have h2 : (w i).coeff g = (w i).coeff (1 : P) := by
      have hwg := congrArg (fun f : Fin s → MonoidAlgebra k P ↦ (f i).coeff (1 : P)) (hw g⁻¹)
      change (MonoidAlgebra.single g⁻¹ (1 : k) * w i).coeff (1 : P) = (w i).coeff (1 : P) at hwg
      rw [hcoeff_single_mul, inv_inv, mul_one] at hwg
      exact hwg
    rw [h1, h2]
  -- Step 3: `ι` is surjective by `H¹(P, A) = 0` and the fixed-point theorem on `coker ι`.
  have hι_surj : Function.Surjective ι := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hq_nt : Nontrivial ((Fin s → MonoidAlgebra k P) ⧸ LinearMap.range ι) :=
      Submodule.Quotient.nontrivial_iff.2 hne
    obtain ⟨q₀, hq₀_ne⟩ := exists_ne (0 : (Fin s → MonoidAlgebra k P) ⧸ LinearMap.range ι)
    obtain ⟨q, hq_ne, hq_fix⟩ :=
      exists_fixed_ne_zero_of_isPGroup (k := k) (p := p) (P := P) rfl hP hq₀_ne
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hw_diff (g : P) : MonoidAlgebra.single g (1 : k) • w - w ∈ LinearMap.range ι := by
      have h1 := hq_fix g
      change Submodule.Quotient.mk (MonoidAlgebra.single g (1 : k) • w) = Submodule.Quotient.mk w at h1
      exact (Submodule.Quotient.eq _).1 h1
    choose z hz using hw_diff
    have hz_cocycle : ∀ g h : P, z (g * h) = z g + MonoidAlgebra.single g (1 : k) • z h := by
      intro g h
      apply hι_inj
      rw [map_add, map_smul, hz, hz, hz, smul_sub, single_one_smul_single_one]
      abel
    obtain ⟨a, ha⟩ := hH1 z hz_cocycle
    have hw_fix : ∀ g : P, MonoidAlgebra.single g (1 : k) • (w - ι a) = w - ι a := by
      intro g
      rw [smul_sub]
      have hzg : ι (z g) = MonoidAlgebra.single g (1 : k) • ι a - ι a := by
        rw [ha g, map_sub, map_smul]
      rw [hz g] at hzg
      have h0 := sub_eq_zero.2 hzg
      calc MonoidAlgebra.single g (1 : k) • w - MonoidAlgebra.single g (1 : k) • ι a
          = (w - ι a) + ((MonoidAlgebra.single g (1 : k) • w - w) -
              (MonoidAlgebra.single g (1 : k) • ι a - ι a)) := by abel
        _ = w - ι a := by rw [h0, add_zero]
    obtain ⟨a₀, ha₀⟩ := hι_inv_surj (w - ι a) hw_fix
    have hw_mem : w ∈ LinearMap.range ι :=
      ⟨a + a₀, by rw [map_add, ha₀]; abel⟩
    exact hq_ne ((Submodule.Quotient.mk_eq_zero _).2 hw_mem)
  exact ⟨s, ⟨LinearEquiv.ofBijective ι ⟨hι_inj, hι_surj⟩⟩⟩

end FieldNakayamaTate

/-! ### Lifting from the residue field to a local domain `O` -/

section LocalDomainLift

variable {O P : Type*} [CommRing O] [IsLocalRing O]
  [Group P] [Fintype P] [DecidableEq P]
  {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]

/-- The canonical `ResidueField O`-module structure on `M ⧸ maximalIdeal O • ⊤`. -/
@[instance_reducible]
def residueFieldModuleQuotient {M : Type*} [AddCommGroup M] [Module O M] :
    Module (IsLocalRing.ResidueField O)
      (M ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M)) :=
  Module.compHom _
    (Ideal.Quotient.lift (IsLocalRing.maximalIdeal O)
      (algebraMap O (Module.End O (M ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M))))
      fun r hr ↦ LinearMap.ext fun x ↦ by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (r • m) = 0
        exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hr Submodule.mem_top))

/-- The `R`-rank of `Fin s → MonoidAlgebra R P` is `s * Fintype.card P`. -/
lemma finrank_fun_monoidAlgebra {R P : Type*} [CommRing R] [StrongRankCondition R]
    [Fintype P] [DecidableEq P] (s : ℕ) :
    Module.finrank R (Fin s → MonoidAlgebra R P) = s * Fintype.card P := by
  let bR : Module.Basis (Fin s × P) R (Fin s → MonoidAlgebra R P) :=
    Module.Basis.ofEquivFun
      { toFun := fun v ip ↦ (v ip.1).coeff ip.2
        invFun := fun f i ↦ ∑ g : P, MonoidAlgebra.single g (f (i, g))
        left_inv := fun v ↦ funext fun i ↦ MonoidAlgebra.ext <| Finsupp.ext fun g ↦ by
          rw [MonoidAlgebra.coeff_sum]
          change (Finsupp.applyAddHom g) _ = _
          rw [map_sum, Finset.sum_eq_single g]
          · exact Finsupp.single_eq_same
          · intro u _ hug; exact Finsupp.single_eq_of_ne hug.symm
          · intro hgm; exact absurd (Finset.mem_univ g) hgm
        right_inv := fun f ↦ funext fun ⟨i, g⟩ ↦ by
          dsimp only
          rw [MonoidAlgebra.coeff_sum]
          change (Finsupp.applyAddHom g) _ = _
          rw [map_sum, Finset.sum_eq_single g]
          · exact Finsupp.single_eq_same
          · intro u _ hug; exact Finsupp.single_eq_of_ne hug.symm
          · intro hgm; exact absurd (Finset.mem_univ g) hgm
        map_add' := fun u v ↦ funext fun ⟨i, g⟩ ↦ by
          simp [MonoidAlgebra.coeff_add]
        map_smul' := fun c v ↦ funext fun ⟨i, g⟩ ↦ by
          simp [MonoidAlgebra.coeff_smul] }
  rw [Module.finrank_eq_card_basis bR, Fintype.card_prod, Fintype.card_fin]

/-- For a finite free `O`-module `M` over a local ring `O`, the `k`-dimension of
`M ⧸ maximalIdeal O • ⊤` equals `Module.finrank O M`. -/
lemma finrank_quotient_maximalIdeal_eq {M : Type*} [AddCommGroup M] [Module O M]
    [Module.Free O M] [Module.Finite O M] :
    @Module.finrank (IsLocalRing.ResidueField O)
      (M ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M)) _ _
      (residueFieldModuleQuotient (O := O) (M := M)) = Module.finrank O M := by
  let _ : Module (IsLocalRing.ResidueField O)
      (M ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M)) :=
    residueFieldModuleQuotient (O := O) (M := M)
  let k := IsLocalRing.ResidueField O
  let 𝔪 := IsLocalRing.maximalIdeal O
  let b := Module.Free.chooseBasis O M
  let d := Fintype.card (Module.Free.ChooseBasisIndex O M)
  have hd : Module.finrank O M = d := Module.finrank_eq_card_basis b
  let e1 : M ≃ₗ[O] (Module.Free.ChooseBasisIndex O M → O) :=
    b.repr.trans (Finsupp.linearEquivFunOnFinite O O _)
  let qO : O →+* k := IsLocalRing.residue O
  let ψ : M →ₗ[O] (Module.Free.ChooseBasisIndex O M → k) :=
    { toFun := fun m i ↦ qO (e1 m i)
      map_add' := fun x y ↦ funext fun i ↦ by simp [map_add]
      map_smul' := fun c x ↦ funext fun i ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
        rfl }
  have hψ_surj : Function.Surjective ψ := by
    intro v
    choose a ha using fun i ↦ IsLocalRing.residue_surjective (v i)
    refine ⟨e1.symm a, funext fun i ↦ ?_⟩
    change qO (e1 (e1.symm a) i) = v i
    rw [e1.apply_symm_apply]
    exact ha i
  have hψ_ker : LinearMap.ker ψ = (𝔪 • ⊤ : Submodule O M) := by
    ext m
    rw [LinearMap.mem_ker]
    constructor
    · intro hm
      have hmem : ∀ i, e1 m i ∈ 𝔪 := fun i ↦
        (IsLocalRing.residue_eq_zero_iff _).1 (congrFun hm i)
      have hrepr : m = ∑ i, (e1 m i) • b i := (b.sum_repr m).symm
      rw [hrepr]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hmem i) Submodule.mem_top
    · intro hm
      exact Submodule.smul_induction_on hm
        (fun r hr x _ ↦ funext fun i ↦ by
          change qO (e1 (r • x) i) = 0
          rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul,
            (IsLocalRing.residue_eq_zero_iff r).2 hr, zero_mul])
        (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero])
  let e_quot : (M ⧸ (𝔪 • ⊤ : Submodule O M)) ≃ₗ[O] (Module.Free.ChooseBasisIndex O M → k) :=
    (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)
  let e_k : (M ⧸ (𝔪 • ⊤ : Submodule O M)) ≃ₗ[k] (Module.Free.ChooseBasisIndex O M → k) :=
    { toFun := e_quot
      invFun := e_quot.symm
      left_inv := e_quot.left_inv
      right_inv := e_quot.right_inv
      map_add' := e_quot.map_add'
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        change e_quot (r • x) = r • e_quot x
        exact e_quot.map_smul r x }
  rw [hd, LinearEquiv.finrank_eq e_k,
    Module.finrank_eq_card_basis (Pi.basisFun k (Module.Free.ChooseBasisIndex O M))]

omit [Fintype P] [DecidableEq P] in
/-- Stability of `maximalIdeal O • ⊤` under the action of `g : P`. -/
lemma maximalIdeal_smul_top_stable {M : Type*} [AddCommGroup M] [Module O M]
    [Module (MonoidAlgebra O P) M] [IsScalarTower O (MonoidAlgebra O P) M] (g : P) :
    (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M) ≤
      (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M).comap (groupActionLin (R := O) g) := by
  intro m hm
  rw [Submodule.mem_comap]
  exact Submodule.smul_induction_on hm
    (fun r hr x _ ↦ by
      change MonoidAlgebra.single g (1 : O) • (r • x) ∈ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M)
      rw [single_one_smul_scalar]
      exact Submodule.smul_mem_smul hr Submodule.mem_top)
    (fun x y hx hy ↦ by
      change MonoidAlgebra.single g (1 : O) • (x + y) ∈ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M)
      rw [smul_add]; exact add_mem hx hy)

/-- Induced action of `g : P` on `M ⧸ maximalIdeal O • ⊤`. -/
def quotientGroupAction {M : Type*} [AddCommGroup M] [Module O M]
    [Module (MonoidAlgebra O P) M] [IsScalarTower O (MonoidAlgebra O P) M] (g : P) :
    (M ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M)) →ₗ[O]
      (M ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M)) :=
  Submodule.mapQ _ _ (groupActionLin (R := O) g) (maximalIdeal_smul_top_stable g)

/-- **Nakayama–Tate lift to a local domain `O`:** for ANY finite `p`-group `P` (including
non-cyclic `2`-groups at `p = 2`) and any finite free `O`-module `M` with `O[P]`-action, if
`H¹(P, M ⧸ 𝔪 M) = 0` over the residue field `k`, then `M` is FREE over `O[P]`. -/
theorem exists_linearEquiv_free_of_h1Vanishes_mod_maximalIdeal (hP : IsPGroup p P)
    {M : Type*} [AddCommGroup M] [Module O M] [Module (MonoidAlgebra O P) M]
    [IsScalarTower O (MonoidAlgebra O P) M] [Module.Free O M] [Module.Finite O M]
    (hH1 : ∀ (z : P → M ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M)),
      (∀ g h : P, z (g * h) = z g + quotientGroupAction (O := O) g (z h)) →
      ∃ a : M ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M), ∀ g : P,
        z g = quotientGroupAction (O := O) g a - a) :
    ∃ s : ℕ, Nonempty ((Fin s → MonoidAlgebra O P) ≃ₗ[MonoidAlgebra O P] M) := by
  let k := IsLocalRing.ResidueField O
  let 𝔪 := IsLocalRing.maximalIdeal O
  let Q := M ⧸ (𝔪 • ⊤ : Submodule O M)
  let _ : Module k Q := residueFieldModuleQuotient (O := O) (M := M)
  have hsmul_res (r : O) (x : Q) : IsLocalRing.residue O r • x = r • x := rfl
  let actQ_k (g : P) : Q →ₗ[k] Q :=
    { toFun := quotientGroupAction (O := O) g
      map_add' := map_add _
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        change quotientGroupAction (O := O) g (r • x) = r • quotientGroupAction (O := O) g x
        exact map_smul _ r x }
  let actQ_hom : P →* Module.End k Q :=
    { toFun := actQ_k
      map_one' := LinearMap.ext fun x ↦ by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (MonoidAlgebra.single (1 : P) (1 : O) • m) =
          Submodule.Quotient.mk m
        rw [show MonoidAlgebra.single (1 : P) (1 : O) = 1 from rfl, one_smul]
      map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (MonoidAlgebra.single (g * h) (1 : O) • m) =
          Submodule.Quotient.mk (MonoidAlgebra.single g (1 : O) •
            (MonoidAlgebra.single h (1 : O) • m))
        rw [single_one_smul_single_one] }
  let ρQ : MonoidAlgebra k P →+* Module.End k Q :=
    MonoidAlgebra.liftNCRingHom (algebraMap k (Module.End k Q)) actQ_hom
      (fun c g ↦ LinearMap.ext fun x ↦ by
        change c • actQ_k g x = actQ_k g (c • x)
        rw [map_smul])
  let _ : Module (MonoidAlgebra k P) Q := Module.compHom Q ρQ
  have hρQ_alg (c : k) : ρQ (algebraMap k (MonoidAlgebra k P) c) = algebraMap k (Module.End k Q) c := by
    rw [algebraMap_monoidAlgebra_eq_single]
    change MonoidAlgebra.liftNC (algebraMap k (Module.End k Q)).toAddMonoidHom actQ_hom
      (MonoidAlgebra.single (1 : P) c) = _
    rw [MonoidAlgebra.liftNC_single]
    change algebraMap k (Module.End k Q) c * actQ_hom 1 = _
    rw [map_one, mul_one]
  have hρQ_single (g : P) : ρQ (MonoidAlgebra.single g (1 : k)) = actQ_k g := by
    change MonoidAlgebra.liftNC (algebraMap k (Module.End k Q)).toAddMonoidHom actQ_hom
      (MonoidAlgebra.single g (1 : k)) = _
    rw [MonoidAlgebra.liftNC_single]
    change algebraMap k (Module.End k Q) 1 * actQ_hom g = _
    rw [map_one, one_mul]
    rfl
  have _ : IsScalarTower k (MonoidAlgebra k P) Q :=
    ⟨fun c r x ↦ by
      change ρQ (c • r) x = c • ρQ r x
      rw [Algebra.smul_def, map_mul, hρQ_alg]
      rfl⟩
  have _ : IsScalarTower O k Q :=
    ⟨fun r c x ↦ by
      obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective c
      change (IsLocalRing.residue O (r * t)) • x = r • (IsLocalRing.residue O t • x)
      rw [map_mul, mul_smul]
      rfl⟩
  have _ : Module.Finite k Q := by
    have : Module.Finite O Q := Module.Finite.of_surjective (Submodule.mkQ _)
      (Submodule.Quotient.mk_surjective _)
    exact Module.Finite.of_restrictScalars_finite O k Q
  have hH1_k : H1Vanishes k P Q := by
    intro z hz
    have hz' : ∀ g h : P, z (g * h) = z g + quotientGroupAction (O := O) g (z h) := fun g h ↦ by
      have h1 := hz g h
      change z (g * h) = z g + ρQ (MonoidAlgebra.single g (1 : k)) (z h) at h1
      rw [hρQ_single] at h1
      exact h1
    obtain ⟨a, ha⟩ := hH1 z hz'
    exact ⟨a, fun g ↦ by
      change z g = ρQ (MonoidAlgebra.single g (1 : k)) a - a
      rw [hρQ_single]
      exact ha g⟩
  obtain ⟨s, ⟨ek⟩⟩ := exists_linearEquiv_free_of_h1Vanishes (k := k) (p := p) hP (A := Q) hH1_k
  -- Lift the `k[P]`-basis of `Q` to `a : Fin s → M`.
  choose a ha using fun i : Fin s ↦
    Submodule.Quotient.mk_surjective (𝔪 • ⊤ : Submodule O M) (ek.symm (Pi.single i 1))
  let Φ : (Fin s → MonoidAlgebra O P) →ₗ[MonoidAlgebra O P] M :=
    Fintype.linearCombination (MonoidAlgebra O P) a
  -- Step 1: `Φ` is surjective by Nakayama over the local ring `O`.
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    let resAlg : MonoidAlgebra O P →+* MonoidAlgebra k P :=
      MonoidAlgebra.liftNCRingHom ((algebraMap k (MonoidAlgebra k P)).comp (IsLocalRing.residue O))
        (MonoidAlgebra.of k P)
        (fun c g ↦ by
          change algebraMap k (MonoidAlgebra k P) (IsLocalRing.residue O c) * MonoidAlgebra.single g 1 =
            MonoidAlgebra.single g 1 * algebraMap k (MonoidAlgebra k P) (IsLocalRing.residue O c)
          rw [algebraMap_monoidAlgebra_eq_single, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single, one_mul, mul_one, mul_one, one_mul])
    have hresAlg_single (g : P) (c : O) :
        resAlg (MonoidAlgebra.single g c) = MonoidAlgebra.single g (IsLocalRing.residue O c) := by
      rw [MonoidAlgebra.liftNCRingHom_single]
      change algebraMap k (MonoidAlgebra k P) (IsLocalRing.residue O c) * MonoidAlgebra.single g 1 = _
      rw [algebraMap_monoidAlgebra_eq_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    have h_sup : LinearMap.range (Φ.restrictScalars O) ⊔ (𝔪 • ⊤ : Submodule O M) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro m
      let w : Fin s → MonoidAlgebra k P := ek (Submodule.Quotient.mk m)
      have hw : Submodule.Quotient.mk m = ∑ i : Fin s, w i • (Submodule.Quotient.mk (a i) : Q) := by
        have h1 : w = ∑ i : Fin s, w i • Pi.single i (1 : MonoidAlgebra k P) := by
          ext j
          simp [Pi.single_apply]
        have h2 := congrArg ek.symm h1
        rw [ek.symm_apply_apply, map_sum] at h2
        rw [h2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, ha i]
      have hres_surj : Function.Surjective resAlg := by
        intro y
        induction y using MonoidAlgebra.induction_linear with
        | zero => exact ⟨0, map_zero _⟩
        | add y₁ y₂ h₁ h₂ =>
          obtain ⟨x₁, rfl⟩ := h₁
          obtain ⟨x₂, rfl⟩ := h₂
          exact ⟨x₁ + x₂, map_add _ _ _⟩
        | single g c =>
          obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
          exact ⟨MonoidAlgebra.single g r, hresAlg_single g r⟩
      choose v hv using fun i : Fin s ↦ hres_surj (w i)
      have hq_eq : (Submodule.Quotient.mk (Φ v) : Q) = Submodule.Quotient.mk m := by
        have hsmul_mk (r : MonoidAlgebra O P) (x : M) :
            (Submodule.Quotient.mk (r • x) : Q) =
              resAlg r • (Submodule.Quotient.mk x : Q) := by
          induction r using MonoidAlgebra.induction_linear with
          | zero => simp
          | add r₁ r₂ hr₁ hr₂ =>
            rw [add_smul, Submodule.Quotient.mk_add, hr₁, hr₂, map_add, add_smul]
          | single g c =>
            rw [hresAlg_single, single_smul_eq_scalar_smul,
              Submodule.Quotient.mk_smul, ← hsmul_res c]
            have h2 : MonoidAlgebra.single g (IsLocalRing.residue O c) =
                IsLocalRing.residue O c • MonoidAlgebra.single g (1 : k) := by
              rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rw [h2, smul_assoc]
            change IsLocalRing.residue O c • quotientGroupAction (O := O) g (Submodule.Quotient.mk x) =
              IsLocalRing.residue O c • ρQ (MonoidAlgebra.single g 1) (Submodule.Quotient.mk x)
            rw [hρQ_single]
            rfl
        have hsum_mk : (Submodule.Quotient.mk (Φ v) : Q) =
            ∑ i : Fin s, (Submodule.Quotient.mk (v i • a i) : Q) := by
          change (Submodule.mkQ (𝔪 • ⊤)) (∑ i : Fin s, v i • a i) = _
          rw [map_sum]
          rfl
        rw [hsum_mk, hw]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsmul_mk, hv i]
      have hsub_mem : m - Φ v ∈ (𝔪 • ⊤ : Submodule O M) :=
        (Submodule.Quotient.eq _).1 hq_eq.symm
      have hm_eq : m = Φ v + (m - Φ v) := by abel
      rw [hm_eq]
      exact Submodule.add_mem_sup ⟨v, rfl⟩ hsub_mem
    have hrange_O : LinearMap.range (Φ.restrictScalars O) = ⊤ := by
      let C := M ⧸ LinearMap.range (Φ.restrictScalars O)
      have _ : Module.Finite O C :=
        Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.Quotient.mk_surjective _)
      have htop_le : (⊤ : Submodule O C) ≤ 𝔪 • (⊤ : Submodule O C) := by
        intro x _
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        have hm : m ∈ LinearMap.range (Φ.restrictScalars O) ⊔ (𝔪 • ⊤ : Submodule O M) := by
          rw [h_sup]; trivial
        obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hm
        have hmk : (Submodule.Quotient.mk (u + y) : C) = Submodule.Quotient.mk y := by
          rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).2 hu, zero_add]
        rw [hmk]
        exact Submodule.smul_induction_on hy
          (fun r hr z _ ↦ by
            rw [Submodule.Quotient.mk_smul]
            exact Submodule.smul_mem_smul hr Submodule.mem_top)
          (fun a b ha hb ↦ by rw [Submodule.Quotient.mk_add]; exact add_mem ha hb)
      have hC_bot : (⊤ : Submodule O C) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪 (⊤ : Submodule O C)
          (Module.Finite.fg_top (R := O) (M := C)) htop_le
          (fun r hr ↦ by
            rw [Ring.mem_jacobson_iff]
            intro y
            rw [← IsLocalRing.notMem_maximalIdeal]
            intro hmem
            have h1 : (1 : O) ∈ 𝔪 := by
              have hsub := 𝔪.sub_mem hmem (𝔪.mul_mem_right y hr)
              simpa [add_sub_cancel_right] using hsub
            exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1 isUnit_one))
      rw [Submodule.eq_top_iff']
      intro m
      have h0 : (Submodule.Quotient.mk m : C) = 0 :=
        (Submodule.mem_bot O).1 (hC_bot ▸ Submodule.mem_top)
      exact (Submodule.Quotient.mk_eq_zero _).1 h0
    rw [Submodule.eq_top_iff']
    intro m
    have hm : m ∈ LinearMap.range (Φ.restrictScalars O) := hrange_O ▸ mem_top
    obtain ⟨v, hv⟩ := hm
    exact ⟨v, hv⟩
  -- Step 2: `Φ` is injective because domain and codomain are finite free `O`-modules of equal rank.
  have hΦ_inj : Function.Injective Φ := by
    have hrank_dom : Module.finrank O (Fin s → MonoidAlgebra O P) = s * Fintype.card P :=
      finrank_fun_monoidAlgebra s
    have hrank_cod : Module.finrank O M = s * Fintype.card P := by
      rw [← finrank_quotient_maximalIdeal_eq (O := O) (M := M),
        LinearEquiv.finrank_eq (ek.restrictScalars k), finrank_fun_monoidAlgebra s]
    let b₁ := Module.finBasis O (Fin s → MonoidAlgebra O P)
    let b₂ := Module.finBasis O M
    let eO : M ≃ₗ[O] (Fin s → MonoidAlgebra O P) :=
      b₂.repr.trans ((Finsupp.domLCongr (finCongr (hrank_cod.trans hrank_dom.symm))).trans b₁.repr.symm)
    have hcomp_surj : Function.Surjective (eO.toLinearMap.comp (Φ.restrictScalars O)) :=
      eO.surjective.comp hΦ_surj
    have hcomp_inj : Function.Injective (eO.toLinearMap.comp (Φ.restrictScalars O)) :=
      OrzechProperty.injective_of_surjective_endomorphism _ hcomp_surj
    intro u v huv
    exact hcomp_inj (congrArg eO huv)
  exact ⟨s, ⟨LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩⟩

end LocalDomainLift

section DVRLift

variable {O P : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Group P] [Fintype P] [DecidableEq P]
  {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]

/-- **Nakayama–Tate over a DVR `O` from `H¹(P, M) = H²(P, M) = 0`:** for ANY finite `p`-group
`P` (including non-cyclic `2`-groups at `p = 2`) and any finite free `O`-module `M` with
`O[P]`-action, `H1Vanishes O P M` and `H2Vanishes O P M` imply `M` is FREE over `O[P]`. -/
theorem exists_linearEquiv_free_of_h1_h2 (hP : IsPGroup p P)
    {M : Type*} [AddCommGroup M] [Module O M] [Module (MonoidAlgebra O P) M]
    [IsScalarTower O (MonoidAlgebra O P) M] [Module.Free O M] [Module.Finite O M]
    (h1 : H1Vanishes O P M) (h2 : H2Vanishes O P M) :
    ∃ s : ℕ, Nonempty ((Fin s → MonoidAlgebra O P) ≃ₗ[MonoidAlgebra O P] M) := by
  obtain ⟨ϖ, hϖ_irr⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖ_ne : ϖ ≠ 0 := hϖ_irr.ne_zero
  have h𝔪 : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ_irr
  have hϖ_reg : ∀ m : M, ϖ • m = 0 → m = 0 := by
    intro m hm
    let b := Module.Free.chooseBasis O M
    apply b.repr.injective
    ext i
    rw [map_zero]
    have h1 := congrArg (fun x : M ↦ b.repr x i) hm
    rw [map_smul, map_zero, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_left hϖ_ne
  let Q := M ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M)
  let actQ_hom : P →* Module.End O Q :=
    { toFun := quotientGroupAction (O := O)
      map_one' := LinearMap.ext fun x ↦ by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (MonoidAlgebra.single (1 : P) (1 : O) • m) =
          Submodule.Quotient.mk m
        rw [show MonoidAlgebra.single (1 : P) (1 : O) = 1 from rfl, one_smul]
      map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (MonoidAlgebra.single (g * h) (1 : O) • m) =
          Submodule.Quotient.mk (MonoidAlgebra.single g (1 : O) •
            (MonoidAlgebra.single h (1 : O) • m))
        rw [single_one_smul_single_one] }
  let ρQ : MonoidAlgebra O P →+* Module.End O Q :=
    MonoidAlgebra.liftNCRingHom (algebraMap O (Module.End O Q)) actQ_hom
      (fun c g ↦ LinearMap.ext fun x ↦ by
        change c • quotientGroupAction (O := O) g x = quotientGroupAction (O := O) g (c • x)
        rw [map_smul])
  let _ : Module (MonoidAlgebra O P) Q := Module.compHom Q ρQ
  have hρQ_alg (c : O) : ρQ (algebraMap O (MonoidAlgebra O P) c) = algebraMap O (Module.End O Q) c := by
    rw [algebraMap_monoidAlgebra_eq_single]
    change MonoidAlgebra.liftNC (algebraMap O (Module.End O Q)).toAddMonoidHom actQ_hom
      (MonoidAlgebra.single (1 : P) c) = _
    rw [MonoidAlgebra.liftNC_single]
    change algebraMap O (Module.End O Q) c * actQ_hom 1 = _
    rw [map_one, mul_one]
  have hρQ_single (g : P) : ρQ (MonoidAlgebra.single g (1 : O)) = quotientGroupAction (O := O) g := by
    change MonoidAlgebra.liftNC (algebraMap O (Module.End O Q)).toAddMonoidHom actQ_hom
      (MonoidAlgebra.single g (1 : O)) = _
    rw [MonoidAlgebra.liftNC_single]
    change algebraMap O (Module.End O Q) 1 * actQ_hom g = _
    rw [map_one, one_mul]
    rfl
  let π : M →ₗ[MonoidAlgebra O P] Q :=
    { toFun := Submodule.Quotient.mk
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r₁ r₂ hr₁ hr₂ =>
          simp only [RingHom.id_apply] at hr₁ hr₂ ⊢
          rw [add_smul, Submodule.Quotient.mk_add, hr₁, hr₂, add_smul]
        | single g c =>
          rw [single_smul_eq_scalar_smul, Submodule.Quotient.mk_smul]
          change c • Submodule.Quotient.mk (MonoidAlgebra.single g (1 : O) • m) =
            ρQ (MonoidAlgebra.single g c) (Submodule.Quotient.mk m)
          have h2 : MonoidAlgebra.single g c =
              algebraMap O (MonoidAlgebra O P) c * MonoidAlgebra.single g (1 : O) := by
            rw [algebraMap_monoidAlgebra_eq_single, MonoidAlgebra.single_mul_single, one_mul,
              mul_one]
          rw [h2, map_mul, hρQ_alg, hρQ_single]
          rfl }
  have hker : ∀ m : M, π m = 0 ↔ ∃ m' : M, ϖ • m' = m := by
    intro m
    change Submodule.Quotient.mk m = (0 : Q) ↔ _
    rw [Submodule.Quotient.mk_eq_zero, h𝔪]
    constructor
    · intro hm
      exact Submodule.smul_induction_on hm
        (fun r hr x _ ↦ by
          obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 hr
          exact ⟨a • x, by rw [← mul_smul]⟩)
        (fun x y ⟨x', hx'⟩ ⟨y', hy'⟩ ↦ ⟨x' + y', by rw [smul_add, hx', hy']⟩)
    · rintro ⟨m', rfl⟩
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton ϖ)) Submodule.mem_top
  have hH1_Q := h1Vanishes_of_surjective_ker_smul π (Submodule.Quotient.mk_surjective _)
    ϖ hϖ_reg hker h1 h2
  refine exists_linearEquiv_free_of_h1Vanishes_mod_maximalIdeal (O := O) (p := p) hP ?_
  intro z hz
  have hz' : ∀ g h : P, z (g * h) = z g + MonoidAlgebra.single g (1 : O) • z h := fun g h ↦ by
    change z (g * h) = z g + ρQ (MonoidAlgebra.single g (1 : O)) (z h)
    rw [hρQ_single]
    exact hz g h
  obtain ⟨a, ha⟩ := hH1_Q z hz'
  exact ⟨a, fun g ↦ by
    have h1 := ha g
    change z g = ρQ (MonoidAlgebra.single g (1 : O)) a - a at h1
    rw [hρQ_single] at h1
    exact h1⟩

end DVRLift

/-! ### Subgroup-index Maschke averaging (`O[P]`-projective ⟹ `O[G]`-projective) -/

section SubgroupAveraging

variable {R G : Type*} [CommRing R] [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- **Subgroup-index Maschke averaging:** if `P ≤ G` has index invertible in `R`
(`IsUnit (P.index : R)`), then any `R[G]`-module that is projective over `R[P]` (via the
inclusion `MonoidAlgebra.mapDomainRingHom R P.subtype`) is **projective over `R[G]`**. -/
theorem projective_of_subgroup_projective (P : Subgroup G)
    (hidx : IsUnit (P.index : R))
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    (hproj : @Module.Projective (MonoidAlgebra R P) _ M _
      (Module.compHom M (MonoidAlgebra.mapDomainRingHom R P.subtype))) :
    Module.Projective (MonoidAlgebra R G) M := by
  let _ : Module (MonoidAlgebra R P) M :=
    Module.compHom M (MonoidAlgebra.mapDomainRingHom R P.subtype)
  have _ : Module.Projective (MonoidAlgebra R P) M := hproj
  let F := M →₀ MonoidAlgebra R G
  let π : F →ₗ[MonoidAlgebra R G] M := Finsupp.linearCombination (MonoidAlgebra R G) id
  have hπ_surj : Function.Surjective π := fun m ↦
    ⟨Finsupp.single m 1, by
      change Finsupp.linearCombination (MonoidAlgebra R G) id (Finsupp.single m 1) = m
      rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
  let _ : Module (MonoidAlgebra R P) F :=
    Module.compHom F (MonoidAlgebra.mapDomainRingHom R P.subtype)
  let πP : F →ₗ[MonoidAlgebra R P] M :=
    { toFun := π
      map_add' := π.map_add'
      map_smul' := fun r x ↦ π.map_smul (MonoidAlgebra.mapDomainRingHom R P.subtype r) x }
  obtain ⟨s, hs⟩ := Module.projective_lifting_property πP LinearMap.id hπ_surj
  have hs_apply (m : M) : π (s m) = m := LinearMap.congr_fun hs m
  have hs_P (h : P) (m : M) :
      s (MonoidAlgebra.single (h : G) (1 : R) • m) =
        MonoidAlgebra.single (h : G) (1 : R) • s m := by
    have h1 := s.map_smul (MonoidAlgebra.single h (1 : R)) m
    change s ((MonoidAlgebra.mapDomainRingHom R P.subtype (MonoidAlgebra.single h 1)) • m) =
      (MonoidAlgebra.mapDomainRingHom R P.subtype (MonoidAlgebra.single h 1)) • s m at h1
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single] at h1
    exact h1
  have hs_R (c : R) (m : M) :
      s (MonoidAlgebra.single (1 : G) c • m) = MonoidAlgebra.single (1 : G) c • s m := by
    have h1 := s.map_smul (MonoidAlgebra.single (1 : P) c) m
    change s ((MonoidAlgebra.mapDomainRingHom R P.subtype (MonoidAlgebra.single 1 c)) • m) =
      (MonoidAlgebra.mapDomainRingHom R P.subtype (MonoidAlgebra.single 1 c)) • s m at h1
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single] at h1
    exact h1
  -- Pick coset representatives `rep : G ⧸ P → G`.
  classical
  let rep : G ⧸ P → G := Quotient.out
  have hrep (q : G ⧸ P) : (rep q : G ⧸ P) = q := Quotient.out_eq q
  obtain ⟨u, hu⟩ := hidx
  let invIdx : MonoidAlgebra R G := MonoidAlgebra.single (1 : G) (u⁻¹ : Rˣ).val
  let s_avg_fun : M → F := fun m ↦
    invIdx • ∑ q : G ⧸ P,
      MonoidAlgebra.single (rep q) (1 : R) • s (MonoidAlgebra.single (rep q)⁻¹ (1 : R) • m)
  have hs_avg_add (m₁ m₂ : M) : s_avg_fun (m₁ + m₂) = s_avg_fun m₁ + s_avg_fun m₂ := by
    dsimp only [s_avg_fun]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_add, map_add, smul_add]
  have hs_avg_single (g : G) (c : R) (m : M) :
      s_avg_fun (MonoidAlgebra.single g c • m) = MonoidAlgebra.single g c • s_avg_fun m := by
    have hsplit (x : M) : MonoidAlgebra.single g c • x =
        MonoidAlgebra.single g (1 : R) • (MonoidAlgebra.single (1 : G) c • x) := by
      rw [← mul_smul, MonoidAlgebra.single_mul_single, mul_one, one_mul]
    have hsplitF (x : F) : MonoidAlgebra.single g c • x =
        MonoidAlgebra.single g (1 : R) • (MonoidAlgebra.single (1 : G) c • x) := by
      rw [← mul_smul, MonoidAlgebra.single_mul_single, mul_one, one_mul]
    have h_scalar (x : M) :
        s_avg_fun (MonoidAlgebra.single (1 : G) c • x) =
          MonoidAlgebra.single (1 : G) c • s_avg_fun x := by
      dsimp only [s_avg_fun]
      have hcomm (r : MonoidAlgebra R G) (y : F) :
          MonoidAlgebra.single (1 : G) c • (r • y) = r • (MonoidAlgebra.single (1 : G) c • y) := by
        rw [← mul_smul, ← mul_smul]
        congr 1
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => rw [mul_add, add_mul, ha, hb]
        | single a d => simp [MonoidAlgebra.single_mul_single, mul_comm]
      rw [hcomm]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hcommM : MonoidAlgebra.single (rep q)⁻¹ (1 : R) • (MonoidAlgebra.single (1 : G) c • x) =
          MonoidAlgebra.single (1 : G) c • (MonoidAlgebra.single (rep q)⁻¹ (1 : R) • x) := by
        rw [← mul_smul, ← mul_smul, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single, mul_one, one_mul, one_mul, mul_one]
      rw [hcommM, hs_R, hcomm]
    have h_group (x : M) :
        s_avg_fun (MonoidAlgebra.single g (1 : R) • x) =
          MonoidAlgebra.single g (1 : R) • s_avg_fun x := by
      dsimp only [s_avg_fun]
      have hcomm_inv (y : F) :
          MonoidAlgebra.single g (1 : R) • (invIdx • y) =
            invIdx • (MonoidAlgebra.single g (1 : R) • y) := by
        rw [← mul_smul, ← mul_smul]
        congr 1
        simp [invIdx, MonoidAlgebra.single_mul_single]
      rw [hcomm_inv]
      congr 1
      rw [Finset.smul_sum]
      have hreidx : ∑ q : G ⧸ P, MonoidAlgebra.single (rep q) (1 : R) •
            s (MonoidAlgebra.single (rep q)⁻¹ (1 : R) • (MonoidAlgebra.single g (1 : R) • x)) =
          ∑ q : G ⧸ P, MonoidAlgebra.single (rep (g • q)) (1 : R) •
            s (MonoidAlgebra.single (rep (g • q))⁻¹ (1 : R) • (MonoidAlgebra.single g (1 : R) • x)) :=
        (Equiv.sum_comp (MulAction.toPerm g) _).symm
      rw [hreidx]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hmemP : (g * rep q)⁻¹ * rep (g • q) ∈ P := by
        rw [← QuotientGroup.eq, hrep (g • q)]
        have hq_eq : (g * rep q : G ⧸ P) = g • (rep q : G ⧸ P) := rfl
        rw [hq_eq, hrep q]
      let h : P := ⟨(g * rep q)⁻¹ * rep (g • q), hmemP⟩
      have hrep_eq : rep (g • q) = g * rep q * (h : G) := by
        simp [h, mul_assoc]
      have hinv_eq : (rep (g • q))⁻¹ * g = (h : G)⁻¹ * (rep q)⁻¹ := by
        rw [hrep_eq, mul_inv_rev, mul_inv_rev]
        group
      rw [single_one_smul_single_one, hinv_eq, ← single_one_smul_single_one,
        ← Subgroup.coe_inv P h, hs_P h⁻¹, Subgroup.coe_inv P h, hrep_eq,
        ← single_one_smul_single_one, ← single_one_smul_single_one,
        single_one_smul_single_one (h : G) (h : G)⁻¹, mul_inv_cancel,
        show MonoidAlgebra.single (1 : G) (1 : R) = 1 from rfl, one_smul]
    rw [hsplit, h_group, h_scalar, ← hsplitF]
  let s_avg : M →ₗ[MonoidAlgebra R G] F :=
    { toFun := s_avg_fun
      map_add' := hs_avg_add
      map_smul' := fun r m ↦ by
        induction r using MonoidAlgebra.induction_linear with
        | zero =>
          dsimp only [s_avg_fun]
          simp [smul_zero]
        | add r₁ r₂ hr₁ hr₂ =>
          simp only [RingHom.id_apply] at hr₁ hr₂ ⊢
          rw [add_smul, hs_avg_add, hr₁, hr₂, add_smul]
        | single g c =>
          exact hs_avg_single g c m }
  refine Module.Projective.of_split s_avg π (LinearMap.ext fun m ↦ ?_)
  change π (s_avg_fun m) = m
  dsimp only [s_avg_fun]
  rw [map_smul, map_sum]
  have hterm (q : G ⧸ P) :
      π (MonoidAlgebra.single (rep q) (1 : R) • s (MonoidAlgebra.single (rep q)⁻¹ (1 : R) • m)) =
        m := by
    rw [map_smul, hs_apply, single_one_smul_single_one, mul_inv_cancel,
      show MonoidAlgebra.single (1 : G) (1 : R) = 1 from rfl, one_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (G ⧸ P) = P.index := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  rw [hcard]
  have hnsmul : P.index • m = MonoidAlgebra.single (1 : G) (P.index : R) • m := by
    rw [← Nat.cast_smul_eq_nsmul (MonoidAlgebra R G),
      ← map_natCast (algebraMap R (MonoidAlgebra R G)), algebraMap_monoidAlgebra_eq_single]
  rw [hnsmul, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul, ← hu, Units.inv_mul,
    show MonoidAlgebra.single (1 : G) (1 : R) = 1 from rfl, one_smul]

/-- **Full Nakayama–Tate projectivity criterion over any DVR `O` of residue characteristic `p`
and ANY finite group `G` (including non-cyclic `2`-groups at `p = 2`!):**
if `M` is a finite free `O`-module with `O[G]`-action such that `H¹(P, M) = 0` and `H²(P, M) = 0`
for a Sylow `p`-subgroup `P : Sylow p G`, then `Module.Projective (MonoidAlgebra O G) M`. -/
theorem projective_of_sylow_h1_h2 {O G : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    (P : Sylow p G)
    {M : Type*} [AddCommGroup M] [Module O M] [Module (MonoidAlgebra O G) M]
    [IsScalarTower O (MonoidAlgebra O G) M] [Module.Free O M] [Module.Finite O M]
    (h1 : @H1Vanishes O P.toSubgroup _ _ M _
      (Module.compHom M (MonoidAlgebra.mapDomainRingHom O P.toSubgroup.subtype)))
    (h2 : @H2Vanishes O P.toSubgroup _ _ M _
      (Module.compHom M (MonoidAlgebra.mapDomainRingHom O P.toSubgroup.subtype))) :
    Module.Projective (MonoidAlgebra O G) M := by
  classical
  let _ : Fintype P.toSubgroup := Fintype.ofFinite _
  let _ : Module (MonoidAlgebra O P.toSubgroup) M :=
    Module.compHom M (MonoidAlgebra.mapDomainRingHom O P.toSubgroup.subtype)
  have _ : IsScalarTower O (MonoidAlgebra O P.toSubgroup) M :=
    ⟨fun c r m ↦ by
      change (MonoidAlgebra.mapDomainRingHom O P.toSubgroup.subtype (c • r)) • m =
        c • ((MonoidAlgebra.mapDomainRingHom O P.toSubgroup.subtype r) • m)
      rw [Algebra.smul_def, map_mul, mul_smul]
      have hmap : MonoidAlgebra.mapDomainRingHom O P.toSubgroup.subtype
          (algebraMap O (MonoidAlgebra O P.toSubgroup) c) =
          algebraMap O (MonoidAlgebra O G) c := by
        rw [algebraMap_monoidAlgebra_eq_single, algebraMap_monoidAlgebra_eq_single]
        change MonoidAlgebra.mapDomain P.toSubgroup.subtype (MonoidAlgebra.single 1 c) =
          MonoidAlgebra.single 1 c
        simp [MonoidAlgebra.mapDomain_single]
      rw [hmap, algebraMap_smul]⟩
  obtain ⟨s, ⟨eP⟩⟩ := exists_linearEquiv_free_of_h1_h2 (O := O) (p := p) P.isPGroup h1 h2
  have hprojP : Module.Projective (MonoidAlgebra O P.toSubgroup) M :=
    Module.Projective.of_equiv eP
  have hidx_not_dvd : ¬ p ∣ P.toSubgroup.index := P.not_dvd_index
  have hidx_unit : IsUnit (P.toSubgroup.index : O) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h0 : IsLocalRing.residue O (P.toSubgroup.index : O) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 hmem
    rw [map_natCast] at h0
    exact hidx_not_dvd ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField O) p _).1 h0)
  exact projective_of_subgroup_projective P.toSubgroup hidx_unit hprojP

end SubgroupAveraging

end New.Selmer
