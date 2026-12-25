import Conjectures.Bsd.ClosureShaAvArenaV2.M05SfAndArena

/-!
Verbatim non-tactic port of ShaAV.MX and conditional BridgeToNoSimpleBad:
  - OAI.NumberTheory.ShaAV.MX.Eval.Pole (Pole)
  - OAI.NumberTheory.ShaAV.MX.Setup (needed, DynData)
  - OAI.NumberTheory.ShaAV.MX.Arena (Follows, Valid, Hit, arch, castTor, torus, torsionGrid, iso, point, lens, arena)
  - OAI.NumberTheory.ShaAV.MX.Theory (MX.Theory)
  - OAI.NumberTheory.ShaAV.Bridge (conditional bridge to ShaAvCoarseV1.Block6NoSimpleBad)

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Filter

namespace MX

/-- The data required of coefficients b independently of the sites (MX.Eval.Pole). -/
structure Pole (X : AV) (K : Amb) (b : X.ι → ℂ) : Prop where
  mem : ∀ i, b i ∈ K
  zero : letI := X.fin; letI : AddCommGroup X.pts := X.add; b ⬝ᵥ X.coord 0 = 1
  bound (w : World) (i) :
    letI := X.fin; letI : AddCommGroup X.pts := X.add
    w.v (b i) ≤ w.loss (2 * Fintype.card X.ι) * X.size w 0

/-- Places needed for local integrality etc. (MX.Setup). -/
def needed (K : Amb) [NumberField K] (p : Nat.Primes)
    (exc : Finset Nat.Primes) : Set Nat.Primes :=
  {q | q = p ∨ (q ∉ exc ∧ ¬ Unram K q)}

/-- Dynamic arithmetic data for transfer matrix construction (MX.Setup). -/
structure DynData (X : AV) where
  u : ParamV
  dim : u.dim = X.g
  K : Amb
  num : NumberField K
  gal : IsGalois ℚ K
  defined : X.Defined K

  p : Nat.Primes
  p_large : u.P ≤ Real.log p.val
  p_small : Real.log p.val ≤ 2 * u.P
  unram : @Unram K _ num p
  imag : ∃ i : K, i ^ 2 = -1
  theta : K
  theta_unit : ∀ q (v : FinEmb K q),
    letI : Fact q.val.Prime := ⟨q.property⟩
    ‖v theta‖ = 1
  theta_arch : ∀ v : Arch K, ‖v theta‖ ≤ Real.exp 1
  exc : Finset Nat.Primes
  exc_cost : (∑ q ∈ exc, @diffLog K _ num q) ≤ u.L ^ 2
  active : Finset (@AlgEquiv ℚ K K _ _ _ _ _)
  active_many : (Nat.card (@AlgEquiv ℚ K K _ _ _ _ _) : ℝ) ≤ u.Y * (active.card : ℝ)
  active_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : @AlgEquiv ℚ K K _ _ _ _ _),
    @IsInertia K _ num q w (σ * τ⁻¹) → (σ ∈ active ↔ τ ∈ active)
  action : @AlgEquiv ℚ K K _ _ _ _ _ → (pΓ u ≃+ pΓ u)
  action_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : @AlgEquiv ℚ K K _ _ _ _ _),
    @IsInertia K _ num q w (σ * τ⁻¹) → action σ = action τ

  tor : letI : AddCommGroup X.pts := X.add; pΓ u ≃+ X.torsion u.D
  Z : Set X.pts
  finite : Z.Finite
  rat : ∀ z ∈ Z, X.toPV.Rat K z
  full : letI : AddCommGroup X.pts := X.add; ∀ z : X.pts, u.D • z = 0 → z ∈ Z
  b : X.ι → ℂ
  pole : Pole X K b
  avoid : letI : AddCommGroup X.pts := X.add; letI := X.fin
    ∀ q ∈ @needed K num p exc, ∀ (e : ℂ ≃+* Cp q),
    ∀ d : ℕ, d ∣ u.D → ∀ z ∈ Z,
      X.size (.fin e) (d • z) ≤ (World.fin e).v (b ⬝ᵥ X.coord (d • z))
  largeResidue : ∀ q ∈ @needed K num p exc, ∀ (e : ℂ ≃+* Cp q),
    letI : Fact q.val.Prime := ⟨q.property⟩
    ∃ S : Finset ℂ, Z.ncard < S.card ∧
      (∀ x ∈ S, x ∈ K ∧ ‖e x‖ ≤ 1) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖e (x - y)‖ = 1

namespace DynData

variable {X : AV} (A : DynData X)

abbrev need : Set Nat.Primes := @needed A.K A.num A.p A.exc
def Hot (q : Nat.Primes) : Prop := q ∉ A.exc ∧ ¬ @Unram A.K _ A.num q
def h (σ : @AlgEquiv ℚ A.K A.K _ _ _ _ _) : A.K := σ⁻¹ A.theta

/-- Monogenic variation on one inertia circle (MX.Arena). -/
def Follows {q : Nat.Primes} (w : FinEmb A.K q) (τ : @AlgEquiv ℚ A.K A.K _ _ _ _ _)
    (z : @AlgEquiv ℚ A.K A.K _ _ _ _ _ → X.pts) : Prop :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  letI : AddCommGroup X.pts := X.add
  ∃ (e : ℂ ≃+* Cp q) (_ : ∀ x : A.K, e x = w (τ x))
    (L : Amb) (_ : A.K ≤ L) (a : X.pts) (_ : X.toPV.Rat L a)
    (g : @AlgEquiv ℚ A.K A.K _ _ _ _ _ → AutC),
    Fixes (g τ) L ∧
    (∀ σ, @IsInertia A.K _ A.num q w (σ * τ⁻¹) →
      X.Stable (g σ) ∧ z σ - z τ = X.toPV.act (g σ) a - a) ∧
    ∀ x ∈ L, ‖e x‖ ≤ 1 →
      ∃ f : Polynomial ℂ, (∀ i, ‖e (f.coeff i)‖ ≤ 1) ∧
        ∀ σ, @IsInertia A.K _ A.num q w (σ * τ⁻¹) → f.eval (A.h σ : ℂ) = g σ x

structure Valid (z : pIndex A.u → @AlgEquiv ℚ A.K A.K _ _ _ _ _ → X.pts) : Prop where
  mem : ∀ i σ, z i σ ∈ A.Z
  height : ∀ i σ, X.height (z i σ) ≤ pAllowance A.u i
  follows : ∀ q, A.Hot q →
    ∀ (w : FinEmb A.K q) (τ : @AlgEquiv ℚ A.K A.K _ _ _ _ _) (i : pIndex A.u),
      (∀ σ, @IsInertia A.K _ A.num q w (σ * τ⁻¹) → z i σ = z i τ) ∨
      A.Follows w τ (z i)

def Hit (w : FinEmb A.K A.p) (σ : @AlgEquiv ℚ A.K A.K _ _ _ _ _)
    (z : pIndex A.u → X.pts) (t : pIndex A.u → pΓ A.u) : Prop :=
  letI : AddCommGroup X.pts := X.add
  ∃ e : ℂ ≃+* Cp A.p, (∀ x : A.K, e x = w (σ x)) ∧
    ∀ i, X.toPV.chord (.fin e) (z i - (A.tor (t i)).val) 0 < 1

private lemma extend_pair_inj {K L M : Type}
    [CommRing K] [Nontrivial K] [Countable K]
    [Field L] [IsAlgClosed L] [Field M] [IsAlgClosed M]
    (i : K →+* L) (j : K →+* M)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hL : Cardinal.mk L = Cardinal.continuum) (hM : Cardinal.mk M = Cardinal.continuum) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  letI := i.toAlgebra
  letI := j.toAlgebra
  letI := (faithfulSMul_iff_algebraMap_injective K L).mpr hi
  letI := (faithfulSMul_iff_algebraMap_injective K M).mpr hj
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := by
    apply Cardinal.eq.mp
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
        _ hs Cardinal.mk_le_aleph0 (by rw [hL]; exact Cardinal.aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
        _ ht Cardinal.mk_le_aleph0 (by rw [hM]; exact Cardinal.aleph0_lt_continuum), hL, hM]
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap K _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

/-- Extend an archimedean embedding of a number field to AutC (verbatim from EC.Extend.extend_pair). -/
lemma extendInfinite_arch (K : Amb) [NumberField K] (v : Arch K) :
    ∃ e : AutC, ∀ x : K, e x = v x := by
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  exact extend_pair_inj K.val.toRingHom v K.val.toRingHom.injective v.injective
    Cardinal.mk_complex Cardinal.mk_complex

def arch (v : Arch A.K) : AutC :=
  letI := A.num
  (extendInfinite_arch A.K v).choose

def castTor {g h : ℕ} (e : g = h) : Xtor g ≃+ Xtor h :=
  e ▸ AddEquiv.refl _

/-- Auxiliary torus identification, separately at each archimedean world (MX.Arena). -/
def torus [hT : ArchTorusKit] [X.Algebraic] (e : AutC) :
    letI : AddCommGroup X.pts := X.add
    X.pts ≃+ Xtor A.u.dim :=
  letI : AddCommGroup X.pts := X.add
  ((hT.torus X).choose_spec.2 e).choose.trans (castTor A.dim.symm)

def torsionGrid [ArchTorusKit] [X.Algebraic] (d : ℕ) :
    letI : AddCommGroup X.pts := X.add
    X.torsion d ≃+ pGrid A.u d := by
  letI : AddCommGroup X.pts := X.add
  exact {
    toFun := fun x => ⟨A.torus 1 x.val, mem_gridV.mpr (
      ((A.torus 1).toAddMonoidHom.map_nsmul d x.val).symm.trans
        ((congrArg (A.torus 1) x.property).trans (map_zero _)))⟩
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    invFun := fun x => ⟨(A.torus 1).symm x.val,
      ((A.torus 1).symm.toAddMonoidHom.map_nsmul d x.val).symm.trans
        ((congrArg (A.torus 1).symm x.property).trans (map_zero _))⟩
    left_inv := fun x => Subtype.ext ((A.torus 1).symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext ((A.torus 1).apply_symm_apply x.val) }

def iso [ArchTorusKit] [X.Algebraic] : pΓ A.u ≃+ pGrid A.u A.u.D :=
  letI : AddCommGroup X.pts := X.add
  A.tor.trans (A.torsionGrid _)

def lens [ArchTorusKit] [X.Algebraic] (v : Arch A.K) : Xtor A.u.dim ≃+ Xtor A.u.dim :=
  letI : AddCommGroup X.pts := X.add
  (A.torus 1).symm.trans (A.torus (A.arch v))

/-- Arithmetic arena of this geometric data (MX.Arena). -/
abbrev arena [ArchTorusKit] [X.Algebraic] : @ArenaV A.u A.K A.num A.gal :=
  letI := A.num; letI := A.gal
  { A with
    Zone := X.pts
    zero := ⟨letI := X.add; 0⟩
    valid := A.Valid
    hit := A.Hit
    iso := A.iso
    lens := A.lens }

end DynData

/-- Verbatim MX.Theory interface (OAI/NumberTheory/ShaAV/MX/Theory.lean). -/
class Theory [ArchTorusKit] : Prop where
  kit (X : AV) [X.Algebraic] [X.Standard] [NeZero X.g]
      (F : Amb) [NumberField F] (h : X.Defined F) :
    ∃ S : Finset Nat.Primes, ∀ᶠ u in largeV X.g, ∀ A : DynData X,
      A.u = u → F ≤ A.K → (∀ q ∈ A.need, q ∉ S) →
      @ArenaV.HasKit A.u A.K A.num A.gal A.arena

end MX

/-- Exact conditional bridge statement (OAI/NumberTheory/ShaAV/Bridge.lean):
    [MetricKit] [TorusKit] [ArchTorusKit] [Approximation] [MX.Theory] [ArenaTheory]
      → Conjectures.Bsd.ShaAvCoarseV1.Block6NoSimpleBad -/
def BridgeToNoSimpleBadProp : Prop :=
  [MetricKit] →
  [TorusKit] →
  [ArchTorusKit] →
  [Approximation] →
  [MX.Theory] →
  [ArenaTheory] →
  Conjectures.Bsd.ShaAvCoarseV1.Block6NoSimpleBad

end Conjectures.Bsd.ShaAvArenaV2
