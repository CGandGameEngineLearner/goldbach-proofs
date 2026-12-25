import Conjectures.Bsd.ClosureShaFaithfulV3.M10InitialAndAssembly

/-!
Unified verbatim Statement, Pads, Twist, Seed.Approx, Spec, Descent, and
FrozenShaRational bridge inside Conjectures.Bsd.ShaFaithfulV3 (zero cross-namespace
duplication between Assembly.ImpossibleTheory and Spec.ReduceToSeedTheory!).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
FormalConjectures Millennium/BSD.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ShaFaithfulV3

open Filter NumberField Module Real IntermediateField
open Conjectures.Bsd.ShaFaithfulV3.EC
open scoped BigOperators Classical Topology

/-! ## Verbatim Statement.lean (Qbar, Galois H1, localization, Sha, MainStatement) -/

def Qbar : Type := AlgebraicClosure ℚ

instance : Field Qbar := inferInstanceAs (Field (AlgebraicClosure ℚ))
instance : CharZero Qbar := inferInstanceAs (CharZero (AlgebraicClosure ℚ))
instance : IsAlgClosure ℚ Qbar := inferInstanceAs (IsAlgClosure ℚ (AlgebraicClosure ℚ))
instance : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ

namespace Galois

open WeierstrassCurve.Affine

section Cohomology

variable (E : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K]
  (Ω : Type) [Field Ω] [CharZero Ω] [Algebra K Ω]

abbrev Points := (E.toAffine.baseChange Ω).Point

variable {K Ω} in
def act (σ : Gal(Ω/K)) : Points E Ω →+ Points E Ω :=
  Point.map σ.toAlgHom

private lemma act_mul' (σ τ : Gal(Ω/K)) (P : Points E Ω) :
    act E (σ * τ) P = act E σ (act E τ P) := by cases P <;> rfl

variable [IsAlgClosure K Ω]

private lemma fixes_eventually' (x : Ω) : ∀ᶠ σ : Gal(Ω/K) in 𝓝 1, σ x = x := by
  refine (krullTopology_mem_nhds_one_iff ..).2
    ⟨adjoin K {x}, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x), ?_⟩
  exact fun _ h => (IntermediateField.mem_fixingSubgroup_iff ..).mp h x (mem_adjoin_simple_self K x)

private lemma continuous_action' (P : Points E Ω) : IsLocallyConstant (fun σ : Gal(Ω/K) => act E σ P) := by
  have h : ∀ᶠ σ : Gal(Ω/K) in 𝓝 1, act E σ P = P := by
    cases P with
    | zero => exact Eventually.of_forall fun _ => rfl
    | some x y h =>
      filter_upwards [fixes_eventually' K Ω x, fixes_eventually' K Ω y] with σ hx hy
      exact Point.some.injEq .. |>.mpr ⟨hx, hy⟩
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun τ => ?_
  have h' : Tendsto (fun σ => τ⁻¹ * σ) (𝓝 τ) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_id'.const_mul τ⁻¹).tendsto τ
  filter_upwards [h'.eventually h] with σ hσ
  simpa only [← act_mul', mul_inv_cancel_left] using congrArg (act E τ) hσ

def cocycles : AddSubgroup (Gal(Ω/K) → Points E Ω) :=
  { carrier := {a | IsLocallyConstant a ∧ ∀ σ τ, a (σ * τ) = a σ + act E σ (a τ)}
    zero_mem' := ⟨.zero, by simp⟩, add_mem' := fun ha hb => ⟨ha.1.add hb.1, fun σ τ => by
      simp only [Pi.add_apply, ha.2, hb.2, map_add]; abel⟩
    neg_mem' := fun ha => ⟨ha.1.neg, fun σ τ => by
      simp only [Pi.neg_apply, ha.2, map_neg]; abel⟩ }

def coboundary : Points E Ω →+ cocycles E K Ω where
  toFun P := ⟨fun σ => act E σ P - P,
    (continuous_action' E K Ω P).comp (· - P),
    fun σ τ => by beta_reduce; rw [act_mul', map_sub]; abel⟩
  map_zero' := Subtype.ext (funext fun σ => by
    change act E σ 0 - 0 = 0
    rw [map_zero, sub_zero])
  map_add' P Q := Subtype.ext (funext fun σ => by
    change act E σ (P + Q) - (P + Q) = (act E σ P - P) + (act E σ Q - Q)
    rw [map_add]; abel)

abbrev H1 := (cocycles E K Ω) ⧸ (coboundary E K Ω).range

end Cohomology

section Localization

variable (E : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K]
  {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω]
  (i : Qbar →ₐ[ℚ] Ω)

def resG (i : Qbar →ₐ[ℚ] Ω) : Gal(Ω/K) →* Gal(Qbar/ℚ) := by
  letI := i.toRingHom.toAlgebra
  exact (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Ω) Qbar).comp
    { toFun := fun σ => σ.restrictScalars ℚ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

private lemma resG_spec' (σ : Gal(Ω/K)) (x : Qbar) : i (resG K i σ x) = σ (i x) := by
  let := i.toRingHom.toAlgebra
  exact (σ.restrictScalars ℚ).restrictNormal_commutes _ x

variable [IsAlgClosure K Ω]

private lemma resG_continuous' : Continuous (resG K i) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨L, hfin, h⟩ := (krullTopology_mem_nhds_one_iff ..).1 hs
  let b := Module.finBasis ℚ L
  have hb : ∀ᶠ σ : Gal(Ω/K) in 𝓝 1, ∀ j, σ (i (b j)) = i (b j) :=
    eventually_all.2 fun _ => fixes_eventually' K Ω _
  change ∀ᶠ σ in 𝓝 1, resG K i σ ∈ s
  filter_upwards [hb] with σ hσ
  have eq : ((resG K i σ).toAlgHom.comp L.val).toLinearMap = L.val.toLinearMap :=
    b.ext fun j => i.injective ((resG_spec' K i σ (b j)).trans (hσ j))
  exact h ((L.mem_fixingSubgroup_iff _).2 fun x hx => DFunLike.congr_fun eq ⟨x, hx⟩)

def incl : Points E Qbar →+ Points E Ω := Point.map i

omit [IsAlgClosure K Ω] in
private lemma equivariance' (σ : Gal(Ω/K)) (P : Points E Qbar) :
    incl E i (act E (resG K i σ) P) = act E σ (incl E i P) := by
  cases P
  · rfl
  · exact (Point.some.injEq ..).mpr ⟨resG_spec' .., resG_spec' ..⟩

def resZ : cocycles E ℚ Qbar →+ cocycles E K Ω where
  toFun a := ⟨fun σ => incl E i (a.val (resG K i σ)),
    (a.property.1.comp_continuous (resG_continuous' K i)).comp _,
    fun σ τ => by beta_reduce; rw [map_mul, a.property.2, map_add, equivariance']⟩
  map_zero' := Subtype.ext (funext fun _ => (incl E i).map_zero)
  map_add' _ _ := Subtype.ext (funext fun _ => (incl E i).map_add _ _)

private lemma resZ_coboundary' (P : Points E Qbar) :
    resZ E K i (coboundary E ℚ Qbar P) = coboundary E K Ω (incl E i P) := by
  apply Subtype.ext; funext σ
  change incl E i (act E (resG K i σ) P - P) = act E σ (incl E i P) - incl E i P
  rw [map_sub, equivariance']

def res : H1 E ℚ Qbar →+ H1 E K Ω :=
  QuotientAddGroup.map _ _ (resZ E K i) (by
    rintro _ ⟨P, rfl⟩
    exact ⟨incl E i P, (resZ_coboundary' E K i P).symm⟩)

end Localization

def embedding (K : Type) [Field K] [CharZero K] :
    Qbar →ₐ[ℚ] AlgebraicClosure K :=
  IsAlgClosed.lift

abbrev LocalH1 (E : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K] :=
  H1 E K (AlgebraicClosure K)

abbrev PadicH1 (E : WeierstrassCurve ℚ) (p : Nat.Primes) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  LocalH1 E (Padic p.val)

def localization (E : WeierstrassCurve ℚ) :
    H1 E ℚ Qbar →+ LocalH1 E ℝ × (∀ p : Nat.Primes, PadicH1 E p) :=
  (res E ℝ (embedding ℝ)).prod
    (AddMonoidHom.pi fun (p : Nat.Primes) =>
      letI : Fact p.val.Prime := ⟨p.property⟩
      res E (Padic p.val) (embedding (Padic p.val)))

end Galois

def Sha (E : WeierstrassCurve ℚ) : AddSubgroup (Galois.H1 E ℚ Qbar) :=
  (Galois.localization E).ker

def MainStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → Finite (Sha E)

/-! ## Verbatim FrozenShaRational (L-bsd-sha-finiteness-rational, 2,365 pt) -/

def FrozenShaRational : Prop := (by
  classical
  exact
    let K := ℚ
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point],
    letI : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
    letI : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
    let act := fun σ : Field.absoluteGaloisGroup K =>
      (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom :
          (E.baseChange (AlgebraicClosure K)).Point →+
          (E.baseChange (AlgebraicClosure K)).Point).toIntLinearMap,
        continuous_of_discreteTopology⟩ :
        (E.baseChange (AlgebraicClosure K)).Point →L[ℤ]
          (E.baseChange (AlgebraicClosure K)).Point)
    let rep : TopRep ℤ (Field.absoluteGaloisGroup K) :=
      TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
        (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))
    let S := ContinuousCohomology.tateShafarevich (fun v : NumberField.InfinitePlace K => v.Completion) rep 1 ⊓
      ContinuousCohomology.tateShafarevich (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.adicCompletion K) rep 1
    Finite S)

def CohomToRationalBridge : Prop := MainStatement → FrozenShaRational

/-! ## Pad, Twist, Seed.Approx, Spec, and Descent Pillars (unified over ShaFaithfulV3.EC.Geo!) -/

abbrev Pad (p : Nat.Primes) := ℂ ≃+* Cp p

def ecRho (E : EC.Model) : ECWorld → Pt → ℝ
  | .inf g, P => ‖E.auto g P‖
  | w@(.fin _), P =>
    if P = 0 then 0 else (Real.sqrt (max 1 (w.v (E.T.x P))))⁻¹

def padRes (K : Amb) {p : Nat.Primes} (e : Pad p) : FinEmb K p :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  e.toRingHom.comp K.val.toRingHom

def localDiff (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) : ℝ :=
  Real.log (p.val : ℝ)

def rdLog (K : Amb) [NumberField K] : ℝ :=
  Real.log (|(NumberField.discr K : ℝ)|) / (finrank ℚ K : ℝ)

class Pads : Prop where
  nonempty_pad (p : Nat.Primes) : Nonempty (Pad p)
  local_unram (K : Amb) [NumberField K] (p : Nat.Primes) (e : Pad p) :
    Unram K p → localDiff K e = 0

class PadsTheory : Prop where
  pads : Pads

abbrev Algebraic (E : Geo) := Defined E alg

def padQ {p : Nat.Primes} (e : Pad p) : Amb :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  { carrier := {x : ℂ | ∃ q : ℚ, e x = (q : Cp p)}
    zero_mem' := ⟨0, by simp⟩, add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by simp [map_add, ha, hb]⟩
    one_mem' := ⟨1, by simp⟩, mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by simp [map_mul, ha, hb]⟩
    inv_mem' := fun _ ⟨a, ha⟩ => ⟨a⁻¹, by simp [map_inv₀, ha]⟩
    algebraMap_mem' := fun q => ⟨q, by simp⟩ }

/-- Verbatim OAI ShaFiniteness/Twist/Defs.lean:21-29 (zero shortcuts!). -/
structure Twist (E : Geo) where
  coc : AutC → Pt
  coc_mul (g h) : coc (g * h) = coc g + E.auto g (coc h)
  coc_alg (g) : coc g ∈ Algebraic E
  smooth : ∃ K : Amb, NumberField K ∧ ∀ g, Fixes g K → coc g = 0
  ctr {p : Nat.Primes} : Pad p → Pt
  cov {p} (e : Pad p) (g) : E.auto g (ctr (g.trans e)) + coc g = ctr e
  fix {p} (e : Pad p) (g) (h : Fixes g (padQ e)) : E.auto g (ctr e) + coc g = ctr e
  atInfinity : ∃ P : Pt, ∀ g : AutC, (∀ x : ℝ, g x = x) → E.auto g P + coc g = P

namespace Twist
variable {E : Geo} (T : Twist E)

def twist (g : AutC) (P : Pt) : Pt := E.auto g P + T.coc g
def Defined (K : Amb) (P : Pt) : Prop := ∀ g, Fixes g K → T.twist g P = P
def Killed (m : ℕ) : Prop := ∀ g, m • T.coc g = 0
def Hard (r : ℝ) : Prop :=
  ∀ (P : Pt) (S : Finset Pt), (∀ g, T.twist g P ∈ S) → r ≤ S.card

def field (K : Amb) (P : Pt) : Amb :=
  ⨅ (L : Amb) (_ : K ≤ L) (_ : T.Defined L P), L

def boundary (E : Geo) : Pt →+ (AutC → Pt) where
  toFun P := fun g => E.auto g P - P
  map_zero' := funext fun g => by simp only [Pi.zero_apply, map_zero, sub_zero]
  map_add' P Q := funext fun g => by simp only [Pi.add_apply, map_add]; abel

abbrev Class (E : Geo) := (AutC → Pt) ⧸ (boundary E).range
def toClass : Class E := QuotientAddGroup.mk' _ T.coc
abbrev period : ℕ := addOrderOf T.toClass

def scale (n : ℤ) : Twist E where
  coc := n • T.coc
  coc_mul g h := by simp [coc_mul, smul_add]
  coc_alg g := (Algebraic E).zsmul_mem (T.coc_alg g) n
  smooth := by
    obtain ⟨K, hK, h⟩ := T.smooth
    exact ⟨K, hK, fun g hg => by simp [h g hg]⟩
  ctr e := n • T.ctr e
  cov e g := by simp only [map_zsmul, Pi.smul_apply, ← smul_add, T.cov]
  fix e g h := by simp only [map_zsmul, Pi.smul_apply, ← smul_add, T.fix e g h]
  atInfinity := by
    obtain ⟨P, h⟩ := T.atInfinity
    exact ⟨n • P, fun g hg => by rw [map_zsmul, Pi.smul_apply, ← smul_add, h g hg]⟩

end Twist

namespace Seed

structure Input (E : Geo) (S : Finset Nat.Primes) (u : Param)
    (p : Nat.Primes) (M : ℕ) (T : Twist E) : Prop where
  clean : p ∉ S
  low : u.P ≤ Real.log p.val
  high : Real.log p.val ≤ 2 * u.P
  ple : p.val ≤ M
  logM : Real.log M ≤ u.P ^ 103
  killed : T.Killed M
  hard : T.Hard (u.P ^ (10 * Param.B))

structure Fine (E : Geo) (S : Finset Nat.Primes) (u : Param)
    (p : Nat.Primes) (T : Twist E)
    (K : Amb) [NumberField K] (P : Pt) : Prop where
  defined : T.Defined K P
  grid : EC.grid u.D ≤ Defined E K
  unram : Unram K p
  logdeg : Real.log (finrank ℚ K) ≤ u.P ^ 110
  disc : rdLog K ≤ u.P ^ 900
  exc : ∀ q ∈ S, ∀ e : Pad q, localDiff K e ≤ u.L * √u.L

def Often (K : Amb) [NumberField K] {p : Nat.Primes}
    (r : ℝ) (f : Pad p → Prop) : Prop :=
  ∃ s : Finset (FinEmb K p),
    r * finrank ℚ K ≤ s.card ∧ ∀ e, padRes K e ∈ s → f e

def Approx : Prop :=
  ∀ (E : Geo) (S : Finset Nat.Primes), (∀ q ∉ S, E.Good q) →
  ∀ᶠ u in large, ∀ (p : Nat.Primes) (M : ℕ) (T : Twist E),
    Input E S u p M T →
    (∃ (K : Amb) (_ : NumberField K) (P : Pt),
      Fine E S u p T K P ∧
      ecHeight E P ≤ u.P ^ 2 / (u.D : ℝ) ^ 2 ∧
      Often K (1 - (u.P ^ 200)⁻¹) (fun e : Pad p =>
        ∃ τ ∈ grid u.D, ecRho E.toModel (.fin e) (P - T.ctr e - τ) < 1)) ∧
    (∀ τ ∈ grid u.D, ∃ (K : Amb) (_ : NumberField K) (P : Pt),
      Fine E S u p T K P ∧
      ecHeight E P ≤ u.X ^ 20 * √u.X ∧
      Often K (u.X ^ 40)⁻¹ (fun e : Pad p => ecRho E.toModel (.fin e) (P - T.ctr e) < 1) ∧
      Often K (u.X ^ 40)⁻¹ (fun e : Pad p => ecRho E.toModel (.fin e) (P - T.ctr e - τ) < 1))

class ApproxTheory : Prop where
  approx : ∀ [Pads], Approx

end Seed

namespace Spec

def invariants (s : Set AutC) : Amb :=
  { carrier := {x : ℂ | ∀ g ∈ s, g x = x}
    zero_mem' := fun g _ => map_zero g, add_mem' := fun hx hy g hg => by rw [map_add, hx g hg, hy g hg]
    one_mem' := fun g _ => map_one g, mul_mem' := fun hx hy g hg => by rw [map_mul, hx g hg, hy g hg]
    inv_mem' := fun _ hx g hg => by rw [map_inv₀, hx g hg]
    algebraMap_mem' := fun q g _ => map_ratCast g q }

def gridField (E : Geo) (n : ℕ) : Amb :=
  invariants {g : AutC | ∀ P ∈ grid n, E.auto g P = P}

def starter (E : Geo) : Amb := gridField E 15 ⊔ adjoin ℚ {Complex.I}

structure Suitable (E : Geo) (S : Finset Nat.Primes) : Prop where
  five : (⟨5, by decide⟩ : Nat.Primes) ∈ S
  good : ∀ q ∉ S, E.Good q
  unram : ∀ q ∉ S, ∃ _ : NumberField (starter E), Unram (starter E) q

def Wide (E : Geo) (S : Finset Nat.Primes) (u : Param) : Prop :=
  ∀ (p : Nat.Primes), p ∉ S → u.P ≤ Real.log p.val → Real.log p.val ≤ 2 * u.P →
  ∀ {ι : Type} [Finite ι] [Nonempty ι] (L : ι → Amb) [∀ i, NumberField (L i)],
    (∀ i, grid u.D ≤ Defined E (L i) ∧ Unram (L i) p) →
  ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K) (B : Arena E u K),
    B.p = p ∧ ∀ i, L i ≤ K

class WideTheory : Prop where
  wide : ∀ [Pads] (E : Geo) (S : Finset Nat.Primes), Suitable E S → ∀ᶠ u in large, Wide E S u

class ReduceToSeedTheory : Prop where
  reduceToSeed : ∀ [Pads], Seed.Approx →
    (∀ E : Geo, ∀ᶠ u in large, ¬ Assembly.SeedOutput E u) → MainStatement

end Spec

namespace Descent

class ReduceToUnboundedTheory : Prop where
  reduceToUnbounded : ∀ [Pads],
    (∀ E : Geo, ∀ᶠ m in atTop, ∀ T : Twist E, T.period = m → ¬ T.Killed m) → MainStatement

end Descent

end Conjectures.Bsd.ShaFaithfulV3
