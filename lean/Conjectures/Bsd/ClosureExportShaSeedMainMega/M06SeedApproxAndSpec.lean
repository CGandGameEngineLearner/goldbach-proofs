import Conjectures.Bsd.ClosureExportShaSeedMainMega.M05TwistArenaSwitches

/-!
Pure no-sugar, transparent port of OAI.NumberTheory.ShaFiniteness.{Twist.Approx, Seed.Approx,
Spec.{Cube,Encoding,Reduction,Starter,Stage,Timing,Catalog,Main}, Descent.Bounded}
plus conditional pillar interfaces and top-level assembly lemma.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaSeedMainMega

open Filter NumberField Module Real IntermediateField
open Conjectures.Bsd.ShaSeedMainMega.EC
open scoped BigOperators

/-! ## Seed Approximation Interface (Twist.Approx + Seed.Approx) -/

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
      height E P ≤ u.P ^ 2 / (u.D : ℝ) ^ 2 ∧
      Often K (1 - (u.P ^ 200)⁻¹) (fun e : Pad p =>
        ∃ τ ∈ grid u.D, E.rho (.fin e) (P - T.ctr e - τ) < 1)) ∧
    (∀ τ ∈ grid u.D, ∃ (K : Amb) (_ : NumberField K) (P : Pt),
      Fine E S u p T K P ∧
      height E P ≤ u.X ^ 20 * √u.X ∧
      Often K (u.X ^ 40)⁻¹ (fun e : Pad p => E.rho (.fin e) (P - T.ctr e) < 1) ∧
      Often K (u.X ^ 40)⁻¹ (fun e : Pad p => E.rho (.fin e) (P - T.ctr e - τ) < 1))

class ApproxTheory : Prop where
  approx : ∀ [Pads], Approx

end Seed

/-! ## Spec Requests, Reduction, Starter, Wide, Timing, Catalog (Spec.*) -/

namespace Spec

structure Job (u : Param) where
  edge : Fin u.d → ℤ
  valid : IsEdge edge
  τ : u.Γ

def bitWeight {u : Param} (i : Fin u.d) : ℤ := 2 ^ (i : ℕ)

def Job.weight {u : Param} (j : Job u) : ℤ := ∑ i, j.edge i * bitWeight i

def Job.shift {u : Param} (j : Job u) (ℓ : Bool) : u.Γ := if ℓ then j.τ else 0

abbrev Requests (u : Param) := Fin u.d ⊕ Job u

def scale {u : Param} : Requests u → ℤ := Sum.elim bitWeight Job.weight

def mark {u : Param} : u.Γ →+ Pt :=
  (grid u.D).subtype.comp Grid.ofPair.toAddMonoidHom

def Stamp (E : Geo) {u : Param} {q : Nat.Primes} (e : Pad q) (T : Twist E) (P : Pt) (x : u.Γ) : Prop :=
  E.rho (.fin e) (P - T.ctr e - mark x) < 1

structure Row (u : Param) where
  i : Fin u.d
  c : ℤ
  bound : |c| ≤ u.W
  t : u.Γ

def Encodes {u : Param} {I : Type} [Fintype I] (r : I → Row u) : Prop :=
  ∀ x : u.Box, ∀ z : u.Γ, ∃ β : I → ℤ,
    (∀ k, |β k| ≤ u.r) ∧
    (∀ q, ∑ k, β k • (r k).c • q (r k).i = horiz q x) ∧
    (∑ k, β k • (r k).t = z)

structure Encoding (u : Param) where
  row : Fin u.cap → Row u
  encodes : Encodes row

structure Source (E : Geo) (S : Finset Nat.Primes) (u : Param) (p : Nat.Primes)
    (L : Amb) [NumberField L] : Prop where
  grid_le : grid u.D ≤ Defined E L
  unram : Unram L p
  logdeg : Real.log (finrank ℚ L) ≤ u.P ^ 110
  disc : rdLog L ≤ u.P ^ 900
  exc : ∀ q ∈ S, ∀ e : Pad q, localDiff L e ≤ u.L * √u.L

def gridField (E : Geo) (n : ℕ) : Amb :=
  invariants {g : AutC | ∀ P ∈ grid n, E.auto g P = P}

def starter (E : Geo) : Amb := gridField E 15 ⊔ adjoin ℚ {Complex.I}

structure Suitable (E : Geo) (S : Finset Nat.Primes) : Prop where
  five : (⟨5, by decide⟩ : Nat.Primes) ∈ S
  good : ∀ q ∉ S, E.Good q
  unram : ∀ q ∉ S, ∃ _ : NumberField (starter E), Unram (starter E) q

def loc (K : Amb) {p : Nat.Primes} (e : Pad p) : Amb := K ⊔ ur e

def stab (K : Amb) {p : Nat.Primes} (e : Pad p) : Subgroup (inertia e) :=
  (fixer K).subgroupOf (inertia e)

def idx (K : Amb) {p : Nat.Primes} (e : Pad p) : ℕ := (stab K e).index

def rad (K : Amb) {p : Nat.Primes} (e : Pad p) : ℝ :=
  Real.exp (-Real.log p.val / idx K e)

structure Uniform (K : Amb) {p : Nat.Primes} (e : Pad p) (x : ℂ) : Prop where
  mem : x ∈ loc K e
  norm :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖e x‖ = rad K e

def Opens (K : Amb) (p : Nat.Primes) (θ : ℂ) : Prop :=
  ∃ n : ℕ, ∀ (e : Pad p) (g : AutC), Uniform K e (g θ ^ n - 1)

structure Centered {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : Arena E u K) : Prop where
  iso (t) : (B.iso t).val = mark t
  act (σ) (t) : ∀ g : AutC, (∀ x : K, g x = σ x) → mark (B.action σ t) = E.auto g (mark t)

structure Ready {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : Arena E u K) (L : Amb) [NumberField L] : Prop where
  le : L ≤ K
  disc : rdLog L ≤ u.P ^ 900
  protect : ∀ q, B.Hot q → ¬ Unram L q →
    Opens K q (B.theta : ℂ) ∧ diffLog K q ≤ 2 * (Real.log q.val + u.P ^ 110)

structure Pole {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : Arena E u K) (Z : Set Pt) (b : Pt) : Prop where
  mem : b ∈ Defined E K
  tors : IsOfFinAddOrder b
  avoid : B.Avoid b
  add : ∀ z ∈ Z, B.Avoid (b + z)

def Wide (E : Geo) (S : Finset Nat.Primes) (u : Param) : Prop :=
  ∀ (p : Nat.Primes), p ∉ S → u.P ≤ Real.log p.val → Real.log p.val ≤ 2 * u.P →
  ∀ {ι : Type} [Finite ι] [Nonempty ι] (L : ι → Amb) [∀ i, NumberField (L i)],
    (∀ i, Source E S u p (L i)) →
  ∀ Z : Set Pt, Z.Finite → (∀ z ∈ Z, z ∈ Algebraic E) →
    ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K)
      (B : Arena E u K) (b : Pt),
      B.p = p ∧ Centered B ∧ Pole B Z b ∧ ∀ i, Ready B (L i)

structure Timing (S : Finset Nat.Primes) (u : Param) (p : Nat.Primes) (m : ℕ) : Prop where
  clean : p ∉ S
  low : u.P ≤ Real.log p.val
  high : Real.log p.val ≤ 2 * u.P
  ple : p.val ≤ m
  lo : u.P ^ 101 ≤ Real.log m
  hi : Real.log m ≤ u.P ^ 103

def targetHeight {u : Param} : Requests u → ℝ
  | .inl _ => u.P ^ 2 / (u.D : ℝ) ^ 2
  | .inr _ => u.X ^ 20 * √u.X

structure Catalog (E : Geo) (u : Param) where
  T : Twist E
  killed : T.Killed T.period
  L : Requests u → Amb
  nf : ∀ i, NumberField (L i)
  point : Requests u → Pt
  defined (i) : (T.scale (scale i)).Defined (L i) (point i)
  bound (i) : height E (point i) ≤ targetHeight i
  code : Encoding u

def Rates (E : Geo) {u : Param} (p : Nat.Primes) (T : Twist E) (L : Amb) [NumberField L] (P : Pt) :
    Requests u → Prop
  | .inl _ => Seed.Often L (1 - (u.P ^ 200)⁻¹)
      (fun e : Pad p => ∃ x : u.Γ, Stamp E e T P x)
  | .inr j => ∀ ℓ, Seed.Often L (u.X ^ 40)⁻¹ (fun e : Pad p => Stamp E e T P (j.shift ℓ))

def Catalog.Rated {E : Geo} {u : Param} (C : Catalog E u) (p : Nat.Primes) : Prop :=
  ∀ i, letI := C.nf i; Rates E p (C.T.scale (scale i)) (C.L i) (C.point i) i

def Supplied (E : Geo) (S : Finset Nat.Primes) (u : Param) : Prop :=
  ∀ (p : Nat.Primes) (T : Twist E), Timing S u p T.period → T.Killed T.period →
    ∃ C : Catalog E u, C.Rated p ∧ ∀ i, letI := C.nf i; Source E S u p (C.L i)

/-! ## Conditional Big-Block Closing Pillars -/

class WideTheory : Prop where
  wide : ∀ [Pads] (E : Geo) (S : Finset Nat.Primes), Suitable E S → ∀ᶠ u in large, Wide E S u

class ReduceToSeedTheory : Prop where
  reduceToSeed : ∀ [Pads], Seed.Approx →
    (∀ E : Geo, ∀ᶠ u in large, ¬ SeedOutput E u) → MainStatement

end Spec

namespace Descent

class ReduceToUnboundedTheory : Prop where
  reduceToUnbounded : ∀ [Pads],
    (∀ E : Geo, ∀ᶠ m in atTop, ∀ T : Twist E, T.period = m → ¬ T.Killed m) → MainStatement

end Descent

/-- Conditional assembly demonstrating how the exported closing pillars combine into MainStatement. -/
theorem main_of_seed_assembly [PadsTheory] [Seed.ApproxTheory] [Spec.ReduceToSeedTheory]
    (bad : ∀ E : Geo, ∀ᶠ u in large, ¬ SeedOutput E u) : MainStatement :=
  letI : Pads := PadsTheory.pads
  Spec.ReduceToSeedTheory.reduceToSeed Seed.ApproxTheory.approx bad

end Conjectures.Bsd.ShaSeedMainMega
