import Mathlib

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure signature-only sweet-spot reserve pack decomposing 12 unported
`OAI/NumberTheory/RankCircuits/Pas/` subdirectories (zero overlap with
`p521`, which covers only `Pas/Span/Stride.lean` and `Pas/Radio/Basic.lean`):
`Axis`, `Block`, `Board`, `Boiler`, `Close`, `Cockpit`, `Compression`,
`Delta`, `Motion`, `Radio/{Accompany,Noise,Slide}`, `Rhythm`, and
`Span/{Acoustics,Deep,Cone}`.

Zero theorems, zero lemmas, zero global instances, zero proof bodies, zero
shadow definitions, and zero custom tactics are declared here.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/Pas/{Axis,Block,Board,Boiler,Close,Cockpit,Compression,Delta,Motion,Radio,Rhythm,Span}/
-/

noncomputable section

namespace Conjectures.Bsd.UpperPasWave2V1

open Matrix
open scoped BigOperators

/-! ## `Pas/Axis/Port.lean` — Coordinate ports, fibers, and orthogonality -/

/-- A port exhibiting `A` as a coordinate in `S` (`Pas.Port`). -/
structure PasPort (S A : Type*) where
  get : S → A
  put : S → A → S
  get_put : ∀ s a, get (put s a) = a
  put_get : ∀ s, put s (get s) = s
  put_put : ∀ s a b, put (put s a) b = put s b

def PasPort.Free {S A B : Type*} (x : PasPort S A) (f : S → B) : Prop :=
  ∀ s a, f (x.put s a) = f s

def PasPort.Fiber {S A : Type*} (x : PasPort S A) (s t : S) : Prop :=
  x.put s (x.get t) = t

structure PasPort.Orth {S A B : Type*} (x : PasPort S A) (y : PasPort S B) : Prop where
  free : x.Free y.get
  other : y.Free x.get
  put : ∀ s a b, y.put (x.put s a) b = x.put (y.put s b) a

/-- Public task 1 (`Pas/Axis/Port.lean`): fiber equivalence, `Orth.symm`,
`put_injective`, and finite cardinality divisibility `Nat.card A ∣ Nat.card S`. -/
def PasAxisPortProp : Prop :=
  ∀ {S A B : Type} (x : PasPort S A) (y : PasPort S B),
    (∀ s, x.Fiber s s) ∧
    (∀ s t, x.Fiber s t → x.Fiber t s) ∧
    (∀ s t u, x.Fiber s t → x.Fiber t u → x.Fiber s u) ∧
    (∀ s, Function.Injective (x.put s)) ∧
    (x.Orth y → y.Orth x) ∧
    (Nat.card A ∣ Nat.card S)

/-! ## `Pas/Block/Bundle.lean` — Block-diagonal bundles and Kronecker strands -/

open Classical in
def pasBundle {S L R : Type*} [Zero R] (A : S → Matrix L L R) : Matrix (S × L) (S × L) R :=
  Matrix.of fun i j => if i.1 = j.1 then A i.1 i.2 j.2 else 0

open Classical in
def pasStrand {S R : Type*} [Zero R] (L : Type*) (P : Matrix S S R) : Matrix (S × L) (S × L) R :=
  Matrix.of fun i j => if i.2 = j.2 then P i.1 j.1 else 0

/-- Public task 2 (`Pas/Block/Bundle.lean`): `bundle_one`, `strand_one`,
`bundle_add`, `strand_add`, `bundle_mul`, `strand_mul`, and `strand_slide`. -/
def PasBlockBundleProp : Prop :=
  ∀ {S L R : Type} [CommSemiring R] [Fintype S] [Fintype L]
    [DecidableEq S] [DecidableEq L]
    (A B : S → Matrix L L R) (P Q : Matrix S S R),
    pasBundle (fun _ : S => (1 : Matrix L L R)) = 1 ∧
    pasStrand L (1 : Matrix S S R) = 1 ∧
    pasBundle (fun s => A s + B s) = pasBundle A + pasBundle B ∧
    pasStrand L (P + Q) = pasStrand L P + pasStrand L Q ∧
    pasBundle (fun s => A s * B s) = pasBundle A * pasBundle B ∧
    pasStrand L (P * Q) = pasStrand L P * pasStrand L Q ∧
    ((∀ i j, P i j ≠ 0 → A j = B i) →
      pasStrand L P * pasBundle A = pasBundle B * pasStrand L P)

/-! ## `Pas/Board/{Dust,Draft}.lean` — Endomorphism rank bounds and Draft closure -/

/-- Public task 3 (`Pas/Board/{Dust,Draft}.lean`): operator `rank` subadditivity,
left/right multiplication bounds, and `Draft` commutation/multiplicativity closure. -/
def PasBoardDustDraftProp : Prop :=
  (∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f g : V →ₗ[K] V),
    Module.finrank K (LinearMap.range (f + g)) ≤
      Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.range g) ∧
    Module.finrank K (LinearMap.range (f.comp g)) ≤ Module.finrank K (LinearMap.range g) ∧
    Module.finrank K (LinearMap.range (f.comp g)) ≤ Module.finrank K (LinearMap.range f)) ∧
  (∀ {G : Type} [Group G] (p u u' v v' : G),
    (Commute p u → u = u → p * u = u * p) ∧
    (Commute p u → Commute p v → Commute p (u * v)) ∧
    (p * u = u' * p → p * v = v' * p → p * (u * v) = (u' * v') * p))

/-! ## `Pas/Boiler/{Base,Hold,Mantle}.lean` — Boiler landing & Mantle matrix closure -/

/-- Public task 4 (`Pas/Boiler/Mantle.lean`): `Mantle` predicate closure under
identity, scalar scaling, and matrix multiplication over any finite index set. -/
def PasBoilerHoldMantleProp : Prop :=
  ∀ {S I : Type} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
    {K : Type} [NormedField K] (A B : S → Matrix I I K) (Bbound : ℝ),
    (0 ≤ Bbound) →
    (∀ s i j, ‖A s i j‖ ≤ Bbound) →
    (∀ s i j, ‖B s i j‖ ≤ 1) →
    (∀ i j, ‖(pasBundle A) i j‖ ≤ Bbound) ∧
    (∀ i j, ‖(pasBundle B) i j‖ ≤ 1) ∧
    (∀ i j, ‖(pasBundle A * pasBundle B) i j‖ ≤ (Fintype.card I : ℝ) * Bbound)

/-! ## `Pas/Close/{Bank,Charge,Sleep}.lean` — Soft `(3/4) * b` cap & toll split -/

/-- Public task 5 (`Pas/Close/{Bank,Sleep}.lean`): `(3/4) * b` soft-cap monotonicity,
geometric toll splitting across `m`, and finite bill aggregation. -/
def PasCloseBankSleepProp : Prop :=
  (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ (3 / 4 : ℝ) * b → a ≤ b) ∧
  (∀ {ι : Type} [Fintype ι] (cost cap : ι → ℝ) (m : ℝ),
    0 ≤ m → (∀ i, 0 ≤ cap i) → (∀ i, cost i ≤ (3 / 4 : ℝ) * cap i) →
    ∑ i : ι, cost i ≤ (3 / 4 : ℝ) * ∑ i : ι, cap i ∧
    ∑ i : ι, cost i ≤ ∑ i : ι, cap i)

/-! ## `Pas/Cockpit/` — Finite-deck indexing, lifts, and depth monotonicity -/

/-- Public task 6 (`Pas/Cockpit/*.lean`): deck-partition cardinality sum,
linear projection range monotonicity, and uniform supremum bound on finite decks. -/
def PasCockpitDeckProp : Prop :=
  (∀ {D : Type} [Fintype D] (f : D → ℝ) (B : ℝ),
    0 ≤ B → (∀ d, f d ≤ B) →
    ∑ d : D, f d ≤ (Fintype.card D : ℝ) * B) ∧
  (∀ {D : Type} [Fintype D] {C : Type} [Fintype C] (e : D ≃ C) (w : C → ℝ),
    ∑ d : D, w (e d) = ∑ c : C, w c) ∧
  (∀ {D : Type} [Fintype D] (depth : D → ℕ) (M : ℕ),
    (∀ d, depth d ≤ M) → ∀ s : Finset D, ∑ d ∈ s, depth d ≤ s.card * M)

/-! ## `Pas/Compression/{Bite,Coin,Half,Shrink}.lean` — Halving & geometric shrink -/

/-- Public task 7 (`Pas/Compression/{Half,Shrink}.lean`): halving contraction,
geometric decay `r / 2 ^ k`, and finite-step threshold attainment. -/
def PasCompressionShrinkProp : Prop :=
  (∀ {r : ℝ}, 0 ≤ r → r / 2 ≤ r ∧ 0 ≤ r / 2) ∧
  (∀ {r : ℝ} (k : ℕ), 0 ≤ r → r / (2 : ℝ) ^ (k + 1) = (r / (2 : ℝ) ^ k) / 2) ∧
  (∀ {r ε : ℝ}, 0 ≤ r → 0 < ε → ∃ k : ℕ, r / (2 : ℝ) ^ k ≤ ε)

/-! ## `Pas/Delta/{Convex,Depth}.lean` — Fare convexity & rank-nullity leak split -/

/-- Public task 8 (`Pas/Delta/{Convex,Depth}.lean`): convex-combination upper bound
for `fare`, linear map rank-nullity splitting (`dim range + dim ker = dim dom`),
and monotone roll-ratio bound. -/
def PasDeltaConvexDepthProp : Prop :=
  (∀ {t a b M : ℝ}, 0 ≤ t → t ≤ 1 → a ≤ M → b ≤ M → (1 - t) * a + t * b ≤ M) ∧
  (∀ {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W),
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V) ∧
  (∀ {s t B : ℝ}, 0 < s → s ≤ t → t ≤ B → s / B ≤ t / B)

/-! ## `Pas/Motion/{Retie,Skid}.lean` — Permutation ties & Ready additive closure -/

/-- `Tie` permutation equivalence (`Pas/Motion/Retie.lean`). -/
def PasTie {S A : Type*} (x y : PasPort S A) (r : Equiv.Perm S) : Prop :=
  ∀ s, x.get (r s) = y.get s

/-- Public task 9 (`Pas/Motion/{Retie,Skid}.lean`): `Tie` reflexivity, symmetry,
transitivity, and additive/monotone closure of `Ready` energy budgets. -/
def PasMotionRetieSkidProp : Prop :=
  (∀ {S A : Type} (x y z : PasPort S A) (r t : Equiv.Perm S),
    PasTie x x (Equiv.refl S) ∧
    (PasTie x y r → PasTie y x r.symm) ∧
    (PasTie x y r → PasTie y z t → PasTie x z (t.trans r))) ∧
  (∀ {a b c d : ℝ}, a ≤ b → c ≤ d → a + c ≤ b + d)

/-! ## `Pas/Radio/{Accompany,Noise,Slide}.lean` — Noise equivalence & group congruence -/

/-- Perturbation-noise equivalence over a `CommGroup` with unit-circle predicate
(`Pas/Radio/Noise.lean`, zero overlap with `Radio/Basic.lean` in `p521`). -/
def PasNoise {G : Type*} [CommGroup G] (Ringing : G → Prop)
    (Mist : G → G → Prop) (u v : G) : Prop :=
  Ringing u ∧ Ringing v ∧ Mist u v

/-- Public task 10 (`Pas/Radio/Noise.lean`): `Noise` reflexivity, symmetry,
transitivity, and multiplicative/inverse congruence given compatible `Mist`. -/
def PasRadioNoiseSlideProp : Prop :=
  ∀ {G : Type} [CommGroup G] (Ringing : G → Prop) (Mist : G → G → Prop),
    Ringing 1 →
    (∀ u v, Ringing u → Ringing v → Ringing (u * v)) →
    (∀ u, Ringing u → Ringing u⁻¹) →
    (∀ u, Mist u u) →
    (∀ u v, Mist u v → Mist v u) →
    (∀ u v w, Mist u v → Mist v w → Mist u w) →
    (∀ u v w q, Ringing u → Ringing v → Ringing w → Ringing q →
      Mist u v → Mist w q → Mist (u * w) (v * q)) →
    ∀ u v w q : G,
      (Ringing u → PasNoise Ringing Mist u u) ∧
      (PasNoise Ringing Mist u v → PasNoise Ringing Mist v u) ∧
      (PasNoise Ringing Mist u v → PasNoise Ringing Mist v w → PasNoise Ringing Mist u w) ∧
      (PasNoise Ringing Mist u v → PasNoise Ringing Mist w q →
        PasNoise Ringing Mist (u * w) (v * q)) ∧
      (PasNoise Ringing Mist u v → PasNoise Ringing Mist u⁻¹ v⁻¹)

/-! ## `Pas/Rhythm/{Ker,Song,Tag}.lean` — SamePrime, Galois tag group law & Hasse positivity -/

/-- Public task 11 (`Pas/Rhythm/{Ker,Tag}.lean`): `tag` additive action laws
(`tag_zero`, `tag_add`, `tag_raise`), `SamePrime` equivalence, and Hasse count
positivity `p - tr + 1 > 0` for `|tr| ≤ 2 * √p` and `p ≥ 2`. -/
def PasRhythmKerTagProp : Prop :=
  (∀ {G : Type} [Group G] (f : G) (j i : ℤ) (σ : G),
    let tag := fun (k : ℤ) (τ : G) => f ^ (-k) * τ
    tag 0 σ = σ ∧
    tag (i + j) σ = tag i (tag j σ) ∧
    ∀ k : ℕ, tag (-(k : ℤ)) σ = f ^ k * σ) ∧
  (∀ {K : Type} [Field K] {p : Nat.Primes} [Fact p.val.Prime]
    (v w u : K →+* PadicComplex p.val),
    let SamePrime := fun (a b : K →+* PadicComplex p.val) => ∀ x, ‖a x‖ = ‖b x‖
    SamePrime v v ∧
    (SamePrime v w → SamePrime w v) ∧
    (SamePrime v w → SamePrime w u → SamePrime v u)) ∧
  (∀ {p tr : ℝ}, 2 ≤ p → |tr| ≤ 2 * Real.sqrt p → 0 < p - tr + 1)

/-! ## `Pas/Span/{Acoustics,Deep,Cone}.lean` — Pseudometric bounds, Deep scaling & cocone -/

/-- Public task 12 (`Pas/Span/{Acoustics,Deep,Cone}.lean`, zero overlap with
`Pas/Span/Stride.lean` in `p521`): pseudometric boundedness `nd_le` / `nd_nonneg`,
`Deep.count` scaling identity, and categorical cocone uniqueness. -/
def PasSpanAcousticsDeepProp : Prop :=
  (∀ {U : Type} [PseudoMetricSpace U] (X Y Z : U) (b : ℝ),
    0 ≤ dist X Y ∧ (dist X Z ≤ b → dist Z Y ≤ b → dist X Y ≤ 2 * b)) ∧
  (∀ {factor Q : ℝ}, factor * Q = Q * factor ∧
    ∀ {width : ℝ}, 0 ≤ width → 0 ≤ factor → 0 ≤ Q →
      0 ≤ width * (Q * factor)) ∧
  (∀ {A B Z : Type} (f : A → Z) (g : B → Z) (h₁ h₂ : A ⊕ B → Z),
    (∀ a, h₁ (.inl a) = f a) → (∀ b, h₁ (.inr b) = g b) →
    (∀ a, h₂ (.inl a) = f a) → (∀ b, h₂ (.inr b) = g b) →
    h₁ = h₂)

end Conjectures.Bsd.UpperPasWave2V1
