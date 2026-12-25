import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SourceIdx

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

def SubmoduleIndepCondition_2 : Prop := ∀ {Γ Δ Θ : Type} {T : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} {E : MixedSampleSpace → Θ}, Indep T Z → Loc E →
  ∃ g : mixedRenamingGroup, moveVar g T = T ∧ Indep (pairVariables (moveVar g E) T) Z

def PrimeNeZeroCondition_25 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {n : ℕ} {lam η e : ℝ} {Γ Δ : Type}
  (S : LamDenseIsDenseLamData submoduleInProof_29 n lam η) {Z : MixedSampleSpace → Γ} {T : MixedSampleSpace → Δ} {y : S.W.M.F} {r : submoduleInProof_29.M.F}, Loc Z → Loc T → IsFixedByStabilizer T y →
  (∀ g : mixedRenamingGroup, moveVar g Z = Z → dist r (S.evalEqZero_2 (g • y)) ≤ e) → dist r (S.evalEqZero_2 (projFixedByStabilizer Z y)) ≤ e

def PrimeNeZeroCondition_26 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
  [AddCommGroup Γ] {x y : (MixedSampleSpace → Γ) → W.M.F} {Z : MixedSampleSpace → Δ} {f : Δ → Γ} {z : W.M.F} {a b : ℝ}, Eqv x → IsCenteredEquivariant y → IsFixedByStabilizer Z z →
  DistSubmoduleCondition a x y → IndepDistCondition b y Z f z → IndepDistCondition (2 * a + 2 * b) x Z f z

def PrimeNeZeroCondition_49 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : PrimeDigitModel W} (L : GoodRuleTower D η l), NumberFieldLogHeightCondition p n l (toNNRealSubmodule_3 η l) (hiN η l) t J → ResidueGeometry.IsAdmissibleWindow p η l → j < n →
  1 ≤ ρ → EqvReflSubmoduleIndepSourceData l (toNNRealSubmodule_3 η l) (hiN η l) t (lowDigitExtension (L.G j)) (L.G j) (L.q j) ∧
    IsCenteredEquivariant (shiftProj W l fun E => ρ • L.q j E) ∧ Le (shiftProj W l fun E => ρ • L.q j E) fun E => l • L.G (j + 1) E

def PrimeNeZeroCondition_31 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j : ℕ} {l ρ : ℝ≥0}
  {t J η η' : ℝ} {D : PrimeDigitModel W} (L : GoodRuleTower D η' l), NumberFieldLogHeightCondition p n l (toNNRealSubmodule_3 η l) (hiN η l) t J → ResidueGeometry.IsAdmissibleWindow p η l →
  ResidueGeometry.IsAdmissibleWindow p η' l → 1 ≤ ρ → η = η' + 2 / ρ → j < n →
  ∃ q, EqvReflSubmoduleIndepSourceData l (toNNRealSubmodule_3 η l) (hiN η l) t (L.G (j + 1)) (L.G j) q ∧ Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E

def PrimeNeZeroCondition_37 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {j : ℕ} (θ : ℝ≥0)
  {y : PrimePowerFiltrationRule W (j + 1)} {y' : PrimePowerFiltrationRule W j}, 7 ≤ p → Eqv y → Eqv y' → ∃ y₄, EqvEqvCondition θ y y' y₄

def PrimeNeZeroCondition_42 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {j : ℕ} {l θ R : ℝ≥0} {t d π : ℝ}
  {x y q y₄ : PrimePowerFiltrationRule W (j + 1)} {x' y' : PrimePowerFiltrationRule W j}, 7 ≤ p → EqvReflSubmoduleIndepSourceData l θ R t x x' q → Eqv y → Eqv y' → EqvEqvCondition θ y y' y₄ →
  0 ≤ t → (∀ E E₂, IsUniformLocal (pairVariables E E₂) → radius (polynomialIff (eqvInProof_7 θ y y' E E₂)) ≤ π) →
  (DistSubmoduleCondition d (fun E => l • x E) y → DistSubmoduleCondition d (fun E => l • x' E) y' → DistSubmoduleCondition (6 * d + 2 * √(20 * l * t * π)) q y₄) ∧
  (DistSubmoduleCondition d y (fun E => l • x E) → DistSubmoduleCondition d y' (fun E => l • x' E) → DistSubmoduleCondition (6 * d + 2 * √(20 * l * t * π)) y₄ q)

def PrimeNeZeroCondition_2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {j : ℕ} {l : ℝ≥0} {d η η' ν : ℝ}
  {D : PrimeDigitModel W} (L : GoodRuleTower D η l) (L' : GoodRuleTower D η' l) {y : PrimePowerFiltrationRule W j}, ResidueGeometry.IsAdmissibleWindow p η l → ResidueGeometry.IsAdmissibleWindow p η' l →
  j * windowMass η ≤ 1 → j * windowMass η' ≤ 1 → Eqv y → DistSubmoduleCondition d (fun E => l • L'.G j E) y → (DistSubmoduleCondition d y fun E => l • L.G j E) →
  (∀ E, IsUniformLocal E → radius (polynomialIff (y E)) ≤ ν) → ∀ E, IsUniformLocal E →
  dist (y E) (l • L'.G j E) ^ 2 ≤ l ^ 2 * (j * (windowMass η - windowMass η')) + (d + ν) * (4 * l + (d + ν))

def PrimeNeZeroCondition_15 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {j : ℕ} {c : ℝ≥0} {x x' : PrimePowerFiltrationRule W j},
  IsCenteredEquivariant x → (Le x fun E => c • entropyFiltration W E) → IsCenteredEquivariant x' → ∀ A₁ A₂, IsUniformLocal (pairVariables A₁ A₂) → ∀ s : ℤ,
  pre c x (isHomogeneousMemAlgebraMap A₁ A₂ s) ⊞₂ pre c x' A₂ =
    c • entropyFiltration W (pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)) ⊞₂ (x (isHomogeneousMemAlgebraMap (down p j ∘ A₁) (down p j ∘ A₂) s) ⊞₂ x' (down p j ∘ A₂))

def PrimeNeZeroCondition_8 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {j : ℕ} {c : ℝ≥0} {x : PrimePowerFiltrationRule W j},
  IsCenteredEquivariant x → (Le x fun E => c • entropyFiltration W E) →
  IsCenteredEquivariant (pre c x) ∧ Le (pre c x) (fun E => c • entropyFiltration W E) ∧ ∀ x', IsCenteredEquivariant x' → Le x x' → Le (pre c x) (pre c x')

def PrimeNeZeroCondition_53 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {j : ℕ} {l θ R : ℝ≥0} {t : ℝ}
  {x q : PrimePowerFiltrationRule W (j + 1)} {x' : PrimePowerFiltrationRule W j}, 7 ≤ p → θ + R = 3 * l → EqvReflSubmoduleIndepSourceData l θ R t x x' q →
  EqvReflSubmoduleIndepSourceData l θ R t (lowDigitExtension x) (lowDigitExtension x') (pre R q)

def PrimeNeZeroCondition_52 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {j : ℕ} {l R ρ : ℝ≥0} {q : PrimePowerFiltrationRule W j},
  l ≤ ρ * R → IsCenteredEquivariant q → ∀ E, IsUniformLocal E → shiftProj W l (fun E => ρ • pre R q E) E = pre l (shiftProj W l fun E => ρ • q E) E

def PrimeNeZeroCondition_20 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {j : ℕ} {l : ℝ≥0} {η : ℝ}
  {D : PrimeDigitModel W} (L : GoodRuleTower D η l) (E : MixedSampleSpace → ZMod (p ^ j)), IsUniformLocal E → logHeightLeFinrank_3 L j j E = entropyFiltration W E

def PrimeNeZeroCondition_10 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n i j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : PrimeDigitModel W} (L : GoodRuleTower D η l), NumberFieldLogHeightCondition p n l (toNNRealSubmodule_3 η l) (hiN η l) t J → ResidueGeometry.IsAdmissibleWindow p η l → 1 ≤ ρ →
  i ≤ j → j < n → ∃ q, EqvReflSubmoduleIndepSourceData l (toNNRealSubmodule_3 η l) (hiN η l) t (logHeightLeFinrank_3 L (i + 1) (j + 1)) (logHeightLeFinrank_3 L i j) q ∧
    IsCenteredEquivariant (shiftProj W l fun E => ρ • q E) ∧ Le (shiftProj W l fun E => ρ • q E) fun E => l • logHeightLeFinrank_3 L i (j + 1) E

def PrimeNeZeroCondition_12 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {j Q : ℕ} [NeZero Q] {Δ : Type}
  (l : ℝ≥0) {J m : ℝ} {Z : MixedSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F}, LocLocValuationIdentitySourceData Z x a j m J → ∃ Y : PrimePowerFiltrationRule W j, EqvIndepCondition Z x a l Y

def PrimeNeZeroCondition_35 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : MixedSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : PrimePowerFiltrationRule W j}, NumberFieldLogHeightCondition p n l θ R t J → j ≤ n →
  LocLocValuationIdentitySourceData Z x a j m J → EqvIndepCondition Z x a l Y → PderivGtCondition Z x a j m J d → ∀ V : MixedSampleSpace → ℤ, Indep V Z → (∀ ω, 2 * |(V ω : ℝ)| ≤ m) →
  ∀ E, IsUniformLocal E → eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ V ω) ≤ J⁻¹ ^ 4 → dist (eqvIndep Z x a l V) (Y E) ≤ d + 1

def PrimeNeZeroCondition_32 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : MixedSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : PrimePowerFiltrationRule W j}, NumberFieldLogHeightCondition p n l θ R t J → j ≤ n →
  LocLocValuationIdentitySourceData Z x a j m J → EqvIndepCondition Z x a l Y → PderivGtCondition Z x a j m J d → DistSubmoduleCondition (d + 1) Y fun E => l • entropyFiltration W E

def PrimeNeZeroCondition_13 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : MixedSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y r : PrimePowerFiltrationRule W j}, NumberFieldLogHeightCondition p n l θ R t J → j ≤ n →
  LocLocValuationIdentitySourceData Z x a j m J → EqvIndepCondition Z x a l Y → IsCenteredEquivariant r → (Le r fun E => l • entropyFiltration W E) → idealMvPolynomial_2 Z x a r d → DistSubmoduleCondition (d + 1) r Y

def PrimeNeZeroCondition_46 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R ρ : ℝ≥0} {t J m d ν : ℝ} {Z : MixedSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y q : PrimePowerFiltrationRule W j}, NumberFieldLogHeightCondition p n l θ R t J →
  j ≤ n → LocLocValuationIdentitySourceData Z x a j m J → EqvIndepCondition Z x a l Y → IsCenteredEquivariant q → 1 ≤ ρ → (∀ E, IsUniformLocal E → radius (q E) ≤ 2 * ρ * l * t) →
  IsCenteredEquivariant (shiftProj W l q) → SubmoduleIndepCondition Z x a q m J d → (∀ E, IsUniformLocal E → radius (polynomialIff (Y E)) ≤ ν) →
  DistSubmoduleCondition (d + 1 + 2 * √(6 * ρ * l * t * ν)) Y (shiftProj W l q)

def PrimeNeZeroCondition_23 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j Q : ℕ} [NeZero Q]
  {l θ R : ℝ≥0} (ρ : ℝ≥0) {t J m e : ℝ} {X : MixedSampleSpace → ZMod Q} {a : W.M.F} {y : PrimePowerFiltrationRule W j}, NumberFieldLogHeightCondition p n l θ R t J → j ≤ n →
  LocLocValuationIdentitySourceData X id a j m J → Eqv y → (p : ℝ) ^ n ≤ m →
  (∀ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 4 / 2 → dist a (y.up n E) ≤ e) →
  PderivGtCondition X id (ρ • a) j m J (2 * ρ * e) ∧
  (∀ (r : PrimePowerFiltrationRule W j) (c : ℝ), Eqv r → Le r (fun E => l • entropyFiltration W E) → DistSubmoduleCondition c r (fun E => ρ • y E) →
    idealMvPolynomial_2 X id (ρ • a) r (c + 2 * ρ * e + 1)) ∧
  ∀ (q : PrimePowerFiltrationRule W j) (b : ℝ), DistSubmoduleCondition b y q → SubmoduleIndepCondition X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e))

def PrimeNeZeroCondition_19 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ}
  {D : PrimeDigitModel W} (L : GoodRuleTower D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : MvPolynomialReflMoveIntegerCases n q) {I : Finset MixedAlphabetIndex},
  NumberFieldLogHeightCondition p n l θ R t J → ResidueGeometry.IsAdmissibleWindow p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) →
  (∀ i < n, c.name i ∈ I) →
  HermiteCondition L c I 0 (toNNRealSubmodule_2 η l • entropyFiltration W fun ω (i : Fin n) => c.X i ω)

def PrimeNeZeroCondition_6 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {σ Γ : Type} [Fintype σ] [DecidableEq σ]
  {Z : σ → MixedSampleSpace → Γ} {x : σ → W.M.F} {s : Finset σ} {i : σ}, MutuallyIndependent Z → (∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (Z α) (x α)) → i ∈ s →
  boxSum s x = x i ⊞₂ boxSum (s.erase i) x

def PrimeNeZeroCondition_33 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j k : ℕ} {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : PrimeDigitModel W} (L : GoodRuleTower D η l) {c : Fin k → ℤ} {E : MixedSampleSpace → ZMod (p ^ n)} {Z : MixedSampleSpace → Δ} {y : Fin k → W.M.F},
  ResidueGeometry.IsAdmissibleWindow p η l → j ≤ n → (Function.Injective fun i => (c i : ZMod p)) → IsUniformLocal E → Indep E Z → (∀ v, IsFixedByStabilizer Z (y v)) →
  ∀ (α : ℝ≥0) (s : ℤ), hZImpl p c (fun v => α • (L.G j).up n E ⊞₂ y v) s = ((k : ℝ≥0) * α) • (L.G j).up n E ⊞₂ hZImpl p c y s

def PrimeNeZeroCondition_34 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j k : ℕ} {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : PrimeDigitModel W} (L : GoodRuleTower D η l) {c : Fin k → ℤ} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {Z : MixedSampleSpace → Δ} {y : Fin k → W.M.F}
  {x : ℤ → W.M.F}, ResidueGeometry.IsAdmissibleWindow p η l → j < n → 3 ≤ k → (Function.Injective fun i => (c i : ZMod p)) →
  IsUniformLocal (pairVariables E₁ E₂) → Indep (pairVariables E₁ E₂) Z → (∀ v, IsFixedByStabilizer Z (y v)) →
  (∀ s, x s = toNNRealSubmodule_2 η l • (L.G (j + 1)).up n (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ toNNRealSubmodule_2 η l • (L.G j).up n E₂) → ∀ s : ℤ,
  hZImpl p c (fun v => x (c v) ⊞₂ y v) s = hZImpl p c (fun v => x (c v)) s ⊞₂ hZImpl p c y s ∧
    dist (hZImpl p c (fun v => x (c v)) s) ((k : ℝ≥0) • x s) ^ 2 = hiEnd η l ^ 2 - lo η l ^ 2

def submoduleZMod_26 {N n : ℕ} (E : MixedSampleSpace → Fin (n + 1) → ZMod N) (i : Fin n) (v : ℤ) : MixedSampleSpace → Fin n → ZMod N :=
  fun ω a => if a = i then E ω a.castSucc + v * E ω i.succ else E ω a.castSucc

def PrimeNeZeroCondition_47 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n k : ℕ} {l : ℝ≥0} {t η : ℝ}
  {Δ : Type} {D : PrimeDigitModel W} (L : GoodRuleTower D η l) {c : Fin k → ℤ} {E : MixedSampleSpace → Fin (n + 1) → ZMod (p ^ n)} {Z : MixedSampleSpace → Δ}
  {y : Fin k → W.M.F} (i : Fin n), ResidueGeometry.IsAdmissibleWindow p η l → 0 < t → η ≤ t⁻¹ ^ 2 → 3 ≤ k → (l : ℝ) ≤ k →
  (Function.Injective fun a => (c a : ZMod p)) → IsUniformLocal E → Indep E Z → (∀ v, IsFixedByStabilizer Z (y v)) →
  dist ((k : ℝ≥0)⁻¹ • hZImpl p c (fun v => univInProof L n (submoduleZMod_26 E i (c v)) ⊞₂ y v) 0)
    (univInProof L n (submoduleZMod_26 E i 0) ⊞₂ (k : ℝ≥0)⁻¹ • hZImpl p c y 0) ≤ 2 / t

def PrimeNeZeroCondition_43 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : PrimeDigitModel W} (L : GoodRuleTower D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : MvPolynomialReflMoveIntegerCases n q) {I : Finset MixedAlphabetIndex}
  {u : W.M.F} (i : Fin n) (v : ℕ) {E : MixedSampleSpace → Fin (n + 1) → ZMod (p ^ n)}, NumberFieldLogHeightCondition p n l θ R t J → ResidueGeometry.IsAdmissibleWindow p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → (∀ i ≤ n, c.name i ∈ I) → IsFixedByStabilizer (submoduleSize I) u →
  HermiteCondition L c I δ u → (v : ℝ) ≤ J ^ 40 → IsUniformLocal E → Indep E (submoduleSize I) →
  dist (univInProof L n (submoduleZMod_26 (fun ω a => E ω a + submoduleInProof_2 _ (lieLeNorm (c.X a)) ω) i v) ⊞₂ (c.box i).g v • u)
    (univInProof L n (submoduleZMod_26 E i v) ⊞₂ (c.box i).g v • u) ≤ δ + 1 / 2

def PrimeNeZeroCondition_9 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n k : ℕ} {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : PrimeDigitModel W} (L : GoodRuleTower D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : MvPolynomialReflMoveIntegerCases n q) {I : Finset MixedAlphabetIndex}
  {u : W.M.F} (i : Fin n) (v : Fin k → ℕ), NumberFieldLogHeightCondition p n l θ R t J → ResidueGeometry.IsAdmissibleWindow p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → η ≤ t⁻¹ ^ 2 → (∀ i ≤ n, c.name i ∈ I) → IsFixedByStabilizer (submoduleSize I) u →
  HermiteCondition L c I δ u → 3 ≤ k → (l : ℝ) ≤ k → (∀ a, (v a : ℝ) ≤ J ^ 40) → (Function.Injective fun a => (v a : ZMod p)) →
  IsFixedByStabilizer (submoduleSize I) ((k : ℝ≥0)⁻¹ • hZImpl p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0) ∧
    HermiteCondition L c I (δ + 2) ((k : ℝ≥0)⁻¹ • hZImpl p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0)

def PrimeNeZeroCondition_24 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {l θ R : ℝ≥0}
  {t J m η δ e : ℝ} {D : PrimeDigitModel W} (L : GoodRuleTower D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : MvPolynomialReflMoveIntegerCases n q) {I : Finset MixedAlphabetIndex}
  {u : W.M.F}, NumberFieldLogHeightCondition p n l θ R t J → ResidueGeometry.IsAdmissibleWindow p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
  (∀ i, 2 ≤ q i) → (∀ i < n, c.name i ∈ I) → c.name n ∉ I → IsFixedByStabilizer (submoduleSize I) u → HermiteCondition L c I δ u →
  (∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) → m * J ^ 5 ≤ q n → (n : ℝ) ≤ J → ∀ (i : Fin n) (x : _ → ZMod (q i)),
  x ∘ submoduleSize (insert (c.name n) I) = c.X i →
  PderivGtCondition (submoduleSize (insert (c.name n) I)) x ((l / toNNRealSubmodule_2 η l) • u) (n - i) m J (4 * n * e) ∧
    idealMvPolynomial_2 (submoduleSize (insert (c.name n) I)) x ((l / toNNRealSubmodule_2 η l) • u) (fun E => l • L.G (n - i) E) (2 * δ)

end Arithmetic.E.DenseGeometryEstimates
