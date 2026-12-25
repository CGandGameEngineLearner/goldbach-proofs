module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.LiftingModels.HEIndGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {i j n : ℕ}

def zMod_84 (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (lowDigits p j) (polynomialIdentityIdentity_2 h)
theorem surjectiveZMod_2 (h : j ≤ n) : Function.Surjective (zMod_84 (p := p) h) := fun y =>
  (ZMod.castHom_surjective (pow_dvd_pow p h) y).imp fun x hx => (polynomialIdentityEqZMod h x).trans hx
theorem zModIff_6 (h : j ≤ n) (x : ZMod (p ^ n)) : zMod_84 h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (zMod_84 h), ← sub_zero x, ← polynomialIdentityIffCoeff h, sub_zero]
  rfl
theorem polynomialIdentityEqV (h : j ≤ n) (m : ℕ) : lowDigits p j (m : ZMod (p ^ n)) = m := by rw [polynomialIdentityEqZMod h, map_natCast]

variable {E E' : MixedSampleSpace → ZMod (p ^ n)}
theorem polynomialIdentity_4 (h : j ≤ n) (hE : IsUniformLocal E) : IsUniformLocal (lowDigits p j ∘ E) := hE.comp (polynomialIdentityZMod h)
theorem polynomialIdentity_8 (h : i ≤ n) (h' : j ≤ n) (hE : IsUniformLocal (pairVariables E E')) : IsUniformLocal (pairVariables (lowDigits p i ∘ E) (lowDigits p j ∘ E')) :=
  indepIff.2 ⟨polynomialIdentity_4 h hE.computableGt, polynomialIdentity_4 h' hE.snd,
    hE.pEqZero.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem polynomialIdentityIdentity_12 (h : j ≤ n) (E E' : MixedSampleSpace → ZMod (p ^ n)) :
    (lowDigits p j ∘ fun ω => E ω + E' ω) = fun ω => (lowDigits p j ∘ E) ω + (lowDigits p j ∘ E') ω := funext fun _ => polynomialIdentityIdentity_2 h _ _
theorem polynomialIdentityIdentity_25 (h : j ≤ n) (E E' : MixedSampleSpace → ZMod (p ^ n)) :
    (lowDigits p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (lowDigits p j ∘ E) ω + (p : ZMod (p ^ j)) * (lowDigits p j ∘ E') ω :=
  funext fun _ => by simp only [Function.comp_apply, polynomialIdentityIdentity_2 h, polynomialIdentityIdentity h, polynomialIdentityEqV h]

variable {x y : PrimePowerFiltrationRule W j}
theorem addIdentity_22 (h : i ≤ j) (h' : j ≤ n) (x : PrimePowerFiltrationRule W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => polynomialIdentityIdentity_5 h h' _)
theorem eqvTopEq (h : j ≤ n) (x : PrimePowerFiltrationRule W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) : x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (polynomialIdentityIffCoeff h _ _).2 (e ω))
theorem eqvTop (h : j ≤ n) (hx : IsCenteredEquivariant x) : IsCenteredEquivariant (x.up n) :=
  ⟨hx.eqv.comp (polynomialIdentityZMod h), fun _ hE => hx.isCentered _ (polynomialIdentity_4 h hE)⟩
theorem xLePow_3 (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  rw [PrimePowerFiltrationRule.up, polynomialIdentityIdentity_12 h]
  exact le _ _ (polynomialIdentity_8 h h hE)
theorem mulIdentity_112 (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, IsUniformLocal E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : IsUniformLocal E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨β', hβ⟩ := isUnitPolynomialIdentity h β.isUnit
  simpa only [PrimePowerFiltrationRule.up, Function.comp_def, polynomialIdentityIdentity h, hβ] using hx β' _ (polynomialIdentity_4 h hE)
theorem addIdentity_77 (h : j ≤ n)
    (hx : ∀ L L', IsUniformLocal (pairVariables L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L') (hE : IsUniformLocal (pairVariables E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  rw [PrimePowerFiltrationRule.up, polynomialIdentityIdentity_25 h]
  exact hx _ _ (polynomialIdentity_8 h h hE)
theorem labIdentity_4 (h : j ≤ n) (x y : PrimePowerFiltrationRule W j) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) :
    lab (x.up n) (y.up n) E₁ E₂ = lab x y (lowDigits p j ∘ E₁) (lowDigits p j ∘ E₂) := funext fun s => by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s =>
    refine congrArg (x · ⊞₂ _) (funext fun ω => ?_)
    simp only [onePointZMod, Function.comp_apply, polynomialIdentityIdentity_2 h, polynomialIdentityIdentity h, polynomialIdentityEqV h]

variable [W.IsDense]
theorem polynomialIdentityComputableGtGt (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • entropyFiltration W E) :
    Le (x.up n) fun E => ϱ • entropyFiltration W E := fun E E' hE => by
  rw [PrimePowerFiltrationRule.up, polynomialIdentityIdentity_12 h]
  exact addIdentity_10 hx le (polynomialIdentity_4 h hE.computableGt) (hE.pEqZero.mono (fun _ _ => congrArg _) fun _ _ e => e) (lowDigits p j)
theorem oneSmulEqv (h : j ≤ n) (hx : Eqv x) (le : Le x (entropyFiltration W)) : Le (x.up n) (entropyFiltration W) := by
  simpa only [one_smul] using polynomialIdentityComputableGtGt h hx (ϱ := 1) (by simpa only [one_smul] using le)
theorem polynomialIdentityIdentity_10 (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : IsUniformLocal E) :
    shiftProj W c (y.up n) E = shiftProj W c y (lowDigits p j ∘ E) :=
  hEIndGt (surjectiveZMod_2 h) hy c hE
theorem addIdentity_171 {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G) (hn : j + 1 ≤ n)
    {c ϱ : ℝ≥0} (hLamBound_3 : c ≤ ϱ) (hE : IsUniformLocal (pairVariables E E')) :
    projFixedByStabilizer E (c • entropyFiltration W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (lowDigitExtension G).up n E := by
  have hj := j.le_succ.trans hn
  have u := polynomialIdentity_8 hn hj hE
  have maps : ∀ x, zMod_84 hj x = 0 → zMod_84 hn (AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x) = 0 := fun x hx => by
    rw [zModIff_6] at hx ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left _ hx
  have gEqInl : ∀ y, zMod_84 hn y = 0 → ∃ x, zMod_84 hj x = 0 ∧ AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x = y :=
    fun y hy => by
      obtain ⟨t, rfl⟩ := (zModIff_6 hn y).1 hy
      exact ⟨p ^ j * t, (zModIff_6 hj _).2 (dvd_mul_right _ _), by rw [pow_succ', mul_assoc]; rfl⟩
  have fix : IsFixedByStabilizer (zMod_84 hj ∘ E') (ϱ • G.up n E') := (submoduleMatrixIsClosed _).1.smul ϱ _ (hG.isCenteredEquivariant.eqv.aevalEqU u.snd)
  have low : (fun ω => zMod_84 hn (E ω + AddMonoidHom.mulLeft (p : ZMod (p ^ n)) (E' ω))) =
      fun ω => (lowDigits p (j + 1) ∘ E) ω + up p j ((lowDigits p j ∘ E') ω) := funext fun ω => by
    rw [Function.comp_apply, Function.comp_apply, ← polynomialIdentityIdentity_5 j.le_succ hn, polynomialIdentityEqMul]
    exact congrFun (polynomialIdentityIdentity_25 hn E E') ω
  have drop := addIdentity_142 (surjectiveZMod_2 hn) (surjectiveZMod_2 hj) maps gEqInl hE c fix
  rw [low] at drop
  exact drop.trans (hG.addIdentity_122 h hLamBound_3 u)

end ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3
