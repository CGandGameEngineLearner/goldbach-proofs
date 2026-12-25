import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.EvalArithmeticLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.InlLogLeInlInr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.EvalIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.SubfieldSubmoduleDep

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework Arithmetic Arithmetic.E ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem nullBound {ι κ φ : Type} {n p : ℕ} [Fact p.Prime] {K : Type} [Field K] {k : ℕ}
    {r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n} :
    Monotone (null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem idealDistinct {α : Type} {q p n : ℕ} (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q)
    (y : α → ℤ) (e : α → ℕ) : ∃ w : α → ℤ, ZMODCondition q ((p : ℤ) ^ n) y e w := by
  have hc : IsCoprime (q : ℤ) p := (Nat.isCoprime_iff_coprime.2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpq (by exact_mod_cast h))).symm
  choose a b hab using fun l => (hc.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem constantTuple_2 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {AevalIdentitySubmoduleSystem : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (hJImpl : 0 < J) (hC : ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (hkill : ∀ z', ZMODCondition q ((p : ℤ) ^ n) (inlInr_43 n k q J z u)
        (inlLog n k q J τ z u) z' →
      ConstantTuple.NullSubfieldCondition n s (explicitBounds_17 k) p z' (mvPolynomialInProof_147 n k τ ρ u)
        (fun j f => X (inrInl_13 s j f)) g (inlInr_40 n k τ u) (explicitBounds_37 k γ)) :
    ConstantTuple.NullSubfieldCondition n s k p z ρ u g τ γ := by
  obtain ⟨z', hz'⟩ := idealDistinct (n := n) Fact.out hpq (inlInr_43 n k q J z u)
    (inlLog n k q J τ z u)
  suffices ∀ j ≤ s, ∀ P ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_51 p n ρ) τ γ
      (subfieldInProof_62 p n u g) j, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P = 0
    from this s le_rfl
  intro j
  induction j with
  | zero => rintro - P hP; rw [(Submodule.mem_bot _).1 hP, map_zero]
  | succ j ih =>
    intro hj P hP
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hP
    rw [map_add, ih (by omega) a ha, zero_add]
    obtain ⟨hle, mvPolynomialInProof_1019⟩ := mvPolynomialInProof_512 hn hι hκ hφ hnk hs hJImpl hC p
      (by omega) hb
    exact subfieldSubmoduleDep_2 k hn J z u τ hpq _ hle hz'
      (hkill z' hz' _ (nullBound (by omega : j + 1 ≤ s) mvPolynomialInProof_1019))

end ExplicitBounds.IntegerPointReduction
