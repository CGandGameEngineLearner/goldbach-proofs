import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.AddBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.ZMembership
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

section

noncomputable section
namespace ExplicitBounds.DepZMODTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section Degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (idealMvPowerSeries K dep)}
theorem depBound_6 (h : x ≤ y) : submoduleDep p dep K ω x ≤ submoduleDep p dep K ω y :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem submoduleDepBound_16 : submoduleDep p dep K ω x * submoduleDep p dep K ω y ≤ submoduleDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mulMemDep h h'

theorem powLeSubmoduleDep_2 (h : S ≤ submoduleDep p dep K ω x) (b : ℕ) : S ^ b ≤ submoduleDep p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powMemDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans submoduleDepBound_16

theorem powLeSubmoduleDep (h : S ≤ submoduleDep_3 p dep K ω x) (b : ℕ) : S ^ b ≤ submoduleDep_3 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powMemDep_5 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mulMemDep_4 h h')

theorem submoduleDepBound_17 (e f : ℕ) : (S * submoduleDep p dep K ω x) ^ e * submoduleDep p dep K ω y ^ f ≤
    S ^ e * submoduleDep p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' (powLeSubmoduleDep_2 le_rfl e) (powLeSubmoduleDep_2 le_rfl f)).trans submoduleDepBound_16)

theorem sLeZ {E b c : ℕ} (h : S ≤ submoduleDep p dep K ω y) (h' : S' ≤ submoduleDep p dep K ω y)
    (h'' : S'' ≤ submoduleDep p dep K ω y)
    (z₁ : S ^ E * submoduleDep p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * submoduleDep p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * submoduleDep p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * submoduleDep p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (idealMvPowerSeries K dep)}, T ≤ submoduleDep p dep K ω y →
      T * submoduleDep p dep K ω x ≤ submoduleDep p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans submoduleDepBound_16
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (powBoundInProof_776 (sup_le (w h) (w h')) (w h'') _ _).trans
    (sup_le ?_ ((submoduleDepBound_17 _ _).trans z₃))
  refine (mul_le_mul' (powBoundInProof_776 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((submoduleDepBound_17 _ _).trans z₁) ((submoduleDepBound_17 _ _).trans z₂)

end Degree
section depInProof_166
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n}
theorem nullIdentity (j : ℕ) :
    Arithmetic.null p _ n k r τ γ U (j + 1) = Arithmetic.null p _ n k r τ γ U j ⊔
    submoduleSubfield_20 p n k r τ γ U j :=
  rfl

theorem submoduleDepBound_13 (j : ℕ) : submoduleSubfield_20 p n k r τ γ U j ≤ submoduleDep p _ _ 1 k :=
  inf_le_left.trans inf_le_left

theorem arithmeticLeSubmoduleDep (j : ℕ) : Arithmetic.null p _ n k r τ γ U j ≤ submoduleDep p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => exact (nullIdentity j).le.trans (sup_le ih (submoduleDepBound_13 j))

theorem arithmeticLeZ (m : ℕ → ℕ)
    {Z : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, submoduleSubfield_20 p n k r τ γ U j ^ m j *
      submoduleDep p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    Arithmetic.null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * submoduleDep p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [nullIdentity]
    refine (mul_le_mul' (powBoundInProof_776 (arithmeticLeSubmoduleDep i) (submoduleDepBound_13 i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    have hk : ∀ (e : ℕ) (z : ℝ), submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k ^ e *
        submoduleDep p _ _ 1 z ≤ submoduleDep p _ _ 1 (e * k + z) :=
      fun e z => (mul_le_mul' (powLeSubmoduleDep_2 le_rfl e) le_rfl).trans submoduleDepBound_16
    refine sup_le ((mul_le_mul' le_rfl (hk _ _)).trans (ih _ fun j hj => ?_)) ?_
    · refine (mul_le_mul' le_rfl (depBound_6 (le_of_eq ?_))).trans (h j (by omega))
      push_cast
      ring
    · refine (mul_le_mul' le_rfl ((hk _ _).trans (depBound_6 ?_))).trans (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith

end depInProof_166
section CMFieldPropertiesImpl
variable {L V : Type} [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ)
    (y : V → L → ℤ)
def submoduleSubfield_28 (w : submoduleInProof_6 (Arithmetic.IhCases L V)) : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) :=
  (Arithmetic.ConstantTuple.submoduleSubmodule_3 p dep N y w).map (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype

variable {p dep N y}
theorem submoduleSubfieldIffSubmoduleDep {w : submoduleInProof_6 (Arithmetic.IhCases L V)} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep} : Q ∈
    submoduleSubfield_28 p dep N y w ↔
    ∃ h : Q ∈ submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N, (⟨Q, h⟩ : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N) ∈
        Arithmetic.ConstantTuple.submoduleSubmodule_3 p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

theorem submoduleSubfieldIdentity_6 (w w' : submoduleInProof_6 (Arithmetic.IhCases L V)) : submoduleSubfield_28 p dep N y (w ⊓ w') =
    submoduleSubfield_28 p dep N y w ⊔ submoduleSubfield_28 p dep N y w' :=
  Submodule.map_sup _ _ _

theorem qMemSubmoduleSubfield_4 {w : submoduleInProof_6 (Arithmetic.IhCases L V)} {l : List (submoduleInProof_6 (Arithmetic.IhCases L V))}
    {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep}
    (h : Q ∈ submoduleSubfield_28 p dep N y w) (hl : ∀ x ∈ l, Q ∈ submoduleSubfield_28 p dep N y x) : Q ∈
        submoduleSubfield_28 p dep N y (.submoduleInProof_45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h₁, h₂⟩ := submoduleSubfieldIffSubmoduleDep.1 (hl x List.mem_cons_self)
    obtain ⟨_, h₃⟩ := submoduleSubfieldIffSubmoduleDep.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact submoduleSubfieldIffSubmoduleDep.2 ⟨h₁, h₂, h₃⟩

end CMFieldPropertiesImpl
end ExplicitBounds.DepZMODTheory
