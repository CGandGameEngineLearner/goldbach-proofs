module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.PrimeZModWittVectorStabData

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Over
variable {Z Z' : Type} {L : Z → MatrixZModCondition M} {L' : Z' → MatrixZModCondition M} {φ φ' : mvPolynomialMatrix M}

def Over (L : Z → MatrixZModCondition M) (φ : mvPolynomialMatrix M) : Prop := ∀ ψ, (∀ z, (L z).CommuteIsHomogeneousCondition ψ) → Commute ψ φ

theorem Over.instMulIdentityCard (z : Z) (f : ℝ → K) : Over L ((L z).instMulIdentityCard f) := fun _ h => (h z f).symm
theorem Over.mul (h : Over L φ) (h' : Over L φ') : Over L (φ * φ') := fun ψ hψ => (h ψ hψ).mul_right (h' ψ hψ)
theorem Over.fderivIdentity {u : (mvPolynomialMatrix M)ˣ} (h : Over L u.1) : Over L u⁻¹.1 := fun ψ hψ => (h ψ hψ).units_inv_right

theorem Over.commuteInProof_6 (keep : ∀ z z', (L z).DifferentiableOnIccCondition (L' z').up ∧ (L z).DifferentiableOnIccCondition (L' z').totalDegreeIffEval) (h : Over L φ)
    (h' : Over L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => MatrixZModCondition.topStabIff (keep z z').1 (keep z z').2 f
end Over

section Action
variable {p n D : ℕ} [Fact p.Prime] {L : ZMod (p ^ n) → MatrixZModCondition M} {c c' : ℝ}

theorem _root_.ArithmeticProofFramework.PrimePowerModules.PrimeZModWittVectorStabData.over (u : PrimeZModWittVectorStabData L D c) (ξ : WittVector p K) : Over L (u.U ξ).1 :=
  fun ψ h => (u.mvPolynomialNeAeval ψ h).1 ξ

theorem _root_.ArithmeticProofFramework.PrimePowerModules.PrimeZModWittVectorStabData.stabInProof_10 (u : PrimeZModWittVectorStabData L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).MeasurableSetCellCondition T) : Stab (u.U ξ).1 T := ((u.adjoinLeSubmodule T h).1 ξ).1

theorem _root_.ArithmeticProofFramework.PrimePowerModules.PrimeZModWittVectorStabData.stabInProof_3 (u : PrimeZModWittVectorStabData L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).MeasurableSetCellCondition T) : Stab (u.U ξ)⁻¹.1 T := ((u.adjoinLeSubmodule T h).1 ξ).2

def _root_.ArithmeticProofFramework.PrimePowerModules.PrimeZModWittVectorStabData.mono (u : PrimeZModWittVectorStabData L D c) (h : c ≤ c') : PrimeZModWittVectorStabData L D c' :=
  { u with
    castGtDistinct := fun ξ ε => (u.castGtDistinct ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end Action

theorem commuteInProof_8 {φ e : mvPolynomialMatrix M} (he : e * e = e) (h : Stab φ (integrableGtNorm e)) (h' : Stab φ (integrableGtNorm (1 - e))) :
    Commute φ e := by
  have h₁ : e * (φ * e) = φ * e := (mulIff he).1 ((mulIdentity_48 φ e).trans_le h)
  have h₂ : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (mulIff (IsIdempotentElem.one_sub he)).1 ((mulIdentity_48 φ _).trans_le h')
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm

section Prod
variable {σ : Type}

theorem prodIdentity_80 {A : Type} [Monoid A] {f g : σ → A} (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) : (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have mvPolynomialNeAeval : Commute (g β) (l.map f).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      exact h β β' fun e => hβ (e ▸ hβ')
    simp only [List.map_cons, List.prod_cons, ih hl]
    rw [mul_assoc, ← mul_assoc (g β), mvPolynomialNeAeval.eq, mul_assoc, mul_assoc]

theorem stabProd {f : σ → mvPolynomialMatrix M} {S : M.Sub Unit} (h : ∀ β, Stab (f β) S) (l : List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact .ackMembership S
  | cons β l ih => exact (h β).mul ih

theorem prodInProof_3 {f : σ → mvPolynomialMatrix M} {x : M.F} {c : ℝ} (h : ∀ β, LocSubmoduleCondition_2 (f β) x x c) (l : List σ) :
    LocSubmoduleCondition_2 (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using LocSubmoduleCondition_2.subZeroSubmoduleSystem fun a => Stab.ackMembership (x.step a)
  | cons β l ih => simpa [add_mul, add_comm] using (h β).mul ih

variable [Fintype σ]

def univToList {A : Type} [Monoid A] (f : σ → A) : A := (Finset.univ.toList.map f).prod

theorem oneIdentity_48 {A : Type} [Monoid A] : univToList (fun _ : σ => (1 : A)) = 1 := by simp [univToList]

variable {Z : σ → Type} {L : ∀ β, Z β → MatrixZModCondition M}
  (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).DifferentiableOnIccCondition (L β' z').up ∧ (L β z).DifferentiableOnIccCondition (L β' z').totalDegreeIffEval)
include keep

theorem mulIdentity_210 {f g : σ → mvPolynomialMatrix M} (hf : ∀ β, Over (L β) (f β)) (hg : ∀ β, Over (L β) (g β)) :
    univToList f * univToList g = univToList fun β => f β * g β :=
  (prodIdentity_80 (fun β β' h => (hg β).commuteInProof_6 (keep β β' h) (hf β')) (Finset.nodup_toList _)).symm

def valInvMulIdentity (u : σ → (mvPolynomialMatrix M)ˣ) (hu : ∀ β, Over (L β) (u β).1) : (mvPolynomialMatrix M)ˣ where
  val := univToList fun β => (u β).1
  inv := univToList fun β => (u β)⁻¹.1
  val_inv := by simp only [mulIdentity_210 keep hu fun β => (hu β).fderivIdentity, Units.mul_inv, oneIdentity_48]
  inv_val := by simp only [mulIdentity_210 keep (fun β => (hu β).fderivIdentity) hu, Units.inv_mul, oneIdentity_48]
end Prod

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
