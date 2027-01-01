import Conjectures.LanglandsBridges.Assembly.MatrixJets
import Conjectures.LanglandsBridges.Assembly.AffineResidue
noncomputable section
namespace V1Assembly
open PowerSeries
variable (k : Type) [Field k]

def jetConstant : JetRing k 0 →+* k :=
  Ideal.Quotient.lift _ constantCoeff (by
    intro x hx
    apply X_dvd_iff.mp
    simpa using (trunc_zero k 0 x).mp (Ideal.Quotient.eq_zero_iff_mem.mpr hx))

theorem jetConstant_inj : Function.Injective (jetConstant k) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply bot_unique
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  change constantCoeff a = 0 at hx
  change truncJet k 0 a = 0
  rw [trunc_zero,pow_one,X_dvd_iff]
  exact hx

theorem jetConstant_frob (σ : k →+* k) (x : JetRing k 0) :
    jetConstant k (jetFrob k 0 σ x) = σ (jetConstant k x) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  change constantCoeff (PowerSeries.map σ a) = σ (constantCoeff a)
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]

def residualMatrix {M : Type} [Group M] {m : ℕ}
    (ρ : M →* Matrix (Fin m) (Fin m) (JetRing k 0)) :=
  MonoidHom.toHomUnits ((jetConstant k).mapMatrix.toMonoidHom.comp ρ)

variable (q : ℕ) {G : ℕ → Type} [∀ n, Group (G n)]
  (p : ∀ n, G (n+1) →* G n) (φ : ∀ n, G n →* G n)

def IntegralMatrices : Prop :=
  ∃ (m : ℕ) (σ : k →+* k) (P : Set (MvPolynomial (Fin m × Fin m) (PowerSeries k)))
    (ρ : ∀ n, G n →* Matrix (Fin m) (Fin m) (JetRing k n)),
    (∀ a, σ a = a^q) ∧ (∀ n, Function.Injective (ρ n)) ∧
    (∀ n x i j, ρ n (p n x) i j = jetRed k n (ρ (n+1) x i j)) ∧
    (∀ n x i j, ρ n (φ n x) i j = jetFrob k n σ (ρ n x i j)) ∧
    PrimeModel (matrixCoords (residualMatrix k (ρ 0))) ∧
    ∀ n (A : Matrix (Fin m) (Fin m) (JetRing k n)),
      (∀ f ∈ P, MvPolynomial.eval (fun a : Fin m × Fin m => A a.1 a.2)
        (MvPolynomial.map (truncJet k n) f) = 0) ↔ ∃ x, ρ n x = A


theorem integralLayers (law : TangentLaw) (hq : 1 < q) (chart : IntegralMatrices k q p φ) :
    (∀ n x, p n (φ (n+1) x) = φ n (p n x)) ∧
    (∃ (d : ℕ → ℕ) (e : ∀ n, (p n).ker ≃* Multiplicative (Fin (d n) → k)),
      ∀ n (x y : (p n).ker), φ (n+1) x.val = y.val →
        ∀ i, (e n y).toAdd i = ((e n x).toAdd i)^q) ∧
    ∃ (m : ℕ) (π : G 0 →* (Matrix (Fin m) (Fin m) k)ˣ), Function.Injective π ∧
      (∀ x i j, (π (φ 0 x)).val i j = ((π x).val i j)^q) ∧ PrimeModel (matrixCoords π) := by
  obtain ⟨m,σ,P,ρ,hσ,inj,red,fr,prime,im⟩ := chart
  obtain ⟨comp,eqv⟩ := jetCoordinates k q p φ law hq ⟨m,σ,P,ρ,hσ,inj,red,fr,im⟩
  refine ⟨comp,eqv,m,residualMatrix k (ρ 0),?_,?_,prime⟩
  · intro x y h
    apply inj 0
    apply Matrix.map_injective (jetConstant_inj k)
    exact congrArg Units.val h
  · intro x i j
    change jetConstant k (ρ 0 (φ 0 x) i j) = (jetConstant k (ρ 0 x i j))^q
    rw [fr,jetConstant_frob,hσ]
#print axioms integralLayers
end V1Assembly
