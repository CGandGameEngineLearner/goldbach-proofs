module
public import Mathlib
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WittVectorIdentity

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

def elimInr {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (elimInr dep) := Subtype.instDecidableEq

theorem elimInrDep_11 {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (elimInr dep) :=
  Finite.of_injective (fun v : elimInr dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, hvImpl⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by simpa using h
    subst this; rfl

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (elimInr dep) := @Fintype.ofFinite _ (elimInrDep_11 dep)

abbrev idealMvPowerSeries (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (elimInr dep) K

abbrev ProjectiveVarietiesCondition {ι : Type} (dep : ι → ℕ) : Type := elimInr dep →₀ ℕ

abbrev Pt (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def natDegreeBound (v : elimInr dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def asIdealEqP (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * natDegreeBound p v) a

def mapDomainEqDegree [DecidableEq ι] (a : ProjectiveVarietiesCondition dep) (l : ι) : ℕ := Finsupp.weight (fun v : elimInr dep => if v.1.1 = l then p ^ v.1.2 else 0) a

section depInProof_152
variable (K : Type) [CommRing K] (dep)

def submoduleDep (ω : ι → ℝ) (γ : ℝ) : Submodule K (idealMvPowerSeries K dep) := restrictSupport K {a | asIdealEqP p ω a ≤ γ}
def submoduleDep_6 (ω : ι → ℝ) (γ : ℝ) : Submodule K (idealMvPowerSeries K dep) := restrictSupport K {a | asIdealEqP p ω a < γ}
def submoduleDep_3 (ω : ι → ℝ) (γ : ℝ) : Submodule K (idealMvPowerSeries K dep) := restrictSupport K {a | γ ≤ asIdealEqP p ω a}
def submoduleDep_7 (ω : ι → ℝ) (γ : ℝ) : Submodule K (idealMvPowerSeries K dep) := restrictSupport K {a | γ < asIdealEqP p ω a}
def submoduleDep_2 (ω : ι → ℝ) (γ : ℝ) : Submodule K (idealMvPowerSeries K dep) := restrictSupport K {a | asIdealEqP p ω a = γ}

abbrev submoduleDep_5 (T : ℝ) : Submodule K (idealMvPowerSeries K dep) := submoduleDep_6 p dep K 1 T

abbrev DualSubmoduleDepCarrier (T : ℝ) : Type := Module.Dual K (submoduleDep_5 p dep K T)

def natDegreeEqPolynomial (T : ℝ) (N : Submodule K (idealMvPowerSeries K dep)) : Submodule K (DualSubmoduleDepCarrier p dep K T) :=
  (N.comap (submoduleDep_5 p dep K T).subtype).dualAnnihilator
end depInProof_152

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : Pt p ι S) : idealMvPowerSeries K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def Pt.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : Pt p ι S) : Pt p ι S' :=
  fun l => WittVector.map f (z l)

variable (p dep) in
def aevalIdentity : Pt p ι (idealMvPowerSeries K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : elimInr dep) else 0

variable (p dep) in
def isRelPrimeBind : idealMvPowerSeries K dep →ₐ[K] idealMvPowerSeries (idealMvPowerSeries K dep) dep :=
  ev K dep (Pt.map (C : idealMvPowerSeries K dep →+* idealMvPowerSeries (idealMvPowerSeries K dep) dep) (aevalIdentity p dep K) + aevalIdentity p dep (idealMvPowerSeries K dep))

variable (p) in
def D (I : ProjectiveVarietiesCondition dep) : Module.End K (idealMvPowerSeries K dep) :=
  ((lcoeff (idealMvPowerSeries K dep) I).restrictScalars K).comp (isRelPrimeBind p dep K).toLinearMap

variable (dep) in
def algebraicIndependentEqZero (y : Pt p ι K) : idealMvPowerSeries K dep →ₐ[K] idealMvPowerSeries K dep :=
  ev K dep (Pt.map (C : K →+* idealMvPowerSeries K dep) y + aevalIdentity p dep K)

variable (dep) in
def submoduleDep_4 (y : Pt p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (idealMvPowerSeries K dep) :=
  (submoduleDep_7 p dep K ω θ).comap (algebraicIndependentEqZero dep K y).toLinearMap

variable (p) in
def wittVector_2 (y : ι → ℤ) : Pt p ι K := fun l => (y l : WittVector p K)

def Pt.valuationBound_3 {S : Type} [CommRing S] (i : ι → ℕ) (z : Pt p ι S) : Pt p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps

def valuationLtOne_2 [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0

def depInProof_17 (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

def elimInr_10 {n : ℕ} (v : Fin 6 × Fin n) : elimInr (depInProof_17 n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [depInProof_17, this]⟩

def elimInr_5 (n : ℕ) : elimInr (depInProof_17 n) := ⟨(6, 0), by simp [depInProof_17]⟩

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
