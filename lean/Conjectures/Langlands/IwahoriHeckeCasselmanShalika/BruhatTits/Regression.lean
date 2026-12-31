
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.AlcoveLength
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.GL2Tree
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.Lattices
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.Spheres
import Mathlib.RingTheory.LaurentSeries
import Mathlib.NumberTheory.Padics.RingHoms



namespace LFInfra.BruhatTits
namespace Regression
noncomputable section
open Weyl LFInfra.BruhatTits.Tree Matrix IsLocalRing

theorem shift_two : Weyl.length (shift 1) = 0 := by decide +kernel
theorem shift_three : Weyl.length (shift 2) = 0 := by decide +kernel

theorem length_two : Weyl.length (elem ![3,-1] (Equiv.swap 0 1)) = 3 := by
  decide +kernel

theorem length_three : Weyl.length (elem ![2,0,-1] (finRotate 3)) = 4 := by
  decide +kernel

theorem alcove_two : ![(1/2 : ℝ),0] ∈ alcove 2 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num at *

theorem alcove_three : ![(2/3 : ℝ),1/3,0] ∈ alcove 3 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num at *

theorem wall_three : separates (elem ![2,0,-1] (finRotate 3)) ⟨(0,2),2⟩ ∧
    ¬ separates (elem ![2,0,-1] (finRotate 3)) ⟨(0,2),3⟩ := by
  simp only [← mem_walls]
  decide +kernel

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

/-- An upper triangular example with a pole, not integral even up to GL₂(O)
basis changes without the central factor. -/
def sample (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    {π : R} (hp : Irreducible π) : G F :=
  central (uniform F hp ^ (-1 : ℤ)) * (embed F (shear (1 : R)) * ray F hp 3 * embed F (1 : G R))

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem sample_matrix :
    (sample F hp).val = !![(algebraMap R F π)⁻¹,algebraMap R F π ^ 2;
      0,algebraMap R F π ^ 2] := by
  have hn : algebraMap R F π ≠ 0 := (uniform F hp).ne_zero
  have hc : (central (uniform F hp ^ (-1 : ℤ))).val =
      diagonal (fun _ => (algebraMap R F π)⁻¹) := by rw [zpow_neg_one]; rfl
  rw [sample, map_one, mul_one, Units.val_mul,hc,Units.val_mul,ray_val]
  ext i j
  rw [diagonal_mul,mul_diagonal,GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp [shear] <;> field_simp

theorem sample_unique (w : Fin 2 → ℤ) :
    (Antitone w ∧ Cartan π (sample F hp) w) ↔ w = ![2,-1] := by
  have h := (normal_cartan hp (a := sample F hp) (-1) 3).mpr ⟨shear (1 : R),1,rfl⟩
  rw [show (-1 : ℤ) + ((3 : ℕ) : ℤ) = 2 by norm_num] at h
  have ha : Antitone ![(2 : ℤ),-1] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  exact ⟨fun hw => cartan_unique hp hw.1 ha hw.2 h,fun e => e.symm ▸ And.intro ha h⟩

abbrev O2 := PowerSeries (ZMod 2)
abbrev F2 := LaurentSeries (ZMod 2)

theorem cartan_laurent (w : Fin 2 → ℤ) :
    (Antitone w ∧ Cartan (PowerSeries.X : O2)
      (sample F2 (PowerSeries.irreducible_X (R := ZMod 2))) w) ↔ w = ![2,-1] :=
  sample_unique PowerSeries.irreducible_X w

theorem cartan_three (w : Fin 2 → ℤ) :
    (Antitone w ∧ Cartan ((3 : ℕ) : ℤ_[3])
      (sample ℚ_[3] (PadicInt.irreducible_p (p := 3))) w) ↔ w = ![2,-1] :=
  sample_unique PadicInt.irreducible_p w

theorem small_spheres {q : ℕ} [NeZero q] (e : ResidueField R ≃+* ZMod q) (x : Vertex R F) :
    Nat.card (Sphere hp x 1) = q + 1 ∧ Nat.card (Sphere hp x 2) = q * (q+1) := by
  have : Finite (ResidueField R) := Finite.of_equiv _ e.toEquiv.symm
  have h : Nat.card (ResidueField R) = q := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod q)
  exact ⟨(regular hp x).trans (congrArg (· + 1) h),by rw [sphere_two hp,h]⟩

theorem spheres_two (x : Vertex O2 F2) :
    Nat.card (Sphere PowerSeries.irreducible_X x 1) = 3 ∧
    Nat.card (Sphere PowerSeries.irreducible_X x 2) = 6 :=
  small_spheres PowerSeries.irreducible_X PowerSeries.residueFieldOfPowerSeries x

theorem spheres_three (x : Vertex ℤ_[3] ℚ_[3]) :
    Nat.card (Sphere (PadicInt.irreducible_p (p := 3)) x 1) = 4 ∧
    Nat.card (Sphere (PadicInt.irreducible_p (p := 3)) x 2) = 12 :=
  small_spheres PadicInt.irreducible_p PadicInt.residueField x

theorem spheres_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∀ x : Vertex ℤ_[5] ℚ_[5],
    Nat.card (Sphere (PadicInt.irreducible_p (p := 5)) x 1) = 6 ∧
    Nat.card (Sphere (PadicInt.irreducible_p (p := 5)) x 2) = 30 := by
  intro _ x
  exact small_spheres PadicInt.irreducible_p PadicInt.residueField x

end
end Regression
end LFInfra.BruhatTits
