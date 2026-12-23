import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_001
import Conjectures.CenterManuscripts.BaysDagger.B_002
import Conjectures.CenterManuscripts.BaysDagger.B_003
import Conjectures.CenterManuscripts.BaysDagger.B_004
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_007
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_010
import Conjectures.CenterManuscripts.BaysDagger.B_011
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_015
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_017
import Conjectures.CenterManuscripts.BaysDagger.B_018
import Conjectures.CenterManuscripts.BaysDagger.B_019
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_021
import Conjectures.CenterManuscripts.BaysDagger.B_022
import Conjectures.CenterManuscripts.BaysDagger.B_023
import Conjectures.CenterManuscripts.BaysDagger.B_024
import Conjectures.CenterManuscripts.BaysDagger.B_025
import Conjectures.CenterManuscripts.BaysDagger.B_026
import Conjectures.CenterManuscripts.BaysDagger.B_027
import Conjectures.CenterManuscripts.BaysDagger.B_028
import Conjectures.CenterManuscripts.BaysDagger.B_029
import Conjectures.CenterManuscripts.BaysDagger.B_030
import Conjectures.CenterManuscripts.BaysDagger.B_031
import Conjectures.CenterManuscripts.BaysDagger.B_032
import Conjectures.CenterManuscripts.BaysDagger.B_033
import Conjectures.CenterManuscripts.BaysDagger.B_034
import Conjectures.CenterManuscripts.BaysDagger.B_035
import Conjectures.CenterManuscripts.BaysDagger.B_036
import Conjectures.CenterManuscripts.BaysDagger.B_037
import Conjectures.CenterManuscripts.BaysDagger.B_038
import Conjectures.CenterManuscripts.BaysDagger.B_039
import Conjectures.CenterManuscripts.BaysDagger.B_040
import Conjectures.CenterManuscripts.BaysDagger.B_041
import Conjectures.CenterManuscripts.BaysDagger.B_042
import Conjectures.CenterManuscripts.BaysDagger.B_043
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.ZBridge

import Mathlib

theorem Conjectures.CenterManuscripts.BaysDagger : (by
  classical
  exact ∀ n : ℕ, 0 < n → let P := (Fin n → ℂ) × (Fin n → ℂ); let χ := fun (u : Fin n → ℤ) (y : Fin n → ℂ) => ∏ i, y i ^ u i; ∀ V : Set P, let R := Algebra.adjoin ℂ (Set.range (fun i : Fin n => fun p : V => p.val.1 i) ∪ Set.range (fun i : Fin n => fun p : V => p.val.2 i) ∪ Set.range (fun u : Fin n → ℤ => fun p : V => χ u p.val.2)); V.Nonempty → (∀ f g : V → ℂ, f ∈ R → g ∈ R → f ≠ 0 → g ≠ 0 → f*g ≠ 0) → (∀ u : Fin n → ℤ, u ≠ 0 → ∀ c : ℂ, ∃ p : V, χ u p.val.2 ≠ c) → (∀ f : Option (Fin n) → V → ℂ, (∀ i, f i ∈ R) → ¬ AlgebraicIndependent ℂ f) → ∀ Λ : AddSubgroup (Fin n → ℂ), Λ.FG → (∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) → ∃ f : V → ℂ, f ∈ R ∧ f ≠ 0 ∧ ∀ x ∈ Λ, ∀ h : (x, fun i => Complex.exp (x i)) ∈ V, f ⟨_,h⟩ = 0) := by
  exact BaysBundleBridge.main_result
