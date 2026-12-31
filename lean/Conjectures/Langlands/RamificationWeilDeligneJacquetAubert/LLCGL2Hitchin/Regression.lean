
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.CompanionEntries
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.IntrinsicEuler
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.OperatorClasses
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.QuadraticInduction
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCRegression


/-! Entry-by-entry regressions and a noncyclic negative control. -/


noncomputable section
open Polynomial Module
namespace LanglandsGaloisGeo.LLCGL2Hitchin

namespace Regression

variable {R : Type*} [CommRing R]

theorem two (a b : R) :
    kostant ![a,b] = !![0, -b; 1, -a] ∧
    hitchin (!![0, -b; 1, -a] : Gl 2 R) = ![a,b] ∧
    FreeSpectralLine (spectral_relation (!![0, -b; 1, -a] : Gl 2 R)) := by
  have h : kostant ![a,b] = !![0, -b; 1, -a] := by
    ext i j
    rw [kostant_entry]
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨h, ?_⟩
  rw [← h]
  exact ⟨hitchin_kostant _, kostantLine _⟩

theorem three (a b c : R) :
    kostant ![a,b,c] = !![0, 0, -c; 1, 0, -b; 0, 1, -a] ∧
    hitchin (!![0, 0, -c; 1, 0, -b; 0, 1, -a] : Gl 3 R) = ![a,b,c] ∧
    FreeSpectralLine
      (spectral_relation (!![0, 0, -c; 1, 0, -b; 0, 1, -a] : Gl 3 R)) := by
  have h : kostant ![a,b,c] = !![0, 0, -c; 1, 0, -b; 0, 1, -a] := by
    ext i j
    rw [kostant_entry]
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨h, ?_⟩
  rw [← h]
  exact ⟨hitchin_kostant _, kostantLine _⟩

theorem zero_not_line [Nontrivial R] :
    ¬ FreeSpectralLine (spectral_relation (0 : Gl 2 R)) := by
  rw [matrixBNR]
  rintro ⟨v, b, h⟩
  exact b.ne_zero 1 ((h 1).trans (by simp))

open DepthZero WD.Datum

/-- The boundary pair is missing already over the residue field of size three. -/
theorem missing_three :
    ∃ D : WD.Datum ℂ (ℂ × ℂ) 3, D.Realizes (scale 3 (by decide)) (.split
      (boundary (scale 3 (by decide)) 1)) ∧
      ∀ π : Label (scale 3 (by decide)), D.Realizes (scale 3 (by decide)) (correspond π) →
        π = .character 1 := by
  let b := scale 3 (by decide)
  let x := (1 : Tame 3 ℂ) * ur b.t
  let y := (1 : Tame 3 ℂ) * ur b.t⁻¹
  obtain ⟨D, he⟩ := WD.realizePrincipal (by decide : 1 < 3) x.2.val x.1 y.2.val y.1
    x.2.prop y.2.prop
  have h : D.Realizes b (.split (boundary b 1)) := .split x y he
  exact ⟨D, h, fun _ e => correspond_injective (e.unique h)⟩

end Regression
end LanglandsGaloisGeo.LLCGL2Hitchin

