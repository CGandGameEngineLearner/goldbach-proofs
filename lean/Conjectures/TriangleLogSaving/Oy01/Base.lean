import Conjectures.TriangleLogSaving.Ou01
import Conjectures.TriangleLogSaving.Ou02
import Conjectures.TriangleLogSaving.Ox04.Lower
import Conjectures.TriangleLogSaving.Ox04.Data
namespace OY1
export OX4 (family Cuts State p23 p25 stocks ids smallCode tile dry stages allIds pool tile_inert tile_inj pick ids_eq pickPool ids_sub pick_color stage_ok upper stage_lt lower comboData)
open F Finset
open scoped Classical
noncomputable section
def H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
def M₀ := B ∪ H₀
def pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
def eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
def same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
def inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → same M w v → eqD w v
def diff := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => M.filter fun C => lin C w ≠ lin C v
def exactSet := fun M F => ∃ w v, pos w ∧ pos v ∧ ¬ eqD w v ∧ same M w v ∧ diff M w v = F
def modes := fun (M : Finset (Finset ℕ)) (n : ℕ) => (M.powersetCard n).filter (exactSet M)
end
end OY1
