import Conjectures.TriangleLogSaving.Ox04.Lower
import Conjectures.TriangleLogSaving.Ox04.Data
namespace OX3
export OX4 (family Cuts State p17 p22 p23 p25 stocks ids smallCode tile dry stages allIds pool tile_ready tile_inert tile_inj pick ids_eq pickPool ids_sub pick_color dry_inj stage_ok upper stage_lt lower sharedIx comboData)
open F Finset
open scoped Classical
noncomputable section
def pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
def eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
def same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
def diff := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => M.filter fun C => lin C w ≠ lin C v
def exactSet := fun M F => ∃ w v, pos w ∧ pos v ∧ ¬ eqD w v ∧ same M w v ∧ diff M w v = F
def modes := fun (M : Finset (Finset ℕ)) (n : ℕ) => (M.powersetCard n).filter (exactSet M)
def atTen := family.filter fun H => (quads (B ∪ H)).card = 10
end
end OX3
