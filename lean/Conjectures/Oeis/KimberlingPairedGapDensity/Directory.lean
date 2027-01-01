import Mathlib
import Conjectures.Oeis.KimberlingPairedGapDensity.ProofSteps
import Conjectures.Oeis.KimberlingPairedGapDensity.PairSites0
import Conjectures.Oeis.KimberlingPairedGapDensity.PairSites1
import Conjectures.Oeis.KimberlingPairedGapDensity.PairChecks0
import Conjectures.Oeis.KimberlingPairedGapDensity.PairChecks1
import Conjectures.Oeis.KimberlingPairedGapDensity.PairChecks2
import Conjectures.Oeis.KimberlingPairedGapDensity.PairChecks3
import Conjectures.Oeis.KimberlingPairedGapDensity.PairChecks4
import Conjectures.Oeis.KimberlingPairedGapDensity.PairHeaders0
import Conjectures.Oeis.KimberlingPairedGapDensity.PairHeaders1
import Conjectures.Oeis.KimberlingPairedGapDensity.PairHeaders2
import Conjectures.Oeis.KimberlingPairedGapDensity.PairHeaders3
import Conjectures.Oeis.KimberlingPairedGapDensity.PairHeaders4
import Conjectures.Oeis.KimberlingPairedGapDensity.PairHeaders5
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows0
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows1
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows2
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows3
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows4
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows5
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows6
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows7
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows8
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows9
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows10
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows11
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows12
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows13
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows14
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows15
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows16
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows17
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows18
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows19
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows20
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows21
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows22
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows23
import Conjectures.Oeis.KimberlingPairedGapDensity.PairRows24

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

def sites (i : ℕ) : ℕ :=
  (if i < 60 then sitesPage0 i else
  sitesPage1 i)

def checks (i : ℕ) : ℕ :=
  (if i < 130 then (if i < 65 then checksPage0 i else
  checksPage1 i) else
  (if i < 195 then checksPage2 i else
  (if i < 260 then checksPage3 i else
  checksPage4 i)))

def headers (i : ℕ) : ℕ :=
  (if i < 471 then (if i < 157 then headersPage0 i else
  (if i < 314 then headersPage1 i else
  headersPage2 i)) else
  (if i < 628 then headersPage3 i else
  (if i < 785 then headersPage4 i else
  headersPage5 i)))

def rows (i : ℕ) : ℕ :=
  (if i < 2377 then (if i < 1464 then (if i < 800 then (if i < 269 then rowsPage0 i else
  (if i < 535 then rowsPage1 i else
  rowsPage2 i)) else
  (if i < 1071 then rowsPage3 i else
  (if i < 1321 then rowsPage4 i else
  rowsPage5 i))) else
  (if i < 1932 then (if i < 1608 then rowsPage6 i else
  (if i < 1749 then rowsPage7 i else
  rowsPage8 i)) else
  (if i < 2087 then rowsPage9 i else
  (if i < 2244 then rowsPage10 i else
  rowsPage11 i)))) else
  (if i < 3005 then (if i < 2726 then (if i < 2504 then rowsPage12 i else
  (if i < 2620 then rowsPage13 i else
  rowsPage14 i)) else
  (if i < 2834 then rowsPage15 i else
  (if i < 2922 then rowsPage16 i else
  rowsPage17 i))) else
  (if i < 3238 then (if i < 3079 then rowsPage18 i else
  (if i < 3167 then rowsPage19 i else
  rowsPage20 i)) else
  (if i < 3393 then (if i < 3299 then rowsPage21 i else
  rowsPage22 i) else
  (if i < 3463 then rowsPage23 i else
  rowsPage24 i)))))

def labels : ℕ → Spot := location sites
def premiseAt (i : ℕ) : Gate :=
  let x := page checks 59 i
  ⟨field x 0 16383,field x 14 16383,field x 28 16383,field x 42 31,
   field x 47 7,field x 50 15,field x 54 1,field x 55 15⟩

def assumptionTable (i : ℕ) : Clause := produce (premiseAt i) labels
def certifiedRows : Table := Ribbon.directory headers rows

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps.Kimberling.Paired
open Deduced Patterns

/-- A label is used as an origin only when both its slope and constant
term meet the hypothesis in the corresponding rule. -/
def site (t : Fin 16384) : Spot :=
  if usable (labels t.val) then labels t.val else (1,4)

theorem site_pos (t : Fin 16384) : 1 ≤ (site t).1 := by
  unfold site
  split
  · rename_i h
    exact h.1
  · exact le_rfl

/-- The output is a single count for the two first differences together.
The difference in a starts one index later. -/
theorem frequency {a b c : ℕ → ℕ} (S : Triple a b c)
    (closed : ∀ {v : ℕ → Prop}, Valid v assumptionTable → False) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m, m ≤ ((Finset.range (K*m)).filter
        (fun i => b (i+1) = b i+6 ∧ a (i+2) = a (i+1)+12)).card := by
  have hb : ∀ i, i < b i := fun i => by have := S.bmin i; omega
  apply affine_count site site_pos b hb
  intro n
  suffices h : ∃ t, Marked a b (coord n (site t)) from h
  by_contra! h
  apply closed (v:=val b c n labels)
  apply sound S (cards:=premiseAt)
  intro i hi hu
  have h₁ := h ⟨i,hi⟩
  simpa only [site,hu,ite_true] using h₁

end MatchedGaps.Kimberling.Paired
