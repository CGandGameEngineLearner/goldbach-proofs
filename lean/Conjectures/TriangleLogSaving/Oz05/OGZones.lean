import Conjectures.TriangleLogSaving.Oz05.OGZone0At0
import Conjectures.TriangleLogSaving.Oz05.OGZone0At1
import Conjectures.TriangleLogSaving.Oz05.OGZone0At2
import Conjectures.TriangleLogSaving.Oz05.OGZone0At3
import Conjectures.TriangleLogSaving.Oz05.OGZone0At6
import Conjectures.TriangleLogSaving.Oz05.OGZone0At8
import Conjectures.TriangleLogSaving.Oz05.OGZone0At10
import Conjectures.TriangleLogSaving.Oz05.OGZone0At13
import Conjectures.TriangleLogSaving.Oz05.OGZone0At21
import Conjectures.TriangleLogSaving.Oz05.OGZone1At0
import Conjectures.TriangleLogSaving.Oz05.OGZone1At1
import Conjectures.TriangleLogSaving.Oz05.OGZone1At2
import Conjectures.TriangleLogSaving.Oz05.OGZone1At3
import Conjectures.TriangleLogSaving.Oz05.OGZone1At6
import Conjectures.TriangleLogSaving.Oz05.OGZone1At8
import Conjectures.TriangleLogSaving.Oz05.OGZone1At10
import Conjectures.TriangleLogSaving.Oz05.OGZone1At13
import Conjectures.TriangleLogSaving.Oz05.OGZone1At21
import Conjectures.TriangleLogSaving.Oz05.OGZone2At0
import Conjectures.TriangleLogSaving.Oz05.OGZone2At1
import Conjectures.TriangleLogSaving.Oz05.OGZone2At2
import Conjectures.TriangleLogSaving.Oz05.OGZone2At3
import Conjectures.TriangleLogSaving.Oz05.OGZone2At6
import Conjectures.TriangleLogSaving.Oz05.OGZone2At8
import Conjectures.TriangleLogSaving.Oz05.OGZone2At10
import Conjectures.TriangleLogSaving.Oz05.OGZone2At13
import Conjectures.TriangleLogSaving.Oz05.OGZone2At21

namespace OZG
open Finset

private theorem local_zone {b i n j : ℕ} (h : zone b i n = true)
    (lo : i ≤ j) (hi : j < i+n) : rootTest b (checkSupport b) j = true := by
  apply List.all_eq_true.mp h j
  exact List.mem_range'.mpr ⟨j-i, by omega, by rw [one_mul]; omega⟩

theorem zones {b i : ℕ} (hb : b ∈ range 3) (hi : i < 183) :
    rootTest b (checkSupport b) i = true := by
  rw [mem_range] at hb
  interval_cases b
  · by_cases h0 : i < 1
    · exact local_zone verified0At0 (by omega) h0
    by_cases h1 : i < 2
    · exact local_zone verified0At1 (by omega) h1
    by_cases h2 : i < 3
    · exact local_zone verified0At2 (by omega) h2
    by_cases h3 : i < 6
    · exact local_zone verified0At3 (by omega) h3
    by_cases h6 : i < 8
    · exact local_zone verified0At6 (by omega) h6
    by_cases h8 : i < 10
    · exact local_zone verified0At8 (by omega) h8
    by_cases h10 : i < 13
    · exact local_zone verified0At10 (by omega) h10
    by_cases h13 : i < 21
    · exact local_zone verified0At13 (by omega) h13
    exact local_zone verified0At21 (by omega) (by omega)
  · by_cases h0 : i < 1
    · exact local_zone verified1At0 (by omega) h0
    by_cases h1 : i < 2
    · exact local_zone verified1At1 (by omega) h1
    by_cases h2 : i < 3
    · exact local_zone verified1At2 (by omega) h2
    by_cases h3 : i < 6
    · exact local_zone verified1At3 (by omega) h3
    by_cases h6 : i < 8
    · exact local_zone verified1At6 (by omega) h6
    by_cases h8 : i < 10
    · exact local_zone verified1At8 (by omega) h8
    by_cases h10 : i < 13
    · exact local_zone verified1At10 (by omega) h10
    by_cases h13 : i < 21
    · exact local_zone verified1At13 (by omega) h13
    exact local_zone verified1At21 (by omega) (by omega)
  · by_cases h0 : i < 1
    · exact local_zone verified2At0 (by omega) h0
    by_cases h1 : i < 2
    · exact local_zone verified2At1 (by omega) h1
    by_cases h2 : i < 3
    · exact local_zone verified2At2 (by omega) h2
    by_cases h3 : i < 6
    · exact local_zone verified2At3 (by omega) h3
    by_cases h6 : i < 8
    · exact local_zone verified2At6 (by omega) h6
    by_cases h8 : i < 10
    · exact local_zone verified2At8 (by omega) h8
    by_cases h10 : i < 13
    · exact local_zone verified2At10 (by omega) h10
    by_cases h13 : i < 21
    · exact local_zone verified2At13 (by omega) h13
    exact local_zone verified2At21 (by omega) (by omega)

end OZG
