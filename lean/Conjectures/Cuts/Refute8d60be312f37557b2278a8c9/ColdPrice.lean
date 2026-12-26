import Mathlib
import Conjectures.Bsd.ShaAvP443FlatsIndstepV1
import Conjectures.Bsd.UpperFlatsEucInductionV1
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Sample2

/- A cold quote for every finite configuration of records. -/

noncomputable section

namespace Conjectures.Bsd.BookModel.Cold

open Filter Stamp Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

theorem site_price : Nonempty (Price Site (Tariff.cold ℚ)) := by
  obtain ⟨p, hp⟩ := UpperFlatsEucInductionV1 UpperFlatsHwAssembledV1
    ShaAvP443FlatsIndstepV1 (Module.finrank ℝ Site)
  let e := (stdOrthonormalBasis ℝ Site).repr
  refine ⟨Convert.price (p.pull e) ?_⟩
  funext x y
  rw [ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull, hp]
  exact e.isometry.dist_eq _ _

variable {I : Type 1} (u : Ultrafilter I)

def setup : Setup ℚ I where
  u := u
  C _ := Tariff.cold ℚ
  na _ := id
  rat q ε h := by
    apply Eventually.of_forall
    intro i
    refine (Tariff.cold_scalar_nonpos _).trans ?_
    rw [← WithBot.coe_zero]
    exact WithBot.coe_le_coe.mpr h.le

def sample : Spec (setup u) where
  u := u.map fun i => (⟨i, Classical.choice site_price⟩ : (setup u).Pair)
  map := by
    rw [Ultrafilter.map_map]
    exact Ultrafilter.map_id _

end Conjectures.Bsd.BookModel.Cold
