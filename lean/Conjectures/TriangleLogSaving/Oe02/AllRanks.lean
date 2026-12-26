import Conjectures.TriangleLogSaving.Oe02.Rank0
import Conjectures.TriangleLogSaving.Oe02.Rank1
import Conjectures.TriangleLogSaving.Oe02.Rank10
import Conjectures.TriangleLogSaving.Oe02.Rank11
import Conjectures.TriangleLogSaving.Oe02.Rank12
import Conjectures.TriangleLogSaving.Oe02.Rank13
import Conjectures.TriangleLogSaving.Oe02.Rank14
import Conjectures.TriangleLogSaving.Oe02.Rank15
import Conjectures.TriangleLogSaving.Oe02.Rank16
import Conjectures.TriangleLogSaving.Oe02.Rank17
import Conjectures.TriangleLogSaving.Oe02.Rank2
import Conjectures.TriangleLogSaving.Oe02.Rank3
import Conjectures.TriangleLogSaving.Oe02.Rank4
import Conjectures.TriangleLogSaving.Oe02.Rank5
import Conjectures.TriangleLogSaving.Oe02.Rank6
import Conjectures.TriangleLogSaving.Oe02.Rank7
import Conjectures.TriangleLogSaving.Oe02.Rank8
import Conjectures.TriangleLogSaving.Oe02.Rank9

namespace OE
open JG13KPrime
set_option maxHeartbeats 6000000 in
theorem check_all (i : ℕ) (hi : i < 176) : checkFirst i = true := by
  by_cases h0 : i < 4
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok0 i (by omega) (by omega)
  by_cases h1 : i < 8
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok1 i (by omega) (by omega)
  by_cases h2 : i < 12
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok2 i (by omega) (by omega)
  by_cases h3 : i < 16
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok3 i (by omega) (by omega)
  by_cases h4 : i < 20
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok4 i (by omega) (by omega)
  by_cases h5 : i < 25
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok5 i (by omega) (by omega)
  by_cases h6 : i < 30
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok6 i (by omega) (by omega)
  by_cases h7 : i < 35
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok7 i (by omega) (by omega)
  by_cases h8 : i < 41
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok8 i (by omega) (by omega)
  by_cases h9 : i < 47
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok9 i (by omega) (by omega)
  by_cases h10 : i < 54
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok10 i (by omega) (by omega)
  by_cases h11 : i < 62
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok11 i (by omega) (by omega)
  by_cases h12 : i < 71
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok12 i (by omega) (by omega)
  by_cases h13 : i < 82
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok13 i (by omega) (by omega)
  by_cases h14 : i < 96
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok14 i (by omega) (by omega)
  by_cases h15 : i < 115
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok15 i (by omega) (by omega)
  by_cases h16 : i < 148
  · exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok16 i (by omega) (by omega)
  exact (rangeSliceAll_eq_true_iff _ _ _).mp block_ok17 i (by omega) (by omega)
end OE
