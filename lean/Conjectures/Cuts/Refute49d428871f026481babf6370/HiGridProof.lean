import Conjectures.Cuts.Refute49d428871f026481babf6370.HiRowsProof
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGrid00
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGrid01
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGrid02
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGrid03
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGrid04
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGrid05
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGrid10
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGrid11
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGrid12
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGrid13
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGrid14
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGrid15

namespace RH.Hi

private lemma combine (u : Bool) (n k : ℕ) (hf : pairBlock u n k = true)
    (ht : ((List.range 175).drop (n+k)).all (pairsFrom u) = true) :
    ((List.range 175).drop n).all (pairsFrom u) = true := by
  let l := (List.range 175).drop n
  have h : (l.take k ++ l.drop k).all (pairsFrom u) = true := by
    rw [List.all_append]
    dsimp only [l]
    unfold pairBlock at hf
    rw [List.drop_drop, hf, ht]
    rfl
  rwa [List.take_append_drop] at h

theorem done : Cover := by
  intro u
  cases u
  · have h : ((List.range 175).drop 0).all (pairsFrom false) = true :=
      combine false 0 3 rows0_at0 (
      combine false 3 4 rows0_at3 (
      combine false 7 5 rows0_at7 (
      combine false 12 10 rows0_at12 (
      combine false 22 5 rows0_at22 (
      combine false 27 1 rows0_at27 (
      combine false 28 1 rows0_at28 (
      combine false 29 1 rows0_at29 (
      combine false 30 2 rows0_at30 (
      combine false 32 2 rows0_at32 (
      combine false 34 2 rows0_at34 (
      combine false 36 2 rows0_at36 (
      combine false 38 2 rows0_at38 (
      combine false 40 2 rows0_at40 (
      combine false 42 2 rows0_at42 (
      combine false 44 2 rows0_at44 (
      combine false 46 2 rows0_at46 (
      combine false 48 3 rows0_at48 (
      combine false 51 3 rows0_at51 (
      combine false 54 3 rows0_at54 (
      combine false 57 3 rows0_at57 (
      combine false 60 4 rows0_at60 (
      combine false 64 4 rows0_at64 (
      combine false 68 5 rows0_at68 (
      combine false 73 6 rows0_at73 (
      combine false 79 7 rows0_at79 (
      combine false 86 10 rows0_at86 (
      combine false 96 18 rows0_at96 (
      combine false 114 61 rows0_at114 (
      (show ((List.range 175).drop 175).all (pairsFrom false) = true by decide +kernel))))))))))))))))))))))))))))))
    simpa using h
  · have h : ((List.range 175).drop 0).all (pairsFrom true) = true :=
      combine true 0 3 rows1_at0 (
      combine true 3 4 rows1_at3 (
      combine true 7 5 rows1_at7 (
      combine true 12 11 rows1_at12 (
      combine true 23 4 rows1_at23 (
      combine true 27 1 rows1_at27 (
      combine true 28 1 rows1_at28 (
      combine true 29 1 rows1_at29 (
      combine true 30 2 rows1_at30 (
      combine true 32 2 rows1_at32 (
      combine true 34 2 rows1_at34 (
      combine true 36 2 rows1_at36 (
      combine true 38 2 rows1_at38 (
      combine true 40 2 rows1_at40 (
      combine true 42 2 rows1_at42 (
      combine true 44 2 rows1_at44 (
      combine true 46 2 rows1_at46 (
      combine true 48 2 rows1_at48 (
      combine true 50 3 rows1_at50 (
      combine true 53 3 rows1_at53 (
      combine true 56 3 rows1_at56 (
      combine true 59 3 rows1_at59 (
      combine true 62 4 rows1_at62 (
      combine true 66 5 rows1_at66 (
      combine true 71 5 rows1_at71 (
      combine true 76 7 rows1_at76 (
      combine true 83 9 rows1_at83 (
      combine true 92 14 rows1_at92 (
      combine true 106 69 rows1_at106 (
      (show ((List.range 175).drop 175).all (pairsFrom true) = true by decide +kernel))))))))))))))))))))))))))))))
    simpa using h

end RH.Hi
