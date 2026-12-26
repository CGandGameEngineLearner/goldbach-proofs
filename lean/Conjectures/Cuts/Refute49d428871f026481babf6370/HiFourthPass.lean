import Conjectures.Cuts.Refute49d428871f026481babf6370.HiPart0
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiPart1
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiPart2
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiPart3
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiPart4
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiPart5
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiPart6
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiPart7
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiPart8
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiPart9

namespace RH.Hi
open OE OE.Hi

private lemma next12 (n : ℕ) (hs : fourthPart n = true)
    (ht : (ss.drop (n+12)).all fourthOK = true) : (ss.drop n).all fourthOK = true := by
  let l := ss.drop n
  have h : (l.take 12 ++ l.drop 12).all fourthOK = true := by
    rw [List.all_append]
    dsimp only [l]
    unfold fourthPart at hs
    rw [List.drop_drop,hs,ht]
    rfl
  rwa [List.take_append_drop] at h

theorem fourth_pass : ss.all fourthOK = true := by
  have h : (ss.drop 0).all fourthOK = true :=
    next12 0 part0 (
    next12 12 part12 (
    next12 24 part24 (
    next12 36 part36 (
    next12 48 part48 (
    next12 60 part60 (
    next12 72 part72 (
    next12 84 part84 (
    next12 96 part96 (
    next12 108 part108 (
    next12 120 part120 (
    next12 132 part132 (
    next12 144 part144 (
    next12 156 part156 (
    next12 168 part168 (
    next12 180 part180 (
    next12 192 part192 (
    next12 204 part204 (
    next12 216 part216 (
    next12 228 part228 (
    next12 240 part240 (
    next12 252 part252 (
    next12 264 part264 (
    next12 276 part276 (
    next12 288 part288 (
    next12 300 part300 (
    next12 312 part312 (
    next12 324 part324 (
    next12 336 part336 (
    next12 348 part348 (
    next12 360 part360 (
    next12 372 part372 (
    next12 384 part384 (
    next12 396 part396 (
    next12 408 part408 (
    next12 420 part420 (
    next12 432 part432 (
    next12 444 part444 (
    next12 456 part456 (
    next12 468 part468 (
    next12 480 part480 (
    next12 492 part492 (
    next12 504 part504 (
    next12 516 part516 (
    next12 528 part528 (
    next12 540 part540 (
    next12 552 part552 (
    next12 564 part564 (
    (show (ss.drop 576).all fourthOK = true by decide +kernel)))))))))))))))))))))))))))))))))))))))))))))))))
  simpa using h

end RH.Hi
