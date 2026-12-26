import Conjectures.Cuts.Refute49d428871f026481babf6370.HiLoad
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor0
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor1
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor2
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor3
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor4
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor5
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor6
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor7
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor8
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor9
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor10
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor11
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor12
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor13
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor14
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor15
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor16
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor17
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor18
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor19
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiAnchor20
namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}


private lemma stitch {n : ℕ} (hd : testDirectory n) (hu : checkLine n = true)
    (ht : ∀ a ∈ zs.drop (n+1), directory a ∧ testLine a = true) :
    ∀ a ∈ zs.drop n, directory a ∧ testLine a = true := by
  intro a ha
  have hb : a ∈ (zs.drop n).take 1 ++ (zs.drop n).drop 1 := by simpa using ha
  rcases List.mem_append.mp hb with hh|hh
  · exact ⟨hd _ hh,List.all_eq_true.mp hu _ hh⟩
  · rw [List.drop_drop] at hh
    exact ht _ hh

theorem checked : Checked := by
  have he : zs.drop 21 = [] := by decide +kernel
  have ht : ∀ a ∈ zs.drop 0, directory a ∧ testLine a = true :=
    stitch ready0 good0 (
    stitch ready1 good1 (
    stitch ready2 good2 (
    stitch ready3 good3 (
    stitch ready4 good4 (
    stitch ready5 good5 (
    stitch ready6 good6 (
    stitch ready7 good7 (
    stitch ready8 good8 (
    stitch ready9 good9 (
    stitch ready10 good10 (
    stitch ready11 good11 (
    stitch ready12 good12 (
    stitch ready13 good13 (
    stitch ready14 good14 (
    stitch ready15 good15 (
    stitch ready16 good16 (
    stitch ready17 good17 (
    stitch ready18 good18 (
    stitch ready19 good19 (
    stitch ready20 good20 (
    (show ∀ a ∈ zs.drop 21, directory a ∧ testLine a = true by rw [he]; simp))))))))))))))))))))))
  simpa only [Checked,List.drop_zero] using ht

end RH.Hi

