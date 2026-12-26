import Conjectures.TriangleLogSaving.Oz02.Cover
import Conjectures.TriangleLogSaving.Oz02.Large
import Conjectures.TriangleLogSaving.Oz02.Packed

namespace OZFinite
open Finset

theorem recover (hfull : Full) (P : ℕ → ℕ) (k : ℕ) (s : Bool) (hb : Bounds P)
    (hr : six P k = true) (ht : allTriples (minorTest P s) = true)
    (hl : largeTest P s = true) : Valid s k := by
  intro e he w v hw hv h
  let m := fun x => w x + v x
  let d := fun x => w x - v x
  let z := fun i => if included k i then ouLin (ouRow i) d else 0
  have hm : ∀ x ∈ range 171, 0 < m x := fun x hx => add_pos (hw x hx) (hv x hx)
  have hz := orthogonal P k hr d
  have hzero (i : ℕ) (hi : i < 187) (hne : i ≠ e) (hn : ouLin (ouRow i) m ≠ 0) :
      z i = 0 := by
    by_cases hs : included k i = true
    · dsimp only [z]
      rw [ite_eq_left hs]
      exact ouDiff (ouRow i) w v (h i hi hs hne) hn
    · simp [z,hs]
  have hout : ∀ i < 187, z i = 0 := by
    rcases ouCover _ ht m hm with ⟨a,b,c,ha,hb',hc,ht',hcov⟩ | ⟨F,hF,hcov⟩
    · apply eliminate P hb a b c ha hb' hc s ht' e he z _ (fun r h4 => hz r (by omega))
      intro i hi hna hnb hnc hie
      apply hzero i hi hie
      intro hh
      exact (hcov i hi hh).elim hna (fun h' => h'.elim hnb hnc)
    · apply large_sound P s hl F hF e he z _ hz
      intro i hi hn hie
      exact hzero i hi hie fun h' => hn (hcov i hi h')
  have hnull : ∀ i < 181, ouLin (ouRow i) d = 0 := by
    intro i hi
    simpa only [z,included,decide_eq_true hi, Bool.true_or, ite_true] using hout i (by omega)
  exact fun x hx => sub_eq_zero.mp (hfull d hnull x hx)

end OZFinite
