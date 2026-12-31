import Conjectures.TriangleLogSaving.Lc06.Lower
import Conjectures.TriangleLogSaving.Lc06.Readout

namespace LC06
open Finset

private lemma cost_G {W : Bits → Finset ℕ} {s : Bool}
    (hg : Totals W) (hv : Valid W s) (hu : Upper W s) : cost W G 4 := by
  intro n
  constructor
  · rintro ⟨h,hh,hsep⟩
    exact g_lower hg hv h hh hsep
  · intro hn
    let h := fun i : Fin n =>
      if i.val = 0 then 119316825 else if i.val = 1 then 159126650 else
      if i.val = 2 then 1076357665 else 565517316
    refine ⟨h, ?_, ?_⟩
    · intro i
      unfold h
      rw [mem_Icc]
      split_ifs <;> decide +kernel
    · intro b c he
      have h0 : C (W b) 119316825 = C (W c) 119316825 := he ⟨0, by omega⟩
      have h1 : C (W b) 159126650 = C (W c) 159126650 := he ⟨1, by omega⟩
      have h2 : C (W b) 1076357665 = C (W c) 1076357665 := he ⟨2, by omega⟩
      have h3 : C (W b) 565517316 = C (W c) 565517316 := he ⟨3, by omega⟩
      obtain ⟨a,d,e,f,-⟩ := hu b
      obtain ⟨a',d',e',f',-⟩ := hu c
      rw [(hg b).2.1, (hg c).2.1, read_card b, read_card c,
        ← a, ← d, ← e, ← f, ← a', ← d', ← e', ← f', h0,h1,h2,h3]

private lemma cost_pass {W : Bits → Finset ℕ} {s : Bool} (hg : Totals W)
    (hv : Valid W s) (hu : Upper W s) : cost W pass (if s then 2 else 3) := by
  intro n
  constructor
  · rintro ⟨h,hh,hsep⟩
    exact pass_lower hg hv h hh hsep
  · intro hn
    cases s with
    | false =>
      change 3 ≤ n at hn
      let h := fun i : Fin n =>
        if i.val = 0 then 119316825 else if i.val = 1 then 159126650 else 1641874981
      refine ⟨h, ?_, ?_⟩
      · intro i
        unfold h
        rw [mem_Icc]
        split_ifs <;> decide +kernel
      · intro b c he
        have h0 : C (W b) 119316825 = C (W c) 119316825 := he ⟨0, by omega⟩
        have h1 : C (W b) 159126650 = C (W c) 159126650 := he ⟨1, by omega⟩
        have h2 : C (W b) 1641874981 = C (W c) 1641874981 := he ⟨2, by omega⟩
        obtain ⟨a,d,-,-,e,-⟩ := hu b
        obtain ⟨a',d',-,-,e',-⟩ := hu c
        rw [hg.pass_eq b, hg.pass_eq c, read_pass_R b, read_pass_R c,
          ← a, ← d, ← e, ← a', ← d', ← e', h0,h1,h2]
    | true =>
      change 2 ≤ n at hn
      let h := fun i : Fin n => if i.val = 0 then 786854220 else 1641874981
      refine ⟨h, ?_, ?_⟩
      · intro i
        unfold h
        rw [mem_Icc]
        split_ifs <;> decide +kernel
      · intro b c he
        have h0 : C (W b) 786854220 = C (W c) 786854220 := he ⟨0, by omega⟩
        have h1 : C (W b) 1641874981 = C (W c) 1641874981 := he ⟨1, by omega⟩
        obtain ⟨-,-,-,-,a,d⟩ := hu b
        obtain ⟨-,-,-,-,a',d'⟩ := hu c
        rw [hg.pass_eq b, hg.pass_eq c, read_pass_T b, read_pass_T c,
          ← a, ← d rfl, ← a', ← d' rfl, h0,h1]

theorem costs (W : Bits → Finset ℕ) (swapped : Bool)
    (hg : ∀ b, (W b).card = 335 ∧ G (W b) = 570+b.card ∧ H (W b) = 110)
    (hmodel : ∀ h ∈ Icc 1 (k / 2), ∃ c : ℕ, ∃ f : Bits → ℕ,
      Model swapped f ∧ ∀ b, C (W b) h = c + f b)
    (hu : Upper W swapped) :
    cost W pass (if swapped then 2 else 3) ∧ cost W G 4 :=
  ⟨cost_pass hg hmodel hu, cost_G hg hmodel hu⟩

end LC06
