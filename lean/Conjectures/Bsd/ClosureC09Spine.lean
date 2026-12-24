import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C15Sig

theorem Conjectures.Bsd.ClosureC09Spine : (∀ [Conjectures.Bsd.SeedC04.EvalTheory], Conjectures.Bsd.C07C15Sig.C09Spine) := by
  intro _
  constructor
  intro a _ W _ _ _ sc _ P G R _ _
  obtain ⟨A, _, _, hA, _, hr, _, _⟩ := sc.exists_scale 1 one_pos
  -- A neutral object of rank one can be used at every index.
  have hn : A.full ≠ ⊥ := by
    intro h
    have full : W.η.cut A.full = (W.η.ob A).full :=
      Conjectures.Bsd.SeedC03.Sheet.Map.PP.full A
        (Conjectures.Bsd.SeedC03.Sheet.Map.Total.all A)
    have bot : W.η.cut ⊥ = ⊥ := Conjectures.Bsd.SeedC03.Sheet.Map.PP.bot
    rw [h, bot] at full
    have hz : W.r A = 0 := by
      unfold Conjectures.Bsd.SeedC03.Coh.r Conjectures.Bsd.SeedC03.Sheet.Ob.rk
      rw [← full, Conjectures.Bsd.SeedC03.Sheet.Cut.len_bot]
    exact zero_ne_one (hz.symm.trans hr)
  exact ⟨⟨⟨fun _ x => ∀ z, x z = x 1⟩, fun _ => A, fun _ => hA, fun _ => hn⟩⟩
