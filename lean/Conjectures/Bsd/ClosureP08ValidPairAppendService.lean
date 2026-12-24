import Mathlib
import Conjectures.Bsd.ClosureExportRadcomP07P13Sig

theorem Conjectures.Bsd.ClosureP08ValidPairAppendService : (∀ (C : Conjectures.Bsd.SeedC03.Sheet) [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Tensor] (Γ : Type) [AddCommGroup Γ], Conjectures.Bsd.P07P13Sig.ValidPairAppendService C Γ) := by
  intro C _ _ Γ _
  have remove (W : C.Ob) (a : (W.word Unit).End) (b : W.End)
      (k : a.arr.comp W.id = W.id.comp b.arr) : a.arr = b.arr := by
    rwa [Conjectures.Bsd.SeedC03.Sheet.Arr.comp_id (f := a.arr) (X := W)
          (a.on.src.trans W.word_unary),
      Conjectures.Bsd.SeedC03.Sheet.Arr.id_comp (f := b.arr) (X := W) b.on.tgt] at k
  constructor
  · intro W α Λ g hg I _ _ _ e
    have p := hg.split e
    refine ⟨?_,p.iso,?_,?_⟩
    · simpa only [W.word_unary] using p.on
    · intro a
      have h := p.σ a
      erw [remove W _ _ (hg.unary.σ (fun j => a (e (.inl j.1),j.2))),
          remove W _ _ (hg.unary.σ (fun j => a (e (.inr j.1),j.2)))] at h
      exact h
    · intro u v
      have h := p.B (fun z => u (z.1 (),fun i => z.2 ((),i)))
        (fun z => v (z.1 (),fun i => z.2 ((),i)))
      erw [remove W _ _ (hg.unary.B u),remove W _ _ (hg.unary.B v)] at h
      exact h
  · intro W α Λ g hg I J _ _ _ _ _ _ e
    have p := hg.split e
    refine ⟨?_,p.iso,?_,?_⟩
    · simpa only [W.word_unary] using p.on
    · intro a
      have h := p.σ a
      erw [remove W _ _ (hg.unary.σ (fun j => a (e (.inr j.1),j.2)))] at h
      exact h
    · intro u v
      have h := p.B u (fun z => v (z.1 (),fun i => z.2 ((),i)))
      erw [remove W _ _ (hg.unary.B v)] at h
      exact h
