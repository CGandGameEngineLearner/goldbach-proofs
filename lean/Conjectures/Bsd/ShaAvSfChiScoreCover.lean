import Conjectures.Bsd.ClosureShaAvSfRestV1

open Conjectures.Bsd.ShaAvSfRestV1.EdgeChi

set_option maxRecDepth 5000 in
lemma chi_book_full : SfChiScoreCover := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s P L hs hp hl
    have hm : 0 < chiMult s P L := by unfold chiMult; positivity
    refine ⟨hm, mul_pos hm hp, ?_, ?_, ?_⟩
    · unfold chiCash
      ring
    · unfold chiCash
      ring
    · intro t
      unfold chiPull
      rw [sub_add_cancel, mul_div_cancel_left₀ _ hm.ne']
  · intro s P L _ _ _ d₀ d₁ d₂ m g h₁ h₂ h₃ h₄
    exact h₁.trans ((add_le_add h₂ h₃).trans h₄)
  · intro q P L _ _ hl
    unfold chiMult
    field_simp <;> ring
  · intro u q h hp _
    refine ⟨_, 0, _, rfl, rfl, ?_, le_rfl⟩
    positivity

theorem Conjectures.Bsd.ShaAvSfChiScoreCover : (Conjectures.Bsd.ShaAvSfRestV1.EdgeChi.SfChiScoreCover) := by
  exact chi_book_full
