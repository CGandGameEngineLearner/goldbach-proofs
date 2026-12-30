import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion.GVHighTrace
import Conjectures.SampleCompression.LinearVotingUnion.GVPaletteColor
import Conjectures.SampleCompression.LinearVotingUnion.GVPaletteCard
import Conjectures.SampleCompression.LinearVotingUnion.GVPairsExtract

namespace GV.High

open Finset
variable {k : ℕ}

/-- One choice of colors meets all large sets of candidate local views. -/
theorem palette (hk : 1 ≤ k) :
    ∃ c : Trace k (len k) → Col k (len k), ∀ x : Event k,
      2^(128*k) ≤ (options x).card → ∃ a ∈ options x, c a = x.2.1 := by
  classical
  let : Nonempty (Col k (len k)) := ⟨false, ⟨∅, by simp⟩⟩
  let E := univ.filter fun x : Event k => 2^(128*k) ≤ (options x).card
  have hE : E.card ≤ 2^(2^(48*k)) := (card_le_univ E).trans (event_card hk)
  obtain ⟨c,hc⟩ := GV.Palette.color E options (fun x _ => x.2.1)
    hk (col_card hk) hE (fun _ hx => (mem_filter.mp hx).2)
  exact ⟨c,fun x hx => hc x (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩

/-- A rapidly varying row supplies one independent choice at every retained pair. -/
theorem many_views (q : Trace k (big k)) (T : Key k (big k)) (i : Bool)
    (r : Col k (big k)) (h : Pairs.Many univ (q r) (len k)) :
    ∃ J : Key k (len k), 2^(128*k) ≤ (options (k := k) (q, (i,J), T)).card := by
  classical
  obtain ⟨f,J,L,hf,hi⟩ := Pairs.extract (m := 128*k) (k := k)
    (subset_univ T.val) (subset_univ r.2.val) T.property r.2.property h
  let v₀ : Fin (128*k) → Bool := fun _ => false
  have hJ : J.card ≤ k := by
    rw [← card_image_of_injective _ (f v₀).injective, (hf v₀).2.1]
    exact T.property
  have hL : L.card ≤ k := by
    rw [← card_image_of_injective _ (f v₀).injective, (hf v₀).2.2]
    exact r.2.property
  let x : Event k := (q,(i,⟨J,hJ⟩),T)
  let g : (Fin (128*k) → Bool) → Trace k (len k) := fun v => pull q (f v)
  have hm (v) : g v ∈ options x :=
    (mem_options x _).mpr ⟨f v, (hf v).2.1, rfl⟩
  have hl (v) (p) : g v (r.1,⟨L,hL⟩) p = q r (f v p) := by
    have he : (⟨L.image (f v), card_image_le.trans hL⟩ : Key k (big k)) = r.2 :=
      Subtype.ext (hf v).2.2
    exact congrArg (fun a : Key k (big k) => q (r.1, a) (f v p)) he
  have hg : Function.Injective g := by
    intro v w he
    apply hi v w
    intro p
    rw [← hl, ← hl, he]
  have hc := card_le_card_of_injOn (s := univ) (t := options x) g
    (fun v _ => hm v) hg.injOn
  refine ⟨⟨J,hJ⟩, ?_⟩
  simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hc

end GV.High
