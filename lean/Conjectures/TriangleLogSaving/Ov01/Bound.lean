import Conjectures.TriangleLogSaving.Ou02.PositiveMass
import Conjectures.TriangleLogSaving.Ou02.Rank
import Conjectures.TriangleLogSaving.Ou01.Assembly

namespace OV01
open PairErasure Finset

/- Four changed readings would give four simultaneous bisectors of w+v.
   Even after adding the first OU02 winner, no such quadruple exists. -/
set_option maxRecDepth 8192 in
theorem bound {w v : ℕ → ℝ} (hw : Pos w) (hv : Pos v)
    (hne : ¬ ∀ x ∈ D, w x = v x)
    (hs : ∀ C ∈ M, (obs C w)^2 = (obs C v)^2)
    {F : Finset (Finset ℕ)}
    (hf : ∀ C, C ∈ F ↔ C ∈ M ∧ obs C w ≠ obs C v) :
    F.card = 2 ∨ F.card = 3 := by
  have nz : ¬ ∀ x ∈ D, w x - v x = 0 :=
    fun z => hne fun x hx => sub_eq_zero.mp (z x hx)
  have vanish (C : Finset ℕ) (hc : C ∈ M) (no : C ∉ F) :
      obs C (fun x => w x - v x) = 0 := by
    rw [obs_minus,sub_eq_zero]
    exact by_contra fun diff => no ((hf C).mpr ⟨hc,diff⟩)
  have nonempty : F.Nonempty := by
    by_contra empty
    apply nz
    apply full_rank (d := fun x => w x - v x)
    intro i hi
    exact vanish (row i) (mem_image_of_mem _ hi) (fun h => empty ⟨_,h⟩)
  have one : F.card ≠ 1 := by
    intro eq
    obtain ⟨C,hC⟩ := card_eq_one.mp eq
    have hc : C ∈ M := ((hf C).mp (hC.symm ▸ mem_singleton_self C)).1
    apply nz
    apply single C hc (fun x => w x - v x)
    intro U hu
    obtain ⟨ne,inM⟩ := mem_erase.mp hu
    exact vanish U inM (by rwa [hC,mem_singleton])
  have four : ¬ 4 ≤ F.card := by
    intro ge
    obtain ⟨T,sub,n⟩ := exists_subset_card_eq ge
    have clear := OU02.Lower.winner_free (show 0 ∈ range 42 by decide)
    rw [OU02.original] at clear
    have bad : T ∈ OU02.quads (insert (OU02.winner 0) M) := by
      classical
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,n⟩,
        fun x => w x + v x,fun x hx => add_pos (hw x hx) (hv x hx),?_⟩
      · intro C hc
        exact mem_insert_of_mem ((hf C).mp (sub hc)).1
      · intro C hc
        obtain ⟨inM,diff⟩ := (hf C).mp (sub hc)
        change obs C (fun x => w x + v x) = 0
        rw [obs_plus, ((sq_eq_sq_iff_eq_or_eq_neg.mp (hs C inM)).resolve_left diff)]
        exact neg_add_cancel _
    unfold OU02.free at clear
    rw [clear] at bad
    exact notMem_empty _ bad
  have := card_pos.mpr nonempty
  omega

end OV01
