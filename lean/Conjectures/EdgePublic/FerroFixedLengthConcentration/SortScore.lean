import Conjectures.EdgePublic.FerroFixedLengthConcentration.SortPath

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical

variable {l D : ℕ}

lemma meet_ends {e d : E l} (h : d ∈ Patch.touch {e.1,tip e}) :
    ∃ y : X l, endsAt d y ∧ endsAt e y := by
  rw [Patch.touch_iff] at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with ha|hb
  · exact ⟨d.1,Or.inl rfl,ha⟩
  exact ⟨tip d,Or.inr rfl,hb⟩

lemma round_local {S R : Finset (E l)} (x : X l)
    (h : ∀ e, endsAt e x → ∀ d ∈ Patch.touch {e.1,tip e}, d ∈ S ↔ d ∈ R) :
    roundPerm S x = roundPerm R x := by
  apply round_agree
  intro e
  by_cases he : endsAt e x
  · have hh := h e he
    have hm : e ∈ S ↔ e ∈ R := hh e (touch_of_ends he he)
    refine ⟨fun hp => ⟨hm.mp hp.1,?_,he⟩,fun hp => ⟨hm.mpr hp.1,?_,he⟩⟩
    · exact fun i hi ht => hp.2.1 _ ((hh i ht).mpr hi) ht
    · exact fun i hi ht => hp.2.1 _ ((hh i ht).mp hi) ht
  simp [picks,he]

lemma hd_one_round {S R : Finset (E l)} (f : E l)
    (h : ∀ e, e ≠ f → (e ∈ S ↔ e ∈ R)) :
    hdPerm (roundPerm S) (roundPerm R) ≤ 24 := by
  let A := Patch.touch {f.1,tip f}
  have hA : A.card ≤ 12 :=
    (Patch.touch_le _).trans (by
      have hh := card_insert_le f.1 {tip f}
      rw [card_singleton] at hh
      omega)
  refine (hd_bound (terminals A) ?_).trans ?_
  · intro x hx
    refine round_local x fun e he d hd => h d ?_
    rintro rfl
    obtain ⟨y,hy,hy'⟩ := meet_ends hd
    exact hx (in_terminals (touch_of_ends hy hy') he)
  · have hx := terminals_card A
    exact_mod_cast (show (terminals A).card ≤ 24 by omega)

lemma layer_const (b c : Bits l D) (z : Slot l D)
    (he : ∀ u, u ≠ z → b u = c u) {i : T D} (hi : i ≠ z.1) :
    layer b i = layer c i := by
  ext d
  rw [layer_mem,layer_mem,he (i,d) (fun hu => hi (congrArg Prod.fst hu))]

theorem hd_flip (b c : Bits l D) (z : Slot l D) (he : ∀ u, u ≠ z → b u = c u) :
    hdPerm (sorted b) (sorted c) ≤ 24 := by
  unfold sorted
  apply (hd_joined _ _).trans
  rw [sum_eq_single_of_mem z.1 (mem_univ _)]
  · apply hd_one_round z.2
    intro e h
    rw [layer_mem,layer_mem,he (z.1,e) (fun hh => h (congrArg Prod.snd hh))]
  · intro i _ hi
    rw [layer_const b c z he hi,hd_eq]

theorem score_flip (k : ℕ) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (b c : Bits l D) (z : Slot l D) (he : ∀ u, u ≠ z → b u = c u) :
    |score k a (sorted b) - score k a (sorted c)| ≤ 100*(k:ℝ) := by
  rw [mul_comm (100:ℝ)]
  exact (score_hd k a ha _ _).trans (mul_le_mul_of_nonneg_left
    ((hd_flip b c z he).trans (by norm_num)) (Nat.cast_nonneg _))

end FTOD.FLC
