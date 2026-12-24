import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Layout
import Conjectures.TriangleLogSaving.Ka05.Pairs

namespace RepairFamily
open Finset Extra
open JRSeven (D)

variable {q i j k t r x : ℕ}

/- Measurement transfer. The length and inclusion tests use Boolean
row vectors. All uniqueness arguments are for real signals, with no
positivity margin. Three positive coordinates on just one signal suffice. -/
noncomputable section
variable {e : ℕ} {w v : ℕ → ℝ}

def read (U : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2

lemma equation_read (hq : q ∈ swaps) (hi : i ∈ I) (w : ℕ → ℝ) :
    read (panel q i) w = measure q w i ^ 2 := by
  have a (x : ℕ) : (if x ∈ panel q i then -w x else w x) =
      w x - 2 * (if x ∈ panel q i then w x else 0) := by split <;> ring
  unfold read measure
  simp_rw [a]
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr (insideD hq hi)]

lemma forces (hq : q ∈ swaps) (he : e ∈ I)
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x)
    (hc : 3 ≤ (live w).card)
    (agree : ∀ i ∈ I, i ≠ e → read (panel q i) w = read (panel q i) v) :
    Readings q e (w+v) (w-v) := by
  have sub : live w ⊆ live (w+v) := by
    intro x hx
    obtain ⟨hx,u⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,add_pos_of_pos_of_nonneg u (hv _ hx)⟩
  refine ⟨hq,he,⟨fun x hx => add_nonneg (hw x hx) (hv x hx),?_,
    hc.trans (card_le_card sub),?_⟩,?_,?_⟩
  · simp [diff]
  · simp [active,score]
  · intro x hx
    obtain ⟨hx,nz⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    change w x - v x ≠ 0 at nz
    change 0 < w x + v x
    rcases nz.lt_or_gt with l|l <;> linarith [hw x hx,hv x hx]
  intro i hi
  obtain ⟨gi,ne,nz⟩ := mv hi
  have ok := agree i gi ne
  rw [equation_read hq gi,equation_read hq gi] at ok
  have t := sq_eq_sq_iff_eq_or_eq_neg.mp ok
  simp only [measure,Half,Pi.sub_apply,Pi.add_apply,sum_add_distrib,sum_sub_distrib] at t nz ⊢
  rcases t with t|t
  · exact (nz (by linarith only [t])).elim
  linarith only [t]

def Ready := ∀ p ∈ swaps, PairGood p ∧ Passed p ∧ Sound p ∧ solid p

lemma erase_pull {F : ℕ → Finset ℕ} {E : Finset ℕ}
    (inj : Set.InjOn F (↑I : Set ℕ)) (he : E ∈ I.image F)
    (agree : ∀ U ∈ (I.image F).erase E, read U w = read U v) :
    ∃ j ∈ I, ∀ i ∈ I, i ≠ j → read (F i) w = read (F i) v := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  exact ⟨j,hj,fun i hi n => agree _ (mem_erase.mpr
    ⟨fun a => n (inj hi hj a),mem_image_of_mem F hi⟩)⟩

lemma base_stable (he : e ∈ I)
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x) (hc : 3 ≤ (live w).card)
    (law : ∀ i ∈ I, i ≠ e → read (R i) w = read (R i) v) :
    ∀ x ∈ D, (w-v) x = 0 := by
  refine Extra.recover Extra.collision he (make_scene hw hv hc ?_)
  intro i hi n
  have u := law i hi n
  rwa [read,read,readout,readout] at u

lemma recover_sheet (good : Safe) (ok : Ready) (hq : q ∈ lost) (he : e ∈ I)
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x) (hc : 3 ≤ (live w).card)
    (law : ∀ i ∈ I, i ≠ e → read (sheet q i) w = read (sheet q i) v) :
    ∀ x ∈ D, (w-v) x = 0 := by
  rcases splitQ hq with eq|sw
  · apply base_stable he hw hv hc
    intro i hi n
    have u := law i hi n
    rwa [sheet,ite_eq_left eq] at u
  obtain ⟨a,b,c,d⟩ := ok q sw
  refine recover_panel good a b c d (forces sw he hw hv hc ?_)
  intro i hi n
  have u := law i hi n
  rwa [sheet,ite_eq_right (spec sw).2.2] at u

theorem stable (good : Safe) (ok : Ready) (hq : q ∈ lost)
    (E) (he : E ∈ I.image (sheet q))
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x) (hc : 3 ≤ (live w).card)
    (agree : ∀ U ∈ (I.image (sheet q)).erase E, read U w = read U v) :
    ∀ x ∈ D, w x = v x := by
  obtain ⟨e,he,law⟩ := erase_pull (unique hq) he agree
  have z := recover_sheet good ok hq he hw hv hc law
  exact fun x hx => sub_eq_zero.mp (z x hx)

theorem witnesses (good : Safe) (ok : Ready) (masks : Masks) (i) (hi : i ∈ lost) :
    ∃ H : Finset (Finset ℕ), H.card = 176 ∧ fixed ⊆ H ∧
      (if i ∈ lost then insert 81 (JRSeven.row i) else JRSeven.row i) ∈ H ∧
      (∀ U ∈ H, allowedCut U) ∧
      ∀ E ∈ H, ∀ w v : ℕ → ℝ, ((∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (live w).card) →
        ((∀ x ∈ D, 0 ≤ v x) ∧ 3 ≤ (live v).card) →
        (∀ U ∈ H.erase E,read U w = read U v) → ∀ x ∈ D,w x = v x := by
  refine ⟨I.image (sheet i),?_,fixed_sub hi,by rw [ite_eq_left hi];exact chosen hi,?_,?_⟩
  · rw [card_image_of_injOn (unique hi),I,card_range]
  · intro U hU
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hU
    exact admitted masks hi hj
  · intro E he w v hw hv
    exact stable good ok hi E he hw.1 hv.1 hw.2

end

end RepairFamily
