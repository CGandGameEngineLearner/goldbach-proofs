import Conjectures.TriangleLogSaving.Gc06.Axis

open Finset
open scoped Classical
noncomputable section
namespace TileC

variable {k : ℕ}

private def dropAt (a : Ix k) (x : Vec k) : Vec k :=
  (x.1, Function.update x.2 a 0)

private theorem sameOther {a b : Ix k} {x y : Vec k} (h : dropAt a x = dropAt a y)
    (hb : b ≠ a) : x.2 b = y.2 b := by
  simpa [dropAt, hb] using congrArg (fun z : Vec k => z.2 b) h

private theorem thick (A : Finset (Ix k)) (S : Finset (Vec k)) (hs : S.Nonempty)
    (h : ∀ a ∈ A, ∀ x ∈ S, ∃ y ∈ S, dropAt a y = dropAt a x ∧ y ≠ x) :
    2^A.card ≤ S.card := by
  induction A using Finset.induction_on generalizing S with
  | empty => simpa using card_pos.mpr hs
  | @insert a A ha ih =>
    obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy, he, hn⟩ := h a (mem_insert_self ..) x hx
    have hne : y.2 a ≠ x.2 a := by
      intro hh
      apply hn
      refine Prod.ext (by have heq := congrArg Prod.fst he; exact heq) ?_
      funext b
      by_cases hb : b = a
      · exact hb ▸ hh
      · exact sameOther he hb
    have part (p : ℤ → Prop) [DecidablePred p] (z : Vec k) (hz : z ∈ S) (hp : p (z.2 a)) :
        2^A.card ≤ (S.filter fun w => p (w.2 a)).card := by
      apply ih _ ⟨z, mem_filter.mpr ⟨hz, hp⟩⟩
      intro b hb w hw
      obtain ⟨hw, hpw⟩ := mem_filter.mp hw
      obtain ⟨t, ht, het, hnt⟩ := h b (mem_insert_of_mem hb) w hw
      have hat : a ≠ b := by rintro rfl; contradiction
      exact ⟨t, mem_filter.mpr ⟨ht, (sameOther het hat).symm ▸ hpw⟩, het, hnt⟩
    rw [card_insert_of_notMem ha, pow_succ, mul_two]
    exact (Nat.add_le_add (part (· = x.2 a) x hx rfl) (part (· ≠ x.2 a) y hy hne)).trans_eq
      (card_filter_add_card_filter_not (s := S) (fun w : Vec k => w.2 a = x.2 a))

private def phase (a : Ix k) (x : Vec k) : ℝ := if x.2 a % 4 < 2 then 1 else -1

private def toggle (a : Ix k) (d : Ix k → ℤ) := Function.update d a (-d a)

private theorem toggle_mem {j : Fin 4} {a : Ix k} (ha : a ∈ axes k j)
    (d : Ix k → ℤ) (hd : d ∈ shape k j) : toggle a d ∈ shape k j := by
  obtain ⟨e, _, rfl⟩ := mem_image.mp hd
  refine mem_image.mpr ⟨Function.update e a.2 (!e a.2), mem_univ _, ?_⟩
  funext b
  by_cases h : b = a
  · subst b
    cases he : e a.2 <;> simp [toggle, digit, ha, he]
  rw [toggle, Function.update_of_ne h]
  by_cases hb : b ∈ axes k j
  · have hh : b.2 ≠ a.2 := fun he => h (Prod.ext
      ((mem_filter.mp hb).2.1.trans (mem_filter.mp ha).2.1.symm) he)
    simp [digit, hh]
  · simp [digit, hb]

private theorem vanishAxis {j : Fin 4} {a : Ix k} (ha : a ∈ axes k j)
    (x : Vec k) (w : ℝ) (f : Vec k → ℝ) :
    ∑ d ∈ shape k j, w * (phase a (x + (0,d)) * f (dropAt a (x + (0,d)))) = 0 := by
  have val (d : Ix k → ℤ) (hd : d ∈ shape k j) : d a = 1 ∨ d a = -1 := by
    obtain ⟨e, _, rfl⟩ := mem_image.mp hd
    simp only [digit, ite_eq_left ha]
    split <;> simp
  refine sum_involution (fun d _ => toggle a d) ?_ ?_ (toggle_mem ha) ?_
  · intro d hd
    have eq : dropAt a (x + (0,toggle a d)) = dropAt a (x + (0,d)) := by
      refine Prod.ext rfl ?_
      funext b
      by_cases hb : b = a <;> simp [dropAt, toggle, hb]
    have neg : phase a (x + (0,toggle a d)) = -phase a (x + (0,d)) := by
      have := val d hd
      simp only [phase, Prod.snd_add, Pi.add_apply, toggle, Function.update_self]
      split_ifs <;> first | omega | ring
    rw [eq, neg]
    ring
  · intro d hd _ he
    have := val d hd
    have hh := congrFun he a
    simp only [toggle, Function.update_self] at hh
    omega
  · intro d _
    funext b
    by_cases hb : b = a <;> simp [toggle, hb]

private def lump (a : Ix k) (S : Finset (Vec k)) (h : Vec k → ℝ) (y : Vec k) :=
  ∑ x ∈ S with dropAt a x = y, h x * phase a x

private theorem collectAt (a : Ix k) (S : Finset (Vec k)) (h : Vec k → ℝ)
    (f : Vec k → ℝ) :
    ∑ y ∈ (S.image (dropAt a)).filter (fun z => lump a S h z ≠ 0), lump a S h y * f y =
      ∑ x ∈ S, (h x * phase a x) * f (dropAt a x) := by
  rw [sum_filter_of_ne (by
    intro y _ hy
    exact left_ne_zero_of_mul hy)]
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to
    (fun x hx => mem_image_of_mem (dropAt a) hx) (fun x => (h x * phase a x) * f (dropAt a x)))
  refine sum_congr rfl fun y _ => ?_
  rw [lump, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

private theorem othersAt {j l : Fin 4} {a : Ix k} (ha : a ∈ axes k j) (hl : l ≠ j)
    (S : Finset (Vec k)) (h f : Vec k → ℝ) :
    ∑ y ∈ (S.image (dropAt a)).filter (fun z => lump a S h z ≠ 0),
        ∑ d ∈ shape k l, lump a S h y * f (y + (0,d)) =
      ∑ x ∈ S, ∑ d ∈ shape k l, h x * (phase a (x + (0,d)) * f (dropAt a (x + (0,d)))) := by
  rw [sum_comm, sum_comm (s := S)]
  refine sum_congr rfl fun d hd => ?_
  refine (collectAt a S h (fun y => f (y + (0,d)))).trans ?_
  have hd0 : d a = 0 := by
    obtain ⟨e, _, rfl⟩ := mem_image.mp hd
    have hna : a ∉ axes k l := fun hh => hl
      ((mem_filter.mp hh).2.1.symm.trans (mem_filter.mp ha).2.1)
    simp [digit, hna]
  refine sum_congr rfl fun x _ => ?_
  have eq : dropAt a (x + (0,d)) = dropAt a x + (0,d) := by
    refine Prod.ext rfl ?_
    funext b
    by_cases hb : b = a <;> simp [dropAt, hb, hd0]
  rw [eq, mul_assoc]
  simp [phase, hd0]

theorem project {k : ℕ} (U : Fin 4 → Finset (Vec k)) (h : Fin 4 → Vec k → ℝ)
    (he : kills U h) (hu : ∀ i, ∀ x ∈ U i, h i x ≠ 0)
    (i j : Fin 4) (hn : i ≠ j) (hi : (U i).Nonempty)
    (hb : (U i).card < 2^(axes k j).card) :
    ∃ (V : Fin 4 → Finset (Vec k)) (v : Fin 4 → Vec k → ℝ),
      kills V v ∧ (∀ l, ∀ x ∈ V l, v l x ≠ 0) ∧ (V i).Nonempty ∧ V j = ∅ ∧
      ∀ l, (V l).card ≤ (U l).card := by
  have iso : ∃ a ∈ axes k j, ∃ x ∈ U i, ∀ y ∈ U i, dropAt a y = dropAt a x → y = x := by
    by_contra! bad
    exact hb.not_ge (thick _ _ hi bad)
  obtain ⟨a, ha, x, hx, alone⟩ := iso
  let v (l : Fin 4) := lump a (U l) (h l)
  let V (l : Fin 4) := if l = j then ∅ else
    ((U l).image (dropAt a)).filter (fun z => v l z ≠ 0)
  refine ⟨V, v, ?_, ?_, ?_, by simp [V], ?_⟩
  · intro f
    refine Eq.trans ?_ (he (fun z => phase a z * f (dropAt a z)))
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l = j
    · subst l
      rw [show V j = ∅ by simp [V], sum_empty]
      exact (sum_eq_zero fun y _ => vanishAxis ha y (h j y) f).symm
    · simp only [V, ite_eq_right hl]
      exact othersAt ha hl (U l) (h l) f
  · intro l y hy
    by_cases hl : l = j
    · simp [V, hl] at hy
    · simp only [V, ite_eq_right hl] at hy
      exact (mem_filter.mp hy).2
  · refine ⟨dropAt a x, ?_⟩
    simp only [V, ite_eq_right hn]
    refine mem_filter.mpr ⟨mem_image_of_mem _ hx, ?_⟩
    have hs : ((U i).filter fun y => dropAt a y = dropAt a x) = {x} := by
      ext y
      rw [mem_filter, mem_singleton]
      exact ⟨fun hh => alone y hh.1 hh.2, by rintro rfl; exact ⟨hx, rfl⟩⟩
    simp only [v, lump, hs, sum_singleton]
    exact mul_ne_zero (hu i x hx) (by unfold phase; split <;> norm_num)
  · intro l
    unfold V
    split
    · simp
    · exact (card_filter_le _ _).trans card_image_le

end TileC
