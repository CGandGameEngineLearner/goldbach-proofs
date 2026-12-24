import Conjectures.Vizing.TargetDominationFourTwoCenterThreeHCore.Foundation

section
-- VzReserve
/-!
Reserving spare columns in the project collaboration's Vizing argument.
Each used spare column supplies the opposite color to one bad column in
its closed neighborhood. Unused spare columns avoid all remaining demands.
-/

open Finset
open scoped Classical

namespace Vz.Board

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  (F : Board G H)

theorem reserve {I : Finset W} (T : Finset W) (bad : ∀ u ∈ T, F.bad u) :
    ∃ (L : Finset W) (T' : Finset W) (Z : Palette W), L ⊆ F.spare I ∧ T' ⊆ T ∧
      Palette.price Z + L.card ≤ (F.spare I).card ∧
      (∀ u ∈ T, u ∉ T' → ∀ c, F.token c u → Sees H (Z (!c)) u) ∧
      (∀ w ∈ F.spare I, w ∉ L → ∃ u, Near H u w ∧ u ∉ T' ∧
         ∃ c, F.token c u ∧ Sees H (Z (!c)) w) ∧
      (∀ w ∈ L, ∀ u ∈ T', ¬ Near H u w) := by
  let S := (F.spare I).filter (Sees H T)
  have choose_near : ∀ w : W, ∃ u : W, ∃ c : Bool, w ∈ S →
      u ∈ T ∧ Near H u w ∧ F.token c u ∧ ¬ F.reads (!c) u := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨u, hu, near⟩ := (mem_filter.mp hw).2
      obtain ⟨c, t, no⟩ := bad u hu
      exact ⟨u, c, fun _ => ⟨hu, near, t, no⟩⟩
    · exact ⟨w, false, fun h => (hw h).elim⟩
  choose u c chosen using choose_near
  let Z := Palette.byColor S (fun w => !(c w)) id
  have paid : ∀ w ∈ S, w ∈ Z (!(c w)) :=
    fun _ hw => Palette.byColor_has (f := id) (col := fun w => !(c w)) hw
  refine ⟨F.spare I \ S, T \ S.image u, Z, sdiff_subset, sdiff_subset, ?_, ?_, ?_, ?_⟩
  · have hS : S ⊆ F.spare I := filter_subset _ _
    exact (Nat.add_le_add_right (Palette.byColor_le S (fun w => !(c w)) id) _).trans_eq
      (by rw [Nat.add_comm, card_sdiff_add_card_eq_card hS])
  · intro v hv gone d hd
    have used : v ∈ S.image u := by
      by_contra n
      exact gone (mem_sdiff.mpr ⟨hv, n⟩)
    obtain ⟨w, hw, rfl⟩ := mem_image.mp used
    obtain ⟨_, near, _, no⟩ := chosen w hw
    have eq : d = c w := by
      by_contra ne
      have flip : d = !(c w) := by cases d <;> cases h : c w <;> simp_all
      exact no (F.reads_self (flip ▸ hd))
    rw [eq]
    exact ⟨w, paid w hw, near.symm⟩
  · intro w hw used
    have ws : w ∈ S := by
      by_contra n
      exact used (mem_sdiff.mpr ⟨hw, n⟩)
    obtain ⟨_, near, t, _⟩ := chosen w ws
    exact ⟨u w, near, fun h => (mem_sdiff.mp h).2 (mem_image_of_mem u ws),
      c w, t, sees_self (paid w ws)⟩
  · intro w hw v hv near
    obtain ⟨sp, no⟩ := mem_sdiff.mp hw
    exact no (mem_filter.mpr ⟨sp, v, (mem_sdiff.mp hv).1, near⟩)

end Vz.Board
end

section
-- VzKonig
/-!
Kőnig's theorem in the form used by the two-block argument.
Minimize the cover and apply Mathlib's finite Hall marriage theorem to
neighbors outside the cover. The second lemma needs no bipartition.
-/
open Finset
open scoped Classical

namespace Vz

theorem konig {W : Type} [Fintype W] (A : Finset W) (R : W → W → Prop) (side : W → Bool)
    (sym : ∀ u ∈ A, ∀ v ∈ A, R u v → R v u)
    (bi : ∀ u ∈ A, ∀ v ∈ A, R u v → side u ≠ side v) :
    ∃ (C : Finset W) (m : W → W), C ⊆ A ∧
      (∀ u ∈ A, ∀ v ∈ A, R u v → u ∈ C ∨ v ∈ C) ∧
      (∀ u ∈ C, m u ∈ A ∧ m u ∉ C ∧ R u (m u)) ∧ Set.InjOn m (↑C : Set W) := by
  let covers := fun C : Finset W => ∀ u ∈ A, ∀ v ∈ A, R u v → u ∈ C ∨ v ∈ C
  have full : covers A := fun _ hu _ _ _ => Or.inl hu
  obtain ⟨C, hC, least⟩ := exists_min_image (A.powerset.filter covers) card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, full⟩⟩
  obtain ⟨sub, cov⟩ := mem_filter.mp hC
  have ca : C ⊆ A := mem_powerset.mp sub
  let t := fun u : ↥C => (A \ C).filter (R u)
  have hall : ∀ s : Finset ↥C, s.card ≤ (s.biUnion t).card := by
    intro s
    let U := s.biUnion t
    have half (b : Bool) :
        (s.filter fun u : ↥C => side u = b).card ≤ (U.filter fun v => side v ≠ b).card := by
      let X := (s.filter fun u : ↥C => side u = b).image Subtype.val
      let Y := U.filter fun v => side v ≠ b
      have xc : X ⊆ C := by
        intro x hx
        obtain ⟨u, _, rfl⟩ := mem_image.mp hx
        exact u.property
      have sub' : (C \ X) ∪ Y ⊆ A := by
        intro v hv
        rcases mem_union.mp hv with h | h
        · exact ca (mem_sdiff.mp h).1
        · obtain ⟨u, _, hu⟩ := mem_biUnion.mp (mem_filter.mp h).1
          exact (mem_sdiff.mp (mem_filter.mp hu).1).1
      have first (u : W) (hu : u ∈ C) (v : W) (hv : v ∈ A) (e : R u v) :
          u ∈ (C \ X) ∪ Y ∨ v ∈ (C \ X) ∪ Y := by
        by_cases ux : u ∈ X
        · obtain ⟨w, hw, rfl⟩ := mem_image.mp ux
          have vs : side v ≠ b := by
            rw [← (mem_filter.mp hw).2]
            exact (bi _ (ca hu) _ hv e).symm
          right
          by_cases vc : v ∈ C
          · refine mem_union_left _ (mem_sdiff.mpr ⟨vc, ?_⟩)
            intro vx
            obtain ⟨z, hz, rfl⟩ := mem_image.mp vx
            exact vs (mem_filter.mp hz).2
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_biUnion.mpr
              ⟨w, (mem_filter.mp hw).1, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv, vc⟩, e⟩⟩, vs⟩)
        · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hu, ux⟩))
      have newcov : covers ((C \ X) ∪ Y) := by
        intro u hu v hv e
        rcases cov u hu v hv e with a | a
        · exact first u a v hv e
        · exact (first v a u hu (sym _ hu _ hv e)).symm
      have h := (least _ (mem_filter.mpr ⟨mem_powerset.mpr sub', newcov⟩)).trans
        (card_union_le _ Y)
      rw [card_sdiff_of_subset xc] at h
      have cc := card_le_card xc
      have xy : X.card ≤ Y.card := by omega
      unfold X at xy
      rwa [card_image_of_injective _ Subtype.val_injective] at xy
    have same (s : Finset W) :
        (s.filter fun x => side x = false).card + (s.filter fun x => side x = true).card = s.card := by
      simpa using card_filter_add_card_filter_not (s := s) (fun x => side x = false)
    have h1 := half false
    have h2 := half true
    have hx := card_filter_add_card_filter_not (s := s) (fun u => side u = false)
    have hy := same U
    simp only [ne_eq, Bool.not_eq_true, Bool.not_eq_false] at h1 h2 hx
    change s.card ≤ U.card
    omega
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let m (u : W) := if h : u ∈ C then f ⟨u, h⟩ else u
  have em (u : W) (hu : u ∈ C) : m u = f ⟨u, hu⟩ := dite_eq_left hu
  refine ⟨C, m, ca, cov, ?_, ?_⟩
  · intro u hu
    rw [em u hu]
    obtain ⟨mem, he⟩ := mem_filter.mp (hf ⟨u, hu⟩)
    exact ⟨(mem_sdiff.mp mem).1, (mem_sdiff.mp mem).2, he⟩
  · intro u hu v hv e
    rw [em u hu, em v hv] at e
    exact congrArg Subtype.val (inj e)

theorem max_pairs {W : Type} [Fintype W] (A : Finset W) (R : W → W → Prop)
    (ir : ∀ u ∈ A, ¬ R u u) :
    ∃ (C : Finset W) (m : W → W), C ⊆ A ∧
      (∀ u ∈ A, ∀ v ∈ A, R u v → u ∈ C ∨ u ∈ C.image m ∨ v ∈ C ∨ v ∈ C.image m) ∧
      (∀ u ∈ C, m u ∈ A ∧ m u ∉ C ∧ R u (m u)) ∧ Set.InjOn m (↑C : Set W) := by
  let ok := fun C : Finset W => ∃ m : W → W,
    (∀ u ∈ C, m u ∈ A ∧ m u ∉ C ∧ R u (m u)) ∧ Set.InjOn m (↑C : Set W)
  have nil : ok ∅ := ⟨id, by simp, Function.injective_id.injOn⟩
  obtain ⟨C, hC, largest⟩ := exists_max_image (A.powerset.filter ok) card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), nil⟩⟩
  obtain ⟨hsub, m, hm, inj⟩ := mem_filter.mp hC
  have sub : C ⊆ A := mem_powerset.mp hsub
  refine ⟨C, m, sub, ?_, hm, inj⟩
  intro u hu v hv e
  by_contra! bad
  obtain ⟨uc, ui, vc, vi⟩ := bad
  have vu : v ≠ u := by intro eq; subst v; exact ir u hu e
  let f := fun w => if w = u then v else m w
  have old (w : W) (hw : w ∈ C) : f w = m w :=
    ite_eq_right (show w ≠ u by rintro rfl; contradiction)
  have new : f u = v := ite_eq_left rfl
  have good : ok (insert u C) := by
    refine ⟨f, ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | h
      · rw [new]
        exact ⟨hv, by simpa only [mem_insert, not_or] using And.intro vu vc, e⟩
      · rw [old _ h]
        refine ⟨(hm w h).1, ?_, (hm w h).2.2⟩
        intro hw'
        rcases mem_insert.mp hw' with a | a
        · exact ui (mem_image.mpr ⟨w, h, a⟩)
        · exact (hm w h).2.1 a
    · rw [coe_insert, Set.injOn_insert uc]
      refine ⟨?_, ?_⟩
      · intro x hx y hy eq
        rw [old _ hx, old _ hy] at eq
        exact inj hx hy eq
      · rintro ⟨x,hx,eq⟩
        rw [old _ hx, new] at eq
        exact vi (mem_image.mpr ⟨x, hx, eq⟩)
  exact (card_lt_card (ssubset_insert uc)).not_ge
    (largest _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu sub), good⟩))

end Vz
end

section
-- VzTrim
/-!
Two-stage removal from the project collaboration's Vizing argument.
The same-color step uses the matching idea in BlockLedger §3. On the
remaining vertices a bipartite vertex cover only charges its selected
endpoints. A common neighbor receives a total and a color payment.
-/

open Finset
open scoped Classical

noncomputable section
namespace Vz
namespace Trimming

variable {W : Type} {H : SimpleGraph W}

private def share (H : SimpleGraph W) (J : Bool → Finset W) (u v : W) : Prop :=
  u ≠ v ∧ (∃ i, u ∈ J i ∧ v ∈ J i) ∧ ∃ z, Near H u z ∧ Near H v z

private def remove (J : Bool → Finset W) (i : Bool) (u v : W) : Bool → Finset W :=
  fun j => if j = i then ((J j).erase u).erase v else J j

private def give (D : Bool → Finset W) (i : Bool) (z : W) : Bool → Finset W :=
  fun j => if j = i then insert z (D j) else D j

private def cost (F : Bool → Finset W) : ℕ := (F false).card + (F true).card

private theorem cost_remove {J : Bool → Finset W} {i : Bool} {u v : W}
    (hu : u ∈ J i) (hv : v ∈ J i) (ne : u ≠ v) :
    cost (remove J i u v) + 2 = cost J := by
  have h := card_erase_add_one hu
  have g := card_erase_add_one (mem_erase.mpr ⟨ne.symm, hv⟩)
  cases i <;> simp [cost, remove] <;> omega

private theorem cost_give (D : Bool → Finset W) (i : Bool) (z : W) :
    cost (give D i z) ≤ cost D + 1 := by
  have h := card_insert_le z (D i)
  cases i <;> simp [cost, give] <;> omega

private theorem mem_remove {J : Bool → Finset W} {i j : Bool} {u v x : W}
    (hx : x ∈ J j) (hu : x ≠ u) (hv : x ≠ v) : x ∈ remove J i u v j := by
  unfold remove
  split
  · exact mem_erase.mpr ⟨hv, mem_erase.mpr ⟨hu, hx⟩⟩
  · exact hx

private theorem total_give {J D : Bool → Finset W} {u v z : W} {i : Bool}
    (hu : Near H u z) (hv : Near H v z)
    (h : ∀ j, Cov H (D j) (remove J i u v j)) :
    ∀ j, Cov H (give D i z j) (J j) := by
  intro j w hw
  by_cases hi : j = i
  · subst j
    simp only [give, ↓reduceIte]
    by_cases eu : w = u
    · subst w
      exact ⟨z, mem_insert_self .., hu.symm⟩
    by_cases ev : w = v
    · subst w
      exact ⟨z, mem_insert_self .., hv.symm⟩
    exact (h i w (mem_remove hw eu ev)).mono (subset_insert ..)
  · simpa only [give, hi, ↓reduceIte] using
      h j w (by simpa only [remove, hi, ↓reduceIte] using hw)

private theorem give_sub (D : Bool → Finset W) (i j : Bool) (z : W) :
    D j ⊆ give D i z j := by
  unfold give
  split
  · exact subset_insert ..
  · exact Subset.rfl

private theorem allocate (col : W → Bool) (J : Bool → Finset W) (C : Finset W)
    (m : W → W) (inj : Set.InjOn m (↑C : Set W))
    (pairs : ∀ w ∈ C, m w ∉ C ∧ share H J w (m w)) :
    ∃ D X : Bool → Finset W, (∀ i, Cov H (D i) (J i)) ∧
      (∀ w ∈ C, Sees H (X (!(col w))) w ∧ Sees H (X (!(col w))) (m w)) ∧
      cost D + cost X ≤ cost J := by
  induction C using Finset.induction_on generalizing J with
  | empty =>
    refine ⟨J, fun _ => ∅, fun _ _ h => sees_self h, ?_, ?_⟩
    · simp
    · simp [cost]
  | @insert u C hu ih =>
    obtain ⟨out, ne, ⟨i, ui, mi⟩, z, uz, mz⟩ := pairs u (mem_insert_self ..)
    have inner : ∀ w ∈ C, m w ∉ C ∧ share H (remove J i u (m u)) w (m w) := by
      intro w hw
      obtain ⟨away, wn, ⟨j, wj, mj⟩, near⟩ := pairs w (mem_insert_of_mem hw)
      have wu : w ≠ u := fun e => hu (e ▸ hw)
      have wm : w ≠ m u := fun e => out (mem_insert_of_mem (e ▸ hw))
      have mu : m w ≠ u := fun e => away (e.symm ▸ mem_insert_self ..)
      have mm : m w ≠ m u := fun e => wu (inj (mem_insert_of_mem hw) (mem_insert_self ..) e)
      exact ⟨fun h => away (mem_insert_of_mem h), wn,
        ⟨j, mem_remove wj wu wm, mem_remove mj mu mm⟩, near⟩
    have inj' : Set.InjOn m (↑C : Set W) :=
      fun _ ha _ hb => inj (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    obtain ⟨D, X, hD, hX, hcost⟩ := ih _ inj' inner
    refine ⟨give D i z, give X (!(col u)) z, total_give uz mz hD, ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · simp only [give]
        exact ⟨⟨z, mem_insert_self .., uz.symm⟩, ⟨z, mem_insert_self .., mz.symm⟩⟩
      · exact ⟨(hX w hw).1.mono (give_sub ..), (hX w hw).2.mono (give_sub ..)⟩
    · have hd := cost_give D i z
      have hx := cost_give X (!(col u)) z
      have h := cost_remove ui mi ne
      omega

end Trimming

open Trimming

theorem trim {W : Type} [Fintype W] (H : SimpleGraph W) (J : Bool → Finset W)
    (T₀ : Finset W) (col : W → Bool) :
    ∃ (T : Finset W) (D X : Bool → Finset W), T ⊆ T₀ ∧
      (∀ i, Cov H (D i) (J i)) ∧
      (∀ w ∈ T₀, w ∉ T → Sees H (X (!(col w))) w) ∧
      (∀ i, ∀ u ∈ T, u ∈ J i → ∀ v ∈ T, v ∈ J i → ∀ z, Near H u z → Near H v z → u = v) ∧
      (D false).card + (D true).card + (X false).card + (X true).card ≤
        (J false).card + (J true).card := by
  obtain ⟨C, m, _, cover, pairs, inj⟩ := max_pairs T₀
    (fun u v => share H J u v ∧ col u = col v) (fun _ _ h => h.1.1 rfl)
  let A := T₀ \ (C ∪ C.image m)
  have rem : ∀ u ∈ A, u ∈ T₀ ∧ u ∉ C ∧ u ∉ C.image m := by
    intro u hu
    obtain ⟨hu₀, hn⟩ := mem_sdiff.mp hu
    exact ⟨hu₀, fun h => hn (mem_union_left _ h), fun h => hn (mem_union_right _ h)⟩
  have sym : ∀ u ∈ A, ∀ v ∈ A, share H J u v → share H J v u := by
    rintro u _ v _ ⟨ne, ⟨i, a, b⟩, z, c, d⟩
    exact ⟨ne.symm, ⟨i, b, a⟩, z, d, c⟩
  have bi : ∀ u ∈ A, ∀ v ∈ A, share H J u v → col u ≠ col v := by
    intro u hu v hv h e
    obtain ⟨u₀, uc, um⟩ := rem u hu
    obtain ⟨v₀, vc, vm⟩ := rem v hv
    rcases cover u u₀ v v₀ ⟨h, e⟩ with t | t | t | t
    · exact uc t
    · exact um t
    · exact vc t
    · exact vm t
  obtain ⟨B, k, sub, hit, paired, kinj⟩ := konig A (share H J) col sym bi
  let g (w : W) := if w ∈ C then m w else k w
  have gc : ∀ w ∈ C, g w = m w := by
    intro w hw
    simp [g, hw]
  have gb : ∀ w ∈ B, g w = k w := by
    intro w hw
    simp [g, (rem w (sub hw)).2.1]
  have im : ∀ w ∈ C, m w ∈ C.image m := fun _ hw => mem_image_of_mem _ hw
  have out : ∀ w ∈ B, k w ∉ C.image m :=
    fun w hw => (rem _ (paired w hw).1).2.2
  have ginj : Set.InjOn g (↑(C ∪ B) : Set W) := by
    intro u hu v hv e
    rcases mem_union.mp hu with cu | bu <;> rcases mem_union.mp hv with cv | bv
    · rw [gc _ cu, gc _ cv] at e
      exact inj cu cv e
    · rw [gc _ cu, gb _ bv] at e
      exact (out _ bv (e ▸ im _ cu)).elim
    · rw [gb _ bu, gc _ cv] at e
      exact (out _ bu (e.symm ▸ im _ cv)).elim
    · rw [gb _ bu, gb _ bv] at e
      exact kinj bu bv e
  have gp : ∀ w ∈ C ∪ B, g w ∉ C ∪ B ∧ share H J w (g w) := by
    intro w hw
    rcases mem_union.mp hw with c | b
    · rw [gc _ c]
      obtain ⟨_, away, h, _⟩ := pairs w c
      exact ⟨fun h' => (mem_union.mp h').elim away
        (fun hb => (rem _ (sub hb)).2.2 (im _ c)), h⟩
    · rw [gb _ b]
      obtain ⟨hA, away, h⟩ := paired w b
      exact ⟨fun h' => (mem_union.mp h').elim (rem _ hA).2.1 away, h⟩
  obtain ⟨D, X, hd, hx, bd⟩ := allocate col J _ _ ginj gp
  refine ⟨A \ B, D, X, fun w hw => (rem w (mem_sdiff.mp hw).1).1, hd, ?_, ?_, ?_⟩
  · intro w hw h
    by_cases c : w ∈ C
    · exact (hx w (mem_union_left _ c)).1
    by_cases m' : w ∈ C.image m
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp m'
      have e := (hx v (mem_union_left _ hv)).2
      rw [gc v hv, (pairs v hv).2.2.2] at e
      exact e
    have a : w ∈ A := mem_sdiff.mpr ⟨hw, fun h' => (mem_union.mp h').elim c m'⟩
    have b : w ∈ B := by
      by_contra nb
      exact h (mem_sdiff.mpr ⟨a, nb⟩)
    exact (hx w (mem_union_right _ b)).1
  · intro i u hu ui v hv vi z uz vz
    obtain ⟨au, bu⟩ := mem_sdiff.mp hu
    obtain ⟨av, bv⟩ := mem_sdiff.mp hv
    by_contra ne
    exact (hit u au v av ⟨ne, ⟨i, ui, vi⟩, z, uz, vz⟩).elim bu bv
  · simpa only [cost, Nat.add_assoc] using bd

end Vz
end
end

section
-- VzPick
/-!
Selection of the movable columns in the Vizing project collaboration.
First pay from isolated auxiliary positions, then reserve spare columns.
-/

open Finset
open scoped Classical

namespace Vz.Board

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  (F : Board G H)

private theorem bare_of_loose {I : Finset W} {w : W} {i : Bool}
    (hw : w ∈ F.loose I) (a : F.aux i w) : w ∈ F.bare I i := by
  have d := (mem_filter.mp hw).2.2
  have lone := (F.debt_quiet d).2 i a
  obtain ⟨x, hx, ne⟩ := a
  have off : F.b i ∉ F.X w := fun h => ne (card_le_one.mp (F.small d.1 d.2.1 i)
    _ hx _ (mem_inter.mpr ⟨h, F.center_mem i⟩))
  exact mem_filter.mpr ⟨d.1, F.block_pos.mpr ⟨x, hx⟩, off, lone⟩

theorem pick (I : Finset W) :
    ∃ (T L : Finset W) (D Z : Palette W), F.Pool I T ∧ L ⊆ F.spare I ∧
      (∀ i, Cov H (D i) (F.bare I i)) ∧
      Palette.price D + Palette.price Z + L.card ≤ Palette.price (F.bare I) + (F.spare I).card ∧
      (∀ w ∈ L, ∀ u ∈ T, ¬ Near H u w) ∧
      ∀ X : Palette W, Delivery H F.P T F.active X →
        ∀ w, w ∈ F.loose I ∨ (w ∈ F.spare I ∧ w ∉ L) → Palette.Has H (Palette.union X Z) w := by
  have orig : ∀ w, ∃ c, w ∈ F.loose I → F.token c w := by
    intro w
    by_cases hw : w ∈ F.loose I
    · obtain ⟨c, t, _⟩ := (mem_filter.mp hw).2.1
      exact ⟨c, fun _ => t⟩
    · exact ⟨false, fun h => (hw h).elim⟩
  choose col tok using orig
  obtain ⟨U, D, A, sub, cov, paid, sep, cost⟩ := trim H (F.bare I) (F.loose I) col
  obtain ⟨L, T, B, ls, ts, fee, paid', witness, far⟩ :=
    F.reserve (I := I) U (fun _ hu => (mem_filter.mp (sub hu)).2.1)
  have tl : T ⊆ F.loose I := ts.trans sub
  refine ⟨T, L, D, Palette.union A B, ⟨tl, ?_⟩, ls, cov, ?_, far, ?_⟩
  · intro i u hu au v hv av
    exact sep i u (ts hu) (F.bare_of_loose (tl hu) au)
      v (ts hv) (F.bare_of_loose (tl hv) av)
  · have comb := Palette.price_union A B
    unfold Palette.price at comb fee ⊢
    omega
  · intro X hX w hw
    rcases hw with loose | ⟨sp, nl⟩
    · by_cases stay : w ∈ T
      · exact (hX.serve w stay).left
      have t := tok w loose
      have own : Sees H (X (col w)) w := sees_self (hX.stay _ w (F.mem_P.mpr t) stay)
      refine Palette.has_iff (Palette.left own) (Palette.right ?_)
      by_cases h : w ∈ U
      · exact Palette.right (paid' w h stay _ t)
      · exact Palette.left (paid w loose h)
    · obtain ⟨u, a, away, c, t, opposite⟩ := witness w sp nl
      have own : Sees H (X c) w := ⟨u, hX.stay _ u (F.mem_P.mpr t) away, a⟩
      exact Palette.has_iff (Palette.left own) (Palette.right (Palette.right opposite))

end Vz.Board
end

section
-- VzPartition
/-!
Boundary version of Seager's partition bound. The input is the minimum
degree two statement of S. M. Seager, Partition dominations of graphs of
minimum degree 2, Congressus Numerantium 132 (1998), 85–91.
The reduction uses the five-cycle construction of the project collaboration
(BlockLedger, Section 1). We add two cycles even at a vertex of degree one.
-/

open Finset
open scoped Classical

namespace Vz

namespace Boundary

variable {W : Type}

def Two (H : SimpleGraph W) (J : Finset W) (v : W) : Prop :=
  ∃ x ∈ J, ∃ y ∈ J, x ≠ y ∧ H.Adj v x ∧ H.Adj v y

def Budget (H : SimpleGraph W) (J T R B : Finset W) : Prop :=
  ∃ D X Y : Finset W, Cov H D T ∧ Cov H X R ∧ Cov H Y B ∧
    D.card + X.card + Y.card ≤ J.card

private def cyc (i j : Fin 5) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
  (i.val = 0 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 0)

private def attach (H : SimpleGraph W) (u : W) : SimpleGraph (W ⊕ Fin 5) where
  Adj
    | .inl a, .inl b => H.Adj a b
    | .inl a, .inr i => a = u ∧ i = 0
    | .inr i, .inl a => a = u ∧ i = 0
    | .inr i, .inr j => cyc i j
  symm := by
    constructor
    rintro (a | i) (b | j) h
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · change cyc i j at h
      change cyc j i
      unfold cyc at *
      omega
  loopless := by
    constructor
    rintro (a | i)
    · exact H.loopless.irrefl a
    · change ¬ cyc i i
      unfold cyc
      omega

private def red : Finset (Fin 5) := {0, 2}
private def blue : Finset (Fin 5) := {1, 3, 4}

variable {H : SimpleGraph W} {u : W} {J T R B : Finset W}

private theorem right_seen {S : Finset (W ⊕ Fin 5)} {i : Fin 5} (hi : i ≠ 0)
    (h : Sees (attach H u) S (.inr i)) :
    ∃ j ∈ S.toRight, j = i ∨ cyc j i := by
  obtain ⟨x, hx, hxi⟩ := h
  cases x with
  | inl a =>
    rcases hxi with he | he
    · cases he
    · exact (hi he.2).elim
  | inr j =>
    exact ⟨j, mem_toRight.mpr hx, hxi.imp Sum.inr.inj id⟩

private theorem two_cost {S : Finset (W ⊕ Fin 5)} {C : Finset (Fin 5)}
    (hc : blue ⊆ C) (h : Cov (attach H u) S (T.disjSum C)) :
    S.toLeft.card + 2 ≤ S.card := by
  obtain ⟨i, hi, ai⟩ := right_seen (i := 1) (by decide)
    (h _ (inr_mem_disjSum.mpr (hc (by decide))))
  obtain ⟨j, hj, aj⟩ := right_seen (i := 3) (by decide)
    (h _ (inr_mem_disjSum.mpr (hc (by decide))))
  obtain ⟨k, hk, ak⟩ := right_seen (i := 4) (by decide)
    (h _ (inr_mem_disjSum.mpr (hc (by decide))))
  have hcard : 1 < S.toRight.card := by
    by_cases h1 : i = j
    · by_cases h2 : i = k
      · subst j k
        unfold cyc at ai aj ak
        omega
      · exact one_lt_card.mpr ⟨_, hi, _, hk, h2⟩
    · exact one_lt_card.mpr ⟨_, hi, _, hj, h1⟩
  exact (Nat.add_le_add_left hcard _).trans_eq card_toLeft_add_card_toRight

private theorem restrict_left {S : Finset (W ⊕ Fin 5)} {C : Finset (Fin 5)}
    (hu : u ∉ T) (h : Cov (attach H u) S (T.disjSum C)) : Cov H S.toLeft T := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := h _ (inl_mem_disjSum.mpr hx)
  cases a with
  | inl b => exact ⟨b, mem_toLeft.mpr ha, hax.imp Sum.inl.inj id⟩
  | inr i =>
    rcases hax with he | he
    · cases he
    · exact (hu (he.1 ▸ hx)).elim

private theorem restrict_red {S : Finset (W ⊕ Fin 5)}
    (h : Cov (attach H u) S (R.disjSum red)) :
    ∃ X, Cov H X R ∧ X.card + 1 ≤ S.card := by
  obtain ⟨i, hi, ai⟩ := right_seen (i := 2) (by decide)
    (h _ (inr_mem_disjSum.mpr (by decide)))
  have hn : i ≠ 0 := by
    rintro rfl
    unfold cyc at ai
    omega
  have hsum := card_toLeft_add_card_toRight (u := S)
  by_cases hz : 0 ∈ S.toRight
  · have hcard : 1 < S.toRight.card := one_lt_card.mpr ⟨_, hi, _, hz, hn⟩
    refine ⟨insert u S.toLeft, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, hax⟩ := h _ (inl_mem_disjSum.mpr hx)
      cases a with
      | inl b =>
        exact ⟨b, mem_insert_of_mem (mem_toLeft.mpr ha), hax.imp Sum.inl.inj id⟩
      | inr j =>
        rcases hax with he | he
        · cases he
        · exact ⟨u, mem_insert_self .., Or.inl he.1.symm⟩
    · have := card_insert_le u S.toLeft
      omega
  · have hcard : 0 < S.toRight.card := card_pos.mpr ⟨_, hi⟩
    refine ⟨S.toLeft, ?_, by omega⟩
    intro x hx
    obtain ⟨a, ha, hax⟩ := h _ (inl_mem_disjSum.mpr hx)
    cases a with
    | inl b => exact ⟨b, mem_toLeft.mpr ha, hax.imp Sum.inl.inj id⟩
    | inr j =>
      rcases hax with he | he
      · cases he
      · exact (hz (he.2 ▸ mem_toRight.mpr ha)).elim

private theorem remove_cycle (hu : u ∉ T) (hb : u ∉ B)
    (h : Budget (attach H u) (J.disjSum univ) (T.disjSum univ)
      (R.disjSum red) (B.disjSum blue)) : Budget H J T R B := by
  obtain ⟨D, X, Y, hd, hx, hy, hcount⟩ := h
  have d := two_cost (subset_univ blue) hd
  have y := two_cost (Subset.refl blue) hy
  obtain ⟨X', hX, x⟩ := restrict_red hx
  refine ⟨D.toLeft, X', Y.toLeft, restrict_left hu hd, hX, restrict_left hb hy, ?_⟩
  simp only [card_disjSum, card_univ, Fintype.card_fin] at hcount
  omega

private theorem incl {S U : Finset W} (h : S ⊆ U) (C : Finset (Fin 5)) :
    S.disjSum C ⊆ U.disjSum (univ : Finset (Fin 5)) := by
  rintro (w | i) hw
  · exact inl_mem_disjSum.mpr (h (inl_mem_disjSum.mp hw))
  · exact inr_mem_disjSum.mpr (mem_univ i)

private theorem apart (h : Disjoint R B) : Disjoint (R.disjSum red) (B.disjSum blue) := by
  refine disjoint_left.mpr ?_
  rintro (w | i) hw hv
  · exact disjoint_left.mp h (inl_mem_disjSum.mp hw) (inl_mem_disjSum.mp hv)
  · exact disjoint_left.mp (show Disjoint red blue by unfold red blue; decide)
      (inr_mem_disjSum.mp hw) (inr_mem_disjSum.mp hv)

private theorem raise_two (u : W) (h : ∀ w ∈ T, Two H J w) :
    ∀ w ∈ T.disjSum (univ : Finset (Fin 5)), Two (attach H u) (J.disjSum univ) w := by
  rintro (w | i) hw
  · obtain ⟨x, hx, y, hy, hne, ex, ey⟩ := h w (inl_mem_disjSum.mp hw)
    exact ⟨.inl x, inl_mem_disjSum.mpr hx, .inl y, inl_mem_disjSum.mpr hy,
      fun he => hne (Sum.inl.inj he), ex, ey⟩
  · have hcyc : ∀ i : Fin 5, ∃ j k : Fin 5, j ≠ k ∧ cyc i j ∧ cyc i k := by
      unfold cyc
      decide
    obtain ⟨j, k, hne, ej, ek⟩ := hcyc i
    exact ⟨.inr j, inr_mem_disjSum.mpr (mem_univ _), .inr k, inr_mem_disjSum.mpr (mem_univ _),
      fun he => hne (Sum.inr.inj he), ej, ek⟩

private theorem swap_budget (h : Budget H J T R B) : Budget H J T B R := by
  obtain ⟨D, X, Y, d, x, y, b⟩ := h
  exact ⟨D, Y, X, d, y, x, by omega⟩

private def ValidAt (n : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W) (J T R B : Finset W),
    T ⊆ J → R ⊆ J → B ⊆ J → Disjoint R B → (∀ v ∈ T, Two H J v) →
    J.card ≤ T.card + n → Budget H J T R B

private theorem reduce [Fintype W] {n : ℕ} (ih : ValidAt n)
    (ht : T ⊆ J) (hr : R ⊆ J) (hb : B ⊆ J) (dis : Disjoint R B)
    (deg : ∀ v ∈ T, Two H J v) (count : J.card ≤ T.card + (n+1))
    (hj : u ∈ J) (hu : u ∉ T) (hub : u ∉ B) : Budget H J T R B := by
  let w : W ⊕ Fin 5 := .inl u
  let z : (W ⊕ Fin 5) ⊕ Fin 5 := .inl w
  let J₂ := (J.disjSum (univ : Finset (Fin 5))).disjSum (univ : Finset (Fin 5))
  let T₂ := (T.disjSum (univ : Finset (Fin 5))).disjSum (univ : Finset (Fin 5))
  let H₂ := attach (attach H u) w
  have hz : z ∈ J₂ := inl_mem_disjSum.mpr (inl_mem_disjSum.mpr hj)
  have nz : z ∉ T₂ := fun h => hu (inl_mem_disjSum.mp (inl_mem_disjSum.mp h))
  have st : insert z T₂ ⊆ J₂ := insert_subset hz (incl (incl ht _) _)
  have hd : ∀ v ∈ insert z T₂, Two H₂ J₂ v := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨.inl (.inr 0), inl_mem_disjSum.mpr (inr_mem_disjSum.mpr (mem_univ _)),
        .inr 0, inr_mem_disjSum.mpr (mem_univ _), by simp, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · exact raise_two w (raise_two u deg) v hv
  have hc : J₂.card ≤ (insert z T₂).card + n := by
    rw [card_insert_of_notMem nz]
    simp only [J₂, T₂, card_disjSum, card_univ, Fintype.card_fin]
    omega
  apply remove_cycle hu hub
  apply remove_cycle (u := w) (fun h => hu (inl_mem_disjSum.mp h))
    (fun h => hub (inl_mem_disjSum.mp h))
  obtain ⟨D, X, Y, d, x, y, b⟩ := ih H₂ J₂ (insert z T₂)
    ((R.disjSum red).disjSum red) ((B.disjSum blue).disjSum blue)
    st (incl (incl hr _) _) (incl (incl hb _) _) (apart (apart dis)) hd hc
  exact ⟨D, X, Y, fun v hv => d v (mem_insert_of_mem hv), x, y, b⟩

end Boundary

open Boundary

abbrev Full : Prop :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W) (J R B : Finset W)
    (_hr : R ⊆ J) (_hb : B ⊆ J) (_dis : Disjoint R B)
    (_deg : ∀ v ∈ J, ∃ x ∈ J, ∃ y ∈ J, x ≠ y ∧ H.Adj v x ∧ H.Adj v y),
    ∃ D X Y : Finset W, Cov H D J ∧ Cov H X R ∧ Cov H Y B ∧
      D.card + X.card + Y.card ≤ J.card

private theorem valid_all (full : Full) (n : ℕ) : ValidAt n := by
  induction n with
  | zero =>
    intro W _ H J T R B ht hr hb dis deg count
    have htj : T = J := eq_of_subset_of_card_le ht (by omega)
    subst T
    exact full H J R B hr hb dis deg
  | succ n ih =>
    intro W _ H J T R B ht hr hb dis deg count
    by_cases e : J ⊆ T
    · have htj := Subset.antisymm ht e
      subst T
      exact full H J R B hr hb dis deg
    obtain ⟨u, hj, hu⟩ := not_subset.mp e
    by_cases hub : u ∈ B
    · exact swap_budget (reduce ih ht hb hr dis.symm deg count hj hu
        (fun h => disjoint_left.mp dis h hub))
    exact reduce ih ht hr hb dis deg count hj hu hub

theorem partition_bound (full : Full) {W : Type} [Fintype W] (H : SimpleGraph W)
    (J T R B : Finset W) (ht : T ⊆ J) (hr : R ⊆ J) (hb : B ⊆ J)
    (dis : Disjoint R B)
    (deg : ∀ v ∈ T, ∃ x ∈ J, ∃ y ∈ J, x ≠ y ∧ H.Adj v x ∧ H.Adj v y) :
    ∃ D X Y : Finset W, Cov H D T ∧ Cov H X R ∧ Cov H Y B ∧
      D.card + X.card + Y.card ≤ J.card :=
  valid_all full J.card H J T R B ht hr hb dis deg (by omega)

end Vz
end

section
-- VzStars
/-!
Star reduction from the project collaboration, BlockLedger §4.
After a support is selected, its entire closed neighborhood has its total
demand met. Every remaining total demand keeps all its original neighbors.
-/

open Finset
open scoped Classical

namespace Vz

structure StarCover {W : Type} (H : SimpleGraph W) (J T : Finset W) where
  P : Finset W
  S : Finset W
  E : Finset (W × W)
  hit : ∀ w ∈ J, w ∈ P ∨ w ∈ S ∨ ∃ e ∈ E, w = e.1 ∨ w = e.2
  edge : ∀ e ∈ E, e.1 ∈ T ∧ e.2 ∈ J ∧ H.Adj e.1 e.2 ∧
    ∀ x ∈ J, H.Adj e.1 x → x = e.2
  apart : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ w, (w = e.1 ∨ w = e.2) → ¬ (w = f.1 ∨ w = f.2)
  pay : ∀ (R B : Finset W), R ⊆ S → B ⊆ S → Disjoint R B →
    ∃ L X Y : Finset W, Cov H L T ∧ Cov H X (P ∪ R) ∧ Cov H Y (P ∪ B) ∧
      L.card + X.card + Y.card + E.card ≤ J.card

private theorem star_insert {W : Type} {H : SimpleGraph W} {P R X G : Finset W} {u : W}
    (h : Cov H X (P ∪ R)) (seen : ∀ w ∈ G, Near H u w) :
    Cov H (insert u X) (G ∪ P ∪ R) := by
  intro w hw
  rw [union_assoc] at hw
  rcases mem_union.mp hw with hg | hp
  · exact ⟨u, mem_insert_self .., seen w hg⟩
  · exact (h w hp).mono (subset_insert ..)

theorem stars {W : Type} [Fintype W] (full : Full) (H : SimpleGraph W)
    (J T : Finset W) (ht : T ⊆ J) (good : ∀ w ∈ T, ∃ u ∈ J, H.Adj w u) :
    Nonempty (StarCover H J T) := by
  induction J using Finset.strongInductionOn generalizing T with
  | _ J ih =>
    by_cases deg : ∀ v ∈ T, ∃ x ∈ J, ∃ y ∈ J, x ≠ y ∧ H.Adj v x ∧ H.Adj v y
    · refine ⟨⟨∅, J, ∅, fun _ hw => Or.inr (Or.inl hw), ?_, ?_, ?_⟩⟩
      · simp
      · simp
      · intro R B hr hb dis
        simpa only [empty_union, card_empty, Nat.add_zero] using
          partition_bound full H J T R B ht hr hb dis deg
    obtain ⟨v, hv⟩ := not_forall.mp deg
    obtain ⟨hvt, hv⟩ := not_forall.mp hv
    obtain ⟨u, hu, hne⟩ := good v hvt
    have unique : ∀ x ∈ J, H.Adj v x → x = u := by
      intro x hx h
      by_contra ne
      exact hv ⟨x, hx, u, hu, ne, h, hne⟩
    let A := T.filter (fun w => H.Adj w u ∧ ∀ x ∈ J, H.Adj w x → x = u)
    let G := insert u A
    let J' := J \ G
    let T' := T.filter (fun w => ¬ Near H u w)
    have va : v ∈ A := mem_filter.mpr ⟨hvt, hne, unique⟩
    have ua : u ∉ A := fun h => H.loopless.irrefl u (mem_filter.mp h).2.1
    have sub : G ⊆ J := insert_subset hu ((filter_subset _ T).trans ht)
    have seen : ∀ w ∈ G, Near H u w := by
      intro w hw
      rcases mem_insert.mp hw with rfl | h
      · exact near_self
      · exact Or.inr (mem_filter.mp h).2.1.symm
    have tsub : T' ⊆ J' := by
      intro w hw
      obtain ⟨hwt, hwv⟩ := mem_filter.mp hw
      exact mem_sdiff.mpr ⟨ht hwt, fun h => hwv (seen w h)⟩
    have keep : ∀ w ∈ T', ∀ x ∈ J, H.Adj w x → x ∈ J' := by
      intro w hw x hx h
      have hn := (mem_filter.mp hw).2
      refine mem_sdiff.mpr ⟨hx, ?_⟩
      intro hxg
      rcases mem_insert.mp hxg with rfl | hxa
      · exact hn (Or.inr h.symm)
      · exact hn (Or.inl ((mem_filter.mp hxa).2.2 w (ht (mem_filter.mp hw).1) h.symm).symm)
    have gd : ∀ w ∈ T', ∃ x ∈ J', H.Adj w x := by
      intro w hw
      obtain ⟨x, hx, h⟩ := good w (mem_filter.mp hw).1
      exact ⟨x, keep w hw x hx h, h⟩
    have lt : J' ⊂ J := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h hu)).2 (mem_insert_self ..)
    obtain ⟨c⟩ := ih J' lt T' tsub gd
    have edges : ∀ e ∈ c.E, e.1 ∈ T ∧ e.2 ∈ J ∧ H.Adj e.1 e.2 ∧
        ∀ x ∈ J, H.Adj e.1 x → x = e.2 := by
      intro e he
      obtain ⟨h1, h2, ha, hq⟩ := c.edge e he
      exact ⟨(mem_filter.mp h1).1, (mem_sdiff.mp h2).1, ha,
        fun x hx h => hq x (keep _ h1 x hx h) h⟩
    have total : ∀ L, Cov H L T' → Cov H (insert u L) T := by
      intro L hl w hw
      by_cases h : Near H u w
      · exact ⟨u, mem_insert_self .., h⟩
      · exact (hl w (mem_filter.mpr ⟨hw, h⟩)).mono (subset_insert ..)
    have eqn : J'.card + A.card + 1 = J.card := by
      have hg : G.card = A.card + 1 := card_insert_of_notMem ua
      have hdiff : J'.card = J.card - G.card := card_sdiff_of_subset sub
      have hle := card_le_card sub
      omega
    by_cases many : 1 < A.card
    · refine ⟨⟨G ∪ c.P, c.S, c.E, ?_, edges, c.apart, ?_⟩⟩
      · intro w hw
        by_cases wg : w ∈ G
        · exact Or.inl (mem_union_left _ wg)
        exact (c.hit w (mem_sdiff.mpr ⟨hw, wg⟩)).imp (mem_union_right _) id
      · intro R B hr hb dis
        obtain ⟨L, X, Y, hl, hx, hy, budget⟩ := c.pay R B hr hb dis
        refine ⟨insert u L, insert u X, insert u Y, total L hl, star_insert hx seen,
          star_insert hy seen, ?_⟩
        have l := card_insert_le u L
        have x := card_insert_le u X
        have y := card_insert_le u Y
        omega
    have same : ∀ w ∈ G, w = v ∨ w = u := by
      intro w hw
      rcases mem_insert.mp hw with he | h
      · exact Or.inr he
      · exact Or.inl (by
          by_contra ne
          exact many (one_lt_card.mpr ⟨w, h, v, va, ne⟩))
    have avoid : ∀ e ∈ c.E, ∀ w, (w = e.1 ∨ w = e.2) → ¬ (w = v ∨ w = u) := by
      intro e he w hw hwu
      have wj : w ∈ J' := by
        rcases hw with rfl | rfl
        · exact tsub (c.edge e he).1
        · exact (c.edge e he).2.1
      apply (mem_sdiff.mp wj).2
      rcases hwu with rfl | rfl
      · exact mem_insert_of_mem va
      · exact mem_insert_self ..
    refine ⟨⟨c.P, c.S, insert (v, u) c.E, ?_, ?_, ?_, ?_⟩⟩
    · intro w hw
      by_cases wg : w ∈ G
      · exact Or.inr (Or.inr ⟨(v, u), mem_insert_self .., same w wg⟩)
      rcases c.hit w (mem_sdiff.mpr ⟨hw, wg⟩) with wp | ws | ⟨e, he, hwe⟩
      · exact Or.inl wp
      · exact Or.inr (Or.inl ws)
      · exact Or.inr (Or.inr ⟨e, mem_insert_of_mem he, hwe⟩)
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨hvt, hu, hne, unique⟩
      · exact edges e he
    · intro e he f hf ne w we wf
      rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
      · exact ne rfl
      · exact avoid f hf w wf we
      · exact avoid e he w we wf
      · exact c.apart e he f hf ne w we wf
    · intro R B hr hb dis
      obtain ⟨L, X, Y, hl, hx, hy, budget⟩ := c.pay R B hr hb dis
      refine ⟨insert u L, X, Y, total L hl, hx, hy, ?_⟩
      have l := card_insert_le u L
      have e := card_insert_le (v, u) c.E
      have a : 0 < A.card := card_pos.mpr ⟨v, va⟩
      omega

end Vz
end

section
-- VzSettle
/-!
Apply the star budget to the two disjoint sets of residual requests.
Only a colour still missing from a live position needs payment.
-/
open Finset
open scoped Classical

namespace Vz

theorem StarCover.settle {W : Type} {H : SimpleGraph W} {J T : Finset W}
    (s : StarCover H J T) (X : Palette W) (L : Finset W)
    (alive : ∀ w ∈ L, Palette.Any H X w) :
    ∃ (D : Finset W) (Y : Palette W), D.card + Palette.price Y + s.E.card ≤ J.card ∧
      Cov H D T ∧ (∀ w ∈ s.P, Palette.Has H Y w) ∧
      (∀ w ∈ L, w ∈ s.S → Palette.Has H (Palette.union X Y) w) := by
  let missing := fun c => s.S.filter fun w => w ∈ L ∧ ¬ Sees H (X c) w
  have sub (c) : missing c ⊆ s.S := filter_subset _ _
  have dis : Disjoint (missing false) (missing true) := by
    refine disjoint_left.mpr ?_
    intro w f t
    obtain ⟨_, u, no⟩ := mem_filter.mp f
    obtain ⟨c, hc⟩ := alive w u
    cases c
    · exact no hc
    · exact (mem_filter.mp t).2.2 hc
  obtain ⟨D, R, B, d, r, b, cost⟩ := s.pay _ _ (sub false) (sub true) dis
  let Y : Palette W := fun c => if c then B else R
  have paid (c) : Cov H (Y c) (s.P ∪ missing c) := by
    cases c
    · exact r
    · exact b
  refine ⟨D, Y, ?_, d, fun w h c => paid c w (mem_union_left _ h), ?_⟩
  · change D.card + (R.card + B.card) + s.E.card ≤ J.card
    rwa [← Nat.add_assoc]
  · intro w hw hs c
    by_cases h : Sees H (X c) w
    · exact Palette.left h
    · exact Palette.right (paid c w (mem_union_right _ (mem_filter.mpr ⟨hs,hw,h⟩)))

end Vz
end

section
-- VzCross
/-!
Two incident edges from different blocks can pay both colours at a
shared endpoint. On a remaining edge with at most one active endpoint
we can defer the choice of colour until the initial tickets are known.
-/
open Finset
open scoped Classical
namespace Vz

theorem uncross {W : Type} (H : SimpleGraph W) (E : Bool → Finset (W × W))
    (edges : ∀ i, ∀ e ∈ E i, H.Adj e.1 e.2) :
    ∃ (F : Bool → Finset (W × W)) (Z : Palette W), (∀ i, F i ⊆ E i) ∧
      (∀ i, ∀ e ∈ F i, ∀ f ∈ F (!i), ∀ w, (w=e.1 ∨ w=e.2) → ¬ (w=f.1 ∨ w=f.2)) ∧
      (∀ i, ∀ e ∈ E i, e ∉ F i → Palette.Has H Z e.1 ∧ Palette.Has H Z e.2) ∧
      Palette.price Z + (F false).card + (F true).card ≤ (E false).card + (E true).card := by
  induction hn : (E false).card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases cross : ∃ w : W, ∀ i, ∃ e ∈ E i, w = e.1 ∨ w = e.2
    · obtain ⟨w, hw⟩ := cross
      choose g hg shared using hw
      let D := fun i => (E i).erase (g i)
      have sub (i) : D i ⊆ E i := erase_subset _ _
      have de : ∀ i, ∀ e ∈ D i, H.Adj e.1 e.2 := fun i e h => edges i e (sub i h)
      have sz (i) : (D i).card + 1 = (E i).card := card_erase_add_one (hg i)
      obtain ⟨F, Z, fs, apart, paid, cost⟩ :=
        ih (D false).card (by have := sz false; omega) D de rfl
      let Y : Palette W := Palette.double {w}
      have gets {x : W} (a : Near H w x) : Palette.Has H Y x :=
        fun _ => ⟨w, mem_singleton_self _, a⟩
      refine ⟨F, Palette.union Z Y, fun i => (fs i).trans (sub i), apart, ?_, ?_⟩
      · intro i e he live
        by_cases eq : e = g i
        · have adj := edges i e he
          have inE : w = e.1 ∨ w = e.2 := eq.symm ▸ shared i
          rcases inE with rfl | rfl
          · exact ⟨(gets near_self).right, (gets (.inr adj)).right⟩
          · exact ⟨(gets (.inr adj.symm)).right, (gets near_self).right⟩
        obtain ⟨a, b⟩ := paid i e (mem_erase.mpr ⟨eq,he⟩) live
        exact ⟨a.left, b.left⟩
      · have h := Palette.price_union Z Y
        have small : Palette.price Y = 2 := by simp [Y]
        have := sz true
        have := sz false
        omega
    · refine ⟨E, Palette.double ∅, fun _ => Subset.rfl, ?_, ?_, by simp [hn]⟩
      · intro i e he f hf w hw hw'
        apply cross
        refine ⟨w, fun j => ?_⟩
        by_cases ji : j = i
        · subst j
          exact ⟨_, he, hw⟩
        have ne : j = (!i) := by cases i <;> cases j <;> first | rfl | exact (ji rfl).elim
        subst j
        exact ⟨_, hf, hw'⟩
      · exact fun _ _ he notin => (notin he).elim

theorem settle_edges {W : Type} (H : SimpleGraph W) (X : Palette W)
    (E : Finset (W × W)) (L : Finset W)
    (one : ∀ e ∈ E, e.1 ∉ L ∨ e.2 ∉ L)
    (live : ∀ w ∈ L, Palette.Any H X w) :
    ∃ Z : Palette W, Palette.price Z ≤ E.card ∧
      ∀ e ∈ E, ∀ w ∈ L, w=e.1 ∨ w=e.2 → Palette.Has H (Palette.union X Z) w := by
  let f := fun e : W × W => if e.1 ∈ L then e.1 else e.2
  let S := E.image f ∩ L
  have sub : S ⊆ L := inter_subset_right
  obtain ⟨Z, price, good⟩ := Palette.fulfill H X S (fun w hw => live w (sub hw))
  refine ⟨Z, price.trans ((card_le_card inter_subset_left).trans card_image_le), ?_⟩
  intro e he w hw eq
  refine good _ (mem_inter.mpr ⟨mem_image.mpr ⟨e, he, ?_⟩, hw⟩)
  rcases eq with rfl | rfl
  · exact ite_eq_left hw
  · exact ite_eq_right ((one e he).resolve_right (not_not.mpr hw))

end Vz
end

section
-- VzPairStars
/-!
Join the two star covers. Removed edges get both colours at once.
Every surviving edge is disjoint from the surviving edges of the other
block, so its endpoints in that block are already paid or deferred.
-/
open Finset
open scoped Classical

namespace Vz

theorem two_stars {W : Type} (H : SimpleGraph W) (J T : Palette W)
    (s : ∀ i, StarCover H (J i) (T i)) :
    ∃ (P S : Finset W) (E : Finset (W × W)),
      (∀ i, ∀ w ∈ J i, w ∈ P ∨ w ∈ S ∨ ∃ e ∈ E, w=e.1 ∨ w=e.2) ∧
      (∀ e ∈ E, ∃ i, e ∈ (s i).E ∧
        (e.1 ∈ J (!i) → e.1 ∈ P ∨ e.1 ∈ S) ∧ (e.2 ∈ J (!i) → e.2 ∈ P ∨ e.2 ∈ S)) ∧
      ∀ (X : Palette W) (L : Finset W), (∀ w ∈ L, Palette.Any H X w) →
        ∃ D Y : Palette W, Palette.price D + Palette.price Y + E.card ≤ Palette.price J ∧
          (∀ i, Cov H (D i) (T i)) ∧
          (∀ w ∈ P, Palette.Has H Y w) ∧
          (∀ w ∈ L, w ∈ S → Palette.Has H (Palette.union X Y) w) := by
  obtain ⟨F, Z, sub, apart, paid, budget⟩ := uncross H (fun i => (s i).E)
    (fun i e he => ((s i).edge e he).2.2.1)
  let gone := fun i => (s i).E \ F i
  let U := gone false ∪ gone true
  let P := ((s false).P ∪ (s true).P) ∪ (U.image Prod.fst ∪ U.image Prod.snd)
  let S := (s false).S ∪ (s true).S
  let E := F false ∪ F true
  have hit (i) (w) (hw : w ∈ J i) : w ∈ P ∨ w ∈ S ∨ ∃ e ∈ F i, w=e.1 ∨ w=e.2 := by
    rcases (s i).hit _ hw with p | d | ⟨e,he,a⟩
    · left
      apply mem_union_left
      cases i
      · exact mem_union_left _ p
      · exact mem_union_right _ p
    · right
      left
      cases i
      · exact mem_union_left _ d
      · exact mem_union_right _ d
    by_cases keep : e ∈ F i
    · exact .inr (.inr ⟨e,keep,a⟩)
    have cut : e ∈ gone i := mem_sdiff.mpr ⟨he,keep⟩
    have eu : e ∈ U := by
      cases i
      · exact mem_union_left _ cut
      · exact mem_union_right _ cut
    left
    apply mem_union_right
    rcases a with rfl | rfl
    · exact mem_union_left _ (mem_image_of_mem Prod.fst eu)
    · exact mem_union_right _ (mem_image_of_mem Prod.snd eu)
  refine ⟨P, S, E, ?_, ?_, ?_⟩
  · intro i w hw
    rcases hit i w hw with p | d | ⟨e,he,a⟩
    · exact .inl p
    · exact .inr (.inl d)
    refine .inr (.inr ⟨e, ?_, a⟩)
    cases i
    · exact mem_union_left _ he
    · exact mem_union_right _ he
  · intro e he
    obtain ⟨i,hi⟩ : ∃ i, e ∈ F i :=
      (mem_union.mp he).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    have both (w : W) (a : w=e.1 ∨ w=e.2) (hw : w ∈ J (!i)) : w ∈ P ∨ w ∈ S := by
      rcases hit _ w hw with p | d | ⟨f,hf,b⟩
      · exact .inl p
      · exact .inr d
      · exact (apart i e hi f hf w a b).elim
    exact ⟨i, sub _ hi, both _ (.inl rfl), both _ (.inr rfl)⟩
  · intro X L live
    choose D Y cost block early late using fun i => (s i).settle X L live
    let A := Palette.union (Y false) (Y true)
    let B := Palette.union Z A
    have ins (i c) : Y i c ⊆ B c := by
      apply Subset.trans _ (show A c ⊆ B c from subset_union_right)
      cases i
      · exact subset_union_left
      · exact subset_union_right
    have ready (e) (he : e ∈ U) : Palette.Has H B e.1 ∧ Palette.Has H B e.2 := by
      obtain ⟨i,hi⟩ : ∃ i, e ∈ gone i :=
        (mem_union.mp he).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      obtain ⟨m, n⟩ := mem_sdiff.mp hi
      obtain ⟨a,b⟩ := paid i e m n
      exact ⟨a.left, b.left⟩
    refine ⟨D,B,?_,block,?_,?_⟩
    · have cf := cost false
      have ct := cost true
      have ca : Palette.price A ≤ Palette.price (Y false) + Palette.price (Y true) :=
        Palette.price_union _ _
      have cb : Palette.price B ≤ Palette.price Z + Palette.price A := Palette.price_union _ _
      have ce : E.card ≤ (F false).card + (F true).card := card_union_le _ _
      change (D false).card + (D true).card + Palette.price B + E.card ≤
        (J false).card + (J true).card
      omega
    · intro w hw
      rcases mem_union.mp hw with h | h
      · rcases mem_union.mp h with f | t
        · exact fun c => (early false w f c).mono (ins false c)
        · exact fun c => (early true w t c).mono (ins true c)
      · rcases mem_union.mp h with f | t
        · obtain ⟨e,he,rfl⟩ := mem_image.mp f
          exact (ready e he).1
        · obtain ⟨e,he,rfl⟩ := mem_image.mp t
          exact (ready e he).2
    · intro w hw hs c
      obtain ⟨i,hi⟩ : ∃ i, w ∈ (s i).S :=
        (mem_union.mp hs).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      exact (late i w hw hi c).mono (union_subset_union Subset.rfl (ins i c))

end Vz
end

section
-- VzLeaf
/-!
The one-leaf argument of the project notes BlockLedger, §4.
If the two endpoints read disjoint sets of colors, merging them covers
the remnant. The leaf block then costs at most one excess position and
the other block costs none, contradicting the board's lower bound.
-/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Board

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  (F : Board G H)

private theorem outside_cover {I : Finset W} {u : W} {j : Bool}
    (o : u ∈ O H I) (off : u ∉ F.book I j) (p : 0 < F.m j u) :
    Cov G (F.X u) (F.A j) := by
  by_contra no
  obtain ⟨w,a,h⟩ := F.gap no
  exact off (F.in_book o p (fun e => no (F.center_covers e)) a (F.block_pos.mpr h))

private theorem outside_charge {I : Finset W} {u v : W} {j : Bool}
    (U : u ∈ O H I) (V' : v ∈ O H I) (a : H.Adj u v)
    (su : u ∉ F.spare I) (sv : v ∉ F.spare I)
    (ou : u ∉ F.book I j) (ov : v ∉ F.book I j) :
    (F.mix v).charge j u = 0 := by
  have bound : (F.mix v).m j u ≤ 1 := by
    rw [m,F.mix_block]
    have same (x) (hx : x ∈ F.block j u) (y) (hy : y ∈ F.block j v) : x = y := by
      have pu := F.block_pos.mpr ⟨x,hx⟩
      have pv := F.block_pos.mpr ⟨y,hy⟩
      have bu : F.b j ∈ F.X u := by_contra fun e => ou (F.in_book U pu e a.symm pv)
      have bv : F.b j ∈ F.X v := by_contra fun e => ov (F.in_book V' pv e a pu)
      exact (card_le_one.mp (F.small U su j) x hx _ (mem_inter.mpr ⟨bu,F.center_mem j⟩)).trans
        (card_le_one.mp (F.small V' sv j) _ (mem_inter.mpr ⟨bv,F.center_mem j⟩) y hy)
    apply card_le_one.mpr
    intro x hx y hy
    rcases mem_union.mp hx with xu|xv <;> rcases mem_union.mp hy with yu|yv
    · exact card_le_one.mp (F.small U su j) _ xu _ yu
    · exact same _ xu _ yv
    · exact (same _ yu _ xv).symm
    · exact card_le_one.mp (F.small V' sv j) _ xv _ yv
  unfold charge
  rcases Nat.eq_zero_or_pos ((F.mix v).m j u) with z|p
  · rw [z,Nat.zero_sub]
  have cover : Cov G ((F.mix v).X u) ((F.mix v).A j) := by
    obtain ⟨x,hx⟩ := (F.mix v).block_pos.mp p
    rw [F.mix_block] at hx
    intro y hy
    rcases mem_union.mp hx with f|t
    · exact (F.outside_cover U ou (F.block_pos.mpr ⟨x,f⟩) _ hy).mono subset_union_left
    · exact (F.outside_cover V' ov (F.block_pos.mpr ⟨x,t⟩) _ hy).mono subset_union_right
  rw [ite_eq_left cover]
  exact Nat.sub_eq_zero_of_le bound

theorem leaf_common {I : Finset W} (is : F.Island I) {u v : W} {i : Bool}
    (hu : u ∈ F.need I i) (hv : v ∈ F.book I i) (a : H.Adj u v)
    (only : ∀ w ∈ F.book I i, H.Adj u w → w=v)
    (su : u ∉ F.spare I) (sv : v ∉ F.spare I)
    (ou : u ∉ F.book I (!i)) (ov : v ∉ F.book I (!i)) :
    ∃ c, F.reads c u ∧ F.reads c v := by
  by_cases pu : 0 < F.r u
  · obtain ⟨c,t⟩ := F.has_token pu
    exact ⟨c,F.reads_self t,u,.inr a,t⟩
  by_cases pv : 0 < F.r v
  · obtain ⟨c,t⟩ := F.has_token pv
    exact ⟨c,⟨v,.inr a.symm,t⟩,F.reads_self t⟩
  have zu := Nat.eq_zero_of_not_pos pu
  have zv := Nat.eq_zero_of_not_pos pv
  have U := (mem_filter.mp (F.need_sub _ _ hu)).1
  have V' := (mem_filter.mp hv).1
  have witness (w : W) (hw : w ∈ O H I) : ∃ c, F.reads c w := by
    obtain ⟨z,near,pos⟩ := is.reach w (mem_O.mp hw)
    obtain ⟨c,t⟩ := F.has_token pos
    exact ⟨c,z,near,t⟩
  obtain ⟨cu,ru⟩ := witness u U
  obtain ⟨cv,rv⟩ := witness v V'
  by_contra no
  have ne : cu ≠ cv := fun e => no ⟨cv,e ▸ ru,rv⟩
  have rem : Cov G ((F.mix v).X u) (F.mix v).R := by
    intro x hx
    obtain ⟨c,hc⟩ := F.stable.all x hx
    have one : c = cu ∨ c = cv := by
      revert ne
      cases c <;> cases cu <;> cases cv <;> decide
    rcases one with rfl|rfl
    · have miss : ¬ F.reads c v := fun r => no ⟨c,ru,r⟩
      exact (F.needs miss x hc).mono subset_union_right
    · have miss : ¬ F.reads c u := fun r => no ⟨c,r,rv⟩
      exact (F.needs miss x hc).mono subset_union_left
  have cover : Cov G ((F.mix v).X u) ((F.mix v).A i) := by
    intro x hx
    rcases F.grid x u with hit|⟨w,ad,xw⟩
    · exact hit.mono subset_union_left
    have wb := F.need_neighbor hu ad.symm (F.block_pos.mpr ⟨x,mem_inter.mpr ⟨xw,hx⟩⟩)
    exact sees_self (mem_union_right _ (only w wb ad.symm ▸ xw))
  have low : (F.mix v).charge i u ≤ 1 := by
    rw [charge,ite_eq_left cover]
    have bound : (F.mix v).m i u ≤ 1 + 1 := by
      rw [m,F.mix_block]
      exact (card_union_le _ _).trans (Nat.add_le_add (F.small U su i) (F.small V' sv i))
    omega
  have zero := F.outside_charge U V' a su sv ou ov
  have pay := (F.mix v).pay_full rem
  rw [F.mix_rest v u zu,zv,excess] at pay
  cases i <;> simp only [Bool.not_true,Bool.not_false] at zero <;> omega

end Vz.Board
end
end

section
-- VzMove
/-!
Transport along a common closed neighbour. Pay the prescribed edges
first. Kőnig's theorem then gives distinct movable tickets for the
remaining vertices kept in their original colour.
-/
open Finset
open scoped Classical

namespace Vz

private theorem pin_move_edges {W : Type} (H : SimpleGraph W) (P T : Finset W)
    (E : Finset (W × W)) (side : W → Bool) (r : Route H P T E side)
    (pinned : ∀ e ∈ E, ∃ u ∈ P, ∃ v ∈ P, Near H u e.1 ∧ Near H v e.2 ∧ (u ∉ T ∨ v ∉ T)) :
    ∃ D : Finset W, D.card ≤ E.card ∧
      ∀ e ∈ E, ∀ w, w = e.1 ∨ w = e.2 →
        Sees H D w ∧ ∃ u ∈ P, Near H u w ∧ (u ∈ T → Sees H D u) := by
  have pick (e : ↥E) : ∃ z : W, ∀ w, w = e.val.1 ∨ w = e.val.2 →
      Near H z w ∧ ∃ u ∈ P, Near H u w ∧ (u ∈ T → Near H z u) := by
    obtain ⟨u, up, v, vp, a, b, h⟩ := pinned e e.property
    have edge := r.edge e e.property
    rcases h with h | h
    · refine ⟨e.val.2, ?_⟩
      rintro w (rfl | rfl)
      · exact ⟨.inr edge.symm, u, up, a, fun k => (h k).elim⟩
      · exact ⟨near_self, v, vp, b, fun _ => b.symm⟩
    · refine ⟨e.val.1, ?_⟩
      rintro w (rfl | rfl)
      · exact ⟨near_self, u, up, a, fun _ => a.symm⟩
      · exact ⟨.inr edge, v, vp, b, fun k => (h k).elim⟩
  choose f hf using pick
  refine ⟨E.attach.image f, card_image_le.trans card_attach.le, ?_⟩
  intro e he w hw
  have mem := mem_image_of_mem f (mem_attach E (⟨e, he⟩ : ↥E))
  obtain ⟨a, u, up, b, c⟩ := hf ⟨e, he⟩ w hw
  exact ⟨⟨_, mem, a⟩, u, up, b, fun t => ⟨_, mem, c t⟩⟩

theorem move_route {W : Type} [Fintype W] (H : SimpleGraph W)
    (P T : Finset W) (E : Finset (W × W)) (side : W → Bool) (r : Route H P T E side)
    (pack : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∀ z, Near H u z → Near H v z → side u ≠ side v)
    (pinned : ∀ e ∈ E, ∃ u ∈ P, ∃ v ∈ P, Near H u e.1 ∧ Near H v e.2 ∧ (u ∉ T ∨ v ∉ T)) :
    ∃ A B : Finset W, Routed H P T E A B ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ z, Near H u z → Near H v z → u ∈ A ∨ v ∈ A := by
  obtain ⟨D, nd, pay⟩ := pin_move_edges H P T E side r pinned
  let L := T.filter fun u => ¬ Sees H D u
  let R := fun u v => u ≠ v ∧ ∃ z, Near H u z ∧ Near H v z
  have lt : L ⊆ T := filter_subset _ _
  have sym : ∀ u ∈ L, ∀ v ∈ L, R u v → R v u := by
    rintro u _ v _ ⟨ne, z, hu, hv⟩
    exact ⟨ne.symm, z, hv, hu⟩
  have bi : ∀ u ∈ L, ∀ v ∈ L, R u v → side u ≠ side v := by
    rintro u hu v hv ⟨ne, z, a, b⟩
    exact pack u (lt hu) v (lt hv) ne z a b
  obtain ⟨C, m, _, cov, matched, inj⟩ := konig L R side sym bi
  let U := L \ C
  have ut : U ⊆ T := fun _ h => lt (mem_sdiff.mp h).1
  have up : U ⊆ P := fun _ h => r.sub (ut h)
  have mu : C.image m ⊆ U := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    exact mem_sdiff.mpr ⟨(matched u hu).1, (matched u hu).2.1⟩
  have choice (u : ↥C) : ∃ z, Near H u.val z ∧ Near H (m u.val) z :=
    (matched u u.property).2.2.2
  choose f hf using choice
  let A := P \ U
  let B := D ∪ (C.attach.image f ∪ (U \ C.image m))
  have dsub : D ⊆ B := subset_union_left
  have bmem (u : ↥C) : f u ∈ B :=
    mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_attach C u)))
  have retain (u : W) (hu : u ∈ P) (h : u ∈ T → Sees H D u) : u ∈ A := by
    refine mem_sdiff.mpr ⟨hu, ?_⟩
    intro bad
    exact (mem_filter.mp (mem_sdiff.mp bad).1).2 (h (ut bad))
  have keep (u : W) (hu : u ∈ P) (v : W) (hv : v ∈ P)
      (ne : u ≠ v) (z : W) (a : Near H u z) (b : Near H v z) : u ∈ A ∨ v ∈ A := by
    by_cases x : u ∈ U
    · obtain ⟨hl, nc⟩ := mem_sdiff.mp x
      right
      refine mem_sdiff.mpr ⟨hv, ?_⟩
      intro y
      obtain ⟨hl', nc'⟩ := mem_sdiff.mp y
      exact nc' ((cov _ hl _ hl' ⟨ne, z, a, b⟩).resolve_left nc)
    · exact Or.inl (mem_sdiff.mpr ⟨hu, x⟩)
  refine ⟨A, B, ⟨?_, ?_, ?_, ?_⟩, keep⟩
  · have h1 : A.card = P.card - U.card := card_sdiff_of_subset up
    have h2 := card_le_card up
    have h3 : (C.attach.image f).card ≤ C.card := card_image_le.trans card_attach.le
    have h4 := card_sdiff_of_subset mu
    have h5 := card_le_card mu
    rw [card_image_of_injOn inj] at h4 h5
    have h6 := card_union_le (C.attach.image f) (U \ C.image m)
    have h7 : B.card ≤ D.card + (C.attach.image f ∪ (U \ C.image m)).card :=
      card_union_le _ _
    omega
  · exact fun _ hp nt => retain _ hp (fun h => (nt h).elim)
  · intro u hu
    constructor
    · by_cases a : u ∈ A
      · exact sees_self a
      obtain ⟨v, hv, e⟩ := r.live _ hu
      exact ⟨v, (keep u (r.sub hu) v hv e.ne v (.inr e) near_self).resolve_left a, .inr e.symm⟩
    · by_cases d : Sees H D u
      · exact d.mono dsub
      have hl : u ∈ L := mem_filter.mpr ⟨hu, d⟩
      by_cases hc : u ∈ C
      · exact ⟨_, bmem ⟨u,hc⟩, (hf ⟨u,hc⟩).1.symm⟩
      by_cases hm : u ∈ C.image m
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
        exact ⟨_, bmem ⟨v,hv⟩, (hf ⟨v,hv⟩).2.symm⟩
      · exact sees_self (mem_union_right _ (mem_union_right _
          (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hl,hc⟩, hm⟩)))
  · intro e he
    have ends (w : W) (hw : w = e.1 ∨ w = e.2) : Sees H A w ∧ Sees H B w := by
      obtain ⟨b, u, hp, a, h⟩ := pay e he _ hw
      exact ⟨⟨u, retain u hp h, a⟩, b.mono dsub⟩
    exact ⟨(ends _ (.inl rfl)).1, (ends _ (.inl rfl)).2, ends _ (.inr rfl)⟩

end Vz
end

section
-- VzForest
/-!
An equality forest for the two-centre argument. A largest independent set
closed under the witness pairs replaces contraction of their components.
A cut argument directs one payment at a time to the unserved witnesses.
-/

open Finset
open scoped Classical
noncomputable section

namespace Vz

variable {W : Type}

namespace Forest

private def due (H : SimpleGraph W) (T B : Finset W) : Finset W :=
  T.filter fun u => ¬Sees H B u

private theorem due_mono {H : SimpleGraph W} {T B D : Finset W} (le : B ⊆ D) :
    due H T D ⊆ due H T B := by
  intro u hu
  obtain ⟨ht, no⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨ht, fun h => no (h.mono le)⟩

private def cuts (H : SimpleGraph W) (T B : Finset W)
    (E : Finset (W × W)) (l r : W × W → W) : Prop :=
  ∀ K ⊆ due H T B, K.Nonempty → ∃ e ∈ E, ¬ (l e ∈ K ↔ r e ∈ K)

private theorem select_flips {H : SimpleGraph W} {P T : Finset W}
    {E : Finset (W × W)} {side : W → Bool} (a : Route H P T E side)
    (l r : W × W → W)
    (eq : ∀ e ∈ E, l e ∈ T → r e ∈ T → side (l e) = side (r e)) :
    ∃ B ⊆ T, Indep H B ∧ (∀ e ∈ E, l e ∈ B ↔ r e ∈ B) ∧ cuts H T B E l r := by
  let allowed := T.powerset.filter fun F => Indep H F ∧ ∀ e ∈ E, l e ∈ F ↔ r e ∈ F
  have emp : ∅ ∈ allowed := by simp [allowed, Indep]
  obtain ⟨B, hB, biggest⟩ := exists_max_image allowed card ⟨_, emp⟩
  obtain ⟨sub, ind, closed⟩ := mem_filter.mp hB
  refine ⟨B, mem_powerset.mp sub, ind, closed, ?_⟩
  intro K ks kn
  by_contra! no
  obtain ⟨v, hv⟩ := kn
  let C := K.filter fun u => side u = side v
  have info : ∀ u ∈ C, (u ∈ T ∧ ¬Sees H B u) ∧ side u = side v := by
    intro u hu
    obtain ⟨hk, hs⟩ := mem_filter.mp hu
    exact ⟨mem_filter.mp (ks hk), hs⟩
  have bigger : B ∪ C ∈ allowed := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp sub)
      (fun u hu => (info u hu).1.1)), ?_, ?_⟩
    · intro u hu w hw adj
      rcases mem_union.mp hu with h|h <;> rcases mem_union.mp hw with g|g
      · exact ind u h w g adj
      · exact (info w g).1.2 ⟨_, h, Or.inr adj⟩
      · exact (info u h).1.2 ⟨_, g, Or.inr adj.symm⟩
      · exact a.cross u (info u h).1.1 w (info w g).1.1 adj
          ((info u h).2.trans (info w g).2.symm)
    · intro e he
      rw [mem_union, mem_union, closed e he]
      refine or_congr Iff.rfl ?_
      have h := no e he
      by_cases hl : l e ∈ K
      · have hr := h.mp hl
        have same := eq e he (mem_filter.mp (ks hl)).1 (mem_filter.mp (ks hr)).1
        simp only [C, mem_filter, h, same]
      · have hr := mt h.mpr hl
        simp [C, hl, hr]
  have hvC : v ∈ C := mem_filter.mpr ⟨hv, rfl⟩
  have strict : B ⊂ B ∪ C := by
    refine ⟨subset_union_left, fun back => (info v hvC).1.2 ?_⟩
    exact sees_self (back (mem_union_right B hvC))
  exact (not_lt_of_ge (biggest _ bigger)) (card_lt_card strict)

private def served (H : SimpleGraph W) (A B : Finset W) (e : W × W) : Prop :=
  Sees H A e.1 ∧ Sees H B e.1 ∧ Sees H A e.2 ∧ Sees H B e.2

private theorem extend {H : SimpleGraph W} {A B C D : Finset W} {e : W × W}
    (s : served H A B e) (ac : A ⊆ C) (bd : B ⊆ D) : served H C D e :=
  ⟨s.1.mono ac, s.2.1.mono bd, s.2.2.1.mono ac, s.2.2.2.mono bd⟩

private theorem pay {H : SimpleGraph W} {A B T : Finset W} {e : W × W}
    {u v : W} (adj : H.Adj e.1 e.2) (ul : Near H u e.1) (vr : Near H v e.2)
    (color : (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (one : u ∉ due H T B ∨ v ∉ due H T B) :
    ∃ C D : Finset W, A ⊆ C ∧ B ⊆ D ∧ C.card + D.card ≤ A.card + B.card + 1 ∧
      served H C D e ∧ u ∉ due H T D ∧ v ∉ due H T D := by
  rcases color with ⟨hu,hv⟩|⟨hu,hv⟩
  · rcases one with hn|hn
    · have h := card_insert_le e.2 B
      refine ⟨A, insert e.2 B, Subset.rfl, subset_insert _ _, by omega,
        ⟨⟨_,hu,ul⟩, ⟨_,mem_insert_self _ _,Or.inr adj.symm⟩,
         ⟨_,hv,vr⟩, sees_self (mem_insert_self _ _)⟩, ?_, ?_⟩
      · exact fun h' => hn (due_mono (subset_insert _ _) h')
      · exact fun h' => (mem_filter.mp h').2 ⟨_,mem_insert_self _ _,vr.symm⟩
    · have h := card_insert_le e.1 B
      refine ⟨A, insert e.1 B, Subset.rfl, subset_insert _ _, by omega,
        ⟨⟨_,hu,ul⟩, sees_self (mem_insert_self _ _),
         ⟨_,hv,vr⟩, ⟨_,mem_insert_self _ _,Or.inr adj⟩⟩, ?_, ?_⟩
      · exact fun h' => (mem_filter.mp h').2 ⟨_,mem_insert_self _ _,ul.symm⟩
      · exact fun h' => hn (due_mono (subset_insert _ _) h')
  · have h := card_insert_le e.1 A
    refine ⟨insert e.1 A, B, subset_insert _ _, Subset.rfl, by omega,
      ⟨sees_self (mem_insert_self _ _), ⟨_,hu,ul⟩,
       ⟨_,mem_insert_self _ _,Or.inr adj⟩, ⟨_,hv,vr⟩⟩, ?_, ?_⟩
    · exact fun h' => (mem_filter.mp h').2 (sees_self hu)
    · exact fun h' => (mem_filter.mp h').2 (sees_self hv)

private theorem settle (H : SimpleGraph W) (T : Finset W) (l r : W × W → W)
    (E : Finset (W × W)) (A B : Finset W)
    (place : ∀ e ∈ E, H.Adj e.1 e.2 ∧ Near H (l e) e.1 ∧ Near H (r e) e.2)
    (color : ∀ e ∈ E, (l e ∈ A ∧ r e ∈ A) ∨ (l e ∈ B ∧ r e ∈ B))
    (cut : cuts H T B E l r) :
    ∃ C D : Finset W, A ⊆ C ∧ B ⊆ D ∧ C.card + D.card ≤ A.card + B.card + E.card ∧
      (∀ u ∈ T, Sees H D u) ∧ ∀ e ∈ E, served H C D e := by
  induction E using Finset.strongInductionOn generalizing A B with
  | _ E ih =>
    by_cases has : E.Nonempty
    · have pick : ∃ e ∈ E, l e ∉ due H T B ∨ r e ∉ due H T B := by
        by_cases nd : (due H T B).Nonempty
        · obtain ⟨e,he,hc⟩ := cut _ Subset.rfl nd
          exact ⟨_, he, or_iff_not_imp_left.mpr fun hn hr =>
            hc ⟨fun _ => hr, fun _ => not_not.mp hn⟩⟩
        · obtain ⟨e, he⟩ := has
          exact ⟨e, he, Or.inl fun h => nd ⟨_,h⟩⟩
      obtain ⟨e, he, one⟩ := pick
      obtain ⟨ad, ul, vr⟩ := place e he
      obtain ⟨C, D, ac, bd, cost, ok, hn, hn'⟩ :=
        pay ad ul vr (color e he) one
      have cut' : cuts H T D (E.erase e) l r := by
        intro K ks kn
        obtain ⟨f, hf, apart⟩ := cut K (ks.trans (due_mono bd)) kn
        have ne : f ≠ e := by
          rintro rfl
          exact apart ⟨fun h => (hn (ks h)).elim, fun h => (hn' (ks h)).elim⟩
        exact ⟨_, mem_erase.mpr ⟨ne,hf⟩, apart⟩
      have color' : ∀ f ∈ E.erase e, (l f ∈ C ∧ r f ∈ C) ∨ (l f ∈ D ∧ r f ∈ D) := by
        intro f hf
        exact (color f (mem_of_mem_erase hf)).imp
          (fun h => ⟨ac h.1, ac h.2⟩) (fun h => ⟨bd h.1, bd h.2⟩)
      obtain ⟨C', D', cc, dd, bound, done, paid⟩ := ih _ (erase_ssubset he) C D
        (fun f hf => place _ (mem_of_mem_erase hf)) color' cut'
      refine ⟨_, _, ac.trans cc, bd.trans dd, ?_, done, ?_⟩
      · have := card_erase_add_one he
        omega
      · intro f hf
        by_cases h : f = e
        · exact h.symm ▸ extend ok cc dd
        · exact paid f (mem_erase.mpr ⟨h,hf⟩)
    · refine ⟨A,B,Subset.rfl,Subset.rfl,Nat.le_add_right _ _,?_,
        fun f hf => (has ⟨_,hf⟩).elim⟩
      intro u hu
      by_contra no
      obtain ⟨e, he, _⟩ := cut _ Subset.rfl ⟨u,mem_filter.mpr ⟨hu,no⟩⟩
      exact has ⟨e,he⟩

end Forest

open Forest in
theorem forest {W : Type} [Fintype W] (H : SimpleGraph W) (P T : Finset W)
    (E : Finset (W × W)) (side : W → Bool) (r : Route H P T E side) :
    ∃ A B : Finset W, Routed H P T E A B ∧ ∀ u ∈ P, u ∈ A ∨ u ∈ B := by
  have hx : ∀ e : W × W, ∃ u v : W, e ∈ E →
      u ∈ P ∧ v ∈ P ∧ Near H u e.1 ∧ Near H v e.2 ∧
      (u ∈ T → v ∈ T → side u = side v) := by
    intro e
    by_cases he : e ∈ E
    · obtain ⟨u,hu,v,hv,hs⟩ := r.common e he
      exact ⟨u,v,fun _ => ⟨hu,hv,hs⟩⟩
    · exact ⟨e.1,e.2,fun h => (he h).elim⟩
  choose l q h using hx
  obtain ⟨B,bt,ind,cl,cut⟩ := select_flips r l q (fun e he => (h e he).2.2.2.2)
  have col : ∀ e ∈ E, (l e ∈ P \ B ∧ q e ∈ P \ B) ∨ (l e ∈ B ∧ q e ∈ B) := by
    intro e he
    by_cases hb : l e ∈ B
    · exact Or.inr ⟨hb,(cl e he).mp hb⟩
    · exact Or.inl ⟨mem_sdiff.mpr ⟨(h e he).1,hb⟩,
        mem_sdiff.mpr ⟨(h e he).2.1, mt (cl e he).mpr hb⟩⟩
  obtain ⟨C,D,ac,bd,cost,done,paid⟩ := settle H T l q E (P \ B) B
    (fun e he => ⟨r.edge e he, (h e he).2.2.1, (h e he).2.2.2.1⟩) col cut
  have stay : ∀ u ∈ P, u ∉ B → u ∈ C :=
    fun _ hu no => ac (mem_sdiff.mpr ⟨hu,no⟩)
  rw [card_sdiff_add_card_eq_card (bt.trans r.sub)] at cost
  refine ⟨C,D,⟨cost, fun u hu hn => stay u hu (mt (@bt u) hn), ?_, paid⟩, ?_⟩
  · intro u hu
    refine ⟨?_, done u hu⟩
    by_cases hb : u ∈ B
    · obtain ⟨v,hv,ad⟩ := r.live u hu
      exact ⟨_, stay v hv (fun g => ind u hb v g ad), Or.inr ad.symm⟩
    · exact sees_self (stay u (r.sub hu) hb)
  · intro u hu
    by_cases hb : u ∈ B
    · exact Or.inr (bd hb)
    · exact Or.inl (stay u hu hb)

end Vz

end
end

section
-- VzShip
/-!
Combine the independent one-colour constructions. Active colours use
the matching to preserve a witness in every pair, while the forest
preserves a ticket of some colour at each inactive original position.
-/
open Finset
open scoped Classical

namespace Vz

theorem ship {W : Type} [Fintype W] (H : SimpleGraph W) (P : Palette W) (T : Finset W)
    (E : Bool → Finset (W × W)) (side : W → Bool) (active : Bool → Prop)
    (live : ∀ u ∈ T, ∃ c, u ∈ P c)
    (rt : ∀ c, Route H (P c) (T ∩ P c) (E c) side)
    (pack : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∀ z, Near H u z → Near H v z → side u ≠ side v)
    (pin : ∀ c, active c → ∀ e ∈ E c, ∃ u ∈ P c, ∃ v ∈ P c,
         Near H u e.1 ∧ Near H v e.2 ∧ (u ∉ T ∨ v ∉ T)) :
    ∃ X : Palette W, Palette.price X ≤ Palette.price P + (E false).card + (E true).card ∧
      Delivery H P T active X ∧
      ∀ c, ∀ e ∈ E c, Palette.Has H X e.1 ∧ Palette.Has H X e.2 := by
  have routes (c : Bool) : ∃ A B : Finset W, Routed H (P c) (T ∩ P c) (E c) A B ∧
      (¬ active c → ∀ u ∈ P c, u ∈ A ∨ u ∈ B) ∧
      (active c → ∀ u ∈ P c, ∀ v ∈ P c, u ≠ v → ∀ z,
        Near H u z → Near H v z → u ∈ A ∨ v ∈ A) := by
    by_cases act : active c
    · have pins : ∀ e ∈ E c, ∃ u ∈ P c, ∃ v ∈ P c,
          Near H u e.1 ∧ Near H v e.2 ∧ (u ∉ T ∩ P c ∨ v ∉ T ∩ P c) := by
        intro e he
        obtain ⟨u,hu,v,hv,a,b,either⟩ := pin c act e he
        exact ⟨u,hu,v,hv,a,b,either.imp
          (fun n h => n (mem_inter.mp h).1) (fun n h => n (mem_inter.mp h).1)⟩
      obtain ⟨A,B,paid,pair⟩ := move_route H _ _ _ _ (rt c)
        (fun u hu v hv => pack u (mem_inter.mp hu).1 v (mem_inter.mp hv).1) pins
      exact ⟨A,B,paid,fun no => (no act).elim,fun _ => pair⟩
    · obtain ⟨A,B,paid,keep⟩ := forest H _ _ _ _ (rt c)
      exact ⟨A,B,paid,fun _ => keep,fun h => (act h).elim⟩
  choose A B paid keep pair using routes
  let X : Palette W := fun c => A c ∪ B (!c)
  have left (c) : A c ⊆ X c := subset_union_left
  have right (c) : B c ⊆ X (!c) := by
    simp only [X, Bool.not_not]
    exact subset_union_right
  have both (c : Bool) (w : W) (a : Sees H (A c) w) (b : Sees H (B c) w) :
      Palette.Has H X w := Palette.has_iff (a.mono (left c)) (b.mono (right c))
  refine ⟨X, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have f := (paid false).1
    have t := (paid true).1
    have l : (X false).card ≤ (A false).card + (B true).card := card_union_le _ _
    have r : (X true).card ≤ (A true).card + (B false).card := card_union_le _ _
    unfold Palette.price
    omega
  · intro c u hu no
    exact left c ((paid c).2.1 u hu (fun h => no (mem_inter.mp h).1))
  · intro u hu
    obtain ⟨c,hc⟩ := live u hu
    obtain ⟨a,b⟩ := (paid c).2.2.1 u (mem_inter.mpr ⟨hu,hc⟩)
    exact both c _ a b
  · intro c no u hu
    exact (keep c no u hu).imp (fun h => left c h) (fun h => right c h)
  · intro c act u hu v hv ne z a b
    exact (pair c act u hu v hv ne z a b).imp (fun h => left c h) (fun h => left c h)
  · intro c e he
    obtain ⟨a,b,d,f⟩ := (paid c).2.2.2 e he
    exact ⟨both c _ a b, both c _ d f⟩

end Vz
end

section
-- VzJoin
/-!
Choose a common colour and a pair of witnesses for each edge before routing.
For an active colour, at least one witness must stay fixed. If neither
original witness can serve that purpose, the two substitute tickets either
supply the original colour at one end or agree in the opposite colour.
-/

open Finset
open scoped Classical
noncomputable section

namespace Vz.Board

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {F : Board G H} {I T : Finset W}

private theorem Pool.join_live (h : F.Pool I T) {u : W} {c : Bool} (hu : u ∈ T)
    (tu : F.token c u) : ∃ v ∈ F.P c, H.Adj u v := by
  obtain ⟨bad,db⟩ := (mem_filter.mp (h.sub hu)).2
  by_contra! no
  have all : Cov G (F.X u) F.R := by
    intro x hx
    rcases F.grid x u with hit|⟨v,ad,hv⟩
    · exact hit
    obtain ⟨d,hd⟩ := F.stable.all _ hx
    have tok : F.token d v := .inl ⟨_,hv,hd⟩
    by_cases eq : d = c
    · subst d
      exact (no v (F.mem_P.mpr tok) ad.symm).elim
    have opp : d = (!c) := by revert eq; cases d <;> cases c <;> decide
    exact (F.bad_missing bad tu ⟨v,.inr ad,opp ▸ tok⟩).elim
  have pay := F.pay_full all
  rw [(F.debt_quiet db).1,F.bad_r bad] at pay
  omega

private def joinChoice (F : Board G H) (T : Finset W) (z w : W) (c : Bool) : Prop :=
  ∃ u ∈ F.P c, ∃ v ∈ F.P c, Near H u z ∧ Near H v w ∧
    (u ∈ T → v ∈ T → F.role u = F.role v) ∧ (F.active c → u ∉ T ∨ v ∉ T)

private theorem Pool.join_edge (h : F.Pool I T) {z w : W} (a : H.Adj z w)
    (oz : z ∈ O H I) (ow : w ∈ O H I) (sz : z ∉ F.spare I) (sw : w ∉ F.spare I)
    {i : Bool} (bz : z ∈ F.book I i) (bw : w ∈ F.book I i)
    (common : ∃ c, F.reads c z ∧ F.reads c w) : ∃ c, joinChoice F T z w c := by
  have out : ∀ x ∈ F.book I i, x ∉ T :=
    fun x hx tx => (mem_filter.mp (h.sub tx)).2.2.2.2 i hx
  rcases Nat.eq_zero_or_pos (F.r z) with rz|pz
  case inr =>
    obtain ⟨c,hc⟩ := F.has_token pz
    have m := F.mem_P.mpr hc
    exact ⟨c,z,m,z,m,near_self,.inr a,fun _ _ => rfl,fun _ => .inl (out z bz)⟩
  rcases Nat.eq_zero_or_pos (F.r w) with rw|pw
  case inr =>
    obtain ⟨c,hc⟩ := F.has_token pw
    have m := F.mem_P.mpr hc
    exact ⟨c,w,m,w,m,.inr a.symm,near_self,fun _ _ => rfl,fun _ => .inr (out w bw)⟩
  have pz := (mem_filter.mp bz).2.1
  have pw := (mem_filter.mp bw).2.1
  obtain ⟨c,⟨u,nu,tu⟩,v,nv,tv⟩ := common
  by_cases ok : F.active c → u ∉ T ∨ v ∉ T
  · exact ⟨c,u,F.mem_P.mpr tu,v,F.mem_P.mpr tv,nu,nv,
      fun hu hv => h.same_role pz pw rz rw hu hv nu nv,ok⟩
  push Not at ok
  obtain ⟨act,hu,hv⟩ := ok
  have nz : (F.X z).Nonempty := (F.block_pos.mp pz).mono inter_subset_left
  have nw : (F.X w).Nonempty := (F.block_pos.mp pw).mono inter_subset_left
  obtain ⟨x,nx,fx,px⟩ := h.fixed_ticket rz sz oz nz hu nu tu act
  obtain ⟨y,ny,fy,py⟩ := h.fixed_ticket rw sw ow nw hv nv tv act
  obtain ⟨d,dx⟩ := F.has_token px
  obtain ⟨b,by'⟩ := F.has_token py
  by_cases dc : d = c
  · subst d
    exact ⟨c,x,F.mem_P.mpr dx,v,F.mem_P.mpr tv,nx,nv,
      fun tx => (fx tx).elim,fun _ => .inl fx⟩
  by_cases bc : b = c
  · subst b
    exact ⟨c,u,F.mem_P.mpr tu,y,F.mem_P.mpr by',nu,ny,
      fun _ ty => (fy ty).elim,fun _ => .inr fy⟩
  have bd : b = d := by revert dc bc; cases d <;> cases b <;> cases c <;> decide
  subst b
  exact ⟨d,x,F.mem_P.mpr dx,y,F.mem_P.mpr by',nx,ny,
    fun tx => (fx tx).elim,fun _ => .inl fx⟩

theorem Pool.join (h : F.Pool I T) (E : Finset (W × W))
    (ok : ∀ e ∈ E, H.Adj e.1 e.2 ∧ e.1 ∈ O H I ∧ e.2 ∈ O H I ∧
      e.1 ∉ F.spare I ∧ e.2 ∉ F.spare I ∧
      (∃ i, e.1 ∈ F.book I i ∧ e.2 ∈ F.book I i) ∧
      ∃ c, F.reads c e.1 ∧ F.reads c e.2) :
    ∃ X : Palette W, Palette.price X ≤ Palette.price F.P + E.card ∧
      Delivery H F.P T F.active X ∧
      ∀ e ∈ E, Palette.Has H X e.1 ∧ Palette.Has H X e.2 := by
  have pick : ∀ e : W × W, ∃ c, e ∈ E → joinChoice F T e.1 e.2 c := by
    intro e
    by_cases he : e ∈ E
    · obtain ⟨a,oz,ow,sz,sw,⟨i,bz,bw⟩,common⟩ := ok e he
      obtain ⟨c,hc⟩ := h.join_edge a oz ow sz sw bz bw common
      exact ⟨c,fun _ => hc⟩
    · exact ⟨false,fun g => (he g).elim⟩
  choose color witness using pick
  let Y := fun c => E.filter fun e => color e = c
  have sel : ∀ c, ∀ e ∈ Y c, joinChoice F T e.1 e.2 c := by
    intro c e he
    obtain ⟨mem,eq⟩ := mem_filter.mp he
    exact eq ▸ witness e mem
  have live : ∀ u ∈ T, ∃ c, u ∈ F.P c := by
    intro u hu
    obtain ⟨c,hc,_⟩ := (mem_filter.mp (h.sub hu)).2.1
    exact ⟨c,F.mem_P.mpr hc⟩
  have rt : ∀ c, Route H (F.P c) (T ∩ F.P c) (Y c) F.role := by
    intro c
    refine ⟨inter_subset_right, ?_, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨ut,up⟩ := mem_inter.mp hu
      exact h.join_live ut (F.mem_P.mp up)
    · intro u hu v hv a
      exact h.pack u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 a.ne v (.inr a) near_self
    · exact fun e he => (ok e (mem_filter.mp he).1).1
    · intro e he
      obtain ⟨u,hu,v,hv,nu,nv,same,_⟩ := sel c e he
      exact ⟨u,hu,v,hv,nu,nv,fun tu tv => same (mem_inter.mp tu).1 (mem_inter.mp tv).1⟩
  have pin : ∀ c, F.active c → ∀ e ∈ Y c, ∃ u ∈ F.P c, ∃ v ∈ F.P c,
      Near H u e.1 ∧ Near H v e.2 ∧ (u ∉ T ∨ v ∉ T) := by
    intro c act e he
    obtain ⟨u,hu,v,hv,nu,nv,_,fixed⟩ := sel c e he
    exact ⟨u,hu,v,hv,nu,nv,fixed act⟩
  obtain ⟨X,price,del,served⟩ := ship H F.P T Y F.role F.active live rt h.pack pin
  have count : (Y false).card + (Y true).card = E.card := by
    simpa [Y,Fintype.sum_bool,add_comm] using
      sum_card_fiberwise_eq_card_filter E (univ : Finset Bool) color
  rw [add_assoc,count] at price
  exact ⟨X,price,del,fun e he => served (color e) e (mem_filter.mpr ⟨he,rfl⟩)⟩

end Vz.Board

end
end
