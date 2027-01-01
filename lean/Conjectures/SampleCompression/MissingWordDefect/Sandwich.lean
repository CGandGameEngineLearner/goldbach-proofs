import Mathlib
import Conjectures.SampleCompression.MissingWordDefect.Faces

namespace GapFaces

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {i : X} {k d : ℕ}
  {H A B : Finset (Finset X)} {U T I a w : Finset X}

/-- Strong shattering fixes the outside positives b simultaneously. -/
def Box (H : Finset (Finset X)) (I b : Finset X) : Prop :=
  Disjoint I b ∧ ∀ v ⊆ I, v ∪ b ∈ H

def Rich (U : Finset X) (d : ℕ) (H : Finset (Finset X)) : Prop :=
  ∀ I ⊆ U, I.card = d → ∃ b, Box H I b

variable {b : Finset X}

theorem Box.center (c : Box H I b) : b ∈ H := by
  simpa using c.2 ∅ (empty_subset _)

theorem Box.project (c : Box H I b) (s : I ⊆ U) :
    Box (GapFaces.project U H) I (U ∩ b) := by
  refine ⟨c.1.mono_right inter_subset_right, ?_⟩
  intro v t
  refine mem_image.mpr ⟨_,c.2 v t,?_⟩
  rw [inter_union_distrib_left,inter_eq_right.mpr (t.trans s)]

theorem Box.twin (hi : i ∉ U) (sI : I ⊆ U) (s : H ⊆ (insert i U).powerset) (c : Box H (insert i I) b) :
    Box (GapFaces.twin i U H) I b := by
  refine ⟨c.1.mono_left (subset_insert ..), ?_⟩
  intro v t
  have f := c.2 v (t.trans (subset_insert i I))
  have g := c.2 (insert i v) (insert_subset_insert i t)
  rw [insert_union] at g
  have h : i ∉ b := fun q => disjoint_left.mp c.1 (mem_insert_self i I) q
  have nb : v ∪ b ⊆ U := by
    exact fun x hx => (mem_insert.mp (mem_powerset.mp (s f) hx)).resolve_left (by
      rintro rfl
      rcases mem_union.mp hx with r|r
      · exact hi (sI (t r))
      · exact h r)
  exact mem_twin.mpr ⟨nb,f,g⟩

theorem Box.lift (hi : i ∉ U) (c : Box (GapFaces.twin i U H) I b) :
    Box H (insert i I) b := by
  have s := (mem_twin.mp c.center).1
  refine ⟨disjoint_insert_left.mpr ⟨away hi s,c.1⟩, ?_⟩
  intro v t
  rcases split_row t with tv | ⟨a,ta,rfl⟩
  · exact (mem_twin.mp (c.2 v tv)).2.1
  · rw [insert_union]
    exact (mem_twin.mp (c.2 a ta)).2.2

theorem rich_of_twins (p : 0 < d)
    (g : ∀ i ∈ U, Rich (U.erase i) (d-1) (twin i (U.erase i) H)) :
    Rich U d H := by
  intro I s n
  obtain ⟨i,q⟩ := card_pos.mp (n.symm ▸ p)
  have t : I.erase i ⊆ U.erase i := erase_subset_erase i s
  obtain ⟨b,c⟩ := g i (s q) _ t (by rw [card_erase_of_mem q,n])
  exact ⟨b,by simpa only [insert_erase q] using c.lift (notMem_erase i U)⟩

theorem MaximalSize.rich (m : MaximalSize U (d+1) H) : Rich U d H := by
  induction d generalizing U H with
  | zero =>
    intro I _ n
    have e : I = ∅ := card_eq_zero.mp n
    have ne : H.Nonempty := by
      rw [← card_pos,m.2]
      exact card_pos.mpr ⟨∅,mem_small.mpr ⟨empty_subset _, by simp⟩⟩
    obtain ⟨b,hb⟩ := ne
    subst I
    refine ⟨b,disjoint_empty_left _, ?_⟩
    intro v t
    simpa [Finset.subset_empty.mp t] using hb
  | succ d ih =>
    apply rich_of_twins (Nat.succ_pos _)
    intro i hi
    apply ih
    apply MaximalSize.twin (notMem_erase i U)
    rwa [insert_erase hi]

end GapFaces

namespace GapFaces

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {i : X} {k d : ℕ}
  {H A B : Finset (Finset X)} {U T I a w : Finset X}

/-- The lower half of the sandwich bound for complete layers of boxes. -/
theorem Rich.count (g : Rich U d H) (sub : H ⊆ U.powerset) (room : d ≤ U.card) :
    (small U (d+1)).card ≤ H.card := by
  induction U using Finset.induction_on generalizing H d with
  | empty =>
    have q : d = 0 := Nat.eq_zero_of_le_zero (by simpa using room)
    obtain ⟨b,c⟩ := g ∅ (Subset.refl _) (by simp [q])
    rw [small_of_short (by simp),powerset_empty,card_singleton]
    exact card_pos.mpr ⟨b,c.center⟩
  | @insert i U hi ih =>
    by_cases full : (insert i U).card = d
    · obtain ⟨b,c⟩ := g (insert i U) (Subset.refl _) full
      have e : b = ∅ := by
        have t := mem_powerset.mp (sub c.center)
        exact eq_empty_of_forall_notMem (fun _ h => disjoint_left.mp c.1 (t h) h)
      apply card_le_card
      intro a ha
      simpa [e] using c.2 a (mem_small.mp ha).1
    rw [small_card hi, split_card hi sub]
    have space : d ≤ U.card := by
      rw [card_insert_of_notMem hi] at room full
      omega
    apply Nat.add_le_add
    · apply ih _ project_sub space
      intro I s n
      obtain ⟨b,c⟩ := g I (s.trans (subset_insert ..)) n
      exact ⟨_,c.project s⟩
    · cases d with
      | zero => simp [small]
      | succ d =>
        apply ih _ (filter_subset ..) (by omega)
        intro I s n
        obtain ⟨b,c⟩ := g (insert i I) (insert_subset_insert i s)
          (by rw [card_insert_of_notMem (away hi s),n])
        exact ⟨_,c.twin hi s sub⟩

/-- Every row of a maximum family lies on at least one full-dimensional box.
Otherwise deleting that row preserves every box direction. -/
theorem MaximalSize.through (m : MaximalSize U (d+1) H)
    (room : d ≤ U.card) (h : a ∈ H) :
    ∃ I ⊆ U, I.card = d ∧ ∃ b, Box H I b ∧ ∃ v ⊆ I, v ∪ b = a := by
  by_contra! none
  have still : Rich U d (H.erase a) := by
    intro I s n
    obtain ⟨b,c⟩ := m.rich I s n
    refine ⟨b,c.1,fun v t => mem_erase.mpr ⟨?_,c.2 _ t⟩⟩
    exact none I s n b c v t
  have q := still.count ((erase_subset ..).trans m.1.1) room
  rw [card_erase_of_mem h,← m.2] at q
  have p := card_pos.mpr (show H.Nonempty from ⟨_,h⟩)
  omega

/-- At deficit at most one some site has a maximum deletion. -/
theorem max_deletion (h : Low U (d+1) H) (p : 0 < d) (room : d ≤ U.card)
    (size : (small U (d+1)).card ≤ H.card + 1) :
    ∃ i ∈ U, MaximalSize (U.erase i) (d+1) (project (U.erase i) H) := by
  by_contra! fail
  have rich : Rich U d H := by
    apply rich_of_twins p
    intro i hi
    have h' : Low (insert i (U.erase i)) (d+1) H := by rwa [insert_erase hi]
    have nn := fail i hi
    have proj := h.project (erase_subset i U)
    have ne : (project (U.erase i) H).card ≠ (small (U.erase i) (d+1)).card :=
      fun eq => nn ⟨proj,eq⟩
    have up := proj.sauer
    rw [← insert_erase hi,small_card (notMem_erase i U),
      split_card (notMem_erase i U) h'.1] at size
    cases d with
    | zero => omega
    | succ d =>
      have twinlo := Low.twin (notMem_erase i U) h'
      have bound := twinlo.sauer
      exact (show MaximalSize _ (d+1) _ from ⟨twinlo,by omega⟩).rich
  have m : MaximalSize U (d+1) H :=
    ⟨h,le_antisymm h.sauer (rich.count h.1 room)⟩
  obtain ⟨i,hi⟩ := card_pos.mp (p.trans_le room)
  exact fail i hi (m.project (erase_subset ..))

end GapFaces

namespace GapFaces

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {i : X} {k d : ℕ}
  {H A B : Finset (Finset X)} {U T I a w : Finset X}

/-- A fixed choice is allowed even when a face has several gaps. -/
def Chosen (U : Finset X) (k : ℕ) (H : Finset (Finset X)) (m : Finset X → Finset X) :=
  ∀ T ⊆ U, T.card = k → m T ∈ gaps H T

def Fits (U : Finset X) (k : ℕ) (m : Finset X → Finset X) (h : Finset X) :=
  ∀ T ⊆ U, T.card = k → T ∩ h ≠ m T

def Recovers (U : Finset X) (d : ℕ) (m : Finset X → Finset X) (h : Finset X) :=
  ∃ I ⊆ U, I.card = d ∧ ∀ z ∈ U, z ∉ I → (z ∈ m (insert z I) ↔ z ∉ h)

variable {m : Finset X → Finset X} {h b v : Finset X} {z : X}

theorem Chosen.low (f : Chosen U k H m) (s : H ⊆ U.powerset) : Low U k H :=
  ⟨s, fun T a n => ⟨_,f T a n⟩⟩

theorem Chosen.fits (f : Chosen U k H m) (q : h ∈ H) : Fits U k m h :=
  fun T s n => (gap_iff.mp (f T s n)).2 _ q

theorem opposite (bad : insert z I ∩ h ≠ w) (e : I ∩ h = w.erase z) :
    z ∈ w ↔ z ∉ h := by
  by_contra b
  apply bad
  ext x
  by_cases p : x = z
  · subst x
    simp only [mem_inter,mem_insert_self,true_and]
    tauto
  · have a := Finset.ext_iff.mp e x
    simpa [p] using a

/-- Off a strong box, the complement of any missing bit is the fixed box bit. -/
theorem Box.outside (c : Box H I b) (hz : z ∉ I) (u : v ⊆ I)
    (q : w ∈ gaps H (insert z I)) : z ∈ w ↔ z ∉ v ∪ b := by
  obtain ⟨s,f⟩ := gap_iff.mp q
  have r := peel_row s
  have a := f _ (c.2 _ r)
  have e : I ∩ (w.erase z ∪ b) = w.erase z := by
    rw [inter_union_distrib_left,inter_eq_right.mpr r,disjoint_iff_inter_eq_empty.mp c.1,union_empty]
  simpa [away hz u] using opposite a e

/-- On a maximum class every outside prediction is forced by an actual box.
Every support thus fails for a full word outside that class. -/
theorem MaximalSize.bad_of_outside (g : MaximalSize U (d+1) H) (s : h ⊆ U) (q : h ∉ H) :
    Bad U (d+1) H h := by
  intro I t n
  have r := Nat.succ.inj n
  obtain ⟨b,c⟩ := g.rich I t r
  have l : I ∩ h ⊆ I := inter_subset_left
  have a := c.2 _ l
  by_contra! no
  apply q
  have e : I ∩ h ∪ b = h := by
    ext z
    by_cases u : z ∈ I
    · have nb : z ∉ b := fun v => disjoint_left.mp c.1 u v
      simp [u,nb]
    by_cases hz : z ∈ U
    · obtain ⟨w,hw⟩ := g.1.2 _ (insert_subset hz t) ((card_insert_of_notMem u).trans n)
      have neg := no z hz u w hw
      have op := c.outside u l hw
      tauto
    · exact iff_of_false (away hz (g.1.owned a)) (away hz s)
  rwa [← e]

end GapFaces
