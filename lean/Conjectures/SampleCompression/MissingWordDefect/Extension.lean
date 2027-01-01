import Mathlib
import Conjectures.SampleCompression.MissingWordDefect.Faces
import Conjectures.SampleCompression.MissingWordDefect.Sandwich
import Conjectures.SampleCompression.MissingWordDefect.Seed

namespace GapFaces

open Finset

variable {X : Type*} [DecidableEq X] {i : X} {k : ℕ}
  {A B : Finset (Finset X)} {U T : Finset X}

/-- Off the new site, the smaller upper layer adds no traces. -/
theorem gap_layers_old (hi : i ∉ U) (s : B ⊆ A) (t : T ⊆ U) :
    gaps (layers i A B) T = gaps A T := by
  refine Subset.antisymm (gap_anti (show A ⊆ layers i A B from subset_union_left)) ?_
  intro w hw
  obtain ⟨u, f⟩ := gap_iff.mp hw
  refine gap_iff.mpr ⟨u, ?_⟩
  intro a ha
  rcases mem_layers.mp ha with h | ⟨b, hb, rfl⟩
  · exact f a h
  · rw [inter_comm, insert_inter_of_notMem (away hi t), inter_comm]
    exact f b (s hb)

/-- If the lower layer realizes every trace on T, each new gap must contain i. -/
theorem gap_layers_new (hi : i ∉ U) (sub : A ⊆ U.powerset) (t : T ⊆ U)
    (g : gaps A T = ∅) :
    gaps (layers i A B) (insert i T) = (gaps B T).image (insert i) := by
  ext w
  constructor
  · intro hw
    obtain ⟨u, f⟩ := gap_iff.mp hw
    rcases split_row u with h | ⟨v, hv, rfl⟩
    · obtain ⟨a, ha, e⟩ := (no_gap (H := A) h).mp (by simp [g])
      apply False.elim
      apply f a (mem_layers.mpr (.inl ha))
      rw [insert_inter_of_notMem (away hi (mem_powerset.mp (sub ha))), e]
    · refine mem_image.mpr ⟨v, gap_iff.mpr ⟨hv, ?_⟩, rfl⟩
      intro b hb e
      apply f (insert i b) (mem_layers.mpr (.inr ⟨b, hb, rfl⟩))
      rw [inter_both, e]
  · intro hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    obtain ⟨u, f⟩ := gap_iff.mp hv
    refine gap_iff.mpr ⟨insert_subset_insert i u, ?_⟩
    intro a ha e
    rcases mem_layers.mp ha with h | ⟨b, hb, rfl⟩
    · have m : i ∈ insert i T ∩ a := e.symm ▸ mem_insert_self i v
      exact away hi (mem_powerset.mp (sub h)) (mem_inter.mp m).2
    · rw [inter_both] at e
      apply f b hb
      have h := congrArg (fun r : Finset X => r.erase i) e
      simpa [away hi t, away hi (u.trans t)] using h

/-- Stack two nested sharp families whose forbidden sizes differ by one. -/
theorem sharp_layers (hi : i ∉ U) (s : B ⊆ A) (ha : Sharp U (k+1) A)
    (hb : Sharp U k B) : Sharp (insert i U) (k+1) (layers i A B) := by
  refine ⟨layer_sub ha.1 hb.1, ?_, ?_, ?_⟩
  · intro S h n
    rcases split_row h with t | ⟨T, t, rfl⟩
    · rw [gap_layers_old hi s t, ha.2.1 S t n]
    · rw [card_insert_of_notMem (away hi t)] at n
      rw [gap_layers_new hi ha.1 t (ha.2.1 T t (by omega)),
        hb.2.1 T t (by omega), image_empty]
  · intro S h n
    rcases split_row h with t | ⟨T, t, rfl⟩
    · rw [gap_layers_old hi s t, ha.2.2.1 S t n]
    · rw [card_insert_of_notMem (away hi t)] at n
      obtain ⟨w, g⟩ := card_eq_one.mp (hb.2.2.1 T t (by omega))
      rw [gap_layers_new hi ha.1 t (ha.2.1 T t (by omega)), g, image_singleton, card_singleton]
  · intro a h out
    rcases split_row h with u | ⟨b, u, rfl⟩
    · obtain ⟨T, t, n, g⟩ := ha.2.2.2 a u (fun m => out (mem_layers.mpr (.inl m)))
      refine ⟨T, t.trans (subset_insert ..), n, ?_⟩
      rwa [gap_layers_old hi s t]
    · have hB : b ∉ B := fun m => out (mem_layers.mpr (.inr ⟨b, m, rfl⟩))
      obtain ⟨T, t, n, g⟩ := hb.2.2.2 b u hB
      refine ⟨insert i T, insert_subset_insert i t, by rw [card_insert_of_notMem (away hi t), n], ?_⟩
      rw [inter_both, gap_layers_new hi ha.1 t (ha.2.1 T t (by omega))]
      exact mem_image_of_mem _ g

end GapFaces

namespace GapFaces

open Finset

variable {X : Type*} [DecidableEq X] {i : X} {k : ℕ} {U : Finset X}
  {A B C D : Finset (Finset X)} {L : ℕ → Finset (Finset X)}

theorem layers_mono (ha : A ⊆ C) (hb : B ⊆ D) :
    layers i A B ⊆ layers i C D :=
  union_subset_union ha (image_subset_image hb)

/-- The two sharp layers retain the full Sauer count by Pascal's identity. -/
theorem maximal_layers (hi : i ∉ U) (s : B ⊆ A) (ha : MaximalSize U (k+1) A)
    (hb : MaximalSize U k B) : MaximalSize (insert i U) (k+1) (layers i A B) := by
  refine ⟨(sharp_layers hi s ha.sharp hb.sharp).low, ?_⟩
  rw [layer_card hi ha.1.1 hb.1.1, small_card hi, ha.2, hb.2]

/-- A positive label at the new site costs one level of the flag. -/
def raiseFlag (i : X) (L : ℕ → Finset (Finset X)) (k : ℕ) :=
  layers i (L k) (L (k-1))

theorem Flag.raise (f : Flag U L) (hi : i ∉ U) : Flag (insert i U) (raiseFlag i L) := by
  constructor
  · intro k
    cases k with
    | zero =>
      have zero : raiseFlag i L 0 = ∅ := by simp [raiseFlag, layers, (f.1 0).1.zero]
      rw [zero]
      refine ⟨⟨empty_subset _, fun T _ _ => ⟨∅, ?_⟩⟩, ?_⟩
      · simp [gaps]
      · simp [small]
    | succ k => exact maximal_layers hi (f.2 k) (f.1 (k+1)) (f.1 k)
  · intro k
    refine layers_mono (f.2 k) ?_
    cases k with
    | zero => exact Subset.rfl
    | succ k => exact f.2 k

end GapFaces

namespace GapFaces

open Finset

variable {X : Type*} [DecidableEq X] {i : X} {d k : ℕ}
  {A B : Finset (Finset X)} {U I h v : Finset X}

/-- When the key contains i, a wrong prediction downstairs survives at the same query. -/
private theorem bad_lift_key (hi : i ∉ U) (ha : Sharp U (k+1) A) (bad : Bad U k B h)
    (t : I ⊆ U) (n : I.card + 1 = k) (agree : ∀ z ∈ U, z ∈ h ↔ z ∈ v) :
    ∃ z ∈ insert i U, z ∉ insert i I ∧
      ∃ w ∈ gaps (layers i A B) (insert z (insert i I)), (z ∈ w ↔ z ∈ v) := by
  obtain ⟨z, hz, nz, w, g, e⟩ := bad I t n
  have ne : z ≠ i := by rintro rfl; exact hi hz
  have sub := insert_subset hz t
  have size : (insert z I).card = k := (card_insert_of_notMem nz).trans n
  refine ⟨z, mem_insert_of_mem hz, by simp [ne, nz], insert i w, ?_, ?_⟩
  · rw [Finset.insert_comm z i, gap_layers_new hi ha.1 sub (ha.2.1 _ sub (by omega))]
    exact mem_image_of_mem _ g
  · simpa [ne] using e.trans (agree z hz)

/-- Keep the dimension and the original target. The new keys test a word outside B. -/
theorem bad_horizontal (hi : i ∉ U) (s : B ⊆ A) (ha : Sharp U (d+1) A)
    (hb : MaximalSize U d B) (p : h ∈ A) (q : h ∉ B) (bad : Bad U (d+1) A h) :
    Bad (insert i U) (d+1) (layers i A B) h := by
  intro J sub n
  rcases split_row sub with t | ⟨I, t, rfl⟩
  · obtain ⟨z, hz, nz, w, g, e⟩ := bad J t n
    refine ⟨z, mem_insert_of_mem hz, nz, w, ?_, e⟩
    rwa [gap_layers_old hi s (insert_subset hz t)]
  · rw [card_insert_of_notMem (away hi t)] at n
    cases d with
    | zero => omega
    | succ d =>
      exact bad_lift_key hi ha (hb.bad_of_outside (ha.low.owned p) q) t
        (Nat.succ.inj n) (fun _ _ => Iff.rfl)

/-- Raise the dimension and add i to the target. Keys omitting i fail right at i. -/
theorem bad_vertical (hi : i ∉ U) (s : B ⊆ A) (ha : Sharp U (d+2) A)
    (hb : Sharp U (d+1) B) (bad : Bad U (d+1) B h) :
    Bad (insert i U) (d+2) (layers i A B) (insert i h) := by
  intro J sub n
  rcases split_row sub with t | ⟨I, t, rfl⟩
  · obtain ⟨w, g⟩ := (sharp_layers hi s ha hb).low.2 _ (insert_subset_insert i t)
      ((card_insert_of_notMem (away hi t)).trans n)
    refine ⟨i, mem_insert_self .., away hi t, w, g, ?_⟩
    rw [gap_layers_new hi ha.1 t (ha.2.1 J t (by omega))] at g
    obtain ⟨v, _, rfl⟩ := mem_image.mp g
    simp
  · rw [card_insert_of_notMem (away hi t)] at n
    refine bad_lift_key hi ha bad t (Nat.succ.inj n) ?_
    intro z hz
    have ne : z ≠ i := by rintro rfl; exact hi hz
    simp [ne]

end GapFaces

namespace GapFaces

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {i : X} {k d : ℕ}
  {H A B : Finset (Finset X)} {U T I a w : Finset X}

variable {h : Finset X} {L : ℕ → Finset (Finset X)}

theorem Seed.horizontal (e : Seed U d H h L) (hi : i ∉ U) :
    Seed (insert i U) d (layers i H (L d)) h (raiseFlag i L) := by
  obtain ⟨a,n,p,q,f,s,t,o⟩ := e
  have g := f.1 d
  refine ⟨sharp_layers hi s a g.sharp,?_,mem_layers.mpr (.inl p),
    bad_horizontal hi s a g p o q,f.raise hi,?_,?_,?_⟩
  · rw [layer_card hi a.1 g.1.1,small_card hi,g.2]
    omega
  · apply layers_mono s
    cases d with
    | zero => exact Subset.rfl
    | succ d => exact f.2 d
  · exact layers_mono t (f.2 d)
  · intro no
    rcases mem_layers.mp no with hL|⟨b,_,e⟩
    · exact o hL
    · exact away hi (a.low.owned p) (e ▸ mem_insert_self i b)

theorem Seed.vertical (e : Seed U d H h L) (hi : i ∉ U) :
    Seed (insert i U) (d+1) (layers i (L (d+2)) H) (insert i h) (raiseFlag i L) := by
  obtain ⟨a,n,p,q,f,s,t,o⟩ := e
  have g := f.1 (d+2)
  refine ⟨sharp_layers hi t g.sharp a,?_,mem_layers.mpr (.inr ⟨h,p,rfl⟩),
    bad_vertical hi t g.sharp a q,f.raise hi,layers_mono (f.2 (d+1)) s,
    layers_mono (f.2 (d+2)) t,?_⟩
  · rw [layer_card hi g.1.1 a.1,small_card hi,g.2,Nat.add_assoc, n]
  · intro no
    rcases mem_layers.mp no with hL|⟨b,hb,e⟩
    · exact away hi ((f.1 (d+1)).1.owned hL) (mem_insert_self ..)
    · have eq : b = h := by
        have y := congrArg (fun c : Finset X => c.erase i) e
        simpa [away hi ((f.1 d).1.owned hb),away hi (a.low.owned p)] using y
      exact o (eq ▸ hb)

/-- Spend the two units of deficit only once, at five sites. -/
theorem exists_seed {Y : Type} [DecidableEq Y] {V : Finset Y} (p : 3 ≤ d)
    (space : d+2 ≤ V.card) : ∃ H h L, Seed V d H h L := by
  induction V using Finset.strongInductionOn generalizing d with
  | _ V ih =>
    by_cases n : V.card = 5
    · have e : d = 3 := by omega
      subst d
      exact five_on V n
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.card by omega)
    have r := card_erase_of_mem hi
    by_cases q : d = 3
    · obtain ⟨A,a,l,e⟩ := ih _ (erase_ssubset hi) p (by omega)
      have y := e.horizontal (notMem_erase i V)
      rw [insert_erase hi] at y
      exact ⟨_,_,_,y⟩
    · obtain ⟨A,a,l,e⟩ := ih _ (erase_ssubset hi) (d := d-1) (by omega) (by omega)
      have y := e.vertical (notMem_erase i V)
      rw [insert_erase hi, Nat.sub_add_cancel (by omega)] at y
      exact ⟨_,_,_,y⟩

end GapFaces
