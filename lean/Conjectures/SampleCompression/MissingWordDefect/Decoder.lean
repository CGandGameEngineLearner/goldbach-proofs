import Mathlib
import Conjectures.SampleCompression.MissingWordDefect.Sandwich

namespace GapFaces

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {i : X} {k d : ℕ}
  {H A B : Finset (Finset X)} {U T I a w : Finset X}

variable {m : Finset X → Finset X} {h b v : Finset X} {j : X}

/-- An isolated target has such a witness at each coordinate. -/
def Locks (U : Finset X) (d : ℕ) (m : Finset X → Finset X) (h : Finset X) :=
  ∀ i ∈ U, ∃ I ⊆ U.erase i, I.card = d ∧ I ∩ h = (m (insert i I)).erase i

theorem locked_bit (x : Fits U (d+1) m h) (hi : i ∈ U) (t : I ⊆ U.erase i)
    (n : I.card = d) (r : I ∩ h = (m (insert i I)).erase i) :
    i ∈ m (insert i I) ↔ i ∉ h := by
  apply opposite _ r
  exact x _ (insert_subset hi (t.trans (erase_subset ..)))
    ((card_insert_of_notMem (away (notMem_erase i U) t)).trans (congrArg Nat.succ n))

theorem locked_agree (x : Fits U (d+1) m h) (y : Fits U (d+1) m v)
    (hi : i ∈ U) (t : I ⊆ U.erase i) (n : I.card = d)
    (r : I ∩ h = (m (insert i I)).erase i)
    (same : ∀ z ∈ I, (z ∈ v ↔ z ∈ h)) : i ∈ v ↔ i ∈ h := by
  have e : I ∩ v = I ∩ h := by
    ext z
    by_cases q : z ∈ I
    · simp [q,same z q]
    · simp [q]
  have a := locked_bit x hi t n r
  have b := locked_bit y hi t n (e.trans r)
  tauto

/-- A box in the projection supplies, for each direction, a row flipping just
that bit on the retained coordinates. -/
theorem Box.switch (c : Box (GapFaces.project U H) I b) (s : I ⊆ U)
    (q : v ⊆ I) (e : v ∪ b = U ∩ h) (u : j ∈ I) :
    ∃ a ∈ H, (j ∈ a ↔ j ∉ h) ∧ ∀ z ∈ U, z ≠ j → (z ∈ a ↔ z ∈ h) := by
  let w := I.filter (fun z => z = j ↔ z ∉ h)
  obtain ⟨a,ha,eq⟩ := mem_image.mp (c.2 w (filter_subset ..))
  refine ⟨a,ha,?_,?_⟩
  · have nb : j ∉ b := fun p => disjoint_left.mp c.1 u p
    simpa [s u,w,u,nb] using Finset.ext_iff.mp eq j
  · intro z hz ne
    have r := Finset.ext_iff.mp eq z
    have t := Finset.ext_iff.mp e z
    by_cases iz : z ∈ I
    · have nb : z ∉ b := fun p => disjoint_left.mp c.1 iz p
      simpa [hz,w,iz,nb,ne] using r
    · have nv : z ∉ v := away iz q
      simp [hz,w,iz,nv] at r t
      exact r.trans t

theorem Fits.in_max_projection (x : Fits U k m h) (f : Chosen U k H m)
    (s : T ⊆ U) (g : MaximalSize T k (project T H)) : T ∩ h ∈ project T H := by
  by_contra bad
  obtain ⟨J,t,r,z⟩ := g.closed inter_subset_left bad
  have w := f J (t.trans s) r
  rw [← project_gap (H := H) t] at w
  have eq := card_eq_one.mp (g.sharp.2.2.1 J t r)
  obtain ⟨v,hv⟩ := eq
  rw [hv,mem_singleton,← inter_assoc,inter_eq_left.mpr t] at z
  rw [hv,mem_singleton] at w
  exact x _ (t.trans s) r (z.trans w.symm)

theorem Locks.box (L : Locks U d m h) (x : Fits U (d+1) m h)
    (f : Chosen U (d+1) H m) (hi : i ∈ U) (p : MaximalSize (U.erase i) (d+1) (project (U.erase i) H))
    (room : d ≤ (U.erase i).card) : Recovers U d m h := by
  obtain ⟨I,s,n,b,c,v,q,e⟩ := p.through room (x.in_max_projection f (erase_subset i U) p)
  obtain ⟨T,t,r,matchT⟩ := L i hi
  have sub : I ⊆ T := by
    intro j hj
    by_contra out
    obtain ⟨a,ha,diff,same⟩ := c.switch s q e hj
    have fa := f.fits ha
    have agree := locked_agree x fa hi t r matchT (fun z hz => same z (t hz)
      (fun eq => out (eq ▸ hz)))
    obtain ⟨J,tj,rj,matchJ⟩ := L j (mem_erase.mp (s hj)).2
    have rest : ∀ z ∈ J, (z ∈ a ↔ z ∈ h) := by
      intro z hz
      by_cases zi : z = i
      · subst z
        exact agree
      · obtain ⟨nj,zu⟩ := mem_erase.mp (tj hz)
        exact same z (mem_erase.mpr ⟨zi,zu⟩) nj
    have yes := locked_agree x fa (mem_erase.mp (s hj)).2 tj rj matchJ rest
    tauto
  have eq := eq_of_subset_of_card_le sub (le_of_eq (r.trans n.symm))
  subst T
  have u := s.trans (erase_subset i U)
  refine ⟨I,u,n,?_⟩
  intro z hz no
  by_cases zi : z = i
  · subst z
    exact locked_bit x hi s n matchT
  have ze := mem_erase.mpr ⟨zi,hz⟩
  have m0 := f _ (insert_subset hz u) ((card_insert_of_notMem no).trans (congrArg Nat.succ n))
  rw [← project_gap (H := H) (insert_subset ze s)] at m0
  have val := c.outside no q m0
  simpa only [e,mem_inter,ze,true_and] using val

end GapFaces

namespace GapFaces

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {i : X} {k d : ℕ}
  {H A B : Finset (Finset X)} {U T I a w : Finset X}

variable {m : Finset X → Finset X} {h : Finset X}

/-- At most one missing row relative to the Sauer count is enough.
The assignment being recovered need only avoid the specified forbidden words. -/
theorem recover (f : Chosen U (d+1) H m) (sub : H ⊆ U.powerset)
    (size : (small U (d+1)).card ≤ H.card + 1) (room : d ≤ U.card)
    (x : Fits U (d+1) m h) : Recovers U d m h := by
  induction d generalizing U H m with
  | zero =>
    refine ⟨∅,empty_subset _,rfl,?_⟩
    intro z hz _
    have s := insert_subset hz (empty_subset _)
    have r : (insert z (∅ : Finset X)).card = 0+1 := by simp
    apply opposite (x _ s r)
    have l := peel_row (gap_iff.mp (f _ s r)).1
    exact (empty_inter h).trans (Finset.subset_empty.mp l).symm
  | succ d ih =>
    by_cases full : U.card = d+1
    · exact ⟨U,Subset.refl _,full,fun _ q b => (b q).elim⟩
    have lo := f.low sub
    by_cases locks : Locks U (d+1) m h
    · obtain ⟨i,hi,max⟩ := max_deletion lo (Nat.succ_pos _) room size
      exact locks.box x f hi max (by rw [card_erase_of_mem hi]; omega)
    unfold Locks at locks
    push Not at locks
    obtain ⟨i,hi,free⟩ := locks
    let V := U.erase i
    have iv : i ∉ V := notMem_erase i U
    have old : insert i V = U := insert_erase hi
    let m' := fun T => (m (insert i T)).erase i
    have lo' : Low (insert i V) (d+1+1) H := by rwa [old]
    have b := Low.twin_bound iv lo' (r := 1) (by rwa [old])
    have choose : Chosen V (d+1) (twin i V H) m' := by
      intro T t n
      exact gap_twin iv (f _ (old ▸ insert_subset_insert i t)
        ((card_insert_of_notMem (away iv t)).trans (congrArg Nat.succ n)))
    have space : d ≤ V.card := by
      unfold V
      rw [card_erase_of_mem hi]
      omega
    obtain ⟨I,s,r,good⟩ := ih choose (filter_subset ..) b space free
    refine ⟨insert i I,insert_subset hi (s.trans (erase_subset ..)),
      (card_insert_of_notMem (away iv s)).trans (congrArg Nat.succ r), ?_⟩
    intro z hz out
    have ne : z ≠ i := fun q => out (mem_insert.mpr (.inl q))
    have g := good z (mem_erase.mpr ⟨ne,hz⟩) (fun q => out (mem_insert.mpr (.inr q)))
    rw [insert_comm]
    simpa [m',ne] using g

theorem recover_sample (f : Chosen U (d+1) H m) (sub : H ⊆ U.powerset)
    (size : (small U (d+1)).card ≤ H.card + 1)
    (s : T ⊆ U) (room : d ≤ T.card) (x : Fits T (d+1) m h) :
    Recovers T d m h := by
  have cho : Chosen T (d+1) (project T H) m := by
    intro J t n
    rw [project_gap t]
    exact f J (t.trans s) n
  exact recover cho project_sub ((f.low sub).deficit size s) room x

end GapFaces
