import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Circuit
import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Incidence

namespace BAM.Core
open Finset

variable {V : Type} [DecidableEq V] {π : Equiv.Perm V} {S T : Finset V}

def Bounded (n : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → 1 ≤ x i ∧ x i ≤ n

def Distinct (n : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → x i = x j → i = j

structure Values (n : ℕ) (p : ℕ → ℕ) (x y : ℕ → ℕ) : Prop where
  bx : Bounded n x
  by' : Bounded n y
  ix : Distinct n x
  iy : Distinct n y
  row : Distinct n (fun i => x i + y i)
  edge : Distinct n (fun i => x i + y (p i))

structure Chart (π : Equiv.Perm V) (S : Finset V) (p : ℕ → ℕ) where
  f : V → ℕ
  range : ∀ v ∈ S, 1 ≤ f v ∧ f v ≤ S.card
  inj : Set.InjOn f ↑S
  step : ∀ v ∈ S, f (π v) = p (f v)

structure Ranks (π : Equiv.Perm V) (S : Finset V) where
  x : V → ℕ
  y : V → ℕ
  range : ∀ v ∈ S, 1 ≤ x v ∧ x v ≤ S.card ∧ 1 ≤ y v ∧ y v ≤ S.card
  ix : Set.InjOn x ↑S
  iy : Set.InjOn y ↑S
  row : Set.InjOn (fun v => x v + y v) ↑S
  edge : Set.InjOn (fun v => x v + y (π v)) ↑S

namespace Chart

def cycle (n i : ℕ) := if i < n then i+1 else 1

def join (n : ℕ) (p q : ℕ → ℕ) (i : ℕ) :=
  if i ≤ n then p i else n + q (i-n)

lemma of_circuit (C : Circuit π) : Nonempty (Chart π C.verts (cycle C.n)) := by
  classical
  let g := fun v => if h : v ∈ C.verts then ((C.mem_iff _).mp h).choose + 1 else 0
  have he (i) (hi : i < C.n) : g (C.f i) = i+1 := by
    let u := (C.mem_iff _).mp (C.mem hi)
    have e := C.inj _ u.choose_spec.1 i hi u.choose_spec.2
    unfold g
    rw [dite_eq_left (C.mem hi)]
    exact congrArg Nat.succ e
  refine ⟨⟨g, ?_, ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := (C.mem_iff v).mp hv
    rw [he i hi, C.card]
    omega
  · intro v hv w hw h
    obtain ⟨i, hi, rfl⟩ := (C.mem_iff v).mp hv
    obtain ⟨j, hj, rfl⟩ := (C.mem_iff w).mp hw
    rw [he i hi, he j hj] at h
    exact congrArg C.f (by omega : i = j)
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := (C.mem_iff v).mp hv
    rw [he i hi, C.step i hi, cycle]
    split
    · rename_i h; exact he _ h
    · exact he 0 (by omega)

lemma combine {p q : ℕ → ℕ} (a : Chart π S p) (b : Chart π T q)
    (hs : Closed π S) (ht : Closed π T) (hd : Disjoint S T) :
    Nonempty (Chart π (S ∪ T) (join S.card p q)) := by
  let f := fun v => if v ∈ S then a.f v else S.card + b.f v
  have hf (v) (hv : v ∈ S) : f v = a.f v := ite_eq_left hv
  have hg (v) (hv : v ∈ T) : f v = S.card + b.f v :=
    ite_eq_right (disjoint_left.mp hd.symm hv)
  refine ⟨⟨f, ?_, ?_, ?_⟩⟩
  · intro v hv
    rw [card_union_of_disjoint hd]
    rcases mem_union.mp hv with hv|hv
    · rw [hf _ hv]; have := a.range _ hv; omega
    · rw [hg _ hv]; have := b.range _ hv; omega
  · intro v hv w hw h
    rcases mem_union.mp hv with hv|hv <;> rcases mem_union.mp hw with hw|hw
    · rw [hf _ hv, hf _ hw] at h
      exact a.inj hv hw h
    · rw [hf _ hv, hg _ hw] at h
      have := a.range _ hv; have := b.range _ hw; omega
    · rw [hg _ hv, hf _ hw] at h
      have := b.range _ hv; have := a.range _ hw; omega
    · rw [hg _ hv, hg _ hw] at h
      exact b.inj hv hw (Nat.add_left_cancel h)
  · intro v hv
    rcases mem_union.mp hv with hv|hv
    · rw [hf _ (hs _ hv), hf _ hv, a.step _ hv, join, ite_eq_left (a.range _ hv).2]
    · rw [hg _ (ht _ hv), hg _ hv, b.step _ hv, join,
        ite_eq_right (show ¬ S.card + b.f v ≤ S.card by have := b.range _ hv; omega),
        Nat.add_sub_cancel_left]

lemma use_values {p x y : ℕ → ℕ} (c : Chart π S p) (h : Values S.card p x y) :
    Nonempty (Ranks π S) := by
  have key (g : ℕ → ℕ) (hg : Distinct S.card g) :
      Set.InjOn (fun v => g (c.f v)) ↑S := by
    intro v hv w hw e
    exact c.inj hv hw (hg _ _ (c.range _ hv).1 (c.range _ hv).2
      (c.range _ hw).1 (c.range _ hw).2 e)
  refine ⟨⟨fun v => x (c.f v), fun v => y (c.f v), ?_, key _ h.ix, key _ h.iy, key _ h.row, ?_⟩⟩
  · intro v hv
    have r := c.range v hv
    exact ⟨(h.bx _ r.1 r.2).1, (h.bx _ r.1 r.2).2, h.by' _ r.1 r.2⟩
  · intro v hv w hw e
    dsimp only at e
    rw [c.step _ hv, c.step _ hw] at e
    exact key _ h.edge hv hw e

end Chart
end BAM.Core

namespace BAM.Core.Ranks
open Finset

variable {V : Type} [DecidableEq V] {π : Equiv.Perm V} {S T : Finset V}

lemma separated {u v : V → ℕ} (f : V → ℕ) (k : ℕ)
    (hu : Set.InjOn u ↑S) (hv : Set.InjOn v ↑T)
    (hl : ∀ i ∈ S, u i ≤ k) (hr : ∀ i ∈ T, 0 < v i)
    (hs : ∀ i ∈ S, f i = u i) (ht : ∀ i ∈ T, f i = k + v i) :
    Set.InjOn f ↑(S ∪ T) := by
  intro i hi j hj h
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · rw [hs _ hi, hs _ hj] at h
    exact hu hi hj h
  · rw [hs _ hi, ht _ hj] at h
    have := hl _ hi; have := hr _ hj; omega
  · rw [ht _ hi, hs _ hj] at h
    have := hr _ hi; have := hl _ hj; omega
  · rw [ht _ hi, ht _ hj] at h
    exact hv hi hj (Nat.add_left_cancel h)

lemma combine (A : Ranks π S) (B : Ranks π T)
    (hs : Closed π S) (ht : Closed π T) (hd : Disjoint S T) :
    Nonempty (Ranks π (S ∪ T)) := by
  let x := fun v => if v ∈ S then A.x v else S.card + B.x v
  let y := fun v => if v ∈ S then A.y v else S.card + B.y v
  have hax (v) (h : v ∈ S) : x v = A.x v := ite_eq_left h
  have hay (v) (h : v ∈ S) : y v = A.y v := ite_eq_left h
  have hbx (v) (h : v ∈ T) : x v = S.card + B.x v := ite_eq_right (disjoint_left.mp hd.symm h)
  have hby (v) (h : v ∈ T) : y v = S.card + B.y v := ite_eq_right (disjoint_left.mp hd.symm h)
  refine ⟨⟨x,y,?_,?_,?_,?_,?_⟩⟩
  · intro v hv
    rw [card_union_of_disjoint hd]
    rcases mem_union.mp hv with h|h
    · rw [hax _ h, hay _ h]; have := A.range _ h; omega
    · rw [hbx _ h, hby _ h]; have := B.range _ h; omega
  · exact separated _ S.card A.ix B.ix (fun i hi => (A.range i hi).2.1)
      (fun i hi => (B.range i hi).1) hax hbx
  · exact separated _ S.card A.iy B.iy (fun i hi => (A.range i hi).2.2.2)
      (fun i hi => (B.range i hi).2.2.1) hay hby
  · refine separated _ (S.card + S.card) A.row B.row ?_ ?_ ?_ ?_
    · intro i hi; have := A.range _ hi; omega
    · intro i hi; have := B.range _ hi; omega
    · intro i hi; rw [hax _ hi, hay _ hi]
    · intro i hi; rw [hbx _ hi, hby _ hi]; omega
  · refine separated _ (S.card + S.card) A.edge B.edge ?_ ?_ ?_ ?_
    · intro i hi; have := A.range _ hi; have := A.range _ (hs _ hi); omega
    · intro i hi; have := B.range _ hi; omega
    · intro i hi; rw [hax _ hi, hay _ (hs _ hi)]
    · intro i hi; rw [hbx _ hi, hby _ (ht _ hi)]; omega

omit [DecidableEq V] in
lemma empty (π : Equiv.Perm V) : Nonempty (Ranks π ∅) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp

lemma adjoin (a : Ranks π T) (hts : T ⊆ S) (ht : Closed π T)
    (hs : Closed π S) (b : Ranks π (S \ T)) : Nonempty (Ranks π S) := by
  have h := combine a b ht (hs.sdiff ht)
    (disjoint_left.mpr (fun _ hv hw => (mem_sdiff.mp hw).2 hv))
  rwa [union_sdiff_of_subset hts] at h

end BAM.Core.Ranks

namespace BAM.Core.Chart

def transposeLast (n i : ℕ) := if i = n then n-1 else if i = n-1 then n else i

lemma transpose_edge {i n : ℕ} (hn : 4 ≤ n) (_hi : 1 ≤ i) (he : i ≤ n) :
    transposeLast n i + transposeLast n (cycle n i) =
      if i = n then n else if i+1 = n then 2*n-1 else
        if i+2 = n then 2*n-2 else 2*i+1 := by
  unfold transposeLast cycle
  split_ifs <;> omega

lemma vals_cycle (n : ℕ) (hn : 3 ≤ n) :
    ∃ x y, Values n (cycle n) x y := by
  by_cases h : n % 2 = 0
  · have h4 : 4 ≤ n := by omega
    have hb : Bounded n (transposeLast n) := by
      intro i h1 h2; unfold transposeLast; split_ifs <;> omega
    have hj : Distinct n (transposeLast n) := by
      intro i j h1 h2 h3 h4 he; unfold transposeLast at he; split_ifs at he <;> omega
    refine ⟨transposeLast n, transposeLast n, hb, hb, hj, hj, ?_, ?_⟩
    · intro i j h1 h2 h3 h4 he
      dsimp only at he
      exact hj i j h1 h2 h3 h4 (by omega)
    · intro i j h1 h2 h3 h5 he
      dsimp only at he
      rw [transpose_edge h4 h1 h2, transpose_edge h4 h3 h5] at he
      split_ifs at he <;> omega
  · refine ⟨id, id, fun _ a b => ⟨a,b⟩, fun _ a b => ⟨a,b⟩,
      fun _ _ _ _ _ _ e => e, fun _ _ _ _ _ _ e => e, ?_, ?_⟩
    · intro i j h1 h2 h3 h4 e; simp only [id] at e; omega
    · intro i j h1 h2 h3 h4 e; simp only [id, cycle] at e; split_ifs at e <;> omega

def evenTail (i : ℕ) := if i = 1 then 3 else if i = 2 then 1 else if i = 3 then 2 else i

def oddTail (i : ℕ) :=
  if i = 2 then 3 else if i = 3 then 5 else if i = 4 then 2 else if i = 5 then 4 else i

def coupled (n i : ℕ) :=
  if i = 1 then 2 else if i = 2 then 1 else if i < n then i+1 else 3

lemma coupled_eval {i n : ℕ} (hi : 1 ≤ i) (he : i ≤ 2+n) :
    join 2 (cycle 2) (cycle n) i = coupled (2+n) i := by
  unfold coupled join cycle
  split_ifs <;> omega

lemma evenTail_edge {i n : ℕ} (hn : 6 ≤ n) (hi : 1 ≤ i) (he : i ≤ n) :
    i + evenTail (coupled n i) =
      if i = 1 then 2 else if i = n then n+2 else 2*i+1 := by
  unfold evenTail coupled
  split_ifs <;> omega

lemma oddTail_edge {i n : ℕ} (hn : 5 ≤ n) (_hi : 1 ≤ i) (he : i ≤ n) :
    i + oddTail (coupled n i) =
      if i = 1 then 4 else if i = 2 then 3 else if i = 3 then 5 else
      if i = 4 then 8 else if i = n then n+5 else 2*i+1 := by
  unfold oddTail coupled
  split_ifs <;> omega

lemma vals_coupled (n : ℕ) (hn : 3 ≤ n) :
    ∃ y, Values (2+n) (join 2 (cycle 2) (cycle n)) id y := by
  have hb : Bounded (2+n) id := fun _ a b => ⟨a,b⟩
  have hi : Distinct (2+n) id := fun _ _ _ _ _ _ e => e
  by_cases h : n % 2 = 0
  · have h6 : 6 ≤ 2+n := by omega
    refine ⟨evenTail, hb, ?_, hi, ?_, ?_, ?_⟩
    · intro i h1 h2; unfold evenTail; split_ifs <;> omega
    · intro i j h1 h2 h3 h4 he; unfold evenTail at he; split_ifs at he <;> omega
    · intro i j h1 h2 h3 h4 he; simp only [id, evenTail] at he; split_ifs at he <;> omega
    · intro i j h1 h2 h3 h4 he
      simp only [id, coupled_eval h1 h2, coupled_eval h3 h4,
        evenTail_edge h6 h1 h2, evenTail_edge h6 h3 h4] at he
      split_ifs at he <;> omega
  · have h5 : 5 ≤ 2+n := by omega
    refine ⟨oddTail, hb, ?_, hi, ?_, ?_, ?_⟩
    · intro i h1 h2; unfold oddTail; split_ifs <;> omega
    · intro i j h1 h2 h3 h4 he; unfold oddTail at he; split_ifs at he <;> omega
    · intro i j h1 h2 h3 h4 he; simp only [id, oddTail] at he; split_ifs at he <;> omega
    · intro i j h1 h2 h3 h4 he
      simp only [id, coupled_eval h1 h2, coupled_eval h3 h4,
        oddTail_edge h5 h1 h2, oddTail_edge h5 h3 h4] at he
      split_ifs at he <;> omega

end BAM.Core.Chart

namespace BAM.Core.Chart

/-- Check a pair of ranks on the two small blocks of transpositions. -/
lemma finite_values {n : ℕ} {p y : ℕ → ℕ}
    (hb : ∀ i : Fin n, 1 ≤ y (i.val+1) ∧ y (i.val+1) ≤ n)
    (hi : ∀ i j : Fin n, i ≠ j →
      y (i.val+1) ≠ y (j.val+1) ∧
      i.val+1 + y (i.val+1) ≠ j.val+1 + y (j.val+1) ∧
      i.val+1 + y (p (i.val+1)) ≠ j.val+1 + y (p (j.val+1))) :
    Values n p id y := by
  have hh (i j : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) (h3 : 1 ≤ j) (h4 : j ≤ n) (he : i ≠ j) :
      y i ≠ y j ∧ i + y i ≠ j + y j ∧ i + y (p i) ≠ j + y (p j) := by
    let a : Fin n := ⟨i-1, by omega⟩
    let b : Fin n := ⟨j-1, by omega⟩
    have ha : a.val+1 = i := by unfold a; dsimp; omega
    have hb : b.val+1 = j := by unfold b; dsimp; omega
    have hab : a ≠ b := fun h => he (ha.symm.trans ((congrArg (fun z : Fin n => z.val+1) h).trans hb))
    simpa only [ha,hb] using hi a b hab
  refine ⟨fun _ a b => ⟨a,b⟩,?_, fun _ _ _ _ _ _ e => e,?_,?_,?_⟩
  · intro i h1 h2
    have h := hb ⟨i-1, by omega⟩
    simpa only [show i-1+1 = i by omega] using h
  · intro i j h1 h2 h3 h4 he
    by_contra h; exact (hh i j h1 h2 h3 h4 h).1 he
  · intro i j h1 h2 h3 h4 he
    by_contra h; exact (hh i j h1 h2 h3 h4 h).2.1 he
  · intro i j h1 h2 h3 h4 he
    by_contra h; exact (hh i j h1 h2 h3 h4 h).2.2 he

def twoSwaps (i : ℕ) := if i = 2 then 3 else if i = 3 then 4 else if i = 4 then 2 else i

lemma two_transpositions : Values 4 (join 2 (cycle 2) (cycle 2)) id twoSwaps :=
  finite_values (by decide) (by decide)

lemma three_transpositions : Values 6 (join 2 (cycle 2) (join 2 (cycle 2) (cycle 2))) id oddTail :=
  finite_values (by decide) (by decide)

end BAM.Core.Chart

/-!
Two simultaneous injective rank sums for a fixed-point-free permutation.
A long cycle stands alone unless the remainder contains just a single
transposition. If all cycles are transpositions, take them two or three
at a time. This formalizes Lemma 9 of Yunfei Li.
-/
namespace BAM.Core
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {π : Equiv.Perm V} {S : Finset V}

lemma two_chart (hp : ∀ v, π v ≠ v) (hs : Closed π S) (hc : S.card = 2) :
    Nonempty (Chart π S (Chart.cycle 2)) := by
  obtain ⟨C,hC⟩ := get_cycle π hp S hs (card_pos.mp (by omega))
  have h1 := C.size
  have h2 := card_le_card hC
  rw [C.card] at h2
  have hn : C.n = 2 := by omega
  have he : C.verts = S := eq_of_subset_of_card_le hC (by rw [C.card]; omega)
  have ha := Chart.of_circuit C
  rwa [he,hn] at ha

lemma cycle_block (hp : ∀ v, π v ≠ v) (hs : Closed π S)
    (hpos : S.Nonempty) (hne : S.card ≠ 2) :
    ∃ T ⊆ S, T.Nonempty ∧ Closed π T ∧ (S \ T).card ≠ 2 ∧ Nonempty (Ranks π T) := by
  by_cases hlong : ∃ C : Circuit π, C.verts ⊆ S ∧ 3 ≤ C.n
  · obtain ⟨C,hC,hn⟩ := hlong
    obtain ⟨a⟩ := Chart.of_circuit C
    by_cases he : (S \ C.verts).card = 2
    · have hr := hs.sdiff C.closed
      obtain ⟨b⟩ := two_chart hp hr he
      have hd : Disjoint (S \ C.verts) C.verts :=
        disjoint_left.mpr (fun _ hv hw => (mem_sdiff.mp hv).2 hw)
      obtain ⟨c⟩ := b.combine a hr C.closed hd
      obtain ⟨y,hy⟩ := Chart.vals_coupled _ hn
      have hc := c.use_values (x := id) (y := y)
        (by rw [card_union_of_disjoint hd, he, C.card]; exact hy)
      rw [sdiff_union_of_subset hC] at hc
      exact ⟨S,Subset.rfl,hpos,hs,by simp,hc⟩
    · obtain ⟨x,y,h⟩ := Chart.vals_cycle _ hn
      exact ⟨C.verts,hC,C.nonempty,C.closed,he,
        a.use_values (x := x) (y := y) (by rw [C.card]; exact h)⟩
  have hshort : ∀ C : Circuit π, C.verts ⊆ S → C.verts.card = 2 := by
    intro C hc
    rw [C.card]
    have := C.size
    have : ¬ 3 ≤ C.n := fun h => hlong ⟨C,hc,h⟩
    omega
  obtain ⟨C,hC⟩ := get_cycle π hp S hs hpos
  have h2 := hshort C hC
  have hn : (S \ C.verts).Nonempty := by
    apply card_pos.mp
    have h := card_le_card hC
    rw [card_sdiff_of_subset hC]; omega
  obtain ⟨D,hD⟩ := get_cycle π hp _ (hs.sdiff C.closed) hn
  have hD' : D.verts ⊆ S := hD.trans sdiff_subset
  have h2' := hshort D hD'
  obtain ⟨a⟩ := two_chart hp C.closed h2
  obtain ⟨b⟩ := two_chart hp D.closed h2'
  have hd : Disjoint C.verts D.verts :=
    disjoint_left.mpr (fun _ hv hw => (mem_sdiff.mp (hD hw)).2 hv)
  let U := C.verts ∪ D.verts
  have hu : U ⊆ S := union_subset hC hD'
  have hcl : Closed π U := C.closed.union D.closed
  have huc : U.card = 4 := by unfold U; rw [card_union_of_disjoint hd, h2, h2']
  have hg : Nonempty (Chart π U (Chart.join 2 (Chart.cycle 2) (Chart.cycle 2))) := by
    have := a.combine b C.closed D.closed hd
    rwa [h2] at this
  obtain ⟨g⟩ := hg
  by_cases he : (S \ U).card = 2
  · obtain ⟨f⟩ := two_chart hp (hs.sdiff hcl) he
    have hd' : Disjoint (S \ U) U :=
      disjoint_left.mpr (fun _ hv hw => (mem_sdiff.mp hv).2 hw)
    obtain ⟨c⟩ := f.combine g (hs.sdiff hcl) hcl hd'
    have hc := c.use_values (x := id) (y := Chart.oddTail)
      (by rw [card_union_of_disjoint hd', he, huc]; exact Chart.three_transpositions)
    rw [sdiff_union_of_subset hu] at hc
    exact ⟨S,Subset.rfl,hpos,hs,by simp,hc⟩
  · exact ⟨U,hu,card_pos.mp (by omega),hcl,he,
      g.use_values (x := id) (y := Chart.twoSwaps) (by rw [huc]; exact Chart.two_transpositions)⟩

lemma ranks_on (hp : ∀ v, π v ≠ v) (S : Finset V)
    (hs : Closed π S) (hne : S.card ≠ 2) : Nonempty (Ranks π S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs'
    · exact Ranks.empty π
    obtain ⟨T, hT, hn, hc, he, ⟨a⟩⟩ := cycle_block hp hs hs' hne
    have hss : S \ T ⊂ S := by
      refine ⟨sdiff_subset, ?_⟩
      obtain ⟨x,hx⟩ := hn
      exact fun h => (mem_sdiff.mp (h (hT hx))).2 hx
    obtain ⟨b⟩ := ih (S \ T) hss (hs.sdiff hc) he
    exact a.adjoin hT hc hs b

theorem double_ranks (π : Equiv.Perm V) (hp : ∀ v, π v ≠ v)
    (hn : 3 ≤ Fintype.card V) : DoubleRanks π := by
  obtain ⟨a⟩ := ranks_on hp univ (fun _ _ => mem_univ _) (by rw [card_univ]; omega)
  refine ⟨a.x, a.y, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => a.ix (mem_univ _) (mem_univ _)
  · exact fun _ _ => a.iy (mem_univ _) (mem_univ _)
  · intro v; simpa only [card_univ] using a.range v (mem_univ _)
  · exact fun _ _ => a.row (mem_univ _) (mem_univ _)
  · exact fun _ _ => a.edge (mem_univ _) (mem_univ _)

end BAM.Core

namespace BAM.Board
open Finset

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {t : ℕ}
    (B : Board X Y E 2 t)

lemma core_two (ht : 4 ≤ t) (hY : Fintype.card Y = 2) : B.Solved := by
  have hc := B.card_right
  rw [hY] at hc
  have hx : Fintype.card X = t := by have := B.card_left; omega
  let r := Fintype.equivFinOfCardEq hx
  let c := Fintype.equivFinOfCardEq hY
  let f := fun e => 2*(r (B.L e)).val + (c (B.R e)).val + 1
  have hi : Function.Injective f := by
    intro a b he
    unfold f at he
    have ha := (c (B.R a)).isLt
    have hb := (c (B.R b)).isLt
    exact B.inj (r.injective (Fin.ext (by omega))) (c.injective (Fin.ext (by omega)))
  have hr (e) : 1 ≤ f e ∧ f e ≤ Fintype.card E := by
    have h1 := (r (B.L e)).isLt
    have h2 := (c (B.R e)).isLt
    unfold f; omega
  have hpair (x : X) : (∑ i with B.L i = x, f i) = 4*(r x).val + 3 := by
    obtain ⟨a,b,hab,ha,hb⟩ := B.exists_two x
    have hne : (c (B.R a)).val ≠ (c (B.R b)).val :=
      fun h => hab (B.inj (ha.trans hb.symm) (c.injective (Fin.ext h)))
    have h1 := (c (B.R a)).isLt
    have h2 := (c (B.R b)).isLt
    rw [B.two_row hab ha hb, sum_pair hab]
    unfold f
    rw [ha, hb]
    omega
  have hsum (y : Y) : (∑ i with B.R i = y, f i) = t*t + t*(c y).val := by
    let U := univ.filter (fun i => B.R i = y)
    let g := fun i => (r (B.L i)).val
    have hg : Set.InjOn g ↑U := by
      intro a ha b hb he
      exact B.inj (r.injective (Fin.ext he)) ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hu : U.image g = range t := by
      apply eq_of_subset_of_card_le
      · intro i he
        obtain ⟨e,-,rfl⟩ := mem_image.mp he
        exact mem_range.mpr (r (B.L e)).isLt
      · rw [card_image_of_injOn hg, card_range, show U.card = t from B.right_deg y]
    calc
      _ = ∑ j ∈ range t, (j*2 + ((c y).val+1)) := by
        rw [← hu, sum_image hg]
        apply sum_congr rfl
        intro e he
        unfold f g
        rw [(mem_filter.mp he).2]
        omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, sum_range_id_mul_two, sum_const,
          card_range, smul_eq_mul, Nat.mul_sub, Nat.mul_one, Nat.mul_add, Nat.mul_one]
        have h1 : t ≤ t*t := Nat.le_mul_of_pos_right t (by omega)
        omega
  refine ⟨f, BAM.bij_labels hi hr, ?_, ?_, ?_⟩
  · intro x z h
    dsimp only at h
    rw [hpair, hpair] at h
    exact r.injective (Fin.ext (by omega))
  · intro y z h
    dsimp only at h
    rw [hsum, hsum] at h
    exact c.injective (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) (Nat.add_left_cancel h)))
  · intro x y
    rw [hpair, hsum]
    have h0 := (r x).isLt
    have hm := Nat.mul_le_mul_right t ht
    omega

lemma core_empty (ht : 4 ≤ t) (h : IsEmpty X) : B.Solved := by
  have h0 : Fintype.card Y = 0 := by
    have hl := B.card_left
    rw [Fintype.card_eq_zero_iff.mpr h, Nat.zero_mul] at hl
    exact (Nat.mul_eq_zero.mp (B.card_right.symm.trans hl)).resolve_right (by omega)
  have hY := Fintype.card_eq_zero_iff.mp h0
  exact ⟨fun _ => 0, BAM.bij_labels (fun e => isEmptyElim (B.L e))
      (fun e => isEmptyElim (B.L e)), fun x => isEmptyElim x, fun y => isEmptyElim y,
      fun x => isEmptyElim x⟩

lemma core_large_or_solved (ht : 4 ≤ t) : 3 ≤ Fintype.card Y ∨ B.Solved := by
  rcases isEmpty_or_nonempty X with he|hX
  · exact .inr (B.core_empty ht he)
  obtain ⟨x⟩ := hX
  obtain ⟨a,b,hab,ha,hb⟩ := B.exists_two x
  have hn : B.R a ≠ B.R b := fun h => hab (B.inj (ha.trans hb.symm) h)
  have hc := card_le_univ ({B.R a,B.R b} : Finset Y)
  rw [card_pair hn] at hc
  by_cases h : Fintype.card Y = 2
  · exact .inr (B.core_two ht h)
  exact .inl (by omega)

end BAM.Board

namespace BAM.Board.Directed
open Finset BAM.Core
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {t d : ℕ}
    {B : Board X Y E 2 t} (D : B.Directed d)

structure Deck (z : Fin d) where
  P : ∀ i, Pattern (D.step i)
  flat : ∀ i, i ≠ z → ∀ v,
    (P i).f v false + (P i).f v true = 2*Fintype.card Y+1
  dist : Function.Injective (fun v => (P z).f v false + (P z).f v true)
  lower : ∀ v, Fintype.card Y + 2 ≤ (P z).f v false + (P z).f v true
  upper : ∀ v, (P z).f v false + (P z).f (D.step z v) true ≤ 3*Fintype.card Y

lemma make_deck (z : Fin d) (h1 : ∀ i, Flat (D.step i)) (h2 : Top (D.step z)) :
    Nonempty (D.Deck z) := by
  choose P hP using h1
  obtain ⟨Q, hQ, hl, hu⟩ := h2
  let F := Function.update P z Q
  have he : F z = Q := Function.update_self _ _ _
  refine ⟨⟨F, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi v
    rw [show F i = P i from Function.update_of_ne hi _ _]
    exact hP i v
  · rw [he]; exact hQ
  · rw [he]; exact hl
  · rw [he]; exact hu

namespace Deck
variable {D} {z : Fin d} (K : D.Deck z)

def shift (Y : Type) [Fintype Y] (i : Fin d) := 2*Fintype.card Y*i.val

def label (e : E) := shift Y (D.j e) + (K.P (D.j e)).f (B.R e) (D.b e)

noncomputable def arcSum (i : Fin d) (v : Y) :=
  2 * shift Y i + ((K.P i).f v false + (K.P i).f (D.step i v) true)

def nodeSum (i : Fin d) (v : Y) :=
  2 * shift Y i + ((K.P i).f v false + (K.P i).f v true)

omit [DecidableEq Y] in
lemma shift_mono {i j : Fin d} (h : i.val < j.val) :
    shift Y i + 2*Fintype.card Y ≤ shift Y j := by
  unfold shift
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ h

lemma label_strict {e e' : E} (h : (D.j e).val < (D.j e').val) :
    K.label e < K.label e' := by
  have hs := shift_mono (Y := Y) h
  have he := (K.P (D.j e)).range (B.R e) (D.b e)
  have he' := (K.P (D.j e')).range (B.R e') (D.b e')
  unfold label
  omega

lemma label_bij (hd : t = 2*d) :
    Set.BijOn K.label Set.univ (Set.Icc 1 (Fintype.card E)) := by
  apply BAM.bij_labels
  · intro e e' h
    have hj : D.j e = D.j e' := by
      rcases lt_trichotomy (D.j e).val (D.j e').val with hh|hh|hh
      · exact (ne_of_lt (K.label_strict hh) h).elim
      · exact Fin.ext hh
      · exact (ne_of_lt (K.label_strict hh) h.symm).elim
    unfold label at h
    rw [hj] at h
    have hp : (B.R e, D.b e) = (B.R e', D.b e') :=
      (K.P (D.j e')).inj (Nat.add_left_cancel h)
    exact D.nodes.1 (Prod.ext (Prod.mk.inj hp).1 (Prod.ext hj (Prod.mk.inj hp).2))
  · intro e
    have he := (K.P (D.j e)).range (B.R e) (D.b e)
    have hle : shift Y (D.j e) + 2*Fintype.card Y ≤ Fintype.card E := by
      unfold shift
      have hcard := B.card_right
      rw [hd, ← Nat.mul_assoc, Nat.mul_comm (Fintype.card Y) 2] at hcard
      rw [← Nat.mul_succ, hcard]
      exact Nat.mul_le_mul_left _ (D.j e).isLt
    unfold label
    omega

lemma arc_strict {i j : Fin d} (h : i.val < j.val) (v w : Y) :
    K.arcSum i v < K.arcSum j w := by
  have h1 := (K.P i).range v false
  have h2 := (K.P i).range (D.step i v) true
  have h3 := (K.P j).range w false
  have h4 := (K.P j).range (D.step j w) true
  have hs := shift_mono (Y := Y) h
  unfold arcSum
  omega

lemma arc_bound (hz : ∀ i : Fin d, i.val ≤ z.val) (i : Fin d) (v : Y) :
    K.arcSum i v ≤ 2*shift Y z + 3*Fintype.card Y := by
  by_cases he : i = z
  · subst i
    exact Nat.add_le_add_left (K.upper v) _
  · have hi : i.val < z.val := lt_of_le_of_ne (hz i) (fun h => he (Fin.ext h))
    exact (K.arc_strict hi v v).le.trans (Nat.add_le_add_left (K.upper v) _)

lemma arc_equal {i j : Fin d} {v w : Y} (h : K.arcSum i v = K.arcSum j w) :
    i = j ∧ v = w := by
  have he : i = j := by
    rcases lt_trichotomy i.val j.val with h'|h'|h'
    · exact (ne_of_lt (K.arc_strict h' v w) h).elim
    · exact Fin.ext h'
    · exact (ne_of_lt (K.arc_strict h' w v) h.symm).elim
  subst j
  exact ⟨rfl, (K.P i).arc (Nat.add_left_cancel h)⟩

lemma tail_sum (x : X) :
    ∃ e : E, B.L e = x ∧ D.b e = false ∧
      (∑ i with B.L i = x, K.label i) = K.arcSum (D.j e) (B.R e) := by
  obtain ⟨e, he⟩ := D.ends.2 (x,false)
  have hL : B.L e = x := congrArg Prod.fst he
  have hb : D.b e = false := congrArg Prod.snd he
  refine ⟨e,hL,hb,?_⟩
  rw [← hL, B.pair_mate, sum_pair (B.mate_ne _).symm]
  unfold arcSum label
  rw [hb, D.opp hb, D.same _ _ (B.mateL _), D.at_tail hb]
  omega

end Deck
end BAM.Board.Directed

namespace BAM.Board.Directed.Deck
open Finset BAM.Core
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {t d : ℕ}
    {B : Board X Y E 2 t} {D : B.Directed d} {z : Fin d} (K : D.Deck z)

lemma node_sum (v : Y) : (∑ e with B.R e = v, K.label e) = ∑ i, K.nodeSum i v := by
  calc
    _ = ∑ p : Fin d × Bool, (shift Y p.1 + (K.P p.1).f v p.2) := by
      refine sum_bij (fun e _ => (D.j e, D.b e)) (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro e he e' he' h
        exact D.nodes.1 (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) h)
      · intro p _
        obtain ⟨e, he⟩ := D.nodes.2 (v,p)
        exact ⟨e, mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst he⟩, congrArg Prod.snd he⟩
      · intro e he
        rw [label, (mem_filter.mp he).2]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      rw [Fintype.sum_bool, nodeSum]
      dsimp only
      omega

lemma node_inj : Function.Injective (fun y => ∑ i, K.nodeSum i y) := by
  intro v w h
  dsimp only at h
  have h0 : (∑ i ∈ univ.erase z, K.nodeSum i v) = ∑ i ∈ univ.erase z, K.nodeSum i w := by
    refine sum_congr rfl (fun i hi => ?_)
    have hne := (mem_erase.mp hi).1
    rw [nodeSum, nodeSum, K.flat i hne v, K.flat i hne w]
  rw [← sum_erase_add _ _ (mem_univ z),
    ← sum_erase_add _ (fun i => K.nodeSum i w) (mem_univ z), h0] at h
  have he : K.nodeSum z v = K.nodeSum z w := Nat.add_left_cancel h
  exact K.dist (Nat.add_left_cancel he)

lemma node_bound (i : Fin d) (hi : i ≠ z) (v : Y) :
    2*shift Y z + 3*Fintype.card Y < ∑ j, K.nodeSum j v := by
  have hs := sum_le_sum_of_subset (f := fun j => K.nodeSum j v)
    (subset_univ ({i,z} : Finset (Fin d)))
  rw [sum_pair hi, nodeSum, nodeSum, K.flat i hi v] at hs
  have h := K.lower v
  omega

include K in
lemma solved (hd : t = 2*d) (hz : ∀ i : Fin d, i.val ≤ z.val)
    (i : Fin d) (hi : i ≠ z) : B.Solved := by
  refine ⟨K.label, K.label_bij hd, ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨e, he, hb, hval⟩ := K.tail_sum x
    obtain ⟨e', he', hb', hval'⟩ := K.tail_sum y
    obtain ⟨hj, hr⟩ := K.arc_equal (hval.symm.trans (h.trans hval'))
    have heq := D.nodes.1 (a₁ := e) (a₂ := e')
      (Prod.ext hr (Prod.ext hj (hb.trans hb'.symm)))
    exact he.symm.trans ((congrArg B.L heq).trans he')
  · intro v w h
    exact K.node_inj ((K.node_sum v).symm.trans (h.trans (K.node_sum w)))
  · intro x y
    obtain ⟨e, -, -, he⟩ := K.tail_sum x
    rw [he, K.node_sum]
    exact (K.arc_bound hz _ _).trans_lt (K.node_bound i hi y)

end BAM.Board.Directed.Deck

namespace BAM.Board
open BAM.Core

theorem from_factors {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {t : ℕ}
    (B : Board X Y E 2 t) (ht : 4 ≤ t) (he : Even t)
    (h8 : ∀ π : Equiv.Perm Y, (∀ y, π y ≠ y) → Flat π)
    (h9 : ∀ π : Equiv.Perm Y, (∀ y, π y ≠ y) → DoubleRanks π) :
    B.Solved := by
  obtain ⟨d,hd⟩ := he
  have hd' : t = 2*d := by omega
  obtain ⟨D⟩ := B.directed hd'
  let z : Fin d := ⟨d-1, by omega⟩
  let i : Fin d := ⟨0, by omega⟩
  have hi : i ≠ z := by
    intro h
    have he' : 0 = d-1 := congrArg Fin.val h
    omega
  have hz : ∀ j : Fin d, j.val ≤ z.val := by intro j; change j.val ≤ d-1; omega
  obtain ⟨K⟩ := D.make_deck z (fun j => h8 _ (D.step_ne j))
    (top_of_double (h9 _ (D.step_ne z)))
  exact K.solved hd' hz i hi

end BAM.Board

namespace BAM.Board

theorem even_core_of
    (pairs : ∀ {V : Type} [Fintype V] [DecidableEq V] (π : Equiv.Perm V),
      (∀ v, π v ≠ v) → 3 ≤ Fintype.card V → BAM.Core.Flat π)
    {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {t : ℕ}
    (B : Board X Y E 2 t) (ht : 4 ≤ t) (he : Even t) : B.Solved := by
  rcases B.core_large_or_solved ht with hn|h
  · exact B.from_factors ht he (fun π hp => pairs π hp hn)
      (fun π hp => BAM.Core.double_ranks π hp hn)
  · exact h

end BAM.Board
