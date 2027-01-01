import Mathlib
import Conjectures.SampleCompression.LocalTraceThreshold.Selection

namespace PairMarks

open Finset
open scoped Classical

variable {R S X : Type} {A B C : Set R} {f : S → R}

private theorem back {P : R → Prop} (onto : Function.Surjective f) :
    (∃ s, P (f s)) ↔ ∃ r, P r := by
  constructor
  · rintro ⟨s, h⟩
    exact ⟨f s, h⟩
  · rintro ⟨r, h⟩
    obtain ⟨s, rfl⟩ := onto r
    exact ⟨s, h⟩

private theorem absent (A B C : Set R) :
    (∀ {r}, r ∉ A → r ∉ B → r ∉ C) ↔ ¬ ∃ r, r ∉ A ∧ r ∉ B ∧ r ∈ C :=
  ⟨fun h ⟨_, a,b,c⟩ => h a b c, fun h _ a b c => h ⟨_,a,b,c⟩⟩

private theorem seven_patterns (A B C : Set R) :
    Seven A B C ↔
      (¬ ∃ r, r ∉ A ∧ r ∉ B ∧ r ∈ C) ∧
      (∃ r, r ∉ A ∧ r ∉ B ∧ r ∉ C) ∧
      (∃ r, r ∉ A ∧ r ∈ B ∧ r ∉ C) ∧
      (∃ r, r ∈ A ∧ r ∉ B ∧ r ∉ C) ∧
      (∃ r, r ∈ A ∧ r ∈ B ∧ r ∉ C) ∧
      (∃ r, r ∉ A ∧ r ∈ B ∧ r ∈ C) ∧
      (∃ r, r ∈ A ∧ r ∉ B ∧ r ∈ C) ∧
      (∃ r, r ∈ A ∧ r ∈ B ∧ r ∈ C) := by
  constructor
  · rintro ⟨t,p,q⟩
    exact ⟨(absent A B C).mp t.opposite, t.row000, t.row010, t.row100, t.row110,
      t.row011, p, q⟩
  · rintro ⟨h,a,b,c,d,e,p,q⟩
    exact ⟨⟨(absent A B C).mpr h,a,b,c,d,e⟩,p,q⟩

/-- Duplicating or removing duplicate rows in a three-column projection
cannot change a demand. -/
theorem demand_pullback (onto : Function.Surjective f) :
    Demand (f ⁻¹' A) (f ⁻¹' B) (f ⁻¹' C) ↔ Demand A B C := by
  have sub (U V : Set R) : (f ⁻¹' U) ⊆ f ⁻¹' V ↔ U ⊆ V := by
    constructor
    · intro h r hr
      obtain ⟨s, rfl⟩ := onto r
      exact h (a := s) hr
    · exact Set.preimage_mono
  have eq : (f ⁻¹' A) = f ⁻¹' B ↔ A = B := by
    exact ⟨fun h => Set.Subset.antisymm ((sub A B).mp h.subset) ((sub B A).mp h.symm.subset),
      fun h => by rw [h]⟩
  have opp (U V : Set R) :
      (∃ s, s ∉ f ⁻¹' U ∧ s ∉ f ⁻¹' V) ↔ ∃ r, r ∉ U ∧ r ∉ V :=
    back (P := fun r => r ∉ U ∧ r ∉ V) onto
  have edge : Edge (f ⁻¹' A) (f ⁻¹' B) ↔ Edge A B := by
    simp only [Edge, ne_eq, eq, opp]
  have test (U V : Set R) :
      Test (f ⁻¹' U) (f ⁻¹' V) (f ⁻¹' C) ↔ Test U V C := by
    simp only [Test, opp, ← Set.preimage_inter, sub]
  have full : (∃ s, s ∈ f ⁻¹' A ∧ s ∈ f ⁻¹' B ∧ s ∈ f ⁻¹' C) ↔
      ∃ r, r ∈ A ∧ r ∈ B ∧ r ∈ C := back (P := fun r => r ∈ A ∧ r ∈ B ∧ r ∈ C) onto
  have someAC : (∃ s, s ∈ f ⁻¹' A ∧ s ∈ f ⁻¹' C) ↔ ∃ r, r ∈ A ∧ r ∈ C :=
    back (P := fun r => r ∈ A ∧ r ∈ C) onto
  have seven : Seven (f ⁻¹' A) (f ⁻¹' B) (f ⁻¹' C) ↔ Seven A B C := by
    rw [seven_patterns, seven_patterns]
    exact and_congr (not_congr (back (P := fun r => r ∉ A ∧ r ∉ B ∧ r ∈ C) onto))
      (and_congr (back (P := fun r => r ∉ A ∧ r ∉ B ∧ r ∉ C) onto)
      (and_congr (back (P := fun r => r ∉ A ∧ r ∈ B ∧ r ∉ C) onto)
      (and_congr (back (P := fun r => r ∈ A ∧ r ∉ B ∧ r ∉ C) onto)
      (and_congr (back (P := fun r => r ∈ A ∧ r ∈ B ∧ r ∉ C) onto)
      (and_congr (back (P := fun r => r ∉ A ∧ r ∈ B ∧ r ∈ C) onto)
      (and_congr (back (P := fun r => r ∈ A ∧ r ∉ B ∧ r ∈ C) onto) full))))))
  simp only [Demand, sub, edge, Safe, Possible, full, test, seven, someAC,
    ← Set.preimage_compl]

end PairMarks

namespace PairMarks

open Finset
open scoped Classical

abbrev TraceSet := Set (Bool × Bool × Bool)
abbrev TraceRule := Bool → Bool → TraceSet → Bool

def transpose (T : TraceSet) : TraceSet :=
  {t | (t.2.1,t.1,t.2.2) ∈ T}

def Views {X : Type} (H : Set (X → Bool)) (i j k : X) : TraceSet :=
  {t | ∃ h ∈ H, (h i, h j, h k) = t}

def Anonymous (d : TraceRule) : Prop :=
  ∀ a b T, d a b T = d b a (transpose T)

theorem views_swap {X : Type} (H : Set (X → Bool)) (i j k : X) :
    transpose (Views H i j k) = Views H j i k := by
  ext ⟨a,b,c⟩
  simp only [transpose, Views, Set.mem_ofPred_eq, Prod.mk.injEq]
  exact exists_congr fun _ => and_congr_right fun _ => and_left_comm

/-- The three columns are the two input sites and the site to predict. -/
def query (a b : Bool) (T : TraceSet) : Prop :=
  Demand {r : ↥T | r.val.1 = a} {r : ↥T | r.val.2.1 = b} {r : ↥T | r.val.2.2 = true}

noncomputable def universal (a b : Bool) (T : TraceSet) : Bool :=
  decide (query a b T ∨ query b a (transpose T))

theorem universal_symm : Anonymous universal := by
  intro a b T
  have sw : transpose (transpose T) = T := rfl
  simp only [universal, sw, or_comm]

variable {X : Type} {H : Set (X → Bool)}

theorem query_iff (x y : X × Bool) (z : X) :
    query x.2 y.2 (Views H x.1 y.1 z) ↔
      Demand (supp H x) (supp H y) (supp H (z,true)) := by
  let T := Views H x.1 y.1 z
  let π : ↥H → ↥T := fun h => ⟨(h.val x.1,h.val y.1,h.val z),h.val,h.property,rfl⟩
  have onto : Function.Surjective π := by
    rintro ⟨t,h,hh,rfl⟩
    exact ⟨⟨h,hh⟩,rfl⟩
  exact (demand_pullback (f := π) (A := {r : ↥T | r.val.1 = x.2})
    (B := {r : ↥T | r.val.2.1 = y.2}) (C := {r : ↥T | r.val.2.2 = true}) onto).symm

theorem universal_reads (vc : DimensionTwo H) {x y : X × Bool} {ρ : H}
    (rx : ρ ∈ supp H x) (ry : ρ ∈ supp H y) (z : X) (b : Bool)
    (s : Serves (supp H x) (supp H y) (supp H (z,b))) :
    universal x.2 y.2 (Views H x.1 y.1 z) = b := by
  unfold universal
  cases b
  · apply decide_eq_false
    rw [supp_compl] at s
    rw [views_swap, query_iff x y, query_iff y x]
    rintro (h | h)
    · exact exclusive rx ry (no_cube vc _ _ (z,true)) h s.1
    · exact exclusive ry rx (no_cube vc _ _ (z,true)) h s.2
  · exact decide_eq_true (.inl ((query_iff x y z).mpr s.1))

end PairMarks

namespace PairMarks

open Finset
open scoped Classical

variable {X : Type} {H : Set (X → Bool)}

def Hit (d : TraceRule) (H : Set (X → Bool)) (S : Finset X) (h : X → Bool) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ k ∈ S, d (h i) (h j) (Views H i j k) = h k

/-- Pair plus prediction coordinate, no other information about the class. -/
def UniformlyDecodes (d : TraceRule) (H : Set (X → Bool)) : Prop :=
  ∀ S : Finset X, ∀ h : X → Bool, 2 ≤ S.card →
    (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, (h i, h j, h k) ∈ Views H i j k) → Hit d H S h

theorem universal_of_select (vc : DimensionTwo H)
    (select : ∀ M : Set (Set H), M.Finite → (∀ A ∈ M, ∀ B ∈ M, A ⊆ B → A = B) →
      MeetsThree M → M ⊆ Set.range (supp H) → Selectable M) :
    UniformlyDecodes universal H := by
  intro S h size localFit
  let F : X → Set H := fun i => supp H (i, h i)
  let U : Set (Set H) := F '' (S : Set X)
  have common : MeetsThree U := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ _ ⟨k,hk,rfl⟩
    obtain ⟨r,hr,w⟩ := localFit i hi j hj k hk
    simp only [Prod.mk.injEq] at w
    exact ⟨⟨r,hr⟩,w⟩
  have can : Selectable (Small U) := by
    refine select _ (small_finite (S.finite_toSet.image F)) small_anti
      (fun A a B b C c => common A a.1 B b.1 C c.1) ?_
    intro A a
    obtain ⟨i,_,rfl⟩ := a.1
    exact ⟨(i,h i),rfl⟩
  obtain ⟨i,hi,j,hj,ne,serve⟩ := select_pair S F size common can
  obtain ⟨r,ri,rj⟩ := common.pair (A := F i) (B := F j) ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
  exact ⟨i,hi,j,hj,ne,fun k hk =>
    universal_reads vc (x := (i,h i)) (y := (j,h j)) ri rj k (h k) (serve k hk)⟩

theorem uniform_of_no_obstruction (vc : DimensionTwo H) (ok : ¬ Obstruction H) :
    UniformlyDecodes universal H := by
  apply universal_of_select vc
  intro M finite anti common represented
  refine fun edge => select_isolated finite anti edge ?_
  intro A a B b C c D d seven da db dc
  have adjacent {x y : X × Bool} (p : supp H x ∈ M) (q : supp H y ∈ M)
      (e : Edge (supp H x) (supp H y)) : Adj H x.1 y.1 :=
    shatters_pair e (fun s => e.1 (anti _ p _ q s))
      (fun s => e.1.symm (anti _ q _ p s)) (common.pair p q)
  obtain ⟨x,rfl⟩ := represented a
  obtain ⟨y,rfl⟩ := represented b
  obtain ⟨z,rfl⟩ := represented c
  obtain ⟨w,rfl⟩ := represented d
  obtain ⟨ab, ac, bc⟩ := seven.edges
  have clique : Four H x.1 y.1 z.1 w.1 :=
    ⟨adjacent a b ab, adjacent a c ac, adjacent b c bc,
      adjacent (x := w) d a da, adjacent (x := w) d b db, adjacent (x := w) d c dc⟩
  obtain ⟨r, rx, ry, rz⟩ := seven.2.2
  exact ok ⟨x,y,z,(w.1,r.val w.1),clique,seven,r,rx,ry,rz,rfl⟩

end PairMarks

namespace PairMarks

variable {X : Type} {H : Set (X → Bool)}

/-- Undo the three signs by an involution on the cube. All words except
001 in signed coordinates therefore give seven distinct raw views. -/
theorem Seven.le_ncard_views {x y z : X × Bool}
    (seven : Seven (supp H x) (supp H y) (supp H z)) :
    7 ≤ (Views H x.1 y.1 z.1).ncard := by
  let flip : Bool × Bool × Bool → Bool × Bool × Bool :=
    fun t => (t.1 == x.2, t.2.1 == y.2, t.2.2 == z.2)
  have inv : Function.Involutive flip := by
    have twice : ∀ a b : Bool, ((a == b) == b) = a := by decide
    rintro ⟨a,b,c⟩
    simp only [flip, twice]
  have size : ({(false,false,true)}ᶜ : TraceSet).ncard = 7 := by
    simp [Nat.card_eq_fintype_card]
  rw [← size]
  refine Set.ncard_le_ncard_of_injOn flip ?_ inv.injective.injOn
  rintro ⟨a,b,c⟩ ht
  have row : ∃ r, (r ∈ supp H x ↔ a = true) ∧ (r ∈ supp H y ↔ b = true) ∧
      (r ∈ supp H z ↔ c = true) := by
    cases a <;> cases b <;> cases c
    · simpa using seven.1.row000
    · exact (ht rfl).elim
    · simpa using seven.1.row010
    · simpa using seven.1.row011
    · simpa using seven.1.row100
    · simpa using seven.2.1
    · simpa using seven.1.row110
    · simpa using seven.2.2
  obtain ⟨r,hx,hy,hz⟩ := row
  have read : ∀ u s t : Bool, (u = s ↔ t = true) → u = (t == s) := by decide
  exact ⟨r.val,r.property,Prod.ext (read _ x.2 a hx)
    (Prod.ext (read _ y.2 b hy) (read _ z.2 c hz))⟩

theorem uniform_of_sparse_faces (vc : DimensionTwo H)
    (sparse : ∀ i j k l : X, Four H i j k l → (Views H i j k).ncard ≤ 6) :
    UniformlyDecodes universal H := by
  apply uniform_of_no_obstruction vc
  rintro ⟨x,y,z,w,four,seven,_⟩
  exact (by decide : ¬ (7 : ℕ) ≤ 6) (seven.le_ncard_views.trans (sparse _ _ _ _ four))

end PairMarks
