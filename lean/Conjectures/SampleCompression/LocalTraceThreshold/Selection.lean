import Mathlib
import Conjectures.SampleCompression.LocalTraceThreshold.Signs
import Conjectures.SampleCompression.LocalTraceThreshold.Descent

namespace PairMarks

open Finset
open scoped Classical

variable {R L : Type} {A B C : Set R} {U : Set (Set R)} {ρ : R}

def SparseAt (M : Set (Set R)) : Prop :=
  ∀ A ∈ M, ∀ B ∈ M, ∀ C ∈ M, ∀ T ∈ M,
    Seven A B C → Edge T A → Edge T B → Edge T C → False

/-- These are precisely the geometric hypotheses needed by the selector.
They are required only on the support antichain of the current sample. -/
def Selectable (M : Set (Set R)) : Prop :=
  (∃ A ∈ M, ∃ B ∈ M, Edge A B) →
    ∃ A B, Candidate M A B ∧ ∀ C ∈ M, ¬ Seven A B C

theorem SparseAt.select (fin : U.Finite)
    (h : SparseAt (Small U)) : Selectable (Small U) :=
  fun edge => select_isolated (small_finite fin) small_anti edge h

/-- Each triple of observations has a witness. Repetition is allowed, so
the same hypothesis also covers one- and two-point restrictions. -/
def MeetsThree (U : Set (Set R)) : Prop :=
  ∀ A ∈ U, ∀ B ∈ U, ∀ C ∈ U, ∃ r, r ∈ A ∧ r ∈ B ∧ r ∈ C

theorem MeetsThree.pair (h : MeetsThree U) (a : A ∈ U) (b : B ∈ U) :
    ∃ r, r ∈ A ∧ r ∈ B := by
  obtain ⟨r, ra, rb, _⟩ := h _ a _ b _ b
  exact ⟨r, ra, rb⟩

theorem MeetsThree.of_row (h : ∀ A ∈ U, ρ ∈ A) : MeetsThree U :=
  fun A a B b C c => ⟨ρ, h A a, h B b, h C c⟩

theorem no_edge_demand (fin : U.Finite) (common : MeetsThree U)
    (none : ¬ ∃ A ∈ Small U, ∃ B ∈ Small U, Edge A B)
    (a : A ∈ Small U) (b : B ∈ Small U) (ne : A ≠ B) (c : C ∈ U) :
    Demand A B C := by
  have ab : ¬ A ⊆ B := fun h => ne (small_anti _ a _ b h)
  have ba : ¬ B ⊆ A := fun h => ne.symm (small_anti _ b _ a h)
  have no : ¬ Edge A B := fun h => none ⟨A,a,B,b,h⟩
  unfold Demand
  rw [ite_eq_right ab,ite_eq_right ba,ite_eq_right no]
  refine ⟨common.pair a.1 c,?_⟩
  obtain ⟨D,d,sub⟩ := small_below fin c
  by_cases eq : A = D
  · exact Or.inl (eq.symm ▸ sub)
  right
  intro r nr
  exact sub (Classical.byContradiction fun nd => none ⟨A,a,D,d,eq,r,nr,nd⟩)

theorem candidate_serves (fin : U.Finite) (common : MeetsThree U)
    (key : Candidate (Small U) A B) (ok : ∀ D ∈ Small U, ¬ Seven A B D)
    (c : C ∈ U) : Serves A B C := by
  obtain ⟨D,d,sub⟩ := small_below fin c
  have a := key.1
  have b := key.2.1
  have e := key.2.2.1
  have ab : ¬ A ⊆ B := fun h => e.1 (small_anti _ a _ b h)
  have ba : ¬ B ⊆ A := fun h => e.1.symm (small_anti _ b _ a h)
  have s : Safe A B D := ⟨key.possible d (common _ a.1 _ b.1 _ d.1),ok D d⟩
  exact Serves.regular ab ba e (s.up sub)

/-- The sample may contain repeated supports or points forced by the
others. Every output implication is still witnessed by the same pair. -/
theorem select_pair (S : Finset L) (F : L → Set R) (size : 2 ≤ S.card)
    (common : MeetsThree (F '' (S : Set L)))
    (can : Selectable (Small (F '' (S : Set L)))) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∀ z ∈ S, Serves (F x) (F y) (F z) := by
  let U := F '' (S : Set L)
  have finite : U.Finite := S.finite_toSet.image F
  rcases small_pair S F size with ⟨x,hx,y,hy,ne,least⟩ | ⟨A,a,B,b,ne⟩
  · exact ⟨x,hx,y,hy,ne,fun z hz => Serves.least (least _ hy) (least z hz)⟩
  by_cases edge : ∃ P ∈ Small U, ∃ Q ∈ Small U, Edge P Q
  · obtain ⟨P,Q,key,ok⟩ := can edge
    obtain ⟨x,hx,rfl⟩ := key.1.1
    obtain ⟨y,hy,rfl⟩ := key.2.1.1
    exact ⟨x,hx,y,hy,fun e => key.2.2.1.1 (congrArg F e),
      fun z hz => candidate_serves finite common key ok ⟨z,hz,rfl⟩⟩
  obtain ⟨x,hx,rfl⟩ := a.1
  obtain ⟨y,hy,rfl⟩ := b.1
  refine ⟨x,hx,y,hy,fun e => ne (congrArg F e),?_⟩
  intro z hz
  exact ⟨no_edge_demand finite common edge a b ne ⟨z,hz,rfl⟩,
    no_edge_demand finite common edge b a ne.symm ⟨z,hz,rfl⟩⟩

end PairMarks

namespace PairMarks

open Finset
open scoped Classical

variable {X : Type} {H : Set (X → Bool)}

/-- The decoder receives only the two observed literals. It cannot see
a sample, its realizing row, or a rule for choosing between components. -/
noncomputable def table (H : Set (X → Bool)) (T : Finset (X × Bool)) (z : X) : Bool :=
  decide (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ Demand (supp H x) (supp H y) (supp H (z,true)))

theorem read_pair (vc : DimensionTwo H) {x y : X × Bool} {ρ : H}
    (rx : ρ ∈ supp H x) (ry : ρ ∈ supp H y) (ne : x ≠ y) (z : X) (b : Bool)
    (s : Serves (supp H x) (supp H y) (supp H (z,b))) :
    table H {x,y} z = b := by
  unfold table
  cases b
  · apply decide_eq_false
    rw [supp_compl] at s
    rintro ⟨u,hu,v,hv,d,h⟩
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact d rfl
    · exact exclusive rx ry (no_cube vc _ _ (z,true)) h s.1
    · exact exclusive ry rx (no_cube vc _ _ (z,true)) h s.2
    · exact d rfl
  · exact decide_eq_true ⟨x,by simp,y,by simp,ne,s.1⟩

/-- Only an inclusion antichain inside one sample at a time needs
a good minimum. The same table is used on all samples. -/
theorem decode_three (vc : DimensionTwo H) (S : Finset (X × Bool))
    (common : MeetsThree (supp H '' (S : Set (X × Bool)))) (size : 2 ≤ S.card)
    (can : Selectable (Small (supp H '' (S : Set (X × Bool))))) :
    ∃ T ∈ S.powersetCard 2, ∀ z b, (z,b) ∈ S → table H T z = b := by
  obtain ⟨x,hx,y,hy,ne,serve⟩ := select_pair S _ size common can
  refine ⟨{x,y},mem_powersetCard.mpr ⟨?_,by simp [ne]⟩,?_⟩
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  · obtain ⟨ρ, rx, ry⟩ := common.pair (A := supp H x) (B := supp H y)
      ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact fun z b hz => read_pair vc rx ry ne z b (serve _ hz)

theorem decode (vc : DimensionTwo H) (S : Finset (X × Bool)) (ρ : H)
    (fits : ∀ x ∈ S, ρ ∈ supp H x) (size : 2 ≤ S.card)
    (can : Selectable (Small (supp H '' (S : Set (X × Bool))))) :
    ∃ T ∈ S.powersetCard 2, ∀ z b, (z,b) ∈ S → table H T z = b := by
  apply decode_three vc S _ size can
  apply MeetsThree.of_row (ρ := ρ)
  rintro _ ⟨x,hx,rfl⟩
  exact fits x hx

/-- Only subcollections of at most three entries of the input must be
consistent. No word realizing the full sample is supplied or assumed. -/
def ThreeLocal (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∃ h ∈ H, h x.1 = x.2 ∧ h y.1 = y.2 ∧ h z.1 = z.2

theorem ThreeLocal.meets {S : Finset (X × Bool)} (h : ThreeLocal H S) :
    MeetsThree (supp H '' (S : Set (X × Bool))) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  obtain ⟨g,hg,gx,gy,gz⟩ := h x hx y hy z hz
  exact ⟨⟨g,hg⟩,gx,gy,gz⟩

def LocalPairScheme (H : Set (X → Bool)) : Prop :=
  ∃ f : Finset (X × Bool) → X → Bool, ∀ S : Finset (X × Bool),
    ThreeLocal H S → 2 ≤ S.card →
    ∃ T ∈ S.powersetCard 2, ∀ z b, (z,b) ∈ S → f T z = b

def PairScheme (H : Set (X → Bool)) : Prop :=
  ∃ f : Finset (X × Bool) → X → Bool, ∀ S : Finset (X × Bool),
    (∃ h ∈ H, ∀ z b, (z,b) ∈ S → h z = b) → 2 ≤ S.card →
    ∃ T ∈ S.powersetCard 2, ∀ z b, (z,b) ∈ S → f T z = b

theorem LocalPairScheme.global (localScheme : LocalPairScheme H) : PairScheme H := by
  obtain ⟨f, dec⟩ := localScheme
  refine ⟨f, ?_⟩
  rintro S ⟨h, hh, hs⟩
  exact dec S fun x hx y hy z hz => ⟨h, hh, hs _ _ hx, hs _ _ hy, hs _ _ hz⟩

theorem scheme_of_selectable (vc : DimensionTwo H)
    (can : ∀ S : Finset (X × Bool), ∀ ρ : H, (∀ x ∈ S, ρ ∈ supp H x) →
      Selectable (Small (supp H '' (S : Set (X × Bool))))) : PairScheme H := by
  refine ⟨table H,?_⟩
  rintro S ⟨h,hh,hs⟩ size
  let ρ : H := ⟨h,hh⟩
  have fits : ∀ x ∈ S, ρ ∈ supp H x := fun x hx => hs x.1 x.2 hx
  exact decode vc S ρ fits size (can S ρ fits)

end PairMarks

namespace PairMarks

open Finset
open scoped Classical

variable {X : Type} {H : Set (X → Bool)}

def Adj (H : Set (X → Bool)) (i j : X) : Prop :=
  ∀ a b : Bool, ∃ g ∈ H, g i = a ∧ g j = b

def Four (H : Set (X → Bool)) (i j k l : X) : Prop :=
  Adj H i j ∧ Adj H i k ∧ Adj H j k ∧ Adj H l i ∧ Adj H l j ∧ Adj H l k

/-- The required obstruction is local to a K4 with a nearly shattered
face. The signs on that face are oriented by its one missing pattern. -/
def Obstruction (H : Set (X → Bool)) : Prop :=
  ∃ x y z w : X × Bool, Four H x.1 y.1 z.1 w.1 ∧
    Seven (supp H x) (supp H y) (supp H z) ∧
    ∃ r, r ∈ supp H x ∧ r ∈ supp H y ∧ r ∈ supp H z ∧ r ∈ supp H w

theorem Seven.edges {R : Type} {A B C : Set R} (h : Seven A B C) :
    Edge A B ∧ Edge A C ∧ Edge B C := by
  obtain ⟨r,na,nb,nc⟩ := h.1.row000
  obtain ⟨u,au,bu,cu⟩ := h.1.row100
  obtain ⟨v,_,bv,cv⟩ := h.1.row010
  exact ⟨⟨fun eq => bu (eq ▸ au),r,na,nb⟩,
    ⟨fun eq => cu (eq ▸ au),r,na,nc⟩,fun eq => cv (eq ▸ bv),r,nb,nc⟩

theorem local_of_no_obstruction (vc : DimensionTwo H) (ok : ¬ Obstruction H) :
    LocalPairScheme H := by
  refine ⟨table H, ?_⟩
  intro S fits size
  let U := supp H '' (S : Set (X × Bool))
  have common : MeetsThree U := fits.meets
  apply decode_three vc S common size
  apply SparseAt.select (S.finite_toSet.image (supp H))
  intro A a B b C c D d seven da db dc
  have adj {x y : X × Bool} (p : supp H x ∈ Small U) (q : supp H y ∈ Small U)
      (e : Edge (supp H x) (supp H y)) : Adj H x.1 y.1 :=
    shatters_pair e (fun sub => e.1 (small_anti _ p _ q sub))
      (fun sub => e.1.symm (small_anti _ q _ p sub))
      (common.pair p.1 q.1)
  obtain ⟨x,hx,rfl⟩ := a.1
  obtain ⟨y,hy,rfl⟩ := b.1
  obtain ⟨z,hz,rfl⟩ := c.1
  obtain ⟨w,hw,rfl⟩ := d.1
  obtain ⟨ab,ac,bc⟩ := seven.edges
  obtain ⟨ρ, rx, ry, rz⟩ := seven.2.2
  have clique : Four H x.1 y.1 z.1 w.1 :=
    ⟨adj a b ab,adj a c ac,adj b c bc,adj (x := w) d a da,adj (x := w) d b db,adj (x := w) d c dc⟩
  -- The fourth sign need not be the observed one.
  exact ok ⟨x,y,z,(w.1,ρ.val w.1),clique,seven,ρ,rx,ry,rz,rfl⟩

theorem scheme_of_no_obstruction (vc : DimensionTwo H) (ok : ¬ Obstruction H) :
    PairScheme H := (local_of_no_obstruction vc ok).global

theorem local_of_no_four (vc : DimensionTwo H)
    (sparse : ∀ i j k l, ¬ Four H i j k l) : LocalPairScheme H := by
  apply local_of_no_obstruction vc
  rintro ⟨x,y,z,w,h,_⟩
  exact sparse _ _ _ _ h

theorem scheme_of_no_four (vc : DimensionTwo H)
    (sparse : ∀ i j k l, ¬ Four H i j k l) : PairScheme H :=
  (local_of_no_four vc sparse).global

end PairMarks
