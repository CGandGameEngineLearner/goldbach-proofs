import Mathlib
import Conjectures.PaperProblems.StrictVectorDomination

/-!
# A uniform gap for vector domination

For the outside-only demand convention see Cicalese, Milanič and
Vaccaro, arXiv:1012.1529. For bounds on two-domination in terms
of minimum degree, see Bujtás and Jaskó, arXiv:1612.08301.
The positive constant here is much smaller than the improvements
known for two-domination when the minimum degree is at least six.

The uniform bound was developed in studying the first-quartile
two-domination conjecture of Written on the Wall II (389a). It
improves a sufficient condition there. The conjecture in full
remains separate. We use the cut and neighborhood lemmas of
StrictVectorDomination. Its strict cardinality bound alone does
not give a uniform gap. The new proof uses disjoint exchanges,
their local obstructions and a second experiment in a cut.
-/

/-!
# Small exchanges across a cut

An exchange gives one unit of saving. We only require the opposite
vertices to retain enough neighbors among the original rows. This
permits counting conflicts between disjoint exchanges later on.
-/

namespace QuotaGap

open Finset QuotaDomination
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {q : V → ℕ}
  {A B X Y R T : Finset V} {v w x y z b : V}

/-- A local improvement using at most four rows. -/
structure Move (G : SimpleGraph V) (q : V → ℕ) (A B R T : Finset V) : Prop where
  rows : R ⊆ A
  cols : T ⊆ B
  size : R.card ≤ 4
  save : T.card < R.card
  cover : ∀ x ∈ R, q x ≤ near G (A \ R) x + near G T x
  stay : ∀ b ∈ B, b ∉ T → q b ≤ near G (A \ R) b

/-- Every possible move intersects the specified set of rows. -/
def Hits (G : SimpleGraph V) (q : V → ℕ) (A B X : Finset V) :=
  ∀ ⦃R T⦄, Move G q A B R T → Disjoint R X → False

variable [Fintype V]

/-- A nested family avoiding small crossing degrees near the hits.
The definition is symmetric in the two shores. -/
structure Screen (G : SimpleGraph V) (q : V → ℕ) (A B : Finset V)
    (E : ℕ → Finset V) : Prop extends Good G q A B where
  block : Hits G q A B (E 0)
  reverse : Hits G q B A (E 0)
  inc : Monotone E
  protect : ∀ i, ∀ x ∈ A, x ∉ E (i+1) → ∀ b ∈ B, G.Adj x b →
    near G A b ≤ q b + (i+1) → b ∉ E i
  otherSide : ∀ i, ∀ b ∈ B, b ∉ E (i+1) → ∀ x ∈ A, G.Adj b x →
    near G B x ≤ q x + (i+1) → x ∉ E i

variable {E : ℕ → Finset V}

theorem Screen.flip (s : Screen G q A B E) : Screen G q B A E :=
  ⟨s.toGood.flip,s.reverse,s.block,s.inc,s.otherSide,s.protect⟩

theorem Screen.rest (s : Screen G q A B E) {i j : ℕ}
    (h : x ∉ E i) (le : j ≤ i) : x ∉ E j := fun m => h (s.inc le m)

def crossAt (A B : Finset V) (v : V) := if v ∈ A then B else A

def zone (G : SimpleGraph V) (q : V → ℕ) (A B X : Finset V) : ℕ → Finset V
  | 0 => X
  | i+1 => X ∪ ((zone G q A B X i).filter fun x =>
      near G (crossAt A B x) x ≤ q x + (i+1)).biUnion fun x =>
        (crossAt A B x).filter (G.Adj x)

omit [Fintype V] in
theorem zone_mono (G : SimpleGraph V) (q : V → ℕ) (A B X : Finset V) :
    Monotone (zone G q A B X) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero =>
    rw [zone,zone]
    exact subset_union_left
  | succ i ih =>
    intro v hv
    rw [zone] at hv ⊢
    rcases mem_union.mp hv with h|h
    · exact mem_union_left _ h
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp h
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,
      mem_filter.mpr ⟨ih a, by omega⟩,hv⟩)

theorem zone_card (g : Good G q A B) (X : Finset V) (i : ℕ) :
    (zone G q A B X (i+1)).card ≤
      X.card + (zone G q A B X i).card * (i + 3) := by
  rw [zone]
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  have ht : ∀ x ∈ (zone G q A B X i).filter (fun x =>
      near G (crossAt A B x) x ≤ q x + (i+1)),
      ((crossAt A B x).filter (G.Adj x)).card ≤ i+3 := by
    intro x hx
    change near G (crossAt A B x) x ≤ i+3
    have := (mem_filter.mp hx).2
    have := g.two x
    omega
  apply (sum_le_card_nsmul _ _ _ ht).trans
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_filter_le ..)

theorem zone_small (g : Good G q A B) (X : Finset V) :
    (zone G q A B X 2).card ≤ 17 * X.card := by
  have a := zone_card g X 0
  have b := zone_card g X 1
  change (zone G q A B X 1).card ≤ X.card + X.card * 3 at a
  norm_num at b
  omega

theorem guarded (g : Good G q A B) (a : Hits G q A B X) (b : Hits G q B A X) :
    Screen G q A B (zone G q A B X) := by
  refine ⟨g,a,b,zone_mono ..,?_,?_⟩
  · intro i x xa clean y yb adj low ey
    have h : crossAt A B y = A := by simp [crossAt,disjoint_right.mp g.dis yb]
    apply clean
    rw [zone]
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨ey,by rw [h]; exact low⟩,
      mem_filter.mpr ⟨by rw [h]; exact xa,adj.symm⟩⟩)
  · intro i y yb clean x xa adj low ex
    have h : crossAt A B x = B := by simp [crossAt,xa]
    apply clean
    rw [zone]
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨ex,by rw [h]; exact low⟩,
      mem_filter.mpr ⟨by rw [h]; exact yb,adj.symm⟩⟩)

/-- Exactly one new neighbor needed if all old same-side neighbors stay. -/
def support (G : SimpleGraph V) (q : V → ℕ) (A : Finset V) (x : V) :=
  near G A x + 1 = q x

omit [Fintype V] in
theorem two_near (a : y ∈ T) (b : z ∈ T) (ne : y ≠ z) (p : G.Adj x y) (r : G.Adj x z) :
    2 ≤ near G T x := by
  have h : ({y,z} : Finset V) ⊆ T := by simp [insert_subset_iff,a,b]
  apply le_trans _ (near_sub G h x)
  rw [near_pair G ne]
  simp [p,r]

theorem Screen.free (s : Screen G q A B E) (xa : x ∈ A)
    (cheap : q x ≤ near G A x) : x ∈ E 0 := by
  by_contra miss
  apply s.block (R := {x}) (T := ∅) _ (by simpa)
  refine ⟨singleton_subset_iff.mpr xa,empty_subset _,by simp,by simp,?_,?_⟩
  · intro v hv
    obtain rfl := mem_singleton.mp hv
    have h := near_diff G (singleton_subset_iff.mpr xa) v
    have hh : near G {v} v = 0 := by simp [near]
    omega
  intro b hb _
  have u := near_diff G (singleton_subset_iff.mpr xa) b
  have w := near_le G {x} b
  rw [card_singleton] at w
  have := s.right _ hb
  omega

theorem Screen.classify (s : Screen G q A B E) {i : ℕ} (xa : x ∈ A) (clean : x ∉ E i) :
    0 < q x ∧ q x ≤ 2 ∧ near G A x < q x ∧
    q x + 2 ≤ near G B x ∧ (near G B x ≤ q x + 2 → support G q A x) ∧
    (¬support G q A x → q x = 2 ∧ near G A x = 0 ∧ 5 ≤ near G B x) := by
  have hn : near G A x < q x :=
    lt_of_not_ge fun h => s.rest clean (Nat.zero_le _) (s.free xa h)
  have := s.left _ xa
  have := s.two x
  unfold support
  omega

/-- No exterior demand can be lost at a column meeting at most two safe rows. -/
theorem Screen.safe (s : Screen G q A B E) (ra : R ⊆ A)
    (clean : ∀ x ∈ R, x ∉ E 1) (bb : b ∈ B) (few : near G R b ≤ 2) :
    q b ≤ near G (A \ R) b := by
  have diff := near_diff G ra b
  have good := s.right b bb
  by_contra! bad
  obtain ⟨x,hx,adj⟩ := near_pos.mp (show 0 < near G R b by omega)
  have e := s.protect 0 _ (ra hx) (clean _ hx) b bb adj.symm (by omega)
  have := s.flip.classify bb e
  omega

theorem Screen.mates (s : Screen G q A B E)
    (xa : x ∈ A) (ya : y ∈ A) (cx : x ∉ E 1) (cy : y ∉ E 1)
    (sx : support G q A x) (sy : support G q A y) (ne : x ≠ y)
    (bb : b ∈ B) (bx : G.Adj b x) (byy : G.Adj b y) : G.Adj x y := by
  by_contra h
  have ra : ({x,y} : Finset V) ⊆ A := by simp [insert_subset_iff,xa,ya]
  have cl : ∀ z ∈ ({x,y} : Finset V), z ∉ E 1 := by simp [cx,cy]
  apply s.block (R := {x,y}) (T := {b}) _
    (disjoint_left.mpr fun z hz => s.rest (cl z hz) (Nat.zero_le _))
  refine ⟨ra,singleton_subset_iff.mpr bb,by simp [ne],by simp [ne],?_,?_⟩
  · intro z hz
    have diff := near_diff G ra z
    have no : ¬ G.Adj y x := fun a => h a.symm
    have u : near G {x,y} z = 0 := by
      rw [near_pair G ne]
      rcases mem_insert.mp hz with rfl | h'
      · simp [h]
      · obtain rfl := mem_singleton.mp h'
        simp [no]
    have add : 0 < near G {b} z := by
      apply near_pos.mpr
      refine ⟨b,mem_singleton_self _,?_⟩
      rcases mem_insert.mp hz with i | i
      · exact i ▸ bx.symm
      rw [mem_singleton.mp i]
      exact byy.symm
    have k : support G q A z :=
      (show ∀ w ∈ ({x,y} : Finset V), support G q A w by simp [sx,sy]) z hz
    unfold support at k
    omega
  · intro v vb _
    exact s.safe ra cl vb ((near_le ..).trans card_le_two)

theorem Screen.two_supports (s : Screen G q A B E) (bb : b ∈ B)
    (xa : ∀ x ∈ R, x ∈ A) (cl : ∀ x ∈ R, x ∉ E 1) (nb : ∀ x ∈ R, G.Adj b x)
    (sp : ∀ x ∈ R, support G q A x) : R.card ≤ 2 := by
  by_contra! big
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp big
  have m := s.mates (xa x hx) (xa y hy) (cl x hx) (cl y hy) (sp x hx) (sp y hy)
    xy bb (nb x hx) (nb y hy)
  have n := s.mates (xa x hx) (xa z hz) (cl x hx) (cl z hz) (sp x hx) (sp z hz)
    xz bb (nb x hx) (nb z hz)
  have := two_near (xa y hy) (xa z hz) yz m n
  have a := sp x hx
  have := s.two x
  unfold support at a
  omega

/-- A column that must be paid for when deleting the rows of R. -/
def need (G : SimpleGraph V) (q : V → ℕ) (A B R : Finset V) :=
  B.filter fun y => near G (A \ R) y < q y

omit [Fintype V] in
theorem need_iff :
    b ∈ need G q A B R ↔ b ∈ B ∧ near G (A \ R) b < q b := by
  simp [need]

/-- If all dropped rows receive two new neighbors, some exterior column
has to fail. -/
theorem Screen.fail (s : Screen G q A B E) (ra : R ⊆ A)
    (cl : ∀ x ∈ R, x ∉ E 2) (tb : T ⊆ B)
    (small : R.card ≤ 4) (profit : T.card < R.card)
    (cover : ∀ x ∈ R, 2 ≤ near G T x) : ¬ need G q A B R ⊆ T := by
  intro h
  apply s.block (R := R) (T := T) _
    (disjoint_left.mpr fun x hx => s.rest (cl x hx) (Nat.zero_le _))
  refine ⟨ra,tb,small,profit,?_,?_⟩
  · intro x hx
    exact ((s.two x).trans (cover x hx)).trans (Nat.le_add_left ..)
  · intro b bb out
    exact le_of_not_gt fun bad => out (h (need_iff.mpr ⟨bb,bad⟩))

theorem Screen.contacts (s : Screen G q A B E) (ra : R ⊆ A)
    (cl : ∀ x ∈ R, x ∉ E 2) (bad : b ∈ need G q A B R) :
    3 ≤ near G R b ∧ (near G R b ≤ 3 → b ∉ E 1 ∧ support G q B b) := by
  obtain ⟨bb,bad⟩ := need_iff.mp bad
  have c : 3 ≤ near G R b := by
    by_contra! h
    exact bad.not_ge (s.safe ra (fun x hx => s.rest (cl x hx) (by decide)) bb (by omega))
  refine ⟨c,fun h => ?_⟩
  have := near_diff G ra b
  obtain ⟨x,hx,adj⟩ := near_pos.mp (show 0 < near G R b by omega)
  have e := s.protect 1 _ (ra hx) (cl x hx) b bb adj.symm (by omega)
  exact ⟨e,(s.flip.classify bb e).2.2.2.2.1 (by omega)⟩

omit [Fintype V] in
theorem near_full (G : SimpleGraph V) (R : Finset V) (b : V) :
    near G R b = R.card ↔ ∀ x ∈ R, G.Adj b x := card_filter_eq_iff

/-- Three safe rows have at most one common column, in either orientation. -/
theorem Screen.no_three (s : Screen G q A B E)
    (ra : R ⊆ A) (cl : ∀ x ∈ R, x ∉ E 2) (size : R.card = 3)
    (yb : y ∈ B) (zb : z ∈ B) (p : ∀ x ∈ R, G.Adj y x)
    (r : ∀ x ∈ R, G.Adj z x) : y = z := by
  by_contra ne
  let U := B.filter fun b => ∀ x ∈ R, G.Adj b x
  have hu : 2 ≤ U.card := one_lt_card.mpr ⟨y,mem_filter.mpr ⟨yb,p⟩,
    z,mem_filter.mpr ⟨zb,r⟩,ne⟩
  have top : ∀ b ∈ need G q A B R, near G R b ≤ 3 := fun b _ =>
    (near_le G R b).trans size.le
  have sub : need G q A B R ⊆ U := by
    intro b hb
    have h := (s.contacts ra cl hb).1
    have j := top b hb
    exact mem_filter.mpr ⟨(need_iff.mp hb).1,(near_full G R b).mp (by omega)⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < R.card by omega)
  have bound : (need G q A B R).card ≤ 2 :=
    s.flip.two_supports (ra hv) (fun _ hb => (need_iff.mp hb).1)
      (fun b hb => ((s.contacts ra cl hb).2 (top b hb)).1)
      (fun b hb => ((mem_filter.mp (sub hb)).2 v hv).symm)
      (fun b hb => ((s.contacts ra cl hb).2 (top b hb)).2)
  obtain ⟨T,small,big,e⟩ := exists_subsuperset_card_eq sub bound hu
  apply s.fail ra cl (T := T) (big.trans (filter_subset ..)) (by omega) (by omega) _ small
  intro x hx
  have h : near G T x = T.card :=
    (near_full G T x).mpr fun b hb => ((mem_filter.mp (big hb)).2 x hx).symm
  omega

theorem Screen.common_le (s : Screen G q A B E)
    (ra : R ⊆ A) (cl : ∀ x ∈ R, x ∉ E 2)
    (yb : y ∈ B) (zb : z ∈ B) (ne : y ≠ z)
    (py : ∀ x ∈ R, G.Adj y x) (pz : ∀ x ∈ R, G.Adj z x) : R.card ≤ 2 := by
  by_contra! h
  obtain ⟨S,sr,size⟩ := exists_subset_card_eq (show 3 ≤ R.card by omega)
  exact ne (s.no_three (sr.trans ra) (fun x hx => cl x (sr hx)) size yb zb
    (fun x hx => py x (sr hx)) (fun x hx => pz x (sr hx)))

theorem Screen.other_small (s : Screen G q A B E)
    (ra : R ⊆ A) (cl : ∀ x ∈ R, x ∉ E 2)
    (yb : y ∈ B) (zb : z ∈ B) (ne : y ≠ z)
    (py : ∀ x ∈ R, G.Adj y x) : near G R z ≤ 2 := by
  exact s.common_le ((filter_subset (G.Adj z) R).trans ra)
    (fun x hx => cl x (mem_filter.mp hx).1) yb zb ne
    (fun x hx => py x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)

theorem Screen.miss_one (s : Screen G q A B E) (ra : R ⊆ A) (cl : ∀ x ∈ R, x ∉ E 2)
    (size : R.card = 4) (tb : T ⊆ B) (high : ∀ b ∈ T, 3 ≤ near G R b) (hx : x ∈ R) :
    T.card ≤ near G T x + 1 := by
  have step (b : V) (hb : b ∈ T) (ha : ¬G.Adj x b) : ∀ v ∈ R.erase x, G.Adj b v := by
    have m := near_erase G hx b
    have hn : ¬ G.Adj b x := fun t => ha t.symm
    simp only [hn,ite_false] at m
    have u := high b hb
    have := near_le G (R.erase x) b
    rw [card_erase_of_mem hx] at this
    apply (near_full G _ _).mp
    rw [card_erase_of_mem hx]
    omega
  have le : (T.filter fun b => ¬G.Adj x b).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨yt,ny⟩ := mem_filter.mp hy
    obtain ⟨zt,nz⟩ := mem_filter.mp hz
    exact s.no_three ((erase_subset x R).trans ra) (fun v h => cl v ((erase_subset ..) h))
      (by rw [card_erase_of_mem hx]; omega) (tb yt) (tb zt) (step y yt ny) (step z zt nz)
  unfold near
  have := card_filter_add_card_filter_not (s := T) (G.Adj x)
  omega

/-- On four clean rows at most two columns can touch three or more.
This includes the configuration with one different omitted row per column. -/
theorem Screen.four (s : Screen G q A B E)
    (ra : R ⊆ A) (cl : ∀ x ∈ R, x ∉ E 2) (size : R.card = 4) :
    (B.filter fun b => 3 ≤ near G R b).card ≤ 2 := by
  let U := B.filter fun b => 3 ≤ near G R b
  have ub : U ⊆ B := filter_subset ..
  have nt : need G q A B R ⊆ U :=
    fun _ h => mem_filter.mpr ⟨(need_iff.mp h).1,(s.contacts ra cl h).1⟩
  have nb := nt.trans ub
  have high : ∀ b ∈ U, 3 ≤ near G R b := fun _ h => (mem_filter.mp h).2
  by_contra! many
  have hu : 3 ≤ U.card := many
  have lim : ∀ b ∈ U, near G R b ≤ 3 := by
    intro b hb
    by_contra! exceed
    have py := (near_full G R b).mp (show near G R b = R.card from
      le_antisymm (near_le ..) (by omega))
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (U.erase b).card by
      rw [card_erase_of_mem hb]; omega)
    obtain ⟨ne,zu⟩ := mem_erase.mp hz
    exact (high z zu).not_gt (Nat.lt_succ_of_le (s.other_small ra cl (ub hb) (ub zu) ne.symm py))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by omega)
  have safe : ∀ b ∈ need G q A B R, b ∉ E 1 ∧ support G q B b :=
    fun b hb => (s.contacts ra cl hb).2 (lim b (nt hb))
  have le : (need G q A B R).card ≤ 3 := by
    have h := s.miss_one ra cl size nb (fun b hb => high b (nt hb)) hx
    have t : near G (need G q A B R) x ≤ 2 :=
      s.flip.two_supports (R := (need G q A B R).filter (G.Adj x)) (ra hx)
        (fun _ hb => nb (mem_filter.mp hb).1)
        (fun b hb => (safe b (mem_filter.mp hb).1).1)
        (fun _ hb => (mem_filter.mp hb).2)
        (fun b hb => (safe b (mem_filter.mp hb).1).2)
    omega
  obtain ⟨T,nt',tu,ts⟩ := exists_subsuperset_card_eq nt le hu
  apply s.fail ra cl (tu.trans ub) size.le (by omega) _ nt'
  intro v hv
  have := s.miss_one ra cl size (tu.trans ub) (fun b hb => high b (tu hb)) hv
  omega

end
end QuotaGap

/-!
# Separating the tests at a column

Two ordinary rows at the same column conflict when they share another
ordinary column. Removing one row is always enough to separate the rest.
-/

namespace QuotaGap

open Finset QuotaDomination
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {q : V → ℕ}
  {A B X Y R T : Finset V} {v w x y z b : V}

variable {E : ℕ → Finset V} {c d a f : V}

/-- A row in the ordinary neighborhood of b. -/
def tip (G : SimpleGraph V) (A X : Finset V) (b x : V) :=
  x ∈ A ∧ x ∉ X ∧ G.Adj b x

/-- An extra common column. -/
def common (G : SimpleGraph V) (B X : Finset V) (b x y : V) :=
  ∃ c ∈ B, c ∉ X ∧ c ≠ b ∧ G.Adj c x ∧ G.Adj c y

theorem common.flip (h : common G B X b x y) : common G B X b y x := by
  obtain ⟨c,hc,e,ne,p,r⟩ := h
  exact ⟨c,hc,e,ne,r,p⟩

structure Link (G : SimpleGraph V) (A B X : Finset V) (b x y : V) : Prop where
  one : tip G A X b x
  two : tip G A X b y
  ne : x ≠ y
  extra : common G B X b x y

theorem Link.flip (h : Link G A B X b x y) : Link G A B X b y x :=
  ⟨h.two,h.one,h.ne.symm,h.extra.flip⟩

variable [Fintype V]

theorem Screen.intersect (s : Screen G q A B E) (bb : b ∈ B)
    (h : Link G A B (E 2) b x y) (k : Link G A B (E 2) b v w) :
    x = v ∨ x = w ∨ y = v ∨ y = w := by
  by_contra! none
  obtain ⟨⟨xa,cx,bx⟩,⟨ya,cy,byy⟩,xy,c,cb,_,cn,cp,cr⟩ := h
  obtain ⟨⟨va,cv,bv⟩,⟨wa,cw,bw⟩,vw,d,db,_,dn,dp,dr⟩ := k
  obtain ⟨xv,xw,yv,yw⟩ := none
  let R : Finset V := {x,y,v,w}
  let T : Finset V := {b,c,d}
  have ra : R ⊆ A := by simp [R,insert_subset_iff,xa,ya,va,wa]
  have cl : ∀ z ∈ R, z ∉ E 2 := by simp [R,cx,cy,cv,cw]
  have tb : T ⊆ B := by simp [T,insert_subset_iff,bb,cb,db]
  have sz : R.card = 4 := by simp [R,xy,xv,xw,yv,yw,vw]
  have small : T.card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ card_le_two)
  apply s.fail ra cl tb sz.le (by omega)
  · intro z hz
    simp only [R,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact two_near (by simp [T] : c ∈ T) (by simp [T]) cn cp.symm bx.symm
    · exact two_near (by simp [T] : c ∈ T) (by simp [T]) cn cr.symm byy.symm
    · exact two_near (by simp [T] : d ∈ T) (by simp [T]) dn dp.symm bv.symm
    · exact two_near (by simp [T] : d ∈ T) (by simp [T]) dn dr.symm bw.symm
  intro z hz
  by_cases eq : b = z
  · simp [T,← eq]
  have high := (s.contacts ra cl hz).1
  have all : ∀ a ∈ R, G.Adj b a := by simp [R,bx,byy,bv,bw]
  have := s.other_small ra cl bb (need_iff.mp hz).1 eq all
  omega

omit [Fintype V] in
theorem triple_near {u : V} (p : y ∈ T) (r : z ∈ T) (l : u ∈ T)
    (yz : y ≠ z) (yu : y ≠ u) (zu : z ≠ u)
    (i : G.Adj x y) (j : G.Adj x z) (k : G.Adj x u) : 3 ≤ near G T x := by
  let F : Finset V := {y,z,u}
  have st : F ⊆ T := by simp [F,insert_subset_iff,p,r,l]
  have hc := near_sub G st x
  rw [(near_full G F x).mpr (by simp [F,i,j,k])] at hc
  simpa [F,yz,yu,zu] using hc

theorem Screen.no_triangle (s : Screen G q A B E) (bb : b ∈ B) (clean : b ∉ E 2)
    (h : Link G A B (E 2) b x y) (k : Link G A B (E 2) b y z)
    (m : Link G A B (E 2) b z x) : False := by
  obtain ⟨⟨xa,cx,bx⟩,⟨ya,cy,byy⟩,xy,c,cb,ec,cn,cp,cr⟩ := h
  obtain ⟨_,⟨za,cz,bz⟩,yz,d,db,ed,dn,dp,dr⟩ := k
  obtain ⟨_,_,zx,f,fb,ef,fn',fp,fr⟩ := m
  have no (w : V) (wb : w ∈ B) (wn : w ≠ b) (a : G.Adj w x)
      (a' : G.Adj w y) (a'' : G.Adj w z) : False := by
    apply wn
    apply s.no_three (R := {x,y,z}) _ _ _ wb bb
    · simp [a,a',a'']
    · simp [bx,byy,bz]
    · simp [insert_subset_iff,xa,ya,za]
    · simp [cx,cy,cz]
    · simp [xy,yz,zx.symm]
  have cd : c ≠ d := by rintro rfl; exact no _ cb cn cp cr dr
  have cf : c ≠ f := by rintro rfl; exact no _ cb cn cp cr fp
  have df : d ≠ f := by rintro rfl; exact no _ db dn fr dp dr
  let T : Finset V := {c,d,f,b}
  have tb : T ⊆ B := by simp [T,insert_subset_iff,cb,db,fb,bb]
  have cl : ∀ w ∈ T, w ∉ E 2 := by simp [T,ec,ed,ef,clean]
  have sz : T.card = 4 := by simp [T,cd,cf,cn,df,dn,fn']
  have zlim := s.flip.four tb cl sz
  have sub : ({x,y,z} : Finset V) ⊆ A.filter (fun a => 3 ≤ near G T a) := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_filter]
    refine ⟨⟨xa,?_⟩,⟨ya,?_⟩,za,?_⟩
    · exact triple_near (by simp [T]) (by simp [T]) (by simp [T]) cf cn fn'
        cp.symm fr.symm bx.symm
    · exact triple_near (by simp [T]) (by simp [T]) (by simp [T]) cd cn dn
        cr.symm dp.symm byy.symm
    · exact triple_near (by simp [T]) (by simp [T]) (by simp [T]) df dn fn'
        dr.symm fp.symm bz.symm
  have sz' : ({x,y,z} : Finset V).card = 3 := by simp [xy,yz,zx.symm]
  have := (card_le_card sub).trans zlim
  omega

theorem Screen.star (s : Screen G q A B E) (bb : b ∈ B) (clean : b ∉ E 2)
    (h : Link G A B (E 2) b x y) :
    ∃ v ∈ A, G.Adj b v ∧
      ∀ a d, Link G A B (E 2) b a d → a = v ∨ d = v := by
  by_cases hub : ∀ a d, Link G A B (E 2) b a d → a = x ∨ d = x
  · exact ⟨x,h.one.1,h.one.2.2,hub⟩
  push Not at hub
  obtain ⟨a,d,k,ax,dx⟩ := hub
  obtain ⟨z,zx,yz⟩ : ∃ z, z ≠ x ∧ Link G A B (E 2) b y z := by
    rcases s.intersect bb k h with eq | eq | eq | eq
    · exact (ax eq).elim
    · exact ⟨d,dx,eq ▸ k⟩
    · exact (dx eq).elim
    · exact ⟨a,ax,eq ▸ k.flip⟩
  refine ⟨y,h.two.1,h.two.2.2,fun v w p => ?_⟩
  by_contra! e
  have one := s.intersect bb p h
  have two := s.intersect bb p yz
  have wv : v = x ∧ w = z ∨ v = z ∧ w = x := by grind
  rcases wv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact s.no_triangle bb clean h yz p.flip
  · exact s.no_triangle bb clean h yz p

/-- A specified number of rows can be tested with disjoint auxiliary
column marks. Adjacent supported rows will use opposite coin outcomes. -/
theorem Screen.separate (s : Screen G q A B E) (bb : b ∈ B) (clean : b ∉ E 2)
    (k : ℕ) (enough : k < near G A b) :
    ∃ L ⊆ A.filter (G.Adj b), L.card = k ∧
      ∀ x ∈ L, ∀ y ∈ L, ¬ Link G A B (E 2) b x y := by
  by_cases links : ∃ x y, Link G A B (E 2) b x y
  · obtain ⟨x,y,h⟩ := links
    obtain ⟨v,va,bv,hit⟩ := s.star bb clean h
    have hv := mem_filter.mpr ⟨va,bv⟩
    have sz : k ≤ ((A.filter (G.Adj b)).erase v).card := by
      rw [card_erase_of_mem hv]
      unfold near at enough
      omega
    obtain ⟨L,sub,sz⟩ := exists_subset_card_eq sz
    refine ⟨L,sub.trans (erase_subset ..),sz,?_⟩
    intro u hu w hw z
    exact (hit u w z).elim (mem_erase.mp (sub hu)).1 (mem_erase.mp (sub hw)).1
  obtain ⟨L,sub,sz⟩ := exists_subset_card_eq (show k ≤ (A.filter (G.Adj b)).card
    from enough.le)
  exact ⟨L,sub,sz,fun x _ y _ h => links ⟨x,y,h⟩⟩

/-- Include all ordinary supported neighbors in the row test. -/
theorem Screen.select_positions (s : Screen G q A B E) (xa : x ∈ A)
    (k : ℕ) (small : 2 ≤ k) (enough : k ≤ near G B x) :
    ∃ L ⊆ B.filter (G.Adj x), L.card = k ∧
      ∀ b ∈ B, b ∉ E 2 → G.Adj x b → support G q B b → b ∈ L := by
  let D := (B.filter (G.Adj x)).filter fun b => b ∉ E 2 ∧ support G q B b
  have ds : D.card ≤ 2 := by
    apply s.flip.two_supports xa
    · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
    · exact fun _ h => s.rest (mem_filter.mp h).2.1 (by decide)
    · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
    · exact fun _ h => (mem_filter.mp h).2.2
  obtain ⟨L,dl,sub,sz⟩ := exists_subsuperset_card_eq (show D ⊆ B.filter (G.Adj x)
    from filter_subset ..) (ds.trans small) enough
  exact ⟨L,sub,sz,fun b bb cl a sp => dl (mem_filter.mpr ⟨mem_filter.mpr ⟨bb,a⟩,cl,sp⟩)⟩

end
end QuotaGap

/-!
# Finite trials on independent coordinates

The probability of at most one success is updated one trial at a time.
A separate initial block is allowed to have dependent outcomes.
-/

namespace QuotaGap

open Finset
open scoped Classical BigOperators
noncomputable section

variable {Ω I α V : Type*}

def point (p : Prop) : ℚ := if p then 1 else 0

theorem point_nonneg (p : Prop) : 0 ≤ point p := by
  unfold point
  split <;> norm_num

theorem point_and (a b : Prop) : point (a ∧ b) = point a * point b := by
  by_cases a <;> simp [point, *]

section Mass

variable [Fintype Ω] [Nonempty Ω] {f g : Ω → Prop}

def mass (f : Ω → Prop) : ℚ := 𝔼 w, point (f w)

omit [Nonempty Ω] in
theorem mass_congr (h : ∀ w, f w ↔ g w) : mass f = mass g :=
  congrArg mass (funext fun w => propext (h w))

omit [Nonempty Ω] in
theorem mass_mono (h : ∀ w, f w → g w) : mass f ≤ mass g := by
  apply expect_le_expect
  intro w _
  by_cases p : f w
  · simp [point,p,h w p]
  · simpa [point,p] using point_nonneg (g w)

theorem mass_pos (f : Ω → Prop) : 0 ≤ mass f := by
  rw [← Fintype.expect_const (ι := Ω) (0 : ℚ)]
  exact expect_le_expect fun _ _ => point_nonneg _

theorem mass_top (f : Ω → Prop) : mass f ≤ 1 := by
  rw [← Fintype.expect_const (ι := Ω) (1 : ℚ)]
  apply expect_le_expect
  intro w _
  unfold point
  split <;> norm_num

omit [Nonempty Ω] in
theorem mass_empty (h : ∀ w, ¬ f w) : mass f = 0 := by
  simp [mass,point,h]

theorem mass_all (h : ∀ w, f w) : mass f = 1 := by
  simp [mass,point,h]

theorem mass_not (f : Ω → Prop) : mass (fun w => ¬f w) = 1 - mass f := by
  have j (w) : point (¬f w) = 1 - point (f w) := by by_cases f w <;> simp [point, *]
  simp only [mass,j,expect_sub_distrib,Fintype.expect_const]

omit [Nonempty Ω] in
theorem mass_count (S : Finset V) (f : V → Ω → Prop) :
    (𝔼 w, ((S.filter fun x => f x w).card : ℚ)) = ∑ x ∈ S, mass (f x) := by
  have k (w : Ω) : ((S.filter fun x => f x w).card : ℚ) = ∑ x ∈ S, point (f x w) := by
    simp only [point,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [k,expect_sum_comm,mass]

omit [Nonempty Ω] in
theorem mass_union (S : Finset V) (g : V → Ω → Prop)
    (h : ∀ w, f w → ∃ x ∈ S, g x w) : mass f ≤ ∑ x ∈ S, mass (g x) := by
  rw [← mass_count]
  apply expect_le_expect
  intro w _
  by_cases p : f w
  · obtain ⟨x,hx,ok⟩ := h w p
    have t : 0 < (S.filter fun y => g y w).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,ok⟩⟩
    simp only [point,p,ite_true]
    exact_mod_cast (show 1 ≤ (S.filter fun y => g y w).card from t)
  · simp [point,p]

omit [Nonempty Ω] in
theorem mass_choose (f g l : Ω → Prop) :
    mass (fun w => if f w then g w else l w) =
    mass (fun w => f w ∧ g w) + mass (fun w => ¬ f w ∧ l w) := by
  unfold mass
  rw [← expect_add_distrib]
  apply expect_congr rfl
  intro w _
  by_cases h : f w <;> simp [point,h]

end Mass

/-- Invariance when the coordinates on S are fixed. -/
def Reads (S : Set I) (f : (I → α) → Prop) :=
  ∀ u v : I → α, (∀ i ∈ S, u i = v i) → (f u ↔ f v)

variable {S T : Set I} {f g : (I → α) → Prop}

theorem Reads.neg (h : Reads S f) : Reads S (fun w => ¬f w) :=
  fun u v k => not_congr (h u v k)

theorem Reads.both (h : Reads S f) (j : Reads T g) : Reads (S ∪ T) (fun w => f w ∧ g w) :=
  fun u v k => and_congr (h u v fun i h => k i (Or.inl h)) (j u v fun i h => k i (Or.inr h))

variable [DecidableEq I] [Fintype I] [Fintype α] [Nonempty α]

/-- Swapping coordinates of two independent assignments. -/
theorem independent (h : Reads S f) (k : Reads T g) (d : Disjoint S T) :
    mass (fun w => f w ∧ g w) = mass f * mass g := by
  let paste := fun (u v : I → α) i => if i ∈ S then u i else v i
  let swap := fun p : (I → α) × (I → α) => (paste p.1 p.2,paste p.2 p.1)
  have inv : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> ext i <;> by_cases a : i ∈ S <;> simp [paste,swap,a]
  let e : ((I → α) × (I → α)) ≃ ((I → α) × (I → α)) := ⟨swap,swap,inv,inv⟩
  have t : (𝔼 p : (I → α) × (I → α), point (f p.1 ∧ g p.2)) =
      𝔼 p : (I → α) × (I → α), point (f p.1 ∧ g p.1) := by
    apply expect_equiv e (fun _ => by simp)
    intro p _
    change _ = point (f (paste p.1 p.2) ∧ g (paste p.1 p.2))
    rw [h p.1 (paste p.1 p.2) (fun i hi => by simp [paste,hi]),
        k p.2 (paste p.1 p.2) (fun i hi => by simp [paste,Set.disjoint_right.mp d hi])]
  rw [← univ_product_univ,expect_product' _ _ (fun u v => point (f u ∧ g v)),
    expect_product' _ _ (fun u _ => point (f u ∧ g u))] at t
  simp only [Fintype.expect_const] at t
  rw [← show (𝔼 u, point (f u ∧ g u)) = mass (fun u => f u ∧ g u) from rfl,← t]
  simp only [point_and,← mul_expect,← expect_mul,mass]

theorem coordinate (i : I) (P : α → Prop) :
    mass (fun w : I → α => P (w i)) = mass P := by
  let swap := fun p : (I → α) × α => (Function.update p.1 i p.2,p.1 i)
  have inv : Function.Involutive swap := fun p => by simp [swap]
  let e : ((I → α) × α) ≃ ((I → α) × α) := ⟨swap,swap,inv,inv⟩
  have t : (𝔼 p : (I → α) × α, point (P (p.1 i))) =
      𝔼 p : (I → α) × α, point (P p.2) :=
    expect_equiv e (fun _ => by simp) (fun _ _ => rfl)
  rw [← univ_product_univ,expect_product' _ _ (fun (w : I → α) (_ : α) => point (P (w i))),
    expect_product' _ _ (fun (_ : I → α) (y : α) => point (P y))] at t
  simpa only [mass,Fintype.expect_const] using t

omit [DecidableEq I] [Fintype I] [Fintype α] [Nonempty α] in
theorem simple_coord (i : I) (P : α → Prop) :
    Reads {i} (fun w : I → α => P (w i)) :=
  fun _ _ h => iff_of_eq (congrArg P (h i rfl))

section Trials

variable {P : V → (I → α) → Prop} {R U : Finset V}
    {x : V} {keys : V → Set I}

def low (P : V → Ω → Prop) (R : Finset V) (k : ℕ) (w : Ω) :=
  (R.filter fun x => ¬ P x w).card ≤ k

omit [DecidableEq I] [Fintype I] [Fintype α] [Nonempty α] in
theorem low_iff (P : V → (I → α) → Prop) (R : Finset V) (w : I → α) :
    low P R 0 w ↔ ∀ x ∈ R, P x w := by
  simp [low,card_eq_zero,filter_eq_empty_iff]

omit [DecidableEq I] [Fintype I] [Fintype α] [Nonempty α] in
theorem reads_low (h : ∀ x ∈ R, Reads (keys x) (P x)) (k : ℕ) :
    Reads (⋃ x ∈ R, keys x) (low P R k) := by
  intro u v agree
  have eq : (R.filter fun x => ¬P x u) = R.filter fun x => ¬P x v := by
    apply filter_congr
    intro x hx
    exact not_congr (h x hx u v fun i hi => agree i (Set.mem_iUnion₂.mpr ⟨x,hx,hi⟩))
  unfold low
  rw [eq]

theorem extend (hx : x ∉ R) (a : Reads (keys x) (P x))
    (b : ∀ y ∈ R, Reads (keys y) (P y))
    (d : ∀ y ∈ R, Disjoint (keys x) (keys y)) :
    mass (low P (insert x R) 0) = mass (P x) * mass (low P R 0) ∧
    mass (low P (insert x R) 1) =
      mass (P x) * mass (low P R 1) + (1 - mass (P x)) * mass (low P R 0) := by
  have sep : Disjoint (keys x) (⋃ y ∈ R, keys y) := by
    apply Set.disjoint_left.mpr
    intro i h j
    obtain ⟨y,hy,m⟩ := Set.mem_iUnion₂.mp j
    exact Set.disjoint_left.mp (d y hy) h m
  constructor
  · rw [← independent a (reads_low b 0) sep]
    apply mass_congr
    intro w
    simp only [low_iff,forall_mem_insert]
  · rw [← mass_not,← independent a (reads_low b 1) sep,
        ← independent a.neg (reads_low b 0) sep,← mass_choose]
    apply mass_congr
    intro w
    by_cases h : P x w
    · simp [low,h,filter_insert]
    · simp [low,h,filter_insert,card_insert_of_notMem (show x ∉ (R.filter fun i => ¬P i w) by simp [hx])]

/-- Evolving the probabilities of zero and at most one success.
Here p is the probability of failure on each extra trial. -/
def curve (p z o : ℚ) : ℕ → ℚ × ℚ
  | 0 => (z,o)
  | n+1 => let a := curve p z o n
           (p * a.1,p * a.2 + (1-p) * a.1)

/-- Each trial can have a different private collection of coordinates. -/
theorem identical (P : V → (I → α) → Prop) (keys : V → Set I) (p : ℚ) (R : Finset V)
    (rd : ∀ x ∈ R, Reads (keys x) (P x))
    (sep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (keys x) (keys y))
    (pr : ∀ x ∈ R, mass (P x) = p) :
    (mass (low P R 0),mass (low P R 1)) = curve p 1 1 R.card := by
  induction R using Finset.induction_on with
  | empty =>
    simp [curve,low,mass,point]
  | @insert x R hx ih =>
    have sub : R ⊆ insert x R := subset_insert ..
    have d : ∀ y ∈ R, Disjoint (keys x) (keys y) :=
      fun y hy => sep x (mem_insert_self ..) y (sub hy) (by rintro rfl; contradiction)
    obtain ⟨a,b⟩ := extend hx (rd x (mem_insert_self ..)) (fun y hy => rd y (sub hy)) d
    specialize ih (fun y hy => rd y (sub hy))
      (fun y hy z hz => sep y (sub hy) z (sub hz)) (fun y hy => pr y (sub hy))
    rw [card_insert_of_notMem hx,curve,← ih,a,b,pr x (mem_insert_self ..)]

/-- A block U may have dependent outcomes. Only the remaining trials
are required to use disjoint coordinates. -/
theorem extend_bound (P : V → (I → α) → Prop) (keys : V → Set I) (R U : Finset V)
    (u : U ⊆ R) (p z o : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (rd : ∀ x ∈ R, Reads (keys x) (P x))
    (sep : ∀ x ∈ R, x ∉ U → ∀ y ∈ R, x ≠ y → Disjoint (keys x) (keys y))
    (pr : ∀ x ∈ R, x ∉ U → mass (P x) ≤ p)
    (mz : mass (low P U 0) ≤ z) (mo : mass (low P U 1) ≤ o) :
    mass (low P R 0) ≤ (curve p z o (R.card-U.card)).1 ∧
    mass (low P R 1) ≤ (curve p z o (R.card-U.card)).2 := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases e : R ⊆ U
    · have : R = U := Subset.antisymm e u
      subst R
      simpa [curve] using And.intro mz mo
    obtain ⟨x,hx,xu⟩ := not_subset.mp e
    have v : U ⊆ R.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun a => xu (a ▸ hy),u hy⟩
    have d := erase_subset x R
    obtain ⟨m,n⟩ := ih _ (erase_ssubset hx) v (fun y hy => rd y (d hy))
      (fun y hy t a ha => sep y (d hy) t a (d ha))
      (fun y hy => pr y (d hy))
    obtain ⟨a,b⟩ := extend (notMem_erase x R) (rd x hx)
      (fun y hy => rd y (d hy))
      (fun y hy => sep x hx xu y (d hy) (mem_erase.mp hy).1.symm)
    rw [insert_erase hx] at a b
    have step : R.card-U.card = ((R.erase x).card-U.card)+1 := by
      have := card_le_card v
      have := card_erase_of_mem hx
      have := card_pos.mpr ⟨x,hx⟩
      omega
    rw [step,curve,a,b]
    have t := pr x hx xu
    constructor
    · exact mul_le_mul t m (mass_pos _) hp
    · have l : mass (low P (R.erase x) 0) ≤ mass (low P (R.erase x) 1) :=
        mass_mono fun w h => le_trans h (Nat.zero_le _)
      apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left n hp)
        (mul_le_mul_of_nonneg_left m (sub_nonneg.mpr hp')))
      linarith only [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr l)]

end Trials

end
end QuotaGap

/-!
# Packing small exchanges

Use independent trials on whole moves. For a vertex to lose all
certificates of coverage, two distinct moves must be activated.
The bound depends on the demands rather than the degrees.
-/

namespace QuotaGap

open Finset QuotaDomination
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {q : V → ℕ}
  {A B X Y R T : Finset V} {v w x y z b : V}

open scoped BigOperators

abbrev Change (V : Type*) := Finset V × Finset V

variable {P Q : Finset (Change V)} {i j : Change V}

/-- Disjointness is required only on the deleted side. -/
structure Pack (G : SimpleGraph V) (q : V → ℕ) (A B : Finset V)
    (P : Finset (Change V)) : Prop where
  valid : ∀ i ∈ P, Move G q A B i.1 i.2
  separate : (P : Set (Change V)).PairwiseDisjoint Prod.fst

def lost (P : Finset (Change V)) := P.biUnion Prod.fst
def added (P : Finset (Change V)) := P.biUnion Prod.snd
def perform (A : Finset V) (P : Finset (Change V)) := (A \ lost P) ∪ added P

theorem Pack.less (p : Pack G q A B P) (sub : Q ⊆ P) : Pack G q A B Q :=
  ⟨fun i h => p.valid i (sub h),fun _ h _ k => p.separate (sub h) (sub k)⟩

theorem Pack.few (p : Pack G q A B P) : (lost P).card ≤ 4*P.card := by
  unfold lost
  rw [card_biUnion p.separate]
  have := sum_le_card_nsmul P (fun i => i.1.card) 4 (fun i hi => (p.valid i hi).size)
  simpa [smul_eq_mul,mul_comm] using this

theorem Pack.sub (p : Pack G q A B P) : lost P ⊆ A := by
  intro x hx
  obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
  exact (p.valid i hi).rows xi

theorem Pack.saving (p : Pack G q A B P) : (perform A P).card + P.card ≤ A.card := by
  have h : (added P).card + P.card ≤ (lost P).card := by
    unfold added lost
    rw [card_biUnion p.separate]
    apply (Nat.add_le_add_right card_biUnion_le _).trans
    have l : (∑ _i ∈ P, (1:ℕ)) = P.card := by simp
    rw [← l,← sum_add_distrib]
    apply sum_le_sum
    exact fun i h => (p.valid i h).save
  apply (Nat.add_le_add_right (card_union_le ..) _).trans
  rw [card_sdiff_of_subset p.sub]
  have := card_le_card p.sub
  omega

theorem Move.covered (m : Move G q A B R T) (hd : Disjoint A B)
    (total : ∀ v, v ∉ A → v ∈ B) : Covers G q ((A \ R) ∪ T) := by
  intro v hv
  rw [near_add G (hd.mono sdiff_subset m.cols)]
  by_cases h : v ∈ A
  · exact m.cover v (by by_contra u; exact hv (mem_union_left _ (mem_sdiff.mpr ⟨h,u⟩)))
  exact (m.stay v (total v h) (fun e => hv (mem_union_right _ e))).trans (Nat.le_add_right ..)

theorem Pack.inv (p : Pack G q A B P) (hi : i ∈ P) (hx : x ∈ i.1)
    (sub : Q ⊆ P) (out : x ∉ perform A Q) : i ∈ Q := by
  have a : x ∈ A := (p.valid i hi).rows hx
  have l : x ∈ lost Q := by
    by_contra no
    exact out (mem_union_left _ (mem_sdiff.mpr ⟨a,no⟩))
  obtain ⟨j,hj,xj⟩ := mem_biUnion.mp l
  have eq : j = i := pairwiseDisjoint_iff.mp p.separate (sub hj) hi
    ⟨x,mem_inter.mpr ⟨xj,hx⟩⟩
  exact eq ▸ hj

def deficit (G : SimpleGraph V) (q : V → ℕ) (X : Finset V) (v : V) :=
  v ∉ X ∧ near G X v < q v

theorem witnesses (two : q v ≤ 2) (c : Covers G q X) :
    ∃ W ⊆ X, W.card ≤ (if v ∈ X then 1 else 2) ∧
      ∀ D, deficit G q D v → ∃ w ∈ W, w ∉ D := by
  by_cases h : v ∈ X
  · refine ⟨{v},singleton_subset_iff.mpr h,by simp [h],?_⟩
    intro D bad
    exact ⟨v,mem_singleton_self _,bad.1⟩
  have enough := c v h
  obtain ⟨W,sub,hW⟩ := exists_subset_card_eq (show q v ≤ (X.filter (G.Adj v)).card from enough)
  refine ⟨W,sub.trans (filter_subset ..),by simpa [h,hW],?_⟩
  intro D bad
  apply not_subset.mp
  intro wd
  have high : near G W v = W.card :=
    (near_full G W v).mpr fun w hw => (mem_filter.mp (sub hw)).2
  have := (near_sub G wd v).trans_lt bad.2
  omega

variable [Fintype V]

theorem packed (G : SimpleGraph V) (q : V → ℕ) (A B : Finset V) :
    ∃ P, Pack G q A B P ∧ Hits G q A B (lost P) := by
  let F := univ.filter fun P => Pack G q A B P
  have h : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    constructor
    · simp
    · simp
  obtain ⟨P,hp,opt⟩ := exists_max_image F card h
  have p := (mem_filter.mp hp).2
  refine ⟨P,p,?_⟩
  intro R T m dis
  let i := (R,T)
  have sep : ∀ j ∈ P, Disjoint i.1 j.1 :=
    fun j h => dis.mono_right (fun _ hx => mem_biUnion.mpr ⟨j,h,hx⟩)
  have fresh : i ∉ P := by
    intro hi
    have em : R = ∅ := disjoint_self.mp (sep i hi)
    have := m.save
    simp [em] at this
  have big : Pack G q A B (insert i P) := by
    constructor
    · intro j hj
      rcases mem_insert.mp hj with eq | hj
      · exact eq ▸ m
      exact p.valid j hj
    · intro j hj k hk ne
      rcases mem_insert.mp hj with rfl | hj <;> rcases mem_insert.mp hk with rfl | hk
      · exact (ne rfl).elim
      · exact sep _ hk
      · exact (sep _ hj).symm
      · exact p.separate hj hk ne
  have t := opt _ (mem_filter.mpr ⟨mem_univ _,big⟩)
  rw [card_insert_of_notMem fresh] at t
  omega

abbrev Draw (V : Type*) (n : ℕ) := Change V → Fin n

variable {n : ℕ} [NeZero n]

def chosen (P : Finset (Change V)) (w : Draw V n) := P.filter fun i => w i = 0

omit [Fintype V] in
theorem chosen_sub (P : Finset (Change V)) (w : Draw V n) :
    chosen P w ⊆ P := filter_subset ..

theorem hit_mass (i : Change V) (n : ℕ) [NeZero n] :
    mass (fun w : Draw V n => w i = 0) = 1 / n := by
  rw [coordinate i (fun x => x = (0 : Fin n))]
  have u : ∑ w : Fin n, point (w = 0) = 1 := by
    rw [sum_eq_single (0 : Fin n)]
    · simp [point]
    · intro b _ hb
      simp [point, hb]
    · simp
  rw [mass,Fintype.expect_eq_sum_div_card,u,Fintype.card_fin]

theorem pair_mass (ne : i ≠ j) (n : ℕ) [NeZero n] :
    mass (fun w : Draw V n => w i = 0 ∧ w j = 0) = (1 / (n:ℚ))^2 := by
  have a := simple_coord i (fun x => x = (0:Fin n))
  have b := simple_coord j (fun x => x = (0:Fin n))
  rw [independent a b (by simpa using ne),hit_mass,hit_mass,pow_two]

omit [Fintype V] in
theorem Pack.when_lost (p : Pack G q A B P) (xa : x ∈ A) {D : Draw V n → Prop}
    (out : ∀ w, D w → x ∉ perform A (chosen P w)) (w : Draw V n) (h : D w) :
    ∃ i ∈ P, x ∈ i.1 ∧ ∀ u, D u → u i = 0 := by
  have l : x ∈ lost (chosen P w) := by
    by_contra no
    exact out w h (mem_union_left _ (mem_sdiff.mpr ⟨xa,no⟩))
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp l
  have hp := chosen_sub _ _ hi
  exact ⟨i,hp,hx,fun u hu =>
    (mem_filter.mp (p.inv hp hx (chosen_sub _ u) (out u hu))).2⟩

theorem Pack.loss_pair (p : Pack G q A B P) (hi : i ∈ P)
    (hx : x ∈ (A \ i.1) ∪ i.2) (n : ℕ) [NeZero n] :
    mass (fun w : Draw V n => w i = 0 ∧ x ∉ perform A (chosen P w)) ≤ (1 / (n:ℚ))^2 := by
  let D := fun w : Draw V n => w i = 0 ∧ x ∉ perform A (chosen P w)
  by_cases h : ∃ w, D w
  · obtain ⟨w,hw⟩ := h
    have no : x ∉ i.2 := fun t => hw.2 (mem_union_right _
      (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hw.1⟩,t⟩))
    obtain ⟨xa,xi⟩ := mem_sdiff.mp ((mem_union.mp hx).resolve_right no)
    obtain ⟨j,_,xj,z⟩ := p.when_lost xa (D := D) (fun _ h => h.2) w hw
    have ne : i ≠ j := by intro a; exact xi (a ▸ xj)
    rw [← pair_mass ne n]
    exact mass_mono fun u hu => ⟨hu.1,z u hu⟩
  · rw [mass_empty (show ∀ w, ¬D w from not_exists.mp h)]
    exact sq_nonneg _

theorem Pack.miss (g : Good G q A B) (p : Pack G q A B P)
    (v : V) (n : ℕ) [NeZero n] :
    mass (fun w : Draw V n => deficit G q (perform A (chosen P w)) v) ≤
    (if v ∈ A then 1 else 2 : ℚ) * (2 * (1 / (n:ℚ))^2) := by
  let D := fun w : Draw V n => deficit G q (perform A (chosen P w)) v
  let F := fun x (w : Draw V n) => D w ∧ x ∉ perform A (chosen P w)
  obtain ⟨U,ua,us,fail⟩ := witnesses (g.two v) g.covers
  apply (mass_union U F (f := D) ?_).trans
  · apply (sum_le_card_nsmul _ _ (2 * (1 / (n:ℚ))^2) ?_).trans
    · rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      split <;> split at us <;> first | contradiction | exact_mod_cast us
    intro x hx
    by_cases some : ∃ w, F x w
    · obtain ⟨w,h⟩ := some
      obtain ⟨i,hi,_,z⟩ := p.when_lost (ua hx) (D := F x) (fun _ hu => hu.2) w h
      have c := (p.valid i hi).covered g.dis (fun _ h => g.other h)
      obtain ⟨T,ts,tc,hit⟩ := witnesses (g.two v) c
      have sz : T.card ≤ 2 := tc.trans (by split <;> omega)
      let K := fun y (u : Draw V n) => u i = 0 ∧ y ∉ perform A (chosen P u)
      apply (mass_union T K (f := F x) ?_).trans
      · have l := sum_le_card_nsmul T (fun y => mass (K y)) ((1 / (n:ℚ))^2)
          (fun y hy => p.loss_pair hi (ts hy) n)
        rw [nsmul_eq_mul] at l
        exact l.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (sq_nonneg _))
      intro u hu
      obtain ⟨y,hy,no⟩ := hit _ hu.1
      exact ⟨y,hy,z u hu,no⟩
    · rw [mass_empty (not_exists.mp some)]
      positivity
  intro w hw
  obtain ⟨x,hx,no⟩ := fail _ hw
  exact ⟨x,hx,hw,no⟩

omit [Fintype V] in
theorem pay (G : SimpleGraph V) (q : V → ℕ) (D T : Finset V)
    (repair : ∀ v, deficit G q D v → v ∈ T) : Covers G q (D ∪ T) := by
  intro v out
  have h : q v ≤ near G D v := by
    by_contra! bad
    exact out (mem_union_right _ (repair v ⟨fun m => out (mem_union_left _ m),bad⟩))
  exact h.trans (near_sub G subset_union_left _)

theorem Pack.estimate (g : Good G q A B) (p : Pack G q A B P) {l : ℕ}
    (lower : ∀ D, Covers G q D → l ≤ D.card) (n : ℕ) [NeZero n] :
    (l:ℚ) + P.card * (1 / (n:ℚ)) ≤ A.card +
    (A.card + 2 * (B.card:ℚ)) * (2 * (1 / (n:ℚ))^2) := by
  let F := fun v (w : Draw V n) => deficit G q (perform A (chosen P w)) v
  have score (w : Draw V n) :
      (l:ℚ) + (chosen P w).card ≤ (A.card:ℚ) +
        (univ.filter fun v => F v w).card := by
    let D := perform A (chosen P w)
    let T := univ.filter fun v => F v w
    have cov : Covers G q (D ∪ T) :=
      pay G q D T fun v h => mem_filter.mpr ⟨mem_univ _,h⟩
    have c := (lower _ cov).trans (card_union_le ..)
    have j : D.card + (chosen P w).card ≤ A.card :=
      (p.less (chosen_sub _ _)).saving
    exact_mod_cast (show l + (chosen P w).card ≤ A.card + T.card by omega)
  have t := expect_le_expect (s := univ) (fun w _ => score w)
  have e : (𝔼 w : Draw V n, ((chosen P w).card:ℚ)) = P.card * (1 / (n:ℚ)) := by
    have h := mass_count P (fun i (w : Draw V n) => w i = 0)
    simp_rw [hit_mass] at h
    rw [sum_const,nsmul_eq_mul] at h
    refine Eq.trans ?_ h
    apply congrArg (fun f : Draw V n → ℚ => 𝔼 w, f w)
    funext w
    congr 2
    ext i
    simp [chosen]
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,Fintype.expect_const,e,
    mass_count univ F] at t
  apply t.trans
  apply add_le_add_right
  rw [← g.full,sum_union g.dis]
  let C := 2 * (1 / (n:ℚ))^2
  have a := sum_le_card_nsmul A (fun v => mass (F v)) C fun v hv => by
    simpa [F,hv,C] using p.miss g v n
  have b := sum_le_card_nsmul B (fun v => mass (F v)) (2*C) fun v hv => by
    simpa [F,disjoint_right.mp g.dis hv,C] using p.miss g v n
  rw [nsmul_eq_mul] at a b
  change _ ≤ _ * C
  linarith only [a,b]

end
end QuotaGap

/-!
# Probabilities for a short list with one dependent pair

A column of type t tests t-1 rows and needs one or two survivors.
All rows have independent coordinates with the possible exception of
a group of at most two whose failures exclude each other.
-/

namespace QuotaGap
open Finset
open scoped Classical
noncomputable section

def valid (t : ℕ) := 3 ≤ t ∧ t ≤ 5
def goalCount (t : ℕ) := if t = 3 then 1 else 2
def price (t : ℕ) : ℚ := if t = 5 then 64/1000 else if t = 4 then 105/1000 else 45/1000
def capH (t : ℕ) : ℚ := if t = 5 then 821/3125 else 113/625
def capS (t : ℕ) : ℚ := if t = 5 then 369/1250 else 61/250

/-- Probability of dropping a row of type t when m positions are available. -/
def rate (t m : ℕ) : ℚ := if t = 5 then 1 - (curve (4/5) 1 1 m).2
    else (1 - (curve (4/5) 1 1 m).1) / 2

theorem valid.cases3 {t : ℕ} (h : valid t) : t = 3 ∨ t = 4 ∨ t = 5 := by
  unfold valid at h
  omega

theorem saving {t : ℕ} (h : valid t) :
    1/5 + (4/5) * price t + 1/125 ≤ rate t t := by
  rcases h.cases3 with rfl|rfl|rfl <;> norm_num [price,rate,curve]

theorem rate_cap {t i m : ℕ} (h : valid t) (a : valid i)
    (k : m + 1 = i ∨ t = 5 ∧ m = i) :
    rate i m ≤ if i = 5 then capH t else capS t := by
  rcases k with k|⟨rfl,rfl⟩
  · have t' : t = 5 ∨ t ≠ 5 := eq_or_ne ..
    rcases a.cases3 with rfl|rfl|rfl <;>
      simp at k <;> subst m <;>
      rcases t' with z|z <;> norm_num [capH,capS,z,rate,curve]
  · rcases a.cases3 with rfl|rfl|rfl <;> norm_num [capH,capS,rate,curve]

def blockZero (s : ℚ) (j : ℕ) : ℚ := if j = 0 then 1 else if j = 1 then s else 0
def blockOne (s : ℚ) (j : ℕ) : ℚ := if j = 2 then 2*s else 1

theorem short_curve {t j : ℕ} (h : valid t) (n : j ≤ 2) :
    let c := curve (capH t) (blockZero (capS t) j) (blockOne (capS t) j) (t-1-j)
    (if goalCount t = 1 then c.1 else c.2) ≤ price t := by
  have u : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h.cases3 with rfl|rfl|rfl <;> rcases u with rfl|rfl|rfl <;>
    norm_num [goalCount,price,curve,capH,capS,blockZero,blockOne]

section Risk
variable {I α V : Type*} [DecidableEq I] [Fintype I] [Fintype α] [Nonempty α]
    {P : V → (I → α) → Prop} {R U : Finset V} {s : ℚ}

theorem block_bounds (size : U.card ≤ 2)
    (pr : ∀ x ∈ U, mass (P x) ≤ s)
    (exc : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ w, P x w → ¬P y w) :
    mass (low P U 0) ≤ blockZero s U.card ∧ mass (low P U 1) ≤ blockOne s U.card := by
  by_cases e : U.card = 0
  · simp only [blockZero,blockOne,e,ite_true,show (0:ℕ) ≠ 2 by decide,ite_false]
    exact ⟨mass_top _,mass_top _⟩
  by_cases a : U.card = 1
  · obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
    simp only [blockZero,blockOne,a,one_ne_zero,ite_false,ite_true,
      show (1:ℕ) ≠ 2 by decide]
    exact ⟨le_trans (mass_mono (fun w h => (low_iff P U w).mp h x hx)) (pr x hx),mass_top _⟩
  have two : U.card = 2 := by omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have z : mass (low P U 0) = 0 := by
    apply mass_empty
    intro w h
    have all := (low_iff P U w).mp h
    exact exc x hx y hy ne w (all x hx) (all y hy)
  have o : mass (low P U 1) ≤ ∑ x ∈ U, mass (P x) := by
    apply mass_union
    intro w hw
    by_contra! none
    have h : (U.filter fun x => ¬P x w) = U := filter_true_of_mem none
    unfold low at hw
    rw [h,two] at hw
    omega
  have l := sum_le_card_nsmul U (fun x => mass (P x)) s pr
  rw [nsmul_eq_mul,two] at l
  norm_num [blockZero,blockOne,two,z]
  exact le_trans o (by simpa using l)

theorem short_risk {t : ℕ} (h : valid t) (len : R.card = t - 1)
    (keys : V → Set I) (u : U ⊆ R) (size : U.card ≤ 2)
    (rd : ∀ x ∈ R, Reads (keys x) (P x))
    (sep : ∀ x ∈ R, x ∉ U → ∀ y ∈ R, x ≠ y → Disjoint (keys x) (keys y))
    (pr : ∀ x ∈ R, x ∉ U → mass (P x) ≤ capH t)
    (su : ∀ x ∈ U, mass (P x) ≤ capS t)
    (exc : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ w, P x w → ¬P y w) :
    mass (low P R (goalCount t - 1)) ≤ price t := by
  obtain ⟨z,o⟩ := block_bounds size su exc
  have nn : 0 ≤ capH t := by unfold capH; split <;> norm_num
  have le : capH t ≤ 1 := by unfold capH; split <;> norm_num
  obtain ⟨a,b⟩ := extend_bound P keys R U u _ _ _ nn le rd sep pr z o
  rw [len] at a b
  have r := short_curve h size
  dsimp only at r
  split at r
  · rename_i k
    rw [k]
    exact a.trans r
  · rename_i k
    have m : goalCount t = 2 := by
      unfold goalCount at k ⊢
      exact ite_eq_right fun ht => k (ite_eq_left ht)
    rw [m]
    exact b.trans r

end Risk
end
end QuotaGap

/-!
# A trial on the crossing neighbors of a vertex

Ordinary columns have one mark each. An exceptional column supplies
independent dummy marks at all its incidences. A fair toss indexed by
a set controls rows that must not be dropped together.
-/

namespace QuotaGap
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {X L S : Finset V} {x y b c : V} {t : ℕ}

abbrev Spot (V : Type*) := (V ⊕ V × V) ⊕ Finset V
abbrev Roll (V : Type*) := Spot V → Fin 10

def red (i : Fin 10) := i.val < 2
def heads (i : Fin 10) := i.val < 5

theorem red_mass : mass red = 1/5 := by
  simp only [mass,Fintype.expect_eq_sum_div_card,Fin.sum_univ_succ]
  norm_num [point,red]

theorem heads_mass : mass heads = 1/2 := by
  norm_num [mass,point,heads,Fintype.expect_eq_sum_div_card,Fin.sum_univ_succ]

def tag (b : V) : Spot V := .inl (.inl b)
def place (X : Finset V) (x b : V) : Spot V :=
  if b ∈ X then .inl (.inr (x,b)) else tag b

theorem place_inj (X : Finset V) (x : V) : Function.Injective (place X x) := by
  intro b c h
  unfold place tag at h
  split at h <;> split at h <;> simp_all

theorem place_shared (h : place X x b = place X y c) (ne : x ≠ y) :
    b ∉ X ∧ b = c := by
  by_cases hb : b ∈ X <;> by_cases hc : c ∈ X <;>
    simp [place,hb,hc,ne,tag] at h ⊢
  assumption

theorem place_tag (h : place X x c = tag b) : c = b := by
  by_cases hc : c ∈ X <;> simp [place,tag,hc] at h
  assumption

theorem place_not_coin (X : Finset V) (x c : V) (S : Finset V) :
    place X x c ≠ .inr S := by
  by_cases hc : c ∈ X <;> simp [place,tag,hc]

def blank (X : Finset V) (x b : V) (w : Roll V) := ¬ red (w (place X x b))
def win (S : Finset V) (x : V) (w : Roll V) :=
  heads (w (.inr S)) ↔ ∃ h : S.Nonempty, h.choose = x

theorem win_excludes (ne : x ≠ y) (w : Roll V) :
    win {x,y} x w → ¬ win {x,y} y w := by
  intro wx wy
  have h : ({x,y} : Finset V).Nonempty := ⟨x,mem_insert_self ..⟩
  have both := Iff.trans wx.symm wy
  rcases mem_insert.mp h.choose_spec with a|a
  · obtain ⟨k,r⟩ := both.mp ⟨h,a⟩
    exact ne (a.symm.trans r)
  · have p := mem_singleton.mp a
    obtain ⟨k,r⟩ := both.mpr ⟨h,p⟩
    exact ne (r.symm.trans p)

def places (X : Finset V) (x : V) (L : Finset V) : Set (Spot V) :=
  ⋃ b ∈ L, {place X x b}

theorem mem_places {i : Spot V} :
    i ∈ places X x L ↔ ∃ b ∈ L, i = place X x b := by
  simp [places]

def bank (X S : Finset V) (x : V) (L : Finset V) (t : ℕ) : Set (Spot V) :=
  if t = 5 then places X x L else {Sum.inr S} ∪ places X x L

def ballot (X S : Finset V) (x : V) (L : Finset V) (t : ℕ) (w : Roll V) :=
  if t = 5 then ¬low (blank X x) L 1 w
    else win S x w ∧ ¬low (blank X x) L 0 w

theorem win_reads (S : Finset V) (x : V) : Reads {Sum.inr S} (win S x) := by
  intro u v h
  unfold win
  rw [h _ rfl]

theorem blank_reads (X : Finset V) (x b : V) : Reads {place X x b} (blank X x b) :=
  (simple_coord _ red).neg

theorem count_reads (X : Finset V) (x : V) (L : Finset V) (j : ℕ) :
    Reads (places X x L) (low (blank X x) L j) :=
  reads_low (keys := fun c => {place X x c}) (fun c _ => blank_reads X x c) j

theorem ballot_reads (X S : Finset V) (x : V) (L : Finset V) (t : ℕ) :
    Reads (bank X S x L t) (ballot X S x L t) := by
  unfold ballot bank
  by_cases e : t = 5
  · simp only [e,ite_true]
    exact (count_reads X x L 1).neg
  · simp only [e,ite_false]
    exact (win_reads S x).both (count_reads X x L 0).neg

theorem coin_sep (X S : Finset V) (x : V) (L : Finset V) :
    Disjoint {Sum.inr S} (places X x L) := by
  apply Set.disjoint_left.mpr
  intro i hi z
  obtain ⟨c,_,rfl⟩ := mem_places.mp z
  exact place_not_coin X x c S hi

theorem ballot_erase (X S : Finset V) (x b : V) (L : Finset V) (t : ℕ)
    (w : Roll V) (h : blank X x b w) :
    ballot X S x L t w ↔ ballot X S x (L.erase b) t w := by
  have e : (L.filter fun c => ¬blank X x c w) =
      (L.erase b).filter fun c => ¬blank X x c w := by
    ext c
    by_cases a : c = b <;> simp [a,h]
  unfold ballot low
  rw [e]

variable [Fintype V]

theorem blank_mass (X : Finset V) (x b : V) :
    mass (blank X x b) = 4/5 := by
  unfold blank
  rw [mass_not (fun w : Roll V => red (w (place X x b))),coordinate _ red,red_mass]
  norm_num

theorem win_mass (S : Finset V) (x : V) : mass (win S x) = 1/2 := by
  have m : mass (fun w : Roll V => heads (w (.inr S))) = 1/2 := by
    rw [coordinate _ heads,heads_mass]
  unfold win
  by_cases e : ∃ h : S.Nonempty, h.choose = x
  · simpa only [e,iff_true] using m
  · simp only [e,iff_false,mass_not (fun w : Roll V => heads (w (.inr S))),m]
    norm_num

theorem ballot_mass (X S : Finset V) (x : V) (L : Finset V) (t : ℕ) :
    mass (ballot X S x L t) = rate t L.card := by
  have c := identical (blank X x) (fun b => {place X x b}) (4/5) L
    (fun b _ => blank_reads X x b)
    (fun b _ d _ ne => Set.disjoint_singleton.mpr (fun e => ne (place_inj X x e)))
    (fun b _ => blank_mass X x b)
  unfold ballot rate
  rw [← c]
  by_cases a : t = 5
  · simp only [a,ite_true]
    exact mass_not _
  · simp only [a,ite_false]
    rw [independent (win_reads S x) (count_reads X x L 0).neg (coin_sep X S x L),
      win_mass,mass_not]
    ring

end
end QuotaGap

/-!
# Retaining enough neighbors of every dropped row

Each position is a crossing edge. Rows with a possible same-side
neighbor use a shared toss to prevent the loss of that neighbor.
-/

namespace QuotaGap

open Finset QuotaDomination
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {q : V → ℕ}
  {A B X Y R T : Finset V} {v w x y z b : V}


variable {E : ℕ → Finset V} {L : V → Finset V} {u : Roll V}

def width (G : SimpleGraph V) (q : V → ℕ) (A : Finset V) (x : V) :=
  if support G q A x then q x + 2 else 5

def band (G : SimpleGraph V) (A : Finset V) (x : V) := insert x (A.filter (G.Adj x))

def drop (G : SimpleGraph V) (q : V → ℕ) (A X : Finset V)
    (L : V → Finset V) (x : V) (u : Roll V) :=
  x ∉ X ∧ ballot X (band G A x) x (L x) (width G q A x) u

def keep (G : SimpleGraph V) (q : V → ℕ) (A X : Finset V)
    (L : V → Finset V) (u : Roll V) :=
  A.filter (fun x => ¬drop G q A X L x u)

def charge (G : SimpleGraph V) (q : V → ℕ) (A X : Finset V)
    (L : V → Finset V) (b : V) (u : Roll V) :=
  b ∈ X ∨ red (u (tag b)) ∨ near G (keep G q A X L u) b < q b

variable [Fintype V]

theorem Screen.width_spec (s : Screen G q A B E) (xa : x ∈ A) (cl : x ∉ E 2) :
    valid (width G q A x) ∧ width G q A x ≤ near G B x ∧
    goalCount (width G q A x) = q x ∧
    (width G q A x ≠ 5 ↔ support G q A x) := by
  obtain ⟨a,b,_,d,_,f⟩ := s.classify xa cl
  by_cases sp : support G q A x
  · have h : q x = 1 ∨ q x = 2 := by omega
    rcases h with h|h <;> simp [valid,goalCount,width,sp,h] <;> omega
  · obtain ⟨e,_,k⟩ := f sp
    simp [valid,goalCount,width,sp,e,k]

structure Plan (G : SimpleGraph V) (q : V → ℕ) (A B : Finset V)
    (E : ℕ → Finset V) (L : V → Finset V) : Prop extends Screen G q A B E where
  positions : ∀ x ∈ A, x ∉ E 2 → L x ⊆ B.filter (G.Adj x)
  count : ∀ x ∈ A, x ∉ E 2 → (L x).card = width G q A x
  includeAll : ∀ x ∈ A, x ∉ E 2 → ∀ b ∈ B, b ∉ E 2 → G.Adj x b →
    support G q B b → b ∈ L x

theorem Screen.plan (s : Screen G q A B E) : ∃ L, Plan G q A B E L := by
  have e : ∀ x : V, ∃ S ⊆ B.filter (G.Adj x), x ∈ A → x ∉ E 2 →
      S.card = width G q A x ∧
      ∀ b ∈ B, b ∉ E 2 → G.Adj x b → support G q B b → b ∈ S := by
    intro x
    by_cases h : x ∈ A ∧ x ∉ E 2
    · obtain ⟨⟨a,_⟩,b,_⟩ := s.width_spec h.1 h.2
      obtain ⟨S,sub,k⟩ := s.select_positions h.1 _ (le_trans (by decide : 2 ≤ 3) a) b
      exact ⟨S,sub,fun _ _ => k⟩
    · exact ⟨∅,empty_subset _,fun a b => (h ⟨a,b⟩).elim⟩
  choose L sub k using e
  exact ⟨L,s,fun x _ _ => sub x,fun x h a => (k x h a).1,fun x h a => (k x h a).2⟩

theorem Screen.paired (s : Screen G q A B E) (xa : x ∈ A) (ya : y ∈ A)
    (cl : x ∉ E 2) (xy : G.Adj x y) :
    band G A x = {x,y} ∧ width G q A x ≠ 5 := by
  obtain ⟨_,a,b,_,_,k⟩ := s.classify xa cl
  have eq : A.filter (G.Adj x) = {y} := by
    ext z
    rw [mem_singleton,mem_filter]
    constructor
    · rintro ⟨za,xz⟩
      by_contra ne
      have := two_near za ya ne xz xy
      omega
    · rintro rfl
      exact ⟨ya,xy⟩
  refine ⟨by rw [band,eq],(s.width_spec xa cl).2.2.2.mpr ?_⟩
  by_contra no
  have zero := (k no).2.1
  have := near_pos.mpr ⟨y,ya,xy⟩
  omega

theorem Screen.exclusion (s : Screen G q A B E) (xa : x ∈ A) (ya : y ∈ A)
    (xy : G.Adj x y) (a : drop G q A (E 2) L x u) :
    ¬drop G q A (E 2) L y u := by
  rintro ⟨cy,d⟩
  obtain ⟨ex,kx⟩ := s.paired xa ya a.1 xy
  obtain ⟨ey,ky⟩ := s.paired ya xa cy xy.symm
  have t := a.2
  simp only [ex,kx,ballot,ite_false] at t
  simp only [ey,ky,ballot,ite_false,show ({y,x} : Finset V) = {x,y} by
    ext z; simp [or_comm]] at d
  exact win_excludes xy.ne u t.1 d.1

theorem Screen.same_retained (s : Screen G q A B E) (xa : x ∈ A)
    (d : drop G q A (E 2) L x u) : near G (keep G q A (E 2) L u) x = near G A x := by
  unfold near
  congr 1
  ext y
  simp only [mem_filter,keep]
  exact ⟨fun k => ⟨k.1.1,k.2⟩,fun k => ⟨⟨k.1,s.exclusion xa k.1 k.2 d⟩,k.2⟩⟩

theorem Plan.added_near (p : Plan G q A B E L) (xa : x ∈ A) (cl : x ∉ E 2)
    (u : Roll V) :
    ((L x).filter fun b => ¬blank (E 2) x b u).card ≤
      near G (B.filter fun b => charge G q A (E 2) L b u) x := by
  apply card_le_card
  intro b h
  obtain ⟨m,r⟩ := mem_filter.mp h
  obtain ⟨bb,xb⟩ := mem_filter.mp (p.positions x xa cl m)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨bb,?_⟩,xb⟩
  by_cases a : b ∈ E 2
  · exact Or.inl a
  · exact Or.inr (Or.inl (by simpa [blank,place,a] using r))

theorem Plan.cover_row (p : Plan G q A B E L) (xa : x ∈ A)
    (d : drop G q A (E 2) L x u) :
    q x ≤ near G (keep G q A (E 2) L u) x +
      near G (B.filter fun b => charge G q A (E 2) L b u) x := by
  rw [p.same_retained xa d]
  have n := p.added_near xa d.1 u
  have a := d.2
  have k := (p.width_spec xa d.1).2.2.2
  by_cases e : width G q A x = 5
  · simp only [ballot,e,ite_true,low] at a
    have := p.two x
    omega
  · simp only [ballot,e,ite_false,low] at a
    have m := k.mp e
    unfold support at m
    omega

theorem Plan.covers (p : Plan G q A B E L) (u : Roll V) :
    Covers G q (keep G q A (E 2) L u ∪ B.filter fun b => charge G q A (E 2) L b u) := by
  intro x h
  have j : keep G q A (E 2) L u ⊆ A := filter_subset ..
  rw [near_add G (p.dis.mono j (filter_subset ..))]
  have m : x ∈ A ∪ B := by rw [p.full]; exact mem_univ _
  rcases mem_union.mp m with xa|xb
  · have d : drop G q A (E 2) L x u := by
      by_contra no
      exact h (mem_union_left _ (mem_filter.mpr ⟨xa,no⟩))
    exact p.cover_row xa d
  · have k : q x ≤ near G (keep G q A (E 2) L u) x := by
      by_contra! lt
      exact h (mem_union_right _ (mem_filter.mpr ⟨xb,Or.inr (Or.inr lt)⟩))
    exact k.trans (Nat.le_add_right ..)

def income (G : SimpleGraph V) (q : V → ℕ) (A X : Finset V) (x : V) : ℚ :=
  if x ∈ X then 0 else rate (width G q A x) (width G q A x)

theorem Plan.drop_mass (p : Plan G q A B E L) (xa : x ∈ A) :
    mass (drop G q A (E 2) L x) = income G q A (E 2) x := by
  unfold income drop
  by_cases a : x ∈ E 2
  · rw [ite_eq_left a]
    exact mass_empty fun _ h => h.1 a
  · simp only [a,not_false_eq_true,true_and,ite_false]
    rw [ballot_mass,p.count x xa a]

end
end QuotaGap

/-!
# Column charges

To bound the cost at b, erase its mark from the row tests. This leaves
the tests unchanged when b is unmarked. Test a separated subset of its
incident rows on the remaining independent coordinates.
-/

namespace QuotaGap

open Finset QuotaDomination
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {q : V → ℕ}
  {A B X Y R T : Finset V} {v w x y z b : V}


variable {E : ℕ → Finset V} {L : V → Finset V} {u : Roll V}

def hide (L : V → Finset V) (b x : V) := (L x).erase b

def inputs (G : SimpleGraph V) (q : V → ℕ) (A X : Finset V) (L : V → Finset V)
    (x : V) : Set (Spot V) :=
  {i | x ∉ X ∧ i ∈ bank X (band G A x) x (L x) (width G q A x)}

theorem drop_reads (G : SimpleGraph V) (q : V → ℕ) (A X : Finset V)
    (L : V → Finset V) (x : V) :
    Reads (inputs G q A X L x) (drop G q A X L x) := by
  intro u v eq
  by_cases h : x ∈ X
  · simp [drop,h]
  · exact and_congr Iff.rfl (ballot_reads X _ x _ _ u v (fun i hi => eq i ⟨h,hi⟩))

theorem hidden_inputs (G : SimpleGraph V) (q : V → ℕ) (A X R : Finset V)
    (L : V → Finset V) (b : V) :
    Disjoint {tag b} (⋃ x ∈ R, inputs G q A X (hide L b) x) := by
  apply Set.disjoint_left.mpr
  intro i hi a
  obtain ⟨x,_,_,k⟩ := Set.mem_iUnion₂.mp a
  have e : i ∈ places X x (hide L b x) := by
    unfold bank at k
    split at k
    · exact k
    · exact k.resolve_left (by rw [show i = tag b from hi]; simp [tag])
  obtain ⟨c,hc,rfl⟩ := mem_places.mp e
  exact (mem_erase.mp hc).1 (place_tag hi)

theorem drop_hidden (G : SimpleGraph V) (q : V → ℕ) (A X : Finset V)
    (L : V → Finset V) (x : V) (cl : b ∉ X) (r : ¬ red (u (tag b))) :
    drop G q A X L x u ↔ drop G q A X (hide L b) x u :=
  and_congr Iff.rfl (ballot_erase X _ x b _ _ u (by simpa [blank,place,cl] using r))

variable [Fintype V]

theorem Plan.mark_disjoint (p : Plan G q A B E L) (ne : x ≠ y)
    (tx : tip G A (E 2) b x) (ty : tip G A (E 2) b y)
    (no : ¬ Link G A B (E 2) b x y) :
    Disjoint (places (E 2) x (hide L b x)) (places (E 2) y (hide L b y)) := by
  apply Set.disjoint_left.mpr
  intro i a d
  obtain ⟨c,hc,rfl⟩ := mem_places.mp a
  obtain ⟨f,hf,eq⟩ := mem_places.mp d
  obtain ⟨cl,rfl⟩ := place_shared eq ne
  obtain ⟨cb,xc⟩ := mem_filter.mp (p.positions x tx.1 tx.2.1 (mem_erase.mp hc).2)
  obtain ⟨_,yc⟩ := mem_filter.mp (p.positions y ty.1 ty.2.1 (mem_erase.mp hf).2)
  exact no ⟨tx,ty,ne,c,cb,cl,(mem_erase.mp hc).1,xc.symm,yc.symm⟩

theorem Plan.row_disjoint (p : Plan G q A B E L) (ne : x ≠ y)
    (xa : x ∈ A) (ya : y ∈ A) (bx : G.Adj b x) (byy : G.Adj b y)
    (nx : ¬(x ∉ E 2 ∧ support G q A x)) (no : ¬ Link G A B (E 2) b x y) :
    Disjoint (inputs G q A (E 2) (hide L b) x) (inputs G q A (E 2) (hide L b) y) := by
  apply Set.disjoint_left.mpr
  rintro i ⟨cx,h⟩ ⟨cy,k⟩
  have w : width G q A x = 5 := by simp [width,show ¬ support G q A x from fun a => nx ⟨cx,a⟩]
  simp only [w,bank,ite_true] at h
  have d := p.mark_disjoint ne ⟨xa,cx,bx⟩ ⟨ya,cy,byy⟩ no
  have t : i ∈ places (E 2) y (hide L b y) := by
    unfold bank at k
    split at k
    · exact k
    · exact k.resolve_left (fun j => Set.disjoint_left.mp (coin_sep _ _ _ _) j h)
  exact Set.disjoint_left.mp d h t

theorem Plan.hidden_cap (p : Plan G q A B E L)
    (bb : b ∈ B) (cl : b ∉ E 2) (xa : x ∈ A) (bx : G.Adj b x) :
    mass (drop G q A (E 2) (hide L b) x) ≤
      if x ∉ E 2 ∧ support G q A x then capS (width G q B b) else capH (width G q B b) := by
  by_cases cx : x ∈ E 2
  · rw [mass_empty (fun _ h => h.1 cx)]
    simp only [cx,not_true_eq_false,false_and,ite_false]
    unfold capH
    split <;> norm_num
  have h := p.width_spec xa cx
  have a := p.toScreen.flip.width_spec bb cl
  have count : (hide L b x).card + 1 = width G q A x ∨
      width G q B b = 5 ∧ (hide L b x).card = width G q A x := by
    have k := p.count x xa cx
    by_cases z : b ∈ L x
    · have pos := card_pos.mpr ⟨b,z⟩
      left
      rw [hide,card_erase_of_mem z]
      omega
    · have y : width G q B b = 5 := by
        by_contra no
        exact z (p.includeAll x xa cx b bb cl bx.symm (a.2.2.2.mp no))
      exact Or.inr ⟨y,by rw [hide,erase_eq_of_notMem z,k]⟩
  unfold drop
  simp only [cx,not_false_eq_true,true_and]
  rw [ballot_mass]
  have bound := rate_cap a.1 h.1 count
  by_cases m : width G q A x = 5
  · simpa only [← h.2.2.2,m,ne_eq,not_true_eq_false,ite_true,ite_false] using bound
  · simpa only [h.2.2.2.mp m,m,ite_true,ite_false] using bound

theorem Plan.risk (p : Plan G q A B E L) (bb : b ∈ B) (cl : b ∉ E 2)
    (sub : R ⊆ A.filter (G.Adj b)) (len : R.card = width G q B b - 1)
    (sp : ∀ x ∈ R, ∀ y ∈ R, ¬Link G A B (E 2) b x y) :
    mass (low (drop G q A (E 2) (hide L b)) R (q b - 1)) ≤ price (width G q B b) := by
  let U := R.filter fun x => x ∉ E 2 ∧ support G q A x
  have a (x) (h : x ∈ R) := mem_filter.mp (sub h)
  have v (x) (h : x ∈ U) : x ∈ R ∧ x ∉ E 2 ∧ support G q A x := mem_filter.mp h
  have c (x) (h : x ∈ U) : x ∉ E 1 := p.rest (v x h).2.1 (by decide)
  have u (x) (h : x ∈ U) := a x (v x h).1
  have d (x) (h : x ∈ U) := (v x h).2.2
  have sm : U.card ≤ 2 := p.two_supports bb (fun x h => (u x h).1) c
    (fun x h => (u x h).2) d
  have spec := p.toScreen.flip.width_spec bb cl
  rw [← spec.2.2.1]
  apply short_risk spec.1 len (inputs G q A (E 2) (hide L b)) (filter_subset ..) sm
  · exact fun x _ => drop_reads _ _ _ _ _ x
  · intro x hx nx y hy ne
    exact p.row_disjoint ne (a x hx).1 (a y hy).1 (a x hx).2 (a y hy).2
      (fun f => nx (mem_filter.mpr ⟨hx,f⟩)) (sp x hx y hy)
  · intro x hx nx
    have k := p.hidden_cap bb cl (a x hx).1 (a x hx).2
    rwa [ite_eq_right (fun f => nx (mem_filter.mpr ⟨hx,f⟩))] at k
  · intro x hx
    have k := p.hidden_cap bb cl (u x hx).1 (u x hx).2
    rwa [ite_eq_left (v x hx).2] at k
  · intro x hx y hy ne w
    exact p.exclusion (u x hx).1 (u y hy).1 (p.mates (u x hx).1 (u y hy).1
      (c x hx) (c y hy) (d x hx) (d y hy) ne bb (u x hx).2 (u y hy).2)

omit [Fintype V] in
theorem low_of_charge (G : SimpleGraph V) (q : V → ℕ) (A X : Finset V)
    (L : V → Finset V) (cl : b ∉ X) (sub : R ⊆ A.filter (G.Adj b))
    (f : charge G q A X L b u) (h : ¬red (u (tag b))) :
    low (drop G q A X (hide L b)) R (q b - 1) u := by
  have g : near G (keep G q A X L u) b < q b := (f.resolve_left cl).resolve_left h
  have k : (R.filter fun x => ¬drop G q A X (hide L b) x u) ⊆
      (keep G q A X L u).filter (G.Adj b) := by
    intro x hx
    obtain ⟨r,j⟩ := mem_filter.mp hx
    obtain ⟨xa,bx⟩ := mem_filter.mp (sub r)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨xa,fun d => j ((drop_hidden G q A X L x cl h).mp d)⟩,bx⟩
  exact Nat.le_sub_one_of_lt (lt_of_le_of_lt (card_le_card k) g)

def cost (G : SimpleGraph V) (q : V → ℕ) (B X : Finset V) (b : V) : ℚ :=
  if b ∈ X then 1 else 1/5 + 4/5 * price (width G q B b)

theorem Plan.bill (p : Plan G q A B E L) (bb : b ∈ B) :
    mass (charge G q A (E 2) L b) ≤ cost G q B (E 2) b := by
  unfold cost
  by_cases cl : b ∈ E 2
  · rw [ite_eq_left cl]
    exact mass_top _
  rw [ite_eq_right cl]
  have h := p.toScreen.flip.width_spec bb cl
  have hi := h.1.1
  have ht := h.2.1
  obtain ⟨R,sub,len,sp⟩ := p.separate bb cl (width G q B b - 1) (by omega)
  let f := fun u : Roll V => red (u (tag b))
  let bad := low (drop G q A (E 2) (hide L b)) R (q b - 1)
  have m : mass (charge G q A (E 2) L b) ≤ mass (fun u => if f u then True else bad u) := by
    apply mass_mono
    intro u z
    split
    · trivial
    · rename_i n
      exact low_of_charge G q A _ L cl sub z n
  have rd : Reads {tag b} f := simple_coord _ red
  have eq : mass f = 1/5 := by unfold f; rw [coordinate _ red,red_mass]
  have d := hidden_inputs G q A (E 2) R L b
  have r : Reads (⋃ x ∈ R, inputs G q A (E 2) (hide L b) x) bad :=
    reads_low (keys := inputs G q A (E 2) (hide L b))
      (fun x _ => drop_reads _ _ _ _ _ x) _
  rw [mass_choose f (fun _ => True) bad,independent rd.neg r d,mass_not] at m
  simp only [and_true,eq] at m
  have k : mass bad ≤ price (width G q B b) := p.risk bb cl sub len sp
  linarith only [m,k]

end
end QuotaGap

/-!
# A uniform linear saving below half the order

We sum two estimates in both orientations of a good cut. Either many
local exchanges can be packed, or nearly all vertices benefit from
the mark experiment. All constants are rational.
-/

namespace QuotaGap

open Finset QuotaDomination
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {q : V → ℕ}
  {A B X Y R T : Finset V} {v w x y z b : V}


open scoped BigOperators

variable [Fintype V] {E : ℕ → Finset V} {l : ℕ}

theorem Screen.direction (s : Screen G q A B E)
    (lower : ∀ D, Covers G q D → l ≤ D.card) :
    (l:ℚ) + ∑ x ∈ A, income G q A (E 2) x ≤
      A.card + ∑ b ∈ B, cost G q B (E 2) b := by
  obtain ⟨L,p⟩ := s.plan
  let f := drop G q A (E 2) L
  let g := charge G q A (E 2) L
  have each (u : Roll V) :
      (l:ℚ) + (A.filter fun x => f x u).card ≤
      (A.card:ℚ) + (B.filter fun b => g b u).card := by
    have a := (lower _ (p.covers u)).trans (card_union_le ..)
    have eq : (A.filter fun x => f x u).card + (keep G q A (E 2) L u).card = A.card :=
      card_filter_add_card_filter_not (fun x => f x u)
    exact_mod_cast (show l + (A.filter fun x => f x u).card ≤
      A.card + (B.filter fun b => g b u).card by
        change l ≤ (keep G q A (E 2) L u).card + (B.filter fun b => g b u).card at a
        omega)
  have e := expect_le_expect (s := univ) fun u _ => each u
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,Fintype.expect_const,
    mass_count A f,mass_count B g] at e
  have a : ∑ x ∈ A, mass (f x) = ∑ x ∈ A, income G q A (E 2) x :=
    sum_congr rfl fun _ h => p.drop_mass h
  have b : ∑ b ∈ B, mass (g b) ≤ ∑ b ∈ B, cost G q B (E 2) b :=
    sum_le_sum fun _ h => p.bill h
  rw [a] at e
  exact e.trans (add_le_add_right b _)

theorem Screen.balance (s : Screen G q A B E) :
    125 * (∑ x ∈ A, cost G q A (E 2) x) + A.card ≤
      125 * (∑ x ∈ A, income G q A (E 2) x) + 126 * ((A ∩ E 2).card:ℚ) := by
  have v (x) (h : x ∈ A) :
      125 * cost G q A (E 2) x + 1 ≤
      125 * income G q A (E 2) x + 126 * (if x ∈ E 2 then (1:ℚ) else 0) := by
    by_cases m : x ∈ E 2
    · norm_num [m,cost,income]
    · simp only [m,cost,income,ite_false]
      linarith only [saving (s.width_spec h m).1]
  have e := sum_le_sum v
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← sum_filter] at e
  simpa [filter_mem_eq_inter] using e

theorem Screen.estimate (s : Screen G q A B E)
    (lower : ∀ D, Covers G q D → l ≤ D.card) :
    250 * (l:ℚ) ≤ 124 * (A.card + (B.card:ℚ)) + 126 * ((E 2).card:ℚ) := by
  have dj : Disjoint (A ∩ E 2) (B ∩ E 2) := s.dis.mono inter_subset_left inter_subset_left
  have h : ((A ∩ E 2).card:ℚ) + (B ∩ E 2).card ≤ (E 2).card := by
    exact_mod_cast (show (A ∩ E 2).card + (B ∩ E 2).card ≤ (E 2).card by
      rw [← card_union_of_disjoint dj]
      exact card_le_card (union_subset inter_subset_right inter_subset_right))
  linarith only [h,s.direction lower,s.flip.direction lower,s.balance,s.flip.balance]

/-- The two estimates have opposite dependence on the packing size. -/
theorem bound_of_cut (g : Good G q A B)
    (lower : ∀ D, Covers G q D → l ≤ D.card) :
    4000000000 * l ≤ 1999999999 * Fintype.card V := by
  obtain ⟨P,p,a⟩ := packed G q A B
  obtain ⟨Q,r,b⟩ := packed G q B A
  let X := lost P ∪ lost Q
  have h : Hits G q A B X :=
    fun _ _ m d => a m (d.mono_right subset_union_left)
  have k : Hits G q B A X :=
    fun _ _ m d => b m (d.mono_right subset_union_right)
  have s := guarded g h k
  have z : ((zone G q A B X 2).card:ℚ) ≤ 68 * (P.card + (Q.card:ℚ)) := by
    exact_mod_cast (show (zone G q A B X 2).card ≤ 68 * (P.card + Q.card) by
      have x : X.card ≤ (lost P).card + (lost Q).card := card_union_le ..
      have := zone_small g X
      have := p.few
      have := r.few
      omega)
  have eq : Fintype.card V = A.card + B.card := by
    rw [← card_union_of_disjoint g.dis,g.full,card_univ]
  rw [eq]
  have a1 := p.estimate g lower 100000
  have a2 := r.estimate g.flip lower 100000
  have j := s.estimate lower
  exact_mod_cast (show 4000000000 * (l:ℚ) ≤ 1999999999 * (A.card + (B.card:ℚ)) by
    linarith only [j,z,a1,a2,Nat.cast_nonneg (α := ℚ) A.card,Nat.cast_nonneg (α := ℚ) B.card])

/-- Finite graphs with demands 0, 1, 2 have a uniform linear gap below
half when each positive demand has degree at least twice the demand plus one. -/
theorem uniform_saving (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → ℕ)
    (hd : ∀ v, q v ≤ 2 ∧ (0 < q v → 2 * q v < G.degree v)) :
    ∃ D : Finset V, Covers G q D ∧ 4000000000 * D.card ≤ 1999999999 * Fintype.card V := by
  obtain ⟨A,B,g⟩ := good_exists hd
  let C := univ.filter (Covers G q)
  have a : A ∈ C := mem_filter.mpr ⟨mem_univ _,g.covers⟩
  obtain ⟨D,m,lo⟩ := exists_min_image C card ⟨A,a⟩
  exact ⟨D,(mem_filter.mp m).2,bound_of_cut g (fun T h => lo T (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

theorem degree_five (G : SimpleGraph V) [DecidableRel G.Adj] (h : ∀ v, 5 ≤ G.degree v) :
    ∃ D : Finset V, (∀ v, v ∉ D → 2 ≤ near G D v) ∧
      4000000000 * D.card ≤ 1999999999 * Fintype.card V :=
  uniform_saving G (fun _ => 2) (fun v => ⟨le_rfl,fun _ => h v⟩)

end
end QuotaGap

theorem Conjectures.PaperProblems.UniformVectorDominationGap : (by
  classical
  exact
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ),
        (∀ v, r v ≤ 2 ∧ (0 < r v → 2 * r v < G.degree v)) →
        ∃ D : Finset V, C * (2 * D.card) + Fintype.card V ≤ C * Fintype.card V ∧
          ∀ v ∉ D, r v ≤ (D.filter (G.Adj v)).card) := by
  classical
  refine ⟨2000000000,by decide,?_⟩
  intro V _ G _ r h
  obtain ⟨D,c,d⟩ := QuotaGap.uniform_saving G r h
  refine ⟨D,by omega,fun v hv => ?_⟩
  have k := c v hv
  unfold QuotaDomination.near at k
  convert k using 2
  ext x
  simp
