import Mathlib

/-!
The purely combinatorial part of the minimal-pair argument. A vertex is an
observed literal and membership in its support is read as bit one.
-/

namespace PairMarks

variable {M R : Type*}

/-- The consequences of the seven-word trace missing just 001 used below. -/
structure MarkTrace (F : M → Set R) (x y z : M) : Prop where
  opposite : ∀ {r}, r ∉ F x → r ∉ F y → r ∉ F z
  row000 : ∃ r, r ∉ F x ∧ r ∉ F y ∧ r ∉ F z
  row010 : ∃ r, r ∉ F x ∧ r ∈ F y ∧ r ∉ F z
  row100 : ∃ r, r ∈ F x ∧ r ∉ F y ∧ r ∉ F z
  row110 : ∃ r, r ∈ F x ∧ r ∈ F y ∧ r ∉ F z
  row011 : ∃ r, r ∉ F x ∧ r ∈ F y ∧ r ∈ F z

/-- Supports, edges and the candidate selection rule for a single sample. -/
structure MarkSystem (F : M → Set R) (Adj Cand : M → M → Prop)
    (Err : M → M → M → Prop) : Prop where
  adj_symm : ∀ {x y}, Adj x y → Adj y x
  adj_ne : ∀ {x y}, Adj x y → x ≠ y
  missed : ∀ {x y r}, x ≠ y → r ∉ F x → r ∉ F y → Adj x y
  forced : ∀ {u v b}, Adj u v → F u ∩ F v ⊆ F b → u ≠ b → Adj u b
  cand_symm : ∀ {x y}, Cand x y → Cand y x
  cand_edge : ∀ {x y}, Cand x y → Adj x y
  below : ∀ {x y}, Adj x y → ∃ u v, Cand u v ∧ F u ∩ F v ⊆ F x ∩ F y
  trace : ∀ {x y z}, Cand x y → Err x y z → MarkTrace F x y z

/-- The two local tests over a failed triangle. The first adds at most two
common neighbors. The second needs just one. For candidates defined by
minimal support, local minimality of the indicated side suffices in the
second test, since its support must then equal that of the candidate. -/
structure MarkTests (F : M → Set R) (Adj Cand : M → M → Prop)
    (Err : M → M → M → Prop) : Prop where
  flip : ∀ {x y z u v}, Cand x y → Err x y z → (u = v ∨ Adj u v) →
    (Adj u x ∧ Adj u y ∧ Adj u z) → (Adj v x ∧ Adj v y ∧ Adj v z) →
    ∃ r, r ∉ F x ∧ r ∉ F y ∧ r ∉ F z ∧ r ∈ F u ∧ r ∈ F v
  wing : ∀ {x y z w v}, Cand x y → Err x y z →
    (Adj w x ∧ Adj w y ∧ Adj w z) → (v = x ∨ v = y ∨ v = z) → Cand w v →
    (F w ∩ F v ⊆ F x ∩ F z → Cand x z) ∧
    (F w ∩ F v ⊆ F y ∩ F z → Cand y z)

/-- A single common neighbor must survive the full flip. For two
neighbors the descent only requires a row missing the third observation. -/
structure DescentTests (F : M → Set R) (Adj Cand : M → M → Prop)
    (Err : M → M → M → Prop) : Prop where
  flip : ∀ {x y z w}, Cand x y → Err x y z → (Adj w x ∧ Adj w y ∧ Adj w z) →
    ∃ r, r ∉ F x ∧ r ∉ F y ∧ r ∉ F z ∧ r ∈ F w
  joint : ∀ {x y z u v}, Cand x y → Err x y z → Adj u v →
    (Adj u x ∧ Adj u y ∧ Adj u z) → (Adj v x ∧ Adj v y ∧ Adj v z) →
    ∃ r, r ∉ F z ∧ r ∈ F u ∧ r ∈ F v
  wing : ∀ {x y z w v}, Cand x y → Err x y z →
    (Adj w x ∧ Adj w y ∧ Adj w z) → (v = x ∨ v = y ∨ v = z) → Cand w v →
    (F w ∩ F v ⊆ F x ∩ F z → Cand x z) ∧
    (F w ∩ F v ⊆ F y ∩ F z → Cand y z)

variable {F : M → Set R} {Adj Cand : M → M → Prop} {Err : M → M → M → Prop}
  {x y z u v : M}

private def Outside (x y z u : M) : Prop := u ≠ x ∧ u ≠ y ∧ u ≠ z

/-- A row missing the triangle automatically matches every outside vertex
that is not adjacent to the entire triangle. -/
private theorem outside_bit (D : MarkSystem F Adj Cand Err) (o : Outside x y z u)
    (h : ¬ (Adj u x ∧ Adj u y ∧ Adj u z)) {r : R}
    (a : r ∉ F x) (b : r ∉ F y) (c : r ∉ F z) : r ∈ F u := by
  by_contra n
  exact h ⟨D.missed o.1 n a, D.missed o.2.1 n b, D.missed o.2.2 n c⟩

private theorem flip_outside (D : MarkSystem F Adj Cand Err) (T : DescentTests F Adj Cand Err)
    (k : Cand x y) (e : Err x y z) (ou : Outside x y z u) :
    ∃ r, r ∉ F x ∧ r ∉ F y ∧ r ∉ F z ∧ r ∈ F u := by
  by_cases hu : Adj u x ∧ Adj u y ∧ Adj u z
  · exact T.flip k e hu
  obtain ⟨r, a, b, c⟩ := (D.trace k e).row000
  exact ⟨r, a, b, c, outside_bit D ou hu a b c⟩

/-- A key forcing the third point must meet the original triangle. -/
private theorem meets (D : MarkSystem F Adj Cand Err) (T : DescentTests F Adj Cand Err)
    (k : Cand x y) (e : Err x y z) (l : Cand u v) (sub : F u ∩ F v ⊆ F z) :
    (u = x ∨ u = y ∨ u = z) ∨ (v = x ∨ v = y ∨ v = z) := by
  by_contra h
  have ou : Outside x y z u :=
    ⟨fun a => h (.inl (.inl a)), fun a => h (.inl (.inr (.inl a))),
      fun a => h (.inl (.inr (.inr a)))⟩
  have ov : Outside x y z v :=
    ⟨fun a => h (.inr (.inl a)), fun a => h (.inr (.inr (.inl a))),
      fun a => h (.inr (.inr (.inr a)))⟩
  by_cases hu : Adj u x ∧ Adj u y ∧ Adj u z
  · by_cases hv : Adj v x ∧ Adj v y ∧ Adj v z
    · obtain ⟨_, c, d, f⟩ := T.joint k e (D.cand_edge l) hu hv
      exact c (sub ⟨d, f⟩)
    obtain ⟨_, a, b, c, d⟩ := T.flip k e hu
    exact c (sub ⟨d, outside_bit D ov hv a b c⟩)
  obtain ⟨_, a, b, c, d⟩ := flip_outside D T k e ov
  exact c (sub ⟨outside_bit D ou hu a b c, d⟩)

private theorem not_candidate (D : MarkSystem F Adj Cand Err)
    (fail : ∀ {i j}, Cand i j → ∃ w, Err i j w)
    (avoid : ∀ w, w ≠ u → w ≠ v → ∃ r, r ∉ F u ∧ r ∉ F v ∧ r ∈ F w) :
    ¬ Cand u v := by
  intro k
  obtain ⟨w, e⟩ := fail k
  obtain ⟨_, a, b, c⟩ := (D.trace k e).row110
  obtain ⟨_, d, f, g⟩ := avoid w (fun h => c (h.symm ▸ a)) (fun h => c (h.symm ▸ b))
  exact (D.trace k e).opposite d f g

private theorem no_sides (D : MarkSystem F Adj Cand Err) (T : DescentTests F Adj Cand Err)
    (fail : ∀ {i j}, Cand i j → ∃ w, Err i j w)
    (k : Cand x y) (e : Err x y z) : ¬ Cand x z ∧ ¬ Cand y z := by
  constructor
  · apply not_candidate D fail
    intro w wx wz
    by_cases wy : w = y
    · subst w
      obtain ⟨r, a, b, c⟩ := (D.trace k e).row010
      exact ⟨r, a, c, b⟩
    have o : Outside x y z w := ⟨wx, wy, wz⟩
    obtain ⟨r, a, _, c, d⟩ := flip_outside D T k e o
    exact ⟨r, a, c, d⟩
  · apply not_candidate D fail
    intro w wy wz
    by_cases wx : w = x
    · subst w
      obtain ⟨r, a, b, c⟩ := (D.trace k e).row100
      exact ⟨r, b, c, a⟩
    have o : Outside x y z w := ⟨wx, wy, wz⟩
    obtain ⟨r, _, b, c, d⟩ := flip_outside D T k e o
    exact ⟨r, b, c, d⟩

/-- Descending along xz keeps z and replaces x by a vertex not adjacent to y. -/
private theorem descend (D : MarkSystem F Adj Cand Err) (T : DescentTests F Adj Cand Err)
    (fail : ∀ {i j}, Cand i j → ∃ w, Err i j w)
    (k : Cand x y) (e : Err x y z) :
    ∃ w, Cand z w ∧ F z ∩ F w ⊆ F x ∧ Adj w x ∧ ¬ Adj w y := by
  have tr := D.trace k e
  obtain ⟨_, hx, _, hz⟩ := tr.row110
  obtain ⟨_, mx, _, mz⟩ := tr.row000
  have xz := D.missed (x := x) (y := z) (fun h => hz (h ▸ hx)) mx mz
  have no := (no_sides D T fail k e).1
  obtain ⟨u, v, l, sub, mem⟩ :
      ∃ u v, Cand u v ∧ F u ∩ F v ⊆ F x ∩ F z ∧ (v = x ∨ v = y ∨ v = z) := by
    obtain ⟨a, b, c, s⟩ := D.below xz
    rcases meets D T k e c (fun _ h => (s h).2) with h | h
    · exact ⟨b, a, D.cand_symm c, fun _ t => s ⟨t.2, t.1⟩, h⟩
    exact ⟨a, b, c, s, h⟩
  have uv := D.cand_edge l
  obtain ⟨_, a, b, c⟩ := tr.row110
  obtain ⟨_, d, f, g⟩ := tr.row011
  have ux : u ≠ x := by
    intro h
    subst u
    rcases mem with h | h | h <;> subst v
    · exact D.adj_ne uv rfl
    · exact c (sub ⟨a, b⟩).2
    · exact no l
  have uz : u ≠ z := by
    intro h
    subst u
    rcases mem with h | h | h <;> subst v
    · exact no (D.cand_symm l)
    · exact d (sub ⟨g, f⟩).1
    · exact D.adj_ne uv rfl
  have ax := D.forced uv (fun _ h => (sub h).1) ux
  have az := D.forced uv (fun _ h => (sub h).2) uz
  have ny : ¬ Adj u y := fun ay => no ((T.wing k e ⟨ax, ay, az⟩ mem l).1 sub)
  rcases mem with h | h | h <;> subst v
  · have ne : u ≠ y := by
      intro h
      subst u
      exact c (sub ⟨b, a⟩).2
    obtain ⟨_, i, j, m⟩ := tr.row100
    exact (ny (D.missed ne (fun n => m (sub ⟨n, i⟩).2) j)).elim
  · exact (ny uv).elim
  · exact ⟨u, D.cand_symm l, fun _ t => (sub ⟨t.2, t.1⟩).1, ax, ny⟩

/-- Descent with only the third literal missed at disjoint edges. -/
theorem mark_descent_weak (D : MarkSystem F Adj Cand Err) (T : DescentTests F Adj Cand Err)
    (edge : ∃ x y, Adj x y) : ∃ x y, Cand x y ∧ ∀ z, ¬ Err x y z := by
  by_contra h
  have fail : ∀ {i j}, Cand i j → ∃ w, Err i j w := by
    intro i j l
    by_contra n
    exact h ⟨i, j, l, fun w e => n ⟨w, e⟩⟩
  obtain ⟨i, j, a⟩ := edge
  obtain ⟨x, y, k, _⟩ := D.below a
  obtain ⟨z, e⟩ := fail k
  obtain ⟨w, l, s, wx, wy⟩ := descend D T fail k e
  obtain ⟨p, ep⟩ := fail l
  obtain ⟨_, rz, rw, rp⟩ := (D.trace l ep).row110
  have px : p ≠ x := fun t => rp (t.symm ▸ s ⟨rz, rw⟩)
  have pz : p ≠ z := fun t => rp (t.symm ▸ rz)
  have py : p ≠ y := by
    intro t
    subst p
    obtain ⟨_, _, mw, my⟩ := (D.trace l ep).row000
    exact wy (D.missed (fun t => rp (t ▸ rw)) mw my)
  obtain ⟨q, m, sub, _, qw⟩ := descend D T fail l ep
  have qy : q = y := by
    rcases meets D T k e m sub with (t | t | t) | (t | t | t)
    · exact (px t).elim
    · exact (py t).elim
    · exact (pz t).elim
    · exact (qw (t.symm ▸ D.adj_symm wx)).elim
    · exact t
    · exact (qw (t.symm ▸ D.cand_edge l)).elim
  subst q
  obtain ⟨_, mx, hy, mz⟩ := (D.trace k e).row010
  have ax := D.missed px (fun np => mz (sub ⟨np, hy⟩)) mx
  have az := D.forced (D.cand_edge m) sub pz
  have cyz := (T.wing k e ⟨ax, D.cand_edge m, az⟩ (.inr (.inl rfl)) m).2
    (fun _ t => ⟨t.2, sub t⟩)
  exact (no_sides D T fail k e).2 cyz

/-- The original simultaneous flip gives both witness requirements. -/
theorem mark_descent_local (D : MarkSystem F Adj Cand Err) (T : MarkTests F Adj Cand Err)
    (edge : ∃ x y, Adj x y) : ∃ x y, Cand x y ∧ ∀ z, ¬ Err x y z := by
  apply mark_descent_weak D _ edge
  refine ⟨?_, ?_, T.wing⟩
  · intro x y z w k e hw
    obtain ⟨r, a, b, c, d, _⟩ := T.flip k e (.inl rfl) hw hw
    exact ⟨r, a, b, c, d⟩
  · intro x y z u v k e uv hu hv
    obtain ⟨r, _, _, c, d, f⟩ := T.flip k e (.inr uv) hu hv
    exact ⟨r, c, d, f⟩

/-- In particular, no additional tests are needed when each failed triangle
has no common neighbor. -/
theorem mark_descent (D : MarkSystem F Adj Cand Err)
    (isolated : ∀ {x y z w}, Cand x y → Err x y z → Adj w x → Adj w y → Adj w z → False)
    (edge : ∃ x y, Adj x y) : ∃ x y, Cand x y ∧ ∀ z, ¬ Err x y z := by
  apply mark_descent_local D _ edge
  constructor
  · intro x y z u v k e _ h _
    exact (isolated k e h.1 h.2.1 h.2.2).elim
  · intro x y z w v k e h _ _
    exact (isolated k e h.1 h.2.1 h.2.2).elim

end PairMarks

namespace PairMarks

variable {R : Type}

/-- An edge has a witness missing both of its distinct endpoints. -/
def Edge (A B : Set R) : Prop :=
  A ≠ B ∧ ∃ r, r ∉ A ∧ r ∉ B

/-- A candidate has inclusion-minimal intersection among edges on the family. -/
def Candidate (M : Set (Set R)) (A B : Set R) : Prop :=
  A ∈ M ∧ B ∈ M ∧ Edge A B ∧
    ∀ U ∈ M, ∀ V ∈ M, Edge U V → U ∩ V ⊆ A ∩ B → A ∩ B ⊆ U ∩ V

/-- Membership patterns on these three supports realize precisely the words
other than 001. -/
def Seven (A B C : Set R) : Prop :=
  MarkTrace id A B C ∧ (∃ r, r ∈ A ∧ r ∉ B ∧ r ∈ C) ∧
    (∃ r, r ∈ A ∧ r ∈ B ∧ r ∈ C)

variable {M : Set (Set R)} {A B : Set R}

private theorem edge_swap (e : Edge A B) : Edge B A := by
  obtain ⟨ne, r, a, b⟩ := e
  exact ⟨ne.symm, r, b, a⟩

private theorem candidate_swap (k : Candidate M A B) : Candidate M B A := by
  obtain ⟨a, b, e, h⟩ := k
  refine ⟨b, a, edge_swap e, ?_⟩
  rw [Set.inter_comm B A]
  exact h

private theorem candidate_below (finite : M.Finite) (a : A ∈ M) (b : B ∈ M)
    (e : Edge A B) : ∃ U V, Candidate M U V ∧ U ∩ V ⊆ A ∩ B := by
  let S : Set (Set R × Set R) := {p | p.1 ∈ M ∧ p.2 ∈ M ∧ Edge p.1 p.2 ∧
    p.1 ∩ p.2 ⊆ A ∩ B}
  have small : S.Finite := (finite.prod finite).subset fun _ h => ⟨h.1, h.2.1⟩
  have somePair : S.Nonempty := ⟨(A, B), a, b, e, Set.Subset.rfl⟩
  obtain ⟨⟨U, V⟩, ⟨hu, hv, uv, sub⟩, minimal⟩ :=
    Set.Finite.exists_minimalFor (fun p : Set R × Set R => p.1 ∩ p.2) S small somePair
  refine ⟨U, V, ⟨hu, hv, uv, ?_⟩, sub⟩
  intro X hx Y hy xy incl
  exact minimal (j := (X, Y)) ⟨hx, hy, xy, incl.trans sub⟩ incl

/-- For an antichain, a third support forced by an edge is adjacent to each
endpoint. Otherwise one of the endpoints itself forces the third support. -/
private theorem forced_edge (anti : ∀ A ∈ M, ∀ B ∈ M, A ⊆ B → A = B)
    {C : Set R} (b : B ∈ M) (c : C ∈ M) (e : Edge A B)
    (sub : A ∩ B ⊆ C) (ne : A ≠ C) : Edge A C := by
  refine ⟨ne, ?_⟩
  by_contra h
  have bc : B ⊆ C := by
    intro r rb
    by_contra miss
    exact h ⟨r, fun ra => miss (sub ⟨ra, rb⟩), miss⟩
  rw [← anti B b C c bc] at h
  exact h e.2

/-- The edge order on a finite antichain supplies the abstract descent
system for any error predicate implying the necessary trace data. -/
theorem support_system (finite : M.Finite)
    (anti : ∀ A ∈ M, ∀ B ∈ M, A ⊆ B → A = B)
    {Err : ↥M → ↥M → ↥M → Prop}
    (trace : ∀ {x y z}, Err x y z → MarkTrace id x.val y.val z.val) :
    MarkSystem (fun x : ↥M => x.val) (fun x y => Edge x.val y.val)
      (fun x y => Candidate M x.val y.val) Err := by
  constructor
  · intro x y e
    exact edge_swap e
  · intro x y e h
    exact e.1 (congrArg Subtype.val h)
  · intro x y r ne mx my
    exact ⟨fun h => ne (Subtype.ext h), r, mx, my⟩
  · intro u v w e sub ne
    exact forced_edge anti v.property w.property e sub (fun h => ne (Subtype.ext h))
  · intro x y k
    exact candidate_swap k
  · intro x y k
    exact k.2.2.1
  · intro x y e
    obtain ⟨U, V, k, sub⟩ := candidate_below finite x.property y.property e
    exact ⟨⟨U, k.1⟩, ⟨V, k.2.1⟩, k, sub⟩
  · intro x y z _ h
    have t := trace h
    exact ⟨t.opposite, t.row000, t.row010, t.row100, t.row110, t.row011⟩

/-- Select a candidate with no seven-word obstruction at a third support
when such triples have no common neighbor. -/
theorem select_isolated (finite : M.Finite)
    (anti : ∀ A ∈ M, ∀ B ∈ M, A ⊆ B → A = B)
    (edge : ∃ A ∈ M, ∃ B ∈ M, Edge A B)
    (isolated : ∀ A ∈ M, ∀ B ∈ M, ∀ C ∈ M, ∀ T ∈ M, Seven A B C →
      Edge T A → Edge T B → Edge T C → False) :
    ∃ A B, Candidate M A B ∧ ∀ C ∈ M, ¬ Seven A B C := by
  let F : ↥M → Set R := fun U => U.val
  let adj : ↥M → ↥M → Prop := fun U V => Edge (F U) (F V)
  let cand : ↥M → ↥M → Prop := fun U V => Candidate M (F U) (F V)
  let err : ↥M → ↥M → ↥M → Prop := fun U V W => Seven (F U) (F V) (F W)
  have D : MarkSystem F adj cand err := support_system finite anti fun h => h.1
  have noFourth : ∀ {x y z w}, cand x y → err x y z →
      adj w x → adj w y → adj w z → False := by
    intro x y z w _ h a b c
    exact isolated _ x.property _ y.property _ z.property _ w.property h a b c
  obtain ⟨U, hu, V, hv, e⟩ := edge
  obtain ⟨x, y, k, ok⟩ := mark_descent D noFourth ⟨⟨U, hu⟩, ⟨V, hv⟩, e⟩
  exact ⟨F x, F y, k, fun C hc => ok ⟨C, hc⟩⟩

end PairMarks

namespace PairMarks

variable {R L : Type}

/-- The inclusion-minimal members of a family of supports. -/
def Small (U : Set (Set R)) : Set (Set R) :=
  {A | A ∈ U ∧ ∀ B ∈ U, B ⊆ A → B = A}

variable {U : Set (Set R)}

theorem small_finite (h : U.Finite) : (Small U).Finite :=
  h.subset fun _ a => a.1

theorem small_anti : ∀ A ∈ Small U, ∀ B ∈ Small U, A ⊆ B → A = B :=
  fun A a _ b sub => b.2 A a.1 sub

theorem small_below (h : U.Finite) {A : Set R} (a : A ∈ U) :
    ∃ B ∈ Small U, B ⊆ A := by
  let V := {B | B ∈ U ∧ B ⊆ A}
  have finite : V.Finite := h.subset fun _ b => b.1
  obtain ⟨B, ⟨b, sub⟩, minimal⟩ := finite.exists_minimal ⟨A, a, Set.Subset.rfl⟩
  refine ⟨B, ⟨b, ?_⟩, sub⟩
  intro C c incl
  exact Set.Subset.antisymm incl (minimal ⟨c, incl.trans sub⟩ incl)

/-- A unique minimal support forces every observation. Its representative
can be paired with a second point even if the supports coincide. -/
theorem small_pair (S : Finset L) (F : L → Set R) (size : 2 ≤ S.card) :
    let U := F '' (S : Set L)
    (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∀ z ∈ S, F x ⊆ F z) ∨
      ∃ A ∈ Small U, ∃ B ∈ Small U, A ≠ B := by
  let U := F '' (S : Set L)
  have finite : U.Finite := S.finite_toSet.image F
  obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp (show 1 < S.card from size)
  obtain ⟨A, hA, _⟩ := small_below finite (A := F a) ⟨a, ha, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hA.1
  by_cases many : ∃ B ∈ Small U, F x ≠ B
  · exact Or.inr ⟨F x, hA, many⟩
  have least : ∀ z ∈ S, F x ⊆ F z := by
    intro z hz
    obtain ⟨B, hB, sub⟩ := small_below finite (A := F z) ⟨z, hz, rfl⟩
    have eq : F x = B := by
      by_contra h
      exact many ⟨B, hB, h⟩
    exact eq.symm ▸ sub
  by_cases ax : x = a
  · exact Or.inl ⟨x, hx, b, hb, fun e => ne (ax.symm.trans e), least⟩
  · exact Or.inl ⟨x, hx, a, ha, ax, least⟩

end PairMarks
