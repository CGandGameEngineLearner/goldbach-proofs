import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Image

namespace FourthPointCounterexample

private abbrev X := Fin 6
private abbrev R := Fin 10
private abbrev A := Fin 15
private abbrev T := Bool × Bool × Bool
private abbrev Q := Bool × Bool × Bool × Bool
private abbrev Decoder := Bool → Bool → Set T → Set (Set Q) → Bool

-- The ten triangles of the six-vertex triangulation of the projective plane.
private def row (r : R) : X → Bool :=
  match r.val with
  | 0 => fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)
  | 1 => fun x => decide (x = 0 ∨ x = 1 ∨ x = 5)
  | 2 => fun x => decide (x = 0 ∨ x = 2 ∨ x = 3)
  | 3 => fun x => decide (x = 0 ∨ x = 3 ∨ x = 4)
  | 4 => fun x => decide (x = 0 ∨ x = 4 ∨ x = 5)
  | 5 => fun x => decide (x = 1 ∨ x = 2 ∨ x = 4)
  | 6 => fun x => decide (x = 1 ∨ x = 3 ∨ x = 4)
  | 7 => fun x => decide (x = 1 ∨ x = 3 ∨ x = 5)
  | 8 => fun x => decide (x = 2 ∨ x = 3 ∨ x = 5)
  | _ => fun x => decide (x = 2 ∨ x = 4 ∨ x = 5)

private def C : Set (X → Bool) := Set.range row

private def tr (i j k : X) : Set T :=
  {v | ∃ f ∈ C, (f i, f j, f k) = v}

private def quad (i j k l : X) : Set Q :=
  {v | ∃ f ∈ C, (f i, f j, f k, f l) = v}

private def views (i j k : X) : Set (Set Q) :=
  {V | ∃ l : X, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ V = quad i j k l}

private def predAt (d : Decoder) (a b : Bool) (i j k : X) : Bool :=
  d a b (tr i j k) (views i j k)

private def SymmetricRule (d : Decoder) : Prop :=
  ∀ a b U W, d a b U W = d b a
    {u | (u.2.1,u.1,u.2.2) ∈ U}
    {V | {v : Q | (v.2.1,v.1,v.2.2) ∈ V} ∈ W}

private def Works (d : Decoder) : Prop :=
  ∀ f ∈ C, ∀ S : Finset X, 2 ≤ S.card →
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ k ∈ S, k ≠ i → k ≠ j →
      predAt d (f i) (f j) i j k = f k

-- Each triple omits one of the two constant labelings.
private theorem missing :
    ∀ i j k : X, i ≠ j → i ≠ k → j ≠ k →
      ∃ b : Bool, ∀ r : R, (row r i, row r j, row r k) ≠ (b, b, b) := by
  decide +kernel

private theorem vc : ∀ i j k : X, i ≠ j → i ≠ k → j ≠ k → tr i j k ≠ Set.univ := by
  intro i j k hij hik hjk he
  obtain ⟨b, hb⟩ := missing i j k hij hik hjk
  have hm : (b, b, b) ∈ tr i j k := by rw [he]; exact Set.mem_univ _
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hm
  exact hb r hr

-- Paired tables for involutions of the vertices and their induced action on rows.
private def onX (a b c d e f : X) (x : X) : X :=
  match x.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

private def onR (a b c d e f g h i j : R) (x : R) : R :=
  match x.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h
  | 8 => i
  | _ => j

private def vertex (r : A) : X → X :=
  match r.val with
  | 0 => onX 0 1 5 4 3 2
  | 1 => onX 0 2 1 5 4 3
  | 2 => onX 0 3 2 1 5 4
  | 3 => onX 0 4 3 2 1 5
  | 4 => onX 0 5 4 3 2 1
  | 5 => onX 1 0 2 4 3 5
  | 6 => onX 1 0 5 3 4 2
  | 7 => onX 2 1 0 3 5 4
  | 8 => onX 2 3 0 1 4 5
  | 9 => onX 3 1 4 0 2 5
  | 10 => onX 3 5 2 0 4 1
  | 11 => onX 4 1 2 5 0 3
  | 12 => onX 4 2 1 3 0 5
  | 13 => onX 5 1 3 2 4 0
  | _ => onX 5 4 2 3 1 0

private def relabel (r : A) : R → R :=
  match r.val with
  | 0 => onR 1 0 4 3 2 7 6 5 9 8
  | 1 => onR 0 2 1 4 3 5 9 8 7 6
  | 2 => onR 2 3 0 1 4 8 7 6 5 9
  | 3 => onR 3 4 2 0 1 6 5 9 8 7
  | 4 => onR 4 1 3 2 0 9 8 7 6 5
  | 5 => onR 0 1 5 6 7 2 3 4 9 8
  | 6 => onR 1 0 7 6 5 4 3 2 8 9
  | 7 => onR 0 5 2 8 9 1 7 6 3 4
  | 8 => onR 2 8 0 5 9 3 6 7 1 4
  | 9 => onR 6 7 3 2 8 5 0 1 4 9
  | 10 => onR 8 7 2 3 6 9 4 1 0 5
  | 11 => onR 5 6 9 4 3 0 1 7 8 2
  | 12 => onR 5 9 6 3 4 0 2 8 7 1
  | 13 => onR 7 1 8 9 4 6 5 0 2 3
  | _ => onR 9 4 8 7 1 5 6 3 2 0

private theorem isInvolution : ∀ s : A, ∀ x : X, vertex s (vertex s x) = x := by
  decide +kernel

private theorem preserves :
    ∀ s : A, ∀ r : R, ∀ x : X, row (relabel s r) x = row r (vertex s x) := by
  decide +kernel

private theorem exchange :
    ∀ i j k : X, i ≠ j → i ≠ k → j ≠ k →
      ∃ s : A, vertex s i = j ∧ vertex s k = k := by
  decide +kernel

private theorem closed (s : A) {f : X → Bool} (hf : f ∈ C) :
    (fun x => f (vertex s x)) ∈ C := by
  obtain ⟨r, rfl⟩ := hf
  exact ⟨relabel s r, funext (preserves s r)⟩

private theorem trSub (s : A) (i j k : X) :
    tr (vertex s i) (vertex s j) (vertex s k) ⊆ tr i j k := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨_, closed s hf, rfl⟩

private theorem trInv (s : A) (i j k : X) :
    tr (vertex s i) (vertex s j) (vertex s k) = tr i j k := by
  apply Set.Subset.antisymm (trSub s i j k)
  simpa only [isInvolution] using trSub s (vertex s i) (vertex s j) (vertex s k)

private theorem quadSub (s : A) (i j k l : X) :
    quad (vertex s i) (vertex s j) (vertex s k) (vertex s l) ⊆ quad i j k l := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨_, closed s hf, rfl⟩

private theorem quadInv (s : A) (i j k l : X) :
    quad (vertex s i) (vertex s j) (vertex s k) (vertex s l) = quad i j k l := by
  apply Set.Subset.antisymm (quadSub s i j k l)
  simpa only [isInvolution] using
    quadSub s (vertex s i) (vertex s j) (vertex s k) (vertex s l)

-- The fourth point moves by the same involution. Its identity is forgotten by views.
private theorem viewsSub (s : A) (i j k : X) :
    views i j k ⊆ views (vertex s i) (vertex s j) (vertex s k) := by
  rintro _ ⟨l, hli, hlj, hlk, rfl⟩
  have inj : Function.Injective (vertex s) := by
    intro x y e
    simpa only [isInvolution] using congrArg (vertex s) e
  exact ⟨vertex s l, fun e => hli (inj e), fun e => hlj (inj e),
    fun e => hlk (inj e), (quadInv s i j k l).symm⟩

private theorem viewsInv (s : A) (i j k : X) :
    views (vertex s i) (vertex s j) (vertex s k) = views i j k := by
  refine Set.Subset.antisymm ?_ (viewsSub s i j k)
  simpa only [isInvolution] using viewsSub s (vertex s i) (vertex s j) (vertex s k)

private theorem predInv (d : Decoder) (a b : Bool) (s : A) (i j k : X) :
    predAt d a b (vertex s i) (vertex s j) (vertex s k) = predAt d a b i j k :=
  congrArg₂ (d a b) (trInv s i j k) (viewsInv s i j k)

private theorem firstTwo (d : Decoder) (a b : Bool) {i j k : X}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    predAt d a b j i k = predAt d a b i j k := by
  obtain ⟨s, hi, hk⟩ := exchange i j k hij hik hjk
  have hj : vertex s j = i := by rw [← hi, isInvolution]
  simpa only [hi, hj, hk] using predInv d a b s i j k

private theorem lastTwo (d : Decoder) (a b : Bool) {i j k : X}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    predAt d a b i k j = predAt d a b i j k := by
  obtain ⟨s, hj, hi⟩ := exchange j k i hjk hij.symm hik.symm
  have hk : vertex s k = j := by rw [← hj, isInvolution]
  simpa only [hi, hj, hk] using predInv d a b s i j k

private def swapQ (V : Set Q) : Set Q := {v | (v.2.1, v.1, v.2.2) ∈ V}

private theorem swapQuad (i j k l : X) : swapQ (quad i j k l) = quad j i k l := by
  apply Set.ext
  rintro ⟨a, b, c, e⟩
  constructor <;> rintro ⟨f, hf, he⟩ <;>
    exact ⟨f, hf, congrArg (fun v : Q => (v.2.1, v.1, v.2.2)) he⟩

private theorem swapViews (i j k : X) :
    {V | swapQ V ∈ views i j k} = views j i k := by
  apply Set.ext
  intro V
  constructor
  · rintro ⟨l, hi, hj, hk, he⟩
    exact ⟨l, hj, hi, hk, (congrArg swapQ he).trans (swapQuad i j k l)⟩
  · rintro ⟨l, hj, hi, hk, he⟩
    exact ⟨l, hi, hj, hk, (congrArg swapQ he).trans (swapQuad j i k l)⟩

private theorem swapTr (i j k : X) :
    {u : T | (u.2.1, u.1, u.2.2) ∈ tr i j k} = tr j i k := by
  apply Set.ext
  rintro ⟨a, b, c⟩
  constructor <;> rintro ⟨f, hf, he⟩ <;>
    exact ⟨f, hf, congrArg (fun v : T => (v.2.1, v.1, v.2.2)) he⟩

private theorem reversePrediction {d : Decoder} (hs : SymmetricRule d)
    (a b : Bool) (i j k : X) :
    predAt d a b i j k = predAt d b a j i k :=
  (hs a b (tr i j k) (views i j k)).trans
    (congrArg₂ (d b a) (swapTr i j k) (swapViews i j k))

-- On a three-point sample, all three possible choices see the same projections.
private theorem three {d : Decoder} (hs : SymmetricRule d) (hw : Works d)
    (f : X → Bool) (hf : f ∈ C) {i j k : X}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    predAt d (f i) (f j) i j k = f k ∨
    predAt d (f i) (f k) i j k = f j ∨
    predAt d (f j) (f k) i j k = f i := by
  let S : Finset X := {i, j, k}
  have hsize : 2 ≤ S.card := by simp [S, hij, hik, hjk]
  let ok (x y : X) := ∀ z ∈ S, z ≠ x → z ≠ y → predAt d (f x) (f y) x y z = f z
  have rev {x y : X} (h : ok x y) : ok y x := by
    intro z hz hzy hzx
    exact (reversePrediction hs (f y) (f x) y x z).trans (h z hz hzx hzy)
  have options : ok i j ∨ ok i k ∨ ok j k := by
    obtain ⟨x, hx, y, hy, hne, hv⟩ := hw f hf S hsize
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst x <;> subst y
    · exact (hne rfl).elim
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inl (rev hv)
    · exact (hne rfl).elim
    · exact Or.inr (Or.inr hv)
    · exact Or.inr (Or.inl (rev hv))
    · exact Or.inr (Or.inr (rev hv))
    · exact (hne rfl).elim
  rcases options with h | h | h
  · exact Or.inl (h k (by simp [S]) hik.symm hjk.symm)
  · exact Or.inr (Or.inl ((lastTwo d (f i) (f k) hij hik hjk).symm.trans
      (h j (by simp [S]) hij.symm hjk)))
  · have e := (lastTwo d (f j) (f k) hij.symm hjk hik).trans
      (firstTwo d (f j) (f k) hij hik hjk)
    exact Or.inr (Or.inr (e.symm.trans (h i (by simp [S]) hij hik)))

private abbrev labels (i j k : X) (a b : Bool) : Prop :=
  ∃ r : R, row r i = a ∧ row r j = a ∧ row r k = b

-- The constant sample forces d(a,a) = a. Then the sample (a,a,b) forces d(a,b) = a.
private theorem forced {d : Decoder} (hs : SymmetricRule d) (hw : Works d)
    {i j k : X} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b : Bool} (haa : labels i j k a a) (hab : labels i j k a b) :
    predAt d a b i j k = a := by
  obtain ⟨r, hri, hrj, hrk⟩ := haa
  have h := three hs hw (row r) ⟨r, rfl⟩ hij hik hjk
  rw [hri, hrj, hrk] at h
  have ha : predAt d a a i j k = a := h.elim id (fun e => e.elim id id)
  obtain ⟨s, hsi, hsj, hsk⟩ := hab
  have g := three hs hw (row s) ⟨s, rfl⟩ hij hik hjk
  rw [hsi, hsj, hsk] at g
  rcases g with e | e | e
  · have hab' := ha.symm.trans e
    rw [← hab']
    exact ha
  · exact e
  · exact e

private abbrev bad (i j k : X) : Prop :=
  row 0 i ≠ row 0 k ∧ labels i j k (row 0 i) (row 0 i) ∧ labels i j k (row 0 i) (row 0 j)

-- For the full sample of row zero, every pair admits such a conflicting third vertex.
private theorem witness :
    ∀ i j : X, i ≠ j → ∃ k : X, k ≠ i ∧ k ≠ j ∧ (bad i j k ∨ bad j i k) := by
  decide +kernel

private theorem impossible {d : Decoder} (hs : SymmetricRule d) (hw : Works d) : False := by
  obtain ⟨i, _, j, _, hij, hp⟩ :=
    hw (row 0) ⟨0, rfl⟩ Finset.univ (by decide)
  obtain ⟨k, hki, hkj, hbad⟩ := witness i j hij
  have hk := hp k (Finset.mem_univ _) hki hkj
  rcases hbad with ⟨hne, haa, hab⟩ | ⟨hne, haa, hab⟩
  · exact hne ((forced hs hw hij hki.symm hkj.symm haa hab).symm.trans hk)
  · have e := reversePrediction hs (row 0 j) (row 0 i) j i k
    exact hne ((forced hs hw hij.symm hkj.symm hki.symm haa hab).symm.trans (e.trans hk))

end FourthPointCounterexample

open FourthPointCounterexample

theorem Conjectures.Cuts.Refute132177cecd347b90e26bdd6a : ¬ (by
  classical
  let T := Bool × Bool × Bool
  let Q := Bool × Bool × Bool × Bool
  let triple (X : Type) (H : Set (X → Bool)) (i j k : X) : Set T :=
    {v | ∃ h ∈ H, (h i,h j,h k) = v}
  let view (X : Type) (H : Set (X → Bool)) (i j k : X) : Set (Set Q) :=
    {V | ∃ l : X, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧
      V = {v | ∃ h ∈ H, (h i,h j,h k,h l) = v}}
  let VC (X : Type) (H : Set (X → Bool)) :=
    ∀ i j k : X, i ≠ j → i ≠ k → j ≠ k → triple X H i j k ≠ Set.univ
  exact ∃ d : Bool → Bool → Set T → Set (Set Q) → Bool,
    (∀ a b U W, d a b U W = d b a
      {u | (u.2.1,u.1,u.2.2) ∈ U}
      {V | {v : Q | (v.2.1,v.1,v.2.2) ∈ V} ∈ W}) ∧
    ∀ (X : Type), Finite X → ∀ H : Set (X → Bool), VC X H →
      ∀ h ∈ H, ∀ S : Finset X, 2 ≤ S.card →
        ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ k ∈ S, k ≠ i → k ≠ j →
          d (h i) (h j) (triple X H i j k) (view X H i j k) = h k) := by
  rintro ⟨d, hs, hw⟩
  exact impossible hs (hw X (by infer_instance) C vc)
