import Conjectures.Liuxiv.QuasiSplitReciprocityReduction
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Pointwise.Stabilizer

/-!
# Classical Levi diagrams

Liu, liuxiv:2612.0205v2, Propositions 2.7 and 3.8. We use local Cartan
constraints and the orders of effective actions, rather than the full diagram
automorphism groups or the orders of the groups acting.
-/

namespace Liuxiv.ClassicalLeviDiagrams

open Function Equiv
open Liuxiv.QuasiSplitReciprocityReduction
open CartanMatrix

abbrev Tag := SimpleQuasiSplitType

structure Diagram where
  rank : ℕ
  cm : Matrix (Fin rank) (Fin rank) ℤ

def diagram (t : Tag) : Diagram :=
  t.byTag (motive := fun _ => Diagram)
    (fun n _ => ⟨n-1, A (n-1)⟩) (fun n _ => ⟨n-1, A (n-1)⟩)
    (fun n _ => ⟨n, B n⟩) (fun n _ => ⟨n, C n⟩)
    (fun n _ => ⟨n, D n⟩) (fun n _ => ⟨n, D n⟩)
    (fun _ => ⟨4, D 4⟩) ⟨2, G₂⟩ ⟨4, F₄⟩ (fun _ => ⟨6, E 6⟩)
    ⟨7, E 7⟩ ⟨8, E 8⟩

abbrev Node (t : Tag) := Fin (diagram t).rank

theorem rank_pos (t : Tag) : 0 < (diagram t).rank := by
  cases t using SimpleQuasiSplitType.byTag with
  | typeA_split n h | typeA_twisted n h => change 0 < n - 1; omega
  | typeB n h | typeC n h | typeD_split n h | typeD_twisted n h => change 0 < n; omega
  | _ => exact Nat.zero_lt_succ _

theorem small_classical (t : Tag) (ht : t.isClassical = true) :
    0 < t.deltaOrder ∧ t.deltaOrder ≤ 2 := by
  cases t using SimpleQuasiSplitType.byTag <;> first
    | exact ⟨Nat.zero_lt_succ 0, Nat.le_succ 1⟩
    | exact ⟨Nat.zero_lt_succ 1, le_rfl⟩
    | exact Bool.noConfusion ht

-- Encode only the edges needed to recognize the forbidden configurations.
-- In D the two final nodes share their unique predecessor n - 3.
private def edge {n : ℕ} (i j : Fin n) : Prop :=
  (i.val + 1 = j.val ∧ j.val + 1 < n) ∨
  (j.val + 1 = i.val ∧ i.val + 1 < n) ∨
  (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n)

private def chain {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

private structure Shape {n : ℕ} (m : Matrix (Fin n) (Fin n) ℤ) : Prop where
  noTriple : ∀ i j, m i j ≠ -3
  double : ∀ i j, m i j = -2 → chain i j ∧ (i.val + 1 = n ∨ j.val + 1 = n)
  shape : (∀ i j, m i j = -1 → chain i j) ∨
    ((∀ i j, m i j ≠ -2) ∧ (∀ i j, m i j = -1 → edge i j))

private theorem shapeA (n : ℕ) : Shape (A n) := by
  constructor
  · intro i j
    simp only [A, Matrix.of_apply]
    split_ifs <;> decide
  · intro i j h
    simp only [A, Matrix.of_apply] at h
    unfold chain
    split_ifs at h; omega
  · left
    intro i j h
    simp only [A, Matrix.of_apply] at h
    unfold chain
    split_ifs at h; omega

private theorem shapeB (n : ℕ) : Shape (B n) := by
  constructor
  · intro i j
    simp only [B, Matrix.of_apply]
    split_ifs <;> decide
  · intro i j h
    simp only [B, Matrix.of_apply] at h
    unfold chain
    split_ifs at h <;> omega
  · left
    intro i j h
    simp only [B, Matrix.of_apply] at h
    unfold chain
    split_ifs at h <;> omega

private theorem shapeC (n : ℕ) : Shape (C n) := by
  constructor
  · intro i j
    simp only [C, Matrix.of_apply]
    split_ifs <;> decide
  · intro i j h
    simp only [C, Matrix.of_apply] at h
    unfold chain
    split_ifs at h <;> omega
  · left
    intro i j h
    simp only [C, Matrix.of_apply] at h
    unfold chain
    split_ifs at h <;> omega

private theorem shapeD (n : ℕ) : Shape (D n) := by
  constructor
  · intro i j
    simp only [D, Matrix.of_apply]
    split_ifs <;> decide
  · intro i j h
    simp only [D, Matrix.of_apply] at h
    unfold chain
    split_ifs at h <;> omega
  · right
    constructor
    · intro i j
      simp only [D, Matrix.of_apply]
      split_ifs <;> decide
    · intro i j h
      simp only [D, Matrix.of_apply] at h
      unfold edge
      split_ifs at h <;> omega

private theorem classicalShape (t : Tag) (ht : t.isClassical = true) : Shape (diagram t).cm := by
  cases t using SimpleQuasiSplitType.byTag with
  | typeA_split n _ | typeA_twisted n _ => exact shapeA (n - 1)
  | typeB n _ => exact shapeB n
  | typeC n _ => exact shapeC n
  | typeD_split n _ | typeD_twisted n _ => exact shapeD n
  | _ => exact Bool.noConfusion ht

private theorem noDoublePath {n : ℕ} {m : Matrix (Fin n) (Fin n) ℤ} (H : Shape m)
    {a b c d : Fin n} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : m a b = -1) (hbc : m b c = -2) (hcd : m c d = -1) : False := by
  rcases H.shape with h | ⟨h, _⟩
  · obtain ⟨h₁, h₂⟩ := H.double _ _ hbc
    have h₃ := h _ _ hab
    have h₄ := h _ _ hcd
    unfold chain at *
    omega
  · exact h _ _ hbc

private theorem extended {n : ℕ} {o a b : Fin n}
    (h : edge o a) (h' : edge a b) (hne : o ≠ b) : a.val + 2 < n := by
  unfold edge at *
  omega

private theorem noFork {n : ℕ} {m : Matrix (Fin n) (Fin n) ℤ} (H : Shape m)
    {o a b c x y : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hox : o ≠ x) (hoy : o ≠ y) (ha : m o a = -1) (hb : m o b = -1)
    (hc : m o c = -1) (hx : m a x = -1) (hy : m b y = -1) : False := by
  rcases H.shape with h | ⟨_, h⟩
  · have ha' := h _ _ ha
    have hb' := h _ _ hb
    have hc' := h _ _ hc
    unfold chain at *
    omega
  · have ha' := h _ _ ha
    have hb' := h _ _ hb
    have hc' := h _ _ hc
    have h₁ := extended ha' (h _ _ hx) hox
    have h₂ := extended hb' (h _ _ hy) hoy
    unfold edge at *
    omega

private theorem excludeE {n : ℕ} (hn : 6 ≤ n) {t : Tag} (H : Shape (diagram t).cm)
    (e : Fin n ↪ Node t) (h : ∀ i j, (diagram t).cm (e i) (e j) = E n i j) : False := by
  let a : Fin n := ⟨2, by omega⟩
  let b : Fin n := ⟨4, by omega⟩
  let c : Fin n := ⟨1, by omega⟩
  let o : Fin n := ⟨3, by omega⟩
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨5, by omega⟩
  apply noFork H (o := e o) (a := e a) (b := e b) (c := e c) (x := e x) (y := e y)
  all_goals first | apply e.injective.ne; simp [a, b, c, o, x, y, Fin.ext_iff]
                  | rw [h]; rfl

theorem classical_of_submatrix {s t : Tag} (e : Node s ↪ Node t)
    (h : ∀ i j, (diagram t).cm (e i) (e j) = (diagram s).cm i j)
    (ht : t.isClassical = true) (hd : s.deltaOrder ∣ t.deltaOrder) :
    s.isClassical = true := by
  have H := classicalShape t ht
  have hs := (Nat.le_of_dvd (small_classical t ht).1 hd).trans (small_classical t ht).2
  cases s using SimpleQuasiSplitType.byTag with
  | typeD4_triality b =>
    change (if b then 6 else 3) ≤ 2 at hs
    split at hs <;> omega
  | typeG2 => exact (H.noTriple _ _ (h ⟨0, by decide⟩ ⟨1, by decide⟩)).elim
  | typeF4 =>
    change Fin 4 ↪ Node t at e
    change ∀ i j : Fin 4, (diagram t).cm (e i) (e j) = F₄ i j at h
    exact (noDoublePath H (e.injective.ne (by decide : (0 : Fin 4) ≠ 2))
      (e.injective.ne (by decide : (1 : Fin 4) ≠ 3)) (h 0 1) (h 1 2) (h 2 3)).elim
  | typeE6 _ => exact (excludeE (n := 6) (by decide) H e h).elim
  | typeE7 => exact (excludeE (n := 7) (by decide) H e h).elim
  | typeE8 => exact (excludeE (n := 8) (by decide) H e h).elim
  | _ => rfl

variable {I V G W : Type*} [Group G] [Group W]

theorem range_order_dvd {X Y : Type*} (q : W →* G)
    (r : W →* Perm X) (a : G →* Perm Y) (e : X ↪ Y)
    (h : ∀ w x, a (q w) (e x) = e (r w x)) :
    Nat.card r.range ∣ Nat.card a.range := by
  have hk : (a.comp q).ker ≤ r.ker := by
    intro w hw
    change a (q w) = 1 at hw
    apply Perm.ext
    intro x
    apply e.injective
    rw [← h, hw]
    rfl
  have hi := Subgroup.index_dvd_of_le hk
  rw [Subgroup.index_ker, Subgroup.index_ker] at hi
  exact hi.trans (Subgroup.card_dvd_of_le (by rintro _ ⟨w, rfl⟩; exact ⟨q w, rfl⟩))

private theorem alongEdges {n : ℕ} {m : Matrix (Fin n) (Fin n) ℤ}
    (hc : m.IsIndecomposable) (f : Fin n → I) (hf : ∀ i j, m i j ≠ 0 → f i = f j)
    (i j : Fin n) : f i = f j := by
  induction (Matrix.isIndecomposable_iff_reflTransGen m).mp hc i j with
  | refl => rfl
  | tail _ he ih => exact ih.trans (hf _ _ he)

private theorem byPredecessors {n : ℕ} (m : Matrix (Fin n) (Fin n) ℤ)
    (hp : ∀ i : Fin n, 0 < i.val → ∃ j : Fin n, j.val < i.val ∧ m i j ≠ 0)
    (f : Fin n → I) (hf : ∀ i j, m i j ≠ 0 → f i = f j) (i j : Fin n) : f i = f j := by
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hz (k : Fin n) : f k = f z := by
    induction k using WellFounded.induction (measure (fun x : Fin n => x.val)).wf with
    | h k ih =>
      by_cases h : k.val = 0
      · rw [show k = z from Fin.ext h]
      obtain ⟨l, hl, he⟩ := hp k (by omega)
      exact (hf k l he).trans (ih l hl)
  exact (hz i).trans (hz j).symm

private theorem predA (n : ℕ) (i : Fin n) (hi : 0 < i.val) :
    ∃ j : Fin n, j.val < i.val ∧ A n i j ≠ 0 := by
  refine ⟨⟨i.val - 1, by omega⟩, by simp; omega, ?_⟩
  simp only [A, Matrix.of_apply]
  split_ifs <;> omega

private theorem predB (n : ℕ) (i : Fin n) (hi : 0 < i.val) :
    ∃ j : Fin n, j.val < i.val ∧ B n i j ≠ 0 := by
  refine ⟨⟨i.val - 1, by omega⟩, by simp; omega, ?_⟩
  simp only [B, Matrix.of_apply]
  split_ifs <;> omega

private theorem predC (n : ℕ) (i : Fin n) (hi : 0 < i.val) :
    ∃ j : Fin n, j.val < i.val ∧ C n i j ≠ 0 := by
  refine ⟨⟨i.val - 1, by omega⟩, by simp; omega, ?_⟩
  simp only [C, Matrix.of_apply]
  split_ifs <;> omega

private theorem predD (n : ℕ) (hn : 4 ≤ n) (i : Fin n) (hi : 0 < i.val) :
    ∃ j : Fin n, j.val < i.val ∧ D n i j ≠ 0 := by
  by_cases h : i.val + 1 = n
  · refine ⟨⟨i.val - 2, by omega⟩, by simp; omega, ?_⟩
    simp only [D, Matrix.of_apply]
    split_ifs <;> omega
  refine ⟨⟨i.val - 1, by omega⟩, by simp; omega, ?_⟩
  simp only [D, Matrix.of_apply]
  split_ifs <;> omega

theorem connected (t : Tag) (f : Node t → I)
    (hf : ∀ i j, (diagram t).cm i j ≠ 0 → f i = f j) (i j) : f i = f j := by
  cases t using SimpleQuasiSplitType.byTag with
  | typeA_split n _ | typeA_twisted n _ => exact byPredecessors _ (predA (n-1)) f hf i j
  | typeB n _ => exact byPredecessors _ (predB n) f hf i j
  | typeC n _ => exact byPredecessors _ (predC n) f hf i j
  | typeD_split n h | typeD_twisted n h => exact byPredecessors _ (predD n h) f hf i j
  | typeD4_triality _ => exact byPredecessors _ (predD 4 le_rfl) f hf i j
  | typeG2 => exact alongEdges isIndecomposable_G₂ f hf i j
  | typeF4 => exact alongEdges isIndecomposable_F₄ f hf i j
  | typeE6 _ => exact alongEdges isIndecomposable_E_six f hf i j
  | typeE7 => exact alongEdges isIndecomposable_E_seven f hf i j
  | typeE8 => exact alongEdges isIndecomposable_E_eight f hf i j

open scoped Pointwise

variable [MulAction G V]

noncomputable def restriction (G : Type*) [Group G] {V X : Type*} [MulAction G V]
    (e : X ↪ V) : MulAction.stabilizer G (Set.range e) →* Perm X :=
  (Equiv.ofInjective e e.injective).symm.permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom _ (Set.range e))

theorem restriction_apply {X : Type*} (e : X ↪ V)
    (g : MulAction.stabilizer G (Set.range e)) (x : X) :
    e (restriction G e g x) = g.val • e x := by
  let u := Equiv.ofInjective e e.injective
  exact congrArg Subtype.val (u.apply_symm_apply (g • u x))

structure LeviComponents (I V G : Type*) [Group G] [MulAction G V] where
  typ : I → Tag
  component : V → I
  fibre : ∀ i : I, Node (typ i) ≃ {x : V // component x = i}
  cartan : V → V → ℤ
  inside : ∀ i x y, cartan (fibre i x).val (fibre i y).val = (diagram (typ i)).cm x y
  outside : ∀ x y, component x ≠ component y → cartan x y = 0
  preserve : ∀ (g : G) x y, cartan (g • x) (g • y) = cartan x y

namespace LeviComponents

variable (S : LeviComponents I V G)

def vertex (i : I) : Node (S.typ i) ↪ V :=
  (S.fibre i).toEmbedding.trans (Function.Embedding.subtype _)

theorem vertex_component (i : I) (x : Node (S.typ i)) :
    S.component (S.vertex i x) = i := (S.fibre i x).property

theorem mem_vertex_range (i : I) (x : V) :
    x ∈ Set.range (S.vertex i) ↔ S.component x = i := by
  constructor
  · rintro ⟨y, rfl⟩
    exact S.vertex_component i y
  · intro hx
    exact ⟨(S.fibre i).symm ⟨x, hx⟩, congrArg Subtype.val ((S.fibre i).apply_symm_apply _)⟩

def onComponents (g : G) (i : I) : I :=
  S.component (g • S.vertex i ⟨0, rank_pos (S.typ i)⟩)

theorem move_vertex (g : G) (i : I) (x : Node (S.typ i)) :
    S.component (g • S.vertex i x) = S.onComponents g i := by
  apply connected (S.typ i) (fun y => S.component (g • S.vertex i y)) _ x ⟨0, rank_pos _⟩
  intro a b hab
  by_contra h
  apply hab
  exact (S.inside i a b).symm.trans ((S.preserve g _ _).symm.trans (S.outside _ _ h))

theorem compatible (g : G) (x : V) :
    S.component (g • x) = S.onComponents g (S.component x) := by
  generalize he : S.component x = i
  obtain ⟨y, rfl⟩ := (S.mem_vertex_range i x).mpr he
  exact S.move_vertex g i y

theorem onComponents_one (i : I) : S.onComponents 1 i = i := by
  unfold onComponents
  rw [one_smul, vertex_component]

theorem onComponents_mul (g h : G) (i : I) :
    S.onComponents (g * h) i = S.onComponents g (S.onComponents h i) := by
  unfold onComponents
  rw [mul_smul, compatible]
  rfl

def permI : G →* Perm I where
  toFun g :=
    { toFun := S.onComponents g
      invFun := S.onComponents g⁻¹
      left_inv := fun i => by rw [← S.onComponents_mul, inv_mul_cancel, S.onComponents_one]
      right_inv := fun i => by rw [← S.onComponents_mul, mul_inv_cancel, S.onComponents_one] }
  map_one' := Perm.ext S.onComponents_one
  map_mul' g h := Perm.ext (S.onComponents_mul g h)

abbrev stab (i : I) := MulAction.stabilizer G (Set.range (S.vertex i))

theorem mem_stab (i : I) (g : G) : g ∈ S.stab i ↔ S.permI g i = i := by
  rw [stab, MulAction.mem_stabilizer_set]
  constructor
  · intro h
    let x : Node (S.typ i) := ⟨0, rank_pos _⟩
    exact (S.mem_vertex_range i _).mp ((h _).mpr ⟨x, rfl⟩)
  · intro h x
    rw [mem_vertex_range, mem_vertex_range, compatible]
    change S.permI g (S.component x) = i ↔ _
    exact ⟨fun he => (S.permI g).injective (he.trans h.symm), fun he => he.symm ▸ h⟩

noncomputable def action (i : I) : S.stab i →* Perm (Node (S.typ i)) :=
  restriction G (S.vertex i)

theorem action_val (i : I) (g : S.stab i) (x : Node (S.typ i)) :
    (S.fibre i (S.action i g x)).val = g.val • (S.fibre i x).val :=
  restriction_apply (S.vertex i) g x

theorem action_cartan (i : I) (g : S.stab i) (x y : Node (S.typ i)) :
    (diagram (S.typ i)).cm (S.action i g x) (S.action i g y) = (diagram (S.typ i)).cm x y := by
  rw [← S.inside, ← S.inside, S.action_val, S.action_val, S.preserve]

structure Factor (W : Type*) [Group W] (s : Tag) where
  emb : Node s ↪ V
  matrix : ∀ x y, S.cartan (emb x) (emb y) = (diagram s).cm x y
  into : W →* G
  act : W →* Perm (Node s)
  equivariant : ∀ w x, (into w) • (emb x) = emb (act w x)
  order : Nat.card act.range = s.deltaOrder

variable {S} {s : Tag} (P : S.Factor W s)

namespace Factor

def parent : I := S.component (P.emb ⟨0, rank_pos s⟩)

theorem component_eq (x : Node s) : S.component (P.emb x) = P.parent := by
  apply connected s (fun y => S.component (P.emb y)) _ x ⟨0, rank_pos _⟩
  intro a b hab
  by_contra h
  exact hab ((P.matrix a b).symm.trans (S.outside _ _ h))

theorem stabilizes (w : W) : P.into w ∈ S.stab P.parent := by
  apply (S.mem_stab _ _).mpr
  change S.onComponents (P.into w) (S.component (P.emb ⟨0, rank_pos s⟩)) = P.parent
  rw [← S.compatible, P.equivariant, P.component_eq]

def incl : W →* S.stab P.parent :=
  P.into.codRestrict _ P.stabilizes

def sub : Node s ↪ Node (S.typ P.parent) :=
  (⟨fun x => ⟨P.emb x, P.component_eq x⟩,
    fun _ _ h => P.emb.injective (congrArg Subtype.val h)⟩ :
      Node s ↪ {x : V // S.component x = P.parent}).trans (S.fibre P.parent).symm.toEmbedding

theorem sub_val (x : Node s) : (S.fibre P.parent (P.sub x)).val = P.emb x :=
  congrArg Subtype.val ((S.fibre P.parent).apply_symm_apply ⟨P.emb x, P.component_eq x⟩)

theorem sub_cartan (x y : Node s) :
    (diagram (S.typ P.parent)).cm (P.sub x) (P.sub y) = (diagram s).cm x y := by
  rw [← S.inside, P.sub_val, P.sub_val, P.matrix]

theorem sub_equivariant (w : W) (x : Node s) :
    S.action P.parent (P.incl w) (P.sub x) = P.sub (P.act w x) := by
  apply (S.fibre P.parent).injective
  apply Subtype.ext
  rw [S.action_val, P.sub_val, P.sub_val]
  exact P.equivariant w x

theorem order_dvd : s.deltaOrder ∣ Nat.card (S.action P.parent).range := by
  rw [← P.order]
  exact range_order_dvd P.incl P.act (S.action P.parent) P.sub P.sub_equivariant

theorem classical (h : Nat.card (S.action P.parent).range = (S.typ P.parent).deltaOrder)
    (hc : (S.typ P.parent).isClassical = true) : s.isClassical = true :=
  classical_of_submatrix P.sub P.sub_cartan hc (h ▸ P.order_dvd)

def translate (g : G) : S.Factor W s where
  emb := P.emb.trans (MulAction.toPerm g).toEmbedding
  matrix x y := (S.preserve g _ _).trans (P.matrix x y)
  into := (MulAut.conj g).toMonoidHom.comp P.into
  act := P.act
  equivariant w x := by
    change (g * P.into w * g⁻¹) • (g • P.emb x) = g • P.emb (P.act w x)
    rw [← mul_smul, inv_mul_cancel_right, mul_smul, P.equivariant]
  order := P.order

theorem translate_parent (g : G) : (P.translate g).parent = S.permI g P.parent := S.compatible g _

end Factor

def ClassicalReps (S : LeviComponents I V G) : Prop :=
  ∀ i, ∃ g, (S.typ (S.permI g i)).isClassical = true ∧
    Nat.card (S.action (S.permI g i)).range = (S.typ (S.permI g i)).deltaOrder

theorem Factor.of_reps (P : S.Factor W s) (h : S.ClassicalReps) : s.isClassical = true := by
  obtain ⟨g, hc, ho⟩ := h P.parent
  apply (P.translate g).classical
  · rw [P.translate_parent]; exact ho
  · rw [P.translate_parent]; exact hc

structure Embedded (S : LeviComponents I V G) (s : Tag) where
  emb : Node s ↪ V
  matrix : ∀ x y, S.cartan (emb x) (emb y) = (diagram s).cm x y
  order : Nat.card (restriction G emb).range = s.deltaOrder

noncomputable def Embedded.factor (P : S.Embedded s) :
    S.Factor (MulAction.stabilizer G (Set.range P.emb)) s where
  emb := P.emb
  matrix := P.matrix
  into := (MulAction.stabilizer G (Set.range P.emb)).subtype
  act := restriction G P.emb
  equivariant g x := (restriction_apply P.emb g x).symm
  order := P.order

theorem Embedded.isClassical (P : S.Embedded s) (h : S.ClassicalReps) :
    s.isClassical = true :=
  P.factor.of_reps h

end LeviComponents

variable {Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake : Type*}

def active
    (ctx : QuasiSplitReductionData Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake) :
    QuasiSplitReductionData Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake :=
  { ctx with
    validLeviData := fun H ρ M σ => ctx.validLeviData H ρ M σ ∧ ctx.finiteAbelianImage M σ ∧
      ctx.semisimpleIdentityComponent M σ ∧ ctx.minimalCentralizer M σ
    simpleFactors := fun H ρ M σ => {x | x ∈ ctx.simpleFactors H ρ M σ ∧
      ctx.validLeviData H ρ M σ ∧ ctx.finiteAbelianImage M σ ∧
      ctx.semisimpleIdentityComponent M σ ∧ ctx.minimalCentralizer M σ}
    prop2_6 := fun H ρ => by
      obtain ⟨M, σ, b, hv, hf, hs, hm, hrest⟩ := ctx.prop2_6 H ρ
      exact ⟨M, σ, b, ⟨hv, hf, hs, hm⟩, hf, hs, hm, hrest⟩
    prop2_7 := fun H ρ M σ hv hs hm x hx => ctx.prop2_7 H ρ M σ hv.1 hs hm x hx.1
    prop3_3 := fun H ρ M σ hv hf h => ctx.prop3_3 H ρ M σ hv.1 hf fun x hx => h x ⟨hx, hv⟩
    prop3_7 := fun H ρ M σ π hv => ctx.prop3_7 H ρ M σ π hv.1 }

variable
    (ctx : QuasiSplitReductionData Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake)
    (H : GroupH) (ρ : ParamH) (S : LeviComponents I V G)

def RealizedFactors : Prop :=
  ∀ M σ, ctx.validLeviData H ρ M σ → ctx.finiteAbelianImage M σ →
    ctx.semisimpleIdentityComponent M σ → ctx.minimalCentralizer M σ →
    ∀ x ∈ ctx.simpleFactors H ρ M σ, Nonempty (S.Embedded (ctx.simpleType x))

theorem all_classical (hc : S.ClassicalReps) (hf : RealizedFactors ctx H ρ S) :
    ∀ M σ, ∀ x ∈ (active ctx).simpleFactors H ρ M σ, (ctx.simpleType x).isClassical = true := by
  rintro M σ x ⟨hx, hv, ha, hs, hm⟩
  obtain ⟨P⟩ := hf M σ hv ha hs hm x hx
  exact P.isClassical hc

theorem reciprocity_of_classical_components
    (hPart2 : Part2ClassicalHypotheses ctx.simpleType ctx.occurrence)
    (hc : S.ClassicalReps) (hf : RealizedFactors ctx H ρ S) :
    ∃ Pi : RepH,
    (ctx.centralizerFiniteModCenter H ρ → ctx.HCuspidal H Pi) ∧
      (∀ v ∈ ctx.goodPlaces H ρ, ctx.HSpherical H Pi v ∧ ctx.satakeH H Pi v = ctx.paramClassH H ρ v) :=
  classical_reciprocity_of_part2 (active ctx) hPart2 H ρ (all_classical ctx H ρ S hc hf)

end Liuxiv.ClassicalLeviDiagrams

