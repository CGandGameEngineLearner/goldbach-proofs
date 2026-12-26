import Mathlib
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.Common

/-!
# Difference complexes and G-box acyclicity (Proposition 4.2 and join acyclicity)

Defines the label set `DiffLabel p α k s`, the `ElemAb p α` translation action, the translated
difference complex `diffComplex`, and `GBox` subcomplexes. Proves Proposition 4.2 (invariance,
bipartite connectivity of every matched `G`-box slice) and an elementary cone-slide join
acyclicity induction over `ZMod p`, establishing `diffComplex_box_acyclic`.
-/

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-! ### 1. Labels, `ElemAb p α` action, generating set, and difference complexes -/

/-- Label set `(ElemAb p α × Fin k) ⊕ Fin s` of cardinality `k * p ^ α + s`. -/
abbrev DiffLabel (p α k s : ℕ) := (ElemAb p α × Fin k) ⊕ Fin s

/-- Translation action of `ElemAb p α` on `DiffLabel p α k s` (`k` free orbits, `s` fixed points). -/
instance instAddActionDiffLabel (p α k s : ℕ) :
    AddAction (ElemAb p α) (DiffLabel p α k s) :=
  { vadd := fun g c => match c with
      | Sum.inl (u, ι) => Sum.inl (g + u, ι)
      | Sum.inr ℓ => Sum.inr ℓ
    zero_vadd := fun c => by
      cases c with
      | inl x => rcases x with ⟨u, ι⟩; exact congrArg Sum.inl (Prod.ext (zero_add u) rfl)
      | inr ℓ => rfl, add_vadd := fun g1 g2 c => by
      cases c with
      | inl x => rcases x with ⟨u, ι⟩; exact congrArg Sum.inl (Prod.ext (add_assoc g1 g2 u) rfl)
      | inr ℓ => rfl }

@[simp] lemma vadd_diffLabel_inl {p α k s : ℕ} (g u : ElemAb p α) (ι : Fin k) :
    g +ᵥ (Sum.inl (u, ι) : DiffLabel p α k s) = Sum.inl (g + u, ι) := rfl

@[simp] lemma vadd_diffLabel_inr {p α k s : ℕ} (g : ElemAb p α) (ℓ : Fin s) :
    g +ᵥ (Sum.inr ℓ : DiffLabel p α k s) = Sum.inr ℓ := rfl

/-- Vertex set of the deleted join: pairs `(column, label)`. -/
abbrev JoinVertex (n p α k s : ℕ) := Fin n × DiffLabel p α k s

/-- Column-wise `ElemAb p α` action on `JoinVertex`. -/
instance instAddActionJoinVertex (n p α k s : ℕ) :
    AddAction (ElemAb p α) (JoinVertex n p α k s) :=
  { vadd := fun g v => (v.1, g +ᵥ v.2)
    zero_vadd := fun v => Prod.ext rfl (zero_vadd (ElemAb p α) v.2), add_vadd := fun g1 g2 v =>
      Prod.ext rfl (add_vadd g1 g2 v.2) }

@[simp] lemma vadd_joinVertex {n p α k s : ℕ} (g : ElemAb p α) (v : JoinVertex n p α k s) :
    g +ᵥ v = (v.1, g +ᵥ v.2) := rfl

/-- Canonical generating difference set `{0, e_1, ..., e_α} ⊆ ElemAb p α`. -/
def stdGenSet (p α : ℕ) [Fact p.Prime] : Finset (ElemAb p α) :=
  insert 0 (Finset.univ.image fun i : Fin α => Pi.single i (1 : ZMod p))

lemma zero_mem_stdGenSet (p α : ℕ) [Fact p.Prime] :
    (0 : ElemAb p α) ∈ stdGenSet p α :=
  Finset.mem_insert_self _ _

lemma single_mem_stdGenSet (p α : ℕ) [Fact p.Prime] (i : Fin α) :
    (Pi.single i (1 : ZMod p) : ElemAb p α) ∈ stdGenSet p α :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma card_stdGenSet_le (p α : ℕ) [Fact p.Prime] : (stdGenSet p α).card ≤ α + 1 := by
  unfold stdGenSet
  calc
    (insert (0 : ElemAb p α) (Finset.univ.image fun i : Fin α => Pi.single i (1 : ZMod p))).card
        ≤ (Finset.univ.image fun i : Fin α => Pi.single i (1 : ZMod p)).card + 1 :=
          Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin α)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = α + 1 := by simp

/-- Difference relation on `DiffLabel`: block labels differ in `Γ`, fixed labels unrestricted. -/
def DiffRel {p α k s : ℕ} (Γ : Finset (ElemAb p α)) :
    DiffLabel p α k s → DiffLabel p α k s → Prop
  | Sum.inl (u, _), Sum.inl (u', _) => u' - u ∈ Γ
  | _, _ => True

lemma diffRel_vadd {p α k s : ℕ} (Γ : Finset (ElemAb p α)) (g : ElemAb p α)
    (c1 c2 : DiffLabel p α k s) :
    DiffRel Γ (g +ᵥ c1) (g +ᵥ c2) ↔ DiffRel Γ c1 c2 := by
  cases c1 with
  | inl x1 =>
    cases c2 with
    | inl x2 =>
      rcases x1 with ⟨u1, ι1⟩; rcases x2 with ⟨u2, ι2⟩
      simp [DiffRel, add_sub_add_left_eq_sub]
    | inr ℓ2 => simp [DiffRel]
  | inr ℓ1 => cases c2 <;> simp [DiffRel]

/-- Fiber size for translated difference constraints on two block labels (Lemma 4.4). -/
lemma card_diffRel_translate_inl {p α k s : ℕ} [Fact p.Prime] (Γ : Finset (ElemAb p α))
    (u1 u2 : ElemAb p α) (ι1 ι2 : Fin k) :
    (Finset.univ.filter fun t : ElemAb p α =>
      DiffRel (s := s) (Γ.image (· + t)) (Sum.inl (u1, ι1)) (Sum.inl (u2, ι2))).card =
      Γ.card := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have heq :
      (Finset.univ.filter fun t : ElemAb p α =>
        DiffRel (s := s) (Γ.image (· + t)) (Sum.inl (u1, ι1)) (Sum.inl (u2, ι2))) =
      Γ.image (fun g => (u2 - u1) - g) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DiffRel, Finset.mem_image]
    constructor
    · rintro ⟨g, hg, hgt⟩; refine ⟨g, hg, ?_⟩; rw [← hgt]; abel
    · rintro ⟨g, hg, rfl⟩; refine ⟨g, hg, ?_⟩; abel
  rw [heq, Finset.card_image_of_injective]
  intro g1 g2 h; simpa using h

/-- Fiber size for translated difference constraints when either label is fixed (Lemma 4.4). -/
lemma card_diffRel_translate_fixed {p α k s : ℕ} [Fact p.Prime] (Γ : Finset (ElemAb p α))
    (c1 c2 : DiffLabel p α k s)
    (hfix : (∃ ℓ, c1 = Sum.inr ℓ) ∨ (∃ ℓ, c2 = Sum.inr ℓ)) :
    (Finset.univ.filter fun t : ElemAb p α =>
      DiffRel (Γ.image (· + t)) c1 c2).card = Fintype.card (ElemAb p α) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have htrue : ∀ t : ElemAb p α, DiffRel (Γ.image (· + t)) c1 c2 := by
    intro t
    rcases hfix with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
    · cases c2 <;> simp [DiffRel]
    · cases c1 <;> simp [DiffRel]
  simp only [htrue, Finset.filter_true, Finset.card_univ]

/-- Standard full oriented matching on `Fin n`: pairs `(2j, 2j + 1)` for `j : Fin (n / 2)`. -/
abbrev MatchIdx (n : ℕ) := Fin (n / 2)

def matchLeft {n : ℕ} (j : MatchIdx n) : Fin n := ⟨2 * j.val, by omega⟩

def matchRight {n : ℕ} (j : MatchIdx n) : Fin n := ⟨2 * j.val + 1, by omega⟩

lemma matchLeft_ne_matchRight {n : ℕ} (j1 j2 : MatchIdx n) :
    matchLeft j1 ≠ matchRight j2 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [matchLeft, matchRight] at hv
  omega

/-- Translated difference complex on `JoinVertex n p α k s`. -/
def diffComplex {n p α k s : ℕ} [Fact p.Prime]
    (Γ : Finset (ElemAb p α)) (h : MatchIdx n → ElemAb p α) :
    SimpComplex (JoinVertex n p α k s) where
  IsFace F := F.Nonempty ∧
    (∀ v1 ∈ F, ∀ v2 ∈ F, v1.1 = v2.1 → v1.2 = v2.2) ∧
    (∀ j : MatchIdx n, ∀ c1 c2, (matchLeft j, c1) ∈ F → (matchRight j, c2) ∈ F →
      DiffRel (Γ.image (· + h j)) c1 c2)
  nonempty_of_isFace hF := hF.1
  down_closed hF hsub hne :=
    ⟨hne,
      fun v1 hv1 v2 hv2 => hF.2.1 v1 (hsub hv1) v2 (hsub hv2),
      fun j c1 c2 h1 h2 => hF.2.2 j c1 c2 (hsub h1) (hsub h2)⟩

lemma diffComplex_invariant {n p α k s : ℕ} [Fact p.Prime]
    (Γ : Finset (ElemAb p α)) (h : MatchIdx n → ElemAb p α) :
    (diffComplex (n := n) (k := k) (s := s) Γ h).IsInvariant (G := ElemAb p α) := by
  intro g F hF
  refine ⟨by
    obtain ⟨w, hw⟩ := hF.1
    exact ⟨g +ᵥ w, (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨w, hw, rfl⟩⟩, ?_, ?_⟩
  · intro v1 hv1 v2 hv2 hcol
    obtain ⟨w1, hw1, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hv1
    obtain ⟨w2, hw2, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hv2
    have h12 : w1.2 = w2.2 := hF.2.1 w1 hw1 w2 hw2 hcol
    simp [h12]
  · intro j c1 c2 h1 h2
    obtain ⟨w1, hw1, heq1⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp h1
    obtain ⟨w2, hw2, heq2⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp h2
    rcases w1 with ⟨col1, lab1⟩; rcases w2 with ⟨col2, lab2⟩
    simp only [vadd_joinVertex, Prod.mk.injEq] at heq1 heq2
    rcases heq1 with ⟨rfl, rfl⟩; rcases heq2 with ⟨rfl, rfl⟩
    exact (diffRel_vadd _ g lab1 lab2).mpr (hF.2.2 j lab1 lab2 hw1 hw2)

/-- A `G`-box `U`: in every column `j : Fin n`, `U.col j` is a nonempty `G`-invariant label set. -/
structure GBox (n p α k s : ℕ) where
  col : Fin n → Set (DiffLabel p α k s)
  nonempty : ∀ j, (col j).Nonempty
  inv : ∀ j (g : ElemAb p α) c, c ∈ col j → g +ᵥ c ∈ col j

def GBox.toSet {n p α k s : ℕ} (U : GBox n p α k s) : Set (JoinVertex n p α k s) :=
  { v | v.2 ∈ U.col v.1 }

def GBox.full (n p α k s : ℕ) (hk : 1 ≤ k) : GBox n p α k s where
  col _ := Set.univ
  nonempty _ := ⟨Sum.inl (0, ⟨0, hk⟩), trivial⟩
  inv _ _ _ _ := trivial

def GBox.union {n p α k s : ℕ} {ι : Type*} [Nonempty ι] (U : ι → GBox n p α k s) :
    GBox n p α k s where
  col j := ⋃ i, (U i).col j
  nonempty j := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨c, hc⟩ := (U i).nonempty j
    exact ⟨c, Set.mem_iUnion.mpr ⟨i, hc⟩⟩
  inv j g c hc := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hc
    exact Set.mem_iUnion.mpr ⟨i, (U i).inv j g c hi⟩

lemma diffComplex_box_invariant {n p α k s : ℕ} [Fact p.Prime]
    (Γ : Finset (ElemAb p α)) (h : MatchIdx n → ElemAb p α) (U : GBox n p α k s) :
    ((diffComplex Γ h).induced U.toSet).IsInvariant (G := ElemAb p α) := by
  intro g F hF
  refine ⟨diffComplex_invariant Γ h g F hF.1, ?_⟩
  intro v hv
  obtain ⟨w, hw, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp (Finset.mem_coe.mp hv)
  exact U.inv w.1 g w.2 (hF.2 hw)

lemma diffComplex_box_hasVertex {n p α k s : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (Γ : Finset (ElemAb p α)) (h : MatchIdx n → ElemAb p α) (U : GBox n p α k s) :
    ∃ v : JoinVertex n p α k s, ((diffComplex Γ h).induced U.toSet).IsFace {v} := by
  let j0 : Fin n := ⟨0, hn⟩
  obtain ⟨c0, hc0⟩ := U.nonempty j0
  refine ⟨(j0, c0), ⟨Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩
  · intro v1 hv1 v2 hv2 _
    simp only [Finset.mem_singleton] at hv1 hv2
    rw [hv1, hv2]
  · intro j c1 c2 h1 h2
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    exact absurd (h1.1.trans h2.1.symm) (matchLeft_ne_matchRight j j)
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_singleton] at hv
    subst hv
    exact hc0

/-! ### 2. Proposition 4.2: bipartite connectivity of every matched `G`-box slice -/

/-- Left-to-right adjacency for a single matched pair with shifted `stdGenSet`. -/
def SliceAdj {p α k s : ℕ} [Fact p.Prime] (t : ElemAb p α)
    (UL UR : Set (DiffLabel p α k s)) (x y : DiffLabel p α k s ⊕ DiffLabel p α k s) : Prop :=
  (∃ c1 c2, x = Sum.inl c1 ∧ y = Sum.inr c2 ∧ c1 ∈ UL ∧ c2 ∈ UR ∧
      DiffRel ((stdGenSet p α).image (· + t)) c1 c2) ∨
  (∃ c1 c2, y = Sum.inl c1 ∧ x = Sum.inr c2 ∧ c1 ∈ UL ∧ c2 ∈ UR ∧
      DiffRel ((stdGenSet p α).image (· + t)) c1 c2)

lemma sliceAdj_symm {p α k s : ℕ} [Fact p.Prime] {t : ElemAb p α}
    {UL UR : Set (DiffLabel p α k s)} {x y : DiffLabel p α k s ⊕ DiffLabel p α k s}
    (h : SliceAdj t UL UR x y) : SliceAdj t UL UR y x :=
  h.symm

lemma sliceAdj_left_has_nbr {p α k s : ℕ} [Fact p.Prime] (t : ElemAb p α)
    {UL UR : Set (DiffLabel p α k s)}
    (hURne : UR.Nonempty) (hURinv : ∀ (g : ElemAb p α) c, c ∈ UR → g +ᵥ c ∈ UR)
    {c1 : DiffLabel p α k s} (_hc1 : c1 ∈ UL) :
    ∃ c2 ∈ UR, DiffRel ((stdGenSet p α).image (· + t)) c1 c2 := by
  obtain ⟨c0, hc0⟩ := hURne
  cases c0 with
  | inr ℓ =>
    refine ⟨Sum.inr ℓ, hc0, ?_⟩
    cases c1 <;> simp [DiffRel]
  | inl x0 =>
    rcases x0 with ⟨u0, ι0⟩
    cases c1 with
    | inr ℓ1 => exact ⟨Sum.inl (u0, ι0), hc0, trivial⟩
    | inl x1 =>
      rcases x1 with ⟨u1, ι1⟩
      have hmem : Sum.inl (u1 + t, ι0) ∈ UR := by
        have h1 := hURinv (u1 + t - u0) (Sum.inl (u0, ι0)) hc0
        simpa [vadd_diffLabel_inl] using h1
      refine ⟨Sum.inl (u1 + t, ι0), hmem, ?_⟩
      simp only [DiffRel, Finset.mem_image]
      exact ⟨0, zero_mem_stdGenSet p α, by abel⟩

lemma sliceAdj_right_has_nbr {p α k s : ℕ} [Fact p.Prime] (t : ElemAb p α)
    {UL UR : Set (DiffLabel p α k s)}
    (hULne : UL.Nonempty) (hULinv : ∀ (g : ElemAb p α) c, c ∈ UL → g +ᵥ c ∈ UL)
    {c2 : DiffLabel p α k s} (_hc2 : c2 ∈ UR) :
    ∃ c1 ∈ UL, DiffRel ((stdGenSet p α).image (· + t)) c1 c2 := by
  obtain ⟨c0, hc0⟩ := hULne
  cases c0 with
  | inr ℓ =>
    refine ⟨Sum.inr ℓ, hc0, ?_⟩
    cases c2 <;> simp [DiffRel]
  | inl x0 =>
    rcases x0 with ⟨u0, ι0⟩
    cases c2 with
    | inr ℓ2 => exact ⟨Sum.inl (u0, ι0), hc0, trivial⟩
    | inl x2 =>
      rcases x2 with ⟨u2, ι2⟩
      have hmem : Sum.inl (u2 - t, ι0) ∈ UL := by
        have h1 := hULinv (u2 - t - u0) (Sum.inl (u0, ι0)) hc0
        simpa [vadd_diffLabel_inl] using h1
      refine ⟨Sum.inl (u2 - t, ι0), hmem, ?_⟩
      simp only [DiffRel, Finset.mem_image]
      exact ⟨0, zero_mem_stdGenSet p α, by abel⟩

/-- Two-step path on the left side changing the group coordinate by `e_i` (Prop 4.2(3)). -/
lemma sliceAdj_step_single {p α k s : ℕ} [Fact p.Prime] (t : ElemAb p α)
    {UL UR : Set (DiffLabel p α k s)}
    (hULinv : ∀ (g : ElemAb p α) c, c ∈ UL → g +ᵥ c ∈ UL)
    (hURinv : ∀ (g : ElemAb p α) c, c ∈ UR → g +ᵥ c ∈ UR)
    {u : ElemAb p α} {ι : Fin k} (hu : Sum.inl (u, ι) ∈ UL)
    {uR : ElemAb p α} {ιR : Fin k} (hR : Sum.inl (uR, ιR) ∈ UR)
    (i : Fin α) :
    Relation.ReflTransGen (SliceAdj t UL UR)
      (Sum.inl (Sum.inl (u, ι)))
      (Sum.inl (Sum.inl (u + Pi.single i (1 : ZMod p), ι))) := by
  let ei : ElemAb p α := Pi.single i (1 : ZMod p)
  have hmidR : Sum.inl (u + ei + t, ιR) ∈ UR := by
    have h1 := hURinv (u + ei + t - uR) (Sum.inl (uR, ιR)) hR
    simpa [vadd_diffLabel_inl] using h1
  have hendL : Sum.inl (u + ei, ι) ∈ UL := by
    have h1 := hULinv ei (Sum.inl (u, ι)) hu
    simpa [vadd_diffLabel_inl, add_comm] using h1
  have h1 : SliceAdj t UL UR (Sum.inl (Sum.inl (u, ι))) (Sum.inr (Sum.inl (u + ei + t, ιR))) := by
    left
    refine ⟨_, _, rfl, rfl, hu, hmidR, ?_⟩
    simp only [DiffRel, Finset.mem_image]
    exact ⟨ei, single_mem_stdGenSet p α i, by abel⟩
  have h2 : SliceAdj t UL UR (Sum.inr (Sum.inl (u + ei + t, ιR)))
      (Sum.inl (Sum.inl (u + ei, ι))) := by
    right
    refine ⟨_, _, rfl, rfl, hendL, hmidR, ?_⟩
    simp only [DiffRel, Finset.mem_image]
    exact ⟨0, zero_mem_stdGenSet p α, by abel⟩
  exact (Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2)

/-- Repeated single-coordinate steps reach `u + m • e_i` for any `m : ℕ`. -/
lemma sliceAdj_step_nsmul_single {p α k s : ℕ} [Fact p.Prime] (t : ElemAb p α)
    {UL UR : Set (DiffLabel p α k s)}
    (hULinv : ∀ (g : ElemAb p α) c, c ∈ UL → g +ᵥ c ∈ UL)
    (hURinv : ∀ (g : ElemAb p α) c, c ∈ UR → g +ᵥ c ∈ UR)
    {u : ElemAb p α} {ι : Fin k} (hu : Sum.inl (u, ι) ∈ UL)
    {uR : ElemAb p α} {ιR : Fin k} (hR : Sum.inl (uR, ιR) ∈ UR)
    (i : Fin α) :
    ∀ m : ℕ, Relation.ReflTransGen (SliceAdj t UL UR)
      (Sum.inl (Sum.inl (u, ι)))
      (Sum.inl (Sum.inl (u + m • Pi.single i (1 : ZMod p), ι)))
  | 0 => by simpa using Relation.ReflTransGen.refl
  | m + 1 => by
    have ih := sliceAdj_step_nsmul_single t hULinv hURinv hu hR i m
    have hm : Sum.inl (u + m • Pi.single i (1 : ZMod p), ι) ∈ UL := by
      have h1 := hULinv (m • Pi.single i (1 : ZMod p)) (Sum.inl (u, ι)) hu
      simpa [vadd_diffLabel_inl, add_comm] using h1
    have hstep := sliceAdj_step_single t hULinv hURinv hm hR i
    have heq : u + m • Pi.single i (1 : ZMod p) + Pi.single i (1 : ZMod p) =
        u + (m + 1) • Pi.single i (1 : ZMod p) := by
      rw [succ_nsmul, add_assoc]
    rw [heq] at hstep
    exact ih.trans hstep

/-- Every `g : ElemAb p α` is a finite sum of `ℕ`-multiples of standard basis vectors. -/
lemma elemAb_eq_sum_nsmul_single {p α : ℕ} [Fact p.Prime] (g : ElemAb p α) :
    g = ∑ i : Fin α, (g i).val • (Pi.single i (1 : ZMod p) : ElemAb p α) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    ZMod.natCast_zmod_val, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Proposition 4.2(3): the bipartite slice on `UL ⊕ UR` is connected for nonempty `G`-invariant
    sets `UL, UR`. -/
lemma sliceAdj_connected {p α k s : ℕ} [Fact p.Prime] (t : ElemAb p α)
    {UL UR : Set (DiffLabel p α k s)}
    (hULne : UL.Nonempty) (hURne : UR.Nonempty)
    (hULinv : ∀ (g : ElemAb p α) c, c ∈ UL → g +ᵥ c ∈ UL)
    (hURinv : ∀ (g : ElemAb p α) c, c ∈ UR → g +ᵥ c ∈ UR) :
    ∀ x y : DiffLabel p α k s ⊕ DiffLabel p α k s,
      (match x with | Sum.inl c => c ∈ UL | Sum.inr c => c ∈ UR) →
      (match y with | Sum.inl c => c ∈ UL | Sum.inr c => c ∈ UR) →
      Relation.ReflTransGen (SliceAdj t UL UR) x y := by
  have hsymm : ∀ a b, Relation.ReflTransGen (SliceAdj t UL UR) a b →
      Relation.ReflTransGen (SliceAdj t UL UR) b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single (sliceAdj_symm hstep)).trans ih
  have hleft_conn : ∀ c1 c2 : DiffLabel p α k s, c1 ∈ UL → c2 ∈ UL →
      Relation.ReflTransGen (SliceAdj t UL UR) (Sum.inl c1) (Sum.inl c2) := by
    by_cases hRfix : ∃ ℓ : Fin s, Sum.inr ℓ ∈ UR
    · rcases hRfix with ⟨ℓ, hℓ⟩
      intro c1 c2 hc1 hc2
      have e1 : SliceAdj t UL UR (Sum.inl c1) (Sum.inr (Sum.inr ℓ)) := by
        left; refine ⟨c1, Sum.inr ℓ, rfl, rfl, hc1, hℓ, ?_⟩; cases c1 <;> simp [DiffRel]
      have e2 : SliceAdj t UL UR (Sum.inr (Sum.inr ℓ)) (Sum.inl c2) := by
        right; refine ⟨c2, Sum.inr ℓ, rfl, rfl, hc2, hℓ, ?_⟩; cases c2 <;> simp [DiffRel]
      exact (Relation.ReflTransGen.single e1).trans (Relation.ReflTransGen.single e2)
    · by_cases hLfix : ∃ ℓ : Fin s, Sum.inr ℓ ∈ UL
      · rcases hLfix with ⟨ℓ, hℓ⟩
        have hto : ∀ c ∈ UL,
            Relation.ReflTransGen (SliceAdj t UL UR) (Sum.inl c) (Sum.inl (Sum.inr ℓ)) := by
          intro c hc
          obtain ⟨cR, hcR, hrel⟩ := sliceAdj_left_has_nbr t hURne hURinv hc
          have e1 : SliceAdj t UL UR (Sum.inl c) (Sum.inr cR) :=
            Or.inl ⟨c, cR, rfl, rfl, hc, hcR, hrel⟩
          have e2 : SliceAdj t UL UR (Sum.inr cR) (Sum.inl (Sum.inr ℓ)) := by
            right; refine ⟨Sum.inr ℓ, cR, rfl, rfl, hℓ, hcR, ?_⟩; cases cR <;> simp [DiffRel]
          exact (Relation.ReflTransGen.single e1).trans (Relation.ReflTransGen.single e2)
        intro c1 c2 hc1 hc2
        exact (hto c1 hc1).trans (hsymm _ _ (hto c2 hc2))
      · obtain ⟨cR0, hcR0⟩ := hURne
        cases cR0 with
        | inr ℓ => exact False.elim (hRfix ⟨ℓ, hcR0⟩)
        | inl xR =>
          rcases xR with ⟨uR, ιR⟩
          intro c1 c2 hc1 hc2
          cases c1 with
          | inr ℓ => exact False.elim (hLfix ⟨ℓ, hc1⟩)
          | inl x1 =>
            cases c2 with
            | inr ℓ => exact False.elim (hLfix ⟨ℓ, hc2⟩)
            | inl x2 =>
              rcases x1 with ⟨u1, ι1⟩; rcases x2 with ⟨u2, ι2⟩
              have hshift : ∀ S : Finset (Fin α), ∀ u : ElemAb p α,
                  Sum.inl (u, ι1) ∈ UL →
                  Relation.ReflTransGen (SliceAdj t UL UR)
                    (Sum.inl (Sum.inl (u, ι1)))
                    (Sum.inl (Sum.inl
                      (u + ∑ i ∈ S, ((u2 - u1) i).val • Pi.single i (1 : ZMod p), ι1))) := by
                intro S
                induction S using Finset.induction_on with
                | empty => intro u _; simpa using Relation.ReflTransGen.refl
                | insert a S ha ih =>
                  intro u hu
                  rw [Finset.sum_insert ha]
                  have h1 := ih u hu
                  let w : ElemAb p α := ∑ i ∈ S, ((u2 - u1) i).val • Pi.single i (1 : ZMod p)
                  have huw : Sum.inl (u + w, ι1) ∈ UL := by
                    have htmp := hULinv w (Sum.inl (u, ι1)) hu
                    simpa [vadd_diffLabel_inl, add_comm] using htmp
                  have h2 := sliceAdj_step_nsmul_single t hULinv hURinv huw hcR0 a
                    ((u2 - u1) a).val
                  have hadd : u + w + ((u2 - u1) a).val • Pi.single a (1 : ZMod p) =
                      u + (((u2 - u1) a).val • Pi.single a (1 : ZMod p) + w) := by abel
                  rw [hadd] at h2
                  exact h1.trans h2
              have hsame : Relation.ReflTransGen (SliceAdj t UL UR)
                  (Sum.inl (Sum.inl (u1, ι1))) (Sum.inl (Sum.inl (u2, ι1))) := by
                have h := hshift Finset.univ u1 hc1
                rw [← elemAb_eq_sum_nsmul_single (u2 - u1), add_sub_cancel] at h
                exact h
              have hu2_1 : Sum.inl (u2, ι1) ∈ UL := by
                have htmp := hULinv (u2 - u1) (Sum.inl (u1, ι1)) hc1
                simpa [vadd_diffLabel_inl] using htmp
              have hmidR : Sum.inl (u2 + t, ιR) ∈ UR := by
                have htmp := hURinv (u2 + t - uR) (Sum.inl (uR, ιR)) hcR0
                simpa [vadd_diffLabel_inl] using htmp
              have e1 : SliceAdj t UL UR (Sum.inl (Sum.inl (u2, ι1)))
                  (Sum.inr (Sum.inl (u2 + t, ιR))) := by
                left; refine ⟨_, _, rfl, rfl, hu2_1, hmidR, ?_⟩
                simp only [DiffRel, Finset.mem_image]; exact ⟨0, zero_mem_stdGenSet p α, by abel⟩
              have e2 : SliceAdj t UL UR (Sum.inr (Sum.inl (u2 + t, ιR)))
                  (Sum.inl (Sum.inl (u2, ι2))) := by
                right; refine ⟨_, _, rfl, rfl, hc2, hmidR, ?_⟩
                simp only [DiffRel, Finset.mem_image]; exact ⟨0, zero_mem_stdGenSet p α, by abel⟩
              exact hsame.trans
                ((Relation.ReflTransGen.single e1).trans (Relation.ReflTransGen.single e2))
  intro x y hx hy
  cases x with
  | inl c1 =>
    cases y with
    | inl c2 => exact hleft_conn c1 c2 hx hy
    | inr c2 =>
      obtain ⟨c2L, hc2L, hrel⟩ := sliceAdj_right_has_nbr t hULne hULinv hy
      exact (hleft_conn c1 c2L hx hc2L).trans
        (Relation.ReflTransGen.single (Or.inl ⟨c2L, c2, rfl, rfl, hc2L, hy, hrel⟩))
  | inr c1 =>
    obtain ⟨c1L, hc1L, hrel1⟩ := sliceAdj_right_has_nbr t hULne hULinv hx
    have e1 : Relation.ReflTransGen (SliceAdj t UL UR) (Sum.inr c1) (Sum.inl c1L) :=
      Relation.ReflTransGen.single (Or.inr ⟨c1L, c1, rfl, rfl, hc1L, hx, hrel1⟩)
    cases y with
    | inl c2 => exact e1.trans (hleft_conn c1L c2 hc1L hy)
    | inr c2 =>
      obtain ⟨c2L, hc2L, hrel2⟩ := sliceAdj_right_has_nbr t hULne hULinv hy
      exact e1.trans ((hleft_conn c1L c2L hc1L hc2L).trans
        (Relation.ReflTransGen.single (Or.inl ⟨c2L, c2, rfl, rfl, hc2L, hy, hrel2⟩)))

/-! ### 3. Elementary cone-slide join acyclicity on `OrdChain` -/

private lemma induced_induced {V : Type*} (K : SimpComplex V) {S1 S2 : Set V} (h : S1 ⊆ S2) :
    (K.induced S2).induced S1 = K.induced S1 := by
  cases K
  simp only [SimpComplex.induced]
  congr 1; funext F; apply propext
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans h⟩, h2⟩⟩

private lemma ordChainIn_neg {p : ℕ} {V : Type*} {K : SimpComplex V} {k : ℕ}
    {c : OrdChain p V k} (hc : OrdChainIn K c) : OrdChainIn K (-c) := by
  simpa using ordChainIn_smul (-1 : ZMod p) hc

private lemma ordChainIn_sub {p : ℕ} {V : Type*} {K : SimpComplex V} {k : ℕ}
    {c1 c2 : OrdChain p V k} (h1 : OrdChainIn K c1) (h2 : OrdChainIn K c2) :
    OrdChainIn K (c1 - c2) := by
  rw [sub_eq_add_neg]; exact ordChainIn_add h1 (ordChainIn_neg h2)

private lemma ordChainIn_sum {p : ℕ} {V ι : Type*} {K : SimpComplex V} {k : ℕ}
    (S : Finset ι) (f : ι → OrdChain p V k) (hf : ∀ i ∈ S, OrdChainIn K (f i)) :
    OrdChainIn K (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using ordChainIn_zero K
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact ordChainIn_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ordDiff_single_eq {p : ℕ} {V : Type*} (k : ℕ) (t : OrdTuple V (k + 1)) :
    ordDiff p V k (Finsupp.single t 1) =
      ∑ i : Fin (k + 2), ((-1 : ZMod p) ^ i.val) •
        Finsupp.single (ordFace i t) (1 : ZMod p) :=
  simpDiff_single (p := p) (T := OrdTuple V) (ordFace (V := V)) k t

private lemma ordDiff_ordDiff_zero {p : ℕ} {V : Type*} (k : ℕ) (c : OrdChain p V (k + 2)) :
    ordDiff p V k (ordDiff p V (k + 1) c) = 0 :=
  LinearMap.congr_fun (ordDiff_comp p V k) c

private lemma ordAug_ordDiff_zero {p : ℕ} {V : Type*} (c : OrdChain p V 1) :
    ordAug p V (ordDiff p V 0 c) = 0 :=
  LinearMap.congr_fun (ordAug_comp_ordDiff p V) c

private lemma finsupp_sum_apply {α ι M : Type*} [AddCommMonoid M] (S : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ S, f i) a = ∑ i ∈ S, f i a := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private lemma image_cons_eq_insert {V : Type*} {k : ℕ} (v : V) (t : OrdTuple V k) :
    Finset.univ.image (Fin.cons (α := fun _ => V) v t) = insert v (Finset.univ.image t) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨j.succ, rfl⟩

/-- Cone operator on ordered chains prepending vertex `v`. -/
def ordCone (p : ℕ) {V : Type*} (v : V) (k : ℕ) :
    OrdChain p V k →ₗ[ZMod p] OrdChain p V (k + 1) :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (Fin.cons (α := fun _ => V) v)

private lemma ordCone_single {p : ℕ} {V : Type*} (v : V) (k : ℕ) (t : OrdTuple V k) (a : ZMod p) :
    ordCone p v k (Finsupp.single t a) = Finsupp.single (Fin.cons (α := fun _ => V) v t) a := by
  simp [ordCone]

private lemma ordChainIn_ordCone {p : ℕ} {V : Type*} {K : SimpComplex V}
    {v : V} {k : ℕ} (hcone : ∀ s, K.IsFace s → K.IsFace (insert v s))
    {c : OrdChain p V k} (hc : OrdChainIn K c) :
    OrdChainIn K (ordCone p v k c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine ordChainIn_sum c.support _ fun t ht => ?_
  rw [ordCone_single]
  refine ordChainIn_single ?_ _
  unfold OrdTupleIn
  rw [image_cons_eq_insert]
  exact hcone _ (hc t ht)

private lemma ordFace_zero_cons {V : Type*} {k : ℕ} (v : V) (t : OrdTuple V k) :
    ordFace (0 : Fin (k + 2)) (Fin.cons (α := fun _ => V) v t) = t := by
  funext j; simp [ordFace, faceTuple]

private lemma ordFace_succ_cons {V : Type*} {k : ℕ} (v : V) (j : Fin (k + 2))
    (t : OrdTuple V (k + 1)) :
    ordFace j.succ (Fin.cons (α := fun _ => V) v t) =
      Fin.cons (α := fun _ => V) v (ordFace j t) := by
  funext x
  refine Fin.cases ?_ ?_ x
  · simp [ordFace, faceTuple]
  · intro y
    change Fin.cons (α := fun _ => V) v t (j.succ.succAbove y.succ) =
      t (j.succAbove y)
    have h1 : j.succ.succAbove y.succ = (j.succAbove y).succ := by
      by_cases hy : y.castSucc < j
      · have hy' : y.succ.castSucc < j.succ := by
          simpa [Fin.lt_def] using Nat.succ_lt_succ hy
        rw [Fin.succAbove_of_castSucc_lt _ _ hy', Fin.succAbove_of_castSucc_lt _ _ hy]
        rfl
      · have hle : j ≤ y.castSucc := not_lt.mp hy
        have hle' : j.succ ≤ y.succ.castSucc := by
          simpa [Fin.le_def] using Nat.succ_le_succ hle
        rw [Fin.succAbove_of_le_castSucc _ _ hle', Fin.succAbove_of_le_castSucc _ _ hle]
    rw [h1, Fin.cons_succ]

private lemma ordDiff_ordCone_zero {p : ℕ} {V : Type*} (v : V) (c : OrdChain p V 0) :
    ordDiff p V 0 (ordCone p v 0 c) = c - (ordAug p V c) • Finsupp.single (fun _ => v) 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2, add_smul]; abel
  | single t a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul]
    rw [ordCone_single, ordDiff_single_eq, Fin.sum_univ_two]
    have h0 : ordFace (0 : Fin 2) (Fin.cons (α := fun _ => V) v t) = t := ordFace_zero_cons v t
    have h1 : ordFace (1 : Fin 2) (Fin.cons (α := fun _ => V) v t) = fun _ => v := by
      funext x; rw [Fin.eq_zero x]; simp [ordFace, faceTuple]
    rw [h0, h1, ordAug, simpAug_single]
    simp [sub_eq_add_neg]

private lemma ordDiff_ordCone_succ {p : ℕ} {V : Type*} (v : V) (k : ℕ)
    (c : OrdChain p V (k + 1)) :
    ordDiff p V (k + 1) (ordCone p v (k + 1) c) = c - ordCone p v k (ordDiff p V k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => rw [map_add, map_add, map_add, map_add, ih1, ih2]; abel
  | single t a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul]
    rw [ordCone_single, ordDiff_single_eq, Fin.sum_univ_succ]
    rw [ordFace_zero_cons, ordDiff_single_eq, map_sum]
    have hrest :
        ∑ i : Fin (k + 2), ((-1 : ZMod p) ^ i.succ.val) •
            Finsupp.single (ordFace i.succ (Fin.cons (α := fun _ => V) v t)) (1 : ZMod p) =
        -(∑ i : Fin (k + 2), ordCone p v k
            (((-1 : ZMod p) ^ i.val) • Finsupp.single (ordFace i t) (1 : ZMod p))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ordFace_succ_cons, map_smul, ordCone_single, Fin.val_succ, pow_succ, mul_neg_one,
        neg_smul]
    rw [hrest]
    simp [sub_eq_add_neg]

/-- Connected graph is `0`-acyclic over `ZMod p`. -/
private lemma connected_acyclic_zero {p : ℕ} {V : Type*} (K : SimpComplex V)
    (S : Set V) (Adj : V → V → Prop)
    (hS : ∀ s, K.IsFace s → (s : Set V) ⊆ S)
    (hAdj : ∀ u v, Adj u v → K.IsFace {u, v})
    (hconn : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen Adj u v)
    (hSne : S.Nonempty) :
    ReducedAcyclic p K 0 := by
  obtain ⟨v0, hv0⟩ := hSne
  have hpath0 : ∀ w, Relation.ReflTransGen Adj v0 w → ∃ b : OrdChain p V 1, OrdChainIn K b ∧
      ordDiff p V 0 b = Finsupp.single (fun _ => w) 1 - Finsupp.single (fun _ => v0) 1 := by
    intro w hreach
    induction hreach with
    | refl => exact ⟨0, ordChainIn_zero K, by simp⟩
    | @tail u w' _ huw ih =>
      obtain ⟨b, hbIn, hbDiff⟩ := ih
      let edge : OrdTuple V 1 := Fin.cons (α := fun _ => V) u (fun _ => w')
      have hedgeIn : OrdTupleIn K edge := by
        unfold OrdTupleIn
        have himg : Finset.univ.image edge = {u, w'} := by
          dsimp only [edge]; rw [image_cons_eq_insert]; ext x; simp
        rw [himg]; exact hAdj u w' huw
      have hedgeDiff : ordDiff p V 0 (Finsupp.single edge 1) =
          Finsupp.single (fun _ => w') 1 - Finsupp.single (fun _ => u) 1 := by
        have h := ordDiff_ordCone_zero (p := p) u (Finsupp.single (fun _ => w') 1)
        simpa [ordCone_single, ordAug, simpAug_single, edge] using h
      refine ⟨b + Finsupp.single edge 1,
        ordChainIn_add hbIn (ordChainIn_single hedgeIn 1), ?_⟩
      rw [map_add, hbDiff, hedgeDiff]; abel
  have hpath : ∀ v ∈ S, ∃ b : OrdChain p V 1, OrdChainIn K b ∧
      ordDiff p V 0 b = Finsupp.single (fun _ => v) 1 - Finsupp.single (fun _ => v0) 1 :=
    fun v hv => hpath0 v (hconn v0 hv0 v hv)
  intro c hc haug
  choose pathB pathIn pathDiff using hpath
  have hcS : ∀ t ∈ c.support, t 0 ∈ S := fun t ht =>
    hS _ (hc t ht) (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  let b : OrdChain p V 1 :=
    ∑ t ∈ c.support.attach, (c t.1) • pathB (t.1 0) (hcS t.1 t.2)
  refine ⟨b, ordChainIn_sum _ _ fun t _ => ordChainIn_smul _ (pathIn _ _), ?_⟩
  rw [map_sum]
  have hsum : ∑ t ∈ c.support.attach, ordDiff p V 0 ((c t.1) • pathB (t.1 0) (hcS t.1 t.2)) =
      ∑ t ∈ c.support, (c t) • (Finsupp.single t 1 - Finsupp.single (fun _ => v0) 1) := by
    rw [← Finset.sum_attach c.support]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, pathDiff]
    have ht : (fun _ : Fin 1 => t.1 0) = t.1 := by funext x; rw [Fin.eq_zero x]
    rw [ht]
  rw [hsum]
  simp only [smul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ t ∈ c.support, (c t) • Finsupp.single t (1 : ZMod p) = c := by
    have hEq : ∑ t ∈ c.support, (c t) • Finsupp.single t (1 : ZMod p) =
        ∑ t ∈ c.support, Finsupp.single t (c t) :=
      Finset.sum_congr rfl fun t _ => by simp
    rw [hEq]; exact Finsupp.sum_single c
  have h2 : ∑ t ∈ c.support, (c t) • Finsupp.single (fun _ : Fin 1 => v0) (1 : ZMod p) =
      (ordAug p V c) • Finsupp.single (fun _ : Fin 1 => v0) (1 : ZMod p) := by
    rw [← Finset.sum_smul]
    congr 1
    conv_rhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_one (c t), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, ordAug,
      simpAug_single, smul_eq_mul, mul_one]
  rw [h1, h2, haug, zero_smul, sub_zero]

/-- Shared decomposition of any chain in a discrete join `K` (`SX ⊔ SY`, at most 1 vertex in `SY`). -/
private lemma discrete_decomp {p : ℕ} {V : Type*} (K : SimpComplex V)
    (SX SY : Set V) (hdisj : Disjoint SX SY)
    (hsub : ∀ F, K.IsFace F → (F : Set V) ⊆ SX ∪ SY)
    (huniq : ∀ F, K.IsFace F → ∀ x ∈ F, ∀ y ∈ F, x ∈ SY → y ∈ SY → x = y)
    {k : ℕ} (c : OrdChain p V k) (hc : OrdChainIn K c) :
    ∃ Yc : Finset V, (∀ y ∈ Yc, y ∈ SY) ∧
      c = c.filter (fun t => ∀ j, t j ∈ SX) + ∑ y ∈ Yc, c.filter (fun t => ∃ j, t j = y) ∧
      OrdChainIn (K.induced SX) (c.filter fun t => ∀ j, t j ∈ SX) ∧
      (∀ y ∈ Yc, OrdChainIn (K.induced (SX ∪ {y})) (c.filter fun t => ∃ j, t j = y)) := by
  have hY_unique : ∀ {t : OrdTuple V k}, OrdTupleIn K t →
      (∀ j, t j ∈ SX) ∨ (∃ y ∈ SY, (∃ j, t j = y) ∧ ∀ j, t j ∈ SX ∪ {y}) := by
    intro t ht
    by_cases hX : ∀ j, t j ∈ SX
    · left; exact hX
    · right
      have hnot : ∃ j, t j ∉ SX := Classical.not_forall.mp hX
      obtain ⟨j0, hj0⟩ := hnot
      have hj0Y : t j0 ∈ SY :=
        (hsub _ ht (Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩)).resolve_left hj0
      refine ⟨t j0, hj0Y, ⟨j0, rfl⟩, fun j => ?_⟩
      rcases hsub _ ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) with hjX | hjY
      · left; exact hjX
      · right
        exact Set.mem_singleton_iff.mpr (huniq _ ht (t j)
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) (t j0)
          (Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩) hjY hj0Y)
  let Yc : Finset V := c.support.biUnion fun t => (Finset.univ.image t).filter (fun x => x ∈ SY)
  have hYc_sub : ∀ y ∈ Yc, y ∈ SY := by
    intro y hy
    obtain ⟨t, _, hty⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp hty).2
  refine ⟨Yc, hYc_sub, ?_, ?_, ?_⟩
  · ext t
    rw [Finsupp.add_apply, finsupp_sum_apply]
    by_cases ht : t ∈ c.support
    · rcases hY_unique (hc t ht) with hX | ⟨y, hyY, hyhas, hyall⟩
      · have hpos : (c.filter fun s => ∀ j, s j ∈ SX) t = c t := Finsupp.filter_apply_pos _ c hX
        have hsum0 : ∑ y ∈ Yc, (c.filter fun s => ∃ j, s j = y) t = 0 := by
          refine Finset.sum_eq_zero fun y hy => Finsupp.filter_apply_neg _ c ?_
          rintro ⟨j, hj⟩
          exact Set.disjoint_left.mp hdisj (hX j) (hj ▸ hYc_sub y hy)
        rw [hpos, hsum0, add_zero]
      · have hyYc : y ∈ Yc := by
          obtain ⟨j, hj⟩ := hyhas
          exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩, hyY⟩⟩
        have hnegX : (c.filter fun s => ∀ j, s j ∈ SX) t = 0 := by
          refine Finsupp.filter_apply_neg _ c fun hX => ?_
          obtain ⟨j, hj⟩ := hyhas
          exact Set.disjoint_left.mp hdisj (hX j) (hj ▸ hyY)
        have hsum : ∑ y' ∈ Yc, (c.filter fun s => ∃ j, s j = y') t = c t := by
          rw [Finset.sum_eq_single y]
          · exact Finsupp.filter_apply_pos _ c hyhas
          · intro y' hy' hne
            refine Finsupp.filter_apply_neg _ c ?_
            rintro ⟨j, hj⟩
            rcases hyall j with hX | heq
            · exact Set.disjoint_left.mp hdisj hX (hj ▸ hYc_sub _ hy')
            · exact hne (hj.symm.trans (Set.mem_singleton_iff.mp heq))
          · intro hy'; exact absurd hyYc hy'
        rw [hnegX, hsum, zero_add]
    · have hct : c t = 0 := Finsupp.notMem_support_iff.mp ht
      have h1 : (c.filter fun s => ∀ j, s j ∈ SX) t = 0 := by
        by_cases hp : ∀ j, t j ∈ SX
        · rw [Finsupp.filter_apply_pos _ c hp, hct]
        · exact Finsupp.filter_apply_neg _ c hp
      have h2 : ∑ y ∈ Yc, (c.filter fun s => ∃ j, s j = y) t = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hp : ∃ j, t j = y
        · rw [Finsupp.filter_apply_pos _ c hp, hct]
        · exact Finsupp.filter_apply_neg _ c hp
      rw [hct, h1, h2, add_zero]
  · intro t ht
    rw [Finsupp.support_filter] at ht
    have hmem := Finset.mem_filter.mp ht
    refine ⟨hc t hmem.1, ?_⟩
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact hmem.2 j
  · intro y hy t ht
    rw [Finsupp.support_filter] at ht
    have hmem := Finset.mem_filter.mp ht
    refine ⟨hc t hmem.1, ?_⟩
    rcases hY_unique (hc t hmem.1) with hX | ⟨y', _, _, hy'all⟩
    · obtain ⟨j, hj⟩ := hmem.2
      exact False.elim (Set.disjoint_left.mp hdisj (hX j) (hj ▸ hYc_sub y hy))
    · obtain ⟨j, hj⟩ := hmem.2
      have hyy' : y = y' := by
        rcases hy'all j with hX | heq
        · exact False.elim (Set.disjoint_left.mp hdisj hX (hj ▸ hYc_sub y hy))
        · exact hj.symm.trans (Set.mem_singleton_iff.mp heq)
      subst hyy'
      intro v hv
      obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hy'all j'

/-- If `c = cX + ∑ y ∈ Yc, cy y` is a cycle in a discrete join, then `∂(cy y)` lies in `K[SX]`. -/
private lemma discrete_diff_in_X {p : ℕ} {V : Type*} (K : SimpComplex V)
    (SX SY : Set V) (hdisj : Disjoint SX SY) {k' : ℕ}
    (c cX : OrdChain p V (k' + 1)) (Yc : Finset V) (cy : V → OrdChain p V (k' + 1))
    (hYc : ∀ y ∈ Yc, y ∈ SY)
    (hsplit : c = cX + ∑ y ∈ Yc, cy y)
    (hcX : OrdChainIn (K.induced SX) cX)
    (hcy : ∀ y ∈ Yc, OrdChainIn (K.induced (SX ∪ {y})) (cy y))
    (hdiff : ordDiff p V k' c = 0) :
    ∀ y ∈ Yc, OrdChainIn (K.induced SX) (ordDiff p V k' (cy y)) := by
  intro y hy s hs
  have hsIn : OrdTupleIn (K.induced (SX ∪ {y})) s := ordChainIn_ordDiff (hcy y hy) s hs
  refine ⟨hsIn.1, ?_⟩
  intro v hv
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  rcases hsIn.2 hv with hvX | hvy
  · exact hvX
  · exfalso
    have hsy : s j = y := Set.mem_singleton_iff.mp hvy
    have hzero : (ordDiff p V k' c) s = 0 := by rw [hdiff]; rfl
    have hX0 : (ordDiff p V k' cX) s = 0 := by
      by_contra hne
      have hsX := ordChainIn_ordDiff hcX s (Finsupp.mem_support_iff.mpr hne)
      exact Set.disjoint_left.mp hdisj
        (hsX.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)) (hsy ▸ hYc y hy)
    have hother0 : ∀ y' ∈ Yc, y' ≠ y → (ordDiff p V k' (cy y')) s = 0 := by
      intro y' hy' hne'
      by_contra hne
      have hs' := ordChainIn_ordDiff (hcy y' hy') s (Finsupp.mem_support_iff.mpr hne)
      rcases hs'.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) with hX | heq
      · exact Set.disjoint_left.mp hdisj hX (hsy ▸ hYc y hy)
      · exact hne' (hsy.symm.trans (Set.mem_singleton_iff.mp heq)).symm
    have hexp : (ordDiff p V k' c) s =
        (ordDiff p V k' cX) s + ∑ y' ∈ Yc, (ordDiff p V k' (cy y')) s := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_sum, Finsupp.add_apply, finsupp_sum_apply]
    rw [hexp, hX0, zero_add, Finset.sum_eq_single y] at hzero
    · exact (Finsupp.mem_support_iff.mp hs) hzero
    · exact hother0
    · intro hny; exact absurd hy hny

/-- Helper: `K.induced (SX ∪ {y})` is a cone with apex `y` when `hcone1` holds. -/
private lemma induced_single_cone {V : Type*} (K : SimpComplex V)
    (SX : Set V) (y : V)
    (hcone : ∀ F, (K.induced SX).IsFace F → K.IsFace (insert y F)) :
    ∀ F, (K.induced (SX ∪ {y})).IsFace F → (K.induced (SX ∪ {y})).IsFace (insert y F) := by
  intro F hF
  refine ⟨?_, ?_⟩
  · by_cases hFX : (F : Set V) ⊆ SX
    · exact hcone F ⟨hF.1, hFX⟩
    · have hyF : y ∈ F := by
        by_contra hny
        apply hFX
        intro z hz
        rcases hF.2 hz with hzX | hzy
        · exact hzX
        · exact absurd (Set.mem_singleton_iff.mp hzy ▸ hz) hny
      simpa [Finset.insert_eq_of_mem hyF] using hF.1
  · intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with hzy | hzF
    · right; exact Set.mem_singleton_iff.mpr hzy
    · exact hF.2 hzF

/-- Discrete-join acyclicity step (Case A): joining an `(d - 2)`-acyclic complex `K_X` (`d ≥ 1`)
    with a nonempty discrete vertex set `SY` disjoint from `SX` yields `(d - 1)`-acyclicity. -/
private lemma join_discrete_acyclic {p : ℕ} {V : Type*} (K : SimpComplex V)
    (SX SY : Set V) (hdisj : Disjoint SX SY) (hSYne : SY.Nonempty)
    (hsub : ∀ F, K.IsFace F → (F : Set V) ⊆ SX ∪ SY)
    (huniq : ∀ F, K.IsFace F → ∀ x ∈ F, ∀ y ∈ F, x ∈ SY → y ∈ SY → x = y)
    (hcone : ∀ y ∈ SY, K.IsFace {y} ∧ ∀ F, (K.induced SX).IsFace F → K.IsFace (insert y F))
    (d : ℕ) (_hd : 1 ≤ d)
    (hXvert : ∃ x0, (K.induced SX).IsFace {x0})
    (hXacyc : ∀ j, j + 1 < d → ReducedAcyclic p (K.induced SX) j) :
    ∀ k, k < d → ReducedAcyclic p K k := by
  let KX := K.induced SX
  have hcone_y : ∀ y ∈ SY, ∀ F, (K.induced (SX ∪ {y})).IsFace F →
      (K.induced (SX ∪ {y})).IsFace (insert y F) :=
    fun y hy => induced_single_cone K SX y (hcone y hy).2
  obtain ⟨y0, hy0⟩ := hSYne
  intro k hk
  cases k with
  | zero =>
    intro c hc haug
    obtain ⟨x0, hx0⟩ := hXvert
    obtain ⟨Yc, hYc, hsplit, hcX, hcy⟩ := discrete_decomp K SX SY hdisj hsub huniq c hc
    let cX := c.filter (fun t : OrdTuple V 0 => ∀ j, t j ∈ SX)
    let cy : V → OrdChain p V 0 := fun y => c.filter (fun t => ∃ j, t j = y)
    let by_ : V → OrdChain p V 0 := fun y => (ordAug p V (cy y)) • Finsupp.single (fun _ => x0) 1
    let dy : V → OrdChain p V 1 := fun y => ordCone p y 0 (cy y - by_ y)
    let w : OrdChain p V 0 := cX + ∑ y ∈ Yc, by_ y
    have hbyX : ∀ y ∈ Yc, OrdChainIn KX (by_ y) := fun y _ =>
      ordChainIn_smul _ (ordChainIn_single (by simpa [OrdTupleIn] using hx0) 1)
    have hdyIn : ∀ y ∈ Yc, OrdChainIn K (dy y) := by
      intro y hy
      have hsubIn : OrdChainIn (K.induced (SX ∪ {y})) (cy y - by_ y) :=
        ordChainIn_sub (hcy y hy)
          (ordChainIn_mono (K1 := KX) (K2 := K.induced (SX ∪ {y}))
            (fun F hF => ⟨hF.1, hF.2.trans Set.subset_union_left⟩) (hbyX y hy))
      exact ordChainIn_mono (K1 := K.induced (SX ∪ {y})) (K2 := K) (fun _ hF => hF.1)
        (ordChainIn_ordCone (hcone_y y (hYc y hy)) hsubIn)
    have hdyDiff : ∀ y ∈ Yc, ordDiff p V 0 (dy y) = cy y - by_ y := by
      intro y _
      rw [ordDiff_ordCone_zero]
      have haug0 : ordAug p V (cy y - by_ y) = 0 := by
        rw [map_sub, map_smul, ordAug, simpAug_single, smul_eq_mul, mul_one, sub_self]
      rw [haug0, zero_smul, sub_zero]
    have hwIn : OrdChainIn KX w := ordChainIn_add hcX (ordChainIn_sum Yc by_ hbyX)
    have hwAug : ordAug p V w = 0 := by
      have h1 : ordAug p V c = ordAug p V cX + ∑ y ∈ Yc, ordAug p V (cy y) := by
        conv_lhs => rw [hsplit]
        rw [map_add, map_sum]
      have h2 : ordAug p V w = ordAug p V cX + ∑ y ∈ Yc, ordAug p V (cy y) := by
        simp only [w, map_add, map_sum, by_, map_smul, ordAug, simpAug_single, smul_eq_mul,
          mul_one]
      rw [h2, ← h1, haug]
    have hwConeIn : OrdChainIn K (ordCone p y0 0 w) :=
      ordChainIn_mono (K1 := K.induced (SX ∪ {y0})) (K2 := K) (fun _ hF => hF.1)
        (ordChainIn_ordCone (hcone_y y0 hy0)
          (ordChainIn_mono (K1 := KX) (K2 := K.induced (SX ∪ {y0}))
            (fun F hF => ⟨hF.1, hF.2.trans Set.subset_union_left⟩) hwIn))
    have hwConeDiff : ordDiff p V 0 (ordCone p y0 0 w) = w := by
      rw [ordDiff_ordCone_zero, hwAug, zero_smul, sub_zero]
    refine ⟨ordCone p y0 0 w + ∑ y ∈ Yc, dy y,
      ordChainIn_add hwConeIn (ordChainIn_sum Yc dy hdyIn), ?_⟩
    rw [map_add, map_sum, hwConeDiff, Finset.sum_congr rfl hdyDiff, Finset.sum_sub_distrib]
    dsimp only [w]; rw [hsplit]; abel
  | succ k' =>
    intro c hc hdiff
    obtain ⟨Yc, hYc, hsplit, hcX, hcy⟩ := discrete_decomp K SX SY hdisj hsub huniq c hc
    let cX := c.filter (fun t : OrdTuple V (k' + 1) => ∀ j, t j ∈ SX)
    let cy : V → OrdChain p V (k' + 1) := fun y => c.filter (fun t => ∃ j, t j = y)
    have hcyDiffX := discrete_diff_in_X K SX SY hdisj c cX Yc cy hYc hsplit hcX hcy hdiff
    have hby_ex : ∀ y ∈ Yc, ∃ b : OrdChain p V (k' + 1),
        OrdChainIn KX b ∧ ordDiff p V k' b = ordDiff p V k' (cy y) := by
      intro y hy
      have hacyc := hXacyc k' hk
      cases k' with
      | zero => exact hacyc (ordDiff p V 0 (cy y)) (hcyDiffX y hy) (ordAug_ordDiff_zero (cy y))
      | succ k'' =>
        exact hacyc (ordDiff p V (k'' + 1) (cy y)) (hcyDiffX y hy)
          (ordDiff_ordDiff_zero k'' (cy y))
    choose by_ hbyIn hbyDiff using hby_ex
    let dy : ∀ y ∈ Yc, OrdChain p V (k' + 2) := fun y hy => ordCone p y (k' + 1) (cy y - by_ y hy)
    let w : OrdChain p V (k' + 1) := cX + ∑ y ∈ Yc.attach, by_ y.1 y.2
    have hdyIn : ∀ y : { y // y ∈ Yc }, OrdChainIn K (dy y.1 y.2) := by
      intro y
      have hsubIn : OrdChainIn (K.induced (SX ∪ {y.1})) (cy y.1 - by_ y.1 y.2) :=
        ordChainIn_sub (hcy y.1 y.2)
          (ordChainIn_mono (K1 := KX) (K2 := K.induced (SX ∪ {y.1}))
            (fun F hF => ⟨hF.1, hF.2.trans Set.subset_union_left⟩) (hbyIn y.1 y.2))
      exact ordChainIn_mono (K1 := K.induced (SX ∪ {y.1})) (K2 := K) (fun _ hF => hF.1)
        (ordChainIn_ordCone (hcone_y y.1 (hYc y.1 y.2)) hsubIn)
    have hdyDiff : ∀ y : { y // y ∈ Yc },
        ordDiff p V (k' + 1) (dy y.1 y.2) = cy y.1 - by_ y.1 y.2 := by
      intro y
      rw [ordDiff_ordCone_succ]
      have h0 : ordDiff p V k' (cy y.1 - by_ y.1 y.2) = 0 := by
        rw [map_sub, hbyDiff y.1 y.2, sub_self]
      rw [h0, map_zero, sub_zero]
    have hwIn : OrdChainIn KX w :=
      ordChainIn_add hcX (ordChainIn_sum Yc.attach _ fun y _ => hbyIn y.1 y.2)
    have hwDiff : ordDiff p V k' w = 0 := by
      have h1 : ordDiff p V k' c = ordDiff p V k' cX + ∑ y ∈ Yc.attach, ordDiff p V k' (cy y.1) := by
        conv_lhs => rw [hsplit]
        rw [map_add, map_sum, ← Finset.sum_attach Yc]
      have h2 : ordDiff p V k' w = ordDiff p V k' cX + ∑ y ∈ Yc.attach, ordDiff p V k' (cy y.1) := by
        simp only [w, map_add, map_sum]
        congr 1; exact Finset.sum_congr rfl fun y _ => hbyDiff y.1 y.2
      rw [h2, ← h1, hdiff]
    have hwConeIn : OrdChainIn K (ordCone p y0 (k' + 1) w) :=
      ordChainIn_mono (K1 := K.induced (SX ∪ {y0})) (K2 := K) (fun _ hF => hF.1)
        (ordChainIn_ordCone (hcone_y y0 hy0)
          (ordChainIn_mono (K1 := KX) (K2 := K.induced (SX ∪ {y0}))
            (fun F hF => ⟨hF.1, hF.2.trans Set.subset_union_left⟩) hwIn))
    have hwConeDiff : ordDiff p V (k' + 1) (ordCone p y0 (k' + 1) w) = w := by
      rw [ordDiff_ordCone_succ, hwDiff, map_zero, sub_zero]
    refine ⟨ordCone p y0 (k' + 1) w + ∑ y ∈ Yc.attach, dy y.1 y.2,
      ordChainIn_add hwConeIn (ordChainIn_sum Yc.attach _ fun y _ => hdyIn y), ?_⟩
    rw [map_add, map_sum, hwConeDiff, Finset.sum_congr rfl fun y _ => hdyDiff y,
      Finset.sum_sub_distrib, Finset.sum_attach Yc cy]
    dsimp only [w]; rw [hsplit]; abel

/-- Bipartite-join acyclicity step (Case B): joining an `(d - 2)`-acyclic complex `K_X` (`d ≥ 1`)
    with a connected nonempty bipartite graph on disjoint `SL, SR` yields `d`-acyclicity. -/
private lemma join_bipartite_acyclic {p : ℕ} {V : Type*} (K : SimpComplex V)
    (SX SL SR : Set V)
    (hXL : Disjoint SX SL) (hXR : Disjoint SX SR) (hLR : Disjoint SL SR)
    (Adj : V → V → Prop)
    (hAdjLR : ∀ u w, Adj u w → u ∈ SL ∧ w ∈ SR)
    (hsub : ∀ F, K.IsFace F → (F : Set V) ⊆ SX ∪ (SL ∪ SR))
    (huniqL : ∀ F, K.IsFace F → ∀ x ∈ F, ∀ y ∈ F, x ∈ SL → y ∈ SL → x = y)
    (huniqR : ∀ F, K.IsFace F → ∀ x ∈ F, ∀ y ∈ F, x ∈ SR → y ∈ SR → x = y)
    (hfaceAdj : ∀ F, K.IsFace F → ∀ u ∈ F, ∀ w ∈ F, u ∈ SL → w ∈ SR → Adj u w)
    (hcone1 : ∀ y ∈ SL ∪ SR, K.IsFace {y} ∧ ∀ F, (K.induced SX).IsFace F → K.IsFace (insert y F))
    (hcone2 : ∀ u w, Adj u w → K.IsFace {u, w} ∧
      ∀ F, (K.induced SX).IsFace F → K.IsFace (insert u (insert w F)))
    (hBne : (SL ∪ SR).Nonempty)
    (hBconn : ∀ x ∈ SL ∪ SR, ∀ y ∈ SL ∪ SR,
      Relation.ReflTransGen (fun a b => Adj a b ∨ Adj b a) x y)
    (d : ℕ) (hd : 1 ≤ d)
    (hXvert : ∃ x0, (K.induced SX).IsFace {x0})
    (hXacyc : ∀ j, j + 1 < d → ReducedAcyclic p (K.induced SX) j) :
    ∀ k, k < d + 1 → ReducedAcyclic p K k := by
  let KX := K.induced SX
  let SY := SL ∪ SR
  have hXSY : Disjoint SX SY := Disjoint.union_right hXL hXR
  -- 0-skeleton join `Kdisc`: faces of `K` containing at most 1 vertex in `SL ∪ SR`.
  let Kdisc : SimpComplex V :=
    { IsFace := fun F => K.IsFace F ∧ ∀ x ∈ F, ∀ y ∈ F, x ∈ SY → y ∈ SY → x = y
      nonempty_of_isFace := fun hF => K.nonempty_of_isFace hF.1
      down_closed := fun hF hst hne =>
        ⟨K.down_closed hF.1 hst hne, fun x hx y hy => hF.2 x (hst hx) y (hst hy)⟩ }
  have hKdisc_le : ∀ F, Kdisc.IsFace F → K.IsFace F := fun _ h => h.1
  have hKdisc_X : Kdisc.induced SX = KX := by
    cases K
    simp only [SimpComplex.induced, KX, Kdisc]
    congr 1; funext F; apply propext
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨⟨h1, fun x hx _ _ hxY _ =>
        False.elim (Set.disjoint_left.mp hXSY (h2 hx) hxY)⟩, h2⟩⟩
  have hKdisc_acyc : ∀ k, k < d → ReducedAcyclic p Kdisc k := by
    refine join_discrete_acyclic Kdisc SX SY hXSY hBne
      (fun F hF => hsub F hF.1) (fun F hF => hF.2) ?_ d hd
      (by rw [hKdisc_X]; exact hXvert) (by rw [hKdisc_X]; exact hXacyc)
    intro y hy
    refine ⟨⟨(hcone1 y hy).1, fun a ha b hb _ _ => by
      simp only [Finset.mem_singleton] at ha hb; rw [ha, hb]⟩, fun F hF => ?_⟩
    rw [hKdisc_X] at hF
    refine ⟨(hcone1 y hy).2 F hF, fun a ha b hb haY hbY => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haF
    · rcases Finset.mem_insert.mp hb with rfl | hbF
      · rfl
      · exact False.elim (Set.disjoint_left.mp hXSY (hF.2 hbF) hbY)
    · exact False.elim (Set.disjoint_left.mp hXSY (hF.2 haF) haY)
  have hcone_single : ∀ y ∈ SY, ∀ F, (K.induced (SX ∪ {y})).IsFace F →
      (K.induced (SX ∪ {y})).IsFace (insert y F) :=
    fun y hy => induced_single_cone K SX y (hcone1 y hy).2
  have hcone_edge : ∀ u w, (Adj u w ∨ Adj w u) → ∀ F,
      (K.induced (SX ∪ {u, w})).IsFace F → (K.induced (SX ∪ {u, w})).IsFace (insert u F) := by
    intro u w hadj F hF
    have huw : K.IsFace {u, w} ∧ ∀ F0, KX.IsFace F0 → K.IsFace (insert u (insert w F0)) := by
      rcases hadj with h | h
      · exact hcone2 u w h
      · refine ⟨by rw [Finset.pair_comm]; exact (hcone2 w u h).1, fun F0 hF0 => ?_⟩
        rw [Finset.insert_comm]; exact (hcone2 w u h).2 F0 hF0
    refine ⟨?_, ?_⟩
    · let FX := F.filter (fun z => z ∈ SX)
      by_cases hFXne : FX.Nonempty
      · have hFXin : KX.IsFace FX :=
          ⟨K.down_closed hF.1 (Finset.filter_subset _ F) hFXne,
            fun z hz => (Finset.mem_filter.mp hz).2⟩
        refine K.down_closed (huw.2 FX hFXin) ?_ (Finset.insert_nonempty u F)
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzF
        · exact Finset.mem_insert_self _ _
        · rcases hF.2 hzF with hzX | hzuw
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨hzF, hzX⟩))
          · rcases hzuw with rfl | hzw
            · exact Finset.mem_insert_self _ _
            · rw [Set.mem_singleton_iff.mp hzw]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · refine K.down_closed huw.1 ?_ (Finset.insert_nonempty u F)
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzF
        · exact Finset.mem_insert_self _ _
        · rcases hF.2 hzF with hzX | hzuw
          · exact False.elim (hFXne ⟨z, Finset.mem_filter.mpr ⟨hzF, hzX⟩⟩)
          · rcases hzuw with rfl | hzw
            · exact Finset.mem_insert_self _ _
            · rw [Set.mem_singleton_iff.mp hzw]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro z hz
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with hzu | hzF
      · right; exact hzu ▸ Set.mem_insert u {w}
      · exact hF.2 hzF
  have hEdge_unique : ∀ {k : ℕ} {t : OrdTuple V k}, OrdTupleIn K t →
      OrdTupleIn Kdisc t ∨
      (∃ u w, Adj u w ∧ (∃ j, t j = u) ∧ (∃ j, t j = w) ∧ ∀ j, t j ∈ SX ∪ {u, w}) := by
    intro k t ht
    by_cases hL : ∃ j, t j ∈ SL
    · by_cases hR : ∃ j, t j ∈ SR
      · right
        obtain ⟨jL, hjL⟩ := hL; obtain ⟨jR, hjR⟩ := hR
        have hadj : Adj (t jL) (t jR) := hfaceAdj _ ht (t jL)
          (Finset.mem_image.mpr ⟨jL, Finset.mem_univ _, rfl⟩) (t jR)
          (Finset.mem_image.mpr ⟨jR, Finset.mem_univ _, rfl⟩) hjL hjR
        refine ⟨t jL, t jR, hadj, ⟨jL, rfl⟩, ⟨jR, rfl⟩, fun j => ?_⟩
        rcases hsub _ ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) with
          hjX | (hjL' | hjR')
        · left; exact hjX
        · right; left
          exact huniqL _ ht (t j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
            (t jL) (Finset.mem_image.mpr ⟨jL, Finset.mem_univ _, rfl⟩) hjL' hjL
        · right; right
          exact Set.mem_singleton_iff.mpr (huniqR _ ht (t j)
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
            (t jR) (Finset.mem_image.mpr ⟨jR, Finset.mem_univ _, rfl⟩) hjR' hjR)
      · left
        refine ⟨ht, fun x hx y hy hxY hyY => ?_⟩
        obtain ⟨jx, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨jy, _, rfl⟩ := Finset.mem_image.mp hy
        have hxL : t jx ∈ SL := hxY.resolve_right (fun h => hR ⟨jx, h⟩)
        have hyL : t jy ∈ SL := hyY.resolve_right (fun h => hR ⟨jy, h⟩)
        exact huniqL _ ht _ hx _ hy hxL hyL
    · left
      refine ⟨ht, fun x hx y hy hxY hyY => ?_⟩
      obtain ⟨jx, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨jy, _, rfl⟩ := Finset.mem_image.mp hy
      have hxR : t jx ∈ SR := hxY.resolve_left (fun h => hL ⟨jx, h⟩)
      have hyR : t jy ∈ SR := hyY.resolve_left (fun h => hL ⟨jy, h⟩)
      exact huniqR _ ht _ hx _ hy hxR hyR
  intro k hk
  cases k with
  | zero =>
    intro c hc haug
    have hcDisc : OrdChainIn Kdisc c := by
      intro t ht
      refine ⟨hc t ht, fun x hx y hy _ _ => ?_⟩
      obtain ⟨jx, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨jy, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Fin.eq_zero jx, Fin.eq_zero jy]
    obtain ⟨b, hbIn, hbDiff⟩ := hKdisc_acyc 0 hd c hcDisc haug
    exact ⟨b, ordChainIn_mono hKdisc_le hbIn, hbDiff⟩
  | succ k' =>
    intro c hc hdiff
    -- Step 1: eliminate all edge-simplices (using both SL and SR) to get homologous `c' ∈ Kdisc`.
    let Ec : Finset (V × V) :=
      c.support.biUnion fun t =>
        ((Finset.univ.image t).filter (fun x => x ∈ SL)) ×ˢ
        ((Finset.univ.image t).filter (fun x => x ∈ SR))
    have hEc_adj : ∀ e ∈ Ec, Adj e.1 e.2 := by
      intro e he
      obtain ⟨t, ht, hmem⟩ := Finset.mem_biUnion.mp he
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      exact hfaceAdj _ (hc t ht) e.1 (Finset.mem_filter.mp h1).1 e.2 (Finset.mem_filter.mp h2).1
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    let c0 : OrdChain p V (k' + 1) := c.filter fun t => OrdTupleIn Kdisc t
    let ce : V × V → OrdChain p V (k' + 1) :=
      fun e => c.filter fun t => (∃ j, t j = e.1) ∧ (∃ j, t j = e.2)
    have hc_split : c = c0 + ∑ e ∈ Ec, ce e := by
      ext t
      rw [Finsupp.add_apply, finsupp_sum_apply]
      by_cases ht : t ∈ c.support
      · rcases hEdge_unique (hc t ht) with hD | ⟨u, w, hadj, hu, hw, hall⟩
        · have hpos : c0 t = c t := Finsupp.filter_apply_pos _ c hD
          have hsum0 : ∑ e ∈ Ec, ce e t = 0 := by
            refine Finset.sum_eq_zero fun e he => Finsupp.filter_apply_neg _ c ?_
            rintro ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
            have hLR12 := hAdjLR e.1 e.2 (hEc_adj e he)
            have heq := hD.2 e.1 (Finset.mem_image.mpr ⟨j1, Finset.mem_univ _, hj1⟩)
              e.2 (Finset.mem_image.mpr ⟨j2, Finset.mem_univ _, hj2⟩)
              (Or.inl hLR12.1) (Or.inr hLR12.2)
            exact Set.disjoint_left.mp hLR hLR12.1 (heq ▸ hLR12.2)
          rw [hpos, hsum0, add_zero]
        · have huwLR := hAdjLR u w hadj
          have hnotD : ¬ OrdTupleIn Kdisc t := by
            intro hD
            obtain ⟨j1, hj1⟩ := hu; obtain ⟨j2, hj2⟩ := hw
            have heq := hD.2 u (Finset.mem_image.mpr ⟨j1, Finset.mem_univ _, hj1⟩)
              w (Finset.mem_image.mpr ⟨j2, Finset.mem_univ _, hj2⟩)
              (Or.inl huwLR.1) (Or.inr huwLR.2)
            exact Set.disjoint_left.mp hLR huwLR.1 (heq ▸ huwLR.2)
          have heMem : (u, w) ∈ Ec := by
            obtain ⟨j1, hj1⟩ := hu; obtain ⟨j2, hj2⟩ := hw
            exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j1, Finset.mem_univ _, hj1⟩, huwLR.1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j2, Finset.mem_univ _, hj2⟩, huwLR.2⟩⟩⟩
          have hneg0 : c0 t = 0 := Finsupp.filter_apply_neg _ c hnotD
          have hsum : ∑ e ∈ Ec, ce e t = c t := by
            rw [Finset.sum_eq_single (u, w)]
            · exact Finsupp.filter_apply_pos _ c ⟨hu, hw⟩
            · intro e he hne'
              refine Finsupp.filter_apply_neg _ c ?_
              rintro ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
              have heLR := hAdjLR e.1 e.2 (hEc_adj e he)
              have he1 : e.1 = u := by
                rcases hall j1 with hX | (h1 | h2)
                · exact False.elim (Set.disjoint_left.mp hXL hX (hj1 ▸ heLR.1))
                · exact hj1.symm.trans h1
                · exact False.elim (Set.disjoint_left.mp hLR heLR.1
                    ((hj1.symm.trans (Set.mem_singleton_iff.mp h2)) ▸ huwLR.2))
              have he2 : e.2 = w := by
                rcases hall j2 with hX | (h1 | h2)
                · exact False.elim (Set.disjoint_left.mp hXR hX (hj2 ▸ heLR.2))
                · exact False.elim (Set.disjoint_left.mp hLR huwLR.1 ((hj2.symm.trans h1) ▸ heLR.2))
                · exact hj2.symm.trans (Set.mem_singleton_iff.mp h2)
              exact hne' (Prod.ext he1 he2)
            · intro h; exact absurd heMem h
          rw [hneg0, hsum, zero_add]
      · have hct : c t = 0 := Finsupp.notMem_support_iff.mp ht
        have h1 : c0 t = 0 := by
          by_cases hp : OrdTupleIn Kdisc t
          · rw [Finsupp.filter_apply_pos _ c hp, hct]
          · exact Finsupp.filter_apply_neg _ c hp
        have h2 : ∑ e ∈ Ec, ce e t = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases hp : (∃ j, t j = e.1) ∧ (∃ j, t j = e.2)
          · rw [Finsupp.filter_apply_pos _ c hp, hct]
          · exact Finsupp.filter_apply_neg _ c hp
        rw [hct, h1, h2, add_zero]
    have hc0In : OrdChainIn Kdisc c0 := by
      intro t ht; rw [Finsupp.support_filter] at ht; exact (Finset.mem_filter.mp ht).2
    have hceIn : ∀ e ∈ Ec, OrdChainIn (K.induced (SX ∪ {e.1, e.2})) (ce e) := by
      intro e he t ht
      rw [Finsupp.support_filter] at ht
      have hmem := Finset.mem_filter.mp ht
      have heLR := hAdjLR e.1 e.2 (hEc_adj e he)
      refine ⟨hc t hmem.1, ?_⟩
      rcases hEdge_unique (hc t hmem.1) with hD | ⟨u, w, hadj, _, _, hall⟩
      · obtain ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩ := hmem.2
        have heq := hD.2 e.1 (Finset.mem_image.mpr ⟨j1, Finset.mem_univ _, hj1⟩)
          e.2 (Finset.mem_image.mpr ⟨j2, Finset.mem_univ _, hj2⟩)
          (Or.inl heLR.1) (Or.inr heLR.2)
        exact False.elim (Set.disjoint_left.mp hLR heLR.1 (heq ▸ heLR.2))
      · have huwLR := hAdjLR u w hadj
        obtain ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩ := hmem.2
        have hu : u = e.1 := by
          rcases hall j1 with hX | (h1 | h2)
          · exact False.elim (Set.disjoint_left.mp hXL hX (hj1 ▸ heLR.1))
          · exact h1.symm.trans hj1
          · exact False.elim (Set.disjoint_left.mp hLR heLR.1
              ((hj1.symm.trans (Set.mem_singleton_iff.mp h2)) ▸ huwLR.2))
        have hw : w = e.2 := by
          rcases hall j2 with hX | (h1 | h2)
          · exact False.elim (Set.disjoint_left.mp hXR hX (hj2 ▸ heLR.2))
          · exact False.elim (Set.disjoint_left.mp hLR huwLR.1 ((hj2.symm.trans h1) ▸ heLR.2))
          · exact (Set.mem_singleton_iff.mp h2).symm.trans hj2
        subst hu; subst hw
        intro v hv
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        exact hall j
    have hceDiffIn : ∀ e ∈ Ec,
        OrdChainIn (Kdisc.induced (SX ∪ {e.1, e.2})) (ordDiff p V k' (ce e)) := by
      intro e he s hs
      have hsIn := ordChainIn_ordDiff (hceIn e he) s hs
      have heLR := hAdjLR e.1 e.2 (hEc_adj e he)
      refine ⟨⟨hsIn.1, fun x hx y hy hxY hyY => ?_⟩, hsIn.2⟩
      by_contra hxy
      have hboth : (∃ j, s j = e.1) ∧ (∃ j, s j = e.2) := by
        have hx_in : x = e.1 ∨ x = e.2 := by
          rcases hsIn.2 hx with hxX | hxe
          · exact False.elim (Set.disjoint_left.mp hXSY hxX hxY)
          · rcases hxe with rfl | h2; exact Or.inl rfl; exact Or.inr (Set.mem_singleton_iff.mp h2)
        have hy_in : y = e.1 ∨ y = e.2 := by
          rcases hsIn.2 hy with hyX | hye
          · exact False.elim (Set.disjoint_left.mp hXSY hyX hyY)
          · rcases hye with rfl | h2; exact Or.inl rfl; exact Or.inr (Set.mem_singleton_iff.mp h2)
        obtain ⟨jx, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨jy, _, rfl⟩ := Finset.mem_image.mp hy
        rcases hx_in with h1 | h1 <;> rcases hy_in with h2 | h2
        · exact absurd (h1.trans h2.symm) hxy
        · exact ⟨⟨jx, h1⟩, ⟨jy, h2⟩⟩
        · exact ⟨⟨jy, h2⟩, ⟨jx, h1⟩⟩
        · exact absurd (h1.trans h2.symm) hxy
      have hzero : (ordDiff p V k' c) s = 0 := by rw [hdiff]; rfl
      have hc00 : (ordDiff p V k' c0) s = 0 := by
        by_contra hne
        have hs0 := ordChainIn_ordDiff hc0In s (Finsupp.mem_support_iff.mpr hne)
        exact hxy (hs0.2 x hx y hy hxY hyY)
      have hother0 : ∀ e' ∈ Ec, e' ≠ e → (ordDiff p V k' (ce e')) s = 0 := by
        intro e' he' hne'
        by_contra hne
        have hs' := ordChainIn_ordDiff (hceIn e' he') s (Finsupp.mem_support_iff.mpr hne)
        have he'LR := hAdjLR e'.1 e'.2 (hEc_adj e' he')
        obtain ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩ := hboth
        have h1 : e.1 = e'.1 := by
          rcases hs'.2 (Finset.mem_image.mpr ⟨j1, Finset.mem_univ _, hj1⟩) with hX | (h1 | h2)
          · exact False.elim (Set.disjoint_left.mp hXL hX heLR.1)
          · exact h1
          · exact False.elim (Set.disjoint_left.mp hLR heLR.1
              ((Set.mem_singleton_iff.mp h2) ▸ he'LR.2))
        have h2 : e.2 = e'.2 := by
          rcases hs'.2 (Finset.mem_image.mpr ⟨j2, Finset.mem_univ _, hj2⟩) with hX | (h1 | h2)
          · exact False.elim (Set.disjoint_left.mp hXR hX heLR.2)
          · exact False.elim (Set.disjoint_left.mp hLR he'LR.1 (h1 ▸ heLR.2))
          · exact Set.mem_singleton_iff.mp h2
        exact hne' (Prod.ext h1.symm h2.symm)
      have hexp : (ordDiff p V k' c) s =
          (ordDiff p V k' c0) s + ∑ e' ∈ Ec, (ordDiff p V k' (ce e')) s := by
        conv_lhs => rw [hc_split]
        rw [map_add, map_sum, Finsupp.add_apply, finsupp_sum_apply]
      rw [hexp, hc00, zero_add, Finset.sum_eq_single e] at hzero
      · exact (Finsupp.mem_support_iff.mp hs) hzero
      · exact hother0
      · intro hne; exact absurd he hne
    have hbe_ex : ∀ e ∈ Ec, ∃ b : OrdChain p V (k' + 1),
        OrdChainIn (Kdisc.induced (SX ∪ {e.1, e.2})) b ∧
        ordDiff p V k' b = ordDiff p V k' (ce e) := by
      intro e he
      have heLR := hAdjLR e.1 e.2 (hEc_adj e he)
      let Ke := Kdisc.induced (SX ∪ {e.1, e.2})
      have hKeX : Ke.induced SX = KX := by
        rw [induced_induced Kdisc Set.subset_union_left, hKdisc_X]
      have hKe_disj : Disjoint SX ({e.1, e.2} : Set V) := by
        rw [Set.disjoint_right]
        intro v hv hvX
        rcases hv with rfl | hv2
        · exact Set.disjoint_left.mp hXL hvX heLR.1
        · exact Set.disjoint_left.mp hXR hvX ((Set.mem_singleton_iff.mp hv2) ▸ heLR.2)
      have hKe_acyc : ReducedAcyclic p Ke k' := by
        refine join_discrete_acyclic Ke SX {e.1, e.2} hKe_disj ⟨e.1, Or.inl rfl⟩
          (fun F hF => hF.2) ?_ ?_ d hd
          (by rw [hKeX]; exact hXvert) (by rw [hKeX]; exact hXacyc) k' (by omega)
        · intro F hF x hx y hy hx' hy'
          have toSY : ∀ z ∈ ({e.1, e.2} : Set V), z ∈ SY := by
            rintro z (rfl | hz)
            · exact Or.inl heLR.1
            · exact Or.inr ((Set.mem_singleton_iff.mp hz) ▸ heLR.2)
          exact hF.1.2 x hx y hy (toSY x hx') (toSY y hy')
        · intro y hy
          have hySY : y ∈ SY := by
            rcases hy with rfl | hy2
            · exact Or.inl heLR.1
            · exact Or.inr ((Set.mem_singleton_iff.mp hy2) ▸ heLR.2)
          refine ⟨⟨⟨(hcone1 y hySY).1, fun a ha b hb _ _ => by
            simp only [Finset.mem_singleton] at ha hb; rw [ha, hb]⟩,
            fun z hz => by
              rw [Finset.mem_coe, Finset.mem_singleton] at hz; right; exact hz ▸ hy⟩,
            fun F hF => ?_⟩
          rw [hKeX] at hF
          refine ⟨⟨(hcone1 y hySY).2 F hF, fun a ha b hb haY hbY => ?_⟩, ?_⟩
          · rcases Finset.mem_insert.mp ha with rfl | haF
            · rcases Finset.mem_insert.mp hb with rfl | hbF
              · rfl
              · exact False.elim (Set.disjoint_left.mp hXSY (hF.2 hbF) hbY)
            · exact False.elim (Set.disjoint_left.mp hXSY (hF.2 haF) haY)
          · intro z hz
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzF
            · right; exact hy
            · left; exact hF.2 hzF
      cases k' with
      | zero => exact hKe_acyc (ordDiff p V 0 (ce e)) (hceDiffIn e he) (ordAug_ordDiff_zero (ce e))
      | succ k'' =>
        exact hKe_acyc (ordDiff p V (k'' + 1) (ce e)) (hceDiffIn e he)
          (ordDiff_ordDiff_zero k'' (ce e))
    choose be hbeIn hbeDiff using hbe_ex
    let de : ∀ e ∈ Ec, OrdChain p V (k' + 2) :=
      fun e he => ordCone p e.1 (k' + 1) (ce e - be e he)
    have hdeIn : ∀ e : { e // e ∈ Ec }, OrdChainIn K (de e.1 e.2) := by
      intro e
      have hsubIn : OrdChainIn (K.induced (SX ∪ {e.1.1, e.1.2})) (ce e.1 - be e.1 e.2) :=
        ordChainIn_sub (hceIn e.1 e.2)
          (ordChainIn_mono (K1 := Kdisc.induced (SX ∪ {e.1.1, e.1.2}))
            (K2 := K.induced (SX ∪ {e.1.1, e.1.2}))
            (fun _ hF => ⟨hF.1.1, hF.2⟩) (hbeIn e.1 e.2))
      exact ordChainIn_mono (K1 := K.induced (SX ∪ {e.1.1, e.1.2})) (K2 := K)
        (fun _ hF => hF.1)
        (ordChainIn_ordCone (hcone_edge e.1.1 e.1.2 (Or.inl (hEc_adj e.1 e.2))) hsubIn)
    have hdeDiff : ∀ e : { e // e ∈ Ec },
        ordDiff p V (k' + 1) (de e.1 e.2) = ce e.1 - be e.1 e.2 := by
      intro e
      rw [ordDiff_ordCone_succ]
      have h0 : ordDiff p V k' (ce e.1 - be e.1 e.2) = 0 := by
        rw [map_sub, hbeDiff e.1 e.2, sub_self]
      rw [h0, map_zero, sub_zero]
    let c' : OrdChain p V (k' + 1) := c0 + ∑ e ∈ Ec.attach, be e.1 e.2
    have hc'In : OrdChainIn Kdisc c' :=
      ordChainIn_add hc0In (ordChainIn_sum Ec.attach _ fun e _ =>
        ordChainIn_mono (K1 := Kdisc.induced (SX ∪ {e.1.1, e.1.2})) (K2 := Kdisc)
          (fun _ hF => hF.1) (hbeIn e.1 e.2))
    have hc'Diff : ordDiff p V k' c' = 0 := by
      have h1 : ordDiff p V k' c = ordDiff p V k' c0 + ∑ e ∈ Ec.attach, ordDiff p V k' (ce e.1) := by
        conv_lhs => rw [hc_split]
        rw [map_add, map_sum, ← Finset.sum_attach Ec]
      have h2 : ordDiff p V k' c' = ordDiff p V k' c0 + ∑ e ∈ Ec.attach, ordDiff p V k' (ce e.1) := by
        simp only [c', map_add, map_sum]
        congr 1; exact Finset.sum_congr rfl fun e _ => hbeDiff e.1 e.2
      rw [h2, ← h1, hdiff]
    have hstep1 : c - c' = ordDiff p V (k' + 1) (∑ e ∈ Ec.attach, de e.1 e.2) := by
      rw [map_sum, Finset.sum_congr rfl fun e _ => hdeDiff e,
        Finset.sum_sub_distrib, Finset.sum_attach Ec ce]
      dsimp only [c']; rw [hc_split]; abel
    -- Step 2: slide each `c'_y` in `Kdisc` along paths in `B` to base vertex `w0 ∈ SY`.
    obtain ⟨w0, hw0⟩ := hBne
    obtain ⟨Yc', hYc'_sub, hc'_split, hc'XIn_d, hc'yIn_d⟩ :=
      discrete_decomp Kdisc SX SY hXSY (fun F hF => hsub F hF.1) (fun F hF => hF.2) c' hc'In
    let c'X : OrdChain p V (k' + 1) := c'.filter fun t => ∀ j, t j ∈ SX
    let c'y : V → OrdChain p V (k' + 1) := fun y => c'.filter fun t => ∃ j, t j = y
    have hc'XIn : OrdChainIn KX c'X := by rwa [hKdisc_X] at hc'XIn_d
    have hc'yIn : ∀ y ∈ Yc', OrdChainIn (K.induced (SX ∪ {y})) (c'y y) := fun y hy =>
      ordChainIn_mono (K1 := Kdisc.induced (SX ∪ {y})) (K2 := K.induced (SX ∪ {y}))
        (fun _ hF => ⟨hF.1.1, hF.2⟩) (hc'yIn_d y hy)
    have hc'yDiffX : ∀ y ∈ Yc', OrdChainIn KX (ordDiff p V k' (c'y y)) := by
      have h := discrete_diff_in_X Kdisc SX SY hXSY c' c'X Yc' c'y hYc'_sub hc'_split
        hc'XIn_d hc'yIn_d hc'Diff
      intro y hy; rw [← hKdisc_X]; exact h y hy
    have hslide_edge : ∀ u v, (Adj u v ∨ Adj v u) →
        ∀ z : OrdChain p V (k' + 1),
          OrdChainIn (K.induced (SX ∪ {u})) z → OrdChainIn KX (ordDiff p V k' z) →
          ∃ z' : OrdChain p V (k' + 1), ∃ h : OrdChain p V (k' + 2),
            OrdChainIn (K.induced (SX ∪ {v})) z' ∧ OrdChainIn K h ∧
            ordDiff p V k' z' = ordDiff p V k' z ∧
            ordDiff p V (k' + 1) h = z - z' := by
      intro u v huv z hzIn hzDiffX
      have hvSY : v ∈ SY := by
        rcases huv with h | h
        · exact Or.inr (hAdjLR u v h).2
        · exact Or.inl (hAdjLR v u h).1
      let z' : OrdChain p V (k' + 1) := ordCone p v k' (ordDiff p V k' z)
      have hz'In : OrdChainIn (K.induced (SX ∪ {v})) z' :=
        ordChainIn_ordCone (hcone_single v hvSY)
          (ordChainIn_mono (K1 := KX) (K2 := K.induced (SX ∪ {v}))
            (fun F hF => ⟨hF.1, hF.2.trans Set.subset_union_left⟩) hzDiffX)
      have hz'Diff : ordDiff p V k' z' = ordDiff p V k' z := by
        cases k' with
        | zero => rw [ordDiff_ordCone_zero, ordAug_ordDiff_zero, zero_smul, sub_zero]
        | succ k'' => rw [ordDiff_ordCone_succ, ordDiff_ordDiff_zero, map_zero, sub_zero]
      have hsubIn : OrdChainIn (K.induced (SX ∪ {u, v})) (z - z') :=
        ordChainIn_sub
          (ordChainIn_mono (K1 := K.induced (SX ∪ {u})) (K2 := K.induced (SX ∪ {u, v}))
            (fun F hF => ⟨hF.1, hF.2.trans (Set.union_subset_union_right SX (by simp))⟩) hzIn)
          (ordChainIn_mono (K1 := K.induced (SX ∪ {v})) (K2 := K.induced (SX ∪ {u, v}))
            (fun F hF => ⟨hF.1, hF.2.trans (Set.union_subset_union_right SX (by simp))⟩) hz'In)
      refine ⟨z', ordCone p u (k' + 1) (z - z'), hz'In,
        ordChainIn_mono (K1 := K.induced (SX ∪ {u, v})) (K2 := K) (fun _ hF => hF.1)
          (ordChainIn_ordCone (hcone_edge u v huv) hsubIn),
        hz'Diff, ?_⟩
      rw [ordDiff_ordCone_succ, map_sub, hz'Diff, sub_self, map_zero, sub_zero]
    have hslide_path : ∀ u v, Relation.ReflTransGen (fun a b => Adj a b ∨ Adj b a) u v →
        ∀ z : OrdChain p V (k' + 1),
          OrdChainIn (K.induced (SX ∪ {u})) z → OrdChainIn KX (ordDiff p V k' z) →
          ∃ z' : OrdChain p V (k' + 1), ∃ h : OrdChain p V (k' + 2),
            OrdChainIn (K.induced (SX ∪ {v})) z' ∧ OrdChainIn K h ∧
            ordDiff p V k' z' = ordDiff p V k' z ∧
            ordDiff p V (k' + 1) h = z - z' := by
      intro u v hreach
      induction hreach with
      | refl => intro z hzIn _; exact ⟨z, 0, hzIn, ordChainIn_zero K, rfl, by simp⟩
      | @tail a b _ hab ih =>
        intro z hzIn hzDiffX
        obtain ⟨z1, h1, hz1In, hh1In, hz1Diff, hh1Diff⟩ := ih z hzIn hzDiffX
        have hz1DiffX : OrdChainIn KX (ordDiff p V k' z1) := by rw [hz1Diff]; exact hzDiffX
        obtain ⟨z2, h2, hz2In, hh2In, hz2Diff, hh2Diff⟩ := hslide_edge a b hab z1 hz1In hz1DiffX
        refine ⟨z2, h1 + h2, hz2In, ordChainIn_add hh1In hh2In, hz2Diff.trans hz1Diff, ?_⟩
        rw [map_add, hh1Diff, hh2Diff]; abel
    have hslide_y : ∀ y ∈ Yc', ∃ z'' : OrdChain p V (k' + 1), ∃ h : OrdChain p V (k' + 2),
        OrdChainIn (K.induced (SX ∪ {w0})) z'' ∧ OrdChainIn K h ∧
        ordDiff p V k' z'' = ordDiff p V k' (c'y y) ∧
        ordDiff p V (k' + 1) h = c'y y - z'' :=
      fun y hy => hslide_path y w0 (hBconn y (hYc'_sub y hy) w0 hw0)
        (c'y y) (hc'yIn y hy) (hc'yDiffX y hy)
    choose zy hy hzyIn hhyIn hzyDiff hhyDiff using hslide_y
    let c'' : OrdChain p V (k' + 1) := c'X + ∑ y ∈ Yc'.attach, zy y.1 y.2
    have hc''In : OrdChainIn (K.induced (SX ∪ {w0})) c'' :=
      ordChainIn_add
        (ordChainIn_mono (K1 := KX) (K2 := K.induced (SX ∪ {w0}))
          (fun F hF => ⟨hF.1, hF.2.trans Set.subset_union_left⟩) hc'XIn)
        (ordChainIn_sum Yc'.attach _ fun y _ => hzyIn y.1 y.2)
    have hc''Diff : ordDiff p V k' c'' = 0 := by
      have h1 : ordDiff p V k' c' = ordDiff p V k' c'X + ∑ y ∈ Yc'.attach, ordDiff p V k' (c'y y.1) := by
        conv_lhs => rw [hc'_split]
        rw [map_add, map_sum, ← Finset.sum_attach Yc']
      have h2 : ordDiff p V k' c'' = ordDiff p V k' c'X + ∑ y ∈ Yc'.attach, ordDiff p V k' (c'y y.1) := by
        simp only [c'', map_add, map_sum]
        congr 1; exact Finset.sum_congr rfl fun y _ => hzyDiff y.1 y.2
      rw [h2, ← h1, hc'Diff]
    have hstep2 : c' - c'' = ordDiff p V (k' + 1) (∑ y ∈ Yc'.attach, hy y.1 y.2) := by
      rw [map_sum, Finset.sum_congr rfl fun y _ => hhyDiff y.1 y.2,
        Finset.sum_sub_distrib, Finset.sum_attach Yc' c'y]
      dsimp only [c'']; rw [hc'_split]; abel
    have hcone''In : OrdChainIn K (ordCone p w0 (k' + 1) c'') :=
      ordChainIn_mono (K1 := K.induced (SX ∪ {w0})) (K2 := K) (fun _ hF => hF.1)
        (ordChainIn_ordCone (hcone_single w0 hw0) hc''In)
    have hcone''Diff : ordDiff p V (k' + 1) (ordCone p w0 (k' + 1) c'') = c'' := by
      rw [ordDiff_ordCone_succ, hc''Diff, map_zero, sub_zero]
    refine ⟨(∑ e ∈ Ec.attach, de e.1 e.2) + (∑ y ∈ Yc'.attach, hy y.1 y.2) +
        ordCone p w0 (k' + 1) c'',
      ordChainIn_add (ordChainIn_add (ordChainIn_sum Ec.attach _ fun e _ => hdeIn e)
        (ordChainIn_sum Yc'.attach _ fun y _ => hhyIn y.1 y.2)) hcone''In, ?_⟩
    rw [map_add, map_add, ← hstep1, ← hstep2, hcone''Diff]; abel

/-! ### 4. Main theorem: `diffComplex_box_acyclic` -/

/-- Auxiliary set of `G`-box vertices lying in columns `< cut`. -/
private def initCols {n p α k s : ℕ} (U : GBox n p α k s) (cut : ℕ) :
    Set (JoinVertex n p α k s) :=
  { v | v.2 ∈ U.col v.1 ∧ v.1.val < cut }

/-- Auxiliary set of `G`-box vertices lying in a single column `colIdx`. -/
private def oneCol {n p α k s : ℕ} (U : GBox n p α k s) (colIdx : Fin n) :
    Set (JoinVertex n p α k s) :=
  { v | v.2 ∈ U.col v.1 ∧ v.1 = colIdx }

/-- Main theorem of `DifferenceComplex`: for any `n ≥ 1`, any shift `h`, and any `G`-box `U`,
    the induced difference complex `L_h[U]` is reduced-acyclic in all degrees `i` with `i + 1 < n`. -/
theorem diffComplex_box_acyclic {n p α k s : ℕ} [Fact p.Prime]
    (hα : 1 ≤ α) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (h : MatchIdx n → ElemAb p α) (U : GBox n p α k s)
    (i : ℕ) (hi : i + 1 < n) :
    ReducedAcyclic p ((diffComplex (stdGenSet p α) h).induced U.toSet) i := by
  let _ := hα; let _ := hk
  let L := diffComplex (n := n) (p := p) (α := α) (k := k) (s := s) (stdGenSet p α) h
  have hpairs : ∀ m : ℕ, 1 ≤ m → m ≤ n / 2 →
      (∃ v0, (L.induced (initCols U (2 * m))).IsFace {v0}) ∧
      (∀ r, r + 1 < 2 * m → ReducedAcyclic p (L.induced (initCols U (2 * m))) r) := by
    intro m hm hmn
    induction m with
    | zero => omega
    | succ m' ih =>
      let j : MatchIdx n := ⟨m', by omega⟩
      let jL : Fin n := matchLeft j
      let jR : Fin n := matchRight j
      let SL : Set (JoinVertex n p α k s) := oneCol U jL
      let SR : Set (JoinVertex n p α k s) := oneCol U jR
      have hVert : ∃ v0, (L.induced (initCols U (2 * (m' + 1)))).IsFace {v0} := by
        obtain ⟨c0, hc0⟩ := U.nonempty jL
        refine ⟨(jL, c0), ⟨Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩
        · intro v1 hv1 v2 hv2 _
          simp only [Finset.mem_singleton] at hv1 hv2; rw [hv1, hv2]
        · intro j' c1 c2 h1 h2
          simp only [Finset.mem_singleton, Prod.mk.injEq] at h1 h2
          exact absurd (h1.1.trans h2.1.symm) (matchLeft_ne_matchRight j' j')
        · intro v hv
          simp only [Finset.mem_coe, Finset.mem_singleton] at hv
          subst hv
          exact ⟨hc0, by simp [jL, matchLeft, j]⟩
      let PairAdj : JoinVertex n p α k s → JoinVertex n p α k s → Prop :=
        fun u w => u ∈ SL ∧ w ∈ SR ∧ DiffRel ((stdGenSet p α).image (· + h j)) u.2 w.2
      have hPairConn : ∀ x ∈ SL ∪ SR, ∀ y ∈ SL ∪ SR,
          Relation.ReflTransGen (fun a b => PairAdj a b ∨ PairAdj b a) x y := by
        let embed : DiffLabel p α k s ⊕ DiffLabel p α k s → JoinVertex n p α k s
          | Sum.inl c => (jL, c)
          | Sum.inr c => (jR, c)
        have hlift : ∀ a b,
            Relation.ReflTransGen (SliceAdj (h j) (U.col jL) (U.col jR)) a b →
            Relation.ReflTransGen (fun x y => PairAdj x y ∨ PairAdj y x) (embed a) (embed b) := by
          intro a b hab
          induction hab with
          | refl => exact Relation.ReflTransGen.refl
          | @tail y z _ hyz ihp =>
            refine ihp.trans (Relation.ReflTransGen.single ?_)
            rcases hyz with ⟨c1, c2, rfl, rfl, hc1, hc2, hrel⟩ |
              ⟨c1, c2, rfl, rfl, hc1, hc2, hrel⟩
            · left; exact ⟨⟨hc1, rfl⟩, ⟨hc2, rfl⟩, hrel⟩
            · right; exact ⟨⟨hc1, rfl⟩, ⟨hc2, rfl⟩, hrel⟩
        intro x hx y hy
        have hx_emb : ∃ a, embed a = x ∧
            (match a with | Sum.inl c => c ∈ U.col jL | Sum.inr c => c ∈ U.col jR) := by
          rcases hx with ⟨hxc, hxj⟩ | ⟨hxc, hxj⟩
          · exact ⟨Sum.inl x.2, Prod.ext hxj.symm rfl, hxj ▸ hxc⟩
          · exact ⟨Sum.inr x.2, Prod.ext hxj.symm rfl, hxj ▸ hxc⟩
        have hy_emb : ∃ b, embed b = y ∧
            (match b with | Sum.inl c => c ∈ U.col jL | Sum.inr c => c ∈ U.col jR) := by
          rcases hy with ⟨hyc, hyj⟩ | ⟨hyc, hyj⟩
          · exact ⟨Sum.inl y.2, Prod.ext hyj.symm rfl, hyj ▸ hyc⟩
          · exact ⟨Sum.inr y.2, Prod.ext hyj.symm rfl, hyj ▸ hyc⟩
        obtain ⟨a, rfl, ha⟩ := hx_emb
        obtain ⟨b, rfl, hb⟩ := hy_emb
        exact hlift a b (sliceAdj_connected (h j) (U.nonempty jL) (U.nonempty jR)
          (U.inv jL) (U.inv jR) a b ha hb)
      have hPairFace : ∀ u w, PairAdj u w →
          (L.induced (initCols U (2 * (m' + 1)))).IsFace {u, w} := by
        intro u w ⟨⟨huC, huJ⟩, ⟨hwC, hwJ⟩, hrel⟩
        refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_⟩, ?_⟩
        · intro v1 hv1 v2 hv2 hcol
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
          rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
          · rfl
          · exact absurd (huJ.symm.trans (hcol.trans hwJ)) (matchLeft_ne_matchRight j j)
          · exact absurd (hwJ.symm.trans (hcol.trans huJ)).symm (matchLeft_ne_matchRight j j)
          · rfl
        · intro j' c1 c2 h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          have h1eq : (matchLeft j', c1) = u := by
            rcases h1 with h1 | h1
            · exact h1
            · exact False.elim (matchLeft_ne_matchRight j' j ((congrArg Prod.fst h1).trans hwJ))
          have h2eq : (matchRight j', c2) = w := by
            rcases h2 with h2 | h2
            · exact False.elim (matchLeft_ne_matchRight j j' (huJ.symm.trans (congrArg Prod.fst h2).symm))
            · exact h2
          have hj' : j' = j := by
            have hv := congrArg Fin.val ((congrArg Prod.fst h1eq).trans huJ)
            have hj'v : 2 * j'.val = 2 * m' := by simpa [jL, matchLeft, j] using hv
            exact Fin.ext (by change j'.val = m'; omega)
          subst hj'
          have hc1 : c1 = u.2 := congrArg Prod.snd h1eq
          have hc2 : c2 = w.2 := congrArg Prod.snd h2eq
          rw [hc1, hc2]
          exact hrel
        · intro v hv
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact ⟨huC, by rw [huJ]; simp [jL, matchLeft, j]⟩
          · exact ⟨hwC, by rw [hwJ]; simp only [jR, matchRight, j]; omega⟩
      cases m' with
      | zero =>
        refine ⟨hVert, fun r hr => ?_⟩
        have hr0 : r = 0 := by omega
        subst hr0
        refine connected_acyclic_zero (L.induced (initCols U 2)) (SL ∪ SR)
          (fun a b => PairAdj a b ∨ PairAdj b a) ?_ ?_ hPairConn ?_
        · intro F hF v hv
          have hv2 := hF.2 hv
          have hlt : v.1.val < 2 := hv2.2
          have h01 : v.1.val = 0 ∨ v.1.val = 1 := by omega
          rcases h01 with h0 | h1
          · left; exact ⟨hv2.1, Fin.ext h0⟩
          · right; exact ⟨hv2.1, Fin.ext h1⟩
        · intro u w huv
          rcases huv with h | h
          · convert hPairFace u w h
          · convert hPairFace w u h using 1; ext z; simp [or_comm]
        · obtain ⟨c0, hc0⟩ := U.nonempty jL
          exact ⟨(jL, c0), Or.inl ⟨hc0, rfl⟩⟩
      | succ m'' =>
        obtain ⟨hXvert, hXacyc⟩ := ih (by omega) (by omega)
        let K := L.induced (initCols U (2 * (m'' + 2)))
        let SX := initCols U (2 * (m'' + 1))
        have hSX_sub : SX ⊆ initCols U (2 * (m'' + 2)) :=
          fun _ hv => ⟨hv.1, by have := hv.2; omega⟩
        have hKX : K.induced SX = L.induced SX := induced_induced L hSX_sub
        have hXL : Disjoint SX SL := by
          rw [Set.disjoint_left]; intro v hvX hvL
          have h1 := hvX.2; have h2 := congrArg Fin.val hvL.2
          simp only [jL, matchLeft, j] at h2; omega
        have hXR : Disjoint SX SR := by
          rw [Set.disjoint_left]; intro v hvX hvR
          have h1 := hvX.2; have h2 := congrArg Fin.val hvR.2
          simp only [jR, matchRight, j] at h2; omega
        have hLR : Disjoint SL SR := by
          rw [Set.disjoint_left]; intro v hvL hvR
          exact matchLeft_ne_matchRight j j (hvL.2.symm.trans hvR.2)
        have hsub : ∀ F, K.IsFace F → (F : Set (JoinVertex n p α k s)) ⊆ SX ∪ (SL ∪ SR) := by
          intro F hF v hv
          have hv2 := hF.2 hv
          have hlt : v.1.val < 2 * (m'' + 2) := hv2.2
          by_cases hlt1 : v.1.val < 2 * (m'' + 1)
          · left; exact ⟨hv2.1, hlt1⟩
          · right
            have hcases : v.1.val = 2 * (m'' + 1) ∨ v.1.val = 2 * (m'' + 1) + 1 := by omega
            rcases hcases with h0 | h1
            · left; exact ⟨hv2.1, Fin.ext h0⟩
            · right; exact ⟨hv2.1, Fin.ext h1⟩
        have huniqL : ∀ F, K.IsFace F → ∀ v1 ∈ F, ∀ v2 ∈ F, v1 ∈ SL → v2 ∈ SL → v1 = v2 := by
          intro F hF v1 hv1 v2 hv2 h1 h2
          have hcol : v1.1 = v2.1 := h1.2.trans h2.2.symm
          exact Prod.ext hcol (hF.1.2.1 v1 hv1 v2 hv2 hcol)
        have huniqR : ∀ F, K.IsFace F → ∀ v1 ∈ F, ∀ v2 ∈ F, v1 ∈ SR → v2 ∈ SR → v1 = v2 := by
          intro F hF v1 hv1 v2 hv2 h1 h2
          have hcol : v1.1 = v2.1 := h1.2.trans h2.2.symm
          exact Prod.ext hcol (hF.1.2.1 v1 hv1 v2 hv2 hcol)
        have hfaceAdj : ∀ F, K.IsFace F → ∀ u ∈ F, ∀ w ∈ F, u ∈ SL → w ∈ SR → PairAdj u w := by
          intro F hF u hu w hw huL hwR
          refine ⟨huL, hwR, ?_⟩
          have hu' : (matchLeft j, u.2) ∈ F := by
            have heq : (matchLeft j, u.2) = u := Prod.ext huL.2.symm rfl
            rw [heq]; exact hu
          have hw' : (matchRight j, w.2) ∈ F := by
            have heq : (matchRight j, w.2) = w := Prod.ext hwR.2.symm rfl
            rw [heq]; exact hw
          exact hF.1.2.2 j u.2 w.2 hu' hw'
        have hcone1 : ∀ y ∈ SL ∪ SR, K.IsFace {y} ∧
            ∀ F, (K.induced SX).IsFace F → K.IsFace (insert y F) := by
          intro y hy
          have hyInit : y ∈ initCols U (2 * (m'' + 2)) := by
            rcases hy with ⟨hyC, hyJ⟩ | ⟨hyC, hyJ⟩
            · exact ⟨hyC, by rw [hyJ]; simp only [jL, matchLeft, j]; omega⟩
            · exact ⟨hyC, by rw [hyJ]; simp only [jR, matchRight, j]; omega⟩
          have hyGe : 2 * (m'' + 1) ≤ y.1.val := by
            rcases hy with ⟨_, hyJ⟩ | ⟨_, hyJ⟩
            · rw [hyJ]; simp [jL, matchLeft, j]
            · rw [hyJ]; simp [jR, matchRight, j]
          refine ⟨⟨⟨Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩, fun F hF => ?_⟩
          · intro v1 hv1 v2 hv2 _
            simp only [Finset.mem_singleton] at hv1 hv2; rw [hv1, hv2]
          · intro j' c1 c2 h1 h2
            simp only [Finset.mem_singleton] at h1 h2
            exact absurd (congrArg Prod.fst (h1.trans h2.symm)) (matchLeft_ne_matchRight j' j')
          · intro v hv; simp only [Finset.mem_coe, Finset.mem_singleton] at hv; subst hv; exact hyInit
          · rw [hKX] at hF
            refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_⟩, ?_⟩
            · intro v1 hv1 v2 hv2 hcol
              rcases Finset.mem_insert.mp hv1 with rfl | hv1F <;>
                rcases Finset.mem_insert.mp hv2 with rfl | hv2F
              · rfl
              · have hlt2 := (hF.2 hv2F).2; have hc := congrArg Fin.val hcol; omega
              · have hlt1 := (hF.2 hv1F).2; have hc := congrArg Fin.val hcol; omega
              · exact hF.1.2.1 v1 hv1F v2 hv2F hcol
            · intro j' c1 c2 h1 h2
              rcases Finset.mem_insert.mp h1 with h1y | h1F <;>
                rcases Finset.mem_insert.mp h2 with h2y | h2F
              · exact absurd (congrArg Prod.fst (h1y.trans h2y.symm)) (matchLeft_ne_matchRight j' j')
              · have hlt2 : 2 * j'.val + 1 < 2 * (m'' + 1) := by
                  simpa [matchRight] using (hF.2 h2F).2
                have hcol1 : 2 * j'.val = y.1.val := by
                  simpa [matchLeft] using congrArg (fun z : JoinVertex n p α k s => z.1.val) h1y
                omega
              · have hlt1 : 2 * j'.val < 2 * (m'' + 1) := by
                  simpa [matchLeft] using (hF.2 h1F).2
                have hcol2 : 2 * j'.val + 1 = y.1.val := by
                  simpa [matchRight] using congrArg (fun z : JoinVertex n p α k s => z.1.val) h2y
                omega
              · exact hF.1.2.2 j' c1 c2 h1F h2F
            · intro v hv
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvF
              · exact hyInit
              · exact ⟨(hF.2 hvF).1, by have := (hF.2 hvF).2; omega⟩
        have hcone2 : ∀ u w, PairAdj u w → K.IsFace {u, w} ∧
            ∀ F, (K.induced SX).IsFace F → K.IsFace (insert u (insert w F)) := by
          intro u w hadj
          refine ⟨hPairFace u w hadj, fun F hF => ?_⟩
          rw [hKX] at hF
          rcases hadj with ⟨⟨huC, huJ⟩, ⟨hwC, hwJ⟩, hrel⟩
          refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_⟩, ?_⟩
          · intro v1 hv1 v2 hv2 hcol
            simp only [Finset.mem_insert] at hv1 hv2
            rcases hv1 with rfl | rfl | hv1F <;> rcases hv2 with rfl | rfl | hv2F
            · rfl
            · exact absurd (huJ.symm.trans (hcol.trans hwJ)) (matchLeft_ne_matchRight j j)
            · have := (hF.2 hv2F).2; have h1 := congrArg Fin.val huJ
              have hc := congrArg Fin.val hcol; simp only [jL, matchLeft, j] at h1; omega
            · exact absurd (hwJ.symm.trans (hcol.trans huJ)).symm (matchLeft_ne_matchRight j j)
            · rfl
            · have := (hF.2 hv2F).2; have h1 := congrArg Fin.val hwJ
              have hc := congrArg Fin.val hcol; simp only [jR, matchRight, j] at h1; omega
            · have := (hF.2 hv1F).2; have h1 := congrArg Fin.val huJ
              have hc := congrArg Fin.val hcol; simp only [jL, matchLeft, j] at h1; omega
            · have := (hF.2 hv1F).2; have h1 := congrArg Fin.val hwJ
              have hc := congrArg Fin.val hcol; simp only [jR, matchRight, j] at h1; omega
            · exact hF.1.2.1 v1 hv1F v2 hv2F hcol
          · intro j' c1 c2 h1 h2
            simp only [Finset.mem_insert] at h1 h2
            rcases h1 with h1u | h1w | h1F <;> rcases h2 with h2u | h2w | h2F
            · exact absurd (congrArg Prod.fst (h1u.trans h2u.symm)) (matchLeft_ne_matchRight j' j')
            · have hj' : j' = j := by
                have hv := congrArg Fin.val ((congrArg Prod.fst h1u).trans huJ)
                have hv' : 2 * j'.val = 2 * (m'' + 1) := by simpa [jL, matchLeft, j] using hv
                exact Fin.ext (by change j'.val = m'' + 1; omega)
              subst hj'
              have hc1 : c1 = u.2 := congrArg Prod.snd h1u
              have hc2 : c2 = w.2 := congrArg Prod.snd h2w
              rw [hc1, hc2]
              exact hrel
            · have hlt2 : 2 * j'.val + 1 < 2 * (m'' + 1) := by
                simpa [matchRight] using (hF.2 h2F).2
              have hv : 2 * j'.val = 2 * (m'' + 1) := by
                simpa [jL, matchLeft, j] using congrArg Fin.val ((congrArg Prod.fst h1u).trans huJ)
              omega
            · exact absurd ((congrArg Prod.fst h1w).trans hwJ) (matchLeft_ne_matchRight j' j)
            · exact absurd (congrArg Prod.fst (h1w.trans h2w.symm)) (matchLeft_ne_matchRight j' j')
            · exact absurd ((congrArg Prod.fst h1w).trans hwJ) (matchLeft_ne_matchRight j' j)
            · exact absurd ((congrArg Prod.fst h2u).trans huJ).symm (matchLeft_ne_matchRight j j')
            · have hlt1 : 2 * j'.val < 2 * (m'' + 1) := by
                simpa [matchLeft] using (hF.2 h1F).2
              have hv : 2 * j'.val + 1 = 2 * (m'' + 1) + 1 := by
                simpa [jR, matchRight, j] using congrArg Fin.val ((congrArg Prod.fst h2w).trans hwJ)
              omega
            · exact hF.1.2.2 j' c1 c2 h1F h2F
          · intro v hv
            simp only [Finset.mem_coe, Finset.mem_insert] at hv
            rcases hv with rfl | rfl | hvF
            · exact ⟨huC, by rw [huJ]; simp only [jL, matchLeft, j]; omega⟩
            · exact ⟨hwC, by rw [hwJ]; simp only [jR, matchRight, j]; omega⟩
            · exact ⟨(hF.2 hvF).1, by have := (hF.2 hvF).2; omega⟩
        refine ⟨hVert, fun r hr => ?_⟩
        refine join_bipartite_acyclic K SX SL SR hXL hXR hLR PairAdj
          (fun _ _ h => ⟨h.1, h.2.1⟩) hsub huniqL huniqR hfaceAdj
          (fun y hy => ⟨(hcone1 y hy).1, fun F hF => by convert (hcone1 y hy).2 F hF⟩)
          (fun u w hadj => ⟨by convert (hcone2 u w hadj).1,
            fun F hF => by convert (hcone2 u w hadj).2 F hF⟩)
          (by obtain ⟨c0, hc0⟩ := U.nonempty jL; exact ⟨(jL, c0), Or.inl ⟨hc0, rfl⟩⟩)
          hPairConn (2 * (m'' + 1)) (by omega) (by rw [hKX]; exact hXvert)
          (by rw [hKX]; exact hXacyc) r (by omega)
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hBaseVert, hBaseAcyc⟩ := hpairs (n / 2) (by omega) (le_refl _)
  by_cases heven : n % 2 = 0
  · have hEq : initCols U (2 * (n / 2)) = U.toSet := by
      ext v
      simp only [initCols, GBox.toSet, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _; have := v.1.isLt; omega
    rw [← hEq]
    exact hBaseAcyc i (by omega)
  · let jLast : Fin n := ⟨2 * (n / 2), by omega⟩
    let K := L.induced U.toSet
    let SX := initCols U (2 * (n / 2))
    let SY := oneCol U jLast
    have hSX_sub : SX ⊆ U.toSet := fun _ hv => hv.1
    have hKX : K.induced SX = L.induced SX := induced_induced L hSX_sub
    have hdisj : Disjoint SX SY := by
      rw [Set.disjoint_left]; intro v hvX hvY
      have h1 := hvX.2; have h2 := congrArg Fin.val hvY.2
      simp only [jLast] at h2; omega
    have hSYne : SY.Nonempty := by
      obtain ⟨c0, hc0⟩ := U.nonempty jLast
      exact ⟨(jLast, c0), hc0, rfl⟩
    have hsub : ∀ F, K.IsFace F → (F : Set (JoinVertex n p α k s)) ⊆ SX ∪ SY := by
      intro F hF v hv
      have hvU : v.2 ∈ U.col v.1 := hF.2 hv
      have hlt := v.1.isLt
      by_cases hlt' : v.1.val < 2 * (n / 2)
      · left; exact ⟨hvU, hlt'⟩
      · right; exact ⟨hvU, Fin.ext (by simp [jLast]; omega)⟩
    have huniq : ∀ F, K.IsFace F → ∀ v1 ∈ F, ∀ v2 ∈ F, v1 ∈ SY → v2 ∈ SY → v1 = v2 := by
      intro F hF v1 hv1 v2 hv2 h1 h2
      have hcol : v1.1 = v2.1 := h1.2.trans h2.2.symm
      exact Prod.ext hcol (hF.1.2.1 v1 hv1 v2 hv2 hcol)
    have hcone : ∀ y ∈ SY, K.IsFace {y} ∧ ∀ F, (K.induced SX).IsFace F → K.IsFace (insert y F) := by
      intro y ⟨hyC, hyJ⟩
      refine ⟨⟨⟨Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩, fun F hF => ?_⟩
      · intro v1 hv1 v2 hv2 _
        simp only [Finset.mem_singleton] at hv1 hv2; rw [hv1, hv2]
      · intro j' c1 c2 h1 h2
        simp only [Finset.mem_singleton] at h1 h2
        exact absurd (congrArg Prod.fst (h1.trans h2.symm)) (matchLeft_ne_matchRight j' j')
      · intro v hv; simp only [Finset.mem_coe, Finset.mem_singleton] at hv; subst hv; exact hyC
      · rw [hKX] at hF
        refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_⟩, ?_⟩
        · intro v1 hv1 v2 hv2 hcol
          rcases Finset.mem_insert.mp hv1 with rfl | hv1F <;>
            rcases Finset.mem_insert.mp hv2 with rfl | hv2F
          · rfl
          · have := (hF.2 hv2F).2; have h1 := congrArg Fin.val hyJ
            have hc := congrArg Fin.val hcol; simp only [jLast] at h1; omega
          · have := (hF.2 hv1F).2; have h1 := congrArg Fin.val hyJ
            have hc := congrArg Fin.val hcol; simp only [jLast] at h1; omega
          · exact hF.1.2.1 v1 hv1F v2 hv2F hcol
        · intro j' c1 c2 h1 h2
          rcases Finset.mem_insert.mp h1 with h1y | h1F <;>
            rcases Finset.mem_insert.mp h2 with h2y | h2F
          · exact absurd (congrArg Prod.fst (h1y.trans h2y.symm)) (matchLeft_ne_matchRight j' j')
          · have hv : 2 * j'.val = 2 * (n / 2) := by
              simpa [matchLeft, jLast] using congrArg Fin.val ((congrArg Prod.fst h1y).trans hyJ)
            have hjlt := j'.isLt; omega
          · have hv : 2 * j'.val + 1 = 2 * (n / 2) := by
              simpa [matchRight, jLast] using congrArg Fin.val ((congrArg Prod.fst h2y).trans hyJ)
            have hjlt := j'.isLt; omega
          · exact hF.1.2.2 j' c1 c2 h1F h2F
        · intro v hv
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvF
          · exact hyC
          · exact (hF.2 hvF).1
    refine join_discrete_acyclic K SX SY hdisj hSYne hsub huniq
      (fun y hy => ⟨(hcone y hy).1, fun F hF => by convert (hcone y hy).2 F hF⟩)
      (2 * (n / 2)) (by omega) (by rw [hKX]; exact hBaseVert)
      (by rw [hKX]; exact hBaseAcyc) i (by omega)

end BlagojevicTverberg
