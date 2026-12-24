import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Matrices

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from HMat/Block.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open scoped Quaternion

variable {ι κ γ δ : Type}

namespace QMat

def vcat (A : QMat ι γ) (B : QMat κ γ) : QMat (ι ⊕ κ) γ :=
  of (Sum.elim A B) (by
    classical
    obtain ⟨s, t, h⟩ := A.isFinite
    obtain ⟨s', t', h'⟩ := B.isFinite
    refine ⟨s.disjSum s', t ∪ t', ?_⟩
    rintro (i|i) j p
    · change A i j ≠ 0 at p
      exact ⟨Finset.inl_mem_disjSum.mpr (h p).1, Finset.mem_union_left _ (h p).2⟩
    · change B i j ≠ 0 at p
      exact ⟨Finset.inr_mem_disjSum.mpr (h' p).1, Finset.mem_union_right _ (h' p).2⟩)

@[simp] theorem vcat_inl (A : QMat ι γ) (B : QMat κ γ) (i j) :
    vcat A B (.inl i) j = A i j := rfl

@[simp] theorem vcat_inr (A : QMat ι γ) (B : QMat κ γ) (i j) :
    vcat A B (.inr i) j = B i j := rfl

def hcat (A : QMat γ ι) (B : QMat γ κ) : QMat γ (ι ⊕ κ) :=
  of (fun i => Sum.elim (A i) (B i)) (by
    classical
    obtain ⟨s, t, h⟩ := A.isFinite
    obtain ⟨s', t', h'⟩ := B.isFinite
    refine ⟨s ∪ s', t.disjSum t', ?_⟩
    rintro i (j|j) p
    · change A i j ≠ 0 at p
      exact ⟨Finset.mem_union_left _ (h p).1, Finset.inl_mem_disjSum.mpr (h p).2⟩
    · change B i j ≠ 0 at p
      exact ⟨Finset.mem_union_right _ (h' p).1, Finset.inr_mem_disjSum.mpr (h' p).2⟩)

@[simp] theorem hcat_inl (A : QMat γ ι) (B : QMat γ κ) (i j) :
    hcat A B i (.inl j) = A i j := rfl

@[simp] theorem hcat_inr (A : QMat γ ι) (B : QMat γ κ) (i j) :
    hcat A B i (.inr j) = B i j := rfl

def top (A : QMat (ι ⊕ κ) γ) : QMat ι γ :=
  of (fun i j => A (.inl i) j) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨s.toLeft, t, fun _ _ h' =>
      ⟨Finset.mem_toLeft.mpr (h h').1, (h h').2⟩⟩

@[simp] theorem top_apply (A : QMat (ι ⊕ κ) γ) (i j) :
    A.top i j = A (.inl i) j := rfl

@[simp] theorem top_vcat (A : QMat ι γ) (B : QMat κ γ) :
    (vcat A B).top = A := rfl

def bot (A : QMat (ι ⊕ κ) γ) : QMat κ γ :=
  of (fun i j => A (.inr i) j) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨s.toRight, t, fun _ _ h' =>
      ⟨Finset.mem_toRight.mpr (h h').1, (h h').2⟩⟩

@[simp] theorem bot_apply (A : QMat (ι ⊕ κ) γ) (i j) :
    A.bot i j = A (.inr i) j := rfl

@[simp] theorem bot_vcat (A : QMat ι γ) (B : QMat κ γ) :
    (vcat A B).bot = B := rfl

def left (A : QMat γ (ι ⊕ κ)) : QMat γ ι :=
  of (fun i j => A i (.inl j)) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨s, t.toLeft, fun _ _ h' =>
      ⟨(h h').1, Finset.mem_toLeft.mpr (h h').2⟩⟩

@[simp] theorem left_apply (A : QMat γ (ι ⊕ κ)) (i j) :
    A.left i j = A i (.inl j) := rfl

@[simp] theorem left_hcat (A : QMat γ ι) (B : QMat γ κ) :
    (hcat A B).left = A := rfl

def right (A : QMat γ (ι ⊕ κ)) : QMat γ κ :=
  of (fun i j => A i (.inr j)) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨s, t.toRight, fun _ _ h' =>
      ⟨(h h').1, Finset.mem_toRight.mpr (h h').2⟩⟩

@[simp] theorem right_apply (A : QMat γ (ι ⊕ κ)) (i j) :
    A.right i j = A i (.inr j) := rfl

@[simp] theorem right_hcat (A : QMat γ ι) (B : QMat γ κ) :
    (hcat A B).right = B := rfl

@[simp] theorem vcat_top_bot (A : QMat (ι ⊕ κ) γ) : vcat A.top A.bot = A :=
  ext (by rintro (i|i) j <;> rfl)

@[simp] theorem hcat_left_right (A : QMat γ (ι ⊕ κ)) : hcat A.left A.right = A :=
  ext (by rintro i (j|j) <;> rfl)

def block (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ) :
    QMat (ι ⊕ κ) (γ ⊕ δ) :=
  vcat (hcat A B) (hcat C D)

@[simp] theorem block_inl_inl (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ)
    (i j) : block A B C D (.inl i) (.inl j) = A i j := rfl

@[simp] theorem block_inl_inr (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ)
    (i j) : block A B C D (.inl i) (.inr j) = B i j := rfl

@[simp] theorem block_inr_inl (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ)
    (i j) : block A B C D (.inr i) (.inl j) = C i j := rfl

@[simp] theorem block_inr_inr (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ)
    (i j) : block A B C D (.inr i) (.inr j) = D i j := rfl

@[simp] theorem adj_vcat (A : QMat ι γ) (B : QMat κ γ) :
    (vcat A B).adj = hcat A.adj B.adj :=
  ext (by rintro i (j|j) <;> rfl)

@[simp] theorem adj_hcat (A : QMat γ ι) (B : QMat γ κ) :
    (hcat A B).adj = vcat A.adj B.adj :=
  ext (by rintro (i|i) j <;> rfl)

@[simp] theorem adj_block (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ) :
    (block A B C D).adj = block A.adj C.adj B.adj D.adj :=
  ext (by rintro (i|i) (j|j) <;> rfl)

@[simp] theorem left_adj (A : QMat (ι ⊕ κ) γ) : A.adj.left = A.top.adj := rfl

@[simp] theorem top_block (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ) :
    (block A B C D).top = hcat A B :=
  rfl

@[simp] theorem right_adj (A : QMat (ι ⊕ κ) γ) : A.adj.right = A.bot.adj := rfl

@[simp] theorem bot_block (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ) :
    (block A B C D).bot = hcat C D :=
  rfl

@[simp] theorem top_adj (A : QMat γ (ι ⊕ κ)) : A.adj.top = A.left.adj := rfl

@[simp] theorem left_block (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ) :
    (block A B C D).left = vcat A C :=
  ext (by rintro (i|i) j <;> rfl)

@[simp] theorem bot_adj (A : QMat γ (ι ⊕ κ)) : A.adj.bot = A.right.adj := rfl

@[simp] theorem right_block (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ) :
    (block A B C D).right = vcat B D :=
  ext (by rintro (i|i) j <;> rfl)

end QMat

namespace HMat

def block (A : HMat ι) (B : QMat ι κ) (C : HMat κ) : HMat (ι ⊕ κ) :=
  ⟨QMat.block A.mat B B.adj C.mat, by simp⟩

@[simp] theorem mat_block (A : HMat ι) (B : QMat ι κ) (C : HMat κ) :
    (block A B C).mat = QMat.block A.mat B B.adj C.mat := rfl

def aug (A : HMat ι) (b : QCol ι) (c : ℝ) : HMat (ι ⊕ Unit) :=
  block A b (scalar c)

@[simp] theorem mat_aug (A : HMat ι) (b : QCol ι) (c : ℝ) :
    (aug A b c).mat = QMat.block A.mat b b.adj (QMat.scalar c) := rfl

variable (M : HMat (ι ⊕ κ))

def ul : HMat ι :=
  ⟨M.mat.top.left, QMat.ext (fun _ _ => M.star_apply _ _)⟩

def ur : QMat ι κ := M.mat.top.right

def lr : HMat κ :=
  ⟨M.mat.bot.right, QMat.ext (fun _ _ => M.star_apply _ _)⟩

@[simp] theorem mat_ul : M.ul.mat = M.mat.top.left := rfl

theorem ur_def : M.ur = M.mat.top.right := rfl

@[simp] theorem ur_apply (i j) : M.ur i j = M (.inl i) (.inr j) := rfl

@[simp] theorem mat_lr : M.lr.mat = M.mat.bot.right := rfl

theorem adj_ur : M.ur.adj = M.mat.bot.left :=
  QMat.ext (fun _ _ => M.star_apply _ _)

@[simp] theorem block_parts : block M.ul M.ur M.lr = M := by
  apply ext
  rw [mat_block, mat_ul, mat_lr, adj_ur]
  apply QMat.ext
  rintro (i|i) (j|j) <;> rfl

variable (A : HMat ι) (B : QMat ι κ) (C : HMat κ)

@[simp] theorem ul_block : (block A B C).ul = A := rfl

@[simp] theorem ur_block : (block A B C).ur = B := rfl

@[simp] theorem lr_block : (block A B C).lr = C := rfl

@[simp] theorem block_inj (A' : HMat ι) (B' : QMat ι κ) (C' : HMat κ) :
    block A B C = block A' B' C' ↔ A = A' ∧ B = B' ∧ C = C' := by
  constructor
  · intro h
    exact ⟨congrArg ul h, congrArg ur h, congrArg lr h⟩
  rintro ⟨rfl, rfl, rfl⟩
  rfl

end HMat

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from HMat/Mask.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.HMat

open scoped Quaternion Classical

variable {ι κ : Type}

def onSet (s : Set ι) (A : HMat ι) : HMat ι :=
  ⟨(A.mat.rowsOn s).colsOn s, by simp [QMat.colsOn_rowsOn]⟩

variable (s : Set ι) (t : Set κ) (A B : HMat ι)

theorem mat_onSet : (A.onSet s).mat = (A.mat.rowsOn s).colsOn s := rfl

theorem onSet_apply (i j : ι) [Decidable (i ∈ s ∧ j ∈ s)] :
    A.onSet s i j = if i ∈ s ∧ j ∈ s then A i j else 0 := by
  by_cases h : j ∈ s <;> simp [mat_onSet, QMat.colsOn_apply, QMat.rowsOn_apply, h]

theorem onSet_ne_zero_iff (i j : ι) :
    A.onSet s i j ≠ 0 ↔ i ∈ s ∧ j ∈ s ∧ A i j ≠ 0 := by
  simp [onSet_apply]

@[simp] theorem onSet_univ : A.onSet Set.univ = A := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_empty : A.onSet ∅ = 0 := by
  apply ext; simp [mat_onSet]

theorem onSet_onSet (t : Set ι) :
    (A.onSet s).onSet t = A.onSet (s ∩ t) := by
  apply ext
  rw [mat_onSet, mat_onSet, mat_onSet, ← QMat.colsOn_rowsOn, QMat.rowsOn_rowsOn,
    QMat.colsOn_colsOn]

@[simp] theorem onSet_idem : (A.onSet s).onSet s = A.onSet s := by
  rw [onSet_onSet, Set.inter_self]

@[simp] theorem onSet_zero : (0 : HMat ι).onSet s = 0 := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_add : (A+B).onSet s = A.onSet s + B.onSet s := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_neg : (-A).onSet s = -A.onSet s := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_sub : (A-B).onSet s = A.onSet s - B.onSet s := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_smul (r : ℝ) : (r • A).onSet s = r • A.onSet s := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_rat_smul (r : ℚ) : (r • A).onSet s = r • A.onSet s := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_sum {α : Type*} (u : Finset α) (a : α → HMat ι) :
    (∑ i ∈ u, a i).onSet s = ∑ i ∈ u, (a i).onSet s := by
  apply ext; simp [mat_onSet]

def onSetLinear : HMat ι →ₗ[ℝ] HMat ι where
  toFun := onSet s
  map_add' := onSet_add s
  map_smul' r A := onSet_smul s A r

@[simp] theorem onSetLinear_apply : onSetLinear s A = A.onSet s := rfl

theorem onSet_coe (u : Finset ι) : A.onSet u = A.pull (QMat.diagId u) := by
  apply ext
  rw [mat_onSet, mat_pull, QMat.colsOn_coe, QMat.rowsOn_coe, QMat.adj_diagId]

theorem onSet_eq_self_iff_rowsOn : A.onSet s = A ↔ A.mat.rowsOn s = A.mat := by
  rw [← mat_inj, mat_onSet]
  constructor
  · intro h
    conv_lhs => rw [← h, ← QMat.colsOn_rowsOn, QMat.rowsOn_idem]
    exact h
  · intro h
    rw [h, ← QMat.adj_eq_iff, QMat.adj_colsOn, adj_mat, h]

theorem onSet_eq_self_iff_colsOn : A.onSet s = A ↔ A.mat.colsOn s = A.mat := by
  rw [onSet_eq_self_iff_rowsOn, ← QMat.adj_eq_iff, QMat.adj_rowsOn, adj_mat]

@[simp] theorem onSet_eq_self_coe (u : Finset ι) : A.onSet ↑u = A ↔ A.On u := by
  change _ ↔ A.mat.Rows u ∧ A.mat.Cols u
  rw [← QMat.rowsOn_eq_self_coe, ← QMat.colsOn_eq_self_coe,
    ← onSet_eq_self_iff_rowsOn, ← onSet_eq_self_iff_colsOn, and_self]

@[simp] theorem on_onSet_coe (u : Finset ι) : (A.onSet u).On u :=
  (onSet_eq_self_coe ..).mp (onSet_idem ..)

section

variable {A}

theorem On.onSet {u} (h : A.On u) : (A.onSet s).On u :=
  ⟨(h.1.rowsOn _).colsOn _, (h.2.rowsOn _).colsOn _⟩

theorem On.onSet_eq_filter {u} (h : A.On u) [DecidablePred (· ∈ s)] :
    A.onSet s = A.onSet (u.filter (· ∈ s)) := by
  rw [Finset.coe_filter]
  change _ = A.onSet (↑u ∩ s)
  rw [← onSet_onSet, (onSet_eq_self_coe ..).mpr h]

theorem On.onSet_filter {u} (h : A.On u) [DecidablePred (· ∈ s)] :
    (A.onSet s).On (u.filter (· ∈ s)) := by
  rw [h.onSet_eq_filter s]; exact on_onSet_coe ..

theorem EntriesIn.onSet {S : Type} [SetLike S ℍ] [ZeroMemClass S ℍ] {U : S}
    (h : A.EntriesIn U) : (A.onSet s).EntriesIn U :=
  (QMat.EntriesIn.rowsOn _ h).colsOn _

end

theorem onSet_pull (M : QMat ι κ) : (A.pull M).onSet t = A.pull (M.colsOn t) := by
  apply ext
  rw [mat_onSet, mat_pull, mat_pull, QMat.rowsOn_mul, QMat.rowsOn_mul, QMat.colsOn_mul,
    QMat.adj_colsOn]

theorem onSet_push (M : QMat κ ι) : (A.push M).onSet t = A.push (M.rowsOn t) := by
  apply ext
  rw [mat_onSet, mat_push, mat_push, QMat.rowsOn_mul, QMat.rowsOn_mul, QMat.colsOn_mul,
    QMat.adj_rowsOn]

theorem pull_onSet (M : QMat ι κ) : (A.onSet s).pull M = A.pull (M.rowsOn s) := by
  apply ext
  rw [mat_pull, mat_onSet, mat_pull, ← QMat.colsOn_mul, QMat.mul_rowsOn,
    ← QMat.mul_rowsOn, QMat.adj_rowsOn]

theorem push_onSet (M : QMat κ ι) : (A.onSet s).push M = A.push (M.colsOn s) := by
  apply ext
  rw [mat_push, mat_onSet, mat_push, ← QMat.colsOn_mul, QMat.mul_rowsOn,
    ← QMat.mul_rowsOn, QMat.adj_colsOn]

theorem onSet_sq (M : QMat ι κ) : M.sq.onSet t = (M.colsOn t).sq := by
  apply ext
  rw [mat_onSet, mat_sq, mat_sq, QMat.rowsOn_mul, QMat.colsOn_mul, QMat.adj_colsOn]

theorem onSet_cov (M : QMat ι κ) : M.cov.onSet s = (M.rowsOn s).cov := by
  apply ext
  rw [mat_onSet, mat_cov, mat_cov, QMat.rowsOn_mul, QMat.colsOn_mul, QMat.adj_rowsOn]

theorem quad_onSet (x : QCol ι) : (A.onSet s).quad x = A.quad (x.rowsOn s) :=
  congrArg tr (pull_onSet s A x)

theorem onSet_mono : Monotone (onSet s) := by
  intro A B h x; rw [quad_onSet, quad_onSet]; exact h _

theorem onSet_nonneg {A : HMat ι} (h : 0 ≤ A) : 0 ≤ A.onSet s :=
  (onSet_zero s).ge.trans (onSet_mono s h)

theorem posDefOn_onSet {u : Finset ι} (hu : ↑u ⊆ s) :
    (A.onSet s).PosDefOn u ↔ A.PosDefOn u := by
  unfold PosDefOn
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  have : x.rowsOn s = x := (QMat.rowsOn_eq_self ..).mpr fun _ _ p => hu (hx p)
  rw [quad_onSet, this]

theorem PosDefOn.onSet_filter {A : HMat ι} {u : Finset ι} (h : A.PosDefOn u)
    [DecidablePred (· ∈ s)] :
    (A.onSet s).PosDefOn (u.filter (· ∈ s)) := by
  rw [posDefOn_onSet _ _ (fun _ hi => (Finset.mem_filter.mp hi).2)]
  intro x hx
  exact h (hx.mono (Finset.filter_subset ..))

end Conjectures.Bsd.SeedEcTower.HMat

end

end


/- Adapted from HMat/Ren/Defs.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

variable {ι κ γ : Type}

namespace HMat

@[simp] theorem mat_ren (A : HMat ι) (f : ι → κ) :
    (A.ren f).mat = A.mat.ren f f := rfl

variable {A : HMat ι} {s : Finset ι}

theorem On.ren_eq (h : A.On s) (f : ι → κ) :
    A.ren f = A.pull (QMat.selectOn s f) :=
  ext (QMat.On.ren_eq h f)

theorem ren_eq_pull [Finite ι] (A : HMat ι) (f : ι → κ) :
    A.ren f = A.pull (QMat.select f) :=
  ext (QMat.ren_eq_select _ _ _)

theorem On.ren_congr (h : A.On s) {f g : ι → κ} (hf : Set.EqOn f g s) :
    A.ren f = A.ren g :=
  ext (QMat.On.ren_congr h hf)

@[simp] theorem ren_id (A : HMat ι) : A.ren id = A :=
  ext (QMat.ren_id _)

@[simp] theorem ren_ren (A : HMat ι) (f : ι → κ) (g : κ → γ) :
    (A.ren f).ren g = A.ren (g ∘ f) :=
  ext (QMat.ren_ren _ f f g g)

theorem ren_pull (A : HMat ι) (M : QMat ι κ) (f : κ → γ) :
    (A.pull M).ren f = A.pull (M.renR f) := by
  apply ext
  rw [mat_ren, mat_pull, mat_pull, QMat.ren_mul, QMat.renL_mul, QMat.adj_renR]

theorem ren_push (A : HMat ι) (M : QMat κ ι) (f : κ → γ) :
    (A.push M).ren f = A.push (M.renL f) := by
  apply ext
  rw [mat_ren, mat_push, mat_push, QMat.ren_mul, QMat.renL_mul, QMat.adj_renL]

@[simp] theorem renLinear_apply (f : ι → κ) (A : HMat ι) :
    renLinear f A = A.ren f := rfl

@[simp] theorem ren_zero (f : ι → κ) :
    (0 : HMat ι).ren f = 0 :=
  map_zero (renLinear f)

@[simp] theorem ren_neg (A : HMat ι) (f : ι → κ) :
    (-A).ren f = - A.ren f :=
  map_neg (renLinear f) A

@[simp] theorem ren_sub (A B : HMat ι) (f : ι → κ) :
    (A-B).ren f = A.ren f - B.ren f :=
  map_sub (renLinear f) A B

@[simp] theorem ren_rat_smul (q : ℚ) (A : HMat ι) (f : ι → κ) :
    (q • A).ren f = q • A.ren f :=
  map_rat_smul (renLinear f) q A

@[simp] theorem ren_sum {α : Type*} (s : Finset α) (A : α → HMat ι)
    (f : ι → κ) :
    (∑ i ∈ s, A i).ren f = ∑ i ∈ s, (A i).ren f :=
  map_sum (renLinear f) A s

end HMat

namespace QMat

open HMat

theorem sq_renR (A : QMat ι κ) (f : κ → γ) :
    (A.renR f).sq = A.sq.ren f := by
  apply HMat.ext
  rw [mat_sq, mat_ren, mat_sq, ren_mul, adj_renR]

theorem cov_renL (A : QMat ι κ) (f : ι → γ) :
    (A.renL f).cov = A.cov.ren f := by
  apply HMat.ext
  rw [mat_cov, mat_ren, mat_cov, ren_mul, adj_renL]

theorem herm_ren (A : QMat ι ι) (f : ι → κ) :
    (A.ren f f).herm = A.herm.ren f := by
  apply HMat.ext
  rw [mat_herm, mat_ren, mat_herm, ren_smul, ren_add, adj_ren]

end QMat

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from QMat/Entries.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.QMat

variable {ι κ γ δ : Type}

variable {S : Type} [SetLike S ℍ] {s : S}

variable {A B : QMat ι κ}

theorem EntriesIn.mono {t : S} (hA : A.EntriesIn s) (h : (s : Set ℍ) ⊆ t) :
    A.EntriesIn t :=
  fun i j => h (hA i j)

@[simp] theorem entriesIn_scalar {q : ℍ} : (scalar q).EntriesIn s ↔ q ∈ s :=
  ⟨fun h => h () (), fun h _ _ => h⟩

theorem EntriesIn.adj [StarMemClass S ℍ] (hA : A.EntriesIn s) :
    A.adj.EntriesIn s :=
  fun i j => star_mem (hA j i)

@[simp] theorem entriesIn_adj [StarMemClass S ℍ] :
    A.adj.EntriesIn s ↔ A.EntriesIn s :=
  ⟨fun h => by simpa only [adj_adj] using h.adj, EntriesIn.adj⟩

section Subring

variable [SubringClass S ℍ]

@[simp] theorem entriesIn_zero (s : S) : (0 : QMat ι κ).EntriesIn s :=
  fun _ _ => zero_mem s

theorem EntriesIn.add (hA : A.EntriesIn s) (hB : B.EntriesIn s) :
    (A+B).EntriesIn s := by
  intro i j
  rw [add_apply]; exact add_mem (hA i j) (hB i j)

theorem EntriesIn.neg (hA : A.EntriesIn s) : (-A).EntriesIn s := by
  intro i j
  rw [neg_apply]; exact neg_mem (hA i j)

@[simp] theorem entriesIn_neg : (-A).EntriesIn s ↔ A.EntriesIn s :=
  ⟨fun h => by simpa only [neg_neg] using h.neg, EntriesIn.neg⟩

theorem EntriesIn.sub (hA : A.EntriesIn s) (hB : B.EntriesIn s) :
    (A-B).EntriesIn s := by
  intro i j
  rw [sub_apply]; exact sub_mem (hA i j) (hB i j)

theorem EntriesIn.smul (hA : A.EntriesIn s) {r : ℝ} (hr : (r : ℍ) ∈ s) :
    (r • A).EntriesIn s := by
  intro i j
  rw [smul_apply, ← Quaternion.coe_mul_eq_smul]
  exact mul_mem hr (hA i j)

theorem EntriesIn.mul {B : QMat κ γ} (hA : A.EntriesIn s) (hB : B.EntriesIn s) :
    (A * B).EntriesIn s := by
  obtain ⟨t, ht⟩ := A.exists_cols
  intro i j
  rw [mul_apply_of_cols ht]
  exact sum_mem (fun k _ => mul_mem (hA i k) (hB k j))

theorem entriesIn_sum {α : Type*} {t : Finset α} {f : α → QMat ι κ}
    (h : ∀ x ∈ t, (f x).EntriesIn s) :
    (∑ x ∈ t, f x).EntriesIn s := by
  intro i j
  rw [sum_apply]
  exact sum_mem (fun x hx => h x hx i j)

@[simp] theorem entriesIn_select (s : S) [Finite ι] (f : ι → κ) :
    (select f).EntriesIn s := by
  classical
  intro i j
  rw [select_apply]
  split
  · exact one_mem s
  · exact zero_mem s

@[simp] theorem entriesIn_pick (s : S) (t : Finset ι) :
    (pick t).EntriesIn s :=
  entriesIn_select s _

@[simp] theorem entriesIn_one (s : S) [Finite ι] :
    (1 : QMat ι ι).EntriesIn s :=
  entriesIn_select s _

@[simp] theorem entriesIn_diagId (s : S) (t : Finset ι) :
    (diagId t).EntriesIn s := by
  classical
  intro i j
  rw [diagId_apply]
  split
  · exact one_mem s
  · exact zero_mem s

@[simp] theorem entriesIn_single {i : ι} {j : κ} {q : ℍ} :
    (single i j q).EntriesIn s ↔ q ∈ s := by
  classical
  constructor
  · intro h; simpa [single_apply] using h i j
  · intro h k l
    rw [single_apply]
    split
    · exact h
    · exact zero_mem s

@[simp] theorem entriesIn_unitRow (s : S) (i : ι) : (unitRow i).EntriesIn s :=
  entriesIn_single.mpr (one_mem s)

@[simp] theorem entriesIn_unitCol (s : S) (i : ι) : (unitCol i).EntriesIn s :=
  entriesIn_single.mpr (one_mem s)

end Subring

section Subfield

variable [SubfieldClass S ℍ]

theorem EntriesIn.rat_smul (hA : A.EntriesIn s) (r : ℚ) :
    (r • A).EntriesIn s := by
  intro i j
  rw [rat_smul_apply, Rat.smul_def]
  exact mul_mem (SubfieldClass.ratCast_mem s r) (hA i j)

variable [StarMemClass S ℍ]

theorem subfield_re_mem {q : ℍ} (h : q ∈ s) : (q.re : ℍ) ∈ s := by
  have H : (2 : ℍ) ∈ s := by simp
  have H2 : (2 : ℍ) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℝ ℍ)]
    exact ((map_ne_zero _).mpr (by norm_num : (2 : ℝ) ≠ 0))
  have hh := mul_mem (inv_mem H) (add_mem h (star_mem h))
  rwa [Quaternion.self_add_star, inv_mul_cancel_left₀ H2] at hh

theorem EntriesIn.tr_mem {A : QMat ι ι} (hA : A.EntriesIn s) :
    (A.tr : ℍ) ∈ s := by
  obtain ⟨t, ht⟩ := A.exists_rows
  change (algebraMap ℝ ℍ) A.tr ∈ s
  rw [tr_of_rows ht, map_sum]
  exact sum_mem (fun i _ => subfield_re_mem (hA i i))

end Subfield

end Conjectures.Bsd.SeedEcTower.QMat

end

end


/- Adapted from QMat/Rank/Defs.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.QMat

variable {ι κ η : Type}

def rowMap (A : QMat ι κ) : QRow ι →ₗ[ℝ] QRow κ where
  toFun x := x * A
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul _ _ _

@[simp] theorem rowMap_apply (A : QMat ι κ) (x : QRow ι) : A.rowMap x = x * A := rfl

def colMap (A : QMat ι κ) : QCol κ →ₗ[ℝ] QCol ι where
  toFun x := A * x
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul _ _ _

@[simp] theorem colMap_apply (A : QMat ι κ) (x : QCol κ) : A.colMap x = A * x := rfl

def rowSpace (A : QMat ι κ) : Submodule ℝ (QRow κ) := LinearMap.range A.rowMap

def colSpace (A : QMat ι κ) : Submodule ℝ (QCol ι) := LinearMap.range A.colMap

def RowLE (A : QMat ι κ) (B : QMat η κ) : Prop := ∃ C : QMat ι η, A = C * B

def ColLE (A : QMat ι κ) (B : QMat ι η) : Prop := ∃ C : QMat η κ, A = B * C

def rank (A : QMat ι κ) : ℕ := Module.finrank ℝ A.rowSpace / 4

def IsFullRow (A : QMat ι κ) : Prop := ∀ x : QRow ι, x * A = 0 → x = 0

def IsFullCol (A : QMat ι κ) : Prop := ∀ x : QCol κ, A * x = 0 → x = 0

structure IsPinv (A : QMat ι κ) (B : QMat κ ι) : Prop where
  aba : A * B * A = A
  bab : B * A * B = B
  adj_ab : (A * B).adj = A * B
  adj_ba : (B * A).adj = B * A

open scoped Classical in

def pinv (A : QMat ι κ) : QMat κ ι := if h : ∃ B, A.IsPinv B then h.choose else 0

def rowProj (A : QMat ι κ) : QMat κ κ := A.pinv * A

def colProj (A : QMat ι κ) : QMat ι ι := A * A.pinv

variable {A : QMat ι κ}

theorem isFullRow_iff_injective : A.IsFullRow ↔ Function.Injective A.rowMap :=
  (injective_iff_map_eq_zero A.rowMap).symm

theorem IsFullRow.injective (h : A.IsFullRow) : Function.Injective A.rowMap :=
  isFullRow_iff_injective.mp h

theorem IsFullRow.adj (h : A.IsFullRow) : A.adj.IsFullCol := by
  intro x hx
  have ha := congrArg QMat.adj hx
  rw [adj_mul, adj_adj, adj_zero] at ha
  exact adj_eq_iff.mp ((h _ ha).trans adj_zero.symm)

theorem isFullCol_iff_injective : A.IsFullCol ↔ Function.Injective A.colMap :=
  (injective_iff_map_eq_zero A.colMap).symm

theorem IsFullCol.injective (h : A.IsFullCol) : Function.Injective A.colMap :=
  isFullCol_iff_injective.mp h

theorem IsFullCol.adj (h : A.IsFullCol) : A.adj.IsFullRow := by
  intro x hx
  have ha := congrArg QMat.adj hx
  rw [adj_mul, adj_adj, adj_zero] at ha
  exact adj_eq_iff.mp ((h _ ha).trans adj_zero.symm)

@[simp] theorem isFullRow_adj : A.adj.IsFullRow ↔ A.IsFullCol :=
  ⟨fun h => adj_adj A ▸ h.adj, IsFullCol.adj⟩

@[simp] theorem isFullCol_adj : A.adj.IsFullCol ↔ A.IsFullRow :=
  ⟨fun h => adj_adj A ▸ h.adj, IsFullRow.adj⟩

end Conjectures.Bsd.SeedEcTower.QMat

end

end


/- Adapted from HMat/Det.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open scoped Quaternion

variable {ι κ : Type} [Finite ι]

namespace QMat

instance : Inv (QMat ι ι) := ⟨Ring.inverse⟩

variable {A B : QMat ι ι}

theorem inv_eq_zero_of_not_isUnit (h : ¬ IsUnit A) : A⁻¹ = 0 :=
  Ring.inverse_non_unit A h

theorem mul_inv (h : IsUnit A) : A * A⁻¹ = 1 := Ring.mul_inverse_cancel A h

theorem inv_mul (h : IsUnit A) : A⁻¹ * A = 1 := Ring.inverse_mul_cancel A h

theorem isUnit_iff_isFullCol : IsUnit A ↔ A.IsFullCol := by
  constructor
  · intro h x hx
    calc x = (A⁻¹ * A) * x := by rw [inv_mul h, one_mul]
         _ = 0 := by rw [mul_assoc, hx, mul_zero]
  · intro h
    have hi : Function.Injective (mulLinear A : QMat ι ι →ₗ[ℝ] QMat ι ι) := by
      intro X Y he
      change A * X = A * Y at he
      apply ext_col
      intro j
      apply h.injective
      rw [colMap_apply, colMap_apply, ← mul_assoc, ← mul_assoc, he]
    exact IsUnit.isUnit_iff_mulLeft_bijective.mpr
      ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem IsFullCol.isUnit (h : A.IsFullCol) : IsUnit A :=
  isUnit_iff_isFullCol.mpr h

@[simp] theorem isUnit_adj : IsUnit A.adj ↔ IsUnit A := by
  constructor
  · intro h
    simpa using h.star
  · exact fun h => h.star

theorem isUnit_iff_isFullRow : IsUnit A ↔ A.IsFullRow := by
  rw [← isUnit_adj, isUnit_iff_isFullCol, isFullCol_adj]

theorem IsFullRow.isUnit (h : A.IsFullRow) : IsUnit A :=
  isUnit_iff_isFullRow.mpr h

theorem isUnit_of_mul_eq_one (h : A * B = 1) : IsUnit A := by
  rw [isUnit_iff_isFullRow]
  intro x hx
  calc x = x * (A * B) := by rw [h, mul_one]
       _ = 0 := by rw [← mul_assoc, hx, zero_mul]

theorem isUnit_of_mul_eq_one_left (h : B * A = 1) : IsUnit A := by
  rw [isUnit_iff_isFullCol]
  intro x hx
  calc x = (B * A) * x := by rw [h, one_mul]
       _ = 0 := by rw [mul_assoc, hx, mul_zero]

theorem inv_eq_of_mul_eq_one (h : A * B = 1) : A⁻¹ = B := by
  calc A⁻¹ = A⁻¹ * (A * B) := by rw [h, mul_one]
       _ = B := by rw [← mul_assoc, inv_mul (isUnit_of_mul_eq_one h), one_mul]

theorem inv_eq_of_mul_eq_one_left (h : B * A = 1) : A⁻¹ = B := by
  calc A⁻¹ = (B * A) * A⁻¹ := by rw [h, one_mul]
       _ = B := by rw [mul_assoc, mul_inv (isUnit_of_mul_eq_one_left h), mul_one]

@[simp] theorem adj_inv (X : QMat ι ι) : X⁻¹.adj = X.adj⁻¹ := by
  by_cases h : IsUnit X
  · exact (inv_eq_of_mul_eq_one (by rw [← adj_mul, inv_mul h, adj_one])).symm
  rw [inv_eq_zero_of_not_isUnit h,
    inv_eq_zero_of_not_isUnit (mt isUnit_adj.mp h), adj_zero]

theorem inv_inv (h : IsUnit A) : A⁻¹⁻¹ = A :=
  inv_eq_of_mul_eq_one (inv_mul h)

theorem isUnit_inv (h : IsUnit A) : IsUnit A⁻¹ :=
  isUnit_of_mul_eq_one (inv_mul h)

def gdet {γ : Type} [Finite γ] (X : QMat γ γ) : ℝ :=
  √(√(|LinearMap.det X.colMap|))

theorem gdet_nonneg (X : QMat ι ι) : 0 ≤ X.gdet :=
  Real.sqrt_nonneg _

theorem gdet_pos : 0 < A.gdet ↔ IsUnit A := by
  rw [gdet, Real.sqrt_pos, Real.sqrt_pos, abs_pos, ← isUnit_iff_ne_zero,
    ← LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot, isUnit_iff_isFullCol, isFullCol_iff_injective]

theorem gdet_eq_zero : A.gdet = 0 ↔ ¬ IsUnit A := by
  rw [← gdet_pos]
  exact ⟨fun h h' => h'.ne' h, fun h => le_antisymm (not_lt.mp h) A.gdet_nonneg⟩

@[simp] theorem gdet_one : (1 : QMat ι ι).gdet = 1 := by
  have h : (1 : QMat ι ι).colMap = 1 := LinearMap.ext fun _ => one_mul _
  simp [gdet, h]

theorem gdet_mul (X Y : QMat ι ι) : (X * Y).gdet = X.gdet * Y.gdet := by
  have h : (X * Y).colMap = X.colMap.comp Y.colMap :=
    LinearMap.ext fun _ => mul_assoc ..
  rw [gdet, h, LinearMap.det_comp, abs_mul, Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_mul (Real.sqrt_nonneg _)]
  rfl

end QMat

namespace HMat

instance : Inv (HMat ι) := ⟨fun A => ⟨A.mat⁻¹, by simp⟩⟩

@[simp] theorem mat_inv (A : HMat ι) : A⁻¹.mat = A.mat⁻¹ := rfl

def schur (A : HMat ι) (B : QMat ι κ) (C : HMat κ) : HMat κ :=
  C - A⁻¹.pull B

def det (A : HMat ι) : ℝ := A.mat.gdet

theorem det_nonneg (A : HMat ι) : 0 ≤ A.det := A.mat.gdet_nonneg

theorem det_pos {A : HMat ι} : 0 < A.det ↔ IsUnit A.mat := QMat.gdet_pos

@[simp] theorem det_one : (1 : HMat ι).det = 1 := QMat.gdet_one

open scoped Classical in

def detP (A : HMat ι) : ℝ := if A.PosDef then A.det else 0

theorem detP_nonneg (A : HMat ι) : 0 ≤ A.detP := by
  rw [detP]; split
  · exact A.det_nonneg
  · exact le_rfl

theorem detP_of_not_posDef {A : HMat ι} (h : ¬ A.PosDef) : A.detP = 0 := by
  simp [detP, h]

theorem PosDef.detP_eq {A : HMat ι} (h : A.PosDef) : A.detP = A.det := by
  simp [detP, h]

section Positive

variable {A : HMat ι}

theorem PosDef.isUnit (h : A.PosDef) : IsUnit A.mat := by
  rw [QMat.isUnit_iff_isFullCol]
  intro x hx
  by_contra hne
  apply (h hne).ne'
  rw [quad, QMat.mul_assoc, hx, QMat.mul_zero, QMat.tr_zero]

theorem PosDef.mul_inv (h : A.PosDef) : A.mat * A⁻¹.mat = 1 :=
  QMat.mul_inv h.isUnit

theorem PosDef.inv_mul (h : A.PosDef) : A⁻¹.mat * A.mat = 1 :=
  QMat.inv_mul h.isUnit

theorem PosDef.inv_inv (h : A.PosDef) : A⁻¹⁻¹ = A :=
  ext (QMat.inv_inv h.isUnit)

theorem PosDef.det_pos (h : A.PosDef) : 0 < A.det :=
  HMat.det_pos.mpr h.isUnit

@[simp] theorem detP_pos : 0 < A.detP ↔ A.PosDef := by
  by_cases h : A.PosDef
  · simp [h.detP_eq, h, h.det_pos]
  · simp [detP_of_not_posDef h, h]

@[simp] theorem detP_eq_zero : A.detP = 0 ↔ ¬ A.PosDef :=
  ⟨fun h h' => (detP_pos.mpr h').ne' h, detP_of_not_posDef⟩

end Positive

end HMat

def QMat.vol (X : QMat κ ι) : ℝ := X.sq.det

theorem QMat.vol_nonneg (X : QMat κ ι) : 0 ≤ X.vol := X.sq.det_nonneg

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from HMat/BlockAlgebra.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open scoped Quaternion

variable {ι κ γ δ : Type}

namespace QMat

theorem eq_iff_top_bot (A B : QMat (ι ⊕ κ) γ) :
    A = B ↔ A.top = B.top ∧ A.bot = B.bot :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h => by
    rw [← vcat_top_bot A, h.1, h.2, vcat_top_bot]⟩

theorem eq_iff_left_right (A B : QMat γ (ι ⊕ κ)) :
    A = B ↔ A.left = B.left ∧ A.right = B.right :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h => by
    rw [← hcat_left_right A, h.1, h.2, hcat_left_right]⟩

theorem Rows.top {A : QMat (ι ⊕ κ) γ} {s} (h : A.Rows s) :
    A.top.Rows s.toLeft :=
  fun _ _ p => Finset.mem_toLeft.mpr (h p)

theorem Rows.bot {A : QMat (ι ⊕ κ) γ} {s} (h : A.Rows s) :
    A.bot.Rows s.toRight :=
  fun _ _ p => Finset.mem_toRight.mpr (h p)

theorem Rows.left {A : QMat γ (ι ⊕ κ)} {s} (h : A.Rows s) :
    A.left.Rows s := fun _ _ p => h p

theorem Rows.right {A : QMat γ (ι ⊕ κ)} {s} (h : A.Rows s) :
    A.right.Rows s := fun _ _ p => h p

theorem mul_split (A : QMat γ (ι ⊕ κ)) (B : QMat (ι ⊕ κ) δ) :
    A * B = A.left * B.top + A.right * B.bot := by
  obtain ⟨s, h⟩ := B.exists_rows
  have h' : B.Rows (s.toLeft.disjSum s.toRight) := by
    rw [Finset.toLeft_disjSum_toRight]
    exact h
  apply ext; intro i j
  rw [add_apply, mul_apply_of_rows A h', Finset.sum_disjSum,
    mul_apply_of_rows _ h.top, mul_apply_of_rows _ h.bot]
  rfl

theorem tr_split (A : QMat (ι ⊕ κ) (ι ⊕ κ)) :
    A.tr = A.top.left.tr + A.bot.right.tr := by
  obtain ⟨s, h⟩ := A.exists_rows
  have h' : A.Rows (s.toLeft.disjSum s.toRight) := by
    rw [Finset.toLeft_disjSum_toRight]
    exact h
  rw [tr_of_rows h', Finset.sum_disjSum, tr_of_rows h.top.left, tr_of_rows h.bot.right]
  rfl

def topLinear : QMat (ι ⊕ κ) γ →ₗ[ℝ] QMat ι γ where
  toFun := top
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem top_zero : (0 : QMat (ι ⊕ κ) γ).top = 0 := rfl

theorem top_add (A B : QMat (ι ⊕ κ) γ) : (A+B).top = A.top + B.top := rfl

theorem top_sub (A B : QMat (ι ⊕ κ) γ) : (A-B).top = A.top - B.top := rfl

theorem top_neg (A : QMat (ι ⊕ κ) γ) : (-A).top = -A.top := rfl

theorem top_smul (r : ℝ) (A : QMat (ι ⊕ κ) γ) :
    (r • A).top = r • A.top := rfl

theorem top_mul (A : QMat (ι ⊕ κ) γ) (B : QMat γ δ) :
    (A * B).top = A.top * B := rfl

theorem top_hcat (A : QMat (ι ⊕ κ) γ) (B : QMat (ι ⊕ κ) δ) :
    (hcat A B).top = hcat A.top B.top :=
  ext (by rintro i (j|j) <;> rfl)

def botLinear : QMat (ι ⊕ κ) γ →ₗ[ℝ] QMat κ γ where
  toFun := bot
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bot_zero : (0 : QMat (ι ⊕ κ) γ).bot = 0 := rfl

theorem bot_add (A B : QMat (ι ⊕ κ) γ) : (A+B).bot = A.bot + B.bot := rfl

theorem bot_sub (A B : QMat (ι ⊕ κ) γ) : (A-B).bot = A.bot - B.bot := rfl

theorem bot_neg (A : QMat (ι ⊕ κ) γ) : (-A).bot = -A.bot := rfl

theorem bot_smul (r : ℝ) (A : QMat (ι ⊕ κ) γ) :
    (r • A).bot = r • A.bot := rfl

theorem bot_mul (A : QMat (ι ⊕ κ) γ) (B : QMat γ δ) :
    (A * B).bot = A.bot * B := rfl

theorem bot_hcat (A : QMat (ι ⊕ κ) γ) (B : QMat (ι ⊕ κ) δ) :
    (hcat A B).bot = hcat A.bot B.bot :=
  ext (by rintro i (j|j) <;> rfl)

def leftLinear : QMat γ (ι ⊕ κ) →ₗ[ℝ] QMat γ ι where
  toFun := left
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem left_zero : (0 : QMat γ (ι ⊕ κ)).left = 0 := rfl

theorem left_add (A B : QMat γ (ι ⊕ κ)) : (A+B).left = A.left + B.left := rfl

theorem left_sub (A B : QMat γ (ι ⊕ κ)) : (A-B).left = A.left - B.left := rfl

theorem left_neg (A : QMat γ (ι ⊕ κ)) : (-A).left = -A.left := rfl

theorem left_smul (r : ℝ) (A : QMat γ (ι ⊕ κ)) :
    (r • A).left = r • A.left := rfl

theorem left_mul (A : QMat δ γ) (B : QMat γ (ι ⊕ κ)) :
    (A * B).left = A * B.left := rfl

theorem left_vcat (A : QMat γ (ι ⊕ κ)) (B : QMat δ (ι ⊕ κ)) :
    (vcat A B).left = vcat A.left B.left :=
  ext (by rintro (i|i) j <;> rfl)

def rightLinear : QMat γ (ι ⊕ κ) →ₗ[ℝ] QMat γ κ where
  toFun := right
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem right_zero : (0 : QMat γ (ι ⊕ κ)).right = 0 := rfl

theorem right_add (A B : QMat γ (ι ⊕ κ)) : (A+B).right = A.right + B.right := rfl

theorem right_sub (A B : QMat γ (ι ⊕ κ)) : (A-B).right = A.right - B.right := rfl

theorem right_neg (A : QMat γ (ι ⊕ κ)) : (-A).right = -A.right := rfl

theorem right_smul (r : ℝ) (A : QMat γ (ι ⊕ κ)) :
    (r • A).right = r • A.right := rfl

theorem right_mul (A : QMat δ γ) (B : QMat γ (ι ⊕ κ)) :
    (A * B).right = A * B.right := rfl

theorem right_vcat (A : QMat γ (ι ⊕ κ)) (B : QMat δ (ι ⊕ κ)) :
    (vcat A B).right = vcat A.right B.right :=
  ext (by rintro (i|i) j <;> rfl)

theorem top_left (A : QMat (ι ⊕ κ) (γ ⊕ δ)) :
    A.left.top = A.top.left := rfl

theorem top_right (A : QMat (ι ⊕ κ) (γ ⊕ δ)) :
    A.right.top = A.top.right := rfl

theorem bot_left (A : QMat (ι ⊕ κ) (γ ⊕ δ)) :
    A.left.bot = A.bot.left := rfl

theorem bot_right (A : QMat (ι ⊕ κ) (γ ⊕ δ)) :
    A.right.bot = A.bot.right := rfl

section Diagonal

variable [Finite ι] [Finite κ]

theorem top_one : (1 : QMat (ι ⊕ κ) (ι ⊕ κ)).top = hcat 1 0 := by
  classical
  apply ext; rintro i (j|j) <;> simp [one_apply]

theorem top_diag (d : ι ⊕ κ → ℍ) :
    (diag d).top = hcat (diag fun i => d (.inl i)) 0 := by
  classical
  apply ext; rintro i (j|j) <;> simp [diag_apply]

theorem top_select (f : ι ⊕ κ → γ) :
    (select f).top = select (fun i => f (.inl i)) := rfl

theorem bot_one : (1 : QMat (ι ⊕ κ) (ι ⊕ κ)).bot = hcat 0 1 := by
  classical
  apply ext; rintro i (j|j) <;> simp [one_apply]

theorem bot_diag (d : ι ⊕ κ → ℍ) :
    (diag d).bot = hcat 0 (diag fun i => d (.inr i)) := by
  classical
  apply ext; rintro i (j|j) <;> simp [diag_apply]

theorem bot_select (f : ι ⊕ κ → γ) :
    (select f).bot = select (fun i => f (.inr i)) := rfl

end Diagonal

theorem select_inl_comp [Finite γ] (f : γ → ι) :
    select (fun i => (Sum.inl (f i) : ι ⊕ κ)) = hcat (select f) 0 := by
  classical
  apply ext; rintro i (j|j) <;> simp [select_apply]

theorem select_inl [Finite ι] :
    select (Sum.inl : ι → ι ⊕ κ) = hcat 1 0 :=
  select_inl_comp id

theorem select_inr_comp [Finite γ] (f : γ → κ) :
    select (fun i => (Sum.inr (f i) : ι ⊕ κ)) = hcat 0 (select f) := by
  classical
  apply ext; rintro i (j|j) <;> simp [select_apply]

theorem select_inr [Finite κ] :
    select (Sum.inr : κ → ι ⊕ κ) = hcat 0 1 :=
  select_inr_comp id

theorem select_eta_id [Finite ι] : select (fun i : ι => i) = 1 := rfl

theorem unitRow_inl (i : ι) :
    unitRow (.inl i : ι ⊕ κ) = hcat (unitRow i) 0 := by
  classical
  apply ext; rintro x (j|j) <;> simp [unitRow_apply]

theorem unitCol_inl (i : ι) :
    unitCol (.inl i : ι ⊕ κ) = vcat (unitCol i) 0 := by
  rw [← adj_unitRow, unitRow_inl, adj_hcat, adj_unitRow, adj_zero]

theorem unitRow_inr (i : κ) :
    unitRow (.inr i : ι ⊕ κ) = hcat 0 (unitRow i) := by
  classical
  apply ext; rintro x (j|j) <;> simp [unitRow_apply]

theorem unitCol_inr (i : κ) :
    unitCol (.inr i : ι ⊕ κ) = vcat 0 (unitCol i) := by
  rw [← adj_unitRow, unitRow_inr, adj_hcat, adj_unitRow, adj_zero]

theorem unitRow_unit (i : Unit) : unitRow i = 1 := by
  apply ext; simp [unitRow_apply, one_apply]

theorem unitCol_unit (i : Unit) : unitCol i = 1 := by
  rw [← adj_unitRow, unitRow_unit, adj_one]

theorem diag_unit (d : Unit → ℍ) : diag d = scalar (d ()) := by
  apply ext; simp [diag_apply]

end QMat

namespace HMat

theorem top_mat (A : HMat (ι ⊕ κ)) :
    A.mat.top = QMat.hcat A.ul.mat A.ur :=
  (QMat.hcat_left_right _).symm

theorem bot_mat (A : HMat (ι ⊕ κ)) :
    A.mat.bot = QMat.hcat A.ur.adj A.lr.mat := by
  rw [adj_ur, mat_lr, QMat.hcat_left_right]

theorem eq_iff_mat (A B : HMat ι) : A = B ↔ A.mat = B.mat :=
  mat_inj.symm

end HMat

end Conjectures.Bsd.SeedEcTower







end

end


/- Adapted from QMat/Cast.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.QMat

variable {ι κ γ δ : Type}

open scoped Matrix

section Map

variable {R : Type*} [Ring R] (φ : R →+* ℍ) [Finite ι]

def ofMap [Finite κ] (A : Matrix ι κ R) : QMat ι κ :=
  ofMatrix (A.map φ)

@[simp] theorem ofMap_apply [Finite κ] (A : Matrix ι κ R) (i j) :
    ofMap φ A i j = φ (A i j) := rfl

@[simp] theorem ofMap_one [DecidableEq ι] :
    ofMap φ (1 : Matrix ι ι R) = 1 := by
  refine ext fun i j => ?_
  rw [ofMap_apply, Matrix.one_apply, one_apply]
  split <;> simp

theorem ofMap_mul [Fintype κ] [Finite γ] (A : Matrix ι κ R) (B : Matrix κ γ R) :
    ofMap φ (A * B) = ofMap φ A * ofMap φ B :=
  ext fun _ _ => by
    simp only [ofMap_apply, Matrix.mul_apply, map_sum, map_mul, mul_apply_fintype]

variable [Finite κ]

@[simp] theorem ofMap_zero :
    ofMap φ (0 : Matrix ι κ R) = 0 :=
  ext fun _ _ => map_zero φ

@[simp] theorem ofMap_add (A B : Matrix ι κ R) :
    ofMap φ (A+B) = ofMap φ A + ofMap φ B :=
  ext fun i j => map_add φ (A i j) (B i j)

@[simp] theorem ofMap_neg (A : Matrix ι κ R) :
    ofMap φ (-A) = -ofMap φ A :=
  ext fun i j => map_neg φ (A i j)

@[simp] theorem ofMap_sub (A B : Matrix ι κ R) :
    ofMap φ (A-B) = ofMap φ A - ofMap φ B := by
  simp only [sub_eq_add_neg, ofMap_add, ofMap_neg]

theorem ofMap_injective (h : Function.Injective φ) :
    Function.Injective (ofMap φ : Matrix ι κ R → QMat ι κ) :=
  fun _ _ e => Matrix.ext fun i j => h (congrArg (fun M => M i j) e)

theorem exists_ofMap_iff (A : QMat ι κ) :
    (∃ M, ofMap φ M = A) ↔ ∀ i j, ∃ x, φ x = A i j := by
  constructor
  · rintro ⟨M,rfl⟩ i j
    exact ⟨_, rfl⟩
  · intro h
    choose m hm using h
    exact ⟨Matrix.of m, ext hm⟩

end Map

section

variable [Finite ι]

def ofInt [Finite κ] (A : Matrix ι κ ℤ) : QMat ι κ :=
  ofMap (Int.castRingHom ℍ) A

@[simp] theorem ofInt_one [DecidableEq ι] :
    ofInt (1 : Matrix ι ι ℤ) = 1 :=
  ofMap_one _

theorem ofInt_mul [Fintype κ] [Finite γ] (A : Matrix ι κ ℤ) (B : Matrix κ γ ℤ) :
    ofInt (A * B) = ofInt A * ofInt B :=
  ofMap_mul _ _ _

variable [Finite κ]

@[simp] theorem ofInt_apply (A : Matrix ι κ ℤ) (i j) :
    ofInt A i j = (A i j : ℍ) := rfl

@[simp] theorem ofInt_zero : ofInt (0 : Matrix ι κ ℤ) = 0 :=
  ofMap_zero _

@[simp] theorem ofInt_add (A B : Matrix ι κ ℤ) : ofInt (A+B) = ofInt A + ofInt B :=
  ofMap_add _ _ _

@[simp] theorem ofInt_neg (A : Matrix ι κ ℤ) : ofInt (-A) = -ofInt A :=
  ofMap_neg _ _

@[simp] theorem ofInt_sub (A B : Matrix ι κ ℤ) : ofInt (A-B) = ofInt A - ofInt B :=
  ofMap_sub _ _ _

@[simp] theorem adj_ofInt (A : Matrix ι κ ℤ) : (ofInt A).adj = ofInt Aᵀ :=
  ext fun i j => star_intCast (A j i)

theorem ofInt_injective : Function.Injective (ofInt : Matrix ι κ ℤ → QMat ι κ) :=
  ofMap_injective _ Int.cast_injective

@[simp] theorem ofInt_inj {A B : Matrix ι κ ℤ} : ofInt A = ofInt B ↔ A = B :=
  ofInt_injective.eq_iff

@[simp] theorem ofInt_eq_zero {A : Matrix ι κ ℤ} : ofInt A = 0 ↔ A = 0 := by
  rw [← ofInt_zero, ofInt_inj]

theorem exists_ofInt_iff (A : QMat ι κ) :
    (∃ M, ofInt M = A) ↔ ∀ i j, ∃ x : ℤ, (x : ℍ) = A i j :=
  exists_ofMap_iff (Int.castRingHom ℍ) A

end

section

variable [Finite ι]

def ofRat [Finite κ] (A : Matrix ι κ ℚ) : QMat ι κ :=
  ofMap (Rat.castHom ℍ) A

@[simp] theorem ofRat_one [DecidableEq ι] :
    ofRat (1 : Matrix ι ι ℚ) = 1 :=
  ofMap_one _

theorem ofRat_mul [Fintype κ] [Finite γ] (A : Matrix ι κ ℚ) (B : Matrix κ γ ℚ) :
    ofRat (A * B) = ofRat A * ofRat B :=
  ofMap_mul _ _ _

variable [Finite κ]

@[simp] theorem ofRat_apply (A : Matrix ι κ ℚ) (i j) :
    ofRat A i j = (A i j : ℍ) := rfl

@[simp] theorem ofRat_zero : ofRat (0 : Matrix ι κ ℚ) = 0 :=
  ofMap_zero _

@[simp] theorem ofRat_add (A B : Matrix ι κ ℚ) : ofRat (A+B) = ofRat A + ofRat B :=
  ofMap_add _ _ _

@[simp] theorem ofRat_neg (A : Matrix ι κ ℚ) : ofRat (-A) = -ofRat A :=
  ofMap_neg _ _

@[simp] theorem ofRat_sub (A B : Matrix ι κ ℚ) : ofRat (A-B) = ofRat A - ofRat B :=
  ofMap_sub _ _ _

@[simp] theorem adj_ofRat (A : Matrix ι κ ℚ) : (ofRat A).adj = ofRat Aᵀ :=
  ext fun i j => star_ratCast (A j i)

theorem ofRat_injective : Function.Injective (ofRat : Matrix ι κ ℚ → QMat ι κ) :=
  ofMap_injective _ (Rat.castHom ℍ).injective

@[simp] theorem ofRat_inj {A B : Matrix ι κ ℚ} : ofRat A = ofRat B ↔ A = B :=
  ofRat_injective.eq_iff

@[simp] theorem ofRat_eq_zero {A : Matrix ι κ ℚ} : ofRat A = 0 ↔ A = 0 := by
  rw [← ofRat_zero, ofRat_inj]

theorem exists_ofRat_iff (A : QMat ι κ) :
    (∃ M, ofRat M = A) ↔ A.EntriesIn qRat :=
  exists_ofMap_iff (Rat.castHom ℍ) A

@[simp] theorem entriesIn_ofRat (M : Matrix ι κ ℚ) : (ofRat M).EntriesIn qRat :=
  (exists_ofRat_iff _).mp ⟨M,rfl⟩

end

section

variable [Finite ι]

def ofReal [Finite κ] (A : Matrix ι κ ℝ) : QMat ι κ :=
  ofMap (algebraMap ℝ ℍ) A

@[simp] theorem ofReal_one [DecidableEq ι] :
    ofReal (1 : Matrix ι ι ℝ) = 1 :=
  ofMap_one _

theorem ofReal_mul [Fintype κ] [Finite γ] (A : Matrix ι κ ℝ) (B : Matrix κ γ ℝ) :
    ofReal (A * B) = ofReal A * ofReal B :=
  ofMap_mul _ _ _

variable [Finite κ]

@[simp] theorem ofReal_apply (A : Matrix ι κ ℝ) (i j) :
    ofReal A i j = (A i j : ℍ) := rfl

@[simp] theorem ofReal_zero : ofReal (0 : Matrix ι κ ℝ) = 0 :=
  ofMap_zero _

@[simp] theorem ofReal_add (A B : Matrix ι κ ℝ) : ofReal (A+B) = ofReal A + ofReal B :=
  ofMap_add _ _ _

@[simp] theorem ofReal_neg (A : Matrix ι κ ℝ) : ofReal (-A) = -ofReal A :=
  ofMap_neg _ _

@[simp] theorem ofReal_sub (A B : Matrix ι κ ℝ) : ofReal (A-B) = ofReal A - ofReal B :=
  ofMap_sub _ _ _

@[simp] theorem adj_ofReal (A : Matrix ι κ ℝ) : (ofReal A).adj = ofReal Aᵀ :=
  ext fun i j => Quaternion.star_coe (A j i)

theorem ofReal_injective : Function.Injective (ofReal : Matrix ι κ ℝ → QMat ι κ) :=
  ofMap_injective _ (algebraMap ℝ ℍ).injective

@[simp] theorem ofReal_inj {A B : Matrix ι κ ℝ} : ofReal A = ofReal B ↔ A = B :=
  ofReal_injective.eq_iff

@[simp] theorem ofReal_eq_zero {A : Matrix ι κ ℝ} : ofReal A = 0 ↔ A = 0 := by
  rw [← ofReal_zero, ofReal_inj]

theorem exists_ofReal_iff (A : QMat ι κ) :
    (∃ M, ofReal M = A) ↔ A.EntriesIn qReal :=
  exists_ofMap_iff (algebraMap ℝ ℍ) A

@[simp] theorem entriesIn_ofReal (M : Matrix ι κ ℝ) : (ofReal M).EntriesIn qReal :=
  (exists_ofReal_iff _).mp ⟨M,rfl⟩

end

section

variable [Finite ι]

def ofComplex [Finite κ] (A : Matrix ι κ ℂ) : QMat ι κ :=
  ofMap Quaternion.ofComplex.toRingHom A

@[simp] theorem ofComplex_one [DecidableEq ι] :
    ofComplex (1 : Matrix ι ι ℂ) = 1 :=
  ofMap_one _

theorem ofComplex_mul [Fintype κ] [Finite γ] (A : Matrix ι κ ℂ) (B : Matrix κ γ ℂ) :
    ofComplex (A * B) = ofComplex A * ofComplex B :=
  ofMap_mul _ _ _

variable [Finite κ]

@[simp] theorem ofComplex_apply (A : Matrix ι κ ℂ) (i j) :
    ofComplex A i j = (A i j : ℍ) := rfl

@[simp] theorem ofComplex_zero : ofComplex (0 : Matrix ι κ ℂ) = 0 :=
  ofMap_zero _

@[simp] theorem ofComplex_add (A B : Matrix ι κ ℂ) : ofComplex (A+B) = ofComplex A + ofComplex B :=
  ofMap_add _ _ _

@[simp] theorem ofComplex_neg (A : Matrix ι κ ℂ) : ofComplex (-A) = -ofComplex A :=
  ofMap_neg _ _

@[simp] theorem ofComplex_sub (A B : Matrix ι κ ℂ) : ofComplex (A-B) = ofComplex A - ofComplex B :=
  ofMap_sub _ _ _

@[simp] theorem adj_ofComplex (A : Matrix ι κ ℂ) : (ofComplex A).adj = ofComplex Aᴴ :=
  ext fun i j => (coeComplex_star (A j i)).symm

theorem ofComplex_injective : Function.Injective (ofComplex : Matrix ι κ ℂ → QMat ι κ) :=
  ofMap_injective _ Quaternion.ofComplex.toRingHom.injective

@[simp] theorem ofComplex_inj {A B : Matrix ι κ ℂ} : ofComplex A = ofComplex B ↔ A = B :=
  ofComplex_injective.eq_iff

@[simp] theorem ofComplex_eq_zero {A : Matrix ι κ ℂ} : ofComplex A = 0 ↔ A = 0 := by
  rw [← ofComplex_zero, ofComplex_inj]

theorem exists_ofComplex_iff (A : QMat ι κ) :
    (∃ M, ofComplex M = A) ↔ A.EntriesIn qComplex :=
  exists_ofMap_iff Quaternion.ofComplex.toRingHom A

@[simp] theorem entriesIn_ofComplex (M : Matrix ι κ ℂ) : (ofComplex M).EntriesIn qComplex :=
  (exists_ofComplex_iff _).mp ⟨M,rfl⟩

end

section

variable [Finite ι] [Finite κ]

theorem ofComplex_map_real (A : Matrix ι κ ℝ) :
    ofComplex (A.map (↑)) = ofReal A :=
  ext fun _ _ => rfl

theorem ofReal_map_rat (A : Matrix ι κ ℚ) :
    ofReal (A.map (↑)) = ofRat A :=
  ext fun i j => qcoe_ratCast (A i j)

theorem ofReal_map_int (A : Matrix ι κ ℤ) :
    ofReal (A.map (↑)) = ofInt A :=
  ext fun i j => map_intCast (algebraMap ℝ ℍ) (A i j)

theorem ofRat_map_int (A : Matrix ι κ ℤ) :
    ofRat (A.map (↑)) = ofInt A :=
  ext fun i j => map_intCast (Rat.castHom ℍ) (A i j)

@[simp] theorem ofReal_smul (r : ℝ) (A : Matrix ι κ ℝ) :
    ofReal (r • A) = r • ofReal A :=
  ext fun i j => map_smul (Algebra.linearMap ℝ ℍ) r (A i j)

@[simp] theorem ofComplex_smul (r : ℝ) (A : Matrix ι κ ℂ) :
    ofComplex (r • A) = r • ofComplex A :=
  ext fun i j => map_smul Quaternion.ofComplex.toLinearMap r (A i j)

end

end Conjectures.Bsd.SeedEcTower.QMat

end

end


/- Adapted from QMat/Ren/Basic.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.QMat

variable {ι κ γ δ ε : Type}

variable {s : Finset ι} {t : Finset κ} {f : ι → γ} {g : κ → δ}

variable {A B : QMat ι κ}

section Entries

variable {S : Type} [SetLike S ℍ] [SubringClass S ℍ] {u : S}

@[simp] theorem entriesIn_selectOn (u : S) (s : Finset ι) (f : ι → κ) :
    (selectOn s f).EntriesIn u := by
  classical
  intro i j
  rw [selectOn_apply]; split
  · exact one_mem u
  · exact zero_mem u

theorem entriesIn_adj_selectOn (u : S) (s : Finset ι) (f : ι → κ) :
    (selectOn s f).adj.EntriesIn u := by
  classical
  intro i j
  rw [adj_apply, selectOn_apply]; split
  · rw [star_one]; exact one_mem u
  · rw [star_zero]; exact zero_mem u

theorem EntriesIn.renR (h : A.EntriesIn u) (g : κ → δ) :
    (A.renR g).EntriesIn u := by
  obtain ⟨t, ht⟩ := A.exists_cols
  rw [ht.renR_eq]
  exact h.mul (entriesIn_selectOn u _ _)

theorem EntriesIn.renL (h : A.EntriesIn u) (f : ι → γ) :
    (A.renL f).EntriesIn u := by
  obtain ⟨s, hs⟩ := A.exists_rows
  rw [hs.renL_eq]
  exact (entriesIn_adj_selectOn u _ _).mul h

theorem EntriesIn.ren (h : A.EntriesIn u) (f : ι → γ) (g : κ → δ) :
    (A.ren f g).EntriesIn u :=
  (h.renL f).renR g

end Entries

section Misc

theorem mul_adj_selectOn_apply (A : QMat ι δ) (g : κ → δ)
    (i) {j} (hj : j ∈ t) :
    (A * (selectOn t g).adj) i j = A i (g j) := by
  rw [← adj_adj (A * _), adj_mul, adj_adj, adj_apply, selectOn_mul_apply hj,
    adj_apply, star_star]

theorem diagId_mul_selectOn [DecidableEq ι] (s s' : Finset ι) (f : ι → κ) :
    diagId s * selectOn s' f = selectOn (s ∩ s') f := by
  classical
  refine ext fun i j => ?_
  by_cases hi : i ∈ s <;> simp [diagId_mul_apply, selectOn_apply, hi]

@[simp] theorem renR_select [Finite ι] (f : ι → κ) (g : κ → γ) :
    (select f).renR g = select (g ∘ f) := by
  classical
  apply ext_row
  intro i
  have aux {δ : Type} (h : ι → δ) :
      unitRow i * select h = unitRow (h i) :=
    ext fun _ _ => by rw [unitRow_mul_apply, select_apply, unitRow_apply, eq_comm (a := h i)]
  rw [← renR_mul, aux, renR_unitRow, aux]
  rfl

@[simp] theorem renR_selectOn (s : Finset ι) (f : ι → κ) (g : κ → γ) :
    (selectOn s f).renR g = selectOn s (g ∘ f) := by
  unfold selectOn
  rw [renR_mul, renR_select]
  rfl

@[simp] theorem renR_diagId (s : Finset ι) (f : ι → κ) :
    (diagId s).renR f = selectOn s f := by
  rw [← selectOn_id, renR_selectOn, Function.comp_id]

@[simp] theorem renL_diagId (s : Finset ι) (f : ι → κ) :
    (diagId s).renL f = (selectOn s f).adj := by
  rw [renL, adj_diagId, renR_diagId]

@[simp] theorem renR_one [Finite ι] (f : ι → κ) :
    (1 : QMat ι ι).renR f = select f := by
  rw [renR_eq_mul_select, one_mul]

@[simp] theorem renL_one [Finite ι] (f : ι → κ) :
    (1 : QMat ι ι).renL f = (select f).adj := by
  rw [renL_eq_adj_select_mul, mul_one]

@[simp] theorem renR_single (i : ι) (j : κ) (q : ℍ) (g : κ → γ) :
    (single i j q).renR g = single i (g j) q := by
  rw [← ren_id_left, ren_single, id_eq]

@[simp] theorem renL_single (i : ι) (j : κ) (q : ℍ) (f : ι → γ) :
    (single i j q).renL f = single (f i) j q := by
  rw [← ren_id_right, ren_single, id_eq]

end Misc

theorem selectOn_mul_adj (hf : Set.InjOn f s) :
    selectOn s f * (selectOn s f).adj = diagId s := by
  have hinj : Function.Injective (fun i : s => f i) :=
    fun i j h => Subtype.ext (hf i.prop j.prop h)
  rw [selectOn, adj_mul, adj_adj, mul_assoc, ← mul_assoc (select _), select_mul_adj hinj,
    one_mul, adj_mul_pick]

theorem ren_diagId [DecidableEq γ] (hf : Set.InjOn f s) :
    (diagId s).ren f f = diagId (s.image f) := by
  rw [diagId_eq_sum_single, ren_sum, diagId_eq_sum_single, Finset.sum_image hf]
  simp only [ren_single]

theorem adj_mul_selectOn [DecidableEq γ] (hf : Set.InjOn f s) :
    (selectOn s f).adj * selectOn s f = diagId (s.image f) := by
  rw [← ren_diagId hf, (on_diagId s).ren_eq, mul_assoc,
    (rows_selectOn s f).diagId_mul]

theorem Cols.renR_mul_adj_selectOn (h : A.Cols t) (hg : Set.InjOn g t) :
    A.renR g * (selectOn t g).adj = A := by
  rw [h.renR_eq, mul_assoc, selectOn_mul_adj hg, h.mul_diagId]

theorem Rows.selectOn_mul_renL (h : A.Rows s) (hf : Set.InjOn f s) :
    selectOn s f * A.renL f = A := by
  rw [h.renL_eq, ← mul_assoc, selectOn_mul_adj hf, h.diagId_mul]

theorem selectOn_mul_ren_mul_adj_selectOn (h : A.Rows s) (k : A.Cols t)
    (hf : Set.InjOn f s) (hg : Set.InjOn g t) :
    selectOn s f * A.ren f g * (selectOn t g).adj = A := by
  rw [mul_assoc, ren, (k.renL f).renR_mul_adj_selectOn hg, h.selectOn_mul_renL hf]

theorem Cols.renR_apply (h : A.Cols t) (hg : Set.InjOn g t) (i) {j} (hj : j ∈ t) :
    A.renR g i (g j) = A i j := by
  rw [← mul_adj_selectOn_apply _ _ i hj, h.renR_mul_adj_selectOn hg]

theorem Rows.renL_apply (h : A.Rows s) (hf : Set.InjOn f s) {i} (hi : i ∈ s) (j) :
    A.renL f (f i) j = A i j := by
  rw [← selectOn_mul_apply hi, h.selectOn_mul_renL hf]

theorem ren_apply_of_injOn (h : A.Rows s) (k : A.Cols t)
    (hf : Set.InjOn f s) (hg : Set.InjOn g t) {i j} (hi : i ∈ s) (hj : j ∈ t) :
    A.ren f g (f i) (g j) = A i j := by
  rw [ren, (k.renL f).renR_apply hg _ hj, h.renL_apply hf hi]

theorem On.ren_apply {A : QMat ι ι} (h : A.On s) (hf : Set.InjOn f s)
    {i j} (hi : i ∈ s) (hj : j ∈ s) :
    A.ren f f (f i) (f j) = A i j :=
  ren_apply_of_injOn h.1 h.2 hf hf hi hj

open Filter in

theorem renR_apply (A : QMat ι κ) (hg : Function.Injective g) (i j) :
    A.renR g i (g j) = A i j := by
  obtain ⟨t, ht, hj⟩ := (A.eventually_cols.and (eventually_finset_mem_atTop j)).exists
  exact ht.renR_apply hg.injOn _ hj

open Filter in

theorem renL_apply (A : QMat ι κ) (hf : Function.Injective f) (i j) :
    A.renL f (f i) j = A i j := by
  obtain ⟨s, hs, hi⟩ := (A.eventually_rows.and (eventually_finset_mem_atTop i)).exists
  exact hs.renL_apply hf.injOn hi _

theorem ren_apply (A : QMat ι κ) (hf : Function.Injective f) (hg : Function.Injective g)
    (i j) :
    A.ren f g (f i) (g j) = A i j := by
  rw [ren, renR_apply _ hg, renL_apply _ hf]

theorem Cols.renR_eq_zero (h : A.Cols t) (hg : Set.InjOn g t) :
    A.renR g = 0 ↔ A = 0 := by
  constructor
  · intro h0
    rw [← h.renR_mul_adj_selectOn hg, h0, zero_mul]
  · rintro rfl; simp

theorem Rows.renL_eq_zero (h : A.Rows s) (hf : Set.InjOn f s) :
    A.renL f = 0 ↔ A = 0 := by
  constructor
  · intro h0
    rw [← h.selectOn_mul_renL hf, h0, mul_zero]
  · rintro rfl; simp

theorem ren_eq_zero_of_injOn (h : A.Rows s) (k : A.Cols t)
    (hf : Set.InjOn f s) (hg : Set.InjOn g t) :
    A.ren f g = 0 ↔ A = 0 :=
  ((k.renL f).renR_eq_zero hg).trans (h.renL_eq_zero hf)

theorem renR_injective (hg : Function.Injective g) :
    Function.Injective (fun A : QMat ι κ => A.renR g) := by
  intro A B h
  change A.renR g = B.renR g at h
  exact ext fun i j => by rw [← renR_apply _ hg, h, renR_apply _ hg]

theorem renL_injective (hf : Function.Injective f) :
    Function.Injective (fun A : QMat ι κ => A.renL f) := by
  intro A B h
  change A.renL f = B.renL f at h
  exact ext fun i j => by rw [← renL_apply _ hf, h, renL_apply _ hf]

theorem ren_injective (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (fun A : QMat ι κ => A.ren f g) :=
  fun _ _ h => renL_injective hf (renR_injective hg h)

theorem renR_eq_zero (hg : Function.Injective g) :
    A.renR g = 0 ↔ A = 0 :=
  (renR_injective hg).eq_iff' (renR_zero g)

theorem renL_eq_zero (hf : Function.Injective f) :
    A.renL f = 0 ↔ A = 0 :=
  (renL_injective hf).eq_iff' (renL_zero f)

theorem ren_eq_zero (hf : Function.Injective f) (hg : Function.Injective g) :
    A.ren f g = 0 ↔ A = 0 :=
  (ren_injective hf hg).eq_iff' (ren_zero f g)

theorem renR_mul_renL_of_injOn {B : QMat κ γ}
    (h : A.Cols t) (k : B.Rows t) (hg : Set.InjOn g t) :
    A.renR g * B.renL g = A * B := by
  rw [k.renL_eq, ← mul_assoc, h.renR_mul_adj_selectOn hg]

theorem renR_mul_renL (A : QMat ι κ) (B : QMat κ γ) (hg : Function.Injective g) :
    A.renR g * B.renL g = A * B := by
  obtain ⟨t, h, k⟩ := (A.eventually_cols.and B.eventually_rows).exists
  exact renR_mul_renL_of_injOn h k hg.injOn

theorem ren_mul_ren_of_injOn {ζ : Type} {B : QMat κ ε}
    (h : A.Cols t) (k : B.Rows t) (hg : Set.InjOn g t)
    (f : ι → γ) (f' : ε → ζ) :
    A.ren f g * B.ren g f' = (A * B).ren f f' := by
  rw [ren, ← renL_renR, ren_mul]
  exact renR_mul_renL_of_injOn (h.renL f) (k.renR f') hg

theorem ren_mul_ren {ζ : Type} (A : QMat ι κ) (B : QMat κ ε)
    (hg : Function.Injective g) (f : ι → γ) (f' : ε → ζ) :
    A.ren f g * B.ren g f' = (A * B).ren f f' := by
  rw [ren, ← renL_renR, ren_mul, renR_mul_renL _ _ hg]

theorem On.tr_ren {A : QMat ι ι} (h : A.On s) (hf : Set.InjOn f s) :
    (A.ren f f).tr = A.tr := by
  rw [h.ren_eq, tr_mul_comm, ← mul_assoc, selectOn_mul_adj hf, h.1.diagId_mul]

theorem tr_ren (A : QMat ι ι) (hf : Function.Injective f) :
    (A.ren f f).tr = A.tr := by
  obtain ⟨s, h⟩ := A.exists_on
  exact h.tr_ren hf.injOn

section Equiv

def renEquiv (f : ι ≃ γ) (g : κ ≃ δ) : QMat ι κ ≃ₗ[ℝ] QMat γ δ where
  __ := renLinear f g
  invFun B := B.ren f.symm g.symm
  left_inv A := by
    change (A.ren f g).ren _ _ = _
    simp
  right_inv B := by
    change (B.ren _ _).ren f g = _
    simp

@[simp] theorem renEquiv_apply (f : ι ≃ γ) (g : κ ≃ δ) (A) :
    renEquiv f g A = A.ren f g := rfl

@[simp] theorem symm_renEquiv (f : ι ≃ γ) (g : κ ≃ δ) :
    (renEquiv f g).symm = renEquiv f.symm g.symm :=
  LinearEquiv.ext fun _ => rfl

theorem ren_equiv_apply (A : QMat ι κ) (f : ι ≃ γ) (g : κ ≃ δ) (i j) :
    A.ren f g i j = A (f.symm i) (g.symm j) := by
  simpa using A.ren_apply f.injective g.injective (f.symm i) (g.symm j)

theorem ren_one [Finite ι] [Finite γ] (hf : Function.Bijective f) :
    (1 : QMat ι ι).ren f f = 1 := by
  classical
  apply ext
  intro i j
  obtain ⟨i, rfl⟩ := hf.surjective i
  obtain ⟨j, rfl⟩ := hf.surjective j
  rw [ren_apply _ hf.injective hf.injective, one_apply, one_apply, hf.injective.eq_iff]

end Equiv

end Conjectures.Bsd.SeedEcTower.QMat

end

end
