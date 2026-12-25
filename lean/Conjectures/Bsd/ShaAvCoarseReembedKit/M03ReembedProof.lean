import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvCoarseReembedKit.M02CubeAndStandard

/-!
ShaAV ReembedKit port part 3/3 (13 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseReembedKit

-- === BEGIN OAI.NumberTheory.ShaAV.Line.ReembedProof ===
/-!
# Symmetric projective embeddings

Reembed by the graph of negation followed by Segre. Negation now permutes
the coordinate functions. Repeat the same construction: each step now squares the
positive line, so eventually we reach saturation.

This procedure commutes with coordinate conjugation, and in particular can
be applied without a field extension. It works after a simplicity reduction
(or independently). The downstream argument works with the resulting
polarization; we do not need it to be principal.
-/

section

noncomputable section

namespace SAV.AV

open PV Filter OAI.NumberTheory.ShaFiniteness

variable (X : AV)

private def pair (x : X) : X × X := (x, -x)

private theorem closed_graph : (X.prod X).IsClosed {w | w.2 = -w.1} :=
  (X.reg_snd X).isClosed_eq (X.reg_neg.comp (X.reg_fst X))

/-- Reembedded PV; keep original point type. -/
private abbrev nextPV : PV where
  pts := X
  ι := (X.prod X).ι
  coord x := (X.prod X).coord (pair X x)
  coord_injective := fun _ _ h ↦ congrArg Prod.fst ((X.prod X).coord_injective h)
  normalized x := (X.prod X).normalized _
  cut := by
    intro u hn khu
    obtain ⟨w, rfl⟩ := (X.prod X).cut hn fun d P hP h ↦
      khu d P hP (fun _ ↦ h _)
    have he : w.2 = -w.1 := by
      by_contra h
      letI := (X.prod X).top
      obtain ⟨d, f, hf, hfw, hsub⟩ := (X.prod X).mem_nhds.mp
        ((closed_graph X).isOpen_compl.mem_nhds h)
      obtain ⟨P, hP, rfl⟩ := (X.prod X).mem_forms.mp hf
      apply hfw
      rw [ev_apply]
      apply khu d P hP
      intro x
      rw [← ev_apply]
      by_contra hne
      exact hsub hne rfl
    exact ⟨w.1, congrArg _ (Prod.ext rfl he.symm)⟩

private theorem go : X.Reg (nextPV X) id :=
  show X.Reg (X.prod X) (pair X) from (Reg.id X).pair X.reg_neg

private theorem back : (nextPV X).Reg X id := by
  have h : (nextPV X).Reg (X.prod X) (pair X) :=
    show (nextPV X).Reg (nextPV X) id from Reg.id _
  exact (X.reg_fst X).comp h

private abbrev nextAV : AV where
  toPV := nextPV X
  add := X.add
  irred := @Function.Surjective.irreducibleSpace
    _ _ X.top (nextPV X).top _ (go X).continuous Function.surjective_id X.irred
  reg_add :=
    go X |>.comp <| X.reg_add.comp <|
      ((back X).comp ((nextPV X).reg_fst _)).pair
        ((back X).comp ((nextPV X).reg_snd _))
  reg_neg := (go X).comp <| X.reg_neg.comp (back X)

/-- Negation maps the set of coordinate functions into itself (and so,
as an involution, permutes that set). -/
def NegPerm : Prop :=
  ∀ i, ∃ j, ∀ x, X.coord (-x) i = X.coord x j

private theorem nextAV_negPerm : NegPerm (nextAV X) := by
  intro i
  let a := (ofLex i).1
  let b := (ofLex i).2
  refine ⟨toLex (b, a), ?_⟩
  intro x
  change X.coord (-x) a * X.coord (- -x) b = X.coord x b * X.coord (-x) a
  rw [neg_neg, mul_comm]

open scoped Pointwise in
private theorem nextAV_forms (hs : NegPerm X) (d : ℕ) :
    (nextAV X).forms d = X.forms (d + d) := by
  have h1 : (nextAV X).forms 1 = X.forms (1 + 1) := by
    rw [← forms_mul, forms_one, forms_one, Submodule.span_mul_span]
    congr 1
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      let a := (ofLex i).1
      let b := (ofLex i).2
      obtain ⟨c, hc⟩ := hs b
      refine Set.mem_mul.mpr ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, ?_⟩
      funext x
      change X.coord x a * X.coord x c = X.coord x a * X.coord (-x) b
      rw [hc]
    · rintro _ h
      obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Set.mem_mul.mp h
      obtain ⟨c, hc⟩ := hs b
      refine ⟨toLex (a, c), ?_⟩
      funext x
      change X.coord x a * X.coord (-x) c = X.coord x a * X.coord x b
      rw [← hc, neg_neg]
  induction d with
  | zero => rw [zero_add, forms_zero, forms_zero]
  | succ d ih =>
      rw [← forms_mul, h1, ih, forms_mul]
      congr 1
      omega

private theorem nextAV_saturated (hs : NegPerm X) (d : ℕ)
    (h : X.Saturated (d + d)) : (nextAV X).Saturated d := by
  intro f hf
  rw [nextAV_forms X hs]
  apply h
  intro x
  obtain ⟨n, g, hg, hgx, hfg⟩ := hf x
  rw [nextAV_forms X hs] at hg hfg
  rw [show d + n + (d + n) = d + d + (n + n) by omega] at hfg
  exact ⟨n + n, g, hg, hgx, hfg⟩

private def Isom (Y : AV) : Prop :=
  ∃ e : X ≃+ Y, X.Reg Y e ∧ Y.Reg X e.symm ∧
    ∀ g, X.Stable g → Y.Stable g ∧ ∀ x, e (X.act g x) = Y.act g (e x)

private theorem Isom.refl : Isom X X :=
  ⟨AddEquiv.refl _, Reg.id _, Reg.id _, fun _ h ↦ ⟨h, fun _ ↦ rfl⟩⟩

private theorem Isom.trans {X Y Z : AV} (hxy : Isom X Y) (hyz : Isom Y Z) :
    Isom X Z := by
  obtain ⟨e, he, he', heq⟩ := hxy
  obtain ⟨f, hf, hf', hfq⟩ := hyz
  refine ⟨e.trans f, hf.comp he, he'.comp hf', ?_⟩
  intro g hg
  obtain ⟨hy, hy'⟩ := heq g hg
  obtain ⟨hz, hz'⟩ := hfq g hy
  exact ⟨hz, fun x ↦ (congrArg f (hy' x)).trans (hz' _)⟩

private theorem isom_nextAV : Isom X (nextAV X) := by
  refine ⟨AddEquiv.refl X, go X, back X, ?_⟩
  have hcoord (g : AutC) (hg : X.Stable g) (x : X) :
      (nextAV X).coord (X.act g x) = g ∘ (nextAV X).coord x := by
    funext i
    let a := (ofLex i).1
    let b := (ofLex i).2
    change X.coord (X.act g x) a * X.coord (-X.act g x) b =
      g (X.coord x a * X.coord (-x) b)
    rw [map_mul, ← hg.act_neg, hg.coord_act, hg.coord_act]
  intro g hg
  have he (x : X) : (nextAV X).act g x = X.act g x :=
    act_eq (X := (nextAV X)) (hcoord g hg x)
  refine ⟨⟨stable_of_exists (fun x ↦ ⟨_, hcoord g hg x⟩)
    (fun x ↦ ⟨_, hcoord g⁻¹ hg.inv x⟩), ?_⟩, fun x ↦ (he x).symm⟩
  intro x y
  rw [he, he, he]
  exact hg.act_add x y

private theorem mk_of_bound (hs : NegPerm X)
    (D : ℕ) (hD : ∀ d > D, X.Saturated d) :
    ∃ Y : AV, Isom X Y ∧ NegPerm Y ∧ (∀ d, Y.Saturated d) := by
  induction D generalizing X with
  | zero =>
      refine ⟨X, Isom.refl X, hs, fun d ↦ ?_⟩
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact X.saturated_zero X.irred
      · exact hD d hd
  | succ D ih =>
      obtain ⟨Y, e, h⟩ := ih (nextAV X) (nextAV_negPerm X)
        (fun d hd ↦ nextAV_saturated X hs d (hD _ (by omega)))
      exact ⟨Y, (isom_nextAV X).trans e, h⟩

/-- There is a projective reembedding with full section ring on which
negation permutes coordinate functions. -/
theorem reembed_negPerm :
    ∃ (Y : AV) (e : X ≃+ Y), X.Reg Y e ∧ Y.Reg X e.symm ∧
    (∀ d, Y.Saturated d) ∧ NegPerm Y ∧
    ∀ g, X.Stable g → Y.Stable g ∧ ∀ x, e (X.act g x) = Y.act g (e x) := by
  obtain ⟨D, hD⟩ := eventually_atTop.mp (nextAV X).eventually_saturated
  obtain ⟨Y, h, hs, full⟩ := mk_of_bound (nextAV X) (nextAV_negPerm X) D
    (fun d hd ↦ hD d hd.le)
  obtain ⟨e, he, he', heq⟩ := (isom_nextAV X).trans h
  exact ⟨Y, e, he, he', full, hs, heq⟩

end SAV.AV

namespace SAV

theorem AV.NegPerm.pull_neg_hyper {X : AV} (h : X.NegPerm) :
    X.pull X (fun x ↦ -x) X.hyper = X.hyper := by
  apply X.eq_hyper
  intro i
  obtain ⟨j, hj⟩ := h i
  have he : X.var i = X.var j ∘ (fun x ↦ -x) :=
    funext fun x ↦ by simpa only [Function.comp_apply, PV.var, neg_neg] using hj (-x)
  rw [he]
  exact PV.Line.comp_mem (X.var_mem_Γ j) X.reg_neg

/-- Applying the standard-law construction to the reembedding. -/
theorem reembedKit
    (hstd : ∀ X : AV, X.Full →
      X.cls (X.pull X (fun x ↦ -x) X.hyper) = X.cls X.hyper → X.Standard) :
    ReembedKit where
  reembed X := by
    obtain ⟨Y, e, he, he', h, hn, heq⟩ := X.reembed_negPerm
    exact ⟨Y, e, he, he', hstd Y (PV.full_of_saturated h)
      (congrArg _ hn.pull_neg_hyper), heq⟩

end SAV
end
end

-- === END OAI.NumberTheory.ShaAV.Line.ReembedProof ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.CubeLaw ===
/-!
# Seesaw and theorem of the cube: interface

The proof `cubeLaw` is in `ShaAV.Line.Cube`.
-/

section

namespace SAV.PV

class CubeLaw : Prop where
  /-- Triviality of the restrictions to `X` is a closed condition on `Y`. -/
  isClosed_triv {X Y : PV} (L : (X.prod Y).Line) (hX : X.Irred) :
    Y.IsClosed {y | X.cls (X.pull (X.prod Y) (fun x => (x, y)) L) = 1}
  /-- Seesaw. -/
  seesaw {X Y : PV} (L : (X.prod Y).Line) (hX : X.Irred) (x₀ : X)
      (h : ∀ y, X.cls (X.pull (X.prod Y) (fun x => (x, y)) L) = 1)
      (h₀ : Y.cls (Y.pull (X.prod Y) (fun y => (x₀, y)) L) = 1) :
    (X.prod Y).cls L = 1
  /-- Triviality on three faces implies triviality. -/
  cube {X Y Z : PV} (L : (X.prod (Y.prod Z)).Line)
      (hX : X.Irred) (hY : Y.Irred) (hZ : Z.Irred) (x₀ : X) (y₀ : Y) (z₀ : Z)
      (hx : (Y.prod Z).cls
        ((Y.prod Z).pull (X.prod (Y.prod Z)) (fun q => (x₀, q)) L) = 1)
      (hy : (X.prod Z).cls
        ((X.prod Z).pull (X.prod (Y.prod Z)) (fun q => (q.1, y₀, q.2)) L) = 1)
      (hz : (X.prod Y).cls
        ((X.prod Y).pull (X.prod (Y.prod Z)) (fun q => (q.1, q.2, z₀)) L) = 1) :
    (X.prod (Y.prod Z)).cls L = 1

export CubeLaw (isClosed_triv seesaw cube)

end SAV.PV
end

-- === END OAI.NumberTheory.ShaAV.Line.CubeLaw ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Family ===
/-!
# Rows and columns

Terminology for the seesaw and cube proofs. Given a line on `X × Y`, a 'row' lives
on `X` and a 'column' lives on `Y`.
-/

section
noncomputable section

namespace SAV.PV.Line

variable (X Y : PV)

/-- Restriction to `X × {y}`. -/
abbrev row (y : Y) : (X.prod Y).Line →* X.Line :=
  X.pull (X.prod Y) (fun x => (x, y))

/-- Restriction to `{x} × Y`. -/
abbrev col (x : X) : (X.prod Y).Line →* Y.Line :=
  Y.pull (X.prod Y) (fun y => (x, y))

/-- Constant family, pulled back along the first projection. -/
abbrev constFam : X.Line →* (X.prod Y).Line :=
  (X.prod Y).pull X Prod.fst

lemma row_reg (y : Y) : X.Reg (X.prod Y) (fun x => (x, y)) :=
  (Reg.id X).pair (Reg.const X Y y)

lemma col_reg (x : X) : Y.Reg (X.prod Y) (fun y => (x, y)) :=
  (Reg.const Y X x).pair (Reg.id Y)

lemma row_constFam (y : Y) (M : X.Line) :
    row X Y y (constFam X Y M) = M := by
  unfold row constFam
  rw [← pull_comp (X.reg_fst Y) (row_reg X Y y)]
  exact X.pull_id _

lemma col_constFam (x : X) (M : X.Line) :
    col X Y x (constFam X Y M) = 1 := by
  unfold col constFam
  rw [← pull_comp (X.reg_fst Y) (col_reg X Y x)]
  exact Y.pull_const _ _ _

variable {X Y} {L : (X.prod Y).Line} {s : X.prod Y → ℂ}

lemma row_mem (hs : s ∈ L.Γ) (y : Y) :
    (fun x => s (x, y)) ∈ (row X Y y L).Γ :=
  comp_mem hs (row_reg X Y y)

lemma RegAt.row {x : X} {y : Y} (hs : L.RegAt (x, y) s) :
    (Line.row X Y y L).RegAt x (fun a => s (a, y)) :=
  RegAt.comp (row_reg X Y y) hs

lemma RegAt.col {x : X} {y : Y} (hs : L.RegAt (x, y) s) :
    (Line.col X Y x L).RegAt y (fun b => s (x, b)) :=
  RegAt.comp (col_reg X Y x) hs

lemma constFam_mem {M : X.Line} {f : X → ℂ} (hf : f ∈ M.Γ) :
    (fun p => f p.1) ∈ (constFam X Y M).Γ :=
  comp_mem hf (X.reg_fst Y)

end SAV.PV.Line
end
end

-- === END OAI.NumberTheory.ShaAV.Line.Family ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.FullProd ===
/-!
# Full embeddings are preserved by products
-/

section

namespace SAV.PV

theorem Full.prod {X Y : PV} (hx : X.Full) (hy : Y.Full) :
    (X.prod Y).Full := by
  apply full_of_Γ_le
  intro d f hf
  have h₁ (y : Y) : (fun x => f (x, y)) ∈ X.forms d := by
    have h := Line.comp_mem hf ((Reg.id X).pair (Reg.const X Y y))
    simpa only [id_eq, map_pow, pull_prod_hyper_left, hx.Γ_eq, Function.comp_def] using h
  have h₂ (x : X) : (fun y => f (x, y)) ∈ Y.forms d := by
    have h := Line.comp_mem hf ((Reg.const Y X x).pair (Reg.id Y))
    simpa only [id_eq, map_pow, pull_prod_hyper_right, hy.Γ_eq, Function.comp_def] using h
  refine SetLike.le_def.mp (Submodule.span_le.mpr ?_)
    (mem_span_mul_separate _ _ f h₁ h₂)
  rintro _ ⟨_, hs, _, ht, rfl⟩
  exact X.prod_mem Y hs ht

end SAV.PV
end

-- === END OAI.NumberTheory.ShaAV.Line.FullProd ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.StandardLine ===
section
noncomputable section

namespace SAV.AV
open PV

variable (X : AV)

/-- Line of multiplication-law scalars. -/
def normerLine (n : ℤ) : X.Line :=
  X.hyper ^ (n.natAbs ^ 2) / X.pull X (n • ·) X.hyper

/-- Line of addition-law scalars. -/
def paraLine : (X.prod X).Line :=
  (X.prod X).hyper ^ 2 /
    ((X.prod X).pull X (fun p => p.1 + p.2) X.hyper *
     (X.prod X).pull X (fun p => p.1 - p.2) X.hyper)

theorem paraLine_eq : X.paraLine =
    (X.prod X).hyper ^ 2 /
      (X.prod X).pull (X.prod X) (fun p => (p.1 + p.2, p.1 - p.2)) (X.prod X).hyper := by
  rw [paraLine, pull_prod_hyper X.reg_add X.reg_sub]

theorem pull_normerLine {S : PV} {f : S → X} (hf : S.Reg X f) (n : ℤ) :
    S.pull X f (X.normerLine n) =
      S.pull X f X.hyper ^ (n.natAbs ^ 2) / S.pull X (n • f) X.hyper := by
  rw [normerLine, map_div, map_pow, ← pull_comp (X.reg_zsmul n) hf]
  rfl

theorem pull_paraLine {S : PV} {f g : S → X} (hf : S.Reg X f) (hg : S.Reg X g) :
    S.pull (X.prod X) (fun x => (f x, g x)) X.paraLine =
      (S.pull X f X.hyper ^ 2 * S.pull X g X.hyper ^ 2) /
        (S.pull X (f + g) X.hyper * S.pull X (f - g) X.hyper) := by
  rw [paraLine, map_div, map_pow, pull_prod_hyper hf hg, mul_pow, map_mul,
    ← pull_comp X.reg_add (hf.pair hg), ← pull_comp X.reg_sub (hf.pair hg)]
  rfl

variable [X.Standard]

theorem normer_unit (n : ℤ) : (X.normerLine n).Unit (X.normer n) :=
  ⟨Presents.mem_Γ (fun i => X.normer_mem n i) (X.reg_zsmul n), X.normer_ne_zero n⟩

theorem para_unit : X.paraLine.Unit (fun p => X.para p.1 p.2) := by
  rw [paraLine_eq]
  refine ⟨Presents.mem_Γ ?_ (X.reg_add.pair X.reg_sub),
    fun p => X.para_ne_zero p.1 p.2⟩
  intro i
  change (fun p : X.prod X =>
    X.para p.1 p.2 *
      (X.coord (p.1 + p.2) (ofLex i).1 * X.coord (p.1 - p.2) (ofLex i).2)) ∈ _
  simpa only [mul_assoc] using X.para_mem (ofLex i).1 (ofLex i).2

theorem symmetric : X.cls (X.pull X Neg.neg X.hyper) = X.cls X.hyper := by
  have h := (X.normer_unit (-1)).cls_eq_one
  rw [normerLine, map_div, div_eq_one] at h
  simpa using h.symm

end SAV.AV
end
end

-- === END OAI.NumberTheory.ShaAV.Line.StandardLine ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Bilinear ===
/-!
# The theorem of the cube for abelian varieties

For any line bundle on A, the deviation from additivity gives a bi-additive
class on S-valued points, with values in Pic(S). This follows immediately
from the geometric cube theorem.
-/

section
noncomputable section

namespace SAV.AV
open PV

variable (X : AV) (L : X.Line)

/-- The line measuring additivity of L at a pair of S-valued points.
Its class is bi-additive. -/
def poinc (S : PV) (x y : S → X) : S.Line :=
  S.pull X (x + y) L / (S.pull X x L * S.pull X y L)

theorem poinc_comm (S : PV) (x y : S → X) :
    X.poinc L S x y = X.poinc L S y x := by
  rw [poinc, poinc, add_comm, mul_comm]

@[simp]
theorem poinc_zero (S : PV) (x : S → X) : X.poinc L S x 0 = 1 := by
  rw [poinc, add_zero, show S.pull X 0 L = 1 from S.pull_const X 0 L,
      mul_one, div_self']

@[simp]
theorem poinc_zero_left (S : PV) (x : S → X) : X.poinc L S 0 x = 1 :=
  (X.poinc_comm L _ _ _).trans (X.poinc_zero L _ _)

variable {S T : PV} {x y z : S → X} {f : T → S}

theorem pull_poinc (hx : S.Reg X x) (hy : S.Reg X y) (hf : T.Reg S f) :
    T.pull S f (X.poinc L S x y) = X.poinc L T (x ∘ f) (y ∘ f) := by
  rw [poinc, map_div, map_mul, ← pull_comp (hx.add hy) hf,
    ← pull_comp hx hf, ← pull_comp hy hf]
  rfl

private def defect (S : PV) (x y z : S → X) : S.Line :=
  X.poinc L S x (y + z) / (X.poinc L S x y * X.poinc L S x z)

private theorem pull_defect (hx : S.Reg X x) (hy : S.Reg X y) (hz : S.Reg X z)
    (hf : T.Reg S f) :
    T.pull S f (X.defect L S x y z) = X.defect L T (x ∘ f) (y ∘ f) (z ∘ f) := by
  rw [defect, map_div, map_mul, X.pull_poinc L hx (hy.add hz) hf,
    X.pull_poinc L hx hy hf, X.pull_poinc L hx hz hf]
  rfl

private def universalDefect : (X.prod (X.prod X)).Line :=
  X.defect L _ Prod.fst (fun p => p.2.1) (fun p => p.2.2)

private theorem pull_universalDefect (hx : S.Reg X x) (hy : S.Reg X y)
    (hz : S.Reg X z) :
    S.pull (X.prod (X.prod X)) (fun s => (x s, y s, z s)) (X.universalDefect L) =
      X.defect L S x y z :=
  let h := X.reg_snd (X.prod X)
  X.pull_defect L (X.reg_fst _) h.fst h.snd (hx.pair (hy.pair hz))

variable [CubeLaw]

private theorem universalDefect_trivial :
    (X.prod (X.prod X)).cls (X.universalDefect L) = 1 := by
  have h : (X.prod X).Reg X 0 := Reg.const _ _ _
  have p := X.reg_fst X
  have q := X.reg_snd X
  apply cube _ X.irred X.irred X.irred 0 0 0
  · erw [X.pull_universalDefect L h p q]; simp [defect]
  · erw [X.pull_universalDefect L p h q]; simp [defect]
  · erw [X.pull_universalDefect L p q h]; simp [defect]

theorem cls_poinc_add (hx : S.Reg X x) (hy : S.Reg X y) (hz : S.Reg X z) :
    S.cls (X.poinc L S x (y + z)) =
      S.cls (X.poinc L S x y) * S.cls (X.poinc L S x z) := by
  have h := cls_pull_one (X.universalDefect_trivial L) (hx.pair (hy.pair hz))
  rwa [X.pull_universalDefect L hx hy hz, defect, map_div, map_mul, div_eq_one] at h

theorem cls_poinc_neg (hx : S.Reg X x) (hy : S.Reg X y) :
    S.cls (X.poinc L S x (-y)) = (S.cls (X.poinc L S x y))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← X.cls_poinc_add L hx hy.neg hy,
      neg_add_cancel, poinc_zero, map_one]

theorem cls_poinc_nsmul (hx : S.Reg X x) (hy : S.Reg X y) (n : ℕ) :
    S.cls (X.poinc L S x (n • y)) = S.cls (X.poinc L S x y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, X.cls_poinc_add L hx (hy.nsmul n) hy, ih, pow_succ]

end SAV.AV
end
end

-- === END OAI.NumberTheory.ShaAV.Line.Bilinear ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.FiberTests ===
/-!
# Rigidity of sections by point tests

Consider a line `L` on `X × Y`. Suppose sections on `X` of one fiber line `L_b` are
detected by their values on `a ⊆ X`. Then fiber sections at nearby fibers are detected
by the same points, and vary regularly as soon as their values at these points do.
In particular the locus of `y` such that `L_y` has a nonzero section is closed
(use `a = ∅`).

We first prove the result under a generation hypothesis: for some line `M` with
finite section dimension on `X`, we have enough sections of `M / L` regularly near
the given fiber. This hypothesis is discharged by taking `M` a high twist.
-/

section

open Filter Module

namespace SAV.PV.Line

open KernelTest

variable {X Y : PV} {ι : Type}

/-- The kernel formulation of detection on a fiber. -/
private lemma detects_iff {L M : X.Line} (a : Set X) (t : ι → X → ℂ)
    (ht : ∀ i, t i ∈ (M / L).Γ) (hb : ∀ x, ∃ i, t i x ≠ 0) :
    Detects a L.Γ ↔ ∀ v : ι → M.Γ, Homogeneous a t v → v = 0 := by
  constructor
  · intro h v hv
    obtain ⟨f, hf⟩ := hv.1.exists_mul hb
    have hreg : f ∈ L.Γ := by
      intro x
      obtain ⟨i, hi⟩ := hb x
      rw [← (ht i x).mul_iff hi, mul_comm f, hf, mul_div_cancel]
      exact (v i).prop x
    have hz : f = 0 := by
      refine h f hreg ?_
      intro x hx
      obtain ⟨i, hi⟩ := hb x
      have := hv.2 i x hx
      rw [← hf, Pi.mul_apply] at this
      exact (mul_eq_zero.mp this).resolve_left hi
    funext i
    exact Subtype.ext ((hf i).symm.trans (by rw [hz, mul_zero]; rfl))
  · intro h f hf he
    let v (i) : M.Γ := ⟨_, by simpa only [div_mul_cancel] using mul_mem (ht i) hf⟩
    have hz : v = 0 := h v ⟨propTo_of_mul f (fun _ => rfl), fun i x hx =>
      show t i x * f x = 0 by rw [he x hx, mul_zero]⟩
    funext x
    obtain ⟨i, hi⟩ := hb x
    have hix : (v i : X → ℂ) x = 0 := by rw [hz]; rfl
    exact (mul_eq_zero.mp hix).resolve_left hi

/-- Joint regularity from regularity in coordinates. -/
private lemma coord_regular [Finite ι] {M : X.Line} [FiniteDimensional ℂ M.Γ]
    {κ : Type} (B : Basis κ ℂ (ι → M.Γ)) (u : Y → ι → M.Γ) {b : Y}
    (hu : ∀ j, Y.RegAt b (fun y => B.repr (u y) j)) (i : ι) (x : X) :
    (constFam X Y M).RegAt (x, b) (fun p => (u p.2 i : X → ℂ) p.1) := by
  letI := FiniteDimensional.fintypeBasisIndex B
  let f (j) (p : X.prod Y) := B.repr (u p.2) j * (B j i : X → ℂ) p.1
  have he : ∑ j, f j = (fun p => (u p.2 i : X → ℂ) p.1) := by
    funext p
    let r : Dual ℂ (ι → M.Γ) := LinearMap.proj p.1 ∘ₗ M.Γ.subtype ∘ₗ LinearMap.proj i
    have hr := congrArg r (B.sum_repr (u p.2))
    simp only [map_sum, map_smul] at hr
    rw [Finset.sum_apply]
    exact hr
  rw [← he]
  refine RegAt.sum fun j _ => ?_
  have hs := (hu j).comp (x := (x, b)) (X.reg_snd Y)
  exact RegAt.scalar_mul hs (constFam_mem (B j i).prop _)

private theorem rigidity_of_generators [Finite ι]
    {L : (X.prod Y).Line} {b : Y} (M : X.Line) [FiniteDimensional ℂ M.Γ]
    (t : ι → X.prod Y → ℂ)
    (ht : ∀ y i, (fun x => t i (x, y)) ∈ (M / row X Y y L).Γ)
    (hb : ∀ y x, ∃ i, t i (x, y) ≠ 0)
    (hr : ∀ i x, (constFam X Y M / L).RegAt (x, b) (t i))
    {a : Set X} (h : Detects a (row X Y b L).Γ)
    (s : X.prod Y → ℂ)
    (hs : ∀ y, (fun x => s (x, y)) ∈ (row X Y y L).Γ)
    (ha : ∀ x ∈ a, (col X Y x L).RegAt b (fun y => s (x, y))) :
    (∀ᶠ y in Y.nhds b, Detects a (row X Y y L).Γ) ∧
    ∀ x, L.RegAt (x, b) s := by
  let u (y) (i) : M.Γ :=
    ⟨_, by simpa only [div_mul_cancel] using mul_mem (ht y i) (hs y)⟩
  have hratio (i k : ι) (x : X) (hx : t k (x, b) ≠ 0) :
      Y.RegAt b (fun y => t i (x, y) / t k (x, y)) :=
    ((hr k x).col.test hx).mp (hr i x).col
  have hur (i : ι) (x : X) (hx : x ∈ a) :
      Y.RegAt b (fun y => (u y i : X → ℂ) x) := by
    have hr' := (hr i x).col.mul (ha x hx)
    rw [map_div, div_mul_cancel, col_constFam, regAt_one] at hr'
    exact hr'
  obtain ⟨hop, κ, B, hB⟩ := detect_proportional (fun y i x => t i (x, y))
      (hb b) hratio a ((detects_iff a _ (ht b) (hb b)).mp h)
      u (fun y => propTo_of_mul (fun x => s (x, y)) (fun _ => rfl)) hur
  constructor
  · exact hop.mono fun y hy => (detects_iff a _ (ht y) (hb y)).mpr hy
  · intro x
    obtain ⟨i, hi⟩ := hb b x
    rw [← (hr i x).mul_iff hi, mul_div_cancel, mul_comm s]
    exact coord_regular B u hB i x


set_option maxHeartbeats 1200000 in
private theorem rigidity {L : (X.prod Y).Line} {b : Y}
    {a : Set X} (h : Detects a (row X Y b L).Γ)
    (s : X.prod Y → ℂ)
    (hs : ∀ y, (fun x => s (x, y)) ∈ (row X Y y L).Γ)
    (ha : ∀ x ∈ a, (col X Y x L).RegAt b (fun y => s (x, y))) :
    (∀ᶠ y in Y.nhds b, Detects a (row X Y y L).Γ) ∧
    ∀ x, L.RegAt (x, b) s := by
  obtain ⟨n, hΓ, κ, hκ, t, ht, hgen⟩ :=
    (X.eventually_Γ_eq.and (L⁻¹).eventually_finite_generators).exists
  haveI : FiniteDimensional ℂ (X.hyper ^ n).Γ := by
    rw [hΓ]
    exact inferInstance
  obtain ⟨u, hu, hne⟩ := (Y.hyper ^ n).exists_nz_frame b
  refine rigidity_of_generators (X.hyper ^ n)
    (fun i p => t i p / u p.2) ?_ ?_ ?_ h s hs ha
  · intro y i
    have hty := row_mem (ht i) y
    unfold row at *
    rw [map_mul, map_inv, map_pow, pull_prod_hyper_left, ← div_eq_mul_inv] at hty
    have he : (fun x => t i (x, y) / u y) = (u y)⁻¹ • (fun x => t i (x, y)) :=
      funext fun x => div_eq_inv_mul ..
    rw [he]
    exact Submodule.smul_mem _ _ hty
  · intro y x
    obtain ⟨i, hi⟩ := hgen (x, y)
    exact ⟨i, div_ne_zero hi (hne y)⟩
  · intro i x
    have hux := hu.comp (x := (x, b)) (X.reg_snd Y)
    have hreg := (ht i (x, b)).div hux (hne b)
    rw [prod_hyper, mul_pow, ← map_pow, ← map_pow,
      mul_right_comm _ _ L⁻¹, mul_div_cancel_right, ← div_eq_mul_inv] at hreg
    exact hreg

/-- Evaluation injectivity is open in the family. -/
theorem isOpen_detects (L : (X.prod Y).Line) (a : Set X) :
    Y.IsOpen {y | Detects a (row X Y y L).Γ} := by
  letI := Y.top
  exact isOpen_iff_mem_nhds.mpr fun b h =>
    (rigidity h (fun _ => 0)
      (fun _ => Submodule.zero_mem _) (fun x _ => (col X Y x L).Γ.zero_mem b)).1

/-- Fiberwise sections vary regularly as soon as their test values do. -/
theorem regular_of_detects {L : (X.prod Y).Line} {b : Y}
    {a : Set X} (h : Detects a (row X Y b L).Γ)
    (s : X.prod Y → ℂ)
    (hs : ∀ y, (fun x => s (x, y)) ∈ (row X Y y L).Γ)
    (ha : ∀ x ∈ a, (col X Y x L).RegAt b (fun y => s (x, y))) :
    ∀ x, L.RegAt (x, b) s :=
  (rigidity h s hs ha).2

end SAV.PV.Line
end

-- === END OAI.NumberTheory.ShaAV.Line.FiberTests ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Quadratic ===
/-!
# Quadraticity of symmetric line bundles
-/

section

namespace SAV.AV
open PV

variable (X : AV) {L : X.Line} (hL : X.cls (X.pull X Neg.neg L) = X.cls L)
variable {S : PV} {x y : S → X}
include hL

theorem cls_neg (hx : S.Reg X x) :
    S.cls (S.pull X (-x) L) = S.cls (S.pull X x L) := by
  have h := cls_pull_congr hL hx
  rwa [← pull_comp X.reg_neg hx] at h

variable [CubeLaw]

theorem cls_parallelogram (hx : S.Reg X x) (hy : S.Reg X y) :
    S.cls (S.pull X (x + y) L) * S.cls (S.pull X (x - y) L) =
      S.cls (S.pull X x L) ^ 2 * S.cls (S.pull X y L) ^ 2 := by
  have h := X.cls_poinc_add L hx hy hy.neg
  rw [add_neg_cancel, poinc_zero, map_one, poinc, poinc, map_div, map_div,
    map_mul, map_mul, X.cls_neg hL hy, div_mul_div_comm] at h
  rw [sub_eq_add_neg, ← mul_pow, ← div_eq_one, pow_two]
  exact h.symm

theorem cls_poinc_self (hx : S.Reg X x) :
    S.cls (X.poinc L S x x) = S.cls (S.pull X x L) ^ 2 := by
  have h := X.cls_parallelogram hL hx hx
  rw [sub_self, show S.pull X 0 L = 1 from S.pull_const X 0 L, map_one, mul_one] at h
  rw [poinc, map_div, map_mul, ← pow_two, h, mul_div_cancel_right]

theorem cls_nsmul (hx : S.Reg X x) (n : ℕ) :
    S.cls (S.pull X (n • x) L) = S.cls (S.pull X x L) ^ (n ^ 2) := by
  induction n with
  | zero =>
    rw [zero_smul, show S.pull X 0 L = 1 from S.pull_const X 0 L]
    simp
  | succ n ih =>
    have h := X.cls_poinc_nsmul L hx hx n
    rw [X.cls_poinc_self hL hx, poinc, map_div, map_mul, ih,
        div_eq_iff_eq_mul, ← pow_mul, ← pow_succ', ← pow_add] at h
    rw [succ_nsmul', show (n+1)^2 = 2*n + (n^2+1) by ring]
    exact h

theorem cls_zsmul (hx : S.Reg X x) (n : ℤ) :
    S.cls (S.pull X (n • x) L) = S.cls (S.pull X x L) ^ (n.natAbs ^ 2) := by
  cases n with
  | ofNat n => simpa using X.cls_nsmul hL hx n
  | negSucc n =>
    rw [negSucc_zsmul, X.cls_neg hL (hx.nsmul _), X.cls_nsmul hL hx]
    rfl

end SAV.AV
end

-- === END OAI.NumberTheory.ShaAV.Line.Quadratic ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Seesaw ===
/-!
# Seesaw and closed loci

On an irreducible fiber, a line is trivial if and only if it and its inverse
have nonzero sections; thus the trivial locus is closed by `isOpen_detects`
with no test points. For a fiberwise-trivial line, a choice of trivialization
along one axis gives a simultaneous trivialization by `regular_of_detects`
with a single test point.
-/

section

namespace SAV.PV.Line

variable {X Y : PV}

/-- Existence of a nonzero section. -/
def Effective (L : X.Line) : Prop :=
  ∃ f ∈ L.Γ, f ≠ 0

theorem effective_iff (L : X.Line) : L.Effective ↔ ¬Detects ∅ L.Γ := by
  simp [Effective, Detects]

theorem effective_of_trivial {L : X.Line} (h : X.cls L = 1) (x : X) : L.Effective := by
  obtain ⟨u, hu⟩ := cls_eq_one_iff.mp h
  exact ⟨u, hu.mem, fun he => hu.ne x (congrFun he x)⟩

theorem trivial_iff (L : X.Line) (hX : X.Irred) :
    X.cls L = 1 ↔ L.Effective ∧ (L⁻¹).Effective := by
  constructor
  · intro h
    letI := X.top
    haveI : IrreducibleSpace X := hX
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ⟨effective_of_trivial h x, effective_of_trivial (by rw [map_inv, h, inv_one]) x⟩
  · rintro ⟨⟨f, hf, hf'⟩, ⟨g, hg, hg'⟩⟩
    exact (unit_of_inverse hf hg hf' hg' hX).cls_eq_one

theorem isClosed_effective (L : (X.prod Y).Line) :
    Y.IsClosed {y | (row X Y y L).Effective} := by
  letI := Y.top
  simp_rw [effective_iff]
  exact (L.isOpen_detects ∅).isClosed_compl

theorem isClosed_trivial (L : (X.prod Y).Line) (hX : X.Irred) :
    Y.IsClosed {y | X.cls (row X Y y L) = 1} := by
  letI := Y.top
  simp_rw [fun N => trivial_iff N hX, ← map_inv]
  exact L.isClosed_effective.inter (L⁻¹).isClosed_effective

theorem detects_singleton {L : X.Line} (h : X.cls L = 1) (hX : X.Irred) (x : X) :
    Detects {x} L.Γ := by
  obtain ⟨u, hu⟩ := cls_eq_one_iff.mp h
  intro f hf hvan
  have hsum : f + u = u :=
    eq_of_eval (L.Γ.add_mem hf hu.mem) hu hX (x := x)
      (by rw [Pi.add_apply, hvan x rfl, zero_add])
  exact add_right_cancel (hsum.trans (zero_add u).symm)

/-- Seesaw from interpolation at one point in each fiber. -/
theorem trivial_of_rows (L : (X.prod Y).Line) (hX : X.Irred) (x₀ : X)
    (h : ∀ y, X.cls (row X Y y L) = 1)
    (h₀ : Y.cls (col X Y x₀ L) = 1) :
    (X.prod Y).cls L = 1 := by
  obtain ⟨u, hu⟩ := cls_eq_one_iff.mp h₀
  have he (y : Y) : ∃ v, (row X Y y L).Unit v ∧ v x₀ = u y := by
    obtain ⟨v, hv, hv₀⟩ := exists_unit (h y) x₀
    exact ⟨_, hv.smul (hu.ne y), by simp [hv₀]⟩
  choose v hv hv₀ using he
  let s (p : X.prod Y) := v p.2 p.1
  have hs₀ : (fun y => s (x₀, y)) = u := funext hv₀
  refine cls_eq_one_iff.mpr ⟨s, ?_, fun p => (hv p.2).ne p.1⟩
  rintro ⟨x, y⟩
  refine regular_of_detects (detects_singleton (h y) hX x₀) s (fun y => (hv y).mem) ?_ x
  rintro _ rfl
  rw [hs₀]
  exact hu.regAt y

end SAV.PV.Line
end

-- === END OAI.NumberTheory.ShaAV.Line.Seesaw ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Rigid ===
/-!
# Compatibility of rigidified multiplication and addition laws

Each identity is proved by comparing two nowhere vanishing sections in the
same line, normalized at the same origin. No choice of cube structure is needed.
-/

section

namespace SAV.AV
open PV

variable (X : AV)

/-- Auxiliary scalar functions, prior to choosing polynomials for them. -/
structure RigidLaws where
  n : ℤ → X → ℂ
  p : (X.prod X) → ℂ
  nu (m) : (X.normerLine m).Unit (n m)
  pu : X.paraLine.Unit p
  n0 (m) : n m 0 = 1
  p0 : p (0, 0) = 1

theorem exists_rigidLaws [CubeLaw]
    (hneg : X.cls (X.pull X Neg.neg X.hyper) = X.cls X.hyper) :
    Nonempty (RigidLaws X) := by
  have hn (m) : X.cls (X.normerLine m) = 1 := by
    rw [normerLine, map_div, map_pow, div_eq_one]
    simpa only [pull_id] using! (X.cls_zsmul hneg (Reg.id X.toPV) m).symm
  have hp : (X.prod X).cls X.paraLine = 1 := by
    rw [paraLine, map_div, div_eq_one, map_mul, prod_hyper, map_pow, map_mul, mul_pow]
    exact (X.cls_parallelogram hneg (X.reg_fst X) (X.reg_snd X)).symm
  choose n nu n0 using fun m => Line.exists_unit (hn m) 0
  obtain ⟨p, pu, p0⟩ := Line.exists_unit hp (0, 0)
  exact ⟨⟨n, p, nu, pu, n0, p0⟩⟩

private theorem pull_zero : X.pull X 0 X.hyper = 1 :=
  X.pull_const X 0 X.hyper

private theorem reg_zero_map : X.Reg X 0 := Reg.const _ _ _

namespace RigidLaws

variable {X} (w : RigidLaws X)

theorem para_zero_right (x : X) : w.p (x, 0) = 1 := by
  have h := w.pu.comp ((Reg.id X.toPV).pair X.reg_zero_map)
  refine congrFun (h.unique (Line.Unit.one _) X.irred ?_ (x := 0) w.p0) x
  rw [X.pull_paraLine (Reg.id _) X.reg_zero_map,
    pull_zero, one_pow, mul_one, add_zero, sub_zero, pow_two, div_self']

theorem para_zero_left (y : X) : w.p (0, y) = w.n (-1) y := by
  have h := w.pu.comp (X.reg_zero_map.pair (Reg.id X.toPV))
  refine congrFun (h.unique (w.nu (-1)) X.irred ?_ (x := 0)
    (w.p0.trans (w.n0 _).symm)) y
  rw [X.pull_paraLine X.reg_zero_map (Reg.id _), pull_zero, one_pow, one_mul,
    zero_add, zero_sub, pull_id, pow_two, mul_div_mul_left_eq_div]
  simp only [normerLine, Int.natAbs_neg, Int.natAbs_one, one_pow, pow_one, neg_one_smul]
  rfl

theorem para_self (x : X) : w.p (x, x) = w.n 2 x := by
  have h := w.pu.comp ((Reg.id X.toPV).pair (Reg.id X.toPV))
  refine congrFun (h.unique (w.nu 2) X.irred ?_ (x := 0)
    (w.p0.trans (w.n0 _).symm)) x
  rw [X.pull_paraLine (Reg.id _) (Reg.id _), pull_id, sub_self, pull_zero,
    mul_one, ← pow_add, normerLine]
  simp only [two_smul]
  rfl

theorem normer_mul (m n : ℤ) (x : X) :
    w.n (m * n) x = w.n m (n • x) * w.n n x ^ (m.natAbs ^ 2) := by
  have h := ((w.nu m).comp (X.reg_zsmul n)).mul ((w.nu n).pow (m.natAbs ^ 2))
  refine congrFun ((w.nu (m * n)).unique h X.irred ?_ (x := 0) ?_) x
  · rw [X.pull_normerLine (X.reg_zsmul n), normerLine, normerLine,
      show m • (fun x : X => n • x) = (fun x => (m*n) • x)
        from funext (fun x => (mul_smul m n x).symm),
      Int.natAbs_mul, mul_pow, pow_mul', div_pow]
    rw [mul_comm (_ / _), div_mul_div_cancel]
  · simp [w.n0]

private theorem compat_aux {G : Type} [CommGroup G]
    (a b ab d u v uv e : G) (k : ℕ) :
    (u ^ 2 * v ^ 2 / (uv * e) * (a ^ k / u) ^ 2 * (b ^ k / v) ^ 2) =
      ((a * b)^2 / (ab * d)) ^ k * (ab ^ k / uv) * (d ^ k / e) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_pow, ofMul_div]
  module

theorem para_zsmul (hirr : (X.prod X).Irred) (n : ℤ) (x y : X) :
    w.p (n • x, n • y) * w.n n x ^ 2 * w.n n y ^ 2 =
      w.p (x, y) ^ (n.natAbs ^ 2) * w.n n (x + y) * w.n n (x - y) := by
  have hx := X.reg_fst X
  have hy := X.reg_snd X
  have h := w.pu.comp ((hx.zsmul n).pair (hy.zsmul n))
  have h₁ := (h.mul (((w.nu n).comp hx).pow 2)).mul (((w.nu n).comp hy).pow 2)
  have h₂ := ((w.pu.pow (n.natAbs ^ 2)).mul ((w.nu n).comp (hx.add hy))).mul
    ((w.nu n).comp (hx.sub hy))
  refine congrFun (h₁.unique h₂ hirr ?_ (x := (0, 0)) ?_) (x, y)
  · rw [X.pull_paraLine (hx.zsmul n) (hy.zsmul n), X.pull_normerLine hx,
      X.pull_normerLine hy, X.pull_normerLine (hx.add hy), X.pull_normerLine (hx.sub hy),
      paraLine, prod_hyper, ← smul_add, ← smul_sub]
    exact compat_aux ..
  · simp [w.n0, w.p0]

end RigidLaws

end SAV.AV
end

-- === END OAI.NumberTheory.ShaAV.Line.Rigid ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Interpolation ===
/-!
# Interpolation near all trivial fibers

Given a line on `X × Y`, trivialized along `{x₀} × Y`, we extend this section after
twisting high in the `X` direction, over an open of `Y` containing every point where
the restricted line on `X` is trivial.

1. At each trivial fiber, sections of high twists are restrictions of global sections
   (including a twist along `Y` as well). This uses generation by sections and homogeneous
   Nullstellensatz on `X`.
2. We express this liftability condition by interpolation at finitely many test points.
   This also allows deducing a uniform version by openness and monotonicity.
3. Over a common open, we interpolate, prescribing a given section value at `x₀`
   and zero at other test points. The results of FiberTests ensure injectivity of testing
   and regularity of the result.
-/

section

open Filter

namespace SAV.PV.Line

variable {X Y : PV}

/-- Space of restrictions of global sections. -/
private noncomputable def restrictions (L : (X.prod Y).Line) (y : Y) : Submodule ℂ (X → ℂ) :=
  L.Γ.map (show (X.prod Y → ℂ) →ₗ[ℂ] (X → ℂ) from
    { toFun := fun f x => f (x, y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })

private lemma restrictions_le (L : (X.prod Y).Line) (y : Y) :
    restrictions L y ≤ (row X Y y L).Γ := by
  rintro _ ⟨_, hf, rfl⟩
  exact row_mem hf y

private lemma isOpen_interpolates (L : (X.prod Y).Line) {a : Set X} (ha : a.Finite) :
    Y.IsOpen {y | Interpolates a (restrictions L y)} := by
  letI := Y.top
  apply isOpen_iff_mem_nhds.mpr
  intro b h
  choose u hu hne using fun i : a => (col X Y i L).exists_nz_frame b
  refine interpolation_persists ha (restrictions L) h u hne ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨fun y x => f (x, y), fun y => ⟨f, hf, rfl⟩, rfl,
    fun i => ((hu i).test (hne i b)).mp (hf (i, b)).col⟩

private lemma mul_restrictions {L M : (X.prod Y).Line} {y : Y} {f g : X → ℂ}
    (hf : f ∈ restrictions L y) (hg : g ∈ restrictions M y) :
    f * g ∈ restrictions (L * M) y := by
  obtain ⟨_, hf, rfl⟩ := hf
  obtain ⟨_, hg, rfl⟩ := hg
  exact ⟨_, mul_mem hf hg, rfl⟩

private lemma forms_le_restrictions (X Y : PV) (n : ℕ) (y : Y) :
    X.forms n ≤ restrictions ((X.prod Y).hyper ^ n) y := by
  intro f hf
  rw [prod_hyper, mul_pow, ← map_pow, ← map_pow]
  refine ⟨_, mul_mem (comp_mem (X.forms_le_Γ _ hf) (X.reg_fst Y))
    (comp_mem (pow_mem (Y.var_mem_Γ (Y.lead y)) n) (X.reg_snd Y)), ?_⟩
  funext x
  change f x * Y.coord y (Y.lead y) ^ n = _
  rw [coord_lead, one_pow, mul_one]

/-- With a trivialization `v` of the fiber line at `y`, consider restrictions divided
by `v`, so as to compare directly to forms. -/
private noncomputable def reduced (L : (X.prod Y).Line) (y : Y) (v : X → ℂ)
    (n : ℕ) : Submodule ℂ (X → ℂ) :=
  (restrictions ((X.prod Y).hyper ^ n * L) y).comap (LinearMap.mulRight ℂ v)

private lemma reduced_mul (L : (X.prod Y).Line) (y : Y) (v : X → ℂ) (m n : ℕ) :
    reduced L y v m * X.forms n ≤ reduced L y v (m+n) := by
  refine Submodule.mul_le.mpr fun f hf g hg => ?_
  change f * g * v ∈ restrictions ((X.prod Y).hyper ^ (m+n) * L) y
  rw [pow_add, mul_right_comm _ _ L, mul_right_comm f]
  exact mul_restrictions hf (forms_le_restrictions _ _ _ _ hg)

private lemma row_full_twist (L : (X.prod Y).Line) (y : Y) (n : ℕ) :
    row X Y y ((X.prod Y).hyper ^ n * L) = X.hyper ^ n * row X Y y L := by
  unfold row
  rw [map_mul, map_pow, pull_prod_hyper_left]

section reduced
variable {L : (X.prod Y).Line} {y : Y} {v : X → ℂ} (hv : (row X Y y L).Unit v)
include hv

private lemma reduced_le {n : ℕ} :
    reduced L y v n ≤ (X.hyper ^ n).Γ := by
  intro f hf
  rw [← hv.mul_mem_iff, ← row_full_twist L y n]
  exact restrictions_le _ _ hf

private lemma div_reduced {n : ℕ} {f : X → ℂ}
    (hf : f ∈ restrictions ((X.prod Y).hyper ^ n * L) y) :
    f / v ∈ reduced L y v n := by
  change f / v * v ∈ restrictions ((X.prod Y).hyper ^ n * L) y
  rw [show f / v * v = f from funext fun x => div_mul_cancel₀ _ (hv.ne x)]
  exact hf

private lemma eventually_lift :
    ∀ᶠ n : ℕ in atTop, X.forms n ≤ reduced L y v n := by
  refine X.eventually_forms_le _ (reduced_mul L y v) ?_
  obtain ⟨n, hΓ, hg⟩ := (X.eventually_Γ_eq.and L.eventually_generated).exists
  intro x
  obtain ⟨f, hf, hfx⟩ := hg (x, y)
  have hmem := div_reduced hv (n := n) ⟨f, hf, rfl⟩
  exact ⟨n, _, hmem, hΓ.le (reduced_le hv hmem), div_ne_zero hfx (hv.ne x)⟩

private lemma lift_iff {a : Set X} {n : ℕ}
    (hd : Detects a (X.forms n)) (hi : Interpolates a (X.forms n))
    (hΓ : (X.hyper ^ n).Γ = X.forms n) :
    X.forms n ≤ reduced L y v n ↔
    Interpolates a (restrictions ((X.prod Y).hyper ^ n * L) y) := by
  constructor
  · intro h
    exact (hi.mono h).transport hv.ne (fun _ hf => hf)
  · intro h
    refine hd.le ?_ ((reduced_le hv).trans hΓ.le)
    exact h.transport hv.inv.ne fun _ hf => by
      rw [← div_eq_mul_inv]
      exact div_reduced hv hf

omit hv in
private lemma lift_mono {m n : ℕ} (hmn : m ≤ n)
    (h : X.forms m ≤ reduced L y v m) :
    X.forms n ≤ reduced L y v n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [← X.forms_mul]
  exact Submodule.mul_le.mpr fun _ hf _ hg =>
    reduced_mul L y v m k (Submodule.mul_mem_mul (h hf) hg)

end reduced

private lemma test_exists (X : PV) (x₀ : X) (n : ℕ) :
    ∃ a : Set X, a.Finite ∧ x₀ ∈ a ∧
      Detects a (X.forms n) ∧ Interpolates a (X.forms n) := by
  refine exists_tests _ x₀ ⟨X.var (X.lead x₀) ^ n, ?_, pow_ne_zero n (X.var_lead_ne x₀)⟩
  simpa only [one_mul] using X.pow_mem (X.var_mem _) n

private lemma eventually_lift_all (L : (X.prod Y).Line) (x₀ : X) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ {y | X.cls (row X Y y L) = 1},
      ∀ v, (row X Y y L).Unit v → X.forms n ≤ reduced L y v n := by
  letI := Y.top
  haveI := Y.noetherian
  apply uniform_tail (TopologicalSpace.NoetherianSpace.isCompact _)
  intro y hy
  obtain ⟨v, hv⟩ := cls_eq_one_iff.mp hy
  obtain ⟨n, hΓ, hn⟩ := (X.eventually_Γ_eq.and (eventually_lift hv)).exists
  obtain ⟨a, ha, -, hd, hi⟩ := test_exists X x₀ n
  have hopen := isOpen_interpolates ((X.prod Y).hyper ^ n * L) ha
  have hy' := (lift_iff hv hd hi hΓ).mp hn
  refine ⟨n, ?_⟩
  filter_upwards [hopen.mem_nhds hy'] with z hz
  intro _ m hm w hw
  exact lift_mono hm ((lift_iff hw hd hi hΓ).mpr hz)

private lemma common_open (L : (X.prod Y).Line) (x₀ : X) :
    ∃ (M : X.Line) (a : Set X), x₀ ∈ a ∧
      ∃ U : Set Y, Y.IsOpen U ∧ {y | X.cls (row X Y y L) = 1} ⊆ U ∧
        ∀ y ∈ U,
          Detects a (row X Y y (constFam X Y M * L)).Γ ∧
          Interpolates a (row X Y y (constFam X Y M * L)).Γ := by
  letI := Y.top
  obtain ⟨n, hΓ, hn⟩ := (X.eventually_Γ_eq.and (eventually_lift_all L x₀)).exists
  obtain ⟨a, ha, ha₀, hd, hi⟩ := test_exists X x₀ n
  let N := (X.prod Y).hyper ^ n * L
  refine ⟨X.hyper ^ n, a, ha₀, _,
    (N.isOpen_detects a).inter (isOpen_interpolates N ha), ?_, ?_⟩
  · intro y hy
    obtain ⟨v, hv⟩ := cls_eq_one_iff.mp hy
    refine ⟨?_, (lift_iff hv hd hi hΓ).mp (hn y hy v hv)⟩
    change Detects a (row X Y y ((X.prod Y).hyper ^ n * L)).Γ
    rw [row_full_twist]
    rw [← hΓ] at hd
    refine hd.transport hv.ne fun _ hf => ?_
    have h := div_mem hf hv.mem hv.ne
    rwa [mul_div_cancel_right] at h
  · rintro y ⟨hd', hi'⟩
    rw [map_mul, row_constFam, ← row_full_twist]
    exact ⟨hd', Interpolates.mono hi' (restrictions_le _ _)⟩

/-- Extend a section from one column, after twisting in the `X` direction and
working over an open neighborhood of the locus of trivial rows. -/
theorem extend_column (L : (X.prod Y).Line) (x₀ : X)
    {u : Y → ℂ} (hu : u ∈ (col X Y x₀ L).Γ) :
    ∃ (M : X.Line) (s : X.prod Y → ℂ) (U : Set Y), Y.IsOpen U ∧
      {y | X.cls (row X Y y L) = 1} ⊆ U ∧
      (∀ y ∈ U, s (x₀, y) = u y) ∧
      ∀ y ∈ U, ∀ x, (constFam X Y M * L).RegAt (x, y) s := by
  classical
  letI := Y.top
  obtain ⟨M, a, ha₀, U, hopen, hsub, hU⟩ := common_open L x₀
  have select (y : Y) : ∃ f ∈ (row X Y y (constFam X Y M * L)).Γ,
      y ∈ U → ∀ x ∈ a, f x = if x = x₀ then u y else 0 := by
    by_cases hy : y ∈ U
    · obtain ⟨f, hf, he⟩ := (hU y hy).2 fun x => if x.val = x₀ then u y else 0
      exact ⟨f, hf, fun _ x hx => he ⟨x, hx⟩⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => (hy h).elim⟩
  choose f hf he using select
  refine ⟨M, fun p => f p.2 p.1, U, hopen, hsub,
    fun y hy => (he y hy x₀ ha₀).trans (if_pos rfl), ?_⟩
  intro y hy
  refine regular_of_detects (hU y hy).1 _ hf ?_
  intro x hx
  rw [map_mul, col_constFam, one_mul]
  by_cases h : x = x₀
  · subst x
    apply (hu y).congr
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact ((he z hz x₀ hx).trans (if_pos rfl)).symm
  · apply (RegAt.zero _ y).congr
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact ((he z hz x hx).trans (if_neg h)).symm

end SAV.PV.Line
end

-- === END OAI.NumberTheory.ShaAV.Line.Interpolation ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.StandardProof ===
/-!
# Construction of a standard system of laws

Assume O(1) symmetric and full. We already have compatible normalized
trivializations on A and A × A for multiplication and addition. They now
give homogeneous presentations. Since a field automorphism preserving A
transforms the presentations to presentations of the same kind, it must
preserve the trivializations by uniqueness. The equivariant lifting in
`ShaAV.AV.Poly` gives the required descent also at the level of coefficients.
-/

noncomputable section

namespace SAV.PV
open OAI.NumberTheory.ShaFiniteness

variable {X Y : PV} {f : X → Y} {d : ℕ} {s : X → ℂ} {g : AutC}

private theorem Presents.act_of_normalized (hs : X.Presents Y f d s)
    (hne : ∀ x, s x ≠ 0) (hX : X.Irred) (hf : X.Reg Y f)
    (hx : X.Stable g) (hy : Y.Stable g) (he : ∀ x, f (X.act g x) = Y.act g (f x))
    {x₀ : X} (hx₀ : X.act g x₀ = x₀) (hs₀ : s x₀ = 1) :
    ∀ x, s (X.act g x) = g (s x) := by
  have h : X.Presents Y f d (X.gal g s) := by
    intro i
    have heq : X.gal g (Y.var i ∘ f) = Y.var i ∘ f :=
      hx.gal_eq_iff.mpr (fun x => by
        rw [Function.comp_apply, he]
        exact hy.coord_act _ _)
    rw [← heq, ← map_mul]
    exact hx.gal_mem (hs i)
  refine hx.gal_eq_iff.mp (Line.eq_of_eval (h.mem_Γ hf)
    ⟨hs.mem_Γ hf, hne⟩ hX (x := X.act g x₀) ?_)
  rw [hx.gal_act, hx₀, hs₀, map_one]

end SAV.PV

namespace SAV.AV
open PV OAI.NumberTheory.ShaFiniteness
variable {X : AV} (w : RigidLaws X) {g : AutC}

private def pairMap (X : AV) (p : X.prod X) : X.prod X :=
  (p.1 + p.2, p.1 - p.2)

private theorem pairReg : (X.prod X).Reg (X.prod X) X.pairMap :=
  X.reg_add.pair X.reg_sub

private theorem n_present (h : X.Full) (m : ℤ) :
    X.Presents X (m • ·) (m.natAbs ^ 2) (w.n m) :=
  (h.presents_iff (X.reg_zsmul m)).mpr (w.nu m).mem

private theorem p_present (h : (X.prod X).Full) :
    (X.prod X).Presents (X.prod X) X.pairMap 2 w.p :=
  (h.presents_iff pairReg).mpr (w.pu.cast X.paraLine_eq).mem

private theorem n_act (h : X.Full) (hg : X.Stable g) (m : ℤ) (x : X) :
    w.n m (X.act g x) = g (w.n m x) :=
  (n_present w h m).act_of_normalized (w.nu m).ne X.irred (X.reg_zsmul m)
    hg.toStable hg.toStable (fun _ => (hg.act_zsmul ..).symm)
    hg.act_zero (w.n0 m) x

private theorem pair_act (hg : X.Stable g) (z : X.prod X) :
    X.pairMap ((X.prod X).act g z) = (X.prod X).act g (X.pairMap z) := by
  simp only [hg.act_prod hg.toStable, pairMap, hg.act_add, hg.act_sub]

private theorem p_act (h : (X.prod X).Full) (hi : (X.prod X).Irred)
    (hg : X.Stable g) (z : X.prod X) :
    w.p ((X.prod X).act g z) = g (w.p z) := by
  have hp := hg.toStable.prod hg.toStable
  refine (p_present w h).act_of_normalized w.pu.ne hi pairReg hp hp
    (pair_act hg) ?_ w.p0 z
  simp only [hg.act_prod hg.toStable, hg.act_zero]

private def data (w : RigidLaws X) : LawData X where
  normer := w.n
  para x y := w.p (x, y)
  mulPoly m i :=
    X.poly (m.natAbs ^ 2) (w.n m * (X.var i ∘ (m • ·)))
  addPoly i j :=
    (X.prod X).poly 2 (w.p * ((X.prod X).var (X.pidx X (i, j)) ∘ X.pairMap))

private theorem valid (h : X.Full) (hp : (X.prod X).Full)
    (hi : (X.prod X).Irred) : (data w).Valid X where
  normer_ne_zero m := (w.nu m).ne
  normer_zero := w.n0
  para_ne_zero _ _ := w.pu.ne _
  para_zero_right := w.para_zero_right
  para_zero_left := w.para_zero_left
  para_self := w.para_self
  normer_mul := w.normer_mul
  para_zsmul := w.para_zsmul hi
  mulPoly_homogeneous _ _ := X.poly_homogeneous _ _
  mulPoly_eval m x i := eval_poly (n_present w h m i) x
  addPoly_homogeneous _ _ := (X.prod X).poly_homogeneous _ _
  addPoly_eval x y i j := by
    rw [mul_assoc]
    exact eval_poly (p_present w hp (X.pidx X (i, j))) (x, y)
  normer_act _ := n_act w h
  para_act g hg x y := by
    have := p_act w hp hi hg (x, y)
    rw [hg.act_prod hg.toStable] at this
    exact this
  mulPoly_map g hg m i := hg.toStable.poly_fixed (n_present w h m i) (by
    intro x
    simp only [Pi.mul_apply, Function.comp_apply, var]
    rw [n_act w h hg, ← hg.act_zsmul, hg.coord_act, map_mul])
  addPoly_map g hg i j := by
    have hgp := hg.toStable.prod hg.toStable
    refine hgp.poly_fixed (p_present w hp (X.pidx X (i, j))) ?_
    intro z
    rw [Pi.mul_apply, Pi.mul_apply, Function.comp_apply, p_act w hp hi hg,
      pair_act hg, var, hgp.coord_act, map_mul g (w.p z)]
    rfl

/-- A full symmetric embedding admits a standard system of laws. -/
theorem standard [CubeLaw] (X : AV) (h : X.Full)
    (hneg : X.cls (X.pull X Neg.neg X.hyper) = X.cls X.hyper) :
    X.Standard := by
  obtain ⟨w⟩ := X.exists_rigidLaws hneg
  exact ⟨h, data w, valid w h (h.prod h) (X.irred_prod X X.irred X.irred)⟩

end SAV.AV
end

-- === END OAI.NumberTheory.ShaAV.Line.StandardProof ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Cube ===
/-!
# Proof of the theorem of the cube

We give an elementary proof in the classical point-set framework over ℂ. The cube
argument itself is algebraic. The key tool `Line.extend_column` is a normalized
interpolation, regular near all fibers with trivial restriction.

Suppose a line on `X × Y × Z` is trivial on the faces at `x₀`, `y₀`, `z₀`.
We wish to show its restriction to every `Y`-fiber is trivial; this will suffice
by seesaw. That condition is closed on `X × Z`, so it suffices to give a nowhere
vanishing section on an open around the whole fiber at `(x₀, z₀)`, by properness
and irreducibility. To obtain this, start with the section along `{x₀} × Y × Z`.
Extend by interpolation, after twisting in the X direction, over an open in
`Y × Z` containing `Y × {z₀}`. Divide out a local frame of the twist.

This does not require constructing Picard varieties, cohomology of coherent sheaves,
or general base change theorems. In particular, the line-bundle facts used are proved
by the above elementary approach or in the preceding line files.
-/

namespace SAV.PV
namespace Line

variable {X Y Z : PV}

/-- If a frame is valid along one entire row, all row restrictions are trivial. -/
private lemma trivial_of_frame
    (L : (X.prod Y).Line) (hX : X.Irred) (hY : Y.Irred)
    (y₀ : Y) (f : X.prod Y → ℂ)
    (h : ∀ x, L.RegAt (x, y₀) f ∧ f (x, y₀) ≠ 0) :
    ∀ y, X.cls (row X Y y L) = 1 := by
  letI := Y.top
  letI := (X.prod Y).top
  haveI : IrreducibleSpace Y := hY
  let U := {p | L.RegAt p f ∧ f p ≠ 0}
  have ho : (X.prod Y).IsOpen U :=
    isOpen_iff_mem_nhds.mpr fun _ hp => hp.1.eventually.and (hp.1.nz hp.2)
  let V := (Prod.snd '' Uᶜ)ᶜ
  have hv : y₀ ∈ V := by
    rintro ⟨⟨x, y⟩, hn, rfl⟩
    exact hn (h x)
  have hvd : Dense V :=
    (X.isClosedMap_snd Y _ ho.isClosed_compl).isOpen_compl.dense ⟨_, hv⟩
  have inc : V ⊆ {y | X.cls (row X Y y L) = 1} := by
    intro y hy
    have hu (x) : (x, y) ∈ U := by
      by_contra hn
      exact hy ⟨_, hn, rfl⟩
    exact cls_eq_one_iff.mpr ⟨_, fun x => (hu x).1.row, fun x => (hu x).2⟩
  exact fun y => (L.isClosed_trivial hX).closure_subset_iff.mpr inc (hvd y)

private lemma frame_family
    (L : (X.prod Y).Line) (x₀ : X)
    (h : Y.cls (col X Y x₀ L) = 1) :
    ∃ f, ∀ y, X.cls (row X Y y L) = 1 → L.RegAt (x₀, y) f ∧ f (x₀, y) ≠ 0 := by
  obtain ⟨u, hu⟩ := cls_eq_one_iff.mp h
  obtain ⟨M, s, U, -, hU, he, hr⟩ := L.extend_column x₀ hu.mem
  obtain ⟨t, ht, hne⟩ := M.exists_frame x₀
  refine ⟨s / (t ∘ Prod.fst), fun y hy => ?_⟩
  have ht' : (constFam X Y M).RegAt (x₀, y) (t ∘ Prod.fst) :=
    RegAt.comp (X.reg_fst Y) ht
  have hdiv := (hr y (hU hy) x₀).div ht' hne
  rw [mul_div_cancel_left] at hdiv
  exact ⟨hdiv, div_ne_zero (by rw [he y (hU hy)]; exact hu.ne y) hne⟩

private lemma reg_swap (X Y Z : PV) :
    (Y.prod (X.prod Z)).Reg (X.prod (Y.prod Z)) (fun p => (p.2.1, p.1, p.2.2)) :=
  (Y.reg_snd _).fst.pair ((Y.reg_fst _).pair (Y.reg_snd _).snd)

end Line

open Line

/-- The seesaw and cube package. -/
theorem cubeLaw : CubeLaw where
  isClosed_triv := isClosed_trivial
  seesaw := trivial_of_rows
  cube {X Y Z} L hX hY hZ x₀ y₀ z₀ hx hy hz := by
    obtain ⟨f, hf⟩ := frame_family L x₀ hx
    have hz' (y : Y) : X.cls (row X (Y.prod Z) (y, z₀) L) = 1 := by
      have h := cls_pull_one hz (row_reg X Y y)
      rw [← pull_comp
        ((X.reg_fst Y).pair ((X.reg_snd Y).pair (Reg.const _ _ z₀))) (row_reg X Y y)] at h
      exact h
    let L' := (Y.prod (X.prod Z)).pull (X.prod (Y.prod Z))
      (fun p => (p.2.1, p.1, p.2.2)) L
    have htriv : (Y.prod (X.prod Z)).cls L' = 1 := by
      refine L'.trivial_of_rows hY y₀ ?_ ?_
      · refine trivial_of_frame L' hY (X.irred_prod Z hX hZ) (x₀, z₀)
          (f ∘ (fun p => (p.2.1, p.1, p.2.2))) ?_
        intro y
        obtain ⟨hr, hn⟩ := hf (y, z₀) (hz' y)
        exact ⟨Line.RegAt.comp (reg_swap X Y Z) hr, hn⟩
      · unfold col L'
        rw [← pull_comp (reg_swap X Y Z) (col_reg Y (X.prod Z) y₀)]
        exact hy
    have h := cls_pull_one htriv (reg_swap Y X Z)
    unfold L' at h
    rw [← pull_comp (reg_swap X Y Z) (reg_swap Y X Z)] at h
    change (X.prod (Y.prod Z)).cls ((X.prod (Y.prod Z)).pull _ id L) = 1 at h
    rwa [pull_id] at h

end SAV.PV

-- === END OAI.NumberTheory.ShaAV.Line.Cube ===

end Conjectures.Bsd.ShaAvCoarseReembedKit
