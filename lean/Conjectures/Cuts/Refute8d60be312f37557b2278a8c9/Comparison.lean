import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Scores2

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.T.Basic.Gen -/
noncomputable section FromHWTBasicGen

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

namespace Gen

variable {K R D : Type} [Field K]
variable {g : Gen K R}

namespace Iso

variable {h : Gen K R} {e : g.X ≃ h.X}

lemma refl (g : Gen K R) : Iso g g (.refl _) := ⟨by intros; rfl, fun _ => rfl, fun _ _ => rfl⟩

lemma symm (he : Iso g h e) : Iso h g e.symm where
  rel a x y := by rw [he.rel]; simp
  s x := by rw [he.s]; simp
  tensor i x := by rw [he.tensor]; simp

lemma trans (he : Iso g h e) {j : Gen K R} {f} (hf : Iso h j f) :
    Iso g j (e.trans f) where
  rel a x y := (he.rel a x y).trans (hf.rel ..)
  s x := (he.s x).trans (hf.s _)
  tensor i x := (he.tensor i x).trans (hf.tensor ..)

lemma supp_subset (he : Iso g h e) : g.supp ⊆ h.supp := by
  rintro a ⟨x, y, h⟩
  rw [he.rel] at h
  exact ⟨_, _, h⟩

lemma supp (he : Iso g h e) : g.supp = h.supp :=
  Set.Subset.antisymm he.supp_subset he.symm.supp_subset

end Iso

open scoped Matrix

lemma full_iff_injective [Fintype R] (g : Gen K R) :
    g.Full ↔ Function.Injective (fun v => v ᵥ* g.T) := Matrix.vecMul_injective_iff.symm

lemma full_iff_exists_mul [Finite R] [DecidableEq R] [Fintype g.X] :
    g.Full ↔ ∃ B : Matrix g.X R K, g.T * B = 1 := by
  let := Fintype.ofFinite R
  rw [full_iff_injective]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := LinearMap.exists_leftInverse_of_injective
      (Matrix.toLinearMapRight' g.T) (LinearMap.ker_eq_bot.mpr h)
    refine ⟨Matrix.toLinearMapRight'.symm b, Matrix.toLinearMapRight'.injective ?_⟩
    rw [Matrix.toLinearMapRight'_mul, LinearEquiv.apply_symm_apply, hb,
      Matrix.toLinearMapRight'_one]
  · rintro ⟨B, hb⟩ x y h
    simpa [Matrix.vecMul_vecMul, hb] using congrArg (fun v => v ᵥ* B) h

lemma full_wire (K R : Type) [Field K] [Finite R] (a : Plane) : (wire K R a).Full := by
  let := Fintype.ofFinite R
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr isUnit_one

lemma Full.shift (h : g.Full) (c : ℝ) : (g.shift c).Full := h

lemma Full.move (h : g.Full) (f : Plane → Plane) : (g.move f).Full := h

lemma Full.rows (h : g.Full) {f : D → R} (hf : Function.Injective f) :
    (g.rows f).Full := LinearIndependent.comp h f hf

lemma full_left_iff [Fintype R] [Finite D] (h : g.Full) (A : Matrix D R K) :
    (g.left A).Full ↔ LinearIndependent K A := by
  let := Fintype.ofFinite D
  rw [full_iff_injective]
  change Function.Injective (fun v => v ᵥ* (A * g.T)) ↔ LinearIndependent K A.row
  rw [← Matrix.vecMul_injective_iff]
  simp only [← Matrix.vecMul_vecMul]
  exact ((full_iff_injective _).mp h).of_comp_iff (fun v => v ᵥ* A)

lemma Full.left [Fintype R] [Finite D] (h : g.Full)
    {A : Matrix D R K} (hA : LinearIndependent K A) :
    (g.left A).Full := (full_left_iff h A).mpr hA

lemma Full.prod [Finite R] [Finite D] (h : g.Full) {j : Gen K D} (k : j.Full) :
    (g.prod j).Full := by
  let := Fintype.ofFinite g.X; let := Fintype.ofFinite j.X
  let : Fintype (g.prod j).X := inferInstanceAs (Fintype (g.X × j.X))
  obtain ⟨A, hA⟩ := full_iff_exists_mul.mp h
  obtain ⟨B, hB⟩ := full_iff_exists_mul.mp k
  apply full_iff_exists_mul.mpr
  refine ⟨A.kronecker B, ?_⟩
  change Matrix.kronecker g.T j.T * A.kronecker B = _
  unfold Matrix.kronecker
  rw [← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

lemma Full.map [Finite R] {L : Type} [Field L] (h : g.Full) (f : K →+* L) :
    (g.map f).Full := by
  let := Fintype.ofFinite g.X
  let : Fintype (g.map f).X := inferInstanceAs (Fintype g.X)
  obtain ⟨A, hA⟩ := full_iff_exists_mul.mp h
  apply full_iff_exists_mul.mpr
  refine ⟨A.map f, ?_⟩
  change g.T.map f * A.map f = _
  ext i j
  rw [← RingHom.map_matrix_mul, hA]
  simp [Matrix.one_apply]

variable {I : Type} [Finite I] {B : I → Type}

lemma full_sum [∀ i, Finite (B i)] {g : ∀ i, Gen K (B i)} (hg : ∀ i, (g i).Full)
    (s : Finset Plane) : (sum s g).Full := by
  let := Fintype.ofFinite I
  let : ∀ i, Fintype (g i).X := fun _ => Fintype.ofFinite _
  let : Fintype (sum s g).X := inferInstanceAs (Fintype (Σ i, (g i).X))
  choose A hA using (fun i => full_iff_exists_mul.mp (hg i))
  apply full_iff_exists_mul.mpr
  refine ⟨Matrix.blockDiagonal' A, ?_⟩
  change Matrix.blockDiagonal' (fun i => (g i).T) * Matrix.blockDiagonal' A = _
  rw [← Matrix.blockDiagonal'_mul]
  simp only [hA]
  exact Matrix.blockDiagonal'_one

lemma full_of_columns [Finite R] {h : Gen K R} (hg : g.Full) (f : g.X → h.X)
    (eqn : ∀ i x, h.T i (f x) = g.T i x) : h.Full := by
  let := Fintype.ofFinite R
  rw [full_iff_injective] at hg ⊢
  intro v w e
  apply hg
  ext x
  simpa [Matrix.vecMul, dotProduct, eqn] using congrFun e (f x)

lemma full_concat [Finite R] (g : I → Gen K R) {i : I} (h : (g i).Full) (s : Finset Plane) :
    (concat s g).Full :=
  full_of_columns h (fun x => ⟨i, x⟩) (fun _ _ => rfl)

lemma Full.iso [Finite R] (hg : g.Full) {h : Gen K R} {e} (he : Iso g h e) :
    h.Full :=
  full_of_columns hg e (fun i x => (he.tensor i x).symm)

lemma Full.card_le [Finite R] (hg : g.Full) : Nat.card R ≤ Nat.card g.X := by
  let := Fintype.ofFinite R; let := Fintype.ofFinite g.X
  simpa [Nat.card_eq_fintype_card] using LinearIndependent.fintype_card_le_finrank hg

lemma Full.tensor_ne_zero [Nonempty R] (hg : g.Full) : g.tensor ≠ 0 := by
  intro he
  obtain ⟨i⟩ : Nonempty R := inferInstance
  exact LinearIndependent.ne_zero i hg (funext fun x => congrFun he (i, x))

section Support
variable {s t : Finset Plane}

lemma finite_supp (g : Gen K R) : g.supp.Finite := g.view.fin

lemma In.mono (hg : g.In s) (h : s ⊆ t) : g.In t :=
  Set.Subset.trans hg (Set.insert_subset_insert (Finset.coe_subset.mpr h))

lemma In.rows (hg : g.In s) (f : D → R) : (g.rows f).In s := hg

lemma In.left [Fintype R] (hg : g.In s) (A : Matrix D R K) : (g.left A).In s := hg

lemma In.shift (hg : g.In s) (c : ℝ) : (g.shift c).In s := hg

lemma In.iso (hg : g.In s) {h : Gen K R} {e} (he : Iso g h e) : h.In s :=
  Set.Subset.trans he.symm.supp_subset hg

lemma In.prod (hg : g.In s) {h : Gen K D} (hh : h.In s) : (g.prod h).In s := by
  rintro a ⟨x, y, k⟩
  rcases not_and_or.mp k with l | r
  · exact hg ⟨_, _, l⟩
  · exact hh ⟨_, _, r⟩

lemma in_wire [Finite R] {a : Plane} (ha : a ∈ insert 0 s) : (wire K R a).In s := by
  rintro b ⟨x, y, k⟩
  have he : b = a := Classical.byContradiction (fun hn => k (fun h => (hn h).elim))
  cases he
  simpa using ha

lemma tags_subset {g : ∀ i, Gen K (B i)} (hg : ∀ i, (g i).In s) (ht : t ⊆ s) :
    tags t g ⊆ insert 0 (s : Set Plane) := by
  rintro a (rfl | h | h)
  · exact .inl rfl
  · exact .inr (ht h)
  · exact Set.iUnion_subset hg h

lemma tags_eq {g : ∀ i, Gen K (B i)} (hg : ∀ i, (g i).In s) :
    tags s g = insert 0 (s : Set Plane) :=
  Set.Subset.antisymm (tags_subset hg le_rfl) (Set.insert_subset_insert Set.subset_union_left)

lemma supp_sumView (g : ∀ i, Gen K (B i)) : (sumView s g).supp ⊆ tags s g := by
  rintro a ⟨x, y, h⟩; exact (Classical.not_imp.mp h).1

lemma sumView_has (g : ∀ i, Gen K (B i)) {a} (ha : a ∈ tags s g) :
    (sumView s g).Has a Sigma.fst := fun _ _ h => (h ha).choose.symm

lemma in_sum {g : ∀ i, Gen K (B i)} (hg : ∀ i, (g i).In s) (ht : t ⊆ s) :
    (sum t g).In s :=
  (supp_sumView g).trans (tags_subset hg ht)

lemma in_concat {g : I → Gen K R} (hg : ∀ i, (g i).In s) (ht : t ⊆ s) :
    (concat t g).In s :=
  (supp_sumView g).trans (tags_subset hg ht)

end Support

end Gen

variable {S S' X X' I I' : Type}

lemma Tiles.map {V : View S X} {b : X → I} (h : Tiles V b)
    (f : S → S') : Tiles (V.map f) b := by
  intro i x hi
  obtain ⟨y, hy, hxy⟩ := h i (x ∘ f) (fun _ => hi _)
  exact ⟨y, hy, by rintro _ a rfl; exact hxy a⟩

lemma Tiles.label [Nonempty S] {V : View S X} {b : X → I} (h : Tiles V b)
    {f : I → I'} (hf : Function.Injective f) : Tiles V (f ∘ b) := by
  intro i x hi
  obtain ⟨a⟩ : Nonempty S := inferInstance
  obtain ⟨y, hy, hxy⟩ := h (b (x a)) x (fun s => hf ((hi s).trans (hi a).symm))
  exact ⟨y, by rw [Function.comp_apply, hy]; exact hi a, hxy⟩

lemma Tiles.prod {V : View S X} {W : View S X'} {b : X → I} {c : X' → I'}
    (h : Tiles V b) (k : Tiles W c) : Tiles (V.prod W) (Prod.map b c) := by
  rintro ⟨i, j⟩ x hx
  obtain ⟨y, rfl, hy⟩ := h i (Prod.fst ∘ x) (fun s => congrArg Prod.fst (hx s))
  obtain ⟨z, rfl, hz⟩ := k j (Prod.snd ∘ x) (fun s => congrArg Prod.snd (hx s))
  exact ⟨(y, z), rfl, fun s => ⟨hy s, hz s⟩⟩

namespace Gen

variable {K R D : Type} [Field K] {g : Gen K R} {k : ℕ}

lemma TilesBy.label {b : g.X → I} (h : g.TilesBy b) {f : I → I'}
    (hf : Function.Injective f) : g.TilesBy (f ∘ b) where
  tiles := h.tiles.label hf
  tag _ _ e := congrArg f (h.tag e)
  const _ _ e := h.const (hf e)

lemma TilesBy.prod {j : Gen K D} {b : g.X → I} {c : j.X → I'}
    (h : g.TilesBy b) (k : j.TilesBy c) :
    (g.prod j).TilesBy (Prod.map b c) where
  tiles := h.tiles.prod k.tiles
  tag _ _ e := Prod.ext (h.tag e.1) (k.tag e.2)
  const _ _ e := congrArg₂ (· + ·) (h.const (congrArg Prod.fst e)) (k.const (congrArg Prod.snd e))

lemma Tiled.mono (h : g.Tiled k) {l} (hle : k ≤ l) : g.Tiled l :=
  h.elim fun _ hb => ⟨_, hb.label (Fin.castLE_injective hle)⟩

lemma TilesBy.tiled [Finite I] {b : g.X → I} (h : g.TilesBy b) : g.Tiled (Nat.card I) :=
  ⟨_, h.label (Finite.equivFin I).injective⟩

lemma Tiled.prod (h : g.Tiled k) {j : Gen K D} {l} (hj : j.Tiled l) :
    (g.prod j).Tiled (k * l) := by
  obtain ⟨b, h⟩ := h; obtain ⟨c, hj⟩ := hj
  simpa using (h.prod hj).tiled

lemma Tiled.shift (h : g.Tiled k) (c : ℝ) : (g.shift c).Tiled k := by
  obtain ⟨b, h⟩ := h
  exact ⟨b, h.tiles, h.tag, fun _ _ e => congrArg (· + c) (h.const e)⟩

lemma Tiled.rows (h : g.Tiled k) (f : D → R) : (g.rows f).Tiled k := by
  obtain ⟨b, h⟩ := h; exact ⟨b, h.tiles, h.tag, h.const⟩

lemma Tiled.left [Fintype R] (h : g.Tiled k) (A : Matrix D R K) :
    (g.left A).Tiled k := by
  obtain ⟨b, h⟩ := h; exact ⟨b, h.tiles, h.tag, h.const⟩

lemma tiled_wire (K R : Type) [Field K] [Finite R] (a : Plane) : (wire K R a).Tiled 1 :=
  ⟨fun _ => 0,
    fun _ x h => ⟨x a, h a, by rintro _ rfl; rfl⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

lemma tilesBy_sum [Finite I] {B J : I → Type} {g : ∀ i, Gen K (B i)}
    {b : ∀ i, (g i).X → J i} (h : ∀ i, (g i).TilesBy (b i)) (s : Finset Plane) :
    (sum s g).TilesBy (fun x => (⟨x.1, b _ x.2⟩ : Σ i, J i)) where
  tiles := by
    rintro ⟨i, j⟩ x hx
    have step (a) : ∃ y, x a = ⟨i, y⟩ ∧ b i y = j := by
      specialize hx a
      cases hx
      exact ⟨_, rfl, rfl⟩
    choose y ey byy using step
    obtain ⟨z, rfl, hz⟩ := (h i).tiles j y byy
    refine ⟨⟨i, z⟩, rfl, fun a => ?_⟩
    rw [ey]; exact (rel_sumView ..).mpr (hz a)
  tag := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    have he : i = j := sumView_has g (.inl rfl) e
    subst j
    exact congrArg _ ((h i).tag ((rel_sumView ..).mp e))
  const := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    have he : i = j := congrArg Sigma.fst e
    subst j
    exact (h i).const (eq_of_heq (Sigma.mk.inj e).2)

lemma tiled_sum [Fintype I] {B : I → Type} {g : ∀ i, Gen K (B i)} {k : I → ℕ}
    (h : ∀ i, (g i).Tiled (k i)) (s : Finset Plane) :
    (sum s g).Tiled (∑ i, k i) := by
  choose b hb using h
  simpa [Nat.card_eq_fintype_card] using (tilesBy_sum hb s).tiled

end Gen

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTBasicGen

/- HW.T.Gets.Test -/
noncomputable section FromHWTGetsTest

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open scoped Classical

variable {K R D X Y : Type} [Field K] [Finite R] [Finite D] [Finite X] [Finite Y]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane} {g h : Gen K R} {c d : ℝ}
variable {V : View Site X} {u : X → ℝ}

namespace Ctx

section
omit [Finite R] [Finite X] [Finite Y]

section
omit [Field K]

def live (s : Finset Plane) := insert 0 (s : Set Plane)

lemma zero_live (s : Finset Plane) : 0 ∈ live s := .inl rfl

lemma live_mono (h : s ⊆ t) : live s ⊆ live t := Set.insert_subset_insert h

lemma opt_rel {W : View Plane Y} {a} {x y} :
    (opt s W).rel a x y ↔ a ∈ live s → opRel (W.rel a) x y := by
  unfold opt live; simp

lemma some_rel (hg : g.In s) {a} {x y} :
    (opt s g.view).rel a (some x) (some y) ↔ g.view.rel a x y :=
  ⟨fun h => by_contra fun k => k (opt_rel.mp h (hg ⟨x, y, k⟩)), fun h _ => h⟩

lemma opt_sep (hg : g.In s) : (opt s g.view).Separates := by
  rintro (_ | x) (_ | y) h
  · rfl
  · exact False.elim (opt_rel.mp (h _) (zero_live _))
  · exact False.elim (opt_rel.mp (h _) (zero_live _))
  · exact congrArg _ (g.sep fun a => (some_rel hg).mp (h a))

lemma opt_site (hg : g.In s) {a} {w : g.X → ℝ} (h : g.view.Has a w) :
    (opt s g.view).Score (fun i => i.elim 0 w) := by
  obtain ⟨b, hb, hw⟩ : ∃ b ∈ live s, g.view.Has b w := by
    by_cases ha : a ∈ live s
    · exact ⟨a, ha, h⟩
    · exact ⟨0, zero_live _, fun x y _ => h (by_contra fun k => ha (hg ⟨x, y, k⟩))⟩
  apply View.Score.site b
  rintro (_ | x) (_ | y) e
  · rfl
  · exact False.elim (opt_rel.mp e hb)
  · exact False.elim (opt_rel.mp e hb)
  · exact hw (opt_rel.mp e hb)

lemma opt_score (hg : g.In s) {w : g.X → ℝ} (hw : g.view.Score w) :
    (opt s g.view).Score (fun i => i.elim 0 w) := by
  induction hw with
  | const => exact opt_site hg (a := 0) (fun _ _ _ => rfl)
  | site _ h => exact opt_site hg h
  | add _ _ i j => convert View.Score.add i j using 1; ext z; cases z <;> simp

def vw (r : ℝ) (s : Finset Plane) (V : View Site X) (g : Gen K R) :=
  V.prod ((opt s g.view).map (cloud r))

def wgt (u : X → ℝ) (g : Gen K R) (c : ℝ) (i : X × Option g.X) :=
  u i.1 + i.2.elim 0 (fun x => g.s x + c)

lemma hwgt (hu : V.Score u) (hg : g.In s) (r c : ℝ) :
    (vw r s V g).Score (wgt u g c) :=
  hu.prod ((opt_score hg (.add g.hs (.const _))).map _)

lemma sep (hv : V.Separates) (hg : g.In s) (r : ℝ) :
    (vw r s V g).Separates := hv.prod (sep_map (opt_sep hg) _)

end

def arr (A : Matrix X R K) (B : X → K) (g : Gen K R) (i : X × Option g.X) :=
  i.2.elim (B i.1) (fun x => ∑ᶠ j, A i.1 j * g.T j x)

lemma arr_some [Fintype R] (A : Matrix X R K) B (g : Gen K R) i x :
    arr A B g (i, some x) = (A * g.T) i x := finsum_eq_sum_of_fintype _

lemma arr_some_ne {A : Matrix X R K} {B i x} (h : arr A B g (i, some x) ≠ 0) :
    ∃ j, g.T j x ≠ 0 := by
  by_contra! hz; simp [arr, hz] at h

end

lemma test_eq (P : Price Site C) (r : ℝ) s (V : View Site X) u A B (g : Gen K R) c :
    test P r s V u A B g c = P.score (vw r s V g) (wgt u g c) (arr A B g) := rfl

lemma test_shift (P : Price Site C) (r : ℝ) s (V : View Site X) u A B (g : Gen K R) c d :
    test P r s V u A B (g.shift c) d = test P r s V u A B g (c + d) := by
  simp only [test, shift, add_assoc]

lemma test_mono (P : Price Site C) (hu : V.Score u) (hg : g.In s) (h : c ≤ d) (A B) :
    test P r s V u A B g c ≤ test P r s V u A B g d := by
  rw [test_eq, test_eq]
  apply P.sc_order (hwgt hu hg ..) (hwgt hu hg ..)
  rintro ⟨_, _ | _⟩ _ <;> simp [wgt, h]

lemma test_left [Fintype R] [Fintype D] (P : Price Site C) (r : ℝ) s (V : View Site X) u A B
    (g : Gen K R) (N : Matrix D R K) c :
    test P r s V u A B (g.left N) c = test P r s V u (A * N) B g c := by
  rw [test_eq, test_eq]
  have eq : arr A B (g.left N) = arr (A * N) B g := by
    ext ⟨_, _ | _⟩
    · rfl
    erw [arr_some, arr_some, Matrix.mul_assoc]; rfl
  rw [eq]
  rfl

end Ctx

open Ctx

namespace Gets

lemma k_refl (hg : g.In s) : Gets C r s 0 g g :=
  ⟨hg, hg, by intros; rw [sub_zero]⟩

lemma k_mono (p : Gets C r s c g h) (le : c ≤ d) : Gets C r s d g h :=
  ⟨p.outIn, p.inIn, fun P _ _ _ _ hv hu _ _ _ ht _ =>
    (test_mono P hu (p.outIn.mono ht) (sub_le_sub_left le _) _ _).trans
      (p.bound P hv hu _ _ ht _)⟩

lemma k_weaken (p : Gets C r s c g h) (hst : s ⊆ t) : Gets C r t c g h :=
  ⟨p.outIn.mono hst, p.inIn.mono hst, fun P _ _ _ _ hv hu _ _ _ ht =>
    p.bound P hv hu _ _ (hst.trans ht)⟩

lemma k_trans {i} (p : Gets C r s c g h) (q : Gets C r s d h i) :
    Gets C r s (c + d) g i :=
  ⟨p.outIn, q.inIn, fun P _ _ _ _ hv hu _ _ _ ht a => by
    rw [add_comm c d, ← sub_sub]
    exact (p.bound P hv hu _ _ ht _).trans (q.bound P hv hu _ _ ht _)⟩

lemma k_through {i} (p : Gets C r s c g h) (q : Gets C r s 0 h i) :
    Gets C r s c g i := by simpa using p.k_trans q

lemma k_then {i} (p : Gets C r s 0 g h) (q : Gets C r s d h i) :
    Gets C r s d g i := by simpa using p.k_trans q

lemma k_shift (p : Gets C r s c g h) (a b : ℝ) :
    Gets C r s (c + a - b) (g.shift a) (h.shift b) :=
  ⟨p.outIn.shift a, p.inIn.shift b, fun P _ _ _ _ hv hu _ _ _ ht x => by
    rw [test_shift, test_shift, show a + (x - (c + a - b)) = b + x - c by ring]
    exact p.bound P hv hu _ _ ht _⟩

lemma k_left [Fintype R] (p : Gets C r s c g h) (N : Matrix D R K) :
    Gets C r s c (g.left N) (h.left N) :=
  ⟨p.outIn.left N, p.inIn.left N, fun P _ _ _ _ hv hu _ _ _ ht _ => by
    let := Fintype.ofFinite D
    rw [test_left, test_left]
    exact p.bound P hv hu _ _ ht _⟩

lemma k_rows (p : Gets C r s c g h) (f : D → R) :
    Gets C r s c (g.rows f) (h.rows f) := by
  let := Fintype.ofFinite R
  let N : Matrix D R K := Matrix.of fun i j => if f i = j then 1 else 0
  have eq (g : Gen K R) : g.rows f = g.left N := by
    unfold Gen.rows Gen.left
    congr 1
    ext; simp [N, Matrix.mul_apply]
  rw [eq, eq]; exact p.k_left N

end Gets

namespace Ctx

section
omit [Field K] [Finite R]

lemma sc_place (g : Gen K R) (r : ℝ) (a : Site) :
    (g.place r a).Score (g.s ∘ Prod.snd) :=
  (g.hs.map (cloud r)).comap _ fun _ _ _ e => e.2

lemma sep_place (g : Gen K R) (r : ℝ) (a : Site) :
    (g.place r a).Separates :=
  (View.separates_atom ..).prod (sep_map g.sep _)

end

lemma test_solo [DecidableEq R] (P : Price Site C) (hg : g.In s)
    (r : ℝ) {V : View Site R} {u} (hu : V.Score u) (c : ℝ) :
    test P r s V u 1 0 g c =
      P.score (V.prod (g.view.map (cloud r))) (fun i => u i.1 + g.s i.2) g.tensor + ↑c := by
  let := Fintype.ofFinite R
  rw [test_eq]
  symm
  rw [← P.sc_shift (.add (hu.prod (g.hs.map (cloud r))) (.const c))
    (hu.prod (g.hs.map (cloud r))) _ (fun _ _ => rfl)]
  refine P.sc_embed (fun i => (i.1, some i.2))
    (fun _ _ e => Prod.ext (Prod.mk.inj e).1 (Option.some.inj (Prod.mk.inj e).2))
    (by simp [vw, some_rel hg]) (by simp [wgt, add_assoc]) ?_ ?_
  · rintro ⟨_, _⟩; rw [arr_some, Matrix.one_mul]; rfl
  · rintro ⟨_, _ | _⟩ h
    · exact (h rfl).elim
    · exact ⟨(_, _), rfl⟩

end Ctx

namespace Gets

lemma k_solo (p : Gets C r s c g h) (P : Price Site C)
    {V : View Site R} {u} (hv : V.Separates) (hu : V.Score u) :
    P.score (V.prod (g.view.map (cloud r))) (fun i => u i.1 + g.s i.2) g.tensor ≤
    P.score (V.prod (h.view.map (cloud r))) (fun i => u i.1 + h.s i.2) h.tensor + ↑c := by
  have z := p.bound P hv hu 1 0 le_rfl c
  rwa [test_solo P p.outIn r hu, test_solo P p.inIn r hu,
    sub_self, WithBot.coe_zero, add_zero] at z

lemma k_hub (p : Gets C r s c g h) (P : Price Site C) (J : ℝ) :
    P.hubPrice r g J ≤ P.hubPrice r h J + ↑c := by
  simpa using! p.k_solo P (View.separates_atom (Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.hub J) _) .zero

lemma k_vanish (p : Gets C r s c g h) (hne : Nonempty (Price Site C))
    (ht : h.tensor = 0) : g.tensor = 0 := by
  obtain ⟨P⟩ := hne
  have z := p.k_hub P 0
  rwa [Price.hubPrice, Price.hubPrice,
    (P.sc_eq_bot (sep_place h r _)).mpr ht, WithBot.bot_add, le_bot_iff,
    P.sc_eq_bot (sep_place g r _)] at z

open scoped Matrix in
lemma k_full (p : Gets C r s c g h) (hg : g.Full)
    (hne : Nonempty (Price Site C)) : h.Full := by
  let := Fintype.ofFinite R
  rw [full_iff_injective] at hg ⊢
  intro x y he
  have e : (x - y) ᵥ* h.T = 0 := by rw [Matrix.sub_vecMul]; exact sub_eq_zero.mpr he
  have z := (p.k_left (Matrix.of fun _ : Unit => x - y)).k_vanish hne
    (funext fun i => congrFun e i.2)
  apply hg
  rw [← sub_eq_zero, ← Matrix.sub_vecMul]
  exact funext fun i => congrFun z ((), i)

end Gets

end Gen

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTGetsTest

/- HW.T.Gets.Mono -/
noncomputable section FromHWTGetsMono

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

section
variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X Y : Type} [Finite X] [Finite Y]
variable {V : View E X} {W : View E Y} {s : X → ℝ} {t : Y → ℝ}
variable {T : X → K} {U : Y → K}

lemma sc_submatch (hv : V.Separates) (hw : W.Separates) (hs : V.Score s) (ht : W.Score t)
    {Z : Type} (x : Z → X) (y : Z → Y)
    (rel : ∀ a i j, V.rel a (x i) (x j) ↔ W.rel a (y i) (y j))
    (cost : ∀ i, T (x i) ≠ 0 → s (x i) ≤ t (y i))
    (get : ∀ i, T (x i) = U (y i))
    (cover : ∀ i, T i ≠ 0 → i ∈ Set.range x)
    (box : ∀ j, U j ≠ 0 → (∀ a, ∃ z, W.rel a j (y z)) → j ∈ Set.range y) :
    P.score V s T ≤ P.score W t U := by
  let B := {j | ∀ a, ∃ z, W.rel a j (y z)}
  have hB : Box W B := by
    intro j h a
    obtain ⟨k, hk, r⟩ := h a
    obtain ⟨z, hz⟩ := hk a
    exact ⟨z, W.trans r hz⟩
  have rel' : V.comap x ≤ W.comap y := fun _ _ _ r => (rel ..).mpr r
  obtain ⟨w, hw', e⟩ := (hs.comap x le_rfl).extend y rel'
  have cover' (j) (hj : B.indicator U j ≠ 0) : j ∈ Set.range y := by
    by_cases h : j ∈ B
    · rw [Set.indicator_of_mem h] at hj
      exact box _ hj h
    · exact (hj (Set.indicator_of_notMem h U)).elim
  have get' (i) : T (x i) = B.indicator U (y i) :=
    (get i).trans (Set.indicator_of_mem (show y i ∈ B from fun _ => ⟨i, W.refl ..⟩) U).symm
  rw [P.sc_match_sep hv hw x y rel cover cover' (fun i => (congrFun e i).symm) get']
  refine (P.sc_order hw' ht _ ?_).trans (P.sc_box hB _ _)
  intro j hj
  obtain ⟨i, rfl⟩ := cover' _ hj
  exact (congrFun e i).trans_le (cost i ((get' i).trans_ne hj))

end Price
end

variable {K R : Type} [Field K] [Finite R]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g h : Gen K R} {c : ℝ}

open Ctx

namespace Gets

lemma k_piece1 (hg : g.In s) (hh : h.In s)
    {Z : Type} (x : Z → g.X) (y : Z → h.X)
    (rel : ∀ t i j, g.view.rel t (x i) (x j) ↔ h.view.rel t (y i) (y j))
    (cost : ∀ j i, g.T j (x i) ≠ 0 → g.s (x i) ≤ h.s (y i) + c)
    (get : ∀ j i, g.T j (x i) = h.T j (y i))
    (cover : ∀ j i, g.T j i ≠ 0 → i ∈ Set.range x)
    (box : ∀ j i, h.T j i ≠ 0 → (∀ t, ∃ z, h.view.rel t i (y z)) → i ∈ Set.range y) :
    Gets C r s c g h := by
  refine ⟨hg, hh, ?_⟩
  intro P X _ V u hv hu A B t ht a
  replace hg := hg.mono ht
  replace hh := hh.mono ht
  rw [test_eq, test_eq]
  refine P.sc_submatch (Ctx.sep hv hg _) (Ctx.sep hv hh _)
    (hwgt hu hg ..) (hwgt hu hh ..)
    (fun i : X × Option Z => (i.1, i.2.map x)) (fun i => (i.1, i.2.map y)) ?_ ?_ ?_ ?_ ?_
  · rintro b ⟨_, _ | _⟩ ⟨_, _ | _⟩ <;> simp [vw, opt_rel, opRel, rel]
  · rintro ⟨_, _ | z⟩ ne
    · exact le_refl _
    obtain ⟨j, hj⟩ := arr_some_ne ne
    simp [wgt]
    linarith [cost j z hj]
  · rintro ⟨_, _ | _⟩
    · rfl
    · simp [arr, get]
  · rintro ⟨_, _ | i⟩ ne
    · exact ⟨(_, none), rfl⟩
    obtain ⟨j, hj⟩ := arr_some_ne ne
    obtain ⟨z, rfl⟩ := cover j i hj
    exact ⟨(_, some z), rfl⟩
  · rintro ⟨_, _ | i⟩ ne k
    · exact ⟨(_, none), rfl⟩
    obtain ⟨j, hj⟩ := arr_some_ne ne
    have coord (b) (hb : b ∈ live t) : ∃ z, h.view.rel b i (y z) := by
      obtain ⟨⟨_, _ | z⟩, -, e⟩ := k (cloud r b)
      · exact False.elim (opt_rel.mp (e b rfl) hb)
      · exact ⟨z, opt_rel.mp (e b rfl) hb⟩
    have hull (b) : ∃ z, h.view.rel b i (y z) := by
      by_cases hb : b ∈ live t
      · exact coord _ hb
      obtain ⟨z, -⟩ := coord _ (zero_live _)
      exact ⟨z, by_contra fun he => hb (hh ⟨_, _, he⟩)⟩
    obtain ⟨z, rfl⟩ := box j i hj hull
    exact ⟨(_, some z), rfl⟩

lemma k_zero (hg : g.In s) (hh : h.In s) (he : g.T = 0) (c) :
    Gets C r s c g h :=
  k_piece1 hg hh Empty.elim Empty.elim (by simp) (by simp) (by simp)
    (by simp [he]) (by simp)

lemma k_iso (hg : g.In s) {e} (he : Iso g h e) : Gets C r s 0 g h :=
  k_piece1 hg (hg.iso he) id e he.rel (by simp [he.s]) he.tensor
    (fun _ i _ => ⟨i, rfl⟩) (fun _ i _ _ => e.surjective i)

lemma k_restrict (hg : g.In s) {Z : Type} [Finite Z] (f : Z ↪ g.X)
    (hf : Box g.view (Set.range f)) :
    Gets C r s 0 (g.restrict f) g := by
  have j : (g.restrict f).In s := by rintro a ⟨x, y, k⟩; exact hg ⟨f x, f y, k⟩
  refine k_piece1 j hg id f (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => le_of_eq (add_zero _).symm) (fun _ _ => rfl)
    (fun _ i _ => ⟨i, rfl⟩) (fun _ i _ b => hf i fun a => ?_)
  obtain ⟨z, hz⟩ := b a
  exact ⟨_, ⟨z, rfl⟩, hz⟩

lemma k_rescore (hg : g.In s) {w} (hw : g.view.Score w)
    (hc : ∀ i x, g.T i x ≠ 0 → w x ≤ g.s x + c) :
    Gets C r s c (g.rescore w hw) g :=
  k_piece1 (g := g.rescore w hw) hg hg id id (fun _ _ _ => Iff.rfl) hc (fun _ _ => rfl)
    (fun _ i _ => ⟨i, rfl⟩) (fun _ i _ _ => ⟨i, rfl⟩)

lemma k_face (hg : g.In s) {w} (hw : g.view.Score w)
    (hn : ∀ i x, g.T i x ≠ 0 → 0 ≤ w x)
    {U : Matrix R g.X K} (ht : ∀ i x, U i x = if w x = 0 then g.T i x else 0) :
    Gets C r s 0 (g.set U) g := by
  refine ⟨hg, hg, ?_⟩
  intro P X _ V u hv hu A B t hst a
  replace hg := hg.mono hst
  rw [test_eq, test_eq, sub_zero]
  have k : (vw r t V g).Score (fun i => i.2.elim 0 w) :=
    ((opt_score hg hw).map _).comap Prod.snd fun _ _ _ e => e.2
  refine P.sc_face (U := arr A B (g.set U)) (T := arr A B g) (hwgt hu hg ..) k ?_ ?_
  · rintro ⟨_, _ | x⟩ ne
    · exact le_refl _
    obtain ⟨j, hj⟩ := arr_some_ne ne
    exact hn j x hj
  · rintro ⟨_, _ | x⟩
    · exact (ite_eq_left rfl).symm
    · by_cases hx : w x = 0 <;> simp [arr, set, ht, hx]

lemma k_fwd (hg : g.In s) (hh : h.In s) (e : g.X → h.X)
    (rel : ∀ a i j, g.view.rel a i j ↔ h.view.rel a (e i) (e j))
    (eqw : ∀ i, g.s i = h.s (e i))
    (get : ∀ j i, g.T j i = h.T j (e i))
    (cover : ∀ j i, h.T j i ≠ 0 → ∃ x, e x = i) :
    Gets C r s 0 g h :=
  k_piece1 hg hh id e rel (by simp [eqw]) get
    (fun _ i _ => ⟨i, rfl⟩) (fun j i h _ => cover j i h)

lemma k_rev (hg : g.In s) (hh : h.In s) (e : h.X → g.X)
    (rel : ∀ a i j, g.view.rel a (e i) (e j) ↔ h.view.rel a i j)
    (eqw : ∀ i, g.s (e i) = h.s i)
    (get : ∀ j i, g.T j (e i) = h.T j i)
    (cover : ∀ j i, g.T j i ≠ 0 → ∃ x, e x = i) :
    Gets C r s 0 g h :=
  k_piece1 hg hh e id rel (by simp [eqw]) get cover (fun _ i _ _ => ⟨i, rfl⟩)

lemma k_recog (p : Gets C r s c g h) {g' h' : Gen K R}
    (e : g'.X ≃ g.X) (f : h'.X ≃ h.X) (he : Iso g' g e) (hf : Iso h' h f) :
    Gets C r s c g' h' :=
  ((k_iso (p.outIn.iso he.symm) he).k_then p).k_through (k_iso p.inIn hf.symm)

end Gets
end Gen

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTGetsMono

/- HW.T.Gets.Product -/
noncomputable section FromHWTGetsProduct

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open scoped Classical

variable {K R D X : Type} [Field K] [Finite R] [Finite D] [Finite X]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g h : Gen K R} {c d : ℝ}

namespace Ctx

def tensorIn (g : Gen K R) (A : Matrix X (R × D) K) :
    Matrix (X × Option g.X) D K :=
  Matrix.of fun i j => i.2.elim 0 fun x => ∑ᶠ k, A i.1 (k, j) * g.T k x

def tensorElse (g : Gen K R) (B : X → K) (i : X × Option g.X) :=
  if i.2 = none then B i.1 else 0

lemma test_prod (P : Price Site C) (r : ℝ) (s : Finset Plane)
    (V : View Site X) u A B (g : Gen K R) (j : Gen K D) c :
    test P r s V u A B (g.prod j) c =
    test P r s (vw r s V g) (wgt u g 0) (tensorIn g A) (tensorElse g B) j c := by
  let e : X × Option (g.prod j).X → (X × Option g.X) × Option j.X :=
    fun i => ((i.1, i.2.map Prod.fst), i.2.map Prod.snd)
  rw [test_eq, test_eq]
  refine P.sc_embed e ?_ ?_ ?_ ?_ ?_
  · rintro ⟨_, _ | ⟨_, _⟩⟩ ⟨_, _ | ⟨_, _⟩⟩
      <;> simp [e, prod]
    grind
  · rintro a ⟨_, _ | ⟨_, _⟩⟩ ⟨_, _ | ⟨_, _⟩⟩
      <;> simp [vw, opt_rel, opRel, e, prod, and_assoc, forall_and]
  · rintro ⟨_, _ | ⟨_, _⟩⟩ <;> simp [wgt, e, prod, add_assoc]
  · let := Fintype.ofFinite R
    let := Fintype.ofFinite D
    rintro ⟨_, _ | ⟨_, _⟩⟩
    · simp [arr, e, tensorElse, prod]
    · simp [arr, e, tensorIn, prod, finsum_eq_sum_of_fintype, Fintype.sum_prod_type_right,
        Finset.sum_mul, mul_assoc]
  · rintro ⟨⟨_, _ | _⟩, _ | _⟩ h
    · exact ⟨(_, none), rfl⟩
    · simp [arr, tensorIn] at h
    · simp [arr, tensorElse] at h
    · exact ⟨(_, some (_, _)), rfl⟩

omit [Finite R] [Finite D] in
lemma swap (g : Gen K R) (j : Gen K D) :
    Iso (g.prod j) ((j.prod g).rows Prod.swap) (Equiv.prodComm g.X j.X) where
  rel _ _ _ := and_comm
  s _ := add_comm ..
  tensor _ _ := mul_comm ..

end Ctx

open Ctx

namespace Gets

lemma k_prodR (hg : g.In s) {j k : Gen K D} (q : Gets C r s c j k) :
    Gets C r s c (g.prod j) (g.prod k) := by
  refine ⟨hg.prod q.outIn, hg.prod q.inIn, ?_⟩
  intro P X _ V u hv hu A B t ht a
  replace hg := hg.mono ht
  rw [test_prod, test_prod]
  exact q.bound P (Ctx.sep hv hg _) (hwgt hu hg ..) _ _ ht _

lemma k_prodL (p : Gets C r s c g h) {j : Gen K D} (hj : j.In s) :
    Gets C r s c (g.prod j) (h.prod j) :=
  ((k_prodR hj p).k_rows Prod.swap).k_recog _ _ (swap ..) (swap ..)

lemma k_prod (p : Gets C r s c g h) {j k : Gen K D} (q : Gets C r s d j k) :
    Gets C r s (c + d) (g.prod j) (h.prod k) :=
  (p.k_prodL q.outIn).k_trans (k_prodR p.inIn q)

end Gets

variable {I : Type} [Fintype I] {B : I → Type}

namespace Ctx

def kpi (g : ∀ i, Gen K (B i)) : Gen K (∀ i, B i) where
  X := ∀ i, (g i).X
  view := View.pi fun i => (g i).view
  sep := fun _ _ h => funext fun i => (g i).sep fun a => h a i
  s x := ∑ i, (g i).s (x i)
  hs := View.Score.pi fun i => (g i).hs
  T := Matrix.of fun y x => ∏ i, (g i).T (y i) (x i)

lemma kpi_in {g : ∀ i, Gen K (B i)} (hg : ∀ i, (g i).In s) : (kpi g).In s := by
  rintro a ⟨x, y, h⟩; obtain ⟨i, h⟩ := not_forall.mp h
  exact hg i ⟨_, _, h⟩

lemma kpi_split (g : ∀ i, Gen K (B i)) (i) :
    Iso (kpi g)
      (((g i).prod (kpi fun j : {j // j ≠ i} => g j)).rows (Equiv.piSplitAt i B))
      (Equiv.piSplitAt i (fun j => (g j).X)) where
  s _ := Fintype.sum_eq_add_sum_subtype_ne _ i
  tensor _ _ := Fintype.prod_eq_mul_prod_subtype_ne _ i
  rel _ _ _ := by
    refine ⟨fun r => ⟨r i, fun j => r j⟩, fun r j => ?_⟩
    by_cases e : j = i
    · subst j; exact r.1
    · exact r.2 ⟨j, e⟩

end Ctx

lemma Gets.k_pi {I : Type} [Fintype I] {B : I → Type} [∀ i, Finite (B i)]
    {g h : ∀ i, Gen K (B i)} {c : I → ℝ}
    (p : ∀ i, Gets C r s (c i) (g i) (h i)) :
    Gets C r s (∑ i, c i) (kpi g) (kpi h) := by
  rcases isEmpty_or_nonempty I with hem | ⟨⟨i⟩⟩
  · rw [show h = g by ext i; exact isEmptyElim i, Fintype.sum_empty]
    exact Gets.k_refl (kpi_in fun i => isEmptyElim i)
  rw [Fintype.sum_eq_add_sum_subtype_ne c i]
  exact (((p i).k_prod (Gets.k_pi (fun j : {j // j ≠ i} => p j))).k_rows _).k_recog
    _ _ (kpi_split g i) (kpi_split h i)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

end Gen

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTGetsProduct

/- HW.T.Score.Slot -/
noncomputable section FromHWTScoreSlot

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

open scoped Kronecker

variable {X Y Z : Type} [Finite X] [Finite Y] [Finite Z]

namespace Price

variable (P : Price E C)

lemma sc_pad {V : View E Z} (hv : V.Separates) (u : V.Space → ℝ)
    (W : View E X) (s : X → ℝ)
    (T : Z × X → K) {U : V.Space × X → K}
    (eqn : ∀ z x, U (V.encode z, x) = T (z, x))
    (off : ∀ z ∉ Set.range V.encode, ∀ x, U (z, x) = 0) :
    P.score (V.prod W) (pairScore (u ∘ V.encode) s) T =
    P.score (V.layout.view.prod W) (pairScore u s) U := by
  refine P.sc_embed (fun i => (V.encode i.1, i.2)) ?_
    (by simp) (fun _ _ => rfl) (fun _ => (eqn ..).symm) ?_
  · exact fun _ _ e => Prod.ext (hv.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  · rintro ⟨z, x⟩ h
    obtain ⟨z, rfl⟩ : z ∈ Set.range V.encode := by_contra fun n => h (off _ n _)
    exact ⟨(z, x), rfl⟩

lemma sc_slot {V : View E Z} (hv : V.Separates) {u} (hu : V.Score u)
    {L : Layout E X} {M : Layout E Y} {s : X → ℝ} {t : Y → ℝ}
    (hs : L.view.Score s) (ht : M.view.Score t)
    {A : Matrix Y X K} (h : IsLocal L M A) {T : Z × X → K} {U : Z × Y → K}
    (eqn : ∀ z y, U (z, y) = mv A (fun x => T (z, x)) y) :
    P.score (V.prod M.view) (pairScore u t) U ≤
      P.score (V.prod L.view) (pairScore u s) T + C.toll s t A := by
  obtain ⟨w, hw, rfl⟩ := hu.extend_layout
  let I : Matrix V.Space V.Space K := 1
  let F (i : V.Space × X) := V.expand (fun z => T (z, i.2)) i.1
  have in_ok (z x) : F (V.encode z, x) = T (z, x) := hv.expand_encode ..
  have in_off (z) (hz : z ∉ Set.range V.encode) (x) : F (z, x) = 0 := V.expand_of_notMem _ hz
  rw [P.sc_pad hv _ _ _ T in_ok in_off,
    P.sc_pad hv _ _ _ U (U := mv (I ⊗ₖ A) F)]
  · refine (P.sc_mv (L := V.layout.prod L) (M := V.layout.prod M)
      (s := pairScore w s) (t := pairScore w t) (hw.prod hs) (hw.prod ht)
      ((IsLocal.one V.layout).kron h) F).trans (add_le_add le_rfl ?_)
    rw [C.toll_kron]; exact add_le_of_nonpos_left (C.toll_one _)
  · intro z y; rw [eqn, mv_kron]; simp [I, in_ok]
  · intro z hz y; rw [mv_kron]; simp [I, in_off z hz, ← Pi.zero_def, mv_zero]

end Price

lemma soft_option {I : Type} [Fintype I] (w : ℝ) (f : Option I → WithBot ℝ) :
    soft w f = soft w (fun b : Bool => if b then f none else soft w (f ∘ some)) := by
  by_cases h : w = 0
  · subst w
    apply eq_of_forall_ge_iff
    simp [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_zero, Finset.sup_le_iff, Option.forall]
  apply ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_injective (inv_ne_zero h)
  apply ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_injective
  rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_soft h, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_soft h, Fintype.sum_option, Fintype.sum_bool]
  simp [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_soft h]

def opMat (A : Matrix Y X K) : Matrix (Option Y) (Option X) K :=
  Matrix.of fun
    | none, none => 1
    | some y, some x => A y x
    | _, _ => 0

omit [Finite Y] in
lemma op_none (A : Matrix Y X K) (T) : mv (opMat A) T none = T none := by
  let := Fintype.ofFinite X
  simp [mv_apply, Fintype.sum_option, opMat]

omit [Finite Y] in
lemma op_some (A : Matrix Y X K) (T) y :
    mv (opMat A) T (some y) = mv A (T ∘ some) y := by
  let := Fintype.ofFinite X
  simp [mv_apply, Fintype.sum_option, opMat]

def opWgt (s : X → ℝ) (a : ℝ) (i : Option X) := i.elim 0 (fun x => s x + a)

namespace Tariff

variable (C : Tariff K)

lemma marks_op (s : X → ℝ) (a : ℝ) T :
    C.marks (opWgt s a) T = soft C.c (fun b : Bool =>
      if b then C.scalar (T none) else C.marks s (T ∘ some) + ↑a) := by
  let := Fintype.ofFinite X
  rw [marks_eq, soft_option]
  refine soft_congr fun b => ?_
  cases b
  · simp [marks_eq, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const, Function.comp_def, opWgt, add_assoc]
  · simp [opWgt]

lemma toll_op {s : X → ℝ} {t : Y → ℝ} {A : Matrix Y X K} {c : ℝ}
    (h : C.toll s t A ≤ ↑c) (a : ℝ) :
    C.toll (opWgt s a) (opWgt t (a - c)) (opMat A) ≤ 0 := by
  refine (C.toll_le_iff ..).mpr fun T => ?_
  rw [add_zero, marks_op, marks_op]
  refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun b => ?_
  rw [op_none, show mv (opMat A) T ∘ some = mv A (T ∘ some) from funext (op_some A T)]
  split
  · exact le_rfl
  · refine (add_le_add ((C.marks_mv s t A _).trans (add_le_add le_rfl h)) le_rfl).trans ?_
    rw [add_assoc, ← WithBot.coe_add, add_comm c, sub_add_cancel]

end Tariff

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScoreSlot

/- HW.T.Gets.Atom -/
noncomputable section FromHWTGetsAtom

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K R X Y : Type} [Field K] [Finite R] [Finite X] [Finite Y]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g h : Gen K R} {c : ℝ}

namespace Ctx

def atom (a : Plane) (w : X → ℝ) (T : Matrix R X K) : Gen K R where
  X := X
  view := View.atom a X
  sep := View.separates_atom ..
  s := w
  hs := .site a fun _ _ e => congrArg _ (e rfl)
  T := T

omit [Field K] [Finite R] in
lemma atomIn {a} (ha : a ∈ live s) (w : X → ℝ) (T : Matrix R X K) :
    (atom a w T).In s := by
  rintro b ⟨x, y, n⟩
  have e : b = a := by_contra fun k => n (fun he => (k he).elim)
  rw [e]; exact ha

def flag := wire K Unit 0

lemma flagIn : (flag (K := K)).In s := in_wire (by simp)

def liveArr (A : Matrix X R K) (B : X → K) (g : Gen K R)
    (i : (X × Option Unit) × Option g.X) :=
  if i.1.2 = i.2.map (fun _ => ()) then arr A B g (i.1.1, i.2) else 0

lemma test_atom (P : Price Site C) (r : ℝ) (s : Finset Plane)
    (V : View Site X) u A B {a} (ha : a ∈ live s) (w : Y → ℝ) (T : Matrix R Y K) c :
    test P r s V u A B (atom a w T) c =
      P.score ((vw r s V (flag (K := K))).prod (View.atom (cloud r a) (Option Y)))
        (pairScore (wgt u (flag (K := K)) 0) (opWgt w c)) (liveArr A B (atom a w T)) := by
  rw [test_eq]
  refine P.sc_embed (fun i => ((i.1, i.2.map (fun _ => ())), i.2))
    (Function.LeftInverse.injective (g := fun i => (i.1.1, i.2)) (fun _ => rfl))
    ?_ ?_ (fun _ => (ite_eq_left rfl).symm) ?_
  · rintro b ⟨_, _ | x⟩ ⟨_, _ | y⟩
    · simp [vw]
      exact fun _ => View.refl ..
    · exact ⟨fun h => ⟨h, fun e => False.elim (opt_rel.mp (h.2 a e.symm) ha)⟩,
        fun h => h.1⟩
    · exact ⟨fun h => ⟨h, fun e => False.elim (opt_rel.mp (h.2 a e.symm) ha)⟩,
        fun h => h.1⟩
    · constructor
      · rintro ⟨e, h⟩
        exact ⟨⟨e, fun _ _ _ _ => rfl⟩,
          fun f => congrArg some (opt_rel.mp (h a f.symm) ha rfl)⟩
      · rintro ⟨⟨e, _⟩, h⟩
        refine ⟨e, ?_⟩
        rintro _ f _ rfl
        exact Option.some.inj (h f.symm)
  · rintro ⟨_, _ | _⟩ <;> simp [wgt, pairScore, atom, flag, wire, opWgt]
    exact fun _ => rfl
  · rintro ⟨⟨z, f⟩, y⟩ ne
    have e : f = y.map (fun _ => ()) := by_contra fun n => ne (ite_eq_right n)
    subst f; exact ⟨(z, y), rfl⟩

lemma slotScore (a : Site) (w : X → ℝ) :
    (Layout.atom a X).view.Score w :=
  .site a fun _ _ e => congrArg _ (e rfl)

end Ctx

open Ctx

namespace Gets

lemma k_atom {a} (ha : a ∈ live s)
    {u : X → ℝ} {v : Y → ℝ} {T : Matrix R X K} {U : Matrix R Y K}
    {M : Matrix Y X K} (h : C.toll u v M ≤ ↑c)
    (get : ∀ i y, U i y = mv M (T i) y) :
    Gets C r s c (atom a v U) (atom a u T) := by
  refine ⟨atomIn ha .., atomIn ha .., ?_⟩
  intro P Z _ V w hv hw A B t ht d
  replace ha := live_mono ht ha
  rw [test_atom _ _ _ _ _ _ _ ha, test_atom _ _ _ _ _ _ _ ha]
  refine (P.sc_slot (Ctx.sep hv flagIn _) (hwgt hw flagIn ..)
    (slotScore _ (opWgt u d)) (slotScore (cloud r a) _)
    (IsLocal.atom _ (opMat M)) (T := liveArr A B (atom a u T)) ?_).trans
      (add_le_of_nonpos_right (C.toll_op h d))
  rintro ⟨z, f⟩ (_ | y)
  · rw [op_none]; rfl
  · let := Fintype.ofFinite R
    let := Fintype.ofFinite X
    rw [op_some]
    cases f
    · simp [liveArr, atom, Function.comp_def, mv_apply]
    · rename_i flagVal
      cases flagVal
      suffices ∑ j, ∑ x, A z j * (M y x * T j x) =
          ∑ x, ∑ j, M y x * (A z j * T j x) from by
        simpa [liveArr, flag, wire, atom, arr, get, finsum_eq_sum_of_fintype, mv_apply,
          Finset.mul_sum] using this
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      exact mul_left_comm ..

lemma k_scale (hg : g.In s) (a : K) (hc : C.scalar a ≤ ↑c) :
    Gets C r s c (g.set (a • g.T)) g := by
  let f (a : K) := atom 0 0 (Matrix.of fun _ _ : Unit => a)
  have h := (C.feeOp_diagonal (fun _ : Unit => hc))
  rw [C.feeOp_eq] at h
  have p : Gets C r s c (f a) (f 1) :=
    k_atom (zero_live _) h (by intro i y; rw [mv_diagonal]; exact (mul_one _).symm)
  refine ((p.k_prodL hg).k_rows (fun i => ((), i))).k_recog
    (Equiv.uniqueProd g.X Unit).symm (Equiv.uniqueProd g.X Unit).symm ?_ ?_
  · exact ⟨fun _ _ _ => (and_iff_right (by exact fun _ => rfl)).symm,
      fun _ => (zero_add _).symm, fun _ _ => rfl⟩
  · exact ⟨fun _ _ _ => (and_iff_right (by exact fun _ => rfl)).symm,
      fun _ => (zero_add _).symm, fun _ _ => (one_mul _).symm⟩

lemma k_piece (hg : g.In s) (hh : h.In s)
    {Z : Type} (x : Z → g.X) (y : Z → h.X) (a : K)
    (rel : ∀ t i j, g.view.rel t (x i) (x j) ↔ h.view.rel t (y i) (y j))
    (cost : ∀ i, C.scalar a + ↑(g.s (x i)) ≤ ↑(h.s (y i) + c))
    (get : ∀ j i, g.T j (x i) = a * h.T j (y i))
    (cover : ∀ j i, g.T j i ≠ 0 → i ∈ Set.range x)
    (box : ∀ j i, h.T j i ≠ 0 → (∀ t, ∃ z, h.view.rel t i (y z)) → i ∈ Set.range y) :
    Gets C r s c g h := by
  cases hd : C.scalar a with
  | bot =>
      refine k_zero hg hh ?_ _
      ext j i
      by_contra n
      obtain ⟨i, rfl⟩ := cover j i n
      exact n ((get ..).trans (by rw [(C.scalar_eq_bot).mp hd, zero_mul]; rfl))
  | coe d =>
      rw [← sub_add_cancel c d]
      refine k_trans ?_ (k_scale hh a hd.le)
      refine k_piece1 hg ?_ x y rel ?_ get cover ?_
      · exact hh
      · intro j i _
        specialize cost i
        rw [hd, ← WithBot.coe_add, WithBot.coe_le_coe] at cost
        change _ ≤ h.s (y i) + _
        linarith
      · exact fun j i ne => box j i (right_ne_zero_of_mul (show a * h.T j i ≠ 0 from ne))

end Gets
end Gen

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTGetsAtom
