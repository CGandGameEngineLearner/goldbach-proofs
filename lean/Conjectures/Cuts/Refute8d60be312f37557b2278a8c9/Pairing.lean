import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Radii2
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Stacks

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Moment.Glue -/
noncomputable section FromC02MomentGlue

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Moment

open PP Conjectures.Bsd.SeedC03.HeckeWeil.G Layout
open scoped ENNReal

variable {ι : Type 1} {τ : Type} {X Y : Tile ι τ}

abbrev Scale (X Y : Tile ι τ) := ∀ ⦃A L⦄, X A L → Y A L → ℝ≥0∞

namespace Scale

def rev (r : Scale X Y) : Scale Y X := fun _ _ y x => r x y

def rank (r : Scale X Y) : Rank X := fun {_ _} x => r x (Y _ _).o

def Orth {A L} (x : X A L) (y : Y A L) : Prop :=
  ∃ B C, ∃ e : Mat B A, ∃ f : Mat C A,
    (Mat.comp e.tr f) = 0 ∧ (∃ x₀, x = X.push e x₀) ∧ (∃ y₀, y = Y.push f y₀)

structure Laws [Nonempty ι] (r : Scale X Y) (J : ℝ) : Prop where
  mono {A L} {x x' : X A L} {y y' : Y A L} (hx : x ≤ x') (hy : y ≤ y') : r x y ≤ r x' y'
  lift_left {A L} (x : X A L) (y : Y A L) (s) :
    r (X.lift x s) y = ENNReal.ofReal (Real.exp (s / J)) * r x y
  lift_right {A L} (x : X A L) (y : Y A L) (s) :
    r x (Y.lift y s) = ENNReal.ofReal (Real.exp (s / J)) * r x y
  rel {A L M} (f : Hom L M) (x : X A L) (y : Y A L) : r (X.rel f x) (Y.rel f y) = r x y
  adj {A B L} (h : Bal A B) (f : Mat A B) (x : X A L) (y : Y B L) :
    r (X.push f x) y = r x (Y.push f.tr y)
  block {A L} (x x' : X A L) (y y' : Y A L) (h : Orth x y') :
    r x y + r x' y' ≤ r (x ⊔ x') (y ⊔ y')
  diag {A L} (x x' : X A L) (y y' : Y A L) (h : Orth x y') (h' : Orth x' y) :
    r (x ⊔ x') (y ⊔ y') = r x y + r x' y'

end Scale

structure Glue (X Y : Tile ι τ) where
  desk (A L) : Desk (X A L) (Y A L)

variable [Nonempty ι]

namespace Glue

variable (D : Glue X Y)

def rev : Glue Y X := ⟨fun A L => (D.desk A L).rev⟩

def env : Env X where
  Q x := (D.desk _ _).Q x (Y _ _).o
  Gen := (D.desk _ _).Gen

def scale (J : ℝ) : Scale X Y :=
  fun {A L} x y => ENNReal.ofReal (mass A) * (D.desk A L).Q x y J

structure Laws : Prop where
  scale {J} (hJ : 0 < J) : (D.scale J).Laws J
  origin {J} (hJ : 0 < J) (A L) :
    (D.desk A L).Q (X A L).o (Y A L).o J = 1
  anti {A L J J'} (hJ : 0 < J) (hJJ' : J ≤ J') {x y t} :
    (D.desk A L).Q x y J ≤ ENNReal.ofReal (Real.exp (t / J)) →
    (D.desk A L).Q x y J' ≤ ENNReal.ofReal (Real.exp (t / J'))
  half {A L J} (hJ : 0 < J) (x y) :
    (D.desk A L).Q x y J ≤ max ((D.desk A L).Q x (Y A L).o (J / 2))
      ((D.desk A L).Q (X A L).o y (J / 2))
  ten {A B L M J} (hJ : 0 < J) {x y a b}
      (h : (D.desk A L).Q x y J ≠ ⊤) (h' : (D.desk B M).Q a b J ≠ ⊤) :
    (D.desk _ _).Q (X.ten x a) (Y.ten y b) J = (D.desk A L).Q x y J * (D.desk B M).Q a b J

structure Full : Prop where
  rev : D.rev.Laws
  desk (A L) : (D.desk A L).Laws
  env : D.env.Laws
  Q_iso {A B L J} (hJ : 0 < J) (e : Iso A B) (x y) :
    (D.desk B L).Q (X.push e.hom x) (Y.push e.inv.tr y) J = (D.desk A L).Q x y J
  Q_gate {A B : Rows ι} {L J} (hJ : 0 < J) (g : A.Gate B) (x y) :
    (D.desk B L).Q (X.push (.gate g) x) (Y.push (.gate g) y) J = (D.desk A L).Q x y J
  Q_stack {A L J} (hJ : 0 < J) (I : Slots) (x : I → X A L) (y : I → Y A L) :
    Fintype.card I * (D.desk _ _).Q (X.stack I x) (Y.stack I y) J =
      ∑ j, (D.desk A L).Q (x j) (y j) J
  align_rel {A L M} (f : Hom L M) {x y} (p : (D.desk A L).Align x y) :
    (D.desk A M).Align (X.rel f x) (Y.rel f y)
  align_gate {A B : Rows ι} {L} (g : A.Gate B) {x y} (p : (D.desk A L).Align x y) :
    (D.desk B L).Align (X.push (.gate g) x) (Y.push (.gate g) y)
  align_ten {A B L M} {x y a b} (p : (D.desk A L).Align x y) (p' : (D.desk B M).Align a b) :
    (D.desk _ _).Align (X.ten x a) (Y.ten y b)
  align_stack {A L} (I : Slots) (x : I → X A L) (y : I → Y A L)
      (p : ∀ j, (D.desk A L).Align (x j) (y j)) :
    (D.desk _ _).Align (X.stack I x) (Y.stack I y)
  realize : ∃ (W : Web (realm ι τ)) (_ : Lat W) (_ : AllTight W) (_ : Mark.Loose W),
      ∃ pt : Realizer X W,
        Works D.env pt ∧ TrivialCenter W ∧
        (∀ A L, (D.desk A L).Match (@pt A L)) ∧
        CubeLimit (F := realm ι τ)
          (X := fun a => X a.1 a.2) (Y := fun a => Y a.1 a.2)
          (fun a => D.desk a.1 a.2) (fun _ => X.ten) (W := W) (fun _ x => pt x)

end Glue

end Conjectures.Bsd.BookModel.Moment

namespace Conjectures.Bsd.BookModel.Moment.Glue

open PP

class API : Prop where
  rev {ι : Type 1} [Nonempty ι] {τ : Type} {X Y : Tile ι τ} {r : Scale X Y} {J}
      (h : r.Laws J) : r.rev.Laws J
  isRank {ι : Type 1} [Nonempty ι] {τ : Type} {X Y : Tile ι τ} {r : Scale X Y} {J}
      (h : r.Laws J) : IsRank X J r.rank
  full {ι : Type 1} [Nonempty ι] {τ : Type} {X Y : Tile ι τ} {D : Glue X Y}
      (h : D.Laws) : D.Full

end Conjectures.Bsd.BookModel.Moment.Glue

end
end
end FromC02MomentGlue

/- C02.Moment.Scale -/
noncomputable section FromC02MomentScale

section
noncomputable section
namespace Conjectures.Bsd.BookModel.Moment

open PP Conjectures.Bsd.SeedC03.HeckeWeil.G Layout
open scoped ENNReal

variable {ι : Type 1} {τ : Type} {X Y : Tile ι τ}
variable {A B : Rows ι} {L : Layout τ}

namespace Scale

lemma Orth.symm {x : X A L} {y : Y A L} (h : Orth x y) : Orth y x := by
  obtain ⟨_,_,e,f,h,he,hf⟩ := h
  exact ⟨_,_,f,e,by simpa using congrArg Mat.tr h, hf, he⟩

lemma Orth.inl_inr (x : X A L) (y : Y B L) :
    Orth (A := A.sum B) (X.push .inl x) (Y.push .inr y) :=
  ⟨_,_,.inl,.inr, Mat.fst_inr, ⟨_,rfl⟩, ⟨_,rfl⟩⟩

namespace Laws
variable [Nonempty ι] {r : Scale X Y} {J} (h : r.Laws J)
include h

lemma adj' (hab : Bal A B) (f : Mat A B) (x : X B L) (y : Y A L) :
    r x (Y.push f y) = r (X.push f.tr x) y :=
  (h.adj hab.symm f.tr x y).symm

lemma rev : r.rev.Laws J where
  mono hy hx := h.mono hx hy
  lift_left y x := h.lift_right x y
  lift_right y x := h.lift_left x y
  rel f y x := h.rel f x y
  adj hab f y x := h.adj' hab f x y
  block y y' x x' ho := by
    rw [add_comm, sup_comm y, sup_comm x]
    exact h.block x' x y' y ho.symm
  diag y y' x x' ho ho' := h.diag x x' y y' ho'.symm ho.symm

lemma both (hab : Bal A B) {f g : Mat A B} (hg : (Mat.comp g.tr f) = .id)
    (x : X A L) (y : Y A L) : r (X.push f x) (Y.push g y) = r x y := by
  rw [h.adj' hab, ← X.push_comp, hg, X.push_id]

lemma iso (e : Iso A B) (x : X A L) (y : Y A L) :
    r (X.push e.hom x) (Y.push e.inv.tr y) = r x y :=
  h.both e.bal (g := e.inv.tr) (f := e.hom) e.inv_hom x y

lemma gate (g : A.Gate B) (x : X A L) (y : Y A L) :
    r (X.push (.gate g) x) (Y.push (.gate g) y) = r x y := by
  have k := h.iso (.gate g) x y
  rw [Iso.gate_hom, Iso.gate_inv, Mat.tr_gate] at k
  exact k

lemma inl (hab : Bal A B) (x : X A L) (y : Y A L) :
    r (A := A.sum B) (X.push .inl x) (Y.push .inl y) = r x y :=
  h.both hab.left.symm (g := .inl) (f := .inl) Mat.fst_inl x y

lemma inr (hab : Bal A B) (x : X B L) (y : Y B L) :
    r (A := A.sum B) (X.push .inr x) (Y.push .inr y) = r x y :=
  h.both hab.right.symm (g := .inr) (f := .inr) Mat.snd_inr x y

lemma sum (hab : Bal A B) (x : X A L) (z : X B L) (y : Y A L) (w : Y B L) :
    r (X.sum x z) (Y.sum y w) = r x y + r z w := by
  rw [Tile.sum, Tile.sum, h.diag _ _ _ _ (Orth.inl_inr x w) (Orth.inl_inr y z).symm,
    h.inl hab, h.inr hab]

lemma stack (I : Slots) (x : I → X A L) (y : I → Y A L) :
    r (X.stack I x) (Y.stack I y) = ∑ i, r (x i) (y i) := by
  induction I using slots_induction with
  | base I e => rw [slots_base I e, X.stack_base I _ e, Y.stack_base I _ e, h.gate]
  | step I K e ih =>
    rw [slots_step I K e, X.stack_step I K _ e, Y.stack_step I K _ e, h.gate,
      h.sum (bal_array K A), ih]

lemma triangular (hab : Bal A B) (x : X A L) (z : X (A.sum B) L)
    (y : Y A L) (w : Y B L) :
    r x y + r (X.push .snd z) w ≤ r (X.push .inl x ⊔ z) (Y.sum y w) := by
  have H := h.block _ z (Y.push .inl y) _ (Orth.inl_inr x w)
  rw [h.inl hab, h.adj' hab.right.symm] at H
  exact H

lemma isRank : IsRank X J r.rank where
  mono hx := h.mono hx le_rfl
  push hab f x := (h.adj hab f x _).trans_le (h.mono le_rfl (Y.push_o _ _))
  rel g x := by unfold rank; rw [← Y.rel_o _ g, h.rel]
  lift x t := h.lift_left x _ t
  sum hab x y := by unfold rank; rw [← Y.sum_o, h.sum hab]
  triangular hab x y := by unfold rank; rw [← Y.sum_o]; exact h.triangular hab x y _ _

private lemma folded (a b : X A L) (y : Y A L) :
    r (X.sum a b) (Y.push (Mat.inl + Mat.inr) y) = r (a ⊔ b) y := by
  rw [h.adj' (Bal.refl A).left.symm, Mat.tr_add]
  change r (X.push (Mat.fst + Mat.snd) _) _ = _
  simp [X.push_sum, X.push_id]

lemma sub_left (a b : X A L) (y : Y A L) : r (a ⊔ b) y ≤ r a y + r b y := by
  rw [← h.folded, ← h.sum .rfl]
  exact h.mono le_rfl (Y.push_add _ _ _)

lemma exchange {a b x : X A L} {u v y : Y A L}
    (ha : x ≤ a) (hb : x ≤ b) (hu : y ≤ u) (hv : y ≤ v) :
    r x v + r (a ⊔ b) y ≤ r a u + r b v := by

  let e : Mat A (A.sum A) := Mat.pair ((-1 : ℚ) • .id) .id
  let f : Mat A (A.sum A) := Mat.inl + Mat.inr
  have hre : (Mat.comp Mat.snd e) = .id := Mat.snd_pair ..
  have hfe : (Mat.comp f.tr e) = 0 := by
    change (Mat.comp (Mat.fst + Mat.snd) e) = 0
    rw [Mat.add_comp, hre, Mat.fst_pair, neg_one_smul, neg_add_cancel]
  have hx : X.push e x ≤ X.sum a b :=
    (X.push_pair_le _ _ _).trans <|
      X.sum_mono ((X.push_scalar (-1) _).trans ha) ((X.push_id _).trans_le hb)
  have hy : Y.push f y ≤ Y.sum u v :=
    (Y.push_add _ _ _).trans (Y.sum_mono hu hv)
  have ho : Orth (Y.push f y) (X.push e x) :=
    ⟨_,_,f,e,hfe, ⟨_,rfl⟩, ⟨_,rfl⟩⟩
  rw [← h.both (Bal.refl A).left.symm (f := e) (g := .inr) hre x v, ← h.folded,
    ← h.sum .rfl a b]
  exact (h.block _ _ _ _ ho.symm).trans
    (h.mono (sup_le hx le_rfl) (sup_le le_sup_right hy))

lemma dim_left {x x' : X A L} (hx : x ≤ x') (a : X A L) (y : Y A L) :
    r (x' ⊔ a) y + r x y ≤ r (x ⊔ a) y + r x' y := by
  have k := h.exchange (b := x ⊔ a) (y := y) hx le_sup_left le_rfl le_rfl
  rw [← sup_assoc, sup_eq_left.mpr hx] at k
  rw [add_comm, add_comm (r (x ⊔ a) y)]; exact k

lemma super {x x' : X A L} {y y' : Y A L} (hx : x ≤ x') (hy : y ≤ y') :
    r x y' + r x' y ≤ r x y + r x' y' := by
  simpa only [sup_eq_right.mpr hx] using h.exchange le_rfl hx le_rfl hy

end Scale.Laws

namespace Glue

variable [Nonempty ι] {D : Glue X Y}

def μ (A : Rows ι) : ℝ≥0∞ := ENNReal.ofReal (mass A)

lemma μ_ne (A : Rows ι) : μ A ≠ 0 := (ENNReal.ofReal_pos.mpr (mass_pos A)).ne'
lemma μ_finite (A : Rows ι) : μ A ≠ ⊤ := ENNReal.ofReal_ne_top

lemma μ_sum (A B : Rows ι) : μ (A.sum B) = μ A + μ B := by
  unfold μ; rw [mass_sum, ENNReal.ofReal_add (mass_pos _).le (mass_pos _).le]

lemma μ_real (A : Rows ι) : (μ A).toReal = mass A := ENNReal.toReal_ofReal (mass_pos A).le

lemma μ_eq_cancel (A : Rows ι) {a b} (h : μ A * a = μ A * b) : a = b :=
  (ENNReal.mul_right_inj (μ_ne A) (μ_finite A)).mp h

lemma μ_le_cancel (A : Rows ι) {a b} (h : μ A * a ≤ μ A * b) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_right (μ_ne A) (μ_finite A)).mp h

lemma scale_eq (D : Glue X Y) (J) (x : X A L) (y : Y A L) :
    D.scale J x y = μ A * (D.desk A L).Q x y J := rfl

namespace Laws
variable {J : ℝ} (h : D.Laws)
include h

lemma rev : D.rev.Laws where
  scale hJ := (h.scale hJ).rev
  origin hJ := h.origin hJ
  anti hJ hJJ' := h.anti hJ hJJ'
  half hJ x y := (h.half hJ y x).trans_eq (max_comm ..)
  ten hJ _ _ _ _ hx hy := h.ten hJ hx hy

lemma desk (A : Rows ι) (L : Layout τ) : (D.desk A L).Laws where
  origin hJ := h.origin hJ A L
  anti hJ := h.anti hJ
  half hJ := h.half hJ
  lift_left hJ x y s := by
    apply μ_eq_cancel A; rw [mul_left_comm (μ A)]
    exact (h.scale hJ).lift_left x y s
  lift_right hJ x y s := by
    apply μ_eq_cancel A; rw [mul_left_comm (μ A)]
    exact (h.scale hJ).lift_right x y s
  mono hJ _ _ _ _ hx hy := μ_le_cancel A ((h.scale hJ).mono hx hy)
  sub_left hJ x a y := by
    apply μ_le_cancel A; rw [mul_add]; exact (h.scale hJ).sub_left x a y
  sub_right hJ x y b := by
    apply μ_le_cancel A; rw [mul_add]; exact (h.scale hJ).rev.sub_left y b x
  dim_left hJ _ _ hx a y := by
    apply μ_le_cancel A; rw [mul_add, mul_add]; exact (h.scale hJ).dim_left hx a y
  dim_right hJ x _ _ hy b := by
    apply μ_le_cancel A; rw [mul_add, mul_add]; exact (h.scale hJ).rev.dim_left hy b x
  super hJ _ _ _ _ hx hy := by
    apply μ_le_cancel A; rw [mul_add, mul_add]; exact (h.scale hJ).super hx hy

lemma Q_iso (hJ : 0 < J) (e : Iso A B) (x : X A L) (y : Y A L) :
    (D.desk B L).Q (X.push e.hom x) (Y.push e.inv.tr y) J = (D.desk A L).Q x y J := by
  apply μ_eq_cancel B
  rw [← scale_eq, show μ B = μ A by unfold μ; rw [e.mass_eq]]
  exact (h.scale hJ).iso e x y

lemma Q_gate (hJ : 0 < J) (g : A.Gate B) (x : X A L) (y : Y A L) :
    (D.desk B L).Q (X.push (.gate g) x) (Y.push (.gate g) y) J =
      (D.desk A L).Q x y J := by
  have k := h.Q_iso hJ (.gate g) x y
  rw [Iso.gate_hom, Iso.gate_inv, Mat.tr_gate] at k
  exact k

lemma Q_rel (hJ : 0 < J) {M} (g : Hom L M) (x : X A L) (y : Y A L) :
    (D.desk _ _).Q (X.rel g x) (Y.rel g y) J = (D.desk A L).Q x y J :=
  μ_eq_cancel A ((h.scale hJ).rel g x y)

lemma Q_sum (hJ : 0 < J) (hab : Bal A B)
    (x : X A L) (z : X B L) (y : Y A L) (w : Y B L) :
    μ (A.sum B) * (D.desk _ _).Q (X.sum x z) (Y.sum y w) J =
      μ A * (D.desk _ _).Q x y J + μ B * (D.desk _ _).Q z w J :=
  (h.scale hJ).sum hab x z y w

lemma Q_stack (hJ : 0 < J) (I : Slots) (x : I → X A L) (y : I → Y A L) :
    Fintype.card I * (D.desk _ _).Q (X.stack I x) (Y.stack I y) J =
      ∑ j, (D.desk A L).Q (x j) (y j) J := by
  have m : μ (arrayRows I A) = μ A * Fintype.card I := by
    unfold μ
    rw [mass_array, mul_comm, ENNReal.ofReal_mul (mass_pos A).le, ENNReal.ofReal_natCast]
  apply μ_eq_cancel A
  rw [Finset.mul_sum, ← mul_assoc, ← m]
  exact (h.scale hJ).stack I x y

end Glue.Laws
end Conjectures.Bsd.BookModel.Moment

end
end
end FromC02MomentScale

/- C02.Moment.Environment -/
noncomputable section FromC02MomentEnvironment

noncomputable section
namespace Conjectures.Bsd.BookModel.Moment

open Filter PP Conjectures.Bsd.SeedC03.HeckeWeil.G Layout
open scoped ENNReal Topology

namespace Desk

variable {X Y X' Y' : Plate} {D : Desk X Y} {D' : Desk X' Y'}
variable {f : X → X'} {g : Y → Y'}

private structure Sync (D : Desk X Y) (D' : Desk X' Y')
    (f : X → X') (g : Y → Y') : Prop where
  mono : Monotone f
  left : f X.o = X'.o
  right : g Y.o = Y'.o
  Q {J} : 0 < J → ∀ x y, D'.Q (f x) (g y) J = D.Q x y J

namespace Sync

variable (s : Sync D D' f g) {x : X}
include s

private lemma fair (h : D.Fair x) : D'.Fair (f x) := fun _ hJ => by
  rw [← s.right, s.Q hJ]
  exact h hJ

private lemma align {y : Y} (p : D.Align x y) : D'.Align (f x) (g y) := by
  refine ⟨s.fair p.left, ?_, fun _ hJ => (s.Q hJ _ _).trans (p.eq_one hJ)⟩
  intro J hJ
  rw [rev_Q, ← s.left, s.Q hJ]
  exact p.right hJ

private lemma gen [D.Laws] [D'.Laws] (hx : D.Gen x) : D'.Gen (f x) := by
  have hT : D'.T (f x) Y'.o =ᶠ[atTop] D.T x Y.o := by
    filter_upwards [eventually_gt_atTop 0] with J hJ
    unfold T R
    rw [← s.right, s.Q hJ]
  have hv : D'.v (f x) = D.v x := (hx.toGood.T_v.congr' hT.symm).limUnder_eq
  refine ⟨⟨s.fair hx.fair, ?_⟩, ?_⟩
  · obtain ⟨a,y,h,p⟩ := hx.lower
    exact ⟨_,_,s.mono h,s.align p⟩
  · obtain ⟨C,hC⟩ := hx.bounded
    use C
    filter_upwards [hT, hC] with J hT h
    simpa only [err, v_o, hv, hT] using h

end Desk.Sync

namespace Glue.Laws

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X Y : Tile ι τ}
variable {A B : Rows ι} {L M : Layout τ}
variable {D : Glue X Y} (h : D.Laws)
variable {J : ℝ} {x : X A L} {y : Y A L}

include h

private lemma sync_rel (f : Hom L M) :
    Desk.Sync (D.desk A L) (D.desk A M) (X.rel f) (Y.rel f) :=
  ⟨fun _ _ => X.rel_mono f, X.rel_o _ _, Y.rel_o _ _, fun hJ => h.Q_rel hJ _⟩

private lemma sync_iso (e : Iso A B) :
    Desk.Sync (D.desk A L) (D.desk B L) (X.push e.hom) (Y.push e.inv.tr) :=
  ⟨fun _ _ => X.push_mono _, X.push_o_eq _ _ e.hom_inv _,
    Y.push_o_eq _ _ e.tr.inv_hom _, fun hJ => h.Q_iso hJ e⟩

lemma align_rel (f : Hom L M) (p : (D.desk A L).Align x y) :
    (D.desk _ _).Align (X.rel f x) (Y.rel f y) :=
  (h.sync_rel f).align p

lemma align_iso (e : Iso A B) (p : (D.desk A L).Align x y) :
    (D.desk _ _).Align (X.push e.hom x) (Y.push e.inv.tr y) :=
  (h.sync_iso e).align p

lemma align_gate (g : A.Gate B) (p : (D.desk A L).Align x y) :
    (D.desk _ _).Align (X.push (.gate g) x) (Y.push (.gate g) y) := by
  have k := h.align_iso (.gate g) p
  rw [Iso.gate_hom, Iso.gate_inv, Mat.tr_gate] at k
  exact k

section Sum
variable {z : X B L} {w : Y B L} (hab : Bal A B)
include hab

private lemma fair_sum (hx : (D.desk _ _).Fair x) (hz : (D.desk _ _).Fair z) :
    (D.desk _ _).Fair (X.sum x z) := by
  intro J hJ htop
  have k := h.Q_sum hJ hab x z (Y A L).o (Y B L).o
  rw [Y.sum_o, htop, ENNReal.mul_top (μ_ne _)] at k
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (μ_finite _) (hx hJ), ENNReal.mul_ne_top (μ_finite _) (hz hJ)⟩ k.symm

lemma align_sum (p : (D.desk _ _).Align x y) (q : (D.desk _ _).Align z w) :
    (D.desk _ _).Align (X.sum x z) (Y.sum y w) := by
  refine ⟨h.fair_sum hab p.left q.left, h.rev.fair_sum hab p.right q.right, ?_⟩
  intro J hJ
  exact μ_eq_cancel (A.sum B) (by rw [h.Q_sum hJ hab, p.eq_one hJ, q.eq_one hJ, μ_sum, add_mul])

private lemma good_sum (hx : (D.desk _ _).Good x) (hz : (D.desk _ _).Good z) :
    (D.desk _ _).Good (X.sum x z) := by
  obtain ⟨_,_,a,p⟩ := hx.lower
  obtain ⟨_,_,b,q⟩ := hz.lower
  exact ⟨h.fair_sum hab hx.fair hz.fair, _,_, X.sum_mono a b, h.align_sum hab p q⟩

private lemma T_sum (hJ : 0 < J) (hx : (D.desk _ _).Fair x) (hz : (D.desk _ _).Fair z) :
    mass (A.sum B) * (D.desk _ _).T (X.sum x z) (Y _ _).o J =
      mass A * (D.desk _ _).T x (Y _ _).o J + mass B * (D.desk _ _).T z (Y _ _).o J := by
  have k := congrArg ENNReal.toReal (h.Q_sum hJ hab x z (Y A L).o (Y B L).o)
  rw [Y.sum_o, ENNReal.toReal_add (ENNReal.mul_ne_top (μ_finite _) (hx hJ))
    (ENNReal.mul_ne_top (μ_finite _) (hz hJ))] at k
  simp only [ENNReal.toReal_mul, μ_real] at k
  unfold Desk.T Desk.R
  linear_combination J * k - J * mass_sum A B

private lemma v_sum (hx : (D.desk _ _).Good x) (hz : (D.desk _ _).Good z) :
    mass (A.sum B) * (D.desk _ _).v (X.sum x z) =
      mass A * (D.desk _ _).v x + mass B * (D.desk _ _).v z := by
  have := h.desk
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h.good_sum hab hx hz).T_v.const_mul _)
    ((hx.T_v.const_mul _).add (hz.T_v.const_mul _)) ?_
  exact (eventually_gt_atTop 0).mono fun _ hJ => h.T_sum hab hJ hx.fair hz.fair

private lemma gen_sum (hx : (D.desk _ _).Gen x) (hz : (D.desk _ _).Gen z) :
    (D.desk _ _).Gen (X.sum x z) := by
  have := h.desk
  obtain ⟨C,k⟩ := hx.bounded
  obtain ⟨E,l⟩ := hz.bounded
  refine ⟨h.good_sum hab hx.toGood hz.toGood, (mass A*C + mass B*E) / mass (A.sum B), ?_⟩
  filter_upwards [k, l, eventually_gt_atTop 0] with J k l hJ
  rw [le_div_iff₀ (mass_pos _)]
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_left k (mass_pos _).le)
    (mul_le_mul_of_nonneg_left l (mass_pos _).le))
  simp only [Desk.err, Desk.v_o, add_zero]
  linear_combination J * h.T_sum hab hJ hx.fair hz.fair - J * h.v_sum hab hx.toGood hz.toGood

end Sum

lemma align_stack (I : Slots) (x : I → X A L) (y : I → Y A L)
    (p : ∀ j, (D.desk A L).Align (x j) (y j)) :
    (D.desk _ _).Align (X.stack I x) (Y.stack I y) := by
  induction I using slots_induction with
  | base I e =>
    rw [X.stack_base I _ e, Y.stack_base I _ e]
    exact h.align_gate _ (p _)
  | step I K e ih =>
    rw [X.stack_step I K _ e, Y.stack_step I K _ e]
    exact h.align_gate _ (h.align_sum (bal_array K A) (ih _ _ (fun _ => p _)) (p _))

section Ten
variable {z : X B M} {w : Y B M}

private lemma Q_prod (hx : (D.desk _ _).Fair x) (hz : (D.desk _ _).Fair z) (hJ : 0 < J) :
    (D.desk _ _).Q (X.ten x z) (Y _ _).o J =
      (D.desk _ _).Q x (Y _ _).o J * (D.desk _ _).Q z (Y _ _).o J := by
  rw [← Y.ten_o]
  exact h.ten hJ (hx hJ) (hz hJ)

private lemma fair_ten (hx : (D.desk _ _).Fair x) (hz : (D.desk _ _).Fair z) :
    (D.desk _ _).Fair (X.ten x z) := by
  intro J hJ
  rw [h.Q_prod hx hz hJ]
  exact ENNReal.mul_ne_top (hx hJ) (hz hJ)

lemma align_ten (p : (D.desk _ _).Align x y) (q : (D.desk _ _).Align z w) :
    (D.desk _ _).Align (X.ten x z) (Y.ten y w) := by
  have := h.desk
  refine ⟨h.fair_ten p.left q.left, h.rev.fair_ten p.right q.right, ?_⟩
  intro J hJ
  rw [h.ten hJ (p.left.finite p.right hJ) (q.left.finite q.right hJ),
    p.eq_one hJ, q.eq_one hJ, mul_one]

private lemma good_ten (hx : (D.desk _ _).Good x) (hz : (D.desk _ _).Good z) :
    (D.desk _ _).Good (X.ten x z) := by
  obtain ⟨_,_,a,p⟩ := hx.lower
  obtain ⟨_,_,b,q⟩ := hz.lower
  exact ⟨h.fair_ten hx.fair hz.fair, _,_, X.ten_mono a b, h.align_ten p q⟩

private lemma q_prod (hx : (D.desk _ _).Good x) (hz : (D.desk _ _).Good z) (hJ : 0 < J) :
    (D.desk _ _).q (X.ten x z) (Y _ _).o J =
      (D.desk _ _).q x (Y _ _).o J + (D.desk _ _).q z (Y _ _).o J := by
  have := h.desk
  unfold Desk.q Desk.R
  rw [h.Q_prod hx.fair hz.fair hJ, ENNReal.toReal_mul, Real.log_mul, mul_add]
  · exact (hx.R_pos (Desk.good_o _) hJ).ne'
  · exact (hz.R_pos (Desk.good_o _) hJ).ne'

private lemma v_prod (hx : (D.desk _ _).Good x) (hz : (D.desk _ _).Good z) :
    (D.desk _ _).v (X.ten x z) = (D.desk _ _).v x + (D.desk _ _).v z := by
  have := h.desk
  exact tendsto_nhds_unique_of_eventuallyEq (h.good_ten hx hz).q_v
    (hx.q_v.add hz.q_v) ((eventually_gt_atTop 0).mono fun _ => h.q_prod hx hz)

private lemma gen_ten (hx : (D.desk _ _).Gen x) (hz : (D.desk _ _).Gen z) :
    (D.desk _ _).Gen (X.ten x z) := by
  have := h.desk
  obtain ⟨C,k⟩ := hx.qerr_bounded
  obtain ⟨E,l⟩ := hz.qerr_bounded
  refine (h.good_ten hx.toGood hz.toGood).gen (C := C+E) ?_
  filter_upwards [k, l, eventually_gt_atTop 0] with J k l hJ
  rw [h.q_prod hx.toGood hz.toGood hJ, h.v_prod hx.toGood hz.toGood, add_sub_add_comm, mul_add]
  exact add_le_add k l

end Ten

lemma env : D.env.Laws := by
  have := h.desk
  exact {
    isRank := fun hJ => (h.scale hJ).isRank
    origin := fun hJ => h.origin hJ
    prod := fun hx hz hJ => h.Q_prod hx hz hJ
    anti := fun hx => Desk.Fair.T_anti hx (Desk.fair_o _)
    gen_o := fun _ _ => Desk.gen_o _
    gen_iso := fun e _ hx => (h.sync_iso e).gen hx
    gen_rel := fun g _ hx => (h.sync_rel g).gen hx
    gen_lift := fun hx t => Desk.Gen.lift hx t
    gen_sum := fun hab _ _ hx hz => h.gen_sum hab hx hz
    gen_ten := fun hx hz => h.gen_ten hx hz
    fair := fun hx => hx.toGood.fair
    lim := fun hx => hx.toGood.T_v
    tail := fun hx ha => hx.toGood.rawCall_int ha.toGood
  }

end Glue.Laws
end Conjectures.Bsd.BookModel.Moment

end
end FromC02MomentEnvironment

/- C02.Moment.Realize -/
noncomputable section FromC02MomentRealize

noncomputable section
namespace Conjectures.Bsd.BookModel.Moment.Glue

open PP Conjectures.Bsd.SeedC03.HeckeWeil.G Conjectures.Bsd.SeedC03.HeckeWeil.AR Mark

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X Y : Tile ι τ}

private abbrev pl (X : Tile ι τ) (a : realm ι τ) := X a.1 a.2

private abbrev dk (D : Glue X Y) (a : realm ι τ) : Desk (pl X a) (pl Y a) :=
  D.desk a.1 a.2

private abbrev dbl (X : Tile ι τ) : Double (pl X) := fun _ => X.ten

variable {W : Web (realm ι τ)}

private abbrev atPt (pt : Realizer X W) ⦃a⦄ (x : pl X a) : W a := pt x

namespace Laws
variable {D : Glue X Y} (h : D.Laws)
include h

private theorem laws (a) : (dk D a).Laws := h.desk _ _

private theorem squares : Squares (dk D) (dbl X) (dbl Y) := by
  intro a x z y w hx hz hy hw J hJ
  have := h.laws a
  exact h.ten hJ (hx.fair.finite hy.fair hJ) (hz.fair.finite hw.fair hJ)

section

variable [Lat W] [LooseData W] {pt : Realizer X W}

private theorem axis (w : Works D.env pt) {s : Grading W} (g : Graded D.env pt s)
    {A B : Rows ι} (b : Bal A B) (L : Layout τ) :
    Moment.Axis (dk D) (atPt pt) (s b L) := by
  intro t
  have := h.desk
  have a := (D.desk A L).align_o
  have p := a.lift t
  have q := (D.desk B L).align_o
  refine ⟨_,_, h.align_sum b p q, ?_⟩
  refine (g.sum b p.gen q.gen).trans ?_
  rw [w.lift a.gen, w.origin, w.origin]
  rfl

private theorem spanning (w : Works D.env pt) : Spanning (dk D) (atPt pt) := by
  obtain ⟨s,g⟩ := w.graded
  intro P cl _ proj ker a z
  have shadow {A L} (y : W (row A L)) (hy : Shadow D.env pt s y) : P _ y := by
    obtain ⟨_,b,x,gx,rfl⟩ := hy
    exact proj (s b L) (h.axis w g b L) gx
  obtain ⟨A,L⟩ := a
  refine closure_minimal ?_ (cl _) (g.dense A L z)
  rintro _ ⟨_,b,y,rfl,hy,hp⟩
  exact ker (s b L) y (shadow y hy) (shadow _ hp)

private theorem suitable (w : Works D.env pt) :
    Suitable (dk D) (dbl X) (atPt pt) where
  double hx hz := h.env.gen_ten hx hz
  origin _ := w.origin _ _
  ten hx hz := w.ten hx hz
  length hx := w.length hx
  gap hx hz := w.gap hx hz
  spanning := h.spanning w
  approx hx hz _ hr := by
    obtain ⟨d,aux,e⟩ := w.approx hx hz hr
    obtain ⟨K,pos,bnd⟩ := aux.bound
    exact ⟨fun _ x z => d x z,
      { nonneg := fun hx hz => aux.nonneg hx hz
        quad := fun hx hz => aux.quad hx hz
        bound := ⟨K,pos, fun _ _ _ hx hz => bnd hx hz⟩ }, e⟩

end

private theorem full (mg : Moment.Goal) [PP.Goal] : D.Full where
  rev := h.rev
  desk := h.desk
  env := h.env
  Q_iso := h.Q_iso
  Q_gate := h.Q_gate
  Q_stack := h.Q_stack
  align_rel g _ _ p := h.align_rel g p
  align_gate g _ _ p := h.align_gate g p
  align_ten := h.align_ten
  align_stack := h.align_stack
  realize := by
    have := h.env
    have := h.rev.env
    have := h.laws
    obtain ⟨W,l,t,r,pt,w⟩ := PP.Goal.realizes D.env
    obtain ⟨V,_,_,_,py,v⟩ := PP.Goal.realizes D.rev.env
    obtain ⟨c,m,k⟩ := mg (h.suitable w) (h.rev.suitable v) h.squares
    exact ⟨W,l,t,r,pt,w,c,fun A L => m (row A L), k⟩

end Laws

theorem api (mg : Moment.Goal) [PP.Goal] : API where
  rev h := h.rev
  isRank h := h.isRank
  full h := h.full mg

end Conjectures.Bsd.BookModel.Moment.Glue

end
end FromC02MomentRealize
