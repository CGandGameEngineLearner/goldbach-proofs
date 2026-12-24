import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.FirstTower
import Conjectures.Bsd.ClosureP03TowerExistence.Divisors

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/Width/Gauss.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.RootI

open AG AG.Space CategoryTheory Curve

variable {A : Type} [CommRing A] (i : RootI A)

section

section

variable [aux.Smooth A]

theorem additive : i.hom.Additive := fun R P Q => proj_add (i.map (algebraMap A R)) P Q

@[simp] theorem hom_hom : i.hom ≫ i.hom = -(𝟙 (aux.X A)) :=
  Hom.ext _ _ fun {R} x => proj_proj (i.map (algebraMap A R)) x

theorem hom_comp_hom {Y : Space A} (f : Y ⟶ aux.X A) :
    (f ≫ i.hom) ≫ i.hom = -f := by simp [Category.assoc]

@[simp] theorem neg_hom : (-i).hom = -i.hom := by
  apply Hom.ext
  intro R x
  simp

end

section

variable {F K : Type} [Field F] [aux.Smooth F] [Field K] [aux.Smooth K]

variable (j : RootI F)

variable (P : aux.Point F)

@[simp] theorem toProj_point : (j.point P).toProj = j.proj P.toProj :=
  toProj_project_symm _

@[simp] theorem point_affine (x y : F) (h : aux.On x y) :
    j.point (aux.affine x y h) = aux.affine _ _ (j.on h) := by
  apply Point.toProj_injective
  simp

@[simp] theorem x_point : (j.point P).x = -P.x := by
  induction P using aux.cases (F := F) <;> simp

@[simp] theorem y_point : (j.point P).y = j.val * P.y := by
  induction P using aux.cases (F := F) <;> simp

@[simp] theorem neg_point : (-j).point P = -(j.point P) := by
  apply Point.toProj_injective
  simp [Point.toProj_neg]

@[simp] theorem point_point : j.point (j.point P) = -P := by
  apply Point.toProj_injective
  simp [Point.toProj_neg]

theorem map_point (f : F →+* K) :
    aux.map f (j.point P) = (j.map f).point (aux.map f P) := by
  apply Point.toProj_injective
  simp [map_proj]

theorem points_point : aux.points F (j.point P) = aux.points F P ≫ j.hom := by
  apply Hom.ext
  intro R x
  simp [points_apply, map_proj]

end

end

end Conjectures.Bsd.SeedEcTower.RootI

end

end


/- Adapted from EC/Width/Poincare.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG AG.Space

variable (E : Curve) {A B : Type} [CommRing A] [CommRing B] [E.Smooth A]

variable {Y Z : Space A}

namespace Curve

variable (x y : Y ⟶ E.X A)

@[simp] theorem poincare_zero_left : E.poincare 0 y = 0 := by simp [poincare]

@[simp] theorem poincare_zero_right : E.poincare x 0 = 0 := by simp [poincare]

theorem pull_theta_add :
    (E.theta A).pull (x + y) =
      (E.theta A).pull x + (E.theta A).pull y + E.poincare x y :=
  (add_sub_cancel ..).symm

theorem pic_poincare :
    (E.poincare x y).pic =
      (x + y).pic (E.theta A).pic - (x.pic (E.theta A).pic + y.pic (E.theta A).pic) := by
  rw [poincare, map_sub, map_add, Line.pic_pull, Line.pic_pull, Line.pic_pull]

theorem pull_poincare (f : Z ⟶ Y) :
    (E.poincare x y).pull f = E.poincare (f ≫ x) (f ≫ y) := by
  rw [poincare, Line.pull_sub, Line.pull_add, ← Line.pull_comp, ← Line.pull_comp,
      ← Line.pull_comp, Hom.comp_add, poincare]

theorem pic_pull_poincare (f : Z ⟶ Y) :
    f.pic (E.poincare x y).pic = (E.poincare (f ≫ x) (f ≫ y)).pic := by
  rw [← Line.pic_pull, pull_poincare]

theorem base_poincare [E.Smooth B] (φ : A →+* B) :
    (E.poincare x y).base φ = E.poincare (A := B) (x.base φ) (y.base φ) := by
  rw [poincare, Line.base_sub, Line.base_add, Line.base_pull, Line.base_pull,
      Line.base_pull, Hom.base_add]
  rfl

@[simp] theorem pic_theta_zero :
    (0 : Y ⟶ E.X A).pic (E.theta A).pic = 0 := by
  rw [← Line.pic_pull, pull_zero_theta, map_zero]

theorem pic_theta_add :
    (x + y).pic (E.theta A).pic =
      x.pic (E.theta A).pic + y.pic (E.theta A).pic + (E.poincare x y).pic := by
  rw [pic_poincare, add_sub_cancel]

@[simp] theorem pic_theta_neg :
    (-x).pic (E.theta A).pic = x.pic (E.theta A).pic := by
  have hn : -x = x ≫ (-1 : Rot E A).hom :=
    Hom.ext _ _ fun _ => (Rot.neg_one_hom_apply _).symm
  rw [hn, comp_pic, Rot.pic_theta]

end Curve

namespace Curve

variable [CubeLaw]

variable (x y z : Y ⟶ E.X A)

private def poincareRight : (Y ⟶ E.X A) →+ Y.Pic :=
  .mk' (fun y => (E.poincare x y).pic) (E.pic_poincare_add_right x)

private def poincareLeft : (Y ⟶ E.X A) →+ Y.Pic :=
  .mk' (fun x => (E.poincare x y).pic) (fun x x' => E.pic_poincare_add_left x x' y)

theorem pic_poincare_neg_right :
    (E.poincare x (-y)).pic = -(E.poincare x y).pic :=
  map_neg (poincareRight E x) y

theorem pic_poincare_nsmul_right (n : ℕ) :
    (E.poincare x (n • y)).pic = n • (E.poincare x y).pic :=
  map_nsmul (poincareRight E x) n y

theorem pic_poincare_zsmul_right (n : ℤ) :
    (E.poincare x (n • y)).pic = n • (E.poincare x y).pic :=
  map_zsmul (poincareRight E x) n y

theorem pic_poincare_sum_right {ι : Type*} (s : Finset ι) (f : ι → (Y ⟶ E.X A)) :
    (E.poincare x (∑ i ∈ s, f i)).pic = ∑ i ∈ s, (E.poincare x (f i)).pic :=
  map_sum (poincareRight E x) f s

theorem pic_poincare_neg_left :
    (E.poincare (-x) y).pic = -(E.poincare x y).pic :=
  map_neg (poincareLeft E y) x

theorem pic_poincare_nsmul_left (n : ℕ) :
    (E.poincare (n • x) y).pic = n • (E.poincare x y).pic :=
  map_nsmul (poincareLeft E y) n x

theorem pic_poincare_zsmul_left (n : ℤ) :
    (E.poincare (n • x) y).pic = n • (E.poincare x y).pic :=
  map_zsmul (poincareLeft E y) n x

theorem pic_poincare_sum_left {ι : Type*} (s : Finset ι) (f : ι → (Y ⟶ E.X A)) :
    (E.poincare (∑ i ∈ s, f i) y).pic = ∑ i ∈ s, (E.poincare (f i) y).pic :=
  map_sum (poincareLeft E y) f s

theorem pic_poincare_sub_left :
    (E.poincare (x - y) z).pic = (E.poincare x z).pic - (E.poincare y z).pic :=
  map_sub (poincareLeft E z) x y

theorem pic_poincare_sub_right :
    (E.poincare x (y - z)).pic = (E.poincare x y).pic - (E.poincare x z).pic :=
  map_sub (poincareRight E x) y z

theorem pic_theta_sub :
    (x - y).pic (E.theta A).pic =
      x.pic (E.theta A).pic + y.pic (E.theta A).pic - (E.poincare x y).pic := by
  rw [sub_eq_add_neg, pic_theta_add, pic_theta_neg, pic_poincare_neg_right,
      sub_eq_add_neg]

theorem pic_poincare_self :
    (E.poincare x x).pic = 2 • x.pic (E.theta A).pic := by
  have h := E.pic_theta_sub x x
  rw [sub_self, pic_theta_zero, eq_comm, sub_eq_zero] at h
  rw [two_smul,h]

theorem parallelogram :
    (x + y).pic (E.theta A).pic + (x - y).pic (E.theta A).pic =
      2 • (x.pic (E.theta A).pic + y.pic (E.theta A).pic) := by
  rw [pic_theta_add, pic_theta_sub, add_assoc, add_sub_cancel, two_smul]

theorem pic_theta_nsmul (n : ℕ) :
    (n • x).pic (E.theta A).pic = (n ^ 2) • x.pic (E.theta A).pic := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, pic_theta_add, ih, pic_poincare_nsmul_left,
        pic_poincare_self, ← mul_smul,
        show n.succ ^ 2 = n^2 + 1 + n * 2 by rw [Nat.succ_eq_add_one]; ring]
    rw [add_smul, add_smul, one_smul]

theorem pic_theta_zsmul (n : ℤ) :
    (n • x).pic (E.theta A).pic = (n ^ 2) • x.pic (E.theta A).pic := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, ← Int.natCast_pow, natCast_zsmul,
        pic_theta_nsmul]
  | negSucc n =>
    rw [show Int.negSucc n = -(↑(n+1 : ℕ) : ℤ) from rfl, neg_smul, pic_theta_neg,
        neg_sq, natCast_zsmul, ← Int.natCast_pow, natCast_zsmul, pic_theta_nsmul]

variable (A)

theorem ready_theta_nsmul (n : ℕ) :
    ((n ^ 2) • E.theta A - (E.theta A).pull (n • 𝟙 _)).Ready 0 := by
  rw [Line.ready_sub]
  simp [← Line.pull_comp, pic_theta_nsmul]

theorem ready_theta_zsmul (n : ℤ) :
    ((n ^ 2) • E.theta A - (E.theta A).pull (n • 𝟙 _)).Ready 0 := by
  rw [Line.ready_sub]
  simp [← Line.pull_comp, pic_theta_zsmul]

end Curve

namespace RootI

open Curve

variable [aux.Smooth A] (i : RootI A) (x y : Y ⟶ aux.X A)

theorem pic_poincare_hom_hom :
    (aux.poincare (x ≫ i.hom) (y ≫ i.hom)).pic = (aux.poincare x y).pic := by
  rw [pic_poincare, ← i.additive.add_comp, comp_pic, comp_pic, comp_pic,
      i.pic_theta, pic_poincare]

theorem pic_poincare_adjoint :
    (aux.poincare (x ≫ i.hom) y).pic =
      (aux.poincare x (-(y ≫ i.hom))).pic := by
  rw [← i.pic_poincare_hom_hom x, i.additive.neg_comp, hom_comp_hom, neg_neg]

end RootI

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Width/Defs.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG AG.Space

open scoped Quaternion

namespace Curve

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A]

variable {ι κ : Type}

variable (I : OptI A)

open scoped Classical in

section

variable (c : ι → Color) (d : κ → Color) (B : QMat ι κ)

theorem lin_axis (i : ι) :
    E.lin I c d B ≫ E.axis A c i =
      ∑ᶠ j, E.axis A d j ≫ E.scalar I (c i) (d j) (B i j) := by unfold lin; rfl

end

section

variable (a : Color) (c : ι → Color) (v : QRow ι)

theorem row_eq :
    E.row I a c v = ∑ᶠ j, E.axis A c j ≫ E.scalar I a (c j) (v () j) :=
  E.lin_axis ..

end

variable (c : ι → Color)

open scoped Classical in

theorem width_def (W : HMat ι) :
    E.width I c W = ∑ᶠ i, ∑ᶠ j, E.widthTerm I c W i j := by
  unfold width; rfl

inductive HasWidth : Line (E.powX A c) → HMat ι → Prop where
  | zero : HasWidth 0 0
  | theta_affine {a : Color} {v : QRow ι}
      (hv : v.Integral I.isSome (fun _ => a) c)
      (t : pt A ⟶ (a.curve E).X A) :
      HasWidth (((a.curve E).theta A).pull (E.row I a c v ≫ Space.translate t)) v.sq
  | add {L M W V} : HasWidth L W → HasWidth M V → HasWidth (L+M) (W+V)
  | neg {L W} : HasWidth L W → HasWidth (-L) (-W)
  | of_pic {L M W} : HasWidth L W → L.pic = M.pic → HasWidth M W

end Curve

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Ell/Cube.lean -/

section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG AG.Space

theorem cubeLaw : CubeLaw where
  pic_add_right := by
    intro E A _ _ Y x y z
    have h := Curve.Triple.four_walls x y z
    have h₁ := Curve.Triple.four_walls x y 0
    have h₂ := Curve.Triple.four_walls x z 0
    have h₃ := Curve.Triple.four_walls y z 0
    dsimp only at h h₁ h₂ h₃
    simp only [add_zero, sub_zero, Curve.pic_theta_zero] at h₁ h₂ h₃
    rw [E.pic_poincare, E.pic_poincare, E.pic_poincare, ← add_assoc x]
    linear_combination (norm := abel) h₁ + h₂ + h₃ - h

end Conjectures.Bsd.SeedEcTower

end


/- Adapted from EC/RR/Axis.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.RRAux

open CategoryTheory AG AG.Space

class EllInput : Prop where
  projective (E : Curve) (A : Type) [CommRing A] [E.Smooth A] :
    (E.X A).Projective

  cartier (E : Curve) {F : Type} [Field F] [E.Smooth F] (Y : Space F) :
    ((E.X F).prod Y).Cartier ((fst ..).comap (E.sz F))

  injective {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]
    {ι : Type} [Finite ι] {c : ι → Color}
    (L : Line (E.powX F c)) (n : ℤ) (hn : (n:F) ≠ 0) (q : ℕ) :
    Function.Injective (L.Hpull (n • 𝟙 _) q)

  nonzero_double (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F] :
    ∃ b : pt F ⟶ E.X F, (2 : ℕ) • b ≠ 0

lemma power_projective [Coh] [EllInput] (E : Curve) (A : Type) [CommRing A] [E.Smooth A]
    {ι : Type} [Finite ι] (c : ι → Color) :
    (E.powX A c).Projective :=
  by
    letI : ∀ i, (((c i).curve E).X A).Projective := fun i => EllInput.projective _ _
    exact Coh.projective_pi _

variable {ι : Type} (E : Curve) {F : Type} [Field F] (c : ι → Color)

abbrev coord (j : ι) : Curve := (c j).curve E

abbrev tailColor (j : ι) : {i // i ≠ j} → Color := fun i => c i

def insertAxis (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    E.powX F (tailColor c j) ⟶ E.powX F c :=
  piInsert (fun i => (coord E c i).X F) j (toPt _ ≫ b)

lemma insertAxis_self (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    insertAxis E c j b ≫ E.axis F c j = toPt _ ≫ b :=
  Hom.ext _ _ fun x => piInsert_same (fun i => (coord E c i).X F) j (toPt _ ≫ b) x

lemma insertAxis_ne (j : ι) (b : pt F ⟶ (coord E c j).X F) {i} (hi : i ≠ j) :
    insertAxis E c j b ≫ E.axis F c i = E.axis F (tailColor c j) ⟨i,hi⟩ :=
  Hom.ext _ _ fun x => piInsert_ne (fun i => (coord E c i).X F) j (toPt _ ≫ b) x hi

variable [E.Smooth F]

def wall (j : ι) (b : pt F ⟶ (coord E c j).X F) : Line (E.powX F c) :=
  ((coord E c j).theta F).pull (E.axis F c j - toPt _ ≫ b)

lemma wall_zero (j : ι) : wall (F := F) E c j 0 = E.axisLine F c j := by
  rw [wall, Hom.comp_zero, sub_zero]; rfl

variable [Coh] [EllInput] [Finite ι] {E c}

lemma euler_axis (L : Line (E.powX F c)) (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    L.euler = (L - wall E c j b).euler + (L.pull (insertAxis E c j b)).euler := by
  have := power_projective E F c
  have := power_projective E F (tailColor c j)
  let X := fun i => (coord E c i).X F
  let t : piRest X j ⟶ X j := toPt _ ≫ b
  let s : (E.powX F c).Fn := (piDiff X j t).comap ((coord E c j).sz F)
  have hs : s ∈ (wall E c j b).sects :=
    ((coord E c j).theta F).comap_mem (piDiff X j t) ((coord E c j).sz_mem F)
  exact Coh.euler_divisor L _ hs
    (cartier_piDiff X j t (EllInput.cartier _ _)) (insertAxis E c j b)
    (fun h => injective_piInsert X j t h) (piDiff_cuts X j t (fun y => Curve.Proj.z_eq_zero y))

variable [IsAlgClosed F]

lemma concentrated_pull (L : Line (E.powX F c)) (f g : E.powX F c ⟶ E.powX F c)
    (n : ℤ) (hn : (n:F) ≠ 0) (hc : g ≫ f = n • 𝟙 _)
    {q : ℕ} (h : (L.pull f).Concentrated q) :
    L.Concentrated q := by
  have := power_projective E F c
  intro i hi
  exact Coh.of_pull L f g (hc.symm ▸ EllInput.injective L n hn i) (h i hi)

omit [Coh] in

lemma subsingleton_double (L : Line (E.powX F c)) {q : ℕ}
    (h : Subsingleton ((L.pull (2 • 𝟙 _)).H q)) :
    Subsingleton (L.H q) := by
  have hi := EllInput.injective L (Int.ofNat 2)
    (by simpa using (Conjectures.Bsd.SeedEC.Curve.Smooth.two (E := E) (R := F)).ne_zero) q
  rw [Int.ofNat_eq_natCast, natCast_zsmul] at hi
  exact hi.subsingleton

end Conjectures.Bsd.SeedEcTower.RRAux

end

end

end


/- Adapted from EC/Unary/Defs.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Line

open Space CategoryTheory

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]

def HasDiv (L : Line (E.X F)) (d : ℤ) (a : E.Point F) : Prop :=
  L.pic = (d - 1) • (E.theta F).pic +
    (Space.translate (-(E.points F a))).pic (E.theta F).pic

namespace HasDiv

variable {L M : Line (E.X F)} {d e : ℤ} {a b : E.Point F}

lemma pic_eq (h : L.HasDiv d a) (h' : M.HasDiv d a) : L.pic = M.pic :=
  Eq.trans h h'.symm

lemma of_pic_eq (h : L.HasDiv d a) (e : L.pic = M.pic) : M.HasDiv d a :=
  e.symm.trans h

lemma zero_iff : L.HasDiv d 0 ↔ L.pic = d • (E.theta F).pic := by
  unfold HasDiv
  rw [map_zero, neg_zero, Space.translate_zero, id_pic, sub_smul, one_smul, sub_add_cancel]

lemma translate_theta_neg (a : E.Point F) :
    ((E.theta F).pull (Space.translate (-(E.points F a)))).HasDiv 1 a := by
  simp [HasDiv]

lemma translate_theta (a : E.Point F) :
    ((E.theta F).pull (Space.translate (E.points F a))).HasDiv 1 (-a) := by
  simpa using translate_theta_neg (-a)

lemma theta : (E.theta F).HasDiv 1 0 :=
  zero_iff.mpr (one_smul ℤ _).symm

lemma nsmul_theta (n : ℕ) : (n • E.theta F).HasDiv n 0 := by
  simp [zero_iff]

lemma zsmul_theta (d : ℤ) : (d • E.theta F).HasDiv d 0 := by
  simp [zero_iff]

lemma zero : (0 : Line (E.X F)).HasDiv 0 0 := by
  simp [zero_iff]

lemma base (h : L.HasDiv d a) {F' : Type} [Field F'] [E.Smooth F'] (φ : F →+* F') :
    HasDiv (L.base φ) d (E.map φ a) := by
  unfold HasDiv at h ⊢
  have g := congrArg ((E.X F).extendPic φ) h
  rw [map_add, map_zsmul, extendPic_pull, base_translate,
    Hom.base_neg, Curve.base_points] at g
  exact g

end HasDiv

end Conjectures.Bsd.SeedEcTower.AG.Line

end

end

end


/- Adapted from EC/Unary/Cover.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open AG AG.Space Function

class UnaryCover : Prop where
  surjective (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F]
      {n : ℤ} (hn : n ≠ 0) : Surjective ((n • ·) : E.Point F → E.Point F)
  card (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F]
      {n : ℤ} (hn : (n:F) ≠ 0) (a : E.Point F) :
      (Nat.card {x : E.Point F // n • x = a} : ℤ) = n^2
  finite (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F]
      {n : ℤ} (hn : n ≠ 0) (a : E.Point F) : Finite {x : E.Point F // n • x = a}
  infinite (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F] :
      Infinite (E.Point F)

variable {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]

namespace Curve

variable [UnaryCover] (E F)

lemma zsmul_surjective_algClosed {n : ℤ} (hn : n ≠ 0) :
    Surjective ((n • ·) : E.Point F → E.Point F) :=
  UnaryCover.surjective E F hn

lemma nsmul_surjective_algClosed {n : ℕ} (hn : n ≠ 0) :
    Surjective ((n • ·) : E.Point F → E.Point F) := by
  simpa using E.zsmul_surjective_algClosed F (n := n) (by exact_mod_cast hn)

lemma card_nsmul_fiber {n : ℕ} (hn : (n:F) ≠ 0) (a : E.Point F) :
    Nat.card {x : E.Point F // n • x = a} = n^2 := by
  have h := UnaryCover.card E F (n := n) (by simpa) a
  simp only [natCast_zsmul] at h
  exact_mod_cast h

end Curve

class UnaryStable : Prop where
  stable {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]
    {L : Line (E.X F)} {d : ℤ} {a : E.Point F} (h : L.HasDiv d a)
    (hd : 0 < d) (K : AddSubgroup (E.Point F)) (ι : Type)
    (hι : (Nat.card ι : ℤ) * Nat.card K = d) :
    ∃ x : ι → E.Point F,
      Injective (fun i : ι × K => x i.1 + i.2.val) ∧
      Bijective (fun s : L.sects => fun i : ι × K =>
        s.val (R := .of F F) (x i.1 + i.2.val).toProj)

lemma AG.Line.HasDiv.stable_eval [UnaryStable] {L : Line (E.X F)} {d : ℤ} {a : E.Point F}
    (h : L.HasDiv d a) (hd : 0 < d) (K : AddSubgroup (E.Point F)) (hdv : (Nat.card K : ℤ) ∣ d) :
    ∃ S : Finset (E.Point F),
      (S.card : ℤ) = d ∧
      (∀ x ∈ S, ∀ y ∈ K, x + y ∈ S) ∧
      Bijective (fun s : L.sects => fun x : S => s.val (R := .of F F) x.val.toProj) := by
  classical
  obtain ⟨m, e⟩ := hdv
  have hm : 0 < m := pos_of_mul_pos_right (by rwa [← e]) (Int.natCast_nonneg (Nat.card K))
  have : Finite K := Nat.finite_of_card_ne_zero (by intro eq; rw [eq] at e; simp at e; omega)
  let := Fintype.ofFinite K
  let ι := Fin m.toNat
  have c : (Nat.card ι : ℤ) * Nat.card K = d := by
    rw [Nat.card_fin, Int.toNat_of_nonneg hm.le, mul_comm, ← e]
  obtain ⟨x, hi, hb⟩ := UnaryStable.stable h hd K ι c
  let f : ι × K ↪ E.Point F := ⟨_, hi⟩
  let S := Finset.univ.map f
  refine ⟨S, ?_, ?_, ?_⟩
  · simpa [S, Nat.card_eq_fintype_card] using c
  · rintro _ hs y hy
    obtain ⟨⟨i,a⟩, _, rfl⟩ := Finset.mem_map.mp hs
    exact Finset.mem_map.mpr ⟨(i,a+⟨y,hy⟩), Finset.mem_univ _, (add_assoc ..).symm⟩
  · let g : ι × K → S := fun i => ⟨f i, Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    have hg : Bijective g := by
      refine ⟨fun _ _ heq => f.injective (congrArg Subtype.val heq), ?_⟩
      rintro ⟨_,hs⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hs
      exact ⟨i,rfl⟩
    have hg' : Bijective (fun v : S → F => v ∘ g) := hg.comp_right
    exact (hg'.of_comp_iff' _).mp hb

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Unary/Sections.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open AG Module

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]

namespace AG.Line.HasDiv

open Classical in

def h0 (d : ℤ) (a : E.Point F) : ℕ :=
  if d = 0 ∧ a = 0 then 1 else d.toNat

end AG.Line.HasDiv

open Line.HasDiv

class Unary : Prop where
  sections : ∀ {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {d : ℤ} {a : E.Point F}, L.HasDiv d a →
    Module.Finite F L.sects ∧ finrank F L.sects = h0 d a
  unique : ∀ {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {d e : ℤ} {a b : E.Point F},
    L.HasDiv d a → L.HasDiv e b → d = e ∧ a = b

namespace AG.Line.HasDiv

variable [Unary] {L : Line (E.X F)} {d e : ℤ} {a b : E.Point F}
  (h : L.HasDiv d a)

include h

lemma unique (h' : L.HasDiv e b) : d = e ∧ a = b := Unary.unique h h'

lemma pic_eq_iff {M : Line (E.X F)} (h' : M.HasDiv e b) :
    L.pic = M.pic ↔ d = e ∧ a = b :=
  ⟨fun p => unique (h.of_pic_eq p) h', by rintro ⟨rfl,rfl⟩; exact pic_eq h h'⟩

lemma pic_eq_zero_iff : L.pic = 0 ↔ d = 0 ∧ a = 0 := by
  simpa using pic_eq_iff h zero

lemma finite : Module.Finite F L.sects := (Unary.sections h).1

lemma finrank_sects : finrank F L.sects = h0 d a := (Unary.sections h).2

lemma finrank_pos (hd : 0 < d) : finrank F L.sects = d.toNat := by
  simp [finrank_sects h, h0, hd.ne']

lemma finrank_pos' (hd : 0 < d) : (finrank F L.sects : ℤ) = d := by
  rw [finrank_pos h hd, Int.toNat_of_nonneg hd.le]

lemma subsingleton_neg (hd : d < 0) : Subsingleton L.sects := by
  have := finite h
  apply (finrank_zero_iff (R := F)).mp
  simp [finrank_sects h, h0, hd.ne, Int.toNat_of_nonpos hd.le]

lemma subsingleton_ne (hd : d = 0) (ha : a ≠ 0) : Subsingleton L.sects := by
  have := finite h
  apply (finrank_zero_iff (R := F)).mp
  simp [finrank_sects h, h0, hd, ha]

end AG.Line.HasDiv

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Unary/Deck.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG AG.Space Function

structure DeckFacts {F : Type} [Field F] (X : Space F) [X.Group] (r : ℕ) : Prop where
  injective {n : ℤ} (hn : (n:F) ≠ 0) {f g : X ⟶ X} (h : g ≫ f = n • 𝟙 X) (L : Line X) :
    Injective (L.Γpull f)
  invariant {n : ℤ} (hn : (n:F) ≠ 0) {f g : X ⟶ X} (h : g ≫ f = n • 𝟙 X)
    (h' : f ≫ g = n • 𝟙 X) {L : Line X} {s : X.Fn} (hs : s ∈ (L.pull f).sects)
    (hinv : ∀ x y : X (.of F F), f x = f y → s x = s y) :
    ∃ t ∈ L.sects, f.comap t = s
  matrix {n : ℤ} (hn : (n:F) ≠ 0)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (hI : (Fintype.card I : ℤ) = (n^2)^r) (hJ : (Fintype.card J : ℤ) = (n^2)^r)
    (H : Line X) (L : I → Line X) (hL : Injective (fun i => (L i).pic))
    (u : I → X.Fn) (hu : ∀ i, u i ∈ (H - (L i).pull (n • 𝟙 X)).sects) (hu' : ∀ i, IsUnit (u i))
    (y : X (.of F F)) (z : J → X (.of F F)) (hi : Injective z) (hz : ∀ j, n • z j = y) :
    let A : Matrix J I F := Matrix.of (fun j i => u i (z j))
    ∃ B : Matrix I J F, B * A = 1 ∧ A * B = 1

class UnaryDeck : Prop where
  pi {ι : Type} [Finite ι] (E : ι → Curve) (F : Type) [Field F] [IsAlgClosed F]
    [∀ i, (E i).Smooth F] :
    DeckFacts (Space.pi fun i => (E i).X F) (Nat.card ι)
  curve (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F] :
    DeckFacts (E.X F) 1

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Unary/Inj.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG AG.Space Function

class UnaryCoh : Prop where
  injective {ι m : Type} [Finite ι] [Fintype m] [DecidableEq m]
    (E : ι → Curve) {F : Type} [Field F] [IsAlgClosed F] [∀ i, (E i).Smooth F]
    {n : ℤ} (hn : (n:F) ≠ 0) (V : Bundle (pi fun i => (E i).X F) m) (q : ℕ) :
    Injective (V.Hpull (n • 𝟙 _) q)

theorem AG.Line.injective_Hpull_zsmul_pi [UnaryCoh]
    {ι : Type} [Finite ι] (E : ι → Curve) {F : Type} [Field F] [IsAlgClosed F]
    [∀ i, (E i).Smooth F] {n : ℤ} (hn : (n:F) ≠ 0)
    (L : Line (pi fun i => (E i).X F)) (q : ℕ) :
    Injective (L.Hpull (n • 𝟙 _) q) :=
  UnaryCoh.injective E hn L.bundle q

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Unary/ProofStable.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open AG Function

class UnaryStableInput : Prop where
  eval {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {d : ℤ} {a : E.Point F} (h : L.HasDiv d a) (hd : 0 < d)
    {ι : Type} [Fintype ι] (hι : (Fintype.card ι : ℤ) = d)
    (x : ι → E.Point F) (hi : Injective x) (hx : ∑ i, x i ≠ a) :
    Bijective (fun s : L.sects => fun i : ι => s.val (R := .of F F) (x i).toProj)

private lemma exists_reps {G ι : Type} [AddCommGroup G] [Infinite G]
    [Fintype ι] (K : AddSubgroup G) [Finite K] :
    ∃ x : ι → G, Injective (fun i : ι × K => x i.1 + i.2.val) := by
  let e : (G ⧸ K) × K ≃ G := AddSubgroup.addGroupEquivQuotientProdAddSubgroup.symm
  have : Infinite (G ⧸ K) :=
    not_finite_iff_infinite.mp fun _ => (not_finite_iff_infinite.mpr ‹Infinite G›) (Finite.of_equiv _ e)
  let f : ι ↪ (G ⧸ K) := ((Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding).trans
    (Infinite.natEmbedding _)
  choose x hx using (fun i => QuotientAddGroup.mk'_surjective K (f i))
  have hm (a : K) : QuotientAddGroup.mk' K a.val = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr a.property
  refine ⟨x, ?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change x i + a.val = x j + b.val at h
  have e := congrArg (QuotientAddGroup.mk' K) h
  rw [map_add,map_add,hx,hx,hm,hm] at e
  obtain rfl := f.injective (add_right_cancel e)
  exact Prod.ext rfl (Subtype.ext (add_left_cancel h))

theorem unaryStable [UnaryStableInput] [UnaryCover] : UnaryStable where
  stable {E F} _ _ _ {L d a} h hd K ι hι := by
    have : Finite K := Nat.finite_of_card_ne_zero (by intro e; simp [e] at hι; omega)
    have : Finite ι := Nat.finite_of_card_ne_zero (by intro e; simp [e] at hι; omega)
    have := UnaryCover.infinite E F
    let := Fintype.ofFinite K
    let := Fintype.ofFinite ι
    have hc : (Fintype.card (ι × K) : ℤ) = d := by
      simpa [Nat.card_eq_fintype_card] using hι
    obtain ⟨x,hi⟩ := exists_reps (ι := ι) K
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨t,ht⟩ := UnaryCover.surjective E F hd.ne'
      (b - ∑ i : ι × K, (x i.1 + i.2.val))
    have hi' : Injective (fun i : ι × K => t + x i.1 + i.2.val) := by
      simp_rw [add_assoc]
      exact fun _ _ e => hi (add_left_cancel e)
    refine ⟨fun i => t + x i, hi', UnaryStableInput.eval h hd hc _ hi' ?_⟩
    simp_rw [add_assoc]
    beta_reduce at ht
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← natCast_zsmul, hc,
      ht, sub_add_cancel]

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Unary/RR.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open AG Module

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]

namespace AG.Line.HasDiv

def hq (d : ℤ) (a : E.Point F) : ℕ → ℕ
  | 0 => h0 d a
  | 1 => h0 (-d) a
  | _ + 2 => 0

end AG.Line.HasDiv

open Line.HasDiv

class UnaryRR : Prop where
  table : ∀ {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {d : ℤ} {a : E.Point F}, L.HasDiv d a →
    ∀ q, Module.Finite F (L.H q) ∧ finrank F (L.H q) = hq d a q

namespace AG.Line.HasDiv

variable [UnaryRR] {L : Line (E.X F)} {d : ℤ} {a : E.Point F} (h : L.HasDiv d a)

include h

lemma finite_H (q : ℕ) : Module.Finite F (L.H q) := (UnaryRR.table h q).1

lemma finrank_H (q : ℕ) : finrank F (L.H q) = hq d a q := (UnaryRR.table h q).2

lemma subsingleton_H_iff (q : ℕ) : Subsingleton (L.H q) ↔ hq d a q = 0 := by
  have := finite_H h q
  rw [← finrank_zero_iff (R := F), finrank_H h]

lemma acyclic (hd : 0 < d) : L.Acyclic
  | 0, e => (e rfl).elim
  | 1, _ => (subsingleton_H_iff h _).mpr (by
      simp [hq, h0, hd.ne', Int.toNat_of_nonpos (neg_nonpos.mpr hd.le)])
  | _ + 2, _ => (subsingleton_H_iff h _).mpr rfl

lemma finrank_H_pos (hd : 0 < d) : finrank F (L.H 0) = d.toNat := by
  simp [finrank_H h, hq, h0, hd.ne']

lemma concentrated_one (hd : d < 0) : L.Concentrated 1
  | 0, _ => (subsingleton_H_iff h _).mpr (by simp [hq, h0, hd.ne, Int.toNat_of_nonpos hd.le])
  | 1, e => (e rfl).elim
  | _ + 2, _ => (subsingleton_H_iff h _).mpr rfl

lemma finrank_H_neg (hd : d < 0) : finrank F (L.H 1) = (-d).toNat := by
  simp [finrank_H h, hq, h0, hd.ne]

lemma vanishes (hd : d = 0) (ha : a ≠ 0) : L.Vanishes := by
  intro q
  apply (subsingleton_H_iff h _).mpr
  match q with
  | 0 | 1 => simp [hq, h0, hd, ha]
  | _ + 2 => rfl

end AG.Line.HasDiv

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Unary/Mechanism.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.UnaryAux

open CategoryTheory AG AG.Space Function

variable {F : Type} [Field F]

def Detect (X : Space F) : Prop :=
  ∀ {m : Type} [Fintype m] [DecidableEq m]
    (V : Bundle X m) {s t}, s ∈ V.sects → t ∈ V.sects →
      (∀ x : X (.self F), s.map (Fn.eval x) = t.map (Fn.eval x)) → s = t

variable {X : Space F} {m : Type} [Fintype m] [DecidableEq m]

lemma Detect.line (hx : Detect X) {L : Line X} {s t : X.Fn}
    (hs : s ∈ L.sects) (ht : t ∈ L.sects) (he : ∀ x : X (.self F), s x = t x) :
    s = t := by
  have e := hx L.bundle (L.sectsEquiv ⟨s,hs⟩).property (L.sectsEquiv ⟨t,ht⟩).property
    (fun x => Matrix.ext fun _ _ => he x)
  exact congrArg (fun v => v () ()) e

variable [X.Group]

def Fibers (X : Space F) [X.Group] (r : ℕ) (n : ℤ) : Prop :=
  ∀ y : X (.self F), (Nat.card {x // n • x = y} : ℤ) = (n^2)^r

variable {n : ℤ} {r : ℕ}

lemma Fibers.card_ne (h : Fibers X r n) (hn : (n:F) ≠ 0) (y : X (.self F)) :
    (Nat.card {x // n • x = y} : F) ≠ 0 := by
  rw [← Int.cast_natCast, h, Int.cast_pow, Int.cast_pow]
  exact pow_ne_zero _ (pow_ne_zero _ hn)

lemma Fibers.card_pos (h : Fibers X r n) (hn : (n:F) ≠ 0) (y : X (.self F)) :
    0 < Nat.card {x // n • x = y} :=
  Nat.pos_of_ne_zero fun e => h.card_ne hn y (by rw [e,Nat.cast_zero])

lemma Fibers.finite (h : Fibers X r n) (hn : (n:F) ≠ 0) (y : X (.self F)) :
    Finite {x // n • x = y} :=
  Nat.finite_of_card_ne_zero (h.card_pos hn y).ne'

lemma Fibers.surjective (h : Fibers X r n) (hn : (n:F) ≠ 0) :
    Surjective ((n • ·) : X (.self F) → X (.self F)) := by
  intro y
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp (h.card_pos hn y)).1
  exact ⟨x.val,x.property⟩

def Descends (n : ℤ) (L : Line X) : Prop :=
  ∀ {s : X.Fn}, s ∈ (L.pull (n • 𝟙 _)).sects →
  (∀ x y : X (.self F), n • x = n • y → s x = s y) →
  ∃ t ∈ L.sects, (n • 𝟙 X).comap t = s

def BDescends (n : ℤ) (V : Bundle X m) : Prop :=
  ∀ {s}, s ∈ (V.pull (n • 𝟙 _)).sects →
  (∀ x y : X (.self F), n • x = n • y → s.map (Fn.eval x) = s.map (Fn.eval y)) →
  ∃ t ∈ V.sects, t.map (n • 𝟙 X).comap = s

lemma BDescends.line {L : Line X} (h : BDescends n L.bundle) : Descends n L := by
  intro s hs hi
  obtain ⟨t,ht,e⟩ := h (((L.pull _).sectsEquiv ⟨s,hs⟩).property)
    (fun _ _ e => Matrix.ext fun _ _ => hi _ _ e)
  exact ⟨t () (), (L.mem_bundle_sects).mp ht, congrArg (fun v => v () ()) e⟩

omit [X.Group] in

lemma sumCopies_sects (L : Line X) (s : Matrix m Unit X.Fn) :
    s ∈ ((Bundle.free X m).twist L).sects ↔ ∀ i, s i () ∈ L.sects := by
  simp [Bundle.mem_sects, Line.mem_sects, Matrix.smul_mul, ← Matrix.ext_iff]
  exact ⟨fun h i _ t => h t i (), fun h _ t i _ => h i t⟩

lemma Descends.sumCopies {L : Line X} (h : Descends n L) :
    BDescends n ((Bundle.free X m).twist L) := by
  intro s hs hi
  rw [Bundle.pull_twist, Bundle.pull_free, sumCopies_sects] at hs
  choose t ht e using fun i => h (hs i) (fun x y he => congrArg (fun v => v i ()) (hi x y he))
  exact ⟨Matrix.of (fun i _ => t i), (sumCopies_sects ..).mpr ht, Matrix.ext fun i _ => e i⟩

lemma Detect.pull_injective (hx : Detect X)
    (h : Fibers X r n) (hn : (n:F) ≠ 0) (V : Bundle X m) :
    Injective (V.Γpull (n • 𝟙 X)) := by
  intro s t e
  apply Subtype.ext
  apply hx V s.property t.property
  intro x
  obtain ⟨y,rfl⟩ := h.surjective hn x
  exact congrArg (fun v => v.val.map (Fn.eval y)) e

variable {m' m'' : Type} [Fintype m'] [DecidableEq m'] [Fintype m''] [DecidableEq m'']

omit [X.Group] in

lemma pull_Γmap {V : Bundle X m} {U : Bundle X m'} {f}
    (hf : f ∈ V.hom U) (u : X ⟶ X) (s : V.sects) :
    U.Γpull u (Bundle.Γmap hf s) =
      Bundle.Γmap (Bundle.comap_mem u hf) (V.Γpull u s) :=
  Subtype.ext Matrix.map_mul

lemma BDescends.of_exact (hx : Detect X)
    (h : Fibers X r n) (hn : (n:F) ≠ 0)
    {V : Bundle X m} {U : Bundle X m'} {Q : Bundle X m''} {f g}
    (hu : BDescends n U)
    (hf : f ∈ V.hom U) (hg : g ∈ U.hom Q)
    (he : Exact (Bundle.Γmap hf) (Bundle.Γmap hg))
    (hc : g*f = 0)
    (hi : Injective (Bundle.Γmap (Bundle.comap_mem (n • 𝟙 X) hf))) :
    BDescends n V := by
  intro s hs hs'
  obtain ⟨t,ht,e⟩ := hu (Bundle.mul_mem (Bundle.comap_mem (n • 𝟙 X) hf) hs)
    (by
      intro x y e
      rw [Matrix.map_mul,Matrix.map_mul,hs' x y e]
      exact congrArg (fun p => f.map (Fn.eval p) * s.map (Fn.eval y)) e)
  have e' : U.Γpull (n • 𝟙 X) ⟨t,ht⟩ =
      Bundle.Γmap (Bundle.comap_mem (n • 𝟙 X) hf) ⟨s,hs⟩ := Subtype.ext e
  have hz : Bundle.Γmap hg ⟨t,ht⟩ = 0 := by
    apply hx.pull_injective h hn Q
    rw [pull_Γmap, e', map_zero]
    apply Subtype.ext
    rw [Bundle.Γmap_val, Bundle.Γmap_val, ← Matrix.mul_assoc, ← Matrix.map_mul,
      hc, Mat.map_zero, Matrix.zero_mul]
    rfl
  obtain ⟨u,hu⟩ := (he _).mp hz
  have : V.Γpull (n • 𝟙 X) u = ⟨s,hs⟩ := by
    apply hi
    rw [← pull_Γmap hf, hu, e']
  exact ⟨_,u.property,congrArg Subtype.val this⟩

end Conjectures.Bsd.SeedEcTower.UnaryAux

end

end

end


/- Adapted from EC/Unary/Cube.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Line.HasDiv

open CategoryTheory Space

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]

variable {L M : Line (E.X F)} {d e : ℤ} {a b : E.Point F}

omit [E.Smooth F] in

lemma pic_theta_pt (x : pt F ⟶ E.X F) :
    x.pic (E.theta F).pic = 0 := by
  rw [← pic_pull, Curve.theta_pt, map_zero]

lemma iff_poincare :
    L.HasDiv d a ↔ L.pic = d • (E.theta F).pic +
      (E.poincare (𝟙 _) (toPt _ ≫ (-(E.points F a)))).pic := by
  unfold HasDiv
  rw [Space.translate, E.pic_theta_add, comp_pic, pic_theta_pt, map_zero]
  rw [add_zero, id_pic, ← add_assoc, sub_smul, one_smul, sub_add_cancel]

lemma poincare (a : E.Point F) :
    (E.poincare (𝟙 _) (toPt _ ≫ E.points F a)).HasDiv 0 (-a) := by
  rw [iff_poincare, map_neg, neg_neg, zero_smul, zero_add]

variable [CubeLaw]

lemma iff_sub_poincare :
    L.HasDiv d a ↔ L.pic = d • (E.theta F).pic -
      (E.poincare (𝟙 _) (toPt _ ≫ E.points F a)).pic := by
  rw [iff_poincare, Hom.comp_neg, E.pic_poincare_neg_right, sub_eq_add_neg]

lemma add (h : L.HasDiv d a) (k : M.HasDiv e b) :
    (L+M).HasDiv (d+e) (a+b) := by
  rw [iff_sub_poincare] at *
  rw [map_add, h, k, map_add, Hom.comp_add, E.pic_poincare_add_right]
  rw [add_smul]
  abel

lemma neg (h : L.HasDiv d a) : (-L).HasDiv (-d) (-a) := by
  rw [iff_sub_poincare] at *
  rw [map_neg, h, map_neg, Hom.comp_neg, E.pic_poincare_neg_right, neg_smul]
  abel

lemma sub (h : L.HasDiv d a) (k : M.HasDiv e b) :
    (L-M).HasDiv (d-e) (a-b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

lemma zsmul (h : L.HasDiv d a) (n : ℤ) : (n • L).HasDiv (n*d) (n • a) := by
  rw [iff_sub_poincare] at *
  rw [map_zsmul, h, smul_sub, map_zsmul, Hom.comp_zsmul, E.pic_poincare_zsmul_right,
    mul_smul]

lemma nsmul (h : L.HasDiv d a) (n : ℕ) : (n • L).HasDiv (n*d) (n • a) := by
  simpa only [natCast_zsmul] using zsmul h n

lemma sum {ι : Type*} {L : ι → Line (E.X F)} {d : ι → ℤ} {a : ι → E.Point F}
    {S : Finset ι} (h : ∀ i ∈ S, (L i).HasDiv (d i) (a i)) :
    (∑ i ∈ S, L i).HasDiv (∑ i ∈ S, d i) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..))
      (ih fun _ hmem => h _ (Finset.mem_insert_of_mem hmem))

omit [E.Smooth F] [CubeLaw] in

private lemma comp_toPt {X Y : Space F} (f : X ⟶ Y) : f ≫ toPt _ = toPt _ := rfl

lemma pull_int (h : L.HasDiv d a) (n : ℤ) :
    (L.pull (n • 𝟙 _)).HasDiv (d*n^2) (n • a) := by
  rw [iff_sub_poincare] at *
  rw [pic_pull, h, map_sub, map_zsmul, E.pic_theta_zsmul, id_pic, ← mul_smul,
    E.pic_pull_poincare, Category.comp_id, ← Category.assoc, comp_toPt, E.pic_poincare_zsmul_left,
    map_zsmul, Hom.comp_zsmul, E.pic_poincare_zsmul_right]

lemma pull_translate (h : L.HasDiv d a) (b : E.Point F) :
    (L.pull (Space.translate (E.points F b))).HasDiv d (a - d • b) := by
  rw [iff_sub_poincare] at *
  rw [pic_pull, h, map_sub, map_zsmul, E.pic_pull_poincare, Category.comp_id,
    ← Category.assoc, comp_toPt, Space.translate, E.pic_theta_add, id_pic,
    comp_pic, pic_theta_pt, map_zero, add_zero, E.pic_poincare_add_left]
  have hp : (E.poincare (E.points F b) (E.points F a)).pic = 0 := by
    simp [E.pic_poincare, pic_theta_pt]
  rw [← E.pic_pull_poincare (E.points F b), hp, map_zero, add_zero,
    map_sub, map_zsmul, Hom.comp_sub, Hom.comp_zsmul, E.pic_poincare_sub_right,
    E.pic_poincare_zsmul_right, smul_add]
  abel

lemma pull_step (h : L.HasDiv d a) (n : ℤ) (b : E.Point F) :
    (L.pull (n • 𝟙 _ + (toPt _ ≫ E.points F b))).HasDiv (d*n^2) (n • (a - d • b)) :=
  (h.pull_translate b).pull_int n

end Conjectures.Bsd.SeedEcTower.AG.Line.HasDiv

end

end

end


/- Adapted from EC/Unary/Detect.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.UnaryAux

open AG AG.Space

variable [UnaryCover] (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F]

private lemma dense_curve : (E.X F).Dense Set.univ := by
  have := UnaryCover.infinite E F
  have := Infinite.of_injective _ (E.points F).injective
  exact Curve.dense_of_infinite Set.infinite_univ

lemma detect_curve : Detect (E.X F) := by
  intro _ _ _ _ _ _ hs ht e
  exact (dense_curve E F).eq_hom_value hs ht (fun _ _ => e _)

variable {ι : Type}

lemma detect_pi (E : ι → Curve) [∀ i, (E i).Smooth F] :
    Detect (pi fun i => (E i).X F) := by
  intro _ _ _ _ _ _ hs ht e
  exact (Dense.pi (fun i => dense_curve (E i) F)).eq_hom_value hs ht (fun _ _ => e _)

end Conjectures.Bsd.SeedEcTower.UnaryAux

end

end


/- Adapted from EC/Unary/Grid.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.UnaryAux

open CategoryTheory AG AG.Space Function

section

variable {F : Type} [CommRing F] {ι : Type} [Fintype ι] {X : ι → Space F}

variable (L : ∀ i, Line (X i)) {J : ι → Type}

def box : Line (pi X) := ∑ i, (L i).pull (proj X i)

lemma pull_box {Y : ι → Space F} (f : ∀ i, Y i ⟶ X i) (g : pi Y ⟶ pi X)
    (hg : ∀ i, g ≫ proj X i = proj Y i ≫ f i) :
    (box L).pull g = box (fun i => (L i).pull (f i)) := by
  change Line.pullAdd g (∑ i, _) = _
  rw [map_sum]
  unfold box
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((L i).pull (proj X i)).pull g = _
  rw [← Line.pull_comp, hg]
  rfl

lemma nsmul_box (d : ℕ) :
    d • box L = box (fun i => d • L i) := by
  simp [box, Finset.smul_sum]

variable [IsLocalRing F]

def ev {Y : Space F} (L : Line Y) {K : Type} (x : K → Y (.self F)) :
    L.sects →ₗ[F] (K → F) :=
  LinearMap.pi fun k => L.Γeval (x k)

@[simp] lemma ev_apply {Y : Space F} (L : Line Y) {K : Type} (x : K → Y (.self F))
    (s : L.sects) (k : K) :
    ev L x s k = s.val (x k) := rfl

variable (x : ∀ i, J i → X i (.self F))

def grid (j : ∀ i, J i) : pi X (.self F) := fun i => x i (j i)

lemma ev_box_surjective [∀ i, Finite (J i)] (hs : ∀ i, Surjective (ev (L i) (x i))) :
    Surjective (ev (box L) (grid x)) := by
  classical
  let := Fintype.ofFinite (∀ i, J i)
  have ex (j : ∀ i, J i) : ∃ s, ev (box L) (grid x) s = Pi.single j 1 := by
    choose s he using fun i => hs i (Pi.single (j i) 1)
    refine ⟨⟨_, Line.prod_mem Finset.univ _ (fun i _ =>
      Line.comap_mem _ (proj X i) (s i).property)⟩, ?_⟩
    funext k
    change (Fn.eval (grid x k) (∏ i, (proj X i).comap (s i).val) : F) = _
    rw [map_prod]
    change ∏ i, ev (L i) (x i) (s i) (k i) = _
    simp_rw [he]
    by_cases h : k = j
    · simp [h]
    rw [Pi.single_eq_of_ne h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi _)
  intro v
  choose s he using ex
  refine ⟨∑ j, v j • s j, ?_⟩
  rw [map_sum]
  simp_rw [map_smul, he]
  ext
  simp [Finset.sum_apply, Pi.single_apply]

end

variable {F : Type} [Field F] {ι : Type} [Fintype ι] {X : ι → Space F}

variable (L : ∀ i, Line (X i)) {J : ι → Type} (x : ∀ i, J i → X i (.self F))

lemma box_vary (hp : ∀ i (p : pt F ⟶ X i), (L i).pull p = 0)
    (p : pt F ⟶ pi X) (i : ι) :
    (box L).pull (vary p i) = L i := by
  change Line.pullAdd _ (∑ i, _) = _
  rw [map_sum, Finset.sum_eq_single i]
  · change (L i).pull (vary p i ≫ proj X i) = _
    rw [show vary p i ≫ proj X i = 𝟙 _ from Hom.ext _ _ (fun _ => vary_same ..)]
    rfl
  · intro j _ h
    change (L j).pull (vary p i ≫ proj X j) = _
    rw [show vary p i ≫ proj X j = toPt _ ≫ p ≫ proj X j from
      Hom.ext _ _ (fun _ => vary_ne _ h _), Line.pull_comp, hp]
    rfl
  · simp

lemma ev_box_injective (hd : Detect (pi X))
    (hp : ∀ i (p : pt F ⟶ X i), (L i).pull p = 0)
    (hi : ∀ i, Injective (ev (L i) (x i))) :
    Injective (ev (box L) (grid x)) := by
  classical
  intro s t he
  apply Subtype.ext
  apply hd.line s.property t.property
  suffices h : ∀ (S : Finset ι) (y : pi X (.self F)),
      (∀ i, i ∉ S → y i ∈ Set.range (x i)) → s.val y = t.val y from
    fun y => h Finset.univ y (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y h
    choose j hj using fun i => h i (by simp)
    rw [show y = grid x j from (funext hj).symm]
    exact congrFun he j
  | @insert i S _ ih =>
    intro y h
    let f := vary (ofValue y) i
    have hi' : Injective (ev ((box L).pull f) (x i)) := by
      rw [box_vary _ hp]; exact hi i
    have e : (box L).Γpull f s = (box L).Γpull f t := by
      apply hi'
      funext j
      apply ih (f (x i j))
      intro k hk
      by_cases hki : k = i
      · subst k
        rw [show f _ i = _ from vary_same ..]
        exact ⟨j,rfl⟩
      rw [show f _ k = _ from vary_ne _ hki _]
      change value (ofValue y) k ∈ _
      rw [value_ofValue]
      exact h k (by simp [hki,hk])
    rw [← vary_eq y y i (fun _ _ => rfl)]
    exact congrArg (fun v => v.val (y i)) e

variable [∀ i, (X i).Group]

lemma descends_box_of_samples (n : ℤ) [∀ i, Finite (J i)]
    (hd : Detect (pi X))
    (hp : ∀ i (p : pt F ⟶ X i), (L i).pull p = 0)
    (hs : ∀ i, Surjective (ev (L i) (fun j => n • x i j)))
    (hi : ∀ i, Injective (ev ((L i).pull (n • 𝟙 _))
      (fun z : {z : X i (.self F) // ∃ j, n • z = n • x i j} => z.val))) :
    Descends n (box L) := by
  intro s hmem hinv
  obtain ⟨t,et⟩ := ev_box_surjective L (fun i j => n • x i j) hs (fun j => s (grid x j))
  refine ⟨_, t.property, ?_⟩
  let u : ∀ i, {z : X i (.self F) // ∃ j, n • z = n • x i j} → X i (.self F) :=
    fun _ z => z.val
  have h : Injective (ev ((box L).pull (n • 𝟙 _)) (grid u)) := by
    rw [pull_box L (fun i => n • 𝟙 (X i)) _ (fun _ => rfl)]
    exact ev_box_injective _ _ hd (fun i p => hp i (p ≫ (n • 𝟙 (X i)))) hi
  suffices e : (box L).Γpull (n • 𝟙 _) t = ⟨s,hmem⟩ from congrArg Subtype.val e
  apply h
  funext z
  choose j hj using fun i => (z i).property
  have eq : n • grid u z = n • grid x j := funext hj
  change t.val (n • grid u z) = s (grid u z)
  rw [eq, hinv _ _ eq]
  exact congrFun et j

end Conjectures.Bsd.SeedEcTower.UnaryAux

end

end

end


/- Adapted from EC/Unary/Orthogonal.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.UnaryAux

open CategoryTheory AG AG.Space Function

variable {F : Type} [Field F] {X : Space F} [X.Group] {n : ℤ} {r : ℕ}

lemma deck_translate_comp (a : X (.self F)) (ha : n • a = 0) :
    Space.translate (ofValue a) ≫ (n • 𝟙 X) = n • 𝟙 X := by
  have ha' : n • ofValue a = 0 := by
    apply value_injective
    simpa
  rw [Hom.comp_zsmul, Category.comp_id, Space.translate, smul_add, ← Hom.comp_zsmul,
    ha', Hom.comp_zero, add_zero]

lemma deck_translate_apply (a x : X (.self F)) :
    Space.translate (ofValue a) x = x + a := by
  change x + value (ofValue a) = _
  rw [value_ofValue]

lemma deck_translate_mem_line {L : Line X} {u : X.Fn}
    (hu : u ∈ (L.pull (n • 𝟙 X)).sects)
    (a : X (.self F)) (ha : n • a = 0) :
    (Space.translate (ofValue a)).comap u ∈ (L.pull (n • 𝟙 X)).sects := by
  have h := Line.comap_mem _ (Space.translate (ofValue a)) hu
  rw [← Line.pull_comp, deck_translate_comp _ ha] at h
  exact h

omit [X.Group] in

private lemma eval_mul_inv (u : X.Fnˣ) (x : X (.self F)) :
    u.val x * u⁻¹.val x = 1 :=
  congrArg (Fn.eval x) (Units.mul_inv u)

private lemma noninvariant (hx : Detect X)
    (hn : (n:F) ≠ 0) (hfib : Fibers X r n)
    (hd : ∀ L : Line X, Descends n L)
    {L : Line X} (hne : L.pic ≠ 0)
    (u : X.Fnˣ) (hu : u.val ∈ (L.pull (n • 𝟙 X)).sects) :
    ∃ a : X (.self F), n • a = 0 ∧ ∃ x, u.val (x+a) ≠ u.val x := by
  by_contra! hi
  have e (x y : X (.self F)) (h : n • x = n • y) : u.val x = u.val y := by
    simpa using hi (x-y) (by rw [smul_sub,h,sub_self]) y
  obtain ⟨t,ht,et⟩ := hd L hu e
  obtain ⟨s,hs,es⟩ := hd (-L) (Line.inv_mem hu) (by
    intro x y h
    apply (u.isUnit.map (Fn.eval x)).mul_left_cancel
    change u.val x * _ = u.val x * _
    rw [eval_mul_inv, e x y h, eval_mul_inv])
  have g : t * s = 1 := by
    apply hx.line (Line.mul_mem ht hs) (by rw [add_neg_cancel]; exact Line.one_mem)
    intro x
    obtain ⟨y,rfl⟩ := hfib.surjective hn x
    have : (n • 𝟙 X).comap (t*s) = 1 := by rw [map_mul, et, es, Units.mul_inv]
    exact congrArg (Fn.eval y) this
  exact hne (Line.pic_eq_zero.mpr ⟨_,ht,IsUnit.of_mul_eq_one _ g⟩)

lemma sum_fiber_zero [X.ProperConnected] (hx : Detect X)
    (hn : (n:F) ≠ 0) (hfib : Fibers X r n)
    (hd : ∀ L : Line X, Descends n L)
    {L : Line X} (hne : L.pic ≠ 0)
    (u : X.Fnˣ) (hu : u.val ∈ (L.pull (n • 𝟙 X)).sects)
    (y : X (.self F)) [Fintype {x // n • x = y}] :
    ∑ x : {x // n • x = y}, u.val x.val = 0 := by
  obtain ⟨a,ha,x,hx⟩ := noninvariant hx hn hfib hd hne u hu
  let c := (Space.translate (ofValue a)).comap u.val * u⁻¹.val
  have hc := Line.mul_mem (deck_translate_mem_line hu a ha) (Line.inv_mem hu)
  rw [add_neg_cancel, Line.mem_zero] at hc
  have eq (z : X (.self F)) : c x * u.val z = u.val (z+a) := by
    rw [show c x = c z from reg_const hc x z]
    unfold c
    rw [Fn.mul_apply]
    rw [mul_assoc, mul_comm _ (u.val z), eval_mul_inv, mul_one,
      Hom.comap_apply, deck_translate_apply]
  have hne : c x ≠ 1 := fun e => hx ((eq x).symm.trans (by rw [e,one_mul]))
  let e : {x // n • x = y} ≃ {x // n • x = y} := {
    toFun z := ⟨z.val+a, by rw [smul_add, z.property, ha, add_zero]⟩
    invFun z := ⟨z.val-a, by rw [smul_sub, z.property, ha, sub_zero]⟩
    left_inv z := Subtype.ext (add_sub_cancel_right ..)
    right_inv z := Subtype.ext (sub_add_cancel ..)
  }
  by_contra h
  apply hne
  apply mul_right_cancel₀ h
  rw [one_mul, Finset.mul_sum]
  exact Fintype.sum_equiv e _ _ fun z => eq z.val

theorem deckFacts [X.ProperConnected] (hx : Detect X)
    (hfib : ∀ {n : ℤ}, (n:F) ≠ 0 → Fibers X r n)
    (hd : ∀ {n : ℤ}, (n:F) ≠ 0 → ∀ L : Line X, Descends n L) :
    DeckFacts X r where
  injective {n} hn {f g} h L s t e := by
    apply Subtype.ext
    apply hx.line s.property t.property
    intro x
    obtain ⟨y,rfl⟩ := (hfib hn).surjective hn x
    change s.val ((n • 𝟙 X) y) = t.val ((n • 𝟙 X) y)
    rw [← h]
    exact congrArg (fun v => v.val (g y)) e
  invariant {n} hn {f g} h h' {L s} hs hi := by
    have hmem : g.comap s ∈ (L.pull (n • 𝟙 X)).sects := by
      rw [← h, Line.pull_comp]
      exact Line.comap_mem _ _ hs
    obtain ⟨t,ht,e⟩ := hd hn L hmem (by
      intro x y e
      apply hi (g x) (g y)
      change (g ≫ f) x = (g ≫ f) y
      rw [h]
      exact e)
    refine ⟨t,ht,hx.line (Line.comap_mem _ _ ht) hs ?_⟩
    intro x
    obtain ⟨y,rfl⟩ := (hfib hn).surjective hn x
    change f.comap t ((n • 𝟙 X) y) = s ((n • 𝟙 X) y)
    rw [← h']
    rw [← h] at e
    exact congrArg (Fn.eval (f y)) e
  matrix {n} hn {I J} _ _ _ _ hI hJ H L hL u hu hu' y z hi hz := by
    intro A
    let := (hfib hn).finite hn y
    let := Fintype.ofFinite {x // n • x = y}
    have hc : Nat.card {x // n • x = y} = Fintype.card J := by
      exact_mod_cast ((hfib hn y).trans hJ.symm)
    let e : J ≃ {x // n • x = y} :=
      Equiv.ofBijective (fun j => ⟨z j,hz j⟩) ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ he => hi (congrArg Subtype.val he),
          by rw [← hc,Nat.card_eq_fintype_card]⟩)
    let v := fun i => (hu' i).unit
    let B : Matrix I J F := Matrix.of fun i j =>
      (Fintype.card J : F)⁻¹ * (v i)⁻¹.val (z j)
    suffices h : B * A = 1 from ⟨B,h,
      (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by omega)).mp h⟩
    ext i k
    let w := (v i)⁻¹ * v k
    rw [Matrix.mul_apply]
    change ∑ j : J, (Fintype.card J : F)⁻¹ * (v i)⁻¹.val (z j) * (v k).val (z j) = _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    change (Fintype.card J : F)⁻¹ * ∑ j : J, w.val (z j) = _
    by_cases hik : i = k
    · subst k
      rw [show w = 1 from inv_mul_cancel _, Matrix.one_apply_eq]
      change (Fintype.card J : F)⁻¹ * ∑ _j : J, (1:F) = _
      rw [Finset.sum_const, Finset.card_univ, nsmul_one, ← hc]
      exact inv_mul_cancel₀ ((hfib hn).card_ne hn y)
    · have hpic : (L i - L k).pic ≠ 0 := by
        rw [map_sub]
        exact sub_ne_zero.mpr fun he => hik (hL he)
      have hw : w.val ∈ ((L i - L k).pull (n • 𝟙 X)).sects := by
        have g := Line.mul_mem (Line.inv_mem (u := v i) (hu i)) (hu k)
        rw [neg_sub, sub_add_sub_cancel] at g
        exact g
      have h : ∑ j, w.val (z j) = 0 :=
        (e.sum_comp (fun x => w.val x.val)).trans (sum_fiber_zero hx hn (hfib hn) (hd hn)
          hpic w hw y)
      rw [h, mul_zero, Matrix.one_apply_ne hik]

lemma Descends.of_retract {Y : Space F} [Y.Group]
    (hd : ∀ L : Line X, Descends n L)
    (i : Y ⟶ X) (p : X ⟶ Y) (h : i ≫ p = 𝟙 Y)
    (hi : i ≫ (n • 𝟙 X) = (n • 𝟙 Y) ≫ i)
    (hp : (n • 𝟙 X) ≫ p = p ≫ (n • 𝟙 Y))
    (L : Line Y) : Descends n L := by
  intro s hs hsinv
  have hmem : p.comap s ∈ ((L.pull p).pull (n • 𝟙 X)).sects := by
    rw [← Line.pull_comp, hp, Line.pull_comp]
    exact Line.comap_mem _ _ hs
  obtain ⟨t,ht,e⟩ := hd _ hmem (by
    intro x y hxy
    apply hsinv (p x) (p y)
    change (p ≫ (n • 𝟙 Y)) x = (p ≫ (n • 𝟙 Y)) y
    rw [← hp]
    exact congrArg (fun v => p v) hxy)
  refine ⟨i.comap t, ?_, ?_⟩
  · have hh := Line.comap_mem _ i ht
    rw [← Line.pull_comp, h, Line.pull_id] at hh
    exact hh
  · change ((n • 𝟙 Y) ≫ i).comap t = _
    rw [← hi]
    change i.comap ((n • 𝟙 X).comap t) = _
    rw [e]
    change (i ≫ p).comap s = _
    rw [h]
    rfl

end Conjectures.Bsd.SeedEcTower.UnaryAux

end

end

end


/- Adapted from EC/Unary/Average.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.UnaryAux

open CategoryTheory AG AG.Space Function

variable {F : Type} [Field F] {X : Space F} [X.Group] {r : ℕ} {n : ℤ}

variable {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

omit [X.Group] in

private lemma bundle_pull_comp (V : Bundle X m) (f g : X ⟶ X) :
    (V.pull g).pull f = V.pull (f ≫ g) := rfl

private lemma deck_translate_mem {V : Bundle X m} {s}
    (hs : s ∈ (V.pull (n • 𝟙 X)).sects)
    (a : X (.self F)) (ha : n • a = 0) :
    s.map (Space.translate (ofValue a)).comap ∈ (V.pull (n • 𝟙 X)).sects := by
  let f := Space.translate (ofValue a)
  have h₀ := Bundle.comap_mem f hs
  rw [Bundle.pull_free] at h₀
  have h : s.map f.comap ∈ ((V.pull (n • 𝟙 X)).pull f).sects := h₀
  have eq : (V.pull (n • 𝟙 X)).pull f = V.pull (Space.translate (ofValue a) ≫ (n • 𝟙 X)) :=
    bundle_pull_comp ..
  rw [eq] at h
  rw [deck_translate_comp a ha] at h
  exact h

omit [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] in

private lemma deck_translate_fixed (g : Matrix m m' X.Fn)
    (a : X (.self F)) (ha : n • a = 0) :
    (g.map (n • 𝟙 X).comap).map (Space.translate (ofValue a)).comap =
      g.map (n • 𝟙 X).comap :=
  congrArg (fun v : X ⟶ X => g.map v.comap) (deck_translate_comp a ha)

private lemma sum_translate_invariant (s : X.Fn) [Fintype {a : X (.self F) // n • a = 0}]
    (x y : X (.self F)) (h : n • x = n • y) :
    ∑ a : {a : X (.self F) // n • a = 0}, s (x + a.val) =
      ∑ a : {a : X (.self F) // n • a = 0}, s (y + a.val) := by
  let e : Equiv.Perm {a : X (.self F) // n • a = 0} := {
    toFun a := ⟨(x-y) + a.val, by rw [smul_add, smul_sub, h, sub_self, zero_add, a.property]⟩
    invFun a := ⟨-(x-y) + a.val, by
      rw [smul_add, smul_neg, smul_sub, h, sub_self, neg_zero, zero_add, a.property]⟩
    left_inv _ := Subtype.ext (neg_add_cancel_left ..)
    right_inv _ := Subtype.ext (add_neg_cancel_left ..)
  }
  refine Fintype.sum_equiv e _ _ fun a => ?_
  change s _ = s (y + ((x-y)+a.val))
  rw [← add_assoc, add_sub_cancel]

lemma lift_of_pull_section (hx : Detect X)
    (hn : (n:F) ≠ 0) (hfib : Fibers X r n)
    {V : Bundle X m} {W : Bundle X m'} {g}
    (hd : BDescends n V) (hg : g ∈ V.hom W)
    (t : W.sects) (s : (V.pull (n • 𝟙 X)).sects)
    (hs : Bundle.Γmap (Bundle.comap_mem (n • 𝟙 X) hg) s = W.Γpull (n • 𝟙 X) t) :
    ∃ t', Bundle.Γmap hg t' = t := by
  let K := {a : X (.self F) // n • a = 0}
  have : Finite K := hfib.finite hn 0
  let := Fintype.ofFinite K
  let v (a : K) : (V.pull (n • 𝟙 X)).sects :=
    ⟨_, deck_translate_mem s.property a.val a.property⟩
  have hv (a : K) : Bundle.Γmap (Bundle.comap_mem (n • 𝟙 X) hg) (v a) =
      W.Γpull (n • 𝟙 X) t := by
    apply Subtype.ext
    rw [Bundle.Γmap_val, Bundle.Γpull_val, ← deck_translate_fixed g _ a.property]
    dsimp only [v]
    rw [← Matrix.map_mul,
      ← Bundle.Γmap_val (Bundle.comap_mem (n • 𝟙 X) hg), hs, Bundle.Γpull_val,
      deck_translate_fixed _ _ a.property]
  obtain ⟨w,hw,e⟩ := hd (∑ a, v a).property (by
    intro x y hxy
    ext i j
    simp only [Submodule.coe_sum, Matrix.map_apply, Matrix.sum_apply, map_sum, v]
    change (∑ a : K, s.val i j (Space.translate (ofValue a.val) x)) =
      ∑ a : K, s.val i j (Space.translate (ofValue a.val) y)
    simp_rw [deck_translate_apply]
    exact sum_translate_invariant (s.val i j) _ _ hxy)
  have hc : (Fintype.card K : F) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]
    exact hfib.card_ne hn 0
  refine ⟨(Fintype.card K : F)⁻¹ • (⟨w,hw⟩ : V.sects), ?_⟩
  apply hx.pull_injective hfib hn
  have e' : V.Γpull (n • 𝟙 X) ⟨w,hw⟩ = ∑ a, v a := Subtype.ext e
  rw [map_smul, map_smul, pull_Γmap, e', map_sum]
  simp_rw [hv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F,
    inv_smul_smul₀ hc]

end Conjectures.Bsd.SeedEcTower.UnaryAux

end

end

end


/- Adapted from EC/Unary/Shift.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.UnaryAux

open CategoryTheory AG AG.Space Function

variable {F : Type} [Field F] {X : Space F}

variable {m p j : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype j] [DecidableEq j]

structure Shift (u : X ⟶ X) (V : Bundle X m) (U : Bundle X p) (W : Bundle X j) where
  f : Matrix p m X.Fn
  g : Matrix j p X.Fn
  hf : f ∈ V.hom U
  hg : g ∈ U.hom W
  comp : g * f = 0
  exactΓ : Exact (Bundle.Γmap hf) (Bundle.Γmap hg)
  inj' : Injective (Bundle.Γmap (Bundle.comap_mem u hf))
  acyclic' : (U.pull u).Acyclic
  delta (q : ℕ) : W.H q →ₗ[F] V.H (q+1)
  delta' (q : ℕ) : (W.pull u).H q →ₗ[F] (V.pull u).H (q+1)
  exact (q) : Exact (Bundle.Hmap hg q) (delta q)
  exact' (q) : Exact (Bundle.Hmap (Bundle.comap_mem u hg) q) (delta' q)
  surj (q) : Surjective (delta q)
  pull (q) (x) : delta' q (W.Hpull u q x) = V.Hpull u (q+1) (delta q x)

structure Shifts (u : X ⟶ X) (T : Line X) : Prop where
  admissible : X.Admissible
  exists_shift {m : Type} [Fintype m] [DecidableEq m] (V : Bundle X m) :
    ∃ (d : ℕ) (_ : 0 < d)
      (p : Type) (_ : Fintype p) (_ : DecidableEq p)
      (j : Type) (_ : Fintype j) (_ : DecidableEq j)
      (W : Bundle X j),
      Nonempty (Shift u V ((Bundle.free X p).twist (d • T)) W)

variable [X.Group] {n : ℤ} {r : ℕ} {T : Line X}

theorem Shifts.descends (hs : Shifts (n • 𝟙 _) T)
    (hx : Detect X) (hn : (n:F) ≠ 0) (hfib : Fibers X r n)
    (hd : ∀ d : ℕ, 0 < d → Descends n (d • T))
    (V : Bundle X m) : BDescends n V := by
  obtain ⟨d,hpos,_,_,_,_,_,_,_,⟨s⟩⟩ := hs.exists_shift V
  exact BDescends.of_exact hx hfib hn (Descends.sumCopies (hd d hpos)) s.hf s.hg s.exactΓ s.comp s.inj'

lemma Shift.step [X.Admissible] {V : Bundle X m} {U : Bundle X p} {W : Bundle X j}
    (s : Shift (n • 𝟙 _) V U W)
    (hx : Detect X) (hn : (n:F) ≠ 0) (hfib : Fibers X r n)
    (hd : BDescends n U) (q : ℕ) (ih : Injective (W.Hpull (n • 𝟙 _) q)) :
    Injective (V.Hpull (n • 𝟙 _) (q+1)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hz
  obtain ⟨y,rfl⟩ := s.surj q x
  rw [← s.pull] at hz
  obtain ⟨z,ez⟩ := (s.exact' q _).mp hz
  rcases q with _ | q
  · obtain ⟨t,rfl⟩ := W.toH0_bijective.surjective y
    obtain ⟨v,rfl⟩ := (U.pull _).toH0_bijective.surjective z
    rw [Bundle.Hmap_toH0, Bundle.Hpull_toH0] at ez
    obtain ⟨w,ew⟩ := lift_of_pull_section hx hn hfib hd s.hg t v
      ((W.pull _).toH0_bijective.injective ez)
    exact (s.exact 0 _).mpr ⟨U.toH0 w, by rw [Bundle.Hmap_toH0, ew]⟩
  · have hy : y = 0 := by
      apply ih
      rw [← ez, (s.acyclic' _ q.succ_ne_zero).allEq z 0, map_zero, map_zero]
    rw [hy, map_zero]

theorem Shifts.injective (hs : Shifts (n • 𝟙 _) T)
    (hx : Detect X) (hn : (n:F) ≠ 0) (hfib : Fibers X r n)
    (hd : ∀ d : ℕ, 0 < d → Descends n (d • T))
    (V : Bundle X m) (q : ℕ) : Injective (V.Hpull (n • 𝟙 _) q) := by
  have := hs.admissible
  induction q generalizing m with
  | zero =>
    intro x y e
    obtain ⟨x,rfl⟩ := V.toH0_bijective.surjective x
    obtain ⟨y,rfl⟩ := V.toH0_bijective.surjective y
    rw [Bundle.Hpull_toH0, Bundle.Hpull_toH0] at e
    rw [hx.pull_injective hfib hn V ((V.pull _).toH0_bijective.injective e)]
  | succ q ih =>
    obtain ⟨d,hpos,_,_,_,_,_,_,_,⟨s⟩⟩ := hs.exists_shift V
    exact s.step hx hn hfib (Descends.sumCopies (hd d hpos)) q (ih _)

end Conjectures.Bsd.SeedEcTower.UnaryAux

end

end

end


/- Adapted from EC/Unary/Positive.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.UnaryAux

open CategoryTheory AG AG.Space Function

section Fibers

variable [UnaryCover]

lemma fibers_curve (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F]
    {n : ℤ} (hn : (n:F) ≠ 0) : Fibers (E.X F) 1 n := by
  intro y
  obtain ⟨y,rfl⟩ := (E.project F).surjective y
  let e := Equiv.subtypeEquiv (E.project F).toEquiv
    (p := fun x => n • x = y) (q := fun x => n • x = E.project F y) (fun x => by
      change _ ↔ n • E.project F x = _
      rw [← map_zsmul, EmbeddingLike.apply_eq_iff_eq])
  rw [pow_one]
  exact (congrArg (fun t : ℕ => (t : ℤ)) (Nat.card_congr e.symm)).trans
    (UnaryCover.card E F hn y)

lemma fibers_pi {ι : Type} [Finite ι] (E : ι → Curve) (F : Type) [Field F] [IsAlgClosed F]
    [∀ i, (E i).Smooth F] {n : ℤ} (hn : (n:F) ≠ 0) :
    Fibers (pi fun i => (E i).X F) (Nat.card ι) n := by
  intro y
  let e : {x // n • x = y} ≃ (∀ i, {x // n • x = y i}) := {
    toFun z i := ⟨z.val i, congrFun z.property i⟩
    invFun w := ⟨fun i => (w i).val, funext fun i => (w i).property⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  let := Fintype.ofFinite ι
  rw [Nat.card_congr e, Nat.card_pi, Nat.cast_prod]
  simp_rw [fun i => fibers_curve (E i) F hn (y i)]
  simp [Nat.card_eq_fintype_card]

end Fibers

section Samples

variable [UnaryCover] [UnaryStable] [Unary] [CubeLaw]

variable {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]

lemma curve_samples (hx : Detect (E.X F))
    {L : Line (E.X F)} {d : ℕ} {a : E.Point F} (hL : L.HasDiv d a) (hd : 0 < d)
    {n : ℤ} (hn : (n:F) ≠ 0) :
    ∃ x : Fin d → E.X F (.self F),
      Surjective (ev L (fun j => n • x j)) ∧
      Injective (ev (L.pull (n • 𝟙 _))
        (fun z : {z // ∃ j, n • z = n • x j} => z.val)) := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have hn' : n ≠ 0 := by rintro rfl; simp at hn
  let K : AddSubgroup (E.Point F) := (AddMonoidHom.mk' (n • ·) (smul_add n)).ker
  have hk : (Nat.card K : ℤ) = n^2 := UnaryCover.card E F hn 0
  obtain ⟨y,-,hi⟩ := UnaryStable.stable (hL.pull_int n)
    (mul_pos hd' (sq_pos_of_ne_zero hn')) K (Fin d) (by rw [hk, Nat.card_fin])
  let x : Fin d → E.X F (.self F) := fun i => (y i).toProj
  have hz : Injective (ev (L.pull (n • 𝟙 _))
      (fun z : {z // ∃ j, n • z = n • x j} => z.val)) := by
    intro s t e
    apply hi.injective
    funext i
    exact congrFun e ⟨_,i.1, by
      have he : n • i.2.val = 0 := i.2.property
      change n • E.project F (y i.1 + i.2.val) = n • E.project F (y i.1)
      rw [← map_zsmul, smul_add, he, add_zero, map_zsmul]⟩
  refine ⟨x, ?_, hz⟩
  have := hL.finite
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hL.finrank_pos hd', Module.finrank_pi]; simp)).mp
  intro s t e
  have he : L.Γpull (n • 𝟙 _) s = L.Γpull (n • 𝟙 _) t := by
    apply hz
    funext z
    change s.val (n • z.val) = t.val (n • z.val)
    obtain ⟨j,hj⟩ := z.property
    rw [hj]
    exact congrFun e j
  apply Subtype.ext
  apply hx.line s.property t.property
  intro z
  obtain ⟨w,rfl⟩ := (fibers_curve E F hn).surjective hn z
  exact congrArg (fun v => v.val w) he

end Samples

variable [UnaryCover] [UnaryStable] [Unary] [CubeLaw]

variable {ι : Type} [Fintype ι] (E : ι → Curve) (F : Type) [Field F]

variable [IsAlgClosed F] [∀ i, (E i).Smooth F]

lemma theta_descends
    (hx : ∀ i, Detect ((E i).X F))
    (hx' : Detect (pi fun i => (E i).X F))
    {n : ℤ} (hn : (n:F) ≠ 0) {d : ℕ} (hd : 0 < d) :
    Descends n (d • box (fun i => (E i).theta F)) := by
  choose x hs hi using fun i => curve_samples (hx i)
    (Line.HasDiv.nsmul_theta d) hd hn
  rw [nsmul_box]
  refine descends_box_of_samples _ x _ hx' ?_ hs hi
  intro i p
  rw [Line.pull_nsmul, Curve.theta_pt, smul_zero]

end Conjectures.Bsd.SeedEcTower.UnaryAux

end

end

end
