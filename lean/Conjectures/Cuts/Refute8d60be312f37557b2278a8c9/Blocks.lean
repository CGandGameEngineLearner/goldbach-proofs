import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Plates
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Revaluation

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.PP.Completion -/
noncomputable section FromC02PPCompletion

noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Set
open scoped ENNReal

universe u
variable {X : Type u} [ShiftLat X]

structure Cloud (X : Type u) [ShiftLat X] where
  space : Type u
  [bt : BT space]
  f : X → space
  zero : f 0 = 0
  inf (x y) : f (x ⊓ y) = f x ⊓ f y
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  length (x) : len (f x) = len x
  lift (x s) : f (shift x s) = shift (f x) s
  dense : DenseRange f
  sq (x y) : dist (f x) (f y) ^ 2 = 2 * ∫ t in Ioi 0, call x y t + call y x t

instance cloudBuilding (Q : Cloud X) : BT Q.space := Q.bt

namespace Cloud
open Conjectures.Bsd.SeedC03.HeckeWeil.AR.Revaluation ELat

local instance : ExtendedAPI.{u} := extendedAPI

variable {Y : Type u} [ShiftLat Y] [MetricSpace Y] [IsD1 Y]

local instance : ELat Y := Revaluation.instELat
local instance [CompleteSpace Y] : Full Y := Revaluation.instFull

variable (hi : ∀ x y : X, IntegrableOn (call x y) (Ioi 0))
variable {p : X → Y} (h : PoolHom p)

include h in
lemma call_eq (x y : X) (t : ℝ) :
    eCall (p x) (p y) t = ENNReal.ofReal (call x y t) := by
  change ENNReal.ofReal (call (p x) (p y) t) = _
  rw [call, gap, ← h.shift, ← h.inf, h.len, h.len]
  rfl

include hi h

lemma sq_eq (x y : X) :
    eD (p x) (p y) ^ 2 =
      ENNReal.ofReal (2 * ∫ t in Ioi 0, call x y t + call y x t) := by
  rw [sq_eD, eDsq, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal]
  · simp only [call_eq h, ENNReal.ofReal_add (call_nonneg ..) (call_nonneg ..)]
  · exact (hi x y).add (hi y x)
  · exact Filter.Eventually.of_forall fun _ => add_nonneg (call_nonneg ..) (call_nonneg ..)

lemma finite_d (x : X) : eD (p x) 0 < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro k
  have e := sq_eq hi h x 0
  rw [h.zero, k, ENNReal.top_pow (by decide)] at e
  exact ENNReal.ofReal_ne_top e.symm

lemma from_complete [CompleteSpace Y] (hd : DenseRange p) : Nonempty (Cloud X) := by
  let g (x : X) : ELat.Part (0 : Y) := ⟨p x, finite_d hi h x⟩
  have k : PoolHom g :=
    { zero := ELat.Part.ext (h.zero.trans Part.val_zero.symm)
      inf := fun x y => ELat.Part.ext ((h.inf ..).trans (Part.val_inf (g x) (g y)).symm)
      sup := fun x y => ELat.Part.ext ((h.sup ..).trans (Part.val_sup (g x) (g y)).symm)
      len := fun _ => (len_of_val _).symm.trans (h.len _)
      shift := fun x s => ELat.Part.ext ((h.shift ..).trans (Part.val_shift (g x) s).symm) }
  refine ⟨⟨_, g, k.zero, k.inf, k.sup, k.len, k.shift, ?_, ?_⟩⟩
  · refine dense_of_d1 k fun y ε he => ?_
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (hd y.val) ε he
    exact ⟨x, by rwa [← dist_val, dist_comm]⟩
  · intro x y
    refine (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (mul_nonneg (by norm_num)
      (integral_nonneg fun _ => add_nonneg (call_nonneg ..) (call_nonneg ..)))).mp ?_
    rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist, ← Part.eD_val]
    exact sq_eq hi h x y

omit h in
lemma exists_cloud : Nonempty (Cloud X) := by
  obtain ⟨_, _, _, _, _, _, h, hd⟩ := d1_exists X
  exact from_complete hi h hd

end Cloud
end Conjectures.Bsd.BookModel.PP

end
end FromC02PPCompletion

/- C02.PP.TileBasic -/
noncomputable section FromC02PPTileBasic

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Layout Moment
open scoped ENNReal

section
variable {ι : Type*} {A B : Rows ι}

theorem Iso.card_eq (e : Iso A B) (i) : Fintype.card (A i) = Fintype.card (B i) := by
  classical
  have h := Matrix.trace_mul_comm (e.inv i) (e.hom i)
  rw [← Mat.comp_val, ← Mat.comp_val, e.inv_hom, e.hom_inv,
    Mat.id_val, Mat.id_val, Matrix.trace_one, Matrix.trace_one] at h
  exact Nat.cast_injective h

theorem Iso.mass_eq [Nonempty ι] (e : Iso A B) : mass A = mass B := by
  simp only [mass, e.card_eq]

theorem Iso.bal [Nonempty ι] (e : Iso A B) : Bal A B := by
  intro i
  rw [e.card_eq i, e.mass_eq]

end

variable {ι : Type 1} {τ : Type} {A B C D : Rows ι} {L M : Layout τ} {X : Tile ι τ}

namespace Tile
variable (X)

lemma push_mono (f : Mat A B) {x y : X A L} (h : x ≤ y) : X.push f x ≤ X.push f y := by
  rw [← sup_eq_right, ← push_sup, sup_eq_right.mpr h]

lemma push_smul (q : ℚ) (f : Mat A B) (x : X A L) : X.push (q • f) x ≤ X.push f x := by
  simpa only [← push_comp, Mat.smul_comp, Mat.id_comp] using X.push_scalar q (X.push f x)

lemma rel_mono (r : L.Hom M) {x y : X A L} (h : x ≤ y) : X.rel r x ≤ X.rel r y := by
  rw [← sup_eq_right, ← rel_sup, sup_eq_right.mpr h]

lemma ten_mono {x x' : X A L} {y y' : X B M} (h : x ≤ x') (k : y ≤ y') :
    X.ten x y ≤ X.ten x' y' := by
  apply le_trans (b := X.ten x' y)
  · rw [← sup_eq_right, ← sup_ten, sup_eq_right.mpr h]
  · rw [← sup_eq_right, ← ten_sup, sup_eq_right.mpr k]

lemma sum_mono {x x' : X A L} {y y' : X B L} (h : x ≤ x') (k : y ≤ y') :
    X.sum x y ≤ X.sum x' y' :=
  sup_le_sup (X.push_mono _ h) (X.push_mono _ k)

lemma push_o_eq (f : Mat A B) (s : Mat B A) (h : (Mat.comp f s) = .id) (L : Layout τ) :
    X.push f (X A L).o = (X B L).o := by
  refine le_antisymm (X.push_o ..) ?_
  simpa only [← push_comp, h, push_id] using X.push_mono f (X.push_o s L)

lemma inl_le (x : X A L) (y : X B L) :
    X.push .inl x ≤ X.sum x y := le_sup_left

lemma inr_le (x : X A L) (y : X B L) :
    X.push .inr y ≤ X.sum x y := le_sup_right

lemma push_sum (f : Mat (A.sum B) C) (x : X A L) (y : X B L) :
    X.push f (X.sum x y) = X.push ((Mat.comp f .inl)) x ⊔ X.push ((Mat.comp f .inr)) y := by
  rw [sum, push_sup, push_comp, push_comp]

lemma fst_sum (x : X A L) (y : X B L) : X.push .fst (X.sum x y) = x := by
  rw [push_sum, Mat.fst_inl, push_id, Mat.fst_inr]
  exact sup_eq_left.mpr (X.push_zero ..)

lemma snd_sum (x : X A L) (y : X B L) : X.push .snd (X.sum x y) = y := by
  rw [push_sum, Mat.snd_inr, push_id, Mat.snd_inl]
  exact sup_eq_right.mpr (X.push_zero ..)

lemma diag_sum (f : Mat A C) (g : Mat B D) (x : X A L) (y : X B L) :
    X.push (f.diag g) (X.sum x y) = X.sum (X.push f x) (X.push g y) := by
  rw [push_sum, Mat.diag_inl, Mat.diag_inr, push_comp, push_comp, sum]

lemma push_pair_le (f : Mat C A) (g : Mat C B) (x : X C L) :
    X.push (f.pair g) x ≤ X.sum (X.push f x) (X.push g x) := by
  rw [Mat.pair, sum, ← push_comp, ← push_comp]
  exact X.push_add ..

lemma le_sum (x : X (A.sum B) L) : x ≤ X.sum (X.push .fst x) (X.push .snd x) := by
  simpa only [Mat.pair_fst_snd, push_id] using X.push_pair_le .fst .snd x

lemma sum_o (A B : Rows ι) (L : Layout τ) :
    X.sum (X A L).o (X B L).o = (X (A.sum B) L).o :=
  le_antisymm (sup_le (X.push_o ..) (X.push_o ..))
    ((X.le_sum _).trans (X.sum_mono (X.push_o ..) (X.push_o ..)))

end Tile

variable [Nonempty ι]

namespace IsRank

variable {J : ℝ} {r : Rank X} (hr : IsRank X J r)
include hr

lemma iso (e : Iso A B) (x : X A L) : r (X.push e.hom x) = r x := by
  refine le_antisymm (hr.push e.bal e.hom x) ?_
  simpa only [← X.push_comp, e.inv_hom, X.push_id]
    using hr.push e.bal.symm e.inv (X.push e.hom x)

lemma push_comp_iso (e : Iso B C) (f : Mat A B) (x : X A L) :
    r (X.push ((Mat.comp e.hom f)) x) = r (X.push f x) := by
  rw [X.push_comp, hr.iso]

lemma push_finite {x : X A L} (hx : r x ≠ ⊤) (bal : Bal A B) (f : Mat A B) :
    r (X.push f x) ≠ ⊤ :=
  ne_top_of_le_ne_top hx (hr.push bal f x)

lemma sum_finite {x : X A L} {y : X B L} (hx : r x ≠ ⊤) (hy : r y ≠ ⊤)
    (bal : Bal A B) : r (X.sum x y) ≠ ⊤ := by
  rw [hr.sum bal]
  exact ENNReal.add_ne_top.mpr ⟨hx,hy⟩

lemma lift_finite {x : X A L} (hx : r x ≠ ⊤) (t : ℝ) : r (X.lift x t) ≠ ⊤ := by
  rw [hr.lift]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx

end IsRank

namespace Env

variable (E : Env X)

lemma rank_ne_top {x : X A L} {J} : E.rank J x ≠ ⊤ ↔ E.Q x J ≠ ⊤ := by
  constructor
  · intro h k
    apply h
    unfold rank
    rw [k, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mass_pos _)).ne']
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top

lemma real_rank (x : X A L) (J) :
    (E.rank J x).toReal = mass A * (E.Q x J).toReal := by
  unfold rank
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mass_pos A).le]

variable {E}

lemma Fair.rank {x : X A L} (hx : E.Fair x) {J} (hJ : 0 < J) : E.rank J x ≠ ⊤ :=
  E.rank_ne_top.mpr (hx hJ)

variable [E.Laws]

lemma Fair.push {x : X A L} (hx : E.Fair x) (h : Bal A B) (f : Mat A B) :
    E.Fair (X.push f x) :=
  fun _ hJ => E.rank_ne_top.mp ((Laws.isRank hJ).push_finite (hx.rank hJ) h f)

namespace Gen
variable {x : X A L}

lemma iso (hx : E.Gen x) (e : Iso A B) : E.Gen (X.push e.hom x) :=
  Laws.gen_iso e hx

lemma gate (hx : E.Gen x) (g : A.Gate B) : E.Gen (X.push (.gate g) x) :=
  hx.iso (.gate g)

lemma rel (hx : E.Gen x) (r : L.Hom M) : E.Gen (X.rel r x) :=
  Laws.gen_rel r hx

lemma lift (hx : E.Gen x) (t) : E.Gen (X.lift x t) := Laws.gen_lift hx t

lemma sum (hx : E.Gen x) {y : X B L} (hy : E.Gen y) (h : Bal A B) :
    E.Gen (X.sum x y) := Laws.gen_sum h hx hy

lemma ten (hx : E.Gen x) {y : X B M} (hy : E.Gen y) :
    E.Gen (X.ten x y) := Laws.gen_ten hx hy

lemma fair (hx : E.Gen x) : E.Fair x := Laws.fair hx

end Gen
end Env
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPTileBasic

/- C02.PP.Exact -/
noncomputable section FromC02PPExact

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Mat

variable {ι : Type 1} {A B C D S T Z : Rows ι}

namespace Iso

def sumAssoc (A B C : Rows ι) : Iso ((A.sum B).sum C) (A.sum (B.sum C)) where
  hom := pair ((Mat.comp fst fst)) (pair ((Mat.comp snd fst)) snd)
  inv := pair (pair fst ((Mat.comp fst snd))) ((Mat.comp snd snd))
  inv_hom := by repeat' apply ext_into
                all_goals simp
  hom_inv := by repeat' apply ext_into
                all_goals simp

def sumSwap (A B : Rows ι) : Iso (A.sum B) (B.sum A) where
  hom := pair snd fst
  inv := pair snd fst
  inv_hom := by apply ext_into <;> simp
  hom_inv := by apply ext_into <;> simp

def shuffle (A B C D : Rows ι) :
    Iso ((A.sum B).sum (C.sum D)) ((A.sum C).sum (B.sum D)) where
  hom := pair (pair ((Mat.comp fst fst)) ((Mat.comp fst snd))) (pair ((Mat.comp snd fst)) ((Mat.comp snd snd)))
  inv := pair (pair ((Mat.comp fst fst)) ((Mat.comp fst snd))) (pair ((Mat.comp snd fst)) ((Mat.comp snd snd)))
  inv_hom := by
    repeat' apply ext_into
    all_goals simp
  hom_inv := by
    repeat' apply ext_into
    all_goals simp

def shear (g : Mat B A) : Iso (A.sum B) (A.sum B) where
  hom := pair (fst + (Mat.comp g snd)) snd
  inv := pair (fst - (Mat.comp g snd)) snd
  inv_hom := by apply ext_into <;> simp
  hom_inv := by apply ext_into <;> simp

def addProd (A B Z : Rows ι) :
    Iso ((A.sum B).prod Z) ((A.prod Z).sum (B.prod Z)) where
  hom := pair ((Mat.prod fst Mat.id)) ((Mat.prod snd Mat.id))
  inv := (Mat.comp (Mat.prod inl Mat.id) fst) + (Mat.comp (Mat.prod inr Mat.id) snd)
  inv_hom := by
    simp only [add_comp, assoc, fst_pair, snd_pair, prod_comp_prod, id_comp]
    rw [← add_prod, biprod, id_prod_id]
  hom_inv := by
    apply ext_into
    · rw [fst_pair_assoc]
      simp
    · rw [snd_pair_assoc]
      simp

def prodAdd (Z A B : Rows ι) :
    Iso (Z.prod (A.sum B)) ((Z.prod A).sum (Z.prod B)) where
  hom := pair ((Mat.prod Mat.id fst)) ((Mat.prod Mat.id snd))
  inv := (Mat.comp (Mat.prod Mat.id inl) fst) + (Mat.comp (Mat.prod Mat.id inr) snd)
  inv_hom := by
    simp only [add_comp, assoc, fst_pair, snd_pair, prod_comp_prod, id_comp]
    rw [← prod_add, biprod, id_prod_id]
  hom_inv := by
    apply ext_into
    · rw [fst_pair_assoc]
      simp
    · rw [snd_pair_assoc]
      simp

lemma addProd_pair (f : Mat S A) (g : Mat S B) (h : Mat T Z) :
    (Mat.comp ((addProd A B Z).hom) (Mat.prod (f.pair g) h)) = pair ((Mat.prod f h)) ((Mat.prod g h)) := by
  apply ext_into <;> simp [addProd]

lemma prodAdd_pair (h : Mat T Z) (f : Mat S A) (g : Mat S B) :
    (Mat.comp ((prodAdd Z A B).hom) (Mat.prod h (f.pair g))) = pair ((Mat.prod h f)) ((Mat.prod h g)) := by
  apply ext_into <;> simp [prodAdd]

end Iso

variable [Nonempty ι]

structure Grade (p : Mat S A) (i : Mat B S) : Prop where
  bal : Bal A B
  chart : ∃ e : Iso S (A.sum B), p = (Mat.comp fst e.hom) ∧ i = (Mat.comp e.inv inr)

def Proj (p : Mat S A) : Prop :=
  ∃ B, ∃ i : Mat B S, Grade p i

namespace Grade
variable {p : Mat S A} {i : Mat B S}

lemma proj (h : Grade p i) : Proj p := ⟨B, i, h⟩

lemma of_chart (bal : Bal A B) (e : Iso S (A.sum B)) :
    Grade ((Mat.comp fst e.hom)) ((Mat.comp e.inv inr)) :=
  ⟨bal, e, rfl, rfl⟩

lemma std (bal : Bal A B) : Grade (fst : Mat (A.sum B) A) inr := by
  simpa using of_chart bal (.refl _)

lemma mass_eq (h : Grade p i) : mass S = mass A + mass B := by
  obtain ⟨e, _⟩ := h.chart
  exact e.mass_eq.trans (mass_sum ..)

lemma left (h : Grade p i) : Bal S A := by
  obtain ⟨e, _⟩ := h.chart
  exact e.bal.trans h.bal.left

lemma right (h : Grade p i) : Bal S B := h.left.trans h.bal

lemma zero (h : Grade p i) : (Mat.comp p i) = 0 := by
  obtain ⟨e, rfl, rfl⟩ := h.chart
  simp

lemma prod_right (h : Grade p i) (Z : Rows ι) :
    Grade ((Mat.prod p (Mat.id : Mat Z Z))) ((Mat.prod i (Mat.id : Mat Z Z))) := by
  obtain ⟨e, rfl, rfl⟩ := h.chart
  refine ⟨h.bal.prod .rfl, (e.prod (.refl _)).trans (.addProd ..), ?_, ?_⟩
  · simp [Iso.prod_hom, Iso.addProd]
  · simp [Iso.prod_inv, Iso.addProd]

lemma prod_left (h : Grade p i) (Z : Rows ι) :
    Grade ((Mat.prod (Mat.id : Mat Z Z) p)) ((Mat.prod (Mat.id : Mat Z Z) i)) := by
  obtain ⟨e, rfl, rfl⟩ := h.chart
  refine ⟨Bal.rfl.prod h.bal, ((Iso.refl _).prod e).trans (.prodAdd ..), ?_, ?_⟩
  · simp [Iso.prod_hom, Iso.prodAdd]
  · simp [Iso.prod_inv, Iso.prodAdd]

lemma shear (A : Rows ι) : Grade (fst + snd : Mat (A.sum A) A) (-inl + inr) := by
  refine ⟨.rfl, .shear .id, ?_, ?_⟩
  · simp [Iso.shear]
  · apply ext_into <;> simp [Iso.shear]

end Grade

namespace Proj

variable {p : Mat S A}

lemma of_chart (bal : Bal A B) (e : Iso S (A.sum B)) :
    Proj ((Mat.comp fst e.hom)) := (Grade.of_chart bal e).proj

lemma chart (h : Proj p) :
    ∃ B, Bal A B ∧ ∃ e : Iso S (A.sum B), p = (Mat.comp fst e.hom) := by
  obtain ⟨B,i,g⟩ := h
  obtain ⟨e,rfl,-⟩ := g.chart
  exact ⟨B,g.bal,e,rfl⟩

lemma bal (h : Proj p) : Bal S A := by
  obtain ⟨_,_,g⟩ := h
  exact g.left

lemma split (h : Proj p) : ∃ s : Mat A S, (Mat.comp p s) = .id := by
  obtain ⟨_,_,e,rfl⟩ := h.chart
  exact ⟨(Mat.comp e.inv inl), by simp⟩

lemma std (bal : Bal A B) : Proj (fst : Mat (A.sum B) A) :=
  (Grade.std bal).proj

lemma std₂ (bal : Bal A B) : Proj (snd : Mat (A.sum B) B) := by
  simpa [Iso.sumSwap] using of_chart bal.symm (.sumSwap A B)

lemma add (A : Rows ι) : Proj (fst + snd : Mat (A.sum A) A) :=
  (Grade.shear A).proj

lemma pre (h : Proj p) (e : Iso T S) : Proj ((Mat.comp p e.hom)) := by
  obtain ⟨B,b,f,rfl⟩ := h.chart
  rw [assoc]
  exact of_chart b (e.trans f)

lemma post (h : Proj p) (e : Iso A B) : Proj ((Mat.comp e.hom p)) := by
  obtain ⟨C,b,f,rfl⟩ := h.chart
  simpa [Iso.diag_hom] using of_chart (e.bal.symm.trans b)
    (f.trans (e.diag (.refl _)))

lemma comp (h : Proj p) {q : Mat T S} (k : Proj q) : Proj ((Mat.comp p q)) := by
  obtain ⟨B,b,e,rfl⟩ := h.chart
  obtain ⟨C,c,f,rfl⟩ := k.chart
  have ac := h.bal.symm.trans c
  simpa [Iso.sumAssoc, Iso.diag_hom] using of_chart (b.sum ac)
    ((f.trans (e.diag (.refl _))).trans (.sumAssoc ..))

lemma diag_right (h : Proj p) (b : Bal C A) :
    Proj ((Mat.id : Mat C C).diag p) := by
  obtain ⟨B,c,e,rfl⟩ := h.chart
  let f := ((Iso.refl C).diag e).trans (Iso.sumAssoc ..).symm
  have eq : (Mat.id : Mat C C).diag ((Mat.comp fst e.hom)) = (Mat.comp fst f.hom) := by
    apply ext_into <;> simp [f, Iso.diag_hom, Iso.sumAssoc]
  rw [eq]
  exact of_chart (b.right.trans c) f

lemma diag (h : Proj p) {q : Mat T C} (k : Proj q) (b : Bal A C) :
    Proj (p.diag q) := by
  obtain ⟨B,c,e,rfl⟩ := h.chart
  obtain ⟨D,d,f,rfl⟩ := k.chart
  let g := (e.diag f).trans (.shuffle ..)
  have eq : ((Mat.comp fst e.hom)).diag ((Mat.comp fst f.hom)) = (Mat.comp fst g.hom) := by
    apply ext_into <;> simp [g, Iso.diag_hom, Iso.shuffle]
  rw [eq]
  exact of_chart ((b.left.trans c).sum (b.right.trans d)) g

lemma prod_right (h : Proj p) (Z : Rows ι) : Proj ((Mat.prod p (Mat.id : Mat Z Z))) := by
  obtain ⟨_,_,g⟩ := h
  exact (g.prod_right Z).proj

lemma prod_left (h : Proj p) (Z : Rows ι) : Proj ((Mat.prod (Mat.id : Mat Z Z) p)) := by
  obtain ⟨_,_,g⟩ := h
  exact (g.prod_left Z).proj

lemma prod (h : Proj p) {q : Mat T B} (k : Proj q) : Proj ((Mat.prod p q)) := by
  simpa using (h.prod_right B).comp (k.prod_left S)

end Proj
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPExact

/- C02.PP.Form -/
noncomputable section FromC02PPForm

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Layout

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

structure Model (X : Tile ι τ) (L : Layout τ) (Z : Rows ι) where
  eval {_A} : X _A L → Submodule ℚ (Mat Z _A)
  map {_A _B} {x : X _A L} {y : X _B L} (f : Mat _A _B) (h : X.push f x ≤ y)
    {a} (ha : a ∈ eval x) : (Mat.comp f a) ∈ eval y

namespace Model

instance : CoeFun (Model X L Z) (fun _ => ∀ {R}, X R L → Submodule ℚ (Mat Z R)) :=
  ⟨fun m => @m.eval⟩

lemma ext {m n : Model X L Z} (h : ∀ {A} (x : X A L), m x = n x) : m = n := by
  cases m; cases n
  congr
  funext A x
  exact h x

lemma mono (m : Model X L Z) {x y : X A L} (h : x ≤ y) : m x ≤ m y := by
  intro a ha
  simpa using m.map .id ((X.push_id x).trans_le h) ha

def Mor (m : Model X L Z) (n : Model X L Z') (u : Mat Z' Z) : Prop :=
  ∀ ⦃A⦄ (x : X A L) ⦃a⦄, a ∈ m x → (Mat.comp a u) ∈ n x

end Model

structure Form (X : Tile ι τ) (A : Rows ι) (L : Layout τ) where
  eval {R} : Model X L R → Submodule ℚ (Mat R A)
  nat {R R'} {m : Model X L R} {n : Model X L R'} {u} (h : m.Mor n u)
    {a} (ha : a ∈ eval m) : (Mat.comp a u) ∈ eval n

namespace Form

instance : CoeFun (Form X A L) (fun _ => ∀ {R}, Model X L R → Submodule ℚ (Mat R A)) :=
  ⟨fun P => @P.eval⟩

lemma ext {P Q : Form X A L} (h : ∀ {Z} (m : Model X L Z), P m = Q m) : P = Q := by
  cases P; cases Q
  congr
  funext Z m
  exact h m

instance : PartialOrder (Form X A L) where
  le P Q := ∀ ⦃Z⦄ (m : Model X L Z), P m ≤ Q m
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k _ m := le_trans (h m) (k m)
  le_antisymm _ _ h k := ext fun m => le_antisymm (h m) (k m)

lemma ext_mem {P Q : Form X A L}
    (h : ∀ {Z} (m : Model X L Z) a, a ∈ P m ↔ a ∈ Q m) : P = Q :=
  ext fun m => SetLike.ext (h m)

instance : Lattice (Form X A L) where
  inf P Q :=
    { eval := fun m => P m ⊓ Q m
      nat := fun h _ ha => ⟨P.nat h ha.1, Q.nat h ha.2⟩ }
  inf_le_left _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ := inf_le_right
  le_inf _ _ _ h k _ m := le_inf (h m) (k m)
  sup P Q :=
    { eval := fun m => P m ⊔ Q m
      nat := by
        intro _ _ _ _ _ h _ ha₀
        obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ha₀
        rw [Mat.add_comp]
        exact Submodule.add_mem_sup (P.nat h ha) (Q.nat h hb) }
  le_sup_left _ _ _ _ := le_sup_left
  le_sup_right _ _ _ _ := le_sup_right
  sup_le _ _ _ h k _ m := sup_le (h m) (k m)

lemma sup_eval (P Q : Form X A L) (m : Model X L Z) : (P ⊔ Q) m = P m ⊔ Q m := rfl

lemma inf_eval (P Q : Form X A L) (m : Model X L Z) : (P ⊓ Q) m = P m ⊓ Q m := rfl

def atom (x : X A L) : Form X A L where
  eval m := m x
  nat h _ ha := h x ha

lemma atom_eval (x : X A L) (m : Model X L Z) : atom x m = m x := rfl

lemma atom_mono {x y : X A L} (h : x ≤ y) : atom x ≤ atom y := fun _ m => m.mono h

def im (f : Mat A B) (P : Form X A L) : Form X B L where
  eval m := (P m).map f.post
  nat := by
    rintro _ _ _ _ _ h _ ⟨a,ha,rfl⟩
    exact ⟨_, P.nat h ha, (Mat.assoc ..).symm⟩

def pre (f : Mat A B) (P : Form X B L) : Form X A L where
  eval m := (P m).comap f.post
  nat := by
    intro _ _ m n u h a ha
    change (Mat.comp f (Mat.comp a u)) ∈ P n
    rw [← Mat.assoc]
    exact P.nat h ha

lemma mem_im {f : Mat A B} {P : Form X A L} {m : Model X L Z} {b} :
    b ∈ im f P m ↔ ∃ a ∈ P m, (Mat.comp f a) = b := Iff.rfl

lemma im_mem (f : Mat A B) {P : Form X A L} {m : Model X L Z} {a} (ha : a ∈ P m) :
    (Mat.comp f a) ∈ im f P m := ⟨a,ha,rfl⟩

lemma mem_pre {f : Mat A B} {P : Form X B L} {m : Model X L Z} {a} :
    a ∈ pre f P m ↔ (Mat.comp f a) ∈ P m := Iff.rfl

lemma im_le {f : Mat A B} {P : Form X A L} {Q : Form X B L} :
    im f P ≤ Q ↔ P ≤ pre f Q := by
  constructor
  · exact fun h _ m _ ha => h m (im_mem f ha)
  · intro h _ m _ hb
    obtain ⟨a,ha,rfl⟩ := mem_im.mp hb
    exact h m ha

lemma gc (f : Mat A B) : GaloisConnection (im (X := X) (L := L) f) (pre f) :=
  fun _ _ => im_le

lemma im_mono (f : Mat A B) {P Q : Form X A L} (h : P ≤ Q) :
    im f P ≤ im f Q := (gc f).monotone_l h

lemma pre_mono (f : Mat A B) {P Q : Form X B L} (h : P ≤ Q) :
    pre f P ≤ pre f Q := (gc f).monotone_u h

@[simp] lemma pre_id (P : Form X A L) : pre .id P = P :=
  ext_mem fun _ _ => by rw [mem_pre, Mat.id_comp]

@[simp] lemma im_id (P : Form X A L) : im .id P = P :=
  ext_mem fun _ _ => by simp [mem_im]

lemma pre_comp (f : Mat B C) (g : Mat A B) (P : Form X C L) :
    pre ((Mat.comp f g)) P = pre g (pre f P) :=
  ext_mem fun _ _ => by simp only [mem_pre, Mat.assoc]

lemma im_comp (f : Mat B C) (g : Mat A B) (P : Form X A L) :
    im ((Mat.comp f g)) P = im f (im g P) := by
  refine eq_of_forall_ge_iff fun _ => ?_
  rw [im_le, im_le, im_le, pre_comp]

lemma im_pre_le_pre_im {i : Mat A B} {j : Mat C D} {p : Mat A C} {q : Mat B D}
    (h : (Mat.comp j p) = (Mat.comp q i)) (P : Form X B L) :
    im p (pre i P) ≤ pre j (im q P) := by
  rw [← im_le, ← im_comp, h, im_comp]
  exact im_mono q (im_le.mpr le_rfl)

lemma im_sup (f : Mat A B) (P Q : Form X A L) :
    im f (P ⊔ Q) = im f P ⊔ im f Q :=
  (gc f).l_sup

lemma im_iso_eq_pre (e : Iso A B) (P : Form X A L) :
    im e.hom P = pre e.inv P := by
  refine ext_mem fun m b => ?_
  rw [mem_im, mem_pre]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rwa [Iso.inv_hom_assoc]
  · exact fun h => ⟨_,h,e.hom_inv_assoc b⟩

lemma im_iso_mem (e : Iso A B) {P : Form X A L} {m : Model X L Z} {a} :
    (Mat.comp e.hom a) ∈ im e.hom P m ↔ a ∈ P m := by
  rw [im_iso_eq_pre, mem_pre, Iso.inv_hom_assoc]

lemma im_iso_inf (e : Iso A B) (P Q : Form X A L) :
    im e.hom (P ⊓ Q) = im e.hom P ⊓ im e.hom Q := by
  simp only [im_iso_eq_pre]; rfl

lemma im_atom_le {f : Mat A B} {x : X A L} {y : X B L} (h : X.push f x ≤ y) :
    im f (atom x) ≤ atom y :=
  im_le.mpr (fun _ m _ ha => m.map f h ha)

lemma im_iso_atom (e : Iso A B) (x : X A L) :
    im e.hom (atom x) = atom (X.push e.hom x) := by
  refine le_antisymm (im_atom_le le_rfl) ?_
  rw [im_iso_eq_pre, ← im_le]
  exact im_atom_le (by rw [← X.push_comp, e.inv_hom, X.push_id])

def sum (P : Form X A L) (Q : Form X B L) : Form X (A.sum B) L :=
  pre .fst P ⊓ pre .snd Q

lemma mem_sum {P : Form X A L} {Q : Form X B L} {m : Model X L Z} {a} :
    a ∈ sum P Q m ↔ (Mat.comp Mat.fst a) ∈ P m ∧ (Mat.comp Mat.snd a) ∈ Q m := Iff.rfl

lemma pair_mem_sum {P : Form X A L} {Q : Form X B L} {m : Model X L Z}
    {a : Mat Z A} {b : Mat Z B} :
    a.pair b ∈ sum P Q m ↔ a ∈ P m ∧ b ∈ Q m := by
  rw [mem_sum, Mat.fst_pair, Mat.snd_pair]

lemma inl_mem_sum {P : Form X A L} {Q : Form X B L} {m : Model X L Z} {a} :
    (Mat.comp Mat.inl a) ∈ sum P Q m ↔ a ∈ P m := by simp [mem_sum]

lemma inr_mem_sum {P : Form X A L} {Q : Form X B L} {m : Model X L Z} {b} :
    (Mat.comp Mat.inr b) ∈ sum P Q m ↔ b ∈ Q m := by simp [mem_sum]

lemma sum_eq_sup (P : Form X A L) (Q : Form X B L) :
    sum P Q = im .inl P ⊔ im .inr Q := by
  apply le_antisymm
  · intro _ m a ha
    rw [sup_eval, ← Mat.pair_proj a, Mat.pair]
    exact Submodule.add_mem_sup (im_mem _ ha.1) (im_mem _ ha.2)
  · exact sup_le (im_le.mpr (fun _ _ _ ha => inl_mem_sum.mpr ha))
      (im_le.mpr (fun _ _ _ ha => inr_mem_sum.mpr ha))

lemma sum_atom (x : X A L) (y : X B L) :
    sum (atom x) (atom y) = atom (X.sum x y) := by
  apply le_antisymm
  · rw [sum_eq_sup]
    exact sup_le (im_atom_le (X.inl_le x y)) (im_atom_le (X.inr_le x y))
  · exact le_inf (im_le.mp (im_atom_le (X.fst_sum x y).le))
      (im_le.mp (im_atom_le (X.snd_sum x y).le))

lemma im_add (P Q : Form X A L) :
    im (Mat.fst + Mat.snd) (sum P Q) = P ⊔ Q := by
  rw [sum_eq_sup, im_sup, ← im_comp, ← im_comp]
  simp

lemma pre_diff (P Q : Form X A L) :
    pre (-Mat.inl + Mat.inr) (sum P Q) = P ⊓ Q := by
  exact ext_mem fun _ _ => by simp [mem_pre, mem_sum, inf_eval]

lemma im_fst_sum (P : Form X A L) (Q : Form X B L) :
    im .fst (sum P Q) = P := by
  refine le_antisymm (im_le.mpr inf_le_left) (fun _ m a ha => ?_)
  exact mem_im.mpr ⟨_, inl_mem_sum.mpr ha, Mat.fst_inl_assoc _⟩

lemma pre_inr_sum (P : Form X A L) (Q : Form X B L) :
    pre .inr (sum P Q) = Q :=
  ext_mem fun _ _ => inr_mem_sum

lemma sum_inf (P P' : Form X A L) (Q Q' : Form X B L) :
    sum (P ⊓ P') (Q ⊓ Q') = sum P Q ⊓ sum P' Q' :=
  ext_mem fun _ _ => and_and_and_comm

lemma sum_sup (P P' : Form X A L) (Q Q' : Form X B L) :
    sum (P ⊔ P') (Q ⊔ Q') = sum P Q ⊔ sum P' Q' := by
  simp only [sum_eq_sup, im_sup]; exact sup_sup_sup_comm ..

lemma im_diag_sum (f : Mat A C) (g : Mat B D) (P : Form X A L) (Q : Form X B L) :
    im (f.diag g) (sum P Q) = sum (im f P) (im g Q) := by
  simp only [sum_eq_sup, im_sup, ← im_comp, Mat.diag_inl, Mat.diag_inr]

end Form

namespace Model

def lift (m : Model X L Z) (t : ℝ) : Model X L Z where
  eval x := m (X.lift x t)
  map f h _ ha := m.map f (by rw [X.push_lift]; exact Moment.Plate.mono_lift _ t h) ha

def along (r : L.Hom M) (m : Model X M Z) : Model X L Z where
  eval x := m (X.rel r x)
  map f h _ ha := m.map f (by rw [← X.rel_push]; exact X.rel_mono r h) ha

lemma lift_zero (m : Model X L Z) : m.lift 0 = m :=
  ext fun x => congrArg (fun z => m z) (Moment.Plate.lift_zero _ x)

lemma lift_lift (m : Model X L Z) (s t : ℝ) : (m.lift t).lift s = m.lift (s+t) :=
  ext fun x => congrArg (fun z => m z) (Moment.Plate.lift_lift _ x s t)

lemma along_id (m : Model X L Z) : m.along (.refl L) = m :=
  ext fun x => congrArg (fun z => m z) (X.rel_id x)

lemma along_trans (r : L.Hom M) (s : M.Hom N) (m : Model X N Z) :
    m.along (r.trans s) = (m.along s).along r :=
  ext fun x => congrArg (fun z => m z) (X.rel_trans r s x)

lemma lift_along (r : L.Hom M) (m : Model X M Z) (t) :
    (m.along r).lift t = (m.lift t).along r :=
  ext fun x => congrArg (fun z => m z) (X.rel_lift r x t)

end Model

namespace Form

def lift (P : Form X A L) (t : ℝ) : Form X A L where
  eval m := P (m.lift t)
  nat h _ ha := P.nat (fun _ x => h (X.lift x t)) ha

def rel (r : L.Hom M) (P : Form X A L) : Form X A M where
  eval m := P (m.along r)
  nat h _ ha := P.nat (fun _ x => h (X.rel r x)) ha

lemma lift_eval (P : Form X A L) (t) (m : Model X L Z) :
    lift P t m = P (m.lift t) := rfl
lemma rel_eval (r : L.Hom M) (P : Form X A L) (m : Model X M Z) :
    rel r P m = P (m.along r) := rfl

lemma lift_zero (P : Form X A L) : lift P 0 = P :=
  ext fun m => by rw [lift_eval, Model.lift_zero]

lemma lift_lift (P : Form X A L) (s t) : lift (lift P s) t = lift P (s+t) :=
  ext fun m => by rw [lift_eval, lift_eval, Model.lift_lift, lift_eval]

lemma lift_mono (P : Form X A L) : Monotone P.lift := by
  intro s t h Z m a ha
  have k : (m.lift s).Mor (m.lift t) .id := by
    intro _ x b hb
    rw [Mat.comp_id]
    exact m.mono (Moment.Plate.lift_mono _ x h) hb
  rw [← Mat.comp_id a]
  exact P.nat k ha

lemma mono_lift (t : ℝ) {P Q : Form X A L} (h : P ≤ Q) :
    lift P t ≤ lift Q t := fun _ m => h (m.lift t)

lemma rel_mono (r : L.Hom M) {P Q : Form X A L} (h : P ≤ Q) :
    rel r P ≤ rel r Q := fun _ m => h (m.along r)

lemma rel_id (P : Form X A L) : rel (.refl L) P = P :=
  ext fun _ => by rw [rel_eval, Model.along_id]

lemma rel_trans (r : L.Hom M) (s : M.Hom N) (P : Form X A L) :
    rel (r.trans s) P = rel s (rel r P) :=
  ext fun _ => by simp only [rel_eval, Model.along_trans]

lemma lift_atom (x : X A L) (t) :
    lift (atom x) t = atom (X.lift x t) := rfl

lemma lift_sup (P Q : Form X A L) (t) :
    lift (P ⊔ Q) t = lift P t ⊔ lift Q t := rfl

lemma lift_inf (P Q : Form X A L) (t) :
    lift (P ⊓ Q) t = lift P t ⊓ lift Q t := rfl

lemma lift_im (f : Mat A B) (P : Form X A L) (t) :
    lift (im f P) t = im f (lift P t) := rfl

lemma lift_pre (f : Mat A B) (P : Form X B L) (t) :
    lift (pre f P) t = pre f (lift P t) := rfl

lemma lift_sum (P : Form X A L) (Q : Form X B L) (t) :
    lift (sum P Q) t = sum (lift P t) (lift Q t) := rfl

lemma rel_atom (r : L.Hom M) (x : X A L) :
    rel r (atom x) = atom (X.rel r x) := rfl

lemma rel_sup (r : L.Hom M) (P Q : Form X A L) :
    rel r (P ⊔ Q) = rel r P ⊔ rel r Q := rfl

lemma rel_inf (r : L.Hom M) (P Q : Form X A L) :
    rel r (P ⊓ Q) = rel r P ⊓ rel r Q := rfl

lemma rel_im (r : L.Hom M) (f : Mat A B) (P : Form X A L) :
    rel r (im f P) = im f (rel r P) := rfl

lemma rel_pre (r : L.Hom M) (f : Mat A B) (P : Form X B L) :
    rel r (pre f P) = pre f (rel r P) := rfl

lemma rel_sum (r : L.Hom M) (P : Form X A L) (Q : Form X B L) :
    rel r (sum P Q) = sum (rel r P) (rel r Q) := rfl

lemma rel_lift (r : L.Hom M) (P : Form X A L) (t) :
    rel r (lift P t) = lift (rel r P) t :=
  ext fun _ => by simp only [lift_eval, rel_eval, Model.lift_along]

end Form
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPForm

/- C02.PP.Tensor -/
noncomputable section FromC02PPTensor

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Layout

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

namespace Mat

def bendL : Mat Z (A.prod B) ≃ₗ[ℚ] Mat (Z.prod B) A where
  toFun f := ⟨fun i => Matrix.of fun a (z,b) => f i (a,b) z, by
    obtain ⟨n,h,k⟩ := f.bounded
    exact ⟨n,h,fun i a (z,b) => k i (a,b) z⟩⟩
  invFun f := ⟨fun i => Matrix.of fun (a,b) z => f i a (z,b), by
    obtain ⟨n,h,k⟩ := f.bounded
    exact ⟨n,h,fun i (a,b) z => k i a (z,b)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def bendR : Mat Z (A.prod B) ≃ₗ[ℚ] Mat (Z.prod A) B where
  toFun f := ⟨fun i => Matrix.of fun b (z,a) => f i (a,b) z, by
    obtain ⟨n,h,k⟩ := f.bounded
    exact ⟨n,h,fun i b (z,a) => k i (a,b) z⟩⟩
  invFun f := ⟨fun i => Matrix.of fun (a,b) z => f i b (z,a), by
    obtain ⟨n,h,k⟩ := f.bounded
    exact ⟨n,h,fun i (a,b) z => k i b (z,a)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma bendL_apply (f : Mat Z (A.prod B)) (i a zb) :
    bendL f i a zb = f i (a,zb.2) zb.1 := rfl

lemma bendL_symm_apply (f : Mat (Z.prod B) A) (i ab z) :
    bendL.symm f i ab z = f i ab.1 (z,ab.2) := rfl

lemma bendR_apply (f : Mat Z (A.prod B)) (i b za) :
    bendR f i b za = f i (za.2,b) za.1 := rfl

lemma bendR_symm_apply (f : Mat (Z.prod A) B) (i ab z) :
    bendR.symm f i ab z = f i ab.2 (z,ab.1) := rfl

lemma bendL_pre (f : Mat Z (A.prod B)) (u : Mat Z' Z) :
    bendL ((Mat.comp f u)) = (Mat.comp (bendL f) (Mat.prod u id)) := by
  classical
  apply Mat.ext
  intro i
  ext a ⟨z,b⟩
  simp [bendL_apply, Matrix.mul_apply, Fintype.sum_prod_type, prod_apply, Matrix.one_apply]

lemma bendL_post (f : Mat A C) (g : Mat B D) (a : Mat Z (A.prod B)) :
    bendL ((Mat.comp (Mat.prod f g) a)) = (Mat.comp f (Mat.comp (bendL a) (Mat.prod id g.tr))) := by
  classical
  apply Mat.ext
  intro i
  ext c ⟨z,d⟩
  simp [bendL_apply, Matrix.mul_apply, Fintype.sum_prod_type, prod_apply,
    Matrix.one_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

lemma bendR_pre (f : Mat Z (A.prod B)) (u : Mat Z' Z) :
    bendR ((Mat.comp f u)) = (Mat.comp (bendR f) (Mat.prod u id)) := by
  classical
  apply Mat.ext
  intro i
  ext b ⟨z,a⟩
  simp [bendR_apply, Matrix.mul_apply, Fintype.sum_prod_type, prod_apply, Matrix.one_apply]

lemma bendR_post (f : Mat A C) (g : Mat B D) (a : Mat Z (A.prod B)) :
    bendR ((Mat.comp (Mat.prod f g) a)) = (Mat.comp g (Mat.comp (bendR a) (Mat.prod id f.tr))) := by
  classical
  apply Mat.ext
  intro i
  ext d ⟨z,c⟩
  simp [bendR_apply, Matrix.mul_apply, Fintype.sum_prod_type, prod_apply,
    Matrix.one_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

end Mat
open Mat

namespace Model

def insertRight (m : Model X ((Layout.append L M)) Z) (y : X B M) :
    Model X L (Z.prod B) where
  eval x := (m (X.ten x y)).comap bendL.symm.toLinearMap
  map := by
    intro _ _ x x' f h c
    obtain ⟨a,rfl⟩ := bendL.surjective c
    have k : X.push ((Mat.prod f .id)) (X.ten x y) ≤ X.ten x' y := by
      rw [X.push_ten, X.push_id]; exact X.ten_mono h le_rfl
    change a ∈ m (X.ten x y) → bendL.symm ((Mat.comp f (bendL a))) ∈ m (X.ten x' y)
    have e : bendL ((Mat.comp (Mat.prod f .id) a)) = (Mat.comp f (bendL a)) := by simp [bendL_post]
    rw [← e, LinearEquiv.symm_apply_apply]
    exact m.map _ k

variable {m : Model X ((Layout.append L M)) Z} {n : Model X ((Layout.append L M)) Z'}

lemma mem_insertRight {x : X A L} {y : X B M} {a : Mat Z (A.prod B)} :
    bendL a ∈ m.insertRight y x ↔ a ∈ m (X.ten x y) := Iff.rfl

lemma Mor.insertRight {u : Mat Z' Z} (h : m.Mor n u) (y : X B M) :
    (m.insertRight y).Mor (n.insertRight y) ((Mat.prod u .id)) := by
  intro _ x c
  obtain ⟨a,rfl⟩ := bendL.surjective c
  rw [← bendL_pre, mem_insertRight, mem_insertRight]
  exact fun ha => h _ ha

lemma insertRight_mor {y : X B M} {y' : X D M} (g : Mat B D) (h : X.push g y ≤ y') :
    (m.insertRight y).Mor (m.insertRight y') ((Mat.prod .id g.tr)) := by
  intro _ x c
  obtain ⟨a,rfl⟩ := bendL.surjective c
  have e : bendL ((Mat.comp (Mat.prod .id g) a)) = (Mat.comp (bendL a) (Mat.prod .id g.tr)) := by simp [bendL_post]
  rw [← e, mem_insertRight, mem_insertRight]
  exact m.map _ (by rw [X.push_ten, X.push_id]; exact X.ten_mono le_rfl h)

def freeze (m : Model X ((Layout.append L M)) Z) (P : Form X A L) :
    Model X M (Z.prod A) where
  eval y := (P (m.insertRight y)).comap (bendR.symm.trans bendL).toLinearMap
  map := by
    intro _ _ y y' g h c
    obtain ⟨a,rfl⟩ := bendR.surjective c
    have e : bendR ((Mat.comp (Mat.prod .id g) a)) = (Mat.comp g (bendR a)) := by simp [bendR_post]
    rw [← e]
    change bendL a ∈ P (m.insertRight y) →
      bendL ((Mat.comp (Mat.prod .id g) a)) ∈ P (m.insertRight y')
    rw [bendL_post, id_comp]
    exact P.nat (insertRight_mor g h)

lemma mem_freeze {P : Form X A L} {y : X B M} {a : Mat Z (A.prod B)} :
    bendR a ∈ m.freeze P y ↔ bendL a ∈ P (m.insertRight y) := Iff.rfl

lemma Mor.freeze {u : Mat Z' Z} (h : m.Mor n u) (P : Form X A L) :
    (m.freeze P).Mor (n.freeze P) ((Mat.prod u .id)) := by
  intro _ y c
  obtain ⟨a,rfl⟩ := bendR.surjective c
  rw [← bendR_pre, mem_freeze, mem_freeze, bendL_pre]
  exact P.nat (h.insertRight y)

lemma freeze_mor {P : Form X A L} {P' : Form X C L} (f : Mat A C)
    (h : P ≤ Form.pre f P') :
    (m.freeze P).Mor (m.freeze P') ((Mat.prod .id f.tr)) := by
  intro _ y c
  obtain ⟨a,rfl⟩ := bendR.surjective c
  have e : bendR ((Mat.comp (Mat.prod f .id) a)) = (Mat.comp (bendR a) (Mat.prod .id f.tr)) := by simp [bendR_post]
  rw [← e, mem_freeze, mem_freeze, bendL_post, tr_id, id_prod_id, comp_id]
  exact fun ha => h _ ha

end Model

namespace Form

def ten (P : Form X A L) (Q : Form X B M) : Form X (A.prod B) ((Layout.append L M)) where
  eval m := (Q (m.freeze P)).comap bendR.toLinearMap
  nat := by
    intro _ _ m n u h a ha
    change bendR ((Mat.comp a u)) ∈ Q (n.freeze P)
    rw [bendR_pre]
    exact Q.nat (h.freeze P) ha

variable {m : Model X ((Layout.append L M)) Z}

lemma mem_ten {P : Form X A L} {Q : Form X B M} {a} :
    a ∈ ten P Q m ↔ bendR a ∈ Q (m.freeze P) := Iff.rfl

lemma mem_ten_atom {P : Form X A L} {y : X B M} {a} :
    a ∈ ten P (atom y) m ↔ bendL a ∈ P (m.insertRight y) := Iff.rfl

lemma atom_ten_atom (x : X A L) (y : X B M) :
    ten (atom x) (atom y) = atom (X.ten x y) :=
  ext_mem fun _ _ => Iff.rfl

lemma ten_map (f : Mat A C) (g : Mat B D) {P : Form X A L} {Q : Form X B M}
    {P' : Form X C L} {Q' : Form X D M} (h : P ≤ pre f P') (k : Q ≤ pre g Q') :
    ten P Q ≤ pre ((Mat.prod f g)) (ten P' Q') := by
  intro _ m a
  rw [mem_pre, mem_ten, mem_ten, bendR_post]
  intro ha
  exact k _ (Q.nat (Model.freeze_mor f h) ha)

lemma ten_mono {P P' : Form X A L} {Q Q' : Form X B M} (h : P ≤ P') (k : Q ≤ Q') :
    ten P Q ≤ ten P' Q' := by
  rw [← pre_id (ten P' Q'), ← id_prod_id]
  exact ten_map _ _ (by rwa [pre_id]) (by rwa [pre_id])

lemma ten_im_iso (e : Iso A C) (g : Iso B D) (P : Form X A L) (Q : Form X B M) :
    ten (im e.hom P) (im g.hom Q) = im ((Mat.prod e.hom g.hom)) (ten P Q) := by
  apply le_antisymm
  · rw [← Iso.prod_hom, im_iso_eq_pre (e.prod g), Iso.prod_inv]
    exact ten_map _ _ (im_iso_eq_pre e P).le (im_iso_eq_pre g Q).le
  · exact im_le.mpr (ten_map _ _ (im_le.mp le_rfl) (im_le.mp le_rfl))

lemma ten_pre (P : Form X A L) (g : Mat B D) (Q : Form X D M) :
    ten P (pre g Q) = pre ((Mat.prod .id g)) (ten P Q) := by
  exact ext_mem fun _ _ => by
    rw [mem_ten, mem_pre, mem_pre, mem_ten, bendR_post, tr_id, id_prod_id, comp_id]

lemma pre_ten_atom (f : Mat A C) (P : Form X C L) (y : X B M) :
    ten (pre f P) (atom y) = pre ((Mat.prod f .id)) (ten P (atom y)) := by
  exact ext_mem fun _ _ => by
    rw [mem_ten_atom, mem_pre, mem_pre, mem_ten_atom, bendL_post, tr_id, id_prod_id, comp_id]

lemma ten_im (P : Form X A L) (g : Mat B D) (Q : Form X B M) :
    ten P (im g Q) = im ((Mat.prod .id g)) (ten P Q) := by
  apply le_antisymm
  · intro _ m a
    rw [mem_ten, mem_im, mem_im]
    rintro ⟨b,hb,h⟩
    obtain ⟨c,rfl⟩ := bendR.surjective b
    exact ⟨c,hb,bendR.injective (by simpa [bendR_post] using h)⟩
  · exact im_le.mpr (ten_map _ _ (by rw [pre_id]) (im_le.mp le_rfl))

lemma im_ten_atom (f : Mat A C) (P : Form X A L) (y : X B M) :
    ten (im f P) (atom y) = im ((Mat.prod f .id)) (ten P (atom y)) := by
  apply le_antisymm
  · intro _ m a
    rw [mem_ten_atom, mem_im, mem_im]
    rintro ⟨b,hb,h⟩
    obtain ⟨c,rfl⟩ := bendL.surjective b
    exact ⟨c,hb,bendL.injective (by simpa [bendL_post] using h)⟩
  · exact im_le.mpr (ten_map _ _ (im_le.mp le_rfl) (by rw [pre_id]))

lemma ten_inf (P : Form X A L) (Q Q' : Form X B M) :
    ten P (Q ⊓ Q') = ten P Q ⊓ ten P Q' := rfl

lemma inf_ten_atom (P P' : Form X A L) (y : X B M) :
    ten (P ⊓ P') (atom y) = ten P (atom y) ⊓ ten P' (atom y) := rfl

lemma ten_sup (P : Form X A L) (Q Q' : Form X B M) :
    ten P (Q ⊔ Q') = ten P Q ⊔ ten P Q' := by
  refine le_antisymm ?_ (sup_le (ten_mono le_rfl le_sup_left) (ten_mono le_rfl le_sup_right))
  intro _ m a
  rw [mem_ten, sup_eval, Submodule.mem_sup, sup_eval, Submodule.mem_sup]
  rintro ⟨b,hb,c,hc,h⟩
  obtain ⟨b,rfl⟩ := bendR.surjective b
  obtain ⟨c,rfl⟩ := bendR.surjective c
  exact ⟨b,hb,c,hc,bendR.injective (by rwa [map_add])⟩

lemma sup_ten_atom (P P' : Form X A L) (y : X B M) :
    ten (P ⊔ P') (atom y) = ten P (atom y) ⊔ ten P' (atom y) := by
  refine le_antisymm ?_ (sup_le (ten_mono le_sup_left le_rfl) (ten_mono le_sup_right le_rfl))
  intro _ m a
  rw [mem_ten_atom, sup_eval, Submodule.mem_sup, sup_eval, Submodule.mem_sup]
  rintro ⟨b,hb,c,hc,h⟩
  obtain ⟨b,rfl⟩ := bendL.surjective b
  obtain ⟨c,rfl⟩ := bendL.surjective c
  exact ⟨b,hb,c,hc,bendL.injective (by rwa [map_add])⟩

lemma lift_ten (P : Form X A L) (Q : Form X B M) (t) :
    ten (lift P t) Q = lift (ten P Q) t := by
  refine ext_mem fun {Z} m a => ?_
  have h : m.freeze (lift P t) = (m.lift t).freeze P := by
    refine Model.ext fun y => SetLike.ext fun b => ?_
    obtain ⟨b,rfl⟩ := bendR.surjective b
    rw [Model.mem_freeze, Model.mem_freeze, lift_eval]
    have k : (m.insertRight y).lift t = (m.lift t).insertRight y := by
      refine Model.ext fun x => SetLike.ext fun c => ?_
      obtain ⟨c,rfl⟩ := bendL.surjective c
      change c ∈ m (X.ten (X.lift x t) y) ↔ c ∈ m (X.lift (X.ten x y) t)
      rw [X.lift_ten]
    rw [k]
  rw [lift_eval, mem_ten, mem_ten, h]

lemma ten_lift (P : Form X A L) (Q : Form X B M) (t) :
    ten P (lift Q t) = lift (ten P Q) t := by
  refine ext_mem fun {Z} m a => ?_
  have h : (m.freeze P).lift t = (m.lift t).freeze P := by
    refine Model.ext fun y => SetLike.ext fun b => ?_
    obtain ⟨b,rfl⟩ := bendR.surjective b
    change bendR b ∈ m.freeze P (X.lift y t) ↔ _
    rw [Model.mem_freeze, Model.mem_freeze]
    have k : m.insertRight (X.lift y t) = (m.lift t).insertRight y := by
      refine Model.ext fun x => SetLike.ext fun c => ?_
      obtain ⟨c,rfl⟩ := bendL.surjective c
      change c ∈ m (X.ten x (X.lift y t)) ↔ c ∈ m (X.lift (X.ten x y) t)
      rw [X.ten_lift]
    rw [k]
  rw [lift_eval, mem_ten, mem_ten, lift_eval, h]

lemma rel_ten {L' M' : Layout τ} (r : L.Hom L') (s : M.Hom M')
    (P : Form X A L) (Q : Form X B M) :
    rel (r.append s) (ten P Q) = ten (rel r P) (rel s Q) := by
  refine ext_mem fun {Z} m a => ?_
  have h : (m.along (r.append s)).freeze P = (m.freeze (rel r P)).along s := by
    refine Model.ext fun y => SetLike.ext fun b => ?_
    obtain ⟨b,rfl⟩ := bendR.surjective b
    change _ ↔ bendR b ∈ m.freeze (rel r P) (X.rel s y)
    rw [Model.mem_freeze, Model.mem_freeze, rel_eval]
    have k : (m.along (r.append s)).insertRight y =
        (m.insertRight (X.rel s y)).along r := by
      refine Model.ext fun x => SetLike.ext fun c => ?_
      obtain ⟨c,rfl⟩ := bendL.surjective c
      change c ∈ m (X.rel (r.append s) (X.ten x y)) ↔
        c ∈ m (X.ten (X.rel r x) (X.rel s y))
      rw [X.rel_ten]
    rw [k]
  rw [rel_eval, mem_ten, mem_ten, rel_eval, h]

lemma via_gate {g : A.Gate B} {r : L.Hom M} {P : Form X A L} {Q : Form X B M}
    (h : ∀ {Z} (m : Model X M Z) (a : Mat Z A),
      a ∈ P (m.along r) ↔ (Mat.comp (gate g) a) ∈ Q m) :
    rel r (im (.gate g) P) = Q := by
  refine ext_mem fun m b => ?_
  rw [rel_eval, ← Iso.gate_hom, im_iso_eq_pre, mem_pre, h]
  rw [← Iso.gate_hom, Iso.hom_inv_assoc]

lemma atom_gate_iff (m : Model X M Z) (g : A.Gate B) (r : L.Hom M)
    (x : X A L) (y : X B M) (h : X.rel r (X.push (.gate g) x) = y)
    (a : Mat Z A) :
    a ∈ (m.along r) x ↔ (Mat.comp (gate g) a) ∈ m y := by
  change a ∈ atom x (m.along r) ↔ (Mat.comp (gate g) a) ∈ atom y m
  rw [← h, ← rel_atom, ← Iso.gate_hom, ← im_iso_atom, rel_eval, im_iso_mem]

lemma test_gate (P : Form X A L) {m : Model X L Z} {n : Model X L Z'}
    (g : Z'.Gate Z)
    (h : ∀ {B} (x : X B L) a, a ∈ m x ↔ (Mat.comp a (gate g)) ∈ n x)
    {a : Mat Z A} {a' : Mat Z' A} (ha : (Mat.comp a (gate g)) = a') :
    a ∈ P m ↔ a' ∈ P n := by
  subst a'
  let e := Iso.gate g
  change a ∈ P m ↔ (Mat.comp a e.hom) ∈ P n
  constructor
  · exact P.nat (fun _ x a => (h x a).mp)
  · intro ha
    have k : n.Mor m e.inv := by
      intro _ x b hb
      apply (h x _).mpr
      change (Mat.comp (((Mat.comp b e.inv))) e.hom) ∈ n x
      simpa
    simpa using P.nat k ha

lemma unit (P : Form X A L) :
    rel (.right L) (im (.gate (.runit A))
      (ten P (atom (X (Rows.unit ι) .empty).o))) = P := by
  refine via_gate fun {Z} m a => ?_
  rw [mem_ten_atom]
  refine P.test_gate (Rows.Gate.runit Z).symm ?_ ?_
  · intro B x b
    obtain ⟨b,rfl⟩ := bendL.surjective b
    rw [Model.mem_insertRight, atom_gate_iff m (.runit B) _ _ _ (X.unit x)]
    have h : (Mat.comp (gate (.runit B)) b) = (Mat.comp (bendL b) (gate (Rows.Gate.runit Z).symm)) := by
      apply Mat.ext <;> intro i <;> ext
      rw [gate_comp_apply, comp_gate_apply]
      rfl
    rw [h]
  · apply Mat.ext <;> intro i <;> ext
    rw [comp_gate_apply, gate_comp_apply]
    rfl

lemma swap_atom (P : Form X A L) (y : X B M) :
    rel (.swap L M) (im (.gate (.swap A B))
      (ten P (atom y))) = ten (atom y) P := by
  refine via_gate fun {Z} m a => ?_
  rw [mem_ten_atom, mem_ten]
  have h : (m.along (.swap L M)).insertRight y = m.freeze (atom y) := by
    refine Model.ext fun {C} x => SetLike.ext fun b => ?_
    obtain ⟨b,rfl⟩ := bendL.surjective b
    rw [Model.mem_insertRight, atom_gate_iff m _ _ _ _ (X.swap x y)]
    have e : bendL b = bendR ((Mat.comp (gate (.swap C B)) b)) := by
      apply Mat.ext <;> intro i <;> ext
      rw [bendR_apply, gate_comp_apply]; rfl
    rw [e]; rfl
  have e : bendL a = bendR ((Mat.comp (gate (.swap A B)) a)) := by
    apply Mat.ext <;> intro i <;> ext
    rw [bendR_apply, gate_comp_apply]; rfl
  rw [h, e]

lemma freeze_mem {P : Form X A L} {y : X B M} {b} :
    b ∈ m.freeze P y ↔ bendL (bendR.symm b) ∈ P (m.insertRight y) := Iff.rfl

lemma insert_mem {y : X B M} {x : X A L} {b} :
    b ∈ m.insertRight y x ↔ bendL.symm b ∈ m (X.ten x y) := Iff.rfl

lemma ten_assoc (P : Form X A L) (Q : Form X B M) (R : Form X C N) :
    rel (.assoc L M N) (im (.gate (.assoc A B C))
      (ten (ten P Q) R)) = ten P (ten Q R) := by
  refine via_gate fun {Z} m a => ?_
  rw [mem_ten, mem_ten, mem_ten]
  refine R.test_gate (.assoc Z A B) ?_ (by
    apply Mat.ext <;> intro i <;> ext
    rw [comp_gate_apply, bendR_apply, bendR_apply, bendR_apply, gate_comp_apply]
    rfl)
  intro D z b
  rw [freeze_mem, freeze_mem, mem_ten]
  let g : ((Z.prod A).prod D).Gate ((Z.prod D).prod A) :=
    ((Rows.Gate.assoc Z A D).trans (.prod (.refl _) (.swap A D))).trans
      (Rows.Gate.assoc Z D A).symm
  refine Q.test_gate g ?_ (by
    apply Mat.ext <;> intro i <;> ext
    simp only [comp_gate_apply, bendL_apply, bendR_apply, bendR_symm_apply]; rfl)
  intro E y c
  rw [freeze_mem, insert_mem, freeze_mem]
  let k : (Z.prod (E.prod D)).Gate ((Z.prod D).prod E) :=
    ((Rows.Gate.refl Z).prod (.swap E D)).trans (Rows.Gate.assoc Z D E).symm
  refine P.test_gate k ?_ (by
    apply Mat.ext <;> intro i <;> ext
    simp only [comp_gate_apply, bendL_apply, bendL_symm_apply, bendR_symm_apply]; rfl)
  intro F x d
  rw [insert_mem, insert_mem, insert_mem, atom_gate_iff m _ _ _ _ (X.assoc x y z)]
  have h : (Mat.comp (gate (.assoc F E D)) (bendL.symm (bendL.symm d))) =
      bendL.symm ((Mat.comp d (gate k))) := by
    apply Mat.ext <;> intro i <;> ext
    simp only [gate_comp_apply, bendL_symm_apply, comp_gate_apply]; rfl
  rw [h]

end Form
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPTensor
