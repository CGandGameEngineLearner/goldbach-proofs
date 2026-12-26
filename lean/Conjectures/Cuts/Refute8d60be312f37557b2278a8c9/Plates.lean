import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Gates

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.PP.Mat -/
noncomputable section FromC02PPMat

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open scoped Classical

variable {ι : Type*} {A B C D : Rows ι}

def Clear (n : ℕ) (x : ℚ) := (n : ℚ) * x ∈ (Int.castRingHom ℚ).range

namespace Clear

variable {n m : ℕ} {x y : ℚ}

theorem out (h : Clear n x) : ∃ z : ℤ, (z : ℚ) = (n : ℚ) * x := h

theorem den (x : ℚ) : Clear x.den x := ⟨_, (Rat.den_mul_eq_num x).symm⟩

theorem one (n : ℕ) : Clear n 1 := by
  unfold Clear
  rw [mul_one]
  exact natCast_mem _ _

theorem zero (n : ℕ) : Clear n 0 := by
  unfold Clear
  rw [mul_zero]
  exact Subring.zero_mem _

theorem neg (h : Clear n x) : Clear n (-x) := by
  unfold Clear
  rw [mul_neg]
  exact Subring.neg_mem _ h

theorem add (h : Clear n x) (h' : Clear n y) : Clear n (x + y) := by
  unfold Clear
  rw [mul_add]
  exact Subring.add_mem _ h h'

theorem mul (h : Clear n x) (h' : Clear m y) : Clear (n * m) (x * y) := by
  unfold Clear
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact Subring.mul_mem _ h h'

theorem of_dvd (h : Clear n x) (d : n ∣ m) : Clear m x := by
  obtain ⟨k, rfl⟩ := d
  simpa only [mul_one] using h.mul (one k)

theorem sum {I : Type*} {f : I → ℚ} {s : Finset I} (h : ∀ i ∈ s, Clear n (f i)) :
    Clear n (∑ i ∈ s, f i) := by
  unfold Clear
  rw [Finset.mul_sum]
  exact Subring.sum_mem _ h

end Clear

structure Mat (A B : Rows ι) where
  val : ∀ i, Matrix (B i) (A i) ℚ
  bounded : ∃ n : ℕ, 0 < n ∧ ∀ i b a, Clear n (val i b a)

namespace Mat

instance : CoeFun (Mat A B) (fun _ => ∀ i, Matrix (B i) (A i) ℚ) := ⟨val⟩

theorem val_injective : Function.Injective (val (A := A) (B := B)) := by
  rintro ⟨f, _⟩ ⟨g, _⟩ (h : f = g)
  cases h
  rfl

theorem ext {f g : Mat A B} (h : ∀ i, f i = g i) : f = g :=
  val_injective (funext h)

instance : Zero (Mat A B) := ⟨⟨0, 1, Nat.one_pos, fun _ _ _ => .zero _⟩⟩

instance : Neg (Mat A B) where
  neg f := ⟨-f.val, by
    obtain ⟨n, hn, h⟩ := f.bounded
    exact ⟨n, hn, fun i b a => (h i b a).neg⟩⟩

instance : Add (Mat A B) where
  add f g := ⟨f.val + g.val, by
    obtain ⟨n, hn, h⟩ := f.bounded
    obtain ⟨m, hm, h'⟩ := g.bounded
    exact ⟨n * m, Nat.mul_pos hn hm, fun i b a =>
      ((h i b a).of_dvd (dvd_mul_right ..)).add ((h' i b a).of_dvd (dvd_mul_left ..))⟩⟩

instance : SMul ℚ (Mat A B) where
  smul q f := ⟨q • f.val, by
    obtain ⟨n, hn, h⟩ := f.bounded
    exact ⟨q.den * n, Nat.mul_pos (Rat.den_pos q) hn,
      fun i b a => (Clear.den q).mul (h i b a)⟩⟩

instance : Sub (Mat A B) where
  sub f g := ⟨f.val - g.val, by rw [sub_eq_add_neg]; exact (f + -g).bounded⟩

instance : SMul ℕ (Mat A B) where
  smul n f := ⟨n • f.val, by rw [← Nat.cast_smul_eq_nsmul ℚ]; exact ((n : ℚ) • f).bounded⟩

instance : SMul ℤ (Mat A B) where
  smul n f := ⟨n • f.val, by rw [← Int.cast_smul_eq_zsmul ℚ]; exact ((n : ℚ) • f).bounded⟩

instance : AddCommGroup (Mat A B) :=
  val_injective.addCommGroup val rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℚ (Mat A B) :=
  Function.Injective.module ℚ ⟨⟨val, rfl⟩, fun _ _ => rfl⟩ val_injective fun _ _ => rfl

@[simp] theorem zero_val (i) : (0 : Mat A B) i = 0 := rfl
@[simp] theorem add_val (f g : Mat A B) (i) : (f + g) i = f i + g i := rfl
@[simp] theorem sub_val (f g : Mat A B) (i) : (f - g) i = f i - g i := rfl
@[simp] theorem neg_val (f : Mat A B) (i) : (-f) i = -f i := rfl
@[simp] theorem smul_val (q : ℚ) (f : Mat A B) (i) : (q • f) i = q • f i := rfl

def comp (f : Mat B C) (g : Mat A B) : Mat A C where
  val i := f i * g i
  bounded := by
    obtain ⟨n, hn, h⟩ := f.bounded
    obtain ⟨m, hm, h'⟩ := g.bounded
    exact ⟨n * m, Nat.mul_pos hn hm, fun i c a =>
      Clear.sum (fun b _ => (h i c b).mul (h' i b a))⟩

end Mat

namespace Mat

@[simp] theorem comp_val (f : Mat B C) (g : Mat A B) (i) : ((Mat.comp f g)) i = f i * g i := rfl

def tr (f : Mat A B) : Mat B A where
  val i := (f i).transpose
  bounded := by
    obtain ⟨n, hn, h⟩ := f.bounded
    exact ⟨n, hn, fun i a b => h i b a⟩

@[simp] theorem tr_val (f : Mat A B) (i) : f.tr i = (f i).transpose := rfl

def send (p : ∀ i, A i → B i) : Mat A B where
  val i := Matrix.of fun b a => if b = p i a then 1 else 0
  bounded := by
    refine ⟨1, Nat.one_pos, fun i b a => ?_⟩
    rw [Matrix.of_apply]
    split
    · exact .one _
    · exact .zero _

theorem send_apply (p : ∀ i, A i → B i) (i) [DecidableEq (B i)] (b a) :
    send (A := A) (B := B) p i b a = if b = p i a then 1 else 0 := by
  unfold send
  dsimp
  split <;> simp_all

def id : Mat A A := send fun _ a => a

@[simp] theorem id_val (i) [DecidableEq (A i)] : (id : Mat A A) i = 1 := by
  ext
  rw [id, send_apply, Matrix.one_apply]

def gate (g : A.Gate B) : Mat A B := send fun i => g i

def inl : Mat A (A.sum B) := send fun _ => .inl
def inr : Mat B (A.sum B) := send fun _ => .inr

def fst : Mat (A.sum B) A := inl.tr
def snd : Mat (A.sum B) B := inr.tr

def prod (f : Mat A B) (g : Mat C D) : Mat (A.prod C) (B.prod D) where
  val i := Matrix.of fun bd ac => f i bd.1 ac.1 * g i bd.2 ac.2
  bounded := by
    obtain ⟨n, hn, h⟩ := f.bounded
    obtain ⟨m, hm, h'⟩ := g.bounded
    exact ⟨n * m, Nat.mul_pos hn hm, fun i bd ac =>
      (h i bd.1 ac.1).mul (h' i bd.2 ac.2)⟩

theorem prod_apply (f : Mat A B) (g : Mat C D) (i bd ac) :
    f.prod g i bd ac = f i bd.1 ac.1 * g i bd.2 ac.2 := rfl

end Mat

structure Iso (A B : Rows ι) where
  hom : Mat A B
  inv : Mat B A
  inv_hom : (Mat.comp inv hom) = .id
  hom_inv : (Mat.comp hom inv) = .id

namespace Mat

def const (ι : Type*) {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (m : Matrix J I ℚ) : Mat (Rows.const ι I) (Rows.const ι J) where
  val _ := m
  bounded := by
    refine ⟨∏ p : J × I, (m p.1 p.2).den, ?_, ?_⟩
    · exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _)
    · intro _ j i
      exact (Clear.den _).of_dvd (Finset.dvd_prod_of_mem
        (fun p : J × I => (m p.1 p.2).den) (Finset.mem_univ (j,i)))

@[simp] theorem const_val {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (m : Matrix J I ℚ) (i : ι) : const ι m i = m := rfl

end Mat
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPMat

/- C02.PP.MatBasic -/
noncomputable section FromC02PPMatBasic

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open scoped Classical

variable {ι : Type*} {A B C D E F Z : Rows ι}

namespace Mat

@[simp] lemma assoc (f : Mat C D) (g : Mat B C) (h : Mat A B) :
    (Mat.comp (((Mat.comp f g))) h) = (Mat.comp f (Mat.comp g h)) :=
  ext fun i => Matrix.mul_assoc (f i) (g i) (h i)

@[simp] lemma id_comp (f : Mat A B) : (Mat.comp id f) = f := ext fun _ => by simp

@[simp] lemma comp_id (f : Mat A B) : (Mat.comp f id) = f := ext fun _ => by simp

@[simp] lemma zero_comp (f : Mat A B) : (Mat.comp (0 : Mat B C) f) = 0 := ext fun _ => by simp

@[simp] lemma comp_zero (f : Mat B C) : (Mat.comp f (0 : Mat A B)) = 0 := ext fun _ => by simp

@[simp] lemma add_comp (f g : Mat B C) (h : Mat A B) :
    (Mat.comp (f + g) h) = (Mat.comp f h) + (Mat.comp g h) :=
  ext fun i => Matrix.add_mul (f i) (g i) (h i)

@[simp] lemma comp_add (f : Mat B C) (g h : Mat A B) :
    (Mat.comp f (g + h)) = (Mat.comp f g) + (Mat.comp f h) :=
  ext fun i => Matrix.mul_add (f i) (g i) (h i)

@[simp] lemma smul_comp (q : ℚ) (f : Mat B C) (g : Mat A B) :
    (Mat.comp (q • f) g) = q • ((Mat.comp f g)) :=
  ext fun _ => by simp

@[simp] lemma comp_smul (q : ℚ) (f : Mat B C) (g : Mat A B) :
    (Mat.comp f (q • g)) = q • ((Mat.comp f g)) :=
  ext fun _ => by simp

def post (f : Mat B C) : Mat A B →ₗ[ℚ] Mat A C where
  toFun g := (Mat.comp f g)
  map_add' := comp_add f
  map_smul' q := comp_smul q f

def pre (g : Mat A B) : Mat B C →ₗ[ℚ] Mat A C where
  toFun f := (Mat.comp f g)
  map_add' f f' := add_comp f f' g
  map_smul' q f := smul_comp q f g

@[simp] lemma post_apply (f : Mat B C) (g : Mat A B) : f.post g = (Mat.comp f g) := rfl

@[simp] lemma pre_apply (f : Mat B C) (g : Mat A B) : g.pre f = (Mat.comp f g) := rfl

@[simp] lemma neg_comp (f : Mat B C) (g : Mat A B) :
    (Mat.comp (-f) g) = -((Mat.comp f g)) := map_neg (pre g) f

@[simp] lemma comp_neg (f : Mat B C) (g : Mat A B) :
    (Mat.comp f (-g)) = -((Mat.comp f g)) := map_neg (post f) g

@[simp] lemma sub_comp (f g : Mat B C) (h : Mat A B) :
    (Mat.comp (f - g) h) = (Mat.comp f h) - (Mat.comp g h) := map_sub (pre h) f g

@[simp] lemma comp_sub (f : Mat B C) (g h : Mat A B) :
    (Mat.comp f (g - h)) = (Mat.comp f g) - (Mat.comp f h) := map_sub (post f) g h

lemma sum_comp {I : Type*} (s : Finset I) (f : I → Mat B C) (h : Mat A B) :
    (Mat.comp (∑ i ∈ s, f i) h) = ∑ i ∈ s, (Mat.comp (f i) h) := map_sum (pre h) f _

lemma comp_sum {I : Type*} (f : Mat B C) (s : Finset I) (g : I → Mat A B) :
    (Mat.comp f (∑ i ∈ s, g i)) = ∑ i ∈ s, (Mat.comp f (g i)) := map_sum (post f) g _

@[simp] lemma tr_tr (f : Mat A B) : f.tr.tr = f := rfl
@[simp] lemma tr_zero : (0 : Mat A B).tr = 0 := rfl
@[simp] lemma tr_add (f g : Mat A B) : (f + g).tr = f.tr + g.tr := rfl
@[simp] lemma tr_id : (id : Mat A A).tr = id := ext fun _ => by simp
@[simp] lemma tr_comp (f : Mat B C) (g : Mat A B) : ((Mat.comp f g)).tr = (Mat.comp g.tr f.tr) :=
  ext fun i => Matrix.transpose_mul (f i) (g i)

lemma comp_send_apply (f : Mat B C) (g : ∀ i, A i → B i) (i c a) :
    ((Mat.comp f (send (A := A) g))) i c a = f i c (g i a) := by
  simp [Matrix.mul_apply, send_apply]

lemma tr_send_comp_apply (f : ∀ i, C i → B i) (g : Mat A B) (i c a) :
    ((Mat.comp ((send (A := C) f).tr) g)) i c a = g i (f i c) a := by
  simp [Matrix.mul_apply, send_apply]

lemma comp_gate_apply (f : Mat B C) (g : A.Gate B) (i c a) :
    ((Mat.comp f (gate g))) i c a = f i c (g i a) :=
  comp_send_apply (A := A) f _ ..

@[simp] lemma tr_gate (g : A.Gate B) : (gate g).tr = gate g.symm := by
  apply Mat.ext
  intro i
  ext a b
  simp [gate, send_apply, Rows.Gate.symm, Equiv.eq_symm_apply, eq_comm]

lemma gate_comp_apply (f : B.Gate C) (g : Mat A B) (i c a) :
    ((Mat.comp (gate f) g)) i c a = g i ((f i).symm c) a := by
  have h : gate f = (gate f.symm).tr := (tr_gate f.symm).symm
  rw [h]
  exact tr_send_comp_apply (C := C) _ g _ _ _

@[simp] lemma gate_refl (A : Rows ι) : gate (.refl A) = id := rfl

lemma gate_trans (f : A.Gate B) (g : B.Gate C) :
    gate (f.trans g) = (Mat.comp (gate g) (gate f)) := by
  apply Mat.ext
  intro i
  ext
  rw [comp_gate_apply]
  rfl

end Mat

namespace Iso

@[simp] alias hom_inv_rule := hom_inv
@[simp] alias inv_hom_rule := inv_hom

@[simp] lemma hom_inv_assoc (e : Iso A B) (g : Mat Z B) : (Mat.comp e.hom (Mat.comp e.inv g)) = g := by
  rw [← Mat.assoc, hom_inv, Mat.id_comp]

@[simp] lemma inv_hom_assoc (e : Iso A B) (g : Mat Z A) : (Mat.comp e.inv (Mat.comp e.hom g)) = g := by
  rw [← Mat.assoc, inv_hom, Mat.id_comp]

def refl (A : Rows ι) : Iso A A where
  hom := .id
  inv := .id
  hom_inv := Mat.id_comp _
  inv_hom := Mat.id_comp _

def symm (e : Iso A B) : Iso B A := ⟨e.inv, e.hom, e.hom_inv, e.inv_hom⟩

def trans (e : Iso A B) (f : Iso B C) : Iso A C where
  hom := (Mat.comp f.hom e.hom)
  inv := (Mat.comp e.inv f.inv)
  hom_inv := by simp
  inv_hom := by simp

@[simp] lemma refl_hom (A : Rows ι) : (refl A).hom = .id := rfl
@[simp] lemma refl_inv (A : Rows ι) : (refl A).inv = .id := rfl
@[simp] lemma symm_hom (e : Iso A B) : e.symm.hom = e.inv := rfl
@[simp] lemma symm_inv (e : Iso A B) : e.symm.inv = e.hom := rfl
@[simp] lemma trans_hom (e : Iso A B) (f : Iso B C) : (e.trans f).hom = (Mat.comp f.hom e.hom) := rfl
@[simp] lemma trans_inv (e : Iso A B) (f : Iso B C) : (e.trans f).inv = (Mat.comp e.inv f.inv) := rfl

lemma ext {e f : Iso A B} (h : e.hom = f.hom) : e = f := by
  have k : e.inv = f.inv := by
    simpa using congrArg (fun m => (Mat.comp e.inv (Mat.comp m f.inv))) h.symm
  cases e; cases f
  cases h; cases k; rfl

def tr (e : Iso A B) : Iso B A where
  hom := e.hom.tr
  inv := e.inv.tr
  hom_inv := by rw [← Mat.tr_comp, inv_hom, Mat.tr_id]
  inv_hom := by rw [← Mat.tr_comp, hom_inv, Mat.tr_id]

def gate (g : A.Gate B) : Iso A B where
  hom := .gate g
  inv := .gate g.symm
  hom_inv := by
    have h : g.symm.trans g = .refl _ := funext fun i => Equiv.ext (g i).apply_symm_apply
    rw [← Mat.gate_trans, h, Mat.gate_refl]
  inv_hom := by
    have h : g.trans g.symm = .refl _ := funext fun i => Equiv.ext (g i).symm_apply_apply
    rw [← Mat.gate_trans, h, Mat.gate_refl]

lemma gate_hom (g : A.Gate B) : (gate g).hom = Mat.gate g := rfl
lemma gate_inv (g : A.Gate B) : (gate g).inv = Mat.gate g.symm := rfl

end Iso

namespace Mat

lemma fst_comp_apply (f : Mat Z (A.sum B)) (i a z) :
    ((Mat.comp fst f)) i a z = f i (.inl a) z :=
  tr_send_comp_apply (C := A) _ f i a z

lemma comp_inl_apply (f : Mat (A.sum B) Z) (i z a) :
    ((Mat.comp f inl)) i z a = f i z (.inl a) :=
  comp_send_apply (A := A) f _ i z a

@[simp] lemma fst_inl : (Mat.comp ((fst : Mat (A.sum B) A)) inl) = id := by
  apply Mat.ext
  intro i
  ext
  rw [fst_comp_apply]
  simp [inl, send_apply, Matrix.one_apply]

@[simp] lemma fst_inl_assoc (f : Mat Z A) :
    (Mat.comp ((fst : Mat (A.sum B) A)) (Mat.comp inl f)) = f := by
  rw [← assoc, fst_inl, id_comp]

@[simp] lemma fst_inr : (Mat.comp ((fst : Mat (A.sum B) A)) inr) = 0 := by
  apply Mat.ext
  intro i
  ext
  rw [fst_comp_apply]
  simp [inr, send_apply]

@[simp] lemma fst_inr_assoc (f : Mat Z B) :
    (Mat.comp ((fst : Mat (A.sum B) A)) (Mat.comp inr f)) = 0 := by
  rw [← assoc, fst_inr, zero_comp]

lemma snd_comp_apply (f : Mat Z (A.sum B)) (i b z) :
    ((Mat.comp snd f)) i b z = f i (.inr b) z :=
  tr_send_comp_apply (C := B) _ f i b z

lemma comp_inr_apply (f : Mat (A.sum B) Z) (i z b) :
    ((Mat.comp f inr)) i z b = f i z (.inr b) :=
  comp_send_apply (A := B) f _ i z b

@[simp] lemma snd_inl : (Mat.comp ((snd : Mat (A.sum B) B)) inl) = 0 := by
  apply Mat.ext
  intro i
  ext
  rw [snd_comp_apply]
  simp [inl, send_apply]

@[simp] lemma snd_inl_assoc (f : Mat Z A) :
    (Mat.comp ((snd : Mat (A.sum B) B)) (Mat.comp inl f)) = 0 := by
  rw [← assoc, snd_inl, zero_comp]

@[simp] lemma snd_inr : (Mat.comp ((snd : Mat (A.sum B) B)) inr) = id := by
  apply Mat.ext
  intro i
  ext
  rw [snd_comp_apply]
  simp [inr, send_apply, Matrix.one_apply]

@[simp] lemma snd_inr_assoc (f : Mat Z B) :
    (Mat.comp ((snd : Mat (A.sum B) B)) (Mat.comp inr f)) = f := by
  rw [← assoc, snd_inr, id_comp]

lemma ext_into {f g : Mat Z (A.sum B)} (h : (Mat.comp fst f) = (Mat.comp fst g)) (k : (Mat.comp snd f) = (Mat.comp snd g)) :
    f = g := by
  apply Mat.ext
  intro i
  ext (a|b) z
  · rw [← fst_comp_apply, ← fst_comp_apply, h]
  · rw [← snd_comp_apply, ← snd_comp_apply, k]

lemma ext_out {f g : Mat (A.sum B) Z} (h : (Mat.comp f inl) = (Mat.comp g inl)) (k : (Mat.comp f inr) = (Mat.comp g inr)) :
    f = g := by
  apply Mat.ext
  intro i
  ext z (a|b)
  · rw [← comp_inl_apply, ← comp_inl_apply, h]
  · rw [← comp_inr_apply, ← comp_inr_apply, k]

def pair (f : Mat Z A) (g : Mat Z B) : Mat Z (A.sum B) :=
  (Mat.comp inl f) + (Mat.comp inr g)

@[simp] lemma fst_pair (f : Mat Z A) (g : Mat Z B) : (Mat.comp fst (f.pair g)) = f := by simp [pair]

@[simp] lemma snd_pair (f : Mat Z A) (g : Mat Z B) : (Mat.comp snd (f.pair g)) = g := by simp [pair]

lemma pair_comp (f : Mat C A) (g : Mat C B) (h : Mat Z C) :
    (Mat.comp (f.pair g) h) = ((Mat.comp f h)).pair ((Mat.comp g h)) := by simp [pair]

@[simp] lemma fst_pair_assoc (f : Mat C A) (g : Mat C B) (h : Mat Z C) :
    (Mat.comp fst (Mat.comp (f.pair g) h)) = (Mat.comp f h) := by rw [← assoc, fst_pair]

@[simp] lemma snd_pair_assoc (f : Mat C A) (g : Mat C B) (h : Mat Z C) :
    (Mat.comp snd (Mat.comp (f.pair g) h)) = (Mat.comp g h) := by rw [← assoc, snd_pair]

lemma pair_proj (f : Mat Z (A.sum B)) : ((Mat.comp fst f)).pair ((Mat.comp snd f)) = f :=
  ext_into (by simp) (by simp)

lemma pair_fst_snd : (fst.pair snd : Mat (A.sum B) (A.sum B)) = id :=
  ext_into (by simp) (by simp)

lemma biprod : ((Mat.comp inl fst) : Mat (A.sum B) (A.sum B)) + (Mat.comp inr snd) = id :=
  pair_fst_snd

def diag (f : Mat A C) (g : Mat B D) : Mat (A.sum B) (C.sum D) :=
  ((Mat.comp f fst)).pair ((Mat.comp g snd))

@[simp] lemma fst_diag (f : Mat A C) (g : Mat B D) :
    (Mat.comp fst (f.diag g)) = (Mat.comp f fst) :=
  fst_pair ..

@[simp] lemma fst_diag_assoc (f : Mat A C) (g : Mat B D) (h : Mat Z (A.sum B)) :
    (Mat.comp fst (Mat.comp (f.diag g) h)) = (Mat.comp f (Mat.comp fst h)) := by rw [← assoc, fst_diag, assoc]

@[simp] lemma diag_inl (f : Mat A C) (g : Mat B D) :
    (Mat.comp (f.diag g) inl) = (Mat.comp inl f) := by
  unfold diag
  apply ext_into <;> simp

@[simp] lemma diag_inl_assoc (f : Mat A C) (g : Mat B D) (h : Mat Z A) :
    (Mat.comp (f.diag g) (Mat.comp inl h)) = (Mat.comp inl (Mat.comp f h)) := by rw [← assoc, diag_inl, assoc]

@[simp] lemma snd_diag (f : Mat A C) (g : Mat B D) :
    (Mat.comp snd (f.diag g)) = (Mat.comp g snd) :=
  snd_pair ..

@[simp] lemma snd_diag_assoc (f : Mat A C) (g : Mat B D) (h : Mat Z (A.sum B)) :
    (Mat.comp snd (Mat.comp (f.diag g) h)) = (Mat.comp g (Mat.comp snd h)) := by rw [← assoc, snd_diag, assoc]

@[simp] lemma diag_inr (f : Mat A C) (g : Mat B D) :
    (Mat.comp (f.diag g) inr) = (Mat.comp inr g) := by
  unfold diag
  apply ext_into <;> simp

@[simp] lemma diag_inr_assoc (f : Mat A C) (g : Mat B D) (h : Mat Z B) :
    (Mat.comp (f.diag g) (Mat.comp inr h)) = (Mat.comp inr (Mat.comp g h)) := by rw [← assoc, diag_inr, assoc]

@[simp] lemma id_diag_id : (id : Mat A A).diag (id : Mat B B) = id :=
  ext_into (by simp) (by simp)

lemma diag_comp_diag (f : Mat C E) (g : Mat D F) (h : Mat A C) (k : Mat B D) :
    (Mat.comp (f.diag g) (h.diag k)) = ((Mat.comp f h)).diag ((Mat.comp g k)) :=
  ext_into (by simp) (by simp)

end Mat

namespace Iso

def diag (e : Iso A C) (f : Iso B D) : Iso (A.sum B) (C.sum D) where
  hom := e.hom.diag f.hom
  inv := e.inv.diag f.inv
  hom_inv := by simp [Mat.diag_comp_diag]
  inv_hom := by simp [Mat.diag_comp_diag]

lemma diag_hom (e : Iso A C) (f : Iso B D) : (e.diag f).hom = e.hom.diag f.hom := rfl
lemma diag_inv (e : Iso A C) (f : Iso B D) : (e.diag f).inv = e.inv.diag f.inv := rfl

end Iso

namespace Mat

@[simp] lemma id_prod_id : (Mat.prod (id : Mat A A) (id : Mat B B)) = id := by
  apply Mat.ext
  intro i
  ext ⟨a,b⟩ ⟨a',b'⟩
  by_cases h : a = a' <;> simp [prod_apply, Matrix.one_apply, Rows.prod, h]

@[simp] lemma zero_prod (g : Mat B D) : (Mat.prod (0 : Mat A C) g) = 0 := by
  apply Mat.ext
  intro i
  ext; simp [prod_apply]

@[simp] lemma prod_zero (f : Mat A C) : (Mat.prod f (0 : Mat B D)) = 0 := by
  apply Mat.ext
  intro i
  ext; simp [prod_apply]

lemma add_prod (f f' : Mat A C) (g : Mat B D) : (Mat.prod (f + f') g) = (Mat.prod f g) + (Mat.prod f' g) := by
  apply Mat.ext
  intro i
  ext; simp [prod_apply, add_mul]

lemma prod_add (f : Mat A C) (g g' : Mat B D) : (Mat.prod f (g + g')) = (Mat.prod f g) + (Mat.prod f g') := by
  apply Mat.ext
  intro i
  ext; simp [prod_apply, mul_add]

@[simp] lemma tr_prod (f : Mat A C) (g : Mat B D) : ((Mat.prod f g)).tr = (Mat.prod f.tr g.tr) := rfl

@[simp] lemma prod_comp_prod (f : Mat C E) (g : Mat D F) (h : Mat A C) (k : Mat B D) :
    (Mat.comp (Mat.prod f g) (Mat.prod h k)) = (Mat.prod (((Mat.comp f h))) (((Mat.comp g k)))) := by
  apply Mat.ext
  intro i
  ext a b
  rw [comp_val, Matrix.mul_apply, prod_apply, comp_val, comp_val, Matrix.mul_apply,
    Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by rw [prod_apply, prod_apply, mul_mul_mul_comm]

@[simp] lemma prod_comp_prod_assoc (f : Mat C E) (g : Mat D F) (h : Mat A C) (k : Mat B D)
    (m : Mat Z (A.prod B)) :
    (Mat.comp (Mat.prod f g) (Mat.comp (Mat.prod h k) m)) = (Mat.comp (Mat.prod (((Mat.comp f h))) (((Mat.comp g k)))) m) := by rw [← assoc, prod_comp_prod]

lemma send_prod (f : ∀ i, A i → C i) (g : ∀ i, B i → D i) :
    (Mat.prod (send (A := A) (B := C) f) (send (A := B) (B := D) g)) =
    send (A := A.prod B) (B := C.prod D) fun i p => (f i p.1, g i p.2) := by
  apply Mat.ext
  intro i
  ext ⟨c,d⟩ ⟨a,b⟩
  rw [prod_apply, send_apply, send_apply, send_apply]
  by_cases h : c = f i a <;> simp [Rows.prod, h]

lemma gate_prod (f : A.Gate C) (g : B.Gate D) :
    gate (f.prod g) = (Mat.prod (gate f) (gate g)) := by
  unfold gate
  rw [send_prod]
  rfl

lemma swap_natural (f : Mat A C) (g : Mat B D) :
    (Mat.comp (gate (.swap C D)) (Mat.prod f g)) = (Mat.comp (Mat.prod g f) (gate (.swap A B))) := by
  apply Mat.ext
  intro i
  ext
  rw [gate_comp_apply, comp_gate_apply, prod_apply, prod_apply, mul_comm]
  rfl

lemma assoc_natural (f : Mat A D) (g : Mat B E) (h : Mat C F) :
    (Mat.comp (gate (.assoc D E F)) (Mat.prod (((Mat.prod f g))) h)) = (Mat.comp (Mat.prod f (Mat.prod g h)) (gate (.assoc A B C))) := by
  apply Mat.ext
  intro i
  ext
  rw [gate_comp_apply, comp_gate_apply, prod_apply, prod_apply, prod_apply, prod_apply,
    mul_assoc]
  rfl

lemma runit_natural (f : Mat A B) :
    (Mat.comp (gate (.runit B)) (Mat.prod f id)) = (Mat.comp f (gate (.runit A))) := by
  apply Mat.ext
  intro i
  ext
  rw [gate_comp_apply, comp_gate_apply, prod_apply, id_val, Matrix.one_apply,
    ite_eq_left (Subsingleton.elim _ _), mul_one]
  rfl

end Mat

namespace Iso

def prod (e : Iso A C) (f : Iso B D) : Iso (A.prod B) (C.prod D) where
  hom := (Mat.prod e.hom f.hom)
  inv := (Mat.prod e.inv f.inv)
  hom_inv := by simp
  inv_hom := by simp

lemma prod_hom (e : Iso A C) (f : Iso B D) : (e.prod f).hom = (Mat.prod e.hom f.hom) := rfl
lemma prod_inv (e : Iso A C) (f : Iso B D) : (e.prod f).inv = (Mat.prod e.inv f.inv) := rfl

end Iso
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPMatBasic

/- C02.Moment.Desk -/
noncomputable section FromC02MomentDesk

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Moment

open Filter
open scoped ENNReal Topology

structure Plate where
  carrier : Type 1
  [order : SemilatticeSup carrier]

  o : carrier

  lift : carrier → ℝ → carrier
  lift_zero (x) : lift x 0 = x
  lift_lift (x) (t u) : lift (lift x t) u = lift x (t + u)
  lift_mono (x) : Monotone (lift x)
  lift_sup (x x' t) : lift (x ⊔ x') t = lift x t ⊔ lift x' t

instance : CoeSort Plate (Type 1) := ⟨Plate.carrier⟩
instance plateOrder (P : Plate) : SemilatticeSup P.carrier := P.order

theorem Plate.mono_lift (X : Plate) (t) : Monotone (fun x => X.lift x t) := by
  intro x x' h
  rw [← sup_eq_right, ← X.lift_sup, sup_eq_right.mpr h]

structure Desk (X Y : Plate) where

  Q : X → Y → ℝ → ℝ≥0∞

namespace Desk

variable {X Y : Plate} (D : Desk X Y)

def rev : Desk Y X := ⟨fun y x => D.Q x y⟩

theorem rev_Q (x y) : D.rev.Q y x = D.Q x y := rfl
@[simp] theorem rev_rev : D.rev.rev = D := rfl

class Laws (D : Desk X Y) : Prop where
  origin {J} (hJ : 0 < J) : D.Q X.o Y.o J = 1
  lift_left {J} (hJ : 0 < J) (x y s) :
    D.Q (X.lift x s) y J = ENNReal.ofReal (Real.exp (s / J)) * D.Q x y J
  lift_right {J} (hJ : 0 < J) (x y s) :
    D.Q x (Y.lift y s) J = ENNReal.ofReal (Real.exp (s / J)) * D.Q x y J
  anti {J J'} (hJ : 0 < J) (hJJ' : J ≤ J') {x y t} :
    D.Q x y J ≤ ENNReal.ofReal (Real.exp (t / J)) →
    D.Q x y J' ≤ ENNReal.ofReal (Real.exp (t / J'))
  half {J} (hJ : 0 < J) (x y) :
    D.Q x y J ≤ max (D.Q x Y.o (J / 2)) (D.Q X.o y (J / 2))
  mono {J} (hJ : 0 < J) {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    D.Q x y J ≤ D.Q x' y' J
  sub_left {J} (hJ : 0 < J) (x x' y) :
    D.Q (x ⊔ x') y J ≤ D.Q x y J + D.Q x' y J
  sub_right {J} (hJ : 0 < J) (x y y') :
    D.Q x (y ⊔ y') J ≤ D.Q x y J + D.Q x y' J
  dim_left {J} (hJ : 0 < J) {x x'} (hx : x ≤ x') (a y) :
    D.Q (x' ⊔ a) y J + D.Q x y J ≤ D.Q (x ⊔ a) y J + D.Q x' y J
  dim_right {J} (hJ : 0 < J) (x) {y y'} (hy : y ≤ y') (b) :
    D.Q x (y' ⊔ b) J + D.Q x y J ≤ D.Q x (y ⊔ b) J + D.Q x y' J
  super {J} (hJ : 0 < J) {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    D.Q x y' J + D.Q x' y J ≤ D.Q x y J + D.Q x' y' J

def R (x : X) (y : Y) (J : ℝ) : ℝ := (D.Q x y J).toReal
def q (x : X) (y : Y) (J : ℝ) : ℝ := J * Real.log (D.R x y J)
def T (x : X) (y : Y) (J : ℝ) : ℝ := J * (D.R x y J - 1)

def v (x : X) : ℝ := limUnder atTop (D.T x Y.o)

def err (x : X) (y : Y) (J : ℝ) : ℝ := J * (D.T x y J - (D.v x + D.rev.v y))

def Fair (x : X) : Prop := ∀ ⦃J⦄, 0 < J → D.Q x Y.o J ≠ ⊤

structure Align (x : X) (y : Y) : Prop where
  left : D.Fair x
  right : D.rev.Fair y
  eq_one ⦃J⦄ : 0 < J → D.Q x y J = 1

structure Good (x : X) : Prop where
  fair : D.Fair x
  lower : ∃ x₀ y, x₀ ≤ x ∧ D.Align x₀ y

structure Gen (x : X) : Prop extends D.Good x where
  bounded : ∃ C : ℝ, ∀ᶠ J in atTop, D.err x Y.o J ≤ C

structure Control (K : ℝ) (x : X) : Prop where
  one : 1 ≤ K
  fair : D.Fair x
  le : D.R x Y.o (1 / 2) ≤ K
  lower : ∃ x₀ y, x₀ ≤ x ∧ D.Align x₀ y ∧ D.R X.o y (1 / 2) ≤ K

theorem R_nonneg (x y J) : 0 ≤ D.R x y J := ENNReal.toReal_nonneg

theorem rev_R (x y) : D.rev.R y x = D.R x y := rfl
theorem rev_q (x y) : D.rev.q y x = D.q x y := rfl
theorem rev_T (x y) : D.rev.T y x = D.T x y := rfl

theorem rev_err (x y) : D.rev.err y x = D.err x y := by
  funext J
  unfold err
  rw [rev_T, rev_rev, add_comm (D.rev.v y)]

variable {D} {x x' : X} {y : Y} {J K : ℝ}

theorem Align.rev (h : D.Align x y) : D.rev.Align y x := ⟨h.right, h.left, h.eq_one⟩
theorem Align.good (h : D.Align x y) : D.Good x := ⟨h.left, x, y, le_rfl, h⟩
theorem Control.good (h : D.Control K x) : D.Good x := by
  obtain ⟨a, b, hax, hp, _⟩ := h.lower
  exact ⟨h.fair, a, b, hax, hp⟩

variable [D.Laws]
instance : D.rev.Laws where
  origin hJ := Laws.origin (D := D) hJ
  lift_left hJ y x s := Laws.lift_right (D := D) hJ x y s
  lift_right hJ y x s := Laws.lift_left (D := D) hJ x y s
  anti hJ h := Laws.anti (D := D) hJ h
  half hJ y x := (Laws.half (D := D) hJ x y).trans_eq (max_comm ..)
  mono hJ _ _ _ _ hy hx := Laws.mono (D := D) hJ hx hy
  sub_left hJ y y' x := Laws.sub_right (D := D) hJ x y y'
  sub_right hJ y x x' := Laws.sub_left (D := D) hJ x x' y
  dim_left hJ _ _ hy b x := Laws.dim_right (D := D) hJ x hy b
  dim_right hJ y _ _ hx a := Laws.dim_left (D := D) hJ hx a y
  super hJ _ _ _ _ hy hx := (add_comm ..).trans_le (Laws.super (D := D) hJ hx hy)

theorem fair_o (D : Desk X Y) [D.Laws] : D.Fair X.o := fun _ hJ =>
  (Laws.origin (D := D) hJ).trans_ne (by simp)

theorem align_o (D : Desk X Y) [D.Laws] : D.Align X.o Y.o :=
  ⟨D.fair_o, D.rev.fair_o, fun _ hJ => Laws.origin hJ⟩

theorem good_o (D : Desk X Y) [D.Laws] : D.Good X.o := D.align_o.good

theorem Fair.finite (hx : D.Fair x) (hy : D.rev.Fair y) (hJ : 0 < J) : D.Q x y J ≠ ⊤ :=
  ((Laws.half hJ x y).trans_lt (max_lt (lt_top_iff_ne_top.mpr (hx (half_pos hJ)))
    (lt_top_iff_ne_top.mpr (hy (half_pos hJ))))).ne

theorem Fair.down (hx : D.Fair x) (h : x' ≤ x) : D.Fair x' :=
  fun _ hJ => ne_top_of_le_ne_top (hx hJ) (Laws.mono hJ h le_rfl)

end Desk
end Conjectures.Bsd.BookModel.Moment

end
end
end FromC02MomentDesk

/- C02.PP.Tile -/
noncomputable section FromC02PPTile

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Layout Moment Filter MeasureTheory
open scoped ENNReal Topology

section

variable {ι : Type*} [Nonempty ι] {A B C D : Rows ι}

def mass (A : Rows ι) : ℝ := (Fintype.card (A (Classical.arbitrary ι)) : ℝ)

theorem mass_pos (A : Rows ι) : 0 < mass A := Nat.cast_pos.mpr Fintype.card_pos

theorem mass_ne (A : Rows ι) : mass A ≠ 0 := (mass_pos A).ne'

@[simp] theorem mass_sum (A B : Rows ι) : mass (A.sum B) = mass A + mass B := by
  simp [mass, Rows.sum]

@[simp] theorem mass_prod (A B : Rows ι) : mass (A.prod B) = mass A * mass B := by
  simp [mass, Rows.prod]

@[simp] theorem mass_unit : mass (Rows.unit ι) = 1 := by
  simp [mass, Rows.unit, Rows.const]

def Bal (A B : Rows ι) : Prop :=
  ∀ i, (Fintype.card (A i) : ℝ) * mass B = (Fintype.card (B i) : ℝ) * mass A

namespace Bal

theorem refl (A : Rows ι) : Bal A A := fun _ => rfl

theorem rfl : Bal A A := refl A

theorem symm (h : Bal A B) : Bal B A := fun i => (h i).symm

theorem trans (h : Bal A B) (k : Bal B C) : Bal A C := by
  intro i
  apply mul_right_cancel₀ (mass_ne B)
  rw [mul_right_comm, h i, mul_right_comm, k i, mul_right_comm]

theorem sum (h : Bal A B) (k : Bal A C) : Bal A (B.sum C) := by
  intro i
  rw [mass_sum, mul_add, h i, k i, ← add_mul]
  simp [Rows.sum]

theorem left (h : Bal A B) : Bal (A.sum B) A := (rfl.sum h).symm

theorem right (h : Bal A B) : Bal (A.sum B) B := (h.symm.sum rfl).symm

theorem prod (h : Bal A B) (k : Bal C D) : Bal (A.prod C) (B.prod D) := by
  intro i
  rw [mass_prod, mass_prod]
  simp only [Rows.prod, Fintype.card_prod, Nat.cast_mul]
  rw [mul_mul_mul_comm, h i, k i, mul_mul_mul_comm]

end Bal
end

structure Tile (ι : Type 1) (τ : Type) where
  plate : Rows ι → Layout τ → Plate
  push {A B L} (f : Mat A B) (x : plate A L) : plate B L
  rel {A L M} (r : Hom L M) (x : plate A L) : plate A M
  ten {A B L M} (x : plate A L) (y : plate B M) : plate (A.prod B) ((Layout.append L M))

  push_id {A L} (x : plate A L) : push .id x = x
  push_comp {A B C L} (f : Mat B C) (g : Mat A B) (x : plate A L) :
    push ((Mat.comp f g)) x = push f (push g x)
  push_lift {A B L} (f : Mat A B) (x : plate A L) (t) :
    push f ((plate A L).lift x t) = (plate B L).lift (push f x) t
  push_sup {A B L} (f : Mat A B) (x y : plate A L) :
    push f (x ⊔ y) = push f x ⊔ push f y
  push_add {A B L} (f g : Mat A B) (x : plate A L) :
    push (f + g) x ≤ push f x ⊔ push g x
  push_scalar {A L} (q : ℚ) (x : plate A L) :
    push (q • Mat.id) x ≤ x
  push_zero {A B L} (x : plate A L) (y : plate B L) : push 0 x ≤ y
  push_o {A B} (f : Mat A B) (L) : push f (plate A L).o ≤ (plate B L).o

  rel_id {A L} (x : plate A L) : rel (.refl L) x = x
  rel_trans {A L M N} (r : Hom L M) (s : Hom M N) (x : plate A L) :
    rel (r.trans s) x = rel s (rel r x)
  rel_lift {A L M} (r : Hom L M) (x : plate A L) (t) :
    rel r ((plate A L).lift x t) = (plate A M).lift (rel r x) t
  rel_sup {A L M} (r : Hom L M) (x y : plate A L) :
    rel r (x ⊔ y) = rel r x ⊔ rel r y
  rel_o (A) {L M} (r : Hom L M) : rel r (plate A L).o = (plate A M).o
  rel_push {A B L M} (r : Hom L M) (f : Mat A B) (x : plate A L) :
    rel r (push f x) = push f (rel r x)

  unit {A L} (x : plate A L) :
    rel (.right L) (push (.gate (.runit A)) (ten x (plate (Rows.unit ι) .empty).o)) = x
  swap {A B L M} (x : plate A L) (y : plate B M) :
    rel (.swap L M) (push (.gate (.swap A B)) (ten x y)) = ten y x
  assoc {A B C L M N} (x : plate A L) (y : plate B M) (z : plate C N) :
    rel (.assoc L M N) (push (.gate (.assoc A B C)) (ten (ten x y) z)) = ten x (ten y z)

  lift_ten {A B L M} (x : plate A L) (y : plate B M) (t) :
    ten ((plate A L).lift x t) y = (plate _ _).lift (ten x y) t
  ten_lift {A B L M} (x : plate A L) (y : plate B M) (t) :
    ten x ((plate B M).lift y t) = (plate _ _).lift (ten x y) t
  sup_ten {A B L M} (x x' : plate A L) (y : plate B M) :
    ten (x ⊔ x') y = ten x y ⊔ ten x' y
  ten_sup {A B L M} (x : plate A L) (y y' : plate B M) :
    ten x (y ⊔ y') = ten x y ⊔ ten x y'
  ten_o (A B L M) : ten (plate A L).o (plate B M).o = (plate _ _).o
  push_ten {A B C D L M} (f : Mat A C) (g : Mat B D) (x : plate A L) (y : plate B M) :
    push ((Mat.prod f g)) (ten x y) = ten (push f x) (push g y)
  rel_ten {A B L M L' M'} (r : Hom L L') (s : Hom M M')
      (x : plate A L) (y : plate B M) :
    rel (r.append s) (ten x y) = ten (rel r x) (rel s y)

variable {ι : Type 1} {τ : Type}

instance : CoeFun (Tile ι τ) (fun _ => Rows ι → Layout τ → Plate) := ⟨Tile.plate⟩

section
variable {A B : Rows ι} {L : Layout τ}

def Tile.sum (X : Tile ι τ) (x : X A L) (y : X B L) : X (A.sum B) L :=
  X.push .inl x ⊔ X.push .inr y

abbrev Tile.lift (X : Tile ι τ) (x : X A L) (t : ℝ) : X A L := (X A L).lift x t

end

abbrev Rank (X : Tile ι τ) := ∀ ⦃A L⦄, X A L → ℝ≥0∞

structure IsRank [Nonempty ι] (X : Tile ι τ) (J : ℝ) (r : Rank X) : Prop where
  mono {A L} {x y : X A L} (h : x ≤ y) : r x ≤ r y
  push {A B L} (h : Bal A B) (f : Mat A B) (x : X A L) :
    r (X.push f x) ≤ r x
  rel {A L M} (g : Hom L M) (x : X A L) :
    r (X.rel g x) = r x
  lift {A L} (x : X A L) (t) :
    r (X.lift x t) = ENNReal.ofReal (Real.exp (t / J)) * r x
  sum {A B L} (h : Bal A B) (x : X A L) (y : X B L) :
    r (X.sum x y) = r x + r y
  triangular {A B L} (h : Bal A B) (x : X A L) (y : X (A.sum B) L) :
    r x + r (X.push .snd y) ≤ r (X.push .inl x ⊔ y)

structure Env (X : Tile ι τ) where
  Q {A L} : X A L → ℝ → ℝ≥0∞
  Gen {A L} : X A L → Prop

namespace Env

variable {X : Tile ι τ} (E : Env X)

def rank [Nonempty ι] (J : ℝ) : Rank X :=
  fun {A} {_} x => ENNReal.ofReal (mass A) * E.Q x J

section
variable {A : Rows ι} {L : Layout τ}

def Fair (x : X A L) : Prop := ∀ ⦃J⦄, 0 < J → E.Q x J ≠ ⊤

def T (x : X A L) (J : ℝ) : ℝ := J * ((E.Q x J).toReal - 1)

def v (x : X A L) : ℝ := limUnder atTop (E.T x)

def rawCall (x y : X A L) (t : ℝ) : ℝ :=
  E.v (x ⊔ X.lift y (-t)) - E.v x

def rawHalf (x y : X A L) : ℝ :=
  ∫ t in Set.Ioi 0, E.rawCall x y t + E.rawCall y x t

end

variable [Nonempty ι]

class Laws (E : Env X) : Prop where
  isRank {J} (hJ : 0 < J) : IsRank X J (E.rank J)
  origin {J} (hJ : 0 < J) (A L) : E.Q (X A L).o J = 1
  prod {A B L M J} {x : X A L} {y : X B M} (hx : E.Fair x) (hy : E.Fair y)
      (hJ : 0 < J) :
    E.Q (X.ten x y) J = E.Q x J * E.Q y J
  anti {A L J J'} {x : X A L} (hx : E.Fair x) (hJ : 0 < J) (hJJ' : J ≤ J') :
    E.T x J' ≤ E.T x J

  gen_o (A L) : E.Gen (X A L).o
  gen_iso {A B L} (f : Iso A B) {x : X A L} (hx : E.Gen x) : E.Gen (X.push f.hom x)
  gen_rel {A L M} (r : Hom L M) {x : X A L} (hx : E.Gen x) : E.Gen (X.rel r x)
  gen_lift {A L} {x : X A L} (hx : E.Gen x) (t) : E.Gen (X.lift x t)
  gen_sum {A B L} (h : Bal A B) {x : X A L} {y : X B L} (hx : E.Gen x) (hy : E.Gen y) :
    E.Gen (X.sum x y)
  gen_ten {A B L M} {x : X A L} {y : X B M} (hx : E.Gen x) (hy : E.Gen y) :
    E.Gen (X.ten x y)

  fair {A L} {x : X A L} (hx : E.Gen x) : E.Fair x
  lim {A L} {x : X A L} (hx : E.Gen x) : Tendsto (E.T x) atTop (𝓝 (E.v x))
  tail {A L} {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    IntegrableOn (E.rawCall x y) (Set.Ioi 0)

def Boost {B M} (z : X B M) : Prop :=
  ∀ ⦃J⦄, 0 < J → ∃ r : Rank X, IsRank X J r ∧
    ∀ ⦃A L⦄ (x : X A L), r (X.ten x z) = E.rank J x

end Env
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPTile

/- C02.PP.Word -/
noncomputable section FromC02PPWord

section
noncomputable section

namespace Conjectures.Bsd.BookModel.PP

variable {ι : Type*} {A B Z : Rows ι}

inductive Word (Free : A.Gate A → Prop) (h : A.Gate A) : A.Gate A → ℕ → Prop
  | free {f} (hf : Free f) : Word Free h f 0
  | letter : Word Free h h 1
  | symm {f k} : Word Free h f k → Word Free h f.symm k
  | trans {f g k l} : Word Free h f k → Word Free h g l → Word Free h (f.trans g) (k + l)

def onSuffix (A : Rows ι) (f : (B.prod Z).Gate (B.prod Z)) :
    ((A.prod B).prod Z).Gate ((A.prod B).prod Z) :=
  let a := Rows.Gate.assoc A B Z
  (a.trans (.prod (.refl _) f)).trans a.symm

def Simulation (Z : Rows ι)
    (Ok : (B.prod Z).Gate (B.prod Z) → Prop)
    (h g : (A.prod B).Gate (A.prod B)) (k : ℕ) : Prop :=
  Word (fun l => ∃ f, Ok f ∧ onSuffix A f = l)
    (h.prod (.refl Z)) (g.prod (.refl Z)) k

theorem Word.mono {F F' : A.Gate A → Prop} {h g : A.Gate A} {k : ℕ}
    (w : Word F h g k) (e : ∀ f, F f → F' f) : Word F' h g k := by
  induction w with
  | free hf => exact .free (e _ hf)
  | letter => exact .letter
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

theorem Simulation.mono {Ok Ok' : (B.prod Z).Gate (B.prod Z) → Prop}
    {h g : (A.prod B).Gate (A.prod B)} {k : ℕ}
    (w : Simulation Z Ok h g k) (e : ∀ f, Ok f → Ok' f) :
    Simulation Z Ok' h g k :=
  Word.mono w fun _ ⟨f,hf,h⟩ => ⟨f,e f hf,h⟩

end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPWord

/- C02.Moment.Match -/
noncomputable section FromC02MomentMatch

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Moment

open Conjectures.Bsd.SeedC03.HeckeWeil.G Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter MeasureTheory
open scoped ENNReal Topology

namespace Desk

variable {X Y : Plate} (D : Desk X Y)

def rawCall (x a : X) (t : ℝ) : ℝ :=
  D.v (x ⊔ X.lift a (-t)) - D.v x

def rawHalf (x a : X) : ℝ :=
  ∫ t in Set.Ioi 0, D.rawCall x a t + D.rawCall a x t

variable {Z : Type 1} [WBT Z]

structure Match (pt : X → Z) : Prop where
  mgf {x y a} (p : D.Align x y) (ha : D.Gen a) {J} (hJ : 0 < J) :
    Integrable (fun t => Real.exp (t / J)) (displ (pt x) (pt a)) ∧
    (∫ t, Real.exp (t / J) ∂(displ (pt x) (pt a))) ≤ D.R a y J
  lower {x y a} (p : D.Align x y) (ha : D.Gen a) {b}
      (hb : b < dist (pt x) (pt a) ^ 2 / 2) :
    ∀ᶠ J in atTop, b < D.err a y J
  upper {x y a} (p : D.Align x y) (ha : D.Gen a) {b}
      (hb : dist (pt x) (pt a) ^ 2 / 2 < b) :
    ∀ᶠ J in atTop, D.err a y J < b + D.err a Y.o J
  exact {x y a b} (p : D.Align x y) (p' : D.Align a b) :
    Tendsto (D.err a y) atTop (𝓝 (dist (pt x) (pt a) ^ 2 / 2))

end Desk

variable {F : Frame} {X Y : F → Plate} {W : Web F}

abbrev Double (X : F → Plate) := ∀ ⦃A : F⦄, X A → X A → X ((Frame.box _ A A))

def cube (D : ∀ A, Desk (X A) (Y A)) (t : Double X) :
    ℕ → ∀ ⦃A : F⦄, X A → X A → ℝ
  | 0, A, x, a => (D A).rawHalf x a
  | n+1, _A, x, a =>
    (cube D t n (t x x) (t a a) + cube D t n (t x a) (t a x)) / 4

def CubeLimit (D : ∀ A, Desk (X A) (Y A)) (t : Double X)
    (pt : ∀ ⦃A : F⦄, X A → W A) : Prop :=
  ∀ ⦃A : F⦄ ⦃x a : X A⦄, (D A).Gen x → (D A).Gen a →
    Tendsto (fun n => cube D t n x a) atTop (𝓝 (dist (pt x) (pt a) ^ 2 / 2))

structure Split (W : Web F) [Lat W] (A B C : F) where
  p : ℝ
  pos : 0 < p
  lt : p < 1
  stack : W B → W C → W A
  proj : W A → W B
  ker : W A → W C
  proj_cont : Continuous proj
  ker_cont : Continuous ker
  stack_zero : stack 0 0 = 0
  stack_len (x y) : len (stack x y) = p * len x + (1-p) * len y
  stack_shift (x y s) : stack (shift x s) (shift y s) = shift (stack x y) s
  stack_inf (x x' y y') : stack (x ⊓ x') (y ⊓ y') = stack x y ⊓ stack x' y'
  join {a b} {z : W A} (h : InCap a b z) :
    z ⊔ stack (anchor a) (anchor b) = stack (proj z) (anchor b)
  meet {a b} {z : W A} (h : InCap a b z) :
    z ⊓ stack (anchor a) (anchor b) = stack (anchor a) (ker z)
  mix (x x' y y') {E} (u v : W E) :
    dist ((Web.ten _ u (stack x y))) ((Web.ten _ v (stack x' y'))) ^ 2 =
    p * dist ((Web.ten _ u x)) ((Web.ten _ v x')) ^ 2 + (1-p) * dist ((Web.ten _ u y)) ((Web.ten _ v y')) ^ 2

variable (D : ∀ A, Desk (X A) (Y A))

def Axis [Lat W] (pt : ∀ ⦃A : F⦄, X A → W A)
    {A B C} (s : Split W A B C) : Prop :=
  ∀ t : ℝ, ∃ x y, (D A).Align x y ∧ pt x = s.stack (anchor t) 0

def Spanning [Lat W] (pt : ∀ ⦃A : F⦄, X A → W A) : Prop :=
  ∀ P : ∀ A : F, W A → Prop,
    (∀ A, IsClosed {z | P A z}) →
    (∀ ⦃A⦄ ⦃x : X A⦄, (D A).Gen x → P A (pt x)) →
    (∀ ⦃A B C⦄ (s : Split W A B C), Axis D pt s →
      ∀ ⦃x : X A⦄, (D A).Gen x → P B (s.proj (pt x))) →
    (∀ ⦃A B C⦄ (s : Split W A B C) (z : W A),
      P A z → P B (s.proj z) → P C (s.ker z)) →
    ∀ A z, P A z

structure Auxiliary (t : Double X) (d : ∀ ⦃A : F⦄, X A → X A → ℝ) : Prop where
  nonneg {A} {x a : X A} (hx : (D A).Gen x) (ha : (D A).Gen a) : 0 ≤ d x a
  quad {A} {x a : X A} (hx : (D A).Gen x) (ha : (D A).Gen a) :
    d (t x x) (t a a) ^ 2 + d (t x a) (t a x) ^ 2 ≤ 4 * d x a ^ 2
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃A⦄ ⦃x a : X A⦄, (D A).Gen x → (D A).Gen a →
    (D A).rawHalf x a ≤ (d x a + K) ^ 2 / 2

structure Suitable [Lat W] (t : Double X) (pt : ∀ ⦃A : F⦄, X A → W A) : Prop where
  double {A} {x a : X A} (hx : (D A).Gen x) (ha : (D A).Gen a) :
    (D ((Frame.box _ A A))).Gen (t x a)
  origin (A) : pt (X A).o = 0
  ten {A} {x a : X A} (hx : (D A).Gen x) (ha : (D A).Gen a) :
    pt (t x a) = (Web.ten _ (pt x) (pt a))
  length {A} {x : X A} (hx : (D A).Gen x) : len (pt x) = (D A).v x
  gap {A} {x a : X A} (hx : (D A).Gen x) (ha : (D A).Gen a) (s : ℝ) :
    call (pt x) (pt a) s ≤ (D A).rawCall x a s
  spanning : Spanning D pt
  approx {A} {x a : X A} (hx : (D A).Gen x) (ha : (D A).Gen a)
      {r : ℝ} (hr : dist (pt x) (pt a) ^ 2 / 2 < r) :
    ∃ d, Auxiliary D t d ∧ d x a ^ 2 / 2 < r

def Squares (t : Double X) (u : Double Y) : Prop :=
  ∀ ⦃A⦄ ⦃x a : X A⦄ ⦃y b : Y A⦄,
    (D A).Gen x → (D A).Gen a → (D A).rev.Gen y → (D A).rev.Gen b →
    ∀ ⦃J⦄, 0 < J →
      (D ((Frame.box _ A A))).Q (t x a) (u y b) J = (D A).Q x y J * (D A).Q a b J

def Goal : Prop :=
  ∀ {F : Frame} {X Y : F → Plate} {W V : Web F}
    [Lat W] [AllTight W] [Lat V] [AllTight V]
    {D : ∀ A, Desk (X A) (Y A)} [∀ A, (D A).Laws]
    {t : Double X} {u : Double Y}
    {pt : ∀ ⦃A : F⦄, X A → W A} {py : ∀ ⦃A : F⦄, Y A → V A},
    Suitable D t pt → Suitable (fun A => (D A).rev) u py → Squares D t u →
      TrivialCenter W ∧ (∀ A, (D A).Match (@pt A)) ∧ CubeLimit D t pt

end Conjectures.Bsd.BookModel.Moment

end
end
end FromC02MomentMatch
