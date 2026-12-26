import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.RowSpace

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Moment.Stack -/
noncomputable section FromC02MomentStack

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Conjectures.Bsd.SeedC03.HeckeWeil.G

theorem slots_induction {P : Slots → Prop}
    (base : ∀ I : Slots, (Unit ≃ I) → P I)
    (step : ∀ I J : Slots, (J ⊕ Unit ≃ I) → P J → P I)
    (I : Slots) : P I := by
  induction h : Fintype.card I generalizing I with
  | zero => exact (Fintype.card_pos (α := I) |>.ne' <| h).elim
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact base I (Fintype.equivOfCardEq (by simp [h]))
    have : NeZero n := ⟨hn⟩
    let J : Slots := .of (Fin n)
    have hJ : Fintype.card J = n := Fintype.card_fin _
    exact step I J (Fintype.equivOfCardEq (by simp [hJ, h])) (ih J hJ)

section
variable {M : Type*} [AddCommMonoid M] (I J : Slots)

lemma slots_base (e : Unit ≃ I) (f : I → M) : ∑ i, f i = f (e ()) := by
  rw [← e.sum_comp]
  simp

lemma slots_step (e : J ⊕ Unit ≃ I) (f : I → M) :
    ∑ i, f i = (∑ j, f (e (.inl j))) + f (e (.inr ())) := by
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp
end

variable {ι : Type 1} {τ : Type} (I J : Slots) (A : Rows ι)

lemma mass_array [Nonempty ι] :
    mass (arrayRows I A) = Fintype.card I * mass A := by
  rw [mass_prod]
  rfl

lemma bal_array [Nonempty ι] : Bal (arrayRows I A) A := by
  intro i
  rw [mass_array]
  change (Fintype.card (I × A i) : ℝ) * _ = _
  rw [Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card I : ℝ) _, mul_assoc]

def arrayBase (e : Unit ≃ I) : A.Gate (arrayRows I A) :=
  fun _ => (Equiv.punitProd _).symm.trans (e.prodCongr (.refl _))

def arrayStep (e : J ⊕ Unit ≃ I) :
    ((arrayRows J A).sum A).Gate (arrayRows I A) :=
  fun _ =>
    (Equiv.sumCongr (.refl _) (Equiv.punitProd _).symm).trans <|
    (Equiv.sumProdDistrib _ _ _).symm.trans <| e.prodCongr (.refl _)

lemma gate_arrayBase (e : Unit ≃ I) :
    Mat.gate (arrayBase I A e) = Mat.slot I (e ()) := rfl

lemma gate_arrayStep_inl (e : J ⊕ Unit ≃ I) (j : J) :
    (Mat.comp (((Mat.comp (Mat.gate (arrayStep I J A e)) .inl))) (Mat.slot J j)) = Mat.slot I (e (.inl j)) := by
  apply Mat.ext; intro i; ext b a
  rw [Mat.slot, Mat.comp_send_apply, Mat.inl, Mat.comp_send_apply]
  classical
  rw [Mat.gate, Mat.slot, Mat.send_apply, Mat.send_apply]
  rfl

lemma gate_arrayStep_inr (e : J ⊕ Unit ≃ I) :
    (Mat.comp (Mat.gate (arrayStep I J A e)) .inr) = Mat.slot I (e (.inr ())) := by
  apply Mat.ext; intro i; ext b a
  rw [Mat.inr, Mat.comp_send_apply]
  classical
  rw [Mat.gate, Mat.slot, Mat.send_apply, Mat.send_apply]
  rfl

namespace Tile

variable {A} (X : Tile ι τ) {L : Layout τ} (x : I → X A L)

lemma stack_le {z} :
    X.stack I x ≤ z ↔ ∀ i, X.push (.slot I i) (x i) ≤ z := by
  simp [stack, Finset.sup'_le_iff]

lemma push_stack {B} (f : Mat (arrayRows I A) B) :
    X.push f (X.stack I x) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => X.push ((Mat.comp f (.slot I i))) (x i)) := by
  simp_rw [stack, X.push_comp]
  exact Finset.apply_sup'_eq_sup'_comp _ _ (X.push_sup f)

lemma push_stack_le {B} (f : Mat (arrayRows I A) B) {z} :
    X.push f (X.stack I x) ≤ z ↔ ∀ i, X.push ((Mat.comp f (.slot I i))) (x i) ≤ z := by
  simp [push_stack, Finset.sup'_le_iff]

lemma stack_base (e : Unit ≃ I) :
    X.stack I x = X.push (.gate (arrayBase I A e)) (x (e ())) := by
  apply eq_of_forall_ge_iff
  intro z
  rw [stack_le, ← e.forall_congr_right, gate_arrayBase]
  exact ⟨fun h => h (), fun h _ => h⟩

lemma stack_step (e : J ⊕ Unit ≃ I) :
    X.stack I x =
      X.push (.gate (arrayStep I J A e))
        (X.sum (X.stack J fun j => x (e (.inl j))) (x (e (.inr ())))) := by
  apply eq_of_forall_ge_iff
  intro z
  rw [stack_le, push_sum, sup_le_iff, push_stack_le, ← e.forall_congr_right]
  simp only [gate_arrayStep_inl, gate_arrayStep_inr, Sum.forall]
  exact and_congr_right fun _ => ⟨fun h => h (), fun h _ => h⟩

lemma stack_mono : Monotone (X.stack I (A := A) (L := L)) := by
  intro x y h
  rw [stack_le]
  intro i
  exact (X.push_mono _ (h i)).trans ((X.stack_le I y).mp le_rfl i)

lemma stack_sup (y : I → X A L) :
    X.stack I (fun i => x i ⊔ y i) = X.stack I x ⊔ X.stack I y := by
  apply eq_of_forall_ge_iff
  intro z
  simp only [stack_le, sup_le_iff, push_sup, forall_and]

lemma stack_lift (t : ℝ) :
    X.stack I (fun i => (X A L).lift (x i) t) = (X _ _).lift (X.stack I x) t := by
  simp_rw [stack, X.push_lift]
  exact (Finset.apply_sup'_eq_sup'_comp _ (fun z => (X _ _).lift z t)
    (fun u v => (X _ _).lift_sup u v t)).symm

lemma stack_rel {M} (r : Layout.Hom L M) :
    X.stack I (fun i => X.rel r (x i)) = X.rel r (X.stack I x) := by
  simp_rw [stack, ← X.rel_push]
  exact (Finset.apply_sup'_eq_sup'_comp _ _ (X.rel_sup r)).symm

private lemma gate_o {B} (g : A.Gate B) :
    X.push (.gate g) (X A L).o = (X B L).o :=
  X.push_o_eq _ _ (Iso.gate g).hom_inv _

lemma stack_o (A : Rows ι) (L : Layout τ) :
    X.stack I (fun _ => (X A L).o) = (X _ _).o := by
  induction I using slots_induction with
  | base I e => rw [X.stack_base I _ e, gate_o]
  | step I J e ih => rw [X.stack_step I J _ e, ih, X.sum_o, gate_o]

end Tile

variable {A} [Nonempty ι] {L : Layout τ} {X : Tile ι τ}

lemma Env.gen_stack (E : Env X) [E.Laws] (x : I → X A L) (hx : ∀ i, E.Gen (x i)) :
    E.Gen (X.stack I x) := by
  induction I using slots_induction with
  | base I e =>
    rw [X.stack_base I _ e]
    exact (hx _).gate _
  | step I J e ih =>
    rw [X.stack_step I J _ e]
    exact ((ih _ (fun _ => hx _)).sum (hx _) (bal_array J A)).gate _

private lemma IsRank.gate_eq {r : Rank X} {t : ℝ} (hr : IsRank X t r)
    {B} (g : A.Gate B) (x : X A L) :
    r (X.push (.gate g) x) = r x :=
  hr.iso (.gate g) x

lemma IsRank.stack {r : Rank X} {t : ℝ} (hr : IsRank X t r) (x : I → X A L) :
    r (X.stack I x) = ∑ i, r (x i) := by
  induction I using slots_induction with
  | base I e =>
    rw [X.stack_base I _ e, hr.gate_eq, slots_base I e]
  | step I J e ih =>
    rw [slots_step I J e, X.stack_step I J _ e, hr.gate_eq, hr.sum (bal_array J A), ih]

end Conjectures.Bsd.BookModel.PP

end
end
end FromC02MomentStack

/- C02.PP.Copies -/
noncomputable section FromC02PPCopies

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Conjectures.Bsd.SeedC03.HeckeWeil.G Layout

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C Z : Rows ι} {L M N : Layout τ}
variable (I J : Slots)

def permGate (A : Rows ι) (e : I ≃ J) : (arrayRows I A).Gate (arrayRows J A) :=
  fun _ => e.prodCongr (.refl _)

abbrev fuseGate (A : Rows ι) :
    (arrayRows I (arrayRows J A)).Gate (arrayRows (I.prod J) A) :=
  (.symm (.assoc _ _ _) : Rows.Gate _ (((Rows.copy ι I).prod (Rows.copy ι J)).prod A))

abbrev assocGate (A B : Rows ι) :
    ((arrayRows I A).prod B).Gate (arrayRows I (A.prod B)) :=
  .assoc _ _ _

namespace Mat

def take (j : I) : Mat (arrayRows I A) A := (slot I j).tr

lemma take_comp_apply (j : I) (f : Mat Z (arrayRows I A)) (i a z) :
    ((Mat.comp (take I j) f)) i a z = f i (j,a) z :=
  tr_send_comp_apply (C := A) _ f i a z

lemma ext_take {f g : Mat Z (arrayRows I A)} (h : ∀ j, (Mat.comp (take I j) f) = (Mat.comp (take I j) g)) :
    f = g := by
  apply Mat.ext; intro _; ext ⟨j,a⟩
  rw [← take_comp_apply, h, take_comp_apply]

lemma take_slot (j k : I) [DecidableEq I] :
    (Mat.comp (take I j) (slot (A := A) I k)) = if j = k then id else 0 := by
  classical
  apply Mat.ext; intro i; ext a b
  rw [take_comp_apply, slot, send_apply]
  by_cases h : j = k <;> simp [h, Matrix.one_apply]

lemma take_slot_comp (j k : I) [DecidableEq I] (f : Mat Z A) :
    (Mat.comp (take I j) (Mat.comp (slot I k) f)) = if j = k then f else 0 := by
  rw [← assoc, take_slot]
  split <;> simp

def coords : Mat Z (arrayRows I A) ≃ₗ[ℚ] (I → Mat Z A) where
  toFun f j := (Mat.comp (take I j) f)
  map_add' _ _ := funext fun _ => comp_add ..
  map_smul' _ _ := funext fun _ => comp_smul ..
  invFun x := ∑ j, (Mat.comp (slot I j) (x j))
  left_inv f := by
    classical
    exact ext_take I fun j => by simp [comp_sum, take_slot_comp]
  right_inv x := by
    classical
    funext j
    simp [comp_sum, take_slot_comp]

lemma decompose (f : Mat Z (arrayRows I A)) :
    ∑ j, (Mat.comp (slot I j) (Mat.comp (take I j) f)) = f :=
  (coords I).symm_apply_apply f

lemma take_ctrl (g : I → A.Gate B) (f : Mat Z (arrayRows I A)) (j : I) :
    (Mat.comp (take I j) (Mat.comp (gate (.ctrl I g)) f)) = (Mat.comp (gate (g j)) (Mat.comp (take I j) f)) := by
  apply Mat.ext; intro i; ext
  rw [take_comp_apply, gate_comp_apply, gate_comp_apply, take_comp_apply]
  rfl

lemma take_perm (e : I ≃ J) (f : Mat Z (arrayRows I A)) (k : J) :
    (Mat.comp (take J k) (Mat.comp (gate (permGate I J A e)) f)) = (Mat.comp (take I (e.symm k)) f) := by
  apply Mat.ext; intro i; ext
  rw [take_comp_apply, gate_comp_apply, take_comp_apply]
  rfl

lemma take_fuse (f : Mat Z (arrayRows I (arrayRows J A))) (jk) :
    (Mat.comp (take (I.prod J) jk) (Mat.comp (gate (fuseGate I J A)) f)) =
      (Mat.comp (take J jk.2) (Mat.comp (take I jk.1) f)) := by
  apply Mat.ext; intro i; ext
  rw [take_comp_apply, gate_comp_apply, take_comp_apply, take_comp_apply]
  rfl

lemma assoc_slot (j : I) :
    (Mat.comp (gate (assocGate I A B)) (Mat.prod (slot I j) id)) = slot I j := by
  rw [slot, id, send_prod]
  apply Mat.ext; intro i; ext
  rw [comp_send_apply]
  rfl

lemma take_assoc (j : I) :
    (Mat.comp (take I j) (gate (assocGate I A B))) = (Mat.prod (take I j) id) := by
  let e := Iso.gate (assocGate I A B)
  rw [take, ← assoc_slot I, tr_comp, tr_prod, tr_id, tr_gate, assoc]
  change (Mat.comp _ (Mat.comp e.inv e.hom)) = _
  rw [e.inv_hom, comp_id]
  rfl

end Mat

lemma coeff_eq [DecidableEq I] (g : I.GLQ) :
    coeff I g = LinearMap.toMatrix' g.toLinearMap := by
  ext
  rw [coeff_apply, LinearMap.toMatrix'_apply]
  rfl

lemma coeff_extend [DecidableEq J] (g : I.GLQ) (p q : I.prod J) :
    coeff (I.prod J) (extendGL I J g) p q =
      if p.2 = q.2 then coeff I g p.1 q.1 else 0 := by
  classical
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  rw [coeff_apply, extendGL_apply, coeff_apply]
  by_cases h : j = l
  · rw [ite_eq_left h]
    apply congrArg (fun x => g x i)
    ext
    simp [Pi.single_apply, h]
  · rw [ite_eq_right h]
    rw [show (fun a : I => (Pi.single (k, l) 1 : I.prod J → ℚ) (a, j)) = 0 by
      ext; simp [h]]
    rw [map_zero]
    rfl

namespace Mat

lemma mix_id : mix I (A := A) (.refl ..) = id := by
  classical
  have h : const ι (coeff I (.refl ..)) = id := by
    apply ext
    intro
    rw [const_val, coeff_eq, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id, id_val]
  rw [mix, h, id_prod_id]

lemma mix_trans (g h : I.GLQ) :
    mix I (A := A) (g.trans h) = (Mat.comp (mix I h) (mix I g)) := by
  classical
  have c : const ι (coeff I (g.trans h)) = (Mat.comp (const ι (coeff I h)) (const ι (coeff I g))) := by
    apply ext
    intro
    simp only [comp_val, const_val, coeff_eq, ← LinearMap.toMatrix'_comp]
    rfl
  rw [mix, mix, mix, c, prod_comp_prod, id_comp]

lemma mix_gate (g : I.GLQ) (f : A.Gate B) :
    (Mat.comp (mix I g) (gate ((Rows.Gate.refl (Rows.copy ι I)).prod f))) =
      (Mat.comp (gate ((Rows.Gate.refl (Rows.copy ι I)).prod f)) (mix I g)) := by
  simp [mix, gate_prod]

lemma mix_assoc (g : I.GLQ) :
    (Mat.comp (mix I g) (gate (assocGate I A B))) =
      (Mat.comp (gate (assocGate I A B)) (Mat.prod (mix I g) id)) := by
  rw [mix, mix, assocGate, assoc_natural, id_prod_id]

lemma mix_apply (g : I.GLQ) (i : ι) [DecidableEq (A i)] (p q : (arrayRows I A) i) :
    mix I (A := A) g i p q = if p.2 = q.2 then coeff I g p.1 q.1 else 0 := by
  simp [mix, prod_apply, Matrix.one_apply]

lemma fuse_mix (g : I.GLQ) :
    (Mat.comp (gate (fuseGate I J A)) (mix I g)) =
      (Mat.comp (mix (I.prod J) (extendGL I J g)) (gate (fuseGate I J A))) := by
  classical
  apply Mat.ext; intro i; ext ⟨⟨p,q⟩,a⟩ ⟨r,s,b⟩
  rw [gate_comp_apply, comp_gate_apply, mix_apply, mix_apply, coeff_extend]
  change (if (q,a) = (s,b) then coeff I g p r else 0) =
    if a = b then (if q = s then coeff I g p r else 0) else 0
  by_cases h : a = b <;> simp [h]

lemma sum_apply {K : Type*} (s : Finset K) (f : K → Mat Z A) (i a z) :
    (∑ k ∈ s, f k) i a z = ∑ k ∈ s, f k i a z :=
  map_sum ({ toFun := (fun g : Mat Z A => g i a z), map_add' := fun _ _ => rfl, map_zero' := rfl } :
    Mat Z A →+ ℚ) f _

lemma take_mix (g : I.GLQ) (f : Mat Z (arrayRows I A)) (j : I) :
    (Mat.comp (take I j) (Mat.comp (mix I g) f)) = ∑ k, coeff I g j k • ((Mat.comp (take I k) f)) := by
  classical
  apply Mat.ext; intro i; ext a z
  rw [take_comp_apply, comp_val, Matrix.mul_apply, Fintype.sum_prod_type, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_val, Matrix.smul_apply, take_comp_apply]
  simp [mix_apply]

end Mat

def Iso.mix (g : I.GLQ) : Iso (arrayRows I A) (arrayRows I A) where
  hom := Mat.mix I g
  inv := Mat.mix I g.symm
  inv_hom := by rw [← Mat.mix_trans, LinearEquiv.self_trans_symm, Mat.mix_id]
  hom_inv := by rw [← Mat.mix_trans, LinearEquiv.symm_trans_self, Mat.mix_id]

end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPCopies

/- C02.PP.Stacks -/
noncomputable section FromC02PPStacks

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Conjectures.Bsd.SeedC03.HeckeWeil.G Layout

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C Z : Rows ι} {L M N : Layout τ}
variable (I J : Slots)

namespace Form
open Mat

def stack (P : I → Form X A L) : Form X (arrayRows I A) L where
  eval m :=
    { add_mem' := by intro a b ha hb j; rw [comp_add]; exact Submodule.add_mem _ (ha j) (hb j)
      carrier := {a | ∀ j, (Mat.comp (take I j) a) ∈ P j m}
      zero_mem' := by intro j; simp
      smul_mem' := by intro c a ha j; rw [comp_smul]; exact Submodule.smul_mem _ c (ha j) }
  nat := by
    intro _ _ m n u h a ha j
    rw [← assoc]
    exact (P j).nat h (ha j)

lemma mem_stack {P : I → Form X A L} {m : Model X L Z} {a} :
    a ∈ stack I P m ↔ ∀ j, (Mat.comp (take I j) a) ∈ P j m := Iff.rfl

variable (P : I → Form X A L)

lemma slot_stack (j : I) : P j ≤ pre (slot I j) (stack I P) := by
  classical
  intro _ m a ha
  rw [mem_pre, mem_stack]
  intro k
  rw [take_slot_comp]
  split
  · subst k; exact ha
  · exact Submodule.zero_mem _

lemma stack_le {Q} :
    stack I P ≤ Q ↔ ∀ j, im (slot I j) (P j) ≤ Q := by
  constructor
  · exact fun h j => (im_le.mpr (slot_stack I P j)).trans h
  · intro h _ m a ha
    rw [← decompose I a]
    exact Submodule.sum_mem _ (fun j _ => im_le.mp (h j) m (ha j))

lemma im_stack_le (f : Mat (arrayRows I A) B) {R} :
    im f (stack I P) ≤ R ↔ ∀ j, im ((Mat.comp f (slot I j))) (P j) ≤ R := by
  rw [im_le, stack_le]
  exact forall_congr' fun j => by rw [im_comp, ← im_le]

lemma stack_base (e : Unit ≃ I) :
    stack I P = im (gate (arrayBase I A e)) (P (e ())) := by
  refine eq_of_forall_ge_iff fun R => ?_
  rw [stack_le, gate_arrayBase, ← e.forall_congr_right]
  exact ⟨fun h => h (), fun h _ => h⟩

lemma stack_step (e : J ⊕ Unit ≃ I) :
    stack I P = im (gate (arrayStep I J A e))
      (sum (stack J (fun j => P (e (.inl j)))) (P (e (.inr ())))) := by
  refine eq_of_forall_ge_iff fun R => ?_
  rw [stack_le, ← e.forall_congr_right, sum_eq_sup, im_sup, sup_le_iff,
    ← im_comp, ← im_comp, im_stack_le]
  simp only [gate_arrayStep_inl, gate_arrayStep_inr, Sum.forall]
  exact and_congr_right fun _ => ⟨fun h => h (), fun h _ => h⟩

lemma stack_inf (Q : I → Form X A L) :
    stack I (fun j => P j ⊓ Q j) = stack I P ⊓ stack I Q :=
  ext_mem fun _ _ => forall_and

lemma stack_sup (Q : I → Form X A L) :
    stack I (fun j => P j ⊔ Q j) = stack I P ⊔ stack I Q := by
  refine eq_of_forall_ge_iff fun R => ?_
  simp only [stack_le, im_sup, sup_le_iff, forall_and]

lemma stack_atom (x : I → X A L) :
    stack I (fun j => atom (x j)) = atom (X.stack I x) := by
  induction I using slots_induction with
  | base I e =>
    rw [stack_base I _ e, X.stack_base I _ e]
    exact im_iso_atom (.gate _) _
  | step I J e ih =>
    rw [stack_step I J _ e, ih, sum_atom, X.stack_step I J _ e]
    exact im_iso_atom (.gate _) _

lemma gate_eq (g : A.Gate B) {p : Form X A L} {q : Form X B L}
    (h : ∀ {Z} (m : Model X L Z) a, a ∈ p m ↔ (Mat.comp (gate g) a) ∈ q m) :
    im (gate g) p = q := by
  refine ext_mem fun m b => ?_
  let e := Iso.gate g
  rw [← e.hom_inv_assoc b]
  exact (im_iso_mem e).trans (h m _)

lemma ctrl_stack (g : I → A.Gate B) :
    im (gate (.ctrl I g)) (stack I P) =
      stack I (fun j => im (gate (g j)) (P j)) := by
  refine gate_eq _ fun m a => ?_
  simp only [mem_stack, take_ctrl]
  exact forall_congr' fun j => (im_iso_mem (.gate (g j))).symm

lemma perm_stack (e : I ≃ J) :
    im (gate (permGate I J A e)) (stack I P) =
      stack J (fun k => P (e.symm k)) := by
  refine gate_eq _ fun m a => ?_
  simp only [mem_stack, take_perm]
  rw [← e.symm.forall_congr_right]

lemma fuse_stack (P : I → J → Form X A L) :
    im (gate (fuseGate I J A)) (stack I (fun i => stack J (P i))) =
      stack (I.prod J) (fun p => P p.1 p.2) := by
  refine gate_eq _ fun m a => ?_
  simp only [mem_stack, take_fuse]
  exact ⟨fun h _ => h .., fun h i j => h (i,j)⟩

lemma stack_ten (Q : Form X B M) :
    im (gate (assocGate I A B)) (ten (stack I P) Q) =
      stack I (fun j => ten (P j) Q) := by
  apply le_antisymm
  · rw [im_le]
    intro _ m a ha
    rw [mem_pre, mem_stack]
    intro j
    rw [← assoc, take_assoc]
    exact ten_map (P := stack I P) (take I j) .id (fun _ _ _ hb => hb j) (by rw [pre_id]) m ha
  · rw [stack_le]
    intro j
    rw [← assoc_slot I, im_comp]
    exact im_mono _ (im_le.mpr (ten_map _ _ (slot_stack I P j) (by rw [pre_id])))

lemma mix_stack_const (g : I.GLQ) (P : Form X A L) :
    im (mix I g) (stack I (fun _ => P)) = stack I (fun _ => P) := by
  let S := stack I (fun _ => P)
  have h (g : I.GLQ) : S ≤ pre (mix I g) S := by
    intro _ m a ha j
    rw [post_apply, take_mix]
    exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (ha k))
  exact le_antisymm (im_le.mpr (h g))
    ((h g.symm).trans_eq (im_iso_eq_pre (.mix I g) S).symm)

end Form

namespace Obj

variable [Nonempty ι] {E : Env X} [E.Laws]

lemma vStack (P : I → Obj E A L) :
    Valid E.topic (Form.stack I (fun j => (P j).val)) := by
  induction I using slots_induction with
  | base I e =>
    rw [Form.stack_base I _ e]
    exact (P _).valid.iso (.gate _)
  | step I J e ih =>
    rw [Form.stack_step I J _ e]
    exact ((ih _).sum (P _).valid E.kit (bal_array J A)).iso (.gate _)

def stack (P : I → Obj E A L) : Obj E (arrayRows I A) L :=
  ⟨_, vStack I P⟩

variable (P : I → Obj E A L)

@[simp] lemma stack_val : (stack I P).val = Form.stack I (fun j => (P j).val) := rfl

lemma stack_base (e : Unit ≃ I) :
    stack I P = gate (arrayBase I A e) (.refl _) (P (e ())) :=
  ext (by simp [Form.stack_base I _ e, Form.rel_id])

lemma stack_step (e : J ⊕ Unit ≃ I) :
    stack I P = gate (arrayStep I J A e) (.refl _)
      (sum (bal_array J A) (stack J (fun j => P (e (.inl j)))) (P (e (.inr ())))) :=
  ext (by simp [Form.stack_step I J _ e, Form.rel_id])

lemma stack_atom (x : I → X A L) (hx : ∀ j, E.Gen (x j)) :
    stack I (fun j => atom (hx j)) = atom (E.gen_stack I x hx) :=
  ext (Form.stack_atom ..)

lemma stack_zero : stack I (fun _ => (0 : Obj E A L)) = 0 :=
  ext (by simp [Form.stack_atom, X.stack_o])

lemma stack_inf (Q : I → Obj E A L) :
    stack I (fun j => P j ⊓ Q j) = stack I P ⊓ stack I Q :=
  ext (Form.stack_inf ..)

lemma stack_sup (Q : I → Obj E A L) :
    stack I (fun j => P j ⊔ Q j) = stack I P ⊔ stack I Q :=
  ext (Form.stack_sup ..)

lemma stack_lift (t) :
    stack I (fun j => lift (P j) t) = lift (stack I P) t := rfl

lemma ctrl_stack (g : I → A.Gate B) (r : L.Hom M) :
    gate (.ctrl I g) r (stack I P) = stack I (fun j => gate (g j) r (P j)) :=
  ext (congrArg (Form.rel r) (Form.ctrl_stack ..))

lemma perm_stack (e : I ≃ J) :
    gate (permGate I J A e) (.refl _) (stack I P) =
      stack J (fun k => P (e.symm k)) :=
  ext (by simp [Form.rel_id, Form.perm_stack])

lemma fuse_stack (P : I → J → Obj E A L) :
    gate (fuseGate I J A) (.refl _) (stack I (fun i => stack J (P i))) =
      stack (I.prod J) (fun p => P p.1 p.2) :=
  ext (by simp [Form.rel_id, Form.fuse_stack])

lemma stack_ten (Q : Obj E B M) :
    gate (assocGate I A B) (.refl _) (ten (stack I P) Q) =
      stack I (fun j => ten (P j) Q) :=
  ext (by simp [Form.rel_id, Form.stack_ten])

lemma mix_stack_const (g : I.GLQ) (P : Obj E A L) :
    move (.mix I g) (.refl _) (stack I (fun _ => P)) = stack I (fun _ => P) := by
  rw [move_refl_right]
  exact ext (Form.mix_stack_const ..)

lemma stack_const (P : Obj E A L) :
    stack I (fun _ => P) = gate (.refl _) (.left L) (ten 0 P) := by
  conv_lhs => rw [← left_unit P]
  rw [← ctrl_stack, ← stack_ten, stack_zero, ← gate_trans]
  let c := Rows.copy ι I
  have e := gate_prod (.runit c) (.refl _) (.refl _) (.refl _)
    (0 : Obj E _ .empty) P
  rw [gate_id, show gate _ _ (0 : Obj E _ .empty) = _ from move_zero ..] at e
  rw [← e, ← gate_trans]
  rw [show (Hom.refl empty).append (Hom.refl L) = .refl _ by apply Hom.ext; intro i; cases i <;> rfl]
  rfl

end Obj
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPStacks

/- C02.PP.Arrays -/
noncomputable section FromC02PPArrays

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

namespace Target
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Conjectures.Bsd.SeedC03.HeckeWeil.G Layout

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C Z : Rows ι} {L M N : Layout τ}
variable (I J : Slots)
variable {E : Env X} [E.Laws]

lemma act_dist (g : A.Gate B) (r : L.Hom M) (x y : Space E A L) :
    dist (act g r x) (act g r y) = dist x y := motion_dist ..

lemma put_stack_aux (P Q : I → Obj E A L) :
    mass (arrayRows I A) * dist (put (Obj.stack I P)) (put (Obj.stack I Q)) ^ 2 =
      ∑ j, mass A * dist (put (P j)) (put (Q j)) ^ 2 := by
  induction I using slots_induction with
  | base I e =>
    rw [Obj.stack_base I _ e, Obj.stack_base I _ e, ← act_put, ← act_put,
      act_dist, slots_base I e, ← (Iso.gate (arrayBase I A e)).mass_eq]
  | step I J e ih =>
    rw [Obj.stack_step I J _ e, Obj.stack_step I J _ e, ← act_put, ← act_put,
      act_dist, slots_step I J e, ← (Iso.gate (arrayStep I J A e)).mass_eq,
      ← plus_put, ← plus_put, plus_dist, ih]

lemma put_stack_dist (P Q : I → Obj E A L) :
    Fintype.card I * dist (put (Obj.stack I P)) (put (Obj.stack I Q)) ^ 2 =
      ∑ j, dist (put (P j)) (put (Q j)) ^ 2 := by
  apply mul_left_cancel₀ (mass_ne A)
  rw [← mul_assoc, mul_comm (mass A), ← mass_array, put_stack_aux, ← Finset.mul_sum]

lemma denseArray : DenseRange (fun P : I → Obj E A L => fun j => put (P j)) :=
  DenseRange.piMap (f := fun _ => put) (fun _ => densePut)

def arrayFill : Fill (fun P : I → Obj E A L => fun j => put (P j))
    (fun P => put (Obj.stack I P)) :=
  fillSq (denseArray I) _ (Fintype.card I) (Fintype.card I)
    (Nat.cast_pos.mpr Fintype.card_pos) (by positivity) fun P Q => by
      rw [put_stack_dist, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist (fun j => put (P j)) (fun j => put (Q j)) j) _

def array : (I → Space E A L) → Space E (arrayRows I A) L :=
  (arrayFill I).val

lemma array_put (P : I → Obj E A L) :
    array I (fun j => put (P j)) = put (Obj.stack I P) :=
  (arrayFill I).map _

lemma continuous_array : Continuous (array I (E := E) (A := A) (L := L)) :=
  (arrayFill I).continuous

lemma continuous_pack {α : Type*} [TopologicalSpace α] {x : α → I → Space E A L}
    (hx : ∀ j, Continuous (fun a => x a j)) :
    Continuous (fun a => array I (x a)) :=
  (continuous_array I).comp (continuous_pi hx)

lemma extend_array {p : (I → Space E A L) → Prop} (h : IsClosed {x | p x})
    (k : ∀ P : I → Obj E A L, p (fun j => put (P j))) (x) : p x :=
  (denseArray I).induction_on x h k

lemma array_inf : ∀ x y : I → Space E A L,
    array I (fun j => x j ⊓ y j) = array I x ⊓ array I y := by
  refine extend₂ (denseArray I) (denseArray I) (isClosed_eq ?_ ?_) ?_
  · exact continuous_pack I (fun j => ((continuous_apply j).comp continuous_fst).inf
      ((continuous_apply j).comp continuous_snd))
  · exact ((continuous_array I).comp continuous_fst).inf
      ((continuous_array I).comp continuous_snd)
  · intro P Q
    simp only [← put_inf, array_put, Obj.stack_inf]

lemma array_sup : ∀ x y : I → Space E A L,
    array I (fun j => x j ⊔ y j) = array I x ⊔ array I y := by
  refine extend₂ (denseArray I) (denseArray I) (isClosed_eq ?_ ?_) ?_
  · exact continuous_pack I (fun j => ((continuous_apply j).comp continuous_fst).sup
      ((continuous_apply j).comp continuous_snd))
  · exact ((continuous_array I).comp continuous_fst).sup
      ((continuous_array I).comp continuous_snd)
  · intro P Q
    simp only [← put_sup, array_put, Obj.stack_sup]

lemma array_shift (x : I → Space E A L) (t) :
    array I (fun j => shift (x j) t) = shift (array I x) t := by
  revert x
  refine extend_array I (isClosed_eq ?_ ?_) ?_
  · exact continuous_pack I (fun j => (continuous_apply j).shift continuous_const)
  · exact (continuous_array I).shift continuous_const
  · intro P
    simp only [← put_lift, array_put, Obj.stack_lift]

lemma array_dist : ∀ x y : I → Space E A L,
    dist (array I x) (array I y) ^ 2 = (∑ j, dist (x j) (y j) ^ 2) / Fintype.card I := by
  refine extend₂ (denseArray I) (denseArray I) (isClosed_eq ?_ ?_) ?_
  · exact (((continuous_array I).comp continuous_fst).dist
      ((continuous_array I).comp continuous_snd)).pow _
  · refine Continuous.div_const (continuous_finsetSum _ (fun j _ => ?_)) _
    exact (((continuous_apply j).comp continuous_fst).dist
      ((continuous_apply j).comp continuous_snd)).pow _
  · intro P Q
    rw [array_put, array_put, eq_div_iff (Nat.cast_pos.mpr Fintype.card_pos).ne',
      mul_comm, put_stack_dist]

lemma ctrl_array (g : I → A.Gate B) (r : L.Hom M) : ∀ x : I → Space E A L,
    act (.ctrl I g) r (array I x) = array I (fun j => act (g j) r (x j)) := by
  refine extend_array I (isClosed_eq ?_ ?_) ?_
  · exact (continuous_act ..).comp (continuous_array I)
  · exact continuous_pack I (fun j => (continuous_act ..).comp (continuous_apply j))
  · intro P
    simp only [array_put, act_put, Obj.ctrl_stack]

lemma perm_array (e : I ≃ J) : ∀ x : I → Space E A L,
    act (permGate I J A e) (.refl _) (array I x) = array J (fun k => x (e.symm k)) := by
  refine extend_array I (isClosed_eq ?_ ?_) ?_
  · exact (continuous_act ..).comp (continuous_array I)
  · exact continuous_pack J (fun _ => continuous_apply _)
  · intro P
    rw [array_put, act_put, Obj.perm_stack]
    exact (array_put J _).symm

lemma fuse_array (x : I → J → Space E A L) :
    act (fuseGate I J A) (.refl _) (array I (fun i => array J (x i))) =
      array (I.prod J) (fun p => x p.1 p.2) := by
  have d : DenseRange (fun P : I → J → Obj E A L => fun i j => put (P i j)) :=
    DenseRange.piMap (fun _ => denseArray J)
  refine d.induction_on x (isClosed_eq ?_ ?_) ?_
  · exact (continuous_act ..).comp (continuous_pack I (fun i =>
      (continuous_array J).comp (continuous_apply i)))
  · exact continuous_pack _ (fun p => (continuous_apply p.2).comp (continuous_apply p.1))
  · intro P
    simp only [array_put, act_put, Obj.fuse_stack]

lemma array_tensor : ∀ (x : I → Space E A L) (y : Space E B M),
    act (assocGate I A B) (.refl _) (tensor (array I x) y) =
      array I (fun j => tensor (x j) y) := by
  refine extend₂ (denseArray I) densePut (isClosed_eq ?_ ?_) ?_
  · exact (continuous_act ..).comp (continuous_tensor
      ((continuous_array I).comp continuous_fst) continuous_snd)
  · exact continuous_pack I (fun j => continuous_tensor
      ((continuous_apply j).comp continuous_fst) continuous_snd)
  · intro P Q
    simp only [array_put, tensor_put, act_put, Obj.stack_ten]

lemma array_const : ∀ x : Space E A L,
    array I (fun _ => x) = act (.refl _) (.left L) (tensor 0 x) := by
  refine extend₁ (isClosed_eq ?_ ?_) ?_
  · exact continuous_pack I (fun _ => continuous_id)
  · exact (continuous_act ..).comp (continuous_tensor continuous_const continuous_id)
  · intro P
    rw [array_put, ← put_zero, tensor_put, act_put, Obj.stack_const]

lemma motion_trans (e : Iso A B) (f : Iso B C) (r : L.Hom M) (s : M.Hom N) :
    ∀ x : Space E A L,
      motion f s (motion e r x) = motion (e.trans f) (r.trans s) x := by
  refine extend₁ (isClosed_eq ((continuous_motion ..).comp (continuous_motion ..))
    (continuous_motion ..)) ?_
  intro P
  rw [motion_put, motion_put, motion_put, Obj.move_trans]

lemma motion_tensor (e : Iso A C) :
    ∀ (x : Space E A L) (y : Space E B M),
      tensor (motion e (.refl _) x) y =
        motion (e.prod (.refl _)) (.refl _) (tensor x y) := by
  refine extend₂ densePut densePut (isClosed_eq
    (continuous_tensor ((continuous_motion ..).comp continuous_fst) continuous_snd)
    ((continuous_motion ..).comp (continuous_tensor continuous_fst continuous_snd))) ?_
  intro P Q
  rw [motion_put, tensor_put, tensor_put, motion_put,
    ← show (Hom.refl L).append (.refl M) = .refl _ by apply Hom.ext; intro i; cases i <;> rfl,
    ← Obj.ten_move, Obj.move_id]

lemma motion_congr {e f : Iso A B} (h : e.hom = f.hom)
    {r s : L.Hom M} (k : r = s) (x : Space E A L) :
    motion e r x = motion f s x := by rw [Iso.ext h, k]

abbrev blend (g : I.GLQ) : Space E (arrayRows I A) L → Space E (arrayRows I A) L :=
  motion (.mix I g) (.refl _)

lemma blend_id (x : Space E (arrayRows I A) L) :
    blend I (.refl ..) x = x :=
  Eq.trans (b := act (.refl _) (.refl _) x)
    (motion_congr (by exact Mat.mix_id _) rfl x) (act_id x)

lemma blend_trans (g h : I.GLQ) (x : Space E (arrayRows I A) L) :
    blend I (g.trans h) x = blend I h (blend I g x) := by
  unfold blend
  rw [motion_trans]
  apply motion_congr
  · exact Mat.mix_trans ..
  · rfl

lemma blend_act (g : I.GLQ) (f : A.Gate B) (r : L.Hom M)
    (x : Space E (arrayRows I A) L) :
    blend I g (act ((Rows.Gate.refl (Rows.copy ι I)).prod f) r x) =
      act ((Rows.Gate.refl (Rows.copy ι I)).prod f) r (blend I g x) := by
  unfold blend act
  rw [motion_trans, motion_trans]
  apply motion_congr
  · exact Mat.mix_gate ..
  · apply Hom.ext; intro i; rfl

lemma blend_tensor (g : I.GLQ) (x : Space E (arrayRows I A) L) (y : Space E B M) :
    blend I g (act (assocGate I A B) (.refl _) (tensor x y)) =
      act (assocGate I A B) (.refl _) (tensor (blend I g x) y) := by
  unfold blend act
  rw [motion_tensor, motion_trans, motion_trans]
  apply motion_congr
  · exact Mat.mix_assoc ..
  · rfl

lemma fuse_blend (g : I.GLQ) (x : Space E (arrayRows I (arrayRows J A)) L) :
    act (fuseGate I J A) (.refl _) (blend I g x) =
      blend (I.prod J) (extendGL I J g) (act (fuseGate I J A) (.refl _) x) := by
  unfold blend act
  rw [motion_trans, motion_trans]
  apply motion_congr
  · exact Mat.fuse_mix ..
  · rfl

lemma blend_const (g : I.GLQ) : ∀ x : Space E A L,
    blend I g (array I (fun _ => x)) = array I (fun _ => x) := by
  refine extend₁ (isClosed_eq
    ((continuous_motion ..).comp (continuous_pack I (fun _ => continuous_id)))
    (continuous_pack I (fun _ => continuous_id))) ?_
  intro P
  rw [array_put, blend, motion_put, Obj.mix_stack_const]

open Mark

instance : LooseData (web E) where
  lstk I := array I
  lmix I := blend I

lemma fuseMix : FuseMix (web E) := fun I J _ => fuse_blend I J

lemma point_stack (x : I → X A L) (hx : ∀ j, E.Gen (x j)) :
    E.Gen (X.stack I x) ∧
    point E (X.stack I x) = lstk I (fun j => point E (x j)) := by
  refine ⟨E.gen_stack I x hx, ?_⟩
  change _ = array I _
  rw [point_gen (E.gen_stack I x hx)]
  simp only [point_gen (hx _), array_put, Obj.stack_atom]

lemma point_mix (g : I.GLQ) {x : X (arrayRows I A) L} (hx : E.Gen x) :
    E.Gen (X.mix I g x) ∧
    point E (X.mix I g x) = lmix I (A := row A L) g (point E x) := by
  have k : E.Gen (X.mix I g x) := hx.iso (.mix I g)
  refine ⟨k, ?_⟩
  rw [point_gen k, point_gen hx]
  change _ = blend I g _
  rw [blend, motion_put, Obj.move_refl_right, Obj.iso_atom]
  rfl

end Target
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPArrays
