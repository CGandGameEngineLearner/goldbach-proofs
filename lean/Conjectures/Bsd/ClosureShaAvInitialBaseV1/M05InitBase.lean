import Conjectures.Bsd.ClosureShaAvInitialBaseV1.M04InitBase

/-!
ClosureShaAvInitialBaseV1 part 5/7 (8 spec modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialBaseV1

-- === BEGIN OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor ===
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

/-- A raw tensor. -/
structure Raw (K S : Type) [Field K] where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → K

instance instRawFinite {K : Type} [Field K] {S : Type} (r : Raw K S) : Finite r.X := r.finite

variable {r s t : Raw K S}

namespace Raw

abbrev of [Finite X] (L : Layout S X) (T : X → K) : Raw K S := ⟨X, L, T⟩

def Iso (r s : Raw K S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)

lemma Iso.refl (r : Raw K S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩

lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩

lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩

lemma Iso.zero (h : Iso r s) (z : s.val = 0) : r.val = 0 :=
  let ⟨_, _, hv⟩ := h
  funext fun x => by rw [hv, z]; rfl

def Rel (r s : Raw K S) := Iso r s ∨ (r.val = 0 ∧ s.val = 0)

lemma Rel.zero (h : Rel r s) (z : s.val = 0) : r.val = 0 :=
  h.elim (fun i => i.zero z) And.left

lemma Rel.refl (r : Raw K S) : Rel r r := .inl (.refl r)
lemma Rel.symm (h : Rel r s) : Rel s r := h.imp Iso.symm And.symm
lemma Rel.trans (h : Rel r s) (g : Rel s t) : Rel r t := by
  rcases g with g|⟨z,z'⟩
  · exact h.imp (fun i => i.trans g) (fun zz => ⟨zz.1,g.symm.zero zz.2⟩)
  · exact .inr ⟨h.zero z,z'⟩

def isoSetoid (K S : Type) [Field K] : Setoid (Raw K S) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩

end Raw

/-- Object (modulo local permutations, or both zero). -/
def Obj (K S : Type) [Field K] := Quotient (Raw.isoSetoid K S)

def Raw.obj (r : Raw K S) : Obj K S := Quotient.mk _ r

lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Rel r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid K S) r s⟩

lemma Obj.induct {motive : Obj K S → Prop} (o : Obj K S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk

lemma Obj.exists_rep (o : Obj K S) : ∃ r : Raw K S, r.obj = o :=
  Quotient.mk_surjective o

/-! ### Commutative monoid -/

abbrev Raw.one (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) (fun _ => 1)

abbrev Raw.prod (r s : Raw K S) : Raw K S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val)

lemma Raw.prod_zero_left (z : r.val = 0) : (r.prod s).val = 0 := by
  funext x
  change r.val x.1 * _ = 0
  rw [z]
  exact zero_mul _

lemma Raw.prod_zero_right (z : s.val = 0) : (r.prod s).val = 0 := by
  funext x
  change _ * s.val x.2 = 0
  rw [z]
  exact mul_zero _

instance : One (Obj K S) := ⟨(Raw.one K S).obj⟩

instance : Mul (Obj K S) where
  mul := Quotient.lift₂ (fun r s : Raw K S => (r.prod s).obj) (by
    intro r s r' s' h g
    rw [Raw.obj_eq]
    rcases (show Raw.Rel r r' from h) with ⟨e,he,hv⟩ | ⟨a,b⟩
    · rcases (show Raw.Rel s s' from g) with ⟨f,hf,hw⟩ | ⟨a,b⟩
      · exact .inl ⟨e.prodCongr f, fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
          fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩
      · exact .inr ⟨Raw.prod_zero_right a, Raw.prod_zero_right b⟩
    · exact .inr ⟨Raw.prod_zero_left a, Raw.prod_zero_left b⟩)

@[simp] lemma Raw.one_obj : (Raw.one K S).obj = 1 := rfl

@[simp] lemma Raw.prod_obj (r s : Raw K S) : (r.prod s).obj = r.obj * s.obj := rfl

instance : CommMonoid (Obj K S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩

namespace Raw

abbrev pi [Fintype I] (R : I → Raw K S) : Raw K S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val)

@[simp] lemma pi_obj [Fintype I] (R : I → Raw K S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact .inl ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact .inl ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩

abbrev power (r : Raw K S) (n : ℕ) := pi (fun _ : Fin n => r)

@[simp] lemma power_obj (r : Raw K S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Mapping sites -/

abbrev map (f : S → S') (r : Raw K S) : Raw K S' :=
  .of (r.lay.map f) r.val

lemma map_prod (f : S → S') (r s : Raw K S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L (r.prod s).val) (Layout.map_prod ..)

lemma map_one (f : S → S') : map f (one K S) = one K S' := by
  refine congrArg (fun L => of L (one K S).val)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  apply Layout.ext; intro _ _ _; simp

lemma map_map (f : S → S') (g : S' → S'') (r : Raw K S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L r.val) (Layout.map_comp ..).symm

lemma map_id (r : Raw K S) : r.map id = r :=
  congrArg (fun L => of L r.val) (Layout.map_id _)

lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩

end Raw

abbrev Raw.zero (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) 0

instance : Zero (Obj K S) := ⟨(Raw.zero K S).obj⟩

@[simp] lemma Raw.zero_obj : (Raw.zero K S).obj = 0 := rfl

lemma Raw.obj_zero : r.obj = 0 ↔ r.val = 0 := by
  rw [← zero_obj, obj_eq]
  exact ⟨fun h => h.zero rfl, fun z => .inr ⟨z,rfl⟩⟩

lemma Raw.obj_ne : r.obj ≠ 0 ↔ r.val ≠ 0 := not_congr Raw.obj_zero

lemma Raw.exists_ne (h : r.obj ≠ 0) : ∃ i, r.val i ≠ 0 := by
  by_contra! g
  exact h (obj_zero.mpr (funext g))

lemma Raw.iso_of (h : r.obj = s.obj) (z : r.obj ≠ 0) : r.Iso s :=
  (obj_eq.mp h).resolve_right fun hz => z (obj_zero.mpr hz.1)

instance : CommMonoidWithZero (Obj K S) where
  zero_mul x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ ((Raw.zero K S).prod r)).mpr (Raw.prod_zero_left rfl)
  mul_zero x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ (r.prod (.zero K S))).mpr (Raw.prod_zero_right rfl)

instance : Nontrivial (Obj K S) :=
  ⟨1, 0, fun h => one_ne_zero (congrFun ((Raw.obj_zero (r := .one K S)).mp h) ())⟩

def Obj.map (f : S → S') : Obj K S →*₀ Obj K S' where
  map_zero' := Raw.obj_zero.mpr rfl
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun r s h => Raw.obj_eq.mpr ((show r.Rel s from h).imp (fun i => i.map f) id))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)

@[simp] lemma Raw.map_obj (f : S → S') (r : Raw K S) :
    (r.map f).obj = Obj.map f r.obj := rfl

lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj K S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)

lemma Obj.map_id (x : Obj K S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)

instance : NoZeroDivisors (Obj K S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj,Raw.obj_zero] at h
    by_contra! g
    obtain ⟨i,hi⟩ := Raw.exists_ne g.1
    obtain ⟨j,hj⟩ := Raw.exists_ne g.2
    exact mul_ne_zero hi hj (congrFun h (i,j))

@[simp] lemma Obj.map_eq_zero (f : S → S') (x : Obj K S) : map f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj, Raw.obj_zero, Raw.obj_zero]

/-! ### Restriction -/

lemma Raw.res_zero (r : Raw K S) (z : s.val = 0) : r.lay.Res r.val s.lay s.val := by
  let := Fintype.ofFinite r.X
  rw [z]
  change r.lay.Res r.val s.lay (fun _ => 0)
  simpa using Layout.res_kernel r.val ((r.lay.prod s.lay).pure_const (0 : K))

lemma Raw.Rel.res (h : Rel r s) : r.lay.Res r.val s.lay s.val := by
  rcases h with i|z
  · obtain ⟨e,a,h⟩ := i.symm
    rw [funext h]
    exact Layout.res_pull _ a
  · exact Raw.res_zero r z.2

namespace Obj

/-- `x.Res y`: x restricts to y, supply to target. -/
def Res : Obj K S → Obj K S → Prop :=
  Quotient.lift₂ (fun r s : Raw K S => r.lay.Res r.val s.lay s.val) (by
    intro a b c d f g
    change a.Rel c at f
    change b.Rel d at g
    exact propext ⟨fun h => (f.symm.res.trans h).trans g.res,
      fun h => (f.res.trans h).trans g.symm.res⟩)

variable {x y z a b : Obj K S}

lemma res_obj : r.obj.Res s.obj ↔ r.lay.Res r.val s.lay s.val := Iff.rfl

lemma Res.refl (x : Obj K S) : x.Res x := by
  induction x using Obj.induct
  exact res_obj.mpr (Layout.res_refl _ _)

lemma Res.trans (h : x.Res y) (g : y.Res z) : x.Res z := by
  induction x using Obj.induct; induction y using Obj.induct; induction z using Obj.induct
  exact res_obj.mpr ((res_obj.mp h).trans (res_obj.mp g))

lemma Res.zero (x : Obj K S) : x.Res 0 := by
  induction x using Obj.induct
  rw [← Raw.zero_obj,res_obj]
  exact Raw.res_zero _ rfl

lemma Res.mul (h : x.Res y) (g : a.Res b) : (x * a).Res (y * b) := by
  induction x using Obj.induct; induction y using Obj.induct
  induction a using Obj.induct; induction b using Obj.induct
  rw [← Raw.prod_obj, ← Raw.prod_obj,res_obj]
  exact (res_obj.mp h).tmul (res_obj.mp g)

lemma Res.ne (h : x.Res y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨r,rfl⟩ := y.exists_rep
  rw [← Raw.zero_obj,res_obj] at h
  obtain ⟨_,_,e⟩ := h
  exact hy (Raw.obj_zero.mpr (funext fun i => by rw [e]; simp [Raw.zero,Raw.of]))

lemma Res.pure (hx : x ≠ 0) (h : r.lay.Pure r.val) : x.Res r.obj := by
  obtain ⟨s,rfl⟩ := x.exists_rep
  obtain ⟨i,hi⟩ := Raw.exists_ne hx
  rw [res_obj]
  have eq : r.val = fun j => s.val i * ((s.val i)⁻¹ * r.val j) := by
    funext j; rw [mul_inv_cancel_left₀ hi]
  rw [eq]
  exact Layout.res_pull_mul (f := fun _ => i) s.val (fun k _ _ _ => s.lay.refl k i)
    ((r.lay.pure_const _).mul h)

lemma Res.one (hx : x ≠ 0) : x.Res 1 :=
  Res.pure (r := .one K S) hx (Layout.pure_const _ 1)

lemma Res.map (h : x.Res y) (f : S → S') : (Obj.map f x).Res (Obj.map f y) := by
  induction x using Obj.induct; induction y using Obj.induct
  rw [← Raw.map_obj, ← Raw.map_obj,res_obj]
  exact (res_obj.mp h).map f

lemma Res.pow (h : x.Res y) (n : ℕ) : (x^n).Res (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Res.refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Res.prod {J : Type*} {s : Finset J} {f g : J → Obj K S}
    (h : ∀ i ∈ s, (f i).Res (g i)) :
    (∏ i ∈ s, f i).Res (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Res.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

/-! ### Supports -/

def supp (x : Obj K S) : Set S := if x = 0 then ∅ else (Quotient.out x).lay.supp

@[simp] lemma supp_zero : (0 : Obj K S).supp = ∅ := ite_eq_left rfl

lemma supp_obj (hr : r.obj ≠ 0) : r.obj.supp = r.lay.supp := by
  rw [supp, ite_eq_right hr]
  obtain ⟨e,he,_⟩ := Raw.iso_of (Quotient.out_eq r.obj).symm hr
  apply Set.Subset.antisymm
  · rintro i ⟨x,y,h⟩
    refine ⟨e.symm x, e.symm y, fun g => h ?_⟩
    simpa using he i g
  · rintro i ⟨x,y,h⟩
    refine ⟨e x, e y, fun g => h ?_⟩
    simpa using he.symm i g

lemma supp_obj_le (r : Raw K S) : r.obj.supp ⊆ r.lay.supp := by
  by_cases h : r.obj = 0
  · simp [h]
  · exact Set.Subset.rfl.trans (supp_obj h).subset

lemma finite_supp (x : Obj K S) : x.supp.Finite := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact r.lay.finite_supp.subset (supp_obj_le _)

lemma supp_mul (hx : x ≠ 0) (hy : y ≠ 0) : (x*y).supp = x.supp ∪ y.supp := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, supp_obj (by rw [Raw.prod_obj]; exact mul_ne_zero hx hy),
    supp_obj hx, supp_obj hy]
  apply Set.Subset.antisymm (Layout.supp_prod _ _)
  obtain ⟨i,_⟩ := Raw.exists_ne hx
  obtain ⟨j,_⟩ := Raw.exists_ne hy
  rintro k (⟨u,v,h⟩|⟨u,v,h⟩)
  · exact ⟨(u,j),(v,j), fun a => h a.1⟩
  · exact ⟨(i,u),(i,v), fun a => h a.2⟩

lemma supp_of_dvd (hy : y ≠ 0) (h : x ∣ y) : x.supp ⊆ y.supp := by
  obtain ⟨z,rfl⟩ := h
  rw [supp_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Set.subset_union_left

lemma supp_map (f : S → S') (x : Obj K S) : (map f x).supp = f '' x.supp := by
  by_cases h : x = 0
  · simp [h]
  · obtain ⟨r,rfl⟩ := x.exists_rep
    rw [supp_obj h, ← Raw.map_obj, supp_obj (by rwa [Raw.map_obj,Ne,map_eq_zero])]
    exact Layout.supp_map _ _

lemma map_congr {f g : S → S'} (h : Set.EqOn f g x.supp) : map f x = map g x := by
  by_cases z : x = 0
  · simp [z]
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [supp_obj z] at h
  exact congrArg (fun L => (Raw.of L r.val).obj) (r.lay.map_congr h)

end Obj

/-! ### Wires and labels -/

namespace Raw

variable (K)

abbrev edge (a b : S) (X : Type) [Finite X] : Raw K S :=
  .of (.wire a b X) (wire X K)

@[simp]
lemma edge_ne (a b : S) (X : Type) [Finite X] [Nonempty X] : (edge K a b X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
  simp [wire] at g

variable (a b : S) [Finite X]

lemma map_edge (f : S → S') : (edge K a b X).map f = edge K (f a) (f b) X := by
  refine congrArg (fun L => of L (wire X K))
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]

lemma edge_equiv [Finite Y] (e : X ≃ Y) :
    (edge K a b X).obj = (edge K a b Y).obj := by
  refine obj_eq.mpr (.inl ⟨e.prodCongr e,
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩, ?_⟩)
  intro p
  change wire X K p = wire Y K (e p.1, e p.2)
  simp [wire]

lemma edge_pow (n : ℕ) :
    (edge K a b X).obj ^ n = (edge K a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X K (p i) = wire _ K (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]

variable [Finite I]

abbrev label (f : I → S) (X : Type) [Finite X] : Raw K S :=
  .of (.shared f X) (shared I X K)

@[simp] lemma label_ne (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    (label K f X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (fun _ => Classical.arbitrary X)
  simp [shared] at g

lemma map_label (g : S → S') (f : I → S) :
    (label K f X).map g = label K (g ∘ f) X := by
  refine congrArg (fun L => of L (shared I X K))
    (show (Layout.shared f X).map g = .shared (g ∘ f) X from ?_)
  simp [Layout.shared]

lemma label_pow (f : I → S) (n : ℕ) :
    (label K f X).obj ^ n = (label K f (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.piComm (fun _ _ => X),
    fun _ _ _ h i g => funext (fun j => h j i g), ?_⟩
  intro p
  change ∏ j, shared I X K (p j) = shared I _ K (fun i j => p j i)
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr (forall_comm.trans (forall_congr' fun _ => forall_comm)) rfl rfl

end Raw

/-! ### Base change -/

variable {L : Type} [Field L]

abbrev Raw.base (f : K →+* L) (r : Raw K S) : Raw L S :=
  .of r.lay (fun i => f (r.val i))

lemma Raw.base_obj_zero (f : K →+* L) : (r.base f).obj = 0 ↔ r.obj = 0 := by
  rw [obj_zero,obj_zero,funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  change f (r.val i) = 0 ↔ r.val i = 0
  constructor
  · exact fun h => of_not_not fun g => ((isUnit_iff_ne_zero.mpr g).map f).ne_zero h
  · rintro h; rw [h,map_zero]

def Obj.base (f : K →+* L) : Obj K S →*₀ Obj L S where
  toFun := Quotient.lift (fun r => (r.base f).obj) (by
    intro r s h
    rcases h with ⟨e,a,h⟩ | ⟨z,z'⟩
    · exact Raw.obj_eq.mpr (.inl ⟨e,a,fun i => congrArg f (h i)⟩)
    · exact ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z)).trans
        ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z')).symm)
  map_zero' := (Raw.base_obj_zero (r := .zero K S) f).mpr rfl
  map_one' := show ((Raw.one K S).base f).obj = (Raw.one L S).obj from
    congrArg (fun t => (Raw.of (.subsingle S Unit) t).obj) (funext fun _ => map_one f)
  map_mul' x y := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    exact congrArg (fun t => (Raw.of (r.lay.prod s.lay) t).obj)
      (funext fun i => map_mul f (r.val i.1) (s.val i.2))

@[simp] lemma Raw.base_obj (f : K →+* L) : (r.base f).obj = Obj.base f r.obj := rfl

lemma Obj.Res.base {x y : Obj K S} (h : x.Res y) (f : K →+* L) :
    (Obj.base f x).Res (Obj.base f y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.base_obj, ← Raw.base_obj, Obj.res_obj]
  exact (Obj.res_obj.mp h).hom f

@[simp]
lemma Obj.base_eq_zero (f : K →+* L) (x : Obj K S) : base f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact Raw.base_obj_zero f

lemma Obj.map_base (g : S → S') (f : K →+* L) (x : Obj K S) :
    map g (base f x) = base f (map g x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end
-- === END OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor ===

-- === BEGIN OAI.NumberTheory.Transcendence.Tensor.Price.Basic ===
section
/-! # Basic tensor price calculus

No obstruction assumptions are required. Even the distances can be
arbitrary for many of the upper bounds (we then use just `[Dist S]`).

For network upper bounds one useful pattern is:

* enlarge the layout with pairs of wire indices as needed
  (`.prod (Layout.wire a b X)`, etc.);
* establish TP there using local factors (`Layout.At.tp`), local reindexing
  (`TP.pull`) and multiplication (`TP.mul`);
* contract, paying for the wires (`TP.trace`, `TP.send`);
* or sum out variables for free (`TP.contract`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]

theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]

theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]

theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]

@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]

theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]

theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

/-! ## Wires -/

namespace Wires

def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet

theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]

theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)

def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit

def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X

def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty

theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))

def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2

theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))

theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i

end Wires

variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}

/-! ## Exact supply -/

theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩

theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩

theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩

theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)

theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f

theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)

theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z

theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha

theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)

/-! ## Short sums -/

theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

namespace ShortSupply

theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩

theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩

theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩

theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)

theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

end ShortSupply

/-! ## Tensor price upper bounds -/

theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))

theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp

theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp

theorem Wires.tp (W : Wires S) : TP W.layout (W.tensor ℂ) W.cost := W.supply.tp

theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp

namespace TP

theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl

theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h

theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))

theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..

theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp

theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)

theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)

theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])

theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)

/-- Sum out a whole index, at no extra cost. -/
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)

/-- Contract a wire. -/
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]

/-- Send an index computed locally at s as a parameter to t. -/
theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]

/-- Move one leg from t to s, paying for a wire s-to-t. -/
theorem move [Finite X] [Finite Y] {t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) (s : S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y) := by
  let M := L.prod (Layout.atom s Y)
  have hf : (M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)) := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : M.At s Prod.snd := fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg

end TP

namespace Width

variable {A B : Set S}

theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))

theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X

end Width

/-- If all summands are restrictions of a common resource, add them by
sharing a control index. -/
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end
-- === END OAI.NumberTheory.Transcendence.Tensor.Price.Basic ===

-- === BEGIN OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec ===
section
/-! # Relating the sensor target condition to flat prices

The sensor theorem in `Spec` uses exactly the stated width rule for
pricing the target; in particular it doesn't use a flat-price function.
For completeness we address an identification subtlety:

The text takes the supremum price over the plane and invokes a result
that this price is given by width on shared labels. To see that our
formal result covers the sensor theorem **also with the premise
interpreted literally by this supremum**, all we need is that this
supremum on the target is at most the width-formula price. We give
a formal proof of this bound (`FlatBound`). Indeed the sensor theorem
here requires only the lower bound on price. No assumption, e.g. that
some flat price exists. Nor is identification of an exact supremum
needed. We do not claim a construction of spectral flats.

## Price interface

We quantify over prices satisfying just these defining properties of
ordinary flat prices (cf. the preprint on abelian varieties cited by
paper 1 at the start of S). Use **exponential** units: our value
is `ρ = 2^h` if the log-price is `h`. Thus translating the bound back:
any real or extended-real log-price gives `h(Y) ≤ s.price`, so their
supremum does too.

1. Format is given by a planar layout. These are exactly arrays with
   indices distributed to sites, allowing grouping and trivial factors.
   We use only nonempty finite formats. See `Layout`, and
   `Layout.legEquivOn` for equivalence with product over sites (layout
   support is finite). For any finite set of at least two sites,
   formats supported there, including when sites aren't used, are priced
   compatibly by one spectral point: `ρ^(1/a)` where `a > 0` is fixed
   per site set. We take just these defining rules, without assuming
   `a` equal to width:
   - `ρ` zero on zero.
   - Multiplicativity of `ρ` for finite tensor products. (Equivalently
     multiplicativity of `ρ^(1/a)` on each fixed site set, since
     powers respect products and `a > 0`; empty tensor product is a
     nonzero simple tensor of spectral value one.)
   - Monotonicity of `ρ` under local linear maps. The product of matrices
     at sites is precisely `Layout.Res`: see `Layout.Pure.factor_nonempty`
     for representing any pure kernel on a chosen nonempty finite site set
     containing layout supports by local factors there.
     This rule also builds in compatibility with grouping and trivial
     factors: mutually restrictive arrays must have the same price.
   - Additivity of `ρ^(1/a)` for direct sums on this site set. We ask it
     just for nonempty finite families of tensors with common layout.
     To take that direct sum we append a summand label to every site of
     the site set; all labels have to agree.
2. Binary wire has `ρ = 2^distance`. This includes coincident endpoints,
   then just a nonzero one-site tensor.

So this interface includes ordinary flat prices, by definition (it doesn't
matter if it also includes other prices).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open scoped Classical

def blockTensor (s : Finset Plane) {I X : Type} [Fintype I] (t : I → X → ℂ)
    (p : X × (↥s → I)) : ℂ :=
  ∑ i, if p.2 = (fun _ => i) then t i p.1 else 0

/-- Weak flat price in exponential units. Values outside nonempty finite
formats don't matter. -/
structure FlatTest where
  ρ {X : Type} (L : Layout Plane X) (t : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (t) : 0 ≤ ρ L t
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {t u} :
    L.Res t M u → ρ M u ≤ ρ L t
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (t) :
    ρ (Layout.pi L) (tpi t) = ∏ i, ρ (L i) (t i)
  directSum (s : Finset Plane) (hs : 2 ≤ s.card) :
    ∃ a : ℝ, 0 < a ∧ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X),
      L.supp ⊆ s → ∀ {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ),
        ρ (L.prod (Layout.shared Subtype.val I)) (blockTensor s t) ^ a⁻¹ =
          ∑ i, ρ L (t i) ^ a⁻¹
  bit (x y : Plane) :
    ρ (Layout.wire x y Bool) (wire Bool ℂ) = (2:ℝ) ^ dist x y

/-- All such flat prices on the sensor target are bounded by the
width-formula price. Hence the same holds of any supremum over flat
prices as in paper 1. -/
def FlatBound : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (s : Shape p) (h : FlatTest),
    h.ρ (Layout.pi fun I =>
      Layout.shared (fun i : Leg I => point p.γ i.val) (s.Symbol I))
      s.Y ≤ 2 ^ s.price

end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end
end
end
-- === END OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec ===

-- === BEGIN OAI.NumberTheory.EllipticRank.Star.Scene ===
section
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

open OAI.NumberTheory.RankCircuits

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Apartments for our scene. Any positively homogeneous isometry
supported on common finite axes. -/
structure IsFlat (a : E → Grove) : Prop where
  zero : a 0 = 0
  smul {t : ℝ} : 0 ≤ t → ∀ v, a (t • v) = t • a v
  gap (v w) : sqGap (a v) (a w) = dist v w ^ 2
  axes : ∃ U : Set ℕ, U.Finite ∧ ∀ v, On U (a v)

theorem IsFlat.sub {a : E → Grove} (ha : IsFlat a) (f : F →ₗᵢ[ℝ] E) :
    IsFlat (a ∘ f) where
  zero := by simp [ha.zero]
  smul ht v := by rw [Function.comp_apply, map_smul, ha.smul ht]; rfl
  gap v w := by rw [Function.comp_apply, Function.comp_apply, ha.gap, f.dist_map]
  axes := ha.axes.imp fun _ ⟨h,g⟩ => ⟨h,fun _ => g _⟩

theorem IsFlat.reindex {a : E → Grove} (ha : IsFlat a) (e : ℕ ↪ ℕ) :
    IsFlat (fun v => (a v).embDomain e) where
  zero := by simp [ha.zero]
  smul ht v := by rw [ha.smul ht, reindex_smul]
  gap v w := by rw [sqGap_reindex, ha.gap]
  axes := by
    obtain ⟨U,h,g⟩ := ha.axes
    exact ⟨_, h.image e, fun v => (g v).reindex e⟩

theorem IsFlat.prod {a : E → Grove} {b : F → Grove} (ha : IsFlat a) (hb : IsFlat b)
    {U V : Set ℕ} (ha' : ∀ v, On U (a v)) (hb' : ∀ v, On V (b v)) (h : Disjoint U V) :
    IsFlat (fun v : WithLp 2 (E × F) => overlay (a v.fst) (b v.snd)) where
  zero := by simp [ha.zero, hb.zero, zero_overlay]
  smul ht v := by
    rw [smul_overlay (ha' _) (hb' _) h, ← ha.smul ht, ← hb.smul ht]
    rfl
  gap v w := by
    rw [sqGap_overlay (ha' _) (ha' _) (hb' _) (hb' _) h, ha.gap, hb.gap]
    simp only [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  axes := by
    obtain ⟨_,h₁,g₁⟩ := ha.axes
    obtain ⟨_,h₂,g₂⟩ := hb.axes
    exact ⟨_, h₁.union h₂, fun v => on_overlay (g₁ _) (g₂ _)⟩

theorem flat_chart {ι : Type} [Fintype ι] (e : ι ↪ ℕ) {r s : ι → Ray}
    (h : ∀ i, r i ≠ s i) : IsFlat (chart e r s) where
  zero := (plant_eq_iff ..).mpr ⟨fun _ _ => rfl, by simp⟩
  smul ht v := by
    refine (plant_eq_iff ..).mpr ⟨?_, ?_⟩
    · intro i hi
      rw [Finsupp.smul_apply, on_chart _ _ _ _ i hi, Hub.smul_zero]
    · intro i
      rw [Finsupp.smul_apply, chart_apply, Hub.smul_line ht]; rfl
  gap v w := by
    rw [chart, chart, sqGap_plant, PiLp.dist_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    rw [(Hub.isometry_line (h i)).dist_eq]
  axes := ⟨_, Set.finite_range e, fun _ => on_chart _ _ _ _⟩

/-- Line on one axis. -/
def branch (i : ℕ) (r s : Ray) (t : ℝ) : Grove :=
  Finsupp.single i (Hub.line r s t)

theorem on_branch (i : ℕ) (r s : Ray) (t : ℝ) : On {i} (branch i r s t) := by
  intro j hj
  have : i ≠ j := Ne.symm hj
  simp [branch, this]

theorem flat_branch (i : ℕ) {r s : Ray} (h : r ≠ s) : IsFlat (branch i r s) where
  zero := by simp [branch]
  smul ht v := by
    apply Finsupp.ext
    intro j
    by_cases hij : i = j
    · simp [branch, hij, Hub.smul_line ht, smul_eq_mul]
    simp [branch, hij]
  gap v w := by
    have g (v) : On ↑({i} : Finset ℕ) (branch i r s v) := by
      rw [Finset.coe_singleton]
      exact on_branch _ _ _ _
    rw [sqGap_eq (g _) (g _), Finset.sum_singleton]
    simp [branch, (Hub.isometry_line h).dist_eq]
  axes := ⟨_, Set.finite_singleton _, fun _ => on_branch _ _ _ _⟩

theorem flat_cover (x : Grove) :
    ∃ a : ℝ → Grove, IsFlat a ∧ ∃ t, a t = x := by
  let e : x.support ↪ ℕ := Function.Embedding.subtype _
  have hx : On (Set.range e) x := (on_support x).mono (fun i hi => ⟨⟨i,hi⟩,rfl⟩)
  obtain ⟨r,s,h,⟨v,hv⟩,-⟩ := pair_chart e hx hx
  by_cases g : v = 0
  · rw [g, (flat_chart e h).zero] at hv
    have f := flat_branch 0 (show (0 : Ray) ≠ 1 from by decide)
    exact ⟨_, f, 0, f.zero.trans hv⟩
  have p := norm_pos_iff.mpr g
  have q : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
  refine ⟨_, (flat_chart e h).sub (LinearIsometry.toSpanSingleton ℝ _ q), ‖v‖, ?_⟩
  rw [Function.comp_apply, LinearIsometry.toSpanSingleton_apply,
    smul_smul, mul_inv_cancel₀ p.ne', one_smul, hv]

/-- The star scene. -/
abbrev scene : Scene where
  Y := Grove
  IsApt := IsFlat
  map_zero := IsFlat.zero
  map_smul ha := ha.smul
  sub := IsFlat.sub
  cover := flat_cover

theorem isFlat_apt [FiniteDimensional ℝ E] (a : scene.Apt E) : IsFlat a.y := a.property

/-- Add ballast in initial axes, shifting existing axes by k. -/
def ballast (k : ℕ) : scene.Ballast scene k :=
  let e : Fin k ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  let f : ℕ ↪ ℕ := ⟨(· + k), fun _ _ => Nat.add_right_cancel⟩
  let r : Fin k → Ray := fun _ => 0
  let s : Fin k → Ray := fun _ => 1
  { y := fun x v => overlay (Finsupp.embDomain f x) (chart e r s v)
    isApt := fun a => by
      have h : ∀ i, r i ≠ s i := fun _ => show (0 : Ray) ≠ 1 from by decide
      refine ((isFlat_apt a).reindex f).prod (flat_chart e h)
        (U := Set.range f) (fun _ _ => Finsupp.embDomain_of_notMem_range _ _ _)
        (fun _ => on_chart _ _ _ _) ?_
      rw [Set.disjoint_left]
      rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
      change j.val = i + k at hj
      omega }

end OAI.NumberTheory.EllipticRank.Star
end
end
end
-- === END OAI.NumberTheory.EllipticRank.Star.Scene ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Spectrum.Arena ===
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Filter Topology
open NumberField
open scoped RealInnerProductSpace

/-- Continuity, with arbitrarily small slack, of analytic-window constraints. -/
def EnvelopeStable (S : Scene) (L : Type) [NormedField L] : Prop :=
  ∀ {β : Type} {N : Word S L β → ℝ}
    {F : Frame S} {U : Set F.M}, F.Window U →
    ∀ {g : ℝ → ℝ}, Continuous g →
      ∀ {w}, Meets N w F U g → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N' in 𝓝 N, Realizable.{1} N' → Meets N' w F U (fun r => g r - ε)

/-- Constraint on all positive slabs within (a,b). -/
def Slabs {S : Scene} {L α : Type} (N : Word S L α → ℝ)
    (w : Word S L α) (F : Frame S) (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (i : Band), a ≤ i.a → i.b ≤ b → ∀ t : ℝ, (∀ r ∈ Ioo i.a i.b, t ≤ g r) →
    N (w.cut F (F.slab i) (F.slab_cell i)) ≤ Real.exp (-t)

variable {S : Scene} {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

/-- Test API at a single finite place. -/
structure Arena (C : Config.Costs S K) (v : FinEmb K p) where
  cost {α : Type} [Finite α] [Nonempty α] (c : Config S K α) (ts : Multiset (ATest S (Cp p) α)) : ℝ
  N {α : Type} [Finite α] [Nonempty α] (c : Config S K α) (ts : Multiset (ATest S (Cp p) α)) (center : ℝ) :
    Word S (Cp p) α → ℝ
  compact : ModelCompact S (Cp p)
  stable : EnvelopeStable S (Cp p)
  base {α : Type} [Finite α] [Nonempty α] {c : Config S K α} (hc : c.Valid) :
    cost c 0 = C.cost (.fin ⟨p,v⟩) c
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {d : Config S K β} {us} (hd : Valid d us) :
    cost (c.prod d) (ts.map (ATest.pull Prod.fst) + us.map (ATest.pull Prod.snd)) =
      cost c ts + cost d us
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {c : Config S K α} {ts} (hc : Valid c ts) (e : β ≃ α) :
    cost (Config.pull e c) (ts.map (ATest.pull e)) = cost c ts
  mono {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {d : Config S K α} {us} (hd : Valid (c+d) (ts+us)) :
    cost c ts ≤ cost (c+d) (ts+us)
  free {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {x : S.Site} {B : Type} {f : α → B} (h : c.Holds x f) :
    cost (c + Config.record x f) ts = cost c ts
  convex {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {d e : Config S K α} {us ws} (hd : Valid d us) (he : Valid e ws)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hm : Config.Mix t c d e) (hw : ATest.Mix t ts us ws) :
    cost e ws ≤ (1-t)*cost c ts + t*cost d us
  move {α : Type} [Finite α] [Nonempty α] {c : Config S K α} {ts}
    {x y : S.Site} {d} (h : Scene.Step x y d) {B : Type} {f : α → B}
    (hx : Valid (c + Config.record x f) ts) (hy : Valid (c + Config.record y f) ts) :
    cost (c + Config.record y f) ts ≤ cost (c + Config.record x f) ts + d * Config.rangeLog f
  copy {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    (F : Frame S) {s r : Finset F.M} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ x ∈ s, c.Holds (F.site x) f) :
    cost (c + ∑ x ∈ r, Config.record (F.site x) f) ts ≤
      cost c ts + (gwidth r - gwidth s) * Config.rangeLog f
  mask_zero {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts) (b f x) :
    cost (c + Config.mask b f x 0) ts = cost (c + Config.record (S.core x) f) ts

  model {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {x : ℝ} {B : Type} {f : α → B} (h : c.Holds (S.core x) f) :
    Realizable.{1} (N c ts x ∘ Word.map f)
  extend {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {c : Config S K α} {ts} (hc : Valid c ts) (m : ℝ)
    {f : β → α} (hf : Function.Surjective f)
    {x : ℝ} {w} (hw : Word.All (c.Holds (S.core x)) w)
    {d : Config S K β} {us}
    (hd : Valid (Config.pull f (Config.shift m c) + d)
                ((ts.map (ATest.shift m)).map (ATest.pull f) + us)) :
    N (Config.pull f (Config.shift m c) + d)
      ((ts.map (ATest.shift m)).map (ATest.pull f) + us) (x + m) (w.map f)
    ≤ N c ts x w
  transport {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {x y : ℝ} {w} (hx : Word.All (c.Holds (S.core x)) w)
    (hy : Word.All (c.Holds (S.core y)) w)
    (F : Frame S) {U : Set F.M} (h : IsCell U)
    (d : ℝ) (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    N c ts y (w.cut F U h) ≤ Real.exp d * N c ts x (w.cut F U h)
  wall {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    (x : ℝ) (F : Frame S) (z : F.M) (f : α → Cp p)
    (hx : c.Holds (S.core x) f) (hz : c.Holds (Scene.shift x (F.site z)) f)
    (hf : ∀ a, ‖f a‖ ≤ 1)
    {U : Set F.M} (h : IsCell U) (b : ℝ) (hb : ∀ k ∈ U, b ≤ ⟪z,k⟫) :
    N c ts x ((Word.leaf f).cut F U h) ≤ Real.exp (-b)

  test {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {t} (ht : t ∈ ts) :
    Meets (N c ts t.center) t.word t.F t.U (fun r => t.h+t.d*r)
  insert_test {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {t : ATest S (Cp p) α} (ht : t.Held c)
    (a b : ℝ) (hab : ∀ k ∈ t.U, 0 ≤ a+b*k.fst)
    (hm : Meets (N c ts t.center) t.word t.F t.U (fun r => (t.h-a)+(t.d-b)*r)) :
    cost c (ts + {t}) ≤ cost c ts + (t.F.mass t.U * a + t.F.moment t.U * b)
  sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {z} (hz : z ∈ c.sensors)
    {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    (F : Frame S) (i : Band) (t : ℝ) (ht : ∀ r ∈ Ioo i.a i.b, t ≤ z.tent x r) :
    N c ts x ((Word.leaf (fun j => v (z.read j))).cut F (F.slab i) (F.slab_cell i)) ≤
      Real.exp (-t)
  insert_sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts) (z : Sensor K α)
    {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    (F : Frame S)
    (hm : Slabs (N c ts x) (Word.leaf (fun j => v (z.read j))) F (z.lo x) (z.hi x)
                  (z.tent x)) :
    cost (c + Config.sensor z) ts = cost c ts
  insert_shift_sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {z} (hz : z ∈ c.sensors)
    {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    {d : ℝ} (hd : 0 ≤ d) :
    let y := { z with center := z.center + d }
    x ∈ Ioo y.minus y.plus →
      cost (c + Config.sensor y) ts ≤
        cost c ts + d * max 0 (Real.log (y.hi x / y.lo x))
  copy_bit (F : Frame S) (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ bs : Finset Band, ∀ {α : Type} [Finite α] [Nonempty α]
      {c : Config S K α} {ts}, Valid c ts →
      ∀ {x} {z : α → Bool}, c.Holds (S.core x) z →
      (∀ i ∈ bs,
        N c ts x
          ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab i) (F.slab_cell i)) ≤
          Real.exp (ε - d*i.a)) →
      cost (c + Config.record (S.core (x+d)) z) ts ≤ cost c ts + ε

/-- Arena choices for finite places. -/
def Arenas (C : Config.Costs S K) := ∀ (p : Nat.Primes) (v : FinEmb K p), Arena C v

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Spectrum.Arena ===

-- === BEGIN OAI.NumberTheory.RankCircuits.World ===
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set

variable {S : Scene} {p : Nat.Primes} {α β γ : Type}

section
variable {E : Type}

/-- Horizontal band -/
def strip (a b : ℝ) : Set (FloorSpace E) := {q | q.fst ∈ Ioo a b}

def HBd (U : Set (FloorSpace E)) : Prop := ∃ a b, U ⊆ strip a b

def PosBand (U : Set (FloorSpace E)) : Prop := ∃ a b, 0 < a ∧ U ⊆ strip a b

lemma PosBand.hBd {U : Set (FloorSpace E)} : PosBand U → HBd U := by
  rintro ⟨a,b,_,h⟩; exact ⟨a,b,h⟩
end

structure World (S : Scene) (p : Nat.Primes) (α : Type) where
  M : Model.{1} S (Cp p)
  x : M.Symbol α

/-- W-probe label -/
structure WLabel (S : Scene) where
  F : Frame S
  U : Set F.M
  cell : IsCell U
  pos : PosBand U
  k : ℕ


namespace Model

/-- Slope valuation criterion on U with affine target
`h + r * d`, r = horizontal momentum. -/
def Clears (M : Model S (Cp p)) (F : Frame S) (U : Set F.M)
    (k : ℕ) (h d : ℝ) (x : W p M.A) : Prop :=
  ∀ V : Set F.M, IsCell V → V ⊆ U → ∀ b, (∀ q ∈ V, b ≤ h + q.fst * d) →
    W.Deep k b (M.wact.e F V x)

end Model

namespace World

variable (w : World S p α)

def map (f : α → β) : World S p β := ⟨w.M, w.x.map f⟩

def N (v : Word S (Cp p) α) : ℝ := ‖w.x.eval v‖

lemma N_map (f : α → β) (v) : (w.map f).N v = w.N (v.map f) := by
  exact congrArg _ (w.x.eval_map f v)

def proj (F : Frame S) (U : Set F.M) : (α → Ainf p) →ₗ[Ainf p] W p w.M.A :=
  (w.M.wact.e F U).comp w.x.wval.toLinearMap

lemma proj_map (f : α → β) (F : Frame S) (U : Set F.M) (g) :
    (w.map f).proj F U g = w.proj F U (g ∘ f) :=
  congrArg (w.M.wact.e F U) (w.x.wval_map f g)

def Forward : Prop :=
  ∀ (F : Frame S) (U : Set F.M), IsCell U →
    (∃ a < 0, ∀ q ∈ U, q.fst < a) → ∀ f, w.proj F U f = 0


/-- Probe achieved through the label precision, with optional intercept h. -/
def Hit (l : WLabel S) (h d : ℝ) (f : α → Ainf p) : Prop :=
  w.M.Clears l.F l.U l.k h d (w.x.wval f)

def QuietThrough (f : α → Ainf p) (k : ℕ) : Prop :=
  ∀ (F : Frame S) (U : Set F.M), IsCell U → PosBand U →
    ∃ h > 0, W.Deep k h (w.proj F U f)

def Quiet {X : Type*} (f : α → X) : Prop :=
  ∀ (l : X → Ainf p) (k : ℕ), w.QuietThrough (l ∘ f) k

def Xi (n : ℕ) (F : Frame S) (U : Set F.M) (f : α → Ainf p) : Prop :=
  W.scalar w.M.A (W.xi p) ^ n ∣ w.proj F U f

variable {X Y : Type*}

/-- Persistence on a signal. -/
structure Carries (f : α → X) (w' : World S p β) (g : β → X) : Prop where
  zero (F : Frame S) (U : Set F.M) : IsCell U → HBd U → ∀ (l : X → Ainf p),
    w.proj F U (l ∘ f) = 0 → w'.proj F U (l ∘ g) = 0
  xi (n : ℕ) (F : Frame S) (U : Set F.M) : IsCell U → HBd U → ∀ (l : X → Ainf p),
    w.Xi n F U (l ∘ f) → w'.Xi n F U (l ∘ g)


lemma Carries.refl (f : α → X) : w.Carries f w f :=
  ⟨fun _ _ _ _ _ => id, fun _ _ _ _ _ _ => id⟩

variable {w} {w' : World S p β} {w'' : World S p γ}
    {f : α → X} {g : β → X} {h : γ → X}

lemma Carries.trans (h₁ : w.Carries f w' g) (h₂ : w'.Carries g w'' h) :
    w.Carries f w'' h where
  zero F U a b l := (h₂.zero F U a b l) ∘ h₁.zero F U a b l
  xi n F U a b l := (h₂.xi n F U a b l) ∘ h₁.xi n F U a b l

lemma Carries.comp (h : w.Carries f w' g) (t : X → Y) :
    w.Carries (t ∘ f) w' (t ∘ g) where
  zero F U a b l := h.zero F U a b (l ∘ t)
  xi n F U a b l := h.xi n F U a b (l ∘ t)

end World

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end
-- === END OAI.NumberTheory.RankCircuits.World ===

-- === BEGIN OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev ===
section
/-!
# Qualitative Chebotarev input for activation

Activation (the manuscript's `r:boost` and choice of auxiliary split prime)
uses a consequence of the qualitative Chebotarev asymptotic for the fixed
Galois extension. In the `band` statement only the lower bound is needed.
No uniformity in the band (hence none in e.g. digit count).

See `ChebotarevProof` for the derivation from `FrobAnalytic`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter
open scoped Topology

structure Chebotarev (K : Type*) [Field K] [NumberField K] : Prop where
  band (g : Gal(K/ℚ)) (B : Band) {c : ℝ} :
    c < B.logLength / Module.finrank ℚ K →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s (primeWeight g)
  auxPrime :
    ∀ᶠ m : ℝ in atTop, ∃ p : Nat.Primes,
      m ^ 2 ≤ Real.log p.val ∧ Real.log p.val ≤ 2 * m ^ 2 ∧ Splits K p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
-- === END OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev ===

-- === BEGIN OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess ===
section
/-!
# Prime excess
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Prime excess at a regular scale (equation a:excess).
`h` is the *inverse* of the selected arithmetic Frobenius.
The weight already includes `(p-1)/p^2 * log p`. -/
def Scale.Excess {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    (s : Scale q P) (h : Gal(K/ℚ)) : Prop :=
  BandExcess s.b s.m q s.H s.core (Module.finrank ℚ K) (primeWeight h⁻¹)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
-- === END OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess ===

end Conjectures.Bsd.ShaAvInitialBaseV1
