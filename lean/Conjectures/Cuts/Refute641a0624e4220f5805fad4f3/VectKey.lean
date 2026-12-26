import Mathlib

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectKey

open scoped BigOperators Classical

structure FList where
  val : List ℕ+
  deriving DecidableEq

namespace FList

instance : Zero FList := ⟨⟨[]⟩⟩

lemma ext {a b : FList} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

@[simp] lemma zero_val : (0 : FList).val = [] := rfl

def listProd : List ℕ+ → ℕ
  | [] => 1
  | n :: ns => n.val * listProd ns

lemma listProd_pos : ∀ L : List ℕ+, 0 < listProd L
  | [] => Nat.one_pos
  | n :: ns => Nat.mul_pos n.pos (listProd_pos ns)

lemma listProd_append : ∀ L1 L2 : List ℕ+, listProd (L1 ++ L2) = listProd L1 * listProd L2
  | [], L2 => (one_mul _).symm
  | n :: ns, L2 => by simp [listProd, listProd_append ns L2, mul_assoc]

@[simp] lemma listProd_nil : listProd [] = 1 := rfl
@[simp] lemma listProd_singleton (n : ℕ+) : listProd [n] = n.val := mul_one n.val

end FList

abbrev KeyData : Type 0 := List ℝ →₀ FList

namespace KeyData

def mulData (f g : KeyData) : KeyData :=
  Finsupp.zipWith (fun a b => ⟨a.val ++ b.val⟩) rfl f g

@[simp] lemma mulData_apply (f g : KeyData) (l : List ℝ) :
    (mulData f g l).val = (f l).val ++ (g l).val := rfl

instance : Monoid KeyData where
  one := 0
  mul := mulData
  one_mul f := by ext l; apply FList.ext; change ([] ++ (f l).val) = (f l).val; simp
  mul_one f := by ext l; apply FList.ext; change ((f l).val ++ []) = (f l).val; simp
  mul_assoc f g h := by ext l; apply FList.ext; change (((f l).val ++ (g l).val) ++ (h l).val) = ((f l).val ++ ((g l).val ++ (h l).val)); exact List.append_assoc _ _ _

@[simp] lemma one_apply (l : List ℝ) : (1 : KeyData) l = 0 := rfl
@[simp] lemma mul_apply_val (f g : KeyData) (l : List ℝ) :
    ((f * g) l).val = (f l).val ++ (g l).val := rfl

def tagData (f : KeyData) (r : ℝ) : KeyData where
  support := f.support.image (r :: ·)
  toFun l := match l with
    | t :: rest => if t = r then f rest else 0
    | [] => 0
  mem_support_toFun l := by
    cases l with
    | nil => simp
    | cons t rest =>
      simp only [Finset.mem_image, List.cons.injEq, Finsupp.mem_support_iff, ne_eq]
      constructor
      · rintro ⟨k, hk, rfl, rfl⟩; simpa using hk
      · intro h
        by_cases ht : t = r
        · subst ht; exact ⟨rest, by simpa using h, rfl, rfl⟩
        · simp [ht] at h

@[simp] lemma tagData_nil (f : KeyData) (r : ℝ) : tagData f r [] = 0 := rfl

@[simp] lemma tagData_cons_eq (f : KeyData) (r : ℝ) (rest : List ℝ) :
    tagData f r (r :: rest) = f rest := by
  simp [tagData]

lemma tagData_cons_ne (f : KeyData) {r t : ℝ} (h : t ≠ r) (rest : List ℝ) :
    tagData f r (t :: rest) = 0 := by
  simp [tagData, h]

lemma tagData_commute (f g : KeyData) {r s : ℝ} (h : r ≠ s) :
    tagData f r * tagData g s = tagData g s * tagData f r := by
  ext l
  apply FList.ext
  cases l with
  | nil => simp
  | cons t rest =>
    by_cases hr : t = r
    · subst hr
      rw [mul_apply_val, mul_apply_val, tagData_cons_eq, tagData_cons_ne g h]
      simp
    · by_cases hs : t = s
      · subst hs
        rw [mul_apply_val, mul_apply_val, tagData_cons_ne f (Ne.symm h), tagData_cons_eq]
        simp
      · rw [mul_apply_val, mul_apply_val, tagData_cons_ne f hr, tagData_cons_ne g hs]

def singleData (n : ℕ+) : KeyData :=
  Finsupp.single [] ⟨[n]⟩

@[simp] lemma singleData_nil (n : ℕ+) : singleData n [] = ⟨[n]⟩ := by
  simp [singleData]

lemma singleData_ne_nil (n : ℕ+) {l : List ℝ} (hl : l ≠ []) : singleData n l = 0 :=
  Finsupp.single_eq_of_ne hl

end KeyData

abbrev Key : Type 0 := Option KeyData

namespace Key

def mulKey : Key → Key → Key
  | some f, some g => some (f * g)
  | _, _ => none

instance : Monoid Key where
  one := some 1
  mul := mulKey
  one_mul a := by cases a with | none => rfl | some f => exact congrArg some (MulOneClass.one_mul f)
  mul_one a := by cases a with | none => rfl | some f => exact congrArg some (MulOneClass.mul_one f)
  mul_assoc a b c := by cases a with | none => rfl | some f => cases b with | none => rfl | some g => cases c with | none => rfl | some h => exact congrArg some (Semigroup.mul_assoc f g h)

@[simp] lemma none_mul (a : Key) : (none : Key) * a = none := by cases a <;> rfl
@[simp] lemma mul_none (a : Key) : a * (none : Key) = none := by cases a <;> rfl
@[simp] lemma some_mul_some (f g : KeyData) :
    (some f : Key) * (some g : Key) = some (f * g) := rfl

def tag : Key → ℝ → Key
  | none, _ => none
  | some f, r => some (KeyData.tagData f r)

lemma tag_commute (a b : Key) {r s : ℝ} (h : r ≠ s) :
    tag a r * tag b s = tag b s * tag a r := by
  cases a with
  | none => simp [tag]
  | some f =>
    cases b with
    | none => simp [tag]
    | some g =>
      change some (KeyData.tagData f r * KeyData.tagData g s) =
        some (KeyData.tagData g s * KeyData.tagData f r)
      rw [KeyData.tagData_commute f g h]

abbrev DataBasis (f : KeyData) : Type 0 :=
  ∀ l : List ℝ, Fin (FList.listProd (f l).val)

def dataBasisEquivSupport (f : KeyData) :
    DataBasis f ≃ ∀ l : f.support, Fin (FList.listProd (f l.1).val) where
  toFun x l := x l.1
  invFun y l :=
    if h : l ∈ f.support then y ⟨l, h⟩
    else Fin.cast (by rw [Finsupp.notMem_support_iff.mp h]; rfl) (0 : Fin 1)
  left_inv x := by
    funext l
    by_cases h : l ∈ f.support
    · simp [h]
    · simp only [dif_neg h]
      have h1 : FList.listProd (f l).val = 1 := by
        rw [Finsupp.notMem_support_iff.mp h]; rfl
      ext
      have hx : (x l).val < 1 := lt_of_lt_of_eq (x l).isLt h1
      change 0 = (x l).val
      omega
  right_inv y := by
    funext ⟨l, hl⟩
    simp [hl]

instance instFintypeDataBasis (f : KeyData) : Fintype (DataBasis f) :=
  Fintype.ofEquiv _ (dataBasisEquivSupport f).symm

instance instDecidableEqDataBasis (f : KeyData) : DecidableEq (DataBasis f) :=
  (dataBasisEquivSupport f).decidableEq

instance instNonemptyDataBasis (f : KeyData) : Nonempty (DataBasis f) :=
  ⟨fun l => ⟨0, FList.listProd_pos _⟩⟩

abbrev Basis : Key → Type 0
  | none => PEmpty
  | some f => DataBasis f

instance instFintypeBasis : (k : Key) → Fintype (Basis k)
  | none => inferInstanceAs (Fintype PEmpty)
  | some f => instFintypeDataBasis f

instance instDecidableEqBasis : (k : Key) → DecidableEq (Basis k)
  | none => inferInstanceAs (DecidableEq PEmpty)
  | some f => instDecidableEqDataBasis f

def dim (k : Key) : ℕ := Fintype.card (Basis k)

lemma dim_none : dim none = 0 := by change Fintype.card PEmpty = 0; exact Fintype.card_eq_zero

lemma dim_some_pos (f : KeyData) : 0 < dim (some f) :=
  Fintype.card_pos

lemma dim_eq_zero_iff (k : Key) : dim k = 0 ↔ k = none := by
  cases k with
  | none => simp [dim_none]
  | some f =>
    have hp := dim_some_pos f
    simp [hp.ne']

lemma dim_one : dim 1 = 1 := by
  change Fintype.card (DataBasis 1) = 1
  have hu : Unique (DataBasis 1) :=
    { default := fun _ => ⟨0, Nat.one_pos⟩
      uniq := fun x => by
        funext l
        ext
        have hx := (x l).isLt
        change (x l).val < 1 at hx
        change (x l).val = 0
        omega }
  exact Fintype.card_unique

def dataKronEquiv (f g : KeyData) : DataBasis f × DataBasis g ≃ DataBasis (f * g) where
  toFun p l :=
    Fin.cast (FList.listProd_append (f l).val (g l).val).symm (finProdFinEquiv (p.1 l, p.2 l))
  invFun z :=
    (fun l => (finProdFinEquiv.symm (Fin.cast (FList.listProd_append (f l).val (g l).val) (z l))).1,
     fun l => (finProdFinEquiv.symm (Fin.cast (FList.listProd_append (f l).val (g l).val) (z l))).2)
  left_inv p := Prod.ext (funext fun l => by simp) (funext fun l => by simp)
  right_inv z := funext fun l => by
    change Fin.cast _ (finProdFinEquiv (finProdFinEquiv.symm (Fin.cast _ (z l)))) = z l
    rw [Equiv.apply_symm_apply]
    ext; rfl

def kronEquiv : (a b : Key) → Basis a × Basis b ≃ Basis (a * b)
  | none, _ =>
    { toFun := fun p => p.1.elim
      invFun := fun z => z.elim
      left_inv := fun p => p.1.elim
      right_inv := fun z => z.elim }
  | some _, none =>
    { toFun := fun p => p.2.elim
      invFun := fun z => z.elim
      left_inv := fun p => p.2.elim
      right_inv := fun z => z.elim }
  | some f, some g => dataKronEquiv f g

lemma dim_mul (a b : Key) : dim (a * b) = dim a * dim b := by
  unfold dim
  rw [← Fintype.card_prod]
  exact (Fintype.card_congr (kronEquiv a b)).symm

def onePt : Basis 1 := fun _ => ⟨0, Nat.one_pos⟩

lemma basis_one_eq (x : Basis 1) : x = onePt := by
  funext l
  ext
  have hx := (x l).isLt
  change (x l).val < 1 at hx
  change (x l).val = 0
  omega

lemma dataKronEquiv_val (f g : KeyData) (x : DataBasis f) (y : DataBasis g) (l : List ℝ) :
    (dataKronEquiv f g (x, y) l).val = (x l).val * FList.listProd (g l).val + (y l).val := by
  change ((finProdFinEquiv (x l, y l)).val) = _
  simp [finProdFinEquiv]; ring

lemma kronEquiv_one_mul (a : Key) (x : Basis a) :
    kronEquiv 1 a (onePt, x) = Equiv.cast (congrArg Basis (one_mul a).symm) x := by
  cases a with
  | none => exact x.elim
  | some f =>
    funext l
    ext
    have hcast : ∀ (g1 g2 : KeyData) (h : g1 = g2) (z : DataBasis g2) (l : List ℝ),
        ((Equiv.cast (congrArg Basis (congrArg some h.symm)) z) l).val = (z l).val := by
      rintro g1 _ rfl z l; rfl
    change (dataKronEquiv 1 f (onePt, x) l).val = ((Equiv.cast (congrArg Basis (congrArg some (one_mul f).symm)) x) l).val
    rw [dataKronEquiv_val, hcast (1 * f) f (one_mul f) x l]
    change 0 * FList.listProd (f l).val + (x l).val = (x l).val
    simp

lemma kronEquiv_mul_one (a : Key) (x : Basis a) :
    kronEquiv a 1 (x, onePt) = Equiv.cast (congrArg Basis (mul_one a).symm) x := by
  cases a with
  | none => exact x.elim
  | some f =>
    funext l
    ext
    have hcast : ∀ (g1 g2 : KeyData) (h : g1 = g2) (z : DataBasis g2) (l : List ℝ),
        ((Equiv.cast (congrArg Basis (congrArg some h.symm)) z) l).val = (z l).val := by
      rintro g1 _ rfl z l; rfl
    change (dataKronEquiv f 1 (x, onePt) l).val = ((Equiv.cast (congrArg Basis (congrArg some (mul_one f).symm)) x) l).val
    rw [dataKronEquiv_val, hcast (f * 1) f (mul_one f) x l]
    change (x l).val * 1 + 0 = (x l).val
    simp

lemma kronEquiv_assoc (a b c : Key) (x : Basis a) (y : Basis b) (z : Basis c) :
    Equiv.cast (congrArg Basis (mul_assoc a b c))
      (kronEquiv (a * b) c (kronEquiv a b (x, y), z)) =
    kronEquiv a (b * c) (x, kronEquiv b c (y, z)) := by
  cases a with
  | none => exact x.elim
  | some f =>
    cases b with
    | none => exact y.elim
    | some g =>
      cases c with
      | none => exact z.elim
      | some h =>
        funext l
        ext
        have hcast : ∀ (k1 k2 : KeyData) (hk : k1 = k2) (w : DataBasis k1) (l : List ℝ),
            ((Equiv.cast (congrArg Basis (congrArg some hk)) w) l).val = (w l).val := by
          rintro k1 _ rfl w l; rfl
        change ((Equiv.cast (congrArg Basis (congrArg some (mul_assoc f g h))) (dataKronEquiv (f * g) h (dataKronEquiv f g (x, y), z))) l).val =
          (dataKronEquiv f (g * h) (x, dataKronEquiv g h (y, z)) l).val
        rw [hcast ((f * g) * h) (f * (g * h)) (mul_assoc f g h) _ l, dataKronEquiv_val, dataKronEquiv_val, dataKronEquiv_val, dataKronEquiv_val]
        change ((x l).val * FList.listProd (g l).val + (y l).val) * FList.listProd (h l).val + (z l).val =
          (x l).val * FList.listProd ((g l).val ++ (h l).val) +
            ((y l).val * FList.listProd (h l).val + (z l).val)
        rw [FList.listProd_append]
        ring

def braidEquiv (a b : Key) : Basis (a * b) ≃ Basis (b * a) :=
  (kronEquiv a b).symm.trans ((Equiv.prodComm (Basis a) (Basis b)).trans (kronEquiv b a))

@[simp] lemma braidEquiv_kron (a b : Key) (x : Basis a) (y : Basis b) :
    braidEquiv a b (kronEquiv a b (x, y)) = kronEquiv b a (y, x) := by
  simp [braidEquiv]

@[simp] lemma braidEquiv_braidEquiv (a b : Key) (z : Basis (b * a)) :
    braidEquiv a b (braidEquiv b a z) = z := by
  obtain ⟨⟨y, x⟩, rfl⟩ := (kronEquiv b a).surjective z
  simp

lemma braidEquiv_tag_apart (a b : Key) {r s : ℝ} (h : r ≠ s)
    (z : Basis (tag a r * tag b s)) :
    braidEquiv (tag a r) (tag b s) z =
      Equiv.cast (congrArg Basis (tag_commute a b h)) z := by
  cases a with
  | none => exact z.elim
  | some f =>
    cases b with
    | none => exact z.elim
    | some g =>
      obtain ⟨⟨x, y⟩, rfl⟩ := (kronEquiv (tag (some f) r) (tag (some g) s)).surjective z
      rw [braidEquiv_kron]
      funext l
      ext
      have hcast : ∀ (k1 k2 : KeyData) (hk : k1 = k2) (w : DataBasis k1) (l : List ℝ),
          ((Equiv.cast (congrArg Basis (congrArg some hk)) w) l).val = (w l).val := by
        rintro k1 _ rfl w l; rfl
      change DataBasis (KeyData.tagData f r) at x
      change DataBasis (KeyData.tagData g s) at y
      change (dataKronEquiv (KeyData.tagData g s) (KeyData.tagData f r) (y, x) l).val =
        ((Equiv.cast (congrArg Basis (congrArg some (KeyData.tagData_commute f g h))) (dataKronEquiv (KeyData.tagData f r) (KeyData.tagData g s) (x, y))) l).val
      rw [hcast _ _ (KeyData.tagData_commute f g h) _ l, dataKronEquiv_val, dataKronEquiv_val]
      cases l with
      | nil =>
        have hx : (x []).val = 0 := by have := (x []).isLt; simp [KeyData.tagData_nil] at this; omega
        have hy : (y []).val = 0 := by have := (y []).isLt; simp [KeyData.tagData_nil] at this; omega
        simp [hx, hy]
      | cons t rest =>
        by_cases hr : t = r
        · subst hr
          have hgp : FList.listProd (KeyData.tagData g s (t :: rest)).val = 1 := by
            rw [KeyData.tagData_cons_ne g h rest]; rfl
          have hy : (y (t :: rest)).val = 0 := by
            have := lt_of_lt_of_eq (y (t :: rest)).isLt hgp; omega
          rw [hy, zero_mul, zero_add, add_zero, hgp, mul_one]
        · have hfp : FList.listProd (KeyData.tagData f r (t :: rest)).val = 1 := by
            rw [KeyData.tagData_cons_ne f hr rest]; rfl
          have hx : (x (t :: rest)).val = 0 := by
            have := lt_of_lt_of_eq (x (t :: rest)).isLt hfp; omega
          rw [hx, zero_mul, zero_add, add_zero, hfp, mul_one]

def enterEquiv : (a : Key) → (r : ℝ) → Basis a ≃ Basis (tag a r)
  | none, _ => Equiv.refl PEmpty
  | some f, r =>
    { toFun := fun x l => match l with
        | [] => Fin.cast (by simp) (0 : Fin 1)
        | t :: rest =>
          if h : t = r then
            Fin.cast (by subst h; simp) (x rest)
          else
            Fin.cast (by rw [KeyData.tagData_cons_ne f h]; rfl) (0 : Fin 1)
      invFun := fun y rest => Fin.cast (by simp) (y (r :: rest))
      left_inv := fun x => by
        funext rest; ext; simp
      right_inv := fun y => by
        funext l
        cases l with
        | nil =>
          ext; have := (y []).isLt; simp [KeyData.tagData_nil] at this; change 0 = _; omega
        | cons t rest =>
          by_cases h : t = r
          · subst h; ext; simp
          · ext
            simp only [dif_neg h, Fin.coe_cast, Fin.val_zero]
            have h1 : FList.listProd (KeyData.tagData f r (t :: rest)).val = 1 := by
              rw [KeyData.tagData_cons_ne f h]; rfl
            have hy : (y (t :: rest)).val < 1 := lt_of_lt_of_eq (y (t :: rest)).isLt h1
            omega }

def singleEquiv (n : ℕ+) : Basis (some (KeyData.singleData n)) ≃ Fin n.val where
  toFun x := Fin.cast (by simp) (x [])
  invFun i l :=
    if h : l = [] then Fin.cast (by subst h; simp) i
    else Fin.cast (by rw [KeyData.singleData_ne_nil n h]; rfl) (0 : Fin 1)
  left_inv x := by
    funext l
    by_cases h : l = []
    · subst h; ext; simp
    · ext
      simp only [dif_neg h, Fin.coe_cast, Fin.val_zero]
      have h1 : FList.listProd (KeyData.singleData n l).val = 1 := by
        rw [KeyData.singleData_ne_nil n h]; rfl
      have hx : (x l).val < 1 := lt_of_lt_of_eq (x l).isLt h1
      omega
  right_inv i := by ext; simp

def ofNat (n : ℕ) : Key :=
  if h : n = 0 then none else some (KeyData.singleData ⟨n, Nat.pos_of_ne_zero h⟩)

def ofNatEquiv (n : ℕ) : Basis (ofNat n) ≃ Fin n := by
  unfold ofNat
  split_ifs with h
  · subst h
    exact { toFun := fun x => x.elim, invFun := fun i => Fin.elim0 i,
            left_inv := fun x => x.elim, right_inv := fun i => Fin.elim0 i }
  · exact singleEquiv ⟨n, Nat.pos_of_ne_zero h⟩

def plus (a b : Key) : Key := ofNat (dim a + dim b)

def plusEquiv (a b : Key) : Basis a ⊕ Basis b ≃ Basis (plus a b) :=
  ((Equiv.sumCongr (Fintype.equivFin (Basis a)) (Fintype.equivFin (Basis b))).trans
    finSumFinEquiv).trans (ofNatEquiv (dim a + dim b)).symm

def sub (a : Key) (W : Submodule ℝ (Basis a → ℝ)) : Key :=
  if W = ⊤ then a else ofNat (Module.finrank ℝ W)

def quot (a : Key) (W : Submodule ℝ (Basis a → ℝ)) : Key :=
  if W = ⊥ then a else ofNat (Module.finrank ℝ ((Basis a → ℝ) ⧸ W))

@[simp] lemma sub_top (a : Key) : sub a ⊤ = a := by simp [sub]
@[simp] lemma quot_bot (a : Key) : quot a ⊥ = a := by simp [quot]

end Key

/-! ### Free Shape Label Quotient `Lab` -/

inductive Word : Key → Type 1
  | one : Word 1
  | mul {a b : Key} : Word a → Word b → Word (a * b)
  | zero : Word none
  | plus {a b : Key} : Word a → Word b → Word (Key.plus a b)
  | tag {a : Key} : Word a → (r : ℝ) → Word (Key.tag a r)
  | sub {a : Key} : Word a → (W : Submodule ℝ (Key.Basis a → ℝ)) → Word (Key.sub a W)
  | quot {a : Key} : Word a → (W : Submodule ℝ (Key.Basis a → ℝ)) → Word (Key.quot a W)

abbrev RawLab : Type 1 := Σ k : Key, Word k

inductive Rel : RawLab → RawLab → Prop
  | refl (x : RawLab) : Rel x x
  | symm {x y : RawLab} : Rel x y → Rel y x
  | trans {x y z : RawLab} : Rel x y → Rel y z → Rel x z
  | one_mul {k : Key} (a : Word k) : Rel ⟨1 * k, Word.mul Word.one a⟩ ⟨k, a⟩
  | mul_one {k : Key} (a : Word k) : Rel ⟨k * 1, Word.mul a Word.one⟩ ⟨k, a⟩
  | mul_assoc {k1 k2 k3 : Key} (a : Word k1) (b : Word k2) (c : Word k3) :
      Rel ⟨(k1 * k2) * k3, Word.mul (Word.mul a b) c⟩ ⟨k1 * (k2 * k3), Word.mul a (Word.mul b c)⟩
  | mul_congr {k1 k1' k2 k2' : Key} {a1 : Word k1} {a2 : Word k1'} {b1 : Word k2} {b2 : Word k2'} :
      Rel ⟨k1, a1⟩ ⟨k1', a2⟩ → Rel ⟨k2, b1⟩ ⟨k2', b2⟩ →
      Rel ⟨k1 * k2, Word.mul a1 b1⟩ ⟨k1' * k2', Word.mul a2 b2⟩
  | plus_congr {k1 k1' k2 k2' : Key} {a1 : Word k1} {a2 : Word k1'} {b1 : Word k2} {b2 : Word k2'} :
      Rel ⟨k1, a1⟩ ⟨k1', a2⟩ → Rel ⟨k2, b1⟩ ⟨k2', b2⟩ →
      Rel ⟨Key.plus k1 k2, Word.plus a1 b1⟩ ⟨Key.plus k1' k2', Word.plus a2 b2⟩
  | tag_congr {k1 k1' : Key} {a1 : Word k1} {a2 : Word k1'} (r : ℝ) :
      Rel ⟨k1, a1⟩ ⟨k1', a2⟩ → Rel ⟨Key.tag k1 r, Word.tag a1 r⟩ ⟨Key.tag k1' r, Word.tag a2 r⟩
  | sub_congr {k : Key} {a1 a2 : Word k} (W : Submodule ℝ (Key.Basis k → ℝ)) :
      Rel ⟨k, a1⟩ ⟨k, a2⟩ → Rel ⟨Key.sub k W, Word.sub a1 W⟩ ⟨Key.sub k W, Word.sub a2 W⟩
  | quot_congr {k : Key} {a1 a2 : Word k} (W : Submodule ℝ (Key.Basis k → ℝ)) :
      Rel ⟨k, a1⟩ ⟨k, a2⟩ → Rel ⟨Key.quot k W, Word.quot a1 W⟩ ⟨Key.quot k W, Word.quot a2 W⟩
  | eq_zero (a : Word none) : Rel ⟨none, a⟩ ⟨none, Word.zero⟩
  | commute_tag {k1 k2 : Key} (a : Word k1) (b : Word k2) {r s : ℝ} (h : r ≠ s) :
      Rel ⟨Key.tag k1 r * Key.tag k2 s, Word.mul (Word.tag a r) (Word.tag b s)⟩
          ⟨Key.tag k2 s * Key.tag k1 r, Word.mul (Word.tag b s) (Word.tag a r)⟩
  | sub_top {k : Key} (a : Word k) : Rel ⟨Key.sub k ⊤, Word.sub a ⊤⟩ ⟨k, a⟩
  | quot_bot {k : Key} (a : Word k) : Rel ⟨Key.quot k ⊥, Word.quot a ⊥⟩ ⟨k, a⟩

lemma Rel.key_eq {x y : RawLab} (h : Rel x y) : x.1 = y.1 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | one_mul _ => exact MulOneClass.one_mul _
  | mul_one _ => exact MulOneClass.mul_one _
  | mul_assoc _ _ _ => exact Semigroup.mul_assoc _ _ _
  | mul_congr _ _ ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2
  | plus_congr _ _ ih1 ih2 => exact congrArg₂ Key.plus ih1 ih2
  | tag_congr r _ ih => exact congrArg (fun k => Key.tag k r) ih
  | sub_congr _ _ => rfl
  | quot_congr _ _ => rfl
  | eq_zero _ => rfl
  | commute_tag _ _ h => exact Key.tag_commute _ _ h
  | sub_top _ => exact Key.sub_top _
  | quot_bot _ => exact Key.quot_bot _

abbrev Lab : Type 1 := Quot Rel

namespace Lab

def mk (x : RawLab) : Lab := Quot.mk Rel x

def key : Lab → Key := Quot.lift Sigma.fst (fun _ _ h => h.key_eq)

@[simp] lemma key_mk (x : RawLab) : key (mk x) = x.1 := rfl

def one : Lab := mk ⟨1, Word.one⟩
def zero : Lab := mk ⟨none, Word.zero⟩

def mul : Lab → Lab → Lab :=
  Quot.map₂ (fun x y => ⟨x.1 * y.1, Word.mul x.2 y.2⟩)
    (fun _ _ _ h => Rel.mul_congr (Rel.refl _) h)
    (fun _ _ _ h => Rel.mul_congr h (Rel.refl _))

def plus : Lab → Lab → Lab :=
  Quot.map₂ (fun x y => ⟨Key.plus x.1 y.1, Word.plus x.2 y.2⟩)
    (fun _ _ _ h => Rel.plus_congr (Rel.refl _) h)
    (fun _ _ _ h => Rel.plus_congr h (Rel.refl _))

def tag (X : Lab) (r : ℝ) : Lab :=
  Quot.map (fun x : RawLab => (⟨Key.tag x.1 r, Word.tag x.2 r⟩ : RawLab))
    (fun _ _ h => Rel.tag_congr r h) X

def sub : (X : Lab) → Submodule ℝ (Key.Basis (key X) → ℝ) → Lab :=
  Quot.rec
    (motive := fun X => Submodule ℝ (Key.Basis (key X) → ℝ) → Lab)
    (fun x W => mk ⟨Key.sub x.1 W, Word.sub x.2 W⟩)
    (by
      rintro ⟨kx, ax⟩ ⟨ky, ay⟩ h
      have hk : kx = ky := h.key_eq
      have hheq : HEq
          (fun W : Submodule ℝ (Key.Basis kx → ℝ) => mk ⟨Key.sub kx W, Word.sub ax W⟩)
          (fun W : Submodule ℝ (Key.Basis ky → ℝ) => mk ⟨Key.sub ky W, Word.sub ay W⟩) := by
        subst hk
        exact heq_of_eq (funext fun W => Quot.sound (Rel.sub_congr W h))
      have hnd : ∀ {α : Type 1} {P : α → Type 1} {a b : α} (e : a = b) (v : P a), @Eq.ndrec α a P v b e ≍ v := by
        rintro _ _ _ _ rfl _; exact HEq.rfl
      exact eq_of_heq (HEq.trans (hnd (P := fun X : Lab => Submodule ℝ (Key.Basis (key X) → ℝ) → Lab) (Quot.sound h) _) hheq))

def quot : (X : Lab) → Submodule ℝ (Key.Basis (key X) → ℝ) → Lab :=
  Quot.rec
    (motive := fun X => Submodule ℝ (Key.Basis (key X) → ℝ) → Lab)
    (fun x W => mk ⟨Key.quot x.1 W, Word.quot x.2 W⟩)
    (by
      rintro ⟨kx, ax⟩ ⟨ky, ay⟩ h
      have hk : kx = ky := h.key_eq
      have hheq : HEq
          (fun W : Submodule ℝ (Key.Basis kx → ℝ) => mk ⟨Key.quot kx W, Word.quot ax W⟩)
          (fun W : Submodule ℝ (Key.Basis ky → ℝ) => mk ⟨Key.quot ky W, Word.quot ay W⟩) := by
        subst hk
        exact heq_of_eq (funext fun W => Quot.sound (Rel.quot_congr W h))
      have hnd : ∀ {α : Type 1} {P : α → Type 1} {a b : α} (e : a = b) (v : P a), @Eq.ndrec α a P v b e ≍ v := by
        rintro _ _ _ _ rfl _; exact HEq.rfl
      exact eq_of_heq (HEq.trans (hnd (P := fun X : Lab => Submodule ℝ (Key.Basis (key X) → ℝ) → Lab) (Quot.sound h) _) hheq))

instance : Monoid Lab where
  one := one
  mul := mul
  one_mul X := Quot.inductionOn X fun ⟨_, a⟩ => Quot.sound (Rel.one_mul a)
  mul_one X := Quot.inductionOn X fun ⟨_, a⟩ => Quot.sound (Rel.mul_one a)
  mul_assoc X Y Z :=
    Quot.inductionOn X fun ⟨_, a⟩ =>
    Quot.inductionOn Y fun ⟨_, b⟩ =>
    Quot.inductionOn Z fun ⟨_, c⟩ => Quot.sound (Rel.mul_assoc a b c)

@[simp] lemma key_one : key 1 = 1 := rfl
@[simp] lemma key_zero : key zero = none := rfl
@[simp] lemma key_mul (X Y : Lab) : key (X * Y) = key X * key Y :=
  Quot.inductionOn X fun _ => Quot.inductionOn Y fun _ => rfl
@[simp] lemma key_plus (X Y : Lab) : key (plus X Y) = Key.plus (key X) (key Y) :=
  Quot.inductionOn X fun _ => Quot.inductionOn Y fun _ => rfl
@[simp] lemma key_tag (X : Lab) (r : ℝ) : key (tag X r) = Key.tag (key X) r :=
  Quot.inductionOn X fun _ => rfl
@[simp] lemma key_sub (X : Lab) (W : Submodule ℝ (Key.Basis (key X) → ℝ)) :
    key (sub X W) = Key.sub (key X) W :=
  Quot.inductionOn X (fun _ _ => rfl) W
@[simp] lemma key_quot (X : Lab) (W : Submodule ℝ (Key.Basis (key X) → ℝ)) :
    key (quot X W) = Key.quot (key X) W :=
  Quot.inductionOn X (fun _ _ => rfl) W

lemma eq_zero_of_key_none {X : Lab} (h : key X = none) : X = zero := by
  refine Quot.inductionOn X (fun ⟨k, a⟩ hk => ?_) h
  change k = none at hk
  subst hk
  exact Quot.sound (Rel.eq_zero a)

lemma commute_tag (X Y : Lab) {r s : ℝ} (h : r ≠ s) :
    tag X r * tag Y s = tag Y s * tag X r :=
  Quot.inductionOn X fun ⟨_, a⟩ =>
  Quot.inductionOn Y fun ⟨_, b⟩ => Quot.sound (Rel.commute_tag a b h)

@[simp] lemma sub_top (X : Lab) : sub X ⊤ = X :=
  Quot.inductionOn X fun ⟨_, a⟩ => Quot.sound (Rel.sub_top a)

@[simp] lemma quot_bot (X : Lab) : quot X ⊥ = X :=
  Quot.inductionOn X fun ⟨_, a⟩ => Quot.sound (Rel.quot_bot a)

end Lab
end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectKey
