import Conjectures.Liuxiv.GeneralLinearLastColumn
noncomputable section
namespace Liuxiv.GeneralLinearWhittakerCosets
open Matrix GeneralLinearLastColumn UnitriangularWhittakerCharacter
open UnitriangularColumnExtension

variable {n : ℕ} {R F : Type*} [CommRing R] [Field F]

def lastRow (a : GL (Fin (n+1)) R) : Fin (n+1) → R := a.val (Fin.last n)

theorem lastRow_mul (a b t : GL (Fin (n+1)) R) (hab : lastRow a = lastRow b) :
    lastRow (a*t) = lastRow (b*t) := by
  funext j
  unfold lastRow at *
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * t.val i j) (congrFun hab i)

theorem lastRow_cancel (a b : GL (Fin (n+1)) R) (hab : lastRow a = lastRow b) :
    lastRow (a*b⁻¹) = lastRow 1 := by
  rw [lastRow_mul a b b⁻¹ hab, mul_inv_cancel]

theorem lastRow_inv (a : GL (Fin (n+1)) R) (ha : lastRow a = lastRow 1) :
    lastRow a⁻¹ = lastRow 1 := by
  simpa only [one_mul] using lastRow_cancel 1 a ha.symm

theorem lastRow_ne [Nontrivial R] (a : GL (Fin (n+1)) R) : lastRow a ≠ 0 := by
  intro hz
  have h : (a.val * (a⁻¹).val) (Fin.last n) (Fin.last n) = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    exact mul_eq_zero_of_left (congrFun hz j) _
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq] at h
  exact one_ne_zero h

theorem lastRow_upper (a : upper (n+1) R) : lastRow a.val = lastRow 1 := by
  funext j
  change a.val.val (Fin.last n) j = (1 : Matrix (Fin (n+1)) (Fin (n+1)) R) (Fin.last n) j
  induction j using Fin.lastCases with
  | last => rw [a.property.2, Matrix.one_apply_eq]
  | cast j => rw [last_row, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne']

theorem lastRow_grow (a : GL (Fin n) R) : lastRow (grow a) = lastRow 1 := by
  funext j
  unfold lastRow
  rw [grow_val, Units.val_one]
  induction j using Fin.lastCases with
  | last => rw [append_diag, Matrix.one_apply_eq]
  | cast j => rw [last_append, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne']

theorem lastRow_grow_mul (a : GL (Fin n) R) (b : GL (Fin (n+1)) R) :
    lastRow (grow a * b) = lastRow b := by
  rw [lastRow_mul _ _ _ (lastRow_grow a), one_mul]

def minor (a : GL (Fin (n+1)) R) : Matrix (Fin n) (Fin n) R :=
  a.val.submatrix Fin.castSucc Fin.castSucc

theorem minor_mul (a b : GL (Fin (n+1)) R) (hb : lastRow b = lastRow 1) :
    minor (a*b) = minor a * minor b := by
  ext i j
  have hz := congrFun hb j.castSucc
  unfold lastRow at hz
  rw [Units.val_one, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne'] at hz
  change (a.val * b.val) i.castSucc j.castSucc = _
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hz, mul_zero, add_zero, Matrix.mul_apply]
  rfl

theorem minor_one : minor (1 : GL (Fin (n+1)) R) = 1 := by
  ext i j
  simp [minor, Matrix.one_apply]

def upperLeft (a : GL (Fin (n+1)) R) (ha : lastRow a = lastRow 1) : GL (Fin n) R :=
  ⟨minor a,minor a⁻¹,by rw [← minor_mul _ _ (lastRow_inv a ha),mul_inv_cancel,minor_one],
    by rw [← minor_mul _ _ ha,inv_mul_cancel,minor_one]⟩

theorem decompose (a : GL (Fin (n+1)) R) (ha : lastRow a = lastRow 1) :
    ∃ (x : V n R) (b : GL (Fin n) R), a = insertCol x * grow b := by
  let x : V n R := fun i => Multiplicative.ofAdd (a.val i.castSucc (Fin.last n))
  refine ⟨x, upperLeft a ha, Units.ext ?_⟩
  ext i j
  rw [Units.val_mul, grow_val, Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last =>
    have he := congrFun ha j
    unfold lastRow at he
    rw [he, Units.val_one]
    induction j using Fin.lastCases with
    | last => simp [last_insert, insert_diag, append_diag]
    | cast j => simp [last_insert, last_append, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [append_last, append_diag, insert_last, x]
    | cast j => simp [append_cast, last_append, insert_cast, Matrix.one_apply, upperLeft, minor]

theorem grow_upper_iff (a : GL (Fin n) R) :
    grow a ∈ upper (n+1) R ↔ a ∈ upper n R := by
  constructor
  · intro h
    constructor
    · intro i j hij
      have he := h.1 (Fin.castSucc_lt_castSucc_iff.mpr (show j < i from hij))
      change (grow a).val i.castSucc j.castSucc = 0 at he
      rwa [grow_val, append_cast] at he
    · intro i
      have he := h.2 i.castSucc
      rwa [grow_val, append_cast] at he
  · intro h
    let u : upper n R := ⟨a,h⟩
    change grow u.val ∈ upper (n+1) R
    rw [grow_upper]
    exact (sectionHom u).property

abbrev Classes (n : ℕ) (R : Type*) [CommRing R] := GL (Fin n) R ⧸ upper n R

def cls (a : GL (Fin n) R) : Classes n R := QuotientGroup.mk a⁻¹

def rep (q : Classes n R) : GL (Fin n) R := q.out⁻¹

theorem cls_rep (q : Classes n R) : cls (rep q) = q := by
  unfold cls rep
  rw [inv_inv]
  exact Quotient.out_eq q

theorem cls_iff (a b : GL (Fin n) R) :
    cls a = cls b ↔ a * b⁻¹ ∈ upper n R := by
  unfold cls
  rw [QuotientGroup.eq, inv_inv]

theorem cls_eq (a : upper n R) (b : GL (Fin n) R) : cls (a.val*b) = cls b := by
  rw [cls_iff, mul_inv_cancel_right]
  exact a.property

theorem cls_insert (x : V n R) (b : GL (Fin (n+1)) R) :
    cls (insertCol x * b) = cls b := by
  rw [insert_apply, cls_eq]

theorem cls_row {a b : GL (Fin (n+1)) R} (he : cls a = cls b) :
    lastRow a = lastRow b := by
  let u : upper (n+1) R := ⟨a * b⁻¹, (cls_iff _ _).mp he⟩
  have h := lastRow_mul _ _ b (lastRow_upper u)
  change lastRow (a * b⁻¹ * b) = _ at h
  rwa [inv_mul_cancel_right, one_mul] at h

theorem cls_grow (a b : GL (Fin n) R) (t : GL (Fin (n+1)) R) :
    cls (grow a * t) = cls (grow b * t) ↔ cls a = cls b := by
  have he : grow a * t * (grow b * t)⁻¹ = grow (a * b⁻¹) := by
    rw [mul_inv_eq_iff_eq_mul, map_mul, map_inv, ← mul_assoc, inv_mul_cancel_right]
  rw [cls_iff, cls_iff, he, grow_upper_iff]

abbrev Rows (n : ℕ) (F : Type*) [Field F] := {a : Fin (n+1) → F // a ≠ 0}

theorem has_lift (b : Rows n F) :
    ∃ g : GL (Fin (n+1)) F, lastRow g = b.val := by
  obtain ⟨g,hg⟩ := exists_row b.val b.property (Fin.last n)
  exact ⟨g, funext hg⟩

def pick (b : Rows n F) : GL (Fin (n+1)) F := (has_lift b).choose

theorem lastRow_pick (b : Rows n F) : lastRow (pick b) = b.val := (has_lift b).choose_spec

def assemble (p : Rows n F × Classes n F) : Classes (n+1) F :=
  cls (grow (rep p.2) * pick p.1)

theorem assemble_cls (b : Rows n F) (a : GL (Fin n) F) :
    assemble (b,cls a) = cls (grow a * pick b) :=
  (cls_grow _ _ _).mpr (cls_rep _)

theorem assemble_injective : Function.Injective (assemble (n := n) (F := F)) := by
  rintro ⟨a,q⟩ ⟨b,t⟩ he
  change cls (grow (rep q) * pick a) = cls (grow (rep t) * pick b) at he
  have hr := cls_row he
  rw [lastRow_grow_mul, lastRow_grow_mul, lastRow_pick, lastRow_pick] at hr
  obtain rfl : a = b := Subtype.ext hr
  rw [cls_grow, cls_rep, cls_rep] at he
  rw [he]

theorem assemble_surjective : Function.Surjective (assemble (n := n) (F := F)) := by
  intro q
  let a := rep q
  let b : Rows n F := ⟨lastRow a, lastRow_ne a⟩
  obtain ⟨x,t,ht⟩ := decompose _ (lastRow_cancel a (pick b) (lastRow_pick b).symm)
  have he := mul_inv_eq_iff_eq_mul.mp ht
  refine ⟨(b, cls t), ?_⟩
  rw [assemble_cls]
  calc
    _ = cls a := by rw [he, mul_assoc, cls_insert]
    _ = q := cls_rep q

def parametrization (n : ℕ) (F : Type*) [Field F] : Rows n F × Classes n F ≃ Classes (n+1) F :=
  Equiv.ofBijective assemble ⟨assemble_injective,assemble_surjective⟩

theorem parametrization_apply (b : Rows n F) (q : Classes n F) :
    parametrization n F (b,q) = cls (grow (rep q) * pick b) := rfl

theorem row_rep (b : Rows n F) (q : Classes n F) :
    lastRow (rep (parametrization n F (b,q))) = b.val := by
  rw [parametrization_apply]
  have he := cls_row (cls_rep (cls (grow (rep q) * pick b)))
  exact he.trans ((lastRow_grow_mul _ _).trans (lastRow_pick b))

theorem cls_representation (f : GL (Fin n) R → ℂ)
    (hf : ∀ u : upper n R, ∀ a, f (u.val*a) = f a) (a : GL (Fin n) R) :
    f (rep (cls a)) = f a := by
  let u : upper n R := ⟨rep (cls a) * a⁻¹, (cls_iff _ _).mp (cls_rep _)⟩
  have he := hf u a
  change f (rep (cls a) * a⁻¹ * a) = _ at he
  rwa [inv_mul_cancel_right] at he

theorem cls_empty (a b : Classes 0 R) : a = b := by
  have he : rep a = rep b := Units.ext (Matrix.ext fun i => Fin.elim0 i)
  exact (cls_rep a).symm.trans ((congrArg cls he).trans (cls_rep b))

end Liuxiv.GeneralLinearWhittakerCosets
