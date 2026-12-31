import Conjectures.Liuxiv.GeneralLinearLastColumn
noncomputable section
namespace Liuxiv.GeneralLinearRectangularRadical

open Matrix GeneralLinearLastColumn

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (r : ℕ)

def head : V n R →* V n R :=
  MonoidHom.mk' (fun x i => if i.val < r then x i else 1)
    (fun x y => by funext i; by_cases hi : i.val < r <;> simp [hi])

theorem head_apply (x : V n R) (i : Fin n) :
    head r x i = if i.val < r then x i else 1 := rfl

theorem head_eq (x : V n R) (hr : n ≤ r) : head r x = x := by
  funext i
  simp [head_apply, i.isLt.trans_le hr]

theorem head_idem (x : V n R) : head r (head r x) = head r x := by
  funext i
  by_cases hi : i.val < r <;> simp [head_apply, hi]

theorem head_one (x : V n R) : head 0 x = 1 := by
  funext i
  simp [head_apply]

theorem head_map (u : R →+* S) (x : V n R) :
    head r (onColumn u x) = onColumn u (head r x) := by
  funext i
  by_cases hi : i.val < r <;> simp [head_apply, onColumn, hi]

theorem head_continuous [TopologicalSpace R] :
    Continuous (head r (n := n) (R := R)) := by
  apply continuous_pi
  intro i
  simp only [head_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem head_tip (x : V n R) (hr : r < n) : tip (head r x) = 0 := by
  cases n with
  | zero => omega
  | succ n => rw [tip_succ, head_apply, ite_eq_right (show ¬(Fin.last n).val < r by rw [Fin.val_last]; omega)]; rfl

theorem head_tip_mul (x y : V n R) (hr : r < n) : tip (x * head r y) = tip x := by
  cases n with
  | zero => omega
  | succ n =>
    rw [tip_succ, Pi.mul_apply, tip_succ, head_apply,
      ite_eq_right (show ¬(Fin.last n).val < r by rw [Fin.val_last]; omega), mul_one]

def inside (g : GL (Fin n) R) : Prop :=
  ∀ i j : Fin n, r ≤ i.val ∨ j.val < r → g.val i j = (1 : Matrix (Fin n) (Fin n) R) i j

theorem inside_one : inside r (1 : GL (Fin n) R) := fun _ _ _ => rfl

theorem inside_grow (g : GL (Fin n) R) (hg : inside r g) : inside r (grow g) := by
  intro i j h
  rw [grow_val]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rw [append_diag, Matrix.one_apply_eq]
    | cast j => rw [last_append, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => rw [append_last, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne]
    | cast j => rw [append_cast, hg i j h]; simp [Matrix.one_apply]

theorem inside_insert (x : V n R) (hr : r ≤ n) : inside r (insertCol (head r x)) := by
  intro i j h
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rw [insert_diag, Matrix.one_apply_eq]
    | cast j => rw [last_insert, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      have hi : ¬i.val < r := not_lt.mpr (h.resolve_right (by rw [Fin.val_last]; omega))
      rw [insert_last, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne, head_apply, ite_eq_right hi]
      rfl
    | cast j => rw [insert_cast]; simp [Matrix.one_apply]

theorem inside_map (u : R →+* S) (g : GL (Fin n) R) (hg : inside r g) :
    inside r (GeneralLinearGroup.map u g) := by
  intro i j h
  rw [GeneralLinearGroup.map_apply, hg i j h]
  simp [Matrix.one_apply]

theorem cross_zero (g t : GL (Fin n) R) (hg : inside r g) (ht : inside r t) :
    (g.val - 1) * (t.val - 1) = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val < r
  · rw [Matrix.sub_apply, hg i k (.inr hk), sub_self, zero_mul]
  · rw [Matrix.sub_apply, Matrix.sub_apply, ht k j (.inl (le_of_not_gt hk)), sub_self, mul_zero]

theorem product (g t : GL (Fin n) R) (hg : inside r g) (ht : inside r t) :
    (g*t).val = g.val + t.val - 1 := by
  have he := cross_zero r g t hg ht
  rw [sub_mul, mul_sub, one_mul, mul_one, sub_eq_zero] at he
  rw [Units.val_mul]
  exact (sub_eq_iff_eq_add.mp he).trans (by abel)

theorem inside_mul (g t : GL (Fin n) R) (hg : inside r g) (ht : inside r t) :
    inside r (g*t) := by
  intro i j h
  rw [product r g t hg ht, Matrix.sub_apply, Matrix.add_apply, hg _ _ h, ht _ _ h, add_sub_cancel_right]

theorem commute_inside (g t : GL (Fin n) R) (hg : inside r g) (ht : inside r t) :
    g*t = t*g := by
  apply Units.ext
  rw [product r g t hg ht, product r t g ht hg, add_comm g.val]

theorem inverse (g : GL (Fin n) R) (hg : inside r g) :
    (g⁻¹).val = 1 - (g.val - 1) := by
  apply Units.inv_eq_of_mul_eq_one_right
  have he := cross_zero r g g hg hg
  rw [sub_mul, one_mul, sub_eq_zero] at he
  rw [mul_sub, mul_one, he, sub_sub_cancel]

theorem inside_inv (g : GL (Fin n) R) (hg : inside r g) : inside r g⁻¹ := by
  intro i j h
  rw [inverse r g hg, Matrix.sub_apply, Matrix.sub_apply, hg i j h, sub_self, sub_zero]

def radical (r n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {g | inside r g}
  one_mem' := inside_one r
  mul_mem' := fun {g t} => inside_mul r g t
  inv_mem' := fun {g} => inside_inv r g

open UnitriangularWhittakerCharacter UnitriangularColumnExtension

theorem inside_upper (g : GL (Fin n) R) (hg : inside r g) : g ∈ upper n R := by
  constructor
  · intro i j hij
    change j < i at hij
    rw [hg i j (by omega), Matrix.one_apply_ne hij.ne']
  · intro i
    rw [hg i i (by omega), Matrix.one_apply_eq]

theorem inside_eq (g : GL (Fin n) R) (hg : inside r g) (hr : n ≤ r) : g = 1 := by
  apply Units.ext
  exact Matrix.ext fun i j => hg i j (.inr (j.isLt.trans_le hr))

theorem factor (g : GL (Fin (n+1)) R) (hg : inside r g) :
    ∃ (a : GL (Fin n) R) (x : V n R), inside r a ∧ g = insertCol (head r x) * grow a := by
  let u : upper (n+1) R := ⟨g, inside_upper r g hg⟩
  let x : V n R := fun i => Multiplicative.ofAdd (column u i)
  have hx : head r x = x := by
    funext i
    rw [head_apply]
    split_ifs with hi
    · rfl
    · apply Multiplicative.toAdd.injective
      change 0 = g.val i.castSucc (Fin.last n)
      rw [hg _ _ (.inl (not_lt.mp hi)), Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne]
  refine ⟨(drop u).val, x, ?_, ?_⟩
  · intro i j h
    change g.val i.castSucc j.castSucc = _
    rw [hg _ _ h]
    simp [Matrix.one_apply]
  · rw [hx, ← join_factor]
    exact congrArg Subtype.val (join_drop u).symm

theorem factor_iff (g : GL (Fin (n+1)) R) (hr : r ≤ n) :
    inside r g ↔ ∃ (a : GL (Fin n) R) (x : V n R), inside r a ∧
      g = insertCol (head r x) * grow a := by
  refine ⟨factor r g, ?_⟩
  rintro ⟨a, x, ha, rfl⟩
  exact inside_mul r _ _ (inside_insert r x hr) (inside_grow r a ha)

theorem splitting (g : GL (Fin n) R) (x : V n R) (i : Fin n) :
    (insertCol x * grow g).val i.castSucc (Fin.last n) = (x i).toAdd := by
  rw [Units.val_mul, grow_val, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [append_last, append_diag, insert_last]

theorem split_injective (g t : GL (Fin n) R) (x y : V n R)
    (h : insertCol x * grow g = insertCol y * grow t) : g = t ∧ x = y := by
  have he : x = y := by
    funext i
    apply Multiplicative.toAdd.injective
    rw [← splitting g, h, splitting]
  subst y
  exact ⟨grow_injective (mul_left_cancel h), rfl⟩

theorem split_exists_unique (g : GL (Fin (n+1)) R) (hg : inside r g) :
    ∃! p : GL (Fin n) R × V n R,
      inside r p.1 ∧ head r p.2 = p.2 ∧ g = insertCol p.2 * grow p.1 := by
  obtain ⟨a, x, ha, he⟩ := factor r g hg
  refine ⟨(a, head r x), ⟨ha, head_idem r x, he⟩, ?_⟩
  rintro ⟨b,y⟩ ⟨_, _, hb⟩
  obtain ⟨h₁,h₂⟩ := split_injective b a y (head r x) (hb.symm.trans he)
  exact Prod.ext h₁ h₂

theorem inside_reflect (u : R →+* S) (hu : Function.Injective u)
    (g : GL (Fin n) R) : inside r (GeneralLinearGroup.map u g) ↔ inside r g := by
  refine ⟨?_, inside_map r u g⟩
  intro h i j hij
  apply hu
  rw [← GeneralLinearGroup.map_apply, h i j hij]
  simp [Matrix.one_apply]

theorem radical_iff (g : GL (Fin n) R) : g ∈ radical r n R ↔ inside r g := Iff.rfl

theorem fixed_head (g : GL (Fin n) R) (hg : inside r g) (x : V n R) :
    act g (head r x) = head r x := by
  funext i
  apply Multiplicative.toAdd.injective
  rw [act_apply]
  conv_rhs => rw [← act_one (head r x), act_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < r
  · rw [hg i j (.inr hj)]; rfl
  · simp [head_apply, hj]

theorem central_head (g : GL (Fin n) R) (hg : inside r g) (x : V n R) :
    grow g * insertCol (head r x) = insertCol (head r x) * grow g := by
  rw [GeneralLinearLastColumn.commute, fixed_head r g hg]

theorem fixed_tail (g : GL (Fin n) R) (hg : inside r g) (x : V n R)
    (i : Fin n) (hi : r ≤ i.val) : act g x i = x i := by
  apply Multiplicative.toAdd.injective
  rw [act_apply]
  simp [fun j => hg i j (.inl hi), Matrix.one_apply]

theorem fixed_tip (g : GL (Fin n) R) (hg : inside r g) (x : V n R) :
    tip (act g x) = tip x := by
  by_cases hr : n ≤ r
  · rw [inside_eq r g hg hr, act_one]
  cases n with
  | zero => omega
  | succ n => rw [tip_succ, tip_succ, fixed_tail r g hg x _ (by rw [Fin.val_last]; omega)]

theorem shear (g : GL (Fin n) R) (hg : inside r g) (x : V n R) :
    head r (act g x * x⁻¹) * x = act g x := by
  funext i
  rw [Pi.mul_apply, head_apply]
  split_ifs with hi
  · rw [Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_right]
  · rw [one_mul, fixed_tail r g hg x i (not_lt.mp hi)]

theorem reorder (g : GL (Fin n) R) (hg : inside r g) (x y : V n R) :
    insertCol (x * head r y) * grow g =
      insertCol (head r (y * (act g x * x⁻¹)⁻¹)) * (grow g * insertCol x) := by
  rw [GeneralLinearLastColumn.commute, ← mul_assoc, ← map_mul, map_mul (head r), map_inv (head r (n := n) (R := R))]
  have he := shear r g hg x
  rw [mul_assoc (head r y), inv_mul_eq_iff_eq_mul.mpr he.symm, mul_comm (head r y) x]

end Liuxiv.GeneralLinearRectangularRadical
