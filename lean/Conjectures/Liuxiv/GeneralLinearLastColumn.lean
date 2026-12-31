import Conjectures.Liuxiv.UnitriangularColumnExtension

/-!
# Last-column translations and rational row changes

Liu, 2612.0205v1, p. 63, Theorem 4.11, Type A. Extending a linear isomorphism
of lines realizes an arbitrary nonzero frequency at a prescribed row. The
conjugation convention is chosen to act on column variables on the left.
-/

noncomputable section
namespace Liuxiv.GeneralLinearLastColumn
open Matrix UnitriangularWhittakerCharacter UnitriangularColumnExtension

variable {n : ℕ} {R S F : Type*} [CommRing R] [CommRing S] [Field F]

def append (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i => Fin.lastCases (motive := fun _ => Fin (n+1) → R)
    (Fin.snoc (α := fun _ => R) (fun _ : Fin n => 0) 1)
    (fun k => Fin.snoc (α := fun _ => R) (M k) 0) i

theorem append_cast (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    append M i.castSucc j.castSucc = M i j := by simp [append]

theorem append_last (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    append M i.castSucc (Fin.last n) = 0 := by simp [append]

theorem last_append (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    append M (Fin.last n) i.castSucc = 0 := by simp [append]

theorem append_diag (M : Matrix (Fin n) (Fin n) R) :
    append M (Fin.last n) (Fin.last n) = 1 := by simp [append]

theorem append_mul (A B : Matrix (Fin n) (Fin n) R) :
    append (A*B) = append A * append B := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [append, Matrix.mul_apply]

theorem append_one :
    append (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [append, Matrix.one_apply, Ne.symm (Fin.castSucc_lt_last _).ne]

def grow : GL (Fin n) R →* GL (Fin (n+1)) R :=
  Units.map ⟨⟨append, append_one⟩, append_mul⟩

theorem grow_val (g : GL (Fin n) R) : (grow g).val = append g.val := rfl

theorem grow_injective : Function.Injective (grow (n := n) (R := R)) := by
  intro g h e
  exact Units.ext (Matrix.ext fun i j => by
    simpa only [grow_val, append_cast] using
      congrArg (fun u : GL (Fin (n+1)) R => u.val i.castSucc j.castSucc) e)

theorem grow_map (r : R →+* S) (g : GL (Fin n) R) :
    grow (GeneralLinearGroup.map r g) = GeneralLinearGroup.map r (grow g) := by
  apply Units.ext
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [grow_val, GeneralLinearGroup.map_apply, append]

theorem grow_upper (u : upper n R) : grow u.val = (sectionHom u).val := Units.ext rfl

abbrev V (n : ℕ) (R : Type*) := Fin n → Multiplicative R

def act (g : GL (Fin n) R) : V n R →* V n R :=
  MonoidHom.mk' (fun x i => Multiplicative.ofAdd ((g.val *ᵥ fun j => (x j).toAdd) i))
    (by
      intro x y
      funext i
      exact congrArg (fun z : Fin n → R => Multiplicative.ofAdd (z i))
        (Matrix.mulVec_add g.val (fun j => (x j).toAdd) (fun j => (y j).toAdd)))

theorem act_apply (g : GL (Fin n) R) (x : V n R) (i : Fin n) :
    (act g x i).toAdd = ∑ j, g.val i j * (x j).toAdd := rfl

theorem act_one (x : V n R) : act 1 x = x := by
  funext i
  exact congrArg (fun z : Fin n → R => Multiplicative.ofAdd (z i))
    (Matrix.one_mulVec (fun j => (x j).toAdd))

theorem act_mul (g t : GL (Fin n) R) (x : V n R) :
    act (g*t) x = act g (act t x) := by
  funext i
  exact congrArg (fun z : Fin n → R => Multiplicative.ofAdd (z i))
    (Matrix.mulVec_mulVec (fun j => (x j).toAdd) g.val t.val).symm

theorem act_surj (g : GL (Fin n) R) : Function.Surjective (act g) := by
  intro x
  exact ⟨act g⁻¹ x, by rw [← act_mul, mul_inv_cancel, act_one]⟩

def insertCol : V n R →* GL (Fin (n+1)) R :=
  (upper (n+1) R).subtype.comp (drop.ker.subtype.comp kernelEquiv.symm.toMonoidHom)

theorem insert_apply (x : V n R) :
    insertCol x = (UnitriangularColumnExtension.join 1 (fun i => (x i).toAdd)).val := rfl

theorem insert_cast (x : V n R) (i j : Fin n) :
    (insertCol x).val i.castSucc j.castSucc = (1 : Matrix (Fin n) (Fin n) R) i j :=
  congrArg (fun u : upper n R => u.val.val i j)
    (drop_join 1 (fun t => (x t).toAdd))

theorem insert_last (x : V n R) (i : Fin n) :
    (insertCol x).val i.castSucc (Fin.last n) = (x i).toAdd :=
  congrFun (column_join 1 (fun t => (x t).toAdd)) i

theorem last_insert (x : V n R) (i : Fin n) :
    (insertCol x).val (Fin.last n) i.castSucc = 0 :=
  last_row (UnitriangularColumnExtension.join 1 (fun t => (x t).toAdd)) i

theorem insert_diag (x : V n R) :
    (insertCol x).val (Fin.last n) (Fin.last n) = 1 :=
  (UnitriangularColumnExtension.join 1 (fun t => (x t).toAdd)).property.2 _

theorem insert_injective : Function.Injective (insertCol (n := n) (R := R)) :=
  fun _ _ he => kernelEquiv.symm.injective (Subtype.ext (Subtype.ext he))

theorem commute (g : GL (Fin n) R) (x : V n R) :
    grow g * insertCol x = insertCol (act g x) * grow g := by
  apply Units.ext
  ext i j
  change ((grow g).val * (insertCol x).val) i j =
    ((insertCol (act g x)).val * (grow g).val) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [grow_val, append_cast, append_diag, append_last, last_append, insert_cast,
      insert_diag, last_insert, insert_last, Matrix.one_apply, act_apply]

theorem join_factor (g : upper n R) (x : V n R) :
    (UnitriangularColumnExtension.join g (fun i => (x i).toAdd)).val = insertCol x * grow g.val := by
  rw [grow_upper, insert_apply, ← Subgroup.coe_mul]
  congr 1
  apply ext_column
  · rw [drop_join, map_mul, drop_join, split g, one_mul]
  funext i
  rw [column_join, column_mul, section_apply, column_join, column_join]
  simp

theorem exists_row (a : Fin n → F) (ha : a ≠ 0) (i : Fin n) :
    ∃ g : GL (Fin n) F, ∀ j, g.val i j = a j := by
  have he : (Pi.single i (1 : F) : Fin n → F) ≠ 0 := by
    intro h
    simpa using congrFun h i
  let u := LinearEquiv.toSpanNonzeroSingleton F _ _ he
  let w := LinearEquiv.toSpanNonzeroSingleton F _ a ha
  obtain ⟨L,hL⟩ := Submodule.exists_linearEquiv_restrict_eq (u.symm.trans w)
  have h : L (Pi.single i 1) = a := by
    have h1 := hL (u 1)
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h1
    simpa [u,w] using h1.symm
  let g : GL (Fin n) F := Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv L)
  refine ⟨(GeneralLinearGroup.transposeMulEquiv _ g).unop, fun j => ?_⟩
  change LinearMap.toMatrix' L.toLinearMap j i = a j
  rw [LinearMap.toMatrix'_apply]
  exact congrFun h j

def onColumn (r : R →+* S) (x : V n R) : V n S :=
  fun i => Multiplicative.ofAdd (r (x i).toAdd)

theorem act_map (r : R →+* S) (g : GL (Fin n) R) (x : V n R) :
    act (GeneralLinearGroup.map r g) (onColumn r x) = onColumn r (act g x) := by
  funext i
  exact congrArg Multiplicative.ofAdd (r.map_mulVec g.val (fun j => (x j).toAdd) i).symm

theorem insert_map (r : R →+* S) (x : V n R) :
    insertCol (onColumn r x) = GeneralLinearGroup.map r (insertCol x) := by
  apply Units.ext
  ext i j
  rw [GeneralLinearGroup.map_apply]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [insert_cast, insert_last, last_insert, insert_diag, onColumn, Matrix.one_apply, apply_ite r]

theorem last_fixed (g : GL (Fin n) R) (x : V (n+1) R) :
    act (grow g) x (Fin.last n) = x (Fin.last n) := by
  apply Multiplicative.toAdd.injective
  rw [act_apply, Fin.sum_univ_castSucc, grow_val]
  simp [last_append, append_diag]

theorem last_fixed_insert (z : V n R) (x : V (n+1) R) :
    act (insertCol z) x (Fin.last n) = x (Fin.last n) := by
  apply Multiplicative.toAdd.injective
  rw [act_apply, Fin.sum_univ_castSucc]
  simp [last_insert, insert_diag]

def tip (x : V n R) : R :=
  match n, x with
  | 0, _ => 0
  | m+1, x => (x (Fin.last m)).toAdd

theorem tip_succ (x : V (n+1) R) : tip x = (x (Fin.last n)).toAdd := rfl

theorem tip_zero (x : V 0 R) : tip x = 0 := rfl

theorem simple_join (g : upper n R) (x : V n R) :
    simple (UnitriangularColumnExtension.join g (fun i => (x i).toAdd)) = simple g + tip x := by
  unfold simple
  rw [Fin.sum_univ_castSucc]
  have hz : ∀ j : Fin (n+1), ¬ (Fin.last n).val + 1 = j.val := by
    intro j
    rw [Fin.val_last]
    exact (Nat.ne_of_lt j.isLt).symm
  simp only [ite_eq_right (hz _), Finset.sum_const_zero, add_zero, join_val]
  simp_rw [Fin.sum_univ_castSucc (n := n)]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [block]
  cases n with
  | zero => simp [tip_zero]
  | succ m =>
    rw [tip_succ, Finset.sum_eq_single (Fin.last m)]
    · simp [block]
    · intro i _ hi
      exact ite_eq_right (by
        intro e
        apply hi
        apply Fin.ext
        exact Nat.succ.inj e)
    simp

variable [TopologicalSpace R] [IsTopologicalRing R]

omit [IsTopologicalRing R] in
private theorem continuous_append :
    Continuous (append (n := n) (R := R)) := by
  apply continuous_matrix
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases <;> simp only [last_append, append_diag] <;>
      exact continuous_const
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp only [append_last]; exact continuous_const
    | cast j => simp only [append_cast]; exact continuous_id.matrix_elem i j

theorem grow_continuous : Continuous (grow (n := n) (R := R)) := by
  apply Units.continuous_iff.mpr
  refine ⟨continuous_append.comp Units.continuous_val, ?_⟩
  simp only [← map_inv]
  exact continuous_append.comp (Units.continuous_val.comp continuous_inv)

theorem insert_continuous : Continuous (insertCol (n := n) (R := R)) :=
  continuous_subtype_val.comp (continuous_join.comp
    (continuous_const.prodMk (continuous_pi fun i => continuous_toAdd.comp (continuous_apply i))))

theorem act_continuous (g : GL (Fin n) R) : Continuous (act g) := by
  have hc : Continuous (fun x : V n R => fun j => (x j).toAdd) :=
    continuous_pi fun _ => continuous_toAdd.comp (continuous_apply _)
  have hm := (continuous_const (y := g.val)).matrix_mulVec hc
  exact continuous_pi fun i => continuous_ofAdd.comp ((continuous_apply i).comp hm)

end Liuxiv.GeneralLinearLastColumn
