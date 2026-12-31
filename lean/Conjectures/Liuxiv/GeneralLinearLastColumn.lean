import Conjectures.Liuxiv.UnitriangularColumnExtension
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
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, append_cast, append_last, last_append, append_diag]

theorem append_one :
    append (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [append, Matrix.one_apply, Ne.symm (Fin.castSucc_lt_last _).ne]

def grow : GL (Fin n) R →* GL (Fin (n+1)) R :=
  Units.map (show Matrix (Fin n) (Fin n) R →* Matrix (Fin (n+1)) (Fin (n+1)) R from
    { toFun := append, map_one' := append_one, map_mul' := append_mul })

theorem grow_val (g : GL (Fin n) R) : (grow g).val = append g.val := rfl

theorem grow_injective : Function.Injective (grow (n := n) (R := R)) := by
  intro g t h
  apply Units.ext
  ext i j
  simpa only [grow_val, append_cast] using congrArg
    (fun a : GL (Fin (n+1)) R => a.val i.castSucc j.castSucc) h

theorem grow_map (r : R →+* S) (g : GL (Fin n) R) :
    grow (GeneralLinearGroup.map r g) = GeneralLinearGroup.map r (grow g) := by
  apply Units.ext
  ext i j
  rw [grow_val, GeneralLinearGroup.map_apply, grow_val]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [append]

theorem grow_upper (u : upper n R) : grow u.val = (sectionHom u).val := Units.ext rfl

abbrev V (n : ℕ) (R : Type*) := Fin n → Multiplicative R

def act (g : GL (Fin n) R) : V n R →* V n R :=
  MonoidHom.mk' (fun x i => Multiplicative.ofAdd ((g.val *ᵥ fun j => (x j).toAdd) i)) (by
    intro x y
    funext i
    apply Multiplicative.toAdd.injective
    exact congrFun (Matrix.mulVec_add g.val (fun j => (x j).toAdd) (fun j => (y j).toAdd)) i)

theorem act_apply (g : GL (Fin n) R) (x : V n R) (i : Fin n) :
    (act g x i).toAdd = ∑ j, g.val i j * (x j).toAdd := rfl

theorem act_one (x : V n R) : act 1 x = x := by
  funext i
  apply Multiplicative.toAdd.injective
  exact congrFun (Matrix.one_mulVec (fun j => (x j).toAdd)) i

theorem act_mul (g t : GL (Fin n) R) (x : V n R) :
    act (g*t) x = act g (act t x) := by
  funext i
  apply Multiplicative.toAdd.injective
  exact congrFun (Matrix.mulVec_mulVec (fun j => (x j).toAdd) g.val t.val).symm i

theorem act_surj (g : GL (Fin n) R) : Function.Surjective (act g) := by
  intro x
  exact ⟨act g⁻¹ x, by rw [← act_mul, mul_inv_cancel, act_one]⟩

def insertCol : V n R →* GL (Fin (n+1)) R :=
  (upper (n+1) R).subtype.comp (drop.ker.subtype.comp kernelEquiv.symm.toMonoidHom)

theorem insert_apply (x : V n R) :
    insertCol x = (UnitriangularColumnExtension.join 1 (fun i => (x i).toAdd)).val := rfl

theorem insert_cast (x : V n R) (i j : Fin n) :
    (insertCol x).val i.castSucc j.castSucc = (1 : Matrix (Fin n) (Fin n) R) i j := by
  rw [insert_apply, join_val]
  simp [block]

theorem insert_last (x : V n R) (i : Fin n) :
    (insertCol x).val i.castSucc (Fin.last n) = (x i).toAdd := by
  rw [insert_apply, join_val]
  simp [block]

theorem last_insert (x : V n R) (i : Fin n) :
    (insertCol x).val (Fin.last n) i.castSucc = 0 := by
  rw [insert_apply, join_val]
  simp [block]

theorem insert_diag (x : V n R) :
    (insertCol x).val (Fin.last n) (Fin.last n) = 1 := by
  rw [insert_apply, join_val]
  simp [block]

theorem insert_injective : Function.Injective (insertCol (n := n) (R := R)) := by
  intro x y h
  funext i
  apply Multiplicative.toAdd.injective
  rw [← insert_last, ← insert_last, h]

theorem commute (g : GL (Fin n) R) (x : V n R) :
    grow g * insertCol x = insertCol (act g x) * grow g := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul, grow_val, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [append_cast, append_last, last_append, append_diag, insert_cast, insert_last,
      last_insert, insert_diag, act_apply, Matrix.one_apply]

theorem join_factor (g : upper n R) (x : V n R) :
    (UnitriangularColumnExtension.join g (fun i => (x i).toAdd)).val = insertCol x * grow g.val := by
  rw [grow_upper, insert_apply, section_apply]
  rw [← Subgroup.coe_mul]
  apply congrArg Subtype.val
  apply ext_column
  · rw [map_mul, drop_join, drop_join, drop_join, one_mul]
  · funext i
    rw [column_mul]
    simp [column_join]

theorem exists_row (a : Fin n → F) (ha : a ≠ 0) (i : Fin n) :
    ∃ g : GL (Fin n) F, ∀ j, g.val i j = a j := by
  let v : Fin n → F := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h
    have he := congrFun h i
    simp [v] at he
  let e := LinearEquiv.toSpanNonzeroSingleton F _ v hv
  let f := LinearEquiv.toSpanNonzeroSingleton F _ a ha
  obtain ⟨T, hT⟩ := Submodule.exists_linearEquiv_restrict_eq (e.symm.trans f)
  have h : T v = a := by
    have he := hT (e 1)
    rw [LinearEquiv.trans_apply, e.symm_apply_apply] at he
    change (1 : F) • a = T ((1 : F) • v) at he
    rw [one_smul, one_smul] at he
    exact he.symm
  let M := LinearMap.toMatrix' T.toLinearMap
  let N := LinearMap.toMatrix' T.symm.toLinearMap
  have hm : M * N = 1 := by
    unfold M N
    rw [← LinearMap.toMatrix'_comp, show T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id
      from LinearMap.ext T.apply_symm_apply, LinearMap.toMatrix'_id]
  have hn : N * M = 1 := by
    unfold M N
    rw [← LinearMap.toMatrix'_comp, show T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id
      from LinearMap.ext T.symm_apply_apply, LinearMap.toMatrix'_id]
  refine ⟨⟨Mᵀ, Nᵀ, by rw [← transpose_mul, hn, transpose_one],
    by rw [← transpose_mul, hm, transpose_one]⟩, fun j => ?_⟩
  exact (LinearMap.toMatrix'_apply T.toLinearMap j i).trans (congrFun h j)

def onColumn (r : R →+* S) (x : V n R) : V n S :=
  fun i => Multiplicative.ofAdd (r (x i).toAdd)

theorem act_map (r : R →+* S) (g : GL (Fin n) R) (x : V n R) :
    act (GeneralLinearGroup.map r g) (onColumn r x) = onColumn r (act g x) := by
  funext i
  apply Multiplicative.toAdd.injective
  change _ = r (act g x i).toAdd
  rw [act_apply, act_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_mul r _ _).symm

theorem insert_map (r : R →+* S) (x : V n R) :
    insertCol (onColumn r x) = GeneralLinearGroup.map r (insertCol x) := by
  apply Units.ext
  ext i j
  rw [GeneralLinearGroup.map_apply]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [insert_cast, insert_last, last_insert, insert_diag, onColumn, Matrix.one_apply]

theorem last_fixed (g : GL (Fin n) R) (x : V (n+1) R) :
    act (grow g) x (Fin.last n) = x (Fin.last n) := by
  apply Multiplicative.toAdd.injective
  rw [act_apply, Fin.sum_univ_castSucc]
  simp [grow_val, last_append, append_diag]

theorem last_fixed_insert (z : V n R) (x : V (n+1) R) :
    act (insertCol z) x (Fin.last n) = x (Fin.last n) := by
  apply Multiplicative.toAdd.injective
  rw [act_apply, Fin.sum_univ_castSucc]
  simp [last_insert, insert_diag]

def tip (x : V n R) : R :=
  ∑ i : Fin n, if i.val + 1 = n then (x i).toAdd else 0

theorem tip_succ (x : V (n+1) R) : tip x = (x (Fin.last n)).toAdd := by
  rw [tip, Fin.sum_univ_castSucc]
  have h (i : Fin n) : i.castSucc.val + 1 ≠ n + 1 := by rw [Fin.val_castSucc]; omega
  simp only [h, ite_false, Fin.val_last, ite_true, Finset.sum_const_zero, zero_add]

theorem tip_zero (x : V 0 R) : tip x = 0 := by simp [tip]

theorem simple_join (g : upper n R) (x : V n R) :
    simple (UnitriangularColumnExtension.join g (fun i => (x i).toAdd)) = simple g + tip x := by
  unfold simple tip
  rw [Fin.sum_univ_castSucc]
  have hz : ∀ j : Fin (n+1), (Fin.last n).val + 1 ≠ j.val := by intro j; rw [Fin.val_last]; omega
  simp only [hz, ite_false, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp [join_val, block]

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem grow_continuous : Continuous (grow (n := n) (R := R)) := by
  have hc : Continuous (append (n := n) (R := R)) := by
    apply continuous_matrix
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [append_cast, append_last, last_append, append_diag] <;> fun_prop
  apply Units.continuous_iff.mpr
  refine ⟨hc.comp Units.continuous_val, ?_⟩
  simp_rw [← map_inv]
  exact hc.comp (Units.continuous_val.comp continuous_inv)

theorem insert_continuous : Continuous (insertCol (n := n) (R := R)) := by
  have hc : Continuous (fun x : V n R => fun i => (x i).toAdd) :=
    continuous_pi fun i => (continuous_apply i : Continuous (fun x : V n R => x i))
  exact continuous_subtype_val.comp (continuous_join.comp (continuous_const.prodMk hc))

theorem act_continuous (g : GL (Fin n) R) : Continuous (act g) := by
  apply continuous_pi
  intro i
  change Continuous fun x : V n R => (act g x i).toAdd
  simp_rw [act_apply]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul
    (show Continuous (fun x : V n R => (x j).toAdd) from continuous_apply j)

end Liuxiv.GeneralLinearLastColumn
