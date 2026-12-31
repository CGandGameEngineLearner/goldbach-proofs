
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Many
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Curves
import Mathlib.Tactic.FinCases

/-! # Nonabelian and cyclic examples
Coordinates of the standard S₃ module are differences from the zeroth coordinate.
We give explicit spanning vectors, so the calculation also works over nonsplit
characteristic-zero fields.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Representation Module
abbrev S3 := Equiv.Perm (Fin 3)
variable {k : Type*} [Field k]

def coord (x : k × k) (i : Fin 3) := if i = 0 then 0 else if i = 1 then x.1 else x.2

def displace (s : S3) (x : k × k) : k × k :=
  (coord x (s⁻¹ 1) - coord x (s⁻¹ 0), coord x (s⁻¹ 2) - coord x (s⁻¹ 0))

theorem moved (s : S3) (x : k × k) (i : Fin 3) :
    coord (displace s x) i = coord x (s⁻¹ i) - coord x (s⁻¹ 0) := by
  fin_cases i <;> simp [coord, displace]

def standard (k : Type*) [Field k] : Representation k S3 (k × k) where
  toFun s :=
    { toFun := displace s
      map_add' x y := by
        have h (i : Fin 3) : coord (x+y) i = coord x i + coord y i := by
          simp [coord]; split_ifs <;> simp
        simp only [displace, h, Prod.mk_add_mk]
        congr 1 <;> ring
      map_smul' r x := by
        have h (i : Fin 3) : coord (r • x) i = r * coord x i := by
          simp [coord]
        simp [displace, h, mul_sub] }
  map_one' := by ext <;> simp [displace, coord]
  map_mul' s t := by
    apply LinearMap.ext
    intro x
    change displace (s*t) x = displace s (displace t x)
    rw [displace, displace]
    simp only [moved, mul_inv_rev, Equiv.Perm.mul_apply]
    congr 1 <;> ring

theorem move01 (x y : k) :
    standard k (Equiv.swap 0 1) (x,y) = (-x, y-x) := by
  change displace _ _ = _
  simp [displace, coord, Equiv.swap_apply_def]

theorem move12 (x y : k) :
    standard k (Equiv.swap 1 2) (x,y) = (y,x) := by
  change displace _ _ = _
  simp [displace, coord, Equiv.swap_apply_def]

theorem generates [CharZero k] (S : Subrepresentation (standard k))
    (x y : k) (h : (x,y) ∈ S.toSubmodule) (hx : x ≠ 0) : S.toSubmodule = ⊤ := by
  have hm := S.apply_mem_toSubmodule (Equiv.swap 0 1) h
  rw [move01] at hm
  have hv : (2,1) ∈ S.toSubmodule := by
    have hv' := S.toSubmodule.smul_mem x⁻¹ (S.toSubmodule.sub_mem h hm)
    convert hv' using 1
    ext <;> simp <;> field_simp; ring
  have hw := S.apply_mem_toSubmodule (Equiv.swap 1 2) hv
  rw [move12] at hw
  apply Submodule.eq_top_iff'.mpr
  rintro ⟨a,b⟩
  convert S.toSubmodule.add_mem (S.toSubmodule.smul_mem ((2*a-b)/3) hv)
    (S.toSubmodule.smul_mem ((2*b-a)/3) hw) using 1
  ext <;> simp <;> ring

theorem standard_simple (k : Type*) [Field k] [CharZero k] : IsIrreducible (standard k) := by
  apply (isSimpleOrder_iff _).mpr
  refine ⟨⟨⊥, ⊤, fun h => ?_⟩, fun S => ?_⟩
  · exact bot_ne_top (congrArg Subrepresentation.toSubmodule h :
      (⊥ : Submodule k (k × k)) = ⊤)
  by_cases hb : S.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
  right
  apply Subrepresentation.toSubmodule_injective
  obtain ⟨⟨x, y⟩, h, hn⟩ := S.toSubmodule.ne_bot_iff.mp hb
  by_cases hx : x = 0
  · have ht := S.apply_mem_toSubmodule (Equiv.swap 1 2) h
    rw [move12] at ht
    exact generates S _ _ ht (fun hy => hn (Prod.ext hx hy))
  exact generates S _ _ h hx

variable [CharZero k] [IsAlgClosed k]

theorem two_symmetric_groups :
    IsIrreducible (box (standard k) (standard k)) ∧
    finrank k (TensorProduct k (k × k) (k × k)) = 4 := by
  have := standard_simple k
  exact ⟨box_irreducible _ _, by simp [Module.finrank_tensorProduct, finrank_prod]⟩

variable {p q : ℕ} [NeZero p] [NeZero q] {ζ ξ : k}

def cycline (h : IsPrimitiveRoot ζ p) := lineRep (AddChar.zmodChar p h.pow_eq_one).toMonoidHom

omit [CharZero k] [IsAlgClosed k] in
theorem generator (h : IsPrimitiveRoot ζ p) :
    (cycline h).character (Multiplicative.ofAdd (1 : ZMod p)) = ζ := by
  rw [cycline, line_character]
  change AddChar.zmodChar p h.pow_eq_one 1 = ζ
  have he := AddChar.zmodChar_apply' h.pow_eq_one 1
  rw [Nat.cast_one, pow_one] at he
  exact he

omit [CharZero k] in
theorem two_cyclic (h : IsPrimitiveRoot ζ p) (l : IsPrimitiveRoot ξ q) :
    IsIrreducible (box (cycline h) (cycline l)) ∧
    (box (cycline h) (cycline l)).character
      (Multiplicative.ofAdd (1 : ZMod p), Multiplicative.ofAdd (1 : ZMod q)) = ζ * ξ := by
  have hs : IsIrreducible (cycline h) := line_simple _
  have ht : IsIrreducible (cycline l) := line_simple _
  constructor
  · exact box_irreducible _ _
  rw [box, char_tensor, Pi.mul_apply]
  exact congrArg₂ (· * ·) (generator h) (generator l)

theorem three_legs (h : IsPrimitiveRoot ζ p) (l : IsPrimitiveRoot ξ q) :
    IsIrreducible (box (standard k) (box (cycline h) (cycline l))) := by
  have := standard_simple k
  have := (two_cyclic h l).1
  exact box_irreducible _ _

end LanglandsGaloisGeo.GOSDrinfeld
