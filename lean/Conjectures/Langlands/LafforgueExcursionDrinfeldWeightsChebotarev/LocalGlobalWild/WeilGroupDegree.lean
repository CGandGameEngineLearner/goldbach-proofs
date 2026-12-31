
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Weil degrees and constant-field extensions
-/



noncomputable section

namespace LFInfra.LocalGlobalWild.WeilGroupDegree

/-- The inverse limit over positive moduli ordered by divisibility. -/
def profiniteIntSubring : Subring (∀ n : ℕ+, ZMod n) :=
  { carrier := {x | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)), ZMod.castHom h (ZMod m) (x n) = x m},
    zero_mem' := fun _ _ _ => map_zero _, one_mem' := fun _ _ _ => map_one _, add_mem' := by
      intro x y hx hy m n h
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx m n h) (hy m n h)),
    mul_mem' := by
      intro x y hx hy m n h
      exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx m n h) (hy m n h)),
    neg_mem' := by
      intro x hx m n h
      exact (map_neg (ZMod.castHom h (ZMod m)) (x n)).trans (congrArg Neg.neg (hx m n h)) }

/-- Profinite integers as a commutative ring. -/
abbrev ProfiniteInt := ↥profiniteIntSubring

/-- Reduction to the coordinate of modulus `n`. -/
def residue (n : ℕ+) : ProfiniteInt →+* ZMod n :=
  (Pi.evalRingHom (fun m : ℕ+ => ZMod m) n).comp profiniteIntSubring.subtype

theorem intCast_injective : Function.Injective (Int.cast : ℤ → ProfiniteInt) := by
  intro x y h
  let n : ℕ+ := ⟨(y - x).natAbs + 1, Nat.succ_pos _⟩
  have he : (x : ZMod n) = (y : ZMod n) := by
    simpa only [map_intCast] using congrArg (residue n) h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y n).mp he
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (Nat.lt_succ_self _))).symm

section Weil

variable {Γ : Type*} [Group Γ] (c : Γ →* Multiplicative ProfiniteInt)

/-- The preimage of the diagonal copy of the integers. -/
def weilSubgroup : Subgroup Γ where
  carrier := {γ | ∃ m : ℤ, (c γ).toAdd = (m : ProfiniteInt)}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [map_mul, toAdd_mul, hm, hn, Int.cast_add]⟩
  inv_mem' := by
    rintro x ⟨m, hm⟩
    exact ⟨-m, by rw [map_inv, toAdd_inv, hm, Int.cast_neg]⟩

/-- Integer degree, with the sign specified by the projection `c`. -/
def degInt (w : weilSubgroup c) : ℤ := w.property.choose

@[simp] theorem intCast_degInt (w : weilSubgroup c) :
    (degInt c w : ProfiniteInt) = (c w.val).toAdd :=
  w.property.choose_spec.symm

theorem degInt_unique (w : weilSubgroup c) {m : ℤ}
    (hm : (m : ProfiniteInt) = (c w.val).toAdd) : degInt c w = m :=
  intCast_injective ((intCast_degInt c w).trans hm.symm)

@[simp] theorem degInt_one : degInt c 1 = 0 := by
  apply degInt_unique
  simp

@[simp] theorem degInt_mul (u v : weilSubgroup c) : degInt c (u * v) = degInt c u + degInt c v := by
  apply degInt_unique
  simp

@[simp] theorem degInt_inv (w : weilSubgroup c) : degInt c w⁻¹ = -degInt c w := by
  apply degInt_unique
  simp

/-- Degree as a homomorphism to the multiplicative notat for the integers. -/
def degHom : weilSubgroup c →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (degInt c w)
  map_one' := by rw [degInt_one, ofAdd_zero]
  map_mul' u v := by rw [degInt_mul, ofAdd_add]

@[simp] theorem degHom_apply (w : weilSubgroup c) : (degHom c w).toAdd = degInt c w := rfl

theorem degInt_eq_zero_iff (w : weilSubgroup c) : degInt c w = 0 ↔ c w.val = 1 := by
  constructor
  · intro h
    apply Multiplicative.ext
    rw [← intCast_degInt, h, Int.cast_zero, toAdd_one]
  · intro h
    apply degInt_unique
    rw [h, toAdd_one, Int.cast_zero]

/-- After inclusion in `Γ`, the degree-zero subgroup is precisely the geometric kernel. -/
theorem ker_deg_eq_ker_proj :
    (degHom c).ker.map (weilSubgroup c).subtype = c.ker := by
  ext γ
  rw [Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (degInt_eq_zero_iff c w).mp (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hw))
  · intro h
    have hm : γ ∈ weilSubgroup c := ⟨0, by rw [h, toAdd_one, Int.cast_zero]⟩
    refine ⟨⟨γ, hm⟩, MonoidHom.mem_ker.mpr ?_, rfl⟩
    exact Multiplicative.ext ((degInt_eq_zero_iff c ⟨γ, hm⟩).mpr h)

end Weil

end LFInfra.LocalGlobalWild.WeilGroupDegree
