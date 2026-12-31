import Conjectures.Liuxiv.FunctionFieldAdeleObstruction

/-!
# Reduction of a divisor box at a reduced effective divisor

Liu, 2612.0205v1, p. 62. For an arbitrary divisor D, put W = ⌈D/2⌉
and C = 2W-D. The parity quotient of the W box is the product of the
residue fields at the support of C. The same residue coordinates for
other boxes respect multiplication, including at negative orders.
-/

noncomputable section
namespace Liuxiv.FunctionFieldReducedDivisor

open FunctionFieldAdeleCocompact FunctionFieldAdeleObstruction FunctionFieldIdeleDivisor
open FunctionFieldIdeleDegree

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
    (D E C : GlobalFunctionFieldPlace k F →₀ ℤ)

def reduced : Prop := ∀ v, C v = 0 ∨ C v = 1

def half : GlobalFunctionFieldPlace k F →₀ ℤ :=
  D.mapRange (fun z => -(-z / 2)) (by decide)

def parity : GlobalFunctionFieldPlace k F →₀ ℤ :=
  half D + half D - D

theorem half_apply (v : GlobalFunctionFieldPlace k F) : half D v = -(-D v / 2) := rfl

theorem parity_apply (v : GlobalFunctionFieldPlace k F) : parity D v = D v % 2 := by
  rw [parity,Finsupp.sub_apply,Finsupp.add_apply,half_apply]
  omega

theorem parity_reduced : reduced (parity D) := by
  intro v
  rw [parity_apply]
  omega

theorem half_parity : half D + half D = D + parity D := by
  rw [parity,add_sub_cancel]

theorem parity_zero_iff : parity D = 0 ↔ ∃ W, D = W + W := by
  refine ⟨fun he => ⟨half D,by rw [half_parity,he,add_zero]⟩,?_⟩
  rintro ⟨W,rfl⟩
  ext v
  rw [parity_apply,Finsupp.add_apply,Finsupp.zero_apply]
  omega

theorem reduced_nonneg (hc : reduced C) : 0 ≤ C := by
  intro v
  change 0 ≤ C v
  rcases hc v with hv | hv <;> omega

theorem at_support (hc : reduced C) (v : C.support) : C v.val = 1 :=
  (hc v.val).resolve_left (Finsupp.mem_support_iff.mp v.property)

theorem contains (hc : reduced C) (v : C.support) : Finsupp.single v.val 1 ≤ C := by
  intro w
  by_cases he : w = v.val
  · rw [he,Finsupp.single_eq_same,at_support C hc v]
  rw [Finsupp.single_eq_of_ne he]
  exact reduced_nonneg C hc w

abbrev Slice := ∀ v : C.support, v.val.localResidueField

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)

include h in
theorem slice_finite : Finite (Slice C) := by
  have : ∀ v : C.support, Finite v.val.localResidueField :=
    fun v => v.val.localResidueField_finite h
  unfold Slice
  infer_instance

def project : boxGroup h D →+ Slice C :=
  AddMonoidHom.pi fun v => leadHom h D v.val

theorem project_apply (x : boxGroup h D) (v : C.support) :
    project D C h x v = lead h D v.val x.val x.property := rfl

theorem project_surjective : Function.Surjective (project D C h) := by
  classical
  intro z
  choose b hb using (fun i : C.support => IsLocalRing.residue_surjective (R := i.val.localIntegers) (z i))
  let y : ∀ v : GlobalFunctionFieldPlace k F, v.localIntegers :=
    fun v => if hv : v ∈ C.support then b ⟨v,hv⟩ else 0
  let x := (lift h D).inv * integralAdelesHom k F y
  have he : (lift h D).val * x = integralAdelesHom k F y := by
    dsimp only [x]
    rw [← mul_assoc,Units.val_inv,one_mul]
  have hx : x ∈ box h D := (mem_box_iff h D x).mpr ⟨y,he.symm⟩
  refine ⟨⟨x,hx⟩,?_⟩
  funext v
  rw [project_apply]
  unfold lead
  rw [← hb v]
  apply congrArg (IsLocalRing.residue v.val.localIntegers)
  apply Subtype.ext
  change ((lift h D).val * x) v.val = (b v).val
  rw [he,integralAdelesHom_apply]
  simp only [y,dite_eq_left v.property]

theorem project_zero (hc : reduced C) (x : boxGroup h D) :
    project D C h x = 0 ↔ x.val ∈ box h (D-C) := by
  constructor
  · intro hx v
    by_cases hv : v ∈ C.support
    · let i : C.support := ⟨v,hv⟩
      have he : lead h D v x.val x.property = 0 := congrFun hx i
      have hb := (lead_zero_iff h D v _ _).mp he
      apply local_mono h (D - Finsupp.single v 1) _ v _ (hb v)
      rw [Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.single_eq_same,
        show C v = 1 from at_support C hc i]
    · apply local_mono h D _ v _ (x.property v)
      rw [Finsupp.sub_apply,Finsupp.notMem_support_iff.mp hv,sub_zero]
  intro hx
  funext i
  apply (lead_zero_iff h D i.val x.val x.property).mpr
  exact box_mono h _ _ (sub_le_sub_left (contains C hc i) D) hx

theorem project_ker (hc : reduced C) :
    (project D C h).ker = (boxGroup h (D-C)).addSubgroupOf (boxGroup h D) := by
  ext x
  exact project_zero D C h hc x

theorem project_eq (hc : reduced C) (x y : boxGroup h D) :
    project D C h x = project D C h y ↔ x.val - y.val ∈ box h (D-C) := by
  rw [← sub_eq_zero,← map_sub,project_zero D C h hc]
  rfl

include h in
theorem slice_card (hc : reduced C) : Nat.card (Slice C) = Nat.card k ^ (weighted C).toNat := by
  let π := project C C h
  have he := box_index h (C-C) C (sub_le_self _ (reduced_nonneg C hc))
  rw [sub_sub_cancel] at he
  change ((boxGroup h (C-C)).addSubgroupOf (boxGroup h C)).index = _ at he
  rw [← project_ker C C h hc,AddSubgroup.index_eq_card] at he
  rw [← he]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π
    (project_surjective C C h)).toEquiv).symm

theorem box_product (x : boxGroup h D) (y : boxGroup h E) :
    x.val * y.val ∈ box h (D+E) := by
  intro v
  rw [lift_add]
  change ((lift h D).val v * (lift h E).val v) * (x.val v * y.val v) ∈ v.localIntegers
  rw [mul_mul_mul_comm]
  exact v.localIntegers.mul_mem (x.property v) (y.property v)

def multiply (x : boxGroup h D) (y : boxGroup h E) : boxGroup h (D+E) :=
  ⟨x.val * y.val,box_product D E h x y⟩

theorem project_mul (x : boxGroup h D) (y : boxGroup h E) :
    project (D+E) C h (multiply D E h x y) = project D C h x * project E C h y := by
  funext v
  rw [Pi.mul_apply,project_apply,project_apply,project_apply]
  unfold lead
  rw [← map_mul]
  apply congrArg (IsLocalRing.residue v.val.localIntegers)
  apply Subtype.ext
  change (lift h (D+E)).val v.val * (x.val v.val * y.val v.val) =
    ((lift h D).val v.val * x.val v.val) * ((lift h E).val v.val * y.val v.val)
  rw [lift_add]
  exact mul_mul_mul_comm _ _ _ _

theorem project_supported (hc : reduced C) (x : boxGroup h D) (i : C.support)
    (hx : x.val ∈ box h (D-C + Finsupp.single i.val 1)) [DecidableEq C.support] :
    project D C h x = Pi.single i (project D C h x i) := by
  funext j
  by_cases he : j = i
  · subst j; simp
  rw [Pi.single_eq_of_ne he]
  apply (lead_zero_iff h D j.val x.val x.property).mpr
  apply box_mono h _ _ _ hx
  have hne : j.val ≠ i.val := fun e => he (Subtype.ext e)
  intro v
  rw [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.sub_apply]
  by_cases hj : v = j.val
  · rw [hj,Finsupp.single_eq_same,at_support C hc j,Finsupp.single_eq_of_ne hne,add_zero]
  rw [Finsupp.single_eq_of_ne hj,sub_zero]
  have hl := contains C hc i v
  omega

theorem project_mul_eq (x : boxGroup h D) (y : boxGroup h E)
    (T : GlobalFunctionFieldPlace k F →₀ ℤ) (z : boxGroup h T)
    (ht : T = D+E) (hz : z.val = x.val * y.val) :
    project T C h z = project D C h x * project E C h y := by
  subst T
  rw [show z = multiply D E h x y from Subtype.ext hz,project_mul]

theorem product_integral (x : boxGroup h 0) (y : boxGroup h D) :
    x.val * y.val ∈ box h D := by
  simpa only [zero_add] using box_product 0 D h x y

theorem project_integral (x : boxGroup h 0) (y : boxGroup h D) (z : boxGroup h D)
    (hz : z.val = x.val * y.val) :
    project D C h z = project 0 C h x * project D C h y :=
  project_mul_eq 0 D C h x y D z (zero_add D).symm hz

theorem lift_zero : lift h (0 : GlobalFunctionFieldPlace k F →₀ ℤ) = 1 := by
  have he := lift_add h 0 0
  rw [zero_add] at he
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

theorem unit_box (u : (FunctionFieldAdeleRing k F)ˣ) (hu : divisor h u = 0) :
    u.val ∈ box h 0 := by
  intro v
  apply (local_bound_iff h 0 v (ideleGroupEquiv k F u v)).mpr
  rw [← divisor_apply,hu]
  simp

def unitResidue (u : (FunctionFieldAdeleRing k F)ˣ) (hu : divisor h u = 0)
    (v : GlobalFunctionFieldPlace k F) : v.localResidueField :=
  lead h 0 v u.val (unit_box h u hu)

theorem unitResidue_ne (u : (FunctionFieldAdeleRing k F)ˣ) (hu : divisor h u = 0)
    (v : GlobalFunctionFieldPlace k F) : unitResidue h u hu v ≠ 0 := by
  intro he
  have hv := ((lead_zero_iff h 0 v _ (unit_box h u hu)).mp he) v
  have hn := (local_bound_iff h _ v (ideleGroupEquiv k F u v)).mp hv
  rw [← divisor_apply,hu,Finsupp.sub_apply,Finsupp.single_eq_same,Finsupp.zero_apply] at hn
  omega

def unitEntry (u : (FunctionFieldAdeleRing k F)ˣ) (hu : divisor h u = 0)
    (v : GlobalFunctionFieldPlace k F) : v.localIntegers :=
  ⟨u.val v,by
    have he := unit_box h u hu v
    rw [lift_zero,Units.val_one] at he
    change (1 : v.localField) * u.val v ∈ v.localIntegers at he
    rwa [one_mul] at he⟩

theorem unitEntry_val (u : (FunctionFieldAdeleRing k F)ˣ) (hu : divisor h u = 0)
    (v : GlobalFunctionFieldPlace k F) : (unitEntry h u hu v).val = u.val v :=
  rfl

theorem unitResidue_eq (u : (FunctionFieldAdeleRing k F)ˣ) (hu : divisor h u = 0)
    (v : GlobalFunctionFieldPlace k F) :
    unitResidue h u hu v = IsLocalRing.residue v.localIntegers (unitEntry h u hu v) := by
  unfold unitResidue lead
  apply congrArg (IsLocalRing.residue v.localIntegers)
  apply Subtype.ext
  change (lift h 0).val v * u.val v = u.val v
  rw [lift_zero,Units.val_one]
  exact one_mul _

theorem unitResidue_one (v : GlobalFunctionFieldPlace k F) :
    unitResidue h 1 (divisor_one h) v = 1 := by
  rw [unitResidue_eq]
  exact (IsLocalRing.residue v.localIntegers).map_one

theorem unitResidue_mul (u w : (FunctionFieldAdeleRing k F)ˣ)
    (hu : divisor h u = 0) (hw : divisor h w = 0) (huw : divisor h (u*w) = 0)
    (v : GlobalFunctionFieldPlace k F) :
    unitResidue h (u*w) huw v = unitResidue h u hu v * unitResidue h w hw v := by
  rw [unitResidue_eq,unitResidue_eq,unitResidue_eq,← map_mul]
  rfl

end Liuxiv.FunctionFieldReducedDivisor
