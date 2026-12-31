import Conjectures.Liuxiv.FunctionFieldWeilDifferential
import Conjectures.Liuxiv.FunctionFieldCoefficientField

/-!
# Residues of adelic Weil differentials

Liu, 2612.0205v1, p. 62. Pair a local argument with all coefficients
from the canonical copy of the residue field and use the perfect field
trace pairing. This determines the residue itself. The sum of its local
traces recovers the differential on each adele, and vanishes on every
rational function.
-/

noncomputable section
namespace Liuxiv.FunctionFieldDifferentialResidues

open FunctionFieldWeilDifferential FunctionFieldAdeleCocompact FunctionFieldCharacterDivisor
open FunctionFieldIdeleDivisor FunctionFieldCoefficientField FunctionFieldAdeleDuality
open Filter

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (ω : FunctionFieldAdeleRing k F →+ k)
    (hl : linear h ω) (D : GlobalFunctionFieldPlace k F →₀ ℤ) (v : GlobalFunctionFieldPlace k F)

omit [Algebra (RatFunc k) F] in
theorem at_add (x y : v.localField) : atPlace v (x+y) = atPlace v x + atPlace v y := by
  ext w
  by_cases he : w = v
  · subst w
    simp [atPlace_same]
  simp [atPlace_of_ne v _ he]

omit [Algebra (RatFunc k) F] in
theorem mul_at (x : FunctionFieldAdeleRing k F) (z : v.localField) :
    x * atPlace v z = atPlace v (x v * z) := by
  ext w
  by_cases he : w = v
  · subst w
    simp [atPlace_same]
  simp [atPlace_of_ne v _ he]

theorem scale_at (t : k) (z : v.localField) :
    scale h t (atPlace v z) = atPlace v (embed h v (algebraMap k v.localResidueField t) * z) := by
  rw [scale,mul_at,embed_constant,diagonalEmbedding_apply]

def coefficient (z : v.localField) : Module.Dual k v.localResidueField where
  toFun a := ω (atPlace v (embed h v a * z))
  map_add' a b := by rw [map_add (embed h v),add_mul,at_add,map_add]
  map_smul' t a := by
    rw [Algebra.smul_def,map_mul (embed h v),mul_assoc,← scale_at,hl]
    rfl

def residueAt (z : v.localField) : v.localResidueField := by
  have : Finite k := h.1
  have := v.localResidueField_finite h
  have : FiniteDimensional k v.localResidueField := Module.Finite.of_finite
  exact ((Algebra.traceForm k v.localResidueField).toDual
    (traceForm_nondegenerate k v.localResidueField)).symm (coefficient h ω hl v z)

theorem trace_formula (z : v.localField) (a : v.localResidueField) :
    Algebra.trace k v.localResidueField (residueAt h ω hl v z * a) =
      ω (atPlace v (embed h v a * z)) := by
  have : Finite k := h.1
  have := v.localResidueField_finite h
  have : FiniteDimensional k v.localResidueField := Module.Finite.of_finite
  let e := (Algebra.traceForm k v.localResidueField).toDual
    (traceForm_nondegenerate k v.localResidueField)
  exact DFunLike.congr_fun (e.apply_symm_apply (coefficient h ω hl v z)) a

theorem trace_one (z : v.localField) :
    Algebra.trace k v.localResidueField (residueAt h ω hl v z) = ω (atPlace v z) := by
  simpa only [mul_one,map_one,one_mul] using trace_formula h ω hl v z 1

include h in
theorem ext_trace (a b : v.localResidueField)
    (he : ∀ t, Algebra.trace k v.localResidueField (a*t) =
      Algebra.trace k v.localResidueField (b*t)) : a = b := by
  have : Finite k := h.1
  have := v.localResidueField_finite h
  have : FiniteDimensional k v.localResidueField := Module.Finite.of_finite
  apply ((Algebra.traceForm k v.localResidueField).toDual
    (traceForm_nondegenerate k v.localResidueField)).injective
  exact LinearMap.ext he

theorem residue_add (x y : v.localField) :
    residueAt h ω hl v (x+y) = residueAt h ω hl v x + residueAt h ω hl v y := by
  apply ext_trace h
  intro t
  rw [add_mul,map_add,trace_formula,trace_formula,trace_formula,mul_add,at_add,map_add]

theorem residue_scalar (a : v.localResidueField) (z : v.localField) :
    residueAt h ω hl v (embed h v a * z) = a * residueAt h ω hl v z := by
  apply ext_trace h
  intro t
  rw [trace_formula,mul_comm a, mul_assoc,trace_formula,← mul_assoc,← map_mul,mul_comm t a]

theorem residue_zero_iff (z : v.localField) :
    residueAt h ω hl v z = 0 ↔ ∀ a, ω (atPlace v (embed h v a * z)) = 0 := by
  constructor
  · intro he a
    rw [← trace_formula _ _ hl,he,zero_mul,map_zero]
  intro he
  apply ext_trace h
  intro t
  rw [trace_formula,he,zero_mul,map_zero]

theorem killed (hd : vanishes h ω D) (z : v.localField)
    (hz : (lift h D).val v * z ∈ v.localIntegers) : residueAt h ω hl v z = 0 := by
  rw [residue_zero_iff]
  intro a
  apply hd
  intro w
  by_cases he : w = v
  · subst w
    rw [atPlace_same,mul_left_comm]
    exact v.localIntegers.mul_mem (embed_integral h v a) hz
  rw [atPlace_of_ne v _ he,mul_zero]
  exact w.localIntegers.zero_mem

theorem residue_kernel (hd : hasDivisor h ω D) (c : v.localField) :
    (∀ t ∈ v.localIntegers, residueAt h ω hl v (c*t) = 0) ↔
      (lift h D).val v * c ∈ v.localIntegers := by
  constructor
  · intro hv
    obtain ⟨θ,ht⟩ := exists_basic h
    have hc := (divisor_character h θ ht ω D hl).mp hd
    apply (local_conductor h _ _ v hc c).mp
    intro t h'
    rw [associated_apply,← trace_one h ω hl v,hv t h',map_zero,AddChar.map_zero_eq_one]
  intro hz t ht
  apply killed h ω hl D v ((hd D).mpr le_rfl)
  rw [← mul_assoc]
  exact v.localIntegers.mul_mem hz ht

theorem exists_nonzero (hd : hasDivisor h ω D) :
    ∃ z : v.localField, residueAt h ω hl v z ≠ 0 := by
  obtain ⟨θ,ht⟩ := exists_basic h
  obtain ⟨z,hz⟩ := local_nontrivial h _ _ v ((divisor_character h θ ht ω D hl).mp hd)
  refine ⟨z,fun he => hz ?_⟩
  rw [associated_apply,← trace_one h ω hl v,he,map_zero,AddChar.map_zero_eq_one]

theorem residue_surj (hd : hasDivisor h ω D) :
    Function.Surjective (residueAt h ω hl v) := by
  intro b
  obtain ⟨z,hz⟩ := exists_nonzero h ω hl D v hd
  exact ⟨embed h v (b / residueAt h ω hl v z) * z,
    (residue_scalar h ω hl v _ z).trans (div_mul_cancel₀ b hz)⟩

variable (x : FunctionFieldAdeleRing k F) (S : Finset (GlobalFunctionFieldPlace k F))

theorem finite_poles :
    ∃ T : Finset (GlobalFunctionFieldPlace k F), ∀ w ∉ T, (lift h D).val w * x w ∈ w.localIntegers := by
  classical
  have he := eventually_cofinite.mp ((lift h D).val * x).property
  exact ⟨he.toFinset,fun w hw => by
    by_contra hn
    exact hw (he.mem_toFinset.mpr hn)⟩

theorem finite_residues (hd : vanishes h ω D) :
    {w | residueAt h ω hl w (x w) ≠ 0}.Finite := by
  obtain ⟨T,hT⟩ := finite_poles h D x
  refine T.finite_toSet.subset ?_
  intro w hw
  by_contra hn
  exact hw (killed h ω hl D w hd _ (hT w hn))

omit [Algebra (RatFunc k) F] in
theorem finite_eval (w : GlobalFunctionFieldPlace k F) :
    (∑ u ∈ S, atPlace u (x u)) w = ∑ u ∈ S, atPlace u (x u) w :=
  map_sum (RestrictedProduct.evalRingHom _ w) _ _

theorem subtract_mem (hs : ∀ w ∉ S, (lift h D).val w * x w ∈ w.localIntegers) :
    x - ∑ u ∈ S, atPlace u (x u) ∈ box h D := by
  classical
  intro w
  change (lift h D).val w * (x w - (∑ u ∈ S, atPlace u (x u)) w) ∈ w.localIntegers
  rw [finite_eval]
  by_cases hw : w ∈ S
  · rw [Finset.sum_eq_single_of_mem w hw (fun u _ hne => atPlace_of_ne _ _ hne.symm),
      atPlace_same,sub_self,mul_zero]
    exact w.localIntegers.zero_mem
  rw [Finset.sum_eq_zero (fun u hu => atPlace_of_ne _ _ (by rintro rfl; contradiction)),
    sub_zero]
  exact hs w hw

theorem residue_sum (hd : vanishes h ω D)
    (hs : ∀ w ∉ S, (lift h D).val w * x w ∈ w.localIntegers) :
    ∑ w ∈ S, Algebra.trace k w.localResidueField (residueAt h ω hl w (x w)) = ω x := by
  simp only [trace_one]
  have h0 := hd _ (subtract_mem h D x S hs)
  rw [map_sub,sub_eq_zero,map_sum] at h0
  exact h0.symm

theorem trace_total (hw : weil h ω) :
    ∑ᶠ w, Algebra.trace k w.localResidueField (residueAt h ω hl w (x w)) = ω x := by
  obtain ⟨B,hB⟩ := hw.2.2
  obtain ⟨T,hT⟩ := finite_poles h B x
  refine (finsum_eq_sum_of_support_subset _ ?_).trans (residue_sum h ω hl B x T hB hT)
  intro w he
  by_contra hn
  exact he (by dsimp only; rw [killed h ω hl B w hB _ (hT w hn),map_zero])

theorem residue_theorem (hw : weil h ω) (a : F) :
    ∑ᶠ w : GlobalFunctionFieldPlace k F, Algebra.trace k w.localResidueField
      (residueAt h ω hl w (algebraMap F w.localField a)) = 0 :=
  (trace_total h ω hl (diagonalEmbedding h a) hw).trans (hw.2.1 a)

open IsLocalRing

theorem positive_killed (hd : vanishes h ω D) (c : v.localFieldˣ)
    (hc : D v + ordAt h v c = -1) (x : v.localIntegers) (hx : x ∈ maximalIdeal v.localIntegers) :
    residueAt h ω hl v (c.val*x.val) = 0 := by
  apply killed h ω hl D v hd
  by_cases he : x.val = 0
  · rw [he,mul_zero,mul_zero]
    exact v.localIntegers.zero_mem
  let u := Units.mk0 x.val he
  rw [mem_maximalIdeal,mem_nonunits_iff,Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hx
  have hu := (ordAt_pos_iff h v u).mpr hx
  apply (local_bound_iff h D v (c*u)).mpr
  rw [ordAt_mul]
  omega

theorem boundary_formula (hd : vanishes h ω D) (c : v.localFieldˣ)
    (hc : D v + ordAt h v c = -1) (x : v.localIntegers) :
    residueAt h ω hl v (c.val*x.val) =
      residue v.localIntegers x * residueAt h ω hl v c.val := by
  let a := residue v.localIntegers x
  have hy := (reduce_iff h v x a).mp rfl
  let y := x - integers h v a
  have he : x.val = embed h v a + y.val := by
    rw [embed_apply]
    exact congrArg Subtype.val (add_sub_cancel (integers h v a) x).symm
  rw [he,mul_add,residue_add,positive_killed h ω hl D v hd c hc y hy,add_zero,mul_comm,
      residue_scalar]

theorem boundary_ne (hd : hasDivisor h ω D) (c : v.localFieldˣ)
    (hc : D v + ordAt h v c = -1) : residueAt h ω hl v c.val ≠ 0 := by
  intro he
  have hz : (lift h D).val v * c.val ∈ v.localIntegers := by
    apply (residue_kernel h ω hl D v hd c.val).mp
    intro t ht
    rw [boundary_formula h ω hl D v ((hd D).mpr le_rfl) c hc ⟨t,ht⟩,he,mul_zero]
  have := (local_bound_iff h D v c).mp hz
  omega

def term (π : v.localFieldˣ) (i : ℤ) : v.localResidueField :=
  residueAt h ω hl v ((π ^ (-i-1)).val)

theorem term_below (hd : vanishes h ω D) (π : v.localFieldˣ) (hp : ordAt h v π = 1)
    (i : ℤ) (hi : i < D v) : term h ω hl v π i = 0 := by
  apply killed h ω hl D v hd
  apply (local_bound_iff h D v _).mpr
  rw [ordAt_zpow,hp,mul_one]
  omega

theorem term_order (hd : hasDivisor h ω D) (π : v.localFieldˣ) (hp : ordAt h v π = 1) :
    IsLeast {i | term h ω hl v π i ≠ 0} (D v) := by
  constructor
  · apply boundary_ne h ω hl D v hd (π ^ (-D v-1))
    rw [ordAt_zpow,hp,mul_one]
    omega
  intro i hi
  exact le_of_not_gt (fun he => hi (term_below h ω hl D v ((hd D).mpr le_rfl) π hp i he))

def expansion (hd : hasDivisor h ω D) (π : v.localFieldˣ) (hp : ordAt h v π = 1) :
    LaurentSeries v.localResidueField :=
  HahnSeries.ofSuppBddBelow (term h ω hl v π) ⟨D v,(term_order h ω hl D v hd π hp).2⟩

theorem coeff_expansion (hd : hasDivisor h ω D) (π : v.localFieldˣ) (hp : ordAt h v π = 1)
    (i : ℤ) : (expansion h ω hl D v hd π hp).coeff i =
      residueAt h ω hl v (π ^ (-i-1)).val := rfl

theorem expansion_ne (hd : hasDivisor h ω D) (π : v.localFieldˣ) (hp : ordAt h v π = 1) :
    expansion h ω hl D v hd π hp ≠ 0 := by
  intro he
  have hz : (expansion h ω hl D v hd π hp).coeff (D v) = 0 := by rw [he]; rfl
  exact (term_order h ω hl D v hd π hp).1 hz

theorem expansion_order (hd : hasDivisor h ω D) (π : v.localFieldˣ) (hp : ordAt h v π = 1) :
    (expansion h ω hl D v hd π hp).order = D v :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (x := expansion h ω hl D v hd π hp)
    (term_order h ω hl D v hd π hp).1)
    ((term_order h ω hl D v hd π hp).2 (mt
      (HahnSeries.coeff_order_eq_zero (x := expansion h ω hl D v hd π hp)).mp
      (expansion_ne h ω hl D v hd π hp)))

theorem coeff_neg_one (hd : hasDivisor h ω D) (π : v.localFieldˣ) (hp : ordAt h v π = 1) :
    (expansion h ω hl D v hd π hp).coeff (-1) = residueAt h ω hl v 1 := by
  rw [coeff_expansion,neg_neg,sub_self,zpow_zero]
  rfl

theorem residue_multiple (a : F) (z : v.localField) :
    residueAt h (multiple h ω a) (multiple_linear h ω hl a) v z =
      residueAt h ω hl v (algebraMap F v.localField a * z) := by
  apply ext_trace h
  intro t
  rw [trace_formula,trace_formula,multiple_apply,mul_at,diagonalEmbedding_apply,mul_left_comm]

theorem product_neg_one (a : F) (ha : hasDivisor h (multiple h ω a) D)
    (π : v.localFieldˣ) (hp : ordAt h v π = 1) :
    (expansion h (multiple h ω a) (multiple_linear h ω hl a) D v ha π hp).coeff (-1) =
      residueAt h ω hl v (algebraMap F v.localField a) := by
  rw [coeff_neg_one,residue_multiple,mul_one]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)

theorem trace_character (hw : weil h ω) :
    associated (AddChar.traceChar k hz) ω x = ζ ^ (Algebra.trace (ZMod p) k
      (∑ᶠ w, Algebra.trace k w.localResidueField (residueAt h ω hl w (x w)))).val := by
  rw [trace_total h ω hl x hw]
  exact trace_apply ω hz x

end Liuxiv.FunctionFieldDifferentialResidues
