import Conjectures.Liuxiv.FunctionFieldReducedDivisor
import Conjectures.Liuxiv.FunctionFieldSquarePrinciple

/-!
# Normalized residues and square classes of functions

Liu, 2612.0205v1, p. 62, odd characteristic. Remove each local order
using the fixed uniformizers. A global function is a square precisely
when its divisor is twice a divisor and every normalized residue is a
square. The local lifting statement fixes a prescribed residue root.
-/

noncomputable section
namespace Liuxiv.FunctionFieldLocalSquares

open Polynomial IsLocalRing FunctionFieldReducedDivisor FunctionFieldIdeleDivisor
open FunctionFieldPoleGrowth FunctionFieldSquarePrinciple

section Hensel
variable {R : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)]

theorem lift_root (ho : ringChar (ResidueField R) ≠ 2) (x : R)
    (y : ResidueField R) (hy : y ≠ 0) (he : residue R x = y^2) :
    ∃ z : R, x = z^2 ∧ residue R z = y := by
  obtain ⟨a,ha⟩ := residue_surjective (R := R) y
  let f : R[X] := X ^ 2 - C x
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide)
  have hf : f.eval a ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [f,ha,he]
  have hd : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval a)) := by
    change IsUnit (residue R (f.derivative.eval a))
    simp only [f,derivative_sub,derivative_X_pow,derivative_C,sub_zero,eval_mul,eval_natCast,eval_pow,
      eval_X,map_mul,map_pow,ha,map_natCast]
    apply isUnit_iff_ne_zero.mpr
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using mul_ne_zero (Ring.two_ne_zero ho) hy
  obtain ⟨z,hz,hza⟩ := HenselianRing.is_henselian f hm a hf hd
  have hw : z^2 - x = 0 := by simpa [IsRoot,f] using hz
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero,ha] at hza
  exact ⟨z,(sub_eq_zero.mp hw).symm,hza⟩

theorem integral_iff (ho : ringChar (ResidueField R) ≠ 2) (x : R) (hx : residue R x ≠ 0) :
    IsSquare x ↔ IsSquare (residue R x) := by
  refine ⟨IsSquare.map _,?_⟩
  rw [isSquare_iff_exists_sq,isSquare_iff_exists_sq]
  rintro ⟨y,hy⟩
  obtain ⟨z,hz,_⟩ := lift_root ho x y (by intro he; rw [he,zero_pow (by decide)] at hy; exact hx hy) hy
  exact ⟨z,hz⟩

end Hensel

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)
    (u b : (FunctionFieldAdeleRing k F)ˣ) (a : Fˣ)

include h in
theorem complete_at : IsAdicComplete (maximalIdeal v.localIntegers) v.localIntegers := by
  have := v.localIntegers_dvr h
  have := v.localIntegers_compactSpace h
  refine { prec' := ?_ }
  intro f hf
  let I := maximalIdeal v.localIntegers
  let A (n : ℕ) : Set v.localIntegers := {x | x - f n ∈ (I ^ n : Ideal v.localIntegers)}
  have hclosed (n : ℕ) : IsClosed (A n) :=
    (IsNoetherianRing.isClosed_ideal (I ^ n)).preimage
      (continuous_id.sub (continuous_const (y := f n)))
  have hne (n : ℕ) : (A n).Nonempty :=
    ⟨f n, by simp only [A,Set.mem_ofPred_eq,sub_self,Ideal.zero_mem]⟩
  have hm (n : ℕ) : A (n+1) ⊆ A n := by
    intro x hx
    have hxy : x - f (n+1) ∈ (I ^ n : Ideal v.localIntegers) :=
      (Ideal.pow_le_pow_right n.le_succ) hx
    have hy : f (n+1) - f n ∈ I ^ n := by
      simpa [I,SModEq.sub_mem] using (hf n.le_succ).symm
    change x - f n ∈ (I ^ n : Ideal v.localIntegers)
    simpa only [sub_add_sub_cancel] using (I ^ n : Ideal v.localIntegers).add_mem hxy hy
  obtain ⟨x,hx⟩ := (hclosed 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A hm hne hclosed
  refine ⟨x,fun n => ?_⟩
  symm
  simpa [I,A,SModEq.sub_mem] using Set.mem_iInter.mp hx n

include h in
theorem field_square_iff (ho : ringChar v.localResidueField ≠ 2)
    (x : v.localIntegers) (hx : residue v.localIntegers x ≠ 0) :
    IsSquare x.val ↔ IsSquare (residue v.localIntegers x) := by
  have := complete_at h v
  rw [← integral_iff ho x hx]
  refine ⟨?_,IsSquare.map v.localIntegers.subtype⟩
  rw [isSquare_iff_exists_sq,isSquare_iff_exists_sq]
  rintro ⟨z,hz⟩
  have hi : z^2 ∈ v.localIntegers := hz ▸ x.property
  exact ⟨⟨z,integral_root v z hi⟩,Subtype.ext hz⟩

theorem square_unit (ho : ringChar v.localResidueField ≠ 2) (hu : divisor h u = 0) :
    IsSquare (ideleGroupEquiv k F u v) ↔ IsSquare (unitResidue h u hu v) := by
  have hne := unitResidue_ne h u hu v
  rw [unitResidue_eq] at hne
  rw [← Units.isSquare_coe_iff,unitResidue_eq]
  exact field_square_iff h v ho _ hne

theorem unit_criterion (ho : ∀ v : GlobalFunctionFieldPlace k F, ringChar v.localResidueField ≠ 2)
    (hu : divisor h u = 0) (he : u * b^2 = diagonalUnitsEmbedding h a) :
    IsSquare a ↔ ∀ v, IsSquare (unitResidue h u hu v) := by
  rw [units_iff h,← he]
  apply forall_congr'
  intro w
  rw [← square_unit h w u (ho w) hu,map_mul,map_pow]
  refine ⟨fun hs => ?_,fun hs => hs.mul (IsSquare.sq _)⟩
  rw [pow_two] at hs
  change IsSquare (ideleGroupEquiv k F u w *
    (ideleGroupEquiv k F b w * ideleGroupEquiv k F b w)) at hs
  simpa using hs.div (show IsSquare (ideleGroupEquiv k F b w * ideleGroupEquiv k F b w)
    from ⟨_,rfl⟩)

def normalized (h : IsGlobalFunctionField k F) : Fˣ →* (FunctionFieldAdeleRing k F)ˣ where
  toFun c := diagonalUnitsEmbedding h c / lift h (principalDivisor h c)
  map_one' := by rw [map_one,principal_one,lift_zero,div_one]
  map_mul' x y := by rw [map_mul,principal_mul,lift_add,mul_div_mul_comm]

theorem normalized_apply :
    normalized h a = diagonalUnitsEmbedding h a / lift h (principalDivisor h a) := rfl

theorem normalized_zero : divisor h (normalized h a) = 0 := by
  rw [normalized_apply,div_eq_mul_inv,divisor_mul,divisor_inv,divisor_lift,
    principalDivisor,add_neg_cancel]

theorem normalized_factor (E : GlobalFunctionFieldPlace k F →₀ ℤ)
    (he : principalDivisor h a = E + E) :
    normalized h a * (lift h E) ^ 2 = diagonalUnitsEmbedding h a := by
  rw [normalized_apply,he,lift_add,pow_two,div_mul_cancel]

omit [Algebra (RatFunc k) F] in
theorem residue_char : ringChar v.localResidueField = ringChar F := by
  have : CharP k (ringChar F) := RingHom.charP (algebraMap k F) (algebraMap k F).injective _
  exact CharP.eq _ (ringChar.charP _)
    (charP_of_injective_ringHom (algebraMap k v.localResidueField).injective _)

def normalizedResidue (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) : Fˣ →* v.localResidueField where
  toFun c := unitResidue h (normalized h c) (normalized_zero h c) v
  map_one' := by simpa only [map_one] using unitResidue_one h v
  map_mul' d e := by
    have hd := normalized_zero h d
    have he := normalized_zero h e
    have hde : divisor h (normalized h d * normalized h e) = 0 := by
      rw [← map_mul,normalized_zero]
    simpa only [map_mul] using unitResidue_mul h _ _ hd he hde v

theorem normalizedResidue_apply :
    normalizedResidue h v a = unitResidue h (normalized h a) (normalized_zero h a) v := rfl

theorem normalizedResidue_ne : normalizedResidue h v a ≠ 0 :=
  unitResidue_ne h _ (normalized_zero h a) v

theorem lift_normalized (ho : ringChar F ≠ 2) (y : v.localResidueField)
    (he : normalizedResidue h v a = y^2) :
    ∃ z : v.localIntegers, (normalized h a).val v = z.val ^ 2 ∧
      residue v.localIntegers z = y := by
  have := complete_at h v
  have hy : y ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide)] at he
    exact normalizedResidue_ne h v a he
  rw [normalizedResidue_apply,unitResidue_eq] at he
  obtain ⟨z,hz,hr⟩ := lift_root (by rwa [residue_char] : ringChar v.localResidueField ≠ 2)
    _ y hy he
  exact ⟨z,congrArg Subtype.val hz,hr⟩

theorem local_global (ho : ringChar F ≠ 2) (E : GlobalFunctionFieldPlace k F →₀ ℤ)
    (he : principalDivisor h a = E + E) :
    IsSquare a ↔ ∀ w, IsSquare (normalizedResidue h w a) :=
  unit_criterion h _ _ a (fun w => by rwa [residue_char]) (normalized_zero h a)
    (normalized_factor h a E he)

theorem even_of_square (hs : IsSquare a) : parity (principalDivisor h a) = 0 := by
  obtain ⟨c,rfl⟩ := hs
  exact (parity_zero_iff _).mpr ⟨_,principal_mul h c c⟩

theorem criterion (ho : ringChar F ≠ 2) :
    IsSquare a ↔ parity (principalDivisor h a) = 0 ∧ ∀ w, IsSquare (normalizedResidue h w a) := by
  refine ⟨fun hs => ⟨even_of_square h a hs,fun w => hs.map _⟩,?_⟩
  rintro ⟨he,hu⟩
  obtain ⟨E,hE⟩ := (parity_zero_iff _).mp he
  exact (local_global h a ho E hE).mpr hu

theorem nonsquare_witness (ho : ringChar F ≠ 2) (hs : ¬ IsSquare a) :
    (∃ w, principalDivisor h a w % 2 = 1) ∨ ∃ w, ¬ IsSquare (normalizedResidue h w a) := by
  by_cases he : parity (principalDivisor h a) = 0
  · exact Or.inr (not_forall.mp fun hw => hs ((criterion h a ho).mpr ⟨he,hw⟩))
  obtain ⟨w,hw⟩ := Finsupp.support_nonempty_iff.mpr he
  exact Or.inl ⟨w,by rw [← parity_apply]; exact at_support _ (parity_reduced _) ⟨w,hw⟩⟩

theorem normalizedResidue_div (c : Fˣ) :
    normalizedResidue h v (a / c) = normalizedResidue h v a / normalizedResidue h v c := by
  rw [eq_div_iff (normalizedResidue_ne h v c),← map_mul,div_mul_cancel]

theorem ratio_test (c : Fˣ) (ho : ringChar F ≠ 2) :
    IsSquare (a / c) ↔ parity (principalDivisor h a) = parity (principalDivisor h c) ∧
      ∀ w, IsSquare (normalizedResidue h w a / normalizedResidue h w c) := by
  rw [criterion h _ ho]
  simp only [normalizedResidue_div]
  refine and_congr ?_ Iff.rfl
  rw [div_eq_mul_inv,principal_mul,principal_inv]
  constructor
  · intro he
    ext w
    have hv := DFunLike.congr_fun he w
    rw [parity_apply,Finsupp.add_apply,Finsupp.neg_apply,Finsupp.zero_apply] at hv
    rw [parity_apply,parity_apply]
    omega
  · intro he
    ext w
    have hv := DFunLike.congr_fun he w
    rw [parity_apply,parity_apply] at hv
    rw [parity_apply,Finsupp.add_apply,Finsupp.neg_apply,Finsupp.zero_apply]
    omega

end Liuxiv.FunctionFieldLocalSquares
