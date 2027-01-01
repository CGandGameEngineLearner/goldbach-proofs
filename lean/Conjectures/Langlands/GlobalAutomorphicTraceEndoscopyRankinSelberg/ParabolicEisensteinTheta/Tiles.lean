
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Lattice
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta
private lemma rzpow_mul (a : ℂ) (m n : ℤ) : a ^ (m * n) = (a ^ m) ^ n := zpow_mul a m n

open Matrix
open scoped Classical
namespace VectorRR
open scoped LFInfra.ParabolicEisensteinTheta.VectorRR.CurveInst LFInfra.ParabolicEisensteinTheta
variable {X : Curve} {n : ℕ}
variable (g : Frame X n)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev base := lattice g 0
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev floorGroup := (lattice (1 : (Frame X n)) (-bound g)).addSubgroupOf (base g)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev Tiles := (base g) ⧸ (floorGroup g)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
scoped instance tileFinite : Finite (Tiles g) := by
  let : CompactSpace (base g) := isCompact_iff_compactSpace.mp (compact g 0)
  exact (floorGroup g).quotient_finite_of_isOpen ((open_lattice (1 : (Frame X n)) _).preimage
    (continuous_subtype_val (p := fun x => x ∈ base g)))



set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
scoped instance tileFintype : Fintype (Tiles g) := Fintype.ofFinite _



set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem floor_iff (x : base g) : x ∈ floorGroup g ↔ ∀ i, x.val i ∈ X.box (-bound g) := by
  change (∀ i, ((1 : (Frame X n)).val *ᵥ x.val) i ∈ _) ↔ _
  rw [Units.val_one,one_mulVec]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem floor_le (x : (Fin n → X.A)) (h : ∀ i, x i ∈ X.box (-bound g)) : x ∈ base g :=
  small g 0 _ (by simpa using h)

variable (U : X.Div)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def up (U : X.Div) (x : (Fin n → X.A)) : (Fin n → X.A) := (X.scale U).val • x
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def down (U : X.Div) (x : (Fin n → X.A)) : (Fin n → X.A) := ((X.scale U)⁻¹).val • x
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem up_down (x : (Fin n → X.A)) : up U (down U x) = x := by
  rw [up,down,smul_smul,Units.mul_inv,one_smul]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem down_up (x : (Fin n → X.A)) : down U (up U x) = x := by
  rw [up,down,smul_smul,Units.inv_mul,one_smul]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem scale_iff (x : (Fin n → X.A)) : up U x ∈ base g ↔ x ∈ lattice g U := by
  change (∀ i, (g.val *ᵥ ((X.scale U).val • x)) i ∈ X.box 0) ↔ _
  simp only [mulVec_smul,Pi.smul_apply,smul_eq_mul,X.shift,zero_add]
  rfl

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem down_mem (x : base g) : down U x.val ∈ lattice g U :=
  (scale_iff g U _).mp (by rw [up_down]; exact x.property)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem down_floor (x : (Fin n → X.A)) :
    (∀ i, down U x i ∈ X.box (U-bound g)) ↔ ∀ i, x i ∈ X.box (-bound g) := by
  apply forall_congr'
  intro i
  have e := X.shift U (down U x i) (-bound g)
  rw [neg_add_eq_sub,show (X.scale U).val * down U x i = x i from congrFun (up_down U x) i] at e
  exact e.symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def label (x : sections g U) : base g :=
  ⟨-up U (diagonals x.val),(base g).neg_mem ((scale_iff g U _).mpr x.property)⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev Pieces (a : Tiles g) := ∀ i : Fin n, fiber X (U-bound g) (down U a.out.val i)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def values (x : Fin n → X.F) (a : Tiles g) :=
  ∀ i, down U a.out.val i + ((X.diag)) (x i) ∈ X.box (U-bound g)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem tile_iff (x : sections g U) (a : Tiles g) :
    (label g U x : Tiles g) = a ↔ values g U x.val a := by
  have h : (label g U x : Tiles g) = a ↔ -label g U x + a.out ∈ floorGroup g := by
    rw [← QuotientAddGroup.eq,show (a.out : Tiles g) = a from Quotient.out_eq a]
  rw [h,floor_iff,← down_floor g U]
  have e : down U (-label g U x + a.out).val = down U a.out.val + diagonals x.val := by
    change down U (- -up U (diagonals x.val) + a.out.val) = _
    rw [neg_neg,add_comm]
    unfold down
    rw [smul_add,show ((X.scale U)⁻¹).val • up U (diagonals x.val) = _ from down_up U _]
  rw [e]; rfl

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def pieces : sections g U ≃ Σ a : Tiles g, Pieces g U a := by
  let f (x : sections g U) := (label g U x : Tiles g)
  refine (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight fun a => ?_)
  refine Equiv.ofBijective (fun x i => ⟨x.val.val i,(tile_iff g U x.val a).mp x.property i⟩)
    ⟨fun x y e => Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))),?_⟩
  intro y
  let z := fun i => (y i).val
  have m : down U a.out.val + diagonals z ∈ lattice g U :=
    small g U _ (fun i => (y i).property)
  have t : diagonals z ∈ lattice g U := ((lattice g U).add_mem_cancel_left (down_mem g U _)).mp m
  exact ⟨⟨⟨z,t⟩,(tile_iff g U _ a).mpr (fun i => (y i).property)⟩,rfl⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
scoped instance finite_sections : Finite (sections g U) := Finite.of_equiv _ (pieces g U).symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev Frequencies := Fin n → ↥(LSpace X (X.K - (U-bound g)))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def castVec (a : Frequencies g U) : Fin n → X.F := fun i => (a i).val
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def phase (a : Frequencies g U) (x : (Fin n → X.A)) := X.ψ (diagonals (castVec g U a) ⬝ᵥ x)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem phase_add (a : Frequencies g U) (x y : (Fin n → X.A)) :
    phase g U a (x+y) = phase g U a x * phase g U a y := by
  rw [phase,dotProduct_add,AddChar.map_add_eq_mul]; rfl

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem phase_small (a : Frequencies g U) (x : (Fin n → X.A)) (h : ∀ i, x i ∈ X.box ((U-bound g))) :
    phase g U a x = 1 := by
  rw [phase,dotProduct,char_sum]
  exact Finset.prod_eq_one fun i _ =>
    (X.polar ((U-bound g)) _).mpr ((diag_box _ _).mpr (a i).property) _ (h i)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem translate (a : Frequencies g U) (x y : base g) (h : (x : Tiles g) = y) :
    phase g U a (down U x.val) = phase g U a (down U y.val) := by
  have e := (down_floor g U _).mpr ((floor_iff g _).mp (QuotientAddGroup.eq.mp h))
  have t := phase_small g U a _ e
  have s : down U y.val = down U x.val + down U (-x+y).val := by
    change down U y.val = down U x.val + down U (-x.val+y.val)
    unfold down; rw [← smul_add,add_neg_cancel_left]
  rw [s,phase_add,t,mul_one]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def character (a : Frequencies g U) : AddChar (Tiles g) ℂ where
  toFun u := phase g U a (down U u.out.val)
  map_zero_eq_one' := by
    have t := translate g U a (0 : Tiles g).out 0 (by
      rw [show ((0 : Tiles g).out : Tiles g) = 0 from Quotient.out_eq _]; rfl)
    rw [t]; simp [phase,down]
  map_add_eq_mul' x y := by
    have t := translate g U a (x+y).out (x.out+y.out) (by
      rw [show ((x+y).out : Tiles g) = x+y from Quotient.out_eq _]
      exact congrArg₂ (· + ·) (show (x.out : Tiles g) = x from Quotient.out_eq x).symm
        (show (y.out : Tiles g) = y from Quotient.out_eq y).symm)
    rw [t,show down U (x.out+y.out).val = down U x.out.val + down U y.out.val
      from smul_add _ _ _,phase_add]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem detects (a : Frequencies g U) : character g U a = 0 ↔
    castVec g U a ∈ sections (dual g) (X.K-U) := by
  change _ ↔ diagonals (castVec g U a) ∈ lattice (dual g) (X.K-U)
  rw [← polarity]
  constructor
  · intro h x hx
    let y : base g := ⟨up U x,(scale_iff g U x).mpr hx⟩
    have t := translate g U a (y : Tiles g).out y (Quotient.out_eq _)
    change character g U a y = phase g U a (down U (up U x)) at t
    rw [h,down_up] at t
    exact t.symm
  intro h
  ext u
  exact h _ (down_mem g U u.out)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem dual_bound (x : sections (dual g) (X.K-U)) (i : Fin n) :
    x.val i ∈ LSpace X (X.K - ((U-bound g))) := by
  rw [← diag_box,← X.polar]
  intro u h
  have m : Pi.single i u ∈ lattice g U := by
    apply small
    intro j
    by_cases e : j = i
    · simpa [e] using h
    simp [e]
  have t := (polarity g U (diagonals x.val)).mpr x.property _ m
  rw [dotProduct_single] at t
  exact t

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def annihilator : {a : Frequencies g U // character g U a = 0} ≃ sections (dual g) (X.K-U) where
  toFun a := ⟨_,(detects g U _).mp a.property⟩
  invFun x := ⟨fun i => ⟨x.val i,dual_bound g U x i⟩,(detects g U _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
variable (hr : ScalarRR X)
include hr in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem fourier (a : Tiles g) :
    (Nat.card (Pieces g U a) : ℂ) = (rrPower X ((U-bound g)))^n *
      ∑ y : Frequencies g U, character g U y a := by
  rw [Pieces,Nat.card_pi,Nat.cast_prod]
  simp_rw [hr (U-bound g)]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.prod_sum]
  exact congrArg ((rrPower X ((U-bound g)))^n * ·) (Finset.sum_congr rfl fun y _ =>
    (char_sum (fun i => ((X.diag)) (y i).val * down U a.out.val i) Finset.univ).symm)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def count (U : X.Div) : ℂ := Nat.card (sections g U)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def volume := (Fintype.card (Tiles g) : ℂ) * (rrPower X (-bound g)) ^ n

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem vol_nonzero : volume g ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (pow_ne_zero _ (zpow_ne_zero _ (q0 X)))

include hr in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem poisson : count g U = rrPower X ((U-bound g))^n * (Fintype.card (Tiles g) : ℂ) *
    count (dual g) (X.K-U) := by
  rw [count,Nat.card_congr (pieces g U),Nat.card_sigma,Nat.cast_sum]
  simp_rw [fourier g U hr]
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [AddChar.sum_eq_ite]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,count,← Nat.card_congr (annihilator g U),
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  ring

include hr in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem dual_count : count g U = volume g * (((X.q : ℂ)^n))^(X.deg U) * count (dual g) (X.K-U) := by
  rw [poisson g U hr,volume]
  have h : rrPower X ((U-bound g)) = rrPower X (-bound g) * ((X.q : ℂ))^(X.deg U) := by
    rw [rrPower,rrPower,map_sub,map_neg,← zpow_add₀ (q0 X)]; congr 1; ring
  rw [h,mul_pow,← zpow_natCast ((X.q : ℂ)) n,← zpow_natCast (((X.q : ℂ))^(X.deg U)) n,← rzpow_mul,← rzpow_mul,
    mul_comm (X.deg U) (n : ℤ)]
  ring

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem finite_bound (x : sections g U) (i : Fin n) :
    x.val i ∈ LSpace X (U+bound g) := by
  let y : sections (dual (dual g)) (X.K-(X.K-U)) :=
    ⟨x.val,by rw [dual_dual,sub_sub_cancel]; exact x.property⟩
  have h := dual_bound (dual g) (X.K-U) y i
  rw [symmetric,← sub_add_eq_sub_sub,sub_sub_cancel] at h
  exact h
end VectorRR

end LFInfra.ParabolicEisensteinTheta
end
