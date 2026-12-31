import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Tangent

namespace TupleDer
noncomputable section
variable {k : Type} [Field k] [CharZero k] {n : ℕ}
local instance : LieRing (M k n) := LieRing.ofAssociativeRing

omit [CharZero k] in
theorem pow_scalar (c : k) (A : M k n) (m : ℕ) :
    (c • A) ^ m = c ^ m • A ^ m := smul_pow c A m

open Polynomial

def eco (A : M k n) (t : Fin n × Fin n) : Polynomial k :=
  ∑ i ∈ Finset.range (nilpotencyClass A), monomial i ((A^i) t.1 t.2 / (i.factorial : k))

omit [CharZero k] in
theorem eco_coeff {A : M k n} (ha : IsNilpotent A) (t) (i : ℕ) :
    (eco A t).coeff i = (A^i) t.1 t.2 / (i.factorial : k) := by
  rw [eco,finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [coeff_monomial,Ne.symm ne]
  intro nn
  have z : A^i = 0 := pow_eq_zero_of_le
    (Nat.le_of_not_gt (fun h => nn (Finset.mem_range.mpr h))) (pow_nilpotencyClass ha)
  simp [z]

theorem eco_eval {A : M k n} (ha : IsNilpotent A) (t) (x : k) :
    (eco A t).eval x = (IsNilpotent.exp (x • A)) t.1 t.2 := by
  have h : (x • A)^nilpotencyClass A = 0 := by
    rw [pow_scalar,pow_nilpotencyClass ha,smul_zero]
  rw [IsNilpotent.exp_eq_sum h,eco,eval_finsetSum,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_monomial,pow_scalar,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,
    Algebra.smul_def]
  simp
  ring

theorem eco_deriv {A : M k n} (ha : IsNilpotent A) (t : Fin n × Fin n) :
    derivative (eco A t) = ∑ i, A i t.2 • eco A (t.1,i) := by
  ext j
  simp only [coeff_derivative,finsetSum_coeff,Polynomial.smul_eq_C_mul,coeff_C_mul,eco_coeff ha]
  rw [pow_succ,Matrix.mul_apply,Nat.factorial_succ,Nat.cast_mul,Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  rw [Nat.cast_add_one]

def ray (A : M k n) : R k n →ₐ[k] Polynomial k := MvPolynomial.aeval (eco A)

omit [CharZero k] in
theorem ray_X (A : M k n) (t) : ray A (MvPolynomial.X t) = eco A t :=
  MvPolynomial.aeval_X _ _

theorem ray_eval {A : M k n} (ha : IsNilpotent A) (p : R k n) (x : k) :
    (ray A p).eval x = MvPolynomial.eval (fun t => (IsNilpotent.exp (x • A)) t.1 t.2) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [ray]
  | add p q hp hq => simp only [map_add,eval_add,hp,hq]
  | mul_X p t hp => simp only [map_mul,eval_mul,ray_X,hp,MvPolynomial.eval_X,eco_eval ha]

theorem differential {A : M k n} (ha : IsNilpotent A) (p : R k n) :
    derivative (ray A p) = ray A (d A p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change derivative (ray A (algebraMap k (R k n) c)) = ray A (d A (algebraMap k (R k n) c))
    rw [AlgHom.commutes,Derivation.map_algebraMap,map_zero]
    exact derivative_C
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p t hp =>
    simp only [map_mul,derivative_mul,Derivation.leibniz,smul_eq_mul,ray_X,hp,map_add,
      eco_deriv ha,act,map_sum,map_smul]
    ring

theorem ray_zero {A : M k n} (ha : IsNilpotent A) {H : Subgroup (M k n)ˣ}
    (hx : A ∈ lie H) (p : R k n) (hp : van H p) : ray A p = 0 := by
  have h : ∀ N : ℕ, ∀ q : R k n, van H q → (ray A q).natDegree ≤ N → ray A q = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro q hq le
      have hder : derivative (ray A q) = 0 := by
        by_cases eq : (ray A q).natDegree = 0
        · exact derivative_eq_zero.mpr eq
        rw [differential ha]
        refine ih (ray A (d A q)).natDegree ?_ _ (hx q hq) le_rfl
        rw [← differential ha]
        exact (natDegree_derivative_lt eq).trans_le le
      have h0 : (ray A q).eval 0 = 0 := by
        rw [ray_eval ha,zero_smul,IsNilpotent.exp_zero]
        exact hq 1
      rw [eq_C_of_derivative_eq_zero hder, coeff_zero_eq_eval_zero, h0,map_zero]
  exact h _ p hp le_rfl

theorem exp_in {A : M k n} (ha : IsNilpotent A) {H : Subgroup (M k n)ˣ}
    (hx : A ∈ lie H)
    (hc : ∀ g : (M k n)ˣ, (∀ p, van H p → MvPolynomial.eval (fun t => g.val t.1 t.2) p = 0) → g ∈ H) :
    ∃ g : H, g.val.val = IsNilpotent.exp A := by
  let u := (IsNilpotent.isUnit_exp ha).unit
  refine ⟨⟨u,hc u ?_⟩,rfl⟩
  intro p hp
  have ht := ray_eval ha p 1
  rw [ray_zero ha hx p hp,eval_zero,one_smul] at ht
  exact ht.symm

theorem trivial_exp {A : M k n} (ha : IsNilpotent A)
    (ht : ∀ x : k, IsNilpotent.exp (x • A) = 1) : A = 0 := by
  ext i j
  have he : eco A (i,j) = C ((1 : M k n) i j) := by
    apply Polynomial.funext
    intro x
    rw [eco_eval ha,ht,eval_C]
  have hz := eco_coeff ha (i,j) 1
  rw [he] at hz
  simpa using hz.symm

end
end TupleDer
namespace TupleDer
variable {k : Type} [Field k] {n : ℕ}
local instance : LieRing (M k n) := LieRing.ofAssociativeRing

def trRad (H : Subgroup (M k n)ˣ) : LieSubalgebra k (M k n) :=
  ⟨⟨⟨⟨{A | A ∈ lie H ∧ ∀ B ∈ lie H, Matrix.trace (A * B) = 0},by
    intro a b ha hb
    exact ⟨(lie H).add_mem ha.1 hb.1,fun c hc => by
      rw [add_mul,Matrix.trace_add,ha.2 c hc,hb.2 c hc,add_zero]⟩⟩,by
      exact ⟨(lie H).zero_mem,fun c _ => by rw [zero_mul,Matrix.trace_zero]⟩⟩,by
    intro t a ha
    exact ⟨(lie H).smul_mem t ha.1,fun c hc => by
      rw [smul_mul_assoc,Matrix.trace_smul,ha.2 c hc,smul_zero]⟩⟩,by
    intro x y hx hy
    refine ⟨(lie H).lie_mem hx.1 hy.1,fun z hz => ?_⟩
    have e : Matrix.trace (x*(y*z-z*y)) = 0 := hx.2 _ ((lie H).lie_mem hy.1 hz)
    rw [mul_sub,Matrix.trace_sub,← mul_assoc,← mul_assoc] at e
    rw [Ring.lie_def,sub_mul,Matrix.trace_sub,Matrix.trace_mul_cycle y x z,Matrix.trace_mul_cycle z y x]
    exact e⟩

def ctr (H : Subgroup (M k n)ˣ) : Submodule k (M k n) :=
  ⟨⟨⟨{A | A ∈ trRad H ∧ ∀ x ∈ trRad H, x * A = A * x},by
    intro a b ha hb
    exact ⟨(trRad H).add_mem ha.1 hb.1,fun c hc => by
      rw [mul_add,add_mul,ha.2 c hc,hb.2 c hc]⟩⟩,by
      exact ⟨(trRad H).zero_mem,fun c _ => by rw [mul_zero,zero_mul]⟩⟩,by
    intro t a ha
    exact ⟨(trRad H).smul_mem t ha.1,fun c hc => by
      rw [smul_mul_assoc,mul_smul_comm,ha.2 c hc]⟩⟩

theorem trRad_invariant {H : Subgroup (M k n)ˣ} (g : H) {A : M k n} (ha : A ∈ trRad H) :
    g.val.val * A * (↑g.val⁻¹ : M k n) ∈ trRad H := by
  refine ⟨by simpa only [Subgroup.coe_inv,inv_inv] using invariant g⁻¹ ha.1,fun B hb => ?_⟩
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm g.val.val,mul_assoc,mul_assoc]
  simpa only [mul_assoc] using ha.2 _ (invariant g hb)

theorem ctr_invariant {H : Subgroup (M k n)ˣ} (g : H) {A : M k n} (ha : A ∈ ctr H) :
    g.val.val * A * (↑g.val⁻¹ : M k n) ∈ ctr H := by
  refine ⟨trRad_invariant g ha.1,fun X hx => ?_⟩
  have eq := congrArg (fun Y => g.val.val * Y * (↑g.val⁻¹ : M k n))
    (ha.2 _ (trRad_invariant g⁻¹ hx))
  simpa [mul_assoc] using eq

end TupleDer
namespace LieCenter
open LieAlgebra
variable {k : Type} [Field k] {n : ℕ}
local instance : LieRing (Matrix (Fin n) (Fin n) k) := LieRing.ofAssociativeRing

theorem central (I : LieSubalgebra k (Matrix (Fin n) (Fin n) k)) (hi : I ≠ ⊥)
    (nil : ∀ x ∈ I, IsNilpotent x) :
    ∃ y ∈ I, y ≠ 0 ∧ ∀ x ∈ I, x*y = y*x := by
  have : Nontrivial I := by
    by_contra! h
    apply hi
    refine bot_unique (fun x hx => ?_)
    have e : (⟨x,hx⟩ : I) = 0 := Subsingleton.elim _ _
    exact (congrArg Subtype.val e : x = 0)
  have : LieRing.IsNilpotent I :=
    (LieAlgebra.isNilpotent_iff_forall (R := k) (L := I)).mpr (fun x =>
      LieAlgebra.isNilpotent_ad_of_isNilpotent (nil _ x.property))
  have : Nontrivial (center k I) := LieAlgebra.non_trivial_center_of_isNilpotent
  obtain ⟨y,hy⟩ := exists_ne (0 : center k I)
  refine ⟨y.val.val,y.val.property,(fun h => hy (Subtype.ext (Subtype.ext h))),fun x hx => ?_⟩
  have q : ⁅(⟨x,hx⟩ : I),y.val⁆ = 0 := y.property _
  exact sub_eq_zero.mp (congrArg Subtype.val q)

end LieCenter
namespace TupleDer
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}
local instance : LieRing (M k n) := LieRing.ofAssociativeRing
open IsNilpotent

def conjMap (g : (M k n)ˣ) : M k n →+* M k n where
  toFun a := g.val * a * (↑g⁻¹ : M k n)
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [mul_add,add_mul]

theorem ctr_nil {H : Subgroup (M k n)ˣ} {A : M k n} (ha : A ∈ ctr H) : IsNilpotent A :=
  radical H A ha.1.1 ha.1.2

def flows (H : Subgroup (M k n)ˣ) : Subgroup H :=
  ⟨⟨⟨{g | ∃ A ∈ ctr H, g.val.val = exp A},by
    rintro g h ⟨A,ha,ea⟩ ⟨B,hb,eb⟩
    refine ⟨A+B,(ctr H).add_mem ha hb,?_⟩
    change g.val.val * h.val.val = _
    rw [ea,eb,exp_add_of_commute (show Commute A B from hb.2 _ ha.1) (ctr_nil ha) (ctr_nil hb)]⟩,by
    exact ⟨0,(ctr H).zero_mem,exp_zero.symm⟩⟩,by
    rintro g ⟨A,ha,ea⟩
    refine ⟨-A,(ctr H).neg_mem ha,?_⟩
    have e : g.val.val * exp (-A) = 1 := by rw [ea,exp_mul_exp_neg_self (ctr_nil ha)]
    change (↑g.val⁻¹ : M k n) = exp (-A)
    calc
      _ = (↑g.val⁻¹ : M k n) * (g.val.val * exp (-A)) := by rw [e,mul_one]
      _ = _ := by rw [← mul_assoc,Units.inv_mul,one_mul]⟩

theorem flows_normal (H : Subgroup (M k n)ˣ) : (flows H).Normal := by
  constructor
  rintro u ⟨A,ha,e⟩ g
  refine ⟨_,ctr_invariant g ha,?_⟩
  change conjMap g.val u.val.val = exp (conjMap g.val A)
  rw [e,map_exp (ctr_nil ha)]

theorem trace_nd (H : Subgroup (M k n)ˣ)
    (hc : ∀ g : (M k n)ˣ, (∀ p, van H p → MvPolynomial.eval (fun t => g.val t.1 t.2) p = 0) → g ∈ H)
    (hr : ∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥)
    (X : M k n) (hx : X ∈ lie H) (hz : ∀ Y ∈ lie H, Matrix.trace (X * Y) = 0) : X = 0 := by
  have hn : flows H = ⊥ := by
    refine hr _ (flows_normal H) ?_
    intro u
    obtain ⟨A,ha,ea⟩ := u.property
    rw [ea]
    exact isNilpotent_exp_sub_one (ctr_nil ha)
  have hi : trRad H = ⊥ := by
    by_contra he
    obtain ⟨A,ha,hne,hcomm⟩ := LieCenter.central (trRad H) he
      (fun B hb => radical H B hb.1 hb.2)
    have ha' : A ∈ ctr H := ⟨ha,hcomm⟩
    apply hne
    apply trivial_exp (ctr_nil ha')
    intro t
    have hb := (ctr H).smul_mem t ha'
    obtain ⟨g,eg⟩ := exp_in (ctr_nil hb) hb.1.1 hc
    have hg : g ∈ flows H := ⟨_,hb,eg⟩
    rw [hn,Subgroup.mem_bot] at hg
    rw [← eg,hg]
    rfl
  have hm : X ∈ trRad H := ⟨hx,hz⟩
  rw [hi] at hm
  exact hm
end
end TupleDer
