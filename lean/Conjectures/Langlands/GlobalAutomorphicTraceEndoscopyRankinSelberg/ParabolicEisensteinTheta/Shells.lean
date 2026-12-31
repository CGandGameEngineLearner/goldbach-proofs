
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Tiles
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Mirror
import Mathlib.Algebra.Polynomial.Eval.Defs



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open scoped Classical Topology
open Filter
namespace Lines
open VectorRR
open scoped LFInfra.ParabolicEisensteinTheta.VectorRR.CurveInst LFInfra.ParabolicEisensteinTheta LFInfra.ParabolicEisensteinTheta.VectorRR
variable {X : Curve} {n : ℕ}
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Representatives of rational projective rows with leading coordinate one. -/
def Leading {F : Type} [Field F] (x : Fin n → F) : Prop :=
  ∃ i, x i = 1 ∧ ∀ j, j < i → x j = 0

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev Ray (X : Curve) (n : ℕ) := {x : Fin n → X.F // Leading x}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem normalize (x : Fin n → X.F) (hx : x ≠ 0) :
    ∃ a : X.F, a ≠ 0 ∧ ∃ y : Ray X n, x = a • y.val := by
  let s := Finset.univ.filter fun i => x i ≠ 0
  have h : s.Nonempty := by
    obtain ⟨i,t⟩ := Function.ne_iff.mp hx
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩⟩
  let i := s.min' h
  have e : x i ≠ 0 := (Finset.mem_filter.mp (s.min'_mem h)).2
  refine ⟨_,e,⟨fun j => (x i)⁻¹*x j,i,inv_mul_cancel₀ e,?_⟩,?_⟩
  · intro j l
    have z : x j = 0 := by
      by_contra a
      exact l.not_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩))
    simp only [z,mul_zero]
  exact funext fun j => (mul_inv_cancel_left₀ e (x j)).symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem unique {x y : Ray X n} {a c : X.F} (ha : a ≠ 0) (hc : c ≠ 0)
    (e : a • x.val = c • y.val) : a = c ∧ x = y := by
  obtain ⟨i,u,s⟩ := x.property
  obtain ⟨j,t,r⟩ := y.property
  have eq (l) : a*x.val l = c*y.val l := congrFun e l
  have f : a = c := by
    rcases lt_trichotomy i j with h|rfl|h
    · have d := eq i
      rw [u,r i h,mul_one,mul_zero] at d
      exact (ha d).elim
    · simpa only [u,t,mul_one] using eq i
    have d := eq j
    rw [t,s j h,mul_one,mul_zero] at d
    exact (hc d.symm).elim
  subst c
  exact ⟨rfl,Subtype.ext (funext fun l => mul_left_cancel₀ ha (eq l))⟩


set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev Sec (U : X.Div) := {z : LSpace X U // z ≠ 0}
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def mass (U : X.Div) : ℂ := ((Nat.card (LSpace X U) : ℂ)-1)/(((X.q : ℂ))-1)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def zeta (p : ℂ) (L : Polynomial ℂ) (t : ℂ) := L.eval t / ((1-t)*(1-p*t))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Scalar Picard inputs. The permutation expresses duality on divisor classes.
The height test is the scalar box condition on a nonzero vector. -/
structure Picard (X : Curve) where
  rr : ScalarRR X
  J : Type
  [ft : Fintype J]
  [ne : Nonempty J]
  C : ℤ → J → X.Div
  degree : ∀ m i, X.deg (C m i) = m
  dualClass : ℤ → Equiv.Perm J
  duality : ∀ m i Z, mass (X.K-C m i-Z) = mass (C (X.deg X.K-m) (dualClass m i)-Z)
  height : ∀ {r : ℕ}, Frame X r → Ray X r → X.Div
  test : ∀ {r : ℕ} (D : Frame X r) (x : Ray X r) U a,
    a • x.val ∈ sections D U ↔ a ∈ LSpace X (U-height D x)
  eff : ℤ → ℕ
  origin : eff 0 = 1
  translate_mass : ∀ Z m, ∑ i : J, mass (C m i-Z) = (eff (m-X.deg Z) : ℂ)
  /-- Cancellation and the absolute counting bound for the scalar divisor Möbius sum. -/
  mobius : ∃ c : ℕ → ℂ, (∀ m, ‖c m‖ ≤ (eff m : ℝ)) ∧
    ∀ m : ℕ, ∑ ij ∈ Finset.antidiagonal m, (eff ij.1 : ℂ) * c ij.2 =
      if m = 0 then 1 else 0

scoped instance instPicardFt {X : Curve} (T : Picard X) : Fintype T.J := T.ft
scoped instance instPicardNe {X : Curve} (T : Picard X) : Nonempty T.J := T.ne
variable (T : Picard X) (D : Frame X n)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def H : ℂ := Fintype.card T.J / (((X.q : ℂ))-1)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem H0 : H T ≠ 0 := by
  have t : (X.q : ℂ) ≠ 1 := by exact_mod_cast X.large.ne'
  exact div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (sub_ne_zero.mpr t)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def degree (x : Ray X n) := X.deg (T.height D x)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev scale := VectorRR.volume D
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev twist := VectorRR.dual D
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def radius := |X.deg (VectorRR.bound D)|

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem stable : radius (twist D) = radius D := by
  unfold radius twist; rw [VectorRR.symmetric]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem sec_nz {U : X.Div} (a : Sec U) : a.val.val ≠ 0 :=
  fun e => a.property (Subtype.ext e)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def rays (U : X.Div) : (Σ x, Sec (U-T.height D x)) ≃
    {z : VectorRR.sections D U // z ≠ 0} := by
  let f (x : Ray X n) (a : Sec (U-T.height D x)) : VectorRR.sections D U :=
    ⟨a.val.val • x.val,(T.test D x U a.val.val).mpr a.val.property⟩
  have ne (x : Ray X n) (a : Sec (U-T.height D x)) : f x a ≠ 0 := by
    intro h
    obtain ⟨i,t,_⟩ := x.property
    have e : a.val.val*x.val i = 0 := congrFun (congrArg Subtype.val h) i
    rw [t,mul_one] at e
    exact sec_nz a e
  refine Equiv.ofBijective (fun p => ⟨f p.1 p.2,ne p.1 p.2⟩) ⟨?_,?_⟩
  · rintro ⟨x,a⟩ ⟨y,c⟩ h
    have e : f x a = f y c := congrArg Subtype.val h
    obtain ⟨u,rfl⟩ := unique (x := x) (y := y) (sec_nz a) (sec_nz c)
      (congrArg Subtype.val e)
    have z : a = c := Subtype.ext (Subtype.ext u)
    rw [z]
  rintro ⟨w,h⟩
  obtain ⟨a,t,x,e⟩ := normalize (X := X) w.val (fun e => h (Subtype.ext e))
  have m := (T.test D x U a).mp (e ▸ w.property)
  exact ⟨⟨x,⟨⟨a,m⟩,fun h => t (congrArg Subtype.val h)⟩⟩,Subtype.ext (Subtype.ext e.symm)⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def term (U : X.Div) := (count D U - 1)/(((X.q : ℂ))-1)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def shell (m : ℤ) := ∑ i : T.J, term D (T.C m i)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem count_rays (U : X.Div) :
    HasSum (fun x => mass (U-T.height D x)) (term D U) := by
  have : Finite (Σ x, Sec (U-T.height D x)) := Finite.of_equiv _ (rays T D U).symm
  have s (Z : Type) [Zero Z] [Finite Z] :
      HasSum (fun _ : {z : Z // z ≠ 0} => 1/(((X.q : ℂ))-1)) (((Nat.card Z : ℂ)-1)/(((X.q : ℂ))-1)) := by
    let := Fintype.ofFinite {z : Z // z ≠ 0}
    rw [(hasSum_fintype (fun _ : {z : Z // z ≠ 0} => 1/(((X.q : ℂ))-1))).summable.hasSum_iff]
    let := Fintype.ofFinite Z
    have cnt : Nat.card {z : Z // z ≠ 0} = Nat.card Z - 1 := by
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      convert Fintype.card_subtype_compl (fun z : Z => z = 0) using 1
      simp
    rw [tsum_const,cnt,nsmul_eq_mul,Nat.cast_sub Nat.card_pos,Nat.cast_one]
    ring
  rw [term]
  exact (((rays T D U).hasSum_iff.mpr (s (VectorRR.sections D U)))).sigma fun x => s ↥(LSpace X (U-T.height D x))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem expand (m : ℤ) : HasSum (fun x => (T.eff (m-degree T D x) : ℂ)) (shell T D m) := by
  refine (hasSum_sum (s := Finset.univ) (fun i _ => count_rays T D (T.C m i))).congr_fun fun x => ?_
  exact (T.translate_mass (T.height D x) m).symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem reflect (m : ℤ) : shell T D m = scale D * (((X.q : ℂ)^n))^m *
    (shell T (twist D) (((2*(X.genus : ℤ)-2))-m)+H T) - H T := by
  have t : ∑ i, term (twist D) (X.K-T.C m i) = shell T (twist D) (((2*(X.genus : ℤ)-2))-m) := by
    unfold shell
    apply Fintype.sum_equiv (T.dualClass m)
    intro i
    apply (count_rays T (twist D) _).unique
    refine (count_rays T (twist D) _).congr_fun fun x => ?_
    simpa only [X.canonical] using T.duality m i (T.height (twist D) x)
  have e : H T = ∑ _ : T.J, 1/(((X.q : ℂ))-1) := by simp [H,nsmul_eq_mul,div_eq_mul_inv]
  rw [shell,← t,e,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Fintype.sum_congr
  intro i
  rw [term,term,VectorRR.dual_count D _ T.rr,T.degree]
  unfold scale twist
  ring

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem low (m : ℤ) (h : m < -radius D) : shell T D m = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  have e : count D (T.C m a) = 1 := by
    have t : X.deg (T.C m a+VectorRR.bound D) < 0 := by
      have : X.deg (VectorRR.bound D) ≤ radius D := le_abs_self _
      rw [map_add,T.degree]; omega
    let : Subsingleton (VectorRR.sections D (T.C m a)) := by
      have z (x : VectorRR.sections D (T.C m a)) (i : Fin n) : x.val i = 0 :=
        X.negative _ t _ (VectorRR.finite_bound D _ x i)
      exact ⟨fun x y => Subtype.ext (funext fun i => (z x i).trans (z y i).symm)⟩
    simp [VectorRR.count]
  rw [term,e,sub_self,zero_div]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem mirror : Mirror (shell T D) (shell T (twist D)) (((X.q : ℂ)^n)) (scale D) (H T) ((2*(X.genus : ℤ)-2)) (-radius D) where
  nz := pow_ne_zero _ (q0 X)
  low := low T D
  other m h := low T (twist D) m (by rwa [stable])
  reflect := reflect T D

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def numerator := num (((X.q : ℂ)^n)) (shell T D)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem functional_equation {u : ℂ} (hu : u ≠ 0) :
    numerator T D u = scale D * (((X.q : ℂ)^n))^(((2*(X.genus : ℤ)-2))+1) * u^(((2*(X.genus : ℤ)-2))+2) * numerator T (twist D) (u⁻¹/(((X.q : ℂ)^n))) := by
  have h := mirror T (twist D)
  rw [stable,show twist (twist D) = D from VectorRR.dual_dual D] at h
  exact (mirror T D).reciprocity h hu

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem residue_value :
    numerator T D (((X.q : ℂ)^n))⁻¹ = H T * scale D * (1-(((X.q : ℂ)^n))⁻¹) := (mirror T D).top
end Lines

end LFInfra.ParabolicEisensteinTheta
end
