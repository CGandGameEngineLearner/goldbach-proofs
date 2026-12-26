import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.LiftPositive
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Peak

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Window
section
/- Polar -/
section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace GammaProg.Poles
variable {p Q a i j k : ℕ} [Fact p.Prime]

def phi (R : Type) [CommRing R] (Q : ℕ) : R[X] := (X+1)^Q-1

def jet (R : Type) [CommRing R] (Q a j : ℕ) : R[X] := (X+1)^a*phi R Q^j

def c (R : Type) [CommRing R] (Q a i j : ℕ) := (jet R Q a j).coeff i

section
variable (R : Type) [CommRing R]

lemma phi_zero (Q : ℕ) : (phi R Q).coeff 0 = 0 := by
  simp [phi,coeff_X_add_one_pow]

lemma phi_pos (Q i : ℕ) : (phi R Q).coeff (i+1) = Q.choose (i+1) := by
  rw [phi,coeff_sub,coeff_X_add_one_pow,coeff_one,ite_eq_right (by omega),sub_zero]

lemma low (Q a : ℕ) (h : i < j) : c R Q a i j = 0 := by
  obtain ⟨P,hP⟩ := X_dvd_iff.mpr (phi_zero R Q)
  rw [c,jet,hP,mul_pow,← mul_assoc,mul_comm _ (X^j),mul_assoc,coeff_X_pow_mul']
  simp [Nat.not_le.mpr h]

lemma first (Q a i : ℕ) : c R Q a i 0 = a.choose i := by
  rw [c,jet,pow_zero,mul_one,coeff_X_add_one_pow]

lemma top (Q a i : ℕ) : c R Q a i i = (Q:R)^i := by
  obtain ⟨P,hP⟩ := X_dvd_iff.mpr (phi_zero R Q)
  have hp := phi_pos R Q 0
  rw [hP,coeff_X_mul,zero_add,Nat.choose_one_right] at hp
  rw [c,jet,hP,mul_pow,← mul_assoc,mul_comm _ (X^i),mul_assoc]
  conv_lhs => arg 2; rw [← zero_add i]
  rw [coeff_X_pow_mul,mul_coeff_zero,coeff_X_add_one_pow]
  change _ * constantCoeff (P ^ i) = _
  rw [map_pow,show constantCoeff P = (Q:R) from hp,
    Nat.choose_zero_right,Nat.cast_one,one_mul]

lemma advance (Q a i j : ℕ) : c R Q (a+1) (i+1) j =
    c R Q a i j + c R Q a (i+1) j := by
  have he : jet R Q (a+1) j = jet R Q a j * X + jet R Q a j := by
    simp only [jet,pow_succ];ring
  rw [c,he,coeff_add,coeff_mul_X]
  rfl

lemma adv_zero (Q a j : ℕ) : c R Q (a+1) 0 j = c R Q a 0 j := by
  rcases j with _|j
  · simp only [first,Nat.choose_zero_right]
  · rw [low R _ _ (Nat.succ_pos _),low R _ _ (Nat.succ_pos _)]

lemma turn (Q a i j : ℕ) : c R Q (a+Q) i j = c R Q a i j + c R Q a i (j+1) := by
  have he : jet R Q (a+Q) j = jet R Q a j + jet R Q a (j+1) := by
    simp only [jet,phi,pow_add,pow_succ];ring
  rw [c,he,coeff_add];rfl

lemma derivative_phi (Q : ℕ) :
    (X+1) * derivative (phi R Q) = C (Q:R) * (phi R Q + 1) := by
  rcases Q with _|Q
  · simp [phi]
  rw [phi,derivative_sub,derivative_one,sub_zero,derivative_pow,
    derivative_add,derivative_X,derivative_one,add_zero,mul_one,sub_add_cancel,
    Nat.succ_sub_one,pow_succ]
  ring

lemma derivative_jet (Q a j : ℕ) :
    (X+1) * derivative (jet R Q a (j+1)) =
      C ((a:R)+Q*(j+1)) * jet R Q a (j+1) +
      C ((Q:R)*(j+1)) * jet R Q a j := by
  have h : (X+1) * derivative ((X+1)^a:R[X]) = C (a:R) * (X+1)^a := by
    simpa only [phi,derivative_sub,derivative_one,sub_zero,sub_add_cancel]
      using derivative_phi R a
  rw [jet,derivative_mul,derivative_pow (phi R Q),Nat.add_sub_cancel]
  simp only [jet,map_add,map_mul,map_one,Nat.cast_succ,pow_succ]
  linear_combination phi R Q ^ j * phi R Q * h +
    ((X+1)^a * (C (j:R)+1) * phi R Q^j) * derivative_phi R Q

lemma euler_coeff (P : R[X]) (i : ℕ) :
    ((X+1) * derivative P).coeff i =
      i * P.coeff i + ((i:R)+1)*P.coeff (i+1) := by
  rw [add_mul,one_mul,coeff_add,coeff_derivative]
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]; ring

lemma rec (Q a i j : ℕ) :
    i * c R Q a i (j+1) + ((i:R)+1)*c R Q a (i+1) (j+1) =
      ((a:R)+Q*(j+1))*c R Q a i (j+1) + (Q:R)*(j+1)*c R Q a i j := by
  simpa only [euler_coeff,coeff_add,coeff_C_mul,c] using
    congrArg (fun P : R[X] => P.coeff i) (derivative_jet R Q a j)

lemma rec_zero (Q a i : ℕ) :
    i * c R Q a i 0 + ((i:R)+1)*c R Q a (i+1) 0 =
      (a:R)*c R Q a i 0 := by
  have h : (X+1) * derivative (jet R Q a 0) = C (a:R) * jet R Q a 0 := by
    simpa only [jet,pow_zero,mul_one,phi,derivative_sub,derivative_one,sub_zero,sub_add_cancel]
      using derivative_phi R a
  simpa only [euler_coeff,coeff_C_mul,c] using
    congrArg (fun P : R[X] => P.coeff i) h
end

section
variable {r : ℝ}

lemma phi_bound (hr : 1 ≤ r) (hq : ‖(Q:ℂ_[p])‖ * r ≤ 1) (i : ℕ) :
    ‖(phi ℂ_[p] Q).coeff i‖ * r^2 ≤ r^i := by
  rcases i with _|_|i
  · rw [phi_zero,norm_zero,zero_mul,pow_zero];norm_num
  · rw [phi_pos,zero_add,Nat.choose_one_right,pow_one,pow_two,← mul_assoc]
    exact mul_le_of_le_one_left (by linarith) hq
  · rw [phi_pos]
    refine le_trans (mul_le_of_le_one_left (sq_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one _ _)) (pow_le_pow_right₀ hr (by omega))

lemma cost (hr : 1 ≤ r) (hq : ‖(Q:ℂ_[p])‖ * r ≤ 1) (a i j : ℕ) :
    ‖c ℂ_[p] Q a i j‖ * r^(2*j) ≤ r^i := by
  have hr' : 0 < r := by linarith
  induction j generalizing i with
  | zero =>
    rw [first,mul_zero,pow_zero,mul_one]
    exact (IsUltrametricDist.norm_natCast_le_one _ _).trans (one_le_pow₀ hr)
  | succ j ih =>
    rw [c,jet,pow_succ,← mul_assoc,coeff_mul,← le_div_iff₀ (by positivity)]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
    have he : k.1+k.2=i := HasAntidiagonal.mem_antidiagonal.mp hk
    rw [norm_mul,le_div_iff₀ (by positivity),← he,pow_add,Nat.mul_succ,pow_add,
      mul_mul_mul_comm]
    exact mul_le_mul (ih k.1) (phi_bound hr hq k.2) (by positivity) (by positivity)

lemma cost_bound (hr : 1 ≤ r) (hq : ‖(Q:ℂ_[p])‖ * r ≤ 1) (a i j : ℕ) :
    ‖c ℂ_[p] Q a i j‖ * r^j ≤ (r^j)⁻¹ * r^i := by
  have hr' : 0 < r := by linarith
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_assoc,← pow_add,← two_mul]
  exact cost hr hq a i j

lemma short (p Q a i j : ℕ) [Fact p.Prime] : ‖c ℂ_[p] Q a i j‖ ≤ 1 := by
  simpa only [one_pow,mul_one] using cost (le_refl (1:ℝ))
    (by rw [mul_one];exact IsUltrametricDist.norm_natCast_le_one ℂ_[p] Q) a i j
end

section
variable {R : Type} [CommRing R]
lemma coeff_comp (P : R[X]) (Q a i : ℕ) :
    ((X+1)^a * P.comp (phi R Q)).coeff i =
     ∑ k ∈ range (i+1), c R Q a i k * P.coeff k := by
  let n := max (i+1) (P.natDegree+1)
  have h : P = ∑ k ∈ range n, C (P.coeff k) * X^k :=
    (as_sum_range_C_mul_X_pow' P (show P.natDegree < n from
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
  conv_lhs => rw [h]
  rw [Polynomial.sum_comp,mul_sum,finsetSum_coeff]
  have hn : i+1 ≤ n := le_max_left _ _
  have hc (k : ℕ) (_ : k ∈ range n) (hk : k ∉ range (i+1)) :
      c R Q a i k * P.coeff k = 0 := by
    rw [low R _ _ (by simp only [mem_range] at hk;omega),zero_mul]
  rw [sum_subset (range_mono hn) hc]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comp,C_comp,pow_comp,X_comp,mul_left_comm,coeff_C_mul,mul_comm]
  rfl

lemma composition (R : Type) [CommRing R] (Q M a b i j : ℕ) :
    ∑ k ∈ range (i+1), c R Q a i k * c R M b k j =
      c R (Q*M) (a+Q*b) i j := by
  have he : (X+1)^a * (jet R M b j).comp (phi R Q) = jet R (Q*M) (a+Q*b) j := by
    simp only [jet,phi,mul_comp,pow_comp,add_comp,sub_comp,X_comp,one_comp,
      sub_add_cancel,pow_mul,pow_add,mul_assoc]
  rw [← show (∑ k ∈ range (i+1), c R Q a i k * (jet R M b j).coeff k) =
    ∑ k ∈ range (i+1), c R Q a i k * c R M b k j from rfl,← coeff_comp,he]
  rfl
end

section
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

def takeJet (R : Type) [CommRing R] [Module R V] (Q a i : ℕ) (v : ℕ → V) :=
  ∑ j ∈ range (i+1), c R Q a i j • v j

lemma initial (Q a : ℕ) (v : ℕ → V) : takeJet R Q a 0 v = v 0 := by
  simp [takeJet,first]

lemma euler (Q a i : ℕ) (v : ℕ → V) :
    takeJet R Q a i (fun j => ((a:R)+Q*j) • v j + ((Q:R)*(j+1)) • v (j+1)) =
      (i:R) • takeJet R Q a i v + ((i:R)+1) • takeJet R Q a (i+1) v := by
  let g (j : ℕ) := (i:R)*c R Q a i j + ((i:R)+1)*c R Q a (i+1) j
  let f (j : ℕ) := ((a:R)+Q*j)*c R Q a i j
  have hg : g 0 • v 0 = f 0 • v 0 := by
    simp only [g,f,rec_zero,Nat.cast_zero,mul_zero,add_zero]
  have he : ∑ j ∈ range (i+1+1), g j • v j =
      ∑ j ∈ range (i+1), f j • v j +
        ∑ j ∈ range (i+1), ((Q:R)*(j+1)*c R Q a i j) • v (j+1) := by
    have hf : ∑ j ∈ range (i+1+1), f j • v j = ∑ j ∈ range (i+1), f j • v j := by
      rw [sum_range_succ,show f (i+1)=0 by
        simp only [f,low R Q a (Nat.lt_succ_self i),mul_zero],zero_smul,add_zero]
    rw [← hf,sum_range_succ',sum_range_succ' (fun j => f j • v j),hg,add_right_comm,
      ← sum_add_distrib]
    refine congrArg (· + f 0 • v 0) (sum_congr rfl fun j _ => ?_)
    simp only [g,rec,add_smul,f,Nat.cast_succ]
  have hb : ∑ j ∈ range (i+1+1), c R Q a i j • v j =
      ∑ j ∈ range (i+1), c R Q a i j • v j := by
    rw [sum_range_succ,low R Q a (Nat.lt_succ_self i),zero_smul,add_zero]
  unfold takeJet
  rw [← hb,Finset.smul_sum,Finset.smul_sum,← sum_add_distrib]
  simp only [smul_smul,← add_smul]
  rw [he]
  simp only [smul_add,smul_smul,sum_add_distrib]
  apply congrArg₂ (· + ·) <;> refine sum_congr rfl fun j _ => ?_
  · rw [mul_comm]
  · rw [mul_comm]

lemma collect (Q a i : ℕ) (v : ℕ → V) :
    takeJet R Q (a+1) (i+1) v = takeJet R Q a i v + takeJet R Q a (i+1) v := by
  unfold takeJet
  have hb : ∑ j ∈ range (i+1+1), c R Q a i j • v j =
      ∑ j ∈ range (i+1), c R Q a i j • v j := by
    rw [sum_range_succ,low R Q a (Nat.lt_succ_self i),zero_smul,add_zero]
  rw [← hb]
  simp only [advance,add_smul,sum_add_distrib]

lemma iterate (Q M a b i : ℕ) (v : ℕ → V) :
    takeJet R Q a i (fun k => takeJet R M b k v) =
      takeJet R (Q*M) (a+Q*b) i v := by
  have h (k : ℕ) (hk : k ∈ range (i+1)) :
      takeJet R M b k v = ∑ j ∈ range (i+1), c R M b k j • v j := by
    rw [mem_range] at hk
    refine sum_subset (range_mono hk) fun j _ hj => ?_
    simp only [mem_range] at hj
    rw [low R _ _ (by omega),zero_smul]
  rw [takeJet]
  conv_rhs => rw [takeJet]
  refine (sum_congr rfl fun k hk => congrArg (c R Q a i k • ·) (h k hk)).trans ?_
  simp only [Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,composition]
end

section
open Mahler GammaProg.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
variable (D : E →L[ℂ_[p]] E)

lemma weight_zero (v : E) : weight D 0 v = v := by
  rw [weight,smul_apply,fall_zero,Nat.factorial_zero,Nat.cast_one,
    inv_one,one_smul]

lemma weight_succ (n : ℕ) (v : E) :
    D (weight D n v) = (n:ℂ_[p]) • weight D n v +
      ((n:ℂ_[p])+1) • weight D (n+1) v := by
  have hn : (n:ℂ_[p])+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [weight,smul_apply,map_smul,fall_succ,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ,mul_inv_rev,smul_smul]
  rw [mul_left_comm _ _ ((n:ℂ_[p])+1)⁻¹,mul_inv_cancel₀ hn,mul_one,smul_sub,smul_smul,
    mul_comm (n:ℂ_[p]),add_sub_cancel]

variable [IsUltrametricDist E]
lemma transform (Q a i : ℕ) (v : E) :
    takeJet ℂ_[p] Q a i (fun j => weight D j v) = weight (digit D Q a) i v := by
  induction i with
  | zero => rw [initial,weight_zero,weight_zero]
  | succ i ih =>
    have h : digit D Q a (takeJet ℂ_[p] Q a i (fun j => weight D j v)) =
        (i:ℂ_[p]) • takeJet ℂ_[p] Q a i (fun j => weight D j v) +
        ((i:ℂ_[p])+1) • takeJet ℂ_[p] Q a (i+1) (fun j => weight D j v) := by
      rw [← euler]
      unfold takeJet
      rw [map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul,digit,add_apply,smul_apply,
        smul_apply,one_apply_eq_self,weight_succ]
      module
    rw [ih,weight_succ] at h
    exact (smul_right_injective E (show (i:ℂ_[p])+1 ≠ 0 by
      exact_mod_cast Nat.succ_ne_zero i)) (add_left_cancel h.symm)

lemma transport (l a i : ℕ) {F : E →L[ℂ_[p]] E}
    (h : ∀ v, F (D v) = digit D (p^l) a (F v)) (v : E) :
    takeJet ℂ_[p] (p^l) a i (fun j => weight D j (F v)) = F (weight D i v) := by
  rw [transform,Mahler.pass h]
end
end GammaProg.Poles
end
end

/- Window -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Poles
variable {p Q M a i j n : ℕ} [Fact p.Prime] {B : Type}

structure Window (p : ℕ) [Fact p.Prime] (B : Type) where
  r : ℝ
  large : 1 < r
  z : B → ℂ_[p]
  unit : ∀ b, ‖z b‖ = 1

namespace Window
variable (W : Window p B)

lemma pos : 0 < W.r := zero_lt_one.trans W.large

def w (u : Option B × ℕ) : PosReal := ⟨W.r^u.2,pow_pos W.pos _⟩
abbrev Space := WeightedC0 p (Option B × ℕ) W.w
abbrev Endo := W.Space →L[ℂ_[p]] W.Space

def point (b : Option B) (i : ℕ) : W.Space := WeightedC0.single (b,i) 1

lemma point_norm (b : Option B) (i : ℕ) : ‖W.point b i‖ = W.r^i := by
  rw [point,WeightedC0.norm_single,norm_one,one_mul];rfl

lemma check {U V : W.Endo}
    (h : ∀ b i, U (W.point b i) = V (W.point b i)) : U = V :=
  ext_single fun k => h k.1 k.2

def step : Option B × ℕ → W.Space
  | (none,i) => W.point none (i+1)
  | (some b,0) => W.z b • W.point (some b) 0 + W.point none 1
  | (some b,i+1) => W.z b • (W.point (some b) (i+1) + W.point (some b) i)

lemma step_bound (k : Option B × ℕ) : ‖W.step k‖ ≤ W.r * (W.w k).1 := by
  rcases k with ⟨_|b,i⟩
  · rw [step,point_norm,pow_succ'];exact le_rfl
  cases i with
  | zero =>
    refine (WeightedC0.norm_add_le_max _ _).trans ?_
    rw [norm_smul,W.unit,point_norm,point_norm,pow_zero,pow_one,one_mul]
    change max 1 _ ≤ _ * W.r^0
    rw [pow_zero,mul_one,max_eq_right W.large.le]
  | succ i =>
    simp only [step,w,norm_smul,W.unit,one_mul]
    refine (WeightedC0.norm_add_le_max _ _).trans ?_
    rw [point_norm,point_norm,max_eq_left (pow_le_pow_right₀ W.large.le (Nat.le_succ i))]
    exact le_mul_of_one_le_left (pow_nonneg W.pos.le _) W.large.le

def shift : W.Endo := WeightedC0.mkCLM W.step W.r W.pos.le W.step_bound

lemma shift_point (b : Option B) (i : ℕ) : W.shift (W.point b i) = W.step (b,i) := by
  rw [point,shift,WeightedC0.mkCLM_single,one_smul]

lemma shift_poly (a i : ℕ) : (W.shift^a) (W.point none i) = W.point none (i+a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,shift_point,step,add_assoc]

def tangent : Option B × ℕ → W.Space
  | (none,i) => (i:ℂ_[p]) • W.point none i
  | (some b,i) => -((i:ℂ_[p]) • W.point (some b) i +
      ((i+1:ℕ):ℂ_[p]) • W.point (some b) (i+1))

lemma tangent_bound (k : Option B × ℕ) : ‖W.tangent k‖ ≤ W.r * (W.w k).1 := by
  rcases k with ⟨_|b,i⟩
  · rw [tangent,norm_smul,point_norm]
    exact mul_le_mul_of_nonneg_right
      ((IsUltrametricDist.norm_natCast_le_one _ _).trans W.large.le) (pow_nonneg W.pos.le _)
  rw [tangent,norm_neg]
  refine (WeightedC0.norm_add_le_max _ _).trans (max_le ?_ ?_) <;>
    rw [norm_smul,point_norm] <;> refine le_trans (mul_le_of_le_one_left
      (pow_nonneg W.pos.le _) (IsUltrametricDist.norm_natCast_le_one _ _)) ?_
  · exact le_mul_of_one_le_left (pow_nonneg W.pos.le _) W.large.le
  · rw [pow_succ'];exact le_rfl

def H : W.Endo := WeightedC0.mkCLM W.tangent W.r W.pos.le W.tangent_bound

lemma H_point (b : Option B) (i : ℕ) : W.H (W.point b i) = W.tangent (b,i) := by
  rw [point,H,WeightedC0.mkCLM_single,one_smul]

lemma HS : W.H * W.shift = W.shift * W.H + W.shift := by
  apply W.check
  rintro (_|b) i
  · simp only [mul_apply_eq_comp,H_point,shift_point,step,tangent,add_apply,
      map_smul,Nat.cast_succ,add_smul,one_smul]
  cases i with
  | zero =>
    simp only [mul_apply_eq_comp,H_point,shift_point,step,tangent,add_apply,
      map_smul,map_neg,map_add,Nat.cast_succ,Nat.cast_zero]
    module
  | succ i =>
    simp only [mul_apply_eq_comp,H_point,shift_point,step,tangent,add_apply,
      map_smul,map_neg,map_add,Nat.cast_succ]
    module

structure Size (Q : ℕ) : Prop where
  big : 1 < Q
  small : ‖(Q:ℂ_[p])‖ * W.r ≤ 1
  fixed : ∀ b, W.z b ^ Q = W.z b

def image (Q : ℕ) : Option B × ℕ → W.Space
  | (none,i) => if Q ∣ i then W.point none (i/Q) else 0
  | (some b,i) => takeJet ℂ_[p] Q 0 i (W.point (some b))

lemma image_bound (Q : ℕ) (k : Option B × ℕ) : ‖W.image Q k‖ ≤ 1 * (W.w k).1 := by
  rcases k with ⟨_|b,i⟩
  · simp only [image,w,one_mul]
    split
    · rw [point_norm]; exact pow_le_pow_right₀ W.large.le (Nat.div_le_self _ _)
    · rw [norm_zero]; exact pow_nonneg W.pos.le _
  simp only [image,takeJet,w,one_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg W.pos.le _)
  intro j hj
  rw [norm_smul,point_norm]
  exact (mul_le_of_le_one_left (pow_nonneg W.pos.le _) (short _ _ _ _ _)).trans
    (pow_le_pow_right₀ W.large.le (Nat.le_of_lt_succ (mem_range.mp hj)))

def U (Q : ℕ) : W.Endo := WeightedC0.mkCLM (W.image Q) 1 zero_le_one (W.image_bound Q)

lemma U_point (Q : ℕ) (b : Option B) (i : ℕ) : W.U Q (W.point b i) = W.image Q (b,i) := by
  rw [point,U,WeightedC0.mkCLM_single,one_smul]

lemma UH (Q : ℕ) : W.U Q * W.H = (Q:ℂ_[p]) • (W.H * W.U Q) := by
  apply W.check
  rintro (_|b) i
  · simp only [mul_apply_eq_comp,H_point,U_point,tangent,image,
      smul_apply,map_smul]
    split
    · next hi =>
      rw [H_point,tangent,smul_smul,← Nat.cast_mul,Nat.mul_div_cancel' hi]
    · simp
  simp only [mul_apply_eq_comp,H_point,U_point,tangent,image,
    smul_apply,map_neg,map_add,map_smul,Nat.cast_succ]
  rw [← euler Q 0 i (W.point (some b))]
  simp only [takeJet,map_sum,map_smul,H_point,tangent,smul_neg,Finset.sum_neg_distrib,
    Nat.cast_zero,zero_add,Nat.cast_succ,Finset.smul_sum,smul_add,smul_smul,neg_inj]
  refine sum_congr rfl fun j _ => ?_
  module

lemma basis_eq (b d : Option B) (i j : ℕ) :
    W.point b i (d,j) = if d=b ∧ j=i then 1 else 0 := by
  simp [point,WeightedC0.single,Prod.mk.injEq]

lemma entry (Q : ℕ) (b : B) (d : Option B) (i j : ℕ) :
    W.image Q (some b,i) (d,j) = if d=some b then c ℂ_[p] Q 0 i j else 0 := by
  simp only [image,takeJet,WeightedC0.sum_apply,WeightedC0.smul_apply,basis_eq,mul_ite,
    mul_one,mul_zero]
  by_cases hd : d = some b
  · subst d
    simp only [true_and,ite_true,eq_self]
    by_cases hj : j ≤ i
    · simp [Finset.sum_ite_eq,mem_range,Nat.lt_succ_of_le hj]
    · have hl := Nat.lt_of_not_ge hj
      simp [Finset.sum_ite_eq,mem_range,low ℂ_[p] Q 0 hl]
  simp [hd]

lemma speed (h : W.Size Q) (x y : Option B × ℕ) :
    ‖W.image Q x y‖ * W.r ^ (2*y.2) ≤ W.r ^ x.2 := by
  rcases x with ⟨_|b,i⟩ <;> rcases y with ⟨d,j⟩
  · simp only [image]
    split
    · rename_i hi
      rw [basis_eq]
      split
      · rename_i he
        rw [norm_one,one_mul]
        refine pow_le_pow_right₀ W.large.le ?_
        rw [he.2]
        exact (Nat.mul_le_mul_right _ h.big).trans (Nat.mul_div_le i Q)
      · rw [norm_zero,zero_mul];exact pow_nonneg W.pos.le _
    · rw [WeightedC0.zero_apply,norm_zero,zero_mul];exact pow_nonneg W.pos.le _
  rw [entry]
  split
  · exact cost W.large.le h.small _ _ _
  · rw [norm_zero,zero_mul];exact pow_nonneg W.pos.le _

lemma nuclear [Fintype B] (h : W.Size Q) : IsNuclear (W.U Q) := by
  apply IsNuclear.of_tendsto_row_bound (b:=fun y => W.r⁻¹^y.2)
    (fun _ => pow_nonneg (inv_nonneg.mpr W.pos.le) _)
  · intro y x
    have hr := W.pos
    change ‖W.U Q (W.point x.1 x.2) y‖ * (W.r^y.2 / W.r^x.2) ≤ _
    rw [U_point,Prod.mk.eta,inv_pow,← one_div,le_div_iff₀ (by positivity)]
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_one (by positivity),mul_assoc,← pow_add,← two_mul]
    exact W.speed h x y
  have ht : Tendsto (fun y : Option B × ℕ => y.2) cofinite atTop := by
    rw [tendsto_atTop]
    intro n
    filter_upwards [((Set.finite_univ (α:=Option B)).prod (Set.finite_Iio n)).compl_mem_cofinite]
      with y hy
    exact le_of_not_gt fun he => hy ⟨Set.mem_univ _,he⟩
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr W.pos.le)
    (inv_lt_one_of_one_lt₀ W.large)).comp ht

lemma mapJet {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
    [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    (F : V →L[ℂ_[p]] E) (Q a i : ℕ) (v : ℕ → V) :
    F (takeJet ℂ_[p] Q a i v) = takeJet ℂ_[p] Q a i (fun j => F (v j)) := by
  simp only [takeJet,map_sum,map_smul]

lemma advance_U (Q : ℕ) (M : ℕ) : W.U M * W.U Q = W.U (Q*M) := by
  apply W.check
  rintro (_|b) i
  · rw [mul_apply_eq_comp,U_point,image,U_point,image]
    by_cases hi : Q ∣ i
    · have hd : Q*M ∣ i ↔ M ∣ i/Q := by
        rw [← Nat.dvd_div_iff_mul_dvd hi]
      rw [ite_eq_left hi,U_point,image,Nat.div_div_eq_div_mul]
      simp only [hd]
    · rw [ite_eq_right hi,map_zero,ite_eq_right (fun hh => hi (dvd_of_mul_right_dvd (b:=M) hh))]
  rw [mul_apply_eq_comp,U_point,image,mapJet,U_point,image]
  simp only [U_point,image,iterate,mul_zero,add_zero]

lemma power_U (Q : ℕ) (hj : 0 < j) : W.U Q ^ j = W.U (Q^j) := by
  induction j,hj using Nat.le_induction with
  | base => simp only [pow_one]
  | succ j hj ih => rw [pow_succ',ih,W.advance_U (Q^j),pow_succ]

lemma US_zero (h : W.Size Q) (ha : a ≤ Q) (b : B) (i : ℕ) :
    W.U Q ((W.shift^a) (W.point (some b) i)) =
      W.z b^a • takeJet ℂ_[p] Q a i (W.point (some b)) +
      (if a=Q ∧ i=0 then W.point none 1 else 0) := by
  induction a generalizing i with
  | zero =>
    rw [pow_zero,one_apply_eq_self,U_point,image,pow_zero,one_smul,
      ite_eq_right (by have hb := h.big;omega),add_zero]
  | succ a ih =>
    have hac : a < Q := ha
    rw [pow_succ,mul_apply_eq_comp,shift_point,pow_succ']
    cases i with
    | zero =>
      rw [step,map_add,map_smul,shift_poly,map_add,map_smul,ih hac.le,initial,initial,
        ite_eq_right (by omega),add_zero,smul_smul,U_point,image,add_comm 1 a]
      by_cases he : a+1=Q
      · rw [he,ite_eq_left (dvd_refl _),ite_eq_left (by simp),Nat.div_self (by omega)]
      rw [ite_eq_right (show ¬Q ∣ a+1 from Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
        ite_eq_right (by omega)]
    | succ i =>
      rw [step,map_smul,map_add,map_smul,map_add,ih hac.le,ih hac.le,
        ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),add_zero,add_zero,add_zero,← smul_add,smul_smul,collect,add_comm]

lemma turnJet (Q i : ℕ) (b : B) :
    takeJet ℂ_[p] Q Q i (W.point (some b)) =
    takeJet ℂ_[p] Q 0 i (W.point (some b)) +
    ∑ j ∈ range i, c ℂ_[p] Q 0 i (j+1) • W.point (some b) j := by
  have ht (j : ℕ) := turn ℂ_[p] Q 0 i j
  simp only [zero_add] at ht
  unfold takeJet
  simp only [ht,add_smul,sum_add_distrib]
  rw [sum_range_succ (fun j => c ℂ_[p] Q 0 i (j+1) • W.point (some b) j),
    low ℂ_[p] Q 0 (Nat.lt_succ_self i),zero_smul,add_zero]

lemma moved (Q i : ℕ) (b : B) :
    W.shift (takeJet ℂ_[p] Q 0 i (W.point (some b))) =
      W.z b • takeJet ℂ_[p] Q Q i (W.point (some b)) +
      (if i=0 then W.point none 1 else 0) := by
  rw [turnJet,takeJet,sum_range_succ',map_add,map_sum,map_smul,shift_point,step]
  have hi : c ℂ_[p] Q 0 i 0 = if i=0 then 1 else 0 := by
    cases i <;> simp [first]
  rw [hi]
  simp only [map_smul,shift_point,step,smul_add,smul_smul,sum_add_distrib,Finset.smul_sum,mul_comm (W.z b)]
  split <;> simp only [zero_smul,zero_mul,zero_add,one_mul] <;> module

lemma US (h : W.Size Q) : W.U Q * W.shift^Q = W.shift * W.U Q := by
  apply W.check
  rintro (_|b) i
  · rw [mul_apply_eq_comp,mul_apply_eq_comp,shift_poly,U_point,U_point,image,image,
      Nat.add_div_right _ (Nat.zero_lt_of_lt h.big)]
    by_cases hi : Q ∣ i
    · rw [ite_eq_left (dvd_add hi (dvd_refl _)),ite_eq_left hi,shift_point,step]
    rw [ite_eq_right (show ¬Q ∣ i+Q from fun he => hi
      ((Nat.dvd_add_iff_left (dvd_refl Q)).mpr he)),ite_eq_right hi,map_zero]
  rw [mul_apply_eq_comp,mul_apply_eq_comp,US_zero W h le_rfl,U_point,image,moved,h.fixed]
  simp only [true_and,eq_self]

lemma US_pow (h : W.Size Q) (n : ℕ) : W.U Q * W.shift^(Q*n) = W.shift^n * W.U Q := by
  induction n with
  | zero => rw [mul_zero,pow_zero,mul_one,one_mul]
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,← mul_assoc,ih,mul_assoc,W.US h,← mul_assoc,← pow_succ]

def twist (Q a : ℕ) := W.U Q * W.shift^a

lemma compose (h : W.Size Q) (M a b : ℕ) :
    W.twist M b * W.twist Q a = W.twist (Q*M) (a+Q*b) := by
  simp only [twist]
  rw [mul_assoc,← mul_assoc (W.shift^b),← US_pow W h b,← mul_assoc,← mul_assoc,
    advance_U,mul_assoc,add_comm a,pow_add]

lemma twist_nuclear [Fintype B] (h : W.Size Q) (a : ℕ) : IsNuclear (W.twist Q a) :=
  (W.nuclear h).comp_right _

lemma theta (Q a i j : ℕ) (b : B) :
    (W.twist Q a (W.point (some b) i)) (some b,j) =
      W.z b^a * c ℂ_[p] Q a i j := by
  induction a generalizing i with
  | zero =>
    rw [twist,pow_zero,mul_one,U_point,entry,ite_eq_left rfl,pow_zero,one_mul]
  | succ a ih =>
    rw [twist,pow_succ,← mul_assoc,mul_apply_eq_comp,shift_point,← twist,pow_succ']
    cases i with
    | zero =>
      rw [step,map_add,map_smul,WeightedC0.add_apply,WeightedC0.smul_apply,
        ih,adv_zero,twist,mul_apply_eq_comp,shift_poly,U_point,image]
      split
      · rw [basis_eq,ite_eq_right (by simp),add_zero,mul_assoc]
      rw [WeightedC0.zero_apply,add_zero,mul_assoc]
    | succ i =>
      rw [step,map_smul,map_add,WeightedC0.smul_apply,WeightedC0.add_apply,ih,ih,advance]
      ring

lemma hit (h : 1 < Q) (a i : ℕ) : Q ∣ i+a ∧ i = (i+a)/Q ↔ (Q-1)*i=a := by
  constructor
  · rintro ⟨hd,hi⟩
    have he : Q*i = i+a := by
      conv_lhs => arg 2; rw [hi]
      exact Nat.mul_div_cancel' hd
    rw [Nat.sub_mul,one_mul,he];omega
  · intro he
    have hf : i+a = Q*i := by
      have hl : i ≤ Q*i := le_mul_of_one_le_left (Nat.zero_le _) (by omega)
      rw [Nat.sub_mul,one_mul] at he
      omega
    rw [hf]
    exact ⟨dvd_mul_right _ _,(Nat.mul_div_cancel_left _ (by omega : 0<Q)).symm⟩

lemma poly_diag (h : W.Size Q) (a i : ℕ) :
    matrixEntry (W.twist Q a) (none,i) (none,i) =
      if (Q-1)*i=a then 1 else 0 := by
  change W.twist Q a (W.point none i) (none,i) = _
  rw [twist,mul_apply_eq_comp,shift_poly,U_point,image]
  simp only [← hit h.big]
  split
  · rename_i hd;rw [basis_eq];simp [hd]
  · rename_i hd;simp [hd]

lemma poly_trace (h : W.Size Q) (a : ℕ) :
    ∑' i, matrixEntry (W.twist Q a) (none,i) (none,i) =
      if Q-1 ∣ a then 1 else 0 := by
  simp only [poly_diag W h]
  split
  · next hd =>
    obtain ⟨i,he⟩ := hd
    have hq : 0 < Q-1 := by have := h.big;omega
    simp only [he,Nat.mul_right_inj hq.ne']
    rw [tsum_eq_single i (fun j hj => ite_eq_right hj),ite_eq_left rfl]
  next hd =>
    have hne (i : ℕ) : (Q-1)*i ≠ a := fun he => hd ⟨i,he.symm⟩
    simp [hne]

lemma small (h : W.Size Q) : ‖(Q:ℂ_[p])‖ < 1 := by
  by_contra! he
  exact W.large.not_ge ((le_mul_of_one_le_left W.pos.le he).trans h.small)

lemma pole_trace (h : W.Size Q) (a : ℕ) (b : B) :
    ∑' i, matrixEntry (W.twist Q a) (some b,i) (some b,i) =
      W.z b^a * (1-(Q:ℂ_[p]))⁻¹ := by
  convert ((hasSum_geometric_of_norm_lt_one (W.small h)).mul_left (W.z b^a)).tsum_eq using 2
  ext i
  exact (W.theta Q a i i b).trans (by rw [top])

lemma trace [Fintype B] (h : W.Size Q) (a : ℕ) :
    ((Q:ℂ_[p])-1)*nuclearTrace (W.twist Q a) =
      (if Q-1 ∣ a then (Q:ℂ_[p])-1 else 0) - ∑ b, W.z b^a := by
  have hn : 1-(Q:ℂ_[p]) ≠ 0 := sub_ne_zero.mpr (fun he => by
    have hh := W.small h
    rw [← he,norm_one] at hh
    exact lt_irrefl _ hh)
  rw [nuclearTrace_def,(W.twist_nuclear h a).summable_diag.tsum_prod,tsum_fintype,
    Fintype.sum_option,W.poly_trace h]
  simp only [W.pole_trace h,← sum_mul]
  split <;> field_simp <;> ring
end Window
end GammaProg.Poles
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Residue
section
/- Kron -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

abbrev Sp (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) := WeightedC0 p I w
abbrev Arrow (p : ℕ) [Fact p.Prime] {I J : Type} (w : I → PosReal) (v : J → PosReal) :=
  Sp p w →L[ℂ_[p]] Sp p v
abbrev Endo (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) := Arrow p w w
def cross (w : I → PosReal) (v : J → PosReal) (k : I × J) := PosReal.mul (w k.1) (v k.2)
abbrev atom (p : ℕ) [Fact p.Prime] (w : I → PosReal) (i : I) : Sp p w := WeightedC0.single i 1

lemma product_zero {f : I → ℝ} {g : J → ℝ} {c d : ℝ}
    (hf : Tendsto f cofinite (𝓝 0)) (hg : Tendsto g cofinite (𝓝 0))
    (hf₀ : ∀ i, 0 ≤ f i) (hg₀ : ∀ i, 0 ≤ g i)
    (hf₁ : ∀ i, f i ≤ c) (hg₁ : ∀ j, g j ≤ d) :
    Tendsto (fun k : I × J => f k.1*g k.2) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := |c|+|d|+1
  have hM : 0 < M := by unfold M;positivity
  have hδ := div_pos hε hM
  have h1 : {i | f i < ε/M}ᶜ.Finite := hf (Iio_mem_nhds hδ)
  have h2 : {i | g i < ε/M}ᶜ.Finite := hg (Iio_mem_nhds hδ)
  filter_upwards [(h1.prod h2).compl_mem_cofinite] with k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (hf₀ _) (hg₀ _))]
  by_cases hl : f k.1 < ε/M
  · exact (mul_le_mul_of_nonneg_left ((hg₁ _).trans (by
      unfold M;linarith [le_abs_self d,abs_nonneg c])) (hf₀ _)).trans_lt ((lt_div_iff₀ hM).mp hl)
  have hr : g k.2 < ε/M := by_contra fun hc => hk ⟨hl,hc⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((hf₁ _).trans (by
    unfold M;linarith [le_abs_self c,abs_nonneg d])) (hg₀ _)).trans_lt ((lt_div_iff₀ hM).mp hr)

def pair (x : Sp p w) (y : Sp p v) : Sp p (cross w v) where
  toFun k := x k.1 * y k.2
  tendsto_zero := by
    have h := product_zero x.tendsto_zero y.tendsto_zero
      (fun i => mul_nonneg (norm_nonneg _) (w i).2.le)
      (fun i => mul_nonneg (norm_nonneg _) (v i).2.le)
      x.term_le_norm y.term_le_norm
    refine h.congr' (Eventually.of_forall fun k => ?_)
    simp only [norm_mul,cross,PosReal.mul_val,WeightedC0.toFun_eq_coe,mul_mul_mul_comm]

lemma pair_apply (x : Sp p w) (y : Sp p v) (k : I × J) : pair x y k = x k.1*y k.2 := rfl

lemma norm_pair (x : Sp p w) (y : Sp p v) : ‖pair x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine (WeightedC0.norm_le_iff (by positivity)).mpr fun k => ?_
  rw [pair_apply,norm_mul,cross,PosReal.mul_val,mul_mul_mul_comm]
  exact mul_le_mul (x.term_le_norm _) (y.term_le_norm _)
    (mul_nonneg (norm_nonneg _) (v _).2.le) (norm_nonneg _)

lemma pair_atom (i : I) (j : J) :
    pair (atom p w i) (atom p v j) = atom p (cross w v) (i,j) := by
  apply WeightedC0.ext
  intro k
  by_cases hi : k.1=i <;> by_cases hj : k.2=j <;>
    simp [pair_apply,atom,WeightedC0.single,Prod.ext_iff,hi,hj]

lemma pair_bound (U : Arrow p w u) (V : Arrow p v t) (k : I × J) :
    ‖pair (U (atom p w k.1)) (V (atom p v k.2))‖ ≤
      ‖U‖ * ‖V‖ * (cross w v k).1 := by
  apply (norm_pair _ _).trans
  rw [cross,PosReal.mul_val,mul_mul_mul_comm]
  apply mul_le_mul _ _ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (w _).2.le)
  · simpa only [atom,WeightedC0.norm_single,norm_one,one_mul] using U.le_opNorm (atom p w k.1)
  · simpa only [atom,WeightedC0.norm_single,norm_one,one_mul] using V.le_opNorm (atom p v k.2)

def kron (U : Arrow p w u) (V : Arrow p v t) : Arrow p (cross w v) (cross u t) :=
  WeightedC0.mkCLM _ _ (by positivity) (pair_bound U V)

lemma bound (U : Arrow p w u) (V : Arrow p v t) : ‖kron U V‖ ≤ ‖U‖*‖V‖ :=
  WeightedC0.norm_mkCLM_le _ _ _ _

lemma on_atom (U : Arrow p w u) (V : Arrow p v t) (k : I × J) :
    kron U V (atom p (cross w v) k) =
      pair (U (atom p w k.1)) (V (atom p v k.2)) := by
  rw [kron,atom,WeightedC0.mkCLM_single,one_smul]

lemma entry (U : Arrow p w u) (V : Arrow p v t) (k : K × L) (i : I × J) :
    matrixEntry (kron U V) k i =
    matrixEntry U k.1 i.1 * matrixEntry V k.2 i.2 := by
  change kron U V (atom p _ i) k = _
  rw [on_atom];rfl

lemma nuclear {U : Arrow p w u} {V : Arrow p v t} (h : IsNuclear U) (k : IsNuclear V) :
    IsNuclear (kron U V) := by
  refine IsNuclear.of_tendsto_row_bound
    (fun i => mul_nonneg (rowSup_nonneg U i.1) (rowSup_nonneg V i.2)) ?_
    (product_zero h k (rowSup_nonneg U) (rowSup_nonneg V) (rowSup_le_norm U) (rowSup_le_norm V))
  intro i j
  rw [entry,norm_mul,cross,cross,PosReal.mul_val,PosReal.mul_val,mul_div_mul_comm,mul_mul_mul_comm]
  exact mul_le_mul (weighted_matrixEntry_le_rowSup U _ _) (weighted_matrixEntry_le_rowSup V _ _)
    (mul_nonneg (norm_nonneg _) (div_nonneg (t _).2.le (v _).2.le)) (rowSup_nonneg _ _)

lemma act (U : Arrow p w u) (V : Arrow p v t) (x : Sp p w) (y : Sp p v) :
    kron U V (pair x y) = pair (U x) (V y) := by
  apply WeightedC0.ext
  intro i
  have hs := summable_matrixEntry_mul (kron U V) (pair x y) i
  rw [apply_eq_tsum_matrixEntry,hs.tsum_prod,pair_apply,apply_eq_tsum_matrixEntry U,
    apply_eq_tsum_matrixEntry V,← tsum_mul_right]
  refine tsum_congr fun j => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [entry,pair_apply,mul_mul_mul_comm]

lemma comp (U : Arrow p w u) (V : Arrow p v t) (F : Arrow p u g) (G : Arrow p t e) :
    (kron F G).comp (kron U V) = kron (F.comp U) (G.comp V) := by
  apply ext_single
  intro i
  rw [ContinuousLinearMap.comp_apply,show WeightedC0.single i (1:ℂ_[p]) =
    atom p (cross w v) i from rfl,on_atom,act,on_atom]
  rfl

lemma mul (U F : Endo p w) (V G : Endo p v) :
    kron U V * kron F G = kron (U*F) (V*G) := comp F G U V

lemma trace {U : Endo p w} {V : Endo p v} (hu : IsNuclear U) (hv : IsNuclear V) :
    nuclearTrace (kron U V) = nuclearTrace U * nuclearTrace V := by
  rw [nuclearTrace_def,(nuclear hu hv).summable_diag.tsum_prod,nuclearTrace_def,
    nuclearTrace_def,← tsum_mul_right]
  refine tsum_congr fun i => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun j => entry _ _ _ _

lemma by_entries {U V : Arrow p w u} (h : ∀ i j, matrixEntry U i j = matrixEntry V i j) :
    U = V := ext_single fun j => WeightedC0.ext fun i => h i j

lemma one : kron (1 : Endo p w) (1 : Endo p v) = 1 := by
  apply ext_single
  rintro ⟨i,j⟩
  simpa only [one_apply_eq_self,pair_atom,atom] using
    on_atom (1 : Endo p w) (1 : Endo p v) (i,j)

lemma power (U : Endo p w) (V : Endo p v) (n : ℕ) :
    kron U V ^ n = kron (U^n) (V^n) := by
  induction n with
  | zero => simp only [pow_zero,one]
  | succ n ih => rw [pow_succ,ih,mul,pow_succ,pow_succ]

lemma sum_left {A : Type} (s : Finset A) (U : A → Arrow p w u) (V : Arrow p v t) :
    kron (∑ a ∈ s,U a) V = ∑ a ∈ s,kron (U a) V := by
  apply by_entries;intro i j
  rw [entry]
  simp only [matrixEntry,sum_apply,WeightedC0.sum_apply,sum_mul]
  exact sum_congr rfl (fun a _ => (entry _ _ _ _).symm)

lemma sum_right {A : Type} (s : Finset A) (U : Arrow p w u) (V : A → Arrow p v t) :
    kron U (∑ a ∈ s,V a) = ∑ a ∈ s,kron U (V a) := by
  apply by_entries;intro i j
  rw [entry]
  simp only [matrixEntry,sum_apply,WeightedC0.sum_apply,mul_sum]
  exact sum_congr rfl (fun a _ => (entry _ _ _ _).symm)

lemma scalar_left (a : ℂ_[p]) (U : Arrow p w u) (V : Arrow p v t) :
    kron (a • U) V = a • kron U V := by
  apply by_entries;intro i j
  rw [entry]
  change matrixEntry (a • U) _ _ * _ = a * matrixEntry (kron U V) _ _
  rw [entry]
  exact mul_assoc _ _ _

lemma scalar_right (a : ℂ_[p]) (U : Arrow p w u) (V : Arrow p v t) :
    kron U (a • V) = a • kron U V := by
  apply by_entries;intro i j
  rw [entry]
  change _ * matrixEntry (a • V) _ _ = a * matrixEntry (kron U V) _ _
  rw [entry]
  exact mul_left_comm _ _ _
end GammaProg.Joint
end
end

/- Pencil -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
open GammaProg.Poles
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

variable {B A C : Type} {Q M n : ℕ}
namespace PolesLemmas

lemma size_power {W : Window p B} (h : W.Size Q) (hn : 0 < n) :
    W.Size (Q^n) := by
  refine ⟨one_lt_pow₀ h.big hn.ne',?_,?_⟩
  · rw [Nat.cast_pow,norm_pow]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one (norm_nonneg _) (W.small h).le hn.ne') W.pos.le).trans h.small
  · intro b
    induction n,hn using Nat.le_induction with
    | base => rw [pow_one,h.fixed]
    | succ n hn ih => rw [pow_succ,pow_mul,ih,h.fixed]

end PolesLemmas

structure Family (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) (A : Type) where
  ex : A → ℕ
  op : A → Endo p w
  nu : ∀ a, IsNuclear (op a)

namespace Family
variable (F : Family p w A)

def stack (G : Family p w C) (Q : ℕ) : Family p w (A × C) where
  ex k := F.ex k.1 + Q * G.ex k.2
  op k := G.op k.2 * F.op k.1
  nu k := (G.nu k.2).comp_right (F.op k.1)

def pairWith (G : Family p v C) : Family p (cross w v) (A × C) where
  ex k := F.ex k.1 + G.ex k.2
  op k := kron (F.op k.1) (G.op k.2)
  nu k := nuclear (F.nu k.1) (G.nu k.2)

variable [Fintype A] [Fintype C]
def atPoint (x : ℂ_[p]) : Endo p w := ∑ a, x ^ F.ex a • F.op a

lemma at_nuc (x : ℂ_[p]) : IsNuclear (F.atPoint x) :=
  sum_nuclear _ _ fun a => (F.nu a).smul _

lemma at_stack (G : Family p w C) (Q : ℕ) (x : ℂ_[p]) :
    (F.stack G Q).atPoint x = G.atPoint (x^Q) * F.atPoint x := by
  simp only [atPoint,stack,Fintype.sum_prod_type,pow_add,pow_mul]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (x^F.ex a)]

lemma at_pair (G : Family p v C) (x : ℂ_[p]) :
    (F.pairWith G).atPoint x = kron (F.atPoint x) (G.atPoint x) := by
  simp only [atPoint,pairWith,Fintype.sum_prod_type,pow_add,sum_left,sum_right,
    scalar_left,scalar_right,Finset.smul_sum,smul_smul,mul_comm (x^G.ex _)]
  rw [sum_comm]

def global (W : Window p B) (Q : ℕ) : Endo p (cross W.w w) :=
  ∑ a, kron (W.twist Q (F.ex a)) (F.op a)

lemma global_stack (G : Family p w C) (W : Window p B) (h : W.Size Q) (M : ℕ) :
    (F.stack G Q).global W (Q*M) = G.global W M * F.global W Q := by
  simp only [global,stack,Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun b _ => by rw [mul,W.compose h]

def sampled (Q : ℕ) (x : ℂ_[p]) : ℕ → Endo p w
  | 0 => 1
  | n+1 => F.atPoint (x^(Q^n)) * sampled Q x n

lemma sampled_pair (G : Family p v C) (Q : ℕ) (x : ℂ_[p]) (n : ℕ) :
    (F.pairWith G).sampled Q x n = kron (F.sampled Q x n) (G.sampled Q x n) := by
  induction n with
  | zero => rw [sampled,sampled,sampled,one]
  | succ n ih => rw [sampled,ih,at_pair,mul,sampled,sampled]

lemma sampled_nuclear (Q : ℕ) (x : ℂ_[p]) (hn : 0 < n) : IsNuclear (F.sampled Q x n) := by
  rcases n with _|n
  · omega
  rw [sampled]
  exact (F.at_nuc _).comp_right _

lemma sampled_fixed {x : ℂ_[p]} (hx : x^Q=x) (n : ℕ) :
    F.sampled Q x n = F.atPoint x ^ n := by
  have he (i : ℕ) : x^(Q^i)=x := by
    induction i with
    | zero => rw [pow_zero,pow_one]
    | succ i ih => rw [pow_succ,pow_mul,ih,hx]
  induction n with
  | zero => rw [sampled,pow_zero]
  | succ n ih => rw [sampled,he,ih,pow_succ']

lemma expand (W : Window p B) (h : W.Size Q) (hn : 0 < n) :
    ∃ (D : Type) (_ : Fintype D) (G : Family p w D),
      G.global W (Q^n) = F.global W Q ^ n ∧ ∀ x, G.atPoint x = F.sampled Q x n := by
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨A,inferInstance,F,?_,fun x => ?_⟩
    · simp only [pow_one]
    · rw [sampled,sampled,pow_zero,pow_one,mul_one]
  | succ n hn ih =>
    obtain ⟨D,hD,G,hg,ht⟩ := ih
    refine ⟨D × A,inferInstance,G.stack F (Q^n),?_,fun x => ?_⟩
    · rw [pow_succ,G.global_stack F W (PolesLemmas.size_power h hn),hg,pow_succ']
    · rw [at_stack,ht,sampled]

variable [Fintype B]

lemma global_nuclear (W : Window p B) (h : W.Size Q) : IsNuclear (F.global W Q) :=
  sum_nuclear _ _ fun a => nuclear (W.twist_nuclear h _) (F.nu a)

lemma measure {X : Type} [Fintype X] (W : Window p B) (h : W.Size Q) (f : X → ℂ_[p])
    (orth : ∀ a : ℕ, ∑ x, f x ^ a = if Q-1 ∣ a then (Q:ℂ_[p])-1 else 0) :
    ((Q:ℂ_[p])-1) * nuclearTrace (F.global W Q) =
      ∑ x, nuclearTrace (F.atPoint (f x)) - ∑ b, nuclearTrace (F.atPoint (W.z b)) := by
  rw [global,trace_sum _ _ (fun a => nuclear (W.twist_nuclear h _) (F.nu a)),mul_sum]
  have hh (x : ℂ_[p]) : nuclearTrace (F.atPoint x) = ∑ a, x^F.ex a * nuclearTrace (F.op a) := by
    rw [atPoint,trace_sum _ _ (fun a => (F.nu a).smul _)]
    simp only [nuclearTrace_smul]
  simp only [hh]
  rw [sum_comm (s:=univ (α:=X)),sum_comm (s:=univ (α:=B)),← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [trace (W.twist_nuclear h _) (F.nu a),← mul_assoc,W.trace h,← sum_mul,← sum_mul,
    orth,sub_mul]

theorem transfer {X : Type} [Fintype X] (W : Window p B) (h : W.Size Q)
    (hn : 0 < n) (f : X → ℂ_[p])
    (orth : ∀ a : ℕ, ∑ x, f x ^ a = if Q^n-1 ∣ a then ((Q^n:ℕ):ℂ_[p])-1 else 0) :
    (((Q^n:ℕ):ℂ_[p])-1) * nuclearTrace (F.global W Q ^ n) =
      ∑ x, nuclearTrace (F.sampled Q (f x) n) - ∑ b, nuclearTrace (F.sampled Q (W.z b) n) := by
  obtain ⟨D,hD,G,hg,ht⟩ := F.expand W h hn
  simpa only [ht,hg] using G.measure W (PolesLemmas.size_power h hn) f orth

lemma transfer_pair {X : Type} [Fintype X] (G : Family p v C) (W : Window p B) (h : W.Size Q)
    (hn : 0 < n) (f : X → ℂ_[p])
    (orth : ∀ a : ℕ, ∑ x, f x ^ a = if Q^n-1 ∣ a then ((Q^n:ℕ):ℂ_[p])-1 else 0) :
    (((Q^n:ℕ):ℂ_[p])-1) * nuclearTrace ((F.pairWith G).global W Q ^ n) =
      ∑ x, nuclearTrace (F.sampled Q (f x) n) * nuclearTrace (G.sampled Q (f x) n) -
      ∑ b, nuclearTrace (F.sampled Q (W.z b) n) * nuclearTrace (G.sampled Q (W.z b) n) := by
  rw [transfer _ W h hn f orth]
  have he (x : ℂ_[p]) : nuclearTrace ((F.pairWith G).sampled Q x n) =
      nuclearTrace (F.sampled Q x n) * nuclearTrace (G.sampled Q x n) := by
    rw [sampled_pair,trace (F.sampled_nuclear Q x hn) (G.sampled_nuclear Q x hn)]
  simp only [he]

omit [Fintype B] in
theorem tensors {k : ℕ} (hk : 0 < k) :
    ∃ (J : Type) (v : J → PosReal) (D : Type) (_ : Fintype D)
      (G : Family p v D), ∀ (x : ℂ_[p]) (n : ℕ), 0 < n →
        nuclearTrace (G.sampled Q x n) = nuclearTrace (F.sampled Q x n) ^ k := by
  induction k,hk using Nat.le_induction with
  | base => exact ⟨I,w,A,inferInstance,F,fun x n _ => (pow_one _).symm⟩
  | succ k hk ih =>
    obtain ⟨J,v,D,hD,G,he⟩ := ih
    refine ⟨J × I,cross v w,D × A,inferInstance,G.pairWith F,fun x n hn => ?_⟩
    rw [sampled_pair,trace (G.sampled_nuclear _ _ hn) (F.sampled_nuclear _ _ hn),he x n hn,pow_succ]
end Family
end GammaProg.Joint
end
end

/- JointDual -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
open GammaProg.Poles
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]

lemma by_atoms {F G : Sp p w →L[ℂ_[p]] V}
    (h : ∀ i, F (atom p w i) = G (atom p w i)) : F = G := by
  apply ContinuousLinearMap.ext
  intro x
  have hf := (WeightedC0.hasSum_single x).map F.toLinearMap.toAddMonoidHom F.continuous
  have hg := (WeightedC0.hasSum_single x).map G.toLinearMap.toAddMonoidHom G.continuous
  refine (hf.congr_fun ?_).unique hg
  intro i
  have he : WeightedC0.single (w:=w) i (x i) = x i • atom p w i := by
    rw [atom,← WeightedC0.single_smul,mul_one]
  change G (WeightedC0.single i (x i)) = F (WeightedC0.single i (x i))
  rw [he,map_smul,map_smul,h]

def left (y : Sp p v) : Sp p w →L[ℂ_[p]] Sp p (cross w v) :=
  LinearMap.mkContinuous
    { toFun := fun x => pair x y
      map_add' := fun x z => by
        apply WeightedC0.ext;intro k
        simp only [pair_apply,WeightedC0.add_apply,add_mul]
      map_smul' := fun c x => by
        apply WeightedC0.ext;intro k
        simp only [pair_apply,WeightedC0.smul_apply,RingHom.id_apply,mul_assoc] }
    ‖y‖ fun x => (norm_pair x y).trans_eq (mul_comm _ _)

def right (x : Sp p w) : Sp p v →L[ℂ_[p]] Sp p (cross w v) :=
  LinearMap.mkContinuous
    { toFun := fun y => pair x y
      map_add' := fun y z => by
        apply WeightedC0.ext;intro k
        simp only [pair_apply,WeightedC0.add_apply,mul_add]
      map_smul' := fun c y => by
        apply WeightedC0.ext;intro k
        simp only [pair_apply,WeightedC0.smul_apply,RingHom.id_apply,mul_left_comm] }
    ‖x‖ (norm_pair x)

lemma left_apply (x : Sp p w) (y : Sp p v) :
    left y x = pair x y := rfl

lemma right_apply (x : Sp p w) (y : Sp p v) :
    right x y = pair x y := rfl

lemma by_pairs {F G : Sp p (cross w v) →L[ℂ_[p]] V}
    (h : ∀ x y, F (pair x y) = G (pair x y)) : F = G := by
  apply by_atoms
  rintro ⟨i,j⟩
  rw [← pair_atom,h]

lemma by_left {F G : Sp p (cross w v) →L[ℂ_[p]] V}
    (h : ∀ i y, F (pair (atom p w i) y) = G (pair (atom p w i) y)) : F = G := by
  apply by_atoms
  rintro ⟨i,j⟩
  rw [← pair_atom,h]
end

abbrev Dual (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) := Sp p w →L[ℂ_[p]] ℂ_[p]

lemma sum_dual {f : I → ℂ_[p]} {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C * (w i).1) (x : Sp p w) :
    Summable (fun i => x i * f i) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (f:=fun i => ‖x i * f i‖) (g:=fun i => C * (‖x i‖ * (w i).1))
    (fun _ => norm_nonneg _) (fun i => ?_) ?_
  · rw [norm_mul,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)
  simpa only [mul_zero,WeightedC0.toFun_eq_coe] using x.tendsto_zero.const_mul C

def lift {f : I → ℂ_[p]} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C * (w i).1) : Dual p w :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i, x i * f i
      map_add' := fun x y => by
        simp only [WeightedC0.add_apply,add_mul]
        exact (sum_dual hf x).tsum_add (sum_dual hf y)
      map_smul' := fun c x => by
        simp only [WeightedC0.smul_apply,mul_assoc,RingHom.id_apply,smul_eq_mul,tsum_mul_left] }
    C fun x => IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (mul_nonneg hC (norm_nonneg x)) fun i => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)).trans
          ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left (x.term_le_norm i) hC))

lemma lift_atom {f : I → ℂ_[p]} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C * (w i).1)
    (i : I) : lift hC hf (atom p w i) = f i := by
  change ∑' j, atom p w i j * f j = f i
  rw [tsum_eq_single i]
  · rw [atom,WeightedC0.single_apply_same,one_mul]
  intro j hj
  rw [atom,WeightedC0.single_apply_ne hj,zero_mul]

theorem from_rows {R : I → Dual p v} {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ i, ‖R i‖ ≤ C * (w i).1) :
    ∃ F : Dual p (cross w v), ∀ i y, F (pair (atom p w i) y) = R i y := by
  let f (k : I × J) := R k.1 (atom p v k.2)
  have hf (k : I × J) : ‖f k‖ ≤ C * (cross w v k).1 := by
    refine ((R k.1).le_opNorm _).trans ?_
    rw [atom,WeightedC0.norm_single,norm_one,one_mul,cross,PosReal.mul_val,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr k.1) (v _).2.le
  refine ⟨lift hC hf,fun i => ?_⟩
  have he : (lift hC hf).comp (right (atom p w i)) = R i := by
    apply by_atoms
    intro j
    rw [ContinuousLinearMap.comp_apply,right_apply,pair_atom,lift_atom]
  exact fun y => DFunLike.congr_fun he y

lemma dual_pair (F : Dual p w) (G : Dual p v) :
    ∃ H : Dual p (cross w v), ∀ x y, H (pair x y) = F x * G y := by
  let R (i : I) := F (atom p w i) • G
  have hr (i : I) : ‖R i‖ ≤ ‖F‖ * ‖G‖ * (w i).1 := by
    rw [show R i = _ from rfl,norm_smul,mul_right_comm ‖F‖]
    refine mul_le_mul_of_nonneg_right ((F.le_opNorm _).trans_eq ?_) (norm_nonneg _)
    rw [atom,WeightedC0.norm_single,norm_one,one_mul]
  obtain ⟨H,hH⟩ := from_rows (by positivity) hr
  refine ⟨H,fun x y => ?_⟩
  have he : H.comp (left y) = G y • F := by
    apply by_atoms
    intro i
    rw [ContinuousLinearMap.comp_apply,left_apply,hH,smul_apply,smul_eq_mul,mul_comm]
    rfl
  simpa only [ContinuousLinearMap.comp_apply,left_apply,smul_apply,smul_eq_mul,mul_comm]
    using DFunLike.congr_fun he x
end GammaProg.Joint
end
end

/- Covariance -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
open GammaProg.Poles
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

open Mahler
variable {Q M b m n : ℕ} {A B C : Type}

lemma wide {D : Endo p w} {b n : ℕ} (h : ‖D‖ ≤ 1) (hn : n ≤ p^b) (a : ℕ) :
    ‖weight (digit D (p^b) a) n‖ ≤ 1 := by
  let Y := D + ((a / p^b:ℕ):ℂ_[p]) • (1:Endo p w)
  have hY : ‖Y‖ ≤ 1 := by
    refine (op_ultra _ _).trans (max_le h ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
      ContinuousLinearMap.norm_id_le
  have he : digit D (p^b) a = digit Y (p^b) (a % p^b) := by
    simp only [Y,digit,smul_add,smul_smul,add_assoc,← add_smul,← Nat.cast_mul,← Nat.cast_add,
      Nat.div_add_mod]
  rw [he]
  exact weight_bound hY (Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)) hn

def joint (D : Endo p w) (H : Endo p v) :=
  kron D (1:Endo p v) + kron (1:Endo p w) H

lemma one_bound {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hle : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hle

lemma joint_norm {D : Endo p w} {H : Endo p v} (h : ‖D‖ ≤ 1) (k : ‖H‖ ≤ 1) :
    ‖joint D H‖ ≤ 1 := by
  refine (op_ultra _ _).trans (max_le ((bound _ _).trans ?_) ((bound _ _).trans ?_))
  · exact one_bound h (norm_nonneg _) ContinuousLinearMap.norm_id_le
  exact one_bound ContinuousLinearMap.norm_id_le (norm_nonneg _) k

lemma joint_apply (D : Endo p w) (H : Endo p v) (x : Sp p w) (y : Sp p v) :
    joint D H (pair x y) = pair (D x) y + pair x (H y) := by
  rw [joint,add_apply,act,act,one_apply_eq_self,one_apply_eq_self]

namespace Family
variable {F : Family p w A} {G : Family p v C} {D : Endo p w} {Y : Endo p v}

structure Covariant (F : Family p w A) (Q : ℕ) (D : Endo p w) : Prop where
  norm : ‖D‖ ≤ 1
  short : ∀ a, ‖F.op a‖ ≤ 1
  rule : ∀ a x, F.op a (D x) = digit D Q (F.ex a) (F.op a x)

lemma Covariant.stack {G : Family p w C} (h : F.Covariant Q D) (k : G.Covariant M D) :
    (F.stack G Q).Covariant (Q*M) D := by
  refine ⟨h.norm,fun a => ?_,fun a x => ?_⟩
  · exact (norm_mul_le _ _).trans (one_bound (k.short _) (norm_nonneg _) (h.short _))
  simp only [Family.stack,mul_apply_eq_comp,h.rule,digit,add_apply,smul_apply,one_apply_eq_self,
    map_add,map_smul,k.rule,Nat.cast_add,Nat.cast_mul]
  module

lemma Covariant.product (h : F.Covariant Q D) (k : G.Covariant Q Y) :
    (F.pairWith G).Covariant Q (joint D Y) := by
  refine ⟨joint_norm h.norm k.norm,fun a =>
    (bound _ _).trans (one_bound (h.short _) (norm_nonneg _) (k.short _)),fun a x => ?_⟩
  have he : ((F.pairWith G).op a).comp (joint D Y) =
      (digit (joint D Y) Q ((F.pairWith G).ex a)).comp ((F.pairWith G).op a) := by
    apply by_pairs
    intro r s
    simp only [ContinuousLinearMap.comp_apply,joint_apply,map_add,pairWith,act,h.rule,k.rule,
      digit,add_apply,smul_apply,one_apply_eq_self,Nat.cast_add]
    apply WeightedC0.ext
    intro i
    simp only [WeightedC0.add_apply,WeightedC0.smul_apply,pair_apply]
    ring
  exact DFunLike.congr_fun he x

variable [Fintype A] {φ : Dual p w} {z : ℂ_[p]}

def Eigen (F : Family p w A) (φ : Dual p w) (z : ℂ_[p]) :=
  ∀ x, φ (F.atPoint 1 x) = z * φ x

lemma Covariant.sup (h : F.Covariant (p^b) D) (he : F.Eigen φ z) (hn : n ≤ p^b) (x : Sp p w) :
    ‖z * φ (weight D n x)‖ ≤ ‖φ‖ * ‖x‖ := by
  rw [← he]
  simp only [atPoint,one_pow,one_smul,sum_apply,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro a _
  rw [Mahler.pass (h.rule a)]
  refine (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hc := (F.op a).le_of_opNorm_le (h.short a) x
  have hh := (weight _ _).le_of_opNorm_le (wide h.norm hn (F.ex a)) (F.op a x)
  rw [one_mul] at hc hh
  exact hh.trans hc

lemma Covariant.bound_power (h : F.Covariant (p^b) D) (he : F.Eigen φ z)
    (hj : 0 < m) (hn : n ≤ p^(b*m)) (x : Sp p w) :
    ‖z^m * φ (weight D n x)‖ ≤ ‖φ‖ * ‖x‖ := by
  have hs : ∃ (C : Type) (_ : Fintype C) (G : Family p w C),
      G.Covariant (p^(b*m)) D ∧ G.Eigen φ (z^m) := by
    clear hn
    induction m,hj using Nat.le_induction with
    | base => rw [show Nat.succ 0 = 1 from rfl,mul_one,pow_one];exact ⟨A,inferInstance,F,h,he⟩
    | succ m hm ih =>
      obtain ⟨C,hC,G,hg,hh⟩ := ih
      refine ⟨C × A,inferInstance,G.stack F (p^(b*m)),?_,fun x => ?_⟩
      · rw [Nat.mul_succ,pow_add];exact hg.stack h
      rw [at_stack,one_pow,mul_apply_eq_comp,he,hh,pow_succ',mul_assoc]
  obtain ⟨C,hC,G,hg,hh⟩ := hs
  exact hg.sup hh hn x

lemma Covariant.from_power (h : F.Covariant (p^b) D) (he : F.Eigen φ z)
    (hz : z ≠ 0) (hj : 0 < m) (hn : n ≤ p^(b*m)) :
    ‖φ.comp (weight D n)‖ ≤ ‖φ‖ * (‖z‖⁻¹)^m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  rw [ContinuousLinearMap.comp_apply,mul_right_comm,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz) _),mul_comm _ (‖z‖^m),← norm_pow,← norm_mul]
  exact h.bound_power he hj hn x

lemma Covariant.polynomial (h : F.Covariant (p^b) D) (he : F.Eigen φ z) (hz : z ≠ 0) (hb : 0 < b) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖φ.comp (weight D n)‖ ≤ C * n ^ k := by
  have hq := one_lt_pow₀ (Fact.out : p.Prime).one_lt hb.ne'
  have hq' : (1:ℝ) < (p^b:ℕ) := by exact_mod_cast hq
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (‖z‖⁻¹) hq'
  refine ⟨‖φ‖ * ‖z‖⁻¹,k,by positivity,fun n hn => ?_⟩
  have hl : n ≤ p^(b*((Nat.log (p^b) n).succ)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self hq n).le
  refine (h.from_power he hz (Nat.succ_pos _) hl).trans ?_
  rw [pow_succ',← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hk.le _).trans ?_
  rw [pow_right_comm]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.pow_log_le_self (p^b) hn.ne') _

open Filter Topology
lemma Covariant.decay (h : F.Covariant (p^b) D) (he : F.Eigen φ z) (hz : z ≠ 0) (hb : 0 < b)
    {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) :
    Tendsto (fun n : ℕ => ‖φ.comp (weight D n)‖ * r^n) atTop (𝓝 0) := by
  obtain ⟨C,k,hC,hb'⟩ := h.polynomial he hz hb
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k hr hl).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb' n hn) (pow_nonneg hr _)

lemma Covariant.continuous (h : F.Covariant (p^b) D) (he : F.Eigen φ z) (hz : z ≠ 0)
    (hb : 0 < b) (W : Window p B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, ‖φ.comp (weight D i)‖ ≤ C * W.r^i := by
  have ht := h.decay he hz hb (inv_nonneg.mpr W.pos.le) (inv_lt_one_of_one_lt₀ W.large)
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  refine ⟨max 0 C,le_max_left _ _,fun i => ?_⟩
  have hi : ‖φ.comp (weight D i)‖ * W.r⁻¹^i ≤ C := hC (Set.mem_range_self i)
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos W.pos i)] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg W.pos.le _))
end Family
end GammaProg.Joint
end
end

/- Residue -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
open GammaProg.Poles
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

open Mahler
variable {Q M b m n : ℕ} {A B C : Type}
variable {W : Window p B} {d : B} {D : Endo p w} {φ : Dual p w}
variable {F : Family p w A} {z : ℂ_[p]} {L : Dual p (cross W.w w)}

structure Residue (W : Window p B) (d : B) (D : Endo p w)
    (φ : Dual p w) (L : Dual p (cross W.w w)) : Prop where
  center : W.z d = 1
  value : ∀ (c : Option B) (i : ℕ) (x : Sp p w), L (pair (W.point c i) x) =
    if c = some d then φ (weight D i x) else 0

namespace Family
lemma Covariant.lift [Fintype A] (h : F.Covariant (p^b) D) (he : F.Eigen φ z)
    (hz : z ≠ 0) (hb : 0 < b) (hd : W.z d = 1) :
    ∃ L, Residue W d D φ L := by
  obtain ⟨C,hC,hb'⟩ := h.continuous he hz hb W
  let R (k : Option B × ℕ) : Dual p w :=
    if k.1 = some d then φ.comp (weight D k.2) else 0
  have hr (k) : ‖R k‖ ≤ C * (W.w k).1 := by
    unfold R
    split
    · exact hb' _
    rw [norm_zero]; exact mul_nonneg hC (W.w _).2.le
  obtain ⟨L,hL⟩ := from_rows hC hr
  refine ⟨L,hd,fun c i x => ?_⟩
  change L (pair (atom p W.w (c,i)) x) = _
  rw [hL]
  simp only [R]
  split <;> rfl
end Family

namespace Residue

lemma nonzero (h : Residue W d D φ L) (hφ : φ ≠ 0) : L ≠ 0 := by
  intro hl
  apply hφ
  apply ContinuousLinearMap.ext
  intro x
  have he := h.value (some d) 0 x
  rw [ite_eq_left rfl,weight_zero,hl,zero_apply] at he
  exact he.symm

lemma geom (h : Residue W d D φ L) (Q a i : ℕ) (x : Sp p w) :
    L (pair (W.twist Q a (W.point none i)) x) = 0 := by
  rw [Window.twist,mul_apply_eq_comp,Window.shift_poly,Window.U_point,Window.image]
  split
  · rw [h.value,ite_eq_right (by simp)]
  rw [← left_apply,map_zero,map_zero]

lemma polar (h : Residue W d D φ L) (Q a i : ℕ) (c : B) (x : Sp p w) :
    L (pair (W.twist Q a (W.point (some c) i)) x) =
      if some c = some d then φ (takeJet ℂ_[p] Q a i (fun j => weight D j x)) else 0 := by
  induction a generalizing i with
  | zero =>
    rw [Window.twist,pow_zero,mul_one,Window.U_point,Window.image,← left_apply]
    simp only [takeJet,map_sum,map_smul,left_apply,h.value]
    split <;> simp_all only [smul_zero,sum_const_zero]
  | succ a ih =>
    rw [Window.twist,pow_succ,← mul_assoc,mul_apply_eq_comp,← Window.twist,Window.shift_point]
    cases i with
    | zero =>
      rw [Window.step,map_add,map_smul,← left_apply,map_add,map_smul,left_apply,left_apply,
        map_add,map_smul,h.geom,ih,initial,initial,add_zero]
      split
      · next he => rw [Option.some.inj he,h.center,one_smul]
      rw [smul_zero]
    | succ i =>
      rw [Window.step,map_smul,map_add,← left_apply,map_smul,map_add,left_apply,left_apply,
        map_smul,map_add,ih,ih,collect,map_add]
      split
      · next he => rw [Option.some.inj he,h.center,one_smul,add_comm]
      rw [add_zero,smul_zero]

lemma twisted (h : Residue W d D φ L) (k : F.Covariant (p^b) D)
    (a : A) (c : Option B) (i : ℕ) (x : Sp p w) :
    L (kron (W.twist (p^b) (F.ex a)) (F.op a) (pair (W.point c i) x)) =
      if c = some d then φ (F.op a (weight D i x)) else 0 := by
  rw [act]
  cases c with
  | none => rw [h.geom,ite_eq_right (by simp)]
  | some c => rw [h.polar,transport D b (F.ex a) i (k.rule a)]

lemma eigen [Fintype A] (h : Residue W d D φ L) (k : F.Covariant (p^b) D) (he : F.Eigen φ z) :
    L.comp (F.global W (p^b)) = z • L := by
  apply by_left
  rintro ⟨c,i⟩ x
  change L (F.global W (p^b) (pair (W.point c i) x)) = z * L (pair (W.point c i) x)
  simp only [Family.global,sum_apply,map_sum,h.twisted k,h.value]
  split
  · rw [← he]
    simp only [Family.atPoint,one_pow,one_smul,sum_apply,map_sum]
  simp

lemma horizontal (h : Residue W d D φ L) :
    L.comp (joint W.H D) = 0 := by
  apply by_left
  rintro ⟨c,i⟩ x
  change L (joint W.H D (pair (W.point c i) x)) = 0
  rw [joint_apply,Window.H_point,map_add]
  cases c with
  | none =>
    rw [Window.tangent,← left_apply,map_smul,left_apply,map_smul,h.value,h.value]
    simp
  | some c =>
    rw [Window.tangent,← left_apply,map_neg,map_add,map_smul,map_smul,left_apply,left_apply,
      map_neg,map_add,map_smul,map_smul,h.value,h.value,h.value]
    split
    · have hc : weight D i (D x) = D (weight D i x) := by
        rw [weight,smul_apply,smul_apply,map_smul,
          GammaProg.Gauge.passive (X:=D) (Y:=D) (L:=D) (fun _ => rfl)]
      rw [hc,weight_succ,map_add,map_smul,map_smul,Nat.cast_succ,neg_add_cancel]
    simp
end Residue

open GammaProg.Gauge
namespace Residue
variable {U V : Arrow p v w} {Y : Endo p v}

lemma flat (hu : ∀ y, D (U y) = U (Y y)) (n : ℕ) (y : Sp p v) :
    weight D n (U y) = U (weight Y n y) := by
  rw [weight,weight,smul_apply,smul_apply,map_smul,passive hu]

lemma rising (hu : ∀ y, D (U y) = U (Y y) + U y) (n : ℕ) (y : Sp p v) :
    weight D (n+1) (U y) = U (weight Y (n+1) y) + U (weight Y n y) := by
  have ht : ((n+1:ℕ):ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [weight,smul_apply,map_smul,active hu,smul_add,smul_smul]
  rw [Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ ht,mul_one]

lemma passive_edge (h : Residue W d D φ L) (hu : ∀ y, D (U y) = U (Y y))
    (hv : ∀ y, D (V y) = V (Y y)) (he : ∀ y, φ (U y) = φ (V y)) :
    L.comp (kron (1:W.Endo) U) = L.comp (kron (1:W.Endo) V) := by
  apply by_left
  rintro ⟨c,i⟩ y
  change L (kron (1:W.Endo) U (pair (W.point c i) y)) = L (kron (1:W.Endo) V (pair (W.point c i) y))
  rw [act,act,one_apply_eq_self,h.value,h.value,flat hu,flat hv,he]

lemma active_edge (h : Residue W d D φ L) (hu : ∀ y, D (U y) = U (Y y) + U y)
    (hv : ∀ y, D (V y) = V (Y y)) (he : ∀ y, φ (U y) = φ (V y)) :
    L.comp (kron (1:W.Endo) U) = L.comp (kron W.shift V) := by
  apply by_left
  rintro ⟨c,i⟩ y
  change L (kron (1:W.Endo) U (pair (W.point c i) y)) = L (kron W.shift V (pair (W.point c i) y))
  rw [act,act,one_apply_eq_self,h.value,Window.shift_point]
  rcases c with _|c
  · rw [Window.step,h.value];simp
  cases i with
  | zero =>
    rw [Window.step,← left_apply,map_add,map_smul,left_apply,left_apply,map_add,map_smul,
      h.value,h.value,ite_eq_right (by simp : (none:Option B) ≠ some d),add_zero]
    split
    · next hc => rw [Option.some.inj hc,h.center,one_smul,weight_zero,weight_zero,he]
    rw [smul_zero]
  | succ i =>
    rw [Window.step,← left_apply,map_smul,map_add,left_apply,left_apply,map_smul,map_add,h.value,h.value]
    split
    · next hc =>
      rw [Option.some.inj hc,h.center,one_smul,rising hu,map_add,flat hv,flat hv,he,he]
    rw [add_zero,smul_zero]
end Residue

lemma HS_power (W : Window p B) (a : ℕ) :
    W.H * W.shift^a = W.shift^a * W.H + (a:ℂ_[p]) • W.shift^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,← mul_assoc,ih,add_mul,mul_assoc,W.HS,mul_add,smul_mul_assoc,
      ← mul_assoc,Nat.cast_succ,add_smul,one_smul]
    abel

lemma UH_twist (W : Window p B) (Q a : ℕ) :
    (Q:ℂ_[p]) • (W.H * W.twist Q a) =
      W.twist Q a * W.H + (a:ℂ_[p]) • W.twist Q a := by
  rw [Window.twist,← mul_assoc,← smul_mul_assoc,← W.UH,mul_assoc,HS_power,
    mul_add,← mul_assoc,mul_smul_comm]

lemma global_horizontal [Fintype A] (W : Window p B) (h : F.Covariant Q D) :
    F.global W Q * joint W.H D = (Q:ℂ_[p]) • (joint W.H D * F.global W Q) := by
  simp only [Family.global,sum_mul,mul_sum,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  apply by_pairs
  intro x y
  have he := DFunLike.congr_fun (UH_twist W Q (F.ex a)) x
  simp only [smul_apply,mul_apply_eq_comp,add_apply] at he
  rw [mul_apply_eq_comp,joint_apply,map_add,act,act,smul_apply,mul_apply_eq_comp,act,joint_apply,
    h.rule,digit,add_apply,smul_apply,smul_apply,one_apply_eq_self]
  apply WeightedC0.ext
  intro i
  have hi := DFunLike.congr_fun he i.1
  simp only [WeightedC0.add_apply,WeightedC0.smul_apply,pair_apply] at hi ⊢
  linear_combination -(F.op a y i.2) * hi
end GammaProg.Joint
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Arrive
section
/- AtZero -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg Module
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Bridge Rank.Tate Thin.Ordered Word Silent.Tate
variable {p d k h r : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
    {F : Sheet p A B 0 →L[ℂ_[p]] V}
variable [LinearOrder (Option B)] [LinearOrder A] {e' : A ≃ Fin d ⊕ Fin (r-d)}

theorem Witness.at_zero (H : Witness e' hb S 0 F)
    (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B) :
    Nuclear.Within F.toLinearMap.range
      (Ranks.row (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  let φ := (padicValSubring p).subtype
  apply bounded_spans
  intro h
  obtain ⟨hf,hm⟩ := Witness.levels (β:=0) H h
  exact ⟨hf,hm.trans (Full.sum_bound e' Fintype.card_option hr hd
    (Fiber.Symbol.alpha_nodes φ S) (Or.inr rfl) (stencil_correct hb S φ) (range h))⟩

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma Witness.annul (H : Witness e hb S 0 F) (i : Option B) (x : Sheet p A B 1) :
    F (startM A hb S (some i) x) = 0 := by
  rw [H.2,Pi.zero_apply,zero_smul]

def along (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype B] (t : ℕ) : Maps p A B t t :=
  ∑ i : Option B, mulVar i

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma along_move (i : Option (Option B)) (x : Sheet p A B 1) :
    along p A B 0 (startM A hb S i x) =
      startM A hb S i (along p A B 1 x) +
       if i = none then 0 else startM A hb S i x := by
  simp only [along,sum_apply,var_plain,sum_add_distrib,map_sum]
  cases i <;> simp

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma Witness.along_zero (H : Witness e hb S 0 F) :
    Witness e hb S 0 (F.comp (along p A B 0)) := by
  constructor
  · intro x hx
    rw [ContinuousLinearMap.comp_apply,along,sum_apply,map_sum]
    exact sum_eq_zero fun i _ => H.1 _ (var_project e i _ hx)
  intro i x
  rw [ContinuousLinearMap.comp_apply,along_move,ite_eq_right (by simp),map_add,
    H.annul,H.annul,add_zero,Pi.zero_apply,zero_smul]

namespace Center
variable (e hb S)

def cut : Submodule ℂ_[p] (Sheet p A B 0) :=
  (LinearMap.ker (project e p B 0).toLinearMap ⊔
    ⨆ i, LinearMap.range (startM A hb S (some i)).toLinearMap).topologicalClosure

instance closed : IsClosed (cut e hb S : Set (Sheet p A B 0)) := isClosed_closure

abbrev Fiber := Sheet p A B 0 ⧸ cut e hb S

def out : Sheet p A B 0 →L[ℂ_[p]] Fiber e hb S := (cut e hb S).mkQL

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma origin : Witness e hb S 0 (out e hb S) := by
  constructor
  · intro x hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact Submodule.le_topologicalClosure _ (Submodule.mem_sup_left hx)
  intro i x
  rw [Pi.zero_apply,zero_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply Submodule.le_topologicalClosure
  exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i ⟨x,rfl⟩)

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma annihilates (H : Witness e hb S 0 F) :
    cut e hb S ≤ LinearMap.ker F.toLinearMap := by
  refine Submodule.topologicalClosure_minimal _ ?_ F.isClosed_ker
  refine sup_le (fun x hx => H.1 x hx) (iSup_le fun i => ?_)
  rintro _ ⟨x,rfl⟩
  exact H.annul i x

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma stable : cut e hb S ≤ Submodule.comap (along p A B 0).toLinearMap (cut e hb S) := by
  intro x hx
  change along p A B 0 x ∈ cut e hb S
  exact (Submodule.Quotient.mk_eq_zero (cut e hb S)).mp
    (annihilates e hb S (origin e hb S).along_zero hx)

def action : Module.End ℂ_[p] (Fiber e hb S) :=
  Submodule.mapQ _ _ (along p A B 0).toLinearMap (stable e hb S)

lemma bound (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B)
    (e' : A ≃ Fin d ⊕ Fin (r-d)) :
    Nuclear.Within (⊤ : Submodule ℂ_[p] (Fiber e' hb S))
      (Ranks.row (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  have hu := (origin e' hb S).at_zero hr hd
  rwa [LinearMap.range_eq_top.mpr (show Function.Surjective (out e' hb S).toLinearMap from
    (cut e' hb S).mkQ_surjective)] at hu

lemma exceptional (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B)
    (e' : A ≃ Fin d ⊕ Fin (r-d)) :
    Set.Finite {z : ℂ_[p] | (action e' hb S).HasEigenvalue z} := by
  obtain ⟨hfin,_⟩ := bound hb S hr hd e'
  let _ : FiniteDimensional ℂ_[p] (Fiber e' hb S) :=
    FiniteDimensional.of_injective (LinearMap.id.codRestrict
      (⊤ : Submodule ℂ_[p] (Fiber e' hb S)) (fun _ => Submodule.mem_top))
        (fun _ _ he => congrArg Subtype.val he)
  exact (action e' hb S).finite_hasEigenvalue

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma indicial {x : Sheet p A B 0} {z : ℂ_[p]}
    (he : ¬ (action e hb S).HasEigenvalue z)
    (hx : along p A B 0 x - z • x ∈ cut e hb S) : x ∈ cut e hb S := by
  apply (Submodule.Quotient.mk_eq_zero (cut e hb S)).mp
  by_contra hh
  apply he
  apply Module.End.hasEigenvalue_of_hasEigenvector
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hh⟩
  have ht := (Submodule.Quotient.mk_eq_zero (cut e hb S)).mpr hx
  change (cut e hb S).mkQ (along p A B 0 x - z • x) = 0 at ht
  rw [map_sub,map_smul,sub_eq_zero] at ht
  exact ht
end Center
end GpFruit.Stage
end
end

/- Kummer -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
open GammaProg.Poles
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

open Mahler
variable {Q M b m n : ℕ} {A B C : Type}
variable {W : Window p B} {d : B} {D : Endo p w} {φ : Dual p w}
variable {F : Family p w A} {z : ℂ_[p]} {L : Dual p (cross W.w w)}
namespace Family

def twist (F : Family p w A) (a : ℕ) : Family p w A := ⟨fun x => F.ex x + a, F.op, F.nu⟩

def offset (D : Endo p w) (y : ℂ_[p]) := D - y • (1:Endo p w)

lemma offset_norm {y : ℂ_[p]} (hD : ‖D‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖offset D y‖ ≤ 1 := by
  rw [offset,sub_eq_add_neg]
  refine (op_ultra _ _).trans (max_le hD ?_)
  rw [norm_neg,norm_smul]
  exact one_bound hy (norm_nonneg _) ContinuousLinearMap.norm_id_le

lemma Covariant.twist {y : ℂ_[p]} (h : F.Covariant Q D)
    (hy : ‖y‖ ≤ 1) {a : ℕ} (he : (a:ℂ_[p]) = ((Q:ℂ_[p])-1)*y) :
    (F.twist a).Covariant Q (offset D y) := by
  refine ⟨offset_norm h.norm hy,h.short,fun i x => ?_⟩
  simp only [Family.twist,offset,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,
    h.rule,digit,add_apply,Nat.cast_add,he]
  module

def turns (Q a n : ℕ) := ∑ i ∈ range n, (Q^i)*a

lemma turns_closed (Q a n : ℕ) :
    (Q-1) * turns Q a n = (Q^n-1)*a := by
  by_cases hq : Q = 0
  · subst Q
    cases n <;> simp
  rw [turns,← sum_mul,← mul_assoc]
  congr 1
  have h (n) : (Q-1) * (∑ i ∈ range n, Q^i) + 1 = Q^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,add_right_comm,ih,← one_add_mul,
        show 1+(Q-1)=Q by omega,pow_succ']
  exact Nat.eq_sub_of_add_eq (h n)

variable [Fintype A]

lemma twist_at (F : Family p w A) (a : ℕ) (x : ℂ_[p]) :
    (F.twist a).atPoint x = x^a • F.atPoint x := by
  simp only [atPoint,Family.twist,pow_add,Finset.smul_sum,smul_smul,mul_comm (x^a)]

lemma Eigen.twist (h : F.Eigen φ z) (a : ℕ) : (F.twist a).Eigen φ z := by
  intro x
  rw [twist_at,one_pow,one_smul,h]

lemma twist_sampled (F : Family p w A) (Q a n : ℕ) (x : ℂ_[p]) :
    (F.twist a).sampled Q x n = x^turns Q a n • F.sampled Q x n := by
  induction n with
  | zero => simp only [sampled,turns,range_zero,sum_empty,pow_zero,one_smul]
  | succ n ih =>
    rw [sampled,twist_at,ih,smul_mul_assoc,mul_smul_comm,smul_smul,sampled,turns,turns,
      sum_range_succ,pow_add,pow_mul,mul_comm ((x^(Q^n))^a)]

lemma twist_trace (F : Family p w A) (Q a n : ℕ) (x : ℂ_[p]) :
    nuclearTrace ((F.twist a).sampled Q x n) =
    x^turns Q a n * nuclearTrace (F.sampled Q x n) := by
  rw [twist_sampled,nuclearTrace_smul]

variable [Fintype C] {G : Family p v C} {ψ : Dual p v} {z' : ℂ_[p]}

lemma Eigen.pair (h : F.Eigen φ z) (k : G.Eigen ψ z') (hf : φ ≠ 0) (hg : ψ ≠ 0) :
    ∃ R : Dual p (cross w v), R ≠ 0 ∧ (F.pairWith G).Eigen R (z*z') := by
  obtain ⟨R,hR⟩ := dual_pair φ ψ
  refine ⟨R,?_,?_⟩
  · intro hn
    have hx : ∃ x, φ x ≠ 0 := by
      by_contra! he
      exact hf (ContinuousLinearMap.ext he)
    have hy : ∃ y, ψ y ≠ 0 := by
      by_contra! he
      exact hg (ContinuousLinearMap.ext he)
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    exact mul_ne_zero hx hy ((hR x y).symm.trans (by rw [hn,zero_apply]))
  have he : R.comp ((F.pairWith G).atPoint 1) = (z*z') • R := by
    apply by_pairs
    intro x y
    rw [ContinuousLinearMap.comp_apply,at_pair,act,hR,h,k,smul_apply,hR,smul_eq_mul]
    ring
  exact fun x => DFunLike.congr_fun he x

theorem Covariant.tensor (h : F.Covariant Q D) (he : F.Eigen φ z) (hf : φ ≠ 0)
    {k : ℕ} (hk : 0 < k) :
    ∃ (J : Type) (v : J → PosReal) (C : Type) (_ : Fintype C)
      (G : Family p v C) (Y : Endo p v) (ψ : Dual p v),
      G.Covariant Q Y ∧ G.Eigen ψ (z^k) ∧ ψ ≠ 0 ∧
      ∀ (x : ℂ_[p]) (n : ℕ), 0 < n →
        nuclearTrace (G.sampled Q x n) = nuclearTrace (F.sampled Q x n) ^ k := by
  induction k,hk using Nat.le_induction with
  | base =>
    rw [show Nat.succ 0 = 1 from rfl,pow_one]
    exact ⟨I,w,A,inferInstance,F,D,φ,h,he,hf,fun x n _ => (pow_one _).symm⟩
  | succ k hk ih =>
    obtain ⟨J,v,C,hC,G,Y,ψ,hg,hj,hψ,ht⟩ := ih
    obtain ⟨R,hR,hr⟩ := hj.pair he hψ hf
    refine ⟨J × I,cross v w,C × A,inferInstance,G.pairWith F,joint Y D,R,
      hg.product h,by rwa [pow_succ],hR,fun x n hn => ?_⟩
    rw [sampled_pair,trace (G.sampled_nuclear _ _ hn) (F.sampled_nuclear _ _ hn),ht x n hn,pow_succ]
end Family
end GammaProg.Joint
end
end

/- Avoid -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
open GammaProg.Poles
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

open Mahler
variable {Q M b m n : ℕ} {A B C : Type}
variable {W : Window p B} {d : B} {D : Endo p w} {φ : Dual p w}
variable {F : Family p w A} {z : ℂ_[p]} {L : Dual p (cross W.w w)}

namespace Avoid
variable {a c i j l r : ℕ}

def Forbidden (z : ℂ_[p]) (l : ℕ) := l.Prime ∧
  ∃ a j : ℕ, 0 < a ∧ a < l ∧ z = (a:ℂ_[p]) / l - j

lemma unique : Set.Subsingleton {l | Forbidden z l} := by
  intro l hl r hr
  obtain ⟨hl,a,i,ha,hal,he⟩ := hl
  obtain ⟨hr,c,j,hc,hcr,hf⟩ := hr
  have h0 : (l:ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have h1 : (r:ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have heq := he.symm.trans hf
  have hg : a*r+l*(r*j) = l*(c+r*i) := by
    have h : (a:ℂ_[p])*r+l*(r*j) = l*(c+r*i) := by
      field_simp at heq
      linear_combination heq
    exact_mod_cast h
  have hd : l ∣ a*r := by
    have h := dvd_mul_right l (c+r*i)
    rw [← hg] at h
    exact (Nat.dvd_add_iff_left (dvd_mul_right l (r*j))).mpr h
  have hd' := (hl.dvd_mul.mp hd).resolve_left (Nat.not_dvd_of_pos_of_lt ha hal)
  exact (Nat.prime_dvd_prime_iff_eq hl hr).mp hd'

lemma many {Z : Set ℂ_[p]} (h : Z.Finite) (N : ℕ) :
    ∃ l : ℕ, N < l ∧ l.Prime ∧ ∀ a : ℕ, 0 < a → a < l →
      ∀ j : ℕ, (a:ℂ_[p])/l - j ∉ Z := by
  have hf : Set.Finite (⋃ z ∈ Z, {l | Forbidden z l}) :=
    h.biUnion fun _ _ => unique.finite
  obtain ⟨m,hm⟩ := hf.bddAbove
  obtain ⟨l,hl,hp⟩ := Nat.exists_infinite_primes (max N m+1)
  refine ⟨l,by omega,hp,fun a ha hb j hz => ?_⟩
  have hu : l ≤ m := hm (Set.mem_biUnion hz
    (show l ∈ {n | Forbidden ((a:ℂ_[p])/(l:ℂ_[p]) - (j:ℂ_[p])) n} from ⟨hp,a,j,ha,hb,rfl⟩))
  omega

lemma unit (W : Window p B) (h : W.Size Q) :
    ‖((Q:ℂ_[p])-1)‖ = 1 := by
  rw [norm_sub_rev,sub_eq_add_neg,norm_add_eq_of_norm_lt]
  · simp
  rw [norm_neg,norm_one]
  exact W.small h

lemma realize (W : Window p B) (h : W.Size Q) (hl : 0 < l) (hd : l ∣ Q-1) (a : ℕ) :
    ‖(a:ℂ_[p])/l‖ ≤ 1 ∧ (((Q-1)/l*a:ℕ):ℂ_[p]) = ((Q:ℂ_[p])-1)*((a:ℂ_[p])/l) := by
  have hq := h.big
  have he : (((Q-1)/l*a:ℕ):ℂ_[p]) = ((Q:ℂ_[p])-1)*((a:ℂ_[p])/l) := by
    rw [← Nat.cast_one (R:=ℂ_[p]),← Nat.cast_sub hq.le,
      ← mul_div_assoc,eq_div_iff (Nat.cast_ne_zero.mpr hl.ne')]
    norm_cast
    rw [mul_right_comm,Nat.div_mul_cancel hd]
  refine ⟨?_,he⟩
  have hn := IsUltrametricDist.norm_natCast_le_one ℂ_[p] ((Q-1)/l*a)
  rwa [he,norm_mul,unit W h,one_mul] at hn

lemma order (Q l : ℕ) (hq : Q > 1) (hl : l ∣ Q-1) (n : ℕ) :
    (Q^n-1) = l * Family.turns Q ((Q-1)/l) n := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Q-1 by omega)
  rw [mul_left_comm _ l,Family.turns_closed,mul_comm l,mul_assoc,mul_comm ((Q-1)/l),
    Nat.mul_div_cancel' hl,mul_comm]

lemma average {x : ℂ_[p]} (h : x^l = 1) :
    ∑ j ∈ Ico 1 l, x^j = (if x=1 then (l:ℂ_[p]) else 0) - 1 ∨ l=0 := by
  by_cases hl : l=0
  · exact Or.inr hl
  left
  rw [sum_Ico_eq_sub _ (by omega : 1 ≤ l),sum_range_one,pow_zero]
  split
  · next hx => simp [hx]
  next hx =>
    rw [geom_sum_eq hx,h,sub_self,zero_div]
end Avoid
end GammaProg.Joint
end
end

/- Arrive -/
section
noncomputable section
namespace GpFruit.Stage
open Finset Equiv GammaDwork GammaProg GammaProg.Mahler Silent.Tate Digits
open GammaProg.Joint GammaProg.Poles
open scoped Classical
variable {p n d k : ℕ} [Fact p.Prime] {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
variable {φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p]} {z : ℂ_[p]}

abbrev massless (A B : Type) [Fintype B] (t : ℕ) : Tiles A B t → PosReal :=
  fun _ => PosReal.one

omit [Fintype A] [DecidableEq B] in
lemma along_norm (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype B] (t : ℕ) :
    ‖along p A B t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [along,sum_apply,one_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun i _ => ?_
  have hn : ‖(mulVar i : Maps p A B t t)‖ ≤ 1 := WeightedC0.norm_mkCLM_le _ _ _ _
  simpa only [one_mul] using (mulVar i).le_of_opNorm_le hn x

variable [LinearOrder (Option B)] [NeZero n]
variable (hp : 2 ≤ p)
abbrev Inputs (B : Type) [Fintype B] (p n : ℕ) :=
  Darts (p^n) (∅ : Finset (Option B))

def ensemble (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (h : Move S S n 1) :
    Family p (massless A B 0) (Inputs B p n) where
  ex a := ∑ i, Grid.digits a.val i
  op := piece hp A hb h
  nu a := by
    unfold piece
    apply IsNuclear.smul
    exact (trace_formula (Drift.allRows_var A _ _) (power_contract p n)
      (Drift.cartier p 1 (p^n) (Grid.digits a.val)).hd).1

lemma piece_move (hb : 1 ≤ Fintype.card B) (h : Move S S n 1)
    (a : Inputs B p n) (i : Option B) (x : Sheet p A B 0) :
    piece hp A hb h a (mulVar i x) =
    digit (mulVar i) (p^n) (Grid.digits a.val i) (piece hp A hb h a x) := by
  unfold piece
  have he := Drift.allRows_var A (Drift.cartier p 1 (p^n) (Grid.digits a.val))
    (selected hp hb h (available (card_empty (α:=Option B))) card_empty a).base i x
  rw [smul_apply,he,smul_add]
  simp only [digit,add_apply,smul_apply,one_apply_eq_self,Drift.cartier,Perm.one_apply,map_smul]
  module

theorem covariant (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (h : Move S S n 1) :
    (ensemble hp A hb h).Covariant (p^n) (along p A B 0) := by
  refine ⟨along_norm _ _ _ _,fun a => (short_piece hp hb h a none).short,fun a x => ?_⟩
  change piece hp A hb h a (along p A B 0 x) =
    digit (along p A B 0) (p^n) (∑ i, Grid.digits a.val i) (piece hp A hb h a x)
  simp only [along,sum_apply,map_sum,piece_move,digit,add_apply,smul_apply,one_apply_eq_self,
    Nat.cast_sum,sum_add_distrib,Finset.smul_sum,Finset.sum_smul]

theorem Witness.at_one (H : Witness e hb S S.scalar φ) (hs : Move S S n 1)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x) :
    (ensemble hp A hb hs).Eigen φ z := by
  intro x
  have hk (y : Sheet p A B 0) : φ (trim p A B 0 y) = φ y :=
    sub_eq_zero.mp ((map_sub φ _ _).symm.trans (H.1 _ (by rw [map_sub,project_trim,sub_self])))
  rw [← he,transfer_eq A hp hb hs card_empty]
  simp only [Family.atPoint,ensemble,one_pow,one_smul,blend,sum_apply,smul_apply,map_sum,piece,
    map_smul,branch,fanout,ContinuousLinearMap.comp_apply,hk]
  exact sum_congr Orbit.agree (fun _ _ => rfl)

variable {C : Type} {W : Window p C} {c : C} {y : ℂ_[p]}
  {L : Joint.Dual p (cross W.w (massless A B 0))}

open Family

omit [LinearOrder (Option B)] [NeZero n] [DecidableEq B] in
lemma keeps_project (i : ℕ) (x : Sheet p A B 0) (hx : project e p B 0 x = 0) :
    project e p B 0 (Mahler.weight (Family.offset (along p A B 0) y) i x) = 0 := by
  have hm (k : ℕ) : project e p B 0 (Gauge.fall (Family.offset (along p A B 0) y) k x) = 0 := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Gauge.fall_succ,map_sub,map_smul,ih,smul_zero,sub_zero]
      generalize Gauge.fall (Family.offset (along p A B 0) y) k x = v at ih ⊢
      simp only [Family.offset,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,ih,smul_zero,
        sub_zero,along,sum_apply,map_sum]
      exact sum_eq_zero fun j _ => var_project e j _ ih
  rw [Mahler.weight,smul_apply,map_smul,hm,smul_zero]

omit [LinearOrder (Option B)] [NeZero n] in
lemma Witness.kill_project (H : Witness e hb S S.scalar φ)
    (hL : Residue W c (Family.offset (along p A B 0) y) φ L) (x : Sheet p A B 0)
    (hx : project e p B 0 x = 0) (v : W.Space) :
    L (Joint.pair v x) = 0 := by
  have ht : L.comp (left x) = 0 := by
    apply by_atoms
    rintro ⟨a,i⟩
    change L (Joint.pair (W.point a i) x) = 0
    rw [hL.value,H.1 _ (keeps_project _ _ hx),ite_self]
  exact DFunLike.congr_fun ht v

omit [LinearOrder (Option B)] [NeZero n] in
lemma Witness.kill_edge (H : Witness e hb S S.scalar φ)
    (hL : Residue W c (Family.offset (along p A B 0) y) φ L) (i : Option B) :
    L.comp (kron (1:W.Endo) (startM A hb S (some i))) =
      L.comp (kron W.shift (S.scalar i • startM A hb S none)) := by
  refine hL.active_edge (Y:=Family.offset (along p A B 1) y) ?_ ?_ ?_
  · intro x
    simp only [Family.offset,sub_apply,along_move,reduceCtorEq,ite_false,map_sub,map_smul,
      smul_apply,one_apply_eq_self]
    abel
  · intro x
    simp only [Family.offset,sub_apply,smul_apply,map_smul,along_move,ite_true,add_zero,
      map_sub,one_apply_eq_self]
    module
  · intro x
    rw [smul_apply,map_smul]
    exact H.2 i x

def GlobalWitness (W : Window p C) (h : Move S S n 1) (e : A ≃ Fin d ⊕ Fin k)
    (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B) (a : ℕ) (z : ℂ_[p]) (L : Joint.Dual p
      (cross W.w (massless A B 0))) :=
  L ≠ 0 ∧ L.comp (((ensemble hp A hb h).twist a).global W (p^n)) = z • L ∧
  (∀ x : Sheet p A B 0, project e p B 0 x = 0 → ∀ v : W.Space, L (Joint.pair v x) = 0) ∧
  ∀ i : Option B, L.comp (kron (1:W.Endo) (startM A hb S (some i))) =
    L.comp (kron W.shift (S.scalar i • startM A hb S none))

theorem Witness.arrive (H : Witness e hb S S.scalar φ) (hs : Move S S n 1)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x)
    (hf : φ ≠ 0) (hz : z ≠ 0) (hc : W.z c = 1) (hq : W.Size (p^n))
    {l : ℕ} (hl : 0 < l) (hd : l ∣ p^n-1) (a : ℕ) :
    ∃ L, GlobalWitness W hs e hp hb ((p^n-1)/l*a) z L ∧
      L.comp (joint W.H (Family.offset (along p A B 0) ((a:ℂ_[p])/l))) = 0 := by
  obtain ⟨hy,ha⟩ := Avoid.realize W hq hl hd a
  have h₁ := (covariant hp A hb hs).twist hy ha
  have h₂ := (H.at_one hp hs he).twist ((p^n-1)/l*a)
  obtain ⟨L,hL⟩ := h₁.lift h₂ hz (NeZero.pos n) hc
  exact ⟨L,⟨hL.nonzero hf,hL.eigen h₁ h₂,H.kill_project hL,H.kill_edge hL⟩,hL.horizontal⟩
end GpFruit.Stage
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Tags
section
/- Jets -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Poles
variable {p Q M a i j n : ℕ} [Fact p.Prime] {B : Type}
open GammaProg.Joint
namespace Window
variable (W : Window p B)

def raw : ℕ → Option B × ℕ → ℂ_[p]
  | n,(none,i) => if n=i then 1 else 0
  | 0,(some _,_) => 0
  | n+1,(some b,i) => (-1:ℂ_[p])^(i+1) * ((n+i).choose i:ℂ_[p]) * (W.z b)⁻¹^(n+1)

lemma raw_le (n : ℕ) (k : Option B × ℕ) : ‖W.raw n k‖ ≤ 1 := by
  rcases k with ⟨_|b,i⟩
  · rw [raw]; split <;> simp
  cases n with
  | zero => rw [raw,norm_zero];norm_num
  | succ n =>
    rw [raw,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow,
      norm_inv,W.unit,inv_one,one_pow,mul_one]
    exact IsUltrametricDist.norm_natCast_le_one _ _

lemma raw_bound (n : ℕ) (k) : ‖W.raw n k‖ ≤ 1 * (W.w k).1 :=
  (W.raw_le _ _).trans (by rw [one_mul];exact one_le_pow₀ W.large.le)

def coeff (n : ℕ) : Dual p W.w := Joint.lift zero_le_one (W.raw_bound n)

lemma coeff_point (n : ℕ) (b : Option B) (i : ℕ) :
    W.coeff n (W.point b i) = W.raw n (b,i) :=
  lift_atom _ _ _

lemma coeff_small (n : ℕ) (x : W.Space) : ‖W.coeff n x‖ ≤ ‖x‖ := by
  change ‖∑' k, x k * W.raw n k‖ ≤ _
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k => ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left ((W.raw_le _ _).trans
    (one_le_pow₀ W.large.le (n:=k.2))) (norm_nonneg _)).trans (x.term_le_norm _)

lemma scale_raw (n i : ℕ) (b : B) :
    W.z b * (W.raw (n+1) (some b,i+1)+W.raw (n+1) (some b,i)) =
      W.raw n (some b,i+1) := by
  have hu := norm_ne_zero_iff.mp (show ‖W.z b‖ ≠ 0 by rw [W.unit];norm_num)
  cases n with
  | zero =>
    simp only [raw,zero_add,Nat.choose_self,Nat.cast_one,pow_succ]
    ring
  | succ n =>
    rw [raw,raw,raw,Nat.succ_add n i,show n+1+(i+1) = n+i+1+1 by omega,
      Nat.choose_succ_succ' (n+i+1) i,Nat.cast_add,show n+(i+1) = n+i+1 by omega]
    rw [pow_succ _ (i+1),pow_succ _ (n+1)]
    field_simp
    ring

lemma origin_shift : (W.coeff 0).comp W.shift = 0 := by
  apply by_atoms
  rintro ⟨a,i⟩
  change W.coeff 0 (W.shift (W.point a i)) = 0
  rw [shift_point]
  cases a <;> cases i <;> simp [step,coeff_point,raw]

lemma raised (n : ℕ) : (W.coeff (n+1)).comp W.shift = W.coeff n := by
  apply by_atoms
  rintro ⟨a,i⟩
  change W.coeff (n+1) (W.shift (W.point a i)) = W.coeff n (W.point a i)
  rw [shift_point,coeff_point]
  rcases a with _|b
  · simp [step,coeff_point,raw]
  cases i with
  | zero =>
    have hu := norm_ne_zero_iff.mp (show ‖W.z b‖ ≠ 0 by rw [W.unit];norm_num)
    cases n with
    | zero => simp [step,coeff_point,raw,hu]
    | succ n =>
      simp only [step,map_add,map_smul,smul_eq_mul,coeff_point,raw,Nat.choose_zero_right,
        Nat.cast_one,pow_one,zero_add,show ¬n+1+1=1 by omega,ite_false,add_zero]
      rw [pow_succ]
      field_simp
  | succ i =>
    rw [step,map_smul,map_add,coeff_point,coeff_point,smul_eq_mul,scale_raw]

lemma raw_deriv (n i : ℕ) (b : B) :
    -((i:ℂ_[p])*W.raw n (some b,i)+((i+1:ℕ):ℂ_[p])*W.raw n (some b,i+1)) =
      n * W.raw n (some b,i) := by
  cases n with
  | zero => simp [raw]
  | succ n =>
    have he : ((n+i+1).choose (i+1):ℂ_[p]) * ((i:ℂ_[p])+1) =
        ((n+i).choose i:ℂ_[p])*((n:ℂ_[p])+i+1) := by
      rw [mul_comm _ ((n:ℂ_[p])+i+1)]
      exact_mod_cast (Nat.add_one_mul_choose_eq (n+i) i).symm
    rw [raw,raw,Nat.add_assoc n i 1 |>.symm,pow_succ _ (i+1)]
    push_cast
    linear_combination ((-1:ℂ_[p])^(i+1) * (W.z b)⁻¹^(n+1)) * he

lemma deriv (n : ℕ) : (W.coeff n).comp W.H = (n:ℂ_[p]) • W.coeff n := by
  apply by_atoms
  rintro ⟨a,i⟩
  change W.coeff n (W.H (W.point a i)) = n * W.coeff n (W.point a i)
  rw [H_point,coeff_point]
  cases a with
  | none =>
    rw [tangent,map_smul,smul_eq_mul,coeff_point,raw]
    split
    · next h => rw [h]
    simp
  | some b =>
    rw [tangent,map_neg,map_add,map_smul,map_smul,coeff_point,coeff_point,smul_eq_mul,smul_eq_mul,
      raw_deriv]

section
variable {I J : Type} {w : I → PosReal} {v : J → PosReal}

lemma column_le (n : ℕ) (w : I → PosReal) (k : (Option B × ℕ) × I) :
    ‖W.raw n k.1 • atom p w k.2‖ ≤ 1 * (cross W.w w k).1 := by
  rw [norm_smul,atom,WeightedC0.norm_single,norm_one,one_mul,one_mul,cross,PosReal.mul_val]
  have h := W.raw_bound n k.1
  rw [one_mul] at h
  exact mul_le_mul_of_nonneg_right h (w _).2.le

def read (w : I → PosReal) (n : ℕ) : Arrow p (cross W.w w) w :=
  WeightedC0.mkCLM _ _ zero_le_one (W.column_le n w)

lemma read_small (n : ℕ) (x : Sp p (cross W.w w)) : ‖W.read w n x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using
    (W.read w n).le_of_opNorm_le (WeightedC0.norm_mkCLM_le _ _ _ _) x

lemma read_atom (n : ℕ) (a : Option B × ℕ) (i : I) :
    W.read w n (atom p (cross W.w w) (a,i)) = W.raw n a • atom p w i := by
  rw [read,atom,WeightedC0.mkCLM_single,one_smul]

lemma read_point (n : ℕ) (a : Option B × ℕ) (x : Sp p w) :
    W.read w n (pair (atom p W.w a) x) = W.raw n a • x := by
  have h : (W.read w n).comp (right (atom p W.w a)) = W.raw n a • (1:Joint.Endo p w) := by
    apply by_atoms
    intro i
    rw [ContinuousLinearMap.comp_apply,right_apply,pair_atom,read_atom,smul_apply,one_apply_eq_self]
  exact DFunLike.congr_fun h x

def singleMap (x : Sp p w) : ℂ_[p] →L[ℂ_[p]] Sp p w :=
  (1:ℂ_[p] →L[ℂ_[p]] ℂ_[p]).smulRight x

lemma read_pair (n : ℕ) (f : W.Space) (x : Sp p w) :
    W.read w n (pair f x) = W.coeff n f • x := by
  have h : (W.read w n).comp (left x) = (singleMap x).comp (W.coeff n) := by
    apply by_atoms
    rintro ⟨a,i⟩
    rw [ContinuousLinearMap.comp_apply,left_apply,read_point,ContinuousLinearMap.comp_apply]
    change _ = W.coeff n (W.point a i) • x
    rw [coeff_point]
  exact DFunLike.congr_fun h f

lemma same (n : ℕ) (T : Arrow p w v) :
    (W.read v n).comp (kron (1:W.Endo) T) = T.comp (W.read w n) := by
  apply by_pairs
  intro f x
  rw [ContinuousLinearMap.comp_apply,act,one_apply_eq_self,read_pair,
    ContinuousLinearMap.comp_apply,read_pair,map_smul]

lemma start (T : Arrow p w v) :
    (W.read v 0).comp (kron W.shift T) = 0 := by
  apply by_pairs
  intro f x
  have he : W.coeff 0 (W.shift f) = 0 := DFunLike.congr_fun W.origin_shift f
  rw [ContinuousLinearMap.comp_apply,act,read_pair,he,zero_smul,zero_apply]

lemma next (n : ℕ) (T : Arrow p w v) :
    (W.read v (n+1)).comp (kron W.shift T) = T.comp (W.read w n) := by
  apply by_pairs
  intro f x
  have he : W.coeff (n+1) (W.shift f) = W.coeff n f := DFunLike.congr_fun (W.raised n) f
  rw [ContinuousLinearMap.comp_apply,act,read_pair,he,
    ContinuousLinearMap.comp_apply,read_pair,map_smul]

lemma weight_step (n : ℕ) (D : Joint.Endo p w) :
    (W.read w n).comp (joint W.H D) = ((n:ℂ_[p]) • (1:Joint.Endo p w)+D).comp (W.read w n) := by
  apply by_pairs
  intro f x
  have he : W.coeff n (W.H f) = (n:ℂ_[p]) * W.coeff n f := DFunLike.congr_fun (W.deriv n) f
  rw [ContinuousLinearMap.comp_apply,joint_apply,map_add,read_pair,he,read_pair,
    ContinuousLinearMap.comp_apply,read_pair,add_apply,smul_apply,one_apply_eq_self,
    map_smul,smul_smul]
end
end Window
end GammaProg.Poles
end
end

/- Resolve -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Poles
variable {p Q M a i j n : ℕ} [Fact p.Prime] {B : Type}
open GammaProg.Joint
namespace Window
variable (W : Window p B)

def Separated := ∀ b d, b ≠ d → ‖W.z b - W.z d‖ = 1

def undo (d : B) : Option B → ℕ → W.Space
  | none,0 => (W.z d)⁻¹ • (W.point (some d) 0 - W.point none 0)
  | none,i+1 => W.point none i + W.z d • undo d none i
  | some b,0 =>
      if b = d then (W.z d)⁻¹ • W.point (some d) 1
      else (W.z b-W.z d)⁻¹ • (W.point (some b) 0 - W.point (some d) 0)
  | some b,i+1 =>
      if b = d then (W.z d)⁻¹ • W.point (some d) (i+2)
      else (W.z b-W.z d)⁻¹ • (W.point (some b) (i+1) - W.z b • undo d (some b) i)

lemma undo_same (d : B) (i : ℕ) :
    W.undo d (some d) i = (W.z d)⁻¹ • W.point (some d) (i+1) := by
  cases i <;> simp [undo]

lemma separated_unit (h : W.Separated) {b d : B} (he : b ≠ d) : W.z b - W.z d ≠ 0 :=
  norm_ne_zero_iff.mp ((h b d he).trans_ne one_ne_zero)

lemma tag_ne (b : B) : W.z b ≠ 0 := norm_ne_zero_iff.mp ((W.unit b).trans_ne one_ne_zero)

lemma close (h : W.Separated) (d : B) (k : Option B × ℕ) :
    ‖W.undo d k.1 k.2‖ ≤ W.r * (W.w k).1 := by
  rcases k with ⟨a,i⟩
  change ‖W.undo d a i‖ ≤ W.r * W.r^i
  rw [← pow_succ']
  cases a with
  | none =>
    induction i with
    | zero =>
      rw [undo,norm_smul,norm_inv,W.unit,inv_one,one_mul,sub_eq_add_neg]
      refine (WeightedC0.norm_add_le_max _ _).trans ?_
      rw [norm_neg,point_norm,point_norm,pow_zero,max_self,pow_one]
      exact W.large.le
    | succ i ih =>
      rw [undo]
      refine (WeightedC0.norm_add_le_max _ _).trans ?_
      rw [point_norm,norm_smul,W.unit,one_mul]
      exact max_le (pow_le_pow_right₀ W.large.le (by omega))
        (ih.trans (pow_le_pow_right₀ W.large.le (by omega)))
  | some b =>
    by_cases he : b=d
    · rw [he,undo_same,norm_smul,norm_inv,W.unit,inv_one,one_mul,point_norm]
    induction i with
    | zero =>
      rw [undo,ite_eq_right he,norm_smul,norm_inv,h b d he,inv_one,one_mul,sub_eq_add_neg]
      refine (WeightedC0.norm_add_le_max _ _).trans ?_
      rw [norm_neg,point_norm,point_norm,pow_zero,max_self,pow_one]
      exact W.large.le
    | succ i ih =>
      rw [undo,ite_eq_right he,norm_smul,norm_inv,h b d he,inv_one,one_mul,sub_eq_add_neg]
      refine (WeightedC0.norm_add_le_max _ _).trans ?_
      rw [norm_neg,point_norm,norm_smul,W.unit,one_mul]
      exact (max_le le_rfl ih).trans (pow_le_pow_right₀ W.large.le (by omega))

def resolve (h : W.Separated) (d : B) : W.Endo :=
  WeightedC0.mkCLM _ W.r W.pos.le (W.close h d)

lemma resolve_bound (h : W.Separated) (d : B) : ‖W.resolve h d‖ ≤ W.r :=
  WeightedC0.norm_mkCLM_le _ _ _ _

lemma resolve_point (h : W.Separated) (d : B) (a : Option B) (i : ℕ) :
    W.resolve h d (W.point a i) = W.undo d a i := by
  rw [resolve,point,WeightedC0.mkCLM_single,one_smul]

def difOp (u : ℂ_[p]) : W.Endo := W.shift - u • 1

lemma dif_apply (u : ℂ_[p]) (x : W.Space) : W.difOp u x = W.shift x - u • x := by
  rw [difOp,sub_apply,smul_apply,one_apply_eq_self]

lemma dif_same (d : B) (i : ℕ) :
    W.difOp (W.z d) (W.point (some d) (i+1)) = W.z d • W.point (some d) i := by
  rw [dif_apply,shift_point,step,smul_add,add_sub_cancel_left]

lemma undo_right (h : W.Separated) (d : B) (a : Option B) (i : ℕ) :
    W.difOp (W.z d) (W.undo d a i) = W.point a i := by
  cases a with
  | none =>
    induction i with
    | zero =>
      rw [undo,map_smul,map_sub,dif_apply,dif_apply,shift_point,shift_point,step,step]
      apply (inv_smul_eq_iff₀ (W.tag_ne d)).mpr
      abel
    | succ i ih =>
      rw [undo,map_add,map_smul,ih,dif_apply,shift_point,step,sub_add_cancel]
  | some b =>
    by_cases he : b=d
    · rw [he,undo_same,map_smul,dif_same,inv_smul_smul₀ (W.tag_ne _)]
    have hn := W.separated_unit h he
    induction i with
    | zero =>
      rw [undo,ite_eq_right he,map_smul,map_sub,dif_apply,dif_apply,shift_point,shift_point,step,step]
      apply (inv_smul_eq_iff₀ hn).mpr
      rw [sub_smul]
      abel
    | succ i ih =>
      rw [undo,ite_eq_right he,map_smul,map_sub,map_smul,ih,dif_apply,shift_point,step]
      apply (inv_smul_eq_iff₀ hn).mpr
      rw [sub_smul,smul_add]
      abel

lemma advance_resolve (h : W.Separated) (d : B) :
    W.resolve h d (W.point none 1) = W.point (some d) 0 := by
  rw [resolve_point,undo,undo,smul_inv_smul₀ (W.tag_ne _)]
  abel

lemma inverse_left (h : W.Separated) (d : B) :
    W.resolve h d * W.difOp (W.z d) = 1 := by
  apply W.check
  rintro (_|b) i
  · rw [mul_apply_eq_comp,dif_apply,shift_point,step,map_sub,map_smul,resolve_point,
      resolve_point,undo,one_apply_eq_self,add_sub_cancel_right]
  by_cases he : b = d
  · subst b
    cases i with
    | zero =>
      rw [mul_apply_eq_comp,dif_apply,shift_point,step,add_sub_cancel_left,
        advance_resolve,one_apply_eq_self]
    | succ i =>
      rw [mul_apply_eq_comp,dif_same,map_smul,resolve_point,undo_same,smul_inv_smul₀ (W.tag_ne _),
        one_apply_eq_self]
  have hn := W.separated_unit h he
  rw [mul_apply_eq_comp,dif_apply,map_sub,map_smul,shift_point,one_apply_eq_self]
  cases i with
  | zero =>
    rw [step,map_add,map_smul,advance_resolve,add_sub_right_comm,
      ← sub_smul,resolve_point,undo,ite_eq_right he,smul_inv_smul₀ hn,sub_add_cancel]
  | succ i =>
    rw [step,map_smul,map_add,smul_add,add_sub_right_comm,← sub_smul,
      resolve_point,resolve_point,undo,ite_eq_right he,smul_inv_smul₀ hn,sub_add_cancel]

lemma inverse_right (h : W.Separated) (d : B) :
    W.difOp (W.z d) * W.resolve h d = 1 := by
  apply W.check
  intro b i
  rw [mul_apply_eq_comp,resolve_point,undo_right W h,one_apply_eq_self]

lemma dif_unit (h : W.Separated) (d : B) : IsUnit (W.difOp (W.z d)) :=
  ⟨⟨_,W.resolve h d,W.inverse_right h d,W.inverse_left h d⟩,rfl⟩

lemma shift_bound : ‖W.shift‖ ≤ W.r := WeightedC0.norm_mkCLM_le _ _ _ _

lemma shift_lower (h : W.Separated) (d : B) (x : W.Space) :
    ‖x‖ ≤ W.r * ‖W.difOp (W.z d) x‖ := by
  have he := (W.resolve h d).le_of_opNorm_le (W.resolve_bound h d) (W.difOp (W.z d) x)
  rwa [← mul_apply_eq_comp,inverse_left,one_apply_eq_self] at he

def Fits (a : ℂ_[p]) := ‖a‖ * W.r < 1 ∨ ∃ d : B, ‖a‖ = 1 ∧ ‖1-a*W.z d‖ * W.r < 1

def BoundedInv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    (U : E →L[ℂ_[p]] E) (C : ℝ) :=
  ∃ V : E →L[ℂ_[p]] E, ‖V‖ ≤ C ∧ V*U = 1 ∧ U*V = 1

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E] [CompleteSpace E]
  [IsUltrametricDist E] {U V : E →L[ℂ_[p]] E} {c d : ℝ}

lemma BoundedInv.near (h : ‖U‖ < 1) : BoundedInv (1+U) 1 := by
  obtain ⟨S,hS,_,_,hn⟩ := neumann_isUnit_ultra U h (IsUltrametricDist.norm_add_le_max)
  refine ⟨S.symm.toContinuousLinearMap,hn,?_,?_⟩
  · change _ * (ContinuousLinearMap.id ℂ_[p] E + U) = _
    rw [← hS]
    exact ContinuousLinearMap.ext S.symm_apply_apply
  change (ContinuousLinearMap.id ℂ_[p] E + U) * _ = _
  rw [← hS]
  exact ContinuousLinearMap.ext S.apply_symm_apply

omit [CompleteSpace E] [IsUltrametricDist E] in
lemma BoundedInv.prod (h : BoundedInv U c) (k : BoundedInv V d) : BoundedInv (U*V) (c*d) := by
  obtain ⟨A,ha,h₁,h₂⟩ := h
  obtain ⟨B,hb,h₃,h₄⟩ := k
  refine ⟨B*A,?_,?_,?_⟩
  · rw [mul_comm c];exact (norm_mul_le _ _).trans
      (mul_le_mul hb ha (norm_nonneg _) ((norm_nonneg _).trans hb))
  · rw [mul_assoc,← mul_assoc A,h₁,one_mul,h₃]
  rw [mul_assoc,← mul_assoc V,h₄,one_mul,h₂]

lemma BoundedInv.change (h : BoundedInv U c) (hv : ‖V‖ * c < 1) : BoundedInv (U+V) c := by
  obtain ⟨A,ha,h₁,h₂⟩ := h
  have hk : ‖V*A‖ < 1 := (norm_mul_le _ _).trans_lt
    ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans_lt hv)
  have he : BoundedInv U c := ⟨A,ha,h₁,h₂⟩
  have hh := (BoundedInv.near hk).prod he
  rwa [add_mul,one_mul,mul_assoc,h₁,mul_one,one_mul] at hh
end

lemma fit_bound (a : ℂ_[p]) (h : W.Fits a) : ‖a‖ ≤ 1 := by
  rcases h with h|⟨_,ha,_⟩
  · exact (le_mul_of_one_le_right (norm_nonneg _) W.large.le).trans h.le
  exact ha.le

lemma rescale (h : W.Separated) (d : B) (a : ℂ_[p]) (ha : ‖a‖ = 1) :
    BoundedInv (a • W.difOp (W.z d)) W.r := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  refine ⟨a⁻¹ • W.resolve h d,?_,?_,?_⟩
  · rw [norm_smul,norm_inv,ha,inv_one,one_mul];exact W.resolve_bound h d
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel₀ hn,one_smul,inverse_left]
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hn,one_smul,inverse_right]

lemma invert (h : W.Separated) {a : ℂ_[p]} (ha : W.Fits a) :
    BoundedInv (1 - a • W.shift) W.r := by
  rcases ha with ha | ⟨b,hu,hb⟩
  · have he : ‖-(a • W.shift)‖ < 1 := by
      rw [norm_neg,norm_smul]
      exact (mul_le_mul_of_nonneg_left W.shift_bound (norm_nonneg _)).trans_lt ha
    obtain ⟨V,hV,h₁,h₂⟩ := BoundedInv.near he
    rw [sub_eq_add_neg]
    exact ⟨V,hV.trans W.large.le,h₁,h₂⟩
  have he : ‖(1-a*W.z b) • (1:W.Endo)‖ * W.r < 1 := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
      ContinuousLinearMap.norm_id_le) W.pos.le).trans_lt hb
  have hh := (W.rescale h b (-a) (by rw [norm_neg,hu])).change he
  have eq : -a • W.difOp (W.z b) + (1-a*W.z b) • (1:W.Endo) = 1-a • W.shift := by
    rw [difOp]
    module
  rwa [eq] at hh
end Window
end GammaProg.Poles
end
end

/- Roll -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Roll
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}
open GammaProg.Joint GammaProg.Poles GammaProg.Poles.Window

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [IsUltrametricDist V]

abbrev Op (p : ℕ) [Fact p.Prime] (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] :=
  V →L[ℂ_[p]] V

def vanish (A : Op p V) : List ℂ_[p] → Op p V
  | [] => 1
  | a::l => vanish A l * (A - a • 1)

variable {A T U : Op p V} {r : ℝ}

lemma shifted_short (hA : ‖A‖ ≤ 1) {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) :
    ‖A - a • 1‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  refine (Mahler.op_ultra _ _).trans (max_le hA ?_)
  rw [norm_neg,norm_smul]
  exact one_bound ha (norm_nonneg _) ContinuousLinearMap.norm_id_le

lemma next_norm (hA : ‖A‖ ≤ 1) {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) (hr : 1 ≤ r)
    (hT : ‖T‖ ≤ r) (hU : ‖U‖ ≤ r) {Y : Op p V} (n : ℕ) (hY : ‖Y‖ ≤ r^(2*n)) :
    ‖U*(1+T*Y*(A-a • 1))‖ ≤ r^(2*(n+1)) := by
  have hr₀ := zero_le_one.trans hr
  rw [Nat.mul_succ,add_comm _ 2,pow_add,pow_two,mul_assoc r r]
  apply (norm_mul_le _ _).trans
  refine mul_le_mul hU ((Mahler.op_ultra _ _).trans (max_le ?_ ?_)) (norm_nonneg _) hr₀
  · exact ContinuousLinearMap.norm_id_le.trans (one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hr))
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (shifted_short hA ha)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul hT hY (norm_nonneg _) hr₀)

lemma reverse_commute {R S X : Op p V} (he : Commute R X) (hl : S*R=1) (hr : R*S=1) :
    Commute S X := by
  show S*X=X*S
  calc
    S*X = S*X*(R*S) := by rw [hr,mul_one]
    _ = X*S := by rw [← mul_assoc,mul_assoc S,← he.eq,← mul_assoc S,hl,one_mul]

lemma comm {a : ℂ_[p]} (h : Commute T A) (hl : U*(1-a • T) = 1) (hr : (1-a • T)*U = 1) :
    Commute (1-T*A) U := by
  apply Commute.symm
  refine reverse_commute ?_ hl hr
  have hc : Commute T (1-T*A) := (Commute.one_right _).sub_right ((Commute.refl _).mul_right h)
  exact (Commute.one_left _).sub_left (hc.smul_left a)

lemma resolve_recurrence (h : Commute T A) (a : ℂ_[p]) (hl : U*(1-a • T) = 1)
    (hr : (1-a • T)*U = 1) {Y : Op p V} (hc : Commute (1-T*A) Y) :
    Commute (1-T*A) (U*(1+T*Y*(A-a • 1))) := by
  have ht : Commute (1-T*A) T := (Commute.one_left _).sub_left ((Commute.refl _).mul_left h.symm)
  have ha : Commute (1-T*A) A := (Commute.one_left _).sub_left (h.mul_left (Commute.refl _))
  exact (comm h hl hr).mul_right ((Commute.one_right _).add_right
    ((ht.mul_right hc).mul_right (ha.sub_right ((Commute.one_right _).smul_right a))))

lemma recursion (h : Commute T A) (a : ℂ_[p]) (hl : U*(1-a • T) = 1)
    (hr : (1-a • T)*U = 1) {Y : Op p V} (x : V)
    (hx : (1-T*A) (Y ((A-a • 1) x)) = (A-a • 1) x) :
    (1-T*A) ((U*(1+T*Y*(A-a • 1))) x) = x := by
  have ht : Commute (1-T*A) T := (Commute.one_left _).sub_left ((Commute.refl _).mul_left h.symm)
  rw [← mul_apply_eq_comp,← mul_assoc,(comm h hl hr).eq,mul_assoc,mul_add,mul_one,
    ← mul_assoc,← mul_assoc,ht.eq,mul_assoc T,mul_apply_eq_comp,add_apply,
    mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,hx]
  have hh : (1-T*A) x + T ((A-a • 1) x) = (1-a • T) x := by
    simp only [sub_apply,smul_apply,one_apply_eq_self,mul_apply_eq_comp,map_sub,map_smul]
    abel
  rw [hh,← mul_apply_eq_comp,hl,one_apply_eq_self]

theorem inverse_on (h : Commute T A) (hr : 1 ≤ r) (hT : ‖T‖ ≤ r) (hA : ‖A‖ ≤ 1)
    (l : List ℂ_[p]) (hl : ∀ a ∈ l, ‖a‖ ≤ 1 ∧ BoundedInv (1-a • T) r) :
    ∃ Y : Op p V, ‖Y‖ ≤ r^(2*l.length) ∧ Commute (1-T*A) Y ∧
      ∀ x, vanish A l x = 0 → (1-T*A) (Y x) = x := by
  induction l with
  | nil =>
    refine ⟨0,by simp,Commute.zero_right _,fun x hx => ?_⟩
    rw [vanish,one_apply_eq_self] at hx
    rw [hx,map_zero,map_zero]
  | cons a l ih =>
    obtain ⟨ha,U,hU,h1,h2⟩ := hl a (by simp)
    obtain ⟨Y,hY,hc,hy⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    refine ⟨_,next_norm hA ha hr hT hU _ hY,resolve_recurrence h a h1 h2 hc,fun x hx => ?_⟩
    rw [vanish,mul_apply_eq_comp] at hx
    exact recursion h a h1 h2 _ (hy _ hx)

open Polynomial Module
variable {L : Type} [AddCommGroup L] [Module ℂ_[p] L]

def splitPoly (l : List ℂ_[p]) : ℂ_[p][X] :=
  ((l:Multiset ℂ_[p]).map (fun a => X-C a)).prod

lemma split_apply (B : Module.End ℂ_[p] L) (f : L →ₗ[ℂ_[p]] V)
    (h : ∀ x, A (f x) = f (B x)) (l : List ℂ_[p]) (x : L) :
    vanish A l (f x) = f (aeval B (splitPoly l) x) := by
  induction l generalizing x with
  | nil => simp [vanish,splitPoly]
  | cons a l ih =>
    have he : splitPoly (a::l) = splitPoly l * (X-C a) := by
      simp [splitPoly,mul_comm]
    rw [he,map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,vanish,
      mul_apply_eq_comp,sub_apply,smul_apply,one_apply_eq_self,h,← map_smul,← map_sub,ih]
    rfl

lemma kill (hA : ‖A‖ ≤ 1) (hf : FiniteDimensional ℂ_[p] A.toLinearMap.range) :
    ∃ l : List ℂ_[p], (∀ a ∈ l, ‖a‖ ≤ 1) ∧ vanish A l = 0 := by
  let B := A.toLinearMap.rangeRestrict.comp (LinearMap.range A.toLinearMap).subtype
  let f := A.toLinearMap.range.subtype
  have h (x : A.toLinearMap.range) : A (f x) = f (B x) := rfl
  let l := B.charpoly.roots.toList
  have he : splitPoly l = B.charpoly := by
    rw [splitPoly,Multiset.coe_toList]
    exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic B)).symm
  refine ⟨0::l,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|hm
    · simp
    have hr : a ∈ B.charpoly.roots := Multiset.mem_toList.mp hm
    have hm' := (Module.End.hasEigenvalue_iff_isRoot_charpoly B a).mpr
      ((mem_roots (LinearMap.charpoly_monic B).ne_zero).mp hr)
    obtain ⟨x,hx,hne⟩ := hm'.exists_hasEigenvector
    have hx' : A (f x) = a • f x := by rw [h,Module.End.mem_eigenspace_iff.mp hx,map_smul]
    have hn : f x ≠ 0 := fun he => hne (Subtype.ext he)
    have hb := A.le_of_opNorm_le hA (f x)
    rw [hx',norm_smul] at hb
    exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hn)
  apply ContinuousLinearMap.ext
  intro v
  rw [vanish,zero_smul,sub_zero,mul_apply_eq_comp]
  have ht := split_apply B f h l (A.toLinearMap.rangeRestrict v)
  rw [he,LinearMap.aeval_self_charpoly,LinearMap.zero_apply,map_zero] at ht
  exact ht

variable {B : Type} (W : Window p B)

lemma knorm (U : Joint.Endo p w) :
    ‖kron (1:W.Endo) U‖ ≤ ‖U‖ :=
  (Joint.bound _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le)

lemma wnorm (w : I → PosReal) (U : W.Endo) :
    ‖kron U (1:Joint.Endo p w)‖ ≤ ‖U‖ :=
  (Joint.bound _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

lemma kn_sub (U : W.Endo) (a : ℂ_[p]) (w : I → PosReal) :
    kron (1 - a • U) (1:Joint.Endo p w) = 1 - a • kron U (1:Joint.Endo p w) := by
  apply Joint.by_pairs
  intro x y
  rw [act,sub_apply,smul_apply,one_apply_eq_self,one_apply_eq_self,sub_apply,smul_apply,
    one_apply_eq_self,act,one_apply_eq_self,← left_apply,map_sub,map_smul,left_apply,left_apply]

lemma kn_diff (U : Joint.Endo p w) (a : ℂ_[p]) :
    kron (1:W.Endo) (U - a • 1) = kron (1:W.Endo) U - a • 1 := by
  apply Joint.by_pairs
  intro x y
  simp only [act,sub_apply,smul_apply,one_apply_eq_self]
  rw [← right_apply,map_sub,map_smul,right_apply,right_apply]

lemma vanish_kn (U : Joint.Endo p w) (l : List ℂ_[p]) :
    vanish (kron (1:W.Endo) U) l = kron (1:W.Endo) (vanish U l) := by
  induction l with
  | nil => rw [vanish,vanish,Joint.one]
  | cons a l ih =>
    rw [vanish,ih,← kn_diff,Joint.mul,one_mul,vanish]

lemma fit_kron (w : I → PosReal) (h : W.Separated) {a : ℂ_[p]} (ha : W.Fits a) :
    BoundedInv (1 - a • kron W.shift (1:Joint.Endo p w)) W.r := by
  obtain ⟨V,hv,h₁,h₂⟩ := W.invert h ha
  rw [← kn_sub]
  refine ⟨kron V 1,(wnorm _ _ _).trans hv,?_,?_⟩
  · rw [Joint.mul,h₁,mul_one,Joint.one]
  rw [Joint.mul,h₂,mul_one,Joint.one]

theorem resolvent {U : Joint.Endo p w} (hU : ‖U‖ ≤ 1)
    {l : List ℂ_[p]} (he : vanish U l = 0)
    (h : W.Separated) (hf : ∀ a ∈ l, W.Fits a) :
    BoundedInv (1 - kron W.shift U) (W.r^(2*l.length)) := by
  let T := kron W.shift (1:Joint.Endo p w)
  let Y := kron (1:W.Endo) U
  have hc : Commute T Y := by
    change kron _ _ * kron _ _ = kron _ _ * kron _ _
    rw [Joint.mul,Joint.mul,mul_one,one_mul,mul_one,one_mul]
  have hn : ‖T‖ ≤ W.r := (wnorm _ _ _).trans W.shift_bound
  have hm : ‖Y‖ ≤ 1 := (knorm W _).trans hU
  have hz : vanish Y l = 0 := by
    rw [show Y = kron (1:W.Endo) U from rfl,vanish_kn,he]
    apply by_pairs
    intro x y
    rw [act,zero_apply,zero_apply,← right_apply,map_zero]
  obtain ⟨X,hX,hc',hx⟩ := inverse_on hc W.large.le hn hm l (fun a ha =>
    ⟨W.fit_bound a (hf _ ha),fit_kron W w h (hf _ ha)⟩)
  have hh : T*Y = kron W.shift U := by unfold T Y;rw [Joint.mul,mul_one,one_mul]
  have ht : (1-T*Y)*X = 1 :=
    ContinuousLinearMap.ext fun x => hx x (by rw [hz,zero_apply])
  rw [← hh]
  exact ⟨X,hX,hc'.eq.symm.trans ht,ht⟩
end GammaProg.Roll
end
end

/- Tags -/
section
noncomputable section
open Finset GammaDwork GammaProg.RH Filter Polynomial
open scoped Classical Topology
namespace GammaProg.Affinoid
variable {p : ℕ} [Fact p.Prime]

lemma compact {K : Type} [NormedField K] [ProperSpace K] (x : K) (hx : ‖x‖ ≤ 1) :
    ∃ i j : ℕ, i < j ∧ ‖x^i - x^j‖ < 1 := by
  have hm (i : ℕ) : x^i ∈ Metric.closedBall (0:K) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  obtain ⟨a,_,φ,hφ,h⟩ := (isCompact_closedBall (0:K) 1).tendsto_subseq hm
  have ht := h.sub (h.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at ht
  obtain ⟨i,hi⟩ := (ht.norm.eventually
    (gt_mem_nhds (show ‖(0:K)‖ < 1 by rw [norm_zero];norm_num))).exists
  exact ⟨φ i,φ (i+1),hφ (Nat.lt_succ_self _),hi⟩

lemma approximate (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ∃ y : PadicAlgCl p, ‖y‖ ≤ 1 ∧ ‖x - (y:ℂ_[p])‖ < 1 := by
  obtain ⟨y,hy⟩ := (UniformSpace.Completion.denseRange_coe (α:=PadicAlgCl p)).exists_dist_lt x
    (show (0:ℝ) < 1 by norm_num)
  change dist x (y:ℂ_[p]) < 1 at hy
  rw [dist_eq_norm] at hy
  refine ⟨y,?_,hy⟩
  rw [← PadicComplex.norm_extends]
  have hu := norm_sub_le_max_padicComplex x (x - (y:ℂ_[p]))
  rw [sub_sub_cancel] at hu
  exact hu.trans (max_le hx hy.le)

lemma recurs (x : padicValSubring p) :
    ∃ i j : ℕ, i < j ∧ (padicRed p x)^i = (padicRed p x)^j := by
  obtain ⟨y,hy,hh⟩ := approximate (x:ℂ_[p]) x.property
  let S := IntermediateField.adjoin ℚ_[p] ({y}:Set (PadicAlgCl p))
  have hf : FiniteDimensional ℚ_[p] S :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  let _ := FiniteDimensional.proper ℚ_[p] S
  let z : S := ⟨y,IntermediateField.subset_adjoin _ _ (Set.mem_singleton y)⟩
  obtain ⟨i,j,hij,hz⟩ := compact z hy
  let v : padicValSubring p := ⟨(y:ℂ_[p]),by
    change ‖(y:ℂ_[p])‖ ≤ 1
    rwa [PadicComplex.norm_extends]⟩
  refine ⟨i,j,hij,?_⟩
  rw [(padicRed_eq_iff p x v).mpr hh,← map_pow,← map_pow,padicRed_eq_iff]
  change ‖((y:ℂ_[p])^i) - ((y:ℂ_[p])^j)‖ < 1
  rw [PadicComplex.coe_eq,← map_pow,← map_pow,← map_sub,← PadicComplex.coe_eq,PadicComplex.norm_extends]
  exact hz

lemma residue (x : padicValSubring p) :
    ∃ y : Bar p, padicResidueLift p y = padicRed p x := by
  obtain ⟨i,j,hi,hx⟩ := recurs x
  let P : (Bar p)[X] := X^i - X^j
  have hn : P ≠ 0 := sub_ne_zero.mpr (fun he => by
    have h := congrArg Polynomial.natDegree he
    rw [natDegree_X_pow,natDegree_X_pow] at h
    exact hi.ne h)
  have hm : padicRed p x ∈ (P.map (padicResidueLift p)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hn),IsRoot.def]
    simp only [P,Polynomial.map_sub,Polynomial.map_pow,map_X,eval_sub,eval_pow,eval_X,hx,sub_self]
  rw [(IsAlgClosed.splits P).roots_map,Multiset.mem_map] at hm
  obtain ⟨y,_,he⟩ := hm
  exact ⟨y,he⟩

lemma pick (x : ℂ_[p]) (hx : ‖x‖ = 1) :
    ∃ b : Bar p, b ≠ 0 ∧ ‖1-x*teichLift p b‖ < 1 := by
  let u : padicValSubring p := ⟨x⁻¹,by change ‖x⁻¹‖ ≤ 1; rw [norm_inv,hx,inv_one]⟩
  obtain ⟨b,hb⟩ := residue u
  have hc : ‖x⁻¹-teichLift p b‖ < 1 := (padicRed_eq_iff p u
    ⟨teichLift p b,norm_teichLift_le_one b⟩).mp ((padicRed_teichLift b).trans hb).symm
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have he : ‖1-x*teichLift p b‖ < 1 := by
    rw [← mul_inv_cancel₀ hn,← mul_sub,norm_mul,hx,one_mul]
    exact hc
  refine ⟨b,fun h => ?_,he⟩
  rw [h,teichLift_zero,mul_zero,sub_zero,norm_one] at he
  exact lt_irrefl _ he

lemma split (s : Finset ℂ_[p]) :
    ∃ t : Finset (Bar p), 0 ∉ t ∧ 1 ∈ t ∧
      ∀ x ∈ s, ‖x‖ = 1 → ∃ b ∈ t, ‖1-x*teichLift p b‖ < 1 := by
  let u := s.filter fun x => ‖x‖=1
  choose f hf hg using fun b : u => pick b.val (mem_filter.mp b.property).2
  refine ⟨insert 1 (univ.image f),?_,mem_insert_self _ _,fun x hx hn => ?_⟩
  · simp only [mem_insert,mem_image]
    rintro (he|⟨b,_,he⟩)
    · exact zero_ne_one he
    exact hf b he
  let b : u := ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
  exact ⟨f b,mem_insert_of_mem (mem_image_of_mem f (mem_univ _)),hg b⟩

lemma repeated {D : ℕ} {x : Bar p} (hx : x^(p^D)=x) (j : ℕ) :
    x^(p^(D*j))=x := by
  induction j with
  | zero => rw [mul_zero,pow_zero,pow_one]
  | succ j ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,hx]

lemma common (s : Finset (Bar p)) : ∃ D : ℕ, 0 < D ∧ ∀ b ∈ s, b^(p^D) = b := by
  choose m hm he using fun b : s => exists_pow_eq_self_algClosure b.val
  let d := ∏ b, m b
  refine ⟨d,Finset.prod_pos (fun b _ => hm b),fun b hb => ?_⟩
  let i : s := ⟨b,hb⟩
  obtain ⟨j,hj⟩ := (dvd_prod_of_mem m (mem_univ i) : m i ∣ d)
  rw [show d = m i*j from hj]
  exact repeated (he i) j

lemma gap (a b : Bar p) (h : a ≠ b) :
    ‖teichLift p a-teichLift p b‖ = 1 := by
  refine le_antisymm ((norm_sub_le_max_padicComplex _ _).trans
    (max_le (norm_teichLift_le_one _) (norm_teichLift_le_one _))) (le_of_not_gt fun he => h ?_)
  have hr := (padicRed_eq_iff p ⟨teichLift p a,norm_teichLift_le_one a⟩
    ⟨teichLift p b,norm_teichLift_le_one b⟩).mpr he
  rw [padicRed_teichLift,padicRed_teichLift] at hr
  exact padicResidueLift_injective p hr

open Poles

def ringWindow (t : Finset (Bar p)) (h : 0 ∉ t) (r : ℝ) (hr : 1 < r) : Window p t where
  r := r
  large := hr
  z b := teichLift p b.val
  unit b := norm_teichLift_eq_one (fun he => h (he ▸ b.property))

lemma separated (t : Finset (Bar p)) (h : 0 ∉ t) (r : ℝ) (hr : 1 < r) :
    (ringWindow t h r hr).Separated := fun a b he => gap a.val b.val (fun h => he (Subtype.ext h))

lemma near {c : ℝ} (h : c < 1) : ∀ᶠ r : ℝ in 𝓝 1, c*r < 1 := by
  have ht : Tendsto (fun r : ℝ => c*r) (𝓝 1) (𝓝 (c*1)) :=
    tendsto_const_nhds.mul tendsto_id
  exact ht.eventually (gt_mem_nhds (by rwa [mul_one]))

lemma select (s : Finset ℂ_[p]) (hs : ∀ x ∈ s, ‖x‖ ≤ 1) :
    ∃ (t : Finset (Bar p)) (ht : 0 ∉ t) (D : ℕ), 0 < D ∧ 1 ∈ t ∧
      (∀ b ∈ t, b^(p^D)=b) ∧
      ∀ᶠ r : ℝ in 𝓝 1, ∀ hr : 1 < r, ∀ x ∈ s, (ringWindow t ht r hr).Fits x := by
  obtain ⟨t,h0,h1,hb⟩ := split s
  obtain ⟨D,hD,hd⟩ := common t
  refine ⟨t,h0,D,hD,h1,hd,?_⟩
  have he (x : s) : ∀ᶠ r : ℝ in 𝓝 1, ∀ hr : 1 < r, (ringWindow t h0 r hr).Fits x := by
    rcases (hs x.val x.property).eq_or_lt with he|he
    · obtain ⟨b,hm,hh⟩ := hb x.val x.property he
      filter_upwards [near hh] with r hr using fun _ => Or.inr ⟨⟨b,hm⟩,he,hr⟩
    filter_upwards [near he] with r hr using fun _ => Or.inl hr
  filter_upwards [eventually_all.mpr he] with r hr using fun h x hx => hr ⟨x,hx⟩ h

lemma size {t : Finset (Bar p)} {ht : 0 ∉ t} {D j : ℕ} (hD : 0 < D) (hj : 0 < j)
    (hd : ∀ b ∈ t, b^(p^D) = b) {r : ℝ} (hr : 1 < r) (hr' : r ≤ p) :
    (ringWindow t ht r hr).Size (p^(D*j)) := by
  have hn := Nat.mul_pos hD hj
  refine ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne',?_,?_⟩
  · rw [Mahler.norm_q,← div_eq_inv_mul,div_le_one (by exact_mod_cast pow_pos (Fact.out : p.Prime).pos (D*j))]
    refine hr'.trans (Nat.cast_le.mpr ?_)
    exact Nat.le_self_pow hn.ne' p
  exact fun b => teichLift_pow_eq_self hn (repeated (hd b.val b.property) j)

open Joint Poles.Window

theorem simultaneous {I D : Type} [Fintype D] {w : I → PosReal} (A : D → Joint.Endo p w)
    (hu : ∀ i, ‖A i‖ ≤ 1) (hf : ∀ i, FiniteDimensional ℂ_[p] (A i).toLinearMap.range) :
    ∃ (t : Finset (Bar p)) (ht : 0 ∉ t) (b : ℕ), 0 < b ∧ 1 ∈ t ∧
      (∀ x ∈ t, x^(p^b)=x) ∧
      ∀ᶠ r : ℝ in 𝓝 1, ∀ hr : 1 < r, ∀ i,
        BoundedInv (1 - kron (ringWindow t ht r hr).shift (A i)) 2 := by
  choose l hn he using fun i => Roll.kill (hu i) (hf i)
  let s := univ.biUnion (fun i => (l i).toFinset)
  have h (x) (hx : x ∈ s) : ‖x‖ ≤ 1 := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact hn i x (List.mem_toFinset.mp hi)
  obtain ⟨t,ht,b,hb,h1,hx,hg⟩ := select s h
  refine ⟨t,ht,b,hb,h1,hx,?_⟩
  have hp (i) : ∀ᶠ r : ℝ in 𝓝 1, r^(2*(l i).length) < 2 :=
    ((continuousAt_id.pow (2*(l i).length)).tendsto).eventually (gt_mem_nhds (by simp))
  filter_upwards [hg,eventually_all.mpr hp] with r hr hq
  intro hl i
  obtain ⟨V,hv,hl',hr'⟩ := Roll.resolvent (ringWindow t ht r hl) (hu i) (he i)
    (separated _ _ _ _) (fun a ha => hr hl a (mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr ha⟩))
  exact ⟨V,hv.trans (hq i).le,hl',hr'⟩
end GammaProg.Affinoid
end
end

end
