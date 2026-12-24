import Conjectures.Goldbach.DswStepGammaProgression.LiftPositive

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
