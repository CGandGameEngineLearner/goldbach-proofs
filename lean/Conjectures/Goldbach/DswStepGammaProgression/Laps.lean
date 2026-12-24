import Conjectures.Goldbach.DswStepGammaProgression.Flow

/- Interpolate -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block



namespace Interpolate
open Polynomial Word
variable {A : Type} [Fintype A]

def realize (u : ℕ → ℂ_[p]) : Polynomial ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p] :=
  Polynomial.lsum fun n => (LinearMap.id : ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p]).smulRight (u n)

lemma realize_single (u : ℕ → ℂ_[p]) (n : ℕ) (c : ℂ_[p]) :
    realize u (monomial n c) = c * u n := by
  change (monomial n c).sum (fun i a => a * u i) = _
  rw [Polynomial.sum_monomial_index c (fun i a => a * u i) (zero_mul _)]

def plan (e : A → ℕ) (f : A → ℂ_[p]) := ∑ i, monomial (e i) (f i)

lemma realize_plan (u : ℕ → ℂ_[p]) (e : A → ℕ) (f : A → ℂ_[p]) :
    realize u (plan e f) = ∑ i, u (e i) * f i := by
  simp only [plan,map_sum,realize_single,mul_comm]

lemma eval_plan (x : ℂ_[p]) (e : A → ℕ) (f : A → ℂ_[p]) :
    eval x (plan e f) = ∑ i, x ^ (e i) * f i := by
  simp only [plan,Polynomial.eval_finsetSum,eval_monomial,mul_comm]

lemma continue_on (u : ℕ → ℂ_[p]) (e : A → ℕ) (a b c d : A → ℂ_[p])
    (h : ∀ x : Bar p,
      (∑ i, teichLift p x ^ e i * a i) - ∑ i, teichLift p x ^ (e i+1) * b i =
      (∑ i, teichLift p x ^ e i * c i) - ∑ i, teichLift p x ^ (e i+Q) * d i) :
      (∑ i, u (e i) * a i) - ∑ i, u (e i+1) * b i =
      (∑ i, u (e i) * c i) - ∑ i, u (e i+Q) * d i := by
  have he : plan e a - plan (fun i => e i+1) b =
      plan e c - plan (fun i => e i+Q) d := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (teichLift_injective (p:=p))).mono
    rintro _ ⟨x,rfl⟩
    simp only [Set.mem_setOf_eq,eval_sub,eval_plan]
    exact h x
  simpa only [map_sub,realize_plan] using congrArg (realize u) he

lemma entry_minus (U V : Endo p w) (i j : I) :
    matrixEntry (U-V) i j = matrixEntry U i j - matrixEntry V i j := rfl

lemma entry_sum (U : A → Endo p w) (i j : I) :
    matrixEntry (∑ a, U a) i j = ∑ a, matrixEntry (U a) i j := by
  simp only [matrixEntry,sum_apply,WeightedC0.sum_apply]

lemma entry_scalar (c : ℂ_[p]) (U : Endo p w) (i j : I) :
    matrixEntry (c • U) i j = c * matrixEntry U i j := rfl

variable (F : Family p w A) (D E : Endo p w)

lemma read_eq (i j : I) (x : ℂ_[p]) (h :
    F.atPoint x * (D - x • E) = (D - x^Q • E) * F.atPoint x) :
    (∑ a, x ^ F.ex a * matrixEntry (F.op a * D) i j) -
        ∑ a, x ^ (F.ex a+1) * matrixEntry (F.op a * E) i j =
      (∑ a, x ^ F.ex a * matrixEntry (D * F.op a) i j) -
        ∑ a, x ^ (F.ex a+Q) * matrixEntry (E * F.op a) i j := by
  have he := congrArg (fun T : Endo p w => matrixEntry T i j) h
  simp only [Family.atPoint,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,
    mul_smul_comm,sum_sub_distrib,entry_minus,entry_sum,entry_scalar] at he
  simpa only [pow_succ,pow_add,pow_one,mul_comm,mul_assoc,mul_left_comm] using he

lemma lift (W : Window p B) (T : W.Endo) (ht : W.U Q * W.shift^Q = T * W.U Q)
    (h : ∀ a : Bar p, F.atPoint (teichLift p a) * (D - teichLift p a • E) =
        (D - teichLift p a ^ Q • E) * F.atPoint (teichLift p a)) :
    F.global W Q * vary W D E = (up W D - kron T E) * F.global W Q := by
  have hs (n : ℕ) : W.twist Q n * W.shift = W.twist Q (n+1) := by
    rw [Window.twist,Window.twist,pow_succ,mul_assoc]
  have hv (n : ℕ) : T * W.twist Q n = W.twist Q (n+Q) := by
    rw [Window.twist,Window.twist,← mul_assoc,← ht,mul_assoc,← pow_add,add_comm]
  apply by_entries
  intro i j
  rw [vary,mul_sub,sub_mul]
  simp only [up,lin,Family.global,Finset.sum_mul,Finset.mul_sum,Joint.mul,mul_one,one_mul,
    hs,hv,entry_minus,entry_sum,entry]
  exact continue_on (fun n => matrixEntry (W.twist Q n) i.1 j.1) F.ex _ _ _ _
    (fun a => read_eq F D E i.2 j.2 _ (h a))

lemma plain (W : Window p B) (Q : ℕ)
    (h : ∀ a : Bar p, F.atPoint (teichLift p a) * D = D * F.atPoint (teichLift p a)) :
    F.global W Q * up W D = up W D * F.global W Q := by
  have he (i j : I) (x : Bar p) :
      ∑ a, teichLift p x ^ F.ex a * matrixEntry (F.op a * D) i j =
        ∑ a, teichLift p x ^ F.ex a * matrixEntry (D * F.op a) i j := by
    have hv := congrArg (fun T : Endo p w => matrixEntry T i j) (h x)
    simpa only [Family.atPoint,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,
      mul_smul_comm,entry_sum,entry_scalar] using hv
  apply by_entries
  intro i j
  simp only [up,Family.global,Finset.sum_mul,Finset.mul_sum,Joint.mul,mul_one,one_mul,entry_sum,entry]
  have hl := continue_on (Q:=0) (fun n => matrixEntry (W.twist Q n) i.1 j.1) F.ex
    (fun a => matrixEntry (F.op a * D) i.2 j.2) (fun _ => 0)
    (fun a => matrixEntry (D * F.op a) i.2 j.2) (fun _ => 0)
    (fun x => by simpa using he i.2 j.2 x)
  simpa using hl
end Interpolate
end Interior
end GammaProg
end
end

/- Warp -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Poles.Window
open GammaProg.Joint
variable {p Q M a i j n : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}
variable (W : Window p B)

structure Loop (W : Window p B) (Q : ℕ) where
  big : 1 < Q
  small : ‖(Q:ℂ_[p])‖ * W.r ≤ 1
  f : B → B
  step : ∀ b, W.z (f b) = W.z b ^ Q

lemma shifting (h : 1 < Q) (ha : a ≤ Q) (b : B) (i : ℕ) :
    W.U Q ((W.shift^a) (W.point (some b) i)) =
      W.z b^a • takeJet ℂ_[p] Q a i (W.point (some b)) +
      (if a=Q ∧ i=0 then W.point none 1 else 0) := by
  induction a generalizing i with
  | zero =>
    rw [pow_zero,one_apply_eq_self,U_point,image,pow_zero,one_smul,
      ite_eq_right (by have hb := h;omega),add_zero]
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

namespace Loop
variable {W} (L : W.Loop Q)

def turn : W.Endo :=
  WeightedC0.mkCLM (fun a => W.point (a.1.map L.f) a.2) 1 zero_le_one
    (fun a => by rw [point_norm,one_mul];exact le_rfl)

lemma on_point (b : Option B) (i : ℕ) :
    L.turn (W.point b i) = W.point (b.map L.f) i := by
  rw [point,turn,WeightedC0.mkCLM_single,one_smul]

lemma le_one : ‖L.turn‖ ≤ 1 := WeightedC0.norm_mkCLM_le _ _ _ _

lemma cycle (n : ℕ) (h : ∀ b, (L.f^[n]) b = b) : L.turn^n = 1 := by
  have he (k : ℕ) (b : Option B) (i : ℕ) :
      (L.turn^k) (W.point b i) = W.point (b.map (L.f^[k])) i := by
    induction k with
    | zero => cases b <;> rw [pow_zero,one_apply_eq_self] <;> rfl
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,on_point]
      cases b <;> simp only [Option.map_none,Option.map_some,Function.iterate_succ_apply']
  apply W.check
  rintro (_|b) i <;> simp [he,h]

lemma deriv : L.turn * W.H = W.H * L.turn := by
  apply W.check
  rintro (_|b) i <;> simp only [mul_apply_eq_comp,H_point,on_point,Option.map_some,Option.map_none,
    tangent,map_smul,map_neg,map_add]

lemma together (q : ℕ) : L.turn * W.U q = W.U q * L.turn := by
  apply W.check
  rintro (_|b) i
  · simp only [mul_apply_eq_comp,U_point,on_point,Option.map_none,image]
    split <;> simp [on_point]
  simp only [mul_apply_eq_comp,U_point,on_point,Option.map_some,image,takeJet,map_sum,map_smul]

def send := L.turn * W.U Q

lemma move : L.send * W.shift^Q = W.shift * L.send := by
  apply W.check
  rintro (_|b) i
  · rw [send,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,
      shift_poly,U_point,U_point,image,image,Nat.add_div_right _ (Nat.zero_lt_of_lt L.big)]
    by_cases hi : Q ∣ i
    · rw [ite_eq_left (dvd_add hi (dvd_refl _)),ite_eq_left hi,on_point,on_point]
      exact (W.shift_point none (i/Q)).symm
    rw [ite_eq_right (show ¬Q ∣ i+Q from fun he => hi
      ((Nat.dvd_add_iff_left (dvd_refl Q)).mpr he)),ite_eq_right hi,map_zero,map_zero]
  rw [send,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,
    shifting W L.big le_rfl,U_point,image]
  have he (a : ℕ) : L.turn (takeJet ℂ_[p] Q a i (W.point (some b))) =
      takeJet ℂ_[p] Q a i (W.point (some (L.f b))) := by
    simp only [takeJet,map_sum,map_smul,on_point,Option.map_some]
  rw [map_add,map_smul,he,he,moved,L.step]
  simp only [true_and,eq_self]
  split <;> simp [on_point]

lemma rep (k : ℕ) (hk : 0 < k) (hf : ∀ b, (L.f^[k]) b = b) :
    L.send^k = W.U (Q^k) := by
  have he : Commute L.turn (W.U Q) := L.together Q
  rw [send,he.mul_pow,L.cycle k hf,one_mul,power_U W Q hk]
end Loop
end Window
end Poles
end GammaProg
end
end

/- Laps -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Poles.Window
open GammaProg.Joint
variable {p Q M a i j n : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}
variable (W : Window p B)

namespace Loop
variable {W} (L : W.Loop Q) {A : Type} [Fintype A] (F : Family p w A)

def dummy (W : Window p B) : Window p B := ⟨W.r,W.large,fun _ => 1,by simp⟩

include L in
lemma size : (dummy W).Size Q := ⟨L.big,L.small,fun _ => one_pow _⟩

include L in
lemma nuc [Fintype B] : IsNuclear (W.U Q) := (dummy W).nuclear L.size

variable {x : Sp p (cross W.w w)} {c : ℝ}
theorem loose [Fintype B] (hs : W.Separated) (hq : W.Loop Q)
    (hx : ∀ n, ‖W.read w n x‖ ≤ c) {T : Arrow p w v} (hT : ‖T‖ ≤ 1) :
    ‖kron (W.U Q) T x‖ ≤ Real.sqrt (c*‖x‖) := by
  have hc := (norm_nonneg _).trans (hx 0)
  apply (WeightedC0.norm_le_iff (Real.sqrt_nonneg _)).mpr
  intro i
  rw [apply_eq_tsum_matrixEntry,← le_div_iff₀ (cross W.w v i).2]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (div_nonneg (Real.sqrt_nonneg _) (cross W.w v i).2.le) fun j => ?_
  have hT' : ‖matrixEntry T i.2 j.2‖ * (v i.2).1 ≤ (w j.2).1 := by
    have h := (weighted_matrixEntry_le_norm T i.2 j.2).trans hT
    rw [← mul_div_assoc,div_le_one (w _).2] at h
    exact h
  rw [le_div_iff₀ (cross W.w v i).2,Real.le_sqrt
    (mul_nonneg (norm_nonneg _) (cross W.w v i).2.le) (mul_nonneg hc (norm_nonneg _)),
    Joint.entry,norm_mul,norm_mul,cross,PosReal.mul_val]
  calc
    _ = (‖matrixEntry (W.U Q) i.1 j.1‖ ^ 2 * (W.w i.1).1 ^ 2) *
        (‖matrixEntry T i.2 j.2‖ * (v i.2).1)^2 * ‖x j‖^2 := by ring
    _ ≤ (W.w j.1).1 * (w j.2).1^2 * ‖x j‖^2 := by
      have h : ‖matrixEntry (W.U Q) i.1 j.1‖ ^ 2 * ((W.w i.1).1) ^ 2 ≤ (W.w j.1).1 :=
        (dummy W).rate hq.size i.1 j.1
      have hw := (W.w j.1).2
      have hv := (v i.2).2
      gcongr
    _ = (‖x j‖ * (w j.2).1) * (‖x j‖ * (cross W.w w j).1) := by
      rw [cross,PosReal.mul_val]
      ring
    _ ≤ _ := mul_le_mul (gauss_joint hs hx j) (x.term_le_norm j)
      (mul_nonneg (norm_nonneg _) (cross W.w w j).2.le) hc

lemma loose_twist [Fintype B] (hs : W.Separated) (hq : W.Loop Q)
    (hx : ∀ n, ‖W.read w n x‖ ≤ c) {T : Joint.Endo p w} (hT : ‖T‖ ≤ 1)
    (ha : W.r^a ≤ 2) :
    ‖kron (W.twist Q a) T x‖ ≤ Real.sqrt (c*(2*‖x‖)) := by
  have he := Joint.mul (W.U Q) (W.shift^a) T 1
  rw [mul_one] at he
  rw [twist,← he,mul_apply_eq_comp]
  refine (loose hs hq (read_shift hx a) hT).trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hx 0))))
  apply ContinuousLinearMap.le_of_opNorm_le
  refine (Roll.wnorm W w _).trans (le_trans ?_ ha)
  clear he ha
  induction a with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ a ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih W.shift_bound (norm_nonneg _)
      (pow_nonneg W.pos.le _))


def wind (M : W.Endo) := ∑ i, kron (M * W.shift^(F.ex i)) (F.op i)

def lap := wind F L.send

lemma unveil : L.lap F = kron L.turn (1 : Joint.Endo p w) * F.global W Q := by
  simp only [lap,wind,send,Family.global,Finset.mul_sum,Joint.mul,one_mul,twist,mul_assoc]

lemma nuclear [Fintype B] : IsNuclear (L.lap F) :=
  sum_nuclear _ _ fun i =>
    Joint.nuclear (((L.nuc.comp_left L.turn).comp_right (W.shift^F.ex i))) (F.nu i)

lemma period (k n : ℕ) :
    L.send^k * W.shift^(Q^k*n) = W.shift^n * L.send^k := by
  have he (m : ℕ) : L.send * W.shift^(Q*m) = W.shift^m * L.send := by
    induction m with
    | zero => rw [mul_zero,pow_zero,mul_one,one_mul]
    | succ m ih =>
      rw [Nat.mul_succ,pow_add,← mul_assoc,ih,mul_assoc,L.move,← mul_assoc,← pow_succ]
  induction k with
  | zero => rw [pow_zero,pow_zero,one_mul,one_mul,mul_one]
  | succ k ih =>
    rw [pow_succ,pow_succ',mul_assoc Q, mul_assoc,he,← mul_assoc,ih,mul_assoc]

lemma compose (k a b : ℕ) :
    L.send * W.shift^b * (L.send^k * W.shift^a) =
      L.send^(k+1) * W.shift^(a+Q^k*b) := by
  rw [mul_assoc,← mul_assoc (W.shift^b),← L.period,← mul_assoc,← mul_assoc,
    ← pow_succ',mul_assoc,add_comm a,pow_add W.shift]

lemma expand (hn : 0 < n) :
    ∃ (D : Type) (_ : Fintype D) (G : Family p w D),
      wind G (L.send^n) = L.lap F ^ n ∧ ∀ x, G.atPoint x = F.sampled Q x n := by
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨A,inferInstance,F,?_,fun x => ?_⟩
    · simp only [pow_one,lap]
    · rw [Family.sampled,Family.sampled,pow_zero,pow_one,mul_one]
  | succ n hn ih =>
    obtain ⟨D,hD,G,hg,ht⟩ := ih
    refine ⟨D × A,inferInstance,G.stack F (Q^n),?_,fun x => ?_⟩
    · rw [pow_succ' (L.lap F),← hg]
      simp only [wind,lap,Family.stack,Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact sum_congr rfl fun b _ => by rw [Joint.mul,L.compose]
    · rw [Family.at_stack,ht,Family.sampled]

lemma smooth_lap [Fintype B] (hs : W.Separated)
    (hF : ∀ a, ‖F.op a‖ ≤ 1) (ha : ∀ a, W.r^F.ex a ≤ 2)
    (hx : ∀ n, ‖W.read w n x‖ ≤ c) :
    ‖L.lap F x‖ ≤ Real.sqrt (c*(2*‖x‖)) := by
  rw [unveil,mul_apply_eq_comp]
  have hh : ‖kron L.turn (1 : Joint.Endo p w)‖ ≤ 1 :=
    Interior.Frame.kn L.le_one ContinuousLinearMap.norm_id_le
  apply ((kron L.turn (1 : Joint.Endo p w)).le_of_opNorm_le hh _).trans
  rw [one_mul,Family.global,sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.sqrt_nonneg _)
    fun a _ => loose_twist hs L hx (hF a) (ha a)

theorem measured [Fintype B] {X : Type} [Fintype X] (hn : 0 < n)
    (hf : ∀ b, (L.f^[n]) b = b) (h : W.Size (Q^n)) (f : X → ℂ_[p])
    (orth : ∀ a : ℕ, ∑ x, f x ^ a = if Q^n-1 ∣ a then ((Q^n:ℕ):ℂ_[p])-1 else 0) :
    (((Q^n:ℕ):ℂ_[p])-1) * nuclearTrace (L.lap F ^ n) =
      ∑ x, nuclearTrace (F.sampled Q (f x) n) - ∑ b, nuclearTrace (F.sampled Q (W.z b) n) := by
  obtain ⟨D,hD,G,hg,ht⟩ := L.expand F hn
  rw [L.rep n hn hf] at hg
  change G.global W (Q^n) = _ at hg
  simpa only [ht,hg] using G.measure W h f orth
end Loop
end Window
end Poles
end GammaProg
end
end
