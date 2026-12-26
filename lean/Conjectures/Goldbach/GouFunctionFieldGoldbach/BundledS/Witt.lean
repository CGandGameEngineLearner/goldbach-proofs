import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Flow

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Laps
section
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

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Conditions
section
/- Sailing -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word
namespace Frame
variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}

lemma Morph.twist (h : F.Morph Q X.atPoint) (a : ℕ) :
    F.Morph Q (X.twist a).atPoint where
  edge b x := by rw [Family.twist_at,smul_apply,smul_apply,map_smul,h.edge]
  proj b x := by rw [Family.twist_at,smul_apply,smul_apply,map_smul,h.proj]
  sign b x := by rw [Family.twist_at,smul_apply,smul_apply,map_smul,h.sign]

lemma Morph.tensor (h : F.Morph Q X.atPoint) (g : E.Morph Q Y.atPoint) :
    (F.product E).Morph Q (X.pairWith Y).atPoint where
  edge b := by
    let a := teichLift p b
    suffices (X.pairWith Y).atPoint a * ((F.product E).move a) =
        (F.product E).move (a^Q) * (X.pairWith Y).atPoint a from DFunLike.congr_fun this
    have hm (c : ℂ_[p]) (x : Sp p w) (y : Sp p v) :
        (F.product E).move c (pair x y) =
        pair (F.move c x) y + pair (F.G x) (E.move c y) := by
      change (weave F.D F.G E.D - c • weave F.A F.G E.A) _ = _
      rw [sub_apply,smul_apply,wv,wv,move,move,sub_apply,sub_apply,smul_apply,smul_apply,ps,qs,
        ← left_apply (c • _) y,← right_apply (F.G x) (c • _),smul_add]
      simp only [map_smul,left_apply,right_apply]
      abel
    apply by_pairs
    intro x y
    simp only [a,mul_apply_eq_comp,Family.at_pair,hm,map_add,act,h.edge,g.edge,h.sign]
  sign b := by
    let a := teichLift p b
    suffices (X.pairWith Y).atPoint a * kron F.G E.G =
        kron F.G E.G * (X.pairWith Y).atPoint a from DFunLike.congr_fun this
    apply by_pairs
    intro x y
    simp only [a,mul_apply_eq_comp,Family.at_pair,act,h.sign,g.sign]
  proj b := by
    let a := teichLift p b
    suffices (X.pairWith Y).atPoint a * kron F.R E.R =
        kron F.R E.R * (X.pairWith Y).atPoint a from DFunLike.congr_fun this
    apply by_pairs
    intro x y
    simp only [a,mul_apply_eq_comp,Family.at_pair,act,h.proj,g.proj]

variable (L : W.Loop Q)

lemma Morph.chain (h : F.Morph Q X.atPoint) :
    L.lap X * F.edge W = F.edge W * L.lap X := by
  have hs (n : ℕ) : L.send * W.shift^n * W.shift = L.send * W.shift^(n+1) := by
    rw [pow_succ,mul_assoc]
  have hv (n : ℕ) : W.shift * (L.send * W.shift^n) = L.send * W.shift^(n+Q) := by
    rw [← mul_assoc,← L.move,mul_assoc,← pow_add,add_comm]
  apply by_entries
  intro i j
  rw [Frame.edge,vary,mul_sub,sub_mul]
  simp only [up,lin,Window.Loop.lap,Window.Loop.wind,Finset.sum_mul,Finset.mul_sum,Joint.mul,
    mul_one,one_mul,hs,hv,Interpolate.entry_minus,Interpolate.entry_sum,Joint.entry]
  exact Interpolate.continue_on (fun n => matrixEntry (L.send * W.shift^n) i.1 j.1) X.ex _ _ _ _
    (fun a => Interpolate.read_eq X F.D F.A i.2 j.2 _ (ContinuousLinearMap.ext (h.edge a)))

lemma lap_comm (D : Endo p w)
    (h : ∀ a : Bar p, ∀ x, X.atPoint (teichLift p a) (D x) = D (X.atPoint (teichLift p a) x)) :
    L.lap X * up W D = up W D * L.lap X := by
  rw [L.unveil,mul_assoc,Interpolate.plain X D W Q (fun a => ContinuousLinearMap.ext (h a)),
    ← mul_assoc,← mul_assoc,up,Joint.mul,Joint.mul,mul_one,mul_one,one_mul,one_mul]

lemma Morph.commG (h : F.Morph Q X.atPoint) :
    L.lap X * up W F.G = up W F.G * L.lap X := lap_comm L F.G h.sign
lemma Morph.commR (h : F.Morph Q X.atPoint) :
    L.lap X * up W F.R = up W F.R * L.lap X := lap_comm L F.R h.proj

lemma Morph.commH {κ : ℂ_[p]} (h : F.Morph Q X.atPoint)
    (hc : X.Covariant Q (Family.offset F.Y κ)) :
    L.lap X * F.axis W κ = (Q:ℂ_[p]) • (F.axis W κ * L.lap X) := by
  have he : kron L.turn (1 : Endo p w) * joint W.H (Family.offset F.Y κ) =
      joint W.H (Family.offset F.Y κ) * kron L.turn (1 : Endo p w) := by
    rw [joint,mul_add,add_mul,Joint.mul,Joint.mul,Joint.mul,Joint.mul,L.deriv]
    simp only [one_mul,mul_one]
  rw [axis,← mul_assoc,h.commR,mul_assoc,L.unveil,mul_assoc,Joint.global_horizontal W hc,
    mul_smul_comm,mul_smul_comm,← mul_assoc (kron L.turn _),he]
  simp only [mul_assoc]
end Frame
end Interior
end GammaProg
end
end

/- Control -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word
namespace Frame
variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}

structure Check (F : Frame p w) (X : Family p w A)
    (W : Window p B) (z : ℂ_[p]) : Prop where
  small : W.r ≤ 2
  powers : ∀ a, W.r ^ X.ex a ≤ 2
  limit : ∃ (P : Endo p w) (ε : ℝ), 0 ≤ ε ∧ ‖z^2‖ * Real.sqrt (32*ε) < 1 ∧
    Approx W (F.A.comp F.h) P ε ∧ ∀ a, ‖X.op a - P.comp (X.op a)‖ ≤ ε

lemma Prepared.ready_all (h : F.Prepared) (X : Family p w A) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Endo p w, (∀ a, ‖X.op a - P.comp (X.op a)‖ ≤ ε) ∧
      Available fun f : Scene p => Approx f.W (F.A.comp F.h) P ε := by
  let s (a : A) := (Filter.eventually_cofinite.mp ((X.nu a).eventually (gt_mem_nhds hε))).toFinset
  obtain ⟨G,hg,hc⟩ := h.reference
  obtain ⟨t,ht,hs⟩ := hg.extend (univ.biUnion s)
  refine ⟨truncProj t,?_,hc.gates hg hs hε⟩
  intro a
  apply norm_sub_truncProj_comp_le _ _ hε.le
  intro i hi
  by_contra hh
  exact hi (ht (mem_biUnion.mpr ⟨a,mem_univ _,by simpa [s] using not_lt.mpr (le_of_not_ge hh)⟩))

theorem Prepared.control (h : F.Prepared) (X : Family p w A) (z : ℂ_[p]) :
    Available fun f : Scene p => F.Check X f.W z := by
  let b := (‖z^2‖+1)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have ht : ‖z^2‖ * Real.sqrt (32*(b^2/32)) < 1 := by
    rw [mul_div_cancel₀ _ (by norm_num : (32:ℝ) ≠ 0),Real.sqrt_sq hb.le]
    unfold b
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  obtain ⟨P,he,hg⟩ := h.ready_all X (by positivity : 0 < b^2/32)
  have hr : ∀ᶠ r : ℝ in 𝓝 1, r ≤ 2 ∧ ∀ a, r ^ X.ex a ≤ 2 := by
    apply (eventually_le_nhds (by norm_num : (1:ℝ) < 2)).and
    apply eventually_all.mpr
    intro a
    exact ((continuousAt_id.pow (X.ex a)).tendsto).eventually
      (ge_mem_nhds (by simp))
  exact ((Available.near (p:=p) hr).joint hg).monotone fun f hf =>
    ⟨hf.1.1,hf.1.2,P,b^2/32,by positivity,ht,hf.2,he⟩

variable (L : W.Loop Q)

lemma send_bound (a : ℕ) (ha : W.r^a ≤ 2) : ‖L.send * W.shift^a‖ ≤ 2 := by
  have hu : ‖W.U Q‖ ≤ 1 := WeightedC0.norm_mkCLM_le _ _ _ _
  have hl : ‖L.send‖ ≤ 1 := (norm_mul_le _ _).trans (one_bound L.le_one (norm_nonneg _) hu)
  apply (norm_mul_le _ _).trans
  refine (mul_le_of_le_one_left (norm_nonneg _) hl).trans (le_trans ?_ ha)
  clear ha
  induction a with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ a ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih W.shift_bound (norm_nonneg _)
      (pow_nonneg W.pos.le _))

lemma wind_bound (X : Family p w A) {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ a, ‖X.op a‖ ≤ ε)
    (hr : ∀ a, W.r ^ X.ex a ≤ 2) : ‖L.lap X‖ ≤ 2 * ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [Window.Loop.lap,Window.Loop.wind,sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ => ?_
  exact ContinuousLinearMap.le_of_opNorm_le _ ((Joint.bound _ _).trans
    (mul_le_mul (send_bound L _ (hr a)) (he a) (norm_nonneg _) (by norm_num))) x

lemma sub_kron (U : Endo p v) (V D : Endo p w) :
    kron U (V-D) = kron U V - kron U D := by
  apply by_pairs
  intro x y
  rw [sub_apply,act,act,act,sub_apply,qs]

lemma thin_norm {ε : ℝ} (hε : 0 ≤ ε) {P : Endo p w}
    (he : ∀ a, ‖X.op a - P.comp (X.op a)‖ ≤ ε)
    (hr : ∀ a, W.r ^ X.ex a ≤ 2) (x : Sp p (cross W.w w)) :
    ‖L.lap X x - up W P (L.lap X x)‖ ≤ 2 * ε * ‖x‖ := by
  let Y : Family p w A := ⟨X.ex,fun a => X.op a - P * X.op a,
    fun a => (X.nu a).sub ((X.nu a).comp_left P)⟩
  have hy : L.lap Y = L.lap X - up W P * L.lap X := by
    simp only [Window.Loop.lap,Window.Loop.wind,up,Finset.mul_sum,Joint.mul,one_mul,Y,
      sub_kron,sum_sub_distrib]
  have hh := wind_bound L Y hε he hr
  rw [hy] at hh
  exact ContinuousLinearMap.le_of_opNorm_le _ hh x

variable {z : ℂ_[p]} [Fintype B] {Z : Submodule ℂ_[p] (Sp p (cross W.w w))}

theorem small_approx {u : Sp p (cross W.w w)} {ε : ℝ} (F : Frame p w) {X : Endo p w} (hg : Approx W (F.A.comp F.h) X ε)
    (hc : F.edge W u = 0) (hf : F.Free (readout W u)) :
    ∃ z, (∀ n, ‖W.read w n (u - F.edge W z)‖ ≤ max ‖u - up W X u‖ (ε*‖u‖)) ∧
        ‖u - F.edge W z‖ ≤ W.r * (2*‖u‖) := by
  obtain ⟨y,hy,he⟩ := hg u
  refine ⟨up W F.h y,?_,?_⟩
  · have ht := residual (z:=u) (y:=y) F.split (F.free_at (is_closed hc) hf)
    intro n
    refine (ht n).trans ?_
    rw [← sub_add_sub_cancel u (up W X u)]
    exact (WeightedC0.norm_add_le_max _ _).trans (max_le_max le_rfl he)
  refine (Splice.nonarch _ _).trans (max_le ?_ ((vary_bound F.nd F.na _).trans
    (mul_le_mul_of_nonneg_left ((stiff_up F.nh _).trans hy) W.pos.le)))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [W.large])


lemma on_cycles (h : F.Morph Q X.atPoint) (hs : W.Separated) (hc : F.Check X W z)
    (hn : ∀ a, ‖X.op a‖ ≤ 1) (hz : z ≠ 0)
    (hi : ∀ y, F.edge W y ∈ Z) (ht : ∀ x ∈ Z, L.lap X x ∈ Z)
    (he : ∀ x ∈ Z, F.edge W x = 0 ∧ F.Free (readout W x))
    {x : Sp p (cross W.w w)} (hx : x ∈ Z) (hr : Root (L.lap X) z x) :
    ∃ y, Root (L.lap X) z y ∧ F.edge W y = x := by
  obtain ⟨P,ε,hε,hz',hg,hp⟩ := hc.limit
  have hr' := resolved_nuclear (L.nuclear X) hz
  have hw : ‖L.lap X‖ ≤ 2 := by
    simpa only [mul_one] using wind_bound L X zero_le_one hn hc.powers
  have hm (y) : F.edge W (L.lap X y) = L.lap X (F.edge W y) :=
    DFunLike.congr_fun (h.chain L).symm y
  refine exact_tiny (D:=(F.edge W).toLinearMap) hr' hr' hm hi ht (Real.sqrt_nonneg _) hz' ?_ hx hr
  intro u hu
  obtain ⟨h0,h1⟩ := he _ (ht _ hu)
  obtain ⟨b,hb,hb'⟩ := F.small_approx hg h0 h1
  refine ⟨L.lap X b,?_⟩
  change ‖((L.lap X)^2) u - F.edge W (L.lap X b)‖ ≤ _
  rw [sq,mul_apply_eq_comp,hm,← map_sub]
  refine (L.smooth_lap X hs hn hc.powers hb).trans ?_
  rw [← Real.sqrt_sq (norm_nonneg u),← Real.sqrt_mul (by positivity : 0 ≤ 32*ε)]
  apply Real.sqrt_le_sqrt
  have h₃ : max ‖L.lap X u - up W P (L.lap X u)‖ (ε*‖L.lap X u‖) ≤ 2*ε*‖u‖ := by
    apply max_le (thin_norm (X:=X) L hε hp hc.powers u)
    rw [mul_comm (2:ℝ) ε,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ hw _) hε
  have h₄ : ‖L.lap X u - F.edge W b‖ ≤ 2 * (2 * (2 * ‖u‖)) := by
    exact hb'.trans (mul_le_mul hc.small
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ hw _) (by norm_num))
      (by positivity) (by norm_num))
  calc
    _ ≤ 2 * ε * ‖u‖ * (2 * (2 * (2 * (2 * ‖u‖)))) :=
      mul_le_mul h₃ (mul_le_mul_of_nonneg_left h₄ (by norm_num)) (by positivity) (by positivity)
    _ = _ := by ring
end Frame
end Interior
end GammaProg
end
end

/- Conditions -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word
namespace Frame
variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}

variable {κ z : ℂ_[p]} {u : Sp p (cross W.w w)}

lemma ge (F : Frame p w) (W : Window p B) (x : Sp p (cross W.w w)) :
    up W F.G (F.edge W x) = -F.edge W (up W F.G x) := by
  suffices (up W F.G).comp (F.edge W) = -((F.edge W).comp (up W F.G)) from
    DFunLike.congr_fun this x
  apply by_pairs
  intro f y
  simp only [edge,vary,ContinuousLinearMap.comp_apply,sub_apply,map_sub,up_pair,lin_pair,
    F.gd,F.ga,qn,neg_apply]
  abel

lemma re (F : Frame p w) (W : Window p B) (x : Sp p (cross W.w w)) :
    up W F.R (F.edge W x) = F.edge W (up W F.R x) := by
  suffices (up W F.R).comp (F.edge W) = (F.edge W).comp (up W F.R) from
    DFunLike.congr_fun this x
  apply by_pairs
  intro f y
  simp only [edge,vary,ContinuousLinearMap.comp_apply,sub_apply,map_sub,up_pair,lin_pair,F.rd,F.ra]

lemma axis_edge (F : Frame p w) (W : Window p B) (κ : ℂ_[p]) (x : Sp p (cross W.w w)) :
    F.axis W κ (F.edge W x) = F.edge W (F.axis W κ x) := by
  let M := joint W.H (Family.offset F.Y κ)
  have he : M.comp (F.edge W) = (F.edge W).comp M := by
    apply by_pairs
    intro f y
    have hh : W.H (W.shift f) = W.shift (W.H f) + W.shift f := DFunLike.congr_fun W.HS f
    have hd (a : Sp p w) :
        Family.offset F.Y κ (F.D a) = F.D (Family.offset F.Y κ a) := by
      simp only [Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.yd,map_sub,map_smul]
    have ha (a : Sp p w) :
        Family.offset F.Y κ (F.A a) = F.A (Family.offset F.Y κ a) - F.A a := by
      simp only [Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.ya,map_sub,map_smul]
      abel
    simp only [M,edge,vary,ContinuousLinearMap.comp_apply,sub_apply,map_sub,up_pair,lin_pair,
      joint_apply,hd,ha,hh,pa,qs,map_add]
    abel
  change up W F.R (M (F.edge W x)) = F.edge W (up W F.R (M x))
  rw [← F.re]
  exact congrArg (up W F.R) (DFunLike.congr_fun he x)

def dark (F : Frame p w) (W : Window p B) : Submodule ℂ_[p] (Sp p (cross W.w w)) :=
  (F.edge W).toLinearMap.ker ⊓
    (F.edge W).toLinearMap.range.comap (1 + up W F.G).toLinearMap

def quiet (F : Frame p w) (W : Window p B) (κ : ℂ_[p]) : Submodule ℂ_[p] (Sp p (cross W.w w)) :=
  (F.edge W).toLinearMap.ker ⊓
    (F.edge W).toLinearMap.range.comap (1 - up W F.R).toLinearMap ⊓
    (F.edge W).toLinearMap.range.comap (F.axis W κ).toLinearMap

lemma dark_iff : u ∈ F.dark W ↔ F.edge W u = 0 ∧ ∃ a, F.edge W a = u + up W F.G u := Iff.rfl

lemma quiet_iff : u ∈ F.quiet W κ ↔ (F.edge W u = 0 ∧ ∃ a, F.edge W a = u - up W F.R u) ∧
    ∃ b, F.edge W b = F.axis W κ u := Iff.rfl

lemma dark_free (hu : u ∈ F.dark W) : F.Free (readout W u) := by
  obtain ⟨_,a,ha⟩ := dark_iff.mp hu
  let t : Test F.D F.A (readout W u) :=
    { L := fun _ => 1+F.G
      M := fun _ => 1-F.G
      b := readout W a
      base := fun _ _ => by simp only [add_apply,one_apply_eq_self,F.gd,map_sub,sub_eq_add_neg,neg_apply,map_add,map_neg]
      step := fun _ _ => by simp only [add_apply,one_apply_eq_self,F.ga,map_sub,sub_eq_add_neg,neg_apply,map_add,map_neg]
      start := by
        rw [add_apply,one_apply_eq_self,← read_up,← begin_at,← edge,ha]
        simp only [readout,map_add]
      next := fun n => by
        rw [add_apply,one_apply_eq_self,← read_up,← continue_at,← edge,ha]
        simp only [readout,map_add] }
  intro n y _ hy
  obtain ⟨v,hv,_⟩ := hy t
  change F.D v = y + F.G y at hv
  have hh := congrArg F.P hv
  rw [F.pd,map_add,F.pg,← two_smul ℂ_[p] (F.P y)] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_left (by norm_num)

lemma quiet_free (hu : u ∈ F.quiet W κ) (ha : ∀ n : ℕ, ¬ F.action.HasEigenvalue (κ - n)) :
    F.Free (readout W u) := by
  obtain ⟨⟨_,a,hx⟩,b,hb⟩ := quiet_iff.mp hu
  let t : Test F.D F.A (readout W u) :=
    { L := fun _ => 1-F.R
      M := fun _ => 1-F.R
      b := readout W a
      base := fun _ _ => by simp only [sub_apply,one_apply_eq_self,F.rd,map_sub]
      step := fun _ _ => by simp only [sub_apply,one_apply_eq_self,F.ra,map_sub]
      start := by
        rw [sub_apply,one_apply_eq_self,← read_up,← begin_at,← edge,hx]
        simp only [readout,map_sub]
      next := fun n => by
        rw [sub_apply,one_apply_eq_self,← read_up,← continue_at,← edge,hx]
        simp only [readout,map_sub] }
  let s : Test F.D F.A (readout W u) :=
    ⟨F.rate κ,F.rate κ,readout W b,F.rate_D κ,F.rate_A κ,
     by rw [← axis_read,← hb,edge,begin_at],
     fun n => by rw [← axis_read,← hb,edge,continue_at]⟩
  intro n y he hy
  obtain ⟨v,hv,_⟩ := hy t
  change F.D v = y - F.R y at hv
  have hh := congrArg F.P hv
  rw [F.pd,map_sub] at hh
  have hr := (sub_eq_zero.mp hh.symm).symm
  obtain ⟨w',hz,_⟩ := hy s
  change F.D w' = F.rate κ n y at hz
  have hq := congrArg F.P hz
  rw [F.pd,rate_apply,map_sub,map_smul,hr] at hq
  by_contra hy'
  exact ha n (F.eigen he hr (sub_eq_zero.mp hq.symm) hy')

variable (L : W.Loop Q) [Fintype B]

lemma edge_send (h : F.Morph Q X.atPoint) (x : Sp p (cross W.w w)) :
    F.edge W (L.lap X x) = L.lap X (F.edge W x) := DFunLike.congr_fun (h.chain L).symm x

lemma dark_closed (h : F.Morph Q X.atPoint) (x : Sp p (cross W.w w)) (hx : x ∈ F.dark W) :
    L.lap X x ∈ F.dark W := by
  obtain ⟨he,a,ha⟩ := dark_iff.mp hx
  apply dark_iff.mpr
  refine ⟨by rw [edge_send L h,he,map_zero],L.lap X a,?_⟩
  rw [edge_send L h,ha,map_add]
  exact congrArg (L.lap X x + ·) (DFunLike.congr_fun (h.commG L) x)

lemma quiet_closed (h : F.Morph Q X.atPoint) (hk : X.Covariant Q (Family.offset F.Y κ))
    (x : Sp p (cross W.w w)) (hx : x ∈ F.quiet W κ) : L.lap X x ∈ F.quiet W κ := by
  obtain ⟨⟨he,a,ha⟩,b,hb⟩ := quiet_iff.mp hx
  apply quiet_iff.mpr
  refine ⟨⟨by rw [edge_send L h,he,map_zero],L.lap X a,?_⟩,(Q:ℂ_[p])⁻¹ • L.lap X b,?_⟩
  · rw [edge_send L h,ha,map_sub]
    exact congrArg (L.lap X x - ·) (DFunLike.congr_fun (h.commR L) x)
  have hq : (Q:ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt L.big).ne'
  have hm : L.lap X (F.axis W κ x) = (Q:ℂ_[p]) • F.axis W κ (L.lap X x) :=
    DFunLike.congr_fun (h.commH L hk) x
  rw [map_smul,edge_send L h,hb,hm,inv_smul_smul₀ hq]

theorem dark_exact (h : F.Morph Q X.atPoint) (hs : W.Separated) (hc : F.Check X W z)
    (hn : ∀ a, ‖X.op a‖ ≤ 1) (hz : z ≠ 0) (hx : F.edge W u = 0)
    (hg : up W F.G u = -u) (hr : Root (L.lap X) z u) :
    ∃ y, Root (L.lap X) z y ∧ F.edge W y = u := by
  refine on_cycles L h hs hc hn hz ?_ (dark_closed L h)
    (fun x hx => ⟨(dark_iff.mp hx).1,dark_free hx⟩) (dark_iff.mpr
      ⟨hx,0,by rw [map_zero,hg,add_neg_cancel]⟩) hr
  exact fun y => dark_iff.mpr ⟨F.boundary_square W y,y-up W F.G y,
    by rw [map_sub,F.ge,sub_eq_add_neg]⟩

theorem quiet_exact (h : F.Morph Q X.atPoint) (hs : W.Separated) (hc : F.Check X W z)
    (hk : X.Covariant Q (Family.offset F.Y κ)) (hz : z ≠ 0)
    (ha : ∀ n : ℕ, ¬ F.action.HasEigenvalue (κ - n))
    (hx : F.edge W u = 0) (hp : up W F.R u = u) (hr : Root (L.lap X) z u)
    (hb : ∃ b, F.edge W b = F.axis W κ u) :
    ∃ y, Root (L.lap X) z y ∧ F.edge W y = u := by
  refine on_cycles L h hs hc hk.short hz ?_ (quiet_closed L h hk)
    (fun x hx => ⟨(quiet_iff.mp hx).1.1,quiet_free hx ha⟩)
    (quiet_iff.mpr ⟨⟨hx,0,by rw [map_zero,hp,sub_self]⟩,hb⟩) hr
  exact fun y => quiet_iff.mpr ⟨⟨F.boundary_square W y,y-up W F.R y,
    by rw [map_sub,F.re]⟩,F.axis W κ y,(F.axis_edge W κ y).symm⟩
end Frame
end Interior
end GammaProg
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Poles
section
/- Wheel -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block



open Module
variable {z q : ℂ_[p]}

structure Wheel (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) (q : ℂ_[p]) where
  T : Endo p w
  d : Endo p w
  H : Endo p w
  G : Endo p w
  R : Endo p w
  nuc : IsNuclear T
  dd : ∀ x, d (d x) = 0
  dg : ∀ x, G (d x) = -d (G x)
  dr : ∀ x, R (d x) = d (R x)
  dh : ∀ x, H (d x) = d (H x)
  gg : ∀ x, G (G x) = x
  rr : ∀ x, R (R x) = R x
  gr : ∀ x, R (G x) = G (R x)
  gh : ∀ x, H (G x) = G (H x)
  rh : ∀ x, R (H x) = H (R x)
  td : ∀ x, d (T x) = T (d x)
  tg : ∀ x, G (T x) = T (G x)
  tr : ∀ x, R (T x) = T (R x)
  th : ∀ x, T (H x) = q • H (T x)

namespace Wheel
variable (U : Wheel p w q)

def sign (b : Bool) : ℂ_[p] := if b then -1 else 1

lemma neg_sign (p : ℕ) [Fact p.Prime] (b : Bool) : sign (p:=p) (!b) = -sign b := by
  cases b <;> simp [sign]

lemma sign_sq (p : ℕ) [Fact p.Prime] (b : Bool) : sign (p:=p) b * sign b = 1 := by
  cases b <;> simp [sign]

def cut (b : Bool) : Endo p w :=
  (2:ℂ_[p])⁻¹ • (U.R + sign (p:=p) b • U.G.comp U.R)

lemma cut_val (b : Bool) (x : Sp p w) :
    U.cut b x = (2:ℂ_[p])⁻¹ • (U.R x + sign (p:=p) b • U.G (U.R x)) := by
  rw [cut,smul_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply]

lemma cut_G (b : Bool) (x : Sp p w) : U.G (U.cut b x) = sign (p:=p) b • U.cut b x := by
  rw [cut_val,map_smul,map_add,map_smul,U.gg,smul_comm (sign b) (2:ℂ_[p])⁻¹,smul_add (sign (p:=p) b),
    smul_smul (sign (p:=p) b),sign_sq,one_smul,add_comm]

lemma cut_R (b : Bool) (x : Sp p w) : U.R (U.cut b x) = U.cut b x := by
  rw [cut_val,map_smul,map_add,map_smul,U.gr,U.rr]

lemma cut_fixed (b : Bool) (x : Sp p w) (hg : U.G x = sign (p:=p) b • x) (hr : U.R x = x) :
    U.cut b x = x := by
  rw [cut_val,hr,hg,smul_smul,sign_sq,one_smul,← two_smul ℂ_[p] x,
    inv_smul_smul₀ (by norm_num : (2:ℂ_[p]) ≠ 0)]

lemma cut_idem (b : Bool) (x : Sp p w) : U.cut b (U.cut b x) = U.cut b x :=
  U.cut_fixed b _ (U.cut_G b x) (U.cut_R b x)

lemma cut_d (b : Bool) (x : Sp p w) : U.d (U.cut b x) = U.cut (!b) (U.d x) := by
  rw [cut_val,cut_val,map_smul,map_add,map_smul,neg_sign,U.dr,U.dg,neg_smul,smul_neg,neg_neg]

lemma cut_T (b : Bool) (x : Sp p w) : U.cut b (U.T x) = U.T (U.cut b x) := by
  rw [cut_val,cut_val,map_smul,map_add,map_smul,U.tr,U.tg]

def slice (b : Bool) : Projected p where
  raw := ⟨I,w,U.T,U.nuc⟩
  proj := U.cut b
  idem := U.cut_idem b
  comm := U.cut_T b

abbrev face (b : Bool) := (U.slice b).part

lemma root_iff (b : Bool) (z : ℂ_[p]) (x : Sp p w) :
    Root (U.face b).op z x ↔ Root U.T z x ∧ U.R x = x ∧ U.G x = sign (p:=p) b • x := by
  change x ∈ roots ((U.cut b).comp U.T) z ↔ _
  rw [projected_roots U.T _ (U.cut_idem b) (U.cut_T b)]
  change (Root U.T z x ∧ U.cut b x - x = 0) ↔ _
  rw [sub_eq_zero]
  refine ⟨fun ⟨hx,hc⟩ => ⟨hx,?_,?_⟩,fun ⟨hx,hr,hg⟩ => ⟨hx,U.cut_fixed _ _ hg hr⟩⟩
  · simpa only [hc] using U.cut_R b x
  · simpa only [hc] using U.cut_G b x

def period : PeriodComplex p where
  even := U.face false
  odd := U.face true
  chain := ⟨U.d.toLinearMap,U.d.toLinearMap,U.dd,U.dd⟩
  even_map x := by
    change U.d (U.cut false (U.T x)) = U.cut true (U.T (U.d x))
    rw [U.cut_d]
    exact congrArg _ (U.td x)
  odd_map x := by
    change U.d (U.cut true (U.T x)) = U.cut false (U.T (U.d x))
    rw [U.cut_d]
    exact congrArg _ (U.td x)

abbrev localAt (z : ℂ_[p]) := U.period.localChain z

lemma localize (b : Bool) {x : Sp p w} (hx : Root U.T z x)
    (hy : Root (U.face (!b)).op z (U.d x)) :
    ∃ y, Root (U.face b).op z y ∧ U.d y = U.d x := by
  have hr := (U.root_iff (!b) z _).mp hy
  refine ⟨U.cut b x,(U.root_iff b z _).mpr ⟨?_,U.cut_R _ _,U.cut_G _ _⟩,?_⟩
  · exact hx.map (f:=(U.cut b).toLinearMap) (U.cut_T b)
  rw [U.cut_d,U.cut_fixed _ _ hr.2.2 hr.2.1]

lemma H_lift (b : Bool) {x : Sp p w} (hx : Root (U.face b).op (q*z) x) :
    Root (U.face b).op z (U.H x) := by
  obtain ⟨hr,hs,hg⟩ := (U.root_iff b _ _).mp hx
  refine (U.root_iff b _ _).mpr ⟨?_,by rw [U.rh,hs],by rw [← U.gh,hg,map_smul]⟩
  have he : Root (q • U.T) z x := by
    unfold Root
    rw [smul_smul,mul_comm z q]
    exact hr
  exact he.map (f:=U.H.toLinearMap) (fun y => by
    change U.H (q • U.T y) = U.T (U.H y)
    rw [map_smul,U.th])

def Hmap (b : Bool) (z : ℂ_[p]) :
    roots (U.face b).op (q*z) →ₗ[ℂ_[p]] roots (U.face b).op z :=
  (U.H.toLinearMap.comp (roots (U.face b).op (q*z)).subtype).codRestrict _
    fun x => U.H_lift b x.property

def link (z : ℂ_[p]) : (U.localAt (q*z)).Arrow (U.localAt z) where
  f := U.Hmap false z
  g := U.Hmap true z
  df x := Subtype.ext (U.dh x.val).symm
  eg x := Subtype.ext (U.dh x.val).symm
end Wheel
end Interior
end GammaProg
end
end

/- Climb -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block



open Module
variable {z q : ℂ_[p]}

namespace Wheel
variable {U : Wheel p w q}

def Vacant (U : Wheel p w q) (z : ℂ_[p]) :=
  ∀ x, Root U.T z x → U.d x = 0 → U.G x = -x → ∃ y, Root U.T z y ∧ U.d y = x

def Faithful (U : Wheel p w q) (z : ℂ_[p]) :=
  ∀ x, Root U.T z x → U.d x = 0 → U.R x = x →
    (∃ b, U.d b = U.H x) → ∃ y, Root U.T z y ∧ U.d y = x

def increase (U : Wheel p w q) (z : ℂ_[p]) : ℤ :=
  (U.face false).dim z - ((U.face true).dim z : ℤ)

lemma folded_exact (h : U.Vacant z) : (U.localAt z).flip.Exact := by
  intro x hx
  obtain ⟨hr,_,hg⟩ := (U.root_iff true z x.val).mp x.property
  have he : U.d x.val = 0 := congrArg Subtype.val hx
  have hm : ∀ u : Sp p w, sign (p:=p) true • u = -u := by
    intro u
    simp [sign]
  obtain ⟨y,hy,hd⟩ := h x.val hr he (hg.trans (hm _))
  obtain ⟨a,ha,hu⟩ := U.localize false hy (by rw [hd];exact x.property)
  exact ⟨⟨a,ha⟩,Subtype.ext (hu.trans hd)⟩

lemma reflect (h : U.Faithful (q*z)) (x) (hx : (U.localAt (q*z)).d x = 0)
    (v) (hv : (U.localAt z).e v = (U.link z).f x) :
    ∃ y, (U.localAt (q*z)).e y = x := by
  obtain ⟨hr,hp,_⟩ := (U.root_iff false _ x.val).mp x.property
  have he : U.d x.val = 0 := congrArg Subtype.val hx
  obtain ⟨y,hy,hd⟩ := h x.val hr he hp ⟨v.val,congrArg Subtype.val hv⟩
  obtain ⟨a,ha,hu⟩ := U.localize true hy (by rw [hd];exact x.property)
  exact ⟨⟨a,ha⟩,Subtype.ext (hu.trans hd)⟩

lemma euler_eq (hz : z ≠ 0) (h : U.Vacant z) :
    U.increase z = (U.localAt z).hdim := by
  have h₁ := (resolved_nuclear U.period.even.nuc hz).1
  have h₂ := (resolved_nuclear U.period.odd.nuc hz).1
  let T := U.localAt z
  have he : T.e.range ≤ T.d.ker := by
    rintro _ ⟨x,rfl⟩
    exact T.de x
  have hk : T.e.ker ≤ T.d.range := fun x hx => folded_exact h x hx
  have h₃ : T.d.range ≤ T.e.ker := by
    rintro _ ⟨x,rfl⟩
    exact T.ed x
  have hd := Submodule.finrank_mono he
  have hb := Submodule.finrank_mono hk
  have hb' := Submodule.finrank_mono h₃
  have hf := T.d.finrank_range_add_finrank_ker
  have hg := T.e.finrank_range_add_finrank_ker
  rw [Folded.hdim_eq]
  change (finrank ℂ_[p] (roots U.period.even.op z) : ℤ) -
    finrank ℂ_[p] (roots U.period.odd.op z) =
    ((finrank ℂ_[p] T.d.ker - finrank ℂ_[p] T.e.range : ℕ) : ℤ)
  omega

lemma euler_le (U : Wheel p w q) (hz : z ≠ 0) :
    U.increase z ≤ (U.localAt z).hdim := by
  have he := U.period.local_euler hz
  change (U.period.even.dim z : ℤ) - U.period.odd.dim z ≤ (U.period.localChain z).hdim
  omega

lemma grows (hq : q ≠ 0) (hz : z ≠ 0) (ht : U.Vacant z) (hs : U.Faithful (q*z)) :
    U.increase (q*z) ≤ U.increase z := by
  have h₁ := (resolved_nuclear U.period.even.nuc (mul_ne_zero hq hz)).1
  have h₂ := (resolved_nuclear U.period.even.nuc hz).1
  rw [euler_eq hz ht]
  exact (U.euler_le (mul_ne_zero hq hz)).trans (Int.ofNat_le.mpr ((U.link z).reflect (reflect hs)))

section
variable {K M N X Y : Type} [Field K] [AddCommGroup M] [AddCommGroup N] [AddCommGroup X]
    [AddCommGroup Y] [Module K M] [Module K N] [Module K X] [Module K Y]
    [FiniteDimensional K M] [FiniteDimensional K X] {P : Folded K M N} {Q : Folded K X Y}

lemma strict (a : P.Arrow Q)
    (h : ∀ x, P.d x = 0 → ∀ v, Q.e v = a.f x → ∃ y, P.e y = x)
    (u : X) (hu : Q.d u = 0) (he : ∀ x v, a.f x - u ≠ Q.e v) :
    P.hdim < Q.hdim := by
  let g := Q.e.range.mkQ.comp a.f
  have hle : P.d.ker.map g < Q.d.ker.map Q.e.range.mkQ := by
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      have hx' : P.d x = 0 := hx
      exact ⟨a.f x,by change Q.d (a.f x) = 0; rw [a.df,hx',map_zero],rfl⟩
    intro hh
    obtain ⟨x,_,hx⟩ := hh (show Q.e.range.mkQ u ∈ Q.d.ker.map Q.e.range.mkQ from ⟨u,hu,rfl⟩)
    change Q.e.range.mkQ (a.f x) = Q.e.range.mkQ u at hx
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ] at hx
    obtain ⟨v,hv⟩ := hx
    exact he x v hv.symm
  have hb : P.d.ker ⊓ g.ker ≤ P.e.range := by
    rintro x ⟨hx,hg⟩
    change Q.e.range.mkQ (a.f x) = 0 at hg
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hg
    obtain ⟨v,hv⟩ := hg
    exact h x hx v hv
  refine lt_of_le_of_lt ?_ (Submodule.finrank_lt_finrank_of_lt hle)
  rw [image_dimension,Folded.hdim_eq]
  exact Nat.sub_le_sub_left (Submodule.finrank_mono hb) _
end

structure Detect (U : Wheel p w q) (z : ℂ_[p]) (φ : Dual p w) : Prop where
  eigen : ∀ x, φ (U.T x) = z⁻¹ * φ x
  hit : ∃ x, U.d x = 0 ∧ φ x ≠ 0
  sign : ∀ x, φ (U.G x) = φ x
  proj : ∀ x, φ (U.R x) = φ x
  vanish : ∀ x, φ (U.d x) = 0
  axis : ∀ x, φ (U.H x) = 0

variable {φ : Dual p w}

lemma Detect.cut (h : U.Detect z φ) (x : Sp p w) : φ (U.cut false x) = φ x := by
  rw [cut_val,map_smul,map_add,map_smul,h.sign,h.proj]
  simp only [Wheel.sign,Bool.false_eq_true,ite_false,one_smul,← two_smul ℂ_[p] (φ x)]
  exact inv_smul_smul₀ (by norm_num : (2:ℂ_[p]) ≠ 0) _

lemma Detect.witness (h : U.Detect z φ) (hz : z ≠ 0) :
    ∃ x : Sp p w, Root (U.face false).op z x ∧ U.d x = 0 ∧ φ x ≠ 0 := by
  obtain ⟨x,hx,hy⟩ := h.hit
  obtain ⟨_,n,hn,hp⟩ := resolved_nuclear U.nuc hz
  obtain ⟨P,hP⟩ := hp (n+1)
  obtain ⟨hr,y,he⟩ := hP x
  have hh : U.d (P x) = 0 := by
    symm
    apply hn.unique ((roots U.T z).zero_mem) (hr.map (f:=U.d.toLinearMap) U.td)
      (w:=U.d ((1-z • U.T) y))
    change 0 - U.d (P x) = _
    rw [← hx,← map_sub,he]
    rw [pow_succ,mul_apply_eq_comp]
    exact intertwine_power (f:=U.d.toLinearMap) U.td z n _
  refine ⟨U.cut false (P x),(U.root_iff _ _ _).mpr
    ⟨hr.map (f:=(U.cut false).toLinearMap) (U.cut_T false),U.cut_R _ _,U.cut_G _ _⟩,
    by rw [cut_d,hh,map_zero],?_⟩
  rw [h.cut]
  have hφ : φ (x - P x) = 0 := by
    rw [he,pow_succ',mul_apply_eq_comp,sub_apply,one_apply_eq_self,smul_apply,map_sub,map_smul,
      h.eigen,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hz,one_mul,sub_self]
  rw [map_sub,sub_eq_zero] at hφ
  exact hφ ▸ hy

theorem grows_strict (hq : q ≠ 0) (hz : z ≠ 0) (ht : U.Vacant z) (hs : U.Faithful (q*z))
    (h : U.Detect z φ) : U.increase (q*z) < U.increase z := by
  have h₁ := (resolved_nuclear U.period.even.nuc (mul_ne_zero hq hz)).1
  have h₂ := (resolved_nuclear U.period.even.nuc hz).1
  rw [euler_eq hz ht]
  obtain ⟨u,hu,hd,hv⟩ := h.witness hz
  refine lt_of_le_of_lt (U.euler_le (mul_ne_zero hq hz))
    (Int.ofNat_lt.mpr (strict (U.link z) (reflect hs) ⟨u,hu⟩ (Subtype.ext hd) ?_))
  intro x v he
  have hw : U.H x.val - u = U.d v.val := congrArg Subtype.val he
  have hc := congrArg φ hw
  rw [map_sub,h.axis x.val,h.vanish v.val,zero_sub,neg_eq_zero] at hc
  exact hv hc
end Wheel
end Interior
end GammaProg
end
end

/- Ascent -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word
namespace Frame
variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}

variable {κ z : ℂ_[p]} {u : Sp p (cross W.w w)}

variable {φ : Dual p w} {ψ : Dual p (cross W.w w)} {c : B} {b : ℕ}

lemma lift_eq {U V : Endo p w} (h : ∀ x, U x = V x) (u : Sp p (cross W.w w)) :
    up W U u = up W V u := by rw [ContinuousLinearMap.ext h]

lemma upG (F : Frame p w) (x : Sp p (cross W.w w)) :
    up W F.G (up W F.G x) = x := by
  rw [up_comp]
  have he : F.G.comp F.G = 1 := ContinuousLinearMap.ext F.gg
  rw [he,up,Joint.one,one_apply_eq_self]

lemma upR (F : Frame p w) (x : Sp p (cross W.w w)) :
    up W F.R (up W F.R x) = up W F.R x := by
  rw [up_comp]
  exact lift_eq F.rr x

lemma upRG (F : Frame p w) (x : Sp p (cross W.w w)) :
    up W F.R (up W F.G x) = up W F.G (up W F.R x) := by
  rw [up_comp,up_comp]
  exact lift_eq F.rg x

lemma axis_G (F : Frame p w) (κ : ℂ_[p]) (x : Sp p (cross W.w w)) :
    F.axis W κ (up W F.G x) = up W F.G (F.axis W κ x) := by
  suffices (F.axis W κ).comp (up W F.G) = (up W F.G).comp (F.axis W κ) from
    DFunLike.congr_fun this x
  apply by_pairs
  intro f y
  simp only [axis,ContinuousLinearMap.comp_apply,mul_apply_eq_comp,up_pair,joint_apply,
    Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.yg,F.rg,map_sub,map_add,map_smul]

lemma axis_R (F : Frame p w) (κ : ℂ_[p]) (x : Sp p (cross W.w w)) :
    up W F.R (F.axis W κ x) = F.axis W κ (up W F.R x) := by
  suffices (up W F.R).comp (F.axis W κ) = (F.axis W κ).comp (up W F.R) from
    DFunLike.congr_fun this x
  apply by_pairs
  intro f y
  simp only [axis,ContinuousLinearMap.comp_apply,mul_apply_eq_comp,up_pair,joint_apply,
    Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.rr,F.ry,map_sub,map_add,map_smul]

variable (L : W.Loop Q) [Fintype B] (h : F.Morph Q X.atPoint)
    (k : X.Covariant Q (Family.offset F.Y κ))

def wheel (h : F.Morph Q X.atPoint) (k : X.Covariant Q (Family.offset F.Y κ)) :
    Wheel p (cross W.w w) (Q:ℂ_[p]) where
  T := L.lap X
  d := F.edge W
  H := F.axis W κ
  R := up W F.R
  G := up W F.G
  nuc := L.nuclear X
  dd := F.boundary_square W
  dg := F.ge W
  dr := F.re W
  dh := F.axis_edge W κ
  gg := F.upG
  rr := F.upR
  gr := F.upRG
  gh := F.axis_G κ
  rh := F.axis_R κ
  td := edge_send L h
  tr := fun x => DFunLike.congr_fun (h.commR L).symm x
  tg := fun x => DFunLike.congr_fun (h.commG L).symm x
  th := fun x => DFunLike.congr_fun (h.commH L k) x

lemma vacant (hs : W.Separated) (hc : F.Check X W z) (hz : z ≠ 0) :
    (wheel L h k).Vacant z := fun _ hr he hg => dark_exact L h hs hc k.short hz he hg hr

lemma faithful (hs : W.Separated) (hc : F.Check X W z) (hz : z ≠ 0)
    (ha : ∀ n : ℕ, ¬ F.action.HasEigenvalue (κ - n)) :
    (wheel L h k).Faithful z := fun _ hr he hp hb => quiet_exact L h hs hc k hz ha he hp hr hb

structure TestAt (F : Frame p w) (φ : Dual p w) : Prop where
  proj : ∀ x, φ (F.R x) = φ x
  sign : ∀ x, φ (F.G x) = φ x
  edge : ∀ x, φ (F.D x) = φ (F.A x)
  hit : ∃ x, F.D x = 0 ∧ F.A x = 0 ∧ φ x ≠ 0

variable {θ : Dual p v}

lemma TestAt.tensor (f : F.TestAt φ) (g : E.TestAt θ)
    {ρ : Dual p (cross w v)} (du : ∀ x y, ρ (pair x y) = φ x * θ y) :
    (F.product E).TestAt ρ where
  proj := by
    suffices ρ.comp (kron F.R E.R) = ρ from DFunLike.congr_fun this
    apply by_pairs
    intro x y
    rw [ContinuousLinearMap.comp_apply,act,du,du,f.proj,g.proj]
  sign := by
    suffices ρ.comp (kron F.G E.G) = ρ from DFunLike.congr_fun this
    apply by_pairs
    intro x y
    rw [ContinuousLinearMap.comp_apply,act,du,du,f.sign,g.sign]
  edge := by
    suffices ρ.comp (weave F.D F.G E.D) = ρ.comp (weave F.A F.G E.A)
      from DFunLike.congr_fun this
    apply by_pairs
    intro x y
    simp only [ContinuousLinearMap.comp_apply,wv,map_add,du,f.edge,g.edge]
  hit := by
    obtain ⟨x,hx,hx',hu⟩ := f.hit
    obtain ⟨y,hy,hy',hv⟩ := g.hit
    refine ⟨pair x y,?_,?_,by rw [du]; exact mul_ne_zero hu hv⟩
    · change weave F.D F.G E.D (pair x y) = 0
      rw [wv,hx,hy,p0,q0,add_zero]
    change weave F.A F.G E.A (pair x y) = 0
    rw [wv,hx',hy',p0,q0,add_zero]
end Frame
end Interior
end GammaProg
end
end

/- Detect -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word
namespace Frame
variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}

variable {κ z : ℂ_[p]} {u : Sp p (cross W.w w)}

variable {φ : Dual p w} {ψ : Dual p (cross W.w w)} {c : B} {b : ℕ}

open GammaProg.Mahler
variable (f : F.TestAt φ) (g : Residue W c (Family.offset F.Y κ) φ ψ)

include f g
lemma keepG (x : Sp p (cross W.w w)) : ψ (up W F.G x) = ψ x := by
  have hc (x : Sp p w) : Family.offset F.Y κ (F.G x) = F.G (Family.offset F.Y κ x) := by
    simp only [Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.yg,map_sub,map_smul]
  have h := g.passive_edge (V:=(1:Endo p w)) hc (fun _ => rfl) f.sign
  rw [Joint.one] at h
  exact DFunLike.congr_fun h x

lemma keepR (x : Sp p (cross W.w w)) : ψ (up W F.R x) = ψ x := by
  suffices ψ.comp (up W F.R) = ψ from DFunLike.congr_fun this x
  apply by_left
  rintro ⟨a,i⟩ y
  have hk (v : Sp p w) (hv : F.R v = 0) : F.R (weight (Family.offset F.Y κ) i v) = 0 := by
    have hm (k : ℕ) : F.R (Gauge.fall (Family.offset F.Y κ) k v) = 0 := by
      induction k with
      | zero => exact hv
      | succ k ih =>
        rw [Gauge.fall_succ,map_sub,map_smul,ih,smul_zero,sub_zero]
        generalize Gauge.fall (Family.offset F.Y κ) k v = u at ih ⊢
        rw [Family.offset,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,ih,smul_zero,
          sub_zero,← F.ry,ih,map_zero,map_zero]
    rw [Mahler.weight,smul_apply,map_smul,hm,smul_zero]
  have he : φ (weight (Family.offset F.Y κ) i (F.R y)) = φ (weight (Family.offset F.Y κ) i y) := by
    rw [← sub_eq_zero,← map_sub,← map_sub,← f.proj,hk _ (by rw [map_sub,F.rr,sub_self]),map_zero]
  change ψ (up W F.R (pair (W.point a i) y)) = ψ (pair (W.point a i) y)
  rw [up_pair,g.value,g.value,he]

lemma killD (x : Sp p (cross W.w w)) : ψ (F.edge W x) = 0 := by
  have hc (x : Sp p w) : Family.offset F.Y κ (F.D x) =
      F.D (Family.offset F.Y (κ+1) x) + F.D x := by
    simp only [Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.yd,map_sub,map_smul]
    module
  have ha (x : Sp p w) : Family.offset F.Y κ (F.A x) =
      F.A (Family.offset F.Y (κ+1) x) := by
    simp only [Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.ya,map_sub,map_smul]
    module
  rw [edge,vary,sub_apply,map_sub,sub_eq_zero]
  exact DFunLike.congr_fun (g.active_edge hc ha f.edge) x

lemma killH (x : Sp p (cross W.w w)) : ψ (F.axis W κ x) = 0 := by
  rw [axis,mul_apply_eq_comp,keepR f g]
  exact DFunLike.congr_fun g.horizontal x

lemma hitD : ∃ x, F.edge W x = 0 ∧ ψ x ≠ 0 := by
  obtain ⟨x,hd,ha,hx⟩ := f.hit
  refine ⟨pair (W.point (some c) 0) x,?_,?_⟩
  · rw [edge,vary,sub_apply,up_pair,lin_pair,hd,ha,q0,q0,sub_zero]
  rw [g.value,ite_eq_left rfl,weight_zero]
  exact hx

omit f g
lemma whirl (L : W.Loop (p^b)) (hs : W.Separated) (hinj : Function.Injective L.f)
    (g : Residue W c (Family.offset F.Y κ) φ ψ) :
    ψ.comp (kron L.turn (1 : Endo p w)) = ψ := by
  have hi (d : B) (h : W.z d = 1) : d = c := by
    by_contra hd
    have ht := hs _ _ hd
    rw [g.center,h,sub_self,norm_zero] at ht
    exact zero_ne_one ht
  have he (d : B) : L.f d = c ↔ d = c := by
    have hc : L.f c = c := hi _ (by rw [L.step,g.center,one_pow])
    exact ⟨fun h => hinj (h.trans hc.symm),fun h => by rw [h,hc]⟩
  apply by_left
  rintro ⟨a,i⟩ y
  change ψ (kron L.turn (1:Endo p w) (pair (W.point a i) y)) = ψ (pair (W.point a i) y)
  rw [act,L.on_point,one_apply_eq_self,g.value,g.value]
  cases a <;> simp [he]

theorem detects [Fintype B] (L : W.Loop (p^b)) (hs : W.Separated) (hinj : Function.Injective L.f)
    (h : F.Morph (p^b) X.atPoint) (k : X.Covariant (p^b) (Family.offset F.Y κ))
    (f : F.TestAt φ) (g : Residue W c (Family.offset F.Y κ) φ ψ) (he : X.Eigen φ z) :
    (wheel L h k).Detect z⁻¹ ψ where
  eigen x := by
    change ψ (L.lap X x) = _
    rw [L.unveil,mul_apply_eq_comp,← ContinuousLinearMap.comp_apply ψ (kron L.turn _),
      whirl L hs hinj g,inv_inv]
    exact DFunLike.congr_fun (g.eigen k he) x
  hit := hitD f g
  sign := keepG f g
  proj := keepR f g
  vanish := killD f g
  axis := killH f g
end Frame
end Interior
end GammaProg
end
end

/- Poles -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {z : ℂ_[p]} {m : ℤ}

lemma AtOrder.entire {F : PS ℂ_[p]} {n : ℕ} (h : AtOrder F z n) :
    IsPadicEntire p (fun i => PowerSeries.coeff i F) := by
  obtain ⟨a,h₁,_,rfl⟩ := h
  have he := (isPadicEntire_coeff_oneSubInvX_pow z n).mul h₁
  rwa [reassemble] at he

lemma Value.finite {S : ℝ} {s : ℕ} (h : Value z (fun j => (T j:ℂ_[p])) m)
    (hi : IntegralTrace T) (hs : 1 ≤ S) (hg : Orbit.Growth S s T) :
    ∃ (r : Finset ℂ_[p]) (a b : ℂ_[p] → ℕ), PowerData T r a b := by
  obtain ⟨F,G,X,Y,u,v,hf,hg',hu,hv,ht,_⟩ := h
  obtain ⟨a,ha⟩ := hi
  have hz : IsZeta (fun i => (T i : ℂ_[p])) (PowerSeries.mk (fun k => (a k : ℂ_[p]))) := by
    have hi := ha.map (algebraMap ℚ ℂ_[p])
    have hx : PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.mk (fun n => (a n : ℚ))) =
        PowerSeries.mk (fun n => (a n : ℂ_[p])) := by
      ext n
      rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk,map_intCast]
    simpa only [hx,map_intCast] using hi

  have he : PowerSeries.mk (fun k => (a k:ℂ_[p])) * F = G := by
    apply zeta_eq (hz.mul hf) hg'
    intro i hi
    exact (sub_eq_iff_eq_add.mp (ht i hi).symm).symm
  obtain ⟨C,hC,hg⟩ := pure_growth hs hg
  have hc (n : ℕ) : |(a n : ℝ)| ≤ C^n := by
    simpa only [PowerSeries.coeff_mk,Rat.cast_intCast] using arch_zeta ha hg n
  have h0 : PowerSeries.coeff 0 F = 1 := by simpa using hf.1
  obtain ⟨_,_,hQ,hF⟩ := borel_dwork_rational a C hC hc _ _ hv.entire hu.entire h0
    (by rw [reassemble,reassemble,he])
  exact of_rational ha hQ hF

theorem Value.pole (ι : ℂ_[p] ≃+* ℂ) {S : ℝ} {s : ℕ}
    (h : Value z (fun j => (T j:ℂ_[p])) m) (hm : m ≠ 0) (hz : z ≠ 0)
    (hi : IntegralTrace T) (hs : 1 ≤ S) (hg : Orbit.Growth S s T) :
    ‖ι z‖ ≤ S^(s+1) := by
  obtain ⟨r,a,b,hd⟩ := h.finite hi hs hg
  have ht := hd.value one_ne_zero hz
  simp only [one_pow,one_mul,div_one] at ht
  have he := h.unique hz ht
  have hr : z ∈ r := by
    by_contra h'
    exact hm (he.trans (by simp [diffAt,massAt,h']))
  apply hd.poles ι (by linarith) hg hr
  by_contra! hu
  exact hm (he.trans (by simp [diffAt,massAt,hr,hu]))

end GammaProg.Freq
namespace GammaProg.Interior.Wheel
open Freq
variable {p : ℕ} [Fact p.Prime] {I : Type} {w : I → PosReal} {q z : ℂ_[p]}
    (U : Wheel p w q) {D : ℕ} {ζ : ℂ_[p]}

def raw (j : ℕ) := (q^j-1) * ((U.face false).trace j - (U.face true).trace j)

def gain (x : ℂ_[p]) := U.increase (q*x) - U.increase x

lemma raw_value (c : ℂ_[p]) (hc : c ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0) :
    Value z (fun j => c^j * U.raw j) (U.gain (c*z⁻¹)) := by
  have h := (dilated_block (U.face false) (U.face true) (c*q) hz).sub
    (dilated_block (U.face false) (U.face true) c hz)
  rw [show (z/(c*q)) = (q*(c*z⁻¹))⁻¹ by field_simp,
      show (z/c) = (c*z⁻¹)⁻¹ by field_simp] at h
  simp only [signedCount,inv_inv] at h
  refine h.congr fun i _ => ?_
  rw [raw,mul_pow]
  ring

lemma geom (D : ℕ) (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ D) (hd : 1 ≤ D)
    (hq : q ≠ 0) (hz : z ≠ 0) :
    Value z (fun j => if D ∣ j then (D:ℂ_[p]) * U.raw j else 0)
      (∑ i ∈ range D, U.gain (ζ^i*z⁻¹)) := by
  refine (Value.sum (s:=range D) (fun i _ =>
    U.raw_value (ζ^i) (pow_ne_zero _ (hζ.ne_zero (by omega))) hq hz)).congr fun j _ => ?_
  rw [← sum_mul,Orbit.geometric_cycle hζ]
  split <;> simp

def sumRaw {K : Type} [Fintype K] (V : K → Wheel p w q) (D j : ℕ) :=
  if D ∣ j then (D:ℂ_[p]) * ∑ k, (V k).raw j else 0

theorem pole {K : Type} [Fintype K] [Nonempty K] (V : K → Wheel p w q)
    (hd : 1 ≤ D) (hq : q ≠ 0) (hz : z ≠ 0)
    (h : ∀ k, ∀ y : ℂ_[p], ‖y‖ = ‖z⁻¹‖ → (V k).Vacant y ∧ (V k).Faithful (q*y))
    (hit : ∀ k, ∃ φ, (V k).Detect z⁻¹ φ)
    {T : ℕ → ℤ} (he : ∀ j, 1 ≤ j → sumRaw V D j = (T j:ℂ_[p]))
    (ι : ℂ_[p] ≃+* ℂ) {S : ℝ} {s : ℕ} (hi : IntegralTrace T) (hs : 1 ≤ S)
    (hg : Orbit.Growth S s T) : ‖ι z‖ ≤ S^(s+1) := by
  let _ : NeZero D := ⟨by omega⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] D
  have hζ' : ‖ζ‖ = 1 := by
    have hh : ‖ζ‖ ^ D = 1 := by rw [← norm_pow,hζ.pow_eq_one,norm_one]
    rcases lt_trichotomy ‖ζ‖ 1 with ht|ht|ht
    · exact (ne_of_lt (pow_lt_one₀ (norm_nonneg ζ) ht (NeZero.ne D)) hh).elim
    · exact ht
    exact (ne_of_gt (one_lt_pow₀ ht (NeZero.ne D)) hh).elim
  have hh (i : ℕ) : ‖ζ^i*z⁻¹‖ = ‖z⁻¹‖ := by rw [norm_mul,norm_pow,hζ',one_pow,one_mul]
  have hm (k : K) : ∑ i ∈ range D, (V k).gain (ζ^i*z⁻¹) < 0 := by
    refine sum_neg' (fun i _ => ?_) ⟨0,mem_range.mpr hd,?_⟩
    · have ht := h k _ (hh i)
      exact sub_nonpos.mpr (grows hq (mul_ne_zero (pow_ne_zero _ (hζ.ne_zero (NeZero.ne D)))
        (inv_ne_zero hz)) ht.1 ht.2)
    rw [pow_zero,one_mul]
    obtain ⟨φ,hφ⟩ := hit k
    exact sub_neg.mpr (grows_strict hq (inv_ne_zero hz) (h k _ rfl).1 (h k _ rfl).2 hφ)
  have hw := Value.sum (s:=univ) (fun k _ => (V k).geom D ζ hζ hd hq hz)
  have hn := sum_neg (s:=univ) (fun k _ => hm k) univ_nonempty
  refine Value.pole ι (hw.congr ?_) hn.ne hz hi hs hg
  intro j hj
  rw [← he j hj,sumRaw]
  split <;> simp [*,Finset.mul_sum]
end Wheel
end Interior
end GammaProg
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Terminal
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word

variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}
  {κ z : ℂ_[p]} {φ : Dual p w} {θ : Dual p v}

namespace Wheel
variable {q : ℂ_[p]} (U : Wheel p w q)

lemma raw_eq (n : ℕ) (hn : 1 ≤ n) :
    U.raw n = (q^n-1) * nuclearTrace (U.G * U.R * U.T^n) := by
  have he : U.cut false - U.cut true = U.G * U.R := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sub_apply,cut_val,cut_val,mul_apply_eq_comp]
    simp only [sign,ite_true,Bool.false_eq_true,ite_false,one_smul,neg_smul]
    module
  have hh (b : Bool) : (U.face b).op ^ n = U.cut b * U.T^n := Projected.pow (A:=U.slice b) hn
  rw [raw,Block.trace,Block.trace,hh,hh,← he,sub_mul (U.cut false)]
  exact congrArg ((q^n-1)* ·) (nuclearTrace_sub
    ((U.nuc.pow hn).comp_left (U.cut false)) ((U.nuc.pow hn).comp_left (U.cut true))).symm
end Wheel

variable (X)

def finalMap (D : Endo p w) : Family p w A where
  ex := X.ex
  op i := D * X.op i
  nu i := (X.nu i).comp_left _

lemma finalPoint (D : Endo p w) (a : ℂ_[p]) :
    (finalMap X D).atPoint a = D * X.atPoint a := by
  simp only [finalMap,Family.atPoint,Finset.mul_sum,mul_smul_comm]

lemma finalGlobal (D : Endo p w) (W : Window p B) :
    (finalMap X D).global W Q = up W D * X.global W Q := by
  simp only [finalMap,Family.global,up,Finset.mul_sum,Joint.mul,one_mul]

variable [Fintype B] (L : W.Loop Q) {n : ℕ}
lemma finalTrace {K : Type} [Fintype K] (D : Endo p w)
    (hn : 0 < n) (hf : ∀ b, (L.f^[n]) b = b) (h : W.Size (Q^n)) (f : K → ℂ_[p])
    (orth : ∀ a : ℕ, ∑ x, f x ^ a = if Q^n-1 ∣ a then ((Q^n:ℕ):ℂ_[p])-1 else 0) :
    (((Q^n:ℕ):ℂ_[p])-1) * nuclearTrace (up W D * L.lap X ^ n) =
      ∑ x, nuclearTrace (D * X.sampled Q (f x) n) -
      ∑ b, nuclearTrace (D * X.sampled Q (W.z b) n) := by
  obtain ⟨M,hM,G,hg,ht⟩ := L.expand X hn
  rw [L.rep n hn hf] at hg
  change G.global W (Q^n) = _ at hg
  simpa only [finalGlobal,finalPoint,ht,hg] using (finalMap G D).measure W h f orth

def signed (F : Frame p w) (X : Family p w A) (Q : ℕ) (n : ℕ) (a : ℂ_[p]) :=
  nuclearTrace (F.G * F.R * X.sampled Q a n)

variable {X}

theorem raw_trace {K : Type} [Fintype K] (m : F.Morph Q X.atPoint)
    (k : X.Covariant Q (Family.offset F.Y κ)) (hn : 0 < n) (hf : ∀ b, (L.f^[n]) b = b)
    (h : W.Size (Q^n)) (f : K → ℂ_[p])
    (orth : ∀ a : ℕ, ∑ x, f x ^ a = if Q^n-1 ∣ a then ((Q^n:ℕ):ℂ_[p])-1 else 0) :
    (Frame.wheel L m k).raw n = ∑ x, signed F X Q n (f x) - ∑ b, signed F X Q n (W.z b) := by
  rw [Wheel.raw_eq _ n hn]
  have hh := finalTrace X L (F.G * F.R) hn hf h f orth
  rw [Nat.cast_pow] at hh
  change ((Q:ℂ_[p])^n-1) * nuclearTrace (up W F.G * up W F.R * L.lap X ^ n) = _
  have he : up W F.G * up W F.R = up W (F.G * F.R) := by rw [up,up,Joint.mul,one_mul];rfl
  rw [he]
  exact hh

lemma signed_twist (F : Frame p w) (X : Family p w A) (Q n r : ℕ) (x : ℂ_[p]) :
    signed F (X.twist r) Q n x = x ^ Family.turns Q r n * signed F X Q n x := by
  rw [signed,signed,Family.twist_sampled,mul_smul_comm,nuclearTrace_smul]

lemma signed_mul (F : Frame p w) (E : Frame p v) (Q n : ℕ) (hn : 1 ≤ n)
    (X : Family p w A) (Y : Family p v C) (x : ℂ_[p]) :
    signed (F.product E) (X.pairWith Y) Q n x = signed F X Q n x * signed E Y Q n x := by
  change nuclearTrace (kron F.G E.G * kron F.R E.R * (X.pairWith Y).sampled Q x n) = _
  rw [Family.sampled_pair,Joint.mul,Joint.mul]
  exact Joint.trace ((X.sampled_nuclear Q x hn).comp_left _) ((Y.sampled_nuclear Q x hn).comp_left _)

end Interior
end GammaProg
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Amplify
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word

variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}
  {κ z : ℂ_[p]} {φ : Dual p w} {θ : Dual p v}

namespace Frame
variable {k n b l j : ℕ}

lemma tensor (s : F.Prepared) (m : F.Morph Q X.atPoint) (k : X.Covariant Q F.Y)
    (f : F.TestAt φ) (he : X.Eigen φ z) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (J : Type) (v : J → PosReal) (C : Type) (_ : Fintype C) (E : Frame p v)
      (Y : Family p v C) (θ : Dual p v),
      E.Prepared ∧ E.Morph Q Y.atPoint ∧ Y.Covariant Q E.Y ∧
      E.TestAt θ ∧ Y.Eigen θ (z^r) ∧ ∀ (x : ℂ_[p]) (n : ℕ), 0 < n →
        signed E Y Q n x = signed F X Q n x ^ r := by
  induction r,hr using Nat.le_induction with
  | base =>
    refine ⟨I,w,A,inferInstance,F,X,φ,s,m,k,f,?_,fun x n _ => (pow_one _).symm⟩
    rwa [pow_one]
  | succ r hr ih =>
    obtain ⟨J,v,C,hC,E,Y,θ,hs,hm,hk,hf,hg,ht⟩ := ih
    obtain ⟨ρ,hρ⟩ := dual_pair θ φ
    refine ⟨J × I,cross v w,C × A,inferInstance,E.product F,Y.pairWith X,ρ,hs.prod s,
      hm.tensor m,hk.product k,hf.tensor f hρ,?_,fun x n hn => ?_⟩
    · have hv : ρ.comp ((Y.pairWith X).atPoint 1) = (z^(r+1)) • ρ := by
        apply by_pairs
        intro x y
        rw [ContinuousLinearMap.comp_apply,Family.at_pair,act,hρ,hg,he,smul_apply,hρ,smul_eq_mul,
          pow_succ]
        ring
      exact fun x => DFunLike.congr_fun hv x
    rw [signed_mul _ _ _ _ hn,ht x n hn,pow_succ]

lemma Morph.stack {M : ℕ} {Y : Family p w C}
    (m : F.Morph Q X.atPoint) (h : F.Morph M Y.atPoint) :
    F.Morph (Q*M) (X.stack Y Q).atPoint where
  edge a y := by
    rw [Family.at_stack,mul_apply_eq_comp,mul_apply_eq_comp,m.edge,pow_mul,← teichLift_pow,h.edge]
  sign a y := by
    rw [Family.at_stack,mul_apply_eq_comp,mul_apply_eq_comp,m.sign,← teichLift_pow,h.sign]
  proj a y := by
    rw [Family.at_stack,mul_apply_eq_comp,mul_apply_eq_comp,m.proj,← teichLift_pow,h.proj]

lemma enlarge (m : F.Morph Q X.atPoint) (h : X.Covariant Q F.Y) (he : X.Eigen φ z)
    (hk : 1 ≤ k) : ∃ (C : Type) (_ : Fintype C) (Y : Family p w C),
      F.Morph (Q^k) Y.atPoint ∧ Y.Covariant (Q^k) F.Y ∧ Y.Eigen φ (z^k) ∧
      ∀ x, Y.atPoint x = X.sampled Q x k := by
  induction k,hk using Nat.le_induction with
  | base =>
    refine ⟨A,inferInstance,X,?_,?_,?_,fun x => ?_⟩
    · rwa [pow_one]
    · rwa [pow_one]
    · rwa [pow_one]
    rw [Family.sampled,Family.sampled,pow_zero,pow_one,mul_one]
  | succ k hk ih =>
    obtain ⟨C,hC,Y,hm,hh,hz,ht⟩ := ih
    refine ⟨C × A,inferInstance,Y.stack X (Q^k),by rw [pow_succ];exact hm.stack m,
      by rw [pow_succ];exact hh.stack h,fun x => ?_,fun x => ?_⟩
    · rw [Family.at_stack,one_pow,mul_apply_eq_comp,he,hz,pow_succ',mul_assoc]
    rw [Family.at_stack,ht,Family.sampled]

lemma sample_add (X : Family p w A) (x : ℂ_[p]) (Q k n : ℕ) :
    X.sampled Q x (k+n) = X.sampled Q (x^(Q^k)) n * X.sampled Q x k := by
  induction n with
  | zero => rw [Nat.add_zero,Family.sampled,one_mul]
  | succ n ih =>
    rw [← Nat.add_assoc,Family.sampled,ih,Family.sampled,
      pow_add,← pow_mul,mul_assoc]

lemma sample_power {Y : Family p w C} (h : ∀ x, Y.atPoint x = X.sampled Q x k) (n : ℕ) (x : ℂ_[p]) :
    Y.sampled (Q^k) x n = X.sampled Q x (k*n) := by
  induction n with
  | zero => rw [Nat.mul_zero,Family.sampled,Family.sampled]
  | succ n ih =>
    rw [Family.sampled,h,ih,Nat.mul_succ,sample_add,← pow_mul]

def Safe (F : Frame p w) (l : ℕ) := ∀ a : ℕ, 0 < a → a < l → ∀ j : ℕ,
  ¬ F.action.HasEigenvalue ((a:ℂ_[p])/l-j)

lemma Prepared.prime (s : F.Prepared) :
    ∃ l : ℕ, p < l ∧ l.Prime ∧ F.Safe l := by
  have hf := s.base
  exact Avoid.many F.action.finite_hasEigenvalue p

lemma multiple (b : ℕ) (hb : 1 ≤ b) (hl : p < l) (hp : l.Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ l ∣ p^(b*k)-1 := by
  let _ : Fact l.Prime := ⟨hp⟩
  have hpos := (Fact.out : p.Prime).pos
  have hu : (p:ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hpos hl
  refine ⟨l-1,by have := hp.two_le; omega,?_⟩
  have he : ((p:ZMod l)^(b*(l-1))) = 1 := by
    rw [mul_comm,pow_mul,ZMod.pow_card_sub_one_eq_one hu,one_pow]
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ hpos),Nat.cast_one,Nat.cast_pow,
    he,sub_self]

abbrev TwistSet (l : ℕ) := ↥(Ico 1 l)

def idx (Q l : ℕ) (a : TwistSet l) := (Q-1)/l * a.val

lemma twist_ok (L : W.Loop Q) (h : X.Covariant Q F.Y)
    (hl : 0 < l) (hd : l ∣ Q-1) (a : TwistSet l) :
    (X.twist (idx Q l a)).Covariant Q (Family.offset F.Y ((a.val:ℂ_[p])/l)) := by
  obtain ⟨hx,he⟩ := Avoid.realize (Window.Loop.dummy W) L.size hl hd a.val
  exact h.twist hx he

def Pass (F : Frame p w) (X : Family p w A) (Q l : ℕ) (z : ℂ_[p]) (W : Window p B) :=
  ∀ a : TwistSet l, F.Check (X.twist (idx Q l a)) W z⁻¹ ∧
    F.Check (X.twist (idx Q l a)) W ((Q:ℂ_[p])*z⁻¹)

lemma Prepared.approve (s : F.Prepared) (X : Family p w A) (Q l : ℕ) (z : ℂ_[p]) :
    Available fun f : Scene p => F.Pass X Q l z f.W :=
  Available.all _ fun a => (s.control (X.twist (idx Q l a)) z⁻¹).joint
    (s.control (X.twist (idx Q l a)) ((Q:ℂ_[p])*z⁻¹))

lemma Check.norm_eq {y : ℂ_[p]} (h : F.Check X W z) (he : ‖y‖ = ‖z‖) :
    F.Check X W y := by
  obtain ⟨P,ε,hε,hm,hg,hs⟩ := h.limit
  exact ⟨h.small,h.powers,P,ε,hε,by rw [norm_pow,he,← norm_pow];exact hm,hg,hs⟩

variable [Fintype B] (L : W.Loop (p^b))
    (m : F.Morph (p^b) X.atPoint) (h : X.Covariant (p^b) F.Y)
    (hl : l.Prime) (hd : l ∣ p^b-1)

def collection (L : W.Loop (p^b)) (m : F.Morph (p^b) X.atPoint) (h : X.Covariant (p^b) F.Y)
    (hl : l.Prime) (hd : l ∣ p^b-1) (a : TwistSet l) :=
  wheel L (m.twist (idx (p^b) l a)) (twist_ok L h hl.pos hd a)

lemma collection_test (hs : W.Separated) (hp : F.Pass X (p^b) l z W) (hz : z ≠ 0)
    (ha : F.Safe l) (a : TwistSet l) (y : ℂ_[p]) (hy : ‖y‖ = ‖z⁻¹‖) :
    (collection L m h hl hd a).Vacant y ∧
    (collection L m h hl hd a).Faithful (((p^b:ℕ):ℂ_[p])*y) := by
  have hn : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne (norm_ne_zero_iff.mpr (inv_ne_zero hz)))
  have hq : ((p^b:ℕ):ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact ⟨vacant L _ _ hs ((hp a).1.norm_eq hy) hn,
    faithful L _ _ hs ((hp a).2.norm_eq (by rw [norm_mul,norm_mul,hy])) (mul_ne_zero hq hn)
      (ha a.val (mem_Ico.mp a.property).1 (mem_Ico.mp a.property).2)⟩

lemma collection_hit (hs : W.Separated) (hi : Function.Injective L.f) {c : B} (hc : W.z c = 1)
    (hb : 0 < b) (hf : F.TestAt φ) (he : X.Eigen φ z) (hz : z ≠ 0) (a : TwistSet l) :
    ∃ ψ, (collection L m h hl hd a).Detect z⁻¹ ψ := by
  have hk := twist_ok L h hl.pos hd a
  obtain ⟨ψ,hr⟩ := hk.lift (he.twist _) hz hb hc
  exact ⟨ψ,detects L hs hi _ hk hf hr (he.twist _)⟩

def amp (F : Frame p w) (X : Family p w A) (Q l n : ℕ) (x : ℂ_[p]) :=
  ∑ a : TwistSet l, signed F (X.twist (idx Q l a)) Q n x

lemma amp_eval (F : Frame p w) (X : Family p w A) (hq : 1 < Q) (hl : l.Prime)
    (hd : l ∣ Q-1) {x : ℂ_[p]} (hx : x^(Q^n-1) = 1) :
    amp F X Q l n x =
      ((if x^((Q^n-1)/l) = 1 then (l:ℂ_[p]) else 0)-1) * signed F X Q n x := by
  have he := Avoid.order Q l hq hd n
  have hv : (Q^n-1)/l = Family.turns Q ((Q-1)/l) n := by
    rw [he,Nat.mul_div_cancel_left _ hl.pos]
  have hh : (x^((Q^n-1)/l))^l = 1 := by
    rw [← pow_mul,Nat.div_mul_cancel (show l ∣ Q^n-1 from ⟨_,he⟩),hx]
  rw [amp,← (Avoid.average hh).resolve_right hl.ne_zero,sum_mul,← Finset.sum_attach (Ico 1 l)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ht : Family.turns Q (idx Q l a) n = (Q^n-1)/l*a.val := by
    simp only [idx,hv,Family.turns,Finset.sum_mul,mul_assoc]
  rw [signed_twist,ht,pow_mul]

end Frame
end Interior
end GammaProg
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Witt
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Orbit
variable {p : ℕ} [Fact p.Prime] {T U : ℕ → ℤ} {n k d : ℕ}
namespace PeriodicSum

lemma initial_segments (h : ∀ N, ∃ V, PeriodicSum V ∧ ∀ j, 0 < j → j ≤ N → V j = T j) :
    PeriodicSum T := by
  have he (N) : ∃ u : ℕ → ℤ, ∀ i : ℕ, 0 < i → i ≤ N →
      ∑ j ∈ i.divisors, (j:ℤ) * u j = T i := by
    obtain ⟨V,⟨u,hu⟩,hv⟩ := h N
    exact ⟨u,fun i hi hi' => (hu i hi).trans (hv i hi hi')⟩
  choose u hu using he
  have hc (i) (hi : 0 < i) (m n) (hm : i ≤ m) (hn : i ≤ n) : u m i = u n i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have ha := (hu m i hi hm).trans (hu n i hi hn).symm
      have hv : i ∈ i.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hi.ne'⟩
      have ht : ∑ j ∈ i.divisors.erase i, (j:ℤ)*u m j =
          ∑ j ∈ i.divisors.erase i, (j:ℤ)*u n j := by
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨hj,hj'⟩ := mem_erase.mp hj
        have hd := (Nat.mem_divisors.mp hj').1
        have hl := Nat.le_of_dvd hi hd
        rw [ih j (lt_of_le_of_ne hl hj) (Nat.pos_of_dvd_of_pos hd hi) (hl.trans hm) (hl.trans hn)]
      rw [← add_sum_erase _ _ hv,← add_sum_erase i.divisors (fun j => (j:ℤ)*u n j) hv,ht] at ha
      exact mul_left_cancel₀ (by exact_mod_cast hi.ne' : (i:ℤ) ≠ 0) (add_right_cancel ha)
  refine ⟨fun i => u i i,fun i hi => ?_⟩
  rw [← hu i i hi le_rfl]
  refine sum_congr rfl fun j hj => ?_
  have hd := (Nat.mem_divisors.mp hj).1
  exact congrArg ((j:ℤ)* ·) (hc j (Nat.pos_of_dvd_of_pos hd hi) j i le_rfl (Nat.le_of_dvd hi hd))

def pulse (d j : ℕ) : ℤ := if d ∣ j then d else 0

lemma pulse_ok (d : ℕ) : PeriodicSum (pulse d) := by
  refine ⟨fun j => if j=d then 1 else 0,fun i hi => ?_⟩
  simp [pulse,mul_ite,Finset.sum_ite_eq',Nat.mem_divisors,hi.ne']

lemma pulse_mul (d k : ℕ) : PeriodicSum (fun i => pulse d i * pulse k i) := by
  refine ((pulse_ok (Nat.lcm d k)).mult (Nat.gcd d k)).congr fun i hi => ?_
  simp only [pulse,Nat.lcm_dvd_iff]
  by_cases hd : d ∣ i <;> by_cases hk : k ∣ i <;>
    simp [hd,hk] <;> exact_mod_cast Nat.gcd_mul_lcm d k

lemma expand (h : PeriodicSum T) (N : ℕ) :
    ∃ u : ℕ → ℤ, ∀ i : ℕ, 0 < i → i ≤ N → ∑ j ∈ Icc 1 N,u j * pulse j i = T i := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u,fun i hi hn => ?_⟩
  have he : i.divisors = (Icc 1 N).filter fun j => j ∣ i := by
    ext j
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun ⟨hd,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hi,(Nat.le_of_dvd hi hd).trans hn⟩,hd⟩,
      fun h => ⟨h.2,hi.ne'⟩⟩
  rw [← hu i hi,he,sum_filter]
  simp only [pulse,mul_ite,mul_zero,mul_comm]

lemma prod (h : PeriodicSum T) (g : PeriodicSum U) : PeriodicSum (fun i => T i * U i) := by
  apply initial_segments
  intro N
  obtain ⟨u,hu⟩ := h.expand N
  obtain ⟨v,hv⟩ := g.expand N
  refine ⟨_,PeriodicSum.sum (Icc 1 N) (fun j i =>
    ∑ k ∈ Icc 1 N,(u j*v k)*(pulse j i * pulse k i)) (fun j _ =>
      PeriodicSum.sum _ _ (fun k _ => (pulse_mul j k).mult _)),?_⟩
  intro i hi hN
  rw [← hu i hi hN,← hv i hi hN,sum_mul]
  simp only [mul_sum,mul_mul_mul_comm (u _) (v _)]

lemma raise (h : PeriodicSum T) (k : ℕ) : PeriodicSum (fun i => T i ^ k) := by
  induction k with
  | zero => exact (pulse_ok 1).congr (by intro i _;simp [pulse])
  | succ k ih => exact (ih.prod h).congr fun i _ => (pow_succ _ _).symm

def delay (k : ℕ) (T : ℕ → ℤ) (i : ℕ) := if k ∣ i then (k:ℤ) * T (i/k) else 0

lemma shift (h : PeriodicSum T) (hk : 0 < k) : PeriodicSum (delay k T) := by
  apply initial_segments
  intro N
  obtain ⟨u,hu⟩ := h.expand N
  refine ⟨_,PeriodicSum.sum (Icc 1 N) (fun j i => u j * pulse (k*j) i)
    (fun j _ => (pulse_ok _).mult _),?_⟩
  intro i hi hn
  unfold delay
  split
  · rename_i hd
    rw [← hu _ (Nat.div_pos (Nat.le_of_dvd hi hd) hk) ((Nat.div_le_self _ _).trans hn),mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold pulse
    have he : j ∣ i/k ↔ k*j ∣ i := by rw [Nat.dvd_div_iff_mul_dvd hd]
    by_cases hj : k*j ∣ i <;> simp [he,hj] <;> ring
  rename_i hd
  exact sum_eq_zero fun j _ => by
    rw [pulse,ite_eq_right (fun h => hd (dvd_trans (dvd_mul_right _ _) h)),mul_zero]

lemma integral (h : PeriodicSum T) : IntegralTrace T := by
  obtain ⟨u,hu⟩ := h
  let W (a : ℕ → ℕ) (n : ℕ) : ℤ := ∑ i ∈ n.divisors, (i:ℤ) * a i
  have hw (a) : IntegralTrace (W a) := by
    apply integral_zeta
    refine ⟨a,fun n hn => ?_⟩
    unfold W
    rw [← sum_filter]
    suffices n.divisors = (Icc 1 n).filter (fun i => i ∣ n) from congrArg (fun t : Finset ℕ => ∑ i ∈ t, (i:ℤ)*a i) this
    ext i
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun ⟨d,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos d hn,Nat.le_of_dvd hn d⟩,d⟩,fun e => ⟨e.2,by omega⟩⟩
  apply ((hw (fun n => (u n).toNat)).sub (hw (fun n => (-u n).toNat))).congr
  intro n hn
  dsimp only [W]
  rw [← hu n hn,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub,show ((u i).toNat:ℤ) - ((-u i).toNat:ℤ) = u i by omega]

open Function

lemma by_orbit {X : Type} (F : X → X) (V : ℕ → Finset X)
    (h : ∀ n, 1 ≤ n → ∀ x, x ∈ V n ↔ IsPeriodicPt F n x) (a : ℕ → X → ℤ)
    (hf : ∀ n, 1 ≤ n → ∀ x ∈ V n, ∀ j, a n (F^[j] x) = a n x)
    (hp : ∀ k, 1 ≤ k → ∀ x ∈ V k, PeriodicSum (fun i => a (k*i) x)) :
    PeriodicSum (fun n => ∑ x ∈ V n, a n x) := by
  apply initial_segments
  intro N
  let S := ((Icc 1 N).biUnion V).image (periodicOrbit F)
  have ht (c : Cycle X) (hc : c ∈ S) :
      PeriodicSum (fun n => ∑ x ∈ (V n).filter (fun y => periodicOrbit F y = c), a n x) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    obtain ⟨m,hm,hx⟩ := mem_biUnion.mp hx
    have hper := (h m (mem_Icc.mp hm).1 x).mp hx
    let k := minimalPeriod F x
    have hk : 0 < k := hper.minimalPeriod_pos (mem_Icc.mp hm).1
    have hu := minimalPeriod_pos_iff_mem_periodicPts.mp hk
    have hxx : x ∈ primitiveSet F V k := (primitive_iff F V h hk x).mpr rfl
    apply ((hp k hk x (mem_filter.mp hxx).1).shift hk).congr
    intro n hn
    have hr (y : X) (hy : periodicOrbit F y = periodicOrbit F x) :
        minimalPeriod F y = k := by
      have hd := congrArg Cycle.length hy
      rwa [periodicOrbit_length,periodicOrbit_length] at hd
    let A := (V n).filter (fun y => periodicOrbit F y = periodicOrbit F x)
    have hb : (∑ y ∈ A, a n y) = ∑ _y ∈ A, a n x := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      have hy' := (h n hn y).mp hy
      have hy'' := self_mem_periodicOrbit (minimalPeriod_pos_iff_mem_periodicPts.mp
        (hy'.minimalPeriod_pos hn))
      rw [he,mem_periodicOrbit_iff hu] at hy''
      obtain ⟨j,rfl⟩ := hy''
      apply hf n hn x _ j
      rw [h n hn,isPeriodicPt_iff_minimalPeriod_dvd]
      change k ∣ n
      rw [← hr _ he]
      exact hy'.minimalPeriod_dvd
    rw [hb,sum_const,nsmul_eq_mul,delay]
    split
    · rename_i hd
      have he : A = (primitiveSet F V k).filter (fun y => periodicOrbit F y = periodicOrbit F x) := by
        ext y
        rw [mem_filter,mem_filter,h n hn,primitive_iff F V h hk,isPeriodicPt_iff_minimalPeriod_dvd]
        exact ⟨fun H => ⟨hr _ H.2,H.2⟩,fun H => ⟨H.1.symm ▸ hd,H.2⟩⟩
      rw [he,orbit_card F V h hk _ (mem_image_of_mem _ hxx),Nat.mul_div_cancel' hd]
    rename_i hd
    have he : A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact hd ((hr _ he) ▸ ((h n hn y).mp hy).minimalPeriod_dvd)
    rw [he,card_empty,Nat.cast_zero,zero_mul]
  refine ⟨_,PeriodicSum.sum S (fun c n =>
    ∑ x ∈ (V n).filter (fun y => periodicOrbit F y = c), a n x) ht,?_⟩
  intro i hi hn
  exact sum_fiberwise_of_maps_to (fun x hx =>
    mem_image_of_mem _ (mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨hi,hn⟩,hx⟩)) _

end PeriodicSum
end Orbit
end GammaProg
end
end
