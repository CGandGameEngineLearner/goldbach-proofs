import Conjectures.TriangleLogSaving.Eg05.Label

open Finset OGPLongProof.High
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform
open Fourier

def rest (M W k : ℕ) (D : Finset ℕ) (n : ℕ) : ℂ :=
  if n ≤ 2*M^3 then (((actual k D n - smoothMass k D n)/(W:ℝ)^5:ℝ):ℂ) else 0

variable {M W X R N k a : ℕ} [NeZero N] {U D : Finset ℕ}

lemma rest_unit (h : Span M W) (hd : ∀ b ∈ D, 0 < b ∧ b ≤ M^6) (k n : ℕ) :
    ‖rest M W k D n‖ ≤ 1 := by
  unfold rest
  split_ifs with hn
  · rw [Complex.norm_real,Real.norm_eq_abs,sub_div]
    have hp : 1 ≤ (W:ℝ) := by exact_mod_cast h.pos
    exact trim h (actual_nonneg k D _) ((actual_small h k D hn).trans
      (pow_le_pow_right₀ hp (by decide))) (smooth_nonneg k D _)
      ((smooth_small h hd _ _).trans (pow_le_pow_right₀ hp (by decide)))
  · simp

lemma err_sum (M W k : ℕ) (U D : Finset ℕ) (z : ZMod N) :
    restrict N (err M W k U D) z = if z.val ≤ 2*M^3 then
      ∑ a ∈ U, dilate a (rest M W k D) z.val else 0 := by
  by_cases hz : z.val = 0
  · simp [restrict,cf,err,shrink,label,model,spread,segment,hz,dilate,rest,actual,smoothMass,hit]
  by_cases he : z.val ≤ 2*M^3
  · have hv : (z.val:ℤ) ∈ segment (2*M^3) := mem_Icc.mpr (by omega)
    simp only [restrict,cf,err,Pi.sub_apply,shrink,label,model,spread,ite_eq_left hv,
      Int.toNat_natCast,ite_eq_left he,sum_div,←sum_sub_distrib,Complex.ofReal_sum]
    refine sum_congr rfl fun a _ => ?_
    have ha := (Nat.div_le_self z.val a).trans he
    by_cases hd : a ∣ z.val
    · simp only [dilate,rest,ite_eq_left hd,ite_eq_left ha,sub_div]
    · simp [hd,dilate]
  · have hv : (z.val:ℤ) ∉ segment (2*M^3) := fun hu =>
      he (by exact_mod_cast (mem_Icc.mp hu).2)
    simp only [restrict,cf,err,Pi.sub_apply,shrink,label,model,spread,ite_eq_right hv,ite_eq_right he,zero_div,sub_self,Complex.ofReal_zero]

theorem err_factored (h : Span M W) (hd : ∀ b ∈ D, 0 < b ∧ b ≤ M^6)
    (hu : ∀ a ∈ U, Nat.Prime a) (k : ℕ) :
    FactorSum (2*M^3) U (restrict N (err M W k U D)) (rest M W k D) :=
  ⟨fun z => by rw [restrict,cf,Complex.norm_real,Real.norm_eq_abs]; exact (err_small h hd _ _).one _,
    rest_unit h hd k,hu,err_sum M W k U D⟩

lemma sum_hit (hk : 0 < k) (X : ℕ) (t : ZMod N) (a : ℕ) :
    ∑ n ∈ range (X+1), (hit k n:ℂ) * character t ((a:ZMod N)*n) =
      series (X/k) ((a:ZMod N)*t) k := by
  simp only [hit,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
    ite_mul,one_mul,zero_mul,←sum_filter]
  symm
  apply sum_bij (fun b _ => k*(b+1))
  · intro b hb
    have hl := (Nat.le_div_iff_mul_le hk).mp (mem_range.mp hb)
    rw [Nat.mul_comm] at hl
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),
      Nat.mul_pos hk (Nat.succ_pos _),dvd_mul_right ..⟩
  · intro i _ j _ he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hk he)
  · intro n hn
    obtain ⟨hi,hp,b,rfl⟩ := mem_filter.mp hn
    obtain _|b := b
    · simp at hp
    have hl := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Nat.mul_comm] at hl
    exact ⟨b,mem_range.mpr ((Nat.le_div_iff_mul_le hk).mpr hl),rfl⟩
  · intro b _
    rw [character,EG05.Fourier.wave]
    congr 1
    push_cast
    ring

lemma sum_gap (hk : 0 < k) (hd : ∀ b ∈ D, 0 < b) (X : ℕ) (t : ZMod N) (a : ℕ) :
    ∑ n ∈ range (X+1), ((actual k D n - smoothMass k D n : ℝ):ℂ) *
      character t ((a:ZMod N)*n) =
      ∑ b ∈ D, fluct (X/k) ((k:ZMod N)*(a:ZMod N)*t) b := by
  have he (n : ℕ) : actual k D n - smoothMass k D n =
      ∑ b ∈ D, (hit (k*b) n - (b:ℝ)⁻¹*hit k n) := by
    rw [actual,smoothMass,harmonicMass,sum_sub_distrib,←sum_mul,mul_comm (hit k n)]
  simp only [he,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
    sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
  rw [sum_hit (Nat.mul_pos hk (hd b hb)),sum_hit hk,fluct,Nat.div_div_eq_div_mul]
  have h₁ : series (X/(k*b)) ((a:ZMod N)*t) (k*b) =
      series (X/(k*b)) ((k:ZMod N)*(a:ZMod N)*t) b := by
    refine sum_congr rfl fun i _ => ?_
    rw [EG05.Fourier.wave,EG05.Fourier.wave]
    congr 1
    push_cast
    ring
  have h₂ : series (X/k) ((a:ZMod N)*t) k = series (X/k) ((k:ZMod N)*(a:ZMod N)*t) 1 := by
    refine sum_congr rfl fun i _ => ?_
    rw [EG05.Fourier.wave,EG05.Fourier.wave]
    congr 1
    push_cast
    ring
  rw [h₁,h₂,mul_assoc (k:ZMod N)]

end EG05.Uniform
end
