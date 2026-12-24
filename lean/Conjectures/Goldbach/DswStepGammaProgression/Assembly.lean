import Conjectures.Goldbach.DswStepGammaProgression.Nine
import Mathlib
import Conjectures.Goldbach.DswStepGammaProgression.Actual

/- TrivialTrace -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Principal
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ}

omit [Fintype K] [DecidableEq K] in
lemma one_nonroot {E : Type} [Field E] [Algebra K E] [Module.Finite K E]
    {x : E} (hx : aeval x g ≠ 0) :
    (1 : MulChar (AdjoinRoot g) ℂ) (AdjoinRoot.mk g (orbitPoly K x)) = 1 := by
  apply MulChar.one_apply
  rw [mk_unit_iff,orbitPoly]
  apply IsCoprime.pow_left
  apply (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).coprime_iff_not_dvd.mpr
  rintro ⟨u,hu⟩
  exact hx (by rw [hu,map_mul,minpoly.aeval,zero_mul])

lemma shift_bound (hg : g.Monic) {E : Type} [Field E] [Fintype E] [Algebra K E]
    [Module.Finite K E] (he : Module.finrank K E = n) :
    ‖psi (g := g) 1 n - (Fintype.card K : ℂ)^n‖ ≤ g.natDegree := by
  let A := (g.map (algebraMap K E)).roots.toFinset
  have ha : A.card ≤ g.natDegree :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [natDegree_map]))
  have hq : (Fintype.card K : ℂ)^n = ∑ _x : E, (1:ℂ) := by
    symm
    rw [sum_const,nsmul_eq_mul,card_univ,Module.card_eq_pow_finrank (K:=K),he,
      Nat.cast_pow,mul_one]
  rw [psi_orbit _ he,hq,← sum_sub_distrib]
  have hh (x : E) (hx : x ∉ A) : aeval x g ≠ 0 := by
    intro hz
    exact hx (Multiset.mem_toFinset.mpr ((mem_roots (map_ne_zero hg.ne_zero)).mpr
      (by rwa [IsRoot.def,eval_map])))
  rw [← sum_subset (subset_univ A) (fun x _ hx => sub_eq_zero.mpr (one_nonroot (hh x hx)))]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun x _ => ?_)).trans ?_)
  · by_cases hu : IsUnit (AdjoinRoot.mk g (orbitPoly K x))
    · simp [MulChar.one_apply hu]
    rw [MulChar.map_nonunit _ hu]
    simp
  rw [nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr ha

theorem principal_shift (hg : g.Monic) (hn : 1 ≤ n) :
    ‖psi (g := g) 1 n - (Fintype.card K : ℂ)^n‖ ≤ g.natDegree := by
  obtain ⟨p, hchar, b, hp, hq⟩ := FiniteField.card' K
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero n := ⟨by omega⟩
  let E := FiniteField.Extension K p n
  let _ := Fintype.ofFinite E
  exact shift_bound (E := E) hg (FiniteField.finrank_extension K p n)

def L (g : K[X]) (n : ℕ) : ℂ := charCoeff (g := g) 1 n

lemma stable (hg : g.Monic) (hn : g.natDegree ≤ n) :
    L g n = (Fintype.card K : ℂ)^(n-g.natDegree) * (phi g : ℂ) := by
  let _ := quotientFintype hg
  let t := AdjoinRoot.mk g
  let f := (1 : MulChar (AdjoinRoot g) ℂ)
  have aux (x : AdjoinRoot g) :
      (∑ y ∈ (mon n).filter (fun y => t y = x), f (t y)) =
        (Fintype.card K : ℂ)^(n-g.natDegree) * f x := by
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
    have ht : ((mon n).filter fun y => t y = AdjoinRoot.mk g a) = progression n g a := by
      ext y
      rw [mem_filter,progression,mem_sel,AdjoinRoot.mk_eq_mk]
    rw [ht]
    calc
      _ = ∑ _y ∈ progression n g a, f (AdjoinRoot.mk g a) := by
        refine sum_congr rfl fun y hy => ?_
        exact congrArg f (AdjoinRoot.mk_eq_mk.mpr (mem_sel.mp hy).2)
      _ = _ := by rw [sum_const,nsmul_eq_mul,progression_card hg hn,Nat.cast_pow]
  have he : (∑ x, f x) = (phi g : ℂ) := by
    rw [← Equiv.sum_comp (mk_monic_equiv hg)]
    change (∑ i ∈ (mon g.natDegree).attach, (fun y => f (t y)) i.val) = _
    rw [sum_attach (mon g.natDegree) (fun y => f (t y))]
    unfold phi unitsAt
    rw [← sum_boole]
    exact sum_congr rfl fun x _ => by
      by_cases hu : IsCoprime x g
      · rw [ite_eq_left hu]; exact MulChar.one_apply (mk_unit_iff.mpr hu)
      rw [ite_eq_right hu]; exact MulChar.map_nonunit f (mt mk_unit_iff.mp hu)
  unfold L charCoeff
  rw [← sum_fiberwise (mon n) t,sum_congr rfl (fun x _ => aux x),← mul_sum,he]
end Principal
end GammaProg
end
end

/- PrincipalPoly -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Principal
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ}

def u (g : K[X]) : ℕ → ℂ
  | 0 => L g 0
  | i+1 => L g (i+1) - Fintype.card K * L g i

def poly (g : K[X]) : ℂ[X] := ∑ k ∈ range (g.natDegree+1), C (u g k) * X^k

lemma u_zero (g : K[X]) : u g 0 = 1 := RH.coeff_zero _

lemma u_vanish (hg : g.Monic) (hn : g.natDegree < n) : u g n = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [u,stable hg hn.le,stable hg (by omega),show n+1-g.natDegree=n-g.natDegree+1 by omega,
      pow_succ']
    ring

lemma poly_coeff (hg : g.Monic) (k : ℕ) : (poly g).coeff k = u g k := by
  simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  split
  · rfl
  · exact (u_vanish hg (by omega)).symm

lemma diff_convolution (g : K[X]) (f : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ Icc 1 (n+1), f k * u g (n+1-k)) =
    (∑ k ∈ Icc 1 (n+1), f k * L g (n+1-k)) -
      Fintype.card K * ∑ k ∈ Icc 1 n, f k * L g (n-k) := by
  rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),add_sub_right_comm,
    mul_sum,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk' := (mem_Icc.mp hk).2
  rw [show n+1-k=n-k+1 by omega,u]
  ring
  rw [Nat.sub_self,u]

lemma geometric (q : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ Icc 1 (n+1), q^k * f (n+1-k)) =
      q*f n + q * ∑ k ∈ Icc 1 n, q^k * f (n-k) := by
  rw [← add_sum_erase _ _ (show 1 ∈ Icc 1 (n+1) from mem_Icc.mpr (by omega)),
    pow_one,Nat.add_sub_cancel,mul_sum]
  congr 1
  symm
  refine sum_bij (fun k _ => k+1) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_erase,mem_Icc] at *
    omega
  · intro k _ j _ he
    omega
  · intro k hk
    simp only [mem_erase,mem_Icc] at hk
    exact ⟨k-1,mem_Icc.mpr (by omega),by omega⟩
  intro k _
  rw [Nat.add_sub_add_right,pow_succ',mul_assoc]

lemma shifted_newton (g : K[X]) (n : ℕ) :
    (∑ k ∈ Icc 1 (n+1), (psi (g := g) 1 k - (Fintype.card K : ℂ)^k) * u g (n+1-k)) =
      ((n+1 : ℕ) : ℂ) * u g (n+1) := by
  simp only [sub_mul,sum_sub_distrib]
  rw [diff_convolution,diff_convolution,geometric]
  rw [u]
  unfold L
  rw [tw_log_derivative,tw_log_derivative]
  push_cast
  ring

theorem bound_roots (hg : g.Monic) :
    ∃ r ≤ g.natDegree, ∃ α : Fin r → ℂ,
      poly g = ∏ i, eulerFactor (α i) ∧ ∀ i, ‖α i‖ ≤ 1 := by
  obtain ⟨r,hr,α,he⟩ := factor_polynomial ((poly_coeff hg 0).trans (u_zero g))
  have hd : r ≤ g.natDegree := by
    rw [hr,Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun n hn => (poly_coeff hg n).trans (u_vanish hg hn)
  refine ⟨r,hd,α,he,?_⟩
  have h (n : ℕ) (hn : 1 ≤ n) :
      psi (g := g) 1 n - (Fintype.card K : ℂ)^n = powers α n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => omega
      | succ n =>
        have hm := newton_identity he n
        simp only [poly_coeff hg] at hm
        rw [← shifted_newton,sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),
          Nat.sub_self,u_zero,mul_one,mul_one] at hm
        have ht (k : ℕ) (hk : k ∈ Icc 1 n) :
            (psi (g := g) 1 k - (Fintype.card K : ℂ)^k) * u g (n+1-k) =
            powers α k * u g (n+1-k) := by
          rw [mem_Icc] at hk
          rw [ih k (by omega) hk.1]
        rw [sum_congr rfl ht] at hm
        exact (add_left_cancel hm).symm
  apply ray_poles (le_refl 1) (Nat.cast_nonneg g.natDegree) (by norm_num)
  intro s hs
  rw [one_mul,← h s hs,one_pow,mul_one]
  exact principal_shift hg hs
end Principal
end GammaProg
end
end

/- Smooth -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Principal
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ}

lemma formal (hg : g.Monic) :
    (poly g : PowerSeries ℂ) = PowerSeries.mk (L g) *
      (eulerFactor (Fintype.card K) : PowerSeries ℂ) := by
  ext n
  rw [Polynomial.coeff_coe,poly_coeff hg]
  cases n with
  | zero =>
    simp [u,eulerFactor,Polynomial.coe_sub,Polynomial.coe_mul,mul_sub,← mul_assoc]
  | succ n =>
    rw [u,factor_step,PowerSeries.coeff_mk,PowerSeries.coeff_mk,mul_comm]

lemma smooth (hg : g.Monic) :
    ∃ f : PowerSeries ℂ,
      PowerSeries.mk (mob (g := g) 1) = f * (eulerFactor (Fintype.card K) : PowerSeries ℂ) ∧
      ∀ k, ‖PowerSeries.coeff k f‖ ≤ Nat.multichoose g.natDegree k := by
  have hi : PowerSeries.mk (mob (g := g) 1) * PowerSeries.mk (L g) = 1 := by
    ext n
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one]
    simp only [PowerSeries.coeff_mk,L,convolution]
  have hn : PowerSeries.constantCoeff (poly g : PowerSeries ℂ) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,poly_coeff hg,u_zero]
    exact one_ne_zero
  let f := (poly g : PowerSeries ℂ)⁻¹
  have hf : f * (poly g : PowerSeries ℂ) = 1 := PowerSeries.inv_mul_cancel _ hn
  refine ⟨f,?_,fun k => ?_⟩
  · rw [formal hg,mul_left_comm] at hf
    calc
      _ = PowerSeries.mk (mob (g := g) 1) * (PowerSeries.mk (L g) *
          (f * (eulerFactor (Fintype.card K) : PowerSeries ℂ))) := by rw [hf,mul_one]
      _ = _ := by rw [← mul_assoc,hi,one_mul]
  obtain ⟨r,hr,α,he,hα⟩ := bound_roots hg
  rw [he] at hf
  have h := reciprocal_bound α zero_le_one hα univ f hf k
  rw [one_pow,mul_one,card_univ,Fintype.card_fin] at h
  exact h.trans (Nat.cast_le.mpr (multi_le hr k))

lemma multi_step (hm : 1 ≤ m) (n : ℕ) :
    Nat.multichoose m n ≤ Nat.multichoose m (n+1) := by
  obtain _|m := m
  · omega
  rw [Nat.multichoose_succ_succ]
  omega

lemma mob_principal (hg : g.Monic) (hm : 1 ≤ g.natDegree) (k : ℕ) :
    ‖mob (g := g) 1 k‖ ≤ (1 + (Fintype.card K : ℝ)) * Nat.multichoose g.natDegree k := by
  obtain ⟨f,hf,h⟩ := smooth hg
  rw [← PowerSeries.coeff_mk (f := mob (g := g) 1),hf]
  cases k with
  | zero =>
    have hh : PowerSeries.coeff 0 (f * (eulerFactor (Fintype.card K) : PowerSeries ℂ)) =
        PowerSeries.coeff 0 f := by
      simp [eulerFactor,Polynomial.coe_sub,Polynomial.coe_mul,mul_sub,← mul_assoc]
    rw [hh]
    exact (h 0).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by simp))
  | succ k =>
    rw [factor_step,add_mul,one_mul]
    refine (norm_sub_le _ _).trans (add_le_add (h _) ?_)
    rw [norm_mul,Complex.norm_natCast,mul_comm]
    exact mul_le_mul_of_nonneg_left ((h k).trans (Nat.cast_le.mpr (multi_step hm k)))
      (Nat.cast_nonneg _)
end Principal
end GammaProg
end
end

/- Totient -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Principal
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ}

lemma weighted (g : K[X]) (n : ℕ) :
    (∑ k ∈ range (n+1), u g k * (Fintype.card K : ℂ)⁻¹ ^ k) =
      L g n * (Fintype.card K : ℂ)⁻¹ ^ n := by
  induction n with
  | zero => simp [u]
  | succ n ih =>
    have hq : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [sum_range_succ,ih,u,pow_succ']
    linear_combination -L g n * (Fintype.card K : ℂ)⁻¹ ^ n * (mul_inv_cancel₀ hq)

lemma phi_eval (hg : g.Monic) :
    (poly g).eval (Fintype.card K : ℂ)⁻¹ =
      (phi g : ℂ) * (Fintype.card K : ℂ)⁻¹ ^ g.natDegree := by
  rw [poly,eval_finsetSum]
  simp_rw [eval_mul,eval_C,eval_pow,eval_X]
  rw [weighted,stable hg le_rfl,Nat.sub_self,pow_zero,one_mul]

lemma norm_phi (hg : g.Monic) :
    ‖(poly g).eval (Fintype.card K : ℂ)⁻¹‖ =
      (phi g : ℝ) * (Fintype.card K : ℝ)⁻¹ ^ g.natDegree := by
  rw [phi_eval hg,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,Complex.norm_natCast]

lemma factor_lower {q z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - ‖q‖⁻¹ ≤ ‖(eulerFactor z).eval q⁻¹‖ := by
  rw [eulerFactor,eval_sub,eval_one,eval_mul,eval_C,eval_X]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_one,norm_mul,norm_inv]
  gcongr
  exact mul_le_of_le_one_left (by positivity) hz

theorem phi_lower (hg : g.Monic) :
    ((Fintype.card K : ℝ)-1)^g.natDegree ≤ (phi g : ℝ) := by
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hp := zero_lt_one.trans_le hq
  have hi : 0 ≤ 1-q⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hq)
  obtain ⟨r,hr,α,he,hα⟩ := bound_roots hg
  apply le_of_mul_le_mul_right _ (show 0 < q⁻¹^g.natDegree by positivity)
  rw [← norm_phi hg,he,eval_prod,norm_prod,← mul_pow,sub_mul,mul_inv_cancel₀ hp.ne',one_mul]
  refine (pow_le_pow_of_le_one hi (by simp [inv_nonneg.mpr hp.le]) hr).trans ?_
  refine le_trans (b := ∏ _i : Fin r, (1-q⁻¹)) (by simp) ?_
  exact prod_le_prod₀ (fun _ _ => hi) fun i _ => by
    simpa only [Complex.norm_natCast] using factor_lower (q := (Fintype.card K : ℂ)) (hα i)

lemma u_bound (hg : g.Monic) (k : ℕ) : ‖u g k‖ ≤ g.natDegree.choose k := by
  obtain ⟨r,hr,α,he,hα⟩ := bound_roots hg
  have h := factor_bound α zero_le_one hα univ k
  rw [one_pow,mul_one,card_univ,Fintype.card_fin,← he,poly_coeff hg] at h
  exact h.trans (Nat.cast_le.mpr (Nat.choose_le_choose _ hr))
end Principal
end GammaProg
end
end

/- Tail -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Principal
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ}

lemma tail (hg : g.Monic) (hd : d < g.natDegree) :
    ‖L g d‖ * (Fintype.card K : ℝ)⁻¹ ^ d ≤
      (phi g : ℝ) * (Fintype.card K : ℝ)⁻¹ ^ g.natDegree +
      2^g.natDegree * (Fintype.card K : ℝ)⁻¹ ^ (d+1) := by
  let q : ℝ := Fintype.card K
  let f := fun k => u g k * (Fintype.card K : ℂ)⁻¹ ^ k
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hp := zero_lt_one.trans_le hq
  have e : L g d * (Fintype.card K : ℂ)⁻¹ ^ d + ∑ k ∈ Ico (d+1) (g.natDegree+1), f k =
      (poly g).eval (Fintype.card K : ℂ)⁻¹ := by
    rw [← weighted,sum_range_add_sum_Ico f (by omega),phi_eval hg]
    unfold f
    rw [weighted,stable hg le_rfl,Nat.sub_self,pow_zero,one_mul]
  have h := norm_sub_le ((poly g).eval (Fintype.card K : ℂ)⁻¹)
    (∑ k ∈ Ico (d+1) (g.natDegree+1), f k)
  rw [← eq_sub_of_add_eq e,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,norm_phi hg] at h
  refine h.trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  calc
    _ ≤ ∑ k ∈ Ico (d+1) (g.natDegree+1), (g.natDegree.choose k : ℝ) * q⁻¹^(d+1) := by
      refine sum_le_sum fun k hk => ?_
      rw [show f k = u g k * (Fintype.card K : ℂ)⁻¹ ^ k from rfl,
        norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
      exact mul_le_mul (u_bound hg k) (pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ hq) (mem_Ico.mp hk).1) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,← Nat.cast_sum]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (sum_le_sum_of_subset (show Ico (d+1) (g.natDegree+1) ⊆
        range (g.natDegree+1) from fun k hk => mem_range.mpr (mem_Ico.mp hk).2)).trans
        (Nat.sum_range_choose _).le

lemma tail_clear {q x y z : ℝ} (hq : 0 < q) (hd : d < m)
    (h : x * q⁻¹ ^ d ≤ y * q⁻¹ ^ m + z * q⁻¹ ^ (d+1)) :
    q*x ≤ y * q⁻¹ ^ (m-1-d) + z := by
  apply le_of_mul_le_mul_right _ (show 0 < q⁻¹^(d+1) by positivity)
  rw [add_mul,mul_assoc y,← pow_add,show m-1-d+(d+1)=m by omega,
    pow_succ',← mul_assoc (q*x),mul_right_comm q x,mul_inv_cancel₀ hq.ne',one_mul]
  rw [pow_succ'] at h
  exact h

theorem principal_bound (hg : g.Monic) (hd : d < g.natDegree) :
    (Fintype.card K : ℝ) * ‖L g d‖ ≤
      (phi g : ℝ) * (Fintype.card K : ℝ)⁻¹ ^ (g.natDegree-1-d) + 2^g.natDegree :=
  tail_clear (by positivity) hd (tail hg hd)
end Principal
end GammaProg
end
end

/- Multi -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Principal
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ}

lemma split_multi (m r s : ℕ) :
    Nat.multichoose m (r+s) ≤ Nat.multichoose m r * Nat.multichoose m s := by
  induction m generalizing s with
  | zero => cases s <;> simp [← Nat.add_assoc]
  | succ m ih =>
    induction s with
    | zero => simp
    | succ s hi =>
      rw [← Nat.add_assoc,Nat.multichoose_succ_succ, Nat.multichoose_succ_succ m s,mul_add]
      refine Nat.add_le_add ?_ hi
      rw [Nat.add_assoc]
      exact (ih (s+1)).trans (Nat.mul_le_mul_right _ (multi_le (Nat.le_succ m) r))

lemma mono_ratio (t r : ℕ) (hr : r ≤ t) :
    (t+r).choose r ≤ 4^r * t.choose r := by
  induction t,hr using Nat.le_induction with
  | base =>
    rw [Nat.choose_self,mul_one,← two_mul]
    exact (Nat.choose_le_choose _ (Nat.le_succ (2*r))).trans (Nat.choose_middle_le_pow _)
  | succ t ht hi =>
    have h1 : (t+r+1)*(t+1-r) ≤ (t+1)*(t+1) := by
      have hx := Nat.sub_add_cancel (by omega : r ≤ t+1)
      nlinarith
    have h2 := Nat.mul_le_mul hi h1
    rw [← mul_assoc,Nat.choose_mul_succ_eq,show t+r+1-r=t+1 by omega] at h2
    rw [show t+1+r=t+r+1 by omega]
    apply le_of_mul_le_mul_right _ (show 0 < t+1-r by omega)
    apply le_of_mul_le_mul_right _ (show 0 < t+1 by omega)
    rw [mul_assoc (4^r) _ (t+1-r),← Nat.choose_mul_succ_eq]
    simpa only [mul_comm,mul_assoc,mul_left_comm] using h2

lemma multi_budget (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ) :
    Nat.multichoose (t+1) (t+1+s-d) ≤
      4^(t-d) * t.choose d * Small.B t s := by
  rw [show t+1+s-d=t-d+(s+1) by omega]
  refine (split_multi _ _ _).trans (Nat.mul_le_mul ?_ ?_)
  · rw [Nat.multichoose_eq,show t+1+(t-d)-1=t+(t-d) by omega,← Nat.choose_symm hd]
    exact mono_ratio _ _ (by omega)
  rw [Nat.multichoose_eq,Small.B]
  exact Nat.choose_le_choose _ (by omega)
end Principal
end GammaProg
end
end

/- Average -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Principal
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ}

lemma absorb {q x y : ℝ} {r : ℕ} (hq : 9 ≤ q) (hx : 0 ≤ x)
    (hy : (q-1)^m ≤ y) (hr : r < m)
    (h : q*x ≤ y*q⁻¹^r + 2^m) : x*(1+q)*4^r ≤ (25/18)*y := by
  have hp : 0 < q := by linarith
  have hy' : 0 ≤ y := le_trans (pow_nonneg (by linarith) _) hy
  have hh : q⁻¹^r*4^r ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by rw [inv_mul_le_iff₀ hp]; linarith)
  have he : 2^m * (4:ℝ)^r * 4 ≤ y := by
    calc
      _ = 2^m * (4:ℝ)^(r+1) := by rw [pow_succ,mul_assoc]
      _ ≤ 2^m * (4:ℝ)^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
      _ ≤ _ := by rw [← mul_pow]; exact (pow_le_pow_left₀ (by norm_num) (by linarith) _).trans hy
  have h1 : q*x*4^r ≤ y*5/4 := by
    apply (mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 4^r by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_left hh hy',he]
  have h2 : x*(1+q)*4^r ≤ 10/9 * (q*x*4^r) := by
    have ht : 1+q ≤ (10/9)*q := by linarith
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ x*4^r by positivity)]
  linarith

lemma product_bound {q x y z V U : ℝ} {r : ℕ}
    (hx : 0 ≤ x) (hV : 0 ≤ V) (hq : 0 ≤ q)
    (h1 : x*(1+q)*4^r ≤ (25/18)*y) (h2 : z ≤ (1+q)*U) (hu : U ≤ 4^r * V) :
    x*z ≤ (25/18*V)*y := by
  calc
    _ ≤ x*((1+q)*(4^r*V)) := mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left hu (by positivity))) hx
    _ = x*(1+q)*4^r*V := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h1 hV).trans_eq (by ring)

lemma total_eq (hd : d ≤ n) (g : K[X]) :
    |total n d g| = ‖L g d‖ * ‖mob (g := g) 1 (n-d)‖ := by
  have hw := trivial_char (g := g) (a := 1) isCoprime_one_left n d
  rw [phase,map_one,Ring.inverse_one,map_one,one_mul,tw_eq _ hd] at hw
  rw [← norm_mul,L,hw,Complex.norm_real,Real.norm_eq_abs]

theorem mean_bound (hg : g.Monic) (he : g.natDegree = t+1) (ht : 1 ≤ t)
    (hd : d ≤ t) (hq : 9 ≤ Fintype.card K) (s : ℕ) :
    |mean (t+1+s) d g| ≤ 25/18 * ((t.choose d : ℝ) * Small.B t s) := by
  have hq' : (9:ℝ) ≤ Fintype.card K := by exact_mod_cast hq
  have hh := absorb hq' (norm_nonneg (L g d)) (phi_lower hg)
    (show g.natDegree-1-d < g.natDegree by omega) (principal_bound hg (by omega))
  have hz := mob_principal hg (by omega) (t+1+s-d)
  rw [he,Nat.add_sub_cancel] at hh
  rw [he] at hz
  rw [mean,abs_div,abs_of_pos (show 0 < (phi g : ℝ) from Nat.cast_pos.mpr (phi_pos hg)),
    div_le_iff₀ (Nat.cast_pos.mpr (phi_pos hg)),total_eq (by omega)]
  refine product_bound (norm_nonneg _) (by positivity) (Nat.cast_nonneg _) hh hz ?_
  rw [← mul_assoc]
  exact_mod_cast multi_budget ht hd s
end Principal
end GammaProg
end
end

/- Positive -/
section
open Finset
open scoped Classical
namespace GammaProg.Ranks

variable {b m N d s t n : ℕ}

/-- Positive expansion for the coefficient obtained by dividing the binomial
series by the linear factor for the marked variable. -/
def P (b N d s : ℕ) : ℕ :=
  ∑ j ∈ range (d+1), (b-j).choose (d-j) * (N-j+s).choose s

lemma P_zero (b N s : ℕ) : P b N 0 s = (N+s).choose s := by simp [P]

lemma remove (b N d s : ℕ) :
    P (b+1) (N+1) (d+1) s = (b+1).choose (d+1) * (N+1+s).choose s + P b N d s := by
  rw [P,P,sum_range_succ']
  simp only [Nat.add_sub_add_right,Nat.sub_zero]
  rw [add_comm]

lemma initial (hd : d ≤ b) (N : ℕ) : P b N d 0 = (b+1).choose d := by
  induction d generalizing b N with
  | zero => simp [P_zero]
  | succ d ih =>
    cases b with
    | zero => omega
    | succ b =>
      have he : P (b+1) N (d+1) 0 = P (b+1) (N+1) (d+1) 0 := by simp [P]
      rw [he,remove,ih (by omega),Nat.choose_zero_right,mul_one]
      conv_rhs => rw [Nat.choose_succ_succ]
      rw [add_comm]

lemma adjacent (hd : d+1 ≤ b) (hn : b ≤ N) (s : ℕ) :
    P b N (d+1) (s+1) + P b N d s = (b+1).choose (d+1) * (N+(s+1)).choose (s+1) := by
  induction d generalizing b N with
  | zero =>
    obtain _|b := b
    · omega
    obtain _|N := N
    · omega
    rw [remove,P_zero,P_zero,Nat.choose_succ_succ (b+1) 0,Nat.choose_zero_right]
    rw [show N+1+(s+1)=N+(s+1)+1 by omega,show N+1+s=N+(s+1) by omega,
      Nat.choose_succ_succ (N+(s+1)) s]
    ring
  | succ d ih =>
    obtain _|b := b
    · omega
    obtain _|N := N
    · omega
    have hx := ih (b := b) (N := N) (by omega) (by omega)
    rw [remove,remove,Nat.choose_succ_succ (b+1) (d+1)]
    rw [show N+1+(s+1)=N+(s+1)+1 by omega,show N+1+s=N+(s+1) by omega,
      Nat.choose_succ_succ (N+(s+1)) s]
    nlinarith

lemma upper (hd : d ≤ b) (hn : b ≤ N) (s : ℕ) :
    P b N d s ≤ (b+1).choose d * (N+s).choose s := by
  cases s with
  | zero => exact (initial hd N).le.trans (by simp)
  | succ s =>
    cases d with
    | zero => simp [P_zero]
    | succ d => exact (Nat.le_add_right _ _).trans (adjacent hd hn s).le

lemma edge (hn : b ≤ N) (s : ℕ) :
    P b N b s + (N-b+s).choose (s+1) = (N+s+1).choose (s+1) := by
  induction b generalizing N with
  | zero =>
    rw [P_zero,Nat.sub_zero,Nat.choose_succ_succ]
  | succ b ih =>
    obtain _|N := N
    · omega
    rw [remove,Nat.choose_self,one_mul,Nat.add_sub_add_right,add_assoc,ih (by omega),
      Nat.choose_succ_succ (N+1+s),show N+1+s=N+s+1 by omega]
end Ranks
end GammaProg
end

/- Alternating -/
section
open Finset
open scoped Classical
namespace GammaProg.Ranks

variable {b m N d s t n : ℕ}

def alt (m N d s : ℕ) : ℤ :=
  ∑ j ∈ range (d+1), (-1:ℤ)^(d-j) * m.choose j * (N+s-d+j).choose N

lemma alt_start (m : ℕ) (hd : d ≤ N) :
    alt m N d 0 = m.choose d := by
  rw [alt,sum_range_succ]
  have hz : (∑ j ∈ range d, (-1:ℤ)^(d-j) * m.choose j *
      (N+0-d+j).choose N) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have := mem_range.mp hj
    rw [Nat.choose_eq_zero_of_lt (by omega : N+0-d+j < N),Nat.cast_zero,mul_zero]
  rw [hz,Nat.sub_self,pow_zero,one_mul,Nat.add_zero,Nat.sub_add_cancel hd,
    Nat.choose_self,Nat.cast_one,mul_one,zero_add]

lemma alt_step (m N d s : ℕ) (hh : d ≤ N) :
    alt m N (d+1) (s+1) + alt m N d s = (m.choose (d+1) : ℤ) * (N+(s+1)).choose N := by
  rw [alt,sum_range_succ,alt,add_right_comm,← sum_add_distrib]
  have hz (j : ℕ) (hj : j ∈ range (d+1)) :
      (-1:ℤ)^(d+1-j) * m.choose j * (N+(s+1)-(d+1)+j).choose N +
      (-1:ℤ)^(d-j) * m.choose j * (N+s-d+j).choose N = 0 := by
    have := mem_range.mp hj
    rw [show d+1-j=d-j+1 by omega,pow_succ,show N+(s+1)-(d+1)=N+s-d by omega]
    ring
  rw [sum_eq_zero hz,zero_add,Nat.sub_self,pow_zero,one_mul,Nat.sub_add_cancel (by omega)]

lemma alt_eq (hd : d ≤ b) (hn : b ≤ N) (s : ℕ) :
    alt (b+1) N d s = (P b N d s : ℤ) := by
  induction d generalizing s with
  | zero =>
    simp [alt,P_zero,Nat.choose_symm_of_eq_add (show N+s=N+s from rfl)]
  | succ d ih =>
    cases s with
    | zero => rw [alt_start _ (by omega),initial hd]
    | succ s =>
      have hx := alt_step (b+1) N d s (by omega)
      rw [ih (by omega),Nat.choose_symm_of_eq_add (show N+(s+1)=N+(s+1) from rfl)] at hx
      have hy := congrArg (Nat.cast : ℕ → ℤ) (adjacent hd hn s)
      rw [Nat.cast_add,Nat.cast_mul] at hy
      exact add_right_cancel (hx.trans hy.symm)

def correction (m d s : ℕ) := if d+1=m then (m-1+s).choose (m-1) else 0

def first (m d s : ℕ) :=
  if d < m then P (m-1) (2*m-2) d s - correction m d s else 0

lemma enough (hd : d < m) (s : ℕ) : correction m d s ≤ P (m-1) (2*m-2) d s := by
  unfold correction
  split
  · next he =>
    subst m
    unfold P
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _)
      (show 0 ∈ range (d+1) from mem_range.mpr (by omega)))
    simp only [Nat.add_sub_cancel,Nat.sub_zero,Nat.choose_self,one_mul]
    rw [Nat.choose_symm_of_eq_add (show d+s=d+s from rfl)]
    exact Nat.choose_le_choose _ (by omega)
  exact Nat.zero_le _

theorem first_exact (hd : d < m) (s : ℕ) :
    (first m d s : ℤ) = alt m (2*m-2) d s - correction m d s := by
  rw [first,ite_eq_left hd,Nat.cast_sub (enough hd s)]
  have h := alt_eq (b := m-1) (N := 2*m-2) (d := d) (by omega) (by omega) s
  rw [Nat.sub_add_cancel (by omega)] at h
  rw [h]

theorem first_upper (hm : 1 ≤ m) (d s : ℕ) :
    first m d s ≤ m.choose d * (2*m-2+s).choose s := by
  rw [first]
  split
  · next hd =>
    have h := upper (b := m-1) (N := 2*m-2) (d := d) (by omega) (by omega) s
    rw [Nat.sub_add_cancel (by omega)] at h
    exact (Nat.sub_le _ _).trans h
  exact Nat.zero_le _
end Ranks
end GammaProg
end

/- Deletion -/
section
open Finset
open scoped Classical
namespace GammaProg.Ranks

variable {b m N d s t n : ℕ}

/-- Contribution with all marks retained. At the last index this
allows for the coefficients of the inverse of the principal polynomial. -/
def keep (m d s : ℕ) :=
  if d=m then (m-1+s).choose s else P (m-1) (2*m-2) d s

def marked (m : ℕ) : ℕ → ℕ → ℕ
  | d+1, s+1 => first m d s
  | _, _ => 0

lemma first_le_keep (m d s : ℕ) : first m d s ≤ keep m d s := by
  unfold first keep
  split
  · rw [ite_eq_right (by omega)]
    exact Nat.sub_le _ _
  exact Nat.zero_le _

lemma endpoint (hm : 1 ≤ m) (s : ℕ) :
    (m-1+(s+1)).choose (s+1) + first m (m-1) s =
      (2*m-2+(s+1)).choose (s+1) := by
  have hx := edge (b := m-1) (N := 2*m-2) (by omega) s
  rw [show 2*m-2-(m-1)=m-1 by omega,show 2*m-2+s+1=2*m-2+(s+1) by omega] at hx
  have hh := enough (m := m) (d := m-1) (by omega) s
  unfold correction at hh
  rw [ite_eq_left (by omega),Nat.choose_symm_of_eq_add (show m-1+s=m-1+s from rfl)] at hh
  rw [first,ite_eq_left (by omega),correction,ite_eq_left (by omega),
    show m-1+(s+1)=m-1+s+1 by omega,Nat.choose_succ_succ (m-1+s) s,
    Nat.choose_symm_of_eq_add (show m-1+s=m-1+s from rfl)]
  rw [← hx]
  rw [add_right_comm,Nat.add_sub_of_le hh]

theorem step (hm : 1 ≤ m) (hd : d ≤ m) (s : ℕ) :
    keep m d s + marked m d s = m.choose d * (2*m-2+s).choose s := by
  by_cases he : d=m
  · subst d
    rw [keep,ite_eq_left rfl,Nat.choose_self,one_mul]
    cases s with
    | zero => cases m <;> simp [marked]
    | succ s =>
      have hx : marked m m (s+1) = first m (m-1) s := by cases m <;> first | omega | rfl
      rw [hx,endpoint hm]
  rw [keep,ite_eq_right he]
  cases d with
  | zero => simp [marked,P_zero]
  | succ d =>
    cases s with
    | zero =>
      have hz : marked m (d+1) 0 = 0 := rfl
      rw [hz,add_zero,initial (by omega),Nat.sub_add_cancel hm,Nat.choose_zero_right,mul_one]
    | succ s =>
      rw [marked,first,ite_eq_left (by omega),correction,ite_eq_right he,Nat.sub_zero,
        adjacent (by omega) (by omega),Nat.sub_add_cancel hm]

lemma hockey (N s : ℕ) :
    (∑ j ∈ range (s+1), (N+j).choose j) = (N+s+1).choose s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,ih]
    conv_rhs => rw [Nat.choose_succ_succ]
    rw [show N+(s+1)=N+s+1 by omega]

theorem full_cost (hm : 1 ≤ m) (hd : d ≤ m) (s : ℕ) :
    (∑ j ∈ range (s+2), (keep m d j + marked m d j)) =
      m.choose d * Small.B m s := by
  simp_rw [step hm hd]
  rw [← mul_sum,hockey,Small.B,show 2*m-2+(s+1)+1=2*m+s by omega]
end Ranks
end GammaProg
end

/- Geometric -/
section
open Finset
open scoped Classical
namespace GammaProg.Ranks

variable {b m N d s t n : ℕ}
variable {q R c : ℝ}

lemma telescoping (hc : 0 ≤ c) (k : ℕ) :
    (q-1) * ∑ i ∈ range (k+1), c*q^i ≤ q*(c*q^k) := by
  induction k with
  | zero => simp; linarith
  | succ k ih =>
    rw [sum_range_succ,pow_succ,mul_add]
    linarith only [ih]

lemma selected (hq : 10 ≤ q) (hR : 0 ≤ R) (hc : 0 ≤ c) {s : Finset ℕ}
    (h : ∀ k ∈ s, c*q^k ≤ R) :
    (∑ k ∈ s, c*q^k) ≤ 10/9*R := by
  rcases s.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]; positivity
  let k := s.max' he
  have hk := h k (s.max'_mem he)
  have hr : s ⊆ range (k+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (s.le_max' i hi))
  have hq' : 1 ≤ q := by linarith
  have hq0 := zero_le_one.trans hq'
  refine (sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < q-1 by linarith)
  refine (telescoping hc k).trans ((mul_le_mul_of_nonneg_left hk hq0).trans ?_)
  nlinarith

lemma grouped {I J : Type} [Fintype I] [Fintype J] (hq : 10 ≤ q) (hR : 0 ≤ R)
    (w : I → ℝ) (b : J → ℝ) (hb : ∀ j, 0 ≤ b j)
    (f : I → J) (v : I → ℕ) (hi : Function.Injective (fun i => (f i,v i)))
    (hw : ∀ i, w i = b (f i)*q^(v i)) (hl : ∀ i, w i ≤ R) :
    ∑ i, w i ≤ Fintype.card J * (10/9*R) := by
  classical
  have hs (j : J) :
      ∑ i ∈ univ.filter (fun i => f i = j), w i ≤ 10/9 * R := by
    let s := univ.filter (fun i => f i = j)
    have hx (i : I) (h : i ∈ s) : f i = j := (mem_filter.mp h).2
    have hv : Set.InjOn v s := fun i h k h' e =>
      hi (Prod.ext ((hx _ h).trans (hx _ h').symm) e)
    have he (i : I) (h : i ∈ s) : w i = b j * q^(v i) := by rw [hw,hx i h]
    rw [sum_congr (rfl : s = s) he]
    refine (sum_image (f := fun n => b j*q^n) hv).symm.le.trans ?_
    apply selected hq hR (hb j)
    intro k hk
    obtain ⟨i,his,rfl⟩ := mem_image.mp hk
    rw [← he i his]
    exact hl _
  rw [← sum_fiberwise univ f]
  refine (sum_le_sum (fun j _ => hs j)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
end Ranks
end GammaProg
end

/- Packets -/
section
open Finset
open scoped Classical
namespace GammaProg.Ranks

variable {b m N d s t n : ℕ}

/-- Before removing the constant part at the last index, bound the
whole positive contribution by the nonnegative expansion. -/
def row (m d s : ℕ) := if d < m then P (m-1) (2*m-2) d s else 0

lemma row_upper (hm : 1 ≤ m) (d s : ℕ) :
    row m d s ≤ m.choose d * (2*m-2+s).choose s := by
  rw [row]
  split
  · next hd =>
    have h := upper (b := m-1) (N := 2*m-2) (d := d) (by omega) (by omega) s
    rw [Nat.sub_add_cancel (by omega)] at h
    exact h
  exact Nat.zero_le _

def prior (m : ℕ) : ℕ → ℕ → ℕ
  | d+1, s+1 => row m d s
  | _, _ => 0

def bottom (m d s : ℕ) :=
  if d = m then (m-1+s).choose s else 0

theorem interior (hm : 1 ≤ m) (hd : d < m) (s : ℕ) :
    row m d s + prior m d s = m.choose d * (2*m-2+s).choose s := by
  rw [← step hm hd.le,row,keep,ite_eq_left hd,ite_eq_right hd.ne]
  congr 1
  cases d with
  | zero => rfl
  | succ d =>
    cases s with
    | zero => rfl
    | succ s =>
      rw [prior,marked,first,row,correction,ite_eq_right hd.ne,Nat.sub_zero]

theorem boundary (hm : 1 ≤ m) (s : ℕ) :
    prior m m (s+1) + bottom m m (s+1) =
      (2*m-2+(s+1)).choose (s+1) + bottom m m s := by
  have hx := edge (b := m-1) (N := 2*m-2) (by omega) s
  rw [show 2*m-2-(m-1)=m-1 by omega,show 2*m-2+s+1=2*m-2+(s+1) by omega] at hx
  have he : prior m m (s+1) = P (m-1) (2*m-2) (m-1) s := by
    cases m with
    | zero => omega
    | succ m => rw [prior,row,ite_eq_left (by omega),Nat.add_sub_cancel]
  rw [he,bottom,bottom,ite_eq_left rfl,ite_eq_left rfl,← hx,
    show m-1+(s+1)=m-1+s+1 by omega,Nat.choose_succ_succ (m-1+s) s]
  rw [add_comm ((m-1+s).choose s),add_assoc]

theorem aggregate (hm : 1 ≤ m) (hd : d ≤ m) (s : ℕ) :
    (∑ j ∈ range (s+1), (row m d j + prior m d j)) + bottom m d s =
      m.choose d * (2*m-2+s+1).choose s := by
  rcases hd.eq_or_lt with h|h
  · subst d
    have hn (u : ℕ) : row m m u = 0 := by simp [row]
    simp only [hn,zero_add,Nat.choose_self,one_mul]
    induction s with
    | zero =>
      have hp : prior m m 0 = 0 := by cases m <;> rfl
      simp [hp,bottom]
    | succ s ih =>
      rw [sum_range_succ,add_assoc,boundary hm,add_left_comm,ih]
      conv_rhs => rw [Nat.choose_succ_succ]
      rw [show 2*m-2+(s+1)=2*m-2+s+1 by omega,add_comm]
  simp_rw [interior hm h]
  rw [← mul_sum,hockey,bottom,ite_eq_right h.ne,add_zero]

theorem packet_count (hm : 1 ≤ m) (hd : d ≤ m) (s : ℕ) :
    (∑ j ∈ range (s+2), (row m d j + prior m d j)) + bottom m d (s+1) =
      m.choose d * Small.B m s := by
  rw [aggregate hm hd (s+1),Small.B,show 2*m-2+(s+1)+1=2*m+s by omega]
end Ranks
end GammaProg
end

/- Transfer -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q S : ℝ}

def limit (q : ℝ) (t s d : ℕ) : ℝ :=
  2 * ((t+1).choose d : ℝ) * A t s * Real.sqrt q ^ s +
    (39/20) * t.choose d * B t s * Real.sqrt q ^ (s+1)

lemma reserve (hq : 10 ≤ q) (hs : 2 ≤ s) : 30 ≤ Real.sqrt q^(s+1) := by
  have hx : 3 ≤ Real.sqrt q := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  calc
    _ ≤ (Real.sqrt q)^3 := by
      rw [pow_succ,Real.sq_sqrt (by linarith)]
      nlinarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

lemma from_prog (hg : g.Monic) (he : g.natDegree = t+1) (ht : 1 ≤ t)
    (hd : d ≤ t) (hq : 10 ≤ Fintype.card K) (hs : 2 ≤ s)
    (h : |prog (t+1+s) d g a| ≤ limit (Fintype.card K) t s d) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  have hy := Principal.mean_bound hg he ht hd (by omega) s
  have hr := mul_le_mul_of_nonneg_left
    (reserve (show (10:ℝ) ≤ Fintype.card K by exact_mod_cast hq) hs)
    (show 0 ≤ (t.choose d : ℝ)*B t s by positivity)
  have h0 : 0 ≤ (t.choose d : ℝ)*B t s := by positivity
  rw [budget_split (by positivity) ht]
  unfold limit at h
  linarith only [abs_sub (prog (t+1+s) d g a) (mean (t+1+s) d g),h,hy,hr,h0]

lemma new_short (h0 : 0 ≤ q) (ht : 1 ≤ t) (hd : d ≤ t)
    (h : Real.sqrt q^s ≤ 39/20 * Real.sqrt q * (t+1+s-d).choose (s+1)) :
    q^s * (t+1+s).choose d ≤ limit q t s d := by
  have he : q^s = Real.sqrt q^s * Real.sqrt q^s := by
    rw [← pow_two,← pow_mul,mul_comm s,pow_mul,Real.sq_sqrt h0]
  rw [he,mul_right_comm]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  calc
    _ ≤ 39/20 * Real.sqrt q * (t+1+s-d).choose (s+1) * (t+1+s).choose d * Real.sqrt q^s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = (39/20 * Real.sqrt q^(s+1)) *
        ((t+1+s-d).choose (s+1) * ((t+1+s).choose d : ℝ)) := by rw [pow_succ]; ring
    _ ≤ (39/20 * Real.sqrt q^(s+1)) * (t.choose d * (B t s : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast select ht hd s) (by positivity)
    _ = _ := by ring

theorem short_wide (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (h : Real.sqrt (Fintype.card K)^s ≤
      39/20 * Real.sqrt (Fintype.card K) * (t+1+s-d).choose (s+1))
    (hq : 10 ≤ Fintype.card K) (hs : 2 ≤ s) (a : K[X]) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  apply from_prog hg he ht hd hq hs
  have hw := prog_trivial hg (show g.natDegree ≤ t+1+s by omega) a d
  rw [he,Nat.add_sub_cancel_left] at hw
  exact hw.trans (new_short (by positivity) ht hd h)
end Small
end GammaProg
end
end

/- Spectrum -/
section
open Finset
open scoped Classical
namespace GammaProg.Ranks

variable {b m N d s t n : ℕ}
open RH GammaProg.Small

abbrev Indices (t d s : ℕ) :=
  ((j : Fin (s+2)) × Fin (row t d j + prior t d j)) ⊕ Fin (bottom t d (s+1))

lemma count_indices (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ) :
    Fintype.card (Indices t d s) = t.choose d * B t s := by
  unfold Indices
  rw [Fintype.card_sum,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simpa only [← Fin.sum_univ_eq_sum_range] using packet_count ht hd s

lemma power_sum {r : ℕ} {z : Fin r → ℂ} {R : ℝ}
    (h : ∀ i, ‖z i‖ ≤ R) (n : ℕ) : ‖powers z n‖ ≤ r * R^n := by
  refine (norm_sum_le _ _).trans ?_
  have hh (i) (_ : i ∈ (univ : Finset (Fin r))) : ‖-(z i)^n‖ ≤ R^n := by
    rw [norm_neg,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i) _
  exact (sum_le_card_nsmul _ _ _ hh).trans_eq (by rw [nsmul_eq_mul,card_univ,Fintype.card_fin])

lemma remaining {r u : ℕ} {z : Fin r → ℂ} {w : Fin u → ℂ}
    {C R : ℝ} (hc : 0 ≤ C) (hr : 0 < R) (hz : ∀ i, ‖z i‖ ≤ R)
    (h : ∀ n, 1 ≤ n → ‖powers w n - powers z n‖ ≤ C * R^n) :
    ∀ i, ‖w i‖ ≤ R := by
  apply positive_poles (show 0 ≤ C+r by positivity) hr
  intro n hn
  have ht := (norm_add_le (powers w n - powers z n) (powers z n)).trans
    (add_le_add (h n hn) (power_sum hz n))
  rwa [sub_add_cancel,← add_mul] at ht

def spectral (q x : ℝ) (t d s : ℕ) : Prop :=
  ∃ (r u : ℕ) (z : Fin r → ℂ) (w : Fin u → ℂ),
    |x| = ‖powers w 1 - powers z 1‖ ∧
    r ≤ row (t+1) d s ∧ (∀ i, ‖z i‖ ≤ Real.sqrt q ^ s) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖powers w n - powers z n‖ ≤ C * (Real.sqrt q^(s+1))^n) ∧
    ∃ (b : Indices t d s → ℝ) (f : Fin u → Indices t d s) (v : Fin u → ℕ),
      (∀ j, 0 ≤ b j) ∧ Function.Injective (fun i => (f i,v i)) ∧
        ∀ i, ‖w i‖ = b (f i)*q^(v i)

theorem estimate {q x : ℝ} (hq : 10 ≤ q) (ht : 1 ≤ t)
    (hd : d ≤ t) (hx : spectral q x t d s) :
    |x| ≤ Small.limit q t s d := by
  obtain ⟨r,u,z,w,he,hr,hz,⟨C,hC,hg⟩,b,f,v,hb,hi,hw⟩ := hx
  have h1 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by linarith)
  have h2 := zero_lt_one.trans_le h1
  have hw' := remaining hC (pow_pos h2 _) (fun i =>
    (hz i).trans (pow_le_pow_right₀ h1 (by omega))) hg
  have hn := grouped hq (pow_pos h2 _).le (fun i => ‖w i‖) b hb f v hi hw hw'
  rw [count_indices ht hd, Nat.cast_mul] at hn
  have hl := hr.trans (row_upper (by omega) d s)
  rw [show 2*(t+1)-2=2*t by omega] at hl
  have hp : ‖powers z 1‖ ≤ ((t+1).choose d : ℝ) * A t s * Real.sqrt q^s := by
    refine (power_sum hz 1).trans ?_
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
  have hm : ‖powers w 1‖ ≤ (t.choose d : ℝ) * B t s * (10/9*Real.sqrt q^(s+1)) := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [pow_one,norm_neg] using hn
  rw [he,Small.limit]
  have h0 : 0 ≤ (t.choose d : ℝ) * B t s * Real.sqrt q^(s+1) := by positivity
  have h3 := norm_nonneg (powers z 1)
  linarith only [norm_sub_le (powers w 1) (powers z 1),hp,hm,h0,h3]
end Ranks
end GammaProg
end

/- Assembly -/
section
noncomputable section
open Polynomial Finset Equiv GammaBezoutAux
open scoped Classical
namespace GammaProg

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q : ℝ}
open GammaProg.Small

structure Middle (q : ℝ) (t s d : ℕ) : Prop where
  big : 10 ≤ q
  two : 2 ≤ s
  pos : 1 ≤ t
  deg : d ≤ t
  early : 2*s+t+3 < Real.sqrt q * (3*(t:ℝ)-1)
  late : 39/20 * Real.sqrt q * (t+1+s-d).choose (s+1) < Real.sqrt q^s

def Within : Prop :=
  ∀ (p b t s d : ℕ) [Fact p.Prime] [NeZero b], Middle ((p^b:ℕ):ℝ) t s d →
    ∀ (π : Perm (Fin (t+1))) (α β : Fin (t+1) → Bar p),
    Function.Injective α → Descent.invariant π (p^b) α → Descent.invariant π (p^b) β →
    (∀ j, β j ≠ 0) →
    |(Word.measured b (t+1+s) d π α β:ℝ)| ≤ limit (p^b:ℕ) t s d

theorem middle (hw : Within) (h : Middle (Fintype.card K) t s d)
    (hg : g.Monic) (he : g.natDegree = t+1) (hsq : Squarefree g) (ha : IsCoprime a g) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤ budget (Fintype.card K) (t+1+s) (t+1) d := by
  apply from_prog hg he h.pos h.deg (by exact_mod_cast h.big) h.two
  obtain ⟨p,b,hp,hb,f,hq⟩ := Word.embedded K
  obtain ⟨π,α,β,hi,hu,hv,hn,hw'⟩ := Word.actual_words f hq
    (show d ≤ t+1+s from le_trans h.deg (by omega)) hsq he ha
  rw [hw',hq]
  exact hw p b t s d (hq ▸ h) π α β hi hu hv hn

theorem complete_of (hw : Within) (hm : 2 ≤ m) (hn : m ≤ n) (hd : d < m)
    (hg : g ∈ mon m) (hsq : Squarefree g) (ha : IsCoprime a g) :
    |prog n d g a - mean n d g| ≤ budget (Fintype.card K) n m d := by
  by_cases hq : Fintype.card K ≤ 9
  · exact small_fields hq hm hn hd hg hsq ha
  by_cases hs : n ≤ m+1
  · exact endpoints hm hn hd hg ha hs
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  obtain _|t := m
  · omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  have ht : 1 ≤ t := by omega
  have hdt : d ≤ t := by omega
  have hqs : 10 ≤ Fintype.card K := by omega
  have hs' : 2 ≤ s := by omega
  by_cases h : Real.sqrt (Fintype.card K)*(3*(t:ℝ)-1) ≤ 2*s+t+3
  · exact long_range ht hdt hmon he hsq ha h
  by_cases hl : Real.sqrt (Fintype.card K)^s ≤
      39/20 * Real.sqrt (Fintype.card K) * (t+1+s-d).choose (s+1)
  · exact short_wide ht hdt hmon he hl hqs hs' a
  exact middle hw ⟨by exact_mod_cast hqs,hs',ht,hdt,lt_of_not_ge h,lt_of_not_ge hl⟩
    hmon he hsq ha
end GammaProg
end
end
