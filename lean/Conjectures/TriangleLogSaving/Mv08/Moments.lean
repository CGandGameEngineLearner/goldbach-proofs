import Mathlib
import Conjectures.TriangleLogSaving.Mv08.Arithmetic
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

/- SPDX-License-Identifier: Apache-2.0
   Moving Vaughan cutoffs in the three prime bands. Joint proof of MV08 and MV09.
   The two versions use disjoint namespaces for independent reuse.
-/
/- The hypothesis below is the exact type of EBMax.mob_est applied to
   the verified Davenport estimate in zzgtzsgm’s MV02. The elementary Abel
   lemma is taken from that proof (Apache-2.0). -/
namespace MvPairEight.Input02
open Finset
noncomputable def mob (m k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) / Real.log ((m*k : ℕ) : ℝ)

def Estimate : Prop := ∀ a : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ X m b : ℕ, 1025 ≤ X → 1 ≤ m → X ≤ b^12 →
    ∀ i j : ℕ, i ≤ j → j ≤ b → ∀ α : ℝ,
    ‖∑ k ∈ Finset.Ioc i j, (mob m k : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α * (k : ℝ) : ℝ) : ℂ))‖ ≤
      C * (b : ℝ) / (Real.log X)^a

lemma eb_abel {B : ℝ} {i j : ℕ} (s : ℕ → ℂ) (w : ℕ → ℝ)
    (hij : i ≤ j) (hp : ∀ t, i ≤ t → t ≤ j → ‖∑ k ∈ Ioc i t, s k‖ ≤ B)
    (hw : ∀ k, i < k → 0 ≤ w k ∧ w (k + 1) ≤ w k) :
    ‖∑ k ∈ Ioc i j, s k * (w k : ℂ)‖ ≤ B * w (i + 1) := by
  let P (t : ℕ) := ∑ k ∈ Ioc i t, s k
  let T (t : ℕ) := ∑ k ∈ Ioc i t, s k * (w k : ℂ)
  have step : ∀ t, i ≤ t → t ≤ j →
      ‖T t - P t * (w (t + 1) : ℂ)‖ ≤ B * (w (i + 1) - w (t + 1)) := by
    intro t hit
    induction t, hit using Nat.le_induction with
    | base =>
      intro _
      unfold T P
      rw [Finset.Ioc_self, sum_empty, sum_empty, zero_mul, sub_self, norm_zero, sub_self, mul_zero]
    | succ t hit ih =>
      intro htj
      have hd := sub_nonneg.mpr (hw (t + 1) (by omega)).2
      have he : T (t+1) - P (t+1) * (w (t+2) : ℂ) =
          (T t - P t * (w (t+1) : ℂ)) + P (t+1) * ((w (t+1) - w (t+2) : ℝ) : ℂ) := by
        unfold T P
        rw [sum_Ioc_succ_top hit, sum_Ioc_succ_top hit, Complex.ofReal_sub]
        ring
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
      exact (add_le_add (ih (by omega))
        (mul_le_mul_of_nonneg_right (hp _ (by omega) htj) hd)).trans_eq (by ring)
  change ‖T j‖ ≤ _
  calc
    _ ≤ ‖T j - P j * (w (j+1) : ℂ)‖ + ‖P j * (w (j+1) : ℂ)‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ B * (w (i + 1) - w (j + 1)) + B * w (j+1) := by
      have hh := (hw (j+1) (by omega)).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
      exact add_le_add (step j hij le_rfl)
        (mul_le_mul_of_nonneg_right (hp j hij le_rfl) hh)
    _ = _ := by ring

end MvPairEight.Input02

/-! ## Mertens -/
section
noncomputable section
namespace MvPairEight
open Finset Filter Real

private def v (n : ℕ) := Real.log ((4*n:ℕ):ℝ) / (n:ℝ)

private lemma v_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : v n ≤ v m := by
  have h1 : Real.exp 1 ≤ ((4*m:ℕ):ℝ) := by
    have h : (4:ℝ) ≤ ((4*m:ℕ):ℝ) := by exact_mod_cast (by omega : 4 ≤ 4*m)
    exact (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 4)).trans h
  have h2 : ((4*m:ℕ):ℝ) ≤ ((4*n:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have h := Real.log_div_self_antitoneOn h1 (h1.trans h2) h2
  change Real.log ((4*n:ℕ):ℝ) / ((4*n:ℕ):ℝ) ≤
    Real.log ((4*m:ℕ):ℝ) / ((4*m:ℕ):ℝ) at h
  unfold v
  push_cast at h ⊢
  have hm' : 0 < (m:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  field_simp at h ⊢
  linarith

/-- Undo the inverse logarithm in MV02 by summation by parts. -/
private theorem abel_mu {i j : ℕ} {B : ℝ} (hij : i ≤ j)
    (hb : ∀ t, i ≤ t → t ≤ j →
      ‖∑ k ∈ Ioc i t, (MvPairEight.Input02.mob 4 k : ℂ)‖ ≤ B) :
    |∑ k ∈ Ioc i j, mu k / (k:ℝ)| ≤ B * v (i+1) := by
  have hv (k : ℕ) (hk : i < k) : 0 ≤ v k ∧ v (k+1) ≤ v k := by
    have hu : (1:ℝ) ≤ ((4*k:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 4*k by omega)
    exact ⟨div_nonneg (Real.log_nonneg hu) (by positivity), v_anti (by omega) (by omega)⟩
  have e (k : ℕ) (hk : k ∈ Ioc i j) : (MvPairEight.Input02.mob 4 k : ℂ) * (v k : ℂ) =
      ((mu k / (k:ℝ) : ℝ) : ℂ) := by
    have hk' := (mem_Ioc.mp hk).1
    have hlog : 0 < Real.log ((4*k:ℕ):ℝ) := Real.log_pos
      (by exact_mod_cast (show 1 < 4*k by omega))
    rw [← Complex.ofReal_mul]
    congr 1
    unfold MvPairEight.Input02.mob mu v
    rw [← mul_div_assoc, div_mul_cancel₀ _ hlog.ne']
  have h := MvPairEight.Input02.eb_abel (fun k => (MvPairEight.Input02.mob 4 k : ℂ)) v hij hb hv
  rw [sum_congr rfl e, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- A summable bound for every subinterval of each dyadic block. -/
theorem mob_blocks (dav : MvPairEight.Input02.Estimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ r i j : ℕ, 2^r ≤ i → j ≤ 2^(r+1) →
    |∑ k ∈ Ioc i j, mu k / (k:ℝ)| ≤ C / ((r:ℝ)+1)^2 := by
  obtain ⟨C, hC, h⟩ := dav 3
  refine ⟨4*C, by positivity, ?_⟩
  intro r i j hi hj
  by_cases hij : i ≤ j
  swap
  · rw [Ioc_eq_empty_of_le (by omega : j ≤ i), sum_empty, abs_zero]
    positivity
  let b : ℕ := 2^(r+1)
  have hb : 2 ≤ b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_add_left 1 r)
  have hb' : 1025 ≤ b^12 := le_trans (by decide : 1025 ≤ (2:ℕ)^12) (Nat.pow_le_pow_left hb 12)
  have ha (t : ℕ) (hit : i ≤ t) (ht : t ≤ j) :
      ‖∑ k ∈ Ioc i t, (MvPairEight.Input02.mob 4 k : ℂ)‖ ≤ C*b / Real.log ((b^12:ℕ):ℝ)^3 := by
    have hg := h (b^12) 4 b hb' (by decide) le_rfl i t hit (ht.trans hj) 0
    simpa only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using hg
  have hl : (r:ℝ)+1 ≤ Real.log ((b^12:ℕ):ℝ) := by
    dsimp only [b]
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [Real.log_two_gt_d9]
  have hh : 0 < Real.log ((b^12:ℕ):ℝ) := lt_of_lt_of_le (by positivity) hl
  have hv : (b:ℝ) * v (2^r) ≤ 4 * ((r:ℝ)+1) := by
    unfold v b
    rw [show 4*(2:ℕ)^r = 2^(r+2) by rw [pow_add, mul_comm]; rfl]
    push_cast
    rw [Real.log_pow, pow_succ]
    push_cast
    field_simp
    nlinarith [Real.log_two_lt_d9]
  have hv' : v (i+1) ≤ v (2^r) := v_anti (show 0 < (2:ℕ)^r by positivity) (by omega)
  refine (abel_mu hij ha).trans ((mul_le_mul_of_nonneg_left hv' (by positivity)).trans ?_)
  rw [div_mul_eq_mul_div, mul_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hC.le) (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hl 3)).trans_eq ?_
  field_simp
end MvPairEight
end
end

/-! ## Family -/
section
noncomputable section
namespace MvPairEight
open Finset
open scoped Classical

def block (r : ℕ) : Finset ℕ := Ioc (2^r) (2^(r+1))

private theorem block_partition (u : Finset ℕ) (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Icc 1 (2^N) ∩ u, f k =
    (if 1 ∈ u then f 1 else 0) + ∑ r ∈ range N, ∑ k ∈ block r ∩ u, f k := by
  induction N with
  | zero =>
    by_cases hu : 1 ∈ u <;> simp [hu]
  | succ N ih =>
    have hl : 1 ≤ (2:ℕ)^N := show 0 < _ by positivity
    have hh : (2:ℕ)^N ≤ 2^(N+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have he : Icc 1 (2^(N+1)) ∩ u = (Icc 1 (2^N) ∩ u) ∪ (block N ∩ u) := by
      ext k
      simp only [mem_inter, mem_Icc, mem_union, block, mem_Ioc]
      grind
    have hd : Disjoint (Icc 1 (2^N) ∩ u) (block N ∩ u) := by
      rw [disjoint_left]
      intro k hk hk'
      exact not_lt.mpr (mem_Icc.mp (mem_inter.mp hk).1).2 (mem_Ioc.mp (mem_inter.mp hk').1).1
    rw [he, sum_union hd, ih, sum_range_succ, add_assoc]

private theorem invsum (N : ℕ) :
    (∑ r ∈ range N, 1 / ((r:ℝ)+1)^2) ≤ 2 - 2 / ((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    push_cast
    refine (add_le_add_left ih _).trans ?_
    field_simp
    nlinarith

/-- Bounded overlap of the windows in logarithmic scale suffices, even if the
number of windows is arbitrarily large. -/
theorem mob_family (dav : MvPairEight.Input02.Estimate) :
    ∃ D : ℝ, 0 < D ∧ ∀ (ι : Type) (s : Finset ι) (i j : ι → ℕ) (L : ℕ),
    (s.filter fun a => 1 ∈ Ioc (i a) (j a)).card ≤ L →
    (∀ r, (s.filter fun a => (block r ∩ Ioc (i a) (j a)).Nonempty).card ≤ L) →
    ∑ a ∈ s, |∑ k ∈ Ioc (i a) (j a), mu k / k| ≤ D * L := by
  obtain ⟨C,hC,h⟩ := mob_blocks dav
  refine ⟨1+2*C, by positivity, ?_⟩
  intro ι s i j L h1 hL
  let N := s.sup j
  let f := fun k : ℕ => mu k / k
  let F := fun (r : ℕ) (a : ι) => ∑ k ∈ block r ∩ Ioc (i a) (j a), f k
  let G := fun a => if 1 ∈ Ioc (i a) (j a) then (1:ℝ) else 0
  have hb (a : ι) (ha : a ∈ s) :
      |∑ k ∈ Ioc (i a) (j a), mu k / k| ≤ G a + ∑ r ∈ range N, |F r a| := by
    have hs : Ioc (i a) (j a) ⊆ Icc 1 (2^N) := by
      intro k hk
      have hp := mem_Ioc.mp hk
      have hj : j a ≤ N := le_sup (f := j) ha
      have hn := Nat.lt_two_pow_self (n := N)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hh := block_partition (Ioc (i a) (j a)) f N
    rw [inter_eq_right.mpr hs] at hh
    change |∑ k ∈ Ioc (i a) (j a), f k| ≤ _
    rw [hh]
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_sum_le_sum_abs _ _))
    simp [f, mu, G, apply_ite abs]
  have hg : (∑ a ∈ s, G a) ≤ L := by
    unfold G
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr h1
  have hf (r : ℕ) :
      (∑ a ∈ s, |F r a|) ≤ (L:ℝ) * C * (1/((r:ℝ)+1)^2) := by
    let t := s.filter fun a => (block r ∩ Ioc (i a) (j a)).Nonempty
    have hs : ∑ a ∈ t, |F r a| = ∑ a ∈ s, |F r a| := by
      refine sum_subset (filter_subset _ _) fun a ha hn => ?_
      have hem : block r ∩ Ioc (i a) (j a) = ∅ := not_nonempty_iff_eq_empty.mp
        (fun hne => hn (mem_filter.mpr ⟨ha,hne⟩))
      simp [F, hem]
    rw [← hs]
    calc
      _ ≤ ∑ _a ∈ t, C / ((r:ℝ)+1)^2 := by
        refine sum_le_sum fun a _ => ?_
        unfold F block
        rw [Ioc_inter_Ioc]
        exact h _ _ _ (le_max_left _ _) (min_le_left _ _)
      _ ≤ (L:ℝ) * (C / ((r:ℝ)+1)^2) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hL r)) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib, sum_comm (s := s) (t := range N)]
  refine (add_le_add hg (sum_le_sum (fun r _ => hf r))).trans ?_
  rw [← mul_sum]
  have hv := (invsum N).trans (sub_le_self _ (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (L:ℝ)*C)]
end MvPairEight
end
end

/-! ## Restricted -/
section
noncomputable section
namespace MvPairEight
open Finset
open scoped Classical

private theorem mob_convolution (U n : ℕ) (hn : 0 < n) :
    (if n ∣ U then mu n else 0) =
    ∑ r ∈ n.divisors, mu (n/r) * (if r.Coprime U then 1 else 0) := by
  let f (m : ℕ) := if m ∣ U then mu m else 0
  let g (m : ℕ) : ℝ := if m.Coprime U then 1 else 0
  have hsum (m : ℕ) (hm : 0 < m) : ∑ i ∈ m.divisors, f i = g m := by
    have h0 := Nat.gcd_pos_of_pos_left U hm
    have he : m.divisors.filter (· ∣ U) = (m.gcd U).divisors := by
      ext
      simp [Nat.mem_divisors, hm.ne', h0.ne', Nat.dvd_gcd_iff]
    have ht := DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)) (m.gcd U)
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at ht
    unfold f g
    rw [← sum_filter, he]
    simp only [Nat.coprime_iff_gcd_eq_one]
    simpa only [mu, ArithmeticFunction.intCoe_apply] using ht
  have ht := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun k r => (ArithmeticFunction.moebius k : ℝ) * g r)] at ht
  exact ht.symm

def restricted (U i j : ℕ) := ∑ n ∈ (Ioc i j).filter (· ∣ U), mu n / n
def rough (U W : ℕ) := (Icc 1 W).filter fun n => n.Coprime U

theorem open_restricted {U i j W : ℕ} (hj : j ≤ W) :
    restricted U i j =
      ∑ r ∈ rough U W, (1 / (r:ℝ)) * ∑ c ∈ Ioc (i/r) (j/r), mu c / c := by
  calc
    _ = ∑ n ∈ Ioc i j, ∑ r ∈ n.divisors.filter (fun r => r.Coprime U),
        1 / (r:ℝ) * (mu (n/r) / ((n/r:ℕ):ℝ)) := by
      rw [restricted, sum_filter]
      refine sum_congr rfl fun n hn => ?_
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le i) (mem_Ioc.mp hn).1
      have hcut : (if n ∣ U then mu n / n else (0:ℝ)) = (if n ∣ U then mu n else 0) / n := by split <;> simp
      rw [hcut, mob_convolution U n hn0, sum_div, sum_filter]
      refine sum_congr rfl fun r hr => ?_
      have he : (n:ℝ) = (r:ℝ) * ((n/r:ℕ):ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)).symm
      split_ifs <;> simp only [mul_zero, zero_div, mul_one]
      conv_lhs => rw [he]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      simp only [mul_sum]
      rw [sum_sigma', sum_sigma']
      apply sum_nbij' (fun x => ⟨x.2, x.1/x.2⟩) (fun y => ⟨y.1*y.2,y.1⟩)
      · intro x hx
        obtain ⟨hx, hy⟩ := mem_sigma.mp hx
        obtain ⟨hi,hj'⟩ := mem_Ioc.mp hx
        obtain ⟨hd,hc⟩ := mem_filter.mp hy
        have hr := Nat.pos_of_mem_divisors hd
        have hdv := Nat.dvd_of_mem_divisors hd
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,
          (Nat.le_of_dvd (by omega) hdv).trans (hj'.trans hj)⟩,hc⟩, mem_Ioc.mpr ⟨?_, ?_⟩⟩
        · rw [Nat.div_lt_iff_lt_mul hr,Nat.div_mul_cancel hdv]
          exact hi
        · exact Nat.div_le_div_right hj'
      · intro y hy
        obtain ⟨hy,hc⟩ := mem_sigma.mp hy
        obtain ⟨hr,hco⟩ := mem_filter.mp hy
        have hrp := (mem_Icc.mp hr).1
        obtain ⟨hi,hj'⟩ := mem_Ioc.mp hc
        have hn0 : 0 < y.2 := lt_of_le_of_lt (Nat.zero_le _) hi
        rw [Nat.div_lt_iff_lt_mul hrp, Nat.mul_comm] at hi
        rw [Nat.le_div_iff_mul_le hrp, Nat.mul_comm] at hj'
        exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hi,hj'⟩, mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨dvd_mul_right _ _, (Nat.mul_pos hrp hn0).ne'⟩, hco⟩⟩
      · intro x hx
        simp only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp
          (mem_sigma.mp hx).2).1)]
      · intro y hy
        have hr := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp hy).1).1).1
        simp only [Nat.mul_div_cancel_left _ hr]
      · intros; rfl
end MvPairEight
end
end

/-! ## SelbergMoment -/
section
noncomputable section
namespace MvPairEight
open Finset
open scoped Classical

private theorem gcd_expand {W m n : ℕ} (hm : 0 < m) (hmW : m ≤ W) :
    (m.gcd n : ℝ) = ∑ g ∈ Icc 1 W, if g ∣ m ∧ g ∣ n then (g.totient : ℝ) else 0 := by
  have hpos := Nat.gcd_pos_of_pos_left n hm
  have he : (Icc 1 W).filter (fun g => g ∣ m ∧ g ∣ n) = (m.gcd n).divisors := by
    ext g
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, hpos.ne', ne_eq, not_false_eq_true,
      and_true, Nat.dvd_gcd_iff]
    exact ⟨fun h => h.2, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm,
      (Nat.le_of_dvd hm h.1).trans hmW⟩,h⟩⟩
  rw [← sum_filter, he, ← Nat.cast_sum, Nat.sum_totient]

def kernel (s : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ m ∈ s, ∑ n ∈ s, f m * f n / (m.lcm n : ℝ)

/-- Exact diagonalization of the second moment, without a loss to absolute values. -/
theorem selberg_diag (s : Finset ℕ) (f : ℕ → ℝ) {W : ℕ} (hs : s ⊆ Icc 1 W) :
    kernel s f = ∑ g ∈ Icc 1 W, (g.totient:ℝ) *
      (∑ n ∈ s.filter (g ∣ ·), f n / n)^2 := by
  let x (g n : ℕ) := if g ∣ n then f n / (n:ℝ) else 0
  have hk (m : ℕ) (hm : m ∈ s) (n : ℕ) (hn : n ∈ s) :
      f m * f n / (m.lcm n:ℝ) = ∑ g ∈ Icc 1 W, (g.totient:ℝ) * x g m * x g n := by
    obtain ⟨hmp,hmW⟩ := mem_Icc.mp (hs hm)
    have hnp := (mem_Icc.mp (hs hn)).1
    have hl : (m.lcm n:ℝ) * (m.gcd n:ℝ) = (m:ℝ) * n := by exact_mod_cast Nat.lcm_mul_gcd m n
    have hlp : 0 < (m.lcm n:ℝ) := Nat.cast_pos.mpr (Nat.lcm_pos hmp hnp)
    have hmr : 0 < (m:ℝ) := Nat.cast_pos.mpr hmp
    have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hnp
    calc
      _ = (m.gcd n:ℝ) * (f m / m) * (f n / n) := by
        field_simp
        linear_combination -f m * f n * hl
      _ = _ := by
        rw [gcd_expand hmp hmW, sum_mul, sum_mul]
        refine sum_congr rfl fun g _ => ?_
        by_cases hgm : g ∣ m <;> by_cases hgn : g ∣ n <;> simp [x, hgm, hgn]
  unfold kernel
  calc
    _ = ∑ m ∈ s, ∑ n ∈ s, ∑ g ∈ Icc 1 W, (g.totient:ℝ) * x g m * x g n :=
      sum_congr rfl fun m hm => sum_congr rfl fun n hn => hk m hm n hn
    _ = ∑ g ∈ Icc 1 W, ∑ m ∈ s, ∑ n ∈ s, (g.totient:ℝ) * x g m * x g n := by
      simp_rw [sum_comm (s := s) (t := Icc 1 W)]
    _ = _ := by
      refine sum_congr rfl fun g _ => ?_
      rw [sum_filter, sq, ← mul_assoc, mul_sum]
      simp only [x, mul_sum, sum_mul]
      rw [sum_comm]

lemma selberg_inner {U g i j : ℕ} (hU : Squarefree U) (hg : g ∣ U) :
    (∑ n ∈ ((Ioc i j).filter (· ∣ U)).filter (g ∣ ·), mu n / n) =
      mu g / g * restricted (U/g) (i/g) (j/g) := by
  have hp : 0 < g := Nat.pos_of_dvd_of_pos hg (Nat.pos_of_ne_zero hU.ne_zero)
  rw [restricted, mul_sum]
  apply sum_nbij' (fun n => n/g) (fun c => g*c)
  · intro n hn
    obtain ⟨hn,hgn⟩ := mem_filter.mp hn
    obtain ⟨hn,hnu⟩ := mem_filter.mp hn
    obtain ⟨hi,hj⟩ := mem_Ioc.mp hn
    rw [mem_filter, mem_Ioc, Nat.div_lt_iff_lt_mul hp, Nat.div_mul_cancel hgn,
      Nat.dvd_div_iff_mul_dvd hg, Nat.mul_div_cancel' hgn]
    exact ⟨⟨hi,Nat.div_le_div_right hj⟩,hnu⟩
  · intro c hc
    obtain ⟨hc,hcu⟩ := mem_filter.mp hc
    rw [mem_Ioc, Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp, Nat.mul_comm] at hc
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr hc,
      (Nat.dvd_div_iff_mul_dvd hg).mp hcu⟩,dvd_mul_right _ _⟩
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun c _ => Nat.mul_div_cancel_left c hp
  · intro n hn
    obtain ⟨hn,hgn⟩ := mem_filter.mp hn
    have hsq := hU.squarefree_of_dvd (mem_filter.mp hn).2
    have hcop : g.Coprime (n/g) := Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' hgn])
    have hmo : mu g * mu (n/g) = mu n := by
      unfold mu
      rw [← Int.cast_mul, ← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        Nat.mul_div_cancel' hgn]
    rw [div_mul_div_comm, hmo, ← Nat.cast_mul, Nat.mul_div_cancel' hgn]
end MvPairEight
end
end

/-! ## MomentBound -/
section
noncomputable section
namespace MvPairEight
open Finset
open scoped Classical

def overlap {ι : Type} (s : Finset ι) (i j : ι → ℕ) (L : ℕ) : Prop :=
    (s.filter fun a => 1 ∈ Ioc (i a) (j a)).card ≤ L ∧
    ∀ r, (s.filter fun a => (block r ∩ Ioc (i a) (j a)).Nonempty).card ≤ L

def mass (U W : ℕ) := ∑ r ∈ rough U W, (1:ℝ)/r
def energy (U W : ℕ) :=
  ∑ g ∈ (Icc 1 W).filter (· ∣ U), (g.totient:ℝ) / (g:ℝ)^2 * (mass (U/g) W)^2

def model (U i j : ℕ) := kernel ((Ioc i j).filter (· ∣ U)) mu

private theorem restricted_family {D : ℝ}
    (h : ∀ (ι : Type) (s : Finset ι) (i j : ι → ℕ) (L : ℕ), overlap s i j L →
       ∑ a ∈ s, |∑ k ∈ Ioc (i a) (j a), mu k / k| ≤ D * L)
    {ι : Type} (s : Finset ι) (i j : ι → ℕ) (U W L : ℕ)
    (hj : ∀ a ∈ s, j a ≤ W) (hov : ∀ r ∈ rough U W,
      overlap s (fun a => i a / r) (fun a => j a / r) L) :
    ∑ a ∈ s, |restricted U (i a) (j a)| ≤ mass U W * (D * L) := by
  calc
    _ ≤ ∑ a ∈ s, ∑ r ∈ rough U W, (1:ℝ) / r *
        |∑ k ∈ Ioc (i a / r) (j a / r), mu k / k| := by
      refine sum_le_sum fun a ha => ?_
      rw [open_restricted (hj a ha)]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun r _ => by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ) / r)]
    _ ≤ _ := by
      rw [sum_comm, mass, sum_mul]
      refine sum_le_sum fun r hr => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h ι s _ _ L (hov r hr)) (by positivity)

private lemma model_le {U W i j : ℕ} (hU : Squarefree U) (hj : j ≤ W) :
    model U i j ≤ ∑ g ∈ (Icc 1 W).filter (· ∣ U), (g.totient:ℝ) / (g:ℝ)^2 *
      (restricted (U/g) (i/g) (j/g))^2 := by
  have hs : (Ioc i j).filter (· ∣ U) ⊆ Icc 1 W := by
    intro m hm
    have := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [model, selberg_diag _ _ hs, sum_filter]
  refine sum_le_sum fun g _ => ?_
  by_cases hg : g ∣ U
  · rw [ite_eq_left hg, selberg_inner hU hg, mul_pow, div_pow]
    have hu : mu g ^ 2 = 1 := by
      unfold mu
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hU.squarefree_of_dvd hg)
    rw [hu]; exact le_of_eq (by ring)
  · have he : ((Ioc i j).filter (· ∣ U)).filter (g ∣ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨hn,hd⟩ := mem_filter.mp hn
      exact hg (hd.trans (mem_filter.mp hn).2)
    simp [he,hg]

/-- Joint second moment over windows whose dilates have bounded overlap. -/
theorem model_family (dav : MvPairEight.Input02.Estimate) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type} (s : Finset ι) (i j : ι → ℕ) (U W L : ℕ),
      Squarefree U → (∀ a ∈ s, j a ≤ W) →
      (∀ v, 0 < v → overlap s (fun a => i a / v) (fun a => j a / v) L) →
      (∑ a ∈ s, model U (i a) (j a)) ≤ energy U W * (D * L)^2 := by
  obtain ⟨D,hD,h⟩ := mob_family dav
  refine ⟨D,hD,?_⟩
  intro ι s i j U W L hU hj hov
  refine (sum_le_sum fun a ha => model_le (i := i a) hU (hj a ha)).trans ?_
  rw [sum_comm, energy, sum_mul]
  refine sum_le_sum fun g hg => ?_
  have hgp := (mem_Icc.mp (mem_filter.mp hg).1).1
  have h1 := restricted_family (D := D) (fun α t i' j' L' ht => h α t i' j' L' ht.1 ht.2)
    s (fun a => i a / g) (fun a => j a / g) (U/g) W L
    (fun a ha => (Nat.div_le_self _ _).trans (hj a ha)) (by
      intro r hr
      have hrp := (mem_Icc.mp (mem_filter.mp hr).1).1
      simp only [Nat.div_div_eq_div_mul]
      exact hov _ (Nat.mul_pos hgp hrp))
  rw [← mul_sum, mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [← sq_abs (restricted _ _ _)]
  exact (sum_sq_le_sq_sum_of_nonneg (fun a _ => abs_nonneg _)).trans
    (pow_le_pow_left₀ (sum_nonneg (fun a _ => abs_nonneg _)) h1 2)
end MvPairEight
end
end

/-! ## Euler -/
section
noncomputable section
namespace MvPairEight
open Finset
open scoped Classical

lemma mass_nonneg (U W : ℕ) : 0 ≤ mass U W :=
  sum_nonneg fun _ _ => by positivity

lemma mass_prime (U W : ℕ) {p : ℕ} (hp : p.Prime) :
    mass U W ≤ (p:ℝ)/p.totient * mass (p*U) W := by
  let s := rough U W
  let t := s.filter (p ∣ ·)
  let f (n : ℕ) := (1:ℝ)/n
  have he : s.filter (fun n => ¬p ∣ n) = rough (p*U) W := by
    ext n
    simp only [s,rough,mem_filter,Nat.coprime_mul_iff_right, ← hp.coprime_iff_not_dvd]
    rw [Nat.coprime_comm (m := p)]
    tauto
  have hs : (∑ n ∈ t, f n) + mass (p*U) W = mass U W := by
    unfold mass
    rw [← he]
    exact sum_filter_add_sum_filter_not s (p ∣ ·) f
  have hsub : t.image (· / p) ⊆ s := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    obtain ⟨hn, hc⟩ := mem_filter.mp hn
    obtain ⟨hn, hnW⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos,
      (Nat.div_le_self _ _).trans hnW⟩,hc.of_dvd_left (Nat.div_dvd_of_dvd hd)⟩
  have hle : (p:ℝ) * (∑ n ∈ t, f n) ≤ mass U W := by
    have hinj : Set.InjOn (· / p) (↑t : Set ℕ) := by
      intro n hn m hm e
      exact (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm.trans
        ((congrArg (p*·) e).trans (Nat.mul_div_cancel' (mem_filter.mp hm).2))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun n _ _ => by
      unfold f; positivity))
    rw [sum_image hinj, mul_sum]
    exact sum_le_sum fun n hn => by
      have hpn : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
      have hn' : (n:ℝ) = (p:ℝ) * ((n/p:ℕ):ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm
      unfold f
      conv_lhs => rw [hn']
      rw [← mul_div_assoc, mul_div_mul_left _ _ hpn.ne']
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos)),
    Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  linear_combination hle - (p:ℝ)*hs

lemma mass_extend (g W : ℕ) (hg : Squarefree g) (U : ℕ) :
    mass U W ≤ (g:ℝ)/g.totient * mass (g*U) W := by
  induction g using Nat.recOnMul generalizing U with
  | zero => exact (hg.ne_zero rfl).elim
  | one => simp
  | prime p hp => exact mass_prime U W hp
  | mul x y hx hy =>
    have hcop := Nat.coprime_of_squarefree_mul hg
    refine (hy (hg.squarefree_of_dvd (dvd_mul_left _ _)) U).trans ?_
    refine (mul_le_mul_of_nonneg_left (hx (hg.squarefree_of_dvd (dvd_mul_right _ _)) (y*U))
      (by positivity)).trans_eq ?_
    rw [Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul, mul_assoc x]
    ring

theorem energy_bound {U W : ℕ} (hu : Squarefree U) :
    energy U W ≤ ((U:ℝ)/U.totient) * (mass U W)^2 := by
  have hp := Nat.pos_of_ne_zero hu.ne_zero
  have ht : 0 < (U.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)
  have hsum : (∑ g ∈ U.divisors, (1:ℝ)/g.totient) = (U:ℝ)/U.totient := by
    calc
      _ = ∑ g ∈ U.divisors, ((U/g).totient:ℝ)/U.totient := by
        refine sum_congr rfl fun g hg => ?_
        have hd := Nat.dvd_of_mem_divisors hg
        have hgp := Nat.pos_of_mem_divisors hg
        have hc : g.Coprime (U/g) := Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' hd])
        have he : g.totient * (U/g).totient = U.totient := by
          rw [← Nat.totient_mul hc, Nat.mul_div_cancel' hd]
        rw [div_eq_div_iff (Nat.cast_pos.mpr (Nat.totient_pos.mpr hgp)).ne' ht.ne',
          one_mul, mul_comm]
        exact_mod_cast he.symm
      _ = _ := by rw [← sum_div, ← Nat.cast_sum, Nat.sum_div_divisors U Nat.totient, Nat.sum_totient]
  rw [← hsum, sum_mul]
  have hs : (Icc 1 W).filter (· ∣ U) ⊆ U.divisors :=
    fun _ hg => Nat.mem_divisors.mpr ⟨(mem_filter.mp hg).2,hu.ne_zero⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun g _ _ => by positivity))
  refine sum_le_sum fun g hg => ?_
  have hd := (mem_filter.mp hg).2
  have hgp : 0 < (g:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (hs hg))
  have hgt : 0 < (g.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors (hs hg)))
  have hm := mass_extend g W (hu.squarefree_of_dvd hd) (U/g)
  rw [Nat.mul_div_cancel' hd] at hm
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nonneg _ _) hm 2)
    (by positivity)).trans_eq ?_
  field_simp
end MvPairEight
end
end

/-! ## Harmonic -/
section
noncomputable section
namespace MvPairEight
open Finset

/-- Multiplication by a small integer is injective on pairs with a rough cofactor. -/
theorem mass_harmonic {U z W : ℕ}
    (smooth : ∀ a ∈ Icc 1 z, ∀ r ∈ rough U W, a.Coprime r) :
    (harmonic z:ℝ) * mass U W ≤ harmonic (z*W) := by
  let s := Icc 1 z ×ˢ rough U W
  let f (x : ℕ × ℕ) := x.1 * x.2
  have inj : Set.InjOn f s := by
    rintro ⟨a,r⟩ ha ⟨b,t⟩ hb h
    obtain ⟨ha,hr⟩ := mem_product.mp ha
    obtain ⟨hb,ht⟩ := mem_product.mp hb
    change a*r = b*t at h
    have h1 := (smooth a ha t ht).dvd_of_dvd_mul_right
      (show a ∣ b*t from h ▸ dvd_mul_right _ _)
    have h2 := (smooth b hb r hr).dvd_of_dvd_mul_right
      (show b ∣ a*r from h.symm ▸ dvd_mul_right _ _)
    have he : a = b := Nat.dvd_antisymm h1 h2
    subst b
    rw [Nat.eq_of_mul_eq_mul_left (mem_Icc.mp ha).1 h]
  have hsub : s.image f ⊆ Icc 1 (z*W) := by
    intro x hx
    obtain ⟨⟨a,r⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hr⟩ := mem_product.mp hp
    obtain ⟨ha,haz⟩ := mem_Icc.mp ha
    obtain ⟨hr,hrW⟩ := mem_Icc.mp (mem_filter.mp hr).1
    exact mem_Icc.mpr ⟨Nat.mul_pos ha hr,Nat.mul_le_mul haz hrW⟩
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by positivity))
  rw [sum_image inj, mass, sum_mul_sum]
  simp [s, f, sum_product, mul_comm]

/-- No asymptotic sieve input is needed for the rough cofactor sum. -/
theorem mass_bound {U z W : ℕ} (hz : 2 ≤ z)
    (hU : ∀ p : ℕ, p.Prime → p ≤ z → p ∣ 2*U) :
    mass U W ≤ 2 * (1 + Real.log ((z*W:ℕ):ℝ)) / Real.log z := by
  have hs (a : ℕ) (ha : a ∈ Icc 1 z) (r : ℕ) (hr : r ∈ rough (2*U) W) : a.Coprime r := by
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨ha1,haz⟩ := mem_Icc.mp ha
    obtain ⟨hpa,hpr⟩ := Nat.dvd_gcd_iff.mp hd
    have hpr' := hU p hp ((Nat.le_of_dvd ha1 hpa).trans haz)
    exact (hp.coprime_iff_not_dvd.mp ((mem_filter.mp hr).2.of_dvd_left hpr)) hpr'
  have hh := (mass_harmonic hs).trans (harmonic_le_one_add_log _)
  have hlog : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hle : Real.log z ≤ (harmonic z:ℝ) := (Real.log_le_log
    (show 0 < (z:ℝ) by positivity) (Nat.cast_le.mpr (Nat.le_succ _))).trans
      (log_add_one_le_harmonic z)
  have hm := mass_prime U W Nat.prime_two
  rw [Nat.totient_prime Nat.prime_two] at hm
  norm_num at hm
  rw [le_div_iff₀ hlog]
  nlinarith [mul_le_mul_of_nonneg_right hm hlog.le,
    mul_le_mul_of_nonneg_right hle (mass_nonneg (2*U) W)]
end MvPairEight
end
end

/-! ## PrimeCost -/
section
noncomputable section
namespace MvPairEight
open Finset Real ErdosStraus.PrimeEstimates.Mertens
open scoped Classical

theorem prime_budget : ∃ C : ℝ, 0 < C ∧ ∀ (z : ℕ), 2 ≤ z →
    ∀ s ⊆ primesUpTo z, ∑ p ∈ s, 1/(p:ℝ) ≤ Real.log (Real.log z) + C := by
  obtain ⟨C,hC,h⟩ := mertensSecond
  refine ⟨|mertensSecondConstant| + C / Real.log 2, by positivity, ?_⟩
  intro z hz s hs
  have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
  have hh := (abs_le.mp (h _ hz')).2
  rw [Nat.floor_natCast] at hh
  have hc : C / Real.log z ≤ C / Real.log 2 :=
    div_le_div_of_nonneg_left hC.le (Real.log_pos (by norm_num))
      (Real.log_le_log (by norm_num) hz')
  have hu : (∑ p ∈ s, 1/(p:ℝ)) ≤ primeReciprocalSum z :=
    sum_le_sum_of_subset_of_nonneg hs fun p _ _ => by positivity
  linarith [le_abs_self mertensSecondConstant]

private theorem ratio_extra (z : ℕ) (hz : 1 ≤ z) :
    (∑ p ∈ Icc 2 z, (1/((p:ℝ)-1)-1/p)) = 1 - 1/(z:ℝ) := by
  induction z, hz using Nat.le_induction with
  | base => norm_num
  | succ z hz ih =>
    rw [sum_Icc_succ_top (show 2 ≤ z+1 by omega), ih]
    push_cast
    rw [add_sub_cancel_right]
    ring

theorem euler_budget : ∃ C : ℝ, 0 < C ∧ ∀ (z U : ℕ), 2 ≤ z → 0 < U →
    U.primeFactors ⊆ primesUpTo z → (U:ℝ)/U.totient ≤ C * Real.log z := by
  obtain ⟨C,hC,h⟩ := prime_budget
  refine ⟨Real.exp (C+1), by positivity, ?_⟩
  intro z U hz hU hsub
  have ht : 0 < (U.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hU)
  have hr (p : ℕ) (hp : p ∈ U.primeFactors) : 1 < (p:ℝ) :=
    by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hu : (U:ℝ)/U.totient = ∏ p ∈ U.primeFactors, ((p:ℝ)/(p-1)) := by
    rw [prod_div_distrib, div_eq_div_iff ht.ne' (prod_ne_zero_iff.mpr fun p hp =>
      (sub_pos.mpr (hr p hp)).ne')]
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors U)
    simp only [Nat.cast_mul, Nat.cast_prod] at he
    rw [mul_comm _ (U.totient:ℝ), he]
    congr 1
    exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hext : (∑ p ∈ U.primeFactors, (1/((p:ℝ)-1)-1/p)) ≤ 1 := by
    have hs : U.primeFactors ⊆ Icc 2 z := fun p hp =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le, (mem_primesUpTo.mp (hsub hp)).2⟩
    refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
    swap
    · rw [ratio_extra z (by omega)]
      exact sub_le_self _ (by positivity)
    · intro p hp _
      have hp' : (1:ℝ) < p := by have := (mem_Icc.mp hp).1; exact_mod_cast (show 1 < p by omega)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hlz : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul
      (Real.exp_pos _).ne' hlz.ne', Real.log_exp, hu, Real.log_prod]
  · have hex : ∀ p ∈ U.primeFactors, Real.log ((p:ℝ)/(p-1)) ≤ 1/((p:ℝ)-1) := by
      intro p hp
      have hh := hr p hp
      have hn := sub_pos.mpr hh
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
      field_simp
      ring
    have hx := sum_le_sum hex
    rw [sum_sub_distrib] at hext
    linarith [h z hz _ hsub]
  · intro p hp
    have hn := sub_pos.mpr (hr p hp)
    have hp' : 0 < (p:ℝ) := zero_lt_one.trans (hr p hp)
    positivity
end MvPairEight
end
end

/-! ## Law -/
section
noncomputable section
namespace MvPairEight
open Finset Real
open scoped Classical

namespace Distribution

variable {ι : Type} {s : Finset ι} {S : ι → Finset ℕ} {w : ι → ℝ} {P : Finset ℕ}

def base (P : Finset ℕ) := ∏ p ∈ P, p

structure Law (P : Finset ℕ) (s : Finset ι) (S : ι → Finset ℕ) (w : ι → ℝ) : Prop where
  primes : ∀ p ∈ P, p.Prime
  nonneg : ∀ x ∈ s, 0 ≤ w x
  sub : ∀ x ∈ s, S x ⊆ P
  freq : ∀ A ⊆ P, (∑ x ∈ s with A ⊆ S x, w x) = 1 / (base A : ℝ)

theorem base_sqfree (hp : ∀ p ∈ P, p.Prime) : Squarefree (base P) := by
  have h := Nat.squarefree_prod_primeFactors (base P)
  have he : (base P).primeFactors = P := Nat.primeFactors_prod hp
  rw [he] at h
  exact h

theorem Law.divFreq (h : Law P s S w) {m : ℕ} (hm : m ∣ base P) :
    (∑ x ∈ s with m ∣ base (S x), w x) = 1 / (m:ℝ) := by
  have hU := base_sqfree h.primes
  have he : m.primeFactors ⊆ P := by
    have hh := Nat.primeFactors_mono hm hU.ne_zero
    rwa [show (base P).primeFactors = P from Nat.primeFactors_prod h.primes] at hh
  have hsq := hU.squarefree_of_dvd hm
  have ht := h.freq _ he
  have hm' : base m.primeFactors = m := Nat.prod_primeFactors_of_squarefree hsq
  rw [hm'] at ht
  rw [← ht]
  refine sum_congr (filter_congr fun x hx => ?_) (fun _ _ => rfl)
  have hp : ∀ p ∈ S x, p.Prime := fun p hp => h.primes p (h.sub _ hx hp)
  have hi := Nat.prod_primeFactors_dvd_iff (n := m) (base_sqfree hp).ne_zero
  rwa [Nat.prod_primeFactors_of_squarefree hsq,
    show (base (S x)).primeFactors = S x from Nat.primeFactors_prod hp] at hi

def window (i j : ℕ) (A : Finset ℕ) :=
  |∑ m ∈ (Ioc i j).filter (· ∣ base A), mu m|

theorem moment (h : Law P s S w) (i j : ℕ) :
    (∑ x ∈ s, w x * (window i j (S x))^2) = model (base P) i j := by
  let t := (Ioc i j).filter (· ∣ base P)
  let f := fun (x : ι) (m : ℕ) => if m ∣ base (S x) then mu m else 0
  have hs (x : ι) (hx : x ∈ s) : window i j (S x) = |∑ m ∈ t, f x m| := by
    unfold window t f
    rw [← sum_filter]
    have hb : base (S x) ∣ base P := prod_dvd_prod_of_subset _ _ _ (h.sub _ hx)
    congr 2
    ext m
    simp only [mem_filter]
    exact ⟨fun hm => ⟨⟨hm.1,hm.2.trans hb⟩,hm.2⟩, fun hm => ⟨hm.1.1,hm.2⟩⟩
  calc
    _ = ∑ x ∈ s, ∑ m ∈ t, ∑ n ∈ t, w x * (f x m * f x n) := by
      refine sum_congr rfl fun x hx => ?_
      rw [hs x hx, sq_abs, sq, sum_mul_sum]
      simp only [mul_sum]
    _ = ∑ m ∈ t, ∑ n ∈ t, ∑ x ∈ s, w x * (f x m * f x n) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
      have hd := Nat.lcm_dvd (mem_filter.mp hm).2 (mem_filter.mp hn).2
      have he := h.divFreq hd
      calc
        _ = ∑ x ∈ s, if m.lcm n ∣ base (S x) then w x * (mu m * mu n) else 0 := by
          refine sum_congr rfl fun x _ => ?_
          by_cases a : m ∣ base (S x) <;> by_cases b : n ∣ base (S x) <;>
            simp [f, Nat.lcm_dvd_iff, a, b]
        _ = _ := by rw [← sum_filter, ← sum_mul, he]; ring

theorem moment_exp (h : Law P s S w) (v : ℝ) (hv : 0 ≤ v) :
    ∑ x ∈ s, w x * (1+v)^(S x).card ≤ Real.exp (v * ∑ p ∈ P, 1/(p:ℝ)) := by
  have h1 (x : ι) (hx : x ∈ s) : (1+v)^(S x).card =
      ∑ A ∈ P.powerset, if A ⊆ S x then v^A.card else 0 := by
    have hsub : P.powerset.filter (· ⊆ S x) = (S x).powerset := by
      ext A
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right,fun hA => ⟨hA.trans (h.sub x hx),hA⟩⟩
    rw [← sum_filter, hsub, ← prod_const, prod_one_add]
    simp
  calc
    _ = ∑ A ∈ P.powerset, ∑ x ∈ s, if A ⊆ S x then w x * v^A.card else 0 := by
      rw [sum_comm (s := P.powerset)]
      refine sum_congr rfl fun x hx => ?_
      rw [h1 x hx,mul_sum]
      simp [mul_ite]
    _ = ∏ p ∈ P, (1+v/(p:ℝ)) := by
      rw [prod_one_add]
      refine sum_congr rfl fun A hA => ?_
      rw [← sum_filter, ← sum_mul, h.freq A (mem_powerset.mp hA),
        prod_div_distrib,prod_const,base,Nat.cast_prod]
      ring
    _ ≤ ∏ p ∈ P, Real.exp (v/(p:ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = _ := by rw [← Real.exp_sum,mul_sum]; simp [div_eq_mul_inv]

end Distribution
end MvPairEight
end
end

/-! ## UniformLaw -/
section
noncomputable section
namespace MvPairEight.Distribution
open Finset ErdosStraus.PrimeEstimates.Mertens
open scoped Classical

def oddPrimes (z : ℕ) := (primesUpTo z).erase 2

lemma oddPrimes_sub (z : ℕ) : oddPrimes z ⊆ primesUpTo z := erase_subset _ _

lemma oddPrimes_prime (z : ℕ) : ∀ p ∈ oddPrimes z, p.Prime :=
  fun _ hp => (mem_primesUpTo.mp (oddPrimes_sub _ hp)).1

lemma base_pos {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) : 0 < base S :=
  Nat.pos_of_ne_zero (base_sqfree hs).ne_zero

lemma oddPrimes_coprime (z : ℕ) : Nat.Coprime 2 (base (oddPrimes z)) := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro hd
  have hh := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,(base_pos (oddPrimes_prime z)).ne'⟩
  rw [show (base (oddPrimes z)).primeFactors = _ from Nat.primeFactors_prod (oddPrimes_prime z)] at hh
  exact (mem_erase.mp hh).1 rfl

lemma oddPrimes_mul {z : ℕ} (hz : 2 ≤ z) :
    2 * base (oddPrimes z) = primorial z :=
  mul_prod_erase (primesUpTo z) id (mem_primesUpTo.mpr ⟨Nat.prime_two,hz⟩)

lemma oddPrimes_all {z : ℕ} (hz : 2 ≤ z) : ∀ p : ℕ, p.Prime → p ≤ z →
    p ∣ 2 * base (oddPrimes z) := by
  intro p hp h
  rw [oddPrimes_mul hz]
  exact dvd_prod_of_mem id (s := primesUpTo z) (mem_primesUpTo.mpr ⟨hp,h⟩)

def sampleSet (S : Finset ℕ) := Icc 1 (base S)
def sampleDivs (S : Finset ℕ) (n : ℕ) := S.filter (· ∣ n)
def weight (S : Finset ℕ) (_ : ℕ) : ℝ := 1/(base S:ℝ)

theorem uniform_law {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    Law P (sampleSet P) (sampleDivs P) (weight P) := by
  refine ⟨hp, fun _ _ => by unfold weight; positivity, fun _ _ => filter_subset _ _, ?_⟩
  intro A ha
  have hpA : ∀ p ∈ A, p.Prime := fun p h => hp p (ha h)
  have he : (sampleSet P).filter (fun x => A ⊆ sampleDivs P x) =
      (sampleSet P).filter (base A ∣ ·) := by
    apply filter_congr
    intro n hn
    have hn0 := (mem_Icc.mp hn).1
    have hiff := Nat.prod_primeFactors_dvd_iff (n:=base A) (Nat.ne_of_gt hn0)
    rw [Nat.prod_primeFactors_of_squarefree (base_sqfree hpA),
      show (base A).primeFactors = _ from Nat.primeFactors_prod hpA] at hiff
    rw [hiff]
    constructor
    · intro hs p hm
      exact Nat.mem_primeFactors.mpr ⟨hpA _ hm,(mem_filter.mp (hs hm)).2,Nat.ne_of_gt hn0⟩
    · intro hs p hm
      exact mem_filter.mpr ⟨ha hm,(Nat.mem_primeFactors.mp (hs hm)).2.1⟩
  have hA := base_pos hpA
  have hcard : ((sampleSet P).filter (base A ∣ ·)).card = base P / base A := by
    have hh : (sampleSet P).filter (base A ∣ ·) =
        (Icc 1 (base P / base A)).image (base A * ·) := by
      ext n
      simp only [mem_filter, sampleSet,mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hn,hn'⟩,hd⟩
        exact ⟨n/base A,⟨Nat.div_pos (Nat.le_of_dvd hn hd) hA,
          Nat.div_le_div_right hn'⟩,Nat.mul_div_cancel' hd⟩
      · rintro ⟨m,⟨hm,hm'⟩,rfl⟩
        rw [Nat.le_div_iff_mul_le hA, Nat.mul_comm] at hm'
        exact ⟨⟨Nat.mul_pos hA hm,hm'⟩,dvd_mul_right _ _⟩
    rw [hh,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hA h),
      Nat.card_Icc,Nat.add_sub_cancel]
  have hd : base A ∣ base P := prod_dvd_prod_of_subset _ _ _ ha
  have h1 : 0 < (base A:ℝ) := Nat.cast_pos.mpr hA
  have h2 : 0 < (base P:ℝ) := Nat.cast_pos.mpr (base_pos hp)
  unfold weight
  rw [he,sum_const,nsmul_eq_mul,hcard,Nat.cast_div hd (by positivity)]
  field_simp
end MvPairEight.Distribution
end
end

/-! ## route09.Subset -/
section
noncomputable section
namespace MvPairEight.ModelTransfer
open Finset
open scoped Classical

variable {ι : Type*} {s : Finset ι} {P : Finset ℕ} {S : ι → Finset ℕ}

def hitMass (s : Finset ι) (S : ι → Finset ℕ) (w : ι → ℝ) (A : Finset ℕ) :=
  ∑ x ∈ s.filter (fun x => A ⊆ S x), w x

def pieces (R : ℕ) (A : Finset ℕ) := A.powerset.filter (fun U => U.card ≤ R)

private theorem incidence (hS : ∀ x ∈ s, S x ⊆ P) (pred : Finset ℕ → Prop)
    [DecidablePred pred] (f : ι → Finset ℕ → ℝ) :
    (∑ x ∈ s, ∑ A ∈ (S x).powerset.filter pred, f x A) =
    (∑ A ∈ P.powerset.filter pred, ∑ x ∈ s.filter (fun x => A ⊆ S x), f x A) := by
  calc
    _ = ∑ x ∈ s, ∑ A ∈ P.powerset.filter pred, if A ⊆ S x then f x A else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext A
      simp only [mem_filter,mem_powerset]
      exact ⟨fun h => ⟨⟨h.1.trans (hS x hx),h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun A _ => ?_
      rw [sum_filter]

theorem incidence_weight (hS : ∀ x ∈ s, S x ⊆ P) (pred : Finset ℕ → Prop)
    [DecidablePred pred] (w : ι → ℝ) (c : Finset ℕ → ℝ) :
    (∑ x ∈ s, w x * ∑ A ∈ (S x).powerset.filter pred, c A) =
    (∑ A ∈ P.powerset.filter pred, c A * hitMass s S w A) := by
  simp only [mul_sum]
  rw [incidence hS pred (fun x A => w x * c A)]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_mul, mul_comm]
  rfl

private theorem incidence_all (hS : ∀ x ∈ s, S x ⊆ P) (f : ι → Finset ℕ → ℝ) :
    (∑ x ∈ s, ∑ A ∈ (S x).powerset, f x A) =
    (∑ A ∈ P.powerset, ∑ x ∈ s.filter (fun x => A ⊆ S x), f x A) := by
  simpa only [filter_true] using incidence hS (fun _ => True) f

private theorem power_sum (a : ℝ) (U : Finset ℕ) :
    ∑ A ∈ U.powerset, a ^ A.card = (a+1)^U.card := by
  simpa only [one_pow,mul_one] using sum_pow_mul_eq_add_pow a 1 U

private theorem alternating {A B : Finset ℕ} (h : A ⊆ B) :
    (∑ U ∈ B.powerset.filter (fun U => A ⊆ U), (-1:ℝ)^(U \ A).card) =
      if A = B then 1 else 0 := by
  have hd (T : Finset ℕ) (ht : T ∈ (B \ A).powerset) : (A ∪ T) \ A = T :=
    union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powerset.mp ht))
  rw [← Icc_eq_filter_powerset, Icc_eq_image_powerset h, sum_image]
  · calc
      _ = ∑ T ∈ (B \ A).powerset, (-1:ℝ)^T.card := by
        refine sum_congr rfl fun T hT => ?_
        rw [hd T hT]
      _ = _ := by
        rw [power_sum, neg_add_cancel]
        by_cases hh : A = B
        · simp [hh]
        · have hn : B \ A ≠ ∅ := fun heq =>
            hh (Subset.antisymm h (sdiff_eq_empty_iff_subset.mp heq))
          rw [zero_pow (mt card_eq_zero.mp hn), ite_eq_right hh]
  · intro T ht T' ht' hh
    exact (hd T ht).symm.trans ((congrArg (fun U => U \ A) hh).trans (hd T' ht'))

def coeff (F : Finset ℕ → ℝ) (U : Finset ℕ) :=
  ∑ A ∈ U.powerset, (-1:ℝ)^(U \ A).card * F A

theorem inversion (F : Finset ℕ → ℝ) (B : Finset ℕ) :
    ∑ U ∈ B.powerset, coeff F U = F B := by
  unfold coeff
  have h : ∀ U ∈ B.powerset, id U ⊆ B := fun _ hu => mem_powerset.mp hu
  calc
    _ = ∑ A ∈ B.powerset, (∑ U ∈ B.powerset.filter (fun U => A ⊆ U),
        (-1:ℝ)^(U \ A).card) * F A := by
      simp only [sum_mul]
      exact incidence_all h (fun U A => (-1:ℝ)^(U \ A).card * F A)
    _ = ∑ A ∈ B.powerset, if A = B then F A else 0 := by
      refine sum_congr rfl fun A ha => ?_
      rw [alternating (mem_powerset.mp ha),ite_mul,one_mul,zero_mul]
    _ = _ := by rw [sum_ite_eq',ite_eq_left (mem_powerset.mpr (Subset.refl B))]

theorem coeff_bound {R : ℕ} {F : Finset ℕ → ℝ}
    (hF : ∀ A ⊆ P, |F A| ≤ ((pieces R A).card : ℝ)) {U : Finset ℕ} (hU : U ⊆ P) :
    |coeff F U| ≤ 3^U.card := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ A ∈ U.powerset, (2:ℝ)^A.card := by
      refine sum_le_sum fun A ha => ?_
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      apply (hF A ((mem_powerset.mp ha).trans hU)).trans
      have ht : (pieces R A).card ≤ 2^A.card := by
        rw [← card_powerset]
        exact card_le_card (filter_subset _ _)
      exact_mod_cast ht
    _ = _ := by rw [power_sum]; norm_num

private theorem power_cover {R : ℕ} {B : Finset ℕ} (h : R ≤ B.card) :
    (∑ U ∈ pieces R B, (3:ℝ)^U.card) ≤ (4:ℝ)^R * (B.powersetCard R).card := by
  have hall : ∀ U ∈ B.powersetCard R, id U ⊆ B := fun _ hu => (mem_powersetCard.mp hu).1
  calc
    _ ≤ ∑ A ∈ B.powerset,
          ∑ U ∈ (B.powersetCard R).filter (fun U => A ⊆ U), (3:ℝ)^A.card := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (show pieces R B ⊆ B.powerset from filter_subset _ _)
        (fun _ _ _ => sum_nonneg (fun _ _ => by positivity)))
      refine sum_le_sum fun A ha => ?_
      obtain ⟨ha, hR⟩ := mem_filter.mp ha
      obtain ⟨U,hau,hub,hu⟩ := exists_subsuperset_card_eq (mem_powerset.mp ha) hR h
      exact single_le_sum (f := fun _ => (3:ℝ)^A.card) (fun _ _ => by positivity)
        (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hub,hu⟩,hau⟩)
    _ = ∑ U ∈ B.powersetCard R, ∑ A ∈ U.powerset, (3:ℝ)^A.card :=
      (incidence_all hall (fun _ A => (3:ℝ)^A.card)).symm
    _ = ∑ _U ∈ B.powersetCard R, (4:ℝ)^R := by
      refine sum_congr rfl fun U hU => ?_
      rw [power_sum,(mem_powersetCard.mp hU).2]
      norm_num
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

def trunc (R : ℕ) (F : Finset ℕ → ℝ) (B : Finset ℕ) :=
  ∑ U ∈ pieces R B, coeff F U

theorem point_error {R : ℕ} {F : Finset ℕ → ℝ}
    (hF : ∀ A ⊆ P, |F A| ≤ ((pieces R A).card : ℝ)) {B : Finset ℕ} (hB : B ⊆ P) :
    |F B - trunc R F B| ≤ 2 * (4:ℝ)^R * (B.powersetCard R).card := by
  by_cases hb : B.card ≤ R
  · have hall : pieces R B = B.powerset :=
      filter_true_of_mem (fun _ h => (card_le_card (mem_powerset.mp h)).trans hb)
    rw [trunc,hall,inversion,sub_self,abs_zero]
    positivity
  have he := power_cover (le_of_not_ge hb)
  have h1 : |F B| ≤ (4:ℝ)^R * (B.powersetCard R).card := by
    apply (hF B hB).trans
    apply le_trans _ he
    rw [← mul_one ((pieces R B).card : ℝ), ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ _ => one_le_pow₀ (by norm_num)
  have h2 : |trunc R F B| ≤ (4:ℝ)^R * (B.powersetCard R).card := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ he
    exact sum_le_sum fun _ h => coeff_bound hF ((mem_powerset.mp (mem_filter.mp h).1).trans hB)
  apply (abs_sub _ _).trans
  linarith only [h1,h2]

end MvPairEight.ModelTransfer
end
end

/-! ## route09.Transfer -/
section
noncomputable section
namespace MvPairEight.ModelTransfer
open Finset
open scoped Classical

variable {ι κ : Type*} {s : Finset ι} {t : Finset κ} {P : Finset ℕ}
  {S : ι → Finset ℕ} {T : κ → Finset ℕ} {w : ι → ℝ} {v : κ → ℝ}
  {M : ℝ} {R : ℕ} {E F : Finset ℕ → ℝ}

def layer (s : Finset ι) (S : ι → Finset ℕ) (w : ι → ℝ) (R : ℕ) :=
  ∑ x ∈ s, w x * ((S x).powersetCard R).card

def approx (R : ℕ) (P : Finset ℕ) (s : Finset ι) (S : ι → Finset ℕ) (w : ι → ℝ)
    (t : Finset κ) (T : κ → Finset ℕ) (v : κ → ℝ) (M : ℝ) (E : Finset ℕ → ℝ) : Prop :=
  ∀ A ∈ pieces R P, |hitMass s S w A - M * hitMass t T v A| ≤ E A

private theorem layer_eq (h : ∀ x ∈ s, S x ⊆ P) (R : ℕ) :
    layer s S w R = ∑ A ∈ P.powersetCard R, hitMass s S w A := by
  have he := incidence_weight h (fun A => A.card = R) w (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul, ← powersetCard_eq_filter] at he
  exact he

private theorem layer_bound (h : ∀ x ∈ s, S x ⊆ P) (h' : ∀ x ∈ t, T x ⊆ P)
    (hE : approx R P s S w t T v M E) :
    layer s S w R ≤ M * layer t T v R + ∑ A ∈ pieces R P, E A := by
  have hs : P.powersetCard R ⊆ pieces R P := by
    intro A ha
    obtain ⟨ha,hh⟩ := mem_powersetCard.mp ha
    exact mem_filter.mpr ⟨mem_powerset.mpr ha,hh.le⟩
  rw [layer_eq h,layer_eq h',← sub_le_iff_le_add',mul_sum,← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun A ha _ => (abs_nonneg _).trans (hE _ ha)))
  exact sum_le_sum fun A ha => (le_abs_self _).trans (hE A (hs ha))

private theorem trunc_error (h : ∀ x ∈ s, S x ⊆ P) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hF : ∀ A ⊆ P, |F A| ≤ ((pieces R A).card : ℝ)) :
    |(∑ x ∈ s, w x * F (S x)) - ∑ x ∈ s, w x * trunc R F (S x)| ≤
      2 * (4:ℝ)^R * layer s S w R := by
  rw [← sum_sub_distrib,layer,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw x hx),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (point_error hF (h x hx)) (hw x hx)

private theorem trunc_compare (h : ∀ x ∈ s, S x ⊆ P) (h' : ∀ x ∈ t, T x ⊆ P)
    (hE : approx R P s S w t T v M E)
    (hF : ∀ A ⊆ P, |F A| ≤ ((pieces R A).card : ℝ)) :
    |(∑ x ∈ s, w x * trunc R F (S x)) - M * ∑ x ∈ t, v x * trunc R F (T x)| ≤
      (4:ℝ)^R * ∑ A ∈ pieces R P, E A := by
  unfold trunc pieces
  rw [incidence_weight h,incidence_weight h',mul_sum,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A ha => ?_)
  obtain ⟨hAP,hAR⟩ := mem_filter.mp ha
  have hcoef := coeff_bound hF (mem_powerset.mp hAP)
  have hle : |coeff F A| ≤ (4:ℝ)^R := hcoef.trans
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 4) _).trans
      (pow_le_pow_right₀ (by norm_num) hAR))
  rw [mul_left_comm M, ← mul_sub, abs_mul]
  exact mul_le_mul hle (hE _ ha) (abs_nonneg _) (by positivity)

theorem transfer (h : ∀ x ∈ s, S x ⊆ P) (hw : ∀ x ∈ s, 0 ≤ w x)
    (h' : ∀ x ∈ t, T x ⊆ P) (hv : ∀ x ∈ t, 0 ≤ v x) (hM : 0 ≤ M)
    (hE : approx R P s S w t T v M E)
    (hF : ∀ A ⊆ P, |F A| ≤ ((pieces R A).card : ℝ)) :
    |(∑ x ∈ s, w x * F (S x)) - M * ∑ x ∈ t, v x * F (T x)| ≤
      4 * (4:ℝ)^R * M * layer t T v R + 3 * (4:ℝ)^R * ∑ A ∈ pieces R P, E A := by
  have h1 := trunc_error h hw hF
  have h2 := trunc_compare h h' hE hF
  have h3 := mul_le_mul_of_nonneg_left (trunc_error h' hv hF) hM
  rw [← abs_of_nonneg hM, ← abs_mul, abs_of_nonneg hM, mul_sub,abs_sub_comm] at h3
  have h4 := mul_le_mul_of_nonneg_left (layer_bound h h' hE)
    (show (0:ℝ) ≤ 2 * (4:ℝ)^R by positivity)
  apply le_trans (abs_sub_le _ (∑ x ∈ s, w x * trunc R F (S x)) _)
  have h5 := abs_sub_le (∑ x ∈ s, w x * trunc R F (S x))
    (M * ∑ x ∈ t, v x * trunc R F (T x)) (M * ∑ x ∈ t, v x * F (T x))
  linarith only [h1,h2,h3,h4,h5]

theorem layer_point (R : ℕ) (B : Finset ℕ) :
    (8:ℝ)^R * (B.powersetCard R).card ≤ (1+8:ℝ)^B.card := by
  calc
    _ = ∑ A ∈ B.powersetCard R, (8:ℝ)^A.card := by
      rw [mul_comm,← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun A ha => by rw [(mem_powersetCard.mp ha).2]
    _ ≤ ∑ A ∈ B.powerset, (8:ℝ)^A.card := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      exact fun _ ha => mem_powerset.mpr (mem_powersetCard.mp ha).1
    _ = _ := by simpa only [one_pow,mul_one,add_comm] using
        sum_pow_mul_eq_add_pow (8:ℝ) 1 B

theorem layer_moment (hv : ∀ x ∈ t, 0 ≤ v x) (R : ℕ) :
    (8:ℝ)^R * layer t T v R ≤ ∑ x ∈ t, v x * (1+8:ℝ)^(T x).card := by
  rw [layer,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (layer_point R (T x)) (hv x hx)

theorem transfer_moment (h : ∀ x ∈ s, S x ⊆ P) (hw : ∀ x ∈ s, 0 ≤ w x)
    (h' : ∀ x ∈ t, T x ⊆ P) (hv : ∀ x ∈ t, 0 ≤ v x) (hM : 0 ≤ M)
    (hE : approx R P s S w t T v M E)
    (hF : ∀ A ⊆ P, |F A| ≤ ((pieces R A).card : ℝ))
    {A : ℝ} (hA : (∑ x ∈ t, v x * (1+8:ℝ)^(T x).card) ≤ A) :
    |(∑ x ∈ s, w x * F (S x)) - M * ∑ x ∈ t, v x * F (T x)| ≤
      4 * M * (A / 2^R) + 3 * (4:ℝ)^R * ∑ U ∈ pieces R P, E U := by
  apply (transfer h hw h' hv hM hE hF).trans
  refine add_le_add ?_ le_rfl
  have hle : (4:ℝ)^R * layer t T v R ≤ A / 2^R := by
    rw [le_div_iff₀ (by positivity),mul_right_comm,← mul_pow, show (4:ℝ)*2 = 8 by norm_num]
    exact (layer_moment hv R).trans hA
  calc
    _ = 4 * M * ((4:ℝ)^R * layer t T v R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

end MvPairEight.ModelTransfer
end
end

/-! ## route09.Window -/
section
noncomputable section
namespace MvPairEight.ModelTransfer
open Finset MvPairEight.Distribution
open scoped Classical

variable {ι : Type*} {κ : Type} {s : Finset ι} {t : Finset κ} {P : Finset ℕ}
  {S : ι → Finset ℕ} {T : κ → Finset ℕ} {w : ι → ℝ} {v : κ → ℝ}
  {M : ℝ} {R : ℕ} {E : Finset ℕ → ℝ}

def smallWindow (R i j : ℕ) (A : Finset ℕ) :=
  |∑ m ∈ (Ioc i j).filter (fun m => m ∣ base A ∧ m.primeFactors.card ≤ R), mu m|

private theorem mu_filter_bound {A : Finset ℕ} (hp : ∀ p ∈ A, p.Prime) (i j : ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    |∑ m ∈ (Ioc i j).filter (fun m => m ∣ base A ∧ p m.primeFactors.card), mu m| ≤
      ((A.powerset.filter (fun U => p U.card)).card : ℝ) := by
  let D := (Ioc i j).filter (fun m => m ∣ base A ∧ p m.primeFactors.card)
  have hs := base_sqfree hp
  have hprime : (base A).primeFactors = A := Nat.primeFactors_prod hp
  have hcard : D.card ≤ (A.powerset.filter (fun U => p U.card)).card := by
    apply card_le_card_of_injOn Nat.primeFactors
    · intro m hm
      obtain ⟨_,ha,hb⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hb⟩
      exact hprime ▸ Nat.primeFactors_mono ha hs.ne_zero
    · intro m hm n hn hmn
      have h1 := Nat.prod_primeFactors_of_squarefree
        (hs.squarefree_of_dvd (mem_filter.mp hm).2.1)
      have h2 := Nat.prod_primeFactors_of_squarefree
        (hs.squarefree_of_dvd (mem_filter.mp hn).2.1)
      rw [hmn] at h1
      exact h1.symm.trans h2
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _m ∈ D, (1:ℝ) := by
      refine sum_le_sum fun m _ => ?_
      unfold mu
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
    _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul,mul_one] using Nat.cast_le.mpr hcard

theorem smallWindow_bound (hp : ∀ p ∈ P, p.Prime) (R i j : ℕ) {A : Finset ℕ}
    (ha : A ⊆ P) : |smallWindow R i j A| ≤ ((pieces R A).card : ℝ) := by
  rw [smallWindow,abs_abs]
  exact mu_filter_bound (fun p h => hp p (ha h)) i j (· ≤ R)

private theorem cardinal_tail (R : ℕ) (A : Finset ℕ) :
    ((A.powerset.filter (fun U => ¬ U.card ≤ R)).card : ℝ) ≤ (1+8:ℝ)^A.card / 2^R := by
  rw [le_div_iff₀ (by positivity),← nsmul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ U ∈ A.powerset.filter (fun U => ¬ U.card ≤ R), (8:ℝ)^U.card := by
      refine sum_le_sum fun U hu => ?_
      exact (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ 8 by norm_num) _).trans
        (pow_le_pow_right₀ (by norm_num) (le_of_not_ge (mem_filter.mp hu).2))
    _ ≤ ∑ U ∈ A.powerset, (8:ℝ)^U.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by simpa only [one_pow,mul_one,add_comm] using sum_pow_mul_eq_add_pow (8:ℝ) 1 A

theorem smallWindow_point (R i j : ℕ) {A : Finset ℕ} (hp : ∀ p ∈ A, p.Prime) :
    |smallWindow R i j A - window i j A| ≤ (1+8:ℝ)^A.card / 2^R := by
  have he := sum_filter_add_sum_filter_not ((Ioc i j).filter (· ∣ base A))
    (fun m => m.primeFactors.card ≤ R) mu
  rw [filter_filter,filter_filter] at he
  rw [smallWindow, window, ← he]
  apply (abs_abs_sub_abs_le _ _).trans
  rw [sub_add_cancel_left, abs_neg]
  exact (mu_filter_bound hp i j (fun n => ¬ n ≤ R)).trans (cardinal_tail R A)

theorem smallWindow_mean (law : Law P t T v) (R i j : ℕ) :
    |(∑ x ∈ t, v x * smallWindow R i j (T x)) - ∑ x ∈ t, v x * window i j (T x)| ≤
      Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (div_le_div_of_nonneg_right (moment_exp law 8 (by norm_num))
    (show (0:ℝ) ≤ 2^R by positivity))
  rw [sum_div]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (law.nonneg x hx),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (smallWindow_point R i j (fun p hp =>
    law.primes p (law.sub x hx hp))) (law.nonneg x hx)

/-- A finite transfer inequality with only small-subset discrepancies as input.
The independent model is evaluated on the original, untruncated divisor window. -/
theorem window_transfer (hS : ∀ x ∈ s, S x ⊆ P) (hw : ∀ x ∈ s, 0 ≤ w x)
    (law : Law P t T v) (hM : 0 ≤ M)
    (hE : ∀ A ∈ pieces R P, |hitMass s S w A - M / (base A : ℝ)| ≤ E A) (i j : ℕ) :
    |(∑ x ∈ s, w x * smallWindow R i j (S x)) - M * ∑ x ∈ t, v x * window i j (T x)| ≤
      5 * M * (Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R) +
        3 * (4:ℝ)^R * ∑ U ∈ pieces R P, E U := by
  have hE' : approx R P s S w t T v M E := by
    intro A ha
    have ht : hitMass t T v A = 1 / (base A : ℝ) :=
      law.freq _ (mem_powerset.mp (mem_filter.mp ha).1)
    rw [ht,mul_one_div]
    exact hE A ha
  have h1 := transfer_moment hS hw law.sub law.nonneg hM hE'
    (F := smallWindow R i j) (fun _ => smallWindow_bound law.primes R i j)
    (moment_exp law 8 (by norm_num))
  have h2 := mul_le_mul_of_nonneg_left (smallWindow_mean law R i j) hM
  rw [← abs_of_nonneg hM, ← abs_mul, abs_of_nonneg hM, mul_sub] at h2
  apply (abs_sub_le _ (M * ∑ x ∈ t, v x * smallWindow R i j (T x)) _).trans
  linarith only [h1,h2]

end MvPairEight.ModelTransfer
end
end

/-! ## route09.Full -/
section
noncomputable section
namespace MvPairEight.ModelTransfer
open Finset MvPairEight.Distribution
open scoped Classical

variable {ι : Type*} {κ : Type} {s : Finset ι} {t : Finset κ} {P : Finset ℕ}
  {S : ι → Finset ℕ} {T : κ → Finset ℕ} {w : ι → ℝ} {v : κ → ℝ}
  {M : ℝ} {R i j : ℕ} {E : Finset ℕ → ℝ}

def exceptional (R i j : ℕ) (A : Finset ℕ) :=
  A.powerset.filter (fun U => R < U.card ∧ base U ∈ Ioc i j)

theorem data_point (R i j : ℕ) {A : Finset ℕ} (hp : ∀ p ∈ A, p.Prime) :
    |window i j A - smallWindow R i j A| ≤ ((exceptional R i j A).card : ℝ) := by
  have he := sum_filter_add_sum_filter_not ((Ioc i j).filter (· ∣ base A))
    (fun m => m.primeFactors.card ≤ R) mu
  rw [filter_filter,filter_filter] at he
  rw [smallWindow, window, ← he]
  apply (abs_abs_sub_abs_le _ _).trans
  rw [add_sub_cancel_left]
  let D := (Ioc i j).filter (fun m => m ∣ base A ∧ ¬ m.primeFactors.card ≤ R)
  have hs := base_sqfree hp
  have hprime : (base A).primeFactors = A := Nat.primeFactors_prod hp
  have hcard : D.card ≤ (exceptional R i j A).card := by
    apply card_le_card_of_injOn Nat.primeFactors
    · intro m hm
      obtain ⟨hi,ha,hb⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_,lt_of_not_ge hb,?_⟩
      · exact hprime ▸ Nat.primeFactors_mono ha hs.ne_zero
      · rwa [show base m.primeFactors = m from
          Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd ha)]
    · intro m hm n hn hmn
      have h1 := Nat.prod_primeFactors_of_squarefree
        (hs.squarefree_of_dvd (mem_filter.mp hm).2.1)
      have h2 := Nat.prod_primeFactors_of_squarefree
        (hs.squarefree_of_dvd (mem_filter.mp hn).2.1)
      rw [hmn] at h1
      exact h1.symm.trans h2
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _m ∈ D, (1:ℝ) := by
      refine sum_le_sum fun m _ => ?_
      unfold mu
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
    _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul,mul_one] using Nat.cast_le.mpr hcard

private theorem exceptional_eq (h : ∀ x ∈ s, S x ⊆ P) (R i j : ℕ) (w : ι → ℝ) :
    (∑ x ∈ s, w x * ((exceptional R i j (S x)).card:ℝ)) =
    ∑ A ∈ exceptional R i j P, hitMass s S w A := by
  have he := incidence_weight h (fun A => R < A.card ∧ base A ∈ Ioc i j) w (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at he
  exact he

private theorem exceptional_point (R i j : ℕ) (A : Finset ℕ) :
    ((exceptional R i j A).card:ℝ) ≤ (1+8:ℝ)^A.card / 2^R := by
  rw [le_div_iff₀ (by positivity),← nsmul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ U ∈ exceptional R i j A, (8:ℝ)^U.card := by
      refine sum_le_sum fun U hu => ?_
      exact (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ 8 by norm_num) _).trans
        (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hu).2.1.le)
    _ ≤ ∑ U ∈ A.powerset, (8:ℝ)^U.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by simpa only [one_pow,mul_one,add_comm] using sum_pow_mul_eq_add_pow (8:ℝ) 1 A

theorem data_tail (hS : ∀ x ∈ s, S x ⊆ P) (hw : ∀ x ∈ s, 0 ≤ w x)
    (law : Law P t T v) (hM : 0 ≤ M)
    (hE : ∀ A ∈ exceptional R i j P, |hitMass s S w A - M / (base A : ℝ)| ≤ E A) :
    |(∑ x ∈ s, w x * window i j (S x)) - ∑ x ∈ s, w x * smallWindow R i j (S x)| ≤
      M * (Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R) + ∑ U ∈ exceptional R i j P, E U := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x ∈ s, w x * ((exceptional R i j (S x)).card:ℝ) := by
      refine sum_le_sum fun x hx => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw _ hx)]
      exact mul_le_mul_of_nonneg_left (data_point R i j (fun p hp =>
        law.primes p (hS x hx hp))) (hw _ hx)
    _ ≤ M * (∑ x ∈ t, v x * ((exceptional R i j (T x)).card:ℝ)) +
          ∑ U ∈ exceptional R i j P, E U := by
      rw [exceptional_eq hS, exceptional_eq law.sub, mul_sum,← sum_add_distrib]
      refine sum_le_sum fun U hu => ?_
      have hfreq : hitMass t T v U = 1 / (base U : ℝ) :=
        law.freq _ (mem_powerset.mp (mem_filter.mp hu).1)
      rw [hfreq,mul_one_div]
      exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (hE _ hu))
    _ ≤ _ := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hM) le_rfl
      apply le_trans _ (div_le_div_of_nonneg_right (moment_exp law 8 (by norm_num))
        (show (0:ℝ) ≤ 2^R by positivity))
      rw [sum_div]
      refine sum_le_sum fun x hx => ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (exceptional_point R i j (T x)) (law.nonneg _ hx)

/-- Only the moduli attached to a small subset or to the original window are used. -/
theorem full_transfer (hS : ∀ x ∈ s, S x ⊆ P) (hw : ∀ x ∈ s, 0 ≤ w x)
    (law : Law P t T v) (hM : 0 ≤ M)
    (hE : ∀ A ∈ pieces R P ∪ exceptional R i j P,
      |hitMass s S w A - M / (base A : ℝ)| ≤ E A) :
    |(∑ x ∈ s, w x * window i j (S x)) - M * ∑ x ∈ t, v x * window i j (T x)| ≤
      6 * M * (Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R) +
        3 * (4:ℝ)^R * ∑ U ∈ pieces R P ∪ exceptional R i j P, E U := by
  have hs := window_transfer (R:=R) (E:=E) hS hw law hM
    (fun A ha => hE A (mem_union.mpr (.inl ha))) i j
  have ht := data_tail (R:=R) (i:=i) (j:=j) (E:=E) hS hw law hM
    (fun A ha => hE A (mem_union.mpr (.inr ha)))
  have hd : Disjoint (pieces R P) (exceptional R i j P) := by
    rw [disjoint_left]
    exact fun _ ha hb => (not_lt.mpr (mem_filter.mp ha).2) (mem_filter.mp hb).2.1
  have hpos : 0 ≤ ∑ U ∈ exceptional R i j P, E U :=
    sum_nonneg fun U hu => (abs_nonneg _).trans (hE U (mem_union.mpr (.inr hu)))
  have hc : 1 ≤ 3 * (4:ℝ)^R := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by norm_num))
  have hmul := mul_le_mul_of_nonneg_right hc hpos
  rw [sum_union hd]
  apply (abs_sub_le _ (∑ x ∈ s, w x * smallWindow R i j (S x)) _).trans
  linarith only [hs,ht,hmul]

end MvPairEight.ModelTransfer
end
end

/-! ## route09.Sample -/
section
noncomputable section
namespace MvPairEight.ModelTransfer
open Finset MvPairEight.Distribution
open scoped Classical

variable {ι : Type*} {κ : Type} {s : Finset ι} {t : Finset κ} {P : Finset ℕ}
  {T : κ → Finset ℕ} {w : ι → ℝ} {v : κ → ℝ}
  {M : ℝ} {R i j B : ℕ} {E : ℕ → ℝ}

def dataTerm (P : Finset ℕ) (B i j y : ℕ) :=
  |∑ a ∈ (Ioc i j).filter (fun a => a ∣ base P ∧ B*a ∣ y), mu a|

def sampleMass (s : Finset ι) (w : ι → ℝ) (y : ι → ℕ) (m : ℕ) :=
  ∑ x ∈ s.filter (fun x => m ∣ y x), w x

def live (P : Finset ℕ) (R i j : ℕ) : Prop :=
  ∃ A ∈ pieces R P, base A ∈ Ioc i j

def used (P : Finset ℕ) (R i j : ℕ) :=
  if live P R i j then pieces R P ∪ exceptional R i j P else exceptional R i j P

def sectionSet (P : Finset ℕ) (B y : ℕ) := P.filter (fun p => p ∣ y/B)

private theorem factor_subset {A : Finset ℕ} {n : ℕ} (hp : ∀ p ∈ P, p.Prime) (ha : A ⊆ P) :
    A ⊆ P.filter (fun p => p ∣ n) ↔ base A ∣ n := by
  constructor
  · intro h
    exact prod_primes_dvd n (fun p h => (hp p (ha h)).prime)
      (fun p hp => (mem_filter.mp (h hp)).2)
  · exact fun h p hpa => mem_filter.mpr ⟨ha hpa, (dvd_prod_of_mem id hpa).trans h⟩

theorem sample_hit {A : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (ha : A ⊆ P)
    (s : Finset ι) (w : ι → ℝ) (y : ι → ℕ) (B : ℕ) :
    hitMass (s.filter (fun x => B ∣ y x)) (fun x => sectionSet P B (y x)) w A =
      sampleMass s w y (B * base A) := by
  unfold hitMass sampleMass sectionSet
  rw [filter_filter]
  refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
  rw [factor_subset hp ha]
  exact ⟨fun h => (Nat.dvd_div_iff_mul_dvd h.1).mp h.2, fun h =>
    let hd := (dvd_mul_right _ _).trans h
    ⟨hd, (Nat.dvd_div_iff_mul_dvd hd).mpr h⟩⟩

private theorem section_div {m n : ℕ} (hp : ∀ p ∈ P, p.Prime) (hb : B ∣ n) :
    m ∣ base (sectionSet P B n) ↔ m ∣ base P ∧ B*m ∣ n := by
  have hs : sectionSet P B n ⊆ P := filter_subset _ _
  have ha : base (sectionSet P B n) ∣ base P := prod_dvd_prod_of_subset _ _ _ hs
  have hn : base (sectionSet P B n) ∣ n/B := (factor_subset hp hs).mp (Subset.refl _)
  constructor
  · exact fun h => ⟨h.trans ha, (Nat.dvd_div_iff_mul_dvd hb).mp (h.trans hn)⟩
  · rintro ⟨hm,hh⟩
    have hm' : m ∣ n/B := (Nat.dvd_div_iff_mul_dvd hb).mpr hh
    have hsq := base_sqfree hp
    have hpf : m.primeFactors ⊆ P := by
      have h := Nat.primeFactors_mono hm hsq.ne_zero
      rwa [show (base P).primeFactors = P from Nat.primeFactors_prod hp] at h
    have hsub : m.primeFactors ⊆ sectionSet P B n :=
      fun p hp => mem_filter.mpr ⟨hpf hp, (Nat.dvd_of_mem_primeFactors hp).trans hm'⟩
    have hmul : base m.primeFactors ∣ base (sectionSet P B n) :=
      prod_dvd_prod_of_subset _ _ _ hsub
    rwa [show base m.primeFactors = m from
      Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hm)] at hmul

theorem sample_window (hp : ∀ p ∈ P, p.Prime) (s : Finset ι) (w : ι → ℝ)
    (y : ι → ℕ) (B i j : ℕ) :
    (∑ x ∈ s, w x * dataTerm P B i j (y x)) =
    ∑ x ∈ s.filter (fun x => B ∣ y x), w x * window i j (sectionSet P B (y x)) := by
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : B ∣ y x
  · simp only [ite_eq_left h,window,dataTerm]
    have he := filter_congr (s := Ioc i j) (fun m _ => section_div (m:=m) hp h)
    rw [he]
  · have hem : (Ioc i j).filter (fun a => a ∣ base P ∧ B*a ∣ y x) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun a ha => h
        ((dvd_mul_right _ _).trans (mem_filter.mp ha).2.2)
    simp only [dataTerm,hem,sum_empty,abs_zero,mul_zero,ite_eq_right h]

private theorem no_live {A : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (hA : A ⊆ P)
    (hl : ¬live P R i j) : smallWindow R i j A = 0 := by
  have hsq := base_sqfree hp
  have hd : base A ∣ base P := prod_dvd_prod_of_subset _ _ _ hA
  have he : (Ioc i j).filter (fun m => m ∣ base A ∧ m.primeFactors.card ≤ R) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun m hm => ?_
    obtain ⟨hij,hma,hc⟩ := mem_filter.mp hm
    have hmp := hma.trans hd
    have hpf : m.primeFactors ⊆ P := by
      have h := Nat.primeFactors_mono hmp hsq.ne_zero
      rwa [show (base P).primeFactors = P from Nat.primeFactors_prod hp] at h
    refine hl ⟨m.primeFactors,mem_filter.mpr ⟨mem_powerset.mpr hpf,hc⟩,?_⟩
    rwa [show base m.primeFactors = m from
      Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hmp)]
  simp only [smallWindow,he,sum_empty,abs_zero]

theorem used_sub {A : Finset ℕ} (h : A ∈ used P R i j) : A ⊆ P := by
  unfold used at h
  split_ifs at h
  · rcases mem_union.mp h with hh|hh <;> exact mem_powerset.mp (mem_filter.mp hh).1
  · exact mem_powerset.mp (mem_filter.mp h).1

theorem sample_transfer (law : Law P t T v) (hw : ∀ x ∈ s, 0 ≤ w x)
    (y : ι → ℕ) (hM : 0 ≤ M)
    (hE : ∀ A ∈ used P R i j, |sampleMass s w y (B*base A) - M / ((B*base A:ℕ):ℝ)| ≤
      E (B*base A)) :
    (∑ x ∈ s, w x * dataTerm P B i j (y x)) ≤
      (if live P R i j then (M / B) * ∑ u ∈ t, v u * window i j (T u) else 0) +
      6 * (M / B) * (Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R) +
      3 * (4:ℝ)^R * ∑ A ∈ used P R i j, E (B*base A) := by
  rw [sample_window law.primes]
  let s' := s.filter (fun x => B ∣ y x)
  let S := fun x => sectionSet P B (y x)
  have hS : ∀ x ∈ s', S x ⊆ P := fun _ _ => filter_subset _ _
  have hw' : ∀ x ∈ s', 0 ≤ w x := fun x hx => hw x (mem_filter.mp hx).1
  have hM' : 0 ≤ M / (B:ℝ) := by positivity
  have hE' : ∀ A ∈ used P R i j,
      |hitMass s' S w A - (M/B) / (base A:ℝ)| ≤ E (B*base A) := by
    intro A ha
    unfold s' S
    rw [sample_hit law.primes (used_sub ha), div_div]
    simpa only [Nat.cast_mul] using hE A ha
  by_cases hl : live P R i j
  · rw [ite_eq_left hl]
    rw [used, ite_eq_left hl] at hE' ⊢
    have hg := full_transfer (E:=fun A => E (B*base A)) (i:=i) (j:=j) (R:=R)
      hS hw' law hM' hE'
    rw [add_assoc]
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hg)
  · rw [ite_eq_right hl,zero_add]
    rw [used, ite_eq_right hl] at hE' ⊢
    have hg := data_tail (E:=fun A => E (B*base A)) (i:=i) (j:=j) (R:=R)
      hS hw' law hM' hE'
    have hzero : (∑ x ∈ s', w x * smallWindow R i j (S x)) = 0 :=
      sum_eq_zero fun x hx => by rw [no_live law.primes (hS x hx) hl,mul_zero]
    rw [hzero,sub_zero] at hg
    apply (le_abs_self _).trans (hg.trans _)
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) ?_
    · exact le_mul_of_one_le_left hM' (by norm_num)
    · have he : 0 ≤ ∑ A ∈ exceptional R i j P, E (B*base A) :=
        sum_nonneg fun A ha => (abs_nonneg _).trans (hE' A ha)
      exact le_mul_of_one_le_left he (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ (by norm_num)))

end MvPairEight.ModelTransfer
end
end

/-! ## route09.Datum -/
section
noncomputable section
namespace MvPairEight.ModelTransfer
open Finset MvPairEight.Distribution
open scoped Classical

def datum (P : Finset ℕ) (h Y j y : ℕ) :=
  ∑ e ∈ estrip h Y, vm e * ∑ b ∈ (Icc 1 h).filter ((2*base P).Coprime ·),
    dataTerm P (e*b) (Y/(j*e*b)) (h/(j*b)) y

end MvPairEight.ModelTransfer
end
end

/-! ## Support -/
section
noncomputable section
namespace MvPairEight.Distribution
open Finset Real
open scoped Classical

variable {ι κ : Type} {s : Finset ι} {S : ι → Finset ℕ} {w : ι → ℝ} {P : Finset ℕ}
    {B : Finset κ} {i j : κ → ℕ} {L W : ℕ}

/-- A single divisor can only enter a bounded number of windows. -/
theorem hit_count (hov : ∀ v : ℕ, 0 < v →
    overlap B (fun a => i a / v) (fun a => j a / v) L)
    (A : Finset ℕ) (hp : ∀ p ∈ A, p.Prime) :
    (B.filter fun a => window (i a) (j a) A ≠ 0).card ≤ 2^A.card * L := by
  let t := fun D : Finset ℕ => B.filter (fun a => base D ∈ Ioc (i a) (j a))
  have hsub : (B.filter fun a => window (i a) (j a) A ≠ 0) ⊆ A.powerset.biUnion t := by
    intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    have he : ((Ioc (i a) (j a)).filter (· ∣ base A)).Nonempty := by
      by_contra hn
      rw [window,not_nonempty_iff_eq_empty.mp hn,sum_empty,abs_zero] at hx
      exact hx rfl
    obtain ⟨m, hm⟩ := he
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    have hm' : base m.primeFactors = m :=
      Nat.prod_primeFactors_of_squarefree ((base_sqfree hp).squarefree_of_dvd hd)
    have hA : m.primeFactors ⊆ A := by
      have ht := Nat.primeFactors_mono hd (base_sqfree hp).ne_zero
      rwa [show (base A).primeFactors = _ from Nat.primeFactors_prod hp] at ht
    exact mem_biUnion.mpr ⟨_,mem_powerset.mpr hA, mem_filter.mpr ⟨ha,hm'.symm ▸ hm⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have he : ∑ _D ∈ A.powerset, L = 2^A.card*L := by simp
  refine le_trans ?_ he.le
  refine sum_le_sum fun D hD => ?_
  have hpos : 0 < base D := Nat.pos_of_ne_zero
    (base_sqfree (fun p h => hp p (mem_powerset.mp hD h))).ne_zero
  have hh := (hov _ hpos).1
  simp only [mem_Ioc, Nat.div_lt_iff_lt_mul hpos, Nat.le_div_iff_mul_le hpos,
    one_mul] at hh
  simpa only [t,mem_Ioc] using hh

lemma support_bound (h : Law P s S w) (hov : ∀ v : ℕ, 0 < v →
    overlap B (fun a => i a / v) (fun a => j a / v) L) :
    (∑ x ∈ s, w x * ((B.filter fun a => window (i a) (j a) (S x) ≠ 0).card:ℝ)) ≤
    Real.sqrt (B.card * (L:ℝ)) * Real.exp ((3/7:ℝ) * ∑ p ∈ P, 1/(p:ℝ)) := by
  have hv := moment_exp h (3/7) (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg x hx)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), pow_right_comm (1+(3/7:ℝ))]
  let D := B.filter fun a => window (i a) (j a) (S x) ≠ 0
  have hc : (D.card:ℝ) ≤ (2:ℝ)^(S x).card * L := by
    exact_mod_cast hit_count hov (S x) (fun p hp => h.primes p (h.sub x hx hp))
  have hc' : (D.card:ℝ) ≤ B.card := Nat.cast_le.mpr (card_filter_le _ _)
  rw [sq]
  refine (mul_le_mul hc' hc (by positivity) (by positivity)).trans ?_
  rw [mul_comm ((2:ℝ)^_), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)

def avg (s : Finset ι) (S : ι → Finset ℕ) (w : ι → ℝ) (i j : ℕ) :=
  ∑ x ∈ s, w x * window i j (S x)

lemma model_cs (h : Law P s S w) :
    (∑ a ∈ B, avg s S w (i a) (j a))^2 ≤
    (∑ x ∈ s, w x * ((B.filter fun a => window (i a) (j a) (S x) ≠ 0).card:ℝ)) *
      ∑ a ∈ B, model (base P) (i a) (j a) := by
  let f := fun a x => window (i a) (j a) (S x)
  have he : (∑ x ∈ s, w x * ((B.filter fun a => f a x ≠ 0).card:ℝ)) =
      ∑ a ∈ B, ∑ x ∈ s, if f a x ≠ 0 then w x else 0 := by
    rw [sum_comm (s := B)]
    exact sum_congr rfl fun x _ => by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [← moment h]
  rw [he]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul B ?_ ?_ ?_
  · exact fun a _ => sum_nonneg fun x hx => ite_nonneg (h.nonneg x hx) le_rfl
  · exact fun a _ => sum_nonneg fun x hx => mul_nonneg (h.nonneg x hx) (sq_nonneg _)
  · intro a _
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
    · exact fun x hx => ite_nonneg (h.nonneg x hx) le_rfl
    · exact fun x hx => mul_nonneg (h.nonneg x hx) (sq_nonneg _)
    · intro x _
      change (w x * f a x)^2 ≤ (if f a x ≠ 0 then w x else 0) * (w x * (f a x)^2)
      split <;> simp_all only [not_not, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] <;> nlinarith
end MvPairEight.Distribution
end
end

/-! ## route09.Clip -/
section
noncomputable section
namespace MvPairEight.ModelTransfer
open Finset MvPairEight.Distribution
open scoped Classical

variable {ι : Type*} {κ : Type} {s : Finset ι} {t : Finset κ} {P : Finset ℕ}
  {T : κ → Finset ℕ} {w : ι → ℝ} {v : κ → ℝ}
  {M : ℝ} {R i j B W : ℕ} {E : ℕ → ℝ}

theorem pieces_le {z : ℕ} (hz : 1 ≤ z) (hp : ∀ p ∈ P, p ≤ z) (R : ℕ) :
    ∀ A ∈ pieces R P, base A ≤ z^R := by
  intro A ha
  obtain ⟨ha, hc⟩ := mem_filter.mp ha
  calc
    _ ≤ ∏ _p ∈ A, z := prod_le_prod (fun p h => hp p (mem_powerset.mp ha h))
    _ = _ := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hz hc

private theorem clip_small (hp : ∀ p ∈ P, p.Prime) (hW : ∀ A ∈ pieces R P, base A ≤ W)
    (i j : ℕ) {A : Finset ℕ} (ha : A ⊆ P) :
    smallWindow R i j A = smallWindow R i (min W j) A := by
  unfold smallWindow
  refine congrArg abs (sum_congr ?_ (fun _ _ => rfl))
  ext m
  rw [mem_filter,mem_filter,mem_Ioc,mem_Ioc]
  refine ⟨fun h => ⟨⟨h.1.1,le_min ?_ h.1.2⟩,h.2⟩,
    fun h => ⟨⟨h.1.1,h.1.2.trans (min_le_right _ _)⟩,h.2⟩⟩
  have hs := base_sqfree hp
  have hm : m ∣ base P := h.2.1.trans (prod_dvd_prod_of_subset _ _ _ ha)
  have hf : m.primeFactors ⊆ P := by
    have h' := Nat.primeFactors_mono hm hs.ne_zero
    rwa [show (base P).primeFactors = P from Nat.primeFactors_prod hp] at h'
  have ht := hW m.primeFactors (mem_filter.mpr ⟨mem_powerset.mpr hf,h.2.2⟩)
  rwa [show base m.primeFactors = m from
    Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hm)] at ht

theorem clip_mean (law : Law P t T v) (hW : ∀ A ∈ pieces R P, base A ≤ W) (i j : ℕ) :
    avg t T v i j ≤ avg t T v i (min W j) +
      2 * (Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R) := by
  have he : (∑ x ∈ t, v x * smallWindow R i j (T x)) =
      ∑ x ∈ t, v x * smallWindow R i (min W j) (T x) := by
    refine sum_congr rfl fun x hx => ?_
    rw [clip_small law.primes hW i j (law.sub x hx)]
  have h1 := (abs_le.mp (smallWindow_mean law R i j)).1
  have h2 := (abs_le.mp (smallWindow_mean law R i (min W j))).2
  unfold avg
  linarith only [h1,h2,he]

theorem live_lt (hW : ∀ A ∈ pieces R P, base A ≤ W)
    (hl : live P R i j) : i < W := by
  obtain ⟨A,ha,hh⟩ := hl
  exact (mem_Ioc.mp hh).1.trans_le (hW A ha)

theorem clipped_transfer (law : Law P t T v) (hw : ∀ x ∈ s, 0 ≤ w x)
    (y : ι → ℕ) (hM : 0 ≤ M) (hW : ∀ A ∈ pieces R P, base A ≤ W)
    (hE : ∀ A ∈ used P R i j, |sampleMass s w y (B*base A) - M / ((B*base A:ℕ):ℝ)| ≤
      E (B*base A)) {p : Prop} [Decidable p] (hp : live P R i j → p) :
    (∑ x ∈ s, w x * dataTerm P B i j (y x)) ≤
      (if p then (M / B) * avg t T v i (min W j) else 0) +
      8 * (M / B) * (Real.exp (8 * ∑ q ∈ P, 1/(q:ℝ)) / 2^R) +
      3 * (4:ℝ)^R * ∑ A ∈ used P R i j, E (B*base A) := by
  apply (sample_transfer law hw y hM hE).trans
  refine add_le_add ?_ le_rfl
  by_cases hl : live P R i j
  · rw [ite_eq_left hl,ite_eq_left (hp hl)]
    have h := mul_le_mul_of_nonneg_left (clip_mean law hW i j)
      (show 0 ≤ M/(B:ℝ) by positivity)
    unfold avg at h ⊢
    linarith only [h]
  · rw [ite_eq_right hl]
    apply add_le_add
    · split
      · exact mul_nonneg (by positivity) (sum_nonneg fun u hu =>
          mul_nonneg (law.nonneg u hu) (abs_nonneg _))
      · exact le_rfl
    · gcongr
      norm_num

theorem live_mul {Y e b j h : ℕ} (hW : ∀ A ∈ pieces R P, base A ≤ W)
    (he : 0 < e) (hb : 0 < b)
    (hl : live P R (Y/(j*e*b)) (h/(j*b))) : Y/j < e*b*W := by
  have ht := live_lt hW hl
  rw [Nat.mul_assoc,← Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (Nat.mul_pos he hb),
    Nat.mul_comm W] at ht
  exact ht

def bRange (P : Finset ℕ) (h : ℕ) := (Icc 1 h).filter ((2*base P).Coprime ·)
def factors (P : Finset ℕ) (R h Y j e b : ℕ) := used P R (Y/(j*e*b)) (h/(j*b))

theorem factor_size {Y e b h j : ℕ} (hp : ∀ p ∈ P, p.Prime)
    (ho : ∀ p ∈ P, Odd p) (hW : ∀ A ∈ pieces R P, base A ≤ W)
    (hW1 : 1 ≤ W) (he : e ∈ estrip h Y) (hb : b ∈ bRange P h)
    {A : Finset ℕ} (ha : A ∈ factors P R h Y j e b) :
    Odd (e*b*base A) ∧ Y/j < (e*b*base A)*W ∧ e*b*base A ≤ h^2*W := by
  obtain ⟨he,he',_⟩ := mem_filter.mp he
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  obtain ⟨he0,heh⟩ := mem_Icc.mp he
  obtain ⟨hb0,hbh⟩ := mem_Icc.mp hb
  have hA : A ⊆ P := used_sub ha
  have ha0 := Nat.pos_of_ne_zero (base_sqfree (P:=A) (fun p h => hp p (hA h))).ne_zero
  have hodd : Odd (base A) := by
    apply Finset.prod_induction _ Odd
    · exact fun _ _ => Odd.mul
    · exact odd_one
    · exact fun p h => ho p (hA h)
  have hbOdd : Odd b := Nat.coprime_two_left.mp (Nat.coprime_mul_iff_left.mp hb').1
  refine ⟨((Nat.not_even_iff_odd.mp he').mul hbOdd).mul hodd, ?_⟩
  have hlarge (ha : A ∈ exceptional R (Y/(j*e*b)) (h/(j*b)) P) :
      Y/j < e*b*base A*W ∧ e*b*base A ≤ h^2*W := by
    obtain ⟨_,_,hh⟩ := mem_filter.mp ha
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hh
    rw [Nat.mul_assoc,← Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (Nat.mul_pos he0 hb0),
      Nat.mul_comm (base A)] at hlo
    rw [Nat.mul_comm j b, ← Nat.div_div_eq_div_mul] at hhi
    have hh' : base A ≤ h/b := hhi.trans (Nat.div_le_self _ _)
    have hbA := (Nat.le_div_iff_mul_le hb0).mp hh'
    rw [Nat.mul_comm (base A)] at hbA
    refine ⟨hlo.trans_le (Nat.le_mul_of_pos_right _ hW1), ?_⟩
    rw [Nat.mul_assoc, sq]
    exact (Nat.mul_le_mul heh hbA).trans (Nat.le_mul_of_pos_right _ hW1)
  unfold factors used at ha
  split_ifs at ha with hl
  · rcases mem_union.mp ha with hh|hh
    · refine ⟨(live_mul hW he0 hb0 hl).trans_le ?_, ?_⟩
      · exact Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right _ ha0)
      · rw [sq]
        exact Nat.mul_le_mul (Nat.mul_le_mul heh hbh) (hW A hh)
    · exact hlarge hh
  · exact hlarge ha

end MvPairEight.ModelTransfer
end
end

/-! ## route09.Multiplicity -/
section
noncomputable section
namespace MvPairEight.ModelTransfer
open Finset MvPairEight.Distribution
open scoped Classical

variable {P K : Finset ℕ} {R h Y j W D : ℕ} {E : ℕ → ℝ}

private abbrev Entry := Σ _ : ℕ × ℕ, Finset ℕ

private def entries (P : Finset ℕ) (R h Y j : ℕ) : Finset Entry :=
  (estrip h Y ×ˢ bRange P h).sigma fun z => factors P R h Y j z.1 z.2

private def modulus (z : Entry) := z.1.1*z.1.2*base z.2

private theorem entry_info {z : Entry} (hz : z ∈ entries P R h Y j) :
    z.1.1 ∈ estrip h Y ∧ z.1.2 ∈ bRange P h ∧ z.2 ∈ factors P R h Y j z.1.1 z.1.2 := by
  obtain ⟨h1,h2⟩ := mem_sigma.mp hz
  exact ⟨(mem_product.mp h1).1,(mem_product.mp h1).2,h2⟩

private theorem entry_bound {z : Entry} (hz : z ∈ entries P R h Y j) :
    vm z.1.1 ≤ Real.log h := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp (entry_info hz).1).1
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (Nat.cast_pos.mpr h1) (Nat.cast_le.mpr h2))

private theorem entry_count (hp : ∀ p ∈ P, p.Prime) (R h Y j m : ℕ) :
    ((entries P R h Y j).filter (fun z => modulus z = m)).card ≤ m.divisors.card^2 := by
  rw [sq,← card_product]
  apply card_le_card_of_injOn Sigma.fst
  · intro z hz
    obtain ⟨hz0,rfl⟩ := mem_filter.mp hz
    obtain ⟨he,hb,ha⟩ := entry_info hz0
    have he0 := (mem_Icc.mp (mem_filter.mp he).1).1
    have hb0 := (mem_Icc.mp (mem_filter.mp hb).1).1
    have ha0 := (base_sqfree (P:=z.2) (fun p h => hp p (used_sub ha h))).ne_zero
    have hm : modulus z ≠ 0 := mul_ne_zero (mul_ne_zero (Nat.ne_of_gt he0)
      (Nat.ne_of_gt hb0)) ha0
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left
      (dvd_mul_right _ _) _,hm⟩, Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _,hm⟩⟩
  · intro z hz z' hz' hh
    obtain ⟨hz,hzm⟩ := mem_filter.mp hz
    obtain ⟨hz',hzm'⟩ := mem_filter.mp hz'
    obtain ⟨he,hb,ha⟩ := entry_info hz
    have he0 := (mem_Icc.mp (mem_filter.mp he).1).1
    have hb0 := (mem_Icc.mp (mem_filter.mp hb).1).1
    have heq : z.1.1*z.1.2*base z.2 = z'.1.1*z'.1.2*base z'.2 := hzm.trans hzm'.symm
    rw [← hh] at heq
    have ha' := (entry_info hz').2.2
    have hpf : (base z.2).primeFactors = z.2 :=
      Nat.primeFactors_prod (fun p h => hp p (used_sub ha h))
    have hpf' : (base z'.2).primeFactors = z'.2 :=
      Nat.primeFactors_prod (fun p h => hp p (used_sub ha' h))
    have hval := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos he0 hb0) heq
    exact Sigma.ext hh (heq_of_eq (hpf.symm.trans
      ((congrArg Nat.primeFactors hval).trans hpf')))

theorem summed_error (hp : ∀ p ∈ P, p.Prime)
    (hK : ∀ e ∈ estrip h Y, ∀ b ∈ bRange P h, ∀ A ∈ factors P R h Y j e b, e*b*base A ∈ K)
    (hD : ∀ m ∈ K, m.divisors.card ≤ D) (hE : ∀ m ∈ K, 0 ≤ E m) :
    (∑ e ∈ estrip h Y, vm e * ∑ b ∈ bRange P h,
      ∑ A ∈ factors P R h Y j e b, E (e*b*base A)) ≤
      Real.log h * (D:ℝ)^2 * ∑ m ∈ K, E m := by
  have hmap : ∀ z ∈ entries P R h Y j, modulus z ∈ K := by
    intro z hz
    obtain ⟨he,hb,ha⟩ := entry_info hz
    exact hK _ he _ hb _ ha
  calc
    _ = ∑ z ∈ entries P R h Y j, vm z.1.1 * E (modulus z) := by
      rw [entries,sum_sigma,sum_product]
      simp only [modulus,mul_sum]
    _ ≤ _ := by
      rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
      refine sum_le_sum fun m hm => ?_
      have hc := (entry_count hp R h Y j m).trans (Nat.pow_le_pow_left (hD m hm) 2)
      calc
        _ ≤ ∑ _z ∈ (entries P R h Y j).filter (fun z => modulus z = m),
            Real.log h * E m := by
          refine sum_le_sum fun z hz => ?_
          obtain ⟨hz,he⟩ := mem_filter.mp hz
          rw [he]
          exact mul_le_mul_of_nonneg_right (entry_bound hz) (hE m hm)
        _ ≤ ((D^2:ℕ):ℝ) * (Real.log h * E m) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
            (mul_nonneg (Real.log_natCast_nonneg h) (hE m hm))
        _ = _ := by push_cast; ring

end MvPairEight.ModelTransfer
end
end

/-! ## route09.Aggregate -/
section
noncomputable section
namespace MvPairEight.ModelTransfer
open Finset MvPairEight.Distribution
open scoped Classical

variable {ι : Type*} {κ : Type} {s : Finset ι} {t : Finset κ} {P K : Finset ℕ}
  {T : κ → Finset ℕ} {w : ι → ℝ} {v : κ → ℝ} {M : ℝ} {R h Y j W D : ℕ}

def modelTotal (t : Finset κ) (T : κ → Finset ℕ) (v : κ → ℝ)
    (P : Finset ℕ) (h Y j W : ℕ) :=
  ∑ e ∈ estrip h Y, vm e / e *
    ∑ b ∈ ((Icc 1 h).filter ((2*base P).Coprime ·)).filter (fun b => Y/j < e*b*W),
      (1/(b:ℝ)) * avg t T v (Y/(j*e*b)) (min W (h/(j*b)))

def modelTail (P : Finset ℕ) (h Y R : ℕ) :=
  8 * (Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R) *
    (∑ e ∈ estrip h Y, vm e / e) * (∑ b ∈ Icc 1 h, 1/(b:ℝ))

theorem datum_nonneg (P : Finset ℕ) (h Y j y : ℕ) : 0 ≤ datum P h Y j y :=
  sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (sum_nonneg fun _ _ => abs_nonneg _)

private theorem model_eq (t : Finset κ) (T : κ → Finset ℕ) (v : κ → ℝ)
    (P : Finset ℕ) (h Y j W : ℕ) (M : ℝ) :
    (∑ e ∈ estrip h Y, vm e * ∑ b ∈ bRange P h,
       if Y/j < e*b*W then M / ((e*b:ℕ):ℝ) * avg t T v (Y/(j*e*b)) (min W (h/(j*b)))
       else 0) = M * modelTotal t T v P h Y j W := by
  unfold modelTotal
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem tail_le (P : Finset ℕ) (h Y R : ℕ) (hM : 0 ≤ M) :
    (∑ e ∈ estrip h Y, vm e * ∑ b ∈ bRange P h,
      8 * (M / ((e*b:ℕ):ℝ)) * (Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R)) ≤
    M * modelTail P h Y R := by
  let C := Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R
  have hsub : (∑ b ∈ bRange P h, 1/(b:ℝ)) ≤ ∑ b ∈ Icc 1 h, 1/(b:ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hv : 0 ≤ ∑ e ∈ estrip h Y, vm e / e := sum_nonneg fun _ _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hc : 0 ≤ C := by unfold C; positivity
  calc
    _ = M * (8 * C * (∑ e ∈ estrip h Y, vm e / e) * (∑ b ∈ bRange P h, 1/(b:ℝ))) := by
      conv_rhs => rw [mul_sum (estrip h Y),sum_mul,mul_sum (estrip h Y)]
      refine sum_congr rfl fun e _ => ?_
      unfold C
      simp only [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [Nat.cast_mul]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub
      (mul_nonneg (mul_nonneg (by norm_num) hc) hv)) hM

theorem datum_transfer (law : Law P t T v) (hw : ∀ x ∈ s, 0 ≤ w x)
    (y : ι → ℕ) (hM : 0 ≤ M) (ho : ∀ p ∈ P, Odd p)
    (hW : ∀ A ∈ pieces R P, base A ≤ W) (hW1 : 1 ≤ W)
    (hK : ∀ m : ℕ, Odd m → Y/j < m*W → m ≤ h^2*W → m ∈ K)
    (hD : ∀ m ∈ K, m.divisors.card ≤ D) :
    (∑ x ∈ s, w x * datum P h Y j (y x)) ≤
      M * modelTotal t T v P h Y j W + M * modelTail P h Y R +
      3 * (4:ℝ)^R * (Real.log h * (D:ℝ)^2 *
        ∑ m ∈ K, |sampleMass s w y m - M / (m:ℝ)|) := by
  let E : ℕ → ℝ := fun m => |sampleMass s w y m - M / (m:ℝ)|
  have hmap : ∀ e ∈ estrip h Y, ∀ b ∈ bRange P h,
      ∀ A ∈ factors P R h Y j e b, e*b*base A ∈ K := by
    intro e he b hb A ha
    obtain ⟨hm,hl,hu⟩ := factor_size law.primes ho hW hW1 he hb ha
    exact hK _ hm hl hu
  calc
    _ = ∑ e ∈ estrip h Y, vm e * ∑ b ∈ bRange P h,
          ∑ x ∈ s, w x * dataTerm P (e*b) (Y/(j*e*b)) (h/(j*b)) (y x) := by
      unfold datum bRange
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
      ring
    _ ≤ ∑ e ∈ estrip h Y, vm e * ∑ b ∈ bRange P h,
          ((if Y/j < e*b*W then M / ((e*b:ℕ):ℝ) * avg t T v (Y/(j*e*b)) (min W (h/(j*b)))
            else 0) +
          8 * (M / ((e*b:ℕ):ℝ)) * (Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R) +
          3 * (4:ℝ)^R * ∑ A ∈ factors P R h Y j e b, E (e*b*base A)) := by
      refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left (sum_le_sum fun b hb => ?_)
        ArithmeticFunction.vonMangoldt_nonneg
      exact clipped_transfer (B:=e*b) (E:=E) law hw y hM hW (fun _ _ => le_rfl)
        (live_mul hW (mem_Icc.mp (mem_filter.mp he).1).1 (mem_Icc.mp (mem_filter.mp hb).1).1)
    _ ≤ _ := by
      simp only [sum_add_distrib, mul_add]
      rw [model_eq]
      refine add_le_add (add_le_add le_rfl (tail_le P h Y R hM)) ?_
      have ht := mul_le_mul_of_nonneg_left (summed_error (E:=E) law.primes hmap hD
        (fun _ _ => abs_nonneg _)) (show (0:ℝ) ≤ 3*4^R by positivity)
      apply le_trans _ ht
      simp only [mul_sum]
      refine sum_le_sum fun e _ => sum_le_sum fun b _ => sum_le_sum fun A _ => ?_
      exact le_of_eq (by ring)

end MvPairEight.ModelTransfer
end
end

/-! ## ModelBound -/
section
noncomputable section
namespace MvPairEight.Distribution
open Finset Real ErdosStraus.PrimeEstimates.Mertens
open scoped Classical

theorem support_and_moment (dav : MvPairEight.Input02.Estimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι κ : Type} {s : Finset ι} {S : ι → Finset ℕ} {w : ι → ℝ}
        {P : Finset ℕ} {B : Finset κ} {i j : κ → ℕ} {z L W : ℕ},
      Law P s S w → 2 ≤ z → P ⊆ primesUpTo z →
      (∀ p : ℕ, p.Prime → p ≤ z → p ∣ 2 * base P) →
      (∀ a ∈ B, j a ≤ W) →
      (∀ v : ℕ, 0 < v → overlap B (fun a => i a / v) (fun a => j a / v) L) →
      (∑ a ∈ B, avg s S w (i a) (j a))^2 ≤
        Real.sqrt (B.card * (L:ℝ)) * ((Real.log z) ^ (3/7:ℝ)) *
        (C * (Real.log z) * ((1 + Real.log ((z*W:ℕ):ℝ)) / Real.log z)^2 * (L:ℝ)^2) := by
  obtain ⟨D,hD,hmod⟩ := model_family dav
  obtain ⟨F,hF,he⟩ := euler_budget
  obtain ⟨G,hG,hg⟩ := prime_budget
  refine ⟨Real.exp (3/7*G)*F*4*D^2,by positivity,?_⟩
  intro ι κ s S w P B i j z L W law hz hp hall hj hov
  have hlog : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hU := base_sqfree law.primes
  have hu : 0 < base P := Nat.pos_of_ne_zero hU.ne_zero
  have hr := he z (base P) hz hu (by
    rwa [show (base P).primeFactors = P from Nat.primeFactors_prod law.primes])
  have hprob := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hg z hz _ hp)
    (by norm_num : 0 ≤ (3/7:ℝ)))
  rw [mul_add, Real.exp_add, mul_comm (3/7:ℝ) (Real.log _),
    ← Real.rpow_def_of_pos hlog] at hprob
  have hmass := mass_bound (W:=W) hz hall
  have he' := (energy_bound (W:=W) hU).trans (mul_le_mul hr
    (pow_le_pow_left₀ (mass_nonneg _ _) hmass 2) (sq_nonneg _) (by positivity))
  have hm := (hmod B i j _ W L hU hj hov).trans
    (mul_le_mul_of_nonneg_right he' (sq_nonneg _))
  have hu' := (support_bound law hov).trans (mul_le_mul_of_nonneg_left hprob (Real.sqrt_nonneg _))
  have hn : 0 ≤ ∑ a ∈ B, model (base P) (i a) (j a) := by
    simp_rw [← moment law]
    exact sum_nonneg fun _ _ => sum_nonneg fun x hx => mul_nonneg (law.nonneg x hx) (sq_nonneg _)
  refine (model_cs law).trans ((mul_le_mul hu' hm hn (by positivity)).trans_eq ?_)
  ring

/-- Apply the unweighted model to one maximizing window per occupied dyadic bin. -/
theorem sum_over_bins {ι κ : Type} [Inhabited ι] (s : Finset ι) (b : ι → κ) (f w : ι → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hf : ∀ a ∈ s, 0 ≤ f a)
    {M : ℝ} (hm : ∀ v ∈ s.image b, (∑ a ∈ s with b a = v, w a) ≤ M) :
    ∃ g : κ → ι, (∀ v ∈ s.image b, ∃ a ∈ s, b a = v ∧ g v = a) ∧
      (∑ a ∈ s, w a * f a) ≤ M * ∑ v ∈ s.image b, f (g v) := by
  have pick (v : κ) : ∃ i : ι, v ∈ s.image b → ∃ a ∈ s, b a = v ∧ i = a ∧
      ∀ t ∈ s, b t = v → f t ≤ f a := by
    by_cases hv : v ∈ s.image b
    · obtain ⟨a,ha,hav⟩ := mem_image.mp hv
      obtain ⟨u,hu,hu'⟩ := exists_max_image (s.filter (fun t => b t = v)) f
        ⟨a,mem_filter.mpr ⟨ha,hav⟩⟩
      obtain ⟨hus,huv⟩ := mem_filter.mp hu
      exact ⟨u,fun _ => ⟨u,hus,huv,rfl,fun t ht he => hu' _ (mem_filter.mpr ⟨ht,he⟩)⟩⟩
    · exact ⟨default, fun h => (hv h).elim⟩
  choose g hg using pick
  refine ⟨g,fun v hv => ?_,?_⟩
  · obtain ⟨u,hu,hv',hgu,_⟩ := hg v hv
    exact ⟨u,hu,hv',hgu⟩
  rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem b ha),mul_sum]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨u,hu,_,hgu,hle⟩ := hg v hv
  rw [hgu]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm v hv) (hf u hu))
  rw [sum_mul]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨ha,hav⟩ := mem_filter.mp ha
  exact mul_le_mul_of_nonneg_left (hle _ ha hav) (hw a ha)
end MvPairEight.Distribution
end
end

/-! ## route08.Rough -/
section
/-! Uniform reciprocal mass of rough integers on intervals.
The sifted count uses Goldbach.ShortShift.sifted_bound at shift zero.
The unit-density Euler product calculation follows Dy18.Selberg, using
the Selberg estimates in BinaryShiftShortMixedEnergy (Apache 2.0). -/

noncomputable section
namespace MvPairEight
open Finset
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open OAI.Problem337
open scoped Classical

private lemma rough_denominator {z : ℕ} (hz : 2 ≤ z) :
    Real.log (z:ℝ) ≤ 2 * GoldbachSelberg.denominator 0 (primorial z) (z^8) := by
  have heuler : (∏ p ∈ z.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) = CentralSelberg.mass 0 z := by
    unfold CentralSelberg.mass
    refine prod_congr rfl fun p hp => ?_
    have hprime := Nat.prime_of_mem_primesLE hp
    have hpos : 0 < 1 - (p:ℝ)⁻¹ := sub_pos.mpr
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hprime.one_lt))
    rw [CentralSelberg.wgt, CentralSelberg.rho, goldbachSieveDensity_prime 0 p hprime,
      ite_eq_left (dvd_zero p), one_div]
    have hp' := mul_inv_cancel₀ hpos.ne'
    rw [sub_mul,one_mul] at hp'
    linarith only [hp']
  have hlog : Real.log (z:ℝ) ≤ Real.log ((z:ℝ)+1) :=
    Real.log_le_log (by positivity) (by linarith)
  exact hlog.trans (((CentralSelberg.harmonic_product z).trans_eq heuler).trans
    (CentralSelberg.retained 0 z (dvd_zero 2) hz))

private lemma rough_remainder {z B : ℕ} (hz : 2 ≤ z) (hB : z^49 ≤ B) :
    ((z^8:ℕ):ℝ)^2 * (1 + Real.log ((z^8:ℕ):ℝ))^4 * Real.log (z:ℝ) ≤ B := by
  have hz' : 0 < z := lt_of_lt_of_le (by decide) hz
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < ((z^8:ℕ):ℝ))
  have hlog' := Real.log_le_sub_one_of_pos (by positivity : 0 < (z:ℝ))
  have h0 := Real.log_natCast_nonneg z
  have h8 := Real.log_natCast_nonneg (z^8)
  calc
    _ ≤ ((z^8:ℕ):ℝ)^2 * ((z^8:ℕ):ℝ)^4 * (z:ℝ) := by
      have hs : 1 + Real.log ((z^8:ℕ):ℝ) ≤ ((z^8:ℕ):ℝ) := by linarith only [hlog]
      have hs' : Real.log (z:ℝ) ≤ z := by linarith only [hlog']
      gcongr
    _ = (z:ℝ)^49 := by rw [Nat.cast_pow]; ring
    _ ≤ _ := by exact_mod_cast hB

theorem rough_count (a B z : ℕ) (hz : 2 ≤ z) (hB : z^49 ≤ B) :
    (((Ioc a (a+B)).filter (fun b => (primorial z).Coprime b)).card : ℝ) ≤
      3 * (B:ℝ) / Real.log (z:ℝ) := by
  have hz8 : 1 ≤ z^8 := one_le_pow₀ (by omega)
  have hD := GoldbachSelberg.denominator_pos 0 (primorial z) (dvd_zero 2)
    (squarefree_primorial z) hz8
  have hL : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hs := Goldbach.ShortShift.sifted_bound 0 (a+1) B (primorial z) (z^8)
    (dvd_zero 2) (squarefree_primorial z) hz8
  refine le_trans ?_ (hs.trans ?_)
  · apply Nat.cast_le.mpr
    refine card_le_card fun b hb => ?_
    obtain ⟨hb,hc⟩ := mem_filter.mp hb
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hb
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by simpa using hc.mul_right hc⟩
  · rw [le_div_iff₀ hL,add_mul]
    have ht := (div_mul_eq_mul_div (B:ℝ)
      (GoldbachSelberg.denominator 0 (primorial z) (z^8)) (Real.log z))
    rw [ht]
    have hm : (B:ℝ) * Real.log (z:ℝ) / GoldbachSelberg.denominator 0 (primorial z) (z^8)
        ≤ 2 * (B:ℝ) := by
      rw [div_le_iff₀ hD]
      convert mul_le_mul_of_nonneg_left (rough_denominator hz) (Nat.cast_nonneg B) using 1
      ring
    linarith only [hm,rough_remainder hz hB]

theorem rough_dyadic (B z : ℕ) (hz : 2 ≤ z) (hB : z^49 ≤ B) :
    (∑ b ∈ (Ioc B (2*B)).filter (fun b => (primorial z).Coprime b), (1:ℝ)/b) ≤
      3 / Real.log (z:ℝ) := by
  have hB0 : 0 < B := (pow_pos (by omega : 0 < z) 49).trans_le hB
  have hB' : 0 < (B:ℝ) := Nat.cast_pos.mpr hB0
  rw [two_mul]
  calc
    _ ≤ ∑ _ ∈ (Ioc B (B+B)).filter (fun b => (primorial z).Coprime b), (1:ℝ)/B := by
      refine sum_le_sum fun b hb => div_le_div_of_nonneg_left zero_le_one hB' ?_
      exact Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hb).1).1.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul, mul_one_div, div_le_iff₀ hB']
      exact (rough_count B B z hz hB).trans_eq (by ring)

theorem rough_window (B z l : ℕ) (hz : 2 ≤ z) (hB : z^49 ≤ B) :
    (∑ b ∈ (Ioc B (2^l*B)).filter (fun b => (primorial z).Coprime b), (1:ℝ)/b) ≤
      3 * (l:ℝ) / Real.log (z:ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 : B ≤ 2^l * B := Nat.le_mul_of_pos_left B (by positivity)
    have h2 : 2^l * B ≤ 2*(2^l * B) := Nat.le_mul_of_pos_left _ (by decide)
    rw [pow_succ', mul_assoc, sum_filter,← sum_Ioc_consecutive _ h1 h2,
      ← sum_filter, ← sum_filter]
    refine (add_le_add ih (rough_dyadic _ z hz (hB.trans h1))).trans_eq ?_
    push_cast
    ring

theorem rough_iff (z b : ℕ) :
    (primorial z).Coprime b ↔ ∀ p : ℕ, p.Prime → p ∣ b → z < p := by
  constructor
  · intro h p hp hd
    by_contra! hle
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_primorial_iff.mpr hle) hd) h
  · intro h
    exact Nat.coprime_of_dvd fun p hp hpd hpb =>
      not_le.mpr (h p hp hpb) (hp.dvd_primorial_iff.mp hpd)

end MvPairEight
end
end

/-! ## route08.Bins -/
section
/-! Dyadic bins for the large, rough part of the Möbius variable. -/

namespace MvPairEight
open Finset
open scoped Classical

variable {B : Finset ℕ} {b : ℕ → ℕ} {J e Y h W l n v w : ℕ}

/-- Any finite set of integer labels of diameter at most D has ≤ D+1 elements. -/
private lemma bins_card {S : Finset ℕ} {D : ℕ}
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≤ w + D) : S.card ≤ D+1 := by
  by_cases he : S.Nonempty
  · let a := S.min' he
    have ha : a ∈ S := min'_mem S he
    have hsub : S ⊆ Icc a (a+D) :=
      fun v hv => mem_Icc.mpr ⟨min'_le _ _ hv, hd v hv a ha⟩
    refine (card_le_card hsub).trans ?_
    rw [Nat.card_Icc]
    omega
  · simp [not_nonempty_iff_eq_empty.mp he]

private lemma undivide {x y m n : ℕ} (hn : 0 < n) (hm : m ∈ Ioc (x/n) (y/n)) :
    m*n ∈ Ioc x y := by
  rw [mem_Ioc, Nat.div_lt_iff_lt_mul hn, Nat.le_div_iff_mul_le hn] at hm
  exact mem_Ioc.mpr hm

/-- Two witnesses in the windows force the corresponding bin indices to
be close whenever their size ratio is bounded. -/
private lemma bin_dist (hJ : 0 < J) (he : 0 < e) (hsize : h*e ≤ Y*2^l)
    (hv : b v ∈ block v) (hw : b w ∈ block w) {a c D : ℕ}
    (ha : a ∈ Ioc (Y/(J*e*b v)) (min W (h/(J*b v))))
    (hc : c ∈ Ioc (Y/(J*e*b w)) (min W (h/(J*b w))))
    (hratio : c ≤ a * 2^D) :
    v ≤ w + (l+D) := by
  obtain ⟨hva,_⟩ := mem_Ioc.mp hv
  obtain ⟨hwa,hwb⟩ := mem_Ioc.mp hw
  have hbv : 0 < b v := (by positivity : 0 < 2^v).trans hva
  have hbw : 0 < b w := (by positivity : 0 < 2^w).trans hwa
  have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp ha).1
  have hahi := (Nat.le_div_iff_mul_le (Nat.mul_pos hJ hbv)).mp
    ((mem_Ioc.mp ha).2.trans (min_le_right _ _))
  have hclo := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos hJ he) hbw)).mp
    (mem_Ioc.mp hc).1
  have hdist : 2^v * (J*e*a) < 2^(w+1+(l+D)) * (J*e*a) := by
    calc
      _ ≤ b v * (J*e*a) := Nat.mul_le_mul_right _ hva.le
      _ = a * (J*b v) * e := by ring
      _ ≤ h * e := Nat.mul_le_mul_right e hahi
      _ ≤ Y * 2^l := hsize
      _ < c * (J*e*b w) * 2^l := Nat.mul_lt_mul_of_pos_right hclo (by positivity)
      _ ≤ (a*2^D) * (J*e*2^(w+1)) * 2^l :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hratio (Nat.mul_le_mul_left _ hwb))
      _ = _ := by rw [pow_add 2 (w+1),pow_add 2 l D]; ring
  have hp := Nat.lt_of_mul_lt_mul_right hdist
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
  omega

/-- No more than l+2 bins can have their dilated windows meet a fixed
dyadic interval. We keep l+5 to share the endpoint budget. -/
theorem bin_overlap (hJ : 0 < J) (he : 0 < e) (hsize : h*e ≤ Y*2^l)
    (hb : ∀ v ∈ B, b v ∈ block v) (n : ℕ) (hn : 0 < n) :
    overlap B (fun v => Y/(J*e*b v)/n) (fun v => min W (h/(J*b v))/n) (l+5) := by
  constructor
  · refine le_trans (bins_card (D:=l+1) ?_) (by omega)
    intro v hv w hw
    obtain ⟨hv,ha⟩ := mem_filter.mp hv
    obtain ⟨hw,hc⟩ := mem_filter.mp hw
    exact bin_dist hJ he hsize (hb v hv) (hb w hw) (undivide hn ha) (undivide hn hc)
      (show 1*n ≤ 1*n*2^1 by omega)
  · intro r
    refine le_trans (bins_card (D:=l+1) ?_) (by omega)
    intro v hv w hw
    obtain ⟨hv,a,ha⟩ := mem_filter.mp hv
    obtain ⟨hw,c,hc⟩ := mem_filter.mp hw
    obtain ⟨ha1,ha2⟩ := mem_inter.mp ha
    obtain ⟨hc1,hc2⟩ := mem_inter.mp hc
    refine bin_dist hJ he hsize (hb v hv) (hb w hw)
      (undivide hn ha2) (undivide hn hc2) ?_
    have hlo := (mem_Ioc.mp ha1).1
    have hhi := (mem_Ioc.mp hc1).2
    rw [pow_succ] at hhi
    rw [mul_right_comm a n]
    exact Nat.mul_le_mul_right n (by omega)

/-- The total number of active bins is logarithmic in the cutoff W. -/
theorem bin_support (hJ : 0 < J) (he : 0 < e) (hsize : h*e ≤ Y*2^l)
    (hb : ∀ v ∈ B, b v ∈ block v)
    (hne : ∀ v ∈ B, (Ioc (Y/(J*e*b v)) (min W (h/(J*b v)))).Nonempty) :
    B.card ≤ 1 + Nat.log 2 W + (l+5) := by
  refine le_trans (bins_card (D:=l+(Nat.log 2 W+1)) ?_) (by omega)
  intro v hv w hw
  obtain ⟨a,ha⟩ := hne v hv
  obtain ⟨c,hc⟩ := hne w hw
  have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp ha).1
  have hcW : c ≤ W := (mem_Ioc.mp hc).2.trans (min_le_left _ _)
  exact bin_dist hJ he hsize (hb v hv) (hb w hw) ha hc
    (hcW.trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) W).le.trans
      (Nat.le_mul_of_pos_left _ ha0)))

end MvPairEight
end

/-! ## route08.BinModel -/
section
/-! A rough reciprocal sum against the expected absolute Möbius window,
by representatives of the dyadic bins that can meet a nonempty window. -/

noncomputable section
namespace MvPairEight.Distribution
open Finset Filter ErdosStraus.PrimeEstimates.Mertens
open scoped Classical

variable {ι : Type} {P : Finset ℕ} {s : Finset ι} {S : ι → Finset ℕ} {w : ι → ℝ}
    {z W J e h Y l : ℕ}

private def label (b : ℕ) := Nat.log 2 (b-1)

private lemma mem_label (b : ℕ) (hb : 1 < b) : b ∈ block (label b) := by
  have hlo := Nat.pow_log_le_self 2 (show b-1 ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b-1)
  rw [block,mem_Ioc,label]
  omega

private lemma by_label {T : Finset ℕ} (hz : 2 ≤ z)
    (ht : ∀ b ∈ T, z^50 < b ∧ (primorial z).Coprime b) :
    ∀ v ∈ T.image label, (∑ b ∈ T with label b = v, (1:ℝ)/b) ≤ 3 / Real.log (z:ℝ) := by
  intro v hv
  have hz50 : 1 ≤ z^50 := one_le_pow₀ (by omega)
  have hsub : (T.filter fun b => label b = v) ⊆
      (Ioc (2^v) (2*2^v)).filter (fun b => (primorial z).Coprime b) := by
    intro b hb
    obtain ⟨hb,hv⟩ := mem_filter.mp hb
    obtain ⟨hlarge,hco⟩ := ht b hb
    have hm := mem_label b (hz50.trans_lt hlarge)
    rw [hv,block,pow_succ'] at hm
    exact mem_filter.mpr ⟨hm,hco⟩
  obtain ⟨b,hb,hv⟩ := mem_image.mp hv
  have hupper := (mem_Ioc.mp (mem_filter.mp (hsub (mem_filter.mpr ⟨hb,hv⟩))).1).2
  have hB : z^49 ≤ 2^v := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ ≤ z * z^49 := Nat.mul_le_mul_right _ hz
      _ = z^50 := (pow_succ' z 49).symm
      _ ≤ _ := (ht b hb).1.le.trans hupper
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (rough_dyadic _ z hz hB)

def binCost (C : ℝ) (z W l : ℕ) :=
  let L : ℕ := l+5
  let D : ℕ := 1+Nat.log 2 W+L
  3 / Real.log (z:ℝ) * Real.sqrt (
    Real.sqrt ((D:ℝ)*(L:ℝ)) * ((Real.log z)^(3/7:ℝ)) *
    (C * Real.log z * ((1 + Real.log ((z*W:ℕ):ℝ)) / Real.log z)^2 * (L:ℝ)^2))

theorem bin_cost (dav : MvPairEight.Input02.Estimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {s : Finset ι} {S : ι → Finset ℕ} {w : ι → ℝ}
      {P : Finset ℕ} {z W J e h Y l : ℕ},
      Law P s S w → 2 ≤ z → P ⊆ primesUpTo z →
      (∀ p : ℕ, p.Prime → p ≤ z → p ∣ 2 * base P) →
      0 < J → 0 < e → h*e ≤ Y*2^l →
      ∀ T : Finset ℕ, (∀ b ∈ T, z^50 < b ∧ (primorial z).Coprime b) →
      (∑ b ∈ T, (1:ℝ)/b * avg s S w (Y/(J*e*b)) (min W (h/(J*b)))) ≤ binCost C z W l := by
  obtain ⟨C,hC,hmodel⟩ := support_and_moment dav
  refine ⟨C,hC,?_⟩
  intro ι s S w P z W J e h Y l law hz hp hall hJ he hsize T ht
  let i := fun b => Y / (J*e*b)
  let j := fun b => min W (h / (J*b))
  let f := fun b => avg s S w (i b) (j b)
  let U := T.filter fun b => (Ioc (i b) (j b)).Nonempty
  have hu : ∀ b ∈ U, z^50 < b ∧ (primorial z).Coprime b :=
    fun b hb => ht b (mem_filter.mp hb).1
  have hsum : (∑ b ∈ U, (1:ℝ)/b * f b) = ∑ b ∈ T, (1:ℝ)/b * f b := by
    refine sum_subset (filter_subset _ _) fun b hb hn => ?_
    have h0 : Ioc (i b) (j b) = ∅ := not_nonempty_iff_eq_empty.mp
      (fun h => hn (mem_filter.mpr ⟨hb,h⟩))
    simp [f,avg,window,h0]
  have hf (b : ℕ) : 0 ≤ f b :=
    sum_nonneg fun x hx => mul_nonneg (law.nonneg x hx) (abs_nonneg _)
  obtain ⟨g,hg,hbound⟩ := sum_over_bins (M:=3 / Real.log (z:ℝ)) U label f (fun b => (1:ℝ)/b)
    (fun _ _ => by positivity) (fun b _ => hf b) (by convert by_label hz hu using 1; congr!)
  let B := @Finset.image ℕ ℕ (fun x y => Classical.propDecidable (x=y)) label U
  have hb (v : ℕ) (hv : v ∈ B) : g v ∈ block v := by
    obtain ⟨b,hb,hv',heq⟩ := hg v hv
    rw [heq,← hv']
    exact mem_label b ((one_le_pow₀ (by omega : 1 ≤ z)).trans_lt (hu b hb).1)
  have hn (v : ℕ) (hv : v ∈ B) : (Ioc (i (g v)) (j (g v))).Nonempty := by
    obtain ⟨b,hb,_,heq⟩ := hg v hv
    rw [heq]
    exact (mem_filter.mp hb).2
  have hd := bin_support hJ he hsize hb hn
  have h0 : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hm := hmodel (B:=B) (i:=fun v => i (g v)) (j:=fun v => j (g v))
    (W:=W) (L:=l+5) law hz hp hall (fun _ _ => min_le_left _ _)
    (bin_overlap hJ he hsize hb)
  change (∑ b ∈ T, (1:ℝ)/b * f b) ≤ _
  rw [← hsum]
  refine hbound.trans ?_
  unfold binCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.le_sqrt_of_sq_le
  refine hm.trans ?_
  gcongr

end MvPairEight.Distribution
end
end

/-! ## route08.Scaling -/
section
/-! Explicit parameter bounds for the dyadic bins. The denominator is
log z, with z = 2^(n^560), and the smooth part has cutoff W = z^n. -/

noncomputable section
namespace MvPairEight.Distribution
open Finset Filter ErdosStraus.PrimeEstimates.Mertens
open scoped Classical

private lemma cost_scale {C x y D L t : ℝ}
    (hx : 8 ≤ x) (hC : 0 ≤ C) (hC' : C ≤ x) (hy : 1 ≤ y)
    (hy0 : x^560 ≤ 2*y) (hy1 : y ≤ x^560)
    (hD : D ≤ x^562) (hL0 : 0 ≤ L) (hL : L ≤ x^2)
    (ht0 : 0 ≤ t) (ht : t ≤ x^2) :
    3 / y * Real.sqrt (Real.sqrt (D*L) * y ^ (3/7:ℝ) * (C * y * t^2 * L^2))
      ≤ 1 / x ^ 13 := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hy' : 0 < y := zero_lt_one.trans_le hy
  have hroot : Real.sqrt (D*L) ≤ x^282 := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    refine (mul_le_mul hD hL hL0 (by positivity)).trans_eq ?_
    ring
  have hsmall : y ^ (3/7:ℝ) ≤ x^240 := by
    refine (Real.rpow_le_rpow hy'.le hy1 (by norm_num : (0:ℝ) ≤ 3/7)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hx0.le,
      show ((560:ℕ):ℝ) * (3/7:ℝ) = ((240:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hmoment : C * y * t^2 * L^2 ≤ x^569 := by
    calc
      _ ≤ x * x^560 * (x^2)^2 * (x^2)^2 := by gcongr
      _ = _ := by ring
  have htotal : Real.sqrt (Real.sqrt (D*L) * y ^ (3/7:ℝ) * (C * y * t^2 * L^2))
      ≤ x^546 := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    calc
      _ ≤ x^282 * x^240 * x^569 := by gcongr
      _ = x^1091 := by ring
      _ ≤ x^1092 := pow_le_pow_right₀ hx1 (by decide)
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ (3:ℝ)/y)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hy' (by positivity),one_mul]
  have he : 6 * x^559 ≤ x^560 := by
    exact (mul_le_mul_of_nonneg_right (by linarith only [hx] : 6 ≤ x)
      (pow_nonneg hx0.le 559)).trans_eq (pow_succ' x 559).symm
  linarith only [he,hy0]

private lemma log_of_scale (n z : ℕ) (hn : 8 ≤ n) (hz : z = 2^(n^560)) :
    2 ≤ z ∧ 1 ≤ Real.log (z:ℝ) ∧ (n:ℝ)^560 ≤ 2 * Real.log (z:ℝ) ∧
    Real.log (z:ℝ) ≤ (n:ℝ)^560 := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnp : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : 2 ≤ z := by
    rw [hz]
    exact le_self_pow₀ (by decide) (pow_ne_zero _ (by omega))
  have hlog : Real.log (z:ℝ) = (n:ℝ)^560 * Real.log 2 := by
    rw [hz,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_pow]
  have hneg : 0 ≤ (n:ℝ)^560 := by positivity
  have high : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have low : 1 ≤ 2 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlo : (n:ℝ)^560 ≤ 2 * Real.log (z:ℝ) := by
    rw [hlog,mul_left_comm]
    exact le_mul_of_one_le_right hneg low
  have hn' : (n:ℝ) ≤ (n:ℝ)^560 := le_self_pow₀ hn1 (by decide)
  exact ⟨h2,by linarith only [hn',hnp,hlo],hlo, hlog.le.trans
    (mul_le_of_le_one_right hneg high)⟩

theorem bin_cost_le {C : ℝ} (hC : 0 ≤ C) {n z W : ℕ} (hn : 8 ≤ n)
    (hnC : C ≤ (n:ℝ)) (hz : z = 2^(n^560)) (hW : W = z^n) :
    binCost C z W n ≤ 1 / (n:ℝ)^13 := by
  obtain ⟨hz2,hlog,hlo,hhi⟩ := log_of_scale n z hn hz
  have hz0 : 0 < z := by omega
  have hW0 : 0 < W := hW ▸ pow_pos hz0 n
  have hr : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hr1 : (1:ℝ) ≤ n := by linarith
  have hy : 0 < Real.log (z:ℝ) := zero_lt_one.trans_le hlog
  have hindex : Nat.log 2 W = n^561 := by
    rw [hW,hz,←pow_mul,Nat.log_pow (by decide)]
    rw [show (561:ℕ) = 560+1 by decide,pow_succ n 560]
  have hd : ((1 + Nat.log 2 W + (n+5):ℕ):ℝ) ≤ (n:ℝ)^562 := by
    rw [hindex]
    push_cast
    have hh : (n:ℝ) ≤ (n:ℝ)^561 := le_self_pow₀ hr1 (by decide)
    calc
      _ ≤ 3 * (n:ℝ)^561 := by linarith only [hh,hr]
      _ ≤ (n:ℝ) * (n:ℝ)^561 := mul_le_mul_of_nonneg_right (by linarith only [hr]) (by positivity)
      _ = _ := (pow_succ' (n:ℝ) 561).symm
  have hL : ((n+5:ℕ):ℝ) ≤ (n:ℝ)^2 := by push_cast; nlinarith only [hr]
  have hlog' : Real.log ((z*W:ℕ):ℝ) = Real.log (z:ℝ) + (n:ℝ) * Real.log (z:ℝ) := by
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),hW,Nat.cast_pow,Real.log_pow]
  have ht : (1 + Real.log ((z*W:ℕ):ℝ)) / Real.log (z:ℝ) ≤ (n:ℝ)^2 := by
    rw [div_le_iff₀ hy,hlog']
    have h0 := mul_le_mul_of_nonneg_right
      (show (n:ℝ) + 2 ≤ (n:ℝ)^2 by nlinarith only [hr]) hy.le
    linarith only [h0,hlog]
  have ht0 : 0 ≤ (1 + Real.log ((z*W:ℕ):ℝ)) / Real.log (z:ℝ) :=
    div_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) hy.le
  exact cost_scale hr hC hnC hlog hlo hhi hd (Nat.cast_nonneg _) hL ht0 ht

theorem bin_model (dav : MvPairEight.Input02.Estimate) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} {s : Finset ι} {S : ι → Finset ℕ} {w : ι → ℝ}
      {P : Finset ℕ} {z W J e h Y : ℕ},
      Law P s S w → z = 2^(n^560) → W = z^n → P ⊆ primesUpTo z →
      (∀ p : ℕ, p.Prime → p ≤ z → p ∣ 2 * base P) →
      0 < J → 0 < e → h*e ≤ Y*2^n →
      ∀ T : Finset ℕ, (∀ b ∈ T, z^50 < b ∧ (primorial z).Coprime b) →
      (∑ b ∈ T, (1:ℝ)/b * avg s S w (Y/(J*e*b)) (min W (h/(J*b)))) ≤
        1 / (n:ℝ)^13 := by
  obtain ⟨C,hC,hmodel⟩ := bin_cost dav
  filter_upwards [eventually_ge_atTop (8:ℕ),tendsto_natCast_atTop_atTop.eventually_ge_atTop C]
    with n hn hnC
  intro ι s S w P z W J e h Y law hz hW hp hall hJ he hsize T ht
  exact (hmodel law (log_of_scale n z hn hz).1 hp hall hJ he hsize T ht).trans
    (bin_cost_le hC.le hn hnC hz hW)

end MvPairEight.Distribution
end
end

/-! ## route08.PrimeModel -/
section
/-! The outer von Mangoldt sum costs one factor per dyadic interval,
including all prime powers in that interval. -/

noncomputable section
namespace MvPairEight.Distribution
open Finset Filter ErdosStraus.PrimeEstimates.Mertens
open scoped Classical

private theorem vm_half (a : ℕ) : (∑ e ∈ Ioc (a/2) a, vm e / (e:ℝ)) ≤ 14 := by
  by_cases ha : a = 0
  · simp [ha]
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hp : (∑ e ∈ Ioc 0 a, vm e) ≤ (Real.log 4 + 4) * (a:ℝ) := by
    simpa only [Chebyshev.psi,Nat.floor_natCast,vm] using
      Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg a)
  calc
    _ ≤ ∑ e ∈ Ioc (a/2) a, vm e * (2 / (a:ℝ)) := by
      refine sum_le_sum fun e he => ?_
      have h := (mem_Ioc.mp he).1
      have he0 : 0 < (e:ℝ) := Nat.cast_pos.mpr (by omega)
      have hle : (a:ℝ) ≤ 2 * e := by exact_mod_cast (show a ≤ 2 * e by omega)
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ he0 ha').mpr (by simpa using hle))
        ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ((Real.log 4 + 4) * (a:ℝ)) * (2 / (a:ℝ)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans hp) (by positivity)
    _ = (Real.log 4 + 4) * 2 := by field_simp
    _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem vm_dyadic (a n : ℕ) : (∑ e ∈ Ioc (a / 2^n) a, vm e / (e:ℝ)) ≤ 14 * (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := Nat.div_le_self (a/2^n) 2
    have h2 := Nat.div_le_self a (2^n)
    rw [pow_succ,← Nat.div_div_eq_div_mul,← sum_Ioc_consecutive _ h1 h2]
    exact (add_le_add (vm_half _) ih).trans_eq (by push_cast; ring)

theorem vm_near {h Y n : ℕ} (hs : h^2 ≤ Y*2^n)
    (E : Finset ℕ) (he : ∀ e ∈ E, Y < e*h ∧ e ≤ h) :
    (∑ e ∈ E, vm e / (e:ℝ)) ≤ 14 * (n:ℝ) := by
  have hsub : E ⊆ Ioc (h / 2^n) h := by
    intro e hmem
    obtain ⟨hlo,hhi⟩ := he e hmem
    refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_,hhi⟩
    have hh : h*h < (e*2^n)*h := by
      rw [← sq, mul_right_comm e]
      exact hs.trans_lt (Nat.mul_lt_mul_of_pos_right hlo (by positivity))
    exact Nat.lt_of_mul_lt_mul_right hh
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))).trans
      (vm_dyadic h n)

theorem prime_model (dav : MvPairEight.Input02.Estimate) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} {s : Finset ι} {S : ι → Finset ℕ} {w : ι → ℝ}
      {P : Finset ℕ} {z W J h Y : ℕ},
      Law P s S w → z = 2^(n^560) → W = z^n → P ⊆ primesUpTo z →
      (∀ p : ℕ, p.Prime → p ≤ z → p ∣ 2 * base P) →
      0 < J → h^2 ≤ Y*2^n →
      ∀ E : Finset ℕ, (∀ e ∈ E, Y < e*h ∧ e ≤ h) →
      ∀ T : ℕ → Finset ℕ, (∀ e ∈ E, ∀ b ∈ T e, z^50 < b ∧ (primorial z).Coprime b) →
      (∑ e ∈ E, vm e / (e:ℝ) * (∑ b ∈ T e, (1:ℝ)/b *
        avg s S w (Y/(J*e*b)) (min W (h/(J*b))))) ≤ 1 / (n:ℝ)^11 := by
  filter_upwards [bin_model dav, eventually_ge_atTop (14:ℕ)] with n hb hn
  intro ι s S w P z W J h Y law hz hW hp hall hJ hsize E he T ht
  calc
    _ ≤ ∑ e ∈ E, vm e / (e:ℝ) * (1 / (n:ℝ)^13) := by
      refine sum_le_sum fun e hem => mul_le_mul_of_nonneg_left ?_
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
      obtain ⟨hlo,hhi⟩ := he e hem
      have he0 : 0 < e := Nat.pos_of_ne_zero (fun h => by simp [h] at hlo)
      have hs : h*e ≤ Y*2^n := (Nat.mul_le_mul_left h hhi).trans (by rwa [← sq])
      exact hb law hz hW hp hall hJ he0 hs (T e) (ht e hem)
    _ ≤ 14 * (n:ℝ) * (1 / (n:ℝ)^13) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (vm_near hsize E he) (by positivity)
    _ ≤ (n:ℝ) * n * (1 / (n:ℝ)^13) := by
      have hr : (14:ℝ) ≤ n := by exact_mod_cast hn
      gcongr
    _ = _ := by
      have hr : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
      field_simp

end MvPairEight.Distribution
end
end
