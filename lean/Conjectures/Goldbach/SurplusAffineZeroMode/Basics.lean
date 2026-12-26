import Mathlib
import Conjectures.Goldbach.SurplusAffineMarks

open Finset Filter
open scoped Classical
noncomputable section
namespace AffineZero

def sigma (N : ℕ) : ℝ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
def L (N : ℕ) := Real.log (N : ℝ)
def Y (N : ℕ) := Real.sqrt N * Real.exp (-3 * (Real.log (L N))^4)
def lo (N : ℕ) := (N : ℝ)/(L N)^300
def mu (d : ℕ) := (ArithmeticFunction.moebius d : ℝ)
def A (N : ℕ) (δ : ℝ) (n : ℕ) := n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-δ)
def h (N r : ℕ) : ℝ := 1/(1-Real.log r/L N)
def C (N : ℕ) (δ : ℝ) (n : ℕ) : ℝ := 1 + ∑ r ∈ A N δ n, h N r
def U (_ : ℕ) : ℝ := 1
def F (N : ℕ) (V : ℝ) := (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
def q (N : ℕ) (V : ℝ) (f : ℕ → ℝ) (d : ℕ) := mu d * f d * Real.log (V/(d:ℝ))
def E (N : ℕ) (V : ℝ) (f : ℕ → ℝ) := ∑ d ∈ F N V, q N V f d / (Nat.totient d:ℝ)

-- The telescoping estimate is adapted from
-- Conjectures.Goldbach.SurplusAffineTrim.
private lemma prod_one_sub_inv_sq_eq (K : ℕ) (hK : 1 ≤ K) :
    ∏ m ∈ Finset.Icc 2 K, (1 - 1 / ((m : ℝ) ^ 2)) = ((K : ℝ) + 1) / (2 * (K : ℝ)) := by
  induction K with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
      rw [hIcc, Finset.prod_insert hnot, ih hk1]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      push_cast
      field_simp
      ring

private lemma twin_prime_tprod_ge_half :
    (1 / 2 : ℝ) ≤ ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hf_nn : ∀ p : ℕ, 0 ≤ f p := by
    intro p
    dsimp only [f]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have hden : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by linarith)]; exact hden
      linarith
    · norm_num
  have hf_le1 : ∀ p : ℕ, f p ≤ 1 := by
    intro p
    dsimp only [f]
    split_ifs with hp
    · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    · norm_num
  have hfin_ge_half : ∀ s : Finset ℕ, (1 / 2 : ℝ) ≤ ∏ p ∈ s, f p := by
    intro s
    let s1 := s.filter (fun p => p.Prime ∧ 2 < p)
    have heq_s1 : ∏ p ∈ s, f p = ∏ p ∈ s1, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      dsimp only [s1, f]
      rw [Finset.prod_filter]
    rw [heq_s1]
    let t := s1.image (fun p => p - 1)
    have hinj : Set.InjOn (fun p => p - 1) (s1 : Set ℕ) := by
      intro p hp q hq heq
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.2
      dsimp only at heq
      omega
    have ht_eq : ∏ p ∈ s1, (1 - 1 / ((p : ℝ) - 1) ^ 2) = ∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2)) := by
      rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      rw [show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 from Nat.cast_sub (by omega)]
    rw [ht_eq]
    let K := max 2 (t.sup id)
    have ht_sub : t ⊆ Finset.Icc 2 K := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      have hle_sup : p - 1 ≤ t.sup id := Finset.le_sup (f := id) hm
      exact Finset.mem_Icc.mpr ⟨by omega, le_trans hle_sup (le_max_right _ _)⟩
    have hge_Icc : ∏ m ∈ Finset.Icc 2 K, (1 - 1 / ((m : ℝ) ^ 2)) ≤ ∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2)) := by
      have hsplit :
          ∏ m ∈ Finset.Icc 2 K, (1 - 1 / ((m : ℝ) ^ 2)) =
            (∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2))) *
              (∏ m ∈ Finset.Icc 2 K \ t, (1 - 1 / ((m : ℝ) ^ 2))) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset ht_sub]
      rw [hsplit]
      have hrest_le1 : ∏ m ∈ Finset.Icc (2 : ℕ) K \ t, (1 - 1 / ((m : ℝ) ^ 2)) ≤ 1 := by
        have h := Finset.prod_le_prod₀ (s := Finset.Icc (2 : ℕ) K \ t)
          (f := fun m : ℕ => 1 - 1 / ((m : ℝ) ^ 2)) (g := fun _ : ℕ => (1 : ℝ))
          (fun m hm => by
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).1
            have : 1 / ((m : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
            linarith)
          (fun m _ => by
            have hnn : 0 ≤ 1 / ((m : ℝ) ^ 2) := by positivity
            linarith)
        simpa only [Finset.prod_const_one] using h
      have ht_nn : 0 ≤ ∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2)) := by
        refine Finset.prod_nonneg (fun m hm => ?_)
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (ht_sub hm)).1
        have : 1 / ((m : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
        linarith
      nlinarith
    have hval := prod_one_sub_inv_sq_eq K (by omega)
    have hK_ge : (1 / 2 : ℝ) ≤ ((K : ℝ) + 1) / (2 * (K : ℝ)) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact hK_ge.trans (by linarith)
  have hsum_term : Summable (fun p : ℕ => f p - 1) := by
    have hmaj : Summable (fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hmaj_sub : Summable (fun p : ℕ => (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
      have h0 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := hmaj
      have hcomp : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2)) := by
        rw [← summable_nat_add_iff 1]
        simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] using h0
      exact hcomp.congr_cofinite (Filter.eventually_cofinite.mpr (by
        refine (Set.finite_singleton 0).subset ?_
        intro n hn
        simp only [Set.mem_ofPred_eq] at hn
        by_contra hne
        exact hn (ite_eq_right hne)))
    refine Summable.of_norm_bounded (g := fun p : ℕ => (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) hmaj_sub ?_
    intro p
    dsimp only [f]
    split_ifs with hp
    · have hp3 : 3 ≤ p := hp.2
      rw [show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 from Nat.cast_sub (by omega)]
      have hnn : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      simp only [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact le_refl _
    · simp only [sub_self, norm_zero]
      positivity
  have hmult : Multipliable f := by
    have h := Real.multipliable_one_add_of_summable hsum_term
    simpa only [add_sub_cancel] using h
  have htend : Filter.Tendsto (fun n : ℕ => ∏ p ∈ Finset.range n, f p) Filter.atTop (nhds (∏' p : ℕ, f p)) :=
    hmult.hasProd.tendsto_prod_nat
  exact ge_of_tendsto htend (Filter.Eventually.of_forall (fun n => hfin_ge_half (Finset.range n)))

theorem sigma_ge_one (N : ℕ) : 1 ≤ sigma N := by
  unfold sigma
  apply one_le_mul_of_one_le_of_one_le
  · linarith [twin_prime_tprod_ge_half]
  · apply Finset.one_le_prod₀
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith)]
    linarith

theorem topL : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

-- Adapted from the marked-coefficient argument of SurplusAffineThinRows.
theorem q_bound {N : ℕ} (hN : 2 ≤ N) {V : ℝ} (hY : V ≤ N)
    {δ : ℝ} (hd : 0 < δ) {f : ℕ → ℝ} (hf : f = U ∨ f = C N δ)
    {d : ℕ} (hdF : d ∈ F N V) : |q N V f d| ≤ 5 * L N := by
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp : (0:ℝ) < N := by linarith
  have hL : 0 < L N := Real.log_pos hNr
  obtain ⟨hi, hdy, _⟩ := mem_filter.mp hdF
  obtain ⟨hd1, hdn⟩ := mem_Icc.mp hi
  have hf5 : |f d| ≤ 5 := by
    rcases hf with rfl | rfl
    · norm_num [U]
    have hh (r : ℕ) (hr : r ∈ A N δ d) : |h N r| ≤ 2 := by
      obtain ⟨hp,_,hu⟩ := Finset.mem_filter.mp hr
      have hp' : (0:ℝ) < r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have ht : Real.log r / L N ≤ 1/2 - δ := by
        rw [div_le_iff₀ hL]
        have hlog := Real.log_le_log hp' hu
        rw [Real.log_rpow hNp] at hlog
        exact hlog
      have hpos : 0 < 1-Real.log r/L N := by linarith
      unfold h
      rw [abs_of_pos (one_div_pos.mpr hpos)]
      exact (div_le_iff₀ hpos).mpr (by linarith)
    have hcard : ((A N δ d).card : ℝ) ≤ 2 := by
      have hsub : A N δ d ⊆ d.primeFactors.filter (fun r => N < r^3) := by
        intro r hr
        obtain ⟨hr1, hr2, _⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨hr1,hr2⟩
      exact_mod_cast (card_le_card hsub).trans (Conjectures.Goldbach.SurplusAffineMarks N d hd1 hdn)
    unfold C
    apply (abs_add_le ..).trans
    have hsum := (abs_sum_le_sum_abs (h N) (A N δ d)).trans (sum_le_sum hh)
    rw [sum_const, nsmul_eq_mul] at hsum
    rw [abs_one]
    linarith
  have hmu : |mu d| ≤ 1 := by
    unfold mu
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hlog : |Real.log (V / d)| ≤ L N := by
    have hh : 1 ≤ V / d := (one_le_div (by linarith)).mpr hdy
    rw [abs_of_nonneg (Real.log_nonneg hh)]
    exact Real.log_le_log (by linarith) ((div_le_self (by linarith) hd').trans hY)
  unfold q
  rw [abs_mul, abs_mul, ← one_mul (5:ℝ)]
  gcongr


end AffineZero
