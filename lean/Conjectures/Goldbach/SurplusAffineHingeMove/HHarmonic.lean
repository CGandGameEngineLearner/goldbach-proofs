import Conjectures.Goldbach.SurplusAffineHingeMove.HEuler
/- Prime products and the split at a real threshold are adapted from
   Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail.
   The remaining estimates treat the Euler weight of an arbitrary smooth set. -/
namespace NianAffineMove
noncomputable section
open Finset Filter
lemma primeFactors_prime_pow {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    (p ^ e).primeFactors = {p} := by
  rw [Nat.primeFactors_pow p (by omega : e ≠ 0), hp.primeFactors]

lemma prod_primeFactors_mul_of_coprime (f : ℕ → ℝ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    (∏ p ∈ (a * b).primeFactors, f p) =
      (∏ p ∈ a.primeFactors, f p) * (∏ p ∈ b.primeFactors, f p) := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := by simpa using hcop
    subst hb
    simp
  · by_cases hb : b = 0
    · subst hb
      have ha1 : a = 1 := by simpa using hcop
      subst ha1
      simp
    · rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

lemma split_primes_at (N : ℕ) (X : ℝ) (hX : ⌊X⌋₊ ≤ N) (f : ℕ → ℝ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, f p =
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, f p) +
      (∑ p ∈ (Finset.Ioc ⌊X⌋₊ N).filter Nat.Prime, f p) := by
  have hunion : (Finset.Icc 1 N).filter Nat.Prime =
      ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime) ∪ ((Finset.Ioc ⌊X⌋₊ N).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ ⌊X⌋₊
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hX⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊X⌋₊ N).filter Nat.Prime) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  rw [hunion, Finset.sum_union hdisj]


def EulerCap (Q : ℕ) (A : Finset ℕ) (a : ℕ → ℝ) (K : ℝ) :=
  ∀ g : ℕ → ℝ, AdmissibleEuler g →
    ∑ n ∈ A, a n * g n ≤ K * Real.exp (primeCost g Q)

def harmonicCap := Real.exp (34 * Real.exp 1 + 1000)
lemma harmonicCap_pos : 0 < harmonicCap := Real.exp_pos _

lemma smooth_euler {N s Q : ℕ} {A : Finset ℕ} (hN : 1 < N) (hL : 100 ≤ Real.log N)
    (hQ : N ≤ Q) (hs : 1 ≤ s) (hs' : (s:ℝ)^2 ≤ Real.log N)
    (ha : ∀ n ∈ A, 1 ≤ n ∧ n ≤ N ∧ smooth N s n) :
    EulerCap Q A (harmonic N s) harmonicCap := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 := zero_lt_one.trans_le hs1
  let Y := (N:ℝ)^(1/(s:ℝ))
  let δ := (s:ℝ)/Real.log N
  have hY : 1 ≤ Y := Real.one_le_rpow hn.le (by positivity)
  have hy' : Y ≤ (N:ℝ) := Real.rpow_le_self_of_one_le hn.le ((div_le_one hs0).mpr hs1)
  have hy : Y ≤ (Q:ℝ) := hy'.trans (by exact_mod_cast hQ)
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  have hδ1 : δ ≤ 1/10 := by
    rw [show δ = (s:ℝ)/Real.log N from rfl,div_le_iff₀ hl]
    nlinarith only [hL,hs',sq_nonneg ((s:ℝ)-10)]
  have hd : δ*Real.log Y ≤ 1 := by
    unfold δ Y
    rw [Real.log_rpow hp]
    exact le_of_eq (by field_simp)
  have hx : ∀ n ∈ A, ∀ p ∈ n.primeFactors, (p:ℝ) ≤ Y := by
    intro n h p hpn
    have ht := (ha n h).2.2 p hpn
    unfold u at ht
    apply (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hpn).pos)
      (zero_lt_one.trans_le hY)).mp
    unfold Y
    rw [Real.log_rpow hp,one_div,inv_mul_eq_div,le_div_iff₀ hs0]
    rw [← mul_div_assoc,div_le_one hl] at ht
    exact (mul_comm _ _).le.trans ht
  exact euler_on_smooth hY hy hδ0 hδ1 hd A (fun n h => (ha n h).1) hx

private lemma third_slice (N : ℕ) (hn : 1 < N) (X : ℕ) :
    ∑ p ∈ (Icc 1 X).filter Nat.Prime, (u N p)^(1/3:ℝ) / (p:ℝ) ≤
       20 * (u N X)^(1/3:ℝ) := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hn)
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hX : 2 ≤ X
    · let Y := Real.sqrt (X:ℝ)
      have hx : (1:ℝ)<X := by exact_mod_cast hX
      have hy : Y < X := Real.sqrt_lt' (by linarith) |>.mpr (by nlinarith)
      have hy0 : 0 ≤ Y := Real.sqrt_nonneg _
      have hy1 : (1:ℝ) ≤ Y := by simpa [Y] using (Real.sqrt_le_sqrt hx.le)
      have hf : ⌊Y⌋₊ < X := (Nat.floor_lt hy0).mpr hy
      have hlx := Real.log_pos hx
      have he : Real.log Y = Real.log X/2 := Real.log_sqrt (Nat.cast_nonneg _)
      have hc : (u N ⌊Y⌋₊)^(1/3:ℝ) ≤ (4/5)*(u N X)^(1/3:ℝ) := by
        have hfloor : (0:ℝ)<⌊Y⌋₊ := Nat.cast_pos.mpr ((Nat.le_floor_iff hy0).mpr (by simpa using hy1))
        have hu : u N ⌊Y⌋₊ ≤ (1/2) * u N X := by
          have ht := Real.log_le_log hfloor (Nat.floor_le hy0)
          unfold u
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith) hl.le
        have hroot : (1/2:ℝ)^(1/3:ℝ) ≤ 4/5 := by
          apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by norm_num)
          rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
          norm_num
        have hx0 : 0 ≤ u N X := div_nonneg hlx.le hl.le
        have hle := Real.rpow_le_rpow
          (div_nonneg (Real.log_natCast_nonneg _) hl.le) hu (by norm_num : (0:ℝ)≤1/3)
        rw [Real.mul_rpow (by norm_num) hx0] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right hroot (by positivity))
      have hb : (∑ p ∈ (Ioc ⌊Y⌋₊ X).filter Nat.Prime, (1:ℝ)/p) ≤ 4 := by
        have h1 := sum_log_div_prime_le X hX
        have h2 := (sum_le_sum_of_subset_of_nonneg (s:=(Ioc ⌊Y⌋₊ X).filter Nat.Prime) (t:=(Icc 1 X).filter Nat.Prime) (f:=fun p : ℕ => Real.log p / (p:ℝ))
          (fun p hp => mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_le,
            (mem_Ioc.mp (mem_filter.mp hp).1).2⟩,(mem_filter.mp hp).2⟩)
          (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))).trans h1
        apply (mul_le_mul_iff_right₀ hlx).mp
        rw [Finset.mul_sum]
        have hh : (∑ p ∈ (Ioc ⌊Y⌋₊ X).filter Nat.Prime, Real.log X * (1/(p:ℝ))) ≤
            2 * ∑ p ∈ (Ioc ⌊Y⌋₊ X).filter Nat.Prime, Real.log (p:ℝ) / p := by
          rw [Finset.mul_sum]
          refine sum_le_sum fun p hp => ?_
          have ht := Real.log_le_log (zero_lt_one.trans_le hy1)
            ((Nat.floor_lt hy0).mp (mem_Ioc.mp (mem_filter.mp hp).1).1).le
          rw [← mul_div_assoc,← mul_div_assoc,mul_one]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith only [hh,h2]
      have hs : (∑ p ∈ (Ioc ⌊Y⌋₊ X).filter Nat.Prime, (u N p)^(1/3:ℝ) / (p:ℝ)) ≤
          (u N X)^(1/3:ℝ) * 4 := by
        have hh : 0 ≤ u N X := div_nonneg hlx.le hl.le
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (u N X)^(1/3:ℝ)))
        rw [Finset.mul_sum]
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h,hp⟩ := mem_filter.mp hp
        rw [← mul_div_assoc,mul_one]
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow
          (div_nonneg (Real.log_natCast_nonneg _) hl.le)
          (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hp.pos)
            (Nat.cast_le.mpr (mem_Ioc.mp h).2)) hl.le) (by norm_num)) (by positivity)
      rw [split_primes_at X Y hf.le]
      linarith only [ih _ hf,hc,hs]
    · have he : (Icc 1 X).filter Nat.Prime = ∅ := by
        refine eq_empty_of_forall_notMem fun p hp => ?_
        exact hX ((mem_filter.mp hp).2.two_le.trans (mem_Icc.mp (mem_filter.mp hp).1).2)
      rw [he,sum_empty]
      have : 0 ≤ u N X := div_nonneg (Real.log_natCast_nonneg _) hl.le
      positivity

theorem harmonic_third : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (s : ℕ) (S : Finset ℕ), 1 ≤ s → (s:ℝ)^2 ≤ Real.log N →
    (∀ w ∈ S, 1 ≤ w ∧ w ≤ N ∧ smooth N s w) →
    (∑ w ∈ S, harmonic N s w * (∏ p ∈ w.primeFactors, (u N p)^(1/3:ℝ))) ≤ C := by
  refine ⟨harmonicCap * Real.exp 20, mul_pos harmonicCap_pos (Real.exp_pos _), ?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 100,eventually_gt_atTop 1] with N hL hn
  intro s S hs hs' hS
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hn)
  let b : ℕ → ℝ := fun p => min 1 ((u N p)^(1/3:ℝ))
  let g : ℕ → ℝ := fun n => ∏ p ∈ n.primeFactors, b p
  have hb (p : ℕ) (hp : p.Prime) (hle : p ≤ N) : b p = (u N p)^(1/3:ℝ) := by
    apply min_eq_right
    have ht := Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hle : (p:ℝ)≤N)
    exact Real.rpow_le_one (div_nonneg (Real.log_natCast_nonneg _) hl.le)
      ((div_le_one hl).mpr ht) (by norm_num)
  have hg : AdmissibleEuler g := by
    refine ⟨by simp [g],fun a c hc => prod_primeFactors_mul_of_coprime b hc,?_⟩
    intro p e hp he
    have hu : 0 ≤ u N p := div_nonneg (Real.log_natCast_nonneg _) hl.le
    unfold g
    rw [primeFactors_prime_pow hp he,prod_singleton]
    unfold b
    exact ⟨le_min zero_le_one (by positivity),
      (min_le_left _ _).trans (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))⟩
  have hh := smooth_euler hn hL le_rfl hs hs' hS g hg
  have hc : primeCost g N ≤ 20 := by
    have eq (p : ℕ) (h : p ∈ (Icc 1 N).filter Nat.Prime) : g p = (u N p)^(1/3:ℝ) := by
      obtain ⟨h,hp⟩ := mem_filter.mp h
      simp only [g,hp.primeFactors,prod_singleton,hb p hp (mem_Icc.mp h).2]
    unfold primeCost
    rw [sum_congr rfl (fun (p : ℕ) h => congrArg (fun x : ℝ => x / (p:ℝ)) (eq p h))]
    have hv := third_slice N hn N
    simpa [u,div_self hl.ne'] using hv
  have hw (w : ℕ) (h : w ∈ S) : g w = ∏ p ∈ w.primeFactors, (u N p)^(1/3:ℝ) :=
    prod_congr rfl fun p hp => hb p (Nat.prime_of_mem_primeFactors hp)
      ((Nat.le_of_dvd (hS w h).1 (Nat.mem_primeFactors.mp hp).2.1).trans (hS w h).2.1)
  rw [← sum_congr rfl (fun w h => congrArg (fun x : ℝ => harmonic N s w * x) (hw w h))]
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) harmonicCap_pos.le)

end
end NianAffineMove
