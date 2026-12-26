import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Coefficients
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Average

noncomputable section
open Finset
open scoped Classical
namespace BH01

private theorem uw_index (B : Blocks) (p : ℕ) :
    ∃ k : ℕ, k ≤ p+1 ∧ (p.Prime → k = 0 → p < B.y 0) ∧
      ∀ j : ℕ, k = j+1 → p ∈ cell B j := by
  by_cases h : p.Prime ∧ B.y 0 ≤ p
  · obtain ⟨j,hj,_⟩ := cell_unique B h.1 h.2
    have hjp : j ≤ p := (B.mono.id_le j).trans (mem_cell.mp hj).1.1
    refine ⟨j+1, by omega, fun _ he => by omega, ?_⟩
    intro i he
    rwa [Nat.succ.inj he] at hj
  · refine ⟨0, Nat.zero_le _, fun hp _ => lt_of_not_ge fun h' => h ⟨hp,h'⟩, ?_⟩
    intro j he
    omega

private theorem uw_location {B : Blocks} {d : ℕ → ℕ}
    (hh : ∀ p ∈ (d 0).primeFactors, p < B.y 0)
    (hs : ∀ j, (d (j+1)).primeFactors ⊆ cell B j)
    {p i j : ℕ} (hp : p ∈ (d i).primeFactors) (hc : p ∈ cell B j) : i = j+1 := by
  cases i with
  | zero =>
    exact False.elim ((hh p hp).not_ge ((B.mono.monotone (Nat.zero_le j)).trans
      (mem_cell.mp hc).1.1))
  | succ i =>
    by_cases hij : i = j
    · exact congrArg Nat.succ hij
    exact False.elim (disjoint_left.mp (cell_disjoint B hij) (hs i hp) hc)

private theorem uw_factor {B : Blocks} {d : ℕ → ℕ}
    (hd : ∀ i, d i ≠ 0)
    (hh : ∀ p ∈ (d 0).primeFactors, p < B.y 0)
    (hs : ∀ j, (d (j+1)).primeFactors ⊆ cell B j)
    (I : Finset ℕ) :
    corr B (∏ i ∈ I, d i) = ∏ i ∈ I, corr B (d i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,corr_head B 1 one_ne_zero (by simp)]
    simp [q]
  | @insert i I hi ih =>
    rw [prod_insert hi, prod_insert hi, ← ih]
    refine corr_mul_sep B _ _ (hd i) (prod_ne_zero_iff.mpr fun k _ => hd k) ?_
    intro j
    by_cases hij : i = j+1
    · right
      refine disjoint_left.mpr ?_
      intro p hp hc
      obtain ⟨hpr, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨k,hk,hpk⟩ := (hpr.prime.dvd_finsetProd_iff d).mp hdiv
      have he := uw_location hh hs (Nat.mem_primeFactors.mpr ⟨hpr,hpk,hd k⟩) hc
      exact hi (by rwa [hij,← he])
    · left
      exact disjoint_left.mpr fun _ hp hc => hij (uw_location hh hs hp hc)

theorem corr_global (B : Blocks) (n : ℕ) (hn : n ≠ 0) :
    ∃ d : ℕ → ℕ, (∀ i, d i ≠ 0) ∧ (∀ p ∈ (d 0).primeFactors, p < B.y 0) ∧
      (∀ j, (d (j+1)).primeFactors ⊆ cell B j) ∧
      n = ∏ j ∈ range (n+2), d j ∧
      ∀ I : Finset ℕ, corr B (∏ j ∈ I, d j) = ∏ j ∈ I, corr B (d j) := by
  choose k hk using uw_index B
  let s := fun j => n.primeFactors.filter (fun p => k p = j)
  let d := fun j => ∏ p ∈ s j, p ^ n.factorization p
  have hpart (i : ℕ) : d i ≠ 0 ∧ (d i).primeFactors ⊆ s i :=
    uf_part (filter_subset _ _)
  have hd : ∀ i, d i ≠ 0 := fun i => (hpart i).1
  have hh : ∀ p ∈ (d 0).primeFactors, p < B.y 0 := by
    intro p hp
    exact (hk p).2.1 (Nat.prime_of_mem_primeFactors hp) (mem_filter.mp ((hpart 0).2 hp)).2
  have hs : ∀ j, (d (j+1)).primeFactors ⊆ cell B j := by
    intro j p hp
    exact (hk p).2.2 j (mem_filter.mp ((hpart (j+1)).2 hp)).2
  refine ⟨d,hd,hh,hs,?_,uw_factor hd hh hs⟩
  have hi : ∀ p ∈ n.primeFactors, k p ∈ range (n+2) := by
    intro p hp
    have hle := Nat.le_of_mem_primeFactors hp
    exact mem_range.mpr (by have := (hk p).1; omega)
  exact (Nat.prod_primeFactors_pow_factorization hn).trans
    (prod_fiberwise_of_maps_to hi (fun p => p ^ n.factorization p)).symm

theorem nu_global (B : Blocks) (n : ℕ) (hn : n ≠ 0) :
    ∃ d : ℕ → ℕ, (∀ i, d i ≠ 0) ∧ (∀ p ∈ (d 0).primeFactors, p < B.y 0) ∧
      (∀ j, (d (j+1)).primeFactors ⊆ cell B j) ∧
      n = ∏ j ∈ range (n+2), d j ∧
      ∀ I : Finset ℕ, nu B (∏ j ∈ I, d j) = ∏ j ∈ I, nu B (d j) := by
  obtain ⟨d,hd,hh,hs,he,hc⟩ := corr_global B n hn
  refine ⟨d,hd,hh,hs,he,?_⟩
  intro I
  unfold nu
  rw [hc,abs_prod, Nat.cast_prod, prod_mul_distrib,
    Real.finsetProd_rpow I (fun j => (d j : ℝ)) (fun _ _ => by positivity)]

private theorem uw_large {B : Blocks} {j p : ℕ} (hp : p ∈ cell B j) :
    2 ≤ (p:ℝ)^(1/4:ℝ) := by
  have h := B.big j
  rw [Real.rpow_neg (cell_pos B j).le, ← one_div] at h
  have hy := Real.rpow_pos_of_pos (cell_pos B j) (θ/2)
  have h2 : 2 ≤ (B.y j:ℝ)^(θ/2) := by
    have := (div_le_div_iff₀ hy (by norm_num : (0:ℝ)<2)).mp h
    linarith
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (mem_cell.mp hp).2.pos
  exact (h2.trans (Real.rpow_le_rpow (cell_pos B j).le
    (by exact_mod_cast (mem_cell.mp hp).1.1) (by norm_num [θ]))).trans
    (Real.rpow_le_rpow_of_exponent_le hp' (by norm_num [θ]))

private theorem uw_error (B : Blocks) (j : ℕ) (k : ℕ) :
    |1 - (k:ℝ) / S B j| ≤ (2:ℝ)^k := by
  have hs : 1 ≤ S B j := B.mass_lo j
  have hs' : 0 < S B j := zero_lt_one.trans_le hs
  have hdiv : (k:ℝ) / S B j ≤ k := div_le_self (by positivity) hs
  have hdiv0 : (0:ℝ) ≤ k / S B j := by positivity
  have hk : (k:ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast (Nat.lt_pow_self (n:=k) (by decide : 1 < (2:ℕ))).le
  have h1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem uw_cell_point (B : Blocks) (j n : ℕ) (hn : n ≠ 0)
    (hs : n.primeFactors ⊆ cell B j) :
    nu B n ≤ (n:ℝ)^(-(1/2:ℝ)) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hprod : (2:ℝ)^n.primeFactors.card ≤ (n:ℝ)^(1/4:ℝ) := by
    calc
      _ = ∏ _p ∈ n.primeFactors, (2:ℝ) := by rw [prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, (p:ℝ)^(1/4:ℝ) :=
        prod_le_prod₀ (fun _ _ => by norm_num) (fun _ hp => uw_large (hs hp))
      _ = (↑(∏ p ∈ n.primeFactors, p):ℝ)^(1/4:ℝ) := by
        rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
          (Nat.prod_primeFactors_dvd n))) (by norm_num)
  rw [nu,corr_cell B j n hn hs,q,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(-lam))]
  calc
    _ ≤ (n:ℝ)^(-lam) * (n:ℝ)^(1/4:ℝ) * (n:ℝ)^(-θ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((uw_error B j _).trans hprod) (by positivity)) (by positivity)
    _ = (n:ℝ)^(-lam+1/4-θ) := by
      rw [← Real.rpow_add hn',← Real.rpow_add hn',sub_eq_add_neg]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [lam,θ])

theorem nu_point (B : Blocks) (n : ℕ) (hn : n ≠ 0) :
    nu B n ≤ (n:ℝ)^(-(1/2:ℝ)) := by
  obtain ⟨d,hd,hh,hs,he,hν⟩ := nu_global B n hn
  have h (i : ℕ) : nu B (d i) ≤ (d i:ℝ)^(-(1/2:ℝ)) := by
    cases i with
    | zero =>
      have h₁ : 1 ≤ (d 0:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hd 0)
      have h₂ : 0 < (d 0:ℝ) := zero_lt_one.trans_le h₁
      rw [nu,corr_head B _ (hd 0) hh,q,abs_of_nonneg (by positivity),← Real.rpow_add h₂]
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [lam,θ])
    | succ j => exact uw_cell_point B j _ (hd _) (hs j)
  calc
    _ = ∏ i ∈ range (n+2), nu B (d i) := (congrArg (nu B) he).trans (hν _)
    _ ≤ ∏ i ∈ range (n+2), (d i:ℝ)^(-(1/2:ℝ)) :=
      prod_le_prod₀ (fun i _ => nu_nonneg B (d i)) (fun i _ => h i)
    _ = _ := by
      rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity),← Nat.cast_prod,← he]

end BH01
end

noncomputable section
open Finset
open scoped Classical
namespace BH01

private theorem us_chunk {R : ℝ} (hR : 1 < R) (d : ℕ → ℕ) (I : Finset ℕ)
    (hI : R ≤ (↑(∏ i ∈ I, d i) : ℝ)) :
    ∃ J ⊆ I, R ≤ (↑(∏ i ∈ J, d i) : ℝ) ∧
      ((↑(∏ i ∈ J, d i) : ℝ) ≤ R^2 ∨ ∃ i, J = {i}) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty,Nat.cast_one] at hI
    exact False.elim (hR.not_ge hI)
  | @insert i I hi ih =>
    by_cases hsmall : R ≤ (↑(∏ j ∈ I, d j) : ℝ)
    · obtain ⟨J,hJ,hr,hb⟩ := ih hsmall
      exact ⟨J,hJ.trans (subset_insert _ _),hr,hb⟩
    by_cases hbig : R ≤ (d i:ℝ)
    · exact ⟨{i},singleton_subset_iff.mpr (mem_insert_self _ _),
        by rw [prod_singleton]; exact hbig,Or.inr ⟨i,rfl⟩⟩
    refine ⟨insert i I,Subset.rfl,hI,Or.inl ?_⟩
    rw [prod_insert hi,Nat.cast_mul,sq]
    exact mul_le_mul (not_le.mp hbig).le (not_le.mp hsmall).le (by positivity) (by linarith)

theorem nu_slice (B : Blocks) {n : ℕ} {R : ℝ} (hR : 1 < R) (hn : R^2 ≤ (n:ℝ)) :
    ∃ d l : ℕ, d*l=n ∧ nu B n=nu B d * nu B l ∧ R ≤ (d:ℝ) ∧
      ((d:ℝ) ≤ R^2 ∨ (∀ p ∈ d.primeFactors, p < B.y 0) ∨
        ∃ j, d.primeFactors ⊆ cell B j) := by
  have hnr : R ≤ (n:ℝ) := (show R ≤ R^2 by nlinarith).trans hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.cast_pos.mp (by linarith : (0:ℝ)<n))
  obtain ⟨v,_,hh,hs,he,hν⟩ := nu_global B n hn0
  let I := range (n+2)
  have hi : R ≤ (↑(∏ i ∈ I, v i) : ℝ) := by
    change R ≤ (↑(∏ i ∈ range (n+2), v i) : ℝ)
    rwa [← he]
  obtain ⟨J,hJ,hr,hb⟩ := us_chunk hR v I hi
  refine ⟨∏ i ∈ J, v i, ∏ i ∈ I \ J, v i, ?_, ?_, hr, ?_⟩
  · rw [mul_comm,prod_sdiff hJ]
    exact he.symm
  · calc
      nu B n = ∏ i ∈ I, nu B (v i) := (congrArg (nu B) he).trans (hν _)
      _ = _ := by rw [hν,hν,mul_comm,prod_sdiff hJ]
  · rcases hb with h|⟨i,rfl⟩
    · exact Or.inl h
    rw [prod_singleton]
    cases i with
    | zero => exact Or.inr (Or.inl hh)
    | succ j => exact Or.inr (Or.inr ⟨j,hs j⟩)

end BH01
end
