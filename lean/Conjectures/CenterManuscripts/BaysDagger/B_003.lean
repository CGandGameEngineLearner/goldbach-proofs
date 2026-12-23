import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti

section BaysSec_14




 






























































 

 public section

open Finset

namespace Set


 
theorem finite_setOf_sum_le (A : Type*) [Fintype A] (N : ℕ) :
    {c : A → ℕ | ∑ a, c a ≤ N}.Finite := by
  classical
  refine Set.Finite.subset (Finset.finite_toSet
    (Fintype.piFinset fun _ : A ↦ Finset.range (N + 1))) fun c hc ↦ ?_
  have hc' : ∑ a, c a ≤ N := hc
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
  exact fun a ↦ Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := c) (fun i _ ↦ Nat.zero_le (c i)) (Finset.mem_univ a)).trans hc')


 
theorem ncard_setOf_sum_le (A : Type*) [Fintype A] (N : ℕ) :
    {c : A → ℕ | ∑ a, c a ≤ N}.ncard = (N + Fintype.card A).choose (Fintype.card A) := by
  classical
  have hfin := finite_setOf_sum_le A N
  have hbij : hfin.toFinset.card
      = #(Finset.finsuppAntidiag (Finset.univ : Finset (Option A)) N) := by
    refine Finset.card_nbij'
      (fun c ↦ Finsupp.equivFunOnFinite.symm fun o ↦ o.elim (N - ∑ a, c a) c)
      (fun F a ↦ F (some a)) (fun c hc ↦ ?_) (fun F hF ↦ ?_) (fun c hc ↦ ?_) fun F hF ↦ ?_
    · have hc' : ∑ a, c a ≤ N := by simpa using hc
      simp only [Finset.mem_coe, Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      rw [Fintype.sum_option]
      simpa [Finsupp.coe_equivFunOnFinite_symm] using Nat.sub_add_cancel hc'
    · have hF' : F none + ∑ a, F (some a) = N := by simpa using hF
      have hle : ∑ a, F (some a) ≤ N := hF' ▸ Nat.le_add_left _ _
      simpa using hle
    · funext a
      simp
    · have hF' : F none + ∑ a, F (some a) = N := by simpa using hF
      have hnone : N - ∑ a, F (some a) = F none := by rw [← hF', Nat.add_sub_cancel]
      refine Finsupp.ext fun o ↦ ?_
      cases o with
      | none => simpa using hnone
      | some a => simp
  rw [Set.ncard_eq_toFinset_card _ hfin, hbij, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_option,
    show Fintype.card A + 1 + N - 1 = N + Fintype.card A from by omega,
    ← Nat.choose_symm (Nat.le_add_left (Fintype.card A) N), Nat.add_sub_cancel]


 
theorem Infinite.exists_infinite_fiber {ι γ : Type*} {X : Set ι} (hX : X.Infinite) {f : ι → γ}
    {T : Set γ} (hT : T.Finite) (hf : ∀ x ∈ X, f x ∈ T) :
    ∃ c ∈ T, {x ∈ X | f x = c}.Infinite := by
  by_contra h
  push Not at h
  refine hX (Set.Finite.subset (hT.biUnion fun c hc ↦ h c hc) fun x hx ↦ ?_)
  exact Set.mem_biUnion (hf x hx) ⟨hx, rfl⟩

end Set

namespace Real

variable {A : Type*}


 
noncomputable def cellIndex (N : ℕ) (y : A → ℝ) (a : A) : ℕ := ⌊(N : ℝ) * y a⌋₊

theorem cellIndex_apply (N : ℕ) (y : A → ℝ) (a : A) :
    cellIndex N y a = ⌊(N : ℝ) * y a⌋₊ := rfl

 
theorem cellIndex_div_le {N : ℕ} (hN : 0 < N) {y : A → ℝ} {a : A} (hy : 0 ≤ y a) :
    (cellIndex N y a : ℝ) / N ≤ y a := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN']
  rw [cellIndex_apply]
  calc (⌊(N : ℝ) * y a⌋₊ : ℝ) ≤ (N : ℝ) * y a :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hy)
  _ = y a * N := mul_comm _ _

 
theorem lt_cellIndex_add_one_div {N : ℕ} (hN : 0 < N) (y : A → ℝ) (a : A) :
    y a < ((cellIndex N y a : ℝ) + 1) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [lt_div_iff₀ hN', cellIndex_apply, mul_comm]
  exact Nat.lt_floor_add_one ((N : ℝ) * y a)

 
theorem sum_cellIndex_le [Fintype A] {N : ℕ} {y : A → ℝ} (hy : ∀ a, 0 ≤ y a)
    (hsum : ∑ a, y a ≤ 1) : ∑ a, cellIndex N y a ≤ N := by
  have key : ((∑ a, cellIndex N y a : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast
    calc ∑ a, (cellIndex N y a : ℝ)
        ≤ ∑ a, (N : ℝ) * y a :=
          Finset.sum_le_sum fun a _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hy a))
      _ = (N : ℝ) * ∑ a, y a := by rw [Finset.mul_sum]
      _ ≤ (N : ℝ) * 1 := by
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (N : ℝ) := mul_one _
  exact_mod_cast key


 
theorem one_sub_card_div_lt_sum_cellIndex_div [Fintype A] {N : ℕ} (hN : 0 < N) {y : A → ℝ}
    (hsum : ∑ a, y a = 1) :
    1 - (Fintype.card A : ℝ) / N < ∑ a, (cellIndex N y a : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt : ∑ a, y a < ∑ a, ((cellIndex N y a : ℝ) + 1) / N :=
    Finset.sum_lt_sum_of_nonempty
      (by
        rcases isEmpty_or_nonempty A with h | h
        · exfalso
          simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
          exact absurd hsum (by norm_num)
        · exact Finset.univ_nonempty)
      fun a _ ↦ lt_cellIndex_add_one_div hN y a
  have hsplit : ∑ a, ((cellIndex N y a : ℝ) + 1) / N
      = (∑ a, (cellIndex N y a : ℝ) / N) + (Fintype.card A : ℝ) / N := by
    simp only [add_div]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div]
  rw [hsum, hsplit] at hlt
  linarith

variable [Fintype A]


 
noncomputable def logProfile (f : A → ℝ) (a : A) : ℝ := log (f a) / log (∏ b, f b)

theorem logProfile_apply (f : A → ℝ) (a : A) :
    logProfile f a = log (f a) / log (∏ b, f b) := rfl

theorem log_prod_neg {f : A → ℝ} (hpos : ∀ a, 0 < f a) (hprod : ∏ b, f b < 1) :
    log (∏ b, f b) < 0 :=
  Real.log_neg (Finset.prod_pos fun a _ ↦ hpos a) hprod

 
theorem logProfile_nonneg {f : A → ℝ} (hpos : ∀ a, 0 < f a) (hf : ∀ a, f a ≤ 1)
    (hprod : ∏ b, f b < 1) (a : A) : 0 ≤ logProfile f a :=
  div_nonneg_iff.mpr <| Or.inr ⟨Real.log_nonpos (hpos a).le (hf a),
    (log_prod_neg hpos hprod).le⟩

 
theorem sum_logProfile {f : A → ℝ} (hpos : ∀ a, 0 < f a) (hprod : ∏ b, f b < 1) :
    ∑ a, logProfile f a = 1 := by
  have hlog : log (∏ b, f b) = ∑ a, log (f a) :=
    Real.log_prod fun a _ ↦ (hpos a).ne'
  simp only [logProfile_apply]
  rw [show (∑ a, log (f a) / log (∏ b, f b)) = (∑ a, log (f a)) / log (∏ b, f b) from
    (Finset.sum_div _ _ _).symm, ← hlog]
  exact div_self (log_prod_neg hpos hprod).ne

 
theorem le_rpow_cellIndex_div {N : ℕ} (hN : 0 < N) {f : A → ℝ} (hpos : ∀ a, 0 < f a)
    (hf : ∀ a, f a ≤ 1) (hprod : ∏ b, f b < 1) (a : A) :
    f a ≤ (∏ b, f b) ^ ((cellIndex N (logProfile f) a : ℝ) / N) := by
  have hprod0 : 0 < ∏ b, f b := Finset.prod_pos fun b _ ↦ hpos b
  have hL : log (∏ b, f b) < 0 := log_prod_neg hpos hprod
  rw [← Real.log_le_log_iff (hpos a) (Real.rpow_pos_of_pos hprod0 _), Real.log_rpow hprod0]
  have hcell := cellIndex_div_le (y := logProfile f) hN (logProfile_nonneg hpos hf hprod a)
  rw [logProfile_apply, le_div_iff_of_neg hL] at hcell
  exact hcell

 
theorem rpow_cellIndex_add_one_div_lt {N : ℕ} (hN : 0 < N) {f : A → ℝ} (hpos : ∀ a, 0 < f a)
    (hprod : ∏ b, f b < 1) (a : A) :
    (∏ b, f b) ^ (((cellIndex N (logProfile f) a : ℝ) + 1) / N) < f a := by
  have hprod0 : 0 < ∏ b, f b := Finset.prod_pos fun b _ ↦ hpos b
  have hL : log (∏ b, f b) < 0 := log_prod_neg hpos hprod
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hprod0 _) (hpos a), Real.log_rpow hprod0]
  have hcell := lt_cellIndex_add_one_div hN (logProfile f) a
  rw [logProfile_apply, div_lt_iff_of_neg hL] at hcell
  exact hcell

end Real

namespace Set


 
theorem ncard_image_cellIndex_le {ι A : Type*} [Fintype A] {X : Set ι} (φ : A → ι → ℝ)
    (hφ0 : ∀ a, ∀ x ∈ X, 0 ≤ φ a x) (hφ1 : ∀ x ∈ X, ∑ a, φ a x ≤ 1) (N : ℕ) :
    ((fun x ↦ Real.cellIndex N fun a ↦ φ a x) '' X).ncard
      ≤ (N + Fintype.card A).choose (Fintype.card A) := by
  rw [← ncard_setOf_sum_le A N]
  refine Set.ncard_le_ncard ?_ (finite_setOf_sum_le A N)
  rintro c ⟨x, hx, rfl⟩
  exact Real.sum_cellIndex_le (fun a ↦ hφ0 a x hx) (hφ1 x hx)



 
theorem Infinite.exists_cellIndex_eq {ι A : Type*} [Fintype A] {X : Set ι} (hX : X.Infinite)
    (φ : A → ι → ℝ) (hφ0 : ∀ a, ∀ x ∈ X, 0 ≤ φ a x) (hφ1 : ∀ x ∈ X, ∑ a, φ a x ≤ 1) (N : ℕ) :
    ∃ c : A → ℕ, (∑ a, c a ≤ N) ∧ {x ∈ X | Real.cellIndex N (fun a ↦ φ a x) = c}.Infinite := by
  obtain ⟨c, hc, hinf⟩ := hX.exists_infinite_fiber (f := fun x ↦ Real.cellIndex N fun a ↦ φ a x)
    (T := {c : A → ℕ | ∑ a, c a ≤ N}) (finite_setOf_sum_le A N)
    fun x hx ↦ Real.sum_cellIndex_le (fun a ↦ hφ0 a x hx) (hφ1 x hx)
  exact ⟨c, hc, hinf⟩

end Set






 

 
example : {c : Fin 2 → ℕ | ∑ a, c a ≤ 0} = {0} := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_two, Nat.le_zero,
    Nat.add_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1⟩
    funext a
    fin_cases a <;> assumption
  · rintro rfl
    exact ⟨rfl, rfl⟩

example : {c : Fin 2 → ℕ | ∑ a, c a ≤ 0}.ncard = (0 + Fintype.card (Fin 2)).choose 2 := by
  rw [Set.ncard_setOf_sum_le]
  norm_num




 
example : ¬ ∑ a, Real.cellIndex 1 (fun _ : Fin 2 ↦ (1 : ℝ)) a ≤ 1 := by
  norm_num [Real.cellIndex_apply, Fin.sum_univ_two]



 
example : (∏ _b : Fin 1, (1 / 4 : ℝ)) ^
    ((Real.cellIndex 2 (Real.logProfile fun _ : Fin 1 ↦ (1 / 4 : ℝ)) 0 : ℝ) / 2) = 1 / 4 := by
  have hp : (∏ _b : Fin 1, (1 / 4 : ℝ)) = 1 / 4 := by simp
  have hlog : Real.log (1 / 4 : ℝ) ≠ 0 := by
    have : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    exact this.ne
  have hprof : Real.logProfile (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) 0 = 1 := by
    rw [Real.logProfile_apply, hp]
    exact div_self hlog
  rw [hp, Real.cellIndex_apply, hprof]
  norm_num [Real.rpow_one]
end
end BaysSec_14

section BaysSec_15




 





















































































 
 public section

noncomputable section

open Set
open scoped Pointwise ENNReal Nat

namespace Nat


 
theorem six_pow_mul_factorial_le (k : ℕ) : 6 ^ k * k ! ≤ (2 * k + 1)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
    rw [e1, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    calc 6 ^ k * 6 * ((k + 1) * k !)
        = 6 * (k + 1) * (6 ^ k * k !) := by ring
      _ ≤ (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1) * (2 * k + 1)! :=
          Nat.mul_le_mul (by nlinarith) ih
      _ = (2 * k + 1 + 1 + 1) * ((2 * k + 1 + 1) * (2 * k + 1)!) := by ring

end Nat

namespace Real


 
theorem sinh_le_mul_exp_sq_div_six {u : ℝ} (hu : 0 ≤ u) : sinh u ≤ u * exp (u ^ 2 / 6) := by
  have hexp : ∀ v : ℝ, HasSum (fun n : ℕ ↦ v ^ n / n !) (exp v) := fun v ↦ by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp v
  have hAB : HasSum (fun n : ℕ ↦ (u ^ n / (n ! : ℝ) - (-u) ^ n / (n ! : ℝ)) / 2) (sinh u) := by
    rw [Real.sinh_eq]; exact ((hexp u).sub (hexp (-u))).div_const 2
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by
    dsimp only at h; omega
  have hzero : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1),
      (u ^ n / (n ! : ℝ) - (-u) ^ n / (n ! : ℝ)) / 2 = 0 := by
    intro n hn
    have hn' : Even n := by
      rcases Nat.even_or_odd n with h | h
      · exact h
      · obtain ⟨k, hk⟩ := h
        exact absurd (⟨k, by dsimp only; omega⟩ : n ∈ Set.range (fun k : ℕ ↦ 2 * k + 1)) hn
    rw [hn'.neg_pow]
    ring
  rw [← hinj.hasSum_iff hzero] at hAB
  have hodd : HasSum (fun k : ℕ ↦ u ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) (sinh u) := by
    refine hAB.congr_fun fun k ↦ ?_
    have : Odd (2 * k + 1) := ⟨k, by ring⟩
    simp only [Function.comp_apply, this.neg_pow]
    ring
  have hC : HasSum (fun k : ℕ ↦ u * ((u ^ 2 / 6) ^ k / (k ! : ℝ))) (u * exp (u ^ 2 / 6)) :=
    (hexp (u ^ 2 / 6)).mul_left u
  refine hasSum_le (fun k ↦ ?_) hodd hC
  have h1 : u * ((u ^ 2 / 6) ^ k / (k ! : ℝ)) = u ^ (2 * k + 1) / (6 ^ k * (k ! : ℝ)) := by
    rw [div_pow, ← pow_mul]
    field_simp
    ring
  have h2 : ((6 ^ k * k ! : ℕ) : ℝ) ≤ (((2 * k + 1)! : ℕ) : ℝ) := by
    exact_mod_cast Nat.six_pow_mul_factorial_le k
  push_cast at h2
  rw [h1]
  gcongr


 
theorem exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hq : 1 + u + u ^ 2 / 2 ≤ exp u := quadratic_le_exp_of_nonneg hu
  have hpos : (0 : ℝ) < 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  have key : 1 ≤ exp u * (1 - u + u ^ 2 / 2) := by
    have h3 := mul_le_mul_of_nonneg_right hq hpos.le
    rw [show (1 + u + u ^ 2 / 2) * (1 - u + u ^ 2 / 2) = 1 + u ^ 4 / 4 by ring] at h3
    nlinarith [pow_nonneg hu 4]
  have he : (0 : ℝ) < exp u := exp_pos u
  have h2 : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  nlinarith [key, h2, he]



 
theorem one_sub_exp_neg_div_le_exp {lam : ℝ} (hlam : 0 < lam) :
    (1 - exp (-lam)) / lam ≤ exp (-(lam / 2) + lam ^ 2 / 24) := by
  have h := sinh_le_mul_exp_sq_div_six (u := lam / 2) (by linarith)
  rw [Real.sinh_eq, show (lam / 2) ^ 2 / 6 = lam ^ 2 / 24 by ring] at h
  have h2 : exp (lam / 2) - exp (-(lam / 2)) ≤ lam * exp (lam ^ 2 / 24) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (-(lam / 2))).le
  have e1 : (exp (lam / 2) - exp (-(lam / 2))) * exp (-(lam / 2)) = 1 - exp (-lam) := by
    rw [sub_mul, ← exp_add, ← exp_add, show lam / 2 + -(lam / 2) = 0 by ring,
      show -(lam / 2) + -(lam / 2) = -lam by ring, exp_zero]
  have e2 : lam * exp (lam ^ 2 / 24) * exp (-(lam / 2))
      = lam * exp (-(lam / 2) + lam ^ 2 / 24) := by
    rw [mul_assoc, ← exp_add, add_comm]
  rw [e1, e2] at h3
  rwa [div_le_iff₀ hlam, mul_comm]

end Real

namespace MeasureTheory

 

variable {m : ℕ}

 
def cubeSimplex (m : ℕ) (t : ℝ) : Set (Fin m → ℝ) :=
  (univ.pi fun _ ↦ Icc (0 : ℝ) 1) ∩ {x | ∑ j, x j ≤ t}

 
def cubeSimplexVolume (m : ℕ) (t : ℝ) : ℝ := (volume (cubeSimplex m t)).toReal

theorem mem_cubeSimplex {t : ℝ} {x : Fin m → ℝ} :
    x ∈ cubeSimplex m t ↔ (∀ j, x j ∈ Icc (0 : ℝ) 1) ∧ ∑ j, x j ≤ t := by
  simp [cubeSimplex, Pi.le_def, forall_and]

theorem measurableSet_cubeSimplex (m : ℕ) (t : ℝ) : MeasurableSet (cubeSimplex m t) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).inter
    (measurableSet_le (by fun_prop) measurable_const)

 
theorem volume_unitCube (m : ℕ) : volume (univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) 1) = 1 := by
  rw [volume_pi_pi]
  simp

theorem cubeSimplex_subset_unitCube (m : ℕ) (t : ℝ) :
    cubeSimplex m t ⊆ univ.pi fun _ ↦ Icc (0 : ℝ) 1 := inter_subset_left

theorem volume_cubeSimplex_ne_top (m : ℕ) (t : ℝ) : volume (cubeSimplex m t) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    (measure_mono (cubeSimplex_subset_unitCube m t))

theorem cubeSimplexVolume_nonneg (m : ℕ) (t : ℝ) : 0 ≤ cubeSimplexVolume m t :=
  ENNReal.toReal_nonneg

theorem cubeSimplexVolume_le_one (m : ℕ) (t : ℝ) : cubeSimplexVolume m t ≤ 1 := by
  rw [cubeSimplexVolume, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (cubeSimplex_subset_unitCube m t)).trans_eq (volume_unitCube m))



 
theorem cubeSimplexVolume_pos (m : ℕ) {t : ℝ} (ht : 0 < t) : 0 < cubeSimplexVolume m t := by
  set c : ℝ := min 1 (t / m) with hcdef
  have hc0 : 0 ≤ c := le_min zero_le_one (by positivity)
  have hsub : (univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) c) ⊆ cubeSimplex m t := by
    intro x hx
    simp only [mem_univ_pi, mem_Icc] at hx
    refine mem_cubeSimplex.mpr ⟨fun j ↦ ⟨(hx j).1, (hx j).2.trans (min_le_left _ _)⟩, ?_⟩
    have hle : ∑ j, x j ≤ (m : ℝ) * c := by
      calc ∑ j, x j ≤ ∑ _j : Fin m, c := Finset.sum_le_sum fun j _ ↦ (hx j).2
        _ = (m : ℝ) * c := by simp
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact ht.le
    · have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have : (m : ℝ) * c ≤ t := by
        have : c ≤ t / m := min_le_right _ _
        calc (m : ℝ) * c ≤ (m : ℝ) * (t / m) := by nlinarith
          _ = t := by field_simp
      linarith
  have hvol : volume (univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) c) = ENNReal.ofReal c ^ m := by
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  have hne : (ENNReal.ofReal c) ^ m ≠ 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · refine pow_ne_zero _ ?_
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, hcdef]
      exact lt_min zero_lt_one (by positivity)
  rw [cubeSimplexVolume, ENNReal.toReal_pos_iff]
  refine ⟨lt_of_lt_of_le (pos_iff_ne_zero.mpr ?_) (measure_mono hsub),
    lt_top_iff_ne_top.mpr (volume_cubeSimplex_ne_top m t)⟩
  rw [hvol]
  exact hne

 
theorem smul_cubeSimplex_subset {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m : ℕ) (t : ℝ) :
    c • cubeSimplex m t ⊆ cubeSimplex m (c * t) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_cubeSimplex] at hx ⊢
  simp only [Pi.smul_apply, smul_eq_mul]
  refine ⟨fun j ↦ ⟨by nlinarith [(hx.1 j).1], by nlinarith [(hx.1 j).1, (hx.1 j).2]⟩, ?_⟩
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hx.2 hc0

 
theorem pow_mul_cubeSimplexVolume_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m : ℕ) (t : ℝ) :
    c ^ m * cubeSimplexVolume m t ≤ cubeSimplexVolume m (c * t) := by
  have hsm : volume (c • cubeSimplex m t) = ENNReal.ofReal (c ^ m) * volume (cubeSimplex m t) := by
    rw [Measure.addHaar_smul]
    simp [abs_of_nonneg (pow_nonneg hc0 m)]
  have hle : volume (c • cubeSimplex m t) ≤ volume (cubeSimplex m (c * t)) :=
    measure_mono (smul_cubeSimplex_subset hc0 hc1 m t)
  rw [hsm] at hle
  have := ENNReal.toReal_mono (volume_cubeSimplex_ne_top m (c * t)) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc0 m)] at this

 


 
def latticePoints (d : Fin m → ℕ) (t : ℝ) : Finset (Fin m → ℕ) :=
  {i ∈ Fintype.piFinset fun j ↦ Finset.range (d j + 1) | ∑ j, (i j : ℝ) / (d j : ℝ) ≤ t}

@[simp] theorem mem_latticePoints {d : Fin m → ℕ} {t : ℝ} {i : Fin m → ℕ} :
    i ∈ latticePoints d t ↔ (∀ j, i j ≤ d j) ∧ ∑ j, (i j : ℝ) / (d j : ℝ) ≤ t := by
  simp [latticePoints]

 
def latticeBox (d : Fin m → ℕ) (i : Fin m → ℕ) : Set (Fin m → ℝ) :=
  univ.pi fun j ↦ Ico ((i j : ℝ) / (d j : ℝ)) (((i j : ℝ) + 1) / (d j : ℝ))

theorem mem_latticeBox_iff {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) {i : Fin m → ℕ} {x : Fin m → ℝ} :
    x ∈ latticeBox d i ↔ ∀ j, (i j : ℝ) ≤ x j * d j ∧ x j * d j < (i j : ℝ) + 1 := by
  have hpos : ∀ j, (0 : ℝ) < d j := fun j ↦ by exact_mod_cast hd j
  simp only [latticeBox, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico,
    div_le_iff₀ (hpos _), lt_div_iff₀ (hpos _)]

 
theorem eq_of_mem_latticeBox {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) {i i' : Fin m → ℕ}
    {x : Fin m → ℝ} (h : x ∈ latticeBox d i) (h' : x ∈ latticeBox d i') : i = i' := by
  rw [mem_latticeBox_iff hd] at h h'
  funext j
  have h1 : (i j : ℝ) < (i' j : ℝ) + 1 := lt_of_le_of_lt (h j).1 (h' j).2
  have h2 : (i' j : ℝ) < (i j : ℝ) + 1 := lt_of_le_of_lt (h' j).1 (h j).2
  have h1' : i j < i' j + 1 := by exact_mod_cast h1
  have h2' : i' j < i j + 1 := by exact_mod_cast h2
  omega

 
theorem pairwiseDisjoint_latticeBox {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) (s : Set (Fin m → ℕ)) :
    s.PairwiseDisjoint (latticeBox d) := fun i _ i' _ hne ↦ by
  rw [Function.onFun, Set.disjoint_left]
  exact fun x hx hx' ↦ hne (eq_of_mem_latticeBox hd hx hx')

theorem volume_latticeBox {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) (i : Fin m → ℕ) :
    volume (latticeBox d i) = ENNReal.ofReal (∏ j, (d j : ℝ))⁻¹ := by
  have hpos : ∀ j, (0 : ℝ) < d j := fun j ↦ by exact_mod_cast hd j
  rw [latticeBox, volume_pi_pi]
  have : ∀ j : Fin m, volume (Ico ((i j : ℝ) / (d j : ℝ)) (((i j : ℝ) + 1) / (d j : ℝ)))
      = ENNReal.ofReal ((d j : ℝ))⁻¹ := by
    intro j
    rw [Real.volume_Ico, div_sub_div_same, add_sub_cancel_left, one_div]
  rw [Finset.prod_congr rfl fun j _ ↦ this j, ← ENNReal.ofReal_prod_of_nonneg
    (fun j _ ↦ by positivity), ← Finset.prod_inv_distrib]

theorem measurableSet_latticeBox (d : Fin m → ℕ) (i : Fin m → ℕ) :
    MeasurableSet (latticeBox d i) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico


 
theorem cubeSimplex_subset_iUnion_latticeBox {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) (t : ℝ) :
    cubeSimplex m t ⊆ ⋃ i ∈ latticePoints d t, latticeBox d i := by
  have hpos : ∀ j, (0 : ℝ) < d j := fun j ↦ by exact_mod_cast hd j
  intro x hx
  rw [mem_cubeSimplex] at hx
  have hxnn : ∀ j, (0 : ℝ) ≤ x j * d j := fun j ↦ mul_nonneg (hx.1 j).1 (hpos j).le
  have hle : ∀ j, ((⌊x j * d j⌋₊ : ℕ) : ℝ) ≤ x j * d j := fun j ↦ Nat.floor_le (hxnn j)
  have hlt : ∀ j, x j * d j < ((⌊x j * d j⌋₊ : ℕ) : ℝ) + 1 := fun j ↦ Nat.lt_floor_add_one _
  have hdiv : ∀ j, ((⌊x j * d j⌋₊ : ℕ) : ℝ) / (d j : ℝ) ≤ x j := fun j ↦
    (div_le_iff₀ (hpos j)).2 (hle j)
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun j ↦ ⌊x j * d j⌋₊, ?_, (mem_latticeBox_iff hd).2 fun j ↦ ⟨hle j, hlt j⟩⟩
  · refine mem_latticePoints.2 ⟨fun j ↦ ?_, ?_⟩
    · have : x j * d j ≤ (d j : ℝ) := by nlinarith [(hx.1 j).2, hpos j]
      simpa using Nat.floor_mono this
    · exact le_trans (Finset.sum_le_sum fun j _ ↦ hdiv j) hx.2


 
theorem cubeSimplexVolume_mul_prod_le_card {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) (t : ℝ) :
    cubeSimplexVolume m t * ∏ j, (d j : ℝ) ≤ ((latticePoints d t).card : ℝ) := by
  have hpos : ∀ j, (0 : ℝ) < d j := fun j ↦ by exact_mod_cast hd j
  have hprod : (0 : ℝ) < ∏ j, (d j : ℝ) := Finset.prod_pos fun j _ ↦ hpos j
  have key : volume (cubeSimplex m t)
      ≤ ((latticePoints d t).card : ℝ≥0∞) * ENNReal.ofReal (∏ j, (d j : ℝ))⁻¹ := by
    refine (measure_mono (cubeSimplex_subset_iUnion_latticeBox hd t)).trans ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun i _ ↦ volume_latticeBox hd i, Finset.sum_const, nsmul_eq_mul]
  have key' := ENNReal.toReal_mono (by finiteness) key
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at key'
  rw [← le_div_iff₀ hprod, div_eq_mul_inv]
  exact key'


 
theorem card_latticePoints_le {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) {t : ℝ} (ht : 0 < t) :
    ((latticePoints d t).card : ℝ)
      ≤ cubeSimplexVolume m t * (1 + max 1 t⁻¹ * ∑ j, (d j : ℝ)⁻¹) ^ m * ∏ j, (d j : ℝ) := by
  have hpos : ∀ j, (0 : ℝ) < d j := fun j ↦ by exact_mod_cast hd j
  have hprod : (0 : ℝ) < ∏ j, (d j : ℝ) := Finset.prod_pos fun j _ ↦ hpos j
  obtain ⟨del, hdel⟩ : ∃ del, del = ∑ j, (d j : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨rho, hrho⟩ : ∃ rho, rho = max 1 t⁻¹ * del := ⟨_, rfl⟩
  have hdel0 : 0 ≤ del := hdel ▸ Finset.sum_nonneg fun j _ ↦ by positivity
  have hmax1 : (1 : ℝ) ≤ max 1 t⁻¹ := le_max_left _ _
  have hrho0 : 0 ≤ rho := hrho ▸ mul_nonneg (by linarith) hdel0
  have hdelrho : del ≤ rho := by rw [hrho]; nlinarith
  have hdrho : ∀ j, (d j : ℝ)⁻¹ ≤ rho := fun j ↦ le_trans
    (hdel ▸ Finset.single_le_sum (f := fun j ↦ (d j : ℝ)⁻¹) (fun j _ ↦ by positivity)
      (Finset.mem_univ j)) hdelrho
  have htrho : del ≤ t * rho := by
    have h1 : t⁻¹ * del ≤ max 1 t⁻¹ * del := mul_le_mul_of_nonneg_right (le_max_right _ _) hdel0
    calc del = t * (t⁻¹ * del) := by field_simp
      _ ≤ t * (max 1 t⁻¹ * del) := mul_le_mul_of_nonneg_left h1 ht.le
      _ = t * rho := by rw [hrho]
  have h1rho : (0 : ℝ) < 1 + rho := by linarith
  
  have hsub : (⋃ i ∈ latticePoints d t, latticeBox d i) ⊆ (1 + rho) • cubeSimplex m t := by
    intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    rw [mem_latticePoints] at hi
    rw [mem_latticeBox_iff hd] at hxi
    have hxl : ∀ j, (i j : ℝ) / (d j : ℝ) ≤ x j := fun j ↦ (div_le_iff₀ (hpos j)).2 (hxi j).1
    have hxu : ∀ j, x j < (i j : ℝ) / (d j : ℝ) + (d j : ℝ)⁻¹ := fun j ↦ by
      have h := (lt_div_iff₀ (hpos j)).2 (hxi j).2
      rwa [add_div, one_div] at h
    have hxnn : ∀ j, 0 ≤ x j := fun j ↦
      le_trans (by positivity : (0 : ℝ) ≤ (i j : ℝ) / (d j : ℝ)) (hxl j)
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ h1rho.ne']
    rw [mem_cubeSimplex]
    refine ⟨fun j ↦ ⟨?_, ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hxnn j)
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [inv_mul_le_iff₀ h1rho, mul_one]
      have h1 : (i j : ℝ) / (d j : ℝ) ≤ 1 :=
        (div_le_one (hpos j)).2 (by exact_mod_cast hi.1 j)
      linarith [hxu j, hdrho j]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [inv_mul_le_iff₀ h1rho]
      have hsum : ∑ j, x j ≤ (∑ j, (i j : ℝ) / (d j : ℝ)) + del := by
        rw [hdel, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ (hxu j).le
      nlinarith [hi.2, htrho]
  
  have hunion : volume (⋃ i ∈ latticePoints d t, latticeBox d i)
      = ((latticePoints d t).card : ℝ≥0∞) * ENNReal.ofReal (∏ j, (d j : ℝ))⁻¹ := by
    rw [measure_biUnion_finset (pairwiseDisjoint_latticeBox hd _)
      (fun i _ ↦ measurableSet_latticeBox d i),
      Finset.sum_congr rfl fun i _ ↦ volume_latticeBox hd i, Finset.sum_const, nsmul_eq_mul]
  have hsmulvol : volume ((1 + rho) • cubeSimplex m t)
      = ENNReal.ofReal ((1 + rho) ^ m) * volume (cubeSimplex m t) := by
    rw [Measure.addHaar_smul]
    simp [abs_of_nonneg (pow_nonneg h1rho.le m)]
  have hle : volume (⋃ i ∈ latticePoints d t, latticeBox d i)
      ≤ volume ((1 + rho) • cubeSimplex m t) := measure_mono hsub
  rw [hunion, hsmulvol] at hle
  have hle' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by finiteness) (volume_cubeSimplex_ne_top m t)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hle'
  rw [← hdel, ← hrho]
  calc ((latticePoints d t).card : ℝ)
      = ((latticePoints d t).card : ℝ) * (∏ j, (d j : ℝ))⁻¹ * ∏ j, (d j : ℝ) := by
        field_simp
    _ ≤ (1 + rho) ^ m * cubeSimplexVolume m t * ∏ j, (d j : ℝ) := by
        exact mul_le_mul_of_nonneg_right hle' hprod.le
    _ = cubeSimplexVolume m t * (1 + rho) ^ m * ∏ j, (d j : ℝ) := by ring

 

 
theorem integrable_indicator_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    Integrable (Set.indicator (Icc a b) f) :=
  (hf.integrableOn_Icc).integrable_indicator measurableSet_Icc





 
set_option maxHeartbeats 800000 in
theorem setIntegral_prod_le_exp_mul_pow {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg : Integrable g)
    {lam : ℝ} (hlam : 0 ≤ lam) (hgl : Integrable fun x ↦ Real.exp (-(lam * x)) * g x)
    (m : ℕ) (s : ℝ) :
    ∫ x in {y : Fin m → ℝ | ∑ j, y j ≤ s}, ∏ j, g (x j)
      ≤ Real.exp (lam * s) * (∫ x, Real.exp (-(lam * x)) * g x) ^ m := by
  have hS : MeasurableSet {y : Fin m → ℝ | ∑ j, y j ≤ s} :=
    measurableSet_le (by fun_prop) measurable_const
  have hvol : (volume : Measure (Fin m → ℝ)) = Measure.pi fun _ ↦ volume := volume_pi
  have hint1 : Integrable fun x : Fin m → ℝ ↦ ∏ j, g (x j) := by
    rw [hvol]; exact Integrable.fintype_prod (f := fun _ : Fin m ↦ fun t : ℝ ↦ g t) (fun _ ↦ hg)
  have hint2 : Integrable fun x : Fin m → ℝ ↦ ∏ j, Real.exp (-(lam * x j)) * g (x j) := by
    rw [hvol]; exact Integrable.fintype_prod (f := fun _ : Fin m ↦ fun t : ℝ ↦ Real.exp (-(lam * t)) * g t) (fun _ ↦ hgl)
  rw [← integral_indicator hS]
  calc ∫ x : Fin m → ℝ, Set.indicator {y : Fin m → ℝ | ∑ j, y j ≤ s} (fun x ↦ ∏ j, g (x j)) x
      ≤ ∫ x : Fin m → ℝ, Real.exp (lam * s) * ∏ j, Real.exp (-(lam * x j)) * g (x j) := by
        refine integral_mono (hint1.indicator hS) (hint2.const_mul _) fun x ↦ ?_
        have hprodnn : 0 ≤ ∏ j, g (x j) := Finset.prod_nonneg fun j _ ↦ hg0 _
        have hfac : ∏ j, Real.exp (-(lam * x j)) * g (x j)
            = Real.exp (-(lam * ∑ j, x j)) * ∏ j, g (x j) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum]
          congr 1
          simp [Finset.mul_sum]
        rcases le_or_gt (∑ j, x j) s with h | h
        · rw [Set.indicator_of_mem (show x ∈ {y : Fin m → ℝ | ∑ j, y j ≤ s} from h), hfac,
            ← mul_assoc, ← Real.exp_add]
          refine le_mul_of_one_le_left hprodnn (Real.one_le_exp ?_)
          have h2 := mul_nonneg hlam (sub_nonneg.2 h)
          rw [mul_sub] at h2
          linarith
        · rw [Set.indicator_of_notMem
            (show x ∉ {y : Fin m → ℝ | ∑ j, y j ≤ s} from not_le.2 h), hfac]
          positivity
    _ = Real.exp (lam * s) * ∫ x : Fin m → ℝ, ∏ j, Real.exp (-(lam * x j)) * g (x j) :=
        integral_const_mul _ _
    _ = Real.exp (lam * s) * (∫ x, Real.exp (-(lam * x)) * g x) ^ m := by
        rw [integral_fintype_prod_volume_eq_pow fun x ↦ Real.exp (-(lam * x)) * g x,
          Fintype.card_fin]

 

 
theorem prod_indicator_Icc (m : ℕ) (x : Fin m → ℝ) :
    ∏ j, Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) (x j)
      = Set.indicator (univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) 1) (1 : (Fin m → ℝ) → ℝ) x := by
  by_cases h : ∀ j, x j ∈ Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem (show x ∈ univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) 1 from
      fun j _ ↦ h j)]
    exact Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (h j) _
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hx : x ∉ univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) 1 := fun hall ↦ hj (hall j (mem_univ j))
    rw [Set.indicator_of_notMem hx]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)


 
theorem cubeSimplexVolume_eq_setIntegral (m : ℕ) (t : ℝ) :
    cubeSimplexVolume m t
      = ∫ x in {y : Fin m → ℝ | ∑ j, y j ≤ t},
          ∏ j, Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) (x j) := by
  have hS : MeasurableSet {y : Fin m → ℝ | ∑ j, y j ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hS]
  simp_rw [prod_indicator_Icc]
  rw [Set.indicator_indicator, integral_indicator_one (hS.inter
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)), measureReal_def, cubeSimplexVolume,
    cubeSimplex, Set.inter_comm]

theorem integrable_indicator_unitInterval :
    Integrable (Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ)) :=
  integrable_indicator_Icc (by fun_prop)

theorem integrable_exp_mul_indicator_unitInterval (lam : ℝ) :
    Integrable fun x ↦ Real.exp (-(lam * x)) * Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x := by
  have : (fun x ↦ Real.exp (-(lam * x)) * Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x)
      = Set.indicator (Icc (0 : ℝ) 1) fun x ↦ Real.exp (-(lam * x)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [this]
  exact integrable_indicator_Icc (by fun_prop)

 
theorem integral_exp_mul_indicator_unitInterval {lam : ℝ} (hlam : lam ≠ 0) :
    ∫ x, Real.exp (-(lam * x)) * Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x
      = (1 - Real.exp (-lam)) / lam := by
  have hrw : (fun x ↦ Real.exp (-(lam * x)) * Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x)
      = Set.indicator (Icc (0 : ℝ) 1) fun x ↦ Real.exp (-lam * x) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, neg_mul]
  rw [hrw, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) (neg_ne_zero.2 hlam)]
  simp only [mul_zero, mul_one, integral_exp, Real.exp_zero, smul_eq_mul]
  field_simp
  ring



 
theorem cubeSimplexVolume_le_exp_neg (m : ℕ) {eps : ℝ} (heps : 0 ≤ eps) :
    cubeSimplexVolume m ((1 / 2 - eps) * m) ≤ Real.exp (-(6 * m * eps ^ 2)) := by
  rcases eq_or_lt_of_le heps with h | h
  · rw [show -(6 * (m : ℝ) * eps ^ 2) = 0 by rw [← h]; ring, Real.exp_zero]
    exact cubeSimplexVolume_le_one _ _
  · have hlam : (0 : ℝ) < 12 * eps := by linarith
    have hmom := setIntegral_prod_le_exp_mul_pow
      (g := Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ))
      (Set.indicator_nonneg fun y _ ↦ zero_le_one) integrable_indicator_unitInterval
      hlam.le (integrable_exp_mul_indicator_unitInterval _) m ((1 / 2 - eps) * m)
    rw [← cubeSimplexVolume_eq_setIntegral,
      integral_exp_mul_indicator_unitInterval hlam.ne'] at hmom
    have hone : Real.exp (-(12 * eps)) ≤ 1 := by
      have := Real.exp_le_exp.2 (show -(12 * eps) ≤ 0 by linarith)
      rwa [Real.exp_zero] at this
    have hbase : (0 : ℝ) ≤ (1 - Real.exp (-(12 * eps))) / (12 * eps) :=
      div_nonneg (by linarith) hlam.le
    have hstep : (1 - Real.exp (-(12 * eps))) / (12 * eps)
        ≤ Real.exp (-((12 * eps) / 2) + (12 * eps) ^ 2 / 24) :=
      Real.one_sub_exp_neg_div_le_exp hlam
    refine hmom.trans ?_
    calc Real.exp (12 * eps * ((1 / 2 - eps) * m))
            * ((1 - Real.exp (-(12 * eps))) / (12 * eps)) ^ m
        ≤ Real.exp (12 * eps * ((1 / 2 - eps) * m))
            * Real.exp (-((12 * eps) / 2) + (12 * eps) ^ 2 / 24) ^ m := by gcongr
      _ = Real.exp (-(6 * m * eps ^ 2)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring

 

 
theorem integral_one_sub_pow (k : ℕ) : ∫ x in (0 : ℝ)..1, (1 - x) ^ k = 1 / ((k : ℝ) + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (fun u ↦ u ^ k) 1
  simp only [sub_zero, sub_self] at h
  rw [h, integral_pow]
  simp

 
theorem integral_one_sub_pow_mul_self (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ k * x = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun u ↦ u ^ k * (1 - u)) 1
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  have i1 : IntervalIntegrable (fun x : ℝ ↦ x ^ k) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ k).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (k + 1)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ (k + 1)).intervalIntegrable 0 1
  rw [h, intervalIntegral.integral_congr (g := fun x : ℝ ↦ x ^ k - x ^ (k + 1))
      (fun x _ ↦ by ring), intervalIntegral.integral_sub i1 i2, integral_pow, integral_pow]
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

 
theorem integral_one_sub_pow_mul_sq (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ k * x ^ 2
      = 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun u ↦ u ^ k * (1 - u) ^ 2) 1
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  have i1 : IntervalIntegrable (fun x : ℝ ↦ x ^ k - 2 * x ^ (k + 1)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ k - 2 * x ^ (k + 1)).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (k + 2)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ (k + 2)).intervalIntegrable 0 1
  have i3 : IntervalIntegrable (fun x : ℝ ↦ x ^ k) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ k).intervalIntegrable 0 1
  have i4 : IntervalIntegrable (fun x : ℝ ↦ 2 * x ^ (k + 1)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ 2 * x ^ (k + 1)).intervalIntegrable 0 1
  rw [h, intervalIntegral.integral_congr
      (g := fun x : ℝ ↦ x ^ k - 2 * x ^ (k + 1) + x ^ (k + 2)) (fun x _ ↦ by ring),
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_sub i3 i4,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h3 : ((k : ℝ) + 3) ≠ 0 := by positivity
  push_cast
  field_simp
  ring


 
theorem integral_quadratic_mul_one_sub_pow (k : ℕ) (a b c : ℝ) :
    ∫ x in (0 : ℝ)..1, (a + b * x + c * x ^ 2) * (((k : ℝ) + 1) * (1 - x) ^ k)
      = a + b / ((k : ℝ) + 2) + c * 2 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h3 : ((k : ℝ) + 3) ≠ 0 := by positivity
  have i1 : IntervalIntegrable (fun x : ℝ ↦ ((k : ℝ) + 1) * a * (1 - x) ^ k) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ ((k : ℝ) + 1) * a * (1 - x) ^ k).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun x : ℝ ↦ ((k : ℝ) + 1) * b * ((1 - x) ^ k * x)
      + ((k : ℝ) + 1) * c * ((1 - x) ^ k * x ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ ((k : ℝ) + 1) * b * ((1 - x) ^ k * x)
      + ((k : ℝ) + 1) * c * ((1 - x) ^ k * x ^ 2)).intervalIntegrable 0 1
  have i3 : IntervalIntegrable (fun x : ℝ ↦ ((k : ℝ) + 1) * b * ((1 - x) ^ k * x)) volume 0 1 :=
    (by fun_prop :
      Continuous fun x : ℝ ↦ ((k : ℝ) + 1) * b * ((1 - x) ^ k * x)).intervalIntegrable 0 1
  have i4 : IntervalIntegrable
      (fun x : ℝ ↦ ((k : ℝ) + 1) * c * ((1 - x) ^ k * x ^ 2)) volume 0 1 :=
    (by fun_prop :
      Continuous fun x : ℝ ↦ ((k : ℝ) + 1) * c * ((1 - x) ^ k * x ^ 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_congr
      (g := fun x : ℝ ↦ ((k : ℝ) + 1) * a * (1 - x) ^ k
        + (((k : ℝ) + 1) * b * ((1 - x) ^ k * x) + ((k : ℝ) + 1) * c * ((1 - x) ^ k * x ^ 2)))
      (fun x _ ↦ by ring),
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add i3 i4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_sub_pow, integral_one_sub_pow_mul_self,
    integral_one_sub_pow_mul_sq]
  field_simp
  ring



 
def simplexCoordDensity (n : ℕ) : ℝ → ℝ :=
  Set.indicator (Icc (0 : ℝ) 1) fun x ↦ (n : ℝ) * (1 - x) ^ (n - 1)

theorem simplexCoordDensity_nonneg (n : ℕ) (x : ℝ) : 0 ≤ simplexCoordDensity n x :=
  Set.indicator_nonneg (fun y hy ↦ mul_nonneg (Nat.cast_nonneg n)
    (pow_nonneg (by linarith [hy.2]) _)) x

theorem integrable_simplexCoordDensity (n : ℕ) : Integrable (simplexCoordDensity n) :=
  integrable_indicator_Icc (by fun_prop)

theorem integrable_exp_mul_simplexCoordDensity (n : ℕ) (lam : ℝ) :
    Integrable fun x ↦ Real.exp (-(lam * x)) * simplexCoordDensity n x := by
  have hrw : (fun x ↦ Real.exp (-(lam * x)) * simplexCoordDensity n x)
      = Set.indicator (Icc (0 : ℝ) 1)
        fun x ↦ Real.exp (-(lam * x)) * ((n : ℝ) * (1 - x) ^ (n - 1)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
      simp [simplexCoordDensity, Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [hrw]
  exact integrable_indicator_Icc (by fun_prop)

 
theorem integral_mul_simplexCoordDensity (f : ℝ → ℝ) (n : ℕ) :
    ∫ x, f x * simplexCoordDensity n x
      = ∫ x in (0 : ℝ)..1, f x * ((n : ℝ) * (1 - x) ^ (n - 1)) := by
  have hrw : (fun x ↦ f x * simplexCoordDensity n x)
      = Set.indicator (Icc (0 : ℝ) 1) fun x ↦ f x * ((n : ℝ) * (1 - x) ^ (n - 1)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
      simp [simplexCoordDensity, Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [hrw, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]




 
theorem integral_exp_mul_simplexCoordDensity_le {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, Real.exp (-(lam * x)) * simplexCoordDensity n x
      ≤ 1 - lam / (n + 1) + lam ^ 2 / ((n + 1) * (n + 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hpoint : ∀ x, Real.exp (-(lam * x)) * simplexCoordDensity (k + 1) x
      ≤ (1 + (-lam) * x + (lam ^ 2 / 2) * x ^ 2) * simplexCoordDensity (k + 1) x := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · refine mul_le_mul_of_nonneg_right ?_ (simplexCoordDensity_nonneg _ x)
      have hux : 0 ≤ lam * x := mul_nonneg hlam hx.1
      have := Real.exp_neg_le_one_sub_add_sq_div_two hux
      nlinarith [this]
    · simp [simplexCoordDensity, Set.indicator_of_notMem, hx]
  have hint : ∫ x, (1 + (-lam) * x + (lam ^ 2 / 2) * x ^ 2) * simplexCoordDensity (k + 1) x
      = 1 - lam / ((k + 1 : ℕ) + 1) + lam ^ 2 / (((k + 1 : ℕ) + 1) * ((k + 1 : ℕ) + 2)) := by
    rw [integral_mul_simplexCoordDensity]
    have hcast : ∀ x : ℝ, ((k + 1 : ℕ) : ℝ) * (1 - x) ^ (k + 1 - 1)
        = ((k : ℝ) + 1) * (1 - x) ^ k := by
      intro x; push_cast; simp
    rw [intervalIntegral.integral_congr (g := fun x : ℝ ↦
      (1 + (-lam) * x + (lam ^ 2 / 2) * x ^ 2) * (((k : ℝ) + 1) * (1 - x) ^ k))
      (fun x _ ↦ by rw [hcast]), integral_quadratic_mul_one_sub_pow]
    have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((k : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  calc ∫ x, Real.exp (-(lam * x)) * simplexCoordDensity (k + 1) x
      ≤ ∫ x, (1 + (-lam) * x + (lam ^ 2 / 2) * x ^ 2) * simplexCoordDensity (k + 1) x := by
        refine integral_mono (integrable_exp_mul_simplexCoordDensity _ _) ?_ hpoint
        have hrw : (fun x ↦ (1 + (-lam) * x + (lam ^ 2 / 2) * x ^ 2)
            * simplexCoordDensity (k + 1) x)
            = Set.indicator (Icc (0 : ℝ) 1) fun x ↦ (1 + (-lam) * x + (lam ^ 2 / 2) * x ^ 2)
              * ((((k : ℕ) + 1 : ℕ) : ℝ) * (1 - x) ^ (k + 1 - 1)) := by
          funext x
          by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
            simp [simplexCoordDensity, Set.indicator_of_mem, Set.indicator_of_notMem, hx]
        rw [hrw]
        exact integrable_indicator_Icc (by fun_prop)
    _ = _ := hint

 
theorem setIntegral_prod_simplexCoordDensity_le {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    (m : ℕ) (s : ℝ) :
    ∫ x in {y : Fin m → ℝ | ∑ j, y j ≤ s}, ∏ j, simplexCoordDensity n (x j)
      ≤ Real.exp (lam * s + m * (-(lam / (n + 1)) + lam ^ 2 / ((n + 1) * (n + 2)))) := by
  have hcher := setIntegral_prod_le_exp_mul_pow (g := simplexCoordDensity n)
    (simplexCoordDensity_nonneg n) (integrable_simplexCoordDensity n) hlam
    (integrable_exp_mul_simplexCoordDensity n lam) m s
  refine hcher.trans ?_
  have hmgf0 : 0 ≤ ∫ x, Real.exp (-(lam * x)) * simplexCoordDensity n x :=
    integral_nonneg fun x ↦ mul_nonneg (Real.exp_pos _).le (simplexCoordDensity_nonneg n x)
  have hexp : (∫ x, Real.exp (-(lam * x)) * simplexCoordDensity n x)
      ≤ Real.exp (-(lam / (n + 1)) + lam ^ 2 / ((n + 1) * (n + 2))) := by
    refine (integral_exp_mul_simplexCoordDensity_le hn hlam).trans ?_
    have := Real.add_one_le_exp (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
    linarith
  calc Real.exp (lam * s) * (∫ x, Real.exp (-(lam * x)) * simplexCoordDensity n x) ^ m
      ≤ Real.exp (lam * s)
        * Real.exp (-(lam / (n + 1)) + lam ^ 2 / ((n + 1) * (n + 2))) ^ m := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]


 
theorem setIntegral_prod_simplexCoordDensity_le_exp {n : ℕ} (hn : 1 ≤ n) {eta : ℝ}
    (heta : 0 ≤ eta) (m : ℕ) :
    ∫ x in {y : Fin m → ℝ | ∑ j, y j ≤ m / (n + 1) - m * eta},
        ∏ j, simplexCoordDensity n (x j)
      ≤ Real.exp (-((n + 1) * (n + 2) * eta ^ 2 * m / 4)) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  refine (setIntegral_prod_simplexCoordDensity_le hn
    (lam := eta * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) (by positivity) m _).trans ?_
  refine le_of_eq (congrArg Real.exp ?_)
  field_simp
  ring


 
theorem integral_simplexCoordDensity {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, simplexCoordDensity n x = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : ∫ x, simplexCoordDensity (k + 1) x
      = ∫ x, (1 + 0 * x + 0 * x ^ 2) * simplexCoordDensity (k + 1) x := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hcast : ∀ x : ℝ, ((k + 1 : ℕ) : ℝ) * (1 - x) ^ (k + 1 - 1)
      = ((k : ℝ) + 1) * (1 - x) ^ k := by
    intro x; push_cast; simp
  rw [h1, integral_mul_simplexCoordDensity, intervalIntegral.integral_congr
    (g := fun x : ℝ ↦ (1 + 0 * x + 0 * x ^ 2) * (((k : ℝ) + 1) * (1 - x) ^ k))
    (fun x _ ↦ by rw [hcast]), integral_quadratic_mul_one_sub_pow]
  ring




 
theorem cubeSimplexVolume_eq_one (m : ℕ) {t : ℝ} (ht : (m : ℝ) ≤ t) :
    cubeSimplexVolume m t = 1 := by
  have hset : cubeSimplex m t = univ.pi fun _ ↦ Icc (0 : ℝ) 1 := by
    refine Set.Subset.antisymm (cubeSimplex_subset_unitCube m t) fun x hx ↦ ?_
    refine mem_cubeSimplex.2 ⟨fun j ↦ hx j (mem_univ j), ?_⟩
    calc ∑ j, x j ≤ ∑ _j : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (hx j (mem_univ j)).2
      _ = m := by simp
      _ ≤ t := ht
  rw [cubeSimplexVolume, hset, volume_unitCube]
  simp

 

 
example (m : ℕ) {t : ℝ} (ht : (m : ℝ) ≤ t) : cubeSimplexVolume m t = 1 :=
  cubeSimplexVolume_eq_one m ht

 
example (m : ℕ) {t : ℝ} (ht : t < 0) : cubeSimplexVolume m t = 0 := by
  have hset : cubeSimplex m t = ∅ := by
    ext x
    simp only [mem_cubeSimplex, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (h1 j).1
    linarith
  simp [cubeSimplexVolume, hset]


 
example {t : ℝ} (ht : 0 ≤ t) : cubeSimplexVolume 1 t = min 1 t := by
  have hset : cubeSimplex 1 t = univ.pi fun _ : Fin 1 ↦ Icc (0 : ℝ) (min 1 t) := by
    ext x
    simp only [mem_cubeSimplex, Fin.sum_univ_one, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Icc, le_min_iff, Fin.forall_fin_one]
    tauto
  rw [cubeSimplexVolume, hset, volume_pi_pi, Finset.prod_congr rfl fun j _ ↦ Real.volume_Icc,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, sub_zero,
    ENNReal.toReal_ofReal (le_min zero_le_one ht)]



 
example : ¬ (((latticePoints (fun _ : Fin 1 ↦ 1) 0).card : ℝ)
    ≤ cubeSimplexVolume 1 0
      * (1 + max 1 (0 : ℝ)⁻¹ * ∑ _ : Fin 1, ((1 : ℕ) : ℝ)⁻¹) ^ 1
        * ∏ _ : Fin 1, ((1 : ℕ) : ℝ)) := by
  have hzero : cubeSimplexVolume 1 0 = 0 := by
    have hsub : cubeSimplex 1 0 ⊆ univ.pi fun _ : Fin 1 ↦ Icc (0 : ℝ) 0 := by
      intro x hx
      rw [mem_cubeSimplex, Fin.sum_univ_one] at hx
      exact fun j _ ↦ ⟨(hx.1 j).1, by simpa [Fin.eq_zero j] using hx.2⟩
    have : volume (cubeSimplex 1 0) = 0 := by
      refine measure_mono_null hsub ?_
      rw [volume_pi_pi]
      simp
    simp [cubeSimplexVolume, this]
  have hmem : (fun _ : Fin 1 ↦ 0) ∈ latticePoints (fun _ : Fin 1 ↦ 1) 0 :=
    mem_latticePoints.2 ⟨fun j ↦ by norm_num, by norm_num⟩
  have hcard : 1 ≤ (latticePoints (fun _ : Fin 1 ↦ 1) 0).card :=
    Finset.card_pos.2 ⟨_, hmem⟩
  rw [hzero]
  push Not
  have : (1 : ℝ) ≤ ((latticePoints (fun _ : Fin 1 ↦ 1) 0).card : ℝ) := by exact_mod_cast hcard
  linarith



 
example {n : ℕ} (hn : 1 ≤ n) : ∫ x, simplexCoordDensity n x = 1 :=
  integral_simplexCoordDensity hn

end MeasureTheory

end

end
end BaysSec_15

section BaysSec_16




 











































 

 public section

open Matrix Module

namespace Module.Dual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F E : Type*} [CommRing F] [CommRing E]

 
theorem eq_sum_coeff (M : Dual F (ι → F)) (x : ι → F) :
    M x = ∑ j, M (Pi.single j 1) * x j := by
  rw [LinearMap.pi_apply_eq_sum_univ M x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  funext k
  simp [Pi.single_apply, eq_comm]


 
def compRingHom (M : Dual F (ι → F)) (f : F →+* E) : Dual E (ι → E) :=
  ∑ j, f (M (Pi.single j 1)) • (LinearMap.proj j : Dual E (ι → E))

theorem compRingHom_apply (M : Dual F (ι → F)) (f : F →+* E) (z : ι → E) :
    M.compRingHom f z = ∑ j, f (M (Pi.single j 1)) * z j := by
  simp [compRingHom]

@[simp] theorem compRingHom_single (M : Dual F (ι → F)) (f : F →+* E) (j : ι) :
    M.compRingHom f (Pi.single j 1) = f (M (Pi.single j 1)) := by
  rw [compRingHom_apply, Finset.sum_eq_single j (fun b _ hb ↦ by
    rw [Pi.single_eq_of_ne hb, mul_zero]) (fun h ↦ absurd (Finset.mem_univ j) h),
    Pi.single_eq_same, mul_one]


 
theorem compRingHom_comp (M : Dual F (ι → F)) (f : F →+* E) (x : ι → F) :
    M.compRingHom f (fun i ↦ f (x i)) = f (M x) := by
  rw [compRingHom_apply, eq_sum_coeff M x, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]

 
theorem compRingHom_compRingHom {E' : Type*} [CommRing E'] (M : Dual F (ι → F)) (f : F →+* E)
    (g : E →+* E') : (M.compRingHom f).compRingHom g = M.compRingHom (g.comp f) := by
  refine LinearMap.ext fun z ↦ ?_
  rw [compRingHom_apply, compRingHom_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [compRingHom_single]; rfl

section Field

variable {F E : Type*} [Field F] [Field E]


 
def coeffMatrix (L : ι → Dual F (ι → F)) : Matrix ι ι F :=
  Matrix.of fun i j ↦ L i (Pi.single j 1)


 
theorem sum_smul_eq_zero_iff (L : ι → Dual F (ι → F)) (c : ι → F) :
    ∑ i, c i • L i = 0 ↔ ∑ i, c i • coeffMatrix L i = 0 := by
  constructor
  · intro h
    funext j
    have := congrFun (congrArg (fun (M : Dual F (ι → F)) ↦ (M : (ι → F) → F)) h) (Pi.single j 1)
    simpa [coeffMatrix, Finset.sum_apply] using this
  · intro h
    refine LinearMap.ext fun z ↦ ?_
    have hz : ∀ j, ∑ i, c i * L i (Pi.single j 1) = 0 := fun j ↦ by
      have := congrFun h j
      simpa [coeffMatrix, Finset.sum_apply] using this
    simp only [LinearMap.zero_apply]
    calc (∑ i, c i • L i) z = ∑ i, c i * L i z := by simp [Finset.sum_apply]
      _ = ∑ i, c i * ∑ j, L i (Pi.single j 1) * z j := by
          exact Finset.sum_congr rfl fun i _ ↦ by rw [eq_sum_coeff (L i) z]
      _ = ∑ j, (∑ i, c i * L i (Pi.single j 1)) * z j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [hz]


 
theorem linearIndependent_iff_isUnit_coeffMatrix (L : ι → Dual F (ι → F)) :
    LinearIndependent F L ↔ IsUnit (coeffMatrix L) := by
  rw [← Matrix.linearIndependent_row_iff_isUnit, Fintype.linearIndependent_iff,
    Fintype.linearIndependent_iff]
  exact forall_congr' fun c ↦ imp_congr_left (sum_smul_eq_zero_iff L c)



 
theorem linearIndependent_compRingHom {L : ι → Dual F (ι → F)} (hL : LinearIndependent F L)
    (f : F →+* E) : LinearIndependent E fun i ↦ (L i).compRingHom f := by
  rw [linearIndependent_iff_isUnit_coeffMatrix] at hL ⊢
  have hmap : coeffMatrix (fun i ↦ (L i).compRingHom f) = (coeffMatrix L).map f := by
    ext i j
    simp [coeffMatrix, compRingHom_single]
  have hdet : ((coeffMatrix L).map f).det = f (coeffMatrix L).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [hmap, Matrix.isUnit_iff_isUnit_det, hdet]
  rw [Matrix.isUnit_iff_isUnit_det] at hL
  exact hL.map f

end Field

end Module.Dual
end
end BaysSec_16

section BaysSec_17




 





































































 

 public section

noncomputable section

open Finset Real Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

section FiniteSupport

variable {ι : Type*} [Finite ι]

 
theorem FinitePlace.hasFiniteMulSupport_iSup {x : ι → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K ↦ ⨆ i, v (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hsub : Function.mulSupport (fun v : FinitePlace K ↦ ⨆ i, v (x i))
      ⊆ ⋃ i ∈ {i : ι | x i ≠ 0}, Function.mulSupport (fun v : FinitePlace K ↦ v (x i)) := by
    intro v hv
    by_contra hc
    refine hv ?_
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not,
      Set.mem_ofPred_eq] at hc
    have hall : ∀ i, v (x i) ≤ 1 := by
      intro i
      rcases eq_or_ne (x i) 0 with h | h
      · rw [h, map_zero]; exact zero_le_one
      · exact le_of_eq (hc i h)
    have h1 : v (x i₀) = 1 := hc i₀ hi₀
    refine le_antisymm (Real.iSup_le hall zero_le_one) ?_
    rw [← h1]
    exact Finite.le_ciSup_of_le i₀ le_rfl
  exact Set.Finite.subset
    (Set.Finite.biUnion (Set.toFinite _) fun i hi ↦ FinitePlace.hasFiniteMulSupport hi) hsub

 
theorem prod_le_finprod_of_one_le {α : Type*} {f : α → ℝ} (s : Finset α) (hf : ∀ a, 1 ≤ f a)
    (hfin : Function.HasFiniteMulSupport f) : ∏ a ∈ s, f a ≤ ∏ᶠ a, f a := by
  have h1 : Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
    refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
    simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
    exact ha.1
  have h2 : (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
    rw [← finprod_mem_def, finprod_mem_coe_finset]
  rw [← h2]
  exact finprod_le_finprod₀ h1
    (fun a ↦ le_trans zero_le_one (Set.one_le_mulIndicator (fun b _ ↦ hf b) a)) hfin
    (Set.mulIndicator_le_self' fun b _ ↦ hf b)


 
theorem finprod_le_prod_of_le_one_outside {α : Type*} {f : α → ℝ} (s : Finset α)
    (hf0 : ∀ a, 0 ≤ f a) (hf : ∀ a ∉ s, f a ≤ 1) (hfin : Function.HasFiniteMulSupport f) :
    ∏ᶠ a, f a ≤ ∏ a ∈ s, f a := by
  have h1 : Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
    refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
    simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
    exact ha.1
  have h2 : (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
    rw [← finprod_mem_def, finprod_mem_coe_finset]
  rw [← h2]
  refine finprod_le_finprod₀ hfin hf0 h1 fun a ↦ ?_
  by_cases ha : a ∈ s
  · rw [Set.mulIndicator_of_mem (by exact_mod_cast ha)]
  · rw [Set.mulIndicator_of_notMem (by exact_mod_cast ha)]
    exact hf a ha

end FiniteSupport



 

section LinearForm

variable {ρ : Type*} [Finite ρ] [Nonempty ρ]

omit [Nonempty ρ] in
 
private theorem bp17_inv_card_le_iSup_infinite (w : InfinitePlace K) {b : ρ → K} {t : Finset ρ}
    (ht : ∑ p ∈ t, b p = 1) : ((#t : ℝ))⁻¹ ≤ ⨆ p, w (b p) := by
  have hb : ∀ p, w (b p) ≤ ⨆ q, w (b q) := fun p ↦ Finite.le_ciSup_of_le p le_rfl
  have h1 : (1 : ℝ) ≤ ∑ p ∈ t, w (b p) := by
    calc (1 : ℝ) = w (∑ p ∈ t, b p) := by rw [ht, map_one]
      _ ≤ ∑ p ∈ t, w (b p) := w.1.sum_le _ _
  have h2 : ∑ p ∈ t, w (b p) ≤ (#t : ℝ) * ⨆ q, w (b q) := by
    calc ∑ p ∈ t, w (b p) ≤ ∑ _p ∈ t, ⨆ q, w (b q) := Finset.sum_le_sum fun p _ ↦ hb p
      _ = (#t : ℝ) * ⨆ q, w (b q) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : 0 < (#t : ℝ) := by
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · simp at ht
    · exact_mod_cast Finset.card_pos.mpr hne
  rw [inv_le_iff_one_le_mul₀ hcard]
  linarith


 
private theorem bp17_one_le_iSup_finite (w : FinitePlace K) {b : ρ → K} {t : Finset ρ}
    (ht : ∑ p ∈ t, b p = 1) : (1 : ℝ) ≤ ⨆ p, w (b p) := by
  have hb : ∀ p, w (b p) ≤ ⨆ q, w (b q) := fun p ↦ Finite.le_ciSup_of_le p le_rfl
  have key : w (∑ p ∈ t, b p) ≤ ⨆ q, w (b q) := by
    refine Finset.sum_induction b (fun y ↦ w y ≤ ⨆ q, w (b q))
      (fun a c ha hc ↦ (w.add_le a c).trans (max_le ha hc)) ?_ (fun p _ ↦ hb p)
    have : (0 : ℝ) ≤ ⨆ q, w (b q) := le_trans (w.1.nonneg _) (hb Classical.ofNonempty)
    simpa using this
  rw [ht, map_one] at key
  exact key



 
private theorem bp17_normalization {b : ρ → K} {t : Finset ρ} (hD : ∑ p ∈ t, b p ≠ 0) :
    (1 : ℝ) ≤ (#t : ℝ) ∧ ((∑ p ∈ t, b p)⁻¹ • b) ≠ 0 ∧
      (∑ p ∈ t, ((∑ p ∈ t, b p)⁻¹ • b) p) = 1 ∧
      Height.mulHeight ((∑ p ∈ t, b p)⁻¹ • b) = Height.mulHeight b ∧
      (∀ u : InfinitePlace K, ((#t : ℝ))⁻¹ ≤ ⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p)) ∧
      (∀ u : FinitePlace K, (1 : ℝ) ≤ ⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p)) ∧
      (∀ u : InfinitePlace K, (⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p))
        = (u (∑ p ∈ t, b p))⁻¹ * ⨆ p, u (b p)) ∧
      ∀ u : FinitePlace K, (⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p))
        = (u (∑ p ∈ t, b p))⁻¹ * ⨆ p, u (b p) := by
  have hb : b ≠ 0 := fun h ↦ hD (by simp [h])
  have hz : ((∑ p ∈ t, b p)⁻¹ • b) ≠ 0 := smul_ne_zero (inv_ne_zero hD) hb
  have hsum : (∑ p ∈ t, ((∑ p ∈ t, b p)⁻¹ • b) p) = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hD
  have hcard : (1 : ℝ) ≤ (#t : ℝ) := by
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · simp at hsum
    · exact_mod_cast Finset.card_pos.mpr hne
  refine ⟨hcard, hz, hsum, Height.mulHeight_smul_eq_mulHeight b (inv_ne_zero hD),
    fun u ↦ bp17_inv_card_le_iSup_infinite u hsum, fun u ↦ bp17_one_le_iSup_finite u hsum,
    fun u ↦ ?_, fun u ↦ ?_⟩
  · have hp : ∀ p, u (((∑ p ∈ t, b p)⁻¹ • b) p) = (u (∑ p ∈ t, b p))⁻¹ * u (b p) := fun p ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    simp only [hp]
    exact (Real.mul_iSup_of_nonneg (by positivity) _).symm
  · have hp : ∀ p, u (((∑ p ∈ t, b p)⁻¹ • b) p) = (u (∑ p ∈ t, b p))⁻¹ * u (b p) := fun p ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    simp only [hp]
    exact (Real.mul_iSup_of_nonneg (by positivity) _).symm

omit [Nonempty ρ] in


 
private theorem bp17_bound_of_local_lower {z : ρ → K} (hz : z ≠ 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hinf : ∀ u : InfinitePlace K, c ≤ ⨆ p, u (z p))
    (hfin : ∀ u : FinitePlace K, (1 : ℝ) ≤ ⨆ p, u (z p)) :
    (∀ w : InfinitePlace K,
        (⨆ p, w (z p)) ^ w.mult ≤ (c⁻¹) ^ Height.totalWeight K * Height.mulHeight z) ∧
      ∀ w : FinitePlace K,
        (⨆ p, w (z p)) ≤ (c⁻¹) ^ Height.totalWeight K * Height.mulHeight z := by
  classical
  have hHeq : Height.mulHeight z
      = (∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult) * ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) :=
    NumberField.mulHeight_eq hz
  have hfinC : Function.HasFiniteMulSupport (fun u : FinitePlace K ↦ ⨆ p, u (z p)) :=
    FinitePlace.hasFiniteMulSupport_iSup hz
  have hcpow : (0 : ℝ) < c ^ Height.totalWeight K := pow_pos hc0 _
  have hprodC : (1 : ℝ) ≤ ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) := one_le_finprod hfin
  have hsum : ∀ s : Finset (InfinitePlace K),
      c ^ (∑ u ∈ s, u.mult) ≤ ∏ u ∈ s, (⨆ p, u (z p)) ^ u.mult := by
    intro s
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun u _ ↦ pow_nonneg hc0.le _)
      fun u _ ↦ pow_le_pow_left₀ hc0.le (hinf u) _
  have htw : Height.totalWeight K = ∑ u : InfinitePlace K, u.mult :=
    NumberField.totalWeight_eq_sum_mult K
  constructor
  · intro w
    have herase : ∑ u ∈ univ.erase w, u.mult ≤ Height.totalWeight K := by
      rw [htw]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    have hsplit : (∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult)
        = (⨆ p, w (z p)) ^ w.mult * ∏ u ∈ univ.erase w, (⨆ p, u (z p)) ^ u.mult :=
      (Finset.mul_prod_erase _ _ (mem_univ w)).symm
    have hlow : c ^ Height.totalWeight K * (⨆ p, w (z p)) ^ w.mult
        ≤ ∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult := by
      rw [hsplit]
      have h1 : c ^ Height.totalWeight K ≤ c ^ (∑ u ∈ univ.erase w, u.mult) :=
        pow_le_pow_of_le_one hc0.le hc1 herase
      have h2 := hsum (univ.erase w)
      have h3 : (0 : ℝ) ≤ (⨆ p, w (z p)) ^ w.mult :=
        pow_nonneg (le_trans hc0.le (hinf w)) _
      nlinarith [hcpow, h1.trans h2]
    have hfinal : c ^ Height.totalWeight K * (⨆ p, w (z p)) ^ w.mult ≤ Height.mulHeight z := by
      rw [hHeq]
      have hnn := Finset.prod_nonneg
        (fun u (_ : u ∈ (univ : Finset (InfinitePlace K))) ↦
          pow_nonneg (le_trans hc0.le (hinf u)) u.mult)
      nlinarith [hlow, hprodC, hnn]
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hcpow, mul_comm]
    exact hfinal
  · intro w
    have hlow : c ^ Height.totalWeight K ≤ ∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult := by
      have := hsum univ
      rwa [← htw] at this
    have hCw : (⨆ p, w (z p)) ≤ ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) := by
      have := prod_le_finprod_of_one_le (f := fun u : FinitePlace K ↦ ⨆ p, u (z p)) {w} hfin hfinC
      simpa using this
    have hfinal : c ^ Height.totalWeight K * (⨆ p, w (z p)) ≤ Height.mulHeight z := by
      rw [hHeq]
      nlinarith [hlow, hCw, hcpow, le_trans zero_le_one (hfin w)]
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hcpow, mul_comm]
    exact hfinal




 
theorem InfinitePlace.iSup_pow_mult_le_of_sum_ne_zero (w : InfinitePlace K) (b : ρ → K)
    (t : Finset ρ) (hD : ∑ p ∈ t, b p ≠ 0) :
    (⨆ p, w (b p)) ^ w.mult
      ≤ (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) ^ w.mult := by
  obtain ⟨hcard, hz, hsum, hHeq, hinf, hfin, hscaleI, hscaleF⟩ := bp17_normalization hD
  obtain ⟨key, -⟩ := bp17_bound_of_local_lower hz (c := ((#t : ℝ))⁻¹)
    (by positivity) ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hcard)).mpr hcard) hinf hfin
  have hw : (0 : ℝ) < w (∑ p ∈ t, b p) := by
    simpa using (InfinitePlace.pos_iff (w := w)).mpr hD
  have hk := key w
  rw [hscaleI w, hHeq, inv_inv, mul_pow] at hk
  calc (⨆ p, w (b p)) ^ w.mult
      = ((w (∑ p ∈ t, b p))⁻¹ ^ w.mult * (⨆ p, w (b p)) ^ w.mult)
          * w (∑ p ∈ t, b p) ^ w.mult := by
        rw [mul_comm _ ((⨆ p, w (b p)) ^ w.mult), mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hw.ne', one_pow, mul_one]
    _ ≤ ((#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b) * w (∑ p ∈ t, b p) ^ w.mult :=
        mul_le_mul_of_nonneg_right hk (pow_nonneg hw.le _)
    _ = (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) ^ w.mult := rfl


 
theorem FinitePlace.iSup_le_of_sum_ne_zero (w : FinitePlace K) (b : ρ → K)
    (t : Finset ρ) (hD : ∑ p ∈ t, b p ≠ 0) :
    (⨆ p, w (b p)) ≤ (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) := by
  obtain ⟨hcard, hz, hsum, hHeq, hinf, hfin, hscaleI, hscaleF⟩ := bp17_normalization hD
  obtain ⟨-, key⟩ := bp17_bound_of_local_lower hz (c := ((#t : ℝ))⁻¹)
    (by positivity) ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hcard)).mpr hcard) hinf hfin
  have hw : (0 : ℝ) < w (∑ p ∈ t, b p) := FinitePlace.pos_iff.mpr hD
  have hk := key w
  rw [hscaleF w, hHeq, inv_inv] at hk
  calc (⨆ p, w (b p))
      = ((w (∑ p ∈ t, b p))⁻¹ * ⨆ p, w (b p)) * w (∑ p ∈ t, b p) := by
        rw [mul_comm _ (⨆ p, w (b p)), mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]
    _ ≤ ((#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b) * w (∑ p ∈ t, b p) :=
        mul_le_mul_of_nonneg_right hk hw.le
    _ = (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) := rfl

 

section DotProduct

variable {σ : Type*} [Fintype σ] [Nonempty σ]

omit [Nonempty σ] in
 
private theorem bp17_diagonal_data (a z : σ → K) (hD : ∑ s, a s * z s ≠ 0) :
    ∃ t : Finset (σ × σ), #t = Fintype.card σ ∧
      (∑ p ∈ t, (fun p : σ × σ ↦ a p.1 * z p.2) p) = ∑ s, a s * z s ∧
      Height.mulHeight (fun p : σ × σ ↦ a p.1 * z p.2)
        = Height.mulHeight a * Height.mulHeight z := by
  classical
  have ha : a ≠ 0 := fun h ↦ hD (by simp [h])
  have hz : z ≠ 0 := fun h ↦ hD (by simp [h])
  refine ⟨Finset.univ.image fun s ↦ (s, s), ?_, ?_, Height.mulHeight_fun_mul_eq ha hz⟩
  · rw [Finset.card_image_of_injective _ (fun s t h ↦ (Prod.mk.injEq .. ▸ h).1),
      Finset.card_univ]
  · rw [Finset.sum_image (fun s _ t _ h ↦ (Prod.mk.injEq .. ▸ h).1)]



 
theorem InfinitePlace.iSup_mul_iSup_pow_mult_le (w : InfinitePlace K) (a z : σ → K)
    (hD : ∑ s, a s * z s ≠ 0) :
    ((⨆ s, w (a s)) * ⨆ s, w (z s)) ^ w.mult
      ≤ (Fintype.card σ : ℝ) ^ Height.totalWeight K
        * (Height.mulHeight a * Height.mulHeight z) * w (∑ s, a s * z s) ^ w.mult := by
  obtain ⟨t, hcard, hsum, hH⟩ := bp17_diagonal_data a z hD
  have key := InfinitePlace.iSup_pow_mult_le_of_sum_ne_zero w
    (fun p : σ × σ ↦ a p.1 * z p.2) t (by rw [hsum]; exact hD)
  rwa [hsum, hcard, hH, Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg w a z] at key

 
theorem FinitePlace.iSup_mul_iSup_le (w : FinitePlace K) (a z : σ → K)
    (hD : ∑ s, a s * z s ≠ 0) :
    ((⨆ s, w (a s)) * ⨆ s, w (z s))
      ≤ (Fintype.card σ : ℝ) ^ Height.totalWeight K
        * (Height.mulHeight a * Height.mulHeight z) * w (∑ s, a s * z s) := by
  obtain ⟨t, hcard, hsum, hH⟩ := bp17_diagonal_data a z hD
  have key := FinitePlace.iSup_le_of_sum_ne_zero w
    (fun p : σ × σ ↦ a p.1 * z p.2) t (by rw [hsum]; exact hD)
  rwa [hsum, hcard, hH, Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg w a z] at key

end DotProduct

end LinearForm

end NumberField





 

section Examples






 
example (N : ℤ) (hN : N ≠ 0) :
    (∑ s, (![(1 : ℚ), 0]) s * (![(N : ℚ), 0]) s) = (N : ℚ) ∧
      Height.mulHeight (![(N : ℚ), 0]) = 1 ∧
      Height.mulHeight₁ ((N : ℚ)) = (N.natAbs : ℝ) := by
  refine ⟨by simp [Fin.sum_univ_two], ?_, ?_⟩
  · have h1 : (![(N : ℚ), 0]) = (N : ℚ) • (![(1 : ℚ), 0]) := by
      funext i
      fin_cases i <;> simp
    rw [h1, Height.mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hN)]
    have hgcd : (Finset.univ.gcd (![(1 : ℤ), 0])) = 1 := by decide
    have key := Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd
    have hcast : ((↑) : ℤ → ℚ) ∘ (![(1 : ℤ), 0]) = ![(1 : ℚ), 0] := by
      funext i
      fin_cases i <;> simp
    rw [hcast] at key
    rw [key]
    have hone : (⨆ i, |(![(1 : ℤ), 0]) i|) = 1 := by
      refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le 0 (by simp))
      fin_cases i <;> simp
    rw [hone]
    norm_num
  · rw [Rat.mulHeight₁_eq_max]
    simp [Int.natAbs_eq_zero.not.mpr hN, Nat.one_le_iff_ne_zero]

end Examples
end
end
end BaysSec_17

section BaysSec_18




 




























 

 public section

 
theorem Real.exists_le_and_mul_log_add_lt {B E c D₁ : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ D : ℝ, D₁ ≤ D ∧ 0 < D ∧ B * Real.log (D + 2) + E < c * D := by
  set t : ℝ := 4 * B / c + 1 with htdef
  have ht0 : (0 : ℝ) < t := by positivity
  have hBt : B / t ≤ c / 4 := by
    rw [div_le_div_iff₀ ht0 (by norm_num), htdef]
    field_simp
    nlinarith
  set D : ℝ := max (max D₁ 1) ((c / 2 + B * Real.log t + E + 1) * 4 / (3 * c)) with hDdef
  have hD1 : D₁ ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD0 : (1 : ℝ) ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hDbig : (c / 2 + B * Real.log t + E + 1) * 4 / (3 * c) ≤ D := le_max_right _ _
  refine ⟨D, hD1, by linarith, ?_⟩
  have hlog : Real.log (D + 2) ≤ (D + 2) / t + Real.log t - 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (D + 2) / t) (by positivity)
    rw [Real.log_div (by linarith) ht0.ne'] at h
    linarith
  have hstep : B * Real.log (D + 2) ≤ (c / 4) * (D + 2) + B * Real.log t := by
    calc B * Real.log (D + 2) ≤ B * ((D + 2) / t + Real.log t - 1) := by
          exact mul_le_mul_of_nonneg_left hlog hB
      _ = (B / t) * (D + 2) + B * Real.log t - B := by field_simp
      _ ≤ (c / 4) * (D + 2) + B * Real.log t - B := by
          have : (B / t) * (D + 2) ≤ (c / 4) * (D + 2) :=
            mul_le_mul_of_nonneg_right hBt (by linarith)
          linarith
      _ ≤ (c / 4) * (D + 2) + B * Real.log t := by linarith
  have hfin : (c / 2 + B * Real.log t + E + 1) ≤ (3 * c / 4) * D := by
    rw [div_le_iff₀ (by positivity)] at hDbig
    nlinarith
  nlinarith

end
end BaysSec_18
