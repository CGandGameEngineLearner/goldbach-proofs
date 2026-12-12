/-
  TypeI/SieveWeight.lean  ——  H1：筛权 `𝒲` 的除数和展开（`c'_d`）

  记号与论文 §4 对齐：
  * `Pset : Fin K → Finset ℕ` 是 `K` 个素数集（本文件只要求每个元素是素数；
    一般 `K` 的乘积分解还需要两两不交，见文末 TODO）；
  * `V i = Σ_{p ∈ Pset i} 1/p` 以实数参数 `V : Fin K → ℝ` 传入；
  * `omegaIn P n` 是 `n` 落在 `P` 里的素因子个数。

  核心恒等式（`K = 1`，本文件真证）：

      ∑_{d | n} cprime 1 (fun _ => P) (fun _ => V) ρ R d = Wtrunc 1 ... n

  它把“按素因子子集计数”的截断权

      (1/V) Σ_{j=1}^{min(R,ω)} j (ρ-1)^{j-1} C(ω,j)

  展开成除子和。证明骨架：`sum_bij`（`T ↦ ∏_{p∈T} p`，与
  `TypeI/InclusionExclusion.lean` 里 `RZ_eq_sum_moebius` 的骨架相同）把
  `n` 的、支撑在 `P` 上的平方自由除子同子集 `T ⊆ P ∩ primes(n)` 对应起来；
  再用 `Finset.sum_powerset_apply_card` 把子集和按基数分组，得到
  `Σ_j C(ω,j) · j(ρ-1)^{j-1}`。

  一般 `K`（乘积分解）留给文末 TODO：真证没有困难但需要“互不相交素集的
  除子乘积分解”，本块优先交付 `K = 1` 的完整证明。
-/
import Mathlib

namespace Conjectures.Goldbach.TypeI

open Finset

/-- `n` 的素因子中落在 `P` 里的个数（`ω_P(n)`）。 -/
def omegaIn (P : Finset ℕ) (n : ℕ) : ℕ := (n.primeFactors.filter (fun p => p ∈ P)).card

/-- 单素数集的截断权：`(1/V) Σ_{j=1}^{min(R,ω)} j(ρ-1)^{j-1} C(ω,j)`。 -/
noncomputable def Wterm (_P : Finset ℕ) (V ρ : ℝ) (R ω : ℕ) : ℝ :=
  (1 / V) * ∑ j ∈ Finset.Icc 1 (min R ω),
    (j : ℝ) * (ρ - 1) ^ (j - 1) * ((ω.choose j : ℕ) : ℝ)

/-- 单素数集的除子和系数 `c'_d`：只在
`Squarefree d ∧ 1 ≤ ω_P(d) ≤ R ∧ (p | d → p ∈ P)` 上非零。 -/
noncomputable def cterm (P : Finset ℕ) (V ρ : ℝ) (R d : ℕ) : ℝ :=
  if Squarefree d ∧ 1 ≤ omegaIn P d ∧ omegaIn P d ≤ R ∧
      ∀ p ∈ d.primeFactors, p ∈ P then
    (1 / V) * (omegaIn P d : ℝ) * (ρ - 1) ^ (omegaIn P d - 1)
  else 0

/-- 一般 `K` 的截断权：
`∏_i (1/V_i) Σ_{j=1}^{min(R,ω_i(n))} j(ρ-1)^{j-1} C(ω_i(n),j)`。 -/
noncomputable def Wtrunc (K : ℕ) (Pset : Fin K → Finset ℕ) (V : Fin K → ℝ)
    (ρ : ℝ) (R : ℕ) (n : ℕ) : ℝ :=
  ∏ i : Fin K, ((1 / V i) * ∑ j ∈ Finset.Icc 1 (min R (omegaIn (Pset i) n)),
    (j : ℝ) * (ρ - 1) ^ (j - 1) * (((omegaIn (Pset i) n).choose j : ℕ) : ℝ))

/-- 一般 `K` 的除子和系数 `c'_d`。 -/
noncomputable def cprime (K : ℕ) (Pset : Fin K → Finset ℕ) (V : Fin K → ℝ)
    (ρ : ℝ) (R : ℕ) (d : ℕ) : ℝ :=
  if Squarefree d ∧ (∀ i : Fin K, 1 ≤ omegaIn (Pset i) d ∧ omegaIn (Pset i) d ≤ R) ∧
      (∀ p ∈ d.primeFactors, ∃ i : Fin K, p ∈ Pset i) then
    ∏ i : Fin K,
      ((1 / V i) * (omegaIn (Pset i) d : ℝ) * (ρ - 1) ^ (omegaIn (Pset i) d - 1))
  else 0

/-! ### 单素数集的核心恒等式（`K = 1`） -/

/-- 支撑集上的 `cprime` 与 `cterm` 在 `K = 1` 时一致。 -/
lemma cprime_one_eq (P : Finset ℕ) (V ρ : ℝ) (R d : ℕ) :
    cprime 1 (fun _ => P) (fun _ => V) ρ R d = cterm P V ρ R d := by
  unfold cprime cterm
  simp only [Fin.prod_univ_one, Fin.forall_fin_one, Fin.exists_fin_one]
  split_ifs <;> simp_all

/-- `Wtrunc` 在 `K = 1` 时就是 `Wterm`。 -/
lemma Wtrunc_one_eq (P : Finset ℕ) (V ρ : ℝ) (R n : ℕ) :
    Wtrunc 1 (fun _ => P) (fun _ => V) ρ R n = Wterm P V ρ R (omegaIn P n) := by
  unfold Wtrunc Wterm
  simp only [Fin.prod_univ_one]

/-- **核心恒等式（单素数集）**：
`∑_{d | n} c'_d = (1/V) Σ_{j=1}^{min(R,ω_P(n))} j(ρ-1)^{j-1} C(ω_P(n),j)`。 -/
theorem sum_cterm_eq_Wterm (P : Finset ℕ) (V ρ : ℝ) (R : ℕ) {n : ℕ} (hn : n ≠ 0)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ d ∈ n.divisors, cterm P V ρ R d = Wterm P V ρ R (omegaIn P n) := by
  -- `A` 是 `n` 落在 `P` 里的素因子集合，`s = |A| = ω_P(n)`。
  set A : Finset ℕ := n.primeFactors.filter (fun p => p ∈ P) with hA
  have hAcard : omegaIn P n = A.card := rfl
  -- 支撑集：`cterm ≠ 0` 的除子集合。
  set Tset : Finset ℕ :=
    n.divisors.filter (fun d => Squarefree d ∧ 1 ≤ omegaIn P d ∧ omegaIn P d ≤ R ∧
      ∀ p ∈ d.primeFactors, p ∈ P) with hTset
  have hsub : Tset ⊆ n.divisors := fun d hd => (Finset.mem_filter.mp (hTset ▸ hd)).1
  have hzero : ∀ d ∈ n.divisors, d ∉ Tset → cterm P V ρ R d = 0 := by
    intro d hd hdT
    have hnot : ¬ (Squarefree d ∧ 1 ≤ omegaIn P d ∧ omegaIn P d ≤ R ∧
        ∀ p ∈ d.primeFactors, p ∈ P) := by
      intro h
      exact hdT (Finset.mem_filter.mpr ⟨hd, h⟩)
    rw [cterm]
    exact if_neg hnot
  rw [← Finset.sum_subset hsub hzero]
  -- 在支撑集上 `cterm` 取显式值。
  have hval : ∀ d ∈ Tset, cterm P V ρ R d =
      (1 / V) * (omegaIn P d : ℝ) * (ρ - 1) ^ (omegaIn P d - 1) := by
    intro d hd
    obtain ⟨_, hcond⟩ := Finset.mem_filter.mp (hTset ▸ hd)
    rw [cterm, if_pos hcond]
  rw [Finset.sum_congr rfl hval]
  -- 主引理：子集和 = 除子和（`sum_bij`，`T ↦ ∏_{p∈T} p`）。
  have hbij : ∑ T ∈ A.powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ R),
      (1 / V) * (T.card : ℝ) * (ρ - 1) ^ (T.card - 1)
      = ∑ d ∈ Tset, (1 / V) * (omegaIn P d : ℝ) * (ρ - 1) ^ (omegaIn P d - 1) := by
    refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
    · -- 正向：子集 ↦ 乘积除子。
      intro T hT
      obtain ⟨hTps, hcard⟩ := Finset.mem_filter.mp hT
      have hTA : T ⊆ A := Finset.mem_powerset.mp hTps
      have hmem : ∀ p ∈ T, p ∈ n.primeFactors := fun p hp =>
        (Finset.mem_filter.mp (hA ▸ hTA hp)).1
      have hprime : ∀ p ∈ T, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (hmem p hp)
      have hspp : ∀ p ∈ T, p ∈ P := fun p hp =>
        (Finset.mem_filter.mp (hA ▸ hTA hp)).2
      have hdvd : (∏ p ∈ T, p) ∣ n := by
        have hkey := Nat.prod_primeFactors_dvd_iff (n := ∏ p ∈ T, p) (k := n) hn
        rw [Nat.primeFactors_prod hprime] at hkey
        exact hkey.mpr hmem
      have hsq : Squarefree (∏ p ∈ T, p) := by
        have := Nat.squarefree_prod_primeFactors (∏ p ∈ T, p)
        rwa [Nat.primeFactors_prod hprime] at this
      have hω : omegaIn P (∏ p ∈ T, p) = T.card := by
        unfold omegaIn
        rw [Nat.primeFactors_prod hprime, Finset.filter_true_of_mem hspp]
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩, hsq, ?_, ?_, ?_⟩
      · rw [hω]; exact hcard.1
      · rw [hω]; exact hcard.2
      · intro p hp
        rw [Nat.primeFactors_prod hprime] at hp
        exact hspp p hp
    · -- 单射：素因子集还原子集。
      intro T₁ h₁ T₂ h₂ heq
      have hprime1 : ∀ p ∈ T₁, Nat.Prime p := by
        intro p hp
        exact Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp (hA ▸ (Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1) hp)).1
      have hprime2 : ∀ p ∈ T₂, Nat.Prime p := by
        intro p hp
        exact Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp (hA ▸ (Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1) hp)).1
      rw [← Nat.primeFactors_prod hprime1, ← Nat.primeFactors_prod hprime2, heq]
    · -- 满射：逆映射 `d ↦ d.primeFactors`。
      intro d hd
      obtain ⟨hdmem, hsq, h1le, hleR, hsupp⟩ := Finset.mem_filter.mp (hTset ▸ hd)
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hdmem).1
      have hω : omegaIn P d = d.primeFactors.card := by
        unfold omegaIn
        rw [Finset.filter_true_of_mem hsupp]
      refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hdvd hn hp, hsupp p hp⟩
      · rw [hω] at h1le; exact h1le
      · rw [hω] at hleR; exact hleR
    · -- 逐项：`ω_P(∏_{p∈T} p) = |T|`。
      intro T hT
      obtain ⟨hTps, _⟩ := Finset.mem_filter.mp hT
      have hTA : T ⊆ A := Finset.mem_powerset.mp hTps
      have hprime : ∀ p ∈ T, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hA ▸ hTA hp)).1
      have hspp : ∀ p ∈ T, p ∈ P := fun p hp =>
        (Finset.mem_filter.mp (hA ▸ hTA hp)).2
      have hω : omegaIn P (∏ p ∈ T, p) = T.card := by
        unfold omegaIn
        rw [Nat.primeFactors_prod hprime, Finset.filter_true_of_mem hspp]
      rw [hω]
  -- 把 `Wterm` 的右侧换成 `A` 上的子集和。
  rw [← hbij]
  rw [hAcard]
  -- 按基数分组：`Σ_{T⊆A} f(|T|) = Σ_j C(|A|,j) f(j)`。
  rw [Finset.sum_filter]
  set W' : ℕ → ℝ := fun j =>
    (1 / V) * (j : ℝ) * (ρ - 1) ^ (j - 1) * (if 1 ≤ j ∧ j ≤ R then 1 else 0) with hW'
  have hcongr : ∀ T ∈ A.powerset,
      (if 1 ≤ T.card ∧ T.card ≤ R then (1 / V) * (T.card : ℝ) * (ρ - 1) ^ (T.card - 1)
        else 0) = W' T.card := by
    intro T _
    by_cases h : 1 ≤ T.card ∧ T.card ≤ R <;> simp [hW', h]
  rw [Finset.sum_congr rfl hcongr]
  rw [Finset.sum_powerset_apply_card]
  -- 现在：`Σ_{m ∈ range(|A|+1)} C(|A|,m) • W'(m) = Wterm ...`
  have hstep : (∑ m ∈ Finset.range (A.card + 1), (A.card).choose m • W' m)
      = (1 / V) * ∑ j ∈ Finset.Icc 1 (min R A.card),
        (j : ℝ) * (ρ - 1) ^ (j - 1) * ((A.card.choose j : ℕ) : ℝ) := by
    have h1 : (∑ m ∈ Finset.range (A.card + 1), (A.card).choose m • W' m)
        = ∑ m ∈ Finset.range (A.card + 1),
            (if 1 ≤ m ∧ m ≤ R then
              (1 / V) * (m : ℝ) * (ρ - 1) ^ (m - 1) * ((A.card.choose m : ℕ) : ℝ)
             else 0) := by
      refine Finset.sum_congr rfl ?_
      intro m _
      by_cases h : 1 ≤ m ∧ m ≤ R
      · simp only [hW', if_pos h, nsmul_eq_mul]
        ring
      · simp [hW', if_neg h]
    rw [h1, ← Finset.sum_filter]
    have hfilt : (Finset.range (A.card + 1)).filter (fun m => 1 ≤ m ∧ m ≤ R)
        = Finset.Icc 1 (min R A.card) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [hstep, Wterm]


/-- **核心恒等式（BRIEF 形状，`K = 1`）**：
`∑_{d | n} c'_d = ∏_{i<1} (1/V_i) Σ_{j≤min(R,ω_i)} j(ρ-1)^{j-1} C(ω_i,j)`。 -/
theorem sum_cprime_eq_Wtrunc_one (P : Finset ℕ) (V ρ : ℝ) (R : ℕ) {n : ℕ} (hn : n ≠ 0)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ d ∈ n.divisors, cprime 1 (fun _ => P) (fun _ => V) ρ R d
      = Wtrunc 1 (fun _ => P) (fun _ => V) ρ R n := by
  rw [Wtrunc_one_eq]
  rw [Finset.sum_congr rfl (fun d _ => cprime_one_eq P V ρ R d)]
  exact sum_cterm_eq_Wterm P V ρ R hn hP

/-! ### TODO：一般 `K` 的乘积分解

  一般 `K` 的待证命题（真证没有困难，只差“互不相交素集的除子乘积分解”：
  平方自由且支撑在 `⋃ i, Pset i` 的 `d` 与元组 `(T_i ⊆ Pset i ∩ primeFactors n)` 一一对应，
  且 `ω_{Pset i}(d) = |T_i|`）。先记为待证，**不**写成定理：

      theorem sum_cprime_eq_Wtrunc (K : ℕ) (Pset : Fin K → Finset ℕ) (V : Fin K → ℝ) (ρ : ℝ)
          (R : ℕ) (hdisj : ∀ i j : Fin K, i ≠ j → Disjoint (Pset i) (Pset j))
          {n : ℕ} (hn : n ≠ 0) :
          ∑ d ∈ n.divisors, cprime K Pset V ρ R d = Wtrunc K Pset V ρ R n

  证明路线：对 `K` 归纳——把 `d` 写成 `d₀ * e`（`e` 支撑在最后一个 `Pset`，
  `d₀` 支撑在其余 `Pset`），内层用 `K = 1` 的 `sum_cterm_eq_Wterm`
  （本文件已真证）加外层的乘积型幂集对应（`Finset.sum_bij`）。`K = 1` 情形即
  `sum_cprime_eq_Wtrunc_one`。
-/

end Conjectures.Goldbach.TypeI