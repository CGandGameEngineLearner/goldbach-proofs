import Mathlib

open scoped BigOperators

namespace Conjectures.Collatz.ValleyLayersAux

private lemma card_le_succ_of_no_middle
    (m s : ℕ) (hm : 0 < m) (hs : 2 * (s + 1) ≤ m)
    (A : Finset ℕ) (hlt : ∀ i ∈ A, i < m)
    (hno : ∀ i ∈ A, ∀ j ∈ A, i < j → ¬ (s < j - i ∧ (j - i) + s < m)) :
    A.card ≤ s + 1 := by
  classical
  by_cases hne : A.Nonempty
  · let a := A.min' hne
    have haA : a ∈ A := Finset.min'_mem A hne
    have hamin : ∀ i ∈ A, a ≤ i := fun i hi => Finset.min'_le A i hi
    have ham : a < m := hlt a haA
    let f : ℕ → ℕ := fun i =>
      if i = a then s
      else
        let r := i - a
        if r ≤ s then r - 1 else r - (m - s)
    have hf_lt : ∀ i ∈ A, f i < s + 1 := by
      intro i hi
      by_cases hia : i = a
      · simp [f, hia]
      · have hai : a ≤ i := hamin i hi
        have him : i < m := hlt i hi
        have hir : i - a < m := by omega
        have hnot : ¬ (s < i - a ∧ (i - a) + s < m) :=
          hno a haA i hi (by omega)
        have hpair : i - a ≤ s ∨ m ≤ i - a + s := by
          by_cases h1 : i - a ≤ s
          · exact Or.inl h1
          · right
            omega
        simp only [f, hia, ite_false]
        rcases hpair with hlow | hhigh
        · have hbranch : i - a ≤ s := hlow
          simp [hbranch]
          omega
        · have hbranch : ¬ i - a ≤ s := by omega
          simp [hbranch]
          omega
    have hf_lt_of_ne : ∀ i ∈ A, i ≠ a → f i < s := by
      intro i hi hia
      have hai : a ≤ i := hamin i hi
      have him : i < m := hlt i hi
      have hir : i - a < m := by omega
      have hnot : ¬ (s < i - a ∧ (i - a) + s < m) :=
        hno a haA i hi (by omega)
      have hpair : i - a ≤ s ∨ m ≤ i - a + s := by
        by_cases h1 : i - a ≤ s
        · exact Or.inl h1
        · right; omega
      simp only [f, hia, ite_false]
      rcases hpair with hlow | hhigh
      · have hbranch : i - a ≤ s := hlow
        simp [hbranch]
        have : 0 < i - a := by
          have hne' : a ≠ i := Ne.symm hia
          omega
        omega
      · have hbranch : ¬ i - a ≤ s := by omega
        simp [hbranch]
        omega
    have hinj : Set.InjOn f (A : Set ℕ) := by
      intro i hi j hj hij
      by_cases hia : i = a
      · subst i
        by_contra hja
        have hja_ne : j ≠ a := by omega
        have hltj : f j < s := hf_lt_of_ne j hj hja_ne
        have : f a = s := by simp [f]
        omega
      · by_cases hja : j = a
        · subst j
          have hlti : f i < s := hf_lt_of_ne i hi hia
          have : f a = s := by simp [f]
          omega
        · have hai : a ≤ i := hamin i hi
          have haj : a ≤ j := hamin j hj
          have him : i < m := hlt i hi
          have hjm : j < m := hlt j hj
          let ri := i - a
          let rj := j - a
          have hri_m : ri < m := by omega
          have hrj_m : rj < m := by omega
          have hri_pos : 0 < ri := by
            have : i ≠ a := hia
            omega
          have hrj_pos : 0 < rj := by
            have : j ≠ a := hja
            omega
          have hpairi : ri ≤ s ∨ m ≤ ri + s := by
            have hnot : ¬ (s < ri ∧ ri + s < m) :=
              hno a haA i hi (by omega)
            by_cases h1 : ri ≤ s
            · exact Or.inl h1
            · right; omega
          have hpairj : rj ≤ s ∨ m ≤ rj + s := by
            have hnot : ¬ (s < rj ∧ rj + s < m) :=
              hno a haA j hj (by omega)
            by_cases h1 : rj ≤ s
            · exact Or.inl h1
            · right; omega
          have hfi : f i = if ri ≤ s then ri - 1 else ri - (m - s) := by
            simp [f, hia, ri]
          have hfj : f j = if rj ≤ s then rj - 1 else rj - (m - s) := by
            simp [f, hja, rj]
          rw [hfi, hfj] at hij
          rcases hpairi with hlowi | highi <;> rcases hpairj with hlowj | highj
          · have h1 : ri ≤ s := hlowi
            have h2 : rj ≤ s := hlowj
            simp [h1, h2] at hij
            omega
          · have h1 : ri ≤ s := hlowi
            have h2 : ¬ rj ≤ s := by omega
            simp [h1, h2] at hij
            have hgt : ri < rj := by omega
            have hijlt : i < j := by omega
            exact False.elim (hno i hi j hj hijlt (by omega))
          · have h1 : ¬ ri ≤ s := by omega
            have h2 : rj ≤ s := hlowj
            simp [h1, h2] at hij
            have hgt : rj < ri := by omega
            have hji : j < i := by omega
            exact False.elim (hno j hj i hi hji (by omega))
          · have h1 : ¬ ri ≤ s := by omega
            have h2 : ¬ rj ≤ s := by omega
            simp [h1, h2] at hij
            omega
    have hmaps : Set.MapsTo f (A : Set ℕ) ((Finset.range (s + 1) : Finset ℕ) : Set ℕ) := by
      intro i hi
      exact Finset.mem_range.mpr (hf_lt i hi)
    have hcard := Finset.card_le_card_of_injOn f hmaps hinj
    simpa using hcard
  · have hzero : A.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    omega

end Conjectures.Collatz.ValleyLayersAux

theorem Conjectures.Collatz.ValleyLayers : (by
  classical
  exact (
    let path : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun m x k e =>
      (∀ i : ℕ, i ≤ m → x i % 2 = 1) ∧
      (∀ i : ℕ, i < m → 0 < k i ∧ 0 < e i ∧
        2 ^ k i * (2 ^ e i * x (i + 1) + 1) = 3 ^ k i * (x i + 1))
    let K : (ℕ → ℕ) → ℕ → ℕ := fun k j => ∑ i ∈ Finset.range j, k i
    let N : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun k e j =>
      ∑ i ∈ Finset.range j, (k i + e i)
    ∀ (m : ℕ) (x k e : ℕ → ℕ), 0 < m → path m x k e →
    
    x m = x 0 →
    ∀ (r : ℕ) (B s : ℕ → ℕ) (C : ℕ → ℕ → ℕ),
    0 < B 0 → (∀ i : ℕ, i < m → B 0 ≤ x i) →
    (∀ l : ℕ, l < r → B l ≤ B (l+1) ∧ 2 * (s l + 1) ≤ m) →
    (∀ l i j : ℕ, l < r → i < j → j < m →
      x i < B (l+1) → x j < B (l+1) →
      K k j - K k i ≤ C l (j-i) ∧
      K k m - (K k j - K k i) ≤ C l (m-(j-i))) →
    (∀ l d : ℕ, l < r → s l < d → d + s l < m →
      C l d + C l (m-d) < K k m) →
    (N k e m : ℝ) * Real.log 2 - (K k m : ℝ) * Real.log 3 <
      (m : ℝ) / B r + ∑ l ∈ Finset.range r,
        ((s l : ℝ) + 1) * (1 / (B l : ℝ) - 1 / (B (l+1) : ℝ)))) := by
  classical
  dsimp only
  intro m x k e hm hpath hxm r B s C hB0 hxlow hBnondec harc hbudget
  rcases hpath with ⟨hodd, hstep⟩

  let Kp : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, k i
  let Ep : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, e i
  let Np : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, (k i + e i)
  let K : ℕ := Kp m
  let E : ℕ := Ep m
  let Nsum : ℕ := Np m
  let Gv : ℝ := (2 : ℝ) ^ Nsum * (x m : ℝ) / ((3 : ℝ) ^ K * (x 0 : ℝ))
  let d : ℕ → ℝ := fun i => (1 - (2 / 3 : ℝ) ^ k i) / (x i : ℝ)

  have hKp_succ : ∀ j, Kp (j + 1) = Kp j + k j := by
    intro j
    simp [Kp, Finset.sum_range_succ]
  have hEp_succ : ∀ j, Ep (j + 1) = Ep j + e j := by
    intro j
    simp [Ep, Finset.sum_range_succ]
  have hNp_succ : ∀ j, Np (j + 1) = Np j + (k j + e j) := by
    intro j
    simp [Np, Finset.sum_range_succ]
  have hNp_eq : ∀ j, Np j = Kp j + Ep j := by
    intro j
    simp [Np, Kp, Ep, Finset.sum_add_distrib]
  have hNsum_eq : Nsum = K + E := by
    change Np m = Kp m + Ep m
    exact hNp_eq m

  have hposx : ∀ i ≤ m, 0 < x i := by
    intro i hi
    have hmod := hodd i hi
    omega
  have hxposR : ∀ i ≤ m, (0 : ℝ) < (x i : ℝ) := by
    intro i hi
    exact_mod_cast hposx i hi
  have hxneR : ∀ i ≤ m, (x i : ℝ) ≠ 0 := by
    intro i hi
    exact ne_of_gt (hxposR i hi)
  have hkpos : ∀ i < m, 0 < k i := by
    intro i hi
    exact (hstep i hi).1
  have hepos : ∀ i < m, 0 < e i := by
    intro i hi
    exact (hstep i hi).2.1
  have hEqNat : ∀ i < m,
      2 ^ k i * (2 ^ e i * x (i + 1) + 1) = 3 ^ k i * (x i + 1) := by
    intro i hi
    exact (hstep i hi).2.2
  have hEqR : ∀ i < m,
      (2 : ℝ) ^ k i * ((2 : ℝ) ^ e i * (x (i + 1) : ℝ) + 1) =
        (3 : ℝ) ^ k i * ((x i : ℝ) + 1) := by
    intro i hi
    exact_mod_cast hEqNat i hi

  have hfactor : ∀ i < m,
      1 + d i =
        ((2 : ℝ) / 3) ^ k i *
          ((2 : ℝ) ^ e i * ((x (i + 1) : ℝ) / (x i : ℝ))) := by
    intro i hi
    have hxi : (x i : ℝ) ≠ 0 := hxneR i (le_of_lt hi)
    have h3 : (3 : ℝ) ^ k i ≠ 0 := by positivity
    dsimp [d]
    rw [div_pow]
    field_simp [hxi, h3]
    linarith [hEqR i hi]

  have hprod_expand :
      (∏ i ∈ Finset.range m, (1 + d i)) =
        (∏ i ∈ Finset.range m, ((2 : ℝ) / 3) ^ k i) *
          ((∏ i ∈ Finset.range m, (2 : ℝ) ^ e i) *
            (∏ i ∈ Finset.range m, ((x (i + 1) : ℝ) / (x i : ℝ)))) := by
    rw [Finset.prod_congr rfl (fun i hi => hfactor i (Finset.mem_range.mp hi))]
    simp_rw [Finset.prod_mul_distrib]

  have hprod1 :
      (∏ i ∈ Finset.range m, ((2 : ℝ) / 3) ^ k i) =
        ((2 : ℝ) / 3) ^ K := by
    rw [Finset.prod_pow_eq_pow_sum]
  have hprod2 :
      (∏ i ∈ Finset.range m, (2 : ℝ) ^ e i) = (2 : ℝ) ^ E := by
    rw [Finset.prod_pow_eq_pow_sum]
  have hprod3 :
      (∏ i ∈ Finset.range m, ((x (i + 1) : ℝ) / (x i : ℝ))) =
        (x m : ℝ) / (x 0 : ℝ) := by
    have htele : ∀ n, (∀ i ≤ n, (x i : ℝ) ≠ 0) →
        (∏ i ∈ Finset.range n, ((x (i + 1) : ℝ) / (x i : ℝ))) =
          (x n : ℝ) / (x 0 : ℝ) := by
      intro n
      induction n with
      | zero =>
          intro hn
          have h0 : (x 0 : ℝ) ≠ 0 := hn 0 (Nat.zero_le 0)
          simp [h0]
      | succ n ih =>
          intro hn
          rw [Finset.prod_range_succ]
          rw [ih (fun i hi => hn i (Nat.le_succ_of_le hi))]
          have hxn : (x n : ℝ) ≠ 0 := hn n (Nat.le_succ n)
          have hx0 : (x 0 : ℝ) ≠ 0 := hn 0 (Nat.zero_le _)
          field_simp [hxn, hx0]
    exact htele m (fun i hi => hxneR i hi)

  have hprod_GE :
      (∏ i ∈ Finset.range m, (1 + d i)) =
        ((2 : ℝ) / 3) ^ K *
          ((2 : ℝ) ^ E * ((x m : ℝ) / (x 0 : ℝ))) := by
    rw [hprod_expand, hprod1, hprod2, hprod3]

  have hprod : Gv = ∏ i ∈ Finset.range m, (1 + d i) := by
    rw [hprod_GE]
    dsimp [Gv]
    rw [hNsum_eq, pow_add, div_pow]
    have hx0 : (x 0 : ℝ) ≠ 0 := hxneR 0 (Nat.zero_le m)
    have h3 : (3 : ℝ) ^ K ≠ 0 := by positivity
    field_simp [hx0, h3]

  have hdpos : ∀ i < m, 0 < d i := by
    intro i hi
    have hu_lt : (2 / 3 : ℝ) ^ k i < 1 := by
      exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (hkpos i hi))
    have hxi : (0 : ℝ) < (x i : ℝ) := hxposR i (le_of_lt hi)
    simp only [d]
    exact div_pos (by linarith) hxi

  have hlog_sum : Real.log Gv =
      ∑ i ∈ Finset.range m, Real.log (1 + d i) := by
    rw [hprod]
    rw [Real.log_prod]
    intro i hi
    have hdi := hdpos i (Finset.mem_range.mp hi)
    positivity

  have hterm_log_lt : ∀ i ∈ Finset.range m,
      Real.log (1 + d i) < (1 : ℝ) / (x i : ℝ) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hdi : 0 < d i := hdpos i hi'
    have hxi : (0 : ℝ) < (x i : ℝ) := hxposR i (le_of_lt hi')
    have hlog_lt_d : Real.log (1 + d i) < d i := by
      have := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + d i) (by linarith)
      linarith
    have hd_lt : d i < (1 : ℝ) / (x i : ℝ) := by
      have hupos : 0 < (2 / 3 : ℝ) ^ k i := by positivity
      have hnum : 1 - (2 / 3 : ℝ) ^ k i < 1 := by linarith
      have := div_lt_div_of_pos_right hnum hxi
      simpa [d] using this
    linarith

  have hlog_bound : Real.log Gv < ∑ i ∈ Finset.range m, (1 : ℝ) / (x i : ℝ) := by
    rw [hlog_sum]
    have hne : (Finset.range m).Nonempty := by
      rw [Finset.nonempty_range_iff]
      exact Nat.ne_of_gt hm
    exact Finset.sum_lt_sum_of_nonempty hne hterm_log_lt

  have hGv_cycle : Gv = (2 : ℝ) ^ Nsum / (3 : ℝ) ^ K := by
    dsimp [Gv]
    have hx0 : (x 0 : ℝ) ≠ 0 := hxneR 0 (Nat.zero_le m)
    have hxmeq : (x m : ℝ) = (x 0 : ℝ) := by exact_mod_cast hxm
    have h3 : (3 : ℝ) ^ K ≠ 0 := by positivity
    rw [hxmeq]
    field_simp [hx0, h3]

  have hlogG_eq :
      Real.log Gv = (Nsum : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    rw [hGv_cycle, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]

  have hKmono : ∀ {a b : ℕ}, a ≤ b → Kp a ≤ Kp b := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      (by intro i hi1 hi2; exact Nat.zero_le _)

  have hBstep : ∀ l < r, B l ≤ B (l + 1) := by
    intro l hl
    exact (hBnondec l hl).1

  have hBmono_le : ∀ {a b : ℕ}, b ≤ r → a ≤ b → B a ≤ B b := by
    intro a b hb hab
    induction b with
    | zero =>
        have : a = 0 := by omega
        subst a
        exact le_rfl
    | succ b ih =>
        by_cases hba : a = b + 1
        · subst a
          exact le_rfl
        · have hab' : a ≤ b := by omega
          have hb' : b ≤ r := by omega
          have hstep : B b ≤ B (b + 1) := hBstep b (by omega)
          exact (ih hb' hab').trans hstep

  have hBpos : ∀ l ≤ r, 0 < B l := by
    intro l hl
    have h0l : B 0 ≤ B l := hBmono_le hl (Nat.zero_le l)
    exact lt_of_lt_of_le hB0 h0l

  let A : ℕ → Finset ℕ := fun l =>
    (Finset.range m).filter (fun i => x i < B (l + 1))

  have hcard : ∀ l < r, (A l).card ≤ s l + 1 := by
    intro l hl
    apply Conjectures.Collatz.ValleyLayersAux.card_le_succ_of_no_middle m (s l) hm
    · exact (hBnondec l hl).2
    · intro i hi
      exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    · intro i hi j hj hij hmid
      have him := Finset.mem_filter.mp hi
      have hjm := Finset.mem_filter.mp hj
      have himlt : i < m := Finset.mem_range.mp him.1
      have hjmlt : j < m := Finset.mem_range.mp hjm.1
      have hxi : x i < B (l + 1) := him.2
      have hxj : x j < B (l + 1) := hjm.2
      have hbounds := harc l i j hl hij hjmlt hxi hxj
      have hsumlt := hbudget l (j - i) hl hmid.1 hmid.2
      have hKjle : Kp j ≤ Kp m := hKmono (by omega)
      have hsuble : Kp j - Kp i ≤ Kp m := (Nat.sub_le _ _).trans hKjle
      have hvanish : Kp j - Kp i + (Kp m - (Kp j - Kp i)) = Kp m := by omega
      omega

  let D : ℕ → ℝ := fun l => (1 : ℝ) / (B l : ℝ) - 1 / (B (l + 1) : ℝ)

  have hDnonneg : ∀ l < r, 0 ≤ D l := by
    intro l hl
    have hBlR : (0 : ℝ) < (B l : ℝ) := by exact_mod_cast hBpos l (by omega)
    have hBl1R : (0 : ℝ) < (B (l + 1) : ℝ) := by
      exact_mod_cast hBpos (l + 1) (by omega)
    have hstepR : (B l : ℝ) ≤ (B (l + 1) : ℝ) := by
      exact_mod_cast hBstep l hl
    have hinv : (1 : ℝ) / (B (l + 1) : ℝ) ≤ 1 / (B l : ℝ) :=
      one_div_le_one_div_of_le hBlR hstepR
    dsimp [D]
    linarith

  have hpoint : ∀ i ∈ Finset.range m,
      (1 : ℝ) / (x i : ℝ) ≤
        (1 : ℝ) / (B r : ℝ) +
          ∑ l ∈ Finset.range r,
            (if x i < B (l + 1) then D l else 0) := by
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hxi_pos : (0 : ℝ) < (x i : ℝ) := hxposR i (le_of_lt him)
    have hxi_ge0 : (B 0 : ℝ) ≤ (x i : ℝ) := by
      exact_mod_cast hxlow i him
    by_cases hhit : ∃ l, l < r ∧ x i < B (l + 1)
    · let h := Nat.find hhit
      have hhspec : h < r ∧ x i < B (h + 1) := Nat.find_spec hhit
      have hhmin : ∀ l < h, ¬ (l < r ∧ x i < B (l + 1)) := by
        intro l hl
        exact Nat.find_min hhit hl
      have hBlower : B h ≤ x i := by
        by_cases hzero : h = 0
        · rw [hzero]
          exact hxlow i him
        · have hpos : 0 < h := Nat.pos_of_ne_zero hzero
          have hlt : h - 1 < h := by omega
          have hnot := hhmin (h - 1) hlt
          have hlt_r : h - 1 < r := by omega
          have hpred : h - 1 + 1 = h := Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
          have hnx : ¬ x i < B h := by
            intro hx
            exact hnot ⟨hlt_r, by simpa [hpred] using hx⟩
          exact Nat.le_of_not_gt hnx
      have hsum_eq :
          ∑ l ∈ Finset.range r,
              (if x i < B (l + 1) then D l else 0) =
            (1 : ℝ) / (B h : ℝ) - 1 / (B r : ℝ) := by
        let g : ℕ → ℝ := fun l => if x i < B (l + 1) then D l else 0
        have hhr : h < r := hhspec.1
        have hsplit := Finset.sum_range_add g h (r - h)
        have hhadd : h + (r - h) = r := by omega
        have hsplit' : ∑ l ∈ Finset.range r, g l =
            ∑ l ∈ Finset.range h, g l +
              ∑ l ∈ Finset.range (r - h), g (h + l) := by
          simpa [hhadd] using hsplit
        have hzero : ∑ l ∈ Finset.range h, g l = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          have hlh : l < h := Finset.mem_range.mp hl
          have hnot := hhmin l hlh
          have hnotx : ¬ x i < B (l + 1) := by
            intro hx
            exact hnot ⟨by omega, hx⟩
          simp [g, hnotx]
        have hsecond :
            ∑ l ∈ Finset.range (r - h), g (h + l) =
              ∑ l ∈ Finset.range (r - h), D (h + l) := by
          apply Finset.sum_congr rfl
          intro l hl
          have hl' : l < r - h := Finset.mem_range.mp hl
          have hltr : h + l < r := by omega
          have hBh : B (h + 1) ≤ B (h + l + 1) :=
            hBmono_le (by omega) (by omega)
          have hlt : x i < B (h + l + 1) := lt_of_lt_of_le hhspec.2 hBh
          have hg : g (h + l) = D (h + l) := by
            dsimp [g]
            rw [if_pos hlt]
          rw [hg]
        have htel := Finset.sum_range_sub'
          (fun j => (1 : ℝ) / (B (h + j) : ℝ)) (r - h)
        have hsecond_eq :
            ∑ l ∈ Finset.range (r - h), D (h + l) =
              (1 : ℝ) / (B h : ℝ) - 1 / (B r : ℝ) := by
          dsimp [D]
          have htel' :
              (∑ l ∈ Finset.range (r - h),
                ((1 : ℝ) / (B (h + l) : ℝ) -
                  1 / (B (h + l + 1) : ℝ))) =
                (1 : ℝ) / (B h : ℝ) - 1 / (B r : ℝ) := by
            calc
              (∑ l ∈ Finset.range (r - h),
                  ((1 : ℝ) / (B (h + l) : ℝ) -
                    1 / (B (h + l + 1) : ℝ)))
                  = ∑ l ∈ Finset.range (r - h),
                      ((1 : ℝ) / (B (h + l) : ℝ) -
                        1 / (B (h + (l + 1)) : ℝ)) := by
                    apply Finset.sum_congr rfl
                    intro l hl
                    have hsucc : h + l + 1 = h + (l + 1) := by omega
                    rw [hsucc]
              _ = (1 : ℝ) / (B (h + 0) : ℝ) - 1 / (B (h + (r - h)) : ℝ) := htel
              _ = (1 : ℝ) / (B h : ℝ) - 1 / (B r : ℝ) := by
                    have h0 : h + 0 = h := by omega
                    have hh : h + (r - h) = r := by omega
                    rw [h0, hh]
          exact htel' 
        rw [hsplit', hzero, zero_add, hsecond, hsecond_eq]
      rw [hsum_eq]
      have hBposR : (0 : ℝ) < (B h : ℝ) := by exact_mod_cast hBpos h (by omega)
      have hxge : (B h : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hBlower
      have hinv : (1 : ℝ) / (x i : ℝ) ≤ 1 / (B h : ℝ) :=
        one_div_le_one_div_of_le hBposR hxge
      have hrearr : (1 : ℝ) / (B r : ℝ) +
          ((1 : ℝ) / (B h : ℝ) - 1 / (B r : ℝ)) = 1 / (B h : ℝ) := by ring
      rw [hrearr]
      exact hinv
    · have hnohit : ∀ l < r, ¬ x i < B (l + 1) := by
        intro l hl hx
        exact hhit ⟨l, hl, hx⟩
      have hsumzero :
          ∑ l ∈ Finset.range r,
              (if x i < B (l + 1) then D l else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro l hl
        have hl' : l < r := Finset.mem_range.mp hl
        simp [hnohit l hl']
      have hBrle : B r ≤ x i := by
        cases r with
        | zero => exact hxlow i him
        | succ r' =>
            have hnot := hnohit r' (Nat.lt_succ_self r')
            exact Nat.le_of_not_gt hnot
      have hBposR : (0 : ℝ) < (B r : ℝ) := by
        exact_mod_cast hBpos r (le_refl r)
      have hxge : (B r : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hBrle
      have hinv : (1 : ℝ) / (x i : ℝ) ≤ 1 / (B r : ℝ) :=
        one_div_le_one_div_of_le hBposR hxge
      rw [hsumzero, add_zero]
      exact hinv

  have hrecip_bound :
      ∑ i ∈ Finset.range m, (1 : ℝ) / (x i : ℝ) ≤
        (m : ℝ) / (B r : ℝ) +
          ∑ l ∈ Finset.range r,
            ((s l : ℝ) + 1) * D l := by
    calc
      ∑ i ∈ Finset.range m, (1 : ℝ) / (x i : ℝ)
          ≤ ∑ i ∈ Finset.range m,
              ((1 : ℝ) / (B r : ℝ) +
                ∑ l ∈ Finset.range r,
                  (if x i < B (l + 1) then D l else 0)) := by
            exact Finset.sum_le_sum hpoint
      _ = (∑ i ∈ Finset.range m, (1 : ℝ) / (B r : ℝ)) +
            ∑ i ∈ Finset.range m,
              ∑ l ∈ Finset.range r,
                (if x i < B (l + 1) then D l else 0) := by
            rw [Finset.sum_add_distrib]
      _ = (m : ℝ) * ((1 : ℝ) / (B r : ℝ)) +
            ∑ l ∈ Finset.range r,
              ∑ i ∈ Finset.range m,
                (if x i < B (l + 1) then D l else 0) := by
            congr 1
            · simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            · rw [Finset.sum_comm]
      _ = (m : ℝ) / (B r : ℝ) +
            ∑ l ∈ Finset.range r, ((A l).card : ℝ) * D l := by
            congr 1
            · ring
            · apply Finset.sum_congr rfl
              intro l hl
              classical
              have hinner :
                  (∑ i ∈ Finset.range m,
                    (if x i < B (l + 1) then D l else 0)) =
                    ∑ i ∈ (Finset.range m).filter (fun i => x i < B (l + 1)), D l := by
                rw [Finset.sum_filter]
              rw [hinner]
              simp [A, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) / (B r : ℝ) +
            ∑ l ∈ Finset.range r, ((s l : ℝ) + 1) * D l := by
            apply add_le_add le_rfl
            apply Finset.sum_le_sum
            intro l hl
            have hl' : l < r := Finset.mem_range.mp hl
            have hc : ((A l).card : ℝ) ≤ (s l : ℝ) + 1 := by
              exact_mod_cast hcard l hl'
            exact mul_le_mul_of_nonneg_right hc (hDnonneg l hl')

  have hfinal :
      Real.log Gv <
        (m : ℝ) / (B r : ℝ) +
          ∑ l ∈ Finset.range r,
            ((s l : ℝ) + 1) * (1 / (B l : ℝ) - 1 / (B (l + 1) : ℝ)) := by
    exact lt_of_lt_of_le hlog_bound hrecip_bound

  rw [← hlogG_eq]
  exact hfinal
