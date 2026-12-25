import Mathlib

/-!
Parametric (Lagrangian) rounding lemma: from penalised minimum bounds on a
grid of penalties, obtain an integral choice with bounded penalty count and
cost close to the bound.
-/

namespace Conjectures.Bsd.UpperSsFlatsStampV3

open scoped Classical

noncomputable section

section Param

variable {ι O : Type} [Fintype ι] (opts : ι → Finset O) (hne : ∀ i, (opts i).Nonempty)
  (c : O → ℝ) (m : O → ℕ)

/-- Penalised minimum. -/
def pmin (y : ℝ) (i : ι) : ℝ := (opts i).inf' (hne i) (fun o => c o + y * (m o : ℝ))

theorem pmin_le (y : ℝ) (i : ι) (o : O) (ho : o ∈ opts i) :
    pmin opts hne c m y i ≤ c o + y * (m o : ℝ) :=
  Finset.inf'_le (fun o => c o + y * (m o : ℝ)) ho

theorem pmin_mono {y y' : ℝ} (h : y ≤ y') (i : ι) :
    pmin opts hne c m y i ≤ pmin opts hne c m y' i := by
  unfold pmin
  apply Finset.le_inf'
  intro o ho
  refine (Finset.inf'_le (fun o => c o + y * (m o : ℝ)) ho).trans ?_
  have : (0 : ℝ) ≤ m o := Nat.cast_nonneg _
  show c o + y * (m o : ℝ) ≤ c o + y' * (m o : ℝ)
  nlinarith

theorem pmin_exists (y : ℝ) (i : ι) : ∃ o ∈ opts i, pmin opts hne c m y i = c o + y * (m o : ℝ) :=
  Finset.exists_mem_eq_inf' (hne i) (fun o => c o + y * (m o : ℝ))

theorem param_route (K : ℕ) (hK : ∀ i, ∀ o ∈ opts i, m o ≤ K)
    (δ : ℝ) (hδ : 0 < δ) (J : ℕ) (Mk : ℕ) (z : ℝ)
    (hz : ∀ j ≤ J, ∑ i, pmin opts hne c m ((j : ℝ) * δ) i ≤ z + (Mk : ℝ) * ((j : ℝ) * δ))
    (htop : ∀ i, ∀ o ∈ opts i,
      c o + ((J : ℝ) * δ) * (m o : ℝ) = pmin opts hne c m ((J : ℝ) * δ) i → m o = 0) :
    ∃ σ : ι → O, (∀ i, σ i ∈ opts i) ∧ ∑ i, m (σ i) ≤ Mk ∧
      ∑ i, c (σ i) ≤ z + ((J : ℝ) * δ) * (K : ℝ) + (Fintype.card ι : ℝ) * (δ * (K : ℝ)) := by
  choose ch hch1 hch2 using fun (j : ℕ) (i : ι) => pmin_exists opts hne c m ((j : ℝ) * δ) i
  have hPJ : ∑ i, m (ch J i) ≤ Mk := by
    have : ∀ i, m (ch J i) = 0 := fun i => htop i _ (hch1 J i) (hch2 J i).symm
    simp [this]
  have hex : ∃ j, ∑ i, m (ch j i) ≤ Mk := ⟨J, hPJ⟩
  have hJ1 : Nat.find hex ≤ J := Nat.find_min' hex hPJ
  have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hnn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hJδ : (0 : ℝ) ≤ (J : ℝ) * δ := by positivity
  rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | hs
  · -- already fine at penalty zero
    refine ⟨ch 0, fun i => hch1 0 i, h0 ▸ Nat.find_spec hex, ?_⟩
    have h1 := hz 0 (Nat.zero_le _)
    have h2 : ∀ i, pmin opts hne c m ((0 : ℕ) * δ) i = c (ch 0 i) := by
      intro i; rw [hch2 0 i]; simp
    simp only [h2] at h1
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at h1
    have : (0 : ℝ) ≤ (J : ℝ) * δ * K + Fintype.card ι * (δ * K) := by positivity
    linarith
  · set j := Nat.pred (Nat.find hex) with hj
    have hPj1 : ∑ i, m (ch (j + 1) i) ≤ Mk := by
      have := Nat.find_spec hex; rw [hs] at this; exact this
    have hnPj : ¬ ∑ i, m (ch j i) ≤ Mk := Nat.find_min hex (by omega)
    have hj1J : j + 1 ≤ J := by omega
    let e := Fintype.equivFin ι
    let mix : ℕ → ι → O := fun t i => if (e i).val < t then ch j i else ch (j + 1) i
    have hQ0 : ∑ i, m (mix 0 i) ≤ Mk := by
      simpa [mix] using hPj1
    have hnQn : ¬ ∑ i, m (mix (Fintype.card ι) i) ≤ Mk := by
      have : ∀ i, mix (Fintype.card ι) i = ch j i := by
        intro i; simp [mix, (e i).isLt]
      simpa [this] using hnPj
    have hex2 : ∃ t, ¬ ∑ i, m (mix t i) ≤ Mk := ⟨_, hnQn⟩
    have ht1 : Nat.find hex2 ≠ 0 := by
      intro h; have := Nat.find_spec hex2; rw [h] at this; exact this hQ0
    have ht1n : Nat.find hex2 ≤ Fintype.card ι := Nat.find_min' hex2 hnQn
    set t0 := Nat.pred (Nat.find hex2) with ht0
    have hts : Nat.find hex2 = t0 + 1 := (Nat.succ_pred_eq_of_ne_zero ht1).symm
    have hQt0 : ∑ i, m (mix t0 i) ≤ Mk := by
      have := Nat.find_min hex2 (show t0 < Nat.find hex2 by omega)
      simpa using this
    have hnQt1 : ¬ ∑ i, m (mix (t0 + 1) i) ≤ Mk := by
      have := Nat.find_spec hex2; rw [hts] at this; exact this
    have ht0n : t0 < Fintype.card ι := by omega
    set istar := e.symm ⟨t0, ht0n⟩ with histar
    have hstep : ∀ i, m (mix (t0 + 1) i) ≤ m (mix t0 i) + (if i = istar then K else 0) := by
      intro i
      by_cases hi : i = istar
      · rw [if_pos hi]
        have : mix (t0 + 1) i = ch j i := by
          simp only [mix]; rw [if_pos]; rw [hi, histar]; simp
        rw [this]
        have := hK i _ (hch1 j i)
        omega
      · rw [if_neg hi, add_zero]
        have hne' : (e i).val ≠ t0 := by
          intro h; apply hi; rw [histar]; apply e.injective; simp [Fin.ext_iff, h]
        have : mix (t0 + 1) i = mix t0 i := by
          simp only [mix]
          by_cases hlt : (e i).val < t0
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
        rw [this]
    have hsum : ∑ i, m (mix (t0 + 1) i) ≤ ∑ i, m (mix t0 i) + K := by
      calc ∑ i, m (mix (t0 + 1) i) ≤ ∑ i, (m (mix t0 i) + (if i = istar then K else 0)) :=
            Finset.sum_le_sum fun i _ => hstep i
        _ = ∑ i, m (mix t0 i) + K := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    have hgap : Mk < ∑ i, m (mix t0 i) + K := by omega
    refine ⟨mix t0, fun i => ?_, hQt0, ?_⟩
    · simp only [mix]; split_ifs
      · exact hch1 j i
      · exact hch1 (j + 1) i
    · -- cost estimate
      set y' : ℝ := ((j + 1 : ℕ) : ℝ) * δ with hy'
      have hpt : ∀ i, c (mix t0 i) + y' * (m (mix t0 i) : ℝ) ≤
          pmin opts hne c m y' i + δ * K := by
        intro i
        simp only [mix]
        split_ifs
        · have h1 := hch2 j i
          have h2 : pmin opts hne c m ((j : ℝ) * δ) i ≤ pmin opts hne c m y' i :=
            pmin_mono opts hne c m (by rw [hy']; push_cast; nlinarith) i
          have h3 : (m (ch j i) : ℝ) ≤ K := by exact_mod_cast hK i _ (hch1 j i)
          have h4 : y' * (m (ch j i) : ℝ) = (j : ℝ) * δ * (m (ch j i) : ℝ) +
              δ * (m (ch j i) : ℝ) := by rw [hy']; push_cast; ring
          nlinarith
        · have h1 := hch2 (j + 1) i
          rw [← hy'] at h1
          have : (0 : ℝ) ≤ δ * K := by positivity
          linarith
      have hsumpt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsumpt
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsumpt
      have hzj := hz (j + 1) hj1J
      rw [← hy'] at hzj
      have hcast : ((∑ i, m (mix t0 i) : ℕ) : ℝ) = ∑ i, (m (mix t0 i) : ℝ) := by push_cast; rfl
      have hgapR : (Mk : ℝ) < ∑ i, (m (mix t0 i) : ℝ) + K := by
        rw [← hcast]; exact_mod_cast hgap
      have hQR : ∑ i, (m (mix t0 i) : ℝ) ≤ Mk := by
        rw [← hcast]; exact_mod_cast hQt0
      have hy'0 : 0 ≤ y' := by rw [hy']; positivity
      have hy'J : y' ≤ (J : ℝ) * δ := by
        rw [hy']
        have : ((j + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hj1J
        nlinarith
      have hprod : y' * ((Mk : ℝ) - ∑ i, (m (mix t0 i) : ℝ)) ≤ (J : ℝ) * δ * K := by
        have ha : (Mk : ℝ) - ∑ i, (m (mix t0 i) : ℝ) ≤ K := by linarith
        have hb : 0 ≤ (Mk : ℝ) - ∑ i, (m (mix t0 i) : ℝ) := by linarith
        calc y' * ((Mk : ℝ) - ∑ i, (m (mix t0 i) : ℝ)) ≤ y' * K :=
              mul_le_mul_of_nonneg_left ha hy'0
          _ ≤ (J : ℝ) * δ * K := mul_le_mul_of_nonneg_right hy'J hKnn
      nlinarith

end Param

end

end Conjectures.Bsd.UpperSsFlatsStampV3
