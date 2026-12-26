import Mathlib

theorem partLp1 : (∀ (d k0 : ℕ) (c η Cf : ℝ) (x : ℕ → ℝ),
      1 ≤ d → 1 < c → 0 < η → 0 < Cf →
      Cf ≤ x 0 →
      (∀ i, i + 1 < d → c * x i ≤ x (i + 1)) →
      2 * c * (∑ i ∈ Finset.range d, x i) + 2 * ((d + k0 : ℕ) : ℝ) ≤
        η * (∑ r ∈ Finset.range k0, x (d + r)) →
      (1 + 2 * c / η) * (Cf * ((c ^ d - 1) / (c - 1))) + 2 * ((d + k0 : ℕ) : ℝ) / η ≤
        ∑ i ∈ Finset.range (d + k0), x i) := by
  intro d k c η C x hd hc hη hC hx hstep htail
  have cp : 0 < c := by linarith
  have hi : ∀ i : ℕ, i < d → C * c^i ≤ x i := by
    intro i
    induction i with
    | zero => intro _; simpa using hx
    | succ i ih =>
      intro h
      rw [pow_succ, ← mul_assoc, mul_comm]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) cp.le).trans (hstep i h)
  have hs : C * ((c ^ d - 1) / (c - 1)) ≤ ∑ i ∈ Finset.range d, x i := by
    rw [← geom_sum_eq hc.ne' d, Finset.mul_sum]
    exact Finset.sum_le_sum fun i h => hi i (Finset.mem_range.mp h)
  rw [Finset.sum_range_add]
  calc
    _ ≤ (1 + 2*c/η) * (∑ i ∈ Finset.range d, x i) + 2 * ((d+k : ℕ) : ℝ) / η :=
      by gcongr
    _ = (∑ i ∈ Finset.range d, x i) +
        (2*c*(∑ i ∈ Finset.range d, x i) + 2*((d+k : ℕ) : ℝ)) / η := by ring
    _ ≤ _ := by
      have hh := (div_le_iff₀ hη).mpr (htail.trans_eq (mul_comm _ _))
      exact add_le_add le_rfl hh

theorem partLp2 : (∀ (k0 m0 : ℕ) (x : ℕ → ℝ) (Ilow Itop : Finset ℕ),
      (∀ i, 0 ≤ x i) →
      (∀ i j, i ≤ j → x i ≤ x j) →
      Itop.card = k0 →
      m0 ∈ Itop →
      (∀ b ∈ Itop, m0 ≤ b) →
      (∀ a ∈ Ilow, a < m0) →
      (∑ a ∈ Ilow, x a ≤ ∑ i ∈ Finset.range m0, x i) ∧
      (∑ r ∈ Finset.range k0, x (m0 + r) ≤ ∑ b ∈ Itop, x b)) := by
  intro k0 m0 x Ilow Itop hx hm hcard _hmem htop hlow
  constructor
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact Finset.mem_range.mpr (hlow a ha)
    · intro i _ _
      exact hx i
  · let e := Itop.orderEmbOfFin hcard
    have hidx : ∀ (r : ℕ) (hr : r < k0), m0 + r ≤ e ⟨r,hr⟩ := by
      intro r
      induction r with
      | zero =>
        intro hr
        exact htop _ (Itop.orderEmbOfFin_mem hcard ⟨0,hr⟩)
      | succ r ih =>
        intro hr
        have hs := ih (by omega)
        have gt : e ⟨r,by omega⟩ < e ⟨r+1,hr⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
        omega
    calc
      _ = ∑ i : Fin k0, x (m0 + i.val) := by
        rw [Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [dif_pos (Finset.mem_range.mp hi)]

      _ ≤ ∑ i : Fin k0, x (e i) := Finset.sum_le_sum (fun i _ => hm _ _ (hidx i.val i.isLt))
      _ = ∑ b ∈ Itop, x b := by
        have eim : Finset.univ.map e.toEmbedding = Itop := Itop.map_orderEmbOfFin_univ hcard
        exact (Finset.sum_map Finset.univ e.toEmbedding x).symm.trans (congrArg (fun F => ∑ b ∈ F, x b) eim)

theorem partLp3 : (let x : Fin 13 → ℝ := ![121, 12161/100, 12222/100, 12284/100, 12346/100, 12408/100, 12471/100, 27555/100, 27693/100, 46350/100, 46582/100, 46815/100, 47050/100]
      let c : ℝ := 1005 / 1000
      let η : ℝ := 725 / 1000
      (∀ i : Fin 12, c * x i.castSucc ≤ x i.succ) ∧
      (∀ m0 : Fin 7,
        2 * c * (∑ i : Fin (m0.1 + 1), x ⟨i.1, by omega⟩) + 26 ≤
          η * (∑ r : Fin 6, x ⟨m0.1 + 1 + r.1, by omega⟩)) ∧
      c * (∑ i : Fin 13, x i) < 3300) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Fin.castSucc, Fin.succ, Fin.reduceFinMk]
  · intro m
    fin_cases m <;> norm_num [Fin.sum_univ_succ, Fin.succ, Fin.reduceFinMk]
  · norm_num [Fin.sum_univ_succ, Fin.succ, Fin.reduceFinMk]

theorem partLp4 : (∀ (R J L ell : ℝ),
      1 ≤ R → 0 < J → J ≤ R → 0 < L → 1 < ell → R * ell ≤ L →
      ell ^ 6 / (128 * L ^ 6) ≤ R / (J + 1) ^ 7) := by
  intro R J L ell hR hJ hJR hL he h
  have hp : 0 < R := by linarith
  have he' : 0 < ell := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ ell ^ 6 * (2 * R) ^ 7 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 7) (by positivity)
    _ = R * (128 * (R * ell) ^ 6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 6) (by norm_num)) hp.le

theorem Conjectures.Goldbach.RoughS0NonuniformBandLpAndDualBoundCore : (by
  classical
  exact
    (∀ (d k0 : ℕ) (c η Cf : ℝ) (x : ℕ → ℝ),
      1 ≤ d → 1 < c → 0 < η → 0 < Cf →
      Cf ≤ x 0 →
      (∀ i, i + 1 < d → c * x i ≤ x (i + 1)) →
      2 * c * (∑ i ∈ Finset.range d, x i) + 2 * ((d + k0 : ℕ) : ℝ) ≤
        η * (∑ r ∈ Finset.range k0, x (d + r)) →
      (1 + 2 * c / η) * (Cf * ((c ^ d - 1) / (c - 1))) + 2 * ((d + k0 : ℕ) : ℝ) / η ≤
        ∑ i ∈ Finset.range (d + k0), x i) ∧
    (∀ (k0 m0 : ℕ) (x : ℕ → ℝ) (Ilow Itop : Finset ℕ),
      (∀ i, 0 ≤ x i) →
      (∀ i j, i ≤ j → x i ≤ x j) →
      Itop.card = k0 →
      m0 ∈ Itop →
      (∀ b ∈ Itop, m0 ≤ b) →
      (∀ a ∈ Ilow, a < m0) →
      (∑ a ∈ Ilow, x a ≤ ∑ i ∈ Finset.range m0, x i) ∧
      (∑ r ∈ Finset.range k0, x (m0 + r) ≤ ∑ b ∈ Itop, x b)) ∧
    (let x : Fin 13 → ℝ := ![121, 12161/100, 12222/100, 12284/100, 12346/100, 12408/100, 12471/100, 27555/100, 27693/100, 46350/100, 46582/100, 46815/100, 47050/100]
      let c : ℝ := 1005 / 1000
      let η : ℝ := 725 / 1000
      (∀ i : Fin 12, c * x i.castSucc ≤ x i.succ) ∧
      (∀ m0 : Fin 7,
        2 * c * (∑ i : Fin (m0.1 + 1), x ⟨i.1, by omega⟩) + 26 ≤
          η * (∑ r : Fin 6, x ⟨m0.1 + 1 + r.1, by omega⟩)) ∧
      c * (∑ i : Fin 13, x i) < 3300) ∧
    (∀ (R J L ell : ℝ),
      1 ≤ R → 0 < J → J ≤ R → 0 < L → 1 < ell → R * ell ≤ L →
      ell ^ 6 / (128 * L ^ 6) ≤ R / (J + 1) ^ 7)) := by
  exact ⟨partLp1, partLp2, partLp3, partLp4⟩
