import Mathlib
import Conjectures.EdgePublic.TothRemoteWindowsAverage.Limits
import Conjectures.EdgePublic.TothTimedInterchangeJoneWindow

/-! ## Uniform path tests, grid averaging and the entire window -/

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel
open scoped Classical
noncomputable section
namespace Remote

private lemma sum_choose_mul_pow (k : ℕ) (x : ℝ) :
    (∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * x ^ m) = (1 + x) ^ k := by
  rw [add_comm 1 x, add_pow x 1 k]
  apply Finset.sum_congr rfl
  intro m hm
  simp [mul_comm]

private lemma sum_pow_card_finset (K : ℕ) (x : ℝ) :
    (∑ v : Finset (Fin K), x ^ v.card) = (1 + x) ^ K := by
  have h := Finset.sum_powerset_apply_card (α := ℝ) (fun m : ℕ => x ^ m)
    (x := (Finset.univ : Finset (Fin K)))
  rw [Finset.powerset_univ] at h
  rw [h]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sum_choose_mul_pow K x

private lemma sum_card_mul_pow_finset (K : ℕ) (hK : 0 < K) (x : ℝ) :
    (∑ v : Finset (Fin K), (v.card : ℝ) * x ^ v.card)
      = (K : ℝ) * x * (1 + x) ^ (K - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  have h := Finset.sum_powerset_apply_card (α := ℝ) (fun m : ℕ => (m : ℝ) * x ^ m)
    (x := (Finset.univ : Finset (Fin (k + 1))))
  rw [Finset.powerset_univ] at h
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  rw [Finset.sum_range_succ']
  simp only [nsmul_eq_mul, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  have hcalc : (∑ m ∈ Finset.range (k + 1), ((k + 1).choose (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * x ^ (m + 1)))
      = (k + 1 : ℝ) * x * (1 + x) ^ k := by
    calc (∑ m ∈ Finset.range (k + 1), ((k + 1).choose (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * x ^ (m + 1)))
        = (∑ m ∈ Finset.range (k + 1), (k + 1 : ℝ) * (x * ((k.choose m : ℝ) * x ^ m))) := by
          apply Finset.sum_congr rfl
          intro m hm
          have hc := Nat.add_one_mul_choose_eq k m
          have hc' : ((k + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) = (k + 1 : ℝ) * (k.choose m : ℝ) := by
            have hcast : (((k + 1) * k.choose m : ℕ) : ℝ) = (((k + 1).choose (m + 1) * (m + 1) : ℕ) : ℝ) := by rw [hc]
            push_cast at hcast
            simpa [Nat.cast_add, Nat.cast_one] using hcast.symm
          rw [← mul_assoc, hc', pow_succ]
          ring
      _ = (k + 1 : ℝ) * x * (∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * x ^ m) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          ring
      _ = (k + 1 : ℝ) * x * (1 + x) ^ k := by
          rw [sum_choose_mul_pow k x]
  simpa [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hcalc

private lemma D_pos (d l : ℕ) (hd : 3 ≤ d) : 0 < D d l := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hV : 0 < V d l := Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel.V_pos d l
  unfold D
  exact mul_pos hdR (Nat.cast_pos.mpr hV)

private def poi (L : ℝ) (k : ℕ) : ℝ := Real.exp (-L) * L ^ k / ((k.factorial : ℕ) : ℝ)

private lemma poi_zero (L : ℝ) : poi L 0 = Real.exp (-L) := by
  simp [poi]

private lemma poi_one (L : ℝ) : poi L 1 = Real.exp (-L) * L := by
  simp [poi]

private lemma prod_exp_neg (d l : ℕ) (L : ℝ) :
    (∏ _u : E d l, Real.exp (-L)) = Real.exp (-(L * D d l)) := by
  rw [Finset.prod_const, Finset.card_univ,
    Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel.card_E d l,
    ← Real.exp_nat_mul]
  congr 1
  unfold D
  push_cast
  ring

namespace Data

lemma code_eq_zero_of_not_mem {d l : ℕ} {K : ℕ} (v : Finset (Fin K))
    (f : Fin v.card → E d l) (u : E d l) (j : Fin K) (hj : j ∉ v) :
    code v f u j = 0 := by
  unfold code
  have hfilter : (univ.filter (fun i : Fin v.card => v.orderEmbOfFin rfl i = j ∧ f i = u)) = ∅ := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact (hj (h.1 ▸ orderEmbOfFin_mem v rfl i)).elim
    · intro h
      exact (Finset.notMem_empty i h).elim
  rw [hfilter]
  simp

lemma code_eq_ite {d l : ℕ} {K : ℕ} (v : Finset (Fin K))
    (f : Fin v.card → E d l) (i0 : Fin v.card) (u : E d l) :
    code v f u (v.orderEmbOfFin rfl i0) = if f i0 = u then 1 else 0 := by
  unfold code
  have hset : (univ.filter (fun i : Fin v.card => v.orderEmbOfFin rfl i = v.orderEmbOfFin rfl i0 ∧ f i = u))
      = if f i0 = u then {i0} else ∅ := by
    by_cases hfu : f i0 = u
    · rw [ite_eq_left hfu]
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        exact (v.orderEmbOfFin rfl).injective h.1
      · intro h
        subst h
        simp [hfu]
    · rw [ite_eq_right hfu]
      ext i
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty]
      constructor
      · rintro ⟨hord, hfeq⟩
        apply hfu
        have hi : i = i0 := (v.orderEmbOfFin rfl).injective hord
        rw [hi] at hfeq
        exact hfeq
      · intro h
        exact h.elim
  rw [hset]
  by_cases hfu : f i0 = u
  · simp [hfu]
  · simp [hfu]

private lemma mem_iff_exists_code_ne_zero {d l : ℕ} {K : ℕ} (v : Finset (Fin K))
    (f : Fin v.card → E d l) (j : Fin K) :
    j ∈ v ↔ ∃ u : E d l, code v f u j ≠ 0 := by
  constructor
  · intro hj
    have hran : j ∈ Set.range (v.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    obtain ⟨i, hi⟩ := hran
    refine ⟨f i, ?_⟩
    rw [← hi, code_eq_ite v f i (f i)]
    simp
  · rintro ⟨u, hu⟩
    by_contra hj
    exact hu (code_eq_zero_of_not_mem v f u j hj)

theorem code_injective {d l : ℕ} {K : ℕ} {v v' : Finset (Fin K)}
    {f : Fin v.card → E d l} {f' : Fin v'.card → E d l}
    (h : code v f = code v' f') : v = v' := by
  apply Finset.ext
  intro j
  rw [mem_iff_exists_code_ne_zero v f j, mem_iff_exists_code_ne_zero v' f' j]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [h] at hu
    exact hu
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    intro hzero
    apply hu
    rw [← h]
    exact hzero

theorem code_right_injective {d l : ℕ} {K : ℕ} (v : Finset (Fin K))
    {f f' : Fin v.card → E d l} (h : code v f = code v f') : f = f' := by
  funext i
  have h1 : code v f (f i) (v.orderEmbOfFin rfl i) = 1 := by
    rw [code_eq_ite v f i (f i)]
    simp
  have h2 : code v f' (f i) (v.orderEmbOfFin rfl i) = 1 := by
    rw [← h]
    exact h1
  rw [code_eq_ite v f' i (f i)] at h2
  by_cases hfi : f' i = f i
  · exact hfi.symm
  · rw [ite_eq_right hfi] at h2
    simp at h2

private lemma slot_lower_mono {d l : ℕ} {K : ℕ} {s T : ℝ}
    (hd : 3 ≤ d) (hT : 0 < T) (hK : 0 < K) {a b : ℕ} (hab : a ≤ b) :
    s + ((a : ℝ) * T / (K : ℝ)) / D d l ≤ s + ((b : ℝ) * T / (K : ℝ)) / D d l := by
  have hD : 0 < D d l := D_pos d l hd
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have h1 : (a : ℝ) * T ≤ (b : ℝ) * T := mul_le_mul_of_nonneg_right habR hT.le
  have h2 : ((a : ℝ) * T / (K : ℝ)) / D d l ≤ ((b : ℝ) * T / (K : ℝ)) / D d l := by
    apply div_le_div_of_nonneg_right _ hD.le
    exact div_le_div_of_nonneg_right h1 hKposR.le
  linarith

private lemma slot_upper_le {d l : ℕ} {K : ℕ} {s T : ℝ}
    (hd : 3 ≤ d) (hT : 0 < T) (hK : 0 < K) (i : Fin K) :
    s + (((i.val + 1 : ℕ) : ℝ) * T / (K : ℝ)) / D d l ≤ s + T / D d l := by
  have hD : 0 < D d l := D_pos d l hd
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hmono := slot_lower_mono (d := d) (l := l) (s := s) (T := T) hd hT hK (a := i.val + 1) (b := K) (Nat.succ_le_of_lt i.isLt)
  have heq : s + (((K : ℕ) : ℝ) * T / (K : ℝ)) / D d l = s + T / D d l := by
    congr 1
    field_simp [hKposR.ne', hD.ne']
  linarith

lemma slot_volume {d l : ℕ} {K : ℕ} {s T : ℝ}
    (hd : 3 ≤ d) (hT : 0 < T) (i : Fin K) :
    (volume (slot (d := d) (l := l) s T i)).toReal = T / (K : ℝ) / D d l := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hD : 0 < D d l := D_pos d l hd
  have hlow := slot_lower_mono (d := d) (l := l) (s := s) (T := T) hd hT hK (a := i.val) (b := i.val + 1)
    (Nat.le_succ i.val)
  rw [← measureReal_def]
  rw [slot, Real.volume_real_Ioc_of_le hlow]
  push_cast
  field_simp [hKposR.ne', hD.ne']
  ring

theorem slot_subset_Ioc_s {d l : ℕ} {K : ℕ} {s T M : ℝ}
    (hd : 3 ≤ d) (_hs : 0 ≤ s) (hT : 0 < T) (hK : 0 < K)
    (hsT : s + T / D d l ≤ M) (i : Fin K) :
    slot (d := d) (l := l) s T i ⊆ Set.Ioc s M := by
  intro x hx
  have hD : 0 < D d l := D_pos d l hd
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [slot, Set.mem_Ioc] at hx
  have hlower : 0 ≤ ((i.val : ℝ) * T / (K : ℝ)) / D d l := by
    apply div_nonneg
    · apply div_nonneg
      · exact mul_nonneg (Nat.cast_nonneg _) hT.le
      · exact hKposR.le
    · exact hD.le
  have hupper := slot_upper_le (d := d) (l := l) (s := s) (T := T) hd hT hK i
  constructor
  · linarith [hx.1, hlower]
  · linarith [hx.2, hupper, hsT]

theorem slot_subset_Ioc_zero {d l : ℕ} {K : ℕ} {s T M : ℝ}
    (hd : 3 ≤ d) (hs : 0 ≤ s) (hT : 0 < T) (hK : 0 < K)
    (hsT : s + T / D d l ≤ M) (i : Fin K) :
    slot (d := d) (l := l) s T i ⊆ Set.Ioc 0 M := by
  intro x hx
  have hx' := slot_subset_Ioc_s (M := M) hd hs hT hK hsT i hx
  exact ⟨lt_of_le_of_lt hs hx'.1, hx'.2⟩

theorem slot_disjoint {d l : ℕ} {K : ℕ} {s T : ℝ}
    (hd : 3 ≤ d) (hT : 0 < T) (hK : 0 < K) {i j : Fin K} (hij : i ≠ j) :
    Disjoint (slot (d := d) (l := l) s T i) (slot (d := d) (l := l) s T j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [slot, Set.mem_Ioc] at hxi hxj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hupper := slot_lower_mono (d := d) (l := l) (s := s) (T := T) hd hT hK (a := i.val + 1) (b := j.val)
      (Nat.succ_le_of_lt hlt)
    linarith [hxi.2, hxj.1, hupper]
  · have hupper := slot_lower_mono (d := d) (l := l) (s := s) (T := T) hd hT hK (a := j.val + 1) (b := i.val)
      (Nat.succ_le_of_lt hgt)
    linarith [hxj.2, hxi.1, hupper]

end Data

theorem grid_weight_average {d l : ℕ} {W : Type} [MeasurableSpace W]
    (A : Data d l W) (ρ : Measure W) [IsProbabilityMeasure ρ] {M : ℝ}
    (hg : A.Good ρ M) (hd : 3 ≤ d) {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T)
    (hsT : s + T / D d l ≤ M) {K : ℕ} (hK : 0 < K) :
    ∃ p : Finset (Fin K) → ℝ,
      (∀ v, 0 ≤ p v) ∧
      (∀ v f, ρ.real {w | A.grid s T K w = Data.code v f} =
        p v / D d l ^ v.card) ∧
      (∑ v, p v) ≤ 1 ∧
      (∑ v, p v * (v.card : ℝ)) ≤ T := by
  classical
  let L : ℝ := T / (K : ℝ) / D d l
  let p : Finset (Fin K) → ℝ := fun v => Real.exp (-T) * (T / (K : ℝ)) ^ v.card
  have hD : 0 < D d l := D_pos d l hd
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKD : (K : ℝ) * (L * D d l) = T := by
    dsimp [L]
    field_simp [hKposR.ne', hD.ne']
  have hconstK : (∏ _j : Fin K, Real.exp (-(L * D d l))) = Real.exp (-T) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1
    rw [← hKD]
    ring
  have hselK : ∀ v : Finset (Fin K), (∏ j : Fin K, (if j ∈ v then L else 1)) = L ^ v.card := by
    intro v
    rw [Finset.prod_ite_mem]
    simp [Finset.prod_const]
  have hinner : ∀ (v : Finset (Fin K)) (f : Fin v.card → E d l) (j : Fin K),
      (∏ u : E d l, poi L (Data.code v f u j)) =
        Real.exp (-(L * D d l)) * (if j ∈ v then L else 1) := by
    intro v f j
    by_cases hj : j ∈ v
    · rw [ite_eq_left hj]
      have hran : j ∈ Set.range (v.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hj
      obtain ⟨i0, hi0⟩ := hran
      rw [← hi0]
      have hcode : ∀ u : E d l, Data.code v f u (v.orderEmbOfFin rfl i0) =
          if f i0 = u then 1 else 0 := by
        intro u
        exact Data.code_eq_ite v f i0 u
      simp_rw [hcode]
      have hfac : ∀ u : E d l, poi L (if f i0 = u then 1 else 0) =
          Real.exp (-L) * (if f i0 = u then L else 1) := by
        intro u
        by_cases h : f i0 = u
        · simp [poi, h]
        · simp [poi, h]
      simp_rw [hfac]
      rw [Finset.prod_mul_distrib]
      have hsel : (∏ u : E d l, (if f i0 = u then L else 1)) = L := by
        rw [Finset.prod_ite_eq]
        simp
      have hconst : (∏ u : E d l, Real.exp (-L)) = Real.exp (-(L * D d l)) :=
        prod_exp_neg d l L
      rw [hsel, hconst]
    · rw [ite_eq_right hj]
      have hzero : ∀ u : E d l, Data.code v f u j = 0 := fun u =>
        Data.code_eq_zero_of_not_mem v f u j hj
      simp_rw [hzero]
      simp only [poi, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      rw [prod_exp_neg d l L]
  have hprob : ∀ (v : Finset (Fin K)) (f : Fin v.card → E d l),
      ρ.real {w | A.grid s T K w = Data.code v f} = p v / D d l ^ v.card := by
    intro v f
    let n := Fintype.card (E d l × Fin K)
    let ee : (E d l × Fin K) ≃ Fin n := Fintype.equivFin (E d l × Fin K)
    let u : Fin n → E d l := fun i => (ee.symm i).1
    let B : Fin n → Set ℝ := fun i => Data.slot (d := d) (l := l) s T (ee.symm i).2
    let k : Fin n → ℕ := fun i => Data.code v f (ee.symm i).1 (ee.symm i).2
    have hmeas : ∀ i : Fin n, MeasurableSet (B i) ∧ B i ⊆ Set.Ioc 0 M := by
      intro i
      exact ⟨measurableSet_Ioc,
        Data.slot_subset_Ioc_zero (d := d) (l := l) (K := K) (s := s) (T := T) (M := M) hd hs hT hK hsT (ee.symm i).2⟩
    have hdisj : ∀ i j : Fin n, i ≠ j → u i = u j → Disjoint (B i) (B j) := by
      intro i j hij huv
      have hsecond : (ee.symm i).2 ≠ (ee.symm j).2 := by
        intro h2
        apply hij
        have hpair : ee.symm i = ee.symm j := by
          apply Prod.ext
          · exact huv
          · exact h2
        exact ee.symm.injective hpair
      exact Data.slot_disjoint (d := d) (l := l) (K := K) (s := s) (T := T) hd hT hK hsecond
    have hlaw := hg.law n u B k hmeas hdisj
    have hset : {w | ∀ i : Fin n, A.num w (u i) (B i) = k i} =
        {w | A.grid s T K w = Data.code v f} := by
      ext w
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        funext u0 j0
        have hi := h (ee (u0, j0))
        simpa [u, B, k, Data.grid] using hi
      · intro h i
        have hi := congrFun (congrFun h (ee.symm i).1) (ee.symm i).2
        simpa [Data.grid, u, B, k] using hi
    have hlaw' : ρ.real {w | A.grid s T K w = Data.code v f} =
        ∏ i : Fin n, (let vv := (volume (B i)).toReal;
          Real.exp (-vv) * vv ^ (k i) / ((k i).factorial : ℝ)) := by
      rw [measureReal_def, ← hset]
      exact hlaw
    have hterm : ∀ i : Fin n,
        (let vv := (volume (B i)).toReal;
          Real.exp (-vv) * vv ^ (k i) / ((k i).factorial : ℝ)) = poi L (k i) := by
      intro i
      dsimp only [B, k]
      rw [Data.slot_volume (d := d) (l := l) (K := K) (s := s) (T := T) hd hT (ee.symm i).2]
      rfl
    have hprod_eq : (∏ i : Fin n, (let vv := (volume (B i)).toReal;
        Real.exp (-vv) * vv ^ (k i) / ((k i).factorial : ℝ))) =
        ∏ x : E d l × Fin K, poi L (Data.code v f x.1 x.2) := by
      calc (∏ i : Fin n, (let vv := (volume (B i)).toReal;
            Real.exp (-vv) * vv ^ (k i) / ((k i).factorial : ℝ)))
          = ∏ i : Fin n, poi L (k i) := by
              apply Finset.prod_congr rfl
              intro i hi
              exact hterm i
        _ = ∏ i : Fin n, poi L (Data.code v f (ee.symm i).1 (ee.symm i).2) := by
              apply Finset.prod_congr rfl
              intro i hi
              rfl
        _ = ∏ x : E d l × Fin K, poi L (Data.code v f x.1 x.2) := by
              exact Fintype.prod_equiv ee.symm _ _ (fun i => rfl)
    have hprod_val : (∏ x : E d l × Fin K, poi L (Data.code v f x.1 x.2)) =
        Real.exp (-T) * L ^ v.card := by
      calc (∏ x : E d l × Fin K, poi L (Data.code v f x.1 x.2))
          = ∏ u : E d l, ∏ j : Fin K, poi L (Data.code v f u j) := by
              rw [Fintype.prod_prod_type]
        _ = ∏ j : Fin K, ∏ u : E d l, poi L (Data.code v f u j) := by
              rw [Finset.prod_comm]
        _ = ∏ j : Fin K, (Real.exp (-(L * D d l)) * (if j ∈ v then L else 1)) := by
              apply Finset.prod_congr rfl
              intro j hj
              exact hinner v f j
        _ = (∏ _j : Fin K, Real.exp (-(L * D d l))) *
              (∏ j : Fin K, (if j ∈ v then L else 1)) := by
              rw [Finset.prod_mul_distrib]
        _ = Real.exp (-T) * L ^ v.card := by
              rw [hconstK, hselK v]
    have hlaw_p : ρ.real {w | A.grid s T K w = Data.code v f} = Real.exp (-T) * L ^ v.card := by
      rw [hlaw', hprod_eq, hprod_val]
    rw [hlaw_p]
    dsimp [p]
    have hpow : L ^ v.card = (T / (K : ℝ)) ^ v.card / D d l ^ v.card := by
      dsimp [L]
      rw [div_pow]
    rw [hpow]
    ring
  refine ⟨p, ?_, hprob, ?_, ?_⟩
  · intro v
    dsimp [p]
    have hx : 0 ≤ T / (K : ℝ) := div_nonneg hT.le hKposR.le
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hx _)
  · have hsum_eq : (∑ v : Finset (Fin K), p v) = Real.exp (-T) * (1 + T / (K : ℝ)) ^ K := by
      dsimp [p]
      rw [← Finset.mul_sum]
      congr 1
      exact sum_pow_card_finset K (T / (K : ℝ))
    have hbase : 1 + T / (K : ℝ) ≤ Real.exp (T / (K : ℝ)) := by
      have h := Real.add_one_le_exp (T / (K : ℝ))
      linarith
    have hx_nonneg : 0 ≤ 1 + T / (K : ℝ) := by
      have hx : 0 ≤ T / (K : ℝ) := div_nonneg hT.le hKposR.le
      linarith
    have hpowle : (1 + T / (K : ℝ)) ^ K ≤ (Real.exp (T / (K : ℝ))) ^ K :=
      pow_le_pow_left₀ hx_nonneg hbase K
    have hexp : (Real.exp (T / (K : ℝ))) ^ K = Real.exp T := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hKposR.ne']
    calc (∑ v : Finset (Fin K), p v) = Real.exp (-T) * (1 + T / (K : ℝ)) ^ K := hsum_eq
      _ ≤ Real.exp (-T) * (Real.exp (T / (K : ℝ))) ^ K := by
            exact mul_le_mul_of_nonneg_left hpowle (Real.exp_pos _).le
      _ = Real.exp (-T) * Real.exp T := by rw [hexp]
      _ = 1 := by
            rw [← Real.exp_add]
            simp
  · have hmoment_eq : (∑ v : Finset (Fin K), p v * (v.card : ℝ)) =
        Real.exp (-T) * ((K : ℝ) * (T / (K : ℝ)) * (1 + T / (K : ℝ)) ^ (K - 1)) := by
      dsimp [p]
      calc (∑ v : Finset (Fin K), Real.exp (-T) * (T / (K : ℝ)) ^ v.card * (v.card : ℝ))
          = Real.exp (-T) * (∑ v : Finset (Fin K), (v.card : ℝ) * (T / (K : ℝ)) ^ v.card) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro v hv
              ring
        _ = Real.exp (-T) * ((K : ℝ) * (T / (K : ℝ)) * (1 + T / (K : ℝ)) ^ (K - 1)) := by
              rw [sum_card_mul_pow_finset K hK (T / (K : ℝ))]
    have hKx : (K : ℝ) * (T / (K : ℝ)) = T := by
      field_simp [hKposR.ne']
    have hx_pos : 0 ≤ T / (K : ℝ) := div_nonneg hT.le hKposR.le
    have hbase : 1 + T / (K : ℝ) ≤ Real.exp (T / (K : ℝ)) := by
      have h := Real.add_one_le_exp (T / (K : ℝ))
      linarith
    have hx_nonneg : 0 ≤ 1 + T / (K : ℝ) := by linarith
    have hsubx : ((K - 1 : ℕ) : ℝ) * (T / (K : ℝ)) ≤ T := by
      have hle : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast Nat.sub_le K 1
      calc ((K - 1 : ℕ) : ℝ) * (T / (K : ℝ)) ≤ (K : ℝ) * (T / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right hle hx_pos
        _ = T := hKx
    have h1 : (1 + T / (K : ℝ)) ^ (K - 1) ≤ Real.exp T := by
      calc (1 + T / (K : ℝ)) ^ (K - 1) ≤ (Real.exp (T / (K : ℝ))) ^ (K - 1) :=
            pow_le_pow_left₀ hx_nonneg hbase (K - 1)
        _ = Real.exp (((K - 1 : ℕ) : ℝ) * (T / (K : ℝ))) := by
              rw [Real.exp_nat_mul]
        _ ≤ Real.exp T := Real.exp_le_exp.mpr hsubx
    calc (∑ v : Finset (Fin K), p v * (v.card : ℝ))
        = Real.exp (-T) * ((K : ℝ) * (T / (K : ℝ)) * (1 + T / (K : ℝ)) ^ (K - 1)) := hmoment_eq
      _ = Real.exp (-T) * (T * (1 + T / (K : ℝ)) ^ (K - 1)) := by rw [hKx]
      _ = T * (Real.exp (-T) * (1 + T / (K : ℝ)) ^ (K - 1)) := by ring
      _ ≤ T * (Real.exp (-T) * Real.exp T) := by
            apply mul_le_mul_of_nonneg_left _ hT.le
            exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = T := by
            rw [← Real.exp_add]
            simp

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5
open scoped Classical
noncomputable section
namespace Remote

open Path765

variable {W : Type} {d l : ℕ} {A : Data d l W} {s T M : ℝ} {F : Test} {K : ℕ}

def mesh (A : Data d l W) (s T : ℝ) (F : Test) (K : ℕ) (w : W) :=
  ∑ v : Finset (Fin K), ∑ f : Fin v.card → E d l,
    if A.grid s T K w = Data.code v f then
      Data.see F (Data.marks T v) (Data.readWord f (A.perm s w)) else 0

lemma mesh_eq (w : W) {v : Finset (Fin K)} {f : Fin v.card → E d l}
    (h : A.grid s T K w = Data.code v f) (F : Test) :
    mesh A s T F K w = Data.see F (Data.marks T v) (Data.readWord f (A.perm s w)) := by
  unfold mesh
  rw [sum_eq_single_of_mem v (mem_univ _)]
  · rw [sum_eq_single_of_mem f (mem_univ _),ite_eq_left h]
    intro g _ hg
    exact ite_eq_right fun he => hg (Data.code_right_injective v (he.symm.trans h))
  intro u _ hu
  refine sum_eq_zero fun g _ => ite_eq_right fun he => hu (Data.code_injective (he.symm.trans h))

lemma mesh_bound (A : Data d l W) (s : ℝ) (hf : JL T F) (K : ℕ) (w : W) :
    |mesh A s T F K w| ≤ 1 := by
  by_cases h : ∃ (v : Finset (Fin K)) (f : Fin v.card → E d l), A.grid s T K w = Data.code v f
  · obtain ⟨_,_,he⟩ := h
    rw [mesh_eq _ he]
    exact hf.1 _
  push Not at h
  simp [mesh,h]

def MeshLimit (A : Data d l W) (s T : ℝ) (F : Test) : Prop :=
  ∀ w, Tendsto (fun K => mesh A s T F K w) atTop (𝓝 (A.obs s F w))

lemma mesh_limit (A : Data d l W) (s T : ℝ) (F : Test)
    (hr : ∀ w ε, 0 < ε → ∀ᶠ K in atTop, ∃ (v : Finset (Fin K)) (f : Fin v.card → E d l),
      A.grid s T K w = Data.code v f ∧
      |A.obs s F w - Data.see F (Data.marks T v) (Data.readWord f (A.perm s w))| ≤ ε) :
    MeshLimit A s T F := by
  intro w
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hr w _ (half_pos hε)] with K hK
  obtain ⟨v,f,hv,h⟩ := hK
  rw [Real.dist_eq,mesh_eq _ hv,abs_sub_comm]
  exact h.trans_lt (half_lt_self hε)

lemma mesh_meas {m : MeasurableSpace W}
    (hg : @Measurable W _ m _ (A.grid s T K))
    (hp : ∀ g : PermR d l → ℝ, @Measurable W ℝ m _ (fun w => g (A.perm s w))) :
    @Measurable W ℝ m _ (mesh A s T F K) := by
  let _ : MeasurableSpace W := m
  refine Finset.measurable_fun_sum _ (fun v _ => Finset.measurable_fun_sum _ (fun f _ => ?_))
  exact Measurable.ite (hg (measurableSet_singleton (Data.code v f)))
    (hp (fun σ => Data.see F (Data.marks T v) (Data.readWord f σ))) measurable_const

lemma see_actual (n : ℕ) (f : Fin n → E d l) (σ : PermR d l) (F : Test) (t : Fin n → ℝ) :
    Data.see F t (Data.readWord f σ) = Win490.useF F t (Data.readWord f σ) := by
  symm
  apply Win490.unclip
  intro x hx
  rw [Data.readWord,List.mem_ofFn] at hx
  obtain ⟨_,rfl⟩ := hx
  exact rank_state _

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5
open scoped Classical
noncomputable section
namespace Remote

open Path765

variable {W : Type} [mW : MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
  {d l : ℕ} {A : Data d l W} {s T M : ℝ} {F : Test} {K : ℕ} {H : W → ℝ}

def GridIndep (ρ : Measure W) (A : Data d l W) (s T : ℝ) (K : ℕ) : Prop :=
  ∀ h : W → ℝ, @Measurable W ℝ (A.hist s) _ h → ∀ G : (E d l → Fin K → ℕ) → ℝ,
   (∫ w, h w * G (A.grid s T K w) ∂ρ) = (∫ w, h w ∂ρ) * (∫ w, G (A.grid s T K w) ∂ρ)

lemma mesh_integral (br : Bridge ρ A M) (hf : JL T F) (hH : Weight (A.hist s) H)
    (hg : Measurable (A.grid s T K)) (hi : GridIndep ρ A s T K)
    (p : Finset (Fin K) → ℝ)
    (hp : ∀ v f, ρ.real {w | A.grid s T K w = Data.code v f} = p v / D d l ^ v.card) :
    (∫ w, H w * mesh A s T F K w ∂ρ) =
      ∑ v, p v * ∫ w, H w * actual d l (Win490.useF F (Data.marks T v)) v.card (A.perm s w) ∂ρ := by
  let Pay := fun (v : Finset (Fin K)) (f : Fin v.card → E d l) (σ : PermR d l) =>
    Data.see F (Data.marks T v) (Data.readWord f σ)
  let Part := fun (v : Finset (Fin K)) (f : Fin v.card → E d l) (w : W) =>
    H w * (if A.grid s T K w = Data.code v f then Pay v f (A.perm s w) else 0)
  have hint (v : Finset (Fin K)) (f : Fin v.card → E d l) : Integrable (Part v f) ρ := by
    apply hH.times (br.sub _)
    refine int_bd (Measurable.ite (hg (measurableSet_singleton (Data.code v f)))
      ((br.meas s (Pay v f)).mono (br.sub _) le_rfl) measurable_const) (c:=1) (fun w => ?_)
    split
    · exact hf.1 _
    · norm_num
  have part_eq (v : Finset (Fin K)) (f : Fin v.card → E d l) :
      (∫ w, Part v f w ∂ρ) = (∫ w, H w * Pay v f (A.perm s w) ∂ρ) * (p v / D d l ^ v.card) := by
    let c := Data.code v f
    let g := fun z : E d l → Fin K → ℕ => if z = c then (1:ℝ) else 0
    have hi₀ := hi (fun w => H w * Pay v f (A.perm s w)) (hH.1.mul (br.meas _ _)) g
    have e : (fun w => g (A.grid s T K w)) = {w | A.grid s T K w = c}.indicator (1:W → ℝ) := by
      funext w; simp [Set.indicator,g]
    have ei : (∫ w, g (A.grid s T K w) ∂ρ) = p v / D d l ^ v.card := by
      rw [e]
      exact (integral_indicator_one (μ:=ρ) (s:={w | A.grid s T K w = c})
        (hg (measurableSet_singleton c))).trans (hp v f)
    rw [ei] at hi₀
    refine Eq.trans (integral_congr_ae (ae_of_all ρ fun w => ?_)) hi₀
    by_cases hw : A.grid s T K w = Data.code v f <;> simp [g,c,Part,hw]
  have hsum (w) : H w * mesh A s T F K w = ∑ v, ∑ f, Part v f w := by
    simp only [mesh,Finset.mul_sum,Part,Pay]
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun v _ => integrable_finsetSum _ (fun f _ => hint v f))]
  refine sum_congr rfl fun v _ => ?_
  rw [integral_finsetSum _ (fun f _ => hint v f)]
  simp_rw [part_eq]
  rw [← Finset.sum_mul, ← integral_finsetSum _ (fun f _ =>
    hH.times (br.sub _) (br.int s (Pay v f))), ← integral_mul_const, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  have e : actual d l (Win490.useF F (Data.marks T v)) v.card (A.perm s w) =
      (∑ f, Pay v f (A.perm s w)) / D d l ^ v.card := by
    unfold Pay
    simp_rw [see_actual]
    rfl
  rw [e,← Finset.mul_sum]
  ring

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel
open scoped Classical
noncomputable section
namespace Remote

def rprojK (m n : ℕ) : ℝ := 1024 * ((m : ℝ) + 1) * (1 + 2 * (n : ℝ))
def rprojL (m n : ℕ) : ℝ := rprojK m n * (m : ℝ)
def rprojB (n : ℕ) : ℝ := 32 * (1 + 32 * (n : ℝ)) * (2 * (n : ℝ) + 1)

lemma rprojK_pos (m n : ℕ) (hm : 16 ≤ m) : 0 < rprojK m n := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  unfold rprojK
  positivity

lemma rprojL_pos (m n : ℕ) (hm : 16 ≤ m) : 0 < rprojL m n := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  exact mul_pos (rprojK_pos m n hm) hmpos

lemma rprojL_ge_one (m n : ℕ) (hm : 16 ≤ m) : (1 : ℝ) ≤ rprojL m n := by
  have hmR : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
  have hm11 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have h1n : (1 : ℝ) ≤ 1 + 2 * (n : ℝ) := by linarith
  have hA : (1 : ℝ) ≤ (m : ℝ) + 1 := hm11
  have hB : (1 : ℝ) ≤ (m : ℝ) := hm1
  have hC : (1 : ℝ) ≤ 1 + 2 * (n : ℝ) := h1n
  have hAB : (1 : ℝ) ≤ ((m : ℝ) + 1) * (m : ℝ) := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ ((m : ℝ) + 1) * (m : ℝ) := mul_le_mul hA hB (by norm_num) (by linarith)
  have hprod : (1 : ℝ) ≤ ((m : ℝ) + 1) * (m : ℝ) * (1 + 2 * (n : ℝ)) := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (((m : ℝ) + 1) * (m : ℝ)) * (1 + 2 * (n : ℝ)) :=
          mul_le_mul hAB hC (by norm_num) (by linarith)
  unfold rprojL rprojK
  nlinarith [hprod]

lemma rprojB_pos (n : ℕ) : 0 < rprojB n := by
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold rprojB
  positivity

private lemma measurable_preD (m : ℕ) (y : SeqR) :
    Measurable (fun v : SeqR => Path765.preD m v y) := by
  unfold Path765.preD
  refine measurable_sum (Finset.range m) (fun i hi => ?_)
  exact ((measurable_pi_apply i).sub measurable_const).abs

private lemma preD_nonneg (m : ℕ) (x y : SeqR) : 0 ≤ Path765.preD m x y := by
  unfold Path765.preD
  exact Finset.sum_nonneg (fun i hi => abs_nonneg _)

private lemma preD_self (m : ℕ) (x : SeqR) : Path765.preD m x x = 0 := by
  unfold Path765.preD
  simp

private lemma preD_symm (m : ℕ) (x y : SeqR) : Path765.preD m x y = Path765.preD m y x := by
  unfold Path765.preD
  apply Finset.sum_congr rfl
  intro i hi
  exact abs_sub_comm _ _

private lemma preD_triangle (m : ℕ) (x y z : SeqR) :
    Path765.preD m x z ≤ Path765.preD m x y + Path765.preD m y z := by
  unfold Path765.preD
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := abs_add_le (x i - y i) (y i - z i)
  have heq : (x i - y i) + (y i - z i) = x i - z i := by ring
  rw [heq] at h
  exact h

private def rprojSum (m : ℕ) (x : SeqR) : ℝ := ∑ i ∈ Finset.range m, x i
private def rprojDen (m : ℕ) (x : SeqR) : ℝ := max (rprojSum m x) (1 / 16)
private def rprojZ (m : ℕ) (x : SeqR) : SeqR :=
  fun i => if i < m then
    (if i = 0 then 1 - (rprojSum m x - x 0) / rprojDen m x else x i / rprojDen m x)
  else 0

private lemma rprojSum_nonneg (m : ℕ) {x : SeqR} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ rprojSum m x := by
  unfold rprojSum
  exact Finset.sum_nonneg (fun i hi => hx i)

private lemma rprojSum_le_one (m : ℕ) {x : SeqR} (hx : RefreshPath.State x) :
    rprojSum m x ≤ 1 := by
  unfold rprojSum
  exact RefreshPath.sum_bound hx.2.1 hx.2.2 (Finset.range m)

private lemma rprojDen_ge (m : ℕ) (x : SeqR) : (1 / 16 : ℝ) ≤ rprojDen m x := by
  unfold rprojDen
  exact le_max_right _ _

private lemma rprojDen_pos (m : ℕ) (x : SeqR) : 0 < rprojDen m x := by
  have h := rprojDen_ge m x
  linarith

private lemma rprojDen_le_one (m : ℕ) {x : SeqR} (hx : RefreshPath.State x) :
    rprojDen m x ≤ 1 := by
  unfold rprojDen
  exact max_le (rprojSum_le_one m hx) (by norm_num)

private lemma rprojSum_le_den (m : ℕ) (x : SeqR) : rprojSum m x ≤ rprojDen m x := by
  unfold rprojDen
  exact le_max_left _ _

private lemma rprojZ_nonneg (m : ℕ) {x : SeqR} (hx : RefreshPath.State x) :
    ∀ i, 0 ≤ rprojZ m x i := by
  intro i
  by_cases hi : i < m
  · by_cases h0 : i = 0
    · subst h0
      have hD : 0 < rprojDen m x := rprojDen_pos m x
      have hle : rprojSum m x - x 0 ≤ rprojDen m x := by
        have hsd := rprojSum_le_den m x
        have hx0 := hx.2.1 0
        linarith
      have hquot : (rprojSum m x - x 0) / rprojDen m x ≤ 1 := (div_le_one hD).mpr hle
      simp [rprojZ, hi]
      linarith
    · simp [rprojZ, hi, h0]
      exact div_nonneg (hx.2.1 i) (rprojDen_pos m x).le
  · simp [rprojZ, hi]

private lemma rprojZ_antitone (m : ℕ) {x : SeqR} (hx : RefreshPath.State x) :
    Antitone (rprojZ m x) := by
  intro i j hij
  by_cases hj : j < m
  · have hi : i < m := lt_of_le_of_lt hij hj
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0
        exact le_rfl
      · have hD : 0 < rprojDen m x := rprojDen_pos m x
        have hsd := rprojSum_le_den m x
        have hxjx0 : x j ≤ x 0 := hx.1 hij
        have hquot : (rprojSum m x - x 0) / rprojDen m x ≤ 1 - x j / rprojDen m x := by
          rw [div_le_iff₀ hD]
          have heq : (1 - x j / rprojDen m x) * rprojDen m x = rprojDen m x - x j := by
            field_simp [hD.ne']
          rw [heq]
          linarith
        simp [rprojZ, hi, hj, hj0]
        linarith
    · have hj0 : j ≠ 0 := by omega
      simp [rprojZ, hi, hj, hi0, hj0]
      exact div_le_div_of_nonneg_right (hx.1 hij) (rprojDen_pos m x).le
  · have hnot : ¬ j < m := hj
    have hzj : rprojZ m x j = 0 := by simp [rprojZ, hnot]
    rw [hzj]
    exact rprojZ_nonneg m hx i

private lemma rprojZ_sum (m : ℕ) (hm : 0 < m) (x : SeqR) :
    ∑ i ∈ Finset.range m, rprojZ m x i = 1 := by
  have hmem0 : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
  have hxsplit : x 0 + ∑ i ∈ (Finset.range m).erase 0, x i = rprojSum m x :=
    Finset.add_sum_erase (Finset.range m) x hmem0
  have hz0 : rprojZ m x 0 = 1 - (rprojSum m x - x 0) / rprojDen m x := by
    simp [rprojZ, hm]
  have hrest : ∑ i ∈ (Finset.range m).erase 0, rprojZ m x i =
      (rprojSum m x - x 0) / rprojDen m x := by
    have hterm : ∀ i ∈ (Finset.range m).erase 0, rprojZ m x i = x i / rprojDen m x := by
      intro i hi
      have him : i < m := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
      have hne : i ≠ 0 := Finset.ne_of_mem_erase hi
      simp [rprojZ, him, hne]
    calc ∑ i ∈ (Finset.range m).erase 0, rprojZ m x i
        = ∑ i ∈ (Finset.range m).erase 0, x i / rprojDen m x :=
            Finset.sum_congr rfl hterm
      _ = (∑ i ∈ (Finset.range m).erase 0, x i) / rprojDen m x :=
            (Finset.sum_div _ _ _).symm
      _ = (rprojSum m x - x 0) / rprojDen m x := by
            rw [← hxsplit]
            ring
  calc ∑ i ∈ Finset.range m, rprojZ m x i
      = rprojZ m x 0 + ∑ i ∈ (Finset.range m).erase 0, rprojZ m x i :=
          (Finset.add_sum_erase (Finset.range m) (rprojZ m x) hmem0).symm
    _ = (1 - (rprojSum m x - x 0) / rprojDen m x) + (rprojSum m x - x 0) / rprojDen m x :=
          by rw [hz0, hrest]
    _ = 1 := by ring

private lemma rprojZ_hasSum (m : ℕ) (hm : 0 < m) {x : SeqR} (hx : RefreshPath.State x) :
    HasSum (rprojZ m x) 1 := by
  have hnn : ∀ i, 0 ≤ rprojZ m x i := rprojZ_nonneg m hx
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn 1]
  refine tendsto_atTop_of_eventually_const (i₀ := m) ?_
  intro N hN
  rw [← rprojZ_sum m hm x]
  symm
  apply Finset.sum_subset (Finset.range_mono hN)
  intro i hiN him
  have hnot : ¬ i < m := by
    rw [Finset.mem_range, not_lt] at him
    exact not_lt.mpr him
  simp [rprojZ, hnot]

private lemma rprojZ_state (m : ℕ) (hm : 0 < m) {x : SeqR} (hx : RefreshPath.State x) :
    RefreshPath.State (rprojZ m x) :=
  ⟨rprojZ_antitone m hx, rprojZ_nonneg m hx, rprojZ_hasSum m hm hx⟩

private lemma rprojZ_van (m : ℕ) (x : SeqR) : Path765.van m (rprojZ m x) := by
  intro i hi
  have hnot : ¬ i < m := Nat.not_lt.mpr hi
  simp [rprojZ, hnot]

private lemma rprojZ_apply_lt (m : ℕ) (x : SeqR) {i : ℕ} (hi : i < m) :
    rprojZ m x i = x i / rprojDen m x +
      (if i = 0 then 1 - rprojSum m x / rprojDen m x else 0) := by
  by_cases h0 : i = 0
  · subst h0
    simp [rprojZ, hi]
    have hD : rprojDen m x ≠ 0 := (rprojDen_pos m x).ne'
    field_simp [hD]
    ring
  · simp [rprojZ, hi, h0]

private lemma rprojDen_abs_sub_le {m : ℕ} {x y : SeqR} :
    |rprojDen m x - rprojDen m y| ≤ Path765.preD m x y := by
  have hsumdiff : rprojSum m x - rprojSum m y =
      ∑ i ∈ Finset.range m, (x i - y i) := by
    unfold rprojSum
    rw [Finset.sum_sub_distrib]
  have hsumabs : |rprojSum m x - rprojSum m y| ≤ Path765.preD m x y := by
    rw [hsumdiff]
    unfold Path765.preD
    exact Finset.abs_sum_le_sum_abs _ _
  unfold rprojDen
  exact (abs_max_sub_max_le_abs (rprojSum m x) (rprojSum m y) (1 / 16)).trans hsumabs

private lemma invDen_le_sixteen (m : ℕ) (x : SeqR) :
    1 / rprojDen m x ≤ 16 := by
  have hD : (1 / 16 : ℝ) ≤ rprojDen m x := rprojDen_ge m x
  have hDpos : 0 < rprojDen m x := by linarith
  rw [div_le_iff₀ hDpos]
  linarith

private lemma invDen_abs_sub_le {m : ℕ} {x y : SeqR} :
    |1 / rprojDen m x - 1 / rprojDen m y| ≤ 256 * Path765.preD m x y := by
  have hDx : (1 / 16 : ℝ) ≤ rprojDen m x := rprojDen_ge m x
  have hDy : (1 / 16 : ℝ) ≤ rprojDen m y := rprojDen_ge m y
  have hDxpos : 0 < rprojDen m x := by linarith
  have hDypos : 0 < rprojDen m y := by linarith
  have hprod : (1 : ℝ) ≤ 256 * (rprojDen m x * rprojDen m y) := by
    nlinarith
  have hD0 : 0 ≤ Path765.preD m x y := preD_nonneg m x y
  have hDabs : |rprojDen m x - rprojDen m y| ≤ Path765.preD m x y :=
    rprojDen_abs_sub_le
  have h1 : |rprojDen m y - rprojDen m x| ≤ Path765.preD m x y := by
    rw [abs_sub_comm]
    exact hDabs
  have heq : 1 / rprojDen m x - 1 / rprojDen m y =
      (rprojDen m y - rprojDen m x) / (rprojDen m x * rprojDen m y) := by
    field_simp [hDxpos.ne', hDypos.ne']
  rw [heq, abs_div, abs_of_pos (mul_pos hDxpos hDypos)]
  rw [div_le_iff₀ (mul_pos hDxpos hDypos)]
  nlinarith [h1, hprod, hD0]

private lemma rprojSum_abs_sub_le {m : ℕ} {x y : SeqR} :
    |rprojSum m x - rprojSum m y| ≤ Path765.preD m x y := by
  have hsumdiff : rprojSum m x - rprojSum m y =
      ∑ i ∈ Finset.range m, (x i - y i) := by
    unfold rprojSum
    rw [Finset.sum_sub_distrib]
  rw [hsumdiff]
  unfold Path765.preD
  exact Finset.abs_sum_le_sum_abs _ _

private lemma div_diff_bound {m : ℕ} {x y : SeqR}
    (hx : RefreshPath.State x) (i : ℕ) :
    |x i / rprojDen m x - y i / rprojDen m y| ≤
      16 * |x i - y i| + 256 * Path765.preD m x y := by
  have hD0 : 0 ≤ Path765.preD m x y := preD_nonneg m x y
  have hinv := invDen_abs_sub_le (m := m) (x := x) (y := y)
  have hrec := invDen_le_sixteen m y
  have hDypos : 0 < rprojDen m y := rprojDen_pos m y
  have hterm : x i / rprojDen m x - y i / rprojDen m y =
      x i * (1 / rprojDen m x - 1 / rprojDen m y) + (x i - y i) / rprojDen m y := by
    field_simp [hDypos.ne']
    ring
  rw [hterm]
  have hadd := abs_add_le (x i * (1 / rprojDen m x - 1 / rprojDen m y))
    ((x i - y i) / rprojDen m y)
  have hxi : |x i| ≤ 1 := by
    rw [abs_of_nonneg (hx.2.1 i)]
    exact RefreshPath.unit (RefreshPath.state_mem hx) i
  have h1 : |x i * (1 / rprojDen m x - 1 / rprojDen m y)| ≤ 256 * Path765.preD m x y := by
    rw [abs_mul]
    calc |x i| * |1 / rprojDen m x - 1 / rprojDen m y|
        ≤ 1 * (256 * Path765.preD m x y) :=
            mul_le_mul hxi hinv (abs_nonneg _) (by norm_num)
      _ = 256 * Path765.preD m x y := by ring
  have h2 : |(x i - y i) / rprojDen m y| ≤ 16 * |x i - y i| := by
    rw [abs_div, abs_of_pos hDypos]
    calc |x i - y i| / rprojDen m y ≤ |x i - y i| * 16 := by
            rw [div_le_iff₀ hDypos]
            have habs := abs_nonneg (x i - y i)
            have h1 : (1 : ℝ) ≤ 16 * rprojDen m y := by
              have hge := rprojDen_ge m y
              linarith
            calc |x i - y i| = |x i - y i| * 1 := by ring
              _ ≤ |x i - y i| * (16 * rprojDen m y) :=
                  mul_le_mul_of_nonneg_left h1 habs
              _ = |x i - y i| * 16 * rprojDen m y := by ring
      _ = 16 * |x i - y i| := by ring
  have h := hadd.trans (add_le_add h1 h2)
  linarith

private lemma shift_zero_le {m : ℕ} {x y : SeqR}
    (hx : RefreshPath.State x) (hy : RefreshPath.State y) :
    |(1 - rprojSum m x / rprojDen m x) - (1 - rprojSum m y / rprojDen m y)| ≤
      272 * Path765.preD m x y := by
  have hD0 : 0 ≤ Path765.preD m x y := preD_nonneg m x y
  have hDxpos : 0 < rprojDen m x := rprojDen_pos m x
  have hDypos : 0 < rprojDen m y := rprojDen_pos m y
  have hsx : |rprojSum m x| ≤ 1 := by
    rw [abs_of_nonneg (rprojSum_nonneg m hx.2.1)]
    exact rprojSum_le_one m hx
  have hsy : |rprojSum m y| ≤ 1 := by
    rw [abs_of_nonneg (rprojSum_nonneg m hy.2.1)]
    exact rprojSum_le_one m hy
  have hdiff : |rprojSum m x - rprojSum m y| ≤ Path765.preD m x y :=
    rprojSum_abs_sub_le
  have hinv := invDen_abs_sub_le (m := m) (x := x) (y := y)
  have hrec := invDen_le_sixteen m y
  have hrecabs : |1 / rprojDen m y| ≤ 16 := by
    rw [abs_of_pos (one_div_pos.mpr hDypos)]
    exact hrec
  have hdecomp : rprojSum m x / rprojDen m x - rprojSum m y / rprojDen m y =
      rprojSum m x * (1 / rprojDen m x - 1 / rprojDen m y) +
        (rprojSum m x - rprojSum m y) * (1 / rprojDen m y) := by
    field_simp [hDxpos.ne', hDypos.ne']
    ring
  have hrew : (1 - rprojSum m x / rprojDen m x) - (1 - rprojSum m y / rprojDen m y) =
      -(rprojSum m x / rprojDen m x - rprojSum m y / rprojDen m y) := by ring
  rw [hrew, abs_neg, hdecomp]
  have hadd := abs_add_le (rprojSum m x * (1 / rprojDen m x - 1 / rprojDen m y))
    ((rprojSum m x - rprojSum m y) * (1 / rprojDen m y))
  have h1 : |rprojSum m x * (1 / rprojDen m x - 1 / rprojDen m y)| ≤
      256 * Path765.preD m x y := by
    rw [abs_mul]
    calc |rprojSum m x| * |1 / rprojDen m x - 1 / rprojDen m y|
        ≤ 1 * (256 * Path765.preD m x y) :=
            mul_le_mul hsx hinv (abs_nonneg _) (by norm_num)
      _ = 256 * Path765.preD m x y := by ring
  have h2 : |(rprojSum m x - rprojSum m y) * (1 / rprojDen m y)| ≤
      16 * Path765.preD m x y := by
    rw [abs_mul]
    calc |rprojSum m x - rprojSum m y| * |1 / rprojDen m y|
        ≤ Path765.preD m x y * 16 := mul_le_mul hdiff hrecabs (abs_nonneg _) hD0
      _ = 16 * Path765.preD m x y := by ring
  have h := hadd.trans (add_le_add h1 h2)
  linarith

private lemma rprojZ_point_le {m : ℕ} {x y : SeqR}
    (hx : RefreshPath.State x) (hy : RefreshPath.State y)
    (i : ℕ) (hi : i < m) :
    |rprojZ m x i - rprojZ m y i| ≤ 16 * |x i - y i| + 1024 * Path765.preD m x y := by
  have hD0 : 0 ≤ Path765.preD m x y := preD_nonneg m x y
  have hterm := div_diff_bound (m := m) (y := y) hx i
  rw [rprojZ_apply_lt m x hi, rprojZ_apply_lt m y hi]
  have hdecomp :
      (x i / rprojDen m x + (if i = 0 then 1 - rprojSum m x / rprojDen m x else 0)) -
        (y i / rprojDen m y + (if i = 0 then 1 - rprojSum m y / rprojDen m y else 0)) =
      (x i / rprojDen m x - y i / rprojDen m y) +
        ((if i = 0 then 1 - rprojSum m x / rprojDen m x else 0) -
          (if i = 0 then 1 - rprojSum m y / rprojDen m y else 0)) := by ring
  rw [hdecomp]
  have hadd := abs_add_le (x i / rprojDen m x - y i / rprojDen m y)
    ((if i = 0 then 1 - rprojSum m x / rprojDen m x else 0) -
      (if i = 0 then 1 - rprojSum m y / rprojDen m y else 0))
  by_cases h0 : i = 0
  · have hshift : |(if i = 0 then 1 - rprojSum m x / rprojDen m x else 0) -
        (if i = 0 then 1 - rprojSum m y / rprojDen m y else 0)| ≤
        272 * Path765.preD m x y := by
      simpa [h0] using shift_zero_le (m := m) hx hy
    have h := hadd.trans (add_le_add hterm hshift)
    have h256 : (256 : ℝ) * Path765.preD m x y ≤ 1024 * Path765.preD m x y :=
      by nlinarith
    have h272 : (272 : ℝ) * Path765.preD m x y ≤ 1024 * Path765.preD m x y :=
      by nlinarith
    nlinarith [h]
  · have hz : (if i = 0 then 1 - rprojSum m x / rprojDen m x else 0) -
        (if i = 0 then 1 - rprojSum m y / rprojDen m y else 0) = 0 := by
      simp [h0]
    rw [hz, add_zero]
    have h := hterm
    have h256 : (256 : ℝ) * Path765.preD m x y ≤ 1024 * Path765.preD m x y :=
      by nlinarith
    linarith [h, h256]

private lemma rprojZ_d1_le {m : ℕ} {x y : SeqR}
    (hx : RefreshPath.State x) (hy : RefreshPath.State y) :
    TothMixing.d1 (rprojZ m x) (rprojZ m y) ≤
      1024 * ((m : ℝ) + 1) * Path765.preD m x y := by
  have hD0 : 0 ≤ Path765.preD m x y := preD_nonneg m x y
  have hzero : ∀ i, i ∉ Finset.range m →
      |rprojZ m x i - rprojZ m y i| = 0 := by
    intro i hi
    have hmle : m ≤ i := by
      rw [Finset.mem_range, not_lt] at hi
      exact hi
    have hzx : rprojZ m x i = 0 := by
      simp [rprojZ, Nat.not_lt.mpr hmle]
    have hzy : rprojZ m y i = 0 := by
      simp [rprojZ, Nat.not_lt.mpr hmle]
    rw [hzx, hzy, sub_self, abs_zero]
  unfold TothMixing.d1
  rw [tsum_eq_sum (s := Finset.range m) hzero]
  have hsum : ∑ i ∈ Finset.range m, |rprojZ m x i - rprojZ m y i| ≤
      ∑ i ∈ Finset.range m, (16 * |x i - y i| + 1024 * Path765.preD m x y) := by
    apply Finset.sum_le_sum
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    exact rprojZ_point_le hx hy i him
  have hcalc : ∑ i ∈ Finset.range m, (16 * |x i - y i| + 1024 * Path765.preD m x y) =
      16 * Path765.preD m x y + (m : ℝ) * (1024 * Path765.preD m x y) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i ∈ Finset.range m, 16 * |x i - y i| = 16 * Path765.preD m x y := by
      unfold Path765.preD
      rw [Finset.mul_sum]
    have h2 : ∑ i ∈ Finset.range m, 1024 * Path765.preD m x y =
        (m : ℝ) * (1024 * Path765.preD m x y) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, h2]
  have h := hsum.trans (le_of_eq hcalc)
  have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith [h, hD0]

set_option maxHeartbeats 2000000 in
private lemma rproj_rp_error {d l : ℕ} {η p : ℝ} (hη0 : 1 / 8 ≤ η) (hη1 : η ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {G : List SeqR → ℝ} (hG : Path765.observable G)
    (n : ℕ) {m : ℕ} (hm : 16 ≤ m) (σ : PermR d l) :
    |Path765.ip η p G n [] (ranks d l σ) -
        Path765.rp η p G n [] (rprojZ m (ranks d l σ))| ≤
      rprojB n * (|η - rprojSum m (ranks d l σ)| + 1 / (m : ℝ)) := by
  have hm0 : 0 < m := by omega
  have hmRpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  let x : SeqR := ranks d l σ
  let s : ℝ := rprojSum m x
  have hx : RefreshPath.State x := Path765.rank_state σ
  have hz : RefreshPath.State (rprojZ m x) := rprojZ_state m hm0 hx
  have hvan : Path765.van m (rprojZ m x) := rprojZ_van m x
  have hη0' : (0 : ℝ) ≤ η := by linarith
  have hip : |Path765.ip η p G n [] x| ≤ 1 :=
    Path765.ip_bound hη0' hη1 hp0 hp1 hG n [] x hx
  have hrp : |Path765.rp η p G n [] (rprojZ m x)| ≤ 1 :=
    Path765.rp_bound hp0 hp1 hG n [] (rprojZ m x) hz
  by_cases hs : (1 / 16 : ℝ) ≤ s
  · have hD : rprojDen m x = s := by
      dsimp [s, rprojDen]
      exact max_eq_left hs
    have hs0 : 0 < s := by linarith
    have hsne : s ≠ 0 := hs0.ne'
    have hz_apply : ∀ i, i < m → rprojZ m x i = x i / s := by
      intro i hi
      rw [rprojZ_apply_lt m x hi, hD]
      by_cases h0 : i = 0
      · subst h0
        simp
        have hsdef : rprojSum m x = s := rfl
        rw [hsdef, div_self hsne]
        ring
      · simp [h0]
    have h1 : ∑ i ∈ Finset.range m, |x i - Path765.scl η (rprojZ m x) i| ≤ |η - s| := by
      have hterm : ∀ i ∈ Finset.range m,
          |x i - Path765.scl η (rprojZ m x) i| = (x i / s) * |s - η| := by
        intro i hi
        have him : i < m := Finset.mem_range.mp hi
        unfold Path765.scl
        rw [hz_apply i him]
        have hnon : 0 ≤ x i / s := div_nonneg (hx.2.1 i) hs0.le
        have hrew : x i - η * (x i / s) = (x i / s) * (s - η) := by
          field_simp [hsne]
        rw [hrew, abs_mul, abs_of_nonneg hnon, abs_sub_comm s η]
      calc ∑ i ∈ Finset.range m, |x i - Path765.scl η (rprojZ m x) i|
          = ∑ i ∈ Finset.range m, (x i / s) * |s - η| := Finset.sum_congr rfl hterm
        _ = (∑ i ∈ Finset.range m, x i / s) * |s - η| := by rw [Finset.sum_mul]
        _ = (∑ i ∈ Finset.range m, x i) / s * |s - η| := by rw [Finset.sum_div]
        _ ≤ |η - s| := by
              have hsum : ∑ i ∈ Finset.range m, x i = s := rfl
              rw [hsum, div_self hsne, one_mul, abs_sub_comm s η]
    have h2 : ∑ i ∈ Finset.range (2 * n),
        |x (m + i) - Path765.scl η (rprojZ m x) (m + i)| ≤
          ((2 * n : ℕ) : ℝ) * (1 / (m : ℝ)) := by
      have hterm : ∀ i ∈ Finset.range (2 * n),
          |x (m + i) - Path765.scl η (rprojZ m x) (m + i)| ≤ 1 / (m : ℝ) := by
        intro i hi
        have hmi : m ≤ m + i := Nat.le_add_right m i
        unfold Path765.scl
        rw [hvan (m + i) hmi, mul_zero, sub_zero, abs_of_nonneg (hx.2.1 (m + i))]
        exact Path765.tiny hm0 hx hmi
      calc ∑ i ∈ Finset.range (2 * n),
            |x (m + i) - Path765.scl η (rprojZ m x) (m + i)|
          ≤ ∑ _i ∈ Finset.range (2 * n), (1 / (m : ℝ)) := Finset.sum_le_sum hterm
        _ = ((2 * n : ℕ) : ℝ) * (1 / (m : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcalc : ((2 * n : ℕ) : ℝ) * (1 / (m : ℝ)) ≤ (2 * (n : ℝ) + 1) / (m : ℝ) := by
      push_cast
      rw [div_eq_mul_one_div (2 * (n : ℝ) + 1) (m : ℝ)]
      have hpos : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmRpos
      nlinarith
    have hDpre : Path765.preD (m + 2 * n) x (Path765.scl η (rprojZ m x)) ≤
        |η - s| + (2 * (n : ℝ) + 1) / (m : ℝ) := by
      unfold Path765.preD
      rw [Finset.sum_range_add]
      calc ∑ i ∈ Finset.range m, |x i - Path765.scl η (rprojZ m x) i| +
            ∑ i ∈ Finset.range (2 * n),
              |x (m + i) - Path765.scl η (rprojZ m x) (m + i)|
          ≤ |η - s| + ((2 * n : ℕ) : ℝ) * (1 / (m : ℝ)) := add_le_add h1 h2
        _ ≤ |η - s| + (2 * (n : ℝ) + 1) / (m : ℝ) := by linarith
    let E : ℝ := |η - s| + (2 * (n : ℝ) + 1) / (m : ℝ)
    have hEpos : 0 ≤ E := by
      dsimp [E]
      have h1' : 0 ≤ |η - s| := abs_nonneg _
      have h2' : 0 ≤ (2 * (n : ℝ) + 1) / (m : ℝ) := by
        apply div_nonneg
        · have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        · exact hmRpos.le
      linarith
    have hEge : 1 / (m : ℝ) ≤ E := by
      dsimp [E]
      have h1' : 0 ≤ |η - s| := abs_nonneg _
      have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hrew : (2 * (n : ℝ) + 1) / (m : ℝ) =
          (2 * (n : ℝ)) / (m : ℝ) + 1 / (m : ℝ) := by
        field_simp [hmRpos.ne']
      rw [hrew]
      have hnon : 0 ≤ (2 * (n : ℝ)) / (m : ℝ) := div_nonneg (by linarith) hmRpos.le
      linarith
    have hSeen : Path765.Seen (E + |η - η|) [] [] := by
      have hzero : |η - η| = 0 := by rw [sub_self, abs_zero]
      rw [hzero, add_zero]
      exact Path765.Seen.refl [] hEpos
    have hDpreE : Path765.preD (m + 2 * n) x (Path765.scl η (rprojZ m x)) ≤ E := hDpre
    have hir := Path765.ir_diff (k := m) hm0 (a := η) (p := p) (u := η) (q := p)
      (E := E) (m := m) hη0 hη1 hp0 hp1 hη0' hη1 hp0 hp1 hG hEge n le_rfl
      hx hz hvan hDpreE hSeen
    have hdiff : |Path765.ip η p G n [] x - Path765.rp η p G n [] (rprojZ m x)| ≤
        (1 + 32 * (n : ℝ)) * E := by
      calc |Path765.ip η p G n [] x - Path765.rp η p G n [] (rprojZ m x)|
          ≤ E + |η - η| + (n : ℝ) * (32 * E + 2 * |p - p|) := hir
        _ = (1 + 32 * (n : ℝ)) * E := by
              rw [sub_self, abs_zero, sub_self, abs_zero]
              ring
    have hBE : (1 + 32 * (n : ℝ)) * E ≤
        rprojB n * (|η - s| + 1 / (m : ℝ)) := by
      set Q : ℝ := |η - s| + 1 / (m : ℝ)
      have hQnon : 0 ≤ Q := by
        dsimp [Q]
        have hq1 : 0 ≤ |η - s| := abs_nonneg _
        have hq2 : 0 ≤ 1 / (m : ℝ) := (one_div_pos.mpr hmRpos).le
        linarith
      have hE_le : E ≤ (2 * (n : ℝ) + 1) * Q := by
        dsimp [E, Q]
        rw [mul_add]
        have hcoef : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by
          have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        have hfirst : |η - s| ≤ (2 * (n : ℝ) + 1) * |η - s| := by
          calc |η - s| = 1 * |η - s| := by ring
            _ ≤ (2 * (n : ℝ) + 1) * |η - s| :=
                mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        have hsecond : (2 * (n : ℝ) + 1) * (1 / (m : ℝ)) =
            (2 * (n : ℝ) + 1) / (m : ℝ) := by ring
        rw [← hsecond]
        linarith
      have hcoefnon : 0 ≤ 1 + 32 * (n : ℝ) := by
        have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have h1' : (1 + 32 * (n : ℝ)) * E ≤
          (1 + 32 * (n : ℝ)) * ((2 * (n : ℝ) + 1) * Q) :=
        mul_le_mul_of_nonneg_left hE_le hcoefnon
      have hQcoefnon : 0 ≤ (2 * (n : ℝ) + 1) * Q := by
        have hcoef : 0 ≤ 2 * (n : ℝ) + 1 := by
          have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        exact mul_nonneg hcoef hQnon
      have hPnon : 0 ≤ (1 + 32 * (n : ℝ)) * ((2 * (n : ℝ) + 1) * Q) :=
        mul_nonneg hcoefnon hQcoefnon
      have h2' : (1 + 32 * (n : ℝ)) * ((2 * (n : ℝ) + 1) * Q) ≤
          32 * ((1 + 32 * (n : ℝ)) * ((2 * (n : ℝ) + 1) * Q)) := by
        calc (1 + 32 * (n : ℝ)) * ((2 * (n : ℝ) + 1) * Q)
            = 1 * ((1 + 32 * (n : ℝ)) * ((2 * (n : ℝ) + 1) * Q)) := by ring
          _ ≤ 32 * ((1 + 32 * (n : ℝ)) * ((2 * (n : ℝ) + 1) * Q)) :=
              mul_le_mul_of_nonneg_right (by norm_num) hPnon
      have h3 : 32 * ((1 + 32 * (n : ℝ)) * ((2 * (n : ℝ) + 1) * Q)) =
          rprojB n * Q := by
        unfold rprojB
        ring
      calc (1 + 32 * (n : ℝ)) * E
          ≤ (1 + 32 * (n : ℝ)) * ((2 * (n : ℝ) + 1) * Q) := h1'
        _ ≤ 32 * ((1 + 32 * (n : ℝ)) * ((2 * (n : ℝ) + 1) * Q)) := h2'
        _ = rprojB n * Q := h3
    exact hdiff.trans hBE
  · have hslt : s < 1 / 16 := lt_of_not_ge hs
    have hηs : (1 / 16 : ℝ) ≤ |η - s| := by
      have hle : (1 / 16 : ℝ) ≤ η - s := by linarith
      exact hle.trans (le_abs_self (η - s))
    have hsmall : |Path765.ip η p G n [] x - Path765.rp η p G n [] (rprojZ m x)| ≤ 2 := by
      have h1' := (abs_le.mp hip).1
      have h2' := (abs_le.mp hip).2
      have h3' := (abs_le.mp hrp).1
      have h4' := (abs_le.mp hrp).2
      apply abs_le.mpr
      constructor <;> linarith
    have hBge : (32 : ℝ) ≤ rprojB n := by
      have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1' : (1 : ℝ) ≤ 1 + 32 * (n : ℝ) := by linarith
      have h2' : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith
      have hprod : (1 : ℝ) ≤ (1 + 32 * (n : ℝ)) * (2 * (n : ℝ) + 1) := by
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ (1 + 32 * (n : ℝ)) * (2 * (n : ℝ) + 1) :=
              mul_le_mul h1' h2' (by norm_num) (by linarith)
      unfold rprojB
      linarith
    have hsum16 : (1 / 16 : ℝ) ≤ |η - s| + 1 / (m : ℝ) := by
      have h1' : (0 : ℝ) ≤ 1 / (m : ℝ) := (one_div_pos.mpr hmRpos).le
      linarith
    have hBbound : (2 : ℝ) ≤ rprojB n * (|η - s| + 1 / (m : ℝ)) := by
      have h := mul_le_mul hBge hsum16 (by norm_num) (by linarith : (0 : ℝ) ≤ rprojB n)
      calc (2 : ℝ) = 32 * (1 / 16 : ℝ) := by norm_num
        _ ≤ rprojB n * (|η - s| + 1 / (m : ℝ)) := h
    exact hsmall.trans hBbound

set_option maxHeartbeats 2000000 in
theorem rproj {d : ℕ} (hd : 3 ≤ d) {η p : ℝ} (hη0 : 1 / 8 ≤ η) (hη1 : η ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {G : List SeqR → ℝ} (hG : Path765.observable G)
    (n : ℕ) {m : ℕ} (hm : 16 ≤ m) :
    ∀ l : ℕ, ∃ g : SeqR → ℝ, Measurable g ∧ SymRankBasics.bl g ∧
      ∀ σ : PermR d l, let x := ranks d l σ;
        |Path765.ip η p G n [] x - rprojL m n * g x| ≤
          rprojB n * (|η - ∑ i ∈ Finset.range m, x i| + 1 / (m : ℝ)) := by
  have _ : 3 ≤ d := hd
  intro l
  have : Nonempty (PermR d l) := ⟨Equiv.refl (X d l)⟩
  have hm0 : 0 < m := by omega
  have hmRpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  let F : PermR d l → ℝ := fun σ => Path765.rp η p G n [] (rprojZ m (ranks d l σ))
  have hKnonneg : (0 : ℝ) ≤ rprojK m n := (rprojK_pos m n hm).le
  have hFbound : ∀ σ : PermR d l, |F σ| ≤ 1 := by
    intro σ
    exact Path765.rp_bound hp0 hp1 hG n [] (rprojZ m (ranks d l σ))
      (rprojZ_state m hm0 (Path765.rank_state σ))
  have hLipF : ∀ σ τ : PermR d l,
      |F σ - F τ| ≤ rprojK m n * Path765.preD m (ranks d l σ) (ranks d l τ) := by
    intro σ τ
    have hzσ : RefreshPath.State (rprojZ m (ranks d l σ)) :=
      rprojZ_state m hm0 (Path765.rank_state σ)
    have hzτ : RefreshPath.State (rprojZ m (ranks d l τ)) :=
      rprojZ_state m hm0 (Path765.rank_state τ)
    have hη0nonneg : (0 : ℝ) ≤ η := by linarith
    have hlip := Path765.rp_lip (a := η) (p := p) hη0nonneg hη1 hp0 hp1 hG n []
      (rprojZ m (ranks d l σ)) (rprojZ m (ranks d l τ)) hzσ hzτ
    have hd1 := rprojZ_d1_le (m := m) (x := ranks d l σ) (y := ranks d l τ)
      (Path765.rank_state σ) (Path765.rank_state τ)
    have hmul : (1 + 2 * 1 * (n : ℝ)) *
        TothMixing.d1 (rprojZ m (ranks d l σ)) (rprojZ m (ranks d l τ)) ≤
        rprojK m n * Path765.preD m (ranks d l σ) (ranks d l τ) := by
      have hcoef : (0 : ℝ) ≤ 1 + 2 * 1 * (n : ℝ) := by positivity
      calc (1 + 2 * 1 * (n : ℝ)) *
            TothMixing.d1 (rprojZ m (ranks d l σ)) (rprojZ m (ranks d l τ))
          ≤ (1 + 2 * 1 * (n : ℝ)) *
              (1024 * ((m : ℝ) + 1) * Path765.preD m (ranks d l σ) (ranks d l τ)) :=
              mul_le_mul_of_nonneg_left hd1 hcoef
        _ = rprojK m n * Path765.preD m (ranks d l σ) (ranks d l τ) := by
              unfold rprojK
              ring
    dsimp [F]
    exact hlip.trans hmul
  let g0 : SeqR → ℝ := fun v =>
    ⨅ σ : PermR d l, (F σ + rprojK m n * Path765.preD m v (ranks d l σ))
  have hbdd : ∀ v : SeqR, BddBelow
      (Set.range (fun σ : PermR d l =>
        F σ + rprojK m n * Path765.preD m v (ranks d l σ))) := by
    intro v
    refine ⟨-1, ?_⟩
    rintro _ ⟨σ, rfl⟩
    have hF1 := (abs_le.mp (hFbound σ)).1
    have hpD := preD_nonneg m v (ranks d l σ)
    have hKm := mul_nonneg hKnonneg hpD
    linarith
  have hg0_le : ∀ (v : SeqR) (σ : PermR d l),
      g0 v ≤ F σ + rprojK m n * Path765.preD m v (ranks d l σ) := by
    intro v σ
    simpa [g0] using ciInf_le (f := fun τ : PermR d l =>
      F τ + rprojK m n * Path765.preD m v (ranks d l τ)) (hbdd v) σ
  have hg0_eq : ∀ σ : PermR d l, g0 (ranks d l σ) = F σ := by
    intro σ
    apply le_antisymm
    · simpa [preD_self] using hg0_le (ranks d l σ) σ
    · have hleInf : F σ ≤
          ⨅ τ : PermR d l,
            (F τ + rprojK m n * Path765.preD m (ranks d l σ) (ranks d l τ)) := by
        apply le_ciInf
        intro τ
        have hle := (abs_le.mp (hLipF σ τ)).2
        linarith
      simpa [g0] using hleInf
  have hg0_lip : ∀ u v : SeqR,
      |g0 u - g0 v| ≤ rprojK m n * Path765.preD m u v := by
    intro u v
    have h1 : g0 v - rprojK m n * Path765.preD m u v ≤ g0 u := by
      have hleInf : g0 v - rprojK m n * Path765.preD m u v ≤
          ⨅ σ : PermR d l,
            (F σ + rprojK m n * Path765.preD m u (ranks d l σ)) := by
        apply le_ciInf
        intro σ
        have hv := hg0_le v σ
        have htri := preD_triangle m v u (ranks d l σ)
        have hsym := preD_symm m v u
        have htriK := mul_le_mul_of_nonneg_left htri hKnonneg
        rw [mul_add, hsym] at htriK
        linarith
      simpa [g0] using hleInf
    have h2 : g0 u - rprojK m n * Path765.preD m u v ≤ g0 v := by
      have hleInf : g0 u - rprojK m n * Path765.preD m u v ≤
          ⨅ σ : PermR d l,
            (F σ + rprojK m n * Path765.preD m v (ranks d l σ)) := by
        apply le_ciInf
        intro σ
        have hu := hg0_le u σ
        have htri := preD_triangle m u v (ranks d l σ)
        have htriK := mul_le_mul_of_nonneg_left htri hKnonneg
        rw [mul_add] at htriK
        linarith
      simpa [g0] using hleInf
    apply abs_sub_le_iff.mpr
    constructor <;> linarith
  have hmeas_g0 : Measurable g0 := by
    have hterm : ∀ σ : PermR d l,
        Measurable (fun v : SeqR => F σ + rprojK m n * Path765.preD m v (ranks d l σ)) := by
      intro σ
      exact measurable_const.add
        (measurable_const.mul (measurable_preD m (ranks d l σ)))
    simpa [g0] using Measurable.iInf (f := fun (σ : PermR d l) (v : SeqR) =>
      F σ + rprojK m n * Path765.preD m v (ranks d l σ)) hterm
  let g1 : SeqR → ℝ := fun v => max (-1) (min (g0 v) 1)
  have hmeas_g1 : Measurable g1 := by
    have hmin : Measurable (fun v : SeqR => min (g0 v) 1) :=
      Measurable.min hmeas_g0 (measurable_const : Measurable (fun _ : SeqR => (1 : ℝ)))
    have hmax : Measurable (fun v : SeqR => max (-1) (min (g0 v) 1)) :=
      Measurable.max (measurable_const : Measurable (fun _ : SeqR => (-1 : ℝ))) hmin
    simpa [g1] using hmax
  have hg1_self : ∀ σ : PermR d l, g1 (ranks d l σ) = F σ := by
    intro σ
    have hb := abs_le.mp (hFbound σ)
    dsimp [g1]
    rw [hg0_eq σ, min_eq_left hb.2, max_eq_right hb.1]
  have hg1_bound : ∀ v : SeqR, |g1 v| ≤ 1 := by
    intro v
    apply abs_le.mpr
    constructor
    · dsimp [g1]
      exact le_max_left (-1) (min (g0 v) 1)
    · dsimp [g1]
      exact max_le (by norm_num) (min_le_right (g0 v) 1)
  have hg1_lip : ∀ u v : SeqR,
      |g1 u - g1 v| ≤ rprojK m n * Path765.preD m u v := by
    intro u v
    have hmin := abs_min_sub_min_le_max (g0 u) 1 (g0 v) 1
    have hmin' : |min (g0 u) 1 - min (g0 v) 1| ≤ |g0 u - g0 v| := by
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg (g0 u - g0 v))] at hmin
      exact hmin
    have hmax := abs_max_sub_max_le_abs (min (g0 u) 1) (min (g0 v) 1) (-1)
    have hstep := hmax.trans hmin'
    dsimp [g1]
    rw [max_comm (-1) (min (g0 u) 1), max_comm (-1) (min (g0 v) 1)]
    exact hstep.trans (hg0_lip u v)
  refine ⟨fun v => g1 v / rprojL m n, ?_, ?_, ?_⟩
  · exact hmeas_g1.div_const (rprojL m n)
  · constructor
    · intro v
      have hLpos : 0 < rprojL m n := rprojL_pos m n hm
      rw [abs_div, abs_of_pos hLpos, div_le_one hLpos]
      have hb := hg1_bound v
      have hL1 := rprojL_ge_one m n hm
      linarith
    · intro u v a h
      have ha : 0 ≤ a := (abs_nonneg (u 0 - v 0)).trans (h 0)
      have hpre : Path765.preD m u v ≤ (m : ℝ) * a := by
        unfold Path765.preD
        calc ∑ i ∈ Finset.range m, |u i - v i| ≤ ∑ _i ∈ Finset.range m, a :=
              Finset.sum_le_sum (fun i hi => h i)
          _ = (m : ℝ) * a := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hLpos : 0 < rprojL m n := rprojL_pos m n hm
      have hKpos : 0 < rprojK m n := rprojK_pos m n hm
      have hLdef : rprojL m n = rprojK m n * (m : ℝ) := rfl
      change |g1 u / rprojL m n - g1 v / rprojL m n| ≤ a
      calc |g1 u / rprojL m n - g1 v / rprojL m n|
          = |(g1 u - g1 v) / rprojL m n| := by rw [← sub_div]
        _ = |g1 u - g1 v| / rprojL m n := by rw [abs_div, abs_of_pos hLpos]
        _ ≤ (rprojK m n * Path765.preD m u v) / rprojL m n :=
              div_le_div_of_nonneg_right (hg1_lip u v) hLpos.le
        _ ≤ (rprojK m n * ((m : ℝ) * a)) / rprojL m n :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpre hKnonneg) hLpos.le
        _ = a := by
              rw [hLdef]
              have hKmne : rprojK m n * (m : ℝ) ≠ 0 :=
                (mul_pos hKpos hmRpos).ne'
              field_simp [hKmne]
  · intro σ
    dsimp only
    have hLpos : 0 < rprojL m n := rprojL_pos m n hm
    have hmul : rprojL m n * (g1 (ranks d l σ) / rprojL m n) = F σ := by
      rw [hg1_self σ]
      field_simp [hLpos.ne']
    rw [hmul]
    dsimp [F]
    simpa [rprojSum] using rproj_rp_error (d := d) (l := l) (η := η) (p := p)
      hη0 hη1 hp0 hp1 hG n hm σ

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5
open scoped Classical
noncomputable section
namespace Remote

open Path765

variable {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] {P : Θ → SeqR}
    {d : ℕ} {b M : ℝ} {s a : ℕ → ℝ} {A : ∀ l, Data d l W}

def WordBound (ρ : Measure W) {l : ℕ} (A : Data d l W) (s a : ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ H, ZeroTest ρ (A.hist a) H → ∀ G, observable G →
    |∫ w, H w * actual d l G n (A.perm s w) ∂ρ| ≤ δ

/-- First choose the mass cut; only then make the history gap large. The cut and
    the threshold are independent of the bounded path test and the history multiplier. -/
theorem word_bound {hd : 3 ≤ d} (br : ∀ l, Bridge ρ (A l) M) (st : Stick ν P)
    (hmix : Mixes d b M) (par : Params d hd M s) (hs : late b M s)
    (ha : ∀ l, 0 ≤ a l ∧ a l < s l)
    (hgap : Tendsto (fun l => D d l*(s l-a l)) atTop atTop)
    (n : ℕ) {ε : ℝ} (he : 0 < ε) : ∀ᶠ l in atTop, WordBound ρ (A l) (s l) (a l) n ε := by
  have hB := rprojB_pos n
  let γ := ε/4/rprojB n
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨m,hm,hdiv,htop⟩ := ((eventually_ge_atTop 16).and
    (((tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).eventually (gt_mem_nhds hγ)).and
      (st.top par hγ))).exists
  let L := rprojL m n
  have hL : 0 < L := rprojL_pos m n hm
  have hγeq : rprojB n * γ = ε/4 := mul_div_cancel₀ _ hB.ne'
  filter_upwards [htop,par.upper,actual_short par n _ (show 0 < ε/4 by positivity),
    hmix hs ha hgap (ε/4/L) (by positivity)] with l ht hM hstep hmix'
  intro H hH G hG
  obtain ⟨u,p,hu,hu',hp,hp',rfl,hq⟩ := hstep
  obtain ⟨g,_,hg,heq⟩ := rproj hd hu hu' hp hp' hG n hm l
  let u := eta_L d l (s l)
  let F := actual d l G n
  let I := fun σ => ip u p G n [] (ranks d l σ)
  let Fg := fun σ => g (ranks d l σ)
  let av (f : PermR d l → ℝ) := ∫ w, H w * f ((A l).perm (s l) w) ∂ρ
  have h0 := (ha l).1.trans (ha l).2.le
  have v1 : |av F - av I| ≤ ε/4 := by
    have h := (br l).shift h0 hM hH.1 F I 1
    simp only [one_mul] at h
    exact h.trans (hq G hG)
  have v2 : |av I - L * av Fg| ≤ ε/4 + ε/4 := by
    refine ((br l).shift h0 hM hH.1 I Fg L).trans ?_
    let B := fun σ => deficit m u (ranks d l σ)
    refine (avg_mono _ _ _ h0 _ (fun σ => rprojB n * (B σ + 1/(m:ℝ))) heq).trans ?_
    rw [avg_mul_const,avg_add,avg_const,mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_left ht hB.le).trans_eq hγeq)
      ((mul_le_mul_of_nonneg_left hdiv.le hB.le).trans_eq hγeq)
  have v3 : |L * av Fg| ≤ ε/4 := by
    have h := (br l).zero_error (ha l).1 (ha l).2 hM hH g (avg d l (s l) Fg)
    have hi : |av Fg| ≤ ε/4/L := le_of_sq_le_sq (h.trans (hmix' g hg)) (by positivity)
    rw [abs_mul,abs_of_pos hL]
    exact (mul_le_mul_of_nonneg_left hi hL.le).trans_eq (mul_div_cancel₀ _ hL.ne')
  change |av F| ≤ ε
  have q := abs_sub_le (av F) (av I) (L*av Fg)
  have q' := abs_sub_le (av F) (L*av Fg) 0
  rw [sub_zero, sub_zero] at q'
  linarith only [q,q',v1,v2,v3]

theorem linear_word_bound {hd : 3 ≤ d} (br : ∀ l, Bridge ρ (A l) M) (st : Stick ν P)
    (hmix : Mixes d b M) (par : Params d hd M s) (hs : late b M s)
    (ha : ∀ l, 0 ≤ a l ∧ a l < s l)
    (hgap : Tendsto (fun l => D d l*(s l-a l)) atTop atTop)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ l in atTop, ∀ n, WordBound ρ (A l) (s l) (a l) n (ε+ε*n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  have hn : ∀ᶠ l in atTop, ∀ n ∈ range N, WordBound ρ (A l) (s l) (a l) n ε :=
    (eventually_all_finite (range N).finite_toSet).mpr fun n _ => word_bound br st hmix par hs ha hgap n he
  filter_upwards [hn] with l hl n H hH G hG
  by_cases h : n < N
  · exact (hl n (mem_range.mpr h) H hH G hG).trans (le_add_of_nonneg_right (by positivity))
  have hlarge : 1 < (n:ℝ) * ε := (div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast le_of_not_gt h))
  refine (bd_int (c:=1) (ae_of_all ρ fun w => ?_)).trans (by linarith)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hH.1.2 w)).trans (actual_bound hd _ hG n _)

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5
open scoped Classical
noncomputable section
namespace Remote

open Path765

variable {W : Type} [mW : MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
  {d l : ℕ} {A : Data d l W} {a s T M ε : ℝ} {F : Test} {K : ℕ} {H : W → ℝ}

omit [IsProbabilityMeasure ρ] in
lemma grid_meas (hg : A.Good ρ M) (s T : ℝ) (K : ℕ) : Measurable (A.grid s T K) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => hg.meas _ _ measurableSet_Ioc

lemma mesh_cost (hd : 3 ≤ d) (br : Bridge ρ A M) (hg : A.Good ρ M)
    (hs : 0 ≤ s) (hT : 0 < T) (hsT : s + T / D d l ≤ M) (hK : 0 < K)
    (hf : JL T F) (hi : GridIndep ρ A s T K) (hH : ZeroTest ρ (A.hist a) H)
    (hsub : A.hist a ≤ A.hist s) (he : 0 < ε)
    (hw : ∀ n, WordBound ρ A s a n (ε + ε*n)) :
    |∫ w, H w * mesh A s T F K w ∂ρ| ≤ ε * (1+T) := by
  obtain ⟨p,hp,heq,hsum,hmom⟩ := grid_weight_average A ρ hg hd hs hT hsT hK
  have hH' : Weight (A.hist s) H := ⟨hH.1.1.mono hsub le_rfl,hH.1.2⟩
  rw [mesh_integral br hf hH' (grid_meas hg _ _ K) hi p heq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v : Finset (Fin K), (ε * p v + ε * (p v * v.card)) := by
      refine sum_le_sum fun v _ => ?_
      rw [abs_mul, abs_of_nonneg (hp v)]
      exact (mul_le_mul_of_nonneg_left (hw _ H hH _ (Win490.thObs hf _)) (hp v)).trans_eq (by ring)
    _ ≤ ε * (1 + T) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add hsum hmom) he.le

lemma mesh_lim_int (br : Bridge ρ A M) (hg : A.Good ρ M) (hf : JL T F)
    (hH : Weight (A.hist a) H) (hlim : MeshLimit A s T F) :
    Tendsto (fun K => ∫ w, H w * mesh A s T F K w ∂ρ) atTop (𝓝 (∫ w, H w * A.obs s F w ∂ρ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
  · exact fun K => ((hH.1.mono (br.sub _) le_rfl).mul (mesh_meas (grid_meas hg s T K)
      (fun g => (br.meas s g).mono (br.sub _) le_rfl))).aestronglyMeasurable
  · intro K
    refine ae_of_all ρ fun w => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hH.2 _)).trans (mesh_bound A s hf K w)
  · exact ae_of_all ρ fun w => (hlim w).const_mul (H w)

structure Timed (ρ : Measure W) (A : Data d l W) (M : ℝ) : Prop extends Bridge ρ A M where
  good : A.Good ρ M
  mono : Monotone A.hist
  joint : Measurable (fun z : ℝ × W => A.now z.1 z.2)
  seeMeas : ∀ (s T : ℝ) (F : Test), 0 < T → JL T F →
    @Measurable W ℝ (A.hist (s+T/D d l)) _ (A.obs s F)
  meshes : ∀ s T F, 0 < T → JL T F → MeshLimit A s T F
  indep : ∀ s T K, 0 ≤ s → 0 < T → 0 < K → s+T/D d l ≤ M → GridIndep ρ A s T K

theorem window_limit {hd : 3 ≤ d} {s a : ℕ → ℝ} {b : ℝ} {A : ∀ l, Data d l W}
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] {P : Θ → SeqR}
    (ht : ∀ l, Timed ρ (A l) M) (st : Stick ν P) (hmix : Mixes d b M)
    (par : Params d hd M s) (hs : late b M s) (ha : ∀ l, 0 ≤ a l ∧ a l < s l)
    (hgap : Tendsto (fun l => D d l*(s l-a l)) atTop atTop)
    (T : ℝ) (hT : 0 < T) (F : Test) (hF : JL T F) :
    Tendsto (fun l => ∫ w, |condExp ((A l).hist (a l)) ρ (fun z => (A l).obs (s l) F z -
      ∫ y, (A l).obs (s l) F y ∂ρ) w| ∂ρ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε/4/(1+T)
  have hδ : 0 < δ := by unfold δ; positivity
  have hw := linear_word_bound (fun l => (ht l).toBridge) st hmix par hs ha hgap hδ
  obtain ⟨β,_,hM,hβ⟩ := hs
  have hcap := hβ.add ((rate_inf hd).const_div_atTop T)
  rw [add_zero] at hcap
  filter_upwards [hw,hcap.eventually (gt_mem_nhds hM)] with l hl hm
  have hi : Integrable ((A l).obs (s l) F) ρ :=
    int_bd (((ht l).seeMeas _ _ _ hT hF).mono ((ht l).sub _) le_rfl) (fun _ => hF.1 _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine lt_of_le_of_lt (centered_ce (ε:=δ * (1+T)) ((ht l).sub (a l)) hi ?_) ?_
  · intro H hH
    have lim := mesh_lim_int (ht l).toBridge (ht l).good hF hH.1 ((ht l).meshes (s l) T F hT hF)
    refine le_of_tendsto lim.abs ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have h0 := (ha l).1.trans (ha l).2.le
    exact mesh_cost hd (ht l).toBridge (ht l).good h0 hT hm.le hK hF
      ((ht l).indep _ _ K h0 hT hK hm.le) hH ((ht l).mono (ha l).2.le) hδ hl
  · rw [show δ*(1+T) = ε/4 from div_mul_cancel₀ _ (by positivity : (1:ℝ)+T ≠ 0)]
    linarith

end Remote
end
end
