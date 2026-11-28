import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ModEq

private theorem mass_pairs (w : ℕ → ℝ) (N q : ℕ) (hq : 0 < q) :
    (∑ r ∈ Finset.range q, (∑ i ∈ Finset.range N with i % q = r, w i)^2) =
      ∑ z ∈ ((Finset.range N) ×ˢ (Finset.range N)).filter
        (fun z => z.1 % q = z.2 % q), w z.1 * w z.2 := by
  let D := (Finset.range N) ×ˢ (Finset.range N)
  have hrow (r : ℕ) : (∑ i ∈ Finset.range N with i % q = r, w i)^2 =
      ∑ z ∈ D, if z.1 % q = r then
        (if z.2 % q = r then w z.1 * w z.2 else 0) else 0 := by
    rw [pow_two, Finset.sum_mul_sum]
    simp only [D, Finset.sum_product, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i % q = r <;> simp [h]
  simp_rw [hrow]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_ite_eq]
  simp [Nat.mod_lt z.1 hq, eq_comm (a := z.2 % q) (b := z.1 % q)]

private theorem mass_orient (w : ℕ → ℝ) (N q : ℕ) :
    (∑ z ∈ ((Finset.range N) ×ˢ (Finset.range N)).filter (fun z => z.1 % q = z.2 % q), w z.1 * w z.2)
      = (∑ i ∈ Finset.range N, w i ^ 2) + 2 * (∑ z ∈ ((Finset.range N) ×ˢ (Finset.range N)).filter (fun z => z.1 % q = z.2 % q ∧ z.1 < z.2), w z.1 * w z.2) := by
  let s := (Finset.range N) ×ˢ (Finset.range N)
  let f := fun z : ℕ × ℕ => w z.1 * w z.2
  let c := fun z : ℕ × ℕ => z.1 % q = z.2 % q
  let D := s.filter (fun z => z.1 = z.2)
  let U := s.filter (fun z => c z ∧ z.1 < z.2)
  let L := s.filter (fun z => c z ∧ z.2 < z.1)
  have hsplit : (∑ z ∈ s.filter c, f z) =
      (∑ z ∈ D, f z) + ((∑ z ∈ U, f z) + ∑ z ∈ L, f z) := by
    simp only [D, U, L, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ _
    rcases lt_trichotomy i j with h|h|h
    · simp [c, h, h.ne, h.not_gt]
    · subst j
      simp [c]
    · simp [c, h, h.ne', h.not_gt]
  have hdiag : (∑ z ∈ D, f z) = ∑ i ∈ Finset.range N, w i ^ 2 := by
    apply Finset.sum_nbij' Prod.fst (fun i => (i,i))
    · rintro ⟨i,j⟩ hij
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).1
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hi⟩,rfl⟩
    · rintro ⟨i,j⟩ hij
      simpa using (Finset.mem_filter.mp hij).2
    · intro i _; rfl
    · rintro ⟨i,j⟩ hij
      have h : i = j := (Finset.mem_filter.mp hij).2
      simp [f,h,pow_two]
  have hswap : (∑ z ∈ L, f z) = ∑ z ∈ U, f z := by
    apply Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
    · rintro ⟨i,j⟩
      simp [L,U,c,s,and_comm,eq_comm]
    · rintro ⟨i,j⟩ _; exact mul_comm _ _
  change (∑ z ∈ s.filter c, f z) = _ + 2 * (∑ z ∈ U, f z)
  rw [hsplit, hdiag, hswap, two_mul]

private theorem mass_lags (w : ℕ → ℝ) (N q : ℕ) (hq : 0 < q) :
    (∑ z ∈ ((Finset.range N) ×ˢ (Finset.range N)).filter
        (fun z => z.1 % q = z.2 % q ∧ z.1 < z.2), w z.1 * w z.2) =
    ∑ d ∈ Finset.Icc 1 ((N-1)/q), ∑ i ∈ Finset.range (N-q*d), w i * w (i+q*d) := by
  have recover {i j : ℕ} (hij : i < j) (hm : i % q = j % q) :
      q * ((j-i)/q) = j-i :=
    Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hij.le).mp hm)
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_nbij' (fun z : Σ _ : ℕ, ℕ => (z.2, z.2+q*z.1))
    (fun z : ℕ × ℕ => (⟨(z.2-z.1)/q,z.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,i⟩ hv
    rcases Finset.mem_sigma.mp hv with ⟨hD,hI⟩
    change d ∈ Finset.Icc 1 ((N-1)/q) at hD
    change i ∈ Finset.range (N-q*d) at hI
    have hd := (Finset.mem_Icc.mp hD).1
    have hi := Finset.mem_range.mp hI
    have hp : 0 < q*d := Nat.mul_pos hq hd
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show i < N by omega),
      Finset.mem_range.mpr (show i+q*d < N by omega)⟩,
      (Nat.add_mul_mod_self_left i q d).symm, (show i < i+q*d by omega)⟩
  · rintro ⟨i,j⟩ hv
    obtain ⟨hR, hmod, hj⟩ := Finset.mem_filter.mp hv
    have hjN : j < N := Finset.mem_range.mp (Finset.mem_product.mp hR).2
    change i % q = j % q at hmod
    change i < j at hj
    have he := recover hj hmod
    have hdpos : 0 < (j-i)/q := by
      by_contra h
      have hz : (j-i)/q = 0 := Nat.eq_zero_of_not_pos h
      rw [hz, Nat.mul_zero] at he
      omega
    apply Finset.mem_sigma.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hdpos, Nat.div_le_div_right (show j-i ≤ N-1 by omega)⟩,
      Finset.mem_range.mpr (show i < N-q*((j-i)/q) by rw [he]; omega)⟩
  · rintro ⟨d,i⟩ _
    dsimp
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left d hq]
  · rintro ⟨i,j⟩ hv
    obtain ⟨_, hmod, hj⟩ := Finset.mem_filter.mp hv
    change (i, i + q * ((j-i)/q)) = (i,j)
    rw [recover (show i < j from hj) hmod]
    congr 1
    omega
  · rintro ⟨d,i⟩ _
    rfl

theorem Conjectures.Cuts.Task99950cab5c8977334dbea5e5 : (have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.range x3, (∑ x5 ∈ Finset.range x2 with x5 % x3 = x4, x1 x5) ^ (2 : ℕ); have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) ((x3 - (1 : ℕ)) / x4), ∑ x6 ∈ Finset.range (x3 - x4 * x5), x2 x6 * x2 (x6 + x4 * x5); ∀ (x3 : ℕ → ℝ) (x4 x5 : ℕ), (0 : ℕ) < x5 → x1 x3 x4 x5 = ∑ x7 ∈ Finset.range x4, x3 x7 ^ (2 : ℕ) + (2 : ℝ) * x2 x3 x4 x5) := by
  intro _ _ w N q hq
  exact (mass_pairs w N q hq).trans ((mass_orient w N q).trans
    (congrArg (fun t : ℝ => (∑ i ∈ Finset.range N, w i ^ 2) + 2 * t) (mass_lags w N q hq)))
