import Conjectures.CenterManuscripts.GoelMatrixDecision.K07Offset

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Size Recurrence Polynomial

structure Expansion (τ : GrowthScale) (t : ℕ) where
  s : ℕ
  β : Fin s → ℂ
  Q : Fin s → ℂ[X]
  card : s + 1 ≤ τ.dim t
  ne : ∀ j, β j ≠ 0
  nd : IsNondegenerate β
  deg : ∀ j, (Q j).natDegree < τ.dim t
  base : ∀ j, β j ∈ smallPolyRoots (τ t) ∅
  coeff : ∀ j i, (Q j).coeff i ∈ smallPolyRoots (τ t) ∅

variable {τ : GrowthScale} {t n m M p q N k : ℕ} {r l : ℤ} {α : ℂ}

noncomputable def Expansion.seq (F : Expansion τ t) := expPolySum F.β F.Q

theorem Expansion.at_small (F : Expansion τ t) (hm : m ≤ M) (j : Fin F.s) :
    (F.Q j).eval (m : ℂ) ∈ smallPolyRoots (τ (t + 35)) (integersUpTo M) := by
  have mem : (m : ℂ) ∈ integersUpTo M := ⟨(m : ℤ), by simpa, by simp⟩
  rw [eval_eq_sum_range' (F.deg j)]
  refine sum_mem_smallPolyRoots (s := t+24) (by rw [card_range]; exact τ.dim_mono le_self_add)
    fun i hi ↦ ?_
  refine mul_mem_smallPolyRoots (s := t+14)
    (smallPolyRoots_mono (τ.mono le_self_add) (Set.empty_subset _) (F.coeff j i)) ?_
  exact pow_mem_smallPolyRoots (s := t+4) (mem_smallPolyRoots_of_mem mem)
    (GrowthScale.le_size_of_le_dim (Finset.mem_range.1 hi).le le_self_add)

theorem Expansion.separate (F : Expansion τ t) (hmM : m ≤ M)
    (hα : α ∈ smallPolyRoots (τ t) ∅) (ne : α ≠ 0) (inf : ¬IsOfFinOrder α)
    (hp : p ≠ 0) (hn : (n : ℤ) = (k : ℤ) * p + r)
    (hm : (m : ℤ) = (k : ℤ) * q + l)
    (hr : r.natAbs ≤ N) (hl : l.natAbs ≤ N) (hM : Nat.log 2 M ≤ N)
    (large : slopeCost τ (t+35) * (N + 1) ≤ k)
    (eq : α ^ n = F.seq m) :
    q ≠ 0 ∧ ∃ j, IsOfFinOrder (F.β j ^ q / α ^ p) ∧
      α ^ n = (F.Q j).eval (m : ℂ) * F.β j ^ m := by
  exact single_term (GrowthScale.le_dim_of_level_le F.card le_self_add)
    (F.at_small hmM) (fun i ↦ mem_smallPolyRoots_of_le (F.base i) le_self_add)
    F.ne F.nd (mem_smallPolyRoots_of_le hα le_self_add) ne inf hp hn hm hr hl hM large eq

def speed (τ : GrowthScale) (t : ℕ) := 4 * slopeCost τ (t+35)
def sepCut (τ : GrowthScale) (t : ℕ) := approxCut (slopeCost τ (t+35)) (evalCut τ t)

theorem compare_expansions (F : Expansion τ t) (hm : m ≤ n) (late : sepCut τ t ≤ n)
    (hα : α ∈ smallPolyRoots (τ t) ∅) (ne : α ≠ 0) (inf : ¬IsOfFinOrder α)
    (read : α ^ n = F.seq m)
    (back : ∀ j, F.Q j ≠ 0 → ∃ G : Expansion τ t, F.β j ^ m = G.seq n ∧
      ∀ i, IsOfFinOrder (G.β i / α) → G.β i = α) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p ≤ speed τ t ∧ q ≤ speed τ t ∧
      ((q : ℤ) * n - (m : ℤ) * p).natAbs ≤ offsetCap τ t (speed τ t) := by
  have hc : 0 < slopeCost τ (t+35) := Nat.succ_pos _
  obtain ⟨a⟩ := approximation hc late hm
  have enough := (Nat.le_add_right _ _).trans a.large
  obtain ⟨hq, j, rel, eq⟩ := F.separate hm hα ne inf a.hp.ne' a.left a.right a.r_le a.l_le
    a.log_le enough read
  have hj : F.Q j ≠ 0 := fun z ↦ (pow_ne_zero n ne) (eq.trans (by simp [z]))
  have hj' := infinite_match (F.ne j) inf a.hp.ne' rel
  obtain ⟨G, read', uniq⟩ := back j hj
  obtain ⟨_, i, rel', eq'⟩ := G.separate (le_refl n) (F.base j) (F.ne j) hj' hq
    a.right a.left a.l_le a.r_le a.log_le enough read'
  have match' := torsion_trans (pow_ne_zero a.q (F.ne j)) rel' rel
  rw [← div_pow] at match'
  rw [uniq i (match'.of_pow a.hp.ne')] at eq'
  have gi : G.Q i ≠ 0 := fun z ↦ (pow_ne_zero m (F.ne j)) (eq'.trans (by simp [z]))
  have prod : (F.Q j).eval (m : ℂ) * (G.Q i).eval (n : ℂ) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero n ne)
    rw [one_mul, mul_assoc, ← eq', ← eq]
  have start := a.right_large hc hq
  have fc : (F.Q j).natDegree = 0 := by
    apply small_value_constant hj (F.deg j).le (F.coeff j) start
    rw [eq_inv_of_mul_eq_one_left prod]
    exact eval_inv_bound gi (G.deg i).le (G.coeff i) (start.trans hm)
  have cap : α ^ n / F.β j ^ m ∈ smallPolyRoots (τ t) ∅ := by
    rw [eq, mul_div_cancel_right₀ _ (pow_ne_zero _ (F.ne j)), eq_C_of_natDegree_eq_zero fc,
      eval_C]
    exact F.coeff j 0
  exact ⟨a.p, a.q, a.hp, Nat.pos_of_ne_zero hq, a.pb, a.qp.trans a.pb,
    offset_complex hα (F.base j) ne (F.ne j) hj' rel a.pb cap⟩
end OrbitMeet
