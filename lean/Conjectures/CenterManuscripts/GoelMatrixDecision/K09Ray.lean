import Conjectures.CenterManuscripts.GoelMatrixDecision.K08Expansion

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

open Size Recurrence

variable {n m p q B D : ℕ}

structure OnRay (B n m : ℕ) where
  p : ℕ
  q : ℕ
  r : ℕ
  l : ℕ
  k : ℕ
  pb : p ≤ B
  qb : q ≤ B
  rb : r ≤ B
  lb : l ≤ B
  left : n = p*k + r
  right : m = q*k + l

theorem OnRay.swap (a : OnRay B n m) : Nonempty (OnRay B m n) :=
  ⟨⟨a.q, a.p, a.l, a.r, a.k, a.qb, a.pb, a.lb, a.rb, a.right, a.left⟩⟩

theorem ray_of_offset (hp : 0 < p) (hq : 0 < q) (pb : p ≤ B) (qb : q ≤ B)
    (e : ((q : ℤ) * n - (m : ℤ) * p).natAbs ≤ D) :
    Nonempty (OnRay (D+B*B+B) n m) := by
  let k := min (n / p) (m / q)
  have hn : p * k ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp).1 (min_le_left ..)
  have hm : q * k ≤ m := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hq).1 (min_le_right ..)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hm
  have e' : ((q : ℤ) * r - (l : ℤ) * p).natAbs ≤ D := by
    rw [hr, hl] at e
    push_cast at e
    rwa [show (q : ℤ) * (p * (k : ℤ) + r) - (q * (k : ℤ) + l) * p =
      q * (r : ℤ) - (l : ℤ) * p by ring] at e
  have r_le : q * r ≤ l * p + D := by
    have : (q : ℤ) * r ≤ l * (p : ℤ) + D := by omega
    exact_mod_cast this
  have l_le : l * p ≤ q * r + D := by
    have : (l : ℤ) * p ≤ q * (r : ℤ) + D := by omega
    exact_mod_cast this
  have one : r ≤ B ∨ l ≤ B := by
    rcases le_total (n / p) (m / q) with he | he
    · have h := Nat.div_add_mod n p
      have := Nat.mod_lt n hp
      rw [show k = n / p from min_eq_left he] at hr
      omega
    · have h := Nat.div_add_mod m q
      have := Nat.mod_lt m hq
      rw [show k = m / q from min_eq_right he] at hl
      omega
  refine ⟨⟨p, q, r, l, k, by omega, by omega, ?_, ?_, hr, hl⟩⟩
  · rcases one with h | h
    · omega
    have := (Nat.le_mul_of_pos_left r hq).trans
      (r_le.trans (Nat.add_le_add_right (Nat.mul_le_mul h pb) D))
    omega
  · rcases one with h | h
    · have := (Nat.le_mul_of_pos_right l hp).trans
        (l_le.trans (Nat.add_le_add_right (Nat.mul_le_mul qb h) D))
      omega
    omega

def rayCap (τ : GrowthScale) (t : ℕ) :=
  offsetCap τ t (speed τ t) + speed τ t * speed τ t + speed τ t + sepCut τ t

theorem exponential_ray {τ : GrowthScale} {t : ℕ} {α : ℂ}
    (F : Expansion τ t) (hm : m ≤ n)
    (hα : α ∈ smallPolyRoots (τ t) ∅) (ne : α ≠ 0) (inf : ¬IsOfFinOrder α)
    (read : α ^ n = F.seq m)
    (back : ∀ j, F.Q j ≠ 0 → ∃ G : Expansion τ t, F.β j ^ m = G.seq n ∧
      ∀ i, IsOfFinOrder (G.β i / α) → G.β i = α) :
    Nonempty (OnRay (rayCap τ t) n m) := by
  unfold rayCap
  rcases le_or_gt (sepCut τ t) n with h | h
  · obtain ⟨p, q, hp, hq, pb, qb, e⟩ := compare_expansions F hm h hα ne inf read back
    obtain ⟨a⟩ := ray_of_offset hp hq pb qb e
    exact ⟨⟨a.p, a.q, a.r, a.l, a.k, a.pb.trans le_self_add, a.qb.trans le_self_add,
      a.rb.trans le_self_add, a.lb.trans le_self_add, a.left, a.right⟩⟩
  · exact ⟨⟨0, 0, n, m, 0, Nat.zero_le _, Nat.zero_le _, h.le.trans le_add_self,
      (hm.trans h.le).trans le_add_self, by simp, by simp⟩⟩
end OrbitMeet
