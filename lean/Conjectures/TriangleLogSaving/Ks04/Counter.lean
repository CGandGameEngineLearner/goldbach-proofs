import Conjectures.TriangleLogSaving.Ks04.Data
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KPIN
open KAO Finset

def pins (y : ℕ) :=
  ∀ x ∈ ({13,95,154} : Finset ℕ), ∀ G ∈ (range 175).powerset, 1 ≤ G.card → G.card ≤ 4 →
  (∀ i ∈ G, ∀ j ∈ G, i ≠ j →
    ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i) →
  ∀ W ∈ G.powerset, (∀ i ∈ W, 28 ≤ i ∧ r i ⊆ r (i % 28)) →
    let H := G ∪ W.image (fun i => i % 28)
    ∀ e ∈ (range 175) \ H, ∀ d : ℕ → ℝ, sc d {x} = 0 →
      (∀ j ∈ (range 175) \ insert e H, sc d (r j) = 0) →
      (∀ i ∈ W, sc d (r i) = sc d (r (i % 28))) →
      ((∃ i ∈ W, y ∈ r (i % 28) \ r i) → d y = 0) →
      ∀ i ∈ D, d i = 0

/- A witness is packed as base-16 digits, with 5 added to each integer
   coordinate. We check that its total is zero, so every signed reading
   is just minus twice the sum on the corresponding set. -/
private def val (a i : ℕ) : ℤ := ((a >>> (4*i)) % 16 : ℕ) - (5 : ℤ)
private def mass (a : ℕ) (U : Finset ℕ) := ∑ i ∈ U, val a i

private lemma signed {a : ℕ} (ha : mass a D = 0) {U : Finset ℕ} (hU : U ⊆ D) :
    sc (fun i => (val a i : ℝ)) U = -2 * (mass a U : ℝ) := by
  have e (i : ℕ) : (if i ∈ U then -(val a i : ℝ) else (val a i : ℝ)) =
      (val a i : ℝ) - 2 * (if i ∈ U then (val a i : ℝ) else 0) := by split <;> ring
  unfold sc
  simp_rw [e]
  rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr hU,
    ← Int.cast_sum, ← Int.cast_sum]
  change (mass a D : ℝ) - 2 * (mass a U : ℝ) = _
  rw [ha, Int.cast_zero, zero_sub, neg_mul]

private def test (G W P : Finset ℕ) (e a : ℕ) :=
  let H := G ∪ W.image (fun i => i % 28)
  G ⊆ range 175 ∧ 1 ≤ G.card ∧ G.card ≤ 4 ∧
  (∀ i ∈ G, ∀ j ∈ G, i ≠ j →
    ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i) ∧
  W ⊆ G ∧ (∀ i ∈ W, 28 ≤ i ∧ r i ⊆ r (i % 28)) ∧
  e ∈ range 175 \ H ∧
  mass a D = 0 ∧ mass a {13} = 0 ∧ val a 0 ≠ 0 ∧
  (∀ j ∈ range 175 \ insert e H, r j ⊆ D ∧ mass a (r j) = 0) ∧
  (∀ i ∈ W, r i ⊆ D ∧ r (i % 28) ⊆ D ∧ mass a (r i) = mass a (r (i % 28))) ∧
  (∀ y ∈ D, y ∉ P → (∃ i ∈ W, y ∈ r (i % 28) \ r i) → val a y = 0)

private lemma necessary {G W P : Finset ℕ} {e a y : ℕ} (hy : y ∈ D) (h : pins y)
    (ht : test G W P e a) : y ∈ P := by
  obtain ⟨hg,lo,hi,hpair,hw,hl,he,ha,h13,h0,hr,hlink,hp⟩ := ht
  by_contra hn
  have z := h 13 (by decide) G (mem_powerset.mpr hg) lo hi hpair W (mem_powerset.mpr hw)
    hl e he (fun i => (val a i : ℝ))
    (by rw [signed ha (by decide : ({13} : Finset ℕ) ⊆ D), h13]; simp)
    (fun j hj => by rw [signed ha (hr j hj).1, (hr j hj).2]; simp)
    (fun i hi => by
      obtain ⟨s,t,u⟩ := hlink i hi
      rw [signed ha s, signed ha t, u])
    (fun hi => by rw [hp y hy hn hi,Int.cast_zero]) 0 (by decide)
  exact h0 (Int.cast_eq_zero.mp z)

private def P : Finset ℕ := {1,3,14,24,46,51,54,69,74,83,102,105,109,116,119,140,144,161,163,166,170}
private def Q : Finset ℕ := {36,37,54,106,130,168}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma leftTest : test {81,87} {81,87} P 52
    36533907092162063202139519693260682823446554340663088329385905392391757897350610329268391058656717915851140721683086789653944685834928549539769758095878880259391177202446860884938371751992571100346001474630 := by
  unfold test
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma rightTest : test {13,26,102} {102} Q 164
    25876386449827012502261386283642584753485677612436298724567025661172575222087668542843785486395809411130165206515756946391150534993195516647050380488440167349141920892819986735162226418867355581146256983110 := by
  unfold test
  decide +kernel

lemma only (y : ℕ) (hy : y ∈ D) (h : pins y) : y = 54 := by
  have m : y ∈ P ∩ Q := mem_inter.mpr ⟨necessary hy h leftTest,necessary hy h rightTest⟩
  rw [show P ∩ Q = {54} by decide +kernel, mem_singleton] at m
  exact m

end KPIN
