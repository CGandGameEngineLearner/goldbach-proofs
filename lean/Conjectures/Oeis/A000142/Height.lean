import Mathlib
import Conjectures.Erdos.Oai14Beal.CyclicPart01

/- SPDX-License-Identifier: Apache-2.0
Adapted for triangular factorials from Brocard-Ramanujan (Erdos 398),
Copyright 2026 Florent Tariolle. Original files under the Apache License 2.0.
https://github.com/Tariolle/brocard-ramanujan/tree/palomar/erdos-398
The degree-six arguments adapt OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean
from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
Changes include the local numerical proof, new factorial relation, namespace,
and linking to Goldbach's verified port. See https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.TriFactorial
open Shape DegreeSix Real

variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}

set_option maxHeartbeats 1250000 in
lemma weakRoot (hX : X.natAbs = A) (ha : 0 < A) (hx : x^2 = X) :
    JExact x ((A.factorization p.val : ℝ)/2) ((A.factorization p.val : ℝ)/2 - 1 - w p) := by
  have hh := int_exact p hX ha
  rw [← hx] at hh
  simpa only [Nat.cast_ofNat] using hh.of_pow (two p)

set_option maxHeartbeats 1250000 in
lemma coarseRoot (hX : X.natAbs = A) (ha : 0 < A) (hx : x^2 = X) :
    JBound x 0 (-1 - w p) := by
  have h := weakRoot (p:=p) hX ha hx
  exact h.bound.mono (by positivity) (by linarith [(show (0:ℝ) ≤ A.factorization p.val by positivity)])

set_option maxHeartbeats 1250000 in
lemma weakTwoDiv {m : ℝ} (h : JExact x (m/2) (m/2 - 1 - w p))
    (hy : JExact y 0 (-1 - w p)) : JBound (2*x/y) (m/2) (m/2 - 1) := by
  have h₂ := ((JBound.natCast (p:=p.val) 2).exact (two p))
  rw [Nat.cast_ofNat] at h₂
  apply ((h₂.mul h).div hy).bound.mono (by linarith [w_bounds p])
  simp only [neg_zero, zero_add]
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

/- Uniform two-sided jet, valid also at valuation one and at 2. -/
set_option maxHeartbeats 1250000 in
theorem jets (h : PrimitiveSum A J 1) (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y-X = (1:ℕ)) (hx : x^2 = X) (hy : y^2 = Y) :
    VExact p.val (y+x) 0 ∧ VExact p.val (y-x) 0 ∧
    JBound ((y+x)/(y-x) - 1) ((A.factorization p.val : ℝ)/2)
      ((A.factorization p.val : ℝ)/2 - 1) ∧
    JBound ((y+x)/(y-x) - -1) ((J.factorization p.val : ℝ)/2)
      ((J.factorization p.val : ℝ)/2 - 1) := by
  have ha := coarseRoot (p:=p) hX h.a_pos hx
  have hb := coarseRoot (p:=p) hY h.b_pos hy
  have hc : (y+x)*(y-x) = 1 := by rw [← sq_sub_sq, hy, hx, ← Int.cast_sub, hd]; simp
  have ht' := hb.sub ha
  obtain ⟨hr, ht⟩ := unit_factors (p:=p) (x:=y+x) (y:=y-x)
    (by rw [hc]; exact JExact.one.val) (hb.add ha).val ht'.val
  have ht'' := ht'.exact ht
  refine ⟨hr,ht,?_,?_⟩
  · rw [show (y+x)/(y-x) - 1 = 2*x/(y-x) by field_simp [ht.ne]; ring]
    exact weakTwoDiv (weakRoot hX h.a_pos hx) ht''
  · rw [show (y+x)/(y-x) - -1 = 2*y/(y-x) by field_simp [ht.ne]; ring]
    exact weakTwoDiv (weakRoot hY h.b_pos hy) ht''

def rate (s : Bool) : ℝ := if s then 0.309 else 0.155

private lemma echeck (x y : ℝ) (hx : 0 < x) (h : y^8 ≤ x⁻¹) :
    y ≤ Real.exp (-(Real.log x / 4) / 2) := by
  have he : Real.exp (-(Real.log x / 4) / 2)^8 = x⁻¹ := by
    rw [← Real.exp_nat_mul, show (↑(8 : ℕ) : ℝ) * (-(Real.log x / 4) / 2) = -Real.log x by norm_num; ring,
      Real.exp_neg, Real.exp_log hx]
  by_contra! lt
  exact not_lt_of_ge (h.trans_eq he.symm) (pow_lt_pow_left₀ lt (Real.exp_pos _).le (by decide))

set_option maxHeartbeats 1250000 in
lemma rate_ok (s : Bool) : 2 * rate s ≤ score 4 (hex.weightLog s) 1 1 := by
  have h4 : Real.sqrt 4 = 2 := by
    norm_num
  cases s
  · have E := echeck 12 (293 / 400) (by norm_num) (by norm_num)
    simp only [rate, score, weightLog, Bool.false_eq_true, ite_false, h4, mul_one,
      show (2:ℝ) - 1 = 1 by norm_num, Real.sqrt_one]
    linarith only [E]
  · have E := echeck (4 / 3) (1927 / 2000) (by norm_num) (by norm_num)
    simp only [rate, score, weightLog, ite_true, h4, mul_one,
      show (2:ℝ) - 1 = 1 by norm_num, Real.sqrt_one]
    linarith only [E]

/- This avoids any Full condition, including for primes dividing exactly once. -/
def gain (p : Nat.Primes) (s : Bool) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then -1/2 else
  rate s * ((k:ℝ) - 2 - if p.val = 3 then 3 else 0)

set_option maxHeartbeats 1250000 in
theorem marked (s : Bool) {k : ℕ} (hk : 0 < k) (h3 : p.val = 3 → 5 ≤ k)
    (h : JBound (x - ε s) ((k:ℝ)/2) ((k:ℝ)/2 - 1)) :
    hex.Local p 4 x (gain p s k) := by
  rw [gain, ite_eq_right hk.ne']
  by_cases hp : p.val = 3
  · have hk' : (5:ℝ) ≤ k := by exact_mod_cast h3 hp
    rw [ite_eq_right (show k ≠ 1 by have := h3 hp; omega), ite_eq_left hp]
    refine Local.scaled s ((k:ℝ)/2 - 5/2) 1 (2 * rate s) h ?_
      (by linarith) (by norm_num) le_rfl ?_ ?_ (rate_ok s) ?_
    · norm_num [vd, wild, n, hp]; linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp] <;> linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp] <;> linarith
    · cases s <;> norm_num [rate, vd, vf, wild, n, hp] <;> linarith
  · rw [ite_eq_right hp]
    by_cases h1 : k = 1
    · rw [ite_eq_left h1]
      refine .light s h ?_ ?_
      · norm_num [h1, vd, wild, n, hp]
      · cases s <;> norm_num [h1, depth, vd, vf, wild, n, hp]
    rw [ite_eq_right h1]
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    refine Local.scaled s ((k:ℝ)/2 - 1) 1 (2 * rate s) h ?_
      (by linarith) (by norm_num) le_rfl ?_ ?_ (rate_ok s) ?_
    · norm_num [vd, wild, n, hp]; linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp]
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp]
    · cases s <;> norm_num [rate, vd, vf, wild, n, hp] <;> linarith

end OAI.NumberTheory.Beal.Cyclic.TriFactorial


end

noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.TriFactorial
open Shape DegreeSix Real

variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}

set_option maxHeartbeats 1250000 in
lemma unitRoot (hX : X.natAbs = A) (ha : 0 < A) (hx : x^2 = X)
    (pa : A.factorization p.val = 0) (p2 : p.val ≠ 2) : JExact x 0 0 := by
  have hh := int_exact p hX ha
  rw [pa, Nat.cast_zero] at hh
  have hu : JExact (x^2) 0 (0-0) := by
    rw [hx, sub_zero]
    exact (JBound.intCast X).exact hh.val
  simpa [w, p2] using hu.of_pow (two p)

def contribution (A J : ℕ) (p : Nat.Primes) : ℝ :=
  gain p true (A.factorization p.val) + gain p false (J.factorization p.val)

set_option maxHeartbeats 1250000 in
lemma finite_contribution (A J : ℕ) : (contribution A J).HasFiniteSupport := by
  refine ((HasPrimeSum.factorization A).fin.union (HasPrimeSum.factorization J).fin).subset ?_
  intro p h
  by_contra he
  simp [Function.mem_support] at he
  exact h (by simp [contribution, gain, he.1, he.2])

set_option maxHeartbeats 1250000 in
theorem oriented_local (h : PrimitiveSum A J 1)
    (h2 : 1 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3)
    (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y-X = (1:ℕ)) (hx : x^2 = X) (hy : y^2 = Y) :
    hex.Local p 4 ((y+x)/(y-x)) (contribution A J p) ∧ hex.padMin (y+x) (y-x) = 0 := by
  obtain ⟨hr, ht, near, far⟩ := jets (p:=p) h hX hY hd hx hy
  refine ⟨?_, by rw [padMin,hr.padVal,ht.padVal,min_self,mul_zero]⟩
  have hp3 : p.val = 3 → 5 ≤ A.factorization p.val + J.factorization p.val := by
    intro hp; rwa [hp]
  unfold contribution
  by_cases pa : p.val ∣ A
  · have pj : ¬p.val ∣ J := fun hj =>
      p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa hj)
    rw [Nat.factorization_eq_zero_of_not_dvd pj] at hp3 ⊢
    rw [show gain p false 0 = 0 from rfl, add_zero]
    exact marked true (p.property.factorization_pos_of_dvd h.a_pos.ne' pa)
      (by simpa using hp3) near
  have pa' := Nat.factorization_eq_zero_of_not_dvd pa
  rw [pa'] at hp3 ⊢
  rw [show gain p true 0 = 0 from rfl, zero_add]
  by_cases pj : p.val ∣ J
  · exact marked false (p.property.factorization_pos_of_dvd h.b_pos.ne' pj)
      (by simpa using hp3) far
  have pj' := Nat.factorization_eq_zero_of_not_dvd pj
  have p3 : p.val ≠ 3 := by rw [pj'] at hp3; omega
  have p2 : p.val ≠ 2 := by
    intro pe; rw [pe] at pa' pj'; omega
  have hu := (unitRoot hX h.a_pos hx pa' p2).bound
  have hv := (unitRoot hY h.b_pos hy pj' p2).bound
  have hz : JExact ((y+x)/(y-x)) 0 (0-0) := by
    simpa using ((hv.add hu).exact hr).div ((hv.sub hu).exact ht)
  rw [pj', show gain p false 0 = 0 from rfl]
  exact Local.inactive hz le_rfl (by norm_num [vd,wild,n,p3])

/- Only the global spectral inequality is assumed. The low-order places are
    included; neither A nor J is required to be powerful. -/
set_option maxHeartbeats 1250000 in
theorem height_of_global (hg : Global Shape.Local)
    (h : PrimitiveSum A J 1) (h2 : 1 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3) :
    primeSum (contribution A J) ≤ max (logHt A J 1 / 3) 10 + 2.333 := by
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)
  let L := max (logHt A J 1 / 3) 10
  have hb : primeSum (contribution A J) ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget 4) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) 4 _ (contribution A J)
      (fun _ ↦ 0) hω stable avoid (fun _ ↦ mem) (by norm_num)
      (finite_contribution A J) HasPrimeSum.zero.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro q σ
      simp only [map_add, map_sub]
      obtain ⟨loc, pad⟩ := oriented_local (p:=q) (x:=σ x) (y:=σ y) h h2 h3 hX hY hd
        (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
      exact ⟨fun _ ↦ contribution A J q, fun _ ↦ ⟨loc, pad.le⟩, by simp [pad]⟩
    · have hL : 10 ≤ L := le_max_right ..
      rw [HasPrimeSum.zero.eq]
      linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  rw [card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
  change _ ≤ L + _
  linarith [overhead, log_pos (show (1:ℝ) < 3 by norm_num)]

end OAI.NumberTheory.Beal.Cyclic.TriFactorial


end
