import Mathlib
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.Defs
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.Shift

/-
MIT License

Copyright (c) 2026 David Silver

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: David H. Silver, The lonely runner conjecture holds for up to twenty runners:
proofs, subproblems, barriers, and formalizations, MIT repository
https://github.com/silverdavi/lonely-runner
pinned commit fd974da2ae3005e88234f4a756561be865078f41.
This is an attributed adaptation of the unconditional k<=6 moving-runner
proof, not a new mathematical bound. The original library uses prior mathematical
results and finite-case methods of the lonely runner literature; see its source
and cited works. The proof of seven total runners is originally due to J. Barajas
and O. Serra, Electronic Journal of Combinatorics 15(1), R48 (2008),
doi:10.37236/772. Upstream formal certificate design and exact arithmetic
proof are by David Silver. This submission only adapts those permitted
sources to the requested presentation and proves the representation/time shift.
Port modifications: ordinary imports, distinct namespace, scoped resource
settings, one true prime proof per module, and splitting large certificate
trees into named constructor subtrees. All original tree expressions
are restored byte-identically when the named subtrees are substituted,
and every original prime checker remains fully verified in the kernel.
The original MIT permission and disclaimer are retained here; punctuation
in the prose quotation marks is typeset. No endorsement is asserted.
-/

namespace LRSevenPort.LonelyRunner

 
def BadAt (K N : ℕ) (w : Fin K → ℤ) (T : ℤ) (i : Fin K) : Prop :=
  dist1 (((T * w i : ℤ) : ℝ) / (N : ℝ)) < 1 / ((K : ℝ) + 1)

 
def WitnessFree (K N : ℕ) (w : Fin K → ℤ) : Prop := ∀ T : ℤ, ∃ i, BadAt K N w T i

 
theorem badAt_congr {K N : ℕ} (hN : 0 < N) {w w' : Fin K → ℤ}
    (h : ∀ i, w i ≡ w' i [ZMOD (N : ℤ)]) (T : ℤ) (i : Fin K) :
    BadAt K N w T i ↔ BadAt K N w' T i := by
  unfold BadAt
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h i)
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hk' : (w' i : ℝ) = (w i : ℝ) + (N : ℝ) * (k : ℝ) := by
    have h1 := congrArg (Int.cast : ℤ → ℝ) hk
    push_cast at h1
    linarith
  have e : ((T * w' i : ℤ) : ℝ) / (N : ℝ)
      = ((T * w i : ℤ) : ℝ) / (N : ℝ) + ((T * k : ℤ) : ℝ) := by
    rw [div_add' _ _ _ hNr]
    congr 1
    push_cast
    rw [hk']
    ring
  rw [e, dist1_add_int]

theorem witnessFree_congr {K N : ℕ} (hN : 0 < N) {w w' : Fin K → ℤ}
    (h : ∀ i, w i ≡ w' i [ZMOD (N : ℤ)]) : WitnessFree K N w ↔ WitnessFree K N w' := by
  unfold WitnessFree
  exact forall_congr' fun T => exists_congr fun i => badAt_congr hN h T i

 
theorem witnessFree_of_counterexample {K : ℕ} (v : Fin K → ℕ) (hv : ¬ HasLR v) (N : ℕ) :
    WitnessFree K N (fun i => (v i : ℤ)) := by
  intro T
  by_contra hcon
  push_neg at hcon
  apply hv
  refine ⟨(T : ℝ) / (N : ℝ), fun i => ?_⟩
  have h := hcon i
  unfold BadAt at h
  have h' := not_lt.mp h
  have e : (T : ℝ) / (N : ℝ) * (v i : ℝ) = ((T * (v i : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
    push_cast
    ring
  rw [e]
  exact h'


 
theorem WitnessFree.smul {K N : ℕ} {w : Fin K → ℤ} (h : WitnessFree K N w) (b : ℤ) :
    WitnessFree K N (fun i => b * w i) := by
  intro T
  obtain ⟨i, hi⟩ := h (T * b)
  refine ⟨i, ?_⟩
  have e : T * (b * w i) = T * b * w i := by ring
  show dist1 (((T * (b * w i) : ℤ) : ℝ) / (N : ℝ)) < 1 / ((K : ℝ) + 1)
  rw [e]
  exact hi

 
theorem witnessFree_smul_iff {K N : ℕ} (hN : 0 < N) {w : Fin K → ℤ} {b c : ℤ}
    (hbc : b * c ≡ 1 [ZMOD (N : ℤ)]) :
    WitnessFree K N (fun i => b * w i) ↔ WitnessFree K N w := by
  constructor
  · intro h
    have h1 : WitnessFree K N (fun i => c * (b * w i)) := h.smul c
    refine (witnessFree_congr hN (fun i => ?_)).mp h1
    have h2 := hbc.mul_right (w i)
    rw [one_mul] at h2
    have e : c * (b * w i) = b * c * w i := by ring
    show c * (b * w i) ≡ w i [ZMOD (N : ℤ)]
    rw [e]
    exact h2
  · intro h
    exact h.smul b

 
theorem WitnessFree.signs {K N : ℕ} {w : Fin K → ℤ} (h : WitnessFree K N w) (ε : Fin K → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) : WitnessFree K N (fun i => ε i * w i) := by
  intro T
  obtain ⟨i, hi⟩ := h T
  refine ⟨i, ?_⟩
  unfold BadAt at hi
  show dist1 (((T * (ε i * w i) : ℤ) : ℝ) / (N : ℝ)) < 1 / ((K : ℝ) + 1)
  rcases hε i with h1 | h1
  · rw [h1, one_mul]
    exact hi
  · have e : ((T * (-1 * w i) : ℤ) : ℝ) / (N : ℝ) = -(((T * w i : ℤ) : ℝ) / (N : ℝ)) := by
      push_cast
      ring
    rw [h1, e, dist1_neg]
    exact hi

 
theorem WitnessFree.perm {K N : ℕ} {w : Fin K → ℤ} (h : WitnessFree K N w)
    (σ : Equiv.Perm (Fin K)) : WitnessFree K N (fun i => w (σ i)) := by
  intro T
  obtain ⟨i, hi⟩ := h T
  refine ⟨σ.symm i, ?_⟩
  show dist1 (((T * w (σ (σ.symm i)) : ℤ) : ℝ) / (N : ℝ)) < 1 / ((K : ℝ) + 1)
  rw [Equiv.apply_symm_apply]
  exact hi

 
theorem badAt_double {K N : ℕ} (w : Fin K → ℤ) (T : ℤ) (i : Fin K) :
    BadAt K (2 * N) w (2 * T) i ↔ BadAt K N w T i := by
  unfold BadAt
  have e : ((2 * T * w i : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ) = ((T * w i : ℤ) : ℝ) / (N : ℝ) := by
    push_cast
    rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  rw [e]


 
theorem even_times_bad {K N : ℕ} (hN : 0 < N) {w w' : Fin K → ℤ} (h : WitnessFree K N w)
    (hcong : ∀ i, w' i ≡ w i [ZMOD (N : ℤ)]) (T : ℤ) : ∃ i, BadAt K (2 * N) w' (2 * T) i := by
  obtain ⟨i, hi⟩ := h T
  exact ⟨i, (badAt_double w' T i).mpr ((badAt_congr hN hcong T i).mpr hi)⟩

 
theorem WitnessFree.of_double {K N : ℕ} {w : Fin K → ℤ} (h : WitnessFree K (2 * N) w) :
    WitnessFree K N w := by
  intro T
  obtain ⟨i, hi⟩ := h (2 * T)
  exact ⟨i, (badAt_double w T i).mp hi⟩

 


 
def Closed (K l : ℕ) (w : Fin K → ℤ) : Prop :=
  ∃ (d : ℕ) (ρ : Fin K → ℕ), 2 ≤ d ∧ d ∣ l ∧ (∀ i, (ρ i : ℤ) ≡ w i [ZMOD (d : ℤ)]) ∧
    (∃ i, ¬ d ∣ ρ i) ∧
    ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ ρ i), cost K d (ρ i) < d

 
def Tight (K Q0 : ℕ) : Prop :=
  ∀ Q : ℕ, Q0 ≤ Q → Nat.Coprime Q (K + 1) → ∀ x : Fin K → ℤ,
    (∀ j : Fin K, x j ≡ ((j : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)]) →
    (¬ ∀ j, ((K + 1 : ℕ) : ℤ) ∣ x j) →
    ∃ t : ℝ, ∀ j, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (x j : ℝ))


 
def IsTightLift (K Q : ℕ) (w : Fin K → ℤ) : Prop :=
  ∃ (b b' : ℤ) (ε : Fin K → ℤ) (σ : Equiv.Perm (Fin K)),
    b * b' ≡ 1 [ZMOD (Q : ℤ)] ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ i, w i ≡ b * (ε i * (((σ i : ℕ) : ℤ) + 1)) [ZMOD (Q : ℤ)]

 
def Alt (K q Q0 e : ℕ) (w : Fin K → ℤ) : Prop :=
  (1 ≤ e ∧ ∀ i, (2 : ℤ) ∣ w i) ∨
  Closed K (2 ^ e) w ∨
  ∃ e' : ℕ, e' ≤ e ∧ Q0 ≤ 2 ^ e' * q ∧ Nat.Coprime (2 ^ e' * q) (K + 1) ∧
    IsTightLift K (2 ^ e' * q) w



 
theorem Alt.lift {K q Q0 e : ℕ} {w w' : Fin K → ℤ} (h : Alt K q Q0 e w)
    (hcong : ∀ i, w' i ≡ w i [ZMOD ((2 ^ e * q : ℕ) : ℤ)]) : Alt K q Q0 (e + 1) w' := by
  unfold Alt at h ⊢
  rcases h with ⟨he, heven⟩ | ⟨d, ρ, hd, hdl, hρ, hE, hsum⟩ |
    ⟨e', he', hQ, hcop, b, b', ε, σ, hbb, hε, hw⟩
  · left
    refine ⟨by omega, fun i => ?_⟩
    have h2N : (2 : ℤ) ∣ ((2 ^ e * q : ℕ) : ℤ) := by
      push_cast
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
    have hmod2 : w' i ≡ w i [ZMOD 2] := Int.ModEq.of_dvd h2N (hcong i)
    exact Int.modEq_zero_iff_dvd.mp (hmod2.trans (Int.modEq_zero_iff_dvd.mpr (heven i)))
  · right; left
    have hdN : (d : ℤ) ∣ ((2 ^ e * q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_right hdl q)
    exact ⟨d, ρ, hd, hdl.trans (pow_dvd_pow 2 (Nat.le_add_right e 1)),
      fun i => (hρ i).trans (Int.ModEq.of_dvd hdN (hcong i)).symm, hE, hsum⟩
  · right; right
    have hdvd : ((2 ^ e' * q : ℕ) : ℤ) ∣ ((2 ^ e * q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul (pow_dvd_pow 2 he') (dvd_refl q))
    exact ⟨e', by omega, hQ, hcop, b, b', ε, σ, hbb, hε,
      fun i => (Int.ModEq.of_dvd hdvd (hcong i)).trans (hw i)⟩

 
theorem cost_sum_congr {K d : ℕ} {ρ v : Fin K → ℕ} (h : ∀ i, ρ i ≡ v i [MOD d]) :
    ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ ρ i), cost K d (ρ i) =
      ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ v i), cost K d (v i) := by
  have hf : Finset.univ.filter (fun i => ¬ d ∣ ρ i)
      = Finset.univ.filter (fun i => ¬ d ∣ v i) := by
    apply Finset.filter_congr
    intro i _
    rw [(h i).dvd_iff (dvd_refl d)]
  rw [hf]
  apply Finset.sum_congr rfl
  intro i _
  unfold cost
  rw [(h i).gcd_eq]

 
theorem coprime_two_pow_mul_of_prime {K q : ℕ} (hK : (K + 1).Prime) (hK2 : K + 1 ≠ 2)
    (hq : q.Prime) (hqK : K + 1 < q) (e : ℕ) : Nat.Coprime (2 ^ e * q) (K + 1) := by
  have h1 : Nat.Coprime (K + 1) (2 ^ e) :=
    Nat.Coprime.pow_right e ((Nat.coprime_primes hK Nat.prime_two).mpr hK2)
  have h2 : Nat.Coprime (K + 1) q := (Nat.coprime_primes hK hq).mpr (by omega)
  exact (Nat.Coprime.mul_right h1 h2).symm

 





 
theorem criterion {K q : ℕ} (hq : q.Prime) (hqK : K + 1 < q) (H : HypH K) (Q0 : ℕ)
    (hT : Tight K Q0) {α : Type*} (cls : (Fin K → ℤ) → α)
    (hcls : ∀ w w' : Fin K → ℤ, (∀ i, w i ≡ w' i [ZMOD (q : ℤ)]) → cls w = cls w')
    (R : Set α)
    (hR : ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ a : ℤ, cls (fun i => a * c i) ∈ R)
    (hcert : ∀ r ∈ R, ∃ e : ℕ, ∀ w : Fin K → ℤ,
      WitnessFree K (2 ^ e * q) w → cls w = r → Alt K q Q0 e w)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h
      exact (hv.2 ⟨0, fun i => i.elim0⟩).elim
    · exact h
  have hq2 : q ≠ 2 := by omega
  by_contra hnd
  have hnd' : ∀ i, ¬ (q : ℤ) ∣ ((v i : ℕ) : ℤ) := by
    intro i hi
    exact hnd ((Int.natCast_dvd_natCast.mp hi).trans
      (Finset.dvd_prod_of_mem v (Finset.mem_univ i)))
  
  have hWF1 : WitnessFree K q (fun i => (v i : ℤ)) := witnessFree_of_counterexample v hv.2 q
  obtain ⟨a, hmem⟩ := hR (fun i => (v i : ℤ)) hnd' hWF1
  obtain ⟨e, he⟩ := hcert _ hmem
  
  have hcopN : Nat.Coprime (2 ^ e) q :=
    Nat.Coprime.pow_left e ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))
  obtain ⟨x0, y0, hxy⟩ := Nat.isCoprime_iff_coprime.mpr hcopN
  obtain ⟨b0, hb0⟩ : ∃ b0 : ℤ, b0 = a * (x0 * ((2 ^ e : ℕ) : ℤ)) + y0 * (q : ℤ) := ⟨_, rfl⟩
  have hb0q : b0 ≡ a [ZMOD (q : ℤ)] :=
    Int.modEq_iff_dvd.mpr (Dvd.intro (a * y0 - y0) (by rw [hb0]; linear_combination a * hxy))
  have hb0l : b0 ≡ 1 [ZMOD ((2 ^ e : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr (Dvd.intro (x0 - a * x0) (by rw [hb0]; linear_combination hxy))
  
  have hWF : WitnessFree K (2 ^ e * q) (fun i => b0 * (v i : ℤ)) :=
    (witnessFree_of_counterexample v hv.2 (2 ^ e * q)).smul b0
  have hclsEq : cls (fun i => b0 * (v i : ℤ)) = cls (fun i => a * (v i : ℤ)) :=
    hcls _ _ (fun i => hb0q.mul_right _)
  rcases he _ hWF hclsEq with ⟨he1, heven⟩ | ⟨d, ρ, hd2, hdl, hρ, hEx, hsum⟩ |
    ⟨e', _, hQ0, hcopQ, b, b', ε, σ, hbb', hε, hw⟩
  · 
    have h2dvd : (2 : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := by
      push_cast
      exact dvd_pow_self 2 (by omega)
    have hb0two : b0 ≡ 1 [ZMOD 2] := Int.ModEq.of_dvd h2dvd hb0l
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hb0two
    have hcop2 : IsCoprime (2 : ℤ) b0 := ⟨k, 1, by linear_combination (-1 : ℤ) * hk⟩
    have hall : ∀ i, 2 ∣ v i := by
      intro i
      have h1 : (2 : ℤ) ∣ b0 * (v i : ℤ) := heven i
      have h2 : (2 : ℤ) ∣ (v i : ℤ) := hcop2.dvd_of_dvd_mul_left h1
      exact_mod_cast h2
    have h21 := hprim 2 hall
    omega
  · 
    have hdL : (d : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdl
    have hmod : ∀ i, ρ i ≡ v i [MOD d] := by
      intro i
      have h1 : (ρ i : ℤ) ≡ b0 * (v i : ℤ) [ZMOD (d : ℤ)] := hρ i
      have h2 : b0 * (v i : ℤ) ≡ (v i : ℤ) [ZMOD (d : ℤ)] := by
        have h3 := (Int.ModEq.of_dvd hdL hb0l).mul_right (v i : ℤ)
        rw [one_mul] at h3
        exact h3
      exact Int.natCast_modEq_iff.mp (h1.trans h2)
    have hE' : ∃ i, ¬ d ∣ v i :=
      hEx.imp fun i hi h => hi (((hmod i).dvd_iff (dvd_refl d)).mpr h)
    have hcost' : ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ v i), cost K d (v i) < d := by
      rw [← cost_sum_congr hmod]
      exact hsum
    exact hv.2 (weighted_shift H v hv.1 d hd2 hE' hcost')
  · 
    obtain ⟨x2, y2, h2⟩ := Nat.isCoprime_iff_coprime.mpr hcopQ
    obtain ⟨c, hc⟩ : ∃ c : ℤ,
        c = b' * b0 * (y2 * ((K + 1 : ℕ) : ℤ)) + x2 * ((2 ^ e' * q : ℕ) : ℤ) := ⟨_, rfl⟩
    have hcQ : c ≡ b' * b0 [ZMOD ((2 ^ e' * q : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr (Dvd.intro (b' * b0 * x2 - x2)
        (by rw [hc]; linear_combination (b' * b0) * h2))
    have hcK : c ≡ 1 [ZMOD ((K + 1 : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr (Dvd.intro (y2 - b' * b0 * y2)
        (by rw [hc]; linear_combination h2))
    have hw' : ∀ i, b0 * (v i : ℤ) ≡ b * (ε i * (((σ i : ℕ) : ℤ) + 1))
        [ZMOD ((2 ^ e' * q : ℕ) : ℤ)] := hw
    have hεsq : ∀ (i : Fin K) (z : ℤ), ε i * (ε i * z) = z := by
      intro i z
      rcases hε i with h | h <;> rw [h] <;> ring
    
    obtain ⟨x, hxdef⟩ : ∃ x : Fin K → ℤ,
        x = fun j => ε (σ.symm j) * (c * (v (σ.symm j) : ℤ)) := ⟨_, rfl⟩
    have hxσ : ∀ i, x (σ i) = ε i * (c * (v i : ℤ)) := by
      intro i
      rw [hxdef]
      simp
    have hxmod : ∀ j : Fin K, x j ≡ ((j : ℕ) : ℤ) + 1 [ZMOD ((2 ^ e' * q : ℕ) : ℤ)] := by
      intro j
      obtain ⟨i, rfl⟩ : ∃ i, σ i = j := ⟨σ.symm j, σ.apply_symm_apply j⟩
      rw [hxσ i]
      have h1 : c * (v i : ℤ) ≡ b' * b0 * (v i : ℤ) [ZMOD ((2 ^ e' * q : ℕ) : ℤ)] :=
        hcQ.mul_right _
      have h2' : b' * b0 * (v i : ℤ) ≡ b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1)))
          [ZMOD ((2 ^ e' * q : ℕ) : ℤ)] := by
        have h := (hw' i).mul_left b'
        rw [← mul_assoc] at h
        exact h
      have h3 : b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) ≡ ε i * (((σ i : ℕ) : ℤ) + 1)
          [ZMOD ((2 ^ e' * q : ℕ) : ℤ)] := by
        have h := hbb'.mul_right (ε i * (((σ i : ℕ) : ℤ) + 1))
        rw [one_mul] at h
        have e3 : b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1)))
            = b * b' * (ε i * (((σ i : ℕ) : ℤ) + 1)) := by ring
        rw [e3]
        exact h
      have h4 := ((h1.trans h2').trans h3).mul_left (ε i)
      rw [hεsq] at h4
      exact h4
    have hxnd : ¬ ∀ j, ((K + 1 : ℕ) : ℤ) ∣ x j := by
      intro hall
      have hdiv : ∀ i, K + 1 ∣ v i := by
        intro i
        have h1 : ((K + 1 : ℕ) : ℤ) ∣ ε i * (c * (v i : ℤ)) := by
          have h := hall (σ i)
          rw [hxσ i] at h
          exact h
        have h2' : ((K + 1 : ℕ) : ℤ) ∣ c * (v i : ℤ) := by
          have h := Dvd.dvd.mul_left h1 (ε i)
          rw [hεsq] at h
          exact h
        have h3 : ((K + 1 : ℕ) : ℤ) ∣ (1 - c) * (v i : ℤ) :=
          Dvd.dvd.mul_right (Int.modEq_iff_dvd.mp hcK) _
        have h4 : ((K + 1 : ℕ) : ℤ) ∣ c * (v i : ℤ) + (1 - c) * (v i : ℤ) := dvd_add h2' h3
        have e4 : c * (v i : ℤ) + (1 - c) * (v i : ℤ) = (v i : ℤ) := by ring
        rw [e4] at h4
        exact Int.natCast_dvd_natCast.mp h4
      have hK1 := hprim (K + 1) hdiv
      omega
    obtain ⟨t, ht⟩ := hT (2 ^ e' * q) hQ0 hcopQ x hxmod hxnd
    apply hv.2
    refine ⟨t * (c : ℝ), fun i => ?_⟩
    have h := ht (σ i)
    rw [hxσ i] at h
    rcases hε i with h1 | h1
    · rw [h1] at h
      have e5 : t * ((1 * (c * (v i : ℤ)) : ℤ) : ℝ) = t * (c : ℝ) * (v i : ℝ) := by
        push_cast
        ring
      rw [e5] at h
      exact h
    · rw [h1] at h
      have e5 : t * ((-1 * (c * (v i : ℤ)) : ℤ) : ℝ) = -(t * (c : ℝ) * (v i : ℝ)) := by
        push_cast
        ring
      rw [e5, dist1_neg] at h
      exact h

 

 
def classOf (q : ℕ) (x : ℤ) : ℕ := min (x % (q : ℤ)).toNat (q - (x % (q : ℤ)).toNat)

 
def foldClasses {K : ℕ} (q : ℕ) (w : Fin K → ℤ) : Multiset ℕ :=
  (Finset.univ : Finset (Fin K)).val.map (fun i => classOf q (w i))

theorem foldClasses_congr {K q : ℕ} (w w' : Fin K → ℤ)
    (h : ∀ i, w i ≡ w' i [ZMOD (q : ℤ)]) : foldClasses q w = foldClasses q w' := by
  unfold foldClasses
  congr 1
  funext i
  unfold classOf
  rw [show w i % (q : ℤ) = w' i % (q : ℤ) from h i]

 
theorem criterion_fold {K q : ℕ} (hq : q.Prime) (hqK : K + 1 < q) (H : HypH K) (Q0 : ℕ)
    (hT : Tight K Q0) (R : Set (Multiset ℕ))
    (hR : ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ a : ℤ, foldClasses q (fun i => a * c i) ∈ R)
    (hcert : ∀ r ∈ R, ∃ e : ℕ, ∀ w : Fin K → ℤ,
      WitnessFree K (2 ^ e * q) w → foldClasses q w = r → Alt K q Q0 e w)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  criterion hq hqK H Q0 hT (foldClasses q) foldClasses_congr R hR hcert v hv hprim

end LRSevenPort.LonelyRunner
