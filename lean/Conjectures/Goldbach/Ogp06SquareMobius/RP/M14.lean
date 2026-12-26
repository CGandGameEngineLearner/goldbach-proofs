import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M10
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M13

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M14.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
-- Reopen Mathlib names before entering the local namespace.
open WeierstrassCurve
open RamanujanPetersson
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Modular.Deuring.Arith.TowerPrimTwo
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
theorem two_arith (a b' c N : ℤ) (h : a * c - b' ^ 2 = N) (hN : N % 4 = 0 ∨ N % 4 = 3)
    (hnd : ¬ (2 ∣ a ∧ 2 ∣ c)) :
    (4 ∣ c ∧ ¬ 4 ∣ (a + 2 * b' + c) ∧ ¬ 4 ∣ a) ∨ (¬ 4 ∣ c ∧ 4 ∣ (a + 2 * b' + c) ∧ ¬ 4 ∣ a) ∨
      (¬ 4 ∣ c ∧ ¬ 4 ∣ (a + 2 * b' + c) ∧ 4 ∣ a) := by
  have hm : N % 4 = ((a % 4) * (c % 4) - (b' % 4) * (b' % 4)) % 4 := by
    rw [← h, pow_two]
    exact (((Int.mod_modEq a 4).symm.mul (Int.mod_modEq c 4).symm).sub
      ((Int.mod_modEq b' 4).symm.mul (Int.mod_modEq b' 4).symm))
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hc : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  have hb : b' % 4 = 0 ∨ b' % 4 = 1 ∨ b' % 4 = 2 ∨ b' % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hc with hc | hc | hc | hc <;>
    rcases hb with hb | hb | hb | hb <;> rw [ha, hc, hb] at hm <;> omega
theorem eq_two_mul_of_disc (a b c N : ℤ) (h : 4 * a * c - b ^ 2 = 4 * N) :
    ∃ b', b = 2 * b' ∧ a * c - b' ^ 2 = N := by
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · obtain ⟨k, hk⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
    exact ⟨k, hk, by rw [hk] at h; linarith⟩
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    rw [hk] at h
    have : 4 * (a * c - k ^ 2 - k - N) = 1 := by linarith
    omega
theorem good_two_zero (Q : QForm) :
    good 2 Q ⟨0, by norm_num⟩ ↔ (2 : ℤ) ∣ Q.2.1 ∧ (4 : ℤ) ∣ Q.2.2 := by
  unfold good
  rw [dvd_comp_cosetRep_of_lt_iff Q (by norm_num) (by simp)]
  simp [QForm.eval]
theorem good_two_one (Q : QForm) :
    good 2 Q ⟨1, by norm_num⟩ ↔ (2 : ℤ) ∣ 2 * Q.1 + Q.2.1 ∧ (4 : ℤ) ∣ Q.1 + Q.2.1 + Q.2.2 := by
  unfold good
  rw [dvd_comp_cosetRep_of_lt_iff Q (by norm_num) (by simp)]
  simp [QForm.eval]
theorem good_two_two (Q : QForm) :
    good 2 Q (Fin.last 2) ↔ (4 : ℤ) ∣ Q.1 ∧ (2 : ℤ) ∣ Q.2.1 := by
  unfold good
  rw [dvd_comp_cosetRep_last_iff Q (by norm_num)]
  norm_num
theorem good_unique_two (Q : QForm) (hQ : ¬ QForm.Dvd 2 Q) (N : ℤ) (hN : N % 4 = 0 ∨ N % 4 = 3)
    (hd : Q.disc = 4 * N) : ∃! j, good 2 Q j := by
  obtain ⟨a, b, c⟩ := Q
  simp only [QForm.disc] at hd
  obtain ⟨b', rfl, hb'⟩ := eq_two_mul_of_disc a b c N hd
  simp only [QForm.Dvd] at hQ
  have hnd : ¬ (2 ∣ a ∧ 2 ∣ c) := fun h => hQ ⟨h.1, ⟨b', rfl⟩, h.2⟩
  have key := two_arith a b' c N hb' hN hnd
  have g0 := good_two_zero (a, 2 * b', c)
  have g1 := good_two_one (a, 2 * b', c)
  have g2 := good_two_two (a, 2 * b', c)
  simp only at g0 g1 g2
  have e0 : (2 : ℤ) ∣ 2 * b' := ⟨b', rfl⟩
  have e1 : (2 : ℤ) ∣ 2 * a + 2 * b' := ⟨a + b', by ring⟩
  have e1' : a + 2 * b' + c = a + 2 * b' + c := rfl
  rcases key with ⟨k0, k1, k2⟩ | ⟨k0, k1, k2⟩ | ⟨k0, k1, k2⟩
  · refine ⟨⟨0, by norm_num⟩, g0.2 ⟨e0, k0⟩, ?_⟩
    intro j hj
    fin_cases j
    · rfl
    · exfalso; exact k1 (by have := (g1.1 hj).2; omega)
    · exfalso; exact k2 (g2.1 hj).1
  · refine ⟨⟨1, by norm_num⟩, g1.2 ⟨e1, by omega⟩, ?_⟩
    intro j hj
    fin_cases j
    · exfalso; exact k0 (g0.1 hj).2
    · rfl
    · exfalso; exact k2 (g2.1 hj).1
  · refine ⟨Fin.last 2, g2.2 ⟨k2, e0⟩, ?_⟩
    intro j hj
    fin_cases j
    · exfalso; exact k0 (g0.1 hj).2
    · exfalso; exact k1 (by have := (g1.1 hj).2; omega)
    · rfl
theorem good_smul_two_zero (Q : QForm) :
    good 2 (Q.smul 2) ⟨0, by norm_num⟩ ↔ (2 : ℤ) ∣ Q.2.2 := by
  have h := good_smul_of_lt_iff (p := 2) (by norm_num) Q (j := ⟨0, by norm_num⟩) (by simp)
  simp only [Nat.cast_ofNat] at h
  rw [h]
  simp [QForm.eval]
theorem good_smul_two_one (Q : QForm) :
    good 2 (Q.smul 2) ⟨1, by norm_num⟩ ↔ (2 : ℤ) ∣ Q.1 + Q.2.1 + Q.2.2 := by
  have h := good_smul_of_lt_iff (p := 2) (by norm_num) Q (j := ⟨1, by norm_num⟩) (by simp)
  simp only [Nat.cast_ofNat] at h
  rw [h]
  simp [QForm.eval]
theorem good_smul_two_two (Q : QForm) :
    good 2 (Q.smul 2) (Fin.last 2) ↔ (2 : ℤ) ∣ Q.1 := by
  have h := good_smul_last_iff (p := 2) (by norm_num) Q
  simp only [Nat.cast_ofNat] at h
  rw [h]
theorem sq_mod_eight (b : ℤ) (hb : b % 2 = 1) : b ^ 2 % 8 = 1 := by
  have : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
theorem card_good_smul_two (Q : QForm) :
    (Nat.card {j : Fin (2 + 1) // good 2 (Q.smul 2) j} : ℤ) =
      if (2 : ℤ) ∣ Q.disc then (if QForm.Dvd 2 Q then (2 : ℤ) + 1 else 1)
      else 1 + kronSym (-Q.disc) 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_three]
  have h0 := good_smul_two_zero Q
  have h1 := good_smul_two_one Q
  have h2 := good_smul_two_two Q
  obtain ⟨a, b, c⟩ := Q
  simp only at h0 h1 h2
  have e0 : (0 : Fin 3) = ⟨0, by norm_num⟩ := rfl
  have e1 : (1 : Fin 3) = ⟨1, by norm_num⟩ := rfl
  have e2 : (2 : Fin 3) = Fin.last 2 := rfl
  rw [e0, e1, e2]
  simp only [h0, h1, h2, QForm.disc, QForm.Dvd]
  have hd : 4 * a * c - b ^ 2 = 4 * (a * c) - b ^ 2 := by ring
  simp only [hd]
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · have hb2 : (2 : ℤ) ∣ b ^ 2 := by
      obtain ⟨k, rfl⟩ : (2 : ℤ) ∣ b := by omega
      exact ⟨2 * k ^ 2, by ring⟩
    have hdv : (2 : ℤ) ∣ 4 * (a * c) - b ^ 2 := dvd_sub ⟨2 * (a * c), by ring⟩ hb2
    rw [ite_eq_left hdv]
    split_ifs <;> omega
  · have hb8 := sq_mod_eight b hb
    have hac : (a * c) % 2 = (a % 2) * (c % 2) % 2 := Int.mul_emod _ _ _
    have hdv : ¬ (2 : ℤ) ∣ 4 * (a * c) - b ^ 2 := by omega
    rw [ite_eq_right hdv]
    simp only [kronSym, ite_true]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hc with hc | hc <;> rw [ha, hc] at hac <;>
      split_ifs <;> omega
theorem good_unique_two' (p : ℕ) (hp2 : p = 2) (Q : QForm) (hQ : ¬ QForm.Dvd (p : ℤ) Q) (N : ℤ)
    (hmod : N % 4 = 0 ∨ N % 4 = 3) (hd : Q.disc = (p : ℤ) ^ 2 * N) : ∃! j, good p Q j := by
  subst hp2
  exact good_unique_two Q (by simpa using hQ) N hmod (by simpa [mul_comm] using hd)
theorem card_good_smul_two' (p : ℕ) (hp2 : p = 2) (Q : QForm) :
    (Nat.card {j : Fin (p + 1) // good p (Q.smul p) j} : ℤ) =
      if (p : ℤ) ∣ Q.disc then (if QForm.Dvd p Q then (p : ℤ) + 1 else 1)
      else 1 + kronSym (-Q.disc) p := by
  subst hp2
  simpa using card_good_smul_two Q
theorem hecke_two_aux (p : ℕ) (hp : p.Prime) (hp2 : p = 2) (N : ℤ) (hN : 0 < N)
    (hmod : N % 4 = 0 ∨ N % 4 = 3) :
    hurwitz ((p : ℤ) ^ 2 * N) =
      ((p : ℚ) + 1 - kronSym (-N) p) * hurwitz N -
        if (p : ℤ) ^ 2 ∣ N then (p : ℚ) * hurwitz (N / (p : ℤ) ^ 2) else 0 := by
  classical
  have hP : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hP2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have hpos : 0 < (p : ℤ) ^ 2 * N := by positivity
  have hH : hurwitz ((p : ℤ) ^ 2 * N) = ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), wt Q :=
    hurwitz_eq_sum_hz _ hpos
  have hHN : hurwitz N = ∑ Q ∈ redForms_hz N, wt Q := hurwitz_eq_sum_hz _ hN
  have split : ∀ f : QForm → ℚ, ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), f Q =
      ∑ Q ∈ (redForms_hz ((p : ℤ) ^ 2 * N)).filter (fun Q => ¬ QForm.Dvd (p : ℤ) Q), f Q +
        ∑ Q' ∈ redForms_hz N, f (Q'.smul (p : ℤ)) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not (redForms_hz ((p : ℤ) ^ 2 * N)) (QForm.Dvd (p : ℤ)), add_comm, sum_dvd_smul hP hN]
  have hec := hecke_identity p N hp hN
  rw [split] at hec
  set A := ∑ Q ∈ (redForms_hz ((p : ℤ) ^ 2 * N)).filter (fun Q => ¬ QForm.Dvd (p : ℤ) Q), wt Q with hA
  have hcard1 : ∑ Q ∈ (redForms_hz ((p : ℤ) ^ 2 * N)).filter (fun Q => ¬ QForm.Dvd (p : ℤ) Q),
      wt Q * (Nat.card {j : Fin (p + 1) // good p Q j} : ℚ) = A := by
    rw [hA]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [Finset.mem_filter] at hQ
    obtain ⟨hQ, hnd⟩ := hQ
    obtain ⟨-, hd⟩ := (mem_redForms_hz hpos).1 hQ
    obtain ⟨j, hj, huniq⟩ := good_unique_two' p hp2 Q hnd N hmod (by rw [hd])
    haveI : Unique {j : Fin (p + 1) // good p Q j} :=
      ⟨⟨⟨j, hj⟩⟩, fun x => Subtype.ext (huniq x.1 x.2)⟩
    rw [Nat.card_unique]; simp
  have hdiv : ∑ Q' ∈ redForms_hz N, wt (Q'.smul (p : ℤ)) *
      (Nat.card {j : Fin (p + 1) // good p (Q'.smul (p : ℤ)) j} : ℚ) =
      ∑ Q' ∈ redForms_hz N, wt Q' *
        (((if (p : ℤ) ∣ N then (if QForm.Dvd (p : ℤ) Q' then (p : ℤ) + 1 else 1)
          else 1 + kronSym (-N) p : ℤ)) : ℚ) := by
    refine Finset.sum_congr rfl fun Q' hQ' => ?_
    obtain ⟨-, hd⟩ := (mem_redForms_hz hN).1 hQ'
    obtain ⟨h1, -⟩ := (mem_redForms_hz hN).1 hQ'
    have := card_good_smul_two' p hp2 Q'
    rw [wt_smul hP, ← hd]
    congr 1
    rw [← this]; simp
  rw [hcard1, hdiv] at hec
  have hS : ∑ Q' ∈ redForms_hz N, wt (Q'.smul (p : ℤ)) = hurwitz N := by
    rw [hHN]; exact Finset.sum_congr rfl fun Q' _ => wt_smul hP Q'
  have hHsplit : hurwitz ((p : ℤ) ^ 2 * N) = A + hurwitz N := by
    rw [hH, split, ← hS]
  rw [← hHN] at hec
  have hsumN : ∑ Q' ∈ redForms_hz N, wt Q' = hurwitz N := hHN.symm
  by_cases hpN : (p : ℤ) ∣ N
  · have hJ : kronSym (-N) p = 0 := kronSym_eq_zero_of_dvd p hp N hpN
    have hdsum : ∑ Q' ∈ (redForms_hz N).filter (QForm.Dvd (p : ℤ)), wt Q' =
        if (p : ℤ) ^ 2 ∣ N then hurwitz (N / (p : ℤ) ^ 2) else 0 := by
      split_ifs with h2
      · obtain ⟨D, hD⟩ := h2
        have hD0 : 0 < D := by
          rw [hD] at hN; exact pos_of_mul_pos_right hN hP2.le
        have hND : N / (p : ℤ) ^ 2 = D := by rw [hD]; exact Int.mul_ediv_cancel_left _ hP2.ne'
        have := sum_dvd_smul hP hD0 wt
        rw [← hD] at this
        rw [hND, hurwitz_eq_sum_hz _ hD0, this]
        exact Finset.sum_congr rfl fun Q' _ => wt_smul hP Q'
      · apply Finset.sum_eq_zero
        intro Q' hQ'
        exfalso
        rw [Finset.mem_filter] at hQ'
        obtain ⟨hQ', hdv⟩ := hQ'
        obtain ⟨Q0, hQ0⟩ := QForm.dvd_iff.1 hdv
        obtain ⟨-, hd⟩ := (mem_redForms_hz hN).1 hQ'
        apply h2
        refine ⟨Q0.disc, ?_⟩
        rw [← hd, hQ0, QForm.smul_disc]
    have hexp : ∑ Q' ∈ redForms_hz N, wt Q' *
        (((if (p : ℤ) ∣ N then (if QForm.Dvd (p : ℤ) Q' then (p : ℤ) + 1 else 1)
          else 1 + kronSym (-N) p : ℤ)) : ℚ) =
        hurwitz N + (p : ℚ) * ∑ Q' ∈ (redForms_hz N).filter (QForm.Dvd (p : ℤ)), wt Q' := by
      rw [Finset.sum_filter, Finset.mul_sum, ← hsumN, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Q' _ => ?_
      rw [ite_eq_left hpN]
      by_cases hd : QForm.Dvd (p : ℤ) Q'
      · simp only [ite_eq_left hd]; push_cast; ring
      · simp only [ite_eq_right hd]; push_cast; ring
    rw [hexp, hdsum] at hec
    rw [hHsplit, hJ, mul_ite, mul_zero] at *
    push_cast
    linarith
  · have hp2N : ¬ (p : ℤ) ^ 2 ∣ N := fun h => hpN (dvd_trans (dvd_pow_self _ two_ne_zero) h)
    rw [ite_eq_right hp2N, hHsplit]
    have : ∑ Q' ∈ redForms_hz N, wt Q' *
        (((if (p : ℤ) ∣ N then (if QForm.Dvd (p : ℤ) Q' then (p : ℤ) + 1 else 1)
          else 1 + kronSym (-N) p : ℤ)) : ℚ) = (1 + (kronSym (-N) p : ℚ)) * hurwitz N := by
      rw [← hsumN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q' _ => ?_
      rw [ite_eq_right hpN]; push_cast; ring
    rw [this] at hec
    linarith
theorem heckeRel_two : HeckeRel 2 := fun N hN hmod => hecke_two_aux 2 Nat.prime_two rfl N hN hmod
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Arith.TowerPrim
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
theorem heckeRel_of_ne_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : HeckeRel p := by
  intro N hN _
  have := hurwitz_prime_sq_mul p hp hp2 N hN
  simpa [kronSym, hp2] using this
theorem hurwitzPrim_prime_sq_mul (p : ℕ) (hp : p.Prime) (Z : ℤ) (hZ : 0 < Z)
    (hmod : Z % 4 = 0 ∨ Z % 4 = 3) :
    hurwitzPrim ((p : ℤ) ^ 2 * Z) = ((p : ℚ) - kronSym (-Z) p) * hurwitzPrim Z := by
  have hH : HeckeRel p := by
    by_cases h2 : p = 2
    · subst h2; exact heckeRel_two
    · exact heckeRel_of_ne_two p hp h2
  exact prim_sq_mul_of_hecke p hp hH Z.toNat Z hZ (by omega) (Or.inr hmod)
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Arith.Tower
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
private lemma hurwitzPrim_eq_zero_ss (N : ℤ) (hN : N % 4 = 1 ∨ N % 4 = 2) : hurwitzPrim N = 0 := by
  unfold hurwitzPrim
  refine Finset.sum_eq_zero fun x hx => ?_
  exfalso
  simp only [Finset.mem_filter] at hx
  obtain ⟨-, -, hd, -⟩ := hx
  rcases Int.even_or_odd x.2.1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : N = 4 * (x.1 * x.2.2 - r * r) := by rw [← hd, hr]; ring
    omega
  · have : N = 4 * (x.1 * x.2.2 - r * r - r - 1) + 3 := by rw [← hd, hr]; ring
    omega
private lemma mod4_mul_sq_ss (p : ℕ) (hp : p.Prime) (Y : ℤ) (h : Y % 4 = 0 ∨ Y % 4 = 3) :
    ((p : ℤ) ^ 2 * Y) % 4 = 0 ∨ ((p : ℤ) ^ 2 * Y) % 4 = 3 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · subst h2; push_cast; omega
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, (p : ℤ) = 2 * k + 1 := ⟨(p : ℤ) / 2, by omega⟩
    have : (p : ℤ) ^ 2 * Y = 4 * ((k ^ 2 + k) * Y) + Y := by rw [hk]; ring
    omega
private lemma div_pow_ss (D m P : ℤ) (j : ℕ) (hm : 0 < m) (hP : 0 < P) (h1 : m ^ 2 ∣ D)
    (h2 : P ^ (2 * j) ∣ D / m ^ 2) : (P ^ j * m) ^ 2 ∣ D ∧ D / (P ^ j * m) ^ 2 = D / m ^ 2 / P ^ (2 * j) := by
  obtain ⟨X, hX⟩ := h1
  have hX' : D / m ^ 2 = X := by rw [hX]; exact Int.mul_ediv_cancel_left _ (by positivity)
  rw [hX'] at h2 ⊢
  obtain ⟨Z, hZ⟩ := h2
  have hD : D = (P ^ j * m) ^ 2 * Z := by rw [hX, hZ]; ring
  have hZ' : X / P ^ (2 * j) = Z := by rw [hZ]; exact Int.mul_ediv_cancel_left _ (by positivity)
  refine ⟨⟨Z, hD⟩, ?_⟩
  rw [hZ', hD]; exact Int.mul_ediv_cancel_left _ (by positivity)
private lemma div_pow_rev_ss (D m P : ℤ) (j : ℕ) (hm : 0 < m) (h : (P ^ j * m) ^ 2 ∣ D) :
    m ^ 2 ∣ D ∧ P ^ (2 * j) ∣ D / m ^ 2 := by
  obtain ⟨Z, hZ⟩ := h
  have hD : D = m ^ 2 * (P ^ (2 * j) * Z) := by rw [hZ]; ring
  refine ⟨⟨_, hD⟩, ?_⟩
  rw [hD, Int.mul_ediv_cancel_left _ (by positivity)]
  exact dvd_mul_right _ _
private lemma pow_mul_inj_ss (P : ℤ) (hP : 1 < P) : ∀ (j j' : ℕ) (m m' : ℤ), ¬ P ∣ m → ¬ P ∣ m' →
    P ^ j * m = P ^ j' * m' → j = j' ∧ m = m' := by
  have hP0 : P ≠ 0 := by omega
  intro j
  induction j with
  | zero =>
    intro j' m m' hm hm' h
    cases j' with
    | zero => simpa using h
    | succ j' =>
      exfalso; apply hm
      simp only [pow_zero, one_mul] at h
      rw [h, pow_succ]; exact ⟨P ^ j' * m', by ring⟩
  | succ j ih =>
    intro j' m m' hm hm' h
    cases j' with
    | zero =>
      exfalso; apply hm'
      simp only [pow_zero, one_mul] at h
      rw [← h, pow_succ]; exact ⟨P ^ j * m, by ring⟩
    | succ j' =>
      have : P ^ j * m = P ^ j' * m' := by
        apply mul_left_cancel₀ hP0
        calc P * (P ^ j * m) = P ^ (j + 1) * m := by ring
          _ = P ^ (j' + 1) * m' := h
          _ = P * (P ^ j' * m') := by ring
      obtain ⟨h1, h2⟩ := ih j' m m' hm hm' this
      exact ⟨by omega, h2⟩
private lemma phi_pow_ss (p : ℕ) (hp : p.Prime) (D : ℤ) (φ : ℤ → ℚ)
    (hφ : ∀ f : ℤ, 0 < f → ((p : ℤ) * f) ^ 2 ∣ D → (D / ((p : ℤ) * f) ^ 2) % 4 = 0 ∨ (D / ((p : ℤ) * f) ^ 2) % 4 = 3 →
      φ ((p : ℤ) * f) = φ f) :
    ∀ (j : ℕ) (m : ℤ), 0 < m → ((p : ℤ) ^ j * m) ^ 2 ∣ D →
      (D / ((p : ℤ) ^ j * m) ^ 2) % 4 = 0 ∨ (D / ((p : ℤ) ^ j * m) ^ 2) % 4 = 3 →
      φ ((p : ℤ) ^ j * m) = φ m := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  intro j
  induction j with
  | zero => intro m _ _ _; simp
  | succ j ih =>
    intro m hm hdvd hmod
    have hpow : (p : ℤ) ^ (j + 1) * m = p * ((p : ℤ) ^ j * m) := by ring
    rw [hpow] at hdvd hmod ⊢
    have hf : 0 < (p : ℤ) ^ j * m := by positivity
    rw [hφ _ hf hdvd hmod]
    apply ih m hm
    · exact dvd_trans ⟨(p : ℤ) ^ 2, by ring⟩ hdvd
    · obtain ⟨Y, hY⟩ := hdvd
      have e1 : D / ((p : ℤ) * ((p : ℤ) ^ j * m)) ^ 2 = Y := by
        rw [hY]; exact Int.mul_ediv_cancel_left _ (by positivity)
      have e2 : D / ((p : ℤ) ^ j * m) ^ 2 = (p : ℤ) ^ 2 * Y := by
        rw [hY, show ((p : ℤ) * ((p : ℤ) ^ j * m)) ^ 2 * Y = ((p : ℤ) ^ j * m) ^ 2 * ((p : ℤ) ^ 2 * Y) by ring]
        exact Int.mul_ediv_cancel_left _ (by positivity)
      rw [e1] at hmod
      rw [e2]
      exact mod4_mul_sq_ss p hp Y hmod
private lemma le_pow_ss (p : ℕ) (hp : p.Prime) (j : ℕ) : (j : ℤ) ≤ (p : ℤ) ^ (2 * j) := by
  have h1 : j < p ^ j := Nat.lt_pow_self hp.one_lt
  have h2 : p ^ j ≤ p ^ (2 * j) := Nat.pow_le_pow_right hp.pos (by omega)
  exact_mod_cast (h1.trans_le h2).le
private lemma le_of_sq_dvd_ss (D f : ℤ) (hD : 0 < D) (hf : 0 < f) (h : f ^ 2 ∣ D) : f ≤ D := by
  have := Int.le_of_dvd hD h
  nlinarith
private lemma claim1_ss (p : ℕ) (hp : p.Prime) (D : ℤ) (hD : 0 < D) (φ : ℤ → ℚ)
    (hφ : ∀ f : ℤ, 0 < f → ((p : ℤ) * f) ^ 2 ∣ D → (D / ((p : ℤ) * f) ^ 2) % 4 = 0 ∨ (D / ((p : ℤ) * f) ^ 2) % 4 = 3 →
      φ ((p : ℤ) * f) = φ f) :
    ∑ f ∈ Icc (1 : ℤ) D with ((p : ℤ) * f) ^ 2 ∣ D, hurwitzPrim (D / ((p : ℤ) * f) ^ 2) * φ f =
      ∑ g ∈ ((Icc (1 : ℤ) D).filter (fun g => g ^ 2 ∣ D)) with (p : ℤ) ∣ g, hurwitzPrim (D / g ^ 2) * φ g := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  refine Finset.sum_bij (fun f _ => (p : ℤ) * f) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_Icc] at hf ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hf
    have h4 := le_of_sq_dvd_ss D _ hD (by positivity) h3
    refine ⟨⟨⟨by nlinarith, h4⟩, h3⟩, dvd_mul_right _ _⟩
  · intro a _ b _ h
    exact mul_left_cancel₀ hp0.ne' h
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_Icc] at hg
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨f, rfl⟩⟩ := hg
    have hf : 0 < f := by
      by_contra hc; push Not at hc; nlinarith
    refine ⟨f, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by nlinarith⟩, h3⟩
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_Icc] at hf
    obtain ⟨⟨h1, h2⟩, h3⟩ := hf
    by_cases hc : (D / ((p : ℤ) * f) ^ 2) % 4 = 0 ∨ (D / ((p : ℤ) * f) ^ 2) % 4 = 3
    · rw [hφ f (by omega) h3 hc]
    · rw [hurwitzPrim_eq_zero_ss _ (by omega)]; simp
private lemma claim2_ss (p : ℕ) (hp : p.Prime) (D : ℤ) (hD : 0 < D) (φ : ℤ → ℚ)
    (hφ : ∀ f : ℤ, 0 < f → ((p : ℤ) * f) ^ 2 ∣ D → (D / ((p : ℤ) * f) ^ 2) % 4 = 0 ∨ (D / ((p : ℤ) * f) ^ 2) % 4 = 3 →
      φ ((p : ℤ) * f) = φ f) :
    ∑ g ∈ ((Icc (1 : ℤ) D).filter (fun g => g ^ 2 ∣ D)) with (p : ℤ) ∣ g, hurwitzPrim (D / g ^ 2) * φ g =
      ∑ m ∈ (Icc (1 : ℤ) D) with m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m,
        φ m * ∑ j ∈ Finset.Icc 1 (D / m ^ 2).toNat with (p : ℤ) ^ (2 * j) ∣ D / m ^ 2,
          hurwitzPrim (D / m ^ 2 / (p : ℤ) ^ (2 * j)) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hphi := phi_pow_ss p hp D φ hφ
  have e : ∑ m ∈ (Icc (1 : ℤ) D) with m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m,
        φ m * ∑ j ∈ Finset.Icc 1 (D / m ^ 2).toNat with (p : ℤ) ^ (2 * j) ∣ D / m ^ 2,
          hurwitzPrim (D / m ^ 2 / (p : ℤ) ^ (2 * j)) =
      ∑ x ∈ ((Icc (1 : ℤ) D).filter (fun m => m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m)).sigma
          (fun m => (Finset.Icc 1 (D / m ^ 2).toNat).filter (fun j => (p : ℤ) ^ (2 * j) ∣ D / m ^ 2)),
        φ x.1 * hurwitzPrim (D / x.1 ^ 2 / (p : ℤ) ^ (2 * x.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  rw [e]
  symm
  refine Finset.sum_bij (fun x _ => (p : ℤ) ^ x.2 * x.1) ?_ ?_ ?_ ?_
  · rintro ⟨m, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨⟨hm1, hmD⟩, hm2, hpm⟩, ⟨hj1, hj2⟩, hj3⟩ := hx
    obtain ⟨h1, -⟩ := div_pow_ss D m p j hm1 hp0 hm2 hj3
    have hj0 : 1 ≤ j := hj1
    have hpos : 0 < (p : ℤ) ^ j * m := by positivity
    have hle := le_of_sq_dvd_ss D _ hD hpos h1
    refine ⟨⟨⟨by omega, hle⟩, h1⟩, ?_⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ]
    exact ⟨(p : ℤ) ^ j' * m, by ring⟩
  · rintro ⟨m, j⟩ hx ⟨m', j'⟩ hx' h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx hx'
    obtain ⟨h1, h2⟩ := pow_mul_inj_ss p hp1 j j' m m' hx.1.2.2 hx'.1.2.2 h
    subst h1; subst h2; rfl
  · intro g hg
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hg ⊢
    obtain ⟨⟨⟨hg1, hgD⟩, hg2⟩, hpg⟩ := hg
    obtain ⟨n, hn⟩ : ∃ n : ℕ, g = n := ⟨g.toNat, by omega⟩
    subst hn
    obtain ⟨e, n', hn', hen⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by omega) p hp.ne_one
    have hgz : ((n : ℕ) : ℤ) = (p : ℤ) ^ e * (n' : ℤ) := by rw [hen]; push_cast; ring
    have hn'pos : 0 < (n' : ℤ) := by
      have : n' ≠ 0 := by rintro rfl; omega
      exact_mod_cast Nat.pos_of_ne_zero this
    have hn'p : ¬ (p : ℤ) ∣ (n' : ℤ) := by exact_mod_cast hn'
    have he1 : 1 ≤ e := by
      by_contra hc
      have : e = 0 := by omega
      subst this
      apply hn'p; simpa [hgz] using hpg
    have hdiv : ((p : ℤ) ^ e * (n' : ℤ)) ^ 2 ∣ D := by rw [← hgz]; exact hg2
    obtain ⟨h1, h2⟩ := div_pow_rev_ss D (n' : ℤ) p e hn'pos hdiv
    have hX : 0 < D / (n' : ℤ) ^ 2 := Int.ediv_pos_of_pos_of_dvd hD (by positivity) h1
    have hle1 := le_of_sq_dvd_ss D _ hD hn'pos h1
    have hle2 : (e : ℤ) ≤ D / (n' : ℤ) ^ 2 :=
      (le_pow_ss p hp e).trans (Int.le_of_dvd hX h2)
    refine ⟨⟨(n' : ℤ), e⟩, ⟨⟨⟨by show 1 ≤ (n' : ℤ); omega, hle1⟩, h1, hn'p⟩, ⟨he1, ?_⟩, h2⟩, hgz.symm⟩
    show e ≤ (D / (n' : ℤ) ^ 2).toNat
    omega
  · rintro ⟨m, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨hm1, hmD⟩, hm2, hpm⟩, ⟨hj1, hj2⟩, hj3⟩ := hx
    obtain ⟨h1, h4⟩ := div_pow_ss D m p j (by omega) hp0 hm2 hj3
    show φ m * hurwitzPrim (D / m ^ 2 / (p : ℤ) ^ (2 * j)) = hurwitzPrim (D / ((p : ℤ) ^ j * m) ^ 2) * φ ((p : ℤ) ^ j * m)
    rw [h4]
    by_cases hc : (D / m ^ 2 / (p : ℤ) ^ (2 * j)) % 4 = 0 ∨ (D / m ^ 2 / (p : ℤ) ^ (2 * j)) % 4 = 3
    · rw [hphi j m (by omega) h1 (by rw [h4]; exact hc), mul_comm]
    · rw [hurwitzPrim_eq_zero_ss _ (by omega)]; simp
theorem sum_sub_eq_sum_towerP (p : ℕ) (hp : p.Prime) (D : ℤ) (hD : 0 < D) (φ : ℤ → ℚ)
    (hφ : ∀ f : ℤ, 0 < f → ((p : ℤ) * f) ^ 2 ∣ D → (D / ((p : ℤ) * f) ^ 2) % 4 = 0 ∨ (D / ((p : ℤ) * f) ^ 2) % 4 = 3 →
      φ ((p : ℤ) * f) = φ f) :
    ∑ f ∈ Icc (1 : ℤ) D with f ^ 2 ∣ D, hurwitzPrim (D / f ^ 2) * φ f -
        (p : ℚ) * ∑ f ∈ Icc (1 : ℤ) D with ((p : ℤ) * f) ^ 2 ∣ D, hurwitzPrim (D / ((p : ℤ) * f) ^ 2) * φ f =
      ∑ m ∈ Icc (1 : ℤ) D with m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m, φ m * towerP p (D / m ^ 2) := by
  rw [claim1_ss p hp D hD φ hφ]
  have hsplit := Finset.sum_filter_add_sum_filter_not ((Icc (1 : ℤ) D).filter (fun g => g ^ 2 ∣ D))
    (fun g => (p : ℤ) ∣ g) (fun g => hurwitzPrim (D / g ^ 2) * φ g)
  have hS1 : ((Icc (1 : ℤ) D).filter (fun g => g ^ 2 ∣ D)).filter (fun g => ¬ (p : ℤ) ∣ g) =
      (Icc (1 : ℤ) D).filter (fun m => m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m) := by
    rw [Finset.filter_filter]
  rw [hS1] at hsplit
  have hc2 := claim2_ss p hp D hD φ hφ
  have hR : ∑ m ∈ (Icc (1 : ℤ) D).filter (fun m => m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m), φ m * towerP p (D / m ^ 2) =
      ∑ m ∈ (Icc (1 : ℤ) D).filter (fun m => m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m), hurwitzPrim (D / m ^ 2) * φ m +
      (1 - (p : ℚ)) * ∑ m ∈ (Icc (1 : ℤ) D) with m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m,
        φ m * ∑ j ∈ Finset.Icc 1 (D / m ^ 2).toNat with (p : ℤ) ^ (2 * j) ∣ D / m ^ 2,
          hurwitzPrim (D / m ^ 2 / (p : ℤ) ^ (2 * j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold towerP
    ring
  rw [hR, ← hc2, ← hsplit]
  ring
private lemma kronSym_eq_zero_ss (p : ℕ) (hp : p.Prime) (d : ℤ) (h : (p : ℤ) ∣ d) : kronSym d p = 0 := by
  unfold kronSym
  by_cases h2 : p = 2
  · subst h2; rw [ite_eq_left rfl, ite_eq_left (by exact_mod_cast h)]
  · rw [ite_eq_right h2]
    haveI : NeZero p := ⟨hp.ne_zero⟩
    rw [jacobiSym.eq_zero_iff_not_coprime]
    simp only [ne_eq, not_not]
    intro h1
    have := Int.dvd_gcd h (dvd_refl (p : ℤ))
    rw [h1] at this
    have h4 : p ∣ 1 := by exact_mod_cast this
    exact hp.one_lt.ne' (Nat.dvd_one.1 h4)
private lemma tower_sum_ss (p : ℕ) (hp : p.Prime) (Z : ℤ) (hZ : 0 < Z) :
    ∑ j ∈ Finset.Icc 1 ((p : ℤ) ^ 2 * Z).toNat with (p : ℤ) ^ (2 * j) ∣ (p : ℤ) ^ 2 * Z,
        hurwitzPrim ((p : ℤ) ^ 2 * Z / (p : ℤ) ^ (2 * j)) =
      hurwitzPrim Z + ∑ j ∈ Finset.Icc 1 Z.toNat with (p : ℤ) ^ (2 * j) ∣ Z, hurwitzPrim (Z / (p : ℤ) ^ (2 * j)) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hset : (Finset.Icc 1 ((p : ℤ) ^ 2 * Z).toNat).filter (fun j => (p : ℤ) ^ (2 * j) ∣ (p : ℤ) ^ 2 * Z) =
      insert 1 (((Finset.Icc 1 Z.toNat).filter (fun j => (p : ℤ) ^ (2 * j) ∣ Z)).image (· + 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hj3⟩
      by_cases hj : j = 1
      · exact Or.inl hj
      · right
        refine ⟨j - 1, ⟨⟨by omega, ?_⟩, ?_⟩, by omega⟩
        · have hdv : (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * (j - 1)) ∣ (p : ℤ) ^ 2 * Z := by
            rw [← pow_add]; convert hj3 using 2; omega
          have := Int.le_of_dvd hZ ((mul_dvd_mul_iff_left (by positivity)).1 hdv)
          have h5 := le_pow_ss p hp (j - 1)
          omega
        · have hdv : (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * (j - 1)) ∣ (p : ℤ) ^ 2 * Z := by
            rw [← pow_add]; convert hj3 using 2; omega
          exact (mul_dvd_mul_iff_left (by positivity)).1 hdv
    · rintro (rfl | ⟨j', ⟨⟨hj1, hj2⟩, hj3⟩, rfl⟩)
      · refine ⟨⟨le_refl _, ?_⟩, by norm_num⟩
        have : 1 ≤ (p : ℤ) ^ 2 * Z := by nlinarith
        omega
      · refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have h4 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
          have h6 : Z + 1 ≤ (p : ℤ) ^ 2 * Z := by nlinarith [mul_le_mul_of_nonneg_right h4 hZ.le]
          omega
        · have : (p : ℤ) ^ (2 * (j' + 1)) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * j') := by rw [← pow_add]; congr 1; ring
          rw [this]; exact mul_dvd_mul_left _ hj3
  rw [hset, Finset.sum_insert, Finset.sum_image]
  · congr 1
    · rw [show (p : ℤ) ^ (2 * 1) = (p : ℤ) ^ 2 by norm_num]
      rw [Int.mul_ediv_cancel_left _ (by positivity)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have : (p : ℤ) ^ (2 * (j + 1)) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * j) := by rw [← pow_add]; congr 1; ring
      obtain ⟨W, hW⟩ := (Finset.mem_filter.1 hj).2
      rw [this, hW, show (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * j) * W) = ((p : ℤ) ^ 2 * (p : ℤ) ^ (2 * j)) * W by ring,
        Int.mul_ediv_cancel_left _ (by positivity), Int.mul_ediv_cancel_left _ (by positivity)]
  · intro a _ b _ h; simpa using h
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, not_exists, not_and]
    intro x hx; omega
private lemma towerP_sq_ss (p : ℕ) (hp : p.Prime) (Z : ℤ) (hZ : 0 < Z) :
    towerP p ((p : ℤ) ^ 2 * Z) = towerP p Z + hurwitzPrim ((p : ℤ) ^ 2 * Z) - p * hurwitzPrim Z := by
  unfold towerP
  rw [tower_sum_ss p hp Z hZ]
  ring
private lemma towerP_sq_of_dvd_ss (p : ℕ) (hp : p.Prime) (Z : ℤ) (hZ : 0 < Z) (hpZ : (p : ℤ) ∣ Z)
    (h2 : p = 2 → Z % 4 = 0) : towerP p ((p : ℤ) ^ 2 * Z) = towerP p Z := by
  rw [towerP_sq_ss p hp Z hZ]
  by_cases hm : Z % 4 = 0 ∨ Z % 4 = 3
  · rw [hurwitzPrim_prime_sq_mul p hp Z hZ hm, kronSym_eq_zero_ss p hp (-Z) (by simpa using hpZ)]
    push_cast; ring
  · have hp2 : p ≠ 2 := fun h => hm (Or.inl (h2 h))
    have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    have hz : hurwitzPrim Z = 0 := hurwitzPrim_eq_zero_ss Z (by omega)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (p : ℤ) = 2 * k + 1 := ⟨(p : ℤ) / 2, by omega⟩
    have : (p : ℤ) ^ 2 * Z = 4 * ((k ^ 2 + k) * Z) + Z := by rw [hk]; ring
    have hz2 : hurwitzPrim ((p : ℤ) ^ 2 * Z) = 0 := hurwitzPrim_eq_zero_ss _ (by omega)
    rw [hz, hz2]; ring
private lemma towerP_bound_ss (p : ℕ) (hp : p.Prime) (c : ℤ) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) :
    ∀ k : ℕ, 4 ≤ k → towerP p (c * (p : ℤ) ^ k) = towerP p (c * (p : ℤ) ^ (k - 2)) := by
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have e : c * (p : ℤ) ^ (k' + 2) = (p : ℤ) ^ 2 * (c * (p : ℤ) ^ k') := by ring
  simp only [Nat.add_sub_cancel]
  rw [e]
  apply towerP_sq_of_dvd_ss p hp _ (by positivity)
  · exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
  · intro h2; subst h2
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 2 := ⟨k' - 2, by omega⟩
    have : c * ((2 : ℕ) : ℤ) ^ (k'' + 2) = 4 * (c * 2 ^ k'') := by push_cast; ring
    omega
private lemma decomp_ss (p : ℕ) (hp : p.Prime) (t : ℤ) (ht : t ≠ 0) :
    ∃ (a : ℕ) (t' : ℤ), t = (p : ℤ) ^ a * t' ∧ ¬ (p : ℤ) ∣ t' := by
  obtain ⟨a, u, hu, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := t.natAbs) (by omega) p hp.ne_one
  have hu' : ¬ (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast hu
  have h' : (t.natAbs : ℤ) = (p : ℤ) ^ a * u := by rw [h]; push_cast; ring
  rcases Int.natAbs_eq t with h1 | h1
  · exact ⟨a, u, by rw [h1, h'] <;> ring, hu'⟩
  · refine ⟨a, -(u : ℤ), ?_, by rwa [dvd_neg]⟩
    rw [h1, h']; ring_nf
private lemma odd_sq_mod8_ss (x : ℤ) (h : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u + 1 := ⟨x / 2, by omega⟩
  obtain ⟨v, hv⟩ := Int.even_mul_succ_self u
  have : (2 * u + 1) ^ 2 = 4 * (u * (u + 1)) + 1 := by ring
  omega
private lemma tower_bottom_ss (p : ℕ) (hp : p.Prime) (Y : ℤ) (hY : 0 < Y) (hpY : ¬ (p : ℤ) ∣ Y)
    (hk : kronSym (-Y) p = 1) (hd : p = 2 → Y % 4 = 3) : towerP p ((p : ℤ) ^ 2 * Y) = 0 := by
  have hT : towerP p Y = hurwitzPrim Y := by
    unfold towerP
    have : (Finset.Icc 1 Y.toNat).filter (fun j => (p : ℤ) ^ (2 * j) ∣ Y) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro hj hdv
      apply hpY
      refine dvd_trans ?_ hdv
      exact dvd_pow_self _ (by omega)
    rw [this]; simp
  rw [towerP_sq_ss p hp Y hY, hT]
  by_cases hm : Y % 4 = 0 ∨ Y % 4 = 3
  · rw [hurwitzPrim_prime_sq_mul p hp Y hY hm, hk]
    push_cast; ring
  · have hp2 : p ≠ 2 := fun h => hm (Or.inr (hd h))
    have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    have hz : hurwitzPrim Y = 0 := hurwitzPrim_eq_zero_ss Y (by omega)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (p : ℤ) = 2 * k + 1 := ⟨(p : ℤ) / 2, by omega⟩
    have : (p : ℤ) ^ 2 * Y = 4 * ((k ^ 2 + k) * Y) + Y := by rw [hk]; ring
    have hz2 : hurwitzPrim ((p : ℤ) ^ 2 * Y) = 0 := hurwitzPrim_eq_zero_ss _ (by omega)
    rw [hz, hz2]; ring
private lemma tower_pow_ss (p : ℕ) (hp : p.Prime) (Y : ℤ) (hY : 0 < Y) :
    ∀ a : ℕ, 1 ≤ a → towerP p ((p : ℤ) ^ (2 * a) * Y) = towerP p ((p : ℤ) ^ 2 * Y) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => rfl
  | succ a ha ih =>
    rw [← ih]
    have e : (p : ℤ) ^ (2 * (a + 1)) * Y = (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * a) * Y) := by ring
    rw [e]
    apply towerP_sq_of_dvd_ss p hp _ (by positivity)
    · exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
    · intro h2; subst h2
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have : ((2 : ℕ) : ℤ) ^ (2 * (b + 1)) * Y = 4 * (((2 : ℕ) : ℤ) ^ (2 * b) * Y) := by push_cast; ring
      omega
theorem towerP_eq_zero (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (hpt : (p : ℤ) ∣ t)
    (ht0 : t ≠ 0) (h1 : t ^ 2 ≠ (p : ℤ) ^ n) (h2 : t ^ 2 ≠ 2 * (p : ℤ) ^ n)
    (h3 : t ^ 2 ≠ 3 * (p : ℤ) ^ n) (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) (m : ℤ) (hm : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) (hmD : m ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2) :
    towerP p ((4 * (p : ℤ) ^ n - t ^ 2) / m ^ 2) = 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨a, t', ht, ht'⟩ := decomp_ss p hp t ht0
  have ha1 : 1 ≤ a := by
    by_contra hc
    have : a = 0 := by omega
    subst this
    apply ht'; simpa [ht] using hpt
  have ht'0 : t' ≠ 0 := by rintro rfl; apply ht0; rw [ht]; ring
  have hpn : 0 < (p : ℤ) ^ n := by positivity
  have h2a : 2 * a < n := by
    by_contra hc
    push Not at hc
    obtain ⟨r, hr⟩ : ∃ r, 2 * a = n + r := ⟨2 * a - n, by omega⟩
    have hts : t ^ 2 = (p : ℤ) ^ n * ((p : ℤ) ^ r * t' ^ 2) := by
      rw [ht, show (p : ℤ) ^ a * t' = (p : ℤ) ^ a * t' from rfl, mul_pow, ← pow_mul, mul_comm a 2, hr, pow_add]; ring
    have hspos : 0 < (p : ℤ) ^ r * t' ^ 2 := by positivity
    have hs4 : (p : ℤ) ^ r * t' ^ 2 < 4 := by
      by_contra hge
      push Not at hge
      nlinarith [mul_le_mul_of_nonneg_left hge hpn.le]
    have : (p : ℤ) ^ r * t' ^ 2 = 1 ∨ (p : ℤ) ^ r * t' ^ 2 = 2 ∨ (p : ℤ) ^ r * t' ^ 2 = 3 := by omega
    rcases this with h | h | h
    · exact h1 (by rw [hts, h]; ring)
    · exact h2 (by rw [hts, h]; ring)
    · exact h3 (by rw [hts, h]; ring)
  obtain ⟨r, hr⟩ : ∃ r, n = 2 * a + r := ⟨n - 2 * a, by omega⟩
  have hr1 : 1 ≤ r := by omega
  have hD : 4 * (p : ℤ) ^ n - t ^ 2 = (p : ℤ) ^ (2 * a) * (4 * (p : ℤ) ^ r - t' ^ 2) := by
    rw [ht, hr]; ring
  have hcop : IsCoprime (m ^ 2) ((p : ℤ) ^ (2 * a)) :=
    (((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 hpm).symm).pow
  rw [hD] at hmD hpos
  obtain ⟨Y, hY⟩ := hcop.dvd_of_dvd_mul_left hmD
  have hD2 : (p : ℤ) ^ (2 * a) * (4 * (p : ℤ) ^ r - t' ^ 2) = m ^ 2 * ((p : ℤ) ^ (2 * a) * Y) := by
    rw [hY]; ring
  rw [hD, hD2, Int.mul_ediv_cancel_left _ (by positivity)]
  rw [hD2] at hpos
  have hYpos : 0 < Y := by
    by_contra hc
    push Not at hc
    have : 0 ≤ m ^ 2 * (p : ℤ) ^ (2 * a) := by positivity
    nlinarith [mul_nonpos_of_nonneg_of_nonpos this hc]
  have hkey : m ^ 2 * Y + t' ^ 2 = 4 * (p : ℤ) ^ r := by linarith
  have hpY : ¬ (p : ℤ) ∣ Y := by
    rintro ⟨w, hw⟩
    apply ht'
    have h4 : (p : ℤ) ∣ t' ^ 2 := by
      have : t' ^ 2 = 4 * (p : ℤ) ^ r - m ^ 2 * Y := by linarith
      rw [this, hw]
      refine dvd_sub (Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _) ⟨m ^ 2 * w, by ring⟩
    exact hpZ.dvd_of_dvd_pow h4
  rw [tower_pow_ss p hp Y hYpos a ha1]
  rcases hp.eq_two_or_odd with h2p | hodd
  · have hm2 : m % 2 = 1 := by
      have : ¬ (2 : ℤ) ∣ m := by simpa [h2p] using hpm
      omega
    have ht2 : t' % 2 = 1 := by
      have : ¬ (2 : ℤ) ∣ t' := by simpa [h2p] using ht'
      omega
    have hm8 := odd_sq_mod8_ss m hm2
    have ht8 := odd_sq_mod8_ss t' ht2
    have h4r : 4 * (p : ℤ) ^ r % 8 = 0 := by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [h2p, pow_succ]; push_cast; omega
    obtain ⟨k, hk⟩ : ∃ k, m ^ 2 = 8 * k + 1 := ⟨m ^ 2 / 8, by omega⟩
    have e : m ^ 2 * Y = 8 * (k * Y) + Y := by rw [hk]; ring
    have hY8 : Y % 8 = 7 := by omega
    apply tower_bottom_ss p hp Y hYpos hpY
    · unfold kronSym
      rw [ite_eq_left h2p, ite_eq_right (by omega), ite_eq_left (Or.inl (by omega))]
    · intro _; omega
  · have hp2 : p ≠ 2 := by omega
    apply tower_bottom_ss p hp Y hYpos hpY
    · unfold kronSym
      rw [ite_eq_right hp2]
      have hcm : IsCoprime m (p : ℤ) := ((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 hpm).symm
      have hg : Int.gcd m (p : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.1 hcm
      have hcm2 : IsCoprime t' (p : ℤ) := ((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 ht').symm
      have hg2 : Int.gcd t' (p : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.1 hcm2
      have e1 : jacobiSym (-Y * m ^ 2) p = jacobiSym (t' ^ 2) p := by
        apply jacobiSym.mod_left'
        have : (-Y * m ^ 2) ≡ t' ^ 2 [ZMOD (p : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          exact ⟨4 * (p : ℤ) ^ (r - 1), by
            obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            have e : (4 : ℤ) * (p : ℤ) ^ (r' + 1) = p * (4 * (p : ℤ) ^ r') := by ring
            linarith [hkey, e]⟩
        exact this
      rw [jacobiSym.mul_left, jacobiSym.sq_one' hg, jacobiSym.sq_one' hg2, mul_one] at e1
      exact e1
    · intro h; exact absurd h hp2
theorem exists_abs_towerP_le (p : ℕ) (hp : p.Prime) :
    ∃ C : ℝ, ∀ k : ℕ, ∀ c : ℤ, 1 ≤ c → c ≤ 4 → |(towerP p (c * (p : ℤ) ^ k) : ℝ)| ≤ C := by
  set Cq : ℚ := ∑ c ∈ Icc (1 : ℤ) 4, ∑ k ∈ Finset.range 4, |towerP p (c * (p : ℤ) ^ k)| with hCq
  refine ⟨(Cq : ℝ), fun k c hc1 hc4 => ?_⟩
  have key : ∀ k : ℕ, |towerP p (c * (p : ℤ) ^ k)| ≤ Cq := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · have h1 : |towerP p (c * (p : ℤ) ^ k)| ≤ ∑ k ∈ Finset.range 4, |towerP p (c * (p : ℤ) ^ k)| :=
          Finset.single_le_sum (f := fun k => |towerP p (c * (p : ℤ) ^ k)|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 hk)
        refine h1.trans ?_
        exact Finset.single_le_sum (f := fun c => ∑ k ∈ Finset.range 4, |towerP p (c * (p : ℤ) ^ k)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_Icc.2 ⟨hc1, hc4⟩)
      · rw [towerP_bound_ss p hp c hc1 hc4 k (by omega)]
        exact ih (k - 2) (by omega)
  have := key k
  rw [← Rat.cast_abs]
  exact_mod_cast this
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Arith.SSBound
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
theorem hurwitz_eq_zero_of_mod_ss (N : ℤ) (hN : N % 4 = 1 ∨ N % 4 = 2) : hurwitz N = 0 := by
  unfold hurwitz
  rw [ite_eq_right (by omega)]
  refine Finset.sum_eq_zero fun x hx => ?_
  exfalso
  simp only [Finset.mem_filter] at hx
  obtain ⟨-, -, hd⟩ := hx
  rcases Int.even_or_odd x.2.1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : N = 4 * (x.1 * x.2.2 - r * r) := by rw [← hd, hr]; ring
    omega
  · have : N = 4 * (x.1 * x.2.2 - r * r - r - 1) + 3 := by rw [← hd, hr]; ring
    omega
private theorem sum_hurwitzP_correction_ss (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          (p : ℚ) * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0) =
      if 2 ≤ n then (p : ℚ) * ∑ s ∈ Icc (-(2 * p ^ (n - 2) : ℤ)) (2 * p ^ (n - 2)),
        hurwitz (4 * (p : ℤ) ^ (n - 2) - s ^ 2) else 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  by_cases h2 : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [ite_eq_left h2]
    simp only [Nat.add_sub_cancel]
    set Q : ℤ := (p : ℤ) ^ m with hQ
    have hQpos : 0 < Q := by positivity
    have hq : (p : ℤ) ^ (m + 2) = (p : ℤ) ^ 2 * Q := by rw [hQ]; ring
    set g : ℤ → ℚ := fun t => (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 then
          p * hurwitz ((4 * (p : ℤ) ^ (m + 2) - t ^ 2) / (p : ℤ) ^ 2) else 0) with hg
    set f : ℤ → ℚ := fun s => hurwitz (4 * Q - s ^ 2) with hf
    have vanish : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → g t = 0 := by
      intro t ht
      have : ¬ (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 := by
        intro h
        apply ht
        have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 :=
          dvd_trans (dvd_pow_self _ two_ne_zero) h
        have h2' : (p : ℤ) ∣ 4 * (p : ℤ) ^ (m + 2) :=
          Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
        have h3 : (p : ℤ) ∣ t ^ 2 := (dvd_sub_right h2').1 h1
        exact hpZ.dvd_of_dvd_pow h3
      simp [hg, this]
    have key : ∀ s : ℤ, g (p * s) = (p : ℚ) * f s := by
      intro s
      have hd : 4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * s) ^ 2 = (p : ℤ) ^ 2 * (4 * Q - s ^ 2) := by
        rw [hq]; ring
      have hdiv : (4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * s) ^ 2) / (p : ℤ) ^ 2 = 4 * Q - s ^ 2 := by
        rw [hd]; exact Int.mul_ediv_cancel_left _ (by positivity)
      simp only [hg, hf]
      rw [ite_eq_left (by rw [hd]; exact dvd_mul_right _ _), hdiv]
    have hsub : (Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q)).image (fun s => (p : ℤ) * s) ⊆
        Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)) := by
      intro t ht
      simp only [mem_image, mem_Icc] at ht ⊢
      obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := ht
      push_cast
      rw [hq]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le, mul_le_mul_of_nonneg_left h2 hp0.le]
    have step1 : ∑ t ∈ Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)), g t =
        ∑ t ∈ (Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q)).image (fun s => (p : ℤ) * s), g t := by
      symm
      apply Finset.sum_subset hsub
      intro t ht hnot
      apply vanish
      intro hdvd
      obtain ⟨s, rfl⟩ := hdvd
      apply hnot
      simp only [mem_image, mem_Icc] at ht ⊢
      refine ⟨s, ?_, rfl⟩
      push_cast at ht
      rw [hq] at ht
      have h3 : (p : ℤ) ^ 2 * Q = (p : ℤ) * ((p : ℤ) * Q) := by ring
      rw [h3] at ht
      have h4 := ht.1
      have h5 := ht.2
      constructor
      · by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc hp0]
      · by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc hp0]
    have hinj : Function.Injective (fun s : ℤ => (p : ℤ) * s) := fun a b h =>
      mul_left_cancel₀ hp0.ne' h
    have step2 : ∑ s ∈ Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q), f s =
        ∑ s ∈ Icc (-(2 * Q)) (2 * Q), f s := by
      symm
      apply Finset.sum_subset
      · intro s hs
        simp only [mem_Icc] at hs ⊢
        have h1 : (1 : ℤ) ≤ p := by omega
        constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 hQpos.le]
      · intro s hs hnot
        simp only [mem_Icc, not_and_or, not_le] at hnot
        have : 4 * Q - s ^ 2 < 0 := by
          have habs : 2 * Q < |s| := by
            rcases hnot with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; exact h
          have hsq : (2 * Q) ^ 2 < s ^ 2 :=
            sq_lt_sq.2 (by rwa [abs_of_pos (by positivity)])
          nlinarith
        simp [hf, hurwitz_of_neg this]
    show ∑ t ∈ Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)), g t = _
    rw [step1, Finset.sum_image (fun a _ b _ h => hinj h)]
    simp only [key]
    rw [← Finset.mul_sum, step2]
  · have h1 : n = 1 := by omega
    subst h1
    rw [ite_eq_right h2]
    apply Finset.sum_eq_zero
    intro t _
    by_cases hd : (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ 1 - t ^ 2
    · rw [ite_eq_left hd]
      have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 - t ^ 2 := dvd_trans (dvd_pow_self _ two_ne_zero) hd
      have h2' : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      have h3 : (p : ℤ) ∣ t ^ 2 := (dvd_sub_right h2').1 h1
      obtain ⟨s, rfl⟩ := hpZ.dvd_of_dvd_pow h3
      have h4 : (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ 1 := by
        have : (p : ℤ) ^ 2 ∣ ((p : ℤ) * s) ^ 2 := by rw [mul_pow]; exact dvd_mul_right _ _
        exact (dvd_sub_left this).1 hd
      have h5 : (p : ℤ) ∣ 4 := by
        have : (p : ℤ) * p ∣ p * 4 := by
          have : (p : ℤ) ^ 2 = p * p := sq _
          rw [← this]; simpa [mul_comm] using h4
        exact (mul_dvd_mul_iff_left hp0.ne').1 this
      have h6 : p ∣ 4 := by exact_mod_cast h5
      have h7 : p = 2 := by
        have : p ∣ 2 ^ 2 := by simpa using h6
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this)
      subst h7
      have e : (4 * ((2 : ℕ) : ℤ) ^ 1 - (((2 : ℕ) : ℤ) * s) ^ 2) / ((2 : ℕ) : ℤ) ^ 2 = 2 - s ^ 2 := by
        push_cast
        rw [show (8 - (2 * s) ^ 2 : ℤ) = 4 * (2 - s ^ 2) by ring]
        exact Int.mul_ediv_cancel_left _ (by norm_num)
      rw [e, hurwitz_eq_zero_of_mod_ss, mul_zero]
      rcases Int.emod_two_eq_zero_or_one s with h | h
      · have : s ^ 2 % 4 = 0 := by
          obtain ⟨r, rfl⟩ : 2 ∣ s := Int.dvd_of_emod_eq_zero h
          ring_nf; omega
        omega
      · have : s ^ 2 % 4 = 1 := by
          obtain ⟨r, rfl⟩ : ∃ r, s = 2 * r + 1 := ⟨s / 2, by omega⟩
          ring_nf; omega
        omega
    · rw [ite_eq_right hd]
private theorem sum_hurwitzP_ss (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) =
      2 * (p : ℚ) ^ n := by
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
  have KH1 := sum_hurwitz_eq (p ^ n) hpn
  have hC := sum_hurwitzP_correction_ss p hp n hn
  have hS1 := maxDivSum_prime_pow p hp n hn
  push_cast at KH1
  have hsplit : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) =
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), hurwitz (4 * (p : ℤ) ^ n - t ^ 2) -
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          (p : ℚ) * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0) := by
    rw [← Finset.sum_sub_distrib]
    rfl
  rw [hsplit, hC, KH1]
  by_cases h2 : 2 ≤ n
  · rw [ite_eq_left h2] at hS1 ⊢
    have KH2 := sum_hurwitz_eq (p ^ (n - 2)) (Nat.one_le_pow _ _ hp.pos)
    push_cast at KH2
    rw [KH2]
    exact hS1
  · rw [ite_eq_right h2] at hS1 ⊢
    simpa using hS1
theorem ellN_eq_sum_ss (N : ℕ) [NeZero N] (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ) (hn : 2 ≤ n)
    (t : ℤ) (hpt : (p : ℤ) ∣ t) (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) :
    ellN N p n t = ∑ m ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with
        m ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 ∧ ¬ (p : ℤ) ∣ m,
      (fixN N (ordMat t (p ^ n) m) : ℚ) * towerP p ((4 * (p : ℤ) ^ n - t ^ 2) / m ^ 2) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpos' : 0 < 4 * ((p ^ n : ℕ) : ℤ) - t ^ 2 := by push_cast; exact hpos
  have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
    (Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 (by exact_mod_cast hpN)
  unfold ellN
  rw [ite_eq_left ⟨hpt, hn⟩, HNs_one_eq_sum N t (p ^ n) hpos', HNs_p_eq_sum N p hp hpN n hn t hpt hpos]
  push_cast
  have := sum_sub_eq_sum_towerP p hp (4 * (p : ℤ) ^ n - t ^ 2) hpos
    (fun f => (fixN N (ordMat t (p ^ n) f) : ℚ)) (by
      intro f hf hdvd hmod
      have := fixN_ordMat_mul N t (p ^ n) f p hf hp0 hcop hpos' (by push_cast; exact hdvd)
        (by push_cast; exact hmod)
      exact_mod_cast this)
  rw [← this]
theorem exc_arith_ss (p n : ℕ) (t : ℤ) (hE : t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n) :
    ∃ c : ℤ, 1 ≤ c ∧ c ≤ 4 ∧ 4 * (p : ℤ) ^ n - t ^ 2 = c * (p : ℤ) ^ n := by
  rcases hE with h | h | h | h
  · exact ⟨4, by norm_num, by norm_num, by rw [h]; ring⟩
  · exact ⟨3, by norm_num, by norm_num, by rw [h]; ring⟩
  · exact ⟨2, by norm_num, by norm_num, by rw [h]; ring⟩
  · exact ⟨1, by norm_num, by norm_num, by rw [h]; ring⟩
theorem exc_member_ss (p : ℕ) (hp : p.Prime) (n : ℕ) (c : ℤ) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (m : ℤ)
    (hm : 0 < m) (hpm : ¬ (p : ℤ) ∣ m) (hmD : m ^ 2 ∣ c * (p : ℤ) ^ n) :
    m ≤ 2 ∧ ∃ c' : ℤ, 1 ≤ c' ∧ c' ≤ 4 ∧ c * (p : ℤ) ^ n / m ^ 2 = c' * (p : ℤ) ^ n := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime (m ^ 2) ((p : ℤ) ^ n) :=
    (((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 hpm).symm).pow
  obtain ⟨c', hc'⟩ := hcop.dvd_of_dvd_mul_right hmD
  have hm2 : 0 < m ^ 2 := by positivity
  have hc'1 : 1 ≤ c' := by
    by_contra hc
    push Not at hc
    nlinarith
  have hc'4 : c' ≤ 4 := by nlinarith
  refine ⟨?_, c', hc'1, hc'4, ?_⟩
  · nlinarith
  · rw [hc', show m ^ 2 * c' * (p : ℤ) ^ n = m ^ 2 * (c' * (p : ℤ) ^ n) by ring]
    exact Int.mul_ediv_cancel_left _ hm2.ne'
theorem sum_exc_bound_ss (p : ℕ) (hp : p.Prime) (n : ℕ) (t : ℤ)
    (hE : t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n)
    (φ : ℤ → ℚ) (B C₀ : ℝ) (hφ : ∀ m, 0 ≤ (φ m : ℝ) ∧ (φ m : ℝ) ≤ B)
    (hC : ∀ k : ℕ, ∀ c : ℤ, 1 ≤ c → c ≤ 4 → |(towerP p (c * (p : ℤ) ^ k) : ℝ)| ≤ C₀) :
    |((∑ m ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with
        m ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 ∧ ¬ (p : ℤ) ∣ m,
      φ m * towerP p ((4 * (p : ℤ) ^ n - t ^ 2) / m ^ 2) : ℚ) : ℝ)| ≤ 2 * B * C₀ := by
  obtain ⟨c, hc1, hc4, hcD⟩ := exc_arith_ss p n t hE
  have hB : 0 ≤ B := (hφ 1).1.trans (hφ 1).2
  have hC0 : 0 ≤ C₀ := (abs_nonneg _).trans (hC 0 1 le_rfl (by norm_num))
  rw [hcD]
  rw [Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub : (Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m) ⊆
      ({1, 2} : Finset ℤ) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := hm
    have := (exc_member_ss p hp n c hc1 hc4 m (by omega) h3 h2).1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc _ ≤ ∑ m ∈ (Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m), B * C₀ := by
        refine Finset.sum_le_sum fun m hm => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨⟨h1, -⟩, h2, h3⟩ := hm
        obtain ⟨-, c', hc'1, hc'4, he⟩ := exc_member_ss p hp n c hc1 hc4 m (by omega) h3 h2
        rw [he, Rat.cast_mul, abs_mul]
        have h5 := hC n c' hc'1 hc'4
        have h6 : |(φ m : ℝ)| ≤ B := by rw [abs_of_nonneg (hφ m).1]; exact (hφ m).2
        exact mul_le_mul h6 h5 (abs_nonneg _) hB
    _ = (((Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m)).card : ℝ) * (B * C₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (B * C₀) := by
        have : (((Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m)).card : ℝ) ≤ 2 := by
          have h1 := Finset.card_le_card hsub
          have h2 : ({1, 2} : Finset ℤ).card ≤ 2 := Finset.card_le_two
          exact_mod_cast h1.trans h2
        exact mul_le_mul_of_nonneg_right this (mul_nonneg hB hC0)
    _ = 2 * B * C₀ := by ring
theorem sum_nonexc_zero_ss (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (hpt : (p : ℤ) ∣ t)
    (ht0 : t ≠ 0) (h1 : t ^ 2 ≠ (p : ℤ) ^ n) (h2 : t ^ 2 ≠ 2 * (p : ℤ) ^ n)
    (h3 : t ^ 2 ≠ 3 * (p : ℤ) ^ n) (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) (φ : ℤ → ℚ) :
    (∑ m ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with
        m ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 ∧ ¬ (p : ℤ) ∣ m,
      φ m * towerP p ((4 * (p : ℤ) ^ n - t ^ 2) / m ^ 2)) = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm
  obtain ⟨⟨hm1, -⟩, hm2, hm3⟩ := hm
  rw [towerP_eq_zero p hp n hn t hpt ht0 h1 h2 h3 hpos m (by omega) hm3 hm2, mul_zero]
theorem HNs_eq_zero_ss (N : ℕ) [NeZero N] (s : ℕ) (t : ℤ) (n : ℕ) (h : 4 * (n : ℤ) - t ^ 2 ≤ 0) :
    HNs N s t n = 0 := by
  unfold HNs
  dsimp only
  rw [Finset.Icc_eq_empty (by omega)]
  simp
theorem ellN_eq_zero_ss (N : ℕ) [NeZero N] (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 2 ≤ n) (t : ℤ)
    (hpt : (p : ℤ) ∣ t) (h : 4 * (p : ℤ) ^ n - t ^ 2 ≤ 0) : ellN N p n t = 0 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  unfold ellN
  rw [ite_eq_left ⟨hpt, hn⟩, HNs_eq_zero_ss N 1 t (p ^ n) (by push_cast; exact h)]
  obtain ⟨s, rfl⟩ := hpt
  rw [Int.mul_ediv_cancel_left _ hp0.ne']
  rw [HNs_eq_zero_ss N p s (p ^ (n - 2))]
  · simp
  · push_cast
    have e : (p : ℤ) ^ n = (p : ℤ) ^ 2 * (p : ℤ) ^ (n - 2) := by rw [← pow_add]; congr 1; omega
    rw [e] at h
    have : (p : ℤ) ^ 2 * (4 * (p : ℤ) ^ (n - 2) - s ^ 2) ≤ 0 := by nlinarith
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (pow_pos hp0 2) hc]
private theorem card_sq_ss (S : Finset ℤ) (c : ℤ) : (S.filter (fun t => t ^ 2 = c)).card ≤ 2 := by
  rcases (S.filter (fun t => t ^ 2 = c)).eq_empty_or_nonempty with h | ⟨s, hs⟩
  · rw [h]; simp
  · have hs2 := (Finset.mem_filter.1 hs).2
    refine (Finset.card_le_card (t := {s, -s}) ?_).trans Finset.card_le_two
    intro t ht
    have := (Finset.mem_filter.1 ht).2
    have : t ^ 2 = s ^ 2 := by rw [this, hs2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · simp [h]
    · simp [h]
theorem card_exc_ss (S : Finset ℤ) (q : ℤ) :
    (S.filter (fun t => t = 0 ∨ t ^ 2 = q ∨ t ^ 2 = 2 * q ∨ t ^ 2 = 3 * q ∨ t ^ 2 = 4 * q)).card ≤ 9 := by
  have hsub : S.filter (fun t => t = 0 ∨ t ^ 2 = q ∨ t ^ 2 = 2 * q ∨ t ^ 2 = 3 * q ∨ t ^ 2 = 4 * q) ⊆
      ({0} : Finset ℤ) ∪ (S.filter (fun t => t ^ 2 = q)) ∪ (S.filter (fun t => t ^ 2 = 2 * q)) ∪
        (S.filter (fun t => t ^ 2 = 3 * q)) ∪ (S.filter (fun t => t ^ 2 = 4 * q)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at ht ⊢
    tauto
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have h4 := card_sq_ss S (4 * q)
  have : (({0} : Finset ℤ) ∪ (S.filter (fun t => t ^ 2 = q)) ∪ (S.filter (fun t => t ^ 2 = 2 * q)) ∪
        (S.filter (fun t => t ^ 2 = 3 * q))).card ≤ 7 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h3 := card_sq_ss S (3 * q)
    have : (({0} : Finset ℤ) ∪ (S.filter (fun t => t ^ 2 = q)) ∪ (S.filter (fun t => t ^ 2 = 2 * q))).card ≤ 5 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h2 := card_sq_ss S (2 * q)
      have : (({0} : Finset ℤ) ∪ (S.filter (fun t => t ^ 2 = q))).card ≤ 3 := by
        refine (Finset.card_union_le _ _).trans ?_
        have h1 := card_sq_ss S q
        simp only [Finset.card_singleton]; omega
      omega
    omega
  omega
theorem exists_sum_abs_ellN_ss_le (N : ℕ) [NeZero N] (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t, |(ellN N p n t : ℝ)| ≤ C := by
  have hp : p.Prime := Fact.out
  obtain ⟨C₀, hC⟩ := exists_abs_towerP_le p hp
  have hC0 : 0 ≤ C₀ := (abs_nonneg _).trans (hC 0 1 le_rfl (by norm_num))
  have hB : 0 ≤ 2 * (N : ℝ) ^ 2 * C₀ := by positivity
  have key : ∀ n : ℕ, 2 ≤ n →
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t, |(ellN N p n t : ℝ)| ≤
        9 * (2 * (N : ℝ) ^ 2 * C₀) := by
    intro n hn
    set T := (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n)).filter (fun t => (p : ℤ) ∣ t) with hT
    have hpt : ∀ t ∈ T, |(ellN N p n t : ℝ)| ≤ if (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n) then 2 * (N : ℝ) ^ 2 * C₀ else 0 := by
      intro t ht
      have hpt : (p : ℤ) ∣ t := (Finset.mem_filter.1 ht).2
      by_cases hD : 4 * (p : ℤ) ^ n - t ^ 2 ≤ 0
      · rw [ellN_eq_zero_ss N p hp n hn t hpt hD]
        simp only [Rat.cast_zero, abs_zero]
        split_ifs <;> simp [hB]
      · push Not at hD
        by_cases hE : t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n
        · rw [ite_eq_left (by tauto), ellN_eq_sum_ss N p hp hpN n hn t hpt hD]
          have := sum_exc_bound_ss p hp n t hE (fun m => (fixN N (ordMat t (p ^ n) m) : ℚ)) ((N : ℝ) ^ 2) C₀
            (fun m => ⟨by positivity, by exact_mod_cast fixN_le N _⟩) hC
          simpa [mul_assoc] using this
        · have hE' : ¬ (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n ∨
              t ^ 2 = 4 * (p : ℤ) ^ n) := by
            rintro (h | h | h | h | h)
            · exact hE (Or.inl h)
            · exact hE (Or.inr (Or.inl h))
            · exact hE (Or.inr (Or.inr (Or.inl h)))
            · exact hE (Or.inr (Or.inr (Or.inr h)))
            · omega
          rw [ite_eq_right hE', ellN_eq_sum_ss N p hp hpN n hn t hpt hD,
            sum_nonexc_zero_ss p hp n (by omega) t hpt (fun h => hE (Or.inl h))
              (fun h => hE (Or.inr (Or.inl h))) (fun h => hE (Or.inr (Or.inr (Or.inl h))))
              (fun h => hE (Or.inr (Or.inr (Or.inr h)))) hD]
          simp
    calc ∑ t ∈ T, |(ellN N p n t : ℝ)| ≤ ∑ t ∈ T, (if (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n) then 2 * (N : ℝ) ^ 2 * C₀ else 0) :=
          Finset.sum_le_sum hpt
      _ = ((T.filter (fun t => (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n))).card : ℝ) * (2 * (N : ℝ) ^ 2 * C₀) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (2 * (N : ℝ) ^ 2 * C₀) := by
          apply mul_le_mul_of_nonneg_right _ hB
          exact_mod_cast card_exc_ss T ((p : ℤ) ^ n)
  refine ⟨(∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with (p : ℤ) ∣ t, |(ellN N p 1 t : ℝ)|) +
    9 * (2 * (N : ℝ) ^ 2 * C₀), fun n hn => ?_⟩
  have h0 : 0 ≤ ∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with (p : ℤ) ∣ t, |(ellN N p 1 t : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases h1 : n = 1
  · subst h1
    linarith [show (0 : ℝ) ≤ 9 * (2 * (N : ℝ) ^ 2 * C₀) by positivity]
  · linarith [key n (by omega)]
theorem hurwitzP_eq_sum_ss (p : ℕ) (hp : p.Prime) (D : ℤ) (hD : 0 < D) :
    hurwitzP p D = ∑ m ∈ Icc (1 : ℤ) D with m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m,
      (fun _ : ℤ => (1 : ℚ)) m * towerP p (D / m ^ 2) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  rw [← sum_sub_eq_sum_towerP p hp D hD (fun _ => 1) (fun _ _ _ _ => rfl)]
  unfold hurwitzP
  rw [hurwitz_eq_sum_prim D hD]
  simp only [mul_one]
  by_cases hd : (p : ℤ) ^ 2 ∣ D
  · rw [ite_eq_left hd]
    obtain ⟨E, hE⟩ := hd
    have hEpos : 0 < E := by
      by_contra hc; push Not at hc; nlinarith [pow_pos hp0 2]
    have hDE : D / (p : ℤ) ^ 2 = E := by rw [hE]; exact Int.mul_ediv_cancel_left _ (by positivity)
    rw [hDE, hurwitz_eq_sum_prim E hEpos]
    congr 2
    apply Finset.sum_bij (fun f _ => f)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hf
      have hp2 : (1 : ℤ) ≤ (p : ℤ) ^ 2 := one_le_pow₀ (by omega)
      refine ⟨⟨h1, by nlinarith [mul_le_mul_of_nonneg_right hp2 hEpos.le]⟩, ?_⟩
      rw [mul_pow, hE]; exact mul_dvd_mul_left _ h3
    · intro a _ b _ h; exact h
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf
      obtain ⟨⟨h1, h2⟩, h3⟩ := hf
      refine ⟨f, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rw [mul_pow, hE] at h3
      have h4 := (mul_dvd_mul_iff_left (by positivity : (p : ℤ) ^ 2 ≠ 0)).1 h3
      refine ⟨⟨h1, ?_⟩, h4⟩
      have := Int.le_of_dvd hEpos h4
      nlinarith
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf
      obtain ⟨⟨h1, h2⟩, h3⟩ := hf
      obtain ⟨Z, hZ⟩ := h3
      have e1 : E / f ^ 2 = Z := by rw [hZ]; exact Int.mul_ediv_cancel_left _ (by positivity)
      have e2 : D / ((p : ℤ) * f) ^ 2 = Z := by
        rw [hE, hZ, show (p : ℤ) ^ 2 * (f ^ 2 * Z) = ((p : ℤ) * f) ^ 2 * Z by ring]
        exact Int.mul_ediv_cancel_left _ (by positivity)
      rw [e1, e2]
  · rw [ite_eq_right hd]
    have : (Icc (1 : ℤ) D).filter (fun f => ((p : ℤ) * f) ^ 2 ∣ D) = ∅ := by
      ext f
      simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, not_and]
      intro _ h
      exact hd (dvd_trans ⟨f ^ 2, by ring⟩ h)
    rw [this]; simp
theorem hurwitzP_neg_ss (p : ℕ) (hp : p.Prime) (D : ℤ) (hD : D < 0) : hurwitzP p D = 0 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  unfold hurwitzP
  rw [hurwitz_of_neg hD]
  split_ifs with h
  · obtain ⟨E, hE⟩ := h
    have hEneg : E < 0 := by
      by_contra hc; push Not at hc; nlinarith [pow_pos hp0 2]
    rw [hE, Int.mul_ediv_cancel_left _ (by positivity), hurwitz_of_neg hEneg]; simp
  · simp
theorem hurwitzP_zero_ss (p : ℕ) : hurwitzP p 0 = ((p : ℚ) - 1) / 12 := by
  unfold hurwitzP
  simp [hurwitz]
  ring
theorem exists_abs_sum_hurwitzP_ss_le (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
        (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ)| ≤ C := by
  have hp : p.Prime := Fact.out
  obtain ⟨C₀, hC⟩ := exists_abs_towerP_le p hp
  have hC0 : 0 ≤ C₀ := (abs_nonneg _).trans (hC 0 1 le_rfl (by norm_num))
  have hB : 0 ≤ 2 * C₀ + (p : ℝ) := by positivity
  have key : ∀ n : ℕ, 2 ≤ n →
      |∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
        (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ)| ≤ 9 * (2 * C₀ + (p : ℝ)) := by
    intro n hn
    set T := (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n)).filter (fun t => (p : ℤ) ∣ t) with hT
    have hpt : ∀ t ∈ T, |(hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ)| ≤
        if (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n) then 2 * C₀ + (p : ℝ) else 0 := by
      intro t ht
      have hpt : (p : ℤ) ∣ t := (Finset.mem_filter.1 ht).2
      rcases lt_trichotomy (4 * (p : ℤ) ^ n - t ^ 2) 0 with hD | hD | hD
      · rw [hurwitzP_neg_ss p hp _ hD]
        simp only [Rat.cast_zero, abs_zero]
        split_ifs <;> simp [hB]
      · have h4 : t ^ 2 = 4 * (p : ℤ) ^ n := by omega
        rw [hD, hurwitzP_zero_ss, ite_eq_left (by tauto)]
        have : |(((p : ℚ) - 1) / 12 : ℚ)| ≤ (p : ℚ) := by
          have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
          rw [abs_of_nonneg (by linarith)]
          linarith
        have h' : |((((p : ℚ) - 1) / 12 : ℚ) : ℝ)| ≤ (p : ℝ) := by
          rw [← Rat.cast_abs]; exact_mod_cast this
        linarith
      · by_cases hE : t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n
        · rw [ite_eq_left (by tauto), hurwitzP_eq_sum_ss p hp _ hD]
          have := sum_exc_bound_ss p hp n t hE (fun _ => (1 : ℚ)) 1 C₀
            (fun m => ⟨by simp, by simp⟩) hC
          have h2 : (0 : ℝ) ≤ p := by positivity
          linarith
        · have hE' : ¬ (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n ∨
              t ^ 2 = 4 * (p : ℤ) ^ n) := by
            rintro (h | h | h | h | h)
            · exact hE (Or.inl h)
            · exact hE (Or.inr (Or.inl h))
            · exact hE (Or.inr (Or.inr (Or.inl h)))
            · exact hE (Or.inr (Or.inr (Or.inr h)))
            · omega
          rw [ite_eq_right hE', hurwitzP_eq_sum_ss p hp _ hD,
            sum_nonexc_zero_ss p hp n (by omega) t hpt (fun h => hE (Or.inl h))
              (fun h => hE (Or.inr (Or.inl h))) (fun h => hE (Or.inr (Or.inr (Or.inl h))))
              (fun h => hE (Or.inr (Or.inr (Or.inr h)))) hD]
          simp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ T, |(hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ)| ≤ ∑ t ∈ T, (if (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n) then 2 * C₀ + (p : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = ((T.filter (fun t => (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n))).card : ℝ) * (2 * C₀ + (p : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (2 * C₀ + (p : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ hB
          exact_mod_cast card_exc_ss T ((p : ℤ) ^ n)
  refine ⟨|∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with (p : ℤ) ∣ t,
        (hurwitzP p (4 * (p : ℤ) ^ 1 - t ^ 2) : ℝ)| + 9 * (2 * C₀ + (p : ℝ)), fun n hn => ?_⟩
  by_cases h1 : n = 1
  · subst h1
    linarith [abs_nonneg (∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with (p : ℤ) ∣ t,
        (hurwitzP p (4 * (p : ℤ) ^ 1 - t ^ 2) : ℝ)), show (0 : ℝ) ≤ 9 * (2 * C₀ + (p : ℝ)) by positivity]
  · linarith [key n (by omega), abs_nonneg (∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with (p : ℤ) ∣ t,
        (hurwitzP p (4 * (p : ℤ) ^ 1 - t ^ 2) : ℝ))]
theorem sum_hurwitzP_all (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) =
      2 * (p : ℚ) ^ n := by
  exact sum_hurwitzP_ss p hp n hn
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.IccSum
section
section
namespace RamanujanPeterssonGeneral
open Finset
theorem sum_Icc_int_eq_nat {R : Type*} [AddCommMonoid R] (X : ℤ) (P : ℤ → Prop)
    [DecidablePred P] (G : ℤ → R) :
    ∑ f ∈ Icc (1 : ℤ) X with P f, G f = ∑ f ∈ (Icc 1 X.toNat).filter (fun f : ℕ => P (f : ℤ)), G (f : ℤ) := by
  refine Finset.sum_nbij' (fun z => z.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_Icc] at hz ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : ((z.toNat : ℕ) : ℤ) = z := by omega
    rw [this]; exact hz.2
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  · intro z hz
    simp only [mem_filter, mem_Icc] at hz
    omega
  · intro n hn; simp
  · intro z hz
    simp only [mem_filter, mem_Icc] at hz
    have : ((z.toNat : ℕ) : ℤ) = z := by omega
    simp [this]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.Count
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
private lemma dvd_sq_of_dvd_D (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (h : (p : ℤ) ∣ 4 * (p : ℤ) ^ n - t ^ 2) : (p : ℤ) ∣ t := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
  have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ n := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
  have h2 : (p : ℤ) ∣ t ^ 2 := by
    have := dvd_sub h1 h
    simpa using this
  exact hp.dvd_of_dvd_pow h2
private lemma D_ne_zero (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (ht : ¬ (p : ℤ) ∣ t) : 4 * (p : ℤ) ^ n - t ^ 2 ≠ 0 := by
  intro h
  exact ht (dvd_sq_of_dvd_D p n hn t (by rw [h]; exact dvd_zero _))
private lemma hurwitzP_eq (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (ht : ¬ (p : ℤ) ∣ t) : hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) = hurwitz (4 * (p : ℤ) ^ n - t ^ 2) := by
  unfold hurwitzP
  rw [ite_eq_right, sub_zero]
  intro h
  exact ht (dvd_sq_of_dvd_D p n hn t (dvd_trans (dvd_pow_self _ (by norm_num)) h))
private lemma inner_sum (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (ht : ¬ (p : ℤ) ∣ t) :
    ∑ f ∈ (Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat).filter
        (fun f : ℕ => ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2),
        hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) =
      hurwitz (4 * (p : ℤ) ^ n - t ^ 2) := by
  have h0 := D_ne_zero p n hn t ht
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have e1 : (4 * (p : ℤ) ^ n - t ^ 2).toNat = 0 := by omega
    rw [e1]
    simp only [Finset.Icc_eq_empty_of_lt (show 0 < 1 by norm_num), Finset.filter_empty,
      Finset.sum_empty]
    unfold hurwitz
    rw [ite_eq_right h0, Finset.Icc_eq_empty_of_lt (show 4 * (p : ℤ) ^ n - t ^ 2 < 1 by omega)]
    simp
  · rw [hurwitz_eq_sum_prim _ hpos]
    exact (sum_Icc_int_eq_nat (4 * (p : ℤ) ^ n - t ^ 2) (fun f => f ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2)
      (fun f => hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / f ^ 2))).symm
private lemma key_identity (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          ((ellCount (GaloisField p n) t f : ℝ) / variableChangeCard (p ^ n) -
            (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) =
      (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) /
          variableChangeCard (p ^ n) - (p : ℝ) ^ n +
        (1 / 2) * ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ) := by
  classical
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
  have hE : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          (ellCount (GaloisField p n) t f : ℝ) =
      (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) := by
    rw [card_ord_eq_sum_ellCount p n hn]; push_cast; rfl
  have hH : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) =
      ((∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        hurwitz (4 * (p : ℤ) ^ n - t ^ 2) : ℚ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [mem_filter] at ht
    rw [← inner_sum p n hn t ht.2]
    push_cast
    rfl
  have h7 := sum_hurwitzP_all p Fact.out n hn
  rw [← Finset.sum_filter_add_sum_filter_not (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n))
    (fun t => (p : ℤ) ∣ t)] at h7
  have h8 : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) = ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        hurwitz (4 * (p : ℤ) ^ n - t ^ 2) :=
    Finset.sum_congr rfl fun t ht => hurwitzP_eq p n hn t (Finset.mem_filter.mp ht).2
  rw [h8] at h7
  rw [hE, hH]
  have h9 : ((∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        hurwitz (4 * (p : ℤ) ^ n - t ^ 2) : ℚ) : ℝ) =
      2 * (p : ℝ) ^ n - ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ) := by
    have : (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        hurwitz (4 * (p : ℤ) ^ n - t ^ 2) : ℚ) =
        2 * (p : ℚ) ^ n - ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) := by linarith
    rw [this]; push_cast; ring
  rw [h9]; ring
private lemma card_total (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    #{a : Fin 5 → GaloisField p n | (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} +
    #{a : Fin 5 → GaloisField p n | (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)}
      ≤ variableChangeCard (p ^ n) * p ^ n := by
  classical
  have hc : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n (by omega)]
  have h1 := card_singular_ge (GaloisField p n)
  have h2 : #{a : Fin 5 → GaloisField p n | (weierstrassOfCoeffs a).Δ = 0} +
      #{a : Fin 5 → GaloisField p n | ¬ (weierstrassOfCoeffs a).Δ = 0} = (p ^ n) ^ 5 := by
    rw [Finset.card_filter_add_card_filter_not]
    simp [Fintype.card_fun, hc]
  have h3 : #{a : Fin 5 → GaloisField p n | (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} +
      #{a : Fin 5 → GaloisField p n | (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)}
      = #{a : Fin 5 → GaloisField p n | ¬ (weierstrassOfCoeffs a).Δ = 0} := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ.filter fun a : Fin 5 → GaloisField p n => ¬ (weierstrassOfCoeffs a).Δ = 0))
      (fun a => (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a))
    rw [← this, Finset.filter_filter, Finset.filter_filter, add_comm]
  rw [h3]
  have hq : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  obtain ⟨m, hm⟩ : ∃ m, p ^ n = m + 1 := ⟨p ^ n - 1, by omega⟩
  unfold variableChangeCard
  rw [hc] at h1
  rw [hm] at h1 h2 ⊢
  simp only [Nat.add_sub_cancel]
  nlinarith
private lemma V_pos (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < variableChangeCard (p ^ n) := by
  have h2 : 2 ≤ p ^ n := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
  unfold variableChangeCard
  have : 0 < (p ^ n - 1) * (p ^ n) ^ 3 := Nat.mul_pos (by omega) (by positivity)
  exact_mod_cast this
theorem exists_sum_ellCount_sub_le (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          ((ellCount (GaloisField p n) t f : ℝ) / variableChangeCard (p ^ n) -
            (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_sum_hurwitzP_ss_le p
  refine ⟨C / 2, fun n hn => ?_⟩
  rw [key_identity p n hn]
  have hV := V_pos p n hn
  have h1 := card_total p n hn
  have h2 : (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) ≤
        variableChangeCard (p ^ n) * (p : ℝ) ^ n := by
    have : (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℕ) ≤
        variableChangeCard (p ^ n) * p ^ n := le_trans (Nat.le_add_right _ _) h1
    exact_mod_cast this
  have h3 : (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) /
          variableChangeCard (p ^ n) ≤ (p : ℝ) ^ n := by
    rw [div_le_iff₀ hV]; linarith
  have h4 := (abs_le.mp (hC n hn)).2
  linarith
theorem ellCount_div_sub_nonneg (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (ht : ¬ (p : ℤ) ∣ t) (f : ℕ) (hf : 1 ≤ f) (hdvd : (f : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2)
    (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) :
    0 ≤ (ellCount (GaloisField p n) t f : ℝ) / variableChangeCard (p ^ n) -
      (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2) : ℝ) / 2 := by
  have hV := V_pos p n hn
  have hlt : t ^ 2 < 4 * (p : ℤ) ^ n := by omega
  have := ellCount_ge p n hn t ht hlt f (by omega) hdvd
  have h5 : (variableChangeCard (p ^ n) : ℝ) * (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2) : ℝ) / 2 ≤
      (ellCount (GaloisField p n) t f : ℝ) := by exact_mod_cast this
  rw [sub_nonneg, le_div_iff₀ hV]
  linarith
theorem exists_card_ss_le (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) ≤
        C * variableChangeCard (p ^ n) := by
  obtain ⟨C, hC⟩ := exists_abs_sum_hurwitzP_ss_le p
  refine ⟨C / 2, fun n hn => ?_⟩
  have hV := V_pos p n hn
  have h1 := card_total p n hn
  have hnn : 0 ≤ ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          ((ellCount (GaloisField p n) t f : ℝ) / variableChangeCard (p ^ n) -
            (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) := by
    refine Finset.sum_nonneg fun t ht => Finset.sum_nonneg fun f hf => ?_
    simp only [mem_filter, mem_Icc] at ht hf
    have hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2 := by
      have h0 := D_ne_zero p n hn t ht.2
      by_contra hneg
      have : (4 * (p : ℤ) ^ n - t ^ 2).toNat = 0 := by omega
      omega
    exact ellCount_div_sub_nonneg p n hn t ht.2 f hf.1.1 hf.2 hpos
  rw [key_identity p n hn] at hnn
  have h2 : (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) +
      (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) ≤
        variableChangeCard (p ^ n) * (p : ℝ) ^ n := by exact_mod_cast h1
  have h4 := (abs_le.mp (hC n hn)).2
  have h5 : (p : ℝ) ^ n * variableChangeCard (p ^ n) ≤ (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) +
        (1 / 2) * (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ)) * variableChangeCard (p ^ n) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (p : ℝ) ^ n ≤
      (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) /
          variableChangeCard (p ^ n) + (1 / 2) * ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ)) hV.le
    calc _ ≤ _ := this
      _ = _ := by field_simp
  nlinarith
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.PartsAux
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
theorem HNs_eq_zero_of_nonpos (N : ℕ) [NeZero N] (s : ℕ) (t : ℤ) (n : ℕ)
    (h : 4 * (n : ℤ) - t ^ 2 ≤ 0) : HNs N s t n = 0 := by
  unfold HNs
  refine Finset.sum_eq_zero fun x hx => ?_
  simp only [mem_filter, mem_product, mem_Icc] at hx
  omega
theorem ellN_eq_HNs_of_not_dvd (N : ℕ) [NeZero N] (p n : ℕ) (t : ℤ) (ht : ¬ (p : ℤ) ∣ t) :
    ellN N p n t = HNs N 1 t (p ^ n) := by
  unfold ellN
  rw [ite_eq_right (fun h => ht h.1), sub_zero]
theorem ellN_eq_zero_of_le (N : ℕ) [NeZero N] (p : ℕ) [Fact p.Prime] (n : ℕ) (t : ℤ)
    (h : 4 * (p : ℤ) ^ n ≤ t ^ 2) : ellN N p n t = 0 := by
  unfold ellN
  rw [HNs_eq_zero_of_nonpos N 1 t (p ^ n) (by push_cast; omega)]
  split_ifs with hc
  · obtain ⟨⟨k, hk⟩, hn⟩ := hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [HNs_eq_zero_of_nonpos N p (t / p) (p ^ (m + 2 - 2))]
    · simp
    · have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have e : t / (p : ℤ) = k := by rw [hk]; exact Int.mul_ediv_cancel_left _ hp.ne'
      rw [e]
      subst hk
      have h2 : 4 * (p : ℤ) ^ (m + 2) ≤ ((p : ℤ) * k) ^ 2 := h
      have h3 : (p : ℤ) ^ (m + 2) = (p : ℤ) ^ 2 * (p : ℤ) ^ m := by ring
      have h4 : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 := by ring
      rw [h3, h4] at h2
      have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      have : 4 * (p : ℤ) ^ m ≤ k ^ 2 := by nlinarith
      simp only [Nat.add_sub_cancel]
      push_cast
      omega
  · simp
theorem traceFrob_sq_le (p n : ℕ) [Fact p.Prime] (a : Fin 5 → GaloisField p n)
    (h : (weierstrassOfCoeffs a).Δ ≠ 0) (hn : 1 ≤ n) :
    traceFrob (weierstrassOfCoeffs a) ^ 2 ≤ 4 * (p : ℤ) ^ n := by
  haveI : (weierstrassOfCoeffs a).IsElliptic := ⟨isUnit_iff_ne_zero.mpr h⟩
  have := (weierstrassOfCoeffs a).hasse_bound
  have hc : (Nat.card (GaloisField p n) : ℤ) = (p : ℤ) ^ n := by
    rw [GaloisField.card p n (by omega)]; push_cast; rfl
  unfold traceFrob
  rw [hc] at this
  have e : (Fintype.card (GaloisField p n) : ℤ) = (p : ℤ) ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact hc
  rw [e]
  nlinarith
theorem abs_symTr_le (w p n : ℕ) (t : ℤ) (ht : t ^ 2 ≤ 4 * (p : ℤ) ^ n) :
    |(symTr ((w : ℤ) + 2) (p ^ n) t : ℝ)| ≤ ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  have h := abs_symTrace_le w t ((p ^ n : ℕ) : ℤ) (by positivity) (by push_cast; exact ht)
  have e : symTr ((w : ℤ) + 2) (p ^ n) t = symTrace w t ((p ^ n : ℕ) : ℤ) := by
    unfold symTr
    congr 1
    omega
  rw [e]
  simpa using h
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.LevelBound
section
section
namespace RamanujanPeterssonGeneral
open WeierstrassCurve
theorem levelPointCount_le {F : Type*} [Field F] [DecidableEq F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (N : ℕ) [NeZero N] (hpN : ¬ p ∣ N) (W : WeierstrassCurve F) [W.IsElliptic] :
    levelPointCount W N ≤ N ^ 2 := by
  classical
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  have hchar : ((N : ℤ) : K) ≠ 0 := by
    have : CharP K p := charP_of_injective_algebraMap f.injective p
    rw [Int.cast_natCast]
    intro h
    exact hpN ((CharP.cast_eq_zero_iff K p N).mp h)
  have hcard := (W.map f).toAffine.natCard_setOf_zsmul_eq_zero hchar
  rw [Int.natAbs_natCast] at hcard
  have hfin : Finite {R : (W.map f).toAffine.Point | (N : ℤ) • R = 0} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 (NeZero.ne N))
  unfold levelPointCount
  rw [← hcard]
  refine Nat.card_le_card_of_injective
    (fun P => ⟨Affine.Point.mapAlong f f.injective P.1, ?_⟩) ?_
  · have h0 : (N : ℤ) • P.1 = 0 := by
      rw [natCast_zsmul]; nth_rewrite 1 [← P.2]; exact addOrderOf_nsmul_eq_zero _
    rw [Set.mem_ofPred_eq, ← Affine.Point.mapAlong_zsmul f f.injective, h0]
    exact Affine.Point.mapAlong_zero f f.injective
  · intro P Q h
    exact Subtype.ext (Affine.Point.mapAlong_injective f f.injective (congrArg Subtype.val h))
end RamanujanPeterssonGeneral
end
end
