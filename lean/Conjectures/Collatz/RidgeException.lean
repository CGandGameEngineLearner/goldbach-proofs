import Mathlib
import Conjectures.Collatz.RidgeTruncation
import Conjectures.Collatz.PeakHarmonic

private def T0 (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def X0 : ℕ → ℕ → ℕ := fun t x =>
  Nat.rec (motive := fun _ => ℕ) x (fun _ y => T0 y) t

private def O0 : ℕ → ℕ → Finset ℕ := fun t x =>
  (Finset.range t).filter (fun i => X0 i x % 2 = 1)

private def W0 : ℕ → ℕ → ℕ := fun t x => (O0 t x).card

private def C0 : ℕ → ℕ → Prop := fun x A =>
  0 < x ∧ 0 < A ∧ X0 A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X0 j x ≠ x

private noncomputable def a0 : ℝ := Real.log 3 / Real.log 2

private noncomputable def D0 : ℕ → ℕ → ℝ := fun A x =>
  (A : ℝ) - a0 * (W0 A x : ℝ)

private def Btm0 : ℕ → ℕ → Prop := fun x A =>
  C0 x A ∧ ∀ i < A, x ≤ X0 i x

private def Cy0 : ℕ × ℕ → Prop := fun z => Btm0 z.1 z.2

private def K0 : ℕ × ℕ → ℕ := fun z => W0 z.2 z.1

private noncomputable def d0 : ℕ × ℕ → ℝ := fun z => D0 z.2 z.1

private def g0 : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K0 z)

private def num0 : ℕ × ℕ → ℕ := fun z => z.2 / g0 z

private def den0 : ℕ × ℕ → ℕ := fun z => K0 z / g0 z

private noncomputable def qExp : ℝ := 46583 / 50000

private def H0 : Prop :=
  ∃ U : ℝ, 0 < U ∧ ∀ u Y t : ℕ, 2 ≤ Y →
    (241 / 20 : ℝ) * (Real.log (2 * (Y : ℝ)) / Real.log 2) ≤ (t : ℝ) →
      (((Finset.Ico u (u + Y)).image (fun z => (X0 t z, W0 t z))).card : ℝ) ≤ U * (Y : ℝ) ^ qExp

private lemma cycle_D_pos (x A : ℕ) (hC : C0 x A) : 0 < D0 A x := by
  obtain ⟨hx, hA, hXA, _⟩ := hC
  have hph := Conjectures.Collatz.PeakHarmonic
  dsimp only at hph
  have h := hph x A hx hA hXA
  exact h.1

private lemma cycle_K_pos (x A : ℕ) (hC : C0 x A) : 0 < W0 A x := by
  obtain ⟨hx, hA, hXA, _⟩ := hC
  have hph := Conjectures.Collatz.PeakHarmonic
  dsimp only at hph
  have h := hph x A hx hA hXA
  obtain ⟨hDpos, hR4, hR3⟩ := h
  by_contra hnot
  have hW0 : W0 A x = 0 := by omega
  have hOempty : O0 A x = ∅ := Finset.card_eq_zero.mp hW0
  have hR3' : D0 A x * Real.log 2 ≤ (∑ i ∈ O0 A x, 1 / (X0 i x : ℝ)) / 3 := by
    exact hR3
  rw [hOempty] at hR3'
  simp at hR3'
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprodpos : 0 < D0 A x * Real.log 2 := mul_pos hDpos hlog2pos
  linarith

private lemma cy_basic (z : ℕ × ℕ) (hz : Cy0 z) :
    0 < g0 z ∧ 0 < num0 z ∧ 0 < den0 z ∧ Nat.Coprime (num0 z) (den0 z) ∧
      0 < (num0 z : ℝ) - a0 * (den0 z : ℝ) ∧
      d0 z = (g0 z : ℝ) * ((num0 z : ℝ) - a0 * (den0 z : ℝ)) := by
  have hz' : C0 z.1 z.2 ∧ ∀ i < z.2, z.1 ≤ X0 i z.1 := hz
  have hC : C0 z.1 z.2 := hz'.1
  have hx : 0 < z.1 := hC.1
  have hA : 0 < z.2 := hC.2.1
  have hXA : X0 z.2 z.1 = z.1 := hC.2.2.1
  have hKpos : 0 < K0 z := cycle_K_pos z.1 z.2 hC
  have hgpos : 0 < g0 z := by
    by_contra h0
    have h0' : g0 z = 0 := by omega
    have hd := Nat.gcd_eq_zero_iff.mp h0'
    omega
  have hg_dvd_A : g0 z ∣ z.2 := Nat.gcd_dvd_left _ _
  have hg_dvd_K : g0 z ∣ K0 z := Nat.gcd_dvd_right _ _
  have hgnum : g0 z * num0 z = z.2 := Nat.mul_div_cancel' hg_dvd_A
  have hgden : g0 z * den0 z = K0 z := Nat.mul_div_cancel' hg_dvd_K
  have hnumpos : 0 < num0 z := Nat.div_pos (Nat.le_of_dvd hA hg_dvd_A) hgpos
  have hdenpos : 0 < den0 z := Nat.div_pos (Nat.le_of_dvd hKpos hg_dvd_K) hgpos
  have hcop : Nat.Coprime (num0 z) (den0 z) := Nat.coprime_div_gcd_div_gcd hgpos
  have hDpos : 0 < d0 z := cycle_D_pos z.1 z.2 hC
  have hgposR : (0 : ℝ) < (g0 z : ℝ) := by exact_mod_cast hgpos
  have hdeq : d0 z = (g0 z : ℝ) * ((num0 z : ℝ) - a0 * (den0 z : ℝ)) := by
    dsimp only [d0, D0]
    have hgnumR : (g0 z : ℝ) * (num0 z : ℝ) = (z.2 : ℝ) := by exact_mod_cast hgnum
    have hgdenR : (g0 z : ℝ) * (den0 z : ℝ) = (W0 z.2 z.1 : ℝ) := by
      have h' := congrArg (fun t : ℕ => (t : ℝ)) hgden
      push_cast at h'
      exact h'
    rw [← hgnumR, ← hgdenR]
    ring
  have hdiffpos : 0 < (num0 z : ℝ) - a0 * (den0 z : ℝ) := by
    by_contra hle
    have hle' : (num0 z : ℝ) - a0 * (den0 z : ℝ) ≤ 0 := by linarith
    have : (g0 z : ℝ) * ((num0 z : ℝ) - a0 * (den0 z : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hgposR) hle'
    linarith
  exact ⟨hgpos, hnumpos, hdenpos, hcop, hdiffpos, hdeq⟩

private lemma coprime_eq_of_cross {p q p' q' : ℕ} (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hp'q' : Nat.Coprime p' q')
    (h : p * q' = p' * q) : p = p' ∧ q = q' := by
  have h1 : q ∣ q' := by
    apply hpq.symm.dvd_of_dvd_mul_left
    refine ⟨p', ?_⟩
    rw [h, mul_comm]
  have h2 : q' ∣ q := by
    apply hp'q'.symm.dvd_of_dvd_mul_left
    refine ⟨p, ?_⟩
    rw [← h, mul_comm]
  have hq_eq : q = q' := Nat.dvd_antisymm h1 h2
  have hp_eq : p = p' := by
    have h' : p * q = p' * q := by
      rwa [← hq_eq] at h
    exact Nat.mul_right_cancel hq h'
  exact ⟨hp_eq, hq_eq⟩

set_option maxHeartbeats 800000 in
theorem Conjectures.Collatz.RidgeException : (by
  classical
  exact (
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t;
    let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1);
    let W : ℕ → ℕ → ℕ := fun t x => (O t x).card;
    let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x;
    let a : ℝ := Real.log 3 / Real.log 2;
    let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ);
    let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x;
    let Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2;
    let K : ℕ × ℕ → ℕ := fun z => W z.2 z.1;
    let d : ℕ × ℕ → ℝ := fun z => D z.2 z.1;
    let g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z);
    let q : ℝ := 46583 / 50000;
    let H : Prop := ∃ U : ℝ, 0 < U ∧ ∀ u Y t : ℕ, 2 ≤ Y → (241 / 20 : ℝ) * (Real.log (2 * (Y : ℝ)) / Real.log 2) ≤ (t : ℝ) → (((Finset.Ico u (u + Y)).image (fun z => (X t z, W t z))).card : ℝ) ≤ U * (Y : ℝ) ^ q;
    H → ∃ V : ℝ, 0 < V ∧ ∀ B G : ℕ, 0 < G → G ≤ B → ∀ S : Finset (ℕ × ℕ),
      (∀ z ∈ S, Cy z ∧ K z ≤ B ∧ G ≤ g z) →
      ∃ a k : ℕ, 0 < k ∧ (((S.filter (fun z => z.2 * k ≠ a * K z)).card : ℝ)) ≤ V * ((B : ℝ) / (G : ℝ) ^ 2) ^ q)) := by
  dsimp only
  change H0 → ∃ V : ℝ, 0 < V ∧ ∀ B G : ℕ, 0 < G → G ≤ B → ∀ S : Finset (ℕ × ℕ),
    (∀ z ∈ S, Cy0 z ∧ K0 z ≤ B ∧ G ≤ g0 z) →
    ∃ a k : ℕ, 0 < k ∧ (((S.filter (fun z => z.2 * k ≠ a * K0 z)).card : ℝ)) ≤ V * ((B : ℝ) / (G : ℝ) ^ 2) ^ qExp
  intro hH
  have htr := Conjectures.Collatz.RidgeTruncation
  dsimp only at htr
  have hH' : (∃ U : ℝ, 0 < U ∧ ∀ u Y t : ℕ, 2 ≤ Y →
      (241 / 20 : ℝ) * (Real.log (2 * (Y : ℝ)) / Real.log 2) ≤ (t : ℝ) →
        (((Finset.Ico u (u + Y)).image (fun z => (X0 t z, W0 t z))).card : ℝ) ≤
          U * (Y : ℝ) ^ (46583 / 50000 : ℝ)) := by
    simpa only [H0, qExp] using hH
  obtain ⟨Vt, hVtpos, hVt⟩ := htr hH'
  refine ⟨Vt, hVtpos, ?_⟩
  intro B G hG hGB S hS
  have hGposR : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hBpos : 0 < B := lt_of_lt_of_le hG hGB
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
  have hden_le : ∀ z ∈ S, (den0 z : ℝ) ≤ (B : ℝ) / (G : ℝ) := by
    intro z hzS
    have hzfacts := cy_basic z (hS z hzS).1
    obtain ⟨hgpos, hnumpos, hdenpos, hcop, hdiffpos, hdeq⟩ := hzfacts
    have hKle : K0 z ≤ B := (hS z hzS).2.1
    have hGle : G ≤ g0 z := (hS z hzS).2.2
    have hgposR : (0 : ℝ) < (g0 z : ℝ) := by exact_mod_cast hgpos
    have hg_dvd_K : g0 z ∣ K0 z := Nat.gcd_dvd_right _ _
    have hgden : g0 z * den0 z = K0 z := Nat.mul_div_cancel' hg_dvd_K
    have hgdenR : (g0 z : ℝ) * (den0 z : ℝ) = (K0 z : ℝ) := by exact_mod_cast hgden
    have hden_eq : (den0 z : ℝ) = (K0 z : ℝ) / (g0 z : ℝ) := by
      field_simp
      linarith
    rw [hden_eq, div_le_div_iff₀ hgposR hGposR]
    have hGleR : (G : ℝ) ≤ (g0 z : ℝ) := by exact_mod_cast hGle
    have hKleR : (K0 z : ℝ) ≤ (B : ℝ) := by exact_mod_cast hKle
    have h1 : (K0 z : ℝ) * (G : ℝ) ≤ (B : ℝ) * (G : ℝ) :=
      mul_le_mul_of_nonneg_right hKleR (le_of_lt hGposR)
    have h2 : (B : ℝ) * (G : ℝ) ≤ (B : ℝ) * (g0 z : ℝ) :=
      mul_le_mul_of_nonneg_left hGleR (le_of_lt hBposR)
    linarith
  have hsel : ∃ Aint k : ℕ, 0 < k ∧
      ∀ z ∈ S, z.2 * k ≠ Aint * K0 z →
        (G : ℝ) / (B : ℝ) ≤ (num0 z : ℝ) - a0 * (den0 z : ℝ) := by
    by_cases hex : ∃ z0 ∈ S, (num0 z0 : ℝ) - a0 * (den0 z0 : ℝ) < (G : ℝ) / (B : ℝ)
    · rcases hex with ⟨z0, hz0S, hz0lt⟩
      have hz0facts := cy_basic z0 (hS z0 hz0S).1
      obtain ⟨hg0pos, hnum0pos, hden0pos, hcop0, hdiff0pos, hdeq0⟩ := hz0facts
      refine ⟨num0 z0, den0 z0, hden0pos, ?_⟩
      intro z hzS hne
      by_contra hnot
      have hzlt : (num0 z : ℝ) - a0 * (den0 z : ℝ) < (G : ℝ) / (B : ℝ) := lt_of_not_ge hnot
      have hzfacts := cy_basic z (hS z hzS).1
      obtain ⟨hgpos, hnumpos, hdenpos, hcop, hdiffpos, hdeq⟩ := hzfacts
      let p := num0 z
      let qd := den0 z
      let p0 := num0 z0
      let q0 := den0 z0
      have hdet_zero : p * q0 = p0 * qd := by
        by_contra hdet_ne
        have hdet_int_ne : ((p : ℤ) * (q0 : ℤ) - (p0 : ℤ) * (qd : ℤ)) ≠ 0 := by
          intro h0
          apply hdet_ne
          have h0R := congrArg (fun w : ℤ => (w : ℝ)) h0
          push_cast at h0R
          have h0R' : (p : ℝ) * (q0 : ℝ) = (p0 : ℝ) * (qd : ℝ) := by linarith
          exact_mod_cast h0R'
        have hdet_abs_ge1 : (1 : ℝ) ≤ |(p : ℝ) * (q0 : ℝ) - (p0 : ℝ) * (qd : ℝ)| := by
          have h1Z : (1 : ℤ) ≤ |(p : ℤ) * (q0 : ℤ) - (p0 : ℤ) * (qd : ℤ)| := by
            rcases lt_or_gt_of_ne hdet_int_ne with hlt0 | hgt0
            · have hneg : |(p : ℤ) * (q0 : ℤ) - (p0 : ℤ) * (qd : ℤ)| =
                  -((p : ℤ) * (q0 : ℤ) - (p0 : ℤ) * (qd : ℤ)) := abs_of_neg hlt0
              omega
            · have hpos : |(p : ℤ) * (q0 : ℤ) - (p0 : ℤ) * (qd : ℤ)| =
                  (p : ℤ) * (q0 : ℤ) - (p0 : ℤ) * (qd : ℤ) := abs_of_pos hgt0
              omega
          have h1R : ((1 : ℤ) : ℝ) ≤ ((|(p : ℤ) * (q0 : ℤ) - (p0 : ℤ) * (qd : ℤ)| : ℤ) : ℝ) := by
            exact_mod_cast h1Z
          have h1R' : (1 : ℝ) ≤ ((|(p : ℤ) * (q0 : ℤ) - (p0 : ℤ) * (qd : ℤ)| : ℤ) : ℝ) := by
            simpa using h1R
          have hcast_abs : ((|(p : ℤ) * (q0 : ℤ) - (p0 : ℤ) * (qd : ℤ)| : ℤ) : ℝ) =
              |(p : ℝ) * (q0 : ℝ) - (p0 : ℝ) * (qd : ℝ)| := by
            by_cases hnn : 0 ≤ (p : ℤ) * (q0 : ℤ) - (p0 : ℤ) * (qd : ℤ)
            · rw [abs_of_nonneg hnn]
              have hnnR : (0 : ℝ) ≤ (p : ℝ) * (q0 : ℝ) - (p0 : ℝ) * (qd : ℝ) := by exact_mod_cast hnn
              rw [abs_of_nonneg hnnR]
              push_cast
              ring
            · have hneg : (p : ℤ) * (q0 : ℤ) - (p0 : ℤ) * (qd : ℤ) < 0 := lt_of_not_ge hnn
              rw [abs_of_neg hneg]
              have hnegR : (p : ℝ) * (q0 : ℝ) - (p0 : ℝ) * (qd : ℝ) < 0 := by exact_mod_cast hneg
              rw [abs_of_neg hnegR]
              push_cast
              ring
          rw [hcast_abs] at h1R'
          exact h1R'
        have hq0posR : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hden0pos
        have hqposR : (0 : ℝ) < (qd : ℝ) := by exact_mod_cast hdenpos
        have hdelta_pos : (0 : ℝ) < (G : ℝ) / (B : ℝ) := div_pos hGposR hBposR
        have hq0_le : (q0 : ℝ) ≤ (B : ℝ) / (G : ℝ) := hden_le z0 hz0S
        have hq_le : (qd : ℝ) ≤ (B : ℝ) / (G : ℝ) := hden_le z hzS
        have hdelta_q0 : ((G : ℝ) / (B : ℝ)) * (q0 : ℝ) ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_left hq0_le (le_of_lt hdelta_pos)
          have h2 : ((G : ℝ) / (B : ℝ)) * ((B : ℝ) / (G : ℝ)) = 1 := by
            field_simp
          linarith
        have hdelta_q : ((G : ℝ) / (B : ℝ)) * (qd : ℝ) ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_left hq_le (le_of_lt hdelta_pos)
          have h2 : ((G : ℝ) / (B : ℝ)) * ((B : ℝ) / (G : ℝ)) = 1 := by
            field_simp
          linarith
        have hz0lt' : (p0 : ℝ) - a0 * (q0 : ℝ) < (G : ℝ) / (B : ℝ) := hz0lt
        have hzlt' : (p : ℝ) - a0 * (qd : ℝ) < (G : ℝ) / (B : ℝ) := hzlt
        have ht1_pos : 0 < ((p : ℝ) - a0 * (qd : ℝ)) * (q0 : ℝ) :=
          mul_pos hdiffpos hq0posR
        have ht2_pos : 0 < ((p0 : ℝ) - a0 * (q0 : ℝ)) * (qd : ℝ) :=
          mul_pos hdiff0pos hqposR
        have ht1_lt : ((p : ℝ) - a0 * (qd : ℝ)) * (q0 : ℝ) < 1 := by
          have h1 := mul_lt_mul_of_pos_right hzlt' hq0posR
          linarith
        have ht2_lt : ((p0 : ℝ) - a0 * (q0 : ℝ)) * (qd : ℝ) < 1 := by
          have h1 := mul_lt_mul_of_pos_right hz0lt' hqposR
          linarith
        have hdet_lt1 : |(p : ℝ) * (q0 : ℝ) - (p0 : ℝ) * (qd : ℝ)| < 1 := by
          have heqdet : (p : ℝ) * (q0 : ℝ) - (p0 : ℝ) * (qd : ℝ)
              = ((p : ℝ) - a0 * (qd : ℝ)) * (q0 : ℝ) - ((p0 : ℝ) - a0 * (q0 : ℝ)) * (qd : ℝ) := by ring
          rw [heqdet, abs_lt]
          constructor <;> linarith
        linarith
      have hdir := coprime_eq_of_cross hdenpos hcop hcop0 hdet_zero
      have hpeq : p = p0 := hdir.1
      have hqeq : qd = q0 := hdir.2
      have hg_dvd_A : g0 z ∣ z.2 := Nat.gcd_dvd_left _ _
      have hg_dvd_K : g0 z ∣ K0 z := Nat.gcd_dvd_right _ _
      have hgnum : g0 z * num0 z = z.2 := Nat.mul_div_cancel' hg_dvd_A
      have hgden : g0 z * den0 z = K0 z := Nat.mul_div_cancel' hg_dvd_K
      apply hne
      calc z.2 * q0 = (g0 z * num0 z) * q0 := by rw [hgnum]
        _ = g0 z * (p * q0) := by ring
        _ = g0 z * (p0 * qd) := by rw [hdet_zero]
        _ = (g0 z * qd) * p0 := by ring
        _ = K0 z * p0 := by rw [← hgden]
        _ = p0 * K0 z := by ring
    · refine ⟨0, 1, by norm_num, ?_⟩
      intro z hzS hne
      have hnotlt : ¬ (num0 z : ℝ) - a0 * (den0 z : ℝ) < (G : ℝ) / (B : ℝ) := by
        intro hlt
        exact hex ⟨z, hzS, hlt⟩
      exact le_of_not_gt hnotlt
  obtain ⟨Aint, k, hkpos, hge⟩ := hsel
  let S' : Finset (ℕ × ℕ) := S.filter (fun z => z.2 * k ≠ Aint * K0 z)
  have hS'Cy : ∀ z ∈ S', Cy0 z := by
    intro z hz
    exact (hS z (Finset.mem_filter.mp hz).1).1
  have hd_ge : ∀ z ∈ S', (G : ℝ) ^ 2 / (B : ℝ) ≤ d0 z := by
    intro z hzS'
    have hzS : z ∈ S := (Finset.mem_filter.mp hzS').1
    have hne : z.2 * k ≠ Aint * K0 z := (Finset.mem_filter.mp hzS').2
    have hsub := hge z hzS hne
    have hSfacts := hS z hzS
    have hgge : (G : ℝ) ≤ (g0 z : ℝ) := by exact_mod_cast hSfacts.2.2
    have hgposR : (0 : ℝ) < (g0 z : ℝ) := lt_of_lt_of_le hGposR hgge
    have hzfacts := cy_basic z hSfacts.1
    obtain ⟨hgpos, hnumpos, hdenpos, hcop, hdiffpos, hdeq⟩ := hzfacts
    have hGBpos : (0 : ℝ) < (G : ℝ) / (B : ℝ) := div_pos hGposR hBposR
    have hmul1 : (g0 z : ℝ) * ((G : ℝ) / (B : ℝ)) ≤
        (g0 z : ℝ) * ((num0 z : ℝ) - a0 * (den0 z : ℝ)) :=
      mul_le_mul_of_nonneg_left hsub (le_of_lt hgposR)
    have hmul2 : (G : ℝ) * ((G : ℝ) / (B : ℝ)) ≤
        (g0 z : ℝ) * ((G : ℝ) / (B : ℝ)) :=
      mul_le_mul_of_nonneg_right hgge (le_of_lt hGBpos)
    have heqG : (G : ℝ) ^ 2 / (B : ℝ) = (G : ℝ) * ((G : ℝ) / (B : ℝ)) := by
      field_simp
    rw [heqG]
    rw [hdeq]
    linarith
  let t : ℝ := (G : ℝ) ^ 2 / (B : ℝ)
  have htpos : 0 < t := by positivity
  have htrunc := hVt t htpos S' hS'Cy
  change ∑ z ∈ S', min t (d0 z) ≤ Vt * t ^ (1 - qExp) at htrunc
  have hsum_eq : ∑ z ∈ S', min t (d0 z) = (S'.card : ℝ) * t := by
    have hmin : ∀ z ∈ S', min t (d0 z) = t := by
      intro z hz
      rw [min_eq_left (hd_ge z hz)]
    rw [Finset.sum_congr rfl hmin, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at htrunc
  have hbound : (S'.card : ℝ) ≤ Vt * ((B : ℝ) / (G : ℝ) ^ 2) ^ qExp := by
    have h1 : (S'.card : ℝ) ≤ Vt * t ^ (1 - qExp) / t := by
      rw [le_div_iff₀ htpos]
      simpa [mul_comm] using htrunc
    have ht_rpow : t ^ (1 - qExp) / t = t ^ (-qExp) := by
      have hsub := Real.rpow_sub htpos (1 - qExp) 1
      rw [Real.rpow_one] at hsub
      have hexp : (1 - qExp) - 1 = -qExp := by ring
      rw [hexp] at hsub
      exact hsub.symm
    have ht_inv : (B : ℝ) / (G : ℝ) ^ 2 = t⁻¹ := by
      dsimp only [t]
      field_simp
    have hpow_eq : t ^ (-qExp) = ((B : ℝ) / (G : ℝ) ^ 2) ^ qExp := by
      rw [ht_inv, Real.inv_rpow (le_of_lt htpos), Real.rpow_neg (le_of_lt htpos)]
    calc (S'.card : ℝ) ≤ Vt * t ^ (1 - qExp) / t := h1
      _ = Vt * (t ^ (1 - qExp) / t) := by ring
      _ = Vt * t ^ (-qExp) := by rw [ht_rpow]
      _ = Vt * ((B : ℝ) / (G : ℝ) ^ 2) ^ qExp := by rw [hpow_eq]
  exact ⟨Aint, k, hkpos, hbound⟩
