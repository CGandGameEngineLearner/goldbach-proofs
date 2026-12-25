import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.Final2

/-! Conjunct (1) for the explicit polynomial map (phiS C' rr) P built from coreC-type data
(copy of SIO.target with the data as hypotheses). -/

namespace SurfaceImaginaryGrowth

open SurfaceCore SurfaceDigitLength SIO

/-- The constant C' of the substitution. -/
noncomputable def cC (T0 C r C2 : ℕ) (R0 : ℝ) : ℕ := T0 + ⌈R0⌉₊ + C * (1 + C2) ^ (r + 1) * 4 ^ (r + 1) + 1

set_option maxHeartbeats 2000000 in
theorem conj1_of (W : ℕ → Prop) (P : MvPolynomial (Fin 3) A2) (T0 C r C2 : ℕ) (R0 : ℝ)
    (htd : P.totalDegree = 3) (hT0 : 2 ≤ T0)
    (hcomp : ∀ e : ℕ, W e → ∀ M : ℕ, ∃ (X Y Z : ℤ → ℤ) (c k : ℕ), ∀ T : ℤ, (T0 : ℤ) ≤ T →
        evP P T e (X T) (Y T) (Z T) = 0 ∧ T ^ M ≤ Z T ∧ Z T ≤ Z (T + 1) ∧
          Z T ≤ (c : ℤ) * T ^ k)
    (hsound : ∀ (q : Qd) (T : ℂ), IsO q T → R0 ≤ ‖T‖ → ∀ e : ℕ, (e : ℝ) ≤ ‖T‖ →
        ∀ x y z : ℂ, IsO q x → IsO q y → IsO q z → evPC P T e x y z = 0 →
        (T.im = 0 → x.im = 0 ∧ y.im = 0 ∧ z.im = 0) ∧
        (W e ∨ ∃ n : ℕ, ‖T‖ ≤ (C : ℝ) * (1 + (e : ℝ) + (n : ℝ)) ^ r ∧
          ‖T‖ ^ n ≤ ‖T‖ ^ C2 * max 1 ‖z‖)) :
    (MvPolynomial.map (phiS (cC T0 C r C2 R0) (r + 1)) P).totalDegree = 3 ∧
    ∀ e b : ℕ, 2 ≤ b → ∀ A : Subring ℂ, (∃ ω : ℂ, ω.im ≠ 0 ∧ IsIntegral ℤ ω ∧
      ∃ a b : ℤ, ω^2+a*ω+b=0 ∧ ∀ z : ℂ, (z ∈ A ↔ ∃ x y : ℤ, z = x+y*ω)) →
      (W e ↔ ∃ v : (Fin 4 → ℂ), (∀ i, v i ∈ A) ∧
        MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(e:ℂ),(b:ℂ),v 0])
          ![v 1,v 2,v 3] (MvPolynomial.map (phiS (cC T0 C r C2 R0) (r + 1)) P) = 0 ∧
        ∃ t : ℕ, v 0 = t ∧ ((v 3=0 ∧ t=0) ∨ (0<t ∧ (b:ℝ)^(t-1) ≤ ‖v 3‖ ∧ ‖v 3‖ < (b:ℝ)^t))) := by
  set rr := r + 1 with hrr
  set C' : ℕ := cC T0 C r C2 R0 with hC'
  have hC'e : C' = T0 + ⌈R0⌉₊ + C * (1 + C2) ^ rr * 4 ^ rr + 1 := rfl
  have hC1 : 1 ≤ C' := by omega
  have hrr1 : 1 ≤ rr := by omega
  have hT0C : T0 ≤ C' := by omega
  have hR0C : R0 ≤ (C' : ℝ) := by
    have h1 := Nat.le_ceil R0
    have h2 : ((⌈R0⌉₊ : ℕ) : ℝ) ≤ (C' : ℝ) := by exact_mod_cast (by omega : ⌈R0⌉₊ ≤ C')
    linarith
  have hCC : (C : ℝ) * (1 + C2) ^ rr * 4 ^ rr < C' := by
    have : C * (1 + C2) ^ rr * 4 ^ rr < C' := by omega
    exact_mod_cast this
  refine ⟨by rw [totalDegree_phiS C' rr hC1 hrr1]; exact htd, ?_⟩
  intro e b hb A hA
  obtain ⟨ω, him, -, a, b', heq, hm⟩ := hA
  let q : Qd := ⟨ω, a, b', him, heq⟩
  have hm' : ∀ z : ℂ, z ∈ A ↔ ∃ x y : ℤ, z = x + y * q.ω := hm
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  -- soundness for a zero in the order
  have key : ∀ v : Fin 4 → ℂ, (∀ i, v i ∈ A) →
      MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(e : ℂ), (b : ℂ), v 0])
        ![v 1, v 2, v 3] (MvPolynomial.map (phiS C' rr) P) = 0 →
      ((v 0).im = 0 → ∀ i, ∃ n : ℤ, v i = n) ∧
      ((∃ t : ℕ, ((v 3 = 0 ∧ t = 0) ∨ (0 < t ∧ (b : ℝ) ^ (t - 1) ≤ ‖v 3‖ ∧ ‖v 3‖ < (b : ℝ) ^ t))
        ∧ (t : ℝ) ≤ ‖v 0‖) → W e) := by
    intro v hv hZ
    rw [Z_eq] at hZ
    have hvO : ∀ i, IsO q (v i) := fun i => memA_O hm' (hv i)
    have hu := two_mul_add_one_ne hm' (hv 0)
    obtain ⟨hTb, hTlow, hTC⟩ := Tc_lower C' rr hC1 hrr1 e b (hvO 0) hu
    set T := Tc C' rr e b (v 0) with hT
    have hTO : IsO q T := by
      rw [hT, Tc]
      exact (IsO.natCast _).mul ((((IsO.natCast 2).add (IsO.natCast e)).add (IsO.natCast b)).add
        (((((IsO.natCast 2).add (IsO.natCast e)).add (IsO.natCast b)).pow 2).mul
          ((((IsO.natCast 2).mul (hvO 0)).add IsO.one).pow 2)) |>.pow rr) |> fun h => by
            simpa using h
    have he : (e : ℝ) ≤ ‖T‖ := by
      have : (0 : ℝ) ≤ b := by positivity
      linarith
    obtain ⟨hint, hWor⟩ := hsound q T hTO (hR0C.trans hTC) e he (v 1) (v 2) (v 3)
      (hvO 1) (hvO 2) (hvO 3) hZ
    refine ⟨fun him0 => ?_, fun ⟨t, hlen, ht⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := memA_int hm' (hv 0) him0
      have hTr : T.im = 0 := by
        rw [hT, hn, Tc_intZ]; simp
      obtain ⟨h1, h2, h3⟩ := hint hTr
      intro i; fin_cases i
      · exact ⟨n, hn⟩
      · exact memA_int hm' (hv 1) h1
      · exact memA_int hm' (hv 2) h2
      · exact memA_int hm' (hv 3) h3
    · rcases hWor with hW' | ⟨n, h1, h2⟩
      · exact hW'
      · exfalso
        have hT1 : 1 < ‖T‖ := by
          have : (0 : ℝ) ≤ e := by positivity
          linarith
        exact digit_contra (C := C) (C2 := C2) (r := r) (rr := rr) (n := n) (t := t) (e := e)
          (C' := C') (by omega) (show (b : ℝ) ≤ ‖T‖ by
            have : (0 : ℝ) ≤ e := by positivity
            linarith) hb1 hT1 (norm_nonneg _) ht hTlow hCC h1 h2 (max_le_of_len b hb hlen)
  refine ⟨fun hWe => ?_, fun ⟨v, hv, hZ, t, ht, hlen⟩ => ?_⟩
  · obtain ⟨x, y, z, hz⟩ := complete_exists (rr := rr) hT0C e b hb (hcomp e hWe)
    refine ⟨![((dig b z : ℕ) : ℂ), (x : ℂ), (y : ℂ), (z : ℂ)], ?_, ?_, dig b z, rfl, ?_⟩
    · intro i; fin_cases i
      · simpa using int_memA hm' ((dig b z : ℕ) : ℤ)
      · exact int_memA hm' x
      · exact int_memA hm' y
      · exact int_memA hm' z
    · rw [Z_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [Tc_int, evPC_int, hz]; simp
    · simpa using len_of_dig b hb z
  · exact (key v hv hZ).2 ⟨t, hlen, by rw [ht]; simp⟩

end SurfaceImaginaryGrowth
