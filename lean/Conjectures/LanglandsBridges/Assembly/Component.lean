import Mathlib

namespace V1Assembly

-- The binomial recurrence is adapted from the community proof of
-- Conjectures.LanglandsBridges.BridgeCyclicJordanEnvelope.
private theorem coordPoly {n : ℕ} (u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : IsNilpotent (u.val - 1)) (e : ℤ) (i j : Fin n) :
    ∃ p : Polynomial ℂ, ∀ b : ℤ, p.eval (b : ℂ) = (u ^ (e*b)).val i j := by
    obtain ⟨m, hm⟩ := hu
    set N := u.val - 1 with hN
    have huN : u.val = 1 + N := by rw [hN]; abel
    let W : ℤ → Matrix (Fin n) (Fin n) ℂ := fun z =>
      ∑ i ∈ Finset.range (m + 1), ((Ring.choose z i : ℤ) : ℂ) • N ^ i
    have hW0 : W 0 = 1 := by
      simp only [W]
      rw [Finset.sum_range_succ']
      simp [Ring.choose_zero_succ]
    have hW1 : ∀ z, W (z + 1) = u.val * W z := by
      intro z
      have h1 : W (z + 1) = (∑ i ∈ Finset.range m, ((Ring.choose z i : ℤ) : ℂ) • N ^ (i + 1))
          + W z := by
        simp only [W]
        rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => ((Ring.choose z i : ℤ) : ℂ) • N ^ i),
          ← add_assoc, ← Finset.sum_add_distrib]
        simp only [Ring.choose_succ_succ, Ring.choose_zero_right, Int.cast_add, add_smul]
      have h2 : N * W z = ∑ i ∈ Finset.range m, ((Ring.choose z i : ℤ) : ℂ) • N ^ (i + 1) := by
        simp only [W]
        rw [Finset.sum_range_succ, hm, smul_zero, mul_add, mul_zero, Finset.mul_sum]
        simp [pow_succ']
      rw [h1, huN, add_mul, one_mul, h2, add_comm]
    have hWz : ∀ z : ℤ, (u ^ z).val = W z := by
      intro z
      induction z using Int.induction_on with
      | zero => simp [hW0]
      | succ i ih => rw [hW1, ← ih, add_comm, zpow_add, zpow_one, Units.val_mul]
      | pred i ih =>
        have h1 := hW1 (-(i : ℤ) - 1)
        rw [sub_add_cancel, ← ih] at h1
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Units.val_mul, h1, ← mul_assoc,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, ← sub_eq_neg_add]
    have hch : ∀ (z : ℤ) (i : ℕ), ((Ring.choose z i : ℤ) : ℂ)
        = (descPochhammer ℂ i).eval (z : ℂ) * ((i.factorial : ℂ))⁻¹ := by
      intro z i
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose z i
      rw [← Polynomial.eval_eq_smeval] at h1
      rw [← descPochhammer_eval_cast, h1]
      have : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
      push_cast [nsmul_eq_mul]
      field_simp
    refine ⟨∑ l ∈ Finset.range (m+1), (descPochhammer ℂ l).comp
      (Polynomial.C (e : ℂ) * Polynomial.X) * Polynomial.C ((l.factorial : ℂ)⁻¹) *
        Polynomial.C ((N ^ l) i j), ?_⟩
    intro b
    rw [hWz]
    simp [W, Matrix.sum_apply, Polynomial.eval_finsetSum, Polynomial.eval_comp, hch]

theorem unipotentComponent {B D : Type*} [Group B] [Group D] [Finite D] [DecidableEq D]
    {n : ℕ} (θ : B →* D) (ι : B →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (P : MvPolynomial (Bool × Fin n × Fin n) ℂ)
    (hP : ∀ x : B, MvPolynomial.eval (fun s : Bool × Fin n × Fin n =>
      (if s.1 then ι x else (ι x)⁻¹).val s.2.1 s.2.2) P = if θ x = 1 then 1 else 0)
    (u : B) (hu : IsNilpotent ((ι u).val - 1)) : θ u = 1 := by
  let val := fun (z : ℤ) (s : Bool × Fin n × Fin n) =>
    (if s.1 then ι (u ^ z) else (ι (u ^ z))⁻¹).val s.2.1 s.2.2
  have poly : ∃ p : Polynomial ℂ, ∀ z : ℤ,
      p.eval (z : ℂ) = MvPolynomial.eval (val z) P := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C x => exact ⟨Polynomial.C x, by simp⟩
    | add a b ha hb =>
      obtain ⟨p,hp⟩ := ha
      obtain ⟨q,hq⟩ := hb
      exact ⟨p + q, by simp [hp, hq]⟩
    | mul_X a s ha =>
      obtain ⟨p,hp⟩ := ha
      obtain ⟨q,hq⟩ := coordPoly (ι u) hu (if s.1 then 1 else -1) s.2.1 s.2.2
      refine ⟨p*q, fun z => ?_⟩
      cases hs : s.1 <;> simp [hp, hq, val, hs]
  obtain ⟨p,hp⟩ := poly
  have ev (z : ℤ) : p.eval (z : ℂ) = if θ (u ^ z) = 1 then 1 else 0 :=
    (hp z).trans (hP _)
  let d := orderOf (θ u)
  have hd : 0 < d := orderOf_pos _
  have h : p - 1 = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have inj : Function.Injective (fun r : ℕ => ((d*r : ℕ) : ℂ)) := by
      intro a b hab
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.cast_injective (R := ℂ) hab)
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨r, rfl⟩
    have he := ev (d*r : ℕ)
    simp only [Int.cast_natCast, zpow_natCast, map_pow, pow_mul, d, pow_orderOf_eq_one,
      one_pow, ite_true] at he
    change Polynomial.eval (↑(d * r) : ℂ) (p - 1) = 0
    rw [Polynomial.eval_sub, Polynomial.eval_one, sub_eq_zero]
    exact he
  by_contra hn
  simpa [sub_eq_zero.mp h, hn] using ev 1

#print axioms unipotentComponent
end V1Assembly
