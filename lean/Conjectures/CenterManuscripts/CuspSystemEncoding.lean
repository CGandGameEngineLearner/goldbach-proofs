import Mathlib
import Conjectures.CenterManuscripts.CuspSystemEncoding.Surj
import Conjectures.CenterManuscripts.CuspSystemEncoding.Const

theorem Conjectures.CenterManuscripts.CuspSystemEncoding : (by
  classical
  exact let sol := fun (e : ℕ) (x y : RatFunc ℚ) => let X := 31 + 219*x; let Y := 166 + 219*y; Y^2 = X^2*Y + 2*3^(12*(e+1))*X^3; ∀ (m : ℕ) (H : Finset (MvPolynomial (Fin (m+1)) ℤ)), (∀ f ∈ H, f.totalDegree ≤ 2) → ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ ∀ e : ℕ, Nonempty ({n : Fin (m+1) → ℤ // n 0 = (e:ℤ)+1 ∧ ∀ f ∈ H, MvPolynomial.eval n f = 0} ≃ {p : RatFunc ℚ × RatFunc ℚ // p.1 ∈ A ∧ p.2 ∈ A ∧ sol e p.1 p.2})) := by
  intro sol m H hdeg
  refine ⟨(CSE.AA m H).map (CSE.iotaA m), (CSE.AA_fg m H).map _, ?_, ?_⟩
  · intro q
    constructor
    · intro hq
      obtain ⟨z, -, hz⟩ := Subalgebra.mem_map.mp hq
      exact CSE.const_int m z q hz
    · rintro ⟨z, rfl⟩
      refine Subalgebra.mem_map.mpr ⟨(z : CSE.BB m), (CSE.AA m H).intCast_mem z, ?_⟩
      simp
  · intro e
    choose fx fy hfx hfy hf1 hf2 using fun (s : {n : Fin (m + 1) → ℤ //
      n 0 = (e : ℤ) + 1 ∧ ∀ f ∈ H, MvPolynomial.eval n f = 0}) =>
      CSE.fwd m H hdeg e s.1 s.2.1 s.2.2
    have hsol : ∀ s, sol e (CSE.iota m (fx s)) (CSE.iota m (fy s)) := by
      intro s
      have hB := CSE.sol_fwd m (CSE.UU m 1 s.1 : CSE.BB m)
        (((CSE.UU m 1 s.1)⁻¹ : (CSE.BB m)ˣ) : CSE.BB m) (CSE.DB m e) (fx s) (fy s)
        (Units.mul_inv _) (hf1 s) (hf2 s)
      have h := congrArg (CSE.iota m) hB
      simp only [map_add, map_mul, map_pow, map_ofNat, CSE.DB] at h
      exact h
    have hX0 : ∀ x : CSE.BB m, (31 + 219 * x : CSE.BB m) ≠ 0 := by
      intro x hx
      apply CSE.not_unit_219 m
      have h : (219 : CSE.BB m) * (-15 - 106 * x) = 1 := by linear_combination (-106) * hx
      exact ⟨⟨219, -15 - 106 * x, h, by rw [mul_comm]; exact h⟩, rfl⟩
    refine ⟨Equiv.ofBijective (fun s => ⟨(CSE.iota m (fx s), CSE.iota m (fy s)),
      Subalgebra.mem_map.mpr ⟨fx s, hfx s, rfl⟩, Subalgebra.mem_map.mpr ⟨fy s, hfy s, rfl⟩,
      hsol s⟩) ⟨?_, ?_⟩⟩
    · intro s s' hss
      have h1 := congrArg (fun p => p.1.1) hss
      have h2 := congrArg (fun p => p.1.2) hss
      simp only at h1 h2
      have ex := CSE.iota_inj m h1
      have ey := CSE.iota_inj m h2
      have k1 : (31 + 219 * fx s) * ((CSE.UU m 1 s.1 : CSE.BB m) - CSE.DB m e) =
          166 + 219 * fy s := by
        rw [hf1, hf2]; ring
      have k2 : (31 + 219 * fx s') * ((CSE.UU m 1 s'.1 : CSE.BB m) - CSE.DB m e) =
          166 + 219 * fy s' := by
        rw [hf1, hf2]; ring
      rw [ex, ey] at k1
      have k3 := mul_left_cancel₀ (hX0 _) (k1.trans k2.symm)
      exact Subtype.ext (CSE.UU_inj m _ _ (sub_left_inj.mp k3))
    · rintro ⟨⟨px, py⟩, hpx, hpy, hs⟩
      obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hpx
      obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp hpy
      have hsB : (166 + 219 * y) ^ 2 = (31 + 219 * x) ^ 2 * (166 + 219 * y) +
          CSE.DB m e * (31 + 219 * x) ^ 3 := by
        apply CSE.iota_inj m
        simp only [map_add, map_mul, map_pow, map_ofNat, CSE.DB]
        exact hs
      obtain ⟨n, hn0, hz, h1, h2⟩ := CSE.surj m H hdeg e x y hx hy hsB
      refine ⟨⟨n, hn0, hz⟩, ?_⟩
      have hV : (CSE.UU m 1 n : CSE.BB m) * (((CSE.UU m 1 n)⁻¹ : (CSE.BB m)ˣ) : CSE.BB m) = 1 :=
        Units.mul_inv _
      have e1 := hf1 ⟨n, hn0, hz⟩
      have e2 := hf2 ⟨n, hn0, hz⟩
      have n219 : (219 : CSE.BB m) ≠ 0 := by norm_num
      have exx : fx ⟨n, hn0, hz⟩ = x := by
        refine mul_left_cancel₀ n219 ?_
        linear_combination e1 - (((CSE.UU m 1 n)⁻¹ : (CSE.BB m)ˣ) : CSE.BB m) * h2 +
          (31 + 219 * x) * hV
      have exy : fy ⟨n, hn0, hz⟩ = y := by
        refine mul_left_cancel₀ n219 ?_
        linear_combination e2 + h1 - ((CSE.UU m 1 n : CSE.BB m) - CSE.DB m e) *
          (((CSE.UU m 1 n)⁻¹ : (CSE.BB m)ˣ) : CSE.BB m) * h2 +
          ((CSE.UU m 1 n : CSE.BB m) - CSE.DB m e) * (31 + 219 * x) * hV
      refine Subtype.ext (Prod.ext ?_ ?_)
      · show CSE.iota m (fx ⟨n, hn0, hz⟩) = (CSE.iotaA m) x
        rw [exx]; rfl
      · show CSE.iota m (fy ⟨n, hn0, hz⟩) = (CSE.iotaA m) y
        rw [exy]; rfl
