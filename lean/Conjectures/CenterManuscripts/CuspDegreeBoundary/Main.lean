import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Aniso
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Para
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Coef
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Sys

/-! Assembly: the ring A = image of A'' in Q(S) satisfies the four properties of Good,
hence the degree-two clause; the cubic clause comes from the equation encoding. -/

open Polynomial

namespace CDB
noncomputable section

variable (m : ℕ) (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))

def Am : Subalgebra ℤ RF := (AA m H).map (iotaA m)

theorem mem_Am {x : RF} (hx : x ∈ Am m H) : ∃ z : BB m, z ∈ AA m H ∧ iota m z = x := by
  obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hx
  exact ⟨z, hz, rfl⟩

theorem UU_zero : (UU m 0 (fun _ => 0) : BB m) = 1 := by
  simp [UU]

theorem good_Am : Good (Am m H) where
  const := by
    intro q hq
    obtain ⟨z, -, hz⟩ := mem_Am m H hq
    exact const_int m z q (by rw [hz, eq_ratCast])
  torus := by
    intro u v hu hv c hc huv
    obtain ⟨z1, hz1, rfl⟩ := mem_Am m H hu
    obtain ⟨z2, -, rfl⟩ := mem_Am m H hv
    have h12 : z1 * z2 = (c : BB m) := by
      apply iota_inj m
      rw [map_mul, huv, map_intCast]
    obtain ⟨num, den, k, n, hnum, hden, h⟩ := unit_form m z1 z2 c hc h12
    obtain ⟨rfl, rfl⟩ := unit_trivial m H z1 hz1 num den k n hnum h
    rw [UU_zero, mul_one] at h
    refine ⟨(num : ℚ) / den, ?_⟩
    have h1 := congrArg (iota m) h
    rw [map_mul, map_intCast, map_intCast] at h1
    have hd : (den : RF) ≠ 0 := by exact_mod_cast hden
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff hd, mul_comm, h1]
  aniso := by
    intro P Y hP hY D N hD hN h
    obtain ⟨zP, -, rfl⟩ := mem_Am m H hP
    obtain ⟨zY, -, rfl⟩ := mem_Am m H hY
    exact aniso_B m zP zY D N hD hN h
  para := by
    intro t s1 s2 ht hs1 hs2 M hM a1 b1 c1 a2 b2 c2 e1 e2
    obtain ⟨zt, -, rfl⟩ := mem_Am m H ht
    obtain ⟨z1, -, rfl⟩ := mem_Am m H hs1
    obtain ⟨z2, -, rfl⟩ := mem_Am m H hs2
    have hMn : ((M.natAbs : ℕ) : BB m) ∣ (M : BB m) := by
      have := map_dvd (Int.castRingHom (BB m)) (Int.natAbs_dvd.mpr (dvd_refl M))
      simpa using this
    have d1 : ((M.natAbs : ℕ) : BB m) ∣ qv (a1, b1, c1) zt := by
      refine dvd_trans hMn ⟨z1, ?_⟩
      apply iota_inj m
      simp only [qv, map_add, map_mul, map_pow, map_intCast]
      exact e1
    have d2 : ((M.natAbs : ℕ) : BB m) ∣ qv (a2, b2, c2) zt := by
      refine dvd_trans hMn ⟨z2, ?_⟩
      apply iota_inj m
      simp only [qv, map_add, map_mul, map_pow, map_intCast]
      exact e2
    obtain ⟨z, hz⟩ := para_all m M.natAbs (Int.natAbs_pos.mpr hM) [(a1, b1, c1), (a2, b2, c2)] zt
      (by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact d1
        · exact d2)
    refine ⟨z, ?_, ?_⟩
    · have := hz (a1, b1, c1) (by simp)
      simp only [qv, Int.cast_id] at this
      exact Int.natAbs_dvd.mp this
    · have := hz (a2, b2, c2) (by simp)
      simp only [qv, Int.cast_id] at this
      exact Int.natAbs_dvd.mp this

theorem deg2_clause (f : MvPolynomial (Fin 2) ℤ) (hf : f.totalDegree ≤ 2) :
    (∃ x y : RatFunc ℚ, x ∈ Am m H ∧ y ∈ Am m H ∧ MvPolynomial.aeval ![x, y] f = 0) ↔
      ∃ u v : ℤ, MvPolynomial.eval ![u, v] f = 0 := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    rw [MvPolynomial.aeval_def, eval₂_deg2 _ f hf] at h
    simp only [eq_intCast] at h
    obtain ⟨u, v, huv⟩ := conic (Am m H) (good_Am m H) hx hy _ _ _ _ _ _ h
    exact ⟨u, v, by rw [eval_deg2 f hf]; exact huv⟩
  · rintro ⟨u, v, h⟩
    refine ⟨u, v, intCast_mem _ u, intCast_mem _ v, ?_⟩
    rw [MvPolynomial.aeval_def, eval₂_deg2 _ f hf]
    simp only [eq_intCast]
    rw [eval_deg2 f hf] at h
    have h' : (((cf f 2 0 * u ^ 2 + cf f 1 1 * u * v + cf f 0 2 * v ^ 2 + cf f 1 0 * u +
      cf f 0 1 * v + cf f 0 0 : ℤ)) : RatFunc ℚ) = 0 := by rw [h]; simp
    push_cast at h'
    exact h'

theorem cubic_iff (hdeg : ∀ f ∈ H, f.totalDegree ≤ 2) (e : ℕ) :
    (∃ x y : RatFunc ℚ, x ∈ Am m H ∧ y ∈ Am m H ∧
      (166 + 219 * y) ^ 2 = (31 + 219 * x) ^ 2 * (166 + 219 * y) +
        2 * 3 ^ (12 * (e + 1)) * (31 + 219 * x) ^ 3) ↔
      ∃ n : Fin (m + 1) → ℤ, n 0 = (e : ℤ) + 1 ∧ ∀ f ∈ H, MvPolynomial.eval n f = 0 := by
  constructor
  · rintro ⟨px, py, hpx, hpy, hs⟩
    obtain ⟨x, hx, rfl⟩ := mem_Am m H hpx
    obtain ⟨y, hy, rfl⟩ := mem_Am m H hpy
    have hsB : (166 + 219 * y) ^ 2 = (31 + 219 * x) ^ 2 * (166 + 219 * y) +
        DB m e * (31 + 219 * x) ^ 3 := by
      apply iota_inj m
      simp only [map_add, map_mul, map_pow, map_ofNat, DB]
      exact hs
    obtain ⟨n, hn0, hz, -, -⟩ := surj m H hdeg e x y hx hy hsB
    exact ⟨n, hn0, hz⟩
  · rintro ⟨n, hn0, hz⟩
    obtain ⟨x, y, hx, hy, h1, h2⟩ := fwd m H hdeg e n hn0 hz
    have hB := sol_fwd m (UU m 1 n : BB m) (((UU m 1 n)⁻¹ : (BB m)ˣ) : BB m) (DB m e) x y
      (Units.mul_inv _) h1 h2
    refine ⟨iota m x, iota m y, Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩,
      Subalgebra.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    have h := congrArg (iota m) hB
    simp only [map_add, map_mul, map_pow, map_ofNat, DB] at h
    exact h

end
end CDB
