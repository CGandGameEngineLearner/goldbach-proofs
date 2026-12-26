import Conjectures.TriangleLogSaving.Pa05.OV.Algebra
import Conjectures.TriangleLogSaving.Pa05.OV.Roots

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

lemma lookup {T : Finset ℕ} (a : recovers T) : T ∈ catalog :=
  mem_image.mpr ⟨_,mem_range.mpr a.1,a.2⟩

lemma three (i j k : ℕ) (a b c : ℝ)
    (p : (u i : ℝ)*a + u j*b + u k*c = 0)
    (q : (v i : ℝ)*a + v j*b + v k*c = 0)
    (t : (w i : ℝ)*a + w j*b + w k*c = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (test : test3 i j k) : ({i,j,k} : Finset ℕ) ∈ catalog := by
  have z : (minor i j : ℝ) * b + (minor i k : ℝ) * c = 0 := by
    simp only [minor, Int.cast_sub, Int.cast_mul]
    linear_combination (u i : ℝ)*q - (v i : ℝ)*p
  have y : -(minor i j : ℝ) * a + (minor j k : ℝ) * c = 0 := by
    simp only [minor, Int.cast_sub, Int.cast_mul]
    linear_combination (u j : ℝ)*q - (v j : ℝ)*p
  rcases test with ns|⟨ij,ik⟩|⟨ik,ij⟩|⟨jk,ij⟩|pass
  · have h : ((w i * minor j k - w j * minor i k + w k * minor i j : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast ns
    simp only [minor,Int.cast_add,Int.cast_sub,Int.cast_mul] at h
    exact (ha (nonsingular _ _ _ _ _ _ _ _ _ _ _ _ h t p q).1).elim
  · rw [ij,Int.cast_zero,zero_mul,zero_add] at z
    exact (hc ((mul_eq_zero.mp z).resolve_left (by exact_mod_cast ik))).elim
  · rw [ik,Int.cast_zero,zero_mul,add_zero] at z
    exact (hb ((mul_eq_zero.mp z).resolve_left (by exact_mod_cast ij))).elim
  · rw [jk,Int.cast_zero,zero_mul,add_zero,neg_mul,neg_eq_zero] at y
    exact (ha ((mul_eq_zero.mp y).resolve_left (by exact_mod_cast ij))).elim
  · exact lookup pass

lemma two {i j : ℕ} (hi : i ∈ I) (hj : j ∈ nbr i) {a b : ℝ}
    (p : (u i : ℝ)*a + u j*b = 0) (q : (v i : ℝ)*a + v j*b = 0)
    (hb : b ≠ 0) : ({i,j} : Finset ℕ) ∈ catalog := by
  have z : (minor i j : ℝ) * b = 0 := by
    simp only [minor, Int.cast_sub, Int.cast_mul]
    linear_combination (u i : ℝ)*q - (v i : ℝ)*p
  apply lookup
  exact ((roots i hi).2 j hj).1.resolve_left fun h =>
    hb ((mul_eq_zero.mp z).resolve_left (by exact_mod_cast h))

lemma classify (s : ℕ → ℝ) (i j k : ℕ) (hi : i ∈ I)
    (ji : j ∈ I) (ki : k ∈ I) (hj : j ∈ nbr i) (hk : k ∈ nbr i ∩ nbr j)
    (p : (u i : ℝ)*s i + u j*s j + u k*s k = 0)
    (q : (v i : ℝ)*s i + v j*s j + v k*s k = 0)
    (t : (w i : ℝ)*s i + w j*s j + w k*s k = 0)
    (nz : s i ≠ 0 ∨ s j ≠ 0 ∨ s k ≠ 0) :
    ({i,j,k} : Finset ℕ).filter (fun z => s z ≠ 0) ∈ catalog := by
  classical
  have one {x : ℕ} (hx : x ∈ I) (h : (u x : ℝ) * s x = 0) : s x = 0 :=
    (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (roots x hx).1)
  have ⟨a,b⟩ := mem_inter.mp hk
  by_cases z : s i = 0
  · by_cases y : s j = 0
    · simp only [z,y,mul_zero,zero_add] at p
      exact (nz.elim (· z) (fun c => c.elim (· y) (· (one ki p)))).elim
    by_cases x : s k = 0
    · simp only [z,x,mul_zero,zero_add,add_zero] at p
      exact (y (one ji p)).elim
    simp only [z,mul_zero,zero_add] at p q
    simpa [filter_insert,filter_singleton,z,y,x] using two ji b p q x
  by_cases y : s j = 0
  · by_cases x : s k = 0
    · simp only [y,x,mul_zero,add_zero] at p
      exact (z (one hi p)).elim
    simp only [y,mul_zero,add_zero] at p q
    simpa [filter_insert,filter_singleton,z,y,x] using two hi a p q x
  by_cases x : s k = 0
  · simp only [x,mul_zero,add_zero] at p q
    simpa [filter_insert,filter_singleton,z,y,x] using two hi hj p q y
  simpa [filter_insert,filter_singleton,z,y,x] using three i j k (s i) (s j) (s k) p q t z y x
    (((roots i hi).2 j hj).2 k hk)

end XFour
