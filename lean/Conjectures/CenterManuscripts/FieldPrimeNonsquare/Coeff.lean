import Mathlib
import Conjectures.CenterManuscripts.FieldPrimeNonsquare.CodeSize

namespace FieldBound
open Polynomial
noncomputable def polyAt (l : List ℚ) (j : ℕ) : ℚ[X] :=
  ((l.zipIdx j).map (fun t => C t.1 * X^t.2 : ℚ × ℕ → ℚ[X])).sum
noncomputable def pol (l : List ℚ) := polyAt l 0

theorem coeff_info (l : List ℚ) (j i : ℕ) (h : (polyAt l j).coeff i ≠ 0) :
    j ≤ i ∧ i < j+l.length ∧ (polyAt l j).coeff i ∈ l := by
  induction l generalizing j with
  | nil => simp [polyAt] at h
  | cons a l ih =>
    have he : (polyAt (a::l) j).coeff i =
        (if i = j then a else 0) + (polyAt l (j+1)).coeff i := by
      simp only [polyAt,List.zipIdx_cons,List.map_cons,List.sum_cons,coeff_add,coeff_C_mul_X_pow]
    rw [he] at h ⊢
    by_cases hij : i = j
    · have hz : (polyAt l (j+1)).coeff i = 0 := by
        by_contra hn
        have := (ih (j+1) hn).1
        omega
      rw [hz]; simp [hij]
    · simp only [ite_eq_right hij,zero_add] at h ⊢
      obtain ⟨h1,h2,h3⟩ := ih (j+1) h
      exact ⟨by omega,by simp only [List.length_cons];omega,List.mem_cons_of_mem _ h3⟩

theorem deg_le (l : List ℚ) : (pol l).natDegree ≤ l.length := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_contra hn
  have := (coeff_info l 0 i hn).2.1
  omega

def den (l : List ℚ) := (size l).factorial

theorem root_integral {K : Type} [Field K] [NumberField K] {a : K} {l : List ℚ}
    (hm : (pol l).Monic) (ha : aeval a (pol l) = 0) : IsIntegral ℤ ((den l : K)*a) := by
  have hl : (pol l).scaleRoots (den l:ℚ) ∈ lifts (algebraMap ℤ ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    by_cases hz : (pol l).coeff i = 0
    · exact ⟨0,by simp [hz]⟩
    rcases lt_or_eq_of_le (le_natDegree_of_ne_zero hz) with hi|hi
    · let q := (pol l).coeff i
      have hd : q.den ∣ den l := Nat.dvd_factorial q.den_pos
        (size_bound (coeff_info l 0 i hz).2.2).2
      obtain ⟨u,hu⟩ := hd
      obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (pol l).natDegree-i ≠ 0)
      refine ⟨q.num*(u:ℤ)*(den l:ℤ)^r,?_⟩
      change ((q.num*(u:ℤ)*(den l:ℤ)^r:ℤ):ℚ) = q * (den l:ℚ)^_
      rw [hr,pow_succ]
      have hq : q*(den l:ℚ) = (q.num:ℚ)*u := by
        rw [hu,Nat.cast_mul,← mul_assoc]
        have hv := (div_eq_iff (by exact_mod_cast q.den_pos.ne' : (q.den:ℚ) ≠ 0)).mp q.num_div_den
        rw [hv]
      push_cast
      rw [← hq];ring
    · exact ⟨1,by simp [hi,hm.coeff_natDegree]⟩
  obtain ⟨g,hg,_,hmon⟩ := lifts_and_natDegree_eq_and_monic hl ((monic_scaleRoots_iff _).mpr hm)
  refine ⟨g,hmon,?_⟩
  rw [← aeval_def,← aeval_map_algebraMap ℚ, hg, aeval_def,← map_natCast (algebraMap ℚ K) (den l)]
  exact scaleRoots_eval₂_eq_zero _ ((aeval_def _ _).symm.trans ha)

theorem root_bound {K : Type} [Field K] [NumberField K] {a : K} {l : List ℚ}
    (hm : (pol l).Monic) (ha : aeval a (pol l) = 0) (σ : K →ₐ[ℚ] ℂ) :
    ‖σ a‖ ≤ (size l:ℝ)+1 := by
  let g := (pol l).map (algebraMap ℚ ℂ)
  have hg : g.Monic := hm.map _
  have hr : g.IsRoot (σ a) := by
    unfold g; rw [IsRoot.def,eval_map_algebraMap,aeval_algHom_apply,ha,map_zero]
  have hh : g.cauchyBound ≤ (size l:NNReal)+1 := by
    rw [cauchyBound,hg.leadingCoeff,nnNorm_one,div_one]
    apply add_le_add_left
    apply Finset.sup_le
    intro i _
    change ‖((pol l).map (algebraMap ℚ ℂ)).coeff i‖₊ ≤ _
    rw [coeff_map]
    by_cases hz : (pol l).coeff i = 0
    · simp [hz]
    let q := (pol l).coeff i
    have hq : q.num.natAbs ≤ size l := (size_bound (coeff_info l 0 i hz).2.2).1
    change ‖(q:ℂ)‖ ≤ (↑(size l:NNReal):ℝ)
    rw [Rat.cast_def,norm_div,Complex.norm_intCast,Complex.norm_natCast,NNReal.coe_natCast]
    apply le_trans (div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos : (1:ℝ) ≤ q.den))
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast hq
  exact_mod_cast (hr.norm_lt_cauchyBound hg.ne_zero).le.trans hh
end FieldBound
