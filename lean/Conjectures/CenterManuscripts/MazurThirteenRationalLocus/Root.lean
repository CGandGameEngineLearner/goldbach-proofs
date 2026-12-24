import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Core

namespace X13.Cover

open Polynomial NumberField

noncomputable section

private def FZ : ℤ[X] := X^6 + 2*X^5 + X^4 + 2*X^3 + 6*X^2 + 4*X + 1

private theorem cast_FZ : FZ.map (Int.castRingHom ℚ) = F := by simp [FZ, F]

private theorem FZ_monic : FZ.Monic := by unfold FZ; monicity!

theorem deg_F : F.natDegree = 6 := by unfold F; compute_degree!

theorem monic_F : F.Monic := by unfold F; monicity!

private theorem no_real_root (x : ℝ) : ¬ (FZ.map (Int.castRingHom ℝ)).IsRoot x := by
  simp [IsRoot, FZ]
  intro h
  have hz : (x^3 + x^2 - 2*x - 1)^2 + (2*x*(x+1))^2 = 0 := by
    linear_combination h
  have hm : 2*x*(x+1) = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [hz, sq_nonneg (x^3+x^2-2*x-1), sq_nonneg (2*x*(x+1))]
  rcases mul_eq_zero.mp hm with ht | ht
  · have : x = 0 := (mul_eq_zero.mp ht).resolve_left (by norm_num)
    subst x
    norm_num at h
  · have : x = -1 := by linarith
    subst x
    norm_num at h

private theorem irred_Z : Irreducible FZ := by
  have hd : FZ.natDegree = 6 := by unfold FZ; compute_degree!
  have h1 : FZ ≠ 1 := by intro h; simp [h] at hd
  apply (FZ_monic.irreducible_iff_lt_natDegree_lt h1).mpr
  intro p hp hl hdiv
  rw [Finset.mem_Ioc, hd] at hl
  let r := Int.castRingHom (ZMod 2)
  let M : (ZMod 2)[X] := X^3 + X^2 + 1
  have hm : M.natDegree = 3 := by unfold M; compute_degree!
  have hi : Irreducible M := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hm]; decide)
    have hh : ∀ x : ZMod 2, x^3 + x^2 + 1 ≠ 0 := by decide
    simpa [IsRoot, M] using hh
  have hr : FZ.map r = M^2 := by
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      simpa using CharP.cast_eq_zero ((ZMod 2)[X]) 2
    simp [FZ, M, r]
    linear_combination (2*X^2 + 2*X) * h2
  have hdv := Polynomial.map_dvd r hdiv
  rw [hr] at hdv
  have hgp : M ∣ p.map r := by
    by_contra h
    apply not_isUnit_of_natDegree_pos (p.map r) (by rw [hp.natDegree_map]; exact hl.1)
    exact (hi.coprime_iff_not_dvd.mpr h).symm.pow_right.isUnit_of_dvd hdv
  have hge := natDegree_le_of_dvd hgp (hp.map r).ne_zero
  rw [hm, hp.natDegree_map] at hge
  have ho : Odd (p.map (Int.castRingHom ℝ)).natDegree := by
    rw [hp.natDegree_map, show p.natDegree = 3 by omega]
    decide
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree ho
  obtain ⟨q, hq⟩ := Polynomial.map_dvd (Int.castRingHom ℝ) hdiv
  exact no_real_root x (by rw [hq]; simp [IsRoot, hx.eq_zero])

theorem irred_F : Irreducible F := by
  rw [← cast_FZ]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast FZ_monic.isPrimitive).mp irred_Z

instance : Fact (Irreducible F) := ⟨irred_F⟩

abbrev K := AdjoinRoot F

def z : K := AdjoinRoot.root F

theorem eval_mk (p : ℚ[X]) : aeval z p = AdjoinRoot.mk F p := by
  have h : (aeval z : ℚ[X] →ₐ[ℚ] K).toRingHom = AdjoinRoot.mk F := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    exact aeval_X z
  exact DFunLike.congr_fun h p

theorem z_fin : Module.finrank ℚ K = 6 := by
  rw [(AdjoinRoot.powerBasis monic_F.ne_zero).finrank, AdjoinRoot.powerBasis_dim, deg_F]

theorem z_zero : aeval z F = 0 := by
  rw [eval_mk, AdjoinRoot.mk_eq_zero]

theorem z_min : minpoly ℚ z = F :=
  (minpoly.eq_of_irreducible_of_monic irred_F z_zero monic_F).symm

def theta : 𝓞 K := by
  refine ⟨z, FZ, FZ_monic, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap ℚ]
  change aeval z (FZ.map (Int.castRingHom ℚ)) = 0
  rw [cast_FZ, z_zero]

theorem z_short {p : ℚ[X]} (hd : p.natDegree < 6) (hz : aeval z p = 0) : p = 0 := by
  by_contra h
  rw [eval_mk, AdjoinRoot.mk_eq_zero] at hz
  exact hd.not_ge (deg_F ▸ natDegree_le_of_dvd hz h)

end
end X13.Cover
