import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.CentresHensel
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.CentresBound

/-!
Centres, part 3: the statement `centres_exist` (manuscript (choice24), (centres24),
(growth24); smoothness omitted).
-/

namespace SurfaceCore

open Polynomial

theorem centres_transfer (g Fq a' a0 t : Polynomial ℚ) (k : ℕ) (hg : g ∣ Fq)
    (h1 : Fq ^ (k + 1) ∣ a' - a0) (h2 : g ^ (k + 2) ∣ a0 - t) :
    g ^ (k + 2) ∣ Fq * a' - Fq * t := by
  have e : Fq * a' - Fq * t = Fq * ((a' - a0) + (a0 - t)) := by ring
  rw [e, pow_succ']
  exact mul_dvd_mul hg (dvd_add ((pow_dvd_pow_of_dvd hg _).trans h1)
    ((pow_dvd_pow g (Nat.le_succ _)).trans h2))

theorem centres_fZ_monic (c r : ℤ) : ((X - C c) ^ 2 - C r : Polynomial ℤ).Monic :=
  ((monic_X_sub_C c).pow 2).sub_of_left
    (degree_lt_degree (by rw [natDegree_C, natDegree_pow, natDegree_X_sub_C]; norm_num))

theorem centres_fZ_natDegree (c r : ℤ) : ((X - C c) ^ 2 - C r : Polynomial ℤ).natDegree = 2 := by
  rw [natDegree_sub_C, natDegree_pow, natDegree_X_sub_C]

theorem centres_exist (d : ℕ) (rs bs : List ℤ) (hlen : rs.length = bs.length)
    (hr : ∀ r ∈ rs, ¬ IsSquare r) (hne : rs ≠ []) (extra : Polynomial ℤ) :
    ∃ (cs : List ℤ) (D : ℕ) (F S α β γ K a b c : Polynomial ℤ) (ρs : List (Polynomial ℚ)),
      cs.length = rs.length ∧ cs.Nodup ∧ ρs.length = rs.length ∧ 0 < D ∧
      F = ∏ i ∈ Finset.range rs.length, ((X - C (cs.getD i 0)) ^ 2 - C (rs.getD i 0)) ∧
      F.Monic ∧ (∀ t : ℤ, F.eval t ≠ 0) ∧
      (∀ i < rs.length, ∀ j < rs.length, i ≠ j →
        IsCoprime ((X - C ((cs.getD i 0 : ℤ) : ℚ)) ^ 2 - C ((rs.getD i 0 : ℤ) : ℚ))
          ((X - C ((cs.getD j 0 : ℤ) : ℚ)) ^ 2 - C ((rs.getD j 0 : ℤ) : ℚ))) ∧
      S = F ^ (2 * (2 * d + 2) + 2) ∧
      (∀ i < rs.length,
        ((X - C ((cs.getD i 0 : ℤ) : ℚ)) ^ 2 - C ((rs.getD i 0 : ℤ) : ℚ)) ^ (2 * d + 2 + 2) ∣
            (ρs.getD i 0) ^ 2 - C ((rs.getD i 0 : ℤ) : ℚ) ∧
        ((X - C ((cs.getD i 0 : ℤ) : ℚ)) ^ 2 - C ((rs.getD i 0 : ℤ) : ℚ)) ∣
            ρs.getD i 0 - (X - C ((cs.getD i 0 : ℤ) : ℚ))) ∧
      (∀ i < rs.length,
        ((X - C ((cs.getD i 0 : ℤ) : ℚ)) ^ 2 - C ((rs.getD i 0 : ℤ) : ℚ)) ^ (2 * d + 2 + 2) ∣
            α.map (Int.castRingHom ℚ) - F.map (Int.castRingHom ℚ) * C (D : ℚ) * ρs.getD i 0 ∧
        ((X - C ((cs.getD i 0 : ℤ) : ℚ)) ^ 2 - C ((rs.getD i 0 : ℤ) : ℚ)) ^ (2 * d + 2 + 2) ∣
            β.map (Int.castRingHom ℚ) - F.map (Int.castRingHom ℚ) * C (D : ℚ) *
              C ((bs.getD i 0 : ℤ) : ℚ) ∧
        ((X - C ((cs.getD i 0 : ℤ) : ℚ)) ^ 2 - C ((rs.getD i 0 : ℤ) : ℚ)) ^ (2 * d + 2 + 2) ∣
            γ.map (Int.castRingHom ℚ) - F.map (Int.castRingHom ℚ) * C (D : ℚ)) ∧
      F ∣ α ∧ F ∣ β ∧ F ∣ γ ∧
      α.Monic ∧ β.Monic ∧ (γ + S).Monic ∧
      α.natDegree < S.natDegree ∧ β.natDegree < S.natDegree ∧ γ.natDegree < S.natDegree ∧
      (∀ t : ℤ, 0 < α.eval t ∧ 0 < β.eval t ∧ 0 < γ.eval t ∧ 0 < S.eval t) ∧
      S ^ 2 ∣ K - 1 ∧ S ^ 2 ∣ a - (2 * α - β * γ) ∧ S ^ 2 ∣ b - (2 * β - α * γ) ∧
      S ^ 2 ∣ c - (2 * γ - α * β) ∧
      2 * (α.natDegree + β.natDegree + (γ + S).natDegree) < a.natDegree ∧
      (α.natDegree + β.natDegree + (γ + S).natDegree) + a.natDegree < b.natDegree ∧
      (α.natDegree + β.natDegree + (γ + S).natDegree) + b.natDegree < c.natDegree ∧
      (α.natDegree + β.natDegree + (γ + S).natDegree) + c.natDegree < K.natDegree ∧ K.Monic ∧
      (∀ t : ℤ, 6 + |a.eval t| + |b.eval t| + |c.eval t| +
        2 * (α.eval t + β.eval t + γ.eval t + S.eval t) < K.eval t) ∧
      extra.natDegree < K.natDegree := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = rs.length := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    rw [hn]
    cases rs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hri : ∀ i < n, ¬ IsSquare (rs.getD i 0) := by
    intro i hi
    have e : rs.getD i 0 = rs[i]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show i < rs.length by omega]
    rw [e]
    exact hr _ (List.getElem_mem _)
  -- the list of centres `c_i = i`
  obtain ⟨cs, hcs⟩ : ∃ cs : List ℤ, cs = (List.range n).map (fun i : ℕ => (i : ℤ)) := ⟨_, rfl⟩
  have hcsl : cs.length = n := by simp [hcs]
  have hcsg : ∀ i < n, cs.getD i 0 = (i : ℤ) := by
    intro i hi
    simp [hcs, List.getD_eq_getElem?_getD, hi]
  have hcsn : cs.Nodup := by
    rw [hcs]
    exact List.Nodup.map (fun a b h => by exact_mod_cast h) List.nodup_range
  obtain ⟨fq, hfq⟩ : ∃ fq : ℕ → Polynomial ℚ, fq = fun i =>
      (X - C ((cs.getD i 0 : ℤ) : ℚ)) ^ 2 - C ((rs.getD i 0 : ℤ) : ℚ) := ⟨_, rfl⟩
  -- square roots
  have hens : ∀ i < n, ∃ ρ : Polynomial ℚ, fq i ^ (2 * d + 2 + 2) ∣
      ρ ^ 2 - C ((rs.getD i 0 : ℤ) : ℚ) ∧ fq i ∣ ρ - (X - C ((cs.getD i 0 : ℤ) : ℚ)) := by
    intro i hi
    simp only [hfq]
    exact hensel_sqrt _ _ (hri i hi) _
  choose! ρf hρf using hens
  obtain ⟨ρs, hρs⟩ : ∃ ρs : List (Polynomial ℚ), ρs = (List.range n).map ρf := ⟨_, rfl⟩
  have hρsl : ρs.length = n := by simp [hρs]
  have hρsg : ∀ i < n, ρs.getD i 0 = ρf i := by
    intro i hi
    simp [hρs, List.getD_eq_getElem?_getD, hi]
  -- coprimality
  have hcop : ∀ i < n, ∀ j < n, i ≠ j → IsCoprime (fq i) (fq j) := by
    intro i hi j hj hij
    simp only [hfq]
    rw [hcsg i hi, hcsg j hj]
    exact centres_fq_coprime _ _ _ _ (fun h => hri i hi (Rat.isSquare_intCast_iff.mp h))
      (by exact_mod_cast hij)
  have hcopk : ∀ i < n, ∀ j < n, i ≠ j →
      IsCoprime (fq i ^ (2 * d + 2 + 2)) (fq j ^ (2 * d + 2 + 2)) :=
    fun i hi j hj hij => (hcop i hi j hj hij).pow
  -- Chinese remainder theorem and clearing denominators
  obtain ⟨Pa, hPa⟩ := centres_crt (fun i => fq i ^ (2 * d + 2 + 2)) ρf n hcopk
  obtain ⟨Pb, hPb⟩ := centres_crt (fun i => fq i ^ (2 * d + 2 + 2))
    (fun i => C ((bs.getD i 0 : ℤ) : ℚ)) n hcopk
  obtain ⟨Pc, hPc⟩ := centres_crt (fun i => fq i ^ (2 * d + 2 + 2)) (fun _ => 1) n hcopk
  obtain ⟨Da, Qa, hDa, eQa⟩ := centres_clear Pa
  obtain ⟨Db, Qb, hDb, eQb⟩ := centres_clear Pb
  obtain ⟨Dc, Qc, hDc, eQc⟩ := centres_clear Pc
  have hmA : (C ((Db * Dc : ℕ) : ℤ) * Qa).map (Int.castRingHom ℚ) =
      C ((Da * Db * Dc : ℕ) : ℚ) * Pa := by
    rw [Polynomial.map_mul, eQa, map_C]
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring
  have hmB : (C ((Da * Dc : ℕ) : ℤ) * Qb).map (Int.castRingHom ℚ) =
      C ((Da * Db * Dc : ℕ) : ℚ) * Pb := by
    rw [Polynomial.map_mul, eQb, map_C]
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring
  have hmC : (C ((Da * Db : ℕ) : ℤ) * Qc).map (Int.castRingHom ℚ) =
      C ((Da * Db * Dc : ℕ) : ℚ) * Pc := by
    rw [Polynomial.map_mul, eQc, map_C]
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring
  -- the polynomial `F`
  obtain ⟨F, hF⟩ : ∃ F : Polynomial ℤ,
      F = ∏ i ∈ Finset.range n, ((X - C (cs.getD i 0)) ^ 2 - C (rs.getD i 0)) := ⟨_, rfl⟩
  have hFm : F.Monic := by
    rw [hF]; exact monic_prod_of_monic _ _ (fun i _ => centres_fZ_monic _ _)
  have hFd : F.natDegree = 2 * n := by
    rw [hF, natDegree_prod_of_monic _ _ (fun i _ => centres_fZ_monic _ _)]
    simp only [centres_fZ_natDegree, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  have hFt : ∀ t : ℤ, F.eval t ≠ 0 := by
    intro t
    rw [hF, eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    intro h0
    apply hri i (by simpa using hi)
    exact ⟨t - cs.getD i 0, by linear_combination -h0⟩
  have hFq : ∀ i < n, fq i ∣ F.map (Int.castRingHom ℚ) := by
    intro i hi
    rw [hF, Polynomial.map_prod]
    have e : fq i = ((X - C (cs.getD i 0)) ^ 2 - C (rs.getD i 0) : Polynomial ℤ).map
        (Int.castRingHom ℚ) := by
      rw [hfq]; simp
    rw [e]
    exact Finset.dvd_prod_of_mem _ (by simpa using hi)
  have hF2 : 2 ≤ F.natDegree := by omega
  have hke : Even (2 * d + 2) := ⟨d + 1, by ring⟩
  obtain ⟨α', hα1, hα2, hα3, hα4⟩ :=
    centres_build F hFm hF2 hFt (2 * d + 2) (by omega) hke (C ((Db * Dc : ℕ) : ℤ) * Qa)
  obtain ⟨β', hβ1, hβ2, hβ3, hβ4⟩ :=
    centres_build F hFm hF2 hFt (2 * d + 2) (by omega) hke (C ((Da * Dc : ℕ) : ℤ) * Qb)
  obtain ⟨γ', hγ1, hγ2, hγ3, hγ4⟩ :=
    centres_build F hFm hF2 hFt (2 * d + 2) (by omega) hke (C ((Da * Db : ℕ) : ℤ) * Qc)
  have hmap1 : ∀ (u v : Polynomial ℤ), F ^ (2 * d + 2 + 1) ∣ u - v →
      F.map (Int.castRingHom ℚ) ^ (2 * d + 2 + 1) ∣
        u.map (Int.castRingHom ℚ) - v.map (Int.castRingHom ℚ) := by
    intro u v h
    rw [← Polynomial.map_pow, ← Polynomial.map_sub]
    exact Polynomial.map_dvd _ h
  have hcent : ∀ i < n,
      fq i ^ (2 * d + 2 + 2) ∣ (F * α').map (Int.castRingHom ℚ) -
          F.map (Int.castRingHom ℚ) * C ((Da * Db * Dc : ℕ) : ℚ) * ρs.getD i 0 ∧
      fq i ^ (2 * d + 2 + 2) ∣ (F * β').map (Int.castRingHom ℚ) -
          F.map (Int.castRingHom ℚ) * C ((Da * Db * Dc : ℕ) : ℚ) * C ((bs.getD i 0 : ℤ) : ℚ) ∧
      fq i ^ (2 * d + 2 + 2) ∣ (F * γ').map (Int.castRingHom ℚ) -
          F.map (Int.castRingHom ℚ) * C ((Da * Db * Dc : ℕ) : ℚ) := by
    intro i hi
    rw [hρsg i hi]
    refine ⟨?_, ?_, ?_⟩
    · rw [Polynomial.map_mul, mul_assoc]
      refine centres_transfer _ _ _ _ _ (2 * d + 2) (hFq i hi) (hmap1 _ _ hα1) ?_
      rw [hmA, ← mul_sub]
      exact dvd_mul_of_dvd_right (hPa i hi) _
    · rw [Polynomial.map_mul, mul_assoc]
      refine centres_transfer _ _ _ _ _ (2 * d + 2) (hFq i hi) (hmap1 _ _ hβ1) ?_
      rw [hmB, ← mul_sub]
      exact dvd_mul_of_dvd_right (hPb i hi) _
    · rw [Polynomial.map_mul]
      refine centres_transfer _ _ _ _ _ (2 * d + 2) (hFq i hi) (hmap1 _ _ hγ1) ?_
      rw [hmC]
      have e : C ((Da * Db * Dc : ℕ) : ℚ) * Pc - C ((Da * Db * Dc : ℕ) : ℚ) =
          C ((Da * Db * Dc : ℕ) : ℚ) * (Pc - 1) := by ring
      rw [e]
      exact dvd_mul_of_dvd_right (hPc i hi) _
  -- `S`
  have hSm : (F ^ (2 * (2 * d + 2) + 2)).Monic := hFm.pow _
  have hSd : (F ^ (2 * (2 * d + 2) + 2)).natDegree = (2 * (2 * d + 2) + 2) * F.natDegree :=
    hFm.natDegree_pow _
  have hSt : ∀ t : ℤ, 0 < (F ^ (2 * (2 * d + 2) + 2)).eval t := by
    intro t
    rw [eval_pow]
    exact Even.pow_pos ⟨2 * d + 3, by ring⟩ (hFt t)
  have hγS : (F * γ' + F ^ (2 * (2 * d + 2) + 2)).Monic :=
    hSm.add_of_right (degree_lt_degree (by omega))
  obtain ⟨K, a, b, c, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ :=
    centres_choice (F * α') (F * β') (F * γ') (F ^ (2 * (2 * d + 2) + 2)) extra hSm
      (fun t => (hSt t).ne')
  have hens' : ∀ i < n, fq i ^ (2 * d + 2 + 2) ∣
      (ρs.getD i 0) ^ 2 - C ((rs.getD i 0 : ℤ) : ℚ) ∧
      fq i ∣ ρs.getD i 0 - (X - C ((cs.getD i 0 : ℤ) : ℚ)) := by
    intro i hi
    rw [hρsg i hi]
    exact hρf i hi
  subst hfq
  subst hn
  exact ⟨cs, Da * Db * Dc, F, F ^ (2 * (2 * d + 2) + 2), F * α', F * β', F * γ', K, a, b, c, ρs,
    hcsl, hcsn, hρsl, Nat.mul_pos (Nat.mul_pos hDa hDb) hDc, hF, hFm, hFt, hcop, rfl, hens',
    hcent, dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _, hα2, hβ2, hγS,
    by omega, by omega, by omega, fun t => ⟨hα4 t, hβ4 t, hγ4 t, hSt t⟩,
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩

end SurfaceCore
