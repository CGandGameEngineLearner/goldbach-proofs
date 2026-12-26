import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Slots
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.SubstExists

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceCore.LCfg
open Polynomial SurfaceCore.SubstEx
def eraseTest (t : Test) : Test := ⟨t.r,t.b,t.sq,0,0,0,0⟩

-- Version of SurfaceCore.exists_cfg with specified places, retaining the square flags.
set_option maxHeartbeats 1400000 in
theorem baseCfg (d : ℕ) (ls : List Test) (hne' : ls ≠ []) (hr : ∀ τ ∈ ls, Regular τ) :
    ∃ G : Cfg, G.d = d ∧ G.Ok (fun _ => True) ∧ ∃ v : Fin G.n → Test,
      (∀ t, t ∈ ls ↔ ∃ i, v i = t) ∧ ∀ i, G.τ i = eraseTest (v i) := by
  classical
  let tests := ls.map eraseTest
  have hne : tests ≠ [] := by simpa [tests] using hne'
  have hnsq : ∀ τ ∈ tests, ¬ IsSquare τ.r := by
    intro τ ht; obtain ⟨t,htp,rfl⟩ := List.mem_map.mp ht; exact (hr t htp).1
  have hrs : ∀ r ∈ tests.map Test.r, ¬ IsSquare r := by
    intro r hr
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hr
    exact hnsq τ hτ
  obtain ⟨cs, D, F, S, α, β, γ, K, a, b, c, ρs, -, -, -, hD, hF, hFm, hFr, hcop, hS, hρ,
    hcen, hFα, hFβ, hFγ, hαm, hβm, hγm, hαl, hβl, hγl, hpos, hK, ha, hb, hc, g1, g2, g3, g4,
    hKm, hgr, -⟩ := centres_exist (d + 1) (tests.map Test.r) (tests.map Test.b) (by simp) hrs
      (by simpa using hne) (0 : Polynomial ℤ)
  subst hS
  let τ : Fin tests.length → Test := fun i => tests.get i
  let csf : Fin tests.length → ℤ := fun i => cs.getD i 0
  let ρf : Fin tests.length → Polynomial ℚ := fun i => ρs.getD i 0
  let fq : Fin tests.length → Polynomial ℚ := fun i =>
    Polynomial.map (Int.castRingHom ℚ) ((X - C (csf i)) ^ 2 - C (τ i).r)
  have hrg : ∀ i : Fin tests.length, (tests.map Test.r).getD i 0 = (τ i).r := by
    intro i; simp [τ, List.getD_eq_getElem?_getD]
  have hbg : ∀ i : Fin tests.length, (tests.map Test.b).getD i 0 = (τ i).b := by
    intro i; simp [τ, List.getD_eq_getElem?_getD]
  have hlen : ∀ i : Fin tests.length, (i : ℕ) < (tests.map Test.r).length := by
    intro i; simp
  have hfq : ∀ i, fq i = (X - C ((cs.getD i 0 : ℤ) : ℚ)) ^ 2
      - C (((tests.map Test.r).getD i 0 : ℤ) : ℚ) := by
    intro i
    rw [hrg]
    simp [fq, csf]
  have hcopf : ∀ i j, i ≠ j → IsCoprime (fq i) (fq j) := by
    intro i j hij
    rw [hfq, hfq]
    exact hcop i (hlen i) j (hlen j) (fun h => hij (Fin.ext h))
  have hτmem : ∀ i, τ i ∈ tests := fun i => List.get_mem _ _
  have hr0 : ∀ i, ((τ i).r : ℚ) ≠ 0 := by
    intro i h
    apply hnsq _ (hτmem i)
    exact ⟨0, by rw [mul_zero]; exact_mod_cast h⟩
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  -- targets of the interpolation, at unit scale `2 e2 = 1`
  let TA : Fin 4 → Fin tests.length → Polynomial ℚ := fun j i =>
    ![C (τ i).c0, C (τ i).c1,
      C ((τ i).α / (((τ i).r : ℚ) * (D : ℚ) ^ (2 * d + 2))) * ρf i,
      C ((τ i).β / (((τ i).r : ℚ) * (D : ℚ) ^ (2 * d + 2 + 1))) * ρf i] j
  let TB : Fin 4 → Fin tests.length → Polynomial ℚ := fun j i =>
    ![C (((τ i).r : ℚ) * (D : ℚ) ^ (2 * (2 * d + 2)) * (τ i).c0 / 2),
      C (((τ i).r : ℚ) * (D : ℚ) ^ (2 * (2 * d + 2)) * (τ i).c1 / 2),
      C ((D : ℚ) ^ (2 * d + 2) * (τ i).α / 2) * ρf i,
      C ((D : ℚ) ^ (2 * d + 2 - 1) * (τ i).β / 2) * ρf i] j
  have hAc : ∀ j : Fin 4, ∃ P : Polynomial ℚ, ∀ i,
      (if (τ i).sq = true then fq i ^ 2 else fq i) ∣
        P - (if (τ i).sq = true then 0 else TA j i) :=
    fun j => crt_fin _ _ (fun i i' hii' => by
      have h := hcopf i i' hii'
      split_ifs
      · exact h.pow
      · exact h.pow_left
      · exact h.pow_right
      · exact h)
  have hBc : ∀ j : Fin 4, ∃ P : Polynomial ℚ, ∀ i,
      fq i ∣ P - (if (τ i).sq = true then TB j i else 0) :=
    fun j => crt_fin _ _ hcopf
  choose pa hpa using hAc
  choose pb hpb using hBc
  obtain ⟨E1, A1, hE1, hA1⟩ := clear_fam pa
  obtain ⟨E2, B1, hE2, hB1⟩ := clear_fam pb
  let E : ℕ := E1 * E2
  let Af : Fin 4 → Polynomial ℤ := fun j => C (2 * (E2 : ℤ)) * A1 j
  let Bf : Fin 4 → Polynomial ℤ := fun j => C (2 * (E1 : ℤ)) * B1 j
  have hAf : ∀ j, Polynomial.map (Int.castRingHom ℚ) (Af j) = C (2 * (E : ℚ)) * pa j := by
    intro j
    rw [Polynomial.map_mul, hA1 j, map_C, ← mul_assoc, ← C_mul]
    congr 2
    simp [E]
    ring
  have hBf : ∀ j, Polynomial.map (Int.castRingHom ℚ) (Bf j) = C (2 * (E : ℚ)) * pb j := by
    intro j
    rw [Polynomial.map_mul, hB1 j, map_C, ← mul_assoc, ← C_mul]
    congr 2
    simp [E]
    ring
  -- Bezout constants
  have hbz : ∀ i j : Fin tests.length, ∃ r : ℤ, r ≠ 0 ∧ (i ≠ j → ∃ A B : Polynomial ℤ,
      A * ((X - C (csf i)) ^ 2 - C (τ i).r) + B * ((X - C (csf j)) ^ 2 - C (τ j).r) = C r) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, one_ne_zero, fun h => absurd hij h⟩
    · obtain ⟨r, hr, h⟩ := bez_int _ _ (hcopf i j hij)
      exact ⟨r, hr, fun _ => h⟩
  choose rr hrr0 hrr using hbz
  let bxf : Fin tests.length → ℕ := fun i =>
    if (τ i).sq = true then 2 * (2 * d + 2) + 1 else 2 * (2 * d + 2)
  have hR : Rres rr bxf ≠ 0 := by
    unfold Rres
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hrr0 i j)
  -- the fields, in local form
  have n_pos : 0 < tests.length := List.length_pos_iff.mpr hne
  have F_eq : F = ∏ i : Fin tests.length, ((X - C (csf i)) ^ 2 - C (τ i).r) := by
    rw [hF, List.length_map, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hrg]
  have ρ2 : ∀ i, fq i ^ (2 * d + 2 + 4) ∣ ρf i ^ 2 - C (((τ i).r : ℤ) : ℚ) := by
    intro i
    have h := (hρ i (hlen i)).1
    rw [← hfq i, hrg] at h
    rwa [show 2 * (d + 1) + 2 + 2 = 2 * d + 2 + 4 by ring] at h
  have ρ1 : ∀ i, fq i ∣ ρf i - (X - C ((csf i : ℤ) : ℚ)) := by
    intro i
    have h := (hρ i (hlen i)).2
    rwa [← hfq i] at h
  have cα : ∀ i, fq i ^ (2 * d + 2 + 4) ∣ Polynomial.map (Int.castRingHom ℚ) α
      - Polynomial.map (Int.castRingHom ℚ) F * C (D : ℚ) * ρf i := by
    intro i
    have h := (hcen i (hlen i)).1
    rw [← hfq i] at h
    rwa [show 2 * (d + 1) + 2 + 2 = 2 * d + 2 + 4 by ring] at h
  have cβ : ∀ i, fq i ^ (2 * d + 2 + 4) ∣ Polynomial.map (Int.castRingHom ℚ) β
      - Polynomial.map (Int.castRingHom ℚ) F * C (D : ℚ) * C (((τ i).b : ℤ) : ℚ) := by
    intro i
    have h := (hcen i (hlen i)).2.1
    rw [← hfq i, hbg] at h
    rwa [show 2 * (d + 1) + 2 + 2 = 2 * d + 2 + 4 by ring] at h
  have cγ : ∀ i, fq i ^ (2 * d + 2 + 4) ∣ Polynomial.map (Int.castRingHom ℚ) γ
      - Polynomial.map (Int.castRingHom ℚ) F * C (D : ℚ) := by
    intro i
    have h := (hcen i (hlen i)).2.2
    rw [← hfq i] at h
    rwa [show 2 * (d + 1) + 2 + 2 = 2 * d + 2 + 4 by ring] at h
  have lin0 : ∀ i, (τ i).sq = false →
      fq i ∣ Polynomial.map (Int.castRingHom ℚ) (Af 0) - C (2 * (E : ℚ) * (τ i).c0) := by
    intro i hs
    have h : fq i ∣ pa 0 - C (τ i).c0 := by
      have h := hpa 0 i
      simp only [hs, Bool.false_eq_true, ite_false] at h
      exact h
    rw [hAf]
    exact dvd_aux0 _ _ _ _ _ rfl h
  have lin1 : ∀ i, (τ i).sq = false →
      fq i ∣ Polynomial.map (Int.castRingHom ℚ) (Af 1) - C (2 * (E : ℚ) * (τ i).c1) := by
    intro i hs
    have h : fq i ∣ pa 1 - C (τ i).c1 := by
      have h := hpa 1 i
      simp only [hs, Bool.false_eq_true, ite_false] at h
      exact h
    rw [hAf]
    exact dvd_aux0 _ _ _ _ _ rfl h
  have lin2 : ∀ i, (τ i).sq = false →
      fq i ∣ C (((τ i).r : ℚ) * (D : ℚ) ^ (2 * d + 2)) * Polynomial.map (Int.castRingHom ℚ) (Af 2)
        - C (2 * (E : ℚ) * (τ i).α) * ρf i := by
    intro i hs
    have h : fq i ∣ pa 2 - C ((τ i).α / (((τ i).r : ℚ) * (D : ℚ) ^ (2 * d + 2))) * ρf i := by
      have h := hpa 2 i
      simp only [hs, Bool.false_eq_true, ite_false] at h
      exact h
    have hri := hr0 i
    rw [hAf, ← mul_assoc, ← C_mul]
    exact dvd_aux _ _ _ _ _ _ (by field_simp) h
  have lin3 : ∀ i, (τ i).sq = false →
      fq i ∣ C (((τ i).r : ℚ) * (D : ℚ) ^ (2 * d + 2 + 1))
          * Polynomial.map (Int.castRingHom ℚ) (Af 3)
        - C (2 * (E : ℚ) * (τ i).β) * ρf i := by
    intro i hs
    have h : fq i ∣ pa 3 - C ((τ i).β / (((τ i).r : ℚ) * (D : ℚ) ^ (2 * d + 2 + 1))) * ρf i := by
      have h := hpa 3 i
      simp only [hs, Bool.false_eq_true, ite_false] at h
      exact h
    have hri := hr0 i
    rw [hAf, ← mul_assoc, ← C_mul]
    exact dvd_aux _ _ _ _ _ _ (by field_simp) h
  have sqA : ∀ i, (τ i).sq = true → ∀ j,
      fq i ^ 2 ∣ Polynomial.map (Int.castRingHom ℚ) (Af j) := by
    intro i hs j
    have h := hpa j i
    simp only [hs, ite_true, sub_zero] at h
    rw [hAf]
    exact dvd_mul_of_dvd_right h _
  have sq0 : ∀ i, (τ i).sq = true →
      fq i ∣ Polynomial.map (Int.castRingHom ℚ) (Bf 0)
        - C ((E : ℚ) * (τ i).r * (D : ℚ) ^ (2 * (2 * d + 2)) * (τ i).c0) := by
    intro i hs
    have h : fq i ∣ pb 0 - C (((τ i).r : ℚ) * (D : ℚ) ^ (2 * (2 * d + 2)) * (τ i).c0 / 2) := by
      have h := hpb 0 i
      simp only [hs, ite_true] at h
      exact h
    rw [hBf]
    exact dvd_aux0 _ _ _ _ _ (by ring) h
  have sq1 : ∀ i, (τ i).sq = true →
      fq i ∣ Polynomial.map (Int.castRingHom ℚ) (Bf 1)
        - C ((E : ℚ) * (τ i).r * (D : ℚ) ^ (2 * (2 * d + 2)) * (τ i).c1) := by
    intro i hs
    have h : fq i ∣ pb 1 - C (((τ i).r : ℚ) * (D : ℚ) ^ (2 * (2 * d + 2)) * (τ i).c1 / 2) := by
      have h := hpb 1 i
      simp only [hs, ite_true] at h
      exact h
    rw [hBf]
    exact dvd_aux0 _ _ _ _ _ (by ring) h
  have sq2 : ∀ i, (τ i).sq = true →
      fq i ∣ Polynomial.map (Int.castRingHom ℚ) (Bf 2)
        - C ((E : ℚ) * (D : ℚ) ^ (2 * d + 2) * (τ i).α) * ρf i := by
    intro i hs
    have h : fq i ∣ pb 2 - C ((D : ℚ) ^ (2 * d + 2) * (τ i).α / 2) * ρf i := by
      have h := hpb 2 i
      simp only [hs, ite_true] at h
      exact h
    rw [hBf]
    exact dvd_aux _ _ _ _ _ _ (by ring) h
  have sq3 : ∀ i, (τ i).sq = true →
      fq i ∣ Polynomial.map (Int.castRingHom ℚ) (Bf 3)
        - C ((E : ℚ) * (D : ℚ) ^ (2 * d + 2 - 1) * (τ i).β) * ρf i := by
    intro i hs
    have h : fq i ∣ pb 3 - C ((D : ℚ) ^ (2 * d + 2 - 1) * (τ i).β / 2) * ρf i := by
      have h := hpb 3 i
      simp only [hs, ite_true] at h
      exact h
    rw [hBf]
    exact dvd_aux _ _ _ _ _ _ (by ring) h
  refine ⟨⟨d, tests.length, τ, csf, D, F, α, β, γ, K, a, b, c, ρf, E, (Rres rr bxf).natAbs,
    Af, Bf, rr⟩, rfl, ?_, ?_⟩
  case refine_2 =>
    -- Use the original indexing to retain all tests, including coincident locations.
    let v : Fin tests.length → Test := fun i => ls.get ⟨i,by simpa [tests] using i.isLt⟩
    refine ⟨v,?_,?_⟩
    · intro t
      constructor
      · intro ht
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
        exact ⟨⟨i,by simpa [tests] using i.isLt⟩,rfl⟩
      · rintro ⟨i,rfl⟩;exact List.get_mem _ _
    · change ∀ i, τ i = eraseTest (v i)
      intro i; simp [τ,v,tests]
  exact
    { n_pos := n_pos
      nonsq := fun i => hnsq _ (hτmem i)
      dir1 := fun _ _ _ _ _ _ => trivial
      dir2 := fun e _ => by
        refine ⟨0,0,?_,?_,by simp,by simp,by simp,fun i => ?_⟩
        · intro s h; simp at h
        · intro s h; simp at h
        · obtain ⟨t,_,ht⟩ := List.mem_map.mp (hτmem i)
          dsimp only
          rw [← ht]
          simp [Test.val,eraseTest]
      solv := fun e i => by
        obtain ⟨t,_,ht⟩ := List.mem_map.mp (hτmem i)
        dsimp only
        rw [← ht]
        exact ⟨0,0,dvd_zero _,dvd_zero _,by simp [Test.val,eraseTest]⟩
      Dc_pos := hD
      F_eq := F_eq
      F_monic := hFm
      F_root := hFr
      cop := hcopf
      ρ2 := ρ2
      ρ1 := ρ1
      cα := cα
      cβ := cβ
      cγ := cγ
      Fα := hFα
      Fβ := hFβ
      Fγ := hFγ
      α_monic := hαm
      β_monic := hβm
      γS_monic := hγm
      α_lt := hαl
      β_lt := hβl
      γ_lt := hγl
      pos := hpos
      cong_K := hK
      cong_a := ha
      cong_b := hb
      cong_c := hc
      gap_a := g1
      gap_b := g2
      gap_c := g3
      gap_K := g4
      K_monic := hKm
      growth := hgr
      e2_pos := Nat.mul_pos hE1 hE2
      cst_pos := Int.natAbs_pos.mpr hR
      bez := fun i j h => hrr i j h
      hcst := Int.dvd_natAbs.mpr dvd_rfl
      lin0 := lin0
      lin1 := lin1
      lin2 := lin2
      lin3 := lin3
      sqA := sqA
      sq0 := sq0
      sq1 := sq1
      sq2 := sq2
      sq3 := sq3 }

end
end SFP
