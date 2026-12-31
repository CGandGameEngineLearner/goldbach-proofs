import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertDriver

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Universal Geometric Splitting & Disjointness Drivers

Zero-coupling geometric splitting & disjointness theorems built on `DiskElimCertDriver`:
1. `div_eq_of_le_of_deg_eq` and `line_div_eq_four_pts`.
2. `IsChowWDiv.exists_pts_chow_prod`, `IsChowWDiv.notMem_support_ptPlace_of_chowW_ne_zero`,
   `IsChowWDiv.disjoint_RLineF_of_chowW_ne_zero`, and `IsChowWDiv.disjoint_RLineF3_of_chowW_ne_zero`.
3. `direct_split_T2_of_three_disks`: universal direct 3-point splitting of `T₂` over `ℚ_[7]`
   (used for `T2(V0)`, `T2(V1)`, and `T2(P4)`).
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Classical Matrix Polynomial

private lemma mapV_ne_zero_of_inj' {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    {f : R →+* S} (hf : Function.Injective f) {v : Stage2.V d R} (hv : v ≠ 0) :
    Stage2.mapV d f v ≠ 0 := by
  intro h0; apply hv; funext m
  have hm := congrFun h0 m
  exact hf (by simpa [Stage2.mapV] using hm)

/-- Equality of divisors from `D ≤ E` and `degDiv D = degDiv E`. -/
lemma div_eq_of_le_of_deg_eq {D E : Stage2.Div ℚ_[7]} (hle : D ≤ E)
    (hdeg : Stage2.degDiv D = Stage2.degDiv E) : D = E := by
  have hdiff_nn : 0 ≤ E - D := sub_nonneg.mpr hle
  have hdiff_deg : Stage2.degDiv (E - D) = 0 := by rw [map_sub, hdeg, sub_self]
  have hzero : E - D = 0 := by
    ext v
    by_contra hne
    have hpos : (0 : ℤ) < (E - D) v := lt_of_le_of_ne (hdiff_nn v) (Ne.symm hne)
    have hmem : v ∈ (E - D).support := Finsupp.mem_support_iff.mpr hne
    have hsum_pos : (0 : ℤ) < Stage2.degDiv (E - D) := by
      change ∑ x ∈ (E - D).support, (Stage2.placeDeg x : ℤ) * (E - D) x > 0
      rw [← Finset.add_sum_erase _ _ hmem]
      have hterm : (0 : ℤ) < (Stage2.placeDeg v : ℤ) * (E - D) v :=
        mul_pos (Nat.cast_pos.mpr (Stage2.placeDeg_pos v)) hpos
      have hrest : (0 : ℤ) ≤ ∑ x ∈ (E - D).support.erase v, (Stage2.placeDeg x : ℤ) * (E - D) x :=
        Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (hdiff_nn x)
      linarith
    omega
  exact (sub_eq_zero.mp hzero).symm

private lemma mem_support_finset_sum {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {ι : Type*} {s : Finset ι} {f : ι → Stage2.Div F} {v : Stage2.Place F}
    (hv : v ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, v ∈ (f i).support := by
  rw [Finsupp.mem_support_iff, Finset.sum_apply'] at hv
  by_contra hall; push Not at hall
  exact hv (Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (hall i hi))

private lemma mapDiv_mono' {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    {D E : Stage2.Div F} (h : D ≤ E) : Stage2.mapDiv φ D ≤ Stage2.mapDiv φ E :=
  sub_nonneg.mp (by rw [← map_sub]; exact mapDiv_nonneg φ (sub_nonneg.mpr h))

/-- Direct 4-point splitting of a degree-1 line `L`: if `L` vanishes at 4 pairwise distinct
disk points `P_0, P_1, P_2, P_3`, then `divHom 1 L = [P_0] + [P_1] + [P_2] + [P_3]`. -/
theorem line_div_eq_four_pts {L : Stage2.V 1 ℚ_[7]} (hL : L ≠ 0)
    (P : Fin 4 → Stage2.QfPoint ℚ_[7])
    (hinj : Function.Injective (fun i => Stage2.ptPlace (P i)))
    (hord : ∀ i : Fin 4, (1 : ℤ) ≤ Stage2.divHom 1 L hL (Stage2.ptPlace (P i))) :
    Stage2.divHom 1 L hL = ∑ i : Fin 4, Finsupp.single (Stage2.ptPlace (P i)) (1 : ℤ) := by
  refine (div_eq_of_le_of_deg_eq ?_ ?_).symm
  · intro v
    rw [Finset.sum_apply']
    by_cases hv : ∃ i : Fin 4, Stage2.ptPlace (P i) = v
    · rcases hv with ⟨i, rfl⟩
      have hsum : ∑ k : Fin 4, Finsupp.single (Stage2.ptPlace (P k)) (1 : ℤ) (Stage2.ptPlace (P i)) = 1 := by
        rw [Finset.sum_eq_single i (f := fun k : Fin 4 =>
            Finsupp.single (Stage2.ptPlace (P k)) (1 : ℤ) (Stage2.ptPlace (P i)))
          (fun j _ hji => Finsupp.single_eq_of_ne (fun h => hji (hinj h.symm)))
          (fun hi => absurd (Finset.mem_univ i) hi), Finsupp.single_eq_same]
      rw [hsum]; exact hord i
    · push Not at hv
      have hsum : ∑ k : Fin 4, Finsupp.single (Stage2.ptPlace (P k)) (1 : ℤ) v = 0 :=
        Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hv j).symm
      rw [hsum]; exact Stage2.divHom_nonneg 1 L hL v
  · rw [map_sum, Stage2.degDiv_divHom]
    simp only [Stage2.degDiv_single, Stage2.placeDeg_ptPlace, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]; norm_num

private lemma eval_finset_prod_p' {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

private lemma poly_eq_of_infinite_eval' {K : Type*} [Field K] {p q : Polynomial K}
    (S : Set K) (hS : S.Infinite) (heq : ∀ x ∈ S, p.eval x = q.eval x) : p = q := by
  by_contra hne
  have hsub : S ⊆ ↑(p - q).roots.toFinset := fun x hx => by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne)]
    simp [Polynomial.IsRoot, heq x hx]
  exact hS ((p - q).roots.toFinset.finite_toSet.subset hsub)

private lemma linFormV1_111_ne_K {F : Type*} [Field F] : Stage2.linFormV1 (1 : F) 1 1 ≠ 0 := fun h0 => by
  have h1 := Stage2.evalV_linFormV1 (1 : F) 1 1 1 0 0 (by unfold qfPoly; ring)
  rw [h0, Stage2.evalV_zero] at h1; norm_num at h1

private lemma divHom_congr_F {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {d : ℕ}
    {x1 x2 : Stage2.V d F} (h : x1 = x2) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) :
    Stage2.divHom d x1 h1 = Stage2.divHom d x2 h2 := by subst h; rfl

private lemma qfPoint_exists_rep {F : Type*} [Field F] (P : Stage2.QfPoint F) :
    ∃ (x y z : F) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0),
      P = Stage2.mkPt x y z hne hQ := by
  induction P using Quotient.inductionOn with
  | _ rep => exact ⟨rep.x, rep.y, rep.z, rep.hne, rep.hQ, rfl⟩

/-- Extract the geometric points `(R, u, v)` of `IsChowWDiv d E denW chowW` over `AlgebraicClosure ℚ_[7]`
satisfying `φ (chowW (-t) 1 c) = φ denW * ∏ (-φ t + u i + φ c * v i)` for ALL `t, c : ℚ_[7]`. -/
theorem IsChowWDiv.exists_pts_chow_prod {d : ℕ}
    {E : Stage2.Div ℚ_[7]} {denW : ℚ_[7]}
    {chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7]} (hE : IsChowWDiv d E denW chowW)
    (hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]),
      ∀ t c : ℚ_[7], chowW (-t) 1 c = (chowP.eval (Polynomial.C c)).eval t) :
    let K := AlgebraicClosure ℚ_[7]
    let φ : ℚ_[7] →+* K := algebraMap ℚ_[7] K
    ∃ (R : Fin d → Stage2.QfPoint K) (u v : Fin d → K),
      Stage2.mapDiv φ E = ∑ i : Fin d, Finsupp.single (Stage2.ptPlace (R i)) (1 : ℤ) ∧
      (∀ i : Fin d, ∃ (hne : (1 - u i - v i) ≠ 0 ∨ u i ≠ 0 ∨ v i ≠ 0)
        (hQf : qfPoly (1 - u i - v i) (u i) (v i) = 0),
        R i = Stage2.mkPt (1 - u i - v i) (u i) (v i) hne hQf) ∧
      (∀ t c : ℚ_[7], φ (chowW (-t) 1 c) = φ denW * ∏ i : Fin d, (-(φ t) + u i + φ c * v i)) := by
  intro K φ
  have h13K : (13 : K) ≠ 0 := by rw [← map_ofNat φ 13]; exact (map_ne_zero φ).mpr (by norm_num)
  have : Fact ((13 : K) ≠ 0) := ⟨h13K⟩
  obtain ⟨R, hR_eq⟩ := effDiv_eq_sum_ptPlace d (Stage2.mapDiv φ E) (mapDiv_nonneg φ hE.nonneg)
    (by rw [Stage2.degDiv_mapDiv, hE.deg])
  have hL1_K : Stage2.mapV 1 φ (L1_V1_b ℚ_[7]) = Stage2.linFormV1 (1 : K) 1 1 := by
    funext t; simp [L1_V1_b, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
  have hdisjL1_K : Disjoint (Stage2.divHom 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_K).support
      (Stage2.mapDiv φ E).support := by
    have h1 := disjoint_mapDiv φ hE.disjL1
    rw [Stage2.mapDiv_divHom φ (L1_V1_b ℚ_[7]) L1_V1_Q7_ne] at h1
    rwa [divHom_congr_F hL1_K (mapV_ne_zero_of_inj' φ.injective L1_V1_Q7_ne) linFormV1_111_ne_K] at h1
  have hR_norm : ∀ i : Fin d, ∃ (u0 v0 : K) (hne : (1 - u0 - v0) ≠ 0 ∨ u0 ≠ 0 ∨ v0 ≠ 0)
      (hQf : qfPoly (1 - u0 - v0) u0 v0 = 0), R i = Stage2.mkPt (1 - u0 - v0) u0 v0 hne hQf := fun i => by
    obtain ⟨x, y, z, hne, hQ, hRi⟩ := qfPoint_exists_rep (R i)
    have hL1_ne : x + y + z ≠ 0 := by
      intro h0
      have hpos : (0 : ℤ) < Stage2.divHom 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_K
          (Stage2.ptPlace (R i)) := by
        rw [hRi, Stage2.divHom_ptPlace_pos_iff, Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ]
        linear_combination h0
      have hmemE : Stage2.ptPlace (R i) ∈ (Stage2.mapDiv φ E).support := by
        rw [hR_eq, Finsupp.mem_support_iff, Finset.sum_apply']
        have hle : (1 : ℤ) ≤ ∑ j : Fin d, Finsupp.single (Stage2.ptPlace (R j)) (1 : ℤ) (Stage2.ptPlace (R i)) := by
          have := Finset.single_le_sum (f := fun j : Fin d =>
            Finsupp.single (Stage2.ptPlace (R j)) (1 : ℤ) (Stage2.ptPlace (R i)))
            (fun j _ => by simp only [Finsupp.single_apply]; split_ifs <;> omega) (Finset.mem_univ i)
          simpa using this
        omega
      exact Finset.disjoint_left.mp hdisjL1_K (Finsupp.mem_support_iff.mpr (by omega)) hmemE
    let l := x + y + z
    let u0 := y / l; let v0 := z / l
    have h1uv : 1 - u0 - v0 = x / l := by
      dsimp only [u0, v0, l] at hL1_ne ⊢; field_simp [hL1_ne]; ring
    have hne' : (1 - u0 - v0) ≠ 0 ∨ u0 ≠ 0 ∨ v0 ≠ 0 := by
      rw [h1uv]; rcases hne with h | h | h
      · exact Or.inl (div_ne_zero h hL1_ne)
      · exact Or.inr (Or.inl (div_ne_zero h hL1_ne))
      · exact Or.inr (Or.inr (div_ne_zero h hL1_ne))
    have hQ' : qfPoly (1 - u0 - v0) u0 v0 = 0 := by
      have hh := Stage2.qfPoly_homog l⁻¹ x y z
      rw [hQ, mul_zero] at hh
      have h1 : l⁻¹ * x = 1 - u0 - v0 := by rw [h1uv, div_eq_inv_mul]
      have h2 : l⁻¹ * y = u0 := by dsimp only [u0]; rw [div_eq_inv_mul]
      have h3 : l⁻¹ * z = v0 := by dsimp only [v0]; rw [div_eq_inv_mul]
      rwa [h1, h2, h3] at hh
    refine ⟨u0, v0, hne', hQ', ?_⟩
    rw [hRi]; exact Stage2.mkPt_eq_iff.mpr
      ⟨l, hL1_ne,
       by rw [h1uv, mul_div_cancel₀ x hL1_ne],
       by dsimp only [u0]; rw [mul_div_cancel₀ y hL1_ne],
       by dsimp only [v0]; rw [mul_div_cancel₀ z hL1_ne]⟩
  choose u v hnorm using hR_norm
  refine ⟨R, u, v, hR_eq, hnorm, ?_⟩
  rcases hpoly with ⟨chowP, hchow_ev⟩
  intro t0 c
  have hfin_bad : ∃ B : Finset ℚ_[7], ∀ t : ℚ_[7], t ∉ B →
      (∀ i : Fin d, -(φ t) + u i + φ c * v i ≠ 0) ∧
      ∃ hL : Stage2.linFormV1 (-t) (-t + 1) (-t + c) ≠ 0,
        Disjoint (Stage2.divHom 1 (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) hL).support E.support := by
    have hbad_pt : ∀ pl ∈ E.support, ∃ S : Finset ℚ_[7], ∀ t : ℚ_[7], t ∉ S →
        ∀ hL : Stage2.linFormV1 (-t) (-t + 1) (-t + c) ≠ 0,
          pl ∉ (Stage2.divHom 1 (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) hL).support := fun pl hpl => by
      by_cases h1 : ∃ t1 : ℚ_[7], ∃ hL1 : Stage2.linFormV1 (-t1) (-t1 + 1) (-t1 + c) ≠ 0,
          pl ∈ (Stage2.divHom 1 (Stage2.linFormV1 (-t1) (-t1 + 1) (-t1 + c)) hL1).support
      · rcases h1 with ⟨t1, hL1, hmem1⟩
        refine ⟨{t1}, fun t ht hL hmem => ?_⟩
        have hne : t ≠ t1 := Finset.notMem_singleton.mp ht
        have hpos1 : (0 : ℤ) < Stage2.divHom 1 _ hL1 pl :=
          lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ hL1 pl) (Ne.symm (Finsupp.mem_support_iff.mp hmem1))
        have hpos : (0 : ℤ) < Stage2.divHom 1 _ hL pl :=
          lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ hL pl) (Ne.symm (Finsupp.mem_support_iff.mp hmem))
        have hmem_comb : Stage2.linFormV1 (-t1) (-t1 + 1) (-t1 + c) - Stage2.linFormV1 (-t) (-t + 1) (-t + c) ∈
            Stage2.homSpace 1 (Finsupp.single pl 1) := by
          have hm1 : Stage2.linFormV1 (-t1) (-t1 + 1) (-t1 + c) ∈ Stage2.homSpace 1 (Finsupp.single pl 1) := fun _ v => by
            simp only [Finsupp.single_apply]; split_ifs with hv
            · subst hv; omega
            · exact Stage2.divHom_nonneg 1 _ _ v
          have hm : Stage2.linFormV1 (-t) (-t + 1) (-t + c) ∈ Stage2.homSpace 1 (Finsupp.single pl 1) := fun _ v => by
            simp only [Finsupp.single_apply]; split_ifs with hv
            · subst hv; omega
            · exact Stage2.divHom_nonneg 1 _ _ v
          exact Submodule.sub_mem _ hm1 hm
        have hcomb_eq : Stage2.linFormV1 (-t1) (-t1 + 1) (-t1 + c) - Stage2.linFormV1 (-t) (-t + 1) (-t + c) =
            (t - t1) • L1_V1_b ℚ_[7] := by
          funext m; simp only [L1_V1_b, Stage2.linFormV1, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hcomb_eq] at hmem_comb
        have hL1_mem : L1_V1_b ℚ_[7] ∈ Stage2.homSpace 1 (Finsupp.single pl 1) := by
          simpa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] using Submodule.smul_mem _ (t - t1)⁻¹ hmem_comb
        have hle1 := hL1_mem L1_V1_Q7_ne pl
        simp only [Finsupp.single_eq_same] at hle1
        exact Finset.disjoint_right.mp hE.disjL1 hpl (Finsupp.mem_support_iff.mpr (by omega))
      · push Not at h1; exact ⟨∅, fun t _ hL => h1 t hL⟩
    have hbad_i : ∀ i : Fin d, ∃ S : Finset ℚ_[7], ∀ t : ℚ_[7], t ∉ S → -(φ t) + u i + φ c * v i ≠ 0 := fun i => by
      by_cases hex : ∃ t1 : ℚ_[7], φ t1 = u i + φ c * v i
      · rcases hex with ⟨t1, ht1⟩
        refine ⟨{t1}, fun t ht h0 => Finset.notMem_singleton.mp ht (φ.injective ?_)⟩
        rw [ht1]; linear_combination -h0
      · push Not at hex; exact ⟨∅, fun t _ h0 => hex t (by linear_combination -h0)⟩
    choose SE hSE using hbad_pt; choose SI hSI using hbad_i
    refine ⟨(E.support.attach.biUnion fun x => SE x.1 x.2) ∪ (Finset.univ.biUnion SI), fun t ht => ?_⟩
    rw [Finset.mem_union, not_or] at ht
    refine ⟨fun i => hSI i t (fun hi => ht.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)), ?_⟩
    have hL_ne : Stage2.linFormV1 (-t) (-t + 1) (-t + c) ≠ 0 := fun h0 => by
      have h1 := Stage2.evalV_linFormV1 (-t) (-t + 1) (-t + c) 1 0 0 (by unfold qfPoly; ring)
      have h2 := Stage2.evalV_linFormV1 (-t) (-t + 1) (-t + c) 0 1 0 (by unfold qfPoly; ring)
      rw [h0, Stage2.evalV_zero] at h1 h2; exact one_ne_zero (by linear_combination h1 - h2)
    refine ⟨hL_ne, Finset.disjoint_right.mpr fun pl hpl => ?_⟩
    exact hSE pl hpl t (fun hmem => ht.1 (Finset.mem_biUnion.mpr ⟨⟨pl, hpl⟩, Finset.mem_attach _ _, hmem⟩)) hL_ne
  rcases hfin_bad with ⟨B, hB⟩
  have hpoly_eq : (chowP.eval (Polynomial.C c)).map φ =
      Polynomial.C (φ denW) * ∏ i : Fin d, (-Polynomial.X + Polynomial.C (u i + φ c * v i)) := by
    have hinf : (Set.image φ (Set.univ \ (B : Set ℚ_[7]))).Infinite :=
      Set.Infinite.image (fun _ _ _ _ h => φ.injective h)
        (Set.Infinite.sdiff Set.infinite_univ B.finite_toSet)
    refine poly_eq_of_infinite_eval' _ hinf ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases hB t ht.2 with ⟨hnz, hL_ne, hdisj⟩
    have hL_K : Stage2.mapV 1 φ (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) =
        Stage2.linFormV1 (-(φ t)) (-(φ t) + 1) (-(φ t) + φ c) := by
      funext m; simp [Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
    have hLK_ne : Stage2.linFormV1 (-(φ t)) (-(φ t) + 1) (-(φ t) + φ c) ≠ 0 :=
      hL_K ▸ mapV_ne_zero_of_inj' φ.injective hL_ne
    have hdisjK : Disjoint (Stage2.divHom 1 (Stage2.linFormV1 (-(φ t)) (-(φ t) + 1) (-(φ t) + φ c)) hLK_ne).support
        (Stage2.mapDiv φ E).support := by
      have h1 := disjoint_mapDiv φ hdisj
      rw [Stage2.mapDiv_divHom φ _ hL_ne] at h1
      rwa [divHom_congr_F hL_K (mapV_ne_zero_of_inj' φ.injective hL_ne) hLK_ne] at h1
    let uK := Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (-(φ t)) (-(φ t) + 1) (-(φ t) + φ c)) hLK_ne /
      Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_K
    have hdisj_uK : Disjoint (Stage2.divFuncRaw uK).support (Stage2.mapDiv φ E).support := by
      have hraw := Stage2.divHomRatio_val 1 _ _ hLK_ne linFormV1_111_ne_K
      change Stage2.divFuncRaw uK = _ at hraw; rw [hraw]
      exact Disjoint.mono_left Finsupp.support_sub (Finset.disjoint_union_left.mpr ⟨hdisjK, hdisjL1_K⟩)
    have hev_prod : Stage2.evalDiv uK (Stage2.mapDiv φ E) = ∏ i : Fin d, (-(φ t) + u i + φ c * v i) := by
      rw [hR_eq]
      have hord_zero : ∀ j : Fin d, Stage2.ordAt (Stage2.ptPlace (R j)) uK = 0 := fun j => by
        by_contra hne
        have hmem1 : Stage2.ptPlace (R j) ∈ (Stage2.divFuncRaw uK).support :=
          Finsupp.mem_support_iff.mpr (by rwa [Stage2.divFuncRaw_apply])
        have hmem2 : Stage2.ptPlace (R j) ∈ (Stage2.mapDiv φ E).support := by
          rw [hR_eq, Finsupp.mem_support_iff, Finset.sum_apply']
          have hle : (1 : ℤ) ≤ ∑ k : Fin d, Finsupp.single (Stage2.ptPlace (R k)) (1 : ℤ) (Stage2.ptPlace (R j)) := by
            have := Finset.single_le_sum (f := fun k : Fin d =>
              Finsupp.single (Stage2.ptPlace (R k)) (1 : ℤ) (Stage2.ptPlace (R j)))
              (fun k _ => by simp only [Finsupp.single_apply]; split_ifs <;> omega) (Finset.mem_univ j)
            simpa using this
          omega
        exact Finset.disjoint_left.mp hdisj_uK hmem1 hmem2
      have hsum_eval : ∀ S : Finset (Fin d),
          Stage2.evalDiv uK (∑ i ∈ S, Finsupp.single (Stage2.ptPlace (R i)) (1 : ℤ)) =
            ∏ i ∈ S, Stage2.normRes (Stage2.ptPlace (R i)) uK.val := fun S => by
        induction S using Finset.induction_on with
        | empty => simp [Stage2.evalDiv]
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, Stage2.evalDiv_add uK
            (fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact hord_zero a)
            (fun v hv => by
              rcases mem_support_finset_sum hv with ⟨j, _, hj⟩
              rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj)]; exact hord_zero j),
            Stage2.evalDiv_single, zpow_one, ih]
      rw [hsum_eval]
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases hnorm i with ⟨hne, hQ, hRi⟩
      have huK_val : uK.val = Stage2.toFuncField 1 (Stage2.linFormV1 (-(φ t)) (-(φ t) + 1) (-(φ t) + φ c)) /
          Stage2.toFuncField 1 (Stage2.linFormV1 (1 : K) 1 1) := by simp [uK, Stage2.toFuncFieldUnit]
      have hL1_ev : Stage2.evalV 1 (Stage2.linFormV1 (1 : K) 1 1) (1 - u i - v i) (u i) (v i) = 1 := by
        rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ]; ring
      rw [hRi, huK_val, Stage2.normRes_ptPlace_divHomRatio _ _ hne hQ (by rw [hL1_ev]; exact one_ne_zero),
        hL1_ev, div_one, Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ]; ring
    have hdisj_u : Disjoint (Stage2.divFuncRaw (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) hL_ne /
        Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne)).support E.support := by
      have hraw := Stage2.divHomRatio_val 1 _ _ hL_ne L1_V1_Q7_ne
      change Stage2.divFuncRaw _ = _ at hraw; rw [hraw]
      exact Disjoint.mono_left Finsupp.support_sub (Finset.disjoint_union_left.mpr ⟨hdisj, hE.disjL1⟩)
    have hRHS := evalDiv_mapDiv φ (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) hL_ne /
        Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne) hdisj_u
    rw [hE.eval_eq (-t) 1 c hL_ne hdisj, map_div₀] at hRHS
    have hmap_u : mapFuncFieldUnit φ (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) hL_ne /
        Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne) = uK := by
      apply Units.ext
      simp only [uK, mapFuncFieldUnit, Units.coe_map, Units.val_div_eq_div_val, Units.val_mk0, Stage2.toFuncFieldUnit]
      change mapFuncField φ (Stage2.toFuncField 1 _ / Stage2.toFuncField 1 _) = _
      rw [map_div₀, mapFuncField_toFuncField, mapFuncField_toFuncField, hL_K, hL1_K]
    rw [hmap_u, hev_prod] at hRHS
    rw [Polynomial.eval_map_apply, ← hchow_ev t c, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_prod_p']
    have hden_ne : φ denW ≠ 0 := (map_ne_zero φ).mpr hE.den_ne
    have hprod_eq : ∏ i : Fin d, (-Polynomial.X + Polynomial.C (u i + φ c * v i)).eval (φ t) =
        ∏ i : Fin d, (-(φ t) + u i + φ c * v i) :=
      Finset.prod_congr rfl fun i _ => by simp; ring
    rw [hprod_eq, hRHS, mul_div_cancel₀ _ hden_ne]
  have hev0 := congrArg (Polynomial.eval (φ t0)) hpoly_eq
  rw [Polynomial.eval_map_apply, ← hchow_ev t0 c, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_prod_p'] at hev0
  rw [hev0]; congr 1
  refine Finset.prod_congr rfl fun i _ => by simp; ring

/-- Disjointness of `E` from any disk point `diskParamPt B mB` via a single `chowW ≠ 0` witness. -/
theorem IsChowWDiv.notMem_support_ptPlace_of_chowW_ne_zero {d : ℕ}
    {E : Stage2.Div ℚ_[7]} {denW : ℚ_[7]}
    {chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7]} (hE : IsChowWDiv d E denW chowW)
    (hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]),
      ∀ t c : ℚ_[7], chowW (-t) 1 c = (chowP.eval (Polynomial.C c)).eval t)
    (B : Disk11) (mB : ℤ_[7]) (c : ℚ_[7])
    (hchow : chowW (-(((diskParam B mB).2.1 : ℚ_[7]) + c * (diskParam B mB).2.2) /
        (((diskParam B mB).1 : ℚ_[7]) + (diskParam B mB).2.1 + (diskParam B mB).2.2)) 1 c ≠ 0) :
    Stage2.ptPlace (diskParamPt B mB) ∉ E.support := by
  intro hmem
  let K := AlgebraicClosure ℚ_[7]
  let φ : ℚ_[7] →+* K := algebraMap ℚ_[7] K
  have h13K : (13 : K) ≠ 0 := by rw [← map_ofNat φ 13]; exact (map_ne_zero φ).mpr (by norm_num)
  have : Fact ((13 : K) ≠ 0) := ⟨h13K⟩
  rcases hE.exists_pts_chow_prod hpoly with ⟨R, u, v, hR_eq, hnorm, hprod⟩
  have hmemK : Stage2.ptPlace (Stage2.mapPt φ (diskParamPt B mB)) ∈ (Stage2.mapDiv φ E).support := by
    have hpos : (0 : ℤ) < E (Stage2.ptPlace (diskParamPt B mB)) :=
      lt_of_le_of_ne (hE.nonneg _) (Ne.symm (Finsupp.mem_support_iff.mp hmem))
    have hle := mapDiv_mono' φ (show Finsupp.single (Stage2.ptPlace (diskParamPt B mB)) (1 : ℤ) ≤ E by
      intro pl; simp only [Finsupp.single_apply]; split_ifs with h
      · subst h; omega
      · exact hE.nonneg pl)
    rw [Stage2.mapDiv_ptPlace] at hle
    have h1 := hle (Stage2.ptPlace (Stage2.mapPt φ (diskParamPt B mB)))
    simp only [Finsupp.single_eq_same] at h1
    exact Finsupp.mem_support_iff.mpr (by omega)
  rw [hR_eq] at hmemK
  have hex : ∃ i : Fin d, Stage2.ptPlace (Stage2.mapPt φ (diskParamPt B mB)) = Stage2.ptPlace (R i) := by
    rcases mem_support_finset_sum hmemK with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_singleton.mp (Finsupp.support_single_subset hi)⟩
  rcases hex with ⟨i, hi⟩
  have hpt : Stage2.mapPt φ (diskParamPt B mB) = R i := Stage2.ptPlace_injective K hi
  rcases hnorm i with ⟨hne, hQ, hRi⟩
  rw [hRi] at hpt
  have hpeq := Stage2.mkPt_eq_iff.mp (by
    change Stage2.mkPt (φ (diskParam B mB).1) (φ (diskParam B mB).2.1) (φ (diskParam B mB).2.2) _ _ = _ at hpt
    exact hpt)
  rcases hpeq with ⟨s, hs, hx, hy, hz⟩
  have hs_eq : s = φ (((diskParam B mB).1 : ℚ_[7]) + (diskParam B mB).2.1 + (diskParam B mB).2.2) := by
    rw [map_add, map_add, hx, hy, hz]; ring
  let t0 : ℚ_[7] := (((diskParam B mB).2.1 : ℚ_[7]) + c * (diskParam B mB).2.2) /
    (((diskParam B mB).1 : ℚ_[7]) + (diskParam B mB).2.1 + (diskParam B mB).2.2)
  have ht0_eq : φ t0 = u i + φ c * v i := by
    dsimp only [t0]
    rw [map_div₀, map_add, map_mul, ← hs_eq, hy, hz]
    field_simp [hs]
  have hzero : φ (chowW (-t0) 1 c) = 0 := by
    rw [hprod t0 c]
    have hfac0 : ∏ j : Fin d, (-(φ t0) + u j + φ c * v j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ht0_eq]; ring)
    rw [hfac0, mul_zero]
  have hchow' : chowW (-t0) 1 c ≠ 0 := by
    dsimp only [t0]; rw [← neg_div]; exact hchow
  exact hchow' ((map_eq_zero φ).mp hzero)

/-- Disjointness of `E` from a golden line residual `RLineF ℚ_[7] l` (for `l ∈ {0, 1, 2}` where
`goldLine l = b_l • linFormV1 (-t_l) (-t_l + 1) (-t_l + c_l)`). -/
theorem IsChowWDiv.disjoint_RLineF_of_chowW_ne_zero {d : ℕ}
    {E : Stage2.Div ℚ_[7]} {denW : ℚ_[7]}
    {chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7]} (hE : IsChowWDiv d E denW chowW)
    (hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]),
      ∀ t c : ℚ_[7], chowW (-t) 1 c = (chowP.eval (Polynomial.C c)).eval t)
    (l : Fin 4) (t_l c_l b_l : ℚ_[7]) (hb : b_l ≠ 0)
    (hgold : goldLine (R := ℚ_[7]) l =
      b_l • Stage2.linFormV1 (-t_l) (-t_l + 1) (-t_l + c_l))
    (hchow : chowW (-t_l) 1 c_l ≠ 0) :
    Disjoint E.support (RLineF ℚ_[7] l).support := by
  let K := AlgebraicClosure ℚ_[7]
  let φ : ℚ_[7] →+* K := algebraMap ℚ_[7] K
  have h13K : (13 : K) ≠ 0 := by rw [← map_ofNat φ 13]; exact (map_ne_zero φ).mpr (by norm_num)
  have : Fact ((13 : K) ≠ 0) := ⟨h13K⟩
  rcases hE.exists_pts_chow_prod hpoly with ⟨R, u, v, hR_eq, hnorm, hprod⟩
  rw [Finset.disjoint_left]; intro pl hplE hplR
  have hle_gold : RLineF ℚ_[7] l ≤ Stage2.divHom 1 (goldLine (R := ℚ_[7]) l) (goldLine_ne_zero l) := by
    unfold RLineF
    intro w; simp only [Finsupp.sub_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hpl_gold : pl ∈ (Stage2.divHom 1 (goldLine (R := ℚ_[7]) l) (goldLine_ne_zero l)).support := by
    have hposR : (0 : ℤ) < RLineF ℚ_[7] l pl :=
      lt_of_le_of_ne (RLineF_nonneg l pl) (Ne.symm (Finsupp.mem_support_iff.mp hplR))
    have hposG := lt_of_lt_of_le hposR (hle_gold pl)
    exact Finsupp.mem_support_iff.mpr (by omega)
  have hE_le : Finsupp.single pl (1 : ℤ) ≤ E := fun w => by
    simp only [Finsupp.single_apply]; split_ifs with hw
    · subst hw; exact lt_of_le_of_ne (hE.nonneg pl) (Ne.symm (Finsupp.mem_support_iff.mp hplE))
    · exact hE.nonneg w
  have hG_le : Finsupp.single pl (1 : ℤ) ≤ Stage2.divHom 1 (goldLine (R := ℚ_[7]) l) (goldLine_ne_zero l) := fun w => by
    simp only [Finsupp.single_apply]; split_ifs with hw
    · subst hw; exact lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ _ pl) (Ne.symm (Finsupp.mem_support_iff.mp hpl_gold))
    · exact Stage2.divHom_nonneg 1 _ _ w
  have hmap_pos : (Stage2.mapDiv φ (Finsupp.single pl 1)).support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
    have hdeg := congrArg Stage2.degDiv hemp
    rw [Stage2.degDiv_mapDiv, Stage2.degDiv_single, map_zero, mul_one] at hdeg
    exact absurd (Nat.cast_eq_zero.mp hdeg) (Nat.ne_of_gt (Stage2.placeDeg_pos pl))
  rcases hmap_pos with ⟨plK, hplK⟩
  have hplK_E : plK ∈ (Stage2.mapDiv φ E).support := by
    have h1 := mapDiv_mono' φ hE_le plK
    have hpos : (0 : ℤ) < Stage2.mapDiv φ (Finsupp.single pl 1) plK :=
      lt_of_le_of_ne (mapDiv_nonneg φ (fun w => by simp [Finsupp.single_apply]; split_ifs <;> omega) plK)
        (Ne.symm (Finsupp.mem_support_iff.mp hplK))
    exact Finsupp.mem_support_iff.mpr (by omega)
  have hplK_G : plK ∈ (Stage2.mapDiv φ (Stage2.divHom 1 (goldLine (R := ℚ_[7]) l) (goldLine_ne_zero l))).support := by
    have h1 := mapDiv_mono' φ hG_le plK
    have hpos : (0 : ℤ) < Stage2.mapDiv φ (Finsupp.single pl 1) plK :=
      lt_of_le_of_ne (mapDiv_nonneg φ (fun w => by simp [Finsupp.single_apply]; split_ifs <;> omega) plK)
        (Ne.symm (Finsupp.mem_support_iff.mp hplK))
    exact Finsupp.mem_support_iff.mpr (by omega)
  rw [hR_eq] at hplK_E
  have hex : ∃ i : Fin d, plK = Stage2.ptPlace (R i) := by
    rcases mem_support_finset_sum hplK_E with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_singleton.mp (Finsupp.support_single_subset hi)⟩
  rcases hex with ⟨i, rfl⟩
  rw [Stage2.mapDiv_divHom] at hplK_G
  rcases hnorm i with ⟨hne, hQ, hRi⟩
  have hposK : (0 : ℤ) < Stage2.divHom 1 _ _ (Stage2.ptPlace (R i)) :=
    lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ _ _) (Ne.symm (Finsupp.mem_support_iff.mp hplK_G))
  rw [hRi, Stage2.divHom_ptPlace_pos_iff] at hposK
  have hmap_g : Stage2.mapV 1 φ (goldLine (R := ℚ_[7]) l) =
      φ b_l • Stage2.linFormV1 (-(φ t_l)) (-(φ t_l) + 1) (-(φ t_l) + φ c_l) := by
    rw [hgold]; funext t; simp [Stage2.mapV, Stage2.linFormV1, Stage2.monToV]
  rw [hmap_g, Stage2.evalV_smul, Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ] at hposK
  have hfac0 : -(φ t_l) + u i + φ c_l * v i = 0 := by
    rcases mul_eq_zero.mp hposK with hb0 | hlin0
    · exact absurd ((map_eq_zero φ).mp hb0) hb
    · linear_combination hlin0
  have hzero : φ (chowW (-t_l) 1 c_l) = 0 := by
    rw [hprod t_l c_l, Finset.prod_eq_zero (Finset.mem_univ i) hfac0, mul_zero]
  exact hchow ((map_eq_zero φ).mp hzero)

/-- Disjointness of `E` from `RLineF ℚ_[7] 3` (`goldLine 3 = X + Y - 2Z = 1*L1 + 0*Y - 3*Z`, where `b = 0`)
via `chowW 1 0 (-3) ≠ 0` when `chowW` is homogeneous in `(a, b, c)`. -/
theorem IsChowWDiv.disjoint_RLineF3_of_chowW_ne_zero {d : ℕ}
    {E : Stage2.Div ℚ_[7]} {denW : ℚ_[7]}
    {chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7]} (hE : IsChowWDiv d E denW chowW)
    (hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]),
      ∀ t c : ℚ_[7], chowW (-t) 1 c = (chowP.eval (Polynomial.C c)).eval t)
    (hpoly_b : ∃ qB : Polynomial ℚ_[7], ∀ b : ℚ_[7], chowW 1 b (-3) = qB.eval b)
    (hhom : ∀ (s a b c : ℚ_[7]), chowW (s * a) (s * b) (s * c) = s ^ d * chowW a b c)
    (hchow : chowW 1 0 (-3) ≠ 0) :
    Disjoint E.support (RLineF ℚ_[7] 3).support := by
  let K := AlgebraicClosure ℚ_[7]
  let φ : ℚ_[7] →+* K := algebraMap ℚ_[7] K
  have h13K : (13 : K) ≠ 0 := by rw [← map_ofNat φ 13]; exact (map_ne_zero φ).mpr (by norm_num)
  have : Fact ((13 : K) ≠ 0) := ⟨h13K⟩
  rcases hE.exists_pts_chow_prod hpoly with ⟨R, u, v, hR_eq, hnorm, hprod⟩
  rcases hpoly_b with ⟨qB, hqB⟩
  have hprod0 : φ (chowW 1 0 (-3)) = φ denW * ∏ i : Fin d, (1 + (-3 : K) * v i) := by
    have hpb : qB.map φ = Polynomial.C (φ denW) * ∏ i : Fin d, (Polynomial.C (1 + (-3 : K) * v i) + Polynomial.C (u i) * Polynomial.X) := by
      have hinf : (Set.image φ (Set.univ \ {(0 : ℚ_[7])})).Infinite :=
        Set.Infinite.image (fun _ _ _ _ h => φ.injective h)
          (Set.Infinite.sdiff Set.infinite_univ (Set.finite_singleton 0))
      refine poly_eq_of_infinite_eval' _ hinf ?_
      rintro _ ⟨b, hb, rfl⟩
      have hb0 : b ≠ 0 := by simpa using hb.2
      rw [Polynomial.eval_map_apply, ← hqB b, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_prod_p']
      have hs : chowW 1 b (-3) = b ^ d * chowW (-((-1 : ℚ_[7]) / b)) 1 (-3 / b) := by
        rw [← hhom b (-((-1 : ℚ_[7]) / b)) 1 (-3 / b)]
        congr 1 <;> field_simp [hb0]
      rw [hs, map_mul, map_pow, hprod ((-1 : ℚ_[7]) / b) (-3 / b)]
      have hfac : (φ b) ^ d * (φ denW * ∏ i : Fin d, (-(φ ((-1 : ℚ_[7]) / b)) + u i + φ (-3 / b) * v i)) =
          φ denW * ∏ i : Fin d, (φ b * (-(φ ((-1 : ℚ_[7]) / b)) + u i + φ (-3 / b) * v i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      rw [hfac]; congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      have hfb : φ b ≠ 0 := (map_ne_zero φ).mpr hb0
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        map_div₀, map_neg, map_one, map_ofNat]
      field_simp [hfb]; ring
    have hev0 := congrArg (Polynomial.eval (φ 0)) hpb
    rw [Polynomial.eval_map_apply, ← hqB 0, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_prod_p'] at hev0
    simpa [map_zero] using hev0
  rw [Finset.disjoint_left]; intro pl hplE hplR
  have hgold3 : goldLine (R := ℚ_[7]) 3 = Stage2.linFormV1 (1 : ℚ_[7]) 1 (-2) := by
    funext t; simp [goldLine, goldLineZ, Stage2.mapV, Stage2.linFormV1, Stage2.monToV]
  have hle_gold : RLineF ℚ_[7] 3 ≤ Stage2.divHom 1 (goldLine (R := ℚ_[7]) 3) (goldLine_ne_zero 3) := by
    unfold RLineF; intro w; simp only [Finsupp.sub_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hpl_gold : pl ∈ (Stage2.divHom 1 (goldLine (R := ℚ_[7]) 3) (goldLine_ne_zero 3)).support := by
    have hposR : (0 : ℤ) < RLineF ℚ_[7] 3 pl :=
      lt_of_le_of_ne (RLineF_nonneg 3 pl) (Ne.symm (Finsupp.mem_support_iff.mp hplR))
    exact Finsupp.mem_support_iff.mpr (by linarith [hle_gold pl])
  have hE_le : Finsupp.single pl (1 : ℤ) ≤ E := fun w => by
    simp only [Finsupp.single_apply]; split_ifs with hw
    · subst hw; exact lt_of_le_of_ne (hE.nonneg pl) (Ne.symm (Finsupp.mem_support_iff.mp hplE))
    · exact hE.nonneg w
  have hG_le : Finsupp.single pl (1 : ℤ) ≤ Stage2.divHom 1 (goldLine (R := ℚ_[7]) 3) (goldLine_ne_zero 3) := fun w => by
    simp only [Finsupp.single_apply]; split_ifs with hw
    · subst hw; exact lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ _ pl) (Ne.symm (Finsupp.mem_support_iff.mp hpl_gold))
    · exact Stage2.divHom_nonneg 1 _ _ w
  have hmap_pos : (Stage2.mapDiv φ (Finsupp.single pl 1)).support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
    have hdeg := congrArg Stage2.degDiv hemp
    rw [Stage2.degDiv_mapDiv, Stage2.degDiv_single, map_zero, mul_one] at hdeg
    exact absurd (Nat.cast_eq_zero.mp hdeg) (Nat.ne_of_gt (Stage2.placeDeg_pos pl))
  rcases hmap_pos with ⟨plK, hplK⟩
  have hplK_E : plK ∈ (Stage2.mapDiv φ E).support := by
    have h1 := mapDiv_mono' φ hE_le plK
    have hpos : (0 : ℤ) < Stage2.mapDiv φ (Finsupp.single pl 1) plK :=
      lt_of_le_of_ne (mapDiv_nonneg φ (fun w => by simp [Finsupp.single_apply]; split_ifs <;> omega) plK)
        (Ne.symm (Finsupp.mem_support_iff.mp hplK))
    exact Finsupp.mem_support_iff.mpr (by omega)
  have hplK_G : plK ∈ (Stage2.mapDiv φ (Stage2.divHom 1 (goldLine (R := ℚ_[7]) 3) (goldLine_ne_zero 3))).support := by
    have h1 := mapDiv_mono' φ hG_le plK
    have hpos : (0 : ℤ) < Stage2.mapDiv φ (Finsupp.single pl 1) plK :=
      lt_of_le_of_ne (mapDiv_nonneg φ (fun w => by simp [Finsupp.single_apply]; split_ifs <;> omega) plK)
        (Ne.symm (Finsupp.mem_support_iff.mp hplK))
    exact Finsupp.mem_support_iff.mpr (by omega)
  rw [hR_eq] at hplK_E
  have hex : ∃ i : Fin d, plK = Stage2.ptPlace (R i) := by
    rcases mem_support_finset_sum hplK_E with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_singleton.mp (Finsupp.support_single_subset hi)⟩
  rcases hex with ⟨i, rfl⟩
  rw [Stage2.mapDiv_divHom] at hplK_G
  rcases hnorm i with ⟨hne, hQ, hRi⟩
  have hposK : (0 : ℤ) < Stage2.divHom 1 _ _ (Stage2.ptPlace (R i)) :=
    lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ _ _) (Ne.symm (Finsupp.mem_support_iff.mp hplK_G))
  rw [hRi, Stage2.divHom_ptPlace_pos_iff] at hposK
  have hmap_g : Stage2.mapV 1 φ (goldLine (R := ℚ_[7]) 3) =
      Stage2.linFormV1 (1 : K) 1 (-2) := by
    rw [hgold3]; funext t; simp [Stage2.mapV, Stage2.linFormV1, Stage2.monToV, map_ofNat]
  rw [hmap_g, Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ] at hposK
  have hfac0 : (1 : K) + (-3 : K) * v i = 0 := by linear_combination hposK
  have hzero : φ (chowW 1 0 (-3)) = 0 := by
    rw [hprod0, Finset.prod_eq_zero (Finset.mem_univ i) hfac0, mul_zero]
  exact hchow ((map_eq_zero φ).mp hzero)

/-- **Universal Direct 3-Point Splitting Theorem for `T₂`** (`T2(V0)`, `T2(V1)`, `T2(P4)`):
if `IsChowWDiv 3 E denW chowW` has `t2PwPS` / `t2QvPS` over `ℤ_[7]` (with `disc ≢ 0 mod 7`)
whose monic cubic `t^3 + Pw 2 * t^2 + Pw 1 * t + Pw 0` splits mod 7 into 3 distinct simple roots
`w0 : Fin 3 → ZMod 7` matching 3 disks `B : Fin 3 → Disk11` (via `vA`), then
`E = ∑ i : Fin 3, [diskParamPt (B i) (m_i)]` for `m_i : ℤ_[7]` with `evalMonic Pw (w(B_i(m_i))) = 0`! -/
theorem direct_split_T2_of_three_disks
    (E : Stage2.Div ℚ_[7]) (denW : ℚ_[7])
    (chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7]) (hE : IsChowWDiv 3 E denW chowW)
    (lam : ℤ) (Pw Qv vA : Fin 3 → ℤ_[7])
    (hchow_poly : ∃ chowP : Polynomial (Polynomial ℚ_[7]),
      (∀ t c : ℚ_[7], chowW (-t) 1 c = (chowP.eval (Polynomial.C c)).eval t) ∧
      (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ 3) * (chowW (-t) 1 (lam : ℚ_[7]) / denW) =
        evalMonic (fun i => (Pw i : ℚ_[7])) t) ∧
      (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ 2) *
        ((Polynomial.derivative chowP).eval (Polynomial.C (lam : ℚ_[7]))).eval t / denW =
        evalQuot (fun i => (Qv i : ℚ_[7])) t))
    (hvA : quotMul Pw (quotDeriv Pw) vA = Qv)
    (B : Fin 3 → Disk11) (w0 : Fin 3 → ZMod 7)
    (hw0_inj : Function.Injective w0)
    (hw0_root : ∀ i : Fin 3, (w0 i) ^ 3 + PadicInt.toZMod (Pw 2) * (w0 i) ^ 2 +
      PadicInt.toZMod (Pw 1) * (w0 i) + PadicInt.toZMod (Pw 0) = 0)
    (hw0_deriv : ∀ i : Fin 3, 3 * (w0 i) ^ 2 + 2 * PadicInt.toZMod (Pw 2) * (w0 i) +
      PadicInt.toZMod (Pw 1) ≠ 0)
    (hmatch : ∀ i : Fin 3,
      let v0 := PadicInt.toZMod (vA 0) + PadicInt.toZMod (vA 1) * w0 i + PadicInt.toZMod (vA 2) * (w0 i) ^ 2
      let u0 := w0 i - (lam : ZMod 7) * v0
      ProjEq (1 - u0 - v0) u0 v0 (diskF7Pt (B i)).1 (diskF7Pt (B i)).2.1 (diskF7Pt (B i)).2.2) :
    ∃ mB : Fin 3 → ℤ_[7],
      E = ∑ i : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B i) (mB i))) (1 : ℤ) ∧
      ∀ i : Fin 3,
        let p := diskParam (B i) (mB i)
        let l1 := p.1 + p.2.1 + p.2.2
        let w := p.2.1 + (lam : ℤ_[7]) * p.2.2
        w ^ 3 + Pw 2 * w ^ 2 * l1 + Pw 1 * w * l1 ^ 2 + Pw 0 * l1 ^ 3 = 0 := by
  let K := AlgebraicClosure ℚ_[7]
  let φQ : ℚ_[7] →+* K := algebraMap ℚ_[7] K
  let ι : ℤ_[7] →+* ℚ_[7] := algebraMap ℤ_[7] ℚ_[7]
  let φ : ℤ_[7] →+* K := φQ.comp ι
  have h13K : (13 : K) ≠ 0 := by rw [← map_ofNat φQ 13]; exact (map_ne_zero φQ).mpr (by norm_num)
  have : Fact ((13 : K) ≠ 0) := ⟨h13K⟩
  rcases hchow_poly with ⟨chowP, hchow_ev, hPw_eq, hQv_eq⟩
  rcases hE.exists_pts_chow_prod ⟨chowP, hchow_ev⟩ with ⟨R, u, v, hR_eq, hnorm, hprod⟩
  let polyP : Polynomial ℤ_[7] :=
    Polynomial.X ^ 3 + Polynomial.C (Pw 2) * Polynomial.X ^ 2 +
    Polynomial.C (Pw 1) * Polynomial.X + Polynomial.C (Pw 0)
  have hα_ex : ∀ i : Fin 3, ∃ a : ℤ_[7], Polynomial.aeval a polyP = 0 ∧ PadicInt.toZMod a = w0 i := fun i => by
    let a0 : ℤ_[7] := ((w0 i).val : ℤ_[7])
    have ha0_mod : PadicInt.toZMod a0 = w0 i := by simp [a0]
    have hval7 : PadicInt.toZMod (Polynomial.aeval a0 polyP) = 0 := by
      simp only [polyP, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ha0_mod]
      exact hw0_root i
    have hder_eq : Polynomial.aeval a0 (Polynomial.derivative polyP) =
        3 * a0 ^ 2 + 2 * Pw 2 * a0 + Pw 1 := by
      dsimp only [polyP]
      simp only [Polynomial.derivative_C, Polynomial.derivative_C_mul, Polynomial.derivative_X,
        Polynomial.derivative_pow, Nat.cast_ofNat, map_add, map_mul, map_pow, map_one, map_zero,
        Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, map_ofNat]
      ring
    have hder7 : PadicInt.toZMod (Polynomial.aeval a0 (Polynomial.derivative polyP)) ≠ 0 := by
      rw [hder_eq]; simp only [map_add, map_mul, map_pow, map_ofNat, ha0_mod]; exact hw0_deriv i
    have hd_norm : ‖Polynomial.aeval a0 (Polynomial.derivative polyP)‖ = 1 :=
      PadicInt.isUnit_iff.mp ((isUnit_iff_toZMod_ne_zero _).mpr hder7)
    have hv_norm : ‖Polynomial.aeval a0 polyP‖ < 1 :=
      (norm_lt_one_iff_dvd_seven _).mpr ((toZMod_eq_zero_iff_dvd_seven _).mp hval7)
    have hlt : ‖Polynomial.aeval a0 polyP‖ < ‖Polynomial.aeval a0 (Polynomial.derivative polyP)‖ ^ 2 := by
      rw [hd_norm]; simpa using hv_norm
    rcases hensels_lemma hlt with ⟨a, ha_root, ha_close, _, _⟩
    have ha_mod : PadicInt.toZMod a = w0 i := by
      rw [hd_norm] at ha_close
      have hdvd : (7 : ℤ_[7]) ∣ a - a0 := (norm_lt_one_iff_dvd_seven _).mp ha_close
      have hsub0 : PadicInt.toZMod (a - a0) = 0 := (toZMod_eq_zero_iff_dvd_seven _).mpr hdvd
      rw [map_sub, ha0_mod] at hsub0; exact sub_eq_zero.mp hsub0
    exact ⟨a, ha_root, ha_mod⟩
  choose α hα_root hα_mod using hα_ex
  let w : Fin 3 → K := fun i => u i + (lam : K) * v i
  have hPw_prod : ∀ t : K, evalMonic (fun i => φ (Pw i)) t = ∏ i : Fin 3, (t - w i) := by
    have hpoly_w : Polynomial.X ^ 3 + ∑ i : Fin 3, Polynomial.C (φ (Pw i)) * Polynomial.X ^ i.1 =
        ∏ i : Fin 3, (Polynomial.X - Polynomial.C (w i)) := by
      have hinf : (Set.image φQ Set.univ).Infinite :=
        Set.Infinite.image (fun _ _ _ _ h => φQ.injective h) Set.infinite_univ
      refine poly_eq_of_infinite_eval' _ hinf ?_
      rintro _ ⟨t, -, rfl⟩
      have h1 := congrArg φQ (hPw_eq t)
      rw [map_mul, map_pow, map_neg, map_one, map_div₀, hprod t (lam : ℚ_[7]),
        mul_div_cancel_left₀ _ ((map_ne_zero φQ).mpr hE.den_ne)] at h1
      have hLHS : Polynomial.eval (φQ t) (Polynomial.X ^ 3 + ∑ i : Fin 3, Polynomial.C (φ (Pw i)) * Polynomial.X ^ i.1) =
          φQ (evalMonic (fun i => (Pw i : ℚ_[7])) t) := by
        simp [evalMonic, Fin.sum_univ_three, φ, ι]
      rw [hLHS, ← h1, eval_finset_prod_p']
      simp only [Fin.prod_univ_three, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, w, map_intCast]
      ring
    intro t; have ht := congrArg (Polynomial.eval t) hpoly_w
    rw [eval_finset_prod_p'] at ht
    simpa [evalMonic, Fin.sum_univ_three] using ht
  have hα_inj : Function.Injective (fun j => φ (α j)) := fun i j hij => by
    have h1 : α i = α j := Subtype.ext (φQ.injective hij)
    exact hw0_inj (by rw [← hα_mod i, ← hα_mod j, h1])
  have hα_eval : ∀ j : Fin 3, evalMonic (fun i => φ (Pw i)) (φ (α j)) = 0 := fun j => by
    have h0 := congrArg φ (hα_root j)
    simp only [polyP, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
      map_add, map_mul, map_pow, map_zero] at h0
    simp only [evalMonic, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; linear_combination h0
  have hex_i : ∀ j : Fin 3, ∃ i : Fin 3, w i = φ (α j) := fun j => by
    have h0 := hα_eval j; rw [hPw_prod] at h0
    rcases Finset.prod_eq_zero_iff.mp h0 with ⟨i, _, hi⟩
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  choose σ_fn hσ_fn using hex_i
  have hσ_inj : Function.Injective σ_fn := fun j1 j2 h =>
    hα_inj (by dsimp only; rw [← hσ_fn j1, ← hσ_fn j2, h])
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective σ_fn ((Finite.injective_iff_bijective).mp hσ_inj)
  have hQv_sum : ∀ t : K, evalQuot (fun i => φ (Qv i)) t =
      ∑ i : Fin 3, v i * ∏ k ∈ Finset.univ.erase i, (t - w k) := by
    have hpoly_c : ∀ c : ℚ_[7],
        (∏ i : Fin 3, (-Polynomial.X + Polynomial.C (u i + φQ c * v i))) =
          Polynomial.C (φQ denW)⁻¹ * ((chowP.eval (Polynomial.C c)).map φQ) := fun c => by
      have hinf : (Set.image φQ Set.univ).Infinite :=
        Set.Infinite.image (fun _ _ _ _ h => φQ.injective h) Set.infinite_univ
      refine poly_eq_of_infinite_eval' _ hinf ?_
      rintro _ ⟨t, -, rfl⟩
      rw [eval_finset_prod_p', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply,
        ← hchow_ev t c, hprod t c, inv_mul_cancel_left₀ ((map_ne_zero φQ).mpr hE.den_ne)]
      refine Finset.prod_congr rfl fun i _ => by simp; ring
    let P_uv : Polynomial (Polynomial K) :=
      ∏ i : Fin 3, (Polynomial.C (-Polynomial.X + Polynomial.C (u i)) + Polynomial.C (Polynomial.C (v i)) * Polynomial.X)
    let Q_chow : Polynomial (Polynomial K) :=
      Polynomial.C (Polynomial.C (φQ denW)⁻¹) * (chowP.map (Polynomial.mapRingHom φQ))
    have hPQ : P_uv = Q_chow := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
      refine poly_eq_of_infinite_eval' (Set.image φQ Set.univ)
        (Set.Infinite.image (fun _ _ _ _ h => φQ.injective h) Set.infinite_univ) ?_
      rintro _ ⟨t, -, rfl⟩
      let evT : Polynomial K →+* K := Polynomial.evalRingHom (φQ t)
      have h1 : P_uv.map evT = Q_chow.map evT := by
        refine poly_eq_of_infinite_eval' (Set.image φQ Set.univ)
          (Set.Infinite.image (fun _ _ _ _ h => φQ.injective h) Set.infinite_univ) ?_
        rintro _ ⟨c, -, rfl⟩
        have hc := congrArg (Polynomial.eval (φQ t)) (hpoly_c c)
        rw [eval_finset_prod_p', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply] at hc
        have hL : (P_uv.map evT).eval (φQ c) = ∏ i : Fin 3, (-Polynomial.X + Polynomial.C (u i + φQ c * v i)).eval (φQ t) := by
          dsimp only [P_uv]; rw [Polynomial.map_prod, eval_finset_prod_p']
          refine Finset.prod_congr rfl fun i _ => by simp [evT]; ring
        have hR : (Q_chow.map evT).eval (φQ c) = (φQ denW)⁻¹ * ((chowP.eval (Polynomial.C c)).map φQ).eval (φQ t) := by
          dsimp only [Q_chow]
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.map_map, Polynomial.eval_map]
          have hcomp2 : ∀ q : Polynomial (Polynomial ℚ_[7]),
              q.eval₂ (evT.comp (Polynomial.mapRingHom φQ)) (φQ c) = ((q.eval (Polynomial.C c)).map φQ).eval (φQ t) := fun q => by
            induction q using Polynomial.induction_on' with
            | add p1 p2 ih1 ih2 => simp [Polynomial.eval₂_add, Polynomial.eval_add, Polynomial.map_add, ih1, ih2]
            | monomial k a =>
              simp only [Polynomial.eval₂_monomial, Polynomial.eval_monomial, RingHom.comp_apply,
                Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom, evT, Polynomial.eval_C,
                Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.eval_mul,
                Polynomial.eval_pow, Polynomial.eval_map_apply]
          rw [hcomp2 chowP]; simp [evT]
        rw [hL, hR, hc, Polynomial.eval_map_apply]
      have hcn := congrArg (fun p => p.coeff n) h1
      simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, evT] using hcn
    have hmap_eval : ∀ q : Polynomial (Polynomial ℚ_[7]),
        (q.map (Polynomial.mapRingHom φQ)).eval (Polynomial.C (lam : K)) =
        (q.eval (Polynomial.C (lam : ℚ_[7]))).map φQ := fun q => by
      induction q using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, Polynomial.map_add, ih1, ih2]
      | monomial k a =>
        rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_intCast φQ lam, Polynomial.coe_mapRingHom]
    have hderiv_P : ∀ t : K, ((Polynomial.derivative P_uv).eval (Polynomial.C (lam : K))).eval t =
        ∑ i : Fin 3, v i * ∏ j ∈ Finset.univ.erase i, (t - w j) := fun t => by
      have hP3 : P_uv =
          (Polynomial.C (-Polynomial.X + Polynomial.C (u 0)) + Polynomial.C (Polynomial.C (v 0)) * Polynomial.X) *
          (Polynomial.C (-Polynomial.X + Polynomial.C (u 1)) + Polynomial.C (Polynomial.C (v 1)) * Polynomial.X) *
          (Polynomial.C (-Polynomial.X + Polynomial.C (u 2)) + Polynomial.C (Polynomial.C (v 2)) * Polynomial.X) := by
        dsimp only [P_uv]; rw [Fin.prod_univ_three]
      rw [hP3, Polynomial.derivative_mul, Polynomial.derivative_mul]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
        Polynomial.derivative_X, zero_add, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Fin.sum_univ_three, w]
      have he0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      have he1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
      have he2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
      rw [he0, he1, he2]; simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
        Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
      ring
    have hderiv_Q : ∀ t : K, ((Polynomial.derivative Q_chow).eval (Polynomial.C (lam : K))).eval t =
        evalQuot (fun i => φ (Qv i)) t := by
      have hpolyQ : (Polynomial.derivative Q_chow).eval (Polynomial.C (lam : K)) =
          ∑ i : Fin 3, Polynomial.C (φ (Qv i)) * Polynomial.X ^ i.1 := by
        refine poly_eq_of_infinite_eval' (Set.image φQ Set.univ)
          (Set.Infinite.image (fun _ _ _ _ h => φQ.injective h) Set.infinite_univ) ?_
        rintro _ ⟨s, -, rfl⟩
        have h1 := congrArg φQ (hQv_eq s)
        simp only [map_div₀, neg_one_sq, one_mul] at h1
        have hevQ : φQ (evalQuot (fun i => (Qv i : ℚ_[7])) s) =
            (∑ i : Fin 3, Polynomial.C (φ (Qv i)) * Polynomial.X ^ i.1).eval (φQ s) := by
          simp [evalQuot, Fin.sum_univ_three, φ, ι]
        rw [hevQ] at h1; rw [← h1]
        dsimp only [Q_chow]
        rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.derivative_map, hmap_eval (Polynomial.derivative chowP),
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply, div_eq_inv_mul]
      intro t; have ht := congrArg (Polynomial.eval t) hpolyQ
      simpa [evalQuot, Fin.sum_univ_three] using ht
    intro t; rw [← hderiv_Q t, ← hPQ, hderiv_P t]
  have hv_eq : ∀ j : Fin 3, v (σ j) = φ (evalQuot vA (α j)) := fun j => by
    have h1 := hQv_sum (w (σ j))
    rw [Finset.sum_eq_single (σ j)
      (fun i _ hi => by
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩) (sub_self _), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at h1
    have hqm : evalQuot (fun i => φ (Qv i)) (φ (α j)) =
        evalQuot (fun i => φ (quotDeriv Pw i)) (φ (α j)) * evalQuot (fun i => φ (vA i)) (φ (α j)) := by
      have hm := congrArg (fun g => evalQuot (fun i => φ (g i)) (φ (α j))) hvA
      rw [← hm]
      have hqm2 := evalQuot_quotMul (by omega : 0 < 3) (fun i => φ (Pw i)) (fun i => φ (quotDeriv Pw i))
        (fun i => φ (vA i)) (φ (α j)) (hα_eval j)
      have hmap_qm : (fun i => φ (quotMul Pw (quotDeriv Pw) vA i)) =
          quotMul (fun i => φ (Pw i)) (fun i => φ (quotDeriv Pw i)) (fun i => φ (vA i)) :=
        map_quotMul φ Pw (quotDeriv Pw) vA
      rw [hmap_qm]; exact hqm2
    have hder_prod : evalQuot (fun i => φ (quotDeriv Pw i)) (w (σ j)) =
        ∏ k ∈ Finset.univ.erase (σ j), (w (σ j) - w k) := by
      have hpoly_eq : (Polynomial.X ^ 3 + ∑ i : Fin 3, Polynomial.C (φ (Pw i)) * Polynomial.X ^ i.1) =
          ∏ k : Fin 3, (Polynomial.X - Polynomial.C (w k)) :=
        poly_eq_of_infinite_eval' Set.univ Set.infinite_univ fun t _ => by
          rw [eval_finset_prod_p']; simpa [evalMonic, Fin.sum_univ_three] using hPw_prod t
      have hd := congrArg (fun p => (Polynomial.derivative p).eval (w (σ j))) hpoly_eq
      have hdL : (Polynomial.derivative (Polynomial.X ^ 3 + ∑ i : Fin 3, Polynomial.C (φ (Pw i)) * Polynomial.X ^ i.1)).eval (w (σ j)) =
          evalQuot (fun i => φ (quotDeriv Pw i)) (w (σ j)) := by
        simp [Fin.sum_univ_three, evalQuot, quotDeriv, Polynomial.derivative_add,
          Polynomial.derivative_pow, Polynomial.derivative_C, map_ofNat]
        ring
      have hdR : (Polynomial.derivative (∏ k : Fin 3, (Polynomial.X - Polynomial.C (w k)))).eval (w (σ j)) =
          ∏ k ∈ Finset.univ.erase (σ j), (w (σ j) - w k) := by
        rw [Fin.prod_univ_three, Polynomial.derivative_mul, Polynomial.derivative_mul]
        simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          one_mul, mul_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        have hσ_cases : σ j = 0 ∨ σ j = 1 ∨ σ j = 2 := by omega
        rcases hσ_cases with hσ | hσ | hσ <;> rw [hσ]
        · have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
          rw [he, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]; ring
        · have he : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
          rw [he, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]; ring
        · have he : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
          rw [he, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]; ring
      rw [← hdL, ← hdR, hd]
    have hder_ne : ∏ k ∈ Finset.univ.erase (σ j), (w (σ j) - w k) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro k hk
      have hne_idx : σ.symm k ≠ j := fun he => (Finset.mem_erase.mp hk).1 (by rw [← he, σ.apply_symm_apply])
      have hne_w : w (σ j) ≠ w k := by
        rw [← σ.apply_symm_apply k]; change w (σ_fn j) ≠ w (σ_fn (σ.symm k))
        rw [hσ_fn j, hσ_fn (σ.symm k)]; exact fun h => hne_idx (hα_inj h).symm
      exact sub_ne_zero.mpr hne_w
    have hσj : w (σ j) = φ (α j) := hσ_fn j
    rw [hσj] at h1 hder_prod
    have hmul_eq : v (σ j) * ∏ k ∈ Finset.univ.erase (σ j), (φ (α j) - w k) =
        evalQuot (fun i => φ (vA i)) (φ (α j)) * ∏ k ∈ Finset.univ.erase (σ j), (φ (α j) - w k) := by
      rw [← h1, hqm, ← hder_prod, mul_comm]
    have hfin := mul_right_cancel₀ (by rwa [hσj] at hder_ne) hmul_eq
    have hev_vA : evalQuot (fun i => φ (vA i)) (φ (α j)) = φ (evalQuot vA (α j)) := by
      simp [evalQuot, Fin.sum_univ_three]
    exact hfin.trans hev_vA
  have hQ_ex : ∀ j : Fin 3, ∃ m_j : ℤ_[7],
      R (σ j) = Stage2.mapPt φQ (diskParamPt (B j) m_j) ∧
      let p := diskParam (B j) m_j
      let l1 := p.1 + p.2.1 + p.2.2
      let wj := p.2.1 + (lam : ℤ_[7]) * p.2.2
      wj ^ 3 + Pw 2 * wj ^ 2 * l1 + Pw 1 * wj * l1 ^ 2 + Pw 0 * l1 ^ 3 = 0 := fun j => by
    let vz : ℤ_[7] := evalQuot vA (α j)
    let uz : ℤ_[7] := α j - (lam : ℤ_[7]) * vz
    let xz : ℤ_[7] := 1 - uz - vz
    have hv_j : v (σ j) = φ vz := hv_eq j
    have hu_j : u (σ j) = φ uz := by
      have h1 : w (σ j) = φ (α j) := hσ_fn j
      dsimp only [w] at h1
      dsimp only [uz]; rw [map_sub, map_mul, map_intCast, ← h1, ← hv_j]; ring
    have hx_j : 1 - u (σ j) - v (σ j) = φ xz := by
      dsimp only [xz]; rw [map_sub, map_sub, map_one, hu_j, hv_j]
    rcases hnorm (σ j) with ⟨hneK, hQK, hRσ⟩
    have hQz : qfPoly xz uz vz = 0 := by
      apply Subtype.ext; apply φQ.injective
      change φ (qfPoly xz uz vz) = φ 0
      rw [Stage2.map_qfPoly, ← hx_j, ← hu_j, ← hv_j, hQK, map_zero]
    have hred : ProjEq (PadicInt.toZMod xz) (PadicInt.toZMod uz) (PadicInt.toZMod vz)
        (diskF7Pt (B j)).1 (diskF7Pt (B j)).2.1 (diskF7Pt (B j)).2.2 := by
      have hv0 : PadicInt.toZMod vz =
          PadicInt.toZMod (vA 0) + PadicInt.toZMod (vA 1) * w0 j + PadicInt.toZMod (vA 2) * (w0 j) ^ 2 := by
        simp [vz, evalQuot, Fin.sum_univ_three, hα_mod j]
      have hu0 : PadicInt.toZMod uz = w0 j - (lam : ZMod 7) * PadicInt.toZMod vz := by
        simp [uz, hα_mod j]
      have hx0 : PadicInt.toZMod xz = 1 - PadicInt.toZMod uz - PadicInt.toZMod vz := by simp [xz]
      rw [hx0, hu0, hv0]; exact hmatch j
    rcases (diskParam_surj_unique (B j) hQz hred).exists with ⟨m_j, u_unit, hxu, hyu, hzu⟩
    refine ⟨m_j, ?_, ?_⟩
    · rw [hRσ]; exact Stage2.mkPt_eq_iff.mpr
        ⟨φ u_unit.1, fun h0 => u_unit.ne_zero (Subtype.ext (φQ.injective (by simp [φ, ι] at h0))),
         by rw [hx_j, hxu, map_mul]; rfl,
         by rw [hu_j, hyu, map_mul]; rfl,
         by rw [hv_j, hzu, map_mul]; rfl⟩
    · dsimp only
      let p := diskParam (B j) m_j
      let l1 := p.1 + p.2.1 + p.2.2
      let wj := p.2.1 + (lam : ℤ_[7]) * p.2.2
      have hl1_eq : u_unit.1 * l1 = 1 := by
        dsimp only [l1, p]; rw [mul_add, mul_add, ← hxu, ← hyu, ← hzu]; dsimp only [xz]; ring
      have hw_eq : u_unit.1 * wj = α j := by
        dsimp only [wj, p]
        rw [mul_add, ← hyu, show u_unit.1 * ((lam : ℤ_[7]) * (diskParam (B j) m_j).2.2) =
          (lam : ℤ_[7]) * (u_unit.1 * (diskParam (B j) m_j).2.2) by ring, ← hzu]
        dsimp only [uz]; ring
      have hα0 : (α j) ^ 3 + Pw 2 * (α j) ^ 2 + Pw 1 * (α j) + Pw 0 = 0 := by
        simpa [polyP, map_add, map_mul, map_pow] using hα_root j
      have hmul3 : u_unit.1 ^ 3 * (wj ^ 3 + Pw 2 * wj ^ 2 * l1 + Pw 1 * wj * l1 ^ 2 + Pw 0 * l1 ^ 3) = 0 := by
        have hstep : u_unit.1 ^ 3 * (wj ^ 3 + Pw 2 * wj ^ 2 * l1 + Pw 1 * wj * l1 ^ 2 + Pw 0 * l1 ^ 3) =
            (u_unit.1 * wj) ^ 3 + Pw 2 * (u_unit.1 * wj) ^ 2 * (u_unit.1 * l1) +
            Pw 1 * (u_unit.1 * wj) * (u_unit.1 * l1) ^ 2 + Pw 0 * (u_unit.1 * l1) ^ 3 := by ring
        rw [hstep, hw_eq, hl1_eq]; linear_combination hα0
      exact (mul_eq_zero.mp hmul3).resolve_left (pow_ne_zero 3 u_unit.ne_zero)
  choose mB hmB_pt hmB_eq using hQ_ex
  refine ⟨mB, ?_, hmB_eq⟩
  apply Stage2.mapDiv_injective φQ
  rw [hR_eq, map_sum]
  rw [← Equiv.sum_comp σ (fun i => Finsupp.single (Stage2.ptPlace (R i)) (1 : ℤ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Stage2.mapDiv_ptPlace, hmB_pt j]

/-! ## Section 4: Universal Certificate-Assembly Drivers (`subD0Q7`, Moving Cubics, Mod-49/343 `log7`) -/

/-- Degree-0 normalization `E - d • D0_altQ7` of a degree-`d` divisor `E` over `ℚ_[7]`. -/
noncomputable def subD0Q7 (d : ℕ) (E : Stage2.Div ℚ_[7]) (hE : Stage2.degDiv E = d) : Stage2.Div0 ℚ_[7] :=
  ⟨E - (d : ℤ) • D0_altQ7, by
    change Stage2.degDiv _ = 0
    rw [map_sub, map_zsmul, hE, degDiv_D0_altQ7, zsmul_eq_mul, mul_one]; simp⟩

private lemma diskParam_L1_Q7_ne (Q : Disk11) (m : ℤ_[7]) :
    ((diskParam Q m).1 : ℚ_[7]) + (diskParam Q m).2.1 + (diskParam Q m).2.2 ≠ 0 := by
  intro h0
  have hZ : (diskParam Q m).1 + (diskParam Q m).2.1 + (diskParam Q m).2.2 = 0 :=
    PadicInt.coe_eq_zero.mp (by simpa [PadicInt.coe_add] using h0)
  have h7 := congrArg PadicInt.toZMod hZ
  have hrx : PadicInt.toZMod (diskParam Q m).1 = (diskMod7Coords Q).1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).xPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.1,
      (toZMod_diskSpec_coords Q).1]
  have hry : PadicInt.toZMod (diskParam Q m).2.1 = (diskMod7Coords Q).2.1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).yPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.1,
      (toZMod_diskSpec_coords Q).2.1]
  have hrz : PadicInt.toZMod (diskParam Q m).2.2 = (diskMod7Coords Q).2.2 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.2,
      (toZMod_diskSpec_coords Q).2.2]
  simp only [map_add, map_zero, hrx, hry, hrz] at h7
  cases Q <;> exact absurd h7 (by decide)

lemma Eclean1Q7_eq (Q : Disk11) (m : ℤ_[7]) (T2_div : Stage2.Div ℚ_[7]) (hT2 : Stage2.degDiv T2_div = 3) :
    Eclean1Q7 Q m T2_div hT2 =
      (3 : ℤ) • subD0Q7 3 T2_div hT2 - subD0Q7 2 (tanResDivQ7 Q m) (degDiv_tanResDivQ7 Q m) +
      (3 : ℤ) • baseAltQ7 .P1 + (3 : ℤ) • baseAltQ7 .P4 := by
  apply Subtype.ext
  change (3 : ℤ) • T2_div - tanResDivQ7 Q m +
      (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 - (13 : ℤ) • D0_altQ7 =
    (3 : ℤ) • (T2_div - (3 : ℤ) • D0_altQ7) - (tanResDivQ7 Q m - (2 : ℤ) • D0_altQ7) +
    (3 : ℤ) • (Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 - D0_altQ7) +
    (3 : ℤ) • (Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 - D0_altQ7)
  ext pl; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

lemma Eclean2Q7_eq (T2_div T3_div : Stage2.Div ℚ_[7]) (hT2 : Stage2.degDiv T2_div = 3) (hT3 : Stage2.degDiv T3_div = 4) :
    Eclean2Q7 T2_div T3_div hT2 hT3 =
      subD0Q7 4 T3_div hT3 - subD0Q7 3 T2_div hT2 -
      baseAltQ7 .P1 + (2 : ℤ) • baseAltQ7 .P2 - (2 : ℤ) • baseAltQ7 .P4 := by
  apply Subtype.ext
  change T3_div - T2_div -
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 -
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 =
    (T3_div - (4 : ℤ) • D0_altQ7) - (T2_div - (3 : ℤ) • D0_altQ7) -
    (Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 - D0_altQ7) +
    (2 : ℤ) • (Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 - D0_altQ7) -
    (2 : ℤ) • (Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 - D0_altQ7)
  ext pl; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

lemma divHom_L1_eq_sub_baseOffset :
    Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne = (4 : ℤ) • D0_altQ7 - baseOffsetQ7.1 := by
  ext pl; change _ = (4 : ℤ) • (Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne - RLineF ℚ_[7] 0) pl -
    ((3 : ℤ) • (Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne - RLineF ℚ_[7] 0) - RLineF ℚ_[7] 0) pl
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

lemma RLineF_zero_eq : RLineF ℚ_[7] 0 = (3 : ℤ) • D0_altQ7 - baseOffsetQ7.1 := by
  ext pl; change _ = (3 : ℤ) • D0_altQ7 pl - ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0) pl
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

lemma RLineF_succ_eq (k : Fin 3) : RLineF ℚ_[7] k.succ = (3 : ℤ) • D0_altQ7 - baseOffsetQ7.1 - (WBasisQ7 k).1 := by
  ext pl
  have hW : (WBasisQ7 k).1 = RLineF ℚ_[7] 0 - RLineF ℚ_[7] k.succ := rfl
  rw [hW, RLineF_zero_eq]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

lemma single_ptPlace_eq_baseAlt_add_tiny (B : Disk11) (mB : ℤ_[7]) :
    Finsupp.single (Stage2.ptPlace (diskParamPt B mB)) (1 : ℤ) =
      (baseAltQ7 B).1 + tinyDiv [(B, mB, 0)] + D0_altQ7 := by
  ext pl
  simp only [baseAltQ7, tinyDiv, Finsupp.add_apply, Finsupp.sub_apply, add_zero]
  ring

/-- Helper: finite-sum additivity of `h7LocQ7 D (∑ i ∈ s, f i)` with joint disjointness. -/
lemma h7LocQ7_sum_right {ι : Type*} {s : Finset ι} (D : Stage2.Div0 ℚ_[7]) (f : ι → Stage2.Div0 ℚ_[7])
    (hdisj : ∀ i ∈ s, Disjoint D.1.support (f i).1.support) :
    Disjoint D.1.support (∑ i ∈ s, f i).1.support ∧
    h7LocQ7 D (∑ i ∈ s, f i) = ∑ i ∈ s, h7LocQ7 D (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    rw [Finset.sum_empty, Finset.sum_empty, h7LocQ7_symm, h7LocQ7_zero_left]
  | insert a s ha ih =>
    have hda := hdisj a (Finset.mem_insert_self a s)
    have hds := ih (fun i hi => hdisj i (Finset.mem_insert_of_mem hi))
    have hd_all : Disjoint D.1.support (f a + ∑ i ∈ s, f i).1.support :=
      Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hda, hds.1⟩)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hd_all, by rw [h7LocQ7_add_right hda hds.1, hds.2]⟩

/-- Helper: list-sum additivity of `h7LocQ7 D L.sum` with joint disjointness. -/
lemma h7LocQ7_list_sum_right (D : Stage2.Div0 ℚ_[7]) (L : List (Stage2.Div0 ℚ_[7]))
    (hdisj : ∀ x ∈ L, Disjoint D.1.support x.1.support) :
    Disjoint D.1.support L.sum.1.support ∧
    h7LocQ7 D L.sum = (L.map (h7LocQ7 D)).sum := by
  induction L with
  | nil => exact ⟨by simp, by rw [List.sum_nil, List.map_nil, List.sum_nil, h7LocQ7_symm, h7LocQ7_zero_left]⟩
  | cons a t ih =>
    have hda := hdisj a List.mem_cons_self
    have hdt := ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    have hd_all : Disjoint D.1.support (a + t.sum).1.support :=
      Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hda, hdt.1⟩)
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact ⟨hd_all, by rw [h7LocQ7_add_right hda hdt.1, hdt.2]⟩

/-- Direct 3-split `h7LocQ7` formula for `T2_div = ∑ i : Fin 3, [B i (mB i)]` (`T2(V0)`, `T2(P4)`). -/
theorem h7LocQ7_ptDiv0_direct_T2_split (Q : Disk11) (m : ℤ_[7])
    (T2_div : Stage2.Div ℚ_[7]) (hT2 : Stage2.degDiv T2_div = 3)
    (B : Fin 3 → Disk11) (mB : Fin 3 → ℤ_[7])
    (hsplit : T2_div = ∑ i : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B i) (mB i))) 1)
    (hBQ : ∀ i : Fin 3, B i ≠ Q) (hB0 : ∀ i : Fin 3, B i ≠ .P0) :
    Disjoint (ptDiv0Q7 Q m).1.support (subD0Q7 3 T2_div hT2).1.support ∧
    h7LocQ7 (ptDiv0Q7 Q m) (subD0Q7 3 T2_div hT2) =
      ∑ i : Fin 3, (h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 (B i)) +
        h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B i, mB i, 0)], degDiv_tinyDiv _⟩) := by
  have hsub_eq : subD0Q7 3 T2_div hT2 =
      ∑ i : Fin 3, (baseAltQ7 (B i) + ⟨tinyDiv [(B i, mB i, 0)], degDiv_tinyDiv _⟩) := by
    apply Subtype.ext
    change T2_div - (3 : ℤ) • D0_altQ7 = ∑ i : Fin 3, ((baseAltQ7 (B i)).1 + tinyDiv [(B i, mB i, 0)])
    rw [hsplit]; simp_rw [single_ptPlace_eq_baseAlt_add_tiny]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext pl; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [hsub_eq]
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Disjoint (ptDiv0Q7 Q m).1.support (baseAltQ7 (B i) + ⟨tinyDiv [(B i, mB i, 0)], degDiv_tinyDiv _⟩).1.support :=
    fun i _ => Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr
      ⟨disjoint_ptDiv0Q7_baseAltQ7 Q (B i) (hBQ i).symm (hB0 i) m,
       disjoint_ptDiv0Q7_tinyDiv1 Q (B i) (hBQ i) (hB0 i) m (mB i)⟩)
  rcases h7LocQ7_sum_right (ptDiv0Q7 Q m) _ hdisj with ⟨hd, hval⟩
  refine ⟨hd, hval.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  exact h7LocQ7_add_right (disjoint_ptDiv0Q7_baseAltQ7 Q (B i) (hBQ i).symm (hB0 i) m)
    (disjoint_ptDiv0Q7_tinyDiv1 Q (B i) (hBQ i) (hB0 i) m (mB i))

/-- Direct 2-split `h7LocQ7` formula for `tanResDivQ7 Q m = [S1(m1)] + [S2(m2)]` (`tan(V0)`, `tan(V2)`, `tan(P2)`). -/
theorem h7LocQ7_ptDiv0_direct_tanRes_split (Q S1 S2 : Disk11) (m m1 m2 : ℤ_[7])
    (hsplit : tanResDivQ7 Q m =
      Finsupp.single (Stage2.ptPlace (diskParamPt S1 m1)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt S2 m2)) 1)
    (h1Q : S1 ≠ Q) (h10 : S1 ≠ .P0) (h2Q : S2 ≠ Q) (h20 : S2 ≠ .P0) :
    Disjoint (ptDiv0Q7 Q m).1.support (subD0Q7 2 (tanResDivQ7 Q m) (degDiv_tanResDivQ7 Q m)).1.support ∧
    h7LocQ7 (ptDiv0Q7 Q m) (subD0Q7 2 (tanResDivQ7 Q m) (degDiv_tanResDivQ7 Q m)) =
      h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 S1) +
      h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(S1, m1, 0)], degDiv_tinyDiv _⟩ +
      h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 S2) +
      h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(S2, m2, 0)], degDiv_tinyDiv _⟩ := by
  let t1 : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(S1, m1, 0)], degDiv_tinyDiv _⟩
  let t2 : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(S2, m2, 0)], degDiv_tinyDiv _⟩
  have hsub_eq : subD0Q7 2 (tanResDivQ7 Q m) (degDiv_tanResDivQ7 Q m) =
      baseAltQ7 S1 + t1 + baseAltQ7 S2 + t2 := by
    apply Subtype.ext
    change tanResDivQ7 Q m - (2 : ℤ) • D0_altQ7 = (baseAltQ7 S1).1 + t1.1 + (baseAltQ7 S2).1 + t2.1
    rw [hsplit, single_ptPlace_eq_baseAlt_add_tiny S1 m1, single_ptPlace_eq_baseAlt_add_tiny S2 m2]
    ext pl; simp only [t1, t2, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  rw [hsub_eq]
  have hd1 := disjoint_ptDiv0Q7_baseAltQ7 Q S1 h1Q.symm h10 m
  have hdt1 := disjoint_ptDiv0Q7_tinyDiv1 Q S1 h1Q h10 m m1
  have hd2 := disjoint_ptDiv0Q7_baseAltQ7 Q S2 h2Q.symm h20 m
  have hdt2 := disjoint_ptDiv0Q7_tinyDiv1 Q S2 h2Q h20 m m2
  have hd1a : Disjoint (ptDiv0Q7 Q m).1.support (baseAltQ7 S1 + t1).1.support :=
    Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd1, hdt1⟩)
  have hd1b : Disjoint (ptDiv0Q7 Q m).1.support (baseAltQ7 S1 + t1 + baseAltQ7 S2).1.support :=
    Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd1a, hd2⟩)
  have hd_all : Disjoint (ptDiv0Q7 Q m).1.support (baseAltQ7 S1 + t1 + baseAltQ7 S2 + t2).1.support :=
    Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd1b, hdt2⟩)
  refine ⟨hd_all, ?_⟩
  rw [h7LocQ7_add_right hd1b hdt2, h7LocQ7_add_right hd1a hd2, h7LocQ7_add_right hd1 hdt1]

/-- Direct 3-split `T2` with one point `[Q(m3)]` moved via secant line `L` (`V1` case):
`T2_div = [B0(m0)] + [B1(m1)] + [Q(m3)]`, `divHom 1 L = [Q(m3)] + [A(0)] + [S1(r1)] + [S2(r2)]`. -/
theorem h7LocQ7_ptDiv0_direct_T2_with_secant (Q B0 B1 A S1 S2 : Disk11) (m m0 m1 m3 r1 r2 : ℤ_[7])
    (T2_div : Stage2.Div ℚ_[7]) (hT2 : Stage2.degDiv T2_div = 3)
    (hsplit : T2_div =
      Finsupp.single (Stage2.ptPlace (diskParamPt B0 m0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt B1 m1)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt Q m3)) 1)
    (L : Stage2.V 1 ℚ_[7]) (hL : L ≠ 0)
    (hL_div : Stage2.divHom 1 L hL =
      Finsupp.single (Stage2.ptPlace (diskParamPt Q m3)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt A 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt S1 r1)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt S2 r2)) 1)
    (hB0Q : B0 ≠ Q) (hB00 : B0 ≠ .P0) (hB1Q : B1 ≠ Q) (hB10 : B1 ≠ .P0)
    (hAQ : A ≠ Q) (hA0 : A ≠ .P0) (hS1Q : S1 ≠ Q) (hS10 : S1 ≠ .P0)
    (hS2Q : S2 ≠ Q) (hS20 : S2 ≠ .P0)
    (hLQ : Stage2.evalV 1 L (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0)
    (hLP0 : Stage2.evalV 1 L 1 0 0 ≠ 0) :
    let p := diskParam Q m
    Disjoint (ptDiv0Q7 Q m).1.support (subD0Q7 3 T2_div hT2).1.support ∧
    h7LocQ7 (ptDiv0Q7 Q m) (subD0Q7 3 T2_div hT2) =
      log7 ((Stage2.evalV 1 L p.1 p.2.1 p.2.2 / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2)) /
            Stage2.evalV 1 L 1 0 0) -
      h7LocQ7 (ptDiv0Q7 Q m) baseOffsetQ7 +
      h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 B0) +
      h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B0, m0, 0)], degDiv_tinyDiv _⟩ +
      h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 B1) +
      h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B1, m1, 0)], degDiv_tinyDiv _⟩ -
      h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 A) -
      h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 S1) -
      h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(S1, r1, 0)], degDiv_tinyDiv _⟩ -
      h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 S2) -
      h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(S2, r2, 0)], degDiv_tinyDiv _⟩ := by
  intro p
  let u := Stage2.toFuncFieldUnit 1 L hL / Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne
  let tB0 : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(B0, m0, 0)], degDiv_tinyDiv _⟩
  let tB1 : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(B1, m1, 0)], degDiv_tinyDiv _⟩
  let tS1 : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(S1, r1, 0)], degDiv_tinyDiv _⟩
  let tS2 : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(S2, r2, 0)], degDiv_tinyDiv _⟩
  have hsub_eq : subD0Q7 3 T2_div hT2 =
      Stage2.divFunc u - baseOffsetQ7 + baseAltQ7 B0 + tB0 + baseAltQ7 B1 + tB1 -
      baseAltQ7 A - baseAltQ7 S1 - tS1 - baseAltQ7 S2 - tS2 := by
    apply Subtype.ext
    have hdiv_u : (Stage2.divFunc u).1 = Stage2.divHom 1 L hL - Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne :=
      Stage2.divHomRatio_val 1 L (L1_V1_b ℚ_[7]) hL L1_V1_Q7_ne
    change T2_div - (3 : ℤ) • D0_altQ7 =
      (Stage2.divFunc u).1 - baseOffsetQ7.1 + (baseAltQ7 B0).1 + tB0.1 + (baseAltQ7 B1).1 + tB1.1 -
      (baseAltQ7 A).1 - (baseAltQ7 S1).1 - tS1.1 - (baseAltQ7 S2).1 - tS2.1
    rw [hsplit, hdiv_u, hL_div, divHom_L1_eq_sub_baseOffset,
      single_ptPlace_eq_baseAlt_add_tiny B0 m0, single_ptPlace_eq_baseAlt_add_tiny B1 m1,
      single_ptPlace_eq_baseAlt_add_tiny S1 r1, single_ptPlace_eq_baseAlt_add_tiny S2 r2]
    have hA_eq : Finsupp.single (Stage2.ptPlace (diskParamPt A 0)) (1 : ℤ) = (baseAltQ7 A).1 + D0_altQ7 := by
      ext pl; simp [baseAltQ7]
    rw [hA_eq]
    ext pl; simp only [tB0, tB1, tS1, tS2, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  have hL1p : Stage2.evalV 1 (L1_V1_b ℚ_[7]) (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) =
      (p.1 : ℚ_[7]) + p.2.1 + p.2.2 := by
    rw [show L1_V1_b ℚ_[7] = Stage2.linFormV1 (1 : ℚ_[7]) 1 1 by rfl,
      Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskParam_coe_qfPoly Q m)]; ring
  have hL1p_ne : Stage2.evalV 1 (L1_V1_b ℚ_[7]) (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) ≠ 0 := by
    rw [hL1p]; exact diskParam_L1_Q7_ne Q m
  have hL10 : Stage2.evalV 1 (L1_V1_b ℚ_[7]) (1 : ℚ_[7]) 0 0 = 1 := by
    rw [show L1_V1_b ℚ_[7] = Stage2.linFormV1 (1 : ℚ_[7]) 1 1 by rfl,
      Stage2.evalV_linFormV1 _ _ _ 1 0 0 (by unfold qfPoly; ring)]; ring
  rcases h7LocQ7_ptDiv0_divHomRatio_unit Q m L (L1_V1_b ℚ_[7]) hL L1_V1_Q7_ne hLQ hL1p_ne hLP0
    (by rw [hL10]; exact one_ne_zero) with ⟨hdu, hvu⟩
  rw [hL1p, hL10, div_one] at hvu
  have hdu' : Disjoint (ptDiv0Q7 Q m).1.support (Stage2.divFunc u).1.support := hdu.symm
  have hd_off := disjoint_ptDiv0Q7_baseOffsetQ7 Q m
  have hd_B0 := disjoint_ptDiv0Q7_baseAltQ7 Q B0 hB0Q.symm hB00 m
  have hd_tB0 := disjoint_ptDiv0Q7_tinyDiv1 Q B0 hB0Q hB00 m m0
  have hd_B1 := disjoint_ptDiv0Q7_baseAltQ7 Q B1 hB1Q.symm hB10 m
  have hd_tB1 := disjoint_ptDiv0Q7_tinyDiv1 Q B1 hB1Q hB10 m m1
  have hd_A := disjoint_ptDiv0Q7_baseAltQ7 Q A hAQ.symm hA0 m
  have hd_S1 := disjoint_ptDiv0Q7_baseAltQ7 Q S1 hS1Q.symm hS10 m
  have hd_tS1 := disjoint_ptDiv0Q7_tinyDiv1 Q S1 hS1Q hS10 m r1
  have hd_S2 := disjoint_ptDiv0Q7_baseAltQ7 Q S2 hS2Q.symm hS20 m
  have hd_tS2 := disjoint_ptDiv0Q7_tinyDiv1 Q S2 hS2Q hS20 m r2
  have d1 := Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨hdu', hd_off⟩)
  have d2 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨d1, hd_B0⟩)
  have d3 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨d2, hd_tB0⟩)
  have d4 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨d3, hd_B1⟩)
  have d5 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨d4, hd_tB1⟩)
  have d6 := Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨d5, hd_A⟩)
  have d7 := Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨d6, hd_S1⟩)
  have d8 := Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨d7, hd_tS1⟩)
  have d9 := Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨d8, hd_S2⟩)
  have d10 := Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨d9, hd_tS2⟩)
  rw [hsub_eq]; refine ⟨d10, ?_⟩
  rw [h7LocQ7_sub_right d9 hd_tS2, h7LocQ7_sub_right d8 hd_S2, h7LocQ7_sub_right d7 hd_tS1,
    h7LocQ7_sub_right d6 hd_S1, h7LocQ7_sub_right d5 hd_A, h7LocQ7_add_right d4 hd_tB1,
    h7LocQ7_add_right d3 hd_B1, h7LocQ7_add_right d2 hd_tB0, h7LocQ7_add_right d1 hd_B0,
    h7LocQ7_sub_right hdu' hd_off, hvu]

/-- The cubic `L_1^3 = (X + Y + Z)^3` in `V 3 ℚ_[7]`. -/
noncomputable def L1CubeQ7 : Stage2.V 3 ℚ_[7] :=
  Stage2.mulV 1 2 (L1_V1_b ℚ_[7]) (Stage2.mulV 1 1 (L1_V1_b ℚ_[7]) (L1_V1_b ℚ_[7]))

lemma L1CubeQ7_ne_zero : L1CubeQ7 ≠ 0 :=
  Stage2.mulV_ne_zero L1_V1_Q7_ne (Stage2.mulV_ne_zero L1_V1_Q7_ne L1_V1_Q7_ne)

lemma divHom_L1CubeQ7 :
    Stage2.divHom 3 L1CubeQ7 L1CubeQ7_ne_zero = (12 : ℤ) • D0_altQ7 - (3 : ℤ) • baseOffsetQ7.1 := by
  have h2 := Stage2.mulV_ne_zero L1_V1_Q7_ne L1_V1_Q7_ne
  have h3 := Stage2.mulV_ne_zero L1_V1_Q7_ne h2
  rw [divHom_congr_F (show L1CubeQ7 = Stage2.mulV 1 2 (L1_V1_b ℚ_[7])
      (Stage2.mulV 1 1 (L1_V1_b ℚ_[7]) (L1_V1_b ℚ_[7])) by rfl) L1CubeQ7_ne_zero h3,
    Stage2.divHom_mulV 1 2 (L1_V1_b ℚ_[7]) _ L1_V1_Q7_ne h2,
    Stage2.divHom_mulV 1 1 (L1_V1_b ℚ_[7]) (L1_V1_b ℚ_[7]) L1_V1_Q7_ne L1_V1_Q7_ne,
    divHom_L1_eq_sub_baseOffset]
  ext pl; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

lemma evalV_L1CubeQ7 {x y z : ℚ_[7]} (hQ : qfPoly x y z = 0) :
    Stage2.evalV 3 L1CubeQ7 x y z = (x + y + z) ^ 3 := by
  unfold L1CubeQ7
  rw [Stage2.evalV_mulV 1 2 _ _ _ _ _ hQ, Stage2.evalV_mulV 1 1 _ _ _ _ _ hQ,
    show L1_V1_b ℚ_[7] = Stage2.linFormV1 (1 : ℚ_[7]) 1 1 by rfl,
    Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ]; ring

/-- Helper mapping a golden-line index `l : Fin 4` to its `WBasisQ7` correction (`0` for `l = 0`, `WBasisQ7 k` for `l = k.succ`). -/
noncomputable def rlineWDiv (l : Fin 4) : Stage2.Div0 ℚ_[7] :=
  match l with
  | ⟨0, _⟩ => 0
  | ⟨k + 1, hk⟩ => WBasisQ7 ⟨k, by omega⟩

lemma RLineF_eq_rlineWDiv (l : Fin 4) :
    RLineF ℚ_[7] l = (3 : ℤ) • D0_altQ7 - baseOffsetQ7.1 - (rlineWDiv l).1 := by
  fin_cases l
  · simpa [rlineWDiv] using RLineF_zero_eq
  · exact RLineF_succ_eq 0
  · exact RLineF_succ_eq 1
  · exact RLineF_succ_eq 2

lemma disjoint_ptDiv0Q7_rlineWDiv (Q : Disk11) (m : ℤ_[7]) (l : Fin 4) :
    Disjoint (ptDiv0Q7 Q m).1.support (rlineWDiv l).1.support := by
  fin_cases l
  · simp [rlineWDiv]
  · exact disjoint_ptDiv0Q7_WBasisQ7 Q m 0
  · exact disjoint_ptDiv0Q7_WBasisQ7 Q m 1
  · exact disjoint_ptDiv0Q7_WBasisQ7 Q m 2

private lemma rlines_sum_eq (rlines : List (Fin 4)) :
    (rlines.map (RLineF ℚ_[7])).sum =
      ((3 : ℤ) * rlines.length) • D0_altQ7 - (rlines.length : ℤ) • baseOffsetQ7.1 -
      (rlines.map rlineWDiv).sum.1 := by
  induction rlines with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hDW : ((rlineWDiv a + (t.map rlineWDiv).sum) : Stage2.Div0 ℚ_[7]).1 =
        (rlineWDiv a).1 + (t.map rlineWDiv).sum.1 := rfl
    rw [hDW, RLineF_eq_rlineWDiv a, ih]
    ext pl; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

private lemma fix_sum_eq (fix : List (Disk11 × ℤ)) :
    (fix.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum =
      (fix.map (fun bk => bk.2 • baseAltQ7 bk.1)).sum.1 + (fix.map Prod.snd).sum • D0_altQ7 := by
  induction fix with
  | nil => simp
  | cons bk t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hDf : ((bk.2 • baseAltQ7 bk.1 + (t.map (fun x => x.2 • baseAltQ7 x.1)).sum) : Stage2.Div0 ℚ_[7]).1 =
        bk.2 • (baseAltQ7 bk.1).1 + (t.map (fun x => x.2 • baseAltQ7 x.1)).sum.1 := rfl
    rw [hDf, ih]
    ext pl; simp only [baseAltQ7, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

private lemma div0_finset_sum_val {ι : Type*} (s : Finset ι) (f : ι → Stage2.Div0 ℚ_[7]) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).1 + ·) ih

/-- **Universal Moving-Cubic `h7LocQ7` Theorem** (works for EVERY moving cubic across all 11 disks!):
given `divHom 3 fQ hfQ = R_lines + R_fix + E + ∑ j : Fin 3, [B3 j (mB j)]`, evaluates
`h7LocQ7 (ptDiv0Q7 Q m) (subD0Q7 d E hE)` with the `log7` ratio kept exact in `ℤ_[7]`. -/
theorem h7LocQ7_ptDiv0_moving_cubic {d : ℕ} (Q : Disk11) (m : ℤ_[7])
    (E : Stage2.Div ℚ_[7]) (hE : Stage2.degDiv E = d)
    (fQ : Stage2.V 3 ℚ_[7]) (hfQ : fQ ≠ 0)
    (rlines : List (Fin 4)) (fix : List (Disk11 × ℤ))
    (B3 : Fin 3 → Disk11) (mB : Fin 3 → ℤ_[7])
    (hdeg_sum : (3 : ℤ) * rlines.length + (fix.map Prod.snd).sum + (d : ℤ) = 9)
    (hdiv : Stage2.divHom 3 fQ hfQ =
      (rlines.map (RLineF ℚ_[7])).sum +
      (fix.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum +
      E + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) 1)
    (hfix_Q : ∀ bk ∈ fix, bk.1 ≠ Q) (hfix_0 : ∀ bk ∈ fix, bk.1 ≠ .P0)
    (hB3_Q : ∀ j : Fin 3, B3 j ≠ Q) (hB3_0 : ∀ j : Fin 3, B3 j ≠ .P0)
    (hfQm : Stage2.evalV 3 fQ (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0)
    (hfP0 : Stage2.evalV 3 fQ 1 0 0 ≠ 0) :
    let p := diskParam Q m
    Disjoint (ptDiv0Q7 Q m).1.support (subD0Q7 d E hE).1.support ∧
    h7LocQ7 (ptDiv0Q7 Q m) (subD0Q7 d E hE) =
      log7 ((Stage2.evalV 3 fQ p.1 p.2.1 p.2.2 / (((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3)) /
            Stage2.evalV 3 fQ 1 0 0) +
      ((rlines.length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 Q m) baseOffsetQ7 +
      (rlines.map (fun l => h7LocQ7 (ptDiv0Q7 Q m) (rlineWDiv l))).sum -
      (fix.map (fun bk => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 bk.1))).sum -
      ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 (B3 j)) +
        h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B3 j, mB j, 0)], degDiv_tinyDiv _⟩) := by
  intro p
  let u := Stage2.toFuncFieldUnit 3 fQ hfQ / Stage2.toFuncFieldUnit 3 L1CubeQ7 L1CubeQ7_ne_zero
  let D_W : Stage2.Div0 ℚ_[7] := (rlines.map rlineWDiv).sum
  let D_fix : Stage2.Div0 ℚ_[7] := (fix.map (fun bk => bk.2 • baseAltQ7 bk.1)).sum
  let D_mov : Stage2.Div0 ℚ_[7] := ∑ j : Fin 3, (baseAltQ7 (B3 j) + ⟨tinyDiv [(B3 j, mB j, 0)], degDiv_tinyDiv _⟩)
  have hrl_sum := rlines_sum_eq rlines
  have hfix_sum := fix_sum_eq fix
  have hmov_sum : ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) (1 : ℤ) =
      D_mov.1 + (3 : ℤ) • D0_altQ7 := by
    simp_rw [single_ptPlace_eq_baseAlt_add_tiny]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hDm : D_mov.1 = ∑ j : Fin 3, ((baseAltQ7 (B3 j)).1 + tinyDiv [(B3 j, mB j, 0)]) :=
      div0_finset_sum_val Finset.univ _
    rw [hDm]; ext pl; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hsub_eq : subD0Q7 d E hE =
      Stage2.divFunc u + ((rlines.length : ℤ) - 3) • baseOffsetQ7 + D_W - D_fix - D_mov := by
    apply Subtype.ext
    have hdiv_u : (Stage2.divFunc u).1 = Stage2.divHom 3 fQ hfQ - Stage2.divHom 3 L1CubeQ7 L1CubeQ7_ne_zero :=
      Stage2.divHomRatio_val 3 fQ L1CubeQ7 hfQ L1CubeQ7_ne_zero
    change E - (d : ℤ) • D0_altQ7 =
      (Stage2.divFunc u).1 + ((rlines.length : ℤ) - 3) • baseOffsetQ7.1 + D_W.1 - D_fix.1 - D_mov.1
    rw [hdiv_u, hdiv, divHom_L1CubeQ7, hrl_sum, hfix_sum, hmov_sum]
    ext pl; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    linear_combination -hdeg_sum * D0_altQ7 pl
  have hL1p : Stage2.evalV 3 L1CubeQ7 (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) =
      ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3 := evalV_L1CubeQ7 (diskParam_coe_qfPoly Q m)
  have hL1p_ne : Stage2.evalV 3 L1CubeQ7 (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) ≠ 0 := by
    rw [hL1p]; exact pow_ne_zero 3 (diskParam_L1_Q7_ne Q m)
  have hL10 : Stage2.evalV 3 L1CubeQ7 (1 : ℚ_[7]) 0 0 = 1 := by
    rw [evalV_L1CubeQ7 (by unfold qfPoly; ring)]; norm_num
  rcases h7LocQ7_ptDiv0_divHomRatio_unit Q m fQ L1CubeQ7 hfQ L1CubeQ7_ne_zero hfQm hL1p_ne hfP0
    (by rw [hL10]; exact one_ne_zero) with ⟨hdu, hvu⟩
  rw [hL1p, hL10, div_one] at hvu
  have hdu' : Disjoint (ptDiv0Q7 Q m).1.support (Stage2.divFunc u).1.support := hdu.symm
  have hd_off : Disjoint (ptDiv0Q7 Q m).1.support (((rlines.length : ℤ) - 3) • baseOffsetQ7).1.support :=
    Disjoint.mono_right (support_zsmul_subset _ _) (disjoint_ptDiv0Q7_baseOffsetQ7 Q m)
  rcases h7LocQ7_list_sum_right (ptDiv0Q7 Q m) (rlines.map rlineWDiv) (by
    intro x hx; rcases List.mem_map.mp hx with ⟨l, _, rfl⟩; exact disjoint_ptDiv0Q7_rlineWDiv Q m l) with ⟨hd_W, hv_W⟩
  rcases h7LocQ7_list_sum_right (ptDiv0Q7 Q m) (fix.map (fun bk => bk.2 • baseAltQ7 bk.1)) (by
    intro x hx; rcases List.mem_map.mp hx with ⟨bk, hbk, rfl⟩
    exact Disjoint.mono_right (support_zsmul_subset _ _)
      (disjoint_ptDiv0Q7_baseAltQ7 Q bk.1 (hfix_Q bk hbk).symm (hfix_0 bk hbk) m)) with ⟨hd_fix, hv_fix⟩
  rcases h7LocQ7_sum_right (ptDiv0Q7 Q m)
    (fun j : Fin 3 => baseAltQ7 (B3 j) + ⟨tinyDiv [(B3 j, mB j, 0)], degDiv_tinyDiv _⟩) (fun j _ =>
      Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr
        ⟨disjoint_ptDiv0Q7_baseAltQ7 Q (B3 j) (hB3_Q j).symm (hB3_0 j) m,
         disjoint_ptDiv0Q7_tinyDiv1 Q (B3 j) (hB3_Q j) (hB3_0 j) m (mB j)⟩)) with ⟨hd_mov, hv_mov⟩
  have d1 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hdu', hd_off⟩)
  have d2 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨d1, hd_W⟩)
  have d3 := Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨d2, hd_fix⟩)
  have d4 := Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨d3, hd_mov⟩)
  rw [hsub_eq]; refine ⟨d4, ?_⟩
  rw [h7LocQ7_sub_right d3 hd_mov, h7LocQ7_sub_right d2 hd_fix, h7LocQ7_add_right d1 hd_W,
    h7LocQ7_add_right hdu' hd_off, hvu, h7LocQ7_zsmul_right _ (disjoint_ptDiv0Q7_baseOffsetQ7 Q m),
    hv_W, hv_fix, hv_mov, List.map_map, List.map_map]
  have hfix_map : (List.map (h7LocQ7 (ptDiv0Q7 Q m) ∘ fun bk : Disk11 × ℤ => bk.2 • baseAltQ7 bk.1) fix) =
      List.map (fun bk : Disk11 × ℤ => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 bk.1)) fix :=
    List.map_congr_left fun bk hbk =>
      h7LocQ7_zsmul_right bk.2 (disjoint_ptDiv0Q7_baseAltQ7 Q bk.1 (hfix_Q bk hbk).symm (hfix_0 bk hbk) m)
  have hmov_eq : (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 Q m)
        (baseAltQ7 (B3 j) + ⟨tinyDiv [(B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) =
      ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 (B3 j)) +
        h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B3 j, mB j, 0)], degDiv_tinyDiv _⟩) :=
    Finset.sum_congr rfl fun j _ =>
      h7LocQ7_add_right (disjoint_ptDiv0Q7_baseAltQ7 Q (B3 j) (hB3_Q j).symm (hB3_0 j) m)
        (disjoint_ptDiv0Q7_tinyDiv1 Q (B3 j) (hB3_Q j) (hB3_0 j) m (mB j))
  rw [hfix_map, hmov_eq]; push_cast; rfl

/-- **Moving Tangent Cubic `h7LocQ7` Theorem** (`V3`): combines `tanCubic_moving_v3` and
`normRes_tanLine_L1Sq_div_tanCubic_XY` so `qcHessPrim` AND `qfDx` cancel identically against `qcPsi1Q7`! -/
theorem h7LocQ7_ptDiv0_tanRes_tanCubic (Q : Disk11) (hXY : (diskSpec Q).chart = .chartXParamY) (m : ℤ_[7])
    (fTan3 : Stage2.V 3 ℤ_[7])
    (hf3 : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fTan3 ≠ 0)
    (fix : List (Disk11 × ℤ)) (B3 : Fin 3 → Disk11) (mB : Fin 3 → ℤ_[7])
    (hdeg_fix : (fix.map Prod.snd).sum = 7)
    (hdiv : Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fTan3) hf3 =
      (fix.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum +
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 +
      ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) 1)
    (hfix_Q : ∀ bk ∈ fix, bk.1 ≠ Q) (hfix_0 : ∀ bk ∈ fix, bk.1 ≠ .P0)
    (hB3_Q : ∀ j : Fin 3, B3 j ≠ Q) (hB3_0 : ∀ j : Fin 3, B3 j ≠ .P0)
    (hf0 : PowerSeries.coeff 0 (shiftPS m (evalV_PS 3 fTan3 Q)) = 0)
    (hf1 : PowerSeries.coeff 1 (shiftPS m (evalV_PS 3 fTan3 Q)) = 0)
    (hf2_ne : ((PowerSeries.coeff 2 (shiftPS m (evalV_PS 3 fTan3 Q)) : ℤ_[7]) : ℚ_[7]) ≠ 0)
    (hDz_ne : (qfDz (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0)
    (hHess_ne : (qcHessPrim (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0)
    (hDx_ne : ((qfDx (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0)
    (hfP0_ne : Stage2.evalV 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fTan3) 1 0 0 ≠ 0) :
    let p := diskParam Q m
    Disjoint (ptDiv0Q7 Q m).1.support (subD0Q7 2 (tanResDivQ7 Q m) (degDiv_tanResDivQ7 Q m)).1.support ∧
    h7LocQ7 (ptDiv0Q7 Q m) (subD0Q7 2 (tanResDivQ7 Q m) (degDiv_tanResDivQ7 Q m)) =
      log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) *
              ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 /
             (((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 *
              ((PowerSeries.coeff 2 (shiftPS m (evalV_PS 3 fTan3 Q)) : ℤ_[7]) : ℚ_[7]))) /
            (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) /
             Stage2.evalV 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fTan3) 1 0 0)) +
      (2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 Q m) baseOffsetQ7 +
      (fix.map (fun bk => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 bk.1))).sum +
      ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 (B3 j)) +
        h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B3 j, mB j, 0)], degDiv_tinyDiv _⟩) := by
  intro p
  let LtanQ := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (tanLineCoordsV1 p.1 p.2.1 p.2.2)
  let hLtan := tanLineCoordsV1_ne_zero Q m
  let L1SqQ := Stage2.mulV 1 1 (L1_V1_b ℚ_[7]) (L1_V1_b ℚ_[7])
  let hL1Sq := Stage2.mulV_ne_zero L1_V1_Q7_ne L1_V1_Q7_ne
  let fQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fTan3
  let u := Stage2.toFuncFieldUnit 3 (Stage2.mulV 1 2 LtanQ L1SqQ) (Stage2.mulV_ne_zero hLtan hL1Sq) /
           Stage2.toFuncFieldUnit 3 fQ hf3
  let D_fix : Stage2.Div0 ℚ_[7] := (fix.map (fun bk => bk.2 • baseAltQ7 bk.1)).sum
  let D_mov : Stage2.Div0 ℚ_[7] := ∑ j : Fin 3, (baseAltQ7 (B3 j) + ⟨tinyDiv [(B3 j, mB j, 0)], degDiv_tinyDiv _⟩)
  have hfix_sum := fix_sum_eq fix
  have hmov_sum : ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) (1 : ℤ) =
      D_mov.1 + (3 : ℤ) • D0_altQ7 := by
    simp_rw [single_ptPlace_eq_baseAlt_add_tiny]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hDm : D_mov.1 = ∑ j : Fin 3, ((baseAltQ7 (B3 j)).1 + tinyDiv [(B3 j, mB j, 0)]) :=
      div0_finset_sum_val Finset.univ _
    rw [hDm]; ext pl; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hsub_eq : subD0Q7 2 (tanResDivQ7 Q m) (degDiv_tanResDivQ7 Q m) =
      Stage2.divFunc u + (2 : ℤ) • baseOffsetQ7 + D_fix + D_mov := by
    apply Subtype.ext
    have hdiv_u : (Stage2.divFunc u).1 =
        Stage2.divHom 1 LtanQ hLtan + (2 : ℤ) • Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne -
        Stage2.divHom 3 fQ hf3 := by
      have h1 := Stage2.divHomRatio_val 3 (Stage2.mulV 1 2 LtanQ L1SqQ) fQ (Stage2.mulV_ne_zero hLtan hL1Sq) hf3
      change (Stage2.divFunc u).1 = _ at h1
      rw [h1, Stage2.divHom_mulV 1 2 LtanQ L1SqQ hLtan hL1Sq,
        Stage2.divHom_mulV 1 1 (L1_V1_b ℚ_[7]) (L1_V1_b ℚ_[7]) L1_V1_Q7_ne L1_V1_Q7_ne]
      ext pl; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    change tanResDivQ7 Q m - (2 : ℤ) • D0_altQ7 =
      (Stage2.divFunc u).1 + (2 : ℤ) • baseOffsetQ7.1 + D_fix.1 + D_mov.1
    rw [hdiv_u, hdiv, divHom_L1_eq_sub_baseOffset, hfix_sum, hmov_sum, hdeg_fix]
    change Stage2.divHom 1 LtanQ hLtan - (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 -
      (2 : ℤ) • D0_altQ7 = _
    ext pl; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  have hL1_ne : (((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7])) ≠ 0 := by
    simpa [map_add] using diskParam_L1_Q7_ne Q m
  rcases normRes_tanLine_L1Sq_div_tanCubic_XY Q hXY m fTan3 hLtan hf3 hf0 hf1 hf2_ne hDz_ne hHess_ne hL1_ne with
    ⟨hordQ, hnrQ⟩
  have hQ0 : qfPoly (1 : ℚ_[7]) 0 0 = 0 := by unfold qfPoly; ring
  have hne0 : (1 : ℚ_[7]) ≠ 0 ∨ (0 : ℚ_[7]) ≠ 0 ∨ (0 : ℚ_[7]) ≠ 0 := Or.inl one_ne_zero
  have hP0_eq : Stage2.Place.inf .P0 = Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0) := by
    rw [← Stage2.ptPlace_P0]; rfl
  have hnumP0 : Stage2.evalV 3 (Stage2.mulV 1 2 LtanQ L1SqQ) (1 : ℚ_[7]) 0 0 =
      ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    rw [Stage2.evalV_mulV 1 2 _ _ 1 0 0 hQ0, Stage2.evalV_mulV 1 1 _ _ 1 0 0 hQ0]
    have hL10 : Stage2.evalV 1 (L1_V1_b ℚ_[7]) (1 : ℚ_[7]) 0 0 = 1 := by
      rw [show L1_V1_b ℚ_[7] = Stage2.linFormV1 (1 : ℚ_[7]) 1 1 by rfl,
        Stage2.evalV_linFormV1 _ _ _ 1 0 0 hQ0]; ring
    have hLt0 : Stage2.evalV 1 LtanQ (1 : ℚ_[7]) 0 0 = ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      have h := congrArg (algebraMap ℤ_[7] ℚ_[7]) (evalV_tanLineCoordsV1_P0 p.1 p.2.1 p.2.2)
      rw [Stage2.mapV_evalV] at h; simpa [LtanQ] using h
    rw [hL10, hLt0]; ring
  have hord0 : Stage2.ordAt (Stage2.Place.inf .P0) u = 0 := by
    rw [hP0_eq]
    have hdiv_r := Stage2.divHomRatio_val 3 (Stage2.mulV 1 2 LtanQ L1SqQ) fQ (Stage2.mulV_ne_zero hLtan hL1Sq) hf3
    have hpl := congrFun (congrArg DFunLike.coe hdiv_r) (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0))
    change Stage2.ordAt _ u = _ at hpl
    have h0N : Stage2.divHom 3 _ (Stage2.mulV_ne_zero hLtan hL1Sq) (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 3 _ _ 1 0 0 hne0 hQ0).not.mpr (by rw [hnumP0]; exact hDx_ne)))
        (Stage2.divHom_nonneg 3 _ _ _)
    have h0D : Stage2.divHom 3 fQ hf3 (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 3 _ _ 1 0 0 hne0 hQ0).not.mpr hfP0_ne))
        (Stage2.divHom_nonneg 3 _ _ _)
    rw [hpl, Finsupp.sub_apply, h0N, h0D, sub_self]
  have hnr0 : Stage2.normRes (Stage2.Place.inf .P0) u.val =
      ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / Stage2.evalV 3 fQ 1 0 0 := by
    have hu_val : u.val = Stage2.toFuncField 3 (Stage2.mulV 1 2 LtanQ L1SqQ) / Stage2.toFuncField 3 fQ := by
      simp [u, Stage2.toFuncFieldUnit]
    rw [hu_val, hP0_eq, Stage2.normRes_ptPlace_divHomRatio _ _ hne0 hQ0 hfP0_ne, hnumP0]
  rcases h7LocQ7_ptDiv0_divFunc_of_normRes Q m u hordQ hord0 with ⟨hdu, hvu⟩
  rw [hnrQ, hnr0] at hvu
  have hdu' : Disjoint (ptDiv0Q7 Q m).1.support (Stage2.divFunc u).1.support := hdu.symm
  have hd_off : Disjoint (ptDiv0Q7 Q m).1.support ((2 : ℤ) • baseOffsetQ7).1.support :=
    Disjoint.mono_right (support_zsmul_subset _ _) (disjoint_ptDiv0Q7_baseOffsetQ7 Q m)
  rcases h7LocQ7_list_sum_right (ptDiv0Q7 Q m) (fix.map (fun bk => bk.2 • baseAltQ7 bk.1)) (by
    intro x hx; rcases List.mem_map.mp hx with ⟨bk, hbk, rfl⟩
    exact Disjoint.mono_right (support_zsmul_subset _ _)
      (disjoint_ptDiv0Q7_baseAltQ7 Q bk.1 (hfix_Q bk hbk).symm (hfix_0 bk hbk) m)) with ⟨hd_fix, hv_fix⟩
  rcases h7LocQ7_sum_right (ptDiv0Q7 Q m)
    (fun j : Fin 3 => baseAltQ7 (B3 j) + ⟨tinyDiv [(B3 j, mB j, 0)], degDiv_tinyDiv _⟩) (fun j _ =>
      Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr
        ⟨disjoint_ptDiv0Q7_baseAltQ7 Q (B3 j) (hB3_Q j).symm (hB3_0 j) m,
         disjoint_ptDiv0Q7_tinyDiv1 Q (B3 j) (hB3_Q j) (hB3_0 j) m (mB j)⟩)) with ⟨hd_mov, hv_mov⟩
  have d1 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hdu', hd_off⟩)
  have d2 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨d1, hd_fix⟩)
  have d3 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨d2, hd_mov⟩)
  rw [hsub_eq]; refine ⟨d3, ?_⟩
  rw [h7LocQ7_add_right d2 hd_mov, h7LocQ7_add_right d1 hd_fix, h7LocQ7_add_right hdu' hd_off,
    hvu, h7LocQ7_zsmul_right 2 (disjoint_ptDiv0Q7_baseOffsetQ7 Q m), hv_fix, hv_mov, List.map_map]
  have hfix_map : (List.map (h7LocQ7 (ptDiv0Q7 Q m) ∘ fun bk : Disk11 × ℤ => bk.2 • baseAltQ7 bk.1) fix) =
      List.map (fun bk : Disk11 × ℤ => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 bk.1)) fix :=
    List.map_congr_left fun bk hbk =>
      h7LocQ7_zsmul_right bk.2 (disjoint_ptDiv0Q7_baseAltQ7 Q bk.1 (hfix_Q bk hbk).symm (hfix_0 bk hbk) m)
  have hmov_eq : (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 Q m)
        (baseAltQ7 (B3 j) + ⟨tinyDiv [(B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) =
      ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 (B3 j)) +
        h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B3 j, mB j, 0)], degDiv_tinyDiv _⟩) :=
    Finset.sum_congr rfl fun j _ =>
      h7LocQ7_add_right (disjoint_ptDiv0Q7_baseAltQ7 Q (B3 j) (hB3_Q j).symm (hB3_0 j) m)
        (disjoint_ptDiv0Q7_tinyDiv1 Q (B3 j) (hB3_Q j) (hB3_0 j) m (mB j))
  rw [hfix_map, hmov_eq]; push_cast; rfl

/-! ### Power-Series, Golden-Line, Syzygy, and Mod-49/343 `log7` Helpers -/

/-- Exact order-`≥ 2` vanishing of the tangent line at `diskParamPt Q m`. -/
lemma tanLine_two_le_divHom (Q : Disk11) (m : ℤ_[7]) :
    (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 ≤
      Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
        (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2))
        (tanLineCoordsV1_ne_zero Q m) := by
  have ht := tanLine_coeffs_disk Q m
  exact pt_smul_le_divHom_of_ps_van 1 2 Q m _ (tanLineCoordsV1_ne_zero Q m) fun j hj => by
    match j with
    | 0 => exact ht.1
    | 1 => exact ht.2.1
    | n + 2 => omega

/-- Power series representing `m ↦ PowerSeries.coeff 2 (shiftPS m h)`! -/
noncomputable def coeff2ShiftPS (h : PowerSeries ℤ_[7]) : PowerSeries ℤ_[7] :=
  PowerSeries.mk fun r => ((Nat.choose (r + 2) 2 : ℕ) : ℤ_[7]) * PowerSeries.coeff (r + 2) h

lemma coeff_two_shiftPS_eq_evalPS (h : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    PowerSeries.coeff 2 (shiftPS m h) = evalPS (7 * m) (dvd_mul_right 7 m) (coeff2ShiftPS h) := by
  rw [coeff_shiftPS]
  change _ = ∑' r : ℕ, PowerSeries.coeff r (coeff2ShiftPS h) * (7 * m) ^ r
  refine tsum_congr fun r => ?_
  rw [coeff2ShiftPS, PowerSeries.coeff_mk, show 2 + r = r + 2 by omega]

lemma toModSer5_coeff2ShiftPS (h : PowerSeries ℤ_[7]) (h9 : ModSerN 9) (hh9 : toModSerN 9 h = h9) :
    toModSer5 (coeff2ShiftPS h) =
      ⟨h9.coeff 2, 3 * h9.coeff 3, 6 * h9.coeff 4, 10 * h9.coeff 5, 15 * h9.coeff 6⟩ := by
  have hc : ∀ (r : ℕ) (hr : r < 5), PadicInt.toZModPow 5 (PowerSeries.coeff r (coeff2ShiftPS h)) =
      ((Nat.choose (r + 2) 2 : ℕ) : ZMod (7 ^ 5)) * h9.coeff ⟨r + 2, by omega⟩ := fun r hr => by
    rw [coeff2ShiftPS, PowerSeries.coeff_mk, map_mul, map_natCast, ← hh9]; rfl
  apply ModSer5.ext
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 0 (coeff2ShiftPS h)) = _; rw [hc 0 (by omega)]; norm_num [Nat.choose]
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 1 (coeff2ShiftPS h)) = _; rw [hc 1 (by omega)]; norm_num [Nat.choose]
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 2 (coeff2ShiftPS h)) = _; rw [hc 2 (by omega)]; norm_num [Nat.choose]
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 3 (coeff2ShiftPS h)) = _; rw [hc 3 (by omega)]; norm_num [Nat.choose]
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 4 (coeff2ShiftPS h)) = _; rw [hc 4 (by omega)]; norm_num [Nat.choose]

/-- Explicit cubic `F_Pw(T) ∈ V 3 (PowerSeries ℤ_[7])` for `T₂` direct 3-point splittings. -/
noncomputable def fPwCubicPS (Q : Disk11) (lam : ℤ) : Stage2.V 3 (PowerSeries ℤ_[7]) :=
  let W : Stage2.V 1 (PowerSeries ℤ_[7]) := Stage2.linFormV1 0 1 (PowerSeries.C (lam : ℤ_[7]))
  let L1 : Stage2.V 1 (PowerSeries ℤ_[7]) := Stage2.linFormV1 1 1 1
  let W2 := Stage2.mulV 1 1 W W
  let L12 := Stage2.mulV 1 1 L1 L1
  Stage2.mulV 1 2 W W2 +
  t2PwPS Q lam 2 • Stage2.mulV 1 2 L1 W2 +
  t2PwPS Q lam 1 • Stage2.mulV 1 2 W L12 +
  t2PwPS Q lam 0 • Stage2.mulV 1 2 L1 L12

lemma evalV_fPwCubicPS (Q : Disk11) (lam : ℤ) (m : ℤ_[7]) (x y z : ℤ_[7]) (hQ : qfPoly x y z = 0) :
    let ev := evalPS (7 * m) (dvd_mul_right 7 m)
    let l1 := x + y + z; let w := y + (lam : ℤ_[7]) * z
    Stage2.evalV 3 (Stage2.mapV 3 ev (fPwCubicPS Q lam)) x y z =
      w ^ 3 + ev (t2PwPS Q lam 2) * w ^ 2 * l1 + ev (t2PwPS Q lam 1) * w * l1 ^ 2 +
      ev (t2PwPS Q lam 0) * l1 ^ 3 := by
  intro ev l1 w
  have hmap : Stage2.mapV 3 ev (fPwCubicPS Q lam) =
      let Wm : Stage2.V 1 ℤ_[7] := Stage2.linFormV1 0 1 (lam : ℤ_[7])
      let L1m : Stage2.V 1 ℤ_[7] := Stage2.linFormV1 1 1 1
      Stage2.mulV 1 2 Wm (Stage2.mulV 1 1 Wm Wm) +
      ev (t2PwPS Q lam 2) • Stage2.mulV 1 2 L1m (Stage2.mulV 1 1 Wm Wm) +
      ev (t2PwPS Q lam 1) • Stage2.mulV 1 2 Wm (Stage2.mulV 1 1 L1m L1m) +
      ev (t2PwPS Q lam 0) • Stage2.mulV 1 2 L1m (Stage2.mulV 1 1 L1m L1m) := by
    unfold fPwCubicPS
    simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_mulV 1 2, Stage2.mapV_mulV 1 1]
    have hW : Stage2.mapV 1 ev (Stage2.linFormV1 0 1 (PowerSeries.C (lam : ℤ_[7]))) =
        Stage2.linFormV1 0 1 (lam : ℤ_[7]) := by
      ext t; simp [Stage2.mapV, Stage2.linFormV1, Stage2.monToV, ev]
    have hL : Stage2.mapV 1 ev (Stage2.linFormV1 (1 : PowerSeries ℤ_[7]) 1 1) =
        Stage2.linFormV1 (1 : ℤ_[7]) 1 1 := by
      ext t; simp [Stage2.mapV, Stage2.linFormV1, Stage2.monToV]
    rw [hW, hL]
  rw [hmap]
  simp only [Stage2.evalV_add, Stage2.evalV_smul, Stage2.evalV_mulV 1 2 _ _ _ _ _ hQ,
    Stage2.evalV_mulV 1 1 _ _ _ _ _ hQ, Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ]
  dsimp only [l1, w]; ring

lemma goldLine_Q7_eq_smul_0 :
    goldLine (R := ℚ_[7]) 0 = (1 : ℚ_[7]) • Stage2.linFormV1 (-(0 : ℚ_[7])) (-(0 : ℚ_[7]) + 1) (-(0 : ℚ_[7]) + 3) := by
  ext t; simp [goldLine, goldLineZ, Stage2.mapV, Stage2.linFormV1, Stage2.monToV]

lemma goldLine_Q7_eq_smul_1 :
    goldLine (R := ℚ_[7]) 1 = (-1 : ℚ_[7]) • Stage2.linFormV1 (-(1 : ℚ_[7])) (-(1 : ℚ_[7]) + 1) (-(1 : ℚ_[7]) + 4) := by
  ext t; simp [goldLine, goldLineZ, Stage2.mapV, Stage2.linFormV1, Stage2.monToV]; ring

lemma goldLine_Q7_eq_smul_2 :
    goldLine (R := ℚ_[7]) 2 =
      (-2 : ℚ_[7]) • Stage2.linFormV1 (-((2 : ℚ_[7])⁻¹)) (-((2 : ℚ_[7])⁻¹) + 1) (-((2 : ℚ_[7])⁻¹) + 0) := by
  ext t; simp [goldLine, goldLineZ, Stage2.mapV, Stage2.linFormV1, Stage2.monToV]
  have h2 : (2 : ℚ_[7]) ≠ 0 := by norm_num
  field_simp [h2]; ring

lemma qcT3ChowW_homog (x y z s a b c : ℚ_[7]) :
    qcT3ChowW (s * a) (s * b) (s * c) x y z = s ^ 4 * qcT3ChowW a b c x y z := by
  unfold qcT3ChowW; ring

lemma qcT3ChowW_poly_b (x y z : ℚ_[7]) :
    ∃ qB : Polynomial ℚ_[7], ∀ b : ℚ_[7], qcT3ChowW 1 b (-3) x y z = qB.eval b := by
  let c : Fin 15 → ℚ_[7] := fun k => qcEvalDeg5 (qcT3CwVec k) x y z
  refine ⟨Polynomial.C (c 0 - 3 * c 1 + 9 * c 2 - 27 * c 3 + 81 * c 4) +
    Polynomial.C (c 5 - 3 * c 6 + 9 * c 7 - 27 * c 8) * Polynomial.X +
    Polynomial.C (c 9 - 3 * c 10 + 9 * c 11) * Polynomial.X ^ 2 +
    Polynomial.C (c 12 - 3 * c 13) * Polynomial.X ^ 3 +
    Polynomial.C (c 14) * Polynomial.X ^ 4, fun b => ?_⟩
  simp only [qcT3ChowW, c, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]; ring

/-- Exact `T₂` `lam = 2` fixed-point syzygy for `qcF4Prim` (`V1` secant-line cancellation!). -/
theorem qcF4Prim_T2_fixed_syzygy_lam2 {R : Type*} [CommRing R] (x y z : R)
    (hQ : qfPoly x y z = 0) (hF4 : qcF4Prim x y z = 0) :
    let W := x + y + z; let wt := y + 2 * z
    let den := t2DenW x y z
    let c2 := -(t2E1yw x y z + 2 * t2E1w x y z)
    let c1 := t2E2yw x y z + 2 * qcT2M11w x y z + 4 * t2E2w x y z
    let c0 := -(t2E3yw x y z + 2 * qcT2M12w x y z + 4 * qcT2M21w x y z + 8 * t2E3w x y z)
    z ^ 4 * (y - z) * (den * wt ^ 3 + c2 * wt ^ 2 * W + c1 * wt * W ^ 2 + c0 * W ^ 3) = 0 := by
  have hP : z ^ 4 * (y - z) * (t2DenW x y z * (y + 2 * z) ^ 3 -
      (t2E1yw x y z + 2 * t2E1w x y z) * (y + 2 * z) ^ 2 * (x + y + z) +
      (t2E2yw x y z + 2 * qcT2M11w x y z + 4 * t2E2w x y z) * (y + 2 * z) * (x + y + z) ^ 2 -
      (t2E3yw x y z + 2 * qcT2M12w x y z + 4 * qcT2M21w x y z + 8 * t2E3w x y z) * (x + y + z) ^ 3) =
    (-17 * x ^ 3 * y ^ 5 + 146 * x ^ 3 * y ^ 4 * z - 1474 * x ^ 3 * y ^ 3 * z ^ 2 +
      4221 * x ^ 3 * y ^ 2 * z ^ 3 - 5592 * x ^ 3 * y * z ^ 4 + 2716 * x ^ 3 * z ^ 5 +
      68 * x ^ 2 * y ^ 6 - 328 * x ^ 2 * y ^ 5 * z + 4809 * x ^ 2 * y ^ 4 * z ^ 2 -
      13753 * x ^ 2 * y ^ 3 * z ^ 3 + 17838 * x ^ 2 * y ^ 2 * z ^ 4 - 9794 * x ^ 2 * y * z ^ 5 +
      1160 * x ^ 2 * z ^ 6 - 34 * x * y ^ 7 - 544 * x * y ^ 6 * z + 1153 * x * y ^ 5 * z ^ 2 -
      7644 * x * y ^ 4 * z ^ 3 + 25814 * x * y ^ 3 * z ^ 4 - 47919 * x * y ^ 2 * z ^ 5 +
      45158 * x * y * z ^ 6 - 15984 * x * z ^ 7 - 17 * y ^ 8 - 93 * y ^ 7 * z -
      21 * y ^ 6 * z ^ 2 + 117 * y ^ 5 * z ^ 3 + 3798 * y ^ 4 * z ^ 4 - 12802 * y ^ 3 * z ^ 5 +
      31990 * y ^ 2 * z ^ 6 - 28048 * y * z ^ 7 + 5076 * z ^ 8) * qfPoly x y z +
    (17 * x ^ 2 * y ^ 5 * z - 146 * x ^ 2 * y ^ 4 * z ^ 2 + 1474 * x ^ 2 * y ^ 3 * z ^ 3 -
      4221 * x ^ 2 * y ^ 2 * z ^ 4 + 5592 * x ^ 2 * y * z ^ 5 - 2716 * x ^ 2 * z ^ 6 -
      17 * x * y ^ 7 + 146 * x * y ^ 6 * z - 1781 * x * y ^ 5 * z ^ 2 + 5746 * x * y ^ 4 * z ^ 3 -
      13242 * x * y ^ 3 * z ^ 4 + 21486 * x * y ^ 2 * z ^ 5 - 21738 * x * y * z ^ 6 +
      9400 * x * z ^ 7 + 17 * y ^ 8 + 110 * y ^ 7 * z + 165 * y ^ 6 * z ^ 2 +
      251 * y ^ 5 * z ^ 3 - 3146 * y ^ 4 * z ^ 4 + 11140 * y ^ 3 * z ^ 5 -
      19943 * y ^ 2 * z ^ 6 + 18194 * y * z ^ 7 - 6788 * z ^ 8) * qcF4Prim x y z := by
    simp only [t2DenW, t2E1yw, t2E1w, t2E2yw, t2E2w, qcT2M11w, t2E3yw, qcT2M12w, qcT2M21w, t2E3w,
      qfPoly, qcF4Prim]; ring
  rw [hQ, hF4, mul_zero, mul_zero, add_zero] at hP
  dsimp only; linear_combination hP

/-- Pure `ZMod (7^2)` and `ZMod (7^3)` reductions of `log7Mod5` (exact for ALL `x`, zero `dlog`!). -/
def log7Mod49 (x : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  let t := x ^ 6 - 1
  41 * (t - 25 * t ^ 2 + 33 * t ^ 3 - 37 * t ^ 4)

def log7Mod343 (x : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  let t := x ^ 6 - 1
  286 * (t - 172 * t ^ 2 + 229 * t ^ 3 - 86 * t ^ 4)

lemma mod5To49_log7Mod5 (x : ZMod (7 ^ 5)) : mod5To49 (log7Mod5 x) = log7Mod49 (mod5To49 x) := by
  unfold log7Mod5 log7Mod49
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat]; rfl

lemma mod5To343_log7Mod5 (x : ZMod (7 ^ 5)) : mod5To343 (log7Mod5 x) = log7Mod343 (mod5To343 x) := by
  unfold log7Mod5 log7Mod343
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat]; rfl

lemma mod5To49_inv_of_mod7 {b : ZMod (7 ^ 5)} (hb : mod5To7 b ≠ 0) :
    mod5To49 b⁻¹ = (mod5To49 b)⁻¹ := by
  have h1 : mod5To49 b * mod5To49 b⁻¹ = 1 := by rw [← map_mul, zmod5_mul_inv_of_mod7 hb, map_one]
  have hcop : Nat.Coprime (mod5To49 b).val (7 ^ 2) := by
    refine Nat.Prime.coprime_pow_of_not_dvd (p := 7) (by decide) ?_
    intro hdvd; apply hb
    have hcomp : ZMod.castHom (by decide : 7 ∣ 7 ^ 2) (ZMod 7) (mod5To49 b) = mod5To7 b := by
      have hc : (ZMod.castHom (by decide : 7 ∣ 7 ^ 2) (ZMod 7)).comp mod5To49 = mod5To7 :=
        ZMod.castHom_comp (by decide : 7 ∣ 7 ^ 2) (by decide : 7 ^ 2 ∣ 7 ^ 5)
      exact congrFun (congrArg DFunLike.coe hc) b
    rw [← hcomp, ← ZMod.natCast_zmod_val (mod5To49 b), map_natCast, ZMod.natCast_eq_zero_iff]; exact hdvd
  have h2 : mod5To49 b * (mod5To49 b)⁻¹ = 1 := by
    rw [ZMod.mul_inv_eq_gcd, hcop.gcd_eq_one, Nat.cast_one]
  calc mod5To49 b⁻¹ = (mod5To49 b)⁻¹ * (mod5To49 b * mod5To49 b⁻¹) := by
        rw [← mul_assoc, mul_comm _ (mod5To49 b), h2, one_mul]
    _ = (mod5To49 b)⁻¹ := by rw [h1, mul_one]

lemma mod5To343_inv_of_mod7 {b : ZMod (7 ^ 5)} (hb : mod5To7 b ≠ 0) :
    mod5To343 b⁻¹ = (mod5To343 b)⁻¹ := by
  have h1 : mod5To343 b * mod5To343 b⁻¹ = 1 := by rw [← map_mul, zmod5_mul_inv_of_mod7 hb, map_one]
  have hcop : Nat.Coprime (mod5To343 b).val (7 ^ 3) := by
    refine Nat.Prime.coprime_pow_of_not_dvd (p := 7) (by decide) ?_
    intro hdvd; apply hb
    have hcomp : ZMod.castHom (by decide : 7 ∣ 7 ^ 3) (ZMod 7) (mod5To343 b) = mod5To7 b := by
      have hc : (ZMod.castHom (by decide : 7 ∣ 7 ^ 3) (ZMod 7)).comp mod5To343 = mod5To7 :=
        ZMod.castHom_comp (by decide : 7 ∣ 7 ^ 3) (by decide : 7 ^ 3 ∣ 7 ^ 5)
      exact congrFun (congrArg DFunLike.coe hc) b
    rw [← hcomp, ← ZMod.natCast_zmod_val (mod5To343 b), map_natCast, ZMod.natCast_eq_zero_iff]; exact hdvd
  have h2 : mod5To343 b * (mod5To343 b)⁻¹ = 1 := by
    rw [ZMod.mul_inv_eq_gcd, hcop.gcd_eq_one, Nat.cast_one]
  calc mod5To343 b⁻¹ = (mod5To343 b)⁻¹ * (mod5To343 b * mod5To343 b⁻¹) := by
        rw [← mul_assoc, mul_comm _ (mod5To343 b), h2, one_mul]
    _ = (mod5To343 b)⁻¹ := by rw [h1, mul_one]

lemma mod5To49_log7_div_Z7 (a b : ℤ_[7])
    (ha : PadicInt.toZMod a ≠ 0) (hb : PadicInt.toZMod b ≠ 0) :
    mod5To49 (PadicInt.toZModPow 5 (log7 ((a : ℚ_[7]) / (b : ℚ_[7])))) =
      log7Mod49 (mod5To49 (PadicInt.toZModPow 5 a) * (mod5To49 (PadicInt.toZModPow 5 b))⁻¹) := by
  have hb7 : mod5To7 (PadicInt.toZModPow 5 b) ≠ 0 := by
    change ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) _ ≠ 0
    rwa [toZMod_comp_toZModPow 5 (by omega)]
  rw [toZModPow5_log7_div_Z7 a b ha hb, mod5To49_log7Mod5, map_mul, mod5To49_inv_of_mod7 hb7]

lemma mod5To343_log7_div_Z7 (a b : ℤ_[7])
    (ha : PadicInt.toZMod a ≠ 0) (hb : PadicInt.toZMod b ≠ 0) :
    mod5To343 (PadicInt.toZModPow 5 (log7 ((a : ℚ_[7]) / (b : ℚ_[7])))) =
      log7Mod343 (mod5To343 (PadicInt.toZModPow 5 a) * (mod5To343 (PadicInt.toZModPow 5 b))⁻¹) := by
  have hb7 : mod5To7 (PadicInt.toZModPow 5 b) ≠ 0 := by
    change ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) _ ≠ 0
    rwa [toZMod_comp_toZModPow 5 (by omega)]
  rw [toZModPow5_log7_div_Z7 a b ha hb, mod5To343_log7Mod5, map_mul, mod5To343_inv_of_mod7 hb7]

lemma mod5To49_evalPS_seven_mul (f : PowerSeries ℤ_[7]) (f5 : ModSer5) (hf5 : toModSer5 f = f5) (m : ℤ_[7]) :
    mod5To49 (PadicInt.toZModPow 5 (evalPS (7 * m) (dvd_mul_right 7 m) f)) =
      mod5To49 f5.c0 + 7 * mod5To49 f5.c1 * mod5To49 (PadicInt.toZModPow 5 m) := by
  rw [toZModPow5_evalPS_seven_mul, hf5]
  unfold evalModSer5AtSevenMul
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have h72 : (7 : ZMod (7 ^ 2)) ^ 2 = 0 := by decide
  have h73 : (7 : ZMod (7 ^ 2)) ^ 3 = 0 := by decide
  have h74 : (7 : ZMod (7 ^ 2)) ^ 4 = 0 := by decide
  rw [mul_pow, mul_pow, mul_pow, h72, h73, h74]; ring

lemma mod5To343_evalPS_seven_mul (f : PowerSeries ℤ_[7]) (f5 : ModSer5) (hf5 : toModSer5 f = f5) (m : ℤ_[7]) :
    mod5To343 (PadicInt.toZModPow 5 (evalPS (7 * m) (dvd_mul_right 7 m) f)) =
      mod5To343 f5.c0 + 7 * mod5To343 f5.c1 * mod5To343 (PadicInt.toZModPow 5 m) +
      49 * mod5To343 f5.c2 * (mod5To343 (PadicInt.toZModPow 5 m)) ^ 2 := by
  rw [toZModPow5_evalPS_seven_mul, hf5]
  unfold evalModSer5AtSevenMul
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have h73 : (7 : ZMod (7 ^ 3)) ^ 3 = 0 := by decide
  have h74 : (7 : ZMod (7 ^ 3)) ^ 4 = 0 := by decide
  rw [mul_pow, mul_pow, mul_pow, h73, h74]; ring

/-- Exact mod `7^3` evaluation of `evalPS (7*m) (divLinearPS m₀ f h0)` directly from `toModSer5 f = f5`! -/
lemma mod5To343_evalPS_divLinearPS (m₀ : ℤ_[7]) (m4 : ℕ) (hm4 : PadicInt.toZModPow 4 m₀ = (m4 : ZMod (7 ^ 4)))
    (f : PowerSeries ℤ_[7]) (h0 : evalPS (7 * m₀) (dvd_mul_right 7 m₀) f = 0)
    (f5 : ModSer5) (hf5 : toModSer5 f = f5) (m : ℤ_[7]) :
    let t : ZMod (7 ^ 3) := 7 * (m4 : ZMod (7 ^ 3))
    let y : ZMod (7 ^ 3) := mod5To343 (PadicInt.toZModPow 5 m)
    mod5To343 (PadicInt.toZModPow 5 (evalPS (7 * m) (dvd_mul_right 7 m) (divLinearPS m₀ f h0))) =
      (mod5To343 f5.c1 + t * mod5To343 f5.c2 + t ^ 2 * mod5To343 f5.c3) +
      7 * (mod5To343 f5.c2 + t * mod5To343 f5.c3) * y +
      49 * mod5To343 f5.c3 * y ^ 2 := by
  intro t y
  let q := divLinearPS m₀ f h0
  have hrec : ∀ n : ℕ, PowerSeries.coeff n q =
      PowerSeries.coeff (n + 1) f + (7 * m₀) * PowerSeries.coeff (n + 1) q := fun n => by
    have h1 := congrArg (PowerSeries.coeff (n + 1)) (eq_X_sub_mul_divLinearPS m₀ f h0)
    rw [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul] at h1
    linear_combination -h1
  let φ : ℤ_[7] →+* ZMod (7 ^ 3) := mod5To343.comp (PadicInt.toZModPow 5)
  have ht3 : φ (7 * m₀) = t := by
    change mod5To343 (PadicInt.toZModPow 5 (7 * m₀)) = t
    rw [map_mul, map_ofNat, map_mul, map_ofNat, ← mod4To343_mod5To4, mod5To4_toZModPow5, hm4, map_natCast]
  have ht3' : φ 7 * φ m₀ = t := by rw [← map_mul]; exact ht3
  have hfc : ∀ k : ℕ, (hk : k < 5) →
      φ (PowerSeries.coeff k f) =
      match k with
      | 0 => mod5To343 f5.c0 | 1 => mod5To343 f5.c1 | 2 => mod5To343 f5.c2
      | 3 => mod5To343 f5.c3 | _ => mod5To343 f5.c4 := fun k hk => by
    change mod5To343 (PadicInt.toZModPow 5 (PowerSeries.coeff k f)) = _
    rw [← hf5]; match k with | 0 | 1 | 2 | 3 | 4 => rfl
  have ht3_pow : t ^ 3 = 0 := by
    dsimp only [t]; rw [mul_pow]; have h73 : (7 : ZMod (7 ^ 3)) ^ 3 = 0 := by decide
    rw [h73, zero_mul]
  have hq0 : φ (PowerSeries.coeff 0 q) =
      mod5To343 f5.c1 + t * mod5To343 f5.c2 + t ^ 2 * mod5To343 f5.c3 := by
    have hcomb : PowerSeries.coeff 0 q =
        PowerSeries.coeff 1 f + (7 * m₀) * PowerSeries.coeff 2 f +
        (7 * m₀) ^ 2 * PowerSeries.coeff 3 f + (7 * m₀) ^ 3 * PowerSeries.coeff 3 q := by
      linear_combination hrec 0 + (7 * m₀) * hrec 1 + (7 * m₀) ^ 2 * hrec 2
    have hm := congrArg φ hcomb
    simp only [map_add, map_mul, map_pow, ht3', hfc 1 (by omega), hfc 2 (by omega), hfc 3 (by omega),
      ht3_pow, zero_mul, add_zero] at hm
    exact hm
  have hq1 : (7 : ZMod (7 ^ 3)) * φ (PowerSeries.coeff 1 q) =
      7 * (mod5To343 f5.c2 + t * mod5To343 f5.c3) := by
    have hcomb : PowerSeries.coeff 1 q =
        PowerSeries.coeff 2 f + (7 * m₀) * PowerSeries.coeff 3 f + (7 * m₀) ^ 2 * PowerSeries.coeff 3 q := by
      linear_combination hrec 1 + (7 * m₀) * hrec 2
    have hm := congrArg (fun x => (7 : ZMod (7 ^ 3)) * φ x) hcomb
    simp only [map_add, map_mul, map_pow, ht3', hfc 2 (by omega), hfc 3 (by omega)] at hm
    have h7t2 : (7 : ZMod (7 ^ 3)) * t ^ 2 = 0 := by
      dsimp only [t]; have h73 : (7 : ZMod (7 ^ 3)) * 7 ^ 2 = 0 := by decide
      rw [mul_pow, ← mul_assoc, h73, zero_mul]
    rw [hm]; linear_combination φ (PowerSeries.coeff 3 q) * h7t2
  have hq2 : (49 : ZMod (7 ^ 3)) * φ (PowerSeries.coeff 2 q) =
      49 * mod5To343 f5.c3 := by
    have hcomb : PowerSeries.coeff 2 q = PowerSeries.coeff 3 f + (7 * m₀) * PowerSeries.coeff 3 q := hrec 2
    have hm := congrArg (fun x => (49 : ZMod (7 ^ 3)) * φ x) hcomb
    simp only [map_add, map_mul, ht3', hfc 3 (by omega)] at hm
    have h49t : (49 : ZMod (7 ^ 3)) * t = 0 := by
      dsimp only [t]; have h73 : (49 : ZMod (7 ^ 3)) * 7 = 0 := by decide
      rw [← mul_assoc, h73, zero_mul]
    rw [hm]; linear_combination φ (PowerSeries.coeff 3 q) * h49t
  rw [mod5To343_evalPS_seven_mul q (toModSer5 q) rfl m]
  change φ (PowerSeries.coeff 0 q) + 7 * φ (PowerSeries.coeff 1 q) * y +
    49 * φ (PowerSeries.coeff 2 q) * y ^ 2 = _
  rw [hq0, hq1, hq2]

lemma mod5To49_h7LocQ7_ptDiv0_tinyDiv1 (Q B : Disk11) (hBQ : B ≠ Q) (hB0 : B ≠ .P0) (m mB : ℤ_[7]) :
    mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B, mB, 0)], degDiv_tinyDiv _⟩)) =
      h7TinyBaseAlt49 Q B (mod5To49 (PadicInt.toZModPow 5 mB)) -
      h7TinyBaseAlt49 .P0 B (mod5To49 (PadicInt.toZModPow 5 mB)) := by
  rw [toZModPow5_h7LocQ7_ptDiv0_tinyDiv1 Q B hBQ hB0 m mB, map_add, map_sub,
    mod5To49_h7TinyBaseAlt5, mod5To49_h7TinyBaseAlt5, mod5To49_evalDoubleInt5, add_zero]

lemma mod5To343_h7LocQ7_ptDiv0_tinyDiv1 (Q B : Disk11) (hBQ : B ≠ Q) (hB0 : B ≠ .P0) (m mB : ℤ_[7]) :
    mod5To343 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B, mB, 0)], degDiv_tinyDiv _⟩)) =
      h7TinyBaseAlt343 Q B (mod5To343 (PadicInt.toZModPow 5 mB)) -
      h7TinyBaseAlt343 .P0 B (mod5To343 (PadicInt.toZModPow 5 mB)) +
      49 * mod5To343 (bidiffMod4 Q B).r0.c0 *
        mod5To343 (PadicInt.toZModPow 5 m) * mod5To343 (PadicInt.toZModPow 5 mB) := by
  rw [toZModPow5_h7LocQ7_ptDiv0_tinyDiv1 Q B hBQ hB0 m mB, map_add, map_sub,
    mod5To343_h7TinyBaseAlt5, mod5To343_h7TinyBaseAlt5, mod5To343_evalDoubleInt5,
    map_zero, sub_zero, sub_zero]

end BdmtvSplitCartan13.Stage4
