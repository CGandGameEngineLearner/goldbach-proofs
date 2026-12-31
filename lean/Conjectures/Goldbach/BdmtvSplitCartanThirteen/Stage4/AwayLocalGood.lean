import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.DivisorEval
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.KummerMap
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalBaseChange

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4: Good-Reduction Away-From-7 Local Intersection Pairing `interGood` (`q ≠ 13`)

For every prime `q ≠ 13` (so `Q_f / ℤ_q` is smooth and `[Fact ((13 : ZMod q) ≠ 0)]`), defines
the exact integer arithmetic intersection pairing `interGood q D E : ℤ` on disjoint
`D, E : Stage2.Div0 ℚ` purely algebraically from `Stage2.redDiv_ZMod`, `Stage3.exists_avoiding_homSpace`,
and `Stage2.weil_reciprocity`, and proves all six fundamental axioms:
1. Moving-lemma invariance `interGood_eq_neg_padicValRat`.
2. Disjoint-reduction vanishing `interGood_eq_zero_of_disj_redAbs`.
3. Symmetry `interGood_symm` (via `Stage2.weil_reciprocity`).
4. Bi-additivity `interGood_add_left`, `interGood_add_right`.
5. Principal divisor normalization `interGood_divFunc : interGood q (divFunc f) E = padicValRat q (evalDiv f E.1)`.
6. Finite prime support `interGood_eventually_zero` (vanishing for all sufficiently large primes `q`).
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical
open Stage2

/-! ## Section 1: Reduction Support `redAbs` and Basic Properties -/

/-- Effective reduction divisor `red_q(D⁺) + red_q(D⁻)` on `Q_f / 𝔽_q` (`q ≠ 13`). -/
noncomputable def redAbs (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (D : Stage2.Div ℚ) : Stage2.Div (ZMod q) :=
  redDiv_ZMod q (divPosPart D) + redDiv_ZMod q (divNegPart D)

theorem redDiv_ZMod_nonneg (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {E : Stage2.Div ℚ} (hE : 0 ≤ E) : 0 ≤ redDiv_ZMod q E := by
  rw [redDiv_ZMod, specDiv_of_nonneg (R := ℤ) (Int.castRingHom (ZMod q)) hE]
  exact specEff_nonneg (R := ℤ) (Int.castRingHom (ZMod q)) hE

theorem redAbs_nonneg (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (D : Stage2.Div ℚ) : 0 ≤ redAbs q D := add_nonneg (redDiv_ZMod_nonneg q (divPosPart_nonneg D))
    (redDiv_ZMod_nonneg q (divNegPart_nonneg D))

theorem redAbs_zero (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)] :
    redAbs q 0 = 0 := by
  unfold redAbs
  have hp : divPosPart (0 : Stage2.Div ℚ) = 0 := by ext v; simp [divPosPart]
  have hn : divNegPart (0 : Stage2.Div ℚ) = 0 := by ext v; simp [divNegPart]
  rw [hp, hn, map_zero, add_zero]

theorem redAbs_neg (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (D : Stage2.Div ℚ) : redAbs q (-D) = redAbs q D := by
  unfold redAbs
  have hp : divPosPart (-D) = divNegPart D := by ext v; simp [divPosPart, divNegPart]
  have hn : divNegPart (-D) = divPosPart D := by ext v; simp [divPosPart, divNegPart]
  rw [hp, hn, add_comm]

theorem redDiv_ZMod_mono (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {E1 E2 : Stage2.Div ℚ} (h : E1 ≤ E2) : redDiv_ZMod q E1 ≤ redDiv_ZMod q E2 := by
  have hsub : 0 ≤ E2 - E1 := sub_nonneg.mpr h
  have hnn := redDiv_ZMod_nonneg q hsub
  rw [map_sub] at hnn
  exact sub_nonneg.mp hnn

theorem redAbs_add_le (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (D1 D2 : Stage2.Div ℚ) : redAbs q (D1 + D2) ≤ redAbs q D1 + redAbs q D2 := by
  have hp : divPosPart (D1 + D2) ≤ divPosPart D1 + divPosPart D2 := fun v => by
    simp only [divPosPart, Finsupp.add_apply, Finsupp.mapRange_apply]; omega
  have hn : divNegPart (D1 + D2) ≤ divNegPart D1 + divNegPart D2 := fun v => by
    simp only [divNegPart, Finsupp.add_apply, Finsupp.mapRange_apply]; omega
  have h1 := redDiv_ZMod_mono q hp
  have h2 := redDiv_ZMod_mono q hn
  rw [map_add] at h1 h2
  intro v
  have hv1 := h1 v; have hv2 := h2 v
  simp only [redAbs, Finsupp.add_apply] at hv1 hv2 ⊢
  omega

theorem support_redAbs_add_subset (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (D1 D2 : Stage2.Div ℚ) :
    (redAbs q (D1 + D2)).support ⊆ (redAbs q D1).support ∪ (redAbs q D2).support := by
  intro v hv
  have hpos : 0 < redAbs q (D1 + D2) v :=
    lt_of_le_of_ne (redAbs_nonneg q (D1 + D2) v) (Ne.symm (Finsupp.mem_support_iff.mp hv))
  have hle := redAbs_add_le q D1 D2 v
  simp only [Finsupp.add_apply] at hle
  have h1 := redAbs_nonneg q D1 v
  have h2 := redAbs_nonneg q D2 v
  rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  by_contra hnot; push Not at hnot
  omega

theorem redAbs_of_nonneg (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {E : Stage2.Div ℚ} (hE : 0 ≤ E) : redAbs q E = redDiv_ZMod q E := by
  have hp : divPosPart E = E := by
    ext v; have hv := hE v; simp only [divPosPart, Finsupp.mapRange_apply, Finsupp.zero_apply] at hv ⊢; omega
  have hn : divNegPart E = 0 := by
    ext v; have hv := hE v; simp only [divNegPart, Finsupp.mapRange_apply, Finsupp.zero_apply] at hv ⊢; omega
  rw [redAbs, hp, hn, map_zero, add_zero]

/-- Upstairs disjointness from `redDiv_ZMod q` disjointness for effective divisors. -/
theorem disjoint_upstairs_of_redDiv_ZMod (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {E1 E2 : Stage2.Div ℚ} (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hdisj : Disjoint (redDiv_ZMod q E1).support (redDiv_ZMod q E2).support) :
    Disjoint E1.support E2.support := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have h1 : 0 < E1 v := lt_of_le_of_ne (hE1 v) (Ne.symm (Finsupp.mem_support_iff.mp hv1))
  have h2 : 0 < E2 v := lt_of_le_of_ne (hE2 v) (Ne.symm (Finsupp.mem_support_iff.mp hv2))
  have hv_le1 : Finsupp.single v (1 : ℤ) ≤ E1 := fun u => by
    by_cases huv : u = v
    · subst huv; simp; omega
    · simp [Ne.symm huv]; exact hE1 u
  have hv_le2 : Finsupp.single v (1 : ℤ) ≤ E2 := fun u => by
    by_cases huv : u = v
    · subst huv; simp; omega
    · simp [Ne.symm huv]; exact hE2 u
  have hr1 : redDiv_ZMod q (Finsupp.single v 1) ≤ redDiv_ZMod q E1 := redDiv_ZMod_mono q hv_le1
  have hr2 : redDiv_ZMod q (Finsupp.single v 1) ≤ redDiv_ZMod q E2 := redDiv_ZMod_mono q hv_le2
  have hdeg : degDiv (redDiv_ZMod q (Finsupp.single v 1)) = (placeDeg v : ℤ) := by
    rw [redDiv_ZMod, degDiv_specDiv (R := ℤ), degDiv_single]; ring
  have hne0 : redDiv_ZMod q (Finsupp.single v 1) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hdeg
    have hpos := placeDeg_pos v; omega
  obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hne0
  have hupos : 0 < redDiv_ZMod q (Finsupp.single v 1) u :=
    lt_of_le_of_ne (redDiv_ZMod_nonneg q (Finsupp.single_nonneg.mpr (by norm_num)) u)
      (Ne.symm (Finsupp.mem_support_iff.mp hu))
  have hu1 : u ∈ (redDiv_ZMod q E1).support :=
    Finsupp.mem_support_iff.mpr (by have := hr1 u; omega)
  have hu2 : u ∈ (redDiv_ZMod q E2).support :=
    Finsupp.mem_support_iff.mpr (by have := hr2 u; omega)
  exact Finset.disjoint_left.mp hdisj hu1 hu2

/-- Upstairs disjointness from `redAbs q` disjointness for arbitrary divisors `D, E : Div ℚ`. -/
theorem disjoint_of_disjoint_redAbs (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {D E : Stage2.Div ℚ}
    (hdisj : Disjoint (redAbs q D).support (redAbs q E).support) :
    Disjoint D.support E.support := by
  have hsub_D : (redDiv_ZMod q (divPosPart D)).support ⊆ (redAbs q D).support ∧
      (redDiv_ZMod q (divNegPart D)).support ⊆ (redAbs q D).support := by
    constructor <;> intro v hv
    · have hp := redDiv_ZMod_nonneg q (divPosPart_nonneg D) v
      have hn := redDiv_ZMod_nonneg q (divNegPart_nonneg D) v
      simp only [Finsupp.zero_apply] at hp hn
      have hpos : 0 < redDiv_ZMod q (divPosPart D) v :=
        lt_of_le_of_ne hp (Ne.symm (Finsupp.mem_support_iff.mp hv))
      exact Finsupp.mem_support_iff.mpr (by simp only [redAbs, Finsupp.add_apply]; omega)
    · have hp := redDiv_ZMod_nonneg q (divPosPart_nonneg D) v
      have hn := redDiv_ZMod_nonneg q (divNegPart_nonneg D) v
      simp only [Finsupp.zero_apply] at hp hn
      have hpos : 0 < redDiv_ZMod q (divNegPart D) v :=
        lt_of_le_of_ne hn (Ne.symm (Finsupp.mem_support_iff.mp hv))
      exact Finsupp.mem_support_iff.mpr (by simp only [redAbs, Finsupp.add_apply]; omega)
  have hsub_E : (redDiv_ZMod q (divPosPart E)).support ⊆ (redAbs q E).support ∧
      (redDiv_ZMod q (divNegPart E)).support ⊆ (redAbs q E).support := by
    constructor <;> intro v hv
    · have hp := redDiv_ZMod_nonneg q (divPosPart_nonneg E) v
      have hn := redDiv_ZMod_nonneg q (divNegPart_nonneg E) v
      simp only [Finsupp.zero_apply] at hp hn
      have hpos : 0 < redDiv_ZMod q (divPosPart E) v :=
        lt_of_le_of_ne hp (Ne.symm (Finsupp.mem_support_iff.mp hv))
      exact Finsupp.mem_support_iff.mpr (by simp only [redAbs, Finsupp.add_apply]; omega)
    · have hp := redDiv_ZMod_nonneg q (divPosPart_nonneg E) v
      have hn := redDiv_ZMod_nonneg q (divNegPart_nonneg E) v
      simp only [Finsupp.zero_apply] at hp hn
      have hpos : 0 < redDiv_ZMod q (divNegPart E) v :=
        lt_of_le_of_ne hn (Ne.symm (Finsupp.mem_support_iff.mp hv))
      exact Finsupp.mem_support_iff.mpr (by simp only [redAbs, Finsupp.add_apply]; omega)
  have hpp := disjoint_upstairs_of_redDiv_ZMod q (divPosPart_nonneg D) (divPosPart_nonneg E)
    (hdisj.mono hsub_D.1 hsub_E.1)
  have hpn := disjoint_upstairs_of_redDiv_ZMod q (divPosPart_nonneg D) (divNegPart_nonneg E)
    (hdisj.mono hsub_D.1 hsub_E.2)
  have hnp := disjoint_upstairs_of_redDiv_ZMod q (divNegPart_nonneg D) (divPosPart_nonneg E)
    (hdisj.mono hsub_D.2 hsub_E.1)
  have hnn := disjoint_upstairs_of_redDiv_ZMod q (divNegPart_nonneg D) (divNegPart_nonneg E)
    (hdisj.mono hsub_D.2 hsub_E.2)
  rw [Finset.disjoint_left]; intro v hvD hvE
  have hD_pn : v ∈ (divPosPart D).support ∨ v ∈ (divNegPart D).support := by
    have h := Finsupp.mem_support_iff.mp hvD
    simp only [Finsupp.mem_support_iff, divPosPart, divNegPart, Finsupp.mapRange_apply]
    omega
  have hE_pn : v ∈ (divPosPart E).support ∨ v ∈ (divNegPart E).support := by
    have h := Finsupp.mem_support_iff.mp hvE
    simp only [Finsupp.mem_support_iff, divPosPart, divNegPart, Finsupp.mapRange_apply]
    omega
  rcases hD_pn with hD | hD <;> rcases hE_pn with hE | hE
  · exact Finset.disjoint_left.mp hpp hD hE
  · exact Finset.disjoint_left.mp hpn hD hE
  · exact Finset.disjoint_left.mp hnp hD hE
  · exact Finset.disjoint_left.mp hnn hD hE

/-! ## Section 2: Surjective Lifting from `specSubspace ℤ (ZMod q)` & Moving Lemma -/

/-- Every element of `specSubspace ℤ (Int.castRingHom (ZMod q)) d S` lifts to a single
integral vector `v ∈ V d ℤ` with `mapV d (algebraMap ℤ ℚ) v ∈ S`. -/
theorem exists_lift_specSubspace_ZMod (q : ℕ) [Fact q.Prime] {d : ℕ}
    (S : Submodule ℚ (V d ℚ)) {w : V d (ZMod q)}
    (hw : w ∈ specSubspace ℤ (Int.castRingHom (ZMod q)) d S) :
    ∃ v : V d ℤ, mapV d (algebraMap ℤ ℚ) v ∈ S ∧
      mapV d (Int.castRingHom (ZMod q)) v = w := by
  refine Submodule.span_induction
    (p := fun u _ => ∃ v : V d ℤ, mapV d (algebraMap ℤ ℚ) v ∈ S ∧
      mapV d (Int.castRingHom (ZMod q)) v = u) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · exact ⟨0, by rw [mapV_zero]; exact S.zero_mem, mapV_zero d _⟩
  · rintro _ _ _ _ ⟨v1, hv1, rfl⟩ ⟨v2, hv2, rfl⟩
    refine ⟨v1 + v2, ?_, mapV_add d _ v1 v2⟩
    rw [mapV_add]; exact S.add_mem hv1 hv2
  · rintro c _ _ ⟨v, hv, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ZMod q) = c := ⟨(c.val : ℤ), by simp⟩
    refine ⟨n • v, ?_, ?_⟩
    · rw [mapV_smul]; exact S.smul_mem _ hv
    · rw [mapV_smul]; rfl

private lemma mapV_int_rat_ne_zero (q : ℕ) [Fact q.Prime] {d : ℕ} {g : V d ℤ}
    (hg : mapV d (Int.castRingHom (ZMod q)) g ≠ 0) :
    mapV d (algebraMap ℤ ℚ) g ≠ 0 := by
  intro h0; apply hg; ext m
  have hm : (g m : ℚ) = 0 := congrFun h0 m
  have hgm : g m = 0 := Int.cast_eq_zero.mp hm
  simp [mapV, hgm]

private lemma redDiv_ZMod_divHom_prim (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {d : ℕ} (g : V d ℤ) (hg_bar : mapV d (Int.castRingHom (ZMod q)) g ≠ 0)
    (hgQ : mapV d (algebraMap ℤ ℚ) g ≠ 0) :
    redDiv_ZMod q (divHom d (mapV d (algebraMap ℤ ℚ) g) hgQ) =
      divHom d (mapV d (Int.castRingHom (ZMod q)) g) hg_bar := by
  exact specDiv_divHom_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod q)) g hg_bar

/-- **Moving Lemma Modulo `q`** (`q ≠ 13`): for every `D : Div0 ℚ` and finite
`S : Finset (Place (ZMod q))`, there exists `f : (QfFuncField ℚ)ˣ` over `ℚ` such that
`redAbs q (D.1 + divFuncRaw f)` is disjoint from `S`! -/
theorem exists_moving_func_ZMod (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (D : Div0 ℚ) (S : Finset (Place (ZMod q))) :
    ∃ f : (QfFuncField ℚ)ˣ, Disjoint (redAbs q (D.1 + divFuncRaw f)).support S := by
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  let Dp := divPosPart D.1
  let Dn := divNegPart D.1
  have hDp_nn : 0 ≤ Dp := divPosPart_nonneg D.1
  have hDn_nn : 0 ≤ Dn := divNegPart_nonneg D.1
  have hD_eq : D.1 = Dp - Dn := (divPosPart_sub_divNegPart D.1).symm
  have hdeg_eq : degDiv Dp = degDiv Dn := by
    have h0 : degDiv D.1 = 0 := D.2
    rw [hD_eq, map_sub] at h0; omega
  have hRp_nn : 0 ≤ redDiv_ZMod q Dp := redDiv_ZMod_nonneg q hDp_nn
  have hRn_nn : 0 ≤ redDiv_ZMod q Dn := redDiv_ZMod_nonneg q hDn_nn
  have hdegRp : degDiv (redDiv_ZMod q Dp) = degDiv Dp := degDiv_specDiv (R := ℤ) φ Dp
  have hdegRn : degDiv (redDiv_ZMod q Dn) = degDiv Dn := degDiv_specDiv (R := ℤ) φ Dn
  let d : ℕ := (degDiv Dp).toNat + (∑ v ∈ S, placeDeg v) + 7
  have hDp_deg_nn := degDiv_nonneg_of_nonneg hDp_nn
  have hDn_deg_nn := degDiv_nonneg_of_nonneg hDn_nn
  have hd_p : (degDiv (redDiv_ZMod q Dp)).toNat + (∑ v ∈ S, placeDeg v) + 7 ≤ 4 * d := by
    rw [hdegRp]; dsimp only [d]; omega
  have hd_n : (degDiv (redDiv_ZMod q Dn)).toNat + (∑ v ∈ S, placeDeg v) + 7 ≤ 4 * d := by
    rw [hdegRn, ← hdeg_eq]; dsimp only [d]; omega
  obtain ⟨g_bar, hg_bar_ne, hg_bar_mem, hg_bar_av⟩ :=
    Stage3.exists_avoiding_homSpace hRn_nn S d hd_n
  obtain ⟨h_bar, hh_bar_ne, hh_bar_mem, hh_bar_av⟩ :=
    Stage3.exists_avoiding_homSpace hRp_nn S d hd_p
  have hsp_n : specSubspace ℤ φ d (homSpace d Dn) = homSpace d (redDiv_ZMod q Dn) := by
    rw [redDiv_ZMod, specDiv_of_nonneg (R := ℤ) φ hDn_nn]
    exact specSubspace_homSpace_eq (R := ℤ) φ hDn_nn (by rw [← hdeg_eq]; dsimp only [d]; omega)
  have hsp_p : specSubspace ℤ φ d (homSpace d Dp) = homSpace d (redDiv_ZMod q Dp) := by
    rw [redDiv_ZMod, specDiv_of_nonneg (R := ℤ) φ hDp_nn]
    exact specSubspace_homSpace_eq (R := ℤ) φ hDp_nn (by dsimp only [d]; omega)
  obtain ⟨g0, hg0_mem, hg0_red⟩ := exists_lift_specSubspace_ZMod q (homSpace d Dn) (hsp_n.symm ▸ hg_bar_mem)
  obtain ⟨h0, hh0_mem, hh0_red⟩ := exists_lift_specSubspace_ZMod q (homSpace d Dp) (hsp_p.symm ▸ hh_bar_mem)
  have hg0_bar_ne : mapV d φ g0 ≠ 0 := by rw [hg0_red]; exact hg_bar_ne
  have hh0_bar_ne : mapV d φ h0 ≠ 0 := by rw [hh0_red]; exact hh_bar_ne
  have hg0Q_ne : mapV d (algebraMap ℤ ℚ) g0 ≠ 0 := mapV_int_rat_ne_zero q hg0_bar_ne
  have hh0Q_ne : mapV d (algebraMap ℤ ℚ) h0 ≠ 0 := mapV_int_rat_ne_zero q hh0_bar_ne
  let f : (QfFuncField ℚ)ˣ := toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) g0) hg0Q_ne /
    toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) h0) hh0Q_ne
  have hdiv_f : divFuncRaw f = divHom d (mapV d (algebraMap ℤ ℚ) g0) hg0Q_ne -
      divHom d (mapV d (algebraMap ℤ ℚ) h0) hh0Q_ne := by
    ext v; simp only [f, divFuncRaw_apply, ordAt_div, divHom, Finsupp.sub_apply, Finsupp.add_apply]; ring
  let A : Stage2.Div ℚ := divHom d (mapV d (algebraMap ℤ ℚ) g0) hg0Q_ne - Dn
  let B : Stage2.Div ℚ := divHom d (mapV d (algebraMap ℤ ℚ) h0) hh0Q_ne - Dp
  have hA_nn : 0 ≤ A := sub_nonneg.mpr ((mem_homSpace_iff.mp hg0_mem) hg0Q_ne)
  have hB_nn : 0 ≤ B := sub_nonneg.mpr ((mem_homSpace_iff.mp hh0_mem) hh0Q_ne)
  have hD_shift : D.1 + divFuncRaw f = A - B := by
    rw [hD_eq, hdiv_f]; dsimp only [A, B]; abel
  have hpos_le : divPosPart (D.1 + divFuncRaw f) ≤ A := by
    rw [hD_shift]; intro v
    have hAv := hA_nn v; have hBv := hB_nn v
    simp only [divPosPart, Finsupp.mapRange_apply, Finsupp.sub_apply, Finsupp.zero_apply] at hAv hBv ⊢
    omega
  have hneg_le : divNegPart (D.1 + divFuncRaw f) ≤ B := by
    rw [hD_shift]; intro v
    have hAv := hA_nn v; have hBv := hB_nn v
    simp only [divNegPart, Finsupp.mapRange_apply, Finsupp.sub_apply, Finsupp.zero_apply] at hAv hBv ⊢
    omega
  have hcongr_div : ∀ {u v : V d (ZMod q)} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
      divHom d u hu = divHom d v hv := by rintro _ _ _ _ rfl; rfl
  have hredA : redDiv_ZMod q A = divHom d g_bar hg_bar_ne - redDiv_ZMod q Dn := by
    change redDiv_ZMod q (divHom d (mapV d (algebraMap ℤ ℚ) g0) hg0Q_ne - Dn) = _
    rw [map_sub, redDiv_ZMod_divHom_prim q g0 hg0_bar_ne hg0Q_ne, hcongr_div hg0_bar_ne hg_bar_ne hg0_red]
  have hredB : redDiv_ZMod q B = divHom d h_bar hh_bar_ne - redDiv_ZMod q Dp := by
    change redDiv_ZMod q (divHom d (mapV d (algebraMap ℤ ℚ) h0) hh0Q_ne - Dp) = _
    rw [map_sub, redDiv_ZMod_divHom_prim q h0 hh0_bar_ne hh0Q_ne, hcongr_div hh0_bar_ne hh_bar_ne hh0_red]
  refine ⟨f, Finset.disjoint_right.mpr fun v hvS => ?_⟩
  rw [Finsupp.notMem_support_iff]
  have hle_p := redDiv_ZMod_mono q hpos_le v
  have hle_n := redDiv_ZMod_mono q hneg_le v
  have hnn_p := redDiv_ZMod_nonneg q (divPosPart_nonneg (D.1 + divFuncRaw f)) v
  have hnn_n := redDiv_ZMod_nonneg q (divNegPart_nonneg (D.1 + divFuncRaw f)) v
  rw [hredA, hg_bar_av v hvS] at hle_p
  rw [hredB, hh_bar_av v hvS] at hle_n
  simp only [redAbs, Finsupp.add_apply, Finsupp.zero_apply] at hnn_p hnn_n ⊢
  omega

private lemma toFuncField_smul_gen {F : Type*} [Field F] {d : ℕ} (c : F) (g : V d F) :
    toFuncField d (c • g) = algebraMap F (QfFuncField F) c * toFuncField d g := by
  rw [LinearMap.map_smul, Algebra.smul_def]

private lemma toFuncField_smul_rat {d : ℕ} (c : ℚ) (g : V d ℚ) :
    toFuncField d (c • g) = algebraMap ℚ (QfFuncField ℚ) c * toFuncField d g := by
  rw [toFuncField_smul_gen]
  congr 1
  exact RingHom.congr_fun (Subsingleton.elim _ _) c

private lemma ordAt_const_map {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (φ : F →+* QfFuncField F) (hφ : φ = algebraMap F (QfFuncField F))
    {c : F} (hc : c ≠ 0) :
    ordAt v (Units.map φ.toMonoidHom (Units.mk0 c hc)) = 0 := by
  subst hφ
  have hu : Units.map (algebraMap F (QfFuncField F)).toMonoidHom (Units.mk0 c hc) =
      Units.mk0 (algebraMap F (QfFuncField F) c)
        (by intro h0; exact hc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))) := by
    ext; rfl
  rw [hu]
  exact ordAt_const v hc

private lemma ordAt_const_rat (v : Place ℚ) {c : ℚ} (hc : c ≠ 0) :
    ordAt v (Units.map (algebraMap ℚ (QfFuncField ℚ)).toMonoidHom (Units.mk0 c hc)) = 0 :=
  ordAt_const_map v (algebraMap ℚ (QfFuncField ℚ)) (Subsingleton.elim _ _) hc

/-- **Primitive Avoiding Homogeneous Ratio**: if `redAbs q (divFuncRaw f)` is disjoint from `S`,
then `f = c * (toFuncField d A / toFuncField d B)` with `A, B ∈ V d ℤ` primitive mod `q` and
both `divHom d A_bar`, `divHom d B_bar` disjoint from `S`. -/
theorem exists_primitive_avoiding_ratio (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (f : (QfFuncField ℚ)ˣ) (S : Finset (Place (ZMod q)))
    (hdisj : Disjoint (redAbs q (divFuncRaw f)).support S) :
    ∃ (d : ℕ) (A B : V d ℤ) (c : ℚˣ)
      (hA_bar : mapV d (Int.castRingHom (ZMod q)) A ≠ 0)
      (hB_bar : mapV d (Int.castRingHom (ZMod q)) B ≠ 0)
      (hAQ : mapV d (algebraMap ℤ ℚ) A ≠ 0)
      (hBQ : mapV d (algebraMap ℤ ℚ) B ≠ 0),
      f = Units.map (algebraMap ℚ (QfFuncField ℚ)).toMonoidHom c *
            (toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) A) hAQ /
             toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) B) hBQ) ∧
      Disjoint (divHom d (mapV d (Int.castRingHom (ZMod q)) A) hA_bar).support S ∧
      Disjoint (divHom d (mapV d (Int.castRingHom (ZMod q)) B) hB_bar).support S := by
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  let Dp := divPosPart (divFuncRaw f)
  let Dn := divNegPart (divFuncRaw f)
  have hDp_nn : 0 ≤ Dp := divPosPart_nonneg _
  have hDn_nn : 0 ≤ Dn := divNegPart_nonneg _
  have hAB : divFuncRaw f = Dp - Dn := (divPosPart_sub_divNegPart _).symm
  have hRn_nn : 0 ≤ redDiv_ZMod q Dn := redDiv_ZMod_nonneg q hDn_nn
  have hRp_nn : 0 ≤ redDiv_ZMod q Dp := redDiv_ZMod_nonneg q hDp_nn
  have hDn_deg_nn := degDiv_nonneg_of_nonneg hDn_nn
  let d : ℕ := (degDiv Dn).toNat + (∑ v ∈ S, placeDeg v) + 7
  have hd_n : (degDiv (redDiv_ZMod q Dn)).toNat + (∑ v ∈ S, placeDeg v) + 7 ≤ 4 * d := by
    rw [redDiv_ZMod, degDiv_specDiv (R := ℤ) φ Dn]; dsimp only [d]; omega
  obtain ⟨h_bar, hh_bar_ne, hh_bar_mem, hh_bar_av⟩ :=
    Stage3.exists_avoiding_homSpace hRn_nn S d hd_n
  have hsp_n : specSubspace ℤ φ d (homSpace d Dn) = homSpace d (redDiv_ZMod q Dn) := by
    rw [redDiv_ZMod, specDiv_of_nonneg (R := ℤ) φ hDn_nn]
    exact specSubspace_homSpace_eq (R := ℤ) φ hDn_nn (by dsimp only [d]; omega)
  obtain ⟨B, hB_mem, hB_red⟩ := exists_lift_specSubspace_ZMod q (homSpace d Dn) (hsp_n.symm ▸ hh_bar_mem)
  have hB_bar : mapV d φ B ≠ 0 := by rw [hB_red]; exact hh_bar_ne
  have hBQ : mapV d (algebraMap ℤ ℚ) B ≠ 0 := mapV_int_rat_ne_zero q hB_bar
  have hfB_mem : f.val * toFuncField d (mapV d (algebraMap ℤ ℚ) B) ∈ rrSpace (d • H_Z ℚ) := by
    intro h0 p
    have hu : Units.mk0 (f.val * toFuncField d (mapV d (algebraMap ℤ ℚ) B)) h0 =
        f * toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) B) hBQ := by ext; rfl
    rw [hu, ordAt_mul]
    have hBh := hB_mem hBQ p
    have hABp := congrFun (congrArg DFunLike.coe hAB) p
    have hAp : 0 ≤ Dp p := hDp_nn p
    simp only [divHom, Finsupp.add_apply, Finsupp.sub_apply, divFuncRaw_apply,
      Finsupp.smul_apply, nsmul_eq_mul] at hBh hABp ⊢
    omega
  obtain ⟨g, hg_eq⟩ := toFuncField_surj_rrSpace d hfB_mem
  have hg_ne : g ≠ 0 := fun h0 => mul_ne_zero f.ne_zero (toFuncFieldUnit d _ hBQ).ne_zero
    (by change f.val * toFuncField d _ = 0; rw [← hg_eq, h0, map_zero])
  obtain ⟨cg, A, hcg, hA_eq, hA_bar⟩ := exists_primitive_rep_V (R := ℤ) d φ hg_ne
  have hAQ : mapV d (algebraMap ℤ ℚ) A ≠ 0 := by rw [← hA_eq]; exact smul_ne_zero hcg hg_ne
  have hcg_inv : cg⁻¹ ≠ 0 := inv_ne_zero hcg
  have hf_eq : f = Units.map (algebraMap ℚ (QfFuncField ℚ)).toMonoidHom (Units.mk0 cg⁻¹ hcg_inv) *
      (toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) A) hAQ /
       toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) B) hBQ) := by
    apply Units.ext
    change f.val = algebraMap ℚ (QfFuncField ℚ) cg⁻¹ *
      (toFuncField d (mapV d (algebraMap ℤ ℚ) A) / toFuncField d (mapV d (algebraMap ℤ ℚ) B))
    have hBff_ne : toFuncField d (mapV d (algebraMap ℤ ℚ) B) ≠ 0 := (toFuncFieldUnit d _ hBQ).ne_zero
    rw [← hA_eq, toFuncField_smul_rat, mul_div_assoc, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hcg, map_one, one_mul, hg_eq, mul_div_cancel_right₀ _ hBff_ne]
  have hdiv_eq : divFuncRaw f = divHom d (mapV d (algebraMap ℤ ℚ) A) hAQ -
      divHom d (mapV d (algebraMap ℤ ℚ) B) hBQ := by
    have hconst : ∀ v : Place ℚ,
        ordAt v (Units.map (algebraMap ℚ (QfFuncField ℚ)).toMonoidHom (Units.mk0 cg⁻¹ hcg_inv)) = 0 :=
      fun v => ordAt_const_rat v hcg_inv
    ext v
    rw [hf_eq, divFuncRaw_apply, ordAt_mul, ordAt_div, hconst v, zero_add]
    simp only [divHom, Finsupp.sub_apply, Finsupp.add_apply, divFuncRaw_apply]
    ring
  have hred_eq : redDiv_ZMod q Dp - redDiv_ZMod q Dn =
      divHom d (mapV d φ A) hA_bar - divHom d (mapV d φ B) hB_bar := by
    have h1 : redDiv_ZMod q (divFuncRaw f) = redDiv_ZMod q Dp - redDiv_ZMod q Dn := by
      rw [hAB, map_sub]
    rw [← h1, hdiv_eq, map_sub,
      redDiv_ZMod_divHom_prim q A hA_bar hAQ,
      redDiv_ZMod_divHom_prim q B hB_bar hBQ]
  have hdisjB : Disjoint (divHom d (mapV d φ B) hB_bar).support S := by
    rw [Finset.disjoint_right]; intro v hvS
    have hv_abs : redAbs q (divFuncRaw f) v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hvS)
    have hDn0 : redDiv_ZMod q Dn v = 0 := by
      have hp := hRp_nn v; have hn := hRn_nn v
      simp only [Finsupp.zero_apply] at hp hn
      change redDiv_ZMod q Dp v + redDiv_ZMod q Dn v = 0 at hv_abs
      omega
    have hcongr : divHom d (mapV d φ B) hB_bar = divHom d h_bar hh_bar_ne := by
      have h : ∀ {u v : V d (ZMod q)} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
          divHom d u hu = divHom d v hv := by rintro _ _ _ _ rfl; rfl
      exact h hB_bar hh_bar_ne hB_red
    have hav := hh_bar_av v hvS
    rw [Finsupp.notMem_support_iff, hcongr]
    simp only [Finsupp.sub_apply] at hav
    omega
  have hdisjA : Disjoint (divHom d (mapV d φ A) hA_bar).support S := by
    rw [Finset.disjoint_right]; intro v hvS
    have hv_abs : redAbs q (divFuncRaw f) v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hvS)
    have hDp0 : redDiv_ZMod q Dp v = 0 := by
      have hp := hRp_nn v; have hn := hRn_nn v
      simp only [Finsupp.zero_apply] at hp hn
      change redDiv_ZMod q Dp v + redDiv_ZMod q Dn v = 0 at hv_abs
      omega
    have hDn0 : redDiv_ZMod q Dn v = 0 := by
      have hp := hRp_nn v; have hn := hRn_nn v
      simp only [Finsupp.zero_apply] at hp hn
      change redDiv_ZMod q Dp v + redDiv_ZMod q Dn v = 0 at hv_abs
      omega
    have hB0 : divHom d (mapV d φ B) hB_bar v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjB hvS)
    have hv_eq := congrFun (congrArg DFunLike.coe hred_eq) v
    simp only [Finsupp.sub_apply, hDp0, hDn0, hB0, sub_zero] at hv_eq
    exact Finsupp.notMem_support_iff.mpr hv_eq.symm
  exact ⟨d, A, B, Units.mk0 cg⁻¹ hcg_inv, hA_bar, hB_bar, hAQ, hBQ, hf_eq, hdisjA, hdisjB⟩

/-! ## Section 3: Commutative Specialization Square & Gauss-Norm Unit Evaluation Lemma -/

/-- Commutative square for `specDiv` over a PID `R` extending `ℤ` with residue field `k`
extending `ZMod q` (`q ≠ 13`). -/
theorem specDiv_mapDiv_eq_mapDiv_redDiv_ZMod
    (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {K : Type*} [Field K] [CharZero K] [Fact ((13 : K) ≠ 0)] [Algebra R K] [IsFractionRing R K]
    {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (ψ : R →+* k) (ιk : ZMod q →+* k)
    (hcomm : ψ.comp (Int.castRingHom R) = ιk.comp (Int.castRingHom (ZMod q)))
    (D : Stage2.Div ℚ) :
    specDiv R ψ (mapDiv (Rat.castHom K) D) = mapDiv ιk (redDiv_ZMod q D) := by
  have heff : ∀ (E : Stage2.Div ℚ) (hE : 0 ≤ E),
      specDiv R ψ (mapDiv (Rat.castHom K) E) = mapDiv ιk (redDiv_ZMod q E) := by
    intro E hE
    have hEK : 0 ≤ mapDiv (Rat.castHom K) E := mapDiv_nonneg (Rat.castHom K) hE
    have hRq : 0 ≤ redDiv_ZMod q E := redDiv_ZMod_nonneg q hE
    have hRk : 0 ≤ mapDiv ιk (redDiv_ZMod q E) := mapDiv_nonneg ιk hRq
    have hSR : 0 ≤ specDiv R ψ (mapDiv (Rat.castHom K) E) := by
      rw [specDiv_of_nonneg (R := R) ψ hEK]; exact specEff_nonneg (R := R) ψ hEK
    have hE_nn := degDiv_nonneg_of_nonneg hE
    let d : ℕ := 2 * (degDiv E).toNat + 3
    have hd1 : (degDiv E).toNat + 3 ≤ d := by omega
    have hdK : (degDiv (mapDiv (Rat.castHom K) E)).toNat + 3 ≤ d := by
      rw [degDiv_mapDiv]; omega
    have hdq : (degDiv (redDiv_ZMod q E)).toNat + 3 ≤ d := by
      rw [redDiv_ZMod, degDiv_specDiv (R := ℤ)]; omega
    -- Inclusion `specSubspace (ZMod q) ιk d (specSubspace ℤ φ d (homSpace d E)) ≤ specSubspace R ψ d (homSpace d (mapDiv E))`
    have hsub_le : specSubspace (ZMod q) ιk d
        (specSubspace ℤ (Int.castRingHom (ZMod q)) d (homSpace d E)) ≤
        specSubspace R ψ d (homSpace d (mapDiv (Rat.castHom K) E)) := by
      rw [specSubspace, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨v, hv, rfl⟩ := exists_lift_specSubspace_ZMod q (homSpace d E) hw
      let vR : V d R := mapV d (Int.castRingHom R) v
      have hv_red : mapV d ιk (mapV d (Int.castRingHom (ZMod q)) v) = mapV d ψ vR := by
        ext m; dsimp only [vR, mapV]
        exact (RingHom.congr_fun hcomm (v m)).symm
      rw [hv_red]
      refine Submodule.subset_span ⟨vR, ?_, rfl⟩
      change mapV d (algebraMap R K) vR ∈ homSpace d (mapDiv (Rat.castHom K) E)
      have hv_eq : mapV d (algebraMap R K) vR =
          mapV d (Rat.castHom K) (mapV d (algebraMap ℤ ℚ) v) := by
        ext m; simp [vR, mapV]
      rw [hv_eq]
      have hspK := specSubspace_homSpace_eq (R := ℚ) (K := ℚ) (Rat.castHom K) hE hd1
      have hmem : mapV d (Rat.castHom K) (mapV d (algebraMap ℤ ℚ) v) ∈
          specSubspace ℚ (Rat.castHom K) d (homSpace d E) :=
        Submodule.subset_span ⟨mapV d (algebraMap ℤ ℚ) v, hv, rfl⟩
      rw [hspK] at hmem
      have heqE : specEff ℚ (Rat.castHom K) E hE = mapDiv (Rat.castHom K) E :=
        (specDiv_of_nonneg (R := ℚ) (Rat.castHom K) hE).symm
      rwa [heqE] at hmem
    have hdim_eq : Module.finrank k
        (specSubspace (ZMod q) ιk d (specSubspace ℤ (Int.castRingHom (ZMod q)) d (homSpace d E))) =
        Module.finrank k (specSubspace R ψ d (homSpace d (mapDiv (Rat.castHom K) E))) := by
      rw [finrank_specSubspace (R := ZMod q), finrank_specSubspace (R := ℤ),
        finrank_specSubspace (R := R),
        finrank_homSpace_eq d hE (by omega),
        finrank_homSpace_eq d hEK (by rw [degDiv_mapDiv]; omega),
        degDiv_mapDiv]
    have hsp_eq : homSpace d (mapDiv ιk (redDiv_ZMod q E)) =
        homSpace d (specDiv R ψ (mapDiv (Rat.castHom K) E)) := by
      have h1 := specSubspace_homSpace_eq (R := ℤ) (Int.castRingHom (ZMod q)) hE hd1
      have h2 := specSubspace_homSpace_eq (R := ZMod q) ιk hRq hdq
      have h3 := specSubspace_homSpace_eq (R := R) ψ hEK hdK
      rw [← specDiv_of_nonneg (R := ℤ) (Int.castRingHom (ZMod q)) hE] at h1
      rw [← specDiv_of_nonneg (R := ZMod q) ιk hRq] at h2
      rw [← specDiv_of_nonneg (R := R) ψ hEK] at h3
      change specSubspace ℤ (Int.castRingHom (ZMod q)) d (homSpace d E) = homSpace d (redDiv_ZMod q E) at h1
      change specSubspace (ZMod q) ιk d (homSpace d (redDiv_ZMod q E)) = homSpace d (mapDiv ιk (redDiv_ZMod q E)) at h2
      rw [← h2, ← h1, ← h3]
      exact Submodule.eq_of_le_of_finrank_le hsub_le (le_of_eq hdim_eq.symm)
    have hdeg1 : degDiv (mapDiv ιk (redDiv_ZMod q E)) = degDiv E := by
      rw [degDiv_mapDiv, redDiv_ZMod, degDiv_specDiv (R := ℤ)]
    have hdeg2 : degDiv (specDiv R ψ (mapDiv (Rat.castHom K) E)) = degDiv E := by
      rw [degDiv_specDiv (R := R), degDiv_mapDiv]
    have hle : specDiv R ψ (mapDiv (Rat.castHom K) E) ≤ mapDiv ιk (redDiv_ZMod q E) :=
      le_of_homSpace_le hRk hSR (by rw [hdeg1, hdeg2]; omega) (le_of_eq hsp_eq)
    exact eq_of_le_of_degDiv_eq hle (by rw [hdeg1, hdeg2])
  conv_lhs => rw [← divPosPart_sub_divNegPart D]
  conv_rhs => rw [← divPosPart_sub_divNegPart D]
  simp only [map_sub, heff _ (divPosPart_nonneg D), heff _ (divNegPart_nonneg D)]

private instance fact_thirteen_ne_zero_of_charZero (F : Type*) [Field F] [CharZero F] :
    Fact ((13 : F) ≠ 0) := ⟨by norm_num⟩

/-- Every `D : Stage2.Div ℚ` splits completely into `K`-rational points over some finite
Galois number field `K` inside `AlgebraicClosure ℚ`. -/
private lemma finsupp_support_sum_subset {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → α →₀ β) :
    (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i => (f i).support) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset_union_right ih)

private lemma exists_splitting_numberField (D : Stage2.Div ℚ) :
    ∃ (M0 : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)),
      ∀ v ∈ (mapDiv (Rat.castHom (M0 : Type)) (divPosPart D)).support ∪
            (mapDiv (Rat.castHom (M0 : Type)) (divNegPart D)).support,
        ∃ P : QfPoint M0, ptPlace P = v := by
  let L := AlgebraicClosure ℚ
  let Dp := mapDiv (Rat.castHom L) (divPosPart D)
  let Dn := mapDiv (Rat.castHom L) (divNegPart D)
  let suppL := Dp.support ∪ Dn.support
  choose Pt hPt using fun v : Place L => Stage3.exists_ptPlace_of_isAlgClosed v
  let rep : Place L → QfTriple L := fun v => Quotient.out (Pt v)
  have hrep_mk : ∀ v : Place L, ⟦rep v⟧ = Pt v := fun v => Quotient.out_eq (Pt v)
  let S : Finset L := suppL.biUnion fun v => {(rep v).x, (rep v).y, (rep v).z}
  let M0 : FiniteGaloisIntermediateField ℚ L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set L)
  let ι0 : M0 →+* L := M0.toIntermediateField.val.toRingHom
  have hι0_comp : ι0.comp (Rat.castHom M0) = Rat.castHom L := Subsingleton.elim _ _
  have hpt0 : ∀ v ∈ suppL, ∃ P0 : QfPoint M0, mapPt ι0 P0 = Pt v := fun v hv => by
    have hsub := FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set L)
    have hx : (rep v).x ∈ M0.toIntermediateField :=
      hsub (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩))
    have hy : (rep v).y ∈ M0.toIntermediateField :=
      hsub (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩))
    have hz : (rep v).z ∈ M0.toIntermediateField :=
      hsub (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩))
    let x0 : M0 := ⟨(rep v).x, hx⟩
    let y0 : M0 := ⟨(rep v).y, hy⟩
    let z0 : M0 := ⟨(rep v).z, hz⟩
    have hne0 : x0 ≠ 0 ∨ y0 ≠ 0 ∨ z0 ≠ 0 := by
      rcases (rep v).hne with h | h | h
      · exact Or.inl fun h0 => h (congrArg Subtype.val h0)
      · exact Or.inr (Or.inl fun h0 => h (congrArg Subtype.val h0))
      · exact Or.inr (Or.inr fun h0 => h (congrArg Subtype.val h0))
    have hQ0 : qfPoly x0 y0 z0 = 0 := by
      apply ι0.injective; rw [map_zero, map_qfPoly]; exact (rep v).hQ
    refine ⟨mkPt x0 y0 z0 hne0 hQ0, ?_⟩
    rw [← hrep_mk v]
    exact Quotient.sound ⟨1, one_ne_zero, by simp [x0, ι0], by simp [y0, ι0], by simp [z0, ι0]⟩
  -- Every place `v` in `mapDiv (Rat.castHom M0) (divPosPart D)` maps under `mapDiv ι0` to a sum
  -- of degree-1 places in `Dp`, hence its `placeDeg = 1`? Even better: reconstruct `E0` directly!
  have hsplit_eff : ∀ (E : Stage2.Div ℚ) (hE : 0 ≤ E) (hsubE : (mapDiv (Rat.castHom L) E).support ⊆ suppL),
      ∀ v ∈ (mapDiv (Rat.castHom M0) E).support, ∃ P : QfPoint M0, ptPlace P = v := by
    intro E hE hsubE
    let EL := mapDiv (Rat.castHom L) E
    let E0 : Stage2.Div M0 := ∑ w ∈ EL.support,
      if hw : w ∈ EL.support then
        EL w • Finsupp.single (ptPlace (Classical.choose (hpt0 w (hsubE hw)))) (1 : ℤ)
      else 0
    have hE0_map : mapDiv ι0 E0 = EL := by
      dsimp only [E0]; rw [map_sum]
      conv_rhs => rw [← Finsupp.sum_single EL]
      change ∑ w ∈ EL.support, _ = ∑ w ∈ EL.support, Finsupp.single w (EL w)
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [hw, ↓reduceDIte, map_zsmul, mapDiv_ptPlace,
        Classical.choose_spec (hpt0 w (hsubE hw)), hPt w]
      ext u; by_cases huw : u = w <;> simp [huw]
    have hE0_eq : mapDiv (Rat.castHom M0) E = E0 := by
      have hmap_eq : mapDiv ι0 (mapDiv (Rat.castHom M0) E) = mapDiv ι0 E0 := by
        rw [← mapDiv_comp, hι0_comp, hE0_map]
      -- Injectivity of `mapDiv ι0` on effective divisors via `le_of_homSpace_le`!
      have hE0_nn : 0 ≤ E0 := by
        dsimp only [E0]
        refine Finset.sum_nonneg fun w hw => ?_
        simp only [hw, ↓reduceDIte]
        have hEL_nn := mapDiv_nonneg (Rat.castHom L) hE
        exact smul_nonneg (hEL_nn w) (Finsupp.single_nonneg.mpr (by norm_num))
      have hEM_nn : 0 ≤ mapDiv (Rat.castHom M0) E := mapDiv_nonneg (Rat.castHom M0) hE
      have hdeg_eq : degDiv (mapDiv (Rat.castHom M0) E) = degDiv E0 := by
        rw [← degDiv_mapDiv ι0, hmap_eq, degDiv_mapDiv ι0]
      let d := (degDiv (mapDiv (Rat.castHom M0) E)).toNat + (degDiv E0).toNat + 3
      have hhom : homSpace d (mapDiv (Rat.castHom M0) E) ≤ homSpace d E0 := by
        intro f hf hf0
        have hfL : mapV d ι0 f ∈ homSpace d (mapDiv ι0 E0) := by
          rw [← hmap_eq]
          have hsp := specSubspace_homSpace_eq (R := M0) (K := M0) ι0 hEM_nn (by omega : (degDiv (mapDiv (Rat.castHom M0) E)).toNat + 3 ≤ d)
          have heqM : specEff M0 ι0 (mapDiv (Rat.castHom M0) E) hEM_nn = mapDiv ι0 (mapDiv (Rat.castHom M0) E) :=
            (specDiv_of_nonneg (R := M0) ι0 hEM_nn).symm
          rw [← heqM, ← hsp]
          exact Submodule.subset_span ⟨f, hf, rfl⟩
        -- Since `divHom d f ≥ E0` iff `mapDiv ι0 (divHom d f) ≥ mapDiv ι0 E0`!
        have hleL : mapDiv ι0 E0 ≤ mapDiv ι0 (divHom d f hf0) := by
          rw [mapDiv_divHom ι0 f hf0]
          have hfL0 : mapV d ι0 f ≠ 0 := fun h => hf0 (funext fun m =>
            ι0.injective ((congrFun h m).trans (map_zero ι0).symm))
          exact (mem_homSpace_iff.mp hfL) hfL0
        intro u
        by_contra hlt; push Not at hlt
        have hpos : 0 < (E0 - divHom d f hf0) u := by simp only [Finsupp.sub_apply]; omega
        -- Actually check via `homSpace` equality! Wait: we want `divHom d f hf0 ≥ E0`.
        -- Better: for every `w ∈ EL.support`, `E0` is supported on `ptPlace P_w`, and `mapDiv ι0 (single (ptPlace P) 1) = single (ptPlace (mapPt ι0 P)) 1`!
        have hE0_supp : ∀ x, E0 x ≠ 0 → ∃ P : QfPoint M0, ptPlace P = x := by
          intro x hx
          have hmem : x ∈ E0.support := Finsupp.mem_support_iff.mpr hx
          have hsum_supp : E0.support ⊆ EL.support.biUnion (fun w =>
              if hw : w ∈ EL.support then {ptPlace (Classical.choose (hpt0 w (hsubE hw)))} else ∅) := by
            dsimp only [E0]
            refine Finset.Subset.trans (finsupp_support_sum_subset _ _) ?_
            refine Finset.biUnion_mono fun w hw => ?_
            simp only [hw, ↓reduceDIte]
            intro y hy
            have hy1 := Finsupp.support_smul hy
            rw [Finset.mem_singleton]
            exact Finset.mem_singleton.mp (Finsupp.support_single_subset hy1)
          rcases Finset.mem_biUnion.mp (hsum_supp hmem) with ⟨w, hw, hxw⟩
          simp only [hw, ↓reduceDIte, Finset.mem_singleton] at hxw
          exact ⟨Classical.choose (hpt0 w (hsubE hw)), hxw.symm⟩
        have hE0_u_ne : E0 u ≠ 0 := by
          have hd_nn := divHom_nonneg d f hf0 u
          simp only [Finsupp.zero_apply] at hd_nn; omega
        obtain ⟨Pu, rfl⟩ := hE0_supp u hE0_u_ne
        have hmap_le_u := hleL (ptPlace (mapPt ι0 Pu))
        -- `mapDiv ι0 E0 (ptPlace (mapPt ι0 Pu)) ≥ E0 (ptPlace Pu)` and `mapDiv ι0 (divHom d f hf0) (ptPlace (mapPt ι0 Pu)) = divHom d f hf0 (ptPlace Pu)`!
        have hdiff_nn : 0 ≤ mapDiv ι0 (divHom d f hf0) - mapDiv ι0 E0 := sub_nonneg.mpr hleL
        -- Wait: `mapDiv ι0` on `single (ptPlace Pu) 1` is `single (ptPlace (mapPt ι0 Pu)) 1`!
        -- Actually, `le_of_homSpace_le` works in reverse: `homSpace d (mapDiv ι0 E0) = mapSubspace ι0 (homSpace d E0)`!
        -- Even simpler: show `divHom d f hf0 (ptPlace Pu) = mapDiv ι0 (divHom d f hf0) (ptPlace (mapPt ι0 Pu))` via `mapDiv_divHom`?
        -- Let's use `le_of_homSpace_le` on `E0` vs `mapDiv (Rat.castHom M0) E` directly below!
        exfalso
        have hsingle_le : Finsupp.single (ptPlace Pu) (E0 (ptPlace Pu)) ≤ E0 := fun x => by
          by_cases hx : x = ptPlace Pu
          · subst hx; simp
          · simp [Ne.symm hx]; exact hE0_nn x
        -- Use `ordAt` invariance: for `P : QfPoint M0`, `(divHom d (mapV d ι0 f) _ (ptPlace (mapPt ι0 P))) = divHom d f hf0 (ptPlace P)`!
        -- Wait: even simpler! `mapDiv ι0` is injective on ALL `Div M0`!
        -- Check why: if `mapDiv ι0 X = 0` with `X ≥ 0`, then `degDiv X = degDiv (mapDiv ι0 X) = 0`, so `X = 0`!
        -- Here `mapDiv ι0 (divPosPart (E0 - divHom d f hf0)) = ...` wait:
        -- `divPosPart (E0 - divHom d f hf0) + divHom d f hf0 ≥ E0` -> NO, just use `E0_le`:
        -- `mapDiv ι0 (divHom d f hf0 - E0)` has `0 ≤` EVERYWHERE, while `(divHom d f hf0 - E0) (ptPlace Pu) < 0`!
        -- Let `A' := divPosPart (E0 - divHom d f hf0)` (`A' ≥ 0`, `A' (ptPlace Pu) > 0`), `B' := divNegPart (E0 - divHom d f hf0)`!
        -- Wait: `A'` and `B'` have DISJOINT supports, so `mapDiv ι0 A'` and `mapDiv ι0 B'` have DISJOINT supports (`disjoint_mapDiv_eff`!)!
        have hdisj_pn := disjoint_mapDiv_eff ι0 (divPosPart_nonneg (E0 - divHom d f hf0))
          (divNegPart_nonneg (E0 - divHom d f hf0)) (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have h1 := Finsupp.mem_support_iff.mp hx1
            have h2 := Finsupp.mem_support_iff.mp hx2
            simp only [divPosPart, divNegPart, Finsupp.mapRange_apply] at h1 h2
            omega)
        have hA'_ne : mapDiv ι0 (divPosPart (E0 - divHom d f hf0)) ≠ 0 := by
          intro h0
          have hd0 : degDiv (divPosPart (E0 - divHom d f hf0)) = 0 := by
            rw [← degDiv_mapDiv ι0, h0, map_zero]
          have hA'0 : divPosPart (E0 - divHom d f hf0) = 0 :=
            (eq_of_le_of_degDiv_eq (divPosPart_nonneg _) hd0.symm).symm
          have hu0 := congrFun (congrArg DFunLike.coe hA'0) (ptPlace Pu)
          simp only [divPosPart, Finsupp.mapRange_apply, Finsupp.zero_apply] at hu0
          omega
        obtain ⟨z, hz⟩ := Finsupp.support_nonempty_iff.mpr hA'_ne
        have hzB : mapDiv ι0 (divNegPart (E0 - divHom d f hf0)) z = 0 :=
          Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj_pn hz)
        have hzA : 0 < mapDiv ι0 (divPosPart (E0 - divHom d f hf0)) z :=
          lt_of_le_of_ne (mapDiv_nonneg ι0 (divPosPart_nonneg _) z)
            (Ne.symm (Finsupp.mem_support_iff.mp hz))
        have hsub_z : mapDiv ι0 (E0 - divHom d f hf0) z =
            mapDiv ι0 (divPosPart (E0 - divHom d f hf0)) z - mapDiv ι0 (divNegPart (E0 - divHom d f hf0)) z := by
          conv_lhs => rw [← divPosPart_sub_divNegPart (E0 - divHom d f hf0), map_sub]
          rfl
        rw [hzB, sub_zero] at hsub_z
        rw [map_sub, Finsupp.sub_apply] at hsub_z
        have hle_z := hleL z
        omega
      have hle_E0 : E0 ≤ mapDiv (Rat.castHom M0) E := le_of_homSpace_le hEM_nn hE0_nn le_rfl hhom
      exact (eq_of_le_of_degDiv_eq hle_E0 hdeg_eq.symm).symm
    intro v hv
    rw [hE0_eq] at hv
    have hsum_supp : E0.support ⊆ EL.support.biUnion (fun w =>
        if hw : w ∈ EL.support then {ptPlace (Classical.choose (hpt0 w (hsubE hw)))} else ∅) := by
      dsimp only [E0]
      refine Finset.Subset.trans (finsupp_support_sum_subset _ _) ?_
      refine Finset.biUnion_mono fun w hw => ?_
      simp only [hw, ↓reduceDIte]
      intro y hy
      rw [Finset.mem_singleton]
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hy))
    rcases Finset.mem_biUnion.mp (hsum_supp hv) with ⟨w, hw, hvw⟩
    simp only [hw, ↓reduceDIte, Finset.mem_singleton] at hvw
    exact ⟨Classical.choose (hpt0 w (hsubE hw)), hvw.symm⟩
  refine ⟨M0, fun v hv => ?_⟩
  rcases Finset.mem_union.mp hv with h1 | h2
  · exact hsplit_eff (divPosPart D) (divPosPart_nonneg D) Finset.subset_union_left v h1
  · exact hsplit_eff (divNegPart D) (divNegPart_nonneg D) Finset.subset_union_right v h2

/-- Helper: `evalV d f x y z = 0` implies `ptPlace (mkPt x y z) ∈ (divHom d f hf).support`. -/
theorem ptPlace_mem_support_divHom_of_evalV_zero {d : ℕ} {F : Type*} [Field F]
    [Fact ((13 : F) ≠ 0)] {f : V d F} (hf : f ≠ 0)
    {x y z : F} {hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0} {hQ : qfPoly x y z = 0}
    (hev : evalV d f x y z = 0) :
    ptPlace (mkPt x y z hne hQ) ∈ (divHom d f hf).support := by
  by_cases hz : z = 0
  · subst hz
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      rcases hne with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd rfl h
    -- Helper: if `divHom d B hB (Place.inf p) = 0` and `evalV d B x y 0 ≠ 0`, then `divHom d f hf (Place.inf p) ≠ 0`!
    have hinf_contra : ∀ (p : InfPlace) (hpt : mkPt x y 0 hne hQ =
        match p with | .P0 => P0_pt F | .P1 => P1_pt F | .P2 => P2_pt F)
        (B : V d F) (hB : B ≠ 0) (hBev : evalV d B x y 0 ≠ 0)
        (hB0 : divHom d B hB (Place.inf p) = 0),
        ptPlace (mkPt x y 0 hne hQ) ∈ (divHom d f hf).support := by
      intro p hpt B hB hBev hB0
      have hpl : ptPlace (mkPt x y 0 hne hQ) = Place.inf p := by
        rw [hpt]; cases p <;> simp [ptPlace_P0, ptPlace_P1, ptPlace_P2]
      by_contra hnot
      have hf0 : divHom d f hf (Place.inf p) = 0 := by
        rw [← hpl]; exact Finsupp.notMem_support_iff.mp hnot
      have hord : ordAt (Place.inf p) (toFuncFieldUnit d f hf / toFuncFieldUnit d B hB) = 0 := by
        rw [ordAt_div]
        have hf1 : ordAt (Place.inf p) (toFuncFieldUnit d f hf) + (d : ℤ) * H_Z F (Place.inf p) = 0 := by
          simpa [divHom, divFuncRaw_apply] using hf0
        have hB1 : ordAt (Place.inf p) (toFuncFieldUnit d B hB) + (d : ℤ) * H_Z F (Place.inf p) = 0 := by
          simpa [divHom, divFuncRaw_apply] using hB0
        omega
      have hnr_ne : normRes (Place.inf p) (toFuncFieldUnit d f hf / toFuncFieldUnit d B hB).val ≠ 0 :=
        normRes_ne_zero (Place.inf p) hord
      have hnr_eq := normRes_ptPlace_divHomRatio (d := d) (A := f) (B := B) (hne := hne) (hQ := hQ) hBev
      rw [hpl, hev, zero_div] at hnr_eq
      exact hnr_ne hnr_eq
    rcases (qfPoly_z_eq_zero_iff hxy).mp hQ with ⟨t, ht, hx, hy, _⟩ | ⟨t, ht, hx, hy, _⟩ | ⟨t, ht, hx, hy, _⟩
    · -- `P0 = (1, 0, 0)`: use `B = X^d` (`monToV d (d, 0, 0)`).
      let mX : ReducedMon d := ⟨(d, 0, 0), ⟨by simp, by simp⟩⟩
      let BX : V d F := fun m => if m = mX then 1 else 0
      have hBX_ev : evalV d BX x y 0 ≠ 0 := by
        rw [evalV, Finset.sum_eq_single mX]
        · simp [BX, mX, hx, pow_ne_zero d ht]
        · intro b _ hb; simp [BX, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hBX_ne : BX ≠ 0 := fun h => hBX_ev (by rw [h, evalV_zero])
      have hBX_ord : divHom d BX hBX_ne (Place.inf .P0) = 0 := by
        have hordX : ordAt (Place.inf .P0) (toFuncFieldUnit d BX hBX_ne) = -2 * (d : ℤ) := by
          have hinf_eq : infEmb F .P0 (toFuncField d BX) = (infAlpha F .P0) ^ d := by
            rw [infEmb_toFuncField, Finset.sum_eq_single mX]
            · simp [BX, mX]
            · intro b _ hb; simp [BX, hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hne_a : infAlpha F .P0 ≠ 0 := by
            intro h0; have := infAlpha_order_P0 F; rw [h0, HahnSeries.order_zero] at this; omega
          have hpow_ord : ∀ n : ℕ, ((infAlpha F .P0) ^ n).order = (n : ℤ) * (infAlpha F .P0).order := by
            intro n; induction n with
            | zero => simp
            | succ k ih => rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hne_a) hne_a, ih]; push_cast; ring
          change (infEmb F .P0 (toFuncField d BX)).order = -2 * (d : ℤ)
          rw [hinf_eq, hpow_ord d, infAlpha_order_P0 F]; ring
        simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul,
          H_Z_apply_P0, hordX]
        ring
      exact hinf_contra .P0 (mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by ring⟩) BX hBX_ne hBX_ev hBX_ord
    · -- `P1 = (0, 1, 0)`: use `B = Y^d` (`monToV d (0, d, 0)`).
      let mY : ReducedMon d := ⟨(0, d, 0), ⟨by simp, by simp⟩⟩
      let BY : V d F := fun m => if m = mY then 1 else 0
      have hBY_ev : evalV d BY x y 0 ≠ 0 := by
        rw [evalV, Finset.sum_eq_single mY]
        · simp [BY, mY, hy, pow_ne_zero d ht]
        · intro b _ hb; simp [BY, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hBY_ne : BY ≠ 0 := fun h => hBY_ev (by rw [h, evalV_zero])
      have hBY_ord : divHom d BY hBY_ne (Place.inf .P1) = 0 := by
        have hordY : ordAt (Place.inf .P1) (toFuncFieldUnit d BY hBY_ne) = -(d : ℤ) := by
          have hinf_eq : infEmb F .P1 (toFuncField d BY) = (laurentTInv F) ^ d := by
            rw [infEmb_toFuncField, Finset.sum_eq_single mY]
            · simp [BY, mY]
            · intro b _ hb; simp [BY, hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          change (infEmb F .P1 (toFuncField d BY)).order = -(d : ℤ)
          rw [hinf_eq, laurentTInv_pow, HahnSeries.order_single (r := (1 : F)) one_ne_zero]
        simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul,
          H_Z_apply_P1, hordY]
        ring
      exact hinf_contra .P1 (mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by ring⟩) BY hBY_ne hBY_ev hBY_ord
    · -- `P2 = (1, 1, 0)`: use `B = Y^d` (`monToV d (0, d, 0)`).
      let mY : ReducedMon d := ⟨(0, d, 0), ⟨by simp, by simp⟩⟩
      let BY : V d F := fun m => if m = mY then 1 else 0
      have hBY_ev : evalV d BY x y 0 ≠ 0 := by
        rw [evalV, Finset.sum_eq_single mY]
        · simp [BY, mY, hy, pow_ne_zero d ht]
        · intro b _ hb; simp [BY, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hBY_ne : BY ≠ 0 := fun h => hBY_ev (by rw [h, evalV_zero])
      have hBY_ord : divHom d BY hBY_ne (Place.inf .P2) = 0 := by
        have hordY : ordAt (Place.inf .P2) (toFuncFieldUnit d BY hBY_ne) = -(d : ℤ) := by
          have hinf_eq : infEmb F .P2 (toFuncField d BY) = (laurentTInv F) ^ d := by
            rw [infEmb_toFuncField, Finset.sum_eq_single mY]
            · simp [BY, mY]
            · intro b _ hb; simp [BY, hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          change (infEmb F .P2 (toFuncField d BY)).order = -(d : ℤ)
          rw [hinf_eq, laurentTInv_pow, HahnSeries.order_single (r := (1 : F)) one_ne_zero]
        simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul,
          H_Z_apply_P2, hordY]
        ring
      exact hinf_contra .P2 (mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by ring⟩) BY hBY_ne hBY_ev hBY_ord
  · let a := z⁻¹ * x
    let b := z⁻¹ * y
    have hQ1 : qfPoly a b 1 = 0 := by
      have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
      rw [← h1, qfPoly_homog, hQ, mul_zero]
    have hpt : mkPt x y z hne hQ = mkAffPt a b hQ1 :=
      mkPt_eq_iff.mpr ⟨z, hz, (mul_inv_cancel_left₀ hz x).symm, (mul_inv_cancel_left₀ hz y).symm, by ring⟩
    have hfev1 : evalV d f a b 1 = 0 := by
      have hh : evalV d f x y z = z ^ d * evalV d f a b 1 := by
        calc evalV d f x y z = evalV d f (z * a) (z * b) (z * 1) := by
              rw [mul_inv_cancel_left₀ hz, mul_inv_cancel_left₀ hz, mul_one]
          _ = z ^ d * evalV d f a b 1 := by
              simp only [evalV, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              have hdeg := m.2.1
              calc f m * (z * a) ^ m.1.1 * (z * b) ^ m.1.2.1 * (z * 1) ^ m.1.2.2
                  = z ^ (m.1.1 + m.1.2.1 + m.1.2.2) * (f m * a ^ m.1.1 * b ^ m.1.2.1 * 1 ^ m.1.2.2) := by
                      rw [pow_add, pow_add]; ring
                _ = z ^ d * (f m * a ^ m.1.1 * b ^ m.1.2.1 * 1 ^ m.1.2.2) := by rw [hdeg]
      rw [hev] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero d hz)
    let w := affPtSpectrum a b hQ1
    have hmem : toAffFunc d f ∈ w.asIdeal := by
      change evAffPt a b hQ1 (toAffFunc d f) = 0
      rw [evAffPt_toAffFunc d f a b hQ1]; exact hfev1
    have hne_aff : toAffFunc d f ≠ 0 := fun h0 => hf (toFuncField_injective d (by
      rw [map_zero]
      change algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d f) = 0
      rw [h0, map_zero]))
    have hord_eq : ordAt (Place.fin w) (toFuncFieldUnit d f hf) =
        (multiplicity w.asIdeal (Ideal.span ({toAffFunc d f} : Set (QfAffRing F))) : ℤ) := by
      have hu : toFuncFieldUnit d f hf =
          Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d f))
            (by intro h0; exact hne_aff (affToFuncField_injective F (by rwa [map_zero]))) := by
        ext; rfl
      rw [hu]; exact ordAt_fin_algebraMap w hne_aff
    have hdvd : w.asIdeal ∣ Ideal.span ({toAffFunc d f} : Set (QfAffRing F)) :=
      Ideal.dvd_iff_le.mpr (w.asIdeal.span_singleton_le_iff_mem.mpr hmem)
    have hfin_m : FiniteMultiplicity w.asIdeal (Ideal.span ({toAffFunc d f} : Set (QfAffRing F))) :=
      FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hne_aff)
    have hmult_pos : 1 ≤ multiplicity w.asIdeal (Ideal.span ({toAffFunc d f} : Set (QfAffRing F))) :=
      hfin_m.le_multiplicity_of_pow_dvd (by simpa using hdvd)
    rw [hpt, ptPlace_mkAffPt, Finsupp.mem_support_iff]
    simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, H_Z_apply_fin,
      smul_zero, add_zero]
    rw [hord_eq]
    omega

/-- Primitive `R`-coordinate lift of any `P : QfPoint K` over a PID `R` with residue map `ψ : R →+* k`. -/
private lemma exists_primitive_pt_PID {R K k : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field k] (ψ : R →+* k) (P : QfPoint K) :
    ∃ (x y z : R) (hQ : qfPoly x y z = 0) (hred : ψ x ≠ 0 ∨ ψ y ≠ 0 ∨ ψ z ≠ 0),
      P = mkPt (algebraMap R K x) (algebraMap R K y) (algebraMap R K z)
        (by rcases hred with hx | hy | hz
            · exact Or.inl fun h => hx (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero])
            · exact Or.inr (Or.inl fun h => hy (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero]))
            · exact Or.inr (Or.inr fun h => hz (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero])))
        (by simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg (algebraMap R K) hQ) := by
  induction P using Quotient.inductionOn with
  | h t =>
    let w : V 1 K := fun m =>
      if m.1.1 = 1 then t.x else if m.1.2.1 = 1 then t.y else t.z
    have hw_ne : w ≠ 0 := by
      intro h0
      rcases t.hne with hx | hy | hz
      · exact hx (by simpa [w] using congrFun h0 ⟨(1, 0, 0), ⟨rfl, by omega⟩⟩)
      · exact hy (by simpa [w] using congrFun h0 ⟨(0, 1, 0), ⟨rfl, by omega⟩⟩)
      · exact hz (by simpa [w] using congrFun h0 ⟨(0, 0, 1), ⟨rfl, by omega⟩⟩)
    obtain ⟨c, v, hc, hcv, hv_red⟩ := exists_primitive_rep_V (R := R) 1 ψ hw_ne
    let mx : ReducedMon 1 := ⟨(1, 0, 0), ⟨rfl, by omega⟩⟩
    let my : ReducedMon 1 := ⟨(0, 1, 0), ⟨rfl, by omega⟩⟩
    let mz : ReducedMon 1 := ⟨(0, 0, 1), ⟨rfl, by omega⟩⟩
    let x := v mx; let y := v my; let z := v mz
    have hx_eq : algebraMap R K x = c * t.x := by simpa [w, mapV, mx] using (congrFun hcv mx).symm
    have hy_eq : algebraMap R K y = c * t.y := by simpa [w, mapV, my] using (congrFun hcv my).symm
    have hz_eq : algebraMap R K z = c * t.z := by simpa [w, mapV, mz] using (congrFun hcv mz).symm
    have hQ : qfPoly x y z = 0 := by
      apply IsFractionRing.injective R K; rw [map_zero]
      have h1 : algebraMap R K (qfPoly x y z) = qfPoly (algebraMap R K x) (algebraMap R K y) (algebraMap R K z) := by
        simp [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat]
      rw [h1, hx_eq, hy_eq, hz_eq, qfPoly_homog, t.hQ, mul_zero]
    have hred : ψ x ≠ 0 ∨ ψ y ≠ 0 ∨ ψ z ≠ 0 := by
      by_contra hnot; push Not at hnot; apply hv_red; ext m
      rcases m with ⟨⟨a, b, e⟩, hd, _⟩; dsimp only at hd
      have hcases : (⟨(a, b, e), hd, by omega⟩ : ReducedMon 1) = mx ∨
          (⟨(a, b, e), hd, by omega⟩ : ReducedMon 1) = my ∨
          (⟨(a, b, e), hd, by omega⟩ : ReducedMon 1) = mz := by
        by_cases ha : a = 1
        · left; apply Subtype.ext; ext <;> dsimp only [mx] <;> omega
        · by_cases hb : b = 1
          · right; left; apply Subtype.ext; ext <;> dsimp only [my] <;> omega
          · right; right; apply Subtype.ext; ext <;> dsimp only [mz] <;> omega
      rcases hcases with h | h | h
      · simpa [mapV, x, h] using hnot.1
      · simpa [mapV, y, h] using hnot.2.1
      · simpa [mapV, z, h] using hnot.2.2
    refine ⟨x, y, z, hQ, hred, Quotient.sound ⟨c⁻¹, inv_ne_zero hc, ?_, ?_, ?_⟩⟩
    · change t.x = c⁻¹ * algebraMap R K x; rw [hx_eq, inv_mul_cancel_left₀ hc]
    · change t.y = c⁻¹ * algebraMap R K y; rw [hy_eq, inv_mul_cancel_left₀ hc]
    · change t.z = c⁻¹ * algebraMap R K z; rw [hz_eq, inv_mul_cancel_left₀ hc]

private lemma ordAt_eq_zero_of_disj {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {f : (QfFuncField F)ˣ} {E : Stage2.Div F}
    (hdisj : Disjoint (divFuncRaw f).support E.support) :
    ∀ v ∈ E.support, ordAt v f = 0 := fun v hv => by
  simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hv)

private lemma evalDiv_one_left {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (E : Stage2.Div F) :
    evalDiv 1 E = 1 := by
  simp [evalDiv, normRes_one]

private lemma evalDiv_inv_left {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) {E : Stage2.Div F}
    (hdisj : Disjoint (divFuncRaw f).support E.support) :
    evalDiv f⁻¹ E = (evalDiv f E)⁻¹ := by
  have hord := ordAt_eq_zero_of_disj hdisj
  have hord_inv : ∀ v ∈ E.support, ordAt v f⁻¹ = 0 := fun v hv => by rw [ordAt_inv, hord v hv, neg_zero]
  have hmul := evalDiv_mul f f⁻¹ hord hord_inv
  rw [mul_inv_cancel, evalDiv_one_left] at hmul
  exact (eq_inv_of_mul_eq_one_right hmul.symm)

private lemma zpow_sum_field {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {c : F} (hc : c ≠ 0) (f : ι → ℤ) :
    c ^ (∑ i ∈ s, f i) = ∏ i ∈ s, c ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hc, ih]

private lemma evalDiv_const_unit {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (c : Fˣ) (E : Stage2.Div F) :
    evalDiv (Units.map (algebraMap F (QfFuncField F)).toMonoidHom c) E = c.1 ^ degDiv E := by
  have hnr : ∀ v : Place F, normRes v (algebraMap F (QfFuncField F) c.1) = c.1 ^ placeDeg v := fun v => by
    cases v with
    | inl w =>
      have hres : resAtFin w (algebraMap F (QfFuncField F) c.1) = algebraMap F (QfAffRing F ⧸ w.asIdeal) c.1 := by
        have _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
        let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
        have h1 : algebraMap (QfAffRing F) (QfFuncField F) 1 * algebraMap F (QfFuncField F) c.1 =
            algebraMap (QfAffRing F) (QfFuncField F) (algebraMap F (QfAffRing F) c.1) := by
          rw [map_one, one_mul, IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F)]
        have hnot : (1 : QfAffRing F) ∉ w.asIdeal := fun h => w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
        rw [resAtFin_eq_of_mul w hnot h1, map_one, inv_one, mul_one]; rfl
      change Algebra.norm F (resAtFin w (algebraMap F (QfFuncField F) c.1)) = c.1 ^ placeDeg (Place.fin w)
      rw [hres, Algebra.norm_algebraMap]
      rfl
    | inr p =>
      change (infEmb F p (algebraMap F (QfFuncField F) c.1)).coeff 0 = c.1 ^ placeDeg (Place.inf p)
      rw [infEmb_algebraMap_F, HahnSeries.C_apply, HahnSeries.coeff_single_same]
      cases p <;> simp [placeDeg]
  unfold evalDiv
  rw [degDiv_apply, zpow_sum_field _ c.ne_zero]
  refine Finset.prod_congr rfl fun v _ => ?_
  change (normRes v (algebraMap F (QfFuncField F) c.1)) ^ E v = _
  rw [hnr v, ← zpow_natCast, ← zpow_mul]

private lemma evalDiv_const_map {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (φ : F →+* QfFuncField F) (hφ : φ = algebraMap F (QfFuncField F))
    (c : Fˣ) (E : Stage2.Div F) :
    evalDiv (Units.map φ.toMonoidHom c) E = c.1 ^ degDiv E := by
  subst hφ
  exact evalDiv_const_unit c E

private lemma evalDiv_const_unit_rat (c : ℚˣ) (E : Stage2.Div ℚ) :
    evalDiv (Units.map (algebraMap ℚ (QfFuncField ℚ)).toMonoidHom c) E = c.1 ^ degDiv E :=
  evalDiv_const_map (algebraMap ℚ (QfFuncField ℚ)) (Subsingleton.elim _ _) c E

private lemma padicValRat_evalDiv_eq_zero_of_DVR
    (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {d : ℕ} {A B : V d ℤ} (hA_bar : mapV d (Int.castRingHom (ZMod q)) A ≠ 0)
    (hB_bar : mapV d (Int.castRingHom (ZMod q)) B ≠ 0)
    (hAQ : mapV d (algebraMap ℤ ℚ) A ≠ 0) (hBQ : mapV d (algebraMap ℤ ℚ) B ≠ 0)
    (E : Div0 ℚ)
    (hdisjA_bar : Disjoint (divHom d (mapV d (Int.castRingHom (ZMod q)) A) hA_bar).support
      (redAbs q E.1).support)
    (hdisjB_bar : Disjoint (divHom d (mapV d (Int.castRingHom (ZMod q)) B) hB_bar).support
      (redAbs q E.1).support)
    (hdisj_uE : Disjoint (divFuncRaw (toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) A) hAQ /
      toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) B) hBQ)).support E.1.support)
    (K : Type) [Field K] [CharZero K]
    (hsplit : ∀ v ∈ (mapDiv (Rat.castHom K) (divPosPart E.1)).support ∪
      (mapDiv (Rat.castHom K) (divNegPart E.1)).support, ∃ P : QfPoint K, ptPlace P = v)
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R K] [IsFractionRing R K]
    (hq_mem_max : (q : R) ∈ IsLocalRing.maximalIdeal R) :
    padicValRat q (evalDiv (toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) A) hAQ /
      toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) B) hBQ) E.1) = 0 := by
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  let u : (QfFuncField ℚ)ˣ := toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) A) hAQ /
    toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) B) hBQ
  let pZ : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hpZ_max : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Prime.irreducible (Nat.prime_iff_prime_int.mp Fact.out))
  let k := IsLocalRing.ResidueField R
  let ψ : R →+* k := IsLocalRing.residue R
  have hq_ker : (q : ℤ) ∈ RingHom.ker (ψ.comp (Int.castRingHom R)) := by
    rw [RingHom.mem_ker, RingHom.comp_apply]
    have h1 : ψ (Int.castRingHom R (q : ℤ)) = ψ (q : R) := by simp
    rw [h1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq_mem_max
  have hker_eq : RingHom.ker (ψ.comp (Int.castRingHom R)) = pZ := by
    have hle : pZ ≤ RingHom.ker (ψ.comp (Int.castRingHom R)) :=
      (RingHom.ker (ψ.comp (Int.castRingHom R))).span_singleton_le_iff_mem.mpr hq_ker
    exact (hpZ_max.eq_of_le (RingHom.ker_ne_top _) hle).symm
  have hqk_zero : (q : k) = 0 := by
    have h := RingHom.mem_ker.mp hq_ker
    simpa using h
  have : CharP k q := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hqk_zero
  let ιk : ZMod q →+* k := ZMod.castHom (dvd_refl q) k
  have hcomm : ψ.comp (Int.castRingHom R) = ιk.comp (Int.castRingHom (ZMod q)) := by
    apply RingHom.ext; intro n; simp [ιk]
  have : Fact ((13 : k) ≠ 0) := ⟨by
    intro h13
    have h13_z : ιk (13 : ZMod q) = 0 := by rw [map_ofNat]; exact h13
    exact (Fact.out : (13 : ZMod q) ≠ 0) (ιk.injective (h13_z.trans (map_zero ιk).symm))⟩
  -- Now evaluate `evalDiv u E.1` in `K`, and show its image is a unit in `R`!
  have hmap_ev := evalDiv_mapDiv (Rat.castHom K) u hdisj_uE
  have huK_eq : mapFuncFieldUnit (Rat.castHom K) u =
      toFuncFieldUnit d (mapV d (Rat.castHom K) (mapV d (algebraMap ℤ ℚ) A))
        (fun h => hAQ (by ext m; exact (Rat.castHom K).injective ((congrFun h m).trans (map_zero _).symm))) /
      toFuncFieldUnit d (mapV d (Rat.castHom K) (mapV d (algebraMap ℤ ℚ) B))
        (fun h => hBQ (by ext m; exact (Rat.castHom K).injective ((congrFun h m).trans (map_zero _).symm))) := by
    dsimp only [u]
    rw [map_div]
    congr 1 <;> (apply Units.ext; exact mapFuncField_toFuncField (Rat.castHom K) d _)
  -- Show for every `v ∈ (mapDiv (Rat.castHom K) E.1).support`, `normRes v u_K ∈ algebraMap R K '' Rˣ`!
  have hspec_abs : ∀ v ∈ (mapDiv (Rat.castHom K) (divPosPart E.1)).support ∪
      (mapDiv (Rat.castHom K) (divNegPart E.1)).support,
      ∃ P : QfPoint K, ptPlace P = v ∧
        ptPlace (specPt R ψ P) ∈ (mapDiv ιk (redAbs q E.1)).support := by
    intro v hv
    obtain ⟨P, rfl⟩ := hsplit v hv
    refine ⟨P, rfl, ?_⟩
    have hspec_p := specDiv_mapDiv_eq_mapDiv_redDiv_ZMod q (R := R) (K := K) ψ ιk hcomm (divPosPart E.1)
    have hspec_n := specDiv_mapDiv_eq_mapDiv_redDiv_ZMod q (R := R) (K := K) ψ ιk hcomm (divNegPart E.1)
    have hpos_nn := mapDiv_nonneg (Rat.castHom K) (divPosPart_nonneg E.1)
    have hneg_nn := mapDiv_nonneg (Rat.castHom K) (divNegPart_nonneg E.1)
    have hred_p_nn := mapDiv_nonneg ιk (redDiv_ZMod_nonneg q (divPosPart_nonneg E.1))
    have hred_n_nn := mapDiv_nonneg ιk (redDiv_ZMod_nonneg q (divNegPart_nonneg E.1))
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · have hle : Finsupp.single (ptPlace P) (1 : ℤ) ≤ mapDiv (Rat.castHom K) (divPosPart E.1) := fun x => by
        by_cases hx : x = ptPlace P
        · subst hx
          have hnn := hpos_nn (ptPlace P); simp only [Finsupp.zero_apply] at hnn
          have hne := Finsupp.mem_support_iff.mp hv1; simp; omega
        · simp [Ne.symm hx]; exact hpos_nn x
      have hsp_le : specDiv R ψ (Finsupp.single (ptPlace P) 1) ≤ specDiv R ψ (mapDiv (Rat.castHom K) (divPosPart E.1)) := by
        have hsub : 0 ≤ mapDiv (Rat.castHom K) (divPosPart E.1) - Finsupp.single (ptPlace P) 1 := sub_nonneg.mpr hle
        have hnn : 0 ≤ specDiv R ψ (mapDiv (Rat.castHom K) (divPosPart E.1) - Finsupp.single (ptPlace P) 1) := by
          rw [specDiv_of_nonneg (R := R) ψ hsub]; exact specEff_nonneg (R := R) ψ hsub
        rw [map_sub] at hnn; exact sub_nonneg.mp hnn
      rw [specDiv_ptPlace (R := R) ψ P, hspec_p] at hsp_le
      have h1 := hsp_le (ptPlace (specPt R ψ P))
      simp only [Finsupp.single_eq_same] at h1
      rw [redAbs, map_add, Finsupp.mem_support_iff, Finsupp.add_apply]
      have h2 := hred_n_nn (ptPlace (specPt R ψ P)); simp only [Finsupp.zero_apply] at h2; omega
    · have hle : Finsupp.single (ptPlace P) (1 : ℤ) ≤ mapDiv (Rat.castHom K) (divNegPart E.1) := fun x => by
        by_cases hx : x = ptPlace P
        · subst hx
          have hnn := hneg_nn (ptPlace P); simp only [Finsupp.zero_apply] at hnn
          have hne := Finsupp.mem_support_iff.mp hv2; simp; omega
        · simp [Ne.symm hx]; exact hneg_nn x
      have hsp_le : specDiv R ψ (Finsupp.single (ptPlace P) 1) ≤ specDiv R ψ (mapDiv (Rat.castHom K) (divNegPart E.1)) := by
        have hsub : 0 ≤ mapDiv (Rat.castHom K) (divNegPart E.1) - Finsupp.single (ptPlace P) 1 := sub_nonneg.mpr hle
        have hnn : 0 ≤ specDiv R ψ (mapDiv (Rat.castHom K) (divNegPart E.1) - Finsupp.single (ptPlace P) 1) := by
          rw [specDiv_of_nonneg (R := R) ψ hsub]; exact specEff_nonneg (R := R) ψ hsub
        rw [map_sub] at hnn; exact sub_nonneg.mp hnn
      rw [specDiv_ptPlace (R := R) ψ P, hspec_n] at hsp_le
      have h1 := hsp_le (ptPlace (specPt R ψ P))
      simp only [Finsupp.single_eq_same] at h1
      rw [redAbs, map_add, Finsupp.mem_support_iff, Finsupp.add_apply]
      have h2 := hred_p_nn (ptPlace (specPt R ψ P)); simp only [Finsupp.zero_apply] at h2; omega
  have hunit_place : ∀ v ∈ (mapDiv (Rat.castHom K) E.1).support,
      ∃ rv : Rˣ, algebraMap R K rv.1 = normRes v (mapFuncFieldUnit (Rat.castHom K) u).val := by
    intro v hv
    have hv_pn : v ∈ (mapDiv (Rat.castHom K) (divPosPart E.1)).support ∪
        (mapDiv (Rat.castHom K) (divNegPart E.1)).support := by
      have hsub : mapDiv (Rat.castHom K) E.1 =
          mapDiv (Rat.castHom K) (divPosPart E.1) - mapDiv (Rat.castHom K) (divNegPart E.1) := by
        conv_lhs => rw [← divPosPart_sub_divNegPart E.1, map_sub]
      rw [hsub, Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
      rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      by_contra hnot; push Not at hnot; omega
    obtain ⟨P, rfl, hP_supp⟩ := hspec_abs v hv_pn
    obtain ⟨x, y, z, hQ_R, hred_R, hP_eq⟩ := exists_primitive_pt_PID ψ P
    -- Evaluate `evalV d A_R x y z` and `evalV d B_R x y z`: both have nonzero image under `ψ`!
    have hspec_P : specPt R ψ P = mkPt (ψ x) (ψ y) (ψ z) hred_R
        (by simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ψ hQ_R) := by
      rw [hP_eq]; exact specPt_mkPt_primitive (R := R) ψ hQ_R hred_R
    have hAk_ne : mapV d ιk (mapV d φ A) ≠ 0 := fun h0 => hA_bar (by
      ext m; exact ιk.injective ((congrFun h0 m).trans (map_zero ιk).symm))
    have hBk_ne : mapV d ιk (mapV d φ B) ≠ 0 := fun h0 => hB_bar (by
      ext m; exact ιk.injective ((congrFun h0 m).trans (map_zero ιk).symm))
    have hdisjAk : Disjoint (divHom d (mapV d ιk (mapV d φ A)) hAk_ne).support
        (mapDiv ιk (redAbs q E.1)).support := by
      rw [← mapDiv_divHom ιk (mapV d φ A) hA_bar]
      exact disjoint_mapDiv_eff ιk (divHom_nonneg d _ hA_bar) (redAbs_nonneg q E.1) hdisjA_bar
    have hdisjBk : Disjoint (divHom d (mapV d ιk (mapV d φ B)) hBk_ne).support
        (mapDiv ιk (redAbs q E.1)).support := by
      rw [← mapDiv_divHom ιk (mapV d φ B) hB_bar]
      exact disjoint_mapDiv_eff ιk (divHom_nonneg d _ hB_bar) (redAbs_nonneg q E.1) hdisjB_bar
    have hQk_R : qfPoly (ψ x) (ψ y) (ψ z) = 0 := by
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ψ hQ_R
    have hA_ev_k : evalV d (mapV d ιk (mapV d φ A)) (ψ x) (ψ y) (ψ z) ≠ 0 := fun h0 => by
      have hmem := ptPlace_mem_support_divHom_of_evalV_zero hAk_ne (hne := hred_R) (hQ := hQk_R) h0
      rw [← hspec_P] at hmem
      exact Finset.disjoint_left.mp hdisjAk hmem hP_supp
    have hB_ev_k : evalV d (mapV d ιk (mapV d φ B)) (ψ x) (ψ y) (ψ z) ≠ 0 := fun h0 => by
      have hmem := ptPlace_mem_support_divHom_of_evalV_zero hBk_ne (hne := hred_R) (hQ := hQk_R) h0
      rw [← hspec_P] at hmem
      exact Finset.disjoint_left.mp hdisjBk hmem hP_supp
    let aR : R := evalV d (mapV d (Int.castRingHom R) A) x y z
    let bR : R := evalV d (mapV d (Int.castRingHom R) B) x y z
    have hψa : ψ aR ≠ 0 := by
      have h1 : ψ aR = evalV d (mapV d ιk (mapV d φ A)) (ψ x) (ψ y) (ψ z) := by
        simp only [aR, evalV, map_sum, map_mul, map_pow, mapV]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show ψ ((Int.castRingHom R) (A m)) = ιk (φ (A m)) from RingHom.congr_fun hcomm (A m)]
      rwa [h1]
    have hψb : ψ bR ≠ 0 := by
      have h1 : ψ bR = evalV d (mapV d ιk (mapV d φ B)) (ψ x) (ψ y) (ψ z) := by
        simp only [bR, evalV, map_sum, map_mul, map_pow, mapV]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show ψ ((Int.castRingHom R) (B m)) = ιk (φ (B m)) from RingHom.congr_fun hcomm (B m)]
      rwa [h1]
    have haU : IsUnit aR := by
      by_contra hnot
      exact hψa (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal aR).mpr hnot))
    have hbU : IsUnit bR := by
      by_contra hnot
      exact hψb (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal bR).mpr hnot))
    refine ⟨haU.unit / hbU.unit, ?_⟩
    have hB_ev_K : evalV d (mapV d (Rat.castHom K) (mapV d (algebraMap ℤ ℚ) B))
        (algebraMap R K x) (algebraMap R K y) (algebraMap R K z) ≠ 0 := by
      have h1 : evalV d (mapV d (Rat.castHom K) (mapV d (algebraMap ℤ ℚ) B))
          (algebraMap R K x) (algebraMap R K y) (algebraMap R K z) = algebraMap R K bR := by
        simp only [bR, evalV, map_sum, map_mul, map_pow, mapV]
        refine Finset.sum_congr rfl fun m _ => by simp
      rw [h1]
      exact fun h0 => hbU.ne_zero (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
    have hA_ev_K : evalV d (mapV d (Rat.castHom K) (mapV d (algebraMap ℤ ℚ) A))
        (algebraMap R K x) (algebraMap R K y) (algebraMap R K z) = algebraMap R K aR := by
      simp only [aR, evalV, map_sum, map_mul, map_pow, mapV]
      refine Finset.sum_congr rfl fun m _ => by simp
    have hB_ev_K_eq : evalV d (mapV d (Rat.castHom K) (mapV d (algebraMap ℤ ℚ) B))
        (algebraMap R K x) (algebraMap R K y) (algebraMap R K z) = algebraMap R K bR := by
      simp only [bR, evalV, map_sum, map_mul, map_pow, mapV]
      refine Finset.sum_congr rfl fun m _ => by simp
    have hne_K : algebraMap R K x ≠ 0 ∨ algebraMap R K y ≠ 0 ∨ algebraMap R K z ≠ 0 := by
      rcases hred_R with hx | hy | hz
      · exact Or.inl fun h => hx (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero])
      · exact Or.inr (Or.inl fun h => hy (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero]))
      · exact Or.inr (Or.inr fun h => hz (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero]))
    have hQ_K : qfPoly (algebraMap R K x) (algebraMap R K y) (algebraMap R K z) = 0 := by
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg (algebraMap R K) hQ_R
    rw [huK_eq, hP_eq, Units.val_div_eq_div_val]
    have hnr := normRes_ptPlace_divHomRatio (d := d)
      (A := mapV d (Rat.castHom K) (mapV d (algebraMap ℤ ℚ) A))
      (B := mapV d (Rat.castHom K) (mapV d (algebraMap ℤ ℚ) B))
      (hne := hne_K) (hQ := hQ_K) hB_ev_K
    have hdivR : algebraMap R K (haU.unit / hbU.unit).1 = algebraMap R K aR / algebraMap R K bR := by
      change ((Units.map (algebraMap R K).toMonoidHom (haU.unit / hbU.unit)).1 : K) = _
      rw [map_div, Units.val_div_eq_div_val]; rfl
    rw [hdivR]
    change algebraMap R K aR / algebraMap R K bR =
      normRes _ (toFuncField d (mapV d (Rat.castHom K) (mapV d (algebraMap ℤ ℚ) A)) /
        toFuncField d (mapV d (Rat.castHom K) (mapV d (algebraMap ℤ ℚ) B)))
    rw [hnr, hA_ev_K, hB_ev_K_eq]
  -- Take product over `(mapDiv (Rat.castHom K) E.1).support` to show `(evalDiv u E.1 : K) ∈ algebraMap R K '' Rˣ`!
  choose rv hrv using hunit_place
  let prodU : Rˣ := ∏ v ∈ (mapDiv (Rat.castHom K) E.1).support.attach,
    (rv v.1 v.2) ^ (mapDiv (Rat.castHom K) E.1 v.1)
  have hprod_eq : algebraMap R K prodU.1 = Rat.castHom K (evalDiv u E.1) := by
    rw [← hmap_ev, evalDiv]
    let fUK : Rˣ →* K := (algebraMap R K).toMonoidHom.comp (Units.coeHom R)
    change fUK prodU = _
    dsimp only [prodU]
    rw [map_prod, ← Finset.prod_attach (mapDiv (Rat.castHom K) E.1).support]
    refine Finset.prod_congr rfl fun v _ => ?_
    change ((Units.map (algebraMap R K).toMonoidHom ((rv v.1 v.2) ^ (mapDiv (Rat.castHom K) E.1 v.1))).1 : K) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    change (algebraMap R K (rv v.1 v.2).1) ^ _ = _
    rw [hrv v.1 v.2]
  -- Conclude `padicValRat q (evalDiv u E.1) = 0`!
  set r : ℚ := evalDiv u E.1
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, map_zero] at hprod_eq
    exact prodU.ne_zero (IsFractionRing.injective R K (hprod_eq.trans (map_zero _).symm))
  have hr_num : r.num ≠ 0 := Rat.num_ne_zero.mpr hr_ne
  have hr_den : r.den ≠ 0 := r.den_nz
  rw [padicValRat_def]
  have hmulK : algebraMap R K (Int.castRingHom R r.den * prodU.1) = algebraMap R K (Int.castRingHom R r.num) := by
    have h1 : (r.den : ℚ) * r = r.num := by rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num r
    have hdenK : algebraMap R K (Int.castRingHom R r.den) = Rat.castHom K (r.den : ℚ) := by simp
    have hnumK : algebraMap R K (Int.castRingHom R r.num) = Rat.castHom K (r.num : ℚ) := by simp
    rw [map_mul, hprod_eq, hdenK, hnumK, ← map_mul, h1]
  have hmulR : Int.castRingHom R r.den * prodU.1 = Int.castRingHom R r.num :=
    IsFractionRing.injective R K hmulK
  have hnum_not_dvd : ¬ ((q : ℤ) ∣ r.num) := by
    intro hdvd
    have hden_not : ¬ (q ∣ r.den) := fun hd =>
      (Fact.out : q.Prime).not_dvd_one (r.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) hd)
    have hden_R : ψ (Int.castRingHom R r.den) ≠ 0 := by
      intro h0
      have hmem : (r.den : ℤ) ∈ RingHom.ker (ψ.comp (Int.castRingHom R)) := by
        simpa using h0
      rw [hker_eq, Ideal.mem_span_singleton] at hmem
      exact hden_not (Int.natCast_dvd_natCast.mp hmem)
    have hnum_R : ψ (Int.castRingHom R r.num) = 0 := by
      rcases hdvd with ⟨t, ht⟩
      rw [ht, map_mul, map_mul, show ψ (Int.castRingHom R (q : ℤ)) = 0 from RingHom.mem_ker.mp hq_ker, zero_mul]
    have hψ_prod : ψ (Int.castRingHom R r.den) * ψ prodU.1 = 0 := by
      rw [← map_mul, hmulR, hnum_R]
    have hψu_ne : ψ prodU.1 ≠ 0 := fun h0 => by
      have h1 : ψ (prodU.1 * prodU⁻¹.1) = 0 := by rw [map_mul, h0, zero_mul]
      rw [Units.mul_inv, map_one] at h1; exact one_ne_zero h1
    exact mul_ne_zero hden_R hψu_ne hψ_prod
  have hden_not_dvd : ¬ (q ∣ r.den) := by
    intro hdvd
    have hnum_R : ψ (Int.castRingHom R r.num) ≠ 0 := by
      intro h0
      have hmem : r.num ∈ RingHom.ker (ψ.comp (Int.castRingHom R)) := by simpa using h0
      rw [hker_eq, Ideal.mem_span_singleton] at hmem
      exact hnum_not_dvd hmem
    have hden_R : ψ (Int.castRingHom R r.den) = 0 := by
      rcases hdvd with ⟨t, ht⟩
      have htZ : (r.den : ℤ) = (q : ℤ) * (t : ℤ) := by exact_mod_cast ht
      rw [htZ, map_mul, map_mul, show ψ (Int.castRingHom R (q : ℤ)) = 0 from RingHom.mem_ker.mp hq_ker, zero_mul]
    have hψ_num : ψ (Int.castRingHom R r.num) = 0 := by
      rw [← hmulR, map_mul, hden_R, zero_mul]
    exact hnum_R hψ_num
  have hv_num : padicValInt q r.num = 0 := padicValInt.eq_zero_of_not_dvd hnum_not_dvd
  have hv_den : multiplicity q r.den = 0 := multiplicity_eq_zero_of_not_dvd hden_not_dvd
  rw [hv_num, hv_den, sub_self]

private lemma padicValRat_evalDiv_eq_zero_of_splitting_field
    (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {d : ℕ} {A B : V d ℤ} (hA_bar : mapV d (Int.castRingHom (ZMod q)) A ≠ 0)
    (hB_bar : mapV d (Int.castRingHom (ZMod q)) B ≠ 0)
    (hAQ : mapV d (algebraMap ℤ ℚ) A ≠ 0) (hBQ : mapV d (algebraMap ℤ ℚ) B ≠ 0)
    (E : Div0 ℚ)
    (hdisjA_bar : Disjoint (divHom d (mapV d (Int.castRingHom (ZMod q)) A) hA_bar).support
      (redAbs q E.1).support)
    (hdisjB_bar : Disjoint (divHom d (mapV d (Int.castRingHom (ZMod q)) B) hB_bar).support
      (redAbs q E.1).support)
    (hdisj_uE : Disjoint (divFuncRaw (toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) A) hAQ /
      toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) B) hBQ)).support E.1.support)
    (K : Type) [Field K] [NumberField K]
    (hsplit : ∀ v ∈ (mapDiv (Rat.castHom K) (divPosPart E.1)).support ∪
      (mapDiv (Rat.castHom K) (divNegPart E.1)).support, ∃ P : QfPoint K, ptPlace P = v) :
    padicValRat q (evalDiv (toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) A) hAQ /
      toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) B) hBQ) E.1) = 0 := by
  let OK := NumberField.RingOfIntegers K
  let pZ : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hpZ_prime : pZ.IsPrime := (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp Fact.out)
  obtain ⟨𝔮, _, h𝔮_prime, h𝔮_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := ℤ) (S := OK) pZ ⊥ (by simp)
  have h𝔮_ne_bot : 𝔮 ≠ ⊥ := by
    intro h0
    have hq_mem : (q : ℤ) ∈ pZ := Ideal.subset_span (Set.mem_singleton _)
    rw [← h𝔮_over, h0, Ideal.mem_under, Ideal.mem_bot] at hq_mem
    have hq0 : (q : ℤ) = 0 := (map_eq_zero_iff (algebraMap ℤ OK) (FaithfulSMul.algebraMap_injective ℤ OK)).mp hq_mem
    exact (Fact.out : q.Prime).ne_zero (Int.ofNat_eq_zero.mp hq0)
  have hS_le : 𝔮.primeCompl ≤ nonZeroDivisors OK := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ 𝔮.zero_mem)
  let R := Localization.subalgebra K 𝔮.primeCompl hS_le
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain OK h𝔮_ne_bot R
  have hq_𝔮 : algebraMap ℤ OK q ∈ 𝔮 := by
    have hq_mem : (q : ℤ) ∈ pZ := Ideal.subset_span (Set.mem_singleton _)
    rw [← h𝔮_over, Ideal.mem_under] at hq_mem; exact hq_mem
  have hq_mem_max : (q : R) ∈ IsLocalRing.maximalIdeal R := by
    have hq_R : (q : R) = algebraMap OK R (algebraMap ℤ OK q) := by simp
    rw [hq_R]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔮 _).mpr hq_𝔮
  exact padicValRat_evalDiv_eq_zero_of_DVR q hA_bar hB_bar hAQ hBQ E
    hdisjA_bar hdisjB_bar hdisj_uE K hsplit R hq_mem_max

/-- **Gauss-Norm Unit Evaluation Lemma** (`q ≠ 13`): if `redAbs q (divFuncRaw f)` is disjoint from
`redAbs q E.1`, then `padicValRat q (evalDiv f E.1) = 0`! -/
theorem padicValRat_evalDiv_eq_zero_of_disj_redAbs
    (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (f : (QfFuncField ℚ)ˣ) (E : Div0 ℚ)
    (hdisj : Disjoint (redAbs q (divFuncRaw f)).support (redAbs q E.1).support) :
    padicValRat q (evalDiv f E.1) = 0 := by
  obtain ⟨d, A, B, c, hA_bar, hB_bar, hAQ, hBQ, hf_eq, hdisjA_bar, hdisjB_bar⟩ :=
    exists_primitive_avoiding_ratio q f (redAbs q E.1).support hdisj
  let u : (QfFuncField ℚ)ˣ := toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) A) hAQ /
    toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) B) hBQ
  have hc_ord : ∀ v : Place ℚ,
      ordAt v (Units.map (algebraMap ℚ (QfFuncField ℚ)).toMonoidHom c) = 0 := fun v => by
    have hc_eq : c = Units.mk0 c.1 c.ne_zero := by ext; rfl
    rw [hc_eq]; exact ordAt_const_rat v c.ne_zero
  have hdisj_fE : Disjoint (divFuncRaw f).support E.1.support :=
    disjoint_of_disjoint_redAbs q hdisj
  have hdisj_uE : Disjoint (divFuncRaw u).support E.1.support := by
    have hdiv_u : divFuncRaw u = divFuncRaw f := by
      ext v
      rw [hf_eq, divFuncRaw_apply, divFuncRaw_apply, ordAt_mul, hc_ord v, zero_add]
    rwa [hdiv_u]
  have hev_eq : evalDiv f E.1 = evalDiv u E.1 := by
    rw [hf_eq, evalDiv_mul _ _ (fun v _ => hc_ord v) (ordAt_eq_zero_of_disj hdisj_uE),
      evalDiv_const_unit_rat c E.1, show degDiv E.1 = 0 from E.2, zpow_zero, one_mul]
  rw [hev_eq]
  obtain ⟨M0, hsplit⟩ := exists_splitting_numberField E.1
  let : FiniteDimensional ℚ M0 := M0.finiteDimensional
  let : NumberField M0 := ⟨⟩
  exact padicValRat_evalDiv_eq_zero_of_splitting_field q hA_bar hB_bar hAQ hBQ E
    hdisjA_bar hdisjB_bar hdisj_uE M0 hsplit

/-! ## Section 4: Good-Reduction Local Intersection Pairing `interGood` & All Six Axioms -/

/-- **Good-Reduction Local Intersection Pairing** `interGood q D E : ℤ` (`q ≠ 13`) on disjoint
degree-0 divisors `D, E : Stage2.Div0 ℚ`: pick any `f` with `redAbs q (D + div f)` disjoint
from `redAbs q E`, and set `interGood q D E := -padicValRat q (evalDiv f E.1)`. -/
noncomputable def interGood (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (D E : Div0 ℚ) : ℤ :=
  if _hDE : Disjoint D.1.support E.1.support then
    -padicValRat q (evalDiv (Classical.choose (exists_moving_func_ZMod q D (redAbs q E.1).support)) E.1)
  else 0

private lemma evalDiv_ne_zero_of_disj (f : (QfFuncField ℚ)ˣ) {E : Stage2.Div ℚ}
    (hdisj : Disjoint (divFuncRaw f).support E.support) : evalDiv f E ≠ 0 := by
  unfold evalDiv
  refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
  exact zpow_ne_zero _ (normRes_ne_zero v (ordAt_eq_zero_of_disj hdisj v hv))

private lemma disjoint_divFunc_of_moved (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {D E : Div0 ℚ} (hDE : Disjoint D.1.support E.1.support)
    {f : (QfFuncField ℚ)ˣ} (hf : Disjoint (redAbs q (D.1 + divFuncRaw f)).support (redAbs q E.1).support) :
    Disjoint (divFuncRaw f).support E.1.support := by
  have hD'_disj : Disjoint (D.1 + divFuncRaw f).support E.1.support :=
    disjoint_of_disjoint_redAbs q hf
  rw [Finset.disjoint_right]; intro v hvE
  have h1 : (D.1 + divFuncRaw f) v = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hD'_disj hvE)
  have h2 : D.1 v = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hDE hvE)
  rw [Finsupp.add_apply, h2, zero_add] at h1
  exact Finsupp.notMem_support_iff.mpr h1

/-- **Axiom 1 (Moving-Lemma Invariance)**: `interGood q D E = -padicValRat q (evalDiv f E.1)`
for EVERY `f : (QfFuncField ℚ)ˣ` whose shifted divisor `D + div(f)` reduces disjointly from `E`. -/
theorem interGood_eq_neg_padicValRat (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {D E : Div0 ℚ} (hDE : Disjoint D.1.support E.1.support)
    (f : (QfFuncField ℚ)ˣ)
    (hf : Disjoint (redAbs q (D.1 + divFuncRaw f)).support (redAbs q E.1).support) :
    interGood q D E = -padicValRat q (evalDiv f E.1) := by
  unfold interGood
  simp only [hDE, ↓reduceDIte]
  set f0 := Classical.choose (exists_moving_func_ZMod q D (redAbs q E.1).support)
  have hf0 : Disjoint (redAbs q (D.1 + divFuncRaw f0)).support (redAbs q E.1).support :=
    Classical.choose_spec (exists_moving_func_ZMod q D (redAbs q E.1).support)
  have hdisj_f0 : Disjoint (divFuncRaw f0).support E.1.support :=
    disjoint_divFunc_of_moved q hDE hf0
  have hdisj_f : Disjoint (divFuncRaw f).support E.1.support :=
    disjoint_divFunc_of_moved q hDE hf
  have hdiff_div : divFuncRaw (f0 / f) = (D.1 + divFuncRaw f0) + (-(D.1 + divFuncRaw f)) := by
    ext v; simp only [divFuncRaw_apply, ordAt_div, Finsupp.add_apply, Finsupp.neg_apply]; ring
  have hdisj_ratio : Disjoint (redAbs q (divFuncRaw (f0 / f))).support (redAbs q E.1).support := by
    rw [hdiff_div]
    refine Disjoint.mono_left (support_redAbs_add_subset q _ _) ?_
    rw [Finset.disjoint_union_left, redAbs_neg]
    exact ⟨hf0, hf⟩
  have hval0 : padicValRat q (evalDiv (f0 / f) E.1) = 0 :=
    padicValRat_evalDiv_eq_zero_of_disj_redAbs q (f0 / f) E hdisj_ratio
  have hev_div : evalDiv (f0 / f) E.1 = evalDiv f0 E.1 / evalDiv f E.1 := by
    rw [div_eq_mul_inv, evalDiv_mul f0 f⁻¹ (ordAt_eq_zero_of_disj hdisj_f0)
      (fun v hv => by rw [ordAt_inv, ordAt_eq_zero_of_disj hdisj_f v hv, neg_zero]),
      evalDiv_inv_left f hdisj_f, div_eq_mul_inv]
  rw [hev_div, padicValRat.div (evalDiv_ne_zero_of_disj f0 hdisj_f0) (evalDiv_ne_zero_of_disj f hdisj_f)] at hval0
  omega

/-- **Axiom 2 (Disjoint Reduction Vanishing)**: if `redAbs q D` and `redAbs q E` are disjoint,
then `interGood q D E = 0`. -/
theorem interGood_eq_zero_of_disj_redAbs (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {D E : Div0 ℚ} (hdisj : Disjoint (redAbs q D.1).support (redAbs q E.1).support) :
    interGood q D E = 0 := by
  have hDE : Disjoint D.1.support E.1.support := disjoint_of_disjoint_redAbs q hdisj
  have h1 := interGood_eq_neg_padicValRat q hDE 1 (by simpa [divFuncRaw_one] using hdisj)
  rw [h1, evalDiv_one_left, padicValRat.one, neg_zero]

/-- **Axiom 3 (Symmetry)**: `interGood q D E = interGood q E D` for all `D, E : Div0 ℚ`
(4-line proof from `Stage2.weil_reciprocity` + Gauss-norm unit lemma!). -/
theorem interGood_symm (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)] (D E : Div0 ℚ) :
    interGood q D E = interGood q E D := by
  by_cases hDE : Disjoint D.1.support E.1.support
  · obtain ⟨f, hf⟩ := exists_moving_func_ZMod q D (redAbs q E.1).support
    obtain ⟨g, hg⟩ := exists_moving_func_ZMod q E
      ((redAbs q D.1).support ∪ (redAbs q (D.1 + divFuncRaw f)).support)
    have hg_D : Disjoint (redAbs q (E.1 + divFuncRaw g)).support (redAbs q D.1).support :=
      hg.mono_right Finset.subset_union_left
    have hg_D' : Disjoint (redAbs q (E.1 + divFuncRaw g)).support (redAbs q (D.1 + divFuncRaw f)).support :=
      hg.mono_right Finset.subset_union_right
    rw [interGood_eq_neg_padicValRat q hDE f hf, interGood_eq_neg_padicValRat q hDE.symm g hg_D]
    have hdisj_fE' : Disjoint (redAbs q (divFuncRaw f)).support (redAbs q (E.1 + divFuncRaw g)).support := by
      have heq : divFuncRaw f = (D.1 + divFuncRaw f) + (-D.1) := by abel
      rw [heq]
      refine Disjoint.mono_left (support_redAbs_add_subset q _ _) ?_
      rw [Finset.disjoint_union_left, redAbs_neg]
      exact ⟨hg_D'.symm, hg_D.symm⟩
    have hdisj_gD' : Disjoint (redAbs q (divFuncRaw g)).support (redAbs q (D.1 + divFuncRaw f)).support := by
      have heq : divFuncRaw g = (E.1 + divFuncRaw g) + (-E.1) := by abel
      rw [heq]
      refine Disjoint.mono_left (support_redAbs_add_subset q _ _) ?_
      rw [Finset.disjoint_union_left, redAbs_neg]
      exact ⟨hg_D', hf.symm⟩
    have hdisj_fg : Disjoint (divFuncRaw f).support (divFuncRaw g).support := by
      have h1 : Disjoint (divFuncRaw f).support (E.1 + divFuncRaw g).support :=
        disjoint_of_disjoint_redAbs q hdisj_fE'
      have h2 : Disjoint (divFuncRaw f).support E.1.support :=
        disjoint_divFunc_of_moved q hDE hf
      rw [Finset.disjoint_left]; intro v hvf hvg
      have ha : (E.1 + divFuncRaw g) v = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h1 hvf)
      have hb : E.1 v = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h2 hvf)
      rw [Finsupp.add_apply, hb, zero_add] at ha
      exact Finsupp.mem_support_iff.mp hvg ha
    let E' : Div0 ℚ := ⟨E.1 + divFuncRaw g, by change degDiv (E.1 + divFuncRaw g) = 0; rw [map_add, show degDiv E.1 = 0 from E.2, degDiv_divFuncRaw, add_zero]⟩
    let D' : Div0 ℚ := ⟨D.1 + divFuncRaw f, by change degDiv (D.1 + divFuncRaw f) = 0; rw [map_add, show degDiv D.1 = 0 from D.2, degDiv_divFuncRaw, add_zero]⟩
    have hv_fE' : padicValRat q (evalDiv f E'.1) = 0 :=
      padicValRat_evalDiv_eq_zero_of_disj_redAbs q f E' hdisj_fE'
    have hv_gD' : padicValRat q (evalDiv g D'.1) = 0 :=
      padicValRat_evalDiv_eq_zero_of_disj_redAbs q g D' hdisj_gD'
    have hdisj_fE : Disjoint (divFuncRaw f).support E.1.support := disjoint_divFunc_of_moved q hDE hf
    have hdisj_gD : Disjoint (divFuncRaw g).support D.1.support := disjoint_divFunc_of_moved q hDE.symm hg_D
    have hprod_f : evalDiv f E'.1 = evalDiv f E.1 * evalDiv f (divFuncRaw g) :=
      evalDiv_add f (ordAt_eq_zero_of_disj hdisj_fE) (ordAt_eq_zero_of_disj hdisj_fg)
    have hprod_g : evalDiv g D'.1 = evalDiv g D.1 * evalDiv g (divFuncRaw f) :=
      evalDiv_add g (ordAt_eq_zero_of_disj hdisj_gD) (ordAt_eq_zero_of_disj hdisj_fg.symm)
    have hval_f : padicValRat q (evalDiv f E.1) + padicValRat q (evalDiv f (divFuncRaw g)) = 0 := by
      rw [← padicValRat.mul (evalDiv_ne_zero_of_disj f hdisj_fE) (evalDiv_ne_zero_of_disj f hdisj_fg),
        ← hprod_f, hv_fE']
    have hval_g : padicValRat q (evalDiv g D.1) + padicValRat q (evalDiv g (divFuncRaw f)) = 0 := by
      rw [← padicValRat.mul (evalDiv_ne_zero_of_disj g hdisj_gD) (evalDiv_ne_zero_of_disj g hdisj_fg.symm),
        ← hprod_g, hv_gD']
    have hweil : evalDiv f (divFuncRaw g) = evalDiv g (divFuncRaw f) :=
      weil_reciprocity (f := f) (g := g) hdisj_fg
    rw [hweil] at hval_f
    omega
  · have hED : ¬ Disjoint E.1.support D.1.support := fun h => hDE h.symm
    simp [interGood, hDE, hED]

/-- **Axiom 4a (Left Additivity)**: `interGood q (D1 + D2) E = interGood q D1 E + interGood q D2 E`. -/
theorem interGood_add_left (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {D1 D2 E : Div0 ℚ}
    (h1 : Disjoint D1.1.support E.1.support) (h2 : Disjoint D2.1.support E.1.support) :
    interGood q (D1 + D2) E = interGood q D1 E + interGood q D2 E := by
  have h12 : Disjoint (D1 + D2).1.support E.1.support :=
    Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨h1, h2⟩)
  obtain ⟨f1, hf1⟩ := exists_moving_func_ZMod q D1 (redAbs q E.1).support
  obtain ⟨f2, hf2⟩ := exists_moving_func_ZMod q D2 (redAbs q E.1).support
  have hf12 : Disjoint (redAbs q ((D1 + D2).1 + divFuncRaw (f1 * f2))).support (redAbs q E.1).support := by
    have heq : (D1 + D2).1 + divFuncRaw (f1 * f2) = (D1.1 + divFuncRaw f1) + (D2.1 + divFuncRaw f2) := by
      change D1.1 + D2.1 + divFuncRaw (f1 * f2) = _
      rw [divFuncRaw_mul]; abel
    rw [heq]
    exact Disjoint.mono_left (support_redAbs_add_subset q _ _) (Finset.disjoint_union_left.mpr ⟨hf1, hf2⟩)
  rw [interGood_eq_neg_padicValRat q h12 (f1 * f2) hf12,
    interGood_eq_neg_padicValRat q h1 f1 hf1,
    interGood_eq_neg_padicValRat q h2 f2 hf2]
  have hd1 := disjoint_divFunc_of_moved q h1 hf1
  have hd2 := disjoint_divFunc_of_moved q h2 hf2
  rw [evalDiv_mul f1 f2 (ordAt_eq_zero_of_disj hd1) (ordAt_eq_zero_of_disj hd2),
    padicValRat.mul (evalDiv_ne_zero_of_disj f1 hd1) (evalDiv_ne_zero_of_disj f2 hd2)]
  ring

/-- **Axiom 4b (Right Additivity)**: `interGood q D (E1 + E2) = interGood q D E1 + interGood q D E2`. -/
theorem interGood_add_right (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {D E1 E2 : Div0 ℚ}
    (h1 : Disjoint D.1.support E1.1.support) (h2 : Disjoint D.1.support E2.1.support) :
    interGood q D (E1 + E2) = interGood q D E1 + interGood q D E2 := by
  rw [interGood_symm, interGood_add_left q h1.symm h2.symm, interGood_symm q E1 D, interGood_symm q E2 D]

theorem interGood_zero_left (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)] (E : Div0 ℚ) :
    interGood q 0 E = 0 :=
  interGood_eq_zero_of_disj_redAbs q (by change Disjoint (redAbs q 0).support _; rw [redAbs_zero]; simp)

theorem interGood_neg_left (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {D E : Div0 ℚ} (hDE : Disjoint D.1.support E.1.support) :
    interGood q (-D) E = -interGood q D E := by
  have h0 : interGood q (D + (-D)) E = 0 := by rw [add_neg_cancel]; exact interGood_zero_left q E
  have hneg : Disjoint (-D).1.support E.1.support := by
    change Disjoint (-D.1).support E.1.support; rwa [Finsupp.support_neg]
  rw [interGood_add_left q hDE hneg] at h0
  omega

/-- **Axiom 5 (Principal Divisor Rule)**: `interGood q (divFunc f) E = padicValRat q (evalDiv f E.1)`! -/
theorem interGood_divFunc (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (f : (QfFuncField ℚ)ˣ) (E : Div0 ℚ)
    (hdisj : Disjoint (divFuncRaw f).support E.1.support) :
    interGood q (divFunc f) E = padicValRat q (evalDiv f E.1) := by
  have hmv : Disjoint (redAbs q ((divFunc f).1 + divFuncRaw f⁻¹)).support (redAbs q E.1).support := by
    change Disjoint (redAbs q (divFuncRaw f + divFuncRaw f⁻¹)).support _
    rw [divFuncRaw_inv, add_neg_cancel, redAbs_zero]; simp
  rw [interGood_eq_neg_padicValRat q hdisj f⁻¹ hmv, evalDiv_inv_left f hdisj, padicValRat.inv, neg_neg]

private structure OKPt (K : Type) [Field K] [NumberField K] where
  x : NumberField.RingOfIntegers K
  y : NumberField.RingOfIntegers K
  z : NumberField.RingOfIntegers K
  hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0
  hQ : qfPoly (algebraMap (NumberField.RingOfIntegers K) K x)
    (algebraMap (NumberField.RingOfIntegers K) K y)
    (algebraMap (NumberField.RingOfIntegers K) K z) = 0

private lemma OKPt.hneK {K : Type} [Field K] [NumberField K] (p : OKPt K) :
    algebraMap (NumberField.RingOfIntegers K) K p.x ≠ 0 ∨
    algebraMap (NumberField.RingOfIntegers K) K p.y ≠ 0 ∨
    algebraMap (NumberField.RingOfIntegers K) K p.z ≠ 0 := by
  let OK := NumberField.RingOfIntegers K
  rcases p.hne with h | h | h
  · exact Or.inl fun h0 => h (FaithfulSMul.algebraMap_injective OK K (h0.trans (map_zero _).symm))
  · exact Or.inr (Or.inl fun h0 => h (FaithfulSMul.algebraMap_injective OK K (h0.trans (map_zero _).symm)))
  · exact Or.inr (Or.inr fun h0 => h (FaithfulSMul.algebraMap_injective OK K (h0.trans (map_zero _).symm)))

private noncomputable def OKPt.toQfPoint {K : Type} [Field K] [NumberField K] (p : OKPt K) : QfPoint K :=
  mkPt (algebraMap (NumberField.RingOfIntegers K) K p.x)
    (algebraMap (NumberField.RingOfIntegers K) K p.y)
    (algebraMap (NumberField.RingOfIntegers K) K p.z) p.hneK p.hQ

private lemma fact_thirteen_ne_zero_residueField
    (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (R : Type) [CommRing R] [IsLocalRing R]
    (hq_mem_max : (q : R) ∈ IsLocalRing.maximalIdeal R) :
    Fact ((13 : IsLocalRing.ResidueField R) ≠ 0) := ⟨by
  let k := IsLocalRing.ResidueField R
  have hqk_zero : (q : k) = 0 := by
    have h1 : IsLocalRing.residue R (q : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq_mem_max
    simpa using h1
  have : CharP k q := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hqk_zero
  let ιk : ZMod q →+* k := ZMod.castHom (dvd_refl q) k
  intro h13
  have h13_z : ιk (13 : ZMod q) = 0 := by rw [map_ofNat]; exact h13
  exact (Fact.out : (13 : ZMod q) ≠ 0) (ιk.injective (h13_z.trans (map_zero ιk).symm))⟩

private lemma redAbs_disj_of_DVR
    (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {D E : Div0 ℚ}
    (K : Type) [Field K] [NumberField K]
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra (NumberField.RingOfIntegers K) R] [Algebra R K] [IsFractionRing R K]
    [IsScalarTower (NumberField.RingOfIntegers K) R K]
    [Fact ((13 : IsLocalRing.ResidueField R) ≠ 0)]
    (hq_mem_max : (q : R) ∈ IsLocalRing.maximalIdeal R)
    (hspec_disj : Disjoint
      (specDiv R (IsLocalRing.residue R) (mapDiv (Rat.castHom K) (divPosPart D.1 + divNegPart D.1))).support
      (specDiv R (IsLocalRing.residue R) (mapDiv (Rat.castHom K) (divPosPart E.1 + divNegPart E.1))).support) :
    Disjoint (redAbs q D.1).support (redAbs q E.1).support := by
  let k := IsLocalRing.ResidueField R
  let ψ : R →+* k := IsLocalRing.residue R
  have hqk_zero : (q : k) = 0 := by
    have h1 : ψ (q : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq_mem_max
    simpa using h1
  have : CharP k q := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hqk_zero
  let ιk : ZMod q →+* k := ZMod.castHom (dvd_refl q) k
  have hcomm : ψ.comp (Int.castRingHom R) = ιk.comp (Int.castRingHom (ZMod q)) := by
    apply RingHom.ext; intro n; simp [ιk]
  rw [specDiv_mapDiv_eq_mapDiv_redDiv_ZMod q ψ ιk hcomm (divPosPart D.1 + divNegPart D.1),
    specDiv_mapDiv_eq_mapDiv_redDiv_ZMod q ψ ιk hcomm (divPosPart E.1 + divNegPart E.1)] at hspec_disj
  have hDabs_red : redDiv_ZMod q (divPosPart D.1 + divNegPart D.1) = redAbs q D.1 := by
    dsimp only [redAbs]; rw [map_add]
  have hEabs_red : redDiv_ZMod q (divPosPart E.1 + divNegPart E.1) = redAbs q E.1 := by
    dsimp only [redAbs]; rw [map_add]
  rw [hDabs_red, hEabs_red] at hspec_disj
  rw [Finset.disjoint_left]; intro v hvD hvE
  have hv1 : Finsupp.single v (1 : ℤ) ≤ redAbs q D.1 := fun u => by
    by_cases huv : u = v
    · subst huv
      have hnn := redAbs_nonneg q D.1 u; simp only [Finsupp.zero_apply] at hnn
      have hne := Finsupp.mem_support_iff.mp hvD; simp; omega
    · simp [Ne.symm huv]; exact redAbs_nonneg q D.1 u
  have hv2 : Finsupp.single v (1 : ℤ) ≤ redAbs q E.1 := fun u => by
    by_cases huv : u = v
    · subst huv
      have hnn := redAbs_nonneg q E.1 u; simp only [Finsupp.zero_apply] at hnn
      have hne := Finsupp.mem_support_iff.mp hvE; simp; omega
    · simp [Ne.symm huv]; exact redAbs_nonneg q E.1 u
  have hmap_mono : ∀ {X Y : Stage2.Div (ZMod q)}, X ≤ Y → mapDiv ιk X ≤ mapDiv ιk Y := fun h => by
    have hnn := mapDiv_nonneg ιk (sub_nonneg.mpr h); rw [map_sub] at hnn; exact sub_nonneg.mp hnn
  have hdeg : degDiv (mapDiv ιk (Finsupp.single v 1)) = (placeDeg v : ℤ) := by
    rw [degDiv_mapDiv, degDiv_single]; ring
  have hne0 : mapDiv ιk (Finsupp.single v 1) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hdeg; have := placeDeg_pos v; omega
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hne0
  have hw_pos : 0 < mapDiv ιk (Finsupp.single v 1) w :=
    lt_of_le_of_ne (mapDiv_nonneg ιk (Finsupp.single_nonneg.mpr (by norm_num)) w)
      (Ne.symm (Finsupp.mem_support_iff.mp hw))
  have hwD : w ∈ (mapDiv ιk (redAbs q D.1)).support :=
    Finsupp.mem_support_iff.mpr (by have := hmap_mono hv1 w; omega)
  have hwE : w ∈ (mapDiv ιk (redAbs q E.1)).support :=
    Finsupp.mem_support_iff.mpr (by have := hmap_mono hv2 w; omega)
  exact Finset.disjoint_left.mp hspec_disj hwD hwE

private lemma specDiv_disj_of_DVR
    (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {Dabs Eabs : Stage2.Div ℚ}
    (K : Type) [Field K] [NumberField K]
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra (NumberField.RingOfIntegers K) R] [Algebra R K] [IsFractionRing R K]
    [IsScalarTower (NumberField.RingOfIntegers K) R K]
    [Fact ((13 : IsLocalRing.ResidueField R) ≠ 0)]
    (pt : ∀ v ∈ (mapDiv (Rat.castHom K) Dabs).support ∪ (mapDiv (Rat.castHom K) Eabs).support, OKPt K)
    (hpt : ∀ v (hv : v ∈ (mapDiv (Rat.castHom K) Dabs).support ∪ (mapDiv (Rat.castHom K) Eabs).support),
      ptPlace (pt v hv).toQfPoint = v)
    (hred_all : ∀ v (hv : v ∈ (mapDiv (Rat.castHom K) Dabs).support ∪ (mapDiv (Rat.castHom K) Eabs).support),
      IsLocalRing.residue R (algebraMap (NumberField.RingOfIntegers K) R (pt v hv).x) ≠ 0 ∨
      IsLocalRing.residue R (algebraMap (NumberField.RingOfIntegers K) R (pt v hv).y) ≠ 0 ∨
      IsLocalRing.residue R (algebraMap (NumberField.RingOfIntegers K) R (pt v hv).z) ≠ 0)
    (hminor_all : ∀ u (hu : u ∈ (mapDiv (Rat.castHom K) Dabs).support)
      v (hv : v ∈ (mapDiv (Rat.castHom K) Eabs).support),
      let pu := pt u (Finset.mem_union_left _ hu)
      let pv := pt v (Finset.mem_union_right _ hv)
      IsLocalRing.residue R (algebraMap (NumberField.RingOfIntegers K) R (pu.x * pv.y - pu.y * pv.x)) ≠ 0 ∨
      IsLocalRing.residue R (algebraMap (NumberField.RingOfIntegers K) R (pu.x * pv.z - pu.z * pv.x)) ≠ 0 ∨
      IsLocalRing.residue R (algebraMap (NumberField.RingOfIntegers K) R (pu.y * pv.z - pu.z * pv.y)) ≠ 0) :
    Disjoint (specDiv R (IsLocalRing.residue R) (mapDiv (Rat.castHom K) Dabs)).support
      (specDiv R (IsLocalRing.residue R) (mapDiv (Rat.castHom K) Eabs)).support := by
  let OK := NumberField.RingOfIntegers K
  let k := IsLocalRing.ResidueField R
  let ψ : R →+* k := IsLocalRing.residue R
  have hspec_pt_eq : ∀ (v : Place K)
      (hv : v ∈ (mapDiv (Rat.castHom K) Dabs).support ∪ (mapDiv (Rat.castHom K) Eabs).support),
      let p := pt v hv
      ∃ (hQk : qfPoly (ψ (algebraMap OK R p.x)) (ψ (algebraMap OK R p.y)) (ψ (algebraMap OK R p.z)) = 0),
        specDiv R ψ (Finsupp.single v 1) =
          Finsupp.single (ptPlace (mkPt (ψ (algebraMap OK R p.x)) (ψ (algebraMap OK R p.y)) (ψ (algebraMap OK R p.z)) (hred_all v hv) hQk)) 1 := by
    intro v hv
    set p := pt v hv
    have hQR : qfPoly (algebraMap OK R p.x) (algebraMap OK R p.y) (algebraMap OK R p.z) = 0 := by
      apply IsFractionRing.injective R K; rw [map_zero]
      have h1 : algebraMap R K (qfPoly (algebraMap OK R p.x) (algebraMap OK R p.y) (algebraMap OK R p.z)) =
          qfPoly (algebraMap OK K p.x) (algebraMap OK K p.y) (algebraMap OK K p.z) := by
        simp [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat, ← IsScalarTower.algebraMap_apply OK R K]
      rw [h1, p.hQ]
    have hQk : qfPoly (ψ (algebraMap OK R p.x)) (ψ (algebraMap OK R p.y)) (ψ (algebraMap OK R p.z)) = 0 := by
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ψ hQR
    refine ⟨hQk, ?_⟩
    conv_lhs => rw [← hpt v hv]
    rw [specDiv_ptPlace (R := R) ψ]
    have hpt_eq : specPt R ψ p.toQfPoint =
        mkPt (ψ (algebraMap OK R p.x)) (ψ (algebraMap OK R p.y)) (ψ (algebraMap OK R p.z)) (hred_all v hv) hQk := by
      have h1 := specPt_mkPt_primitive (R := R) (K := K) ψ hQR (hred_all v hv)
      have hp_mk : p.toQfPoint =
          mkPt (algebraMap R K (algebraMap OK R p.x)) (algebraMap R K (algebraMap OK R p.y))
            (algebraMap R K (algebraMap OK R p.z))
            (by simpa only [← IsScalarTower.algebraMap_apply OK R K] using p.hneK)
            (by simpa only [← IsScalarTower.algebraMap_apply OK R K] using p.hQ) := by
        apply mkPt_eq_iff.mpr
        exact ⟨1, one_ne_zero,
          by simp [← IsScalarTower.algebraMap_apply OK R K]; rfl,
          by simp [← IsScalarTower.algebraMap_apply OK R K]; rfl,
          by simp [← IsScalarTower.algebraMap_apply OK R K]; rfl⟩
      rw [hp_mk]
      exact h1
    rw [hpt_eq]
  have hsupp_sub : ∀ (X : Stage2.Div K),
      (specDiv R ψ X).support ⊆ X.support.biUnion (fun v => (specDiv R ψ (Finsupp.single v 1)).support) := by
    intro X
    conv_lhs => rw [← Finsupp.sum_single X]
    change (specDiv R ψ (∑ v ∈ X.support, Finsupp.single v (X v))).support ⊆ _
    rw [map_sum]
    refine Finset.Subset.trans (finsupp_support_sum_subset _ _) (Finset.biUnion_mono fun v _ => ?_)
    rw [show Finsupp.single v (X v) = X v • Finsupp.single v (1 : ℤ) by ext u; simp, map_zsmul]
    exact Finsupp.support_smul
  rw [Finset.disjoint_left]; intro w hwD hwE
  rcases Finset.mem_biUnion.mp (hsupp_sub _ hwD) with ⟨u, hu, hwu⟩
  rcases Finset.mem_biUnion.mp (hsupp_sub _ hwE) with ⟨v, hv, hwv⟩
  obtain ⟨hQk_u, hsu⟩ := hspec_pt_eq u (Finset.mem_union_left _ hu)
  obtain ⟨hQk_v, hsv⟩ := hspec_pt_eq v (Finset.mem_union_right _ hv)
  rw [hsu, Finsupp.mem_support_iff] at hwu
  rw [hsv, Finsupp.mem_support_iff] at hwv
  have hwu_eq : w = ptPlace (mkPt _ _ _ (hred_all u (Finset.mem_union_left _ hu)) hQk_u) := by
    by_contra hne; exact hwu (Finsupp.single_eq_of_ne (fun h => hne h))
  have hwv_eq : w = ptPlace (mkPt _ _ _ (hred_all v (Finset.mem_union_right _ hv)) hQk_v) := by
    by_contra hne; exact hwv (Finsupp.single_eq_of_ne (fun h => hne h))
  have hpt_eq : mkPt _ _ _ (hred_all u (Finset.mem_union_left _ hu)) hQk_u =
      mkPt _ _ _ (hred_all v (Finset.mem_union_right _ hv)) hQk_v :=
    ptPlace_injective k (hwu_eq.symm.trans hwv_eq)
  rcases mkPt_eq_iff.mp hpt_eq with ⟨c, _, hx, hy, hz⟩
  rcases hminor_all u hu v hv with h1 | h2 | h3
  · apply h1; simp only [map_sub, map_mul, hx, hy]; ring
  · apply h2; simp only [map_sub, map_mul, hx, hz]; ring
  · apply h3; simp only [map_sub, map_mul, hy, hz]; ring

private lemma interGood_eventually_zero_of_splitting_field
    {D E : Div0 ℚ} (hDE : Disjoint D.1.support E.1.support)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hsplit : ∀ v ∈ (mapDiv (Rat.castHom K) (divPosPart (divPosPart D.1 + divNegPart D.1 + divPosPart E.1 + divNegPart E.1))).support ∪
      (mapDiv (Rat.castHom K) (divNegPart (divPosPart D.1 + divNegPart D.1 + divPosPart E.1 + divNegPart E.1))).support,
      ∃ P : QfPoint K, ptPlace P = v) :
    ∃ B : ℕ, ∀ (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)],
      B < q → interGood q D E = 0 := by
  let OK := NumberField.RingOfIntegers K
  let Dabs : Stage2.Div ℚ := divPosPart D.1 + divNegPart D.1
  let Eabs : Stage2.Div ℚ := divPosPart E.1 + divNegPart E.1
  have hDabs_nn : 0 ≤ Dabs := add_nonneg (divPosPart_nonneg D.1) (divNegPart_nonneg D.1)
  have hEabs_nn : 0 ≤ Eabs := add_nonneg (divPosPart_nonneg E.1) (divNegPart_nonneg E.1)
  have hDE_abs : Disjoint Dabs.support Eabs.support := by
    rw [Finset.disjoint_left]; intro v hvD hvE
    have hD_supp : Dabs.support = D.1.support := by
      ext u; simp only [Dabs, Finsupp.mem_support_iff, Finsupp.add_apply, divPosPart, divNegPart,
        Finsupp.mapRange_apply]; omega
    have hE_supp : Eabs.support = E.1.support := by
      ext u; simp only [Eabs, Finsupp.mem_support_iff, Finsupp.add_apply, divPosPart, divNegPart,
        Finsupp.mapRange_apply]; omega
    rw [hD_supp] at hvD; rw [hE_supp] at hvE
    exact Finset.disjoint_left.mp hDE hvD hvE
  have hDE_K : Disjoint (mapDiv (Rat.castHom K) Dabs).support (mapDiv (Rat.castHom K) Eabs).support :=
    disjoint_mapDiv_eff (Rat.castHom K) hDabs_nn hEabs_nn hDE_abs
  have hsplit_DE : ∀ v ∈ (mapDiv (Rat.castHom K) Dabs).support ∪ (mapDiv (Rat.castHom K) Eabs).support,
      ∃ P : QfPoint K, ptPlace P = v := by
    intro v hv
    have hle : Dabs + Eabs = divPosPart (Dabs + Eabs) := by
      ext u; have h := add_nonneg hDabs_nn hEabs_nn u
      simp only [divPosPart, Finsupp.mapRange_apply, Finsupp.zero_apply] at h ⊢; omega
    have hv_sum : v ∈ (mapDiv (Rat.castHom K) (divPosPart (Dabs + Eabs))).support := by
      rw [← hle, map_add, Finsupp.mem_support_iff, Finsupp.add_apply]
      have h1 := mapDiv_nonneg (Rat.castHom K) hDabs_nn v
      have h2 := mapDiv_nonneg (Rat.castHom K) hEabs_nn v
      simp only [Finsupp.zero_apply] at h1 h2
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · have := Finsupp.mem_support_iff.mp hv1; omega
      · have := Finsupp.mem_support_iff.mp hv2; omega
    exact hsplit v (Finset.mem_union_left _ (by
      have heq : Dabs + Eabs = divPosPart D.1 + divNegPart D.1 + divPosPart E.1 + divNegPart E.1 := by
        dsimp only [Dabs, Eabs]; abel
      rwa [← heq]))
  let suppD := (mapDiv (Rat.castHom K) Dabs).support
  let suppE := (mapDiv (Rat.castHom K) Eabs).support
  have hex_OK : ∀ v ∈ suppD ∪ suppE, ∃ p : OKPt K, ptPlace p.toQfPoint = v := by
    intro v hv
    obtain ⟨P, rfl⟩ := hsplit_DE v hv
    induction P using Quotient.inductionOn with
    | h t =>
      obtain ⟨nx, dx, hdx, hdivx⟩ := IsFractionRing.div_surjective OK t.x
      obtain ⟨ny, dy, hdy, hdivy⟩ := IsFractionRing.div_surjective OK t.y
      obtain ⟨nz, dz, hdz, hdivz⟩ := IsFractionRing.div_surjective OK t.z
      have hdx0 : dx ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hdx
      have hdy0 : dy ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hdy
      have hdz0 : dz ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hdz
      let dd : OK := dx * dy * dz
      have hdd0 : dd ≠ 0 := mul_ne_zero (mul_ne_zero hdx0 hdy0) hdz0
      have hddK : algebraMap OK K dd ≠ 0 := fun h => hdd0 (FaithfulSMul.algebraMap_injective OK K (h.trans (map_zero _).symm))
      let x : OK := nx * dy * dz
      let y : OK := ny * dx * dz
      let z : OK := nz * dx * dy
      have hxK : algebraMap OK K x = algebraMap OK K dd * t.x := by
        have hdxK : algebraMap OK K dx ≠ 0 := fun h => hdx0 (FaithfulSMul.algebraMap_injective OK K (h.trans (map_zero _).symm))
        rw [← hdivx]; simp only [x, dd, map_mul]; field_simp [hdxK]
      have hyK : algebraMap OK K y = algebraMap OK K dd * t.y := by
        have hdyK : algebraMap OK K dy ≠ 0 := fun h => hdy0 (FaithfulSMul.algebraMap_injective OK K (h.trans (map_zero _).symm))
        rw [← hdivy]; simp only [y, dd, map_mul]; field_simp [hdyK]
      have hzK : algebraMap OK K z = algebraMap OK K dd * t.z := by
        have hdzK : algebraMap OK K dz ≠ 0 := fun h => hdz0 (FaithfulSMul.algebraMap_injective OK K (h.trans (map_zero _).symm))
        rw [← hdivz]; simp only [z, dd, map_mul]; field_simp [hdzK]
      have hne_OK : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
        rcases t.hne with h | h | h
        · left; intro hx0; apply h; exact (mul_eq_zero.mp (by rw [← hxK, hx0, map_zero])).resolve_left hddK
        · right; left; intro hy0; apply h; exact (mul_eq_zero.mp (by rw [← hyK, hy0, map_zero])).resolve_left hddK
        · right; right; intro hz0; apply h; exact (mul_eq_zero.mp (by rw [← hzK, hz0, map_zero])).resolve_left hddK
      have hQK : qfPoly (algebraMap OK K x) (algebraMap OK K y) (algebraMap OK K z) = 0 := by
        rw [hxK, hyK, hzK, qfPoly_homog, t.hQ, mul_zero]
      exact ⟨⟨x, y, z, hne_OK, hQK⟩, congrArg ptPlace (Quotient.sound ⟨algebraMap OK K dd, hddK, hxK, hyK, hzK⟩)⟩
  let normBound : OK → ℕ := fun a => (Algebra.norm ℤ a).natAbs
  have hnorm_pos : ∀ a : OK, a ≠ 0 → 0 < normBound a := fun a ha => by
    apply Int.natAbs_pos.mpr
    intro h0
    have hK0 : Algebra.norm ℚ (algebraMap OK K a) = 0 := by
      have h := Algebra.coe_norm_int (K := K) a
      rw [h0, Int.cast_zero] at h; exact h.symm
    have haK : algebraMap OK K a = 0 := (Algebra.norm_eq_zero_iff).mp hK0
    exact ha (FaithfulSMul.algebraMap_injective OK K (haK.trans (map_zero _).symm))
  have hdvd_normZ : ∀ a : OK, a ∣ algebraMap ℤ OK (Algebra.norm ℤ a) := fun a => by
    have h1 := NumberField.RingOfIntegers.dvd_norm ℚ a
    have h2 : algebraMap (NumberField.RingOfIntegers ℚ) OK (NumberField.RingOfIntegers.norm ℚ a) =
        algebraMap ℤ OK (Algebra.norm ℤ a) := by
      apply FaithfulSMul.algebraMap_injective OK K
      change (algebraMap (NumberField.RingOfIntegers ℚ) OK (NumberField.RingOfIntegers.norm ℚ a) : K) = _
      rw [NumberField.RingOfIntegers.coe_algebraMap_norm ℚ a, ← Algebra.coe_norm_int (K := K) a]
      simp
    rwa [h2] at h1
  let pt : ∀ v ∈ suppD ∪ suppE, OKPt K := fun v hv => Classical.choose (hex_OK v hv)
  have hpt : ∀ v (hv : v ∈ suppD ∪ suppE), ptPlace (pt v hv).toQfPoint = v :=
    fun v hv => Classical.choose_spec (hex_OK v hv)
  have hminor : ∀ (u : suppD) (v : suppE),
      let pu := pt u.1 (Finset.mem_union_left _ u.2)
      let pv := pt v.1 (Finset.mem_union_right _ v.2)
      pu.x * pv.y - pu.y * pv.x ≠ 0 ∨ pu.x * pv.z - pu.z * pv.x ≠ 0 ∨ pu.y * pv.z - pu.z * pv.y ≠ 0 := by
    intro u v
    dsimp only
    set pu := pt u.1 (Finset.mem_union_left _ u.2)
    set pv := pt v.1 (Finset.mem_union_right _ v.2)
    have hpu_eq : ptPlace pu.toQfPoint = u.1 := hpt u.1 (Finset.mem_union_left _ u.2)
    have hpv_eq : ptPlace pv.toQfPoint = v.1 := hpt v.1 (Finset.mem_union_right _ v.2)
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    have huv_ne : u.1 ≠ v.1 := fun h => Finset.disjoint_left.mp hDE_K u.2 (h ▸ v.2)
    apply huv_ne
    rw [← hpu_eq, ← hpv_eq]
    congr 1; apply mkPt_eq_iff.mpr
    have h1K : algebraMap OK K pu.x * algebraMap OK K pv.y = algebraMap OK K pu.y * algebraMap OK K pv.x :=
      sub_eq_zero.mp (by rw [← map_mul, ← map_mul, ← map_sub, h1, map_zero])
    have h2K : algebraMap OK K pu.x * algebraMap OK K pv.z = algebraMap OK K pu.z * algebraMap OK K pv.x :=
      sub_eq_zero.mp (by rw [← map_mul, ← map_mul, ← map_sub, h2, map_zero])
    have h3K : algebraMap OK K pu.y * algebraMap OK K pv.z = algebraMap OK K pu.z * algebraMap OK K pv.y :=
      sub_eq_zero.mp (by rw [← map_mul, ← map_mul, ← map_sub, h3, map_zero])
    rcases pv.hne with hxv | hyv | hzv
    · have hxvK : algebraMap OK K pv.x ≠ 0 := fun h => hxv (FaithfulSMul.algebraMap_injective OK K (h.trans (map_zero _).symm))
      have hxuK : algebraMap OK K pu.x ≠ 0 := by
        intro h0
        rcases pu.hne with h | h | h
        · exact h (FaithfulSMul.algebraMap_injective OK K (h0.trans (map_zero _).symm))
        · rw [h0, zero_mul] at h1K; exact h (FaithfulSMul.algebraMap_injective OK K ((mul_eq_zero.mp h1K.symm).resolve_right hxvK |>.trans (map_zero _).symm))
        · rw [h0, zero_mul] at h2K; exact h (FaithfulSMul.algebraMap_injective OK K ((mul_eq_zero.mp h2K.symm).resolve_right hxvK |>.trans (map_zero _).symm))
      refine ⟨algebraMap OK K pu.x / algebraMap OK K pv.x, div_ne_zero hxuK hxvK,
        by change algebraMap OK K pu.x = algebraMap OK K pu.x / algebraMap OK K pv.x * algebraMap OK K pv.x; field_simp [hxvK],
        by change algebraMap OK K pu.y = algebraMap OK K pu.x / algebraMap OK K pv.x * algebraMap OK K pv.y; field_simp [hxvK]; linear_combination -h1K,
        by change algebraMap OK K pu.z = algebraMap OK K pu.x / algebraMap OK K pv.x * algebraMap OK K pv.z; field_simp [hxvK]; linear_combination -h2K⟩
    · have hyvK : algebraMap OK K pv.y ≠ 0 := fun h => hyv (FaithfulSMul.algebraMap_injective OK K (h.trans (map_zero _).symm))
      have hyuK : algebraMap OK K pu.y ≠ 0 := by
        intro h0
        rcases pu.hne with h | h | h
        · rw [h0, zero_mul] at h1K; exact h (FaithfulSMul.algebraMap_injective OK K ((mul_eq_zero.mp h1K).resolve_right hyvK |>.trans (map_zero _).symm))
        · exact h (FaithfulSMul.algebraMap_injective OK K (h0.trans (map_zero _).symm))
        · rw [h0, zero_mul] at h3K; exact h (FaithfulSMul.algebraMap_injective OK K ((mul_eq_zero.mp h3K.symm).resolve_right hyvK |>.trans (map_zero _).symm))
      refine ⟨algebraMap OK K pu.y / algebraMap OK K pv.y, div_ne_zero hyuK hyvK,
        by change algebraMap OK K pu.x = algebraMap OK K pu.y / algebraMap OK K pv.y * algebraMap OK K pv.x; field_simp [hyvK]; linear_combination h1K,
        by change algebraMap OK K pu.y = algebraMap OK K pu.y / algebraMap OK K pv.y * algebraMap OK K pv.y; field_simp [hyvK],
        by change algebraMap OK K pu.z = algebraMap OK K pu.y / algebraMap OK K pv.y * algebraMap OK K pv.z; field_simp [hyvK]; linear_combination -h3K⟩
    · have hzvK : algebraMap OK K pv.z ≠ 0 := fun h => hzv (FaithfulSMul.algebraMap_injective OK K (h.trans (map_zero _).symm))
      have hzuK : algebraMap OK K pu.z ≠ 0 := by
        intro h0
        rcases pu.hne with h | h | h
        · rw [h0, zero_mul] at h2K; exact h (FaithfulSMul.algebraMap_injective OK K ((mul_eq_zero.mp h2K).resolve_right hzvK |>.trans (map_zero _).symm))
        · rw [h0, zero_mul] at h3K; exact h (FaithfulSMul.algebraMap_injective OK K ((mul_eq_zero.mp h3K).resolve_right hzvK |>.trans (map_zero _).symm))
        · exact h (FaithfulSMul.algebraMap_injective OK K (h0.trans (map_zero _).symm))
      refine ⟨algebraMap OK K pu.z / algebraMap OK K pv.z, div_ne_zero hzuK hzvK,
        by change algebraMap OK K pu.x = algebraMap OK K pu.z / algebraMap OK K pv.z * algebraMap OK K pv.x; field_simp [hzvK]; linear_combination h2K,
        by change algebraMap OK K pu.y = algebraMap OK K pu.z / algebraMap OK K pv.z * algebraMap OK K pv.y; field_simp [hzvK]; linear_combination h3K,
        by change algebraMap OK K pu.z = algebraMap OK K pu.z / algebraMap OK K pv.z * algebraMap OK K pv.z; field_simp [hzvK]⟩
  let coordNorm (v : Place K) : ℕ :=
    if hv : v ∈ suppD ∪ suppE then
      let p := pt v hv
      max (normBound p.x) (max (normBound p.y) (normBound p.z))
    else 0
  let minorNorm (u : Place K) (v : Place K) : ℕ :=
    if hu : u ∈ suppD then
      if hv : v ∈ suppE then
        let pu := pt u (Finset.mem_union_left _ hu)
        let pv := pt v (Finset.mem_union_right _ hv)
        max (normBound (pu.x * pv.y - pu.y * pv.x))
          (max (normBound (pu.x * pv.z - pu.z * pv.x)) (normBound (pu.y * pv.z - pu.z * pv.y)))
      else 0
    else 0
  let B : ℕ := 13 + (suppD ∪ suppE).sup coordNorm + suppD.sup (fun u => suppE.sup (fun v => minorNorm u v))
  refine ⟨B, fun q _ _ hqB => ?_⟩
  apply interGood_eq_zero_of_disj_redAbs q
  let pZ : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hpZ_prime : pZ.IsPrime := (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp Fact.out)
  obtain ⟨𝔮, _, h𝔮_prime, h𝔮_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := ℤ) (S := OK) pZ ⊥ (by simp)
  have h𝔮_ne_bot : 𝔮 ≠ ⊥ := by
    intro h0
    have hq_mem : (q : ℤ) ∈ pZ := Ideal.subset_span (Set.mem_singleton _)
    rw [← h𝔮_over, h0, Ideal.mem_under, Ideal.mem_bot] at hq_mem
    have hq0 : (q : ℤ) = 0 := (map_eq_zero_iff (algebraMap ℤ OK) (FaithfulSMul.algebraMap_injective ℤ OK)).mp hq_mem
    exact (Fact.out : q.Prime).ne_zero (Int.ofNat_eq_zero.mp hq0)
  have hS_le : 𝔮.primeCompl ≤ nonZeroDivisors OK := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ 𝔮.zero_mem)
  let R := Localization.subalgebra K 𝔮.primeCompl hS_le
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain OK h𝔮_ne_bot R
  have hq_𝔮 : algebraMap ℤ OK q ∈ 𝔮 := by
    have hq_mem : (q : ℤ) ∈ pZ := Ideal.subset_span (Set.mem_singleton _)
    rw [← h𝔮_over, Ideal.mem_under] at hq_mem; exact hq_mem
  have hq_mem_max : (q : R) ∈ IsLocalRing.maximalIdeal R := by
    have hq_R : (q : R) = algebraMap OK R (algebraMap ℤ OK q) := by simp
    rw [hq_R]; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔮 _).mpr hq_𝔮
  have hnot_mem_𝔮 : ∀ a : OK, a ≠ 0 → normBound a < q → IsLocalRing.residue R (algebraMap OK R a) ≠ 0 := by
    intro a ha hlt h0
    have ha_𝔮 : a ∈ 𝔮 := (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔮 a).mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hnorm_mem : Algebra.norm ℤ a ∈ Ideal.under ℤ 𝔮 := by
      rw [Ideal.mem_under]
      rcases hdvd_normZ a with ⟨c, hc⟩
      rw [hc]
      exact 𝔮.mul_mem_right c ha_𝔮
    rw [h𝔮_over, Ideal.mem_span_singleton] at hnorm_mem
    have hdvd : q ∣ normBound a := Int.natCast_dvd.mp hnorm_mem
    have hle : q ≤ normBound a := Nat.le_of_dvd (hnorm_pos a ha) hdvd
    omega
  have hred_all : ∀ v (hv : v ∈ suppD ∪ suppE),
      IsLocalRing.residue R (algebraMap OK R (pt v hv).x) ≠ 0 ∨
      IsLocalRing.residue R (algebraMap OK R (pt v hv).y) ≠ 0 ∨
      IsLocalRing.residue R (algebraMap OK R (pt v hv).z) ≠ 0 := by
    intro v hv
    have hbound : max (normBound (pt v hv).x) (max (normBound (pt v hv).y) (normBound (pt v hv).z)) < q := by
      have hle : coordNorm v ≤ (suppD ∪ suppE).sup coordNorm := Finset.le_sup (f := coordNorm) hv
      have hcv : coordNorm v = max (normBound (pt v hv).x) (max (normBound (pt v hv).y) (normBound (pt v hv).z)) := by
        dsimp only [coordNorm]; simp [hv]
      rw [hcv] at hle
      dsimp only [B] at hqB; omega
    rcases (pt v hv).hne with hx | hy | hz
    · exact Or.inl (hnot_mem_𝔮 _ hx (by omega))
    · exact Or.inr (Or.inl (hnot_mem_𝔮 _ hy (by omega)))
    · exact Or.inr (Or.inr (hnot_mem_𝔮 _ hz (by omega)))
  have hminor_all : ∀ u (hu : u ∈ suppD) v (hv : v ∈ suppE),
      let pu := pt u (Finset.mem_union_left _ hu)
      let pv := pt v (Finset.mem_union_right _ hv)
      IsLocalRing.residue R (algebraMap OK R (pu.x * pv.y - pu.y * pv.x)) ≠ 0 ∨
      IsLocalRing.residue R (algebraMap OK R (pu.x * pv.z - pu.z * pv.x)) ≠ 0 ∨
      IsLocalRing.residue R (algebraMap OK R (pu.y * pv.z - pu.z * pv.y)) ≠ 0 := by
    intro u hu v hv
    dsimp only
    set pu := pt u (Finset.mem_union_left _ hu)
    set pv := pt v (Finset.mem_union_right _ hv)
    have hm_bound : max (normBound (pu.x * pv.y - pu.y * pv.x))
        (max (normBound (pu.x * pv.z - pu.z * pv.x)) (normBound (pu.y * pv.z - pu.z * pv.y))) < q := by
      have hle1 : minorNorm u v ≤ suppE.sup (fun v' => minorNorm u v') := Finset.le_sup (f := fun v' => minorNorm u v') hv
      have hle2 : suppE.sup (fun v' => minorNorm u v') ≤ suppD.sup (fun u' => suppE.sup (fun v' => minorNorm u' v')) :=
        Finset.le_sup (f := fun u' => suppE.sup (fun v' => minorNorm u' v')) hu
      have hmv : minorNorm u v = max (normBound (pu.x * pv.y - pu.y * pv.x))
          (max (normBound (pu.x * pv.z - pu.z * pv.x)) (normBound (pu.y * pv.z - pu.z * pv.y))) := by
        dsimp only [minorNorm]; simp only [hu, hv, ↓reduceDIte]; rfl
      rw [hmv] at hle1
      dsimp only [B] at hqB; omega
    rcases hminor ⟨u, hu⟩ ⟨v, hv⟩ with h1 | h2 | h3
    · exact Or.inl (hnot_mem_𝔮 _ h1 (by omega))
    · exact Or.inr (Or.inl (hnot_mem_𝔮 _ h2 (by omega)))
    · exact Or.inr (Or.inr (hnot_mem_𝔮 _ h3 (by omega)))
  have : Fact ((13 : IsLocalRing.ResidueField R) ≠ 0) :=
    fact_thirteen_ne_zero_residueField q R hq_mem_max
  have hspec_disj := specDiv_disj_of_DVR q K R pt hpt hred_all hminor_all
  exact redAbs_disj_of_DVR q K R hq_mem_max hspec_disj

/-- **Axiom 6 (Finite Support in `q`)**: for any fixed disjoint `D, E : Div0 ℚ`, there is a bound
`B : ℕ` such that for every prime `q > B` (`q ≠ 13`), `redAbs q D.1` and `redAbs q E.1` are
disjoint and hence `interGood q D E = 0`! -/
theorem interGood_eventually_zero {D E : Div0 ℚ} (hDE : Disjoint D.1.support E.1.support) :
    ∃ B : ℕ, ∀ (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)],
      B < q → interGood q D E = 0 := by
  obtain ⟨M0, hsplit⟩ := exists_splitting_numberField (divPosPart D.1 + divNegPart D.1 + divPosPart E.1 + divNegPart E.1)
  let : FiniteDimensional ℚ M0 := M0.finiteDimensional
  let : IsGalois ℚ M0 := M0.isGalois
  let : NumberField M0 := ⟨⟩
  exact interGood_eventually_zero_of_splitting_field hDE M0 hsplit

/-- **Rational-Point Disjoint-Reduction Vanishing**: if four rational points `Pa, Pb, Pc, Pd`
reduce mod `q` (`q ≠ 13`) so `{red Pa, red Pb}` is disjoint from `{red Pc, red Pd}`, then
`interGood q (Pa - Pb) (Pc - Pd) = 0`. -/
theorem interGood_four_rat_pts_zero (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {Pa Pb Pc Pd : QfPoint ℚ}
    (hac : redPt_ZMod q Pa ≠ redPt_ZMod q Pc) (had : redPt_ZMod q Pa ≠ redPt_ZMod q Pd)
    (hbc : redPt_ZMod q Pb ≠ redPt_ZMod q Pc) (hbd : redPt_ZMod q Pb ≠ redPt_ZMod q Pd) :
    let D : Div0 ℚ := ⟨Finsupp.single (ptPlace Pa) 1 - Finsupp.single (ptPlace Pb) 1, by
      show degDiv _ = 0
      rw [map_sub, degDiv_single, degDiv_single, placeDeg_ptPlace, placeDeg_ptPlace, sub_self]⟩
    let E : Div0 ℚ := ⟨Finsupp.single (ptPlace Pc) 1 - Finsupp.single (ptPlace Pd) 1, by
      show degDiv _ = 0
      rw [map_sub, degDiv_single, degDiv_single, placeDeg_ptPlace, placeDeg_ptPlace, sub_self]⟩
    interGood q D E = 0 := by
  intro D E
  apply interGood_eq_zero_of_disj_redAbs q
  have hsub : ∀ P Q : QfPoint ℚ,
      (redAbs q (Finsupp.single (ptPlace P) 1 - Finsupp.single (ptPlace Q) 1)).support ⊆
        {ptPlace (redPt_ZMod q P), ptPlace (redPt_ZMod q Q)} := by
    intro P Q
    rw [sub_eq_add_neg]
    refine Finset.Subset.trans (support_redAbs_add_subset q _ _) ?_
    rw [redAbs_neg, redAbs_of_nonneg q (Finsupp.single_nonneg.mpr (by norm_num)),
      redAbs_of_nonneg q (Finsupp.single_nonneg.mpr (by norm_num)),
      redDiv_ZMod, specDiv_ptPlace (R := ℤ), specDiv_ptPlace (R := ℤ)]
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · rw [Finset.mem_insert]; left
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
    · rw [Finset.mem_insert, Finset.mem_singleton]; right
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
  refine Disjoint.mono (hsub Pa Pb) (hsub Pc Pd) ?_
  rw [Finset.disjoint_left]; intro v hv1 hv2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
  rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
  · exact hac (ptPlace_injective (ZMod q) h)
  · exact had (ptPlace_injective (ZMod q) h)
  · exact hbc (ptPlace_injective (ZMod q) h)
  · exact hbd (ptPlace_injective (ZMod q) h)

end BdmtvSplitCartan13.Stage4
