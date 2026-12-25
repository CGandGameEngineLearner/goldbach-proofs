import Mathlib

namespace RoughCoprimeShiftClassAndProgressionSplitHelper

lemma coprime_shift_natAbs (rl c : ℤ) (l : ℕ) (hcop : Nat.Coprime rl.natAbs l) :
    Nat.Coprime (rl + (l : ℤ) * c).natAbs l := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d : ℕ := Nat.gcd (rl + (l : ℤ) * c).natAbs l
  have hd1 : d ∣ (rl + (l : ℤ) * c).natAbs := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ l := Nat.gcd_dvd_right _ _
  have hd1z : (d : ℤ) ∣ rl + (l : ℤ) * c := Int.ofNat_dvd_left.mpr hd1
  have hd2z : (d : ℤ) ∣ (l : ℤ) := Int.ofNat_dvd.mpr hd2
  have hdmul : (d : ℤ) ∣ (l : ℤ) * c := dvd_mul_of_dvd_left hd2z c
  have hdrl : (d : ℤ) ∣ rl := by
    have hsub : (d : ℤ) ∣ (rl + (l : ℤ) * c) - (l : ℤ) * c := dvd_sub hd1z hdmul
    simpa using hsub
  have hdrln : d ∣ rl.natAbs := Int.ofNat_dvd_left.mp hdrl
  have hdg : d ∣ Nat.gcd rl.natAbs l := Nat.dvd_gcd hdrln hd2
  rw [hcop.gcd_eq_one] at hdg
  exact Nat.eq_one_of_dvd_one hdg

lemma part1 (rl c : ℤ) (l b : ℕ) (_hl : 1 ≤ l) (_hb : 1 ≤ b)
    (hcop1 : Nat.Coprime rl.natAbs l) (_hcop2 : Nat.Coprime l b) :
    Nat.Coprime (rl + (l : ℤ) * c).natAbs (l * b) ↔
      Nat.Coprime (rl + (l : ℤ) * c).natAbs b := by
  rw [Nat.coprime_mul_iff_right]
  exact and_iff_right (coprime_shift_natAbs rl c l hcop1)

lemma part2_unique (LD : ℕ) (x : ℤ) (hLD : 1 ≤ LD) :
    ∃! p : ℤ × ℤ, 1 ≤ p.1 ∧ p.1 ≤ (LD : ℤ) ∧ x = (LD : ℤ) * p.2 + (p.1 - (LD : ℤ)) := by
  have hLDpos : (0 : ℤ) < (LD : ℤ) := by omega
  refine ⟨(Int.emod (x - 1) (LD : ℤ) + 1, Int.ediv (x - 1) (LD : ℤ) + 1), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have h0 : 0 ≤ Int.emod (x - 1) (LD : ℤ) := Int.emod_nonneg _ (ne_of_gt hLDpos)
      omega
    · have hlt : Int.emod (x - 1) (LD : ℤ) < (LD : ℤ) := Int.emod_lt_of_pos _ hLDpos
      omega
    · have hdiv : (LD : ℤ) * Int.ediv (x - 1) (LD : ℤ) + Int.emod (x - 1) (LD : ℤ) = x - 1 := Int.mul_ediv_add_emod (x - 1) (LD : ℤ)
      linarith
  · rintro ⟨q1, q2⟩ ⟨hq1, hq2, hxeq⟩
    have h0 : 0 ≤ Int.emod (x - 1) (LD : ℤ) := Int.emod_nonneg _ (ne_of_gt hLDpos)
    have hlt : Int.emod (x - 1) (LD : ℤ) < (LD : ℤ) := Int.emod_lt_of_pos _ hLDpos
    have hdiv : (LD : ℤ) * Int.ediv (x - 1) (LD : ℤ) + Int.emod (x - 1) (LD : ℤ) = x - 1 := Int.mul_ediv_add_emod (x - 1) (LD : ℤ)
    set p1 : ℤ := Int.emod (x - 1) (LD : ℤ) + 1
    set p2 : ℤ := Int.ediv (x - 1) (LD : ℤ) + 1
    have hmul : (LD : ℤ) * (q2 - p2) = p1 - q1 := by linarith
    have hq2eq : q2 = p2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt2 | hgt2
      · have hle : q2 - p2 ≤ -1 := by omega
        have h1 : (LD : ℤ) * (q2 - p2) ≤ -(LD : ℤ) := by nlinarith
        linarith
      · have hge : 1 ≤ q2 - p2 := by omega
        have h1 : (LD : ℤ) ≤ (LD : ℤ) * (q2 - p2) := by nlinarith
        linarith
    have hq1eq : q1 = p1 := by nlinarith
    exact Prod.ext hq1eq hq2eq

lemma part2_dvd (D LD : ℕ) (a1 x : ℤ) (hDLD : D ∣ LD) (p : ℤ × ℤ)
    (hx : x = (LD : ℤ) * p.2 + (p.1 - (LD : ℤ))) :
    (D : ℤ) ∣ (x - a1) ↔ (D : ℤ) ∣ (p.1 - a1) := by
  have hDz : (D : ℤ) ∣ (LD : ℤ) := Int.ofNat_dvd.mpr hDLD
  have hmul : (D : ℤ) ∣ (LD : ℤ) * (p.2 - 1) := dvd_mul_of_dvd_left hDz (p.2 - 1)
  have hrew : x - a1 = (p.1 - a1) + (LD : ℤ) * (p.2 - 1) := by linarith
  rw [hrew]
  exact dvd_add_left hmul

lemma part3 (A : Finset ℤ) (D LD : ℕ) (a1 : ℤ) (f : ℤ → ℂ)
    (_hD : 1 ≤ D) (hLD : 1 ≤ LD) (hDLD : D ∣ LD) :
    (∑ x ∈ A.filter (fun x : ℤ => (D : ℤ) ∣ (x - a1)), f x) =
      ∑ j ∈ (Finset.Icc (1 : ℤ) (LD : ℤ)).filter (fun j : ℤ => (D : ℤ) ∣ (j - a1)),
        ∑ x1 ∈ (A.filter (fun x : ℤ => (LD : ℤ) ∣ (x - (j - (LD : ℤ))))).image
          (fun x : ℤ => (x - (j - (LD : ℤ))) / (LD : ℤ)),
          f ((LD : ℤ) * x1 + (j - (LD : ℤ))) := by
  have hLDpos : (0 : ℤ) < (LD : ℤ) := by omega
  let res : ℤ → ℤ := fun x => Int.emod (x - 1) (LD : ℤ) + 1
  let S : Finset ℤ := (Finset.Icc (1 : ℤ) (LD : ℤ)).filter (fun j : ℤ => (D : ℤ) ∣ (j - a1))
  let AD : Finset ℤ := A.filter (fun x : ℤ => (D : ℤ) ∣ (x - a1))
  have hmaps : ∀ x ∈ AD, res x ∈ S := by
    intro x hx
    have hxd : (D : ℤ) ∣ (x - a1) := (Finset.mem_filter.mp hx).2
    have h0 : 0 ≤ Int.emod (x - 1) (LD : ℤ) := Int.emod_nonneg _ (ne_of_gt hLDpos)
    have hlt : Int.emod (x - 1) (LD : ℤ) < (LD : ℤ) := Int.emod_lt_of_pos _ hLDpos
    have hdiv : (LD : ℤ) * Int.ediv (x - 1) (LD : ℤ) + Int.emod (x - 1) (LD : ℤ) = x - 1 := Int.mul_ediv_add_emod (x - 1) (LD : ℤ)
    have hxrep : x = (LD : ℤ) * (Int.ediv (x - 1) (LD : ℤ) + 1) + (res x - (LD : ℤ)) := by
      dsimp [res]
      linarith
    have hrd : (D : ℤ) ∣ (res x - a1) :=
      (part2_dvd D LD a1 x hDLD (res x, Int.ediv (x - 1) (LD : ℤ) + 1) hxrep).mp hxd
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [res]; omega, by dsimp [res]; omega⟩, hrd⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := AD) (t := S) (g := res) hmaps f
  rw [← hfib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjIcc : 1 ≤ j ∧ j ≤ (LD : ℤ) := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  have hjd : (D : ℤ) ∣ (j - a1) := (Finset.mem_filter.mp hj).2
  have hfilter_eq :
      AD.filter (fun x : ℤ => res x = j) =
        A.filter (fun x : ℤ => (LD : ℤ) ∣ (x - (j - (LD : ℤ)))) := by
    ext x
    simp only [AD, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxA, _⟩, hres⟩
      refine ⟨hxA, ?_⟩
      have hdiv : (LD : ℤ) * Int.ediv (x - 1) (LD : ℤ) + Int.emod (x - 1) (LD : ℤ) = x - 1 := Int.mul_ediv_add_emod (x - 1) (LD : ℤ)
      refine ⟨Int.ediv (x - 1) (LD : ℤ) + 1, ?_⟩
      dsimp [res] at hres
      linarith
    · rintro ⟨hxA, ⟨k, hk⟩⟩
      have hxrep : x = (LD : ℤ) * k + (j - (LD : ℤ)) := by linarith
      have hxd : (D : ℤ) ∣ (x - a1) := (part2_dvd D LD a1 x hDLD (j, k) hxrep).mpr hjd
      refine ⟨⟨hxA, hxd⟩, ?_⟩
      have huniq := part2_unique LD x hLD
      have h0 : 0 ≤ Int.emod (x - 1) (LD : ℤ) := Int.emod_nonneg _ (ne_of_gt hLDpos)
      have hlt : Int.emod (x - 1) (LD : ℤ) < (LD : ℤ) := Int.emod_lt_of_pos _ hLDpos
      have hdiv : (LD : ℤ) * Int.ediv (x - 1) (LD : ℤ) + Int.emod (x - 1) (LD : ℤ) = x - 1 := Int.mul_ediv_add_emod (x - 1) (LD : ℤ)
      have hp1 : 1 ≤ res x ∧ res x ≤ (LD : ℤ) ∧
          x = (LD : ℤ) * (Int.ediv (x - 1) (LD : ℤ) + 1) + (res x - (LD : ℤ)) := by
        refine ⟨by dsimp [res]; omega, by dsimp [res]; omega, by dsimp [res]; linarith⟩
      have hp2 : 1 ≤ j ∧ j ≤ (LD : ℤ) ∧ x = (LD : ℤ) * k + (j - (LD : ℤ)) :=
        ⟨hjIcc.1, hjIcc.2, hxrep⟩
      have heq : (res x, Int.ediv (x - 1) (LD : ℤ) + 1) = (j, k) :=
        huniq.unique hp1 hp2
      exact congrArg Prod.fst heq
  rw [hfilter_eq]
  let B : Finset ℤ := A.filter (fun x : ℤ => (LD : ℤ) ∣ (x - (j - (LD : ℤ))))
  let g : ℤ → ℤ := fun x => (x - (j - (LD : ℤ))) / (LD : ℤ)
  have hrec : ∀ x ∈ B, (LD : ℤ) * g x + (j - (LD : ℤ)) = x := by
    intro x hx
    have hdvd : (LD : ℤ) ∣ (x - (j - (LD : ℤ))) := (Finset.mem_filter.mp hx).2
    have hmul : (LD : ℤ) * g x = x - (j - (LD : ℤ)) := Int.mul_ediv_cancel' hdvd
    linarith
  have hinj : Set.InjOn g (B : Set ℤ) := by
    intro x hx y hy hxy
    have hx' := hrec x hx
    have hy' := hrec y hy
    rw [← hx', ← hy', hxy]
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [hrec x hx]

lemma part4_card (D LD : ℕ) (a1 : ℤ) (hD : 1 ≤ D) (_hLD : 1 ≤ LD) (hDLD : D ∣ LD) :
    ((Finset.Icc (1 : ℤ) (LD : ℤ)).filter (fun j : ℤ => (D : ℤ) ∣ (j - a1))).card = LD / D := by
  have hDpos : (0 : ℤ) < (D : ℤ) := by omega
  set q : ℕ := LD / D
  have hDq : D * q = LD := Nat.mul_div_cancel' hDLD
  have hDqz : (D : ℤ) * (q : ℤ) = (LD : ℤ) := by exact_mod_cast hDq
  set r0 : ℤ := Int.emod (a1 - 1) (D : ℤ) + 1
  have hr0_ge : 1 ≤ r0 := by
    have h0 : 0 ≤ Int.emod (a1 - 1) (D : ℤ) := Int.emod_nonneg _ (ne_of_gt hDpos)
    omega
  have hr0_le : r0 ≤ (D : ℤ) := by
    have hlt : Int.emod (a1 - 1) (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos _ hDpos
    omega
  have hr0_dvd : (D : ℤ) ∣ (r0 - a1) := by
    have hdiv : (D : ℤ) * Int.ediv (a1 - 1) (D : ℤ) + Int.emod (a1 - 1) (D : ℤ) = a1 - 1 := Int.mul_ediv_add_emod (a1 - 1) (D : ℤ)
    refine ⟨-Int.ediv (a1 - 1) (D : ℤ), ?_⟩
    linarith
  let φ : ℕ → ℤ := fun k => r0 + (D : ℤ) * (k : ℤ)
  have hset :
      (Finset.Icc (1 : ℤ) (LD : ℤ)).filter (fun j : ℤ => (D : ℤ) ∣ (j - a1)) =
        (Finset.range q).image φ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range, φ]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hjd⟩
      have hdiff : (D : ℤ) ∣ (j - r0) := by
        have hsub : (D : ℤ) ∣ (j - a1) - (r0 - a1) := dvd_sub hjd hr0_dvd
        simpa using hsub
      rcases hdiff with ⟨m, hm⟩
      have hm_nonneg : 0 ≤ m := by
        by_contra hlt
        have hle : m ≤ -1 := by omega
        have h1 : (D : ℤ) * m ≤ -(D : ℤ) := by nlinarith
        linarith
      have hm_lt : m < (q : ℤ) := by
        by_contra hge
        have hqle : (q : ℤ) ≤ m := by omega
        have h1 : (D : ℤ) * (q : ℤ) ≤ (D : ℤ) * m := by nlinarith
        linarith
      refine ⟨m.toNat, ?_, ?_⟩
      · omega
      · have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
        rw [hm_eq]
        linarith
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · nlinarith
      · have hk1 : (k : ℤ) + 1 ≤ (q : ℤ) := by omega
        nlinarith
      · have hrew : r0 + (D : ℤ) * (k : ℤ) - a1 = (r0 - a1) + (D : ℤ) * (k : ℤ) := by ring
        rw [hrew]
        exact dvd_add hr0_dvd (dvd_mul_right (D : ℤ) (k : ℤ))
  rw [hset, Finset.card_image_of_injective]
  · exact Finset.card_range q
  · intro k1 k2 h
    dsimp [φ] at h
    have hmul : (D : ℤ) * (k1 : ℤ) = (D : ℤ) * (k2 : ℤ) := by linarith
    have hk : (k1 : ℤ) = (k2 : ℤ) := mul_left_cancel₀ (ne_of_gt hDpos) hmul
    exact Int.ofNat.inj hk

lemma part4 (d D LD : ℕ) (a1 : ℤ) (ΛB : ℝ) (Z : ℤ → ℝ)
    (hd : 1 ≤ d) (hD : 1 ≤ D) (hLD : 1 ≤ LD) (hDLD : D ∣ LD)
    (hΛ : 0 ≤ ΛB) (hZ : ∀ j : ℤ, 0 ≤ Z j) :
    let S : Finset ℤ := (Finset.Icc (1 : ℤ) (LD : ℤ)).filter (fun j : ℤ => (D : ℤ) ∣ (j - a1))
    S.card = LD / D ∧
    ∃ hne : S.Nonempty,
      ((ΛB / ((LD / D : ℕ) : ℝ)) * ∑ j ∈ S, (Z j) ^ ((1 : ℝ) / (d : ℝ))) ^ d ≤
        ΛB ^ d * S.sup' hne Z := by
  intro S
  have hcard : S.card = LD / D := part4_card D LD a1 hD hLD hDLD
  have hqpos : 0 < LD / D := by
    rcases hDLD with ⟨k, hk⟩
    have hkpos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    rw [hk, Nat.mul_div_cancel_left k (by omega)]
    exact hkpos
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hcard, hne, ?_⟩
  set M : ℝ := S.sup' hne Z
  have hM : 0 ≤ M := by
    rcases hne with ⟨j0, hj0⟩
    exact le_trans (hZ j0) (Finset.le_sup' Z hj0)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hinv_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ) := by positivity
  have hsum_le : ∑ j ∈ S, (Z j) ^ ((1 : ℝ) / (d : ℝ)) ≤ (S.card : ℝ) * M ^ ((1 : ℝ) / (d : ℝ)) := by
    calc ∑ j ∈ S, (Z j) ^ ((1 : ℝ) / (d : ℝ))
        ≤ ∑ _j ∈ S, M ^ ((1 : ℝ) / (d : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro j hj
          exact Real.rpow_le_rpow (hZ j) (Finset.le_sup' Z hj) hinv_nonneg
      _ = (S.card : ℝ) * M ^ ((1 : ℝ) / (d : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hqRpos : (0 : ℝ) < ((LD / D : ℕ) : ℝ) := by exact_mod_cast hqpos
  have hcoeff_nonneg : 0 ≤ ΛB / ((LD / D : ℕ) : ℝ) := div_nonneg hΛ (le_of_lt hqRpos)
  have hsum_nonneg : 0 ≤ ∑ j ∈ S, (Z j) ^ ((1 : ℝ) / (d : ℝ)) := by
    refine Finset.sum_nonneg ?_
    intro j _
    exact Real.rpow_nonneg (hZ j) _
  have hbase_nonneg : 0 ≤ (ΛB / ((LD / D : ℕ) : ℝ)) * ∑ j ∈ S, (Z j) ^ ((1 : ℝ) / (d : ℝ)) :=
    mul_nonneg hcoeff_nonneg hsum_nonneg
  have hbase_le :
      (ΛB / ((LD / D : ℕ) : ℝ)) * ∑ j ∈ S, (Z j) ^ ((1 : ℝ) / (d : ℝ)) ≤
        ΛB * M ^ ((1 : ℝ) / (d : ℝ)) := by
    calc (ΛB / ((LD / D : ℕ) : ℝ)) * ∑ j ∈ S, (Z j) ^ ((1 : ℝ) / (d : ℝ))
        ≤ (ΛB / ((LD / D : ℕ) : ℝ)) * ((S.card : ℝ) * M ^ ((1 : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le hcoeff_nonneg
      _ = ΛB * M ^ ((1 : ℝ) / (d : ℝ)) := by
          rw [hcard]
          field_simp [ne_of_gt hqRpos]
  calc ((ΛB / ((LD / D : ℕ) : ℝ)) * ∑ j ∈ S, (Z j) ^ ((1 : ℝ) / (d : ℝ))) ^ d
      ≤ (ΛB * M ^ ((1 : ℝ) / (d : ℝ))) ^ d := pow_le_pow_left₀ hbase_nonneg hbase_le d
    _ = ΛB ^ d * (M ^ ((1 : ℝ) / (d : ℝ))) ^ d := mul_pow ΛB _ d
    _ = ΛB ^ d * M := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
        rw [one_div_mul_cancel (ne_of_gt hdpos), Real.rpow_one]

end RoughCoprimeShiftClassAndProgressionSplitHelper

theorem Conjectures.Goldbach.RoughCoprimeShiftClassAndProgressionSplit : (by
  classical
  exact
    (∀ (rl c : ℤ) (l b : ℕ), 1 ≤ l → 1 ≤ b → Nat.Coprime rl.natAbs l → Nat.Coprime l b →
      (Nat.Coprime (rl + (l : ℤ) * c).natAbs (l * b) ↔
        Nat.Coprime (rl + (l : ℤ) * c).natAbs b)) ∧
    (∀ (D LD : ℕ) (a1 x : ℤ), 1 ≤ D → 1 ≤ LD → D ∣ LD →
      (∃! p : ℤ × ℤ, 1 ≤ p.1 ∧ p.1 ≤ (LD : ℤ) ∧ x = (LD : ℤ) * p.2 + (p.1 - (LD : ℤ))) ∧
      ∀ p : ℤ × ℤ, x = (LD : ℤ) * p.2 + (p.1 - (LD : ℤ)) →
        ((D : ℤ) ∣ (x - a1) ↔ (D : ℤ) ∣ (p.1 - a1))) ∧
    (∀ (A : Finset ℤ) (D LD : ℕ) (a1 : ℤ) (f : ℤ → ℂ), 1 ≤ D → 1 ≤ LD → D ∣ LD →
      (∑ x ∈ A.filter (fun x : ℤ => (D : ℤ) ∣ (x - a1)), f x) =
        ∑ j ∈ (Finset.Icc (1 : ℤ) (LD : ℤ)).filter (fun j : ℤ => (D : ℤ) ∣ (j - a1)),
          ∑ x1 ∈ (A.filter (fun x : ℤ => (LD : ℤ) ∣ (x - (j - (LD : ℤ))))).image
            (fun x : ℤ => (x - (j - (LD : ℤ))) / (LD : ℤ)),
            f ((LD : ℤ) * x1 + (j - (LD : ℤ)))) ∧
    (∀ (d D LD : ℕ) (a1 : ℤ) (ΛB : ℝ) (Z : ℤ → ℝ),
      1 ≤ d → 1 ≤ D → 1 ≤ LD → D ∣ LD → 0 ≤ ΛB → (∀ j : ℤ, 0 ≤ Z j) →
      let S : Finset ℤ := (Finset.Icc (1 : ℤ) (LD : ℤ)).filter (fun j : ℤ => (D : ℤ) ∣ (j - a1))
      S.card = LD / D ∧
      ∃ hne : S.Nonempty,
        ((ΛB / ((LD / D : ℕ) : ℝ)) * ∑ j ∈ S, (Z j) ^ ((1 : ℝ) / (d : ℝ))) ^ d ≤
          ΛB ^ d * S.sup' hne Z)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact RoughCoprimeShiftClassAndProgressionSplitHelper.part1
  · intro D LD a1 x _hD hLD hDLD
    exact ⟨RoughCoprimeShiftClassAndProgressionSplitHelper.part2_unique LD x hLD,
      RoughCoprimeShiftClassAndProgressionSplitHelper.part2_dvd D LD a1 x hDLD⟩
  · exact RoughCoprimeShiftClassAndProgressionSplitHelper.part3
  · exact RoughCoprimeShiftClassAndProgressionSplitHelper.part4
