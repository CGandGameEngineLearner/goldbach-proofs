import Conjectures.Goldbach.Ogp06ModelDivisor.Dual.Bend

section
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach-Proofs contributors, revision
00747d4e7d08e05139c4c9d2d3a0bf8208786d99.
Sources include Ogp03IntervalOne.MajorMinus and MajorPlus.
Here the short column is an arbitrary bounded sequence.
-/

open Finset ArithmeticFunction ChowlaMajor Filter
open scoped ArithmeticFunction.Moebius BigOperators Classical
open CU.ShortMajor
noncomputable section
namespace OGP.Gain.Double
variable {A : Panels} {Γ : Side}

theorem major_arc_short (hcol : Saves A Γ)
    {ε A0 C_beta A_maj : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (hCb : 0 ≤ C_beta) (hAmaj : 1 ≤ A_maj) {k : ℕ} (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ stage : ℕ in atTop, ∃ H₀ : ℕ, 100 ≤ H₀ ∧
      ∀ (H X h M N : ℕ) (Z : Column) (P : GoldbachQuasiRh.PrimePoolData k) (β : ℕ → ℂ) (j : ℤ),
        H₀ ≤ H → h ∣ H → 1 ≤ h → h ≤ X → X ≤ H →
        (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (3 / 5 : ℝ))) ≤ (X : ℝ) →
        1 ≤ M → 1 ≤ N → M * N ≤ X →
        (X : ℝ) / (Real.log (H : ℝ)) ^ (A_maj + 5) ≤ ((M * N : ℕ) : ℝ) →
        h ≤ M * N →
        A stage H h M Z →
        (∀ m ∈ Ioc M (2*M), Z.value m ≠ 0 →
          ∀ p ∈ m.primeFactors, ⌊Real.exp (Real.log (H:ℝ) ^ (1/2-ε/16))⌋₊ < p) →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (N : ℝ) →
        (h:ℝ) ≤ (Real.log (H:ℝ))^B →
        (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) →
        (∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i) →
        (∀ i : Fin k, ∀ p ∈ P.pool i,
          p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
        Bend (Γ stage H) (Real.log H) β →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        ‖majSum P h M N Z j A0 (Real.log (H : ℝ)) β‖ ≤
          (X : ℝ) * (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (-A_maj) := by
  let D := A_maj + 8*A0 + 2
  have hD : 1 ≤ D := by dsimp [D]; linarith
  obtain ⟨C,_,hherm⟩ := OGP.Gain.hermitian_major_bound
  have he := OGP.Gain.Double.weighted hcol hε0 hε1 hA0 hCb hD hk B hB
  filter_upwards [he] with stage he
  obtain ⟨H₀,h₀⟩ := eventually_atTop.mp ((eventually_limits hε0 A0 C).and he)
  refine ⟨max 100 H₀,le_max_left _ _,?_⟩
  intro H X h M N Z P β j hH hhdvd hh hhX hXH hX hM hN hMN _hlarge hhMN hMge rough hNge
    hhB hVeq hVlo hpool hbent hβ hβcop
  obtain ⟨hl,hweight⟩ := h₀ H ((le_max_right 100 _).trans hH)
  have hHpos : 0 < (H:ℝ) := Nat.cast_pos.mpr (hh.trans (hhX.trans hXH))
  set L := Real.log (H:ℝ)
  set Y := (2:ℝ)^j
  let V := ∏ i : Fin k, P.V i
  have hv : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  have hy : 0 < Y := by dsimp [Y]; positivity
  have hLpos : 0 < L := zero_lt_one.trans_le hl.one
  by_cases hex_jv : ∃ b ∈ prodSet P, GoldbachVaughan.jv j b ≠ 0
  swap
  · push Not at hex_jv
    have h0 : majSum P h M N Z j A0 L β = 0 := by
      unfold majSum
      rw [mul_eq_zero]
      right
      refine sum_eq_zero fun a ha => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ?_
      rw [hex_jv a ha]
      simp
    rw [h0,norm_zero]
    positivity
  have hY := active hk P hl (fun i p hp => (hpool i p hp).2.1) hex_jv
  have hxl := hl.x_lower (X := (X:ℝ)) (by rw [Real.exp_log hHpos]; exact hX)
  let R := (M:ℝ)*N/h
  have hr : 1 ≤ R := (one_le_div (Nat.cast_pos.mpr hh)).mpr (by exact_mod_cast hhMN)
  let cost := (Y*V)^2 * ((M:ℝ)*N) * L^(-D) * R
  have hcost : 0 ≤ cost := by unfold cost; positivity
  refine le_trans (hherm P (Z := Z) hh hM hN j (A0 := A0) (L_maj := L) (R := R)
    (Real.one_le_rpow hl.one (by linarith)) hY rfl hr β cost hcost ?_)
    (pay (D := A_maj) (T := (M:ℝ)*N) (X := (X:ℝ)) hl hv hy hr
      (by positivity) (by exact_mod_cast hMN))
  intro q hq a _ha ω hω
  have hq1 := (mem_Icc.mp hq).1
  have hqle : (q:ℝ) ≤ L^A0 := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans
    (Nat.floor_le (by positivity))
  have hqN : q ≤ N := by exact_mod_cast hqle.trans (hl.column.trans (hxl.trans hNge))
  obtain ⟨hz8,hsmall,hz⟩ := hl.z_bounds hε1 hA0
  have hqZ : q ≤ ⌊Real.exp (L^(1/2-ε/16))⌋₊ := Nat.le_floor ((hqle.trans hsmall.le).trans hz)
  have hpc : ∀ i : Fin k, ∀ p ∈ P.pool i,
      p.Coprime (q*h) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H := by
    intro i p hp
    obtain ⟨hph,hlo,hhi⟩ := hpool i p hp
    have hpq : q < p := by exact_mod_cast (hqle.trans_lt hsmall).trans hlo
    have hc := (P.prime_mem i p hp).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq1 hpq)
    refine ⟨hc.mul_right hph,hlo,?_⟩
    have hupper := (Real.rpow_le_rpow_of_exponent_le hl.one
      (by linarith : 1/2-ε/8 ≤ 1)).trans_eq (Real.rpow_one L)
    exact_mod_cast (hhi.trans (Real.exp_le_exp.mpr hupper)).trans_eq (Real.exp_log hHpos)
  have hcop_b : ∀ b ∈ prodSet P, b.Coprime (q*h) := fun _ hb =>
    (prodSet_mem_props P (fun i p hp => (hpc i p hp).1) hb).2
  have hω' : |ω| ≤ 2*L^A0 := abs_le.mpr ⟨by linarith only [hω.1], hω.2⟩
  exact hweight h q M N Z hhdvd hh hq1 hqle hqN hM hN hMge (hMN.trans hXH)
    P hVeq (hVlo ⟨0,hk⟩) hhB
    hpc hcop_b (fun m hm hmh hw =>
      coprime_m hq1 hqZ (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) hmh (by rw [GoldbachQuasiRh.q25, if_pos (rough m hm hw)]; exact one_ne_zero))
    β j (a:ℤ) ω R hbent hβ hβcop hω' hr rfl

namespace Plus
theorem major_arc_short (hcol : Saves A Γ)
    {ε A0 C_beta A_maj : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (hCb : 0 ≤ C_beta) (hAmaj : 1 ≤ A_maj) {k : ℕ} (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ stage : ℕ in atTop, ∃ H₀ : ℕ, 100 ≤ H₀ ∧
      ∀ (H X h M N : ℕ) (Z : Column) (P : GoldbachQuasiRh.PrimePoolData k) (β : ℕ → ℂ) (j : ℤ),
        H₀ ≤ H → h ∣ H → 1 ≤ h → h ≤ X → X ≤ H →
        (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (3 / 5 : ℝ))) ≤ (X : ℝ) →
        1 ≤ M → 1 ≤ N → M * N ≤ X →
        (X : ℝ) / (Real.log (H : ℝ)) ^ (A_maj + 5) ≤ ((M * N : ℕ) : ℝ) →
        h ≤ M * N →
        A stage H h M Z →
        (∀ m ∈ Ioc M (2*M), Z.value m ≠ 0 →
          ∀ p ∈ m.primeFactors, ⌊Real.exp (Real.log (H:ℝ) ^ (1/2-ε/16))⌋₊ < p) →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (N : ℝ) →
        (h:ℝ) ≤ (Real.log (H:ℝ))^B →
        (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) →
        (∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i) →
        (∀ i : Fin k, ∀ p ∈ P.pool i,
          p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
        Bend (Γ stage H) (Real.log H) β →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        ‖OGP.Gain.Plus.majSum P h M N Z j A0 (Real.log (H : ℝ)) β‖ ≤
          (X : ℝ) * (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (-A_maj) := by
  let D := A_maj + 8*A0 + 2
  have hD : 1 ≤ D := by dsimp [D]; linarith
  obtain ⟨C,_,hherm⟩ := OGP.Gain.Plus.hermitian_major_bound
  have he := OGP.Gain.Double.weighted hcol hε0 hε1 hA0 hCb hD hk B hB
  filter_upwards [he] with stage he
  obtain ⟨H₀,h₀⟩ := eventually_atTop.mp ((eventually_limits hε0 A0 C).and he)
  refine ⟨max 100 H₀,le_max_left _ _,?_⟩
  intro H X h M N Z P β j hH hhdvd hh hhX hXH hX hM hN hMN _hlarge hhMN hMge rough hNge
    hhB hVeq hVlo hpool hbent hβ hβcop
  obtain ⟨hl,hweight⟩ := h₀ H ((le_max_right 100 _).trans hH)
  have hHpos : 0 < (H:ℝ) := Nat.cast_pos.mpr (hh.trans (hhX.trans hXH))
  set L := Real.log (H:ℝ)
  set Y := (2:ℝ)^j
  let V := ∏ i : Fin k, P.V i
  have hv : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  have hy : 0 < Y := by dsimp [Y]; positivity
  have hLpos : 0 < L := zero_lt_one.trans_le hl.one
  by_cases hex_jv : ∃ b ∈ prodSet P, GoldbachVaughan.jv j b ≠ 0
  swap
  · push Not at hex_jv
    have h0 : OGP.Gain.Plus.majSum P h M N Z j A0 L β = 0 := by
      unfold OGP.Gain.Plus.majSum
      rw [mul_eq_zero]
      right
      refine sum_eq_zero fun a ha => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ?_
      rw [hex_jv a ha]
      simp
    rw [h0,norm_zero]
    positivity
  have hY := active hk P hl (fun i p hp => (hpool i p hp).2.1) hex_jv
  have hxl := hl.x_lower (X := (X:ℝ)) (by rw [Real.exp_log hHpos]; exact hX)
  let R := (M:ℝ)*N/h
  have hr : 1 ≤ R := (one_le_div (Nat.cast_pos.mpr hh)).mpr (by exact_mod_cast hhMN)
  let cost := (Y*V)^2 * ((M:ℝ)*N) * L^(-D) * R
  have hcost : 0 ≤ cost := by unfold cost; positivity
  refine le_trans (hherm P (Z := Z) hh hM hN j (A0 := A0) (L_maj := L) (R := R)
    (Real.one_le_rpow hl.one (by linarith)) hY rfl hr β cost hcost ?_)
    (pay (D := A_maj) (T := (M:ℝ)*N) (X := (X:ℝ)) hl hv hy hr
      (by positivity) (by exact_mod_cast hMN))
  intro q hq a _ha ω hω
  have hq1 := (mem_Icc.mp hq).1
  have hqle : (q:ℝ) ≤ L^A0 := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans
    (Nat.floor_le (by positivity))
  have hqN : q ≤ N := by exact_mod_cast hqle.trans (hl.column.trans (hxl.trans hNge))
  obtain ⟨hz8,hsmall,hz⟩ := hl.z_bounds hε1 hA0
  have hqZ : q ≤ ⌊Real.exp (L^(1/2-ε/16))⌋₊ := Nat.le_floor ((hqle.trans hsmall.le).trans hz)
  have hpc : ∀ i : Fin k, ∀ p ∈ P.pool i,
      p.Coprime (q*h) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H := by
    intro i p hp
    obtain ⟨hph,hlo,hhi⟩ := hpool i p hp
    have hpq : q < p := by exact_mod_cast (hqle.trans_lt hsmall).trans hlo
    have hc := (P.prime_mem i p hp).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq1 hpq)
    refine ⟨hc.mul_right hph,hlo,?_⟩
    have hupper := (Real.rpow_le_rpow_of_exponent_le hl.one
      (by linarith : 1/2-ε/8 ≤ 1)).trans_eq (Real.rpow_one L)
    exact_mod_cast (hhi.trans (Real.exp_le_exp.mpr hupper)).trans_eq (Real.exp_log hHpos)
  have hcop_b : ∀ b ∈ prodSet P, b.Coprime (q*h) := fun _ hb =>
    (prodSet_mem_props P (fun i p hp => (hpc i p hp).1) hb).2
  have hω' : |ω| ≤ 2*L^A0 := abs_le.mpr ⟨by linarith only [hω.1], hω.2⟩
  exact hweight h q M N Z hhdvd hh hq1 hqle hqN hM hN hMge (hMN.trans hXH)
    P hVeq (hVlo ⟨0,hk⟩) hhB
    hpc hcop_b (fun m hm hmh hw =>
      coprime_m hq1 hqZ (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) hmh (by rw [GoldbachQuasiRh.q25, if_pos (rough m hm hw)]; exact one_ne_zero))
    β j (-(a:ℤ)) (-ω) R hbent hβ hβcop (by rw [abs_neg]; exact hω') hr rfl

end Plus
end OGP.Gain.Double
end
end

section
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision
00747d4e7d08e05139c4c9d2d3a0bf8208786d99,
Ogp03IntervalOne.TwoPlus, Anon03Single.AsCombine and AsInnerSplit.
We retain the full complex weight, allowing a subpower short side.
-/

open Finset Filter ASingle ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace OGP.Gain.Double

def MaskBound (A : Family) (Λ : Source) (η E : ℝ) (s : Bool) (k H : ℕ) : Prop :=
  ∀ (h M N : ℕ) (Z : Column) (β F σ : ℕ → ℂ),
    Size η H h M N → A H h M Z → Rough η H M Z → Bend Λ (Real.log H) β →
    (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ 1) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) → Good η H F σ →
    ∀ J ∈ (range (poolB η H)).powersetCard (3*k),
    ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
      coeff h Z m * β n * masked η H F J (ASingle.TI.skipSet J) (moved s (m*n) h)‖ ≤
      (H:ℝ)/(Real.log H)^(E+1)


open private Ogp.Fwd.pool_mass_two Ogp.Fwd.pool_sizes_two from Conjectures.Goldbach.Ogp03IntervalOne.TwoPlus


set_option maxHeartbeats 500000 in
theorem per_minus {A : Panels} {Γ : Side} (hcol : Saves A Γ) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ stage : ℕ in atTop, ∀ᶠ H : ℕ in atTop, MaskBound (A stage) (Γ stage H) η E false k H := by
  let R := 2*(E+6)
  have hR : 1 ≤ R := by unfold R; linarith
  obtain ⟨k,hk,A0,hA0,H₁,_,hmin⟩ := CU.short_minor_arc
    he he1 (zero_lt_one.trans_le hR) zero_le_one (le_refl 0)
  have hma := major_arc_short hcol he he1 hA0 (le_refl 0) hR hk 1 zero_lt_one
  refine ⟨k,hk,?_⟩
  filter_upwards [hma] with stage hhstage
  obtain ⟨H₂,_,hmaj⟩ := hhstage
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp logs
  have hpow := (tendsto_rpow_atTop (by positivity : 0 < η/8)).comp logs
  filter_upwards [eventually_ge_atTop H₁, eventually_ge_atTop H₂,
    eventually_ge_atTop 100, Ogp.Fwd.pool_mass_two he he1,
    logs.eventually_ge_atTop 1, hlim.eventually_ge_atTop (200+(k:ℝ)),
    hpow.eventually_ge_atTop 3, mask_cost he hE k]
    with H hH₁ hH₂ hH hm hL hlarge hLη hcost
  intro h M N Z β F σ hz ha hr hbent hb hc hF J hJ
  let L := Real.log (H:ℝ)
  have hl : 1 ≤ L := hL
  have hl0 : 0 < L := zero_lt_one.trans_le hl
  have hHp : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  have hXL : Real.exp (L/100) ≤ (H:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith : L/100 ≤ L)).trans_eq (Real.exp_log hHp)
  have hX : (H:ℝ)*Real.exp (-(L^(3/5:ℝ))) ≤ H :=
    mul_le_of_le_one_right hHp.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  obtain ⟨P, lam, J_ram, _, _, hVeq, hV, hpool, hlo, hsep, hcard, hlam, hex⟩ :=
    ASingle.build_pool_data_of_3k he he1 (by omega) hz.dvd hk J hJ hm
  obtain ⟨_, hprod⟩ := Ogp.Fwd.pool_sizes_two he hl hlarge hXL P
    (fun i p hp => (hpool i p hp).2.2)
  have hp2 (i) (p) (hp : p ∈ P.pool i) : p^2 ≤ M := by
    have hh : (p:ℝ)^2 ≤ M := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg p) (hpool i p hp).2.2 2).trans ?_
      rw [← Real.exp_nat_mul,Nat.cast_ofNat]
      exact hz.room
    exact_mod_cast hh
  have h4 : 4 ≤ Real.exp (L ^ (η/8)) := by
    change 3 ≤ L ^ (η/8) at hLη
    linarith only [hLη, Real.add_one_le_exp (L ^ (η/8))]
  have hh := hz.pos
  have hhX := Nat.le_of_dvd (show 0 < H by omega) hz.dvd
  have hM := hh.trans hz.small
  have hN := hM.trans hz.ordered
  have ht := hz.bound
  rw [mul_assoc] at ht
  have hMN : M*N ≤ H := by omega
  have hhMN := hz.small.trans (Nat.le_mul_of_pos_right M hN)
  have hβ : ∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^(0:ℝ) := by simpa using hb
  have hmn : ∀ m ∈ Ioc M (2*M), ∀ n ∈ Ioc N (2*N), β n ≠ 0 → m*n < H := by
    intro m hm n hn _
    refine (Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2).trans_lt ?_
    convert ht using 1
    ring
  refine le_trans ?_ hcost
  refine typeII_single_dyadic_box_bound (A0 := A0) (X := H) (k := k)
    (ε := η) (A_pos := R) (C_beta := (0:ℝ)) Z he hH (by omega) hh hhX hM hN hMN
    (zero_lt_one.trans_le hR) (le_refl _) P hVeq hV
    (fun i p hp => ⟨(hpool i p hp).1,(hpool i p hp).2.1,hp2 i p hp⟩) h4 hprod β _
    σ _ hβ hmn (hex F σ hF _ disjoint_sdiff) ?_ ?_
  · intro Q hQ _ hbig j _
    exact hmaj H H h M N Z Q β j hH₂ hz.dvd hh hhX le_rfl hX hM hN hMN
      hbig hhMN ha hr hz.large (by simpa using hz.log) hQ.val (fun i => (hQ.bd i).1)
      (fun i p hp => hpool i p (hQ.sub i hp)) hbent hβ hc
  · intro Q hQ _ α hbig j _
    have hml : (M:ℝ)^(1/50:ℝ) ≤ M :=
      Real.rpow_le_self_of_one_le (by linarith [hz.min]) (by norm_num)
    have hb' : (h:ℝ) ≤ 2*(M:ℝ) := by linarith [show (h:ℝ) ≤ M from Nat.cast_le.mpr hz.small]
    refine hmin H H h M N M Q lam α β j hH₁ hh hhX le_rfl hX hM hN hbig (by omega)
      hz.min hz.two hz.grid hb' hml (hml.trans (Nat.cast_le.mpr hz.ordered))
      hQ.val hQ.bd (fun i p hp => hpool i p (hQ.sub i hp)) hlo hsep
      (fun i => (Nat.cast_le.mpr (card_le_card (hQ.sub i))).trans (hcard i))
      (fun i p hp => hlam i p (hQ.sub i hp)) (fun m _ => coeff_bd h Z m) ?_ hβ hc
    intro m hm hne
    have hcop : m.Coprime h := by
      by_contra hu
      simp [α,coeff,hu] at hne
    exact ⟨hcop,hr m hm (by intro hu; exact hne (by simp [α,coeff,hu]))⟩

set_option maxHeartbeats 500000 in
theorem per_plus {A : Panels} {Γ : Side} (hcol : Saves A Γ) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ stage : ℕ in atTop, ∀ᶠ H : ℕ in atTop, MaskBound (A stage) (Γ stage H) η E true k H := by
  let R := 2*(E+6)
  have hR : 1 ≤ R := by unfold R; linarith
  obtain ⟨k,hk,A0,hA0,H₁,_,hmin⟩ := ADouble.short_minor_arc
    he he1 (zero_lt_one.trans_le hR) zero_le_one (le_refl 0)
  have hma := Plus.major_arc_short hcol he he1 hA0 (le_refl 0) hR hk 1 zero_lt_one
  refine ⟨k,hk,?_⟩
  filter_upwards [hma] with stage hhstage
  obtain ⟨H₂,_,hmaj⟩ := hhstage
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp logs
  have hpow := (tendsto_rpow_atTop (by positivity : 0 < η/8)).comp logs
  filter_upwards [eventually_ge_atTop H₁, eventually_ge_atTop H₂,
    eventually_ge_atTop 100, Ogp.Fwd.pool_mass_two he he1,
    logs.eventually_ge_atTop 1, hlim.eventually_ge_atTop (200+(k:ℝ)),
    hpow.eventually_ge_atTop 3, mask_cost he hE k]
    with H hH₁ hH₂ hH hm hL hlarge hLη hcost
  intro h M N Z β F σ hz ha hr hbent hb hc hF J hJ
  let L := Real.log (H:ℝ)
  have hl : 1 ≤ L := hL
  have hl0 : 0 < L := zero_lt_one.trans_le hl
  have hHp : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  have hXL : Real.exp (L/100) ≤ (H:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith : L/100 ≤ L)).trans_eq (Real.exp_log hHp)
  have hX : (H:ℝ)*Real.exp (-(L^(3/5:ℝ))) ≤ H :=
    mul_le_of_le_one_right hHp.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  obtain ⟨P, lam, J_ram, _, _, hVeq, hV, hpool, hlo, hsep, hcard, hlam, hex⟩ :=
    ASingle.build_pool_data_of_3k he he1 (by omega) hz.dvd hk J hJ hm
  obtain ⟨_, hprod⟩ := Ogp.Fwd.pool_sizes_two he hl hlarge hXL P
    (fun i p hp => (hpool i p hp).2.2)
  have hp2 (i) (p) (hp : p ∈ P.pool i) : p^2 ≤ M := by
    have hh : (p:ℝ)^2 ≤ M := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg p) (hpool i p hp).2.2 2).trans ?_
      rw [← Real.exp_nat_mul,Nat.cast_ofNat]
      exact hz.room
    exact_mod_cast hh
  have h4 : 4 ≤ Real.exp (L ^ (η/8)) := by
    change 3 ≤ L ^ (η/8) at hLη
    linarith only [hLη, Real.add_one_le_exp (L ^ (η/8))]
  have hh := hz.pos
  have hhX := Nat.le_of_dvd (show 0 < H by omega) hz.dvd
  have hM := hh.trans hz.small
  have hN := hM.trans hz.ordered
  have ht := hz.bound
  rw [mul_assoc] at ht
  have hMN : M*N ≤ H := by omega
  have hhMN := hz.small.trans (Nat.le_mul_of_pos_right M hN)
  have hβ : ∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^(0:ℝ) := by simpa using hb
  have hmn : ∀ m ∈ Ioc M (2*M), ∀ n ∈ Ioc N (2*N), β n ≠ 0 → m*n < H := by
    intro m hm n hn _
    refine (Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2).trans_lt ?_
    convert ht using 1
    ring
  refine le_trans ?_ hcost
  refine Plus.typeII_single_dyadic_box_bound (A0 := A0) (X := H) (k := k)
    (ε := η) (A_pos := R) (C_beta := (0:ℝ)) Z he hH (by omega) hh hhX hM hN hMN
    (zero_lt_one.trans_le hR) (le_refl _) P hVeq hV
    (fun i p hp => ⟨(hpool i p hp).1,(hpool i p hp).2.1,hp2 i p hp⟩) h4 hprod β _
    σ _ hβ hmn (hex F σ hF _ disjoint_sdiff) ?_ ?_
  · intro Q hQ _ hbig j _
    exact hmaj H H h M N Z Q β j hH₂ hz.dvd hh hhX le_rfl hX hM hN hMN
      hbig hhMN ha hr hz.large (by simpa using hz.log) hQ.val (fun i => (hQ.bd i).1)
      (fun i p hp => hpool i p (hQ.sub i hp)) hbent hβ hc
  · intro Q hQ _ α hbig j _
    have hml : (M:ℝ)^(1/50:ℝ) ≤ M :=
      Real.rpow_le_self_of_one_le (by linarith [hz.min]) (by norm_num)
    have hb' : (h:ℝ) ≤ 2*(M:ℝ) := by linarith [show (h:ℝ) ≤ M from Nat.cast_le.mpr hz.small]
    refine hmin H H h M N M Q lam α β j hH₁ hh hhX le_rfl hX hM hN hbig (by omega)
      hz.min hz.two hz.grid hb' hml (hml.trans (Nat.cast_le.mpr hz.ordered))
      hQ.val hQ.bd (fun i p hp => hpool i p (hQ.sub i hp)) hlo hsep
      (fun i => (Nat.cast_le.mpr (card_le_card (hQ.sub i))).trans (hcard i))
      (fun i p hp => hlam i p (hQ.sub i hp)) (fun m _ => coeff_bd h Z m) ?_ hβ hc
    intro m hm hne
    have hcop : m.Coprime h := by
      by_contra hu
      simp [α,coeff,hu] at hne
    exact ⟨hcop,hr m hm (by intro hu; exact hne (by simp [α,coeff,hu]))⟩

end OGP.Gain.Double
end
end

section
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision
00747d4e7d08e05139c4c9d2d3a0bf8208786d99,
Ogp03IntervalOne.TwoPlus, Anon03Single.AsCombine and AsInnerSplit.
We retain the full complex weight, allowing a subpower short side.
-/

open Finset Filter ASingle ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace OGP.Gain.Double

open ASingle.TI (skipSet)


/-- Even the full powerset of pool indices has size at most log H. -/
private lemma count_patterns {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) {H : ℕ}
    (hL : 1 ≤ Real.log H) (k : ℕ) :
    (((range (poolB ε H)).powersetCard (3*k)).card : ℝ) ≤ Real.log H := by
  have hs : (range (poolB ε H)).powersetCard (3*k) ⊆ (range (poolB ε H)).powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  have hc := card_le_card hs
  rw [card_powerset, card_range] at hc
  have hlog := Real.log_nonneg hL
  have htwo := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hp : 0 ≤ (1/2 - ε/4 : ℝ) := by linarith
  have hfloor : (poolB ε H : ℝ) ≤ (1/2 - ε/4) * Real.log (Real.log H) / Real.log 2 :=
    Nat.floor_le (by positivity)
  calc
    _ ≤ (2:ℝ) ^ poolB ε H := by exact_mod_cast hc
    _ ≤ Real.log H := by
      apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le hL)).mp
      rw [Real.log_pow]
      exact ((le_div_iff₀ htwo).mp hfloor).trans (mul_le_of_le_one_left hlog (by linarith))

private lemma sum_masked {ε : ℝ} {H k : ℕ} (hk : 1 ≤ k) (F : ℕ → ℂ) (v : ℕ) :
    marked ε H k F v =
      ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
        masked ε H F J (skipSet J) v := by
  have ht : (if Typical ε H k v then (1 : ℝ) else 0) =
      ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
        if ChowlaCore.phiJ (hitH ε H) J v then (1 : ℝ) else 0 :=
    by
      rw [← ChowlaCore.typ_eq_sum_phiJ (poolB ε H) (3*k) (by omega) (hitH ε H) v]
      simp only [Typical, ChowlaCore.hitSet]
      congr 1
  have hphi (J : Finset ℕ) : ChowlaCore.phiJ (hitH ε H) J v ↔
      (∀ j ∈ J, hitH ε H j v) ∧ (∀ j ∈ skipSet J, ¬ hitH ε H j v) := by
    simp only [skipSet, Finset.mem_sdiff, Finset.mem_range, Finset.lt_sup_iff, id_eq, and_imp,
      ChowlaCore.phiJ]
  calc
    _ = ((if Typical ε H k v then (1 : ℝ) else 0):ℝ) * F v := by
      unfold marked
      split <;> simp
    _ = _ := by
      rw [ht, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun J _ => ?_
      by_cases hp : ChowlaCore.phiJ (hitH ε H) J v
      · rw [masked, ite_eq_left hp, ite_eq_left ((hphi J).mp hp), Complex.ofReal_one, one_mul]
      · rw [masked, ite_eq_right hp, ite_eq_right (mt (hphi J).mpr hp), Complex.ofReal_zero, zero_mul]


theorem boxes {A : Panels} {Γ : Side} (hcol : Saves A Γ) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) (s : Bool) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ stage : ℕ in atTop, ∀ᶠ H : ℕ in atTop,
      ∀ (h M N : ℕ) (Z : Column) (β F σ : ℕ → ℂ),
      Size η H h M N → A stage H h M Z → Rough η H M Z → Bend (Γ stage H) (Real.log H) β →
      (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ 1) →
      (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) → Good η H F σ →
      ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
        coeff h Z m * β n * marked η H k F (moved s (m*n) h)‖ ≤
        (H:ℝ)/(Real.log H)^E := by
  obtain ⟨k,hk,h⟩ : ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ stage : ℕ in atTop, ∀ᶠ H : ℕ in atTop, MaskBound (A stage) (Γ stage H) η E s k H := by
    cases s
    · exact per_minus hcol he he1 hE
    · exact per_plus hcol he he1 hE
  refine ⟨k,hk,?_⟩
  filter_upwards [h] with stage h
  filter_upwards [h,logs.eventually_ge_atTop 1] with H hbox hlog
  intro h M N Z β F σ hz ha hr hbent hb hc hF
  have hl : 1 ≤ Real.log H := hlog
  have hp := zero_lt_one.trans_le hl
  simp_rw [sum_masked hk, mul_sum]
  conv_lhs =>
    enter [1, 2, m]
    rw [sum_comm]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ (hbox h M N Z β F σ hz ha hr hbent hb hc hF)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (count_patterns he he1 hl k) (by positivity)).trans ?_
  rw [Real.rpow_add_one hp.ne']
  exact le_of_eq (by field_simp)

end OGP.Gain.Double
end
end

section
/-!
Truncate a product at an arbitrary threshold. Quantize the endpoints of the
short sums. Each resulting row class can be imposed on the long weight for
free. The discrepancy has fewer than d entries per row.
-/
noncomputable section
open Finset Filter ASingle
open scoped Classical
namespace OGP.Gain.Double

set_option maxHeartbeats 500000 in
lemma stair {M N K Y : ℕ} {D : ℝ} (hK : 0 < K) (hKM : K ≤ M)
    (f : ℕ → ℕ → ℂ) (hf : ∀ m ∈ Ioc M (2*M), ∀ n ∈ Ioc N (2*N), ‖f m n‖ ≤ 1)
    (hbox : ∀ (u : ℕ) (p : ℕ → ℕ) (j : ℕ), Segment (fun n => p n = j) →
      ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), if p n = j then
        (if m ≤ u then f m n else 0) else 0‖ ≤ D) :
    ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), if m*n ≤ Y then f m n else 0‖ ≤
      ((2*K+1:ℕ):ℝ) * D + 2*M*N/K := by
  let d := M/K+1
  have hd : 0 < d := Nat.succ_pos _
  have hmd : M < K*d := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)
  let u := fun n => min (2*M) (Y/(max 1 n))
  let i := fun n => u n / d
  have hi (n : ℕ) : i n ∈ range (2*K+1) := by
    rw [mem_range,Nat.lt_succ_iff]
    apply Nat.le_of_lt
    unfold i
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [mul_assoc]
    exact (min_le_left _ _).trans_lt (by omega)
  have hiSeg (j : ℕ) : Segment (fun n => i n = j) := by
    have hanti : Antitone i := fun _ _ h => Nat.div_le_div_right
      (min_le_min_left _ (Nat.div_le_div_left (max_le_max_left 1 h) (by omega)))
    intro a b c ha hb h₁ h₂
    exact le_antisymm ((hanti ha).trans_eq h₁) (h₂.symm.trans_le (hanti hb))
  let g := fun m n => if m ≤ i n*d then f m n else 0
  have hg : ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), g m n‖ ≤ ((2*K+1:ℕ):ℝ)*D := by
    have he (m n : ℕ) : g m n = ∑ j ∈ range (2*K+1), if i n = j then
        (if m ≤ j*d then f m n else 0) else 0 := by
      rw [sum_eq_single (i n) (fun j _ hj => ite_eq_right (Ne.symm hj)) (fun h => (h (hi n)).elim)]
      simp [g]
    simp_rw [he]
    conv_lhs =>
      enter [1, 2, m]
      rw [sum_comm]
    rw [sum_comm]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ D (fun j _ =>
      hbox (j*d) i j (hiSeg j))).trans ?_)
    rw [card_range, nsmul_eq_mul]
  rw [sum_comm] at hg
  rw [sum_comm]
  refine le_trans (norm_le_norm_add_norm_sub _ _) (add_le_add hg ?_)
  rw [norm_sub_rev,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he (n) (hn : n ∈ Ioc N (2*N)) :
      ‖(∑ m ∈ Ioc M (2*M), if m*n ≤ Y then f m n else 0) -
        (∑ m ∈ Ioc M (2*M), g m n)‖ ≤ (d:ℝ) := by
    have hn0 : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
    have ht : (∑ m ∈ Ioc M (2*M), if m*n ≤ Y then f m n else 0) =
        ∑ m ∈ Ioc M (2*M), if m ≤ u n then f m n else 0 := by
      refine sum_congr rfl fun m hm => ?_
      simp only [u,max_eq_right (show 1 ≤ n from hn0),le_min_iff,(mem_Ioc.mp hm).2,true_and,Nat.le_div_iff_mul_le hn0]
    rw [ht]
    exact short_discrepancy hd (u := u n) (fun m => f m n) (fun m hm => hf m hm n hn)
  refine (sum_le_card_nsmul _ _ _ he).trans ?_
  rw [nsmul_eq_mul,Nat.card_Ioc,show 2*N-N = N by omega]
  have hkd : d*K ≤ 2*M := by
    unfold d
    rw [add_mul,one_mul]
    exact (add_le_add (Nat.div_mul_le_self M K) hKM).trans_eq (two_mul _).symm
  rw [le_div_iff₀ (by positivity)]
  have hk : (d:ℝ)*K ≤ 2*M := by exact_mod_cast hkd
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) N)]

end OGP.Gain.Double
end
end

section
/-!
Short side truncation and dyadic Type II with a moving product cutoff.
-/
noncomputable section
open Finset Filter ASingle ChowlaPoolTypeI
open scoped Classical
namespace OGP.Gain.Double

def Corner (A : Family) (Λ : Source) (s : Bool) (η E : ℝ) (k H : ℕ) : Prop :=
  ∀ (h M N Y : ℕ) (Z : Column) (β F σ : ℕ → ℂ),
    Size η H h M N → (∀ u : ℕ, A H h M (clip Z u)) → Rough η H M Z → Bend Λ (Real.log H) β →
    (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ 1) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) → Good η H F σ →
    ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
      if m*n ≤ Y then coeff h Z m * β n * marked η H k F (moved s (m*n) h) else 0‖ ≤
      (H:ℝ)/(Real.log H)^E

theorem corners {A : Panels} {Γ : Side} (hcol : Saves A Γ) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) (s : Bool) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ stage : ℕ in atTop, ∀ᶠ H : ℕ in atTop, Corner (A stage) (Γ stage H) s η E k H := by
  obtain ⟨k,hk,hbox⟩ := boxes hcol he he1 (show 0 < 2*E+3 by positivity) s
  obtain ⟨L₀,_,ht⟩ := exp_rpow_beats_poly (C := 1) (α := E+1)
    (c := 20) (β := 1-η/8) zero_le_one (by norm_num) (by linarith)
  refine ⟨k,hk,?_⟩
  filter_upwards [hbox] with stage hbox
  filter_upwards [hbox,logs.eventually_ge_atTop 5,logs.eventually_ge_atTop L₀]
    with H hb h5 h₀
  intro h M N Y Z β F σ hz ha hr hbent hβ hc hF
  let L := Real.log H
  have hl : 5 ≤ L := h5
  have hp : 0 < L := by linarith
  let K := ⌈L^(E+1)⌉₊
  have hk0 : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKM : K ≤ M := by
    apply Nat.ceil_le.mpr
    have he' := ht L h₀
    rw [one_mul] at he'
    exact (he'.trans hz.grid).trans (Real.rpow_le_self_of_one_le (by linarith [hz.min])
      (by norm_num))
  have hbnd := hz.bound
  rw [mul_assoc] at hbnd
  have hxm : (M:ℝ)*N ≤ H := by exact_mod_cast (show M*N ≤ H by omega)
  let f (m n : ℕ) := coeff h Z m * β n * marked η H k F (moved s (m*n) h)
  refine (stair (Y := Y) (D := H/L^(2*E+3)) hk0 hKM f ?_ ?_).trans
    (stair_cost hE hl (Nat.cast_nonneg _) hxm)
  · intro m _ n hn
    exact unit_mul (unit_mul
      (coeff_bd h Z m) (hβ n hn)) (marked_bd hF k _)
  intro u p j hseg
  let b := fun n => if p n = j then β n else 0
  have hr' : Rough η H M (clip Z u) := by
    intro m hm hne
    exact hr m hm (by intro hz; simp [clip,hz] at hne)
  have hb' (n) (hn : n ∈ Ioc N (2*N)) : ‖b n‖ ≤ 1 := by
    unfold b
    split
    · exact hβ n hn
    · simp
  have hc' (n) (hn : n ∈ Ioc N (2*N)) (hne : b n ≠ 0) : n.Coprime h :=
    hc n hn (by intro hz; simp [b,hz] at hne)
  have hb₀ : Bend (Γ stage H) (Real.log H) b := by
    convert hbent.trim hseg using 1
    funext n;unfold b;split_ifs <;> rfl
  refine le_of_eq_of_le ?_ (hb h M N (clip Z u) b F σ hz (ha u) hr' hb₀ hb' hc' hF)
  congr 1
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  by_cases hp : p n = j <;> by_cases hu : m ≤ u <;> simp [f,b,hp,coeff,clip,hu]

end OGP.Gain.Double
end
end

section
/-!
Truncated hyperbola sums. There is no lower bound on the truncation point.
A very short long-variable interval is estimated by its cardinality.
-/
noncomputable section
open Finset Filter ASingle
open scoped Classical
namespace OGP.Gain.Double

variable {s : Bool} {η E : ℝ} {H h k Y M N : ℕ} {Z : Column} {β F σ : ℕ → ℂ}

lemma hyper_bound {A : Family} {Λ : Source} (hc : Corner A Λ s η E k H)
    (hH : 1 ≤ H) (hl : 4 ≤ Real.log H)
    (hsl : (H:ℝ)^(1/2:ℝ) ≤ H/(Real.log H)^E)
    (hh : 1 ≤ h) (hd : h ∣ H) (hhL : (h:ℝ) ≤ Real.log H) (hY : 4*Y < H)
    (hz : Ready A η H h Z) (hbent : Bend Λ (Real.log H) β) (hβ : ∀ n, ‖β n‖ ≤ 1)
    (hcβ : ∀ n, β n ≠ 0 → n.Coprime h) (hF : Good η H F σ) :
    ‖∑ m ∈ Ioc 0 H, ∑ n ∈ Ioc 0 H, term s η H h k Y Z β F m n‖ ≤
      (Real.log H)^2 * ((Real.log H)^2 * (H/(Real.log H)^E)) := by
  have hL : 0 < Real.log H := by linarith
  have h1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  let f := term s η H h k Y Z β F
  have hb := term_bd s k Y h Z hβ hF
  have h0 : ∀ m n, H < m*n → f m n = 0 := by
    intro m n hu
    by_contra h
    have := (term_support h).2
    omega
  refine double_dyads hH hl f (by positivity) h0 ?_ ?_ ?_
  · intro n
    by_contra hn
    exact (term_support hn).1 hz.one
  · intro M hM
    by_cases hc : ∃ m ∈ Ioc M (2*M), Z.value m ≠ 0
    · have hcap := (hz.data M hM hc).1.cap
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun m _ => hb m 1)).trans ?_)
      rw [nsmul_eq_mul,Nat.card_Ioc,show 2*M-M=M by omega,mul_one]
      exact hcap.trans ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/100:ℝ) ≤ 1/2)).trans hsl)
    push Not at hc
    rw [sum_eq_zero fun m hm => by
      by_contra hn
      exact (term_support hn).1 (hc _ hm),norm_zero]
    positivity
  intro M N hM hN
  by_cases hn : ∃ m ∈ Ioc M (2*M), ∃ n ∈ Ioc N (2*N), f m n ≠ 0
  swap
  · push Not at hn
    rw [sum_eq_zero fun m hm => sum_eq_zero (hn m hm),norm_zero]
    positivity
  obtain ⟨m,hm,n,hn,hne⟩ := hn
  obtain ⟨hm0,hmy⟩ := term_support hne
  obtain ⟨hs,ha,hr⟩ := hz.data M hM ⟨m,hm,hm0⟩
  by_cases hsm : (N:ℝ) ≤ (H:ℝ)^(1/50:ℝ)
  · exact box_short f hb ((small_product hH hs hsm).trans hsl)
  have hN' := le_of_not_ge hsm
  have hMN : M ≤ N := Nat.cast_le (α := ℝ) |>.mp (hs.cap.trans
    ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/100:ℝ) ≤ 1/50)).trans hN'))
  have ht : M*N ≤ Y :=
    (Nat.mul_le_mul (mem_Ioc.mp hm).1.le (mem_Ioc.mp hn).1.le).trans hmy
  have hbound : 4*M*N < H := by rw [mul_assoc]; omega
  exact hc h M N Y Z β F σ
    ⟨hd,hh,hhL,Nat.cast_le.mp (hhL.trans hs.log),hMN,hs.min,hs.two,hs.grid,hs.room,hN',hbound⟩
    ha hr hbent (fun n _ => hβ n) (fun n _ => hcβ n) hF

theorem hyper {A : Panels} {Γ : Side} (hcol : Saves A Γ) (he : 0 < η) (he1 : η < 1)
    (hE : 0 < E) (s : Bool) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ stage : ℕ in atTop, ∀ᶠ H : ℕ in atTop, ∀ h Y : ℕ, ∀ Z : Column, ∀ β F σ : ℕ → ℂ,
      1 ≤ h → h ∣ H → (h:ℝ) ≤ Real.log H → 4*Y < H →
      Ready (A stage) η H h Z → Bend (Γ stage H) (Real.log H) β → (∀ n, ‖β n‖ ≤ 1) → (∀ n, β n ≠ 0 → n.Coprime h) →
      Good η H F σ →
      ‖∑ m ∈ Ioc 0 H, ∑ n ∈ Ioc 0 H, term s η H h k Y Z β F m n‖ ≤
        H/(Real.log H)^E := by
  obtain ⟨k,hk,hb⟩ := corners hcol he he1 (show 0 < E+4 by positivity) s
  refine ⟨k,hk,?_⟩
  filter_upwards [hb] with stage hb
  filter_upwards [eventually_ge_atTop 1,logs.eventually_ge_atTop 4,log_slack (E+4),hb]
    with H hH h4 hsl hc
  intro h Y Z β F σ hh hd hhL hY hz hbent hβ hcβ hF
  refine (hyper_bound hc hH h4 hsl hh hd hhL hY hz hbent hβ hcβ hF).trans_eq ?_
  have hL : 0 < Real.log H := (show (0:ℝ) < 4 by norm_num).trans_le h4
  rw [Real.rpow_add hL, show (Real.log H)^(4:ℝ) = (Real.log H)^4 by simp]
  field_simp

end OGP.Gain.Double
end
end

section
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision
00747d4e7d08e05139c4c9d2d3a0bf8208786d99, Ogp03IntervalOne.Gcd.
The short factor cannot contain a prime dividing the shift.
-/
noncomputable section
open Finset Filter ASingle
open scoped Classical
namespace OGP.Gain.Double
open private Ogp.typical_split Ogp.good_dilate_dvd from Conjectures.Goldbach.Ogp03IntervalOne.Gcd

def UniformGain (A : Family) (Λ : Source) (s : Bool) (η E : ℝ) (k H : ℕ) :=
  ∀ (Y h : ℕ), 1 ≤ h → h ∣ H → (h:ℝ) ≤ Real.log H → 4*Y < H →
    ∀ Z : Column, Fits A η H Z → ∀ β, Λ β → (∀ n, ‖β n‖ ≤ 1) →
    ∀ F σ, Good η H F σ →
      ‖∑ n ∈ (Ioo 0 (Y+1)).filter (fun n => Typical η H k (Ogp.step s h n)),
        convSum Z.value β n * F (Ogp.step s h n)‖ ≤ (H:ℝ)/(Real.log H)^E

theorem remove_common {A : Panels} {Γ : Side} (hcol : Saves A Γ) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) (s : Bool) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ stage : ℕ in atTop, ∀ᶠ H : ℕ in atTop, UniformGain (A stage) (Γ stage H) s η E k H := by
  obtain ⟨k,hk,hcore⟩ := hyper hcol he he1 (show 0 < E+1 by positivity) s
  refine ⟨k,hk,?_⟩
  filter_upwards [hcore] with stage hcore
  filter_upwards [hcore,logs.eventually_ge_atTop 1] with H hc hL
  have hl : 0 < Real.log H := zero_lt_one.trans_le hL
  intro Y h hh hd hb hY Z hz β horigin hβ F σ hF
  rw [Ogp.typical_split s hh hd]
  refine (norm_sum_le _ _).trans ?_
  trans ∑ _g ∈ h.divisors, (H:ℝ)/(Real.log H)^(E+1)
  · refine sum_le_sum fun g hg => ?_
    have hgh := (Nat.mem_divisors.mp hg).1
    have hgpos := Nat.pos_of_mem_divisors hg
    have hdiv : 1 ≤ h / g := (Nat.one_le_div_iff hgpos).mpr (Nat.le_of_dvd hh hgh)
    have hdivH := (Nat.div_dvd_of_dvd hgh).trans hd
    have hdB := (Nat.cast_le.mpr (Nat.div_le_self h g)).trans hb
    have hTH : 4 * (Y/g) < H := by have := Nat.div_le_self Y g; omega
    let b := fun n => β (g*n)
    have hbd (n) : ‖avoid (h/g) b n‖ ≤ 1 := by
      unfold avoid
      split
      · exact hβ _
      · simp
    have hcop (n) (hne : avoid (h/g) b n ≠ 0) : n.Coprime (h/g) := by
      by_contra hu
      simp [avoid,hu] at hne
    have hgrid := hc (h/g) (Y/g) Z _ _ _ hdiv hdivH hdB hTH
      (hz.ready _ hdiv hdivH hdB)
      (bend_init horigin hgpos ((Nat.cast_le.mpr (Nat.le_of_dvd hh hgh)).trans hb) hdiv hdB) hbd hcop (Ogp.good_dilate_dvd hF (hgh.trans hd))
    rw [product_identity (by omega)] at hgrid
    refine le_of_eq_of_le ?_ hgrid
    congr 1
    refine sum_congr rfl fun m hm => ?_
    have hm0 := (mem_Ioo.mp (mem_filter.mp hm).1).1
    have ht := (Nat.cast_le.mpr (Nat.le_of_dvd hh hgh)).trans hb
    rw [conv_dilate hgpos hm0 _ _ (hz.prime g hgpos ht)]
  rw [sum_const,nsmul_eq_mul]
  have hcard : (h.divisors.card:ℝ) ≤ Real.log H :=
    (Nat.cast_le.mpr (Nat.card_divisors_le_self h)).trans hb
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  rw [Real.rpow_add_one hl.ne']
  field_simp

end OGP.Gain.Double
end
end

section
/-! Both directions of the shift, at every shorter endpoint. -/
noncomputable section
open Finset Filter ASingle OGP.Shift
open DeltaTransfer (Cancellation)
open scoped Classical
namespace OGP.Gain.Double

lemma cancel_negative {A : Family} {Λ : Source} {η : ℝ} {H k B X h : ℕ}
    (hgain : UniformGain A Λ true η B k H) (hh : 1 ≤ h) (hd : h ∣ H)
    (hb : (h:ℝ) ≤ Real.log H) (hx : 4*(1+X+h) < H)
    {Z : Column} (hz : Fits A η H Z) {β : ℕ → ℂ} (horigin : Λ β) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    Cancellation ((indices (-(h:ℤ)) X).filter (Typical η H k))
      (shifted (convSum Z.value β) (-(h:ℤ))) (2*(H/(Real.log H)^B)) := by
  intro f h1 h2 h3
  rw [signed_sum]
  have hu := hgain (X-h) h hh hd hb (by omega) Z hz β horigin hβ (awayZero f) f
    (good_test η H ⟨h1,h2,h3⟩)
  rw [Real.rpow_natCast] at hu
  have he : Ioo 0 (X-h+1) = Ico 1 (1+(X-h)) := by ext; simp; omega
  have hpos (n : ℕ) : 0 < n+h := by omega
  simp only [he,Ogp.step,ite_true,awayZero,hpos] at hu
  exact hu.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma cancel_positive {A : Family} {Λ : Source} {η : ℝ} {H k B X h : ℕ}
    (hgain : UniformGain A Λ false η B k H) (hh : 1 ≤ h) (hd : h ∣ H)
    (hb : (h:ℝ) ≤ Real.log H) (hx : 4*(1+X+h) < H)
    {Z : Column} (hz : Fits A η H Z) {β : ℕ → ℂ} (horigin : Λ β) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    Cancellation ((indices (h:ℤ) X).filter (Typical η H k))
      (shifted (convSum Z.value β) (h:ℤ)) (2*(H/(Real.log H)^B)) := by
  intro f h1 h2 h3
  have hl : 0 ≤ Real.log H := (Nat.cast_nonneg _).trans hb
  have hw : ∀ Y : ℕ, Y ≤ 1+X+h →
      ‖∑ n ∈ (Ioo 0 Y).filter (fun n => Typical η H k (n-h)),
        convSum Z.value β n * awayZero f (n-h)‖ ≤ (H:ℝ)/(Real.log H)^B := by
    rintro (_|Y) hY
    · rw [Ioo_self,filter_empty,sum_empty,norm_zero]; positivity
    simpa only [Ogp.step,Bool.false_eq_true,ite_false,Real.rpow_natCast] using
      hgain Y h hh hd hb (by omega) Z hz β horigin hβ _ _ (good_test η H ⟨h1,h2,h3⟩)
  have hu := Ogp.window 1 X h (1+X+h) le_rfl le_rfl (Typical η H k)
    (convSum Z.value β) (awayZero f) _ hw
  have he : indices (h:ℤ) X = Ico 1 (1+X) := by ext; simp [indices]; omega
  rw [he]
  refine le_of_eq_of_le ?_ hu
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (mem_Ico.mp (mem_filter.mp hn).1).1
  simp [shifted,awayZero,hn0,show ((n:ℤ)+h).toNat = n+h by omega]

theorem signed_cancel {A : Panels} {Γ : Side} (hcol : Saves A Γ) {η : ℝ} (he : 0 < η) (he1 : η < 1)
    {B : ℕ} (hB : 0 < B) :
    ∃ k k' : ℕ, ∀ᶠ stage : ℕ in atTop, ∀ᶠ H : ℕ in atTop, ∀ (X : ℕ) (h : ℤ),
      h ≠ 0 → 4*(1+X+h.natAbs) < H → h.natAbs ∣ H → (h.natAbs:ℝ) ≤ Real.log H →
      ∀ Z : Column, Fits (A stage) η H Z → ∀ β, Γ stage H β → (∀ n, ‖β n‖ ≤ 1) →
      ∃ i : ℕ, (i = k ∨ i = k') ∧ Cancellation ((indices h X).filter (Typical η H i))
        (shifted (convSum Z.value β) h) (2*((H:ℝ)/(Real.log H)^B)) := by
  obtain ⟨k,_,hp⟩ := remove_common hcol he he1 (Nat.cast_pos.mpr hB) false
  obtain ⟨k',_,hn⟩ := remove_common hcol he he1 (Nat.cast_pos.mpr hB) true
  refine ⟨k,k',?_⟩
  filter_upwards [hp,hn] with stage hp hn
  filter_upwards [hp,hn] with H hp hn
  intro X t ht hx hd hl Z hz β horigin hβ
  let a := t.natAbs
  have ha : 1 ≤ a := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ht)
  rcases lt_or_gt_of_ne ht with neg|pos
  · have ht' : t = -(a:ℤ) := by unfold a; omega
    refine ⟨k',.inr rfl,?_⟩
    rw [ht']
    exact cancel_negative hn ha hd hl hx hz horigin hβ
  · have ht' : t = (a:ℤ) := by unfold a; omega
    refine ⟨k,.inl rfl,?_⟩
    rw [ht']
    exact cancel_positive hp ha hd hl hx hz horigin hβ

end OGP.Gain.Double
end
end
