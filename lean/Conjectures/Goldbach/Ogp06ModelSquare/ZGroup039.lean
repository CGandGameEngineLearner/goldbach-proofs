import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup038
import Conjectures.Goldbach.Ogp06LocalLaw.Bilinear.Single

-- LongSingle
noncomputable section
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Ogp06LocalLaw.Bilinear.Single, Goldbach-Proofs contributors.
The common lower bound used in the minor arcs need only be subexponential.
-/

open Finset Filter ASingle ChowlaPoolTypeI
open scoped Classical
namespace OGP.Gain.Long

abbrev floorSize (H : ℕ) := DM.Scale.top (98/100) H

structure Size (η : ℝ) (H h M N : ℕ) : Prop where
  dvd : h ∣ H
  pos : 1 ≤ h
  log : (h:ℝ) ≤ Real.log H
  small : h ≤ M
  smallN : h ≤ N
  left : floorSize H ≤ M
  budget : Real.log H ≤ floorSize H
  min : 16 ≤ floorSize H
  two : 2 ≤ floorSize H^(1/50:ℝ)
  grid : Real.exp (20 * Real.log (H:ℝ) ^ (1 - η/8)) ≤ floorSize H ^ ((1/50:ℝ)/1000)
  room : Real.exp (2 * Real.log (H:ℝ) ^ (1/2 - η/8)) ≤ M
  large : floorSize H ≤ N
  bound : 4*M*N < H

def MaskBound (A : Family) (η E : ℝ) (s : Bool) (k H : ℕ) : Prop :=
  ∀ (h M N : ℕ) (Z : Column) (β F σ : ℕ → ℂ),
    Size η H h M N → A H h M Z → Rough η H M Z →
    (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ 1) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) → Good η H F σ →
    ∀ J ∈ (range (poolB η H)).powersetCard (3*k),
    ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
      coeff h Z m * β n * masked η H F J (ASingle.TI.skipSet J) (moved s (m*n) h)‖ ≤
      (H:ℝ)/(Real.log H)^(E+1)

open private Ogp.Fwd.pool_mass_two Ogp.Fwd.pool_sizes_two from Conjectures.Goldbach.Ogp03IntervalOne.TwoPlus


set_option maxHeartbeats 500000 in
theorem per_minus {A : Family} (hcol : Saves A) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, MaskBound A η E false k H := by
  let R := 2*(E+6)
  have hR : 1 ≤ R := by unfold R; linarith
  obtain ⟨k,hk,A0,hA0,H₁,_,hmin⟩ := CU.short_minor_arc
    he he1 (zero_lt_one.trans_le hR) zero_le_one (le_refl 0)
  obtain ⟨H₂,_,hmaj⟩ := major_arc_long hcol he he1 hA0 (le_refl 0) hR hk 1 zero_lt_one
  refine ⟨k,hk,?_⟩
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp logs
  have hpow := (tendsto_rpow_atTop (by positivity : 0 < η/8)).comp logs
  filter_upwards [eventually_ge_atTop H₁, eventually_ge_atTop H₂,
    eventually_ge_atTop 100, Ogp.Fwd.pool_mass_two he he1,
    logs.eventually_ge_atTop 1, hlim.eventually_ge_atTop (200+(k:ℝ)),
    hpow.eventually_ge_atTop 3, mask_cost he hE k,
    DM.Scale.tall (by norm_num : (0:ℝ)<98/100) A0]
    with H hH₁ hH₂ hH hm hL hlarge hLη hcost htail
  intro h M N Z β F σ hz ha hr hb hc hF J hJ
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
  have hN := hh.trans hz.smallN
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
      hbig hhMN ha hr (by rw [← DM.Scale.pw_eq hl0];exact htail.le.trans hz.large) (by simpa using hz.log) hQ.val (fun i => (hQ.bd i).1)
      (fun i p hp => hpool i p (hQ.sub i hp)) hβ hc
  · intro Q hQ _ α hbig j _
    have hml : (floorSize H)^(1/50:ℝ) ≤ floorSize H :=
      Real.rpow_le_self_of_one_le (by linarith [hz.min]) (by norm_num)
    have hb' : (h:ℝ) ≤ 2*(floorSize H) := by linarith [hz.budget,hz.log,hz.min]
    refine hmin H H h M N (floorSize H) Q lam α β j hH₁ hh hhX le_rfl hX hM hN hbig (by omega)
      hz.min hz.two hz.grid hb' (hml.trans hz.left) (hml.trans hz.large)
      hQ.val hQ.bd (fun i p hp => hpool i p (hQ.sub i hp)) hlo hsep
      (fun i => (Nat.cast_le.mpr (card_le_card (hQ.sub i))).trans (hcard i))
      (fun i p hp => hlam i p (hQ.sub i hp)) (fun m _ => coeff_bd h Z m) ?_ hβ hc
    intro m hm hne
    have hcop : m.Coprime h := by
      by_contra hu
      simp [α,coeff,hu] at hne
    exact ⟨hcop,hr m hm (by intro hu; exact hne (by simp [α,coeff,hu]))⟩

set_option maxHeartbeats 500000 in
theorem per_plus {A : Family} (hcol : Saves A) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, MaskBound A η E true k H := by
  let R := 2*(E+6)
  have hR : 1 ≤ R := by unfold R; linarith
  obtain ⟨k,hk,A0,hA0,H₁,_,hmin⟩ := ADouble.short_minor_arc
    he he1 (zero_lt_one.trans_le hR) zero_le_one (le_refl 0)
  obtain ⟨H₂,_,hmaj⟩ := Plus.major_arc_long hcol he he1 hA0 (le_refl 0) hR hk 1 zero_lt_one
  refine ⟨k,hk,?_⟩
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp logs
  have hpow := (tendsto_rpow_atTop (by positivity : 0 < η/8)).comp logs
  filter_upwards [eventually_ge_atTop H₁, eventually_ge_atTop H₂,
    eventually_ge_atTop 100, Ogp.Fwd.pool_mass_two he he1,
    logs.eventually_ge_atTop 1, hlim.eventually_ge_atTop (200+(k:ℝ)),
    hpow.eventually_ge_atTop 3, mask_cost he hE k,
    DM.Scale.tall (by norm_num : (0:ℝ)<98/100) A0]
    with H hH₁ hH₂ hH hm hL hlarge hLη hcost htail
  intro h M N Z β F σ hz ha hr hb hc hF J hJ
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
  have hN := hh.trans hz.smallN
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
      hbig hhMN ha hr (by rw [← DM.Scale.pw_eq hl0];exact htail.le.trans hz.large) (by simpa using hz.log) hQ.val (fun i => (hQ.bd i).1)
      (fun i p hp => hpool i p (hQ.sub i hp)) hβ hc
  · intro Q hQ _ α hbig j _
    have hml : (floorSize H)^(1/50:ℝ) ≤ floorSize H :=
      Real.rpow_le_self_of_one_le (by linarith [hz.min]) (by norm_num)
    have hb' : (h:ℝ) ≤ 2*(floorSize H) := by linarith [hz.budget,hz.log,hz.min]
    refine hmin H H h M N (floorSize H) Q lam α β j hH₁ hh hhX le_rfl hX hM hN hbig (by omega)
      hz.min hz.two hz.grid hb' (hml.trans hz.left) (hml.trans hz.large)
      hQ.val hQ.bd (fun i p hp => hpool i p (hQ.sub i hp)) hlo hsep
      (fun i => (Nat.cast_le.mpr (card_le_card (hQ.sub i))).trans (hcard i))
      (fun i p hp => hlam i p (hQ.sub i hp)) (fun m _ => coeff_bd h Z m) ?_ hβ hc
    intro m hm hne
    have hcop : m.Coprime h := by
      by_contra hu
      simp [α,coeff,hu] at hne
    exact ⟨hcop,hr m hm (by intro hu; exact hne (by simp [α,coeff,hu]))⟩

open private OGP.Gain.sum_masked OGP.Gain.count_patterns from Conjectures.Goldbach.Ogp06LocalLaw.Bilinear.Single

theorem boxes {A : Family} (hcol : Saves A) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) (s : Bool) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop,
      ∀ (h M N : ℕ) (Z : Column) (β F σ : ℕ → ℂ),
      Size η H h M N → A H h M Z → Rough η H M Z →
      (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ 1) →
      (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) → Good η H F σ →
      ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
        coeff h Z m * β n * marked η H k F (moved s (m*n) h)‖ ≤
        (H:ℝ)/(Real.log H)^E := by
  obtain ⟨k,hk,h⟩ : ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, MaskBound A η E s k H := by
    cases s
    · exact per_minus hcol he he1 hE
    · exact per_plus hcol he he1 hE
  refine ⟨k,hk,?_⟩
  filter_upwards [h,logs.eventually_ge_atTop 1] with H hbox hlog
  intro h M N Z β F σ hz ha hr hb hc hF
  have hl : 1 ≤ Real.log H := hlog
  have hp := zero_lt_one.trans_le hl
  simp_rw [OGP.Gain.sum_masked hk, mul_sum]
  conv_lhs =>
    enter [1, 2, m]
    rw [sum_comm]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ (hbox h M N Z β F σ hz ha hr hb hc hF)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (OGP.Gain.count_patterns he he1 hl k) (by positivity)).trans ?_
  rw [Real.rpow_add_one hp.ne']
  exact le_of_eq (by field_simp)

def Corner (A : Family) (s : Bool) (η E : ℝ) (k H : ℕ) : Prop :=
  ∀ (h M N Y : ℕ) (Z : Column) (β F σ : ℕ → ℂ),
    Size η H h M N → (∀ u : ℕ, A H h M (clip Z u)) → Rough η H M Z →
    (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ 1) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) → Good η H F σ →
    ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
      if m*n ≤ Y then coeff h Z m * β n * marked η H k F (moved s (m*n) h) else 0‖ ≤
      (H:ℝ)/(Real.log H)^E

theorem corners {A : Family} (hcol : Saves A) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) (s : Bool) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, Corner A s η E k H := by
  obtain ⟨k,hk,hbox⟩ := boxes hcol he he1 (show 0 < 2*E+3 by positivity) s
  obtain ⟨L₀,_,ht⟩ := exp_rpow_beats_poly (C := 1) (α := E+1)
    (c := 20) (β := 1-η/8) zero_le_one (by norm_num) (by linarith)
  refine ⟨k,hk,?_⟩
  filter_upwards [hbox,logs.eventually_ge_atTop 5,logs.eventually_ge_atTop L₀]
    with H hb h5 h₀
  intro h M N Y Z β F σ hz ha hr hβ hc hF
  let L := Real.log H
  have hl : 5 ≤ L := h5
  have hp : 0 < L := by linarith
  let K := ⌈L^(E+1)⌉₊
  have hk0 : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKM : K ≤ M := by
    apply Nat.ceil_le.mpr
    have he' := ht L h₀
    rw [one_mul] at he'
    exact ((he'.trans hz.grid).trans (Real.rpow_le_self_of_one_le (by linarith [hz.min])
      (by norm_num))).trans hz.left
  have hbnd := hz.bound
  rw [mul_assoc] at hbnd
  have hxm : (M:ℝ)*N ≤ H := by exact_mod_cast (show M*N ≤ H by omega)
  let f (m n : ℕ) := coeff h Z m * β n * marked η H k F (moved s (m*n) h)
  refine (stair (Y := Y) (D := H/L^(2*E+3)) hk0 hKM f ?_ ?_).trans
    (stair_cost hE hl (Nat.cast_nonneg _) hxm)
  · intro m _ n hn
    exact unit_mul (unit_mul
      (coeff_bd h Z m) (hβ n hn)) (marked_bd hF k _)
  intro u p j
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
  refine le_of_eq_of_le ?_ (hb h M N (clip Z u) b F σ hz (ha u) hr' hb' hc' hF)
  congr 1
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  by_cases hp : p n = j <;> by_cases hu : m ≤ u <;> simp [f,b,hp,coeff,clip,hu]

end OGP.Gain.Long
end
