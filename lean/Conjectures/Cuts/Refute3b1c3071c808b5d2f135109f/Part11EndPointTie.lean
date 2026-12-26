import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part10RectNegativeSamples

/- EndPointTie -/
section
noncomputable section
namespace MaxFive.EndPoint.Two
variable {w : Form X} {D : X → ℝ} {s : ℝ} (o : Two w D)

def tau := o.a - o.d

lemma tau_pos (h : 1 ≤ (1-o.r) * o.tau) : 0 < o.tau := by
  by_contra! hn
  linarith only [h, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr o.hr_le) hn]

theorem Chart.obstruction {o : Two w D} (P : o.Chart) (h : Balance w D s)
    (hr : P.R 0 = o.tau) (hs : P.S 0 = o.tau) {G H : X4 → ℝ}
    (hm : Jet P.M 0 G) (hj : Jet P.S 0 H) :
    CanMin (fun x => max (P.Q x) (H x) - G x) := by
  have he : P.Q 0 + o.a = P.S 0 + o.d := by rw [P.q0, zero_add, hs, tau, sub_add_cancel]
  have hf := (shift_jet P.jQ o.a).max_eq (shift_jet hj o.d) he
  have ht : 0 < s * (P.M 0 - P.F 0) := by
    rw [o.pos h, one_mul, P.max0, P.val0, hs, hr, tau, sub_add_cancel, max_self]
    have hd : o.d < 0 := by linarith only [(o.bounds h).2, inv_pos.mpr o.hr_pos]
    have ha : o.a < o.a-o.d := by linarith only [hd]
    exact sub_pos.mpr (ha.trans_le (le_max_right _ _))
  exact (P.both h ht hm hf).2

theorem Chart.obstruction_peak {o : Two w D} (P : o.Chart) (h : Balance w D s)
    (hr : P.R 0 = o.tau) (hs : P.S 0 = o.tau) {G : X4 → ℝ}
    (hm : Jet P.M 0 G) (hj : Jet P.S 0 EndMin.B) (hq : P.Q = EndMin.A) :
    CanMin (fun x => fullPeak x - G x) := by
  have hh := P.obstruction h hr hs hm hj
  simp only [EndMin.peak, hq] at hh ⊢
  exact hh

theorem edge (h : Balance w D s) (ht : (1-o.r) * o.tau = 1) : False := by
  have hp := o.tau_pos ht.ge
  have hr : o.r < 1 := by
    by_contra! hn
    linarith only [ht, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hp.le]
  let P := o.standard o.tau o.tau o.tau (by linarith only [ht])
    (EndMin.coord 0) (EndMin.coord 1) (EndMin.coord 2) (EndMin.coord 3)
  have hz : P.a + P.b - P.e = o.tau := by
    change o.tau + o.tau - o.tau = o.tau
    ring
  have h₁ : P.R 0 = o.tau := by
    rw [P.r0]
    change max (max o.tau o.tau) o.tau = o.tau
    rw [max_self, max_self]
  have h₂ : P.S 0 = o.tau := by rw [P.s0, h₁, hz, max_self]
  let R' := fun y : X4 => max (EndMin.A y) (P.E y)
  have jr : Jet P.R 0 R' := by
    have j := (aff_jet P.a P.A).max_eq (aff_jet P.b P.B)
      (by rw [map_zero, map_zero, add_zero, add_zero]; rfl)
    exact j.max_eq (aff_jet P.e P.E) (by
      rw [map_zero, map_zero, map_zero, add_zero, add_zero, add_zero]
      exact max_self _)
  have jm : Jet P.M 0 R' := P.jQ.max_right jr (by rw [P.q0, h₁]; exact hp)
  have js : Jet P.S 0 (fun x => max (R' x) (P.Z x)) :=
    jr.max_eq (aff_jet (P.a+P.b-P.e) P.Z) (by rw [h₁, hz, map_zero, add_zero])
  obtain ⟨U, V, hu, hv, he⟩ := P.obstruction h h₁ h₂ jm js
  have hE : P.E ![1,1,0,0] > 1 := by
    have h₀ := P.ker ![1,1,0,0]
    change o.p*1 + (1-o.p)*1 - o.r * P.E ![1,1,0,0] - o.u*0 - o.v*0 = 0 at h₀
    exact (mul_lt_mul_iff_right₀ o.hr_pos).mp (by linarith only [hr, h₀])
  apply endMin_edge hE hu hv
  intro x
  have hZ : P.Z x ≤ fullPeak x := P.Z_le x (fullPeak_ge x 0) (fullPeak_ge x 1)
    (fullPeak_ge x 2) (fullPeak_ge x 3)
  have hmax : max (P.Q x) (max (R' x) (P.Z x)) = max (fullPeak x) (P.E x) := by
    change max (EndMin.B x) (max (max (EndMin.A x) (P.E x)) (P.Z x)) = _
    rw [← max_assoc, ← max_assoc, max_comm (EndMin.B x), ← EndMin.peak,
      max_eq_left (hZ.trans (le_max_left _ _))]
  rw [← hmax]
  exact he x

end MaxFive.EndPoint.Two
end
end

/- EndPointLarge -/
section
noncomputable section
namespace MaxFive.EndPoint.Two
variable {w : Form X} {D : X → ℝ} {s : ℝ} (o : Two w D)

def high : o.Chart where
  a := (1-(1-o.p-o.r)*o.tau)/o.p
  b := o.tau
  e := o.tau
  A := o.p⁻¹ • (o.r • EndMin.coord 3 + o.u • EndMin.coord 0 +
    o.v • EndMin.coord 1 - (1-o.p) • EndMin.coord 2)
  B := EndMin.coord 2
  U := EndMin.coord 0
  V := EndMin.coord 1
  E := EndMin.coord 3
  spot := by
    rw [mul_div_cancel₀ _ o.hp.ne']
    ring
  ker x := by
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, smul_eq_mul,
      ← mul_assoc o.p o.p⁻¹, mul_inv_cancel₀ o.hp.ne', one_mul]
    ring

theorem large (h : Balance w D s) (ht : 1 < (1-o.r) * o.tau) : False := by
  let P := o.high
  have hp := o.tau_pos ht.le
  have ha : P.a < o.tau := by
    change (1-(1-o.p-o.r)*o.tau)/o.p < o.tau
    exact (div_lt_iff₀ o.hp).mpr (by linarith only [ht])
  have hb : P.b = o.tau := rfl
  have he : P.e = o.tau := rfl
  have hz : P.a + P.b - P.e < o.tau := by rw [hb, he, add_sub_cancel_right]; exact ha
  have hr : P.R 0 = o.tau := by rw [P.r0, hb, he, max_eq_right ha.le, max_self]
  have hs : P.S 0 = o.tau := by rw [P.s0, hr, max_eq_left hz.le]
  have jr : Jet P.R 0 EndMin.B := by
    have j := (aff_jet P.a P.A).max_right (aff_jet P.b P.B)
      (by rw [map_zero, map_zero, add_zero, add_zero, hb]; exact ha)
    exact j.max_eq (aff_jet P.e P.E) (by
      rw [map_zero, map_zero, map_zero, add_zero, add_zero, add_zero, hb, he,
        max_eq_right ha.le])
  have jm : Jet P.M 0 EndMin.B := P.jQ.max_right jr (by rw [P.q0, hr]; exact hp)
  have js : Jet P.S 0 EndMin.B := jr.max_left (aff_jet (P.a+P.b-P.e) P.Z)
    (by rw [map_zero, add_zero, hr]; exact hz)
  exact (P.obstruction_peak h hr hs jm js rfl).not_sub_peak (shPair P.B P.E)

end MaxFive.EndPoint.Two
end
end

/- EndPointLow -/
section
noncomputable section
namespace MaxFive.EndPoint.Two
variable {w : Form X} {D : X → ℝ} {s : ℝ} (o : Two w D)

def lowB : Form X4 := (o.r-1+o.p)⁻¹ • ((o.p-o.r) • EndMin.coord 2 +
  o.r • EndMin.coord 3 - o.u • EndMin.coord 0 - o.v • EndMin.coord 1)

def low (hp : 0 < o.r-1+o.p) : o.Chart where
  a := o.tau
  b := (o.p*o.tau-1)/(o.r-1+o.p)
  e := (o.p*o.tau-1)/(o.r-1+o.p)
  A := EndMin.coord 2
  B := o.lowB
  U := EndMin.coord 0
  V := EndMin.coord 1
  E := EndMin.coord 2 + o.lowB - EndMin.coord 3
  spot := by
    linarith only [mul_div_cancel₀ (o.p*o.tau-1) hp.ne']
  ker x := by
    have h₁ : (o.r-1+o.p) * o.lowB x =
        (o.p-o.r) * EndMin.coord 2 x + o.r * EndMin.coord 3 x -
        o.u * EndMin.coord 0 x - o.v * EndMin.coord 1 x := by
      simp only [lowB, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
        smul_eq_mul, ← mul_assoc (o.r-1+o.p) (o.r-1+o.p)⁻¹, mul_inv_cancel₀ hp.ne', one_mul]
    rw [LinearMap.sub_apply, LinearMap.add_apply]
    linarith only [h₁]

theorem small (h : Balance w D s) (ht : (1-o.r)*o.tau < 1) (hp : 0 < o.r-1+o.p) :
    False := by
  let P := o.low hp
  have ha : P.a = o.tau := rfl
  have hb : P.b < o.tau := by
    change (o.p*o.tau-1)/(o.r-1+o.p) < o.tau
    exact (div_lt_iff₀ hp).mpr (by linarith only [ht])
  have he : P.e = P.b := rfl
  have hz : P.a + P.b - P.e = o.tau := by rw [he, ha, add_sub_cancel_right]
  have hr : P.R 0 = o.tau := by rw [P.r0, ha, he, max_eq_left hb.le, max_eq_left hb.le]
  have hs : P.S 0 = o.tau := by rw [P.s0, hr, hz, max_self]
  have jr : Jet P.R 0 (fun y => P.A y) := by
    have j := (aff_jet P.a P.A).max_left (aff_jet P.b P.B)
      (by rw [map_zero, map_zero, add_zero, add_zero, ha]; exact hb)
    exact j.max_left (aff_jet P.e P.E) (by
      rw [map_zero, map_zero, map_zero, add_zero, add_zero, add_zero, ha, he,
        max_eq_left hb.le]
      exact hb)
  have js : Jet P.S 0 EndMin.B := by
    have j : Jet P.S 0 (fun y => max (P.A y) (P.Z y)) :=
      jr.max_eq (aff_jet (P.a+P.b-P.e) P.Z) (by rw [map_zero, add_zero, hz, hr])
    have hz' : P.Z = EndMin.coord 3 :=
      sub_sub_cancel (EndMin.coord 2 + o.lowB) (EndMin.coord 3)
    rw [hz'] at j
    exact j
  rcases lt_trichotomy o.tau 0 with hn | hn | hn
  · have jm : Jet P.M 0 P.Q := P.jQ.max_left jr (by rw [P.q0, hr]; exact hn)
    exact (P.obstruction_peak h hr hs jm js rfl).not_sub_peak (shPair P.U P.V)
  · have jm := P.jQ.max_eq jr (by rw [P.q0, hr, hn])
    obtain ⟨U, V, hu, hv, hvv⟩ := P.obstruction_peak h hr hs jm js rfl
    exact endMin (L := EndMin.coord 2) (fun x => fullPeak_ge x 2) hu hv hvv
  · have jm := P.jQ.max_right jr (by rw [P.q0, hr]; exact hn)
    exact (P.obstruction_peak h hr hs jm js rfl).not_sub_peak (.lin P.A)

end MaxFive.EndPoint.Two
end
end

