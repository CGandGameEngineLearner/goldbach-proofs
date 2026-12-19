import Conjectures.Goldbach.PoleLong.PrimePower

/-! A mod-four formula for the actual coefficients in the task. -/
noncomputable section
namespace HeckeShadow.Jacobi
open PowerSeries MetaMathlibExt

theorem fourth_mod_two (f : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (f^4) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (expand 4 (by decide) f) := by
  let φ := Int.castRingHom (ZMod 2)
  have hs (g : (ZMod 2)⟦X⟧) : expand 2 (by decide) g = g^2 := by
    simpa only [ZMod.card] using FiniteField.PowerSeries.expand_card g
  rw [map_pow, map_expand]
  change (PowerSeries.map φ f)^(2*2) =
    expand (2*2) (by decide) (PowerSeries.map φ f)
  rw [expand_mul 2 (by decide) 2 (by decide),hs,hs,pow_mul]

theorem lift_two (f : ℤ⟦X⟧) :
    ∃ g : ℤ⟦X⟧, f^4 = expand 4 (by decide) f + C 2 * g := by
  let u := f^4 - expand 4 (by decide) f
  have hz : PowerSeries.map (Int.castRingHom (ZMod 2)) u = 0 := by
    unfold u
    rw [map_sub,fourth_mod_two,sub_self]
  have hd (i : ℕ) : (2:ℤ) ∣ coeff i u := by
    have h := congrArg (coeff i) hz
    rw [coeff_map,map_zero,Int.coe_castRingHom] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  choose c hc using hd
  refine ⟨PowerSeries.mk c,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  change u = _
  ext i
  rw [coeff_C_mul,coeff_mk,hc]

theorem eighth_mod_four (f : ℤ⟦X⟧) (n : ℕ) :
    coeff (4*n) (f^8) ≡ coeff n (f^2) [ZMOD 4] := by
  obtain ⟨g,hg⟩ := lift_two f
  let v := expand 4 (by decide) f
  have he : f^8 = expand 4 (by decide) (f^2) + C 4 * (v*g + g^2) := by
    rw [show 8 = 4*2 by decide,pow_mul,hg,map_pow]
    unfold v
    norm_num
    ring
  rw [he,map_add,coeff_C_mul,coeff_expand_mul]
  exact Int.modEq_iff_dvd.mpr ⟨-(coeff (4*n) (v*g + g^2)), by ring⟩

theorem tau_mod_four (n : ℕ) :
    coeffTau (4*n+1) ≡ coeff n (jacobiCubeSeries^2) [ZMOD 4] := by
  unfold coeffTau
  rw [GoldbachShortDisplacements.frozenPentagonal,show 24=3*8 by decide,
    pow_mul,pentagonalSeries_pow_three]
  exact eighth_mod_four _ _

def tri (r : ℕ) := (r+1).choose 2

theorem twice_tri (r : ℕ) : 2*tri r = r*(r+1) := two_mul_choose_two_succ r

theorem odd_sign (r : ℕ) : coeff (tri r) jacobiCubeSeries ≡ 1 [ZMOD 4] := by
  rw [tri,coeff_jacobiCubeSeries_triangle]
  rcases Nat.even_or_odd r with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [← two_mul,pow_mul]
    norm_num
    exact ⟨(t:ℤ),by ring⟩
  · rw [pow_succ,pow_mul]
    norm_num
    exact Int.modEq_iff_dvd.mpr ⟨(t:ℤ)+1,by ring⟩

end HeckeShadow.Jacobi
