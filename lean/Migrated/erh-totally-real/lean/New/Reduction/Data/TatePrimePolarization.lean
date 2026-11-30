import New.Reduction.Data.TateRayTransfer
import New.Reduction.Data.TateCyclotomicUnit

/-! # The ray class of the physical cyclotomic multiplier

At a prime p realizing the cyclotomic character modulo N, cancel the single
global scalar p against the product of all local prime factors over p.
This gives the inverse sign required by the arithmetic ray projection. -/

noncomputable section
open NumberField Finset QuotientGroup
open scoped Classical
namespace New.CMType
variable (E : Type) [Field E] [CMType E]

/-- Base change of the physical cyclotomic unit to the finite ideles of the CM field. -/
def tateCyclotomicIdele (σ : ℂ ≃+* ℂ) : (𝔸f E)ˣ :=
  ((ERH.IntrinsicWeil.cyclotomicUnit σ).map (Ô ℚ).subtype.toMonoidHom).map (finAdeleIncl ℚ E).toMonoidHom

private theorem integral_cyclotomic (σ : ℂ ≃+* ℂ) :
    tateCyclotomicIdele E σ ∈ idelesUnitOff (K := E) ∅ := by
  rw [idelesUnitOff_empty]
  exact ⟨(adeleMap_mem_Ô (algebraMap ℚ E)).mpr (ERH.IntrinsicWeil.cyclotomicUnit σ).val.prop,
    (adeleMap_mem_Ô (algebraMap ℚ E)).mpr (ERH.IntrinsicWeil.cyclotomicUnit σ)⁻¹.val.prop⟩

private theorem primeIdeles_at (p : ℕ) (w : FinPlace E) :
    ideleAt w (tatePrimeIdeles E p) = if w ∈ finPlacesAbove E p then uniformizer w else 1 := by
  rw [tatePrimeIdeles, map_prod]
  by_cases hw : w ∈ finPlacesAbove E p
  · rw [ite_eq_left hw, prod_eq_single w, ideleAt_locIdele]
    · exact fun v _ hv ↦ ideleAt_locIdele_of_ne (Ne.symm hv) _
    · exact fun hn ↦ (hn hw).elim
  · rw [ite_eq_right hw]
    apply prod_eq_one
    intro v hv
    exact ideleAt_locIdele_of_ne (show w ≠ v from fun h ↦ hw (h.symm ▸ hv)) _

private theorem local_p {p : ℕ} [hp : Fact p.Prime] {w : FinPlace E}
    (hw : w ∈ finPlacesAbove E p) (hu : w.asIdeal.ramificationIdx ℤ = 1) :
    Valued.v (p : LocField w) = WithZero.exp (-1 : ℤ) := by
  rw [← map_natCast (algebraMap E (LocField w))]
  have he : (p : E) = ((p : 𝓞 E) : E) := by simp
  rw [he]
  rw [v_algebraMap_eq_intValuation, w.intValuation_eq_exp_neg_multiplicity (Nat.cast_ne_zero.mpr hp.out.ne_zero),
    ← ramificationIdx_eq_multiplicity_natCast ((mem_finPlacesAbove_iff hp.out).mp hw), hu]
  rfl

theorem primeIdeles_ray_eq_cyclotomic_inv (σ : ℂ ≃+* ℂ) (N : ℕ) [NeZero N]
    {p : ℕ} [hp : Fact p.Prime] (hpN : ¬ p ∣ N)
    (hu : ∀ w ∈ finPlacesAbove E p, w.asIdeal.ramificationIdx ℤ = 1)
    (hd : (cyclotomicCharMod Ω N (tateRestrict σ)).val = p) :
    (QuotientGroup.mk (tatePrimeIdeles E p) : finiteRayClass E N) = QuotientGroup.mk (tateCyclotomicIdele E σ)⁻¹ := by
  let c := tateCyclotomicIdele E σ
  let I := tatePrimeIdeles E p
  let a : Eˣ := Units.mk0 (p : E) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hc (w : FinPlace E) : Valued.v (c.val w) = 1 := mem_idelesUnitOff.mp
    (integral_cyclotomic E σ) w (Set.notMem_empty w)
  obtain ⟨z,hz,hκ⟩ := cyclotomicUnit_sub_mem σ N p hd
  have hdiff (w : FinPlace E) : Valued.v (c.val w - p) ≤ Valued.v (N : LocField w) := by
    let zE := finAdeleIncl ℚ E z
    have hzE : zE ∈ Ô E := (adeleMap_mem_Ô (algebraMap ℚ E)).mpr hz
    have ht := congrArg ((evalAt w).comp (finAdeleIncl ℚ E)) hκ
    change (evalAt w) (finAdeleIncl ℚ E _) = (evalAt w) (finAdeleIncl ℚ E _) at ht
    simp only [map_sub, map_mul, map_natCast] at ht
    change Valued.v (c.val w - (p : LocField w)) ≤ _
    rw [show c.val w - (p : LocField w) = N * zE w from ht, map_mul]
    exact mul_le_of_le_one_right' ((mem_Ô.mp hzE) w)
  have huId : I * c / principalIdele a ∈ finiteRayUnits E N := by
    intro w
    have he : (I * c / principalIdele a).val w = (ideleAt w I).val * c.val w / (p : LocField w) := by
      change ((ideleAt w) (I * c / principalIdele a)).val = _
      rw [map_div, map_mul, Units.val_div_eq_div_val, Units.val_mul, val_ideleAt_principalIdele]
      change _ / algebraMap E (LocField w) (p : E) = _
      rw [map_natCast]
      rfl
    rw [he]
    by_cases hw : w ∈ finPlacesAbove E p
    · rw [primeIdeles_at, ite_eq_left hw]
      have hwN : Valued.v (N : LocField w) = 1  := tate_local_unit E
        (w.isPrime.notMem_of_isCoprime_of_mem (hp.out.coprime_iff_not_dvd.mpr hpN).cast
          ((mem_finPlacesAbove_iff hp.out).mp hw))
      have hv : Valued.v ((uniformizer w).val * c.val w / (p : LocField w)) = 1 := by
        rw [map_div₀, map_mul, hc, mul_one, local_p E hw (hu w hw), v_uniformizer, div_self (by simp)]
      exact ⟨hv, hwN ▸ (Valued.v.map_sub _ _).trans (by simp [hv])⟩
    · rw [primeIdeles_at, ite_eq_right hw, Units.val_one, one_mul]
      have hvp : Valued.v (p : LocField w) = 1  := tate_local_unit E
        (fun h ↦ hw ((mem_finPlacesAbove_iff hp.out).mpr h))
      have hp0 : (p : LocField w) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      refine ⟨by rw [map_div₀, hc, hvp, div_one], ?_⟩
      rw [div_sub_one hp0, map_div₀, hvp, div_one]
      exact hdiff w
  have he : (QuotientGroup.mk (I*c) : finiteRayClass E N) = QuotientGroup.mk (principalIdele a) :=
    QuotientGroup.eq_iff_div_mem.mpr ((le_sup_right : finiteRayUnits E N ≤ principalIdele.range ⊔ _) huId)
  have hprincipal : (QuotientGroup.mk (principalIdele a) : finiteRayClass E N) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ((le_sup_left : principalIdele.range ≤ _ ⊔ finiteRayUnits E N) (show principalIdele a ∈ principalIdele.range from ⟨_,rfl⟩))
  rw [QuotientGroup.mk_inv, eq_inv_iff_mul_eq_one, ← QuotientGroup.mk_mul]
  exact he.trans hprincipal

end New.CMType
