import Conjectures.ArxivProblems.HoweRigidTwo.Coset

/-! An odd number of old factors and an odd exponent retain all of the
small prescribed residues, even after taking the inverse. -/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.SievePaid
open NeighbourFullNeighbours SieveLift

variable {d i : ℕ}

theorem residue_small (h : Residues i) : i ≡ 20021 [MOD small] := by
  unfold small
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide :
    Nat.Coprime (8*3*5*7*11) 13)).mp
  refine ⟨?_,h.2.2.2.2.2⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide :
    Nat.Coprime (8*3*5*7) 11)).mp
  refine ⟨?_,h.2.2.2.2.1⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (8*3*5) 7)).mp
  refine ⟨?_,h.2.2.2.1⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (8*3) 5)).mp
  refine ⟨?_,h.2.2.1⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 3)).mp ⟨h.1,h.2.1⟩

private theorem fixed : (20021 : ZMod small)^2 = 1 := by
  have hh : (20021:ℕ)^2 ≡ 1 [MOD small] := by decide
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh

private theorem odd_power {n : ℕ} (h : Odd n) : (20021 : ZMod small)^n = 20021 := by
  obtain ⟨m,hm⟩ := h
  rw [hm,pow_succ,pow_mul,fixed,one_pow,one_mul]

theorem lift [NeZero d] (hd : small ∣ d) (u : ℕ → (ZMod d)ˣ) (x : (ZMod d)ˣ)
    {J : Finset ℕ} (hu : ∀ i ∈ J, (u i : ZMod d) = i)
    (hr : ∀ i ∈ J, Residues i) (ho : Odd J.card) (hx : (∏ i ∈ J, u i) = x)
    {n : ℕ} (hn : Odd n) :
    ∃ b : ℕ, b.Coprime d ∧ Residues b ∧ safe d b ∧
      (b : ZMod d) * (↑(x ^ n) : ZMod d) = 1 := by
  let f := ZMod.castHom hd (ZMod small)
  have hfx : f (x : ZMod d) = 20021 := by
    let g := f.toMonoidHom.comp (Units.coeHom (ZMod d))
    change g x = _
    rw [← hx,map_prod]
    calc
      _ = ∏ _i ∈ J, (20021:ZMod small) := by
        refine prod_congr rfl fun i hi => ?_
        change f (u i : ZMod d) = _
        rw [hu _ hi,map_natCast]
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (residue_small (hr _ hi))
      _ = _ := by rw [prod_const,odd_power ho]
  let v := (x ^ n)⁻¹
  let a := (v : ZMod d).val
  have hv : (a : ZMod d) = (v : ZMod d) := ZMod.natCast_zmod_val _
  have ha : (a : ZMod d) * (↑(x ^ n) : ZMod d) = 1 := by
    rw [hv,← Units.val_mul,show v * x^n = 1 from inv_mul_cancel _,Units.val_one]
  have hs : a ≡ 20021 [MOD small] := by
    have hh := congrArg f ha
    rw [map_mul,map_natCast,Units.val_pow_eq_pow_val,map_pow,hfx,odd_power hn,map_one] at hh
    have he : (a : ZMod small) = 20021 := by
      calc
        _ = a * ((20021 : ZMod small)^2) := by rw [fixed,mul_one]
        _ = _ := by rw [sq,← mul_assoc,hh,one_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using he
  have hres := residues (show Residues 20021 from ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) hs
  obtain ⟨b,hb,hc⟩ := exists_safe (NeZero.pos d) ((by decide : 8 ∣ small).trans hd) hres.1
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb
  refine ⟨b,?_,residues hres (hb.of_dvd hd),hc,by rw [h,ha]⟩
  exact (ZMod.isUnit_iff_coprime b d).mp (by rw [h,hv]; exact v.isUnit)

end RigidTwo.SievePaid
