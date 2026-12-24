import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.NodeCriterion
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.QuinticForm

namespace M25

open PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

private theorem val_int (a : ℤ) : (a : ℤ_[p]).valuation = padicValInt p a := by
  have h := Padic.valuation_intCast (p := p) a
  rw [← coe_intCast, valuation_coe] at h
  exact_mod_cast h

private theorem denom_zero {a b : ℤ} (hab : IsCoprime a b) (hb : toZMod (b : ℤ_[p]) = 0) :
    5 ∣ padicValInt p (form (a+b) b) ∧ 5 ∣ padicValInt p (form a (a-b)) := by
  have ha : toZMod (a : ℤ_[p]) ≠ 0 := by
    intro h
    obtain ⟨m,n,he⟩ := hab
    have h1 := congrArg (toZMod.comp (Int.castRingHom ℤ_[p])) he
    simp only [map_add,map_mul,map_one,RingHom.comp_apply,Int.coe_castRingHom,
      hb,h,mul_zero,zero_add] at h1
    exact zero_ne_one h1
  have h1 : toZMod (form (a+b) b : ℤ_[p]) ≠ 0 := by
    unfold form
    push_cast
    simpa [hb] using pow_ne_zero 4 ha
  have h2 : toZMod (form a (a-b) : ℤ_[p]) ≠ 0 := by
    unfold form
    push_cast
    convert pow_ne_zero 4 ha using 1
    simp only [map_add,map_sub,map_mul,map_pow,hb,sub_zero]
    ring
  rw [← val_int, ← val_int, val_of_residue h1, val_of_residue h2]
  exact ⟨dvd_zero _,dvd_zero _⟩

private theorem homogeneous (t : Trace) {k : ℚ} (hc : t.c = k^5)
    (hk : RootEq t.c t.x t.y t.u t.v t.r t.m t.n k)
    {a b : ℤ} (hab : IsCoprime a b) (he : k*b=a) (hp5 : p ≠ 5) :
    5 ∣ padicValInt p (form (a+b) b) ∧ 5 ∣ padicValInt p (form a (a-b)) := by
  have h5 : (5:ZMod p) ≠ 0 := by
    have hq : ¬p ∣ 5 := mt (Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 5)).mp hp5
    simpa using mt (ZMod.natCast_eq_zero_iff 5 p).mp hq
  by_cases hb : toZMod (b : ℤ_[p]) = 0
  · exact denom_zero hab hb
  obtain ⟨K,hK⟩ := (residue_unit hb).dvd (a := (a : ℤ_[p]))
  have hv : emb p K = (Rat.castHom ℚ_[p]) k := by
    apply mul_left_cancel₀ ((residue_unit hb).map (emb p)).ne_zero
    rw [← map_mul,← hK,map_intCast,map_intCast]
    have h := congrArg (Rat.castHom ℚ_[p]) he
    rw [map_mul,map_intCast,map_intCast,mul_comm] at h
    exact h.symm
  have h4 : toZMod ((b : ℤ_[p])^4) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hb
  have ha : (form (a+b) b : ℤ_[p]) = (b : ℤ_[p])^4*quartA K := by
    unfold form quartA
    push_cast
    rw [hK]
    ring
  have hd : (form a (a-b) : ℤ_[p]) = (b : ℤ_[p])^4*quartB K := by
    unfold form quartB
    push_cast
    rw [hK]
    ring
  rw [← val_int,← val_int,ha,hd,val_times h4,val_times h4]
  exact local_factors t hc hk hv h5

theorem factors (b c : ℚ) :
    let W : WeierstrassCurve ℚ := ⟨1-c,-b,-b,0,0⟩
    b ≠ 0 → W.Δ ≠ 0 →
    let step : ℚ × ℚ → ℚ × ℚ := fun p =>
      let m := p.2 / p.1
      let x := m^2 + (1-c)*m + b - p.1
      (x,b-(m+1-c)*x)
    let X : ℕ → ℚ := fun i => ((step^[i]) (b,b*c)).1
    ((∀ i : ℕ, i ≤ 10 → X i ≠ 0) ∧ X 10 = X (10+1)) →
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ IsCoprime a b ∧
      ∀ (p : ℕ) [_hp : Fact p.Prime], p ≠ 5 →
        5 ∣ padicValInt p (form (a+b) b) ∧ 5 ∣ padicValInt p (form a (a-b)) := by
  intro W hb hΔ step X he
  obtain ⟨t⟩ := extract (reduction b c hb hΔ he)
  obtain ⟨k,hk0,hc,hk⟩ := root_exists t
  have hcop : IsCoprime k.num (k.den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact k.reduced
  refine ⟨k.num,k.den,Rat.num_ne_zero.mpr hk0,by exact_mod_cast k.den_pos.ne',hcop,?_⟩
  intro p hp hp5
  exact homogeneous t hc hk hcop (by simp) hp5

end M25
