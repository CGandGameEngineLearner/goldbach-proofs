import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.IntegralDiag
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.Smooth

namespace M25

open PadicInt

section
variable {R : Type*} [CommRing R]

def gold (x : R) : R := x^2-x-1

def quartA (x : R) : R := x^4+3*x^3+4*x^2+2*x+1

def quartB (x : R) : R := x^4-2*x^3+4*x^2-3*x+1

theorem factor_delta (k : R) :
    (k^5)^2-11*k^5-1 = gold k * quartA k * quartB k := by
  unfold gold quartA quartB
  ring

theorem coprime_GA (k : R) : (5-3*k)*quartA k + (3*k^3+7*k^2+7*k)*gold k = 5 := by
  unfold gold quartA
  ring

theorem coprime_GB (k : R) : quartB k + (-k^2+k-4)*gold k = 5 := by
  unfold gold quartB
  ring

theorem coprime_AB (k : R) :
    (-7*k^3+13*k^2-24*k+14)*quartA k + (7*k^3+22*k^2+29*k+11)*quartB k = 5^2 := by
  unfold quartA quartB
  ring

end

section
variable {R : Type*} [Field R] {c x y u v r s m n l k : R}

theorem residue_node (h5 : (5:R) ≠ 0) (hd : c^2-11*c-1 = 0) (hg : gold k ≠ 0)
    (h : Diagram c x y u v r s m n l) (hk : RootEq c x y u v r m n k)
    (hp : phi c x = 0) : 5*x+3*c+1 = 0 := by
  have hc : c ≠ 0 := by intro he; rw [he] at hd; norm_num at hd
  have hx : x ≠ 0 := by
    intro he
    rw [he,phi_at_zero] at hp
    exact pow_ne_zero _ hc hp
  have hx' : x ≠ c := by
    intro he
    rw [he,phi_at_c] at hp
    exact pow_ne_zero _ hc hp
  let t := (c-3)/5
  have hct : c = 5*t+3 := by rw [show 5*t = c-3 from mul_div_cancel₀ _ h5]; ring
  have ht : t^2-t-1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h5)
    rw [hct] at hd
    linear_combination hd
  by_contra hn
  have hz : x + (3*t+2) ≠ 0 := by
    intro h0
    apply hn
    rw [hct]
    linear_combination 5*h0
  have hkt := smooth_specialization ht hct hc hx hx' hz h hk
  rw [hkt] at hg
  exact hg ht

end

section
variable {p : ℕ} [Fact p.Prime]

theorem delta_divides (t : Trace) {k : ℚ} (hc : t.c = k^5)
    (hk : RootEq t.c t.x t.y t.u t.v t.r t.m t.n k)
    {K : ℤ_[p]} (hK : emb p K = (Rat.castHom ℚ_[p]) k)
    (h5 : (5:ZMod p) ≠ 0) (hg : toZMod (gold K) ≠ 0)
    (hD : toZMod ((K^5)^2-11*K^5-1) = 0) :
    5 ∣ ((K^5)^2-11*K^5-1).valuation := by
  let f := Rat.castHom ℚ_[p]
  have hC : emb p (K^5) = f t.c := by rw [hc,map_pow,map_pow,hK]
  have hn : (K^5)^2-11*K^5-1 ≠ 0 := by
    intro he
    have h := congrArg (emb p) he
    rw [map_sub,map_sub,map_pow,map_mul,hC,map_zero] at h
    apply t.hd
    apply f.injective
    simpa only [map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero] using h
  rw [map_sub,map_sub,map_pow,map_mul,map_ofNat,map_one] at hD
  have hz : toZMod (K^5) ≠ 0 := by intro he; rw [he] at hD; norm_num at hD
  have hd := t.good.map f
  have hr := hk.map f
  have hf := congrArg f (phi_zero t)
  rw [map_phi, map_zero] at hf
  rw [← hC] at hd hr hf
  change emb p K = f k at hK
  rw [← hK] at hr
  obtain ⟨X,Y,U,V,R,S,M,N,L,h1,h2,h3⟩ := integral_diagram hz hf hd hr
  apply node_divides (K^5) X h5 h3 hn hD
  have h4 := congrArg toZMod h3
  rw [map_phi,map_zero] at h4
  rw [gold,map_sub,map_sub,map_pow,map_one] at hg
  rw [map_add,map_add,map_mul,map_mul,map_ofNat,map_ofNat,map_one]
  exact residue_node h5 hD hg (h1.map toZMod) (h2.map toZMod) h4

theorem val_of_residue {x : ℤ_[p]} (h : toZMod x ≠ 0) : x.valuation = 0 := by
  have hx : x ≠ 0 := (residue_unit h).ne_zero
  have hn : ¬ 1 ≤ x.valuation := by
    rw [← mem_span_pow_iff_le_valuation x hx, Ideal.mem_span_singleton, pow_one,
      ← residue_dvd]
    exact h
  omega

theorem val_times {x y : ℤ_[p]} (h : toZMod x ≠ 0) :
    (x*y).valuation = y.valuation := by
  by_cases hy : y = 0
  · rw [hy,mul_zero]
  rw [valuation_mul (residue_unit h).ne_zero hy, val_of_residue h, zero_add]

theorem local_factors (t : Trace) {k : ℚ} (hc : t.c = k^5)
    (hk : RootEq t.c t.x t.y t.u t.v t.r t.m t.n k)
    {K : ℤ_[p]} (hK : emb p K = (Rat.castHom ℚ_[p]) k)
    (h5 : (5:ZMod p) ≠ 0) :
    5 ∣ (quartA K).valuation ∧ 5 ∣ (quartB K).valuation := by
  have sep : toZMod (quartA K) = 0 → toZMod (quartB K) ≠ 0 := by
    intro ha hb
    have he := congrArg toZMod (coprime_AB K)
    rw [map_add,map_mul,map_mul,ha,hb,mul_zero,mul_zero,zero_add,map_pow,map_ofNat] at he
    exact pow_ne_zero 2 h5 he.symm
  constructor
  · by_cases ha : toZMod (quartA K) = 0
    · have hg : toZMod (gold K) ≠ 0 := by
        intro hz
        have he := congrArg toZMod (coprime_GA K)
        rw [map_add,map_mul,map_mul,ha,hz,mul_zero,mul_zero,zero_add,map_ofNat] at he
        exact h5 he.symm
      have hd := delta_divides t hc hk hK h5 hg (by
        rw [factor_delta,map_mul,map_mul,ha,mul_zero,zero_mul])
      rw [factor_delta,mul_comm _ (quartB K), val_times (sep ha), val_times hg] at hd
      exact hd
    · rw [val_of_residue ha]
      exact dvd_zero _
  · by_cases hb : toZMod (quartB K) = 0
    · have hg : toZMod (gold K) ≠ 0 := by
        intro hz
        have he := congrArg toZMod (coprime_GB K)
        rw [map_add,map_mul,hb,hz,mul_zero,zero_add,map_ofNat] at he
        exact h5 he.symm
      have hd := delta_divides t hc hk hK h5 hg (by rw [factor_delta,map_mul,hb,mul_zero])
      have ha : toZMod (quartA K) ≠ 0 := fun hh => sep hh hb
      rw [factor_delta,mul_assoc,val_times hg,val_times ha] at hd
      exact hd
    · rw [val_of_residue hb]
      exact dvd_zero _

end
end M25
