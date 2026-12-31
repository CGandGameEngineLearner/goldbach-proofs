import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.EarlyRanks
import Conjectures.ArxivProblems.PaleyCliqueGap.Caps

/-! A component of bidegree (1,1) gives a fractional linear agreement. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate Finset PaleyRows

variable {K ι : Type*} [Field K]

lemma linear_eval {P : K[X]} (h : P.natDegree ≤ 1) (x : K) :
    P.eval x = P.coeff 1*x + P.coeff 0 := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h)]
  simp [Finset.sum_range_succ,add_comm]

theorem line_mobius {x : ι → K} {F : K[X][Y]} {q : ℕ} {s : Finset ι}
    (hF : Irreducible F) (h1 : xdeg F = 1) (h2 : F.natDegree = 1)
    (hy : Function.Injective (fun i ↦ x i^q)) (hs : 1 < s.card)
    (hm : ∀ i ∈ s, F.evalEval (x i) (x i^q) = 0) :
    HasMobius (fun i : s ↦ x i.val) q := by
  have hx : xdeg (swap F) = 1 := by rw [xdeg,swap_swap_apply,h2]
  obtain ⟨A,B,he,_,hc,hA,hB⟩ := graph_equation (Irreducible.map swap hF) hx h1.le
  rw [swap_swap_apply] at he
  have ht (i : s) : A.eval (x i.val) = x i.val^q * B.eval (x i.val) := by
    have h := hm i.val i.property
    rw [he, evalEval_sub, evalEval_mul, evalEval_X, evalEval_C, evalEval_C, sub_eq_zero,
      mul_comm] at h
    exact h.symm
  refine mobius_of_linear (hy.comp Subtype.val_injective) (by rwa [Fintype.card_coe])
    (A.coeff 1) (A.coeff 0) (B.coeff 1) (B.coeff 0) ?_ ?_
  · intro i
    rw [← linear_eval hB]
    intro hz
    obtain ⟨G,H,hGH⟩ := hc
    have h := congrArg (eval (x i.val)) hGH
    simp [ht i,hz] at h
  · intro i
    rw [← linear_eval hA, ← linear_eval hB, ht]

end PaleyMixed

/-! Numeric bounds for separable factors and the final component count. -/

namespace PaleyShift

variable {p q t Q c H H₀ N u v : ℕ}

structure Scale (p t Q : ℕ) : Prop where
  square : 2*Q + 102*t*t < 3*p*Q
  root : (4+3*t)*Q + 3*t*(20*p+44) < 6*p*Q
  kernel : 24*t + 4*p*p ≤ p*Q+4

lemma scale_large (hp : 11 ≤ p) (ht : 2*t = p+1) (hQ : p*p ≤ Q) : Scale p t Q := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hQ
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show 6 ≤ t by omega)
  have hp' : p = 11+2*w := by omega
  rw [hp',hw]
  constructor <;> nlinarith [Nat.zero_le (w*w*w),Nat.zero_le (w*w),Nat.zero_le (w*z)]

lemma scale_of_power (hp : 3 ≤ p) (hprime : p.Prime) (ht : 2*t = p+1)
    {e : ℕ} (he : 3 ≤ e) (hq : 81 ≤ p^e)
    (h81 : p^e ≠ 81) (h125 : p^e ≠ 125) (h343 : p^e ≠ 343) :
    Scale p t (p^(e-1)) := by
  by_cases hlo : 11 ≤ p
  · apply scale_large hlo ht
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  push Not at hlo
  have hcases : p=3 ∨ p=5 ∨ p=7 := by
    interval_cases p <;> first | omega | norm_num at hprime
  rcases hcases with rfl | rfl | rfl
  · have hm : 5 ≤ e := by
      by_contra! hh
      interval_cases e
      · norm_num at hq
      · exact h81 rfl
    have h : 81 ≤ 3^(e-1) :=
      Nat.pow_le_pow_right (show 0 < 3 by decide) (show 4 ≤ e-1 by omega)
    rw [show t=2 by omega]
    constructor <;> omega
  · have hm : 4 ≤ e := by
      by_contra! hh
      rw [show e=3 by omega] at h125
      contradiction
    have h : 125 ≤ 5^(e-1) :=
      Nat.pow_le_pow_right (show 0 < 5 by decide) (show 3 ≤ e-1 by omega)
    rw [show t=3 by omega]
    constructor <;> omega
  · have hm : 4 ≤ e := by
      by_contra! hh
      rw [show e=3 by omega] at h343
      contradiction
    have h : 343 ≤ 7^(e-1) :=
      Nat.pow_le_pow_right (show 0 < 7 by decide) (show 3 ≤ e-1 by omega)
    rw [show t=4 by omega]
    constructor <;> omega

def cutoff (p t Q : ℕ) : ℕ :=
  max ((Q+1)/2) (max (17*t) (2*Nat.sqrt (p*Q)+2*t+10))

lemma root_cost (p Q : ℕ) : 8*Nat.sqrt (p*Q) ≤ Q+16*p := by
  have h : Nat.sqrt (p*Q)^2 ≤ p*Q := Nat.sqrt_le' _
  have hs : Nat.sqrt (p*Q) * Nat.sqrt (p*Q) + (4*p)*(4*p) ≥
      2*Nat.sqrt (p*Q)*(4*p) := by
    rcases le_total (Nat.sqrt (p*Q)) (4*p) with h|h
    · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h
      rw [hv]
      nlinarith
    · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h
      rw [hv]
      nlinarith
  by_cases hp : p = 0
  · simp [hp]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hp)
  nlinarith

lemma Scale.cost (S : Scale p t Q) (hp : 3 ≤ p) (ht : 2*t=p+1) (hQ : p*p ≤ Q)
    (hN : p*Q < 2*N) (hH : 3*H₀ ≤ Q) : H₀ + cutoff p t Q*t < N := by
  have hmul : 2*Q + 6*t*cutoff p t Q < 3*p*Q := by
    unfold cutoff
    rcases max_choice ((Q+1)/2) (max (17*t) (2*Nat.sqrt (p*Q)+2*t+10)) with h|h
    · rw [h]
      have hl : 2*((Q+1)/2) ≤ Q+1 := by omega
      have h₁ : 3*t ≤ 2*p := by omega
      have h₂ : 2*p < Q := by nlinarith
      nlinarith only [Nat.mul_le_mul_left (3*t) hl,
        Nat.mul_le_mul_right (Q+1) h₁,Nat.mul_le_mul_right Q hp,h₂]
    · rw [h]
      rcases max_choice (17*t) (2*Nat.sqrt (p*Q)+2*t+10) with h'|h'
      · rw [h']
        nlinarith only [S.square]
      · rw [h']
        have hr : 4*(2*Nat.sqrt (p*Q)+2*t+10) ≤ Q+20*p+44 := by
          have := root_cost p Q
          omega
        nlinarith only [S.root,Nat.mul_le_mul_left (3*t) hr]
  nlinarith only [hmul,hH,hN]

lemma kernel_size (hp : 3 ≤ p) (ht : 2*t = p+1)
    (hS : 24*t + 4*p*p ≤ p*Q+4) (hN : p*Q < 2*N) :
    t*t + p*p + t < N ∧ 4 * (3*t + p*(t-1)+(t-1)) ≤ N := by
  have h : t ≤ p := by omega
  constructor
  · nlinarith [Nat.mul_le_mul h h]
  · have h1 : t-1+1=t := by omega
    nlinarith only [h1,congrArg (p * ·) ht,congrArg (p * ·) h1,hS,hN]

lemma kernel_ratio (hH : p*H < 2*N)
    (hN : 4*(3*t + p*(t-1)+(t-1)) ≤ N) (hv : 0<v) (hv' : v ≤ t)
    (h : u*N ≤ N+p*H*v+(3*v+p*(t-1)+(t-1))*u) : u ≤ 4*v := by
  by_contra! hu
  have hn : 0 < N := by omega
  have hs : 4*(3*v + p*(t-1)+(t-1)) ≤ N := by omega
  nlinarith only [h,Nat.mul_le_mul_right u hs, Nat.mul_lt_mul_of_pos_right hu hn,
    Nat.mul_lt_mul_of_pos_right hH hv, Nat.mul_le_mul_left N hv]

end PaleyShift

/-! Choosing the coefficient paid for each degree in the second variable. -/

namespace PaleyShift

open PaleyNeighbors

variable {p e t Q N H₀ H u v k c D : ℕ}

def CurveSizes (p e t c u v : ℕ) : Prop :=
  (u ≤ 4*v ∧ 17*t ≤ c ∧ 2*Nat.sqrt (p^e)+2*t+10 ≤ c) ∨
  (u ≤ 3*v ∧ v ≤ 4 ∧ c = 40 ∧ p^e = 343) ∨
  (u^2+v^2 ≤ u+c*v ∧ (u = v → v < 2))

structure Charge (p e t N H₀ c : ℕ) : Prop where
  pos : 1 ≤ c
  total : H₀ + c*t < N
  line : ∀ m, Cap (p^e) m → m ≤ c+1
  low : (p^(e-1)+1)/2 ≤ c
  mixed : t*t+p*p+t < N
  kernel : ∀ u v k H : ℕ, k ≤ 1 → 0 < v → v ≤ t-k →
    H ≤ H₀ + (bound p (e-1)+1)*k → H < p^(e-1) →
    u*N ≤ N+p*H*v+(3*v+p*(t-1)+(t-1))*u → CurveSizes p e t c u v

lemma small_81 (hN : 43 ≤ N) (hH : H₀ ≤ 1) : Charge 3 4 2 N H₀ 19 := by
  refine ⟨by decide,by omega,fun _ h => h.at81 rfl,by decide,by omega,?_⟩
  intro u v k H hk hv hv' hH' _ h
  right
  right
  norm_num [bound,budget] at hH' h
  have hc : (u-1)*43 ≤ 3*H*v+(3*v+3+1)*u := by
    apply (Nat.mul_le_mul_left _ hN).trans
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have : v ≤ 2 := by omega
  interval_cases v
  · have : u ≤ 4 := by omega
    constructor
    · nlinarith
    · omega
  · have : u ≤ 1 := by omega
    constructor
    · nlinarith
    · omega

lemma small_343 (hN : 175 ≤ N) (hH : H₀ ≤ 14) : Charge 7 3 4 N H₀ 40 := by
  refine ⟨by decide,by omega,fun _ h => h.at343 rfl,by decide,by omega,?_⟩
  intro u v k H hk hv hv' hH' _ h
  right
  left
  norm_num [bound,budget] at hH' h
  have hc : (u-1)*175 ≤ 7*H*v+(3*v+21+3)*u := by
    apply (Nat.mul_le_mul_left _ hN).trans
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have hv4 : v ≤ 4 := by omega
  refine ⟨?_,hv4,rfl,rfl⟩
  interval_cases v <;> omega

lemma power_large (hp : 3 ≤ p) (hp' : p.Prime) (he : 3 ≤ e) (hq : 81 ≤ p^e)
    (h81 : p^e ≠ 81) (h125 : p^e ≠ 125) : 243 ≤ p^e := by
  by_cases hl : 7 ≤ p
  · exact (show 243 ≤ 7^3 by decide).trans ((Nat.pow_le_pow_left hl 3).trans
      (Nat.pow_le_pow_right (by omega) he))
  push Not at hl
  have h : p=3 ∨ p=5 := by interval_cases p <;> first | omega | norm_num at hp'
  rcases h with rfl|rfl
  · have hh : 5 ≤ e := by
      by_contra! hn
      interval_cases e
      · norm_num at hq
      · exact h81 rfl
    exact Nat.pow_le_pow_right (show 0 < 3 by decide) hh
  · have hh : 4 ≤ e := by
      by_contra! hn
      rw [show e=3 by omega] at h125
      contradiction
    exact (show 243 ≤ 5^4 by decide).trans (Nat.pow_le_pow_right (by decide) hh)

lemma ordinary (S : Scale p t (p^(e-1))) (hp : 3 ≤ p) (he : 3 ≤ e)
    (ht : 2*t=p+1) (hN : p^e < 2*N) (hq : 243 ≤ p^e)
    (hH : 3*H₀ ≤ p^(e-1)) : Charge p e t N H₀ (cutoff p t (p^(e-1))) := by
  have hq' : p * p^(e-1) = p^e := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hQ : p*p ≤ p^(e-1) := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hN' := hq'.trans_lt hN
  have hS := kernel_size hp ht S.kernel hN'
  let c := cutoff p t (p^(e-1))
  have h1 : 17*t ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : 2*Nat.sqrt (p^e)+2*t+10 ≤ c := by
    have hh : 2*Nat.sqrt (p * p^(e-1))+2*t+10 ≤ c :=
      (le_max_right _ _).trans (le_max_right _ _)
    rwa [hq'] at hh
  change Charge p e t N H₀ c
  refine ⟨by omega,S.cost hp ht hQ hN' hH,?_,le_max_left _ _,hS.1,?_⟩
  · intro m hm
    have := hm.many hq
    omega
  · intro u v k H _ hv hv' _ hH' h
    have hlt := (Nat.mul_lt_mul_of_pos_left hH' (show 0 < p by omega)).trans hN'
    exact Or.inl ⟨kernel_ratio hlt hS.2 hv (by omega) h,h1,h2⟩

lemma prime_exponent (hp : p.Prime) (he : 1 ≤ e) {r j : ℕ} (hr : r.Prime)
    (h : p^e = r^j) : p=r ∧ e=j := by
  have hpr : p=r := Nat.prime_eq_prime_of_dvd_pow hp hr (h ▸ dvd_pow_self p (by omega))
  subst p
  exact ⟨rfl, Nat.pow_right_injective hr.one_lt h⟩

theorem choose_charge (hp : 3 ≤ p) (hp' : p.Prime) (he : 3 ≤ e)
    (ht : 2*t=p+1) (hq : 81 ≤ p^e) (h125 : p^e ≠ 125)
    (hN : p^e+5 ≤ 2*N) (hN' : p^e % 4=3 → p^e+7 ≤ 2*N)
    (hH : 3*H₀ ≤ p^(e-1))
    (hH81 : p^e=81 → H₀≤1) (hH343 : p^e=343 → H₀≤14) :
    ∃ c, Charge p e t N H₀ c := by
  by_cases h81 : p^e = 81
  · obtain ⟨rfl,rfl⟩ := prime_exponent hp' (by omega) (show Nat.Prime 3 by decide)
      (show p^e=3^4 from h81)
    rw [show t=2 by omega]
    exact ⟨_,small_81 (by omega) (hH81 h81)⟩
  by_cases h343 : p^e = 343
  · obtain ⟨rfl,rfl⟩ := prime_exponent hp' (by omega) (show Nat.Prime 7 by decide)
      (show p^e=7^3 from h343)
    rw [show t=4 by omega]
    have := hN' (by decide)
    exact ⟨_,small_343 (by omega) (hH343 h343)⟩
  exact ⟨_,ordinary (scale_of_power hp hp' ht he hq h81 h125 h343) hp he ht
    (by omega) (power_large hp hp' he hq h81 h125) hH⟩


lemma second_size (hp : 3 ≤ p) (he : 3 ≤ e) (ht : 2*t=p+1) (hN : p^e < 2*N) :
    t*p^(e-2)+1+t < N := by
  have hq : p * p^(e-1) = p^e := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hw : p * p^(e-2) = p^(e-1) := by rw [← pow_succ',show e-2+1=e-1 by omega]
  have hQ : p*p ≤ p^(e-1) := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h : t*p^(e-2) ≤ p^(e-1) := (Nat.mul_le_mul_right _ (show t≤p by omega)).trans hw.le
  nlinarith [Nat.mul_le_mul_right (p^(e-1)) hp]

lemma line_small {m : ℕ} (hp : 3 ≤ p) (he : 3 ≤ e) (ht : 2*t=p+1)
    (hq : 81 ≤ p^e) (hN : p^e < 2*N) (hc : Cap (p^e) m) : m+t < N := by
  have hQ : p*p*p ≤ p^e := by
    rw [←sq,←pow_succ]
    exact Nat.pow_le_pow_right (by omega) he
  have hx : 8*Nat.sqrt (p^e) ≤ p^e :=
    (Nat.mul_le_mul_right _ (Nat.le_sqrt.mpr (show 8*8 ≤ p^e by omega))).trans
      (Nat.sqrt_le _)
  have h6 : 6*t ≤ p^e := by nlinarith [Nat.mul_le_mul_right p (show 6≤p*p by nlinarith)]
  have := hc.first
  omega

lemma line_small_5 {m : ℕ} (he : 5 ≤ e) (hN : 5^e < 2*N) (hc : Cap (5^e) m) :
    m+30 < N := by
  have hq : 3125 ≤ 5^e := Nat.pow_le_pow_right (show 0 < 5 by decide) he
  have hx : 8*Nat.sqrt (5^e) ≤ 5^e :=
    (Nat.mul_le_mul_right _ (Nat.le_sqrt.mpr (show 8*8 ≤ 5^e by omega))).trans
      (Nat.sqrt_le _)
  have := hc.first
  omega

end PaleyShift
