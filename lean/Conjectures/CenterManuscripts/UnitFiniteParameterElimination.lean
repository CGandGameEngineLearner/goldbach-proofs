import Mathlib

/-!
Eliminating the auxiliary parameter in the finite-place inequality.
The factorial compensation below uses only the tangent inequality for log.
The cutoff is chosen after the putative exceptional value is known.
-/
noncomputable section
namespace UnitAdjust

open Real

def mass (s : ℕ) : ℝ := ((s-1).factorial : ℝ)^2 / (2:ℝ)^(s-2)

lemma log_half : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]

lemma log_factorial (s : ℕ) (hs : 1 ≤ s) :
    log ((s-1).factorial : ℝ) ≤ (s:ℝ) * log s + 1 - s := by
  induction s,hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have h : 0 < (s:ℝ) := by exact_mod_cast hs
    have hf : 0 < ((s-1).factorial : ℝ) := by positivity
    have hn := Real.log_le_sub_one_of_pos (show (0:ℝ) < s / (s+1:ℝ) by positivity)
    rw [Real.log_div h.ne' (by positivity)] at hn
    have hx := mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ s+1 by positivity)
    rw [mul_sub ((s:ℝ) + 1) ((s:ℝ) / (s+1)), mul_div_cancel₀ _ (by positivity)] at hx
    rw [Nat.add_sub_cancel,show s.factorial = s*(s-1).factorial by
      conv => lhs; rw [← Nat.sub_add_cancel hs, Nat.factorial_succ, Nat.sub_add_cancel hs]]
    rw [Nat.cast_mul,Real.log_mul h.ne' hf.ne',Nat.cast_add,Nat.cast_one]
    linarith

lemma compensated (s : ℕ) (hs : 1 ≤ s) :
    (exp 1)^(2*(s+1)) * mass s ≤ 81 * (s:ℝ)^(2*s) := by
  have h : 0 < (s:ℝ) := by exact_mod_cast hs
  have hf : 0 < ((s-1).factorial : ℝ) := by positivity
  have hm : mass s ≤ ((s-1).factorial : ℝ)^2 := by
    exact div_le_self (sq_nonneg _) (one_le_pow₀ (by norm_num))
  apply le_trans (mul_le_mul_of_nonneg_left hm (by positivity))
  apply le_trans (b := (exp 1)^4*(s:ℝ)^(2*s))
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Real.log_exp,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    linarith [log_factorial s hs]
  · gcongr
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4) (by norm_num)

lemma q_trade {q p : ℝ} (hq : 2 ≤ q) (hp : q ≤ p) :
    q * max 1 (log p) ≤ 2 * p * log q := by
  have hq' : 0 < q := by linarith
  have hp' := hq'.trans_le hp
  have hlog := log_half.trans (Real.log_le_log (by norm_num) hq)
  have h := Real.log_le_sub_one_of_pos (div_pos hp' hq')
  rw [Real.log_div hp'.ne' hq'.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hq'.le
  rw [sub_mul (p/q) 1,div_mul_cancel₀ _ hq'.ne'] at hh
  rcases le_total (log p) 1 with h₁|h₁
  · rw [max_eq_left h₁,mul_one]
    nlinarith
  · rw [max_eq_right h₁]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hlog)]


def gain (s : ℕ) (d q : ℝ) :=
  (s:ℝ) * ((16*exp 1*d)^(2*(s+1))*s*√s*log (2*s*d)*log (2*d)*d^s*q/log q)

def budget (s : ℕ) (d p : ℝ) := d*(16*d*s)^(2*(s+3))*p

def buffer (s : ℕ) (d : ℝ) := 100*(s:ℝ)^2*d^2

def cap (s : ℕ) (d : ℝ) := (s:ℝ)^(2*s)*(3*d)^3

def inflate (s : ℕ) (d q : ℝ) :=
  2*exp (((s:ℝ)+1)*(6*s+5))*d^(3*s)*log (2*d)*q^(s+1)

lemma budget_algebra (s : ℕ) (d p R : ℝ) (hs : 1 ≤ (s:ℝ)) (hd : 1 ≤ d)
    (hp : 0 < p) (hR : 0 < R) :
    (16*d)^(2*(s+1)) * (81*(s:ℝ)^(2*s)*R) *
        ((s:ℝ)^2*s*(2*s*d)*(2*d)) * d * (2*p) * buffer s d ≤ budget s d p * R := by
  have hd' : 0 < d := by linarith
  have h0 : 0 ≤ budget s d p * R := by unfold budget; positivity
  apply le_trans _ (mul_le_of_le_one_left h0 (by norm_num : (64800:ℝ)/65536 ≤ 1))
  apply le_of_eq
  unfold budget buffer
  rw [mul_pow (16*d) (s:ℝ),show 2*(s+3)=2*(s+1)+4 by omega,
    pow_add (16*d),show 2*(s+1)+4=2*s+6 by omega, pow_add (s:ℝ)]
  ring

lemma gain_bound {s : ℕ} {d q p V R : ℝ}
    (hs : 2 ≤ s) (hd : 1 ≤ d) (hq : 2 ≤ q) (hp : q ≤ p)
    (hR : 0 < R) (hv : V ≤ mass s * R) :
    gain s d q * (V/d^(s-1)) * buffer s d * max 1 (log p) ≤ budget s d p * R := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hd' : 0 < d := by linarith
  have hq' : 1 < q := by linarith
  have hp' : 0 < p := by linarith
  have hl := Real.log_pos hq'
  have h1 : 0 < log (2*s*d) := Real.log_pos (by nlinarith)
  have h2 : 0 < log (2*d) := Real.log_pos (by linarith)
  have h3 : 0 ≤ max 1 (log p) := le_trans zero_le_one (le_max_left _ _)
  have h4 : 0 < buffer s d := by unfold buffer; positivity
  have hv' : exp 1^(2*(s+1)) * V ≤ 81*(s:ℝ)^(2*s)*R := calc
    _ ≤ exp 1^(2*(s+1)) * (mass s * R) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (compensated s (by omega)) hR.le
  have ht := (div_le_iff₀ hl).mpr (q_trade hq hp)
  have hx : √(s:ℝ) ≤ s := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) s)]
  calc
    _ = (16*d)^(2*(s+1)) * (exp 1^(2*(s+1))*V) *
        ((s:ℝ)^2*√s*log (2*s*d)*log (2*d)) * d * (q*max 1 (log p)/log q) * buffer s d := by
      unfold gain
      rw [show d^s = d^(s-1)*d by rw [← pow_succ,Nat.sub_add_cancel (by omega)],
        show 16 * exp 1 * d = 16 * d * exp 1 by ring, mul_pow (16*d)]
      field_simp
    _ ≤ _ := by
      apply le_trans _ (budget_algebra s d p R hs' hd hp' hR)
      gcongr
      · exact Real.log_le_self (by positivity)
      · exact Real.log_le_self (by positivity)


section Cutoff
variable {K P J B M X H G R Y Z D c : ℝ}

lemma cutoff (hK : 0 < K) (hB : 0 < B) (hJ : 1 ≤ J) (hX : 0 < X)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → X ≤ K * max (P * max 1 (log (M*P/δ))) (δ*B/J)) :
    let δ := min (1/2) (X/(2*K*B))
    X ≤ K*P * max 1 (log (M*P/δ)) := by
  intro δ
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have ha := h δ hδ (min_le_left ..)
  rw [mul_max_of_nonneg _ _ hK.le,← mul_assoc] at ha
  have hb : K * (δ*B/J) < X := calc
    _ ≤ K * (δ*B) := by gcongr; exact div_le_self (by positivity) hJ
    _ ≤ K * (X/(2*K*B)*B) := by gcongr; exact min_le_right .. 
    _ = X/2 := by field_simp
    _ < X := by linarith
  exact (le_max_iff.mp ha).resolve_right hb.not_ge

lemma argument_bound (hK : 0 < K) (hP : 0 ≤ P) (hM : 0 < M) (hX : 0 < X)
    (hH : 1 ≤ H) (hG : 1 ≤ G) (hc : 0 ≤ c) (hcH : c ≤ H)
    (hp : P ≤ H * R) (ha : K * P ≤ G * R) (hx : G * R ≤ X)
    (_hR : 0 < R) :
    let B := max 1 (2*c*X)
    M*P / min (1/2) (X/(2*K*B)) ≤ 4*M*H*G*max 1 R := by
  intro B
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hT : 1 ≤ max 1 R := le_max_left ..
  have hT' : R ≤ max 1 R := le_max_right ..
  have hHG : 1 ≤ H*G := one_le_mul_of_one_le_of_one_le hH hG
  rw [div_le_iff₀ (by positivity),mul_min_of_nonneg _ _ (by positivity),le_min_iff]
  constructor
  · calc
      _ ≤ M*(H*max 1 R) := by gcongr; exact hp.trans (by gcongr)
      _ ≤ M*(H*max 1 R) * (2*G) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have b : K*P * B ≤ 2*(H*G)*max 1 R*X := by
      unfold B
      rw [mul_max_of_nonneg _ _ (by positivity),mul_one,max_le_iff]
      constructor
      · exact (ha.trans hx).trans (le_mul_of_one_le_left hX.le
          (one_le_mul_of_one_le_of_one_le (by linarith) hT))
      · calc
          _ ≤ (G*max 1 R)*(2*H*X) := by
            apply mul_le_mul (ha.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
          _ = _ := by ring
    convert mul_le_mul_of_nonneg_left b (show 0 ≤ 2*M by positivity) using 1 <;> ring

/-- A parameter-free conclusion for any positive kernel with a controlled logarithm. -/
lemma eliminate (hK : 0 < K) (hP : 0 ≤ P) (hM : 0 < M) (hJ : 1 ≤ J)
    (hX : 0 < X) (hR : 0 < R) (hH : 1 ≤ H) (hG : 1 ≤ G) (hc : 0 ≤ c) (hcH : c ≤ H)
    (hD : 1 ≤ D) (hY : 1 ≤ Y) (hZ : 1 ≤ Z)
    (hp : P ≤ H * R) (ha : K * P * D * Y ≤ G * R)
    (hl : log (4*M*H*G*max 1 R) ≤ D*(Y+Z))
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      X ≤ K * max (P * max 1 (log (M*P/δ))) (δ * max 1 (2*c*X) / J)) :
    X ≤ G * (1+Z/Y) * R := by
  have hy : 0 < Y := by linarith
  have hd : 1 ≤ D*(Y+Z) := one_le_mul_of_one_le_of_one_le hD (by linarith)
  by_cases hx : G*R ≤ X
  · have ha' : K*P ≤ G*R :=
      (le_mul_of_one_le_right (by positivity : 0 ≤ K*P) hD).trans
        ((le_mul_of_one_le_right (by positivity) hY).trans ha)
    let δ := min (1/2) (X / (2*K*max 1 (2*c*X)))
    have hb := cutoff hK (by positivity) hJ hX h
    have hm : log (M*P/δ) ≤ D*(Y+Z) := by
      rcases hP.eq_or_lt with e|e
      · rw [← e,mul_zero,zero_div,Real.log_zero]
        linarith
      exact (Real.log_le_log (by positivity)
        (argument_bound hK hP hM hX hH hG hc hcH hp ha' hx hR)).trans hl
    calc
      _ ≤ K*P * (D*(Y+Z)) := hb.trans
        (mul_le_mul_of_nonneg_left (max_le hd hm) (by positivity))
      _ = (K*P*D*Y) * (1+Z/Y) := by field_simp
      _ ≤ (G*R) * (1+Z/Y) := by gcongr
      _ = _ := by ring
  · exact (le_of_not_ge hx).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (by
        have : 0 ≤ Z/Y := by positivity
        linarith)) hR.le)

end Cutoff


lemma polynomial_budget (s d y z : ℝ) (hs : 2 ≤ s) (hd : 1 ≤ d)
    (hy : 1 ≤ y) (hz : 1 ≤ z) :
    4 + (2+(s+1)*(6*s+5)+(3*s)*d+2*d+(s+1)*y)
      + (2*s*s+3*(3*d)) + (d+2*(s+3)*(16+d+s)+y) + z ≤
      100*s^2*d^2*(y+z) := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hs
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hd
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hy
  obtain ⟨w,hw,rfl⟩ := exists_nonneg_add_of_le hz
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma log_budget {s : ℕ} {d p q R : ℝ} (hs : 2 ≤ (s:ℝ))
    (hd : 1 ≤ d) (hq : 2 ≤ q) (hp : q ≤ p) (_hR : 0 < R) :
    log (4*inflate s d q*cap s d*budget s d p*max 1 R) ≤
      buffer s d * (max 1 (log p) + max 1 (log R)) := by
  have hq' : 0 < q := by linarith
  have hp' := hq'.trans_le hp
  have hd' : 0 < d := by linarith
  have h2 : 0 < log (2*d) := Real.log_pos (by linarith)
  have hs' : 0 < (s:ℝ) := by linarith
  have hc : 0 < cap s d := by unfold cap; positivity
  have hg : 0 < budget s d p := by unfold budget; positivity
  have hm : 0 < inflate s d q := by unfold inflate; positivity
  have hqY := (Real.log_le_log hq' hp).trans (le_max_right 1 (log p))
  have hpY : log p ≤ max 1 (log p) := le_max_right ..
  have hZ : log (max 1 R) ≤ max 1 (log R) := by
    rcases le_total R 1 with h|h
    · rw [max_eq_left h, Real.log_one]
      exact le_trans zero_le_one (le_max_left ..)
    · rw [max_eq_right h]
      exact le_max_right ..
  have ha : log (inflate s d q) ≤
      2+((s:ℝ)+1)*(6*s+5)+(3*s)*d+2*d+(s+1)*max 1 (log p) := by
    unfold inflate
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) h2.ne',
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)]
    simp only [Real.log_exp,Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    have h := (Real.log_le_self h2.le).trans (Real.log_le_self (by positivity))
    gcongr
    · exact Real.log_le_self (by norm_num)
    · exact Real.log_le_self hd'.le
  have hb : log (cap s d) ≤ 2*(s:ℝ)*s+3*(3*d) := by
    unfold cap
    rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    gcongr <;> exact Real.log_le_self (by positivity)
  have he : log (budget s d p) ≤ d+2*((s:ℝ)+3)*(16+d+s)+max 1 (log p) := by
    unfold budget
    rw [Real.log_mul (by positivity) hp'.ne',Real.log_mul hd'.ne' (by positivity),Real.log_pow,
      Real.log_mul (by positivity) hs'.ne',Real.log_mul (by norm_num) hd'.ne']
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    gcongr <;> exact Real.log_le_self (by positivity)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hg.ne',
    Real.log_mul (by positivity) hc.ne',Real.log_mul (by norm_num) hm.ne']
  exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add
    (Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)) ha) hb) he) hZ)
    (polynomial_budget _ _ _ _ hs hd (le_max_left ..) (le_max_left ..))

lemma mass_bounds {s : ℕ} {d : ℕ} (hs : 2 ≤ s) (hd : 1 ≤ d) :
    let a := mass s
    let c := if d = 1 then a / log 2 else a / 2 * (log (3*(d:ℝ)))^3
    a ≤ cap s d ∧ |c| ≤ cap s d := by
  intro a c
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd3 : 3 ≤ 3*(d:ℝ) := by linarith
  have hlog : 0 < log (3*(d:ℝ)) := Real.log_pos (by linarith)
  have ha : 0 ≤ a := by unfold a mass; positivity
  have hf : ((s-1).factorial:ℝ) ≤ (s:ℝ)^s := by
    have h : (s-1).factorial ≤ s^s := by
      apply le_trans (Nat.factorial_le_pow (s-1))
      gcongr <;> omega
    exact_mod_cast h
  have hma : a ≤ (s:ℝ)^(2*s) := calc
    _ ≤ ((s-1).factorial:ℝ)^2 := div_le_self (sq_nonneg _) (one_le_pow₀ (by norm_num))
    _ ≤ ((s:ℝ)^s)^2 := by gcongr
    _ = _ := by rw [← pow_mul,mul_comm s]
  have ht : (s:ℝ)^(2*s) * 2 ≤ cap s d := by
    unfold cap
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_trans (by norm_num : (2:ℝ) ≤ 3^3) (by gcongr)
  constructor
  · exact hma.trans (by linarith)
  unfold c
  split
  · rw [abs_of_nonneg (div_nonneg ha (by linarith [log_half]))]
    apply le_trans _ ht
    rw [div_le_iff₀ (by linarith [log_half])]
    nlinarith [mul_le_mul_of_nonneg_left log_half (show 0 ≤ (s:ℝ)^(2*s) by positivity)]
  · rw [abs_of_nonneg (by positivity)]
    unfold cap
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact pow_le_pow_left₀ hlog.le (Real.log_le_self (by positivity)) _

lemma divisor_lb (s : ℕ) (d : ℝ) (hd : 1 ≤ d) :
    1 ≤ (2*d)^(2*s+1)*log (2*d)*(log (3*d))^3 := by
  have ha := log_half.trans (Real.log_le_log (by norm_num) (show 2 ≤ 2*d by linarith))
  have hb : 1 ≤ log (3*d) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
  apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hb)
  rw [pow_succ, mul_assoc]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by nlinarith)

end UnitAdjust
end

open Real UnitAdjust

theorem Conjectures.CenterManuscripts.UnitFiniteParameterElimination : (by
  classical
  exact let U := fun (s d q : ℕ) (V B δ : ℝ) => let e := Real.exp 1; let A := (16*e*d)^(2*(s+1))*(s:ℝ)*Real.sqrt s*Real.log (2*(s:ℝ)*d)*Real.log (2*(d:ℝ)); let J := (2*(d:ℝ))^(2*s+1)*Real.log (2*(d:ℝ))*(Real.log (3*(d:ℝ)))^3; let M := 2*Real.exp (((s:ℝ)+1)*(6*s+5))*(d:ℝ)^(3*s)*Real.log (2*(d:ℝ))*(q:ℝ)^(s+1); let P := V/(d:ℝ)^(s-1); A*(d:ℝ)^s*(q:ℝ)/Real.log q * max (P*max 1 (Real.log (M*P/δ))) (δ*B/J); let C := fun (d s p : ℕ) (u : ℝ) => (d : ℝ)*(16*d*s)^(2*(s+3))*p*(1+max 1 (Real.log u)/max 1 (Real.log p))*u; ∀ (s d q p : ℕ), 2 ≤ s → 1 ≤ d → 2 ≤ q → q ≤ p → let a := ((s-1).factorial : ℝ)^2 / (2:ℝ)^(s-2); let c := if d = 1 then a / Real.log 2 else a / 2 * (Real.log (3*(d:ℝ)))^3; ∀ (V R X : ℝ), 0 ≤ V → 0 < R → V ≤ a * R → 0 < X → (∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → X ≤ (s:ℝ)*U s d q V (max 1 (2 * |c| * X)) δ) → X ≤ C d s p R) := by
  classical
  intro U C s d q p hs hd hq hp a c V R X hV hR hv hX h
  have hs' : 2 ≤ (s:ℝ) := by exact_mod_cast hs
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hq' : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have hp' : (q:ℝ) ≤ p := by exact_mod_cast hp
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have h2 : 0 < log (2*(d:ℝ)) := Real.log_pos (by linarith)
  have h3 : 0 < log (2*(s:ℝ)*d) := Real.log_pos (by nlinarith)
  have h4 : 0 < log (q:ℝ) := Real.log_pos (by linarith)
  have hk : 0 < gain s d q := by unfold gain; positivity
  have hm : 0 < inflate s d q := by unfold inflate; positivity
  have hh : 1 ≤ cap s d :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs1) (one_le_pow₀ (by linarith))
  have hg : 1 ≤ budget s d p := by
    apply one_le_mul_of_one_le_of_one_le _ (by linarith)
    apply one_le_mul_of_one_le_of_one_le hd'
    exact one_le_pow₀ (by nlinarith)
  have hb : 1 ≤ buffer s d :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs1)) (one_le_pow₀ hd')
  obtain ⟨ha,hc⟩ := mass_bounds hs hd
  have hP : V/(d:ℝ)^(s-1) ≤ cap s d * R :=
    (div_le_self hV (one_le_pow₀ hd')).trans
      (hv.trans (mul_le_mul_of_nonneg_right ha hR.le))
  apply eliminate hk (by positivity : 0 ≤ V/(d:ℝ)^(s-1)) hm (divisor_lb s _ hd')
    hX hR hh hg (abs_nonneg c) hc hb (le_max_left ..) (le_max_left ..) hP
    (gain_bound hs hd' hq' hp' hR hv) (log_budget hs' hd' hq' hp' hR)
  intro δ hδ ht
  unfold gain
  rw [mul_assoc]
  exact h δ hδ ht
