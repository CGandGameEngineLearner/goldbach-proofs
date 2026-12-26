import Conjectures.Goldbach.Ogp06ModelDivisor.Grid.Packet

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {T X Y l : ℝ} {p q D : ℕ}

structure Span (T X : ℝ) (p : ℕ) : Prop where
  big : 16 ≤ T
  pos : 0 < p
  small : (p:ℝ) ≤ T
  lower : T^400 ≤ X
  upper : X ≤ 2*T^400

set_option maxRecDepth 4096 in
lemma Span.one (h : Span T X p) : 1 ≤ T := by linarith only [h.big]
set_option maxRecDepth 4096 in
lemma Span.tp (h : Span T X p) : 0 < T := zero_lt_one.trans_le h.one
set_option maxRecDepth 4096 in
lemma Span.xp (h : Span T X p) : 0 < X := (pow_pos h.tp 400).trans_le h.lower
set_option maxRecDepth 4096 in
lemma Span.tx (h : Span T X p) : T ≤ X := (le_self_pow₀ h.one (by decide : 400 ≠ 0)).trans h.lower
set_option maxRecDepth 4096 in
lemma Span.xt (h : Span T X p) : X ≤ T^401 := h.upper.trans (by
  rw [pow_succ' T 400]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.big]) (pow_nonneg h.tp.le _))

set_option maxRecDepth 4096 in
lemma Span.px (h : Span T X p) : T^400 ≤ p*X ∧ p*X ≤ T^402 := by
  have h0 := h.tp
  exact ⟨h.lower.trans (le_mul_of_one_le_left h.xp.le (by exact_mod_cast h.pos)),
    (mul_le_mul h.small h.xt h.xp.le h0.le).trans_eq (pow_succ' _ _).symm⟩

set_option maxRecDepth 4096 in
lemma Span.primal (h : Span T X p) :
    let D := max (Grid.cut (p*X)) (p*Grid.cut X)
    D ≤ ⌊T^236⌋₊^2 ∧ 2*(D:ℝ)+1 ≤ (2*T^224)^2 := by
  intro D
  have ht := h.tp
  have hx := h.xp
  have hd : (D:ℝ) ≤ T^448 := by
    dsimp only [D]
    rw [Nat.cast_max,Nat.cast_mul]
    refine max_le (cut_le h.one (by positivity) h.px.2 (by decide)) ?_
    rw [pow_succ' T 447]
    exact mul_le_mul h.small (cut_le h.one hx.le h.xt (by decide)) (Nat.cast_nonneg _) ht.le
  have hf : T^224 ≤ ⌊T^236⌋₊ := by
    have h₁ := one_le_pow₀ h.one (n := 224)
    have h₂ : 2*T^224 ≤ T^225 := by
      rw [pow_succ' T 224]
      exact mul_le_mul_of_nonneg_right (by linarith only [h.big]) (by positivity)
    linarith only [h₁,h₂,Nat.lt_floor_add_one (T^236),
      pow_le_pow_right₀ h.one (by decide : 225 ≤ 236)]
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    exact hd.trans (by simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) hf 2)
  rw [mul_pow,← pow_mul,show 224*2=448 by decide]
  linarith only [hd,one_le_pow₀ h.one (n:=448)]

set_option maxRecDepth 4096 in
lemma Span.dual (h : Span T X p) (hy : 0 < Y) (hy' : Y ≤ T^92)
    (hl : 0 < l) (hu : l ≤ T) (hv : 1/l ≤ T) (hq : T^240 < q) :
    Grid.cut (stretch (1/l)*(p*Y)) < q ∧ p*Grid.cut (stretch l*Y) < q := by
  have ht := h.tp
  have g {z : ℝ} (hz : 0 < z) (hz' : z ≤ T) : stretch z ≤ T^3 := by
    have h₁ := one_le_pow₀ h.one (n := 2)
    have h₂ := pow_le_pow_left₀ hz.le hz' 2
    rw [stretch,pow_succ' T 2]
    exact (show 1+z^2 ≤ 2*T^2 by linarith).trans (mul_le_mul_of_nonneg_right
      (by linarith only [h.big]) (by positivity))
  have ha := mul_le_mul h.small hy' hy.le ht.le
  have hx := (mul_le_mul (g (by positivity) hv) ha (by positivity) (by positivity)).trans_eq
    (show T^3*(T*T^92)=T^96 by ring)
  have hy₁ := (mul_le_mul (g hl hu) hy' hy.le (by positivity)).trans_eq
    (show T^3*T^92=T^95 by ring)
  have h₁ := stretch_pos l
  have h₂ := stretch_pos (1/l)
  constructor
  · apply Nat.cast_lt (α := ℝ) |>.mp
    exact (cut_le h.one (by positivity) hx (by decide : 96*11 ≤ 240*10)).trans_lt hq
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  refine lt_of_le_of_lt ?_ hq
  rw [pow_succ' T 239]
  exact mul_le_mul h.small (cut_le h.one (by positivity) hy₁ (by decide)) (Nat.cast_nonneg _) ht.le

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {T X B Y l J : ℝ} {N p q k D : ℕ} {a : ℕ → ℂ}

structure Season (k : ℕ) (a : ℕ → ℂ) (J T : ℝ) : Prop where
  env : Envelope k a J T
  big : 16 ≤ T
  count : ∀ U V : ℝ, 16 ≤ U → V ≤ T^252 → T^236 ≤ V-U → T^228 ≤ (band U V).card

set_option maxRecDepth 4096 in
lemma season (f : Wave N k a) : ∃ J, 1 ≤ J ∧ ∀ᶠ T : ℝ in atTop, Season k a J T := by
  obtain ⟨J,hj,h⟩ := envelope f
  refine ⟨J,hj,?_⟩
  filter_upwards [h,eventually_ge_atTop 16,(tendsto_pow_atTop (by decide : 4 ≠ 0)).eventually many]
    with T he ht hc
  refine ⟨he,ht,?_⟩
  simpa only [← pow_mul] using hc

set_option maxRecDepth 4096 in
lemma Span.point (h : Span T X p) (hD : 0 < D) (hs : (D:ℝ) ≤ T) :
    ∃ B : ℝ, T^240 ≤ B ∧ B ≤ T^243 ∧ ∀ q : ℕ, scale (q*D) (p*X) = (q/B)^2*T^84 := by
  have ht := h.tp
  have hx := h.xp
  have hp := h.pos
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hD
  let B := √(p*X*T^84)/D
  have hb : 0 < B := by unfold B;positivity
  refine ⟨B,?_,?_,?_⟩
  · unfold B
    rw [le_div_iff₀ hd]
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ T^240)).trans
      ((Real.le_sqrt (by positivity) (by positivity)).mpr ?_)
    calc
      _ = T^482 := by ring
      _ ≤ T^484 := pow_le_pow_right₀ h.one (by decide)
      _ = T^400*T^84 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h.px.1 (by positivity)
  · refine (div_le_self (Real.sqrt_nonneg _) hd').trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    exact (mul_le_mul_of_nonneg_right h.px.2 (by positivity : 0 ≤ T^84)).trans_eq (by ring)
  intro q
  have he : (B*D)^2 = p*X*T^84 := by
    unfold B
    rw [div_mul_cancel₀ _ hd.ne',Real.sq_sqrt (by positivity)]
  symm
  rw [scale,Nat.cast_mul,eq_div_iff (by positivity),mul_assoc,mul_comm (T^84),← he]
  field_simp

set_option maxRecDepth 4096 in
lemma Span.scale_range (h : Span T X p) (hD : 0 < D) (hs : (D:ℝ) ≤ T)
    (hq : T^240 < q) (hu : (q:ℝ) ≤ T^244) :
    T^78 ≤ scale (q*D) (p*X) ∧ scale (q*D) (p*X) ≤ T^92 := by
  have ht := h.tp
  have hx := h.xp
  have hpos := h.pos
  have hp : 0 < (p:ℝ)*X := by positivity
  rw [scale,Nat.cast_mul,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · refine (mul_le_mul_of_nonneg_left h.px.2 (by positivity : 0 ≤ T^78)).trans ?_
    rw [show T^78*T^402 = (T^240)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (hq.le.trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hD))) _
  · refine (pow_le_pow_left₀ (by positivity) (mul_le_mul hu hs (by positivity)
      (by positivity)) 2).trans ?_
    rw [show (T^244*T)^2 = T^90*T^400 by ring]
    exact mul_le_mul (pow_le_pow_right₀ h.one (by decide)) h.px.1 (by positivity) (by positivity)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {T X B Y l J : ℝ} {N p q k D : ℕ} {a : ℕ → ℂ}

set_option maxRecDepth 4096 in
lemma Season.supply (s : Season k a J T) (h : Span T X p)
    (hl : T^240 ≤ B) (hu : B ≤ T^243) (x y : ℝ) :
    ∃ q : ℕ, q.Prime ∧ T^240 < q ∧ (q:ℝ) ≤ T^244 ∧
      1 ≤ (q:ℝ)/B ∧ (q:ℝ)/B ≤ 1+1/T ∧
      ∀ t, Adjacent k a p (p*X) X x y t q (J^2/T) := by
  have ht := h.tp
  have hx := h.xp
  have hp := h.pos
  have hb := (pow_pos ht _).trans_le hl
  let V := (1+1/T)*B
  have hV : 0 < V := by unfold V;positivity
  have h₀ : 16 ≤ B := s.big.trans ((le_self_pow₀ h.one (by decide : 240 ≠ 0)).trans hl)
  have h₁ : V ≤ T^244 := by
    rw [pow_succ' T 243]
    exact mul_le_mul (by linarith only [div_le_self zero_le_one h.one,s.big]) hu hb.le ht.le
  have h₂ : T^236 ≤ V-B := by
    unfold V
    rw [add_mul,one_mul,add_sub_cancel_left,div_mul_eq_mul_div,one_mul,le_div_iff₀ ht,← pow_succ]
    exact (pow_le_pow_right₀ h.one (by decide : 236+1 ≤ 240)).trans hl
  have h₃ : 2*T^224*T ≤ (band B V).card := by
    refine le_trans ?_ (s.count _ _ h₀ (h₁.trans (pow_le_pow_right₀ h.one (by decide))) h₂)
    rw [mul_assoc,← pow_succ]
    refine le_trans ?_ (pow_le_pow_right₀ h.one (by decide : 226 ≤ 228))
    rw [pow_succ' T 225]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.big]) (by positivity)
  have h₄ : ∀ q ∈ band B V, Nat.Prime q ∧ ⌊T^236⌋₊ < q := by
    intro q hq
    obtain ⟨hp,hq,_⟩ := (mem_band hb.le hV.le).mp hq
    exact ⟨hp,(Nat.floor_lt (by positivity)).mpr ((pow_le_pow_right₀ h.one
      (by decide : 236 ≤ 240)).trans_lt (hl.trans_lt hq))⟩
  have hpx : T ≤ p*X := h.tx.trans (le_mul_of_one_le_left hx.le (by exact_mod_cast hp))
  obtain ⟨q,hq,ha⟩ := choose_grid hp (s.env.freq _ hpx) (s.env.freq _ h.tx) x y
    (le_max_left _ _) (le_max_right _ _) h.primal.1 (by positivity) h.primal.2 h₄ ht
    (by positivity) h₃
  obtain ⟨hq,hbq,hqv⟩ := (mem_band hb.le hV.le).mp hq
  exact ⟨q,hq,hl.trans_lt hbq,hqv.trans h₁,(one_le_div hb).mpr hbq.le,
    (div_le_iff₀ hb).mpr hqv,ha⟩

set_option maxRecDepth 4096 in
lemma large_prime {m : ℕ} (ht : 1 ≤ T) (hs : (m:ℝ) ≤ T)
    (hq : T^240 < q) : m < q := by
  exact Nat.cast_lt (α := ℝ) |>.mp (hs.trans_lt
    ((le_self_pow₀ ht (by decide : 240 ≠ 0)).trans_lt hq))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {k p : ℕ} {a : ℕ → ℂ} {X Y z R J x s : ℝ}

lemma beat_main (hp : 0 < p) (hx : 0 < X) (k : ℕ) (a : ℕ → ℂ) (n : ℕ) (x : ℝ) :
    beat k a p (p*X) X x n =
      (a (p*n)*conj (a n)*tone n x / ((p:ℝ)^((k:ℝ)/2)*X^k : ℝ)) *
      ↑(Real.exp (-(4*π*n/X))) := by
  have he : 2*π*(p*n:ℝ)/(p*X)+2*π*n/X = 4*π*n/X := by field_simp; ring
  rw [beat_eq,he,Real.mul_rpow (by positivity) hx.le,mul_assoc ((p:ℝ)^((k:ℝ)/2)),
    ← Real.rpow_add hx,add_halves,Real.rpow_natCast,Complex.ofReal_div]
  ring

lemma exp_prices (hs : 0 ≤ s) (hz : 1 ≤ z) :
    |Real.exp (-s) - Real.exp (-(z^2*s))| ≤ (z^2-1)*2*Real.exp (-(s/2)) := by
  have h₀ := one_le_pow₀ hz (n := 2)
  have h₁ : s ≤ z^2*s := le_mul_of_one_le_left hs h₀
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h₁)))]
  have h₂ : s ≤ 2*Real.exp (s/2) := by linarith only [Real.add_one_le_exp (s/2)]
  calc
    _ = Real.exp (-s) * (1-Real.exp (-((z^2-1)*s))) := by
      rw [mul_sub,mul_one,← Real.exp_add,show -s + -((z^2-1)*s) = -(z^2*s) by ring]
    _ ≤ Real.exp (-s) * ((z^2-1)*(2*Real.exp (s/2))) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_
        (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₀))) (Real.exp_pos _).le
      linarith only [Real.add_one_le_exp (-((z^2-1)*s))]
    _ = _ := by
      rw [← show -s+s/2=-(s/2) by ring,Real.exp_add]
      ring

set_option maxHeartbeats 600000 in
lemma beat_change (hp : 0 < p) (hx : 0 < X) (hz : 1 ≤ z)
    (hy : Y = z^2*X) (a : ℕ → ℂ) (k n : ℕ) (x : ℝ) :
    ‖(↑(z^(2*k)):ℂ)*beat k a p (p*Y) Y x n - beat k a p (p*X) X x n‖ ≤
      ((z^2-1)*2*(2^k*z^(2*k))) * ‖beat k a p (p*(2*Y)) (2*Y) x n‖ := by
  have hz0 := zero_lt_one.trans_le hz
  have hy0 : 0 < Y := by rw [hy];positivity
  let s := 4*π*n/Y
  let L : ℂ := a (p*n)*conj (a n)*tone n x / ((p:ℝ)^((k:ℝ)/2)*X^k : ℝ)
  have e₁ : 4*π*n/X = z^2*s := by unfold s;rw [hy];field_simp
  have e₂ : 4*π*n/(2*Y) = s/2 := by unfold s;ring
  have e₃ : Y^k = z^(2*k)*X^k := by rw [hy,mul_pow,← pow_mul]
  have c₁ : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
  have H₁ : (↑(z^(2*k)):ℂ) * beat k a p (p*Y) Y x n = L * ↑(Real.exp (-s)) := by
    rw [beat_main hp hy0,e₃,← mul_assoc,← mul_div_assoc,
      mul_left_comm ((p:ℝ)^((k:ℝ)/2)) (z^(2*k)) (X^k),Complex.ofReal_mul,
      mul_div_mul_left _ _ (by exact Complex.ofReal_ne_zero.mpr (by positivity))]
  have H₂ : ((↑(2^k*z^(2*k):ℝ)):ℂ) * beat k a p (p*(2*Y)) (2*Y) x n =
      L * ↑(Real.exp (-(s/2))) := by
    rw [beat_main hp (by positivity),e₂,mul_pow,e₃,← mul_assoc,← mul_div_assoc,
      ← mul_assoc ((2:ℝ)^k),mul_left_comm ((p:ℝ)^((k:ℝ)/2)) (2^k*z^(2*k)) (X^k),
      Complex.ofReal_mul ((2:ℝ)^k*z^(2*k)),
      mul_div_mul_left _ _ (by exact Complex.ofReal_ne_zero.mpr (by positivity))]
  rw [H₁,beat_main hp hx,e₁,mul_assoc ((z^2-1)*2),
    ← Real.norm_of_nonneg (show (0:ℝ) ≤ 2^k*z^(2*k) by positivity),
    ← Complex.norm_real,← norm_mul,H₂]
  change ‖L * _ - L * _‖ ≤ _
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (exp_prices (show 0 ≤ s by unfold s;positivity) hz)
    (norm_nonneg L)).trans_eq (by ring)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {k p : ℕ} {a : ℕ → ℂ} {X Y z T J x : ℝ}

lemma Energy.change (h : Energy k a J) (hp : 0 < p) (hx : 0 < X) (hz : 1 ≤ z)
    (hy : Y = z^2*X) (x : ℝ) :
    ‖(↑(z^(2*k)):ℂ)*diag k a p Y x - diag k a p X x‖ ≤
      ((z^2-1)*2*(2^k*z^(2*k))) * J := by
  have h₁ := zero_lt_one.trans_le hz
  have hy' : 0 < Y := by rw [hy];positivity
  have hs : HasSum _ ((↑(z^(2*k)):ℂ)*diag k a p Y x - diag k a p X x) :=
    ((h.sums hp hy' x).mul_left _).sub (h.sums hp hx x)
  refine le_of_tendsto (hs.tendsto_sum_nat.norm) ?_
  apply Eventually.of_forall
  intro S
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => beat_change hp hx hz hy a k n x).trans ?_)
  simp only [beat_norm,← mul_sum]
  have h₀ := sub_nonneg.mpr (one_le_pow₀ hz (n:=2))
  exact mul_le_mul_of_nonneg_left (h.block hp (by positivity) (by positivity) _) (by positivity)

def smoothFee (k : ℕ) (J : ℝ) :=
  ((k:ℝ)*2*2^(2*k-1))*J + (3*2*(2^k*2^(2*k)))*J

lemma Energy.smooth (h : Energy k a J) (hj : 1 ≤ J) (hp : 0 < p)
    (hx : 0 < X) (ht : 1 ≤ T) (hz : 1 ≤ z) (hu : z ≤ 1+1/T)
    (hy : Y = z^2*X) (x : ℝ) :
    ‖diag k a p Y x - diag k a p X x‖ ≤ smoothFee k J / T := by
  have h₁ := zero_lt_one.trans_le hz
  have h₂ := zero_lt_one.trans_le ht
  have h₃ := zero_lt_one.trans_le hj
  have hy' : 0 < Y := by rw [hy];positivity
  have hz' : 1-1/T ≤ z := (sub_le_self _ (by positivity)).trans hz
  have hz2 : z ≤ 2 := by linarith only [hu,div_le_self (by norm_num : (0:ℝ) ≤ 1) ht]
  have hz3 : z^2-1 ≤ (1/T)*3 := by
    rw [show z^2-1 = (z-1)*(z+1) by ring]
    exact mul_le_mul (by linarith only [hu]) (by linarith only [hz2]) (by positivity) (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((↑(z^(2*k)):ℂ)*diag k a p Y x) _).trans ?_
  rw [norm_sub_rev (diag k a p Y x),← sub_one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ha := mul_le_mul (price_pow k ht hz' hu)
    (h.bounded hp (by positivity : 0 < (p:ℝ)*Y) hy' x).2 (norm_nonneg _) (by positivity)
  have hb := (h.change hp hx hz hy x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right hz3 (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le hz2 (2*k)) (by positivity : 0 ≤ (2:ℝ)^k))
      (by positivity) (by positivity)) h₃.le)
  refine (add_le_add ha hb).trans_eq ?_
  unfold smoothFee
  push_cast
  ring

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k p q d L b c u v r w : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T X Y Z l J B : ℝ}


lemma char_bd (χ : DirichletCharacter ℂ N) (p k : ℕ) (hl : 0 < l) :
    ‖χ p * response k l‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (response_bd _ hl)

set_option maxRecDepth 4096 in
lemma Season.apply_move (s : Season k a J T) (h : Span T X p) (f : Form N k χ a)
    (hc : p.Coprime N) (hl : 0 < l) (hu : l ≤ T) (hv : 1/l ≤ T)
    (hq : q.Prime) (hb : T^240 < q) (hb' : (q:ℝ) ≤ T^244)
    (ha : ∀ t : ℝ, Adjacent k a p (p*X) X (l/(p*X)) ((1/l)/X-b/d) t q (J^2/T))
    (he : (↑(d*L:ℕ):ℝ) ≤ T) (hN : N ∣ L)
    (hM : Match p q d L b c u v) :
    let Y := scale (q*(d*L)) (p*X)
    T^78 ≤ Y ∧ ‖diag k a p X ((b:ℝ)/d+(l-1/l)/X) - χ p * response k l *
       pulled k a p (2*Y) ((c:ℝ)/d)‖ ≤ 9*J^2/T := by
  intro Y
  have hpq := MaassReduction.Harcos.Crt.prime_coprime hq h.pos (large_prime h.one h.small hb)
  have hD := Nat.mul_pos hM.pos hM.fee
  have hdq := MaassReduction.Harcos.Crt.prime_coprime hq hD (large_prime h.one he hb)
  have hr : T ≤ q := (le_self_pow₀ h.one (by decide : 240 ≠ 0)).trans hb.le
  obtain ⟨h₁,h₂⟩ := h.scale_range hD he hb hb'
  have hy : T ≤ Y := (le_self_pow₀ h.one (by decide : 78 ≠ 0)).trans h₁
  have hd := h.dual (h.tp.trans_le hy) h₂ hl hu hv hb
  exact ⟨h₁, match_move f h.pos hc hl s.env h.tx hq hpq hdq hr hN hM rfl ha hy hd.1 hd.2⟩

def moveFee (k : ℕ) (J : ℝ) := 9*J^2 + smoothFee k J

lemma moveFee_pos (k : ℕ) (hj : 1 ≤ J) : 0 < moveFee k J := by
  have ht := zero_lt_one.trans_le hj
  unfold moveFee smoothFee
  positivity

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma Season.square_move (s : Season k a J T) (h : Span T X p) (f : Form N k χ a)
    (hc : p.Coprime N) (hl : 0 < l) (hu : l ≤ T) (hv : 1/l ≤ T)
    (hd : 0 < d) (he : (↑(d*(N*d):ℕ):ℝ) ≤ T) (hpd : p.Coprime d)
    (hr : r.Coprime (N*d)) (c : ℕ) :
    ‖diag k a p X ((↑(c*r*(p*r):ℕ):ℝ)/d+(l-1/l)/X) - χ p * response k l *
       pulled k a p (2*T^84) ((c:ℝ)/d)‖ ≤ moveFee k J / T := by
  have hD := Nat.mul_pos hd (Nat.mul_pos f.level hd)
  obtain ⟨B,h₁,h₂,hB⟩ := h.point hD he
  obtain ⟨q,hq,hb,hb',hz,hz',ha⟩ := s.supply h h₁ h₂ (l/(p*X))
    ((1/l)/X-(↑(c*r*(p*r):ℕ):ℝ)/d)
  have hdq := MaassReduction.Harcos.Crt.prime_coprime hq hD (large_prime h.one he hb)
  obtain ⟨u,v,hM⟩ := square_start hd f.level h.pos hpd hc hdq hr c
  have hmain := (s.apply_move h f hc hl hu hv hq hb hb' ha he (dvd_mul_right _ _) hM).2
  have ht := h.tp
  have hnear := s.env.energy.smooth s.env.one h.pos (show 0 < 2*T^84 by positivity) h.one hz hz'
    (show 2*scale (q*(d*(N*d))) (p*X) = (q/B)^2*(2*T^84) by rw [hB];ring) (-(c/d:ℝ))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hmain ?_).trans_eq
    (show 9*J^2/T+smoothFee k J/T = moveFee k J/T by rw [moveFee,add_div]))
  rw [← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (char_bd χ p k hl)).trans ?_
  rw [pulled,pulled,← map_sub,Complex.norm_conj]
  exact hnear

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {F : ℝ → ℂ} {C D s X Y T : ℝ}

lemma dyadic_step (hd : 0 < D) (he : C + D/2^s = D)
    (h : ∀ x ≥ T, ∀ y : ℝ, x ≤ y → y ≤ 2*x → ‖F x - F y‖ ≤ C/x^s)
    (hx : 0 < X) (ht : T ≤ X) (hy : X ≤ Y) (n : ℕ) (hu : Y ≤ 2^n*X) :
    ‖F X - F Y‖ ≤ D/X^s := by
  have hc : C ≤ D := le_trans (le_add_of_nonneg_right (by positivity)) he.le
  induction n generalizing X with
  | zero =>
    rw [pow_zero,one_mul] at hu
    rw [← le_antisymm hy hu,sub_self,norm_zero]
    positivity
  | succ n ih =>
    have hl : X ≤ 2*X := by linarith
    by_cases h₂ : Y ≤ 2*X
    · exact (h X ht Y hy h₂).trans (div_le_div_of_nonneg_right hc (by positivity))
    rw [pow_succ,mul_assoc] at hu
    have hv := ih (by positivity) (ht.trans hl) (le_of_not_ge h₂) hu
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (h X ht (2*X) hl le_rfl) hv).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx.le,← div_div,← add_div,he]

lemma dyadic_cauchy (hs : 0 < s) (hc : 0 < C)
    (h : ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → y ≤ 2*x → ‖F x - F y‖ ≤ C/x^s) :
    ∃ M : ℂ, Tendsto F atTop (𝓝 M) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have hp : 1 < (2:ℝ)^s := Real.one_lt_rpow (by norm_num) hs
  let D := C/(1-1/(2:ℝ)^s)
  have hq : 0 < 1-1/(2:ℝ)^s := sub_pos.mpr ((div_lt_one (by positivity)).mpr hp)
  have hd : 0 < D := div_pos hc hq
  have he : C + D/2^s = D := by
    have hh : D*(1-1/2^s) = C := div_mul_cancel₀ C hq.ne'
    rw [mul_sub,mul_one,← mul_div_assoc,mul_one] at hh
    linarith only [hh]
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  obtain ⟨X,hx,ht,heX⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop T).and
    ((tendsto_rpow_atTop hs).eventually_gt_atTop (2*D/ε)))).exists
  have hδ : 2*(D/X^s) < ε := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε,mul_comm _ ε] at heX
    exact heX
  have hh (Y : ℝ) (hY : X ≤ Y) : dist (F X) (F Y) ≤ D/X^s := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Y/X) (by norm_num : (1:ℝ) < 2)
    rw [dist_eq_norm]
    exact dyadic_step hd he hT hx ht hY n ((div_lt_iff₀ hx).mp hn).le
  refine ⟨F '' Set.Ici X,?_,?_⟩
  · exact mem_map.mpr (mem_of_superset (eventually_ge_atTop X) fun t ht => ⟨t,ht,rfl⟩)
  rintro _ ⟨Y,hY,rfl⟩ _ ⟨Z,hZ,rfl⟩
  exact (dist_triangle_left _ _ (F X)).trans_lt
    ((add_le_add (hh Y hY) (hh Z hZ)).trans_lt (by rwa [← two_mul]))


lemma dyadic_bound (hs : 0 < s) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ F : ℝ → ℂ, ∀ X : ℝ, 0 < X →
      (∀ x ≥ X, ∀ y : ℝ, x ≤ y → y ≤ 2*x → ‖F x - F y‖ ≤ C/x^s) →
      Tendsto F atTop (𝓝 (limUnder atTop F)) ∧
      ‖F X - limUnder atTop F‖ ≤ D/X^s := by
  have hp : 1 < (2:ℝ)^s := Real.one_lt_rpow (by norm_num) hs
  let D := C/(1-1/(2:ℝ)^s)
  have hq : 0 < 1-1/(2:ℝ)^s := sub_pos.mpr ((div_lt_one (by positivity)).mpr hp)
  have hd : 0 < D := div_pos hc hq
  have he : C + D/2^s = D := by
    have hh : D*(1-1/2^s) = C := div_mul_cancel₀ C hq.ne'
    rw [mul_sub,mul_one,← mul_div_assoc,mul_one] at hh
    linarith only [hh]
  refine ⟨D,hd,fun F X hx h => ?_⟩
  obtain ⟨M,hM⟩ := dyadic_cauchy (F:=F) hs hc (eventually_atTop.mpr ⟨X,h⟩)
  rw [hM.limUnder_eq]
  refine ⟨hM,le_of_tendsto ((hM.const_sub _).norm) ?_⟩
  filter_upwards [eventually_ge_atTop X] with Y hy
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Y/X) (by norm_num : (1:ℝ) < 2)
  exact dyadic_step hd he h hx le_rfl hy n ((div_lt_iff₀ hx).mp hn).le

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k p q d L b c u v r w : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T X Y Z l J B : ℝ}


def size (X : ℝ) := X^(1/400:ℝ)

def mass (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (t : ℝ) :=
  limUnder atTop fun X : ℝ => diag k a p X t

lemma size_top : Tendsto size atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/400)

lemma size_mono (hx : 0 ≤ X) (h : X ≤ Y) : size X ≤ size Y :=
  Real.rpow_le_rpow hx h (by norm_num)

set_option maxRecDepth 4096 in
lemma size_pow (hx : 0 ≤ X) : size X ^ 400 = X := by
  rw [size,← Real.rpow_mul_natCast hx,Nat.cast_ofNat,show (1:ℝ)/400*400 = 1 by norm_num,
    Real.rpow_one]

set_option maxRecDepth 4096 in
lemma Season.frame (s : Season k a J (size X)) (hx : 0 < X) (hp : 0 < p)
    (hs : (p:ℝ) ≤ size X) (hy : X ≤ Y) (hu : Y ≤ 2*X) : Span (size X) Y p :=
  ⟨s.big,hp,hs,by rwa [size_pow hx.le],by rwa [size_pow hx.le]⟩

lemma tone_shift (n : ℕ) (x : ℝ) (z : ℤ) : tone n (x+z) = tone n x := by
  rw [tone_add,tone,tone,Complex.ofReal_intCast,show 2*(π:ℂ)*Complex.I*n*z =
    (↑((n:ℤ)*z):ℂ)*(2*π*Complex.I) by push_cast;ring,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma diag_shift (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (X x : ℝ) (z : ℤ) :
    diag k a p X (x+z) = diag k a p X x := by
  simp only [diag,packet,beat,tone_shift]

lemma diag_eq (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (X : ℝ) (hd : 0 < d) (h : b ≡ c [MOD d]) :
    diag k a p X (b/d) = diag k a p X (c/d) := by
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp h
  have he : (c:ℝ)-b = d*z := by exact_mod_cast hz
  have ht : (c:ℝ)/d = b/d+z := by
    rw [div_add' _ _ _ (by positivity)]
    congr 1
    linarith only [he]
  rw [ht,diag_shift]

lemma Season.fixed_move (s : Season k a J T) (h : Span T X p) (f : Form N k χ a)
    (hc : p.Coprime N) (hd : 0 < d) (he : (↑(d*(N*d):ℕ):ℝ) ≤ T)
    (hpd : p.Coprime d) (c : ℕ) :
    ‖diag k a p X ((↑(c*p:ℕ):ℝ)/d) - χ p * pulled k a p (2*T^84) ((c:ℝ)/d)‖ ≤
       moveFee k J / T := by
  have ht := s.square_move h f hc one_pos h.one (by rw [div_one];exact h.one)
    hd he hpd (Nat.coprime_one_left _) c
  simpa only [mul_one,div_one,sub_self,zero_div,add_zero,response_one] using ht

set_option maxRecDepth 4096 in
lemma Season.osc (s : Season k a J (size X)) (hx : 0 < X) (hp : 0 < p)
    (hs : (p:ℝ) ≤ size X) (f : Form N k χ a) (hc : p.Coprime N)
    (hd : 0 < d) (he : (↑(d*(N*d):ℕ):ℝ) ≤ size X) (hpd : p.Coprime d)
    (b : ℕ) (hy : X ≤ Y) (hu : Y ≤ 2*X) :
    ‖diag k a p X (b/d) - diag k a p Y (b/d)‖ ≤ 2*moveFee k J / size X := by
  obtain ⟨c,heq⟩ := solve_right hd hpd b
  have h₁ := s.fixed_move (s.frame hx hp hs le_rfl (by linarith)) f hc hd he hpd c
  have h₂ := s.fixed_move (s.frame hx hp hs hy hu) f hc hd he hpd c
  rw [diag_eq k a p X hd heq] at h₁
  rw [diag_eq k a p Y hd heq,norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k p q d L b c u v r w : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T X Y Z l J B : ℝ}


def Rapid (N k : ℕ) (a : ℕ → ℂ) (D X : ℝ) := ∀ p d : ℕ, 0 < p → (p:ℝ) ≤ size X →
    p.Coprime N → 0 < d → (↑(d*(N*d):ℕ):ℝ) ≤ size X → p.Coprime d →
    ∀ b : ℕ, Tendsto (fun Y => diag k a p Y (b/d)) atTop (𝓝 (mass k a p (b/d))) ∧
      ‖diag k a p X (b/d) - mass k a p (b/d)‖ ≤ D/size X

set_option maxRecDepth 4096 in
theorem rapid (f : Form N k χ a) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X in atTop, Rapid N k a D X := by
  obtain ⟨J,hj,h⟩ := season f.wave
  obtain ⟨D,hD,hfee⟩ := dyadic_bound (by norm_num : (0:ℝ) < 1/400)
    (mul_pos (by norm_num : (0:ℝ) < 2) (moveFee_pos k hj))
  refine ⟨D,hD,?_⟩
  obtain ⟨B,hB⟩ := eventually_atTop.mp (size_top.eventually h)
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop 0] with X hu hx p d hp hs hc hd he hpd b
  refine hfee (fun Y => diag k a p Y (b/d)) X hx ?_
  intro Y hy Z hz hz'
  have ht := size_mono hx.le hy
  exact (hB Y (hu.trans hy)).osc (hx.trans_le hy) hp (hs.trans ht) f hc hd (he.trans ht) hpd b hz hz'

theorem to_mass (f : Form N k χ a) (hp : 0 < p) (hc : p.Coprime N) (hd : 0 < d)
    (hpd : p.Coprime d) (b : ℕ) :
    Tendsto (fun X => diag k a p X (b/d)) atTop (𝓝 (mass k a p (b/d))) := by
  obtain ⟨D,_,ht⟩ := rapid f
  obtain ⟨X,h,hs,he⟩ := (ht.and ((size_top.eventually_ge_atTop p).and
    (size_top.eventually_ge_atTop (↑(d*(N*d):ℕ))))).exists
  exact (h p d hp hs hc hd he hpd b).1

theorem to_wave (f : Form N k χ a) (hd : 0 < d) (b : ℕ) :
    Tendsto (fun X => wave k a X (b/d)) atTop (𝓝 (mass k a 1 (b/d))) :=
  to_mass f one_pos (Nat.coprime_one_left _) hd (Nat.coprime_one_left _) b

lemma mass_eq (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (hd : 0 < d) (h : b ≡ c [MOD d]) :
    mass k a p (b/d) = mass k a p (c/d) := by
  rw [mass,mass]
  exact congrArg (limUnder atTop) (funext fun X => diag_eq k a p X hd h)

lemma neg_residue (hd : 0 < d) (b : ℕ) :
    (↑(b*(d-1):ℕ):ℝ)/d = -((b:ℝ)/d) + ↑(b:ℤ) := by
  rw [Nat.cast_mul,Nat.cast_sub hd,Nat.cast_one,Int.cast_natCast]
  field_simp
  ring

lemma to_negative (f : Form N k χ a) (hp : 0 < p) (hc : p.Coprime N) (hd : 0 < d)
    (hpd : p.Coprime d) (b : ℕ) :
    Tendsto (fun X => diag k a p X (-(b/d))) atTop (𝓝 (mass k a p (-(b/d)))) := by
  have h := to_mass f hp hc hd hpd (b*(d-1))
  simp only [mass,neg_residue hd,diag_shift] at h
  exact h

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k p q d L b c u v r w : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T X Y Z l J B : ℝ}


def tilt (x : ℝ) := (√(x^2+4)+x)/2

lemma tilt_pos (x : ℝ) : 0 < tilt x := by
  have h : |x| < √(x^2+4) := (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs];linarith)
  unfold tilt
  linarith only [neg_le_abs x,h]

lemma tilt_rec (x : ℝ) : 1/tilt x = tilt (-x) := by
  rw [div_eq_iff (tilt_pos x).ne',tilt,tilt,neg_sq]
  have h := Real.sq_sqrt (show 0 ≤ x^2+4 by positivity)
  linarith only [h]

lemma tilt_diff (x : ℝ) : tilt x - 1/tilt x = x := by
  rw [tilt_rec,tilt,tilt,neg_sq];ring

lemma tilt_le (x : ℝ) : tilt x ≤ |x|+1 := by
  have h : √(x^2+4) ≤ |x|+2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [sq_abs x,abs_nonneg x]⟩
  unfold tilt
  linarith only [le_abs_self x,h]

def shape (k : ℕ) (x : ℝ) := response k (tilt x)

lemma shape_bd (k : ℕ) (x : ℝ) : ‖shape k x‖ ≤ 1 := response_bd k (tilt_pos x)

set_option maxRecDepth 4096 in
lemma Season.tilted (s : Season k a J T) (h : Span T X 1) (f : Form N k χ a)
    (hd : 0 < d) (he : (↑(d*(N*d):ℕ):ℝ) ≤ T) (b : ℕ) {x : ℝ} (hx : |x|+1 ≤ T) :
    ‖wave k a X (b/d+x/X) - shape k x * wave k a X (b/d)‖ ≤ 2*moveFee k J/T := by
  have hu := (tilt_le x).trans hx
  have hv : 1/tilt x ≤ T := by rw [tilt_rec];exact (tilt_le _).trans (by rwa [abs_neg])
  have ha := s.square_move h f (Nat.coprime_one_left _) (tilt_pos x) hu hv hd he
    (Nat.coprime_one_left _) (Nat.coprime_one_left _) b
  have hb := s.fixed_move h f (Nat.coprime_one_left _) hd he (Nat.coprime_one_left _) b
  simp only [mul_one,Nat.cast_one,map_one,one_mul,tilt_diff] at ha hb
  rw [norm_sub_rev] at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ha ?_).trans_eq
    (show moveFee k J/T+moveFee k J/T = 2*moveFee k J/T by ring))
  rw [shape,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (shape_bd k x)).trans hb

def Tilted (N k : ℕ) (a : ℕ → ℂ) (D X : ℝ) := ∀ d : ℕ, 0 < d →
    (↑(d*(N*d):ℕ):ℝ) ≤ size X → ∀ b : ℕ, ∀ x : ℝ, |x|+1 ≤ size X →
    ‖wave k a X (b/d+x/X) - shape k x * mass k a 1 (b/d)‖ ≤ D/size X

set_option maxRecDepth 4096 in
theorem tilted (f : Form N k χ a) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X in atTop, Tilted N k a D X := by
  obtain ⟨J,hj,h⟩ := season f.wave
  obtain ⟨D,hD,h'⟩ := rapid f
  have hh := moveFee_pos k hj
  refine ⟨2*moveFee k J+D,by positivity,?_⟩
  filter_upwards [size_top.eventually h,h',eventually_gt_atTop 0] with X s hX hx d hd he b x hu
  have ht : (↑(1:ℕ):ℝ) ≤ size X := by rw [Nat.cast_one];linarith only [s.big]
  have hs := s.frame hx one_pos ht le_rfl (by linarith)
  have hm := (hX 1 d one_pos ht (Nat.coprime_one_left _) hd he (Nat.coprime_one_left _) b).2
  rw [add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (s.tilted hs f hd he b hu) ?_)
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (shape_bd k x)).trans hm

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k p q d L b c u v r w : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T X Y Z l J B : ℝ}


lemma agree {U V : ℝ → ℂ} {F G : ℂ} {C : ℝ} (hU : Tendsto U atTop (𝓝 F))
    (hV : Tendsto V atTop (𝓝 G)) (h : ∀ᶠ X in atTop, ‖U X-V X‖ ≤ C/size X) : F = G :=
  sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto (hU.sub hV).norm
    ((tendsto_const_nhds (x := C)).div_atTop size_top) h))

lemma conj_limit {U : ℝ → ℂ} {F : ℂ} (hU : Tendsto U atTop (𝓝 F)) :
    Tendsto (fun X => conj (U X)) atTop (𝓝 (conj F)) :=
  (Complex.continuous_conj.tendsto F).comp hU

lemma second_time : Tendsto (fun X => 2*size X^84) atTop atTop :=
  ((tendsto_pow_atTop (by decide : 84 ≠ 0)).comp size_top).const_mul_atTop (by norm_num)

set_option maxRecDepth 4096 in
theorem reciprocity (f : Form N k χ a) (hp : 0 < p) (hc : p.Coprime N)
    (hd : 0 < d) (hpd : p.Coprime d) (c : ℕ) :
    mass k a p (↑(c*p:ℕ)/d) = χ p * conj (mass k a p (-(c/d))) := by
  obtain ⟨J,hj,h⟩ := season f.wave
  refine agree (C:=moveFee k J) (to_mass f hp hc hd hpd (c*p))
    (((conj_limit (to_negative f hp hc hd hpd c)).comp second_time).const_mul (χ p)) ?_
  filter_upwards [size_top.eventually h,eventually_gt_atTop 0,size_top.eventually_ge_atTop p,
    size_top.eventually_ge_atTop (↑(d*(N*d):ℕ))] with X s hx hs he
  exact s.fixed_move (s.frame hx hp hs le_rfl (by linarith)) f hc hd he hpd c

set_option maxRecDepth 4096 in
theorem square_mass (f : Form N k χ a) (hd : 0 < d)
    (hr : r.Coprime (N*d)) (c : ℕ) :
    mass k a 1 (↑(c*r*r:ℕ)/d) = mass k a 1 (c/d) := by
  obtain ⟨J,hj,h⟩ := season f.wave
  refine agree (C:=moveFee k J) (to_wave f hd (c*r*r)) ((to_wave f hd c).comp second_time) ?_
  filter_upwards [size_top.eventually h,eventually_gt_atTop 0,
    size_top.eventually_ge_atTop (↑(d*(N*d):ℕ))] with X s hx he
  have ht : (↑(1:ℕ):ℝ) ≤ size X := by rw [Nat.cast_one];linarith only [s.big]
  have hh := s.frame hx one_pos ht le_rfl (by linarith)
  have H := s.square_move hh f (Nat.coprime_one_left _) one_pos hh.one (by rw [div_one];exact hh.one)
    hd he (Nat.coprime_one_left _) hr c
  simpa only [one_mul,div_one,sub_self,zero_div,add_zero,Nat.cast_one,map_one,
    response_one,pull_one,wave,Function.comp_apply] using H

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k p q d L b c u v r w : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T X Y Z l J B : ℝ}


lemma flexible {U V : ℝ → ℂ} {F G : ℂ} {C : ℝ}
    (hU : Tendsto U atTop (𝓝 F)) (hV : Tendsto V atTop (𝓝 G))
    (h : ∀ᶠ X in atTop, ∃ Y : ℝ, size X ≤ Y ∧ ‖U X-V Y‖ ≤ C/size X) : F = G := by
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε he
  rw [zero_add]
  have hε : 0 < ε/3 := by positivity
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hV) _ hε)
  have hc := (tendsto_const_nhds (x := C)).div_atTop size_top
  obtain ⟨X,hX,h₁,h₂,h₃⟩ := (h.and ((size_top.eventually_ge_atTop X₀).and
    ((hc.eventually (gt_mem_nhds hε)).and ((Metric.tendsto_nhds.mp hU) _ hε)))).exists
  obtain ⟨Y,hy,ht⟩ := hX
  rw [← dist_eq_norm] at ht
  rw [dist_comm] at h₃
  have h₄ := hX₀ Y (h₁.trans hy)
  have h₅ : dist (U X) (V Y) < ε/3 := ht.trans_lt h₂
  exact (dist_triangle _ (U X) _).trans ((add_le_add le_rfl (dist_triangle _ (V Y) _)).trans
    (by linarith only [h₃,h₄,h₅]))

set_option maxRecDepth 4096 in
lemma Season.unit_move (s : Season k a J T) (h : Span T X 1) (f : Form N k χ a)
    (hd : 0 < d) (hs : (↑(d*(N*d):ℕ):ℝ) ≤ T) (hb : b.Coprime d) (hw : w.Coprime d)
    (he : 1 ≡ w [MOD N.gcd d]) (hc : c*w ≡ b [MOD d]) :
    ∃ Y : ℝ, T ≤ Y ∧ ‖wave k a X (b/d) - wave k a Y (c/d)‖ ≤ 9*J^2/T := by
  obtain ⟨q,hq,hq',hq'',_,_,ha⟩ := s.supply h le_rfl (pow_le_pow_right₀ h.one
    (by decide : 240 ≤ 243)) (1/(↑(1:ℕ)*X)) ((1/1)/X-(b/d:ℝ))
  have hdq := large_prime h.one hs hq'
  have hdq' : d < q := (Nat.le_mul_of_pos_right d (Nat.mul_pos f.level hd)).trans_lt hdq
  have hnq := ((Nat.le_mul_of_pos_right N hd).trans
    (Nat.le_mul_of_pos_left (N*d) hd)).trans_lt hdq
  obtain ⟨L,hl,hN,hL,u,v,hM⟩ := unit_start hd f.level hq hdq' hnq hb hw he hc
  have ht := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.mul_le_mul_left d hL)).trans hs
  obtain ⟨hy,hmain⟩ := s.apply_move h f (Nat.coprime_one_left _) one_pos h.one
    (by rw [div_one];exact h.one) hq hq' hq'' ha ht hN hM
  have hy' := (le_self_pow₀ h.one (by decide : 78 ≠ 0)).trans hy
  refine ⟨2*scale (q*(d*L)) (↑(1:ℕ)*X),
    hy'.trans (le_mul_of_one_le_left (h.tp.trans_le hy').le (by norm_num)),?_⟩
  simpa only [one_mul,div_one,sub_self,zero_div,add_zero,Nat.cast_one,map_one,
    response_one,pull_one,wave] using hmain

set_option maxRecDepth 4096 in
theorem unit_mass (f : Form N k χ a) (hd : 0 < d) (hb : b.Coprime d) (hw : w.Coprime d)
    (he : 1 ≡ w [MOD N.gcd d]) (hc : c*w ≡ b [MOD d]) :
    mass k a 1 (b/d) = mass k a 1 (c/d) := by
  obtain ⟨J,_,h⟩ := season f.wave
  refine flexible (C:=9*J^2) (to_wave f hd b) (to_wave f hd c) ?_
  filter_upwards [size_top.eventually h,eventually_gt_atTop 0,
    size_top.eventually_ge_atTop (↑(d*(N*d):ℕ))] with X s hx hs
  have ht : (↑(1:ℕ):ℝ) ≤ size X := by rw [Nat.cast_one];linarith only [s.big]
  exact s.unit_move (s.frame hx one_pos ht le_rfl (by linarith)) f hd hs hb hw he hc

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k p q d L b c u v r w : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T X Y Z l J B : ℝ}


def density (k : ℕ) (X : ℝ) (n : ℕ) := Real.exp (-(4*π*n/X)) / X^k

def raw (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (X x : ℝ) (n : ℕ) :=
  a (p*n) * conj (a n) * tone n x * (density k X n : ℂ)

def root (k p : ℕ) := ((p:ℝ)^((k:ℝ)/2):ℝ)

lemma Energy.raw_sum (h : Energy k a J) (hp : 0 < p) (hx : 0 < X) (x : ℝ) :
    HasSum (raw k a p X x) ((root k p:ℂ) * diag k a p X x) := by
  have h₀ : (↑((p:ℝ)^((k:ℝ)/2)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h₁ : (↑(X^k):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he : raw k a p X x = fun n => (root k p:ℂ)*beat k a p (p*X) X x n := by
    funext n
    rw [beat_main hp hx,raw,density,root,Complex.ofReal_mul,Complex.ofReal_div]
    field_simp
  rw [he]
  exact (h.sums hp hx x).mul_left _

lemma tone_neg (n : ℕ) (x : ℝ) : tone n (-x) = conj (tone n x) := by
  simpa [show tone n 0 = 1 by simp [tone]] using tone_sub n 0 x

lemma density_scale (hp : 0 < p) (hx : 0 < X) (k n : ℕ) :
    density k (X/p) n = (p:ℝ)^k*density k X (p*n) := by
  rw [density,density,Nat.cast_mul,div_pow,
    show 4*π*n/(X/p) = 4*π*(p*n)/X by field_simp]
  field_simp

variable {n : ℕ}

lemma raw_outer (f : Form N k χ a) (hp : p.Prime) (hn : ¬ p ∣ n) (X x : ℝ) :
    a p*raw k a 1 X x n - raw k a p X x n = 0 := by
  rw [raw,raw,one_mul,f.mul _ _ (hp.coprime_iff_not_dvd.mpr hn)]
  ring

lemma raw_inner (f : Form N k χ a) (hp : p.Prime) (hx : 0 < X) (n : ℕ) (x : ℝ) :
    a p*raw k a 1 X x (p*n) - raw k a p X x (p*n) =
      χ p / (p:ℂ) * conj (raw k a p (X/p) (-(p*x)) n) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [raw,f.zero]
  have hp' := hp.pos
  have hc : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm := f.at_prime hp (Nat.mul_pos hp' hn)
  rw [if_pos (dvd_mul_right p n),Nat.mul_div_cancel_left _ hp'] at hm
  have he : (p:ℂ)^k = (p:ℂ)^(k-1)*p := by
    rw [← pow_succ,Nat.sub_add_cancel (by have := f.weight;omega : 1 ≤ k)]
  rw [raw,raw,raw,one_mul,← mul_assoc,← mul_assoc,← mul_assoc,hm,
    density_scale hp' hx,tone_neg,tone_mul,map_mul,map_mul,map_mul,starRingEnd_self_apply,
    starRingEnd_self_apply,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,he]
  field_simp
  ring

lemma hecke_sum (f : Form N k χ a) (hp : p.Prime) (hx : 0 < X) (x : ℝ) :
    a p*wave k a X x = (root k p:ℂ)*(diag k a p X x +
      χ p/(p:ℂ) * conj (diag k a p (X/p) (-(p*x)))) := by
  obtain ⟨J,_,h⟩ := energy f.wave
  have hp' := hp.pos
  have h₁ := (h.raw_sum one_pos hx x).mul_left (a p)
  rw [show root k 1 = 1 by simp [root],Complex.ofReal_one,one_mul] at h₁
  have h₂ := h.raw_sum hp' hx x
  have h₃ := (h.raw_sum hp' (by positivity : 0 < X/p) (-(p*x))).map
    (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
  have hi : Function.Injective (fun n : ℕ => p*n) := fun _ _ eq => Nat.eq_of_mul_eq_mul_left hp' eq
  have hd := h₁.sub h₂
  let g := fun n => a p * raw k a 1 X x n - raw k a p X x n
  have ht : ∀ n ∉ Set.range (fun n => p*n), g n = 0 := by
    intro n hn
    exact raw_outer f hp (fun ⟨m,hm⟩ => hn ⟨m,hm.symm⟩) _ _
  have hh := (hi.hasSum_iff ht).mpr hd
  have he : g ∘ (fun n : ℕ => p*n) =
      fun n => χ p/(p:ℂ) * conj (raw k a p (X/p) (-(p*x)) n) := funext fun n => raw_inner f hp hx n x
  rw [he] at hh
  have hu := hh.unique (h₃.mul_left (χ p/(p:ℂ)))
  change _ = χ p/(p:ℂ) * conj ((root k p:ℂ) * diag k a p (X/p) (-(p*x))) at hu
  rw [map_mul,Complex.conj_ofReal] at hu
  unfold wave
  linear_combination hu

end OGP.Model
end
end
