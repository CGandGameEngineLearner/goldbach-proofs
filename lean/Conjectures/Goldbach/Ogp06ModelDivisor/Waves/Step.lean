import Conjectures.Goldbach.Ogp06ModelDivisor.Dual.Supply

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

lemma log_step' (hn : 0 < n) :
    1 / ((n+1:ℕ):ℝ) ≤ log (n+1:ℕ) - log n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/(n+1:ℕ))
  rw [Real.log_div hp.ne' (by positivity)] at h
  refine le_trans (le_of_eq ?_) (show -((n:ℝ)/(n+1:ℕ)-1) ≤ _ by linarith)
  push_cast
  field_simp
  ring

lemma log_step_gap (hn : 0 < n) :
    |log (n+1:ℕ) - log n - 1 / ((n+1:ℕ):ℝ)| ≤ 1 / (n:ℝ)^2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (log_step' hn))]
  refine (sub_le_sub (log_step hn).2 (le_refl _)).trans ?_
  push_cast
  field_simp
  nlinarith

lemma harmonic (ha : 0 < a) (hb : a ≤ b) :
    ∑ n ∈ Ioc a (b-1), 1/(n:ℝ) ≤ 2 * log b := by
  have hl := Real.log_nonneg (show 1 ≤ (a:ℝ) by exact_mod_cast ha)
  have ht : Ioc a (b-1) ⊆ Ico a b := by intro i hi;rw [mem_Ioc] at hi;rw [mem_Ico];omega
  refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_self (log b) hl)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [← sum_Ico_sub (fun n : ℕ => log n) hb,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn := ha.trans_le (mem_Ico.mp hn).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_step' hn) (by norm_num : (0:ℝ) ≤ 2))
  push_cast;field_simp
  linarith [show 1 ≤ (n:ℝ) by exact_mod_cast hn]

lemma square_tail (ha : 0 < a) (hb : a ≤ b) :
    ∑ n ∈ Ico a b, 1/(n:ℝ)^2 ≤ 2/(a:ℝ) := by
  have he := sum_Ico_sub (fun n : ℕ => -(2/(n:ℝ))) hb
  refine le_trans ?_ (le_trans he.le (by linarith [show 0 ≤ 2/(b:ℝ) by positivity]))
  refine sum_le_sum fun n hn => ?_
  have hn := ha.trans_le (mem_Ico.mp hn).1
  push_cast;field_simp
  nlinarith [show 1 ≤ (n:ℝ) by exact_mod_cast hn]

lemma shift_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ i ∈ Ioc a b, f i = ∑ i ∈ Ico a b, f (i+1) := by
  rw [show Ioc a b = Ico (a+1) (b+1) by ext;rw [mem_Ioc,mem_Ico];omega,← sum_Ico_add]
  exact sum_congr rfl fun _ _ => by rw [add_comm]

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

def Partial (f : ℕ → ℂ) (a b : ℕ) (E : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ‖∑ i ∈ range (x+1), f i‖ ≤ x * E

def Gentle (g : ℕ → ℂ) (a : ℕ) (K : ℝ) : Prop :=
  ∀ n : ℕ, a ≤ n → ‖g n‖ ≤ 1 ∧ ‖g (n+1) - g n‖ ≤ K/n

lemma phase_gentle (ha : 0 < a) (t : ℝ) : Gentle (phase t) a |t| :=
  fun _ hn => ⟨(phase_unit _ (ha.trans_le hn)).le,phase_step (ha.trans_le hn) _⟩

lemma plain_gentle (a : ℕ) : Gentle (fun _ => 1) a 1 :=
  fun n _ => by simp

lemma log_gentle (ha : 0 < a) (hl : 1 ≤ log a) : Gentle invlog a 1 := by
  intro n hn
  have he := hl.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr hn))
  exact ⟨invlog_bd he,invlog_step (ha.trans_le hn) he⟩

lemma gentle_step (hg : Gentle g a K) (ha : 0 < a) (hn : a ≤ n) :
    ‖g (n+1)/(n+1:ℕ) - g n/n‖ ≤ (K+1)/(n:ℝ)^2 := by
  obtain ⟨h,h'⟩ := hg n hn
  have hp := ha.trans_le hn
  have hK := nonneg_of_mul_nonneg_left
    (show 0 ≤ K*(n:ℝ)⁻¹ by rw [← div_eq_mul_inv];exact (norm_nonneg _).trans h') (by positivity)
  have hz : (n:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hz' : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [show g (n+1)/(n+1:ℕ) - g n/n = (g (n+1)-g n)/n -
    g (n+1)/((n:ℂ)*(n+1:ℕ)) by push_cast;field_simp;ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  have hb := (hg (n+1) (by omega)).1
  rw [add_div,sq,← div_div K]
  exact add_le_add (div_le_div_of_nonneg_right h' (by positivity))
    (div_le_div₀ zero_le_one hb (by positivity) (by gcongr;simp))

lemma weighted_abel (hf : Partial f a b E) (hg : Gentle g a K) (ha : 0 < a)
    (hab : a ≤ b) (he : 0 ≤ E) (hk : 0 ≤ K) :
    ‖∑ n ∈ Ioc a b, f n * g n / n‖ ≤ (2+(K+1)*(2*log b))*E := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast ha.trans_le hab)
  rcases hab.eq_or_lt with rfl|hb
  · rw [Ioc_self,sum_empty,norm_zero];positivity
  let w (n : ℕ) := g n/n
  have hw {n m : ℕ} (hn : n ∈ Icc a b) (hm : n ≤ m) :
      ‖w m * ∑ i ∈ range (n+1), f i‖ ≤ E := by
    have hu := (mem_Icc.mp hn).1.trans hm
    have ht := ha.trans_le hu
    dsimp only [w]
    rw [norm_mul,norm_div,Complex.norm_natCast]
    refine (mul_le_mul (div_le_div_of_nonneg_right (hg _ hu).1 (by positivity))
      ((hf n hn).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) he))
      (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have hd (n : ℕ) (hn : n ∈ Ioc a (b-1)) :
      ‖(w (n+1)-w n) * ∑ i ∈ range (n+1), f i‖ ≤ (K+1)*E*(1/n) := by
    obtain ⟨hn,hb⟩ := mem_Ioc.mp hn
    have hp := ha.trans hn
    rw [norm_mul]
    refine (mul_le_mul (gentle_step hg ha hn.le) (hf n (mem_Icc.mpr ⟨hn.le,by omega⟩))
      (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h := sum_Ioc_by_parts w f hb
  simp only [smul_eq_mul] at h
  simp_rw [mul_div_assoc,mul_comm (f _) (_ / _)]
  rw [h]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hw (mem_Icc.mpr ⟨hb.le,le_rfl⟩) le_rfl)
      (hw (mem_Icc.mpr ⟨le_rfl,hb.le⟩) (Nat.le_succ _))))
    ((norm_sum_le _ _).trans (sum_le_sum hd))).trans ?_)
  rw [← mul_sum]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic ha hb.le)
    (by positivity : 0 ≤ (K+1)*E))).trans_eq (by ring)

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

def pweight (p : ℕ) := log p / p

def testing (f : ℕ → ℂ) (S : Finset ℕ) := ∑ p ∈ S, (pweight p:ℂ)*f p

lemma test_interval (f : ℕ → ℂ) (X Y : ℝ) :
    testing f (band X Y) = ∑ n ∈ Ioc ⌊X⌋₊ ⌊Y⌋₊, Pairs.pl n * f n / n := by
  rw [testing,band,window,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n.Prime <;> simp [hn,Pairs.pl,pweight];ring

lemma test_recip (f : ℕ → ℂ) (X Y : ℝ) :
    (∑ p ∈ band X Y, f p / p) =
    ∑ n ∈ Ioc ⌊X⌋₊ ⌊Y⌋₊, (Pairs.pl n * f n) * invlog n / n := by
  rw [band,window,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n.Prime
  · have hc : (log n:ℂ) ≠ 0 := by
      exact_mod_cast (Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn.one_lt)).ne'
    simp only [Pairs.pl,ite_eq_left hn,invlog]
    field_simp
  simp [hn,Pairs.pl]

def offPlain (n : ℕ) : ℂ := Pairs.pl n - (if n = 0 then 0 else 1)

lemma off_sum (N : ℕ) : ∑ n ∈ range (N+1), offPlain n =
    (∑ n ∈ range (N+1), Pairs.pl n) - N := by
  simp only [offPlain,sum_sub_distrib]
  congr 1
  rw [sum_range_succ']
  simp

lemma plain_sub (ha : 0 < ⌊X⌋₊) (Y t : ℝ) :
    testing (phase t) (band X Y) - (∑ n ∈ Ioc ⌊X⌋₊ ⌊Y⌋₊, phase t n / n) =
    ∑ n ∈ Ioc ⌊X⌋₊ ⌊Y⌋₊, offPlain n * phase t n / n := by
  rw [test_interval,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [offPlain,ite_eq_right (ha.trans (mem_Ioc.mp hn).1).ne',sub_mul,one_mul,sub_div]

lemma tw_abel (h : Partial (fun n => Pairs.pl n * f n) ⌊X⌋₊ ⌊Y⌋₊ E) (he : 0 ≤ E)
    (ha : 0 < ⌊X⌋₊) (hl : 1 ≤ log ⌊X⌋₊) (hb : X ≤ Y) :
    ‖testing f (band X Y)‖ ≤ (2+2*(2*log ⌊Y⌋₊))*E ∧
    ‖∑ p ∈ band X Y, f p / p‖ ≤ (2+2*(2*log ⌊Y⌋₊))*E := by
  rw [test_interval,test_recip,show (2:ℝ)+2*(2*log ⌊Y⌋₊) = 2+(1+1)*(2*log ⌊Y⌋₊) by ring]
  have hb' := Nat.floor_mono hb
  exact ⟨by simpa only [mul_one] using weighted_abel h (plain_gentle _) ha hb' he zero_le_one,
    weighted_abel h (log_gentle ha hl) ha hb' he zero_le_one⟩

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

def spin (t x : ℝ) : ℂ := Complex.exp (Complex.I * ((x*t:ℝ):ℂ))

lemma spin_norm (t x : ℝ) : ‖spin t x‖ = 1 := by
  rw [spin,Complex.norm_exp,Complex.I_mul_re,Complex.ofReal_im,neg_zero,Real.exp_zero]

lemma spin_sub (t x y : ℝ) : spin t (x-y) = spin t x * conj (spin t y) := by
  rw [spin,spin,spin,← Complex.exp_conj,← Complex.exp_add,sub_mul,Complex.ofReal_sub,
    map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1;ring

lemma spin_add (t x y : ℝ) : spin t (x+y) = spin t x * spin t y := by
  rw [spin,spin,spin,← Complex.exp_add,add_mul,Complex.ofReal_add,mul_add]

lemma spin_step (t x y : ℝ) :
    ‖spin t x - spin t y‖ ≤ |x-y| * |t| := by
  exact (exp_step _ _).trans_eq (by rw [← sub_mul,abs_mul])

lemma phase_spin (hn : 0 < n) (t : ℝ) : phase t n = spin t (log n) := phase_exp hn _

def osc (t x : ℝ) : ℂ := if t = 0 then (x:ℂ) else spin t x / (Complex.I * t)

lemma osc_diff (t x y : ℝ) : ‖osc t x - osc t y‖ ≤ |x-y| := by
  by_cases h : t = 0
  · simp [osc,h,← Complex.ofReal_sub]
  rw [osc,osc,ite_eq_right h,ite_eq_right h,← sub_div,norm_div,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (abs_pos.mpr h)]
  exact spin_step t x y

lemma osc_taylor (ht : |x-y| * |t| ≤ 1) :
    ‖osc t x - osc t y - spin t x * (x-y:ℝ)‖ ≤ |x-y|^2 * |t| := by
  by_cases h : t = 0
  · simp [osc,spin,h]
  let z := Complex.I * (((y-x)*t:ℝ):ℂ)
  have hz : ‖z‖ = |x-y| * |t| := by
    unfold z
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_sub_comm]
  have he : spin t x * Complex.exp z = spin t y := by
    rw [show Complex.exp z = spin t (y-x) from rfl,← spin_add,add_sub_cancel]
  have hc : Complex.I * (t:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
  have he' : osc t x - osc t y - spin t x * (x-y:ℝ) =
      -spin t x * (Complex.exp z - 1 - z)/(Complex.I*t) := by
    rw [osc,osc,ite_eq_right h,ite_eq_right h,← sub_div,div_sub' hc,neg_mul,
      mul_sub,mul_sub,he]
    unfold z
    push_cast
    ring
  rw [he',norm_div,norm_mul,norm_neg,spin_norm,one_mul,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (abs_pos.mpr h)]
  exact (Complex.norm_exp_sub_one_sub_id_le (hz.trans_le ht)).trans_eq (by rw [hz];ring)

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

lemma one_step (hn : 0 < n) (ht : |t| ≤ n) :
    ‖phase t (n+1) / (n+1:ℕ) - (osc t (log (n+1:ℕ)) - osc t (log n))‖ ≤
    (1+|t|)*(1/(n:ℝ)^2) := by
  let d := log (n+1:ℕ) - log n
  have hd : |d| ≤ 1/n := by rw [abs_of_nonneg (log_step hn).1];exact (log_step hn).2
  have hh := osc_taylor (t:=t) (x:=log (n+1:ℕ)) (y:=log n) ((mul_le_mul hd ht
    (abs_nonneg _) (by positivity)).trans_eq (one_div_mul_cancel (by positivity)))
  rw [phase_spin (Nat.succ_pos _),norm_sub_rev,add_mul,one_mul]
  rw [add_comm (1/(n:ℝ)^2)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hh.trans ?_) ?_)
  · rw [mul_comm |t|,show 1/(n:ℝ)^2 = (1/(n:ℝ))^2 by rw [div_pow,one_pow]]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd _) (abs_nonneg _)
  rw [div_eq_mul_inv,← mul_sub,norm_mul,spin_norm,one_mul,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,← one_div]
  exact log_step_gap hn

lemma grid_sum (ha : 0 < a) (hab : a ≤ b) (ht : |t| ≤ a) :
    ‖(∑ n ∈ Ioc a b, phase t n / n) - (osc t (log b)-osc t (log a))‖ ≤
    (1+|t|)*(2/(a:ℝ)) := by
  rw [shift_sum,← sum_Ico_sub (fun n : ℕ => osc t (log n)) hab,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (square_tail ha hab)
    (by positivity : 0 ≤ 1+|t|))
  rw [mul_sum]
  exact sum_le_sum fun n hn => one_step (ha.trans_le (mem_Ico.mp hn).1)
    (ht.trans (Nat.cast_le.mpr (mem_Ico.mp hn).1))

lemma osc_floor (h : 0 < ⌊exp x⌋₊) (t : ℝ) :
    ‖osc t (log ⌊exp x⌋₊) - osc t x‖ ≤ 1/(⌊exp x⌋₊:ℝ) := by
  have hx := Real.log_le_log (Nat.cast_pos.mpr h) (Nat.floor_le (Real.exp_pos x).le)
  have hy := Real.log_le_log (Real.exp_pos x) (Nat.lt_floor_add_one (exp x)).le
  rw [Real.log_exp] at hx hy
  refine (osc_diff _ _ _).trans ?_
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx)]
  have h' := (log_step h).2
  rw [Nat.cast_add,Nat.cast_one] at h'
  exact (sub_le_sub hy (le_refl _)).trans h'

lemma grid_error (ha : 0 < ⌊exp x⌋₊) (hab : x ≤ y) (ht : |t| ≤ ⌊exp x⌋₊) :
    ‖(∑ n ∈ Ioc ⌊exp x⌋₊ ⌊exp y⌋₊, phase t n / n) - (osc t y-osc t x)‖ ≤
    (4+2*|t|)/(⌊exp x⌋₊:ℝ) := by
  have hb := Nat.floor_mono (Real.exp_le_exp.mpr hab)
  have h₁ := (osc_floor (ha.trans_le hb) t).trans
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hb))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (grid_sum ha hb ht) (show _ ≤ 1/(⌊exp x⌋₊:ℝ)+1/(⌊exp x⌋₊:ℝ) from ?_)).trans_eq ?_)
  · rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add h₁ (osc_floor ha t))
  ring

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

def region (H : ℕ) (x y : ℝ) := log H ^ (49/100:ℝ) ≤ x ∧ x ≤ y ∧ exp y ≤ H

lemma region.le (h : region H x y) : ⌊exp x⌋₊ ≤ ⌊exp y⌋₊ :=
  Nat.floor_mono (Real.exp_le_exp.mpr h.2.1)

lemma region.top (h : region H x y) : ⌊exp y⌋₊ ≤ H :=
  Nat.cast_le.mp ((Nat.floor_le (Real.exp_pos y).le).trans h.2.2)

lemma floor_large (ha : 0 < α) (K : ℝ) :
    ∀ᶠ H : ℕ in atTop, log H ^ K ≤ (⌊sizeAt α H⌋₊:ℝ) := by
  filter_upwards [sizeAt_pow ha (max K 0+1),logs.eventually_ge_atTop 2] with H hh hl
  have h₁ : 1 ≤ log H := by linarith
  have ht := Real.one_le_rpow h₁ (le_max_right K 0)
  have hu := Real.rpow_le_rpow_of_exponent_le h₁ (le_max_left K 0)
  rw [Real.rpow_add_one (by linarith : log H ≠ 0)] at hh
  nlinarith [Nat.lt_floor_add_one (sizeAt α H)]

lemma bottom (K : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, log H ^ (49/100:ℝ) ≤ x →
    log H ^ K ≤ (⌊exp x⌋₊:ℝ) := by
  filter_upwards [floor_large (by norm_num : (0:ℝ)<49/100) K] with H h x hx
  exact h.trans (Nat.cast_le.mpr (Nat.floor_mono (Real.exp_le_exp.mpr hx)))

lemma region.log_bound (h : region H x y) (ha : 0 < ⌊exp x⌋₊) :
    log ⌊exp y⌋₊ ≤ log H :=
  Real.log_le_log (Nat.cast_pos.mpr (ha.trans_le h.le)) (Nat.cast_le.mpr h.top)

lemma log_upper (D : ℝ) :
    ∀ᶠ H : ℕ in atTop, log (H^2:ℕ) ^ D ≤ log H ^ (D+1) := by
  filter_upwards [logs.eventually_ge_atTop (2^D),logs.eventually_gt_atTop 0] with H hh hl
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hl.le,
    Real.rpow_add_one hl.ne',mul_comm]
  gcongr

structure Available (H : ℕ) (D : ℝ) : Prop where
  base : 36 ≤ log H
  low : ∀ x y, region H x y → 0 < ⌊exp x⌋₊ ∧ 1 ≤ log ⌊exp x⌋₊
  plain : ∀ x y, region H x y → Partial offPlain ⌊exp x⌋₊ ⌊exp y⌋₊ (log H ^ (-D))
  tw : ∀ x y, region H x y → ∀ Q : ℕ, 0 < Q → Q ≤ H → ∀ χ : DirichletCharacter ℂ Q,
    ∀ t : ℝ, |t| ≤ (H:ℝ)^4 → (χ ≠ 1 ∨ log H ^ (D+2) ≤ |t|) →
    Partial (fun n => Pairs.pl n * Pairs.tw χ t n) ⌊exp x⌋₊ ⌊exp y⌋₊ (log H ^ (-D))

lemma available (hd : 1 ≤ D) : ∀ᶠ H : ℕ in atTop, Available H D := by
  have ht : Tendsto (fun H : ℕ => H^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually (save_eventually hd),logs.eventually_ge_atTop 36,
    log_upper (D+1),log_upper (Pairs.price D),bottom (Pairs.price D+1),bottom 1,
    eventually_ge_atTop 1] with H hv hl ht hb hu hz hH
  have hl' : 0 < log H := by linarith
  have hh : H ≤ H^2 := Nat.le_self_pow (by decide) _
  have he : (log (H^2:ℕ))^(-D) ≤ log H ^ (-D) := by
    have hm := Real.log_le_log (Nat.cast_pos.mpr hH) (Nat.cast_le.mpr hh)
    rw [Real.rpow_neg (hl'.le.trans hm),Real.rpow_neg hl'.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hl'.le hm (by linarith))
  have h' (i : ℕ) : (i:ℝ) / log (H^2:ℕ)^D ≤ (i:ℝ) * log H ^ (-D) := by
    rw [div_eq_mul_inv,← Real.rpow_neg (log_nn _)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  refine ⟨hl,?_,?_,?_⟩
  · intro x y h
    have h₁ := hz x h.1
    rw [Real.rpow_one] at h₁
    have hp := hl'.trans_le h₁
    refine ⟨Nat.cast_pos.mp hp,?_⟩
    rw [Real.le_log_iff_exp_le hp]
    linarith [Real.exp_one_lt_d9]
  · intro x y h i hi
    obtain ⟨hi,h₁⟩ := mem_Icc.mp hi
    rw [off_sum]
    exact (hv.plain i (h₁.trans (h.top.trans hh))
      (hb.trans ((hu _ h.1).trans (Nat.cast_le.mpr hi)))).trans (h' i)
  intro x y h Q hq hq' χ t htt hc i hi
  obtain ⟨hi,h₁⟩ := mem_Icc.mp hi
  refine (hv.twist i Q (h₁.trans (h.top.trans hh))
    (hb.trans ((hu _ h.1).trans (Nat.cast_le.mpr hi))) hq (hq'.trans hh) χ t ?_ ?_).trans (h' i)
  · rw [Nat.cast_pow,← pow_mul];exact htt
  exact hc.imp_right (fun h => ht.trans (by ring_nf; ring_nf at h;exact h))

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

lemma wind_cost (hl : 36 ≤ L) (hd : 0 ≤ D) (ht : K ≤ L ^ D) (hk : 0 ≤ K)
    (hx : X ≤ L) : 2+(K+1)*(2*X) ≤ L^(D+2) := by
  have h₁ : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hc := Real.one_le_rpow h₁ hd
  rw [Real.rpow_add hp,Real.rpow_two]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤2)) (by positivity : 0 ≤ K+1))) ?_
  nlinarith only [mul_le_mul_of_nonneg_right (show K+1 ≤ 2*L^D by linarith)
    (show 0 ≤ 2*L by positivity),mul_le_mul_of_nonneg_left
    (show 4*L+2 ≤ L^2 by nlinarith) (show 0 ≤ L^D by positivity),hc]

def arena (x y : ℝ) := band (exp x) (exp y)

structure High (H : ℕ) (D : ℝ) : Prop where
  cancel : ∀ x y, region H x y → ∀ Q : ℕ, 0 < Q → Q ≤ H → ∀ χ : DirichletCharacter ℂ Q,
    ∀ t : ℝ, |t| ≤ (H:ℝ)^4 → (χ ≠ 1 ∨ log H ^ (D+5) ≤ |t|) →
    ‖testing (tw χ t) (arena x y)‖ ≤ log H ^ (-D) ∧
    ‖∑ p ∈ arena x y, tw χ t p / p‖ ≤ log H ^ (-D)

theorem high_cancel (hd : 1 ≤ D) : ∀ᶠ H : ℕ in atTop, High H D := by
  filter_upwards [available (show 1 ≤ D+3 by linarith)] with H h
  refine ⟨fun x y hxy Q hq hq' χ t ht hc => ?_⟩
  have hl := h.base
  have hl' : 0 < log H := by linarith
  obtain ⟨ha,hg⟩ := h.low x y hxy
  have htw := tw_abel (h.tw x y hxy Q hq hq' χ t ht
    (by rwa [show D+3+2=D+5 by ring])) (by positivity)
    ha hg (Real.exp_le_exp.mpr hxy.2.1)
  have he : (2+2*(2*log ⌊exp y⌋₊))*log H^(-(D+3)) ≤ log H^(-D) := by
    have hu := wind_cost hl zero_le_one (K:=1) (by rw [Real.rpow_one];linarith)
      zero_le_one (hxy.log_bound ha)
    rw [show (1:ℝ)+1=2 by norm_num] at hu
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ log H ^ (-(D+3)))).trans_eq ?_
    rw [← Real.rpow_add hl'];ring_nf
  exact ⟨htw.1.trans he,htw.2.trans he⟩

def Low (H : ℕ) (D : ℝ) : Prop :=
  ∀ x y, region H x y → ∀ t : ℝ, |t| ≤ log H ^ (D+5) →
    ‖testing (phase t) (arena x y) - (osc t y - osc t x)‖ ≤ log H ^ (-D)

lemma grid_pay (hl : 36 ≤ L) (hd : 1 ≤ D) (ht : |t| ≤ L^(D+5))
    (hx : L^(2*D+7) ≤ X) : (4+2*|t|)/X ≤ L^(-D-1) := by
  have hl' : 0 < L := by linarith
  have h₁ := Real.one_le_rpow (show 1 ≤ L by linarith) (show 0 ≤ D+5 by linarith)
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hx)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [← Real.rpow_add hl',show -D-1+(2*D+7)=D+5+1 by ring,Real.rpow_add_one hl'.ne']
  nlinarith only [ht,h₁,mul_le_mul_of_nonneg_left hl (show 0 ≤ L^(D+5) by positivity)]

theorem low_cancel (hd : 1 ≤ D) : ∀ᶠ H : ℕ in atTop, Low H D := by
  filter_upwards [available (show 1 ≤ 2*D+8 by linarith),bottom (2*D+7),
    compare_power 2 (show -D-1 < -D by linarith)] with H h hb he x y hxy t ht
  have hl := h.base
  have hl' : 0 < log H := by linarith
  have ha := (h.low _ _ hxy).1
  have h₁ := hb _ hxy.1
  have h₂ := grid_error ha hxy.2.1 (ht.trans ((Real.rpow_le_rpow_of_exponent_le
    (by linarith : 1 ≤ log H) (show D+5 ≤ 2*D+7 by linarith)).trans h₁))
  rw [two_mul] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ?_ (h₂.trans (grid_pay hl hd ht h₁))).trans he)
  rw [arena,plain_sub ha]
  have hu := wind_cost hl (by linarith : 0 ≤ D+5) ht (abs_nonneg t) (hxy.log_bound ha)
  refine (weighted_abel (h.plain x y hxy) (phase_gentle ha t) ha hxy.le
    (by positivity) (abs_nonneg _)).trans ((mul_le_mul_of_nonneg_right hu
      (by positivity : 0 ≤ log H ^ (-(2*D+8)))).trans_eq ?_)
  rw [← Real.rpow_add hl'];ring_nf

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

def freq (T : ℝ) (i : ℤ) : ℝ := 2 * π * i / T

lemma freq_zero (T : ℝ) : freq T 0 = 0 := by simp [freq]

lemma freq_sub (T : ℝ) (i l : ℤ) : freq T (i-l) = freq T i - freq T l := by
  rw [freq,freq,freq,Int.cast_sub,mul_sub,sub_div]

lemma freq_ne (ht : 0 < T) (hi : i ≠ 0) : freq T i ≠ 0 := by unfold freq;positivity

lemma spin_period (ht : 0 < T) (i : ℤ) : spin (freq T i) T = 1 := by
  refine Eq.trans ?_ (Complex.exp_int_mul_two_pi_mul_I i)
  unfold spin freq
  congr 1
  rw [mul_comm T,div_mul_cancel₀ _ ht.ne']
  push_cast
  ring

lemma osc_grid (ht : 0 < T) (i : ℤ) (U : ℝ) :
    osc (freq T i) (U+T) - osc (freq T i) U = if i=0 then (T:ℂ) else 0 := by
  by_cases hi : i = 0
  · simp [hi,freq_zero,osc]
  rw [osc,osc,ite_eq_right (freq_ne ht hi),ite_eq_right (freq_ne ht hi),
    spin_add,spin_period ht,mul_one,sub_self,ite_eq_right hi]

lemma prime_coprime (hp : p.Prime) (hq : 0 < Q) (h : Q < p) : p.Coprime Q :=
  hp.coprime_iff_not_dvd.mpr fun hd => not_le_of_gt h (Nat.le_of_dvd hq hd)

lemma arena_mem : p ∈ arena x y ↔ p.Prime ∧ exp x < (p:ℝ) ∧ (p:ℝ) ≤ exp y :=
  mem_band (Real.exp_pos _).le (Real.exp_pos _).le

lemma arena_coprime (hp : p ∈ arena x y) (hq : 0 < Q) (h : (Q:ℝ) ≤ exp x) :
    p.Coprime Q := prime_coprime (arena_mem.mp hp).1 hq (Nat.cast_lt (α:=ℝ) |>.mp
      (h.trans_lt (arena_mem.mp hp).2.1))

lemma unit_phase (hp : p.Coprime Q) (t : ℝ) :
    tw (1 : DirichletCharacter ℂ Q) t p = phase t p := by
  rw [tw,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hp),one_mul]

lemma unit_test (hq : 0 < Q) (h : (Q:ℝ) ≤ exp x) (t y : ℝ) :
    testing (tw (1 : DirichletCharacter ℂ Q) t) (arena x y) =
      testing (phase t) (arena x y) := by
  exact sum_congr rfl fun p hp => by rw [unit_phase (arena_coprime hp hq h)]

lemma grid_vanish (hd : High H D) (he : Low H D) (ht : 0 < T)
    (hr : region H U (U+T)) (hq : 0 < Q) (hqH : Q ≤ H) (hq' : (Q:ℝ) ≤ exp U)
    (hi : |freq T i| ≤ (H:ℝ)^4) (hne : χ ≠ 1 ∨ i ≠ 0) :
    ‖testing (tw χ (freq T i)) (arena U (U+T))‖ ≤ log H ^ (-D) := by
  by_cases h : χ ≠ 1 ∨ log H ^ (D+5) ≤ |freq T i|
  · exact (hd.cancel _ _ hr _ hq hqH χ _ hi h).1
  push Not at h
  obtain ⟨rfl,hlo⟩ := h
  have h₁ := he _ _ hr _ hlo.le
  rw [osc_grid ht,ite_eq_right (hne.resolve_left (not_not.mpr rfl)),sub_zero] at h₁
  rw [unit_test hq hq']
  exact h₁

lemma grid_total (he : Low H D) (ht : 0 < T) (hr : region H U (U+T)) :
    |(∑ p ∈ arena U (U+T), pweight p) - T| ≤ log H ^ (-D) := by
  have hl := log_nn H
  have h := he _ _ hr (freq T 0) (by rw [freq_zero,abs_zero]; positivity)
  rw [osc_grid ht,ite_eq_left rfl,testing] at h
  have hh (p : ℕ) : phase (freq T 0) p = 1 := by simp [phase,freq_zero]
  simpa only [hh,mul_one,← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] using h

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

lemma unit_norm (χ : DirichletCharacter ℂ Q) (h : n.Coprime Q) :
    ‖χ (n:ZMod Q)‖ = 1 :=
  χ.unit_norm_eq_one (ZMod.unitOfCoprime n h)

lemma unit_tw (χ : DirichletCharacter ℂ Q) (h : n.Coprime Q) (hn : 0 < n) (t : ℝ) :
    ‖tw χ t n‖ = 1 := by rw [tw,norm_mul,unit_norm χ h,phase_unit _ hn,one_mul]

lemma from_level (χ : DirichletCharacter ℂ Q) (h : Q ∣ r) (hn : n.Coprime r) :
    (χ.changeLevel h) (n:ZMod r) = χ (n:ZMod Q) := by
  simpa only [ZMod.coe_unitOfCoprime,ZMod.cast_natCast h] using
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ h (ZMod.unitOfCoprime n hn)

def cross (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ r) :
    DirichletCharacter ℂ (Q*r) :=
  χ.changeLevel (dvd_mul_right _ _) * star (ψ.changeLevel (dvd_mul_left _ _))

lemma cross_eval (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ r)
    (h : n.Coprime Q) (g : n.Coprime r) :
    cross χ ψ (n:ZMod (Q*r)) = χ (n:ZMod Q) * conj (ψ (n:ZMod r)) := by
  rw [cross,MulChar.mul_apply,MulChar.star_apply,from_level _ _ (h.mul_right g),
    from_level _ _ (h.mul_right g)]
  rfl

lemma times_conj (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h];simp

lemma conj_times (h : ‖z‖ = 1) : conj z * z = 1 := by rw [mul_comm,times_conj h]

lemma cross_one (h : cross χ ψ = 1) (hu : n.Coprime Q) (hv : n.Coprime r) :
    χ (n:ZMod Q) = ψ (n:ZMod r) := by
  have he := cross_eval χ ψ hu hv
  rw [h,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (hu.mul_right hv))] at he
  exact (mul_right_cancel₀ (show conj (ψ (n:ZMod r)) ≠ 0 by
    rw [← norm_ne_zero_iff,Complex.norm_conj,unit_norm ψ hv];norm_num)
    (he.symm.trans (times_conj (unit_norm ψ hv)).symm))

lemma phase_sub (hn : 0 < n) (x y : ℝ) :
    phase (x-y) n = phase x n * conj (phase y n) := by
  rw [phase_spin hn,phase_spin hn,phase_spin hn,spin,spin,spin,← Complex.exp_conj,
    ← Complex.exp_add,mul_sub,Complex.ofReal_sub,map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1;ring

lemma cross_tw (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ r)
    (hn : 0 < n) (h : n.Coprime Q) (g : n.Coprime r) (x y : ℝ) :
    tw χ x n * conj (tw ψ y n) = tw (cross χ ψ) (x-y) n := by
  rw [tw,tw,tw,cross_eval _ _ h g,map_mul,phase_sub hn]
  ring

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

structure Mode where
  q : ℕ
  pos : 0 < q
  char : DirichletCharacter ℂ q
  idx : ℤ

def energyBand (U T : ℝ) := arena U (U+T)

def Mode.val (T : ℝ) (a : Mode) := tw a.char (freq T a.idx)

def Mode.same (a b : Mode) : Prop :=
  a.idx = b.idx ∧ ∀ n : ℕ, n.Coprime a.q → n.Coprime b.q →
    a.char (n:ZMod a.q) = b.char (n:ZMod b.q)

def Mode.InBox (a : Mode) (H : ℕ) (T R : ℝ) : Prop :=
  (a.q:ℝ) ≤ R ∧ |freq T a.idx| ≤ 2*(H:ℝ)^2

structure Screen (H : ℕ) (U T R D : ℝ) : Prop where
  region_ok : region H U (U+T)
  big : 2 ≤ H
  room : R^2 ≤ exp U
  size : 1 ≤ R
  width : 1 ≤ T
  high : High H D
  low : Low H D

variable {a₁ a₂ : Mode}

lemma Mode.refl (a : Mode) : Mode.same a a := ⟨rfl,fun _ _ _ => rfl⟩
lemma Mode.same.flip (h : Mode.same a₁ a₂) : Mode.same a₂ a₁ :=
  ⟨h.1.symm,fun n hu hv => (h.2 n hv hu).symm⟩

lemma Mode.same.value (hs : Mode.same a₁ a₂) (ha : n.Coprime a₁.q) (hb : n.Coprime a₂.q)
    (T : ℝ) : a₁.val T n = a₂.val T n := by rw [Mode.val,Mode.val,tw,tw,hs.1,hs.2 n ha hb]

lemma Mode.val_bound (a : Mode) (hn : 0 < n) (T : ℝ) : ‖a.val T n‖ ≤ 1 := tw_bd _ _ hn

lemma Screen.to_base (h : Screen H U T R D) : R ≤ exp U :=
  (le_self_pow₀ h.size (by decide : 2 ≠ 0)).trans h.room

lemma Screen.rough (h : Screen H U T R D) (ha : a₁.InBox H T R) (hp : p ∈ energyBand U T) :
    p.Coprime a₁.q := arena_coprime hp a₁.pos (ha.1.trans h.to_base)

lemma Screen.unit (h : Screen H U T R D) (ha : a₁.InBox H T R) (hp : p ∈ energyBand U T) :
    ‖a₁.val T p‖ = 1 := unit_tw _ (h.rough ha hp) (arena_mem.mp hp).1.pos _

lemma Screen.cross (h : Screen H U T R D) (ha : a₁.InBox H T R)
    (hb : a₂.InBox H T R) (hne : ¬ a₁.same a₂) :
    ‖testing (fun p => a₁.val T p * conj (a₂.val T p)) (energyBand U T)‖ ≤ log H ^ (-D) := by
  have ht := zero_lt_one.trans_le h.width
  have hu : ((a₁.q*a₂.q:ℕ):ℝ) ≤ exp U := by
    rw [Nat.cast_mul]
    exact (mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) (zero_le_one.trans h.size)).trans
      (by rw [← sq];exact h.room)
  have hv : a₁.q*a₂.q ≤ H := Nat.cast_le.mp (hu.trans ((Real.exp_le_exp.mpr
    h.region_ok.2.1).trans h.region_ok.2.2))
  have hq := Nat.mul_pos a₁.pos a₂.pos
  have hf : |freq T (a₁.idx-a₂.idx)| ≤ (H:ℝ)^4 := by
    rw [freq_sub]
    refine (abs_sub _ _).trans ((add_le_add ha.2 hb.2).trans ?_)
    have hi : (2:ℝ) ≤ H := by exact_mod_cast h.big
    have ho : (4:ℝ) ≤ (H:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ho (sq_nonneg (H:ℝ))]
  have he : Spectrum.cross a₁.char a₂.char ≠ 1 ∨ a₁.idx-a₂.idx ≠ 0 := by
    by_contra! h
    exact hne ⟨sub_eq_zero.mp h.2,fun n hn hn' => cross_one h.1 hn hn'⟩
  refine le_trans (le_of_eq ?_) (grid_vanish h.high h.low ht h.region_ok hq hv hu hf he)
  congr 1
  refine sum_congr rfl fun p hp => ?_
  dsimp only [Mode.val]
  rw [freq_sub,cross_tw _ _ (arena_mem.mp hp).1.pos (h.rough ha hp) (h.rough hb hp)]

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

def dust (T : ℝ) (p : ℕ) := pweight p / T
def gram (U T : ℝ) (a b : Mode) :=
  ∑ p ∈ energyBand U T, (dust T p:ℂ) * (a.val T p * conj (b.val T p))

def Sep (s : Finset Mode) := ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ a.same b

lemma dust_nn (ht : 0 ≤ T) (p : ℕ) : 0 ≤ dust T p :=
  div_nonneg (div_nonneg (log_nn _) (by positivity)) ht

lemma gram_test (a b : Mode) (U T : ℝ) :
    gram U T a b = testing (fun p => a.val T p * conj (b.val T p)) (energyBand U T) / T := by
  rw [gram,testing,sum_div]
  exact sum_congr rfl fun p _ => by rw [dust,Complex.ofReal_div,div_mul_eq_mul_div]

lemma Screen.diag (h : Screen H U T R D) (ha : a₁.InBox H T R) :
    ‖gram U T a₁ a₁ - 1‖ ≤ log H ^ (-D) := by
  have ht := zero_lt_one.trans_le h.width
  have hv (p : ℕ) (hp : p ∈ energyBand U T) :
      (pweight p:ℂ) * (a₁.val T p * conj (a₁.val T p)) = (pweight p:ℂ) := by
    rw [times_conj (h.unit ha hp),mul_one]
  have ht' : (T:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [gram_test,testing,sum_congr rfl hv,div_sub_one ht',norm_div,← Complex.ofReal_sum,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos ht]
  exact (div_le_self (abs_nonneg _) h.width).trans (grid_total h.low ht h.region_ok)

lemma Screen.off (h : Screen H U T R D) (ha : a₁.InBox H T R) (hb : a₂.InBox H T R)
    (hne : ¬ a₁.same a₂) :
    ‖gram U T a₁ a₂‖ ≤ log H ^ (-D) := by
  rw [gram_test,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans_le h.width)]
  exact (div_le_self (norm_nonneg _) h.width).trans (h.cross ha hb hne)

lemma Screen.gram_err (h : Screen H U T R D) (hs : ∀ a ∈ s, a.InBox H T R)
    (hg : Sep s) (ha : a₁ ∈ s) (hb : a₂ ∈ s) :
    ‖gram U T a₁ a₂ - if a₁ = a₂ then 1 else 0‖ ≤ log H ^ (-D) := by
  split
  next he => subst a₂;exact h.diag (hs _ ha)
  next he => rw [sub_zero];exact h.off (hs _ ha) (hs _ hb) (hg _ ha _ hb he)

def synth (s : Finset Mode) (F : Mode → ℂ) (T : ℝ) (n : ℕ) :=
  ∑ a ∈ s, F a * conj (a.val T n)
def mass2 (s : Finset Mode) (F : Mode → ℂ) := ∑ a ∈ s, ‖F a‖^2
def mass1 (s : Finset Mode) (F : Mode → ℂ) := ∑ a ∈ s, ‖F a‖

lemma mass2_nn (s : Finset Mode) (F : Mode → ℂ) : 0 ≤ mass2 s F :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma synth_bd (s : Finset Mode) (F : Mode → ℂ) (T : ℝ) (hn : 0 < n) :
    ‖synth s F T n‖ ≤ mass1 s F := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) (a.val_bound hn T)

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

def fuel (s : Finset Mode) (F : Mode → ℂ) (U T : ℝ) :=
  ∑ p ∈ energyBand U T, dust T p * ‖synth s F T p‖^2

lemma fuel_nn (s : Finset Mode) (F : Mode → ℂ) (U : ℝ) (ht : 0 ≤ T) :
    0 ≤ fuel s F U T := sum_nonneg fun _ _ => mul_nonneg (dust_nn ht _) (sq_nonneg _)

lemma fuel_expand (s : Finset Mode) (F : Mode → ℂ) (U T : ℝ) :
    (fuel s F U T : ℂ) =
    ∑ a ∈ s, ∑ b ∈ s, F a * conj (F b) * gram U T b a := by
  simp only [fuel,Complex.ofReal_sum,Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,synth,map_sum,sum_mul_sum,map_mul,starRingEnd_self_apply]
  simp only [gram,mul_sum]
  conv_lhs =>
    rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun p _ => ?_
  ring

lemma cauchy_card (s : Finset Mode) (F : Mode → ℂ) :
    (mass1 s F)^2 ≤ s.card * mass2 s F := by
  simpa only [mass1,mass2,one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using!
    sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun a => ‖F a‖)

lemma diag_charge (s : Finset Mode) (F : Mode → ℂ) (E : ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, ‖F a‖ * ‖F b‖ * ((if b=a then (1:ℝ) else 0)+E)) =
      mass2 s F + mass1 s F ^2 * E := by
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,mul_one,← sum_mul]
  simp only [sum_ite_eq',mass1,mass2]
  congr 1
  · exact sum_congr rfl fun a ha => by simp [ha,sq]
  simp only [← mul_sum,← sum_mul,sq]

lemma Screen.fuel (h : Screen H U T R D) (hs : ∀ a ∈ s, a.InBox H T R)
    (hg : Sep s) (hc : s.card * log H ^ (-D) ≤ 1) (F : Mode → ℂ) :
    Spectrum.fuel s F U T ≤ 2 * mass2 s F := by
  have ht := zero_le_one.trans h.width
  have hl := log_nn H
  have he : mass1 s F ^ 2 * log H ^ (-D) ≤ mass2 s F := by
    refine (mul_le_mul_of_nonneg_right (cauchy_card s F) (by positivity :
      0 ≤ log H ^ (-D))).trans ?_
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (mass2_nn _ _) hc
  rw [← abs_of_nonneg (fuel_nn s F U ht),← Real.norm_eq_abs,← Complex.norm_real,fuel_expand,two_mul]
  refine le_trans ?_ (le_trans (diag_charge s F (log H ^ (-D))).le (add_le_add le_rfl he))
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
  rw [norm_mul,norm_mul,Complex.norm_conj]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hx : b = a
  · rw [hx,ite_eq_left rfl]
    have he := h.diag (hs _ ha)
    have hh := norm_le_norm_add_norm_sub 1 (gram U T a a)
    simp only [norm_one] at hh
    rw [norm_sub_rev] at he
    linarith only [hh,he]
  rw [ite_eq_right hx,zero_add]
  exact h.off (hs _ hb) (hs _ ha) (hg _ hb _ ha hx)

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

def beat (W : ℕ → ℝ) (S : Finset ℕ) (T : ℝ) (a : Mode) :=
  ∑ p ∈ S, ((W p / p : ℝ):ℂ) * a.val T p

lemma energy_pair (s : Finset Mode) (W : ℕ → ℝ) (S : Finset ℕ) (T : ℝ) :
    (mass2 s (beat W S T) : ℂ) =
      ∑ p ∈ S, ((W p / p : ℝ):ℂ) * synth s (beat W S T) T p := by
  have he (a : Mode) :
      conj (beat W S T a) = ∑ p ∈ S, ((W p / p : ℝ):ℂ) * conj (a.val T p) := by
    simp only [beat,map_sum,map_mul,Complex.conj_ofReal]
  simp only [mass2,Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    he,synth,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma pair_sq (s : Finset Mode) (hw : Weight W) (S : Finset ℕ) (T : ℝ) :
    mass2 s (beat W S T) ^ 2 ≤ unionMass W S *
      ∑ p ∈ S, (W p / p) * ‖synth s (beat W S T) T p‖ ^ 2 := by
  have hw' (p : ℕ) := div_nonneg (hw.pos p) (Nat.cast_nonneg p (α:=ℝ))
  have he : mass2 s (beat W S T) ≤ ∑ p ∈ S, W p/p * ‖synth s (beat W S T) T p‖ := by
    rw [← abs_of_nonneg (mass2_nn _ _),← Real.norm_eq_abs,← Complex.norm_real,energy_pair]
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun p _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw' p)]
  refine (pow_le_pow_left₀ (mass2_nn _ _) he _).trans ?_
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun p _ => hw' p)
    (fun p _ => mul_nonneg (hw' p) (sq_nonneg _)) (fun p _ => by rw [mul_pow,sq (W p / p),mul_assoc])

lemma Screen.bessel (h : Screen H U T R D) (hs : ∀ a ∈ s, a.InBox H T R)
    (hg : Sep s) (hc : s.card * log H ^ (-D) ≤ 1) (hw : Weight W)
    (hS : S ⊆ energyBand U T) (hk : 0 ≤ K) (hK : ∀ p ∈ S, W p / p ≤ K * dust T p) :
    mass2 s (beat W S T) ≤ 2 * K * unionMass W S := by
  have ht := zero_le_one.trans h.width
  have hm : 0 ≤ unionMass W S :=
    sum_nonneg fun _ _ => div_nonneg (hw.pos _) (by positivity)
  let F := beat W S T
  have he : (∑ p ∈ S, W p / p * ‖synth s F T p‖ ^ 2) ≤ K * Spectrum.fuel s F U T := by
    rw [Spectrum.fuel,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS
      (fun p _ _ => mul_nonneg hk (mul_nonneg (dust_nn ht _) (sq_nonneg _))))
    refine sum_le_sum fun p hp => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK p hp) (sq_nonneg _)
  have ht₁ := (pair_sq s hw S T).trans (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left (h.fuel hs hg hc F) hk)) hm)
  rcases (mass2_nn s F).eq_or_lt with hz|hp
  · rw [← show 0 = mass2 s (beat W S T) from hz];positivity
  apply le_of_mul_le_mul_right _ hp
  rw [← sq]
  exact ht₁.trans_eq (by unfold F;ring)

end OGP.Spectrum
end
end
