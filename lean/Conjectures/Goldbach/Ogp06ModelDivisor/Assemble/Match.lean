import Conjectures.Goldbach.Ogp06ModelDivisor.Ramare.Factor

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

open OGP.Dispersion

def substitute (W : ℕ → ℝ) (S : Finset ℕ) (n : ℕ) : ℂ :=
  ((W n - adjust W S * model S W n:ℝ):ℂ)

def modeled (W : ℕ → ℝ) (S : Finset ℕ) (n : ℕ) : ℂ := (model S W n:ℂ)

lemma split_corr (W : ℕ → ℝ) (S : Finset ℕ) (H : ℕ) (C : ℝ)
    (h : ℤ) (I : Finset ℕ) (g : ℕ → ℂ) :
    corr h I (substitute W S) g =
      corr h I (centered W H C S) g +
      (fee W H C S:ℂ) * corr h I (residualAt W H S) g +
      ((fee W H C S * priceSum W H - adjust W S:ℝ):ℂ) * corr h I (modeled W S) g := by
  simp only [corr,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  simp only [substitute,centered,residualAt,modeled,excessAt,presented,Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

lemma modeled_price (f : Form N k χ a) (hp : Partner h (wt k a) G r₀) :
    ∀ᶠ H : ℕ in atTop, ∀ S C, Estimates (wt k a) H S C → ∀ I ⊆ link h H, ∀ g, Test G g →
    ‖corr h I (modeled (wt k a) S) g‖ ≤ rate H (r₀+1/10000+1/10000) := by
  filter_upwards [hp.charge 0 (show (0:ℝ)<1/10000 by norm_num)] with H hh S C hw I hi g hg
  refine le_trans ?_ (hh _ hi _ (inside_under f S) _ hw.load_inside)
  refine total_corr hg hi (fun n hn => ?_)
  rw [modeled,Complex.norm_real,Real.norm_eq_abs,inside_eq f hw.parts.left,
    abs_of_nonneg (show 0 ≤ model S (wt k a) n from hw.weights.pos _)]

lemma corr_factor (hl : 0 < log H) {v : ℂ} (hx : |x| ≤ log H ^ E)
    (hv : ‖v‖ ≤ rate H D) : ‖(x:ℂ)*v‖ ≤ rate H (D+E) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact weighted_rate hl hx (abs_nonneg _) hv

lemma add_three {u v z : ℂ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖u+v+z‖ ≤ 3*R := by
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hu hv)) hz).trans_eq (by ring))

theorem joined (f : Form N k χ a) (hn : ¬CM a) (hh : h ≠ 0) (hp : Partner h (wt k a) G r₀) :
    ∃ p : ℕ, ∀ᶠ H : ℕ in atTop, ∀ w ≥ log H, (log H ^ (p:ℝ))^3 ≤ w →
      w ≤ sizeAt (1/100) H → ∀ x, Limits h H x → ∀ g, Test G g →
      ‖corr h (indices h x) (substitute (wt k a) (primes w)) g‖ ≤ rate H (r₀-4/1000) := by
  obtain ⟨C,p,ht⟩ := type_two f hn hh hp
  refine ⟨p,?_⟩
  filter_upwards [ht,type_one f hh hp,modeled_price f hp,logs.eventually_ge_atTop 1,
    rate_compare 3 (show r₀-42/10000 < r₀-4/1000 by linarith)]
    with H h₂ h₁ hm hl hb w hw hw' hw'' x hx g hg
  obtain ⟨he,hu⟩ := h₂ w hw hw' (hw''.trans (sizeAt_mono hl (by norm_num)))
  have hv := corr_factor he.logpos he.cost (h₁ _ C he (primes_mono hw'') _ hx g hg)
  have hz := corr_factor he.logpos he.balance (hm _ C he _ hx.sub g hg)
  rw [split_corr _ _ H C]
  exact (add_three ((hu _ hx g hg).trans (rate_mono hl (by linarith)))
    (hv.trans (rate_mono hl (by linarith))) (hz.trans (rate_mono hl (by linarith)))).trans hb

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

def liftH (h : ℤ) (X : ℝ) := 32*h.natAbs*(1+⌊X⌋₊)

def spanH (h : ℤ) : ℝ := 64*h.natAbs

lemma spanH_pos (hh : h ≠ 0) : 0 < spanH h :=
  mul_pos (by norm_num) (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hh))

lemma lift_room (hh : h ≠ 0) (X : ℝ) : 8*(1+⌊X⌋₊+h.natAbs) < liftH h X := by
  have ht := Nat.le_mul_of_pos_left ⌊X⌋₊ (Int.natAbs_pos.mpr hh)
  unfold liftH
  nlinarith only [ht,Int.natAbs_pos.mpr hh]

lemma lift_top (hh : h ≠ 0) : Tendsto (liftH h) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun X : ℝ => ⌊X⌋₊) _ tendsto_nat_floor_atTop
  intro X
  have := lift_room hh X
  omega

lemma lift_ge (hh : h ≠ 0) (X : ℝ) : X ≤ liftH h X := by
  have ht : ⌊X⌋₊+1 ≤ liftH h X := by have := lift_room hh X;omega
  exact (Nat.lt_floor_add_one X).le.trans (by exact_mod_cast ht)

lemma lift_le (_hh : h ≠ 0) (hx : 1 ≤ X) : (liftH h X:ℝ) ≤ spanH h * X := by
  rw [liftH,spanH]
  push_cast
  have hx' := Nat.floor_le (zero_le_one.trans hx)
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hx hx') (Nat.cast_nonneg h.natAbs (α:=ℝ))]

lemma lift_log (hh : h ≠ 0) (hx : 1 ≤ X) (hy : spanH h ≤ X) :
    log X ≤ log (liftH h X) ∧ log (liftH h X) ≤ 2*log X := by
  have hx' := zero_lt_one.trans_le hx
  have ht := lift_ge hh X
  refine ⟨Real.log_le_log hx' ht,?_⟩
  have ha := Real.log_le_log (hx'.trans_le ht)
    ((lift_le hh hx).trans (mul_le_mul_of_nonneg_right hy hx'.le))
  rw [Real.log_mul hx'.ne' hx'.ne',← two_mul] at ha
  exact ha

lemma lift_limits (hh : h ≠ 0) : ∀ᶠ X : ℝ in atTop, Limits h (liftH h X) ⌊X⌋₊ := by
  filter_upwards [(logs.comp (lift_top hh)).eventually_ge_atTop h.natAbs] with X hX
  exact ⟨lift_room hh X,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,hX⟩

lemma lift_size (hl : 2 ≤ L) (hy : Y ≤ 2*L) (hY : 0 ≤ Y)
    (hp : 6*(p:ℝ)+2 ≤ B) :
    Y ≤ L ^ B ∧ (Y ^ (p:ℝ))^3 ≤ L ^ B := by
  have hl' : 1 ≤ L := by linarith
  have hu : Y ≤ L ^ (2:ℝ) := hy.trans (by rw [Real.rpow_two];nlinarith)
  refine ⟨hu.trans (Real.rpow_le_rpow_of_exponent_le hl' (by linarith [Nat.cast_nonneg p (α:=ℝ)])),?_⟩
  refine (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow hY hu (Nat.cast_nonneg p)) 3).trans ?_
  have ht := zero_le_one.trans hl'
  rw [← Real.rpow_mul ht,← Real.rpow_mul_natCast ht]
  apply Real.rpow_le_rpow_of_exponent_le hl'
  push_cast;linarith

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

def saving := (1-3*Real.sqrt 3/(2*Real.pi))/50

lemma saving_small : saving < 4/1000 := by
  have hs : (17:ℝ)/10 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  have hu : (4:ℝ)/5 < 3*Real.sqrt 3/(2*Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hs,Real.pi_lt_d2]
  unfold saving
  linarith only [hu]

lemma transfer_log (hl : 1 ≤ L) (hl' : L ≤ Y) (hy : Y ≤ 2*L) (hd : E ≤ D) :
    Y ^ E ≤ 2 ^ |E| * L ^ D := by
  have hL := zero_lt_one.trans_le hl
  have hY := hL.trans_le hl'
  have h₁ : 1 ≤ Y/L := (one_le_div hL).mpr hl'
  have h₂ : Y/L ≤ 2 := (div_le_iff₀ hL).mpr hy
  calc
    _ = (Y/L)^E * L^E := by rw [Real.div_rpow hY.le hL.le,div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul ((Real.rpow_le_rpow_of_exponent_le h₁ (le_abs_self E)).trans
      (Real.rpow_le_rpow (by positivity) h₂ (abs_nonneg _)))
      (Real.rpow_le_rpow_of_exponent_le hl hd) (by positivity) (by positivity)

lemma lift_rate (hh : h ≠ 0) (hx : 1 ≤ X) (hy : spanH h ≤ X) (hl : 1 ≤ log X) (hd : E ≤ D) :
    rate (liftH h X) E ≤ (spanH h * 2 ^ |E|) * X * log X ^ D := by
  have hX := zero_lt_one.trans_le hx
  obtain ⟨h₁,h₂⟩ := lift_log hh hx hy
  refine (mul_le_mul (lift_le hh hx) (transfer_log hl h₁ h₂ hd)
    (Real.rpow_nonneg (log_nn _) _) (mul_nonneg (spanH_pos hh).le hX.le)).trans_eq ?_
  ring

theorem real_model (f : Form N k χ a) (hn : ¬CM a) (hh : h ≠ 0) (hp : Partner h (wt k a) G r₀) :
    ∃ B₀ : ℝ, ∀ B ε : ℝ, B₀ ≤ B → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
      ∀ X : ℝ, X₀ ≤ X → 0 ≤ log X ^ B ∧ ∀ g, Test G g →
        ‖corr h (indices h ⌊X⌋₊) (substitute (wt k a) (primes (log X ^ B))) g‖ ≤
        K*X*log X ^ (r₀-saving+ε) := by
  obtain ⟨p,ht⟩ := joined f hn hh hp
  refine ⟨6*p+2,fun B ε hB he => ?_⟩
  let K := spanH h * 2 ^ |r₀-4/1000|
  have hK : 0 < K := mul_pos (spanH_pos hh) (by positivity)
  have hu := (lift_top hh).eventually (sizeAt_pow (show (0:ℝ)<1/100 by norm_num) B)
  have hb : 0 ≤ B := by linarith [Nat.cast_nonneg p (α:=ℝ)]
  have hall : ∀ᶠ X : ℝ in atTop, 0 ≤ log X ^ B ∧ ∀ g, Test G g →
        ‖corr h (indices h ⌊X⌋₊) (substitute (wt k a) (primes (log X ^ B))) g‖ ≤
        K*X*log X ^ (r₀-saving+ε) := by
    filter_upwards [(lift_top hh).eventually ht,hu,lift_limits hh,eventually_ge_atTop 1,
      eventually_ge_atTop (spanH h),Real.tendsto_log_atTop.eventually_ge_atTop 2]
      with X ht hu hx hx' hy hl
    obtain ⟨h₁,h₂⟩ := lift_log hh hx' hy
    obtain ⟨h₃,h₄⟩ := lift_size hl h₂ (log_nn _) hB
    have ha : 0 ≤ log X := by linarith
    have hx'' := (Real.rpow_le_rpow ha h₁ hb).trans hu
    refine ⟨Real.rpow_nonneg ha _,fun g hg => ?_⟩
    exact (ht _ h₃ h₄ hx'' _ hx g hg).trans
      (lift_rate hh hx' hy (by linarith) (by linarith [saving_small]))
  obtain ⟨X₀,hX⟩ := eventually_atTop.mp hall
  exact ⟨K,X₀,hK,hX⟩

end OGP.Model
end
end
