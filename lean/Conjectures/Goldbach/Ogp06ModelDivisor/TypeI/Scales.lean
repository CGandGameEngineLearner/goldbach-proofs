import Conjectures.Goldbach.Ogp06ModelDivisor.TypeI.Class

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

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

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

def margin (H : ℕ) := sizeAt (8/100) H

lemma margin_pos (H : ℕ) : 0 < margin H := Real.exp_pos _

lemma scale_law (C : ℝ) (n : ℕ) (hs : 0 < α) (ht : α < β) :
    ∀ᶠ H : ℕ in atTop, C * (sizeAt α H)^n ≤ sizeAt β H := by
  filter_upwards [compare_exp C n hs ht] with H h
  simpa only [sizeAt,Real.exp_nat_mul] using h

lemma scale_cap (C : ℝ) (n : ℕ) (hs : 0 < α) (ht : α < 1) :
    ∀ᶠ H : ℕ in atTop, C * (sizeAt α H)^n ≤ H := by
  filter_upwards [scale_law C n hs ht,eventually_gt_atTop 0] with H h hH
  simpa only [sizeAt,Real.rpow_one,Real.exp_log (Nat.cast_pos.mpr hH)] using h

lemma bound_card (hX : 0 ≤ X) (hs : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ X) : (S.card:ℝ) ≤ X := by
  have hu : S ⊆ Icc 1 ⌊X⌋₊ := fun m hm => mem_Icc.mpr ⟨(hs m hm).1,Nat.le_floor (hs m hm).2⟩
  refine (Nat.cast_le.mpr (card_le_card hu)).trans ?_
  simpa [Nat.card_Icc] using Nat.floor_le hX

set_option maxHeartbeats 500000 in
lemma ledger_calc (hH : 0 ≤ X) (hA : 0 < D) (hf : 0 ≤ E) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hp : 0 ≤ Y) (hb : 0 ≤ Z) (hl' : L ≤ D) (hr' : R ≤ D)
    (hp' : Y ≤ B) (hb' : Z ≤ B) (hd : D ≤ B)
    (hx : 32 * B^9 ≤ X) (hg : 8 * D^10 * E ≤ 1) :
    L * (Y^2*(2*X*(R^2*Z^2*8)) + 2*X^2*(R^2*L^3)*(2*L^2*E)) ≤ (X/D)^2 := by
  have hB := hA.trans_le hd
  rw [div_pow,le_div_iff₀ (by positivity)]
  have h₁ : L * (Y^2*(2*X*(R^2*Z^2*8))) * D^2 ≤ X^2/2 := by
    calc
      _ ≤ B * (B^2*(2*X*(B^2*B^2*8))) * B^2 := by gcongr <;> exact le_trans ‹_ ≤ D› hd
      _ = X * (32 * B^9) / 2 := by ring
      _ ≤ X^2/2 := by rw [sq];gcongr
  have h₂ : L * (2*X^2*(R^2*L^3)*(2*L^2*E)) * D^2 ≤ X^2/2 := by
    calc
      _ ≤ D * (2*X^2*(D^2*D^3)*(2*D^2*E)) * D^2 := by gcongr
      _ = X^2 * (8 * D^10 * E) / 2 := by ring
      _ ≤ X^2/2 := by gcongr;exact mul_le_of_le_one_right (by positivity) hg
  rw [mul_add,add_mul]
  linarith only [h₁,h₂]

lemma ledger_le : ∀ᶠ H : ℕ in atTop, 3*log H * ledger H ≤ (H / margin H)^2 := by
  filter_upwards [logs.eventually_ge_atTop 1,
    scale_law 8 10 (by norm_num) (show (8/100:ℝ)<1/10 by norm_num),
    scale_cap 32 9 (by norm_num) (show (95/100:ℝ)<1 by norm_num),
    sizeAt_pow (show (0:ℝ)<8/100 by norm_num) 100,
    compare_power 3 (show (1:ℝ)<100 by norm_num),carrier_cap,basket_max]
    with H hl hg hx hr ht hu hb
  rw [Real.rpow_one] at ht
  have hl' := zero_lt_one.trans_le hl
  have hp' : ((markers H).card:ℝ) ≤ sizeAt (95/100) H :=
    bound_card (Real.exp_pos _).le (fun p hp => ⟨(marker_mem.mp hp).1.pos,
      (marker_mem.mp hp).2.2.trans (sizeAt_mono hl (by norm_num))⟩)
  have hb' : ((basket H).card:ℝ) ≤ sizeAt (95/100) H :=
    bound_card (Real.exp_pos _).le (fun m hm => ⟨basket_pos hl hm,(hb m hm).trans hu⟩)
  have hg' : 8 * margin H^10 * gain H ≤ 1 := by
    rw [gain,← mul_div_assoc,mul_one,div_le_one (show 0 < sizeAt (1/10) H from Real.exp_pos _)]
    exact hg
  exact ledger_calc (Nat.cast_nonneg _) (margin_pos H) (gain_pos H).le
    (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (ht.trans hr) hr hp' hb' (sizeAt_mono hl (by norm_num)) hx hg'

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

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

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

lemma markers_prime (H : ℕ) : PrimeSet (markers H) := fun _ hp => (marker_mem.mp hp).1

lemma markers_cap : ∀ᶠ H : ℕ in atTop, markers H ⊆ Icc 1 H := by
  filter_upwards [(sizeAt_zoom (by norm_num) (show (4/10:ℝ)<1 by norm_num)).cap] with H hx p hp
  exact mem_Icc.mpr ⟨(marker_mem.mp hp).1.pos,Nat.cast_le.mp ((marker_mem.mp hp).2.2.trans hx)⟩

lemma marked_sparse : Sparse (fun H => badSquares (markers H) H) := by
  intro E
  filter_upwards [markers_cap,logs.eventually_ge_atTop 1,
    sizeAt_pow (show (0:ℝ)<1/10 by norm_num) (2-E),compare_power 3
      (show (1:ℝ)<2 by norm_num)] with H hh hl hr ht
  have hl' := zero_lt_one.trans_le hl
  have hc := gain_bound hl hh (fun _ hi => (marker_mem.mp hi).2.1)
  have ha := count_squares (markers_prime H) H
  rw [Real.rpow_one] at ht
  simp only [div_pow,one_pow] at hc
  refine ha.trans (mul_le_mul_of_nonneg_left (hc.trans ?_) (Nat.cast_nonneg _))
  rw [gain,← mul_div_assoc,mul_one,div_le_iff₀
    (show 0 < sizeAt (1/10) H from Real.exp_pos _)]
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity)))
  rw [← Real.rpow_add hl',add_sub_cancel]

lemma frames (f : Form N k χ a) (hh : h ≠ 0) :
    ∀ᶠ H : ℕ in atTop, Frame (wt k a) H h := by
  filter_upwards [data_eventual f,
    (size_grow (show (0:ℝ)<1/10 by norm_num)).eventually_ge_atTop h.natAbs,
    both_cap,carrier_cap,basket_max,markers_cap,
    (sizeAt_zoom (by norm_num) (show (95/100:ℝ)<1 by norm_num)).cap]
    with H hw hb h₁ hc hm h₂ hu
  exact ⟨hw,hh,hb,fun m hi => mem_Icc.mpr ⟨basket_pos hw.hl hi,
    Nat.cast_le.mp ((hm m hi).trans (hc.trans hu))⟩,h₁,h₂⟩

theorem saving (f : Form N k χ a) (hh : h ≠ 0) :
    ∀ᶠ H : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ sizeAt (5/100) H →
      ∀ Y ≤ H, ∀ g b : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖main (wt k a) H h d Y g b‖ ≤ H / margin H := by
  filter_upwards [frames f hh,ledger_le] with H hw he d hd ht Y hy g b hg hb
  exact le_of_sq_le_sq ((main_sq hw hd ht hy hg hb).trans he)
    (div_nonneg (Nat.cast_nonneg _) (margin_pos H).le)

end OGP.Dispersion
end
end
