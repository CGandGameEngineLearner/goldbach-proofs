import Conjectures.Goldbach.Ogp06ModelDivisor.Discard.Rare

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

lemma basket_tiny : ∀ᶠ H : ℕ in atTop, ∀ d ∈ basket H, (d:ℝ) ≤ (H:ℝ)^(1/10:ℝ) := by
  filter_upwards [basket_max,carrier_cap,size_below (show (95/100:ℝ)<1 by norm_num)
    (show (0:ℝ)<1/10 by norm_num)] with H h₁ h₂ h₃ d hd using (h₁ d hd).trans (h₂.trans h₃)

lemma div_late (hn : n ∈ Icc 1 H) (hb : n ∉ earlyNums H)
    (hd : d ∣ n) (ht : (d:ℝ) ≤ (H:ℝ)^(1/10:ℝ)) :
    ⌊(H:ℝ)^(1/2:ℝ)⌋₊ < n/d ∧ n/d ≤ H := by
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  have hh := Nat.cast_pos (α:=ℝ) |>.mpr (hn₁.trans hn₂)
  refine ⟨?_,(Nat.div_le_self _ _).trans hn₂⟩
  by_contra! hc
  have hu := (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  refine hb (mem_Icc.mpr ⟨hn₁,Nat.le_floor ?_⟩)
  have he := mul_le_mul ht hu (Nat.cast_nonneg _) (by positivity)
  rwa [← Nat.cast_mul,Nat.mul_div_cancel' hd,← Real.rpow_add hh,
    show (1/10:ℝ)+1/2=3/5 by norm_num] at he

lemma trail_exact (f : Form N k χ a) (he : Estimates (wt k a) H S C)
    (hn : n ∈ Icc 1 H) (hb : n ∉ excluded (wt k a) C H)
    (hd : d ∣ n) (ht : (d:ℝ) ≤ (H:ℝ)^(1/10:ℝ)) :
    trail (wt k a) H C S (n/d) = without (Spectrum.both H) (wt k a) (n/d) -
      fee (wt k a) H C S * model S (wt k a) (n/d) := by
  have hx := div_late hn (fun h => hb (mem_union_right _ h)) hd ht
  have hu := Nat.lt_of_le_of_lt (Nat.zero_le _) hx.1
  have hh := longBad_div f hn hu (Nat.div_dvd_of_dvd hd)
    (fun h => hb (mem_union_left _ (mem_union_left _ h)))
  rw [trail,ite_eq_left hx,long_exact he.parts f (mem_Icc.mpr ⟨hu,hx.2⟩) hh]
  rfl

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

def ripple (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S : Finset ℕ) (σ : Finset Mode) :=
  convSum (correction W H σ) (fun n => (trail W H C S n:ℂ))

lemma visible_eval (hw : Weight W) (hl : 1 ≤ log H) (hn : 0 < n) :
    (∑ d ∈ n.divisors ∩ basket H,W d * without (Spectrum.both H) W (n/d)) =
    visible W H n := by
  have he : n.divisors ∩ basket H = (basket H).filter fun d => d ∣ n := by
    ext d; simp [Nat.mem_divisors,hn.ne',and_comm]
  rw [he,sum_filter]
  change thicken W (basket H) (without (Spectrum.both H) W) n = _
  rw [thicken_exact (both_prime H) (fun _ hd => basket_smooth hl hd) hn,
    small_split hw (both_prime H) hn,visible]

lemma act_parts (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S : Finset ℕ) (σ : Finset Mode) (n : ℕ) :
    action W H C S σ n =
      ((∑ d ∈ n.divisors ∩ basket H, W d * trail W H C S (n/d):ℝ):ℂ) -
      ripple W H C S σ n := by
  have he : n.divisors ∩ basket H = n.divisors.filter fun d => d ∈ basket H := by
    ext;simp
  simp only [action,convSum,Spectrum.residual,sub_mul,sum_sub_distrib,ripple,he,sum_filter,
    Spectrum.short,Complex.ofReal_sum]
  refine congrArg (fun z => z - ripple W H C S σ n) (sum_congr rfl fun d _ => ?_)
  split <;> simp

lemma convolve_exact (f : Form N k χ a) (he : Estimates (wt k a) H S C)
    (hn : n ∈ Icc 1 H) (hb : n ∉ excluded (wt k a) C H)
    (ht : ∀ d ∈ basket H, (d:ℝ) ≤ (H:ℝ)^(1/10:ℝ)) :
    (∑ d ∈ n.divisors ∩ basket H,wt k a d * trail (wt k a) H C S (n/d)) =
    visible (wt k a) H n - fee (wt k a) H C S * presented (wt k a) H S n := by
  have hp := (mem_Icc.mp hn).1
  rw [← visible_eval f.weights he.hl hp,presented,takeAt,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd,hv⟩ := mem_inter.mp hd
  have hx := (Nat.mem_divisors.mp hd).1
  rw [trail_exact f he hn hb hx (ht d hv),he.basket_model hv hp hx]
  ring

lemma act_diff (f : Form N k χ a) (he : Estimates (wt k a) H S C)
    (hn : n ∈ Icc 1 H) (hb : n ∉ excluded (wt k a) C H)
    (ht : ∀ d ∈ basket H, (d:ℝ) ≤ (H:ℝ)^(1/10:ℝ)) (σ : Finset Mode) :
    ‖centered (wt k a) H C S n - action (wt k a) H C S σ n‖ ≤
      wt k a n - visible (wt k a) H n + ‖ripple (wt k a) H C S σ n‖ := by
  rw [act_parts,convolve_exact f he hn hb ht,centered,← sub_add,
    ← Complex.ofReal_sub,sub_sub_sub_cancel_right]
  refine (norm_add_le _ _).trans_eq ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (sub_nonneg.mpr (visible_le f.weights H n).2)]

end OGP.Model
end
end
