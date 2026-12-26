import Conjectures.Goldbach.Ogp06ModelDivisor.Discard.Monotone
import Conjectures.Goldbach.Ogp06ModelDivisor.Load.Away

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

def earlyNums (H : ℕ) := Icc 1 ⌊(H:ℝ)^(3/5:ℝ)⌋₊

def excluded (W : ℕ → ℝ) (C : ℝ) (H : ℕ) :=
  longBad W C H ∪ badSquares (Spectrum.both H) H ∪ earlyNums H

lemma early_sparse : Sparse earlyNums := by
  intro E
  filter_upwards [absorb_rate 1 E (show (3/5:ℝ)<1 by norm_num)] with H hh
  rw [earlyNums,Nat.card_Icc,Nat.add_sub_cancel]
  rw [one_mul] at hh
  exact (Nat.floor_le (by positivity)).trans hh

def fixedBad (W : ℕ → ℝ) (H : ℕ) :=
  oversized horizon tenth H ∪ oversizedOuter (major W 0) 1 H ∪
    badSquares (Spectrum.both H) H ∪ earlyNums H

lemma fixed_sparse (f : Form N k χ a) : Sparse (fixedBad (wt k a)) :=
  (((sparse_over horizon_fit horizon_zoom tenth_zoom).union
    (sparse_outer (major_tame f 0) one_pos)).union sparse_repeats).union early_sparse

lemma excluded_count (f : Form N k χ a) (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ C ≥ K,
      ((excluded (wt k a) C H).card:ℝ) ≤ rate H D := by
  obtain ⟨K,hK,hh⟩ := (major_tame f 0).toTame.large_count (D-1)
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,fixed_sparse f (D-1),logs.eventually_ge_atTop 1,
    rate_compare 2 (show D-1 < D by linarith)] with H hs hu hl ht C hc
  have hv : spikes (prodAt (major (wt k a) 0)) C H ⊆ spikes (prodAt (major (wt k a) 0)) K H :=
    fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1,
      (Real.rpow_le_rpow_of_exponent_le hl hc).trans_lt (mem_filter.mp hn).2⟩
  have he : excluded (wt k a) C H ⊆ fixedBad (wt k a) H ∪
      spikes (prodAt (major (wt k a) 0)) K H := by
    unfold excluded longBad fixedBad
    intro n hn
    simp only [mem_union] at hn ⊢
    rcases hn with ((h|h)|h)|h
    · exact .inl (.inl (.inl h))
    · exact .inr (hv h)
    · exact .inl (.inl (.inr h))
    exact .inl (.inr h)
  refine (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add hu hs).trans ((two_mul _).symm.le.trans ht)

theorem excluded_light (f : Form N k χ a) (hp : Partner h (wt k a) G r₀)
    (J : ℕ) (E : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ C ≥ K, ∀ I ⊆ link h H,
      I ⊆ excluded (wt k a) C H → totalOn h I (prodAt (major (wt k a) J)) G ≤ rate H E := by
  obtain ⟨D,hh⟩ := hp.small J E
  obtain ⟨K,hK,ht⟩ := excluded_count f D
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,ht] with H hd hu C hc I hi he
  exact hd I hi ((Nat.cast_le.mpr (card_le_card he)).trans (hu C hc))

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

lemma raw_dom (hc : Cut H S T) (hw : Weight W) (C : ℝ) (hn : 0 < n) :
    |longRaw W H C S T n| ≤ without T W n + |chargeKept W H C S T| * model S W n := by
  have ht : 0 ≤ without T W n := by rw [without,mask];split;exact hw.pos _;exact le_rfl
  have hm : 0 ≤ model S W n := hw.pos _
  rw [raw_exact hc hw hn]
  split
  case isFalse => rw [abs_zero];positivity
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split
    · rw [abs_of_nonneg ht]
    rw [abs_zero];exact ht
  rw [abs_mul,abs_of_nonneg hm]

lemma trail_dom (f : Form N k χ a) (hc : Cut H S (Spectrum.both H)) (C : ℝ) (hn : 0 < n) :
    |trail (wt k a) H C S n| ≤ prodAt (stripped (wt k a) H) n +
    |fee (wt k a) H C S| * prodAt (inside (wt k a) S) n := by
  have hh : 0 ≤ prodAt (stripped (wt k a) H) n +
      |fee (wt k a) H C S| * prodAt (inside (wt k a) S) n := add_nonneg ((stripped_under f.weights _).prod_nn _)
      (mul_nonneg (abs_nonneg _) ((inside_under f _).prod_nn _))
  rw [trail,longPart,outClip,mask]
  split
  case isFalse => rw [abs_zero];exact hh
  split
  case isFalse => rw [abs_zero];exact hh
  rw [stripped_eq f.weights _ hn,inside_eq f hc.left]
  exact raw_dom hc f.weights C hn

lemma trail_crude (f : Form N k χ a) (he : Estimates (wt k a) H S C)
    (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) :
    |trail (wt k a) H C S d| ≤ 2 * prodAt (major (wt k a) 0) n := by
  refine (trail_dom f he.parts C hd).trans ?_
  have hm := (major_tame f 0).mono_prodAt hd hn hdn
  rw [two_mul]
  exact add_le_add (((stripped_under f.weights H).prod_le d).trans hm)
    ((mul_le_of_le_one_left ((inside_under f S).prod_nn d) he.fee_unit).trans
      (((inside_under f S).prod_le d).trans hm))

lemma major_times (W : ℕ → ℝ) (hn : 0 < n) :
    (n.divisors.card:ℝ)*prodAt (major W 0) n = prodAt (major W 1) n := by
  have hh := prod_poly 1 hn
  rw [pow_one] at hh
  rw [← hh]
  simpa only [prodAt,profile,pad,prod_mul_distrib] using
    (congrArg (fun A => prodAt A n) (pad_major W 1 0))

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

lemma residual_bound (hw : Data W H) (hl : 3 ≤ log H) (hp : Projected W H x y σ) (m : ℕ) :
    ‖residual W H σ m‖ ≤ log H ^ (110:ℝ) := by
  have ht := zero_lt_one.trans_le hw.hl
  have hh := raw_unit hw hl hp m
  rw [Spectrum.raw,norm_div,Complex.norm_real,Real.norm_eq_abs,Spectrum.scale,
    abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul] at hh
  exact hh

lemma action_crude (f : Form N k χ a) (he : Estimates (wt k a) H S C)
    (hl : 3 ≤ log H) (hp : Projected (wt k a) H x y σ) (hn : 0 < n) :
    ‖action (wt k a) H C S σ n‖ ≤
      2 * log H ^ (110:ℝ) * prodAt (major (wt k a) 1) n := by
  have ht := he.logpos
  unfold action convSum
  let V := prodAt (major (wt k a) 0) n
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (log H ^ (110:ℝ)*(2*V)) ?_).trans_eq ?_)
  · intro m hm
    have hd := (Nat.mem_divisors.mp hm).1
    have hu := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_mem_divisors hm)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (residual_bound he.toData hl hp _)
      (trail_crude f he hu hn (Nat.div_dvd_of_dvd hd)) (abs_nonneg _) (by positivity)
  rw [nsmul_eq_mul,← major_times _ hn]
  unfold V
  ring

lemma centered_action (f : Form N k χ a) (he : Estimates (wt k a) H S C)
    (hl : 4 ≤ log H) (hp : Projected (wt k a) H x y σ) (hn : 0 < n) :
    ‖centered (wt k a) H C S n - action (wt k a) H C S σ n‖ ≤
      log H ^ (111:ℝ) * prodAt (major (wt k a) 1) n := by
  have hh : prodAt (major (wt k a) 0) n ≤ prodAt (major (wt k a) 1) n := by
    rw [← major_times _ hn]
    exact le_mul_of_one_le_left (zero_le_one.trans ((major_tame f 0).one_le _))
      (by exact_mod_cast (show 1 ≤ n.divisors.card from DeltaTransfer.d_pos hn))
  refine (norm_sub_le _ _).trans ((add_le_add
    ((centered_major f he hn).trans (mul_le_mul_of_nonneg_left hh (by norm_num)))
    (action_crude f he (by linarith) hp hn)).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans ((major_tame f 1).one_le _))
  have hu := Real.one_le_rpow he.hl (show (0:ℝ) ≤ 110 by norm_num)
  rw [show (111:ℝ) = 110+1 by norm_num,Real.rpow_add_one he.logpos.ne']
  linarith only [hu,mul_le_mul_of_nonneg_left hl (zero_le_one.trans hu)]

end OGP.Model
end
end
