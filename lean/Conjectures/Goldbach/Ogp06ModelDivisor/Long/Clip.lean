import Conjectures.Goldbach.Ogp06ModelDivisor.Long.All

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

variable {I Y₀ Z₀ : Finset ℕ}


variable {I₀ I₁ : Finset ℕ}

def keepOuter (U : ℕ → ℕ → ℝ) (H n : ℕ) :=
  n ∈ Icc 1 H ∧ profile (outer H) U n ≤ log H

def outClip (U : ℕ → ℕ → ℝ) (H : ℕ) (V : ℕ → ℝ) := mask (keepOuter U H) V

def longPart (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S T : Finset ℕ) :=
  outClip (major W 0) H (longRaw W H C S T)

lemma out_size (h : Cut H S T) (f : Form N k χ a) (hz : horizon H ≤ H)
    (hl : 2 ≤ log H) (hc : 1 ≤ C) (hb : |adjust (wt k a) S| ≤ log H) (n : ℕ) :
    |longPart (wt k a) H C S T n| ≤ log H ^ (C+C+1+1) := by
  have hl' : 0 < log H := by linarith
  rw [longPart,outClip,mask]
  split
  next he =>
    rw [Real.rpow_add_one hl'.ne']
    exact (raw_size h f he.1 hz hl hc hb).trans (mul_le_mul_of_nonneg_left he.2 (by positivity))
  rw [abs_zero]
  positivity

lemma outer_uniform (ha : Rising U) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ Y : ℕ,
    ∑ n ∈ Icc 1 Y, profile (outer H) U n ^ J ≤ Y*log H := by
  filter_upwards [outer_euler ha J one_pos] with H hh Y
  have hs := outer_primes H
  have hm := mean_by_price hs (A:=fun p j => U p j ^ J)
    (fun p hp j => pow_nonneg (ha.pos (hs _ hp) _).le _) Y
  have hv := hh (short (outer H) Y)
    (fun _ hn => ((short_mem (Nat.cast_nonneg _)).mp hn).1)
  rw [Real.rpow_one] at hv
  refine le_trans ?_ (hm.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg Y)))
  simp only [profile,prod_pow,le_refl]

lemma out_diff (ha : Rising U) (hl : 0 < log H) (P : ℕ → Prop)
    (hn : n ∈ Icc 1 H) (h : |V n| ≤ log H ^ D * profile (outer H) U n) (J : ℕ) :
    |mask P V n - mask P (outClip U H V) n| * log H ^ J ≤
    log H ^ D * profile (outer H) U n ^ (J+1) := by
  have hu := zero_lt_one.trans_le (ha.profile_ge (outer_primes H) n)
  by_cases hp : P n
  · rw [mask,ite_eq_left hp,mask,ite_eq_left hp,outClip,mask]
    split
    · rw [sub_self,abs_zero,zero_mul]; positivity
    next he =>
      have hv := le_of_not_ge fun h' => he ⟨hn,h'⟩
      rw [sub_zero,pow_succ',← mul_assoc]
      exact mul_le_mul h (pow_le_pow_left₀ hl.le hv _) (by positivity) (by positivity)
  simp only [mask,hp,↓reduceIte,sub_self,abs_zero,zero_mul]
  positivity

lemma out_error (ha : Rising U) (D E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ V : ℕ → ℝ,
      (∀ n ∈ Icc 1 H, |V n| ≤ log H ^ D * profile (outer H) U n) →
      ∀ X : ℝ, 0 < X → X ≤ H → ∀ P : ℕ → Prop,
      |normSum (mask P V) X - normSum (mask P (outClip U H V)) X| ≤ log H ^ E := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (D+1-E)
  filter_upwards [outer_uniform ha (J+1),logs.eventually_ge_atTop 1] with H hh hl V hv X hx hx' P
  have hl' := zero_lt_one.trans_le hl
  have hx₁ := Nat.floor_le hx.le
  have hs : Icc 1 ⌊X⌋₊ ⊆ Icc 1 H := Icc_subset_Icc le_rfl (Nat.cast_le.mp (hx₁.trans hx'))
  rw [normSum,normSum,← sub_div,abs_div,abs_of_pos hx,div_le_iff₀ hx,← sum_sub_distrib]
  apply le_of_mul_le_mul_right _ (pow_pos hl' J)
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun n hn => out_diff ha hl' P (hs hn) (hv n (hs hn)) J).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((hh ⌊X⌋₊).trans (mul_le_mul_of_nonneg_right hx₁ hl'.le))
    (by positivity)).trans ?_
  rw [mul_left_comm,mul_comm (log H ^ E),mul_assoc,← Real.rpow_add_one hl'.ne',
    ← Real.rpow_add_natCast hl'.ne']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) hx.le

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

variable {I Y₀ Z₀ : Finset ℕ}


variable {I₀ I₁ : Finset ℕ}

theorem long_saves (f : Form N k χ a) (hn : ¬ CM a) (hc : 1 ≤ C) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ w ≥ log H, w ≤ sizeAt (95/100) H → ∀ T : Finset ℕ,
      Cut H (primes w) T →
      SmallAP (longPart (wt k a) H C (primes w) T) H w E ∧
        ∀ n, |longPart (wt k a) H C (primes w) T n| ≤ log H ^ (C+C+1+1) := by
  filter_upwards [out_error (major_tame f 0) (C+C+1) (E-1),raw_ap f hn (E-1),
    compare_power 2 (show E-1 < E by linarith),adj_log f,horizon_zoom.cap,
    logs.eventually_ge_atTop 2,eventually_gt_atTop 0] with H hh ha h₂ hb hz hl hH w hw hw' T ht
  refine ⟨?_,out_size ht f hz hl hc (hb w hw)⟩
  intro X hx hx' q hq hq' P hp
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hx
  have h₁ := ha w hw hw' C T X hx hx' q hq hq' P hp
  have hd := hh _ (fun n hn => raw_size ht f hn hz hl hc (hb w hw)) X hX hx' P
  rw [abs_sub_comm] at hd
  rw [two_mul] at h₂
  exact (le_trans (le_of_eq (by rw [sub_add_cancel] :
    |normSum (mask P (longPart (wt k a) H C (primes w) T)) X| =
    |normSum (mask P (longPart (wt k a) H C (primes w) T)) X -
      normSum (mask P (longRaw (wt k a) H C (primes w) T)) X +
      normSum (mask P (longRaw (wt k a) H C (primes w) T)) X|))
    (abs_add_le _ _)).trans ((add_le_add hd h₁).trans h₂)

lemma small_control (f : Form N k χ a) (hs : PrimeSet S) (n : ℕ) :
    wt k a (small S n) ≤ prodAt (major (wt k a) 0) n := by
  rw [← profile_model f.weights hs]
  exact ((powers_under f.weights 0).bound hs n).trans ((major_tame f 0).le_prodAt hs n)

lemma kept_by (f : Form N k χ a) (hs : S ⊆ baseSet H) (hn : 0 < n)
    (hb : (small (baseSet H) n:ℝ) ≤ tenth H)
    (hp : prodAt (major (wt k a) 0) n ≤ log H ^ C) :
    small S n ∈ kept (wt k a) H C S := by
  have hS := (head_primes H).sub hs
  refine kept_mem.mpr ⟨small_smooth hS n,le_trans (Nat.cast_le.mpr ?_) hb,
    (small_control f hS _).trans hp⟩
  exact Nat.le_of_dvd (small_pos (head_primes H) n) (small_full (head_primes H) hn
    (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨small_dvd hS hn,hn.ne'⟩,
      (small_smooth hS n).mono hs⟩))

def longBad (W : ℕ → ℝ) (C : ℝ) (H : ℕ) :=
  oversized horizon tenth H ∪ oversizedOuter (major W 0) 1 H ∪ spikes (prodAt (major W 0)) C H

lemma long_exact (h : Cut H S T) (f : Form N k χ a) (hn : n ∈ Icc 1 H)
    (hg : n ∉ longBad (wt k a) C H) :
    longPart (wt k a) H C S T n =
      without T (wt k a) n - chargeKept (wt k a) H C S T * model S (wt k a) n := by
  simp only [longBad,mem_union,oversized,oversizedOuter,spikes,mem_filter,hn,true_and,
    Real.rpow_one,not_or,not_lt] at hg
  have hp := (mem_Icc.mp hn).1
  rw [longPart,outClip,mask,ite_eq_left (show keepOuter _ H n from ⟨hn,hg.1.2⟩),
    raw_exact h f.weights hp,ite_eq_left (kept_by f h.head hp hg.1.1 hg.2),
    ite_eq_left (kept_by f (rem_sub _ _ _) hp hg.1.1 hg.2)]

end OGP.Model
end
end
