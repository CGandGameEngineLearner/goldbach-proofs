import Conjectures.Goldbach.Ogp06ModelDivisor.Partner.Index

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

lemma both_base : ∀ᶠ H : ℕ in atTop, Spectrum.both H ⊆ baseSet H := by
  filter_upwards [size_le_horizon (show (946/1000:ℝ)<1 by norm_num),
    logs.eventually_ge_atTop 1] with H hh hl p hp
  have h := both_mem hl hp
  exact (mem_primes (horizon_pos _).le).mpr ⟨h.1,h.2.2.trans hh⟩

lemma both_cap : ∀ᶠ H : ℕ in atTop, Spectrum.both H ⊆ primes H := by
  filter_upwards [both_base,horizon_zoom.cap] with _ hh hl using hh.trans (primes_mono hl)

lemma carriers_cap : ∀ᶠ H : ℕ in atTop, Spectrum.carriers H ⊆ primes H := by
  filter_upwards [carrier_cap,size_le_horizon (show (95/100:ℝ)<1 by norm_num),
    horizon_zoom.cap] with H hh ht hu p hp
  have h := carrier_mem.mp hp
  exact (mem_primes (Nat.cast_nonneg _)).mpr ⟨h.1,h.2.2.trans (hh.trans (ht.trans hu))⟩

lemma cut_base : ∀ᶠ H : ℕ in atTop, ∀ w, 0 ≤ w → w ≤ sizeAt (50/100) H →
    Cut H (primes w) (Spectrum.both H) := by
  filter_upwards [both_base,size_le_horizon (show (50/100:ℝ)<1 by norm_num),
    logs.eventually_ge_atTop 1] with H hh ht hl w hw hu
  refine ⟨primes_mono (hu.trans ht),hh,disjoint_left.mpr fun p hp h => ?_⟩
  exact (both_mem hl h).2.1.not_ge (((mem_primes hw).mp hp).2.trans hu)

lemma both_tiny (D : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∑ p ∈ Spectrum.both H, 1/(p:ℝ)^2 ≤ log H ^ (-D) := by
  filter_upwards [both_cap,Model.mass_bound,sizeAt_pow (show (0:ℝ)<50/100 by norm_num) (D+1),
    slower 2 (by norm_num) (show (0:ℝ)<1 by norm_num),logs.eventually_ge_atTop 1]
      with H hc hh hs hu hl
  rw [Real.rpow_one] at hu
  have ht := zero_lt_one.trans_le hl
  have hm := (hh _ hc).trans hu
  calc
    _ ≤ ∑ p ∈ Spectrum.both H, (1/(p:ℝ)) / (log H ^ (D+1)) := by
      refine sum_le_sum fun p hp => ?_
      rw [sq,← div_div]
      exact div_le_div₀ (by positivity) le_rfl (by positivity) (hs.trans (both_mem hl hp).2.1.le)
    _ ≤ _ := by
      rw [← sum_div,div_le_iff₀ (by positivity),← Real.rpow_add ht,
        show -D+(D+1)=1 by ring,Real.rpow_one]
      exact hm

lemma euler_limits (f : Form N k χ a) :
    ∀ᶠ H : ℕ in atTop, log H ^ (4156/10000:ℝ) ≤ eulerMass (wt k a) (Spectrum.both H) ∧
      eulerMass (wt k a) (Spectrum.both H) ≤ log H ^ (4164/10000:ℝ) := by
  obtain ⟨C,_,hC⟩ := series_diff f
  filter_upwards [data_eventual f,Model.center_top (show (0:ℝ)<2/10000 by norm_num) C]
    with H hw hx
  have hl := zero_lt_one.trans_le hw.hl
  have hh := abs_le.mp (hC _ (both_prime H))
  have ht := abs_le.mp hw.total
  have hp := euler_pos f (both_prime H)
  rw [log_power hl,log_power hl,← Real.le_log_iff_exp_le hp,← Real.log_le_iff_le_exp hp]
  constructor <;> linarith only [ht.1,ht.2,hh.1,hh.2,hx]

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

def atom (W : ℕ → ℝ) (S : Finset ℕ) := ∏ p ∈ S, W p / p

def priceSum (W : ℕ → ℝ) (H : ℕ) := unionMass W (basket H)

def takeAt (W : ℕ → ℝ) (H n : ℕ) := ∑ m ∈ n.divisors ∩ basket H, W m

lemma take_nn (hw : Weight W) (H n : ℕ) : 0 ≤ takeAt W H n := sum_nonneg fun _ _ => hw.pos _

lemma price_nn (hw : Weight W) (H : ℕ) : 0 ≤ priceSum W H :=
  sum_nonneg fun _ _ => div_nonneg (hw.pos _) (by positivity)

lemma atom_nn (hw : Weight W) (S : Finset ℕ) : 0 ≤ atom W S :=
  prod_nonneg fun _ _ => div_nonneg (hw.pos _) (by positivity)

lemma atom_eq (hw : Weight W) (hs : PrimeSet S) :
    atom W S = W (∏ p ∈ S,p) / (∏ p ∈ S,p:ℕ) := by
  rw [atom,prod_div_distrib,weight_prod hw hs,Nat.cast_prod]

def legal (H : ℕ) (S : Finset ℕ) := 2 ≤ (S ∩ upperBand H).card ∧ S.card ≤ Spectrum.degree H

lemma legal_match (hl : 1 ≤ log H) :
    basket H = (((Spectrum.both H).powerset).filter (legal H)).image (fun S => ∏ p ∈ S,p) := by
  ext n
  rw [mem_basket hl,mem_image]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨n.primeFactors,mem_filter.mpr ⟨mem_powerset.mpr h₂,h₃,h₄⟩,
      Nat.prod_primeFactors_of_squarefree h₁⟩
  rintro ⟨S,hS,rfl⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hS
  have ha := mem_powerset.mp h₁
  have he := Nat.primeFactors_prod ((both_prime H).sub ha)
  have hv := Nat.squarefree_prod_primeFactors (∏ p ∈ S,p)
  rw [he] at hv ⊢
  exact ⟨hv,ha,h₂⟩

lemma price_eq (hw : Weight W) (hl : 1 ≤ log H) :
    priceSum W H = ∑ S ∈ (Spectrum.both H).powerset with legal H S, atom W S := by
  rw [priceSum,unionMass,legal_match hl,sum_image]
  · exact sum_congr rfl fun S hs => (atom_eq hw ((both_prime H).sub
      (mem_powerset.mp (mem_filter.mp hs).1))).symm
  intro S hs T ht he
  have ha := (both_prime H).sub (mem_powerset.mp (mem_filter.mp hs).1)
  have hb := (both_prime H).sub (mem_powerset.mp (mem_filter.mp ht).1)
  exact (Nat.primeFactors_prod ha).symm.trans
    ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod hb))

lemma price_rest (hw : Weight W) (hl : 1 ≤ log H) :
    cloudMass W (Spectrum.both H) - priceSum W H =
      ∑ S ∈ (Spectrum.both H).powerset with ¬legal H S, atom W S := by
  rw [price_eq hw hl,cloudMass,prod_one_add,sub_eq_iff_eq_add',sum_filter_add_sum_filter_not]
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

lemma prod_diff_le {u v e : ℕ → ℝ}
    (ha : ∀ p ∈ S, 1 ≤ v p) (hb : ∀ p ∈ S, v p ≤ u p)
    (he : ∀ p ∈ S, u p-v p ≤ e p) :
    (∏ p ∈ S,u p) - (∏ p ∈ S,v p) ≤ (∏ p ∈ S,u p) * ∑ p ∈ S,e p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have ha' (q) (hq : q ∈ S) := ha q (mem_insert_of_mem hq)
    have hb' (q) (hq : q ∈ S) := hb q (mem_insert_of_mem hq)
    have he' (q) (hq : q ∈ S) := he q (mem_insert_of_mem hq)
    have h₁ := ha p (mem_insert_self _ _)
    have h₂ := hb p (mem_insert_self _ _)
    have h₃ := he p (mem_insert_self _ _)
    have hz := zero_le_one.trans (h₁.trans h₂)
    have ht := prod_le_prod₀ (fun q hq => zero_le_one.trans (ha' q hq)) hb'
    have hu : 0 ≤ ∏ q ∈ S,u q := prod_nonneg fun q hq => zero_le_one.trans
      ((ha' q hq).trans (hb' q hq))
    have hv := mul_le_mul h₃ (ht.trans (le_mul_of_one_le_left hu (h₁.trans h₂)))
      (prod_nonneg fun q hq => zero_le_one.trans (ha' q hq)) ((sub_nonneg.mpr h₂).trans h₃)
    rw [prod_insert hp,prod_insert hp,sum_insert hp]
    linarith only [hv,mul_le_mul_of_nonneg_left (ih ha' hb' he') hz]

lemma euler_diff (f : Form N k χ a) (hw : Data (wt k a) H) :
    0 ≤ eulerMass (wt k a) (Spectrum.both H) - cloudMass (wt k a) (Spectrum.both H) ∧
    eulerMass (wt k a) (Spectrum.both H) - cloudMass (wt k a) (Spectrum.both H) ≤
      eulerMass (wt k a) (Spectrum.both H) * (32 * ∑ p ∈ Spectrum.both H, 1/(p:ℝ)^2) := by
  have ha (p : ℕ) (_ : p ∈ Spectrum.both H) : 1 ≤ 1 + wt k a p / p :=
    le_add_of_nonneg_right (div_nonneg (f.weights.pos _) (by positivity))
  have hh (p : ℕ) (hp : p ∈ Spectrum.both H) :=
    (hw.good p hp).extra f.weights (form_data f (both_prime H p hp))
  have hb (p : ℕ) (hp : p ∈ Spectrum.both H) := sub_nonneg.mp (hh p hp).1
  refine ⟨sub_nonneg.mpr (prod_le_prod₀ (fun p hp => zero_le_one.trans (ha p hp)) hb),?_⟩
  rw [mul_sum]
  exact prod_diff_le ha hb (fun p hp => (hh p hp).2)

lemma euler_gap (f : Form N k χ a) :
    ∀ᶠ H : ℕ in atTop,
      eulerMass (wt k a) (Spectrum.both H) - cloudMass (wt k a) (Spectrum.both H) ≤
        log H ^ (-1:ℝ) := by
  filter_upwards [data_eventual f,both_tiny 2,euler_limits f,compare_power 32
    (show (4164/10000 + -2:ℝ)< -1 by norm_num)] with H hw ht hu he
  have hl := zero_lt_one.trans_le hw.hl
  refine (euler_diff f hw).2.trans ((mul_le_mul hu.2
    (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity) (by positivity)).trans ?_)
  rw [mul_left_comm,← Real.rpow_add hl]
  exact he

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

def fee (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S : Finset ℕ) :=
  chargeKept W H C S (Spectrum.both H)

lemma adjustment_small (f : Form N k χ a) (ht : 0 < t) :
    ∀ᶠ H : ℕ in atTop, ∀ w ≥ log H, |adjust (wt k a) (primes w)| ≤ log H ^ t := by
  obtain ⟨C,-,hh⟩ := adjustment f
  obtain ⟨D,hD⟩ := eventually_atTop.mp hh
  filter_upwards [logs.eventually_ge_atTop D,((tendsto_rpow_atTop ht).comp logs).eventually_ge_atTop C]
    with H h₁ h₂ w hw
  exact (hD w (h₁.trans hw)).trans h₂

lemma ratio_small (f : Form N k χ a) :
    ∀ᶠ H : ℕ in atTop, ∀ w ≥ log H, |ratioAt (wt k a) (primes w) (Spectrum.both H)| ≤
      log H ^ (-(4155/10000):ℝ) := by
  filter_upwards [adjustment_small f (show (0:ℝ)<1/10000 by norm_num),euler_limits f,
    logs.eventually_gt_atTop 0] with H ha he hl w hw
  rw [ratio_eq,abs_div,abs_of_pos (euler_pos f (both_prime H))]
  refine (div_le_div₀ (by positivity) (ha w hw) (by positivity) he.1).trans_eq ?_
  rw [← Real.rpow_sub hl];norm_num

lemma fee_small (f : Form N k χ a) :
    ∀ᶠ H : ℕ in atTop, ∀ w ≥ log H, Cut H (primes w) (Spectrum.both H) →
      ∀ C : ℝ, |fee (wt k a) H C (primes w)| ≤ log H ^ (-(4155/10000):ℝ) := by
  filter_upwards [ratio_small f] with H hh w hw hc C
  obtain ⟨ht,hu⟩ := coverage_bounds f (rem_prime H (primes w) (Spectrum.both H)) H C
  rw [fee,charge_eq hc,abs_mul,abs_of_nonneg ht]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hh w hw)

lemma fee_error (f : Form N k χ a) (hc : Cut H S (Spectrum.both H)) (C : ℝ) :
    |fee (wt k a) H C S * priceSum (wt k a) H - adjust (wt k a) S| ≤
    |fee (wt k a) H C S| * |priceSum (wt k a) H - eulerMass (wt k a) (Spectrum.both H)| +
    |fee (wt k a) H C S - ratioAt (wt k a) S (Spectrum.both H)| * eulerMass (wt k a) (Spectrum.both H) := by
  have hp := euler_pos f hc.right
  have he : ratioAt (wt k a) S (Spectrum.both H) * eulerMass (wt k a) (Spectrum.both H) =
      adjust (wt k a) S := by rw [ratio_eq,div_mul_cancel₀ _ hp.ne']
  conv_rhs => rhs;rhs;rw [← abs_of_pos hp]
  rw [← abs_mul,← abs_mul]
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  rw [sub_mul,he];ring_nf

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

lemma boost_product (S T : Finset ℕ) (B : ℝ) :
    (∏ p ∈ S, if p ∈ T then B else 1) = B ^ (S ∩ T).card := by
  have he : S.filter (fun p => p ∈ T) = S ∩ T := by ext;simp
  rw [← prod_filter,he,prod_const]

lemma tilt_nn (hw : Weight W) (hb : 0 ≤ B) (S T : Finset ℕ) :
    0 ≤ atom W S * B ^ (S ∩ T).card := mul_nonneg (atom_nn hw _) (by positivity)

lemma tilt_sum (hw : Weight W) (ht : T ⊆ I) (hb : 0 ≤ B) :
    (∑ S ∈ I.powerset, atom W S * B ^ (S ∩ T).card) ≤
      exp (unionMass W I + (B-1)*unionMass W T) := by
  let v (p : ℕ) := W p/p * (if p ∈ T then B else 1)
  have ha (p : ℕ) : 0 ≤ v p := by
    refine mul_nonneg (div_nonneg (hw.pos _) (by positivity)) ?_
    split <;> positivity
  have he : (∑ p ∈ I, v p) = unionMass W I + (B-1)*unionMass W T := by
    have he' : I.filter (fun p => p ∈ T) = T := by
      ext p; exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨ht h,h⟩⟩
    conv_rhs => rhs;rhs;rw [← he']
    rw [unionMass,unionMass,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold v; split <;> ring
  rw [← he,Real.exp_sum]
  calc
    _ = ∏ p ∈ I,(1+v p) := by
      rw [prod_one_add]
      exact sum_congr rfl fun S _ => by rw [atom,← boost_product,← prod_mul_distrib]
    _ ≤ _ := prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (ha p))
      (fun p _ => by rw [add_comm];exact Real.add_one_le_exp _)

lemma tilt_few (hc : (S ∩ T).card < 2) :
    1 ≤ 100 * (1/100:ℝ) ^ (S ∩ T).card := by
  have he : (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 := by omega
  rcases he with h|h <;> rw [h] <;> norm_num

lemma tilt_many (hl : 1 ≤ log H) (hc : Spectrum.degree H < j) :
    1 ≤ log H ^ (-5:ℝ) * (2:ℝ)^j := by
  have ht := zero_lt_one.trans_le hl
  have hy : 0 ≤ center H := Real.log_nonneg hl
  have hh : 50 * center H < j := (Nat.floor_lt (by positivity)).mp hc
  have hu : log H ^ (5:ℝ) ≤ (2:ℝ)^j := by
    rw [log_power ht,← Real.le_log_iff_exp_le (by positivity),Real.log_pow]
    linarith only [hh,hy,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg j)]
  rw [Real.rpow_neg ht.le,inv_mul_eq_div]
  exact (one_le_div (by positivity)).mpr hu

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

lemma omit_cover (hw : Data W H) (S : Finset ℕ) (hs : S ⊆ Spectrum.both H)
    (he : ¬ legal H S) :
    atom W S ≤ 100*(atom W S * (1/100:ℝ)^(S ∩ upperBand H).card) +
      log H ^ (-5:ℝ) * (atom W S * 2^(S ∩ Spectrum.both H).card) := by
  have ha := atom_nn hw.weights S
  have hl := zero_lt_one.trans_le hw.hl
  by_cases ht : 2 ≤ (S ∩ upperBand H).card
  · have hv := tilt_many hw.hl (show Spectrum.degree H < S.card by
      exact lt_of_not_ge fun h => he ⟨ht,h⟩)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [inter_eq_left.mpr hs,mul_left_comm]
    exact le_mul_of_one_le_right ha hv
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [mul_left_comm]
  exact le_mul_of_one_le_right ha (tilt_few (lt_of_not_ge ht))

lemma omit_price (hw : Data W H) :
    cloudMass W (Spectrum.both H) - priceSum W H ≤
    100 * exp (unionMass W (Spectrum.both H) + (1/100-1)*unionMass W (upperBand H)) +
      log H ^ (-5:ℝ)*exp (unionMass W (Spectrum.both H) +
        (2-1)*unionMass W (Spectrum.both H)) := by
  have hl := zero_lt_one.trans_le hw.hl
  rw [price_rest hw.weights hw.hl]
  refine (sum_le_sum (fun S hS => omit_cover hw S (mem_powerset.mp (mem_filter.mp hS).1)
    (mem_filter.mp hS).2)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun S _ _ => by
    have ha := atom_nn hw.weights S;positivity)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (tilt_sum hw.weights
    subset_union_right (by norm_num)) (by norm_num))
    (mul_le_mul_of_nonneg_left (tilt_sum hw.weights (Subset.refl _) (by norm_num)) (by positivity))

lemma omit_small (hw : Data W H) :
    cloudMass W (Spectrum.both H) - priceSum W H ≤ 101 * log H ^ (4104/10000:ℝ) := by
  have hl := zero_lt_one.trans_le hw.hl
  refine (omit_price hw).trans ?_
  rw [log_power hl,← Real.exp_add,log_power hl]
  have h₁ := (abs_le.mp hw.total).2
  have h₂ := (abs_le.mp hw.upper).1
  have hh := hw.hy
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by norm_num : (0:ℝ) ≤ 100)) (Real.exp_le_exp.mpr ?_))
    (le_of_eq (show 100*exp (4104/10000*center H)+exp (4104/10000*center H)=_ by ring))
  all_goals linarith only [h₁,h₂,hh]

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

lemma price_euler_le (f : Form N k χ a) (hw : Data (wt k a) H) :
    priceSum (wt k a) H ≤ eulerMass (wt k a) (Spectrum.both H) := by
  refine le_trans (le_of_sub_nonneg ?_) (le_of_sub_nonneg (euler_diff f hw).1)
  rw [price_rest hw.weights hw.hl]
  exact sum_nonneg fun _ _ => atom_nn hw.weights _

lemma price_close (f : Form N k χ a) :
    ∀ᶠ H : ℕ in atTop, |priceSum (wt k a) H - eulerMass (wt k a) (Spectrum.both H)| ≤
      log H ^ (411/1000:ℝ) := by
  filter_upwards [euler_gap f,data_eventual f,compare_power 102
    (show (4104/10000:ℝ)<411/1000 by norm_num)] with H he hw ht
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (price_euler_le f hw))]
  have ha := Real.rpow_le_rpow_of_exponent_le hw.hl (show (-1:ℝ)≤4104/10000 by norm_num)
  linarith only [he,omit_small hw,ha,ht]

lemma total_price (f : Form N k χ a) :
    ∀ᶠ H : ℕ in atTop, priceSum (wt k a) H ≤ log H ^ (4164/10000:ℝ) := by
  filter_upwards [data_eventual f,euler_limits f] with H hw ht using (price_euler_le f hw).trans ht.2

lemma balance_cost : ∀ᶠ H : ℕ in atTop,
    log H ^ (-(4155/10000):ℝ)*log H ^ (411/1000:ℝ) +
    log H ^ (-1:ℝ)*log H ^ (4164/10000:ℝ) ≤ log H ^ (-(44/10000):ℝ) := by
  filter_upwards [logs.eventually_ge_atTop 1,compare_power 2
    (show (-(4155/10000)+411/1000:ℝ)< -(44/10000) by norm_num)] with H hl ht
  have hh := zero_lt_one.trans_le hl
  rw [← Real.rpow_add hh,← Real.rpow_add hh]
  refine le_trans ?_ ht
  rw [two_mul]
  exact add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))

theorem balanced (f : Form N k χ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ C ≥ K, ∀ w ≥ log H,
      Cut H (primes w) (Spectrum.both H) →
      |fee (wt k a) H C (primes w)*priceSum (wt k a) H - adjust (wt k a) (primes w)| ≤
        log H ^ (-(44/10000):ℝ) := by
  obtain ⟨K,hK,h⟩ := charge_good f (-1)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,fee_small f,price_close f,euler_limits f,balance_cost,logs.eventually_gt_atTop 0]
    with H h₁ h₂ h₃ he ht hl C hc w hw hcut
  exact (fee_error f hcut C).trans ((add_le_add
    (mul_le_mul (h₂ w hw hcut C) h₃ (abs_nonneg _) (by positivity))
    (mul_le_mul (h₁ C hc w hw _ hcut) he.2 (euler_pos f hcut.right).le (by positivity))).trans ht)

end OGP.Model
end
end
