import Conjectures.Goldbach.Ogp06ModelDivisor.Balance.Domain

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

def stripped (W : ℕ → ℝ) (H : ℕ) := scaledPrime (atPowers W) (Spectrum.both H) 0

def inside (W : ℕ → ℝ) (S : Finset ℕ) := retained S (atPowers W)

def markOne (W : ℕ → ℝ) (T : Finset ℕ) (p j : ℕ) :=
  if p ∈ T ∧ j ≠ 0 then 1 + W p else 1

def marked (W : ℕ → ℝ) (S T : Finset ℕ) (p j : ℕ) :=
  inside W S p j * markOne W T p j

lemma factor_nonzero (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
  Finsupp.mem_support_iff.mp (n.support_factorization.symm ▸ hp)

lemma scaled_count (W : ℕ → ℝ) (hw : Weight W) (B : ℝ) (T : Finset ℕ) (hn : 0 < n) :
    prodAt (scaledPrime (atPowers W) T B) n = B^(n.primeFactors ∩ T).card * W n := by
  rw [← prodAt_wt hw hn,← boost_product,prodAt,prodAt,profile,profile,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  simp [scaledPrime,factor_nonzero hp,ite_mul]

lemma stripped_under (hw : Weight W) (H : ℕ) : Under (stripped W H) (major W 0) :=
  (powers_under hw 0).scale _ le_rfl zero_le_one

lemma stripped_eq (hw : Weight W) (H : ℕ) (hn : 0 < n) :
    prodAt (stripped W H) n = without (Spectrum.both H) W n := by
  rw [stripped,without,mask]
  split
  next he => rw [prodAt_off _ he,prodAt_wt hw hn]
  next he =>
    unfold avoid at he
    push Not at he
    obtain ⟨p,hp,hd⟩ := he
    have ht := Nat.mem_primeFactors.mpr ⟨both_prime H _ hp,hd,hn.ne'⟩
    exact prod_eq_zero ht (by simp [scaledPrime,hp,factor_nonzero ht])

lemma inside_under (f : Form N k χ a) (S : Finset ℕ) :
    Under (inside (wt k a) S) (major (wt k a) 0) :=
  (powers_under f.weights 0).retain (major_tame f 0) _

lemma inside_eq (f : Form N k χ a) (hs : PrimeSet S) (n : ℕ) :
    prodAt (inside (wt k a) S) n = model S (wt k a) n := by
  have ht : PrimeSet (n.primeFactors ∪ S) := fun p hp =>
    (mem_union.mp hp).elim (factors_prime n p) (hs p)
  rw [prodAt_eq (inside_under f S).one ht subset_union_left,model_eq f.weights hs]
  calc
    _ = profile S (inside (wt k a) S) n := by
      refine (prod_subset subset_union_right ?_).symm
      intro p _ hp
      simp [inside,retained,hp]
    _ = _ := prod_congr rfl fun p hp => by simp [inside,retained,hp,atPowers]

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

lemma marked_under (f : Form N k χ a) (hd : Disjoint S T) :
    Under (marked (wt k a) S T) (major (wt k a) 0) := by
  have h₁ := inside_under f S
  refine ⟨fun p hp => by simp [marked,markOne,h₁.one p hp],fun p hp j => ?_,fun p hp j => ?_⟩
  · refine mul_nonneg (h₁.nn p hp j) ?_
    rw [markOne];split
    · exact add_nonneg zero_le_one (f.weights.pos _)
    exact zero_le_one
  rw [marked,markOne]
  split
  next h =>
    have he : p ∉ S := fun h' => disjoint_left.mp hd h' h.1
    rw [inside,retained,ite_eq_right he,one_mul]
    refine le_trans ?_ (major_monotone f.weights 0 p (show 1 ≤ j by have := h.2;omega))
    simp [major,poly,sum_range_succ,f.weights.one]
  rw [mul_one]
  exact h₁.le p hp j

lemma marked_excess (W : ℕ → ℝ) (hd : Disjoint S T) (hs : S ⊆ I) (ht : T ⊆ I) :
    excess (marked W S T) I = excess (atPowers W) S + unionMass W T := by
  have hf : I.filter (fun p => p ∈ T) = T := by
    ext p;exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨ht h,h⟩⟩
  conv_rhs => lhs;rw [← excess_retained (atPowers W) hs]
  conv_rhs => rhs;rw [← hf,unionMass,sum_filter]
  rw [excess,excess,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p ∈ T
  · have he : p ∉ S := fun h' => disjoint_left.mp hd h' h
    simp [marked,inside,markOne,retained,h,he]
  simp [marked,inside,markOne,h]

lemma marked_prod (f : Form N k χ a) (hs : PrimeSet S) (T : Finset ℕ) (n : ℕ) :
    prodAt (marked (wt k a) S T) n = model S (wt k a) n *
      ∏ p ∈ n.primeFactors ∩ T, (1+wt k a p) := by
  rw [← inside_eq f hs]
  unfold prodAt profile marked
  rw [prod_mul_distrib]
  congr 1
  have hf : n.primeFactors.filter (fun p => p ∈ T) = n.primeFactors ∩ T := by ext;simp
  rw [← hf,prod_filter]
  exact prod_congr rfl fun p hp => by simp [markOne,factor_nonzero hp]

lemma scaled_up (f : Form N k χ a) (S : Finset ℕ) :
    Under (scaledPrime (atPowers (wt k a)) S 2) (major (wt k a) 1) := by
  have ha := (powers_under f.weights 1)
  refine ⟨fun p hp => by simp [scaledPrime,ha.one p hp],fun p hp j => ?_,fun p hp j => ?_⟩
  · rw [scaledPrime];split
    · exact mul_nonneg (by norm_num) (ha.nn p hp j)
    exact ha.nn p hp j
  rw [scaledPrime]
  split
  next h =>
    refine le_trans ?_ (major_ge f.weights 1 p j)
    have hh : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h.2
    exact mul_le_mul_of_nonneg_right (by simp only [poly,pow_one];linarith) (f.weights.pos _)
  exact ha.le p hp j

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

lemma prime_factors_le (hd : d ∣ n) (hn : 0 < n) : d.primeFactors ⊆ n.primeFactors := by
  intro p hp
  obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp,hpd.trans hd,hn.ne'⟩

lemma basket_smooth (hl : 1 ≤ log H) (hd : d ∈ basket H) :
    smooth (Spectrum.both H) d :=
  ⟨Nat.pos_of_ne_zero ((mem_basket hl).mp hd).1.ne_zero,((mem_basket hl).mp hd).2.1⟩

lemma take_le (hw : Weight W) (hl : 1 ≤ log H) (hn : 0 < n) :
    takeAt W H n ≤ ∏ p ∈ n.primeFactors ∩ Spectrum.both H, (1+W p) := by
  let D := n.divisors ∩ basket H
  have he (m : ℕ) (hm : m ∈ D) :
      ∏ p ∈ m.primeFactors,p = m :=
    Nat.prod_primeFactors_of_squarefree ((mem_basket hl).mp (mem_inter.mp hm).2).1
  have hi : Set.InjOn Nat.primeFactors ↑D := by
    intro m hm r hr hmr
    exact (he m hm).symm.trans (by rw [hmr,he r hr])
  have hs : D.image Nat.primeFactors ⊆ (n.primeFactors ∩ Spectrum.both H).powerset := by
    intro U hU
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hU
    obtain ⟨hd,hb⟩ := mem_inter.mp hm
    exact mem_powerset.mpr (subset_inter (prime_factors_le (Nat.mem_divisors.mp hd).1 hn)
      (basket_smooth hl hb).2)
  rw [prod_one_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => prod_nonneg fun _ _ => hw.pos _))
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl fun m hm => by
    rw [← weight_prod hw (factors_prime m),he m hm])

lemma take_minor (hw : Weight W) (hl : 1 ≤ log H) (hn : 0 < n) :
    takeAt W H n ≤ prodAt (major W 0) n := by
  have hh : n.primeFactors ∩ Spectrum.both H ⊆ n.primeFactors := inter_subset_left
  refine (take_le hw hl hn).trans (le_trans ?_
    (show (∏ p ∈ n.primeFactors, (1+W p)) ≤ prodAt (major W 0) n from ?_))
  · exact prod_le_prod_of_subset_of_one_le₀ hh (fun p _ => add_nonneg zero_le_one (hw.pos _))
      (fun p _ _ => le_add_of_nonneg_right (hw.pos p))
  refine prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (hw.pos _)) ?_
  intro p hp
  refine le_trans ?_ (major_monotone hw 0 p (Nat.one_le_iff_ne_zero.mpr (factor_nonzero hp)))
  simp [major,poly,sum_range_succ,hw.one]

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

def presented (W : ℕ → ℝ) (H : ℕ) (S : Finset ℕ) (n : ℕ) := model S W n * takeAt W H n

lemma presented_nn (hw : Weight W) (H : ℕ) (S : Finset ℕ) (n : ℕ) :
    0 ≤ presented W H S n := mul_nonneg (hw.pos _) (take_nn hw _ _)

lemma presented_le (f : Form N k χ a) (hs : PrimeSet S) (hl : 1 ≤ log H) (hn : 0 < n) :
    presented (wt k a) H S n ≤ prodAt (marked (wt k a) S (Spectrum.both H)) n := by
  rw [marked_prod f hs]
  exact mul_le_mul_of_nonneg_left (take_le f.weights hl hn) (f.weights.pos _)

structure Estimates (W : ℕ → ℝ) (H : ℕ) (S : Finset ℕ) (C : ℝ) : Prop extends Data W H where
  parts : Cut H S (Spectrum.both H)
  head : S ⊆ primes H
  body : Spectrum.both H ⊆ primes H
  carrier : Spectrum.carriers H ⊆ primes H
  width : Pairs.mass (Spectrum.carriers H) ≤ 2*center H
  start : excess (atPowers W) S ≤ 1/10000*center H
  full : excess (atPowers W) (primes H) ≤ 1/10000*center H
  cost : |fee W H C S| ≤ log H ^ (-(4155/10000):ℝ)
  small : |adjust W S| ≤ log H ^ (1/10000:ℝ)
  balance : |fee W H C S * priceSum W H - adjust W S| ≤ log H ^ (-(44/10000):ℝ)
  price : priceSum W H ≤ log H ^ (4164/10000:ℝ)

lemma estimates (f : Form N k χ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ C ≥ K, ∀ w ≥ log H, w ≤ sizeAt (50/100) H →
      Estimates (wt k a) H (primes w) C := by
  obtain ⟨K,hK,h⟩ := balanced f
  have he : (0:ℝ)<1/10000 := by norm_num
  refine ⟨K,hK,?_⟩
  filter_upwards [data_eventual f,h,fee_small f,total_price f,cut_base,both_cap,carriers_cap,
    Model.mass_bound,horizon_zoom.cap,first_excess f he zero_lt_one,adjustment_small f he]
    with H hw hb hc hp ht h₁ h₂ hm hz he' ha C hC w hL hu
  have hl := zero_le_one.trans hw.hl
  have hd := ht w (hl.trans hL) hu
  simp only [Real.rpow_one] at he'
  have hh : log H ≤ H := (Real.log_le_self (Nat.cast_nonneg H))
  refine ⟨hw,hd,hd.head.trans (primes_mono hz),h₁,h₂,hm _ h₂,?_,?_,hc w hL hd C,ha w hL,
    hb C hC w hL hd,hp⟩
  · exact (le_abs_self _).trans (he' w hL)
  exact (le_abs_self _).trans (he' H hh)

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

def fewAt (W : ℕ → ℝ) (H : ℕ) := scaledPrime (atPowers W) (upperBand H) (1/100)
def manyAt (W : ℕ → ℝ) (H : ℕ) := scaledPrime (atPowers W) (Spectrum.both H) 2

lemma load_scale (W : ℕ → ℝ) (ht : T ⊆ primes H) (B : ℝ) :
    excess (scaledPrime (atPowers W) T B) (primes H) =
      excess (atPowers W) (primes H) + (B-1)*unionMass W T := by
  rw [excess_scaled _ ht]
  simp only [atPowers,pow_one,unionMass]

lemma Estimates.logpos (h : Estimates W H S C) : 0 < log H :=
  zero_lt_one.trans_le h.hl

lemma Estimates.fee_unit (h : Estimates W H S C) : |fee W H C S| ≤ 1 :=
  h.cost.trans (Real.rpow_le_one_of_one_le_of_nonpos h.hl (by norm_num))

lemma Estimates.load_few (h : Estimates W H S C) :
    excess (fewAt W H) (primes H) ≤ -(57/10000)*center H := by
  have ht : upperBand H ⊆ primes H := Subset.trans subset_union_right h.body
  rw [fewAt,load_scale _ ht]
  linarith only [h.full,(abs_le.mp h.upper).1,h.hy]

lemma Estimates.load_many (h : Estimates W H S C) :
    excess (manyAt W H) (primes H) ≤ 4163/10000*center H := by
  rw [manyAt,load_scale _ h.body]
  linarith only [h.full,(abs_le.mp h.toData.total).2]

lemma Estimates.load_stripped (h : Estimates W H S C) :
    excess (stripped W H) (primes H) ≤ -(4157/10000)*center H := by
  rw [stripped,load_scale _ h.body]
  linarith only [h.full,(abs_le.mp h.toData.total).1]

lemma Estimates.load_marked (h : Estimates W H S C) :
    excess (marked W S (Spectrum.both H)) (primes H) ≤ 4163/10000*center H := by
  rw [marked_excess _ h.parts.sep h.head h.body]
  linarith only [h.start,(abs_le.mp h.toData.total).2]

lemma Estimates.load_inside (h : Estimates W H S C) :
    excess (inside W S) (primes H) ≤ 1/10000*center H := by
  rw [inside,excess_retained _ h.head];exact h.start

lemma Estimates.major_presented (h : Estimates (wt k a) H S C) (f : Form N k χ a) (hn : 0 < n) :
    presented (wt k a) H S n ≤ prodAt (major (wt k a) 0) n :=
  (presented_le f h.parts.left h.hl hn).trans ((marked_under f h.parts.sep).prod_le _)

lemma Estimates.basket_model (h : Estimates W H S C) (hd : d ∈ basket H) (hn : 0 < n)
    (hdn : d ∣ n) : model S W (n/d) = model S W n := by
  have ht := basket_smooth h.hl hd
  have hu := ht.outside h.parts.left h.parts.sep
  have hi := Nat.div_pos (Nat.le_of_dvd hn hdn) ht.1
  have he := small_mul S ht.1.ne' hi.ne'
  rw [Nat.mul_div_cancel' hdn,small_avoid hu,one_mul] at he
  exact congrArg W he.symm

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

def badSquares (S : Finset ℕ) (H : ℕ) :=
  S.biUnion fun p => (Icc 1 H).filter fun n => p*p ∣ n

lemma count_squares (hs : PrimeSet S) (H : ℕ) :
    ((badSquares S H).card:ℝ) ≤ H * ∑ p ∈ S, 1 / (p:ℝ)^2 := by
  refine (Nat.cast_le.mpr (card_biUnion_le (s:=S) (t:=fun p =>
    (Icc 1 H).filter fun n => p*p ∣ n))).trans ?_
  rw [Nat.cast_sum,mul_sum]
  exact sum_le_sum fun p hp => by
    simpa only [Nat.cast_mul,sq] using multiples_card (Nat.mul_pos (hs p hp).pos (hs p hp).pos) H

lemma sparse_repeats : Sparse (fun H => badSquares (Spectrum.both H) H) := by
  intro E
  filter_upwards [both_tiny (-E)] with H hh
  rw [neg_neg] at hh
  exact (count_squares (both_prime H) H).trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg H))

lemma squarefree_head (hs : PrimeSet S) (hn : n ∈ Icc 1 H) (hb : n ∉ badSquares S H) :
    Squarefree (small S n) := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd => ?_
  have h₁ := small_smooth hs n
  have h₂ := h₁.2 (Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right p p).trans hd,h₁.1.ne'⟩)
  exact hb (mem_biUnion.mpr ⟨p,h₂,mem_filter.mpr
    ⟨hn,hd.trans (small_dvd hs (mem_Icc.mp hn).1)⟩⟩)

lemma head_factors (hs : PrimeSet S) (hn : 0 < n) :
    (small S n).primeFactors = n.primeFactors ∩ S := by
  have h₁ := small_smooth hs n
  refine Subset.antisymm (subset_inter (prime_factors_le (small_dvd hs hn) hn) h₁.2) ?_
  intro p hp
  obtain ⟨h₂,h₃⟩ := mem_inter.mp hp
  rw [← Nat.support_factorization,Finsupp.mem_support_iff,val_small hs h₃]
  exact factor_nonzero h₂

lemma legal_head (hl : 1 ≤ log H) (hn : n ∈ Icc 1 H) (hb : n ∉ badSquares (Spectrum.both H) H) :
    small (Spectrum.both H) n ∈ basket H ↔
    2 ≤ (n.primeFactors ∩ upperBand H).card ∧
      (n.primeFactors ∩ Spectrum.both H).card ≤ Spectrum.degree H := by
  have hs := both_prime H
  have hi : Spectrum.both H ∩ upperBand H = upperBand H := inter_eq_right.mpr subset_union_right
  rw [mem_basket hl,and_iff_right (squarefree_head hs hn hb),
    and_iff_right (small_smooth hs n).2,head_factors hs (mem_Icc.mp hn).1,inter_assoc,hi]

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

def totalOn (h : ℤ) (I : Finset ℕ) (W G : ℕ → ℝ) := ∑ n ∈ I, W n * G (hop h n)

lemma total_mono (hv : ∀ n, 0 ≤ V n) (hg : ∀ n, 0 ≤ G n) (hs : I ⊆ T)
    (he : ∀ n ∈ I, W n ≤ V n) : totalOn h I W G ≤ totalOn h T V G :=
  (sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (he n hn) (hg (hop h n))).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => mul_nonneg (hv n) (hg _)))

lemma total_bound (hp : Partner h W G r₀) (hs : I ⊆ link h H) (ha : Under A U)
    (he : ∀ n ∈ I, V n ≤ prodAt A n) :
    totalOn h I V G ≤ jointSum h H (prodAt A) G :=
  total_mono ha.prod_nn hp.nonneg hs he

lemma total_smul (h : ℤ) (I : Finset ℕ) (W G : ℕ → ℝ) (c : ℝ) :
    totalOn h I (fun n => c*W n) G = c*totalOn h I W G := by
  simp only [totalOn,mul_assoc,mul_sum]

lemma total_add (h : ℤ) (I : Finset ℕ) (W V G : ℕ → ℝ) :
    totalOn h I (fun n => W n+V n) G = totalOn h I W G + totalOn h I V G := by
  simp only [totalOn,add_mul,sum_add_distrib]

lemma total_corr (hg : Test G g) (hi : I ⊆ link h H) (hb : ∀ n ∈ I, ‖b₁ n‖ ≤ W n) :
    ‖corr h I b₁ g‖ ≤ totalOn h I W G := corr_nn hg hi hb

lemma total_le (hg : ∀ n, 0 ≤ G n) (he : ∀ n ∈ I, W n ≤ V n) :
    totalOn h I W G ≤ totalOn h I V G :=
  sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (he n hn) (hg _)

lemma total_two (hg : ∀ n, 0 ≤ G n) (he : ∀ n ∈ I, W n ≤ x*V n + y*F n) :
    totalOn h I W G ≤ x*totalOn h I V G + y*totalOn h I F G := by
  refine (total_le (h:=h) hg he).trans_eq ?_
  rw [total_add,total_smul,total_smul]

lemma total_two_corr (hg : Test G g) (hi : I ⊆ link h H)
    (he : ∀ n ∈ I, ‖b₁ n‖ ≤ x*V n + y*F n) :
    ‖corr h I b₁ g‖ ≤ x*totalOn h I V G + y*totalOn h I F G := by
  refine (total_corr hg hi he).trans_eq ?_
  rw [total_add,total_smul,total_smul]

lemma Partner.charge (hp : Partner h W G r₀) (J : ℕ) (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ I ⊆ link h H, ∀ A, Under A (major W J) →
      ∀ E : ℝ, excess A (primes H) ≤ E * center H →
      totalOn h I (prodAt A) G ≤ rate H (r₀+E+ε) := by
  filter_upwards [hp.full J ε he] with H hh I hi A ha E he
  exact (total_bound hp hi ha (fun _ _ => le_rfl)).trans (hh _ ha E he)

lemma weighted_rate (hl : 0 < log H) (hx : x ≤ log H ^ E) (hx' : 0 ≤ x)
    (hy : y ≤ rate H D) : x*y ≤ rate H (D+E) :=
  (mul_comm x y).le.trans ((mul_le_mul hy hx hx' (rate_nn _ _)).trans_eq (rate_mul hl D E))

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

def visible (W : ℕ → ℝ) (H n : ℕ) :=
  if small (Spectrum.both H) n ∈ basket H then W n else 0

lemma visible_le (hw : Weight W) (H n : ℕ) :
    0 ≤ visible W H n ∧ visible W H n ≤ W n := by
  rw [visible]; split <;> simp [hw.pos]

lemma drop_at (hw : Weight W) (hl : 1 ≤ log H) (hn : n ∈ Icc 1 H)
    (hs : n ∉ badSquares (Spectrum.both H) H) :
    W n - visible W H n ≤ 100 * prodAt (fewAt W H) n +
      log H ^ (-5:ℝ) * prodAt (manyAt W H) n := by
  have hp := (mem_Icc.mp hn).1
  have hu := hw.pos n
  have ht := zero_lt_one.trans_le hl
  rw [fewAt,manyAt,scaled_count W hw _ _ hp,scaled_count W hw _ _ hp,
    visible]
  simp only [legal_head hl hn hs]
  split
  · rw [sub_self];positivity
  next he =>
    rw [sub_zero]
    rcases lt_or_ge (n.primeFactors ∩ upperBand H).card 2 with h|h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [← mul_assoc]
      exact le_mul_of_one_le_left hu (tilt_few h)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hu (tilt_many hl (lt_of_not_ge (fun hc => he ⟨h,hc⟩)))

theorem drop_bound (f : Form N k χ a) (hp : Partner h (wt k a) G r₀) :
    ∀ᶠ H : ℕ in atTop, ∀ S C, Estimates (wt k a) H S C →
      ∀ I ⊆ link h H, (∀ n ∈ I, n ∉ badSquares (Spectrum.both H) H) →
      totalOn h I (fun n => wt k a n - visible (wt k a) H n) G ≤ rate H (r₀-5/1000) := by
  have he : (0:ℝ)<1/10000 := by norm_num
  filter_upwards [hp.charge 0 he,hp.charge 1 he,rate_compare 101
    (show r₀+ -(57/10000)+1/10000 < r₀-5/1000 by linarith)] with H ha hb ht S C hw I hi hs
  have hu := ha I hi (fewAt (wt k a) H)
    ((powers_under f.weights 0).scale _ (by norm_num) (by norm_num)) _ hw.load_few
  have hv := hb I hi (manyAt (wt k a) H) (scaled_up f _) _ hw.load_many
  have hx := weighted_rate hw.logpos (le_refl (log H ^ (-5:ℝ)))
    (Real.rpow_nonneg hw.logpos.le _) hv
  have hy := hx.trans (rate_mono hw.hl (show r₀+4163/10000+1/10000 + -5 ≤
    r₀ + -(57/10000)+1/10000 by linarith))
  refine (total_two hp.nonneg (fun n hn => drop_at f.weights hw.hl (link_left _ _ (hi hn))
    (hs n hn))).trans ?_
  linarith only [hu,hy,ht]

end OGP.Model
end
end
