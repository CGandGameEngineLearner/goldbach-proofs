import Conjectures.Goldbach.Ogp06ModelDivisor.Ripple.Mark
import Conjectures.Goldbach.Ogp06ModelDivisor.Discard.Good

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

def selectOne (A : ℕ → ℕ → ℝ) (T : Finset ℕ) (n : ℕ) :=
  ∑ p ∈ n.primeFactors ∩ T, prodAt A (n/p)

lemma single_sum (ha : Under A U) (T : Finset ℕ) (n : ℕ) :
    selectOne A T n ≤ 10000 * prodAt (lifted A T) n := by
  let B (p) := liftTerm A T p (n.factorization p)
  let F (p) := A p (n.factorization p)
  let L := n.primeFactors ∩ T
  have hi : Set.InjOn (fun p : ℕ => ({p} : Finset ℕ)) ↑L :=
    fun _ _ _ _ he => singleton_injective he
  have he : L.image (fun p => ({p}:Finset ℕ)) ⊆ n.primeFactors.powerset := by
    intro S hS
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hS
    exact mem_powerset.mpr (singleton_subset_iff.mpr (mem_inter.mp hp).1)
  have ht : (1/10000:ℝ)*selectOne A T n ≤ prodAt (lifted A T) n := by
    change _ ≤ ∏ p ∈ n.primeFactors, (B p + F p)
    rw [prod_add]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he ?_)
    · rw [sum_image hi,selectOne,mul_sum]
      refine le_of_eq (sum_congr rfl fun p hp => ?_)
      obtain ⟨hv,hw⟩ := mem_inter.mp hp
      rw [prodAt_div ha hv,prod_singleton]
      simp only [B,F,liftTerm,ite_eq_left (And.intro hw (factor_nonzero hv)),mul_assoc]
    intro S hS _
    have hs := mem_powerset.mp hS
    exact mul_nonneg (prod_nonneg fun p hp =>
      ha.lift_nn T (factors_prime n p (hs hp)) _) (prod_nonneg fun p hp =>
      ha.nn p (factors_prime n p (mem_sdiff.mp hp).1) _)
  linarith only [ht]

lemma ripple_eq (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S : Finset ℕ) (σ : Finset Mode) (hn : 0 < n) :
    ripple W H C S σ n = ∑ p ∈ n.primeFactors ∩ Spectrum.carriers H,
      correction W H σ p * (trail W H C S (n/p):ℂ) := by
  have ht : n.primeFactors ∩ Spectrum.carriers H ⊆ n.divisors := fun p hp =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp (mem_inter.mp hp).1).2.1,hn.ne'⟩
  refine (sum_subset ht ?_).symm
  intro p hp h
  have he : p ∉ Spectrum.carriers H := fun h' =>
    h (mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(carrier_mem.mp h').1,
      (Nat.mem_divisors.mp hp).1,hn.ne'⟩,h'⟩)
  simp [correction,he]

lemma ripple_le (f : Form N k χ a) (he : Estimates (wt k a) H S C)
    (hp : Projected (wt k a) H x y σ) (hn : 0 < n) :
    ‖ripple (wt k a) H C S σ n‖ ≤ 2*log H ^ (407/1000:ℝ) *
      (selectOne (stripped (wt k a) H) (Spectrum.carriers H) n + |fee (wt k a) H C S| *
      selectOne (inside (wt k a) S) (Spectrum.carriers H) n) := by
  have hl := he.logpos
  rw [ripple_eq _ _ _ _ _ hn,selectOne,selectOne,mul_sum,← sum_add_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hh => ?_)
  obtain ⟨h₁,h₂,-⟩ := Nat.mem_primeFactors.mp (mem_inter.mp hh).1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (corr_bd he.hl hp p) (trail_dom f he.parts C (Nat.div_pos
    (Nat.le_of_dvd hn h₂) h₁.pos)) (abs_nonneg _) (by positivity)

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

lemma Partner.lift_mark (hp : Partner h (wt k a) G r₀) (f : Form N k χ a) :
    ∀ᶠ H : ℕ in atTop, ∀ S C, Estimates (wt k a) H S C → ∀ I ⊆ link h H,
    ∀ A, Under A (major (wt k a) 0) → ∀ E : ℝ, excess A (primes H) ≤ E * center H →
      totalOn h I (selectOne A (Spectrum.carriers H)) G ≤
        10000 * rate H (r₀+E+3/10000) := by
  filter_upwards [hp.charge 1 (show (0:ℝ)<1/10000 by norm_num)]
    with H hh S C he I hi A ha E hE
  have hu := ha.lifted_le (major_tame f 0) (Spectrum.carriers H)
  rw [pad_major,Nat.add_zero] at hu
  have hv : excess (lifted A (Spectrum.carriers H)) (primes H) ≤ (E+2/10000)*center H := by
    rw [lift_excess ha (primeSet_primes _) he.carrier]
    linarith only [hE,he.width]
  have ht := hh I hi _ hu _ hv
  rw [show r₀+(E+2/10000)+1/10000=r₀+E+3/10000 by ring] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num))
  rw [← total_smul]
  exact total_le hp.nonneg (fun _ _ => single_sum ha _ _)

lemma ripple_cost (hl : 1 ≤ log H) (hc : 0 ≤ c) (he : c ≤ log H ^ (-(4155/10000):ℝ))
    (ha : x ≤ 10000 * rate H (r₀ + -(4157/10000)+3/10000))
    (hb : y ≤ 10000 * rate H (r₀+1/10000+3/10000)) :
    2*log H ^ (407/1000:ℝ) * (x+c*y) ≤ 40000 * rate H (r₀-81/10000) := by
  have hp := zero_lt_one.trans_le hl
  have h₁ := ha.trans (mul_le_mul_of_nonneg_left
    (rate_mono hl (show r₀+ -(4157/10000)+3/10000 ≤ r₀-4151/10000 by linarith))
    (by norm_num))
  have h₂ : c*y ≤ 10000 * rate H (r₀-4151/10000) := by
    refine (mul_le_mul_of_nonneg_left hb hc).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (weighted_rate hp he hc le_rfl).trans (rate_mono hl (by linarith))
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (show 0 ≤ 2*log H^(407/1000:ℝ) by positivity)).trans_eq ?_
  rw [show r₀-81/10000 = r₀-4151/10000+407/1000 by ring,← rate_mul hp]
  ring

theorem ripple_bound (f : Form N k χ a) (hp : Partner h (wt k a) G r₀) :
    ∀ᶠ H : ℕ in atTop, ∀ S C, Estimates (wt k a) H S C →
      ∀ I ⊆ link h H, ∀ σ x y, Projected (wt k a) H x y σ →
      totalOn h I (fun n => ‖ripple (wt k a) H C S σ n‖) G ≤ rate H (r₀-7/1000) := by
  filter_upwards [hp.lift_mark f,rate_compare 40000 (show r₀-81/10000 < r₀-7/1000 by linarith)]
    with H hh ht S C he I hi σ x y hσ
  have ha := hh S C he I hi _ (stripped_under f.weights H) _ he.load_stripped
  have hb := hh S C he I hi _ (inside_under f S) _ he.load_inside
  refine (total_le hp.nonneg (fun n hn => ripple_le f he hσ (link_mem.mp (hi hn)).1.1)).trans ?_
  rw [total_smul,total_add,total_smul]
  exact (ripple_cost he.hl (abs_nonneg _) he.cost ha hb).trans ht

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

def disparity (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S : Finset ℕ) (σ : Finset Mode) (n : ℕ) :=
  centered W H C S n - action W H C S σ n

lemma outside_estimate (f : Form N k χ a) (hp : Partner h (wt k a) G r₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ S C, K ≤ C → Estimates (wt k a) H S C →
      ∀ I ⊆ link h H, I ⊆ excluded (wt k a) C H →
      ∀ σ x y, Projected (wt k a) H x y σ →
      ∀ g, Test G g → ‖corr h I (disparity (wt k a) H C S σ) g‖ ≤ rate H (r₀-1) := by
  obtain ⟨K,hK,ht⟩ := excluded_light f hp 1 (r₀-112)
  refine ⟨K,hK,?_⟩
  filter_upwards [ht,logs.eventually_ge_atTop 4] with H hh hl S C hc hw I hi he σ x y hσ g hg
  refine (total_corr hg hi (fun n hn => centered_action f hw hl hσ
    (link_mem.mp (hi hn)).1.1)).trans ?_
  rw [total_smul]
  have hv := hw.logpos
  exact (weighted_rate hv le_rfl (show 0 ≤ log H ^ (111:ℝ) by positivity)
    (hh C hc I hi he)).trans (rate_mono hw.hl (by linarith))

lemma inside_estimate (f : Form N k χ a) (hp : Partner h (wt k a) G r₀) :
    ∀ᶠ H : ℕ in atTop, ∀ S C, Estimates (wt k a) H S C →
      ∀ I ⊆ link h H, (∀ n ∈ I, n ∉ excluded (wt k a) C H) →
      ∀ σ x y, Projected (wt k a) H x y σ →
      ∀ g, Test G g → ‖corr h I (disparity (wt k a) H C S σ) g‖ ≤
        2*rate H (r₀-5/1000) := by
  filter_upwards [basket_tiny,drop_bound f hp,ripple_bound f hp]
    with H ht hd hr S C hw I hi he σ x y hσ g hg
  refine (total_corr hg hi (fun n hn => act_diff f hw (link_left _ _ (hi hn))
    (he n hn) ht σ)).trans ?_
  rw [total_add,two_mul]
  exact add_le_add (hd S C hw I hi (fun n hn hh => he n hn
    (mem_union_left _ (mem_union_right _ hh))))
    ((hr S C hw I hi σ x y hσ).trans (rate_mono hw.hl (by linarith)))

lemma disparity_sub (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S : Finset ℕ) (σ : Finset Mode)
    (h : ℤ) (I : Finset ℕ) (g : ℕ → ℂ) :
    corr h I (centered W H C S) g - corr h I (action W H C S σ) g =
      corr h I (disparity W H C S σ) g :=
  (corr_sub h I (centered W H C S) (action W H C S σ) g).symm

lemma split_three (P : ℕ → Prop) [DecidablePred P]
    (h₁ : ‖corr h (I.filter P) b₁ g‖ ≤ R)
    (h₂ : ‖corr h (I.filter fun n => ¬P n) b₁ g‖ ≤ 2*R) : ‖corr h I b₁ g‖ ≤ 3*R := by
  rw [corr,sum_filter_add_sum_filter_not I P _ |>.symm]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

lemma exchange_estimate (f : Form N k χ a) (hp : Partner h (wt k a) G r₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ S C, K ≤ C → Estimates (wt k a) H S C →
      ∀ I ⊆ link h H, ∀ σ x y, Projected (wt k a) H x y σ →
      ∀ g, Test G g → ‖corr h I (centered (wt k a) H C S) g -
        corr h I (action (wt k a) H C S σ) g‖ ≤ 3*rate H (r₀-5/1000) := by
  obtain ⟨K,hK,hh⟩ := outside_estimate f hp
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,inside_estimate f hp] with H ho hu S C hc he I hi σ x y hσ g hg
  rw [disparity_sub]
  have hv := (ho S C hc he (I.filter fun n => n ∈ excluded (wt k a) C H) ((filter_subset _ _).trans hi)
    (fun _ hn => (mem_filter.mp hn).2) σ x y hσ g hg).trans
    (rate_mono he.hl (show r₀-1 ≤ r₀-5/1000 by linarith))
  exact split_three (fun n => n ∈ excluded (wt k a) C H) hv (hu S C he (I.filter fun n => n ∉ excluded (wt k a) C H) ((filter_subset _ _).trans hi)
    (fun _ hn => (mem_filter.mp hn).2) σ x y hσ g hg)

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

lemma regular_join (P : ℕ → Prop) [DecidablePred P] (z : ℂ)
    (h₁ : ‖corr h (I.filter P) b₁ g-z‖ ≤ 3*R)
    (h₂ : ‖z‖ ≤ R) (h₃ : ‖corr h (I.filter fun n => ¬ P n) b₁ g‖ ≤ R) :
    ‖corr h I b₁ g‖ ≤ 5*R := by
  rw [corr,← sum_filter_add_sum_filter_not I P]
  refine (norm_add_le _ _).trans ?_
  have hu := (norm_le_norm_sub_add _ z).trans (add_le_add h₁ h₂)
  exact (add_le_add hu h₃).trans_eq (by ring)

lemma regular_restore (f : Form N k χ a) (hp : Partner h (wt k a) G r₀) (i : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ S C, Estimates (wt k a) H S C → ∀ x, Limits h H x →
      ∀ g, Test G g → ∀ z : ℂ, ‖z‖ ≤ rate H (r₀-1) →
      ‖corr h (regularSet h H i x) (centered (wt k a) H C S) g-z‖ ≤
        3*rate H (r₀-5/1000) →
      ‖corr h (indices h x) (centered (wt k a) H C S) g‖ ≤ rate H (r₀-49/10000) := by
  filter_upwards [atyp_centered f hp i,rate_compare 5 (show r₀-5/1000 < r₀-49/10000 by linarith)]
    with H ht hu S C he x hx g hg z hz hv
  refine le_trans (regular_join (fun n => ASingle.Typical poolParam H i (hop h n)) z hv
    (hz.trans (rate_mono he.hl (by linarith))) ?_) hu
  exact (ht S C he ((indices h x).filter fun n => ¬ ASingle.Typical poolParam H i (hop h n))
    ((filter_subset _ _).trans hx.sub)
    (fun n hn => (mem_filter.mp hn).2) g hg).trans (rate_mono he.hl (by linarith))

theorem type_two (f : Form N k χ a) (hn : ¬ CM a) (hh : h ≠ 0)
    (hp : Partner h (wt k a) G r₀) :
    ∃ (C : ℝ) (p : ℕ), ∀ᶠ H : ℕ in atTop, ∀ w ≥ log H, (log H ^ (p:ℝ))^3 ≤ w →
      w ≤ sizeAt (50/100) H → Estimates (wt k a) H (primes w) C ∧
      ∀ x, Limits h H x → ∀ g, Test G g →
        ‖corr h (indices h x) (centered (wt k a) H C (primes w)) g‖ ≤ rate H (r₀-49/10000) := by
  obtain ⟨K,hK,he⟩ := estimates f
  obtain ⟨B,hB,hb⟩ := exchange_estimate f hp
  let C := 1+K+B
  obtain ⟨i,j,p,ht⟩ := bilinear f hn hh hp (show 1 ≤ C by unfold C;linarith) (r₀-1)
  refine ⟨C,p,?_⟩
  filter_upwards [he,hb,ht,regular_restore f hp i,regular_restore f hp j]
    with H he hb ht hi hj w hw hw' hw''
  have hcar := he C (by unfold C;linarith) w hw hw''
  refine ⟨hcar,fun x hx g hg => ?_⟩
  obtain ⟨l,σ,hl,hσ,hu⟩ := ht w hw hw' (hw''.trans (sizeAt_mono hcar.hl (by norm_num)))
    hcar.parts x hx
  have he' := hb _ C (by unfold C;linarith) hcar _ (hx.regular l) _ _ _ hσ g hg
  rcases hl with rfl|rfl
  · exact hi _ C hcar _ hx g hg _ (hu g hg) he'
  exact hj _ C hcar _ hx g hg _ (hu g hg) he'

end OGP.Model
end
end
