import Conjectures.Goldbach.Ogp06ModelDivisor.Contract.Lobe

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

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

def lowerBand (H : ℕ) := band (sizeAt (50/100) H) (sizeAt (91/100) H)
def upperBand (H : ℕ) := band (sizeAt (94/100) H) (sizeAt (946/1000) H)
def both (H : ℕ) := lowerBand H ∪ upperBand H
def degree (H : ℕ) := ⌊50*center H⌋₊
def basket (H : ℕ) := portion (lowerBand H) (upperBand H) (degree H)
def offset (H : ℕ) := log H ^ (93/100:ℝ)
def stride (H : ℕ) := log H ^ (948/1000:ℝ)
def carriers (H : ℕ) := energyBand (offset H) (stride H)

lemma lower_mem : p ∈ lowerBand H ↔ p.Prime ∧ sizeAt (50/100) H < p ∧
    (p:ℝ) ≤ sizeAt (91/100) H := arena_mem

lemma upper_mem : p ∈ upperBand H ↔ p.Prime ∧ sizeAt (94/100) H < p ∧
    (p:ℝ) ≤ sizeAt (946/1000) H := arena_mem

lemma both_prime (H : ℕ) : PrimeSet (both H) := by
  intro p hp
  exact (mem_union.mp hp).elim (fun h => (lower_mem.mp h).1) (fun h => (upper_mem.mp h).1)

lemma disjoint_bands (hl : 1 ≤ log H) : Disjoint (lowerBand H) (upperBand H) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  exact (upper_mem.mp hq).2.1.not_ge ((lower_mem.mp hp).2.2.trans (sizeAt_mono hl (by norm_num)))

lemma both_mem (hl : 1 ≤ log H) (hp : p ∈ both H) :
    p.Prime ∧ sizeAt (50/100) H < p ∧ (p:ℝ) ≤ sizeAt (946/1000) H := by
  refine ⟨both_prime H p hp,?_⟩
  rcases mem_union.mp hp with h|h
  · exact ⟨(lower_mem.mp h).2.1,(lower_mem.mp h).2.2.trans (sizeAt_mono hl (by norm_num))⟩
  exact ⟨(sizeAt_mono hl (by norm_num)).trans_lt (upper_mem.mp h).2.1,(upper_mem.mp h).2.2⟩

lemma mem_basket (hl : 1 ≤ log H) :
    n ∈ basket H ↔ Squarefree n ∧ n.primeFactors ⊆ both H ∧
      2 ≤ (n.primeFactors ∩ upperBand H).card ∧ n.primeFactors.card ≤ degree H :=
  portion_mem (both_prime H) (disjoint_bands hl)

lemma offset_le (hl : 1 ≤ log H) : offset H ≤ stride H :=
  Real.rpow_le_rpow_of_exponent_le hl (by norm_num)

lemma stride_big (hl : 1 ≤ log H) : 1 ≤ stride H := Real.one_le_rpow hl (by norm_num)

lemma carrier_mem : p ∈ carriers H ↔ p.Prime ∧ exp (offset H) < p ∧
    (p:ℝ) ≤ exp (offset H + stride H) := arena_mem

lemma carrier_sub (hl : 1 ≤ log H) : upperBand H ⊆ carriers H := by
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := upper_mem.mp hp
  have hl' := zero_lt_one.trans_le hl
  refine carrier_mem.mpr ⟨h₁,(sizeAt_mono hl (by norm_num)).trans_lt h₂,h₃.trans ?_⟩
  refine Real.exp_le_exp.mpr ((Real.rpow_le_rpow_of_exponent_le hl
    (show (946/1000:ℝ) ≤ 948/1000 by norm_num)).trans ?_)
  exact le_add_of_nonneg_left (by unfold offset;positivity)

lemma carrier_cap : ∀ᶠ H : ℕ in atTop,
    exp (offset H + stride H) ≤ sizeAt (95/100) H := by
  filter_upwards [compare_power 2 (show (948/1000:ℝ)<95/100 by norm_num),
    logs.eventually_ge_atTop 1] with H hu hl
  exact Real.exp_le_exp.mpr ((add_le_add (offset_le hl) le_rfl).trans (by rw [← two_mul];exact hu))

lemma both_good (f : Form N k χ₀ a₀) :
    ∀ᶠ H : ℕ in atTop, ∀ p ∈ both H, Model.Good (wt k a₀) p := by
  obtain ⟨P,hP⟩ := eventually_atTop.1 (good_eventual f)
  filter_upwards [logs.eventually_ge_atTop 1,
    (size_grow (show (0:ℝ)<50/100 by norm_num)).eventually_ge_atTop P] with H hl hu p hp
  have he := both_mem hl hp
  exact hP p (Nat.cast_le.mp (hu.trans he.2.1.le)) he.1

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

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma slower (C : ℝ) (hc : 0 < C) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, C*center H ≤ log H ^ δ := by
  filter_upwards [center_beats 1 (log C) hd,logs.eventually_gt_atTop 0,
    centers.eventually_gt_atTop 0] with H hh hl hy
  rw [log_power hl,← Real.log_le_iff_le_exp (by positivity),Real.log_mul hc.ne' hy.ne']
  linarith only [hh]

lemma slower_mul (C : ℝ) (hc : 0 < C) (hd : α < β) :
    ∀ᶠ H : ℕ in atTop, C*center H * log H ^ α ≤ log H ^ β := by
  filter_upwards [slower C hc (sub_pos.mpr hd),logs.eventually_gt_atTop 0] with H hh hl
  rw [Real.rpow_sub hl] at hh
  exact (le_div_iff₀ (by positivity)).mp hh

lemma band_prec (hw : MertensLaw W) (ha : 0 < α) (hb : α < β) (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, |unionMass W (band (sizeAt α H) (sizeAt β H)) -
      (β-α)*center H| ≤ ε*center H := by
  obtain ⟨C,-,h⟩ := hw.band_bound ha hb
  filter_upwards [h,Model.center_top he C] with _ hh ht using hh.trans ht

structure Data (W : ℕ → ℝ) (H : ℕ) : Prop where
  weights : Weight W
  big : 4 ≤ H
  hl : 1 ≤ log H
  hy : 1000 ≤ center H
  good : ∀ p ∈ both H, Model.Good W p
  lower : |unionMass W (lowerBand H) - 410/1000*center H| ≤ 1/10000*center H
  upper : |unionMass W (upperBand H) - 6/1000*center H| ≤ 1/10000*center H
  simple : Pairs.mass (lowerBand H) ≤ 411/1000*center H

theorem data_eventual (f : Form N k χ₀ a₀) :
    ∀ᶠ H : ℕ in atTop, Data (wt k a₀) H := by
  have h₁ := band_prec (weighted_mertens f) (show (0:ℝ)<50/100 by norm_num)
    (show (50/100:ℝ)<91/100 by norm_num) (show (0:ℝ)<1/10000 by norm_num)
  have h₂ := band_prec (weighted_mertens f) (show (0:ℝ)<94/100 by norm_num)
    (show (94/100:ℝ)<946/1000 by norm_num) (show (0:ℝ)<1/10000 by norm_num)
  have h₃ := band_prec plain_mertens (show (0:ℝ)<50/100 by norm_num)
    (show (50/100:ℝ)<91/100 by norm_num) (show (0:ℝ)<1/1000 by norm_num)
  filter_upwards [h₁,h₂,h₃,both_good f,eventually_ge_atTop 4,logs.eventually_ge_atTop 1,
    centers.eventually_ge_atTop 1000] with H hh ht hu hg hH hl hy
  refine ⟨f.weights,hH,hl,hy,hg,?_,?_,?_⟩
  · rw [show (410/1000:ℝ)=91/100-50/100 by norm_num]
    exact hh
  · rw [show (6/1000:ℝ)=946/1000-94/100 by norm_num]
    exact ht
  rw [plain_mass] at hu
  unfold lowerBand
  linarith only [(abs_le.mp hu).2]

lemma Data.total (h : Data W H) :
    |unionMass W (both H) - 416/1000*center H| ≤ 2/10000*center H := by
  rw [both,unionMass,sum_union (disjoint_bands h.hl),abs_le]
  have hh := abs_le.mp h.lower
  have hu := abs_le.mp h.upper
  unfold unionMass at hh hu
  constructor <;> linarith only [hh.1,hh.2,hu.1,hu.2]

lemma Data.mass (h : Data W H) (hs : S ⊆ both H) : unionMass W S ≤ center H := by
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => div_nonneg (h.weights.pos p) (by positivity))).trans ?_
  change unionMass W (both H) ≤ _
  linarith only [(abs_le.mp h.total).2,h.hy]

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

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma Data.piece (h : Data W H) (hp : p ∈ both H) : W p / p ≤ 1 := by
  have he := h.good _ hp
  have hu : (8:ℝ) ≤ p := by exact_mod_cast he.2.1
  exact div_le_one_of_le₀ (by linarith only [he.prime,hu]) (Nat.cast_nonneg _)

lemma small_sq (D : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ W, Data W H → ∀ S ⊆ both H,
    costSq W S ≤ log H ^ (-D) := by
  filter_upwards [sizeAt_pow (show (0:ℝ)<50/100 by norm_num) (D+1),
    slower 4 (by norm_num) (show (0:ℝ)<1 by norm_num)] with H ht hu W hw S hS
  have hl := zero_lt_one.trans_le hw.hl
  rw [Real.rpow_one] at hu
  have hx (p : ℕ) (hp : p ∈ S) : W p / p ≤ 4 / log H ^ (D+1) :=
    div_le_div₀ (by norm_num) (hw.good p (hS hp)).prime (by positivity)
      (ht.trans (both_mem hw.hl (hS hp)).2.1.le)
  refine le_trans ?_ (show 4 / log H ^ (D+1) * center H ≤ log H ^ (-D) from ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.mass hS) (by positivity))
    rw [unionMass,mul_sum]
    exact sum_le_sum fun p hp => by
      rw [sq];exact mul_le_mul_of_nonneg_right (hx p hp) (div_nonneg (hw.weights.pos _) (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← Real.rpow_add hl,
    show -D+(D+1)=1 by ring,Real.rpow_one]
  exact hu

lemma degree_le (hy : 0 ≤ center H) : (degree H:ℝ) ≤ 50*center H :=
  Nat.floor_le (by positivity)

lemma budget : ∀ᶠ H : ℕ in atTop, ∀ W, Data W H →
    ((degree H:ℝ)+1) * exp (unionMass W (lowerBand H) + unionMass W (upperBand H) -
    22/1000*center H + costSq W (lowerBand H)/2) ≤ log H ^ (396/1000:ℝ) := by
  filter_upwards [small_sq 0,slower 51 (by norm_num) (show (0:ℝ)<1/1000 by norm_num)]
    with H hh hu W hw
  have hl := zero_lt_one.trans_le hw.hl
  have hy : 1000 ≤ center H := hw.hy
  have hv := hh W hw (lowerBand H) subset_union_left
  rw [neg_zero,Real.rpow_zero] at hv
  have hx : (degree H:ℝ)+1 ≤ log H ^ (1/1000:ℝ) :=
    le_trans (by linarith only [degree_le (H:=H) (by linarith),hy]) hu
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans ?_
  rw [log_power hl,← Real.exp_add,log_power hl,Real.exp_le_exp]
  linarith only [(abs_le.mp hw.lower).2,(abs_le.mp hw.upper).2,hv,hy]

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

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma region_log (hl : 1 ≤ log H) (hH : 0 < H) (ha : 49/100 ≤ α) (hb : α ≤ β)
    (hc : β ≤ 1) : region H (log H ^ α) (log H ^ β) := by
  refine ⟨Real.rpow_le_rpow_of_exponent_le hl ha,
    Real.rpow_le_rpow_of_exponent_le hl hb,?_⟩
  exact (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hl hc)).trans_eq
    (by rw [Real.rpow_one,Real.exp_log (Nat.cast_pos.mpr hH)])

lemma screen_eventual (hd : 1 ≤ D) (hk : 0 ≤ K) :
    ∀ᶠ H : ℕ in atTop, Screen H (offset H) (stride H) (log H ^ K) D := by
  filter_upwards [high_cancel hd,low_cancel hd,carrier_cap,eventually_ge_atTop 2,
    logs.eventually_ge_atTop 1,sizeAt_pow (show (0:ℝ)<93/100 by norm_num) (K+K)]
      with H hh hu hc hH hl ht
  refine ⟨⟨Real.rpow_le_rpow_of_exponent_le hl (by norm_num),
    le_add_of_nonneg_right (zero_le_one.trans (stride_big hl)),hc.trans ?_⟩,hH,?_,
    Real.one_le_rpow hl hk,stride_big hl,hh,hu⟩
  · exact (region_log hl (by omega) (show (49/100:ℝ) ≤ 95/100 by norm_num) le_rfl
      (by norm_num)).2.2
  rw [sq,← Real.rpow_add (zero_lt_one.trans_le hl)]
  exact ht

def Active (H : ℕ) (K : ℝ) (a : Mode) := a.InBox H (stride H) (log H ^ K) ∧
  log H ^ (6:ℝ) ≤ |freq (stride H) a.idx|

lemma active_flat (K : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ a, Active H K a →
    ∀ z : ℂ, ‖z‖ = 1 → Flat (lowerBand H) (fun q => z*a.val (stride H) q) := by
  filter_upwards [high_cancel le_rfl,eventually_ge_atTop 4,logs.eventually_ge_atTop 1,
    sizeAt_pow (show (0:ℝ)<50/100 by norm_num) K] with H hh hH hl ht a ha z hz
  exact flat_high hh hH hl hz a.pos (ha.1.1.trans ht) a.char
    (region_log hl (by omega) (by norm_num) (by norm_num) (by norm_num)) ha.1.2 ha.2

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

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma Data.compare_prime (h : Data W H) (hp : p ∈ upperBand H) :
    W p / p ≤ (4 * log H ^ (8/1000:ℝ)) * dust (stride H) p := by
  have hl := zero_lt_one.trans_le h.hl
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (upper_mem.mp hp).1.pos
  have ht : 0 < stride H := zero_lt_one.trans_le (stride_big h.hl)
  have hh : log H ^ (94/100:ℝ) ≤ log p := by
    rw [← Real.exp_le_exp,Real.exp_log hp']
    exact (upper_mem.mp hp).2.1.le
  have he : 4 * log H ^ (8/1000:ℝ) * log H ^ (94/100:ℝ) = 4 * stride H := by
    rw [mul_assoc,← Real.rpow_add hl,show (8/1000:ℝ)+94/100=948/1000 by norm_num]
    rfl
  have hu := (h.good _ (mem_union_right _ hp)).prime
  calc
    _ ≤ 4 / (p:ℝ) := div_le_div_of_nonneg_right hu hp'.le
    _ = (4 * log H ^ (8/1000:ℝ)) * (log H ^ (94/100:ℝ)/p/stride H) := by
      rw [← mul_div_assoc,← mul_div_assoc,he];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hp'.le) ht.le) (by positivity)

lemma upper_budget : ∀ᶠ H : ℕ in atTop, ∀ W, Data W H →
    2 * (4 * log H ^ (8/1000:ℝ)) * unionMass W (upperBand H) ≤ log H ^ (9/1000:ℝ) := by
  filter_upwards [slower_mul 8 (by norm_num)
    (show (8/1000:ℝ)<9/1000 by norm_num)] with H hu W hw
  have hl := zero_lt_one.trans_le hw.hl
  refine le_trans ?_ hu
  rw [show ∀ x y : ℝ, 2*(4*x)*y=8*y*x by intros;ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hw.mass (S:=upperBand H) subset_union_right) (by norm_num)) (by positivity)

lemma card_control (hl : 1 ≤ log H) (hc : (s.card:ℝ) ≤ log H ^ D) :
    s.card * log H ^ (-D) ≤ 1 := by
  have ht := zero_lt_one.trans_le hl
  rw [Real.rpow_neg ht.le,← div_eq_mul_inv]
  exact div_le_one_of_le₀ hc (by positivity)

lemma upper_control (hd : 1 ≤ D) (hk : 0 ≤ K) : ∀ᶠ H : ℕ in atTop,
    ∀ W, Data W H → ∀ s : Finset Mode, (∀ a ∈ s, Active H K a) → Sep s →
    (s.card:ℝ) ≤ log H ^ D →
    mass2 s (beat W (upperBand H) (stride H)) ≤ log H ^ (9/1000:ℝ) := by
  filter_upwards [screen_eventual hd hk,upper_budget] with H hh hu W hw s hs hg hc
  have hl := zero_lt_one.trans_le hw.hl
  refine le_trans (hh.bessel (fun a ha => (hs a ha).1) hg (card_control hw.hl hc)
    hw.weights (carrier_sub hw.hl) ?_ (fun _ hp => hw.compare_prime hp)) (hu W hw)
  positivity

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

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

def target (W : ℕ → ℝ) (H : ℕ) := beat W (basket H) (stride H)

lemma active_bound (hd : 1 ≤ D) (hk : 0 ≤ K) : ∀ᶠ H : ℕ in atTop,
    ∀ W, Data W H → ∀ a, Active H K a →
      ‖target W H a‖ ≤ log H ^ (396/1000:ℝ) *
        (log H ^ (-D) + 3 * ‖beat W (upperBand H) (stride H) a‖^2) := by
  filter_upwards [budget,screen_eventual hd hk,small_sq D,active_flat K]
    with H hb hh hc hf W hw a ha
  have hl := zero_lt_one.trans_le hw.hl
  have h₁ : 409/1000*center H ≤ unionMass W (lowerBand H) := by
    linarith only [(abs_le.mp hw.lower).1,hw.hy]
  have he := cap_bound hw.weights (both_prime H) (disjoint_bands hw.hl)
    (fun _ hp => hh.unit ha.1 (carrier_sub hw.hl hp))
    (fun _ hp => hw.piece (mem_union_right _ hp)) (hf _ ha)
    (fun _ hp => (hw.good _ (mem_union_left _ hp)).prime) h₁ hw.simple hw.hy (degree H)
  rw [← mul_assoc] at he
  have hi : 0 ≤ costSq W (upperBand H) := sum_nonneg fun _ _ => sq_nonneg _
  exact he.trans (mul_le_mul (hb W hw) (add_le_add (hc W hw _ subset_union_right) le_rfl)
    (by positivity) (by positivity))

lemma combine_budget (hl : 1 ≤ L) (ha : 4*L^(405/1000:ℝ) ≤ L^(407/1000:ℝ))
    (hx : X ≤ 1) (hy : Y ≤ L^(9/1000:ℝ)) :
    L ^ (396/1000:ℝ) * (X+3*Y) ≤ L ^ (407/1000:ℝ) := by
  have ht := zero_lt_one.trans_le hl
  have he : L ^ (396/1000:ℝ) * (4*L^(9/1000:ℝ)) = 4*L^(405/1000:ℝ) := by
    rw [mul_left_comm,← Real.rpow_add ht];norm_num
  refine le_trans ?_ (he.le.trans ha)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hx,hy,Real.one_le_rpow hl (show (0:ℝ)≤9/1000 by norm_num)]

theorem mass_bound (hd : 1 ≤ D) (hk : 0 ≤ K) : ∀ᶠ H : ℕ in atTop,
    ∀ W, Data W H → ∀ s : Finset Mode, (∀ a ∈ s, Active H K a) → Sep s →
    (s.card:ℝ) ≤ log H ^ D → mass1 s (target W H) ≤ log H ^ (407/1000:ℝ) := by
  filter_upwards [active_bound hd hk,upper_control hd hk,compare_power 4
    (show (405/1000:ℝ)<407/1000 by norm_num)] with H hh hu he W hw s hs hg hc
  refine (sum_le_sum (s:=s) (fun a ha => hh _ hw a (hs a ha))).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  exact combine_budget hw.hl he (card_control hw.hl hc) (hu W hw s hs hg hc)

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

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma Sep.extend (hs : Sep s) (ht : ∀ b ∈ s, ¬ a₁.same b) : Sep (insert a₁ s) := by
  intro a ha b hb hne
  rcases mem_insert.mp ha with ha|ha <;> rcases mem_insert.mp hb with hb|hb
  · exact (hne (ha.trans hb.symm)).elim
  · subst a;exact ht b hb
  · subst b;exact fun h => ht a ha h.flip
  exact hs a ha b hb hne

lemma select_modes (P : Mode → Prop) (ha : 0 ≤ A)
    (hc : ∀ s : Finset Mode, (∀ a ∈ s,P a) → Sep s → (s.card:ℝ) ≤ A → (s.card:ℝ)+1 ≤ A) :
    ∃ s : Finset Mode, (∀ a ∈ s,P a) ∧ Sep s ∧ (s.card:ℝ) ≤ A ∧
      ∀ a, P a → ∃ b ∈ s,a.same b := by
  let Q (n : ℕ) := ∃ s : Finset Mode, (∀ a ∈ s,P a) ∧ Sep s ∧ s.card = n
  have h₀ : Q 0 := ⟨∅,by simp,by simp [Sep],rfl⟩
  obtain ⟨s,hs,hg,he⟩ := Nat.findGreatest_spec (Nat.zero_le ⌊A⌋₊) h₀
  have hb : (s.card:ℝ) ≤ A := (Nat.cast_le.mpr
    (he.le.trans (Nat.findGreatest_le _))).trans (Nat.floor_le ha)
  refine ⟨s,hs,hg,hb,fun a hp => ?_⟩
  by_contra! ht
  have hn : a ∉ s := fun h => ht _ h (Mode.refl a)
  have hv : Q (s.card+1) := ⟨insert a s,by
    intro b hb
    rcases mem_insert.mp hb with h|h
    · exact h.symm ▸ hp
    exact hs b h,hg.extend ht,card_insert_of_notMem hn⟩
  exact Nat.findGreatest_is_greatest (P:=Q) (by rw [← he];omega : Nat.findGreatest Q ⌊A⌋₊ <
    s.card+1) (Nat.le_floor (by rw [Nat.cast_succ];exact hc s hs hg hb)) hv

lemma select_large (P : Mode → Prop) (F : Mode → ℂ) (ha : 0 ≤ A) (he : 0 < E)
    (ht : B/E+1 ≤ A)
    (hc : ∀ s : Finset Mode, (∀ a ∈ s,P a) → Sep s → (s.card:ℝ) ≤ A → mass1 s F ≤ B) :
    ∃ s : Finset Mode, (∀ a ∈ s,P a) ∧ Sep s ∧ mass1 s F ≤ B ∧
      ∀ a, P a → E < ‖F a‖ → ∃ b ∈ s,a.same b := by
  let P' := fun a => P a ∧ E < ‖F a‖
  have hh (s : Finset Mode) (hs : ∀ a ∈ s,P' a) (hg : Sep s) (hb : (s.card:ℝ) ≤ A) :
      (s.card:ℝ)+1 ≤ A := by
    have hu := hc s (fun a ha => (hs a ha).1) hg hb
    have hv := (sum_le_sum (s:=s) fun a ha => (hs a ha).2.le).trans hu
    rw [sum_const,nsmul_eq_mul] at hv
    exact (add_le_add ((le_div_iff₀ he).mpr hv) le_rfl).trans ht
  obtain ⟨s,hs,hg,hb,hu⟩ := select_modes P' ha hh
  have hs' : ∀ a ∈ s,P a := fun a ha => (hs a ha).1
  exact ⟨s,hs',hg,hc s hs' hg hb,fun a ha h => hu a ⟨ha,h⟩⟩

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

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma basket_coprime (hl : 1 ≤ log H) (hn : n ∈ basket H) (hm : 0 < m)
    (ht : (m:ℝ) ≤ sizeAt (50/100) H) : n.Coprime m := by
  have he := (mem_basket hl).mp hn
  refine Nat.coprime_of_dvd fun p hp hdp hd => ?_
  have h₁ := he.2.1 (Nat.mem_primeFactors.mpr ⟨hp,hdp,he.1.ne_zero⟩)
  exact ((both_mem hl h₁).2.1).not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd hm hd)).trans ht)

lemma basket_min (hl : 1 ≤ log H) (hn : n ∈ basket H) : exp (offset H) < n := by
  have he := (mem_basket hl).mp hn
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) he.2.2.1)
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hp
  exact ((sizeAt_mono hl (by norm_num)).trans_lt (upper_mem.mp h₂).2.1).trans_le
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero he.1.ne_zero)
      (Nat.mem_primeFactors.mp h₁).2.1))

lemma basket_max : ∀ᶠ H : ℕ in atTop, ∀ n ∈ basket H, (n:ℝ) ≤ exp (offset H + stride H) := by
  filter_upwards [slower_mul 50 (by norm_num) (show (946/1000:ℝ)<948/1000 by norm_num),
    logs.eventually_ge_atTop 1,centers.eventually_ge_atTop 0] with H ht hl hy n hn
  have hL := zero_lt_one.trans_le hl
  have he := (mem_basket hl).mp hn
  calc
    _ = ∏ p ∈ n.primeFactors,(p:ℝ) := by
      rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree he.1]
    _ ≤ ∏ _ ∈ n.primeFactors,sizeAt (946/1000) H :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun _ hp => (both_mem hl (he.2.1 hp)).2.2)
    _ ≤ _ := by
      rw [prod_const,sizeAt,← Real.exp_nat_mul,Real.exp_le_exp]
      refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr he.2.2.2).trans (degree_le hy))
        (by positivity)).trans (ht.trans ?_)
      exact le_add_of_nonneg_left (by unfold offset;positivity)

lemma basket_bd (h : Data W H) (hn : n ∈ basket H) : W n ≤ log H ^ (100:ℝ) := by
  have he := (mem_basket h.hl).mp hn
  have hl := zero_lt_one.trans_le h.hl
  have hy : 0 ≤ center H := by linarith only [h.hy]
  have h₄ : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num;linarith [Real.log_two_lt_d9]
  calc
    _ = ∏ p ∈ n.primeFactors,W p := by
      rw [← weight_prod h.weights ((both_prime H).sub he.2.1),Nat.prod_primeFactors_of_squarefree he.1]
    _ ≤ ∏ _ ∈ n.primeFactors,(4:ℝ) := prod_le_prod₀ (fun p _ => h.weights.pos p)
      (fun _ hp => (h.good _ (he.2.1 hp)).prime)
    _ ≤ _ := by
      rw [prod_const,log_power hl,← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
      have ht := (Nat.cast_le.mpr he.2.2.2).trans (degree_le hy)
      linarith only [ht,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg n.primeFactors.card)]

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

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma select_budget (hd : 1 ≤ D) (hl : 2 ≤ L) :
    L ^ (407/1000:ℝ) / L ^ (-D) + 1 ≤ L ^ (D+3) := by
  have hl' : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le hl'
  rw [← Real.rpow_sub hp,show D+3=D+2+1 by ring,Real.rpow_add_one hp.ne']
  have ht := Real.one_le_rpow hl' (show 0 ≤ D+2 by linarith)
  have hu := Real.rpow_le_rpow_of_exponent_le hl' (show 407/1000 - -D ≤ D+2 by linarith)
  nlinarith only [ht,hu,mul_le_mul_of_nonneg_left hl (zero_le_one.trans ht)]

lemma Active.eq_target (h : Active H K a₁) (g : Active H K a₂) (he : a₁.same a₂)
    (hl : 1 ≤ log H) (ht : log H ^ K ≤ sizeAt (50/100) H) (W : ℕ → ℝ) :
    target W H a₁ = target W H a₂ := by
  refine sum_congr rfl fun n hn => ?_
  rw [he.value (basket_coprime hl hn a₁.pos (h.1.1.trans ht))
    (basket_coprime hl hn a₂.pos (g.1.1.trans ht))]

def Projected (W : ℕ → ℝ) (H : ℕ) (K D : ℝ) (s : Finset Mode) :=
  mass1 s (target W H) ≤ log H ^ (407/1000:ℝ) ∧
  ∀ a, Active H K a → ‖target W H a - recovered (target W H) s (offset H) (stride H) a‖ ≤
    2*log H ^ (-D)

theorem project (f : Form N k χ₀ a₀) (hk : 0 ≤ K) (hd : 1 ≤ D) :
    ∀ᶠ H : ℕ in atTop, ∃ s, Projected (wt k a₀) H K D s := by
  have hd' : 1 ≤ D+3 := by linarith
  filter_upwards [mass_bound hd' hk,screen_eventual hd' hk,data_eventual f,
    logs.eventually_ge_atTop 2,sizeAt_pow (show (0:ℝ)<50/100 by norm_num) K]
    with H hb hh hw hl ht
  have hp := zero_lt_one.trans_le hw.hl
  obtain ⟨s,hs,hg,hu,hv⟩ := select_large _ _ (by positivity) (by positivity)
    (select_budget hd hl) (hb _ hw)
  refine ⟨s,hu,fun a ha => ?_⟩
  refine (hh.restore (fun b hb => (hs b hb).1) hg ha.1 (E:=log H ^ (-D)) (by positivity)
    (fun b hb he => ha.eq_target (hs b hb) he hw.hl ht _) (hv a ha)).trans ?_
  rw [two_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_)
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hw.hl (by linarith)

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

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

def domain (H : ℕ) := Ioc ⌊exp (offset H)⌋₊ ⌊exp (offset H + stride H)⌋₊

lemma mem_domain : n ∈ domain H ↔ exp (offset H) < n ∧ (n:ℝ) ≤ exp (offset H + stride H) := by
  rw [domain,mem_Ioc,Nat.floor_lt (Real.exp_pos _).le,Nat.le_floor_iff (Real.exp_pos _).le]

lemma carrier_domain (H : ℕ) : carriers H ⊆ domain H :=
  fun _ hp => mem_domain.mpr (carrier_mem.mp hp).2

lemma basket_domain : ∀ᶠ H : ℕ in atTop, basket H ⊆ domain H := by
  filter_upwards [basket_max,logs.eventually_ge_atTop 1] with H hu hl n hn
  exact mem_domain.mpr ⟨basket_min hl hn,hu _ hn⟩

lemma domain_pos (hn : n ∈ domain H) : 0 < n :=
  Nat.cast_pos.mp ((Real.exp_pos _).trans (mem_domain.mp hn).1)

def short (W : ℕ → ℝ) (H n : ℕ) := if n ∈ basket H then W n else 0

def correction (W : ℕ → ℝ) (H : ℕ) (s : Finset Mode) (p : ℕ) :=
  if p ∈ carriers H then ((log p / stride H:ℝ):ℂ)*synth s (target W H) (stride H) p else 0

def residual (W : ℕ → ℝ) (H : ℕ) (s : Finset Mode) (n : ℕ) :=
  (short W H n : ℂ) - correction W H s n

def scale (H : ℕ) := log H ^ (110:ℝ)
def raw (W : ℕ → ℝ) (H : ℕ) (s : Finset Mode) (n : ℕ) := residual W H s n / scale H

lemma corr_bd (hl : 1 ≤ log H) (h : Projected W H K D s) (p : ℕ) :
    ‖correction W H s p‖ ≤ 2 * log H ^ (407/1000:ℝ) := by
  have ht := zero_lt_one.trans_le (stride_big hl)
  have hl' := zero_lt_one.trans_le hl
  rw [correction]
  split
  case isFalse => rw [norm_zero];positivity
  next hp =>
    have hh := (carrier_mem.mp hp).1.pos
    have he := Real.log_le_log (Nat.cast_pos.mpr hh) (carrier_mem.mp hp).2.2
    rw [Real.log_exp] at he
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (log_nn _) ht.le)]
    refine mul_le_mul ((div_le_iff₀ ht).mpr (by linarith only [offset_le hl,he]))
      (le_trans ?_ h.1) (norm_nonneg _) (by norm_num)
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (a.val_bound hh _)

lemma residual_mem (h : residual W H s n ≠ 0) : n ∈ basket H ∨ n ∈ carriers H := by
  by_contra! ht
  simp [residual,short,correction,ht.1,ht.2] at h

lemma raw_mem (h : raw W H s n ≠ 0) : n ∈ basket H ∨ n ∈ carriers H :=
  residual_mem (fun e => h (by rw [raw,e,zero_div]))

lemma raw_unit (hw : Data W H) (hl : 3 ≤ log H) (h : Projected W H K D s) (n : ℕ) :
    ‖raw W H s n‖ ≤ 1 := by
  have ht := zero_lt_one.trans_le hw.hl
  have ha : ‖(short W H n:ℂ)‖ ≤ log H ^ (100:ℝ) := by
    rw [short];split
    next hn => rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.weights.pos _)]
               exact basket_bd hw hn
    simp;positivity
  have hs : 0 ≤ scale H := by unfold scale;positivity
  rw [raw,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  refine div_le_one_of_le₀ ((norm_sub_le _ _).trans ((add_le_add ha (corr_bd hw.hl h n)).trans ?_)) hs
  have he := Real.rpow_le_rpow_of_exponent_le hw.hl (show (407/1000:ℝ)≤100 by norm_num)
  have hu := Real.rpow_le_rpow_of_exponent_le hw.hl (show (100+1:ℝ)≤110 by norm_num)
  rw [Real.rpow_add_one ht.ne'] at hu
  unfold scale
  linarith only [hu,he,mul_le_mul_of_nonneg_left hl (show 0 ≤ log H^(100:ℝ) by positivity)]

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

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

def evaluation (S : Finset ℕ) (f g : ℕ → ℂ) := ∑ n ∈ S, f n / n * g n

lemma short_eval (h : basket H ⊆ domain H) (W : ℕ → ℝ) (a : Mode) :
    evaluation (domain H) (fun n => (short W H n:ℂ)) (a.val (stride H)) = target W H a := by
  unfold evaluation
  rw [← sum_subset h (by intro n _ hn;simp [short,hn])]
  refine sum_congr rfl fun n hn => ?_
  simp only [short,hn,↓reduceIte,Complex.ofReal_div,Complex.ofReal_natCast]

lemma corr_eval (W : ℕ → ℝ) (H : ℕ) (s : Finset Mode) (a : Mode) :
    evaluation (domain H) (correction W H s) (a.val (stride H)) =
    recovered (target W H) s (offset H) (stride H) a := by
  unfold evaluation
  rw [← sum_subset (carrier_domain H) (by intro p _ hp;simp [correction,hp])]
  refine sum_congr rfl fun p hp => ?_
  change p ∈ carriers H at hp
  simp only [correction,hp,↓reduceIte,dust,pweight,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

lemma residual_eval (h : basket H ⊆ domain H) (W : ℕ → ℝ) (s : Finset Mode) (a : Mode) :
    evaluation (domain H) (raw W H s) (a.val (stride H)) =
      (target W H a - recovered (target W H) s (offset H) (stride H) a) / scale H := by
  rw [← short_eval h,← corr_eval]
  simp only [evaluation,raw,residual,← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun _ _ => by ring

lemma raw_eval (hl : 1 ≤ log H) (h : basket H ⊆ domain H) (hs : Projected W H K D s)
    (ha : Active H K a₁) :
    ‖evaluation (domain H) (raw W H s) (a₁.val (stride H))‖ ≤ 2*log H ^ (-D) := by
  have ht : 1 ≤ scale H := Real.one_le_rpow hl (by norm_num)
  rw [residual_eval h,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans ht)]
  exact (div_le_self (norm_nonneg _) ht).trans (hs.2 _ ha)

lemma raw_rough (hl : 1 ≤ log H) (hn : raw W H s n ≠ 0) (hp : p ∈ n.primeFactors) :
    sizeAt (50/100) H < p := by
  rcases raw_mem hn with h|h
  · exact (both_mem hl (((mem_basket hl).mp h).2.1 hp)).2.1
  obtain ⟨ht,hu,-⟩ := carrier_mem.mp h
  have he := (Nat.mem_primeFactors.mp hp)
  rw [(Nat.prime_dvd_prime_iff_eq he.1 ht).mp he.2.1]
  exact (sizeAt_mono hl (by norm_num)).trans_lt hu

lemma raw_coprime (hl : 1 ≤ log H) (h : log H ≤ sizeAt (50/100) H)
    (hn : raw W H s n ≠ 0) (hm : 0 < m) (hm' : (m:ℝ) ≤ log H) : n.Coprime m := by
  rcases raw_mem hn with ht|ht
  · exact basket_coprime hl ht hm (hm'.trans h)
  exact arena_coprime ht hm ((hm'.trans h).trans (sizeAt_mono hl (by norm_num)))

end OGP.Spectrum
end
end
