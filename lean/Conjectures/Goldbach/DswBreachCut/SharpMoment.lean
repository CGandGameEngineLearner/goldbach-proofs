import Conjectures.Goldbach.DswBreachCut.AtlasMoment

/- Shade -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Spectrum
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {ψ : AddChar F ℂ} {u v : V F P.natDegree}

def shade (ψ : AddChar F ℂ) (P : F[X]) (r : ℕ) (a : V F P.natDegree) :=
  wave ψ r P (-a.val)

lemma shade_diff (hp : P.Monic) (hψ : ψ ≠ 1)
    (hh : shade ψ P r u = shade ψ P r v) :
    u.val-v.val ∈ V F (P.natDegree-r) := by
  apply small_of_one hp hψ ((V F _).sub_mem u.property v.property)
  rw [show u.val-v.val = -v.val- -u.val by ring,← wave_diff]
  exact div_eq_one.mpr hh.symm

omit [Fintype F] in
lemma lift_remainder (_hp : P.Monic) (hd : D.Monic) {X : F[X]}
    (h : X ∈ V F (P.natDegree-D.natDegree)) : D*X ∈ V F P.natDegree := by
  by_cases hm : D.natDegree ≤ P.natDegree
  · have h1 := (mul_lt_iff hd.ne_zero X (P.natDegree-D.natDegree)).mpr h
    rwa [Nat.sub_add_cancel hm] at h1
  have h0 := (mem_V_zero_iff F).mp (LT_mono (by omega : P.natDegree-D.natDegree ≤ 0) h)
  rw [h0,mul_zero]
  exact (V F _).zero_mem

lemma shade_short (hp : P.Monic) (hd : D.Monic) (hψ : ψ ≠ 1)
    (hu : u ∈ slots P D i) (hv : v ∈ slots P D i)
    (hh : shade ψ P D.natDegree u = shade ψ P D.natDegree v) :
    u.val-v.val ∈ V F (i-D.natDegree) := by
  have h0 := lift_remainder hp hd (shade_diff hp hψ hh)
  have h1 : remD P D u - remD P D v ∈ V F P.natDegree :=
    (V F _).sub_mem (small_mod hp rfl _) (small_mod hp rfl _)
  have he : remD P D u-remD P D v-D*(u.val-v.val) = 0 := by
    apply short_zero_of_dvd hp.ne_zero rfl ((V F _).sub_mem h1 h0)
    convert dvd_sub (remD_spec P D u) (remD_spec P D v) using 1
    ring
  apply (mul_short_iff hd.ne_zero _ _).mp
  rw [← sub_eq_zero.mp he]
  exact (V F _).sub_mem (mem_filter.mp hu).2 (mem_filter.mp hv).2

omit [Fintype F] in
lemma quotient_diff (hc : C.Monic) (hu : C ∣ u.val) (hv : C ∣ v.val)
    (hh : u.val-v.val ∈ V F i) :
    u.val/C-v.val/C ∈ V F (i-C.natDegree) := by
  apply (mul_short_iff hc.ne_zero _ _).mp
  rwa [mul_sub,EuclideanDomain.mul_div_cancel' hc.ne_zero hu,EuclideanDomain.mul_div_cancel' hc.ne_zero hv]

def rack (P D C : F[X]) (i : ℕ) := (slots P D i).filter fun u => C ∣ u.val

lemma rack_count (hp : P.Monic) (hd : D.Monic) (hψ : ψ ≠ 1) (hc : C.Monic)
    (i : ℕ) (χ : Phase F D.natDegree) :
    ((rack P D C i).filter fun w => shade ψ P D.natDegree w = χ).card ≤
      Fintype.card F ^ (i-D.natDegree-C.natDegree) := by
  let Z := (rack P D C i).filter fun w => shade ψ P D.natDegree w = χ
  have hdv (x) (hx : x ∈ Z) : C ∣ x.val := (mem_filter.mp (mem_filter.mp hx).1).2
  have hi : Set.InjOn (fun x => x.val/C) (Z : Set (V F P.natDegree)) := by
    intro x hx y hy h
    apply Subtype.ext
    change x.val/C = y.val/C at h
    rw [← EuclideanDomain.mul_div_cancel' hc.ne_zero (hdv x hx),h,
      EuclideanDomain.mul_div_cancel' hc.ne_zero (hdv y hy)]
  rw [← card_image_of_injOn hi]
  apply Reciprocal.small_image
  intro x hx y hy
  exact quotient_diff hc (hdv x hx) (hdv y hy) (shade_short hp hd hψ
    (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp (mem_filter.mp hy).1).1
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))


def intensity (P D C : F[X]) := (common P (D*C) 0).natDegree

lemma rack_size (hp : P.Monic) (hc : C.Monic) (h : C ∣ P) (D : F[X]) (i : ℕ) :
    (rack P D C i).card * Fintype.card F ^ C.natDegree ≤
      Fintype.card F ^ max i (intensity P D C) :=
  alias_set hp hc h (D := D) (fun _ hw => ⟨(mem_filter.mp hw).2,
    LT_mono (le_max_left ..) (mem_filter.mp (mem_filter.mp hw).1).2⟩) (le_max_right ..)

omit [Fintype F] in
lemma intensity_cap (_hp : P.Monic) (hd : D.Monic) (hc : C.Monic) :
    intensity P D C ≤ D.natDegree + C.natDegree := by
  rw [← hd.natDegree_mul hc]
  exact natDegree_le_of_dvd (dvd_common.mp (dvd_refl (common P (D*C) 0))).2.1 (hd.mul hc).ne_zero

lemma intensity_lt (h : u ∈ rack P D C i) (h0 : remD P D u ≠ 0) :
    intensity P D C < i := by
  obtain ⟨hw,hc⟩ := mem_filter.mp h
  exact (natDegree_le_of_dvd (remD_common u hc D) h0).trans_lt
    ((mem_lt_iff h0).mp (mem_filter.mp hw).2)


abbrev Tint (F : Type) [Field F] (r : ℕ) := Phase F r × Phase F r

def color (ψ : AddChar F ℂ) (P : F[X]) (r : ℕ) (w : Pair P P) : Tint F r :=
  (shade ψ P r w.1,shade ψ P r w.2)

def commonSlots (P D C : F[X]) (i j : ℕ) :=
  (window P D i j).filter fun w => C ∣ w.1.val ∧ C ∣ w.2.val

lemma rack_cover (P D C : F[X]) (i j : ℕ) :
    commonSlots P D C i j ⊆ rack P D C i ×ˢ rack P D C j := by
  intro w hw
  obtain ⟨hw,ha,hb⟩ := mem_filter.mp hw
  obtain ⟨ha',hb'⟩ := mem_product.mp (mem_filter.mp hw).1
  exact mem_product.mpr ⟨mem_filter.mpr ⟨ha',ha⟩,mem_filter.mpr ⟨hb',hb⟩⟩

lemma pair_intensity (hh : (commonSlots P D C i j).Nonempty) :
    intensity P D C ≤ max i j := by
  obtain ⟨w,hw⟩ := hh
  obtain ⟨hx,hy⟩ := mem_product.mp (rack_cover P D C i j hw)
  rcases (mem_filter.mp (mem_filter.mp hw).1).2 with h|h
  · exact (intensity_lt hx h).le.trans (le_max_left ..)
  exact (intensity_lt hy h).le.trans (le_max_right ..)

lemma pair_count (hp : P.Monic) (hd : D.Monic) (hψ : ψ ≠ 1) (hc : C.Monic)
    (i j : ℕ) (χ : Tint F D.natDegree) :
    ((commonSlots P D C i j).filter fun w => color ψ P D.natDegree w = χ).card ≤
      Fintype.card F ^ ((i-D.natDegree-C.natDegree)+(j-D.natDegree-C.natDegree)) := by
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul (rack_count hp hd hψ hc i χ.1) (rack_count hp hd hψ hc j χ.2))
  rw [← card_product]
  refine card_le_card fun w hw => ?_
  obtain ⟨h1,h2⟩ := mem_filter.mp hw
  obtain ⟨hx,hy⟩ := mem_product.mp (rack_cover P D C i j h1)
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,congrArg Prod.fst h2⟩,
    mem_filter.mpr ⟨hy,congrArg Prod.snd h2⟩⟩

end Spectrum
end DswBreach.Switch
end
end

/- ShadeEnergy -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Spectrum
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {ψ : AddChar F ℂ} {u v : V F P.natDegree}

lemma power {w h : ℕ} (h₁ : w ≤ r+h) (h₂ : w ≤ max i j) :
    max i w + max j w + ((i-r-h)+(j-r-h)) ≤ 2*(width r i j-r) := by
  rw [Block.width_form]
  omega

lemma energy_count (hp : P.Monic) (hd : D.Monic) (hc : C.Monic) (hv : C ∣ P) (i j : ℕ) :
    (commonSlots P D C i j).card * (Fintype.card F ^ C.natDegree)^2 *
      Fintype.card F ^ ((i-D.natDegree-C.natDegree)+(j-D.natDegree-C.natDegree)) ≤
        Fintype.card F ^ (2*(width D.natDegree i j-D.natDegree)) := by
  rcases (commonSlots P D C i j).eq_empty_or_nonempty with he|he
  · simp [he]
  have h := Nat.mul_le_mul (rack_size hp hc hv D i) (rack_size hp hc hv D j)
  rw [mul_mul_mul_comm,← sq,← card_product,← pow_add] at h
  have h' := (Nat.mul_le_mul_right _ (card_le_card (rack_cover P D C i j))).trans h
  apply le_trans (Nat.mul_le_mul_right _ h')
  rw [← pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos (power (intensity_cap hp hd hc) (pair_intensity he))

lemma count_square {A B : Type} [DecidableEq B] (s : Finset A) (T : Finset B)
    (f : A → B) (n : ℕ) (h : ∀ y ∈ T, (s.filter fun x => f x = y).card ≤ n) :
    (∑ y ∈ T, (s.filter fun x => f x = y).card ^ 2) ≤ s.card * n := by
  apply le_trans (sum_le_sum fun y hy => (sq _).le.trans (Nat.mul_le_mul_left _ (h y hy)))
  rw [← sum_mul,sum_card_fiberwise_eq_card_filter]
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

def shadeCost (ψ : AddChar F ℂ) (P D C : F[X]) (i j : ℕ) (χ : Tint F D.natDegree) :=
  (((commonSlots P D C i j).filter fun w => color ψ P D.natDegree w = χ).card:ℝ) *
    (Fintype.card F:ℝ)^C.natDegree

lemma shade_score (hp : P.Monic) (hd : D.Monic) (hψ : ψ ≠ 1) (hc : C.Monic)
    (hv : C ∣ P) (i j : ℕ) (T : Finset (Tint F D.natDegree)) :
    (∑ χ ∈ T, shadeCost ψ P D C i j χ ^ 2) ≤
      (Fintype.card F:ℝ) ^ (2*(width D.natDegree i j-D.natDegree)) := by
  have h := count_square (commonSlots P D C i j) T (color ψ P D.natDegree) _
    (fun χ _ => pair_count hp hd hψ hc i j χ)
  simp only [shadeCost,mul_pow,← sum_mul]
  have hh := Nat.mul_le_mul_right ((Fintype.card F ^ C.natDegree)^2) h
  rw [mul_right_comm (commonSlots P D C i j).card] at hh
  exact_mod_cast hh.trans (energy_count hp hd hc hv i j)


def loadAt (ψ : AddChar F ℂ) (P D : F[X]) (i j : ℕ) (χ : Tint F D.natDegree) :=
  ∑ w ∈ (window P D i j).filter (fun w => color ψ P D.natDegree w = χ),
    scale P w.1.val w.2.val

lemma loadAt_nonneg (ψ : AddChar F ℂ) (P D : F[X]) (i j : ℕ) (χ : Tint F D.natDegree) :
    0 ≤ loadAt ψ P D i j χ := sum_nonneg fun _ _ => (scale_pos ..).le

lemma scale_pair (hp : P.Monic) (x y : F[X]) :
    scale P x y ≤ ∑ C ∈ monicDivisors P,
      if C ∣ x ∧ C ∣ y then (Fintype.card F:ℝ)^C.natDegree else 0 := by
  have hm := common_mem hp x y
  apply le_trans _ (single_le_sum (f := fun C : F[X] =>
    if C ∣ x ∧ C ∣ y then (Fintype.card F:ℝ)^C.natDegree else 0)
      (fun _ _ => by split <;> positivity) (mem_filter.mp hm).1)
  rw [ite_eq_left (mem_filter.mp hm).2,scale]

lemma loadAt_le (hp : P.Monic) (ψ : AddChar F ℂ) (D : F[X]) (i j : ℕ)
    (χ : Tint F D.natDegree) :
    loadAt ψ P D i j χ ≤ ∑ C ∈ monicDivisors P, shadeCost ψ P D C i j χ := by
  unfold loadAt
  apply le_trans (sum_le_sum fun w _ => scale_pair hp w.1.val w.2.val)
  rw [sum_comm]
  refine sum_le_sum fun C _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,shadeCost,commonSlots,filter_filter,filter_filter]
  have h (w : Pair P P) : (color ψ P D.natDegree w = χ ∧ C ∣ w.1.val ∧ C ∣ w.2.val) =
      ((C ∣ w.1.val ∧ C ∣ w.2.val) ∧ color ψ P D.natDegree w = χ) := propext and_comm
  simp_rw [h]
  exact le_rfl

lemma loadAt_square (hp : P.Monic) (ψ : AddChar F ℂ) (D : F[X]) (i j : ℕ)
    (χ : Tint F D.natDegree) :
    loadAt ψ P D i j χ ^2 ≤ ((monicDivisors P).card:ℝ) *
      ∑ C ∈ monicDivisors P, shadeCost ψ P D C i j χ ^2 := by
  apply le_trans (pow_le_pow_left₀ (loadAt_nonneg ..) (loadAt_le hp ψ D i j χ) 2)
  simpa using sum_mul_sq_le_sq_mul_sq (monicDivisors P) (fun _ => (1:ℝ))
    (fun C => shadeCost ψ P D C i j χ)

theorem load_energy (hk : lossAt F N K) (hp : P.Monic) (hn : P.natDegree ≤ N) (hd : D.Monic)
    (hψ : ψ ≠ 1) (i j : ℕ) (T : Finset (Tint F D.natDegree)) :
    (∑ χ ∈ T, loadAt ψ P D i j χ ^2) ≤
      (K:ℝ)^2 * (Fintype.card F:ℝ) ^ (2*(width D.natDegree i j-D.natDegree)) := by
  have h1 : ((monicDivisors P).card:ℝ) ≤ K := by exact_mod_cast hk P hp.ne_zero hn
  apply le_trans (sum_le_sum fun χ _ => loadAt_square hp ψ D i j χ)
  rw [← mul_sum,sum_comm,sq (K:ℝ),mul_assoc]
  apply mul_le_mul h1 _ (by positivity) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right h1 (by positivity))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun C hc => ?_
  obtain ⟨hm,hv⟩ := (mem_monicDivisors_iff hp.ne_zero).mp hc
  exact shade_score hp hd hψ hm hv i j T

lemma load_pair {Q : F[X]} (hk : lossAt F N K) (hp : P.Monic) (hn : P.natDegree ≤ N)
    (hq : Q.Monic) (hm : Q.natDegree ≤ N) (hd : D.Monic)
    (hψ : ψ ≠ 1) (i j : ℕ) (T : Finset (Tint F D.natDegree)) :
    (∑ χ ∈ T, loadAt ψ P D i j χ * loadAt ψ Q D i j χ) ≤
      (K:ℝ)^2 * (Fintype.card F:ℝ) ^ (2*(width D.natDegree i j-D.natDegree)) := by
  have h1 := load_energy hk hp hn hd hψ i j T
  have h2 := load_energy hk hq hm hd hψ i j T
  have h3 := sum_nonneg (s := T) fun χ _ =>
    sq_nonneg (loadAt ψ P D i j χ - loadAt ψ Q D i j χ)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at h3
  linarith only [h1,h2,h3]

end Spectrum
end DswBreach.Switch
end
end

/- ShiftPair -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Spectrum
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {ψ : AddChar F ℂ} {u v : V F P.natDegree}

variable {e e' : V F i → F[X]} {y₀ y₁ : V F j → F[X]}
variable {Q : F[X]}

abbrev Sheet (F : Type) [Field F] (r i j : ℕ) := V F r → V F r → V F i → V F j → ℂ

def inner (f g : Sheet F r i j) :=
  ∑ μ, ∑ ν, pairing (f μ ν) (g μ ν)

def modulate (χ : Tint F r) (f : V F i → V F j → ℂ) : Sheet F r i j :=
  fun μ ν a b => f a b * χ.1 μ * χ.2 ν

lemma inner_modulate (χ χ' : Tint F r) (f g : V F i → V F j → ℂ) :
    inner (modulate χ f) (modulate χ' g) =
      if χ = χ' then pairing f g * (Fintype.card F:ℂ)^(r+r) else 0 := by
  rw [inner]
  simp only [modulate,pairing]
  rw [swap]
  change (∑ a, ∑ b, pairing (fun μ ν => f a b * χ.1 μ * χ.2 ν)
    (fun μ ν => g a b * χ'.1 μ * χ'.2 ν)) = _
  simp_rw [atom_pair,← Prod.ext_iff]
  by_cases h : χ = χ' <;> simp [h,sum_mul]

lemma inner_modulate_norm (χ χ' : Tint F r) (f g : V F i → V F j → ℂ) :
    ‖inner (modulate χ f) (modulate χ' g)‖ =
      if χ = χ' then ‖pairing f g‖ * (Fintype.card F:ℝ)^(r+r) else 0 := by
  rw [inner_modulate]
  split <;> simp

lemma inner_sum {I₁ I₂ : Type} (H : Finset I₁) (W : Finset I₂)
    (f : I₁ → Sheet F r i j) (g : I₂ → Sheet F r i j) :
    ‖inner (fun μ ν a b => ∑ x ∈ H, f x μ ν a b)
      (fun μ ν a b => ∑ y ∈ W, g y μ ν a b)‖ ≤
      ∑ x ∈ H, ∑ y ∈ W, ‖inner (f x) (g y)‖ := by
  simp only [inner,pairing,map_sum,sum_mul]
  simp only [mul_sum]
  simp_rw [swap (H := (univ : Finset (V F i))) (W := (univ : Finset (V F j))) (U := H) (Z := W)]
  rw [swap]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

def displace (e : V F i → F[X]) (μ : V F r) (a : V F i) := e a+μ.val

lemma translate (ψ : AddChar F ℂ) (c d : F[X]) (e : V F i → F[X]) (y₀ : V F j → F[X])
    (w : Pair P P) (μ ν : V F r) (a : V F i) (b : V F j) :
    box L ψ P (c+a.val) (d+b.val) (displace e μ a) (displace y₀ ν b) w.1.val w.2.val =
      modulate (color ψ P r w) (summand L ψ P w.1.val w.2.val c d e y₀) μ ν a b := by
  simp only [modulate,color,shade,wave_eq,summand,Reciprocal.box,expo,displace,mul_add,neg_add,
    residueChar_add,neg_mul]
  ring

lemma colored_sum {I₁ I₂ E : Type} [DecidableEq E] (H : Finset I₁) (W : Finset I₂)
    (f : I₁ → E) (g : I₂ → E) (s : I₁ → ℝ) (t : I₂ → ℝ) (w : ℝ) :
    (∑ x ∈ H, ∑ y ∈ W, if f x = g y then w * s x * t y else 0) =
    w * ∑ χ ∈ H.image f, (∑ x ∈ H with f x = χ, s x) * (∑ y ∈ W with g y = χ, t y) := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := H.image f) (fun x hx => mem_image_of_mem _ hx)]
  rw [mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  rw [← mul_assoc,mul_sum (a := w),sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum,sum_filter]
  simp_rw [(mem_filter.mp hx).2,eq_comm (a := χ)]

end Spectrum
end DswBreach.Switch
end
end

/- ShiftWindow -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Spectrum
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {ψ : AddChar F ℂ} {u v : V F P.natDegree}

variable {e e' : V F i → F[X]} {y₀ y₁ : V F j → F[X]}
variable {Q : F[X]}

variable (L : Form F[X])

def moved (ψ : AddChar F ℂ) (P D c d : F[X]) (e : V F i → F[X]) (y₀ : V F j → F[X])
    (u v : ℕ) : Sheet F D.natDegree i j :=
  fun μ ν => groupSum L ψ P D c d (displace e μ) (displace y₀ ν) u v

def item (ψ : AddChar F ℂ) (P D c d : F[X]) (e : V F i → F[X]) (y₀ : V F j → F[X])
    (w : Pair P P) : Sheet F D.natDegree i j :=
  modulate (color ψ P D.natDegree w) (summand L ψ P w.1.val w.2.val c d e y₀)

lemma moved_eq (ψ : AddChar F ℂ) (P D c d : F[X]) (e : V F i → F[X]) (y₀ : V F j → F[X])
    (u v : ℕ) :
    moved L ψ P D c d e y₀ u v =
      fun μ ν a b => ∑ w ∈ window P D u v, item L ψ P D c d e y₀ w μ ν a b := by
  funext μ ν a b
  exact sum_congr rfl fun w _ => translate ψ c d e y₀ w μ ν a b

def factor (F : Type) [Field F] [Fintype F] (K k i j r : ℕ) :=
  (Fintype.card F:ℝ)^((k-i)+(k-j)) * (K:ℝ)^6 * (Fintype.card F:ℝ)^(i+j) *
    (Fintype.card F:ℝ)^(r+r)

lemma item_pair (hk : lossAt F N K) (ha : A.Monic) (hb : B.Monic) (hr : R.Monic)
    (hc : IsCoprime A B) (hn : (A*R).natDegree ≤ N) (hm : (B*R).natDegree ≤ N)
    (hψ : ψ ≠ 1) (he : aff e) (hy : aff y₀) (he' : aff e') (hy' : aff y₁)
    (c d c' d' : F[X]) (x : Pair (A*R) (A*R)) (y : Pair (B*R) (B*R)) :
    ‖inner (item L ψ (A*R) D c d e y₀ x) (item L ψ (B*R) D c' d' e' y₁ y)‖ ≤
      if color ψ (A*R) D.natDegree x = color ψ (B*R) D.natDegree y then
        factor F K (A*B*R).natDegree i j D.natDegree * grain L A R *
          scale (A*R) x.1.val x.2.val * scale (B*R) y.1.val y.2.val else 0 := by
  rw [item,item,inner_modulate_norm]
  split
  · apply le_trans (mul_le_mul_of_nonneg_right (summand_pair L hk ha hb hr hc hn hm
      hψ he hy he' hy' x.1.val x.2.val y.1.val y.2.val c d c' d') (by positivity))
    unfold factor grain Reciprocal.price
    rw [pow_add _ ((_ - _) + (_ - _))]
    exact le_of_eq (by ring)
  exact le_rfl

lemma cost_factor (F : Type) [Field F] [Fintype F] (K k i j r u v : ℕ) :
    factor F K k i j r * ((K:ℝ)^2 * (Fintype.card F:ℝ)^(2*(width r u v-r))) ≤
      volume F K i j k r u v := by
  have h : (r+r) + 2*(width r u v-r) = 2*width r u v := by unfold width;omega
  let q : ℝ := Fintype.card F
  have hh : q^(r+r) * q^(2*(width r u v-r)) = (q ^ width r u v)^2 := by
    rw [← pow_add,h,two_mul,pow_add,sq]
  let a := q^((k-i)+(k-j)) * (K:ℝ)^6 * q^(i+j)
  have ha : 0 ≤ a := by unfold a q;positivity
  change a * q^(r+r) * ((K:ℝ)^2 * q^(2*(width r u v-r))) ≤ a * (2*K*q^width r u v)^2
  rw [mul_assoc, mul_left_comm (q^(r+r)), hh]
  apply mul_le_mul_of_nonneg_left _ ha
  nlinarith only [mul_nonneg (sq_nonneg (K:ℝ)) (sq_nonneg (q^width r u v))]


theorem moved_pair (hk : lossAt F N K) (ha : A.Monic) (hb : B.Monic) (hr : R.Monic)
    (hc : IsCoprime A B) (hn : (A*R).natDegree ≤ N) (hm : (B*R).natDegree ≤ N)
    (hd : D.Monic) (hψ : ψ ≠ 1) (he : aff e) (hy : aff y₀) (he' : aff e') (hy' : aff y₁)
    (c d c' d' : F[X]) (u v : ℕ) :
    ‖inner (moved L ψ (A*R) D c d e y₀ u v) (moved L ψ (B*R) D c' d' e' y₁ u v)‖ ≤
      volume F K i j (A*B*R).natDegree D.natDegree u v * grain L A R := by
  rw [moved_eq,moved_eq]
  apply le_trans (inner_sum _ _ (item L ψ (A*R) D c d e y₀) (item L ψ (B*R) D c' d' e' y₁))
  apply le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    item_pair L (D := D) hk ha hb hr hc hn hm hψ he hy he' hy' c d c' d' x y)
  apply le_trans (le_of_eq (colored_sum (window (A*R) D u v) (window (B*R) D u v) (color ψ (A*R) D.natDegree) (color ψ (B*R) D.natDegree)
    (fun x => scale (A*R) x.1.val x.2.val) (fun x => scale (B*R) x.1.val x.2.val)
    (factor F K (A*B*R).natDegree i j D.natDegree * grain L A R)))
  let T := (window (A*R) D u v).image (color ψ (A*R) D.natDegree)
  have h := load_pair hk (ha.mul hr) hn (hb.mul hr) hm hd hψ u v T
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (grain_nonneg ..)
  apply le_trans _ (cost_factor ..)
  exact mul_le_mul_of_nonneg_left h (by unfold factor;positivity)

end Spectrum
end DswBreach.Switch
end
end

/- SharpModuli -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Spectrum
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {ψ : AddChar F ℂ} {u v : V F P.natDegree}

variable {e e' : V F i → F[X]} {y₀ y₁ : V F j → F[X]}
variable {Q : F[X]}

variable (L : Form F[X])

def share (G S : F[X]) := scale G S 0 / (Fintype.card F:ℝ)^G.natDegree

lemma share_nonneg (G S : F[X]) : 0 ≤ share G S :=
  div_nonneg (scale_pos ..).le (by positivity)

lemma share_cost (G S : F[X]) :
    share G S * (Fintype.card F:ℝ)^G.natDegree = scale G S 0 :=
  div_mul_cancel₀ _ (by positivity)

lemma sharp_average (hk : lossAt F N K) (hg : G.Monic) (hs : S ≠ 0) (hn : S.natDegree ≤ N)
    (n : ℕ) :
    (∑ J : M F n, scale (G*J.val) S 0) ≤
      scale G S 0 * ((K:ℝ)*(Fintype.card F:ℝ)^n) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (scale_average hk hs hn n) (scale_pos ..).le)
  rw [mul_sum]
  refine sum_le_sum fun J _ => ?_
  obtain ⟨h1,h2,_⟩ := dvd_common.mp (dvd_refl (common (G*J.val) S 0))
  obtain ⟨A,B,ha,hb,he⟩ := exists_dvd_and_dvd_of_dvd_mul h1
  rw [he] at h2
  have h3 : common (G*J.val) S 0 ∣ common G S 0 * common J.val S 0 := by
    rw [he]
    exact mul_dvd_mul (dvd_common.mpr ⟨ha,(dvd_mul_right A B).trans h2,dvd_zero _⟩) (dvd_common.mpr ⟨hb,(dvd_mul_left B A).trans h2,dvd_zero _⟩)
  have hm := common_monic J.property.1 S 0
  have hm' := common_monic hg S 0
  have h := natDegree_le_of_dvd h3 (hm'.mul hm).ne_zero
  rw [hm'.natDegree_mul hm] at h
  rw [scale,scale,scale,← pow_add]
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos) h


lemma sharp_grain (hk : lossAt F N K) (hg : G.Monic) (hs : L.S ≠ 0) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (hd : d ≤ n) :
    (∑ T : M F d, ∑ A : M F (n-d), ∑ _ : M F (n-d), grain L A.val (G*T.val)) ≤
      share G L.S * ((K:ℝ)^2 * (Fintype.card F:ℝ)^(G.natDegree+n+(G.natDegree+n))) := by
  let q : ℝ := Fintype.card F
  have h1 (T : M F d) : (G*T.val).natDegree = G.natDegree+d := by
    rw [hg.natDegree_mul T.property.1,T.property.2]
  apply le_trans (sum_le_sum fun T _ => grain_left L hk (hg.mul T.property.1)
    ((h1 T).le.trans (by omega)) (n-d))
  simp only [h1,← mul_sum]
  have he := sharp_average hk hg hs ht d
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity))
  rw [show G.natDegree+n+(G.natDegree+n) =
    (n-d)+(G.natDegree+d)+(n-d)+G.natDegree+d by omega]
  rw [← share_cost G L.S]
  simp only [pow_add]
  exact le_of_eq (by ring)

lemma sharp_moduli (hk : lossAt F N K) (hg : G.Monic) (hs : L.S ≠ 0) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (f : M F n → M F n → ℝ)
    {p : ℝ} (hp : 0 ≤ p)
    (hf : ∀ J H : M F n, ∀ d ∈ range (n+1), ∀ T : M F d, ∀ A B : M F (n-d),
      J.val=T.val*A.val → H.val=T.val*B.val → IsCoprime A.val B.val →
        f J H ≤ p * grain L A.val (G*T.val)) :
    (∑ J, ∑ H, f J H) ≤
      share G L.S * (((n:ℝ)+1) * (p * ((K:ℝ)^2 * (Fintype.card F:ℝ)^(G.natDegree+n+(G.natDegree+n))))) := by
  apply le_trans (cover_sum f (fun _ T A _ => p*grain L A.val (G*T.val))
    (fun _ _ _ _ => mul_nonneg hp (grain_nonneg ..)) hf)
  rw [mul_left_comm (share G L.S)]
  conv_rhs => rw [← Nat.cast_succ,← nsmul_eq_mul,← card_range n.succ]
  refine sum_le_card_nsmul _ _ _ fun d hd => ?_
  simp only [← mul_sum]
  rw [mul_left_comm (share G L.S)]
  exact mul_le_mul_of_nonneg_left (sharp_grain L hk hg hs ht hn
    (Nat.le_of_lt_succ (mem_range.mp hd))) hp


end Spectrum
end DswBreach.Switch
end
end

/- ShiftFamily -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Spectrum
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {ψ : AddChar F ℂ} {u v : V F P.natDegree}

variable {e e' : V F i → F[X]} {y₀ y₁ : V F j → F[X]}
variable {Q : F[X]}

variable (L : Form F[X])

def broad (ψ : AddChar F ℂ) (G D c d : F[X]) (e : V F i → F[X]) (y₀ : V F j → F[X])
    (n u v : ℕ) : Sheet F D.natDegree i j :=
  fun μ ν => family L ψ G D c d (displace e μ) (displace y₀ ν) n u v

theorem broad_pair (hk : lossAt F N K) (hg : G.Monic) (hs : L.S ≠ 0) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (hd : D.Monic) (hψ : ψ ≠ 1)
    (he : aff e) (hy : aff y₀) (he' : aff e') (hy' : aff y₁)
    (c d c' d' : F[X]) (u v : ℕ) :
    ‖inner (broad L ψ G D c d e y₀ n u v) (broad L ψ G D c' d' e' y₁ n u v)‖ ≤
      share G L.S * budget F K i j G.natDegree D.natDegree n u v := by
  let f (J : M F n) := moved L ψ (G*J.val) D c d e y₀ u v
  let f' (J : M F n) := moved L ψ (G*J.val) D c' d' e' y₁ u v
  apply le_trans (inner_sum univ univ f f')
  apply sharp_moduli L hk hg hs ht hn _ (volume_nonneg ..)
  intro J H d₀ hd₀ T A B hJ hH hab
  have hA : G*J.val = A.val*(G*T.val) := by rw [hJ];ring
  have hB : G*H.val = B.val*(G*T.val) := by rw [hH];ring
  have hn1 : (A.val*(G*T.val)).natDegree ≤ N := by
    rw [← hA,hg.natDegree_mul J.property.1,J.property.2];exact hn
  have hn2 : (B.val*(G*T.val)).natDegree ≤ N := by
    rw [← hB,hg.natDegree_mul H.property.1,H.property.2];exact hn
  have hh : (A.val*B.val*(G*T.val)).natDegree ≤ G.natDegree+n+n := by
    rw [(A.property.1.mul B.property.1).natDegree_mul (hg.mul T.property.1),
      A.property.1.natDegree_mul B.property.1,hg.natDegree_mul T.property.1,A.property.2,
      B.property.2,T.property.2]
    have := mem_range.mp hd₀
    omega
  unfold f f'
  rw [hA,hB]
  exact (moved_pair L hk A.property.1 B.property.1 (hg.mul T.property.1) hab hn1 hn2
    hd hψ he hy he' hy' c d c' d' u v).trans
      (mul_le_mul_of_nonneg_right (volume_mono _ _ _ _ _ _ hh) (grain_nonneg ..))


lemma inner_self (f : Sheet F r i j) :
    ‖inner f f‖ = ∑ μ, ∑ ν, ∑ a, ∑ b, ‖f μ ν a b‖^2 := by
  have h : inner f f = ((∑ μ, ∑ ν, ∑ a, ∑ b, ‖f μ ν a b‖^2 : ℝ):ℂ) := by
    simp only [inner,pairing,Complex.ofReal_sum,Complex.ofReal_pow,Complex.mul_conj']
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

lemma broad_square (hk : lossAt F N K) (hg : G.Monic) (hs : L.S ≠ 0) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (hd : D.Monic) (hψ : ψ ≠ 1)
    (he : aff e) (hy : aff y₀) (c d : F[X]) (u v : ℕ) :
    (∑ μ, ∑ ν, ∑ a, ∑ b, ‖broad L ψ G D c d e y₀ n u v μ ν a b‖^2) ≤
      share G L.S * (debit K (Fintype.card F) i j G.natDegree D.natDegree n u v *
        (Fintype.card F:ℝ)^(2*(G.natDegree+n))) := by
  rw [← inner_self,← budget_eq]
  exact broad_pair L hk hg hs ht hn hd hψ he hy he hy c d c d u v


end Spectrum
end DswBreach.Switch
end
end

/- ShadeFluct -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Spectrum
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {ψ : AddChar F ℂ} {u v : V F P.natDegree}

variable {e e' : V F i → F[X]} {y₀ y₁ : V F j → F[X]}
variable {Q : F[X]}

variable (L : Form F[X])

abbrev Pool (F : Type) [Field F] (r i j : ℕ) := V F r → V F r → V F i → V F j → Quad F

structure AtlasPool (Q : Pool F D.natDegree i j) (D' : F[X]) where
  c : F[X]
  d : F[X]
  e : V F i → F[X]
  y₀ : V F j → F[X]
  he : aff e
  hy : aff y₀
  x : V F i → Equiv.Perm (V F D.natDegree)
  y : V F j → Equiv.Perm (V F D.natDegree)
  param : ∀ μ ν a b, matchesBox L (Q μ ν a b) D' (c+a.val) (d+b.val)
    (displace e (x a μ) a) (displace y₀ (y b ν) b)

variable {Q₀ : Pool F D.natDegree i j} {u v t : ℕ}

def movePool (h : AtlasPool L (D := D) Q₀ D) (x y : F[X]) :
    AtlasPool L (D := D) (fun μ ν a b => (Q₀ μ ν a b).shift x y) D where
  c := h.c
  d := h.d
  e a := h.e a + D*x
  y₀ b := h.y₀ b + -D*y
  he := fun a b => by dsimp;linear_combination h.he a b
  hy := fun a b => by dsimp;linear_combination h.hy a b
  x := h.x
  y := h.y
  param μ ν a b := by
    dsimp only [displace]
    rw [add_right_comm (h.e a),add_right_comm (h.y₀ b)]
    exact shifted L (h.param μ ν a b) x y

lemma pool_norm (h : AtlasPool L (D := D) Q₀ D) (hg : G.Monic) (hψ : ψ ≠ 1)
    (hu : u ≤ G.natDegree+n) (hv : v ≤ G.natDegree+n)
    (μ ν : V F D.natDegree) (a : V F i) (b : V F j) :
    (Fintype.card F:ℝ)^(2*(G.natDegree+n))*|(Q₀ μ ν a b).fluct G n u v| =
    (Fintype.card F:ℝ)^(u+v)*‖broad L ψ G D h.c h.d h.e h.y₀ n
      (G.natDegree+n-u) (G.natDegree+n-v) (h.x a μ) (h.y b ν) a b‖ := by
  have hz := congrArg norm (fluct_eq L (h.param μ ν a b) hg hψ rfl hu hv)
  simpa only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    two_mul,family,broad] using hz

lemma pool_square (h : AtlasPool L (D := D) Q₀ D) (hg : G.Monic) (hψ : ψ ≠ 1)
    (hu : u ≤ G.natDegree+n) (hv : v ≤ G.natDegree+n)
    (μ ν : V F D.natDegree) (a : V F i) (b : V F j) :
    ((Fintype.card F:ℝ)^(2*(G.natDegree+n)))^2*((Q₀ μ ν a b).fluct G n u v)^2 =
    ((Fintype.card F:ℝ)^(u+v))^2 * ‖broad L ψ G D h.c h.d h.e h.y₀ n
      (G.natDegree+n-u) (G.natDegree+n-v) (h.x a μ) (h.y b ν) a b‖^2 := by
  rw [← sq_abs ((Q₀ μ ν a b).fluct G n u v),← mul_pow,← mul_pow, pool_norm L h hg hψ hu hv]

lemma interchange {I₁ I₂ I₃ I₄ : Type} [Fintype I₁] [Fintype I₂] [Fintype I₃] [Fintype I₄]
    (f : I₁ → I₂ → I₃ → I₄ → ℝ) :
    (∑ x, ∑ y, ∑ u, ∑ v, f x y u v) = ∑ u, ∑ v, ∑ x, ∑ y, f x y u v := by
  simp_rw [sum_comm (s := (univ : Finset I₂)) (t := (univ : Finset I₃))]
  rw [sum_comm (s := (univ : Finset I₁)) (t := (univ : Finset I₃))]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [sum_comm (s := (univ : Finset I₂)) (t := (univ : Finset I₄))]
  rw [sum_comm (s := (univ : Finset I₁)) (t := (univ : Finset I₄))]

lemma perm_block (f : Sheet F r i j) (x : V F i → Equiv.Perm (V F r))
    (y : V F j → Equiv.Perm (V F r)) :
    (∑ μ, ∑ ν, ∑ a, ∑ b, ‖f (x a μ) (y b ν) a b‖^2) =
      ∑ μ, ∑ ν, ∑ a, ∑ b, ‖f μ ν a b‖^2 := by
  rw [interchange]
  conv_rhs => rw [interchange]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp (x a) (fun μ => ∑ ν, ‖f μ ν a b‖^2)]
  exact sum_congr rfl fun μ _ => Equiv.sum_comp (y b) (fun ν => ‖f (x a μ) ν a b‖^2)

theorem pool_energy (hk : lossAt F N K) (hg : G.Monic) (hs : L.S ≠ 0) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (hd : D.Monic) (hψ : ψ ≠ 1)
    (hu : u ≤ G.natDegree+n) (hv : v ≤ G.natDegree+n) (h : AtlasPool L (D := D) Q₀ D) :
    (Fintype.card F:ℝ)^(2*(G.natDegree+n)) *
        (∑ μ, ∑ ν, ∑ a, ∑ b, ((Q₀ μ ν a b).fluct G n u v)^2) ≤
      ((Fintype.card F:ℝ)^(u+v))^2 * (share G L.S *
        debit K (Fintype.card F) i j G.natDegree D.natDegree n
        (G.natDegree+n-u) (G.natDegree+n-v)) := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (Fintype.card F:ℝ)^(2*(G.natDegree+n)))
  rw [← mul_assoc,← sq]
  conv_lhs => simp only [mul_sum,pool_square L h hg hψ hu hv]
  simp only [← mul_sum]
  rw [perm_block, mul_comm _ (_^2 * _),mul_assoc (_^2 : ℝ),mul_assoc (share G L.S)]
  exact mul_le_mul_of_nonneg_left (broad_square L hk hg hs ht hn hd hψ h.he h.hy _ _ _ _)
    (by positivity)

end Spectrum
end DswBreach.Switch
end
end

/- ShadeOsc -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Spectrum
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {ψ : AddChar F ℂ} {u v : V F P.natDegree}

variable {e e' : V F i → F[X]} {y₀ y₁ : V F j → F[X]}
variable {Q : F[X]}

variable (L : Form F[X])

variable {Q₀ : Pool F D.natDegree i j} {u v t : ℕ}

theorem shade_osc (hk : lossAt F N K) (hg : G.Monic) (hs : L.S ≠ 0) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+t ≤ N) (hd : D.Monic) (hψ : ψ ≠ 1) (h : AtlasPool L (D := D) Q₀ D)
    (hu : u ≤ l) (hv : v ≤ m) (hi : u ≤ G.natDegree+t) (hj : v ≤ G.natDegree+t)
    (hst : ∀ μ ν a b, (Q₀ μ ν a b).Stable l m u v (d+t))
    {T : Finset (Quad.Point F l m)} (hT : ∀ μ ν a b, (Q₀ μ ν a b).band l m (d+t) ⊆ T)
    {B : ℝ} (hB : ∀ μ ν a b, (((Q₀ μ ν a b).band l m (d+t)).card:ℝ) ≤ B) :
    (Fintype.card F:ℝ)^(2*(G.natDegree+t)) *
        (∑ μ, ∑ ν, ∑ a, ∑ b, ((Q₀ μ ν a b).osc G l m d t)^2) ≤
      B * (T.card:ℝ) * (share G L.S * debit K (Fintype.card F) i j G.natDegree D.natDegree t
        (G.natDegree+t-u) (G.natDegree+t-v)) := by
  let q : ℝ := Fintype.card F
  let w := share G L.S * debit K (Fintype.card F) i j G.natDegree D.natDegree t
        (G.natDegree+t-u) (G.natDegree+t-v)
  let f (μ ν : V F D.natDegree) (a : V F i) (b : V F j) (e : Quad.Point F l m) :=
    (((Q₀ μ ν a b).shift e.1.val e.2.val).fluct G t u v)^2
  have he (e : Quad.Point F l m) :
      q^(2*(G.natDegree+t)) * (∑ μ, ∑ ν, ∑ a, ∑ b, f μ ν a b e) ≤ (q^(u+v))^2 * w :=
    pool_energy L hk hg hs ht hn hd hψ hi hj (movePool L h _ _)
  have hp : 0 ≤ B := (Nat.cast_nonneg _).trans (hB 0 0 0 0)
  have h1 : (q^(u+v))^2*(∑ μ, ∑ ν, ∑ a, ∑ b, ((Q₀ μ ν a b).osc G l m d t)^2) ≤
      B * ∑ e ∈ T, ∑ μ, ∑ ν, ∑ a, ∑ b, f μ ν a b e := by
    rw [← sum_point T (fun μ ν e => ∑ a, ∑ b, f μ ν a b e)]
    simp_rw [← sum_point T (f _ _)]
    simp only [mul_sum]
    exact sum_le_sum fun μ _ => sum_le_sum fun ν _ => sum_le_sum fun a _ => sum_le_sum fun b _ =>
      (osc_square (Q₀ μ ν a b) hg hu hv (hst μ ν a b) (hT μ ν a b) (hB μ ν a b)).trans_eq (mul_sum ..)
  apply le_of_mul_le_mul_left _ (by unfold q;positivity : (0:ℝ) < (q^(u+v))^2)
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [mul_left_comm _ B,mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ (fun e _ => he e)) hp)
  rw [nsmul_eq_mul]
  change B * ((T.card:ℝ)*((q^(u+v))^2*w)) ≤ (q^(u+v))^2*(B*T.card*w)
  exact le_of_eq (by ring)


end Spectrum
end DswBreach.Switch
end
end

/- AtlasPerm -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

namespace Atlas
variable {t : Fin k → F} (p : Atlas h D s t d) {u v : F[X]} {η : ℕ}

open Block Spectrum
variable {ζ δ c τ : ℕ} {ψ : AddChar F ℂ}

lemma e_low (hd : D.Monic) (u μ : F[X]) :
    p.e u μ-p.e u 0 ∈ V F D.natDegree := by
  have h1 := (p.block μ 0).M₀_low hd u
  have h2 := (p.block 0 0).M₀_low hd u
  rw [leadL_degree _ hd] at h1 h2
  have hh := (monic_X_pow k (R := F)).mul h.left_monic
  apply (mul_lt_iff hh.ne_zero _ D.natDegree).mp
  rw [(monic_X_pow k).natDegree_mul h.left_monic,natDegree_X_pow,
    show D.natDegree + (k+h.left.natDegree) = k+D.natDegree+h.left.natDegree by omega]
  convert (V F _).sub_mem h1 h2 using 1
  simp only [M₀,block]
  ring

lemma y_low (hd : D.Monic) (v ν : F[X]) :
    p.y v ν-p.y v 0 ∈ V F D.natDegree := by
  have h1 := (p.block 0 ν).N₀_low hd v
  have h2 := (p.block 0 0).N₀_low hd v
  rw [leadR_degree _ hd] at h1 h2
  have hh := (monic_X_pow k (R := F)).mul h.right_monic
  apply (mul_lt_iff hh.ne_zero _ D.natDegree).mp
  rw [(monic_X_pow k).natDegree_mul h.right_monic,natDegree_X_pow,
    show D.natDegree + (k+h.right.natDegree) = k+D.natDegree+h.right.natDegree by omega]
  convert (V F _).sub_mem h2 h1 using 1
  simp only [N₀,block]
  ring

def px (hd : D.Monic) (u : F[X]) : Equiv.Perm (V F D.natDegree) := by
  refine Equiv.ofBijective (fun μ => ⟨p.e u μ.val-p.e u 0,p.e_low hd _ _⟩)
    (Finite.injective_iff_bijective.mp ?_)
  intro μ ν he
  have hh : p.e u μ.val = p.e u ν.val := sub_left_inj.mp (congrArg Subtype.val he)
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply short_zero_of_dvd hd.ne_zero rfl ((V F _).sub_mem μ.property ν.property)
  have h1 := affine_mod (p.xform u μ.val)
  rw [hh] at h1
  convert dvd_sub (affine_mod (p.xform u ν.val)) h1 using 1
  ring

def py (hd : D.Monic) (v : F[X]) : Equiv.Perm (V F D.natDegree) := by
  refine Equiv.ofBijective (fun μ => ⟨p.y v μ.val-p.y v 0,p.y_low hd _ _⟩)
    (Finite.injective_iff_bijective.mp ?_)
  intro μ ν he
  have hh : p.y v μ.val = p.y v ν.val := sub_left_inj.mp (congrArg Subtype.val he)
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply short_zero_of_dvd hd.ne_zero rfl ((V F _).sub_mem μ.property ν.property)
  have h1 := affine_mod' (p.yform v μ.val)
  rw [hh] at h1
  convert dvd_sub h1 (affine_mod' (p.yform v ν.val)) using 1
  ring

def sheet (u v : F[X]) : Pool F D.natDegree i j :=
  fun μ ν => (p.block μ.val ν.val).family u v

def pool (hd : D.Monic) (u v : F[X]) : AtlasPool h.adj.N
    (D := D) (p.sheet (i := i) (j := j) u v) D where
  c := u
  d := v
  e x := p.e (u+x.val) 0
  y₀ y := p.y (v+y.val) 0
  he := (p.block 0 0).e_affine hd u
  hy := (p.block 0 0).y_affine hd v
  x a := p.px hd (u+a.val)
  y b := p.py hd (v+b.val)
  param μ ν x y := by
    simp only [displace,px,py,Equiv.ofBijective_apply,add_sub_cancel]
    exact ((p.block μ.val ν.val).params (u+x.val) (v+y.val)).value

end Atlas
end Central
end DswBreach.Switch
end
end

/- AtlasCover -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

namespace Atlas
variable {t : Fin k → F} (p : Atlas h D s t d) {u v : F[X]} {η : ℕ}

open Block Spectrum
variable {ζ δ c τ : ℕ} {ψ : AddChar F ℂ}

variable {e : ℕ} {u₁ v₁ : F[X]}

section
variable (p₁ : Block h D μ ν s t d) (p₂ : Block h D 0 0 s t d)
lemma first_cross (hd : D.Monic) (hl : p₁.leadL.natDegree ≤ l) (u u₁ x : F[X]) :
    p₁.first u x-p₂.first u₁ x ∈ V F l := by
  rw [Block.first,Block.first]
  change _ + p₁.leadL*x - (_ + p₁.leadL*x) ∈ _
  rw [add_sub_add_right_eq_sub]
  apply LT_mono hl
  simpa using (V F _).sub_mem (p₁.M₀_low hd u) (p₂.M₀_low hd u₁)

lemma last_cross (hd : D.Monic) (hr : p₁.leadR.natDegree ≤ l) (v v₁ y : F[X]) :
    p₁.last v y-p₂.last v₁ y ∈ V F l := by
  rw [Block.last,Block.last]
  change _ + p₁.leadR*y - (_ + p₁.leadR*y) ∈ _
  rw [add_sub_add_right_eq_sub]
  apply LT_mono hr
  simpa using (V F _).sub_mem (p₁.N₀_low hd v) (p₂.N₀_low hd v₁)

lemma cross_cover (hd : D.Monic) (hs : shapeAt L s t) (hi : i+p₁.leadL.natDegree ≤ d)
    (hj : j+p₁.leadR.natDegree ≤ d) (hu : horizontal h*u ∈ V F (d+1))
    (hv : vertical h*v ∈ V F (d+1)) (hv₁ : vertical h*v₁ ∈ V F (d+1))
    (hl : p₂.leadL.natDegree ≤ l) (hr : p₂.leadR.natDegree ≤ l)
    (h₁ : horizontal h*u-horizontal h*u₁ ∈ V F l)
    (h₂ : vertical h*v-vertical h*v₁ ∈ V F l)
    (he : k+d+l ≤ z+p₂.divisor.natDegree) (hz : n < z) :
    (p₁.params u v).quad.band i j n ⊆ (p₂.params u₁ v₁).quad.lows i j z := by
  intro e he'
  have hx := (mem_filter.mp ((p₁.params u v).quad.band_sub _ _ _ he')).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have h₃ : (p₁.params u v).quad.eval e.1.val e.2.val -
      (p₂.params u₁ v₁).quad.eval e.1.val e.2.val ∈ V F z := by
    apply (mul_lt_iff p₁.divisor_monic.ne_zero _ _).mp
    rw [mul_sub,← p₁.bridge hs.1,show p₁.divisor = p₂.divisor from rfl,← p₂.bridge hs.1]
    exact LT_mono he (val_sub hs.2 hu hv (low_monic (p₁.first_mem hd hi u e.1))
      (low_monic (p₂.last_mem hd hj v₁ e.2)) hv₁ (low_monic (p₂.first_mem hd hi u₁ e.1)) h₁ h₂
      (first_cross p₁ p₂ hd hl u u₁ _) (last_cross p₁ p₂ hd hr v v₁ _))
  simpa using (V F z).sub_mem (LT_mono hz hx) h₃

end

lemma transferLayer (a : (p.block 0 0).Layer i j z n τ e m r) (μ ν : F[X]) :
    (p.block μ ν).Layer i j z n τ e m r :=
  ⟨⟨a.li,a.lj,a.ceiling⟩,a.drop,a.lower,a.ha,a.hb⟩

lemma atlas_cover (a : (p.block 0 0).Layer i j z n τ e m r) (hd : D.Monic) (hs : shapeAt L s t)
    (μ ν : V F D.natDegree) (u : V F (m+e)) (v : V F (r+e)) (x : V F m) (y : V F r) :
    (p.sheet u.val v.val μ ν x y).band i j (z+τ) ⊆
      ((p.block 0 0).params u.val v.val).quad.lows i j (z+n+1-e) := by
  have hA := a.ha
  have hB := a.hb
  have h0 := a.ceiling
  have h1 := a.li
  have h2 := a.lj
  obtain ⟨h3,h4⟩ := le_min_iff.mp a.drop
  have h5 := a.lower
  refine cross_cover (p.block μ.val ν.val) (p.block 0 0) hd hs h1.le h2.le (a.hull u x) (a.hull' v y)
    (LT_mono hB.le ((mul_lt_iff (vertical_monic h).ne_zero _ _).mpr v.property))
    (l := d+1-e) (by omega) (by omega) ?_ ?_ (by omega) (by omega)
  · rw [mul_add,add_sub_cancel_left]
    exact LT_mono (by omega) ((mul_lt_iff (horizontal_monic h).ne_zero _ _).mpr x.property)
  rw [mul_add,add_sub_cancel_left]
  exact LT_mono (by omega) ((mul_lt_iff (vertical_monic h).ne_zero _ _).mpr y.property)



end Atlas
end Central
end DswBreach.Switch
end
end

/- AtlasShade -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

namespace Atlas
variable {t : Fin k → F} (p : Atlas h D s t d) {u v : F[X]} {η : ℕ}

open Block Spectrum
variable {ζ δ c τ : ℕ} {ψ : AddChar F ℂ}

variable {e : ℕ}

lemma local_shade (a : (p.block 0 0).Layer i j z n τ e m r) (hd : D.Monic) (hs : shapeAt L s t)
    (hg : G.Monic) (hψ : ψ ≠ 1) (hk : lossAt F N K) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+τ ≤ N) (u : V F (m+e)) (v : V F (r+e)) :
    (Fintype.card F:ℝ)^(2*(G.natDegree+τ)) *
      (∑ μ, ∑ ν, ∑ x : V F m, ∑ y : V F r, ((p.sheet u.val v.val μ ν x y).osc G i j z τ)^2) ≤
      (((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-saved e k L.S.natDegree)) *
        ((((p.block 0 0).params u.val v.val).quad.lows i j (z+n+1-e)).card:ℝ) *
          (share G h.adj.N.S * charge (Fintype.card F) K G.natDegree D.natDegree n τ i j m r) := by
  have h1 := a.lower
  have hs' : h.adj.N.S ∣ L.S := ⟨h.U,h.adj.base.trans (mul_comm ..)⟩
  have h2 := (natDegree_le_of_dvd hs' hs.1).trans ht
  exact shade_osc h.adj.N hk hg (Parameters.nonzero_s h hs.1) h2 hn hd hψ
    (p.pool hd u.val v.val) (by omega) (by omega) (by omega) (by omega)
    (fun μ ν => (p.transferLayer a μ.val ν.val).stable hd hs u v)
    (fun μ ν => p.atlas_cover a hd hs μ ν u v)
    (fun μ ν x y => (p.transferLayer a μ.val ν.val).top hd hs (u.val+x.val) (v.val+y.val))

lemma sum_shade (a : (p.block 0 0).Layer i j z n τ e m r) (hd : D.Monic) (hs : shapeAt L s t)
    (hg : G.Monic) (hψ : ψ ≠ 1) (hk : lossAt F N K) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+τ ≤ N) (v : V F (r+e)) :
    (Fintype.card F:ℝ)^(2*(G.natDegree+τ)) *
      (∑ u : V F (m+e), ∑ μ, ∑ ν, ∑ x : V F m, ∑ y : V F r, ((p.sheet u.val v.val μ ν x y).osc G i j z τ)^2) ≤
      ((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-saved e k L.S.natDegree) *
        (Fintype.card F:ℝ)^(i+j+m) *
          (share G h.adj.N.S * charge (Fintype.card F) K G.natDegree D.natDegree n τ i j m r) := by
  rw [mul_sum]
  apply le_trans (sum_le_sum fun u _ => p.local_shade a hd hs hg hψ hk ht hn u v)
  simp only [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.mean hd hs v) (by positivity))
    (mul_nonneg (share_nonneg ..) (charge_nonneg _ _ (by positivity) ..))


lemma translate_pool (m r e s : ℕ) (f : V F s → V F s → F[X] → F[X] → ℝ) :
    (∑ v : V F (r+e), ∑ u : V F (m+e), ∑ μ, ∑ ν, ∑ x : V F m, ∑ y : V F r,
      f μ ν (u.val+x.val) (v.val+y.val)) =
      (Fintype.card F:ℝ)^(m+r) * ∑ μ, ∑ ν, ∑ u : V F (m+e), ∑ v : V F (r+e),
        f μ ν u.val v.val := by
  rw [interchange,mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun ν _ => translate_all m r e (f μ ν)

theorem global_shade (a : (p.block 0 0).Layer i j z n τ e m r) (hd : D.Monic)
    (hs : shapeAt L s t) (hg : G.Monic) (hψ : ψ ≠ 1) (hk : lossAt F N K)
    (ht : L.S.natDegree ≤ N) (hn : G.natDegree+τ ≤ N) :
    (Fintype.card F:ℝ)^(2*(G.natDegree+τ)) * ((Fintype.card F:ℝ)^(m+r) *
      ∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u : V F (m+e), ∑ v : V F (r+e),
        ((p.form u.val v.val μ.val ν.val).osc G i j z τ)^2) ≤
      share G h.adj.N.S * tax (Fintype.card F) K i j k L.S.natDegree n τ e m r
        G.natDegree D.natDegree := by
  rw [← translate_pool m r e D.natDegree (fun μ ν u v =>
    ((p.form u v μ.val ν.val).osc G i j z τ)^2),mul_sum]
  apply le_trans (sum_le_card_nsmul _ _ _ (fun v _ => p.sum_shade a hd hs hg hψ hk ht hn v))
  rw [card_univ,card_V,nsmul_eq_mul,Nat.cast_pow,tax]
  exact le_of_eq (by ring)

end Atlas
end Central
end DswBreach.Switch
end
end

/- AtlasHigh -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

namespace Atlas
variable {t : Fin k → F} (p : Atlas h D s t d) {u v : F[X]} {η : ℕ}

open Block Spectrum
variable {ζ δ c τ : ℕ} {ψ : AddChar F ℂ}

variable {e : ℕ}

lemma layer_bound (a : (p.block 0 0).Layer i j z n τ e m r) (hd : D.Monic) (hs : shapeAt L s t)
    (hg : G.Monic) (hψ : ψ ≠ 1) (hk : lossAt F N K) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (he : e = cutting i j n τ)
    (hb : enough i j k L.S.natDegree n (m+e) (r+e) G.natDegree D.natDegree c) :
    (∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u : V F (m+e), ∑ v : V F (r+e), ((p.form u.val v.val μ.val ν.val).osc G i j z τ)^2) ≤
      share G h.adj.N.S * layerCost (Fintype.card F) K i n c := by
  have hτ := (Nat.le_add_right _ e).trans a.lower
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have h1 := (p.global_shade a hd hs hg hψ hk ht (by omega)).trans
    (mul_le_mul_of_nonneg_left (tax_power hq (by positivity) hτ he hb) (share_nonneg ..))
  rw [mul_left_comm (share ..),mul_left_comm (share ..)] at h1
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h1 (by positivity)) (by positivity)

lemma layout_bound (a : (p.block 0 0).Layout i j z n) (hd : D.Monic) (hs : shapeAt L s t)
    (hg : G.Monic) (hψ : ψ ≠ 1) (hk : lossAt F N K) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (hτ : τ ≤ n)
    (hA : m+(horizontal h).natDegree = d+1) (hB : r+(vertical h).natDegree = d+1)
    (hx : min i j ≤ min m r)
    (hb : enough i j k L.S.natDegree n m r G.natDegree D.natDegree c) :
    (∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u : V F m, ∑ v : V F r, ((p.form u.val v.val μ.val ν.val).osc G i j z τ)^2) ≤
      share G h.adj.N.S * layerCost (Fintype.card F) K i n c := by
  let e := cutting i j n τ
  have he : e ≤ min i j := min_le_left ..
  have he' : e ≤ n-τ := min_le_right ..
  have hu := Nat.sub_add_cancel (he.trans (hx.trans (min_le_left ..)))
  have hv := Nat.sub_add_cancel (he.trans (hx.trans (min_le_right ..)))
  have hh : (p.block 0 0).Layer i j z n τ e (m-e) (r-e) :=
    ⟨a,he,by omega,by rw [hu,hA],by rw [hv,hB]⟩
  have ht' := p.layer_bound hh hd hs hg hψ hk ht hn rfl (c := c) (by rw [hu,hv];exact hb)
  rwa [hu,hv] at ht'


theorem shade_high (a : (p.block 0 0).Layout i j z n) (hd : D.Monic) (hs : shapeAt L s t)
    (hg : G.Monic) (hψ : ψ ≠ 1) (hk : lossAt F N K) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N)
    (hA : m+(horizontal h).natDegree = d+1) (hB : r+(vertical h).natDegree = d+1)
    (hx : min i j ≤ min m r)
    (hb : enough i j k L.S.natDegree n m r G.natDegree D.natDegree c) :
    (∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u : V F m, ∑ v : V F r,
      ((p.form u.val v.val μ.val ν.val).high G i j z n)^2) ≤
      share G h.adj.N.S * highCost (Fintype.card F) K i n c := by
  apply le_trans (sum_le_sum fun μ _ => sum_le_sum fun ν _ =>
    sum_le_sum fun u _ => sum_le_sum fun v _ =>
      cauchy_layer (p.form u.val v.val μ.val ν.val) G i j z n)
  simp only [← mul_sum]
  simp_rw [sum_point (range (n+1)) (i := m) (j := r)]
  rw [sum_point,highCost,mul_left_comm (share ..)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (sum_le_card_nsmul _ _ _ (fun τ hτ =>
    p.layout_bound a hd hs hg hψ hk ht hn (Nat.le_of_lt_succ (mem_range.mp hτ)) hA hB hx hb))
  rw [card_range,nsmul_eq_mul,Nat.cast_succ,mul_left_comm]

end Atlas
end Central
end DswBreach.Switch
end
end

/- UniformBias -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

variable (Q : Quad F)

lemma mass_abs (hk : lossAt F N K) (hp : P.Monic) (hn : P.natDegree ≤ N) :
    |Q.mass P| ≤ (K:ℝ)^2 * scale P Q.S 0 := by
  have h := mass_cap hk hp hn Q
  have hh : Q.mass P = (∑ x : V F P.natDegree, ∑ y : V F P.natDegree,
      Q.hit P x.val y.val) / (Fintype.card F:ℝ)^P.natDegree := by
    simp only [Q.line_eq]
    rfl
  rw [hh,abs_of_nonneg (by unfold Quad.hit;positivity)]
  exact (div_le_iff₀ (by positivity)).mpr h

theorem uniform_bias (hk : lossAt F N K) (hg : G.Monic)
    (hs : Q.S ≠ 0) (hs' : Q.S.natDegree ≤ N) (hn : G.natDegree+l ≤ N) :
    |Q.bias G l| ≤ (K:ℝ)^3 := by
  change |((∑ J : M F l, Q.mass (G*J.val))/(Fintype.card F:ℝ)^l) /
    (Fintype.card F:ℝ)^G.natDegree| ≤ _
  rw [abs_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card F:ℝ)^l),
    abs_of_nonneg (by positivity : 0 ≤ (Fintype.card F:ℝ)^G.natDegree)]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_sum fun J _ => mass_abs Q hk (hg.mul J.property.1)
    (by rw [hg.natDegree_mul J.property.1,J.property.2];exact hn))
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (scaled_average hk hg hs hs' l) (by positivity))
  exact le_of_eq (by ring)

lemma card_board (F : Type) [Field F] [Fintype F] (H : Finset (Quad.Point F i j)) :
    (H.card:ℝ) ≤ (Fintype.card F:ℝ)^(i+j) := by
  have h : H.card ≤ Fintype.card F^(i+j) := by
    simpa [Quad.Point,card_V,pow_add] using card_le_univ H
  exact_mod_cast h

def flatCharge (q K : ℝ) (n i j : ℕ) := ((n:ℝ)+2)*(q^(i+j)*(K^3+K^3))

theorem flat_bound (hk : lossAt F N K) (hg : G.Monic)
    (hs : Q.S ≠ 0) (hs' : Q.S.natDegree ≤ N) (hn : G.natDegree+max n l ≤ N)
    (i j z : ℕ) :
    |Q.central G i j z l n| ≤ flatCharge (Fintype.card F) K n i j := by
  let U := (Fintype.card F:ℝ)^(i+j)*((K:ℝ)^3+K^3)
  have hl := uniform_bias Q hk hg hs hs' (l := l) (by omega)
  have hb (t : ℕ) (ht : t ∈ range (n+1)) :
      |((Q.band i j (z+t)).card:ℝ)*(Q.bias G t-Q.bias G l)| ≤ U := by
    rw [abs_mul,Nat.abs_cast]
    have h := mem_range.mp ht
    exact mul_le_mul (card_board ..)
      ((abs_sub ..).trans (add_le_add (uniform_bias Q hk hg hs hs' (by omega)) hl))
      (abs_nonneg _) (by positivity)
  rw [Quad.central]
  apply le_trans (b := U+((n:ℝ)+1)*U) _ (le_of_eq (by unfold U flatCharge;ring))
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,Nat.abs_cast,abs_neg]
    exact mul_le_mul (card_board ..) (hl.trans (le_add_of_nonneg_right (by positivity)))
      (abs_nonneg _) (by positivity)
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ U hb).trans_eq (by simp))

end Central
end DswBreach.Switch
end
end

/- LowMean -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

variable {u v : F[X]} {t : Fin k → F} {τ e η : ℕ}
open Block

namespace Atlas
variable (p : Atlas h D s t d)

lemma low_mean (μ ν : F[X]) (hd : D.Monic) (hs : shapeAt L s t)
    (ha : (p.block μ ν).Layout i j z n)
    (hm : m+(horizontal h).natDegree = d+1) (hv : vertical h*v ∈ V F (d+1))
    (hi : η ≤ i) (he : η ≤ m) (hn : η+τ ≤ n) :
    (∑ u ∈ nz F m, (((p.form u.val v μ ν).lows i j (z+τ+1)).card:ℝ)) ≤
      (Fintype.card F:ℝ)^(i+j+(m-η)) := by
  have h1 := ha.li
  have h2 := ha.ceiling
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ (nz F m)) (fun _ _ _ => by positivity))
  exact (p.block μ ν).low_average hd hs ha.lj.le hv (by omega) (by omega) i m

lemma cap_top (μ ν : F[X]) (hd : D.Monic) (hs : shapeAt L s t)
    (ha : (p.block μ ν).Layout i j z n)
    (hm : m+(horizontal h).natDegree = d+1) (hv : vertical h*v ∈ V F (d+1))
    (hi : η ≤ i) (he : η ≤ m) (hl : η ≤ l) (hn : η ≤ n) (ht : τ ≤ n) :
    (∑ u ∈ nz F m, (((p.form u.val v μ ν).band i j (z+τ)).card:ℝ)) ≤
      (Fintype.card F:ℝ)^(i+j+(m-η)+min τ l) := by
  apply le_trans (sum_le_sum fun u _ => Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card ((p.form u.val v μ ν).band_sub ..)))
  apply le_trans (p.low_mean μ ν hd hs ha hm hv (η := η-min τ l) (by omega) (by omega) (by omega))
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos) (by omega)

lemma cap_low (μ ν : F[X]) (hd : D.Monic) (hs : shapeAt L s t)
    (ha : (p.block μ ν).Layout i j z n)
    (hm : m+(horizontal h).natDegree = d+1) (hv : vertical h*v ∈ V F (d+1))
    (hi : η ≤ i) (he : η ≤ m) (hn : η ≤ n) :
    (∑ u ∈ nz F m, (((p.form u.val v μ ν).lows i j z).card:ℝ)) ≤
      (Fintype.card F:ℝ)^(i+j+(m-η)) := by
  apply le_trans _ (p.low_mean μ ν hd hs ha hm hv hi he (τ := 0) hn)
  refine sum_le_sum fun u _ => Nat.cast_le.mpr (card_le_card ?_)
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,LT_mono (by omega) (mem_filter.mp hx).2⟩

end Atlas
end Central
end DswBreach.Switch
end
end

/- MeanCenter -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

theorem mean_center {I : Type} (T : Finset I) (f : I → Quad F) {A B : ℝ}
    (ha : 0 ≤ A) (_hb : 0 ≤ B)
    (hf : ∀ x ∈ T, Major (f x) G l n A)
    (hl : (∑ x ∈ T, (((f x).lows i j z).card:ℝ)) ≤ B)
    (ht : ∀ τ ≤ n, (∑ x ∈ T, (((f x).band i j (z+τ)).card:ℝ)) ≤
      B * (Fintype.card F:ℝ)^min τ l) :
    (∑ x ∈ T, |(f x).central G i j z l n|) ≤ ((n:ℝ)+2)*(B*A) := by
  let q : ℝ := Fintype.card F
  have h (x) (hx : x ∈ T) :
      |(f x).central G i j z l n| ≤ ((f x).lows i j z).card * A +
      ∑ τ ∈ range (n+1), ((f x).band i j (z+τ)).card * (A/q^(min τ l)) := by
    rw [Quad.central]
    refine (abs_add_le ..).trans (add_le_add ?_ ((abs_sum_le_sum_abs ..).trans ?_))
    · rw [abs_mul,Nat.abs_cast,abs_neg]
      exact mul_le_mul_of_nonneg_left (hf x hx).low (by positivity)
    refine sum_le_sum fun τ hτ => ?_
    rw [abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ((hf x hx).top τ (Nat.le_of_lt_succ (mem_range.mp hτ))) (by positivity)
  apply le_trans (sum_le_sum h)
  rw [sum_add_distrib,← sum_mul,sum_comm (s := T)]
  apply le_trans (b := B*A+((n:ℝ)+1)*(B*A)) _ (le_of_eq (by ring))
  refine add_le_add (mul_le_mul_of_nonneg_right hl ha) ?_
  apply le_trans (sum_le_card_nsmul _ _ (B*A) ?_) (by simp)
  intro τ hτ
  rw [← sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (ht τ (Nat.le_of_lt_succ (mem_range.mp hτ)))
    (by unfold q;positivity))
  unfold q
  exact le_of_eq (by field_simp)

namespace Atlas
variable {u v : F[X]} {t : Fin k → F} {η : ℕ} (p : Atlas h D s t d)
open Block

def meanCost (K q : ℝ) (n l r g i j m η : ℕ) :=
  ((n:ℝ)+2)*(q^(i+j+(m-η))*price₀ K q r g (max n l))

lemma mean_abs (μ ν : F[X]) (hd : D.Monic) (hs : shapeAt L s t) (hg : G.Monic)
    (ha : (p.block μ ν).Layout i j z n)
    (hm : m+(horizontal h).natDegree = d+1) (hv : vertical h*v ∈ V F (d+1))
    (hi : η ≤ i) (he : η ≤ m) (hl : η ≤ l) (hn : η ≤ n) (hv' : v ≠ 0)
    (hk : ∀ u ∈ nz F m, (monicDivisors (-D^2*u.val*v)).card ≤ K) :
    (∑ u ∈ nz F m, |(p.form u.val v μ ν).central G i j z l n|) ≤
      meanCost K (Fintype.card F) n l D.natDegree G.natDegree i j m η *
        fee D h.adj.N.S (p.dy v ν) := by
  have hfee := fee_pos D h.adj.N.S (p.dy v ν)
  rw [meanCost,mul_assoc,mul_assoc]
  refine mean_center (nz F m) (fun u => p.form u.val v μ ν)
    (by unfold price₀;positivity) (by positivity) ?_ (p.cap_low μ ν hd hs ha hm hv hi he hn) ?_
  · intro u hu
    exact p.second_bound hd hs.1 hg (p.nz_det hd (mem_filter.mp hu).2 hv')
      (by rw [p.det];exact hk u hu) _ _
  intro τ hτ
  rw [← pow_add]
  exact p.cap_top μ ν hd hs ha hm hv hi he hl hn hτ

end Atlas
end Central
end DswBreach.Switch
end
end

/- MeanSquare -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

variable {u v : F[X]} {t : Fin k → F} {τ e η : ℕ}
open Block

namespace Atlas
variable (p : Atlas h D s t d)

def meanTax (K q : ℝ) (n l rd g i j m r η : ℕ) :=
  flatCharge q K n i j * meanCost K q n l rd g i j m η * (K*q^(r+rd))*q^rd

lemma mean_sq (μ ν : F[X]) (hd : D.Monic) (hs : shapeAt L s t) (hg : G.Monic)
    (ha : (p.block μ ν).Layout i j z n)
    (hm : m+(horizontal h).natDegree = d+1) (hv : vertical h*v ∈ V F (d+1))
    (hi : η ≤ i) (he : η ≤ m) (hl : η ≤ l) (hn : η ≤ n) (hv' : v ≠ 0)
    (hk : ∀ u ∈ nz F m, (monicDivisors (-D^2*u.val*v)).card ≤ K)
    (hk' : lossAt F N K) (hS : (-D^2*h.adj.N.S).natDegree ≤ N)
    (hN : G.natDegree+max n l ≤ N) :
    (∑ u ∈ nz F m, ((p.form u.val v μ ν).central G i j z l n)^2) ≤
      flatCharge (Fintype.card F) K n i j *
        (meanCost K (Fintype.card F) n l D.natDegree G.natDegree i j m η *
          fee D h.adj.N.S (p.dy v ν)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.mean_abs μ ν hd hs hg ha hm hv hi he hl hn hv' hk)
    (by unfold flatCharge;positivity))
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  have h1 := ((p.block μ ν).params u.val v).s_ne hd hs.1
  exact mixed (flat_bound _ hk' hg h1 hS hN i j z) le_rfl

theorem mean_square (hd : D.Monic) (hs : shapeAt L s t) (hg : G.Monic)
    (ha : ∀ μ ν, (p.block μ ν).Layout i j z n)
    (hm : m+(horizontal h).natDegree = d+1) (hr : r+(vertical h).natDegree = d+1)
    (hi : η ≤ i) (he : η ≤ m) (hl : η ≤ l) (hn : η ≤ n)
    (hk : ∀ u ∈ nz F m, ∀ v ∈ nz F r, (monicDivisors (-D^2*u.val*v.val)).card ≤ K)
    (hk' : lossAt F N K) (hS : (-D^2*h.adj.N.S).natDegree ≤ N)
    (hS' : (h.adj.N.S*D).natDegree ≤ N)
    (hN : G.natDegree+max n l ≤ N) :
    (∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u ∈ nz F m, ∑ v ∈ nz F r,
      ((p.form u.val v.val μ.val ν.val).central G i j z l n)^2) ≤
      meanTax K (Fintype.card F) n l D.natDegree G.natDegree i j m r η := by
  have hm' (v : V F r) : vertical h*v.val ∈ V F (d+1) := by
    rw [← hr]
    exact (mul_lt_iff (vertical_monic h).ne_zero _ _).mpr v.property
  simp_rw [sum_comm (s := nz F m) (t := nz F r)]
  apply le_trans (sum_le_sum fun μ _ => sum_le_sum fun ν _ => sum_le_sum fun v hv =>
    p.mean_sq μ.val ν.val hd hs hg (ha ..) hm (hm' v) hi he hl hn (mem_filter.mp hv).2
      (fun u hu => hk u hu v hv) hk' hS hN)
  rw [sum_const,card_univ,card_V,nsmul_eq_mul,Nat.cast_pow,meanTax,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sum_comm]
  simp only [← mul_sum,← mul_assoc]
  conv_rhs => rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left (fee_sum hk' hd (Parameters.nonzero_s h hs.1) hS' p.dy_slope r)
  unfold flatCharge meanCost price₀
  positivity

end Atlas
end Central
end DswBreach.Switch
end
end

/- SharpMoment -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

namespace Atlas
variable {t : Fin k → F} (p : Atlas h D s t d) {u v : F[X]} {η : ℕ}

open Block Spectrum
variable {ζ δ c τ : ℕ} {ψ : AddChar F ℂ}

variable {η' : ℕ} {p}

structure Window (p : Atlas h D s t d) (G : F[X]) (N K m r n l : ℕ) extends
    p.Range G N K m r n where
  quad : (-D^2*h.adj.N.S).natDegree ≤ N
  full : G.natDegree+max n l ≤ N

def sharpCost (q K s : ℝ) (i j n l η η' c rd g m r H : ℕ) :=
  2*(q^(H+H))^2 *
    (s * highCost q K i n c + min (centerTax q K i j n l η rd g m r)
      (meanTax K q n l rd g i j m r η'))

lemma pool_bound (o : p.Size G z δ H ζ l i j m r n)
    (hd : D.Monic) (hs : shapeAt L s t) (hg : G.Monic)
    (hψ : ψ ≠ 1) (hk : p.Window G N K m r n l)
    (hb : enough i j k L.S.natDegree n m r G.natDegree D.natDegree c) :
    (∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u ∈ nz F m, ∑ v ∈ nz F r,
      ((p.form u.val v.val μ.val ν.val).high G i j ζ n)^2) ≤
      share G h.adj.N.S * highCost (Fintype.card F) K i n c := by
  apply le_trans _ (p.shade_high (o.block_eq 0 0) hd hs hg hψ hk.loss hk.coeff hk.cap o.um o.vm o.ample hb)
  refine sum_le_sum fun μ _ => sum_le_sum fun ν _ => ?_
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ (nz F m))
    (f := fun u => ∑ v ∈ nz F r, ((p.form u.val v.val μ.val ν.val).high G i j ζ n)^2)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ (nz F r))
    (fun _ _ _ => sq_nonneg _)

theorem sharp_moment (o : p.Size G z δ H ζ l i j m r n)
    (hd : D.Monic) (hs : shapeAt L s t) (hg : G.Monic)
    (hψ : ψ ≠ 1) (hk : p.Window G N K m r n l)
    (hi : η ≤ i) (hj : η ≤ j) (hl : η ≤ l) (hn : η ≤ n-(k-L.S.natDegree)-2)
    (hi' : η' ≤ i) (he' : η' ≤ m) (hl' : η' ≤ l) (hn' : η' ≤ n)
    (hb : enough i j k L.S.natDegree n m r G.natDegree D.natDegree c) :
    (∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u ∈ nz F m, ∑ v ∈ nz F r,
      (p.gap G z δ H u.val v.val μ.val ν.val)^2) ≤
      sharpCost (Fintype.card F) K (share G h.adj.N.S) i j n l η η' c
        D.natDegree G.natDegree m r H := by
  simp_rw [exact_gap o hd hs hg]
  apply le_trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => mix_square ..)
  simp only [← mul_sum,sum_add_distrib,sharpCost]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (pool_bound o hd hs hg hψ hk hb)
    (le_min (p.sum_central hd hs.1 hg o.block_eq hi hj hl hn hk.loss hk.source hk.det)
      (p.mean_square hd hs hg o.block_eq o.um o.vm hi' he' hl' hn' hk.det hk.loss hk.quad
        hk.source hk.full))

end Atlas
end Central
end DswBreach.Switch
end
end
