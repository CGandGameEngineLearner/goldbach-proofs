import Mathlib
import Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve
import Conjectures.TriangleLogSaving.Gu01

-- Adapted from our GU06 proof for six shifts and a uniform logarithmic cutoff.
-- Adapted our private GP06 draft. Discrepancy argument from Gu01 by kamyururi.
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
open Finset
open scoped Classical
namespace ShiftR
private theorem crtCount (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (D : ℕ → Finset ℤ)
    (hi : ∀ p ∈ P, Set.InjOn (fun a : ℤ => -(a : ZMod p)) (↑(D p) : Set ℤ))
    (m : ℕ) :
    |(((range m).filter (fun i : ℕ => ∀ p ∈ P, ∃ a ∈ D p, (p:ℤ) ∣ (i:ℤ)+a)).card : ℝ) -
      m * ∏ p ∈ P, ((D p).card:ℝ) / (p:ℝ)| ≤ ∏ p ∈ P, (p:ℝ) := by
  let q := ∏ p : P, p.val
  have : NeZero q := ⟨(prod_pos fun p _ => (hp p.val p.property).pos).ne'⟩
  let e : ZMod q ≃+* (∀ p : P, ZMod p.val) :=
    ZMod.prodEquivPi (fun p : P => p.val) fun i j hij =>
      (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
        (fun h => hij (Subtype.ext h))
  let s := fun p : P => (D p.val).image fun a : ℤ => -(a : ZMod p.val)
  let F := fun x : ZMod q => e x ∈ Fintype.piFinset s
  have c : (univ.filter F).card = ∏ p ∈ P, (D p).card := by
    calc
      _ = (Fintype.piFinset s).card := card_equiv e.toEquiv (fun x => by
        simp only [mem_filter, mem_univ, true_and]; rfl)
      _ = ∏ p : P, (D p.val).card := by
        rw [Fintype.card_piFinset]
        exact prod_congr rfl fun p _ => card_image_of_injOn (hi _ p.property)
      _ = _ := prod_attach P (fun p => (D p).card)
  have eq : ((range m).filter (fun i : ℕ => ∀ p ∈ P, ∃ a ∈ D p, (p:ℤ) ∣ (i:ℤ)+a)) =
      ((Ico 0 m).filter fun i : ℕ => F (i : ZMod q)):= by
    rw [Nat.Ico_zero_eq_range]
    refine filter_congr fun i _ => ?_
    simp only [F, map_natCast, Fintype.mem_piFinset, Pi.natCast_apply, s, mem_image,
      Subtype.forall, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_natCast,
      neg_eq_iff_add_eq_zero, add_comm]
  have b : (univ.filter F).card ≤ q := by
    simpa only [card_univ, ZMod.card] using card_filter_le univ F
  have hq : q = ∏ p ∈ P, p := prod_attach P id
  rw [eq, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← hq, ← c]
  refine le_trans ?_ (Nat.cast_le.mpr b)
  simpa only [zero_add, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using
    zmod_predicate_Ico_discrepancy q F 0 m

end ShiftR

open Finset Real Filter
open scoped Classical
noncomputable section
namespace ShiftR

def friendly (D : Finset ℤ) := ∀ p : ℕ, p.Prime → (D.image fun a : ℤ => (a : ZMod p)).card < p
def fieldH (n : ℕ) (l : ℝ) (D : Finset ℤ) := (Finset.Icc (n/8+1) (n/5)).filter fun (x : ℕ) =>
  ∀ a ∈ D, l < Real.log (((x:ℤ)+a).natAbs.minFac)

private def residues (D : Finset ℤ) (p : ℕ) := D.image fun (a : ℤ) => (a : ZMod p)

private def marks (n : ℕ) (D : Finset ℤ) (p : ℕ) :=
  (residues D p).image fun a => ((a.val:ℤ) + (n/8+1:ℕ))

private theorem mark_inj (n : ℕ) (D : Finset ℤ) (p : ℕ) [NeZero p] :
    Set.InjOn (fun a : ℤ => -(a : ZMod p)) (↑(marks n D p) : Set ℤ) := by
  rintro a ha b hb hab
  obtain ⟨x, -, rfl⟩ := mem_image.mp ha
  obtain ⟨y, -, rfl⟩ := mem_image.mp hb
  simp only [neg_inj, Int.cast_add, add_left_inj, Int.cast_natCast, ZMod.natCast_zmod_val] at hab
  rw [hab]

private theorem masks (n : ℕ) (D : Finset ℤ) (hD : friendly D) (r : ℕ) (hr : D.card ≤ r) :
    ∃ G : ℕ → Finset ℤ, (∀ p : ℕ, p.Prime →
      Set.InjOn (fun a : ℤ => -(a : ZMod p)) (↑(G p) : Set ℤ) ∧ (G p).card ≤ r ∧ (G p).card < p) ∧
      ∀ i : ℕ, ∀ a ∈ D, ∀ p : ℕ, p.Prime → (p:ℤ) ∣ ((i+(n/8+1):ℕ):ℤ) + a →
        ∃ b ∈ G p, (p:ℤ) ∣ (i:ℤ)+b := by
  refine ⟨marks n D, fun p hp => have : NeZero p := ⟨hp.ne_zero⟩; ⟨mark_inj _ _ _, card_image_le.trans (card_image_le.trans hr),
    lt_of_le_of_lt card_image_le (hD p hp)⟩, ?_⟩
  intro i a ha p hp h
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨_, mem_image_of_mem _ (show (a : ZMod p) ∈ residues D p from mem_image_of_mem _ ha), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination h

private theorem deliver (n y : ℕ) (_hn : 1024 ≤ n) (l : ℝ) (hy : Real.exp l < y+1)
    (D : Finset ℤ) (hd : ∀ x : ℕ, n < 8*x → 5*x ≤ n → ∀ a ∈ D, ((x:ℤ)+a).natAbs ≠ 1)
    (G : ℕ → Finset ℤ)
    (hm : ∀ i : ℕ, ∀ a ∈ D, ∀ p : ℕ, p.Prime → (p:ℤ) ∣ ((i+(n/8+1):ℕ):ℤ) + a →
        ∃ b ∈ G p, (p:ℤ) ∣ (i:ℤ)+b) :
    ((range (n/64)).filter (fun i : ℕ => ∀ p ∈ y.primesLE, ¬ (∃ b ∈ G p, (p:ℤ) ∣ (i:ℤ)+b))).card ≤
    (fieldH n l D).card := by
  refine card_le_card_of_injOn (fun i => i+(n/8+1)) ?_ ?_
  · intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    have hx : n < 8*(i+(n/8+1)) := by omega
    have hx' : 5*(i+(n/8+1)) ≤ n := by omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
    intro a ha
    let v := (((i+(n/8+1):ℕ):ℤ)+a).natAbs
    have hp : Nat.Prime v.minFac := Nat.minFac_prime (hd _ hx hx' a ha)
    have h : y < v.minFac := by
      by_contra! h
      apply hi' v.minFac (Nat.mem_primesLE.mpr ⟨h,hp⟩)
      exact hm i a ha _ hp (by rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]; exact Nat.minFac_dvd v)
    change l < Real.log (v.minFac:ℝ)
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos : (0:ℝ) < v.minFac)).mpr
      (hy.trans_le (by exact_mod_cast h))
  · intro i _ j _ h
    exact Nat.add_right_cancel h

end ShiftR
end

-- The telescoping correction and squarefree moment estimates below are adapted
-- from kamyururi's Gu01. The related Two.rankin sieve is by zcxiaobao.
namespace ShiftR
open Finset
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
noncomputable section
private def costCorr (p : ℕ) : ℝ := (p:ℝ)^2 / ((p:ℝ)^2-1)

private lemma costCorr_one (p : ℕ) (h : 2 ≤ p) : 1 ≤ costCorr p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  unfold costCorr
  rw [one_le_div (by nlinarith)]
  linarith

private lemma costTel (y : ℕ) (hy : 1 ≤ y) :
    (∏ p ∈ Icc 2 y, costCorr p) = 2*(y:ℝ)/((y:ℝ)+1) := by
  induction y,hy using Nat.le_induction with
  | base => norm_num [show Icc 2 1 = ∅ by decide]
  | succ y hy ih =>
    rw [prod_Icc_succ_top (by omega), ih, costCorr, Nat.cast_succ]
    have h : (1:ℝ) ≤ y := by exact_mod_cast hy
    have h₁ : 0 < (y:ℝ)+1 := by linarith
    have h₂ : 0 < (y:ℝ)+1+1 := by linarith
    have h₃ : 0 < ((y:ℝ)+1)^2 - 1 := by nlinarith
    field_simp
    ring

private lemma costCorr_le (y : ℕ) (hy : 2 ≤ y) : (∏ p ∈ y.primesLE, costCorr p) ≤ 2 := by
  have sub : y.primesLE ⊆ Icc 2 y := by
    intro p hp
    obtain ⟨h,pP⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨pP.two_le,h⟩
  calc
    _ ≤ ∏ p ∈ Icc 2 y, costCorr p := prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (costCorr_one p (mem_Icc.mp (sub hp)).1))
      (fun p hp _ => costCorr_one p (mem_Icc.mp hp).1)
    _ ≤ 2 := by
      rw [costTel y (by omega), div_le_iff₀ (by positivity)]
      linarith

private lemma costSquarefree (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)) ≤ 2*(1+4*Real.log y) := by
  let Q := y.primesLE.powerset
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  let W := fun t : Finset ℕ => ((idx t):ℝ)⁻¹
  let M := ∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)
  have prime (t : Finset ℕ) (ht : t ∈ Q) (p : ℕ) (hp : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_powerset.mp ht hp)
  have idxpos (t : Finset ℕ) (ht : t ∈ Q) : 0 < idx t :=
    prod_pos fun p hp => (prime t ht p hp).pos
  have Wpos (t : Finset ℕ) : 0 ≤ W t := by unfold W; positivity
  have Wprod (t : Finset ℕ) : W t = ∏ p ∈ t, (p:ℝ)⁻¹ := by
    unfold W idx
    rw [Nat.cast_prod, prod_inv_distrib]
  have total : (∑ t ∈ Q, W t) = M :=
    (sum_congr rfl fun t _ => Wprod t).trans (prod_one_add _).symm
  have Mpos : 0 ≤ M := total ▸ sum_nonneg (fun t _ => Wpos t)
  have avg : (∑ p ∈ y.primesLE, (p:ℝ)⁻¹ / (1+(p:ℝ)⁻¹) * Real.log p) ≤ 2*Real.log y := by
    apply le_trans _ (CentralSelberg.weighted_harmonic y (by omega))
    apply sum_le_sum
    intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    rw [div_eq_mul_inv (Real.log p), mul_comm (Real.log p)]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))) (Real.log_nonneg h)
  have moment : (∑ t ∈ Q, W t * Real.log (idx t)) ≤ M * (2*Real.log y) := by
    calc
      _ = ∑ t ∈ Q, (∏ p ∈ t, (p:ℝ)⁻¹)*(∑ p ∈ t, Real.log p) := by
        refine sum_congr rfl fun t ht => ?_
        rw [Wprod, show Real.log (idx t) = ∑ p ∈ t, Real.log p by
          unfold idx
          rw [Nat.cast_prod,Real.log_prod]
          intro p hp
          exact_mod_cast (prime t ht p hp).ne_zero]
      _ = M * (∑ p ∈ y.primesLE, (p:ℝ)⁻¹/(1+(p:ℝ)⁻¹) * Real.log p) :=
        CentralSelberg.powerset_moment y.primesLE (fun p => (p:ℝ)⁻¹)
          (fun p => Real.log (p:ℝ)) (by intros; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left avg Mpos
  let T := Q.filter fun t => idx t ≤ y^4
  have hhead : (∑ t ∈ T, W t) ≤ 1+4*Real.log y := by
    have inj : Set.InjOn idx T := by
      intro t ht u hu e
      have ft : (idx t).primeFactors = t := Nat.primeFactors_prod (prime t (mem_filter.mp ht).1)
      have fu : (idx u).primeFactors = u := Nat.primeFactors_prod (prime u (mem_filter.mp hu).1)
      exact ft.symm.trans ((congrArg Nat.primeFactors e).trans fu)
    have sub : T.image idx ⊆ Icc 1 (y^4) := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      obtain ⟨hQ,hz⟩ := mem_filter.mp ht
      exact mem_Icc.mpr ⟨idxpos t hQ,hz⟩
    calc
      _ = ∑ a ∈ T.image idx, (a:ℝ)⁻¹ := (sum_image inj).symm
      _ ≤ ∑ a ∈ Icc 1 (y^4), (a:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      _ = (harmonic (y^4) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
      _ ≤ 1+4*Real.log y := by
        apply (harmonic_le_one_add_log (y^4)).trans_eq
        rw [show ((y^4:ℕ):ℝ) = (y:ℝ)^4 by norm_cast,Real.log_pow,Nat.cast_ofNat]
  have tail (t : Finset ℕ) (ht : t ∈ Q) :
      (if idx t ≤ y^4 then 0 else W t) * (4*Real.log y) ≤ W t * Real.log (idx t) := by
    split
    · rw [zero_mul]
      exact mul_nonneg (Wpos _) (Real.log_nonneg (by exact_mod_cast idxpos t ht))
    · rename_i hb
      apply mul_le_mul_of_nonneg_left _ (Wpos _)
      have h := Real.log_le_log (by positivity : (0:ℝ) < ((y^4:ℕ):ℝ))
        (by exact_mod_cast (le_of_not_ge hb : y^4 ≤ idx t) : ((y^4:ℕ):ℝ) ≤ idx t)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
  have diff : (∑ t ∈ Q, if idx t ≤ y^4 then 0 else W t) = M - ∑ t ∈ T, W t := by
    unfold T
    rw [← total,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp
  have hh := (sum_le_sum tail).trans moment
  rw [← sum_mul,diff] at hh
  have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  have keep : M ≤ 2 * ∑ t ∈ T, W t := by
    apply le_of_mul_le_mul_right _ ly
    linarith only [hh]
  exact keep.trans (mul_le_mul_of_nonneg_left hhead (by norm_num))

private lemma localBounds (p r : ℕ) (hp : 2 ≤ p) (hr : r ≤ 6) (u : ℝ)
    (hu : 0 ≤ u ∧ u*p ≤ r ∧ u*p ≤ (p:ℝ)-1) :
    0 ≤ 1-u ∧ 1 ≤ ((1+(p:ℝ)⁻¹)^r * costCorr p^252)*(1-u) ∧
      1+2*u ≤ (1+(p:ℝ)⁻¹)^(2*r) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  have hr' : (r:ℝ) ≤ 6 := by exact_mod_cast hr
  have bound : 1/7 ≤ 1-u := by
    by_contra! hb
    nlinarith [hu.2.1, hu.2.2, mul_pos (show 0 < 7*u-6 by linarith)
      (show 0 < (p:ℝ) by positivity)]
  have ur : u ≤ r*(p:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    exact hu.2.1
  have rt : (r:ℝ)*(p:ℝ)⁻¹ ≤ 6*(p:ℝ)⁻¹ := by gcongr
  have hp0 : -2 ≤ (p:ℝ)⁻¹ := by linarith [inv_pos.mpr hpos]
  refine ⟨by linarith, ?_, ?_⟩
  · have hc : 1+252*((p:ℝ)⁻¹)^2 ≤ costCorr p^252 := by
      have c : 1 + ((p:ℝ)⁻¹)^2 ≤ costCorr p := by
        unfold costCorr
        rw [le_div_iff₀ (by nlinarith)]
        field_simp
        nlinarith
      have b := one_add_mul_le_pow (show -2 ≤ ((p:ℝ)⁻¹)^2 by nlinarith) 252
      norm_num only [Nat.cast_ofNat] at b
      exact b.trans (pow_le_pow_left₀ (by positivity) c _)
    have e : u*u ≤ 36*((p:ℝ)⁻¹)^2 := by
      nlinarith only [pow_le_pow_left₀ hu.1 (ur.trans rt) 2]
    have a := ur.trans (by linarith [one_add_mul_le_pow hp0 r] :
      (r:ℝ)*(p:ℝ)⁻¹ ≤ (1+(p:ℝ)⁻¹)^r-1)
    calc
      1 ≤ (1+u+252*((p:ℝ)⁻¹)^2)*(1-u) := by
        nlinarith only [e, mul_nonneg (sq_nonneg ((p:ℝ)⁻¹)) (sub_nonneg.mpr bound)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith only [a,hc,mul_nonneg hu.1 (sq_nonneg ((p:ℝ)⁻¹)),
          mul_le_mul (show 1+u ≤ (1+(p:ℝ)⁻¹)^r by linarith) hc (by positivity) (by positivity)]
  · apply le_trans _ (one_add_mul_le_pow hp0 (2*r))
    push_cast
    linarith

private theorem mertens : ∃ C : ℝ, 1 ≤ C ∧ ∀ y : ℕ, 2 ≤ y → ∀ r : ℕ, 1 ≤ r → r ≤ 6 →
    ∀ μ : ℕ → ℝ, (∀ p ∈ y.primesLE, 0 ≤ μ p ∧ μ p*p ≤ r ∧ μ p*p ≤ (p:ℝ)-1) →
    1 ≤ C*(Real.log y)^r*(∏ p ∈ y.primesLE, (1-μ p)) ∧
    (∏ p ∈ y.primesLE, (1+2*μ p)) ≤ C*(Real.log y)^(2*r) := by
  refine ⟨12^12 * 2^252, by norm_num, ?_⟩
  intro y hy r _ hr μ hm
  have hl : 1/2 ≤ Real.log y := by
    have e := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ y by exact_mod_cast hy)
    linarith [Real.log_two_gt_d9]
  have hlog : 0 ≤ Real.log y := by linarith
  have base (n : ℕ) (hn : n ≤ 12) :
      (∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹))^n ≤ 12^12 * (Real.log y)^n := by
    calc
      _ ≤ (12 * Real.log y)^n := pow_le_pow_left₀
        (prod_nonneg fun _ _ => by positivity) ((costSquarefree y hy).trans (by linarith)) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
  have loc (p : ℕ) (hp : p ∈ y.primesLE) :=
    localBounds p r (Nat.prime_of_mem_primesLE hp).two_le hr (μ p) (hm p hp)
  constructor
  · have step := one_le_prod₀ (s := y.primesLE) (fun p hp => (loc p hp).2.1)
    rw [prod_mul_distrib, prod_mul_distrib, prod_pow, prod_pow] at step
    refine step.trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun p hp => (loc p hp).1))
    rw [mul_right_comm (12^12 : ℝ)]
    exact mul_le_mul (base r (by omega))
      (pow_le_pow_left₀ (prod_nonneg fun p hp => zero_le_one.trans
        (costCorr_one p (Nat.prime_of_mem_primesLE hp).two_le)) (costCorr_le y hy) _)
      (by positivity) (by positivity)
  · calc
      _ ≤ ∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)^(2*r) := prod_le_prod₀
        (fun p hp => by have := (hm p hp).1; positivity) (fun p hp => (loc p hp).2.2)
      _ ≤ 12^12 * (Real.log y)^(2*r) := by rw [prod_pow]; exact base _ (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end
end ShiftR

open Finset
namespace ShiftR

private noncomputable def coeffT (k n : ℕ) : ℝ :=
  if n < k then (-1)^n else if n = k then -1 else 0

private lemma cm (k n : ℕ) : |coeffT k n| ≤ 1 := by
  unfold coeffT
  split_ifs <;> simp [abs_pow]

private lemma paired (k n : ℕ) : coeffT k n + coeffT k (n+1) ≤ 0 := by
  by_cases h : n+1 < k
  · simp [coeffT, h, show n < k by omega, pow_succ]
  have h1 := (abs_le.mp (cm k n)).2
  by_cases e : n+1 = k
  · rw [show coeffT k (n+1) = -1 by simp [coeffT, e]]
    linarith
  have hn : ¬ n < k := by omega
  simp only [coeffT, ite_eq_right hn, ite_eq_right h, ite_eq_right e, add_zero]
  split <;> norm_num

private lemma points (P : Finset ℕ) (m k : ℕ) (hk : 1 ≤ k)
    (b : ℕ → ℕ → Prop) [∀ i p, Decidable (b i p)] :
    (∑ s ∈ P.powerset, coeffT k s.card *
      (((range m).filter fun i => ∀ p ∈ s, b i p).card : ℝ)) ≤
      (((range m).filter fun i => ∀ p ∈ P, ¬ b i p).card : ℝ) := by
  simp only [← sum_boole, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  have eq : P.powerset.filter (fun s => ∀ p ∈ s, b i p) = (P.filter (b i)).powerset := by
    ext s
    simp only [mem_filter, mem_powerset, subset_iff]
    grind
  rw [eq]
  split
  · rename_i h
    rw [filter_eq_empty_iff.mpr h]
    simp [coeffT, show 0 < k by omega]
  · rename_i h
    push Not at h
    obtain ⟨p,hp,hb⟩ := h
    have he := mem_filter.mpr ⟨hp,hb⟩
    generalize ht : P.filter (b i) = t
    have hpt : p ∈ t := ht ▸ he
    rw [← insert_erase hpt, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
    refine sum_nonpos fun s hs => ?_
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hs) (notMem_erase _ _))]
    exact paired _ _

private lemma bill (y k : ℕ) (hy : 2 ≤ y) :
    (∑ s ∈ y.primesLE.powerset.filter (fun s => s.card ≤ k), ∏ p ∈ s, (p:ℝ))
      ≤ (y:ℝ)^(2*k) := by
  let S := y.primesLE.powerset.filter (fun s => s.card ≤ k)
  have aux (s : Finset ℕ) (hs : s ∈ S) : (∏ p ∈ s, p) ∈ Icc 1 (y^k) := by
    obtain ⟨a,c⟩ := mem_filter.mp hs
    have h := mem_powerset.mp a
    refine mem_Icc.mpr ⟨prod_pos (fun p hp => (Nat.prime_of_mem_primesLE (h hp)).pos), ?_⟩
    calc
      _ ≤ ∏ _p ∈ s, y := prod_le_prod (fun p hp => Nat.le_of_mem_primesLE (h hp))
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by omega) c
  have inj (s : Finset ℕ) (hs : s ∈ S) : (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primesLE
      (mem_powerset.mp (mem_filter.mp hs).1 hp)
  have hc : S.card ≤ y^k := by
    suffices S.card ≤ (Icc 1 (y^k)).card by simpa using this
    exact card_le_card_of_injOn (fun s => ∏ p ∈ s, p) aux
      (fun s hs t ht e => (inj s hs).symm.trans ((congrArg Nat.primeFactors e).trans (inj t ht)))
  calc
    _ ≤ ∑ _s ∈ S, (y:ℝ)^k := sum_le_sum fun s hs => by
      rw [← Nat.cast_prod]
      exact_mod_cast (mem_Icc.mp (aux s hs)).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private lemma tailT (k n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (-1:ℝ)^n * x ≤ coeffT k n * x + 2 * (2^n*x) / 2^k := by
  by_cases h : n < k
  · rw [show coeffT k n = (-1)^n by simp [coeffT,h]]
    exact le_add_of_nonneg_right (by positivity)
  have hn : (-1:ℝ)^n ≤ 1 := le_trans (le_abs_self _) (by simp [abs_pow])
  have ha := (abs_le.mp (cm k n)).1
  have he : x ≤ 2^n*x / 2^k := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_of_not_gt h)) hx
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_right hn hx, mul_le_mul_of_nonneg_right ha hx]

private lemma mainT (P : Finset ℕ) (k : ℕ) (μ : ℕ → ℝ) (hm : ∀ p ∈ P, 0 ≤ μ p) :
    (∏ p ∈ P, (1-μ p)) ≤ (∑ s ∈ P.powerset, coeffT k s.card * ∏ p ∈ s, μ p) +
      2 * (∏ p ∈ P, (1+2*μ p)) / 2^k := by
  simp only [sub_eq_add_neg, prod_one_add, prod_neg, prod_mul_distrib, prod_const]
  rw [mul_sum, sum_div, ← sum_add_distrib]
  exact sum_le_sum fun s hs => tailT _ _ _ (prod_nonneg fun p hp => hm p (mem_powerset.mp hs hp))

private theorem truncated (y k m : ℕ) (hy : 2 ≤ y) (hk : 1 ≤ k)
    (μ : ℕ → ℝ) (hm : ∀ p ∈ y.primesLE, 0 ≤ μ p)
    (bad : ℕ → ℕ → Prop) [∀ i p, Decidable (bad i p)]
    (hc : ∀ s : Finset ℕ, s ⊆ y.primesLE →
      |(((range m).filter (fun i => ∀ p ∈ s, bad i p)).card : ℝ) -
         m * ∏ p ∈ s, μ p| ≤ ∏ p ∈ s, (p:ℝ)) :
    (m:ℝ) * (∏ p ∈ y.primesLE, (1-μ p)) ≤
      (((range m).filter (fun i => ∀ p ∈ y.primesLE, ¬bad i p)).card : ℝ) +
      2*m*(∏ p ∈ y.primesLE, (1+2*μ p))/2^k + 2*(y:ℝ)^(2*k) := by
  let A (s : Finset ℕ) := (((range m).filter (fun i => ∀ p ∈ s, bad i p)).card : ℝ)
  have upper : (m:ℝ) * (∑ s ∈ y.primesLE.powerset, coeffT k s.card * ∏ p ∈ s, μ p) ≤
      (∑ s ∈ y.primesLE.powerset, coeffT k s.card * A s) + (y:ℝ)^(2*k) := by
    refine le_trans ?_ (add_le_add_right (bill y k hy) _)
    rw [mul_sum, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    split
    · have he : |A s - m * ∏ p ∈ s, μ p| ≤ ∏ p ∈ s, (p:ℝ) := hc s (mem_powerset.mp hs)
      have h := mul_le_mul_of_nonneg_right (cm k s.card) (abs_nonneg (A s - m * ∏ p ∈ s, μ p))
      rw [← abs_mul, one_mul] at h
      linarith [(abs_le.mp (h.trans he)).1]
    · rename_i hn
      simp [coeffT, Nat.not_lt.mpr (le_of_not_ge hn), ne_of_gt (lt_of_not_ge hn)]
  have h := mul_le_mul_of_nonneg_left (mainT y.primesLE k μ hm) (Nat.cast_nonneg (α := ℝ) m)
  rw [mul_add, ← mul_div_assoc, ← mul_assoc, mul_comm (m:ℝ) 2] at h
  have hp : (∑ s ∈ y.primesLE.powerset, coeffT k s.card * A s) ≤
      (((range m).filter (fun i => ∀ p ∈ y.primesLE, ¬bad i p)).card : ℝ) :=
    points _ _ _ hk bad
  linarith [show 0 ≤ (y:ℝ)^(2*k) by positivity]

end ShiftR

open Filter Real
namespace ShiftR

private lemma absorbExp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (d : ℕ) :
    ∀ᶠ t : ℝ in atTop, a * t^d ≤ exp (b*t) := by
  filter_upwards [(isLittleO_pow_exp_pos_mul_atTop d hb).bound (inv_pos.mpr ha),
    eventually_ge_atTop (0:ℝ)] with t h ht
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht d), abs_of_pos (exp_pos _)] at h
  exact (le_inv_mul_iff₀ ha).mp h

private theorem scales (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, 2 ≤ l → l^3 ≤ Real.log n →
    ∃ y k : ℕ, 2 ≤ y ∧ 1 ≤ k ∧ Real.exp (l) < (y:ℝ)+1 ∧ Real.log y ≤ l ∧
      8*C^2*l^18 ≤ (2:ℝ)^k ∧ 2048*C*l^6*(y:ℝ)^(2*k) ≤ n := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have he : ∀ᶠ t : ℝ in atTop, 2 ≤ t ∧ 8*C^2*t^36 ≤ exp (log 2*t) ∧
      2048*C*t^12 ≤ exp (1*t) :=
    (eventually_ge_atTop _).and ((absorbExp _ _ (by positivity) hl _).and
      (absorbExp _ _ (by positivity) one_pos _))
  obtain ⟨T,hT⟩ := eventually_atTop.1 he
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (T^6)), eventually_ge_atTop 1] with n hn hn1
  intro l hl2 hl3
  let t := (log n) ^ ((6:ℝ)⁻¹)
  have ln : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn1)
  have htn : t^6 = log n := by
    unfold t
    rw [← Real.rpow_mul_natCast ln]
    norm_num
  have ht0 : 0 ≤ t := by unfold t; positivity
  have hlt : l ≤ t^2 := le_of_pow_le_pow_left₀ (n := 3) (by decide) (sq_nonneg _)
    (by rw [← pow_mul, show 2*3 = 6 by decide, htn]; exact hl3)
  have htT : T ≤ t := le_of_pow_le_pow_left₀ (n := 6) (by decide) (by linarith)
    (htn.symm ▸ (show T^6 ≤ log n from hn))
  obtain ⟨ht2,ha,hb⟩ := hT t htT
  have ht : 1 ≤ t := by linarith
  have hl0 : 0 ≤ l := by linarith
  have h18 : l^18 ≤ t^36 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ hl0 hlt 18
  have h6 : l^6 ≤ t^12 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ hl0 hlt 6
  let y := ⌊exp (l)⌋₊
  let k := ⌈t⌉₊
  have hy : 2 ≤ y := by
    apply Nat.le_floor
    have h := Real.add_one_le_exp (l)
    norm_num
    linarith
  have hy' : (y:ℝ) ≤ exp (l) := Nat.floor_le (exp_pos _).le
  have hk : t ≤ (k:ℝ) := Nat.le_ceil _
  refine ⟨y,k,hy,?_,Nat.lt_floor_add_one _,?_,?_,?_⟩
  · exact_mod_cast ht.trans hk
  · exact (Real.log_le_iff_le_exp (by positivity)).mpr hy'
  · refine le_trans (mul_le_mul_of_nonneg_left h18 (by positivity)) (ha.trans ?_)
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num), Real.log_exp, ← Real.exp_nat_mul,
      mul_comm (k:ℝ)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hl.le)
  · rw [one_mul] at hb
    have hb' := (mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2048*C by positivity)).trans hb
    have hk' : (k:ℝ) ≤ 2*t := by
      have h : (k:ℝ) < t+1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    calc
      _ ≤ exp t * exp (l)^(2*k) := by gcongr
      _ = exp (t + (2*k:ℕ) * l) := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ exp (t^6) := by
        apply Real.exp_le_exp.mpr
        push_cast
        calc
          _ ≤ t^3 + 2*(2*t)*t^2 := by
            have h : t ≤ t^3 := le_self_pow₀ ht (by decide)
            gcongr
          _ = t^3 * 5 := by ring
          _ ≤ t^3 * t^3 := by
            have h : (2:ℝ)^3 ≤ t^3 := by gcongr
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
      _ = _ := by rw [htn, Real.exp_log (by positivity)]

end ShiftR

open Finset Filter
open scoped Classical
namespace ShiftR

private theorem absorb (n m A B W P Q Y K : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ A)
    (hk : 0 < K) (hy : 0 ≤ Y) (hn : n ≤ 128*m)
    (hP : 1 ≤ A*P) (hQ : Q ≤ B) (hk' : 8*A*B ≤ K) (hy' : 2048*A*Y ≤ n)
    (ht : m*P ≤ W + 2*m*Q/K + 2*Y) : n ≤ 512*A*W := by
  have e : A*(2*m*Q/K) ≤ m/4 := by
    rw [← mul_div_assoc, div_le_iff₀ hk]
    linarith only [mul_le_mul_of_nonneg_left hk' hm,
      mul_le_mul_of_nonneg_left hQ (mul_nonneg ha hm)]
  linarith only [e, hn, hy', mul_le_mul_of_nonneg_left ht ha,
    mul_le_mul_of_nonneg_left hP hm, mul_nonneg ha hy]

private theorem products (C t : ℝ) (hC : 1 ≤ C) (ht : 1 ≤ t) (y r : ℕ)
    (hy : 2 ≤ y) (hr : r ≤ 6) (hl : Real.log y ≤ t) :
    C*(Real.log y)^r ≤ C*t^r ∧ C*(Real.log y)^(2*r) ≤ C*t^12 ∧
    8*(C*t^r)*(C*t^12) ≤ 8*C^2*t^18 ∧ C*t^r ≤ C*t^6 := by
  have h0 : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have hc : 0 ≤ C := by linarith
  have aux (j : ℕ) : C*(Real.log y)^j ≤ C*t^j := by
    gcongr
  refine ⟨aux r, (aux (2*r)).trans ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hc
  · calc
      _ = 8*C^2*t^(r+12) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hc

theorem lows : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, 2 ≤ l → l^3 ≤ Real.log n →
    ∀ r : ℕ, 1 ≤ r → r ≤ 6 → ∀ D : Finset ℤ, D.card ≤ r → friendly D →
    (∀ x : ℕ, n < 8*x → 5*x ≤ n → ∀ a ∈ D, ((x:ℤ)+a).natAbs ≠ 1) →
    (n:ℝ) ≤ C * l^r * (fieldH n l D).card := by
  obtain ⟨C,hC,hM⟩ := mertens
  refine ⟨512*C, by linarith, ?_⟩
  filter_upwards [scales C hC, eventually_ge_atTop 1024] with n hn hn'
  intro t ht he r hr hr' D hd hap hav
  obtain ⟨y,k,hy,hk,hex,hl,hK,hY⟩ := hn t ht he
  have ht1 : 1 ≤ t := by linarith
  obtain ⟨G,hG,hm⟩ := masks n D hap r hd
  let μ (p : ℕ) : ℝ := ((G p).card:ℝ) / p
  have hμ (p : ℕ) (hp : p ∈ y.primesLE) :
      0 ≤ μ p ∧ μ p*p ≤ r ∧ μ p*p ≤ (p:ℝ)-1 := by
    have pp := Nat.prime_of_mem_primesLE hp
    obtain ⟨_,h1,h2⟩ := hG p pp
    unfold μ
    rw [div_mul_cancel₀ _ (by exact_mod_cast pp.ne_zero)]
    exact ⟨by positivity, by exact_mod_cast h1, le_sub_iff_add_le.mpr (by exact_mod_cast h2)⟩
  obtain ⟨hP,hQ⟩ := hM y hy r hr hr' μ hμ
  let bad (i p : ℕ) := ∃ b ∈ G p, (p:ℤ) ∣ (i:ℤ)+b
  have tr := truncated y k (n/64) hy hk μ (fun p hp => (hμ p hp).1) bad
    (fun s hs => crtCount s (fun p hp => Nat.prime_of_mem_primesLE (hs hp)) G
      (fun p hp => (hG p (Nat.prime_of_mem_primesLE (hs hp))).1) _)
  have hw := deliver n y hn' (t) hex D hav G hm
  obtain ⟨hp,hq,hk₀,hy₀⟩ := products C t hC ht1 y r hy hr' hl
  have pos : 0 ≤ ∏ p ∈ y.primesLE, (1-μ p) := by
    refine prod_nonneg fun p h => sub_nonneg.mpr ?_
    have hp' := Nat.prime_of_mem_primesLE h
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < p by exact_mod_cast hp'.pos)
    linarith [(hμ p h).2.2]
  rw [mul_assoc 512 C]
  refine absorb _ ((n/64:ℕ):ℝ) _ (C*t^12) _ _ _ ((y:ℝ)^(2*k)) ((2:ℝ)^k)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast (show n ≤ 128*(n/64) by omega))
    (hP.trans (mul_le_mul_of_nonneg_right hp pos)) (hQ.trans hq) (hk₀.trans hK) ?_
    (tr.trans (add_le_add_left (add_le_add_left (by exact_mod_cast hw) _) _))
  rw [mul_assoc 2048 C] at hY
  exact le_trans (by gcongr) hY

end ShiftR
