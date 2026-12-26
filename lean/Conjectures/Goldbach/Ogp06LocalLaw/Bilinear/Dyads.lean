import Conjectures.Goldbach.Ogp06LocalLaw.Bilinear.Single

section
/-! A two-variable dyadic decomposition including both terminal rows. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain

private lemma dyadPrefix (f : ℕ → ℂ) {D : ℝ} (h : ‖f 1‖ ≤ D)
    (hdy : ∀ M : ℕ, 1 ≤ M → ‖∑ m ∈ Ioc M (2*M), f m‖ ≤ D)
    (j : ℕ) : ‖∑ m ∈ Ioc 0 (2^j), f m‖ ≤ ((j:ℝ)+1)*D := by
  induction j with
  | zero => simpa [show Ioc 0 (1:ℕ) = {1} by decide] using h
  | succ j ih =>
    have hdis : Disjoint (Ioc 0 (2^j : ℕ)) (Ioc (2^j) (2*2^j)) :=
      disjoint_left.mpr fun _ hx hy => (mem_Ioc.mp hy).1.not_ge (mem_Ioc.mp hx).2
    rw [pow_succ',← Ioc_union_Ioc_eq_Ioc (Nat.zero_le (2^j)) (by omega : (2^j:ℕ) ≤ 2*2^j),
      sum_union hdis]
    refine (norm_add_le _ _).trans ((add_le_add ih (hdy (2^j) (Nat.one_le_pow _ _ (by decide)))).trans ?_)
    push_cast
    exact le_of_eq (by ring)

lemma dyads {H : ℕ} (hH : 1 ≤ H) (hl : 4 ≤ Real.log H)
    (f : ℕ → ℂ) {D : ℝ} (ht : ∀ n, H < n → f n = 0)
    (h : ‖f 1‖ ≤ D)
    (hdy : ∀ M : ℕ, 1 ≤ M → ‖∑ m ∈ Ioc M (2*M), f m‖ ≤ D) :
    ‖∑ n ∈ Ioc 0 H, f n‖ ≤ (Real.log H)^2 * D := by
  let j := Nat.log 2 H+1
  have hub : H ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le
  have eq : ∑ n ∈ Ioc 0 H, f n = ∑ n ∈ Ioc 0 (2^j), f n := by
    refine sum_subset (Ioc_subset_Ioc_right hub) fun n hn hne => ht _ ?_
    exact lt_of_not_ge (fun h' => hne (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,h'⟩))
  have hpow : (2:ℝ)^Nat.log 2 H ≤ (H:ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp hH)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have ht2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [eq]
  refine (dyadPrefix f h hdy j).trans
    (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans h))
  unfold j
  push_cast
  nlinarith only [hl,hlog,mul_le_mul_of_nonneg_left ht2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 H))]

lemma double_dyads {H : ℕ} (hH : 1 ≤ H) (hl : 4 ≤ Real.log H)
    (f : ℕ → ℕ → ℂ) {D : ℝ} (hd : 0 ≤ D)
    (ht : ∀ m n, H < m*n → f m n = 0) (hone : ∀ n, f 1 n = 0)
    (hrow : ∀ M : ℕ, 1 ≤ M → ‖∑ m ∈ Ioc M (2*M), f m 1‖ ≤ D)
    (hdy : ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), f m n‖ ≤ D) :
    ‖∑ m ∈ Ioc 0 H, ∑ n ∈ Ioc 0 H, f m n‖ ≤
      (Real.log H)^2 * ((Real.log H)^2 * D) := by
  refine dyads hH hl _ ?_ ?_ ?_
  · intro m hm
    exact sum_eq_zero fun n hn => ht m n (hm.trans_le
      (Nat.le_mul_of_pos_right m (mem_Ioc.mp hn).1))
  · simpa [hone] using (show 0 ≤ (Real.log H)^2 * D by positivity)
  intro M hM
  rw [sum_comm]
  refine dyads hH hl _ ?_ (hrow M hM) ?_
  · intro n hn
    exact sum_eq_zero fun m hm => ht m n (hn.trans_le
      (Nat.le_mul_of_pos_left n (hM.trans (mem_Ioc.mp hm).1.le)))
  intro N hN
  rw [sum_comm]
  exact hdy M N hM hN

lemma log_slack (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, (H:ℝ)^(1/2:ℝ) ≤ H/(Real.log H)^E := by
  have ht := (isLittleO_log_rpow_rpow_atTop E (show (0:ℝ) < 1/2 by norm_num)).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,logs.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with H h hl hh
  have hL : 0 < Real.log H := zero_lt_one.trans_le hl
  have hx : 0 < (H:ℝ) := Nat.cast_pos.mpr hh
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hL.le _),
    abs_of_nonneg (Real.rpow_nonneg hx.le _)] at h
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hx]
  norm_num

end OGP.Gain
end
end

section
/-!
Truncated hyperbola sums. There is no lower bound on the truncation point.
A very short long-variable interval is estimated by its cardinality.
-/
noncomputable section
open Finset Filter ASingle
open scoped Classical
namespace OGP.Gain

structure SmallSide (η : ℝ) (H M : ℕ) : Prop where
  min : 16 ≤ (M:ℝ)
  two : 2 ≤ (M:ℝ)^(1/50:ℝ)
  grid : Real.exp (20 * Real.log (H:ℝ) ^ (1 - η/8)) ≤ (M:ℝ) ^ ((1/50:ℝ)/1000)
  room : Real.exp (2 * Real.log (H:ℝ) ^ (1/2 - η/8)) ≤ M
  log : Real.log H ≤ (M:ℝ)
  cap : (M:ℝ) ≤ (H:ℝ)^(1/100:ℝ)

structure Ready (A : Family) (η : ℝ) (H h : ℕ) (Z : Column) : Prop where
  one : Z.value 1 = 0
  data : ∀ M : ℕ, 1 ≤ M → (∃ m ∈ Ioc M (2*M), Z.value m ≠ 0) →
    SmallSide η H M ∧ (∀ u : ℕ, A H h M (clip Z u)) ∧ Rough η H M Z

def term (s : Bool) (η : ℝ) (H h k Y : ℕ) (Z : Column) (β F : ℕ → ℂ)
    (m n : ℕ) :=
  if m*n ≤ Y then coeff h Z m * β n * marked η H k F (moved s (m*n) h) else 0

variable {s : Bool} {η E : ℝ} {H h k Y M N : ℕ} {Z : Column} {β F σ : ℕ → ℂ}

lemma term_bd (s : Bool) (k Y h : ℕ) (Z : Column)
    (hβ : ∀ n, ‖β n‖ ≤ 1) (hF : Good η H F σ) (m n : ℕ) :
    ‖term s η H h k Y Z β F m n‖ ≤ 1 := by
  unfold term
  split
  · exact unit_mul (unit_mul (coeff_bd h Z m) (hβ n)) (marked_bd hF k _)
  · simp

lemma term_support {m n : ℕ} (hne : term s η H h k Y Z β F m n ≠ 0) :
    Z.value m ≠ 0 ∧ m*n ≤ Y := by
  constructor
  · intro hu
    simp [term,coeff,hu] at hne
  · by_contra hu
    simp [term,hu] at hne

lemma box_short {D : ℝ} (f : ℕ → ℕ → ℂ) (hb : ∀ m n, ‖f m n‖ ≤ 1)
    (hD : (M:ℝ)*N ≤ D) :
    ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), f m n‖ ≤ D := by
  refine (norm_sum_le _ _).trans
    ((sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_)
  refine (sum_le_sum (g := fun _ => ∑ _n ∈ Ioc N (2*N), (1:ℝ))
    (fun m _ => sum_le_sum fun n _ => hb m n)).trans ?_
  simpa only [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*N-N=N by omega,
    show 2*M-M=M by omega,mul_one] using hD

lemma small_product (hH : 1 ≤ H) (hs : SmallSide η H M) (hn : (N:ℝ) ≤ (H:ℝ)^(1/50:ℝ)) :
    (M:ℝ)*N ≤ (H:ℝ)^(1/2:ℝ) := by
  have h1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  refine (mul_le_mul hs.cap hn (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le h1)]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

lemma hyper_bound {A : Family} (hc : Corner A s η E k H)
    (hH : 1 ≤ H) (hl : 4 ≤ Real.log H)
    (hsl : (H:ℝ)^(1/2:ℝ) ≤ H/(Real.log H)^E)
    (hh : 1 ≤ h) (hd : h ∣ H) (hhL : (h:ℝ) ≤ Real.log H) (hY : 4*Y < H)
    (hz : Ready A η H h Z) (hβ : ∀ n, ‖β n‖ ≤ 1)
    (hcβ : ∀ n, β n ≠ 0 → n.Coprime h) (hF : Good η H F σ) :
    ‖∑ m ∈ Ioc 0 H, ∑ n ∈ Ioc 0 H, term s η H h k Y Z β F m n‖ ≤
      (Real.log H)^2 * ((Real.log H)^2 * (H/(Real.log H)^E)) := by
  have hL : 0 < Real.log H := by linarith
  have h1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  let f := term s η H h k Y Z β F
  have hb := term_bd s k Y h Z hβ hF
  have h0 : ∀ m n, H < m*n → f m n = 0 := by
    intro m n hu
    by_contra h
    have := (term_support h).2
    omega
  refine double_dyads hH hl f (by positivity) h0 ?_ ?_ ?_
  · intro n
    by_contra hn
    exact (term_support hn).1 hz.one
  · intro M hM
    by_cases hc : ∃ m ∈ Ioc M (2*M), Z.value m ≠ 0
    · have hcap := (hz.data M hM hc).1.cap
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun m _ => hb m 1)).trans ?_)
      rw [nsmul_eq_mul,Nat.card_Ioc,show 2*M-M=M by omega,mul_one]
      exact hcap.trans ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/100:ℝ) ≤ 1/2)).trans hsl)
    push Not at hc
    rw [sum_eq_zero fun m hm => by
      by_contra hn
      exact (term_support hn).1 (hc _ hm),norm_zero]
    positivity
  intro M N hM hN
  by_cases hn : ∃ m ∈ Ioc M (2*M), ∃ n ∈ Ioc N (2*N), f m n ≠ 0
  swap
  · push Not at hn
    rw [sum_eq_zero fun m hm => sum_eq_zero (hn m hm),norm_zero]
    positivity
  obtain ⟨m,hm,n,hn,hne⟩ := hn
  obtain ⟨hm0,hmy⟩ := term_support hne
  obtain ⟨hs,ha,hr⟩ := hz.data M hM ⟨m,hm,hm0⟩
  by_cases hsm : (N:ℝ) ≤ (H:ℝ)^(1/50:ℝ)
  · exact box_short f hb ((small_product hH hs hsm).trans hsl)
  have hN' := le_of_not_ge hsm
  have hMN : M ≤ N := Nat.cast_le (α := ℝ) |>.mp (hs.cap.trans
    ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/100:ℝ) ≤ 1/50)).trans hN'))
  have ht : M*N ≤ Y :=
    (Nat.mul_le_mul (mem_Ioc.mp hm).1.le (mem_Ioc.mp hn).1.le).trans hmy
  have hbound : 4*M*N < H := by rw [mul_assoc]; omega
  exact hc h M N Y Z β F σ
    ⟨hd,hh,hhL,Nat.cast_le.mp (hhL.trans hs.log),hMN,hs.min,hs.two,hs.grid,hs.room,hN',hbound⟩
    ha hr (fun n _ => hβ n) (fun n _ => hcβ n) hF

theorem hyper {A : Family} (hcol : Saves A) (he : 0 < η) (he1 : η < 1)
    (hE : 0 < E) (s : Bool) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, ∀ h Y : ℕ, ∀ Z : Column, ∀ β F σ : ℕ → ℂ,
      1 ≤ h → h ∣ H → (h:ℝ) ≤ Real.log H → 4*Y < H →
      Ready A η H h Z → (∀ n, ‖β n‖ ≤ 1) → (∀ n, β n ≠ 0 → n.Coprime h) →
      Good η H F σ →
      ‖∑ m ∈ Ioc 0 H, ∑ n ∈ Ioc 0 H, term s η H h k Y Z β F m n‖ ≤
        H/(Real.log H)^E := by
  obtain ⟨k,hk,hb⟩ := corners hcol he he1 (show 0 < E+4 by positivity) s
  refine ⟨k,hk,?_⟩
  filter_upwards [eventually_ge_atTop 1,logs.eventually_ge_atTop 4,log_slack (E+4),hb]
    with H hH h4 hsl hc
  intro h Y Z β F σ hh hd hhL hY hz hβ hcβ hF
  refine (hyper_bound hc hH h4 hsl hh hd hhL hY hz hβ hcβ hF).trans_eq ?_
  have hL : 0 < Real.log H := (show (0:ℝ) < 4 by norm_num).trans_le h4
  rw [Real.rpow_add hL, show (Real.log H)^(4:ℝ) = (Real.log H)^4 by simp]
  field_simp

end OGP.Gain
end
end

section
/-! Divisor sums on the product domain and separation of the common divisor. -/
noncomputable section
open Finset Filter ASingle
open scoped Classical
namespace OGP.Gain

def convSum (a b : ℕ → ℂ) (r : ℕ) := ∑ m ∈ r.divisors, a m * b (r/m)

lemma conv_dilate {g r : ℕ} (hg : 0 < g) (hr : 0 < r) (a b : ℕ → ℂ)
    (ha : ∀ m, a m ≠ 0 → m.Coprime g) :
    convSum a b (g*r) = convSum a (fun t => b (g*t)) r := by
  have hs : r.divisors ⊆ (g*r).divisors := by
    intro m hm
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hm).1.trans (dvd_mul_left _ _),
      (Nat.mul_pos hg hr).ne'⟩
  unfold convSum
  symm
  refine Eq.trans (sum_congr (s₂ := r.divisors) (g := fun m => a m * b (g*r/m)) rfl ?_)
    (sum_subset hs ?_)
  · intro m hm
    rw [Nat.mul_div_assoc g (Nat.mem_divisors.mp hm).1]
  intro m hm hout
  have he : a m = 0 := by
    by_contra hne
    exact hout (Nat.mem_divisors.mpr ⟨(ha m hne).dvd_of_dvd_mul_left
      (Nat.mem_divisors.mp hm).1,hr.ne'⟩)
  rw [he,zero_mul]

lemma conv_grid {H Y : ℕ} (hy : Y ≤ H) (f : ℕ → ℕ → ℂ) :
    (∑ r ∈ Ioc 0 Y, ∑ d ∈ r.divisorsAntidiagonal, f d.1 d.2) =
    ∑ m ∈ Ioc 0 H, ∑ n ∈ Ioc 0 H, if m*n ≤ Y then f m n else 0 := by
  let s := ((Ioc 0 H) ×ˢ (Ioc 0 H)).filter (fun d => d.1*d.2 ≤ Y)
  have hmaps : ∀ d ∈ s, d.1*d.2 ∈ Ioc 0 Y := by
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    obtain ⟨hx,hy⟩ := mem_product.mp hd
    exact mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp hx).1 (mem_Ioc.mp hy).1,h⟩
  have hrow (r : ℕ) (hr : r ∈ Ioc 0 Y) :
      r.divisorsAntidiagonal = s.filter (fun d => d.1*d.2 = r) := by
    obtain ⟨hr,hry⟩ := mem_Ioc.mp hr
    ext d
    rw [Nat.mem_divisorsAntidiagonal,mem_filter]
    refine ⟨fun h => ⟨?_,h.1⟩,fun h => ⟨h.2,hr.ne'⟩⟩
    have hp : 0 < d.1*d.2 := h.1.symm ▸ hr
    have h2 := Nat.pos_of_mul_pos_right hp
    have h1 := Nat.pos_of_mul_pos_left hp
    have hle := h.1.le.trans hry
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨h2,
      (Nat.le_mul_of_pos_right _ h1).trans (hle.trans hy)⟩,
      mem_Ioc.mpr ⟨h1,(Nat.le_mul_of_pos_left _ h2).trans (hle.trans hy)⟩⟩,hle⟩
  calc
    _ = ∑ d ∈ s, f d.1 d.2 := by
      rw [← sum_fiberwise_of_maps_to (s := s) (g := fun d => d.1*d.2) hmaps]
      exact sum_congr rfl fun r hr => by rw [hrow r hr]
    _ = _ := by unfold s; rw [sum_filter,sum_product]

def avoid (h : ℕ) (β : ℕ → ℂ) (n : ℕ) := if n.Coprime h then β n else 0

lemma product_identity {H Y : ℕ} (hy : Y ≤ H) (s : Bool) (η : ℝ) (h k : ℕ)
    (Z : Column) (β F : ℕ → ℂ) :
    (∑ m ∈ Ioc 0 H, ∑ n ∈ Ioc 0 H, term s η H h k Y Z (avoid h β) F m n) =
    ∑ n ∈ (Ioo 0 (Y+1)).filter (fun n =>
      n.Coprime h ∧ Typical η H k (Ogp.step s h n)),
        convSum Z.value β n * F (Ogp.step s h n) := by
  let f (m n : ℕ) := coeff h Z m * avoid h β n * marked η H k F (moved s (m*n) h)
  change (∑ m ∈ Ioc 0 H, ∑ n ∈ Ioc 0 H, if m*n ≤ Y then f m n else 0) = _
  rw [← conv_grid hy f, sum_filter,show Ioo 0 (Y+1) = Ioc 0 Y by ext; simp]
  refine sum_congr rfl fun r _ => ?_
  unfold convSum
  rw [← Nat.sum_divisorsAntidiagonal (fun i j => Z.value i * β j),sum_mul]
  by_cases hc : r.Coprime h ∧ Typical η H k (Ogp.step s h r)
  · rw [ite_eq_left hc]
    refine sum_congr rfl fun d hd => ?_
    have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have hcop := hc.1
    rw [← he,Nat.coprime_mul_iff_left] at hcop
    dsimp only [f,coeff,avoid,marked]
    rw [ite_eq_left hcop.1, ite_eq_left hcop.2,one_mul,he,show moved s r h = Ogp.step s h r from rfl,ite_eq_left hc.2]
  rw [ite_eq_right hc]
  refine sum_eq_zero fun d hd => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hh : ¬ (d.1.Coprime h ∧ d.2.Coprime h) ∨ ¬ Typical η H k (Ogp.step s h r) := by
    rw [← Nat.coprime_mul_iff_left,he]
    exact not_and_or.mp hc
  simp only [f,he,coeff,avoid,marked,show moved s r h = Ogp.step s h r from rfl]
  split_ifs <;> simp
  tauto

end OGP.Gain
end
end

section
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision
00747d4e7d08e05139c4c9d2d3a0bf8208786d99, Ogp03IntervalOne.Gcd.
The short factor cannot contain a prime dividing the shift.
-/
noncomputable section
open Finset Filter ASingle
open scoped Classical
namespace OGP.Gain
open private Ogp.typical_split Ogp.good_dilate_dvd from Conjectures.Goldbach.Ogp03IntervalOne.Gcd

structure Fits (A : Family) (η : ℝ) (H : ℕ) (Z : Column) : Prop where
  ready : ∀ h : ℕ, 1 ≤ h → h ∣ H → (h:ℝ) ≤ Real.log H → Ready A η H h Z
  prime : ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ Real.log H → ∀ m, Z.value m ≠ 0 → m.Coprime h

def UniformGain (A : Family) (s : Bool) (η E : ℝ) (k H : ℕ) :=
  ∀ (Y h : ℕ), 1 ≤ h → h ∣ H → (h:ℝ) ≤ Real.log H → 4*Y < H →
    ∀ Z : Column, Fits A η H Z → ∀ β, (∀ n, ‖β n‖ ≤ 1) →
    ∀ F σ, Good η H F σ →
      ‖∑ n ∈ (Ioo 0 (Y+1)).filter (fun n => Typical η H k (Ogp.step s h n)),
        convSum Z.value β n * F (Ogp.step s h n)‖ ≤ (H:ℝ)/(Real.log H)^E

theorem remove_common {A : Family} (hcol : Saves A) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) (s : Bool) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, UniformGain A s η E k H := by
  obtain ⟨k,hk,hcore⟩ := hyper hcol he he1 (show 0 < E+1 by positivity) s
  refine ⟨k,hk,?_⟩
  filter_upwards [hcore,logs.eventually_ge_atTop 1] with H hc hL
  have hl : 0 < Real.log H := zero_lt_one.trans_le hL
  intro Y h hh hd hb hY Z hz β hβ F σ hF
  rw [Ogp.typical_split s hh hd]
  refine (norm_sum_le _ _).trans ?_
  trans ∑ _g ∈ h.divisors, (H:ℝ)/(Real.log H)^(E+1)
  · refine sum_le_sum fun g hg => ?_
    have hgh := (Nat.mem_divisors.mp hg).1
    have hgpos := Nat.pos_of_mem_divisors hg
    have hdiv : 1 ≤ h / g := (Nat.one_le_div_iff hgpos).mpr (Nat.le_of_dvd hh hgh)
    have hdivH := (Nat.div_dvd_of_dvd hgh).trans hd
    have hdB := (Nat.cast_le.mpr (Nat.div_le_self h g)).trans hb
    have hTH : 4 * (Y/g) < H := by have := Nat.div_le_self Y g; omega
    let b := fun n => β (g*n)
    have hbd (n) : ‖avoid (h/g) b n‖ ≤ 1 := by
      unfold avoid
      split
      · exact hβ _
      · simp
    have hcop (n) (hne : avoid (h/g) b n ≠ 0) : n.Coprime (h/g) := by
      by_contra hu
      simp [avoid,hu] at hne
    have hgrid := hc (h/g) (Y/g) Z _ _ _ hdiv hdivH hdB hTH
      (hz.ready _ hdiv hdivH hdB) hbd hcop (Ogp.good_dilate_dvd hF (hgh.trans hd))
    rw [product_identity (by omega)] at hgrid
    refine le_of_eq_of_le ?_ hgrid
    congr 1
    refine sum_congr rfl fun m hm => ?_
    have hm0 := (mem_Ioo.mp (mem_filter.mp hm).1).1
    have ht := (Nat.cast_le.mpr (Nat.le_of_dvd hh hgh)).trans hb
    rw [conv_dilate hgpos hm0 _ _ (hz.prime g hgpos ht)]
  rw [sum_const,nsmul_eq_mul]
  have hcard : (h.divisors.card:ℝ) ≤ Real.log H :=
    (Nat.cast_le.mpr (Nat.card_divisors_le_self h)).trans hb
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  rw [Real.rpow_add_one hl.ne']
  field_simp

end OGP.Gain
end
end

section
/-! Both directions of the shift, at every shorter endpoint. -/
noncomputable section
open Finset Filter ASingle OGP.Shift
open DeltaTransfer (Cancellation)
open scoped Classical
namespace OGP.Gain

def awayZero (f : ℕ → ℂ) (t : ℕ) := if 0 < t then f t else 0

lemma good_test (η : ℝ) (H : ℕ) {f : ℕ → ℂ} (hf : Ogp.Bdd f) :
    Good η H (awayZero f) f := by
  refine ⟨by simp [awayZero],?_,hf.bd,?_⟩
  · intro n
    unfold awayZero
    split
    · exact hf.bd _
    · simp
  intro j _ p hp t hc
  have hpp := (mem_filter.mp hp).2.1.pos
  rcases t.eq_zero_or_pos with h | h
  · simp [h,awayZero]
  simp only [awayZero,h,Nat.mul_pos hpp h,ite_true,hf.mul _ _ hc]

lemma cancel_negative {A : Family} {η : ℝ} {H k B X h : ℕ}
    (hgain : UniformGain A true η B k H) (hh : 1 ≤ h) (hd : h ∣ H)
    (hb : (h:ℝ) ≤ Real.log H) (hx : 4*(1+X+h) < H)
    {Z : Column} (hz : Fits A η H Z) {β : ℕ → ℂ} (hβ : ∀ n, ‖β n‖ ≤ 1) :
    Cancellation ((indices (-(h:ℤ)) X).filter (Typical η H k))
      (shifted (convSum Z.value β) (-(h:ℤ))) (2*(H/(Real.log H)^B)) := by
  intro f h1 h2 h3
  rw [signed_sum]
  have hu := hgain (X-h) h hh hd hb (by omega) Z hz β hβ (awayZero f) f
    (good_test η H ⟨h1,h2,h3⟩)
  rw [Real.rpow_natCast] at hu
  have he : Ioo 0 (X-h+1) = Ico 1 (1+(X-h)) := by ext; simp; omega
  have hpos (n : ℕ) : 0 < n+h := by omega
  simp only [he,Ogp.step,ite_true,awayZero,hpos] at hu
  exact hu.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma cancel_positive {A : Family} {η : ℝ} {H k B X h : ℕ}
    (hgain : UniformGain A false η B k H) (hh : 1 ≤ h) (hd : h ∣ H)
    (hb : (h:ℝ) ≤ Real.log H) (hx : 4*(1+X+h) < H)
    {Z : Column} (hz : Fits A η H Z) {β : ℕ → ℂ} (hβ : ∀ n, ‖β n‖ ≤ 1) :
    Cancellation ((indices (h:ℤ) X).filter (Typical η H k))
      (shifted (convSum Z.value β) (h:ℤ)) (2*(H/(Real.log H)^B)) := by
  intro f h1 h2 h3
  have hl : 0 ≤ Real.log H := (Nat.cast_nonneg _).trans hb
  have hw : ∀ Y : ℕ, Y ≤ 1+X+h →
      ‖∑ n ∈ (Ioo 0 Y).filter (fun n => Typical η H k (n-h)),
        convSum Z.value β n * awayZero f (n-h)‖ ≤ (H:ℝ)/(Real.log H)^B := by
    rintro (_|Y) hY
    · rw [Ioo_self,filter_empty,sum_empty,norm_zero]; positivity
    simpa only [Ogp.step,Bool.false_eq_true,ite_false,Real.rpow_natCast] using
      hgain Y h hh hd hb (by omega) Z hz β hβ _ _ (good_test η H ⟨h1,h2,h3⟩)
  have hu := Ogp.window 1 X h (1+X+h) le_rfl le_rfl (Typical η H k)
    (convSum Z.value β) (awayZero f) _ hw
  have he : indices (h:ℤ) X = Ico 1 (1+X) := by ext; simp [indices]; omega
  rw [he]
  refine le_of_eq_of_le ?_ hu
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (mem_Ico.mp (mem_filter.mp hn).1).1
  simp [shifted,awayZero,hn0,show ((n:ℤ)+h).toNat = n+h by omega]

theorem signed_cancel {A : Family} (hcol : Saves A) {η : ℝ} (he : 0 < η) (he1 : η < 1)
    {B : ℕ} (hB : 0 < B) :
    ∃ k k' : ℕ, ∀ᶠ H : ℕ in atTop, ∀ (X : ℕ) (h : ℤ),
      h ≠ 0 → 4*(1+X+h.natAbs) < H → h.natAbs ∣ H → (h.natAbs:ℝ) ≤ Real.log H →
      ∀ Z : Column, Fits A η H Z → ∀ β, (∀ n, ‖β n‖ ≤ 1) →
      ∃ i : ℕ, (i = k ∨ i = k') ∧ Cancellation ((indices h X).filter (Typical η H i))
        (shifted (convSum Z.value β) h) (2*((H:ℝ)/(Real.log H)^B)) := by
  obtain ⟨k,_,hp⟩ := remove_common hcol he he1 (Nat.cast_pos.mpr hB) false
  obtain ⟨k',_,hn⟩ := remove_common hcol he he1 (Nat.cast_pos.mpr hB) true
  refine ⟨k,k',?_⟩
  filter_upwards [hp,hn] with H hp hn
  intro X t ht hx hd hl Z hz β hβ
  let a := t.natAbs
  have ha : 1 ≤ a := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ht)
  rcases lt_or_gt_of_ne ht with neg|pos
  · have ht' : t = -(a:ℤ) := by unfold a; omega
    refine ⟨k',.inr rfl,?_⟩
    rw [ht']
    exact cancel_negative hn ha hd hl hx hz hβ
  · have ht' : t = (a:ℤ) := by unfold a; omega
    refine ⟨k,.inl rfl,?_⟩
    rw [ht']
    exact cancel_positive hp ha hd hl hx hz hβ

end OGP.Gain
end
end

section
/-!
Restore a nonnegative weight satisfying the uniform transfer test.
The norm bound on the convolution only needs to hold on the working interval.
The amplitude is explicit because the exceptional set has a fixed saving.
-/
noncomputable section
open Finset Filter OGP.Shift
open DeltaTransfer (Cancellation)
open scoped Classical
namespace OGP.Gain

def onRange (H : ℕ) (G : ℕ → ℂ) (r : ℕ) : ℂ :=
  if r ∈ Ioc 0 H then G r else 0

lemma shift_in_range {X H n : ℕ} {h : ℤ} (hx : 4*(1+X+h.natAbs) < H)
    (hn : n ∈ indices h X) : ((n:ℤ)+h).toNat ∈ Ioc 0 H := by
  obtain ⟨hn,hpos⟩ := mem_filter.mp hn
  have hu := (mem_Icc.mp hn).2
  rw [mem_Ioc]
  omega

lemma bounded_transfer {W : ℕ → ℝ} {ε η C : ℝ} {H X k B : ℕ} {h : ℤ} {G : ℕ → ℂ}
    (he : 0 < ε) (hl : 2 ≤ Real.log H) (hx : 4*(1+X+h.natAbs) < H)
    (hc : 0 < C) (hw : AtScale W ε η B H k C)
    (hG : ∀ r ∈ Ioc 0 H, ‖G r‖ ≤ 1)
    (ht : Cancellation ((indices h X).filter (ASingle.Typical η H k))
      (shifted G h) (2*((H:ℝ)/(Real.log H)^B))) :
    ‖∑ n ∈ indices h X, (W n:ℂ)*shifted G h n‖ ≤ 4*C*H*(Real.log H)^(-1/2+ε) := by
  let g := shifted (onRange H G) h
  have eq (n) (hn : n ∈ indices h X) : shifted G h n = g n := by
    simp only [g,shifted,onRange,ite_eq_left (shift_in_range hx hn)]
  have hgb (n : ℕ) : ‖g n‖ ≤ 1 := by
    unfold g shifted onRange
    split
    · apply hG; assumption
    · simp
  have ht' : Cancellation ((indices h X).filter (ASingle.Typical η H k)) g
      (2*((H:ℝ)/(Real.log H)^B)) := by
    intro f hf ho hm
    refine le_of_eq_of_le ?_ (ht f hf ho hm)
    congr 1
    exact sum_congr rfl fun n hn => by rw [eq n (mem_filter.mp hn).1]
  refine le_of_eq_of_le ?_ (both he hl (by omega : X ≤ H) hc hw
    (filter_subset _ _) hgb ht')
  congr 1
  exact sum_congr rfl fun n hn => by rw [eq n hn]

def scaled (H : ℕ) (R : ℝ) (β : ℕ → ℂ) (n : ℕ) :=
  onRange H β n / (R:ℂ)

lemma scaled_bd {H : ℕ} {R : ℝ} {β : ℕ → ℂ} (hr : 0 < R)
    (hb : ∀ n ∈ Ioc 0 H, ‖β n‖ ≤ R) (n : ℕ) : ‖scaled H R β n‖ ≤ 1 := by
  rw [scaled,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_one hr]
  unfold onRange
  split
  · apply hb; assumption
  · simpa using hr.le

lemma conv_scaled {H r : ℕ} (R : ℝ) (a β : ℕ → ℂ) (hr : r ∈ Ioc 0 H) :
    convSum a (scaled H R β) r = convSum a β r / R := by
  unfold convSum
  rw [sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hd := (Nat.mem_divisors.mp hm).1
  have hpos := Nat.pos_of_mem_divisors hm
  have hr0 := (mem_Ioc.mp hr).1
  have h : r/m ∈ Ioc 0 H := mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr0 hd) hpos,
    (Nat.div_le_self _ _).trans (mem_Ioc.mp hr).2⟩
  rw [scaled,onRange,ite_eq_left h,mul_div_assoc]

def Estimate (W : ℕ → ℝ) (A : Family) (ε η D : ℝ) (H : ℕ) : Prop :=
  ∀ (X : ℕ) (h : ℤ), h ≠ 0 → 4*(1+X+h.natAbs) < H → h.natAbs ∣ H →
    (h.natAbs:ℝ) ≤ Real.log H → ∀ Z : Column, Fits A η H Z →
    ∀ (β : ℕ → ℂ) (R : ℝ), 0 < R → (∀ n ∈ Ioc 0 H, ‖β n‖ ≤ R) →
    (∀ r ∈ Ioc 0 H, ‖convSum Z.value β r‖ ≤ R) →
    ‖∑ n ∈ indices h X, (W n:ℂ)*shifted (convSum Z.value β) h n‖ ≤
      D*H*(Real.log H)^(-1/2+ε)*R

theorem transfer_weight {W : ℕ → ℝ} (hw : Uniform W) {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ A : Family, Saves A →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ H : ℕ in atTop, Estimate W A ε η D H := by
  obtain ⟨η,hη,hη',h⟩ := hw ε he he'
  obtain ⟨B,hB,hh⟩ := h 1
  refine ⟨η,hη,hη',?_⟩
  intro A ha
  obtain ⟨k,k',ht⟩ := signed_cancel ha hη hη' hB
  obtain ⟨C,hC,h₁⟩ := hh k
  obtain ⟨D,hD,h₂⟩ := hh k'
  refine ⟨4*(C+D),by positivity,?_⟩
  filter_upwards [h₁,h₂,ht,logs.eventually_ge_atTop 2] with H h₁ h₂ ht hl
  intro X t hn hx hd hb Z hz β R hR hβ hc
  obtain ⟨i,hi,hs⟩ := ht X t hn hx hd hb Z hz _ (scaled_bd hR hβ)
  have hscl : AtScale W ε η B H i (C+D) := by
    intro Y hy s hY g hg htt
    rcases hi with rfl|rfl
    · exact (h₁ Y hy s hY g hg htt).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hD.le) (budget_pos hl ε _ _))
    · exact (h₂ Y hy s hY g hg htt).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) (budget_pos hl ε _ _))
  have hG (r) (hr : r ∈ Ioc 0 H) : ‖convSum Z.value (scaled H R β) r‖ ≤ 1 := by
    rw [conv_scaled _ _ _ hr,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hR,div_le_one hR]
    exact hc _ hr
  have hu := bounded_transfer he hl hx (add_pos hC hD) hscl hG hs
  rw [← div_le_iff₀ hR,← abs_of_pos hR,← Real.norm_eq_abs,← Complex.norm_real,← norm_div,
    sum_div]
  refine le_of_eq_of_le ?_ hu
  congr 1
  refine sum_congr rfl fun n hn' => ?_
  rw [shifted,shifted,conv_scaled _ _ _ (shift_in_range hx hn'),mul_div_assoc]

end OGP.Gain
end
end
