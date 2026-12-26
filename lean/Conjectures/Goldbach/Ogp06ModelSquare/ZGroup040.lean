import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup039
import Conjectures.Goldbach.Ogp06LocalLaw.Bilinear.Dyads

-- LongHyper
noncomputable section
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach-Proofs contributors, Ogp06LocalLaw.Bilinear.Dyads.
Choose a different long column on each power-of-two interval.
Use the support of the second argument to secure room for the minor arcs.
-/

open Finset Filter ASingle
open scoped Classical
namespace OGP.Gain.Long

def dyadic (M : ℕ) : Prop := ∃ j : ℕ, M = 2^j

private lemma dyadPrefix (f : ℕ → ℂ) {D : ℝ} (h : ‖f 1‖ ≤ D)
    (hdy : ∀ M : ℕ, 1 ≤ M → dyadic M → ‖∑ m ∈ Ioc M (2*M), f m‖ ≤ D)
    (j : ℕ) : ‖∑ m ∈ Ioc 0 (2^j), f m‖ ≤ ((j:ℝ)+1)*D := by
  induction j with
  | zero => simpa [show Ioc 0 (1:ℕ) = {1} by decide] using h
  | succ j ih =>
    have hdis : Disjoint (Ioc 0 (2^j : ℕ)) (Ioc (2^j) (2*2^j)) :=
      disjoint_left.mpr fun _ hx hy => (mem_Ioc.mp hy).1.not_ge (mem_Ioc.mp hx).2
    rw [pow_succ',← Ioc_union_Ioc_eq_Ioc (Nat.zero_le (2^j)) (by omega : (2^j:ℕ) ≤ 2*2^j),
      sum_union hdis]
    refine (norm_add_le _ _).trans ((add_le_add ih (hdy (2^j) (Nat.one_le_pow _ _ (by decide)) ⟨j,rfl⟩)).trans ?_)
    push_cast
    exact le_of_eq (by ring)

lemma dyads {H : ℕ} (hH : 1 ≤ H) (hl : 4 ≤ Real.log H)
    (f : ℕ → ℂ) {D : ℝ} (ht : ∀ n, H < n → f n = 0)
    (h : ‖f 1‖ ≤ D)
    (hdy : ∀ M : ℕ, 1 ≤ M → dyadic M → ‖∑ m ∈ Ioc M (2*M), f m‖ ≤ D) :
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
    (hrow : ∀ M : ℕ, 1 ≤ M → dyadic M → ‖∑ m ∈ Ioc M (2*M), f m 1‖ ≤ D)
    (hdy : ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → dyadic M →
      ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), f m n‖ ≤ D) :
    ‖∑ m ∈ Ioc 0 H, ∑ n ∈ Ioc 0 H, f m n‖ ≤
      (Real.log H)^2 * ((Real.log H)^2 * D) := by
  refine dyads hH hl _ ?_ ?_ ?_
  · intro m hm
    exact sum_eq_zero fun n hn => ht m n (hm.trans_le
      (Nat.le_mul_of_pos_right m (mem_Ioc.mp hn).1))
  · simpa [hone] using (show 0 ≤ (Real.log H)^2 * D by positivity)
  intro M hM hpow
  rw [sum_comm]
  refine OGP.Gain.dyads hH hl _ ?_ (hrow M hM hpow) ?_
  · intro n hn
    exact sum_eq_zero fun m hm => ht m n (hn.trans_le
      (Nat.le_mul_of_pos_left n (hM.trans (mem_Ioc.mp hm).1.le)))
  intro N hN
  rw [sum_comm]
  exact hdy M N hM hN hpow

structure Broad (η : ℝ) (H M : ℕ) : Prop where
  min : 16 ≤ floorSize H
  two : 2 ≤ floorSize H ^(1/50:ℝ)
  grid : Real.exp (20 * Real.log (H:ℝ) ^ (1 - η/8)) ≤ floorSize H ^ ((1/50:ℝ)/1000)
  room : Real.exp (2 * Real.log (H:ℝ) ^ (1/2 - η/8)) ≤ M
  log : Real.log H ≤ floorSize H
  left : floorSize H ≤ M

structure Ready (A : Family) (η : ℝ) (H h : ℕ) (Z : Column) : Prop where
  one : Z.value 1 = 0
  data : ∀ M : ℕ, 1 ≤ M → dyadic M → (∃ m ∈ Ioc M (2*M), Z.value m ≠ 0) →
    Broad η H M ∧ (∀ u : ℕ, A H h M (clip Z u)) ∧ Rough η H M Z

variable {s : Bool} {η E : ℝ} {H h k Y M N : ℕ} {Z : Column} {β F σ : ℕ → ℂ}

lemma hyper_bound {A : Family} (hc : Corner A s η E k H)
    (hH : 1 ≤ H) (hl : 4 ≤ Real.log H)
    (hfs : 1 < 2*floorSize H)
    (hh : 1 ≤ h) (hd : h ∣ H) (hhL : (h:ℝ) ≤ Real.log H) (hY : 4*Y < H)
    (hz : Ready A η H h Z) (hβ : ∀ n, ‖β n‖ ≤ 1)
    (hsupp : ∀ n, β n ≠ 0 → 2*floorSize H ≤ n)
    (hcβ : ∀ n, β n ≠ 0 → n.Coprime h) (hF : Good η H F σ) :
    ‖∑ m ∈ Ioc 0 H, ∑ n ∈ Ioc 0 H, term s η H h k Y Z β F m n‖ ≤
      (Real.log H)^2 * ((Real.log H)^2 * (H/(Real.log H)^E)) := by
  have hL : 0 < Real.log H := by linarith
  let f := term s η H h k Y Z β F
  have h0 : ∀ m n, H < m*n → f m n = 0 := by
    intro m n hu
    by_contra h
    have := (term_support h).2
    omega
  refine double_dyads hH hl f (by positivity) h0 ?_ ?_ ?_
  · intro n
    by_contra hn
    exact (term_support hn).1 hz.one
  · intro M _ _
    have he : β 1 = 0 := by
      by_contra hu
      have hb := hsupp 1 hu
      rw [Nat.cast_one] at hb
      exact hfs.not_ge hb
    simp only [f,term,he,mul_zero,zero_mul,ite_self,sum_const_zero,norm_zero]
    positivity
  intro M N hM _hN hpow
  by_cases hn : ∃ m ∈ Ioc M (2*M), ∃ n ∈ Ioc N (2*N), f m n ≠ 0
  swap
  · push Not at hn
    rw [sum_eq_zero fun m hm => sum_eq_zero (hn m hm),norm_zero]
    positivity
  obtain ⟨m,hm,n,hn,hne⟩ := hn
  obtain ⟨hm0,hmy⟩ := term_support hne
  obtain ⟨hs,ha,hr⟩ := hz.data M hM hpow ⟨m,hm,hm0⟩
  have hb : β n ≠ 0 := by
    intro hu
    simp [f,term,hu] at hne
  have hn' : (n:ℝ) ≤ 2*N := by exact_mod_cast (mem_Ioc.mp hn).2
  have hN' : floorSize H ≤ N := by linarith [hsupp n hb]
  have ht : M*N ≤ Y :=
    (Nat.mul_le_mul (mem_Ioc.mp hm).1.le (mem_Ioc.mp hn).1.le).trans hmy
  have hbound : 4*M*N < H := by rw [mul_assoc]; omega
  exact hc h M N Y Z β F σ
    ⟨hd,hh,hhL,Nat.cast_le.mp ((hhL.trans hs.log).trans hs.left),
      Nat.cast_le.mp ((hhL.trans hs.log).trans hN'),hs.left,hs.log,hs.min,hs.two,hs.grid,hs.room,hN',hbound⟩
    ha hr (fun n _ => hβ n) (fun n _ => hcβ n) hF

theorem hyper {A : Family} (hcol : Saves A) (he : 0 < η) (he1 : η < 1)
    (hE : 0 < E) (s : Bool) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, ∀ h Y : ℕ, ∀ Z : Column, ∀ β F σ : ℕ → ℂ,
      1 ≤ h → h ∣ H → (h:ℝ) ≤ Real.log H → 4*Y < H →
      Ready A η H h Z → (∀ n, ‖β n‖ ≤ 1) → (∀ n, β n ≠ 0 → 2*floorSize H ≤ n) →
      (∀ n, β n ≠ 0 → n.Coprime h) →
      Good η H F σ →
      ‖∑ m ∈ Ioc 0 H, ∑ n ∈ Ioc 0 H, term s η H h k Y Z β F m n‖ ≤
        H/(Real.log H)^E := by
  obtain ⟨k,hk,hb⟩ := corners hcol he he1 (show 0 < E+4 by positivity) s
  refine ⟨k,hk,?_⟩
  filter_upwards [eventually_ge_atTop 1,logs.eventually_ge_atTop 4,DM.Scale.grow_log.tall (by norm_num : (0:ℝ)<98/100),hb]
    with H hH h4 hsl hc
  intro h Y Z β F σ hh hd hhL hY hz hβ hsupp hcβ hF
  refine (hyper_bound hc hH h4 (by unfold floorSize;linarith) hh hd hhL hY hz hβ hsupp hcβ hF).trans_eq ?_
  have hL : 0 < Real.log H := (show (0:ℝ) < 4 by norm_num).trans_le h4
  rw [Real.rpow_add hL, show (Real.log H)^(4:ℝ) = (Real.log H)^4 by simp]
  field_simp

end OGP.Gain.Long
end

-- LongSigned
noncomputable section
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Ogp06LocalLaw.Bilinear.Dyads for the complementary factor support restriction.
-/

open Finset Filter ASingle OGP.Shift
open DeltaTransfer (Cancellation)
open scoped Classical
namespace OGP.Gain.Long

def supported (H : ℕ) (β : ℕ → ℂ) : Prop :=
  ∀ n, β n ≠ 0 → Real.log H * (2*floorSize H) ≤ n

open private Ogp.typical_split Ogp.good_dilate_dvd from Conjectures.Goldbach.Ogp03IntervalOne.Gcd

structure Fits (A : Family) (η : ℝ) (H : ℕ) (Z : Column) : Prop where
  ready : ∀ h : ℕ, 1 ≤ h → h ∣ H → (h:ℝ) ≤ Real.log H → Ready A η H h Z
  prime : ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ Real.log H → ∀ m, Z.value m ≠ 0 → m.Coprime h

def UniformGain (A : Family) (s : Bool) (η E : ℝ) (k H : ℕ) :=
  ∀ (Y h : ℕ), 1 ≤ h → h ∣ H → (h:ℝ) ≤ Real.log H → 4*Y < H →
    ∀ Z : Column, Fits A η H Z → ∀ β, (∀ n, ‖β n‖ ≤ 1) →
    supported H β →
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
  intro Y h hh hd hb hY Z hz β hβ hs F σ hF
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
    have hsup (n) (hne : avoid (h/g) b n ≠ 0) : 2*floorSize H ≤ n := by
      have hpos : 0 < (g:ℝ) := Nat.cast_pos.mpr hgpos
      have he : β (g*n) ≠ 0 := by intro hu;simp [avoid,b,hu] at hne
      have ht := (Nat.cast_le.mpr (Nat.le_of_dvd hh hgh)).trans hb
      have hu := hs _ he
      rw [Nat.cast_mul] at hu
      apply le_of_mul_le_mul_left _ hpos
      exact (mul_le_mul_of_nonneg_right ht
        (by unfold floorSize DM.Scale.top;positivity)).trans hu
    have hgrid := hc (h/g) (Y/g) Z _ _ _ hdiv hdivH hdB hTH
      (hz.ready _ hdiv hdivH hdB) hbd hsup hcop (Ogp.good_dilate_dvd hF (hgh.trans hd))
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

lemma cancel_negative {A : Family} {η : ℝ} {H k B X h : ℕ}
    (hgain : UniformGain A true η B k H) (hh : 1 ≤ h) (hd : h ∣ H)
    (hb : (h:ℝ) ≤ Real.log H) (hx : 4*(1+X+h) < H)
    {Z : Column} (hz : Fits A η H Z) {β : ℕ → ℂ} (hβ : ∀ n, ‖β n‖ ≤ 1) (hs : supported H β) :
    Cancellation ((indices (-(h:ℤ)) X).filter (Typical η H k))
      (shifted (convSum Z.value β) (-(h:ℤ))) (2*(H/(Real.log H)^B)) := by
  intro f h1 h2 h3
  rw [signed_sum]
  have hu := hgain (X-h) h hh hd hb (by omega) Z hz β hβ hs (awayZero f) f
    (good_test η H ⟨h1,h2,h3⟩)
  rw [Real.rpow_natCast] at hu
  have he : Ioo 0 (X-h+1) = Ico 1 (1+(X-h)) := by ext; simp; omega
  have hpos (n : ℕ) : 0 < n+h := by omega
  simp only [he,Ogp.step,ite_true,awayZero,hpos] at hu
  exact hu.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma cancel_positive {A : Family} {η : ℝ} {H k B X h : ℕ}
    (hgain : UniformGain A false η B k H) (hh : 1 ≤ h) (hd : h ∣ H)
    (hb : (h:ℝ) ≤ Real.log H) (hx : 4*(1+X+h) < H)
    {Z : Column} (hz : Fits A η H Z) {β : ℕ → ℂ} (hβ : ∀ n, ‖β n‖ ≤ 1) (hs : supported H β) :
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
      hgain Y h hh hd hb (by omega) Z hz β hβ hs _ _ (good_test η H ⟨h1,h2,h3⟩)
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
      ∀ Z : Column, Fits A η H Z → ∀ β, (∀ n, ‖β n‖ ≤ 1) → supported H β →
      ∃ i : ℕ, (i = k ∨ i = k') ∧ Cancellation ((indices h X).filter (Typical η H i))
        (shifted (convSum Z.value β) h) (2*((H:ℝ)/(Real.log H)^B)) := by
  obtain ⟨k,_,hp⟩ := remove_common hcol he he1 (Nat.cast_pos.mpr hB) false
  obtain ⟨k',_,hn⟩ := remove_common hcol he he1 (Nat.cast_pos.mpr hB) true
  refine ⟨k,k',?_⟩
  filter_upwards [hp,hn] with H hp hn
  intro X t ht hx hd hl Z hz β hβ hs
  let a := t.natAbs
  have ha : 1 ≤ a := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ht)
  rcases lt_or_gt_of_ne ht with neg|pos
  · have ht' : t = -(a:ℤ) := by unfold a; omega
    refine ⟨k',.inr rfl,?_⟩
    rw [ht']
    exact cancel_negative hn ha hd hl hx hz hβ hs
  · have ht' : t = (a:ℤ) := by unfold a; omega
    refine ⟨k,.inl rfl,?_⟩
    rw [ht']
    exact cancel_positive hp ha hd hl hx hz hβ hs

end OGP.Gain.Long
end

-- PartialEdge
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {P N M U u : ℕ} {D δ E T B : ℝ} {g : ℕ → ℂ} {a : Sound}

lemma prefix_err (hp : 0 < P) (hD : 1 ≤ D) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hm : 0 < M) (hu : M ≤ U) (hb : Real.log U ≤ D/2)
    {n : ℕ} (hn : Real.log n ≤ D/2) :
    |hard (Real.log M) (Real.log U) (Real.log n) -
      Window.cut P D (Real.log M) (Real.log U) (Real.log n)| ≤
      2*tol P D δ + edge δ M n + edge δ U n := by
  have ha := Real.log_natCast_nonneg M
  have h := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hu)
  have hn' := Real.log_natCast_nonneg n
  have hc := global hp (zero_lt_one.trans_le hD) h (by linarith) (Real.log n)
  have ht := tol_nn P D δ
  unfold edge
  split
  · split <;> linarith
  next h1 =>
    split
    · linarith
    next h2 =>
      rw [add_zero,add_zero]
      exact good hp (by linarith) hd (by linarith) ha hb h hn' hn
        (le_of_not_gt h1) (le_of_not_gt h2)

lemma edge_block (hm : 0 < M) (hu : M ≤ U) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hb : 1 ≤ δ*M) :
    ∑ n ∈ block M, edge δ U n ≤ 2*M*(8*δ) := by
  have h := edge_sum (Nat.cast_pos.mpr (hm.trans_le hu)) hd'
    (hb.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hd.le))
    (s:=block M) (fun _ hn => block_pos hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2*M))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr (block_pos hn)),mul_comm (edge ..)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Ioc.mp hn).2) (edge_nn ..)

lemma prefix_cost (hp : 0 < P) (hD : 1 ≤ D) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hm : 0 < M) (hu : M ≤ U) (hu' : U ≤ 2*M) (hb : Real.log (2*M:ℕ) ≤ D/2)
    (hmδ : 1 ≤ δ*M) :
    ∑ n ∈ block M, |hard (Real.log M) (Real.log U) (Real.log n) -
      Window.cut P D (Real.log M) (Real.log U) (Real.log n)| ≤
      M*(2*tol P D δ + 32*δ) := by
  have h := (Real.log_le_log (Nat.cast_pos.mpr (hm.trans_le hu)) (Nat.cast_le.mpr hu')).trans hb
  apply (sum_le_sum fun n hn => prefix_err hp hD hd hd' hm hu h
    ((Real.log_le_log (Nat.cast_pos.mpr (block_pos hn)) (Nat.cast_le.mpr
      (mem_Ioc.mp hn).2)).trans hb)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,block,Nat.card_Ioc,
    show 2*M-M=M by omega]
  refine (add_le_add (add_le_add le_rfl (edge_block hm le_rfl hd hd' hmδ))
    (edge_block hm hu hd hd' hmδ)).trans_eq ?_
  ring
end Sound

end DM
end

-- PrefixScan
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {P N M U u : ℕ} {D δ E T B : ℝ} {g : ℕ → ℂ} {a : Sound}

def lifted (g : ℕ → ℂ) (n : ℕ) := g n * n

lemma lifted_eq {n : ℕ} (hn : 0 < n) (g : ℕ → ℂ) (a : Sound) :
    lifted g n * a.val n / n = g n * a.val n := by
  unfold lifted
  rw [div_eq_iff (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  ring

lemma scan_prefix (hp : 0 < P) (hD : 1 ≤ D) (hm : 0 < M)
    (hu : M ≤ U) (hb : Real.log U ≤ D/2)
    (ht : |a.t| + 16*P ≤ T)
    (h : ∀ w : Sound, w.q = a.q → |w.t| ≤ T → ‖∑ n ∈ block M, g n*w.val n‖ / M ≤ E) :
    ‖scan (block M) (lifted g) a 0
      (approx P D (Real.log M) (Real.log U) (fun _ => 1))‖ ≤ P * (E*M) := by
  have hmu := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hu)
  have hc (t : ℝ) : ‖coeff D (Real.log M) (Real.log U) (fun _ => 1) t‖ ≤ 1 := by
    refine (coeff_norm (zero_lt_one.trans_le hD) hmu t (C:=1) (fun _ _ => by simp)).trans ?_
    rw [div_le_one (by linarith : 0 < D)]
    linarith [Real.log_natCast_nonneg M]
  refine (scan_norm hp (lifted g) (block M) a continuous_const _ _ _ _).trans ?_
  have hq (i) (hi : i ∈ range P) (j) (hj : j ∈ range P) :
      ‖coeff D (Real.log M) (Real.log U) (fun _ => 1) (Window.freq D i j)‖ *
        ‖read (block M) (lifted g) (a.shift (Window.freq D i j))‖ ≤ E*M := by
    refine (mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans ?_
    have h1 := h (a.shift (Window.freq D i j)) rfl
      ((abs_add_le ..).trans ((add_le_add_right (freq_bound (by linarith : 1/2 ≤ D) hi hj) _).trans ht))
    refine le_of_eq_of_le ?_ ((div_le_iff₀ (Nat.cast_pos.mpr hm)).mp h1)
    exact congrArg norm (sum_congr rfl fun _ hn => lifted_eq (block_pos hn) _ _)
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i hi => sum_le_sum (hq i hi))
    (Nat.cast_nonneg _)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,card_range]
  field_simp

lemma prefix_cut (hm : 0 < M) (u : ℕ) {n : ℕ} (hn : n ∈ block M) :
    hard (Real.log M) (Real.log (min (2*M) (max M u):ℕ)) (Real.log n) =
      if n ≤ u then 1 else 0 := by
  have hu : M ≤ min (2*M) (max M u) := by omega
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (block_pos hn)
  have he : n ≤ min (2*M) (max M u) ↔ n ≤ u := by
    obtain ⟨_,_⟩ := mem_Ioc.mp hn
    omega
  simp only [hard,Real.log_lt_log_iff (Nat.cast_pos.mpr hm) hp,
    Real.log_le_log_iff hp (Nat.cast_pos.mpr (hm.trans_le hu)),Nat.cast_lt,Nat.cast_le,
    and_iff_right (mem_Ioc.mp hn).1,he]

lemma prefix_est (hp : 0 < P) (hD : 1 ≤ D) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hm : 0 < M) (hb : Real.log (2*M:ℕ) ≤ D/2) (hmδ : 1 ≤ δ*M)
    (ht : |a.t| + 16*P ≤ T)
    (h : ∀ w : Sound, w.q = a.q → |w.t| ≤ T → ‖∑ n ∈ block M, g n*w.val n‖ / M ≤ E)
    (hg : ∀ n ∈ block M, ‖g n‖ ≤ 1) (u : ℕ) :
    ‖∑ n ∈ block M, (if n ≤ u then g n else 0)*a.val n‖ / M ≤
      2*tol P D δ + 32*δ + P*E := by
  let U := min (2*M) (max M u)
  have hu : M ≤ U := by unfold U;omega
  have hu' : U ≤ 2*M := min_le_left _ _
  have h1 := (Real.log_le_log (Nat.cast_pos.mpr (hm.trans_le hu)) (Nat.cast_le.mpr hu')).trans hb
  have hx := scan_prefix hp hD hm hu h1 ht h
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm),add_mul,mul_assoc (P:ℝ),mul_comm _ (M:ℝ)]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ hx)
  rw [scan,← sum_sub_distrib]
  refine (norm_sum_le ..).trans ((sum_le_sum ?_).trans (prefix_cost hp hD hd hd' hm hu hu' hb hmδ))
  intro n hn
  rw [lifted_eq (block_pos hn),sub_zero,← Window.cut_eq]
  have he : (if n ≤ u then g n else 0)*a.val n =
      g n * a.val n * (hard (Real.log M) (Real.log U) (Real.log n) : ℂ) := by
    rw [prefix_cut hm u hn]
    split <;> simp
  rw [he,← mul_sub,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right (norm_nonneg _) (a.bound n)).trans (hg _ hn))

end Sound

end DM
end

-- DepthChoice
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

lemma diagonal (P : ℕ → ℝ → Prop) (h : ∀ a, 1 ≤ a → ∀ᶠ N in atTop, P N a) :
    ∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧ ∀ᶠ N in atTop, P N (b N) := by
  let b := fun N => Nat.findGreatest (fun m => P N m) N
  refine ⟨fun N => b N,?_,?_⟩
  · refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 ?_)
    intro m
    have hm : (1:ℝ) ≤ ↑(m+1) := by push_cast;linarith
    filter_upwards [eventually_ge_atTop (m+1),h _ hm] with N hN hp
    exact (Nat.le_succ _).trans (Nat.le_findGreatest (P:=fun j => P N j) hN hp)
  filter_upwards [eventually_ge_atTop 1,h ↑(1:ℕ) (by simp)] with N hN hp
  exact Nat.findGreatest_spec (P:=fun j => P N j) hN hp

def fine (b : ℝ) (N M : ℕ) (g : ℕ → ℂ) :=
  ∀ a : Sound, (a.q:ℝ) ≤ pw b N → |a.t| ≤ 2 * (N:ℝ)^2 →
    ‖∑ n ∈ block M, g n * a.val n‖ / M ≤ pw (-b) N

lemma prefix_exp (hb : 1 ≤ b) :
    ∀ᶠ N in atTop,
      2 * Window.tol (num (5*b) N) (length N) (pw (-b) N) + 32*pw (-b) N +
        num (5*b) N*pw (-(10*b)) N ≤ pw (-(b-1)) N := by
  have h1 := (grow_tol length_size b (5*b)).left (by norm_num : (0:ℝ) ≤ 2)
  have h2 := (pw_grow (-b)).left (by norm_num : (0:ℝ) ≤ 32)
  have h3 := (grow_num (show 0 ≤ 5*b by linarith)).mul (pw_grow (-(10*b)))
  apply ((h1.add h2).add h3).le
  simp only [max_lt_iff]
  constructor
  · constructor <;> linarith
  · linarith

lemma fine.initialRange {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (hB : 1 ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ M, middle N M → ∀ g : ℕ → ℂ,
      fine (r N) N M g → (∀ n ∈ block M, ‖g n‖ ≤ 1) →
      ∀ w : Sound, (w.q:ℝ) ≤ pw A N → |w.t| ≤ (N:ℝ)^2 → ∀ u : ℕ,
        ‖∑ n ∈ block M, (if n ≤ u then g n else 0)*w.val n‖ / M ≤ pw (-B) N := by
  let d := B+1
  have hd : 1 ≤ d := by unfold d;linarith
  filter_upwards [prefix_exp hd,tiny_size (show 0 < d by linarith),
    hr.eventually_ge_atTop A,hr.eventually_ge_atTop (10*d),tlog.eventually_ge_atTop 1,
    ll_top.eventually_ge_atTop 0, ((grow_num (show 0 ≤ 5*d by linarith)).left
      (by norm_num : (0:ℝ) ≤ 16)).lt_nat, eventually_ge_atTop 2]
    with N he ht ha hb hl hh hn hN M hm g hg h0 w hq hw u
  have hl' : length N = 16*Real.log N := by rw [length,pw_one (by linarith)]
  have he' := Real.log_le_log (Nat.cast_pos.mpr (by have := hm.pos;omega : 0 < 2*M))
    (Nat.cast_le.mpr hm.upper)
  have h1 : (2:ℝ) ≤ N := by exact_mod_cast hN
  rw [show d-1 = B by unfold d;ring] at he
  refine (prefix_est (num_pos _ _) (by linarith : 1 ≤ length N)
    (pw_pos _ _) ht.1 hm.pos (by linarith) (ht.2 _ hm) (by nlinarith : |w.t| +
    16*num (5*d) N ≤ 2*(N:ℝ)^2) ?_ h0 u).trans he
  intro y hy hy'
  exact (hg y (by rw [hy]; exact hq.trans (pw_mono hh ha)) hy').trans
    (pw_mono hh (neg_le_neg hb))
end Scale

end DM
end
