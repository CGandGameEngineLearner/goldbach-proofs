import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U12
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger013 for the common LinnikFiveUnconditional environment.

/- StrideModel -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model

def steps (X d k h : ℕ) (z : WordSpace (span d X) k) : ZMod X :=
  ↑(∑ i, h*2^(d*(z i).val+1))

lemma steps_lane (X d k : ℕ) (a : J → ℕ) (u : J × ZMod X → ℝ) :
    bundleShift (fun i => steps X d k (a i)) u = lane d k a (fun i x => u (i,x)) := by
  rfl

omit [NeZero N] in
def localPrime (n N : ℕ) (l : (ZMod w)ˣ) (x : Dom n N) :=
  color l x * (P (wheel n.factorial*N) x - omegaW n.factorial x)

omit [NeZero N] in
def localWheel (n N : ℕ) (l : (ZMod w)ˣ) (x : Dom n N) :=
  color l x * omegaW n.factorial x

theorem signal [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i, 0 < a i) (hr : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∃ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) ∧
      2 * R * (∑ i, Model.mass (shift (-(steps (wheel n.factorial*N) d k (a i)))
        (localPrime n N l - localWheel n N l * lane d k a u))) +
        wsize (localWheel n N l) (lane d k a u) ≤ 4.287 + ε := by
  filter_upwards [wide l hd hw hk ha R he] with n hn
  filter_upwards [hn] with N hN
  intro _ ht
  let D := fun i => steps (wheel n.factorial*N) d k (a i)
  have hp : ∀ v ∈ Cube (J × Dom n N) R, profit (localPrime n N l) (localWheel n N l)
      (bundleShift D v) ≤ 4.287 + ε := by
    intro v hv
    have h := hN ht (fun i x => v (i,x)) (fun i x => cube.mp hv (i,x))
    rw [profit,sub_le_iff_le_add,add_right_comm]
    exact h
  have h₀ : ∀ x, 0 ≤ localWheel n N l x := fun x => mul_nonneg (color_nn l x) (scale_nn _ _)
  obtain ⟨v,hv,hv'⟩ := balanced h₀ hr hp
  exact ⟨fun i x => v (i,x),fun i x => cube.mp hv (i,x),hv'⟩


end
end Linnik2.Cubes.Full.Half

end

/- LocalWheelSafe -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

theorem fixed_safe {D : ℕ} (hd : 0 < D) (hm : 0 < m) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, Outside n.factorial S →
    (∀ q ∈ S, q ≤ M^3) → Safe n.factorial M m D S ε := by
  filter_upwards [line_small hd he] with n hn
  filter_upwards [hn,eventually_ge_atTop 1] with M hw hp
  let : NeZero M := ⟨by omega⟩
  intro S hs hS g w b a v
  have h := v.cropped hs (⟨0,hm⟩ : Fin m) (hw _ (cut_out hs M) (cut_bound hs M))
  have hc (t : ℤ) : Wheel.cut M (marks S t) = marks S t := by
    exact filter_true_of_mem fun p hp => hS p (mem_filter.mp hp).1
  simpa only [hc] using h


end
end Linnik2.Cubes.Full.Half

end

/- LocalWheelGrid -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

theorem fixed_control (I : Type*) [DecidableEq I] [Fintype I] {m : ℕ} (hm : 0 < m) {ε : ℝ} (he : 0 < ε) :
    ∃ z₀ : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N] (z : ℕ), z₀ ≤ z → ∀ S : Band, Ready I n M N z S →
    (∀ p ∈ S.support, p ≤ M^3) →
    ∀ A : I → WordSpace M m → ℕ, Words.Frame S n.factorial N A → ∀ t : S.Space,
      volume (Words.shifts N A) (S.tilt t z-1) ≤ ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  let δ := ε / Linnik2.Cubes.budget (Vertex I)
  have hp : 0 < δ := div_pos he (budget_pos _)
  have lim := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨z₀,hz₀,c⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (lim.eventually (eventually_ge_atTop (4/δ)))).exists
  refine ⟨z₀,?_⟩
  filter_upwards [fixed_safe (D:=exponent (Vertex I)) exponent_pos hm hp,eventually_ge_atTop 1,
    lim.eventually (eventually_ge_atTop (48*Shell.price (Vertex I)/min δ 1))] with n a hn b
  have hd : drift (Vertex I) n ≤ min δ 1 := by
    have h := (div_le_iff₀ (lt_min hp zero_lt_one)).mp b
    rw [drift,←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact h.trans_eq (mul_comm _ _)
  filter_upwards [a,eventually_ge_atTop 1] with M ha hl
  have : NeZero M := ⟨by omega⟩
  intro N _ z h S g gs A v t
  have hz : 1 < z := hz₀.trans h
  have e : 4/(z:ℝ) ≤ δ := by
    rw [div_le_iff₀ (show (0:ℝ)<z by positivity),mul_comm δ]
    exact (div_le_iff₀ hp).mp (c.trans (Nat.cast_le.mpr h))
  apply (v.volume_bound hp.le (ha S.support g.outside gs) hn g.outside
    (le_min_iff.mp hd).2 hz g.retains t).trans
  apply (ceiling_le (truncate_limit (by omega) g.depth e) (le_min_iff.mp hd).1).trans
  exact le_of_eq (mul_div_cancel₀ ε (budget_pos _).ne')


end
end Linnik2.Cubes.Full.Half

end

/- LocalWheelExact -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

variable {S : Band}

lemma fixed_divisors (S : Band) (hz : (∏ p, S.num p) ≤ z) :
    divisors S.num z = (univ : Finset S.Idx).powerset := by
  refine filter_true_of_mem fun A hA => le_trans ?_ hz
  exact Nat.le_of_dvd (prod_pos fun p _ => (S.prime p).pos)
    (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hA))

lemma fixed_poly (S : Band) (hz : (∏ p, S.num p) ≤ z) (t u : S.Space) :
    poly S.muler (divisors S.num z) t u =
      if ∀ p, u p ≠ t p then (∏ p, S.muler p) else 0 := by
  rw [fixed_divisors S hz,poly]
  simp only [basis,←prod_one_add]
  split
  · next h =>
    refine prod_congr rfl fun p _ => ?_
    rw [col_off _ (h p)]
    linarith only [S.law.form p]
  · next h =>
    push Not at h
    obtain ⟨p,hp⟩ := h
    exact prod_eq_zero (mem_univ p) (by rw [hp,col_hit (S.law.form p),add_neg_cancel])

omit [NeZero N] in
theorem fixed_tilt (S : Band) (hz : (∏ p, S.num p) ≤ z) (t : S.Space) (x : ZMod N) :
    S.tilt t z x = if ∀ p, sample S.num x p ≠ t p then (∏ p, S.muler p) else 0 := by
  rw [Band.tilt,squareWeight,fixed_poly S hz,fixed_divisors S hz,mass,full_mass S.law]
  split
  · rw [sq,mul_div_cancel_right₀ _ (prod_pos fun p _ => zero_lt_one.trans_le (S.law.lo p)).ne']
  norm_num


end
end Linnik2.Cubes.Full.Half

end

/- LocalWheelSieve -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

variable {X : ℕ}

def smallWheel (y X : ℕ) (x : ZMod X) :=
  if ∀ p ∈ primes y, ¬ p ∣ x.val then Shell.euler (primes y) else 0

omit [NeZero N] in
lemma avoid_equiv (hb : 0 < B) (hy : wheel B ≤ y) (x : ZMod N) :
    (∀ p ∈ primes y, ¬ p ∣ r+wheel B*x.val) ↔
      (wheel B).Coprime r ∧
      ∀ p, sample (band B y).num x p ≠ target B y r p := by
  have e (p : (band B y).Idx) :
      sample (band B y).num x p = target B y r p ↔ (band B y).num p ∣ r+wheel B*x.val :=
    (sample_hit p x).trans (ZMod.natCast_eq_zero_iff ..)
  constructor
  · intro h
    constructor
    · by_contra hn
      obtain ⟨p,hp,hd,hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      have ht := (Nat.le_of_dvd (wheel_pos hb) hd).trans hy
      exact h p (in_primes.mpr ⟨hp,Nat.cast_le.mpr ht⟩) (dvd_add hr (dvd_mul_of_dvd_left hd _))
    intro p hp
    exact h _ (mem_filter.mp p.property).1 ((e p).mp hp)
  rintro ⟨hc,h⟩ p hp hd
  by_cases ha : p ∣ wheel B
  · exact (in_primes.mp hp).1.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left ha hc)
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ha x.val)).mpr hd)
  let j : (band B y).Idx := ⟨p,mem_filter.mpr ⟨hp,ha⟩⟩
  exact h j ((e j).mpr hd)

lemma smallWheel_embed (hb : 0 < B) (hy : wheel B ≤ y)
    (hz : (∏ p, (band B y).num p) ≤ z) (hr : r < wheel B) (x : ZMod N) :
    smallWheel y _ (embed (wheel B) r x) =
      scale B r * (band B y).tilt (target B y r) z x := by
  rw [smallWheel,embed_id hr,fixed_tilt _ hz,euler_band hb hy,scale]
  simp only [avoid_equiv hb hy]
  split_ifs <;> simp_all


end
end Linnik2.Cubes.Full.Half

end

/- LocalWheelFrame -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

def FrameBound (I : Type*) [Fintype I] [DecidableEq I] (B M m y z N C : ℕ) [NeZero N] (ε : ℝ) :=
  ∀ a : I → Fin m → ℕ, Forms B C a → ∀ r : ℕ,
    volume (fun i => Words.leaps B N (a i) : I → WordSpace M m → ZMod N)
      ((band B y).tilt (target B y r) z-1) ≤ ε

lemma range_ok (I : Type*) [Fintype I] (hW : 1 ≤ W) (hB : 0 < B) (C m : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2*N ≤ 2^(span B (W*N)^2) ∧
      Fintype.card I*((m+1)*(C*2^(B*span B (W*N)))) < N := by
  let k := Fintype.card I*((m+1)*C)
  have u := power_fit (W:=W) (k:ℝ) (by norm_num : (0.05:ℝ) < 1)
  filter_upwards [(dilation hW).eventually (span_capacity hB),eventually_ge_atTop 1,u]
    with N h hn h₁
  have hx : 1 ≤ W*N := Nat.mul_pos hW hn
  refine ⟨(Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hW)).trans h,?_⟩
  rw [← mul_assoc (m+1),← mul_assoc]
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [rpow_one] at h₁
  exact (mul_le_mul_of_nonneg_left (span_level hB hx) (Nat.cast_nonneg k)).trans_lt h₁

lemma fixed_big (S : Band) (z₀ : ℕ) :
    ∃ z : ℕ, z₀ ≤ z ∧ (∏ p, S.num p) ≤ z ∧
      (∑ p, log (S.num p)/(S.num p:ℝ)) ≤ log z / 2 := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨z,hz,hp,h⟩ := ((eventually_ge_atTop z₀).and ((eventually_ge_atTop (∏ p, S.num p)).and
    (ht.eventually_ge_atTop ((∑ p, log (S.num p)/(S.num p:ℝ))*2)))).exists
  exact ⟨z,hz,hp,(le_div_iff₀ zero_lt_two).mpr h⟩


end
end Linnik2.Cubes.Full.Half

end

/- LocalWheelAvailable -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

theorem fixed_available (I : Type*) [Fintype I] [DecidableEq I] (hm : 0 < m) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, ∃ z : ℕ, (∏ p, (band n.factorial y).num p) ≤ z ∧
      ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      FrameBound I n.factorial (span n.factorial (wheel n.factorial*N)) m y z N C ε := by
  obtain ⟨z₀,h⟩ := fixed_control I hm he
  filter_upwards [h] with n hn
  intro y
  obtain ⟨z,hz,hprod,hret⟩ := fixed_big (band n.factorial y) z₀
  refine ⟨z,hprod,?_⟩
  intro C
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  have hg := (span_grows hb).comp (dilation hw)
  filter_upwards [hg.eventually hn, hg.eventually_ge_atTop y,range_ok I hw hb C m,
    eventually_ge_atTop (z^(4*Fintype.card (Vertex I)+1)),
    eventually_ge_atTop y] with N hv hy hN h₁ h₂
  intro _ a ha r
  have g : Ready I n (span n.factorial (wheel n.factorial*N)) N z (band n.factorial y) :=
    ⟨band_out _ _,(band_count _ _).trans (h₂.trans ((Nat.le_mul_of_pos_left _ (by decide :
      0 < 2)).trans hN.1)),h₁,hret⟩
  have ht (p : ℕ) (hp : p ∈ (band n.factorial y).support) :
      p ≤ span n.factorial (wheel n.factorial*N)^3 :=
    (top (B:=n.factorial) (y:=y) ⟨p,hp⟩).trans ((le_trans hy
      (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _)))
  exact hv N z hz _ g ht _ (Words.frame y ha hN.2 hN.1) (target _ _ r)


end
end Linnik2.Cubes.Full.Half

end

/- LocalWheelClass -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

theorem short_class [NeZero M] [Nonempty I] [Nonempty J]
    (h : FrameBound I B M m y z N C (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) :
    |𝔼 x : ZMod N, ((band B y).tilt (target B y r) z x-1) *
      ∏ i, batch M B (d i) (u i) (embed (wheel B) r x)| ≤
      R^Fintype.card I * σ := by
  have ev (i : I) (j : J) (k : Fin m) : 2 ∣ d i j k := (hd (fun _ => j)).even i k
  simp only [batch_embed _ _ (ev _),prod_average,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro a _
  exact GridCS.test hs hR (h _ (hd a) r) (fun i => pull r (d i (a i)) (u i))
    (fun i _ => hu i _)

lemma short_global [NeZero (wheel B)] (hb : 0 < B) (hy : wheel B ≤ y)
    (hz : (∏ p, (band B y).num p) ≤ z) (f : ZMod (wheel B*N) → ℝ) (D : ℝ)
    (h : ∀ r : Fin (wheel B),
      |𝔼 x : ZMod N, ((band B y).tilt (target B y r.val) z x-1) * f (embed (wheel B) r.val x)| ≤ D) :
    |𝔼 x, (smallWheel y _ x-omegaW B x) * f x| ≤ D := by
  rw [classes_avg]
  apply (abs_expect_le _ _).trans
  have e : (𝔼 r : Fin (wheel B), scale B r.val * D) = D := by
    rw [←expect_mul,mean_scale hb,one_mul]
  refine le_trans (expect_le_expect ?_) e.le
  intro r _
  simp only [smallWheel_embed hb hy hz r.isLt,omegaW,lift_embed _ r.isLt,←mul_sub_one,mul_assoc,←mul_expect,abs_mul,
    abs_of_nonneg (scale_nn _ _)]
  exact mul_le_mul_of_nonneg_left (h r) (scale_nn _ _)


end
end Linnik2.Cubes.Full.Half

end

/- LocalWheelBatch -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

theorem short_batch [NeZero M] [NeZero (wheel B)] [Nonempty I] [Nonempty J]
    (hb : 0 < B) (hy : wheel B ≤ y) (hz : (∏ p, (band B y).num p) ≤ z)
    (h : FrameBound I B M m y z N C (σ^(2^Fintype.card I))) (hs : 0 ≤ σ) (hR : 0 < R)
    (a : I → J → Fin m → ℕ) (ha : Valid B C a)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R) :
    |𝔼 x, (smallWheel y _ x-omegaW B x) *
      ∏ i, batch M B (a i) (u i) x| ≤ R^Fintype.card I * σ := by
  exact short_global hb hy hz _ _ fun r => short_class h hs hR a ha u hu r.val

theorem short_strides [Nonempty I] (hd : 0 < d) (hm : 0 < m)
    (hs : 0 < σ) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b = n.factorial → ∀ y : ℕ, wheel n.factorial ≤ y →
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ a : I → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
    |𝔼 x, (smallWheel y _ x-omegaW n.factorial x) *
      ∏ i, strides (strideDepth b n N) d m (a i) (u i) x| ≤ R^Fintype.card I * σ := by
  filter_upwards [fixed_available I hm (pow_pos hs (2^Fintype.card I))] with n hn
  intro b he y hy
  obtain ⟨z,hz,h⟩ := hn y
  have hb := Nat.factorial_pos n
  have hp : 0 < d*b := he.symm ▸ hb
  let : NeZero b := ⟨(Nat.pos_of_mul_pos_left hp).ne'⟩
  have hg := (span_grows hb).comp (dilation (wheel_pos hb))
  filter_upwards [h (n*2^n.factorial),hg.eventually_ge_atTop 1] with N hN hp'
  intro _ a ha hc u hu
  let : NeZero (span n.factorial (wheel n.factorial*N)) := ⟨(show 0 < _ from hp').ne'⟩
  simp only [strideDepth,split_stride,he]
  exact short_batch hb hy hz hN hs.le hR _ (valid_stride hd he a ha hc) u hu


end
end Linnik2.Cubes.Full.Half

end

/- LocalWheelProd -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

omit [Fintype I] in
lemma short_gap (s : Finset I) (a b : I → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (h : ∀ i, |a i-b i| ≤ ε) :
    |(∏ i ∈ s, a i)-(∏ i ∈ s, b i)| ≤ (s.card:ℝ)*ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s he ih =>
    rw [prod_insert he,prod_insert he,card_insert_of_notMem he,Nat.cast_add,Nat.cast_one, add_mul,one_mul]
    apply (abs_sub_le _ (a i * (∏ j ∈ s, b j)) _).trans
    rw [←mul_sub,←sub_mul,abs_mul,abs_mul,abs_prod]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans ih)
      ((mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _)
        (fun j _ => hb j))).trans (h i))

lemma short_cap (B y N : ℕ) [NeZero N] (x : ZMod (wheel B*N)) :
    |smallWheel y _ x - omegaW B x| ≤
      |Shell.euler (primes y)| + residueMass B := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · unfold smallWheel
    split
    · exact le_rfl
    rw [abs_zero];exact abs_nonneg _
  have h : 0 ≤ omegaW B x := scale_nn _ _
  rw [abs_of_nonneg h]
  exact omegaW_cap _ _


end
end Linnik2.Cubes.Full.Half

end

/- LocalWheelClose -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

theorem short_limit [Nonempty I] (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, wheel n.factorial ≤ y →
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ a : I → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    |𝔼 x, (smallWheel y _ x-omegaW n.factorial x) *
      ∏ i, strideTest (wheel n.factorial*N) d k (a i) (u i) x| ≤ ε := by
  filter_upwards [short_strides (I:=I) hd hk (half_pos he) zero_lt_one,
    eventually_ge_atTop d] with n hn h₀
  obtain ⟨b,hb'⟩ := Nat.dvd_factorial hd h₀
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (hb' ▸ Nat.factorial_pos n : 0 < d*b)
  intro y hy
  let C := |Shell.euler (primes y)| + residueMass n.factorial
  have hC : 0 < C := add_pos_of_nonneg_of_pos (abs_nonneg _) (zero_lt_one.trans_le (residue_ge _))
  let δ := ε/2/(C*Fintype.card I)
  have hδ : 0 < δ := by unfold δ; positivity
  have hx := close_strides k hd hpos hδ
  rw [←hb'] at hx
  have hb := Nat.factorial_pos n
  filter_upwards [hn b hb'.symm y hy,(dilation (wheel_pos hb)).eventually hx] with N hN hX
  intro _ a ha hc u hu
  have hh : 0 < strideDepth b n N := Nat.mul_pos hX.1 hpos
  let : NeZero (strideDepth b n N) := ⟨hh.ne'⟩
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  have hu' := hN a ha hc u hu
  rw [one_pow,one_mul] at hu'
  refine le_trans (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ?_))
    (show ε/2 + _ ≤ ε from (add_le_add le_rfl hu').trans_eq (add_halves ε))
  rw [←expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  refine expect_le univ_nonempty fun x _ => ?_
  rw [←mul_sub,abs_mul]
  have hq := short_gap univ _ _ (fun i => strideTest_bound (d:=d) k (a i) (hu i) x)
    (fun i => strides_bound (M:=strideDepth b n N) d k (a i) (hu i) x)
    (fun i => hX.2.2 (a i) (u i) (hu i) x)
  rw [card_univ] at hq
  refine (mul_le_mul (short_cap _ _ _ x) hq (abs_nonneg _) hC.le).trans_eq ?_
  exact (mul_assoc C _ _).symm.trans (mul_div_cancel₀ _ (by positivity))


end
end Linnik2.Cubes.Full.Half

end

/- LocalWheelRaw -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

def wheelRaw (n X : ℕ) (x : ZMod X) := scale n.factorial x.val

omit [NeZero N] in
lemma wheelRaw_eq (x : Dom n N) : wheelRaw n _ x = omegaW n.factorial x := by
  simp only [wheelRaw,omegaW,lift,scale,copp]

lemma wheel_chain (h : n ≤ m) : wheel n.factorial ∣ wheel m.factorial :=
  Nat.mul_dvd_mul_left _ (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.factorial_dvd_factorial h))

lemma eventually_quotient {P : ℕ → Prop} (h : ∀ᶠ N : ℕ in atTop, P (W*N)) :
    ∀ᶠ X : ℕ in atTop, W ∣ X → P X := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (W*N+1)] with X hX
  rintro ⟨m,rfl⟩
  exact hN m (le_of_not_ge fun g => (Nat.not_succ_le_self _)
    (hX.trans (Nat.mul_le_mul_left W g)))

theorem short_raw [Nonempty I] (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, wheel n.factorial ≤ y →
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
    ∀ a : I → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
    ∀ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
    |𝔼 x, (smallWheel y X x-wheelRaw n X x) *
      ∏ i, strideTest X d k (a i) (u i) x| ≤ ε := by
  filter_upwards [short_limit (I:=I) hd hk he] with n hn
  intro y hy
  suffices h : ∀ᶠ X : ℕ in atTop, wheel n.factorial ∣ X →
      ∀ [NeZero X], ∀ a : I → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
      ∀ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
      |𝔼 x, (smallWheel y X x-wheelRaw n X x) * ∏ i, strideTest X d k (a i) (u i) x| ≤ ε from
    h.mono fun _ hh _ hX => hh hX
  apply eventually_quotient
  filter_upwards [hn y hy,eventually_ge_atTop 1] with N hN hp
  let : NeZero N := ⟨by omega⟩
  intro _ a ha hc u hu
  simp only [wheelRaw_eq]
  exact hN a ha hc u hu


end
end Linnik2.Cubes.Full.Half

end

/- LocalWheelChange -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

theorem change_wheel [Nonempty I] (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel m.factorial ∣ X → ∀ a : I → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
    ∀ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
    |𝔼 x, (wheelRaw m X x-wheelRaw n X x) *
      ∏ i, strideTest X d k (a i) (u i) x| ≤ ε := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (short_raw (I:=I) hd hk (half_pos he))
  filter_upwards [eventually_ge_atTop K] with n hn
  intro m hm
  have hy := Nat.le_of_dvd (wheel_pos (Nat.factorial_pos m)) (wheel_chain hm)
  filter_upwards [hK n hn _ hy,hK m (hn.trans hm) _ le_rfl] with X h₁ h₂
  intro _ hx a ha hc u hu
  have h₃ := h₁ ((wheel_chain hm).trans hx) a ha hc u hu
  have h₄ := h₂ hx a ha (fun i => (hc i).trans hm) u hu
  simp only [sub_mul,expect_sub_distrib] at h₃ h₄ ⊢
  rw [abs_sub_comm] at h₄
  exact (abs_sub_le _ _ _).trans ((add_le_add h₄ h₃).trans_eq (add_halves _))

theorem change_two (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel m.factorial ∣ X → ∀ f g : ZMod X → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |𝔼 x, (wheelRaw m X x-wheelRaw n X x) *
      (strideTest X d 1 h f x * strideTest X d 1 h g x)| ≤ ε := by
  filter_upwards [change_wheel (I:=Bool) hd zero_lt_one he,eventually_ge_atTop h] with n hn h₀
  intro m hm
  filter_upwards [hn m hm] with X hX
  intro _ hx f g hf hg
  let z := fun i : Bool => if i then f else g
  have hz : ∀ i x, |z i x| ≤ 1 := by intro i x;unfold z;split;exact hf x;exact hg x
  simpa only [Fintype.prod_bool,z,↓reduceIte,Bool.false_eq_true] using
    hX hx (fun _ => h) (fun _ => hh) (fun _ => h₀) z hz


end
end Linnik2.Cubes.Full.Half

end

/- OmniTest -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}

def probeList (M d : ℕ) (a : Fin k → ℕ) (u : ZMod X → ℝ) (x : ZMod X) :=
  𝔼 v : WordSpace M k, u (x + ((∑ i, a i*2^(d*(v i).val+1) : ℕ):ZMod X))

lemma as_travel (M d : ℕ) (a : Fin k → ℕ) (u : ZMod X → ℝ) :
    probeList M d a u = jumpMean (travel (m:=M) d a) u := by
  funext x
  rw [probeList,jumpMean]
  refine expect_congr rfl fun v _ => ?_
  congr 1
  have he : (∑ i, a i*2^(d*(v i).val+1)) = Mixed.value d a v * 2 := by
    simp only [Mixed.value,Mixed.fee,pow_succ,mul_assoc,sum_mul]
  rw [he,travel]
  push_cast
  ring

lemma list_cap [NeZero M] (d : ℕ) (a : Fin k → ℕ) (hf : ∀ x, |f x| ≤ R) (x : ZMod X) :
    |probeList M d a f x| ≤ R :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hf _)

variable {b : Fin k → ℕ}

theorem list_orthogonal (hd : 0 < d) (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, charge B X x * probeList (span d X) d b g x| ≤ ε*R := by
  have hh : 0 < ε/10 := by positivity
  obtain ⟨u,hu,h⟩ := approx_charge hh
  obtain ⟨K,hk⟩ := travel_blend hu hd hk hterms hh
  refine ⟨K,?_⟩
  intro B hb
  filter_upwards [h B hb,hk,(span_grows hd).eventually_ge_atTop 1] with X hX h₀ h₁
  intro _ T g R ht hK h₂ hR hg
  let : NeZero (span d X) := ⟨by omega⟩
  refine (mean_error hR (list_cap (M:=span d X) d b hg) hX.2.2).trans ?_
  rw [as_travel]
  simp only [mul_assoc (rateX B X),←mul_expect,abs_mul,abs_of_nonneg hX.1]
  exact (add_le_add le_rfl (mul_le_mul hX.2.1 (h₀ ht hK h₂ hR hg) (abs_nonneg _)
    (by norm_num))).trans_eq (by ring)


end
end Linnik2.Cubes.Full.Half

end

/- OmniGap -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}

lemma probe_succ (M d : ℕ) (a : Fin (k+1) → ℕ) (f : ZMod X → ℝ) :
    probeList M d a f = probeList M d (fun i => a i.succ) (singleStep M d (a 0) f) := by
  funext x
  rw [probeList,mean_lead,probeList]
  refine expect_congr rfl fun v _ => ?_
  refine expect_congr rfl fun i _ => ?_
  simp only [lead,Fin.sum_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,Nat.cast_add]
  rw [add_comm (↑(a 0*2^(d*i.val+1):ℕ) : ZMod X),←add_assoc]

lemma probe_change [NeZero M] (a : Fin k → ℕ) (hfg : ∀ x, |f x-g x| ≤ ε) (x : ZMod X) :
    |probeList M d a f x - probeList M d a g x| ≤ ε := by
  rw [probeList,probeList,←expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hfg _)

lemma probe_delta [NeZero M] [NeZero m] (a : Fin k → ℕ) (hf : ∀ i, |f i| ≤ R)
    (hm : m ≤ M) (ha : 2 * (↑(M-m:ℕ):ℝ) * R ≤ ε * M) (x : ZMod X) :
    |probeList M d a f x - probeList m d a f x| ≤ k*ε := by
  induction k generalizing f with
  | zero => simp only [probeList,Finset.univ_eq_empty,Finset.sum_empty, Nat.cast_zero,add_zero,
      expect_const univ_nonempty,sub_self,abs_zero,zero_mul,le_refl]
  | succ k ih =>
    have h₁ (y : ZMod X) : |singleStep M d (a 0) f y - singleStep m d (a 0) f y| ≤ ε :=
      prefix_delta (fun i => f (y+((a 0 * 2^(d*i+1) : ℕ):ZMod X))) (fun _ => hf _) hm ha
    rw [probe_succ,probe_succ]
    exact (abs_sub_le _ (probeList m d (fun i => a i.succ) (singleStep M d (a 0) f) x) _).trans
      ((add_le_add (ih _ (single_bound d _ hf)) (probe_change _ h₁ x)).trans_eq
        (by rw [Nat.cast_succ,add_mul,one_mul]))


end
end Linnik2.Cubes.Full.Half

end

/- OmniSplit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}

def multiLabels (d : ℕ) (h : Fin m → ℕ) (z : WordSpace b m) (i : Fin m) :=
  h i * 2^(d*(z i).val+1)

lemma multi_label_id (d : ℕ) (h : Fin m → ℕ) (j : WordSpace b m) (l : WordSpace M m) :
    ∑ i, h i*2^(d*(bundle b M m (j,l) i).val+1) =
      Mixed.value (d*b) (multiLabels d h j) l := by
  apply sum_congr rfl
  intro i _
  rw [bundle_at,Mixed.fee,multiLabels,mul_add,←mul_assoc d b,add_right_comm _ (d*b*_),
    pow_add,mul_assoc (h i)]

theorem split_multi (M d b k : ℕ) (h : Fin k → ℕ) (u : ZMod X → ℝ) (x : ZMod X) :
    probeList (M*b) d h u x = batch M (d*b) (multiLabels (b:=b) (m:=k) d h) u x := by
  rw [probeList,interleave]
  simp only [batch,multi_label_id]

omit [Fintype I] [DecidableEq I] in
lemma valid_multi (hd : 0 < d) (he : d*b = n.factorial) (a : I → Fin m → ℕ)
    (ha : ∀ i j, 0 < a i j) (hu : ∀ i j, a i j ≤ n) :
    Valid n.factorial (n*2^n.factorial)
      (fun i => multiLabels (b:=b) (m:=m) d (a i)) := by
  intro z
  refine ⟨fun i j => Nat.mul_pos (ha i j) (by positivity),fun i j => ?_,
    fun i j => dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _,?_⟩
  · exact Nat.mul_le_mul (hu i j) (Nat.pow_le_pow_right (by decide)
      (show d*(z i j).val < n.factorial by rw [←he];exact Nat.mul_lt_mul_of_pos_left (z i j).isLt hd))
  intro i j q hq h'
  rcases hq.dvd_mul.mp h' with g|g
  · exact wheel_dvd hq ((Nat.le_of_dvd (ha i j) g).trans (hu i j))
  exact dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow g) _


end
end Linnik2.Cubes.Full.Half

end

/- OmniRound -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}

def fullTest (X d : ℕ) (h : Fin k → ℕ) (f : ZMod X → ℝ) := probeList (span d X) d h f

lemma close_probe (k : ℕ) (hd : 0 < d) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 0 < span (d*b) X ∧ 0 < span d X ∧
      ∀ (h : Fin k → ℕ) (f : ZMod X → ℝ), (∀ x, |f x| ≤ 1) → ∀ x,
      |fullTest X d h f x - probeList (span (d*b) X*b) d h f x| ≤ ε := by
  let δ := ε/((k:ℝ)+1)
  have hδ : 0 < δ := by unfold δ;positivity
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (span_grows hd)
  filter_upwards [(span_grows (Nat.mul_pos hd hb)).eventually_ge_atTop 1,
    (span_grows hd).eventually_ge_atTop 1,ht.eventually_ge_atTop (2*b/δ)]
    with X ha hm hc
  refine ⟨ha,hm,?_⟩
  intro h f hf x
  let : NeZero (span (d*b) X*b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨hu,hl⟩ := stride_compare hd hb X
  have hv : 2 * (↑(span d X-span (d*b) X*b:ℕ):ℝ)*1 ≤ δ*(span d X:ℝ) := by
    have e : 2*(b:ℝ) ≤ (span d X:ℝ)*δ := (div_le_iff₀ hδ).mp hc
    rw [mul_one,mul_comm δ]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) zero_le_two).trans e
  refine (probe_delta h hf hu hv x).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)

lemma fullTest_bound [NeZero (span d X)] (h : Fin k → ℕ) (hf : ∀ x, |f x| ≤ R) (x : ZMod X) :
    |fullTest X d h f x| ≤ R := list_cap _ _ hf _


end
end Linnik2.Cubes.Full.Half

end

/- OmniTests -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}

theorem two_multi (hd : 0 < d) (hm : 16384 < m) (hs : 0 < σ) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b = n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : Bool → Fin m → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : Bool → ZMod (wheel n.factorial*N) → ℝ, (∀ i x, |u i x| ≤ R) →
    ∀ v : ℕ → ℝ, (∀ r < wheel n.factorial, |v r| ≤ 1) →
    |𝔼 x, (sharp n.factorial (cutoffX n N) x-omegaW n.factorial x) * (v (x.val % wheel n.factorial) *
      ∏ i, probeList (strideDepth b n N) d (a i) (u i) x)| ≤ R^2 * σ := by
  have e : 2*exponent (Vertex Bool) < m := deep_count.trans_lt hm
  filter_upwards [strong Bool e (pow_pos hs (2^Fintype.card Bool))] with n h
  intro b he
  have hp : 0 < d*b := he.symm ▸ Nat.factorial_pos n
  let : NeZero b := ⟨(Nat.pos_of_mul_pos_left hp).ne'⟩
  obtain ⟨M₀,y₀,hh⟩ := h
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  have hl := dilation hw
  filter_upwards [fits hw hb (n*2^n.factorial) m,
    hl.eventually ((span_grows hb).eventually_ge_atTop M₀),
    hl.eventually (smooth_grows.eventually_ge_atTop y₀)] with N hN h₁ h₂
  intro _ a ha hc u hu v hv
  simp only [strideDepth,split_multi,he]
  exact period_test hb (hh _ h₁ _ h₂) hs.le hR hN _ (valid_multi hd he a ha hc) u hu v hv


end
end Linnik2.Cubes.Full.Half

end

/- HyGlobal -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

def rebase (B : ℕ) (V : ℕ → ZMod N → ℝ) : ZMod (wheel B*N) → ℝ :=
  lift (wheel B) (fun r x => scale B r * V r x)

variable {V : ℕ → ZMod N → ℝ}

theorem wide_one [Nonempty I] (h : Words.Covers I B M m N V (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Fintype.card I*((m+1)*(C*2^(B*M))) < N)
    (d : I → Fin m → ℕ) (hd : Forms B C d)
    (u : I → ZMod N → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) :
    |𝔼 x : ZMod N, (V r x-1) * ∏ i, probe M m B (d i) (u i) x| ≤
      R^Fintype.card I * σ := by
  have : NeZero M := ⟨by have := h.1; omega⟩
  exact GridCS.test hs hR (h.2 C d hd g r) u hu

theorem wide_many [Nonempty I] [Nonempty J]
    (h : Words.Covers I B M m N V (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Fintype.card I*((m+1)*(C*2^(B*M))) < N)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) :
    |𝔼 x : ZMod N, (V r x-1) *
      ∏ i, batch M B (d i) (u i) (embed (wheel B) r x)| ≤
      R^Fintype.card I * σ := by
  have ev (i : I) (j : J) (k : Fin m) : 2 ∣ d i j k := (hd (fun _ => j)).even i k
  simp only [batch_embed _ _ (ev _),prod_average,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro z _
  exact wide_one h hs hR g _ (hd z) (fun i => pull r (d i (z i)) (u i))
    (fun i _ => hu i _) r

lemma wide_global [NeZero (wheel B)] (hb : 0 < B) (f : ZMod (wheel B*N) → ℝ) (D : ℝ)
    (h : ∀ r : Fin (wheel B),
      |𝔼 x : ZMod N, (V r.val x-1) * f (embed (wheel B) r.val x)| ≤ D) :
    |𝔼 x, (rebase B V x-omegaW B x) * f x| ≤ D := by
  rw [classes_avg]
  apply (abs_expect_le _ _).trans
  have e : (𝔼 r : Fin (wheel B), scale B r.val * D) = D := by
    rw [←expect_mul,mean_scale hb,one_mul]
  refine le_trans (expect_le_expect ?_) e.le
  intro r _
  simp only [rebase,omegaW,lift_embed _ r.isLt,←mul_sub_one,mul_assoc,←mul_expect,abs_mul,
    abs_of_nonneg (scale_nn _ _)]
  exact mul_le_mul_of_nonneg_left (h r) (scale_nn _ _)

variable [NeZero (wheel B)] [Nonempty I] [Nonempty J]

theorem wide_test (hb : 0 < B)
    (h : Words.Covers I B M m N V (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Fintype.card I*((m+1)*(C*2^(B*M))) < N)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R)
    (v : ℕ → ℝ) (hv : ∀ r < wheel B, |v r| ≤ 1) :
    |𝔼 x, (rebase B V x-omegaW B x) * (v (x.val % wheel B) *
      ∏ i, batch M B (d i) (u i) x)| ≤ R^Fintype.card I * σ := by
  apply wide_global hb
  intro r
  simp only [embed_id r.isLt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt,
    mul_left_comm _ (v _),←mul_expect,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv _ r.isLt)).trans
    (wide_many h hs hR g d hd u hu r.val)


end
end Linnik2.Cubes.Full.Half

end

/- PanelAugment -/
section
namespace Linnik2.GridCS
open Finset Function Model
open scoped BigOperators
noncomputable section

variable {I J G : Type*} [Fintype I] [DecidableEq I]
variable [AddCommGroup G]


def extend {K : Type*} (b : K) (a : I → K) (i : Option I) : K :=
  Option.casesOn i b a

lemma layer_offset (a : I → J → G) (b : J → G) (x : G) (S : Finset I)
    (v z : I → J) (t u : J) :
    x - offset (extend b a) (mix (S.image some) (extend t z) (extend u v)) =
      x - b t - offset a (mix S z v) := by
  simp [offset,Fintype.sum_option,mix,extend,sub_add_eq_sub_sub]

lemma extra_offset (a : I → J → G) (b : J → G) (x : G) (S : Finset I)
    (v z : I → J) (t u : J) :
    x - offset (extend b a) (mix (insert none (S.image some)) (extend t z) (extend u v)) =
      x - b u - offset a (mix S z v) := by
  simp [offset,Fintype.sum_option,mix,extend,sub_add_eq_sub_sub]

def germ (w : G → ℝ) (δ : G) (x : G) := w x*w (x+δ)

lemma full_layers (a : I → J → G) (b : J → G) (x : G) (w : G → ℝ)
    (v z : I → J) (t u : J) :
    corners univ (fun y => w (x-offset (extend b a) y)) (extend t z) (extend u v) =
      corners univ (fun y => germ w (b t-b u) (x-b t-offset a y)) z v := by
  have eq : (univ : Finset (Option I)) = insert none (univ.image some) := by
    ext i
    cases i <;> simp
  rw [corners,eq,prod_powerset_insert (by simp),powerset_image,
    prod_image (image_injective (Option.some_injective I)).injOn,
    prod_image (image_injective (Option.some_injective I)).injOn,corners,←prod_mul_distrib]
  refine prod_congr rfl fun S _ => ?_
  rw [layer_offset,extra_offset,germ]
  congr 2
  abel


end
end Linnik2.GridCS

end

/- PanelVolume -/
section
namespace Linnik2.GridCS
open Finset Function Model
open scoped BigOperators
noncomputable section

variable {I J G : Type*} [Fintype I] [DecidableEq I]
variable [Fintype J] [AddCommGroup G]


lemma expect_extend (v : (Option I → J) → ℝ) :
    (𝔼 a, v a) = 𝔼 t, 𝔼 z : I → J, v (extend t z) := by
  rw [←expect_product (f:=fun p : J × (I → J) => v (extend p.1 p.2)),univ_product_univ]
  exact Fintype.expect_equiv (Equiv.piOptionEquivProd (β:=fun _ => J)) _ _
    fun w => congrArg v (funext fun i => by cases i <;> rfl)

variable [Fintype G]

lemma joined_volume (a : I → J → G) (b : J → G) (w : G → ℝ) :
    volume (extend b a) w = 𝔼 u, 𝔼 t, volume a (germ w (b t-b u)) := by
  simp only [volume,expect_extend,full_layers]
  rw [expect_comm]
  refine expect_congr rfl fun u _ => ?_
  rw [expect_comm]
  conv_lhs =>
    arg 2
    ext v
    rw [expect_comm]
  rw [expect_comm]
  refine expect_congr rfl fun t _ => ?_
  rw [expect_comm]
  simp only [sub_eq_add_neg]
  exact mean_shift (-(b t)) (fun x => 𝔼 v, 𝔼 z, corners univ
    (fun y => germ w (b t + -b u) (x + -offset a y)) z v)


end
end Linnik2.GridCS

end

/- PanelLimit -/
section
namespace Linnik2.GridCS
open Finset Function Model
open scoped BigOperators
noncomputable section

variable {I J G : Type*} [Fintype I] [DecidableEq I]
variable [Fintype J] [AddCommGroup G]


variable [Fintype G] [Nonempty J] [Nonempty I]

def splitCredit (σ : ℝ) (n : ℕ) (x : ℝ) := σ + x / (σ^(2^n-1))

lemma split_le {σ x : ℝ} (hp : 0 < σ) (n : ℕ) (hx : 0 ≤ x) :
    0 ≤ splitCredit σ n x ∧ x ≤ (splitCredit σ n x)^(2^n) := by
  have ha : 0 ≤ x / σ ^ (2 ^ n - 1) := by positivity
  have hb : σ ≤ splitCredit σ n x := le_add_of_nonneg_right ha
  have hc : 0 < splitCredit σ n x := hp.trans_le hb
  refine ⟨hc.le,?_⟩
  have he : 0 < 2^n := by positivity
  rw [←Nat.sub_add_cancel he,pow_succ]
  have hd : x / σ ^ (2 ^ n - 1) ≤ splitCredit σ n x := le_add_of_nonneg_left hp.le
  exact ((div_le_iff₀' (by positivity)).mp hd).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le hb _) hc.le)

lemma vol_nn (a : I → J → G) (w : G → ℝ) :
    0 ≤ volume a w := by
  have he : Even ((2 : ℕ)^Fintype.card I) :=
    even_two.pow_of_ne_zero Fintype.card_ne_zero
  exact (he.pow_nonneg _).trans (test_one a w (fun _ _ => 1) (fun _ _ => abs_one.le))

def priceAt (a : I → J → G) (σ : ℝ) (w : G → ℝ) :=
  splitCredit σ (Fintype.card I) (volume a w)

lemma price_neutral {σ : ℝ} (hs : 0 < σ) (a : I → J → G) (w : G → ℝ) :
    0 ≤ priceAt a σ w ∧
    ∀ u : I → G → ℝ, (∀ i x, |u i x| ≤ 1) →
    |𝔼 x, w x * ∏ i, shift (a i) (u i) x| ≤ priceAt a σ w := by
  obtain ⟨hp,hq⟩ := split_le hs _ (vol_nn a w)
  exact ⟨hp,root hp hq⟩

omit [Nonempty I] in
lemma price_product {σ : ℝ} (hs : 0 < σ) (a : I → J → G) (b : J → G) (w : G → ℝ)
    (hc : volume (extend b a) w ≤ σ ^ (2^Fintype.card I)) :
    (𝔼 u, 𝔼 t, priceAt a σ (germ w (b t-b u))) ≤ 2*σ := by
  rw [joined_volume] at hc
  simp only [priceAt,splitCredit,expect_add_distrib,expect_const univ_nonempty,div_eq_mul_inv,
    ←expect_mul]
  rw [two_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
  have he : 0 < 2^Fintype.card I := by positivity
  rw [←div_eq_mul_inv,div_eq_iff (by positivity),←pow_succ',Nat.sub_add_cancel he]


end
end Linnik2.GridCS

end

/- RailCost -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}


variable {V : ℕ → ZMod N → ℝ} {b : Fin m → ℕ}
variable {d : I → J → Fin m → ℕ}

def coupled (B : ℕ) (V : ℕ → ZMod N → ℝ) (δ : ZMod N) :=
  rebase B (fun r => germ (V r-1) δ)

def panelCost (M B : ℕ) (d : I → J → Fin m → ℕ) (V : ℕ → ZMod N → ℝ)
    (σ : ℝ) (δ : ZMod N) :=
  𝔼 r : Fin (wheel B), scale B r.val * 𝔼 z : I → J, priceAt
    (fun i => leaps B N (d i (z i)) : I → WordSpace M m → ZMod N) σ
    (germ (V r.val-1) δ)

variable [NeZero M] [Nonempty I]

lemma panelCost_nn (hs : 0 < σ) (δ : ZMod N) :
    0 ≤ panelCost M B d V σ δ :=
  expect_nonneg fun _ _ => mul_nonneg (scale_nn ..) (expect_nonneg fun _ _ =>
    (price_neutral hs _ _).1)

theorem panel_many (hs : 0 < σ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ 1) (r : ℕ) (δ : ZMod N) :
    |𝔼 x : ZMod N, germ (V r-1) δ x *
      ∏ i, batch M B (d i) (u i) (embed (wheel B) r x)| ≤
    𝔼 z : I → J, priceAt (fun i => leaps B N (d i (z i)) : I → WordSpace M m → ZMod N) σ
      (germ (V r-1) δ) := by
  have ev (i : I) (j : J) (k : Fin m) : 2 ∣ d i j k := (hd (fun _ => j)).even i k
  simp only [batch_embed _ _ (ev _),prod_average,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le_expect fun z _ => ?_)
  exact (price_neutral hs _ _).2 (fun i => pull r (d i (z i)) (u i)) (fun i _ => hu i _)

variable [NeZero (wheel B)]

theorem panel_trial (hs : 0 < σ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ 1)
    (v : ℕ → ℝ) (hv : ∀ r < wheel B, |v r| ≤ 1) (δ : ZMod N) :
    |𝔼 x, coupled B V δ x * (v (x.val % wheel B) *
      ∏ i, batch M B (d i) (u i) x)| ≤ panelCost M B d V σ δ := by
  rw [classes_avg]
  refine (abs_expect_le ..).trans (expect_le_expect fun r _ => ?_)
  simp only [coupled,rebase,lift_embed _ r.isLt,embed_id r.isLt,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt r.isLt,mul_assoc,mul_left_comm _ (v _),←mul_expect,abs_mul,
    abs_of_nonneg (scale_nn _ _)]
  rw [mul_left_comm |v r.val|]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) (hv _ r.isLt)).trans
      (panel_many (M:=M) (V:=V) hs hd u hu r.val δ)) (scale_nn ..)


end
end Linnik2.Cubes.Full.Half

end

/- RailBudget -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}


variable {V : ℕ → ZMod N → ℝ} {b : Fin m → ℕ}
variable {d : I → J → Fin m → ℕ}


abbrev Twins (M m : ℕ) := WordSpace M m × WordSpace M m

def spacing (B : ℕ) (b : Fin m → ℕ) (v : Twins M m) : ZMod N :=
  leaps B N b v.2 - leaps B N b v.1

variable [NeZero M] [Nonempty J]

omit [NeZero M] [NeZero N] [Nonempty J] [DecidableEq I] [Fintype I] in
lemma leaps_more (b : Fin m → ℕ) (a : I → Fin m → ℕ) :
    GridCS.extend (leaps B N b) (fun i => leaps B N (a i)) =
      (fun i => leaps B N (GridCS.extend b a i) : Option I → WordSpace M m → ZMod N) :=
  funext fun i => by cases i <;> rfl

theorem panel_mean (hb : 0 < B) (hs : 0 < σ)
    (hc : Covers (Option I) B M m N V (σ ^ (2^Fintype.card I)))
    (hg : Fintype.card (Option I)*((m+1)*(C*2^(B*M))) < N)
    (hd : ∀ z : I → J, Forms B C (GridCS.extend b fun i => d i (z i))) :
    (𝔼 v : Twins M m, panelCost M B d V σ (spacing B b v)) ≤ 2*σ := by
  have h (r : ℕ) (z : I → J) :
      (𝔼 v : Twins M m, priceAt
        (fun i => leaps B N (d i (z i)) : I → WordSpace M m → ZMod N) σ
        (germ (V r-1) (spacing B b v))) ≤ 2*σ := by
    rw [←univ_product_univ,expect_product]
    apply price_product hs
    rw [leaps_more]
    exact hc.2 C _ (hd z) hg r
  unfold panelCost
  rw [expect_comm]
  have he : (𝔼 r : Fin (wheel B), scale B r.val * (2*σ)) = 2*σ := by
    rw [←expect_mul,mean_scale hb,one_mul]
  refine (expect_le_expect ?_).trans_eq he
  intro i _
  rw [←mul_expect,expect_comm]
  exact mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun z _ => h i.val z) (scale_nn ..)


end
end Linnik2.Cubes.Full.Half

end

/- OmniPair -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}

theorem duo_probe (hd : 0 < d) (hk : 16384 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b = n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ h j : Fin k → ℕ,
    (∀ t, 0 < h t) → (∀ t, h t ≤ n) → (∀ t, 0 < j t) → (∀ t, j t ≤ n) → ∀ f g : Dom n N → ℝ,
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |𝔼 x, fluct n.factorial N x * (probeList (strideDepth b n N) d h f x *
      probeList (strideDepth b n N) d j g x)| ≤ ε := by
  filter_upwards [two_multi hd hk he zero_lt_one] with n hn
  intro b hb
  filter_upwards [hn b hb] with N hN
  intro _ h j hh ha hj hb f g hf hg
  let a := fun i : Bool => if i then j else h
  let z := fun i : Bool => if i then g else f
  have h₁ : ∀ i t, 0 < a i t := by intro i;unfold a;split;exact hj;exact hh
  have h₂ : ∀ i t, a i t ≤ n := by intro i;unfold a;split;exact hb;exact ha
  have h₃ : ∀ i x, |z i x| ≤ 1 := by intro i x;unfold z;split;exact hg x;exact hf x
  have H := hN a h₁ h₂ z h₃ (fun _ => 1) (fun _ _ => by norm_num)
  simp only [one_pow,one_mul,normalized (Nat.factorial_pos n)] at H
  unfold fluct rootCost L base
  simpa only [a,z,Fintype.prod_bool,↓reduceIte,Bool.false_eq_true,mul_comm,
    cutoffX] using H

theorem probe_limit (hd : 0 < d) (hk : 16384 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ h j : Fin k → ℕ,
    (∀ t, 0 < h t) → (∀ t, h t ≤ n) → (∀ t, 0 < j t) → (∀ t, j t ≤ n) → ∀ f g : Dom n N → ℝ,
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |𝔼 x, fluct n.factorial N x * (fullTest (wheel n.factorial*N) d h f x *
      fullTest (wheel n.factorial*N) d j g x)| ≤ ε := by
  have ha : 0 < ε/7 := by positivity
  filter_upwards [duo_probe hd hk ha,eventually_ge_atTop d] with n hn h₀
  obtain ⟨b,hb'⟩ := Nat.dvd_factorial hd h₀
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (hb' ▸ Nat.factorial_pos n : 0 < d*b)
  have hx := close_probe k hd hpos ha
  rw [←hb'] at hx
  have hb := Nat.factorial_pos n
  filter_upwards [hn b hb'.symm,weight_bound hb,(dilation (wheel_pos hb)).eventually
    hx] with N hN hw hX
  intro _ h j aa ab ac ad f g hf hg
  have hh : 0 < strideDepth b n N := Nat.mul_pos hX.1 hpos
  let : NeZero (strideDepth b n N) := ⟨hh.ne'⟩
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  refine (changed_pair ha ?_ hw (hN h j aa ab ac ad f g hf hg)).trans_eq (by ring)
  exact fun x => pair_close (hX.2.2 _ _ hf x) (hX.2.2 _ _ hg x) (fullTest_bound _ hg _)
    (list_cap (M:=strideDepth b n N) _ _ hf _)


end
end Linnik2.Cubes.Full.Half

end

/- OmniMask -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

def multiOffset (h : Fin k → ℕ) := ∑ i, h i*2

lemma multi_mod (hw : w ∣ wheel d) (hv : Invariant w v) (h : Fin k → ℕ)
    (z : WordSpace M k) (x : ZMod X) :
    v (x+((∑ i, h i*2^(d*(z i).val+1) : ℕ):ZMod X)-↑(multiOffset h)) = v x := by
  let a := fun i : Fin k => h i*2
  have he : (∑ i, h i*2^(d*(z i).val+1)) = wheel d * Words.step d a z + multiOffset h := by
    rw [show multiOffset h = ∑ i, a i from rfl,
      Words.step_eq d (fun i => dvd_mul_left 2 (h i)) z]
    apply sum_congr rfl
    intro i _
    rw [Mixed.fee,pow_succ]
    ring
  rw [he,Nat.cast_add,Nat.cast_mul,←add_assoc,add_sub_cancel_right]
  exact inv_widen hw hv _ _


end
end Linnik2.Cubes.Full.Half

end

/- OmniCarry -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

def colorInput (v : ZMod X → ℝ) (h : Fin k → ℕ) (f : ZMod X → ℝ) (x : ZMod X) :=
  v (x-↑(multiOffset h)) * f x

lemma multicolor (hw : w ∣ wheel d) (hv : Invariant w v) (h : Fin k → ℕ)
    (f : ZMod X → ℝ) (x : ZMod X) :
    fullTest X d h (colorInput v h f) x = v x * fullTest X d h f x := by
  simp only [fullTest,probeList,colorInput,multi_mod hw hv,mul_expect]

lemma colorInput_bound (h : Fin k → ℕ) (hv : ∀ x, |v x| ≤ 1)
    (hf : ∀ x, |f x| ≤ 1) (x : ZMod X) : |colorInput v h f x| ≤ 1 := by
  rw [colorInput,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv _)).trans (hf _)

lemma colorInput_center [NeZero X] (h : Fin k → ℕ) (hv : Invariant T v) (hf : Centered T f) :
    Centered T (colorInput v h f) := by
  intro x
  have hh (y : ZMod X) : v (x+(T:ZMod X)*y-↑(multiOffset h)) = v (x-↑(multiOffset h)) := by
    rw [add_sub_right_comm]
    exact hv _ _
  simp only [avgClass,colorInput,hh,←mul_expect]
  exact mul_eq_zero_of_right _ (hf x)

def rowSum (d : ℕ) (a : J → Fin k → ℕ) (u : J → ZMod X → ℝ) (x : ZMod X) :=
  ∑ i, fullTest X d (a i) (u i) x

lemma mask_rowSum (hw : w ∣ wheel d) (hv : Invariant w v) (a : J → Fin k → ℕ)
    (u : J → ZMod X → ℝ) (x : ZMod X) :
    rowSum d a (fun i => colorInput v (a i) (u i)) x = v x * rowSum d a u x := by
  simp only [rowSum,multicolor hw hv,mul_sum]


end
end Linnik2.Cubes.Full.Half

end

/- OmniTrain -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

theorem multi_linear (hd : 0 < d) (hk : 20 ≤ k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ},
      T ∣ X → covers K T →
      ∀ u : J → ZMod X → ℝ, (∀ i, Centered T (u i)) → (∀ i x, |u i x| ≤ 1) →
      |𝔼 x : ZMod X, charge B X x * rowSum d a u x| ≤ (Fintype.card J:ℝ)*ε := by
  choose t h using fun i => list_orthogonal hd hk (ha i) he
  refine ⟨∑ i, t i,?_⟩
  intro B hb
  filter_upwards [eventually_all.mpr (fun i => h i B hb)] with X hX
  intro _ T ht hT u hu h₁
  refine mixed_eval (f:=fun i => fullTest X d (a i) (u i)) ?_
  intro i
  have h₂ : covers (t i) T := fun q hq => hT q (Icc_subset_Icc le_rfl (line_sum t i) hq)
  exact (hX i ht h₂ (hu i) zero_le_one (h₁ i)).trans_eq (mul_one ε)

theorem multi_square (hd : 0 < d) (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    |𝔼 x, fluct n.factorial N x * rowSum d a u x ^ 2| ≤ (Fintype.card J:ℝ)^2 * ε := by
  filter_upwards [probe_limit hd hk he,eventually_ge_atTop (∑ i, ∑ j, a i j)] with n hn hh
  filter_upwards [hn] with N hN
  intro _ u hu
  exact mixed_square (f:=fun i => fullTest _ d (a i) (u i)) fun i j =>
    hN _ _ (ha i) (fun t => (line_sum (a i) t).trans ((line_sum (fun r => ∑ j, a r j) i).trans hh)) (ha j) (fun t => (line_sum (a j) t).trans ((line_sum (fun r => ∑ j, a r j) j).trans hh))
      _ _ (hu i) (hu j)


end
end Linnik2.Cubes.Full.Half

end

/- OmniPush -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

variable [NeZero X] {u : J → ZMod X → ℝ}

def stampList (l : (ZMod w)ˣ) (a : J → Fin k → ℕ) (u : J → ZMod X → ℝ) (i : J) :=
  colorInput (fun x => paint l x.val) (a i) (u i)

omit [Fintype J] [NeZero X] in
lemma stampList_bound (l : (ZMod w)ˣ) (a : J → Fin k → ℕ) (hu : ∀ i x, |u i x| ≤ 1) :
    ∀ i x, |stampList l a u i x| ≤ 1 := by
  intro i
  apply colorInput_bound _ _ (hu i)
  intro x
  unfold paint
  split <;> simp

omit [Fintype J] in
lemma stampList_center (l : (ZMod w)ˣ) (a : J → Fin k → ℕ) (hw : w ∣ T) (ht : T ∣ X)
    (hu : ∀ i, Centered T (u i)) : ∀ i, Centered T (stampList l a u i) :=
  fun i => colorInput_center _ (inv_widen hw (paint_inv l (hw.trans ht))) (hu i)

lemma dye_push (l : (ZMod w)ˣ) (hw : w ∣ wheel d) (hx : w ∣ X) (p : ZMod X → ℝ)
    (h : |𝔼 x, p x * rowSum d a (stampList l a u) x| ≤ ε) :
    |𝔼 x, (color l x * p x) * rowSum d a u x| ≤ w.totient*ε := by
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w.totient)
  rw [←abs_of_nonneg (Nat.cast_nonneg w.totient : (0:ℝ) ≤ _),←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg w.totient : (0:ℝ) ≤ _),mul_expect] at hh
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun x _ => ?_))) hh
  unfold stampList
  rw [mask_rowSum hw (paint_inv l hx),color]
  ring

lemma dye_power (l : (ZMod w)ˣ) (hw : w ∣ wheel d) (hx : w ∣ X) (p q : ZMod X → ℝ)
    (h : |𝔼 x, (p x-q x) * rowSum d a (stampList l a u) x ^ 2| ≤ ε) :
    |𝔼 x, (color l x * p x - color l x * q x) * rowSum d a u x ^ 2| ≤ w.totient*ε := by
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w.totient)
  rw [←abs_of_nonneg (Nat.cast_nonneg w.totient : (0:ℝ) ≤ _),←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg w.totient : (0:ℝ) ≤ _),mul_expect] at hh
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun x _ => ?_))) hh
  unfold stampList
  rw [mask_rowSum hw (paint_inv l hx),color,paint]
  split <;> ring


end
end Linnik2.Cubes.Full.Half

end

/- OmniCentered -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

theorem rowSum_centered [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {T : ℕ},
      T ∣ wheel n.factorial*N → w ∣ T → covers K T →
      ∀ u : J → Dom n N → ℝ, (∀ i, Centered T (u i)) → (∀ i x, |u i x| ≤ 1) →
      2 * (𝔼 x, (color l x * P (wheel n.factorial*N) x) * rowSum d a u x) ≤
        4.287 + (𝔼 x, (color l x * omegaW n.factorial x) * rowSum d a u x^2) + ε := by
  let L := (Fintype.card J:ℝ)
  let D := (w.totient:ℝ)
  let δ := ε/(2*D*L+D*L^2+1)
  have hL : 0 ≤ L := by unfold L; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := multi_linear (k:=k) hd (by omega) ha hδ
  refine ⟨K,?_⟩
  filter_upwards [multi_square hd hk ha hδ] with n hn
  have hb := Nat.factorial_pos n
  have ht := dilation (wheel_pos hb)
  filter_upwards [hn,ht.eventually (hK _ hb),ht.eventually (colored_projected l hb)] with N hN h₁ h₂
  intro _ T hT hTw ht' u hu hv
  have hv' := stampList_bound l a hv
  have hc := h₁ hT ht' _ (stampList_center l a hTw hT hu) hv'
  have hh := dye_push l hw (hTw.trans hT) _ hc
  have hz := dye_power l hw (hTw.trans hT) (rootCost n.factorial _) (omegaW n.factorial)
    (hN _ hv')
  refine (combine_price (by norm_num : (0:ℝ)<4.287) (h₂ _) hh hz).trans ?_
  refine add_le_add le_rfl ?_
  change 2*(D*(L*δ))+D*(L^2*δ) ≤ ε
  have h : (2*D*L+D*L^2+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]


end
end Linnik2.Cubes.Full.Half

end

/- OmniDouble -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

variable [NeZero X]

lemma centered_rowSum (a : J → Fin k → ℕ) (T : ℕ) (u : J → ZMod X → ℝ) :
    rowSum d a (fun i => delta T (u i)) = delta T (rowSum d a u) := by
  funext x
  simp only [rowSum,delta,avgClass,expect_sum_comm,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [fullTest,probeList,delta,avgClass,expect_sub_distrib]
  congr 1
  rw [expect_comm]
  refine expect_congr rfl fun y _ => expect_congr rfl fun v _ => ?_
  rw [add_right_comm]

lemma double_rowSum (a : J → Fin k → ℕ) (T : ℕ) (u : J → ZMod X → ℝ) :
    rowSum d (fun z : J × Bool => a z.1) (halfDelta T u) = delta T (rowSum d a u) := by
  rw [←centered_rowSum]
  funext x
  rw [rowSum,Fintype.sum_prod_type,rowSum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,fullTest,probeList,halfDelta,←expect_div,add_halves]

omit [NeZero X] in
lemma rowSum_bound [NeZero (span d X)] {u : J → ZMod X → ℝ} (a : J → Fin k → ℕ)
    (hu : ∀ i x, |u i x| ≤ 1) (x : ZMod X) :
    |rowSum d a u x| ≤ Fintype.card J := by
  rw [rowSum]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun i _ => fullTest_bound (a i) (hu i) x)).trans_eq (by simp))


end
end Linnik2.Cubes.Full.Half

end

/- OmniRelease -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

theorem rowSum_release [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    2 * (𝔼 x, color l x * (P (wheel n.factorial*N) x - omegaW n.factorial x) * rowSum d a u x) ≤
      4.287 + (𝔼 x, color l x * omegaW n.factorial x * rowSum d a u x^2) + ε := by
  have h : 0 < ε/3 := by positivity
  obtain ⟨K,hK⟩ := rowSum_centered (a:=fun z : J × Bool => a z.1) l hd hw hk (fun i => ha i.1) h
  filter_upwards [hK,eventually_ge_atTop K,eventually_ge_atTop w] with n hn hK' hwn
  have hm := dilation (wheel_pos (Nat.factorial_pos n))
  have hp := uniform_inv (T:=modulus n) ((w.totient:ℝ)*Fintype.card J) (by positivity) h
  filter_upwards [hn,hm.eventually hp,
    hm.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hP h₁
  intro _ hN' u hu
  have ht : modulus n ∣ wheel n.factorial*N := Nat.mul_dvd_mul_left _ hN'
  have hT : w ∣ modulus n := modulus_all hwn w (mem_Icc.mpr ⟨NeZero.pos w,le_rfl⟩)
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hω : omegaW n.factorial (N:=N) = wheelWeight (modulus n) (wheel n.factorial*N) :=
    funext omega_eq
  have h₂ := half_ok (modulus n) hu
  have hc := hN ht hT (modulus_all hK') _ h₂.1 h₂.2
  rw [double_rowSum] at hc
  have hi := inv_widen hT (color_inv l (hT.trans ht))
  have hf := hP ht _ (inv_times hi (average_inv _ (rowSum d a u))) (fun x => by
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (color_nn l x)]
    exact mul_le_mul (color_le l x) (class_le _ (rowSum_bound a hu) _) (abs_nonneg _) (by positivity))
  have hg := weight_inv ht
  rw [←hω] at hf hg
  refine (color_release hi hg (fun _ => scale_nn _ _) hf hc).trans_eq ?_
  ring


end
end Linnik2.Cubes.Full.Half

end

/- OmniWide -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

lemma dilute_list [NeZero m] (u : J → ZMod X → ℝ) (d : ℕ) (a : J → Fin k → ℕ) :
    rowSum d (fun z : J × Fin m => a z.1) (dilute m u) = rowSum d a u := by
  funext x
  rw [rowSum,Fintype.sum_prod_type,rowSum]
  refine sum_congr rfl fun i _ => ?_
  simp only [fullTest,probeList,dilute,←expect_div,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))

theorem wide_list [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (R : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
    2 * (𝔼 x, color l x * (P (wheel n.factorial*N) x - omegaW n.factorial x) * rowSum d a u x) ≤
      4.287 + (𝔼 x, color l x * omegaW n.factorial x * rowSum d a u x^2) + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 R)
  have hm' : 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  let : NeZero m := ⟨(Nat.cast_pos.mp hm').ne'⟩
  filter_upwards [rowSum_release (a:=fun z : J × Fin m => a z.1) l hd hw hk
    (fun z => ha z.1) he] with n hn
  filter_upwards [hn] with N hN
  intro _ ht u hu
  have hv : ∀ z x, |dilute m u z x| ≤ 1 := by
    intro z x
    rw [dilute,abs_div,abs_of_pos hm',div_le_one hm']
    exact (hu _ _).trans ((le_max_right _ _).trans hm.le)
  have h := hN ht _ hv
  rw [dilute_list] at h
  exact h


end
end Linnik2.Cubes.Full.Half

end

/- OmniModel -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

open Model

def multiSteps (X d : ℕ) (h : Fin k → ℕ) (z : WordSpace (span d X) k) : ZMod X :=
  ↑(∑ i, h i*2^(d*(z i).val+1))

lemma multiSteps_rowSum (X d : ℕ) (a : J → Fin k → ℕ) (u : J × ZMod X → ℝ) :
    bundleShift (fun i => multiSteps X d (a i)) u = rowSum d a (fun i x => u (i,x)) := by
  rfl

theorem signal_list [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (hr : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∃ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) ∧
      2 * R * (∑ i, Model.mass (shift (-(multiSteps (wheel n.factorial*N) d (a i)))
        (localPrime n N l - localWheel n N l * rowSum d a u))) +
        wsize (localWheel n N l) (rowSum d a u) ≤ 4.287 + ε := by
  filter_upwards [wide_list l hd hw hk ha R he] with n hn
  filter_upwards [hn] with N hN
  intro _ ht
  let D := fun i => multiSteps (wheel n.factorial*N) d (a i)
  have hp : ∀ v ∈ Cube (J × Dom n N) R, profit (localPrime n N l) (localWheel n N l)
      (bundleShift D v) ≤ 4.287 + ε := by
    intro v hv
    have h := hN ht (fun i x => v (i,x)) (fun i x => cube.mp hv (i,x))
    rw [profit,sub_le_iff_le_add,add_right_comm]
    exact h
  have h₀ : ∀ x, 0 ≤ localWheel n N l x := fun x => mul_nonneg (color_nn l x) (scale_nn _ _)
  obtain ⟨v,hv,hv'⟩ := balanced h₀ hr hp
  exact ⟨fun i x => v (i,x),fun i x => cube.mp hv (i,x),hv'⟩


end
end Linnik2.Cubes.Full.Half

end

/- ModelLifted -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable [Fintype ι] [AddCommGroup G] {a : ι → G}

omit [Fintype G] in
lemma shift_positive (a : ι → G) (hw : ∀ x, 0 ≤ w x) (x : G) : 0 ≤ shift a w x :=
  expect_nonneg fun _ _ => hw _

omit [Fintype G] in
lemma shift_cost (a : ι → G) (hw : ∀ x, 0 ≤ w x) (v : G → ℝ) (x : G) :
    shift a (w*v) x ^ 2 ≤ shift a w x * shift a (w*v^2) x := by
  have h := weighted (fun i => w (x + a i)) (fun i => v (x+a i))
  simp only [pair,abs_of_nonneg (hw _)] at h
  exact h

omit [Fintype G] in
lemma shift_scaled (a : ι → G) (hw : ∀ x, 0 ≤ w x) (hf : f ∈ Cube G R) (x : G) :
    |shift a (w*f) x| ≤ shift a w x * R := by
  refine (abs_expect_le univ _).trans ?_
  rw [shift_at,expect_mul]
  refine expect_le_expect fun i _ => ?_
  rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hw _)]
  exact mul_le_mul_of_nonneg_left (cube.mp hf _) (hw _)

lemma shift_avg [Nonempty ι] (a : ι → G) (w : G → ℝ) : (𝔼 x, shift a w x) = 𝔼 x, w x := by
  simp only [shift_at]
  rw [expect_comm]
  simp only [mean_shift,expect_const univ_nonempty]

lemma shift_energy (a : ι → G) (hw : ∀ x, 0 ≤ w x) (v : G → ℝ) :
    wsize w (shift a v) ≤ wsize (shift (-a) w) v := by
  have h : wsize (shift (-a) w) v = pair w (shift a (v^2)) := by
    rw [pair_adj,pair_symm]
    rfl
  rw [h]
  exact expect_le_expect fun x _ => mul_le_mul_of_nonneg_left (sq_avg (fun i => v (x+a i))) (hw x)


end
end Linnik2.Model

end

/- ModelKernel -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable [Fintype ι] [AddCommGroup G] {a : ι → G}

def metric (a : ι → G) (w : G → ℝ) := 1 + shift (-a) w

def smooth (a : ι → G) (w f : G → ℝ) :=
  (metric a w)⁻¹ * shift (-a) (w * shift a f)

omit [Fintype G] in
lemma metric_pos (a : ι → G) (hw : ∀ x, 0 ≤ w x) (x : G) : 0 < metric a w x := add_pos_of_pos_of_nonneg zero_lt_one (shift_positive _ hw _)

omit [Fintype G] in
lemma smooth_eq (a : ι → G) (hw : ∀ x, 0 ≤ w x) (f : G → ℝ) (x : G) :
    metric a w x * smooth a w f x = shift (-a) (w * shift a f) x := by
  rw [smooth,Pi.mul_apply,Pi.inv_apply,mul_inv_cancel_left₀ (metric_pos a hw x).ne']

omit [Fintype G] in
lemma smooth_cap [Nonempty ι] (a : ι → G) (hw : ∀ x, 0 ≤ w x) (hf : f ∈ Cube G R) :
    smooth a w f ∈ Cube G R := by
  refine cube.mpr fun x => ?_
  have hr := (abs_nonneg _).trans (cube.mp hf x)
  have hl : shift (-a) w x ≤ metric a w x := le_add_of_nonneg_left zero_le_one
  apply le_of_mul_le_mul_left _ (metric_pos a hw x)
  rw [←abs_of_pos (metric_pos a hw x), ←abs_mul,smooth_eq _ hw,abs_of_pos (metric_pos a hw x)]
  exact (shift_scaled _ hw (cube_shift a hf) x).trans (mul_le_mul_of_nonneg_right hl hr)

lemma smooth_size [Nonempty ι] (a : ι → G) (hw : ∀ x, 0 ≤ w x) (f : G → ℝ) :
    wsize (metric a w) (smooth a w f) ≤ wsize w (shift a f) := by
  let g := w * shift a f ^ 2
  have h : wsize w (shift a f) = 𝔼 x, shift (-a) g x := (shift_avg (-a) g).symm
  rw [h]
  refine expect_le_expect fun x _ => ?_
  have hl : shift (-a) w x ≤ metric a w x := le_add_of_nonneg_left zero_le_one
  have hg : ∀ y, 0 ≤ g y := fun y => mul_nonneg (hw y) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (metric_pos a hw x)
  rw [←mul_assoc,←sq,←mul_pow,smooth_eq _ hw]
  exact (shift_cost _ hw _ x).trans (mul_le_mul_of_nonneg_right hl (shift_positive _ hg x))


end
end Linnik2.Model

end

/- ModelDrift -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable [Fintype ι] [AddCommGroup G] {a : ι → G}

lemma smooth_pair (a : ι → G) (hw : ∀ x, 0 ≤ w x) (f : G → ℝ) :
    pair f (metric a w * smooth a w f) = wsize w (shift a f) := by
  have h : metric a w * smooth a w f = shift (-a) (w * shift a f) :=
    funext (smooth_eq a hw f)
  rw [h,←pair_adj]
  simp only [pair,wsize,Pi.mul_apply,sq,mul_assoc]

def residue (a : ι → G) (w f : G → ℝ) := f - smooth a w f

lemma drop [Nonempty ι] (a : ι → G) (hw : ∀ x, 0 ≤ w x) (f : G → ℝ) :
    wsize (metric a w) (residue a w f) + wsize w (shift a f) ≤ wsize (metric a w) f := by
  have h : wsize (metric a w) (residue a w f) = wsize (metric a w) f +
      wsize (metric a w) (smooth a w f) - 2*pair f (metric a w * smooth a w f) := by
    simp only [wsize,pair,residue,Pi.sub_apply,Pi.mul_apply,mul_expect,←expect_add_distrib,
      ←expect_sub_distrib]
    refine expect_congr rfl fun x _ => ?_
    ring
  rw [h,smooth_pair _ hw]
  linarith only [smooth_size a hw f]

omit [Fintype G] in
lemma residue_cap [Nonempty ι] (a : ι → G) (hw : ∀ x, 0 ≤ w x) (hf : f ∈ Cube G R) :
    residue a w f ∈ Cube G (2*R) := by
  rw [two_mul]
  exact cube.mpr fun x => (abs_sub _ _).trans
    (add_le_add (cube.mp hf _) (cube.mp (smooth_cap a hw hf) _))

lemma metric_cap [Nonempty ι] (a : ι → G) (hw : ∀ x, 0 ≤ w x)
    (hw' : (𝔼 x, w x) ≤ 1) (hf : f ∈ Cube G R) :
    wsize (metric a w) f ≤ 2*R^2 := by
  have h : (𝔼 x, metric a w x) ≤ 2 := by
    simp only [metric,Pi.add_apply,Pi.one_apply,expect_add_distrib,expect_const univ_nonempty,shift_avg]
    linarith only [hw']
  apply le_trans _ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [expect_mul]
  exact expect_le_expect fun x _ => mul_le_mul_of_nonneg_left
    (sq_le_sq' (abs_le.mp (cube.mp hf _)).1 (abs_le.mp (cube.mp hf _)).2) (metric_pos _ hw _).le


end
end Linnik2.Model

end

/- ModelDecay -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {L : ℕ} [Nonempty ι]

def round (a : ι → G) (w : G → ℝ) (i : ℕ) (f : G → ℝ) := (residue a w)^[i] f

omit [Fintype G] [Nonempty ι] in
lemma round_succ (a : ι → G) (w f : G → ℝ) (i : ℕ) :
    round a w (i+1) f = residue a w (round a w i f) := Function.iterate_succ_apply' ..

omit [Fintype G] in
lemma round_cap (a : ι → G) (hw : ∀ x, 0 ≤ w x) (hf : f ∈ Cube G R) (i : ℕ) :
    round a w i f ∈ Cube G (2^i * R) := by
  induction i with
  | zero => rw [pow_zero,one_mul];exact hf
  | succ i ih =>
    rw [round_succ,pow_succ',mul_assoc]
    exact residue_cap a hw ih

lemma cumulative (a : ι → G) (hw : ∀ x, 0 ≤ w x) (f : G → ℝ) (L : ℕ) :
    wsize (metric a w) (round a w L f) + (∑ i ∈ range L, wsize w (shift a (round a w i f))) ≤
      wsize (metric a w) f := by
  induction L with
  | zero => rw [range_zero,sum_empty,add_zero];exact le_rfl
  | succ i ih =>
    rw [sum_range_succ,round_succ,add_comm (∑ j ∈ range i, _),←add_assoc]
    exact (add_le_add (drop a hw _) le_rfl).trans ih

lemma cheap (a : ι → G) (hw : ∀ x, 0 ≤ w x) (hw' : (𝔼 x, w x) ≤ 1)
    (hf : f ∈ Cube G R) (hl : 2*R^2 < L*ε) :
    ∃ i < L, wsize w (shift a (round a w i f)) ≤ ε := by
  by_contra! h
  have hm := cumulative a hw f L
  have hg := wsize_nn (w:=metric a w) (fun x => (metric_pos a hw x).le) (round a w L f)
  have hz := sum_le_sum (s:=range L) (fun i hi => (h i (mem_range.mp hi)).le)
  rw [sum_const,card_range,nsmul_eq_mul] at hz
  exact hl.not_ge (hz.trans ((le_add_of_nonneg_left hg).trans (hm.trans (metric_cap a hw hw' hf))))


end
end Linnik2.Model

end

/- ModelDifference -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable [Fintype ι] [AddCommGroup G] {a : ι → G}
variable [Nonempty ι] {D : ℝ}

omit [Fintype G] [AddCommGroup G] in
lemma cube_add (hf : f ∈ Cube G R) (hg : g ∈ Cube G D) : f+g ∈ Cube G (R+D) :=
  cube.mpr fun _ => (abs_add_le _ _).trans (add_le_add (cube.mp hf _) (cube.mp hg _))

omit [Fintype G] [AddCommGroup G] in
lemma cube_mult (hf : f ∈ Cube G R) (hg : g ∈ Cube G D) : f*g ∈ Cube G (R*D) := by
  refine cube.mpr fun x => ?_
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (cube.mp hf _) (cube.mp hg _) (abs_nonneg _) ((abs_nonneg _).trans (cube.mp hf x))

omit [Fintype G] [AddCommGroup G] in
lemma cube_bigger (hf : f ∈ Cube G R) (h : R ≤ D) : f ∈ Cube G D :=
  cube.mpr fun _ => (cube.mp hf _).trans h

omit [Fintype G] in
lemma round_repr (a : ι → G) (hw : ∀ x, 0 ≤ w x) (hD : w ∈ Cube G D)
    (hf : f ∈ Cube G R) (i : ℕ) :
    ∃ b ∈ Cube G ((2^i-1)*(D*R)), f - round a w i f = (metric a w)⁻¹ * shift (-a) b := by
  induction i with
  | zero =>
    refine ⟨0,cube_zero (by norm_num),?_⟩
    rw [map_zero,mul_zero]
    exact sub_self f
  | succ i ih =>
    obtain ⟨b,hb,he⟩ := ih
    refine ⟨b + w*shift a (round a w i f),?_,?_⟩
    · have hc := cube_add hb (cube_mult hD (cube_shift a (round_cap a hw hf i)))
      rwa [show (2:ℝ)^(i+1)-1=2^i-1+2^i by ring,add_mul,mul_left_comm ((2:ℝ)^i) D R]
    rw [map_add,mul_add,←he,round_succ,residue,smooth]
    abel


end
end Linnik2.Model

end

/- ModelLinear -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable [Fintype ι] [AddCommGroup G] {a : ι → G}
variable [Nonempty ι]

omit [Fintype G] [Nonempty ι] in
lemma shift_cross {κ : Type*} [Fintype κ] (a : ι → G) (b : κ → G) (f : G → ℝ) :
    shift a (shift b f) = shift b (shift a f) := by
  funext x
  simp only [shift_at]
  rw [expect_comm]
  exact expect_congr rfl fun j _ => expect_congr rfl fun i _ =>
    congrArg f (add_right_comm x (a i) (b j))

omit [Fintype G] in
lemma shift_one (a : ι → G) : shift a 1 = 1 := by
  funext x
  simp only [shift_at,Pi.one_apply,expect_const univ_nonempty]

omit [AddCommGroup G] in
lemma wsize_one (v : G → ℝ) : wsize 1 v = size v := by
  simp only [wsize,size,Pi.one_apply,one_mul]

lemma shift_short (a : ι → G) (f : G → ℝ) : size (shift a f) ≤ size f := by
  simpa only [shift_one,wsize_one] using shift_energy a (w:=1) (fun _ => zero_le_one) f

omit [AddCommGroup G] in
lemma size_split (f g : G → ℝ) : size (f+g) ≤ 2*size f+2*size g := by
  simp only [size,Pi.add_apply,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  linarith only [sq_nonneg (f x - g x)]

omit [Fintype G] in
lemma half_shift (a : ι → G) (f : G → ℝ) :
    (metric a 1)⁻¹ * shift (-a) f = shift (-a) ((2:ℝ)⁻¹ • f) := by
  rw [metric,shift_one,map_smul]
  funext x
  simp only [Pi.mul_apply,Pi.inv_apply,Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
  rw [one_add_one_eq_two]


end
end Linnik2.Model

end

/- ModelRepair -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

universe u v
variable {R ε : ℝ}

theorem near_image (hr : 0 < R) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type u} {G : Type v}
      [Fintype ι] [Nonempty ι] [Fintype G] [AddCommGroup G], ∀ a : ι → G, ∀ f ∈ Cube G R,
      ∃ u ∈ Cube G D, size (shift (-a) (f-shift a u)) ≤ ε := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2*R^2/ε)
  refine ⟨2^L*R,by positivity,?_⟩
  intro ι G _ _ _ _ a f hf
  have hw : ∀ x : G, 0 ≤ (1 : G → ℝ) x := fun _ => zero_le_one
  have hc : (1 : G → ℝ) ∈ Cube G 1 := cube.mpr fun _ => abs_one.le
  obtain ⟨i,hi,hi'⟩ := cheap (-a) hw (expect_le univ_nonempty fun _ _ => le_rfl) hf
    ((div_lt_iff₀ he).mp hL)
  obtain ⟨b,hb,hb'⟩ := round_repr (-a) hw hc hf i
  rw [half_shift,neg_neg] at hb'
  refine ⟨(2:ℝ)⁻¹ • b,?_,?_⟩
  · refine cube.mpr fun x => ?_
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    have h : |(2:ℝ)⁻¹| ≤ 1 := by norm_num
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) h)
    apply le_trans (cube.mp hb x)
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans
      (pow_le_pow_right₀ (by norm_num) hi.le)) hr.le
  rw [←hb',sub_sub_cancel]
  rwa [wsize_one] at hi'


end
end Linnik2.Model

end

/- ModelDeep -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

universe u v
variable {R ε : ℝ}

theorem near_iterate (k : ℕ) (hr : 0 < R) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type u} {G : Type v}
      [Fintype ι] [Nonempty ι] [Fintype G] [AddCommGroup G], ∀ a : ι → G, ∀ f ∈ Cube G R,
      ∃ u ∈ Cube G D, size (shift (-a) (f-(shift a)^[k] u)) ≤ ε := by
  induction k generalizing R ε with
  | zero =>
    refine ⟨R,hr,?_⟩
    intro ι G _ _ _ _ a f hf
    refine ⟨f,hf,?_⟩
    simpa [size] using he.le
  | succ k ih =>
    have h : 0 < ε/4 := by positivity
    obtain ⟨C,hC,hc⟩ := near_image.{u,v} hr h
    obtain ⟨D,hD,hd⟩ := ih hC h
    refine ⟨D,hD,?_⟩
    intro ι G _ _ _ _ a f hf
    obtain ⟨b,hb,h'⟩ := hc a f hf
    obtain ⟨u,hu,h''⟩ := hd a b hb
    refine ⟨u,hu,?_⟩
    let w := (shift a)^[k] u
    have eq : f-(shift a)^[k+1] u = (f-shift a b) + shift a (b-w) := by
      rw [Function.iterate_succ_apply',map_sub]
      unfold w
      abel
    rw [eq,map_add,shift_cross (-a) a]
    refine (size_split _ _).trans ?_
    have e := (shift_short a _).trans h''
    unfold w
    linarith only [e,h']

lemma adjoint_iterate {ι : Type u} {G : Type v}
    [Fintype ι] [AddCommGroup G] (a : ι → G) (k : ℕ) (u : G → ℝ) :
    shift (-a) ((shift a)^[k] u) = (shift a)^[k] (shift (-a) u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',shift_cross,ih]

theorem deep_image (k : ℕ) (hr : 0 < R) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type u} {G : Type v}
      [Fintype ι] [Nonempty ι] [Fintype G] [AddCommGroup G], ∀ a : ι → G, ∀ f ∈ Cube G R,
      ∃ u ∈ Cube G D, size (shift (-a) f - (shift a)^[k] u) ≤ ε := by
  obtain ⟨D,hD,hd⟩ := near_iterate.{u,v} k hr he
  refine ⟨D,hD,?_⟩
  intro ι G _ _ _ _ a f hf
  obtain ⟨b,hb,hb'⟩ := hd a f hf
  exact ⟨_,cube_shift (-a) hb,by rwa [map_sub,adjoint_iterate] at hb'⟩


end
end Linnik2.Model

end

/- ModelMask -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {s t y z : G → ℝ} {C D : ℝ}

def clipTop (C : ℝ) (y : G → ℝ) (x : G) := if y x ≤ 2*C then (1:ℝ) else 0

omit [Fintype G] in
lemma clipTop_cap (C : ℝ) (y : G → ℝ) : clipTop C y ∈ Cube G 1 := by
  refine cube.mpr fun x => ?_
  unfold clipTop
  split <;> norm_num

lemma tail_weight {u v t y z : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ D) (hz : z ≤ C)
    (hc : 0 ≤ C) :
    t * (u-(if y ≤ 2*C then 1 else 0)*v)^2 ≤
      2*C * (u-v)^2 + (R+D)^2 * |t-y| + 2*R^2 * |y-z| := by
  have hd := (abs_nonneg _).trans hv
  have hr := (abs_nonneg _).trans hu
  split
  · next h =>
    rw [one_mul]
    have h₁ : (u-v)^2 ≤ (R+D)^2 := by
      rw [←sq_abs (u-v)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub u v).trans (add_le_add hu hv)) _
    have h₂ : t ≤ 2*C+|t-y| := by linarith only [h,le_abs_self (t-y)]
    refine (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans ?_
    rw [add_mul,mul_comm |t-y|]
    exact le_add_of_le_of_nonneg (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))) (by positivity)
  next h =>
    rw [zero_mul,sub_zero]
    have h₁ : u^2 ≤ R^2 := by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hu _
    have h₂ : t ≤ |t-y|+2*|y-z| := by linarith only [h,hz,le_abs_self (t-y),le_abs_self (y-z)]
    have h₃ : u^2 ≤ (R+D)^2 := h₁.trans (pow_le_pow_left₀ hr (by linarith only [hd]) _)
    have h₄ := mul_le_mul_of_nonneg_right h₃ (abs_nonneg (t-y))
    have h₅ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (y-z))
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg u),h₄,h₅,
      mul_nonneg hc (sq_nonneg (u-v))]


end
end Linnik2.Model

end

/- ModelMasked -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {s t y z : G → ℝ} {C D : ℝ}

lemma mask_cost (hf : f ∈ Cube G R) (hg : g ∈ Cube G D) (hz : ∀ x, z x ≤ C) (hc : 0 ≤ C) :
    wsize t (f-clipTop C y*g) ≤
      2*C*size (f-g) + (R+D)^2*mass (t-y) + 2*R^2*mass (y-z) := by
  simp only [wsize,size,mass,mul_expect,←expect_add_distrib]
  exact expect_le_expect fun x _ => tail_weight (cube.mp hf x) (cube.mp hg x) (hz x) hc

lemma wsize_damp (ht : ∀ x, 0 ≤ t x) (hs : s ∈ Cube G 1) (f : G → ℝ) :
    wsize t (s*f) ≤ wsize t f := by
  refine expect_le_expect fun x _ => mul_le_mul_of_nonneg_left ?_ (ht x)
  rw [Pi.mul_apply,mul_pow]
  have h : s x ^ 2 ≤ 1 := by
    rw [←sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (cube.mp hs _)
  exact mul_le_of_le_one_left (sq_nonneg _) h

omit [Fintype G] in
lemma iter_bound [Fintype ι] [Nonempty ι] [AddCommGroup G] (a : ι → G)
    (hf : f ∈ Cube G R) (k : ℕ) : (shift a)^[k] f ∈ Cube G R := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact cube_shift _ ih


end
end Linnik2.Model

end

/- ModelWeightedDeep -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

universe u v
variable {R ε : ℝ}

theorem masked_image (k : ℕ) (hr : 0 < R) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, 0 < C → ∃ D η : ℝ, 0 < D ∧ 0 < η ∧
      ∀ {ι : Type u} {G : Type v}
      [Fintype ι] [Nonempty ι] [Fintype G] [AddCommGroup G], ∀ a : ι → G, ∀ f ∈ Cube G R,
      ∀ t y z : G → ℝ, (∀ x, z x ≤ C) → mass (y-z) ≤ δ → mass (t-y) ≤ η →
      ∃ u ∈ Cube G D, wsize t (shift (-a) f - clipTop C y * (shift a)^[k] u) ≤ ε := by
  let δ := ε/(6*R^2)
  have hd : 0 < δ := by unfold δ;positivity
  refine ⟨δ,hd,?_⟩
  intro C hc
  have hj : 0 < ε/(6*C) := by positivity
  obtain ⟨D,hD,h⟩ := deep_image.{u,v} k hr hj
  let η := ε/(3*(R+D)^2)
  refine ⟨D,η,hD,by unfold η; positivity,?_⟩
  intro ι G _ _ _ _ a f hf t y z hz hδ hη
  obtain ⟨u,hu,hu'⟩ := h a f hf
  refine ⟨u,hu,(mask_cost (t:=t) (y:=y) (cube_shift (-a) hf) (iter_bound _ hu k) hz hc.le).trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hu' (show (0:ℝ) ≤ 2*C by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hη (sq_nonneg (R+D))
  have h₃ := mul_le_mul_of_nonneg_left hδ (show (0:ℝ) ≤ 2*R^2 by positivity)
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  unfold δ η
  field_simp
  ring


end
end Linnik2.Model

end

/- FlowBase -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}

lemma raw_nn (n X : ℕ) (x : ZMod X) : 0 ≤ wheelRaw n X x := scale_nn _ _

lemma raw_cap (n X : ℕ) : wheelRaw n X ∈ Cube (ZMod X) (residueMass n.factorial) := by
  refine cube.mpr fun x => ?_
  rw [abs_of_nonneg (raw_nn n X x),wheelRaw,scale]
  split
  · exact le_rfl
  exact zero_le_one.trans (residue_ge _)

lemma raw_inv [NeZero X] (hn : wheel n.factorial ∣ X) :
    Invariant (wheel n.factorial) (wheelRaw n X) := by
  have he : wheelRaw n X = wheelWeight (wheel n.factorial) X := by
    funext x
    rw [wheelRaw,scale,wheelWeight,ordinary]
    have ht : 0 < (wheel n.factorial).totient := Nat.totient_pos.mpr (wheel_pos (Nat.factorial_pos n))
    have h : residueMass n.factorial = (wheel n.factorial : ℝ)/(wheel n.factorial).totient := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr ht.ne'),mul_comm]
      exact totient_euler _
    rw [h]
  rw [he]
  exact weight_inv hn

lemma raw_mean [NeZero X] (hn : wheel n.factorial ∣ X) : (𝔼 x, wheelRaw n X x) = 1 := by
  obtain ⟨N,rfl⟩ := hn
  let : NeZero N := ⟨fun h => NeZero.ne (wheel n.factorial*N) (by rw [h,mul_zero])⟩
  simp only [wheelRaw_eq,wheel_mean (Nat.factorial_pos n)]

def ray (X d h : ℕ) (i : Fin (span d X)) : ZMod X := ↑(h*2^(d*i.val+1))

lemma ray_step (X d h : ℕ) (f : ZMod X → ℝ) (k : ℕ) :
    strideTest X d k h f = (shift (ray X d h))^[k] f := by
  unfold strideTest
  induction k generalizing f with
  | zero => exact strides_zero _ _ _ _
  | succ k ih =>
    rw [strides_succ,ih,Function.iterate_succ_apply]
    rfl


end
end Linnik2.Cubes.Full.Half

end

/- FlowRidge -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}

def ridge (n X d h : ℕ) := Model.metric (ray X d h) (wheelRaw n X)

lemma ridge_cap [NeZero (span d X)] (n : ℕ) (x : ZMod X) :
    ridge n X d h x ≤ 1 + residueMass n.factorial := add_le_add le_rfl
      ((le_abs_self _).trans (cube.mp (cube_shift _ (raw_cap n X)) x))

lemma ridge_inv [NeZero X] (hn : wheel n.factorial ∣ X) (d h : ℕ) :
    Invariant (wheel n.factorial) (ridge n X d h) := by
  intro x y
  simp only [ridge,Model.metric,Pi.add_apply,Pi.one_apply,shift_at]
  congr 1
  refine expect_congr rfl fun i _ => ?_
  rw [add_right_comm]
  exact raw_inv hn _ _

lemma ridge_pos (n X d h : ℕ) (x : ZMod X) : 1 ≤ ridge n X d h x :=
  le_add_of_nonneg_right (shift_positive _ (raw_nn _ _) _)

lemma ridge_contraction (n X d h : ℕ) : (ridge n X d h)⁻¹ ∈ Cube (ZMod X) 1 := by
  refine cube.mpr fun x => ?_
  have h₁ := ridge_pos n X d h x
  rw [Pi.inv_apply,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h₁))]
  exact inv_le_one_of_one_le₀ h₁


end
end Linnik2.Cubes.Full.Half

end

/- FlowMoving -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}

lemma ray_one (X d h : ℕ) (f : ZMod X → ℝ) :
    strideTest X d 1 h f = shift (ray X d h) f := by rw [ray_step,Function.iterate_one]

theorem ridge_change (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel m.factorial ∣ X → Model.mass (ridge m X d h-ridge n X d h) ≤ ε := by
  filter_upwards [change_two hd hh he] with n hn
  intro m hm
  filter_upwards [hn m hm,(span_grows hd).eventually_ge_atTop 1] with X hX hl
  intro _ hx
  let : NeZero (span d X) := ⟨by omega⟩
  rw [ridge,ridge,Model.metric,Model.metric,add_sub_add_left_eq_sub,←map_sub]
  rw [←one_mul (Model.mass _)]
  refine l1 zero_le_one fun g hg => ?_
  rw [←pair_adj]
  have h' := hX hx g 1 (cube.mp hg) (fun _ => abs_one.le)
  simp only [ray_one,shift_one,Pi.one_apply,mul_one] at h'
  exact h'

theorem power_change (hd : 0 < d) (hh : 0 < h) (hr : 0 < R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel m.factorial ∣ X → ∀ f ∈ Cube (ZMod X) R,
    wsize (wheelRaw m X) (shift (ray X d h) f) ≤ wsize (wheelRaw n X) (shift (ray X d h) f) + ε := by
  have ha : 0 < ε/R^2 := by positivity
  filter_upwards [change_two hd hh ha] with n hn
  intro m hm
  filter_upwards [hn m hm] with X hX
  intro _ hx f hf
  have hg : ∀ x, |(R⁻¹ • f) x| ≤ 1 := by
    intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_iff₀ hr).mpr (by rw [mul_one];exact cube.mp hf _)
  have h' := (le_abs_self _).trans (hX hx _ _ hg hg)
  simp only [ray_one,map_smul,Pi.smul_apply,smul_eq_mul,←sq,mul_pow,inv_pow,
    mul_left_comm _ (R^2)⁻¹,←mul_expect,sub_mul,expect_sub_distrib] at h'
  rw [div_eq_inv_mul] at h'
  exact sub_le_iff_le_add'.mp (le_of_mul_le_mul_left h' (by positivity))


end
end Linnik2.Cubes.Full.Half

end

/- FlowDeep -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}

theorem ray_image (k : ℕ) (hd : 0 < d) (hh : 0 < h) (hr : 0 < R) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, r ≤ m → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel m.factorial ∣ X → ∀ f ∈ Cube (ZMod X) R,
    ∃ u ∈ Cube (ZMod X) D, ∃ v ∈ Cube (ZMod X) 1, Invariant (wheel r.factorial) v ∧
      wsize (ridge m X d h) (shift (-(ray X d h)) f-v*strideTest X d k h u) ≤ ε := by
  obtain ⟨δ,hδ,H⟩ := masked_image.{0,0} k hr he
  obtain ⟨s,hs⟩ := (ridge_change hd hh hδ).exists
  let C := 1 + residueMass s.factorial
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (zero_le_one.trans (residue_ge _))
  obtain ⟨D,η,hD,hη,h₁⟩ := H C hC
  refine ⟨D,hD,?_⟩
  filter_upwards [ridge_change hd hh hη,eventually_ge_atTop s] with r h₂ hsr
  intro m hm
  filter_upwards [hs r hsr,h₂ m hm,(span_grows hd).eventually_ge_atTop 1] with X hX hY hL
  intro _ hx f hf
  let : NeZero (span d X) := ⟨by omega⟩
  have hy := (wheel_chain hm).trans hx
  obtain ⟨u,hu,h₃⟩ := h₁ (ray X d h) f hf _ _ _ (ridge_cap s) (hX hy) (hY hx)
  refine ⟨u,hu,_,clipTop_cap C (ridge r X d h),?_,by rwa [ray_step]⟩
  intro x y
  rw [clipTop,ridge_inv hy,clipTop]


end
end Linnik2.Cubes.Full.Half

end

/- BinNormalized -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype P] [LinearOrder P] [Fintype I] [DecidableEq I]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c : P → ℝ} {k : ℕ}
open Real

variable {L K : ℕ} {b : P → Fin L} {d : P → ℕ}

def residueCost (I : Type*) [Fintype I] (c : P → ℝ) (d : P → ℕ) :=
  ∏ p, c p ^ (Fintype.card I - d p)

def const (I : Type*) [Fintype I] [DecidableEq I] (K : ℕ) :=
  exp (exp (price I*8*((K:ℝ)/2))) * 2^(Fintype.card I)

omit [LinearOrder P] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)] in
lemma cost_one (I : Type*) [Fintype I] (h : Law Ω c) (d : P → ℕ) :
    1 ≤ residueCost I c d := one_le_prod₀ fun p _ => one_le_pow₀ (h.lo p)

theorem upper (hk : 0 < K) (h : Law Ω c) (g : light Ω b ((K:ℝ)/2))
    (t : ∀ p, d p ≤ (univ.image (s p)).card) :
    (𝔼 x, ∏ i, squareWeight c (sheet b (limits K)) (oneSite s i) x) ≤
      const I K * residueCost I c d := by
  have a := le_of_abs_le (binned h g t (limits K))
  unfold localCost at a
  rw [prod_mul_distrib,prod_pow] at a
  have h₁ := retained h hk g
  have m := zero_lt_one.trans_le (mass_lower h (empty_in b (limits K)))
  have v := zero_le_one.trans (cost_one I h d)
  simp only [squareWeight,prod_div_distrib,prod_const,card_univ]
  simp only [div_eq_mul_inv,←expect_mul]
  rw [←div_eq_mul_inv]
  rw [div_le_iff₀ (pow_pos m _)]
  apply a.trans
  have z := mul_le_mul (Real.exp_le_exp.mpr (allowance I hk L (K/2:ℝ)))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (prod_nonneg fun p _ => zero_le_one.trans (h.lo p)) h₁ (Fintype.card I)) v)
    (mul_nonneg (pow_nonneg (prod_nonneg fun p _ => zero_le_one.trans (h.lo p)) _) v)
    (exp_pos _).le
  exact z.trans_eq (by rw [const,mul_pow];ring)


end
end Linnik2.Sieve.Shell.Bins

end

/- BinCycle -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype P] [LinearOrder P] [Fintype I] [DecidableEq I]
variable {u : P → ℕ} [∀ p, NeZero (u p)] {s : Sites I (Rings u)} {c : P → ℝ}
variable {k z N : ℕ} [NeZero N] {f : Slot I → Finset P} {D : Finset (Finset P)}
open Ram

lemma cmp {d : ℕ} [NeZero d] {v : ℤ → ℝ} (h : Cycle d v) (g : ∀ x, |v x| ≤ 1) :
    |(𝔼 x : ZMod N, v x.val) - avg d v| ≤ 2*(d:ℝ)/N := by
  have t := partial_error h N
  have l := avg_mono d g
  rw [avg_one] at l
  have r := t.trans ((mul_le_mul_of_nonneg_left l (mul_nonneg zero_le_two (Nat.cast_nonneg d))).trans_eq (mul_one _))
  rw [residue_sum] at r
  have e : ∀ a b : ℝ, a/N-b = (a-N*b)/N := by
    intro a b
    rw [sub_div,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,e,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  exact div_le_div_of_nonneg_right r (Nat.cast_nonneg _)

lemma slice_limit (h : Law (Rings u) c) (hp : Pairwise fun i j => (u i).Coprime (u j))
    (hd : ∀ A ∈ D, (∏ p ∈ A, u p) ≤ z) (hf : f ∈ family (Slot I) D) :
    |(𝔼 x : ZMod N, slice s c f x.val) - term (tied s c) f| ≤
      2*(z:ℝ)^Fintype.card (Slot I)/N := by
  have : NeZero (period u f) := ⟨(prod_pos fun _ _ => NeZero.pos _).ne'⟩
  rw [←slice_mean hp]
  apply (cmp slice_cycle (slice_unit h)).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast period_limit hd hf) zero_le_two) (Nat.cast_nonneg _)


end
end Linnik2.Sieve.Shell.Bins

end

/- BinSample -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype P] [LinearOrder P] [Fintype I] [DecidableEq I]
variable {u : P → ℕ} [∀ p, NeZero (u p)] {s : Sites I (Rings u)} {c : P → ℝ}
variable {k z N : ℕ} [NeZero N] {f : Slot I → Finset P} {D : Finset (Finset P)}
open Ram

omit [NeZero N] in
lemma sample_poly (s : Sites I (Rings u)) (c : P → ℝ) (D : Finset (Finset P))
    (x : ZMod N) :
    (∏ i, poly c D (oneSite s i) (sample u x)^2) =
      ∑ f ∈ family (Slot I) D, slice s c f x.val := by
  apply (plain s c D (fun _ => sample u x)).trans
  apply sum_congr rfl
  intro f _
  rw [reorder s c f (fun _ => sample u x)]
  simp only [slice,line,sample,Int.cast_natCast]

theorem sample_bound (h : Law (Rings u) c)
    (hp : Pairwise fun i j => (u i).Coprime (u j))
    (hd : ∀ A ∈ D, (∏ p ∈ A, u p) ≤ z) (s : Sites I (Rings u)) :
    |(𝔼 x : ZMod N, ∏ i, poly c D (oneSite s i) (sample u x)^2) -
      (𝔼 x, ∏ i, poly c D (oneSite s i) x^2)| ≤
      (D.card:ℝ)^Fintype.card (Slot I) * (2*(z:ℝ)^Fintype.card (Slot I)/N) := by
  simp_rw [sample_poly]
  rw [partial_sum,plain_tied,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun f hf => slice_limit h hp hd hf).trans_eq
  rw [sum_const,nsmul_eq_mul,family,Fintype.card_piFinset,prod_const,card_univ,Nat.cast_pow]


end
end Linnik2.Sieve.Shell.Bins

end

/- BinProduct -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype P] [LinearOrder P] [Fintype I] [DecidableEq I]
variable {u : P → ℕ} [∀ p, NeZero (u p)] {s : Sites I (Rings u)} {c : P → ℝ}
variable {k z N : ℕ} [NeZero N] {f : Slot I → Finset P} {D : Finset (Finset P)}
open Ram

lemma remainder (I : Type*) [Fintype I] {j : ℕ} (hj : j ≤ z)
    (hn : z^(4*Fintype.card I) ≤ N) :
    (j:ℝ)^Fintype.card (Slot I) * (2*(z:ℝ)^Fintype.card (Slot I)/N) ≤ 2 := by
  rw [←mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N)),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hj) _)
    (by positivity)).trans
  rw [←pow_add]
  simp only [Slot,Fintype.card_prod,Fintype.card_bool,
    show Fintype.card I * 2 + Fintype.card I * 2 = 4 * Fintype.card I by omega]
  exact_mod_cast hn

lemma actual (h : Law (Rings u) c) (hp : Pairwise fun i j => (u i).Coprime (u j))
    (hd : ∀ A ∈ D, (∏ p ∈ A, u p) ≤ z) (hj : D.card ≤ z)
    (h₀ : ∅ ∈ D) (hn : z^(4*Fintype.card I) ≤ N) (s : Sites I (Rings u)) :
    (𝔼 x : ZMod N, ∏ i, squareWeight c D (oneSite s i) (sample u x)) ≤
      (𝔼 x, ∏ i, squareWeight c D (oneSite s i) x) + 2 := by
  have l := le_of_abs_le ((sample_bound h hp hd s).trans (remainder I hj hn))
  have b := one_le_pow₀ (mass_lower h h₀) (n:=Fintype.card I)
  apply sub_le_iff_le_add'.mp
  simp only [squareWeight,prod_div_distrib,prod_const,card_univ]
  simp only [div_eq_mul_inv,←expect_mul,←sub_mul]
  exact (mul_le_mul_of_nonneg_right l (inv_nonneg.mpr (zero_le_one.trans b))).trans
    (mul_le_of_le_one_right zero_le_two (inv_le_one_of_one_le₀ b))


end
end Linnik2.Sieve.Shell.Bins

end

/- BinCoProduct -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype P] [LinearOrder P] [Fintype I] [DecidableEq I]
variable {u : P → ℕ} [∀ p, NeZero (u p)] {s : Sites I (Rings u)} {c : P → ℝ}
variable {k z N : ℕ} [NeZero N] {f : Slot I → Finset P} {D : Finset (Finset P)}
open Ram

theorem with_size {L K : ℕ} {b : P → Fin L} {d : P → ℕ}
    (hk : 0 < K)
    (h : Law (Rings u) c) (hp : Pairwise fun i j => (u i).Coprime (u j))
    (g : light (Rings u) b ((K:ℝ)/2))
    (e : D = sheet b (limits K))
    (hd : ∀ A ∈ D, (∏ p ∈ A, u p) ≤ z) (hj : D.card ≤ z)
    (h₀ : ∅ ∈ D) (hn : z^(4*Fintype.card I) ≤ N)
    (s : Sites I (Rings u)) (t : ∀ p, d p ≤ (univ.image (s p)).card) :
    (𝔼 x : ZMod N, ∏ i, squareWeight c D (oneSite s i) (sample u x)) ≤
      (const I K + 2) * residueCost I c d := by
  apply (actual h hp hd hj h₀ hn s).trans
  rw [add_mul,e]
  exact add_le_add (upper hk h g t)
    (le_mul_of_one_le_right zero_le_two (cost_one I h d))

omit [LinearOrder P] in
lemma eql (p q : DecidableEq P) {L : ℕ} (b : P → Fin L) (j : Fin L → ℕ) :
    @sheet P (Fin L) inferInstance inferInstance p inferInstance b j =
      @sheet P (Fin L) inferInstance inferInstance q inferInstance b j :=
  congrArg (fun r => @sheet P (Fin L) inferInstance inferInstance r inferInstance b j)
    (Subsingleton.elim p q)


end
end Linnik2.Sieve.Shell.Bins

end

/- BinFinal -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {S : Band} {N y : ℕ} [NeZero N]
open Real

def weight (S : Band) (y : ℕ) (t : Space (Rings S.num)) (x : ZMod N) :=
  squareWeight S.muler (cut S y) t (sample S.num x)

lemma cut_size (hy : 0 < y) (h : ∀ p, S.num p ≤ y) : (cut S y).card ≤ y^640 := by
  have g : cut S y ⊆ divisors S.num (y^640) := fun A ha => mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),cutoff_bound hy h ha⟩
  exact (card_le_card g).trans (card_divisors S.pair S.two _)

/-- Simultaneous Selberg correlation on an actual cyclic interval. The factor
for each prime is the Euler factor raised to the exact residue deficit. -/
theorem joint (hy : 0 < y) (h : ∀ p, S.num p ≤ y)
    (hn : (y^640)^(4*Fintype.card I) ≤ N)
    (s : Sites I (Rings S.num)) {d : S.Idx → ℕ}
    (t : ∀ p, d p ≤ (univ.image (s p)).card) :
    (𝔼 x : ZMod N, ∏ i, weight S y (oneSite s i) x) ≤
      (const I 40 + 2) * residueCost I S.muler d := by
  exact with_size (D:=cut S y) (z:=y^640) (b:=partition S y)
    (by decide : 0 < 40) S.law S.pair (grouped h)
    (eql (inferInstance : DecidableEq S.Idx)
      (fun x z => @LinearOrder.toDecidableEq S.Idx inferInstance x z) (partition S y) (limits 40))
    (fun _ ha => cutoff_bound hy h ha) (cut_size hy h)
    (empty_in (partition S y) (limits 40)) hn s t


end
end Linnik2.Sieve.Shell.Bins

end

/- BinGrid -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {N z : ℕ} [NeZero N] (S : Band)

lemma prepared (hy : 0 < z) (h : ∀ p, S.num p ≤ z) :
    Setup (fun _ : Fin 0 => 1) S.num (fun _ => 1)
      S.muler (cut S z) 1 (z^640) := by
  exact ⟨fun i => Fin.elim0 i, S.pair,fun _ i => Fin.elim0 i,le_rfl,
    fun _ => le_rfl,fun _ => le_rfl,S.law,empty_in (partition S z) (limits 40),
    fun _ ha => cutoff_bound hy h ha⟩

omit [Fintype I] [DecidableEq I] [Nonempty I] in
lemma at_site (t : S.Space) (z : ℕ) (x : ZMod N) (y : I → ZMod N) (k : I → Bool)
    (e : wrap (fun i => (y i).val) x = k) (i : I) :
    weight S z t (x-y i)-1 =
    centered S.muler (cut S z) (oneSite (S.positions t y k) i) (sample S.num x) := by
  unfold weight squareWeight centered poly
  congr 3
  exact sum_congr rfl fun A _ => prod_congr rfl fun p _ => tilted_col x (y i)
    (S.num p) (t p) (S.muler p) (congrFun e i)

theorem tilted_bound (hz : 0 < z) (hm : ∀ p, S.num p ≤ z)
    (t : S.Space) (y : I → ZMod N) {d : (I → Bool) → S.Idx → ℝ}
    (g : ∀ k, Collision (S.positions t y k) (d k)) :
    |Sieve.centered y (weight S z t)| ≤
      ∑ k, (truncateCost I N (z^640) + finePenalty I (Rings S.num) (d k)) := by
  let w (i : I) := (y i).val
  have j (x : ZMod N) : (∏ i, (weight S z t (x-y i)-1)) = ∑ k, zone w k x *
      ∏ i, centered S.muler (cut S z)
        (oneSite (S.positions t y k) i) (sample S.num x) := by
    simp only [zone,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
    exact prod_congr rfl fun i _ => at_site S t z x y (wrap w x) rfl i
  unfold Sieve.centered
  simp_rw [j,partial_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  obtain ⟨a,b,hb,e⟩ := zone_segment (n:=N) w k
  rw [e]
  have h := (prepared S hz hm).fine_window (cutoff_mass hm)
    (fun _ _ => 0) (g k) hb 1 a
  simp [blend,screen,spill,tail,univ_eq_empty (α:=Fin 0)] at h
  apply h.trans
  have l := cut_size hz hm
  have nn : 0 ≤ disc I N 1 1 (z^640) := by unfold disc cost; positivity
  simp only [truncateCost,Slot,Fintype.card_prod,Fintype.card_bool]
  gcongr


end
end Linnik2.Sieve.Shell.Bins

end

/- BinVolume -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable [Nonempty (WordSpace M m)] {ε : ℝ}
variable {n z : ℕ}

theorem binned_volume (h : Frame S n.factorial N A) (he : 0 ≤ ε)
    (hb : Safe n.factorial M m (exponent (Vertex I)) S.support ε)
    (hn : 0 < n) (hs : Outside n.factorial S.support) (hd : drift (Vertex I) n ≤ 1)
    (hz : 0 < z) (hm : ∀ p, S.num p ≤ z)
    (t : S.Space) :
    volume (shifts N A) (Bins.weight S z t-1) ≤ ceiling (Vertex I) N (z^640) n ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  rw [GridCS.expansion]
  apply le_trans _ (expect_const (univ_nonempty (α:=I → WordSpace M m)) _).le
  refine expect_le_expect fun v _ => ?_
  have e (u : I → WordSpace M m) := le_of_abs_le (Bins.tilted_bound S hz hm t
    (vertex (shifts N A) u v) (fun k => S.collide t _ k))
  apply (expect_le_expect (s:=univ) fun u _ => e u).trans
  rw [partial_sum,ceiling,←card_univ,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun k _ => h.piece he hb hn hs hd v k


end
end Linnik2.Cubes.Words

end

/- BinControl -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function
open scoped BigOperators
noncomputable section

open Filter Real
variable (I : Type*) [DecidableEq I] [Fintype I] {m : ℕ}

/-- Uniform box bound for boundedly many directions and an arbitrary residue sieve. -/
theorem bounded (hm : 2*exponent (Vertex I) < m) {ε : ℝ} (he : 0 < ε) :
    ∃ z₀ : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N] (y : ℕ), 0 < y → z₀ ≤ y^640 →
    ∀ S : Band, (∀ p, S.num p ≤ y) → Outside n.factorial S.support →
    S.support.card ≤ 2^(M^2) → (y^640)^(4*Fintype.card (Vertex I)+1) ≤ N →
    ∀ A : I → WordSpace M m → ℕ, Frame S n.factorial N A → ∀ t : S.Space,
      volume (shifts N A) (Bins.weight S y t-1) ≤ ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  let δ := ε / budget (Vertex I)
  have hp : 0 < δ := div_pos he (budget_pos _)
  have lim := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨z₀,hz₀,c⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (lim.eventually (eventually_ge_atTop (4/δ)))).exists
  refine ⟨z₀,?_⟩
  filter_upwards [safe exponent_pos hm hp,eventually_ge_atTop 1,
    lim.eventually (eventually_ge_atTop (48*price (Vertex I)/min δ 1))] with n a hn b
  have hd : drift (Vertex I) n ≤ min δ 1 := by
    have h := (div_le_iff₀ (lt_min hp zero_lt_one)).mp b
    rw [drift,←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact h.trans_eq (mul_comm _ _)
  filter_upwards [a,eventually_ge_atTop 1] with M ha hl
  have : NeZero M := ⟨by omega⟩
  intro N _ y hy h S hm hs hc hd₀ A v t
  let z := y^640
  have hz : 1 < z := hz₀.trans h
  have e : 4/(z:ℝ) ≤ δ := by
    rw [div_le_iff₀ (show (0:ℝ)<z by positivity),mul_comm δ]
    exact (div_le_iff₀ hp).mp (c.trans (Nat.cast_le.mpr h))
  apply (binned_volume v hp.le (ha S.support hs hc) hn hs
    (le_min_iff.mp hd).2 hy hm t).trans
  apply (ceiling_le (truncate_limit (show 0 < z by omega) hd₀ e) (le_min_iff.mp hd).1).trans
  exact le_of_eq (mul_div_cancel₀ ε (budget_pos _).ne')


end
end Linnik2.Cubes.Words

end

/- StrongCover -/
section
namespace Linnik2.Cubes.Full.Strong
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {k : ℕ}

def thick (B y r : ℕ) : ZMod N → ℝ :=
  Bins.weight (band B y) y (target B y r)

def major (B y : ℕ) : ZMod (wheel B*N) → ℝ :=
  lift (wheel B) (fun r x => scale B r * thick B y r x)

omit [NeZero N] in
lemma thick_nn (B y r : ℕ) (x : ZMod N) : 0 ≤ thick B y r x :=
  div_nonneg (sq_nonneg _) (zero_le_one.trans (mass_lower (band B y).law
    (Bins.empty_in (Bins.partition (band B y) y) (Bins.limits 40))))

omit [NeZero N] in
lemma thick_value {x : ZMod N} (hp : (r+wheel B*x.val).Prime)
    (hy : y < r+wheel B*x.val) :
    thick B y r x = mass (Rings (band B y).num) (band B y).muler (Bins.cut (band B y) y) := by
  let S := band B y
  have t : poly S.muler (Bins.cut S y) (target B y r) (sample S.num x) =
      mass (Rings S.num) S.muler (Bins.cut S y) :=
    sum_congr rfl fun _ _ => prod_congr rfl fun p _ =>
      col_off (S.muler p) (AP.off hp hy p)
  rw [thick,Bins.weight,squareWeight,t,sq,mul_self_div_self]

lemma floor_bound (g : Good B y) :
    Sieve.Shell.euler (primes y) / 2 ≤ residueMass B *
      mass (Rings (band B y).num) (band B y).muler (Bins.cut (band B y) y) := by
  rw [euler_band g.1 g.2.1,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((Bins.cutoff_mass (fun p => AP.top p)).trans_eq (mul_comm _ _)))
    (zero_le_one.trans (residue_ge B))


end
end Linnik2.Cubes.Full.Strong

end

/- StrongBounds -/
section
namespace Linnik2.Cubes.Full.Strong
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {k : ℕ}

omit [NeZero N] in
lemma dom (hy : Good B y) {x : ZMod N} (hx : r+wheel B*x.val ≤ y^k) :
    P B y r x ≤ costFactor k * thick B y r x := by
  obtain ⟨h,g,u,l,e⟩ := hy
  rw [P]
  split
  next a =>
    have j := log_le_log (Nat.cast_pos.mpr a.1.pos : (0:ℝ) < (r+wheel B*x.val:ℕ))
      (Nat.cast_le.mpr hx)
    rw [Nat.cast_pow,log_pow] at j
    have hr := zero_lt_one.trans_le (residue_ge B)
    rw [div_le_iff₀ hr]
    apply j.trans
    have w : exp (eulerMascheroniConstant-1) * log y / 2 ≤ residueMass B * thick B y r x := by
      rw [thick_value a.1 a.2]
      exact (div_le_div_of_nonneg_right e (by norm_num)).trans (floor_bound ⟨h,g,u,l,e⟩)
    rw [mul_assoc,mul_comm (thick ..)]
    apply le_trans _ (mul_le_mul_of_nonneg_left w (factor_pos k))
    unfold costFactor
    exact le_of_eq (by field_simp)
  exact mul_nonneg (factor_pos k) (thick_nn _ _ _ _)

def degree (I : Type*) [Fintype I] := 640*(4*Fintype.card (Vertex I)+33)

def powerCap (I : Type*) [Fintype I] := 2*degree I + 1

structure Bounds (I : Type*) [Fintype I] (B M m N y C : ℕ) : Prop where
  room : 2*N ≤ 2^(M^2)
  short : Fintype.card I*((m+1)*(C*2^(B*M))) < N
  lower : y^degree I ≤ N
  upper : N < (y+1)^degree I

omit [DecidableEq I] [NeZero N] in
lemma Bounds.progression (h : Bounds I B M m N y C) (g : Good B y) (hr : r < wheel B)
    {j : ℕ} (hj : j < N) :
    r + wheel B*j ≤ y^powerCap I := by
  have u := g.2.2.1
  have w : r + wheel B*j ≤ wheel B*N := by
    apply le_trans _ (Nat.mul_le_mul_left _ hj : wheel B*(j+1) ≤ wheel B*N)
    rw [Nat.mul_succ,add_comm]
    exact Nat.add_le_add le_rfl hr.le
  have v : y+1 ≤ y^2 := by nlinarith
  have yk := h.upper.le.trans (Nat.pow_le_pow_left v (degree I))
  rw [powerCap,pow_succ',pow_mul]
  exact w.trans (Nat.mul_le_mul g.2.1 yk)

omit [DecidableEq I] in
theorem dominate (h : Good B y) (g : Bounds I B M m N y C) (x : ZMod (wheel B*N)) :
    0 ≤ major B y x ∧ prime y x ≤ costFactor (powerCap I) * major B y x := by
  have : NeZero (wheel B) := ⟨(wheel_pos h.1).ne'⟩
  obtain ⟨⟨r,t⟩,rfl⟩ := (classes (wheel B) N).surjective x
  change 0 ≤ major B y (embed (wheel B) r.val t) ∧
    prime y (embed (wheel B) r.val t) ≤ costFactor (powerCap I) * major B y (embed (wheel B) r.val t)
  rw [major,lift_embed _ r.isLt,local_prime h r.isLt,mul_left_comm (costFactor _)]
  exact ⟨mul_nonneg (scale_nn _ _) (thick_nn _ _ _ _),
    mul_le_mul_of_nonneg_left (dom h (g.progression h r.isLt t.val_lt)) (scale_nn _ _)⟩


end
end Linnik2.Cubes.Full.Strong

end

/- StrongReady -/
section
namespace Linnik2.Cubes.Full.Strong
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {k : ℕ}

variable {ε : ℝ}

def Prepared (I : Type*) [Fintype I] [DecidableEq I] (B M m y : ℕ) (ε : ℝ) :=
  Good B y ∧ m+1 ≤ M ∧ ∀ (N : ℕ) [NeZero N] (C : ℕ),
    Bounds I B M m N y C → ∀ d : I → Fin m → ℕ, Forms B C d → ∀ r : ℕ,
    volume (fun i => leaps B N (d i) : I → WordSpace M m → ZMod N) (thick B y r-1) ≤ ε

theorem obtainable (I : Type*) [Fintype I] [DecidableEq I] (hm : 2*exponent (Vertex I) < m)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ᶠ y : ℕ in atTop,
      Prepared I n.factorial M m y ε := by
  obtain ⟨z₀,h⟩ := Words.bounded I hm he
  filter_upwards [h] with n hn
  filter_upwards [hn,eventually_ge_atTop (m+1)] with M hM hp
  filter_upwards [eventually_ge_atTop z₀,good_eventually (Nat.factorial_pos n)] with y h1 h2
  refine ⟨h2,hp,?_⟩
  intro N _ C g d l r
  have p := h2.2.2.1
  have sz : (y^640)^(4*Fintype.card (Vertex I)+1) ≤ N := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0<y)
      (show 640 * (4 * Fintype.card (Vertex I) + 1) ≤ degree I by unfold degree;omega)).trans g.lower
  have c : (band n.factorial y).support.card ≤ 2^(M^2) :=
    (band_count _ _).trans ((Nat.le_self_pow (by unfold degree;positivity : degree I ≠ 0) y).trans
      (g.lower.trans ((Nat.le_mul_of_pos_left N (by decide : 0 < 2)).trans g.room)))
  have grow (t : ℕ) (ht : t ≠ 0) : z₀ ≤ y^t := h1.trans (Nat.le_self_pow ht y)
  exact hM N y (zero_lt_one.trans p) (grow 640 (by decide)) _
    (fun v => AP.top v) (band_out _ _) c sz _ (Words.frame y l g.short g.room)
      (target n.factorial y r)


end
end Linnik2.Cubes.Full.Strong

end

/- StrongTest -/
section
namespace Linnik2.Cubes.Full.Strong
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {k : ℕ}

theorem Prepared.test [Nonempty I] (h : Prepared I B M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Bounds I B M m N y C)
    (d : I → Fin m → ℕ) (hd : Forms B C d)
    (u : I → ZMod N → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) :
    |𝔼 x : ZMod N, (thick B y r x-1) * ∏ i, probe M m B (d i) (u i) x| ≤
      R^Fintype.card I * σ := by
  have : NeZero M := ⟨by have := h.2.1; omega⟩
  exact GridCS.test hs hR (h.2.2 N C g d hd r) u hu

theorem class_bound [Nonempty I] [Nonempty J]
    (h : Prepared I B M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Bounds I B M m N y C)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) :
    |𝔼 x : ZMod N, (thick B y r x-1) *
      ∏ i, batch M B (d i) (u i) (embed (wheel B) r x)| ≤
      R^Fintype.card I * σ := by
  have ev (i : I) (j : J) (k : Fin m) : 2 ∣ d i j k := (hd (fun _ => j)).even i k
  simp only [batch_embed _ _ (ev _),prod_average,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro z _
  exact h.test hs hR g _ (hd z) (fun i => pull r (d i (z i)) (u i))
    (fun i _ => hu i _) r


end
end Linnik2.Cubes.Full.Strong

end

/- StrongGlobal -/
section
namespace Linnik2.Cubes.Full.Strong
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {k : ℕ}

lemma global_bound [NeZero (wheel B)] (hb : 0 < B) (f : ZMod (wheel B*N) → ℝ) (D : ℝ)
    (h : ∀ r : Fin (wheel B),
      |𝔼 x : ZMod N, (thick B y r.val x-1) * f (embed (wheel B) r.val x)| ≤ D) :
    |𝔼 x, (major B y x-omegaW B x) * f x| ≤ D := by
  rw [classes_avg]
  apply (abs_expect_le _ _).trans
  have e : (𝔼 r : Fin (wheel B), scale B r.val * D) = D := by
    rw [←expect_mul,mean_scale hb,one_mul]
  refine le_trans (expect_le_expect ?_) e.le
  intro r _
  simp only [major,omegaW,lift_embed _ r.isLt,←mul_sub_one,mul_assoc,←mul_expect,abs_mul,
    abs_of_nonneg (scale_nn _ _)]
  exact mul_le_mul_of_nonneg_left (h r) (scale_nn _ _)

variable [NeZero (wheel B)] [Nonempty I] [Nonempty J]

theorem period_test
    (h : Prepared I B M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Bounds I B M m N y C)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R)
    (v : ℕ → ℝ) (hv : ∀ r < wheel B, |v r| ≤ 1) :
    |𝔼 x, (major B y x-omegaW B x) * (v (x.val % wheel B) *
      ∏ i, batch M B (d i) (u i) x)| ≤ R^Fintype.card I * σ := by
  apply global_bound h.1.1
  intro r
  simp only [embed_id r.isLt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt,
    mul_left_comm _ (v _),←mul_expect,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv _ r.isLt)).trans
    (class_bound h hs hR g d hd u hu r.val)


end
end Linnik2.Cubes.Full.Strong

end
