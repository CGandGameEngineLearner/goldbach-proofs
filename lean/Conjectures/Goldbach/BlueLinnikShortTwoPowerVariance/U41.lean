import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U40
import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.DimensionOneLowerFactor
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger041 for the common LinnikFiveUnconditional environment.

/- BasinScale -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
open Full.Half (power_fit dilation)
def SpanReach (f : ℕ → ℕ) : Prop :=
  Tendsto f atTop atTop ∧ ∀ᶠ X : ℕ in atTop, (f X:ℝ) ≤ (X:ℝ)^(0.126430:ℝ)

lemma SpanReach.at_scale {f : ℕ → ℕ} (hf : SpanReach f)
    (hb : 0 < B) (hE : Rill.Turan E) :
    ∀ᶠ N : ℕ in atTop,
      AtBasin B N (f (wheel B*N)) ((N:ℝ)^(0.0000001:ℝ)) E := by
  have hw := wheel_pos hb
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.0000001)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hN := dilation hw
  have hg := hf.1.comp hN
  filter_upwards [Rill.Spate.epoch E hE,ht.eventually_ge_atTop (wheel B), hg.eventually_ge_atTop 2,
    hN.eventually hf.2,hg.eventually (sharp_mass hb),hN.eventually cheap,
    power_fit (W:=wheel B) 1 (by norm_num : (0.126430:ℝ)<0.1264301)]
      with N he h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨he,h₁,h₂,?_,h₄,h₅⟩
  rw [one_mul] at h₆
  change (f (wheel B*N):ℝ) ≤ (↑(wheel B*N:ℕ):ℝ)^(0.126430:ℝ) at h₃
  refine h₃.trans (h₆.le.trans_eq ?_)
  rw [←rpow_mul_natCast (Nat.cast_nonneg N)]
  congr 1
  norm_num

end
end Linnik2.Cubes.Words

end

/- BasinMeasured -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
open Full.Half (dilation fits deep_count)
lemma basin_attain (hm : 16384 < m) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, 1 ≤ M ∧
      ∀ (N y C : ℕ) [NeZero N] {T E : ℝ},
      Room Bool n.factorial M m N (Skew.Band.smoothLength (wheel n.factorial*N)) C →
      AtBasin n.factorial N y T E → T^9999944/N ≤ ε →
      Measured Bool n.factorial M m N y C (chargeK*ε) := by
  let : Nonempty (Vertex Bool) := ⟨⟨∅,by simp⟩⟩
  have lim := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hdeep := deep_count.trans_lt hm
  filter_upwards [safe exponent_pos hdeep he,eventually_ge_atTop 1,
    lim.eventually (eventually_ge_atTop (48*price (Vertex Bool)/min ε 1))] with n a hn b
  have hd : drift (Vertex Bool) n ≤ min ε 1 := by
    have h := (div_le_iff₀ (lt_min he zero_lt_one)).mp b
    rw [drift,←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact h.trans_eq (mul_comm _ _)
  filter_upwards [a,eventually_ge_atTop 1,spike_eventual (Nat.factorial_pos n)
    (by omega : 528 < m) he] with M ha hM ht
  let : NeZero M := ⟨by omega⟩
  refine ⟨hM,?_⟩
  intro N y C _ T E g v he'
  have hh := v.age.tiny v.limit (by decide)
  have hc : (band n.factorial y).support.card ≤ 2^(M^2) :=
    (band_count _ _).trans (hh.trans ((Nat.le_mul_of_pos_left N (by decide : 0 < 2)).trans g.capacity))
  refine ⟨hM,?_⟩
  intro d l r hr hr'
  have h := frame y l g.short g.capacity
  exact h.volume_basin v he.le (ha _ (band_out _ _) hc) hn (le_min_iff.mp hd).2
    (le_min_iff.mp hd).1 vertex_four hr hr' he' (ht N g.capacity)

end
end Linnik2.Cubes.Words

end

/- BasinReach -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
open Full.Half (dilation fits)

theorem SpanReach.measured {f : ℕ → ℕ} (hf : SpanReach f)
    (hm : 16384 < m) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Measured Bool n.factorial (span n.factorial (wheel n.factorial*N)) m N
        (f (wheel n.factorial*N)) (n*2^n.factorial) ε := by
  let δ := ε/chargeK
  have hd := div_pos he chargeK_pos
  obtain ⟨E,hE⟩ := Rill.turan
  filter_upwards [basin_attain hm hd] with n hn
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.0000001)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [fits hw hb (n*2^n.factorial) m,((span_grows hb).comp (dilation hw)).eventually hn,
    hf.at_scale hb hE,ht.eventually_ge_atTop (1/δ)] with N hg ha hs ht
  intro _
  have h := ha.2 N (f (wheel n.factorial*N)) _ hg hs (basin_rounding hs.age hd ht)
  rwa [mul_div_cancel₀ ε chargeK_pos.ne'] at h

end
end Linnik2.Cubes.Words

end

/- OxbowGlobal -/
section
namespace Linnik2.Cubes.Full.Oxbow
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
open Half (sharp depth dilation)
open Linnik2.Skew.Band.Mean (span span_grows)
variable {F : ℕ → ℕ} {ε : ℝ}
theorem steep_test [Nonempty I] (h : Measured I B M m N y C (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R)
    (d : I → Fin m → ℕ) (hd : Forms B C d)
    (u : I → ZMod N → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) (hr : 0 < r) (hr' : r < wheel B) :
    |𝔼 x : ZMod N, (steep B y r x-1) * ∏ i, probe M m B (d i) (u i) x| ≤
      R^Fintype.card I * σ := by
  have : NeZero M := ⟨by have := h.1; omega⟩
  exact GridCS.test hs hR (h.2 d hd r hr hr') u hu

theorem class_bound [Nonempty I] [Nonempty J]
    (h : Measured I B M m N y C (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) (hr : 0 < r) (hr' : r < wheel B) :
    |𝔼 x : ZMod N, (steep B y r x-1) *
      ∏ i, batch M B (d i) (u i) (embed (wheel B) r x)| ≤
      R^Fintype.card I * σ := by
  have ev (i : I) (j : J) (k : Fin m) : 2 ∣ d i j k := (hd (fun _ => j)).even i k
  simp only [batch_embed _ _ (ev _),prod_average,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro z _
  exact steep_test h hs hR _ (hd z) (fun i => pull r (d i (z i)) (u i))
    (fun i _ => hu i _) r hr hr'

lemma global_bound [NeZero (wheel B)] (hb : 0 < B) (f : ZMod (wheel B*N) → ℝ) (D : ℝ)
    (h : ∀ r : Fin (wheel B), 0 < r.val →
      |𝔼 x : ZMod N, (steep B y r.val x-1) * f (embed (wheel B) r.val x)| ≤ D) :
    |𝔼 x, (sharp B y x-omegaW B x) * f x| ≤ D := by
  rw [classes_avg]
  apply (abs_expect_le _ _).trans
  have e : (𝔼 r : Fin (wheel B), scale B r.val * D) = D := by
    rw [←expect_mul,mean_scale hb,one_mul]
  refine le_trans (expect_le_expect ?_) e.le
  intro r _
  simp only [sharp,omegaW,lift_embed _ r.isLt,←mul_sub_one,mul_assoc,←mul_expect,abs_mul,
    abs_of_nonneg (scale_nn _ _)]
  by_cases hr : 0 < r.val
  · exact mul_le_mul_of_nonneg_left (h r hr) (scale_nn _ _)
  have hs : scale B r.val = 0 := by
    have hz : r.val = 0 := by omega
    have hw : wheel B ≠ 1 := by unfold wheel; omega
    simp [scale,hz,hw]
  rw [hs,zero_mul,zero_mul]

variable [NeZero (wheel B)] [Nonempty I] [Nonempty J]

theorem period_test (hb : 0 < B)
    (h : Measured I B M m N y C (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R)
    (v : ℕ → ℝ) (hv : ∀ r < wheel B, |v r| ≤ 1) :
    |𝔼 x, (sharp B y x-omegaW B x) * (v (x.val % wheel B) *
      ∏ i, batch M B (d i) (u i) x)| ≤ R^Fintype.card I * σ := by
  apply global_bound hb
  intro r hr
  simp only [embed_id r.isLt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt,
    mul_left_comm _ (v _),←mul_expect,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv _ r.isLt)).trans
    (class_bound h hs hR d hd u hu r.val hr r.isLt)

theorem deep_test
    (h : Measured I n.factorial M m N y (n*2^n.factorial) (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R)
    (a : I → Fin m → ℕ) (ha : ∀ i k, 0 < a i k) (hc : ∀ i k, a i k ≤ n)
    (u : I → ZMod (wheel n.factorial*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R)
    (v : ℕ → ℝ) (hv : ∀ r < wheel n.factorial, |v r| ≤ 1) :
    |𝔼 x, (sharp n.factorial y x-omegaW n.factorial x) * (v (x.val % wheel n.factorial) *
      ∏ i, dyads (M*n.factorial) (a i) (u i) x)| ≤ R^Fintype.card I * σ := by
  have : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  simp only [decompose]
  exact period_test (Nat.factorial_pos n) h hs hR _ (valid_labels a ha hc) u hu v hv

end
end Linnik2.Cubes.Full.Oxbow

end

/- OxbowDuo -/
section
namespace Linnik2.Cubes.Full.Oxbow
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
open Half (sharp depth dilation)
open Linnik2.Skew.Band.Mean (span span_grows)
variable {F : ℕ → ℕ} {ε : ℝ}
open Half (blockMean block_bound test train test_bound close_block changed_pair pair_close)
variable {k h j : ℕ} {a : J → ℕ}
def residual (F : ℕ → ℕ) (B N : ℕ) (x : ZMod (wheel B*N)) :=
  sharp B (F (wheel B*N)) x - omegaW B x

theorem duo_limit (hF : SpanReach F) (hk : 16384 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ h j : ℕ,
    0 < h → h ≤ n → 0 < j → j ≤ n → ∀ f g : Dom n N → ℝ,
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |𝔼 x, residual F n.factorial N x * (blockMean (depth n N) k h f x *
      blockMean (depth n N) k j g x)| ≤ ε := by
  filter_upwards [hF.measured hk (pow_pos he (2^Fintype.card Bool))] with n hn
  filter_upwards [hn] with N hN
  intro iN h j hh ha hj hb f g hf hg
  let a := fun i : Bool => if i then (fun _ : Fin k => j) else (fun _ : Fin k => h)
  let z := fun i : Bool => if i then g else f
  have h₁ : ∀ i k, 0 < a i k := by intro i t;unfold a;split;exact hj;exact hh
  have h₂ : ∀ i k, a i k ≤ n := by intro i t;unfold a;split;exact hb;exact ha
  have h₃ : ∀ i x, |z i x| ≤ 1 := by intro i x;unfold z;split;exact hg x;exact hf x
  have H := deep_test (@hN iN) he.le zero_lt_one a h₁ h₂ z h₃ (fun _ => 1) (fun _ _ => by norm_num)
  simp only [one_pow,one_mul] at H
  unfold residual blockMean Half.depth
  simpa only [a,z,Fintype.prod_bool,↓reduceIte,Bool.false_eq_true,mul_comm] using H

end
end Linnik2.Cubes.Full.Oxbow

end

/- OxbowWeight -/
section
namespace Linnik2.Cubes.Full.Oxbow
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
open Half (sharp depth dilation)
open Linnik2.Skew.Band.Mean (span span_grows)
variable {F : ℕ → ℕ} {ε : ℝ}
open Half (blockMean block_bound test train test_bound close_block changed_pair pair_close)
variable {k h j : ℕ} {a : J → ℕ}
lemma sharp_nn (hb : 0 < B) (hy : 1 < y) [NeZero (wheel B)] (x : ZMod (wheel B*N)) :
    0 ≤ sharp B y x := by
  rw [Half.normalized hb,Half.den,←mass_id]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (zero_le_one.trans (residue_ge B))
    (zero_le_one.trans (mass_lower (band B y).law ((band B y).prepare hy).zero)))

theorem weight_bound (hF : SpanReach F) (hk : 16384 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      (𝔼 x, |residual F n.factorial N x|) ≤ 3 := by
  filter_upwards [duo_limit hF hk zero_lt_one,eventually_ge_atTop 1] with n hn hn'
  have hb := Nat.factorial_pos n
  have hh := dilation (wheel_pos hb)
  filter_upwards [hn,(hF.1.comp hh).eventually_ge_atTop 2,
    ((span_grows hb).comp hh).eventually_ge_atTop 1] with N hN hv ht
  intro _
  have h₀ : 0 < Half.depth n N := Nat.mul_pos ht hb
  let : NeZero (Half.depth n N) := ⟨h₀.ne'⟩
  have h₁ := hN 1 1 zero_lt_one hn' zero_lt_one hn' (fun _ => 1) (fun _ => 1)
    (by simp) (by simp)
  simp only [blockMean,dyads,expect_const univ_nonempty,mul_one] at h₁
  have h0 : ∀ x : Dom n N, 0 ≤ omegaW n.factorial x := fun _ => scale_nn _ _
  unfold residual at h₁ ⊢
  have hy : 1 < F (wheel n.factorial*N) := hv
  calc
    _ ≤ 𝔼 x : Dom n N, (sharp n.factorial (F (wheel n.factorial*N)) x + omegaW n.factorial x) :=
      expect_le_expect fun x _ => (abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg (sharp_nn hb hy _),abs_of_nonneg (h0 _)])
    _ ≤ _ := by
      rw [expect_sub_distrib,Half.wheel_mean hb] at h₁
      rw [expect_add_distrib,Half.wheel_mean hb]
      linarith only [(abs_le.mp h₁).2]

end
end Linnik2.Cubes.Full.Oxbow

end

/- OxbowSquare -/
section
namespace Linnik2.Cubes.Full.Oxbow
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
open Half (sharp depth dilation)
open Linnik2.Skew.Band.Mean (span span_grows)
variable {F : ℕ → ℕ} {ε : ℝ}
open Half (blockMean block_bound test train test_bound close_block changed_pair pair_close)
variable {k h j : ℕ} {a : J → ℕ}
theorem pair_limit (hF : SpanReach F) (hk : 16384 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ h j : ℕ,
    0 < h → h ≤ n → 0 < j → j ≤ n → ∀ f g : Dom n N → ℝ,
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |𝔼 x, residual F n.factorial N x * (test (wheel n.factorial*N) k h f x *
      test (wheel n.factorial*N) k j g x)| ≤ ε := by
  have ha : 0 < ε/7 := by positivity
  filter_upwards [duo_limit hF hk ha,weight_bound hF hk] with n hn hW
  have hb := Nat.factorial_pos n
  filter_upwards [hn,hW,(dilation (wheel_pos hb)).eventually
    (close_block k hb ha)] with N hN hw hX
  intro _ h j a b c d f g hf hg
  have hh : 0 < depth n N := Nat.mul_pos hX.1 hb
  let : NeZero (depth n N) := ⟨hh.ne'⟩
  let : NeZero (span 1 (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  refine (changed_pair ha ?_ hw (hN h j a b c d f g hf hg)).trans_eq (by ring)
  exact fun x => pair_close (hX.2.2 _ _ hf x) (hX.2.2 _ _ hg x) (test_bound _ _ hg _)
    (block_bound (M:=depth n N) _ _ hf _)

open Half (mixed_square line_sum)
theorem priced_square (hF : SpanReach F) (hk : 16384 < k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    |𝔼 x, residual F n.factorial N x * train k a u x ^ 2| ≤ (Fintype.card J:ℝ)^2 * ε := by
  filter_upwards [pair_limit hF hk he,eventually_ge_atTop (∑ i, a i)] with n hn hh
  filter_upwards [hn] with N hN
  intro _ u hu
  exact mixed_square (f:=fun i => test _ k (a i) (u i)) fun i j =>
    hN _ _ (ha i) ((line_sum a i).trans hh) (ha j) ((line_sum a j).trans hh)
      _ _ (hu i) (hu j)

end
end Linnik2.Cubes.Full.Oxbow

end

/- SedgeTransfer -/
section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R ε : ℝ}

open Half (Invariant center_cancel delta_center center_energy duplicate modulus
  wheelWeight omega_eq half_ok modulus_all double_train average_inv class_le train_bound
  weight_inv train)
variable {T : ℕ} {f : ZMod X → ℝ} {a : J → ℕ}

open Half (combine_price)

lemma cutoff_reach : SpanReach smoothLength := by
  refine ⟨grows,?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hX
  have he : size Skew.Band.Willow.a = 0.126430 := by norm_num [size,Skew.Band.Willow.a]
  exact (cutoff_size hX (size Skew.Band.Willow.a)).trans_eq (by rw [he])

theorem priced_square (hk : 16384 < k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    |𝔼 x, (rootCost n.factorial (wheel n.factorial*N) x-omegaW n.factorial x) *
      train k a u x ^ 2| ≤ (Fintype.card J:ℝ)^2 * ε := by
  filter_upwards [Oxbow.priced_square cutoff_reach hk ha he] with n hn
  filter_upwards [hn] with N hN
  intro _ u hu
  have h := hN u hu
  simp only [Oxbow.residual,Half.normalized (Nat.factorial_pos n)] at h
  exact h

theorem centered_price (hk : 16384 < k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {T : ℕ},
      T ∣ wheel n.factorial*N → covers K T →
      ∀ u : J → Dom n N → ℝ, (∀ i, Centered T (u i)) → (∀ i x, |u i x| ≤ 1) →
      2 * (𝔼 x, P (wheel n.factorial*N) x * train k a u x) ≤
        4.09754 + (𝔼 x, omegaW n.factorial x * train k a u x^2) + ε := by
  let L := (Fintype.card J:ℝ)
  let δ := ε/(2*L+L^2+1)
  have hL : 0 ≤ L := by unfold L; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := priced_linear (k:=k) (by omega) ha hδ
  refine ⟨K,?_⟩
  filter_upwards [priced_square hk ha hδ] with n hn
  have hb := Nat.factorial_pos n
  have ht := dilation (wheel_pos hb)
  filter_upwards [hn,ht.eventually (hK _ hb),ht.eventually (projected hb)] with N hN h₁ h₂
  intro _ T hT ht' u hu hv
  have ha' : |𝔼 x, charge n.factorial _ x * train k a u x| ≤ L*δ := h₁ hT ht' u hu hv
  refine (combine_price (by norm_num : (0:ℝ)<4.09754) (h₂ _) ha' (hN u hv)).trans ?_
  refine add_le_add le_rfl ?_
  change 2*(L*δ)+L^2*δ ≤ ε
  have h : (2*L+L^2+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]

theorem transfer409754 (hk : 16384 < k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    2 * (𝔼 x, (P (wheel n.factorial*N) x - omegaW n.factorial x) * train k a u x) ≤
      4.09754 + (𝔼 x, omegaW n.factorial x * train k a u x^2) + ε := by
  have h : 0 < ε/3 := by positivity
  obtain ⟨K,hK⟩ := centered_price (a:=duplicate a) hk (fun i => ha i.1) h
  filter_upwards [hK,eventually_ge_atTop K] with n hn hK'
  have hm := dilation (wheel_pos (Nat.factorial_pos n))
  have hp := uniform_inv (T:=modulus n) (Fintype.card J) (by positivity) h
  filter_upwards [hn,hm.eventually hp,
    hm.eventually ((span_grows zero_lt_one).eventually_ge_atTop 1)] with N hN hw h₁
  intro _ hd u hu
  have ht : modulus n ∣ wheel n.factorial*N := Nat.mul_dvd_mul_left _ hd
  let : NeZero (span 1 (wheel n.factorial*N)) := ⟨by omega⟩
  have hω : omegaW n.factorial (N:=N) = wheelWeight (modulus n) (wheel n.factorial*N) :=
    funext omega_eq
  have h₂ := half_ok (modulus n) hu
  have hc := hN ht (modulus_all hK') _ h₂.1 h₂.2
  rw [double_train] at hc
  have hf := hw ht _ (average_inv _ (train k a u)) (class_le _ (train_bound a k hu))
  have hg := weight_inv ht
  rw [←hω] at hf hg
  refine (release hg (fun _ => scale_nn _ _) hf hc).trans_eq ?_
  ring

end
end Linnik2.Cubes.Full.Willow.Rect

end

/- SedgeResult -/
section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R ε : ℝ}

open Half (train train_bound)
variable {a : J → ℕ}

theorem unfiltered409754 (hk : 16384 < k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    2 * (𝔼 x, (Half.P (wheel n.factorial*N) x - omegaW n.factorial x) * train k a u x) ≤
      4.09754 + (𝔼 x, omegaW n.factorial x * train k a u x^2) + ε := by
  have h : 0 < ε/3 := by positivity
  filter_upwards [transfer409754 hk ha h] with n hn
  have hm := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hm.eventually (prime_error (Fintype.card J) (by positivity) h),
    hm.eventually ((span_grows zero_lt_one).eventually_ge_atTop 1)] with N hN hw h₁
  intro _ hd u hu
  let : NeZero (span 1 (wheel n.factorial*N)) := ⟨by omega⟩
  have h₂ := hN hd u hu
  have hc := (abs_le.mp (hw _ (train_bound a k hu))).2
  have eq (x : Dom n N) : Half.P (wheel n.factorial*N) x - omegaW n.factorial x =
      (Half.P (wheel n.factorial*N) x - P (wheel n.factorial*N) x) +
      (P (wheel n.factorial*N) x - omegaW n.factorial x) := by ring
  simp only [eq,add_mul,expect_add_distrib]
  linarith only [hc,h₂]

end
end Linnik2.Cubes.Full.Willow.Rect

end

/- OxbowStrides -/
section
namespace Linnik2.Cubes.Full.Oxbow
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
open Half (sharp depth dilation)
open Linnik2.Skew.Band.Mean (span span_grows)
variable {F : ℕ → ℕ} {ε : ℝ}
open Half (blockMean block_bound test train test_bound close_block changed_pair pair_close)
variable {k h j : ℕ} {a : J → ℕ}
variable {d : ℕ}
open Half (strideDepth probeList split_multi valid_multi)

theorem two_multi (hF : SpanReach F) (hd : 0 < d) (hm : 16384 < m) (hs : 0 < σ) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b = n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : Bool → Fin m → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : Bool → ZMod (wheel n.factorial*N) → ℝ, (∀ i x, |u i x| ≤ R) →
    ∀ v : ℕ → ℝ, (∀ r < wheel n.factorial, |v r| ≤ 1) →
    |𝔼 x, (sharp n.factorial (F (wheel n.factorial*N)) x-omegaW n.factorial x) * (v (x.val % wheel n.factorial) *
      ∏ i, probeList (strideDepth b n N) d (a i) (u i) x)| ≤ R^2 * σ := by
  filter_upwards [hF.measured hm (pow_pos hs (2^Fintype.card Bool))] with n h
  intro b he
  have hp : 0 < d*b := he.symm ▸ Nat.factorial_pos n
  let : NeZero b := ⟨(Nat.pos_of_mul_pos_left hp).ne'⟩
  have hb := Nat.factorial_pos n
  filter_upwards [h] with N hN
  intro iN a ha hc u hu v hv
  simp only [strideDepth,split_multi,he]
  exact period_test hb (@hN iN) hs.le hR _ (valid_multi hd he a ha hc) u hu v hv

end
end Linnik2.Cubes.Full.Oxbow

end

/- OxbowMulti -/
section
namespace Linnik2.Cubes.Full.Oxbow
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
open Half (sharp depth dilation)
open Linnik2.Skew.Band.Mean (span span_grows)
variable {F : ℕ → ℕ} {ε : ℝ}
open Half (blockMean block_bound test train test_bound close_block changed_pair pair_close)
variable {k h j : ℕ} {a : J → ℕ}
variable {d : ℕ}
open Half (strideDepth probeList fullTest close_probe list_cap fullTest_bound rowSum mixed_square line_sum)

theorem duo_probe (hF : SpanReach F) (hd : 0 < d) (hk : 16384 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b = n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ h j : Fin k → ℕ,
    (∀ t, 0 < h t) → (∀ t, h t ≤ n) → (∀ t, 0 < j t) → (∀ t, j t ≤ n) → ∀ f g : Dom n N → ℝ,
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |𝔼 x, residual F n.factorial N x * (probeList (strideDepth b n N) d h f x *
      probeList (strideDepth b n N) d j g x)| ≤ ε := by
  filter_upwards [two_multi hF hd hk he zero_lt_one] with n hn
  intro b hb
  filter_upwards [hn b hb] with N hN
  intro _ h j hh ha hj hb f g hf hg
  let a := fun i : Bool => if i then j else h
  let z := fun i : Bool => if i then g else f
  have h₁ : ∀ i t, 0 < a i t := by intro i;unfold a;split;exact hj;exact hh
  have h₂ : ∀ i t, a i t ≤ n := by intro i;unfold a;split;exact hb;exact ha
  have h₃ : ∀ i x, |z i x| ≤ 1 := by intro i x;unfold z;split;exact hg x;exact hf x
  have H := hN a h₁ h₂ z h₃ (fun _ => 1) (fun _ _ => by norm_num)
  simp only [one_pow,one_mul] at H
  unfold residual
  simpa only [a,z,Fintype.prod_bool,↓reduceIte,Bool.false_eq_true,mul_comm] using H

theorem probe_limit (hF : SpanReach F) (hd : 0 < d) (hk : 16384 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ h j : Fin k → ℕ,
    (∀ t, 0 < h t) → (∀ t, h t ≤ n) → (∀ t, 0 < j t) → (∀ t, j t ≤ n) → ∀ f g : Dom n N → ℝ,
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |𝔼 x, residual F n.factorial N x * (fullTest (wheel n.factorial*N) d h f x *
      fullTest (wheel n.factorial*N) d j g x)| ≤ ε := by
  have ha : 0 < ε/7 := by positivity
  filter_upwards [duo_probe hF hd hk ha,eventually_ge_atTop d,weight_bound hF hk] with n hn h₀ hW
  obtain ⟨b,hb'⟩ := Nat.dvd_factorial hd h₀
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (hb' ▸ Nat.factorial_pos n : 0 < d*b)
  have hx := close_probe k hd hpos ha
  rw [←hb'] at hx
  have hb := Nat.factorial_pos n
  filter_upwards [hn b hb'.symm,hW,(dilation (wheel_pos hb)).eventually
    hx] with N hN hw hX
  intro _ h j aa ab ac ad f g hf hg
  have hh : 0 < strideDepth b n N := Nat.mul_pos hX.1 hpos
  let : NeZero (strideDepth b n N) := ⟨hh.ne'⟩
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  refine (changed_pair ha ?_ hw (hN h j aa ab ac ad f g hf hg)).trans_eq (by ring)
  exact fun x => pair_close (hX.2.2 _ _ hf x) (hX.2.2 _ _ hg x) (fullTest_bound _ hg _)
    (list_cap (M:=strideDepth b n N) _ _ hf _)

variable {a : J → Fin k → ℕ}

theorem multi_square (hF : SpanReach F) (hd : 0 < d) (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    |𝔼 x, residual F n.factorial N x * rowSum d a u x ^ 2| ≤ (Fintype.card J:ℝ)^2 * ε := by
  filter_upwards [probe_limit hF hd hk he,eventually_ge_atTop (∑ i, ∑ j, a i j)] with n hn hh
  filter_upwards [hn] with N hN
  intro _ u hu
  exact mixed_square (f:=fun i => fullTest _ d (a i) (u i)) fun i j =>
    hN _ _ (ha i) (fun t => (line_sum (a i) t).trans ((line_sum (fun r => ∑ j, a r j) i).trans hh)) (ha j) (fun t => (line_sum (a j) t).trans ((line_sum (fun r => ∑ j, a r j) j).trans hh))
      _ _ (hu i) (hu j)

end
end Linnik2.Cubes.Full.Oxbow

end

/- DuskOrder -/
section
namespace Linnik2.Cubes.Full.Willow
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
variable {B X : ℕ}

lemma old_limit (X : ℕ) : limit X ≤ Skew.Band.Crown.Mean.limit X := by
  unfold limit Skew.Band.Crown.Mean.limit Skew.Band.Willow.ceiling Skew.Band.Crown.ceiling
  apply Nat.succ_le_succ
  apply Nat.floor_mono
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (log_natCast_nonneg _))

lemma old_mul {a b : ℝ} {x : ZMod X} (h : a * P X x = b * P X x) :
    a * Crown.P X x = b * Crown.P X x := by
  rw [Crown.P,prime]
  split
  next hx =>
    rw [P,prime,ite_eq_left ⟨hx.1,(old_limit X).trans_lt hx.2⟩] at h
    exact h
  rw [mul_zero,mul_zero]

lemma L_on_old_prime (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ (x : ZMod X), L B X x * Crown.P X x = base B X * Crown.P X x := by
  filter_upwards [L_on_prime hb] with X h
  exact fun x => old_mul (h x)

end
end Linnik2.Cubes.Full.Willow

end

/- DuskCost -/
section
section
namespace Linnik2.Cubes.Full.Willow.Rect
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Willow.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew
variable {w d : ℕ} [NeZero w] {l : (ZMod w)ˣ}

def unitProfile (_j : ℕ) (_X : ℕ) (_q : ℕ) := (1 : ℝ)
lemma units_abs {q : ℕ} {j : ℕ} (_ : j ≤ 124) (_ : 0 < log X) (_ : q ∈ Skew.Band.Sedge.pack 124 X) :
    |unitProfile j X q| ≤ 5 := by norm_num [unitProfile]

theorem colored_V (l : (ZMod w)ˣ) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], (𝔼 x, Crown.color l x * V X x^2) ≤ price X + 2 := by
  have hp : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos w))
  filter_upwards [large,estimate_V,stripe_eval w 5 (by norm_num) (inv_pos.mpr hp)]
    with X H hV h
  intro _
  have ht := single_paint l (V X) (ε:=(w.totient:ℝ)⁻¹) (by
    unfold V Skew.Band.Sedge.carrier
    exact h (f:=fun _ => 1) (Skew.Band.Sedge.pack_small H) (fun _ _ => by norm_num) l)
  rw [mul_sub,mul_inv_cancel₀ hp.ne'] at ht
  change (𝔼 x, color l x * V X x^2) ≤ price X + 2
  simp only [color,mul_assoc,←mul_expect]
  linarith only [ht,hV.1]

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

def risk (X : ℕ) [NeZero X] (l : (ZMod w)ˣ) :=
  (log X - 2*capital X)*(𝔼 x : ZMod X, Crown.color l x * Crown.P X x) + 𝔼 x : ZMod X, Crown.color l x * V X x ^ 2

theorem risk_bound (l : (ZMod w)ˣ) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], risk X l ≤ 0.5180505 * log X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,gain_at,colored_V l,cap_bounds,
    Crown.colored_PNT l (by norm_num : (0:ℝ)<0.00000001),ht.eventually_ge_atTop 10000000] with X H hg hV hC hp hx
  change 10000000 ≤ log X at hx
  intro _
  have ht : |log X - 2*capital X| ≤ 21*log X := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hC.1,H.log]
  have he := mul_le_mul ht hp (abs_nonneg _) (by linarith [H.log])
  rw [←abs_mul] at he
  unfold risk
  linarith only [(abs_le.mp he).2,hg,hx,hV]

lemma risk_point (u v c L a b r s : ℝ) (hc : 0 ≤ c) (hu : u^2 ≤ L*u) (hv : v*u = r*u) :
    c * ((a+b*s)*u-a*v)^2 ≤
      a^2 * ((L-2*r)*(c*u) + c*v^2) +
      2*a*b*(L-r)*(c*u*s) + b^2*L*(c*u*s^2) := by
  have h := mul_le_mul_of_nonneg_left hu (mul_nonneg hc (sq_nonneg (a+b*s)))
  linear_combination h - 2*c*a*(a+b*s)*hv

def joint (α β : ℝ) (l : (ZMod w)ˣ) (A : Set (ZMod X)) [NeZero X] (x : ZMod X) :=
  (α + β*(Ink.mask A x-Crown.share l A))*Crown.P X x - α*V X x

omit [NeZero w] in
theorem joint_variance [NeZero X] (H : Large X) (l : (ZMod w)ˣ)
    (hp : 0 < 𝔼 x : ZMod X, Crown.color l x * Crown.P X x) (A : Set (ZMod X)) (α β : ℝ) :
    (𝔼 x, Crown.color l x * joint α β l A x ^2) ≤
      α^2 * risk X l + β^2*log X*((𝔼 x : ZMod X, Crown.color l x * Crown.P X x) *
        (Crown.share l A*(1-Crown.share l A))) := by
  have h := expect_le_expect (s := univ) (fun x _ =>
    risk_point _ _ _ _ α β _ (Ink.mask A x - Crown.share l A)
      (Crown.color_nn l x) (Crown.P_square x) (old_mul (V_on_prime H x)))
  simp only [expect_add_distrib,←mul_expect] at h
  rw [Crown.share_center l A hp,mul_zero,add_zero,Crown.share_variance l A hp] at h
  exact h

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

def jointPrice (α β t : ℝ) := 4.09754 * α^2 + 7.90953 * β^2 * (t*(1-t))

lemma joint_budget (hL : 0 ≤ R) (hb : 0.1264299*R ≤ b)
    (hU : C ≤ 0.5180505*R) (hp : D ≤ 1.000001)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (α β : ℝ) :
    α^2*C + β^2*R*(D*(t*(1-t))) ≤ jointPrice α β t*b := by
  have hc : C ≤ 4.09754*b := by linarith only [hU,hL,hb]
  have hd : R*D ≤ 7.90953*b := by linarith only [mul_le_mul_of_nonneg_left hp hL,hL,hb]
  unfold jointPrice
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg α),
    mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg β) (mul_nonneg ht (sub_nonneg.mpr ht')))]

theorem joint_cost (l : (ZMod w)ˣ) (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ (A : Set (ZMod X)) (α β : ℝ),
    (𝔼 x, Crown.color l x * joint α β l A x ^2) ≤ jointPrice α β (Crown.share l A) * base B X := by
  filter_upwards [large,risk_bound l,base_lower hb,Crown.colored_PNT l
    (by norm_num : (0:ℝ) < 0.000001)] with X H hr ht hp
  intro _ A α β
  have hp' := abs_le.mp hp
  have h : 0 < 𝔼 x : ZMod X, Crown.color l x * Crown.P X x := by linarith only [hp'.1]
  have hs := Crown.share_range l A h
  exact (joint_variance H l h A α β).trans
    (joint_budget (log_natCast_nonneg X) ht hr (by linarith only [hp'.2]) hs.1 hs.2 α β)

def mixedCharge [NeZero X] (B : ℕ) (l : (ZMod w)ˣ)
    (A : Set (ZMod X)) (α β : ℝ) (x : ZMod X) :=
    (α + β*(Ink.mask A x-Crown.share l A))*Crown.P X x - α*charge B X x

omit [NeZero w] in
lemma charge_identity [NeZero X] (hb : 0 < base B X) (l : (ZMod w)ˣ)
    (A : Set (ZMod X)) (α β : ℝ) (x : ZMod X)
    (hP : L B X x * Crown.P X x = base B X * Crown.P X x) :
    mixedCharge B l A α β x = joint α β l A x * L B X x / base B X := by
  unfold mixedCharge joint charge
  field_simp
  linear_combination -(α + β*(Ink.mask A x-Crown.share l A))*hP

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

omit [NeZero w] in
lemma joint_point [NeZero X] (hb : 0 < base B X) (l : (ZMod w)ˣ)
    (A : Set (ZMod X)) (α β : ℝ) (f : ZMod X → ℝ) (x : ZMod X)
    (hP : L B X x * Crown.P X x = base B X * Crown.P X x) :
    2 * (Crown.color l x * mixedCharge B l A α β x * f x) ≤
    Crown.color l x * joint α β l A x ^2 / base B X + Crown.color l x * rootCost B X x * f x^2 := by
  rw [charge_identity hb l A α β x hP,rootCost]
  field_simp
  linarith only [mul_nonneg (Crown.color_nn l x) (sq_nonneg (joint α β l A x - L B X x * f x))]

theorem joint_projected (l : (ZMod w)ˣ) (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ (A : Set (ZMod X)) (α β : ℝ) (f : ZMod X → ℝ),
    2 * (𝔼 x, Crown.color l x * mixedCharge B l A α β x * f x) ≤
      jointPrice α β (Crown.share l A) + 𝔼 x, Crown.color l x * rootCost B X x * f x ^ 2 := by
  filter_upwards [large,joint_cost l hb,L_on_old_prime hb,base_lower hb] with X H h hP h₀
  intro _ A α β f
  have hp : 0 < base B X := by linarith [H.log]
  rw [mul_expect]
  refine (expect_le_expect fun x _ => joint_point hp l A α β f x (hP x)).trans ?_
  rw [expect_add_distrib,←expect_div]
  exact add_le_add ((div_le_iff₀ hp).mpr (h A α β)) le_rfl

end
end Linnik2.Cubes.Full.Willow.Rect
end

end

/- DuskMix -/
section
section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

lemma first_subset (j X : ℕ) : Icc 1 (firstLength X) ⊆ Skew.Band.Sedge.pack j X := by
  induction j with
  | zero => exact Subset.refl _
  | succ j ih =>
    rw [Skew.Band.Sedge.pack]
    exact ih.trans subset_union_left

lemma fits_first (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, enlarged B (smoothLength X) ⊆ Icc 1 (firstLength X) := by
  have hn : size a < size 435870 := by norm_num [size,a]
  filter_upwards [large,Half.power_fit (W:=1) (wheel B:ℝ) hn] with X H h
  rw [one_mul] at h
  have hx := H.pos
  have hs := mul_le_mul_of_nonneg_left (Skew.Band.Willow.cutoff_size hx (size a)) (Nat.cast_nonneg (wheel B))
  refine (expand_outside hb).trans ((filter_subset _ _).trans (Icc_subset_Icc le_rfl ?_))
  apply Nat.le_floor
  rw [Real.rpow_def_of_pos (by positivity) (size 435870),mul_comm (log _)] at h
  rw [Nat.cast_mul]
  exact hs.trans h.le

lemma early_fit (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop,
      enlarged B (smoothLength X) ⊆ Skew.Band.Sedge.pack 124 X ∧
      ∀ q ∈ enlarged B (smoothLength X), unitProfile 124 X q = 1 := by
  filter_upwards [fits_first hb] with X ht
  exact ⟨ht.trans (first_subset 124 X),fun _ _ => rfl⟩

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Linnik2.Skew.Band (mu)

def spice (B X : ℕ) (t : ℝ) (q : ℕ) :=
  unitProfile 124 X q + if q ∈ enlarged B (smoothLength X) then t else 0

lemma spice_abs (_H : Large X) (ht : |t| ≤ 1) :
    ∀ q ∈ Skew.Band.Sedge.pack 124 X, |spice B X t q| ≤ 6 := by
  refine fun q _ => ?_
  have ha : |unitProfile 124 X q| ≤ 5 := by norm_num [unitProfile]
  unfold spice
  split
  · exact (abs_add_le _ _).trans ((add_le_add ha ht).trans (by norm_num))
  rw [add_zero]
  exact ha.trans (by norm_num)

variable {S : Finset ℕ}
lemma spice_sum (hs : enlarged B (smoothLength X) ⊆ S)
    (t : ℝ) (f : ℕ → ℝ) :
    (∑ q ∈ S, (if q ∈ enlarged B (smoothLength X) then t else 0)*f q) =
      t * ∑ q ∈ enlarged B (smoothLength X), f q := by
  rw [mul_sum,←sum_subset hs (f:=fun q => (if q ∈ enlarged B (smoothLength X)
    then t else 0)*f q) (by intro q _ hq;simp [hq])]
  exact sum_congr rfl fun q hq => by simp [hq]

lemma spice_pulse (hs : enlarged B (smoothLength X) ⊆ Skew.Band.Sedge.pack 124 X) (t : ℝ) (x : ZMod X) :
    pulse (Skew.Band.Sedge.pack 124 X) (spice B X t) x.val = V X x + t * L B X x := by
  rw [V,Skew.Band.Sedge.carrier,L,Half.box,pulse,pulse,pulse]
  simp only [spice,add_mul,sum_add_distrib,one_mul,unitProfile]
  rw [spice_sum hs]

lemma spice_gram (hb : 0 < B) (hs : enlarged B (smoothLength X) ⊆ Skew.Band.Sedge.pack 124 X)
    (hp : ∀ q ∈ enlarged B (smoothLength X), unitProfile 124 X q = 1) :
    gram (Skew.Band.Sedge.pack 124 X) (spice B X 1) - gram (Skew.Band.Sedge.pack 124 X) (spice B X (-1)) = 4 * base B X := by
  rw [gram,gram,←sum_sub_distrib,base,←Half.den_eq hb]
  refine Eq.trans ?_ (spice_sum hs 4 mu)
  apply sum_congr rfl
  intro q _
  by_cases hq : q ∈ enlarged B (smoothLength X)
  · simp only [spice,hq,hp q hq,ite_true]
    ring
  simp [spice,hq]

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

lemma spice_difference (hs : enlarged B (smoothLength X) ⊆ Skew.Band.Sedge.pack 124 X) (x : ZMod X) :
    pulse (Skew.Band.Sedge.pack 124 X) (spice B X 1) x.val ^2 -
    pulse (Skew.Band.Sedge.pack 124 X) (spice B X (-1)) x.val ^2 = 4 * (L B X x * V X x) := by
  rw [spice_pulse hs,spice_pulse hs]
  ring

theorem cross_mean (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      |(𝔼 x : ZMod X, L B X x * V X x) - base B X| ≤ 1 := by
  filter_upwards [large,early_fit hb,eval_pulse 6 (by norm_num) zero_lt_one]
    with X H ht h
  intro _
  have hp := h (Skew.Band.Sedge.pack_small H) (spice_abs (B:=B) (t:=1) H (by norm_num))
  have hm := h (Skew.Band.Sedge.pack_small H) (spice_abs (B:=B) (t:=-1) H (by norm_num))
  have he := expect_congr (s := (univ : Finset (ZMod X))) rfl
    (fun x _ => spice_difference ht.1 x)
  rw [expect_sub_distrib,←mul_expect] at he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hp,abs_le.mp hm,he,spice_gram hb ht.1 ht.2]

theorem cross_residues (hb : 0 < B) (w : ℕ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ l s : (ZMod w)ˣ,
      |𝔼 x : ZMod X, strokes l s x.val * (L B X x * V X x)| ≤ 1 := by
  filter_upwards [large,early_fit hb,stripe_eval w 6 (by norm_num) zero_lt_one]
    with X H ht h
  intro _ l s
  have hp := h (Skew.Band.Sedge.pack_small H) (spice_abs (B:=B) (t:=1) H (by norm_num)) l s
  have hm := h (Skew.Band.Sedge.pack_small H) (spice_abs (B:=B) (t:=-1) H (by norm_num)) l s
  have he := expect_congr (s := (univ : Finset (ZMod X))) rfl
    (fun x _ => congrArg (strokes l s x.val * ·) (spice_difference ht.1 x))
  simp only [mul_sub,expect_sub_distrib,mul_left_comm _ (4:ℝ),←mul_expect] at he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hp,abs_le.mp hm,he]

end
end Linnik2.Cubes.Full.Willow.Rect
end

end

/- DuskClass -/
section
section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus factors_mod mod_pos ordinary ordinary_eq Invariant inv_at)

lemma charge_support (x : ZMod X) (hn : ¬IsUnit (x.val : ZMod (modulus n))) :
    L n.factorial X x = 0 := by
  rw [ZMod.isUnit_iff_coprime] at hn
  have h : ¬(modulus n).Coprime x.val := fun e => hn e.symm
  have hh : pulse (hub (wheel n.factorial)) (fun _ => 1) x.val = 0 := by
    have ht := ordinary_eq (mod_pos n) x.val
    rw [ordinary,ite_eq_right h,hub,factors_mod] at ht
    exact ht.symm
  rw [L,Half.box,extended_eq (Nat.factorial_pos n),hh,zero_mul]

lemma unit_coverage (x : ZMod X) (hu : IsUnit (x.val : ZMod w)) :
    (∑ s : (ZMod w)ˣ, paint s x.val) = 1 := by
  have he (s : (ZMod w)ˣ) : (x.val : ZMod w) = ↑s ↔ s=hu.unit :=
    ⟨fun a => Units.ext a.symm,by rintro rfl;rfl⟩
  simp [paint,he]

lemma cross_coverage [NeZero X] (n : ℕ) :
    (∑ s : (ZMod (modulus n))ˣ, 𝔼 x : ZMod X,
      paint s x.val * (L n.factorial X x * V X x)) =
    𝔼 x : ZMod X, L n.factorial X x * V X x := by
  rw [←expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [←sum_mul]
  by_cases hu : IsUnit (x.val : ZMod (modulus n))
  · rw [unit_coverage x hu,one_mul]
  rw [charge_support x hu,zero_mul,mul_zero]

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos)

lemma unit_average [NeZero X] (n : ℕ) (l : (ZMod (modulus n))ˣ)
    (h : ∀ s, |𝔼 x : ZMod X, strokes l s x.val * (L n.factorial X x * V X x)| ≤ 1) :
    |(𝔼 x : ZMod X, color l x * (L n.factorial X x * V X x)) -
      (𝔼 x : ZMod X, L n.factorial X x * V X x)| ≤ (modulus n).totient := by
  rw [←cross_coverage n]
  simp only [color,mul_assoc,←mul_expect]
  rw [←nsmul_eq_mul,←ZMod.card_units_eq_totient,←card_univ,←sum_const,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [strokes,sub_mul,expect_sub_distrib] at h
  exact (sum_le_sum fun s _ => h s).trans_eq (by simp [ZMod.card_units_eq_totient])

lemma base_large (hb : 0 < B) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C ≤ base B X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [base_lower hb,ht.eventually_ge_atTop (C/0.1264299)] with X hx h
  exact (div_le_iff₀' (by norm_num : (0:ℝ)<0.1264299)).mp h |>.trans hx

theorem charge_class (n : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ l : (ZMod (modulus n))ˣ,
    |(𝔼 x : ZMod X, color l x * charge n.factorial X x) - 1| ≤ ε := by
  have hn := Nat.factorial_pos n
  filter_upwards [cross_mean hn,cross_residues hn (modulus n),base_large hn 1,
    base_large hn ((((modulus n).totient:ℝ)+1)/ε)] with X h h₁ hb h₂
  intro _ l
  have ht := unit_average n l (h₁ l)
  have hp : 0 < base n.factorial X := zero_lt_one.trans_le hb
  simp only [charge,←mul_div_assoc,←expect_div]
  rw [div_sub' hp.ne',mul_one,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (abs_sub_le _ _ _).trans ((add_le_add ht h).trans ((div_le_iff₀' he).mp h₂))

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass)

lemma charge_off [NeZero X] (h : ¬ (modulus n).Coprime r) :
    localMass (modulus n) r (charge n.factorial X) = 0 := by
  apply expect_eq_zero
  intro x _
  split
  · next e =>
    have ha : ¬ IsUnit (x.val : ZMod (modulus n)) := by
      rw [ZMod.isUnit_iff_coprime]
      intro ho
      apply h
      apply (Half.copp _ _).mp
      rw [←show x.val % modulus n = r % modulus n from e]
      exact (Half.copp _ _).mpr ho.symm
    rw [charge,charge_support x ha,zero_mul,zero_div]
  · rfl

lemma charge_on [NeZero X] (l : (ZMod w)ˣ) (f : ZMod X → ℝ)
    (h : |(𝔼 x, color l x * f x) - 1| ≤ ε) (he : 0 < ε) :
    |localMass w l.val.val f - (w.totient:ℝ)⁻¹| ≤ ε := by
  have hw : 1 ≤ (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos w)
  have hp : 0 < (w.totient:ℝ) := zero_lt_one.trans_le hw
  simp only [color,mul_assoc,tint,←mul_expect] at h
  rw [←one_div,sub_div' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ (w.totient:ℝ)]
  exact h.trans (le_mul_of_one_le_right he.le hw)

theorem charge_residue (n : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ i : Fin (modulus n),
      |localMass (modulus n) i.val (charge n.factorial X) - ordinary (modulus n) i.val / (modulus n)| ≤ ε := by
  filter_upwards [charge_class n he] with X h
  intro _ i
  rw [ordinary]
  split
  · next hc =>
    rw [div_right_comm,div_self (Nat.cast_ne_zero.mpr (mod_pos n).ne'),one_div]
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc.symm
    have ht := charge_on hu.unit _ (h hu.unit) he
    rw [IsUnit.unit_spec,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt] at ht
    exact ht
  · next hc =>
    rw [charge_off hc,zero_div,sub_zero,abs_zero]
    exact he.le

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant)

theorem charge_law (n : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], modulus n ∣ X → ∀ i : Fin (modulus n),
      |localMass (modulus n) i.val (charge n.factorial X) -
        localMass (modulus n) i.val (wheelWeight (modulus n) X)| ≤ ε := by
  filter_upwards [charge_residue n he] with X h
  intro e ht i
  obtain ⟨N,rfl⟩ := ht
  let : NeZero N := ⟨fun he => e.out (by rw [he,mul_zero])⟩
  rw [Half.wheel_class i]
  exact h i

theorem charge_periodic (n : ℕ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], modulus n ∣ X →
      ∀ f : ZMod X → ℝ, Invariant (modulus n) f → (∀ x, |f x| ≤ C) →
        |𝔼 x, (charge n.factorial X x-wheelWeight (modulus n) X x)*f x| ≤ ε := by
  let δ := ε/(modulus n*C+1)
  have hd : 0 < δ := by unfold δ;positivity
  filter_upwards [charge_law n hd] with X h
  intro _ ht f hf h'
  have ha : (modulus n*C+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  exact (Half.compare_inv hf h' (h ht)).trans (by linarith only [ha,hd])

end
end Linnik2.Cubes.Full.Willow.Rect
end

end

/- DuskTest -/
section
section
namespace Linnik2.Skew.Band.Willow.Mean.Rect
open Finset Real Filter
open Linnik2.Skew.Band.Mean (travel travel_size travel_diffuse travel_rare span span_grows)
open scoped Topology
open scoped SchwartzMap BigOperators
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight
variable {C E L B A : ℝ} {W : ℤ → ℝ} {T Y : ℕ} {w : 𝓢(ℝ,ℂ)} {d : ℕ} {k : ℕ} {b : Fin k → ℕ}

theorem travel_wash (hu : Shape u) (hd : 0 < d) (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∃ D : ℝ, 2 ≤ R ∧ 1 ≤ D ∧
      ∀ᶠ X : ℕ in atTop, ∀ {F : ℤ → ℝ}, Sedge.IsRect u X F →
        ∃ W : ℤ → ℝ, ShortPoly R D W ∧ ms X (wash (travel (m:=span d X) d b) (trim F-W)) ≤ ε := by
  obtain ⟨w,L,hw⟩ := window_exists
  obtain ⟨C,hC,hc'⟩ := spectrum
  have hm := mass_nonneg hw
  let δ := (ε/3)/(RowWeight.mass w*C^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hy⟩ := travel_diffuse hd (show 0 < k by omega) hterms hδ
  let R := Y+1
  have hr : 2 ≤ R := Nat.succ_le_succ hY
  let D := projCost R C
  have hD : 1 ≤ D := cost_one (by omega) hC
  obtain ⟨B,hB,hb⟩ := diagonal R D
  obtain ⟨E,hE,h⟩ := ready_rect hu w hw.support (fun x => by rw [abs_of_nonneg (hw.nn _)]; exact hw.le _)
    R D hr hD
  have h₀ : 0 < ε/3 := by positivity
  refine ⟨R,D,hr,hD,?_⟩
  filter_upwards [large,hy,hb,h,travel_size hd b,
    (span_grows hd).eventually_ge_atTop 1,travel_rare hd hk hterms (show 0 < 2*B by positivity) h₀,
    (fades E L B).eventually_le_const h₀] with X H h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro F hf
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨T,ht,ht'⟩ := period_exists X
  have hp := hf.paired H hu
  obtain ⟨W,hw',hg⟩ := (hc' H hp).project hC (Nat.le_succ Y)
  refine ⟨W,hw',?_⟩
  obtain ⟨e,e',r⟩ := h₃ hf hw' ht ht'
  refine (mean_estimate H.pos ht ht' hw hE (travel (m:=span d X) d b) h₄ e e' r (h₂ hp hw') hg).trans ?_
  have hl : leakage X Y (travel (m:=span d X) d b) ≤ δ := h₁ X
  have ha : 2*B*log X^18 * atom (travel (m:=span d X) d b) ≤ ε/3 := h₆
  have hh : RowWeight.mass w * (C^2 * leakage X Y (travel (m:=span d X) d b)) ≤ ε/3 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  linarith only [ha,hh,h₇]

end
end Linnik2.Skew.Band.Willow.Mean.Rect
end

section
namespace Linnik2.Skew.Band.Willow.Mean.Rect
open Finset Real Filter
open Linnik2.Skew.Band.Mean (travel travel_size span span_grows Word)
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}
variable {d K : ℕ} {k : ℕ} {b : Fin k → ℕ}

theorem travel_test (hu : Shape u) (hd : 0 < d)
    (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ} {F : ℤ → ℝ}
      {g : ZMod X → ℝ} {R : ℝ}, Sedge.IsRect u X F → T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, F x.val * jumpMean (travel (m:=span d X) d b) g x| ≤ ε*R := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨K,D,_,_,h⟩ := travel_wash hu hd hk hterms (pow_pos hh 2)
  obtain ⟨C,hC,hc'⟩ := coefficients
  have hp := zero_lt_one.trans_le hC
  refine ⟨K,?_⟩
  filter_upwards [large,h,hc',rim_small hp hh,travel_size hd b,
    (span_grows hd).eventually_ge_atTop 1] with X H ha h' he' hs hg
  intro _ T F g R hF ht hT h₁ hR h₂
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨W,hw,hw'⟩ := ha hF
  have hf : ∀ z, |F z| ≤ capX C X := (h' F (hF.paired H hu)).eval (by positivity)
  have hj (i : Word (span d X) k) : (travel (m:=span d X) d b i).natAbs ≤ radius X := Nat.le_floor (hs i)
  refine (control (capX_nonneg X hp.le) hf hj hw' hh.le h₁ ht (Short_period hw hT) hR h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he']) hR

theorem travel_blend (hu : Shape u) (hd : 0 < d)
    (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, Sedge.blend 124 X u x.val * jumpMean (travel (m:=span d X) d b) g x| ≤ ε*R := by
  have hp : 0 < Sedge.terms := by unfold Sedge.terms; positivity
  obtain ⟨K,h⟩ := travel_test hu hd hk hterms (div_pos he hp)
  refine ⟨K,?_⟩
  filter_upwards [h,large] with X hX H
  intro _ T g R ht hc h₁ hR h₂
  exact (Sedge.triangle H (fun _ hf => hX hf ht hc h₁ hR h₂)).trans_eq
    (by rw [←mul_assoc,mul_div_cancel₀ _ hp.ne'])

end
end Linnik2.Skew.Band.Willow.Mean.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (probeList list_cap line_sum mixed_eval rowSum fullTest)
variable {a : J → Fin k → ℕ}
variable {b : Fin k → ℕ}

theorem list_orthogonal (hd : 0 < d) (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, charge B X x * probeList (span d X) d b g x| ≤ ε*R := by
  have hh : 0 < ε/10 := by positivity
  obtain ⟨u,hu,h⟩ := approx_charge hh
  obtain ⟨K,hk⟩ := Skew.Band.Willow.Mean.Rect.travel_blend hu hd hk hterms hh
  refine ⟨K,?_⟩
  intro B hb
  filter_upwards [h B hb,hk,(span_grows hd).eventually_ge_atTop 1] with X hX h₀ h₁
  intro _ T g R ht hK h₂ hR hg
  let : NeZero (span d X) := ⟨by omega⟩
  refine (mean_error hR (list_cap (M:=span d X) d b hg) hX.2.2).trans ?_
  rw [Half.as_travel]
  simp only [mul_assoc (rateX B X),←mul_expect,abs_mul,abs_of_nonneg hX.1]
  exact (add_le_add le_rfl (mul_le_mul hX.2.1 (h₀ ht hK h₂ hR hg) (abs_nonneg _)
    (by norm_num))).trans_eq (by ring)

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

end
end Linnik2.Cubes.Full.Willow.Rect
end

end

/- DuskTrain -/
section
section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

lemma charge_open [NeZero X] (hw : Invariant M v)
    (h₁ : |𝔼 x, g x * Half.delta M f x| ≤ C)
    (h₂ : |𝔼 x, (g x-v x) * Skew.Band.Mean.avgClass M f x| ≤ D) :
    |𝔼 x, (g x-v x) * f x| ≤ C+D := by
  have hh : (𝔼 x, (g x-v x) * f x) =
      (𝔼 x, g x * Half.delta M f x) + (𝔼 x, (g x-v x) * Skew.Band.Mean.avgClass M f x) -
      (𝔼 x, v x * Half.delta M f x) := by
    rw [←expect_add_distrib,←expect_sub_distrib]
    exact expect_congr rfl fun x _ => by rw [Half.delta]; ring
  rw [hh,center_cancel hw (delta_center _ _),sub_zero]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem charge_test (hd : 0 < d) (hk : 20 ≤ k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
      |𝔼 x, (charge n.factorial (wheel n.factorial*N) x - omegaW n.factorial x) *
        rowSum d a u x| ≤ ε := by
  let L : ℝ := Fintype.card (J × Bool)
  let η := ε/(L+1)
  have hL : 0 ≤ L := by unfold L;positivity
  have hη : 0 < η := by unfold η;positivity
  obtain ⟨K,hK⟩ := multi_linear (a:= fun z : J × Bool => a z.1) hd hk (fun z => ha z.1) hη
  filter_upwards [eventually_ge_atTop K] with n hn
  have hb := Nat.factorial_pos n
  have hm := dilation (wheel_pos hb)
  filter_upwards [hm.eventually (hK _ hb),
    hm.eventually (charge_periodic n (C:=Fintype.card J) (by positivity) hη),
    hm.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hp hg
  intro _ hdv u hu
  have ht : modulus n ∣ wheel n.factorial*N := Nat.mul_dvd_mul_left _ hdv
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hc := half_ok (modulus n) hu
  have hv := hN ht (modulus_all hn) _ hc.1 hc.2
  rw [double_rowSum] at hv
  have hf := hp ht _ (average_inv _ (rowSum d a u)) (class_le _ (rowSum_bound a hu))
  have hw := weight_inv ht
  have hω : omegaW n.factorial (N:=N) = wheelWeight (modulus n) (wheel n.factorial*N) :=
    funext Half.omega_eq
  rw [←hω] at hf hw
  exact (charge_open hw hv hf).trans_eq (by
    change L*η+η=ε
    rw [←add_one_mul]
    exact mul_div_cancel₀ _ (by positivity))

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

def combo [NeZero X] (p u : ZMod X → ℝ) (A : Set (ZMod X)) (α β t : ℝ) (x : ZMod X) :=
  (α + β*(Ink.mask A x - t))*p x - α*u x

omit [NeZero w] in
lemma joint_shift [NeZero X] (l : (ZMod w)ˣ) (A : Set (ZMod X))
    (f v : ZMod X → ℝ)
    (hc : |𝔼 x, Crown.color l x * (charge B X x - v x) * f x| ≤ C)
    (hr : |𝔼 x, (Crown.color l x * rootCost B X x - Crown.color l x * v x) * f x^2| ≤ D)
    (hj : 2 * (𝔼 x, Crown.color l x * mixedCharge B l A α β x * f x) ≤
      jointPrice α β (Crown.share l A) + 𝔼 x, Crown.color l x * rootCost B X x * f x ^ 2) :
    2 * (𝔼 x, Crown.color l x * combo (Crown.P X) v A α β (Crown.share l A) x * f x) ≤
      jointPrice α β (Crown.share l A) + (𝔼 x, Crown.color l x * v x * f x ^ 2) + (2 * |α| * C+D) := by
  have hh : (𝔼 x, Crown.color l x * combo (Crown.P X) v A α β (Crown.share l A) x * f x) =
      (𝔼 x, Crown.color l x * mixedCharge B l A α β x * f x) +
        α * 𝔼 x, Crown.color l x * (charge B X x - v x) * f x := by
    rw [mul_expect,←expect_add_distrib]
    exact expect_congr rfl fun x _ => by rw [combo,mixedCharge];ring
  have ht := mul_le_mul_of_nonneg_left hc (abs_nonneg α)
  rw [←abs_mul] at ht
  simp only [sub_mul,expect_sub_distrib] at hr
  rw [hh]
  linarith only [hj,(abs_le.mp ht).2,(abs_le.mp hr).2]

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

open Half (stampList_bound dye_power dye_push)

theorem joint_train (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (α β : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
      ∀ A : Set (Dom n N),
    2 * (𝔼 x, Crown.color l x * combo (Crown.P (wheel n.factorial*N)) (omegaW n.factorial) A α β (Crown.share l A) x * rowSum d a u x) ≤
      jointPrice α β (Crown.share l A) + (𝔼 x, Crown.color l x * omegaW n.factorial x * rowSum d a u x ^2) + ε := by
  let L : ℝ := Fintype.card J
  let D : ℝ := w.totient
  let δ := ε/(2 * |α| * D + D*L^2 + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [charge_test hd (by omega) ha hδ,Oxbow.multi_square cutoff_reach hd hk ha hδ,
    eventually_ge_atTop w] with n hc hr hn
  have hb := Nat.factorial_pos n
  filter_upwards [hc,hr,(dilation (wheel_pos hb)).eventually (joint_projected l hb)] with N h₁ h₂ hj
  intro _ ht u hu A
  have hx : w ∣ wheel n.factorial*N := (modulus_all hn w (mem_Icc.mpr ⟨NeZero.pos w,le_rfl⟩)).trans
    (Nat.mul_dvd_mul_left (wheel n.factorial) ht)
  have hv := stampList_bound l a hu
  have hlin := dye_push (a:=a) (u:=u) l hw hx (fun x => charge n.factorial (wheel n.factorial*N) x - omegaW n.factorial x) (h₁ ht _ hv)
  have hhq := h₂ _ hv
  simp only [Oxbow.residual,Half.normalized hb] at hhq
  have hq := dye_power (a:=a) (u:=u) l hw hx (rootCost n.factorial (wheel n.factorial*N)) (omegaW n.factorial) hhq
  refine (joint_shift (B:=n.factorial) (C:=D*δ) (D:=D*(L^2*δ)) (α:=α) (β:=β) l A (rowSum d a u) (omegaW n.factorial) hlin hq (hj A α β _)).trans ?_
  refine add_le_add le_rfl ?_
  change 2 * |α| * (D*δ)+D*(L^2*δ) ≤ ε
  have h : (2 * |α| * D + D*L^2 + 1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]

end
end Linnik2.Cubes.Full.Willow.Rect
end

end

/- DuskResult -/
section
section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

open Half (dilute dilute_list)

theorem joint_wide (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (α β R : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
      ∀ A : Set (Dom n N),
    2 * (𝔼 x, Crown.color l x * combo (Crown.P (wheel n.factorial*N)) (omegaW n.factorial) A α β (Crown.share l A) x *
      rowSum d a u x) ≤ jointPrice α β (Crown.share l A) +
      (𝔼 x, Crown.color l x * omegaW n.factorial x * rowSum d a u x ^2) + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 R)
  have hm' : 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  let : NeZero m := ⟨(Nat.cast_pos.mp hm').ne'⟩
  filter_upwards [joint_train (a:=fun z : J × Fin m => a z.1) l hd hw hk
    (fun z => ha z.1) α β he] with n hn
  filter_upwards [hn] with N hN
  intro _ ht u hu A
  have hv : ∀ z x, |dilute m u z x| ≤ 1 := by
    intro z x
    rw [dilute,abs_div,abs_of_pos hm',div_le_one hm']
    exact (hu _ _).trans ((le_max_right _ _).trans hm.le)
  have h := hN ht _ hv A
  rw [dilute_list] at h
  exact h

lemma combo_cap {Ω : Type} (A : Set Ω) (x : Ω) (α β : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |α+β*(Ink.mask A x-t)| ≤ |α| + |β| := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [Ink.mask,abs_le]
  split <;> constructor <;> linarith

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

lemma row_bound [NeZero (span d X)] {u : J → ZMod X → ℝ} (a : J → Fin k → ℕ)
    (hu : ∀ i x, |u i x| ≤ R) (x : ZMod X) :
    |rowSum d a u x| ≤ Fintype.card J * R := by
  rw [rowSum]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun i _ => Half.fullTest_bound (a i) (hu i) x)).trans_eq (by simp))

theorem combo_error (l : (ZMod w)ˣ) (α β : ℝ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ (f u : ZMod X → ℝ), (∀ x, |f x| ≤ R) →
      ∀ A : Set (ZMod X),
      (𝔼 x, Crown.color l x * combo (Half.P X) u A α β (Crown.share l A) x * f x) ≤
        (𝔼 x, Crown.color l x * combo (Crown.P X) u A α β (Crown.share l A) x * f x) + ε := by
  filter_upwards [Crown.prime_error (w.totient * (|α| + |β|) * R) (by positivity) he,
    Crown.colored_PNT l (by norm_num : (0:ℝ) < 1/2)] with X h hP
  intro _ f u hf A
  have hm : 0 < 𝔼 x : ZMod X, Crown.color l x * Crown.P X x := by linarith only [(abs_le.mp hP).1]
  have ht := Crown.share_range l A hm
  let g (x : ZMod X) := Crown.color l x * (α+β*(Ink.mask A x-Crown.share l A)) * f x
  have hg (x) : |g x| ≤ w.totient * (|α| + |β|) * R := by
    unfold g
    rw [abs_mul,abs_mul,abs_of_nonneg (Crown.color_nn l x)]
    exact mul_le_mul (mul_le_mul (Crown.color_le l x) (combo_cap A x α β ht.1 ht.2)
      (abs_nonneg _) (by positivity)) (hf x) (abs_nonneg _) (by positivity)
  rw [add_comm,←sub_le_iff_le_add,←expect_sub_distrib]
  refine le_trans (le_of_eq ?_) ((abs_le.mp (h g hg)).2)
  exact expect_congr rfl fun x _ => by unfold combo g;ring

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

/-- The joint covariance test holds for every subset of the prime support,
even if it depends on the test. The subset fraction uses the Willow cutoff. -/
theorem joint_primes (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (α β : ℝ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
      ∀ A : Set (Dom n N),
    2 * (𝔼 x, Crown.color l x * combo (Half.P (wheel n.factorial*N)) (omegaW n.factorial) A α β (Crown.share l A) x *
      rowSum d a u x) ≤ jointPrice α β (Crown.share l A) +
      (𝔼 x, Crown.color l x * omegaW n.factorial x * rowSum d a u x ^2) + ε := by
  have h : 0 < ε/3 := by positivity
  filter_upwards [joint_wide l hd hw hk ha α β R h] with n hn
  have hm := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hm.eventually (combo_error (R:=Fintype.card J * R) l α β (by positivity) h),
    hm.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hp hg
  intro _ ht u hu A
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hw' := hp _ (omegaW n.factorial) (row_bound (d:=d) a hu) A
  linarith only [hw',hN ht u hu A]

end
end Linnik2.Cubes.Full.Willow.Rect
end

end

/- DuskTotal -/
section
section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

def chargePrice (α σ : ℝ) := 4.09754*α^2 + 7.90953*σ

lemma charge_budget (hL : 0 ≤ R) (hb : 0.1264299*R ≤ b)
    (hU : C ≤ 0.5180505*R) (hp : D ≤ 1.000001)
    (hs : 0 ≤ σ) (α : ℝ) :
    α^2*C + R*(D*σ) ≤ chargePrice α σ*b := by
  have hc : C ≤ 4.09754*b := by linarith only [hU,hL,hb]
  have hd : R*D ≤ 7.90953*b := by linarith only [mul_le_mul_of_nonneg_left hp hL,hL,hb]
  unfold chargePrice
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg α),mul_le_mul_of_nonneg_right hd hs]

omit [NeZero w] in
lemma balancedCap [NeZero X] (hf : Crown.BalancedAt l f σ) (H : Large X) (α : ℝ) :
    (𝔼 x, Crown.color l x * Crown.excessWeight (Crown.P X) (V X) f α x ^2) ≤
      α^2 * risk X l + log X*((𝔼 x : ZMod X, Crown.color l x * Crown.P X x)*σ) := by
  have h := expect_le_expect (s := univ) (fun x _ =>
    risk_point _ _ _ _ α 1 _ (f x) (Crown.color_nn l x) (Crown.P_square x) (old_mul (V_on_prime H x)))
  simp only [expect_add_distrib,←mul_expect,one_mul,one_pow,mul_one,hf.zero,mul_zero,add_zero,
    hf.second] at h
  exact h

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

theorem balanced_cost (l : (ZMod w)ˣ) (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ (z : ZMod X → ℝ) (α σ : ℝ), Crown.BalancedAt l z σ →
    (𝔼 x, Crown.color l x * Crown.excessWeight (Crown.P X) (V X) z α x ^2) ≤
      chargePrice α σ * base B X := by
  filter_upwards [large,risk_bound l,base_lower hb,Crown.colored_PNT l
    (by norm_num : (0:ℝ) < 0.000001)] with X H hr ht hp
  intro _ z α σ hz
  exact (balancedCap hz H α).trans (charge_budget (log_natCast_nonneg X) ht hr
    (by linarith only [(abs_le.mp hp).2]) hz.pos α)

lemma excess_identity [NeZero X] (hb : 0 < base B X)
    (z : ZMod X → ℝ) (α : ℝ) (x : ZMod X)
    (hP : L B X x * Crown.P X x = base B X * Crown.P X x) :
    Crown.excessWeight (Crown.P X) (charge B X) z α x =
      Crown.excessWeight (Crown.P X) (V X) z α x * L B X x / base B X := by
  unfold Crown.excessWeight charge
  field_simp
  linear_combination -(α + z x)*hP

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

omit [NeZero w] in
lemma balanced_point [NeZero X] (hb : 0 < base B X) (l : (ZMod w)ˣ)
    (z : ZMod X → ℝ) (α : ℝ) (f : ZMod X → ℝ) (x : ZMod X)
    (hP : L B X x * Crown.P X x = base B X * Crown.P X x) :
    2 * (Crown.color l x * Crown.excessWeight (Crown.P X) (charge B X) z α x * f x) ≤
    Crown.color l x * Crown.excessWeight (Crown.P X) (V X) z α x ^2 / base B X + Crown.color l x * rootCost B X x * f x^2 := by
  rw [excess_identity hb z α x hP,rootCost]
  field_simp
  linarith only [mul_nonneg (Crown.color_nn l x) (sq_nonneg (Crown.excessWeight (Crown.P X) (V X) z α x - L B X x * f x))]

theorem balanced_projected (l : (ZMod w)ˣ) (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ (z : ZMod X → ℝ) (α σ : ℝ) (f : ZMod X → ℝ), Crown.BalancedAt l z σ →
    2 * (𝔼 x, Crown.color l x * Crown.excessWeight (Crown.P X) (charge B X) z α x * f x) ≤
      chargePrice α σ + 𝔼 x, Crown.color l x * rootCost B X x * f x ^ 2 := by
  filter_upwards [large,balanced_cost l hb,L_on_old_prime hb,base_lower hb] with X H h hP h₀
  intro _ z α σ f hz
  have hp : 0 < base B X := by linarith [H.log]
  rw [mul_expect]
  refine (expect_le_expect fun x _ => balanced_point hp l z α f x (hP x)).trans ?_
  rw [expect_add_distrib,←expect_div]
  exact add_le_add ((div_le_iff₀ hp).mpr (h z α σ hz)) le_rfl

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

omit [NeZero w] in
lemma balanced_shift [NeZero X] (l : (ZMod w)ˣ) (z : ZMod X → ℝ)
    (f v : ZMod X → ℝ)
    (hc : |𝔼 x, Crown.color l x * (charge B X x - v x) * f x| ≤ C)
    (hr : |𝔼 x, (Crown.color l x * rootCost B X x - Crown.color l x * v x) * f x^2| ≤ D)
    (hj : 2 * (𝔼 x, Crown.color l x * Crown.excessWeight (Crown.P X) (charge B X) z α x * f x) ≤
      chargePrice α σ + 𝔼 x, Crown.color l x * rootCost B X x * f x ^ 2) :
    2 * (𝔼 x, Crown.color l x * Crown.excessWeight (Crown.P X) v z α x * f x) ≤
      chargePrice α σ + (𝔼 x, Crown.color l x * v x * f x ^ 2) + (2 * |α| * C+D) := by
  have hh : (𝔼 x, Crown.color l x * Crown.excessWeight (Crown.P X) v z α x * f x) =
      (𝔼 x, Crown.color l x * Crown.excessWeight (Crown.P X) (charge B X) z α x * f x) +
        α * 𝔼 x, Crown.color l x * (charge B X x - v x) * f x := by
    rw [mul_expect,←expect_add_distrib]
    exact expect_congr rfl fun x _ => by rw [Crown.excessWeight,Crown.excessWeight];ring
  have ht := mul_le_mul_of_nonneg_left hc (abs_nonneg α)
  rw [←abs_mul] at ht
  simp only [sub_mul,expect_sub_distrib] at hr
  rw [hh]
  linarith only [hj,(abs_le.mp ht).2,(abs_le.mp hr).2]

end
end Linnik2.Cubes.Full.Willow.Rect
end

end

/- DuskWide -/
section
section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

open Half (stampList_bound dye_power dye_push)

theorem balanced_train (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (α : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
      ∀ (z : Dom n N → ℝ) (σ : ℝ), Crown.BalancedAt l z σ →
    2 * (𝔼 x, Crown.color l x * Crown.excessWeight (Crown.P (wheel n.factorial*N)) (omegaW n.factorial) z α x * rowSum d a u x) ≤
      chargePrice α σ + (𝔼 x, Crown.color l x * omegaW n.factorial x * rowSum d a u x ^2) + ε := by
  let L : ℝ := Fintype.card J
  let D : ℝ := w.totient
  let δ := ε/(2 * |α| * D + D*L^2 + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [charge_test hd (by omega) ha hδ,Oxbow.multi_square cutoff_reach hd hk ha hδ,
    eventually_ge_atTop w] with n hc hr hn
  have hb := Nat.factorial_pos n
  filter_upwards [hc,hr,(dilation (wheel_pos hb)).eventually (balanced_projected l hb)] with N h₁ h₂ hj
  intro _ ht u hu z σ hz
  have hx : w ∣ wheel n.factorial*N := (modulus_all hn w (mem_Icc.mpr ⟨NeZero.pos w,le_rfl⟩)).trans
    (Nat.mul_dvd_mul_left (wheel n.factorial) ht)
  have hv := stampList_bound l a hu
  have hlin := dye_push (a:=a) (u:=u) l hw hx (fun x => charge n.factorial (wheel n.factorial*N) x - omegaW n.factorial x) (h₁ ht _ hv)
  have hhq := h₂ _ hv
  simp only [Oxbow.residual,Half.normalized hb] at hhq
  have hq := dye_power (a:=a) (u:=u) l hw hx (rootCost n.factorial (wheel n.factorial*N)) (omegaW n.factorial) hhq
  refine (balanced_shift (B:=n.factorial) (C:=D*δ) (D:=D*(L^2*δ)) (α:=α) (σ:=σ) l z (rowSum d a u) (omegaW n.factorial) hlin hq (hj z α σ _ hz)).trans ?_
  refine add_le_add le_rfl ?_
  change 2 * |α| * (D*δ)+D*(L^2*δ) ≤ ε
  have h : (2 * |α| * D + D*L^2 + 1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

open Half (dilute dilute_list)

theorem balanced_wide (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (α R : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
      ∀ (z : Dom n N → ℝ) (σ : ℝ), Crown.BalancedAt l z σ →
    2 * (𝔼 x, Crown.color l x * Crown.excessWeight (Crown.P (wheel n.factorial*N)) (omegaW n.factorial) z α x *
      rowSum d a u x) ≤ chargePrice α σ +
      (𝔼 x, Crown.color l x * omegaW n.factorial x * rowSum d a u x ^2) + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 R)
  have hm' : 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  let : NeZero m := ⟨(Nat.cast_pos.mp hm').ne'⟩
  filter_upwards [balanced_train (a:=fun z : J × Fin m => a z.1) l hd hw hk
    (fun z => ha z.1) α he] with n hn
  filter_upwards [hn] with N hN
  intro _ ht u hu z σ hz
  have hv : ∀ z x, |dilute m u z x| ≤ 1 := by
    intro z x
    rw [dilute,abs_div,abs_of_pos hm',div_le_one hm']
    exact (hu _ _).trans ((le_max_right _ _).trans hm.le)
  have h := hN ht _ hv z σ hz
  rw [dilute_list] at h
  exact h

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

omit [NeZero w] in
theorem balanced_error (l : (ZMod w)ˣ) (α : ℝ) (hD : 0 ≤ D) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ (f u : ZMod X → ℝ), (∀ x, |f x| ≤ R) →
      ∀ z : ZMod X → ℝ, (∀ x, |z x| ≤ D) →
      (𝔼 x, Crown.color l x * Crown.excessWeight (Half.P X) u z α x * f x) ≤
        (𝔼 x, Crown.color l x * Crown.excessWeight (Crown.P X) u z α x * f x) + ε := by
  filter_upwards [Crown.prime_error (w.totient * (|α| + D) * R) (by positivity) he] with X h
  intro _ f u hf z hz
  let g (x : ZMod X) := Crown.color l x * (α+z x) * f x
  have hg (x) : |g x| ≤ w.totient * (|α| + D) * R := by
    unfold g
    rw [abs_mul,abs_mul,abs_of_nonneg (Crown.color_nn l x)]
    exact mul_le_mul (mul_le_mul (Crown.color_le l x) ((abs_add_le _ _).trans (add_le_add le_rfl (hz x)))
      (abs_nonneg _) (by positivity)) (hf x) (abs_nonneg _) (by positivity)
  rw [add_comm,←sub_le_iff_le_add,←expect_sub_distrib]
  refine le_trans (le_of_eq ?_) ((abs_le.mp (h g hg)).2)
  exact expect_congr rfl fun x _ => by unfold Crown.excessWeight g;ring

end
end Linnik2.Cubes.Full.Willow.Rect
end

section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

theorem balanced_primes (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (α : ℝ) (hD : 0 ≤ D) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
      ∀ (z : Dom n N → ℝ) (σ : ℝ), Crown.BalancedAt l z σ → (∀ x, |z x| ≤ D) →
    2 * (𝔼 x, Crown.color l x * Crown.excessWeight (Half.P (wheel n.factorial*N)) (omegaW n.factorial) z α x *
      rowSum d a u x) ≤ chargePrice α σ +
      (𝔼 x, Crown.color l x * omegaW n.factorial x * rowSum d a u x ^2) + ε := by
  have h : 0 < ε/3 := by positivity
  filter_upwards [balanced_wide l hd hw hk ha α R h] with n hn
  have hm := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hm.eventually (balanced_error (R:=Fintype.card J * R) l α hD (by positivity) h),
    hm.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hp hg
  intro _ ht u hu z σ hz hd'
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hw' := hp _ (omegaW n.factorial) (row_bound (d:=d) a hu) z hd'
  linarith only [hw',hN ht u hu z σ hz]

end
end Linnik2.Cubes.Full.Willow.Rect
end

end

/- DuskSharp -/
section
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {a : J → Fin k → ℕ}

lemma Run.panel_gain_sedge [NeZero w] (o : Run s (t+1) neutral η)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel d) (hd : 0 < d) (α : ℝ) (hR : 0 ≤ R)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ x in o.models, ∀ g : x.Func, Panel d a D g → ∀ (G : FieldAt) (σ : ℝ), Crown.BalancedAt l (G x) σ → (∀ y, |G x y| ≤ R) →
      profit (gainLoad l G α x) (painted l x) g ≤
        Willow.Rect.chargePrice α σ + ε := by
  have hp := Willow.Rect.balanced_primes l hd hw hk ha α hR hD.le he
  have h : ∀ᶠ z in advances, ∀ u : J → z.Space → ℝ, (∀ i y, |u i y| ≤ D) →
      ∀ (v : z.Space → ℝ) (σ : ℝ), Crown.BalancedAt l v σ → (∀ y, |v y| ≤ R) → 2 * (𝔼 y : z.Space, Crown.color l y * Crown.excessWeight
        (P (wheel z.n.factorial*z.N)) (omegaW z.n.factorial (N:=z.N)) v α y *
        rowSum d a u y) ≤ Willow.Rect.chargePrice α σ +
        (𝔼 y : z.Space, Crown.color l y * omegaW z.n.factorial (N:=z.N) y * rowSum d a u y ^ 2) + ε := by
    change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, _
    filter_upwards [hp] with n hn
    filter_upwards [hn] with N hN
    exact fun _ ht => hN ht
  filter_upwards [o.lift h] with x hx g hg G σ hv hu'
  obtain ⟨u,hu,rfl⟩ := hg
  rw [profit,sub_le_iff_le_add,add_right_comm]
  have hh : liveWeight x = omegaW x.level.factorial (N:=x.period) := funext wheelRaw_eq
  unfold gainLoad painted
  rw [hh]
  exact hx u hu (G x) σ hv hu'

end
end Linnik2.Cubes.Full.Half
end

section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

theorem StableBound.gain_sedge [NeZero w] (hf : StableBound 𝒱 (k+1) F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hk' : 16384 < k+1) (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (α : ℝ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, ∀ (G : FieldAt) (σ : ℝ), Crown.BalancedAt l (G x) σ → (∀ y, |G x y| ≤ R) → profit (gainLoad l G α x) (painted l x) (F x) ≤
      Willow.Rect.chargePrice α σ + ε := by
  obtain ⟨D,hD,hf'⟩ := hf.bounded hv
  have ht := cost_high w α R hD.le
  have hC := (Nat.cast_nonneg _).trans_lt ht
  obtain ⟨δ,η,hδ,hη,h⟩ := profit_tolerance hC (half_pos he)
  obtain ⟨m,⟨J,hJ,a,V,hV,ha,hm⟩,hq⟩ :=
    ((hf.panels hv hk hη).and (eventually_ge_atTop q)).exists
  have hp := o.panel_gain_sedge l (hw.trans (wheel_chain hq)) (Nat.factorial_pos m) α hR
    hk' ha hV (half_pos he)
  unfold BoundedAt at hf'
  filter_upwards [hf',hm,hp.filter_mono hv,o.combined_mass.filter_mono hv] with x hu hv' hp' hx G σ hvG hgG
  obtain ⟨g,hg,hn⟩ := hv'
  have hb (y : x.Space) := (paint_le l x y).2.trans
    (mul_le_mul_of_nonneg_right ht.le (combined_nn x y))
  have h₁ := profit_close (gain_diff l G α hgG hu) hb (combined_nn x) hδ hC.le g
  have h₂ := mul_le_mul_of_nonneg_left hx (mul_pos hC hδ).le
  have h₃ := mul_le_mul_of_nonneg_left hn
    (add_nonneg (div_nonneg hC.le hδ.le) hC.le)
  linarith only [h₁,h₂,h₃,h,hp' g hg G σ hvG hgG]

end
end Linnik2.Cubes.Full.Half
end

section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η}

theorem Apart.covariance_sedge [NeZero w] (hST : Apart S T)
    (hV : Represents 𝒱 (k+1) (portion S) V) (hU : Represents 𝒱 (k+1) (portion T) U)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (α β γ : ℝ) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, wsize (painted l x) (triField l S T α β γ V U x) ≤
      Willow.Rect.chargePrice α (tagVar l S T β γ x) + ε := by
  have h : Represents 𝒱 (k+1) (triLoad l S T α β γ) (triField l S T α β γ V U) :=
    (hV.mix hv hk l α β).add (hU.mix hv hk l 0 γ)
  have h₄ : 0 < ε/4 := by positivity
  have ht : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  obtain ⟨F,hF,hf⟩ := h.close _ (div_pos h₄ ht)
  have hR : 0 ≤ |β|+|γ| := by positivity
  filter_upwards [hf,h.reads _ (hF.dye_mul hv l hw) _ h₄,hF.gain_sedge hv hk o₀.depth l hw α hR h₄,
    (hST.tags o₀ l β γ).filter_mono hv] with x hx hh hp hg
  rw [local_gain x l (triLoad l S T α β γ x) _ (F x),tri_load_eq]
  have he' := (painted_size x l _).trans (mul_le_mul_of_nonneg_left hx ht.le)
  rw [mul_div_cancel₀ _ ht.ne'] at he'
  rw [Pi.mul_apply,dye] at hh
  have h' := hp _ _ hg.1 hg.2
  linarith only [h',(abs_le.mp hh).1,he']

end
end Linnik2.Cubes.Full.Half
end

section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

theorem Apart.fixed_covariance_sedge [NeZero w] (hST : Apart S T)
    (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hS : ModelsPart 𝒱 ℱ (k+1) S U L₂) (hT : ModelsPart 𝒱 ℱ (k+1) T V L₃)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (α β γ : ℝ) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱,
      wsize (tinted l m x) (fixedTri l S T α β γ L₁ L₂ L₃ i x) ≤
        Willow.Rect.chargePrice α (tagVar l S T β γ x) + ε := by
  have ha : Along 𝒱 ℱ (k+1) (fixedTri l S T α β γ L₁ L₂ L₃) (triField l S T α β γ U V) :=
    (h.mix hS hv l α β).add (h.mix hT hv l 0 γ)
  filter_upwards [ha.conditional hv (Nat.succ_pos _) l hw (half_pos he)] with i hi
  filter_upwards [hi] with m hm
  filter_upwards [hm,hST.covariance_sedge hS.rep hT.rep hv hk l hw α β γ (half_pos he)] with x hx hy
  linarith only [hy,(abs_le.mp hx).2]

end
end Linnik2.Cubes.Full.Half
end

end

/- DuskFixed -/
section
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {Ω : Type} {𝒲 : Ultrafilter Ω} {Q : Ω → ℝ → ℝ → ℝ → ℝ}

lemma charge_quadratic_sedge (l : (ZMod w)ˣ) (S T : Selection) :
    QuadraticThree fun x a b c => Willow.Rect.chargePrice a (tagVar l S T b c x) := by
  intro x a b c
  unfold Willow.Rect.chargePrice tagVar Crown.splitVar expandThree
  ring

end
end Linnik2.Cubes.Full.Half
end

section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η}

lemma live_floor_sedge [NeZero w] (l : (ZMod w)ˣ) (S T : Selection) (U V : FieldAt)
    (𝒱 : Ultrafilter Sample) :
    PointBound 𝒱 (fun x a b c => wsize (painted l x) (triField l S T a b c U V x)
      - Willow.Rect.chargePrice a (tagVar l S T b c x)) := by
  intro a b c
  refine ⟨-Willow.Rect.chargePrice a (b^2+c^2),Eventually.of_forall fun x => ?_⟩
  have hz : ∀ y, 0 ≤ painted l x y :=
    fun y => mul_nonneg (color_nn _ _) (live_nn _ _)
  have hn := wsize_nn hz (triField l S T a b c U V x)
  have hb := mul_le_of_le_one_right (sq_nonneg b) (share01 l S x).2
  have hc := mul_le_of_le_one_right (sq_nonneg c) (share01 l T x).2
  simp only [Willow.Rect.chargePrice,tagVar,Crown.splitVar]
  linarith only [hn,hb,hc,sq_nonneg (b*localShare l S x+c*localShare l T x)]

theorem Apart.live_box_sedge [NeZero w] (hST : Apart S T)
    (hU : Represents 𝒱 (k+1) (portion S) U) (hV : Represents 𝒱 (k+1) (portion T) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hw : w ∣ wheel q.factorial) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, ∀ (l : (ZMod w)ˣ) (a b c : ℝ), |a|+|b|+|c| ≤ 1 →
      wsize (painted l x) (triField l S T a b c U V x) ≤
        Willow.Rect.chargePrice a (tagVar l S T b c x) + ε := by
  refine eventually_all.mpr fun l => ?_
  have hh : WeakUpper 𝒱 (fun x a b c => wsize (painted l x) (triField l S T a b c U V x)
      - Willow.Rect.chargePrice a (tagVar l S T b c x)) := by
    intro a b c r hr
    filter_upwards [hST.covariance_sedge hU hV hv hk l hw a b c hr] with x hx
    exact sub_le_iff_le_add'.mpr hx
  filter_upwards [hh.box (live_floor_sedge l S T U V 𝒱)
    ((live_quadratic l S T U V).sub (charge_quadratic_sedge l S T)) he] with x hx
  exact fun a b c habc => sub_le_iff_le_add'.mp (hx a b c habc)

end
end Linnik2.Cubes.Full.Half
end

section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

def FixedCost_sedge (w : ℕ) [NeZero w] (S T : Selection)
    (L₁ L₂ L₃ : ι → FieldAt) (i : ι) (q : ℕ) (x : Sample) (ε : ℝ) :=
  ∃ e : (ZMod w)ˣ → ℝ, SmallError ε e ∧
    ∀ (l : (ZMod w)ˣ) (a b c : ℝ), |a|+|b|+|c| ≤ 1 →
      wsize (tinted l q x) (fixedTri l S T a b c L₁ L₂ L₃ i x) ≤
        Willow.Rect.chargePrice a (tagVar l S T b c x) + e l

theorem Apart.uniform_covariance_sedge (hST : Apart S T)
    (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hS : ModelsPart 𝒱 ℱ (k+1) S U L₂) (hT : ModelsPart 𝒱 ℱ (k+1) T V L₃)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ (w : ℕ) [NeZero w], w ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, FixedCost_sedge w S T L₁ L₂ L₃ i q x ε := by
  filter_upwards [matrix_convergence (read_rows h hS hT hv) hv (Nat.succ_pos _) (half_pos he)]
    with i hi
  filter_upwards [hi] with q hq
  intro w _ hw
  filter_upwards [hq,hST.live_box_sedge hS.rep hT.rep hv hk hw (half_pos he)] with x hx hy
  let f := fun j => fixedRows L₁ L₂ L₃ j i x
  let g := fun j => liveRows U V j x
  let e := fun l : (ZMod w)ˣ => colorError l (fixedWeight q x) (liveWeight x) f g
  have hn (l : (ZMod w)ˣ) : 0 ≤ e l :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_,smallError_add e hn (hx w hw) he,?_⟩
  intro l a b c habc
  have hc : |wsize (tinted l q x) (fixedTri l S T a b c L₁ L₂ L₃ i x) -
      wsize (painted l x) (triField l S T a b c U V x)| ≤ e l := by
    rw [fixed_formula,live_formula]
    exact linear_error l _ _ f g _ (rowOf_bound l S T x habc)
  linarith only [hy l a b c habc,le_of_abs_le hc]

end
end Linnik2.Cubes.Full.Half
end

end

/- SprigSplit -/
section
namespace Linnik2.Finch.Sprig
open Function Finset Real Filter
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q a b c δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {Q : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}

def Joint (D : A → U → ℂ) (V : B → U → ℂ) :=
  ∀ y : U → ℂ, (∑ i, ‖∑ j, D i j * y j‖^2) + (∑ i, ‖∑ j, V i j * y j‖^2)
    ≤ ∑ j, ‖y j‖^2

def pivot (D : A → U → ℂ) (V : B → U → ℂ) : Option A → Option B → Option U → ℂ
  | none, none, none => 1
  | some i, none, some u => D i u
  | none, some j, some u => V j u
  | _, _, _ => 0

lemma Joint.slice (h : Joint D V) : Slice (pivot D V) := by
  intro y
  simp only [Fintype.sum_option,pivot,one_mul,zero_mul,zero_add,add_zero,
    sum_const_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  simpa only [add_left_comm,add_comm,add_assoc] using add_le_add_right (h (fun i => y (some i))) (‖y none‖^2)

end
end Linnik2.Finch.Sprig

end

/- SprigLift -/
section
namespace Linnik2.Finch.Sprig
open Function Finset Real Filter
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q a b c δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {Q : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}

def pad (u : ℝ) (p : U → ℂ) : Option U → ℂ
  | none => 1
  | some i => u * p i

lemma norm_pad (u : ℝ) (p : U → ℂ) :
    (∑ i, ‖pad u p i‖^2) = 1+u^2*∑ i, ‖p i‖^2 := by
  simp only [Fintype.sum_option,pad,norm_one,one_pow,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,mul_sum]

def wing (u : ℝ) (α : L → A → ZMod N → ℂ) (l : L) (i : Option A) (x : ZMod N) :=
  pad u (fun j => α l j x) i

def twig (e : L → U → ZMod N) (l : L) : Option U → ZMod N
  | none => 0
  | some i => e l i

omit [NeZero N] in
lemma wing_price [Nonempty L] (u : ℝ) (h : Price S α r) :
    Price S (wing u α) (√(1+u^2*r^2)) := by
  refine ⟨sqrt_nonneg _,fun x hx => ?_⟩
  simp only [wing,norm_pad,expect_add_distrib,expect_const univ_nonempty,
    ←mul_expect,sq_sqrt (show 0 ≤ 1+u^2*r^2 by positivity)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h.2 _ hx) (sq_nonneg _)) _

end
end Linnik2.Finch.Sprig

end

/- SprigScale -/
section
namespace Linnik2.Finch.Sprig
open Function Finset Real Filter
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q a b c δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {Q : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}

lemma symbol_scale (α : L → A → ZMod N → ℂ) (β : L → B → ZMod N → ℂ)
    (M : A → B → U → ℂ) (p : U → ℂ) (e : L → U → ZMod N) (z : ℂ) :
    symbol α β M (z • p) e = z • symbol α β M p e := by
  funext x y
  simp only [symbol,accent,Pi.smul_apply,smul_eq_mul,mul_expect,mul_sum]
  refine expect_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun u _ => ?_
  ring

theorem paid (ha : Price S α r) (hb : Price T β s) (hm : Slice M) (hc : 0 < c)
    (hp : ∑ u, ‖p u‖^2 ≤ c^2) (e : L → U → ZMod N) :
    Seal S T (symbol α β M p e) (c*(r*s)) := by
  have hn : ∑ u, ‖((c:ℂ)⁻¹ • p) u‖^2 ≤ 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hc,mul_pow,←mul_sum,inv_pow]
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    exact hp
  have h := (atomic ha hb hm hn e).scale (c:ℂ)
  rw [←symbol_scale,smul_inv_smul₀ (by exact_mod_cast hc.ne'),Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hc] at h
  exact h

end
end Linnik2.Finch.Sprig

end

/- SprigMark -/
section
namespace Linnik2.Finch.Sprig
open Function Finset Real Filter
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q a b c δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {Q : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}

def stem (α : L → A → ZMod N → ℂ) (D : A → U → ℂ) (p : U → ℂ)
    (e : L → U → ZMod N) (l : L) (x t : ZMod N) :=
  ∑ i, α l i x * ∑ j, D i j * (p j * stdAddChar (t * e l j))

def tang (α : L → A → ZMod N → ℂ) (β : L → B → ZMod N → ℂ)
    (D : A → U → ℂ) (V : B → U → ℂ) (p : U → ℂ) (e : L → U → ZMod N)
    (x y : ZMod N) :=
  𝔼 l, (stem α D p e l x (x-y) + stem β V p e l y (x-y))

omit [Fintype L] in
lemma node (α : L → A → ZMod N → ℂ) (β : L → B → ZMod N → ℂ)
    (D : A → U → ℂ) (V : B → U → ℂ) (p : U → ℂ) (e : L → U → ZMod N)
    (l : L) (x y t : ZMod N) (u : ℝ) :
    (∑ i, ∑ j, wing u α l i x * wing u β l j y *
        accent (pivot D V) (pad u p) (twig e) l i j t) =
      1 + (u:ℂ)^2 * (stem α D p e l x t + stem β V p e l y t) := by
  simp only [Fintype.sum_option,wing,pad,accent,pivot,twig,zero_mul,sum_const_zero,
    mul_zero,zero_add,add_zero,one_mul,mul_one,show stdAddChar (0 : ZMod N) = 1 by simp,stem]
  have hs (z : ℂ) (w t : U → ℂ) :
      (u*z) * ∑ i, w i * (u*t i) = (u:ℂ)^2 * (z*∑ i, w i*t i) := by
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  simp only [mul_assoc,hs,←mul_sum]
  ring

end
end Linnik2.Finch.Sprig

end

/- SprigAtom -/
section
namespace Linnik2.Finch.Sprig
open Function Finset Real Filter
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q a b c δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {Q : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}

variable [Nonempty L]

lemma tangent_eq (α : L → A → ZMod N → ℂ) (β : L → B → ZMod N → ℂ)
    (D : A → U → ℂ) (V : B → U → ℂ) (p : U → ℂ) (e : L → U → ZMod N) (u : ℝ) :
    symbol (wing u α) (wing u β) (pivot D V) (pad u p) (twig e) =
      1 + ((u:ℂ)^2) • tang α β D V p e := by
  funext x y
  simp only [symbol,node,Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,tang,
    expect_add_distrib,expect_const univ_nonempty,←mul_expect]

def fare (r s t u : ℝ) := √(1+u^2*t^2) * (√(1+u^2*r^2) * √(1+u^2*s^2))

theorem perturb (ha : Price S α r) (hb : Price T β s)
    (hv : Joint D V) (hc : ∑ i, ‖p i‖^2 ≤ t^2)
    (e : L → U → ZMod N) (u : ℝ) :
    Seal S T (1 + ((u:ℂ)^2) • tang α β D V p e) (fare r s t u) := by
  rw [←tangent_eq]
  refine paid (wing_price u ha) (wing_price u hb) hv.slice (by positivity) ?_ _
  rw [norm_pad,sq_sqrt (by positivity)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hc (sq_nonneg _)) _

end
end Linnik2.Finch.Sprig

end

/- SprigSlope -/
section
namespace Linnik2.Finch.Sprig
open Function Finset Real Filter
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q a b c δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {Q : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}

def Slope (S T : Set (ZMod N)) (Q : ZMod N → ZMod N → ℂ) (r : ℝ) : Prop :=
  ∀ a : ℝ, r < a → ∀ᶠ u : ℝ in 𝓝 0, Seal S T (1 + ((u:ℂ)^2) • Q) (1+u^2*a)

lemma fare_near (r s t a : ℝ) (ha : (r^2+s^2+t^2)/2 < a) :
    ∀ᶠ u : ℝ in 𝓝 0, fare r s t u ≤ 1+u^2*a := by
  let g := fun u : ℝ => r^2+s^2+t^2 + u^2*(r^2*s^2+r^2*t^2+s^2*t^2) + u^4*r^2*s^2*t^2
  have ht : Tendsto g (𝓝 0) (𝓝 (g 0)) := by
    exact (show Continuous g by unfold g; fun_prop).continuousAt
  have hz : 0 < a := by nlinarith
  have h : g 0 < 2*a := by simp only [g]; linarith
  filter_upwards [ht.eventually (gt_mem_nhds h)] with u hu
  apply le_of_sq_le_sq _ (by positivity)
  unfold fare
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
  calc
    _ = 1+u^2*g u := by unfold g; ring
    _ ≤ 1+u^2*(2*a) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (u^2*a)]

theorem tangent [Nonempty L] (ha : Price S α r) (hb : Price T β s)
    (hv : Joint D V) (hc : ∑ i, ‖p i‖^2 ≤ t^2) (e : L → U → ZMod N) :
    Slope S T (tang α β D V p e) ((r^2+s^2+t^2)/2) := by
  intro q hq
  filter_upwards [fare_near r s t q hq] with u hu
  exact (perturb ha hb hv hc e u).le hu

end
end Linnik2.Finch.Sprig

end

/- SprigAdd -/
section
namespace Linnik2.Finch.Sprig
open Function Finset Real Filter
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q a b c δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {Q : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}

variable {D₀ : ZMod N → ZMod N → ℂ}

theorem Slope.scale (h : Slope S T Q r) (hb : 0 < b) :
    Slope S T ((b:ℂ) • Q) (b*r) := by
  intro a ha
  have ht : Tendsto (fun u : ℝ => u*√b) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).mul_const (√b)
  have h' : r < a/b := (lt_div_iff₀ hb).mpr (by rwa [mul_comm])
  filter_upwards [ht.eventually (h _ h')] with u hu
  have hh : ((u*√b : ℝ) : ℂ)^2 = (u:ℂ)^2 * b := by
    rw [←Complex.ofReal_pow,mul_pow,sq_sqrt hb.le,Complex.ofReal_mul,Complex.ofReal_pow]
  change Seal S T (1+(((u*√b : ℝ) : ℂ)^2) • Q) (1+(u*√b)^2*(a/b)) at hu
  rw [hh, mul_pow,sq_sqrt hb.le,mul_assoc,mul_div_cancel₀ _ hb.ne',←smul_smul] at hu
  exact hu

theorem Slope.add (h : Slope S T Q r) (hh : Slope S T D₀ s) :
    Slope S T (Q+D₀) (r+s) := by
  intro a ha
  have ht : Tendsto (fun u : ℝ => u*√2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).mul_const (√2)
  let v := (a-r-s)/2
  have hv : 0 < v := by unfold v; linarith
  filter_upwards [ht.eventually (h (r+v) (by linarith)),
    ht.eventually (hh (s+v) (by linarith))] with u hu hw
  have h₂ := (hu.add hw).scale ((2:ℂ)⁻¹)
  have hm : (u*√2)^2 = u^2*2 := by rw [mul_pow,sq_sqrt (by norm_num)]
  have hq : ((u*√2 : ℝ) : ℂ)^2 = (u:ℂ)^2*2 := by
    rw [←Complex.ofReal_pow,hm,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  simp only [hq,hm,norm_inv,Complex.norm_ofNat] at h₂
  convert h₂ using 1
  · ext x y
    simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold v
  ring

end
end Linnik2.Finch.Sprig

end

/- SprigMix -/
section
namespace Linnik2.Finch.Sprig
open Function Finset Real Filter
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q a b c δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {Q : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}

variable {D₀ : ZMod N → ZMod N → ℂ}

lemma origin (h : Seal S T Q r) : Slope S T Q r := by
  intro a ha
  filter_upwards with u
  refine ((Finch.unit S T).add (h.scale ((u:ℂ)^2))).le ?_
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ha.le (sq_nonneg _)) _

lemma Slope.zero (S T : Set (ZMod N)) : Slope S T 0 0 := by
  have h := (Finch.unit S T).scale (0:ℂ)
  simp only [zero_smul,norm_zero,zero_mul] at h
  exact origin h

theorem sum_slope {I : Type} (s : Finset I)
    (F : I → ZMod N → ZMod N → ℂ) (w : I → ℝ)
    (h : ∀ i ∈ s, Slope S T (F i) (w i)) :
    Slope S T (∑ i ∈ s, F i) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Slope.zero S T
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Slope.relax (h : Slope S T Q r) (hle : r ≤ s) : Slope S T Q s :=
  fun a ha => h a (hle.trans_lt ha)

end
end Linnik2.Finch.Sprig

end
