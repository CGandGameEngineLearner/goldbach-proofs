import Conjectures.Bsd.ClosureShaAvBgKitsV1.SmoothV1
import Conjectures.Bsd.ShaAvCoarseShiftLaw

/-!
Minimal World/Slack/Metric helpers not already in ClosureShaAvCoarseV1 or
ShaAvCoarseShiftLaw, for Conjectures.Bsd.ShaAvDiscV1.
-/
noncomputable section
namespace Conjectures.Bsd.ShaAvDiscV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvSmoothV1

namespace Mist
abbrev Ultra {K : Type*} [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  Conjectures.Bsd.ShaAvCoarseV1.Ultra v
lemma Ultra.nat {K : Type*} [Field K] (v : AbsoluteValue K ℝ) [h : Ultra v] (n : ℕ) :
    v (n : K) ≤ 1 := h.na.apply_natCast_le_one (by simp) (map_one _)
lemma Ultra.int {K : Type*} [Field K] (v : AbsoluteValue K ℝ) [h : Ultra v] (n : ℤ) :
    v (n : K) ≤ 1 := h.na.apply_intCast_le_one (by simp) (map_one _) v.map_neg
lemma Ultra.add_le {K : Type*} [Field K] (v : AbsoluteValue K ℝ) [h : Ultra v] (x y : K) :
    v (x + y) ≤ max (v x) (v y) := h.na x y
end Mist

namespace WExt

lemma v_p {p : Nat.Primes} (e : ℂ ≃+* Cp p) : (World.fin e).v (p.val : ℂ) = (p.val : ℝ)⁻¹ := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  rw [W.v_nat_fin, Padic.norm_p]

lemma v_of_pow (w : World) {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : ζ ^ n = 1) : w.v ζ = 1 := by
  have hp : w.v ζ ^ n = 1 := by rw [← map_pow, hζ, map_one]
  exact (pow_eq_one_iff_of_nonneg (w.v.nonneg _) hn.ne').mp hp

lemma one_le_loss (w : World) {r : ℝ} (hr : 1 ≤ r) : 1 ≤ w.loss r := by
  cases w with
  | inf g => simpa [W.loss_inf] using hr
  | fin e => simp [W.loss_fin]

lemma world_exists_between (w : World) {a b : ℝ} (ha : 0 < a) (h : a < b) :
    ∃ z, a < w.v z ∧ w.v z < b := by
  obtain ⟨c, u⟩ : ∃ c, 1 < w.v c := by
    cases w with
    | inf g => exact ⟨(2 : ℕ), by rw [W.inf_nat]; norm_num⟩
    | @fin p e =>
      refine ⟨(p.val : ℂ)⁻¹, ?_⟩
      rw [map_inv₀, v_p, inv_inv]
      exact_mod_cast p.prop.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w.v c) ((one_lt_div ha).mpr h)
  have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at hn; exact u.not_gt hn)
  rw [div_pow, lt_div_iff₀ (pow_pos ha _)] at hn
  obtain ⟨m, l, r⟩ := exists_mem_Ico_zpow (pow_pos ha n) u
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ (m + 1)) n0
  refine ⟨z, ?_⟩
  rw [← pow_lt_pow_iff_left₀ ha.le (w.v.nonneg _) n0.ne',
    ← pow_lt_pow_iff_left₀ (w.v.nonneg _) (ha.trans h).le n0.ne', ← map_pow, hz, map_zpow₀]
  refine ⟨r, ?_⟩
  rw [zpow_add_one₀ (zero_lt_one.trans u).ne']
  exact (mul_le_mul_of_nonneg_right l (w.v.nonneg _)).trans_lt (by rwa [mul_comm])

lemma exists_count (w : World) (m : ℕ) : ∃ n : ℕ, m < n ∧ w.v (n : ℂ) = w.loss n := by
  cases w with
  | inf g => exact ⟨m + 1, m.lt_succ_self, by rw [W.inf_nat, W.loss_inf]⟩
  | @fin p e =>
    obtain ⟨q, l, qpr⟩ := Nat.exists_infinite_primes (max (m + 1) (p.val + 1))
    exact ⟨q, by omega, (W.v_nat_unit e q).mpr
      (mt (Nat.prime_dvd_prime_iff_eq p.prop qpr).mp (by omega))⟩

lemma cauchy (w : World) {ι : Type*} (s : Finset ι) (p : ι → ℕ) (c : ι → ℂ)
    (inj : Set.InjOn p s) (x : ℂ) {A : ℝ}
    (h : ∀ z, w.v z = w.v x → w.v (∑ i ∈ s, c i * z ^ p i) ≤ A)
    {i} (hi : i ∈ s) :
    w.v (c i * x ^ p i) ≤ A := by
  obtain ⟨n, l, r⟩ := exists_count w (s.sup p)
  have pos : 0 < n := by omega
  have sm {j} (hj : j ∈ s) : p j < n := lt_of_le_of_lt (Finset.le_sup (f := p) hj) l
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp _ pos.ne'⟩
  have vζ := v_of_pow w pos hζ.pow_eq_one
  let F (k : ℕ) := ∑ j ∈ s, c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ k
  have sum : ∑ k ∈ Finset.range n, F k = c i * x ^ p i * n := by
    have nz : ζ ^ p i ≠ 0 := pow_ne_zero _ (by intro h0; rw [h0, map_zero] at vζ; norm_num at vζ)
    unfold F
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [div_self nz]
    · intro j hj ne
      have u : ζ ^ p j / ζ ^ p i ≠ 1 := mt (div_eq_one_iff_eq nz).mp
        (mt (hζ.pow_inj (sm hj) (sm hi)) (mt (inj hj hi) ne))
      rw [geom_sum_eq u, div_pow, pow_right_comm ζ _ n, pow_right_comm ζ (p i) n, hζ.pow_eq_one]
      simp
  have b (k : ℕ) : w.v (F k) ≤ A := by
    have a : F k = (∑ j ∈ s, c j * (x * ζ ^ k) ^ p j) / (ζ ^ p i) ^ k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [div_pow, mul_pow, pow_right_comm ζ k]; ring
    rw [a, map_div₀, map_pow, map_pow, vζ, one_pow, one_pow, div_one]
    exact h _ (by simp [vζ])
  have ub := W.v_sum w (Finset.range n) F ((w.v.nonneg _).trans (b 0)) fun k _ => b k
  rw [sum, map_mul, r, Finset.card_range, mul_comm] at ub
  exact le_of_mul_le_mul_left ub (W.loss_pos w (by exact_mod_cast pos))

end WExt

namespace AffExt

variable {X : PV} {w : World} {i j : X.ι} {x y : X.pts}

lemma aff_sub_le_of_bounds {B : ℝ} (hx : X.coord x i ≠ 0) (hy : X.coord y i ≠ 0)
    (hxB : w.sup (PVX.aff X x i) ≤ B) (hyB : w.sup (PVX.aff X y i) ≤ B) :
    w.sup (PVX.aff X x i - PVX.aff X y i) ≤ B ^ 2 * X.chord w x y := by
  have hc := PVX.chord_nonneg X w x y
  calc w.sup (PVX.aff X x i - PVX.aff X y i)
      ≤ X.chord w x y * w.sup (PVX.aff X x i) * w.sup (PVX.aff X y i) := PVX.aff_sub_le X w hx hy
    _ ≤ X.chord w x y * B * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left hxB hc) hyB (W.sup_nonneg w _)
          (mul_nonneg hc ((W.sup_nonneg w _).trans hxB))
    _ = B ^ 2 * X.chord w x y := by ring

lemma one_le_sup_aff (hx : X.coord x i ≠ 0) : 1 ≤ w.sup (PVX.aff X x i) := by
  have h1 : w.v (PVX.aff X x i i) = 1 := by simp [PVX.aff, div_self hx]
  exact h1 ▸ W.le_sup w (PVX.aff X x i) i

lemma aff_bound_of_chord {B : ℝ} (hx : X.coord x i ≠ 0) (hxB : w.sup (PVX.aff X x i) ≤ B)
    (h : X.chord w x y < (w.loss 2 * B)⁻¹) :
    X.coord y i ≠ 0 ∧ w.sup (PVX.aff X y i) ≤ w.loss 2 * B := by
  have hsz : 0 < X.size w x := PVX.size_pos X w x
  have hsy : 0 < X.size w y := PVX.size_pos X w y
  have hv : 0 < w.v (X.coord x i) := w.v.pos hx
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one ((one_le_sup_aff hx).trans hxB)
  have hl : 0 < w.loss 2 := W.loss_pos w (by norm_num)
  have hsupx : w.sup (PVX.aff X x i) = X.size w x / w.v (X.coord x i) := by
    rw [PVX.aff_eq_inv_smul, W.sup_smul, map_inv₀, inv_mul_eq_div]; rfl
  have hlow : B⁻¹ ≤ w.v (X.coord x i) / X.size w x := by
    rw [hsupx] at hxB
    have h1 : X.size w x ≤ B * w.v (X.coord x i) := (div_le_iff₀ hv).mp hxB
    rw [inv_eq_one_div, div_le_div_iff₀ hB hsz]
    linarith
  have hm : (w.loss 2 * B)⁻¹ ≤ max (X.chord w x y) (w.v (X.coord y i) / X.size w y) := by
    have h1 : B⁻¹ ≤ w.loss 2 * max (X.chord w x y) (w.v (X.coord y i) / X.size w y) :=
      hlow.trans (PVX.coord_le_chord X w x y i)
    rw [inv_le_iff_one_le_mul₀ (mul_pos hl hB)]
    have h2 : 1 ≤ B * (w.loss 2 * max (X.chord w x y) (w.v (X.coord y i) / X.size w y)) := by
      have := mul_le_mul_of_nonneg_left h1 hB.le
      rwa [mul_inv_cancel₀ hB.ne'] at this
    linarith
  have hres : (w.loss 2 * B)⁻¹ ≤ w.v (X.coord y i) / X.size w y :=
    (le_max_iff.mp hm).resolve_left h.not_ge
  have hvy_pos : 0 < w.v (X.coord y i) :=
    (div_pos_iff_of_pos_right hsy).mp (lt_of_lt_of_le (by positivity) hres)
  refine ⟨w.v.ne_zero_iff.mp hvy_pos.ne', ?_⟩
  rw [PVX.aff_eq_inv_smul, W.sup_smul, map_inv₀, inv_mul_eq_div]
  change X.size w y / w.v (X.coord y i) ≤ w.loss 2 * B
  rw [div_le_iff₀ hvy_pos]
  have h3 := (le_div_iff₀ hsy).mp hres
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos hl hB).le
  rwa [mul_inv_cancel_left₀ (mul_pos hl hB).ne'] at h4

lemma peak_aff_bound_of_chord (hx : X.Peak w x i) (h : X.chord w x y < (w.loss 2)⁻¹) :
    X.coord y i ≠ 0 ∧ w.sup (PVX.aff X y i) ≤ w.loss 2 := by
  have hsup : w.sup (PVX.aff X x i) ≤ 1 := W.sup_le w zero_le_one (PVX.peak_aff_le hx)
  exact by simpa using aff_bound_of_chord (PVX.peak_ne hx) hsup (y := y) (by simpa)

end AffExt

namespace GroupExt

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic] (w : World)

lemma chord_add_right_le (x y z : X.pts) :
    X.chord w (x + z) (y + z) ≤ (X.slack).toFun w * X.chord w x y := by
  have hm := (Classical.epsilon_spec (Classical.epsilon_spec (MetricKit.exists_laws X) w)).add x z y z
  have h0 : X.chord w z z = 0 := by simp [PV.chord, World.wedge, mul_comm]; left; rfl
  simpa [AV.slack, h0, max_eq_left (PVX.chord_nonneg X.toPV w x y)] using hm

lemma chord_add_left_le (x y z : X.pts) :
    X.chord w (x + y) (x + z) ≤ (X.slack).toFun w * X.chord w y z := by
  rw [add_comm x, add_comm x]
  exact chord_add_right_le X w y z x

lemma chord_sub_zero_le (x y : X.pts) :
    X.chord w (x - y) 0 ≤ (X.slack).toFun w * X.chord w x y := by
  have hg := AVX.gap_le X w (fun z => chord_add_right_le X w x y z)
  have h1 := AVX.chord_le_gap X w (x - y) 0
  have h2 := AVX.gap_eq X w (show x - y - 0 = x - y from sub_zero _)
  exact h1.trans (h2.le.trans hg)

end GroupExt

end Conjectures.Bsd.ShaAvDiscV1
