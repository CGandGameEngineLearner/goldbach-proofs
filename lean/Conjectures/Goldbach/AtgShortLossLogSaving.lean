import Mathlib
import Conjectures.Goldbach.AtgMovingMinorVariance
import Conjectures.Goldbach.PerelliPintz1993WeightedGoldbachShortIntervalL2
import Conjectures.Goldbach.GmUnsmoothPsiAp

-- SPDX-License-Identifier: Apache-2.0
/-!
Freeze the interval endpoint, then remove a slightly wider family of arcs
at very small denominators. In a short Parseval window there is at most
one reduced rational from the remaining major arcs. Its core is controlled
by the uniform minor bound and its wings by an integrable pole.
The complementary arcs use the Perelli–Pintz local estimate.
-/

section
namespace DTwo
open scoped Classical

noncomputable def pole (d c t : ℝ) := d / (d + |t-c|)^2

theorem pole_nonneg {d : ℝ} (hd : 0 < d) (c t : ℝ) : 0 ≤ pole d c t := by
  unfold pole
  positivity

theorem pole_cont {d : ℝ} (hd : 0 < d) (c : ℝ) : Continuous (pole d c) := by
  exact continuous_const.div
    ((continuous_const.add (continuous_id.sub continuous_const).abs).pow 2)
    (fun t => by change (d + |t - c|)^2 ≠ 0; positivity)

theorem pole_mass {d : ℝ} (hd : 0 < d) (c a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, pole d c t) ≤ 2 := by
  have hi (x y : ℝ) : IntervalIntegrable (pole d c) MeasureTheory.volume x y :=
    (pole_cont hd c).intervalIntegrable x y
  have left (x : ℝ) (hx : x ≤ c) : (∫ t in x..c, pole d c t) ≤ 1 := by
    have der (t : ℝ) (ht : t ∈ Set.uIcc x c) :
        HasDerivAt (fun s => d / (d + (c-s))) (pole d c t) t := by
      rw [Set.uIcc_of_le hx] at ht
      have h : 0 ≤ c-t := sub_nonneg.mpr ht.2
      simpa only [pole, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub,
        zero_mul, zero_sub, mul_neg, mul_one, neg_neg] using
        (hasDerivAt_const t d).fun_div (((hasDerivAt_id' t).const_sub c).const_add d)
          (show d + (c-t) ≠ 0 by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (hi _ _),
      sub_self, add_zero, div_self hd.ne']
    have : 0 ≤ c-x := sub_nonneg.mpr hx
    exact sub_le_self _ (by positivity)
  have right (x : ℝ) (hx : c ≤ x) : (∫ t in c..x, pole d c t) ≤ 1 := by
    have der (t : ℝ) (ht : t ∈ Set.uIcc c x) :
        HasDerivAt (fun s => (-d) / (d + (s-c))) (pole d c t) t := by
      rw [Set.uIcc_of_le hx] at ht
      have h : 0 ≤ t-c := sub_nonneg.mpr ht.1
      simpa only [pole, abs_of_nonneg h, zero_mul, zero_sub, mul_one, neg_neg] using
        (hasDerivAt_const t (-d)).fun_div (((hasDerivAt_id' t).sub_const c).const_add d)
          (show d + (t-c) ≠ 0 by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (hi _ _),
      sub_self, add_zero, neg_div, neg_div, div_self hd.ne']
    have : 0 ≤ x-c := sub_nonneg.mpr hx
    have : 0 ≤ d / (d + (x-c)) := by positivity
    linarith
  refine (intervalIntegral.integral_mono_interval (min_le_left a c) hab (le_max_left b c)
    (Filter.Eventually.of_forall (pole_nonneg hd c)) (hi _ _)).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ c) (hi c _)]
  linarith only [left _ (min_le_right a c), right _ (le_max_right b c)]

theorem pole_near {d c t : ℝ} (hd : 0 < d) (h : |t-c| ≤ d) :
    1 ≤ 4*d*pole d c t := by
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ d + |t-c|) (add_le_add_right h d) 2
  unfold pole
  field_simp
  nlinarith

theorem pole_far {d c t : ℝ} (hd : 0 < d) (h : d ≤ |t-c|) :
    1 ≤ (4/d)*pole d c t * |t-c|^2 := by
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ d + |t-c|) (add_le_add_left h |t-c|) 2
  unfold pole
  field_simp
  nlinarith

end DTwo
end

section
open scoped Classical

namespace DTwo

theorem periodize {S : Set ℝ} (hS : MeasurableSet S) (hs : S ⊆ Set.Ioc (0:ℝ) (1/4))
    {F : ℝ → ℂ} (_hF : Continuous F) (hp : Function.Periodic F 1)
    {δ M : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4) (_hM : 0 ≤ M)
    (h : ∀ θ : ℝ, (∫ t in (θ-δ)..(θ+δ), if t ∈ S then ‖F t‖^2 else 0) ≤ M) :
    ∃ U : Set ℝ, MeasurableSet U ∧ (∀ t, t ∈ U ↔ t+1 ∈ U) ∧
      (∀ t ∈ Set.Ioc (0:ℝ) 1, t ∈ U ↔ t ∈ S) ∧
      (∀ θ : ℝ, (∫ t in (θ-δ)..(θ+δ), if t ∈ U then ‖F t‖^2 else 0) ≤ M) := by
  let U := (Int.fract : ℝ → ℝ) ⁻¹' S
  refine ⟨U, hS.preimage measurable_fract, ?_, ?_, ?_⟩
  · intro t
    change Int.fract t ∈ S ↔ Int.fract (t+1) ∈ S
    rw [Int.fract_add_one]
  · intro t ht
    change Int.fract t ∈ S ↔ t ∈ S
    rcases ht.2.eq_or_lt with he | hl
    · subst t
      have h₀ : (0 : ℝ) ∉ S := fun h₀ => (lt_irrefl _) (hs h₀).1
      have h₁ : (1 : ℝ) ∉ S := fun h₁ => by linarith [(hs h₁).2]
      simp [h₀, h₁]
    · rw [Int.fract_eq_self.mpr ⟨ht.1.le, hl⟩]
  · intro θ
    -- All points of U in the interval have the same floor as its right endpoint.
    let k : ℤ := ⌊θ + δ⌋
    let g : ℝ → ℝ := fun x => if x ∈ S then ‖F x‖^2 else 0
    calc
      _ = ∫ t in (θ-δ)..(θ+δ), g (t - (k : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith : θ - δ ≤ θ + δ)] at ht
        have hmem : t ∈ U ↔ t - (k : ℝ) ∈ S := by
          change Int.fract t ∈ S ↔ _
          constructor
          · intro htS
            have hk : k = ⌊t⌋ := by
              apply Int.floor_eq_iff.mpr
              have hf := Int.floor_add_fract t
              constructor <;> linarith [ht.1, ht.2, (hs htS).1, (hs htS).2]
            rw [hk]
            exact htS
          · intro htS
            have he := Int.fract_eq_self.mpr
              (And.intro (hs htS).1.le (show t - (k : ℝ) < 1 by linarith [(hs htS).2]))
            rw [Int.fract_sub_intCast] at he
            rwa [he]
        have hper : F (t - (k : ℝ)) = F t := by
          simpa only [zsmul_eq_mul, mul_one] using hp.sub_zsmul_eq (x := t) k
        simp only [g, hmem, hper]
      _ = ∫ t in (θ - (k : ℝ) - δ)..(θ - (k : ℝ) + δ), g t := by
        rw [intervalIntegral.integral_comp_sub_right,
          show θ - δ - (k : ℝ) = θ - (k : ℝ) - δ by linarith,
          show θ + δ - (k : ℝ) = θ - (k : ℝ) + δ by linarith]
      _ ≤ M := h (θ - (k : ℝ))

end DTwo
end

section
namespace DTwo
open Finset Real MeasureTheory
open scoped Classical
noncomputable section

/-- Away from a small rational the kernel contributes at most a constant times
1/τ in total, since q ≤ 2 φ(q)². -/
private lemma wing_charge {u q φ τ c t : ℝ}
    (hq : 0 < q) (hφ : 0 < φ) (ht : 0 < τ) (hr : q ≤ 2*φ^2)
    (hu : 0 ≤ u) (hu' : u * |t-c| * φ ≤ 2) (hf : τ/q ≤ |t-c|) :
    u^2 ≤ (32/τ) * pole (τ/q) c t := by
  have hd := div_pos ht hq
  have pp := pole_nonneg hd c t
  have h := pole_far hd hf
  rw [div_div_eq_mul_div] at h
  have b := pow_le_pow_left₀ (show 0 ≤ u * |t-c| * φ by positivity) hu' 2
  have p : 0 < |t-c| := hd.trans_le hf
  apply le_of_mul_le_mul_right _ (show 0 < |t-c|^2 * φ^2 by positivity)
  calc
    _ ≤ 4 := by linarith only [b]
    _ ≤ 4 * (4*q/τ * pole (τ/q) c t * |t-c|^2) := by linarith only [h]
    _ = (16/τ * pole (τ/q) c t * |t-c|^2)*q := by ring
    _ ≤ (16/τ * pole (τ/q) c t * |t-c|^2)*(2*φ^2) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

private def modelKernel (τ t : ℝ) :=
  ∑ b ∈ range 31, pole (τ/30) ((b:ℝ)/30) t

private lemma model_charge {m τ t : ℝ} (hm : 0 ≤ m) (ht : 0 < τ)
    (h : ∃ b ∈ range 31, τ < |30*t - (b:ℝ)| ∧ m * |30*t - (b:ℝ)| ≤ 240) :
    m^2 ≤ 230400/τ * modelKernel τ t := by
  obtain ⟨b,hb,hb',hu⟩ := h
  have eq : |30*t - (b:ℝ)| = 30 * |t - b/30| := by
    rw [show 30*t - (b:ℝ) = 30 * (t-b/30) by ring,abs_mul]
    norm_num
  rw [eq] at hb' hu
  have hd : 0 < τ/30 := by positivity
  have hp := pole_far hd (show τ/30 ≤ |t - b/30| by linarith)
  have hsum : pole (τ/30) ((b:ℝ)/30) t ≤ modelKernel τ t :=
    single_le_sum (f := fun i : ℕ => pole (τ/30) ((i:ℝ)/30) t)
      (fun i _ => pole_nonneg hd _ _) hb
  have hu' : m * |t-b/30| ≤ 8 := by linarith
  have pos : 0 < |t-b/30| := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < |t-b/30|^2 by positivity)
  calc
    _ ≤ 64 := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) hu' 2).trans (by norm_num)
    _ ≤ 64 * (4/(τ/30) * pole (τ/30) ((b:ℝ)/30) t * |t-b/30|^2) := by
      linarith only [hp]
    _ = 7680 / τ * pole (τ/30) ((b:ℝ)/30) t * |t-b/30|^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
      (div_le_div_of_nonneg_right (by norm_num) ht.le) hsum
      (pole_nonneg hd _ _) (by positivity)) (sq_nonneg _)

private def charge (τ R C : ℝ) := 96/τ + 4*C^2*τ/R^6

private lemma point_charge {z p m X C τ R q φ c t : ℝ} {deep : Prop} [Decidable deep]
    (hx : 0 ≤ X) (ht : 0 < τ) (hr : 0 < R) (hq : 0 < q) (hφ : 0 < φ)
    (hratio : q ≤ 2*φ^2)
    (hz : 0 ≤ z) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hcap : z ≤ C) (htri : z ≤ p + m + 10 * √X)
    (hmodel : ∃ b ∈ range 31, τ < |30*t - (b:ℝ)| ∧ m * |30*t - (b:ℝ)| ≤ 240)
    (hsmall : ¬deep → q ≤ R^6 → τ/q < |t-c|)
    (hwing : ¬deep → τ/q < |t-c| → p * |t-c| * φ ≤ 2) :
    z^2 ≤ 3 * (if deep then p^2 else 0) + 300*X +
        691200/τ * modelKernel τ t + charge τ R C * pole (τ/q) c t := by
  have hd := div_pos ht hq
  have pq := pole_nonneg hd c t
  have hmodel' := model_charge hm ht hmodel
  have htri' : z^2 ≤ 3*p^2 + 3*m^2 + 300*X := by
    nlinarith only [pow_le_pow_left₀ hz htri 2, sq_nonneg (p-m),
      sq_nonneg (p-10*√X),sq_nonneg (m-10*√X),Real.sq_sqrt hx]
  have hpos : 0 ≤ 4*C^2*τ/R^6*pole (τ/q) c t := by positivity
  have hpos' : 0 ≤ 96/τ*pole (τ/q) c t := by positivity
  unfold charge
  rw [show (691200:ℝ)/τ = 3 * (230400/τ) by ring]
  by_cases h : deep
  · rw [ite_eq_left h]
    linarith only [hmodel',htri',hpos,hpos']
  rw [ite_eq_right h]
  by_cases out : τ/q < |t-c|
  · have w := wing_charge hq hφ ht hratio hp (hwing h out) out.le
    rw [show (96:ℝ)/τ = 3 * (32/τ) by ring]
    linarith only [hmodel',htri',hpos,w]
  have hq' : R^6 < q := lt_of_not_ge (out ∘ hsmall h)
  have i := pole_near hd (le_of_not_gt out)
  have near : z^2 ≤ 4*C^2*τ/R^6 * pole (τ/q) c t := by
    calc
      z^2 ≤ C^2 := pow_le_pow_left₀ hz hcap 2
      _ ≤ C^2 * (4*(τ/q)*pole (τ/q) c t) := le_mul_of_one_le_right (sq_nonneg _) i
      _ = 4*C^2*τ/q * pole (τ/q) c t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hq'.le) pq
  linarith only [near,hpos',hmodel',sq_nonneg m,hx]

end
end DTwo
end

section
namespace DTwo
open Finset Real MeasureTheory intervalIntegral
open scoped Classical
noncomputable section

private lemma localized {Z P : ℝ → ℂ} {S T : Set ℝ} {F : ℝ → ℝ}
    {X R τ C q φ c H θ A : ℝ} (hp : Continuous P) (hz : Continuous Z)
    (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hx : 0 ≤ X) (hr : 0 < R) (hd : 0 < τ) (hq : 0 < q)
    (hφ : 0 < φ) (hratio : q ≤ 2*φ^2) (hh : 0 < H)
    (hPP : (∫ t in (θ-1/(4*H))..(θ+1/(4*H)), if t ∈ T then ‖P t‖^2 else 0) ≤ A)
    (hcap : ∀ t ∈ S, ‖Z t‖ ≤ C)
    (htri : ∀ t ∈ S, ‖Z t‖ ≤ ‖P t‖ + |F t| + 10 * √X)
    (hmodel : ∀ t ∈ S, ∃ b ∈ range 31, τ < |30*t - (b:ℝ)| ∧ |F t| * |30*t - (b:ℝ)| ≤ 240)
    (hsmall : ∀ t ∈ S, t ∉ T → q ≤ R^6 → τ/q < |t-c|)
    (hwing : ∀ t ∈ Set.Icc (θ-1/(4*H)) (θ+1/(4*H)), t ∈ S → t ∉ T →
      τ/q < |t-c| → ‖P t‖ * |t-c| * φ ≤ 2) :
    (∫ t in (θ-1/(4*H))..(θ+1/(4*H)), if t ∈ S then ‖Z t‖^2 else 0) ≤
    3*A + 300*X/(2*H) + 50000000/τ + 8*C^2*τ/R^6 := by
  let a := θ-1/(4*H)
  let b := θ+1/(4*H)
  have hab : a ≤ b := by unfold a b; linarith [show 0 < 1/(4*H) by positivity]
  have hd' : 0 < τ/30 := by positivity
  have hq' : 0 < τ/q := by positivity
  have hch : 0 ≤ charge τ R C := by unfold charge; positivity
  have zz : IntervalIntegrable (fun t => if t ∈ S then ‖Z t‖^2 else (0:ℝ)) volume a b :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
      ((hz.norm.pow 2).intervalIntegrable a b (μ:=volume))).indicator hs)
  have pp : IntervalIntegrable (fun t => if t ∈ T then ‖P t‖^2 else (0:ℝ)) volume a b :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
      ((hp.norm.pow 2).intervalIntegrable a b (μ:=volume))).indicator ht)
  have mk : Continuous (modelKernel τ) :=
    continuous_finsetSum _ (fun i _ => pole_cont hd' ((i:ℝ)/30))
  have mki := mk.intervalIntegrable a b (μ:=volume)
  have pi' := (pole_cont hq' c).intervalIntegrable a b (μ:=volume)
  have mkb : (∫ t in a..b, modelKernel τ t) ≤ 62 := by
    unfold modelKernel
    rw [integral_finsetSum (s:=range 31) (fun (i : ℕ) _ => (pole_cont hd' ((i:ℝ)/30)).intervalIntegrable _ _)]
    refine le_trans (sum_le_sum (g:=fun _ => (2:ℝ)) fun i _ => pole_mass hd' _ _ _ hab) ?_
    norm_num
  have main := ((pp.const_mul 3).add (intervalIntegrable_const (c:=300*X))).add
    (mki.const_mul (691200/τ))
  refine (intervalIntegral.integral_mono_on hab zz
    (main.add (pi'.const_mul (charge τ R C))) ?_).trans ?_
  swap
  · rw [intervalIntegral.integral_add main (pi'.const_mul _),
      intervalIntegral.integral_add ((pp.const_mul 3).add intervalIntegrable_const) (mki.const_mul _),
      intervalIntegral.integral_add (pp.const_mul 3) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [intervalIntegral.integral_const_mul]
    have hba : (b-a)*(300*X) = 300*X/(2*H) := by unfold a b; ring
    rw [hba]
    have h1 := mul_le_mul_of_nonneg_left mkb (by positivity : (0:ℝ) ≤ 691200/τ)
    have h2 := mul_le_mul_of_nonneg_left (pole_mass hq' c a b hab) hch
    change (∫ t in a..b, if t ∈ T then ‖P t‖^2 else 0) ≤ A at hPP
    unfold charge at h2 ⊢
    simp only [div_eq_mul_inv] at h1 h2 hPP ⊢
    linarith only [h1,h2,hPP,inv_pos.mpr hd]
  · intro t hi
    by_cases h : t ∈ S
    · rw [ite_eq_left h]
      exact point_charge (deep:=t ∈ T) hx hd hr hq hφ hratio
        (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) (hcap t h) (htri t h)
        (hmodel t h) (hsmall t h) (hwing t hi h)
    · have hmod : 0 ≤ modelKernel τ t := sum_nonneg fun _ _ => pole_nonneg hd' _ _
      have hpole := pole_nonneg hq' c t
      rw [ite_eq_right h]
      split <;> positivity
end
end DTwo
end

section
namespace DTwo

noncomputable def ex (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

theorem wing {X Q q : ℕ} {B β : ℝ} {z : ℂ} (hX : (1:ℝ) ≤ Real.log X) (hx : (0:ℝ)<X)
    (hQ : (Q:ℝ) ≤ Real.log X ^ B) (hq : 1 ≤ q) (hqq : q ≤ Q) (hβ : 0 < |β|)
    (hb : |β| ≤ 1/2) (hbQ : |β| ≤ (Q:ℝ)/X)
    (hgeom : ‖∑ n ∈ Finset.Ioc 0 X, ex (β * n)‖ ≤ 1/(2*|β|))
    (hgrh : ‖z - ((ArithmeticFunction.moebius q:ℤ):ℂ)/(q.totient:ℂ) *
      (∑ n ∈ Finset.Icc 1 X, ex ((n:ℝ)*β))‖ ≤ (X:ℝ) * Real.log X ^ (-(2*B:ℝ))) :
    ‖z‖ * |β| * (q.totient:ℝ) ≤ 2 := by
  let S := ∑ n ∈ Finset.Icc 1 X, ex ((n:ℝ)*β)
  let A := ((ArithmeticFunction.moebius q:ℤ):ℂ)/(q.totient:ℂ) * S
  have hφ : (0:ℝ) < q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  have hφQ : (q.totient : ℝ) ≤ Q := by exact_mod_cast (Nat.totient_le q).trans hqq
  have hl : 0 < Real.log X := by linarith
  have hL := Real.rpow_pos_of_pos hl B
  have hS : ‖S‖ ≤ 1/(2*|β|) := by
    have hI : Finset.Ioc 0 X = Finset.Icc 1 X := by
      ext n
      rw [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [hI] at hgeom
    simpa only [S, mul_comm β] using hgeom
  have hμ : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hmain : ‖A‖ * |β| * (q.totient : ℝ) ≤ 1/2 := by
    unfold A
    rw [norm_mul, norm_div, Complex.norm_natCast]
    calc
      _ ≤ (1 / (q.totient : ℝ)) * (1 / (2*|β|)) * |β| * (q.totient : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (div_le_div_of_nonneg_right hμ hφ.le) hS (norm_nonneg _) (by positivity))
          hβ.le) hφ.le
      _ = 1/2 := by field_simp
  have herr : ‖z - A‖ * |β| * (q.totient : ℝ) ≤ 1 := by
    have hβL := hbQ.trans (div_le_div_of_nonneg_right hQ hx.le)
    calc
      _ ≤ (X:ℝ) * Real.log X ^ (-(2*B:ℝ)) *
          (Real.log X ^ B / X) * Real.log X ^ B :=
        mul_le_mul (mul_le_mul hgrh hβL hβ.le (by positivity)) (hφQ.trans hQ)
          hφ.le (by positivity)
      _ = 1 := by
        rw [Real.rpow_neg hl.le, two_mul B, Real.rpow_add hl]
        field_simp
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_le_norm_sub_add z A) hβ.le) hφ.le
  linarith only [h, hmain, herr]

end DTwo
end

section
namespace DTwo

/-- All major arcs meeting this small window have the same rational centre. -/
theorem center {X Q H : ℕ} (hx : (0:ℝ) < X) (hQ : 1 ≤ Q) (hH : 1 ≤ H)
    (hsep : 100 * (Q:ℝ)^2 ≤ H) (hsep' : 100 * (Q:ℝ)^3 ≤ X) (θ : ℝ) :
    ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      ∀ t ∈ Set.Icc (θ-1/(4*(H:ℝ))) (θ+1/(4*(H:ℝ))),
        t ∈ Set.Ioc (0:ℝ) (1/4) →
        (∃ (r : ℕ) (b : ℤ), 1 ≤ r ∧ (r:ℝ) ≤ Q ∧ b.natAbs.Coprime r ∧
          |t-(b:ℝ)/r| ≤ (Q:ℝ)/X) → |t-(a:ℝ)/q| ≤ (Q:ℝ)/X := by
  let δ := (Q : ℝ)/X
  let ρ := 1/(4*(H : ℝ))
  let hit := fun t : ℝ => ∃ (r : ℕ) (b : ℤ), 1 ≤ r ∧ (r:ℝ) ≤ Q ∧
    b.natAbs.Coprime r ∧ |t-(b:ℝ)/r| ≤ δ
  by_cases h : ∃ t ∈ Set.Icc (θ-ρ) (θ+ρ), t ∈ Set.Ioc (0:ℝ) (1/4) ∧ hit t
  · obtain ⟨u, hu, hu', q, b, hq, hqQ, hcop, hub⟩ := h
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have hδ : 0 ≤ δ := by unfold δ; positivity
    have hρ : 0 ≤ ρ := by unfold ρ; positivity
    have hd : δ * (Q:ℝ)^2 ≤ 1/100 := by
      unfold δ
      rw [div_mul_eq_mul_div, div_le_iff₀ hx]
      linarith only [hsep']
    have hw : ρ * (Q:ℝ)^2 ≤ 1/400 := by
      unfold ρ
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [hsep]
    have hdq : δ * (q:ℝ) ≤ 1/100 :=
      (mul_le_mul_of_nonneg_left (show (q:ℝ) ≤ (Q:ℝ)^2 by nlinarith) hδ).trans hd
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hub
    have hb : 0 ≤ b := by
      have hab : -δ < (b:ℝ)/q := by linarith only [hu₂, hu'.1]
      have hb' : (-1:ℝ) < b := by linarith only [(lt_div_iff₀ hq0).mp hab, hdq]
      have : (-1:ℤ) < b := by exact_mod_cast hb'
      omega
    have hbcast : (b.natAbs : ℝ) = b := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb]
    have hbq : b.natAbs ≤ q := by
      have hab : (b:ℝ)/q ≤ 1/4 + δ := by linarith only [hu₁, hu'.2]
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
      have hb' : (b.natAbs : ℝ) ≤ q := by
        linarith only [(div_le_iff₀ hq0).mp hab, hdq, hbcast, hq1]
      exact_mod_cast hb'
    refine ⟨q, b.natAbs, hq, by exact_mod_cast hqQ, hbq, hcop, ?_⟩
    rintro t ht _ ⟨r,c,hr,hrQ,_,hc⟩
    have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp hc
    change θ - ρ ≤ t ∧ t ≤ θ + ρ at ht
    have hdiff : |(b:ℝ)/q - (c:ℝ)/r| ≤ 2*δ + 2*ρ := by
      apply abs_le.mpr
      constructor <;> linarith only [ht.1, ht.2, hu.1, hu.2, hu₁, hu₂, ht₁, ht₂]
    have hqr : (q:ℝ)*r ≤ (Q:ℝ)^2 := by
      rw [sq]; exact mul_le_mul hqQ hrQ hr0.le (by positivity)
    rw [div_sub_div _ _ hq0.ne' hr0.ne', abs_div, abs_of_pos (mul_pos hq0 hr0),
      div_le_iff₀ (mul_pos hq0 hr0)] at hdiff
    have hsmall : |(b:ℝ)*r - (q:ℝ)*c| < 1 := by
      have hbound := hdiff.trans (mul_le_mul_of_nonneg_left hqr (by positivity))
      linarith only [hd,hw,hbound]
    have hzero : |b*(r:ℤ) - (q:ℤ)*c| < 1 := by exact_mod_cast hsmall
    have hcross : b*(r:ℤ) = (q:ℤ)*c := by
      obtain ⟨hl,hr'⟩ := abs_lt.mp hzero
      omega
    have he : (b:ℝ)/q = (c:ℝ)/r := by
      rw [div_eq_div_iff hq0.ne' hr0.ne', mul_comm (c:ℝ)]
      exact_mod_cast hcross
    rw [hbcast, he]
    exact hc
  · refine ⟨1, 0, le_rfl, hQ, by decide, by decide, ?_⟩
    intro t ht ht' hhit
    exact False.elim (h ⟨t, ht, ht', hhit⟩)

end DTwo
end

section
open Filter Finset Real Chebyshev

namespace DTwo

noncomputable def prDiff (X : ℕ) (t : ℝ) : ℂ :=
    (∑ k ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt k : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * k * t)) -
    ∑ k ∈ Finset.Icc 3 (X - 3), ((if k.Prime then Real.log k else 0 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * k * t)

-- Adapted from Conjectures.Goldbach.AtgRoughPrimePowers in goldbach-proofs
-- (Apache-2.0), retaining the uniform Chebyshev estimate.
private theorem pr_cheb : ∀ᶠ X : ℕ in atTop, psi X - theta X ≤ 2 * √X := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hbound : ∀ᶠ x : ℝ in atTop, psi x - theta x ≤ 2 * √x := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), hlog] with x hx hsmall
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have h2 : 0 < log 2 := log_pos (by norm_num)
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hl : log x ≤ 1 / 4 * x ^ (1 / 6 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx1),
        abs_of_nonneg (rpow_nonneg hx0.le (1 / 6 : ℝ))] using hsmall
    let N := ⌊log x / log 2⌋₊
    have hN : 2 ≤ N := by
      apply Nat.le_floor
      rw [le_div_iff₀ h2, Nat.cast_ofNat, ← h4]
      exact Real.log_le_log (by norm_num) hx
    have hc : ((Ioc 2 N).card : ℝ) ≤ log x / log 2 := by
      rw [Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le N 2)).trans
        (Nat.floor_le (div_nonneg (log_nonneg hx1) h2.le))
    have htail : (∑ k ∈ Ioc 2 N, theta (x ^ (1 / (k : ℝ)))) ≤ 1 / 2 * √x := by
      calc
        _ ≤ ∑ _k ∈ Ioc 2 N, log 4 * x ^ (1 / 3 : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          have hk3 : (3 : ℝ) ≤ k := by
            exact_mod_cast (show 3 ≤ k from (mem_Ioc.mp hk).1)
          refine (theta_le_log4_mul_x (rpow_nonneg hx0.le _)).trans ?_
          exact mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_exponent_le hx1 (one_div_le_one_div_of_le (by norm_num) hk3))
            (log_nonneg (by norm_num))
        _ = ((Ioc 2 N).card : ℝ) * (log 4 * x ^ (1 / 3 : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (log x / log 2) * (log 4 * x ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 2 * log x * x ^ (1 / 3 : ℝ) := by
          rw [h4]
          field_simp
        _ ≤ 2 * (1 / 4 * x ^ (1 / 6 : ℝ)) * x ^ (1 / 3 : ℝ) := by
          gcongr
        _ = 1 / 2 * √x := by
          rw [sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 6 + 1 / 3 by norm_num,
            Real.rpow_add hx0]
          ring
    rw [psi_eq_theta_add_sum_theta (show 2 ≤ x by linarith), add_sub_cancel_left,
      ← add_sum_Ioc_eq_sum_Icc hN, Nat.cast_ofNat, ← sqrt_eq_rpow]
    have hs : theta (√x) ≤ 3 / 2 * √x :=
      (theta_le_log4_mul_x (sqrt_nonneg x)).trans
        (mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) (sqrt_nonneg x))
    linarith only [hs, htail]
  exact (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hbound

theorem prDiff_bound : ∀ᶠ X : ℕ in Filter.atTop, ∀ t, ‖prDiff X t‖ ≤ 10 * Real.sqrt X := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (6 : ℕ), pr_cheb,
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hlog]
    with X hX hcheb hsmall
  intro t
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX : Real.log X ≤ √X := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hX1), ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg _), one_mul] using hsmall
  let A := Finset.Icc 1 X
  let B := Finset.Icc 3 (X - 3)
  let f : ℕ → ℂ := fun k => (ArithmeticFunction.vonMangoldt k : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * k * t)
  have hnorm (k : ℕ) : ‖f k‖ = ArithmeticFunction.vonMangoldt k := by
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  have hsub : B ⊆ A := by
    intro k hk
    simp only [B, mem_Icc] at hk
    simp only [A, mem_Icc]
    omega
  have hcard : (A \ B).card = 5 := by
    rw [Finset.card_sdiff_of_subset hsub]
    simp only [A, B, Nat.card_Icc]
    omega
  have heq : prDiff X t = (∑ k ∈ A \ B, f k) + ∑ k ∈ B with ¬k.Prime, f k := by
    unfold prDiff
    rw [show (∑ k ∈ Icc 1 X, (ArithmeticFunction.vonMangoldt k : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * k * t)) = (∑ k ∈ A \ B, f k) +
        ∑ k ∈ B, f k from (Finset.sum_sdiff hsub).symm, add_sub_assoc, Finset.sum_filter]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : k.Prime
    · simp [hp, f, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp, f]
  have hends : ‖∑ k ∈ A \ B, f k‖ ≤ 5 * √X := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ A \ B, √X := by
        apply Finset.sum_le_sum
        intro k hk
        have hkA := (Finset.mem_sdiff.mp hk).1
        simp only [A, mem_Icc] at hkA
        rw [hnorm]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          ((Real.log_le_log (by exact_mod_cast hkA.1) (by exact_mod_cast hkA.2)).trans hlogX)
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]; norm_num
  have hmid : ‖∑ k ∈ B with ¬k.Prime, f k‖ ≤ 2 * √X := by
    refine (norm_sum_le _ _).trans (le_trans ?_ hcheb)
    simp only [hnorm]
    rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro k hk
    simp only [B, mem_filter, mem_Icc] at hk
    simp only [mem_filter, mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, hk.2⟩
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  linarith only [hends, hmid, Real.sqrt_nonneg (X : ℝ)]

end DTwo
end

section
namespace DTwo

noncomputable def model (x : ℕ) : ℝ :=
  if Nat.Coprime x 30 then 15 / 4 else 0

noncomputable def pr (x : ℕ) : ℝ :=
  if x.Prime then Real.log x else 0

noncomputable def wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 3 (n - 3), (f x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * t)

noncomputable def Z (X : ℕ) := wave X (fun x => pr x - model x)

noncomputable def primeSum (X : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt k : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * k * t)

theorem Z_period (X : ℕ) : Function.Periodic (Z X) 1 := by
  intro t
  unfold Z wave
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add,
    mul_comm (2 * (Real.pi : ℂ) * Complex.I) (x : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem triangle {X : ℕ} (hb : ∀ t, ‖prDiff X t‖ ≤ 10 * Real.sqrt X) (t : ℝ) :
    ‖Z X t‖ ≤ ‖primeSum X t‖ + |‖wave X model t‖| + 10 * Real.sqrt X := by
  have hz : Z X t = wave X pr t - wave X model t := by
    simp only [Z, wave, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  have hd : prDiff X t = primeSum X t - wave X pr t := rfl
  have heq : Z X t = primeSum X t - wave X model t - prDiff X t := by
    rw [hz, hd]
    ring
  rw [heq, abs_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (hb t))

end DTwo
end

section
namespace DTwo
noncomputable section
open Finset Real Filter MeasureTheory
open scoped Classical

def dark (X Q : ℕ) : Set ℝ :=
  {t : ℝ | ∃ (r : ℕ) (b : ℤ), 1 ≤ r ∧ (r:ℝ) ≤ Q ∧ b.natAbs.Coprime r ∧
    |t - (b:ℝ)/r| ≤ (Q:ℝ)/X}ᶜ

def lowFree (S : Set ℝ) (R τ : ℝ) : Prop :=
  ∀ t ∈ S, ∀ (q a : ℕ), 1 ≤ q → (q:ℝ) ≤ R^6 → a ≤ q → τ < |q*t-(a:ℝ)|

def wideApprox (X Q : ℕ) (B : ℝ) : Prop :=
  ∀ q a : ℕ, 1 ≤ q → q ≤ Q → a.Coprime q → ∀ β : ℝ, |β| ≤ (Q:ℝ)/X →
    ‖primeSum X ((a:ℝ)/q+β) - ((ArithmeticFunction.moebius q:ℤ):ℂ) / (q.totient:ℂ) *
        (∑ n ∈ Icc 1 X, ex ((n:ℝ)*β))‖ ≤ (X:ℝ) * log (X:ℝ)^(-(2*B:ℝ))

def windowInput (T : Set ℝ) (f : ℝ → ℂ) (H : ℕ) (A : ℝ) : Prop :=
  ∀ θ : ℝ, (∫ t in (θ-1/(4*(H:ℝ)))..(θ+1/(4*(H:ℝ))), if t ∈ T then ‖f t‖^2 else 0) ≤ A

def geomRule : Prop := ∀ (X : ℕ) (β : ℝ), 0 < |β| → |β| ≤ 1/2 →
  ‖∑ n ∈ Ioc 0 X, ex (β*n)‖ ≤ 1/(2*|β|)

def modelRule (X : ℕ) : Prop :=
  ∀ t ∈ Set.Ioc (0:ℝ) (1/4), ∃ b ∈ range 31,
    |‖wave X model t‖| * |30*t - (b:ℝ)| ≤ 240

private theorem local_energy {X Q H : ℕ} {B R τ C A : ℝ} {S : Set ℝ}
    (hx : (0:ℝ) < X) (hlog : 1 ≤ log X)
    (hQ : 1 ≤ Q) (hQ' : (Q:ℝ) ≤ log X ^ B) (hH : 1 ≤ H)
    (hsep : 100*(Q:ℝ)^2 ≤ H) (hsep' : 100*(Q:ℝ)^3 ≤ X)
    (hr : 10^30 ≤ R) (ht : 0 < τ)
    (hS : MeasurableSet S) (hS' : S ⊆ Set.Ioc (0:ℝ) (1/4)) (hfree : lowFree S R τ)
    (hcap : ∀ t ∈ S, ‖Z X t‖ ≤ C)
    (hmodel : modelRule X) (hpow : ∀ t, ‖prDiff X t‖ ≤ 10 * √X)
    (hsq : ∀ q : ℕ, 1 ≤ q → q ≤ 2*q.totient^2) (hg : geomRule)
    (hT : MeasurableSet (dark X Q)) (hap : wideApprox X Q B)
    (hPP : windowInput (dark X Q) (primeSum X) H A) :
    windowInput S (Z X) H
      (3*A + 300*X/(2*(H:ℝ)) + 50000000/τ + 8*C^2*τ/R^6) := by
  intro θ
  obtain ⟨q,a,hq,hqq,ha,hcop,unique⟩ := center hx hQ hH hsep hsep' θ
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hp : (0:ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hratio : (q:ℝ) ≤ 2*(q.totient:ℝ)^2 := by exact_mod_cast hsq q hq
  have hlarge : 30 ≤ R^6 := by
    have h : 1 ≤ R := by linarith only [hr]
    exact le_trans (by linarith only [hr] : 30 ≤ R) (le_self_pow₀ h (by decide))
  have hww : Continuous (Z X) := by unfold Z wave; fun_prop
  have hpr : Continuous (primeSum X) := by unfold primeSum; fun_prop
  refine localized (F:=fun t => ‖wave X model t‖) (c:=(a:ℝ)/q)
    hpr hww hS hT hx.le (by linarith only [hr]) ht hqr hp hratio
    (by exact_mod_cast hH : (0:ℝ) < H) (hPP θ) hcap
    (fun t _ => triangle hpow t) ?_ ?_ ?_
  · intro t ht'
    obtain ⟨b,hb,hb'⟩ := hmodel t (hS' ht')
    have hr' := hfree t ht' 30 b (by decide) (by norm_num; exact hlarge)
      (by have := mem_range.mp hb; omega)
    norm_num only [Nat.cast_ofNat] at hr'
    exact ⟨b,hb,hr',hb'⟩
  · intro t ht' _ hle
    have u := hfree t ht' q a hq hle ha
    have eq : |(q:ℝ)*t-(a:ℝ)| = |t-(a:ℝ)/q| * q := by
      rw [show (q:ℝ)*t-(a:ℝ)=(t-(a:ℝ)/q)*q by field_simp, abs_mul, abs_of_pos hqr]
    rw [div_lt_iff₀ hqr, ← eq]
    exact u
  · intro t hi ht' hdeep hf
    have member : ∃ (r : ℕ) (b : ℤ), 1 ≤ r ∧ (r:ℝ) ≤ Q ∧ b.natAbs.Coprime r ∧
        |t-(b:ℝ)/r| ≤ (Q:ℝ)/X := Set.notMem_compl_iff.mp hdeep
    have close := unique t hi (hS' ht') member
    have qone : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    have closest : |t-(a:ℝ)/q| ≤ 1/2 := by
      refine close.trans ((div_le_iff₀ hx).mpr ?_)
      have := le_self_pow₀ qone (show 3 ≠ 0 by decide)
      linarith only [this,qone,hsep']
    have pos := (div_pos ht hqr).trans hf
    have approx := hap q a hq hqq hcop _ close
    rw [show (a:ℝ)/q+(t-(a:ℝ)/q)=t by ring] at approx
    exact wing hlog hx hQ' hq hqq pos closest close (hg X _ pos closest) approx
end
end DTwo
end

section
namespace DTwo
open MeasureTheory
open scoped Classical

noncomputable def four (S : Set ℝ) (Z : ℝ → ℂ) (m : ℕ) :=
  ∫ t, S.indicator (fun u => Z u ^ 2 * Complex.exp
    (((2 * Real.pi * (-(m:ℝ)*u):ℝ):ℂ)*Complex.I)) t ∂(volume.restrict (Set.Ioc (0:ℝ) 1))

def ShortRule : Prop :=
  ∀ {S : Set ℝ}, MeasurableSet S →
    (∀ x : ℝ, x ∈ S ↔ x + 1 ∈ S) →
    ∀ {F G : ℝ → ℂ}, Continuous F → Function.Periodic F 1 →
    Continuous G → Function.Periodic G 1 →
    ∀ (a H : ℕ), 1 ≤ H → ∀ {MF : ℝ}, 0 ≤ MF →
    (∀ θ : ℝ, ∫ β in (θ - 1 / (4 * (H : ℝ)))..(θ + 1 / (4 * (H : ℝ))),
        (if β ∈ S then ‖F β‖ ^ 2 else 0) ≤ MF) →
    ∑ N ∈ Finset.Icc a (a + H),
        ‖∫ β in (0 : ℝ)..1, if β ∈ S then F β * G β * ex (-(N : ℝ) * β) else 0‖ ^ 2 ≤
      (Real.pi ^ 2 / 2) * (H : ℝ) * MF * ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2

theorem window_parseval (rule : ShortRule) {S : Set ℝ} (hS : MeasurableSet S)
    (hs : S ⊆ Set.Ioc (0:ℝ) (1/4)) {Z : ℝ → ℂ} (hz : Continuous Z)
    (hp : Function.Periodic Z 1) (n H : ℕ) (hh : 1 ≤ H) {M A : ℝ}
    (hm : 0 ≤ M) (ha : 0 ≤ A) (he : (∫ t in (0:ℝ)..1, ‖Z t‖^2) ≤ A)
    (h : ∀ θ : ℝ, (∫ t in (θ-1/(4*(H:ℝ)))..(θ+1/(4*(H:ℝ))),
      if t ∈ S then ‖Z t‖^2 else 0) ≤ M) :
    (∑ m ∈ Finset.Icc n (n+H), ‖four S Z m‖^2) ≤ 8*(H:ℝ)*M*A := by
  have hhR : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have hd : 0 < 1 / (4 * (H : ℝ)) := by positivity
  have hd' : 1 / (4 * (H : ℝ)) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨U, hU, hu, hmemb, hw⟩ := periodize hS hs hz hp hd hd' hm h
  have hcoef (m : ℕ) : four S Z m =
      ∫ t in (0 : ℝ)..1, if t ∈ U then Z t * Z t * ex (-(m:ℝ)*t) else 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    unfold four
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hc : (((2 * Real.pi * (-(m:ℝ)*t):ℝ):ℂ)*Complex.I) =
        2 * (Real.pi:ℂ) * Complex.I * ((-(m:ℝ)*t:ℝ):ℂ) := by
      push_cast
      ring
    simp only [Set.indicator, hmemb t ht, pow_two, ex, hc]
  have hπ : Real.pi^2 / 2 ≤ 8 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  simp_rw [hcoef]
  refine (rule hU hu hz hp hz hp n H hh hm hw).trans ?_
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Real.pi ^ 2 / 2 * (H:ℝ) * M)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg H)) hm) ha)

end DTwo
end

section
namespace DTwo

/-- Absorb the short Parseval estimate and the uniform coefficient error
in half of the target window budget. -/
theorem costs {n L R H X : ℝ} (hn : 0 < n) (hL : R^100 ≤ L) (hR : 10^30 ≤ R)
    (hh : L^10 ≤ H) (hx : 0 ≤ X) (hx' : X ≤ 2*n) :
    let τ := R^3*L^2/n
    let cap := 24000*n*R/L^2
    let M := 3*(n/L^3) + 300*X/(2*H) + 50000000/τ + 8*cap^2*τ/R^6
    let E := 100000000000*n*R^2/L + 4*R^6*τ*cap^2
    2*(8*H*M*(48*n*L)) + H*E^2 ≤ H/2*n^2/L := by
  intro τ cap M E
  have hr : 1 ≤ R := by linarith only [hR]
  have hr0 : 0 < R := zero_lt_one.trans_le hr
  have hrl : R ≤ L := (le_self_pow₀ hr (by decide : 100 ≠ 0)).trans hL
  have hl : 1 ≤ L := hr.trans hrl
  have hl0 : 0 < L := hr0.trans_le hrl
  have hh0 : 0 < H := (pow_pos hl0 10).trans_le hh
  have hh' : R*L^2 ≤ H := calc
    R*L^2 ≤ L*L^2 := mul_le_mul_of_nonneg_right hrl (sq_nonneg _)
    _ = L^3 := by ring
    _ ≤ L^10 := pow_le_pow_right₀ hl (by decide)
    _ ≤ H := hh
  have h5 : R^5 ≤ L := (pow_le_pow_right₀ hr (by decide : 5 ≤ 100)).trans hL
  have h9 : R^9 ≤ L := (pow_le_pow_right₀ hr (by decide : 9 ≤ 100)).trans hL
  let u := n / (R*L^2)
  have hu : 0 ≤ u := by unfold u; positivity
  have a : n/L^3 ≤ u := by
    unfold u
    field_simp
    exact hrl
  have b : X/(2*H) ≤ u := by
    refine (div_le_div_of_nonneg_left hx (by positivity : 0 < 2*(R*L^2))
      (mul_le_mul_of_nonneg_left hh' (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
    unfold u
    field_simp
    linarith only [hx']
  have c : 50000000/τ ≤ 50000000*u := by
    unfold τ u
    field_simp
    exact one_le_pow₀ hr
  have d : 8*cap^2*τ/R^6 = 4608000000*u := by
    unfold cap τ u
    field_simp
    ring
  have hm : M ≤ 5000000000*u := by
    unfold M
    rw [mul_div_assoc]
    linarith only [a,b,c,d,hu]
  have he : E ≤ 200000000000*n*R^2/L := by
    unfold E cap τ
    field_simp
    linarith only [h9,hl0]
  have he0 : 0 ≤ E := by unfold E cap τ; positivity
  let v := H*n^2/(R*L)
  have hv : 0 ≤ v := by unfold v; positivity
  have e₁ : 2*(8*H*M*(48*n*L)) ≤ 3840000000000*v := calc
    _ ≤ 2*(8*H*(5000000000*u)*(48*n*L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)) (by norm_num)
    _ = _ := by unfold u v; field_simp; ring
  have e₂ : H*E^2 ≤ 40000000000000000000000*v := calc
    _ ≤ H*(200000000000*n*R^2/L)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he0 he 2) hh0.le
    _ ≤ _ := by unfold v; field_simp; linarith only [h5]
  have hc : 3840000000000 + 40000000000000000000000 ≤ R/2 := by linarith only [hR]
  calc
    _ ≤ (3840000000000 + 40000000000000000000000)*v := by
      rw [add_mul]
      exact add_le_add e₁ e₂
    _ ≤ R/2*v := mul_le_mul_of_nonneg_right hc hv
    _ = _ := by unfold v; field_simp

end DTwo
end

section
namespace DTwo
open Filter Real

private lemma scale_log_bound (a b d : ℝ) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, a * (Real.log x) ^ b ≤ x ^ d := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop b hd).const_mul_left a).eventuallyLE,
    eventually_ge_atTop (0 : ℝ)] with x hx hx0
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 d)] using hx)

private lemma scale_window {n H X : ℕ} (hn : 4 ≤ n)
    (hH : H = 2 * Nat.sqrt n) (hX : X = n + H)
    (hbig : 2 ≤ (X : ℝ) ^ ((1 : ℝ)/6)) :
    1 ≤ H ∧ X ≤ 2*n ∧ (H : ℝ)^2 ≤ 4*n ∧
      (X : ℝ) ^ (1/3+(1:ℝ)/12) ≤ H := by
  have hs := Nat.sqrt_le' n
  have hroot : 2 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hn
  have hlo : n ≤ H^2 := by
    have ht := Nat.lt_succ_sqrt' n
    exact ht.le.trans (Nat.pow_le_pow_left (by omega) 2)
  have hup : H^2 ≤ 4*n := by rw [hH, mul_pow]; exact Nat.mul_le_mul_left _ hs
  have hHn : H ≤ n := by nlinarith only [hs,hH,hroot]
  have hXn : X ≤ 2*n := by omega
  refine ⟨by omega, hXn, by exact_mod_cast hup, ?_⟩
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have he : 2 * ((X : ℝ) ^ (1/3+(1:ℝ)/12))^2 ≤ (X : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hbig (sq_nonneg _)).trans ?_
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx,
      show (1:ℝ)/6 + (1/3+(1:ℝ)/12) * ↑(2:ℕ) = 1 by norm_num, Real.rpow_one]
  have hlo' : (n:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast hlo
  have hXn' : (X:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hXn
  nlinarith only [he,hlo',hXn',Nat.cast_nonneg (α := ℝ) H]

private lemma scale_tail {n X c L D : ℝ} (hc : 0 < c) (hn : 0 ≤ n)
    (hX : X ≤ 2*n) (hL : 1 ≤ L) (hD : L ≤ D) (hcL : 2*c ≤ L) :
    c * X * D ^ (-(5:ℝ)) ≤ n / L^3 := by
  have hL0 : 0 < L := by linarith
  have hD0 : 0 < D := hL0.trans_le hD
  have h2 : 2*c ≤ L^2 := hcL.trans (by nlinarith)
  rw [Real.rpow_neg hD0.le, Real.rpow_ofNat, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    c * X * L ^ 3 ≤ c * (2*n) * L^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hc.le) (by positivity)
    _ = n * (2*c * L^3) := by ring
    _ ≤ n * (L^2 * L^3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) hn
    _ = n * L^5 := by ring
    _ ≤ n * D^5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0.le hD _) hn

theorem scale_conditions (B c : ℝ) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      let H := 2 * Nat.sqrt n
      let X := n + H
      let L := Real.log n
      let R := Real.log L
      let Q := ⌊Real.log X ^ B⌋₊
      1 ≤ H ∧ X ≤ 2*n ∧ (H:ℝ) ≤ (n:ℝ)/L^8 ∧ (X:ℝ)^(1/3+(1:ℝ)/12) ≤ H ∧
      1 ≤ Q ∧ 100*(Q:ℝ)^2 ≤ H ∧ 100*(Q:ℝ)^3 ≤ X ∧ R^100 ≤ L ∧ 10^30 ≤ R ∧
      L^10 ≤ H ∧ c * X * Real.log (X:ℝ)^(-(5:ℝ)) ≤ (n:ℝ)/L^3 := by
  have tn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tx : Tendsto (fun n : ℕ => ((n + 2 * Nat.sqrt n : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.cast_le.mpr (Nat.le_add_right n _)) tn
  have tl := Real.tendsto_log_atTop.comp tn
  have tr := Real.tendsto_log_atTop.comp tl
  let d : ℝ := 1/3+(1:ℝ)/12
  have hd : 0 < d := by unfold d; norm_num
  filter_upwards [eventually_ge_atTop (4 : ℕ), tl.eventually_ge_atTop 1,
    tl.eventually_ge_atTop (2*c), tr.eventually_ge_atTop (10^30),
    tx.eventually ((tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/6)).eventually_ge_atTop 2),
    tn.eventually (scale_log_bound 4 (8:ℕ) d hd),
    tn.eventually (scale_log_bound 1 (10:ℕ) d hd),
    tx.eventually (scale_log_bound 100 (B * ↑(2:ℕ)) d hd),
    tx.eventually (scale_log_bound 100 (B * ↑(3:ℕ)) 1 one_pos),
    tl.eventually (scale_log_bound 1 (100:ℕ) 1 one_pos)]
    with n hn hL hLc hR hbig h8 h10 h2 h3 h100
  let H := 2 * Nat.sqrt n
  let X := n + H
  let L := Real.log (n:ℝ)
  let D := Real.log (X:ℝ)
  let Q := ⌊D ^ B⌋₊
  obtain ⟨hp,hX,hs,hw⟩ := scale_window (n := n) (H := H) (X := X) hn rfl rfl hbig
  have hxn : (n:ℝ) ≤ X := Nat.cast_le.mpr (Nat.le_add_right n H)
  have hD : L ≤ D := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hxn
  have hD1 : 1 ≤ D := le_trans hL hD
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hQ : (Q:ℝ) ≤ D ^ B := Nat.floor_le (Real.rpow_nonneg hD0 B)
  have hnd : (n:ℝ) ^ d ≤ H :=
    (Real.rpow_le_rpow (Nat.cast_nonneg n) hxn hd.le).trans hw
  refine ⟨hp,hX,?_,hw,?_,?_,?_,?_,hR,?_,?_⟩
  · have hh : 4 * L^8 ≤ (H:ℝ) := by
      refine le_trans ?_ hnd
      simpa only [Real.rpow_natCast] using h8
    apply (le_div_iff₀ (pow_pos hL0 8)).mpr
    nlinarith only [hs,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) H)]
  · apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow hD1 hB.le
  · change 100*(Q:ℝ)^2 ≤ (H:ℝ)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2)
      (by norm_num : (0:ℝ) ≤ 100)).trans (le_trans ?_ hw)
    rw [← Real.rpow_mul_natCast hD0]
    exact h2
  · change 100*(Q:ℝ)^3 ≤ (X:ℝ)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 3)
      (by norm_num : (0:ℝ) ≤ 100)).trans ?_
    rw [← Real.rpow_mul_natCast hD0]
    simpa only [Real.rpow_one] using h3
  · simpa only [one_mul, Real.rpow_natCast, Real.rpow_one, Function.comp_apply] using h100
  · refine le_trans ?_ hnd
    simpa only [one_mul, Real.rpow_natCast] using h10
  · exact scale_tail hc (Nat.cast_nonneg n) (by exact_mod_cast hX) hL hD hLc

end DTwo
end

section
namespace DTwo

theorem finish {n J : ℕ} (hn : 1 < n) (hJ : J = 2 * Nat.sqrt n)
    (D : ℕ → ℝ) (w : ℕ → ℂ) (E A : ℝ)
    (he : ∀ m, n ≤ m → m ≤ n+J → |D m| ≤ ‖w m‖ + E)
    (hs : (∑ m ∈ Finset.Icc n (n+J), ‖w m‖^2) ≤ A)
    (hc : 2*A + J*E^2 ≤ (J:ℝ)/2*n^2/Real.log n) :
    (∑ j ∈ Finset.range (Nat.sqrt n),
      (max (0:ℝ) (-D (n+2*j)/(↑(n+2*j : ℕ):ℝ)))^2) ≤ (Nat.sqrt n:ℝ)/Real.log n := by
  let f := fun j : ℕ => n + 2*j
  let b := fun j : ℕ => max (0:ℝ) (-D (f j) / (f j : ℝ))
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmem : ∀ j ∈ Finset.range (Nat.sqrt n), f j ∈ Finset.Icc n (n+J) := by
    intro j hj
    simp only [Finset.mem_range, Finset.mem_Icc, f] at hj ⊢
    omega
  have hw : (∑ j ∈ Finset.range (Nat.sqrt n), ‖w (f j)‖^2) ≤ A := by
    apply le_trans _ hs
    refine Finset.sum_le_sum_of_injOn f ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    · intro i _ j _ hij
      dsimp [f] at hij
      omega
    · intro m hm
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
      exact hmem j hj
  have hb (j : ℕ) (hj : j ∈ Finset.range (Nat.sqrt n)) :
      b j ^ 2 * (n:ℝ)^2 ≤ 2 * ‖w (f j)‖^2 + 2 * E^2 := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp (hmem j hj)
    have hk : (n:ℝ) ≤ f j := by exact_mod_cast hl
    have hd := he (f j) hl hr
    have h0 : 0 ≤ b j := le_max_left _ _
    have h1 : b j ≤ |D (f j)| / (n:ℝ) := by
      apply max_le (div_nonneg (abs_nonneg _) hn0.le)
      exact (div_le_div_of_nonneg_right (neg_le_abs _) (hn0.le.trans hk)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hn0 hk)
    have h2 := ((le_div_iff₀ hn0).mp h1).trans hd
    rw [← mul_pow]
    apply (pow_le_pow_left₀ (mul_nonneg h0 hn0.le) h2 2).trans
    nlinarith only [sq_nonneg (‖w (f j)‖ - E)]
  apply le_of_mul_le_mul_right _ (pow_pos hn0 2)
  change (∑ j ∈ Finset.range (Nat.sqrt n), b j ^ 2) * (n:ℝ)^2 ≤ _
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  subst J
  push_cast at hc
  calc
    _ ≤ 2*A + (Nat.sqrt n:ℝ) * (2 * E^2) := by linarith only [hw]
    _ = 2*A + (2:ℝ) * (Nat.sqrt n:ℝ) * E^2 := by ring
    _ ≤ 2 * (Nat.sqrt n:ℝ) / 2 * (n:ℝ)^2 / Real.log n := hc
    _ = _ := by ring

end DTwo
end

section
namespace DTwo
open Filter Finset MeasureTheory Real
noncomputable section

def D (m : ℕ) : ℝ := by
  classical
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  exact cutArc m

def MovingRule : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, n ≤ X → X ≤ 2*n → (X:ℝ)-n ≤ n/(log n)^8 →
    ∀ (R τ C : ℝ), 0 < τ → C = 24000*n*log (log n)/(log n)^2 →
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ioc (0:ℝ) (1/4) ∧ lowFree S R τ ∧
      (∀ t ∈ S, ‖Z X t‖ ≤ C) ∧ modelRule X ∧
      (∫ t in (0:ℝ)..1, ‖Z X t‖^2) ≤ 48*n*log n ∧
      (∀ m : ℕ, n ≤ m → m ≤ X → |D m| ≤ ‖four S (Z X) m‖ +
        (100000000000*n*(log (log n))^2/log n + 4*R^6*τ*C^2))

theorem main (hmove : MovingRule) (hsr : ShortRule) (hg : geomRule)
    (hsq : ∀ q : ℕ, 1 ≤ q → q ≤ 2*q.totient^2)
    (hT : ∀ X Q, MeasurableSet (dark X Q))
    (ha : ∀ B : ℝ, 0 < B → ∀ᶠ X : ℕ in atTop, wideApprox X ⌊log X ^ B⌋₊ B)
    (hi : ∃ (B c : ℝ) (N : ℕ), 0 < B ∧ 0 < c ∧ ∀ X H : ℕ, N ≤ X → 4 ≤ X →
      (X:ℝ)^(1/3+(1:ℝ)/12) ≤ H → H ≤ X →
      windowInput (dark X ⌊log X ^ B⌋₊) (primeSum X) H (c * X * log (X:ℝ) ^ (-(5:ℝ)))) :
    ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n →
    (∑ j ∈ range (Nat.sqrt n), (max (0:ℝ) (-D (n+2*j)/(↑(n+2*j : ℕ):ℝ)))^2)
      ≤ (Nat.sqrt n:ℝ)/log n := by
  obtain ⟨B,c,N,hB,hc,hi'⟩ := hi
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((ha B hB).and prDiff_bound)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (hmove.and (scale_conditions B c hB hc))
  refine ⟨n₀+N+k+40003,by omega,?_⟩
  intro n hn _
  let H := 2 * Nat.sqrt n
  let X := n + H
  let L := log (n:ℝ)
  let R := log L
  let Q := ⌊log X ^ B⌋₊
  let τ := R^3*L^2/n
  let C := 24000*n*R/L^2
  have hn' : 1 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnX : n ≤ X := Nat.le_add_right _ _
  have hx : (0:ℝ) < X := hn0.trans_le (Nat.cast_le.mpr hnX)
  obtain ⟨hmv,hsc⟩ := h₀ n (by omega)
  obtain ⟨hH,hX,hd,hw,hQ,hsep,hsep',hL,hR,hh,hlast⟩ := hsc
  change 10^30 ≤ R at hR
  have hr : 1 ≤ R := by linarith only [hR]
  have hl : 1 ≤ L := hr.trans ((le_self_pow₀ hr (by decide : 100 ≠ 0)).trans hL)
  have hp : 0 < L := zero_lt_one.trans_le hl
  have hr0 : 0 < R := zero_lt_one.trans_le hr
  have ht : 0 < τ := by unfold τ; positivity
  have hd' : (X:ℝ)-n ≤ n/L^8 := by simpa only [X,Nat.cast_add,add_sub_cancel_left] using hd
  obtain ⟨S,hS,hS',hf,hcap,hmod,hglobal,he⟩ := hmv X hnX hX hd' R τ C ht rfl
  have hxlog : 1 ≤ log X := hl.trans (log_le_log hn0 (Nat.cast_le.mpr hnX))
  have hxlog' : 0 < log X := zero_lt_one.trans_le hxlog
  have hQ' : (Q:ℝ) ≤ log X ^ B := Nat.floor_le (by positivity)
  obtain ⟨hap,hpow⟩ := hk X (by omega)
  have hPP : windowInput (dark X Q) (primeSum X) H (n/L^3) := by
    intro u
    exact (hi' X H (by omega) (by omega) hw (Nat.le_add_left _ _) u).trans hlast
  have hwin := local_energy hx hxlog hQ hQ' hH hsep hsep' hR ht hS hS' hf hcap
    hmod hpow hsq hg (hT X Q) hap hPP
  have hz : Continuous (Z X) := by unfold Z wave; fun_prop
  have hs := window_parseval hsr hS hS' hz (Z_period X) n H hH
    (M:=3*(n/L^3) + 300*X/(2*(H:ℝ)) + 50000000/τ + 8*C^2*τ/R^6) (by positivity)
    (A:=48*n*L) (by positivity) hglobal hwin
  have hcost := costs hn0 hL hR hh hx.le (by exact_mod_cast hX)
  exact finish hn' (J:=H) rfl D (four S (Z X)) _ _ he hs hcost
end
end DTwo
end

namespace DTwo
open MeasureTheory Real Filter Finset MovingArc TypeTwoDiagonal

/-- Keep the dependence of the wheel sum on the distance to its nearest pole. -/
private theorem wheel_bound {X : ℕ} (h : MovingArc.Size X) : modelRule X := by
  intro t ht
  let a := round (30*t)
  have hr : |30*t-(a:ℝ)| ≤ 1/2 := abs_sub_round _
  have h1 : 0 ≤ (a:ℤ) := by
    have ha : (-1:ℝ) < a := by linarith only [(abs_le.mp hr).2,ht.1]
    have : (-1:ℤ) < a := by exact_mod_cast ha
    omega
  have h2 : a ≤ 30 := by
    have ha : (a:ℝ) < 31 := by linarith only [(abs_le.mp hr).1,ht.2]
    have : a < (31:ℤ) := by exact_mod_cast ha
    omega
  refine ⟨a.toNat,mem_range.mpr (by omega),?_⟩
  have he : (a.toNat:ℝ) = (a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h1
  rw [he,abs_of_nonneg (norm_nonneg _)]
  have hper (k : ℕ) : AtgWheel.model (30+k) = AtgWheel.model k := by
    simp only [AtgWheel.model,Nat.add_comm 30,Nat.coprime_add_self_left]
  have hh := MovingArc.periodic 3 (X-3) 30 (by have := h.big; omega)
    AtgWheel.model RestoreArc.model_abs hper t
  norm_num only [Nat.cast_ofNat] at hh
  unfold DTwo.wave
  simp_rw [RestoreArc.phase_eq]
  exact hh

/-- Freeze the moving coefficient at the right endpoint and delete the arcs
of scaled radius τ at denominators up to R^6. -/
private theorem moving : MovingRule := by
  unfold MovingRule
  filter_upwards [eventually_good] with n h
  intro X ha hb hd R τ C ht he
  subst C
  let U := openSet n X
  let K := ⌊R^6⌋₊
  let V := region K τ
  let S := U ∩ V
  have hu : MeasurableSet U := region_meas _ _
  have hs : MeasurableSet S := hu.inter (region_meas _ _)
  have sub : S ⊆ U := Set.inter_subset_left
  refine ⟨S,hs,fun _ hw => hw.1.1,?_,fun _ hw => cap_at h ha hb hw.1,
    wheel_bound (h.sizes X ha),?_,?_⟩
  · intro t hw q a hq hqr hle
    exact lt_of_not_ge fun hm => hw.2.2 (mem_arcs.mpr
      ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor hqr⟩,a,mem_range.mpr (by omega),hm⟩)
  · rw [intervalIntegral.integral_of_le zero_le_one]
    exact Z_int h ha hb
  · intro m hnm hmx
    have hsub : U \ S ⊆ region 0 0 \ region K τ := by
      rintro t ⟨hu',hw⟩
      refine ⟨⟨hu'.1,?_⟩,fun hv => hw ⟨hu',hv⟩⟩
      intro hbad
      obtain ⟨q,hq,_⟩ := mem_arcs.mp hbad
      obtain ⟨hq1,hq0⟩ := mem_Icc.mp hq
      omega
    have area : unitMeasure.real (U \ S) ≤ 4*R^6*τ := by
      refine (measureReal_mono hsub).trans
        ((lost_area (Nat.zero_le K) (u:=0) le_rfl ht.le).trans ?_)
      simp only [Nat.cast_zero,mul_zero,zero_mul,zero_add,sub_zero]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ R^6)) (by norm_num))
        ht.le
    have loss := (coef_const (f:=P X) (hu.diff hs) (sq_nonneg (cap n))
      (fun t hw => P_le h ha hb hw.1) m).trans
        (mul_le_mul_of_nonneg_right area (sq_nonneg _))
    have hf : ‖val n X m - four S (DTwo.Z X) m‖ ≤ 4*R^6*τ*(cap n)^2 := by
      change ‖coefficient U (P X) m - coefficient S (P X) m‖ ≤ _
      rw [coef_split hs hu sub (contP X) (contP X) m]
      have hz : coefficient S (fun _ => 0) m = 0 := by simp [coefficient]
      simp only [sub_self,hz,add_zero]
      exact loss
    have hm : (X:ℝ)-m ≤ n/RestoreArc.L n^8 :=
      (sub_le_sub_left (Nat.cast_le.mpr hnm : (n:ℝ) ≤ m) _).trans hd
    have hr := coef_round h hnm hmx hb hm
    have hd' : D m = (trueVal m).re := cut_re (h.sizes m hnm).toReady
    rw [hd']
    refine (Complex.abs_re_le_norm _).trans ?_
    have htri := norm_add_le (trueVal m-val n X m) (val n X m-four S (DTwo.Z X) m)
    rw [sub_add_sub_cancel] at htri
    have hbnd := htri.trans (add_le_add hr hf)
    have hf' := norm_add_le (trueVal m - four S (DTwo.Z X) m) (four S (DTwo.Z X) m)
    rw [sub_add_cancel,add_comm] at hf'
    exact hf'.trans (add_le_add le_rfl hbnd)
end DTwo

theorem Conjectures.Goldbach.AtgShortLossLogSaving : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  let L (m : ℕ) := max (0:ℝ) (-(cutArc m)/(m:ℝ))
  let H (n : ℕ) := Nat.sqrt n
  exact Ev fun n => (∑ j ∈ Finset.range (H n), (L (n+2*j))^2) ≤ (H n:ℝ) / l n) := by
  exact DTwo.main DTwo.moving
    (@KcOmegaVeryShortAsymptotic.ShortParseval.short_interval_parseval)
    (fun X _ hp hh => KcOmegaVeryShortAsymptotic.ShortParseval.norm_sum_Ioc_ee_le 0 X hp hh)
    (fun _ hq => Conjectures.Goldbach.GmUnsmoothPsiApAux.two_mul_totient_sq_ge hq)
    (fun X Q => KcOmegaVeryShortAsymptotic.MinorArcs.measurableSet_minorArcs X Q Q)
    (fun B hB => PerelliPintzMajor.grh_approx B (2*B) hB)
    (PerelliPintzFinal.local_input LFunction_eq_zero_re 5 (1/12) (by norm_num) (by norm_num))
