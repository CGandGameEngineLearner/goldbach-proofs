import Conjectures.TriangleLogSaving.Gp01.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ConeM

open scoped Topology

theorem dTop (a : ℝ) (ha : 0 < a) : Tendsto (D a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem dsmall (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop, D a x ≤ c * Real.sqrt x := by
  have h := (isLittleO_log_rpow_rpow_atTop a (show (0:ℝ) < 1/2 by norm_num)).def hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with x hx hx1
  have hl := Real.log_nonneg (show (1:ℝ) ≤ x by exact_mod_cast hx1)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow] at hx
  exact hx

theorem slab_iff (c d : ℝ) (x p : ℕ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    p ∈ slab c d x ↔ c*x < (p:ℝ)^2 ∧ (p:ℝ)^2 ≤ d*x := by
  rw [slab, mem_Ioc, cut, cut, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity),
    Real.sqrt_lt (by positivity) (by positivity), Real.le_sqrt (by positivity) (by positivity)]

private lemma ddouble (a δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, D a (2*x) ≤ (1+δ)*D a x := by
  have hl : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun x : ℕ => ((Real.log 2 / Real.log x + 1) ^ a : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℕ => Real.log 2 / Real.log x + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop hl (a := Real.log 2)).add_const 1
    simpa using h1.rpow_const (p := a) (Or.inl one_ne_zero)
  filter_upwards [h.eventually (gt_mem_nhds (show (1:ℝ) < 1+δ by linarith)),
    eventually_gt_atTop 1] with x hx hx1
  have hx0 : (1:ℝ) < x := by exact_mod_cast hx1
  have hlx := Real.log_pos hx0
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have he : (Real.log 2 / Real.log x + 1) * Real.log x = Real.log ((↑(2*x:ℕ)):ℝ) := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), add_mul, div_mul_cancel₀ _ hlx.ne', one_mul]
  unfold D
  rw [← he, Real.mul_rpow (by positivity) hlx.le]
  exact mul_le_mul_of_nonneg_right (le_of_lt hx) (by positivity)

private lemma dmono (a : ℝ) (x n : ℕ) (ha : 0 < a) (hx : 1 ≤ x) (hn : x ≤ n) :
    D a x ≤ D a n := by
  have h : (1:ℝ) ≤ x := by exact_mod_cast hx
  exact Real.rpow_le_rpow (Real.log_nonneg h)
    (Real.log_le_log (by positivity) (by exact_mod_cast hn)) ha.le

private lemma winLower (a δ : ℝ) (x p n : ℕ) (ha : 0 < a) (hd : 0 < δ) (hs : δ < 1/8)
    (hx : 1024 ≤ x) (hD : 8/δ ≤ D a x) (hu : D a (2*x) ≤ (1+δ/2)*D a x)
    (hp : p ∈ slab (1/2) (1-δ) x)
    (h : 2*p^2 < n) (hl : n ≤ 2*p*(p+len a (1-δ) x p)) :
    x ≤ n ∧ n < 2*x ∧ (1 - 1/D a n) * (n:ℝ) < 2 * (p:ℝ)^2 := by
  have hx' : (1024:ℝ) ≤ x := by exact_mod_cast hx
  have hd8 := (div_le_iff₀ hd).mp hD
  have hdx : 0 < D a x := lt_of_lt_of_le (by positivity) hD
  obtain ⟨hp1,hp2⟩ := (slab_iff _ _ _ _ (by norm_num) (by linarith)).mp hp
  have h1 : 2*(p:ℝ)^2 < n := by exact_mod_cast h
  have h2 : (n:ℝ) ≤ 2*p*((p:ℝ)+len a (1-δ) x p) := by exact_mod_cast hl
  have h3 : (len a (1-δ) x p:ℝ) * D a x ≤ p*(1-δ) := by
    rw [← le_div_iff₀ hdx]
    have : 0 < 1-δ := by linarith
    unfold len wid
    exact Nat.floor_le (by positivity)
  have h4 : (len a (1-δ) x p:ℝ) ≤ p*δ := by
    apply le_of_mul_le_mul_right _ hdx
    nlinarith [mul_le_mul_of_nonneg_left hd8 (Nat.cast_nonneg (α := ℝ) p)]
  have hnx : x ≤ n := by exact_mod_cast show (x:ℝ) ≤ n by linarith
  have hnx' : n < 2*x := by
    have h5 : (n:ℝ) ≤ 2 * (1+δ) * ((1-δ)*x) := calc
      _ ≤ 2*(p:ℝ)*((p:ℝ)+p*δ) := h2.trans (by gcongr)
      _ = 2*(1+δ)*(p:ℝ)^2 := by ring
      _ ≤ _ := by gcongr
    exact_mod_cast show (n:ℝ) < 2*x by nlinarith [show 0 < δ^2*x by positivity]
  have hd1 := dmono a x n ha (by omega) hnx
  have hd2 := (dmono a n (2*x) ha (by omega) hnx'.le).trans hu
  have hdn : 0 < D a n := hdx.trans_le hd1
  refine ⟨hnx,hnx',?_⟩
  have h6 : (len a (1-δ) x p:ℝ) * D a n ≤ p := calc
    _ ≤ (len a (1-δ) x p:ℝ) * ((1+δ/2)*D a x) := by gcongr
    _ = (1+δ/2) * ((len a (1-δ) x p:ℝ) * D a x) := by ring
    _ ≤ (1+δ/2) * (p*(1-δ)) := by gcongr
    _ ≤ p := by nlinarith [show 0 ≤ δ^2*p by positivity]
  have h7 : ((n:ℝ)-2*(p:ℝ)^2) * D a n < n := calc
    _ ≤ (2*(p:ℝ)*len a (1-δ) x p) * D a n := by gcongr; linarith
    _ ≤ 2*(p:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) p)]
    _ < _ := h1
  rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
  linarith [(lt_div_iff₀ hdn).mpr h7]

theorem window (a δ : ℝ) (ha : 0 < a) (hd : 0 < δ) (hs : δ < 1/8) :
    ∀ᶠ x : ℕ in atTop, 1024 ≤ x ∧
    (∀ p ∈ slab (1/2) (1-δ) x, 3 ≤ p ∧ len a (1-δ) x p ≤ p ∧
      ∀ n : ℕ, 2*p^2 < n → n ≤ 2*p*(p+len a (1-δ) x p) →
        x ≤ n ∧ n < 2*x ∧ (1 - 1/D a n) * (n:ℝ) < 2 * (p:ℝ)^2) ∧
    (∀ p n : ℕ, x ≤ n → n < 2*x → 2*p^2 < n →
      (1 - 1/D a n) * (n:ℝ) < 2 * (p:ℝ)^2 →
      p ∈ slab (1/2-δ) 1 x ∧ n < 4*p^2 ∧ n ≤ 2*p*(p+len a (1+δ) x p)) := by
  filter_upwards [ddouble a (δ/2) (by positivity), (dTop a ha).eventually
    (eventually_ge_atTop (8/δ)), dsmall a (δ/16) (by positivity),
    eventually_ge_atTop 1024] with x hu hD hS hx
  have hx' : (1024:ℝ) ≤ x := by exact_mod_cast hx
  have hd8 := (div_le_iff₀ hd).mp hD
  have hdx : 0 < D a x := lt_of_lt_of_le (by positivity) hD
  refine ⟨hx,?_,?_⟩
  · intro p hp
    have hl := ((slab_iff _ _ _ _ (by norm_num) (by linarith)).mp hp).1
    have hl' : (3:ℝ) ≤ p := by nlinarith
    refine ⟨by exact_mod_cast hl', ?_, fun n => winLower a δ x p n ha hd hs hx hD hu hp⟩
    have hr : 0 < 1-δ := by linarith
    have hh : 1 ≤ D a x := by nlinarith
    unfold len wid
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ hdx]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  intro p n hn h2 _hp ht
  have h1 : (x:ℝ) ≤ n := by exact_mod_cast hn
  have h2' : (n:ℝ) < 2*x := by exact_mod_cast h2
  have hp : 2*(p:ℝ)^2 < n := by exact_mod_cast _hp
  have hdn := dmono a x n ha (by omega) hn
  have h0 := hdx.trans_le hdn
  rw [sub_mul, one_mul, one_div, inv_mul_eq_div] at ht
  have hb : (n:ℝ) / D a n ≤ δ/8 * n := by
    rw [div_le_iff₀ h0]
    have hdn8 := hd8.trans (mul_le_mul_of_nonneg_right hdn hd.le)
    linarith only [mul_le_mul_of_nonneg_left hdn8 (Nat.cast_nonneg (α := ℝ) n)]
  have h4 : (n:ℝ) < 4*(p:ℝ)^2 := by nlinarith
  have h5 : (1/2-δ)*x < (p:ℝ)^2 := by
    linarith only [ht,hb,mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-δ/8 by linarith),
      show 0 < δ*x by positivity]
  refine ⟨(slab_iff _ _ _ _ (by linarith) (by norm_num)).mpr ⟨h5, by linarith⟩,
    by exact_mod_cast h4, ?_⟩
  have h6 : Real.sqrt x ≤ 2*p := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by linarith⟩
  have h7 : D a x ≤ δ/2 * p := by
    linarith only [hS, mul_le_mul_of_nonneg_left h6 hd.le, show 0 ≤ δ*p by positivity]
  have h8 : (p:ℝ)*(1+δ/2) ≤ len a (1+δ) x p * D a x := by
    have h := Nat.lt_floor_add_one (wid a (1+δ) x p)
    unfold wid at h
    unfold len wid
    linarith only [(div_lt_iff₀ hdx).mp h,h7]
  have h9 : (n:ℝ) ≤ 2*(p:ℝ)^2*(1+δ/2) := by
    linarith only [mul_lt_mul_of_pos_left h4 hd,ht,hb,show 0 ≤ δ*(p:ℝ)^2 by positivity]
  have hm : ((n:ℝ)-2*(p:ℝ)^2) * D a x < n := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdn (by linarith)) ?_
    exact (lt_div_iff₀ h0).mp (by linarith only [ht])
  have hz : (n:ℝ) - 2*(p:ℝ)^2 ≤ 2*p*len a (1+δ) x p := by
    apply le_of_mul_le_mul_right _ hdx
    linarith only [hm,h9,mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) p)]
  exact_mod_cast show (n:ℝ) ≤ 2*p*((p:ℝ)+len a (1+δ) x p) by linarith only [hz]

end ConeM
