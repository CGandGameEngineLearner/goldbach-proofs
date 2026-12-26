import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Core
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.FiniteMoments
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Limit

noncomputable section
open scoped Classical
open Finset
namespace BH01

private def gfPhi (y : ℝ) := 1 / Real.log (2+y)

private theorem gf_log (y : ℝ) (hy : 0 ≤ y) :
    1/2 ≤ Real.log (2+y) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at h
  have h2 : 1/2 ≤ Real.log 2 := by linarith only [h]
  exact h2.trans (Real.log_le_log (by norm_num) (by linarith only [hy]))

private theorem gf_step (y : ℝ) (hy : 0 < y) :
    0 ≤ gfPhi y - gfPhi (2*y) ∧
    y/(2+2*y) ≤ (gfPhi y-gfPhi (2*y))*(2*(Real.log (2+y))^2) := by
  have h1 : 0 < 2+y := by positivity
  have h2 : 0 < 2+2*y := by positivity
  have h3 : 0 < Real.log (2+y) := (by norm_num : (0:ℝ)<1/2).trans_le (gf_log y hy.le)
  have h4 : Real.log (2+y) ≤ Real.log (2+2*y) :=
    Real.log_le_log h1 (by linarith only [hy])
  have h5 : 0 < Real.log (2+2*y) := h3.trans_le h4
  have hd : 0 ≤ gfPhi y - gfPhi (2*y) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le h3 h4)
  have h6 : Real.log (2+2*y) ≤ 2*Real.log (2+y) := by
    have hh := Real.log_le_log h2 (show 2+2*y ≤ (2+y)^2 by nlinarith only [sq_nonneg y, hy])
    rw [Real.log_pow, Nat.cast_ofNat] at hh
    exact hh
  have hl := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at hl
  refine ⟨hd, ?_⟩
  calc
    y/(2+2*y) = 1-(2+y)/(2+2*y) := by field_simp; ring
    _ ≤ Real.log (2+2*y)-Real.log (2+y) := by linarith only [hl]
    _ = (gfPhi y-gfPhi (2*y))*(Real.log (2+y)*Real.log (2+2*y)) := by
      have hgen (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
          b-a = (1/a-1/b)*(a*b) := by field_simp
      exact hgen _ _ h3 h5
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hd
      exact (mul_le_mul_of_nonneg_left h6 h3.le).trans_eq (by ring)

private theorem gf_small_step (y : ℝ) (hy : 0 < y) (hy1 : y < 1) :
    y ≤ 32*(gfPhi y - gfPhi (2*y)) := by
  obtain ⟨hD, h⟩ := gf_step y hy
  have h0 := gf_log y hy.le
  have h1 : Real.log (2+y) ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 2+y), hy1]
  have h2 : 2*(Real.log (2+y))^2 ≤ 8 := by
    nlinarith only [h0, h1]
  have h3 : y/(2+2*y) ≤ (gfPhi y - gfPhi (2*y))*8 :=
    h.trans (mul_le_mul_of_nonneg_left h2 hD)
  calc
    y = y/(2+2*y)*(2+2*y) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ (gfPhi y - gfPhi (2*y))*8 * 4 :=
      mul_le_mul h3 (by linarith only [hy1]) (by positivity) (by positivity)
    _ = _ := by ring

private theorem gf_slope (B : Blocks) (I : Finset ℕ) {M : ℝ} (hM : 1 ≤ M)
    (hE : ∀ y : ℝ, 1 ≤ y → |E B I y| ≤ M*y^θ/Real.sqrt (Real.log (2+y))) :
    |slope B I| ≤ 3*M := by
  have hcov (j : ℕ) : cover B j 1 = 0 := by
    unfold cover
    apply sum_eq_zero
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2
    exact ite_eq_right (fun hd => hp'.ne_one (Nat.dvd_one.mp hd))
  have hm : cmean B I 1 = 1 := by simp [cmean, hcov]
  have he := hE 1 le_rfl
  rw [E, Nat.floor_one, Icc_self, sum_singleton, hm, mul_one, Real.one_rpow, mul_one] at he
  have h2 : (1:ℝ)/2 ≤ Real.sqrt (Real.log (2+1)) := by
    apply (Real.le_sqrt (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/2).trans
      (gf_log 1 zero_le_one))).mpr
    linarith only [gf_log 1 zero_le_one]
  have h3 : M/Real.sqrt (Real.log (2+1)) ≤ 2*M := by
    calc
      _ ≤ M/(1/2) := div_le_div_of_nonneg_left (zero_le_one.trans hM) (by norm_num) h2
      _ = _ := by ring
  obtain ⟨h4, h5⟩ := abs_le.mp (he.trans h3)
  exact abs_le.mpr ⟨by linarith only [hM, h5], by linarith only [hM, h4]⟩

private theorem gf_large (B : Blocks) (I : Finset ℕ) {M y : ℝ} (hy : 1 ≤ y)
    (hE : |E B I y| ≤ M*y^θ/Real.sqrt (Real.log (2+y))) :
    (E B I y/y^θ)^4 ≤ 2592*M^4*(gfPhi y - gfPhi (2*y)) := by
  have hy' : 0 < y := zero_lt_one.trans_le hy
  have hyθ : 0 < y^θ := Real.rpow_pos_of_pos hy' _
  have hl := (show (0:ℝ)<1/2 by norm_num).trans_le (gf_log y hy'.le)
  have he : |E B I y/y^θ| ≤ M/Real.sqrt (Real.log (2+y)) := by
    rw [abs_div, abs_of_pos hyθ, div_le_iff₀ hyθ, div_mul_eq_mul_div]
    exact hE
  obtain ⟨hD, h⟩ := gf_step y hy'
  have h4 : (1:ℝ)/4 ≤ y/(2+2*y) := by
    rw [le_div_iff₀ (by positivity : 0 < 2+2*y)]
    linarith only [hy]
  have h8 : 1 ≤ 2592*(gfPhi y - gfPhi (2*y))*(Real.log (2+y))^2 := by
    linarith only [h4.trans h]
  calc
    _ ≤ |E B I y/y^θ|^4 := by rw [← abs_pow]; exact le_abs_self _
    _ ≤ (M/Real.sqrt (Real.log (2+y)))^4 := pow_le_pow_left₀ (abs_nonneg _) he _
    _ = M^4/(Real.log (2+y))^2 := by
      rw [div_pow, show (Real.sqrt (Real.log (2+y)))^4 = (Real.log (2+y))^2 by
        rw [show (4:ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt hl.le]]
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < (Real.log (2+y))^2)]
      linarith only [mul_le_mul_of_nonneg_left h8 (show 0 ≤ M^4 by positivity)]

private theorem gf_point (B : Blocks) (I : Finset ℕ) {M : ℝ} (hM : 1 ≤ M)
    (hE : ∀ y : ℝ, 1 ≤ y → |E B I y| ≤ M*y^θ/Real.sqrt (Real.log (2+y)))
    (y : ℝ) (hy : 0 < y) :
    (E B I y/y^θ)^4 ≤ 2592*M^4*(gfPhi y - gfPhi (2*y)) := by
  rcases le_or_gt 1 y with h|h
  · exact gf_large B I h (hE y h)
  have hyθ := Real.rpow_pos_of_pos hy θ
  have he : |E B I y/y^θ| ≤ 3*M * y^(1-θ) := by
    rw [abs_div, abs_of_pos hyθ, E, Nat.floor_eq_zero.mpr h,
      Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1), sum_empty, zero_sub, abs_neg, abs_mul,
      abs_of_pos hy, Real.rpow_sub hy, Real.rpow_one, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (gf_slope B I hM hE) hy.le) hyθ.le
  have hp : (y^(1-θ))^4 ≤ y := by
    rw [← Real.rpow_mul_natCast hy.le]
    exact Real.rpow_le_self_of_le_one hy.le h.le (by norm_num [θ])
  calc
    _ ≤ |E B I y/y^θ|^4 := by rw [← abs_pow]; exact le_abs_self _
    _ ≤ (3*M * y^(1-θ))^4 := pow_le_pow_left₀ (abs_nonneg _) he _
    _ = (3*M)^4 * (y^(1-θ))^4 := mul_pow _ _ _
    _ ≤ (3*M)^4 * (32*(gfPhi y-gfPhi (2*y))) :=
      mul_le_mul_of_nonneg_left (hp.trans (gf_small_step y hy h)) (by positivity)
    _ = _ := by ring

private theorem gf_scale (e : ℝ → ℝ) (x d : ℝ) (hx : 0 < x) (hd : 0 < d) :
    (e (x/d)/x^θ)^4 = (e (x/d)/(x/d)^θ)^4 * d^(-4*θ) := by
  have hc : x^θ = (x/d)^θ * d^θ := by
    rw [Real.div_rpow hx.le hd.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hd _).ne']
  have h4 : d^(-4*θ) = ((d^θ)^4)⁻¹ := by
    rw [show -4*θ = -(θ*(↑(4:ℕ):ℝ)) by norm_num, Real.rpow_neg hd.le,
      Real.rpow_mul_natCast hd.le]
  calc
    _ = ((e (x/d)/(x/d)^θ)/d^θ)^4 := by rw [hc, div_mul_eq_div_div]
    _ = _ := by rw [div_pow, div_eq_mul_inv, h4]

private theorem gf_series (B : Blocks) (I : Finset ℕ) {M : ℝ} (hM : 1 ≤ M)
    (hE : ∀ y : ℝ, 1 ≤ y → |E B I y| ≤ M*y^θ/Real.sqrt (Real.log (2+y)))
    (d r : ℝ) (hd : 0 < d) (hr : 0 < r) (N : ℕ) :
    (∑ L ∈ range N, (E B I (2^L*r/d)/(2^L*r)^θ)^4) ≤ 5184*M^4*d^(-4*θ) := by
  let y := fun L : ℕ => (2:ℝ)^L*r/d
  have hy (L : ℕ) : 0 < y L := by unfold y; positivity
  have hy2 (L : ℕ) : y (L+1) = 2*y L := by unfold y; rw [pow_succ]; ring
  have hup : gfPhi (y 0) ≤ 2 := by
    unfold gfPhi
    exact (one_div_le_one_div_of_le (show (0:ℝ) < 1/2 by norm_num)
      (gf_log _ (hy 0).le)).trans (by norm_num)
  have hlo : 0 ≤ gfPhi (y N) :=
    div_nonneg zero_le_one ((show (0:ℝ) ≤ 1/2 by norm_num).trans (gf_log _ (hy N).le))
  let A := 2592*M^4*d^(-4*θ)
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ ∑ L ∈ range N, A*(gfPhi (y L) - gfPhi (y (L+1))) := by
      refine sum_le_sum fun L _ => ?_
      rw [gf_scale (E B I) _ _ (by positivity) hd, hy2]
      exact (mul_le_mul_of_nonneg_right (gf_point B I hM hE _ (hy L))
        (Real.rpow_nonneg hd.le (-4*θ))).trans_eq (by unfold A; ring)
    _ = A*(gfPhi (y 0) - gfPhi (y N)) := by
      rw [← mul_sum, sum_range_sub' (fun L => gfPhi (y L))]
    _ ≤ A*2 := mul_le_mul_of_nonneg_left (sub_le_self _ hlo |>.trans hup) ha
    _ = _ := by unfold A; ring

theorem grid_fourth {B : Blocks} (hk : Kernel B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : Finset ℕ, ∀ d : ℕ, 0 < d →
      ∀ r : ℝ, 1 ≤ r → r ≤ 2 → ∀ N : ℕ,
      (∑ L ∈ range N, (E B I ((2^L*r)/d)/(2^L*r)^θ)^4) ≤ C^(I.card+1)*(d:ℝ)^(-4*θ) := by
  obtain ⟨C, _, hC, _, hE, _⟩ := hk
  refine ⟨5184*C^4, one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC), ?_⟩
  intro I d hd r hr _ N
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh := gf_series B I (one_le_pow₀ hC) (hE I) d r hd' (zero_lt_one.trans_le hr) N
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd'.le _))
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

def gridF (B : Blocks) (s : Finset ℕ) (k : ℕ) (z : ℕ → ℕ) (x : ℝ) : ℝ :=
  ∑ I ∈ group B s k, av B s (fun z' => atom B z z' I x)

private theorem gr_zero (B : Blocks) (s : Finset ℕ) (k : ℕ) (z : ℕ → ℕ) :
    gridF B s k z 0 = 0 := by
  simp [gridF, atom, E, av_const]

private def grInc (f : ℝ → ℝ) (x y : ℝ) := |(f y - f x) / y^θ|

private def grRaw (p N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ L ∈ range (N+1), (grInc f 0 (2^L))^(2*p)

private def grIncr (p N j i : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ L ∈ Icc (j+1) N,
    (grInc f (gridPt L j i) (gridPt L (j+1) (2*i+1)))^(2*p)

private def grCost (p N k : ℕ) (f : ℝ → ℝ) : ℝ :=
  dy k * grRaw p N f + ∑ j ∈ range N, ∑ i ∈ range (2^j),
    dy k * dy j * grIncr p N j i f

private theorem gr_dy (k : ℕ) : 1 ≤ dy k := one_le_pow₀ (by norm_num)

private theorem gr_dy_pos (k : ℕ) : 0 < dy k := zero_lt_one.trans_le (gr_dy k)

private theorem gr_dy_sum (N : ℕ) : (∑ k ∈ range N, 1/dy k) ≤ 1 := by
  have h : (∑ k ∈ range N, 1/dy k) + 1/2^N = 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, dy, pow_succ]
      have e : (1:ℝ)/(2^N*2) = (1/2^N)/2 := div_mul_eq_div_div _ _ _
      rw [e]
      linarith only [ih]
  linarith only [h, show (0:ℝ) ≤ 1/2^N by positivity]

private theorem gr_shrink {u δ : ℝ} {d : ℕ} (hu : 1 ≤ u) (hδ : 3 ≤ δ*(d:ℝ)) :
    (u^(-δ))^d ≤ 1/u^3 := by
  have hu0 := zero_le_one.trans hu
  rw [← Real.rpow_mul_natCast hu0, one_div, ← Real.rpow_natCast, ← Real.rpow_neg hu0]
  apply Real.rpow_le_rpow_of_exponent_le hu
  push_cast
  linarith only [hδ]

private theorem gr_weighted {Y Q C δ : ℝ} {d : ℕ} {A : Finset ℕ} {v : ℕ → ℝ}
    (hY : 1 ≤ Y) (hQ : 1 ≤ Q) (hC : 1 ≤ C) (hδ : 3 ≤ δ*(d:ℝ))
    (h0 : ∀ l ∈ A, 0 ≤ v l)
    (h1 : ∀ l ∈ A, v l ≤ C * Y^(-δ) * Q^(-δ))
    (h2 : (∑ l ∈ A, (v l)^2) ≤ C*Y) :
    Y*Q*(∑ l ∈ A, (v l)^(d+2)) ≤ (C^(d+1)*(1/Y)) * (1/Q)^2 := by
  have hy := zero_lt_one.trans_le hY
  have hq := zero_lt_one.trans_le hQ
  have hc := zero_lt_one.trans_le hC
  have hpt (l : ℕ) (hl : l ∈ A) : v l ^ d ≤ C^d * (1/(Y*Q)^3) := by
    calc
      _ ≤ (C*Y^(-δ)*Q^(-δ))^d := pow_le_pow_left₀ (h0 l hl) (h1 l hl) d
      _ = C^d * ((Y*Q)^(-δ))^d := by rw [mul_assoc, mul_pow, Real.mul_rpow hy.le hq.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (gr_shrink (one_le_mul_of_one_le_of_one_le hY hQ) hδ) (by positivity)
  calc
    _ ≤ Y*Q * ((C^d * (1/(Y*Q)^3))*(∑ l ∈ A, (v l)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_sum]
      refine sum_le_sum fun l hl => ?_
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (hpt l hl) (sq_nonneg _)
    _ ≤ Y*Q * ((C^d * (1/(Y*Q)^3))*(C*Y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp; ring

private theorem gr_average (B : Blocks) (s : Finset ℕ) (A : Finset ℕ)
    (f : (ℕ → ℕ) → ℕ → ℝ) (v : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℝ)
    {U M : ℝ} (hu : 0 ≤ U)
    (h : ∀ l ∈ A, av B s (fun z => f z l) ≤
      av B s (fun z => av B s (fun z' => v z z' l)))
    (hv : ∀ z z', Valid B z → Valid B z' → U * (∑ l ∈ A, v z z' l) ≤ M) :
    av B s (fun z => U * ∑ l ∈ A, f z l) ≤ M := by
  rw [av_cmul, av_sum]
  have hsum : (∑ l ∈ A, av B s (fun z => f z l)) ≤
      ∑ l ∈ A, av B s (fun z => av B s (fun z' => v z z' l)) := sum_le_sum h
  refine (mul_le_mul_of_nonneg_left hsum hu).trans ?_
  have hm : av B s (fun z => av B s (fun z' => U*∑ l ∈ A, v z z' l)) ≤ M := by
    refine le_trans ?_ (av_const B s M).le
    refine av_mono (fun z hz => ?_)
    exact (av_mono (B := B) (s := s) (g := fun _ => M) (fun z' hz' => hv z z' hz hz')).trans
      (av_const B s M).le
  simp_rw [av_cmul, av_sum] at hm
  exact hm

private theorem gr_V_nonneg (B : Blocks) (s : Finset ℕ) (p k : ℕ) (z z' : ℕ → ℕ)
    (x x' : ℝ) : 0 ≤ V B s p k z z' x x' := by
  unfold V
  exact sum_nonneg fun _ _ => by positivity

private theorem gr_base_bound (B : Blocks) (s : Finset ℕ) (k N d : ℕ)
    {C δ : ℝ} (hC : 1 ≤ C) (hδ : 3 ≤ δ*(d:ℝ))
    (h1 : ∀ z z', Valid B z → Valid B z' →
      ∀ L : ℕ, V B s (d+2) k z z' 0 (2^L) ≤ C * (dy k)^(-δ))
    (h2 : ∀ z z', Valid B z → Valid B z' →
      (∑ L ∈ range (N+1), (V B s (d+2) k z z' 0 (2^L))^2) ≤ C*dy k) :
    av B s (fun z => dy k * grRaw (d+2) N (gridF B s k z)) ≤ C^(d+1)*(1/dy k) := by
  refine gr_average B s (range (N+1))
    (fun z L => (grInc (gridF B s k z) 0 (2^L))^(2*(d+2)))
    (fun z z' L => (V B s (d+2) k z z' 0 (2^L))^(d+2))
    (gr_dy_pos k).le (fun L _ => av_atom_moment B s (d+2) k 0 (2^L) (by omega))
    (fun z z' hz hz' => ?_)
  have h := gr_weighted (Q := 1) (gr_dy k) le_rfl hC hδ
    (v := fun L => V B s (d+2) k z z' 0 (2^L))
    (fun L _ => gr_V_nonneg _ _ _ _ _ _ _ _)
    (fun L _ => by simpa only [Real.one_rpow, mul_one] using h1 z z' hz hz' L)
    (h2 z z' hz hz')
  simpa only [mul_one, div_one, one_pow] using h

private theorem gr_edge_bound (B : Blocks) (s : Finset ℕ) (k N j i d : ℕ)
    {C δ : ℝ} (hC : 1 ≤ C) (hδ : 3 ≤ δ*(d:ℝ))
    (h1 : ∀ z z', Valid B z → Valid B z' → ∀ L ∈ Icc (j+1) N,
      V B s (d+2) k z z' (gridPt L j i) (gridPt L (j+1) (2*i+1)) ≤
        C * (dy k)^(-δ) * (dy j)^(-δ))
    (h2 : ∀ z z', Valid B z → Valid B z' →
      (∑ L ∈ Icc (j+1) N,
        (V B s (d+2) k z z' (gridPt L j i) (gridPt L (j+1) (2*i+1)))^2) ≤ C*dy k) :
    av B s (fun z => dy k*dy j * grIncr (d+2) N j i (gridF B s k z)) ≤
      C^(d+1)*(1/dy k)*(1/dy j)^2 := by
  refine gr_average B s (Icc (j+1) N)
    (fun z L => (grInc (gridF B s k z) (gridPt L j i) (gridPt L (j+1) (2*i+1)))^(2*(d+2)))
    (fun z z' L =>
      (V B s (d+2) k z z' (gridPt L j i) (gridPt L (j+1) (2*i+1)))^(d+2))
    (mul_nonneg (gr_dy_pos k).le (gr_dy_pos j).le)
    (fun L _ => av_atom_moment B s (d+2) k _ _ (by omega))
    (fun z z' hz hz' => ?_)
  exact gr_weighted (gr_dy k) (gr_dy j) hC hδ
    (v := fun L => V B s (d+2) k z z' (gridPt L j i) (gridPt L (j+1) (2*i+1)))
    (fun _ _ => gr_V_nonneg _ _ _ _ _ _ _ _) (h1 z z' hz hz') (h2 z z' hz hz')

private theorem gr_level {Y : ℝ} (hY : 0 ≤ Y) (j : ℕ) {f : ℕ → ℝ}
    (h : ∀ i < 2^j, f i ≤ Y*(1/dy j)^2) :
    (∑ i ∈ range (2^j), f i) ≤ Y*(1/dy j) := by
  have hd := gr_dy_pos j
  have hj : ((↑((2:ℕ)^j)):ℝ) ≤ dy j := by
    rw [Nat.cast_pow, Nat.cast_ofNat, dy, pow_succ]
    linarith only [show 0 ≤ (2:ℝ)^j by positivity]
  calc
    _ ≤ ∑ _i ∈ range (2^j), Y*(1/dy j)^2 :=
      sum_le_sum fun i hi => h i (mem_range.mp hi)
    _ ≤ dy j * (Y*(1/dy j)^2) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hj (by positivity)
    _ = _ := by field_simp

private theorem gr_sample {B : Blocks} (h : GridBudget B) :
    ∃ p : ℕ, 1 ≤ p ∧ ∃ R : ℝ, 1 ≤ R ∧
      ∀ (s : Finset ℕ) (N K : ℕ), ∃ z, Valid B z ∧
        (∑ k ∈ range K, grCost p N k (gridF B s k z)) ≤ R := by
  obtain ⟨δ, hδ, hbud⟩ := h
  obtain ⟨d, hd⟩ := exists_nat_gt (3/δ)
  have hd' : 3 ≤ δ*(d:ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hd |>.le
  obtain ⟨C, hC, hV⟩ := hbud (d+2) (by omega)
  have hc := zero_lt_one.trans_le hC
  have hC' : 1 ≤ C^(d+1) := one_le_pow₀ hC
  refine ⟨d+2, by omega, 2*C^(d+1), by linarith only [hC'], ?_⟩
  intro s N K
  apply lim_av_exists
  rw [av_sum]
  have hstep (k : ℕ) :
      av B s (fun z => grCost (d+2) N k (gridF B s k z)) ≤
        2*C^(d+1)*(1/dy k) := by
    let Y := C^(d+1)*(1/dy k)
    have hY : 0 ≤ Y := mul_nonneg (zero_le_one.trans hC')
      (one_div_nonneg.mpr (gr_dy_pos k).le)
    have h1 : av B s (fun z => dy k*grRaw (d+2) N (gridF B s k z)) ≤ Y :=
      gr_base_bound B s k N d hC hd'
        (fun z z' hz hz' => (hV s k z z' hz hz').1)
        (fun z z' hz hz' => (hV s k z z' hz hz').2.2.1 (N+1))
    have h2 (j i : ℕ) (hi : i < 2^j) :
        av B s (fun z => dy k*dy j*grIncr (d+2) N j i (gridF B s k z)) ≤ Y*(1/dy j)^2 :=
      gr_edge_bound B s k N j i d hC hd'
        (fun z z' hz hz' L hL =>
          (hV s k z z' hz hz').2.1 L j i (mem_Icc.mp hL).1 hi)
        (fun z z' hz hz' => (hV s k z z' hz hz').2.2.2 N j i hi)
    have ha : (∑ j ∈ range N, ∑ i ∈ range (2^j),
        av B s (fun z => dy k*dy j*grIncr (d+2) N j i (gridF B s k z))) ≤ Y := by
      calc
        _ ≤ ∑ j ∈ range N, Y*(1/dy j) :=
          sum_le_sum (fun j _ => gr_level hY j (h2 j))
        _ = Y*(∑ j ∈ range N, 1/dy j) := (mul_sum _ _ _).symm
        _ ≤ Y := mul_le_of_le_one_right hY (gr_dy_sum N)
    simp only [grCost, av_add, av_sum]
    exact (add_le_add h1 ha).trans_eq (by unfold Y; ring)
  refine (sum_le_sum (fun k (_ : k ∈ range K) => hstep k)).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (gr_dy_sum K)

private theorem gr_inc_nonneg (f : ℝ → ℝ) (x y : ℝ) : 0 ≤ grInc f x y :=
  abs_nonneg _

private theorem gr_raw_nonneg (p N : ℕ) (f : ℝ → ℝ) : 0 ≤ grRaw p N f :=
  sum_nonneg fun _ _ => pow_nonneg (gr_inc_nonneg _ _ _) _

private theorem gr_incr_nonneg (p N j i : ℕ) (f : ℝ → ℝ) : 0 ≤ grIncr p N j i f :=
  sum_nonneg fun _ _ => pow_nonneg (gr_inc_nonneg _ _ _) _

private theorem gr_line_nonneg (p N k j : ℕ) (f : ℝ → ℝ) :
    0 ≤ ∑ i ∈ range (2^j), dy k * dy j * grIncr p N j i f :=
  sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (gr_dy_pos _).le (gr_dy_pos _).le) (gr_incr_nonneg _ _ _ _ _)

private theorem gr_cost_nonneg (p N k : ℕ) (f : ℝ → ℝ) : 0 ≤ grCost p N k f := by
  exact add_nonneg (mul_nonneg (gr_dy_pos _).le (gr_raw_nonneg _ _ _))
    (sum_nonneg fun _ _ => gr_line_nonneg _ _ _ _ _)

private theorem gr_inc_pay (p k j : ℕ) {R r x y : ℝ} {f : ℝ → ℝ}
    (hp : 1 ≤ p) (hR : 1 ≤ R) (hr : 0 < r) (he : r^(2*p) = 1/2)
    (hy : 0 < y) (h : (2:ℝ)^k*2^j*(grInc f x y)^(2*p) ≤ R) :
    |f y - f x| ≤ R*r^k*r^j*y^θ := by
  have hn : 2*p ≠ 0 := by omega
  have hR' := zero_lt_one.trans_le hR
  have hpow (a : ℕ) : (r^a)^(2*p) = 1/(2:ℝ)^a := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, he, div_pow, one_pow]
  have hx : grInc f x y ≤ R*r^k*r^j := by
    apply le_of_pow_le_pow_left₀ hn (by positivity)
    have hm : (R*r^k*r^j)^(2*p) = R^(2*p)/((2:ℝ)^k*2^j) := by
      rw [mul_pow, mul_pow, hpow, hpow]
      ring
    rw [hm, le_div_iff₀ (by positivity : 0 < (2:ℝ)^k*2^j), mul_comm]
    exact h.trans (le_self_pow₀ hR hn)
  rw [grInc, abs_div, abs_of_pos (Real.rpow_pos_of_pos hy _)] at hx
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hy _)).mp hx

private theorem gr_origin {p N k : ℕ} {R r : ℝ} {f : ℝ → ℝ}
    (hp : 1 ≤ p) (hR : 1 ≤ R) (hr : 0 < r) (he : r^(2*p) = 1/2)
    (hf : f 0 = 0) (h : grCost p N k f ≤ R)
    {L : ℕ} (hL : L ≤ N) :
    |f (2^L)| ≤ R*r^(k+1)*((2:ℝ)^L)^θ := by
  have h0 : (grInc f 0 (2^L))^(2*p) ≤ grRaw p N f := by
    exact single_le_sum (f := fun L => (grInc f 0 (2^L))^(2*p))
      (fun _ _ => pow_nonneg (gr_inc_nonneg _ _ _) _)
      (mem_range.mpr (Nat.lt_succ_of_le hL))
  have h1 : dy k * (grInc f 0 (2^L))^(2*p) ≤ R :=
    (mul_le_mul_of_nonneg_left h0 (gr_dy_pos _).le).trans
      ((le_add_of_nonneg_right (sum_nonneg fun j _ => gr_line_nonneg p N k j f)).trans h)
  have ht := gr_inc_pay p (k+1) 0 hp hR hr he (f := f) (x := 0) (y := 2^L)
    (by positivity) (by rw [pow_zero, mul_one]; exact h1)
  simpa only [hf, sub_zero, pow_zero, mul_one] using ht

private theorem gr_pt_pos (L j i : ℕ) : 0 < gridPt L j i := by unfold gridPt; positivity

private theorem gr_edge {p N k : ℕ} {R r : ℝ} {f : ℝ → ℝ}
    (hp : 1 ≤ p) (hR : 1 ≤ R) (hr : 0 < r) (he : r^(2*p) = 1/2)
    (h : grCost p N k f ≤ R) {L j i : ℕ} (hL : L ≤ N) (hj : j < L) (hi : i < 2^j) :
    |f (gridPt L (j+1) (2*i+1)) - f (gridPt L j i)| ≤
      R*r^(k+1)*r^(j+1)*(gridPt L (j+1) (2*i+1))^θ := by
  have h0 : (grInc f (gridPt L j i) (gridPt L (j+1) (2*i+1)))^(2*p) ≤
      grIncr p N j i f := by
    exact single_le_sum
      (f := fun L => (grInc f (gridPt L j i) (gridPt L (j+1) (2*i+1)))^(2*p))
      (fun _ _ => pow_nonneg (gr_inc_nonneg _ _ _) _) (mem_Icc.mpr ⟨hj, hL⟩)
  have h1 : dy k * dy j * grIncr p N j i f ≤
      ∑ i ∈ range (2^j), dy k * dy j * grIncr p N j i f :=
    single_le_sum (f := fun i => dy k * dy j * grIncr p N j i f)
      (fun _ _ => mul_nonneg (mul_nonneg (gr_dy_pos _).le (gr_dy_pos _).le)
        (gr_incr_nonneg _ _ _ _ _)) (mem_range.mpr hi)
  have h2 : (∑ i ∈ range (2^j), dy k * dy j * grIncr p N j i f) ≤
      ∑ j ∈ range N, ∑ i ∈ range (2^j), dy k * dy j * grIncr p N j i f :=
    single_le_sum (f := fun j => ∑ i ∈ range (2^j), dy k * dy j * grIncr p N j i f)
      (fun _ _ => gr_line_nonneg _ _ _ _ _) (mem_range.mpr (hj.trans_le hL))
  apply gr_inc_pay p (k+1) (j+1) hp hR hr he (gr_pt_pos _ _ _)
  exact (mul_le_mul_of_nonneg_left h0 (mul_nonneg (gr_dy_pos k).le (gr_dy_pos j).le)).trans
    (h1.trans (h2.trans ((le_add_of_nonneg_left
      (mul_nonneg (gr_dy_pos k).le (gr_raw_nonneg p N f))).trans h)))

private theorem gr_even (L j i : ℕ) :
    gridPt L (j+1) (2*i) = gridPt L j i := by
  unfold gridPt
  rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  congr 2
  field_simp

private theorem gr_ascending (L j i : ℕ) :
    gridPt L j i ≤ gridPt L (j+1) (2*i+1) := by
  rw [← gr_even]
  unfold gridPt
  gcongr
  omega

private theorem gr_path {p N k : ℕ} {R r : ℝ} {f : ℝ → ℝ}
    (hp : 1 ≤ p) (hR : 1 ≤ R) (hr : 0 < r) (he : r^(2*p) = 1/2)
    (hf : f 0 = 0) (h : grCost p N k f ≤ R) {L : ℕ} (hL : L ≤ N) :
    ∀ j : ℕ, j ≤ L → ∀ i < 2^j,
    |f (gridPt L j i)| ≤ R*r^(k+1)*(∑ a ∈ range (j+1), r^a)*(gridPt L j i)^θ := by
  have hR' := zero_lt_one.trans_le hR
  intro j
  induction j with
  | zero =>
    intro _ i hi
    have hi0 : i = 0 := by rw [pow_zero] at hi; omega
    simpa [hi0, gridPt] using gr_origin hp hR hr he hf h hL
  | succ j ih =>
    intro hj i hi
    rw [pow_succ] at hi
    let b := i/2
    have hb : b < 2^j := by unfold b; omega
    have hold := ih (by omega) b hb
    have hpar : i = 2*b ∨ i = 2*b+1 := by unfold b; omega
    rcases hpar with heven | hodd
    · rw [heven, gr_even, sum_range_succ]
      refine hold.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
        (Real.rpow_nonneg (gr_pt_pos _ _ _).le _)
    · rw [hodd, sum_range_succ]
      have hstep := gr_edge hp hR hr he h hL (show j < L by omega) hb
      have hθ := Real.rpow_le_rpow (gr_pt_pos L j b).le (gr_ascending L j b)
        (by norm_num [θ] : 0 ≤ θ)
      have hs : 0 ≤ R*r^(k+1)*(∑ a ∈ range (j+1), r^a) :=
        mul_nonneg (mul_nonneg hR'.le (pow_nonneg hr.le _)) (sum_nonneg fun _ _ => pow_nonneg hr.le _)
      calc
        _ ≤ |f (gridPt L (j+1) (2*b+1)) - f (gridPt L j b)| + |f (gridPt L j b)| :=
          by
            simpa only [sub_add_cancel] using
              abs_add_le (f (gridPt L (j+1) (2*b+1)) - f (gridPt L j b)) (f (gridPt L j b))
        _ ≤ _ := (add_le_add hstep (hold.trans (mul_le_mul_of_nonneg_left hθ hs))).trans_eq
          (by ring)

private theorem gr_geom (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    (∑ i ∈ range n, r^i) ≤ 1/(1-r) := by
  rw [le_div_iff₀ (sub_pos.mpr hr1)]
  linarith only [geom_sum_mul r n, pow_nonneg hr.le n]

private theorem gr_integer {p N k : ℕ} {R r : ℝ} {f : ℝ → ℝ}
    (hp : 1 ≤ p) (hR : 1 ≤ R) (hr : 0 < r) (hr1 : r < 1) (he : r^(2*p) = 1/2)
    (hf : f 0 = 0) (h : grCost p N k f ≤ R) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 2^N) :
    |f n| ≤ R*r^(k+1)*(1/(1-r))*(n:ℝ)^θ := by
  let L := Nat.log 2 n
  have hL : L ≤ N :=
    (Nat.log_mono_right (b := 2) hn').trans_eq (Nat.log_pow (by decide) _)
  have hlow : 2^L ≤ n := Nat.pow_log_le_self _ (by omega)
  have hupp : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hi : n - 2^L < 2^L := by rw [pow_succ] at hupp; omega
  have hpt : gridPt L L (n-2^L) = n := by
    rw [gridPt, Nat.cast_sub hlow, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring
  have hdst := gr_path hp hR hr he hf h hL L le_rfl _ hi
  rw [hpt] at hdst
  have hR' := zero_lt_one.trans_le hR
  exact hdst.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gr_geom r hr hr1 _) (by positivity))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem grid_choice {B : Blocks} (h : GridBudget B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (N K : ℕ), ∃ z, Valid B z ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 2^N → |∑ k ∈ range K, gridF B s k z n| ≤ C*(n:ℝ)^θ := by
  obtain ⟨p, hp, R, hR, hchoice⟩ := gr_sample h
  have hp' : 2*p ≠ 0 := by omega
  let r := (1/2:ℝ)^((↑(2*p:ℕ):ℝ)⁻¹)
  have hr : 0 < r := by unfold r; positivity
  have he : r^(2*p) = 1/2 := Real.rpow_inv_natCast_pow (by norm_num) hp'
  have hr1 : r < 1 := by
    unfold r
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  let T := 1/(1-r)
  have hT : 0 < T := div_pos zero_lt_one (sub_pos.mpr hr1)
  have hR' := zero_lt_one.trans_le hR
  refine ⟨R*T*T, by positivity, ?_⟩
  intro s N K
  obtain ⟨z, hz, hs⟩ := hchoice s N K
  refine ⟨z, hz, ?_⟩
  intro n hn hN
  have hc (k : ℕ) (hk : k ∈ range K) : grCost p N k (gridF B s k z) ≤ R := by
    apply le_trans _ hs
    exact single_le_sum (f := fun k => grCost p N k (gridF B s k z))
      (fun _ _ => gr_cost_nonneg _ _ _ _) hk
  have hsum : (∑ k ∈ range K, r^(k+1)) ≤ T := by
    apply le_trans _ (gr_geom r hr hr1 K)
    apply sum_le_sum
    intro k _
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr.le _) hr1.le
  calc
    _ ≤ ∑ k ∈ range K, |gridF B s k z n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range K, R*r^(k+1)*T*(n:ℝ)^θ :=
      sum_le_sum fun k hk => gr_integer hp hR hr hr1 he (gr_zero _ _ _ _) (hc k hk) hn hN
    _ = R*(∑ k ∈ range K, r^(k+1))*T*(n:ℝ)^θ := by
      rw [← sum_mul, ← sum_mul, ← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hR'.le) hT.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end BH01

end
