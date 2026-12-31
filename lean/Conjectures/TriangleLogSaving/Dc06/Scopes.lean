import Conjectures.TriangleLogSaving.Dc06.Grid
import Conjectures.TriangleLogSaving.Dc06.Corner

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
namespace Lanes
open Wdg Real
variable {K Z N D : ℕ} {X V d δ : ℝ}

private theorem insidePos (g : Site K Z N D X V d δ) {r : ℕ} {c : ℝ} (hr : r < K)
    (hl : 57/100 ≤ c) (hu : c ≤ 86/100) (hp : 0 < r) :
    V*(1-δ/2) ≤ 2^r*V*c ∧ 2^r*V*c ≤ 9/10*d := by
  have h1 : (2:ℝ)^1 ≤ 2^r := pow_le_pow_right₀ (by norm_num) hp
  have h2 : (2:ℝ)^r ≤ 2^(K-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [g.dy]
  have hv := g.vp
  constructor
  · apply le_trans (b := 2^1*V*(57/100))
    · nlinarith [g.pos]
    · gcongr
  · rw [mul_comm (9/10:ℝ)]
    have hc : 0 ≤ c := by linarith
    have h3 : c ≤ 9/10 := by linarith
    gcongr

private theorem posRange (g : Site K Z N D X V d δ) {j i : ℕ} (hj : j < K) (hi : i ≤ 2*K+1) :
    let U := pos K V δ j i
    if i = 0 ∨ i = 2*K+1 then d*(1+δ/10) ≤ U ∧ U ≤ 2*d
    else V*(1-δ/2) ≤ U ∧ U ≤ 9/10*d := by
  have hk := g.k
  have hv := g.vp
  have hd : 0 < d := by linarith [g.gap]
  have he : (2:ℝ)^K*V = 2*d := by
    rw [g.dy]
    nth_rw 1 [show K = K-1+1 by omega]
    rw [pow_succ]
    ring
  dsimp only [pos]
  by_cases hE : Even i
  · rw [ite_eq_left hE]
    rw [Nat.even_iff] at hE
    by_cases h0 : i = 0
    · subst i
      rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, show K-0/2 = K by omega, he,
        B, ite_eq_right (by omega), ite_eq_left rfl]
      constructor <;> nlinarith [g.tiny]
    rw [ite_eq_right (by omega), ite_eq_right h0, B]
    by_cases ht : K-i/2 = 0
    · rw [ite_eq_left ht, ht, pow_zero, one_mul]
      exact ⟨le_rfl,by nlinarith [g.gap,g.pos]⟩
    rw [ite_eq_right ht, ite_eq_right (by omega)]
    have hb := (lr hk hj (show K-i/2 ≤ K by omega)).2.2
    exact insidePos g (by omega) hb.1 (by linarith [hb.2]) (by omega)
  · rw [ite_eq_right hE]
    rw [Nat.even_iff] at hE
    by_cases ht : i = 2*K+1
    · subst i
      rw [ite_eq_left (Or.inr rfl), ite_eq_left rfl, show (2*K+1)/2 = K by omega,
        he, A, ite_eq_right (by omega), ite_eq_left rfl]
      constructor <;> nlinarith [g.tiny,g.pos]
    rw [ite_eq_right (by omega), ite_eq_right ht, A]
    by_cases h0 : i/2 = 0
    · rw [ite_eq_left h0, h0, pow_zero, one_mul]
      constructor <;> nlinarith [g.gap,g.pos]
    rw [ite_eq_right h0, ite_eq_right (by omega)]
    have hb := lr hk hj (show i/2 ≤ K by omega)
    exact insidePos g (by omega) (by linarith [hb.1]) hb.2.1 (by omega)

private theorem scopeNums (g : Site K Z N D X V d δ) (i : ℕ) :
    1000 ≤ V ∧ 100 ≤ d*δ ∧ 1 ≤ wide K i δ*(log Z)^3 ∧ wide K i δ ≤ 1/100 := by
  have hk : (1000000:ℝ) ≤ K := by exact_mod_cast g.k
  have hl := hk.trans g.l
  have hs : 100000 ≤ (log Z)^2 := by nlinarith
  have hv : (log Z)^3 ≤ V :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ log Z) (show 3 ≤ 8 by decide)).trans g.room
  have hv' : 1000 ≤ V := by nlinarith
  have hb : 100 ≤ (log Z)^3*δ := by
    nlinarith only [mul_le_mul hl g.lower zero_le_one (by linarith : 0 ≤ log Z)]
  refine ⟨hv',hb.trans (mul_le_mul_of_nonneg_right (by linarith [g.gap]) g.pos),?_⟩
  unfold wide a h
  split
  · constructor <;> linarith [g.tiny]
  · have kp : (0:ℝ) < K := by linarith
    constructor
    · field_simp
      nlinarith [g.l]
    · field_simp
      linarith

private theorem scopeCube (g : Site K Z N D X V d δ) {U : ℝ} (hl : V*(1-δ/2) ≤ U)
    (hd : 100 ≤ d*δ) : (N:ℝ) < U^3 := by
  have hv := g.vp
  have hp : 0 < δ := lt_of_le_of_ne g.pos (by rintro rfl; norm_num at hd)
  have he : exp (-δ) < 1-δ/2 := by
    rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    nlinarith [g.tiny, mul_le_mul_of_nonneg_right (add_one_le_exp δ)
      (show 0 ≤ 1-δ/2 by linarith [g.tiny])]
  rw [← g.cube]
  exact pow_lt_pow_left₀ ((mul_lt_mul_of_pos_left he hv).trans_le hl) (by positivity) (by decide)

theorem scopes (g : Site K Z N D X V d δ) {j i : ℕ} (hj : j < K) (hi : i ≤ 2*K+1) :
    let U := pos K V δ j i
    let b := wide K i δ
    ((100 ≤ U ∧ (Z:ℝ) ≤ U^4 ∧ (1+b)*U ≤ Z) ∧ (N:ℝ) < U^3 ∧
    1 ≤ b*(log Z)^3 ∧ b ≤ 1/100) ∧
    (∀ p ∈ layer K Z V δ j i, D < p ↔ i = 0 ∨ i = 2*K+1) := by
  let U := pos K V δ j i
  let b := wide K i δ
  obtain ⟨hv,hd,hb,ht⟩ := scopeNums g i
  have hz : 0 ≤ d := by linarith [g.gap]
  have hr := posRange g hj hi
  have hu : V*(1-δ/2) ≤ U ∧ U ≤ 2*d := by
    dsimp only at hr
    split at hr
    · exact ⟨by nlinarith [hr.1,g.gap,g.pos],hr.2⟩
    · exact ⟨hr.1,by linarith [hr.2]⟩
  have hhalf : V/2 ≤ U := by nlinarith [hu.1,g.tiny]
  have hp : 100 ≤ U := by linarith
  have ht' : (1+b)*U ≤ (1+1/100)*U :=
    mul_le_mul_of_nonneg_right (add_le_add_right ht 1) (by linarith)
  have hZ : (1+b)*U ≤ Z := by
    have hn : 8*(N:ℝ) ≤ 9*Z := by exact_mod_cast g.zn
    rw [g.half, ← g.prod] at hn
    nlinarith [hu.2]
  refine ⟨⟨⟨hp,g.big.trans (pow_le_pow_left₀ (by linarith) hhalf _),hZ⟩,
    scopeCube g hu.1 hd,hb,ht⟩,?_⟩
  intro p hmem
  have hm : U ≤ (p:ℝ) ∧ (p:ℝ) < (1+b)*U := (Finset.mem_filter.mp hmem).2.2
  rw [← Nat.cast_lt (α := ℝ)]
  dsimp only at hr
  split at hr
  next he =>
    have hh : (D:ℝ) ≤ d+1 := g.high
    exact iff_of_true (by linarith [hr.1,hm.1]) he
  next he =>
    have hl : d ≤ (D:ℝ) := g.low
    exact iff_of_false (by linarith [hr.2,hm.2]) he

end Lanes
