import Conjectures.TriangleLogSaving.Dc06.Seed

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
namespace Lanes
open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}

private theorem leftBd {K j r : ℕ} (hk : 1000000 ≤ K) (hj : j < K) (hr : r ≤ K) :
    83/100 ≤ left K j r ∧ left K j r ≤ 86/100 := by
  have hk' : (1000000:ℝ) ≤ K := by exact_mod_cast hk
  have hj' : (j:ℝ) < K := by exact_mod_cast hj
  have hr' : (r:ℝ) ≤ K := by exact_mod_cast hr
  have hp : (0:ℝ) < K := by linarith
  unfold left h
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) r]

private theorem hBd (hk : 1000000 ≤ K) : 0 < h K ∧ h K ≤ 1/100000 := by
  have hk' : (1000000:ℝ) ≤ K := by exact_mod_cast hk
  have hp : (0:ℝ) < K := by linarith
  unfold h
  exact ⟨by positivity, by field_simp; linarith⟩

theorem lr {K j r : ℕ} (hk : 1000000 ≤ K) (hj : j < K) (hr : r ≤ K) :
    83/100 ≤ left K j r ∧ left K j r ≤ 86/100 ∧
    57/100 ≤ right K j r ∧ right K j r ≤ 61/100 := by
  obtain ⟨a₁,a₂⟩ := leftBd hk hj hr
  obtain ⟨b₁,b₂⟩ := leftBd hk hj (show K-1-r ≤ K by omega)
  obtain ⟨c₁,c₂⟩ := hBd hk
  have hp : 0 < left K j (K-1-r) := by linarith
  unfold right
  exact ⟨a₁,a₂,(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith)⟩

private theorem box {P Q w z t c : ℝ} (hx : 0 ≤ X) (he : P*Q = X*c)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hw' : w ≤ t) (hz' : z ≤ t)
    (hl : 1/2 ≤ c) (hu : c ≤ 1-3*t) :
    X ≤ 2*(P*Q) ∧ ((1+w)*P)*((1+z)*Q) ≤ X := by
  have ht' := hw.trans hw'
  constructor
  · rw [he]
    nlinarith
  calc
    _ = (1+w)*(1+z)*(X*c) := by rw [← he]; ring
    _ ≤ (1+t)*(1+t)*(X*c) := by
      have hc : 0 ≤ c := by linarith
      gcongr
    _ = X*((1+t)*(1+t)*c) := by ring
    _ ≤ X := by
      apply mul_le_of_le_one_right hx
      calc
        _ ≤ (1+t)*(1+t)*(1-3*t) := by gcongr
        _ ≤ 1 := by nlinarith [show 0 ≤ t^3 by positivity]

private theorem ratio {j r : ℕ} (hk : 1000000 ≤ K) (hj : j < K) (hr : r ≤ K)
    (hp : 0 < r) :
    1/2 ≤ 2*left K j r*right K j (K-r) ∧
    2*left K j r*right K j (K-r) ≤ 1-3*h K := by
  obtain ⟨l,u⟩ := leftBd hk hj hr
  obtain ⟨_,_,v,w⟩ := lr hk hj (show K-r ≤ K by omega)
  obtain ⟨h₁,h₂⟩ := hBd hk
  constructor
  · nlinarith
  have eq : left K j (r-1) = left K j r + 10*h K := by
    have pk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    unfold left h
    rw [Nat.cast_sub hp, Nat.cast_one]
    field_simp
    ring
  unfold right
  rw [show K-1-(K-r) = r-1 by omega, eq, ← mul_div_assoc]
  apply (div_le_iff₀ (by linarith : 0 < left K j r + 10*h K)).2
  nlinarith

private theorem edge {j : ℕ} (hk : 1000000 ≤ K) (hj : j < K)
    (hp : 0 ≤ δ) (hu : δ ≤ 1/8) :
    (1/2 ≤ (1+δ/10)*(1-δ/4) ∧ (1+δ/10)*(1-δ/4) ≤ 1-3*a δ) ∧
    (1/2 ≤ (1-δ/2)*(1+δ/5) ∧ (1-δ/2)*(1+δ/5) ≤ 1-3*a δ) ∧
    (1/2 ≤ (1-δ/4)*right K j (K-1) ∧ (1-δ/4)*right K j (K-1) ≤ 1-3*(1/100)) ∧
    (1/2 ≤ left K j (K-1)*(1-δ/2) ∧ left K j (K-1)*(1-δ/2) ≤ 1-3*(1/100)) := by
  obtain ⟨l,u,v,w⟩ := lr hk hj (show K-1 ≤ K by omega)
  unfold a
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith

private theorem powers (g : Site K Z N D X V d δ) {r s : ℕ} (hrs : r+s = K-1) :
    (2:ℝ)^r*V*(2^s*V) = X := by
  rw [← g.prod, g.dy, ← hrs, pow_add]
  ring

private theorem powers' (g : Site K Z N D X V d δ) {r s : ℕ} (hrs : r+s = K) :
    (2:ℝ)^r*V*(2^s*V) = 2*X := by
  have hk := g.k
  calc
    _ = 2^(r+s)*V*V := by rw [pow_add]; ring
    _ = 2*X := by
      rw [hrs, ← g.prod, g.dy]
      nth_rw 1 [show K = K-1+1 by omega]
      rw [pow_succ]
      ring

private theorem evenCase (g : Site K Z N D X V d δ) {j r : ℕ} (hj : j < K) (hr : r ≤ K) :
    let P := pos K V δ j
    let w := fun i => wide K i δ
    X ≤ 2*(P (2*r) * P (2*r+1)) ∧ ((1+w (2*r))*P (2*r))*((1+w (2*r+1))*P (2*r+1)) ≤ X := by
  have hk := g.k
  have hx : 0 ≤ X := by rw [← g.prod, g.dy]; have := g.vp; positivity
  have hp : 0 ≤ a δ := div_nonneg g.pos (by norm_num)
  have hh := (hBd hk).1.le
  have eq := powers' g (r := K-r) (s := r) (by omega)
  have he := edge hk hj g.pos g.tiny
  dsimp only [pos, wide]
  rw [ite_eq_left (show Even (2*r) from ⟨r, by omega⟩),
    ite_eq_right (show ¬Even (2*r+1) by rw [Nat.even_iff]; omega),
    show 2*r/2 = r by omega, show (2*r+1)/2 = r by omega]
  by_cases h0 : r = 0
  · subst r
    rw [ite_eq_left (show 2*0 = 0 by omega)]
    simp only [ite_eq_right (show 2*0+1 ≠ 2*K+1 by omega),
      ite_eq_left (show 2*0 ≤ 1 ∨ 2*K ≤ 2*0 by omega),
      ite_eq_left (show 2*0+1 ≤ 1 ∨ 2*K ≤ 2*0+1 by omega), B, A,
      ite_true, ite_eq_right (show K ≠ 0 by omega)]
    refine box hx ?_ hp hp le_rfl le_rfl he.1.1 he.1.2
    linear_combination (1+δ/10)*(1-δ/4)/2 * eq
  by_cases h1 : r = K
  · subst r
    rw [ite_eq_right (show 2*K ≠ 0 by omega), ite_eq_left rfl,
      ite_eq_left (show 2*K ≤ 1 ∨ 2*K ≤ 2*K by omega),
      ite_eq_left (show 2*K+1 ≤ 1 ∨ 2*K ≤ 2*K+1 by omega)]
    simp only [A,B,Nat.sub_self, ite_true, ite_eq_right (show K ≠ 0 by omega)] at eq ⊢
    refine box hx ?_ hp hp le_rfl le_rfl he.2.1.1 he.2.1.2
    linear_combination (1-δ/2)*(1+δ/5)/2 * eq
  rw [ite_eq_right (show 2*r ≠ 0 by omega), ite_eq_right (show 2*r+1 ≠ 2*K+1 by omega),
    ite_eq_right (show ¬(2*r ≤ 1 ∨ 2*K ≤ 2*r) by omega),
    ite_eq_right (show ¬(2*r+1 ≤ 1 ∨ 2*K ≤ 2*r+1) by omega)]
  simp only [A,B, ite_eq_right h0, ite_eq_right h1, ite_eq_right (show K-r ≠ 0 by omega),
    ite_eq_right (show K-r ≠ K by omega)]
  have hc := ratio hk hj hr (by omega)
  refine box hx ?_ hh hh le_rfl le_rfl hc.1 hc.2
  linear_combination left K j r*right K j (K-r) * eq

private theorem oddCase (g : Site K Z N D X V d δ) {j r : ℕ} (hj : j < K) (hr : r < K) :
    let P := pos K V δ j
    let w := fun i => wide K i δ
    X ≤ 2*(P (2*r+1) * P (2*r+1+1)) ∧
      ((1+w (2*r+1))*P (2*r+1))*((1+w (2*r+1+1))*P (2*r+1+1)) ≤ X := by
  have hk := g.k
  have hx : 0 ≤ X := by rw [← g.prod, g.dy]; have := g.vp; positivity
  have hw (i : ℕ) : 0 ≤ wide K i δ ∧ wide K i δ ≤ 1/100 := by
    unfold wide a
    split
    · constructor <;> linarith [g.pos,g.tiny]
    · constructor <;> linarith [(hBd hk).1,(hBd hk).2]
  have eq := powers g (r := r) (s := K-(r+1)) (by omega)
  have he := (edge hk hj g.pos g.tiny).2.2
  dsimp only [pos]
  rw [ite_eq_right (show ¬Even (2*r+1) by rw [Nat.even_iff]; omega),
    ite_eq_left (show Even (2*r+1+1) from ⟨r+1, by omega⟩),
    show (2*r+1)/2 = r by omega, show (2*r+1+1)/2 = r+1 by omega,
    ite_eq_right (show 2*r+1 ≠ 2*K+1 by omega), ite_eq_right (show 2*r+1+1 ≠ 0 by omega)]
  by_cases h0 : r = 0
  · subst r
    refine box hx ?_ (hw _).1 (hw _).1 (hw _).2 (hw _).2 he.1.1 he.1.2
    rw [A, ite_eq_left rfl, B, ite_eq_right (by omega), ite_eq_right (by omega)]
    linear_combination (1-δ/4)*right K j (K-1)*eq
  by_cases h1 : r = K-1
  · refine box hx ?_ (hw _).1 (hw _).1 (hw _).2 (hw _).2 he.2.1 he.2.2
    rw [A, ite_eq_right h0, ite_eq_right (by omega), B, ite_eq_left (by omega)]
    rw [← h1]
    linear_combination left K j r*(1-δ/2)*eq
  rw [wide, wide, ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨hh,hu⟩ := hBd hk
  refine box (c := 1/2+h K) hx ?_ hh.le hh.le le_rfl le_rfl (by linarith) (by linarith)
  rw [A, ite_eq_right h0, ite_eq_right (by omega), B, ite_eq_right (by omega),
    ite_eq_right (by omega), right, show K-1-(K-(r+1)) = r by omega]
  have hl : 0 < left K j r := by linarith [(leftBd hk hj hr.le).1]
  field_simp
  rw [← eq]
  ring

theorem corner (g : Site K Z N D X V d δ) {j i : ℕ} (hj : j < K) (hi : i ≤ 2*K) :
    let P := pos K V δ j
    let w := fun i => wide K i δ
    X ≤ 2*(P i * P (i+1)) ∧ ((1+w i)*P i)*((1+w (i+1))*P (i+1)) ≤ X := by
  obtain ⟨r, rfl | rfl⟩ : ∃ r, i = 2*r ∨ i = 2*r+1 := ⟨i/2, by omega⟩
  · exact evenCase g hj (by omega)
  · exact oddCase g hj (by omega)

end Lanes
