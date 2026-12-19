import Conjectures.Goldbach.PoleLong.RadialNeighbours

/-! A square-root-free comparison for distances of the signed normalised
coefficients. The factor of two is uniform even across a change of sign. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Partial

def squareLabel (p : ℕ) : ℚ := (coeffTau p:ℚ)^2 / (4 * (p:ℚ)^11)

def proxy (p i : ℕ) : ℚ :=
  let x := squareLabel p
  let y := squareLabel i
  if coeffTau p * coeffTau i ≤ 0 then 2*(x+y) else (x-y)^2/(x+y)

theorem squareLabel_eq (p : ℕ) : (squareLabel p : ℝ) = (value p)^2 := by
  have hpow : ((p:ℝ)^(11/2:ℝ))^2 = (p:ℝ)^11 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    norm_num
  unfold squareLabel value
  push_cast
  rw [div_pow,mul_pow,hpow]
  norm_num

theorem same_sign {x y : ℝ} (h : 0 < x*y) :
    (x-y)^2 ≤ (x^2-y^2)^2/(x^2+y^2) ∧ (x^2-y^2)^2/(x^2+y^2) ≤ 2*(x-y)^2 := by
  have hpos : 0 < x^2+y^2 := by nlinarith [sq_nonneg (x-y)]
  rw [le_div_iff₀ hpos,div_le_iff₀ hpos,show x^2-y^2=(x-y)*(x+y) by ring,mul_pow]
  constructor
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  · rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x-y)]) (sq_nonneg _)

theorem proxy_bound {p i : ℕ} (hp : 0 < p) (hi : 0 < i) :
    radius value (value p) i ^ 2 ≤ (proxy p i:ℝ) ∧
    (proxy p i:ℝ) ≤ 2 * radius value (value p) i ^ 2 := by
  have hsign : value p * value i ≤ 0 ↔ coeffTau p * coeffTau i ≤ 0 := by
    unfold value
    rw [div_mul_div_comm, div_le_iff₀ (by positivity), zero_mul]
    exact_mod_cast Iff.rfl
  rw [radius,abs_sub_comm,sq_abs]
  unfold proxy
  dsimp only
  split
  · rename_i h
    push_cast
    rw [squareLabel_eq,squareLabel_eq]
    constructor <;> nlinarith [hsign.mpr h,sq_nonneg (value p + value i)]
  · rename_i h
    push_cast
    rw [squareLabel_eq,squareLabel_eq]
    exact same_sign (lt_of_not_ge (mt hsign.mp h))

/-- Strict comparison on the outer nodes also deals with coincident labels. -/
theorem proxy_gap {p i j : ℕ} (hp : 0 < p) (hi : 0 < i) (hj : 0 < j)
    {k : ℕ} (h : 2*(k:ℚ)^2 * proxy p i < proxy p j) :
    (k:ℝ) * radius value (value p) i < radius value (value p) j := by
  have ht : 2*(k:ℝ)^2 * (proxy p i:ℝ) < (proxy p j:ℝ) := by exact_mod_cast h
  have hs := (mul_le_mul_of_nonneg_left (proxy_bound hp hi).1
    (show 0 ≤ 2*(k:ℝ)^2 by positivity)).trans_lt (ht.trans_le (proxy_bound hp hj).2)
  have hs' : ((k:ℝ) * radius value (value p) i)^2 < radius value (value p) j ^ 2 := by
    rw [mul_pow]; linarith
  exact lt_of_not_ge (fun hr => hs'.not_ge (pow_le_pow_left₀ (abs_nonneg _) hr 2))

def anchors (p : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 32*proxy p i < proxy p j ∨ 32*proxy p j < proxy p i

def nearby (F : Finset ℕ) (p : ℕ) (S : Finset ℕ) :=
  F.filter fun a => ∀ i ∈ S, 98*proxy p a < proxy p i

def witness (n : ℕ) (F : Finset ℕ) (p : ℕ) : Prop :=
  ∃ S ⊆ F, deg n ≤ S.card ∧ anchors p S ∧ 864*(2*deg n+1) ≤ (nearby F p S).card

theorem rational_support {n p : ℕ} {F : Finset ℕ} (hf : F ⊆ central n) (hp : p ∈ F)
    (h : witness n F p) : supported n F p := by
  obtain ⟨S,hs,hc,ha,hm⟩ := h
  have pos {i : ℕ} (hi : i ∈ F) := (mem_filter.mp (hf hi)).2.pos
  have far {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (h : 32*proxy p i < proxy p j) :
      4*radius value (value p) i < radius value (value p) j := by
    simpa using proxy_gap (pos hp) (pos (hs hi)) (pos (hs hj)) (k:=4) (by norm_num; exact h)
  refine ⟨S,hs,hc,?_,?_⟩
  · intro i hi j hj hij
    rcases ha i hi j hj hij with h|h
    · have ht := far hi hj h
      exact ⟨by linarith [show 0 ≤ radius value (value p) i from abs_nonneg _],Or.inl ht.le⟩
    · have ht := far hj hi h
      exact ⟨by linarith [show 0 ≤ radius value (value p) j from abs_nonneg _],Or.inr ht.le⟩
  · rw [show 9*cap n = 864*(2*deg n+1) by unfold cap; ring]
    refine hm.trans (card_le_card ?_)
    intro a ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ha,fun i hi => ?_⟩
    simpa using proxy_gap (pos hp) (pos ha) (pos (hs hi)) (k:=7) (by norm_num; exact hd i hi)

end HeckeShadow.Radial
