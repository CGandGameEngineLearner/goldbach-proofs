import Conjectures.ArxivProblems.HoweRigidTwo.Windows

/-! Both moment estimates fit inside the sieve ranges. The first estimate
controls divisors through Y*T, the second controls complementary divisors. -/

namespace RigidTwo.MomentScale

open SieveDyadic SieveBridge

variable {D W e B i k r X v u b w C d L c K a t ρ : ℕ}

def shortCost (D a : ℕ) := cost D (a+11)
def longCost (D a : ℕ) := cost D (a+8+shortCost D a)

/-- The strengthened list bound also pays for all twists. -/
theorem twists (hv : 0 < v)
    (h : 2*(2*(2^(v^8-u)+2^(v^8-u)))*units d L c K v ≤ lo v) :
    d*index L c K ≤ 2^u := by
  have h₁ : d*index L c K ≤ units d L c K v :=
    (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) d)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hv 30))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(v^8-u) by positivity)
  refine (Nat.mul_le_mul (show 2^(v^8-u) ≤ 2*(2*(2^(v^8-u)+2^(v^8-u))) by omega) h₁).trans (h.trans ?_)
  rw [lo,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem near (hk : 0 < k) (hw : w ≤ k) (hb : b+1 ≤ 2^k) :
    2^(a*k)*(16*(2*b+1)*2^w*2^(t*k)) ≤ 2^((a+8+t)*k) := by
  have h : 2*b+1 ≤ 2^(k+1) := by rw [pow_succ']; omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (2^(t*k))
    (Nat.mul_le_mul (Nat.mul_le_mul_left 16 h)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hw)))).trans ?_
  rw [show (16:ℕ) = 2^4 by decide,← pow_add,← pow_add,← pow_add,← pow_add,add_mul,add_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem far (hk : 0 < k) (hb : b+1 ≤ 2^k) :
    2^(a*k)*(512*(b+1)^2) ≤ 2^((a+11)*k) := by
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hb 2))).trans ?_
  rw [show (512:ℕ) = 2^9 by decide,← pow_mul,← pow_add,← pow_add,add_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem pay (hu : u ≤ i*k) (ho : 2*v^7+1 ≤ k) (hc : C ≤ 2^u) :
    C*(2*hi v) ≤ (2^(v^8-u)+2^(v^8-u))*2^((2*i+2)*k) := by
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [hi,bits,← pow_succ',← pow_add,← two_mul,← pow_succ',← pow_add, add_mul,mul_assoc 2 i]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 650000 in
theorem budget (hw : 10 ≤ W) (hwe : W = 2^e) (he : 0 < e)
    (hek : e ≤ k) (hk : k ≤ W^801) (hr : 1609 ≤ r)
    (hx : 8*X ≤ W^D) (hu : u ≤ i*k) (ho : 2*v^7+1 ≤ k)
    (hc : C ≤ 2^u) (hρ : ρ ≤ bits v) (hb : bits v+1 ≤ 2^k) (hwidth : w ≤ k)
    (h₀ : longCost D (2*i+2) ≤ W) (h₁ : longCost D (2*i+2)*k ≤ ρ) :
    Symbols.Budget X (W^r) (hi v) (2^(64*ρ)) w C (2^(v^8-u)+2^(v^8-u)) := by
  let a := 2*i+2
  let t := shortCost D a
  have hl : a+8+t ≤ longCost D a := cost_ge D _
  have hs : a+11 ≤ t := cost_ge D _
  have ht : t*k ≤ ρ := (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans hl)).trans h₁
  have hk' := he.trans_le hek
  refine ⟨bits v,2^(t*k),2^(a*k),2^((a+8+t)*k),2^((a+11)*k),
    Nat.one_le_pow _ _ (by decide), Nat.one_le_pow _ _ (by decide),
    Nat.one_le_pow _ _ (by decide),le_rfl,Nat.pow_le_pow_right (by decide) (ht.trans hρ),
    ?_,?_,near hk' hwidth hb,far hk' hb,pay hu ho hc⟩
  · exact (window hw hwe he hek hk hr hx (hl.trans h₀)).extend le_rfl
      (Nat.pow_le_pow_right (by decide) (h₁.trans (Nat.le_mul_of_pos_left _ (by decide))))
  · exact window hw hwe he hek hk hr hx (hs.trans ((Nat.le_add_left _ _).trans (hl.trans h₀)))

end RigidTwo.MomentScale
