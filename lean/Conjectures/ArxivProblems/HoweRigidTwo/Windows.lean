import Conjectures.ArxivProblems.HoweRigidTwo.Band27

/-! Choice of two even moments. The cost of a saving of B*k bits
is at most (2*D+1)*(B+1)*k bits in the length of the interval. -/

namespace RigidTwo.MomentScale

variable {X W D e k r B n u : ℕ}

def cost (D B : ℕ) := (2*D+1)*(B+1)

theorem cost_ge (D B : ℕ) : B ≤ cost D B :=
  (Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem choose (he : 0 < e) (hek : e ≤ k) (B : ℕ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ B*k+1 ∧ B*k ≤ e*n ∧ e*n ≤ (B+1)*k := by
  refine ⟨B*k/e+1, Nat.succ_pos _, Nat.succ_le_succ (Nat.div_le_self _ _), ?_, ?_⟩
  · rw [mul_add,mul_one]
    have := Nat.mod_add_div (B*k) e
    have := Nat.mod_lt (B*k) he
    omega
  · rw [add_mul,one_mul,mul_add,mul_one]
    exact Nat.add_le_add (Nat.mul_div_le _ _) hek

private theorem small (hw : 10 ≤ W) (hk : k ≤ W^801) (hb : B ≤ W)
    (hn : n ≤ B*k+1) : 8*n ≤ W^804 := by
  have h : 0 < W := by omega
  have hm : B*k ≤ W^802 := (Nat.mul_le_mul hb hk).trans_eq (pow_succ' W 801).symm
  have hm' : n ≤ W^803 := by
    have h1 : 1 ≤ W^802 := Nat.one_le_pow _ _ h
    rw [pow_succ' W 802]
    exact (show n ≤ 2*W^802 by omega).trans (Nat.mul_le_mul_right _ (by omega))
  rw [pow_succ' W 803]
  exact Nat.mul_le_mul (by omega) hm'

private theorem raw (hw : 0 < W) (ha : u ≤ W^D) (hb : 2^(B*k) ≤ W^n) :
    u^(2*n)*2^(B*k) ≤ W^((2*D+1)*n) := by
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left ha _) hb).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hw (le_of_eq (by ring))

theorem window (hw : 10 ≤ W) (hwe : W = 2^e) (he : 0 < e)
    (hek : e ≤ k) (hk : k ≤ W^801) (hr : 1609 ≤ r)
    (hx : 8*X ≤ W^D) (hb : B ≤ W) :
    Periods.Window X (W^r) (2^(B*k)) (2^(cost D B*k)) := by
  obtain ⟨n,hn,hn',hlo,hhi⟩ := choose he hek B
  have hw' : 0 < W := by omega
  have hp : 2^(B*k) ≤ W^n := by
    rw [hwe,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hlo
  refine ⟨n,hn,(raw hw' hx hp).trans ?_,(raw hw' (small hw hk hb hn') hp).trans ?_⟩
  · rw [hwe,← pow_mul,cost,mul_left_comm e,
      mul_assoc (2*D+1)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hhi)
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right hw' (Nat.mul_le_mul_right _ hr)

end RigidTwo.MomentScale
