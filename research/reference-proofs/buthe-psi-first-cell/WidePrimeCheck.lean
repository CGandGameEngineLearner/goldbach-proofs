import Prime40Data

namespace ButheAnchor.Seven.Extended

def bottom (b : ℕ) := 40000001-131072*(b+1)
noncomputable def wideCheck (b : ℕ) : Bool := ButheSieve.mask (bottom b) 65536 divisors == wideWord b
def widePrime (p : ℕ) : Bool :=
  if p ≤ 1414213 then primeBit p else
  let b := (40000000-p)/131072
  decide (p ≤ 40000000 ∧ p%2=1) && (wideWord b).testBit ((p-bottom b)/2)

theorem wide_sound (checked : ∀ b, 1 ≤ b → b ≤ 294 → wideCheck b=true)
    {p : ℕ} (h : widePrime p=true) : p.Prime := by
  unfold widePrime at h
  split at h
  · exact primeBit_sound h
  · rename_i large
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨lim,odd⟩,bit⟩ := h
    let b := (40000000-p)/131072
    have hi : b ≤ 294 := by dsimp [b]; omega
    have base : bottom b ≤ p ∧ p < bottom b+131072 := by dsimp [bottom,b]; omega
    have eq : bottom b+2*((p-bottom b)/2)=p := by dsimp [bottom] at *; omega
    change (wideWord b).testBit ((p-bottom b)/2)=true at bit
    by_cases z : b=0
    · rw [z] at eq bit
      change pilotMask.testBit ((p-bottom 0)/2)=true at bit
      have ok := ((last_block _).mp bit).2
      exact eq ▸ ok
    · have hword := beq_iff_eq.mp (checked b (by omega) hi)
      rw [←hword] at bit
      have ok := ((prime_mask (lo:=bottom b) (len:=65536) (by dsimp [bottom]; omega)
        (by dsimp [bottom]; omega) (by dsimp [bottom]; omega) _).mp bit).2
      exact eq ▸ ok

end ButheAnchor.Seven.Extended
