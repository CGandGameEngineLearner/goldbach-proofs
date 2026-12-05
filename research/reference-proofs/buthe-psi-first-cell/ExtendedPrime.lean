import RowSieve

namespace ButheAnchor.Seven.Extended

def divisors : List ℕ := (List.range 3161).map fun j => 3+2*j

theorem prime_mask {lo len : ℕ} (odd : lo%2=1) (pos : 3 ≤ lo)
    (bound : lo+2*len ≤ 40000002) (i : ℕ) :
    (ButheSieve.mask lo len divisors).testBit i=true ↔ i<len ∧ (lo+2*i).Prime := by
  apply ButheSieve.mask_spec (hi:=40000000) odd pos
  · intro d h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    omega
  · intro p hp ho sq
    have less : p < 6325 := by
      by_contra! h
      have bound := Nat.mul_self_le_mul_self h
      omega
    have := hp.two_le
    apply List.mem_map.mpr
    exact ⟨(p-3)/2,List.mem_range.mpr (by omega),by omega⟩
  · omega

end ButheAnchor.Seven.Extended
