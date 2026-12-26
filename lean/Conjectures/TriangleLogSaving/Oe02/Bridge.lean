import Conjectures.TriangleLogSaving.Oe02.BridgeParity

/-!
Every realizable row, with either choice of complement, pairs to zero
with each relabeled vector. Nonresidue bits are obtained from the
verified JG13 prime-column identity by minervaowl7.
-/
namespace OE
open Finset JG13KPrime
open scoped Classical
namespace Bridge

lemma reindex (g : ℕ → ZMod 2) :
    (∑ q ∈ Q0, g q) = ∑ x ∈ D, g (qAt x) := by
  symm
  exact sum_bij (fun x _ => qAt x) (fun _ hx => endpoint_mem hx)
    (fun _ hx _ hy h => (endpoint_idx hx).symm.trans
      ((congrArg idx0 h).trans (endpoint_idx hy))) (fun _ h => by obtain ⟨i,hi,hq⟩ := endpoint_onto h; exact ⟨i,hi,hq⟩) (fun _ _ => rfl)

lemma total_even {a : ℕ} (ha : a < 16) :
    ∑ q ∈ Q0, dig (T a) (idx0 q) = 0 := by
  rw [reindex,← even ha]
  exact sum_congr rfl (fun x hx => by rw [endpoint_idx hx])

lemma bit_zmod {x j : ℕ} (hx : x ∈ D) (hj : j < 166) :
    (bit0 (qAt x) j : ZMod 2) = dig (colMask j) x := by
  have h := colMask_testBit_iff j x (show j < 167 by omega) (mem_range.mp hx)
  have hc : bit0 (qAt x) j = 0 ∨ bit0 (qAt x) j = 1 := by
    unfold bit0; split <;> simp
  unfold dig
  simp only [h]
  rcases hc with he|he <;> simp [he]

lemma parity_mul (z : ZMod 2) (n : ℕ) :
    (if Odd n then z else 0) = z * (n : ZMod 2) := by
  split
  · rename_i hn
    have he : (n : ZMod 2) = ((1 : ℕ) : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff' n 1 2).mpr (Nat.odd_iff.mp hn)
    rw [he,Nat.cast_one,mul_one]
  · rename_i hn
    have he : (n : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff n 2).mpr (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn))
    rw [he,mul_zero]

lemma cut_even {a : ℕ} (ha : a < 16) {V : Finset ℕ} (hV : V ⊆ firstCols) :
    ∑ q ∈ cut0 V, dig (T a) (idx0 q) = 0 := by
  rw [cut0,sum_filter,reindex]
  calc
    _ = ∑ x ∈ D, ∑ j ∈ V, dig (T a) x * dig (colMask j) x := by
      refine sum_congr rfl fun x hx => ?_
      rw [endpoint_idx hx,parity_mul,Nat.cast_sum,mul_sum]
      exact sum_congr rfl fun j hj => by rw [bit_zmod hx (mem_range.mp (hV hj))]
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun j hj => orthogonal ha (mem_range.mp (hV hj))

lemma image_sub {f : ℕ → ℕ} (hf : bij f) (i : ℕ) : (row i).image f ⊆ Q0 := by
  intro q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  unfold bij at hf
  exact hf.mapsTo (row_sub i hx)

lemma row_sum {f : ℕ → ℕ} (hf : bij f) (z i : ℕ) :
    rowParity (relabel f z) i = ∑ q ∈ (row i).image f, dig z (idx0 q) := by
  unfold bij at hf
  have hi : Set.InjOn f (↑(row i) : Set ℕ) :=
    fun _ hx _ hy => hf.injOn (row_sub i hx) (row_sub i hy)
  rw [sum_image hi]
  exact sum_congr rfl fun x hx => by
    unfold dig
    rw [relabel_inside _ _ (row_sub i hx)]

lemma hit_even {f : ℕ → ℕ} (hf : bij f) {a : ℕ} (ha : a < 16)
    {i : ℕ} {V : Finset ℕ} (hV : V ⊆ firstCols) (h : hit f i V) :
    rowParity (relabel f (T a)) i = 0 := by
  rw [row_sum hf]
  have hc := cut_even ha hV
  rcases h with he|he
  · rwa [he] at hc
  · have hs := sum_sdiff (f := fun q => dig (T a) (idx0 q)) (image_sub hf i)
    rw [←he,hc,zero_add,total_even ha] at hs
    exact hs

end Bridge

theorem relabel_supported {f : ℕ → ℕ} (hf : bij f) :
    Supported (fun i => relabel f (T i)) (miss f) := by
  intro a ha i hi hn
  have hh : ∃ V ∈ firstCols.powerset, hit f i V := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hi,h⟩)
  obtain ⟨V,hV,he⟩ := hh
  exact Bridge.hit_even hf ha (mem_powerset.mp hV) he

theorem bridge {f : ℕ → ℕ} (hf : bij f) : ∃ U : ℕ → ℕ, Profile U ∧ Supported U (miss f) :=
  ⟨_,relabel_profile hf,relabel_supported hf⟩

end OE
