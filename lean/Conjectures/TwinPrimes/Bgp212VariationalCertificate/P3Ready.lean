import Conjectures.TwinPrimes.Bgp212VariationalCertificate.P3M1
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.P3M2

section
namespace Bgp212.P3.Merged
open Bgp212.UV

def data (b : ℕ) := if b = 1 then M1.tab else M2.tab
def fast (b r : ℕ) : Slice := price (data b) b (r/2)

theorem fast_eq (b r : ℕ) (hb : b = 1 ∨ b = 2) (hr : r ≤ 40) (hev : Even r)
    (e j : ℕ) (h : e+j+r ≤ 44) : fast b r e j = C3.firstSlice b r e j := by
  obtain ⟨k,hk⟩ := hev
  rw [show r = 2*k by omega] at h hr ⊢
  rw [fast,show 2*k/2=k by omega]
  rcases hb with rfl|rfl
  · exact M1.correct k e j (by omega) h
  · exact M2.correct k e j (by omega) h

lemma slab_eq (b r : ℕ) (hb : b = 1 ∨ b = 2) (hr : r ≤ 40) (hev : Even r) :
    slab (44-r) (fast b r) = slab (44-r) (C3.firstSlice b r) := by
  unfold slab
  refine List.flatMap_congr fun e he => ?_
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.mp he
  have := List.mem_range.mp hj
  rw [fast_eq b r hb hr hev e j (by omega)]

def test (b r : ℕ) (rs : List B2.Row) (v : ℤ) : Prop :=
  2 * (C3.directNorm b r rs * slabMass (44-r) (fast b r)) < rad ∧
    extract rad (44-r) (C3.directSum b r rs * dense rad (44-r) (fast b r)) = v
instance (b r : ℕ) (rs : List B2.Row) (v : ℤ) : Decidable (test b r rs v) := by
  unfold test; infer_instance

theorem to_direct {b r : ℕ} {rs : List B2.Row} {v : ℤ} (hb : b=1 ∨ b=2) (hr : r ≤ 40)
    (hev : Even r) (h : test b r rs v) : C3.directOK b r rs v := by
  have hl : r ≤ 44 := by omega
  simpa only [test,C3.directOK,slabMass_spec,dense_spec,sharedMass_spec b r hb hl,
    sharedPack_spec b r hb hl,encodedSlab,slab_eq b r hb hr hev] using h

end Bgp212.P3.Merged
end
