import Conjectures.TriangleLogSaving.Gv06.Tag
import Conjectures.TriangleLogSaving.Gv06.Bind
import Conjectures.TriangleLogSaving.Gv06.Alone

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG

open scoped Topology

open CellP

private theorem ban {N b m Q d : ℕ} {C : ℝ} (h : Frame N b m Q) (f : Fair C N b)
    (hd : step b m d) (z : ℕ) (hz : z ∈ primesZ N b d) :
    2*((primesY N b Q d z).filter (fun y => y % m = (z+d) % m)).card ≤
      (primesY N b Q d z).card := by
  let T := (primesY N b Q d z).filter (fun y => y % m = (z+d) % m)
  have hc : T.card ≤ N/m+1 := by
    rw [← card_range (N/m+1)]
    apply card_le_card_of_injOn (fun y => y/m)
    · intro y hy
      have hi := (mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by have := h.lo; omega)))
    · intro y hy w hw he
      have hy' := (mem_filter.mp hy).2
      have hw' := (mem_filter.mp hw).2
      change y/m = w/m at he
      rw [← Nat.mod_add_div y m, ← Nat.mod_add_div w m, he, hy',hw']
  have hm : (0:ℝ) < m := by exact_mod_cast h.mp
  have hh : (↑(N/m):ℝ) ≤ 40 * tau N := by
    apply le_of_mul_le_mul_left _ hm
    have hnm : (m:ℝ)*↑(N/m) ≤ N := by exact_mod_cast Nat.mul_div_le N m
    linarith [show (N:ℝ) ≤ 4000*b by exact_mod_cast h.hi,h.ml]
  have hs : 2*(T.card:ℝ) ≤ (primesY N b Q d z).card := by
    linarith [(tagged h f hd z hz).2,h.tl,show (T.card:ℝ) ≤ ↑(N/m) + 1 by exact_mod_cast hc]
  exact_mod_cast hs

private theorem basic {N b m Q d : ℕ} (h : Frame N b m Q) (hd : step b m d)
    (z y : ℕ) (hz : z ∈ primesZ N b d) (hy : y ∈ primesY N b Q d z)
    (hm : (z+d) % m ≠ y % m) :
    let e : Row := ⟨d,z+d,y⟩
    e.d = d ∧ step b m e.d ∧ 685*b ≤ e.u-e.d ∧ e.u-e.d < 686*b ∧
    850*b ≤ e.y ∧ e.y < 851*b ∧ e.u % Q = e.y % Q ∧ e.u % m ≠ e.y % m ∧
    (e.u-e.d).Prime ∧ e.y.Prime ∧ Odd e.u ∧ Odd (e.y-e.d) ∧
    safe N e.u ∧ safe N (e.y-e.d) := by
  obtain ⟨hz,hzp⟩ := mem_filter.mp hz
  obtain ⟨hy,hyp⟩ := mem_filter.mp hy
  obtain ⟨h1,_,hs⟩ := mem_filter.mp hz
  obtain ⟨h2,hq,ht⟩ := mem_filter.mp hy
  obtain ⟨h3,h4⟩ := mem_Ico.mp h1
  obtain ⟨h5,h6⟩ := mem_Ico.mp h2
  have := h.bn
  have hd' := hd.2.1
  have hde : Even d := even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right _ m) hd.2.2)
  have hzo := hzp.odd_of_ne_two (by omega)
  have hyo := hyp.odd_of_ne_two (by omega)
  dsimp only
  rw [Nat.add_sub_cancel]
  refine ⟨rfl, hd, h3, by omega, h5, by omega, hq.symm, hm, hzp, hyp,
    hzo.add_even hde, ?_, ?_, ?_⟩
  · rw [Nat.odd_iff] at hyo ⊢
    rw [Nat.even_iff] at hde
    omega
  · intro p hp hdiv
    exact hs p hp (by rw [Nat.mod_eq_zero_of_dvd hdiv,Nat.zero_mod])
  · intro p hp hdiv
    apply ht p hp
    rw [add_zero]
    exact (Nat.modEq_iff_dvd' (show d ≤ y by omega)).mpr hdiv |>.symm

theorem make {N b m Q d : ℕ} {C : ℝ} (h : Frame N b m Q) (f : Fair C N b)
    (hc : 1 ≤ C) (hd : step b m d) :
    ∃ Z : Finset Row, Large N b m Q d Z ∧ (N:ℝ) ≤ 40*C*tau N^3*Z.card := by
  have he : ∀ z ∈ primesZ N b d, ∀ w ∈ primesZ N b d, z % Q = w % Q →
      primesY N b Q d z = primesY N b Q d w := by
    intro z _ w _ he
    have he' : (z+d) % Q = (w+d) % Q := Nat.ModEq.add_right d he
    unfold primesY lot residue
    simp only [he']
  have hc' : ∀ z ∈ primesZ N b d, ∀ y ∈ primesY N b Q d z, y % Q = (z+d) % Q := by
    intro z _ y hy
    exact (mem_filter.mp (mem_filter.mp hy).1).2.1
  obtain ⟨X,hX,g,hcard,hinj,hg⟩ := bind_rows (primesZ N b d) (primesY N b Q d) Q m d he hc'
    (fun z hz => (tagged h f hd z hz).1) (ban h f hd)
  let F (z : ℕ) : Row := ⟨d,z+d,g z⟩
  have hu : Function.Injective F := by
    intro z w hzw
    exact Nat.add_right_cancel (congrArg Row.u hzw)
  refine ⟨X.image F, ⟨?_,?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact basic h hd _ _ (hX hz) (hg z hz).1 (hg z hz).2
  · intro e he a ha hh
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    obtain ⟨w,_,rfl⟩ := mem_image.mp ha
    exact congrArg F (Nat.add_right_cancel (show z+d = w+d from hh))
  · intro e he a ha hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    exact congrArg F (hinj hz hw hh)
  · rw [card_image_of_injective _ hu]
    have t0 := frame_t h
    have h0 : 0 < C := by linarith
    refine (baseZ (d := d) h f hc).trans ?_
    have hh : ((primesZ N b d).card:ℝ) ≤ 20*X.card := by exact_mod_cast hcard
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*C*tau N^3 by positivity)]

end PairG
