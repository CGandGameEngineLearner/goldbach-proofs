import Mathlib
import Conjectures.TriangleLogSaving.Gw05.Geometry

namespace GW5
open Finset

private theorem rowWitness {P : Finset ℕ} {d : ℕ} :
    0 < R P d ↔ ∃ x ∈ P, x+d ∈ P := by
  simp only [R, Finset.card_pos, Finset.Nonempty, mem_filter]

private theorem translateRows {C : Finset ℕ} {u : ℕ}
    (hc : ∀ x ∈ C, u ≤ x) (d : ℕ) :
    R C d = R (C.image fun x => x+8000049-u) d := by
  unfold R
  refine Finset.card_bij (fun x _ => x+8000049-u) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, hxd⟩ := mem_filter.mp hx
    have hx' := hc x hx
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x, hx, rfl⟩,
      mem_image.mpr ⟨x+d, hxd, by omega⟩⟩
  · intro x hx y hy h
    have hx' := hc x (mem_filter.mp hx).1
    have hy' := hc y (mem_filter.mp hy).1
    omega
  · intro z hz
    obtain ⟨hz, hzd⟩ := mem_filter.mp hz
    obtain ⟨x, hx, hxz⟩ := mem_image.mp hz
    obtain ⟨y, hy, hyz⟩ := mem_image.mp hzd
    have hx' := hc x hx
    have hy' := hc y hy
    have hxy : x+d = y := by omega
    exact ⟨x, mem_filter.mpr ⟨hx, hxy.symm ▸ hy⟩, hxz⟩

-- Any pair attaining the full span must enclose all the points of C.
theorem orient {C F : Finset ℕ}
    (hlo : 8000049 ∈ F) (hhi : 15999019 ∈ F) (hb : F ⊆ Icc 8000049 15999019)
    (he : ∀ d : ℕ, 0 < d → R F d = R C d) :
    ∃ Y : Finset ℕ, Y.card = C.card ∧ cong Y C ∧ 8000049 ∈ Y ∧ 15999019 ∈ Y ∧
      Y ⊆ Icc 8000049 15999019 ∧ (∀ d : ℕ, 0 < d → R F d = R Y d) := by
  have span (x : ℕ) (hx : x ∈ C) (y : ℕ) (hy : y ∈ C) : y ≤ x+7998970 := by
    by_contra h
    have hxy : x+(y-x) = y := by omega
    have hp : 0 < R C (y-x) := rowWitness.mpr ⟨x, hx, hxy.symm ▸ hy⟩
    rw [← he (y-x) (by omega)] at hp
    obtain ⟨z, hz, hzd⟩ := rowWitness.mp hp
    have hz' := mem_Icc.mp (hb hz)
    have hzd' := mem_Icc.mp (hb hzd)
    omega
  have hp : 0 < R F 7998970 := rowWitness.mpr ⟨8000049, hlo, hhi⟩
  rw [he 7998970 (by decide)] at hp
  obtain ⟨u, hu, hv⟩ := rowWitness.mp hp
  have left (x : ℕ) (hx : x ∈ C) : u ≤ x := by
    have h := span x hx _ hv
    omega
  refine ⟨C.image (fun x => x+8000049-u), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply card_image_of_injOn
    intro x hx y hy h
    change x+8000049-u = y+8000049-u at h
    have hx' := left x hx
    have hy' := left y hy
    omega
  · refine ⟨(u : ℤ) - 8000049, 1, Or.inl rfl, ?_⟩
    intro t
    constructor
    · rintro ⟨z, hz, htz⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      have hx' := left x hx
      exact ⟨x, hx, by omega⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' := left x hx
      exact ⟨x+8000049-u, mem_image.mpr ⟨x, hx, rfl⟩, by omega⟩
  · exact mem_image.mpr ⟨u, hu, by omega⟩
  · exact mem_image.mpr ⟨u+7998970, hv, by omega⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hx' := left x hx
    have hx'' := span u hu x hx
    exact mem_Icc.mpr (by omega)
  · intro d hd
    exact (he d hd).trans (translateRows left d)

-- Reflection sends a pair at distance d to a pair in the reverse order.
private theorem reflectRows {Y : Finset ℕ} (hb : Y ⊆ Icc 8000049 15999019) (d : ℕ) :
    R Y d = R (Y.image fun x => 23999068-x) d := by
  unfold R
  refine Finset.card_bij (fun x _ => 23999068-(x+d)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, hxd⟩ := mem_filter.mp hx
    have hxd' := mem_Icc.mp (hb hxd)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x+d, hxd, rfl⟩,
      mem_image.mpr ⟨x, hx, by omega⟩⟩
  · intro x hx y hy h
    have hx' := mem_Icc.mp (hb (mem_filter.mp hx).2)
    have hy' := mem_Icc.mp (hb (mem_filter.mp hy).2)
    omega
  · intro z hz
    obtain ⟨hz, hzd⟩ := mem_filter.mp hz
    obtain ⟨y, hy, hyz⟩ := mem_image.mp hz
    obtain ⟨x, hx, hxz⟩ := mem_image.mp hzd
    have hx' := mem_Icc.mp (hb hx)
    have hy' := mem_Icc.mp (hb hy)
    have hxy : x+d = y := by omega
    refine ⟨x, mem_filter.mpr ⟨hx, hxy.symm ▸ hy⟩, ?_⟩
    exact (congrArg (fun w : ℕ => 23999068-w) hxy).trans hyz

theorem orient_flip {C F Y : Finset ℕ}
    (hy : cong Y C) (hlo : 8000049 ∈ Y) (hhi : 15999019 ∈ Y)
    (hb : Y ⊆ Icc 8000049 15999019)
    (he : ∀ d : ℕ, 0 < d → R F d = R Y d) (hz : 15987397 ∈ Y) :
    ∃ Z : Finset ℕ, Z.card = Y.card ∧ cong Z C ∧ 8000049 ∈ Z ∧ 15999019 ∈ Z ∧
      Z ⊆ Icc 8000049 15999019 ∧ (∀ d : ℕ, 0 < d → R F d = R Z d) ∧
      8011671 ∈ Z := by
  refine ⟨Y.image (fun x => 23999068-x), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply card_image_of_injOn
    intro x hx y hy h
    change 23999068-x = 23999068-y at h
    have hx' := mem_Icc.mp (hb hx)
    have hy' := mem_Icc.mp (hb hy)
    omega
  · obtain ⟨v, s, hs, hmap⟩ := hy
    have hsign : -s = 1 ∨ -s = -1 := by omega
    have hcomp (x : ℕ) (hx : x ∈ Y) :
        v+s*23999068 + (-s)*((23999068-x : ℕ) : ℤ) = v+s*(x : ℤ) := by
      have hx' := mem_Icc.mp (hb hx)
      rw [Nat.cast_sub (show x ≤ 23999068 by omega), Nat.cast_ofNat]
      ring
    refine ⟨v+s*23999068, -s, hsign, ?_⟩
    intro t
    rw [← hmap t]
    constructor
    · rintro ⟨z, hz, htz⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact ⟨x, hx, htz.trans (hcomp x hx)⟩
    · rintro ⟨x, hx, htx⟩
      exact ⟨23999068-x, mem_image.mpr ⟨x, hx, rfl⟩, htx.trans (hcomp x hx).symm⟩
  · exact mem_image.mpr ⟨15999019, hhi, rfl⟩
  · exact mem_image.mpr ⟨8000049, hlo, rfl⟩
  · intro z hz'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz'
    have hx' := mem_Icc.mp (hb hx)
    exact mem_Icc.mpr (by omega)
  · intro d hd
    exact (he d hd).trans (reflectRows hb d)
  · exact mem_image.mpr ⟨15987397, hz, rfl⟩

end GW5
