import Conjectures.TriangleLogSaving.Mv04.InnerDyad
import Conjectures.TriangleLogSaving.Mv04.InnerMass

noncomputable section
namespace MVFour.Inn
open Finset Filter Mv01Sum1
open scoped Classical

variable {X j : ℕ}

def band (X p u q : ℕ) : ℝ :=
  ∑ t ∈ (Ioc (root X) u).filter Nat.Prime, dlt X q (p*t)

def box (X : ℕ) (s : Finset ℕ) (v : ℕ → ℕ) (q : ℕ) : ℝ :=
  ∑ p ∈ s, wpfn X p * band X p (v p) q

def ap (X j : ℕ) (m : Fin (mside j)) : ℂ :=
  if m.val ∈ bin X j then (wpfn X m.val : ℂ) else 0

def edge (v : ℕ → ℕ) (m : Fin (mside j)) : ℕ := v m.val + 1

lemma cast_inner {p u N : ℕ} (hu : u < N) (q : ℕ) :
    (band X p u q : ℂ) =
      ∑ t : Fin N, if t.val < u + 1 then bt X N t * (dlt X q (p*t.val) : ℂ) else 0 := by
  let s := univ.filter (fun t : Fin N => t.val ≤ u ∧ root X < t.val ∧ t.val.Prime)
  rw [band,Complex.ofReal_sum]
  symm
  calc
    _ = ∑ t ∈ s, (dlt X q (p*t.val) : ℂ) := by
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : t.val ≤ u
      · by_cases h : root X < t.val ∧ t.val.Prime <;>
          simp [bt,ht,h]
      · simp [ht]
    _ = _ := by
      refine sum_bij (fun t _ => t.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        obtain ⟨h1,h2,h3⟩ := (mem_filter.mp ht).2
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2,h1⟩,h3⟩
      · intro a _ b _ h
        exact Fin.ext h
      · intro t ht
        obtain ⟨hh,hp⟩ := mem_filter.mp ht
        obtain ⟨h1,h2⟩ := mem_Ioc.mp hh
        exact ⟨⟨t,h2.trans_lt hu⟩,mem_filter.mpr ⟨mem_univ _,h2,h1,hp⟩,rfl⟩

lemma cast_box (j : ℕ) (v : ℕ → ℕ) (hv : ∀ p ∈ Pall X, v p ≤ upf X p)
    (q : ℕ) :
    (box X (bin X j) v q : ℂ) =
      tri X (ap X j) (bt X (nside X j)) (edge v) q := by
  let s := univ.filter (fun p : Fin (mside j) => p.val ∈ bin X j)
  let f := fun p : Fin (mside j) => ∑ t : Fin (nside X j), if t.val < edge v p then
      ap X j p * bt X (nside X j) t * (dlt X q (p.val*t.val) : ℂ) else 0
  have hzero (p : Fin (mside j)) (hp : p ∉ s) : f p = 0 := by
    have h : p.val ∉ bin X j := fun he => hp (mem_filter.mpr ⟨mem_univ _,he⟩)
    simp [f,ap,h]
  change _ = ∑ p : Fin (mside j), f p
  rw [← sum_subset (subset_univ s) (fun p _ hp => hzero p hp),box,Complex.ofReal_sum]
  symm
  refine sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro a _ b _ h
    exact Fin.ext h
  · intro p hp
    exact ⟨⟨p,(bin_prop hp).2.2.1⟩, mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  · intro p hp
    have h : p.val ∈ bin X j := (mem_filter.mp hp).2
    have he := bin_prop h
    rw [Complex.ofReal_mul,cast_inner ((hv _ he.1).trans_lt he.2.2.2),mul_sum]
    exact sum_congr rfl fun t _ => by simp [ap,h,edge,mul_ite,mul_assoc]

lemma block_bound (h : Scale X) {C : ℝ} (hc : 0 < C) (htw : Tw C)
    (hj : j ∈ bins X) (v : ℕ → ℕ) (hv : ∀ p ∈ Pall X, v p ≤ upf X p) :
    (∑ q ∈ mods X, |box X (bin X j) v q|) ≤
      (8064 * C + 192000) * (X:ℝ) / (Real.log (X:ℝ))^12 := by
  have ha (i : Fin (mside j)) : ‖ap X j i‖ ≤ 7 := by
    unfold ap
    split
    · rw [Complex.norm_real,Real.norm_eq_abs]
      exact wpfn_abs_le _ _
    · simp
  have hcop (q : ℕ) (hq : q ∈ mods X) (i : Fin (mside j)) (hi : ap X j i ≠ 0) :
      i.val.Coprime q := by
    have he : i.val ∈ bin X j := by
      by_contra h'
      exact hi (by simp [ap,h'])
    obtain ⟨hm,hp⟩ := mem_filter.mp (bin_prop he).1
    exact cop hq hp (mem_Ioc.mp hm).1
  refine le_trans ?_ (tri_sum h (bin_size h hj) hc htw (ap X j) (edge v) ha hcop)
  refine sum_le_sum fun q _ => ?_
  rw [← cast_box j v hv,Complex.norm_real,Real.norm_eq_abs]

lemma box_bound (h : Scale X) {C : ℝ} (hc : 0 < C) (htw : Tw C)
    (v : ℕ → ℕ) (hv : ∀ p ∈ Pall X, v p ≤ upf X p) :
    (∑ q ∈ mods X, |box X (Pall X) v q|) ≤
      3 * Real.log (X:ℝ) * ((8064 * C + 192000) * (X:ℝ) / (Real.log (X:ℝ))^12) := by
  have hsum (q : ℕ) : box X (Pall X) v q = ∑ j ∈ bins X, box X (bin X j) v q := by
    unfold box bin bins
    exact (sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (Nat.log 2) ha) _).symm
  calc
    _ ≤ ∑ q ∈ mods X, ∑ j ∈ bins X, |box X (bin X j) v q| := by
      refine sum_le_sum fun q _ => ?_
      rw [hsum]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ bins X, ∑ q ∈ mods X, |box X (bin X j) v q| := sum_comm
    _ ≤ ∑ _ ∈ bins X, (8064 * C + 192000) * (X:ℝ) / (Real.log (X:ℝ))^12 :=
      sum_le_sum (fun _ hj => block_bound h hc htw hj v hv)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (bins_card h) (by positivity)

end MVFour.Inn
