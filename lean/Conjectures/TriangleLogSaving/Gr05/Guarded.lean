import Conjectures.TriangleLogSaving.Gr05.Shape

-- Uses the extra-shift estimate from Loss, based on Gc07 (tiphereth-a)
-- and Gf05 (kamyururi).
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

private theorem guardImage (C : Finset ℕ) :
    minusT C = C.image (fun z : ℕ => -(z:ℤ)) := by
  ext x
  simp [minusT, Finset.bind_def, Finset.pure_def, eq_comm]

private theorem guardMem {S T : Finset ℕ} {z e : ℕ} {f g : ℕ → ℤ}
    (hp : ∀ w : ℤ → ℝ, (∑ p ∈ S, w p) = ∑ z ∈ T, (w (f z) + w (g z)))
    (hz : z ∈ T) (he : (e:ℤ) = f z ∨ (e:ℤ) = g z) : e ∈ S := by
  by_contra hn
  let w := fun x : ℤ => if (e:ℤ) = x then (1:ℝ) else 0
  have h := hp w
  have hw (x : ℤ) : 0 ≤ w x := by unfold w; split <;> simp
  have h0 : ∑ p ∈ S, w p = 0 := by
    refine sum_eq_zero fun p h' => ite_eq_right ?_
    intro heq
    exact hn ((show e = p by omega).symm ▸ h')
  have h1 : 0 < w (f z) + w (g z) := by
    rcases he with h'|h'
    · exact add_pos_of_pos_of_nonneg (by simp [w,h']) (hw _)
    · exact add_pos_of_nonneg_of_pos (hw _) (by simp [w,h'])
  exact (h1.trans_le (single_le_sum (s:=T) (f:=fun y => w (f y) + w (g y))
    (fun i _ => add_nonneg (hw _) (hw _)) hz)).ne (h0.symm.trans h)

private theorem guardHole {N n K p : ℕ} {P Q : Finset ℕ}
    (hn : n ∈ targ N) (hN : 1 ≤ N) (hp : p.Prime) (hk : p ≤ K)
    (hl : log K ≤ √(log N)) (x : ℤ) (hx : x ∈ reach n (free n P Q)) :
    (x : ZMod p) ≠ 0 := by
  rintro h
  obtain ⟨e,he,hx⟩ := hx
  obtain ⟨ha,hw⟩ := mem_filter.mp (Finset.mem_sdiff.mp he).1
  have hh := (mem_filter.mp ha).2.2
  have hl' := mem_Icc.mp hn
  have hnx : x = -((n-e:ℕ):ℤ) := by omega
  rw [hnx, Int.cast_neg, Int.cast_natCast, neg_eq_zero, ZMod.natCast_eq_zero_iff] at h
  have hm := Nat.minFac_le_of_dvd hp.two_le h
  have hpos : (0:ℝ) < (n-e).minFac := by exact_mod_cast Nat.minFac_pos _
  exact hw.not_ge ((Real.log_le_log hpos (by exact_mod_cast hm.trans hk)).trans
    (hl.trans (Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
      (by exact_mod_cast (show N ≤ n by omega))))))

private theorem guardForm {N n u v z e : ℕ} {t : ℤ} (hn : n ∈ targ N)
    (hu : u ∈ off N) (hv : v ∈ off N) (hz : z ∈ cent N)
    (he : (e:ℤ) = n + (-(z:ℤ)+t)) (ha : 2*e < n)
    (hf : -t ∈ form N n u v) {P Q T : Finset ℕ} (ht : z ∈ T)
    (hp : Print n T P Q ((u:ℤ)-4*N) ((v:ℤ)-4*N))
    (hex : e ∉ Aset n ∪ P ∪ Q) : t = 0 := by
  simp only [form,tips,mem_insert,mem_singleton] at hf
  simp only [targ,off,cent,mem_Icc] at hn hu hv hz
  rcases hf with h|h|h|h|h|h|h
  · omega
  · exact (hex (mem_union_left _ (mem_union_right _ (guardMem hp.p ht (Or.inl (by omega)))))).elim
  · exact (hex (mem_union_right _ (guardMem hp.q ht (Or.inl (by omega))))).elim
  · exact (hex (mem_union_left _ (mem_union_right _ (guardMem hp.p ht (Or.inr (by omega)))))).elim
  · exact (hex (mem_union_right _ (guardMem hp.q ht (Or.inr (by omega))))).elim
  · omega
  · omega

theorem guarded (c : ℝ) (hc : 0 < c) (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ targ N, ∀ u ∈ off N, ∀ v ∈ off N, good N u v →
      ∀ p : ℕ, p ≤ K → p.Prime → Odd p → ∀ r : ZMod p, r ≠ 0 →
      ∀ b : ℕ, (b:ZMod p) = -r → ∀ C : Finset ℕ, (∀ z ∈ C, (z:ZMod p) = r) →
      insert b C ⊆ safeRows N n u v → c*N ≤ (C.card:ℝ)*(level N)^6*root N →
      ∀ P Q : Finset ℕ, Print n (insert b C) P Q ((u:ℤ)-4*N) ((v:ℤ)-4*N) →
        Corona (minusT C) (-(b:ℤ)) (reach n (free n P Q)) p (-r) := by
  have hlim : Tendsto (fun N : ℕ => √(log N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1:ℕ), hlim.eventually_ge_atTop (log K),
    loss (c/2) (by positivity)] with N hN hl hloss
  intro n hn u hu v hv hg p hk hp ho r hr b hb C hC hs hsize P Q hpr
  refine ⟨hp,ho,neg_ne_zero.mpr hr,by simp [hb],?_,guardHole hn hN hp hk hl,?_⟩
  · intro x hx
    rw [guardImage] at hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    simp [hC z hz]
  intro t ht
  have hrow : C ⊆ rows N n u v := fun z hz => (mem_filter.mp (hs (mem_insert_of_mem hz))).1
  have ex (z : ℕ) (hz : z ∈ C) :
      ∃ e ∈ free n P Q, (e:ℤ) = n + (-(z:ℤ)+t) :=
    ht _ (by rw [guardImage]; exact mem_image_of_mem _ hz)
  have hpos : 0 < c*(N:ℝ) := by positivity
  have hne : C.Nonempty := by
    by_contra hn'
    rw [not_nonempty_iff_eq_empty.mp hn'] at hsize
    simp at hsize
    exact hpos.not_ge hsize
  obtain ⟨z,hz⟩ := hne
  obtain ⟨e,he,het⟩ := ex z hz
  have ha := (mem_filter.mp (mem_filter.mp (Finset.mem_sdiff.mp he).1).1).2.2
  have hz' := (mem_filter.mp (hrow hz)).1
  by_cases hf : -t ∈ form N n u v
  · exact guardForm hn hu hv hz' het ha hf (mem_insert_of_mem hz) hpr (Finset.mem_sdiff.mp he).2
  have hbd : |-t| ≤ 32*(N:ℤ) := by
    simp only [targ,cent,mem_Icc] at hn hz'
    rw [abs_le]
    omega
  have hweak (y : ℕ) (hy : y ∈ C) :
      √(level n) < log (((y:ℤ)+ -t).natAbs.minFac) := by
    obtain ⟨i,hi,hit⟩ := ex y hy
    obtain ⟨hai,hwi⟩ := mem_filter.mp (Finset.mem_sdiff.mp hi).1
    have hi' := (mem_filter.mp hai).2.2
    rw [show ((y:ℤ)+ -t).natAbs = n-i by omega]
    exact hwi
  have hle := (hloss n hn u hu v hv hg (-t) hbd hf).1 C hrow hweak
  linarith only [hle,hpos,hsize]

end Crown
