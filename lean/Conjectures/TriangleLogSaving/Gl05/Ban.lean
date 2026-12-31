import Conjectures.TriangleLogSaving.Gl05.Board
import Conjectures.TriangleLogSaving.Gc07

/- Uses tiphereth-a's Gc07 uniform sieve, building on kamyururi's Gf05. -/
open Finset Filter Real
open scoped Classical
namespace PeakGL

private theorem restList (v : V) :
    rest v = {1000*R v,-(1000*R v),100*R v,102*R v,104*R v,R v,
      -(100*R v),-(102*R v),-(104*R v),-R v} := by
  ext x
  simp [rest, S, arms, D, Fin.exists_fin_succ, or_assoc, eq_comm]

private theorem restSize {v : V} (hr : 0 < R v) : (rest v).card = 10 := by
  rw [restList]
  repeat rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega)]
  rfl

private theorem restBound {v : V} (hr : 0 < R v) {a : ℤ} (ha : a ∈ rest v) :
    -S v ≤ a ∧ a ≤ S v := by
  rw [restList] at ha
  simp only [mem_insert, mem_singleton] at ha
  unfold S
  omega

private theorem strongPos {N : ℕ} {z : ℤ} (h : (N:ℤ) ≤ 4*z) (hp : z.toNat.Prime) :
    DualSieve319.strong N z := by
  unfold DualSieve319.strong
  rw [show z.natAbs = z.toNat by omega]
  exact ⟨hp, by omega⟩

private theorem banStrong {N x : ℕ} {v : V} (g : RangeData N v)
    (hx : center N v x) {a : ℤ} (ha : a ∈ insert (-H v) (rest v)) :
    DualSieve319.strong N ((x:ℤ)+a) := by
  obtain ⟨⟨hl,hu⟩,_,_,hp,hq,hr,hs⟩ := hx
  have hh := g.hh
  have hS := g.ss
  rcases mem_insert.mp ha with rfl | ha
  · unfold DualSieve319.strong
    rw [show ((x:ℤ)+ -H v).natAbs = (H v - x).toNat by omega]
    exact ⟨hp, by omega⟩
  have hb := restBound g.ds ha
  apply strongPos (by omega)
  rcases mem_insert.mp ha with rfl | ha
  · exact hq
  rcases mem_insert.mp ha with rfl | ha
  · exact hr
  exact hs a ha

theorem ban (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ (v : V) (T : Finset ℕ), RangeData N v →
    (∀ x ∈ T, center N v x) → c*N ≤ T.card * (log N)^11 →
    ∀ b : ℤ, (∀ x ∈ T, 4*((x:ℤ)+b) ≥ N ∧ (x:ℤ)+b ≤ 2*N ∧
      ((x:ℤ)+b).toNat.Prime) → b ∈ rest v := by
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp hl
  filter_upwards [DualSieve319.uniform 12 0 (by decide) (1/2) (by norm_num),
    ht.eventually (eventually_gt_atTop (1/c)), hl.eventually (eventually_gt_atTop 0)]
    with N hU hg hL
  intro v T g hT hsize b hb
  by_contra hbr
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := g.big; omega)
  obtain ⟨p,hp⟩ : T.Nonempty := by
    by_contra! he
    rw [he] at hsize
    simp at hsize
    exact (not_le.mpr (mul_pos hc hN)) hsize
  have hh := g.hh
  have hS := g.ss
  have hpx := (hT p hp).1
  have hpb := (hb p hp).1
  have hpu := (hb p hp).2.1
  let A := insert b (insert (-H v) (rest v))
  have ha : -H v ∉ rest v := fun h => by
    have := restBound g.ds h
    omega
  have hcard : A.card = 12 := by
    unfold A
    rw [card_insert_of_notMem (by rw [mem_insert, not_or]; exact ⟨by omega, hbr⟩),
      card_insert_of_notMem ha, restSize g.ds]
  have hbound : ∀ a ∈ A, |a| ≤ 2*(N:ℤ) := by
    intro a h
    rw [abs_le]
    rcases mem_insert.mp h with rfl | h
    · omega
    rcases mem_insert.mp h with rfl | h
    · omega
    have := restBound g.ds h
    omega
  have hs : ∀ x ∈ T, ∀ a ∈ A, DualSieve319.strong N ((x:ℤ)+a) := by
    intro x hx a h
    rcases mem_insert.mp h with rfl | h
    · exact strongPos (hb x hx).1 (hb x hx).2.2
    exact banStrong g (hT x hx) h
  have hu := hU A A (Subset.refl _) hcard hcard hbound T fun x hx =>
    ⟨by have := (hT x hx).1; omega, fun a h => Or.inl (hs x hx a h), hs x hx⟩
  change 1/c < log N ^ (1/2:ℝ) at hg
  change 0 < log N at hL
  rw [show ((12:ℕ):ℝ)+((0:ℕ):ℝ)/2-1/2 = ((11:ℕ):ℝ)+1/2 by norm_num,
    Real.rpow_add hL, Real.rpow_natCast, ← mul_assoc] at hu
  have hgt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hg) hN
  have hle := (mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hL.le (1/2))).trans hu
  linarith

end PeakGL
