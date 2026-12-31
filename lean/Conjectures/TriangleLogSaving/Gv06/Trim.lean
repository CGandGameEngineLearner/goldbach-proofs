import Conjectures.TriangleLogSaving.Gv06.Alone
import Conjectures.TriangleLogSaving.Gv06.Setup

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG
open CellP

private theorem pay {N b m Q d : ℕ} {δ : ℝ}
    (h : Frame N b m Q) (hp : 0 < δ) (ht : Thin N δ)
    (hd : step b m d) (D : Finset ℕ) (hs : ∀ i, i ∈ D ↔ step b m i)
    (hc : (D.card:ℝ) ≤ tau N) :
    (((D.erase d).biUnion (triple N d)).card:ℝ) * tau N ^ 3 ≤ δ * N := by
  have ht0 := frame_t h
  have hb := h.bn
  have hn := h.lo
  obtain ⟨hd1,hd2,_⟩ := hd
  apply le_of_mul_le_mul_right _ ht0
  rw [mul_assoc, ← pow_succ]
  calc
    _ ≤ (↑(∑ i ∈ D.erase d, (triple N d i).card) : ℝ) * tau N ^ 4 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)
    _ = ∑ i ∈ D.erase d, ((triple N d i).card:ℝ) * tau N ^ 4 := by
      rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ _i ∈ D.erase d, δ * N := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      obtain ⟨hi1,hi2,_⟩ := (hs i).mp hi
      exact ht d i (by omega) (by omega) (by omega) (by omega) hne.symm
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((Nat.cast_le.mpr (card_le_card (erase_subset d D))).trans hc) (by positivity)

theorem thin_out {N b m Q d : ℕ} {δ : ℝ} {Z : Finset Row}
    (h : Frame N b m Q) (hp : 0 < δ) (hf : Few N δ) (ht : Thin N δ)
    (hd : step b m d) (hz : Large N b m Q d Z) :
    ∃ R : Finset Row, Trim N b m Q d R ∧
     ((Z.card:ℝ)-R.card) * tau N ^ 3 ≤ 3 * δ * N := by
  obtain ⟨D,hs,_,hc⟩ := steps h
  let P := pair N (-(d:ℤ))
  let T := (D.erase d).biUnion (triple N d)
  let U := Z.filter (fun e => e.u ∈ P ∪ T)
  let V := Z.filter (fun e => e.y ∈ P)
  let R := Z \ (U ∪ V)
  have hsub : R ⊆ Z := sdiff_subset
  have hb := h.bn
  have hn := h.lo
  have hd1 := hd.1
  have hd2 := hd.2.1
  refine ⟨R,⟨?_,hz.2.1.mono (show (R : Set Row) ⊆ Z from hsub),
    hz.2.2.mono (show (R : Set Row) ⊆ Z from hsub)⟩,?_⟩
  · intro e he
    obtain ⟨hez,hbad⟩ := mem_sdiff.mp he
    obtain ⟨ed,es,u1,u2,y1,y2,eq,ne,pu,py,ou,oy,su,sy⟩ := hz.1 e hez
    have nu : e.u ∉ P ∪ T := fun hu => hbad
      (mem_union_left _ (mem_filter.mpr ⟨hez,hu⟩))
    have ny : e.y ∉ P := fun hy => hbad
      (mem_union_right _ (mem_filter.mpr ⟨hez,hy⟩))
    refine ⟨ed,⟨es,u1,u2,y1,y2,eq,ne,pu,py,ou,oy,su,sy,?_,?_⟩,?_⟩
    · intro hu
      apply nu
      exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hu,
        e.u-e.d,mem_Icc.mpr ⟨by omega,by omega⟩,pu,by omega⟩)
    · intro hy
      apply ny
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,py,
        e.y-e.d,mem_Icc.mpr ⟨by omega,by omega⟩,hy,by omega⟩
    · intro i hi hne hi'
      have hi2 := hi.2.1
      apply nu
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_erase.mpr ⟨hne.symm,(hs i).mpr hi⟩,mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega,by omega⟩,ou,by omega,by omega,ed ▸ pu,hi',su⟩⟩)
  · have hu : U.card ≤ (P ∪ T).card := by
      exact card_le_card_of_injOn Row.u (fun _ he => (mem_filter.mp he).2)
        (hz.2.1.mono (fun _ he => (mem_filter.mp he).1))
    have hv : V.card ≤ P.card := by
      exact card_le_card_of_injOn Row.y (fun _ he => (mem_filter.mp he).2)
        (hz.2.2.mono (fun _ he => (mem_filter.mp he).1))
    have hR : Z.card ≤ R.card + (P.card + T.card + P.card) := by
      have hR' : Z.card - (U ∪ V).card ≤ R.card := le_card_sdiff _ _
      have := card_union_le U V
      have := card_union_le P T
      omega
    have hP : (P.card:ℝ) * tau N^3 ≤ δ*N :=
      hf (-(d:ℤ)) (by omega) (by omega)
    have hT : (T.card:ℝ) * tau N^3 ≤ δ*N := pay h hp ht hd D hs hc
    have ht0 := frame_t h
    have hc' : (Z.card:ℝ) - R.card ≤ (P.card:ℝ) + T.card + P.card :=
      sub_le_iff_le_add'.mpr (by exact_mod_cast hR)
    exact (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ tau N^3)).trans (by
      linarith only [hP,hT])

end PairG
