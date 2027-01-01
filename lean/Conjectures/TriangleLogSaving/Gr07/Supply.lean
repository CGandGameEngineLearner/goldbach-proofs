import Conjectures.TriangleLogSaving.Gr07.Ready
import Conjectures.TriangleLogSaving.Gr07.Quant
import Conjectures.TriangleLogSaving.Gr07.ChooseRows

-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace OrbitH

open scoped Topology

open Crown
-- The disjoint choice uses our GQ03 argument with four different sizes.
theorem supply (k : ℕ) (hk : 0 < k) :
    ∃ a : ℝ, 0 < a ∧ ∀ N₀ : ℕ, ∃ N m : ℕ, ∃ v : V, ∃ U : USet, ∃ t : Picks,
      N₀ ≤ N ∧ v.k = k ∧ Ready N m v U t ∧ a*N ≤ m * rate N := by
  obtain ⟨c,hc,hT⟩ := petals k hk
  refine ⟨c/8000000,by positivity,?_⟩
  intro N₀
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((quant c hc).and
    ((ban c hc).and (ban (c/8000000) (by positivity))))
  obtain ⟨N,h,r,hn,frame,rows⟩ := hT (N₀+K+2000)
  choose T good bound using rows
  let v := unit k h r
  have rangeV : RangeData N v := ran hk (by omega) frame
  obtain ⟨⟨m,hm,hsize,hlo,haux⟩,hban,hcov⟩ := hK N (by omega)
  let Y (j : Fin 9) := if hj : j.val < 4 then
    (T j).filter (exactRow v ⟨j.val,hj⟩) else T j
  have first (i : Fin 4) : Y (slot i) = (T (slot i)).filter (exactRow v i) := by
    simp only [Y,dite_eq_left (show (slot i).val < 4 from i.isLt)]
    rfl
  have hsub (j : Fin 9) : 200000*(if j.val < 4 then m else 1) ≤ (Y j).card := by
    have h' := bound j
    by_cases hj : j.val < 4
    · rw [ite_eq_left hj,ite_eq_left hj] at h'
      have card := hlo _ (by simpa only [rate,mul_assoc] using h' :
        c*N ≤ (T j).card * rate N)
      let i : Fin 4 := ⟨j.val,hj⟩
      have ht : ∀ x ∈ T j, apt N v i x := fun x hx =>
        baseRow (i:=i) (h:=h) (r:=r) (good _ x hx)
      have hb := (hban v i (T j) rangeV ht h').1
      rw [ite_eq_left hj,show j = slot i from rfl,first]
      change 200000*(m) ≤ ((T j).filter (exactRow v i)).card
      omega
    · rw [ite_eq_right hj,ite_eq_right hj,pow_zero,mul_one] at h'
      simp only [ite_eq_right hj,Y,dite_eq_right hj,Nat.mul_one]
      exact haux _ h'
  obtain ⟨G,t,hu,hu',dis,hy,hinj,apart,space⟩ :=
    chooseRows (m) (by omega) Y (keys v) (keyCap v) hsub
  have room (i : Fin 4) : amount m i ≤ (G i).card := by
    rw [hu' i]
    fin_cases i <;> norm_num [amount]
  choose U sub sizeU using fun i => exists_subset_card_eq (room i)
  have sub' : univ.biUnion U ⊆ univ.biUnion G := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,hi,sub i hx⟩
  have ss := union_subset_union sub' (Subset.refl (univ.image t))
  have udry : Dry N m v U t :=
    ⟨rangeV,hm,sizeU,fun i j e => (dis i j e).mono (sub i) (sub j),hinj,apart.mono_left sub',
      fun x hx y hy => space x (ss hx) y (ss hy)⟩
  have base (i : Fin 4) (x : ℕ) (hx : x ∈ U i) :
      rowOK N v r (slot i) x ∧ exactRow v i x := by
    have hq : x ∈ Y (slot i) := hu i (sub i hx)
    rw [first,mem_filter] at hq
    exact ⟨good _ x hq.1,hq.2⟩
  refine ⟨N,m,v,U,t,by omega,rfl,?_,hsize⟩
  apply ready frame udry base
  · intro i
    have hi := hy i
    simp only [Y,dite_eq_right (show ¬ (Fin.natAdd 4 i).val < 4 by simp [Fin.natAdd])] at hi
    exact good _ _ hi
  apply (hcov v 0 (U 0) rangeV (fun x hx => baseRow (base 0 x hx).1) ?_).2
  rw [sizeU, mul_assoc _ (_^7)]
  exact hsize.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (show m ≤ amount m 0 by simp [amount])) (by unfold rate; positivity))

end OrbitH
