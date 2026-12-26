import Conjectures.TriangleLogSaving.Ow05.Clash

namespace F.Cup.PB06
open Finset

-- For each of the two original rows, test that both sides of every added
-- row contain a point in it. This allows either orientation of an Axis.
private def meets (u v : ℕ) (b : Bool) : Bool :=
  (full &&& u &&& Collision.sectionBit v b) != 0

private def apart (u v : ℕ) : Bool := meets u v true && meets u v false

private theorem meets_point {u v : ℕ} {b : Bool} (h : meets u v b = true) :
    ∃ x ∈ paint u, decide (x ∈ paint v) = b := by
  have hn : full &&& u &&& Collision.sectionBit v b ≠ 0 := by
    simpa [meets] using h
  obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero hn
  simp only [Nat.testBit_and, Bool.and_eq_true] at hx
  have hd : x ∈ D := by
    simpa only [D, mem_range, full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hx.1.1
  exact ⟨x, mem_filter.mpr ⟨hd,hx.1.2⟩, (Collision.bit_part v x b hd).mp hx.2⟩

private theorem apart_ne {u v : ℕ} (h : apart u v = true) :
    paint u ≠ paint v ∧ paint u ≠ D \ paint v := by
  rw [apart, Bool.and_eq_true] at h
  obtain ⟨ht,hf⟩ := h
  obtain ⟨x,hx,hxv⟩ := meets_point ht
  obtain ⟨y,hy,hyv⟩ := meets_point hf
  exact ⟨fun e => of_decide_eq_false hyv (e ▸ hy),
    fun e => (mem_sdiff.mp (e ▸ hx : x ∈ D \ paint v)).2 (of_decide_eq_true hxv)⟩

private theorem axis_ne {u i : ℕ} {X : Finset ℕ} (h : apart u (extra i) = true)
    (hx : Axis X i) : paint u ≠ X := by
  rcases hx.2 with rfl | rfl
  · exact (apart_ne h).1
  · exact (apart_ne h).2

-- The 31 witnesses use only four original row indices. The two masks
-- describe the occupied corners on opposite sides of the new row.
private def rowA (j : ℕ) : ℕ := if j = 2643 then 6 else 2
private def rowB (j : ℕ) : ℕ := if j = 2655 then 13 else 12
private def maskP (j : ℕ) : ℕ :=
  if j = 2643 then 53 else if j = 2655 then 83 else if j % 2 = 0 then 25 else 23
private def maskN (j : ℕ) : ℕ :=
  if j = 2643 then 93 else if j = 2655 then 59 else 159

private def checkRows (j : ℕ) : Bool :=
  Collision.witness (rowA j) (rowB j) 2672 j (maskP j) (maskN j) &&
  (apart (code (rowA j)) (code (rowB j)) &&
  (apart (code (rowA j)) (extra 2672) &&
  (apart (code (rowA j)) (extra j) &&
  (apart (code (rowB j)) (extra 2672) &&
   apart (code (rowB j)) (extra j)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem all_checked :
    (List.range 31).all (fun k => checkRows (2640 + k)) = true := by decide +kernel

theorem clash_block {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
    (ha : Encodes H a) (hf : free (B ∪ H))
    (h2672 : 2672 ∈ H.image a) {j : ℕ} (hj : j ∈ H.image a)
    (hl : 2640 ≤ j) (hu : j ≤ 2670) : False := by
  classical
  have hc : checkRows j = true := by
    have q := List.all_eq_true.mp all_checked (j - 2640) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_of_le hl] using q
  simp only [checkRows, Bool.and_eq_true] at hc
  obtain ⟨hw,hab,hax,hay,hbx,hby⟩ := hc
  obtain ⟨haB,hbB,_,hij,m,hm,hy0,ha0,hb0,hx0⟩ := Collision.balanced hw
  obtain ⟨X,hX,eX⟩ := mem_image.mp h2672
  obtain ⟨Y,hY,eY⟩ := mem_image.mp hj
  have ax : Axis X 2672 := eX ▸ ha.2 X hX
  have ay : Axis Y j := eY ▸ ha.2 Y hY
  have hXY : X ≠ Y := fun eq => hij (eX.symm.trans ((congrArg a eq).trans eY))
  have hA : r (rowA j) ∈ B := mem_image_of_mem r haB
  have hB : r (rowB j) ∈ B := mem_image_of_mem r hbB
  have he : r (rowA j) ≠ r (rowB j) := (apart_ne hab).1
  have hax' : r (rowA j) ≠ X := axis_ne hax ax
  have hay' : r (rowA j) ≠ Y := axis_ne hay ay
  have hbx' : r (rowB j) ≠ X := axis_ne hbx ax
  have hby' : r (rowB j) ≠ Y := axis_ne hby ay
  let T : Finset (Finset ℕ) := {r (rowA j), r (rowB j), X, Y}
  have ht : T ∈ (B ∪ H).powersetCard 4 := by
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro C hC
      simp only [T,mem_insert,mem_singleton] at hC
      rcases hC with rfl | rfl | rfl | rfl
      · exact mem_union_left _ hA
      · exact mem_union_left _ hB
      · exact mem_union_right _ hX
      · exact mem_union_right _ hY
    · simp [T, he, hax', hay', hbx', hby', hXY]
  apply (eq_empty_iff_forall_notMem.mp hf) T
  refine mem_filter.mpr ⟨ht, m, hm, ?_⟩
  intro C hC
  simp only [T,mem_insert,mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact ha0
  · exact hb0
  · exact (flip_at ax m).mpr hx0
  · exact (flip_at ay m).mpr hy0

end F.Cup.PB06
