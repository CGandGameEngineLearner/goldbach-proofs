import RowReduction

open Real GoldbachEnergy
noncomputable section
namespace GoldbachBoxes

/-- A certificate may pick the cheapest grid independently on each rectangle. -/
def Box.withMesh (s : Slab) (r : Box) (m : ℕ) : Prop :=
  0 < m ∧ 0 < r.q0 ∧ 0 < r.radius ∧ r.radius ≤ 9 ∧ 0 < r.width ∧ r.width ≤ 18 ∧
  rectAmount s.a s.b s.allowance (r.q0:ℝ) r.q1 m ((r.radius:ℝ)/m) r.width
    ((r.lo:ℝ)/2^32) ((r.hi:ℝ)/2^32) ≤ 0.315

theorem slab_of_meshes (s : Slab) (mesh : ℕ → ℕ)
    (num : ∀ i, i<s.rows.size → Box.withMesh s (s.rows[i]!) (mesh i)) : s.ScalarProof := by
  intro N hn hs q hq δ i hi box
  let r := s.rows[i]!
  let m := mesh i
  obtain ⟨hm,hq0,hA,hA9,hW,hW18,amount⟩ := num i hi
  obtain ⟨hqlo,hqhi,htlo,hthi⟩ := box
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ha : (0:ℝ) < r.radius := by exact_mod_cast hA
  have hh : 0 < (r.radius:ℝ)/m := div_pos ha hm'
  have h9 : (m:ℝ)*((r.radius:ℝ)/m) ≤ 9 := by
    rw [show (m:ℝ)*((r.radius:ℝ)/m)=(r.radius:ℝ) by field_simp]
    exact_mod_cast hA9
  have hw : (0:ℝ) < r.width ∧ (r.width:ℝ) ≤ 18 := ⟨by exact_mod_cast hW,by exact_mod_cast hW18⟩
  letI : NeZero r.q1 := ⟨(hq.trans_le hqhi).ne'⟩
  apply minor_on_rectangle (m:=m) (by linarith : 1<N) hs.1 hs.2.1 (constant_of_order s hn hs)
    hq ⟨by exact_mod_cast hq0,by exact_mod_cast hqlo⟩ hqhi _ (by positivity) hm hh h9 hw _ _ amount
  · exact ⟨(div_le_iff₀ (by norm_num)).mpr htlo,(le_div_iff₀ (by norm_num)).mpr hthi⟩
  · exact top_nonneg_on_box _ _ hh.le h9 hw (by positivity) (by positivity)
  · exact top_nonneg_on_box _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms slab_of_meshes
end GoldbachBoxes
