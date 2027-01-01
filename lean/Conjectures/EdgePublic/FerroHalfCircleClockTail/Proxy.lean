import Conjectures.EdgePublic.FerroHalfCircleClockTail.Cut

noncomputable section
namespace FTOD.HC
open Filter Finset Equiv Function
open scoped Classical Topology
variable {l D : ℕ} {s q t β : ℝ}

lemma face_unit (hs : 0 ≤ s) (x : X l) (u v : Press.Col l) :
    face s x u v ∈ Set.Icc (0:ℝ) 1 := by
  unfold face
  split
  · exact ⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩
  split <;> simp

lemma proxy_unit (hs : 0 ≤ s) (x : X l) (u : Spins l D) :
    proxy s x u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun _ _ => (face_unit hs _ _ _).1,
    prod_le_one₀ (fun _ _ => (face_unit hs _ _ _).1) fun _ _ => (face_unit hs _ _ _).2⟩

def blockF (s : ℝ) (x : X l) (p : Path l D) (u : Spins l D) (S : Finset (Fin D)) (i : Fin D) :=
  if i ∈ S then miss x (p i.castSucc).2 else face s x (u i.castSucc) (u (i.castSucc+1))

def residue (s : ℝ) (x : X l) (S : Finset (Fin D)) (i : Fin D) (p : Path l D) (u : Spins l D) :=
  (miss x (p i.castSucc).2 - face s x (u i.castSucc) (u (i.castSucc+1))) *
    ∏ j ∈ univ.erase i, blockF s x p u S j

lemma residue_bound (hs : 0 ≤ s) (x : X l) (S : Finset (Fin D)) (i : Fin D)
    (p : Path l D) (u : Spins l D) :
    |residue s x S i p u| ≤
    |miss x (p i.castSucc).2 - face s x (u i.castSucc) (u (i.castSucc+1))| := by
  have h (j) : blockF s x p u S j ∈ Set.Icc (0:ℝ) 1 := by
    unfold blockF;split
    · exact miss_unit _ _
    exact face_unit hs _ _ _
  rw [residue,abs_mul,abs_of_nonneg (prod_nonneg (fun j _ => (h j).1))]
  exact mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (fun j _ => (h j).1) (fun j _ => (h j).2))

lemma residue_one (hs : 0 ≤ s) (x : X l) (S : Finset (Fin D)) (i : Fin D)
    (p : Path l D) (u : Spins l D) : |residue s x S i p u| ≤ 1 := by
  apply (residue_bound hs x S i p u).trans
  obtain ⟨a,b⟩ := miss_unit x (p i.castSucc).2
  obtain ⟨c,d⟩ := face_unit hs x (u i.castSucc) (u (i.castSucc+1))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma miss_all (x : X l) (p : Path l D) :
    ∏ i : Fin D, miss x (p i.castSucc).2 = miss x (seen p) := by
  by_cases h : (x,0) ∈ seen p
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    rw [prod_eq_zero (mem_univ i) (by simp [miss,hi]),miss,ite_eq_left h]
  rw [miss,ite_eq_right h]
  exact prod_eq_one fun i _ => ite_eq_right fun hi => h (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)

lemma blend_step {S : Finset (Fin D)} {i : Fin D} (hi : i ∉ S)
    (x : X l) (p : Path l D) (u : Spins l D) (s : ℝ) :
    (∏ j, blockF s x p u (insert i S) j) - (∏ j, blockF s x p u S j) =
      residue s x S i p u := by
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (blockF s x p u S) (mem_univ i)]
  have h : (∏ j ∈ univ.erase i, blockF s x p u (insert i S) j) =
      ∏ j ∈ univ.erase i, blockF s x p u S j :=
    prod_congr rfl fun j hj => by simp [blockF,(mem_erase.mp hj).1]
  rw [h,← sub_mul,residue]
  congr 1
  simp [blockF,hi]

lemma same_fiber (x : X l) {w : W l} (hx : w.1 x = x) (hy : w.1 (other x) = other x)
    (u v : Press.Col l) (h : u x = u (other x)) :
    v = u ∘ (tick (x,0) w).1 ↔ v = u ∘ w.1 := by
  suffices u ∘ (tick (x,0) w).1 = u ∘ w.1 by rw [this]
  funext z
  change u (w.1 (swap x (other x) z)) = u (w.1 z)
  by_cases h1 : z = x
  · rw [h1,swap_apply_left,hx,hy,h]
  by_cases h2 : z = other x
  · rw [h2,swap_apply_right,hx,hy,h]
  rw [swap_apply_of_ne_of_ne h1 h2]

def recost (a : X l → ℝ) (q t s : ℝ) (x : X l) (S : Finset (Fin D)) (i : Fin D)
    (p : Path l D) :=
  Tilt a q p * ∑ u, dye t p u * residue s x S i p u

lemma dye_pos (p : Path l D) (u : Spins l D) (t : ℝ) : 0 ≤ dye t p u :=
  ite_nonneg (Real.exp_pos _).le le_rfl

lemma recost_small {x : X l} (hs : 0 < s) (S : Finset (Fin D))
    (i : Fin D) (p : Path l D) (w : W l) (he : (x,0) ∉ w.2)
    (hf : w.1 x = x ∨ w.1 (other x) = other x) (u : Spins l D)
    (hu : valid (update p i.castSucc w) u) :
    |residue s x S i (update p i.castSucc w) u| ≤ s := by
  apply (residue_bound hs.le _ _ _ _ _).trans
  have hh := hu i.castSucc
  rw [update_self] at hh
  have hv : u i.castSucc x = u (i.castSucc+1) x ∨
      u i.castSucc (other x) = u (i.castSucc+1) (other x) := by
    rw [hh];rcases hf with h|h
    · left; simp [h]
    · right;simp [h]
  rw [update_self,miss,ite_eq_right he,face,ite_eq_right (not_and.mpr (fun h => not_not.mpr (hv.resolve_left h)))]
  split
  · have hh' : (1+s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [abs_of_nonneg (by linarith),sub_le_comm,← one_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg s]
  · simpa using hs.le

end FTOD.HC
