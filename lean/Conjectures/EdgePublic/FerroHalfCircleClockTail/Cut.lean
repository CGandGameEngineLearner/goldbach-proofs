import Conjectures.EdgePublic.FerroHalfCircleClockTail.Base

noncomputable section
namespace FTOD.HC
open Finset Equiv Filter Function
open scoped Classical Topology
variable {l D : ℕ} {β t q : ℝ}

def Tilt (a : X l → ℝ) (q : ℝ) (p : Path l D) :=
  Real.exp (q * ∑ x, a x * miss x (seen p))

def charge (t q : ℝ) (a : X l → ℝ) (p : Path l D) := Tilt a q p * weight t (net p)

lemma charge_pos (t q : ℝ) (a : X l → ℝ) (p : Path l D) :
    0 < charge t q a p := mul_pos (Real.exp_pos _) (weight_pos _ _)

lemma net_split (p : Path l D) (i : T D) :
    ∃ a b : Perm (X l), ∀ w, net (update p i w) = a * w.1 * b := by
  obtain ⟨r,s,h⟩ := List.append_of_mem (List.mem_finRange i)
  have hh := List.nodup_finRange (D+1)
  rw [h,List.nodup_append,List.nodup_cons] at hh
  have h1 : i ∉ r := fun hm => hh.2.2 i hm i (List.mem_cons_self ..) rfl
  have h2 := hh.2.1.1
  refine ⟨(r.map (fun j => (p j).1)).prod,(s.map (fun j => (p j).1)).prod,fun w => ?_⟩
  have eq (u : List (T D)) (hu : i ∉ u) :
      u.map (fun j => (update p i w j).1) = u.map (fun j => (p j).1) :=
    List.map_congr_left fun j hj => by rw [update_of_ne (show j ≠ i by rintro rfl; exact hu hj)]
  simp only [net,Clock.joined,h,List.map_append,List.map_cons,List.prod_append,List.prod_cons,
    eq r h1,eq s h2,update_self,mul_assoc]

lemma seen_set (p : Path l D) (i : Fin D) (w : W l) :
    seen (update p i.castSucc w) =
      w.2 ∪ (univ.erase i).biUnion (fun j : Fin D => (p j.castSucc).2) := by
  unfold seen
  conv_lhs => rw [← insert_erase (mem_univ i),biUnion_insert]
  rw [update_self]
  congr 1
  exact biUnion_congr rfl fun j hj => by rw [update_of_ne
    (show j.castSucc ≠ i.castSucc from fun he => (mem_erase.mp hj).1 (Fin.castSucc_injective _ he))]

lemma change_seen (p : Path l D) (i : Fin D) (a b : Perm (X l))
    (S : Finset (E l)) (e : E l) :
    seen (update p i.castSucc (a, insert e S)) =
      insert e (seen (update p i.castSucc (b,S))) := by
  rw [seen_set,seen_set,insert_union]

lemma tilt_change (a : X l → ℝ) (q : ℝ) (p r : Path l D) (e : E l)
    (h : seen p = insert e (seen r)) :
    Tilt a q p = Tilt a q r *
      Real.exp (q*(a e.1 * (miss e.1 (seen p)-miss e.1 (seen r)))) := by
  rw [Tilt,Tilt,← Real.exp_add,← mul_add]
  congr 2
  rw [← sub_eq_iff_eq_add',← sum_sub_distrib,Fintype.sum_eq_single e.1]
  · ring
  intro j hj
  have hne : (j,(0:Fin 3)) ≠ e := fun hh => hj (congrArg Prod.fst hh)
  simp [miss,h,hne]

lemma miss_unit (x : X l) (A : Finset (E l)) : miss x A ∈ Set.Icc (0:ℝ) 1 := by
  unfold miss;split <;> simp

lemma miss_diff (x : X l) (A B : Finset (E l)) : |miss x A - miss x B| ≤ 1 := by
  obtain ⟨u,v⟩ := miss_unit x A
  obtain ⟨w,z⟩ := miss_unit x B
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma charge_insert (p : Path l D) (i : Fin D) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hq : |q| ≤ 1) (t : ℝ) (A B : Perm (X l)) (S : Finset (E l)) (e : E l) :
    charge t q a (update p i.castSucc (A * tau l e * B,insert e S)) ≤
    6 * charge t q a (update p i.castSucc (A*B,S)) := by
  obtain ⟨u,v,hu⟩ := net_split p i.castSucc
  have hw : weight t (u * (A * tau l e * B) * v) ≤ 2 * weight t (u * (A*B) * v) := by
    let z := B * v
    have hh : u * (A * tau l e * B) * v =
        u * (A*B) * v * swap (z⁻¹ e.1) (z⁻¹ (FSM.tip e)) := by
      have hx : z * swap (z⁻¹ e.1) (z⁻¹ (FSM.tip e)) = tau l e * z := by
        rw [mul_swap_eq_swap_mul]
        simp [tau,FSM.tau]
      rw [show u * (A*B) * v = (u*A)*z by unfold z;group, mul_assoc (u*A),hx]
      unfold z
      group
    rw [hh]
    exact weight_swap_le _ _ _ _
  rw [charge,charge,hu,hu,tilt_change _ _ _ _ _ (change_seen p i (A * tau l e * B) (A*B) S e)]
  have he (C D : Finset (E l)) : Real.exp (q*(a e.1 * (miss e.1 C-miss e.1 D))) ≤ 3 := by
    refine (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)).trans (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (by positivity) hq).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (miss_diff _ _ _))
  have he' := mul_le_mul_of_nonneg_left hw (by unfold Tilt; positivity : (0:ℝ) ≤
    3 * Tilt a q (update p i.castSucc (A*B,S)))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he _ _) (show 0 ≤ Tilt a q (update p i.castSucc (A*B,S)) from (Real.exp_pos _).le))
    (weight_pos _ _).le).trans ?_
  dsimp only
  linarith only [he']

end FTOD.HC
