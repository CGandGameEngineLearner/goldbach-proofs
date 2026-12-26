import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.LinesSolv

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceCore.LCfg

def gap (i j : ℕ) : ℤ := (mh i - mh j) * (mh i - 25 * mh j)

lemma no25 (i j : ℕ) : mh i ≠ 25 * mh j := by
  intro h
  have ha : ¬ (5:ℤ) ∣ mh i := by
    intro e
    have ha : Prime (5:ℤ) := by norm_num
    have := ha.dvd_of_dvd_pow (show (5:ℤ) ∣ 4^(i+1) from e)
    norm_num at this
  exact ha (by rw [h]; exact dvd_mul_of_dvd_left (by norm_num) _)

lemma gap_ne {i j : ℕ} (h : i ≠ j) : gap i j ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (fun e => h (mh_inj e))) (sub_ne_zero.mpr (no25 _ _))
-- Adapted from SurfaceCore.read_op. Both auxiliary points have nonzero second coordinate.
open Polynomial in
theorem read2 (d : ℕ) (q : P3) (hq : q.totalDegree ≤ d + 2) (J : Finset ℕ) (hJ : J.card = d)
    (j : ℕ) (hj : j ∈ J)
    (hz0 : MvPolynomial.eval ![2 * mh j, mh j ^ 2, 1] q = 0)
    (hz1 : MvPolynomial.eval ![26 * mh j, (5 * mh j) ^ 2, 1] q = 0)
    (hz : ∀ h ∈ J, h ≠ j → MvPolynomial.eval (ipt j h) q = 0) :
    ∃ a b : ℤ, ∀ i, MvPolynomial.eval (ipt i j) q =
      gap i j * (∏ h ∈ J.erase j, (mh i - mh h)) * (a * (mh i + mh j) + b) := by
  set rs := 2 * mh j :: 26 * mh j :: (J.erase j).toList.map (fun h => mh j + mh h)
  have hnd : rs.Nodup := by
    have hpos := mh_pos j
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩
    · simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_erase]
      rintro (h | ⟨h,⟨hne,-⟩,he⟩)
      · linarith
      · exact hne (mh_inj (by linarith))
    · simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]
      intro h _ e; exact no25 h j (by linarith)
    · exact List.Nodup.map (fun a b hab => mh_inj (by linarith)) (Finset.nodup_toList _)
  have hlen : rs.length = d + 1 := by
    simp only [rs, List.length_cons, List.length_map, Finset.length_toList]
    rw [Finset.card_erase_of_mem hj, hJ]
    have : 0 < d := by rw [← hJ]; exact Finset.card_pos.mpr ⟨j, hj⟩
    omega
  obtain ⟨g, hg, hfg⟩ := factor_roots (restr (mh j) q) rs hnd (by
      intro r hr
      simp only [rs, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_erase] at hr
      rcases hr with rfl | rfl | ⟨h, ⟨hne, hh⟩, rfl⟩
      · rw [restr_eval]
        convert hz0 using 3; funext k; fin_cases k <;> simp; ring
      · rw [restr_eval]
        convert hz1 using 3; funext k; fin_cases k <;> simp; ring
      · rw [restr_ipt, show ipt h j = ipt j h by simp [ipt, add_comm, mul_comm]]
        exact hz h hh hne)
    1 (by have := restr_natDegree (mh j) q (d + 2) hq; omega)
  refine ⟨g.coeff 1, g.coeff 0, fun i => ?_⟩
  rw [← restr_ipt j i, hfg]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hg]
  simp only [rs, List.map_cons, List.prod_cons, eval_mul, eval_add, eval_C, eval_X, eval_sub]
  rw [← list_map_toList, list_prod_eval]
  rw [Finset.prod_congr rfl (fun h _ => show mh j + mh i - (mh j + mh h) = mh i - mh h by ring)]
  unfold gap; ring

variable (C : LCfg)
def den (r : ℤ) (i j : ℕ) : ℚ := C.Bs * (r * mh j * gap i j : ℤ) * C.ps j * C.ps' i j
def gates (r : ℤ) (u : Fin C.gs.length) : List Test :=
  let g := C.gs.get u
  let j := C.opl u
  let w1 := g.i1.val
  let w2 := g.i2.val
  let w3 := g.i3.val
  [mkT (mh w1 + mh j) (bb w1 j) g.f1 (C.Kp w1 j) (mh w2 - mh w3) (den C r w1 j),
   mkT (mh w2 + mh j) (bb w2 j) g.f2 (C.Kp w2 j) (mh w3 - mh w1) (den C r w2 j),
   mkT (mh w3 + mh j) (bb w3 j) g.f3 (C.Kp w3 j) (mh w1 - mh w2) (den C r w3 j)]


def two : List Test := C.J.toList.flatMap fun j =>
  [⟨2 * mh j,mh j,false,0,1,0,0⟩, ⟨26 * mh j,5 * mh j,false,0,1,0,0⟩]
def trials (r : ℤ) : List Test := C.tP ++ two C ++ C.tQ ++
  (List.finRange C.gs.length).flatMap (gates C r) ++ [C.tPin]

end
end SFP
