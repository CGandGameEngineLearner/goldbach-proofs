import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LinesDefs

/-!
Readings on the lines (direction (1) of Lemma lines24).

* `read_wire` : a form of degree `≤ d` vanishing at the intersections of line `i` with the
  other lines of `range (d+1)` is, along line `i`, a constant times the product of these factors.
* `read_op` : a form of degree `≤ d+1` vanishing on `d+2` points of `v = 0` and at the
  intersections of line `j` with the other lines of `J` (`|J| = d`) is, along line `j`,
  `(t - m_j) Π (t - m_j - m_h)` times an affine function of `t`.
-/

namespace SurfaceCore

open Polynomial

noncomputable section

theorem restr_ipt (i j : ℕ) (p : P3) :
    (restr (mh i) p).eval (mh i + mh j) = MvPolynomial.eval (ipt j i) p := by
  rw [restr_eval]; congr 1; congr 1; funext k; fin_cases k <;> simp [ipt] <;> ring

theorem list_prod_eval (s : Finset ℕ) (f : ℕ → ℤ) (t : ℤ) :
    ((s.toList.map (fun h => X - C (f h))).prod).eval t = ∏ h ∈ s, (t - f h) := by
  rw [Polynomial.eval_list_prod, List.map_map]
  rw [← Finset.prod_map_toList]
  simp [Function.comp_def]

theorem list_map_toList (s : Finset ℕ) (f : ℕ → ℤ) :
    s.toList.map (fun h => X - C (f h)) = (s.toList.map f).map (fun r => X - C r) := by
  simp [List.map_map, Function.comp_def]

theorem read_wire (d : ℕ) (p : P3) (hp : p.totalDegree ≤ d) (i : ℕ) (hi : i ≤ d)
    (hz : ∀ h ≤ d, h ≠ i → MvPolynomial.eval (ipt i h) p = 0) :
    ∃ c : ℤ, ∀ j, MvPolynomial.eval (ipt i j) p =
      c * ∏ h ∈ (Finset.range (d + 1)).erase i, (mh j - mh h) := by
  set s := (Finset.range (d + 1)).erase i
  set rs := s.toList.map (fun h => mh i + mh h)
  have hnd : rs.Nodup := by
    refine List.Nodup.map (fun a b hab => mh_inj (by linarith)) (Finset.nodup_toList s)
  have hlen : rs.length = d := by
    simp only [rs, List.length_map, Finset.length_toList, s]
    rw [Finset.card_erase_of_mem (by simp; omega)]; simp
  obtain ⟨g, hg, hfg⟩ := factor_roots (restr (mh i) p) rs hnd (by
      intro r hr
      simp only [rs, List.mem_map, Finset.mem_toList, s, Finset.mem_erase, Finset.mem_range] at hr
      obtain ⟨h, ⟨hne, hh⟩, rfl⟩ := hr
      rw [restr_ipt]
      have := hz h (by omega) hne
      rwa [show ipt h i = ipt i h by simp [ipt, add_comm, mul_comm]])
    0 (by have := restr_natDegree (mh i) p d hp; omega)
  refine ⟨g.coeff 0, fun j => ?_⟩
  rw [show ipt i j = ipt j i by simp [ipt, add_comm, mul_comm], ← restr_ipt i j, hfg]
  conv_lhs => rw [eq_C_of_natDegree_le_zero hg]
  rw [eval_mul, eval_C]
  simp only [rs]
  rw [← list_map_toList, list_prod_eval, mul_comm,
    Finset.prod_congr rfl (fun h _ => show mh i + mh j - (mh i + mh h) = mh j - mh h by ring)]

theorem read_op (d : ℕ) (q : P3) (hq : q.totalDegree ≤ d + 1) (J : Finset ℕ) (hJ : J.card = d)
    (j : ℕ) (hj : j ∈ J)
    (hz0 : ∀ l < d + 2, MvPolynomial.eval ![3 * (l : ℤ) + 2, 0, 1] q = 0)
    (hz : ∀ h ∈ J, h ≠ j → MvPolynomial.eval (ipt j h) q = 0) :
    ∃ a b : ℤ, ∀ i, MvPolynomial.eval (ipt i j) q =
      mh i * (∏ h ∈ J.erase j, (mh i - mh h)) * (a * (mh i + mh j) + b) := by
  -- the line v = 0
  have hv0 : restr 0 q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun l : Fin (d + 2) => 3 * (l : ℤ) + 2)
      (fun a b hab => by simp at hab; exact Fin.ext (by omega)) (fun l => ?_) ?_
    · rw [restr_eval]
      have := hz0 l l.isLt
      convert this using 3; funext k; fin_cases k <;> simp
    · have := restr_natDegree 0 q (d + 1) hq; simp; omega
  have hzero : MvPolynomial.eval ![mh j, 0, 1] q = 0 := by
    have := congrArg (Polynomial.eval (mh j)) hv0
    rw [restr_eval] at this
    simpa using this
  set rs := mh j :: (J.erase j).toList.map (fun h => mh j + mh h)
  have hnd : rs.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]
      intro h _ e; have := mh_pos h; linarith
    · exact List.Nodup.map (fun a b hab => mh_inj (by linarith)) (Finset.nodup_toList _)
  have hlen : rs.length = d := by
    simp only [rs, List.length_cons, List.length_map, Finset.length_toList]
    rw [Finset.card_erase_of_mem hj, hJ]
    have : 0 < d := by rw [← hJ]; exact Finset.card_pos.mpr ⟨j, hj⟩
    omega
  obtain ⟨g, hg, hfg⟩ := factor_roots (restr (mh j) q) rs hnd (by
      intro r hr
      simp only [rs, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_erase] at hr
      rcases hr with rfl | ⟨h, ⟨hne, hh⟩, rfl⟩
      · rw [restr_eval]
        convert hzero using 3; funext k; fin_cases k <;> simp; ring
      · rw [restr_ipt, show ipt h j = ipt j h by simp [ipt, add_comm, mul_comm]]
        exact hz h hh hne)
    1 (by have := restr_natDegree (mh j) q (d + 1) hq; omega)
  refine ⟨g.coeff 1, g.coeff 0, fun i => ?_⟩
  rw [← restr_ipt j i, hfg]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hg]
  simp only [rs, List.map_cons, List.prod_cons, eval_mul, eval_add, eval_C, eval_X, eval_sub]
  rw [← list_map_toList, list_prod_eval]
  rw [Finset.prod_congr rfl (fun h _ => show mh j + mh i - (mh j + mh h) = mh i - mh h by ring)]
  ring

end

end SurfaceCore
