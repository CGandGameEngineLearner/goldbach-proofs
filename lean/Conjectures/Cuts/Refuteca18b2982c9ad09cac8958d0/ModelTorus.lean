import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Common

namespace TSModel
open TS

variable {R : Type} [Field R]

abbrev Weight := Fin 2 → ℤ

noncomputable def ch (t : Fin 2 → Rˣ) (a : Weight) := ∏ i, t i ^ a i

noncomputable def tab (t : Fin 2 → Rˣ) : M R := Matrix.diagonal fun i => (ch t (w i)).val

theorem ch_w (t : Fin 2 → Rˣ) (i : Fin 2) : ch t (w i) = t i := by
  fin_cases i <;> simp [ch,w,Fin.prod_univ_two]

theorem tab_eq (t : Fin 2 → Rˣ) : tab t = Matrix.diagonal (fun i => (t i).val) := by
  simp only [tab,ch_w]

theorem tor_exists (t : Fin 2 → Rˣ) : ∃ g : (M R)ˣ, g.val = tab t := by
  rw [tab_eq]
  exact ⟨⟨Matrix.diagonal (fun i => (t i).val), Matrix.diagonal (fun i => (t i).inv),
    by rw [Matrix.diagonal_mul_diagonal]; simp only [Units.val_inv,Matrix.diagonal_one],
    by rw [Matrix.diagonal_mul_diagonal]; simp only [Units.inv_val,Matrix.diagonal_one]⟩,rfl⟩

theorem central [Infinite R] (g : (M R)ˣ) (h : ∀ t : Fin 2 → Rˣ, Commute g.val (tab t)) :
    ∃ t, g.val = tab t := by
  classical
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset ({0,1} : Finset R)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs
  let u := Units.mk0 s hs.1
  have hu' : u.val ≠ 1 := hs.2
  have off (i j : Fin 2) (hne : i ≠ j) : g.val i j = 0 := by
    let t := fun s : Fin 2 => if s = i then u else 1
    have e := congrArg (fun A : M R => A i j) (h t).eq
    simp [tab_eq,Matrix.diagonal_mul,Matrix.mul_diagonal,t,hne.symm] at e
    by_contra ne
    exact hu' (mul_right_cancel₀ ne (e.symm.trans (one_mul _).symm))
  have hn (i : Fin 2) : g.val i i ≠ 0 := by
    intro he
    have hz (j : Fin 2) : g.val i j = 0 := by
      by_cases h' : i = j
      · rwa [← h']
      · exact off i j h'
    have hh := congrArg (fun A : M R => A i i) g.val_inv
    simpa [Matrix.mul_apply,hz] using hh
  refine ⟨fun i => Units.mk0 (g.val i i) (hn i),?_⟩
  rw [tab_eq]
  ext i j
  by_cases he : i = j
  · simp [he]
  · simp [he,off i j he]

theorem zpow_triv [Infinite R] (z : ℤ) (h : ∀ u : Rˣ, u^z = 1) : z = 0 := by
  have he (u : Rˣ) : u ^ z.natAbs = 1 := by
    rcases z with n | n
    · exact_mod_cast h u
    · have hh := h u
      rw [zpow_negSucc,inv_eq_one] at hh
      exact hh
  have hp : (Polynomial.X : Polynomial R) ^ (z.natAbs+1) = Polynomial.X := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_pow,Polynomial.eval_X,pow_succ]
    by_cases hx : x = 0
    · simp [hx]
    · have hh : x ^ z.natAbs = 1 := by
        simpa using congrArg Units.val (he (Units.mk0 x hx))
      rw [hh,one_mul]
  have hn := congrArg Polynomial.natDegree hp
  rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_X] at hn
  omega

theorem reflection_sum [Infinite R] (g : (M R)ˣ) (a b : Weight) (ha : a = d ∨ a = -d)
    (h : ∀ t, g.val * tab t * g.inv = tab (fun i => t i / ch t a ^ b i)) :
    b 0 + b 1 = 0 := by
  apply zpow_triv (R := R)
  intro u
  have hex : ∃ t : Fin 2 → Rˣ, ch t a = u := by
    rcases ha with rfl|rfl
    · exact ⟨![u,1],by simp [ch,d,Fin.prod_univ_two]⟩
    · exact ⟨![1,u],by simp [ch,d,Fin.prod_univ_two]⟩
  obtain ⟨t,ht⟩ := hex
  have hdet : (tab t).det = (tab (fun i => t i / ch t a ^ b i)).det := by
    rw [← h,Matrix.det_mul,Matrix.det_mul,mul_comm g.val.det,mul_assoc,
      ← Matrix.det_mul,g.val_inv,Matrix.det_one,mul_one]
  simp only [tab_eq,Matrix.det_diagonal,Fin.prod_univ_two,ht] at hdet
  have he : t 0 * t 1 = t 0 / (u ^ b 0) * (t 1 / (u ^ b 1)) := Units.ext hdet
  rw [div_mul_div_comm,← zpow_add] at he
  rw [div_eq_mul_inv] at he
  exact inv_eq_one.mp (mul_left_cancel (he.symm.trans (mul_one _).symm))

end TSModel
