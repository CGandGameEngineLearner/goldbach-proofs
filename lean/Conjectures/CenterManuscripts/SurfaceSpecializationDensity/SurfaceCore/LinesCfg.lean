import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LinesTests

/-!
The configuration of Lemma lines24 for one circuit: lines, constants, and the test list.
-/

namespace SurfaceCore

open MvPolynomial

/-- A circuit with a degree bound. -/
structure LCfg where
  n : ℕ
  gs : List (Gate (Fin n))
  pin : Fin n
  d : ℕ
  hn : n ≤ d + 1
  hg : gs.length ≤ d
  hd : 1 ≤ d
  hdist : ∀ g ∈ gs, g.distinct

namespace LCfg

noncomputable section

variable (C : LCfg)

/-- Wire lines. -/
def R : Finset ℕ := Finset.range (C.d + 1)
/-- Operation lines. -/
def J : Finset ℕ := Finset.Ico (C.d + 1) (2 * C.d + 1)
/-- The auxiliary line for the pin. -/
def aux : ℕ := 2 * C.d + 1

/-- `2^(2k+1)`, `k = 2d+2`. -/
def Lc : ℤ := 2 ^ (2 * (2 * C.d + 2) + 1)
/-- Interpolation denominators. -/
def Dd : ℤ := ∏ x ∈ C.R, ∏ y ∈ C.R, if x = y then 1 else mh y - mh x
/-- `B* = L D`. -/
def Bs : ℤ := C.Lc * C.Dd

def om (i : ℕ) : ℤ := ∏ h ∈ C.R.erase i, (mh i - mh h)
def pi' (i j : ℕ) : ℤ := ∏ h ∈ C.R.erase i, (mh j - mh h)
def ps (j : ℕ) : ℤ := ∏ h ∈ C.J.erase j, (mh j - mh h)
def ps' (i j : ℕ) : ℤ := ∏ h ∈ C.J.erase j, (mh i - mh h)

def Kp (i j : ℕ) : ℚ := C.Bs * C.om i * C.pi' i j
def Kq (i j : ℕ) : ℚ := C.Bs * mh i * mh j * C.ps j * C.ps' i j

/-- Second coordinate root of `ipt i j`. -/
def bb (i j : ℕ) : ℤ := 2 ^ (i + 1) * 2 ^ (j + 1)

theorem pt_ipt (i j : ℕ) : (![mh i + mh j, bb i j ^ 2, 1] : Fin 3 → ℤ) = ipt i j := by
  rw [ipt_eq]; rfl

/-- Operation line of gate `u`. -/
def opl (u : ℕ) : ℕ := C.d + 1 + u

/-- The three gate tests. -/
def gTests (u : Fin C.gs.length) : List Test :=
  let g := C.gs.get u
  let j := C.opl u
  let w1 := g.i1.val
  let w2 := g.i2.val
  let w3 := g.i3.val
  [mkT (mh w1 + mh j) (bb w1 j) g.f1 (C.Kp w1 j) (mh w2 - mh w3) (C.Kq w1 j),
   mkT (mh w2 + mh j) (bb w2 j) g.f2 (C.Kp w2 j) (mh w3 - mh w1) (C.Kq w2 j),
   mkT (mh w3 + mh j) (bb w3 j) g.f3 (C.Kp w3 j) (mh w1 - mh w2) (C.Kq w3 j)]

def tP : List Test := ((C.R ×ˢ C.R).filter (fun p => p.1 ≠ p.2)).toList.map
  (fun p => ⟨mh p.1 + mh p.2, bb p.1 p.2, false, 1, 0, 0, 0⟩)
def tQ0 : List Test := (List.range (C.d + 2)).map (fun (l : ℕ) => (⟨3 * (l : ℤ) + 2, 0, false, 0, 1, 0, 0⟩ : Test))
def tQ : List Test := ((C.J ×ˢ C.J).filter (fun p => p.1 ≠ p.2)).toList.map
  (fun p => ⟨mh p.1 + mh p.2, bb p.1 p.2, false, 0, 1, 0, 0⟩)
def tG : List Test := (List.finRange C.gs.length).flatMap C.gTests
def tPin : Test :=
  ⟨mh C.pin.val + mh C.aux, bb C.pin.val C.aux, false, 1 / C.Kp C.pin.val C.aux, 0, 0, -1⟩

/-- All tests. -/
def tests : List Test := C.tP ++ C.tQ0 ++ C.tQ ++ C.tG ++ [C.tPin]

theorem tests_nonsq : ∀ τ ∈ C.tests, ¬ IsSquare τ.r := by
  intro τ hτ
  simp only [tests, List.mem_append, List.mem_singleton] at hτ
  rcases hτ with (((h | h) | h) | h) | rfl
  · simp only [tP, List.mem_map] at h
    obtain ⟨p, -, rfl⟩ := h
    exact not_square_mod3 _ (ipt_r_mod3 _ _)
  · simp only [tQ0, List.mem_map] at h
    obtain ⟨l, -, rfl⟩ := h
    exact not_square_mod3 _ (by simp only; omega)
  · simp only [tQ, List.mem_map] at h
    obtain ⟨p, -, rfl⟩ := h
    exact not_square_mod3 _ (ipt_r_mod3 _ _)
  · simp only [tG, List.mem_flatMap] at h
    obtain ⟨u, -, hu⟩ := h
    simp only [gTests, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;>
      (unfold mkT; split_ifs <;> exact not_square_mod3 _ (ipt_r_mod3 _ _))
  · exact not_square_mod3 _ (ipt_r_mod3 _ _)

/-! ## nonvanishing of constants -/

theorem mem_R {i : ℕ} : i ∈ C.R ↔ i ≤ C.d := by simp [R]; try omega
theorem mem_J {j : ℕ} : j ∈ C.J ↔ C.d + 1 ≤ j ∧ j ≤ 2 * C.d := by simp [J]; try omega
theorem J_card : C.J.card = C.d := by simp [J]; omega

theorem Lc_ne : C.Lc ≠ 0 := by unfold Lc; positivity
theorem Dd_ne : C.Dd ≠ 0 := by
  unfold Dd
  rw [Finset.prod_ne_zero_iff]; intro x _
  rw [Finset.prod_ne_zero_iff]; intro y _
  split_ifs with h
  · norm_num
  · intro e; exact h (mh_inj (by linarith)).symm
theorem Bs_ne : C.Bs ≠ 0 := mul_ne_zero C.Lc_ne C.Dd_ne
theorem om_ne (i : ℕ) : C.om i ≠ 0 := prod_mh_ne i _ (by simp) _ rfl
theorem pi_ne (i j : ℕ) (hj : j ∉ C.R) : C.pi' i j ≠ 0 :=
  prod_mh_ne j _ (fun h => hj (Finset.mem_of_mem_erase h)) _ rfl
theorem ps_ne (j : ℕ) : C.ps j ≠ 0 := prod_mh_ne j _ (by simp) _ rfl
theorem ps'_ne (i j : ℕ) (hi : i ∉ C.J) : C.ps' i j ≠ 0 :=
  prod_mh_ne i _ (fun h => hi (Finset.mem_of_mem_erase h)) _ rfl
theorem Kp_ne (i j : ℕ) (hj : j ∉ C.R) : C.Kp i j ≠ 0 := by
  unfold Kp
  have := C.Bs_ne; have := C.om_ne i; have := C.pi_ne i j hj
  positivity
theorem Kq_ne (i j : ℕ) (hi : i ∉ C.J) : C.Kq i j ≠ 0 := by
  unfold Kq
  have := C.Bs_ne; have := C.ps_ne j; have := C.ps'_ne i j hi
  have := mh_pos i; have := mh_pos j
  have : (mh i : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (mh_pos i))
  have : (mh j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (mh_pos j))
  positivity

end

end LCfg

end SurfaceCore
