module

public import Mathlib

public section

/-!
# Highest-root arithmetic for the bad-characteristic cases

The integer calculations in §9 of J. Liu, *Global Langlands functoriality over
function fields*, liuxiv:2612.0205v1, Theorems 9.4 and 9.6.

Rows of a Cartan matrix index simple **coroots** and columns index simple
roots. The two arguments of `corootPair` are root and coroot coordinates,
respectively. The G₂ highest coroot has coordinates (1,2), whereas the
highest root has coordinates (3,2). The E₈ numbering follows p. 230.
-/

namespace Liuxiv.BadCharHighestRootMarks

abbrev RootVec (n : ℕ) := Fin n → ℤ

def rootHeight {n : ℕ} (v : (Fin n → ℤ)) : ℤ := ∑ i, v i

def corootPair {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (v w : (Fin n → ℤ)) : ℤ :=
  ∑ i, w i * (∑ j, C i j * v j)

def simpleRootPair {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (w : (Fin n → ℤ)) (j : Fin n) : ℤ :=
  ∑ i, w i * C i j

def SupportedIn {n : ℕ} (v : (Fin n → ℤ)) (J : Finset (Fin n)) : Prop :=
  ∀ i, i ∉ J → v i = 0

/-- Heights add in the root lattice. -/
theorem rootHeight_add {n : ℕ} (v u : (Fin n → ℤ)) :
    rootHeight (v + u) = rootHeight v + rootHeight u := by
  simp only [rootHeight, Pi.add_apply, Finset.sum_add_distrib]

theorem rootHeight_nonneg {n : ℕ} {v : (Fin n → ℤ)} (hv : ∀ i, 0 ≤ v i) : 0 ≤ rootHeight v := by
  exact Finset.sum_nonneg (fun i _ => hv i)

theorem corootPair_eq_sum_mul_simple {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (v w : (Fin n → ℤ)) :
    corootPair C v w = ∑ j, v j * simpleRootPair C w j := by
  unfold corootPair simpleRootPair
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem corootPair_nonneg_of_simple {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) {v w : (Fin n → ℤ)}
    (hv : ∀ j, 0 ≤ v j) (hw : ∀ j, 0 ≤ simpleRootPair C w j) : 0 ≤ corootPair C v w := by
  rw [corootPair_eq_sum_mul_simple]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (hw j)

/-- A nonzero nonnegative integral coordinate would contribute at least two. -/
theorem marks_dominate_force_zero {n : ℕ} (m r : (Fin n → ℤ)) (hm : ∀ i, 2 ≤ m i)
    (hr : ∀ i, 0 ≤ r i) (hs : (∑ i, m i * r i) ≤ 1) : ∀ i, r i = 0 := by
  intro i
  have h : m i * r i ≤ ∑ j, m j * r j :=
    Finset.single_le_sum (f := fun j => m j * r j)
      (fun j _ => mul_nonneg (le_trans (by decide) (hm j)) (hr j)) (Finset.mem_univ i)
  have hl := mul_le_mul_of_nonneg_right (hm i) (hr i)
  have hi := hr i
  omega

theorem det_isUnit_of_mul_eq_one {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℤ}
    (hCD : C * D = 1) : IsUnit C.det := by
  have h : C.det * D.det = 1 := by
    rw [← Matrix.det_mul, hCD, Matrix.det_one]
  exact ⟨⟨C.det, D.det, h, (mul_comm _ _).trans h⟩, rfl⟩

/-- Replace one occurrence, preserving all later occurrences of the same height. -/
def replaceFirst (h ph : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => if x = h then ph :: xs else x :: replaceFirst h ph xs

theorem replaceFirst_length (h ph : ℤ) (l : List ℤ) :
    (replaceFirst h ph l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = h <;> simp [replaceFirst, hx, ih]

theorem replaceFirst_sum_of_mem (h ph : ℤ) {l : List ℤ} (hl : h ∈ l) :
    (replaceFirst h ph l).sum = l.sum - h + ph := by
  induction l with
  | nil => simp at hl
  | cons x xs ih =>
    by_cases hx : x = h
    · subst x
      simp only [replaceFirst, ite_true, List.sum_cons]
      omega
    · have hmem := (List.mem_cons.mp hl).resolve_left (Ne.symm hx)
      simp only [replaceFirst, hx, ite_false, List.sum_cons, ih hmem]
      omega

def tangentWeights (l : List ℤ) : List ℤ := l.map (fun a => 1 - a)

theorem sum_tangentWeights (l : List ℤ) :
    (tangentWeights l).sum = (l.length : ℤ) - l.sum := by
  unfold tangentWeights
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    omega

/-! ## G₂, with the short root first -/
def g2Cartan : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -3], ![-1, 2]]

def g2CartanInv : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 3], ![1, 2]]

def g2Marks : (Fin 2 → ℤ) := ![3, 2]

def g2Theta : (Fin 2 → ℤ) := ![3, 2]

def g2ThetaCoroot : (Fin 2 → ℤ) := ![1, 2]

def g2PosRoots : List ((Fin 2 → ℤ)) := [![1, 0], ![0, 1], ![1, 1], ![2, 1], ![3, 1], ![3, 2]]

theorem g2Cartan_mul_inv : g2Cartan * g2CartanInv = 1 := by
  decide

theorem g2Cartan_det : g2Cartan.det = 1 := by
  norm_num [g2Cartan, Matrix.det_fin_two]

theorem g2_coxeter_and_highest_height :
    1 + (∑ i, g2Marks i) = 2 * 3 ∧ rootHeight g2Theta = 2 * 3 - 1 := by
  decide

theorem g2_theta_coroot_simple_pairs :
    simpleRootPair g2Cartan g2ThetaCoroot 0 = 0 ∧
    simpleRootPair g2Cartan g2ThetaCoroot 1 = 1 := by
  decide

theorem g2_theta_coroot_dominant : ∀ j, 0 ≤ simpleRootPair g2Cartan g2ThetaCoroot j := by
  decide

theorem g2_thetaCoroot_ne_zero : g2ThetaCoroot ≠ 0 := by
  decide

theorem g2_posRoots_nonneg_pair {v : (Fin 2 → ℤ)} (hv : v ∈ g2PosRoots) :
    0 ≤ corootPair g2Cartan v g2ThetaCoroot := by
  have h : ∀ x ∈ g2PosRoots, 0 ≤ corootPair g2Cartan x g2ThetaCoroot := by decide
  exact h v hv

theorem g2_unique_pair_two {v : (Fin 2 → ℤ)} (hv : v ∈ g2PosRoots) :
    corootPair g2Cartan v g2ThetaCoroot = 2 ↔ v = g2Theta := by
  have h : ∀ x ∈ g2PosRoots, corootPair g2Cartan x g2ThetaCoroot = 2 ↔ x = g2Theta := by
    decide
  exact h v hv

theorem g2_posRoots_max_height {v : (Fin 2 → ℤ)} (hv : v ∈ g2PosRoots) :
    rootHeight v ≤ rootHeight g2Theta := by
  have h : ∀ x ∈ g2PosRoots, rootHeight x ≤ rootHeight g2Theta := by decide
  exact h v hv

theorem g2_proper_support_height_lt {v : (Fin 2 → ℤ)} {J : Finset (Fin 2)}
    (hv : v ∈ g2PosRoots) (hJ : J ≠ Finset.univ) (hsupp : SupportedIn v J) :
    rootHeight v < rootHeight g2Theta := by
  have h : ∀ x ∈ g2PosRoots, rootHeight x < rootHeight g2Theta ∨ x = g2Theta := by
    decide
  rcases h v hv with hlt | rfl
  · exact hlt
  · exfalso
    apply hJ
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    have hn : ∀ j, g2Theta j ≠ 0 := by decide
    exact hn i (hsupp i hi)

theorem g2_height_list : g2PosRoots.map rootHeight = [1, 1, 2, 3, 4, 5] := by
  decide

def g2DWeights : List ℤ := replaceFirst 3 6 (g2PosRoots.map rootHeight)

def g2TangentWeights : List ℤ := tangentWeights (g2PosRoots.map rootHeight)

theorem g2_d_weights_eq : g2DWeights = [1, 1, 2, 6, 4, 5] := by
  rw [g2DWeights, g2_height_list]
  decide

theorem g2_d_weights_sum_and_length :
    g2DWeights.sum = (g2PosRoots.map rootHeight).sum - 3 + 2 * 3 ∧
    g2DWeights.length = g2PosRoots.length := by
  have h : (3 : ℤ) ∈ g2PosRoots.map rootHeight := by rw [g2_height_list]; decide
  exact ⟨replaceFirst_sum_of_mem 3 6 h, (replaceFirst_length _ _ _).trans (List.length_map _)⟩

theorem g2_tangent_weights_values : g2TangentWeights = [0, 0, -1, -2, -3, -4] := by
  rw [g2TangentWeights, g2_height_list]
  rfl

theorem g2_euler_char_coefficients :
    2 * (2 - 1) * 3 = 6 ∧ 2 * (5 - 1) * 6 = 48 := by
  decide

theorem g2_raising_root_string_witnesses :
    (![1, 0] : (Fin 2 → ℤ)) + ![2, 1] ∈ g2PosRoots ∧ (![1, 0] : (Fin 2 → ℤ)) + 2 • ![2, 1] ∉ g2PosRoots ∧
    (![0, 1] : (Fin 2 → ℤ)) + ![3, 1] ∈ g2PosRoots ∧ (![0, 1] : (Fin 2 → ℤ)) + 2 • ![3, 1] ∉ g2PosRoots ∧
    (![1, 1] : (Fin 2 → ℤ)) + ![2, 1] ∈ g2PosRoots ∧ (![1, 1] : (Fin 2 → ℤ)) + 2 • ![2, 1] ∉ g2PosRoots ∧
    (![2, 1] : (Fin 2 → ℤ)) + ![1, 0] ∈ g2PosRoots ∧ (![2, 1] : (Fin 2 → ℤ)) + 2 • ![1, 0] ∉ g2PosRoots ∧
    (![3, 1] : (Fin 2 → ℤ)) + ![0, 1] ∈ g2PosRoots ∧ (![3, 1] : (Fin 2 → ℤ)) + 2 • ![0, 1] ∉ g2PosRoots := by
  decide

theorem g2_unique_positive_sum_d {u v : (Fin 2 → ℤ)}
    (hu : u ∈ g2PosRoots) (hv : v ∈ g2PosRoots) (hs : u + v = ![2, 1]) :
    (u = ![1, 0] ∧ v = ![1, 1]) ∨ (u = ![1, 1] ∧ v = ![1, 0]) := by
  have h : ∀ x ∈ g2PosRoots, ∀ y ∈ g2PosRoots, x + y = ![2, 1] →
      (x = ![1, 0] ∧ y = ![1, 1]) ∨ (x = ![1, 1] ∧ y = ![1, 0]) := by decide
  exact h u hu v hv hs

theorem g2_decompositions_c0_e_f :
    (![1, 0] : (Fin 2 → ℤ)) + ![0, 1] = ![1, 1] ∧
    (![1, 0] : (Fin 2 → ℤ)) + ![2, 1] = ![3, 1] ∧
    (![0, 1] : (Fin 2 → ℤ)) + ![3, 1] = ![3, 2] := by
  decide

/-! ## E₈, with the trivalent vertex first -/
def e8Cartan : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![![2, -1, -1, 0, -1, 0, 0, 0],
    ![-1, 2, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 2, -1, 0, 0, 0, 0],
    ![0, 0, -1, 2, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 2, -1, 0, 0],
    ![0, 0, 0, 0, -1, 2, -1, 0],
    ![0, 0, 0, 0, 0, -1, 2, -1],
    ![0, 0, 0, 0, 0, 0, -1, 2]]

def e8CartanInv : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![![30, 15, 20, 10, 24, 18, 12, 6],
    ![15, 8, 10, 5, 12, 9, 6, 3],
    ![20, 10, 14, 7, 16, 12, 8, 4],
    ![10, 5, 7, 4, 8, 6, 4, 2],
    ![24, 12, 16, 8, 20, 15, 10, 5],
    ![18, 9, 12, 6, 15, 12, 8, 4],
    ![12, 6, 8, 4, 10, 8, 6, 3],
    ![6, 3, 4, 2, 5, 4, 3, 2]]

theorem e8Cartan_mul_inv : e8Cartan * e8CartanInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem e8Cartan_transpose : e8Cartan.transpose = e8Cartan := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem e8Cartan_det_isUnit : IsUnit e8Cartan.det := by
  exact det_isUnit_of_mul_eq_one e8Cartan_mul_inv

def e8Marks : (Fin 8 → ℤ) := ![6, 3, 4, 2, 5, 4, 3, 2]

theorem e8Marks_all_ge_two : ∀ i, 2 ≤ e8Marks i := by
  decide

theorem e8_coxeter_and_highest_height :
    1 + (∑ i, e8Marks i) = 5 * 6 ∧ rootHeight e8Marks = 5 * 6 - 1 := by
  decide

theorem e8_theta_coroot_dominant : ∀ j, 0 ≤ simpleRootPair e8Cartan e8Marks j := by
  decide

theorem e8_theta_coroot_nonzero : e8Marks ≠ 0 := by
  decide

theorem e8_highest_root_dominant :
    ∀ i, 0 ≤ ∑ j, e8Cartan i j * e8Marks j := by
  decide

/-! ## The small dominant pairing criterion -/
theorem g2_lambda_zero_of_theta_pair_le_one {w : (Fin 2 → ℤ)}
    (hr : ∀ j, 0 ≤ simpleRootPair g2Cartan w j)
    (hϑ : corootPair g2Cartan g2Marks w ≤ 1) :
    ∀ j, simpleRootPair g2Cartan w j = 0 := by
  rw [corootPair_eq_sum_mul_simple] at hϑ
  exact marks_dominate_force_zero g2Marks _ (by decide) hr hϑ

theorem e8_lambda_zero_of_theta_pair_le_one {w : (Fin 8 → ℤ)}
    (hr : ∀ j, 0 ≤ simpleRootPair e8Cartan w j)
    (hϑ : corootPair e8Cartan e8Marks w ≤ 1) :
    ∀ j, simpleRootPair e8Cartan w j = 0 := by
  rw [corootPair_eq_sum_mul_simple] at hϑ
  exact marks_dominate_force_zero e8Marks _ e8Marks_all_ge_two hr hϑ

theorem e8_d_weights_sum_change (l : List ℤ) (hl : 6 ∈ l) :
    (replaceFirst 6 30 l).sum = l.sum - 6 + 5 * 6 ∧
    (replaceFirst 6 30 l).length = l.length := by
  exact ⟨replaceFirst_sum_of_mem 6 30 hl, replaceFirst_length _ _ _⟩

end Liuxiv.BadCharHighestRootMarks
