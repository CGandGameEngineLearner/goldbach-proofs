import Conjectures.Kourovka.OddClassSpectrum.Core

namespace OddSpectrum.Block5DAug

open scoped BigOperators Matrix

abbrev K := ZMod 3

theorem mul_self_of_ne_zero (a : K) (ha : a ≠ 0) : a * a = 1 := by revert a ha; decide

private theorem solve_mul_add {a b c : K} (ha : a ≠ 0) (h : a * b + c = 0) : b = -(a * c) := by
  have hsq := mul_self_of_ne_zero a ha; linear_combination a * h - b * hsq

private theorem mul_add_solve {a c : K} (ha : a ≠ 0) : a * (-(a * c)) + c = 0 := by
  have hsq := mul_self_of_ne_zero a ha; linear_combination -c * hsq

-- ============================================================
-- Part A: Left/Right Kernel, 5D Skew Block E5, Border1 & Border2
-- ============================================================

theorem dot_mulVec_eq {k m : ℕ} (M : Matrix (Fin k) (Fin m) K) (u : Fin k → K) (v : Fin m → K) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private def annSub {n : ℕ} (S : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  { carrier := {w | ∀ r ∈ S, r ⬝ᵥ w = 0},
    zero_mem' := fun r _ => dotProduct_zero r, add_mem' := fun hx hy r hr => by rw [dotProduct_add, hx r hr, hy r hr, add_zero],
    smul_mem' := fun c _ hx r hr => by rw [dotProduct_smul, hx r hr, smul_zero] }

private theorem finrank_annSub {n : ℕ} (S : Submodule K (Fin n → K)) :
    Module.finrank K (annSub S) = n - Module.finrank K S := by
  let ev : (Fin n → K) →ₗ[K] Module.Dual K S :=
    { toFun := fun w =>
        { toFun := fun r => r.val ⬝ᵥ w, map_add' := fun r1 r2 => add_dotProduct r1.val r2.val w,
          map_smul' := fun c r => smul_dotProduct c r.val w }
      map_add' := fun w1 w2 => by apply LinearMap.ext; intro r; exact dotProduct_add r.val w1 w2
      map_smul' := fun c w => by apply LinearMap.ext; intro r; exact dotProduct_smul c r.val w }
  have hker : LinearMap.ker ev = annSub S := by
    ext w; simp only [LinearMap.mem_ker, annSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    exact ⟨fun hw r hr => congrArg (fun f : Module.Dual K S => f ⟨r, hr⟩) hw,
      fun hw => by apply LinearMap.ext; intro r; exact hw r.val r.property⟩
  have hsurj : Function.Surjective ev := fun φ => by
    obtain ⟨φ', hφ'⟩ := LinearMap.exists_extend φ
    refine ⟨fun i => φ' (Pi.single i 1), ?_⟩; apply LinearMap.ext; intro r
    change r.val ⬝ᵥ (fun i => φ' (Pi.single i 1)) = φ r
    have hr : r.val = ∑ i : Fin n, r.val i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [← congrArg (fun f : Module.Dual K S => f r) hφ']
    change _ = φ' r.val; conv_rhs => rw [hr]
    rw [map_sum]; simp only [dotProduct, map_smul, smul_eq_mul]
  have hr := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hr
  have hn : Module.finrank K (Fin n → K) = n := by simp
  omega

def leftKer {k m : ℕ} (M : Matrix (Fin k) (Fin m) K) : Submodule K (Fin k → K) := LinearMap.ker Mᵀ.mulVecLin
def rightKer {k m : ℕ} (M : Matrix (Fin k) (Fin m) K) : Submodule K (Fin m → K) := LinearMap.ker M.mulVecLin

theorem mem_leftKer_iff {k m : ℕ} (M : Matrix (Fin k) (Fin m) K) (u : Fin k → K) :
    u ∈ leftKer M ↔ ∀ j : Fin m, ∑ r : Fin k, u r * M r j = 0 := by
  simp only [leftKer, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact ⟨fun h j => by simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using congrFun h j,
    fun h => by ext j; simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using h j⟩

theorem finrank_leftKer {k m : ℕ} (M : Matrix (Fin k) (Fin m) K) :
    Module.finrank K (leftKer M) = k - M.rank := by
  have hr := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  have htr : Module.finrank K (LinearMap.range Mᵀ.mulVecLin) = M.rank := by rw [← Matrix.rank_transpose M]; rfl
  have hk : Module.finrank K (Fin k → K) = k := by simp
  change Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) = k - M.rank; omega

theorem finrank_rightKer {k m : ℕ} (M : Matrix (Fin k) (Fin m) K) :
    Module.finrank K (rightKer M) = m - M.rank := by
  have hr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hm : Module.finrank K (Fin m → K) = m := by simp
  have hrg : Module.finrank K (LinearMap.range M.mulVecLin) = M.rank := rfl
  change Module.finrank K (LinearMap.ker M.mulVecLin) = m - M.rank; omega

theorem card_leftKer_eq_pow {k m : ℕ} (M : Matrix (Fin k) (Fin m) K) :
    Nat.card (leftKer M) = 3 ^ (k - M.rank) := by
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod, finrank_leftKer]

theorem card_leftKer_sq_eq_pow9 {k m : ℕ} (M : Matrix (Fin k) (Fin m) K) :
    Nat.card (leftKer M) ^ 2 = 9 ^ (k - M.rank) := by
  rw [card_leftKer_eq_pow, ← pow_mul, mul_comm, pow_mul]; norm_num

theorem card_rightKer_mul_leftKer {k m : ℕ} (M : Matrix (Fin k) (Fin m) K) (hkm : k ≤ m) :
    Nat.card (rightKer M) * Nat.card (leftKer M) = 3 ^ (m - k) * Nat.card (leftKer M) ^ 2 := by
  have hle : M.rank ≤ k := by simpa using Matrix.rank_le_card_height M
  rw [Module.natCard_eq_pow_finrank (K := K) (V := rightKer M), Nat.card_zmod,
    finrank_rightKer, card_leftKer_eq_pow, sq, ← pow_add, ← pow_add, ← pow_add]
  congr 1; omega

theorem mem_range_iff_ortho_leftKer {k m : ℕ} (M : Matrix (Fin k) (Fin m) K) (v : Fin k → K) :
    (∃ s : Fin m → K, M *ᵥ s = v) ↔ ∀ u ∈ leftKer M, u ⬝ᵥ v = 0 := by
  have hle : LinearMap.range M.mulVecLin ≤ annSub (leftKer M) := by
    rintro _ ⟨s, rfl⟩ u hu
    have h0 : Mᵀ *ᵥ u = 0 := LinearMap.mem_ker.mp hu
    rw [Matrix.mulVecLin_apply, dot_mulVec_eq, h0, zero_dotProduct]
  have hle_rk : M.rank ≤ k := by simpa using Matrix.rank_le_card_height M
  have heq : LinearMap.range M.mulVecLin = annSub (leftKer M) :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_annSub, finrank_leftKer]; change M.rank = _; omega)
  change v ∈ LinearMap.range M.mulVecLin ↔ v ∈ annSub (leftKer M); rw [heq]

theorem card_leftKer_fiber_of_not_mem_range {k m : ℕ} (M : Matrix (Fin k) (Fin m) K)
    (v : Fin k → K) (hnot : ¬∃ s : Fin m → K, M *ᵥ s = v) (c : K) :
    3 * Nat.card {u : leftKer M // u.val ⬝ᵥ v = c} = Nat.card (leftKer M) := by
  let L : Module.Dual K (leftKer M) :=
    { toFun := fun u => u.val ⬝ᵥ v, map_add' := fun u1 u2 => add_dotProduct u1.val u2.val v,
      map_smul' := fun a u => smul_dotProduct a u.val v }
  have hL : L ≠ 0 := fun hl => hnot ((mem_range_iff_ortho_leftKer M v).mpr fun u hu =>
    congrArg (fun f : Module.Dual K (leftKer M) => f ⟨u, hu⟩) hl)
  let e : {u : leftKer M // u.val ⬝ᵥ v = c} ≃ {u : leftKer M // L u + (-c) = 0} :=
    { toFun := fun u => ⟨u.val, by change u.val.val ⬝ᵥ v + (-c) = 0; rw [u.property, add_neg_cancel]⟩,
      invFun := fun u => ⟨u.val, by
        have h : u.val.val ⬝ᵥ v + (-c) = 0 := u.property
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Nat.card_congr e]; exact Orthog.fiber_card L hL (-c)

def E5 (y : Fin 3 → K) : Matrix (Fin 5) (Fin 5) K :=
  ![![0, y 0, -y 1, -y 2, 0], ![-y 0, 0, y 2, y 1, y 1], ![y 1, -y 2, 0, 0, -y 0],
    ![y 2, -y 1, 0, 0, 0], ![0, -y 1, y 0, 0, 0]]

def g5 (y : Fin 3 → K) : Fin 5 → K :=
  ![y 0 * y 1, y 0 * y 2, y 1 * y 2, y 0 * y 0 - y 1 * y 1, y 1 * y 1 - y 2 * y 2]

def form3 (a b : Fin 5 → K) : Fin 3 → K :=
  ![(a 0 * b 1 - a 1 * b 0) - (a 2 * b 4 - a 4 * b 2),
    (a 1 * b 3 - a 3 * b 1) + (a 1 * b 4 - a 4 * b 1) - (a 0 * b 2 - a 2 * b 0),
    (a 1 * b 2 - a 2 * b 1) - (a 0 * b 3 - a 3 * b 0)]

theorem dot_E5_eq_dot_form3 (y : Fin 3 → K) (a b : Fin 5 → K) : a ⬝ᵥ (E5 y *ᵥ b) = y ⬝ᵥ form3 a b := by
  simp only [form3, Fin.sum_univ_five, Fin.sum_univ_three, Matrix.mulVec, dotProduct, E5,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem form3_self (a : Fin 5 → K) : form3 a a = 0 := by ext i; fin_cases i <;> simp [form3] <;> ring
theorem E5_skew (y : Fin 3 → K) (i j : Fin 5) : E5 y j i = -E5 y i j := by fin_cases i <;> fin_cases j <;> simp [E5]
theorem E5_transpose (y : Fin 3 → K) : (E5 y)ᵀ = -E5 y := by ext i j; exact E5_skew y i j
theorem E5_zero : E5 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E5]
theorem E5_quad_zero (y : Fin 3 → K) (r : Fin 5 → K) : r ⬝ᵥ (E5 y *ᵥ r) = 0 := by
  rw [dot_E5_eq_dot_form3, form3_self, dotProduct_zero]
theorem E5_mulVec_g5 (y : Fin 3 → K) : E5 y *ᵥ g5 y = 0 := by
  ext i; fin_cases i <;> simp [E5, g5, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring
theorem g5_neg (y : Fin 3 → K) : g5 (-y) = g5 y := by ext i; fin_cases i <;> simp [g5]
private theorem vec3_eta (y : Fin 3 → K) : y = ![y 0, y 1, y 2] := by ext i; fin_cases i <;> rfl
theorem g5_eq_zero_iff (y : Fin 3 → K) : g5 y = 0 ↔ y = 0 := by
  rw [vec3_eta y]; generalize y 0 = a, y 1 = b, y 2 = c; revert a b c; decide

private def piv5 (y : Fin 3 → K) : Fin 5 :=
  if g5 y 0 ≠ 0 then 0 else if g5 y 1 ≠ 0 then 1 else if g5 y 2 ≠ 0 then 2 else if g5 y 3 ≠ 0 then 3 else 4
private def inv4Mat (a b c d e f : K) : Matrix (Fin 4) (Fin 4) K :=
  ![![0, -f, e, -d], ![f, 0, -c, b], ![-e, c, 0, -a], ![d, -b, a, 0]]
private def sub4Idx (k i : Fin 5) : Fin 4 := ⟨if i.val < k.val then i.val else i.val - 1, by split_ifs <;> omega⟩
private def P5 (y : Fin 3 → K) : Matrix (Fin 5) (Fin 5) K :=
  let k := piv5 y; let idx := Fin.succAbove k; let E := E5 y
  let a := E (idx 0) (idx 1); let b := E (idx 0) (idx 2); let c := E (idx 0) (idx 3)
  let d := E (idx 1) (idx 2); let e := E (idx 1) (idx 3); let f := E (idx 2) (idx 3)
  let J := (a * f - b * e + c * d) • inv4Mat a b c d e f
  fun i j => if i = k ∨ j = k then 0 else J (sub4Idx k i) (sub4Idx k j)
private def c5 (y : Fin 3 → K) : Fin 5 → K := Pi.single (piv5 y) (g5 y (piv5 y))

private theorem P5_skew (y : Fin 3 → K) (i j : Fin 5) : P5 y j i = -P5 y i j := by
  rw [vec3_eta y]; generalize y 0 = a, y 1 = b, y 2 = c; revert a b c i j; decide
private theorem P5_piv_row (y : Fin 3 → K) (j : Fin 5) : P5 y (piv5 y) j = 0 := by simp [P5]
private theorem P5_mul_E5 (y : Fin 3 → K) (hy : y ≠ 0) (i j : Fin 5) :
    (P5 y * E5 y) i j + g5 y i * c5 y j = if i = j then 1 else 0 := by
  rw [vec3_eta y] at hy ⊢; generalize y 0 = a, y 1 = b, y 2 = c at hy ⊢; revert a b c hy i j; decide

private theorem E5_mul_P5 (y : Fin 3 → K) (hy : y ≠ 0) (i j : Fin 5) :
    (E5 y * P5 y) i j + c5 y i * g5 y j = if i = j then 1 else 0 := by
  have h := P5_mul_E5 y hy j i
  have ht : (E5 y * P5 y) i j = (P5 y * E5 y) j i := by
    simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun t _ => by rw [E5_skew y t i, P5_skew y j t]; ring
  rw [ht, mul_comm (c5 y i) (g5 y j)]; simpa [eq_comm] using h

private theorem c5_dot_g5 (y : Fin 3 → K) (hy : y ≠ 0) : c5 y ⬝ᵥ g5 y = 1 := by
  have h := P5_mul_E5 y hy (piv5 y) (piv5 y)
  have hpe : (P5 y * E5 y) (piv5 y) (piv5 y) = 0 := by
    simp only [Matrix.mul_apply]; exact Finset.sum_eq_zero fun t _ => by rw [P5_piv_row, zero_mul]
  rw [hpe, zero_add, ite_eq_left rfl] at h
  simpa [c5, dotProduct, Pi.single_apply, mul_comm] using h

theorem E5_mulVec_eq_zero_iff (y : Fin 3 → K) (hy : y ≠ 0) (r : Fin 5 → K) :
    E5 y *ᵥ r = 0 ↔ ∃ α : K, r = α • g5 y := by
  constructor
  · intro hr; refine ⟨c5 y ⬝ᵥ r, ?_⟩; ext i
    have hsum : ∑ j : Fin 5, ((P5 y * E5 y) i j + g5 y i * c5 y j) * r j = r i := by
      simp_rw [P5_mul_E5 y hy i]; simp
    have hpe' : (P5 y * E5 y) *ᵥ r = 0 := by rw [← Matrix.mulVec_mulVec, hr, Matrix.mulVec_zero]
    have hpe : ∑ j : Fin 5, (P5 y * E5 y) i j * r j = 0 := congrFun hpe' i
    simp only [add_mul, Finset.sum_add_distrib, hpe, zero_add, mul_assoc, ← Finset.mul_sum] at hsum
    change r i = (c5 y ⬝ᵥ r) * g5 y i; rw [← hsum, mul_comm]; rfl
  · rintro ⟨α, rfl⟩; rw [Matrix.mulVec_smul, E5_mulVec_g5, smul_zero]

theorem E5_mem_range_iff (y : Fin 3 → K) (hy : y ≠ 0) (w : Fin 5 → K) :
    (∃ r : Fin 5 → K, E5 y *ᵥ r = w) ↔ w ⬝ᵥ g5 y = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [dotProduct_comm, dot_mulVec_eq, dotProduct_comm, E5_transpose, Matrix.neg_mulVec,
      E5_mulVec_g5, neg_zero, dotProduct_zero]
  · intro hw; refine ⟨P5 y *ᵥ w, ?_⟩; ext i
    have hsum : ∑ j : Fin 5, ((E5 y * P5 y) i j + c5 y i * g5 y j) * w j = w i := by
      simp_rw [E5_mul_P5 y hy i]; simp
    have hgw : ∑ j : Fin 5, g5 y j * w j = 0 := by rw [← dotProduct, dotProduct_comm]; exact hw
    have hcw : ∑ j : Fin 5, (c5 y i * g5 y j) * w j = 0 := by
      simp only [mul_assoc, ← Finset.mul_sum, hgw, mul_zero]
    simp only [add_mul, Finset.sum_add_distrib, hcw, add_zero] at hsum
    rw [Matrix.mulVec_mulVec]; exact hsum

abbrev Border1 (y : Fin 3 → K) (w : Fin 5 → K) :=
  {p : K × (Fin 5 → K) // w ⬝ᵥ p.2 = 0 ∧ E5 y *ᵥ p.2 = p.1 • w}

theorem card_border1_y_ne_zero_zero (y : Fin 3 → K) (hy : y ≠ 0) (w : Fin 5 → K)
    (hw : w ⬝ᵥ g5 y = 0) : Nat.card (Border1 y w) = 9 ∧ ∃ p : Border1 y w, p.val.1 ≠ 0 := by
  obtain ⟨r0, hr0⟩ := (E5_mem_range_iff y hy w).mpr hw
  have hwr0 : w ⬝ᵥ r0 = 0 := by rw [← hr0, dotProduct_comm]; exact E5_quad_zero y r0
  have hcg := c5_dot_g5 y hy
  let e : K × K ≃ Border1 y w :=
    { toFun := fun q => ⟨(q.1, q.1 • r0 + q.2 • g5 y),
        ⟨by simp [dotProduct_add, dotProduct_smul, hwr0, hw],
         by simp [Matrix.mulVec_add, Matrix.mulVec_smul, hr0, E5_mulVec_g5]⟩⟩
      invFun := fun p => (p.val.1, c5 y ⬝ᵥ (p.val.2 - p.val.1 • r0))
      left_inv := fun ⟨a, b⟩ => Prod.ext rfl (by simp [dotProduct_smul, hcg])
      right_inv := fun ⟨⟨a, r⟩, _, hEr⟩ => Subtype.ext (Prod.ext rfl (by
        dsimp only
        obtain ⟨b, hb⟩ := (E5_mulVec_eq_zero_iff y hy (r - a • r0)).mp
          (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hEr, hr0, sub_self])
        have hcb : c5 y ⬝ᵥ (r - a • r0) = b := by rw [hb, dotProduct_smul, hcg, smul_eq_mul, mul_one]
        rw [hcb, ← hb]; exact add_sub_cancel (a • r0) r)) }
  exact ⟨by rw [← Nat.card_congr e, Nat.card_prod, Nat.card_zmod], e (1, 0), one_ne_zero⟩

theorem card_border1_y_ne_zero_ne (y : Fin 3 → K) (hy : y ≠ 0) (w : Fin 5 → K)
    (hw : w ⬝ᵥ g5 y ≠ 0) : Nat.card (Border1 y w) = 1 ∧ ∀ p : Border1 y w, p.val.1 = 0 := by
  have hall : ∀ p : Border1 y w, p.val = (0, 0) := by
    rintro ⟨⟨a, r⟩, hwr, hEr⟩
    have ha0 : a = 0 := (mul_eq_zero.mp (by
      simpa [smul_dotProduct] using (E5_mem_range_iff y hy (a • w)).mp ⟨r, hEr⟩)).resolve_right hw
    subst ha0; rw [zero_smul] at hEr
    obtain ⟨b, rfl⟩ := (E5_mulVec_eq_zero_iff y hy r).mp hEr
    have hb0 : b = 0 := (mul_eq_zero.mp (by simpa [dotProduct_smul] using hwr)).resolve_right hw
    subst hb0; simp
  let e : Unit ≃ Border1 y w :=
    { toFun := fun _ => ⟨(0, 0), by simp⟩, invFun := fun _ => (),
      left_inv := fun _ => rfl, right_inv := fun p => Subtype.ext (hall p).symm }
  exact ⟨by rw [← Nat.card_congr e, Nat.card_unique], fun p => congrArg Prod.fst (hall p)⟩

theorem card_border1_y_zero_zero : Nat.card (Border1 0 0) = 729 ∧ ∃ p : Border1 0 0, p.val.1 ≠ 0 := by
  let e : K × (Fin 5 → K) ≃ Border1 0 0 :=
    { toFun := fun p => ⟨p, by simp [E5_zero]⟩, invFun := fun p => p.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine ⟨?_, e (1, 0), one_ne_zero⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; norm_num

theorem card_border1_y_zero_ne (w : Fin 5 → K) (hw : w ≠ 0) :
    Nat.card (Border1 0 w) = 81 ∧ ∀ p : Border1 0 w, p.val.1 = 0 := by
  have ha0 : ∀ p : Border1 0 w, p.val.1 = 0 := by
    rintro ⟨⟨a, r⟩, _, hEr⟩; rw [E5_zero, Matrix.zero_mulVec] at hEr
    exact (smul_eq_zero.mp hEr.symm).resolve_right hw
  let L : Module.Dual K (Fin 5 → K) :=
    { toFun := fun r => w ⬝ᵥ r, map_add' := dotProduct_add w, map_smul' := fun c r => dotProduct_smul c w r }
  have hL : L ≠ 0 := fun hl => hw (by
    ext i; simpa [L, dotProduct_single] using congrArg (fun f : Module.Dual K (Fin 5 → K) => f (Pi.single i 1)) hl)
  have hfib := Orthog.fiber_card L hL 0
  have hcardV : Nat.card (Fin 5 → K) = 243 := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; norm_num
  let e : Border1 0 w ≃ {r : Fin 5 → K // L r + 0 = 0} :=
    { toFun := fun p => ⟨p.val.2, by simpa [L] using p.property.1⟩,
      invFun := fun r => ⟨(0, r.val), ⟨by simpa [L] using r.property, by simp [E5_zero]⟩⟩,
      left_inv := fun p => Subtype.ext (Prod.ext (ha0 p).symm rfl), right_inv := fun _ => rfl }
  exact ⟨by rw [Nat.card_congr e]; omega, ha0⟩

def Compat5 (u v : Fin 5 → K) : Prop :=
  (∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0) ∧
  ∀ y : Fin 3 → K, y ≠ 0 →
    ∃ r1 r2 : Fin 5 → K, u ⬝ᵥ r1 = 0 ∧ v ⬝ᵥ r1 = 0 ∧
      u ⬝ᵥ r2 = 0 ∧ v ⬝ᵥ r2 = 0 ∧ r1 ⬝ᵥ (E5 y *ᵥ r2) ≠ 0

theorem compat5_symm {u v : Fin 5 → K} (h : Compat5 u v) : Compat5 v u :=
  ⟨fun a b hab => let h1 := h.1 b a (by rwa [add_comm]); ⟨h1.2, h1.1⟩,
   fun y hy => let ⟨r1, r2, hu1, hv1, hu2, hv2, hne⟩ := h.2 y hy; ⟨r1, r2, hv1, hu1, hv2, hu2, hne⟩⟩

theorem compat5_ne_left {u v : Fin 5 → K} (h : Compat5 u v) : u ≠ 0 :=
  fun hu => absurd (h.1 1 0 (by simp [hu])).1 (by decide)

theorem compat5_ne_right {u v : Fin 5 → K} (h : Compat5 u v) : v ≠ 0 :=
  compat5_ne_left (compat5_symm h)

abbrev Border2 (y : Fin 3 → K) (u v : Fin 5 → K) :=
  {p : K × K × (Fin 5 → K) // u ⬝ᵥ p.2.2 = 0 ∧ v ⬝ᵥ p.2.2 = 0 ∧ E5 y *ᵥ p.2.2 = p.1 • u + p.2.1 • v}

theorem card_border2_y_zero {u v : Fin 5 → K} (h : Compat5 u v) : Nat.card (Border2 0 u v) = 27 := by
  let M : Matrix (Fin 2) (Fin 5) K := ![u, v]
  have hlk : leftKer M = ⊥ := (Submodule.eq_bot_iff _).mpr fun c hc => by
    have h0 : c 0 • u + c 1 • v = 0 := by
      ext j; simpa [M, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply] using (mem_leftKer_iff M c).mp hc j
    obtain ⟨h1, h2⟩ := h.1 (c 0) (c 1) h0; ext i; fin_cases i <;> assumption
  have hrk : M.rank = 2 := by
    have hfl := finrank_leftKer M; rw [hlk, finrank_bot] at hfl
    have hle : M.rank ≤ 2 := by simpa using Matrix.rank_le_card_height M
    omega
  let e : Border2 0 u v ≃ rightKer M :=
    { toFun := fun p => ⟨p.val.2.2, LinearMap.mem_ker.mpr (by
        ext i; fin_cases i <;> [exact p.property.1; exact p.property.2.1])⟩,
      invFun := fun r => ⟨(0, 0, r.val), congrFun (LinearMap.mem_ker.mp r.property) 0,
        congrFun (LinearMap.mem_ker.mp r.property) 1, by simp [E5_zero]⟩,
      left_inv := fun ⟨⟨a, b, r⟩, _, _, hE⟩ => by
        rw [E5_zero, Matrix.zero_mulVec] at hE; obtain ⟨ha, hb⟩ := h.1 a b hE.symm; subst ha hb; rfl,
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod, finrank_rightKer, hrk]; norm_num

private theorem card_border2_of_dot_ne {u v : Fin 5 → K} (y : Fin 3 → K) (hy : y ≠ 0)
    (hc1 : u ⬝ᵥ g5 y ≠ 0) : Nat.card (Border2 y u v) = 3 := by
  set c1 : K := u ⬝ᵥ g5 y; set c2 : K := v ⬝ᵥ g5 y; set w0 : Fin 5 → K := (-c2) • u + c1 • v
  have hsq : c1 * c1 = 1 := mul_self_of_ne_zero c1 hc1
  have hw0g : w0 ⬝ᵥ g5 y = 0 := by rw [add_dotProduct, smul_dotProduct, smul_dotProduct]; change (-c2) * c1 + c1 * c2 = 0; ring
  obtain ⟨r0, hr0⟩ := (E5_mem_range_iff y hy w0).mpr hw0g
  set r1 : Fin 5 → K := r0 + (-(c1 * (u ⬝ᵥ r0))) • g5 y
  have hEr1 : E5 y *ᵥ r1 = w0 := by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hr0, E5_mulVec_g5, smul_zero, add_zero]
  have hur1 : u ⬝ᵥ r1 = 0 := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; change u ⬝ᵥ r0 + -(c1 * (u ⬝ᵥ r0)) * c1 = 0
    linear_combination -(u ⬝ᵥ r0) * hsq
  have hwr1 : w0 ⬝ᵥ r1 = 0 := by rw [← hEr1, dotProduct_comm]; exact E5_quad_zero y r1
  have hvr1 : v ⬝ᵥ r1 = 0 := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hur1, smul_zero, zero_add, smul_eq_mul] at hwr1
    exact (mul_eq_zero.mp hwr1).resolve_left hc1
  let e : K ≃ Border2 y u v :=
    { toFun := fun b => ⟨((-c2) * b, c1 * b, b • r1),
        by rw [dotProduct_smul, hur1, smul_zero], by rw [dotProduct_smul, hvr1, smul_zero],
        by rw [Matrix.mulVec_smul, hEr1, smul_add, smul_smul, smul_smul]; congr 2 <;> ring⟩,
      invFun := fun p => c1 * p.val.2.1,
      left_inv := fun b => by dsimp only; linear_combination b * hsq,
      right_inv := fun ⟨⟨a, b', r⟩, hur, hvr, hEr⟩ => Subtype.ext (by
        dsimp only
        have h0 : a * c1 + b' * c2 = 0 := by
          have := (E5_mem_range_iff y hy (a • u + b' • v)).mp ⟨r, hEr⟩
          simpa [add_dotProduct, smul_dotProduct] using this
        have ha : a = (-c2) * (c1 * b') := by
          have := solve_mul_add hc1 (by linear_combination h0 : c1 * a + b' * c2 = 0); linear_combination this
        have hb' : c1 * (c1 * b') = b' := by linear_combination b' * hsq
        have hdiff : E5 y *ᵥ (r - (c1 * b') • r1) = 0 := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hEr, hEr1, smul_add, smul_smul, smul_smul, ha,
            show c1 * b' * -c2 = -c2 * (c1 * b') by ring, show c1 * b' * c1 = c1 * (c1 * b') by ring, hb', sub_self]
        obtain ⟨α, hα⟩ := (E5_mulVec_eq_zero_iff y hy _).mp hdiff
        have hα0 : α = 0 := (mul_eq_zero.mp (by
          have hu0 : u ⬝ᵥ (r - (c1 * b') • r1) = 0 := by rw [dotProduct_sub, dotProduct_smul, hur, hur1, smul_zero, sub_self]
          rw [hα, dotProduct_smul, smul_eq_mul] at hu0; exact hu0)).resolve_right hc1
        rw [hα0, zero_smul, sub_eq_zero] at hα
        exact Prod.ext ha.symm (Prod.ext hb' hα.symm)) }
  rw [← Nat.card_congr e, Nat.card_zmod]

theorem card_border2_y_ne_zero {u v : Fin 5 → K} (h : Compat5 u v) (y : Fin 3 → K) (hy : y ≠ 0) :
    Nat.card (Border2 y u v) = 3 := by
  by_cases hu : u ⬝ᵥ g5 y ≠ 0
  · exact card_border2_of_dot_ne y hy hu
  · by_cases hv : v ⬝ᵥ g5 y ≠ 0
    · let e : Border2 y u v ≃ Border2 y v u :=
        { toFun := fun p => ⟨(p.val.2.1, p.val.1, p.val.2.2), p.property.2.1, p.property.1, by rw [add_comm]; exact p.property.2.2⟩,
          invFun := fun p => ⟨(p.val.2.1, p.val.1, p.val.2.2), p.property.2.1, p.property.1, by rw [add_comm]; exact p.property.2.2⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Nat.card_congr e]; exact card_border2_of_dot_ne y hy hv
    · push Not at hu hv
      obtain ⟨r1, r2, hu1, hv1, hu2, hv2, hδ⟩ := h.2 y hy
      have hskew : r2 ⬝ᵥ (E5 y *ᵥ r1) = -(r1 ⬝ᵥ (E5 y *ᵥ r2)) := by
        rw [dot_mulVec_eq, E5_transpose, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
      let M : Matrix (Fin 4) (Fin 5) K := ![u, v, E5 y *ᵥ r1, E5 y *ᵥ r2]
      have hlk : leftKer M = ⊥ := (Submodule.eq_bot_iff _).mpr fun c hc => by
        have hlin : c 0 • u + c 1 • v + c 2 • (E5 y *ᵥ r1) + c 3 • (E5 y *ᵥ r2) = 0 := by
          ext j; have hj := (mem_leftKer_iff M c).mp hc j
          simp only [M, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hj
          exact hj
        have hc3 : c 3 = 0 := (mul_eq_zero.mp (by
          have h1 := congrArg (fun w => r1 ⬝ᵥ w) hlin
          simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, dotProduct_comm r1 u, dotProduct_comm r1 v,
            hu1, hv1, E5_quad_zero, smul_eq_mul, mul_zero, zero_add] at h1; exact h1)).resolve_right hδ
        have hc2 : c 2 = 0 := (mul_eq_zero.mp (by
          have h2 := congrArg (fun w => r2 ⬝ᵥ w) hlin
          simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, dotProduct_comm r2 u, dotProduct_comm r2 v,
            hu2, hv2, E5_quad_zero, smul_eq_mul, mul_zero, zero_add, add_zero, hskew] at h2; exact h2)).resolve_right (neg_ne_zero.mpr hδ)
        rw [hc2, hc3, zero_smul, zero_smul, add_zero, add_zero] at hlin
        obtain ⟨hc0, hc1⟩ := h.1 (c 0) (c 1) hlin; ext i; fin_cases i <;> assumption
      have hrk : M.rank = 4 := by
        have hfl := finrank_leftKer M; rw [hlk, finrank_bot] at hfl
        have hle : M.rank ≤ 4 := by simpa using Matrix.rank_le_card_height M
        omega
      have hg_mem : g5 y ∈ rightKer M := LinearMap.mem_ker.mpr (by
        ext i; fin_cases i
        · exact hu
        · exact hv
        · exact (E5_mem_range_iff y hy _).mp ⟨r1, rfl⟩
        · exact (E5_mem_range_iff y hy _).mp ⟨r2, rfl⟩)
      have hspan : rightKer M = Submodule.span K {g5 y} := (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hg_mem)
        (by rw [finrank_span_singleton (fun h0 => hy ((g5_eq_zero_iff y).mp h0)), finrank_rightKer, hrk])).symm
      have hcg := c5_dot_g5 y hy
      let e : K ≃ Border2 y u v :=
        { toFun := fun α => ⟨(0, 0, α • g5 y), by simp [dotProduct_smul, hu], by simp [dotProduct_smul, hv],
            by simp [Matrix.mulVec_smul, E5_mulVec_g5]⟩,
          invFun := fun p => c5 y ⬝ᵥ p.val.2.2,
          left_inv := fun α => by simp [dotProduct_smul, hcg],
          right_inv := fun ⟨⟨a, b, r⟩, hur, hvr, hEr⟩ => Subtype.ext (by
            have hr_mem : r ∈ rightKer M := LinearMap.mem_ker.mpr (by
              ext i; fin_cases i
              · exact hur
              · exact hvr
              · change (E5 y *ᵥ r1) ⬝ᵥ r = 0
                rw [dotProduct_comm, dot_mulVec_eq, E5_transpose, Matrix.neg_mulVec, neg_dotProduct,
                  dotProduct_comm, hEr, dotProduct_add, dotProduct_smul, dotProduct_smul,
                  dotProduct_comm r1 u, hu1, dotProduct_comm r1 v, hv1]; simp
              · change (E5 y *ᵥ r2) ⬝ᵥ r = 0
                rw [dotProduct_comm, dot_mulVec_eq, E5_transpose, Matrix.neg_mulVec, neg_dotProduct,
                  dotProduct_comm, hEr, dotProduct_add, dotProduct_smul, dotProduct_smul,
                  dotProduct_comm r2 u, hu2, dotProduct_comm r2 v, hv2]; simp)
            obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hr_mem)
            rw [← hα, Matrix.mulVec_smul, E5_mulVec_g5, smul_zero] at hEr
            obtain ⟨ha, hb⟩ := h.1 a b hEr.symm
            have hcr : c5 y ⬝ᵥ r = α := by rw [← hα, dotProduct_smul, hcg, smul_eq_mul, mul_one]
            exact Prod.ext ha.symm (Prod.ext hb.symm (by dsimp only; rw [hcr, hα]))) }
      rw [← Nat.card_congr e, Nat.card_zmod]

-- ============================================================
-- Part B: Projective Rays in K^3, K^4
-- ============================================================

def vec3 (n : ℕ) : Fin 3 → K := ![((n % 3 : ℕ) : K), (((n / 3) % 3 : ℕ) : K), (((n / 9) % 3 : ℕ) : K)]
def code3 (y : Fin 3 → K) : ℕ := (y 0).val + 3 * (y 1).val + 9 * (y 2).val
def ray3Code : Fin 13 → ℕ := ![1, 3, 4, 7, 9, 10, 12, 13, 16, 19, 21, 22, 25]
def ray3 (i : Fin 13) : Fin 3 → K := vec3 (ray3Code i)

private def inv3Tab : Fin 27 → Fin 13 × Bool :=
  ![(0, false), (0, false), (0, true), (1, false), (2, false), (3, true), (1, true), (3, false),
    (2, true), (4, false), (5, false), (9, true), (6, false), (7, false), (12, true), (10, true),
    (8, false), (11, true), (4, true), (9, false), (5, true), (10, false), (11, false), (8, true),
    (6, true), (12, false), (7, true)]

private theorem code3_lt27 (y : Fin 3 → K) : code3 y < 27 := by
  have := ZMod.val_lt (y 0); have := ZMod.val_lt (y 1); have := ZMod.val_lt (y 2); unfold code3; omega
private theorem ray3_ne_zero (i : Fin 13) : ray3 i ≠ 0 := by revert i; decide
private theorem inv3_left (p : Fin 13 × Bool) :
    inv3Tab ⟨code3 (if p.2 then -ray3 p.1 else ray3 p.1), code3_lt27 _⟩ = p := by revert p; decide
private theorem inv3_right (a b c : K) (hne : ![a, b, c] ≠ (0 : Fin 3 → K)) :
    (let p := inv3Tab ⟨code3 ![a, b, c], code3_lt27 _⟩; if p.2 then -ray3 p.1 else ray3 p.1) =
    ![a, b, c] := by revert a b c hne; decide

def equivNonzero3 : Fin 13 × Bool ≃ {y : Fin 3 → K // y ≠ 0} where
  toFun p := ⟨if p.2 then -ray3 p.1 else ray3 p.1, by cases p.2 <;> [exact ray3_ne_zero p.1; exact neg_ne_zero.mpr (ray3_ne_zero p.1)]⟩
  invFun y := inv3Tab ⟨code3 y.val, code3_lt27 y.val⟩
  left_inv p := inv3_left p
  right_inv y := Subtype.ext (by have hy := y.property; rw [vec3_eta y.val] at hy ⊢; exact inv3_right (y.val 0) (y.val 1) (y.val 2) hy)

def vec4 (n : ℕ) : Fin 4 → K :=
  ![((n % 3 : ℕ) : K), (((n / 3) % 3 : ℕ) : K), (((n / 9) % 3 : ℕ) : K), (((n / 27) % 3 : ℕ) : K)]
def code4 (X : Fin 4 → K) : ℕ := (X 0).val + 3 * (X 1).val + 9 * (X 2).val + 27 * (X 3).val
def ray4Code : Fin 40 → ℕ :=
  ![1, 3, 4, 7, 9, 10, 12, 13, 16, 19, 21, 22, 25, 27, 28, 30, 31, 34, 36, 37,
    39, 40, 43, 46, 48, 49, 52, 55, 57, 58, 61, 63, 64, 66, 67, 70, 73, 75, 76, 79]
def ray4 (i : Fin 40) : Fin 4 → K := vec4 (ray4Code i)

private def inv4Tab : Fin 81 → Fin 40 × Bool :=
  ![(0, false), (0, false), (0, true), (1, false), (2, false), (3, true), (1, true), (3, false),
    (2, true), (4, false), (5, false), (9, true), (6, false), (7, false), (12, true), (10, true),
    (8, false), (11, true), (4, true), (9, false), (5, true), (10, false), (11, false), (8, true),
    (6, true), (12, false), (7, true), (13, false), (14, false), (27, true), (15, false),
    (16, false), (30, true), (28, true), (17, false), (29, true), (18, false), (19, false),
    (36, true), (20, false), (21, false), (39, true), (37, true), (22, false), (38, true),
    (31, true), (23, false), (32, true), (24, false), (25, false), (35, true), (33, true),
    (26, false), (34, true), (13, true), (27, false), (14, true), (28, false), (29, false),
    (17, true), (15, true), (30, false), (16, true), (31, false), (32, false), (23, true),
    (33, false), (34, false), (26, true), (24, true), (35, false), (25, true), (18, true),
    (36, false), (19, true), (37, false), (38, false), (22, true), (20, true), (39, false),
    (21, true)]

private theorem code4_lt81 (X : Fin 4 → K) : code4 X < 81 := by
  have := ZMod.val_lt (X 0); have := ZMod.val_lt (X 1); have := ZMod.val_lt (X 2); have := ZMod.val_lt (X 3); unfold code4; omega
private theorem ray4_ne_zero (i : Fin 40) : ray4 i ≠ 0 := by revert i; decide +kernel
private theorem inv4_left (p : Fin 40 × Bool) :
    inv4Tab ⟨code4 (if p.2 then -ray4 p.1 else ray4 p.1), code4_lt81 _⟩ = p := by revert p; decide +kernel
private theorem vec4_eta (X : Fin 4 → K) : X = ![X 0, X 1, X 2, X 3] := by ext i; fin_cases i <;> rfl
private theorem inv4_right (a b c d : K) (hne : ![a, b, c, d] ≠ (0 : Fin 4 → K)) :
    (let p := inv4Tab ⟨code4 ![a, b, c, d], code4_lt81 _⟩; if p.2 then -ray4 p.1 else ray4 p.1) =
    ![a, b, c, d] := by revert a b c d hne; decide +kernel

def equivNonzero4 : Fin 40 × Bool ≃ {X : Fin 4 → K // X ≠ 0} where
  toFun p := ⟨if p.2 then -ray4 p.1 else ray4 p.1, by cases p.2 <;> [exact ray4_ne_zero p.1; exact neg_ne_zero.mpr (ray4_ne_zero p.1)]⟩
  invFun X := inv4Tab ⟨code4 X.val, code4_lt81 X.val⟩
  left_inv p := inv4_left p
  right_inv X := Subtype.ext (by have hX := X.property; rw [vec4_eta X.val] at hX ⊢; exact inv4_right (X.val 0) (X.val 1) (X.val 2) (X.val 3) hX)

-- ============================================================
-- Part C: 5-Digit Augmented Alternating Pencil & 3-Branch Analysis
-- ============================================================

def xPrev (x : Fin 5 → K) (i : Fin 5) : K := if h : i.val = 0 then 0 else x ⟨i.val - 1, by omega⟩
def xHead (x : Fin 5 → K) : Fin 4 → K := fun i => x i.castSucc
def xExt (X : Fin 4 → K) : Fin 5 → K := fun i => if h : i.val < 4 then X ⟨i.val, h⟩ else 0

theorem xHead_xExt (X : Fin 4 → K) : xHead (xExt X) = X := by ext i; simp [xHead, xExt, i.isLt]
theorem xExt_last (X : Fin 4 → K) : xExt X 4 = 0 := rfl
theorem xExt_xHead {x : Fin 5 → K} (hx4 : x 4 = 0) : xExt (xHead x) = x := by ext i; fin_cases i <;> simp [xExt, xHead, hx4]
theorem xPrev_zero (i : Fin 5) : xPrev 0 i = 0 := by unfold xPrev; split_ifs <;> rfl

def isDrop (x : Fin 5 → K) (i : Fin 5) : Bool := decide (x i = 0 ∧ xPrev x i ≠ 0)
def isFree (x : Fin 5 → K) (i : Fin 5) : Bool := decide (x i = 0 ∧ xPrev x i = 0)
def zeroCount (x : Fin 5 → K) : ℕ := (Finset.univ.filter fun i : Fin 5 => x i = 0).card
def dropCount (x : Fin 5 → K) : ℕ := (Finset.univ.filter fun i : Fin 5 => isDrop x i = true).card
def freeCount (x : Fin 5 → K) : ℕ := (Finset.univ.filter fun i : Fin 5 => isFree x i = true).card
def firstDrop (x : Fin 5 → K) : Fin 5 :=
  if isDrop x 1 then 1 else if isDrop x 2 then 2 else if isDrop x 3 then 3 else 4
def lastDrop (x : Fin 5 → K) : Fin 5 :=
  if isDrop x 4 then 4 else if isDrop x 3 then 3 else if isDrop x 2 then 2 else 1
def isAtt (h0 : Fin 4) (i : Fin 5) : Bool := decide (i = h0.castSucc ∨ i = h0.succ)

theorem ray4_drop_props (i : Fin 40) :
    let x := xExt (ray4 i)
    1 ≤ dropCount x ∧ dropCount x ≤ 2 ∧ zeroCount x = dropCount x + freeCount x ∧
    isDrop x (firstDrop x) = true ∧ firstDrop x ≠ 0 ∧
    (dropCount x = 1 → ∀ t : Fin 5, isDrop x t = true → t = firstDrop x) ∧
    (dropCount x = 2 → isDrop x (lastDrop x) = true ∧ firstDrop x < lastDrop x ∧
      ∀ t : Fin 5, isDrop x t = true → t = firstDrop x ∨ t = lastDrop x) ∧
    ((dropCount x = 2) → (firstDrop x = 1 ∧ lastDrop x = 3) ∨ (firstDrop x = 1 ∧ lastDrop x = 4) ∨ (firstDrop x = 2 ∧ lastDrop x = 4)) ∧
    Fintype.card {t : Fin 5 // x t = 0 ∧ t ≠ firstDrop x} = zeroCount x - 1 := by
  revert i; decide +kernel

theorem ray4_att_props (i : Fin 40) (h0 : Fin 4) :
    let x := xExt (ray4 i)
    ¬(isDrop x h0.castSucc = true ∧ isDrop x h0.succ = true) ∧
    Fintype.card {t : Fin 5 // isFree x t = true ∧ t ≠ h0.castSucc ∧ t ≠ h0.succ} +
      ((if isFree x h0.castSucc then 1 else 0) + (if isFree x h0.succ then 1 else 0)) = freeCount x := by
  revert i h0; decide +kernel

structure Params5 where
  lam : (Fin 3 → K) →ₗ[K] (Fin 5 → K)
  c : Fin 5 → (Fin 5 → K)
  d : Fin 5 → (Fin 5 → K)
  sigma : Fin 5 → K
  e : Fin 3 → K

def zCount (v : Fin 5 → K) : ℕ := (Finset.univ.filter fun r : Fin 13 => v ⬝ᵥ g5 (ray3 r) = 0).card
def kappa (P : Params5) : ℕ := (Finset.univ.filter fun r : Fin 13 => P.lam (ray3 r) ⬝ᵥ g5 (ray3 r) = 0).card
def u0 (P : Params5) : ℕ :=
  (Finset.univ.filter fun r : Fin 13 => P.lam (ray3 r) ⬝ᵥ g5 (ray3 r) = 0 ∧ P.e ⬝ᵥ ray3 r ≠ 0).card
def Valid5 (P : Params5) : Prop :=
  P.d 0 = 0 ∧ Compat5 (P.d 1) (P.d 3) ∧ Compat5 (P.d 1) (P.d 4) ∧ Compat5 (P.d 2) (P.d 4)

theorem zCount_le_13 (v : Fin 5 → K) : zCount v ≤ 13 := by
  unfold zCount; simpa using Finset.card_filter_le (Finset.univ : Finset (Fin 13)) _

theorem sum_nonzero_y (f : (Fin 3 → K) → ℕ) (heven : ∀ y, f (-y) = f y) :
    (∑ y : Fin 3 → K, if y = 0 then 0 else f y) = 2 * ∑ r : Fin 13, f (ray3 r) := by
  have h1 : (∑ y : Fin 3 → K, if y = 0 then 0 else f y) = ∑ y : {y : Fin 3 → K // y ≠ 0}, f y.val := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun y : Fin 3 → K => y ≠ 0) (fun _ => by simp), Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ => by by_cases hy : y = 0 <;> simp [hy]
  rw [h1, ← Fintype.sum_equiv equivNonzero3 (fun p => f (equivNonzero3 p).val) (fun y => f y.val) (fun _ => rfl),
    Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool, equivNonzero3, Equiv.coe_fn_mk, ite_true, Bool.false_eq_true, ite_false, heven]
  rw [two_mul]

theorem sum_y_ind_even (P : (Fin 3 → K) → Prop) [DecidablePred P] (he : ∀ y, P (-y) ↔ P y) :
    (∑ y : Fin 3 → K, if y ≠ 0 ∧ P y then (1 : ℕ) else 0) =
      2 * (Finset.univ.filter fun r : Fin 13 => P (ray3 r)).card := by
  have h := sum_nonzero_y (fun y => if P y then 1 else 0) (fun y => by simp [he y])
  rw [show (∑ y : Fin 3 → K, if y ≠ 0 ∧ P y then (1 : ℕ) else 0) =
    ∑ y : Fin 3 → K, if y = 0 then 0 else if P y then 1 else 0 from
    Finset.sum_congr rfl fun y _ => by by_cases hy : y = 0 <;> simp [hy], h, Finset.card_filter]

theorem sum_y_const_ite (a b : ℕ) : (∑ y : Fin 3 → K, if y = 0 then a else b) = a + 26 * b := by
  have hcard3 : (Finset.univ : Finset (Fin 3 → K)).card = 27 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  have h1 : (∑ y : Fin 3 → K, if y = 0 then a else b) + b = (∑ _ : Fin 3 → K, b) + a := by
    have hs := Finset.add_sum_erase Finset.univ (fun y : Fin 3 → K => if y = 0 then a else b) (Finset.mem_univ 0)
    have hrest : (∑ y ∈ Finset.univ.erase (0 : Fin 3 → K), if y = 0 then a else b) =
        ∑ _ ∈ Finset.univ.erase (0 : Fin 3 → K), b :=
      Finset.sum_congr rfl fun y hy => ite_eq_right (Finset.mem_erase.mp hy).1
    have htot := Finset.add_sum_erase Finset.univ (fun _ : Fin 3 → K => b) (Finset.mem_univ 0)
    rw [← hs, ite_eq_left rfl, hrest]; omega
  rw [Finset.sum_const, hcard3, smul_eq_mul] at h1; omega

structure AugParams (k : ℕ) where
  h0 : Fin 4
  N : Fin k → Fin k → (Fin 4 → K)
  hN : ∀ r s : Fin k, s ≤ r → N r s = 0
  L : Fin k → (Fin 4 → K)
  M : Fin k → (Fin 4 → K)

def augZero : AugParams 0 where
  h0 := 0; N := fun r => Fin.elim0 r; hN := fun r => Fin.elim0 r
  L := fun r => Fin.elim0 r; M := fun r => Fin.elim0 r

abbrev VBase := (Fin 5 → K) × (Fin 5 → K) × K × (Fin 5 → K)
abbrev VAug (k : ℕ) := VBase × (Fin k → K) × (Fin k → K)
abbrev W5 := (Fin 5 → K) × (Fin 3 → K)

def dualOf : W5 ≃ Module.Dual K W5 where
  toFun p :=
    { toFun := fun q => p.1 ⬝ᵥ q.1 + p.2 ⬝ᵥ q.2,
      map_add' := fun q1 q2 => by change p.1 ⬝ᵥ (q1.1 + q2.1) + p.2 ⬝ᵥ (q1.2 + q2.2) = _; rw [dotProduct_add, dotProduct_add]; ring,
      map_smul' := fun a q => by change p.1 ⬝ᵥ (a • q.1) + p.2 ⬝ᵥ (a • q.2) = a * (p.1 ⬝ᵥ q.1 + p.2 ⬝ᵥ q.2); rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring }
  invFun ξ := (fun i => ξ (Pi.single i 1, 0), fun j => ξ (0, Pi.single j 1))
  left_inv p := Prod.ext (by ext _; simp [dotProduct_single]) (by ext _; simp [dotProduct_single])
  right_inv ξ := by
    apply LinearMap.ext; rintro ⟨x', y'⟩
    have hxy : (x', y') =
        (∑ i : Fin 5, x' i • ((Pi.single i (1 : K) : Fin 5 → K), (0 : Fin 3 → K))) +
        (∑ j : Fin 3, y' j • ((0 : Fin 5 → K), (Pi.single j (1 : K) : Fin 3 → K))) := Prod.ext
      (by simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]
          ext k; simp [Finset.sum_apply, Pi.single_apply])
      (by simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]
          ext k; simp [Finset.sum_apply, Pi.single_apply])
    conv_rhs => rw [hxy]
    rw [map_add, map_sum, map_sum]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, dotProduct]
    congr 1 <;> (exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)

def wZ (P : Params5) (p : W5) : Fin 5 → K := P.lam p.2 + ∑ i : Fin 5, p.1 i • P.c i

private theorem form3_add_left (a1 a2 b : Fin 5 → K) : form3 (a1 + a2) b = form3 a1 b + form3 a2 b := by
  ext j; fin_cases j <;> simp [form3] <;> ring
private theorem form3_add_right (a b1 b2 : Fin 5 → K) : form3 a (b1 + b2) = form3 a b1 + form3 a b2 := by
  ext j; fin_cases j <;> simp [form3] <;> ring
private theorem form3_smul_left (s : K) (a b : Fin 5 → K) : form3 (s • a) b = s • form3 a b := by
  ext j; fin_cases j <;> simp [form3] <;> ring
private theorem form3_smul_right (s : K) (a b : Fin 5 → K) : form3 a (s • b) = s • form3 a b := by
  ext j; fin_cases j <;> simp [form3] <;> ring

private def B5AugVal {k : ℕ} (P : Params5) (Q : AugParams k) (v w : VAug k) : W5 :=
  let ((A, B, Z, R), U, T) := v; let ((A', B', Z', R'), U', T') := w
  (fun i =>
    (A i * B' i - B i * A' i) +
    (Z * (P.c i ⬝ᵥ R') - (P.c i ⬝ᵥ R) * Z') +
    (if h : i.val + 1 < 5 then
      let i1 : Fin 5 := ⟨i.val + 1, h⟩
      (Z * B' i1 - B i1 * Z') + (A i1 * (P.d i1 ⬝ᵥ R') - (P.d i1 ⬝ᵥ R) * A' i1)
    else 0) +
    (if h : i.val < 4 then
      let j : Fin 4 := ⟨i.val, h⟩
      (∑ r : Fin k, ∑ s : Fin k, Q.N r s j * (U r * T' s - U' r * T s)) +
      (∑ r : Fin k, Q.L r j * (U r * A' Q.h0.castSucc - U' r * A Q.h0.castSucc)) +
      (∑ r : Fin k, Q.M r j * (U r * A' Q.h0.succ - U' r * A Q.h0.succ))
    else ∑ r : Fin k, (U r * T' r - U' r * T r)),
   fun j =>
    (Z * (P.lam (Pi.single j 1) ⬝ᵥ R') - (P.lam (Pi.single j 1) ⬝ᵥ R) * Z') + form3 R R' j)

private theorem B5AugVal_add_right {k : ℕ} (P : Params5) (Q : AugParams k) (v w1 w2 : VAug k) :
    B5AugVal P Q v (w1 + w2) = B5AugVal P Q v w1 + B5AugVal P Q v w2 := by
  rcases v with ⟨⟨A, B, Z, R⟩, U, T⟩
  rcases w1 with ⟨⟨A1, B1, Z1, R1⟩, U1, T1⟩
  rcases w2 with ⟨⟨A2, B2, Z2, R2⟩, U2, T2⟩
  apply Prod.ext
  · ext i; simp only [B5AugVal, Prod.fst_add, Pi.add_apply, dotProduct_add]
    split_ifs with h1 h2
    · have hN : ∀ j : Fin 4, (∑ r : Fin k, ∑ s : Fin k, Q.N r s j * (U r * (T1 s + T2 s) - (U1 r + U2 r) * T s)) =
          (∑ r : Fin k, ∑ s : Fin k, Q.N r s j * (U r * T1 s - U1 r * T s)) +
          (∑ r : Fin k, ∑ s : Fin k, Q.N r s j * (U r * T2 s - U2 r * T s)) := fun j => by
        simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hL : ∀ j : Fin 4, (∑ r : Fin k, Q.L r j * (U r * (A1 Q.h0.castSucc + A2 Q.h0.castSucc) - (U1 r + U2 r) * A Q.h0.castSucc)) =
          (∑ r : Fin k, Q.L r j * (U r * A1 Q.h0.castSucc - U1 r * A Q.h0.castSucc)) +
          (∑ r : Fin k, Q.L r j * (U r * A2 Q.h0.castSucc - U2 r * A Q.h0.castSucc)) := fun j => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hM : ∀ j : Fin 4, (∑ r : Fin k, Q.M r j * (U r * (A1 Q.h0.succ + A2 Q.h0.succ) - (U1 r + U2 r) * A Q.h0.succ)) =
          (∑ r : Fin k, Q.M r j * (U r * A1 Q.h0.succ - U1 r * A Q.h0.succ)) +
          (∑ r : Fin k, Q.M r j * (U r * A2 Q.h0.succ - U2 r * A Q.h0.succ)) := fun j => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hN, hL, hM]; ring
    · have hT : (∑ r : Fin k, (U r * (T1 r + T2 r) - (U1 r + U2 r) * T r)) =
          (∑ r : Fin k, (U r * T1 r - U1 r * T r)) + (∑ r : Fin k, (U r * T2 r - U2 r * T r)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hT]; ring
    · omega
    · have hT : (∑ r : Fin k, (U r * (T1 r + T2 r) - (U1 r + U2 r) * T r)) =
          (∑ r : Fin k, (U r * T1 r - U1 r * T r)) + (∑ r : Fin k, (U r * T2 r - U2 r * T r)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hT]; ring
  · ext j; simp only [B5AugVal, Prod.snd_add, Pi.add_apply, dotProduct_add, form3_add_right]; ring

private theorem B5AugVal_smul_right {k : ℕ} (P : Params5) (Q : AugParams k) (c : K) (v w : VAug k) :
    B5AugVal P Q v (c • w) = c • B5AugVal P Q v w := by
  rcases v with ⟨⟨A, B, Z, R⟩, U, T⟩
  rcases w with ⟨⟨A', B', Z', R'⟩, U', T'⟩
  apply Prod.ext
  · ext i; simp only [B5AugVal, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, dotProduct_smul, smul_eq_mul]
    split_ifs with h1 h2
    · have hN : ∀ j : Fin 4, (∑ r : Fin k, ∑ s : Fin k, Q.N r s j * (U r * (c * T' s) - c * U' r * T s)) =
          c * ∑ r : Fin k, ∑ s : Fin k, Q.N r s j * (U r * T' s - U' r * T s) := fun j => by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hL : ∀ j : Fin 4, (∑ r : Fin k, Q.L r j * (U r * (c * A' Q.h0.castSucc) - c * U' r * A Q.h0.castSucc)) =
          c * ∑ r : Fin k, Q.L r j * (U r * A' Q.h0.castSucc - U' r * A Q.h0.castSucc) := fun j => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hM : ∀ j : Fin 4, (∑ r : Fin k, Q.M r j * (U r * (c * A' Q.h0.succ) - c * U' r * A Q.h0.succ)) =
          c * ∑ r : Fin k, Q.M r j * (U r * A' Q.h0.succ - U' r * A Q.h0.succ) := fun j => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hN, hL, hM]; ring
    · have hT : (∑ r : Fin k, (U r * (c * T' r) - c * U' r * T r)) = c * ∑ r : Fin k, (U r * T' r - U' r * T r) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hT]; ring
    · omega
    · have hT : (∑ r : Fin k, (U r * (c * T' r) - c * U' r * T r)) = c * ∑ r : Fin k, (U r * T' r - U' r * T r) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hT]; ring
  · ext j; simp only [B5AugVal, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, dotProduct_smul, form3_smul_right, smul_eq_mul]; ring

private theorem B5AugVal_skew {k : ℕ} (P : Params5) (Q : AugParams k) (v w : VAug k) :
    B5AugVal P Q v w = -B5AugVal P Q w v := by
  rcases v with ⟨⟨A, B, Z, R⟩, U, T⟩; rcases w with ⟨⟨A', B', Z', R'⟩, U', T'⟩
  apply Prod.ext
  · ext i; simp only [B5AugVal, Prod.fst_neg, Pi.neg_apply]
    split_ifs with h1 h2
    · have hN : ∀ j : Fin 4, (∑ r : Fin k, ∑ s : Fin k, Q.N r s j * (U r * T' s - U' r * T s)) =
          -(∑ r : Fin k, ∑ s : Fin k, Q.N r s j * (U' r * T s - U r * T' s)) := fun j => by
        simp_rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hL : ∀ j : Fin 4, (∑ r : Fin k, Q.L r j * (U r * A' Q.h0.castSucc - U' r * A Q.h0.castSucc)) =
          -(∑ r : Fin k, Q.L r j * (U' r * A Q.h0.castSucc - U r * A' Q.h0.castSucc)) := fun j => by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hM : ∀ j : Fin 4, (∑ r : Fin k, Q.M r j * (U r * A' Q.h0.succ - U' r * A Q.h0.succ)) =
          -(∑ r : Fin k, Q.M r j * (U' r * A Q.h0.succ - U r * A' Q.h0.succ)) := fun j => by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hN, hL, hM]; ring
    · have hT : (∑ r : Fin k, (U r * T' r - U' r * T r)) = -(∑ r : Fin k, (U' r * T r - U r * T' r)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hT]; ring
    · omega
    · have hT : (∑ r : Fin k, (U r * T' r - U' r * T r)) = -(∑ r : Fin k, (U' r * T r - U r * T' r)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hT]; ring
  · ext j; simp only [B5AugVal, Prod.snd_neg, Pi.neg_apply]; fin_cases j <;> simp [form3] <;> ring

def B5Aug {k : ℕ} (P : Params5) (Q : AugParams k) : VAug k →ₗ[K] VAug k →ₗ[K] W5 where
  toFun v :=
    { toFun := fun w => B5AugVal P Q v w,
      map_add' := fun w1 w2 => B5AugVal_add_right P Q v w1 w2,
      map_smul' := fun c w => B5AugVal_smul_right P Q c v w }
  map_add' v1 v2 := by
    apply LinearMap.ext; intro w; change B5AugVal P Q (v1 + v2) w = B5AugVal P Q v1 w + B5AugVal P Q v2 w
    rw [B5AugVal_skew P Q (v1 + v2) w, B5AugVal_add_right, neg_add, ← B5AugVal_skew P Q v1 w, ← B5AugVal_skew P Q v2 w]
  map_smul' c v := by
    apply LinearMap.ext; intro w; change B5AugVal P Q (c • v) w = c • B5AugVal P Q v w
    rw [B5AugVal_skew P Q (c • v) w, B5AugVal_smul_right, ← smul_neg, ← B5AugVal_skew P Q v w]

def h5Aug (P : Params5) (k : ℕ) : VAug k →ₗ[K] W5 where
  toFun v := (v.1.2.2.1 • P.sigma, v.1.2.2.1 • P.e)
  map_add' _ _ := Prod.ext (by simp [add_smul]) (by simp [add_smul])
  map_smul' _ _ := Prod.ext (by simp [smul_smul]) (by simp [smul_smul])

theorem dualOf_h5Aug (P : Params5) (k : ℕ) (p : W5) (v : VAug k) :
    dualOf p (h5Aug P k v) = v.1.2.2.1 * (P.sigma ⬝ᵥ p.1 + P.e ⬝ᵥ p.2) := by
  rcases p with ⟨x, y⟩
  simp only [dualOf, h5Aug, Equiv.coe_fn_mk, LinearMap.coe_mk, AddHom.coe_mk,
    dotProduct_smul, smul_eq_mul, dotProduct_comm x P.sigma, dotProduct_comm y P.e]; ring

theorem B5Aug_alt {k : ℕ} (P : Params5) (Q : AugParams k) (v : VAug k) : B5Aug P Q v v = 0 := by
  change B5AugVal P Q v v = (0, 0); apply Prod.ext
  · ext i; simp only [B5AugVal, Pi.zero_apply]
    split_ifs <;> simp [sub_self] <;> ring
  · ext j; simp only [B5AugVal, Pi.zero_apply, form3_self]; ring

private def omegaFact {k : ℕ} (P : Params5) (Q : AugParams k) (p : W5) (v w : VAug k) : K :=
  let (x, y) := p; let ((A, B, Z, R), U, T) := v; let ((A', B', Z', R'), U', T') := w; let X := xHead x
  (∑ i : Fin 5, A i * (x i * B' i + xPrev x i * (P.d i ⬝ᵥ R') -
    (if i = Q.h0.castSucc then ∑ r : Fin k, (Q.L r ⬝ᵥ X) * U' r else 0) -
    (if i = Q.h0.succ then ∑ r : Fin k, (Q.M r ⬝ᵥ X) * U' r else 0))) -
  (∑ i : Fin 5, B i * (x i * A' i + xPrev x i * Z')) +
  Z * ((∑ i : Fin 5, xPrev x i * B' i) + wZ P p ⬝ᵥ R') +
  R ⬝ᵥ (E5 y *ᵥ R' - Z' • wZ P p - ∑ i : Fin 5, (xPrev x i * A' i) • P.d i) +
  (∑ r : Fin k, U r * (x 4 * T' r + (∑ s : Fin k, (Q.N r s ⬝ᵥ X) * T' s) +
    (Q.L r ⬝ᵥ X) * A' Q.h0.castSucc + (Q.M r ⬝ᵥ X) * A' Q.h0.succ)) -
  (∑ s : Fin k, T s * (x 4 * U' s + ∑ r : Fin k, (Q.N r s ⬝ᵥ X) * U' r))

private theorem dualOf_B5Aug_fact {k : ℕ} (P : Params5) (Q : AugParams k) (p : W5) (v w : VAug k) :
    dualOf p (B5Aug P Q v w) = omegaFact P Q p v w := by
  rcases p with ⟨x, y⟩; rcases v with ⟨⟨A, B, Z, R⟩, U, T⟩; rcases w with ⟨⟨A', B', Z', R'⟩, U', T'⟩
  have hshift : ∀ f : Fin 5 → K, (∑ i : Fin 5, x i * if h : i.val + 1 < 5 then f ⟨i.val + 1, h⟩ else 0) =
      ∑ i : Fin 5, xPrev x i * f i := fun f => by
    simp only [Fin.sum_univ_five, xPrev]; simp
  have hsplit4 : ∀ (g : Fin 4 → K) (c : K),
      (∑ i : Fin 5, x i * if h : i.val < 4 then g ⟨i.val, h⟩ else c) =
      (∑ j : Fin 4, xHead x j * g j) + x 4 * c := fun g c => by
    rw [Fin.sum_univ_five, Fin.sum_univ_four]; simp [xHead]
  have hy_lam : ∀ v5 : Fin 5 → K, (∑ j : Fin 3, y j * (P.lam (Pi.single j 1) ⬝ᵥ v5)) = P.lam y ⬝ᵥ v5 := fun v5 => by
    have hy : y = ∑ j : Fin 3, y j • Pi.single j (1 : K) := by ext t; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy]
    rw [map_sum, sum_dotProduct]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]
  have hLhs : dualOf (x, y) (B5Aug P Q ((A, B, Z, R), U, T) ((A', B', Z', R'), U', T')) =
      (∑ i : Fin 5, x i * (A i * B' i - B i * A' i)) +
      (∑ i : Fin 5, xPrev x i * (Z * B' i - B i * Z')) +
      (∑ i : Fin 5, xPrev x i * (A i * (P.d i ⬝ᵥ R') - (P.d i ⬝ᵥ R) * A' i)) +
      (Z * (wZ P (x, y) ⬝ᵥ R') - (wZ P (x, y) ⬝ᵥ R) * Z') +
      (R ⬝ᵥ (E5 y *ᵥ R')) +
      (∑ r : Fin k, x 4 * (U r * T' r - U' r * T r)) +
      (∑ r : Fin k, ∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * (U r * T' s - U' r * T s)) +
      (∑ r : Fin k, (Q.L r ⬝ᵥ xHead x) * (U r * A' Q.h0.castSucc - U' r * A Q.h0.castSucc)) +
      (∑ r : Fin k, (Q.M r ⬝ᵥ xHead x) * (U r * A' Q.h0.succ - U' r * A Q.h0.succ)) := by
    rw [show dualOf (x, y) (B5Aug P Q ((A, B, Z, R), U, T) ((A', B', Z', R'), U', T')) =
      (∑ i : Fin 5, x i * (B5AugVal P Q ((A, B, Z, R), U, T) ((A', B', Z', R'), U', T')).1 i) +
      (∑ j : Fin 3, y j * (B5AugVal P Q ((A, B, Z, R), U, T) ((A', B', Z', R'), U', T')).2 j) from rfl]
    dsimp only [B5AugVal]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hshift (fun i => Z * B' i - B i * Z' + (A i * (P.d i ⬝ᵥ R') - (P.d i ⬝ᵥ R) * A' i)),
      hsplit4 (fun j => (∑ r : Fin k, ∑ s : Fin k, Q.N r s j * (U r * T' s - U' r * T s)) +
        (∑ r : Fin k, Q.L r j * (U r * A' Q.h0.castSucc - U' r * A Q.h0.castSucc)) +
        (∑ r : Fin k, Q.M r j * (U r * A' Q.h0.succ - U' r * A Q.h0.succ))) _]
    simp only [mul_add, Finset.sum_add_distrib]
    have hdotN : (∑ j : Fin 4, xHead x j * ∑ r : Fin k, ∑ s : Fin k, Q.N r s j * (U r * T' s - U' r * T s)) =
        ∑ r : Fin k, ∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * (U r * T' s - U' r * T s) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_; simp only [dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hdotLM : ∀ (f : Fin k → Fin 4 → K) (c : Fin k → K),
        (∑ j : Fin 4, xHead x j * ∑ r : Fin k, f r j * c r) = ∑ r : Fin k, (f r ⬝ᵥ xHead x) * c r := fun f c => by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_; simp only [dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hwZR : ∀ v5 : Fin 5 → K, wZ P (x, y) ⬝ᵥ v5 = P.lam y ⬝ᵥ v5 + ∑ i : Fin 5, x i * (P.c i ⬝ᵥ v5) := fun v5 => by
      rw [wZ, add_dotProduct, sum_dotProduct]; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]
    have hsub1 : (∑ i : Fin 5, x i * (Z * (P.c i ⬝ᵥ R') - (P.c i ⬝ᵥ R) * Z')) =
        Z * (∑ i : Fin 5, x i * (P.c i ⬝ᵥ R')) - (∑ i : Fin 5, x i * (P.c i ⬝ᵥ R)) * Z' := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hsub2 : (∑ j : Fin 3, y j * (Z * (P.lam (Pi.single j 1) ⬝ᵥ R') - (P.lam (Pi.single j 1) ⬝ᵥ R) * Z')) =
        Z * (P.lam y ⬝ᵥ R') - (P.lam y ⬝ᵥ R) * Z' := by
      rw [← hy_lam R', ← hy_lam R, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hform : (∑ j : Fin 3, y j * form3 R R' j) = R ⬝ᵥ (E5 y *ᵥ R') := (dot_E5_eq_dot_form3 y R R').symm
    have hx4s : x 4 * ∑ r : Fin k, (U r * T' r - U' r * T r) = ∑ r : Fin k, x 4 * (U r * T' r - U' r * T r) :=
      Finset.mul_sum _ _ _
    rw [hdotN, hdotLM Q.L, hdotLM Q.M, hsub1, hsub2, hform, hx4s, hwZR R', hwZR R]
    ring
  rw [hLhs]; dsimp only [omegaFact]
  have h1 : (∑ i : Fin 5, x i * (A i * B' i - B i * A' i)) = (∑ i : Fin 5, A i * (x i * B' i)) - ∑ i : Fin 5, B i * (x i * A' i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ i : Fin 5, xPrev x i * (Z * B' i - B i * Z')) = Z * (∑ i : Fin 5, xPrev x i * B' i) - ∑ i : Fin 5, B i * (xPrev x i * Z') := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h3 : (∑ i : Fin 5, xPrev x i * (A i * (P.d i ⬝ᵥ R') - (P.d i ⬝ᵥ R) * A' i)) =
      (∑ i : Fin 5, A i * (xPrev x i * (P.d i ⬝ᵥ R'))) - ∑ i : Fin 5, xPrev x i * (A' i * (P.d i ⬝ᵥ R)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : R ⬝ᵥ (E5 y *ᵥ R' - Z' • wZ P (x, y) - ∑ i : Fin 5, (xPrev x i * A' i) • P.d i) =
      R ⬝ᵥ (E5 y *ᵥ R') - (wZ P (x, y) ⬝ᵥ R) * Z' - ∑ i : Fin 5, xPrev x i * (A' i * (P.d i ⬝ᵥ R)) := by
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm R (wZ P (x, y)), dotProduct_sum]
    congr 1; · ring
    exact Finset.sum_congr rfl fun _ _ => by rw [dotProduct_smul, smul_eq_mul, dotProduct_comm R (P.d _)]; ring
  have h5 : (∑ r : Fin k, x 4 * (U r * T' r - U' r * T r)) = (∑ r : Fin k, U r * (x 4 * T' r)) - ∑ s : Fin k, T s * (x 4 * U' s) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hN : (∑ r : Fin k, ∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * (U r * T' s - U' r * T s)) =
      (∑ r : Fin k, U r * ∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * T' s) -
      ∑ s : Fin k, T s * ∑ r : Fin k, (Q.N r s ⬝ᵥ xHead x) * U' r := by
    have ha : (∑ r : Fin k, U r * ∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * T' s) =
        ∑ r : Fin k, ∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * (U r * T' s) :=
      Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hb : (∑ s : Fin k, T s * ∑ r : Fin k, (Q.N r s ⬝ᵥ xHead x) * U' r) =
        ∑ r : Fin k, ∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * (U' r * T s) := by
      calc _ = ∑ s : Fin k, ∑ r : Fin k, (Q.N r s ⬝ᵥ xHead x) * (U' r * T s) :=
            Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := Finset.sum_comm
    rw [ha, hb, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hLM : ∀ (j : Fin 5) (f : Fin k → Fin 4 → K),
      (∑ r : Fin k, (f r ⬝ᵥ xHead x) * (U r * A' j - U' r * A j)) =
      (∑ r : Fin k, U r * ((f r ⬝ᵥ xHead x) * A' j)) -
      ∑ i : Fin 5, A i * if i = j then ∑ r : Fin k, (f r ⬝ᵥ xHead x) * U' r else 0 := fun j f => by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3, hR, h5, hN, hLM Q.h0.castSucc Q.L, hLM Q.h0.succ Q.M]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

theorem B5Aug_ne_zero {k : ℕ} (P : Params5) (Q : AugParams k) : B5Aug P Q ≠ 0 := by
  intro hz
  let e0 : Fin 5 → K := Pi.single (0 : Fin 5) (1 : K)
  have h0 : dualOf (e0, 0) (B5Aug P Q ((e0, 0, 0, 0), 0, 0) ((0, e0, 0, 0), 0, 0)) = 0 := by
    rw [hz, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  rw [dualOf_B5Aug_fact] at h0
  have h1 : omegaFact P Q (e0, 0) ((e0, 0, 0, 0), 0, 0) ((0, e0, 0, 0), 0, 0) = 1 := by
    simp [omegaFact, e0, Pi.single_apply, E5_zero]
  rw [h1] at h0; exact one_ne_zero h0

def IsRad {k : ℕ} (P : Params5) (Q : AugParams k) (p : W5) (w : VAug k) : Prop :=
  let (x, y) := p; let ((A, B, Z, R), U, T) := w; let X := xHead x
  (∀ s : Fin k, x 4 * U s + ∑ r : Fin k, (Q.N r s ⬝ᵥ X) * U r = 0) ∧
  (∀ r : Fin k, x 4 * T r + (∑ s : Fin k, (Q.N r s ⬝ᵥ X) * T s) +
      (Q.L r ⬝ᵥ X) * A Q.h0.castSucc + (Q.M r ⬝ᵥ X) * A Q.h0.succ = 0) ∧
  (∀ i : Fin 5, x i * A i + xPrev x i * Z = 0) ∧
  (∀ i : Fin 5, x i * B i + xPrev x i * (P.d i ⬝ᵥ R) =
      (if i = Q.h0.castSucc then ∑ r : Fin k, (Q.L r ⬝ᵥ X) * U r else 0) +
      (if i = Q.h0.succ then ∑ r : Fin k, (Q.M r ⬝ᵥ X) * U r else 0)) ∧
  ((∑ i : Fin 5, xPrev x i * B i) + wZ P p ⬝ᵥ R = 0) ∧
  (E5 y *ᵥ R = Z • wZ P p + ∑ i : Fin 5, (xPrev x i * A i) • P.d i)

theorem mem_radical_aug_iff {k : ℕ} (P : Params5) (Q : AugParams k) (p : W5) (w : VAug k) :
    w ∈ Orthog.radical (B5Aug P Q) (dualOf p) ↔ IsRad P Q p w := by
  rw [Orthog.mem_radical]; simp_rw [dualOf_B5Aug_fact]
  rcases p with ⟨x, y⟩; rcases w with ⟨⟨A, B, Z, R⟩, U, T⟩
  constructor
  · intro hall; refine ⟨fun s => ?_, fun r => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have h := hall ((0, 0, 0, 0), 0, Pi.single s 1)
      simp only [omegaFact, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, zero_add,
        zero_dotProduct, Pi.single_apply, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, zero_sub, neg_eq_zero] at h; exact h
    · simpa [omegaFact, Pi.single_apply] using hall ((0, 0, 0, 0), Pi.single r 1, 0)
    · have h := hall ((0, Pi.single i 1, 0, 0), 0, 0)
      simp only [omegaFact, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Pi.single_apply, ite_mul,
        one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_sub, add_zero,
        zero_dotProduct, sub_zero, neg_eq_zero] at h; exact h
    · have h := hall ((Pi.single i 1, 0, 0, 0), 0, 0)
      simp only [omegaFact, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Pi.zero_apply, Finset.sum_const_zero, sub_zero, zero_dotProduct, add_zero] at h
      exact eq_of_sub_eq_zero (by simpa [sub_sub] using h)
    · simpa [omegaFact] using hall ((0, 0, 1, 0), 0, 0)
    · ext a
      have h := hall ((0, 0, 0, Pi.single a 1), 0, 0)
      simp only [omegaFact, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, zero_add,
        single_dotProduct, one_mul, add_zero] at h
      exact sub_eq_zero.mp (by simpa [Pi.sub_apply, Pi.add_apply, sub_sub] using h)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ v
    have h4' : ∀ i : Fin 5, x i * B i + xPrev x i * (P.d i ⬝ᵥ R) -
        (if i = Q.h0.castSucc then ∑ r : Fin k, (Q.L r ⬝ᵥ xHead x) * U r else 0) -
        (if i = Q.h0.succ then ∑ r : Fin k, (Q.M r ⬝ᵥ xHead x) * U r else 0) = 0 := fun i => by rw [h4 i]; ring
    have h6' : E5 y *ᵥ R - Z • wZ P (x, y) - ∑ i : Fin 5, (xPrev x i * A i) • P.d i = 0 := by rw [h6]; abel
    simp only [omegaFact, h1, h2, h3, h4', h5, h6', mul_zero, Finset.sum_const_zero, dotProduct_zero, sub_zero, add_zero]

theorem contribution_neg {k : ℕ} (P : Params5) (Q : AugParams k) (a : K) (p : W5) :
    Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (-p)) =
      Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf p) := by
  have hneg : dualOf (-p) = -dualOf p := by
    apply LinearMap.ext; rintro ⟨x', y'⟩; rcases p with ⟨x, y⟩
    simp only [dualOf, Equiv.coe_fn_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
      Prod.fst_neg, Prod.snd_neg, neg_dotProduct]; ring
  have hrad : Orthog.radical (B5Aug P Q) (dualOf (-p)) = Orthog.radical (B5Aug P Q) (dualOf p) := by
    ext w; simp only [Orthog.mem_radical, hneg, LinearMap.neg_apply, neg_eq_zero]
  unfold Orthog.contribution; rw [hrad, hneg]
  have hiff : (∀ w ∈ Orthog.radical (B5Aug P Q) (dualOf p), a * (-dualOf p) (h5Aug P k w) = 0) ↔
      (∀ w ∈ Orthog.radical (B5Aug P Q) (dualOf p), a * dualOf p (h5Aug P k w) = 0) :=
    forall₂_congr fun _ _ => by simp only [LinearMap.neg_apply, mul_neg, neg_eq_zero]
  by_cases h : ∀ w ∈ Orthog.radical (B5Aug P Q) (dualOf p), a * dualOf p (h5Aug P k w) = 0
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

theorem mass_augZero_eq_of_bilin (P : Params5)
    (B0 : VBase →ₗ[K] VBase →ₗ[K] W5) (h0 : VBase →ₗ[K] W5)
    (hB : ∀ v w : VBase, B5Aug P augZero (v, Fin.elim0, Fin.elim0) (w, Fin.elim0, Fin.elim0) = B0 v w)
    (hh : ∀ v : VBase, h5Aug P 0 (v, Fin.elim0, Fin.elim0) = h0 v) (a : K) :
    Orthog.mass (B5Aug P augZero) (h5Aug P 0) a = Orthog.mass B0 h0 a := by
  unfold Orthog.mass; refine Finset.sum_congr rfl fun ξ _ => ?_
  let e : Orthog.radical (B5Aug P augZero) ξ ≃ Orthog.radical B0 ξ :=
    { toFun := fun w => ⟨w.val.1, (Orthog.mem_radical B0 ξ _).mpr fun v => by
        rw [← hB v w.val.1]
        have heq : (w.val.1, Fin.elim0, Fin.elim0) = w.val :=
          Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
        rw [heq]; exact (Orthog.mem_radical (B5Aug P augZero) ξ _).mp w.property _⟩,
      invFun := fun w => ⟨(w.val, Fin.elim0, Fin.elim0), (Orthog.mem_radical (B5Aug P augZero) ξ _).mpr fun v => by
        have heq : (v.1, Fin.elim0, Fin.elim0) = v :=
          Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
        rw [← heq, hB]; exact (Orthog.mem_radical B0 ξ _).mp w.property v.1⟩,
      left_inv := fun w => Subtype.ext (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))),
      right_inv := fun _ => rfl }
  have hiff : (∀ w ∈ Orthog.radical (B5Aug P augZero) ξ, a * ξ (h5Aug P 0 w) = 0) ↔
      (∀ w ∈ Orthog.radical B0 ξ, a * ξ (h0 w) = 0) :=
    ⟨fun h w hw => by rw [← hh w]; exact h (e.symm ⟨w, hw⟩).val (e.symm ⟨w, hw⟩).property,
     fun h w hw => by
       have heq : (w.1, Fin.elim0, Fin.elim0) = w :=
         Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
       rw [← heq, hh]; exact h (e ⟨w, hw⟩).val (e ⟨w, hw⟩).property⟩
  unfold Orthog.contribution; rw [Nat.card_congr e]
  by_cases hc : ∀ w ∈ Orthog.radical B0 ξ, a * ξ (h0 w) = 0
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]

-- ------------------------------------------------------------
-- Branch 1 (x 4 ≠ 0) and Branch 2 (x = 0)
-- ------------------------------------------------------------

private def solveTStep {k : ℕ} (Q : AugParams k) (x : Fin 5 → K) (A : Fin 5 → K) (prev : Fin k → K) (r : Fin k) : K :=
  -(x 4)⁻¹ * ((∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * prev s) +
    (Q.L r ⬝ᵥ xHead x) * A Q.h0.castSucc + (Q.M r ⬝ᵥ xHead x) * A Q.h0.succ)

private def solveTIter {k : ℕ} (Q : AugParams k) (x : Fin 5 → K) (A : Fin 5 → K) : ℕ → (Fin k → K)
  | 0 => 0
  | m + 1 => solveTStep Q x A (solveTIter Q x A m)

private theorem solveTIter_stable {k : ℕ} (Q : AugParams k) (x : Fin 5 → K) (A : Fin 5 → K) :
    ∀ m : ℕ, ∀ r : Fin k, k ≤ r.val + m → solveTIter Q x A (m + 1) r = solveTIter Q x A m r := by
  intro m; induction m with
  | zero => intro r hr; omega
  | succ m ih =>
    intro r hr; change solveTStep Q x A (solveTIter Q x A (m + 1)) r = solveTStep Q x A (solveTIter Q x A m) r
    unfold solveTStep; congr 3; exact Finset.sum_congr rfl fun s _ => by
      by_cases hrs : s ≤ r
      · rw [Q.hN r s hrs, zero_dotProduct, zero_mul, zero_mul]
      · rw [ih s (by have : r.val < s.val := lt_of_not_ge hrs; omega)]

private theorem solveTIter_solves {k : ℕ} (Q : AugParams k) (x : Fin 5 → K) (hx4 : x 4 ≠ 0) (A : Fin 5 → K) (r : Fin k) :
    x 4 * solveTIter Q x A k r + (∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * solveTIter Q x A k s) +
      (Q.L r ⬝ᵥ xHead x) * A Q.h0.castSucc + (Q.M r ⬝ᵥ xHead x) * A Q.h0.succ = 0 := by
  have hfix : solveTIter Q x A k r = solveTStep Q x A (solveTIter Q x A k) r := (solveTIter_stable Q x A k r (by omega)).symm
  rw [hfix]; unfold solveTStep
  have hcancel : x 4 * (x 4)⁻¹ = 1 := mul_inv_cancel₀ hx4
  linear_combination -((∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * solveTIter Q x A k s) +
    (Q.L r ⬝ᵥ xHead x) * A Q.h0.castSucc + (Q.M r ⬝ᵥ xHead x) * A Q.h0.succ) * hcancel

private theorem T_eq_solveTIter {k : ℕ} (Q : AugParams k) (x : Fin 5 → K) (hx4 : x 4 ≠ 0) (A : Fin 5 → K) (T : Fin k → K)
    (hT : ∀ r : Fin k, x 4 * T r + (∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * T s) +
      (Q.L r ⬝ᵥ xHead x) * A Q.h0.castSucc + (Q.M r ⬝ᵥ xHead x) * A Q.h0.succ = 0) : T = solveTIter Q x A k := by
  have hstep : ∀ m : ℕ, ∀ r : Fin k, k ≤ r.val + m → T r = solveTIter Q x A k r := by
    intro m; induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr; have h1 := hT r; have h2 := solveTIter_solves Q x hx4 A r
      have hsum : (∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * T s) = ∑ s : Fin k, (Q.N r s ⬝ᵥ xHead x) * solveTIter Q x A k s :=
        Finset.sum_congr rfl fun s _ => by
          by_cases hrs : s ≤ r
          · rw [Q.hN r s hrs, zero_dotProduct, zero_mul, zero_mul]
          · rw [ih s (by have : r.val < s.val := lt_of_not_ge hrs; omega)]
      rw [hsum] at h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1 - h2 : x 4 * (T r - solveTIter Q x A k r) = 0)).resolve_left hx4)
  ext r; exact hstep k r (by omega)

private theorem U_eq_zero_of_x4_ne {k : ℕ} (Q : AugParams k) (x : Fin 5 → K) (hx4 : x 4 ≠ 0) (U : Fin k → K)
    (hU : ∀ s : Fin k, x 4 * U s + ∑ r : Fin k, (Q.N r s ⬝ᵥ xHead x) * U r = 0) : U = 0 := by
  have hstep : ∀ n : ℕ, ∀ s : Fin k, s.val < n → U s = 0 := by
    intro n; induction n with
    | zero => intro s hs; omega
    | succ n ih =>
      intro s hs; have h1 := hU s
      have hsum : (∑ r : Fin k, (Q.N r s ⬝ᵥ xHead x) * U r) = 0 := Finset.sum_eq_zero fun r _ => by
        by_cases hsr : s ≤ r
        · rw [Q.hN r s hsr, zero_dotProduct, zero_mul]
        · rw [ih r (by have : r.val < s.val := lt_of_not_ge hsr; omega), mul_zero]
      rw [hsum, add_zero] at h1; exact (mul_eq_zero.mp h1).resolve_left hx4
  ext s; exact hstep k s s.isLt

theorem contrib_aug_x4_ne {k : ℕ} (P : Params5) (Q : AugParams k) (a : K) (x : Fin 5 → K) (hx4 : x 4 ≠ 0) (y : Fin 3 → K) :
    Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (x, y)) =
      Orthog.contribution (B5Aug P augZero) (h5Aug P 0) a (dualOf (x, y)) := by
  let e : Orthog.radical (B5Aug P Q) (dualOf (x, y)) ≃ Orthog.radical (B5Aug P augZero) (dualOf (x, y)) :=
    { toFun := fun w =>
        let hw := (mem_radical_aug_iff P Q (x, y) w.val).mp w.property
        have hU0 : w.val.2.1 = 0 := U_eq_zero_of_x4_ne Q x hx4 w.val.2.1 hw.1
        ⟨(w.val.1, Fin.elim0, Fin.elim0), (mem_radical_aug_iff P augZero (x, y) _).mpr
          ⟨fun s => Fin.elim0 s, fun r => Fin.elim0 r, hw.2.2.1, fun i => by simpa [hU0] using hw.2.2.2.1 i, hw.2.2.2.2.1, hw.2.2.2.2.2⟩⟩,
      invFun := fun w0 =>
        let hw0 := (mem_radical_aug_iff P augZero (x, y) w0.val).mp w0.property
        ⟨(w0.val.1, 0, solveTIter Q x w0.val.1.1 k), (mem_radical_aug_iff P Q (x, y) _).mpr
          ⟨fun _ => by simp, solveTIter_solves Q x hx4 w0.val.1.1, hw0.2.2.1,
           fun i => by simpa using hw0.2.2.2.1 i, hw0.2.2.2.2.1, hw0.2.2.2.2.2⟩⟩,
      left_inv := fun ⟨⟨v0, U, T⟩, hw⟩ => Subtype.ext (by
        have hrad := (mem_radical_aug_iff P Q (x, y) (v0, U, T)).mp hw
        exact Prod.ext rfl (Prod.ext (U_eq_zero_of_x4_ne Q x hx4 U hrad.1).symm (T_eq_solveTIter Q x hx4 v0.1 T hrad.2.1).symm)),
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => Subtype.ext (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))) }
  have hiff : (∀ w ∈ Orthog.radical (B5Aug P Q) (dualOf (x, y)), a * dualOf (x, y) (h5Aug P k w) = 0) ↔
      (∀ w0 ∈ Orthog.radical (B5Aug P augZero) (dualOf (x, y)), a * dualOf (x, y) (h5Aug P 0 w0) = 0) :=
    ⟨fun h w0 hw0 => by simpa [e, dualOf_h5Aug] using h (e.symm ⟨w0, hw0⟩).val (e.symm ⟨w0, hw0⟩).property,
     fun h w hw => by simpa [e, dualOf_h5Aug] using h (e ⟨w, hw⟩).val (e ⟨w, hw⟩).property⟩
  unfold Orthog.contribution; rw [Nat.card_congr e]
  by_cases hc : ∀ w0 ∈ Orthog.radical (B5Aug P augZero) (dualOf (x, y)), a * dualOf (x, y) (h5Aug P 0 w0) = 0
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]

theorem contrib_aug_x_zero {k : ℕ} (P : Params5) (Q : AugParams k) (a : K) (y : Fin 3 → K) :
    Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (0, y)) =
      9 ^ k * Orthog.contribution (B5Aug P augZero) (h5Aug P 0) a (dualOf (0, y)) := by
  have hx0 : xHead (0 : Fin 5 → K) = 0 := rfl
  let e : Orthog.radical (B5Aug P Q) (dualOf (0, y)) ≃
      Orthog.radical (B5Aug P augZero) (dualOf (0, y)) × (Fin k → K) × (Fin k → K) :=
    { toFun := fun w =>
        let hw := (mem_radical_aug_iff P Q (0, y) w.val).mp w.property
        (⟨(w.val.1, Fin.elim0, Fin.elim0), (mem_radical_aug_iff P augZero (0, y) _).mpr
          ⟨fun s => Fin.elim0 s, fun r => Fin.elim0 r, hw.2.2.1, fun _ => by simp [xPrev_zero], hw.2.2.2.2.1, hw.2.2.2.2.2⟩⟩, w.val.2.1, w.val.2.2),
      invFun := fun p =>
        let hw0 := (mem_radical_aug_iff P augZero (0, y) p.1.val).mp p.1.property
        ⟨(p.1.val.1, p.2.1, p.2.2), (mem_radical_aug_iff P Q (0, y) _).mpr
          ⟨fun _ => by simp [hx0], fun _ => by simp [hx0], hw0.2.2.1,
           fun _ => by simp [hx0, xPrev_zero], hw0.2.2.2.2.1, hw0.2.2.2.2.2⟩⟩,
      left_inv := fun _ => rfl,
      right_inv := fun ⟨⟨⟨_, _, _⟩, _⟩, _, _⟩ =>
        Prod.ext (Subtype.ext (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))) rfl }
  have hcard : Nat.card (Orthog.radical (B5Aug P Q) (dualOf (0, y))) =
      9 ^ k * Nat.card (Orthog.radical (B5Aug P augZero) (dualOf (0, y))) := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    have h9 : 3 ^ k * 3 ^ k = 9 ^ k := by rw [← mul_pow]; norm_num
    rw [← mul_assoc, mul_comm (Nat.card _), mul_assoc, mul_comm (Nat.card _), ← mul_assoc, h9]
  have hiff : (∀ w ∈ Orthog.radical (B5Aug P Q) (dualOf (0, y)), a * dualOf (0, y) (h5Aug P k w) = 0) ↔
      (∀ w0 ∈ Orthog.radical (B5Aug P augZero) (dualOf (0, y)), a * dualOf (0, y) (h5Aug P 0 w0) = 0) :=
    ⟨fun h w0 hw0 => h (e.symm (⟨w0, hw0⟩, 0, 0)).val (e.symm (⟨w0, hw0⟩, 0, 0)).property,
     fun h w hw => h (e ⟨w, hw⟩).1.val (e ⟨w, hw⟩).1.property⟩
  unfold Orthog.contribution; rw [hcard]
  by_cases hc : ∀ w0 ∈ Orthog.radical (B5Aug P augZero) (dualOf (0, y)), a * dualOf (0, y) (h5Aug P 0 w0) = 0
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc, mul_zero]

private theorem base_x_zero_point (P : Params5) (y : Fin 3 → K) :
    Orthog.contribution (B5Aug P augZero) (h5Aug P 0) 0 (dualOf (0, y)) =
      59049 * (if y = 0 then 729 else if P.lam y ⬝ᵥ g5 y = 0 then 9 else 1) ∧
    Orthog.contribution (B5Aug P augZero) (h5Aug P 0) 1 (dualOf (0, y)) +
      (if y ≠ 0 ∧ P.lam y ⬝ᵥ g5 y = 0 ∧ P.e ⬝ᵥ y ≠ 0 then 9 * 59049 else 0) =
      Orthog.contribution (B5Aug P augZero) (h5Aug P 0) 0 (dualOf (0, y)) := by
  have hwZ0 : wZ P (0, y) = P.lam y := by simp [wZ]
  let e : Orthog.radical (B5Aug P augZero) (dualOf (0, y)) ≃ ((Fin 5 → K) × (Fin 5 → K)) × Border1 y (P.lam y) :=
    { toFun := fun u =>
        let hw := (mem_radical_aug_iff P augZero (0, y) u.val).mp u.property
        ((u.val.1.1, u.val.1.2.1), ⟨(u.val.1.2.2.1, u.val.1.2.2.2),
          by simpa [xPrev_zero, hwZ0] using hw.2.2.2.2.1, by simpa [xPrev_zero, hwZ0] using hw.2.2.2.2.2⟩),
      invFun := fun q =>
        ⟨((q.1.1, q.1.2, q.2.val.1, q.2.val.2), Fin.elim0, Fin.elim0),
          (mem_radical_aug_iff P augZero (0, y) _).mpr ⟨fun s => Fin.elim0 s, fun r => Fin.elim0 r, fun _ => by simp [xPrev_zero],
            fun _ => by simp [xPrev_zero], by simpa [xPrev_zero, hwZ0] using q.2.property.1,
            by simpa [xPrev_zero, hwZ0] using q.2.property.2⟩⟩,
      left_inv := fun ⟨⟨⟨_, _, _, _⟩, _, _⟩, _⟩ => Subtype.ext (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))),
      right_inv := fun _ => rfl }
  have hcard : Nat.card (Orthog.radical (B5Aug P augZero) (dualOf (0, y))) = 59049 * Nat.card (Border1 y (P.lam y)) := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; norm_num
  have hact : (∀ u ∈ Orthog.radical (B5Aug P augZero) (dualOf (0, y)), (1 : K) * dualOf (0, y) (h5Aug P 0 u) = 0) ↔
      (∀ q : Border1 y (P.lam y), q.val.1 * (P.e ⬝ᵥ y) = 0) :=
    ⟨fun h q => by simpa [e, dualOf_h5Aug] using h (e.symm ((0, 0), q)).val (e.symm ((0, 0), q)).property,
     fun h u hu => by simpa [e, dualOf_h5Aug] using h (e ⟨u, hu⟩).2⟩
  have hc0 : Orthog.contribution (B5Aug P augZero) (h5Aug P 0) 0 (dualOf (0, y)) = 59049 * Nat.card (Border1 y (P.lam y)) := by
    simp [Orthog.contribution, hcard]
  by_cases hy : y = 0
  · subst hy; have hb := card_border1_y_zero_zero
    rw [map_zero] at hcard hc0 hact ⊢
    refine ⟨by rw [hc0, hb.1]; simp, ?_⟩
    unfold Orthog.contribution; rw [ite_eq_left (hact.mpr fun _ => by simp), hcard, hb.1]; simp
  · by_cases hg : P.lam y ⬝ᵥ g5 y = 0
    · have hb := card_border1_y_ne_zero_zero y hy (P.lam y) hg
      refine ⟨by rw [hc0, hb.1]; simp [hy, hg], ?_⟩
      unfold Orthog.contribution; rw [hcard, hb.1]
      by_cases he : P.e ⬝ᵥ y = 0
      · rw [ite_eq_left (hact.mpr fun _ => by simp [he])]; simp [hy, hg, he]
      · obtain ⟨q, hq⟩ := hb.2
        rw [ite_eq_right (fun h => absurd (mul_eq_zero.mp (hact.mp h q)) (by tauto))]; simp [hy, hg, he]
    · have hb := card_border1_y_ne_zero_ne y hy (P.lam y) hg
      refine ⟨by rw [hc0, hb.1]; simp [hy, hg], ?_⟩
      unfold Orthog.contribution; rw [ite_eq_left (hact.mpr fun q => by rw [hb.2 q, zero_mul]), hcard, hb.1]; simp [hy, hg]

theorem sum_base_x_zero_0 (P : Params5) :
    (∑ y : Fin 3 → K, Orthog.contribution (B5Aug P augZero) (h5Aug P 0) 0 (dualOf (0, y))) =
      59049 * (755 + 16 * kappa P) := by
  rw [Finset.sum_congr rfl fun y _ => (base_x_zero_point P y).1, ← Finset.mul_sum]; refine congrArg (59049 * ·) ?_
  have hsplit : ∀ y : Fin 3 → K,
      (if y = 0 then (729 : ℕ) else if P.lam y ⬝ᵥ g5 y = 0 then 9 else 1) =
      (if y = 0 then 729 else 1) + 8 * (if y ≠ 0 ∧ P.lam y ⬝ᵥ g5 y = 0 then 1 else 0) := fun y => by
    by_cases hy : y = 0 <;> by_cases hg : P.lam y ⬝ᵥ g5 y = 0 <;> simp [hy, hg]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_y_const_ite]
  have hk := sum_y_ind_even (fun y => P.lam y ⬝ᵥ g5 y = 0) (fun y => by simp [map_neg, g5_neg, neg_dotProduct])
  rw [hk]; unfold kappa; ring

theorem sum_base_x_zero_1 (P : Params5) :
    (∑ y : Fin 3 → K, Orthog.contribution (B5Aug P augZero) (h5Aug P 0) 1 (dualOf (0, y))) +
      18 * (59049 * u0 P) = 59049 * (755 + 16 * kappa P) := by
  rw [← sum_base_x_zero_0 P]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3 → K))) rfl fun y _ => (base_x_zero_point P y).2
  rw [Finset.sum_add_distrib] at hsum
  have h2 : (∑ y : Fin 3 → K, if y ≠ 0 ∧ P.lam y ⬝ᵥ g5 y = 0 ∧ P.e ⬝ᵥ y ≠ 0 then 9 * 59049 else 0) =
      18 * (59049 * u0 P) := by
    have hm : ∀ y : Fin 3 → K,
        (if y ≠ 0 ∧ P.lam y ⬝ᵥ g5 y = 0 ∧ P.e ⬝ᵥ y ≠ 0 then 9 * 59049 else 0) =
        (9 * 59049) * (if y ≠ 0 ∧ P.lam y ⬝ᵥ g5 y = 0 ∧ P.e ⬝ᵥ y ≠ 0 then 1 else 0) := fun y => by split_ifs <;> simp
    have hu := sum_y_ind_even (fun y => P.lam y ⬝ᵥ g5 y = 0 ∧ P.e ⬝ᵥ y ≠ 0)
      (fun y => by simp [map_neg, g5_neg, neg_dotProduct, dotProduct_neg])
    simp_rw [hm, ← Finset.mul_sum, hu]; unfold u0; ring
  rw [← h2]; exact hsum

-- ------------------------------------------------------------
-- Branch 3: Drop Case, Exact Rank Multipliers, Eq. (5) & hasCount_aug5
-- ------------------------------------------------------------

def selCol (x : Fin 5 → K) (incDrop : Bool) (i : Fin 5) : Bool :=
  if incDrop then decide (x i = 0) else isFree x i

def augMat {k : ℕ} (Q : AugParams k) (incDrop : Bool) (X : Fin 4 → K) : Matrix (Fin k) (Fin (k + 2)) K :=
  fun r j =>
    if hj : j.val < k then Q.N r ⟨j.val, hj⟩ ⬝ᵥ X
    else if j.val = k then (if selCol (xExt X) incDrop Q.h0.castSucc then Q.L r ⬝ᵥ X else 0)
    else (if selCol (xExt X) incDrop Q.h0.succ then Q.M r ⬝ᵥ X else 0)

noncomputable def Pmul {k : ℕ} (Q : AugParams k) (X : Fin 4 → K) : ℕ := Nat.card (leftKer (augMat Q false X)) ^ 2
noncomputable def Qmul {k : ℕ} (Q : AugParams k) (X : Fin 4 → K) : ℕ := Nat.card (leftKer (augMat Q true X)) ^ 2

theorem Pmul_eq_pow9 {k : ℕ} (Q : AugParams k) (X : Fin 4 → K) :
    Pmul Q X = 9 ^ (k - (augMat Q false X).rank) := card_leftKer_sq_eq_pow9 _
theorem Qmul_eq_pow9 {k : ℕ} (Q : AugParams k) (X : Fin 4 → K) :
    Qmul Q X = 9 ^ (k - (augMat Q true X).rank) := card_leftKer_sq_eq_pow9 _
theorem Pmul_augZero (X : Fin 4 → K) : Pmul augZero X = 1 := by rw [Pmul_eq_pow9]; simp
theorem Qmul_augZero (X : Fin 4 → K) : Qmul augZero X = 1 := by rw [Qmul_eq_pow9]; simp

def zVal5 (z4 z5 : ℕ) (i : Fin 5) : ℕ := match i.val with | 1 => 4 | 2 => 4 | 3 => z4 | 4 => z5 | _ => 0

def wRay (z4 z5 : ℕ) (i : Fin 40) : ℕ :=
  let x := xExt (ray4 i); let u := 9 ^ (zeroCount x - 1)
  if dropCount x = 2 then 35 * u else (107 + 16 * zVal5 z4 z5 (firstDrop x)) * u

def mRay (h0 : Fin 4) (z4 z5 : ℕ) (i : Fin 40) : ℕ :=
  let x := xExt (ray4 i); let u := 9 ^ (zeroCount x - 1)
  if dropCount x = 2 then
    if isAtt h0 (firstDrop x) then (26 - 2 * zVal5 z4 z5 (lastDrop x)) * u
    else if isAtt h0 (lastDrop x) then (26 - 2 * zVal5 z4 z5 (firstDrop x)) * u
    else 0
  else if isAtt h0 (firstDrop x) then (18 * zVal5 z4 z5 (firstDrop x)) * u else 0

def W0 (z4 z5 : ℕ) : ℕ := 495784 + 14832 * z4 + 14960 * z5

noncomputable def Rsum {k : ℕ} (Q : AugParams k) (z4 z5 : ℕ) : ℕ :=
  ∑ i : Fin 40, ((wRay z4 z5 i - mRay Q.h0 z4 z5 i) * Pmul Q (ray4 i) +
    mRay Q.h0 z4 z5 i * Qmul Q (ray4 i))

private theorem sum_wRay_c0 :
    (∑ i : Fin 40, let x := xExt (ray4 i); let u := 9 ^ (zeroCount x - 1)
      if dropCount x = 2 then 35 * u else (107 + 16 * zVal5 0 0 (firstDrop x)) * u) = 495784 := by decide +kernel
private theorem sum_wRay_c4 :
    (∑ i : Fin 40, let x := xExt (ray4 i); let u := 9 ^ (zeroCount x - 1)
      if dropCount x ≠ 2 ∧ firstDrop x = 3 then 16 * u else 0) = 14832 := by decide +kernel
private theorem sum_wRay_c5 :
    (∑ i : Fin 40, let x := xExt (ray4 i); let u := 9 ^ (zeroCount x - 1)
      if dropCount x ≠ 2 ∧ firstDrop x = 4 then 16 * u else 0) = 14960 := by decide +kernel

theorem sum_wRay (z4 z5 : ℕ) : ∑ i : Fin 40, wRay z4 z5 i = W0 z4 z5 := by
  have hpt : ∀ i : Fin 40, wRay z4 z5 i =
      (let x := xExt (ray4 i); let u := 9 ^ (zeroCount x - 1)
        (if dropCount x = 2 then 35 * u else (107 + 16 * zVal5 0 0 (firstDrop x)) * u) +
        (if dropCount x ≠ 2 ∧ firstDrop x = 3 then 16 * u else 0) * z4 +
        (if dropCount x ≠ 2 ∧ firstDrop x = 4 then 16 * u else 0) * z5) := fun i => by
    unfold wRay; dsimp only
    by_cases h2 : dropCount (xExt (ray4 i)) = 2
    · simp [h2]
    · generalize firstDrop (xExt (ray4 i)) = d; fin_cases d <;> simp [zVal5, h2] <;> ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, sum_wRay_c0, sum_wRay_c4, sum_wRay_c5]
  unfold W0; ring

theorem mRay_le_wRay (h0 : Fin 4) {z4 z5 : ℕ} (hz4 : z4 ≤ 13) (hz5 : z5 ≤ 13) (i : Fin 40) :
    mRay h0 z4 z5 i ≤ wRay z4 z5 i := by
  have hz : ∀ d : Fin 5, zVal5 z4 z5 d ≤ 13 := fun d => by fin_cases d <;> simp [zVal5] <;> omega
  unfold mRay wRay; dsimp only; split_ifs <;>
    first | exact Nat.zero_le _ |
      exact Nat.mul_le_mul_right _ (by have := hz (firstDrop (xExt (ray4 i))); have := hz (lastDrop (xExt (ray4 i))); omega)

theorem Rsum_augZero {z4 z5 : ℕ} (hz4 : z4 ≤ 13) (hz5 : z5 ≤ 13) : Rsum augZero z4 z5 = W0 z4 z5 := by
  unfold Rsum; simp_rw [Pmul_augZero, Qmul_augZero, mul_one]
  rw [Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (mRay_le_wRay augZero.h0 hz4 hz5 i), sum_wRay]

theorem Z_zero_of_ray {k : ℕ} (P : Params5) (Q : AugParams k) (i : Fin 40) (y : Fin 3 → K) (w : VAug k)
    (hw : w ∈ Orthog.radical (B5Aug P Q) (dualOf (xExt (ray4 i), y))) : w.1.2.2.1 = 0 := by
  have hrad := (mem_radical_aug_iff P Q (xExt (ray4 i), y) w).mp hw
  have hfd : xExt (ray4 i) (firstDrop (xExt (ray4 i))) = 0 ∧ xPrev (xExt (ray4 i)) (firstDrop (xExt (ray4 i))) ≠ 0 :=
    of_decide_eq_true (ray4_drop_props i).2.2.2.1
  have h3 := hrad.2.2.1 (firstDrop (xExt (ray4 i)))
  rw [hfd.1, zero_mul, zero_add] at h3; exact (mul_eq_zero.mp h3).resolve_left hfd.2

theorem contrib1_eq_contrib0_of_ray {k : ℕ} (P : Params5) (Q : AugParams k) (i : Fin 40) (y : Fin 3 → K) :
    Orthog.contribution (B5Aug P Q) (h5Aug P k) 1 (dualOf (xExt (ray4 i), y)) =
      Orthog.contribution (B5Aug P Q) (h5Aug P k) 0 (dualOf (xExt (ray4 i), y)) := by
  unfold Orthog.contribution
  rw [ite_eq_left fun w hw => by rw [dualOf_h5Aug, Z_zero_of_ray P Q i y w hw, zero_mul, mul_zero],
    ite_eq_left fun _ _ => by simp]

abbrev DropRed {k : ℕ} (P : Params5) (Q : AugParams k) (X : Fin 4 → K) (y : Fin 3 → K) :=
  let x := xExt X
  {q : (Fin 5 → K) × (Fin 5 → K) × (Fin k → K) × (Fin k → K) //
    (∀ i, x i ≠ 0 → q.1 i = 0) ∧
    (∀ i, isFree x i = true → i ≠ Q.h0.castSucc → i ≠ Q.h0.succ → q.1 i = 0) ∧
    (∀ s : Fin k, ∑ r : Fin k, (Q.N r s ⬝ᵥ X) * q.2.2.1 r = 0) ∧
    (∀ r : Fin k, (∑ s : Fin k, (Q.N r s ⬝ᵥ X) * q.2.2.2 s) +
      (Q.L r ⬝ᵥ X) * q.1 Q.h0.castSucc + (Q.M r ⬝ᵥ X) * q.1 Q.h0.succ = 0) ∧
    (∀ i : Fin 5, isFree x i = true →
      (if i = Q.h0.castSucc then ∑ r : Fin k, (Q.L r ⬝ᵥ X) * q.2.2.1 r else 0) +
      (if i = Q.h0.succ then ∑ r : Fin k, (Q.M r ⬝ᵥ X) * q.2.2.1 r else 0) = 0) ∧
    (∀ i : Fin 5, isDrop x i = true → xPrev x i * (P.d i ⬝ᵥ q.2.1) =
      (if i = Q.h0.castSucc then ∑ r : Fin k, (Q.L r ⬝ᵥ X) * q.2.2.1 r else 0) +
      (if i = Q.h0.succ then ∑ r : Fin k, (Q.M r ⬝ᵥ X) * q.2.2.1 r else 0)) ∧
    E5 y *ᵥ q.2.1 = ∑ i : Fin 5, (xPrev x i * q.1 i) • P.d i}

theorem rad_drop_card_eq {k : ℕ} (P : Params5) (Q : AugParams k) (ir : Fin 40) (y : Fin 3 → K) :
    let X := ray4 ir; let x := xExt X
    Nat.card (Orthog.radical (B5Aug P Q) (dualOf (x, y))) =
      3 ^ (zeroCount x - 1) *
      3 ^ Fintype.card {i : Fin 5 // isFree x i = true ∧ i ≠ Q.h0.castSucc ∧ i ≠ Q.h0.succ} *
      Nat.card (DropRed P Q X y) := by
  dsimp only
  set X := ray4 ir; let x := xExt X; set fd := firstDrop x
  have hpr := ray4_drop_props ir
  have hfd : x fd = 0 ∧ xPrev x fd ≠ 0 := of_decide_eq_true hpr.2.2.2.1
  have hx4 : x 4 = 0 := xExt_last X; have hxh : xHead x = X := xHead_xExt X
  let rhs (U : Fin k → K) (i : Fin 5) : K :=
    (if i = Q.h0.castSucc then ∑ r : Fin k, (Q.L r ⬝ᵥ X) * U r else 0) +
    (if i = Q.h0.succ then ∑ r : Fin k, (Q.M r ⬝ᵥ X) * U r else 0)
  let BF := {i : Fin 5 // x i = 0 ∧ i ≠ fd}
  let AU := {i : Fin 5 // isFree x i = true ∧ i ≠ Q.h0.castSucc ∧ i ≠ Q.h0.succ}
  let e : Orthog.radical (B5Aug P Q) (dualOf (x, y)) ≃ (BF → K) × (AU → K) × DropRed P Q X y :=
    { toFun := fun w =>
        have hZ : w.val.1.2.2.1 = 0 := Z_zero_of_ray P Q ir y w.val w.property
        have hr := (mem_radical_aug_iff P Q (x, y) w.val).mp w.property
        let A' : Fin 5 → K := fun i => if isFree x i = true ∧ i ≠ Q.h0.castSucc ∧ i ≠ Q.h0.succ then 0 else w.val.1.1 i
        ((fun i => w.val.1.2.1 i.val), (fun i => w.val.1.1 i.val),
         ⟨(A', w.val.1.2.2.2, w.val.2.1, w.val.2.2),
           fun i hi => by have h3 := hr.2.2.1 i; rw [hZ, mul_zero, add_zero] at h3
                          simp [A', (mul_eq_zero.mp h3).resolve_left hi],
           fun i hf h1 h2 => by dsimp only [A', x]; simp [hf, h1, h2],
           fun s => by simpa [hx4, hxh] using hr.1 s,
           fun r => by have h2 := hr.2.1 r; rw [hx4, zero_mul, zero_add, hxh] at h2
                       have hA1 : A' Q.h0.castSucc = w.val.1.1 Q.h0.castSucc := by simp [A']
                       have hA2 : A' Q.h0.succ = w.val.1.1 Q.h0.succ := by simp [A']
                       dsimp only; rw [hA1, hA2]; exact h2,
           fun i hf => by have hf' : x i = 0 ∧ xPrev x i = 0 := of_decide_eq_true hf
                          have h4 := hr.2.2.2.1 i; rw [hf'.1, hf'.2, zero_mul, zero_mul, add_zero, hxh] at h4; exact h4.symm,
           fun i hdi => by have hdi' : x i = 0 ∧ xPrev x i ≠ 0 := of_decide_eq_true hdi
                           have h4 := hr.2.2.2.1 i; rw [hdi'.1, zero_mul, zero_add, hxh] at h4; exact h4,
           by have h6 := hr.2.2.2.2.2; rw [hZ, zero_smul, zero_add] at h6; dsimp only; rw [h6]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : isFree x i = true ∧ i ≠ Q.h0.castSucc ∧ i ≠ Q.h0.succ
              · have hf' : x i = 0 ∧ xPrev x i = 0 := of_decide_eq_true h.1; simp [A', h, hf'.2]
              · simp [A', h, x]⟩),
      invFun := fun p =>
        let b := p.1; let a := p.2.1; let q := p.2.2.val; let hq := p.2.2.property
        let A : Fin 5 → K := fun i => if h : isFree x i = true ∧ i ≠ Q.h0.castSucc ∧ i ≠ Q.h0.succ then a ⟨i, h⟩ else q.1 i
        let Bp : Fin 5 → K := fun i =>
          if hx : x i = 0 then (if h1 : i = fd then 0 else b ⟨i, hx, h1⟩)
          else -(x i * (xPrev x i * (P.d i ⬝ᵥ q.2.1) - rhs q.2.2.1 i))
        let B : Fin 5 → K := fun i =>
          if i = fd then -(xPrev x fd * ((∑ j : Fin 5, xPrev x j * Bp j) + wZ P (x, y) ⬝ᵥ q.2.1)) else Bp i
        ⟨((A, B, 0, q.2.1), q.2.2.1, q.2.2.2), (mem_radical_aug_iff P Q (x, y) _).mpr
          ⟨fun s => by rw [hx4, zero_mul, zero_add, hxh]; exact hq.2.2.1 s,
           fun r => by rw [hx4, zero_mul, zero_add, hxh]
                       have hA1 : A Q.h0.castSucc = q.1 Q.h0.castSucc := by simp [A]
                       have hA2 : A Q.h0.succ = q.1 Q.h0.succ := by simp [A]
                       rw [hA1, hA2]; exact hq.2.2.2.1 r,
           fun i => by rw [mul_zero, add_zero]; by_cases hx : x i = 0
                       · rw [hx, zero_mul]
                       · have hnf : isFree x i = false := decide_eq_false fun h => hx h.1
                         have hq0 : q.1 i = 0 := hq.1 i hx
                         simp [A, hnf, hq0],
           fun i => by rw [hxh]; by_cases hx : x i = 0
                       · rw [hx, zero_mul, zero_add]; by_cases hp : xPrev x i = 0
                         · rw [hp, zero_mul]; exact (hq.2.2.2.2.1 i (decide_eq_true ⟨hx, hp⟩)).symm
                         · exact hq.2.2.2.2.2.1 i (decide_eq_true ⟨hx, hp⟩)
                       · have hne : i ≠ fd := fun h => hx (h ▸ hfd.1)
                         have hBi : B i = -(x i * (xPrev x i * (P.d i ⬝ᵥ q.2.1) - rhs q.2.2.1 i)) := by simp [B, Bp, hne, hx]
                         rw [hBi]; have h0 := mul_add_solve hx (c := xPrev x i * (P.d i ⬝ᵥ q.2.1) - rhs q.2.2.1 i)
                         change x i * -(x i * (xPrev x i * (P.d i ⬝ᵥ q.2.1) - rhs q.2.2.1 i)) + xPrev x i * (P.d i ⬝ᵥ q.2.1) = rhs q.2.2.1 i
                         linear_combination h0,
           by have hBsum : (∑ j : Fin 5, xPrev x j * B j) = xPrev x fd * B fd + ∑ j : Fin 5, xPrev x j * Bp j := by
                have hBpfd : Bp fd = 0 := by simp [Bp, hfd.1]
                rw [← Finset.add_sum_erase Finset.univ (fun j => xPrev x j * B j) (Finset.mem_univ fd),
                  ← Finset.add_sum_erase Finset.univ (fun j => xPrev x j * Bp j) (Finset.mem_univ fd), hBpfd, mul_zero, zero_add]
                congr 1; exact Finset.sum_congr rfl fun j hj => by simp [B, (Finset.mem_erase.mp hj).1]
              rw [hBsum, add_assoc]; simp only [B, ite_true]; exact mul_add_solve hfd.2,
           by rw [zero_smul, zero_add, hq.2.2.2.2.2.2]; refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : isFree x i = true ∧ i ≠ Q.h0.castSucc ∧ i ≠ Q.h0.succ
              · have hf' : x i = 0 ∧ xPrev x i = 0 := of_decide_eq_true h.1; simp [A, h, hf'.2, x]
              · simp [A, h, x, q]⟩⟩,
      left_inv := fun ⟨⟨⟨A, B, Z, R⟩, U, T⟩, hw⟩ => Subtype.ext (by
        have hZ : Z = 0 := Z_zero_of_ray P Q ir y _ hw
        have hr := (mem_radical_aug_iff P Q (x, y) _).mp hw
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext hZ.symm rfl))) rfl
        · ext i; by_cases h : isFree x i = true ∧ i ≠ Q.h0.castSucc ∧ i ≠ Q.h0.succ <;> simp [h]
        · have hBne : ∀ i : Fin 5, x i ≠ 0 → B i = -(x i * (xPrev x i * (P.d i ⬝ᵥ R) - rhs U i)) := fun i hx =>
            solve_mul_add hx (by have h4 := hr.2.2.2.1 i; rw [hxh] at h4; linear_combination h4)
          ext i; by_cases h1 : i = fd
          · subst h1; simp only [ite_true]
            have hBp : (∑ j : Fin 5, xPrev x j * if hx : x j = 0 then (if h2 : j = fd then 0 else B j)
                else -(x j * (xPrev x j * (P.d j ⬝ᵥ R) - rhs U j))) = ∑ j ∈ Finset.univ.erase fd, xPrev x j * B j := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ fd)]; simp only [hfd.1, dite_true, mul_zero, zero_add]
              refine Finset.sum_congr rfl fun j hj => ?_; have hjne := (Finset.mem_erase.mp hj).1
              by_cases hxj : x j = 0 <;> simp [hxj, hjne, hBne]
            rw [hBp]; have h5 := hr.2.2.2.2.1
            rw [← Finset.add_sum_erase Finset.univ (fun j => xPrev x j * B j) (Finset.mem_univ fd), add_assoc] at h5
            exact (solve_mul_add hfd.2 h5).symm
          · simp only [ite_eq_right h1]; by_cases hx : x i = 0 <;> simp [hx, h1, hBne]),
      right_inv := fun ⟨b, a, ⟨⟨A', R, U, T⟩, hq⟩⟩ => Prod.ext
        (by ext ⟨i, hx, hne⟩; simp [hx, hne])
        (Prod.ext (by ext ⟨i, h⟩; simp [h]) (Subtype.ext (Prod.ext (by
          ext i; by_cases h : isFree x i = true ∧ i ≠ Q.h0.castSucc ∧ i ≠ Q.h0.succ
          · have h0 : A' i = 0 := hq.2.1 i h.1 h.2.1 h.2.2
            simp [h, h0]
          · simp [h]) rfl))) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hpr.2.2.2.2.2.2.2.2, mul_assoc]

abbrev S0Type {k : ℕ} (Q : AugParams k) (X : Fin 4 → K) :=
  {s : rightKer (augMat Q false X) //
    (isFree (xExt X) Q.h0.castSucc = false → s.val ⟨k, by omega⟩ = 0) ∧
    (isFree (xExt X) Q.h0.succ = false → s.val ⟨k + 1, by omega⟩ = 0)}

theorem card_S0_mul_leftKer {k : ℕ} (Q : AugParams k) (X : Fin 4 → K) :
    Nat.card (S0Type Q X) * Nat.card (leftKer (augMat Q false X)) =
      3 ^ ((if isFree (xExt X) Q.h0.castSucc then 1 else 0) + (if isFree (xExt X) Q.h0.succ then 1 else 0)) *
      Pmul Q X := by
  let M0 := augMat Q false X
  let f1 := isFree (xExt X) Q.h0.castSucc; let f2 := isFree (xExt X) Q.h0.succ
  let φ : rightKer M0 →ₗ[K] (Fin 2 → K) :=
    { toFun := fun s => ![if f1 then 0 else s.val ⟨k, by omega⟩, if f2 then 0 else s.val ⟨k + 1, by omega⟩],
      map_add' := fun a b => by
        ext i; fin_cases i
        · cases f1 <;> simp
        · cases f2 <;> simp,
      map_smul' := fun c a => by
        ext i; fin_cases i
        · cases f1 <;> simp
        · cases f2 <;> simp }
  let T : Submodule K (Fin 2 → K) :=
    { carrier := {p | (f1 = true → p 0 = 0) ∧ (f2 = true → p 1 = 0)},
      zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩, add_mem' := fun hx hy => ⟨fun h => by simp [hx.1 h, hy.1 h], fun h => by simp [hx.2 h, hy.2 h]⟩,
      smul_mem' := fun _ _ hx => ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2 h]⟩ }
  have hrg : LinearMap.range φ = T := le_antisymm
    (by rintro _ ⟨s, rfl⟩; exact ⟨fun h => by simp [φ, h], fun h => by simp [φ, h]⟩)
    (fun p hp => by
      let s0 : Fin (k + 2) → K := fun j => if j.val = k ∧ f1 = false then p 0 else if j.val = k + 1 ∧ f2 = false then p 1 else 0
      have hs0 : s0 ∈ rightKer M0 := LinearMap.mem_ker.mpr (by
        ext r; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h1 : j.val = k ∧ f1 = false
        · have : M0 r j = 0 := by simp [M0, augMat, selCol, h1.1, h1.2, f1]
          rw [this, zero_mul]
        · by_cases h2 : j.val = k + 1 ∧ f2 = false
          · have : M0 r j = 0 := by simp [M0, augMat, selCol, h2.1, h2.2, f2]
            rw [this, zero_mul]
          · simp [s0, h1, h2])
      refine ⟨⟨s0, hs0⟩, ?_⟩; ext i; fin_cases i
      · cases hf1 : f1 <;> simp [φ, s0, hf1, hp.1]
      · cases hf2 : f2 <;> simp [φ, s0, hf2, hp.2])
  have hTfin : Module.finrank K T = 2 - ((if f1 then 1 else 0) + (if f2 then 1 else 0)) := by
    have hcard : Nat.card T = 3 ^ (2 - ((if f1 then 1 else 0) + (if f2 then 1 else 0))) := by
      cases hf1 : f1 <;> cases hf2 : f2
      · let e : T ≃ K × K :=
          { toFun := fun p => (p.val 0, p.val 1),
            invFun := fun q => ⟨![q.1, q.2], fun h => by simp [hf1] at h, fun h => by simp [hf2] at h⟩,
            left_inv := fun p => Subtype.ext (by ext i; fin_cases i <;> rfl), right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]; norm_num
      · let e : T ≃ K :=
          { toFun := fun p => p.val 0,
            invFun := fun q => ⟨![q, 0], fun h => by simp [hf1] at h, fun _ => rfl⟩,
            left_inv := fun p => Subtype.ext (by
              ext i; fin_cases i
              · rfl
              · exact (p.property.2 hf2).symm),
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_zmod]; norm_num
      · let e : T ≃ K :=
          { toFun := fun p => p.val 1,
            invFun := fun q => ⟨![0, q], fun _ => rfl, fun h => by simp [hf2] at h⟩,
            left_inv := fun p => Subtype.ext (by
              ext i; fin_cases i
              · exact (p.property.1 hf1).symm
              · rfl),
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_zmod]; norm_num
      · let e : T ≃ Unit :=
          { toFun := fun _ => (),
            invFun := fun _ => ⟨![0, 0], fun _ => rfl, fun _ => rfl⟩,
            left_inv := fun p => Subtype.ext (by
              ext i; fin_cases i
              · exact (p.property.1 hf1).symm
              · exact (p.property.2 hf2).symm),
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e]; norm_num
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod] at hcard
    exact Nat.pow_right_injective (by norm_num) hcard
  let eK : S0Type Q X ≃ LinearMap.ker φ :=
    { toFun := fun s => ⟨s.val, LinearMap.mem_ker.mpr (by
        ext i; fin_cases i
        · cases h : f1
          · simpa [φ, h] using s.property.1 h
          · simp [φ, h]
        · cases h : f2
          · simpa [φ, h] using s.property.2 h
          · simp [φ, h])⟩,
      invFun := fun s => ⟨s.val,
        fun h => by
          have h0 := congrFun (LinearMap.mem_ker.mp s.property) 0
          change (if f1 = true then 0 else s.val.val ⟨k, by omega⟩) = 0 at h0
          change f1 = false at h
          rw [h] at h0; exact h0,
        fun h => by
          have h1 := congrFun (LinearMap.mem_ker.mp s.property) 1
          change (if f2 = true then 0 else s.val.val ⟨k + 1, by omega⟩) = 0 at h1
          change f2 = false at h
          rw [h] at h1; exact h1⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrg, hTfin, finrank_rightKer] at hrank
  have hle : M0.rank ≤ k := by simpa using Matrix.rank_le_card_height M0
  have hf12 : (if f1 then 1 else 0) + (if f2 then 1 else 0) ≤ 2 := by cases f1 <;> cases f2 <;> norm_num
  rw [Nat.card_congr eK, Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod,
    Pmul, card_leftKer_eq_pow, sq, ← pow_add, ← pow_add, ← pow_add]
  refine congrArg (3 ^ ·) ?_
  change Module.finrank K (LinearMap.ker φ) + (k - M0.rank) =
    ((if f1 then 1 else 0) + (if f2 then 1 else 0)) + ((k - M0.rank) + (k - M0.rank))
  omega

abbrev DropCoreMask (P : Params5) (x : Fin 5 → K) (y : Fin 3 → K) (mask : Fin 5 → Bool) :=
  {p : (Fin 5 → K) × (Fin 5 → K) //
    (∀ i, mask i = false → p.1 i = 0) ∧
    (∀ i, mask i = true → P.d i ⬝ᵥ p.2 = 0) ∧
    E5 y *ᵥ p.2 = ∑ i : Fin 5, (xPrev x i * p.1 i) • P.d i}

theorem card_dropCoreMask_zero (P : Params5) (x : Fin 5 → K) (y : Fin 3 → K)
    (mask : Fin 5 → Bool) (h0 : ∀ i, mask i = false) :
    Nat.card (DropCoreMask P x y mask) = if y = 0 then 243 else 3 := by
  have hA0 : ∀ p : DropCoreMask P x y mask, p.val.1 = 0 := fun p => by ext i; exact p.property.1 i (h0 i)
  let e : DropCoreMask P x y mask ≃ {R : Fin 5 → K // E5 y *ᵥ R = 0} :=
    { toFun := fun p => ⟨p.val.2, by rw [p.property.2.2, hA0 p]; simp⟩,
      invFun := fun r => ⟨(0, r.val), fun _ _ => rfl, fun i hi => by rw [h0 i] at hi; exact Bool.noConfusion hi, by simp [r.property]⟩,
      left_inv := fun p => Subtype.ext (Prod.ext (hA0 p).symm rfl), right_inv := fun _ => rfl }
  rw [Nat.card_congr e]; by_cases hy : y = 0
  · subst hy; rw [ite_eq_left rfl]
    let e0 : {R : Fin 5 → K // E5 0 *ᵥ R = 0} ≃ (Fin 5 → K) :=
      { toFun := Subtype.val, invFun := fun R => ⟨R, by simp [E5_zero]⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e0, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; norm_num
  · rw [ite_eq_right hy]; have hcg := c5_dot_g5 y hy
    let e1 : {R : Fin 5 → K // E5 y *ᵥ R = 0} ≃ K :=
      { toFun := fun r => c5 y ⬝ᵥ r.val,
        invFun := fun α => ⟨α • g5 y, by rw [Matrix.mulVec_smul, E5_mulVec_g5, smul_zero]⟩,
        left_inv := fun r => Subtype.ext (by obtain ⟨α, hα⟩ := (E5_mulVec_eq_zero_iff y hy r.val).mp r.property
                                             change (c5 y ⬝ᵥ r.val) • g5 y = r.val
                                             rw [hα, dotProduct_smul, hcg, smul_eq_mul, mul_one]),
        right_inv := fun α => by dsimp only; rw [dotProduct_smul, hcg, smul_eq_mul, mul_one] }
    rw [Nat.card_congr e1, Nat.card_zmod]

theorem card_dropCoreMask_one (P : Params5) (x : Fin 5 → K) (y : Fin 3 → K)
    (mask : Fin 5 → Bool) (i0 : Fin 5) (hxp : xPrev x i0 ≠ 0) (h1 : ∀ i, mask i = true ↔ i = i0) :
    Nat.card (DropCoreMask P x y mask) = Nat.card (Border1 y (P.d i0)) := by
  have hsq := mul_self_of_ne_zero _ hxp
  let e : DropCoreMask P x y mask ≃ Border1 y (P.d i0) :=
    { toFun := fun p => ⟨(xPrev x i0 * p.val.1 i0, p.val.2), p.property.2.1 i0 ((h1 i0).mpr rfl), by
        rw [p.property.2.2, Finset.sum_eq_single i0]
        · intro j _ hne; rw [p.property.1 j (Bool.eq_false_iff.mpr fun h => hne ((h1 j).mp h)), mul_zero, zero_smul]
        · intro h; exact absurd (Finset.mem_univ i0) h⟩,
      invFun := fun q => ⟨(Pi.single i0 (xPrev x i0 * q.val.1), q.val.2),
        fun i hf => by have hne : i ≠ i0 := fun h => by rw [(h1 i).mpr h] at hf; exact Bool.noConfusion hf
                       simp [hne],
        fun i ht => by rw [(h1 i).mp ht]; exact q.property.1,
        by rw [q.property.2, Finset.sum_eq_single i0]
           · simp only [Pi.single_eq_same]; congr 1; linear_combination -q.val.1 * hsq
           · intro j _ hne; simp [hne]
           · intro h; exact absurd (Finset.mem_univ i0) h⟩,
      left_inv := fun ⟨⟨A, R⟩, hA, _, _⟩ => Subtype.ext (Prod.ext (by
        ext i; by_cases hi : i = i0
        · rw [hi]; simp only [Pi.single_eq_same]; linear_combination A i0 * hsq
        · dsimp only; rw [Pi.single_eq_of_ne hi]; exact (hA i (Bool.eq_false_iff.mpr fun h => hi ((h1 i).mp h))).symm) rfl),
      right_inv := fun ⟨⟨a, R⟩, _, _⟩ => Subtype.ext (Prod.ext (by
        dsimp only; simp only [Pi.single_eq_same]; linear_combination a * hsq) rfl) }
  exact Nat.card_congr e

theorem card_dropCoreMask_two (P : Params5) (x : Fin 5 → K) (y : Fin 3 → K)
    (mask : Fin 5 → Bool) (i1 i2 : Fin 5) (hne12 : i1 ≠ i2) (hxp1 : xPrev x i1 ≠ 0) (hxp2 : xPrev x i2 ≠ 0)
    (h2 : ∀ i, mask i = true ↔ i = i1 ∨ i = i2) :
    Nat.card (DropCoreMask P x y mask) = Nat.card (Border2 y (P.d i1) (P.d i2)) := by
  have hsq1 := mul_self_of_ne_zero _ hxp1; have hsq2 := mul_self_of_ne_zero _ hxp2
  let e : DropCoreMask P x y mask ≃ Border2 y (P.d i1) (P.d i2) :=
    { toFun := fun p => ⟨(xPrev x i1 * p.val.1 i1, xPrev x i2 * p.val.1 i2, p.val.2),
        p.property.2.1 i1 ((h2 i1).mpr (Or.inl rfl)), p.property.2.1 i2 ((h2 i2).mpr (Or.inr rfl)), by
        rw [p.property.2.2, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1), Finset.sum_eq_single i2]
        · intro j hj hne2; have hne1 := (Finset.mem_erase.mp hj).1
          rw [p.property.1 j (Bool.eq_false_iff.mpr fun h => ((h2 j).mp h).elim hne1 hne2), mul_zero, zero_smul]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ i2⟩) h⟩,
      invFun := fun q => ⟨(fun i => if i = i1 then xPrev x i1 * q.val.1 else if i = i2 then xPrev x i2 * q.val.2.1 else 0, q.val.2.2),
        fun i hf => by
          have hn1 : i ≠ i1 := fun h => by rw [(h2 i).mpr (Or.inl h)] at hf; exact Bool.noConfusion hf
          have hn2 : i ≠ i2 := fun h => by rw [(h2 i).mpr (Or.inr h)] at hf; exact Bool.noConfusion hf
          simp [hn1, hn2],
        fun i ht => ((h2 i).mp ht).elim (fun h => h ▸ q.property.1) (fun h => h ▸ q.property.2.1),
        by rw [q.property.2.2, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1), Finset.sum_eq_single i2]
           · simp only [ite_true, ite_eq_right hne12.symm]
             congr 1 <;> (congr 1; first | linear_combination -q.val.1 * hsq1 | linear_combination -q.val.2.1 * hsq2)
           · intro j hj hne2; simp [(Finset.mem_erase.mp hj).1, hne2]
           · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ i2⟩) h⟩,
      left_inv := fun ⟨⟨A, R⟩, hA, _, _⟩ => Subtype.ext (Prod.ext (by
        ext i; by_cases h1i : i = i1
        · rw [h1i]; simp only [ite_true]; linear_combination A i1 * hsq1
        · by_cases h2i : i = i2
          · rw [h2i]; simp only [ite_eq_right hne12.symm, ite_true]; linear_combination A i2 * hsq2
          · simp only [ite_eq_right h1i, ite_eq_right h2i]
            exact (hA i (Bool.eq_false_iff.mpr fun h => ((h2 i).mp h).elim h1i h2i)).symm) rfl),
      right_inv := fun ⟨⟨a, b, R⟩, _, _, _⟩ => Subtype.ext (Prod.ext (by
        dsimp only; simp only [ite_true]; linear_combination a * hsq1)
        (Prod.ext (by dsimp only; simp only [ite_eq_right hne12.symm, ite_true]; linear_combination b * hsq2) rfl)) }
  exact Nat.card_congr e

theorem card_sigma_mul {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    {c L : ℕ} (h : ∀ a, c * Nat.card (β a) = L) : c * Nat.card (Σ a, β a) = Nat.card α * L := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma] at h ⊢
  rw [Finset.mul_sum, Finset.sum_congr rfl fun a _ => h a, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem augMat_mulVec_eq {k : ℕ} (Q : AugParams k) (X : Fin 4 → K)
    (s : Fin (k + 2) → K) (r : Fin k) :
    (augMat Q false X *ᵥ s) r =
      (∑ j : Fin k, (Q.N r j ⬝ᵥ X) * s j.castSucc.castSucc) +
      (if isFree (xExt X) Q.h0.castSucc then Q.L r ⬝ᵥ X else 0) * s ⟨k, by omega⟩ +
      (if isFree (xExt X) Q.h0.succ then Q.M r ⬝ᵥ X else 0) * s ⟨k + 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, augMat, selCol, Bool.false_eq_true, ite_false]
  simp only [Fin.val_castSucc, Fin.val_last, show ∀ j : Fin k, j.val < k from fun j => j.isLt, dite_true,
    lt_self_iff_false, dite_false, Nat.not_lt_of_le (Nat.le_succ k), show k + 1 ≠ k by omega, ite_true, ite_false]
  rfl

theorem mem_leftKer_augMat_false {k : ℕ} (Q : AugParams k) (X : Fin 4 → K) (U : Fin k → K) :
    U ∈ leftKer (augMat Q false X) ↔
      (∀ s : Fin k, ∑ r : Fin k, (Q.N r s ⬝ᵥ X) * U r = 0) ∧
      (isFree (xExt X) Q.h0.castSucc = true → ∑ r : Fin k, (Q.L r ⬝ᵥ X) * U r = 0) ∧
      (isFree (xExt X) Q.h0.succ = true → ∑ r : Fin k, (Q.M r ⬝ᵥ X) * U r = 0) := by
  rw [mem_leftKer_iff]; constructor
  · intro h; refine ⟨fun s => ?_, fun hf1 => ?_, fun hf2 => ?_⟩
    · have hs := h s.castSucc.castSucc
      simpa [augMat, s.isLt, mul_comm] using hs
    · have h1 := h ⟨k, by omega⟩
      simpa [augMat, selCol, hf1, mul_comm] using h1
    · have h2 := h ⟨k + 1, by omega⟩
      simpa [augMat, selCol, hf2, show k + 1 ≠ k by omega, show ¬(k + 1 < k) by omega, mul_comm] using h2
  · rintro ⟨hN, hL, hM⟩ j
    by_cases hj : j.val < k
    · simpa [augMat, hj, mul_comm] using hN ⟨j.val, hj⟩
    · by_cases hjk : j.val = k
      · cases hf1 : isFree (xExt X) Q.h0.castSucc
        · simp [augMat, selCol, hjk, hf1]
        · simpa [augMat, selCol, hj, hjk, hf1, mul_comm] using hL hf1
      · cases hf2 : isFree (xExt X) Q.h0.succ
        · simp [augMat, selCol, hj, hjk, hf2]
        · simpa [augMat, selCol, hj, hjk, hf2, mul_comm] using hM hf2

end OddSpectrum.Block5DAug
