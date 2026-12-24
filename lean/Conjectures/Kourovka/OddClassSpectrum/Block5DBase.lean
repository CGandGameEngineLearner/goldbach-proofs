import Conjectures.Kourovka.OddClassSpectrum.Core

namespace OddSpectrum.Block5D

open scoped Matrix
open Finset

abbrev K := ZMod 3
abbrev Vec3 := Fin 3 → K
abbrev Vec5 := Fin 5 → K

theorem zmod3_sq_eq_one {a : K} (ha : a ≠ 0) : a * a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · decide
  · decide

theorem zmod3_mul_self_cancel {a : K} (ha : a ≠ 0) (b : K) : a * (a * b) = b := by
  rw [← mul_assoc, zmod3_sq_eq_one ha, one_mul]

theorem solve_zmod3_mul {a b c : K} (ha : a ≠ 0) : a * b + c = 0 ↔ b = -(a * c) := by
  constructor
  · intro h
    calc b = a * (a * b) := (zmod3_mul_self_cancel ha b).symm
      _ = -(a * c) := by rw [eq_neg_of_add_eq_zero_left h]; ring
  · rintro rfl
    calc a * -(a * c) + c = (1 - a * a) * c := by ring
      _ = 0 := by rw [zmod3_sq_eq_one ha]; ring

private theorem zmod3_cases (a : K) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

def isRay3 (y : Vec3) : Prop :=
  y 0 = 1 ∨ (y 0 = 0 ∧ y 1 = 1) ∨ (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 1)

instance (y : Vec3) : Decidable (isRay3 y) := by unfold isRay3; infer_instance

theorem isRay3_ne_zero {y : Vec3} (hy : isRay3 y) : y ≠ 0 := by revert y hy; decide
theorem isRay3_not_neg {y : Vec3} (hy : isRay3 y) : ¬ isRay3 (-y) := by revert y hy; decide
theorem ne_zero_iff_ray3 (y : Vec3) : y ≠ 0 ↔ isRay3 y ∨ isRay3 (-y) := by revert y; decide
theorem card_vec3 : Fintype.card Vec3 = 27 := by rw [Fintype.card_pi]; simp [ZMod.card]

theorem sum_ne_zero_eq_two_mul_sum_ray3 (f : Vec3 → ℕ) (hneg : ∀ y, f (-y) = f y) :
    (∑ y : Vec3, if y ≠ 0 then f y else 0) = 2 * ∑ y : Vec3, if isRay3 y then f y else 0 := by
  have hpt (y : Vec3) :
      (if y ≠ 0 then f y else 0) =
        (if isRay3 y then f y else 0) + (if isRay3 (-y) then f y else 0) := by
    by_cases h1 : isRay3 y
    · rw [ite_eq_left (isRay3_ne_zero h1), ite_eq_left h1, ite_eq_right (isRay3_not_neg h1), add_zero]
    · by_cases h2 : isRay3 (-y)
      · rw [ite_eq_left ((ne_zero_iff_ray3 y).mpr (Or.inr h2)), ite_eq_right h1, ite_eq_left h2, zero_add]
      · have hz : y = 0 := by by_contra hne; rcases (ne_zero_iff_ray3 y).mp hne with h | h; exact h1 h; exact h2 h
        rw [ite_eq_right (not_not.mpr hz), ite_eq_right h1, ite_eq_right h2, add_zero]
  simp_rw [hpt, sum_add_distrib]
  have hsym : (∑ y : Vec3, if isRay3 (-y) then f y else 0) = ∑ y : Vec3, if isRay3 y then f y else 0 :=
    Fintype.sum_equiv (Equiv.neg Vec3) _ _ fun y => by
      change (if isRay3 (-y) then f y else 0) = if isRay3 (-y) then f (-y) else 0; rw [hneg]
  rw [hsym]; ring

theorem sum_vec3_ne_zero_one : (∑ y : Vec3, if y ≠ 0 then (1 : ℕ) else 0) = 26 := by decide
theorem card_isRay3 : (∑ y : Vec3, if isRay3 y then (1 : ℕ) else 0) = 13 := by decide

-- Section 2: 5x5 alternating block E5, radical generator g5, and form3

def E5 (y : Vec3) : Matrix (Fin 5) (Fin 5) K :=
  ![![0,      y 0,   -y 1,  -y 2,  0   ],
    ![-y 0,   0,      y 2,   y 1,  y 1 ],
    ![y 1,   -y 2,    0,     0,   -y 0 ],
    ![y 2,   -y 1,    0,     0,    0   ],
    ![0,     -y 1,    y 0,   0,    0   ]]

def g5 (y : Vec3) : Vec5 :=
  ![y 0 * y 1, y 0 * y 2, y 1 * y 2, y 0 ^ 2 - y 1 ^ 2, y 1 ^ 2 - y 2 ^ 2]

def form3 (a b : Vec5) : Vec3 :=
  ![(a 0 * b 1 - a 1 * b 0) - (a 2 * b 4 - a 4 * b 2),
    (a 1 * b 3 - a 3 * b 1) + (a 1 * b 4 - a 4 * b 1) - (a 0 * b 2 - a 2 * b 0),
    (a 1 * b 2 - a 2 * b 1) - (a 0 * b 3 - a 3 * b 0)]

theorem E5_diag (y : Vec3) (i : Fin 5) : E5 y i i = 0 := by fin_cases i <;> rfl
theorem E5_skew (y : Vec3) (i j : Fin 5) : E5 y j i = -E5 y i j := by fin_cases i <;> fin_cases j <;> simp [E5]
theorem E5_transpose (y : Vec3) : (E5 y)ᵀ = -E5 y := by ext i j; exact E5_skew y i j
theorem E5_zero : E5 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E5]
theorem E5_neg (y : Vec3) : E5 (-y) = -E5 y := by ext i j; change E5 (-y) i j = -E5 y i j; fin_cases i <;> fin_cases j <;> simp [E5]
theorem E5_add (y1 y2 : Vec3) : E5 (y1 + y2) = E5 y1 + E5 y2 := by ext i j; change E5 (y1 + y2) i j = E5 y1 i j + E5 y2 i j; fin_cases i <;> fin_cases j <;> simp [E5] <;> ring
theorem E5_smul (c : K) (y : Vec3) : E5 (c • y) = c • E5 y := by ext i j; change E5 (c • y) i j = c * E5 y i j; fin_cases i <;> fin_cases j <;> simp [E5]
theorem g5_zero : g5 0 = 0 := by ext i; fin_cases i <;> simp [g5]
theorem g5_neg (y : Vec3) : g5 (-y) = g5 y := by ext i; fin_cases i <;> simp [g5]

theorem dot_E5_eq_dot_form3 (y : Vec3) (a b : Vec5) : a ⬝ᵥ (E5 y *ᵥ b) = y ⬝ᵥ form3 a b := by
  simp only [form3, Fin.sum_univ_five, Fin.sum_univ_three, Matrix.mulVec, dotProduct, E5,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem form3_self (a : Vec5) : form3 a a = 0 := by ext i; fin_cases i <;> simp [form3] <;> ring
theorem form3_skew (a b : Vec5) : form3 b a = -form3 a b := by ext i; fin_cases i <;> simp [form3] <;> ring
theorem E5_dot_self (y : Vec3) (a : Vec5) : a ⬝ᵥ (E5 y *ᵥ a) = 0 := by rw [dot_E5_eq_dot_form3, form3_self, dotProduct_zero]

theorem E5_alt (y : Vec3) (a : Vec5) : ∑ i : Fin 5, ∑ j : Fin 5, a i * E5 y i j * a j = 0 := by
  have h : (∑ i : Fin 5, ∑ j : Fin 5, a i * E5 y i j * a j) = a ⬝ᵥ (E5 y *ᵥ a) :=
    sum_congr rfl fun i _ => by
      simp only [Matrix.mulVec, dotProduct, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h, E5_dot_self]

theorem dot_E5_skew (y : Vec3) (a b : Vec5) : a ⬝ᵥ (E5 y *ᵥ b) = -(b ⬝ᵥ (E5 y *ᵥ a)) := by
  rw [dot_E5_eq_dot_form3, dot_E5_eq_dot_form3, form3_skew, dotProduct_neg]

theorem E5_mulVec_g5 (y : Vec3) : E5 y *ᵥ g5 y = 0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, E5, g5] <;> ring

theorem g5_eq_zero_iff (y : Vec3) : g5 y = 0 ↔ y = 0 := by revert y; decide

theorem det_submatrix_E5 (y : Vec3) (k : Fin 5) :
    ((E5 y).submatrix k.succAbove k.succAbove).det = (g5 y k) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  fin_cases k <;> simp [Matrix.det_fin_three, Matrix.submatrix, E5, g5, Fin.succAbove] <;> ring

theorem mem_ker_E5_iff {y : Vec3} (hy : y ≠ 0) (r : Vec5) :
    E5 y *ᵥ r = 0 ↔ ∃ c : K, r = c • g5 y := by
  constructor
  · intro hr
    have hg : g5 y ≠ 0 := fun h => hy ((g5_eq_zero_iff y).mp h)
    obtain ⟨k, hk⟩ : ∃ k : Fin 5, g5 y k ≠ 0 := by
      by_contra! hall; exact hg (funext hall)
    let c : K := g5 y k * r k
    let r' : Vec5 := r - c • g5 y
    have hr'k : r' k = 0 := by
      change r k - (g5 y k * r k) * g5 y k = 0
      calc r k - (g5 y k * r k) * g5 y k = (1 - g5 y k * g5 y k) * r k := by ring
        _ = 0 := by rw [zmod3_sq_eq_one hk]; ring
    have hr'ker : E5 y *ᵥ r' = 0 := by
      rw [Matrix.mulVec_sub, hr, Matrix.mulVec_smul, E5_mulVec_g5, smul_zero, sub_self]
    let M : Matrix (Fin 4) (Fin 4) K := (E5 y).submatrix k.succAbove k.succAbove
    have hMmul : M *ᵥ (r' ∘ k.succAbove) = 0 := by
      ext i
      have hi : (∑ x : Fin 5, E5 y (k.succAbove i) x * r' x) = 0 := congrFun hr'ker (k.succAbove i)
      have hi' : E5 y (k.succAbove i) k * r' k +
          ∑ j : Fin 4, E5 y (k.succAbove i) (k.succAbove j) * r' (k.succAbove j) = 0 :=
        (Fin.sum_univ_succAbove (fun x => E5 y (k.succAbove i) x * r' x) k).symm.trans hi
      rw [hr'k, mul_zero, zero_add] at hi'
      exact hi'
    have hdet : M.det = 1 := by rw [det_submatrix_E5, sq, zmod3_sq_eq_one hk]
    have hzero : r' ∘ k.succAbove = 0 := by
      have h := congrArg (M.adjugate *ᵥ ·) hMmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
      exact h
    refine ⟨c, sub_eq_zero.mp (funext fun i => ?_)⟩
    by_cases hik : i = k
    · subst hik; exact hr'k
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      exact congrFun hzero j
  · rintro ⟨c, rfl⟩; rw [Matrix.mulVec_smul, E5_mulVec_g5, smul_zero]

noncomputable def kerE5Equiv {y : Vec3} (hy : y ≠ 0) :
    K ≃ₗ[K] (Matrix.mulVecLin (E5 y)).ker :=
  let f : K →ₗ[K] (Matrix.mulVecLin (E5 y)).ker :=
    { toFun := fun c => ⟨c • g5 y, by
        change E5 y *ᵥ (c • g5 y) = 0; rw [Matrix.mulVec_smul, E5_mulVec_g5, smul_zero]⟩
      map_add' := fun a b => Subtype.ext (add_smul a b (g5 y))
      map_smul' := fun a b => Subtype.ext (mul_smul a b (g5 y)) }
  LinearEquiv.ofBijective f
    ⟨fun a b hab => sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val hab)).resolve_right
        (fun h => hy ((g5_eq_zero_iff y).mp h))),
     fun ⟨r, hr⟩ => by obtain ⟨c, hc⟩ := (mem_ker_E5_iff hy r).mp hr; exact ⟨c, Subtype.ext hc.symm⟩⟩

theorem card_ker_E5 {y : Vec3} (hy : y ≠ 0) : Nat.card (Matrix.mulVecLin (E5 y)).ker = 3 := by
  rw [← Nat.card_congr (kerE5Equiv hy).toEquiv, Nat.card_zmod]

theorem finrank_ker_E5 {y : Vec3} (hy : y ≠ 0) : Module.finrank K (Matrix.mulVecLin (E5 y)).ker = 1 := by
  rw [← (kerE5Equiv hy).finrank_eq, Module.finrank_self]

theorem rank_E5 {y : Vec3} (hy : y ≠ 0) : (E5 y).rank = 4 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (E5 y))
  rw [finrank_ker_E5 hy, Module.finrank_fin_fun] at hrn
  change Module.finrank K (LinearMap.range (Matrix.mulVecLin (E5 y))) = 4; omega

private theorem finrank_ker_rows {m : ℕ} (v : Fin m → Vec5) (hli : LinearIndependent K v) :
    Module.finrank K (Matrix.mulVecLin (Matrix.of v)).ker = 5 - m := by
  let M : Matrix (Fin m) (Fin 5) K := Matrix.of v
  have hkerT : (Matrix.mulVecLin Mᵀ).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro c hc
    have hsum : ∑ i : Fin m, c i • v i = 0 := by
      ext j; simpa [Matrix.mulVec, dotProduct, M, sum_apply, mul_comm] using congrFun hc j
    exact funext (Fintype.linearIndependent_iff.mp hli c hsum)
  have hrT : Mᵀ.rank = m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mᵀ)
    rw [hkerT, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn; exact hrn
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  rw [Module.finrank_fin_fun] at hrn
  change M.rank + Module.finrank K (Matrix.mulVecLin M).ker = 5 at hrn
  rw [← Matrix.rank_transpose, hrT] at hrn; dsimp only [M] at hrn; omega

theorem mem_range_E5_iff {y : Vec3} (hy : y ≠ 0) (w : Vec5) :
    (∃ s : Vec5, E5 y *ᵥ s = w) ↔ w ⬝ᵥ g5 y = 0 := by
  let M : Matrix (Fin 1) (Fin 5) K := Matrix.of ![g5 y]
  have hli : LinearIndependent K ![g5 y] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    exact (smul_eq_zero.mp (by simpa [Fin.sum_univ_one] using hc)).resolve_right
      (fun h => hy ((g5_eq_zero_iff y).mp h))
  have hle : LinearMap.range (Matrix.mulVecLin (E5 y)) ≤ (Matrix.mulVecLin M).ker := by
    rintro _ ⟨s, rfl⟩; ext i; fin_cases i
    change g5 y ⬝ᵥ (E5 y *ᵥ s) = 0; rw [dot_E5_skew, E5_mulVec_g5, dotProduct_zero, neg_zero]
  have heq : LinearMap.range (Matrix.mulVecLin (E5 y)) = (Matrix.mulVecLin M).ker :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_ker_rows ![g5 y] hli]; exact rank_E5 hy)
  constructor
  · rintro ⟨s, rfl⟩; rw [dotProduct_comm]; exact congrFun (hle ⟨s, rfl⟩) 0
  · intro hw
    have hmem : w ∈ (Matrix.mulVecLin M).ker := by
      ext i; fin_cases i; change g5 y ⬝ᵥ w = 0; rw [dotProduct_comm]; exact hw
    rwa [← heq] at hmem

-- Section 3: Bordering lemma (border1) and single-drop counts

def border1Ker (y : Vec3) (w : Vec5) : Submodule K (Vec5 × K) :=
  { carrier := {p | w ⬝ᵥ p.1 = 0 ∧ E5 y *ᵥ p.1 - p.2 • w = 0}
    zero_mem' := ⟨dotProduct_zero w, by simp⟩, add_mem' := fun {p q} hp hq =>
      ⟨by change w ⬝ᵥ (p.1 + q.1) = 0; rw [dotProduct_add, hp.1, hq.1, add_zero],
       by change E5 y *ᵥ (p.1 + q.1) - (p.2 + q.2) • w = 0
          rw [Matrix.mulVec_add, add_smul]
          calc E5 y *ᵥ p.1 + E5 y *ᵥ q.1 - (p.2 • w + q.2 • w)
              = (E5 y *ᵥ p.1 - p.2 • w) + (E5 y *ᵥ q.1 - q.2 • w) := by abel
            _ = 0 := by rw [hp.2, hq.2, add_zero]⟩
    smul_mem' := fun c {p} hp =>
      ⟨by change w ⬝ᵥ (c • p.1) = 0; rw [dotProduct_smul, hp.1, smul_zero],
       by change E5 y *ᵥ (c • p.1) - (c * p.2) • w = 0
          rw [Matrix.mulVec_smul, mul_smul, ← smul_sub, hp.2, smul_zero]⟩ }

theorem mem_border1Ker (y : Vec3) (w : Vec5) (p : Vec5 × K) :
    p ∈ border1Ker y w ↔ w ⬝ᵥ p.1 = 0 ∧ E5 y *ᵥ p.1 - p.2 • w = 0 := Iff.rfl

def border1Mat (y : Vec3) (w : Vec5) : Matrix (Fin 5 ⊕ Fin 1) (Fin 5 ⊕ Fin 1) K :=
  Matrix.fromBlocks (E5 y) (-(Matrix.of ![w])ᵀ) (Matrix.of ![w]) 0

theorem border1Mat_mulVec (y : Vec3) (w : Vec5) (v : Fin 5 ⊕ Fin 1 → K) :
    border1Mat y w *ᵥ v = (E5 y *ᵥ (v ∘ Sum.inl) - v (Sum.inr 0) • w) ⊕ᵥ ![w ⬝ᵥ (v ∘ Sum.inl)] := by
  unfold border1Mat; rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]; congr 1
  · ext i; simp [Matrix.mulVec, dotProduct]; ring
  · ext i; fin_cases i; rfl

def border1Mat_kerEquiv (y : Vec3) (w : Vec5) :
    (Matrix.mulVecLin (border1Mat y w)).ker ≃ₗ[K] border1Ker y w where
  toFun p := ⟨(p.val ∘ Sum.inl, p.val (Sum.inr 0)), by
    have hp : border1Mat y w *ᵥ p.val = 0 := p.property
    rw [border1Mat_mulVec] at hp
    exact ⟨congrFun hp (Sum.inr 0), funext fun i => congrFun hp (Sum.inl i)⟩⟩
  invFun q := ⟨Sum.elim q.val.1 ![q.val.2], by
    change border1Mat y w *ᵥ Sum.elim q.val.1 ![q.val.2] = 0
    rw [border1Mat_mulVec]; ext i; rcases i with i | i
    · exact congrFun q.property.2 i
    · fin_cases i; exact q.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Subtype.ext (funext fun i => by rcases i with i | i; rfl; fin_cases i; rfl)
  right_inv _ := rfl

private theorem card_dot5_ker {w : Vec5} (hw : w ≠ 0) :
    Nat.card {r : Vec5 // w ⬝ᵥ r = 0} = 81 := by
  let M : Matrix (Fin 1) (Fin 5) K := Matrix.of ![w]
  have hli : LinearIndependent K ![w] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    exact (smul_eq_zero.mp (by simpa [Fin.sum_univ_one] using hc)).resolve_right hw
  let e : {r : Vec5 // w ⬝ᵥ r = 0} ≃ (Matrix.mulVecLin M).ker :=
    { toFun := fun r => ⟨r.val, by ext i; fin_cases i; exact r.property⟩
      invFun := fun r => ⟨r.val, congrFun r.property 0⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod, finrank_ker_rows ![w] hli]; decide

theorem card_border1Ker (y : Vec3) (w : Vec5) :
    Nat.card (border1Ker y w) =
      if y = 0 then (if w = 0 then 729 else 81)
      else (if w ⬝ᵥ g5 y = 0 then 9 else 1) := by
  by_cases hy : y = 0
  · subst hy; rw [ite_eq_left rfl]
    by_cases hw : w = 0
    · subst hw; rw [ite_eq_left rfl]
      let e : border1Ker 0 0 ≃ Vec5 × K :=
        { toFun := Subtype.val, invFun := fun p => ⟨p, ⟨zero_dotProduct p.1, by simp [E5_zero]⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_pi]; simp [ZMod.card]
    · rw [ite_eq_right hw]
      let e : border1Ker 0 w ≃ {r : Vec5 // w ⬝ᵥ r = 0} :=
        { toFun := fun p => ⟨p.val.1, p.property.1⟩
          invFun := fun r => ⟨(r.val, 0), ⟨r.property, by simp [E5_zero]⟩⟩
          left_inv := fun ⟨⟨r, z⟩, hp⟩ => by
            have hz := hp.2; rw [E5_zero, Matrix.zero_mulVec, zero_sub, neg_eq_zero] at hz
            exact Subtype.ext (Prod.ext rfl ((smul_eq_zero.mp hz).resolve_right hw).symm)
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e]; exact card_dot5_ker hw
  · rw [ite_eq_right hy]
    by_cases hwg : w ⬝ᵥ g5 y = 0
    · rw [ite_eq_left hwg]
      obtain ⟨s, hs⟩ := (mem_range_E5_iff hy w).mpr hwg
      have hws : w ⬝ᵥ s = 0 := by rw [← hs, dotProduct_comm, E5_dot_self]
      let f : K × K → border1Ker y w := fun p => ⟨(p.1 • g5 y + p.2 • s, p.2),
        ⟨by change w ⬝ᵥ (p.1 • g5 y + p.2 • s) = 0; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hwg, hws]; simp,
         by change E5 y *ᵥ (p.1 • g5 y + p.2 • s) - p.2 • w = 0
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, E5_mulVec_g5, hs, smul_zero, zero_add, sub_self]⟩⟩
      have hbij : Function.Bijective f :=
        ⟨fun ⟨c1, z1⟩ ⟨c2, z2⟩ hab => by
          have hz : z1 = z2 := congrArg (fun q : border1Ker y w => q.val.2) hab
          subst hz
          have hr : c1 • g5 y + z1 • s = c2 • g5 y + z1 • s := congrArg (fun q : border1Ker y w => q.val.1) hab
          exact Prod.ext (sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact add_right_cancel hr)).resolve_right
            (fun h => hy ((g5_eq_zero_iff y).mp h)))) rfl,
         fun ⟨⟨r, z⟩, hp⟩ => by
          obtain ⟨c, hc⟩ := (mem_ker_E5_iff hy (r - z • s)).mp (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hs]; exact hp.2)
          exact ⟨(c, z), Subtype.ext (Prod.ext (by dsimp only [f]; rw [← hc, sub_add_cancel]) rfl)⟩⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, Nat.card_zmod]
    · rw [ite_eq_right hwg]
      let e : border1Ker y w ≃ Unit :=
        { toFun := fun _ => (), invFun := fun _ => ⟨(0, 0), ⟨dotProduct_zero w, by simp⟩⟩
          left_inv := fun ⟨⟨r, z⟩, hp⟩ => by
            have hz0 : z = 0 := by
              by_contra hzne
              exact hwg ((mem_range_E5_iff hy w).mp ⟨z • r, by
                rw [Matrix.mulVec_smul, sub_eq_zero.mp hp.2, smul_smul, zmod3_sq_eq_one hzne, one_smul]⟩)
            subst hz0
            have hz' := hp.2; rw [zero_smul, sub_zero] at hz'
            obtain ⟨c, rfl⟩ := (mem_ker_E5_iff hy r).mp hz'
            have hr : c * (w ⬝ᵥ g5 y) = 0 := by simpa [dotProduct_smul] using hp.1
            have hc0 := (mul_eq_zero.mp hr).resolve_right hwg
            subst hc0; exact Subtype.ext (by simp)
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_unique]

theorem finrank_border1Ker (y : Vec3) (w : Vec5) :
    Module.finrank K (border1Ker y w) =
      if y = 0 then (if w = 0 then 6 else 4) else (if w ⬝ᵥ g5 y = 0 then 2 else 0) := by
  have hcard := card_border1Ker y w
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod] at hcard
  have hinj := Nat.pow_right_injective (by decide : 1 < 3)
  by_cases hy : y = 0
  · rw [ite_eq_left hy] at hcard ⊢
    by_cases hw : w = 0
    · rw [ite_eq_left hw] at hcard ⊢; exact hinj hcard
    · rw [ite_eq_right hw] at hcard ⊢; exact hinj hcard
  · rw [ite_eq_right hy] at hcard ⊢
    by_cases hwg : w ⬝ᵥ g5 y = 0
    · rw [ite_eq_left hwg] at hcard ⊢; exact hinj hcard
    · rw [ite_eq_right hwg] at hcard ⊢; exact hinj hcard

theorem border1Ker_exists_snd_ne_zero_iff (y : Vec3) (w : Vec5) :
    (∃ p ∈ border1Ker y w, p.2 ≠ 0) ↔ (y ≠ 0 ∧ w ⬝ᵥ g5 y = 0) ∨ (y = 0 ∧ w = 0) := by
  by_cases hy : y = 0
  · subst hy
    by_cases hw : w = 0
    · subst hw
      exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => ⟨(0, 1), ⟨dotProduct_zero 0, by simp [E5_zero]⟩, one_ne_zero⟩⟩
    · constructor
      · rintro ⟨⟨r, z⟩, hp, hzne⟩
        have hz := hp.2; rw [E5_zero, Matrix.zero_mulVec, zero_sub, neg_eq_zero] at hz
        exact absurd ((smul_eq_zero.mp hz).resolve_right hw) hzne
      · rintro (⟨h, _⟩ | ⟨_, h⟩); exact absurd rfl h; exact absurd h hw
  · by_cases hwg : w ⬝ᵥ g5 y = 0
    · exact ⟨fun _ => Or.inl ⟨hy, hwg⟩, fun _ => by
        obtain ⟨s, hs⟩ := (mem_range_E5_iff hy w).mpr hwg
        exact ⟨(s, 1), ⟨by rw [← hs, dotProduct_comm, E5_dot_self], by rw [hs, one_smul, sub_self]⟩, one_ne_zero⟩⟩
    · constructor
      · rintro ⟨⟨r, z⟩, hp, hzne⟩
        exact absurd ((mem_range_E5_iff hy w).mp ⟨z • r, by
          rw [Matrix.mulVec_smul, sub_eq_zero.mp hp.2, smul_smul, zmod3_sq_eq_one hzne, one_smul]⟩) hwg
      · rintro (⟨_, h⟩ | ⟨h, _⟩); exact absurd h hwg; exact absurd h hy

def zCount (d : Vec5) : ℕ := ∑ y : Vec3, if isRay3 y ∧ d ⬝ᵥ g5 y = 0 then 1 else 0
theorem zCount_zero : zCount 0 = 13 := by unfold zCount; simp only [zero_dotProduct, and_true]; exact card_isRay3
theorem zCount_neg (d : Vec5) : zCount (-d) = zCount d := sum_congr rfl fun _ _ => by simp only [neg_dotProduct, neg_eq_zero]
theorem zCount_smul {c : K} (hc : c ≠ 0) (d : Vec5) : zCount (c • d) = zCount d :=
  sum_congr rfl fun _ _ => by simp only [smul_dotProduct, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem sum_ne_zero_dot_g5 (d : Vec5) :
    (∑ y : Vec3, if y ≠ 0 ∧ d ⬝ᵥ g5 y = 0 then (1 : ℕ) else 0) = 2 * zCount d := by
  have h1 : (∑ y : Vec3, if y ≠ 0 ∧ d ⬝ᵥ g5 y = 0 then (1 : ℕ) else 0) =
      ∑ y : Vec3, if y ≠ 0 then (if d ⬝ᵥ g5 y = 0 then 1 else 0) else 0 :=
    sum_congr rfl fun y _ => by by_cases hy : y ≠ 0 <;> simp [hy]
  have h2 : zCount d = ∑ y : Vec3, if isRay3 y then (if d ⬝ᵥ g5 y = 0 then 1 else 0) else 0 :=
    sum_congr rfl fun y _ => by by_cases hy : isRay3 y <;> simp [hy]
  rw [h1, h2]; exact sum_ne_zero_eq_two_mul_sum_ray3 _ fun y => by rw [g5_neg]

def eta (lam : Vec3 →ₗ[K] Vec5) (v : Vec5) (y : Vec3) : ℕ :=
  if y = 0 then (if v = 0 then 81 else 0) else (if (lam y + v) ⬝ᵥ g5 y = 0 then 1 else 0)

theorem card_border1Ker_shift (lam : Vec3 →ₗ[K] Vec5) (v : Vec5) (y : Vec3) :
    Nat.card (border1Ker y (lam y + v)) = (if y = 0 then 81 else 1) + 8 * eta lam v y := by
  rw [card_border1Ker]; unfold eta
  by_cases hy : y = 0
  · subst hy; simp only [map_zero, zero_add, ↓reduceIte]; split_ifs <;> rfl
  · rw [ite_eq_right hy, ite_eq_right hy, ite_eq_right hy]; split_ifs <;> rfl

theorem card_border1Ker_shift_snd (lam : Vec3 →ₗ[K] Vec5) (v : Vec5) (y : Vec3) :
    (if (y ≠ 0 ∧ (lam y + v) ⬝ᵥ g5 y = 0) ∨ (y = 0 ∧ lam y + v = 0)
      then Nat.card (border1Ker y (lam y + v)) else 0) = 9 * eta lam v y := by
  rw [card_border1Ker]; unfold eta
  by_cases hy : y = 0
  · subst hy; simp only [ne_eq, not_true_eq_false, false_and, map_zero, zero_add, true_and,
      false_or, ↓reduceIte]; split_ifs <;> rfl
  · rw [ite_eq_right hy, ite_eq_right hy]
    by_cases h0 : (lam y + v) ⬝ᵥ g5 y = 0
    · rw [ite_eq_left (Or.inl ⟨hy, h0⟩), ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact h0 h; exact hy h), ite_eq_right h0]

theorem sum_card_border1Ker_shift (lam : Vec3 →ₗ[K] Vec5) (v : Vec5) :
    (∑ y : Vec3, Nat.card (border1Ker y (lam y + v))) = 107 + 8 * ∑ y : Vec3, eta lam v y := by
  have h107 : (∑ y : Vec3, if y = 0 then (81 : ℕ) else 1) = 107 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Vec3)), ite_eq_left rfl]
    have hrest : (∑ y ∈ univ.erase (0 : Vec3), if y = 0 then (81 : ℕ) else 1) = 26 := by
      rw [sum_congr rfl fun y hy => ite_eq_right (mem_erase.mp hy).1,
        sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ, card_vec3]
    omega
  simp_rw [card_border1Ker_shift, sum_add_distrib, ← mul_sum, h107]

theorem sum_card_border1Ker (d : Vec5) :
    (∑ y : Vec3, Nat.card (border1Ker y d)) = 107 + 16 * zCount d + (if d = 0 then 648 else 0) := by
  have h := sum_card_border1Ker_shift 0 d
  simp only [LinearMap.zero_apply, zero_add] at h; rw [h]
  have heta : (∑ y : Vec3, eta 0 d y) = 2 * zCount d + (if d = 0 then 81 else 0) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Vec3))]
    have h0 : eta 0 d 0 = if d = 0 then 81 else 0 := by simp [eta]
    have hrest : (∑ y ∈ univ.erase (0 : Vec3), eta 0 d y) = 2 * zCount d := by
      rw [← sum_ne_zero_dot_g5 d, ← add_sum_erase _ _ (mem_univ (0 : Vec3))]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
      refine sum_congr rfl fun y hy => by have hy0 := (mem_erase.mp hy).1; simp [eta, hy0]
    rw [h0, hrest, add_comm]
  rw [heta]; split_ifs <;> omega

-- Section 4: Double-drop (border2), Compatible5, and compatibility criteria

def border2Ker (y : Vec3) (d1 d2 : Vec5) : Submodule K (Vec5 × K × K) :=
  { carrier := {p | d1 ⬝ᵥ p.1 = 0 ∧ d2 ⬝ᵥ p.1 = 0 ∧ E5 y *ᵥ p.1 - p.2.1 • d1 - p.2.2 • d2 = 0}
    zero_mem' := ⟨dotProduct_zero d1, dotProduct_zero d2, by simp⟩, add_mem' := fun {p q} hp hq =>
      ⟨by change d1 ⬝ᵥ (p.1 + q.1) = 0; rw [dotProduct_add, hp.1, hq.1, add_zero],
       by change d2 ⬝ᵥ (p.1 + q.1) = 0; rw [dotProduct_add, hp.2.1, hq.2.1, add_zero],
       by change E5 y *ᵥ (p.1 + q.1) - (p.2.1 + q.2.1) • d1 - (p.2.2 + q.2.2) • d2 = 0
          rw [Matrix.mulVec_add, add_smul, add_smul]
          calc E5 y *ᵥ p.1 + E5 y *ᵥ q.1 - (p.2.1 • d1 + q.2.1 • d1) - (p.2.2 • d2 + q.2.2 • d2)
              = (E5 y *ᵥ p.1 - p.2.1 • d1 - p.2.2 • d2) + (E5 y *ᵥ q.1 - q.2.1 • d1 - q.2.2 • d2) := by abel
            _ = 0 := by rw [hp.2.2, hq.2.2, add_zero]⟩
    smul_mem' := fun c {p} hp =>
      ⟨by change d1 ⬝ᵥ (c • p.1) = 0; rw [dotProduct_smul, hp.1, smul_zero],
       by change d2 ⬝ᵥ (c • p.1) = 0; rw [dotProduct_smul, hp.2.1, smul_zero],
       by change E5 y *ᵥ (c • p.1) - (c * p.2.1) • d1 - (c * p.2.2) • d2 = 0
          rw [Matrix.mulVec_smul, mul_smul, mul_smul, ← smul_sub, ← smul_sub, hp.2.2, smul_zero]⟩ }

theorem mem_border2Ker (y : Vec3) (d1 d2 : Vec5) (p : Vec5 × K × K) :
    p ∈ border2Ker y d1 d2 ↔
      d1 ⬝ᵥ p.1 = 0 ∧ d2 ⬝ᵥ p.1 = 0 ∧ E5 y *ᵥ p.1 - p.2.1 • d1 - p.2.2 • d2 = 0 := Iff.rfl

def border2Mat (y : Vec3) (d1 d2 : Vec5) : Matrix (Fin 5 ⊕ Fin 2) (Fin 5 ⊕ Fin 2) K :=
  Matrix.fromBlocks (E5 y) (-(Matrix.of ![d1, d2])ᵀ) (Matrix.of ![d1, d2]) 0

theorem border2Mat_mulVec (y : Vec3) (d1 d2 : Vec5) (v : Fin 5 ⊕ Fin 2 → K) :
    border2Mat y d1 d2 *ᵥ v =
      (E5 y *ᵥ (v ∘ Sum.inl) - v (Sum.inr 0) • d1 - v (Sum.inr 1) • d2) ⊕ᵥ
      ![d1 ⬝ᵥ (v ∘ Sum.inl), d2 ⬝ᵥ (v ∘ Sum.inl)] := by
  unfold border2Mat; rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]; congr 1
  · ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · ext i; fin_cases i <;> rfl

def border2Mat_kerEquiv (y : Vec3) (d1 d2 : Vec5) :
    (Matrix.mulVecLin (border2Mat y d1 d2)).ker ≃ₗ[K] border2Ker y d1 d2 where
  toFun p := ⟨(p.val ∘ Sum.inl, p.val (Sum.inr 0), p.val (Sum.inr 1)), by
    have hp : border2Mat y d1 d2 *ᵥ p.val = 0 := p.property
    rw [border2Mat_mulVec] at hp
    exact ⟨congrFun hp (Sum.inr 0), congrFun hp (Sum.inr 1), funext fun i => congrFun hp (Sum.inl i)⟩⟩
  invFun q := ⟨Sum.elim q.val.1 ![q.val.2.1, q.val.2.2], by
    change border2Mat y d1 d2 *ᵥ Sum.elim q.val.1 ![q.val.2.1, q.val.2.2] = 0
    rw [border2Mat_mulVec]; ext i; rcases i with i | i
    · exact congrFun q.property.2.2 i
    · fin_cases i; exact q.property.1; exact q.property.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Subtype.ext (funext fun i => by rcases i with i | i; rfl; fin_cases i <;> rfl)
  right_inv _ := rfl

def Compatible5 (d1 d2 : Vec5) : Prop :=
  LinearIndependent K ![d1, d2] ∧ ∀ y : Vec3, y ≠ 0 → Nat.card (border2Ker y d1 d2) = 3

theorem linearIndependent_pair_iff (d1 d2 : Vec5) :
    LinearIndependent K ![d1, d2] ↔ ∀ a b : K, a • d1 + b • d2 = 0 → a = 0 ∧ b = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b hab; have h0 := h ![a, b] (by simpa [Fin.sum_univ_two] using hab); exact ⟨h0 0, h0 1⟩
  · intro h g hg i
    have hab := h (g 0) (g 1) (by simpa [Fin.sum_univ_two] using hg)
    fin_cases i; exact hab.1; exact hab.2

theorem Compatible5.ne_zero_left {d1 d2 : Vec5} (h : Compatible5 d1 d2) : d1 ≠ 0 :=
  fun hz => absurd ((linearIndependent_pair_iff d1 d2).mp h.1 1 0 (by simp [hz])).1 (by decide)

theorem Compatible5.ne_zero_right {d1 d2 : Vec5} (h : Compatible5 d1 d2) : d2 ≠ 0 :=
  fun hz => absurd ((linearIndependent_pair_iff d1 d2).mp h.1 0 1 (by simp [hz])).2 (by decide)

theorem Compatible5.symm {d1 d2 : Vec5} (h : Compatible5 d1 d2) : Compatible5 d2 d1 := by
  refine ⟨(linearIndependent_pair_iff d2 d1).mpr fun a b hab => ?_, fun y hy => ?_⟩
  · have := (linearIndependent_pair_iff d1 d2).mp h.1 b a (by rw [add_comm]; exact hab); exact ⟨this.2, this.1⟩
  · let e : border2Ker y d2 d1 ≃ border2Ker y d1 d2 :=
      { toFun := fun p => ⟨(p.val.1, p.val.2.2, p.val.2.1), ⟨p.property.2.1, p.property.1, by rw [sub_right_comm]; exact p.property.2.2⟩⟩
        invFun := fun p => ⟨(p.val.1, p.val.2.2, p.val.2.1), ⟨p.property.2.1, p.property.1, by rw [sub_right_comm]; exact p.property.2.2⟩⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e]; exact h.2 y hy

theorem Compatible5.smul {d1 d2 : Vec5} (h : Compatible5 d1 d2)
    {c1 c2 : K} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) : Compatible5 (c1 • d1) (c2 • d2) := by
  refine ⟨(linearIndependent_pair_iff _ _).mpr fun a b hab => ?_, fun y hy => ?_⟩
  · rw [smul_smul, smul_smul] at hab
    have := (linearIndependent_pair_iff d1 d2).mp h.1 (a * c1) (b * c2) hab
    exact ⟨(mul_eq_zero.mp this.1).resolve_right hc1, (mul_eq_zero.mp this.2).resolve_right hc2⟩
  · let e : border2Ker y (c1 • d1) (c2 • d2) ≃ border2Ker y d1 d2 :=
      { toFun := fun p => ⟨(p.val.1, p.val.2.1 * c1, p.val.2.2 * c2),
          ⟨(mul_eq_zero.mp (by simpa [smul_dotProduct] using p.property.1)).resolve_left hc1,
           (mul_eq_zero.mp (by simpa [smul_dotProduct] using p.property.2.1)).resolve_left hc2,
           by simpa only [mul_smul] using p.property.2.2⟩⟩
        invFun := fun p => ⟨(p.val.1, p.val.2.1 * c1, p.val.2.2 * c2),
          ⟨by simp [smul_dotProduct, p.property.1], by simp [smul_dotProduct, p.property.2.1],
           by change E5 y *ᵥ p.val.1 - (p.val.2.1 * c1) • (c1 • d1) - (p.val.2.2 * c2) • (c2 • d2) = 0
              rw [smul_smul, mul_assoc, zmod3_sq_eq_one hc1, mul_one,
                smul_smul, mul_assoc, zmod3_sq_eq_one hc2, mul_one]; exact p.property.2.2⟩⟩
        left_inv := fun ⟨⟨_, a1, a2⟩, _⟩ => Subtype.ext (Prod.ext rfl (Prod.ext
          (by change a1 * c1 * c1 = a1; rw [mul_assoc, zmod3_sq_eq_one hc1, mul_one])
          (by change a2 * c2 * c2 = a2; rw [mul_assoc, zmod3_sq_eq_one hc2, mul_one])))
        right_inv := fun ⟨⟨_, a1, a2⟩, _⟩ => Subtype.ext (Prod.ext rfl (Prod.ext
          (by change a1 * c1 * c1 = a1; rw [mul_assoc, zmod3_sq_eq_one hc1, mul_one])
          (by change a2 * c2 * c2 = a2; rw [mul_assoc, zmod3_sq_eq_one hc2, mul_one]))) }
    rw [Nat.card_congr e]; exact h.2 y hy

private def pairAnn (d1 d2 : Vec5) : Submodule K Vec5 :=
  { carrier := {r | d1 ⬝ᵥ r = 0 ∧ d2 ⬝ᵥ r = 0}
    zero_mem' := ⟨dotProduct_zero d1, dotProduct_zero d2⟩, add_mem' := fun {r s} hr hs =>
      ⟨by change d1 ⬝ᵥ (r + s) = 0; rw [dotProduct_add, hr.1, hs.1, add_zero],
       by change d2 ⬝ᵥ (r + s) = 0; rw [dotProduct_add, hr.2, hs.2, add_zero]⟩
    smul_mem' := fun c {r} hr =>
      ⟨by change d1 ⬝ᵥ (c • r) = 0; rw [dotProduct_smul, hr.1, smul_zero],
       by change d2 ⬝ᵥ (c • r) = 0; rw [dotProduct_smul, hr.2, smul_zero]⟩ }

private theorem finrank_pairAnn {d1 d2 : Vec5} (hli : LinearIndependent K ![d1, d2]) :
    Module.finrank K (pairAnn d1 d2) = 3 := by
  let M : Matrix (Fin 2) (Fin 5) K := Matrix.of ![d1, d2]
  have heq : pairAnn d1 d2 = (Matrix.mulVecLin M).ker := by
    ext r; constructor
    · intro hr; ext i; fin_cases i; exact hr.1; exact hr.2
    · intro hr; exact ⟨congrFun hr 0, congrFun hr 1⟩
  rw [heq]; exact finrank_ker_rows ![d1, d2] hli

theorem card_border2Ker_zero {d1 d2 : Vec5} (hli : LinearIndependent K ![d1, d2]) :
    Nat.card (border2Ker 0 d1 d2) = 27 := by
  let e : border2Ker 0 d1 d2 ≃ pairAnn d1 d2 :=
    { toFun := fun p => ⟨p.val.1, ⟨p.property.1, p.property.2.1⟩⟩
      invFun := fun r => ⟨(r.val, 0, 0), ⟨r.property.1, r.property.2, by simp [E5_zero]⟩⟩
      left_inv := fun ⟨⟨r, a1, a2⟩, hp⟩ => by
        have hz := hp.2.2; rw [E5_zero, Matrix.zero_mulVec] at hz
        have hab := (linearIndependent_pair_iff d1 d2).mp hli a1 a2
          (neg_eq_zero.mp (by calc -(a1 • d1 + a2 • d2) = 0 - a1 • d1 - a2 • d2 := by abel
            _ = 0 := hz))
        exact Subtype.ext (Prod.ext rfl (Prod.ext hab.1.symm hab.2.symm))
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod, finrank_pairAnn hli]; decide

theorem Compatible5.card_zero {d1 d2 : Vec5} (h : Compatible5 d1 d2) :
    Nat.card (border2Ker 0 d1 d2) = 27 := card_border2Ker_zero h.1

theorem Compatible5.rank_border2Mat {d1 d2 : Vec5} (h : Compatible5 d1 d2)
    {y : Vec3} (hy : y ≠ 0) : (border2Mat y d1 d2).rank = 6 := by
  have hcard : Nat.card (Matrix.mulVecLin (border2Mat y d1 d2)).ker = 3 := by
    rw [Nat.card_congr (border2Mat_kerEquiv y d1 d2).toEquiv]; exact h.2 y hy
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod] at hcard
  have hker : Module.finrank K (Matrix.mulVecLin (border2Mat y d1 d2)).ker = 1 :=
    Nat.pow_right_injective (by decide : 1 < 3) (by simpa [pow_one] using hcard)
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (border2Mat y d1 d2))
  rw [hker, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hrn
  change Module.finrank K (LinearMap.range (Matrix.mulVecLin (border2Mat y d1 d2))) = 6; omega

theorem Compatible5.sum_card_border2Ker {d1 d2 : Vec5} (h : Compatible5 d1 d2) :
    (∑ y : Vec3, Nat.card (border2Ker y d1 d2)) = 105 := by
  rw [← add_sum_erase _ _ (mem_univ (0 : Vec3)), h.card_zero]
  have hrest : (∑ y ∈ univ.erase (0 : Vec3), Nat.card (border2Ker y d1 d2)) = 78 := by
    rw [sum_congr rfl fun y hy => h.2 y (mem_erase.mp hy).1,
      sum_const, card_erase_of_mem (mem_univ _), card_univ, card_vec3]; rfl
  omega

def det3 (p q t : Vec3) : K :=
  p 0 * (q 1 * t 2 - q 2 * t 1) + p 1 * (q 2 * t 0 - q 0 * t 2) + p 2 * (q 0 * t 1 - q 1 * t 0)

private theorem det3_ne_zero_mul_ne_zero {p q t y : Vec3}
    (hdet : det3 p q t ≠ 0) (hy : y ≠ 0) :
    y ⬝ᵥ p ≠ 0 ∨ y ⬝ᵥ q ≠ 0 ∨ y ⬝ᵥ t ≠ 0 := by
  by_contra! hall; rcases hall with ⟨hp, hq, ht⟩
  simp only [dotProduct, Fin.sum_univ_three] at hp hq ht
  apply hy; ext i; fin_cases i
  · exact (mul_eq_zero.mp (by unfold det3; linear_combination (q 1 * t 2 - q 2 * t 1) * hp +
      (t 1 * p 2 - t 2 * p 1) * hq + (p 1 * q 2 - p 2 * q 1) * ht : det3 p q t * y 0 = 0)).resolve_left hdet
  · exact (mul_eq_zero.mp (by unfold det3; linear_combination (q 2 * t 0 - q 0 * t 2) * hp +
      (t 2 * p 0 - t 0 * p 2) * hq + (p 2 * q 0 - p 0 * q 2) * ht : det3 p q t * y 1 = 0)).resolve_left hdet
  · exact (mul_eq_zero.mp (by unfold det3; linear_combination (q 0 * t 1 - q 1 * t 0) * hp +
      (t 0 * p 1 - t 1 * p 0) * hq + (p 0 * q 1 - p 1 * q 0) * ht : det3 p q t * y 2 = 0)).resolve_left hdet

def sumVec3 {M : Type*} [AddCommMonoid M] (f : Vec3 → M) : M :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f ![a, b, c]

theorem sumVec3_eq {M : Type*} [AddCommMonoid M] (f : Vec3 → M) :
    sumVec3 f = ∑ y : Vec3, f y := by
  let e : (K × K × K) ≃ Vec3 :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2], invFun := fun y => (y 0, y 1, y 2)
      left_inv := fun _ => rfl, right_inv := fun y => funext fun i => by fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun t => f ![t.1, t.2.1, t.2.2]) f (fun _ => rfl)]
  simp_rw [Fintype.sum_prod_type]; rfl

private abbrev Skew3Ker (a b c : K) :=
  {x : Vec3 // a * x 1 + b * x 2 = 0 ∧ -a * x 0 + c * x 2 = 0 ∧ -b * x 0 - c * x 1 = 0}

private theorem ker_skew3_card (a b c : K) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : Nat.card (Skew3Ker a b c) = 3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, ← sumVec3_eq]
  revert a b c hne; decide

private theorem mem_span_pair_iff_orthog_pairAnn {d1 d2 : Vec5}
    (hli : LinearIndependent K ![d1, d2]) (w : Vec5) :
    (∃ a1 a2 : K, w = a1 • d1 + a2 • d2) ↔ ∀ s ∈ pairAnn d1 d2, s ⬝ᵥ w = 0 := by
  let b := Module.finBasisOfFinrankEq K (pairAnn d1 d2) (finrank_pairAnn hli)
  let M : Matrix (Fin 3) (Fin 5) K := Matrix.of (fun i => (b i).val)
  have hb_li := b.linearIndependent.map' (pairAnn d1 d2).subtype (Submodule.ker_subtype _)
  let S : Submodule K Vec5 := Submodule.span K ({d1, d2} : Set Vec5)
  have hST : S ≤ (Matrix.mulVecLin M).ker := by
    rw [Submodule.span_le]; rintro v (hv | hv) <;> subst hv <;> ext i
    · change (b i).val ⬝ᵥ v = 0; rw [dotProduct_comm]; exact (b i).property.1
    · change (b i).val ⬝ᵥ v = 0; rw [dotProduct_comm]; exact (b i).property.2
  have hSdim : Module.finrank K S = 2 := by
    have hrange : Set.range ![d1, d2] = ({d1, d2} : Set Vec5) := by ext v; simp [or_comm]
    rw [show S = Submodule.span K (Set.range ![d1, d2]) by rw [hrange], finrank_span_eq_card hli, Fintype.card_fin]
  have heq : S = (Matrix.mulVecLin M).ker :=
    Submodule.eq_of_le_of_finrank_eq hST (by rw [hSdim, finrank_ker_rows (fun i => (b i).val) hb_li])
  constructor
  · rintro ⟨a1, a2, rfl⟩ s hs
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm s d1, dotProduct_comm s d2, hs.1, hs.2]; simp
  · intro hw
    obtain ⟨a1, a2, h⟩ := Submodule.mem_span_pair.mp (by rw [heq]; ext i; exact hw (b i).val (b i).property : w ∈ S)
    exact ⟨a1, a2, h.symm⟩

theorem compatible5_of_basis_det {d1 d2 v0 v1 v2 : Vec5}
    (hli : LinearIndependent K ![d1, d2])
    (hd1 : d1 ⬝ᵥ v0 = 0 ∧ d1 ⬝ᵥ v1 = 0 ∧ d1 ⬝ᵥ v2 = 0)
    (hd2 : d2 ⬝ᵥ v0 = 0 ∧ d2 ⬝ᵥ v1 = 0 ∧ d2 ⬝ᵥ v2 = 0)
    (hdet : det3 (form3 v0 v1) (form3 v0 v2) (form3 v1 v2) ≠ 0) :
    Compatible5 d1 d2 := by
  refine ⟨hli, fun y hy => ?_⟩
  let b := Module.finBasisOfFinrankEq K (pairAnn d1 d2) (finrank_pairAnn hli)
  let a01 : K := (b 0).val ⬝ᵥ (E5 y *ᵥ (b 1).val)
  let a02 : K := (b 0).val ⬝ᵥ (E5 y *ᵥ (b 2).val)
  let a12 : K := (b 1).val ⬝ᵥ (E5 y *ᵥ (b 2).val)
  have hrepr (u : pairAnn d1 d2) : u.val = ∑ i : Fin 3, b.repr u i • (b i).val := by
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using congrArg (pairAnn d1 d2).subtype (b.sum_repr u).symm
  have hne : a01 ≠ 0 ∨ a02 ≠ 0 ∨ a12 ≠ 0 := by
    by_contra! hall; rcases hall with ⟨h01, h02, h12⟩
    have hpair (i j : Fin 3) : (b i).val ⬝ᵥ (E5 y *ᵥ (b j).val) = 0 := by
      fin_cases i <;> fin_cases j
      · exact E5_dot_self y _
      · exact h01
      · exact h02
      · change (b 1).val ⬝ᵥ (E5 y *ᵥ (b 0).val) = 0; rw [dot_E5_skew]; change -a01 = 0; rw [h01, neg_zero]
      · exact E5_dot_self y _
      · exact h12
      · change (b 2).val ⬝ᵥ (E5 y *ᵥ (b 0).val) = 0; rw [dot_E5_skew]; change -a02 = 0; rw [h02, neg_zero]
      · change (b 2).val ⬝ᵥ (E5 y *ᵥ (b 1).val) = 0; rw [dot_E5_skew]; change -a12 = 0; rw [h12, neg_zero]
      · exact E5_dot_self y _
    have hzero (u w : pairAnn d1 d2) : u.val ⬝ᵥ (E5 y *ᵥ w.val) = 0 := by
      rw [hrepr u, hrepr w, sum_dotProduct]
      refine sum_eq_zero fun i _ => ?_
      rw [smul_dotProduct, Matrix.mulVec_sum, dotProduct_sum,
        sum_eq_zero fun j _ => by rw [Matrix.mulVec_smul, dotProduct_smul, hpair i j, smul_zero], smul_zero]
    have h3 := det3_ne_zero_mul_ne_zero hdet hy
    rw [← dot_E5_eq_dot_form3, ← dot_E5_eq_dot_form3, ← dot_E5_eq_dot_form3] at h3
    rcases h3 with h | h | h
    · exact h (hzero ⟨v0, ⟨hd1.1, hd2.1⟩⟩ ⟨v1, ⟨hd1.2.1, hd2.2.1⟩⟩)
    · exact h (hzero ⟨v0, ⟨hd1.1, hd2.1⟩⟩ ⟨v2, ⟨hd1.2.2, hd2.2.2⟩⟩)
    · exact h (hzero ⟨v1, ⟨hd1.2.1, hd2.2.1⟩⟩ ⟨v2, ⟨hd1.2.2, hd2.2.2⟩⟩)
  let Rad := {x : Fin 3 → K // a01 * x 1 + a02 * x 2 = 0 ∧ -a01 * x 0 + a12 * x 2 = 0 ∧ -a02 * x 0 - a12 * x 1 = 0}
  have hmemRad (x : Fin 3 → K) :
      (∀ s ∈ pairAnn d1 d2, s ⬝ᵥ (E5 y *ᵥ (∑ j : Fin 3, x j • (b j).val)) = 0) ↔
        (a01 * x 1 + a02 * x 2 = 0 ∧ -a01 * x 0 + a12 * x 2 = 0 ∧ -a02 * x 0 - a12 * x 1 = 0) := by
    have hcoeff (i : Fin 3) :
        (b i).val ⬝ᵥ (E5 y *ᵥ (∑ j : Fin 3, x j • (b j).val)) =
          ∑ j : Fin 3, x j * ((b i).val ⬝ᵥ (E5 y *ᵥ (b j).val)) := by
      rw [Matrix.mulVec_sum, dotProduct_sum]
      exact sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h0' : (b 0).val ⬝ᵥ (E5 y *ᵥ (∑ j : Fin 3, x j • (b j).val)) = a01 * x 1 + a02 * x 2 := by
      rw [hcoeff 0, Fin.sum_univ_three, E5_dot_self]; change x 0 * 0 + x 1 * a01 + x 2 * a02 = _; ring
    have h1' : (b 1).val ⬝ᵥ (E5 y *ᵥ (∑ j : Fin 3, x j • (b j).val)) = -a01 * x 0 + a12 * x 2 := by
      rw [hcoeff 1, Fin.sum_univ_three, E5_dot_self, dot_E5_skew y (b 1).val (b 0).val]
      change x 0 * (-a01) + x 1 * 0 + x 2 * a12 = _; ring
    have h2' : (b 2).val ⬝ᵥ (E5 y *ᵥ (∑ j : Fin 3, x j • (b j).val)) = -a02 * x 0 - a12 * x 1 := by
      rw [hcoeff 2, Fin.sum_univ_three, E5_dot_self, dot_E5_skew y (b 2).val (b 0).val,
        dot_E5_skew y (b 2).val (b 1).val]
      change x 0 * (-a02) + x 1 * (-a12) + x 2 * 0 = _; ring
    constructor
    · intro hall; exact ⟨h0' ▸ hall (b 0).val (b 0).property, h1' ▸ hall (b 1).val (b 1).property, h2' ▸ hall (b 2).val (b 2).property⟩
    · rintro ⟨e0, e1, e2⟩ s hs
      have hs' : s = ∑ i : Fin 3, b.repr ⟨s, hs⟩ i • (b i).val := hrepr ⟨s, hs⟩
      rw [hs', sum_dotProduct, Fin.sum_univ_three, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        h0', h1', h2', e0, e1, e2]; simp
  let f : border2Ker y d1 d2 → Rad := fun p =>
    let u : pairAnn d1 d2 := ⟨p.val.1, ⟨p.property.1, p.property.2.1⟩⟩
    ⟨fun i => b.repr u i, by
      rw [← hmemRad, ← hrepr u]
      exact (mem_span_pair_iff_orthog_pairAnn hli (E5 y *ᵥ p.val.1)).mp ⟨p.val.2.1, p.val.2.2, by
        calc E5 y *ᵥ p.val.1 = (E5 y *ᵥ p.val.1 - p.val.2.1 • d1 - p.val.2.2 • d2) +
              (p.val.2.1 • d1 + p.val.2.2 • d2) := by abel
          _ = p.val.2.1 • d1 + p.val.2.2 • d2 := by rw [p.property.2.2, zero_add]⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun ⟨⟨r1, a1, b1⟩, hp1⟩ ⟨⟨r2, a2, b2⟩, hp2⟩ heq => by
      have hr : r1 = r2 := congrArg Subtype.val (b.repr.injective (Finsupp.ext fun i => congrFun (congrArg Subtype.val heq) i))
      subst hr
      have hab := (linearIndependent_pair_iff d1 d2).mp hli (a1 - a2) (b1 - b2) (by
        rw [sub_smul, sub_smul]
        calc a1 • d1 - a2 • d1 + (b1 • d2 - b2 • d2)
            = (E5 y *ᵥ r1 - a2 • d1 - b2 • d2) - (E5 y *ᵥ r1 - a1 • d1 - b1 • d2) := by abel
          _ = 0 := by rw [hp1.2.2, hp2.2.2, sub_self])
      exact Subtype.ext (Prod.ext rfl (Prod.ext (sub_eq_zero.mp hab.1) (sub_eq_zero.mp hab.2))),
     fun x => by
      let u : pairAnn d1 d2 := ∑ j : Fin 3, x.val j • b j
      have hu : u.val = ∑ j : Fin 3, x.val j • (b j).val := by
        change (pairAnn d1 d2).subtype (∑ j : Fin 3, x.val j • b j) = _
        simp only [map_sum, map_smul, Submodule.coe_subtype]
      obtain ⟨a1, a2, ha⟩ := (mem_span_pair_iff_orthog_pairAnn hli (E5 y *ᵥ u.val)).mpr
        (by rw [hu]; exact (hmemRad x.val).mpr x.property)
      refine ⟨⟨(u.val, a1, a2), ⟨u.property.1, u.property.2,
        by change E5 y *ᵥ u.val - a1 • d1 - a2 • d2 = 0; rw [ha]; abel⟩⟩, Subtype.ext (funext fun i => by
        change b.repr u i = x.val i; simp [u, map_sum, b.repr_self, Finsupp.single_apply])⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij)]; exact ker_skew3_card a01 a02 a12 hne

def det2 (a b : Vec5) (i j : Fin 5) : K := a i * b j - b i * a j

def minorCol (a b : Vec5) (i j k : Fin 5) : Vec5 :=
  fun t => if t = k then det2 a b i j else if t = i then det2 a b j k else if t = j then det2 a b k i else 0

theorem dot_minorCol_left (a b : Vec5) {i j k : Fin 5}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) : a ⬝ᵥ minorCol a b i j k = 0 := by
  simp only [dotProduct, minorCol, det2]
  rw [← add_sum_erase _ _ (mem_univ k),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hki.symm, mem_univ i⟩),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_erase.mpr ⟨hkj.symm, mem_univ j⟩⟩)]
  have hrest : ∑ x ∈ (((univ : Finset (Fin 5)).erase k).erase i).erase j,
      a x * (if x = k then a i * b j - b i * a j
        else if x = i then a j * b k - b j * a k
        else if x = j then a k * b i - b k * a i else 0) = 0 :=
    sum_eq_zero fun x hx => by
      have hxj := (mem_erase.mp hx).1
      have hxi := (mem_erase.mp (mem_erase.mp hx).2).1
      have hxk := (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).1
      simp [hxi, hxj, hxk]
  rw [hrest, add_zero]; simp only [↓reduceIte, hki.symm, hkj.symm, hij.symm]; ring

theorem dot_minorCol_right (a b : Vec5) {i j k : Fin 5}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) : b ⬝ᵥ minorCol a b i j k = 0 := by
  have hmc : minorCol a b i j k = -minorCol b a i j k := by
    ext t; unfold minorCol det2; simp only [Pi.neg_apply]; split_ifs <;> ring
  rw [hmc, dotProduct_neg, dot_minorCol_left b a hij hki hkj, neg_zero]

theorem linearIndependent_of_det2_ne_zero {d1 d2 : Vec5} {i j : Fin 5}
    (hq : det2 d1 d2 i j ≠ 0) : LinearIndependent K ![d1, d2] := by
  rw [linearIndependent_pair_iff]; intro a b hab
  have hi : a * d1 i + b * d2 i = 0 := congrFun hab i
  have hj : a * d1 j + b * d2 j = 0 := congrFun hab j
  exact ⟨(mul_eq_zero.mp (by unfold det2; linear_combination d2 j * hi - d2 i * hj : det2 d1 d2 i j * a = 0)).resolve_left hq,
    (mul_eq_zero.mp (by unfold det2; linear_combination d1 i * hj - d1 j * hi : det2 d1 d2 i j * b = 0)).resolve_left hq⟩

theorem compatible5_of_minor_det {d1 d2 : Vec5} {i j k0 k1 k2 : Fin 5}
    (hij : i ≠ j) (hk0 : k0 ≠ i ∧ k0 ≠ j) (hk1 : k1 ≠ i ∧ k1 ≠ j) (hk2 : k2 ≠ i ∧ k2 ≠ j)
    (hq : det2 d1 d2 i j ≠ 0)
    (hdet : det3
      (form3 (minorCol d1 d2 i j k0) (minorCol d1 d2 i j k1))
      (form3 (minorCol d1 d2 i j k0) (minorCol d1 d2 i j k2))
      (form3 (minorCol d1 d2 i j k1) (minorCol d1 d2 i j k2)) ≠ 0) :
    Compatible5 d1 d2 :=
  compatible5_of_basis_det (linearIndependent_of_det2_ne_zero hq)
    ⟨dot_minorCol_left d1 d2 hij hk0.1 hk0.2, dot_minorCol_left d1 d2 hij hk1.1 hk1.2,
     dot_minorCol_left d1 d2 hij hk2.1 hk2.2⟩
    ⟨dot_minorCol_right d1 d2 hij hk0.1 hk0.2, dot_minorCol_right d1 d2 hij hk1.1 hk1.2,
     dot_minorCol_right d1 d2 hij hk2.1 hk2.2⟩ hdet

-- Section 5: Unified n-slot alternating pencil and exact radical equivalences

section ActionMiss
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem radical_neg (B : Orthog.Pencil V W) (ξ : Module.Dual K W) :
    Orthog.radical B (-ξ) = Orthog.radical B ξ := by
  ext w; simp only [Orthog.mem_radical, LinearMap.neg_apply, neg_eq_zero]

noncomputable def actionMiss (B : Orthog.Pencil V W) (h : V →ₗ[K] W) (ξ : Module.Dual K W) : ℕ :=
  letI := Classical.propDecidable
  if ∀ w ∈ Orthog.radical B ξ, ξ (h w) = 0 then 0 else Nat.card (Orthog.radical B ξ)

theorem actionMiss_neg (B : Orthog.Pencil V W) (h : V →ₗ[K] W) (ξ : Module.Dual K W) :
    actionMiss B h (-ξ) = actionMiss B h ξ := by
  unfold actionMiss
  have hiff : (∀ w ∈ Orthog.radical B (-ξ), (-ξ) (h w) = 0) ↔ (∀ w ∈ Orthog.radical B ξ, ξ (h w) = 0) := by
    simp only [radical_neg, LinearMap.neg_apply, neg_eq_zero]
  by_cases hc : ∀ w ∈ Orthog.radical B ξ, ξ (h w) = 0
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h' => hc (hiff.mp h')), ite_eq_right hc, radical_neg]

theorem mass_one_add_sum_actionMiss [Finite W] {I : Type*} [Fintype I]
    (e : I ≃ Module.Dual K W) (B : Orthog.Pencil V W) (h : V →ₗ[K] W) :
    Orthog.mass B h 1 + (∑ i, actionMiss B h (e i)) = Orthog.mass B h 0 := by
  rw [Orthog.mass_one e, Orthog.mass_zero e, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold actionMiss
  by_cases hc : ∀ w ∈ Orthog.radical B (e i), (e i) (h w) = 0
  · rw [ite_eq_left hc, ite_eq_left hc, add_zero]
  · rw [ite_eq_right hc, ite_eq_right hc, zero_add]

theorem actionMiss_eq_of_coord (B : Orthog.Pencil V W) (h : V →ₗ[K] W)
    (ξ : Module.Dual K W) (c : K) (f : V → K)
    (hact : ∀ w ∈ Orthog.radical B ξ, ξ (h w) = c * f w)
    (P : Prop) [Decidable P] (hP : (∃ w ∈ Orthog.radical B ξ, f w ≠ 0) ↔ P) :
    actionMiss B h ξ = if c ≠ 0 ∧ P then Nat.card (Orthog.radical B ξ) else 0 := by
  unfold actionMiss
  by_cases hc : c = 0
  · rw [ite_eq_left (fun w hw => by rw [hact w hw, hc, zero_mul]), ite_eq_right (fun hh => hh.1 hc)]
  · by_cases hp : P
    · rw [ite_eq_right (fun hall => by
          obtain ⟨w, hw, hf⟩ := hP.mpr hp; have h0 := hall w hw; rw [hact w hw] at h0
          exact hf ((mul_eq_zero.mp h0).resolve_left hc)),
        ite_eq_left ⟨hc, hp⟩]
    · rw [ite_eq_left (fun w hw => by
          rw [hact w hw]; have hf0 : f w = 0 := by by_contra hne; exact hp (hP.mp ⟨w, hw, hne⟩)
          rw [hf0, mul_zero]),
        ite_eq_right (fun hh => hp hh.2)]
end ActionMiss

abbrev SpaceV (n : ℕ) := (Fin n → K) × (Fin n → K) × K × Vec5
abbrev SpaceW (n : ℕ) := (Fin n → K) × Vec3

def dotW {n : ℕ} (ξ w : SpaceW n) : K := (ξ.1 ⬝ᵥ w.1) + (ξ.2 ⬝ᵥ w.2)

def dualEquivW (n : ℕ) : SpaceW n ≃ Module.Dual K (SpaceW n) where
  toFun ξ :=
    { toFun := fun w => dotW ξ w
      map_add' := fun u v => by simp only [dotW, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
      map_smul' := fun c u => by
        simp only [dotW, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
  invFun φ := (fun i => φ (Pi.single i 1, 0), fun j => φ (0, Pi.single j 1))
  left_inv ξ := by
    apply Prod.ext <;> ext k
    · change dotW ξ (Pi.single k 1, 0) = ξ.1 k; simp [dotW, dotProduct_single]
    · change dotW ξ (0, Pi.single k 1) = ξ.2 k; simp [dotW, dotProduct_single]
  right_inv φ := by
    apply LinearMap.ext; rintro ⟨u, v⟩
    have huv : (u, v) = (∑ i : Fin n, u i • (Pi.single i (1 : K), (0 : Vec3))) +
        (∑ j : Fin 3, v j • ((0 : Fin n → K), Pi.single j (1 : K))) := by
      apply Prod.ext
      · ext i; simp [Prod.fst_sum, Pi.single_apply]
      · ext j; simp [Prod.snd_sum, Pi.single_apply]
    conv_rhs => rw [huv]
    rw [map_add, map_sum, map_sum]
    change (∑ i : Fin n, φ (Pi.single i 1, 0) * u i) + (∑ j : Fin 3, φ (0, Pi.single j 1) * v j) = _
    congr 1 <;> exact sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem dualEquivW_neg (n : ℕ) (ξ : SpaceW n) : dualEquivW n (-ξ) = -dualEquivW n ξ := by
  apply LinearMap.ext; intro w; change dotW (-ξ) w = -dotW ξ w
  simp only [dotW, Prod.fst_neg, Prod.snd_neg, neg_dotProduct]; ring

def prevCoord {n : ℕ} (x : Fin n → K) (i : Fin n) : K :=
  if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0

private theorem sum_shift_prev {n : ℕ} (x f : Fin n → K) :
    (∑ i : Fin n, x i * (if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0)) =
      ∑ i : Fin n, prevCoord x i * f i := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ,
      dite_eq_right (by simp : ¬((Fin.last m).val + 1 < m + 1)), mul_zero, add_zero,
      show prevCoord x 0 = 0 by simp [prevCoord], zero_mul, zero_add]
    refine sum_congr rfl fun i _ => ?_
    rw [dite_eq_left (by simp [i.isLt] : i.castSucc.val + 1 < m + 1)]
    have hprev : prevCoord x i.succ = x i.castSucc := by
      unfold prevCoord; have hs : 0 < i.succ.val := Nat.succ_pos i.val; rw [dite_eq_left hs]; rfl
    rw [hprev]; rfl

private def pencilNVal (n : ℕ) (lam : Vec3 →ₗ[K] Vec5) (c d : Fin n → Vec5)
    (v v' : SpaceV n) : SpaceW n :=
  (fun i =>
    (v.1 i * v'.2.1 i - v.2.1 i * v'.1 i) +
    (v.2.2.1 * (c i ⬝ᵥ v'.2.2.2) - (c i ⬝ᵥ v.2.2.2) * v'.2.2.1) +
    if h : i.val + 1 < n then
      let i1 : Fin n := ⟨i.val + 1, h⟩
      (v.2.2.1 * v'.2.1 i1 - v.2.1 i1 * v'.2.2.1) +
      (v.1 i1 * (d i1 ⬝ᵥ v'.2.2.2) - (d i1 ⬝ᵥ v.2.2.2) * v'.1 i1)
    else 0,
   fun j =>
    (v.2.2.1 * (lam (Pi.single j 1) ⬝ᵥ v'.2.2.2) -
     (lam (Pi.single j 1) ⬝ᵥ v.2.2.2) * v'.2.2.1) + form3 v.2.2.2 v'.2.2.2 j)

private theorem form3_add_left (a1 a2 b : Vec5) : form3 (a1 + a2) b = form3 a1 b + form3 a2 b := by
  ext j; fin_cases j <;> simp [form3] <;> ring
private theorem form3_add_right (a b1 b2 : Vec5) : form3 a (b1 + b2) = form3 a b1 + form3 a b2 := by
  ext j; fin_cases j <;> simp [form3] <;> ring
private theorem form3_smul_left (s : K) (a b : Vec5) : form3 (s • a) b = s • form3 a b := by
  ext j; fin_cases j <;> simp [form3] <;> ring
private theorem form3_smul_right (s : K) (a b : Vec5) : form3 a (s • b) = s • form3 a b := by
  ext j; fin_cases j <;> simp [form3] <;> ring

def pencilN (n : ℕ) (lam : Vec3 →ₗ[K] Vec5) (c d : Fin n → Vec5) :
    Orthog.Pencil (SpaceV n) (SpaceW n) where
  toFun v :=
    { toFun := fun v' => pencilNVal n lam c d v v'
      map_add' := fun u w => by
        apply Prod.ext <;> ext k <;> simp only [pencilNVal, Prod.fst_add, Prod.snd_add,
          Pi.add_apply, dotProduct_add, form3_add_right]
        · split_ifs <;> ring
        · ring
      map_smul' := fun s u => by
        apply Prod.ext <;> ext k <;> simp only [pencilNVal, Prod.smul_fst, Prod.smul_snd,
          Pi.smul_apply, dotProduct_smul, form3_smul_right, smul_eq_mul, RingHom.id_apply]
        · split_ifs <;> ring
        · ring }
  map_add' u w := by
    apply LinearMap.ext; intro v'
    apply Prod.ext <;> ext k <;> simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      pencilNVal, Prod.fst_add, Prod.snd_add, Pi.add_apply, dotProduct_add, form3_add_left]
    · split_ifs <;> ring
    · ring
  map_smul' s u := by
    apply LinearMap.ext; intro v'
    apply Prod.ext <;> ext k <;> simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      pencilNVal, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, dotProduct_smul, form3_smul_left,
      smul_eq_mul, RingHom.id_apply]
    · split_ifs <;> ring
    · ring

theorem pencilN_alt (n : ℕ) (lam : Vec3 →ₗ[K] Vec5) (c d : Fin n → Vec5) (v : SpaceV n) :
    pencilN n lam c d v v = 0 := by
  apply Prod.ext <;> ext k <;> simp only [pencilN, LinearMap.coe_mk, AddHom.coe_mk, pencilNVal,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  · split_ifs <;> ring
  · rw [form3_self]; simp; ring

theorem pencilN_ne_zero {n : ℕ} (hn : 0 < n) (lam : Vec3 →ₗ[K] Vec5) (c d : Fin n → Vec5) :
    pencilN n lam c d ≠ 0 := by
  intro hz
  let i0 : Fin n := ⟨0, hn⟩
  have h0 := congrArg (fun f => (f (Pi.single i0 1, 0, 0, 0) (0, Pi.single i0 1, 0, 0)).1 i0) hz
  simp only [pencilN, pencilNVal, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
    Prod.fst_zero, Pi.zero_apply, Pi.single_eq_same, mul_one, mul_zero, zero_mul,
    sub_zero, dotProduct_zero, add_zero, zero_add] at h0
  split_ifs at h0 <;> simp only [add_zero] at h0 <;> exact one_ne_zero h0

theorem lam_apply_eq_sum (lam : Vec3 →ₗ[K] Vec5) (y : Vec3) :
    lam y = ∑ j : Fin 3, y j • lam (Pi.single j 1) := by
  have hy : y = ∑ j : Fin 3, y j • Pi.single j (1 : K) := by ext k; simp [Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]; exact sum_congr rfl fun j _ => map_smul lam (y j) _

def isDrop {n : ℕ} (x : Fin n → K) (i : Fin n) : Prop := prevCoord x i ≠ 0 ∧ x i = 0
instance {n : ℕ} (x : Fin n → K) (i : Fin n) : Decidable (isDrop x i) := by unfold isDrop; infer_instance
def drops {n : ℕ} (x : Fin n → K) : Finset (Fin n) := univ.filter (isDrop x)
def zeroCount {n : ℕ} (x : Fin n → K) : ℕ := (univ.filter (fun i => x i = 0)).card

def noDropRow {n : ℕ} (lam : Vec3 →ₗ[K] Vec5) (c d : Fin n → Vec5)
    (x : Fin n → K) (y : Vec3) (j : Fin n) : Vec5 :=
  lam y + x j • c j + ∑ i : Fin n, if j < i then x i • (c i - d i) else 0

def borderSKer {n : ℕ} (y : Vec3) (d : Fin n → Vec5) (S : Finset (Fin n)) : Type :=
  {p : Vec5 × (S → K) // (∀ i : S, d i.val ⬝ᵥ p.1 = 0) ∧ E5 y *ᵥ p.1 - ∑ i : S, p.2 i • d i.val = 0}

section PencilRad
variable {n : ℕ} (lam : Vec3 →ₗ[K] Vec5) (c d : Fin n → Vec5)

theorem dualEquivW_pencilN (x : Fin n → K) (y : Vec3) (v v' : SpaceV n) :
    dualEquivW n (x, y) (pencilN n lam c d v v') =
      (∑ i : Fin n, v.1 i * (x i * v'.2.1 i + prevCoord x i * (d i ⬝ᵥ v'.2.2.2))) +
      (∑ i : Fin n, v.2.1 i * (-(x i * v'.1 i + prevCoord x i * v'.2.2.1))) +
      v.2.2.1 * ((∑ i : Fin n, prevCoord x i * v'.2.1 i) +
        (lam y + ∑ i : Fin n, x i • c i) ⬝ᵥ v'.2.2.2) +
      v.2.2.2 ⬝ᵥ (E5 y *ᵥ v'.2.2.2 - v'.2.2.1 • (lam y + ∑ i : Fin n, x i • c i) -
        ∑ i : Fin n, (prevCoord x i * v'.1 i) • d i) := by
  change (x ⬝ᵥ (pencilNVal n lam c d v v').1) + (y ⬝ᵥ (pencilNVal n lam c d v v').2) = _
  have h1 : x ⬝ᵥ (pencilNVal n lam c d v v').1 =
      (∑ i : Fin n, x i * (v.1 i * v'.2.1 i - v.2.1 i * v'.1 i)) +
      (∑ i : Fin n, x i * (v.2.2.1 * (c i ⬝ᵥ v'.2.2.2) - (c i ⬝ᵥ v.2.2.2) * v'.2.2.1)) +
      (∑ i : Fin n, prevCoord x i * ((v.2.2.1 * v'.2.1 i - v.2.1 i * v'.2.2.1) +
        (v.1 i * (d i ⬝ᵥ v'.2.2.2) - (d i ⬝ᵥ v.2.2.2) * v'.1 i))) := by
    change (∑ i : Fin n, x i * ((v.1 i * v'.2.1 i - v.2.1 i * v'.1 i) +
      (v.2.2.1 * (c i ⬝ᵥ v'.2.2.2) - (c i ⬝ᵥ v.2.2.2) * v'.2.2.1) +
      if h : i.val + 1 < n then (v.2.2.1 * v'.2.1 ⟨i.val + 1, h⟩ - v.2.1 ⟨i.val + 1, h⟩ * v'.2.2.1) +
        (v.1 ⟨i.val + 1, h⟩ * (d ⟨i.val + 1, h⟩ ⬝ᵥ v'.2.2.2) -
          (d ⟨i.val + 1, h⟩ ⬝ᵥ v.2.2.2) * v'.1 ⟨i.val + 1, h⟩) else 0)) = _
    simp only [mul_add, sum_add_distrib]; congr 1
    rw [← sum_add_distrib]; simp_rw [← mul_add]
    exact sum_shift_prev x (fun i => (v.2.2.1 * v'.2.1 i - v.2.1 i * v'.2.2.1) +
      (v.1 i * (d i ⬝ᵥ v'.2.2.2) - (d i ⬝ᵥ v.2.2.2) * v'.1 i))
  have h2 : y ⬝ᵥ (pencilNVal n lam c d v v').2 =
      v.2.2.1 * (lam y ⬝ᵥ v'.2.2.2) - v'.2.2.1 * (lam y ⬝ᵥ v.2.2.2) +
      v.2.2.2 ⬝ᵥ (E5 y *ᵥ v'.2.2.2) := by
    rw [dot_E5_eq_dot_form3, lam_apply_eq_sum lam y, sum_dotProduct, sum_dotProduct]
    change (∑ j : Fin 3, y j * ((v.2.2.1 * (lam (Pi.single j 1) ⬝ᵥ v'.2.2.2) -
      (lam (Pi.single j 1) ⬝ᵥ v.2.2.2) * v'.2.2.1) + form3 v.2.2.2 v'.2.2.2 j)) = _
    simp only [mul_add, sum_add_distrib, smul_dotProduct, smul_eq_mul, mul_sum]
    rw [← sum_sub_distrib]; congr 1; exact sum_congr rfl fun j _ => by ring
  rw [h1, h2, add_dotProduct, sum_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul,
    dotProduct_add, dotProduct_sum, dotProduct_sum]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_add, mul_sub, mul_sum, sum_add_distrib, sum_sub_distrib]
  have hcc : ∀ i, v.2.2.2 ⬝ᵥ c i = c i ⬝ᵥ v.2.2.2 := fun i => dotProduct_comm _ _
  have hcd : ∀ i, v.2.2.2 ⬝ᵥ d i = d i ⬝ᵥ v.2.2.2 := fun i => dotProduct_comm _ _
  have hcl : v.2.2.2 ⬝ᵥ lam y = lam y ⬝ᵥ v.2.2.2 := dotProduct_comm _ _
  simp_rw [hcc, hcd, hcl]
  have hsum_eq :
      (∑ i : Fin n, (x i * (v.1 i * v'.2.1 i) - x i * (v.2.1 i * v'.1 i) +
        (x i * (v.2.2.1 * (c i ⬝ᵥ v'.2.2.2)) - x i * ((c i ⬝ᵥ v.2.2.2) * v'.2.2.1)) +
        (prevCoord x i * (v.2.2.1 * v'.2.1 i) - prevCoord x i * (v.2.1 i * v'.2.2.1) +
        (prevCoord x i * (v.1 i * (d i ⬝ᵥ v'.2.2.2)) - prevCoord x i * ((d i ⬝ᵥ v.2.2.2) * v'.1 i))))) =
      (∑ i : Fin n, (v.1 i * (x i * v'.2.1 i) + v.1 i * (prevCoord x i * (d i ⬝ᵥ v'.2.2.2)) +
        (v.2.1 i * -(x i * v'.1 i) + v.2.1 i * -(prevCoord x i * v'.2.2.1)) +
        v.2.2.1 * (prevCoord x i * v'.2.1 i) + v.2.2.1 * (x i * (c i ⬝ᵥ v'.2.2.2)) -
        v'.2.2.1 * (x i * (c i ⬝ᵥ v.2.2.2)) - prevCoord x i * v'.1 i * (d i ⬝ᵥ v.2.2.2))) :=
    sum_congr rfl fun i _ => by ring
  simp only [sum_add_distrib, sum_sub_distrib] at hsum_eq
  simp only [neg_add, mul_add, sum_add_distrib]; linear_combination hsum_eq

theorem mem_radical_pencilN_iff (x : Fin n → K) (y : Vec3) (v' : SpaceV n) :
    v' ∈ Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y)) ↔
      (∀ i : Fin n, x i * v'.2.1 i + prevCoord x i * (d i ⬝ᵥ v'.2.2.2) = 0) ∧
      (∀ i : Fin n, x i * v'.1 i + prevCoord x i * v'.2.2.1 = 0) ∧
      ((∑ i : Fin n, prevCoord x i * v'.2.1 i) +
        (lam y + ∑ i : Fin n, x i • c i) ⬝ᵥ v'.2.2.2 = 0) ∧
      (E5 y *ᵥ v'.2.2.2 - v'.2.2.1 • (lam y + ∑ i : Fin n, x i • c i) -
        ∑ i : Fin n, (prevCoord x i * v'.1 i) • d i = 0) := by
  constructor
  · intro hv'
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have h := hv' (Pi.single i 1, 0, 0, 0); rw [dualEquivW_pencilN] at h; simpa [Pi.single_apply] using h
    · have h := hv' (0, Pi.single i 1, 0, 0); rw [dualEquivW_pencilN] at h
      exact neg_eq_zero.mp (by simpa [Pi.single_apply] using h : -(x i * v'.1 i + prevCoord x i * v'.2.2.1) = 0)
    · have h := hv' (0, 0, 1, 0); rw [dualEquivW_pencilN] at h; simpa using h
    · ext k; have h := hv' (0, 0, 0, Pi.single k 1); rw [dualEquivW_pencilN] at h; simpa [single_dotProduct] using h
  · rintro ⟨h1, h2, h3, h4⟩ v
    rw [dualEquivW_pencilN]
    simp only [h1, h2, h3, h4, neg_zero, mul_zero, sum_const_zero, dotProduct_zero, add_zero]

def radicalZeroEquiv (y : Vec3) :
    Orthog.radical (pencilN n lam c d) (dualEquivW n (0, y)) ≃
      (Fin n → K) × (Fin n → K) × border1Ker y (lam y) where
  toFun p :=
    have hp := (mem_radical_pencilN_iff lam c d 0 y p.val).mp p.property
    have hprev : ∀ i : Fin n, prevCoord (0 : Fin n → K) i = 0 := fun i => by unfold prevCoord; split_ifs <;> rfl
    (p.val.1, p.val.2.1, ⟨(p.val.2.2.2, p.val.2.2.1), ⟨by simpa [hprev] using hp.2.2.1, by simpa [hprev] using hp.2.2.2⟩⟩)
  invFun q :=
    have hprev : ∀ i : Fin n, prevCoord (0 : Fin n → K) i = 0 := fun i => by unfold prevCoord; split_ifs <;> rfl
    ⟨(q.1, q.2.1, q.2.2.val.2, q.2.2.val.1),
      (mem_radical_pencilN_iff lam c d 0 y _).mpr
        ⟨fun _ => by simp [hprev], fun _ => by simp [hprev],
         by simpa [hprev] using q.2.2.property.1, by simpa [hprev] using q.2.2.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_radical_zero (y : Vec3) :
    Nat.card (Orthog.radical (pencilN n lam c d) (dualEquivW n (0, y))) =
      9 ^ n * Nat.card (border1Ker y (lam y)) := by
  rw [Nat.card_congr (radicalZeroEquiv lam c d y), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [ZMod.card, prod_const, card_univ, Fintype.card_fin]; rw [← mul_assoc, ← mul_pow]; rfl

theorem radical_zero_exists_Z_ne_zero_iff (y : Vec3) :
    (∃ v ∈ Orthog.radical (pencilN n lam c d) (dualEquivW n (0, y)), v.2.2.1 ≠ 0) ↔
      (y ≠ 0 ∧ lam y ⬝ᵥ g5 y = 0) ∨ (y = 0 ∧ lam y = 0) := by
  rw [← border1Ker_exists_snd_ne_zero_iff]
  constructor
  · rintro ⟨v, hv, hz⟩; exact ⟨((radicalZeroEquiv lam c d y) ⟨v, hv⟩).2.2.val, ((radicalZeroEquiv lam c d y) ⟨v, hv⟩).2.2.property, hz⟩
  · rintro ⟨p, hp, hz⟩; exact ⟨((radicalZeroEquiv lam c d y).symm (0, 0, ⟨p, hp⟩)).val, ((radicalZeroEquiv lam c d y).symm _).property, hz⟩

theorem prevCoord_noDrop_le {x : Fin n → K} {j : Fin n}
    (hlo : ∀ i : Fin n, i < j → x i = 0) {i : Fin n} (hij : i ≤ j) : prevCoord x i = 0 := by
  unfold prevCoord; split_ifs with h0
  · exact hlo ⟨i.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  · rfl

private theorem prevCoord_noDrop_gt {x : Fin n → K} {j : Fin n}
    (hhi : ∀ i : Fin n, j ≤ i → x i ≠ 0) {i : Fin n} (hij : j < i) : prevCoord x i ≠ 0 := by
  unfold prevCoord; rw [dite_eq_left (by omega : 0 < i.val)]
  exact hhi ⟨i.val - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))

private theorem noDropRow_eq {x : Fin n → K} {j : Fin n}
    (hlo : ∀ i : Fin n, i < j → x i = 0) (y : Vec3) :
    noDropRow lam c d x y j = (lam y + ∑ i : Fin n, x i • c i) - ∑ i : Fin n, if j < i then x i • d i else 0 := by
  unfold noDropRow
  have hxc : (∑ i : Fin n, x i • c i) = x j • c j + ∑ i : Fin n, if j < i then x i • c i else 0 := by
    rw [← add_sum_erase _ _ (mem_univ j)]; congr 1
    rw [← add_sum_erase _ _ (mem_univ j)]; simp only [lt_irrefl, ↓reduceIte, zero_add]
    refine sum_congr rfl fun i hi => ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with hlt | hgt
    · rw [ite_eq_right (not_lt_of_gt hlt), hlo i hlt, zero_smul]
    · rw [ite_eq_left hgt]
  have hsub : (∑ i : Fin n, if j < i then x i • (c i - d i) else 0) =
      (∑ i : Fin n, if j < i then x i • c i else 0) - (∑ i : Fin n, if j < i then x i • d i else 0) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
    by_cases h : j < i
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, smul_sub]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_zero]
  rw [hxc, hsub]; abel

noncomputable def radicalNoDropEquiv {x : Fin n → K} {j : Fin n}
    (hlo : ∀ i : Fin n, i < j → x i = 0) (hhi : ∀ i : Fin n, j ≤ i → x i ≠ 0) (y : Vec3) :
    Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y)) ≃
      ({i : Fin n // i < j} → K) × ({i : Fin n // i < j} → K) ×
        border1Ker y (noDropRow lam c d x y j) := by
  have hrow := noDropRow_eq lam c d hlo y
  have hsumB (B : Fin n → K) (R : Vec5) (hB : ∀ i, j < i → B i = -(x i * (prevCoord x i * (d i ⬝ᵥ R)))) :
      (∑ i : Fin n, prevCoord x i * B i) = -((∑ i : Fin n, if j < i then x i • d i else 0) ⬝ᵥ R) := by
    rw [sum_dotProduct, ← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_
    by_cases hgt : j < i
    · rw [ite_eq_left hgt, hB i hgt, smul_dotProduct, smul_eq_mul]
      calc prevCoord x i * -(x i * (prevCoord x i * (d i ⬝ᵥ R)))
          = -(prevCoord x i * prevCoord x i) * (x i * (d i ⬝ᵥ R)) := by ring
        _ = -(x i * (d i ⬝ᵥ R)) := by rw [zmod3_sq_eq_one (prevCoord_noDrop_gt hhi hgt)]; ring
    · rw [ite_eq_right hgt, prevCoord_noDrop_le hlo (not_lt.mp hgt), zero_mul, zero_dotProduct, neg_zero]
  have hsumA (A : Fin n → K) (Z : K) (hA : ∀ i, j < i → A i = -(x i * (prevCoord x i * Z))) :
      (∑ i : Fin n, (prevCoord x i * A i) • d i) = -(Z • ∑ i : Fin n, if j < i then x i • d i else 0) := by
    rw [smul_sum, ← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_
    by_cases hgt : j < i
    · rw [ite_eq_left hgt, hA i hgt, smul_smul]
      have hc : prevCoord x i * -(x i * (prevCoord x i * Z)) = -(Z * x i) := by
        calc prevCoord x i * -(x i * (prevCoord x i * Z))
            = -(prevCoord x i * prevCoord x i) * (Z * x i) := by ring
          _ = -(Z * x i) := by rw [zmod3_sq_eq_one (prevCoord_noDrop_gt hhi hgt)]; ring
      rw [hc, neg_smul]
    · rw [ite_eq_right hgt, prevCoord_noDrop_le hlo (not_lt.mp hgt), zero_mul, zero_smul, smul_zero, neg_zero]
  let f : Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y)) →
      ({i : Fin n // i < j} → K) × ({i : Fin n // i < j} → K) × border1Ker y (noDropRow lam c d x y j) := fun p =>
    have hp := (mem_radical_pencilN_iff lam c d x y p.val).mp p.property
    (fun i => p.val.1 i.val, fun i => p.val.2.1 i.val, ⟨(p.val.2.2.2, p.val.2.2.1), ⟨by
      rw [hrow, sub_dotProduct]
      have h3 := hp.2.2.1; rw [hsumB _ _ fun i hi => (solve_zmod3_mul (hhi i (le_of_lt hi))).mp (hp.1 i)] at h3
      linear_combination h3,
    by
      rw [hrow, smul_sub]
      have h4 := hp.2.2.2; rw [hsumA _ _ fun i hi => (solve_zmod3_mul (hhi i (le_of_lt hi))).mp (hp.2.1 i)] at h4
      calc E5 y *ᵥ p.val.2.2.2 - (p.val.2.2.1 • (lam y + ∑ i, x i • c i) -
            p.val.2.2.1 • ∑ i, if j < i then x i • d i else 0)
          = E5 y *ᵥ p.val.2.2.2 - p.val.2.2.1 • (lam y + ∑ i, x i • c i) -
              -(p.val.2.2.1 • ∑ i, if j < i then x i • d i else 0) := by abel
        _ = 0 := h4⟩⟩)
  exact Equiv.ofBijective f
    ⟨fun p1 p2 heq => by
      have hp1 := (mem_radical_pencilN_iff lam c d x y p1.val).mp p1.property
      have hp2 := (mem_radical_pencilN_iff lam c d x y p2.val).mp p2.property
      have hZ : p1.val.2.2.1 = p2.val.2.2.1 := congrArg (fun t => t.2.2.val.2) heq
      have hR : p1.val.2.2.2 = p2.val.2.2.2 := congrArg (fun t => t.2.2.val.1) heq
      apply Subtype.ext; refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext hZ hR))
      · by_cases hlt : i < j
        · exact congrFun (congrArg Prod.fst heq) ⟨i, hlt⟩
        · rw [(solve_zmod3_mul (hhi i (not_lt.mp hlt))).mp (hp1.2.1 i),
            (solve_zmod3_mul (hhi i (not_lt.mp hlt))).mp (hp2.2.1 i), hZ]
      · by_cases hlt : i < j
        · exact congrFun (congrArg (fun t => t.2.1) heq) ⟨i, hlt⟩
        · rw [(solve_zmod3_mul (hhi i (not_lt.mp hlt))).mp (hp1.1 i),
            (solve_zmod3_mul (hhi i (not_lt.mp hlt))).mp (hp2.1 i), hR],
     fun ⟨q1, q2, ⟨⟨R, Z⟩, hq⟩⟩ => by
      let A' : Fin n → K := fun i => if h : i < j then q1 ⟨i, h⟩ else -(x i * (prevCoord x i * Z))
      let B' : Fin n → K := fun i => if h : i < j then q2 ⟨i, h⟩ else -(x i * (prevCoord x i * (d i ⬝ᵥ R)))
      have hq1 : noDropRow lam c d x y j ⬝ᵥ R = 0 := hq.1
      have hq2 : E5 y *ᵥ R - Z • noDropRow lam c d x y j = 0 := hq.2
      rw [hrow, sub_dotProduct] at hq1; rw [hrow, smul_sub] at hq2
      have hmem : (A', B', Z, R) ∈ Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y)) :=
        (mem_radical_pencilN_iff lam c d x y _).mpr ⟨fun i => by
          by_cases hlt : i < j
          · simp [hlo i hlt, prevCoord_noDrop_le hlo (le_of_lt hlt)]
          · exact (solve_zmod3_mul (hhi i (not_lt.mp hlt))).mpr (dite_eq_right hlt),
        fun i => by
          by_cases hlt : i < j
          · simp [hlo i hlt, prevCoord_noDrop_le hlo (le_of_lt hlt)]
          · exact (solve_zmod3_mul (hhi i (not_lt.mp hlt))).mpr (dite_eq_right hlt),
        by dsimp only; rw [hsumB B' R fun i hi => dite_eq_right (not_lt_of_gt hi)]; linear_combination hq1,
        by dsimp only; rw [hsumA A' Z fun i hi => dite_eq_right (not_lt_of_gt hi)]
           calc E5 y *ᵥ R - Z • (lam y + ∑ i, x i • c i) - -(Z • ∑ i, if j < i then x i • d i else 0)
               = E5 y *ᵥ R - (Z • (lam y + ∑ i, x i • c i) - Z • ∑ i, if j < i then x i • d i else 0) := by abel
             _ = 0 := hq2⟩
      exact ⟨⟨(A', B', Z, R), hmem⟩, Prod.ext (funext fun ⟨i, hi⟩ => dite_eq_left hi)
        (Prod.ext (funext fun ⟨i, hi⟩ => dite_eq_left hi) rfl)⟩⟩

theorem card_radical_noDrop {x : Fin n → K} {j : Fin n}
    (hlo : ∀ i : Fin n, i < j → x i = 0) (hhi : ∀ i : Fin n, j ≤ i → x i ≠ 0) (y : Vec3) :
    Nat.card (Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y))) =
      9 ^ j.val * Nat.card (border1Ker y (noDropRow lam c d x y j)) := by
  rw [Nat.card_congr (radicalNoDropEquiv lam c d hlo hhi y), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_pi]
  have hcard : Fintype.card {i : Fin n // i < j} = j.val := by
    let e : {i : Fin n // i < j} ≃ Fin j.val :=
      { toFun := fun i => ⟨i.val.val, i.property⟩, invFun := fun k => ⟨⟨k.val, lt_trans k.isLt j.isLt⟩, k.isLt⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  simp only [ZMod.card, prod_const, card_univ, hcard]; rw [← mul_assoc, ← mul_pow]; rfl

theorem radical_noDrop_exists_Z_ne_zero_iff {x : Fin n → K} {j : Fin n}
    (hlo : ∀ i : Fin n, i < j → x i = 0) (hhi : ∀ i : Fin n, j ≤ i → x i ≠ 0) (y : Vec3) :
    (∃ v ∈ Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y)), v.2.2.1 ≠ 0) ↔
      (y ≠ 0 ∧ noDropRow lam c d x y j ⬝ᵥ g5 y = 0) ∨ (y = 0 ∧ noDropRow lam c d x y j = 0) := by
  rw [← border1Ker_exists_snd_ne_zero_iff]
  let e := radicalNoDropEquiv lam c d hlo hhi y
  constructor
  · rintro ⟨v, hv, hz⟩; exact ⟨(e ⟨v, hv⟩).2.2.val, (e ⟨v, hv⟩).2.2.property, hz⟩
  · rintro ⟨p, hp, hz⟩
    refine ⟨(e.symm (0, 0, ⟨p, hp⟩)).val, (e.symm _).property, ?_⟩
    have h := congrArg (fun q => q.2.2.val.2) (e.apply_symm_apply (0, 0, ⟨p, hp⟩))
    change (e.symm (0, 0, ⟨p, hp⟩)).val.2.2.1 = p.2 at h; rw [h]; exact hz

theorem radical_drop_Z_eq_zero {x : Fin n → K} {i0 : Fin n} (hd : isDrop x i0) (y : Vec3)
    {v' : SpaceV n} (hv' : v' ∈ Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y))) :
    v'.2.2.1 = 0 := by
  have h2 := ((mem_radical_pencilN_iff lam c d x y v').mp hv').2.1 i0
  rw [hd.2, zero_mul, zero_add] at h2; exact (mul_eq_zero.mp h2).resolve_left hd.1

def borderSKerSingleEquiv (y : Vec3) (i0 : Fin n) : borderSKer y d {i0} ≃ border1Ker y (d i0) :=
  let h0 : i0 ∈ ({i0} : Finset (Fin n)) := mem_singleton_self i0
  have hsum (α : ({i0} : Finset (Fin n)) → K) : (∑ i : ({i0} : Finset (Fin n)), α i • d i.val) = α ⟨i0, h0⟩ • d i0 :=
    sum_eq_single ⟨i0, h0⟩ (fun j _ hj => absurd (Subtype.ext (mem_singleton.mp j.property)) hj) (fun h => absurd (mem_univ _) h)
  { toFun := fun p => ⟨(p.val.1, p.val.2 ⟨i0, h0⟩), ⟨p.property.1 ⟨i0, h0⟩, by rw [← hsum]; exact p.property.2⟩⟩
    invFun := fun q => ⟨(q.val.1, fun _ => q.val.2), ⟨fun i => by rw [mem_singleton.mp i.property]; exact q.property.1,
      by rw [hsum]; exact q.property.2⟩⟩
    left_inv := fun p => Subtype.ext (Prod.ext rfl (funext fun i => by
      have hi : i = ⟨i0, h0⟩ := Subtype.ext (mem_singleton.mp i.property); rw [hi]))
    right_inv := fun _ => rfl }

def borderSKerPairEquiv (y : Vec3) {i1 i2 : Fin n} (hne : i1 ≠ i2) :
    borderSKer y d {i1, i2} ≃ border2Ker y (d i1) (d i2) :=
  let h1 : i1 ∈ ({i1, i2} : Finset (Fin n)) := mem_insert_self i1 {i2}
  let h2 : i2 ∈ ({i1, i2} : Finset (Fin n)) := mem_insert_of_mem (mem_singleton_self i2)
  have hsum (α : ({i1, i2} : Finset (Fin n)) → K) :
      (∑ i : ({i1, i2} : Finset (Fin n)), α i • d i.val) = α ⟨i1, h1⟩ • d i1 + α ⟨i2, h2⟩ • d i2 := by
    have huniv : (univ : Finset ({i1, i2} : Finset (Fin n))) = {⟨i1, h1⟩, ⟨i2, h2⟩} := by
      ext j; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      rcases mem_insert.mp j.property with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext (mem_singleton.mp h))
    rw [huniv, sum_pair (fun h => hne (congrArg Subtype.val h))]
  { toFun := fun p => ⟨(p.val.1, p.val.2 ⟨i1, h1⟩, p.val.2 ⟨i2, h2⟩),
      ⟨p.property.1 ⟨i1, h1⟩, p.property.1 ⟨i2, h2⟩, by
        have hp := p.property.2; rw [hsum] at hp
        calc E5 y *ᵥ p.val.1 - p.val.2 ⟨i1, h1⟩ • d i1 - p.val.2 ⟨i2, h2⟩ • d i2
            = E5 y *ᵥ p.val.1 - (p.val.2 ⟨i1, h1⟩ • d i1 + p.val.2 ⟨i2, h2⟩ • d i2) := by abel
          _ = 0 := hp⟩⟩
    invFun := fun q => ⟨(q.val.1, fun i => if i.val = i1 then q.val.2.1 else q.val.2.2),
      ⟨fun i => by
        rcases mem_insert.mp i.property with h | h
        · rw [h]; exact q.property.1
        · rw [mem_singleton.mp h]; exact q.property.2.1,
       by rw [hsum]; simp only [↓reduceIte, hne.symm]
          calc E5 y *ᵥ q.val.1 - (q.val.2.1 • d i1 + q.val.2.2 • d i2)
              = E5 y *ᵥ q.val.1 - q.val.2.1 • d i1 - q.val.2.2 • d i2 := by abel
            _ = 0 := q.property.2.2⟩⟩
    left_inv := fun p => Subtype.ext (Prod.ext rfl (funext fun i => by
      rcases mem_insert.mp i.property with h | h
      · have hi : i = ⟨i1, h1⟩ := Subtype.ext h; subst hi; simp
      · have hi : i = ⟨i2, h2⟩ := Subtype.ext (mem_singleton.mp h); subst hi; simp [hne.symm]))
    right_inv := fun q => Subtype.ext (Prod.ext rfl (Prod.ext (by simp) (by simp [hne.symm]))) }

noncomputable def radicalDropEquiv {x : Fin n → K} {i0 : Fin n} (hi0 : i0 ∈ drops x) (y : Vec3) :
    Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y)) ≃
      ({i : Fin n // x i = 0 ∧ i ∉ drops x} → K) ×
      ({i : Fin n // x i = 0 ∧ i ≠ i0} → K) ×
      borderSKer y d (drops x) := by
  have hdrop (i : Fin n) (hi : i ∈ drops x) : isDrop x i := (mem_filter.mp hi).2
  have hdi0 : isDrop x i0 := hdrop i0 hi0
  have hother (i : Fin n) (hx : x i = 0) (hnd : i ∉ drops x) : prevCoord x i = 0 := by
    by_contra hp; exact hnd (mem_filter.mpr ⟨mem_univ i, ⟨hp, hx⟩⟩)
  let f : Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y)) →
      ({i : Fin n // x i = 0 ∧ i ∉ drops x} → K) ×
      ({i : Fin n // x i = 0 ∧ i ≠ i0} → K) × borderSKer y d (drops x) := fun p =>
    have hp := (mem_radical_pencilN_iff lam c d x y p.val).mp p.property
    have hZ := radical_drop_Z_eq_zero lam c d hdi0 y p.property
    (fun i => p.val.1 i.val, fun i => p.val.2.1 i.val,
     ⟨(p.val.2.2.2, fun i => prevCoord x i.val * p.val.1 i.val), ⟨fun i => by
       have hi := hdrop i.val i.property
       have h1 := hp.1 i.val; rw [hi.2, zero_mul, zero_add] at h1
       exact (mul_eq_zero.mp h1).resolve_left hi.1,
     by
       have h4 := hp.2.2.2; rw [hZ, zero_smul, sub_zero] at h4
       have hsum : (∑ i : Fin n, (prevCoord x i * p.val.1 i) • d i) =
           ∑ i : drops x, (prevCoord x i.val * p.val.1 i.val) • d i.val := by
         rw [← sum_subset (subset_univ (drops x)) (fun i _ hnd => by
           by_cases hxi : x i = 0
           · rw [hother i hxi hnd, zero_mul, zero_smul]
           · have h2 := hp.2.1 i; rw [hZ, mul_zero, add_zero] at h2
             rw [(mul_eq_zero.mp h2).resolve_left hxi, mul_zero, zero_smul]), univ_eq_attach]
         exact (sum_attach (drops x) _).symm
       rw [hsum] at h4; exact h4⟩⟩)
  exact Equiv.ofBijective f
    ⟨fun p1 p2 heq => by
      have hp1 := (mem_radical_pencilN_iff lam c d x y p1.val).mp p1.property
      have hp2 := (mem_radical_pencilN_iff lam c d x y p2.val).mp p2.property
      have hZ1 := radical_drop_Z_eq_zero lam c d hdi0 y p1.property
      have hZ2 := radical_drop_Z_eq_zero lam c d hdi0 y p2.property
      have hR : p1.val.2.2.2 = p2.val.2.2.2 := congrArg (fun t => t.2.2.val.1) heq
      have hBne (i : Fin n) (hne : i ≠ i0) : p1.val.2.1 i = p2.val.2.1 i := by
        by_cases hxi : x i = 0
        · exact congrFun (congrArg (fun t => t.2.1) heq) ⟨i, ⟨hxi, hne⟩⟩
        · rw [(solve_zmod3_mul hxi).mp (hp1.1 i), (solve_zmod3_mul hxi).mp (hp2.1 i), hR]
      apply Subtype.ext; refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (hZ1.trans hZ2.symm) hR))
      · by_cases hxi : x i = 0
        · by_cases hd : i ∈ drops x
          · have hα : prevCoord x i * p1.val.1 i = prevCoord x i * p2.val.1 i :=
              congrFun (congrArg (fun t => t.2.2.val.2) heq) ⟨i, hd⟩
            calc p1.val.1 i = prevCoord x i * (prevCoord x i * p1.val.1 i) := (zmod3_mul_self_cancel (hdrop i hd).1 _).symm
              _ = p2.val.1 i := by rw [hα, zmod3_mul_self_cancel (hdrop i hd).1]
          · exact congrFun (congrArg Prod.fst heq) ⟨i, ⟨hxi, hd⟩⟩
        · have h1 := hp1.2.1 i; have h2 := hp2.2.1 i
          rw [hZ1, mul_zero, add_zero] at h1; rw [hZ2, mul_zero, add_zero] at h2
          exact ((mul_eq_zero.mp h1).resolve_left hxi).trans ((mul_eq_zero.mp h2).resolve_left hxi).symm
      · by_cases hne : i = i0
        · subst hne
          have h31 := hp1.2.2.1; have h32 := hp2.2.2.1
          rw [← add_sum_erase _ _ (mem_univ i)] at h31 h32
          rw [sum_congr rfl (fun k hk => by rw [hBne k (mem_erase.mp hk).1]), hR] at h31
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h31 - h32 :
            prevCoord x i * (p1.val.2.1 i - p2.val.2.1 i) = 0)).resolve_left hdi0.1)
        · exact hBne i hne,
     fun ⟨qA, qB, ⟨⟨R, α⟩, hq⟩⟩ => by
      let B0 : Fin n → K := fun i =>
        if h : x i = 0 ∧ i ≠ i0 then qB ⟨i, h⟩ else -(x i * (prevCoord x i * (d i ⬝ᵥ R)))
      let sB : K := (∑ k ∈ univ.erase i0, prevCoord x k * B0 k) + (lam y + ∑ k : Fin n, x k • c k) ⬝ᵥ R
      let A' : Fin n → K := fun i =>
        if h1 : x i = 0 ∧ i ∉ drops x then qA ⟨i, h1⟩
        else if h2 : i ∈ drops x then prevCoord x i * α ⟨i, h2⟩ else 0
      let B' : Fin n → K := fun i => if i = i0 then -(prevCoord x i0 * sB) else B0 i
      have hmem : (A', B', 0, R) ∈ Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y)) :=
        (mem_radical_pencilN_iff lam c d x y _).mpr ⟨fun i => by
          by_cases hxi : x i = 0
          · by_cases hd : i ∈ drops x
            · rw [hxi, zero_mul, zero_add, hq.1 ⟨i, hd⟩, mul_zero]
            · rw [hxi, zero_mul, hother i hxi hd, zero_mul, add_zero]
          · have hne : i ≠ i0 := fun h => hxi (h ▸ hdi0.2)
            exact (solve_zmod3_mul hxi).mpr (by dsimp only [B', B0]; rw [ite_eq_right hne, dite_eq_right (fun h => hxi h.1)])
        , fun i => by
          rw [mul_zero, add_zero]
          by_cases hxi : x i = 0
          · rw [hxi, zero_mul]
          · have hnd : i ∉ drops x := fun hd => hxi (hdrop i hd).2
            dsimp only [A']; rw [dite_eq_right (fun h => hxi h.1), dite_eq_right hnd, mul_zero]
        , by
          dsimp only; rw [← add_sum_erase _ _ (mem_univ i0)]
          have hBi0 : prevCoord x i0 * B' i0 = -sB := by
            dsimp only [B']; rw [ite_eq_left rfl]
            calc prevCoord x i0 * -(prevCoord x i0 * sB) = -(prevCoord x i0 * prevCoord x i0) * sB := by ring
              _ = -sB := by rw [zmod3_sq_eq_one hdi0.1]; ring
          have hrest : (∑ k ∈ univ.erase i0, prevCoord x k * B' k) = ∑ k ∈ univ.erase i0, prevCoord x k * B0 k :=
            sum_congr rfl fun k hk => by dsimp only [B']; rw [ite_eq_right (mem_erase.mp hk).1]
          rw [hBi0, hrest]; dsimp only [sB]; ring
        , by
          dsimp only; rw [zero_smul, sub_zero]
          have hsum : (∑ i : Fin n, (prevCoord x i * A' i) • d i) = ∑ i : drops x, α i • d i.val := by
            rw [← sum_subset (subset_univ (drops x)) (fun i _ hnd => by
              by_cases hxi : x i = 0
              · rw [hother i hxi hnd, zero_mul, zero_smul]
              · dsimp only [A']; rw [dite_eq_right (fun h => hxi h.1), dite_eq_right hnd, mul_zero, zero_smul])]
            rw [univ_eq_attach, ← sum_attach (drops x) fun i => (prevCoord x i * A' i) • d i]
            refine sum_congr rfl fun i _ => ?_
            dsimp only [A']; rw [dite_eq_right (fun h => h.2 i.property), dite_eq_left i.property,
              zmod3_mul_self_cancel (hdrop i.val i.property).1]
          rw [hsum]; exact hq.2⟩
      refine ⟨⟨(A', B', 0, R), hmem⟩, Prod.ext (funext fun ⟨i, hi⟩ => dite_eq_left hi)
        (Prod.ext (funext fun ⟨i, hi⟩ => by change B' i = qB ⟨i, hi⟩; dsimp only [B', B0]; rw [ite_eq_right hi.2, dite_eq_left hi])
          (Subtype.ext (Prod.ext rfl (funext fun ⟨i, hi⟩ => by
            change prevCoord x i * A' i = α ⟨i, hi⟩
            dsimp only [A']; rw [dite_eq_right (fun h => h.2 hi), dite_eq_left hi, zmod3_mul_self_cancel (hdrop i hi).1]))))⟩⟩

private theorem card_zero_not_drops (x : Fin n → K) :
    Fintype.card {i : Fin n // x i = 0 ∧ i ∉ drops x} = zeroCount x - (drops x).card := by
  rw [Fintype.card_subtype]
  have hsub : drops x ⊆ univ.filter (fun i : Fin n => x i = 0) :=
    fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.2⟩
  have hset : univ.filter (fun i : Fin n => x i = 0 ∧ i ∉ drops x) = (univ.filter (fun i : Fin n => x i = 0)) \ drops x := by ext i; simp
  rw [hset, card_sdiff_of_subset hsub]; rfl

private theorem card_zero_ne {x : Fin n → K} {i0 : Fin n} (hi0 : i0 ∈ drops x) :
    Fintype.card {i : Fin n // x i = 0 ∧ i ≠ i0} = zeroCount x - 1 := by
  rw [Fintype.card_subtype]
  have hset : univ.filter (fun i : Fin n => x i = 0 ∧ i ≠ i0) = (univ.filter (fun i : Fin n => x i = 0)).erase i0 := by
    ext i; simp [and_comm]
  rw [hset, card_erase_of_mem (mem_filter.mpr ⟨mem_univ i0, (mem_filter.mp hi0).2.2⟩)]; rfl

theorem card_radical_singleDrop {x : Fin n → K} {i0 : Fin n} (hd : drops x = {i0}) (y : Vec3) :
    Nat.card (Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y))) =
      9 ^ (zeroCount x - 1) * Nat.card (border1Ker y (d i0)) := by
  have hi0 : i0 ∈ drops x := hd ▸ mem_singleton_self i0
  rw [Nat.card_congr (radicalDropEquiv lam c d hi0 y), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi]
  simp only [ZMod.card, prod_const, card_univ]
  rw [card_zero_not_drops, card_zero_ne hi0, hd, card_singleton,
    Nat.card_congr (borderSKerSingleEquiv d y i0), ← mul_assoc, ← mul_pow]; rfl

theorem radical_singleDrop_exists_A_ne_zero_iff {x : Fin n → K} {i0 : Fin n} (hd : drops x = {i0}) (y : Vec3) :
    (∃ v ∈ Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y)), v.1 i0 ≠ 0) ↔
      (y ≠ 0 ∧ d i0 ⬝ᵥ g5 y = 0) ∨ (y = 0 ∧ d i0 = 0) := by
  have hi0 : i0 ∈ drops x := hd ▸ mem_singleton_self i0
  have hp0 : prevCoord x i0 ≠ 0 := (mem_filter.mp hi0).2.1
  have hmem_eq (i : drops x) : i = ⟨i0, hi0⟩ := Subtype.ext (mem_singleton.mp (hd ▸ i.property))
  have hsum (α : drops x → K) : (∑ i : drops x, α i • d i.val) = α ⟨i0, hi0⟩ • d i0 :=
    sum_eq_single ⟨i0, hi0⟩ (fun j _ hj => absurd (hmem_eq j) hj) (fun h => absurd (mem_univ _) h)
  let e1 := radicalDropEquiv lam c d hi0 y
  let e2 : borderSKer y d (drops x) ≃ border1Ker y (d i0) :=
    { toFun := fun p => ⟨(p.val.1, p.val.2 ⟨i0, hi0⟩), ⟨p.property.1 ⟨i0, hi0⟩, by rw [← hsum]; exact p.property.2⟩⟩
      invFun := fun q => ⟨(q.val.1, fun _ => q.val.2), ⟨fun i => by rw [hmem_eq i]; exact q.property.1,
        by rw [hsum]; exact q.property.2⟩⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (funext fun i => by rw [hmem_eq i]))
      right_inv := fun _ => rfl }
  rw [← border1Ker_exists_snd_ne_zero_iff]
  constructor
  · rintro ⟨v, hv, hne⟩
    exact ⟨(e2 (e1 ⟨v, hv⟩).2.2).val, (e2 (e1 ⟨v, hv⟩).2.2).property, mul_ne_zero hp0 hne⟩
  · rintro ⟨q, hq, hne⟩
    let p := e1.symm (0, 0, e2.symm ⟨q, hq⟩)
    refine ⟨p.val, p.property, fun hz => ?_⟩
    have hmul : prevCoord x i0 * p.val.1 i0 = q.2 := by
      have h := congrArg (fun t => (e2 t.2.2).val.2) (e1.apply_symm_apply (0, 0, e2.symm ⟨q, hq⟩))
      simp only [e2.apply_symm_apply] at h; exact h
    rw [hz, mul_zero] at hmul; exact hne hmul.symm

theorem card_radical_doubleDrop {x : Fin n → K} {i1 i2 : Fin n} (hne12 : i1 ≠ i2) (hd : drops x = {i1, i2}) (y : Vec3) :
    Nat.card (Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y))) =
      3 ^ (2 * zeroCount x - 3) * Nat.card (border2Ker y (d i1) (d i2)) := by
  have hi1 : i1 ∈ drops x := hd ▸ mem_insert_self i1 {i2}
  have hge2 : 2 ≤ zeroCount x := by
    have hsub : drops x ⊆ univ.filter (fun i : Fin n => x i = 0) :=
      fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.2⟩
    have hc := card_le_card hsub; rw [hd, card_pair hne12] at hc; exact hc
  rw [Nat.card_congr (radicalDropEquiv lam c d hi1 y), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi]
  simp only [ZMod.card, prod_const, card_univ]
  rw [card_zero_not_drops, card_zero_ne hi1, hd, card_pair hne12,
    Nat.card_congr (borderSKerPairEquiv d y hne12), ← mul_assoc, ← pow_add]
  congr 1; congr 1; omega
end PencilRad

end OddSpectrum.Block5D
