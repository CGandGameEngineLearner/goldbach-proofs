import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalBaseChange
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalPairing

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height Helper: Exact `ℤ_[7]`-Kernel Lifting & Khuri-Makdisi Flip Engine

Provides:
1. Pure-`Nat` list/matrix modular arithmetic helpers (`matOfRows`, `checkMatMulId`,
   `checkIndexPartition`) and soundness bridges to `Matrix` over `ZMod (7 ^ 5)` and `ZMod 7`.
2. Universal `ℤ_[7]`-kernel lifting (`isUnit_det_of_mod7_inv`, `isUnit_det_of_mod5_inv`,
   `finrank_ker_le_of_piv_inv`, `exists_ker_lift_mod5`, `span_ker_lift_mod5`).
3. Certified one-step Khuri-Makdisi flip lifting (`KmFlipCert`, `KmFlipCert.check`,
   `kmFlip_lift_mod5`): lifts any mod-`7^5` flip step `(Wx, Wy) ↦ Wflip` to exact `ℤ_[7]`-bases
   of `homSpace 4 Eflip` and exact `f ∈ V 6 ℤ_[7]` satisfying
   `Eflip = divHom 6 f - (Ex + Ey)` with `0 ≤ Eflip` and `degDiv Eflip = 8`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Matrix

/-! ## Section 1: Pure-`Nat` Modular Matrix & Partition Bridges -/

/-- Modulus `7^5 = 16807` as a concrete `ℕ`. -/
def M5 : ℕ := 16807

theorem M5_eq_pow : M5 = 7 ^ 5 := rfl

/-- Standard basis vector of length `n` with `1` at position `k` and `0` elsewhere. -/
def stdBasisList (n k : ℕ) : List ℕ :=
  (List.range n).map fun i => if i == k then 1 else 0

/-- Linear combination `∑ a, c[a] * B[a]` of length `n` modulo `M`. -/
def linCombMod (M n : ℕ) (coeffs : List ℕ) (vecs : List (List ℕ)) : List ℕ :=
  (List.range n).map fun j =>
    Nat.mod ((List.range coeffs.length).foldl
      (fun acc a => acc + coeffs.getD a 0 * (vecs.getD a []).getD j 0) 0) M

/-- Matrix multiplication `A * B` modulo `M` for `A : m × k`, `B : k × n` stored by rows. -/
def matMulMod (M m k n : ℕ) (A B : List (List ℕ)) : List (List ℕ) :=
  (List.range m).map fun i =>
    let rowA := A.getD i []
    (List.range n).map fun j =>
      Nat.mod ((List.range k).foldl
        (fun acc t => acc + rowA.getD t 0 * (B.getD t []).getD j 0) 0) M

/-- Decidable check that `A * B ≡ I_n (mod M)`. -/
def checkMatMulId (M n : ℕ) (A B : List (List ℕ)) : Bool :=
  (List.range n).all fun i =>
    let rowA := A.getD i []
    (List.range n).all fun j =>
      let s := Nat.mod ((List.range n).foldl
        (fun acc t => acc + rowA.getD t 0 * (B.getD t []).getD j 0) 0) M
      s == (if i == j then 1 else 0)

/-- Decidable check that `piv` (length `r`) and `free` (length `k`) partition `{0, …, n - 1}`. -/
def checkIndexPartition (r k n : ℕ) (piv free : List ℕ) : Bool :=
  (piv.length == r) &&
  (free.length == k) &&
  (r + k == n) &&
  ((piv ++ free).all fun t => decide (t < n)) &&
  ((List.range n).all fun t => (piv ++ free).count t == 1)

/-- Convert a row-major `List (List ℕ)` into `Matrix (Fin m) (Fin n) (ZMod M)`. -/
def matOfRows (M m n : ℕ) (A : List (List ℕ)) : Matrix (Fin m) (Fin n) (ZMod M) :=
  Matrix.of fun i j => ((A.getD i.1 []).getD j.1 0 : ZMod M)

/-- Convert a `List ℕ` into `Fin n → ZMod M`. -/
def vecOfList (M n : ℕ) (v : List ℕ) : Fin n → ZMod M :=
  fun i => (v.getD i.1 0 : ZMod M)

private theorem foldl_range_add {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) (init : R) :
    (List.range n).foldl (fun acc t => acc + f t) init = init + ∑ t : Fin n, f t.1 := by
  induction n generalizing init with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc, add_assoc]
    rfl

private theorem natCast_natMod_zmod (M a : ℕ) :
    ((Nat.mod a M : ℕ) : ZMod M) = (a : ZMod M) := by
  have h : M * Nat.div a M + Nat.mod a M = a := Nat.div_add_mod a M
  have h2 : ((M * Nat.div a M + Nat.mod a M : ℕ) : ZMod M) = (a : ZMod M) := by rw [h]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at h2
  exact h2

private theorem nat_div_add_mod_eq (x m : ℕ) : (x / m) * m + Nat.mod x m = x := by
  have h : m * (x / m) + Nat.mod x m = x := Nat.div_add_mod x m
  linarith

private theorem nat_add_mul_mod (q s m : ℕ) (hs : s < m) : Nat.mod (q * m + s) m = s := by
  have h1 : Nat.mod (s + m * q) m = Nat.mod s m := Nat.add_mul_mod_self_left s m q
  have h2 : s + m * q = q * m + s := by ring
  rw [← h2, h1]
  exact Nat.mod_eq_of_lt hs

private theorem foldl_range_natCast {M : ℕ} (n : ℕ) (f : ℕ → ℕ) :
    (((List.range n).foldl (fun acc t => acc + f t) 0 : ℕ) : ZMod M) =
      ∑ t : Fin n, (f t.1 : ZMod M) := by
  rw [foldl_range_add, zero_add, Nat.cast_sum]

theorem stdBasisList_getD (n k i : ℕ) (hi : i < n) :
    (stdBasisList n k).getD i 0 = if i = k then 1 else 0 := by
  unfold stdBasisList
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some, beq_iff_eq]

theorem linCombMod_getD_zmod {M n : ℕ} (coeffs : List ℕ) (vecs : List (List ℕ)) (j : Fin n) :
    ((linCombMod M n coeffs vecs).getD j.1 0 : ZMod M) =
      ∑ a : Fin coeffs.length, (coeffs.getD a.1 0 : ZMod M) * ((vecs.getD a.1 []).getD j.1 0 : ZMod M) := by
  unfold linCombMod
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2]
  simp only [Option.map_some, Option.getD_some]
  rw [natCast_natMod_zmod, foldl_range_natCast]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.cast_mul]

theorem matMulMod_sound {M m k n : ℕ} (A B : List (List ℕ)) :
    matOfRows M m n (matMulMod M m k n A B) = matOfRows M m k A * matOfRows M k n B := by
  ext i j
  simp only [matOfRows, Matrix.of_apply, Matrix.mul_apply, matMulMod,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
    List.getElem?_range j.2, Option.map_some, Option.getD_some,
    natCast_natMod_zmod, foldl_range_natCast, Nat.cast_mul]

theorem checkMatMulId_sound {M n : ℕ} (A B : List (List ℕ))
    (h : checkMatMulId M n A B = true) :
    matOfRows M n n A * matOfRows M n n B = 1 := by
  unfold checkMatMulId at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  ext i j
  have hij := h i.1 i.2 j.1 j.2
  simp only [matOfRows, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply]
  have hcast := congrArg (fun x : ℕ => (x : ZMod M)) hij
  rw [natCast_natMod_zmod, foldl_range_natCast] at hcast
  simp only [Nat.cast_mul] at hcast
  rw [hcast]
  by_cases heq : i = j
  · subst heq; simp
  · have hne : i.1 ≠ j.1 := fun h1 => heq (Fin.ext h1)
    simp [heq, hne]

/-- Build an exact `Equiv (Fin r ⊕ Fin k) (Fin n)` from a verified `checkIndexPartition`. -/
theorem exists_equiv_of_checkIndexPartition {r k n : ℕ} {piv free : List ℕ}
    (h : checkIndexPartition r k n piv free = true) :
    ∃ e : Fin r ⊕ Fin k ≃ Fin n,
      (∀ i : Fin r, (e (Sum.inl i)).1 = piv.getD i.1 0) ∧
      (∀ j : Fin k, (e (Sum.inr j)).1 = free.getD j.1 0) := by
  unfold checkIndexPartition at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hpiv_len, hfree_len⟩, hrk⟩, hlt⟩, hcnt⟩
  let pf := piv ++ free
  have hpf_len : pf.length = n := by simp [pf, hpiv_len, hfree_len, hrk]
  have hnodup : pf.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro t
    by_cases ht : t ∈ pf
    · rw [hcnt t (hlt t ht)]
    · rw [List.count_eq_zero.mpr ht]; omega
  have hpf_getD : ∀ i : Fin r, piv.getD i.1 0 = pf.getD i.1 0 := fun i => by
    have hi : i.1 < piv.length := hpiv_len ▸ i.2
    have hi2 : i.1 < pf.length := by simp [pf]; omega
    simp only [pf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi2, Option.getD_some, List.getElem_append_left hi]
  have hfree_getD : ∀ j : Fin k, free.getD j.1 0 = pf.getD (r + j.1) 0 := fun j => by
    have hj : j.1 < free.length := hfree_len ▸ j.2
    have hj2 : r + j.1 < pf.length := by simp [pf, hpiv_len]; omega
    have hge : piv.length ≤ r + j.1 := by omega
    simp only [pf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hj2, Option.getD_some, List.getElem_append_right hge, hpiv_len,
      Nat.add_sub_cancel_left]
  let f : Fin r ⊕ Fin k → Fin n := fun s =>
    match s with
    | Sum.inl i => ⟨pf.getD i.1 0, hlt _ (by
        have hi : i.1 < pf.length := by rw [hpf_len]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi)⟩
    | Sum.inr j => ⟨pf.getD (r + j.1) 0, hlt _ (by
        have hj : r + j.1 < pf.length := by rw [hpf_len]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj)⟩
  have hfinj : Function.Injective f := by
    have hidx_inj : ∀ a b : ℕ, (ha : a < pf.length) → (hb : b < pf.length) →
        pf.getD a 0 = pf.getD b 0 → a = b := by
      intro a b ha hb hab
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at hab
      exact (List.Nodup.getElem_inj_iff hnodup).mp hab
    intro s1 s2 hs
    have hval := congrArg Fin.val hs
    cases s1 with
    | inl i1 =>
      cases s2 with
      | inl i2 =>
        have := hidx_inj i1.1 i2.1 (by omega) (by omega) hval
        exact congrArg Sum.inl (Fin.ext this)
      | inr j2 =>
        have := hidx_inj i1.1 (r + j2.1) (by omega) (by omega) hval
        omega
    | inr j1 =>
      cases s2 with
      | inl i2 =>
        have := hidx_inj (r + j1.1) i2.1 (by omega) (by omega) hval
        omega
      | inr j2 =>
        have := hidx_inj (r + j1.1) (r + j2.1) (by omega) (by omega) hval
        exact congrArg Sum.inr (Fin.ext (by omega))
  have hcard : Fintype.card (Fin r ⊕ Fin k) = Fintype.card (Fin n) := by
    simp [hrk]
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  refine ⟨Equiv.ofBijective f hbij, fun i => ?_, fun j => ?_⟩
  · change pf.getD i.1 0 = piv.getD i.1 0; exact (hpf_getD i).symm
  · change pf.getD (r + j.1) 0 = free.getD j.1 0; exact (hfree_getD j).symm

/-! ## Section 2: Universal `ℤ_[7]`-Kernel Lifting Engine -/

private theorem cast57_toZModPow5 (x : ℤ_[7]) :
    ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (PadicInt.toZModPow 5 x) = PadicInt.toZMod x :=
  toZMod_comp_toZModPow 5 (by decide) x

theorem isUnit_det_of_mod7_inv {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ_[7])
    (inv7 : Matrix (Fin r) (Fin r) (ZMod 7))
    (h : A.map PadicInt.toZMod * inv7 = 1) : IsUnit A.det := by
  rw [isUnit_iff_toZMod_ne_zero]
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  have hdet : (A.map PadicInt.toZMod).det = PadicInt.toZMod A.det :=
    (RingHom.map_det PadicInt.toZMod A).symm
  rw [hdet, h0, zero_mul] at hd
  exact zero_ne_one hd

theorem isUnit_det_of_mod5_inv {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ_[7])
    (inv5 : Matrix (Fin r) (Fin r) (ZMod (7 ^ 5)))
    (h : A.map (PadicInt.toZModPow 5) * inv5 = 1) :
    IsUnit A.det ∧ A⁻¹.map (PadicInt.toZModPow 5) = inv5 := by
  let cast57 := ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7)
  have h7 : A.map PadicInt.toZMod * inv5.map cast57 = 1 := by
    have hm := congrArg (Matrix.map · cast57) h
    rw [Matrix.map_mul, Matrix.map_one cast57 (map_zero _) (map_one _)] at hm
    have hA7 : (A.map (PadicInt.toZModPow 5)).map cast57 = A.map PadicInt.toZMod := by
      ext i j; exact cast57_toZModPow5 (A i j)
    rwa [hA7] at hm
  have hu : IsUnit A.det := isUnit_det_of_mod7_inv A (inv5.map cast57) h7
  refine ⟨hu, ?_⟩
  have hinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  have hinv5 : A⁻¹.map (PadicInt.toZModPow 5) * A.map (PadicInt.toZModPow 5) = 1 := by
    have hm := congrArg (Matrix.map · (PadicInt.toZModPow 5)) hinv_mul
    rwa [Matrix.map_mul, Matrix.map_one (PadicInt.toZModPow 5) (map_zero _) (map_one _)] at hm
  calc A⁻¹.map (PadicInt.toZModPow 5)
      = A⁻¹.map (PadicInt.toZModPow 5) * 1 := (Matrix.mul_one _).symm
    _ = A⁻¹.map (PadicInt.toZModPow 5) * (A.map (PadicInt.toZModPow 5) * inv5) := by rw [h]
    _ = (A⁻¹.map (PadicInt.toZModPow 5) * A.map (PadicInt.toZModPow 5)) * inv5 := by rw [Matrix.mul_assoc]
    _ = inv5 := by rw [hinv5, Matrix.one_mul]

private theorem mulVec_split {R : Type*} [CommRing R] {m n r k : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (pivR : Fin r → Fin m) (e : Fin r ⊕ Fin k ≃ Fin n)
    (v : Fin n → R) (i : Fin r) :
    (M *ᵥ v) (pivR i) =
      (M.submatrix pivR (e ∘ Sum.inl) *ᵥ (v ∘ e ∘ Sum.inl)) i +
      (M.submatrix pivR (e ∘ Sum.inr) *ᵥ (v ∘ e ∘ Sum.inr)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]

/-- Rank-nullity upper bound: an `r × r` invertible submatrix forces `dim ker(M_Q7) ≤ k` (`n = r + k`). -/
theorem finrank_ker_le_of_piv_inv {m n r k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℤ_[7]) (pivR : Fin r → Fin m) (e : Fin r ⊕ Fin k ≃ Fin n)
    (hu : IsUnit (M.submatrix pivR (e ∘ Sum.inl)).det) :
    Module.finrank ℚ_[7] (LinearMap.ker (M.map (algebraMap ℤ_[7] ℚ_[7])).mulVecLin) ≤ k := by
  set Mq := M.map (algebraMap ℤ_[7] ℚ_[7])
  set A := M.submatrix pivR (e ∘ Sum.inl)
  set Aq := A.map (algebraMap ℤ_[7] ℚ_[7])
  have hAq_inv : Aq⁻¹ * Aq = 1 := by
    have huq : IsUnit Aq.det := by
      have : Aq.det = algebraMap ℤ_[7] ℚ_[7] A.det := (RingHom.map_det _ A).symm
      rw [this]; exact hu.map _
    exact Matrix.nonsing_inv_mul Aq huq
  let Lfree : LinearMap.ker Mq.mulVecLin →ₗ[ℚ_[7]] (Fin k → ℚ_[7]) :=
    { toFun := fun v j => v.1 (e (Sum.inr j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Lfree := by
    intro v1 v2 h12
    have hfree0 : ∀ j : Fin k, (v1.1 - v2.1) (e (Sum.inr j)) = 0 := fun j =>
      sub_eq_zero.mpr (congrFun h12 j)
    have hker0 : Mq *ᵥ (v1.1 - v2.1) = 0 := by
      rw [Matrix.mulVec_sub]
      have h1 : Mq *ᵥ v1.1 = 0 := v1.2
      have h2 : Mq *ᵥ v2.1 = 0 := v2.2
      rw [h1, h2, sub_self]
    have hApiv0 : Aq *ᵥ ((v1.1 - v2.1) ∘ e ∘ Sum.inl) = 0 := by
      ext i
      have hi := congrFun hker0 (pivR i)
      rw [mulVec_split Mq pivR e (v1.1 - v2.1) i] at hi
      have hB0 : (Mq.submatrix pivR (e ∘ Sum.inr) *ᵥ ((v1.1 - v2.1) ∘ e ∘ Sum.inr)) i = 0 := by
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply, hfree0, mul_zero, Finset.sum_const_zero]
      rw [hB0, add_zero] at hi
      exact hi
    have hpiv0 : (v1.1 - v2.1) ∘ e ∘ Sum.inl = 0 := by
      calc (v1.1 - v2.1) ∘ e ∘ Sum.inl
          = (1 : Matrix (Fin r) (Fin r) ℚ_[7]) *ᵥ ((v1.1 - v2.1) ∘ e ∘ Sum.inl) := (Matrix.one_mulVec _).symm
        _ = (Aq⁻¹ * Aq) *ᵥ ((v1.1 - v2.1) ∘ e ∘ Sum.inl) := by rw [hAq_inv]
        _ = Aq⁻¹ *ᵥ (Aq *ᵥ ((v1.1 - v2.1) ∘ e ∘ Sum.inl)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hApiv0, Matrix.mulVec_zero]
    apply Subtype.ext
    funext t
    obtain ⟨s, rfl⟩ := e.surjective t
    cases s with
    | inl i => exact sub_eq_zero.mp (congrFun hpiv0 i)
    | inr j => exact sub_eq_zero.mp (hfree0 j)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi, Fintype.card_fin] using hle

/-- **Universal `ℤ_[7]`-Kernel Lifting Theorem**: if `M` has an invertible `r × r` submatrix
over `ℤ_[7]` and `k ≤ finrank ker(M_Q7)` (`r + k = n`), then ANY `v_cert` in `ker(M mod 7^5)`
lifts to an exact `w ∈ ker(M)` over `ℤ_[7]` agreeing with `v_cert` modulo `7^5` on ALL `n`
coordinates (and equal to `(v_cert (freeC j)).val` on the `k` free coordinates)! -/
theorem exists_ker_lift_mod5 {m n r k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℤ_[7]) (pivR : Fin r → Fin m) (e : Fin r ⊕ Fin k ≃ Fin n)
    (hu : IsUnit (M.submatrix pivR (e ∘ Sum.inl)).det)
    (hdim : k ≤ Module.finrank ℚ_[7] (LinearMap.ker (M.map (algebraMap ℤ_[7] ℚ_[7])).mulVecLin))
    (v_cert : Fin n → ZMod (7 ^ 5))
    (hv_ker : M.map (PadicInt.toZModPow 5) *ᵥ v_cert = 0) :
    ∃ w : Fin n → ℤ_[7],
      M *ᵥ w = 0 ∧
      (∀ t : Fin n, PadicInt.toZModPow 5 (w t) = v_cert t) ∧
      (∀ j : Fin k, w (e (Sum.inr j)) = ((v_cert (e (Sum.inr j))).val : ℤ_[7])) := by
  set Mq := M.map (algebraMap ℤ_[7] ℚ_[7])
  set A := M.submatrix pivR (e ∘ Sum.inl)
  set B := M.submatrix pivR (e ∘ Sum.inr)
  set Aq := A.map (algebraMap ℤ_[7] ℚ_[7])
  set Bq := B.map (algebraMap ℤ_[7] ℚ_[7])
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  have hAq_inv : A⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) * Aq = 1 := by
    have hm := congrArg (Matrix.map · (algebraMap ℤ_[7] ℚ_[7])) hA_inv
    rwa [Matrix.map_mul, Matrix.map_one (algebraMap ℤ_[7] ℚ_[7]) (map_zero _) (map_one _)] at hm
  have hA5_inv : A⁻¹.map (PadicInt.toZModPow 5) * A.map (PadicInt.toZModPow 5) = 1 := by
    have hm := congrArg (Matrix.map · (PadicInt.toZModPow 5)) hA_inv
    rwa [Matrix.map_mul, Matrix.map_one (PadicInt.toZModPow 5) (map_zero _) (map_one _)] at hm
  let Lfree : LinearMap.ker Mq.mulVecLin →ₗ[ℚ_[7]] (Fin k → ℚ_[7]) :=
    { toFun := fun v j => v.1 (e (Sum.inr j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Lfree := by
    intro v1 v2 h12
    have hfree0 : ∀ j : Fin k, (v1.1 - v2.1) (e (Sum.inr j)) = 0 := fun j =>
      sub_eq_zero.mpr (congrFun h12 j)
    have hker0 : Mq *ᵥ (v1.1 - v2.1) = 0 := by
      rw [Matrix.mulVec_sub]
      have h1 : Mq *ᵥ v1.1 = 0 := v1.2
      have h2 : Mq *ᵥ v2.1 = 0 := v2.2
      rw [h1, h2, sub_self]
    have hApiv0 : Aq *ᵥ ((v1.1 - v2.1) ∘ e ∘ Sum.inl) = 0 := by
      ext i
      have hi := congrFun hker0 (pivR i)
      rw [mulVec_split Mq pivR e (v1.1 - v2.1) i] at hi
      have hB0 : (Bq *ᵥ ((v1.1 - v2.1) ∘ e ∘ Sum.inr)) i = 0 := by
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply, hfree0, mul_zero, Finset.sum_const_zero]
      change (Aq *ᵥ ((v1.1 - v2.1) ∘ e ∘ Sum.inl)) i + (Bq *ᵥ ((v1.1 - v2.1) ∘ e ∘ Sum.inr)) i = 0 at hi
      rw [hB0, add_zero] at hi
      exact hi
    have hpiv0 : (v1.1 - v2.1) ∘ e ∘ Sum.inl = 0 := by
      calc (v1.1 - v2.1) ∘ e ∘ Sum.inl
          = (1 : Matrix (Fin r) (Fin r) ℚ_[7]) *ᵥ ((v1.1 - v2.1) ∘ e ∘ Sum.inl) := (Matrix.one_mulVec _).symm
        _ = (A⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) * Aq) *ᵥ ((v1.1 - v2.1) ∘ e ∘ Sum.inl) := by rw [hAq_inv]
        _ = A⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ (Aq *ᵥ ((v1.1 - v2.1) ∘ e ∘ Sum.inl)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hApiv0, Matrix.mulVec_zero]
    apply Subtype.ext
    funext t
    obtain ⟨s, rfl⟩ := e.surjective t
    cases s with
    | inl i => exact sub_eq_zero.mp (congrFun hpiv0 i)
    | inr j => exact sub_eq_zero.mp (hfree0 j)
  have hfin_eq : Module.finrank ℚ_[7] (LinearMap.ker Mq.mulVecLin) = Module.finrank ℚ_[7] (Fin k → ℚ_[7]) := by
    have hle : Module.finrank ℚ_[7] (LinearMap.ker Mq.mulVecLin) ≤ k :=
      finrank_ker_le_of_piv_inv M pivR e hu
    simp only [Module.finrank_pi, Fintype.card_fin]
    omega
  have hsurj : Function.Surjective Lfree :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj
  let u_free : Fin k → ℤ_[7] := fun j => ((v_cert (e (Sum.inr j))).val : ℤ_[7])
  obtain ⟨v, hv_free⟩ := hsurj (fun j => algebraMap ℤ_[7] ℚ_[7] (u_free j))
  let w_piv : Fin r → ℤ_[7] := -(A⁻¹ * B) *ᵥ u_free
  let w : Fin n → ℤ_[7] := fun t =>
    match e.symm t with
    | Sum.inl i => w_piv i
    | Sum.inr j => u_free j
  have hw_inl : ∀ i : Fin r, w (e (Sum.inl i)) = w_piv i := fun i => by simp [w]
  have hw_inr : ∀ j : Fin k, w (e (Sum.inr j)) = u_free j := fun j => by simp [w]
  have hw_eq_v : ∀ t : Fin n, algebraMap ℤ_[7] ℚ_[7] (w t) = v.1 t := by
    have hv_ker0 : Mq *ᵥ v.1 = 0 := v.2
    have hvpiv : v.1 ∘ e ∘ Sum.inl = fun i => algebraMap ℤ_[7] ℚ_[7] (w_piv i) := by
      have hAB : Aq *ᵥ (v.1 ∘ e ∘ Sum.inl) = -(Bq *ᵥ (v.1 ∘ e ∘ Sum.inr)) := by
        ext i
        have hi := congrFun hv_ker0 (pivR i)
        rw [mulVec_split Mq pivR e v.1 i] at hi
        exact eq_neg_of_add_eq_zero_left hi
      have h1 : v.1 ∘ e ∘ Sum.inl = -(A⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) * Bq) *ᵥ (v.1 ∘ e ∘ Sum.inr) := by
        calc v.1 ∘ e ∘ Sum.inl
            = (1 : Matrix (Fin r) (Fin r) ℚ_[7]) *ᵥ (v.1 ∘ e ∘ Sum.inl) := (Matrix.one_mulVec _).symm
          _ = (A⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) * Aq) *ᵥ (v.1 ∘ e ∘ Sum.inl) := by rw [hAq_inv]
          _ = A⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ (Aq *ᵥ (v.1 ∘ e ∘ Sum.inl)) := by rw [Matrix.mulVec_mulVec]
          _ = A⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ -(Bq *ᵥ (v.1 ∘ e ∘ Sum.inr)) := by rw [hAB]
          _ = -(A⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) * Bq) *ᵥ (v.1 ∘ e ∘ Sum.inr) := by
              rw [Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
      rw [h1]
      ext i
      have hvf : v.1 ∘ e ∘ Sum.inr = fun j => algebraMap ℤ_[7] ℚ_[7] (u_free j) := hv_free
      rw [hvf]
      simp only [w_piv, Matrix.neg_mulVec, Pi.neg_apply, map_neg, Matrix.mulVec, dotProduct,
        Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Matrix.mul_apply, Matrix.map_apply,
        map_sum, map_mul, Bq]
    intro t
    obtain ⟨s, rfl⟩ := e.surjective t
    cases s with
    | inl i => rw [hw_inl i]; exact (congrFun hvpiv i).symm
    | inr j => rw [hw_inr j]; exact (congrFun hv_free j).symm
  have hw_ker : M *ᵥ w = 0 := by
    funext row
    exact PadicInt.coe_inj.mp (by
      change algebraMap ℤ_[7] ℚ_[7] ((M *ᵥ w) row) = algebraMap ℤ_[7] ℚ_[7] 0
      rw [map_zero]
      have hq : algebraMap ℤ_[7] ℚ_[7] ((M *ᵥ w) row) = (Mq *ᵥ v.1) row := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Mq, Matrix.map_apply, hw_eq_v]
      rw [hq]; exact congrFun v.2 row)
  have hw_mod5 : ∀ t : Fin n, PadicInt.toZModPow 5 (w t) = v_cert t := by
    have hfree5 : ∀ j : Fin k, PadicInt.toZModPow 5 (w (e (Sum.inr j))) = v_cert (e (Sum.inr j)) := fun j => by
      rw [hw_inr j]
      simp only [u_free, map_natCast, ZMod.natCast_zmod_val]
    have hpiv5 : (fun i => PadicInt.toZModPow 5 (w (e (Sum.inl i)))) = v_cert ∘ e ∘ Sum.inl := by
      have hw5_ker : M.map (PadicInt.toZModPow 5) *ᵥ (fun t => PadicInt.toZModPow 5 (w t)) = 0 := by
        ext row
        have hrow := congrArg (PadicInt.toZModPow 5) (congrFun hw_ker row)
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero,
          Matrix.map_apply] at hrow ⊢
        exact hrow
      have hA5_eq : A.map (PadicInt.toZModPow 5) *ᵥ (fun i => PadicInt.toZModPow 5 (w (e (Sum.inl i)))) =
          A.map (PadicInt.toZModPow 5) *ᵥ (v_cert ∘ e ∘ Sum.inl) := by
        ext i
        have h1 := congrFun hw5_ker (pivR i)
        have h2 := congrFun hv_ker (pivR i)
        rw [mulVec_split (M.map (PadicInt.toZModPow 5)) pivR e _ i] at h1 h2
        have hBeq : ((M.map (PadicInt.toZModPow 5)).submatrix pivR (e ∘ Sum.inr) *ᵥ
            ((fun t => PadicInt.toZModPow 5 (w t)) ∘ e ∘ Sum.inr)) i =
            ((M.map (PadicInt.toZModPow 5)).submatrix pivR (e ∘ Sum.inr) *ᵥ (v_cert ∘ e ∘ Sum.inr)) i := by
          simp only [Matrix.mulVec, dotProduct, Function.comp_apply, hfree5]
        rw [hBeq] at h1
        change (A.map (PadicInt.toZModPow 5) *ᵥ (fun i => PadicInt.toZModPow 5 (w (e (Sum.inl i))))) i + _ = 0 at h1
        change (A.map (PadicInt.toZModPow 5) *ᵥ (v_cert ∘ e ∘ Sum.inl)) i + _ = 0 at h2
        exact add_right_cancel (h1.trans h2.symm)
      calc (fun i => PadicInt.toZModPow 5 (w (e (Sum.inl i))))
          = (1 : Matrix (Fin r) (Fin r) (ZMod (7 ^ 5))) *ᵥ _ := (Matrix.one_mulVec _).symm
        _ = (A⁻¹.map (PadicInt.toZModPow 5) * A.map (PadicInt.toZModPow 5)) *ᵥ _ := by rw [hA5_inv]
        _ = A⁻¹.map (PadicInt.toZModPow 5) *ᵥ (A.map (PadicInt.toZModPow 5) *ᵥ _) := by rw [Matrix.mulVec_mulVec]
        _ = A⁻¹.map (PadicInt.toZModPow 5) *ᵥ (A.map (PadicInt.toZModPow 5) *ᵥ (v_cert ∘ e ∘ Sum.inl)) := by rw [hA5_eq]
        _ = (A⁻¹.map (PadicInt.toZModPow 5) * A.map (PadicInt.toZModPow 5)) *ᵥ (v_cert ∘ e ∘ Sum.inl) := by rw [Matrix.mulVec_mulVec]
        _ = v_cert ∘ e ∘ Sum.inl := by rw [hA5_inv, Matrix.one_mulVec]
    intro t
    obtain ⟨s, rfl⟩ := e.surjective t
    cases s with
    | inl i => exact congrFun hpiv5 i
    | inr j => exact hfree5 j
  exact ⟨w, hw_ker, hw_mod5, hw_inr⟩

/-- Lift a full `k`-element RREF basis from `ker(M mod 7^5)` to an exact `ℤ_[7]`-basis
spanning `ker(M_Q7)` over `ℚ_[7]`. -/
theorem span_ker_lift_mod5 {m n r k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℤ_[7]) (pivR : Fin r → Fin m) (e : Fin r ⊕ Fin k ≃ Fin n)
    (hu : IsUnit (M.submatrix pivR (e ∘ Sum.inl)).det)
    (hdim : k ≤ Module.finrank ℚ_[7] (LinearMap.ker (M.map (algebraMap ℤ_[7] ℚ_[7])).mulVecLin))
    (V_cert : Fin k → (Fin n → ZMod (7 ^ 5)))
    (hV_ker : ∀ a : Fin k, M.map (PadicInt.toZModPow 5) *ᵥ V_cert a = 0)
    (hV_id : ∀ a b : Fin k, V_cert a (e (Sum.inr b)) = if a = b then 1 else 0) :
    ∃ w : Fin k → (Fin n → ℤ_[7]),
      (∀ a, M *ᵥ w a = 0) ∧
      (∀ a t, PadicInt.toZModPow 5 (w a t) = V_cert a t) ∧
      Submodule.span ℚ_[7] (Set.range fun a => fun t => algebraMap ℤ_[7] ℚ_[7] (w a t)) =
        LinearMap.ker (M.map (algebraMap ℤ_[7] ℚ_[7])).mulVecLin := by
  have hex : ∀ a : Fin k, ∃ w : Fin n → ℤ_[7],
      M *ᵥ w = 0 ∧
      (∀ t : Fin n, PadicInt.toZModPow 5 (w t) = V_cert a t) ∧
      (∀ j : Fin k, w (e (Sum.inr j)) = ((V_cert a (e (Sum.inr j))).val : ℤ_[7])) :=
    fun a => exists_ker_lift_mod5 M pivR e hu hdim (V_cert a) (hV_ker a)
  choose w hw_ker hw_mod5 hw_free using hex
  set Mq := M.map (algebraMap ℤ_[7] ℚ_[7])
  let wq : Fin k → (Fin n → ℚ_[7]) := fun a t => algebraMap ℤ_[7] ℚ_[7] (w a t)
  have hwq_mem : ∀ a : Fin k, wq a ∈ LinearMap.ker Mq.mulVecLin := fun a => by
    change Mq *ᵥ wq a = 0
    ext row
    have hrow := congrArg (algebraMap ℤ_[7] ℚ_[7]) (congrFun (hw_ker a) row)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero,
      Mq, Matrix.map_apply] at hrow ⊢
    exact hrow
  have hle : Submodule.span ℚ_[7] (Set.range wq) ≤ LinearMap.ker Mq.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact hwq_mem a
  have hli : LinearIndependent ℚ_[7] wq := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hfb := congrFun hc (e (Sum.inr b))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hfb
    have hkr : ∀ a : Fin k, wq a (e (Sum.inr b)) = if a = b then 1 else 0 := fun a => by
      simp only [wq, hw_free a b, hV_id a b]
      by_cases hab : a = b
      · subst hab
        have h1 : (1 : ZMod (7 ^ 5)).val = 1 := rfl
        simp [h1]
      · simp [hab]
    simp_rw [hkr] at hfb
    simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hfb
  have hfin_span : Module.finrank ℚ_[7] (Submodule.span ℚ_[7] (Set.range wq)) = k := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfin_ker : Module.finrank ℚ_[7] (LinearMap.ker Mq.mulVecLin) = k := by
    have hle_k : Module.finrank ℚ_[7] (LinearMap.ker Mq.mulVecLin) ≤ k :=
      finrank_ker_le_of_piv_inv M pivR e hu
    omega
  refine ⟨w, hw_ker, hw_mod5, Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_span, hfin_ker])⟩

/-! ## Section 3: Certified One-Step Khuri-Makdisi Flip Lift (`kmFlip_lift_mod5`) -/

/-- Pure `Nat` certificate for one Khuri-Makdisi flip step `(Wx, Wy) ↦ Wflip` modulo `7^5`. -/
structure KmFlipCert where
  pairs14 : List (ℕ × ℕ)
  piv8 : List ℕ
  rest8 : List ℕ
  invP14_5 : List (List ℕ)
  U6_5 : List (List ℕ)
  rows16 : List ℕ
  pivU16 : List ℕ
  freeU6 : List ℕ
  invU16_7 : List (List ℕ)
  fCoeffs : List ℕ
  piv10 : List ℕ
  rest10 : List ℕ
  invF14_5 : List (List ℕ)
  Bflip_5 : List (List ℕ)
  rows8 : List ℕ
  pivW8 : List ℕ
  freeW6 : List ℕ
  invW8_7 : List (List ℕ)

/-- Reconstructed degree-6 flip polynomial `f = ∑ a, fCoeffs[a] * U6_5[a]` modulo `7^5`. -/
def KmFlipCert.fVec5 (c : KmFlipCert) : List ℕ :=
  linCombMod M5 22 c.fCoeffs c.U6_5

/-- Decidable pure-`Nat` verifier for a `KmFlipCert` given input bases `Bx, By : 6 × 14` mod `7^5`. -/
def KmFlipCert.check (Bx By : List (List ℕ)) (c : KmFlipCert) : Bool :=
  (c.pairs14.length == 14) &&
  (c.pairs14.all fun p => decide (p.1 < 6) && decide (p.2 < 6)) &&
  checkIndexPartition 14 16 30 c.piv8 c.rest8 &&
  checkIndexPartition 16 6 22 c.pivU16 c.freeU6 &&
  checkIndexPartition 14 24 38 c.piv10 c.rest10 &&
  checkIndexPartition 8 6 14 c.pivW8 c.freeW6 &&
  (c.rows16.length == 16) && (c.rows16.all fun r => decide (r < 96)) &&
  (c.rows8.length == 8) && (c.rows8.all fun r => decide (r < 144)) &&
  (c.fCoeffs.length == 6) &&
  -- Step 1: P14 products in V8, check P_piv * invP14_5 = I_14 (mod M5)
  (let P14 := c.pairs14.map fun p => mulSpec44.mulMod M5 (Bx.getD p.1 []) (By.getD p.2 [])
   let P_piv := (List.range 14).map fun r =>
     let col := c.piv8.getD r 0
     (List.range 14).map fun k => (P14.getD k []).getD col 0
   let P_rest := (List.range 16).map fun s =>
     let col := c.rest8.getD s 0
     (List.range 14).map fun k => (P14.getD k []).getD col 0
   checkMatMulId M5 14 P_piv c.invP14_5 &&
   -- Step 2: K8 = P_rest * invP14_5 (16 × 14), check C8 * mul(U6[a], std2[q]) = 0 (mod M5)
   (let K8 := matMulMod M5 16 14 14 P_rest c.invP14_5
    ((List.range 6).all fun a =>
      let ua := c.U6_5.getD a []
      (List.range 6).all fun q =>
        let v := mulSpec62.mulMod M5 ua (stdBasisList 6 q)
        (List.range 16).all fun s =>
          let rowK := K8.getD s []
          let rhs := Nat.mod ((List.range 14).foldl
            (fun acc r => acc + rowK.getD r 0 * v.getD (c.piv8.getD r 0) 0) 0) M5
          Nat.mod (v.getD (c.rest8.getD s 0) 0) M5 == rhs) &&
    -- Check U6_5 on freeU6 is I_6 (mod M5)
    ((List.range 6).all fun a =>
      let ua := c.U6_5.getD a []
      (List.range 6).all fun b =>
        Nat.mod (ua.getD (c.freeU6.getD b 0) 0) M5 == (if a == b then 1 else 0)) &&
    -- Step 3: Check 16 × 16 submatrix of M_U6 mod 7 has inverse invU16_7
    (let K8_7 := K8.map fun row => row.map fun x => Nat.mod x 7
     let cols62 := (List.range 6).map fun q =>
       (List.range 16).map fun jIdx =>
         mulSpec62.mulMod 7 (stdBasisList 22 (c.pivU16.getD jIdx 0)) (stdBasisList 6 q)
     let A_U16_7 := (List.range 16).map fun iIdx =>
       let rowId := c.rows16.getD iIdx 0
       let q := Nat.div rowId 16
       let s := Nat.mod rowId 16
       let rowK := K8_7.getD s []
       let colsQ := cols62.getD q []
       (List.range 16).map fun jIdx =>
         let v := colsQ.getD jIdx []
         let lhs := v.getD (c.rest8.getD s 0) 0
         let rhs := Nat.mod ((List.range 14).foldl
           (fun acc r => acc + rowK.getD r 0 * v.getD (c.piv8.getD r 0) 0) 0) 7
         Nat.mod (lhs + 7 - rhs) 7
     checkMatMulId 7 16 A_U16_7 c.invU16_7 &&
     -- Step 4: f_5 and F14 = mul(std4[k], f_5), check F_piv * invF14_5 = I_14 (mod M5)
     (let f5 := c.fVec5
      let F14 := (List.range 14).map fun k => mulSpec46.mulMod M5 (stdBasisList 14 k) f5
      let F_piv := (List.range 14).map fun r =>
        let col := c.piv10.getD r 0
        (List.range 14).map fun k => (F14.getD k []).getD col 0
      let F_rest := (List.range 24).map fun s =>
        let col := c.rest10.getD s 0
        (List.range 14).map fun k => (F14.getD k []).getD col 0
      checkMatMulId M5 14 F_piv c.invF14_5 &&
      -- Step 5: K10 = F_rest * invF14_5 (24 × 14), check C10 * mul(Bflip[r], U6[a]) = 0 (mod M5)
      (let K10 := matMulMod M5 24 14 14 F_rest c.invF14_5
       ((List.range 6).all fun r =>
         let wr := c.Bflip_5.getD r []
         (List.range 6).all fun a =>
           let v := mulSpec46.mulMod M5 wr (c.U6_5.getD a [])
           (List.range 24).all fun s =>
             let rowK := K10.getD s []
             let rhs := Nat.mod ((List.range 14).foldl
               (fun acc k => acc + rowK.getD k 0 * v.getD (c.piv10.getD k 0) 0) 0) M5
             Nat.mod (v.getD (c.rest10.getD s 0) 0) M5 == rhs) &&
       -- Check Bflip_5 on freeW6 is I_6 (mod M5)
       ((List.range 6).all fun r =>
         let wr := c.Bflip_5.getD r []
         (List.range 6).all fun s =>
           Nat.mod (wr.getD (c.freeW6.getD s 0) 0) M5 == (if r == s then 1 else 0)) &&
       -- Step 6: Check 8 × 8 submatrix of M_W mod 7 has inverse invW8_7
       (let K10_7 := K10.map fun row => row.map fun x => Nat.mod x 7
        let cols46 := (List.range 6).map fun a =>
          let ua7 := (c.U6_5.getD a []).map fun x => Nat.mod x 7
          (List.range 8).map fun jIdx =>
            mulSpec46.mulMod 7 (stdBasisList 14 (c.pivW8.getD jIdx 0)) ua7
        let A_W8_7 := (List.range 8).map fun iIdx =>
          let rowId := c.rows8.getD iIdx 0
          let a := Nat.div rowId 24
          let s := Nat.mod rowId 24
          let rowK := K10_7.getD s []
          let colsA := cols46.getD a []
          (List.range 8).map fun jIdx =>
            let v := colsA.getD jIdx []
            let lhs := v.getD (c.rest10.getD s 0) 0
            let rhs := Nat.mod ((List.range 14).foldl
              (fun acc k => acc + rowK.getD k 0 * v.getD (c.piv10.getD k 0) 0) 0) 7
            Nat.mod (lhs + 7 - rhs) 7
        checkMatMulId 7 8 A_W8_7 c.invW8_7))))))

/-- Helper: `homSpace 4 Eflip ≤ kmFlip Wx Wy f` without requiring `gcdDiv` (extracted from `kmFlip_pic0`). -/
theorem homSpace_Eflip_le_kmFlip {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {Wx Wy : Submodule F (Stage2.V 4 F)} {Ex Ey : Stage2.Div F}
    (hWx : Wx ≤ Stage2.homSpace 4 Ex) (hWy : Wy ≤ Stage2.homSpace 4 Ey)
    {f : Stage2.V 6 F} (hf : f ≠ 0) :
    Stage2.homSpace 4 (Stage2.divHom 6 f hf - (Ex + Ey)) ≤ Stage2.kmFlip Wx Wy f := by
  have hU6_le : Stage2.kmU6 Wx Wy ≤ Stage2.homSpace 6 (Ex + Ey) := by
    intro u hu hu0
    have hmul_le : Stage2.mulSubspace 4 4 Wx Wy ≤ Stage2.homSpace 8 (Ex + Ey) := by
      rw [Stage2.mulSubspace_le_iff]
      intro a ha b hb hab
      have ha0 : a ≠ 0 := by rintro rfl; exact hab (by simp)
      have hb0 : b ≠ 0 := by rintro rfl; exact hab (by simp)
      rw [Stage2.divHom_mulV 4 4 a b ha0 hb0 hab]
      exact add_le_add (hWx ha ha0) (hWy hb hb0)
    have hq_le : ∀ (q : Stage2.V 2 F) (hq : q ≠ 0),
        Ex + Ey ≤ Stage2.divHom 6 u hu0 + Stage2.divHom 2 q hq := by
      intro q hq
      have hmem : Stage2.mulV 6 2 u q ∈ Stage2.mulSubspace 4 4 Wx Wy := hu q Submodule.mem_top
      have hne : Stage2.mulV 6 2 u q ≠ 0 := Stage2.mulV_ne_zero hu0 hq
      have := hmul_le hmem hne
      rwa [Stage2.divHom_mulV 6 2 u q hu0 hq hne] at this
    intro p
    have htop2 : (⊤ : Submodule F (Stage2.V 2 F)) ≠ ⊥ := by
      intro hbot
      have hne : Stage2.monToV 2 0 0 2 ≠ (0 : Stage2.V 2 F) := by
        intro h0
        have := congrFun h0 ⟨(0, 0, 2), ⟨rfl, by dsimp only; omega⟩⟩
        simp [Stage2.monToV, Stage2.redMonCoeff] at this
      exact hne (by have : Stage2.monToV 2 0 0 2 ∈ (⊥ : Submodule F (Stage2.V 2 F)) := hbot ▸ Submodule.mem_top; exact this)
    have h0 := Stage2.gcdDiv_eq_zero_top 2 (by omega) (F := F)
    have hle_gcd : Ex + Ey - Stage2.divHom 6 u hu0 ≤ Stage2.gcdDiv 2 (⊤ : Submodule F (Stage2.V 2 F)) htop2 := by
      rw [Stage2.le_gcdDiv_iff]
      intro q _ hq v
      have := hq_le q hq v
      simp only [Finsupp.sub_apply, Finsupp.add_apply] at this ⊢
      omega
    have := hle_gcd p
    rw [h0] at this
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.zero_apply] at this ⊢
    omega
  intro w hw u hu
  by_cases hw0 : w = 0
  · subst hw0; exact ⟨0, by simp⟩
  · by_cases hu0 : u = 0
    · subst hu0; exact ⟨0, by simp⟩
    · let r : Stage2.QfFuncField F := (Stage2.toFuncField 4 w * Stage2.toFuncField 6 u) / Stage2.toFuncField 6 f
      have hr_mem : r ∈ Stage2.rrSpace (4 • Stage2.H_Z F) := by
        intro hr0 p
        have hr_unit : Units.mk0 r hr0 =
            (Stage2.toFuncFieldUnit 4 w hw0 * Stage2.toFuncFieldUnit 6 u hu0) / Stage2.toFuncFieldUnit 6 f hf := by
          ext; rfl
        rw [hr_unit, Stage2.ordAt_div, Stage2.ordAt_mul]
        have hw_le := hw hw0 p
        have hu_le := hU6_le hu hu0 p
        simp only [Stage2.divHom, Finsupp.add_apply, Finsupp.sub_apply, Stage2.divFuncRaw_apply,
          Finsupp.smul_apply, nsmul_eq_mul] at hw_le hu_le ⊢
        omega
      obtain ⟨v, hv⟩ := Stage2.toFuncField_surj_rrSpace 4 hr_mem
      refine ⟨v, ?_⟩
      apply Stage2.toFuncField_injective (4 + 6)
      rw [LinearMap.flip_apply, Stage2.toFuncField_mulV 4 6, Stage2.toFuncField_mulV 4 6, hv]
      exact div_mul_cancel₀ _ (Stage2.toFuncFieldUnit 6 f hf).ne_zero

/-- Canonical annihilator matrix `v ↦ v_rest - P_rest * P_piv⁻¹ * v_piv` for `P : Fin r → (Fin n → ℤ_[7])`. -/
private noncomputable def annihilatorMat {n r k : ℕ}
    (P : Fin r → (Fin n → ℤ_[7])) (e : Fin r ⊕ Fin k ≃ Fin n) : Matrix (Fin k) (Fin n) ℤ_[7] :=
  let Ppiv : Matrix (Fin r) (Fin r) ℤ_[7] := Matrix.of fun i j => P j (e (Sum.inl i))
  let Prest : Matrix (Fin k) (Fin r) ℤ_[7] := Matrix.of fun s j => P j (e (Sum.inr s))
  let K : Matrix (Fin k) (Fin r) ℤ_[7] := Prest * Ppiv⁻¹
  Matrix.of fun s t =>
    match e.symm t with
    | Sum.inl i => -K s i
    | Sum.inr s' => if s = s' then 1 else 0

/-- Helper: given `P : Fin r → (Fin n → ℤ_[7])` whose `r × r` block on `e ∘ Sum.inl` is invertible
over `ℤ_[7]`, its annihilator `annihilatorMat P e` characterizes `Submodule.span ℚ_[7] (range P_Q7)`
exactly as `LinearMap.ker (annihilatorMat P e).mulVecLin`! -/
private theorem annihilator_ker_eq_span {n r k : ℕ}
    (P : Fin r → (Fin n → ℤ_[7])) (e : Fin r ⊕ Fin k ≃ Fin n)
    (hu : IsUnit (Matrix.of (fun i j : Fin r => P j (e (Sum.inl i)))).det) :
    LinearMap.ker ((annihilatorMat P e).map (algebraMap ℤ_[7] ℚ_[7])).mulVecLin =
      Submodule.span ℚ_[7] (Set.range fun j : Fin r => fun t => algebraMap ℤ_[7] ℚ_[7] (P j t)) := by
  let Ppiv : Matrix (Fin r) (Fin r) ℤ_[7] := Matrix.of fun i j => P j (e (Sum.inl i))
  let Prest : Matrix (Fin k) (Fin r) ℤ_[7] := Matrix.of fun s j => P j (e (Sum.inr s))
  let K : Matrix (Fin k) (Fin r) ℤ_[7] := Prest * Ppiv⁻¹
  let C : Matrix (Fin k) (Fin n) ℤ_[7] := annihilatorMat P e
  change LinearMap.ker (C.map (algebraMap ℤ_[7] ℚ_[7])).mulVecLin = _
  have hC_def : ∀ s t, C s t = match e.symm t with
      | Sum.inl i => -K s i
      | Sum.inr s' => if s = s' then 1 else 0 := fun _ _ => rfl
  have hPinv1 : Ppiv⁻¹ * Ppiv = 1 := Matrix.nonsing_inv_mul Ppiv hu
  have hPinv2 : Ppiv * Ppiv⁻¹ = 1 := Matrix.mul_nonsing_inv Ppiv hu
  have hCP : ∀ j : Fin r, C *ᵥ P j = 0 := fun j => by
    ext s
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h1 : (∑ i : Fin r, C s (e (Sum.inl i)) * P j (e (Sum.inl i))) = -(Prest s j) := by
      simp only [hC_def, Equiv.symm_apply_apply, neg_mul, Finset.sum_neg_distrib]
      congr 1
      have hmul : (K * Ppiv) s j = Prest s j := by
        rw [show K * Ppiv = Prest * (Ppiv⁻¹ * Ppiv) by simp [K, Matrix.mul_assoc], hPinv1, Matrix.mul_one]
      simpa only [Matrix.mul_apply, Ppiv, Matrix.of_apply] using hmul
    have h2 : (∑ s' : Fin k, C s (e (Sum.inr s')) * P j (e (Sum.inr s'))) = Prest s j := by
      simp only [hC_def, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Prest, Matrix.of_apply]
    rw [h1, h2, neg_add_cancel]
  apply le_antisymm
  · intro v hv
    have hv0 : C.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ v = 0 := hv
    let c : Fin r → ℚ_[7] := Ppiv⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ (v ∘ e ∘ Sum.inl)
    have hveq : v = ∑ j : Fin r, c j • (fun t => algebraMap ℤ_[7] ℚ_[7] (P j t)) := by
      funext t
      obtain ⟨u, rfl⟩ := e.surjective t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      cases u with
      | inl i =>
        have hP2q : Ppiv.map (algebraMap ℤ_[7] ℚ_[7]) * Ppiv⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) = 1 := by
          have hm := congrArg (Matrix.map · (algebraMap ℤ_[7] ℚ_[7])) hPinv2
          rwa [Matrix.map_mul, Matrix.map_one (algebraMap ℤ_[7] ℚ_[7]) (map_zero _) (map_one _)] at hm
        have hcalc : (∑ j : Fin r, c j * algebraMap ℤ_[7] ℚ_[7] (P j (e (Sum.inl i)))) =
            ((Ppiv.map (algebraMap ℤ_[7] ℚ_[7]) * Ppiv⁻¹.map (algebraMap ℤ_[7] ℚ_[7])) *ᵥ (v ∘ e ∘ Sum.inl)) i := by
          rw [← Matrix.mulVec_mulVec]
          simp only [Matrix.mulVec, dotProduct, c, Ppiv, Matrix.map_apply, Matrix.of_apply, mul_comm]
        rw [hcalc, hP2q, Matrix.one_mulVec]; rfl
      | inr s =>
        have hs := congrFun hv0 s
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply] at hs
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hs
        have h1 : (∑ i : Fin r, algebraMap ℤ_[7] ℚ_[7] (C s (e (Sum.inl i))) * v (e (Sum.inl i))) =
            -(K.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ (v ∘ e ∘ Sum.inl)) s := by
          simp only [hC_def, Equiv.symm_apply_apply, map_neg, neg_mul,
            Finset.sum_neg_distrib, Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply]
        have h2 : (∑ s' : Fin k, algebraMap ℤ_[7] ℚ_[7] (C s (e (Sum.inr s'))) * v (e (Sum.inr s'))) =
            v (e (Sum.inr s)) := by
          simp only [hC_def, Equiv.symm_apply_apply]
          have : ∀ s' : Fin k, algebraMap ℤ_[7] ℚ_[7] (if s = s' then (1 : ℤ_[7]) else 0) * v (e (Sum.inr s')) =
              if s = s' then v (e (Sum.inr s')) else 0 := fun s' => by
            by_cases hss : s = s' <;> simp [hss]
          simp_rw [this]; simp
        rw [h1, h2] at hs
        have hv_s : v (e (Sum.inr s)) = (K.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ (v ∘ e ∘ Sum.inl)) s :=
          (eq_of_neg_add_eq_zero hs).symm
        rw [hv_s]
        have hKq : K.map (algebraMap ℤ_[7] ℚ_[7]) =
            Prest.map (algebraMap ℤ_[7] ℚ_[7]) * Ppiv⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) := by
          simp [K, Matrix.map_mul]
        rw [hKq, ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, c, Prest, Matrix.map_apply, Matrix.of_apply, mul_comm]
    rw [hveq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change C.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ _ = 0
    ext s
    have hrow := congrArg (algebraMap ℤ_[7] ℚ_[7]) (congrFun (hCP j) s)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero,
      Matrix.map_apply] at hrow ⊢
    exact hrow

/-- Helper: `finOfVec d` as a `ℚ_[7]`-linear equivalence `Stage2.V d ℚ_[7] ≃ₗ[ℚ_[7]] (Fin n → ℚ_[7])`. -/
def finEquivV (d : ℕ) (R : Type*) [CommRing R] :
    Stage2.V d R ≃ₗ[R] (Fin (Stage2.reducedMonList d).length → R) where
  toFun := finOfVec d
  invFun := vecOfFin d
  left_inv := vecOfFin_finOfVec d
  right_inv := finOfVec_vecOfFin d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem mapV_comm_finOfVec (d : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Stage2.V d R) (i : Fin (Stage2.reducedMonList d).length) :
    finOfVec d (Stage2.mapV d φ v) i = φ (finOfVec d v i) := rfl

private theorem mapV_vecOfFin (d : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Fin (Stage2.reducedMonList d).length → R) :
    Stage2.mapV d φ (vecOfFin d v) = vecOfFin d (fun i => φ (v i)) := rfl

private theorem mapV_mulV_fin (d1 d2 : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : Stage2.V d1 R) (v : Stage2.V d2 R) (k : Fin (Stage2.reducedMonList (d1 + d2)).length) :
    φ (finOfVec (d1 + d2) (Stage2.mulV d1 d2 u v) k) =
      finOfVec (d1 + d2) (Stage2.mulV d1 d2 (Stage2.mapV d1 φ u) (Stage2.mapV d2 φ v)) k := by
  rw [← mapV_comm_finOfVec, Stage2.mapV_mulV]

private theorem vecOfFin_stdBasis {d M : ℕ} (k : Fin (Stage2.reducedMonList d).length) :
    (vecOfFin d fun i => ((stdBasisList (Stage2.reducedMonList d).length k.1).getD i.1 0 : ZMod M)) =
      vecOfFin d (Pi.single k (1 : ZMod M)) := by
  ext t
  simp only [vecOfFin, stdBasisList_getD _ _ _ (Stage2.reducedMonEquivFin d t).2, Pi.single_apply]
  by_cases h : Stage2.reducedMonEquivFin d t = k
  · subst h; simp
  · have hne : (Stage2.reducedMonEquivFin d t).1 ≠ k.1 := fun h1 => h (Fin.ext h1)
    simp [h, hne]

private theorem lin_span_image_eq {F : Type*} [Field F] {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (e : V ≃ₗ[F] W) (S : Submodule F V) (ι : Type*) (b : ι → V)
    (h : Submodule.span F (Set.range fun i => e (b i)) = S.map e.toLinearMap) :
    Submodule.span F (Set.range b) = S := by
  apply Submodule.map_injective_of_injective e.injective
  rw [Submodule.map_span, ← Set.range_comp]
  exact h

private theorem mulSpec44_eq {M : ℕ} (hM : 0 < M) (u v : List ℕ) (t : Fin 30)
    (hlen8 : (Stage2.reducedMonList 8).length = 30) :
    finOfVec 8 (Stage2.mulV 4 4 (vecOfFin 4 fun i => (u.getD i.1 0 : ZMod M))
      (vecOfFin 4 fun j => (v.getD j.1 0 : ZMod M))) (t.cast hlen8.symm) =
    ((mulSpec44.mulMod M u v).getD t.1 0 : ZMod M) :=
  (mulSpec44.mulMod_eq_mulV mulSpec44_sound hM u v (t.cast hlen8.symm)).symm

private theorem mulSpec62_eq {M : ℕ} (hM : 0 < M) (u v : List ℕ) (t : Fin 30)
    (hlen8 : (Stage2.reducedMonList 8).length = 30) :
    finOfVec 8 (Stage2.mulV 6 2 (vecOfFin 6 fun i => (u.getD i.1 0 : ZMod M))
      (vecOfFin 2 fun j => (v.getD j.1 0 : ZMod M))) (t.cast hlen8.symm) =
    ((mulSpec62.mulMod M u v).getD t.1 0 : ZMod M) :=
  (mulSpec62.mulMod_eq_mulV mulSpec62_sound hM u v (t.cast hlen8.symm)).symm

private theorem mulSpec46_eq {M : ℕ} (hM : 0 < M) (u v : List ℕ) (t : Fin 38)
    (hlen10 : (Stage2.reducedMonList 10).length = 38) :
    finOfVec 10 (Stage2.mulV 4 6 (vecOfFin 4 fun i => (u.getD i.1 0 : ZMod M))
      (vecOfFin 6 fun j => (v.getD j.1 0 : ZMod M))) (t.cast hlen10.symm) =
    ((mulSpec46.mulMod M u v).getD t.1 0 : ZMod M) :=
  (mulSpec46.mulMod_eq_mulV mulSpec46_sound hM u v (t.cast hlen10.symm)).symm

/-- **Main One-Step Khuri-Makdisi Flip Lifting Theorem (`kmFlip_lift_mod5`)**:
Given exact effective degree-8 divisors `Ex, Ey` with `ℤ_[7]`-bases `bx, by_` spanning
`homSpace 4 Ex, homSpace 4 Ey` whose mod-`7^5` reductions match `Bx, By`, and a `KmFlipCert c`
passing `c.check Bx By = true`, there exist exact `Eflip` (`0 ≤`, `deg = 8`), `bflip : Fin 6 → V 4 ℤ_[7]`,
and `f : V 6 ℤ_[7]` (`f_Q7 ≠ 0`) such that:
1. `Eflip = divHom 6 f_Q7 hf - (Ex + Ey)`
2. `bflip` spans `homSpace 4 Eflip` over `ℚ_[7]`
3. `bflip` reduces mod `7^5` to `c.Bflip_5`, and `f` reduces mod `7^5` to `c.fVec5`! -/
theorem kmFlip_lift_mod5
    {Ex Ey : Stage2.Div ℚ_[7]} (hEx_nn : 0 ≤ Ex) (hEy_nn : 0 ≤ Ey)
    (hdegX : Stage2.degDiv Ex = 8) (hdegY : Stage2.degDiv Ey = 8)
    (bx by_ : Fin 6 → Stage2.V 4 ℤ_[7])
    (hbx_span : Submodule.span ℚ_[7] (Set.range fun r => Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) (bx r)) =
      Stage2.homSpace 4 Ex)
    (hby_span : Submodule.span ℚ_[7] (Set.range fun r => Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) (by_ r)) =
      Stage2.homSpace 4 Ey)
    (Bx By : List (List ℕ))
    (hbx5 : ∀ (r : Fin 6) (i : Fin (Stage2.reducedMonList 4).length),
      PadicInt.toZModPow 5 (finOfVec 4 (bx r) i) = ((Bx.getD r.1 []).getD i.1 0 : ZMod (7 ^ 5)))
    (hby5 : ∀ (r : Fin 6) (i : Fin (Stage2.reducedMonList 4).length),
      PadicInt.toZModPow 5 (finOfVec 4 (by_ r) i) = ((By.getD r.1 []).getD i.1 0 : ZMod (7 ^ 5)))
    (c : KmFlipCert) (hchk : c.check Bx By = true) :
    ∃ (Eflip : Stage2.Div ℚ_[7]) (bflip : Fin 6 → Stage2.V 4 ℤ_[7])
      (f : Stage2.V 6 ℤ_[7]) (hf : Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) f ≠ 0),
      0 ≤ Eflip ∧
      Stage2.degDiv Eflip = 8 ∧
      Eflip = Stage2.divHom 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) f) hf - (Ex + Ey) ∧
      Submodule.span ℚ_[7] (Set.range fun r => Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) (bflip r)) =
        Stage2.homSpace 4 Eflip ∧
      (∀ (r : Fin 6) (i : Fin (Stage2.reducedMonList 4).length),
        PadicInt.toZModPow 5 (finOfVec 4 (bflip r) i) = ((c.Bflip_5.getD r.1 []).getD i.1 0 : ZMod (7 ^ 5))) ∧
      (∀ (i : Fin (Stage2.reducedMonList 6).length),
        PadicInt.toZModPow 5 (finOfVec 6 f i) = ((c.fVec5.getD i.1 0 : ℕ) : ZMod (7 ^ 5))) := by
  -- Unpack all boolean assertions from `hchk`
  unfold KmFlipCert.check at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp14_len, hp14_lt⟩, hpart8⟩, hpartU⟩, hpart10⟩, hpartW⟩,
    hr16_len⟩, hr16_lt⟩, hr8_len⟩, hr8_lt⟩, hfC_len⟩, hbody⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hp14_len hp14_lt hr16_len hr16_lt hr8_len hr8_lt hfC_len
  -- Extract the 4 index partitions
  obtain ⟨e8, he8_inl, he8_inr⟩ := exists_equiv_of_checkIndexPartition hpart8
  obtain ⟨eU, heU_inl, heU_inr⟩ := exists_equiv_of_checkIndexPartition hpartU
  obtain ⟨e10, he10_inl, he10_inr⟩ := exists_equiv_of_checkIndexPartition hpart10
  obtain ⟨eW, heW_inl, heW_inr⟩ := exists_equiv_of_checkIndexPartition hpartW
  -- Length equivalences
  have hlen2 : (Stage2.reducedMonList 2).length = 6 := Stage2.length_reducedMonList_2
  have hlen4 : (Stage2.reducedMonList 4).length = 14 := Stage2.length_reducedMonList_4
  have hlen6 : (Stage2.reducedMonList 6).length = 22 := Stage2.length_reducedMonList_6
  have hlen8 : (Stage2.reducedMonList 8).length = 30 := Stage2.length_reducedMonList_8
  have hlen10 : (Stage2.reducedMonList 10).length = 38 := Stage2.length_reducedMonList_10
  -- Unpack the nested conjunctions in `hbody`
  rcases hbody with ⟨hPpiv_id, ⟨⟨hU6_ker_chk, hU6_id_chk⟩, ⟨hAU16_id, ⟨hFpiv_id, ⟨⟨hW_ker_chk, hW_id_chk⟩, hAW8_id⟩⟩⟩⟩⟩
  -- Abbreviations
  let φQ := algebraMap ℤ_[7] ℚ_[7]
  let φ5 : ℤ_[7] →+* ZMod (7 ^ 5) := PadicInt.toZModPow 5
  let φ7 : ℤ_[7] →+* ZMod 7 := PadicInt.toZMod
  let cast57 := ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7)
  let Wx := Stage2.homSpace 4 Ex
  let Wy := Stage2.homSpace 4 Ey
  -- === SUBSTEP 1: 14 products `P : Fin 14 → V 8 ℤ_[7]` span `mulSubspace 4 4 Wx Wy = homSpace 8 (Ex + Ey)` ===
  let pairFin : Fin 14 → Fin 6 × Fin 6 := fun k =>
    let p := c.pairs14.getD k.1 (0, 0)
    have hmem : p ∈ c.pairs14 := by
      have hk : k.1 < c.pairs14.length := by rw [hp14_len]; exact k.2
      simp only [p, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact List.getElem_mem hk
    (⟨p.1, (hp14_lt p hmem).1⟩, ⟨p.2, (hp14_lt p hmem).2⟩)
  let P_vec : Fin 14 → Stage2.V 8 ℤ_[7] := fun k =>
    Stage2.mulV 4 4 (bx (pairFin k).1) (by_ (pairFin k).2)
  let P_fin : Fin 14 → (Fin 30 → ℤ_[7]) := fun k t => finOfVec 8 (P_vec k) (t.cast hlen8.symm)
  let P14_list := c.pairs14.map fun p => mulSpec44.mulMod M5 (Bx.getD p.1 []) (By.getD p.2 [])
  have hP_mod5 : ∀ (k : Fin 14) (t : Fin 30),
      φ5 (P_fin k t) = ((P14_list.getD k.1 []).getD t.1 0 : ZMod (7 ^ 5)) := by
    intro k t
    have hk_len : k.1 < c.pairs14.length := by rw [hp14_len]; exact k.2
    have hlist_k : P14_list.getD k.1 [] =
        mulSpec44.mulMod M5 (Bx.getD (pairFin k).1.1 []) (By.getD (pairFin k).2.1 []) := by
      simp only [P14_list, pairFin, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk_len, Option.map_some, Option.getD_some]
    rw [hlist_k]
    have h1 : Stage2.mapV 4 φ5 (bx (pairFin k).1) =
        vecOfFin 4 fun i => ((Bx.getD (pairFin k).1.1 []).getD i.1 0 : ZMod (7 ^ 5)) := by
      ext m; simp only [Stage2.mapV, vecOfFin]
      simpa only [finOfVec, Equiv.symm_apply_apply] using hbx5 (pairFin k).1 (Stage2.reducedMonEquivFin 4 m)
    have h2 : Stage2.mapV 4 φ5 (by_ (pairFin k).2) =
        vecOfFin 4 fun j => ((By.getD (pairFin k).2.1 []).getD j.1 0 : ZMod (7 ^ 5)) := by
      ext m; simp only [Stage2.mapV, vecOfFin]
      simpa only [finOfVec, Equiv.symm_apply_apply] using hby5 (pairFin k).2 (Stage2.reducedMonEquivFin 4 m)
    change φ5 (finOfVec 8 (Stage2.mulV 4 4 (bx (pairFin k).1) (by_ (pairFin k).2)) (t.cast hlen8.symm)) = _
    rw [mapV_mulV_fin 4 4 φ5, M5_eq_pow, h1, h2]
    exact mulSpec44_eq (M := 7 ^ 5) (by decide) _ _ t hlen8
  let Ppiv : Matrix (Fin 14) (Fin 14) ℤ_[7] := Matrix.of fun r k => P_fin k (e8 (Sum.inl r))
  let Prest : Matrix (Fin 16) (Fin 14) ℤ_[7] := Matrix.of fun s k => P_fin k (e8 (Sum.inr s))
  have hPpiv_5_eq : Ppiv.map φ5 = matOfRows (7 ^ 5) 14 14
      ((List.range 14).map fun r => let col := c.piv8.getD r 0
        (List.range 14).map fun k => (P14_list.getD k []).getD col 0) := by
    ext r k
    simp only [Ppiv, Matrix.map_apply, Matrix.of_apply, matOfRows, hP_mod5, he8_inl r,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.2,
      List.getElem?_range k.2, Option.map_some, Option.getD_some]
  have hPrest_5_eq : Prest.map φ5 = matOfRows (7 ^ 5) 16 14
      ((List.range 16).map fun s => let col := c.rest8.getD s 0
        (List.range 14).map fun k => (P14_list.getD k []).getD col 0) := by
    ext s k
    simp only [Prest, Matrix.map_apply, Matrix.of_apply, matOfRows, hP_mod5, he8_inr s,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range s.2,
      List.getElem?_range k.2, Option.map_some, Option.getD_some]
  have hPpiv_mul5 : Ppiv.map φ5 * matOfRows (7 ^ 5) 14 14 c.invP14_5 = 1 := by
    rw [hPpiv_5_eq]
    exact checkMatMulId_sound (M := 7 ^ 5) _ c.invP14_5 hPpiv_id
  obtain ⟨hPpiv_unit, hPpiv_inv5⟩ := isUnit_det_of_mod5_inv Ppiv (matOfRows (7 ^ 5) 14 14 c.invP14_5) hPpiv_mul5
  -- Annihilator `C8` of `span P_fin`
  let K8_Z7 : Matrix (Fin 16) (Fin 14) ℤ_[7] := Prest * Ppiv⁻¹
  let C8_Z7 : Matrix (Fin 16) (Fin 30) ℤ_[7] := annihilatorMat P_fin e8
  have hC8_def : ∀ s t, C8_Z7 s t = match e8.symm t with
      | Sum.inl r => -K8_Z7 s r
      | Sum.inr s' => if s = s' then 1 else 0 := fun s t => by
    simp only [C8_Z7, annihilatorMat, Matrix.of_apply, K8_Z7, Prest, Ppiv]
    cases e8.symm t <;> simp
  let K8_list := matMulMod M5 16 14 14
    ((List.range 16).map fun s => let col := c.rest8.getD s 0
      (List.range 14).map fun k => (P14_list.getD k []).getD col 0) c.invP14_5
  have hK8_mod5 : K8_Z7.map φ5 = matOfRows (7 ^ 5) 16 14 K8_list := by
    have hinv5' : Ppiv⁻¹.map φ5 = matOfRows (7 ^ 5) 14 14 c.invP14_5 := hPpiv_inv5
    simp only [K8_Z7, Matrix.map_mul, hPrest_5_eq, hinv5']
    exact (matMulMod_sound (M := 7 ^ 5) _ c.invP14_5).symm
  -- Show `span P_Q7 = mulSubspace 4 4 Wx Wy = homSpace 8 (Ex + Ey)`!
  have hP_mem_mul : ∀ k : Fin 14, Stage2.mapV 8 φQ (P_vec k) ∈ Stage2.mulSubspace 4 4 Wx Wy := fun k => by
    rw [Stage2.mapV_mulV 4 4]
    refine Stage2.mulV_mem_mulSubspace ?_ ?_
    · change _ ∈ Stage2.homSpace 4 Ex; rw [← hbx_span]; exact Submodule.subset_span ⟨(pairFin k).1, rfl⟩
    · change _ ∈ Stage2.homSpace 4 Ey; rw [← hby_span]; exact Submodule.subset_span ⟨(pairFin k).2, rfl⟩
  have hmul_le_hom8 : Stage2.mulSubspace 4 4 Wx Wy ≤ Stage2.homSpace 8 (Ex + Ey) := by
    rw [Stage2.mulSubspace_le_iff]
    intro a ha b hb hab
    have ha0 : a ≠ 0 := by rintro rfl; exact hab (by simp)
    have hb0 : b ≠ 0 := by rintro rfl; exact hab (by simp)
    rw [Stage2.divHom_mulV 4 4 a b ha0 hb0 hab]
    exact add_le_add (ha ha0) (hb hb0)
  have hspanP_le_mul : Submodule.span ℚ_[7] (Set.range fun k => Stage2.mapV 8 φQ (P_vec k)) ≤
      Stage2.mulSubspace 4 4 Wx Wy := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hP_mem_mul k
  have hP_li : LinearIndependent ℚ_[7] (fun k : Fin 14 => fun t : Fin 30 => φQ (P_fin k t)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmul0 : Ppiv.map φQ *ᵥ g = 0 := by
      ext r
      have hr := congrFun hg (e8 (Sum.inl r))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
      simp only [Matrix.mulVec, dotProduct, Ppiv, Matrix.map_apply, Matrix.of_apply, mul_comm]
      exact hr
    have hinvq : Ppiv⁻¹.map φQ * Ppiv.map φQ = 1 := by
      have hm := congrArg (Matrix.map · φQ) (Matrix.nonsing_inv_mul Ppiv hPpiv_unit)
      rwa [Matrix.map_mul, Matrix.map_one φQ (map_zero _) (map_one _)] at hm
    have hg0 : g = 0 := by
      calc g = (1 : Matrix (Fin 14) (Fin 14) ℚ_[7]) *ᵥ g := (Matrix.one_mulVec g).symm
        _ = (Ppiv⁻¹.map φQ * Ppiv.map φQ) *ᵥ g := by rw [hinvq]
        _ = Ppiv⁻¹.map φQ *ᵥ (Ppiv.map φQ *ᵥ g) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
    intro k; exact congrFun hg0 k
  have hP_vec_li : LinearIndependent ℚ_[7] (fun k : Fin 14 => Stage2.mapV 8 φQ (P_vec k)) := by
    let eV8 : Stage2.V 8 ℚ_[7] ≃ₗ[ℚ_[7]] (Fin 30 → ℚ_[7]) :=
      (finEquivV 8 ℚ_[7]).trans (LinearEquiv.funCongrLeft ℚ_[7] ℚ_[7] (finCongr hlen8.symm))
    have hcomp : (fun k : Fin 14 => eV8 (Stage2.mapV 8 φQ (P_vec k))) =
        (fun k : Fin 14 => fun t : Fin 30 => φQ (P_fin k t)) := rfl
    rw [← hcomp] at hP_li
    exact hP_li.of_comp eV8.toLinearMap
  have hdim_hom8 : Module.finrank ℚ_[7] (Stage2.homSpace 8 (Ex + Ey)) = 14 := by
    have h8 := Stage2.finrank_homSpace_eq 8 (add_nonneg hEx_nn hEy_nn)
      (by rw [map_add, hdegX, hdegY]; norm_num)
    rw [map_add, hdegX, hdegY] at h8; norm_num at h8; exact h8
  have hspanP_eq_hom8 : Submodule.span ℚ_[7] (Set.range fun k => Stage2.mapV 8 φQ (P_vec k)) =
      Stage2.homSpace 8 (Ex + Ey) :=
    Submodule.eq_of_le_of_finrank_eq (hspanP_le_mul.trans hmul_le_hom8)
      (by rw [finrank_span_eq_card hP_vec_li, Fintype.card_fin, hdim_hom8])
  have hmul_eq_hom8 : Stage2.mulSubspace 4 4 Wx Wy = Stage2.homSpace 8 (Ex + Ey) :=
    le_antisymm hmul_le_hom8 (hspanP_eq_hom8 ▸ hspanP_le_mul)
  -- === SUBSTEP 2: Lift `U6 = kmU6 Wx Wy = homSpace 6 (Ex + Ey)` via `M_U6` ===
  let std2Z7 : Fin 6 → Stage2.V 2 ℤ_[7] := fun q => vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1)
  let std6Z7 : Fin 22 → Stage2.V 6 ℤ_[7] := fun j => vecOfFin 6 (Pi.single (j.cast hlen6.symm) 1)
  let M_U6 : Matrix (Fin 96) (Fin 22) ℤ_[7] := Matrix.of fun row j =>
    let q : Fin 6 := ⟨row.1 / 16, by omega⟩
    let s : Fin 16 := ⟨Nat.mod row.1 16, Nat.mod_lt _ (by decide)⟩
    (C8_Z7 *ᵥ (fun t : Fin 30 => finOfVec 8 (Stage2.mulV 6 2 (std6Z7 j) (std2Z7 q)) (t.cast hlen8.symm))) s
  -- Helper: `(M_U6_R *ᵥ u) (q*16+s) = (C8_R *ᵥ mul(u, std2 q)) s` for any `u : Fin 22 → R`!
  have hMU6_apply : ∀ {R : Type} [CommRing R] (ψ : ℤ_[7] →+* R) (u : Fin 22 → R) (q : Fin 6) (s : Fin 16),
      (M_U6.map ψ *ᵥ u) ⟨q.1 * 16 + s.1, by omega⟩ =
        (C8_Z7.map ψ *ᵥ (fun t : Fin 30 =>
          finOfVec 8 (Stage2.mulV 6 2 (vecOfFin 6 (u ∘ finCongr hlen6))
            (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1))) (t.cast hlen8.symm))) s := by
    intro R _ ψ u q s
    have hq_div : (q.1 * 16 + s.1) / 16 = q.1 := by omega
    have hs_mod : Nat.mod (q.1 * 16 + s.1) 16 = s.1 := nat_add_mul_mod q.1 s.1 16 s.2
    have hu_decomp : vecOfFin 6 (u ∘ finCongr hlen6) =
        ∑ j : Fin 22, u j • Stage2.mapV 6 ψ (std6Z7 j) := by
      ext m
      simp only [vecOfFin, Function.comp_apply, finCongr_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Stage2.mapV, std6Z7, Pi.single_apply]
      have hkr : ∀ j : Fin 22, u j * ψ (if Stage2.reducedMonEquivFin 6 m = j.cast hlen6.symm then 1 else 0) =
          if ((Stage2.reducedMonEquivFin 6 m).cast hlen6) = j then u j else 0 := fun j => by
        by_cases hj : Stage2.reducedMonEquivFin 6 m = j.cast hlen6.symm
        · simp [hj]
        · have hj' : (Stage2.reducedMonEquivFin 6 m).cast hlen6 ≠ j := fun h => hj (Fin.ext (congrArg Fin.val h))
          simp [hj, hj']
      simp_rw [hkr]; simp
    have hstd2_eq : vecOfFin 2 (Pi.single (q.cast hlen2.symm) (1 : R)) = Stage2.mapV 2 ψ (std2Z7 q) := by
      ext m; simp only [vecOfFin, Stage2.mapV, std2Z7, Pi.single_apply]
      by_cases h : Stage2.reducedMonEquivFin 2 m = q.cast hlen2.symm <;> simp [h]
    rw [hu_decomp, hstd2_eq, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_U6, Matrix.of_apply, hq_div, hs_mod,
      map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finOfVec]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmv := mapV_mulV_fin 6 2 ψ (std6Z7 j) (std2Z7 q) (t.cast hlen8.symm)
    simp only [finOfVec] at hmv
    rw [hmv]; ring
  -- Characterize `ker(M_U6_Q7)` = image of `kmU6 Wx Wy` (= `homSpace 6 (Ex + Ey)`!)
  let eV6 : Stage2.V 6 ℚ_[7] ≃ₗ[ℚ_[7]] (Fin 22 → ℚ_[7]) :=
    (finEquivV 6 ℚ_[7]).trans (LinearEquiv.funCongrLeft ℚ_[7] ℚ_[7] (finCongr hlen6.symm))
  have hker_MU6 : LinearMap.ker (M_U6.map φQ).mulVecLin = (Stage2.kmU6 Wx Wy).map eV6.toLinearMap := by
    have hann : LinearMap.ker (C8_Z7.map φQ).mulVecLin =
        Submodule.span ℚ_[7] (Set.range fun j : Fin 14 => fun t : Fin 30 => φQ (P_fin j t)) :=
      annihilator_ker_eq_span P_fin e8 hPpiv_unit
    ext u
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
    constructor
    · intro hu0
      refine ⟨eV6.symm u, ?_, eV6.apply_symm_apply u⟩
      intro q _
      -- Expand `q` in standard basis of `V 2 ℚ_[7]`
      have hq_exp : q = ∑ qi : Fin 6, (finOfVec 2 q (qi.cast hlen2.symm)) •
          vecOfFin 2 (Pi.single (qi.cast hlen2.symm) (1 : ℚ_[7])) := by
        ext m; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecOfFin, finOfVec, Pi.single_apply]
        have : ∀ qi : Fin 6, q ((Stage2.reducedMonEquivFin 2).symm (qi.cast hlen2.symm)) *
            (if Stage2.reducedMonEquivFin 2 m = qi.cast hlen2.symm then 1 else 0) =
            if (Stage2.reducedMonEquivFin 2 m).cast hlen2 = qi then q ((Stage2.reducedMonEquivFin 2).symm (qi.cast hlen2.symm)) else 0 := fun qi => by
          by_cases h : Stage2.reducedMonEquivFin 2 m = qi.cast hlen2.symm
          · simp [h]
          · have h' : (Stage2.reducedMonEquivFin 2 m).cast hlen2 ≠ qi := fun h1 => h (Fin.ext (congrArg Fin.val h1))
            simp [h, h']
        simp_rw [this]; simp
      rw [hq_exp, map_sum]
      refine Submodule.sum_mem _ fun qi _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hC0 : C8_Z7.map φQ *ᵥ (fun t : Fin 30 =>
          finOfVec 8 (Stage2.mulV 6 2 (eV6.symm u) (vecOfFin 2 (Pi.single (qi.cast hlen2.symm) 1)))
            (t.cast hlen8.symm)) = 0 := by
        ext s
        have hrow := congrFun hu0 ⟨qi.1 * 16 + s.1, by omega⟩
        rw [hMU6_apply φQ u qi s] at hrow
        exact hrow
      have hmem_span : (fun t : Fin 30 =>
          finOfVec 8 (Stage2.mulV 6 2 (eV6.symm u) (vecOfFin 2 (Pi.single (qi.cast hlen2.symm) 1)))
            (t.cast hlen8.symm)) ∈
          Submodule.span ℚ_[7] (Set.range fun j : Fin 14 => fun t => φQ (P_fin j t)) := by
        have hker_mem : (fun t : Fin 30 =>
            finOfVec 8 (Stage2.mulV 6 2 (eV6.symm u) (vecOfFin 2 (Pi.single (qi.cast hlen2.symm) 1)))
              (t.cast hlen8.symm)) ∈ LinearMap.ker (C8_Z7.map φQ).mulVecLin := hC0
        rwa [hann] at hker_mem
      rw [hmul_eq_hom8, ← hspanP_eq_hom8]
      -- Pull back from `Fin 30 → ℚ_[7]` to `V 8 ℚ_[7]`
      let eV8 : Stage2.V 8 ℚ_[7] ≃ₗ[ℚ_[7]] (Fin 30 → ℚ_[7]) :=
        (finEquivV 8 ℚ_[7]).trans (LinearEquiv.funCongrLeft ℚ_[7] ℚ_[7] (finCongr hlen8.symm))
      have hmap : Submodule.span ℚ_[7] (Set.range fun j : Fin 14 => fun t => φQ (P_fin j t)) =
          (Submodule.span ℚ_[7] (Set.range fun k => Stage2.mapV 8 φQ (P_vec k))).map eV8.toLinearMap := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [hmap, Submodule.mem_map] at hmem_span
      rcases hmem_span with ⟨v8, hv8, hv8_eq⟩
      have heq8 : Stage2.mulV 6 2 (eV6.symm u) (vecOfFin 2 (Pi.single (qi.cast hlen2.symm) 1)) = v8 :=
        eV8.injective hv8_eq.symm
      rw [heq8]; exact hv8
    · rintro ⟨v, hv, rfl⟩
      ext row
      let q : Fin 6 := ⟨row.1 / 16, by omega⟩
      let s : Fin 16 := ⟨Nat.mod row.1 16, Nat.mod_lt _ (by decide)⟩
      have hrow_eq : row = ⟨q.1 * 16 + s.1, by omega⟩ := Fin.ext (nat_div_add_mod_eq row.1 16).symm
      change (M_U6.map φQ *ᵥ eV6 v) row = 0
      rw [hrow_eq, hMU6_apply φQ (eV6 v) q s]
      have hmem : Stage2.mulV 6 2 v (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1)) ∈
          Submodule.span ℚ_[7] (Set.range fun k => Stage2.mapV 8 φQ (P_vec k)) := by
        rw [hspanP_eq_hom8, ← hmul_eq_hom8]
        exact hv _ Submodule.mem_top
      let eV8 : Stage2.V 8 ℚ_[7] ≃ₗ[ℚ_[7]] (Fin 30 → ℚ_[7]) :=
        (finEquivV 8 ℚ_[7]).trans (LinearEquiv.funCongrLeft ℚ_[7] ℚ_[7] (finCongr hlen8.symm))
      have hmem_fin : eV8 (Stage2.mulV 6 2 v (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1))) ∈
          Submodule.span ℚ_[7] (Set.range fun j : Fin 14 => fun t => φQ (P_fin j t)) := by
        have hmap : Submodule.span ℚ_[7] (Set.range fun j : Fin 14 => fun t => φQ (P_fin j t)) =
            (Submodule.span ℚ_[7] (Set.range fun k => Stage2.mapV 8 φQ (P_vec k))).map eV8.toLinearMap := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
        rw [hmap]; exact Submodule.mem_map_of_mem hmem
      rw [← hann] at hmem_fin
      have hv_back : vecOfFin 6 (eV6 v ∘ finCongr hlen6) = v := eV6.symm_apply_apply v
      rw [hv_back]
      exact congrFun hmem_fin s
  have hhom6_le_kmU6 : Stage2.homSpace 6 (Ex + Ey) ≤ Stage2.kmU6 Wx Wy := by
    intro u hu q _
    rw [hmul_eq_hom8]
    intro hne
    have hu0 : u ≠ 0 := by rintro rfl; exact hne (by simp)
    have hq0 : q ≠ 0 := by rintro rfl; exact hne (by simp)
    rw [Stage2.divHom_mulV 6 2 u q hu0 hq0 hne]
    exact le_add_of_le_of_nonneg (hu hu0) (Stage2.divHom_nonneg 2 q hq0)
  have hdim_U6 : 6 ≤ Module.finrank ℚ_[7] (LinearMap.ker (M_U6.map φQ).mulVecLin) := by
    rw [hker_MU6, LinearEquiv.finrank_map_eq]
    have h6 := Stage2.finrank_homSpace_eq 6 (add_nonneg hEx_nn hEy_nn)
      (by rw [map_add, hdegX, hdegY]; norm_num)
    rw [map_add, hdegX, hdegY] at h6; norm_num at h6
    have hle := Submodule.finrank_mono hhom6_le_kmU6
    omega
  -- Check `M_U6_7` submatrix invertible mod 7
  let pivR16 : Fin 16 → Fin 96 := fun i =>
    ⟨c.rows16.getD i.1 0, hr16_lt _ (by
      have hi : i.1 < c.rows16.length := by rw [hr16_len]; exact i.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi)⟩
  have hAU16_eq : (M_U6.submatrix pivR16 (eU ∘ Sum.inl)).map φ7 =
      matOfRows 7 16 16
        (let K8_7 := K8_list.map fun row => row.map fun x => Nat.mod x 7
         let cols62 := (List.range 6).map fun q =>
           (List.range 16).map fun jIdx =>
             mulSpec62.mulMod 7 (stdBasisList 22 (c.pivU16.getD jIdx 0)) (stdBasisList 6 q)
         (List.range 16).map fun iIdx =>
           let rowId := c.rows16.getD iIdx 0
           let q := Nat.div rowId 16
           let s := Nat.mod rowId 16
           let rowK := K8_7.getD s []
           let colsQ := cols62.getD q []
           (List.range 16).map fun jIdx =>
             let v := colsQ.getD jIdx []
             let lhs := v.getD (c.rest8.getD s 0) 0
             let rhs := Nat.mod ((List.range 14).foldl
               (fun acc r => acc + rowK.getD r 0 * v.getD (c.piv8.getD r 0) 0) 0) 7
             Nat.mod (lhs + 7 - rhs) 7) := by
    ext iIdx jIdx
    set rowId := c.rows16.getD iIdx.1 0
    have hrowId_lt : rowId < 96 := (pivR16 iIdx).2
    let q : Fin 6 := ⟨rowId / 16, by omega⟩
    let s : Fin 16 := ⟨Nat.mod rowId 16, Nat.mod_lt _ (by decide)⟩
    have hrow_eq : pivR16 iIdx = ⟨q.1 * 16 + s.1, by omega⟩ := Fin.ext (nat_div_add_mod_eq rowId 16).symm
    have hlhs : (M_U6.submatrix pivR16 (eU ∘ Sum.inl)).map φ7 iIdx jIdx =
        (C8_Z7.map φ7 *ᵥ (fun t : Fin 30 =>
          finOfVec 8 (Stage2.mulV 6 2 (vecOfFin 6 (Pi.single ((eU (Sum.inl jIdx)).cast hlen6.symm) 1))
            (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1))) (t.cast hlen8.symm))) s := by
      have h1 : (M_U6.submatrix pivR16 (eU ∘ Sum.inl)).map φ7 iIdx jIdx =
          (M_U6.map φ7 *ᵥ Pi.single (eU (Sum.inl jIdx)) (1 : ZMod 7)) (pivR16 iIdx) := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h1, hrow_eq, hMU6_apply φ7 _ q s]
      congr 2
    rw [hlhs]
    -- Expand `C8_Z7.map φ7 *ᵥ v` via `e8`
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [← Equiv.sum_comp e8, Fintype.sum_sum_type]
    have hv_eq : ∀ t : Fin 30,
        finOfVec 8 (Stage2.mulV 6 2 (vecOfFin 6 (Pi.single ((eU (Sum.inl jIdx)).cast hlen6.symm) (1 : ZMod 7)))
          (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1))) (t.cast hlen8.symm) =
        ((mulSpec62.mulMod 7 (stdBasisList 22 (c.pivU16.getD jIdx.1 0)) (stdBasisList 6 q.1)).getD t.1 0 : ZMod 7) := by
      intro t
      have h1 : vecOfFin 6 (Pi.single ((eU (Sum.inl jIdx)).cast hlen6.symm) (1 : ZMod 7)) =
          vecOfFin 6 fun i => ((stdBasisList 22 (c.pivU16.getD jIdx.1 0)).getD i.1 0 : ZMod 7) := by
        rw [← heU_inl jIdx]
        exact (vecOfFin_stdBasis (M := 7) ((eU (Sum.inl jIdx)).cast hlen6.symm)).symm
      have h2 : vecOfFin 2 (Pi.single (q.cast hlen2.symm) (1 : ZMod 7)) =
          vecOfFin 2 fun j => ((stdBasisList 6 q.1).getD j.1 0 : ZMod 7) :=
        (vecOfFin_stdBasis (M := 7) (q.cast hlen2.symm)).symm
      rw [h1, h2]
      exact mulSpec62_eq (M := 7) (by decide) _ _ t hlen8
    have hK8_7 : ∀ (s' : Fin 16) (r : Fin 14),
        φ7 (K8_Z7 s' r) = ((K8_list.getD s'.1 []).getD r.1 0 : ZMod 7) := fun s' r => by
      rw [← cast57_toZModPow5]
      have h5 := congrFun (congrFun hK8_mod5 s') r
      simp only [Matrix.map_apply, matOfRows, Matrix.of_apply] at h5
      rw [h5, map_natCast]
    have hsum_inl : (∑ r : Fin 14, φ7 (C8_Z7 s (e8 (Sum.inl r))) *
        finOfVec 8 (Stage2.mulV 6 2 (vecOfFin 6 (Pi.single ((eU (Sum.inl jIdx)).cast hlen6.symm) 1))
          (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1))) ((e8 (Sum.inl r)).cast hlen8.symm)) =
        -(∑ r : Fin 14, ((K8_list.getD s.1 []).getD r.1 0 : ZMod 7) *
          ((mulSpec62.mulMod 7 (stdBasisList 22 (c.pivU16.getD jIdx.1 0)) (stdBasisList 6 q.1)).getD
            (c.piv8.getD r.1 0) 0 : ZMod 7)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [hC8_def, Equiv.symm_apply_apply, map_neg, neg_mul, hK8_7, hv_eq, he8_inl r]
    have hsum_inr : (∑ s' : Fin 16, φ7 (C8_Z7 s (e8 (Sum.inr s'))) *
        finOfVec 8 (Stage2.mulV 6 2 (vecOfFin 6 (Pi.single ((eU (Sum.inl jIdx)).cast hlen6.symm) 1))
          (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1))) ((e8 (Sum.inr s')).cast hlen8.symm)) =
        ((mulSpec62.mulMod 7 (stdBasisList 22 (c.pivU16.getD jIdx.1 0)) (stdBasisList 6 q.1)).getD
          (c.rest8.getD s.1 0) 0 : ZMod 7) := by
      have hterm : ∀ s' : Fin 16, φ7 (C8_Z7 s (e8 (Sum.inr s'))) *
          finOfVec 8 (Stage2.mulV 6 2 (vecOfFin 6 (Pi.single ((eU (Sum.inl jIdx)).cast hlen6.symm) 1))
            (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1))) ((e8 (Sum.inr s')).cast hlen8.symm) =
          if s = s' then
            ((mulSpec62.mulMod 7 (stdBasisList 22 (c.pivU16.getD jIdx.1 0)) (stdBasisList 6 q.1)).getD
              (c.rest8.getD s'.1 0) 0 : ZMod 7) else 0 := fun s' => by
        simp only [hC8_def, Equiv.symm_apply_apply]
        by_cases hss : s = s'
        · simp [hss, hv_eq, he8_inr s']
        · simp [hss]
      simp_rw [hterm]; simp
    rw [hsum_inl, hsum_inr]
    -- Match RHS of `matOfRows`!
    have hK8_len : K8_list.length = 16 := by simp [K8_list, matMulMod]
    have hK8_row_len : ∀ s' : Fin 16, (K8_list.getD s'.1 []).length = 14 := fun s' => by
      simp [K8_list, matMulMod, List.getD_eq_getElem?_getD, List.getElem?_map]
    have hK8_7_get : ∀ r : Fin 14,
        ((K8_list.map fun row => row.map fun x => Nat.mod x 7).getD s.1 []).getD r.1 0 =
        Nat.mod ((K8_list.getD s.1 []).getD r.1 0) 7 := fun r => by
      have hs' : s.1 < K8_list.length := by rw [hK8_len]; exact s.2
      have hr' : r.1 < (K8_list.getD s.1 []).length := by rw [hK8_row_len s]; exact r.2
      have hget : K8_list.getD s.1 [] = K8_list[s.1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs', Option.getD_some]
      conv_lhs =>
        rw [List.getD_eq_getElem?_getD]
        arg 1; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hs',
          Option.map_some, Option.getD_some, ← hget]
      rw [List.getElem?_map, List.getElem?_eq_getElem hr', Option.map_some, Option.getD_some]
      conv_rhs =>
        arg 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
    have hrhs_unfold :
        matOfRows 7 16 16
          (let K8_7 := K8_list.map fun row => row.map fun x => Nat.mod x 7
           let cols62 := (List.range 6).map fun q' =>
             (List.range 16).map fun j' =>
               mulSpec62.mulMod 7 (stdBasisList 22 (c.pivU16.getD j' 0)) (stdBasisList 6 q')
           (List.range 16).map fun i' =>
             let rowId' := c.rows16.getD i' 0
             let q' := Nat.div rowId' 16
             let s' := Nat.mod rowId' 16
             let rowK := K8_7.getD s' []
             let colsQ := cols62.getD q' []
             (List.range 16).map fun j' =>
               let v := colsQ.getD j' []
               let lhs := v.getD (c.rest8.getD s' 0) 0
               let rhs := Nat.mod ((List.range 14).foldl
                 (fun acc r => acc + rowK.getD r 0 * v.getD (c.piv8.getD r 0) 0) 0) 7
               Nat.mod (lhs + 7 - rhs) 7) iIdx jIdx =
        ((Nat.mod ((mulSpec62.mulMod 7 (stdBasisList 22 (c.pivU16.getD jIdx.1 0)) (stdBasisList 6 q.1)).getD
            (c.rest8.getD s.1 0) 0 + 7 -
          Nat.mod ((List.range 14).foldl (fun acc r =>
            acc + ((K8_list.map fun row => row.map fun x => Nat.mod x 7).getD s.1 []).getD r 0 *
              (mulSpec62.mulMod 7 (stdBasisList 22 (c.pivU16.getD jIdx.1 0)) (stdBasisList 6 q.1)).getD
                (c.piv8.getD r 0) 0) 0) 7) 7 : ℕ) : ZMod 7) := by
      have hq_val : Nat.div rowId 16 = q.1 := rfl
      have hs_val : Nat.mod rowId 16 = s.1 := rfl
      simp only [matOfRows, Matrix.of_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range iIdx.2, List.getElem?_range jIdx.2, Option.map_some, Option.getD_some]
      simp only [show c.rows16[iIdx.1]?.getD 0 = rowId from rfl, hq_val, hs_val,
        List.getElem?_map, List.getElem?_range q.2, List.getElem?_range jIdx.2,
        Option.map_some, Option.getD_some]
    rw [hrhs_unfold, natCast_natMod_zmod]
    set rhsN := Nat.mod ((List.range 14).foldl (fun acc r =>
      acc + ((K8_list.map fun row => row.map fun x => Nat.mod x 7).getD s.1 []).getD r 0 *
        (mulSpec62.mulMod 7 (stdBasisList 22 (c.pivU16.getD jIdx.1 0)) (stdBasisList 6 q.1)).getD
          (c.piv8.getD r 0) 0) 0) 7
    have hrhs_le : rhsN ≤ 7 := le_of_lt (Nat.mod_lt _ (by decide))
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    have hrhs_eq : (rhsN : ZMod 7) = ∑ r : Fin 14, ((K8_list.getD s.1 []).getD r.1 0 : ZMod 7) *
        ((mulSpec62.mulMod 7 (stdBasisList 22 (c.pivU16.getD jIdx.1 0)) (stdBasisList 6 q.1)).getD
          (c.piv8.getD r.1 0) 0 : ZMod 7) := by
      simp only [rhsN, natCast_natMod_zmod, foldl_range_natCast]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.cast_mul, hK8_7_get r, natCast_natMod_zmod]
    rw [hrhs_eq]; ring
  have hAU16_unit : IsUnit (M_U6.submatrix pivR16 (eU ∘ Sum.inl)).det :=
    isUnit_det_of_mod7_inv _ (matOfRows 7 16 16 c.invU16_7)
      (by rw [hAU16_eq]; exact checkMatMulId_sound _ _ hAU16_id)
  -- Check `M_U6_5 *ᵥ U6_cert a = 0` and `U6_cert` is `I_6` on `freeU6`
  let U6_cert : Fin 6 → (Fin 22 → ZMod (7 ^ 5)) := fun a j =>
    ((c.U6_5.getD a.1 []).getD j.1 0 : ZMod (7 ^ 5))
  have hU6_ker5 : ∀ a : Fin 6, M_U6.map φ5 *ᵥ U6_cert a = 0 := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hU6_ker_chk
    intro a; ext row
    let q : Fin 6 := ⟨row.1 / 16, by omega⟩
    let s : Fin 16 := ⟨Nat.mod row.1 16, Nat.mod_lt _ (by decide)⟩
    have hrow_eq : row = ⟨q.1 * 16 + s.1, by omega⟩ := Fin.ext (nat_div_add_mod_eq row.1 16).symm
    rw [hrow_eq, hMU6_apply φ5 (U6_cert a) q s]
    have hchk_aqs := hU6_ker_chk a.1 a.2 q.1 q.2 s.1 s.2
    have hv_eq : ∀ t : Fin 30,
        finOfVec 8 (Stage2.mulV 6 2 (vecOfFin 6 (U6_cert a ∘ finCongr hlen6))
          (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1))) (t.cast hlen8.symm) =
        ((mulSpec62.mulMod M5 (c.U6_5.getD a.1 []) (stdBasisList 6 q.1)).getD t.1 0 : ZMod (7 ^ 5)) := fun t => by
      have h1 : vecOfFin 6 (U6_cert a ∘ finCongr hlen6) =
          vecOfFin 6 fun i => ((c.U6_5.getD a.1 []).getD i.1 0 : ZMod (7 ^ 5)) := by
        ext m; simp [vecOfFin, U6_cert]
      have h2 : vecOfFin 2 (Pi.single (q.cast hlen2.symm) (1 : ZMod (7 ^ 5))) =
          vecOfFin 2 fun j => ((stdBasisList 6 q.1).getD j.1 0 : ZMod (7 ^ 5)) :=
        (vecOfFin_stdBasis (M := 7 ^ 5) (q.cast hlen2.symm)).symm
      rw [M5_eq_pow, h1, h2]
      exact mulSpec62_eq (M := 7 ^ 5) (by decide) _ _ t hlen8
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← Equiv.sum_comp e8, Fintype.sum_sum_type]
    have hK8_5 : ∀ (r : Fin 14), φ5 (K8_Z7 s r) = ((K8_list.getD s.1 []).getD r.1 0 : ZMod (7 ^ 5)) := fun r => by
      have h5 := congrFun (congrFun hK8_mod5 s) r
      simpa only [Matrix.map_apply, matOfRows, Matrix.of_apply] using h5
    have h1 : (∑ r : Fin 14, φ5 (C8_Z7 s (e8 (Sum.inl r))) *
        finOfVec 8 (Stage2.mulV 6 2 (vecOfFin 6 (U6_cert a ∘ finCongr hlen6))
          (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1))) ((e8 (Sum.inl r)).cast hlen8.symm)) =
        -(∑ r : Fin 14, ((K8_list.getD s.1 []).getD r.1 0 : ZMod (7 ^ 5)) *
          ((mulSpec62.mulMod M5 (c.U6_5.getD a.1 []) (stdBasisList 6 q.1)).getD
            (c.piv8.getD r.1 0) 0 : ZMod (7 ^ 5))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [hC8_def, Equiv.symm_apply_apply, map_neg, neg_mul, hK8_5, hv_eq, he8_inl r]
    have h2 : (∑ s' : Fin 16, φ5 (C8_Z7 s (e8 (Sum.inr s'))) *
        finOfVec 8 (Stage2.mulV 6 2 (vecOfFin 6 (U6_cert a ∘ finCongr hlen6))
          (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1))) ((e8 (Sum.inr s')).cast hlen8.symm)) =
        ((mulSpec62.mulMod M5 (c.U6_5.getD a.1 []) (stdBasisList 6 q.1)).getD
          (c.rest8.getD s.1 0) 0 : ZMod (7 ^ 5)) := by
      have hterm : ∀ s' : Fin 16, φ5 (C8_Z7 s (e8 (Sum.inr s'))) *
          finOfVec 8 (Stage2.mulV 6 2 (vecOfFin 6 (U6_cert a ∘ finCongr hlen6))
            (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1))) ((e8 (Sum.inr s')).cast hlen8.symm) =
          if s = s' then ((mulSpec62.mulMod M5 (c.U6_5.getD a.1 []) (stdBasisList 6 q.1)).getD
            (c.rest8.getD s'.1 0) 0 : ZMod (7 ^ 5)) else 0 := fun s' => by
        simp only [hC8_def, Equiv.symm_apply_apply]
        by_cases hss : s = s'
        · simp [hss, hv_eq, he8_inr s']
        · simp [hss]
      simp_rw [hterm]; simp
    rw [h1, h2]
    have hcast := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hchk_aqs
    change ((Nat.mod ((mulSpec62.mulMod M5 (c.U6_5.getD a.1 []) (stdBasisList 6 q.1)).getD (c.rest8.getD s.1 0) 0) M5 : ℕ) : ZMod (7 ^ 5)) =
      ((Nat.mod ((List.range 14).foldl (fun acc r =>
        acc + (K8_list.getD s.1 []).getD r 0 *
          (mulSpec62.mulMod M5 (c.U6_5.getD a.1 []) (stdBasisList 6 q.1)).getD (c.piv8.getD r 0) 0) 0) M5 : ℕ) : ZMod (7 ^ 5)) at hcast
    have hmod5 : ∀ x : ℕ, ((Nat.mod x M5 : ℕ) : ZMod (7 ^ 5)) = (x : ZMod (7 ^ 5)) := fun x => by
      rw [M5_eq_pow, natCast_natMod_zmod]
    rw [hmod5, hmod5, foldl_range_natCast] at hcast
    simp only [Nat.cast_mul] at hcast
    rw [hcast, neg_add_cancel]
  have hU6_id5 : ∀ a b : Fin 6, U6_cert a (eU (Sum.inr b)) = if a = b then 1 else 0 := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hU6_id_chk
    intro a b
    have hab := hU6_id_chk a.1 a.2 b.1 b.2
    have hcast := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hab
    rw [M5_eq_pow, natCast_natMod_zmod] at hcast
    simp only [U6_cert, heU_inr b]
    rw [hcast]
    by_cases h : a = b
    · subst h; simp
    · have hne : a.1 ≠ b.1 := fun h1 => h (Fin.ext h1)
      simp [h, hne]
  -- LIFT `U6`!
  obtain ⟨u6_fin, hu6_ker, hu6_mod5, hu6_span⟩ :=
    span_ker_lift_mod5 M_U6 pivR16 eU hAU16_unit hdim_U6 U6_cert hU6_ker5 hU6_id5
  let u6 : Fin 6 → Stage2.V 6 ℤ_[7] := fun a => vecOfFin 6 (u6_fin a ∘ finCongr hlen6)
  have hu6_span_V : Submodule.span ℚ_[7] (Set.range fun a => Stage2.mapV 6 φQ (u6 a)) = Stage2.kmU6 Wx Wy := by
    apply lin_span_image_eq eV6 (Stage2.kmU6 Wx Wy) (Fin 6) (fun a => Stage2.mapV 6 φQ (u6 a))
    rw [← hker_MU6]
    have heq : (fun a => eV6 (Stage2.mapV 6 φQ (u6 a))) = fun a t => φQ (u6_fin a t) := by
      funext a t
      change finOfVec 6 (Stage2.mapV 6 φQ (u6 a)) (t.cast hlen6.symm) = φQ (u6_fin a t)
      simp [u6, Stage2.mapV, finOfVec, vecOfFin]
    rw [heq]; exact hu6_span
  -- Form exact `f = ∑ a, fCoeffs[a] • u6 a ∈ V 6 ℤ_[7]`!
  let f : Stage2.V 6 ℤ_[7] := ∑ a : Fin 6, (c.fCoeffs.getD a.1 0 : ℤ_[7]) • u6 a
  have hf_mod5 : ∀ i : Fin 22, φ5 (finOfVec 6 f (i.cast hlen6.symm)) = (c.fVec5.getD i.1 0 : ZMod (7 ^ 5)) := by
    intro i
    simp only [f, finOfVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_natCast]
    have hlin := linCombMod_getD_zmod (M := 7 ^ 5) (n := 22) c.fCoeffs c.U6_5 i
    rw [KmFlipCert.fVec5, M5_eq_pow, hlin]
    exact Fintype.sum_equiv (finCongr hfC_len.symm) _ _ fun a => by
      congr 1
      have h1 := hu6_mod5 a i
      have hi_cast : (i.cast hlen6.symm).cast hlen6 = i := Fin.ext rfl
      simpa only [u6, vecOfFin, Function.comp_apply, Equiv.apply_symm_apply, finCongr_apply,
        hi_cast, Fin.val_cast, U6_cert] using h1
  have hf_mem_kmU6 : Stage2.mapV 6 φQ f ∈ Stage2.kmU6 Wx Wy := by
    rw [← hu6_span_V]
    have hfQ : Stage2.mapV 6 φQ f = ∑ a : Fin 6, (c.fCoeffs.getD a.1 0 : ℚ_[7]) • Stage2.mapV 6 φQ (u6 a) := by
      ext m; simp [f, Stage2.mapV, Finset.sum_apply, map_sum]
    rw [hfQ]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  -- === SUBSTEP 3: `F14 = mul(std4 k, f)` spans `principalMulRight 4 6 f` and has annihilator `C10` ===
  let std4Z7 : Fin 14 → Stage2.V 4 ℤ_[7] := fun k => vecOfFin 4 (Pi.single (k.cast hlen4.symm) 1)
  let F_vec : Fin 14 → Stage2.V 10 ℤ_[7] := fun k => Stage2.mulV 4 6 (std4Z7 k) f
  let F_fin : Fin 14 → (Fin 38 → ℤ_[7]) := fun k t => finOfVec 10 (F_vec k) (t.cast hlen10.symm)
  let F14_list := (List.range 14).map fun k => mulSpec46.mulMod M5 (stdBasisList 14 k) c.fVec5
  have hF_mod5 : ∀ (k : Fin 14) (t : Fin 38),
      φ5 (F_fin k t) = ((F14_list.getD k.1 []).getD t.1 0 : ZMod (7 ^ 5)) := by
    intro k t
    have hlist_k : F14_list.getD k.1 [] = mulSpec46.mulMod M5 (stdBasisList 14 k.1) c.fVec5 := by
      simp only [F14_list, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.2,
        Option.map_some, Option.getD_some]
    rw [hlist_k]
    have h1 : Stage2.mapV 4 φ5 (std4Z7 k) =
        vecOfFin 4 fun i => ((stdBasisList 14 k.1).getD i.1 0 : ZMod (7 ^ 5)) := by
      ext m; simp only [Stage2.mapV, std4Z7, vecOfFin, Pi.single_apply,
        stdBasisList_getD 14 k.1 (Stage2.reducedMonEquivFin 4 m).1 (by rw [← hlen4]; exact (Stage2.reducedMonEquivFin 4 m).2)]
      by_cases hm : Stage2.reducedMonEquivFin 4 m = k.cast hlen4.symm
      · simp [hm]
      · have hm1 : (Stage2.reducedMonEquivFin 4 m).1 ≠ k.1 := fun h => hm (Fin.ext h)
        simp [hm, hm1]
    have h2 : Stage2.mapV 6 φ5 f = vecOfFin 6 fun j => (c.fVec5.getD j.1 0 : ZMod (7 ^ 5)) := by
      ext m; simp only [Stage2.mapV, vecOfFin]
      have := hf_mod5 ((Stage2.reducedMonEquivFin 6 m).cast hlen6)
      have hm_cast : ((Stage2.reducedMonEquivFin 6 m).cast hlen6).cast hlen6.symm = Stage2.reducedMonEquivFin 6 m :=
        Fin.ext rfl
      simpa only [finOfVec, hm_cast, Fin.val_cast, Equiv.symm_apply_apply] using this
    change φ5 (finOfVec 10 (Stage2.mulV 4 6 (std4Z7 k) f) (t.cast hlen10.symm)) = _
    rw [mapV_mulV_fin 4 6 φ5, M5_eq_pow, h1, h2]
    exact mulSpec46_eq (M := 7 ^ 5) (by decide) _ _ t hlen10
  let Fpiv : Matrix (Fin 14) (Fin 14) ℤ_[7] := Matrix.of fun r k => F_fin k (e10 (Sum.inl r))
  let Frest : Matrix (Fin 24) (Fin 14) ℤ_[7] := Matrix.of fun s k => F_fin k (e10 (Sum.inr s))
  have hFpiv_5_eq : Fpiv.map φ5 = matOfRows (7 ^ 5) 14 14
      ((List.range 14).map fun r => let col := c.piv10.getD r 0
        (List.range 14).map fun k => (F14_list.getD k []).getD col 0) := by
    ext r k
    simp only [Fpiv, Matrix.map_apply, Matrix.of_apply, matOfRows, hF_mod5, he10_inl r,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.2,
      List.getElem?_range k.2, Option.map_some, Option.getD_some]
  have hFrest_5_eq : Frest.map φ5 = matOfRows (7 ^ 5) 24 14
      ((List.range 24).map fun s => let col := c.rest10.getD s 0
        (List.range 14).map fun k => (F14_list.getD k []).getD col 0) := by
    ext s k
    simp only [Frest, Matrix.map_apply, Matrix.of_apply, matOfRows, hF_mod5, he10_inr s,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range s.2,
      List.getElem?_range k.2, Option.map_some, Option.getD_some]
  have hFpiv_mul5 : Fpiv.map φ5 * matOfRows (7 ^ 5) 14 14 c.invF14_5 = 1 := by
    rw [hFpiv_5_eq]
    exact checkMatMulId_sound (M := 7 ^ 5) _ c.invF14_5 hFpiv_id
  obtain ⟨hFpiv_unit, hFpiv_inv5⟩ := isUnit_det_of_mod5_inv Fpiv (matOfRows (7 ^ 5) 14 14 c.invF14_5) hFpiv_mul5
  have hf_ne : Stage2.mapV 6 φQ f ≠ 0 := by
    intro hf0
    have hF0 : Fpiv.map φQ = 0 := by
      ext r k
      simp only [Fpiv, Matrix.map_apply, Matrix.of_apply, F_fin, F_vec, Matrix.zero_apply]
      rw [mapV_mulV_fin 4 6 φQ, hf0, map_zero]; rfl
    have hdet0 : φQ Fpiv.det = 0 := by
      rw [RingHom.map_det]
      change (Fpiv.map φQ).det = 0
      rw [hF0, Matrix.det_zero]
    have huq : IsUnit (φQ Fpiv.det) := hFpiv_unit.map φQ
    rw [hdet0] at huq
    exact not_isUnit_zero huq
  -- Apply `Stage2.kmFlip_pic0` + `homSpace_Eflip_le_kmFlip`!
  set Eflip := Stage2.divHom 6 (Stage2.mapV 6 φQ f) hf_ne - (Ex + Ey)
  have hflip_res := Stage2.kmFlip_pic0 (le_refl Wx) (le_refl Wy) hdegX hdegY hf_mem_kmU6 hf_ne
  have hEflip_nn : 0 ≤ Eflip := hflip_res.1
  have hEflip_deg : Stage2.degDiv Eflip = 8 := hflip_res.2.1
  have hhom4_le_kmFlip : Stage2.homSpace 4 Eflip ≤ Stage2.kmFlip Wx Wy (Stage2.mapV 6 φQ f) :=
    homSpace_Eflip_le_kmFlip (le_refl Wx) (le_refl Wy) hf_ne
  -- Annihilator `C10` of `principalMulRight 4 6 f_Q7`
  let K10_Z7 : Matrix (Fin 24) (Fin 14) ℤ_[7] := Frest * Fpiv⁻¹
  let C10_Z7 : Matrix (Fin 24) (Fin 38) ℤ_[7] := annihilatorMat F_fin e10
  have hC10_def : ∀ s t, C10_Z7 s t = match e10.symm t with
      | Sum.inl k => -K10_Z7 s k
      | Sum.inr s' => if s = s' then 1 else 0 := fun s t => by
    simp only [C10_Z7, annihilatorMat, Matrix.of_apply, K10_Z7, Frest, Fpiv]
    cases e10.symm t <;> simp
  let K10_list := matMulMod M5 24 14 14
    ((List.range 24).map fun s => let col := c.rest10.getD s 0
      (List.range 14).map fun k => (F14_list.getD k []).getD col 0) c.invF14_5
  have hK10_mod5 : K10_Z7.map φ5 = matOfRows (7 ^ 5) 24 14 K10_list := by
    have hinv5' : Fpiv⁻¹.map φ5 = matOfRows (7 ^ 5) 14 14 c.invF14_5 := hFpiv_inv5
    simp only [K10_Z7, Matrix.map_mul, hFrest_5_eq, hinv5']
    exact (matMulMod_sound (M := 7 ^ 5) _ c.invF14_5).symm
  -- === SUBSTEP 4: Lift `Wflip = kmFlip Wx Wy f = homSpace 4 Eflip` via `M_W` ===
  let M_W : Matrix (Fin 144) (Fin 14) ℤ_[7] := Matrix.of fun row j =>
    let a : Fin 6 := ⟨row.1 / 24, by omega⟩
    let s : Fin 24 := ⟨Nat.mod row.1 24, Nat.mod_lt _ (by decide)⟩
    (C10_Z7 *ᵥ (fun t : Fin 38 => finOfVec 10 (Stage2.mulV 4 6 (std4Z7 j) (u6 a)) (t.cast hlen10.symm))) s
  have hMW_apply : ∀ {R : Type} [CommRing R] (ψ : ℤ_[7] →+* R) (w : Fin 14 → R) (a : Fin 6) (s : Fin 24),
      (M_W.map ψ *ᵥ w) ⟨a.1 * 24 + s.1, by omega⟩ =
        (C10_Z7.map ψ *ᵥ (fun t : Fin 38 =>
          finOfVec 10 (Stage2.mulV 4 6 (vecOfFin 4 (w ∘ finCongr hlen4))
            (Stage2.mapV 6 ψ (u6 a))) (t.cast hlen10.symm))) s := by
    intro R _ ψ w a s
    have ha_div : (a.1 * 24 + s.1) / 24 = a.1 := by omega
    have hs_mod : Nat.mod (a.1 * 24 + s.1) 24 = s.1 := nat_add_mul_mod a.1 s.1 24 s.2
    have hw_decomp : vecOfFin 4 (w ∘ finCongr hlen4) =
        ∑ j : Fin 14, w j • Stage2.mapV 4 ψ (std4Z7 j) := by
      ext m
      simp only [vecOfFin, Function.comp_apply, finCongr_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Stage2.mapV, std4Z7, Pi.single_apply]
      have hkr : ∀ j : Fin 14, w j * ψ (if Stage2.reducedMonEquivFin 4 m = j.cast hlen4.symm then 1 else 0) =
          if ((Stage2.reducedMonEquivFin 4 m).cast hlen4) = j then w j else 0 := fun j => by
        by_cases hj : Stage2.reducedMonEquivFin 4 m = j.cast hlen4.symm
        · simp [hj]
        · have hj' : (Stage2.reducedMonEquivFin 4 m).cast hlen4 ≠ j := fun h => hj (Fin.ext (congrArg Fin.val h))
          simp [hj, hj']
      simp_rw [hkr]; simp
    rw [hw_decomp, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_W, Matrix.of_apply, ha_div, hs_mod,
      map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finOfVec]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmv := mapV_mulV_fin 4 6 ψ (std4Z7 j) (u6 a) (t.cast hlen10.symm)
    simp only [finOfVec] at hmv
    rw [hmv]; ring
  let eV4 : Stage2.V 4 ℚ_[7] ≃ₗ[ℚ_[7]] (Fin 14 → ℚ_[7]) :=
    (finEquivV 4 ℚ_[7]).trans (LinearEquiv.funCongrLeft ℚ_[7] ℚ_[7] (finCongr hlen4.symm))
  have hker_MW : LinearMap.ker (M_W.map φQ).mulVecLin =
      (Stage2.kmFlip Wx Wy (Stage2.mapV 6 φQ f)).map eV4.toLinearMap := by
    have hann10 : LinearMap.ker (C10_Z7.map φQ).mulVecLin =
        Submodule.span ℚ_[7] (Set.range fun k : Fin 14 => fun t : Fin 38 => φQ (F_fin k t)) :=
      annihilator_ker_eq_span F_fin e10 hFpiv_unit
    let eV10 : Stage2.V 10 ℚ_[7] ≃ₗ[ℚ_[7]] (Fin 38 → ℚ_[7]) :=
      (finEquivV 10 ℚ_[7]).trans (LinearEquiv.funCongrLeft ℚ_[7] ℚ_[7] (finCongr hlen10.symm))
    have hspanF_eq_princ : Submodule.span ℚ_[7] (Set.range fun k : Fin 14 => fun t : Fin 38 => φQ (F_fin k t)) =
        (Stage2.principalMulRight 4 6 (Stage2.mapV 6 φQ f)).map eV10.toLinearMap := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact ⟨Stage2.mapV 10 φQ (F_vec k), ⟨Stage2.mapV 4 φQ (std4Z7 k), by
          change Stage2.mulV 4 6 _ _ = _; rw [← Stage2.mapV_mulV]⟩, rfl⟩
      · rintro _ ⟨_, ⟨v4, rfl⟩, rfl⟩
        have hv4_exp : v4 = ∑ k : Fin 14, (finOfVec 4 v4 (k.cast hlen4.symm)) • Stage2.mapV 4 φQ (std4Z7 k) := by
          ext m; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Stage2.mapV, std4Z7,
            vecOfFin, finOfVec, Pi.single_apply]
          have : ∀ k : Fin 14, v4 ((Stage2.reducedMonEquivFin 4).symm (k.cast hlen4.symm)) *
              φQ (if Stage2.reducedMonEquivFin 4 m = k.cast hlen4.symm then 1 else 0) =
              if (Stage2.reducedMonEquivFin 4 m).cast hlen4 = k then
                v4 ((Stage2.reducedMonEquivFin 4).symm (k.cast hlen4.symm)) else 0 := fun k => by
            by_cases h : Stage2.reducedMonEquivFin 4 m = k.cast hlen4.symm
            · simp [h]
            · have h' : (Stage2.reducedMonEquivFin 4 m).cast hlen4 ≠ k := fun h1 => h (Fin.ext (congrArg Fin.val h1))
              simp [h, h']
          simp_rw [this]; simp
        change eV10 (Stage2.mulV 4 6 v4 (Stage2.mapV 6 φQ f)) ∈ _
        rw [hv4_exp, map_sum, LinearMap.sum_apply, map_sum]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [map_smul, LinearMap.smul_apply, map_smul]
        refine Submodule.smul_mem _ _ ?_
        have hk_eq : eV10 (Stage2.mulV 4 6 (Stage2.mapV 4 φQ (std4Z7 k)) (Stage2.mapV 6 φQ f)) =
            fun t : Fin 38 => φQ (F_fin k t) := by
          ext t; exact (mapV_mulV_fin 4 6 φQ (std4Z7 k) f (t.cast hlen10.symm)).symm
        rw [hk_eq]
        exact Submodule.subset_span ⟨k, rfl⟩
    ext w
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
    constructor
    · intro hw0
      refine ⟨eV4.symm w, ?_, eV4.apply_symm_apply w⟩
      intro u hu
      rw [← hu6_span_V] at hu
      refine Submodule.span_induction (p := fun u _ =>
          Stage2.mulV 4 6 (eV4.symm w) u ∈ Stage2.principalMulRight 4 6 (Stage2.mapV 6 φQ f))
        ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨a, rfl⟩
        have hC0 : C10_Z7.map φQ *ᵥ eV10 (Stage2.mulV 4 6 (eV4.symm w) (Stage2.mapV 6 φQ (u6 a))) = 0 := by
          ext s
          have hrow := congrFun hw0 ⟨a.1 * 24 + s.1, by omega⟩
          rw [hMW_apply φQ w a s] at hrow
          exact hrow
        have hmem : eV10 (Stage2.mulV 4 6 (eV4.symm w) (Stage2.mapV 6 φQ (u6 a))) ∈
            Submodule.span ℚ_[7] (Set.range fun k : Fin 14 => fun t : Fin 38 => φQ (F_fin k t)) := by
          have hker_mem : eV10 (Stage2.mulV 4 6 (eV4.symm w) (Stage2.mapV 6 φQ (u6 a))) ∈
              LinearMap.ker (C10_Z7.map φQ).mulVecLin := hC0
          rwa [hann10] at hker_mem
        rw [hspanF_eq_princ, Submodule.mem_map] at hmem
        rcases hmem with ⟨v10, hv10, hv10_eq⟩
        rwa [← eV10.injective hv10_eq]
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro c' x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c' hx
    · rintro ⟨v, hv, rfl⟩
      ext row
      let a : Fin 6 := ⟨row.1 / 24, by omega⟩
      let s : Fin 24 := ⟨Nat.mod row.1 24, Nat.mod_lt _ (by decide)⟩
      have hrow_eq : row = ⟨a.1 * 24 + s.1, by omega⟩ := Fin.ext (nat_div_add_mod_eq row.1 24).symm
      change (M_W.map φQ *ᵥ eV4 v) row = 0
      rw [hrow_eq, hMW_apply φQ (eV4 v) a s]
      have hu_mem : Stage2.mapV 6 φQ (u6 a) ∈ Stage2.kmU6 Wx Wy := by
        rw [← hu6_span_V]; exact Submodule.subset_span ⟨a, rfl⟩
      have hprinc : Stage2.mulV 4 6 v (Stage2.mapV 6 φQ (u6 a)) ∈
          Stage2.principalMulRight 4 6 (Stage2.mapV 6 φQ f) := hv _ hu_mem
      have hmem : eV10 (Stage2.mulV 4 6 v (Stage2.mapV 6 φQ (u6 a))) ∈
          LinearMap.ker (C10_Z7.map φQ).mulVecLin := by
        rw [hann10, hspanF_eq_princ]; exact Submodule.mem_map_of_mem hprinc
      have hv_back : vecOfFin 4 (eV4 v ∘ finCongr hlen4) = v := eV4.symm_apply_apply v
      rw [hv_back]
      exact congrFun hmem s
  have hdim_hom4 : Module.finrank ℚ_[7] (Stage2.homSpace 4 Eflip) = 6 := by
    have h4 := Stage2.finrank_homSpace_eq 4 hEflip_nn (by rw [hEflip_deg]; norm_num)
    rw [hEflip_deg] at h4; norm_num at h4; exact h4
  have hdim_MW : 6 ≤ Module.finrank ℚ_[7] (LinearMap.ker (M_W.map φQ).mulVecLin) := by
    rw [hker_MW, LinearEquiv.finrank_map_eq]
    have hle := Submodule.finrank_mono hhom4_le_kmFlip
    omega
  -- Check `M_W_7` `8 × 8` submatrix invertible mod 7
  let pivR8 : Fin 8 → Fin 144 := fun i =>
    ⟨c.rows8.getD i.1 0, hr8_lt _ (by
      have hi : i.1 < c.rows8.length := by rw [hr8_len]; exact i.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi)⟩
  have hAW8_eq : (M_W.submatrix pivR8 (eW ∘ Sum.inl)).map φ7 =
      matOfRows 7 8 8
        (let K10_7 := K10_list.map fun row => row.map fun x => Nat.mod x 7
         let cols46 := (List.range 6).map fun a =>
           let ua7 := (c.U6_5.getD a []).map fun x => Nat.mod x 7
           (List.range 8).map fun jIdx =>
             mulSpec46.mulMod 7 (stdBasisList 14 (c.pivW8.getD jIdx 0)) ua7
         (List.range 8).map fun iIdx =>
           let rowId := c.rows8.getD iIdx 0
           let a := Nat.div rowId 24
           let s := Nat.mod rowId 24
           let rowK := K10_7.getD s []
           let colsA := cols46.getD a []
           (List.range 8).map fun jIdx =>
             let v := colsA.getD jIdx []
             let lhs := v.getD (c.rest10.getD s 0) 0
             let rhs := Nat.mod ((List.range 14).foldl
               (fun acc k => acc + rowK.getD k 0 * v.getD (c.piv10.getD k 0) 0) 0) 7
             Nat.mod (lhs + 7 - rhs) 7) := by
    ext iIdx jIdx
    set rowId := c.rows8.getD iIdx.1 0
    have hrowId_lt : rowId < 144 := (pivR8 iIdx).2
    let a : Fin 6 := ⟨rowId / 24, by omega⟩
    let s : Fin 24 := ⟨Nat.mod rowId 24, Nat.mod_lt _ (by decide)⟩
    have hrow_eq : pivR8 iIdx = ⟨a.1 * 24 + s.1, by omega⟩ := Fin.ext (nat_div_add_mod_eq rowId 24).symm
    have hlhs : (M_W.submatrix pivR8 (eW ∘ Sum.inl)).map φ7 iIdx jIdx =
        (C10_Z7.map φ7 *ᵥ (fun t : Fin 38 =>
          finOfVec 10 (Stage2.mulV 4 6 (vecOfFin 4 (Pi.single ((eW (Sum.inl jIdx)).cast hlen4.symm) 1))
            (Stage2.mapV 6 φ7 (u6 a))) (t.cast hlen10.symm))) s := by
      have h1 : (M_W.submatrix pivR8 (eW ∘ Sum.inl)).map φ7 iIdx jIdx =
          (M_W.map φ7 *ᵥ Pi.single (eW (Sum.inl jIdx)) (1 : ZMod 7)) (pivR8 iIdx) := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h1, hrow_eq, hMW_apply φ7 _ a s]
      congr 2
    rw [hlhs]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [← Equiv.sum_comp e10, Fintype.sum_sum_type]
    let ua7 := (c.U6_5.getD a.1 []).map fun x => Nat.mod x 7
    have hua7_eq : Stage2.mapV 6 φ7 (u6 a) = vecOfFin 6 fun j => (ua7.getD j.1 0 : ZMod 7) := by
      ext m
      simp only [Stage2.mapV, u6, vecOfFin, Function.comp_apply, finCongr_apply]
      rw [← cast57_toZModPow5, hu6_mod5 a ((Stage2.reducedMonEquivFin 6 m).cast hlen6)]
      simp only [U6_cert, map_natCast, ua7]
      dsimp only [Fin.cast]
      by_cases hj : (Stage2.reducedMonEquivFin 6 m).1 < (c.U6_5.getD a.1 []).length
      · conv_rhs =>
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
            Option.map_some, Option.getD_some, natCast_natMod_zmod]
        conv_lhs =>
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      · have hle : (c.U6_5.getD a.1 []).length ≤ (Stage2.reducedMonEquivFin 6 m).1 := by omega
        conv_rhs =>
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hle]
        conv_lhs =>
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
        rfl
    have hv_eq : ∀ t : Fin 38,
        finOfVec 10 (Stage2.mulV 4 6 (vecOfFin 4 (Pi.single ((eW (Sum.inl jIdx)).cast hlen4.symm) (1 : ZMod 7)))
          (Stage2.mapV 6 φ7 (u6 a))) (t.cast hlen10.symm) =
        ((mulSpec46.mulMod 7 (stdBasisList 14 (c.pivW8.getD jIdx.1 0)) ua7).getD t.1 0 : ZMod 7) := fun t => by
      have h1 : vecOfFin 4 (Pi.single ((eW (Sum.inl jIdx)).cast hlen4.symm) (1 : ZMod 7)) =
          vecOfFin 4 fun i => ((stdBasisList 14 (c.pivW8.getD jIdx.1 0)).getD i.1 0 : ZMod 7) := by
        rw [← heW_inl jIdx]
        exact (vecOfFin_stdBasis (M := 7) ((eW (Sum.inl jIdx)).cast hlen4.symm)).symm
      rw [h1, hua7_eq]
      exact mulSpec46_eq (M := 7) (by decide) _ _ t hlen10
    have hK10_7 : ∀ (s' : Fin 24) (k : Fin 14),
        φ7 (K10_Z7 s' k) = ((K10_list.getD s'.1 []).getD k.1 0 : ZMod 7) := fun s' k => by
      rw [← cast57_toZModPow5]
      have h5 := congrFun (congrFun hK10_mod5 s') k
      simp only [Matrix.map_apply, matOfRows, Matrix.of_apply] at h5
      rw [h5, map_natCast]
    have hsum_inl : (∑ k : Fin 14, φ7 (C10_Z7 s (e10 (Sum.inl k))) *
        finOfVec 10 (Stage2.mulV 4 6 (vecOfFin 4 (Pi.single ((eW (Sum.inl jIdx)).cast hlen4.symm) 1))
          (Stage2.mapV 6 φ7 (u6 a))) ((e10 (Sum.inl k)).cast hlen10.symm)) =
        -(∑ k : Fin 14, ((K10_list.getD s.1 []).getD k.1 0 : ZMod 7) *
          ((mulSpec46.mulMod 7 (stdBasisList 14 (c.pivW8.getD jIdx.1 0)) ua7).getD
            (c.piv10.getD k.1 0) 0 : ZMod 7)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hC10_def, Equiv.symm_apply_apply, map_neg, neg_mul, hK10_7, hv_eq, he10_inl k]
    have hsum_inr : (∑ s' : Fin 24, φ7 (C10_Z7 s (e10 (Sum.inr s'))) *
        finOfVec 10 (Stage2.mulV 4 6 (vecOfFin 4 (Pi.single ((eW (Sum.inl jIdx)).cast hlen4.symm) 1))
          (Stage2.mapV 6 φ7 (u6 a))) ((e10 (Sum.inr s')).cast hlen10.symm)) =
        ((mulSpec46.mulMod 7 (stdBasisList 14 (c.pivW8.getD jIdx.1 0)) ua7).getD
          (c.rest10.getD s.1 0) 0 : ZMod 7) := by
      have hterm : ∀ s' : Fin 24, φ7 (C10_Z7 s (e10 (Sum.inr s'))) *
          finOfVec 10 (Stage2.mulV 4 6 (vecOfFin 4 (Pi.single ((eW (Sum.inl jIdx)).cast hlen4.symm) 1))
            (Stage2.mapV 6 φ7 (u6 a))) ((e10 (Sum.inr s')).cast hlen10.symm) =
          if s = s' then ((mulSpec46.mulMod 7 (stdBasisList 14 (c.pivW8.getD jIdx.1 0)) ua7).getD
            (c.rest10.getD s'.1 0) 0 : ZMod 7) else 0 := fun s' => by
        simp only [hC10_def, Equiv.symm_apply_apply]
        by_cases hss : s = s'
        · simp [hss, hv_eq, he10_inr s']
        · simp [hss]
      simp_rw [hterm]; simp
    rw [hsum_inl, hsum_inr]
    have hK10_len : K10_list.length = 24 := by simp [K10_list, matMulMod]
    have hK10_row_len : ∀ s' : Fin 24, (K10_list.getD s'.1 []).length = 14 := fun s' => by
      simp [K10_list, matMulMod, List.getD_eq_getElem?_getD, List.getElem?_map]
    have hK10_7_get : ∀ k : Fin 14,
        ((K10_list.map fun row => row.map fun x => Nat.mod x 7).getD s.1 []).getD k.1 0 =
        Nat.mod ((K10_list.getD s.1 []).getD k.1 0) 7 := fun k => by
      have hs' : s.1 < K10_list.length := by rw [hK10_len]; exact s.2
      have hk' : k.1 < (K10_list.getD s.1 []).length := by rw [hK10_row_len s]; exact k.2
      have hget : K10_list.getD s.1 [] = K10_list[s.1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs', Option.getD_some]
      conv_lhs =>
        rw [List.getD_eq_getElem?_getD]
        arg 1; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hs',
          Option.map_some, Option.getD_some, ← hget]
      rw [List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some]
      conv_rhs =>
        arg 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    have hrhs_unfold :
        matOfRows 7 8 8
          (let K10_7 := K10_list.map fun row => row.map fun x => Nat.mod x 7
           let cols46 := (List.range 6).map fun a' =>
             let ua7' := (c.U6_5.getD a' []).map fun x => Nat.mod x 7
             (List.range 8).map fun j' =>
               mulSpec46.mulMod 7 (stdBasisList 14 (c.pivW8.getD j' 0)) ua7'
           (List.range 8).map fun i' =>
             let rowId' := c.rows8.getD i' 0
             let a' := Nat.div rowId' 24
             let s' := Nat.mod rowId' 24
             let rowK := K10_7.getD s' []
             let colsA := cols46.getD a' []
             (List.range 8).map fun j' =>
               let v := colsA.getD j' []
               let lhs := v.getD (c.rest10.getD s' 0) 0
               let rhs := Nat.mod ((List.range 14).foldl
                 (fun acc k => acc + rowK.getD k 0 * v.getD (c.piv10.getD k 0) 0) 0) 7
               Nat.mod (lhs + 7 - rhs) 7) iIdx jIdx =
        ((Nat.mod ((mulSpec46.mulMod 7 (stdBasisList 14 (c.pivW8.getD jIdx.1 0)) ua7).getD
            (c.rest10.getD s.1 0) 0 + 7 -
          Nat.mod ((List.range 14).foldl (fun acc k =>
            acc + ((K10_list.map fun row => row.map fun x => Nat.mod x 7).getD s.1 []).getD k 0 *
              (mulSpec46.mulMod 7 (stdBasisList 14 (c.pivW8.getD jIdx.1 0)) ua7).getD
                (c.piv10.getD k 0) 0) 0) 7) 7 : ℕ) : ZMod 7) := by
      have ha_val : Nat.div rowId 24 = a.1 := rfl
      have hs_val : Nat.mod rowId 24 = s.1 := rfl
      simp only [matOfRows, Matrix.of_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range iIdx.2, List.getElem?_range jIdx.2, Option.map_some, Option.getD_some]
      simp only [show c.rows8[iIdx.1]?.getD 0 = rowId from rfl, ha_val, hs_val, ua7,
        List.getElem?_map, List.getElem?_range a.2, List.getElem?_range jIdx.2,
        Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD]
    rw [hrhs_unfold, natCast_natMod_zmod]
    set rhsN := Nat.mod ((List.range 14).foldl (fun acc k =>
      acc + ((K10_list.map fun row => row.map fun x => Nat.mod x 7).getD s.1 []).getD k 0 *
        (mulSpec46.mulMod 7 (stdBasisList 14 (c.pivW8.getD jIdx.1 0)) ua7).getD
          (c.piv10.getD k 0) 0) 0) 7
    have hrhs_le : rhsN ≤ 7 := le_of_lt (Nat.mod_lt _ (by decide))
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    have hrhs_eq : (rhsN : ZMod 7) = ∑ k : Fin 14, ((K10_list.getD s.1 []).getD k.1 0 : ZMod 7) *
        ((mulSpec46.mulMod 7 (stdBasisList 14 (c.pivW8.getD jIdx.1 0)) ua7).getD
          (c.piv10.getD k.1 0) 0 : ZMod 7) := by
      simp only [rhsN, natCast_natMod_zmod, foldl_range_natCast]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_mul, hK10_7_get k, natCast_natMod_zmod]
    rw [hrhs_eq]; ring
  have hAW8_unit : IsUnit (M_W.submatrix pivR8 (eW ∘ Sum.inl)).det :=
    isUnit_det_of_mod7_inv _ (matOfRows 7 8 8 c.invW8_7)
      (by rw [hAW8_eq]; exact checkMatMulId_sound _ _ hAW8_id)
  -- Check `M_W_5 *ᵥ Bflip_cert r = 0` and `Bflip_cert` is `I_6` on `freeW6`
  let W_cert : Fin 6 → (Fin 14 → ZMod (7 ^ 5)) := fun r j =>
    ((c.Bflip_5.getD r.1 []).getD j.1 0 : ZMod (7 ^ 5))
  have hW_ker5 : ∀ r : Fin 6, M_W.map φ5 *ᵥ W_cert r = 0 := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hW_ker_chk
    intro r; ext row
    let a : Fin 6 := ⟨row.1 / 24, by omega⟩
    let s : Fin 24 := ⟨Nat.mod row.1 24, Nat.mod_lt _ (by decide)⟩
    have hrow_eq : row = ⟨a.1 * 24 + s.1, by omega⟩ := Fin.ext (nat_div_add_mod_eq row.1 24).symm
    rw [hrow_eq, hMW_apply φ5 (W_cert r) a s]
    have hchk_ras := hW_ker_chk r.1 r.2 a.1 a.2 s.1 s.2
    have hv_eq : ∀ t : Fin 38,
        finOfVec 10 (Stage2.mulV 4 6 (vecOfFin 4 (W_cert r ∘ finCongr hlen4))
          (Stage2.mapV 6 φ5 (u6 a))) (t.cast hlen10.symm) =
        ((mulSpec46.mulMod M5 (c.Bflip_5.getD r.1 []) (c.U6_5.getD a.1 [])).getD t.1 0 : ZMod (7 ^ 5)) := fun t => by
      have h1 : vecOfFin 4 (W_cert r ∘ finCongr hlen4) =
          vecOfFin 4 fun i => ((c.Bflip_5.getD r.1 []).getD i.1 0 : ZMod (7 ^ 5)) := by
        ext m; simp [vecOfFin, W_cert]
      have h2 : Stage2.mapV 6 φ5 (u6 a) =
          vecOfFin 6 fun j => ((c.U6_5.getD a.1 []).getD j.1 0 : ZMod (7 ^ 5)) := by
        ext m
        simp only [Stage2.mapV, u6, vecOfFin, Function.comp_apply, finCongr_apply]
        exact hu6_mod5 a ((Stage2.reducedMonEquivFin 6 m).cast hlen6)
      rw [M5_eq_pow, h1, h2]
      exact mulSpec46_eq (M := 7 ^ 5) (by decide) _ _ t hlen10
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← Equiv.sum_comp e10, Fintype.sum_sum_type]
    have hK10_5 : ∀ (k : Fin 14), φ5 (K10_Z7 s k) = ((K10_list.getD s.1 []).getD k.1 0 : ZMod (7 ^ 5)) := fun k => by
      have h5 := congrFun (congrFun hK10_mod5 s) k
      simpa only [Matrix.map_apply, matOfRows, Matrix.of_apply] using h5
    have h1 : (∑ k : Fin 14, φ5 (C10_Z7 s (e10 (Sum.inl k))) *
        finOfVec 10 (Stage2.mulV 4 6 (vecOfFin 4 (W_cert r ∘ finCongr hlen4))
          (Stage2.mapV 6 φ5 (u6 a))) ((e10 (Sum.inl k)).cast hlen10.symm)) =
        -(∑ k : Fin 14, ((K10_list.getD s.1 []).getD k.1 0 : ZMod (7 ^ 5)) *
          ((mulSpec46.mulMod M5 (c.Bflip_5.getD r.1 []) (c.U6_5.getD a.1 [])).getD
            (c.piv10.getD k.1 0) 0 : ZMod (7 ^ 5))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hC10_def, Equiv.symm_apply_apply, map_neg, neg_mul, hK10_5, hv_eq, he10_inl k]
    have h2 : (∑ s' : Fin 24, φ5 (C10_Z7 s (e10 (Sum.inr s'))) *
        finOfVec 10 (Stage2.mulV 4 6 (vecOfFin 4 (W_cert r ∘ finCongr hlen4))
          (Stage2.mapV 6 φ5 (u6 a))) ((e10 (Sum.inr s')).cast hlen10.symm)) =
        ((mulSpec46.mulMod M5 (c.Bflip_5.getD r.1 []) (c.U6_5.getD a.1 [])).getD
          (c.rest10.getD s.1 0) 0 : ZMod (7 ^ 5)) := by
      have hterm : ∀ s' : Fin 24, φ5 (C10_Z7 s (e10 (Sum.inr s'))) *
          finOfVec 10 (Stage2.mulV 4 6 (vecOfFin 4 (W_cert r ∘ finCongr hlen4))
            (Stage2.mapV 6 φ5 (u6 a))) ((e10 (Sum.inr s')).cast hlen10.symm) =
          if s = s' then ((mulSpec46.mulMod M5 (c.Bflip_5.getD r.1 []) (c.U6_5.getD a.1 [])).getD
            (c.rest10.getD s'.1 0) 0 : ZMod (7 ^ 5)) else 0 := fun s' => by
        simp only [hC10_def, Equiv.symm_apply_apply]
        by_cases hss : s = s'
        · simp [hss, hv_eq, he10_inr s']
        · simp [hss]
      simp_rw [hterm]; simp
    rw [h1, h2]
    have hcast := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hchk_ras
    change ((Nat.mod ((mulSpec46.mulMod M5 (c.Bflip_5.getD r.1 []) (c.U6_5.getD a.1 [])).getD (c.rest10.getD s.1 0) 0) M5 : ℕ) : ZMod (7 ^ 5)) =
      ((Nat.mod ((List.range 14).foldl (fun acc k =>
        acc + (K10_list.getD s.1 []).getD k 0 *
          (mulSpec46.mulMod M5 (c.Bflip_5.getD r.1 []) (c.U6_5.getD a.1 [])).getD (c.piv10.getD k 0) 0) 0) M5 : ℕ) : ZMod (7 ^ 5)) at hcast
    have hmod5 : ∀ x : ℕ, ((Nat.mod x M5 : ℕ) : ZMod (7 ^ 5)) = (x : ZMod (7 ^ 5)) := fun x => by
      rw [M5_eq_pow, natCast_natMod_zmod]
    rw [hmod5, hmod5, foldl_range_natCast] at hcast
    simp only [Nat.cast_mul] at hcast
    rw [hcast, neg_add_cancel]
  have hW_id5 : ∀ r s : Fin 6, W_cert r (eW (Sum.inr s)) = if r = s then 1 else 0 := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hW_id_chk
    intro r s
    have hrs := hW_id_chk r.1 r.2 s.1 s.2
    have hcast := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hrs
    rw [M5_eq_pow, natCast_natMod_zmod] at hcast
    simp only [W_cert, heW_inr s]
    rw [hcast]
    by_cases h : r = s
    · subst h; simp
    · have hne : r.1 ≠ s.1 := fun h1 => h (Fin.ext h1)
      simp [h, hne]
  -- LIFT `Wflip`!
  obtain ⟨w_fin, _, hw_mod5, hw_span⟩ :=
    span_ker_lift_mod5 M_W pivR8 eW hAW8_unit hdim_MW W_cert hW_ker5 hW_id5
  let bflip : Fin 6 → Stage2.V 4 ℤ_[7] := fun r => vecOfFin 4 (w_fin r ∘ finCongr hlen4)
  have hbf_span_km : Submodule.span ℚ_[7] (Set.range fun r => Stage2.mapV 4 φQ (bflip r)) =
      Stage2.kmFlip Wx Wy (Stage2.mapV 6 φQ f) := by
    apply lin_span_image_eq eV4 (Stage2.kmFlip Wx Wy (Stage2.mapV 6 φQ f)) (Fin 6)
      (fun r => Stage2.mapV 4 φQ (bflip r))
    rw [← hker_MW]
    have heq : (fun r => eV4 (Stage2.mapV 4 φQ (bflip r))) = fun r t => φQ (w_fin r t) := by
      funext r t
      change finOfVec 4 (Stage2.mapV 4 φQ (bflip r)) (t.cast hlen4.symm) = φQ (w_fin r t)
      simp [bflip, Stage2.mapV, finOfVec, vecOfFin]
    rw [heq]; exact hw_span
  -- Since `dim kmFlip ≤ 6 = dim homSpace 4 Eflip`, `kmFlip = homSpace 4 Eflip`!
  have hkm_eq_hom : Stage2.kmFlip Wx Wy (Stage2.mapV 6 φQ f) = Stage2.homSpace 4 Eflip := by
    have hle6 : Module.finrank ℚ_[7] (Stage2.kmFlip Wx Wy (Stage2.mapV 6 φQ f)) ≤ 6 := by
      have h1 := finrank_ker_le_of_piv_inv M_W pivR8 eW hAW8_unit
      rw [hker_MW, LinearEquiv.finrank_map_eq] at h1
      exact h1
    have hge6 : 6 ≤ Module.finrank ℚ_[7] (Stage2.kmFlip Wx Wy (Stage2.mapV 6 φQ f)) := by
      calc 6 = Module.finrank ℚ_[7] (Stage2.homSpace 4 Eflip) := hdim_hom4.symm
        _ ≤ Module.finrank ℚ_[7] (Stage2.kmFlip Wx Wy (Stage2.mapV 6 φQ f)) :=
          Submodule.finrank_mono hhom4_le_kmFlip
    exact (Submodule.eq_of_le_of_finrank_eq hhom4_le_kmFlip (by omega)).symm
  refine ⟨Eflip, bflip, f, hf_ne, hEflip_nn, hEflip_deg, rfl, hbf_span_km.trans hkm_eq_hom, ?_, ?_⟩
  · intro r i
    have hi := hw_mod5 r (i.cast hlen4)
    simpa only [bflip, finOfVec, vecOfFin, Function.comp_apply, Equiv.apply_symm_apply, finCongr_apply,
      Fin.val_cast, W_cert] using hi
  · intro i
    have hi := hf_mod5 (i.cast hlen6)
    have hcast_eq : (i.cast hlen6).cast hlen6.symm = i := Fin.ext rfl
    rwa [hcast_eq] at hi

end BdmtvSplitCartan13.Stage4
