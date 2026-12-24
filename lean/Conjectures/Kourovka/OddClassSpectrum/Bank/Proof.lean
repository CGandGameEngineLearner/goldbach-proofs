import Conjectures.Kourovka.OddClassSpectrum.Core
import Conjectures.Kourovka.OddClassSpectrum.Block5D
import Conjectures.Kourovka.OddClassSpectrum.Block5DAug
import Conjectures.Kourovka.OddClassSpectrum.Join.Proof
import Conjectures.Kourovka.OddClassSpectrum.Bank.Win01
import Conjectures.Kourovka.OddClassSpectrum.Bank.Win02
import Conjectures.Kourovka.OddClassSpectrum.Bank.Win03
import Conjectures.Kourovka.OddClassSpectrum.Bank.Win04

namespace OddSpectrum.Bank

open scoped BigOperators Matrix

-- ============================================================
-- Section 1: Loop Helpers & Primality Wheels (isGoodCoeff_sound)
-- ============================================================

theorem nat_rec_bool_and (P : ℕ → Bool) (n : ℕ) :
    Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && P i) n = true ↔
      ∀ i, i < n → P i = true := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hm, hlast⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hm i hlt
      · exact hlast
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h m (Nat.lt_succ_self m)⟩

theorem nat_rec_bool_bif (P : ℕ → Bool) (n : ℕ) :
    Nat.rec (motive := fun _ => Bool) true (fun i acc => bif !acc then false else P i) n = true ↔
      ∀ i, i < n → P i = true := by
  have heq : ∀ k, Nat.rec (motive := fun _ => Bool) true (fun i acc => bif !acc then false else P i) k =
      Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && P i) k := by
    intro k; induction k with
    | zero => rfl
    | succ m ih =>
      dsimp only; rw [ih]
      cases Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && P i) m <;> rfl
  rw [heq]; exact nat_rec_bool_and P n

private theorem checkWheelRange_sound {wheel start len : ℕ}
    (h : checkWheelRange wheel start len = true) :
    ∀ n, start ≤ n → n < start + len → 2 ≤ Nat.gcd n (wheel % n) := by
  unfold checkWheelRange at h
  have hall := (nat_rec_bool_and (fun i => Nat.ble 2 (Nat.gcd (Nat.add start i) (Nat.mod wheel (Nat.add start i)))) len).mp h
  intro n hlo hhi
  have hi := hall (n - start) (by omega)
  rw [Nat.ble_eq] at hi
  change 2 ≤ Nat.gcd (start + (n - start)) (wheel % (start + (n - start))) at hi
  have heq : start + (n - start) = n := by omega
  rwa [heq] at hi

private theorem smallWheel_div :
    ∀ n, 2 ≤ n → n ≤ 46 → 2 ≤ Nat.gcd n (smallWheel % n) :=
  fun n h1 h2 => checkWheelRange_sound smallWheel_ok n h1 (by omega)

private theorem mainWheel_div :
    ∀ n, 2 ≤ n → n ≤ 2146 → 2 ≤ Nat.gcd n (mainWheel % n) := by
  have h := mainWheel_ok
  unfold checkMainWheel at h
  simp only [Bool.and_eq_true] at h
  have h16 := (nat_rec_bool_and (fun j => checkWheelRange mainWheel (Nat.add 2 (Nat.mul 128 j)) 128) 16).mp h.1
  intro n h1 h2
  by_cases hlt : n < 2050
  · let j := (n - 2) / 128
    have hj : j < 16 := by omega
    have hj' := checkWheelRange_sound (h16 j hj) n
    change 2 + 128 * j ≤ n → n < 2 + 128 * j + 128 → _ at hj'
    exact hj' (by omega) (by omega)
  · exact checkWheelRange_sound h.2 n (by omega) (by omega)

theorem isGoodCoeff_sound {m f : ℕ} (h : isGoodCoeff m f = true) :
    Odd m ∧ Odd f ∧ 3 * f < m ∧ Nat.Coprime m f ∧ (1 + 3 * f * (m - 3 * f)).Prime := by
  unfold isGoodCoeff at h
  dsimp only at h
  have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hsub : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have hmul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  simp only [hadd, hsub, hmul, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hm1, hf1⟩, hlt⟩, hcop⟩, hq2⟩, hpr⟩
  have hm : Odd m := Nat.odd_iff.mpr (by rw [← Nat.and_one_is_mod]; exact hm1)
  have hf : Odd f := Nat.odd_iff.mpr (by rw [← Nat.and_one_is_mod]; exact hf1)
  have hprime : (1 + 3 * f * (m - 3 * f)).Prime := by
    set q := 1 + 3 * f * (m - 3 * f)
    by_cases hle : q ≤ 2208
    · have hb : Nat.ble q 2208 = true := Nat.ble_eq.mpr hle
      simp only [hb, Bool.cond_true, Nat.beq_eq] at hpr
      exact OddSpectrum.prime_of_gcd_ge_two (B := 46) (by omega) (by omega) smallWheel_div hpr
    · have hb : Nat.ble q 2208 = false := by
        cases h' : Nat.ble q 2208
        · rfl
        · exact absurd (Nat.ble_eq.mp h') hle
      simp only [hb, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hpr
      exact OddSpectrum.prime_of_gcd_ge_two (B := 2146) (by omega) (by omega) mainWheel_div hpr.2
  exact ⟨hm, hf, by omega, hcop, hprime⟩

-- ============================================================
-- Section 2: Bit-Parallel Kernel Bridge (via Block5DAug)
-- ============================================================

theorem readMark_sound {k z4 z5 data : ℕ}
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hz4 : z4 ≤ 7) (hz5 : z5 ≤ 7)
    (hpos : 1 ≤ (readMark k (mkKernelCtx z4 z5) data).1) :
    ∃ Q : Block5DAug.AugParams k,
      Block5DAug.Rsum Q z4 z5 = 24 * (readMark k (mkKernelCtx z4 z5) data).1 :=
  Block5DAug.exists_augParams_of_readMark k hk1 hk4 (by omega) (by omega) data hpos

-- ============================================================
-- Section 3: 1114 Bank Rectangle Verification Against Join/Rect01..02
-- ============================================================

def BaseRectRealized (a b x y1024 w h t z4 z5 : ℕ) : Prop :=
  ∀ i j : ℕ, i < w → j < h →
    ∃ (P : Block5DAug.Params5) (A0 J0 : ℕ),
      Block5DAug.Valid5 P ∧
      Block5DAug.zCount (P.d 1) = 4 ∧
      Block5DAug.zCount (P.d 2) = 4 ∧
      Block5DAug.zCount (P.d 3) = z4 ∧
      Block5DAug.zCount (P.d 4) = z5 ∧
      Block5DAug.kappa P = templateKappa t ∧
      Block5DAug.u0 P = templateU t ∧
      Orthog.mass (Block5DAug.B5Aug P Block5DAug.augZero) (Block5DAug.h5Aug P 0) 0 = A0 ∧
      Orthog.mass (Block5DAug.B5Aug P Block5DAug.augZero) (Block5DAug.h5Aug P 0) 1 + 18 * J0 = A0 ∧
      A0 = a + 48 * (x + i) ∧
      J0 + 1024 = b + 2 * (x + i) + y1024 + j

def JoinBase5Realized : Prop :=
  ∀ (t lid a b z4 z5 : ℕ), t ≤ 2 →
    let lr := Join.getLowRect (t + 1) lid
    1 ≤ lr.2.2.1 → 1 ≤ lr.2.2.2 →
    (match t with
      | 0 => (a, b, z4, z5) ∈ Join.anchors1
      | 1 => (a, b, z4, z5) ∈ Join.anchors2
      | _ => (a, b, z4, z5) ∈ Join.anchors3) →
    BaseRectRealized a b lr.1 lr.2.1 lr.2.2.1 lr.2.2.2 t z4 z5

-- Bridge from Block5D 5-digit pencils to Block5DAug.Params5
private theorem block5D_g5_eq (y : Fin 3 → Block5DAug.K) : Block5D.g5 y = Block5DAug.g5 y := by
  ext i; fin_cases i <;> simp [Block5D.g5, Block5DAug.g5, sq]

private theorem block5D_E5_eq (y : Fin 3 → Block5DAug.K) : Block5D.E5 y = Block5DAug.E5 y := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem block5D_zCount_eq (v : Fin 5 → Block5DAug.K) :
    Block5D.zCount v = Block5DAug.zCount v := by
  have h1 := Block5D.sum_ne_zero_dot_g5 v
  have h2 := Block5DAug.sum_y_ind_even (fun y => v ⬝ᵥ Block5DAug.g5 y = 0)
    (fun y => by simp [Block5DAug.g5_neg])
  have hsum : (∑ y : Block5D.Vec3, if y ≠ 0 ∧ v ⬝ᵥ Block5D.g5 y = 0 then (1 : ℕ) else 0) =
      ∑ y : Fin 3 → Block5DAug.K, if y ≠ 0 ∧ v ⬝ᵥ Block5DAug.g5 y = 0 then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun y _ => by simp only [block5D_g5_eq]
  rw [h1, h2] at hsum
  unfold Block5DAug.zCount; omega

private theorem block5D_kappa_eq (P : Block5DAug.Params5) :
    Block5D.kappa P.lam = Block5DAug.kappa P := by
  have h1 : (∑ y : Block5D.Vec3, if y ≠ 0 ∧ P.lam y ⬝ᵥ Block5D.g5 y = 0 then (1 : ℕ) else 0) =
      2 * Block5D.kappa P.lam := by
    have h := Block5D.sum_ne_zero_eq_two_mul_sum_ray3 (fun y => if P.lam y ⬝ᵥ Block5D.g5 y = 0 then 1 else 0)
      (fun y => by simp [map_neg, neg_dotProduct, Block5D.g5_neg])
    have hL : (∑ y : Block5D.Vec3, if y ≠ 0 ∧ P.lam y ⬝ᵥ Block5D.g5 y = 0 then (1 : ℕ) else 0) =
        ∑ y : Block5D.Vec3, if y ≠ 0 then if P.lam y ⬝ᵥ Block5D.g5 y = 0 then 1 else 0 else 0 :=
      Finset.sum_congr rfl fun y _ => by by_cases hy : y ≠ 0 <;> by_cases h0 : P.lam y ⬝ᵥ Block5D.g5 y = 0 <;> simp [hy, h0]
    have hR : Block5D.kappa P.lam = ∑ y : Block5D.Vec3, if Block5D.isRay3 y then
        if P.lam y ⬝ᵥ Block5D.g5 y = 0 then 1 else 0 else 0 :=
      Finset.sum_congr rfl fun y _ => by by_cases hr : Block5D.isRay3 y <;> by_cases h0 : P.lam y ⬝ᵥ Block5D.g5 y = 0 <;> simp [hr, h0]
    rw [hL, h, ← hR]
  have h2 := Block5DAug.sum_y_ind_even (fun y => P.lam y ⬝ᵥ Block5DAug.g5 y = 0)
    (fun y => by simp [map_neg, neg_dotProduct, Block5DAug.g5_neg])
  have hsum : (∑ y : Block5D.Vec3, if y ≠ 0 ∧ P.lam y ⬝ᵥ Block5D.g5 y = 0 then (1 : ℕ) else 0) =
      ∑ y : Fin 3 → Block5DAug.K, if y ≠ 0 ∧ P.lam y ⬝ᵥ Block5DAug.g5 y = 0 then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun y _ => by simp only [block5D_g5_eq]
  rw [h1, h2] at hsum
  unfold Block5DAug.kappa; omega

private theorem block5D_u0_eq (P : Block5DAug.Params5) :
    Block5D.u0 P.lam P.e = Block5DAug.u0 P := by
  have h1 : (∑ y : Block5D.Vec3, if y ≠ 0 ∧ P.lam y ⬝ᵥ Block5D.g5 y = 0 ∧ P.e ⬝ᵥ y ≠ 0 then (1 : ℕ) else 0) =
      2 * Block5D.u0 P.lam P.e := by
    have h := Block5D.sum_ne_zero_eq_two_mul_sum_ray3
      (fun y => if P.lam y ⬝ᵥ Block5D.g5 y = 0 ∧ y ⬝ᵥ P.e ≠ 0 then 1 else 0)
      (fun y => by simp [map_neg, neg_dotProduct, Block5D.g5_neg])
    have hL : (∑ y : Block5D.Vec3, if y ≠ 0 ∧ P.lam y ⬝ᵥ Block5D.g5 y = 0 ∧ P.e ⬝ᵥ y ≠ 0 then (1 : ℕ) else 0) =
        ∑ y : Block5D.Vec3, if y ≠ 0 then if P.lam y ⬝ᵥ Block5D.g5 y = 0 ∧ y ⬝ᵥ P.e ≠ 0 then 1 else 0 else 0 :=
      Finset.sum_congr rfl fun y _ => by
        rw [dotProduct_comm P.e y]
        by_cases hy : y ≠ 0 <;> by_cases h0 : P.lam y ⬝ᵥ Block5D.g5 y = 0 ∧ y ⬝ᵥ P.e ≠ 0 <;> simp [hy, h0]
    have hR : Block5D.u0 P.lam P.e = ∑ y : Block5D.Vec3, if Block5D.isRay3 y then
        if P.lam y ⬝ᵥ Block5D.g5 y = 0 ∧ y ⬝ᵥ P.e ≠ 0 then 1 else 0 else 0 :=
      Finset.sum_congr rfl fun y _ => by
        by_cases hr : Block5D.isRay3 y <;> by_cases h0 : P.lam y ⬝ᵥ Block5D.g5 y = 0 ∧ y ⬝ᵥ P.e ≠ 0 <;> simp [hr, h0]
    rw [hL, h, ← hR]
  have h2 := Block5DAug.sum_y_ind_even (fun y => P.lam y ⬝ᵥ Block5DAug.g5 y = 0 ∧ P.e ⬝ᵥ y ≠ 0)
    (fun y => by simp [map_neg, neg_dotProduct, dotProduct_neg, Block5DAug.g5_neg])
  have hsum : (∑ y : Block5D.Vec3, if y ≠ 0 ∧ P.lam y ⬝ᵥ Block5D.g5 y = 0 ∧ P.e ⬝ᵥ y ≠ 0 then (1 : ℕ) else 0) =
      ∑ y : Fin 3 → Block5DAug.K, if y ≠ 0 ∧ P.lam y ⬝ᵥ Block5DAug.g5 y = 0 ∧ P.e ⬝ᵥ y ≠ 0 then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun y _ => by simp only [block5D_g5_eq]
  rw [h1, h2] at hsum
  unfold Block5DAug.u0; omega

theorem compatible5_to_compat5 {u v : Fin 5 → Block5DAug.K} (h : Block5D.Compatible5 u v) :
    Block5DAug.Compat5 u v := by
  refine ⟨(Block5D.linearIndependent_pair_iff u v).mp h.1, fun y hy => ?_⟩
  by_contra hzero
  push Not at hzero
  let S : Submodule Block5DAug.K (Fin 5 → Block5DAug.K) :=
    { carrier := {r | u ⬝ᵥ r = 0 ∧ v ⬝ᵥ r = 0},
      zero_mem' := ⟨dotProduct_zero u, dotProduct_zero v⟩, add_mem' := fun hr hs =>
        ⟨by change u ⬝ᵥ (_ + _) = 0; rw [dotProduct_add, hr.1, hs.1, add_zero],
         by change v ⬝ᵥ (_ + _) = 0; rw [dotProduct_add, hr.2, hs.2, add_zero]⟩,
      smul_mem' := fun c _ hr => ⟨by rw [dotProduct_smul, hr.1, smul_zero],
        by rw [dotProduct_smul, hr.2, smul_zero]⟩ }
  let M : Matrix (Fin 2) (Fin 5) Block5DAug.K := ![u, v]
  have hlk : Block5DAug.leftKer M = ⊥ := (Submodule.eq_bot_iff _).mpr fun c hc => by
    have h0 : c 0 • u + c 1 • v = 0 := by
      ext j; simpa [M, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply] using (Block5DAug.mem_leftKer_iff M c).mp hc j
    obtain ⟨h1, h2⟩ := (Block5D.linearIndependent_pair_iff u v).mp h.1 (c 0) (c 1) h0
    ext i; fin_cases i <;> assumption
  have hS_eq : S = Block5DAug.rightKer M := by
    ext r; constructor
    · intro hr; exact LinearMap.mem_ker.mpr (by ext i; fin_cases i; exact hr.1; exact hr.2)
    · intro hr; exact ⟨congrFun (LinearMap.mem_ker.mp hr) 0, congrFun (LinearMap.mem_ker.mp hr) 1⟩
  have hcardS : Nat.card S = 27 := by
    have hfl := Block5DAug.finrank_leftKer M
    rw [hlk, finrank_bot] at hfl
    have hle : M.rank ≤ 2 := by simpa using Matrix.rank_le_card_height M
    have hrk : M.rank = 2 := by omega
    rw [hS_eq, Module.natCard_eq_pow_finrank (K := Block5DAug.K), Nat.card_zmod, Block5DAug.finrank_rightKer, hrk]
    norm_num
  have hspan : ∀ r : S, ∃ a1 a2 : Block5DAug.K, Block5DAug.E5 y *ᵥ r.val = a1 • u + a2 • v := fun r => by
    have hmem : ∃ c : Fin 2 → Block5DAug.K, Mᵀ *ᵥ c = Block5DAug.E5 y *ᵥ r.val := by
      rw [Block5DAug.mem_range_iff_ortho_leftKer]
      intro w hw
      have hwS : w ∈ S := by
        rw [hS_eq]; unfold Block5DAug.rightKer; unfold Block5DAug.leftKer at hw
        simpa [Matrix.transpose_transpose] using hw
      exact hzero w r.val hwS.1 hwS.2 r.property.1 r.property.2
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c 0, c 1, ?_⟩
    rw [← hc]; ext j
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change u j * c 0 + v j * c 1 = c 0 * u j + c 1 * v j; ring
  choose a1 a2 ha using hspan
  let f : S → Block5D.border2Ker y u v := fun r =>
    ⟨(r.val, a1 r, a2 r), ⟨r.property.1, r.property.2, by
      rw [block5D_E5_eq, ha r]; abel⟩⟩
  have hinj : Function.Injective f := fun r1 r2 heq =>
    Subtype.ext (congrArg (fun p : Block5D.border2Ker y u v => p.val.1) heq)
  have hle := Nat.card_le_card_of_injective f hinj
  rw [hcardS, h.2 y hy] at hle
  omega

private theorem B5Aug_augZero_eq_pencilN (P : Block5DAug.Params5) (v w : Block5DAug.VBase) :
    Block5DAug.B5Aug P Block5DAug.augZero (v, Fin.elim0, Fin.elim0) (w, Fin.elim0, Fin.elim0) =
      Block5D.pencilN 5 P.lam P.c P.d v w := by
  rcases v with ⟨A, B, Z, R⟩
  rcases w with ⟨A', B', Z', R'⟩
  apply Prod.ext
  · ext r
    fin_cases r
    · exact add_zero _
    · exact add_zero _
    · exact add_zero _
    · exact add_zero _
    · exact add_zero _
  · ext j; fin_cases j <;> rfl

theorem baseRectRealized_of_block5D {a b x y1024 w h t z4 z5 : ℕ}
    (hB : ∀ i j : ℕ, i < w → j < h →
      ∃ (lam : Block5D.Vec3 →ₗ[Block5D.K] Block5D.Vec5)
        (c d : Fin 5 → Block5D.Vec5) (sigma : Fin 5 → Block5D.K) (e : Block5D.Vec3),
        d 0 = 0 ∧ Block5D.Compatible5 (d 1) (d 3) ∧ Block5D.Compatible5 (d 1) (d 4) ∧
        Block5D.Compatible5 (d 2) (d 4) ∧
        Block5D.zCount (d 1) = 4 ∧ Block5D.zCount (d 2) = 4 ∧
        Block5D.zCount (d 3) = z4 ∧ Block5D.zCount (d 4) = z5 ∧
        Block5D.kappa lam = templateKappa t ∧ Block5D.u0 lam e = templateU t ∧
        Block5D.blockA5 lam c d = a + 48 * (x + i) ∧
        Block5D.blockJ5 lam c d sigma e + 1024 = b + 2 * (x + i) + y1024 + j) :
    BaseRectRealized a b x y1024 w h t z4 z5 := by
  intro i j hi hj
  obtain ⟨lam, c, d, sigma, e, hd0, h13, h14, h24, hz1, hz2, hz3, hz4, hkap, hu0, hA, hJ⟩ := hB i j hi hj
  let P : Block5DAug.Params5 := ⟨lam, c, d, sigma, e⟩
  refine ⟨P, Block5D.blockA5 lam c d, Block5D.blockJ5 lam c d sigma e,
    ⟨hd0, compatible5_to_compat5 h13, compatible5_to_compat5 h14, compatible5_to_compat5 h24⟩,
    by rw [← block5D_zCount_eq]; exact hz1,
    by rw [← block5D_zCount_eq]; exact hz2,
    by rw [← block5D_zCount_eq]; exact hz3,
    by rw [← block5D_zCount_eq]; exact hz4,
    by rw [← block5D_kappa_eq]; exact hkap,
    by rw [← block5D_u0_eq]; exact hu0, ?_, ?_, hA, hJ⟩
  · rw [Block5DAug.mass_augZero_eq_of_bilin P (Block5D.pencilN 5 lam c d) (Block5D.centralAction sigma e)
      (B5Aug_augZero_eq_pencilN P) (fun _ => rfl)]
    exact Block5D.mass_block5_zero lam c d sigma e h13 h14 h24
  · rw [Block5DAug.mass_augZero_eq_of_bilin P (Block5D.pencilN 5 lam c d) (Block5D.centralAction sigma e)
      (B5Aug_augZero_eq_pencilN P) (fun _ => rfl)]
    exact Block5D.mass_block5_one lam c d sigma e h13 h14 h24

-- Packed 18-bit certificate witness per rectangle for all 1114 Bank rectangles:
-- lid (3b) | dx (3b) | dy (3b) | i4 (5b) | i5 (4b)
private def bankRectCerts : Nat := 0xa8922a048a79229a48a59229448a41228c48a11228248a01229248a39228a48a21222448989226048979225a48959225448941224c48519224448909224048889222048879221a4885921e24878121de4876921d648589216048579215a48559221448841220c4875121d048731215448541214c48949224e4892922484881122024880121c44870921c04851121424850121a248681219e4866921964887122184877121d848651219048631221248839220a4882121d24873921ca48721215248539214a48521218448609218048649218a4862120e448489212048479211a4845920a248281209e48269209648451211048431209448241208c4801921044840921004821120824820120e24838120de4836920d648189206048179205a48159202248081201e4806920164847121184835120d048331205448141204c48051201048031211248429210848249208e4822920884831120c04811120424810120044800920004836120584834920ce4832920c848149204848049200848ab12aac49aa12ea849aa932aa4baa926aa48a9932a64ba9926a648a9132a28aa8336a0cca832ea0caa8126a048a793e9e4ea79369e4ca792e9e4aa713e9c4ea71369c4ca712e9c4aa71469c50a613a984da6132984ba612a964da59329651a5942948da5232948ba522a904ca412e904aa41269048a31328c4ba312a8c48a193a864da1932864ba192a8649a1922804ca012e804aa01228a4ea29268a48a21668858a0c2e830a9b9262e487b920ee482b9212e494b9206e499a9266a489992666489833260cb9832a6048971465c50959465650952322c489412650489312246499192240488a9262a488992626480b922485890c2e228a8833220cb8832a2049881221e4c8792e1e4a871321c4b8712a1c5187142184c8612e184a85936165185942148d8522e148a84132104b8412a1049841220c4c8312e0c4a83122064e81936064c8192e064a81926064880132004b8012a0049801220a4e82922085880c2e030a7b121e8486b125a8497a939ea4d7a931ea4b7a929ea497a9216a4c5a92d6a4a5a9256a4879939e64d79931e64b79929e64979921664e59935664c5992d664a59925664878339e0cd78331e0cb78329e04978121de4e77931de4b7792960cc5832d60ca581215e4e579315e4b57929aa496a921dc4d77131dc4b77129dc5177141d84d76131d84a75945d65075235d48c7522dd48a571355c4c5712d5c4a571455c5056131584b56129565155941548b55229a64969921d04d74131d04b74129d04974121cc4e73131cc4b73129cc4973121504d54131504b541295049541214c4e531314c4b531294c4953121a0cb68121c64d71931c64b71929c64971921c04c7012dc04a70125c04851939464d51931464b51929464951921404e50131404b501294049501219c5167141965165940ac482a1219049641218c486193986496192180487222dc85972161c4ca70c35c30c70c2dc30a529394a4d52921485850c31430b50c292c484a120ea4e3a934ea4c3a92cea4a3a924ea482a930aa4b2a928aa492a920e64e39934e64c3992ce64a39924e64829930a64b29928a649299218a4862161830b60c28e44c38334e0cc3832ce0ca38124e04837938de4d37930de4b37928a0cd28330a0cb28328a049281209e4e279349e4c2792c9e4a4a9312a4b4a9292a494a9206a4b1a9286a491a920dc4e37134dc4c3712cdc4a37144dc5036138d84d36130d84b36128d64d35930d65135940d48c3522cd48a271309c4b271289c5127140984e26134984c2612c984a25944965025234948b25229264d49931264b49929264949920664b19928664919920d04d34130d04b34128d04934120cc4e33134cc4c3312ccc4a33120904d24130904b241289049241208c4e231308c4b231288c484833520cc4832d20ca481211e4d479311e4b4792860cb181205e4e179345e4c1792c5e4a31938c64d31930c64b31928c64931920c04e30130c04b30128c04930120864e21934864c2192c864a21924864820138804d20130804b201288049201211c4d471311c4b471291c5147141184d4612d184a45935165145941148b452285c4d1712c5c4a171445c5016134584b16128565115940548b44135104c4412d104a441251048431390c4b431290c4943120504d1412c504a141245048131344c4b131284c4913121064e41935064c4192d064a41925064840131004b40129004811938464d1192c464a11920404e10130404b10128404832934ca4c3292cca4832164c85831328c30b30c288a4822164885820c2c830a0b120284842921085841329030c40c2d030a12920485810c30430b10c282a4c0a92c2a4a0a9242a4809930264b0992826490992020cc0832c20ca081201e4c0792c1e4a071301c4b071281c5107140165105940148c0522c148a04130104b041281049041200c4b03120064e01930064b01928064901920004b00124004802920088b00c2c030a8b9362e488b1362c488a92a268d89a2e268a8912a228a8832a1f0a8752a1b8d86e2e1b8a86926184a8522a10cd8432e10ca8392a0a8a829860a608233608cb8232a044a811a6046884a360c5180936024980121ee4d7b921ae4d6b9212e4d4b9216e4d5b920ee4d3b9206e4d1b920ae4d2b921ec4d7b121ac4d6b1202e4d0b921ea4a79a35e68b79a29e28a78329df0a77529db8d76e2ddb8a76925d84a75229d0cd7432dd0ca69a35a68b69a29ce4a72a29ca6172981c8cd72329a0ca67c299d4a66e359b8b66e299a49711a5c4686522990cd6432d90ca74a358a8a629858a606233588cb62329cc51611a58468709252c4d4b121928d701218c5163141864d609256c4d5b121804849a35268a483291f0a475291b8d46e2d1b8a4522910cd4432d10ca59a35668a42a290a614298108cd4232d08ca58a2960ca57c295d4a56e355b8b56e295a4941135044c4112d044a411a504685522950cd5432d50ca3b134ec481b1346c4844a354e4a52a294a615298148cd5232d48ca431450c50419354469511a102492b134ac4854a350048531454c5051935464939a34e68c39a2ce68a1a928668d19a30668b19a29424938a28e0ca37c28dd4a36e34db8b36e28628a183285f0a175285b8d16e2c5b8a50125404835228d0cd3432cd0ca1522850ce1433450cc1432c50ca29a34a68a33928ca8a32334c8cb323284e4a12a284a611298048cd1232c48ca283289f0a275289b8d26e28c44d31130c44b31128c469311a0444e11134444c1112c444a111a444682522890cd2432c90ca14a348e4a22a288a612298088cd2232c88ca331444c5113140464d211a4846830934c2491093442490b1342c4824a34c048101344049101208c5123140864921920824920124804809a34268a08a2820ca07c281d4a06e341b8a0522810cd0432c10ca039280a8a0298008cd0232c08ca011a4046804a340c5103140064d019240249001240048

private def tplOf (t : Nat) : Join.TplSpec :=
  match t with | 0 => Join.tpl1 | 1 => Join.tpl2 | _ => Join.tpl3

private def high4Of (t : Nat) : List (Nat × Nat × Nat) :=
  match t with | 0 => Join.high4_1 | 1 => Join.high4_2 | _ => Join.high4_3

private def high5Of (t : Nat) : List (Nat × Nat × Nat) :=
  match t with | 0 => Join.high5_1 | 1 => Join.high5_2 | _ => Join.high5_3

private def checkBankRect (ri : Nat) : Bool :=
  let rc := getRect ri
  let t := rectT rc
  let cert := field bankRectCerts (Nat.mul 18 ri) 262143
  let lid := Nat.land cert 7
  let dx := field cert 3 7
  let dy := field cert 6 7
  let i4 := field cert 9 31
  let i5 := field cert 14 15
  let h4s := high4Of t
  let h5s := high5Of t
  let h4 := h4s.getD i4 (0, 0, 0)
  let h5 := h5s.getD i5 (0, 0, 0)
  let anc := Join.anchor5 (tplOf t) h4 h5
  let lr := Join.getLowRect (Nat.add t 1) lid
  let shiftsOk := Nat.rec (motive := fun _ => Bool) true (fun ix acc =>
    acc && Nat.rec (motive := fun _ => Bool) true (fun iy acc2 =>
      acc2 && h4s.any (fun q =>
        Nat.beq q.1 (Nat.add h4.1 (Nat.mul 3 ix)) &&
        Nat.beq q.2.1 (Nat.add h4.2.1 (Nat.add (Nat.mul 2 ix) iy)) &&
        Nat.beq q.2.2 h4.2.2)) dy) dx
  Nat.ble t 2 && Nat.ble (Nat.add i4 1) h4s.length && Nat.ble (Nat.add i5 1) h5s.length &&
    Nat.ble 1 lr.2.2.1 && Nat.ble 1 lr.2.2.2 &&
    Nat.beq (rectX rc) lr.1 && Nat.beq (rectY1024 rc) lr.2.1 &&
    Nat.ble 1 dx && Nat.ble 1 dy &&
    (Nat.beq dx 1 || Nat.ble 729 lr.2.2.1) && (Nat.beq dy 1 || Nat.ble 729 lr.2.2.2) &&
    Nat.beq (rectW rc) (Nat.add lr.2.2.1 (Nat.mul 729 (Nat.sub dx 1))) &&
    Nat.beq (rectH rc) (Nat.add lr.2.2.2 (Nat.mul 729 (Nat.sub dy 1))) &&
    Nat.beq (rectA rc) anc.1 && Nat.beq (rectB rc) anc.2.1 &&
    Nat.ble h4.2.2 9 && Nat.ble h5.2.2 9 &&
    Nat.beq (rectZ rc) (Nat.add (Nat.mul 10 h4.2.2) h5.2.2) &&
    shiftsOk

private def checkBankRectRange (start len : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && checkBankRect (Nat.add start i)) len

private theorem bankRects_ok0 : checkBankRectRange 0 256 = true := by decide +kernel
private theorem bankRects_ok1 : checkBankRectRange 256 256 = true := by decide +kernel
private theorem bankRects_ok2 : checkBankRectRange 512 256 = true := by decide +kernel
private theorem bankRects_ok3 : checkBankRectRange 768 256 = true := by decide +kernel
private theorem bankRects_ok4 : checkBankRectRange 1024 90 = true := by decide +kernel

private theorem checkBankRectRange_sound {start len : ℕ} (h : checkBankRectRange start len = true)
    {ri : ℕ} (hlo : start ≤ ri) (hhi : ri < start + len) : checkBankRect ri = true := by
  unfold checkBankRectRange at h
  have h1 := (nat_rec_bool_and (fun i => checkBankRect (Nat.add start i)) len).mp h (ri - start) (by omega)
  have heq : Nat.add start (ri - start) = ri := by change start + (ri - start) = ri; omega
  rwa [heq] at h1

private theorem checkBankRect_all {ri : ℕ} (hri : ri < 1114) : checkBankRect ri = true := by
  by_cases h0 : ri < 256
  · exact checkBankRectRange_sound bankRects_ok0 (Nat.zero_le ri) h0
  · by_cases h1 : ri < 512
    · exact checkBankRectRange_sound bankRects_ok1 (by omega) (by omega)
    · by_cases h2 : ri < 768
      · exact checkBankRectRange_sound bankRects_ok2 (by omega) (by omega)
      · by_cases h3 : ri < 1024
        · exact checkBankRectRange_sound bankRects_ok3 (by omega) (by omega)
        · exact checkBankRectRange_sound bankRects_ok4 (by omega) (by omega)

private theorem anchor5_shift (tpl : Join.TplSpec) (h4 h5 : ℕ × ℕ × ℕ) (ix iy : ℕ) :
    Join.anchor5 tpl (h4.1 + 3 * ix, h4.2.1 + (2 * ix + iy), h4.2.2) h5 =
      ((Join.anchor5 tpl h4 h5).1 + 34992 * ix,
       (Join.anchor5 tpl h4 h5).2.1 + 729 * (2 * ix + iy),
       h4.2.2, h5.2.2) := by
  unfold Join.anchor5; dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change 47312913 + 16 * (59049 * tpl.k0 + (16544 + (tpl.r1 + (9 * tpl.r2 + 81 * tpl.r3)) +
      (729 * (h4.1 + 3 * ix) + (6561 * h5.1 + (2266 * h4.2.2 + 1870 * h5.2.2))))) =
      (47312913 + 16 * (59049 * tpl.k0 + (16544 + (tpl.r1 + (9 * tpl.r2 + 81 * tpl.r3)) +
      (729 * h4.1 + (6561 * h5.1 + (2266 * h4.2.2 + 1870 * h5.2.2)))))) + 34992 * ix
    ring
  · change 59049 * tpl.u0 + (729 * (h4.2.1 + (2 * ix + iy)) + 6561 * h5.2.1) =
      (59049 * tpl.u0 + (729 * h4.2.1 + 6561 * h5.2.1)) + 729 * (2 * ix + iy)
    ring

private theorem mem_mkAnchors5 (tpl : Join.TplSpec)
    {h4s h5s : List (ℕ × ℕ × ℕ)} {h4 h5 : ℕ × ℕ × ℕ}
    (hh4 : h4 ∈ h4s) (hh5 : h5 ∈ h5s) :
    Join.anchor5 tpl h4 h5 ∈ Join.mkAnchors5 tpl h4s h5s := by
  have hinner : ∀ (h4' : ℕ × ℕ × ℕ) (xs : List (ℕ × ℕ × ℕ)) (acc : List (ℕ × ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ),
      (x ∈ xs → Join.anchor5 tpl h4' x ∈ xs.foldr (fun y r => Join.anchor5 tpl h4' y :: r) acc) ∧
      (∀ z ∈ acc, z ∈ xs.foldr (fun y r => Join.anchor5 tpl h4' y :: r) acc) := by
    intro h4' xs acc x; induction xs with
    | nil => simp
    | cons y ys ih =>
      constructor
      · intro hx; rcases List.mem_cons.mp hx with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.1 hmem)
      · intro z hz; exact List.mem_cons_of_mem _ (ih.2 z hz)
  unfold Join.mkAnchors5
  induction h4s with
  | nil => cases hh4
  | cons a as ih =>
    rcases List.mem_cons.mp hh4 with rfl | hmem
    · exact (hinner h4 h5s _ h5).1 hh5
    · exact (hinner a h5s _ h5).2 _ (ih hmem)

private theorem baseRectRealized_shift {a b x0 y0 w0 h0 dx dy t z4 z5 : ℕ}
    (hdx : 1 ≤ dx) (hdy : 1 ≤ dy)
    (hw0 : dx = 1 ∨ 729 ≤ w0) (hh0 : dy = 1 ∨ 729 ≤ h0)
    (hanc : ∀ ix iy, ix < dx → iy < dy →
      BaseRectRealized (a + 34992 * ix) (b + 729 * (2 * ix + iy)) x0 y0 w0 h0 t z4 z5) :
    BaseRectRealized a b x0 y0 (w0 + 729 * (dx - 1)) (h0 + 729 * (dy - 1)) t z4 z5 := by
  intro i j hi hj
  let ix := min (i / 729) (dx - 1)
  let iy := min (j / 729) (dy - 1)
  have hix_lt : ix < dx := by omega
  have hiy_lt : iy < dy := by omega
  have hix_le : 729 * ix ≤ i := by
    have : ix ≤ i / 729 := Nat.min_le_left _ _
    have := Nat.div_mul_le_self i 729; omega
  have hiy_le : 729 * iy ≤ j := by
    have : iy ≤ j / 729 := Nat.min_le_left _ _
    have := Nat.div_mul_le_self j 729; omega
  have hi' : i - 729 * ix < w0 := by
    rcases hw0 with rfl | hw729
    · have : ix = 0 := by omega
      omega
    · by_cases hc : i / 729 ≤ dx - 1
      · have : ix = i / 729 := Nat.min_eq_left hc
        have := Nat.div_add_mod i 729; have := Nat.mod_lt i (by decide : 0 < 729); omega
      · have : ix = dx - 1 := Nat.min_eq_right (by omega)
        omega
  have hj' : j - 729 * iy < h0 := by
    rcases hh0 with rfl | hh729
    · have : iy = 0 := by omega
      omega
    · by_cases hc : j / 729 ≤ dy - 1
      · have : iy = j / 729 := Nat.min_eq_left hc
        have := Nat.div_add_mod j 729; have := Nat.mod_lt j (by decide : 0 < 729); omega
      · have : iy = dy - 1 := Nat.min_eq_right (by omega)
        omega
  obtain ⟨P, A0, J0, hV, hz1, hz2, hz3, hz4, hkap, hu0, hM0, hM1, hA0, hJ0⟩ :=
    hanc ix iy hix_lt hiy_lt (i - 729 * ix) (j - 729 * iy) hi' hj'
  refine ⟨P, A0, J0, hV, hz1, hz2, hz3, hz4, hkap, hu0, hM0, hM1, ?_, ?_⟩ <;> omega

theorem bankRect_realized (hJoin : JoinBase5Realized) {ri : ℕ} (hri : ri < 1114) :
    let rc := getRect ri
    BaseRectRealized (rectA rc) (rectB rc) (rectX rc) (rectY1024 rc) (rectW rc) (rectH rc)
      (rectT rc) (rectZ rc / 10) (rectZ rc % 10) := by
  dsimp only
  have h := checkBankRect_all hri
  unfold checkBankRect at h; dsimp only at h
  have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hsub : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have hmul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  simp only [hadd, hsub, hmul, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hi4⟩, hi5⟩, hw0⟩, hh0⟩, hx⟩, hy⟩, hdx⟩, hdy⟩, hdxw⟩, hdyh⟩, hw⟩, hh⟩, ha⟩, hb⟩, hz4_9⟩, hz5_9⟩, hz⟩, hsh⟩
  set rc := getRect ri
  set t := rectT rc
  set cert := field bankRectCerts (18 * ri) 262143
  set lid := Nat.land cert 7
  set dx := field cert 3 7
  set dy := field cert 6 7
  set i4 := field cert 9 31
  set i5 := field cert 14 15
  set h4 := (high4Of t).getD i4 (0, 0, 0)
  set h5 := (high5Of t).getD i5 (0, 0, 0)
  set lr := Join.getLowRect (t + 1) lid
  have hh5_mem : h5 ∈ high5Of t := by
    have : h5 = (high5Of t)[i5]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    rw [this]; exact List.getElem_mem _
  have hz4_eq : rectZ rc / 10 = h4.2.2 := by omega
  have hz5_eq : rectZ rc % 10 = h5.2.2 := by omega
  rw [hx, hy, hw, hh, hz4_eq, hz5_eq]
  refine baseRectRealized_shift hdx hdy hdxw hdyh fun ix iy hix hiy => ?_
  have hsh_ix := (nat_rec_bool_and (fun ix =>
    Nat.rec (motive := fun _ => Bool) true (fun iy acc2 =>
      acc2 && (high4Of t).any (fun q =>
        Nat.beq q.1 (h4.1 + 3 * ix) &&
        Nat.beq q.2.1 (h4.2.1 + (2 * ix + iy)) &&
        Nat.beq q.2.2 h4.2.2)) dy) dx).mp hsh ix hix
  have hsh_iy := (nat_rec_bool_and (fun iy =>
    (high4Of t).any (fun q =>
      Nat.beq q.1 (h4.1 + 3 * ix) &&
      Nat.beq q.2.1 (h4.2.1 + (2 * ix + iy)) &&
      Nat.beq q.2.2 h4.2.2)) dy).mp hsh_ix iy hiy
  obtain ⟨q, hq_mem, hq_eq⟩ := List.any_eq_true.mp hsh_iy
  simp only [Bool.and_eq_true, Nat.beq_eq] at hq_eq
  have hq_val : q = (h4.1 + 3 * ix, h4.2.1 + (2 * ix + iy), h4.2.2) := by
    rcases q with ⟨q1, q2, q3⟩; simp_all
  have hshift_mem : (h4.1 + 3 * ix, h4.2.1 + (2 * ix + iy), h4.2.2) ∈ high4Of t := hq_val ▸ hq_mem
  have hanc_eq := anchor5_shift (tplOf t) h4 h5 ix iy
  rw [← ha, ← hb] at hanc_eq
  have hanc_mem : (rectA rc + 34992 * ix, rectB rc + 729 * (2 * ix + iy), h4.2.2, h5.2.2) ∈
      Join.mkAnchors5 (tplOf t) (high4Of t) (high5Of t) := by
    rw [← hanc_eq]; exact mem_mkAnchors5 (tplOf t) hshift_mem hh5_mem
  refine hJoin t lid (rectA rc + 34992 * ix) (rectB rc + 729 * (2 * ix + iy)) h4.2.2 h5.2.2 ht hw0 hh0 ?_
  interval_cases t <;> exact hanc_mem

-- ============================================================
-- Section 4: Atom & Segment Summary Soundness
-- ============================================================

private theorem group_props (g : Fin 27) :
    1 ≤ groupK g.val ∧ groupK g.val ≤ 4 ∧ groupZ4 g.val ≤ 7 ∧ groupZ5 g.val ≤ 7 ∧
    groupAtomStart g.val < groupAtomEnd g.val := by
  revert g; decide +kernel

private theorem group_disjoint_fin (g1 g2 : Fin 27) (hne : g1 ≠ g2) :
    groupAtomEnd g1.val ≤ groupAtomStart g2.val ∨ groupAtomEnd g2.val ≤ groupAtomStart g1.val := by
  revert g1 g2 hne; decide +kernel

private theorem group_unique {g1 g2 idx : ℕ} (h1 : g1 < 27) (h2 : g2 < 27)
    (hs1 : groupAtomStart g1 ≤ idx) (he1 : idx < groupAtomEnd g1)
    (hs2 : groupAtomStart g2 ≤ idx) (he2 : idx < groupAtomEnd g2) : g1 = g2 := by
  by_contra hne
  have hne' : (⟨g1, h1⟩ : Fin 27) ≠ ⟨g2, h2⟩ := fun e => hne (congrArg Fin.val e)
  rcases group_disjoint_fin ⟨g1, h1⟩ ⟨g2, h2⟩ hne' with h | h <;> (dsimp only at h; omega)

private def SegChain (gap : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a ≤ b ∧ b - a ≤ gap ∧ SegChain gap (b :: t)

private theorem segChain_mono {g1 g2 : ℕ} (hle : g1 ≤ g2) :
    ∀ {l : List ℕ}, SegChain g1 l → SegChain g2 l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨h1, h2, h3⟩ => ⟨h1, le_trans h2 hle, segChain_mono hle h3⟩

private theorem segChain_append {gap : ℕ} :
    ∀ {l1 l2 : List ℕ} {x y : ℕ},
    l1.getLast? = some x → l2.head? = some y →
    x ≤ y → y - x ≤ gap →
    SegChain gap l1 → SegChain gap l2 → SegChain gap (l1 ++ l2)
  | [], _, _, _, h1, _, _, _, _, _ => by simp at h1
  | [_], [], _, _, _, h2, _, _, _, _ => by simp at h2
  | [_], _ :: _, _, _, h1, h2, hle, hdiff, _, hc2 => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h1
    simp only [List.head?_cons, Option.some.injEq] at h2
    subst h1 h2
    exact ⟨hle, hdiff, hc2⟩
  | _ :: b :: t, _, x, _, h1, h2, hle, hdiff, ⟨hab, hba, hc1⟩, hc2 => by
    have h1' : (b :: t).getLast? = some x := by simpa [List.getLast?_cons_cons] using h1
    exact ⟨hab, hba, segChain_append h1' h2 hle hdiff hc1 hc2⟩

def RealizesD (g dPos : ℕ) : Prop :=
  ∃ Q : Block5DAug.AugParams (groupK g), Block5DAug.Rsum Q (groupZ4 g) (groupZ5 g) = 24 * dPos

def RealizesSeg (g lo hi gap : ℕ) : Prop :=
  ∃ ds : List ℕ,
    ds ≠ [] ∧ ds.head? = some lo ∧ ds.getLast? = some hi ∧
    (∀ d ∈ ds, RealizesD g d) ∧
    SegChain gap ds

def SegWordValid (g s : ℕ) : Prop :=
  s ≠ 0 ∧ 1 ≤ atomLo s ∧ atomLo s ≤ atomHi s ∧ RealizesSeg g (atomLo s) (atomHi s) (atomGap s)

private theorem realizesSeg_singleton {g d : ℕ} (hd : RealizesD g d) :
    RealizesSeg g d d 0 :=
  ⟨[d], List.cons_ne_nil _ _, rfl, rfl, fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hd, trivial⟩

private theorem realizesSeg_append {g lo1 hi1 g1 lo2 hi2 g2 : ℕ}
    (h1 : RealizesSeg g lo1 hi1 g1) (h2 : RealizesSeg g lo2 hi2 g2) (hord : hi1 ≤ lo2) :
    RealizesSeg g lo1 hi2 (max (max g1 g2) (lo2 - hi1)) := by
  obtain ⟨ds1, hne1, hh1, hl1, hd1, hc1⟩ := h1
  obtain ⟨ds2, hne2, hh2, hl2, hd2, hc2⟩ := h2
  refine ⟨ds1 ++ ds2, List.append_ne_nil_of_left_ne_nil hne1 ds2, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ hne1]; exact hh1
  · rw [List.getLast?_append_of_ne_nil _ hne2]; exact hl2
  · intro d hd; rcases List.mem_append.mp hd with h | h; exact hd1 d h; exact hd2 d h
  · exact segChain_append hl1 hh2 hord (le_max_right _ _)
      (segChain_mono (le_trans (le_max_left _ _) (le_max_left _ _)) hc1)
      (segChain_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hc2)

private theorem packAtom_fields {lo hi gap : ℕ}
    (hlo : lo < 2 ^ 28) (hhi : hi < 2 ^ 28) (hgap : gap < 2 ^ 14) :
    atomLo (packAtom lo hi gap) = lo ∧
    atomHi (packAtom lo hi gap) = hi ∧
    atomGap (packAtom lo hi gap) = gap := by
  have hlt : ∀ {x s : ℕ}, x < 2 ^ s → ∀ k, s ≤ k → x.testBit k = false := fun hx k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk))
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    unfold atomLo packAtom
    change ((lo ||| ((hi <<< 28) ||| (gap <<< 56))) &&& 268435455).testBit k = lo.testBit k
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
      show (268435455 : ℕ) = 2 ^ 28 - 1 by decide, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 28
    · simp [hk, show ¬(28 ≤ k) by omega, show ¬(56 ≤ k) by omega]
    · simp [hk, hlt hlo k (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    unfold atomHi packAtom
    change (((lo ||| ((hi <<< 28) ||| (gap <<< 56))) >>> 28) &&& 268435455).testBit k = hi.testBit k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
      show (268435455 : ℕ) = 2 ^ 28 - 1 by decide, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 28
    · simp [hk, show 28 ≤ 28 + k by omega, show ¬(56 ≤ 28 + k) by omega, hlt hlo (28 + k) (by omega)]
    · simp [hk, hlt hhi k (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    unfold atomGap packAtom
    change (((lo ||| ((hi <<< 28) ||| (gap <<< 56))) >>> 56) &&& 16383).testBit k = gap.testBit k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
      show (16383 : ℕ) = 2 ^ 14 - 1 by decide, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 14
    · simp [hk, show 28 ≤ 56 + k by omega, show 56 ≤ 56 + k by omega,
        hlt hlo (56 + k) (by omega), hlt hhi (56 + k - 28) (by omega)]
    · simp [hk, hlt hgap k (by omega)]

private theorem packAtom_valid {g lo hi gap : ℕ}
    (hlo1 : 1 ≤ lo) (hlo : lo < 2 ^ 28) (hhi : hi < 2 ^ 28) (hgap : gap < 2 ^ 14)
    (hle : lo ≤ hi) (hseg : RealizesSeg g lo hi gap) :
    SegWordValid g (packAtom lo hi gap) := by
  obtain ⟨fl, fh, fg⟩ := packAtom_fields hlo hhi hgap
  refine ⟨?_, by omega, by omega, by rw [fl, fh, fg]; exact hseg⟩
  intro hz; rw [hz] at fl; change 0 = lo at fl; omega

private theorem verifyBlockWith_sound {getA : ℕ → ℕ} {g cnt splitMask blob relStart relEnd : ℕ}
    (hg : g < 27)
    (h : verifyBlockWith getA (groupK g) (mkKernelCtx (groupZ4 g) (groupZ5 g)) cnt splitMask blob relStart relEnd = true) :
    ∀ j, relStart ≤ j → j < relEnd → SegWordValid g (getA j) := by
  have hgp := group_props ⟨g, hg⟩
  set ctx := mkKernelCtx (groupZ4 g) (groupZ5 g)
  unfold verifyBlockWith at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
  let step : ℕ → BlockState → BlockState := fun i st =>
    bif !st.ok then st
    else
      let res := readMark (groupK g) ctx st.data
      let dPos := res.1
      let validD := Nat.ble 1 dPos && Nat.ble dPos 268435455
      let isEnd := Nat.beq (Nat.land (Nat.shiftRight splitMask i) 1) 1
      bif !st.inAtom then
        bif isEnd then
          let ok1 := validD && Nat.beq (getA st.relIdx) (packAtom dPos dPos 0)
          ⟨res.2, Nat.add st.relIdx 1, false, 0, 0, 0, ok1⟩
        else
          ⟨res.2, st.relIdx, true, dPos, dPos, 0, validD⟩
      else
        let diff := Nat.sub dPos st.prevD
        let okStep := validD && Nat.ble (Nat.add st.prevD 1) dPos && Nat.ble diff 16383
        let ngap := bif Nat.ble st.curGap diff then diff else st.curGap
        bif isEnd then
          let ok1 := okStep && Nat.beq (getA st.relIdx) (packAtom st.curLo dPos ngap)
          ⟨res.2, Nat.add st.relIdx 1, false, 0, 0, 0, ok1⟩
        else
          ⟨res.2, st.relIdx, true, st.curLo, dPos, ngap, okStep⟩
  let Inv (st : BlockState) : Prop :=
    st.ok = true →
      relStart ≤ st.relIdx ∧
      (∀ j, relStart ≤ j → j < st.relIdx → SegWordValid g (getA j)) ∧
      (st.inAtom = true →
        1 ≤ st.curLo ∧ st.curLo < 2 ^ 28 ∧ st.curLo ≤ st.prevD ∧ st.prevD < 2 ^ 28 ∧
        st.curGap < 2 ^ 14 ∧ RealizesSeg g st.curLo st.prevD st.curGap)
  have hInv : ∀ n, Inv (Nat.rec (motive := fun _ => BlockState) ⟨blob, relStart, false, 0, 0, 0, true⟩ step n) := by
    intro n; induction n with
    | zero =>
      intro _; refine ⟨le_refl _, fun j h1 h2 => by change j < relStart at h2; omega, fun h => Bool.noConfusion h⟩
    | succ m ih =>
      dsimp only; set st := Nat.rec (motive := fun _ => BlockState) ⟨blob, relStart, false, 0, 0, 0, true⟩ step m
      intro hok
      cases hstok : st.ok
      · simp [step, hstok] at hok
      · obtain ⟨hrel, hprev, hin⟩ := ih hstok
        dsimp only [step] at hok ⊢
        rw [hstok] at hok ⊢
        simp only [Bool.not_true, Bool.cond_false] at hok ⊢
        set res := readMark (groupK g) ctx st.data
        set dPos := res.1
        set isEnd := Nat.beq (Nat.land (Nat.shiftRight splitMask m) 1) 1
        cases hinA : st.inAtom
        · simp only [hinA, Bool.not_false, Bool.cond_true] at hok ⊢
          cases hE : isEnd
          · simp only [hE, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq] at hok ⊢
            have hdReal : RealizesD g dPos := readMark_sound hgp.1 hgp.2.1 hgp.2.2.1 hgp.2.2.2.1 hok.1
            refine ⟨hrel, hprev, fun _ => ⟨hok.1, by omega, le_refl _, by omega, by decide, realizesSeg_singleton hdReal⟩⟩
          · simp only [hE, Bool.cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hok ⊢
            have hdReal : RealizesD g dPos := readMark_sound hgp.1 hgp.2.1 hgp.2.2.1 hgp.2.2.2.1 hok.1.1
            have hadd1 : Nat.add st.relIdx 1 = st.relIdx + 1 := rfl
            rw [hadd1]
            refine ⟨by omega, fun j hj1 hj2 => ?_, fun h => Bool.noConfusion h⟩
            by_cases hje : j = st.relIdx
            · subst hje; rw [hok.2]
              exact packAtom_valid hok.1.1 (by omega) (by omega) (by decide) (le_refl _) (realizesSeg_singleton hdReal)
            · exact hprev j hj1 (by omega)
        · simp only [hinA, Bool.not_true, Bool.cond_false] at hok ⊢
          obtain ⟨hlo1, hloM, hleP, hprevM, hgapM, hsegP⟩ := hin hinA
          have hsub_eq : Nat.sub dPos st.prevD = dPos - st.prevD := rfl
          have hadd_eq : Nat.add st.prevD 1 = st.prevD + 1 := rfl
          rw [hsub_eq, hadd_eq] at hok ⊢
          cases hE : isEnd
          · simp only [hE, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq] at hok ⊢
            have hdReal : RealizesD g dPos := readMark_sound hgp.1 hgp.2.1 hgp.2.2.1 hgp.2.2.2.1 hok.1.1.1
            have hng : (bif Nat.ble st.curGap (dPos - st.prevD) then dPos - st.prevD else st.curGap) =
                max (max st.curGap 0) (dPos - st.prevD) := by
              rw [Nat.max_zero]
              cases hcm : Nat.ble st.curGap (dPos - st.prevD)
              · have : ¬(st.curGap ≤ dPos - st.prevD) := fun e => by rw [Nat.ble_eq.mpr e] at hcm; exact Bool.noConfusion hcm
                simp [Nat.max_eq_left (by omega : dPos - st.prevD ≤ st.curGap)]
              · simp [Nat.max_eq_right (Nat.ble_eq.mp hcm)]
            have hsegNew : RealizesSeg g st.curLo dPos (bif Nat.ble st.curGap (dPos - st.prevD) then dPos - st.prevD else st.curGap) := by
              rw [hng]; exact realizesSeg_append hsegP (realizesSeg_singleton hdReal) (by omega)
            refine ⟨hrel, hprev, fun _ => ⟨hlo1, hloM, by omega, by omega, ?_, hsegNew⟩⟩
            rw [hng]; omega
          · simp only [hE, Bool.cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hok ⊢
            have hdReal : RealizesD g dPos := readMark_sound hgp.1 hgp.2.1 hgp.2.2.1 hgp.2.2.2.1 hok.1.1.1.1
            have hng : (bif Nat.ble st.curGap (dPos - st.prevD) then dPos - st.prevD else st.curGap) =
                max (max st.curGap 0) (dPos - st.prevD) := by
              rw [Nat.max_zero]
              cases hcm : Nat.ble st.curGap (dPos - st.prevD)
              · have : ¬(st.curGap ≤ dPos - st.prevD) := fun e => by rw [Nat.ble_eq.mpr e] at hcm; exact Bool.noConfusion hcm
                simp [Nat.max_eq_left (by omega : dPos - st.prevD ≤ st.curGap)]
              · simp [Nat.max_eq_right (Nat.ble_eq.mp hcm)]
            have hsegNew : RealizesSeg g st.curLo dPos (bif Nat.ble st.curGap (dPos - st.prevD) then dPos - st.prevD else st.curGap) := by
              rw [hng]; exact realizesSeg_append hsegP (realizesSeg_singleton hdReal) (by omega)
            have hadd1 : Nat.add st.relIdx 1 = st.relIdx + 1 := rfl
            rw [hadd1]
            refine ⟨by omega, fun j hj1 hj2 => ?_, fun h => Bool.noConfusion h⟩
            by_cases hje : j = st.relIdx
            · subst hje; rw [hok.2]
              exact packAtom_valid hlo1 hloM (by omega) (by rw [hng]; omega) (by omega) hsegNew
            · exact hprev j hj1 (by omega)
  obtain ⟨_, hvalid, _⟩ := hInv cnt h.1.1.1
  rw [← h.2]; exact hvalid

private theorem mark_file_sound {getA : ℕ → ℕ} {atomStart atomEnd : ℕ}
    {chunks : List (ℕ × List BlockRec)}
    (hcov : checkPartition atomStart atomEnd chunks = true)
    (hall : chunks.all (fun p => verifyBlockList getA p.1 p.2) = true) :
    ∀ idx, atomStart ≤ idx → idx < atomEnd →
      ∀ g, g < 27 → groupAtomStart g ≤ idx → idx < groupAtomEnd g →
      SegWordValid g (getA (Nat.sub idx atomStart)) := by
  have haux : ∀ (bs : List BlockRec) (g0 cur : ℕ),
      verifyBlockList getA g0 bs = true →
      (checkPartitionAux atomStart cur bs).1 = true →
      cur ≤ (checkPartitionAux atomStart cur bs).2 ∧
      ∀ idx, cur ≤ idx → idx < (checkPartitionAux atomStart cur bs).2 →
        ∀ g, g < 27 → groupAtomStart g ≤ idx → idx < groupAtomEnd g →
        SegWordValid g (getA (Nat.sub idx atomStart)) := by
    intro bs g0; induction bs with
    | nil => intro cur _ _; dsimp only [checkPartitionAux]; exact ⟨le_refl _, fun _ h1 h2 => by omega⟩
    | cons b rest ih =>
      intro cur hvb hpa
      unfold verifyBlockList at hvb
      simp only [List.all_cons, Bool.and_eq_true, Nat.beq_eq] at hvb
      unfold checkPartitionAux at hpa ⊢
      dsimp only at hpa ⊢
      have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
      have hsub : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
      simp only [hadd, hsub] at hpa ⊢
      cases hcond : ((Nat.ble b.g 26 && Nat.ble 1 (b.relEnd - b.relStart) &&
          Nat.ble 1 b.cnt && Nat.ble b.cnt 64) &&
          Nat.beq (atomStart + b.relStart) cur &&
          (Nat.ble (groupAtomStart b.g) cur && Nat.ble (cur + (b.relEnd - b.relStart)) (groupAtomEnd b.g)))
      · simp [hcond] at hpa
      · simp only [hcond, Bool.cond_true] at hpa ⊢
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcond
        obtain ⟨⟨⟨⟨⟨hbg, hspan⟩, _⟩, _⟩, halign⟩, ⟨hgs, hge⟩⟩ := hcond
        have hvb_rest : verifyBlockList getA g0 rest = true := hvb.2
        obtain ⟨hcur_le, hrest⟩ := ih (cur + (b.relEnd - b.relStart)) hvb_rest hpa
        refine ⟨by omega, fun idx hi1 hi2 g hg higs hige => ?_⟩
        by_cases hlt : idx < cur + (b.relEnd - b.relStart)
        · have hg_eq : g = b.g := group_unique hg (by omega) higs hige (by omega) (by omega)
          subst hg_eq
          have hbg_eq : b.g = g0 := hvb.1.1
          rw [hbg_eq] at hbg ⊢
          exact verifyBlockWith_sound (by omega) hvb.1.2 (idx - atomStart) (by omega) (by omega)
        · exact hrest idx (by omega) hi2 g hg higs hige
  have hfold : ∀ (cs : List (ℕ × List BlockRec)) (cur : ℕ),
      cs.all (fun p => verifyBlockList getA p.1 p.2) = true →
      (cs.foldl (fun acc p => bif !acc.1 then acc else checkPartitionAux atomStart acc.2 p.2) (true, cur)).1 = true →
      cur ≤ (cs.foldl (fun acc p => bif !acc.1 then acc else checkPartitionAux atomStart acc.2 p.2) (true, cur)).2 ∧
      ∀ idx, cur ≤ idx → idx < (cs.foldl (fun acc p => bif !acc.1 then acc else checkPartitionAux atomStart acc.2 p.2) (true, cur)).2 →
        ∀ g, g < 27 → groupAtomStart g ≤ idx → idx < groupAtomEnd g →
        SegWordValid g (getA (Nat.sub idx atomStart)) := by
    intro cs; induction cs with
    | nil => intro cur _ _; dsimp only [List.foldl]; exact ⟨le_refl _, fun _ h1 h2 => by omega⟩
    | cons p rest ih =>
      intro cur hcs hfl
      simp only [List.all_cons, Bool.and_eq_true] at hcs
      simp only [List.foldl_cons, Bool.not_true, Bool.cond_false] at hfl ⊢
      set r1 := checkPartitionAux atomStart cur p.2
      cases hr1 : r1.1
      · have hstick : ∀ (xs : List (ℕ × List BlockRec)) (st : Bool × ℕ), st.1 = false →
            (xs.foldl (fun acc q => bif !acc.1 then acc else checkPartitionAux atomStart acc.2 q.2) st).1 = false := by
          intro xs; induction xs with
          | nil => intro st hs; exact hs
          | cons q qs ihq => intro st hs; simp only [List.foldl_cons, hs, Bool.not_false, Bool.cond_true]; exact ihq st hs
        rw [hstick rest r1 hr1] at hfl; exact Bool.noConfusion hfl
      · have hr1_eq : r1 = (true, r1.2) := Prod.ext hr1 rfl
        rw [hr1_eq] at hfl ⊢
        obtain ⟨hle1, hcov1⟩ := haux p.2 p.1 cur hcs.1 hr1
        obtain ⟨hle2, hcov2⟩ := ih r1.2 hcs.2 hfl
        refine ⟨le_trans hle1 hle2, fun idx hi1 hi2 g hg higs hige => ?_⟩
        by_cases hlt : idx < r1.2
        · exact hcov1 idx hi1 hlt g hg higs hige
        · exact hcov2 idx (by omega) hi2 g hg higs hige
  unfold checkPartition at hcov; dsimp only at hcov
  simp only [Bool.and_eq_true, Nat.beq_eq] at hcov
  obtain ⟨_, hmain⟩ := hfold chunks atomStart hall hcov.1
  rw [hcov.2] at hmain; exact hmain

private theorem ble_t {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq.mpr h

private theorem ble_f {a b : ℕ} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun e => Nat.not_le_of_gt h (Nat.ble_eq.mp e)

private theorem beq_eq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun e => h (Nat.beq_eq.mp e)

private theorem groupAtomEnd_le_total (x : Fin 27) : groupAtomEnd x.val ≤ 13599 := by
  revert x; decide +kernel

private theorem getAtom_m01 {idx : ℕ} (h : idx ≤ 657) :
    getAtom idx = m01_atom (Nat.sub idx m01_atomStart) := by
  unfold getAtom
  rw [ble_t (b := 6899) (Nat.le_trans h (by decide))]; dsimp only [cond]
  rw [ble_t (b := 2996) (Nat.le_trans h (by decide))]; dsimp only [cond]
  rw [ble_t (b := 1158) (Nat.le_trans h (by decide))]; dsimp only [cond]
  rw [ble_t (b := 657) h]

private theorem getAtom_m02 {idx : ℕ} (h1 : 657 < idx) (h2 : idx ≤ 1158) :
    getAtom idx = m02_atom (Nat.sub idx m02_atomStart) := by
  unfold getAtom
  rw [ble_t (b := 6899) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_t (b := 2996) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_t (b := 1158) h2]; dsimp only [cond]
  rw [ble_f (b := 657) h1]

private theorem getAtom_m03 {idx : ℕ} (h1 : 1158 < idx) (h2 : idx ≤ 2422) :
    getAtom idx = m03_atom (Nat.sub idx m03_atomStart) := by
  unfold getAtom
  rw [ble_t (b := 6899) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_t (b := 2996) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_f (b := 1158) h1]; dsimp only [cond]
  rw [ble_t (b := 2422) h2]

private theorem getAtom_m04 {idx : ℕ} (h1 : 2422 < idx) (h2 : idx ≤ 2996) :
    getAtom idx = m04_atom (Nat.sub idx m04_atomStart) := by
  unfold getAtom
  rw [ble_t (b := 6899) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_t (b := 2996) h2]; dsimp only [cond]
  rw [ble_f (b := 1158) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_f (b := 2422) h1]

private theorem getAtom_m05 {idx : ℕ} (h1 : 2996 < idx) (h2 : idx ≤ 4832) :
    getAtom idx = m05_atom (Nat.sub idx m05_atomStart) := by
  unfold getAtom
  rw [ble_t (b := 6899) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_f (b := 2996) h1]; dsimp only [cond]
  rw [ble_t (b := 6131) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_t (b := 4832) h2]

private theorem getAtom_m06 {idx : ℕ} (h1 : 4832 < idx) (h2 : idx ≤ 6131) :
    getAtom idx = m06_atom (Nat.sub idx m06_atomStart) := by
  unfold getAtom
  rw [ble_t (b := 6899) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_f (b := 2996) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_t (b := 6131) h2]; dsimp only [cond]
  rw [ble_f (b := 4832) h1]

private theorem getAtom_m07 {idx : ℕ} (h1 : 6131 < idx) (h2 : idx ≤ 6452) :
    getAtom idx = m07_atom (Nat.sub idx m07_atomStart) := by
  unfold getAtom
  rw [ble_t (b := 6899) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_f (b := 2996) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_f (b := 6131) h1]; dsimp only [cond]
  rw [ble_t (b := 6452) h2]

private theorem getAtom_m08 {idx : ℕ} (h1 : 6452 < idx) (h2 : idx ≤ 6899) :
    getAtom idx = m08_atom (Nat.sub idx m08_atomStart) := by
  unfold getAtom
  rw [ble_t (b := 6899) h2]; dsimp only [cond]
  rw [ble_f (b := 2996) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_f (b := 6131) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_f (b := 6452) h1]

private theorem getAtom_m09 {idx : ℕ} (h1 : 6899 < idx) (h2 : idx ≤ 7359) :
    getAtom idx = m09_atom (Nat.sub idx m09_atomStart) := by
  unfold getAtom
  rw [ble_f (b := 6899) h1]; dsimp only [cond]
  rw [ble_t (b := 11096) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_t (b := 9339) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_t (b := 7359) h2]

private theorem getAtom_m10 {idx : ℕ} (h1 : 7359 < idx) (h2 : idx ≤ 9339) :
    getAtom idx = m10_atom (Nat.sub idx m10_atomStart) := by
  unfold getAtom
  rw [ble_f (b := 6899) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_t (b := 11096) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_t (b := 9339) h2]; dsimp only [cond]
  rw [ble_f (b := 7359) h1]

private theorem getAtom_m11 {idx : ℕ} (h1 : 9339 < idx) (h2 : idx ≤ 10984) :
    getAtom idx = m11_atom (Nat.sub idx m11_atomStart) := by
  unfold getAtom
  rw [ble_f (b := 6899) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_t (b := 11096) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_f (b := 9339) h1]; dsimp only [cond]
  rw [ble_t (b := 10984) h2]

private theorem getAtom_m12 {idx : ℕ} (h1 : 10984 < idx) (h2 : idx ≤ 11096) :
    getAtom idx = m12_atom (Nat.sub idx m12_atomStart) := by
  unfold getAtom
  rw [ble_f (b := 6899) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_t (b := 11096) h2]; dsimp only [cond]
  rw [ble_f (b := 9339) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_f (b := 10984) h1]

private theorem getAtom_m13 {idx : ℕ} (h1 : 11096 < idx) (h2 : idx ≤ 11232) :
    getAtom idx = m13_atom (Nat.sub idx m13_atomStart) := by
  unfold getAtom
  rw [ble_f (b := 6899) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_f (b := 11096) h1]; dsimp only [cond]
  rw [ble_t (b := 11403) (Nat.le_trans h2 (by decide))]; dsimp only [cond]
  rw [ble_t (b := 11232) h2]

private theorem getAtom_m14 {idx : ℕ} (h1 : 11232 < idx) (h2 : idx ≤ 11403) :
    getAtom idx = m14_atom (Nat.sub idx m14_atomStart) := by
  unfold getAtom
  rw [ble_f (b := 6899) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_f (b := 11096) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_t (b := 11403) h2]; dsimp only [cond]
  rw [ble_f (b := 11232) h1]

private theorem getAtom_m15 {idx : ℕ} (h1 : 11403 < idx) (h2 : idx ≤ 11852) :
    getAtom idx = m15_atom (Nat.sub idx m15_atomStart) := by
  unfold getAtom
  rw [ble_f (b := 6899) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_f (b := 11096) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_f (b := 11403) h1]; dsimp only [cond]
  rw [ble_t (b := 11852) h2]

private theorem getAtom_m16 {idx : ℕ} (h1 : 11852 < idx) :
    getAtom idx = m16_atom (Nat.sub idx m16_atomStart) := by
  unfold getAtom
  rw [ble_f (b := 6899) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_f (b := 11096) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_f (b := 11403) (Nat.lt_trans (by decide) h1)]; dsimp only [cond]
  rw [ble_f (b := 11852) h1]

private theorem getAtom_sound {g idx : ℕ} (hg : g < 27)
    (hlo : groupAtomStart g ≤ idx) (hhi : idx < groupAtomEnd g) :
    SegWordValid g (getAtom idx) := by
  have hlt : idx < 13599 := lt_of_lt_of_le hhi (groupAtomEnd_le_total ⟨g, hg⟩)
  by_cases b8 : idx ≤ 6899
  · by_cases b4 : idx ≤ 2996
    · by_cases b2 : idx ≤ 1158
      · by_cases b1 : idx ≤ 657
        · rw [getAtom_m01 b1]
          exact mark_file_sound m01_cover_ok m01_all_ok idx (Nat.zero_le idx) (by change idx < 658; omega) g hg hlo hhi
        · rw [getAtom_m02 (by omega) b2]
          exact mark_file_sound m02_cover_ok m02_all_ok idx (by change 658 ≤ idx; omega) (by change idx < 1159; omega) g hg hlo hhi
      · by_cases b3 : idx ≤ 2422
        · rw [getAtom_m03 (by omega) b3]
          exact mark_file_sound m03_cover_ok m03_all_ok idx (by change 1159 ≤ idx; omega) (by change idx < 2423; omega) g hg hlo hhi
        · rw [getAtom_m04 (by omega) b4]
          exact mark_file_sound m04_cover_ok m04_all_ok idx (by change 2423 ≤ idx; omega) (by change idx < 2997; omega) g hg hlo hhi
    · by_cases b6 : idx ≤ 6131
      · by_cases b5 : idx ≤ 4832
        · rw [getAtom_m05 (by omega) b5]
          exact mark_file_sound m05_cover_ok m05_all_ok idx (by change 2997 ≤ idx; omega) (by change idx < 4833; omega) g hg hlo hhi
        · rw [getAtom_m06 (by omega) b6]
          exact mark_file_sound m06_cover_ok m06_all_ok idx (by change 4833 ≤ idx; omega) (by change idx < 6132; omega) g hg hlo hhi
      · by_cases b7 : idx ≤ 6452
        · rw [getAtom_m07 (by omega) b7]
          exact mark_file_sound m07_cover_ok m07_all_ok idx (by change 6132 ≤ idx; omega) (by change idx < 6453; omega) g hg hlo hhi
        · rw [getAtom_m08 (by omega) b8]
          exact mark_file_sound m08_cover_ok m08_all_ok idx (by change 6453 ≤ idx; omega) (by change idx < 6900; omega) g hg hlo hhi
  · by_cases b12 : idx ≤ 11096
    · by_cases b10 : idx ≤ 9339
      · by_cases b9 : idx ≤ 7359
        · rw [getAtom_m09 (by omega) b9]
          exact mark_file_sound m09_cover_ok m09_all_ok idx (by change 6900 ≤ idx; omega) (by change idx < 7360; omega) g hg hlo hhi
        · rw [getAtom_m10 (by omega) b10]
          exact mark_file_sound m10_cover_ok m10_all_ok idx (by change 7360 ≤ idx; omega) (by change idx < 9340; omega) g hg hlo hhi
      · by_cases b11 : idx ≤ 10984
        · rw [getAtom_m11 (by omega) b11]
          exact mark_file_sound m11_cover_ok m11_all_ok idx (by change 9340 ≤ idx; omega) (by change idx < 10985; omega) g hg hlo hhi
        · rw [getAtom_m12 (by omega) b12]
          exact mark_file_sound m12_cover_ok m12_all_ok idx (by change 10985 ≤ idx; omega) (by change idx < 11097; omega) g hg hlo hhi
    · by_cases b14 : idx ≤ 11403
      · by_cases b13 : idx ≤ 11232
        · rw [getAtom_m13 (by omega) b13]
          exact mark_file_sound m13_cover_ok m13_all_ok idx (by change 11097 ≤ idx; omega) (by change idx < 11233; omega) g hg hlo hhi
        · rw [getAtom_m14 (by omega) b14]
          exact mark_file_sound m14_cover_ok m14_all_ok idx (by change 11233 ≤ idx; omega) (by change idx < 11404; omega) g hg hlo hhi
      · by_cases b15 : idx ≤ 11852
        · rw [getAtom_m15 (by omega) b15]
          exact mark_file_sound m15_cover_ok m15_all_ok idx (by change 11404 ≤ idx; omega) (by change idx < 11853; omega) g hg hlo hhi
        · rw [getAtom_m16 (by omega)]
          exact mark_file_sound m16_cover_ok m16_all_ok idx (by change 11853 ≤ idx; omega) (by change idx < 13599; omega) g hg hlo hhi

private theorem combineSeg_sound {g s1 s2 : ℕ}
    (h1 : s1 ≠ 0 → SegWordValid g s1) (h2 : s2 ≠ 0 → SegWordValid g s2)
    (hne : combineSeg s1 s2 ≠ 0) :
    SegWordValid g (combineSeg s1 s2) := by
  unfold combineSeg at hne ⊢; dsimp only at hne ⊢
  cases hz : (Nat.beq s1 0 || Nat.beq s2 0)
  · simp only [hz, Bool.cond_false] at hne ⊢
    have hs1 : s1 ≠ 0 := fun e => by rw [e] at hz; simp at hz
    have hs2 : s2 ≠ 0 := fun e => by rw [e] at hz; simp at hz
    obtain ⟨_, hlo1, hle1, hseg1⟩ := h1 hs1
    obtain ⟨_, hlo2, hle2, hseg2⟩ := h2 hs2
    set lo1 := atomLo s1; set hi1 := atomHi s1; set g1 := atomGap s1
    set lo2 := atomLo s2; set hi2 := atomHi s2; set g2 := atomGap s2
    have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
    have hsub : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
    simp only [hadd, hsub] at hne ⊢
    set diff := lo2 - hi1
    set g12 := bif Nat.ble g1 g2 then g2 else g1
    set gmax := bif Nat.ble g12 diff then diff else g12
    cases hok : (Nat.ble (hi1 + 1) lo2 && Nat.ble gmax 16383)
    · simp [hok] at hne
    · simp only [Bool.cond_true]
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok
      have hgmax : gmax = max (max g1 g2) diff := by
        have hg12 : g12 = max g1 g2 := by
          unfold g12; cases hc : Nat.ble g1 g2
          · simp only [Bool.cond_false]
            have : ¬(g1 ≤ g2) := fun e => by rw [Nat.ble_eq.mpr e] at hc; exact Bool.noConfusion hc
            exact (Nat.max_eq_left (by omega)).symm
          · simp only [Bool.cond_true]; exact (Nat.max_eq_right (Nat.ble_eq.mp hc)).symm
        unfold gmax; cases hc : Nat.ble g12 diff
        · simp only [Bool.cond_false]
          have : ¬(g12 ≤ diff) := fun e => by rw [Nat.ble_eq.mpr e] at hc; exact Bool.noConfusion hc
          rw [hg12]; exact (Nat.max_eq_left (by omega)).symm
        · simp only [Bool.cond_true]
          rw [← hg12]; exact (Nat.max_eq_right (Nat.ble_eq.mp hc)).symm
      have hlo1_lt : lo1 < 2 ^ 28 := by
        unfold lo1 atomLo; change (s1 &&& (2 ^ 28 - 1)) < 2 ^ 28
        rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
      have hhi2_lt : hi2 < 2 ^ 28 := by
        unfold hi2 atomHi; change ((s2 >>> 28) &&& (2 ^ 28 - 1)) < 2 ^ 28
        rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
      exact packAtom_valid hlo1 hlo1_lt hhi2_lt (by omega) (by omega)
        (by rw [hgmax]; exact realizesSeg_append hseg1 hseg2 (by omega))
  · simp [hz] at hne

private theorem mergeSmall_sound {g slot n : ℕ} (hg : g < 27)
    (hlo : groupAtomStart g ≤ slot) (hhi : slot + n ≤ groupAtomEnd g)
    (hne : mergeSmall slot n ≠ 0) :
    SegWordValid g (mergeSmall slot n) := by
  unfold mergeSmall at hne ⊢
  cases hn0 : Nat.beq n 0
  · simp only [hn0, Bool.cond_false] at hne ⊢
    have hn1 : 1 ≤ n := by
      have : n ≠ 0 := fun e => by rw [e] at hn0; exact Bool.noConfusion hn0
      omega
    have hrec : ∀ k, k ≤ n - 1 →
        (Nat.rec (motive := fun _ => ℕ) (getAtom slot)
          (fun i acc => combineSeg acc (getAtom (Nat.add slot (Nat.add i 1)))) k ≠ 0 →
        SegWordValid g (Nat.rec (motive := fun _ => ℕ) (getAtom slot)
          (fun i acc => combineSeg acc (getAtom (Nat.add slot (Nat.add i 1)))) k)) := by
      intro k hk; induction k with
      | zero => intro _; exact getAtom_sound hg hlo (by omega)
      | succ m ih =>
        intro hne'
        exact combineSeg_sound (ih (by omega))
          (fun _ => getAtom_sound hg (by change groupAtomStart g ≤ slot + (m + 1); omega)
            (by change slot + (m + 1) < groupAtomEnd g; omega)) hne'
    exact hrec (Nat.sub n 1) (le_refl _) hne
  · simp [hn0] at hne

private theorem mergeRange_sound {g slot len : ℕ} (hg : g < 27)
    (hlo : groupAtomStart g ≤ slot) (hhi : slot + len ≤ groupAtomEnd g)
    (hne : mergeRange slot len ≠ 0) :
    SegWordValid g (mergeRange slot len) := by
  unfold mergeRange at hne ⊢; dsimp only at hne ⊢
  set q := Nat.shiftRight len 6
  set r := Nat.land len 63
  have hqr : 64 * q + r = len := by
    have hq : q = len / 64 := Nat.shiftRight_eq_div_pow len 6
    have hr : r = len % 64 := by
      change len &&& (2 ^ 6 - 1) = len % 2 ^ 6; exact Nat.and_two_pow_sub_one_eq_mod len 6
    rw [hq, hr]; exact Nat.div_add_mod len 64
  cases hq0 : Nat.beq q 0
  · simp only [hq0, Bool.cond_false] at hne ⊢
    have hq1 : 1 ≤ q := by
      have : q ≠ 0 := fun e => by rw [e] at hq0; exact Bool.noConfusion hq0
      omega
    have hhead : ∀ k, k ≤ q - 1 →
        (Nat.rec (motive := fun _ => ℕ) (mergeSmall slot 64)
          (fun i acc => combineSeg acc (mergeSmall (Nat.add slot (Nat.mul 64 (Nat.add i 1))) 64)) k ≠ 0 →
        SegWordValid g (Nat.rec (motive := fun _ => ℕ) (mergeSmall slot 64)
          (fun i acc => combineSeg acc (mergeSmall (Nat.add slot (Nat.mul 64 (Nat.add i 1))) 64)) k)) := by
      intro k hk; induction k with
      | zero => intro hne'; exact mergeSmall_sound hg hlo (by omega) hne'
      | succ m ih =>
        intro hne'
        exact combineSeg_sound (ih (by omega))
          (fun hne2 => mergeSmall_sound hg (by change groupAtomStart g ≤ slot + 64 * (m + 1); omega)
            (by change slot + 64 * (m + 1) + 64 ≤ groupAtomEnd g; omega) hne2) hne'
    cases hr0 : Nat.beq r 0
    · simp only [hr0, Bool.cond_false] at hne ⊢
      exact combineSeg_sound (hhead (Nat.sub q 1) (le_refl _))
        (fun hne2 => mergeSmall_sound hg (by change groupAtomStart g ≤ slot + 64 * q; omega)
          (by change slot + 64 * q + r ≤ groupAtomEnd g; omega) hne2) hne
    · simp only [hr0, Bool.cond_true] at hne ⊢
      exact hhead (Nat.sub q 1) (le_refl _) hne
  · simp only [hq0, Bool.cond_true] at hne ⊢
    have : q = 0 := Nat.beq_eq.mp hq0
    exact mergeSmall_sound hg hlo (by omega) hne

private theorem atom_fields_land70 (cp : ℕ) :
    atomLo (cp &&& 0x3fffffffffffffffff) = atomLo cp ∧
    atomHi (cp &&& 0x3fffffffffffffffff) = atomHi cp ∧
    atomGap (cp &&& 0x3fffffffffffffffff) = atomGap cp := by
  have hm70 : (0x3fffffffffffffffff : ℕ) = 2 ^ 70 - 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k; unfold atomLo
    change ((cp &&& (0x3fffffffffffffffff)) &&& 268435455).testBit k = (cp &&& 268435455).testBit k
    rw [hm70, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      show (268435455 : ℕ) = 2 ^ 28 - 1 by decide, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 28 <;> simp [hk, show k < 28 → k < 70 by omega]
  · apply Nat.eq_of_testBit_eq; intro k; unfold atomHi
    change (((cp &&& (0x3fffffffffffffffff)) >>> 28) &&& 268435455).testBit k = ((cp >>> 28) &&& 268435455).testBit k
    rw [hm70, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      show (268435455 : ℕ) = 2 ^ 28 - 1 by decide, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 28 <;> simp [hk, show k < 28 → 28 + k < 70 by omega]
  · apply Nat.eq_of_testBit_eq; intro k; unfold atomGap
    change (((cp &&& (0x3fffffffffffffffff)) >>> 56) &&& 16383).testBit k = ((cp >>> 56) &&& 16383).testBit k
    rw [hm70, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      show (16383 : ℕ) = 2 ^ 14 - 1 by decide, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 14 <;> simp [hk, show k < 14 → 56 + k < 70 by omega]

theorem getComp_sound {cid : ℕ} (hcid : cid ≤ 10214) :
    let cp := getComp cid
    let g := field cp 70 31
    g < 27 ∧ 1 ≤ atomLo cp ∧ atomLo cp ≤ atomHi cp ∧
    RealizesSeg g (atomLo cp) (atomHi cp) (atomGap cp) := by
  dsimp only
  let c := Nat.shiftRight cid 7
  let i := Nat.land cid 127
  have hc_eq : c = cid / 128 := Nat.shiftRight_eq_div_pow cid 7
  have hi_eq : i = cid % 128 := by
    change cid &&& (2 ^ 7 - 1) = cid % 2 ^ 7; exact Nat.and_two_pow_sub_one_eq_mod cid 7
  have hc_le : c ≤ 79 := by omega
  have hi_lt : i < compChunkLen c := by
    unfold compChunkLen
    by_cases hc79 : c = 79
    · simp only [Nat.beq_eq.mpr hc79, Bool.cond_true]; omega
    · simp only [beq_eq_false hc79, Bool.cond_false]; omega
  have hchk := compChunk_ok c (Nat.ble_eq.mpr hc_le)
  unfold checkCompChunk at hchk
  have h1 := (nat_rec_bool_bif (fun i =>
    let spec := field (getCompChunk c) (Nat.mul 75 i) 0x7ffffffffffffffffff
    let want := Nat.land spec 0x3fffffffffffffffff
    let g := field spec 70 31
    let sl := field (getSlotChunk c) (Nat.mul 24 i) 0xffffff
    let slot := Nat.land sl 16383
    let len := field sl 14 1023
    Nat.ble g 26 && Nat.ble 1 len &&
      Nat.ble (groupAtomStart g) slot &&
      Nat.ble (Nat.add slot len) (groupAtomEnd g) &&
      Nat.beq (mergeRange slot len) want && Nat.ble 1 want) (compChunkLen c)).mp hchk i hi_lt
  dsimp only at h1
  have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  simp only [hadd, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h1
  rcases h1 with ⟨⟨⟨⟨⟨hg, _⟩, hslot_lo⟩, hslot_hi⟩, hmerge⟩, hwant_pos⟩
  have hcp_eq : field (getCompChunk c) (Nat.mul 75 i) 0x7ffffffffffffffffff = getComp cid := rfl
  rw [hcp_eq] at hg hslot_lo hslot_hi hmerge hwant_pos
  have hmr := mergeRange_sound (by omega) hslot_lo hslot_hi (by omega)
  rw [hmerge] at hmr
  obtain ⟨fl, fh, fg⟩ := atom_fields_land70 (getComp cid)
  obtain ⟨_, hlo1, hle, hseg⟩ := hmr
  rw [show Nat.land (getComp cid) 0x3fffffffffffffffff = getComp cid &&& 0x3fffffffffffffffff from rfl] at hlo1 hle hseg
  rw [fl] at hlo1 hle hseg
  rw [fh] at hle hseg
  rw [fg] at hseg
  exact ⟨by omega, hlo1, hle, hseg⟩

-- ============================================================
-- Section 5: Window & Full Coverage Soundness
-- ============================================================

private theorem catalog_entry_sound {rid : ℕ} (hrid : rid ≤ 1734) :
    let ct := getCat rid
    catT ct ≤ 2 ∧ 1 ≤ catLen ct ∧
    ∀ j, j < catLen ct →
      let ri := getCatRect (catOff ct + j)
      let rc := getRect ri
      ri ≤ 1113 ∧ rectT rc = catT ct ∧ rectZ rc = catZ ct ∧ 1 ≤ rectW rc ∧ 1 ≤ rectH rc := by
  have hall := catalog_ok
  unfold checkAllCatalog at hall
  simp only [Bool.and_eq_true] at hall
  have hentry : checkCatEntry rid = true := by
    by_cases hlt : rid < 1664
    · have h13 := (nat_rec_bool_and (fun c =>
        Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && checkCatEntry (Nat.add (Nat.mul 128 c) i)) 128) 13).mp hall.1 (rid / 128) (by omega)
      have h128 := (nat_rec_bool_and (fun i => checkCatEntry (Nat.add (Nat.mul 128 (rid / 128)) i)) 128).mp h13 (rid % 128) (Nat.mod_lt _ (by decide))
      have heq : Nat.add (Nat.mul 128 (rid / 128)) (rid % 128) = rid := Nat.div_add_mod rid 128
      rwa [heq] at h128
    · have h71 := (nat_rec_bool_and (fun i => checkCatEntry (Nat.add 1664 i)) 71).mp hall.2 (rid - 1664) (by omega)
      have heq : Nat.add 1664 (rid - 1664) = rid := by change 1664 + (rid - 1664) = rid; omega
      rwa [heq] at h71
  unfold checkCatEntry at hentry; dsimp only at hentry
  simp only [Bool.and_eq_true, Nat.ble_eq] at hentry
  rcases hentry with ⟨⟨⟨⟨ht, hn1⟩, _⟩, _⟩, hloop⟩
  have hcat_rec : ∀ k,
      Nat.rec (motive := fun _ => Bool) true
        (fun j acc =>
          let ri := getCatRect (Nat.add (catOff (getCat rid)) j)
          let rc := getRect ri
          acc && Nat.ble ri 1113 && Nat.beq (rectT rc) (catT (getCat rid)) &&
            Nat.beq (rectZ rc) (catZ (getCat rid)) &&
            Nat.ble 1 (rectW rc) && Nat.ble 1 (rectH rc)) k = true →
      ∀ j, j < k →
        let ri := getCatRect (catOff (getCat rid) + j)
        let rc := getRect ri
        ri ≤ 1113 ∧ rectT rc = catT (getCat rid) ∧ rectZ rc = catZ (getCat rid) ∧
        1 ≤ rectW rc ∧ 1 ≤ rectH rc := by
    intro k; induction k with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hm j hj
      dsimp only at hm
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hm
      rcases hm with ⟨⟨⟨⟨⟨hacc, hri⟩, hrt⟩, hrz⟩, hrw⟩, hrh⟩
      by_cases hjm : j = m
      · subst hjm; exact ⟨hri, hrt, hrz, hrw, hrh⟩
      · exact ih hacc j (by omega)
  exact ⟨ht, hn1, hcat_rec (catLen (getCat rid)) hloop⟩

private theorem addBasePos_sound {g t : ℕ} (hg : g < 27) (ht : t ≤ 2) :
    2 * Block5DAug.W0 (groupZ4 g) (groupZ5 g) ≤
      (pow9 (groupK g) - 1) * 59049 * (755 + 16 * templateKappa t) := by
  have h1 := (nat_rec_bool_and (fun g =>
    let delta := Nat.mul (Nat.sub (pow9 (groupK g)) 1) 59049
    let wval := Nat.add 495784 (Nat.add (Nat.mul 14832 (groupZ4 g)) (Nat.mul 14960 (groupZ5 g)))
    Nat.ble (Nat.mul 2 wval) (Nat.mul delta (Nat.add 755 (Nat.mul 16 2)))) 27).mp addBasePos_ok g hg
  dsimp only at h1
  rw [Nat.ble_eq] at h1
  change 2 * (495784 + (14832 * groupZ4 g + 14960 * groupZ5 g)) ≤
    (pow9 (groupK g) - 1) * 59049 * (755 + 16 * 2) at h1
  have hW0 : Block5DAug.W0 (groupZ4 g) (groupZ5 g) = 495784 + (14832 * groupZ4 g + 14960 * groupZ5 g) := by
    unfold Block5DAug.W0; ring
  have htk : 2 ≤ templateKappa t := by interval_cases t <;> decide
  have hle : 755 + 16 * 2 ≤ 755 + 16 * templateKappa t := by omega
  calc 2 * Block5DAug.W0 (groupZ4 g) (groupZ5 g)
      ≤ (pow9 (groupK g) - 1) * 59049 * (755 + 16 * 2) := by rw [hW0]; exact h1
    _ ≤ (pow9 (groupK g) - 1) * 59049 * (755 + 16 * templateKappa t) := Nat.mul_le_mul_left _ hle

private theorem pow9_eq {k : ℕ} (hk : k ≤ 4) : pow9 k = 9 ^ k := by
  interval_cases k <;> decide

private theorem rect_shift_hasCount
    {g t m f r rc : ℕ} (hg : g < 27) (ht : t ≤ 2)
    (hgood : isGoodCoeff m f = true)
    (hrect : BaseRectRealized (rectA rc) (rectB rc) (rectX rc) (rectY1024 rc) (rectW rc) (rectH rc)
      t (groupZ4 g) (groupZ5 g))
    (hfrw : f ≤ rectW rc) (hcrh : m - 2 * f ≤ rectH rc)
    (hsub_top :
      let k := groupK g
      let delta := (pow9 k - 1) * 59049
      let wval := Block5DAug.W0 (groupZ4 g) (groupZ5 g)
      let addBase := delta * (755 + 16 * templateKappa t) - 2 * wval
      let c := m - 2 * f
      let bAdd := delta * templateU t
      48 * (f * (rectB rc + bAdd + (rectY1024 rc + (rectH rc - 1)))) ≤
        m * (rectA rc + addBase) + 48 * (c * rectX rc + 1024 * f))
    (hmargin_hi :
      let k := groupK g
      let delta := (pow9 k - 1) * 59049
      let wval := Block5DAug.W0 (groupZ4 g) (groupZ5 g)
      let addBase := delta * (755 + 16 * templateKappa t) - 2 * wval
      let c := m - 2 * f
      let bAdd := delta * templateU t
      let top := m * (rectA rc + addBase) + 48 * (c * rectX rc + 1024 * f)
      let sub := 48 * (f * (rectB rc + bAdd + (rectY1024 rc + (rectH rc - 1))))
      let lo0 := top - sub
      let span48 := 48 * (c * (rectW rc - 1) + f * (rectH rc - 1))
      48 * ((c - 1) * (f - 1)) ≤ lo0 + span48)
    (hu_mod :
      let k := groupK g
      let delta := (pow9 k - 1) * 59049
      let wval := Block5DAug.W0 (groupZ4 g) (groupZ5 g)
      let addBase := delta * (755 + 16 * templateKappa t) - 2 * wval
      let c := m - 2 * f
      let bAdd := delta * templateU t
      let top := m * (rectA rc + addBase) + 48 * (c * rectX rc + 1024 * f)
      let sub := 48 * (f * (rectB rc + bAdd + (rectY1024 rc + (rectH rc - 1))))
      let lo0 := top - sub
      let margin48 := 48 * ((c - 1) * (f - 1))
      (lo0 + margin48) % 48 = r)
    {x : ℕ}
    (hx_lo :
      let k := groupK g
      let delta := (pow9 k - 1) * 59049
      let wval := Block5DAug.W0 (groupZ4 g) (groupZ5 g)
      let addBase := delta * (755 + 16 * templateKappa t) - 2 * wval
      let c := m - 2 * f
      let bAdd := delta * templateU t
      let top := m * (rectA rc + addBase) + 48 * (c * rectX rc + 1024 * f)
      let sub := 48 * (f * (rectB rc + bAdd + (rectY1024 rc + (rectH rc - 1))))
      let lo0 := top - sub
      let margin48 := 48 * ((c - 1) * (f - 1))
      lo0 + margin48 ≤ x)
    (hx_hi :
      let k := groupK g
      let delta := (pow9 k - 1) * 59049
      let wval := Block5DAug.W0 (groupZ4 g) (groupZ5 g)
      let addBase := delta * (755 + 16 * templateKappa t) - 2 * wval
      let c := m - 2 * f
      let bAdd := delta * templateU t
      let top := m * (rectA rc + addBase) + 48 * (c * rectX rc + 1024 * f)
      let sub := 48 * (f * (rectB rc + bAdd + (rectY1024 rc + (rectH rc - 1))))
      let lo0 := top - sub
      let margin48 := 48 * ((c - 1) * (f - 1))
      let span48 := 48 * (c * (rectW rc - 1) + f * (rectH rc - 1))
      x ≤ lo0 + span48 - margin48)
    (hx_mod : x % 48 = r)
    {dPos : ℕ} (hdPos : RealizesD g dPos) :
    HasCount (x + 48 * m * dPos) := by
  dsimp only at hsub_top hmargin_hi hu_mod hx_lo hx_hi
  obtain ⟨hm, hf, h3fm, hcop_mf, hq_prime⟩ := isGoodCoeff_sound hgood
  have hf_pos : 0 < f := by obtain ⟨k, rfl⟩ := hf; omega
  have hc_pos : 0 < m - 2 * f := by omega
  have hcop_cf : Nat.Coprime (m - 2 * f) f := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd (m - 2 * f) f ∣ m - 2 * f := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (m - 2 * f) f ∣ f := Nat.gcd_dvd_right _ _
    have hm_eq : m = (m - 2 * f) + 2 * f := by omega
    have h3 : Nat.gcd (m - 2 * f) f ∣ m := by
      conv_rhs => rw [hm_eq]
      exact Nat.dvd_add h1 (dvd_mul_of_dvd_right h2 2)
    have h4 : Nat.gcd (m - 2 * f) f ∣ Nat.gcd m f := Nat.dvd_gcd h3 h2
    rwa [hcop_mf.gcd_eq_one] at h4
  set k := groupK g
  set delta := (pow9 k - 1) * 59049
  set wval := Block5DAug.W0 (groupZ4 g) (groupZ5 g)
  set addBase := delta * (755 + 16 * templateKappa t) - 2 * wval
  set c := m - 2 * f
  set bAdd := delta * templateU t
  set top := m * (rectA rc + addBase) + 48 * (c * rectX rc + 1024 * f)
  set sub := 48 * (f * (rectB rc + bAdd + (rectY1024 rc + (rectH rc - 1))))
  set lo0 := top - sub
  set margin48 := 48 * ((c - 1) * (f - 1))
  set span48 := 48 * (c * (rectW rc - 1) + f * (rectH rc - 1))
  have hlo0_mod : lo0 % 48 = r := by
    have : (lo0 + margin48) % 48 = lo0 % 48 := by
      unfold margin48; rw [Nat.add_mul_mod_self_left]
    rw [← this]; exact hu_mod
  have hx_div48 : 48 ∣ (x - lo0) := by omega
  let v0 := (x - lo0) / 48
  have hx_eq : x = lo0 + 48 * v0 := by omega
  have hv0_lo : (c - 1) * (f - 1) ≤ v0 := by omega
  have hv0_hi : v0 + (c - 1) * (f - 1) ≤ c * (rectW rc - 1) + f * (rectH rc - 1) := by omega
  obtain ⟨i, j, hi_lt, hj_lt, hcf_eq⟩ :=
    OddSpectrum.rect_cover hc_pos hf_pos hcop_cf hfrw hcrh hv0_lo hv0_hi
  have hj_le : j ≤ rectH rc - 1 := by omega
  let j' := (rectH rc - 1) - j
  have hj'_lt : j' < rectH rc := by omega
  obtain ⟨P, A0, J0, hV, hz1, hz2, hz3, hz4, hkap, hu0, hM0, hM1, hA0, hJ0⟩ := hrect i j' hi_lt hj'_lt
  obtain ⟨Q, hQ⟩ := hdPos
  have hgp := group_props ⟨g, hg⟩
  have hpow9 : pow9 k = 9 ^ k := pow9_eq hgp.2.1
  have hadd_pos := addBasePos_sound hg ht
  have hAhat_eq : (A0 + addBase + 48 * dPos) + 2 * Block5DAug.W0 (Block5DAug.zCount (P.d 3)) (Block5DAug.zCount (P.d 4)) =
      A0 + (9 ^ k - 1) * 59049 * (755 + 16 * Block5DAug.kappa P) + 48 * dPos := by
    rw [hz3, hz4, hkap, ← hpow9]
    have hcancel : addBase + 2 * wval = delta * (755 + 16 * templateKappa t) := Nat.sub_add_cancel hadd_pos
    change A0 + addBase + 48 * dPos + 2 * wval = A0 + delta * (755 + 16 * templateKappa t) + 48 * dPos
    omega
  have ht_eq : (x + 48 * m * dPos) + 48 * f * (J0 + (9 ^ k - 1) * 59049 * Block5DAug.u0 P) =
      m * (A0 + addBase + 48 * dPos) := by
    rw [hu0, ← hpow9]
    change (x + 48 * m * dPos) + 48 * f * (J0 + bAdd) = m * (A0 + addBase + 48 * dPos)
    have hlo_sub : lo0 + sub = top := Nat.sub_add_cancel hsub_top
    have hc_add : c + 2 * f = m := by omega
    have hj_add : j' + j = rectH rc - 1 := by omega
    have hboth : (x + 48 * m * dPos) + 48 * f * (J0 + bAdd) + 48 * 1024 * f =
        m * (A0 + addBase + 48 * dPos) + 48 * 1024 * f := by
      have h1 : x = lo0 + 48 * (c * i + f * j) := by rw [hx_eq, hcf_eq]
      have h2 : 48 * f * (J0 + bAdd) + 48 * 1024 * f = 48 * f * ((J0 + 1024) + bAdd) := by ring
      rw [h1, Nat.add_assoc, h2, hJ0]
      have h3 : 48 * f * (rectB rc + 2 * (rectX rc + i) + rectY1024 rc + j' + bAdd) + 48 * (f * j) =
          sub + 48 * (2 * f) * (rectX rc + i) := by
        unfold sub
        calc 48 * f * (rectB rc + 2 * (rectX rc + i) + rectY1024 rc + j' + bAdd) + 48 * (f * j)
            = 48 * (f * (rectB rc + bAdd + (rectY1024 rc + (j' + j)))) + 48 * (2 * f) * (rectX rc + i) := by ring
          _ = 48 * (f * (rectB rc + bAdd + (rectY1024 rc + (rectH rc - 1)))) + 48 * (2 * f) * (rectX rc + i) := by rw [hj_add]
      calc lo0 + 48 * (c * i + f * j) + 48 * m * dPos + 48 * f * (rectB rc + 2 * (rectX rc + i) + rectY1024 rc + j' + bAdd)
          = lo0 + (48 * f * (rectB rc + 2 * (rectX rc + i) + rectY1024 rc + j' + bAdd) + 48 * (f * j)) +
            48 * c * i + 48 * m * dPos := by ring
        _ = (lo0 + sub) + 48 * (2 * f) * (rectX rc + i) + 48 * c * i + 48 * m * dPos := by rw [h3]; ring
        _ = top + 48 * (2 * f) * (rectX rc + i) + 48 * c * i + 48 * m * dPos := by rw [hlo_sub]
        _ = m * (rectA rc + addBase) + 48 * (c + 2 * f) * (rectX rc + i) + 48 * m * dPos + 48 * 1024 * f := by unfold top; ring
        _ = m * (rectA rc + addBase) + 48 * m * (rectX rc + i) + 48 * m * dPos + 48 * 1024 * f := by rw [hc_add]
        _ = m * ((rectA rc + 48 * (rectX rc + i)) + addBase + 48 * dPos) + 48 * 1024 * f := by ring
        _ = m * (A0 + addBase + 48 * dPos) + 48 * 1024 * f := by rw [hA0]
    omega
  exact Block5DAug.hasCount_aug5_dPos P hV hz1 hz2 Q hM0 hM1 (by rw [hz3, hz4]; exact hQ)
    m f hm hf h3fm hq_prime hAhat_eq ht_eq

private theorem gap_stitch_hasCount {g m r lo hi d0 d1 gap : ℕ}
    (hlo_le : lo ≤ hi) (hlo_mod : lo % 48 = r) (hhi_mod : hi % 48 = r)
    (hgap : 48 * m * gap ≤ (hi - lo) + 48)
    (hseg : RealizesSeg g d0 d1 gap)
    (hcov : ∀ x, lo ≤ x → x ≤ hi → x % 48 = r → ∀ dPos, RealizesD g dPos → HasCount (x + 48 * m * dPos)) :
    ∀ t, lo + 48 * m * d0 ≤ t → t ≤ hi + 48 * m * d1 → t % 48 = r → HasCount t := by
  obtain ⟨ds, hne, hhead, hlast, hreal, hchain⟩ := hseg
  have hsingle : ∀ d t, RealizesD g d → lo + 48 * m * d ≤ t → t ≤ hi + 48 * m * d → t % 48 = r → HasCount t := by
    intro d t hd h1 h2 hmod
    let x := t - 48 * m * d
    have hx_eq : x + 48 * m * d = t := by omega
    have hx_mod : x % 48 = r := by
      have : (x + 48 * (m * d)) % 48 = x % 48 := Nat.add_mul_mod_self_left x 48 (m * d)
      rw [← this, show x + 48 * (m * d) = t from by rw [← Nat.mul_assoc]; exact hx_eq]; exact hmod
    rw [← hx_eq]
    exact hcov x (by omega) (by omega) hx_mod d hd
  have hlist : ∀ (l : List ℕ) (a b : ℕ),
      l.head? = some a → l.getLast? = some b →
      (∀ d ∈ l, RealizesD g d) → SegChain gap l →
      ∀ t, lo + 48 * m * a ≤ t → t ≤ hi + 48 * m * b → t % 48 = r → HasCount t := by
    intro l; induction l with
    | nil => intro a _ hh; simp at hh
    | cons x xs ih =>
      intro a b hh hl hr hc t ht1 ht2 htmod
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
        exact hsingle x t (hr x List.mem_cons_self) ht1 ht2 htmod
      | cons y ys =>
        obtain ⟨hxy_le, hxy_diff, hc'⟩ := hc
        by_cases hle : t ≤ hi + 48 * m * x
        · exact hsingle x t (hr x List.mem_cons_self) ht1 hle htmod
        · have hge_step : hi + 48 * m * x + 48 ≤ t := by
            have hmod_hi : (hi + 48 * m * x) % 48 = r := by
              rw [show hi + 48 * m * x = hi + 48 * (m * x) by ring, Nat.add_mul_mod_self_left]; exact hhi_mod
            omega
          have hy_le : lo + 48 * m * y ≤ hi + 48 * m * x + 48 := by
            have hy_eq : y = x + (y - x) := by omega
            have hmul : 48 * m * (y - x) ≤ 48 * m * gap := Nat.mul_le_mul_left _ hxy_diff
            have : 48 * m * y = 48 * m * x + 48 * m * (y - x) := by rw [← Nat.mul_add, ← hy_eq]
            omega
          have hl' : (y :: ys).getLast? = some b := by simpa [List.getLast?_cons_cons] using hl
          exact ih y b rfl hl' (fun d hd => hr d (List.mem_cons_of_mem _ hd)) hc' t (le_trans hy_le hge_step) ht2 htmod
  exact hlist ds d0 d1 hhead hlast hreal hchain

private theorem advanceWin_zero (r wword : ℕ) : advanceWin r 0 wword = 0 := by
  unfold advanceWin advanceWinWith; simp

theorem advanceWin_sound (hJoin : JoinBase5Realized) {r p wword p' : ℕ}
    (hadv : advanceWin r p wword = p') (hp' : 1 ≤ p') (hp_mod : p % 48 = r) :
    1 ≤ p ∧ p ≤ p' ∧ p' % 48 = r ∧ ∀ t, p ≤ t → t < p' → t % 48 = r → HasCount t := by
  unfold advanceWin advanceWinWith at hadv; dsimp only at hadv
  set pid := Nat.land wword 16383
  set quot := field wword 14 127
  set half := field wword 21 511
  cases hcond1 : (Nat.ble 1 p && Nat.ble pid 15648)
  · simp [hcond1] at hadv; omega
  · simp only [hcond1, Bool.not_true, Bool.cond_false] at hadv
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcond1
    set pr := getPair pid
    set rid := Nat.land pr 2047
    set cid := field pr 11 16383
    cases hcond2 : (Nat.ble rid 1734 && Nat.ble cid 10214)
    · simp [hcond2] at hadv; omega
    · simp only [hcond2, Bool.not_true, Bool.cond_false] at hadv
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcond2
      set cp := getComp cid
      set d0 := atomLo cp
      set d1 := atomHi cp
      set gap := atomGap cp
      set g := field cp 70 31
      set ct := getCat rid
      set t := catT ct
      set z := catZ ct
      set rlen := catLen ct
      set roff := catOff ct
      cases hcond3 : (Nat.ble g 26 && Nat.ble t 2 && Nat.beq z (groupZ g) && Nat.ble 1 rlen)
      · simp [hcond3] at hadv; omega
      · simp only [hcond3, Bool.not_true, Bool.cond_false] at hadv
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcond3
        rcases hcond3 with ⟨⟨⟨hg26, ht2⟩, hz_eq⟩, hrlen1⟩
        have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
        have hsub : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
        have hmul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
        have hmod : ∀ a b : ℕ, Nat.mod a b = a % b := fun _ _ => rfl
        simp only [hadd, hsub, hmul, hmod] at hadv
        set k := groupK g
        set delta := (pow9 k - 1) * 59049
        set wval := 495784 + (14832 * groupZ4 g + 14960 * groupZ5 g)
        set addBase := delta * (755 + 16 * templateKappa t) - 2 * wval
        set r0 := getRect (getCatRect roff)
        set aBase0 := rectA r0 + addBase
        set m := 48 * quot + (inv48 (aBase0 % 48) * r) % 48
        set f := 1 + 2 * half
        cases hgood : isGoodCoeff m f
        · simp [hgood] at hadv; omega
        · simp only [hgood, Bool.not_true, Bool.cond_false] at hadv
          set c := m - 2 * f
          set margin48 := 48 * ((c - 1) * (f - 1))
          set bAdd := delta * templateU t
          let uStep : ℕ → UnionState → UnionState := fun j st =>
            bif !st.ok then st
            else
              let rc := getRect (getCatRect (roff + j))
              let rw := rectW rc
              let rh := rectH rc
              let abase := rectA rc + addBase
              let top := m * abase + 48 * (c * rectX rc + 1024 * f)
              let sub := 48 * (f * (rectB rc + bAdd + (rectY1024 rc + (rh - 1))))
              let lo0 := top - sub
              let u := lo0 + margin48
              let span48 := 48 * (c * (rw - 1) + f * (rh - 1))
              let hiTop := lo0 + span48
              let v := hiTop - margin48
              let okR := Nat.ble f rw && Nat.ble c rh && Nat.ble sub top && Nat.ble margin48 hiTop &&
                Nat.ble u v && Nat.beq (u % 48) r
              bif Nat.beq j 0 then ⟨u, v, okR⟩
              else
                let okJoin := okR && Nat.ble st.lo u && Nat.ble u (st.hi + 48) && Nat.ble st.hi v
                ⟨st.lo, v, okJoin⟩
          set uFin := Nat.rec (motive := fun _ => UnionState) ⟨0, 0, true⟩ uStep rlen
          set step := 48 * m
          set loD := uFin.lo + step * d0
          set hiD := uFin.hi + step * d1
          set gapOk := Nat.ble (step * gap) ((uFin.hi - uFin.lo) + 48)
          cases hfin : (uFin.ok && gapOk && Nat.ble loD p && Nat.ble p hiD)
          · simp [hfin] at hadv; omega
          · simp only [hfin, Bool.cond_true] at hadv
            simp only [Bool.and_eq_true, Nat.ble_eq] at hfin
            rcases hfin with ⟨⟨⟨huok, hgapOk⟩, hloD_p⟩, hp_hiD⟩
            have hcat := catalog_entry_sound hcond2.1
            have hgp := group_props ⟨g, by omega⟩
            have hW0_eq : wval = Block5DAug.W0 (groupZ4 g) (groupZ5 g) := by
              unfold wval Block5DAug.W0; ring
            have hUnion : ∀ n, n ≤ rlen →
                let st := Nat.rec (motive := fun _ => UnionState) ⟨0, 0, true⟩ uStep n
                1 ≤ n → st.ok = true →
                st.lo ≤ st.hi ∧ st.lo % 48 = r ∧ st.hi % 48 = r ∧
                ∀ x, st.lo ≤ x → x ≤ st.hi → x % 48 = r → ∀ dPos, RealizesD g dPos → HasCount (x + 48 * m * dPos) := by
              intro n hn; induction n with
              | zero => intro h; omega
              | succ j ih =>
                dsimp only; set st := Nat.rec (motive := fun _ => UnionState) ⟨0, 0, true⟩ uStep j
                intro _ hok
                cases hstok : st.ok
                · simp [uStep, hstok] at hok
                · dsimp only [uStep] at hok ⊢
                  rw [hstok] at hok ⊢
                  simp only [Bool.not_true, Bool.cond_false] at hok ⊢
                  set ri := getCatRect (roff + j)
                  set rc := getRect ri
                  have hj_lt : j < catLen (getCat rid) := by change j < rlen; omega
                  have hce := hcat.2.2 j hj_lt
                  have hri_lt : ri < 1114 := by
                    have hri_le := hce.1
                    change ri ≤ 1113 at hri_le
                    omega
                  have hbr := bankRect_realized hJoin hri_lt
                  dsimp only at hbr
                  have hrc_t : rectT rc = t := hce.2.1
                  have hrc_z : rectZ rc = groupZ g := hce.2.2.1.trans hz_eq
                  have hz5_le : groupZ5 g ≤ 7 := hgp.2.2.2.1
                  have hz4_eq : rectZ rc / 10 = groupZ4 g := by
                    rw [hrc_z]; unfold groupZ; change (10 * groupZ4 g + groupZ5 g) / 10 = groupZ4 g; omega
                  have hz5_eq : rectZ rc % 10 = groupZ5 g := by
                    rw [hrc_z]; unfold groupZ; change (10 * groupZ4 g + groupZ5 g) % 10 = groupZ5 g; omega
                  rw [hrc_t, hz4_eq, hz5_eq] at hbr
                  set abase := rectA rc + addBase
                  set top := m * abase + 48 * (c * rectX rc + 1024 * f)
                  set sub := 48 * (f * (rectB rc + bAdd + (rectY1024 rc + (rectH rc - 1))))
                  set lo0 := top - sub
                  set u := lo0 + margin48
                  set span48 := 48 * (c * (rectW rc - 1) + f * (rectH rc - 1))
                  set hiTop := lo0 + span48
                  set v := hiTop - margin48
                  have hrect_cov : f ≤ rectW rc → c ≤ rectH rc → sub ≤ top → margin48 ≤ hiTop → u ≤ v → u % 48 = r →
                      u ≤ v ∧ u % 48 = r ∧ v % 48 = r ∧
                      ∀ x, u ≤ x → x ≤ v → x % 48 = r → ∀ dPos, RealizesD g dPos → HasCount (x + 48 * m * dPos) := by
                    intro hfrw hcrh hsubtop hmhi huv humod
                    have hvmod : v % 48 = r := by
                      have h1 : (v + margin48) % 48 = v % 48 := by unfold margin48; rw [Nat.add_mul_mod_self_left]
                      have h2 : v + margin48 = lo0 + span48 := Nat.sub_add_cancel hmhi
                      have h3 : (lo0 + span48) % 48 = lo0 % 48 := by unfold span48; rw [Nat.add_mul_mod_self_left]
                      have h4 : (lo0 + margin48) % 48 = lo0 % 48 := by unfold margin48; rw [Nat.add_mul_mod_self_left]
                      rw [← h1, h2, h3, ← h4]; exact humod
                    refine ⟨huv, humod, hvmod, fun x hx1 hx2 hxmod dPos hdPos => ?_⟩
                    exact rect_shift_hasCount (by omega) ht2 hgood hbr hfrw hcrh
                      (by rw [← hW0_eq]; exact hsubtop) (by rw [← hW0_eq]; exact hmhi)
                      (by rw [← hW0_eq]; exact humod) (by rw [← hW0_eq]; exact hx1)
                      (by rw [← hW0_eq]; exact hx2) hxmod hdPos
                  cases j with
                  | zero =>
                    simp only [Nat.beq_refl, Bool.cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hok ⊢
                    rcases hok with ⟨⟨⟨⟨⟨hfrw, hcrh⟩, hsubtop⟩, hmhi⟩, huv⟩, humod⟩
                    exact hrect_cov hfrw hcrh hsubtop hmhi huv humod
                  | succ j' =>
                    have hne0 : Nat.beq (j' + 1) 0 = false := rfl
                    simp only [hne0, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hok ⊢
                    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hfrw, hcrh⟩, hsubtop⟩, hmhi⟩, huv⟩, humod⟩, hstlo_u⟩, hu_sthi⟩, hsthi_v⟩
                    obtain ⟨hprev_le, hprev_lo, hprev_hi, hprev_cov⟩ := ih (by omega) (by omega) hstok
                    obtain ⟨_, _, hvmod, hrc_cov⟩ := hrect_cov hfrw hcrh hsubtop hmhi huv humod
                    refine ⟨le_trans hprev_le hsthi_v, hprev_lo, hvmod, fun x hx1 hx2 hxmod dPos hdPos => ?_⟩
                    by_cases hle_prev : x ≤ st.hi
                    · exact hprev_cov x hx1 hle_prev hxmod dPos hdPos
                    · have hge_u : u ≤ x := by omega
                      exact hrc_cov x hge_u hx2 hxmod dPos hdPos
            obtain ⟨hu_le, hu_lo, hu_hi, hu_cov⟩ := hUnion rlen (le_refl rlen) hrlen1 huok
            obtain ⟨_, _, _, hcomp_seg⟩ := getComp_sound hcond2.2
            have hgap_le : 48 * m * atomGap (getComp cid) ≤
                ((Nat.rec (motive := fun _ => UnionState) ⟨0, 0, true⟩ uStep rlen).hi -
                  (Nat.rec (motive := fun _ => UnionState) ⟨0, 0, true⟩ uStep rlen).lo) + 48 := by
              unfold gapOk at hgapOk; exact Nat.ble_eq.mp hgapOk
            have hstitch := gap_stitch_hasCount hu_le hu_lo hu_hi hgap_le hcomp_seg hu_cov
            have hhiD_mod : hiD % 48 = r := by
              unfold hiD step
              rw [show uFin.hi + 48 * m * d1 = uFin.hi + 48 * (m * d1) by ring, Nat.add_mul_mod_self_left]
              exact hu_hi
            have hp'_eq : p' = hiD + 48 := hadv.symm
            have hloD_p' : (Nat.rec (motive := fun _ => UnionState) ⟨0, 0, true⟩ uStep rlen).lo + 48 * m * atomLo (getComp cid) ≤ p := hloD_p
            refine ⟨hcond1.1, by omega, by rw [hp'_eq, Nat.add_mod_right]; exact hhiD_mod, fun x hx1 hx2 hxmod => ?_⟩
            have hx_le_hiD : x ≤ (Nat.rec (motive := fun _ => UnionState) ⟨0, 0, true⟩ uStep rlen).hi + 48 * m * atomHi (getComp cid) := by
              change x ≤ hiD; omega
            exact hstitch x (le_trans hloD_p' hx1) hx_le_hiD hxmod

private theorem runWinChunk_sound (hJoin : JoinBase5Realized) {r start buf n fin : ℕ}
    (hrun : runWinChunk r start buf n = fin) (hfin : 1 ≤ fin) (hmod : start % 48 = r) :
    1 ≤ start ∧ start ≤ fin ∧ fin % 48 = r ∧
    ∀ t, start ≤ t → t < fin → t % 48 = r → HasCount t := by
  unfold runWinChunk at hrun
  have hstep : ∀ k q,
      Nat.rec (motive := fun _ => ℕ) start (fun i p => advanceWin r p (field buf (Nat.mul 30 i) 1073741823)) k = q →
      1 ≤ q →
      (k = 0 → start = q ∧ q % 48 = r) ∧
      (1 ≤ k → 1 ≤ start ∧ start ≤ q ∧ q % 48 = r ∧ ∀ t, start ≤ t → t < q → t % 48 = r → HasCount t) := by
    intro k; induction k with
    | zero =>
      intro q hq _; subst hq; exact ⟨fun _ => ⟨rfl, hmod⟩, fun h => by omega⟩
    | succ m ih =>
      intro q hq hq1
      dsimp only at hq
      set p := Nat.rec (motive := fun _ => ℕ) start (fun i p => advanceWin r p (field buf (Nat.mul 30 i) 1073741823)) m
      have hp1 : 1 ≤ p := by
        by_contra hp0
        have hpz : p = 0 := by omega
        rw [hpz, advanceWin_zero] at hq; omega
      have hih := ih p rfl hp1
      cases m with
      | zero =>
        obtain ⟨_, hpm⟩ := hih.1 rfl
        have hq' : advanceWin r start (field buf (Nat.mul 30 0) 1073741823) = q := hq
        have hpm' : start % 48 = r := hpm
        obtain ⟨h1, h2, h3, h4⟩ := advanceWin_sound hJoin hq' hq1 hpm'
        exact ⟨fun h => by omega, fun _ => ⟨h1, h2, h3, h4⟩⟩
      | succ m' =>
        obtain ⟨hs1, hsp, hpm, hcovp⟩ := hih.2 (by omega)
        obtain ⟨_, hpq, hqm, hcovq⟩ := advanceWin_sound hJoin hq hq1 hpm
        refine ⟨fun h => by omega, fun _ => ⟨hs1, le_trans hsp hpq, hqm, fun t ht1 ht2 htmod => ?_⟩⟩
        by_cases htp : t < p
        · exact hcovp t ht1 htp htmod
        · exact hcovq t (by omega) ht2 htmod
  cases n with
  | zero =>
    have heq : start = fin := hrun
    subst heq; exact ⟨hfin, le_refl _, hmod, fun _ h1 h2 => by omega⟩
  | succ m =>
    exact (hstep (m + 1) fin hrun hfin).2 (by omega)

private theorem runWinList_zero (r : ℕ) (chunks : List (ℕ × ℕ)) :
    runWinList r 0 chunks = 0 := by
  induction chunks with
  | nil => rfl
  | cons hd tl ih =>
    unfold runWinList
    have hcz : runWinChunk r 0 hd.1 hd.2 = 0 := by
      unfold runWinChunk; induction hd.2 with
      | zero => rfl
      | succ m ihm => dsimp only; rw [ihm, advanceWin_zero]
    rw [hcz]; exact ih

private theorem runWinList_sound (hJoin : JoinBase5Realized) {r start fin : ℕ}
    {chunks : List (ℕ × ℕ)} (hrun : runWinList r start chunks = fin)
    (hfin : 1 ≤ fin) (hmod : start % 48 = r) :
    start ≤ fin ∧ fin % 48 = r ∧ ∀ t, start ≤ t → t < fin → t % 48 = r → HasCount t := by
  induction chunks generalizing start with
  | nil =>
    unfold runWinList at hrun; subst hrun
    exact ⟨le_refl _, hmod, fun _ h1 h2 => by omega⟩
  | cons hd tl ih =>
    unfold runWinList at hrun
    set mid := runWinChunk r start hd.1 hd.2
    have hmid1 : 1 ≤ mid := by
      by_contra h0
      have hmz : mid = 0 := by omega
      rw [hmz, runWinList_zero] at hrun; omega
    obtain ⟨_, hsm, hmm, hcov1⟩ := runWinChunk_sound hJoin (rfl : runWinChunk r start hd.1 hd.2 = mid) hmid1 hmod
    obtain ⟨hmf, hfm, hcov2⟩ := ih hrun hmm
    refine ⟨le_trans hsm hmf, hfm, fun t ht1 ht2 htmod => ?_⟩
    by_cases htm : t < mid
    · exact hcov1 t ht1 htm htmod
    · exact hcov2 t (by omega) ht2 htmod

theorem bank_covered_of_join (hJoin : JoinBase5Realized) :
    ∀ t : ℕ, Nat.Coprime t 6 → 280010379325 ≤ t → t < 10 ^ 15 → OddSpectrum.HasCount t := by
  intro t hcop hlo hhi
  have h2 : t % 2 = 1 := by
    have : Nat.Coprime t 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 6)
    by_contra hne
    have h0 : t % 2 = 0 := by omega
    have hd : 2 ∣ Nat.gcd t 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 2)
    rw [this.gcd_eq_one] at hd; omega
  have h3 : t % 3 ≠ 0 := by
    have : Nat.Coprime t 3 := hcop.coprime_dvd_right (by decide : 3 ∣ 6)
    intro h0
    have hd : 3 ∣ Nat.gcd t 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 3)
    rw [this.gcd_eq_one] at hd; omega
  have hcases :
      t % 48 = 1 ∨ t % 48 = 5 ∨ t % 48 = 7 ∨ t % 48 = 11 ∨
      t % 48 = 13 ∨ t % 48 = 17 ∨ t % 48 = 19 ∨ t % 48 = 23 ∨
      t % 48 = 25 ∨ t % 48 = 29 ∨ t % 48 = 31 ∨ t % 48 = 35 ∨
      t % 48 = 37 ∨ t % 48 = 41 ∨ t % 48 = 43 ∨ t % 48 = 47 := by omega
  rcases hcases with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact (runWinList_sound hJoin cover_r1 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r5 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r7 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r11 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r13 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r17 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r19 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r23 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r25 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r29 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r31 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r35 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r37 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r41 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r43 (by omega) (by omega)).2.2 t (by omega) (by omega) hr
  · exact (runWinList_sound hJoin cover_r47 (by omega) (by omega)).2.2 t (by omega) (by omega) hr

private theorem list_getD_mem_rect {rs : List (ℕ × ℕ × ℕ × ℕ)} {k : ℕ}
    (h : 1 ≤ (rs.getD k (0, 0, 0, 0)).2.2.1) : rs.getD k (0, 0, 0, 0) ∈ rs := by
  by_cases hlt : k < rs.length
  · rw [List.getD_eq_getElem rs _ hlt]; exact List.getElem_mem hlt
  · rw [List.getD_eq_default rs _ (Nat.le_of_not_lt hlt)] at h; dsimp only at h; omega

theorem joinBase5Realized_ok : JoinBase5Realized := by
  intro t lid a b z4 z5 ht
  dsimp only
  intro hw _ hanc
  refine baseRectRealized_of_block5D fun i j hi hj => ?_
  interval_cases t
  · have hlr : Join.getLowRect (0 + 1) lid ∈ Join.lowRects1 := list_getD_mem_rect hw
    obtain ⟨c, d, sigma, h0, h13, h14, h24, hz1, hz2, hz3, hz4, hA, hJ⟩ :=
      Join.lowRect5_realized_up4 hanc hlr hi hj
    exact ⟨Join.mkLam Join.tpl1.l0 Join.tpl1.l1 Join.tpl1.l2, c, d, sigma, Join.dec3 Join.tpl1.evec,
      h0, h13, h14, h24, hz1, hz2, hz3, hz4, Join.tpl1_kappa, Join.tpl1_u0, hA, by omega⟩
  · have hlr : Join.getLowRect (1 + 1) lid ∈ Join.lowRects2 := list_getD_mem_rect hw
    obtain ⟨c, d, sigma, h0, h13, h14, h24, hz1, hz2, hz3, hz4, hA, hJ⟩ :=
      Join.lowRect5_realized_up0 hanc hlr hi hj
    exact ⟨Join.mkLam Join.tpl2.l0 Join.tpl2.l1 Join.tpl2.l2, c, d, sigma, Join.dec3 Join.tpl2.evec,
      h0, h13, h14, h24, hz1, hz2, hz3, hz4, Join.tpl2_kappa, Join.tpl2_u0, hA, by omega⟩
  · have hlr : Join.getLowRect (2 + 1) lid ∈ Join.lowRects3 := list_getD_mem_rect hw
    obtain ⟨c, d, sigma, h0, h13, h14, h24, hz1, hz2, hz3, hz4, hA, hJ⟩ :=
      Join.lowRect5_realized_ul20 hanc hlr hi hj
    exact ⟨Join.mkLam Join.tpl3.l0 Join.tpl3.l1 Join.tpl3.l2, c, d, sigma, Join.dec3 Join.tpl3.evec,
      h0, h13, h14, h24, hz1, hz2, hz3, hz4, Join.tpl3_kappa, Join.tpl3_u0, hA, by omega⟩

theorem bank_covered :
    ∀ (t : ℕ), t.Coprime 6 → 280010379325 ≤ t → t < 10 ^ 15 → OddSpectrum.HasCount t :=
  bank_covered_of_join joinBase5Realized_ok

end OddSpectrum.Bank
