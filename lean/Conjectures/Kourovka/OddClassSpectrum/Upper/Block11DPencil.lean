import Conjectures.Kourovka.OddClassSpectrum.Upper.Block11DKer

namespace OddSpectrum.Upper.Block11D

open OddSpectrum.Upper
open Matrix

-- Section 4: The (2n + 12)-Dimensional Alternating Pencil, Radical Decomposition & Drop Loss

section Pencil2n12
open scoped Classical

abbrev VecV (n : ℕ) := (Fin n → K) × (Fin n → K) × K × (Fin 11 → K)
abbrev VecW (n : ℕ) := (Fin n → K) × (Fin 3 → K)

def uVec (n : ℕ) : VecW n := (0, fun m => if m = 0 then 1 else 0)

theorem uVec_ne_zero (n : ℕ) : uVec n ≠ 0 := by
  intro h
  have h0 : (uVec n).2 0 = (0 : Fin 3 → K) 0 := congrFun (congrArg Prod.snd h) 0
  simp [uVec] at h0

def dualWFun (n : ℕ) (p : VecW n) : Module.Dual K (VecW n) where
  toFun q := (∑ i : Fin n, p.1 i * q.1 i) + ∑ m : Fin 3, p.2 m * q.2 m
  map_add' q1 q2 := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c q := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring

noncomputable def dualW (n : ℕ) : VecW n ≃ Module.Dual K (VecW n) :=
  Equiv.ofBijective (dualWFun n)
    ⟨fun p1 p2 h => by
      apply Prod.ext
      · ext i
        have hi := congrArg (fun f => f (Pi.single i (1 : K), 0)) h
        simp only [dualWFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero, Pi.single_apply, mul_ite, mul_one,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
        exact hi
      · ext m
        have hm := congrArg (fun f => f (0, Pi.single m (1 : K))) h
        simp only [dualWFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, zero_add, Pi.single_apply, mul_ite, mul_one,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hm
        exact hm,
     fun ξ => by
      refine ⟨(fun i => ξ (Pi.single i (1 : K), 0), fun m => ξ (0, Pi.single m (1 : K))), ?_⟩
      apply LinearMap.ext; intro q
      have hdecomp : q = (∑ i : Fin n, q.1 i • (Pi.single i (1 : K), (0 : Fin 3 → K))) +
          ∑ m : Fin 3, q.2 m • ((0 : Fin n → K), Pi.single m (1 : K)) := by
        apply Prod.ext
        · ext i; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · ext m; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp]
      simp only [dualWFun, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩

theorem dualW_apply (n : ℕ) (p q : VecW n) : dualW n p q = dualWFun n p q := rfl

theorem dualW_uVec (n : ℕ) (x : Fin n → K) (y : Fin 3 → K) :
    dualW n (x, y) (uVec n) = y 0 := by
  rw [dualW_apply]
  simp [dualWFun, uVec]

theorem dualW_smul (n : ℕ) (s : K) (x : Fin n → K) (y : Fin 3 → K) :
    dualW n (s • x, s • y) = s • dualW n (x, y) := by
  apply LinearMap.ext; intro q
  simp only [LinearMap.smul_apply, smul_eq_mul, dualW_apply, dualWFun, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.smul_apply, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring

def xPrev {n : ℕ} (x : Fin n → K) (i : Fin n) : K :=
  if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0

def dirAt {n : ℕ} (wDir : Fin n → Fin 8) (i : Fin n) : Fin 11 → K :=
  dir ⟨(wDir i).val, by omega⟩

def offVec {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (x : Fin n → K) (y : Fin 3 → K) (e : Fin 11) : K :=
  (∑ m : Fin 3, y m * lamMat m e) +
    if h : e.val < 9 then ∑ i : Fin n, coeff i ⟨e.val, h⟩ * dirAt wDir i e * x i else 0

def bilTerm (x1 y1 x2 y2 : K) : K := x1 * y2 - y1 * x2

private theorem bilTerm_add_right (x1 y1 x2 y2 x3 y3 : K) :
    bilTerm x1 y1 (x2 + x3) (y2 + y3) = bilTerm x1 y1 x2 y2 + bilTerm x1 y1 x3 y3 := by
  unfold bilTerm; ring

private theorem bilTerm_smul_right (c x1 y1 x2 y2 : K) :
    bilTerm x1 y1 (c * x2) (c * y2) = c * bilTerm x1 y1 x2 y2 := by
  unfold bilTerm; ring

private theorem bilTerm_add_left (x1 y1 x2 y2 x3 y3 : K) :
    bilTerm (x1 + x2) (y1 + y2) x3 y3 = bilTerm x1 y1 x3 y3 + bilTerm x2 y2 x3 y3 := by
  unfold bilTerm; ring

private theorem bilTerm_smul_left (c x1 y1 x2 y2 : K) :
    bilTerm (c * x1) (c * y1) x2 y2 = c * bilTerm x1 y1 x2 y2 := by
  unfold bilTerm; ring

private theorem bilTerm_self (x y : K) : bilTerm x y x y = 0 := by
  unfold bilTerm; ring

def pencilBAppGen {n : ℕ} (dVec : Fin n → Fin 11 → K) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (Emat : Fin 3 → Matrix (Fin 11) (Fin 11) K) (v1 v2 : VecV n) : VecW n :=
  let a1 := v1.1; let b1 := v1.2.1; let z1 := v1.2.2.1; let r1 := v1.2.2.2
  let a2 := v2.1; let b2 := v2.2.1; let z2 := v2.2.2.1; let r2 := v2.2.2.2
  (fun i =>
    bilTerm (a1 i) (b1 i) (a2 i) (b2 i) +
    (if h : i.val + 1 < n then
      let i' : Fin n := ⟨i.val + 1, h⟩
      bilTerm z1 (b1 i') z2 (b2 i') +
        ∑ e : Fin 11, dVec i' e * bilTerm (a1 i') (r1 e) (a2 i') (r2 e)
    else 0) +
    ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ *
      bilTerm z1 (r1 ⟨e.val, by omega⟩) z2 (r2 ⟨e.val, by omega⟩),
   fun m =>
    (∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) z2 (r2 e)) +
    ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * r2 q)

private theorem pencilBAppGen_add_right {n : ℕ} (dVec : Fin n → Fin 11 → K) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (Emat : Fin 3 → Matrix (Fin 11) (Fin 11) K) (v1 u w : VecV n) :
    pencilBAppGen dVec coeff lamMat Emat v1 (u + w) =
      pencilBAppGen dVec coeff lamMat Emat v1 u + pencilBAppGen dVec coeff lamMat Emat v1 w := by
  rcases v1 with ⟨a1, b1, z1, r1⟩; rcases u with ⟨ua, ub, uz, ur⟩; rcases w with ⟨wa, wb, wz, wr⟩
  apply Prod.ext
  · ext i
    change bilTerm (a1 i) (b1 i) (ua i + wa i) (ub i + wb i) +
      (if h : i.val + 1 < n then bilTerm z1 (b1 ⟨i.val + 1, h⟩) (uz + wz) (ub ⟨i.val + 1, h⟩ + wb ⟨i.val + 1, h⟩) +
        ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (a1 ⟨i.val + 1, h⟩) (r1 e) (ua ⟨i.val + 1, h⟩ + wa ⟨i.val + 1, h⟩) (ur e + wr e) else 0) +
      (∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm z1 (r1 ⟨e.val, by omega⟩) (uz + wz) (ur ⟨e.val, by omega⟩ + wr ⟨e.val, by omega⟩)) =
      (bilTerm (a1 i) (b1 i) (ua i) (ub i) +
        (if h : i.val + 1 < n then bilTerm z1 (b1 ⟨i.val + 1, h⟩) uz (ub ⟨i.val + 1, h⟩) +
          ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (a1 ⟨i.val + 1, h⟩) (r1 e) (ua ⟨i.val + 1, h⟩) (ur e) else 0) +
        ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm z1 (r1 ⟨e.val, by omega⟩) uz (ur ⟨e.val, by omega⟩)) +
      (bilTerm (a1 i) (b1 i) (wa i) (wb i) +
        (if h : i.val + 1 < n then bilTerm z1 (b1 ⟨i.val + 1, h⟩) wz (wb ⟨i.val + 1, h⟩) +
          ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (a1 ⟨i.val + 1, h⟩) (r1 e) (wa ⟨i.val + 1, h⟩) (wr e) else 0) +
        ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm z1 (r1 ⟨e.val, by omega⟩) wz (wr ⟨e.val, by omega⟩))
    simp_rw [bilTerm_add_right, mul_add, Finset.sum_add_distrib]
    by_cases h : i.val + 1 < n
    · simp only [dite_eq_left h]; ring
    · simp only [dite_eq_right h]; ring
  · ext m
    change (∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) (uz + wz) (ur e + wr e)) +
      (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * (ur q + wr q)) =
      ((∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) uz (ur e)) +
        ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * ur q) +
      ((∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) wz (wr e)) +
        ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * wr q)
    have hL : (∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) (uz + wz) (ur e + wr e)) =
        (∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) uz (ur e)) +
        (∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) wz (wr e)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => by rw [bilTerm_add_right, mul_add]
    have hE : (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * (ur q + wr q)) =
        (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * ur q) +
        (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * wr q) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hL, hE]; ring

private theorem pencilBAppGen_smul_right {n : ℕ} (dVec : Fin n → Fin 11 → K) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (Emat : Fin 3 → Matrix (Fin 11) (Fin 11) K) (c : K) (v1 u : VecV n) :
    pencilBAppGen dVec coeff lamMat Emat v1 (c • u) = c • pencilBAppGen dVec coeff lamMat Emat v1 u := by
  rcases v1 with ⟨a1, b1, z1, r1⟩; rcases u with ⟨ua, ub, uz, ur⟩
  apply Prod.ext
  · ext i
    change bilTerm (a1 i) (b1 i) (c * ua i) (c * ub i) +
      (if h : i.val + 1 < n then bilTerm z1 (b1 ⟨i.val + 1, h⟩) (c * uz) (c * ub ⟨i.val + 1, h⟩) +
        ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (a1 ⟨i.val + 1, h⟩) (r1 e) (c * ua ⟨i.val + 1, h⟩) (c * ur e) else 0) +
      (∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm z1 (r1 ⟨e.val, by omega⟩) (c * uz) (c * ur ⟨e.val, by omega⟩)) =
      c * (bilTerm (a1 i) (b1 i) (ua i) (ub i) +
        (if h : i.val + 1 < n then bilTerm z1 (b1 ⟨i.val + 1, h⟩) uz (ub ⟨i.val + 1, h⟩) +
          ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (a1 ⟨i.val + 1, h⟩) (r1 e) (ua ⟨i.val + 1, h⟩) (ur e) else 0) +
        ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm z1 (r1 ⟨e.val, by omega⟩) uz (ur ⟨e.val, by omega⟩))
    simp_rw [bilTerm_smul_right, mul_left_comm _ c, ← Finset.mul_sum]
    by_cases h : i.val + 1 < n
    · simp only [dite_eq_left h]; ring
    · simp only [dite_eq_right h]; ring
  · ext m
    change (∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) (c * uz) (c * ur e)) +
      (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * (c * ur q)) =
      c * ((∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) uz (ur e)) +
        ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * ur q)
    have hL : (∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) (c * uz) (c * ur e)) =
        c * ∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) uz (ur e) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by rw [bilTerm_smul_right]; ring
    have hE : (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * (c * ur q)) =
        c * ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * ur q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hL, hE]; ring

private theorem pencilBAppGen_add_left {n : ℕ} (dVec : Fin n → Fin 11 → K) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (Emat : Fin 3 → Matrix (Fin 11) (Fin 11) K) (u w v2 : VecV n) :
    pencilBAppGen dVec coeff lamMat Emat (u + w) v2 =
      pencilBAppGen dVec coeff lamMat Emat u v2 + pencilBAppGen dVec coeff lamMat Emat w v2 := by
  rcases u with ⟨ua, ub, uz, ur⟩; rcases w with ⟨wa, wb, wz, wr⟩; rcases v2 with ⟨a2, b2, z2, r2⟩
  apply Prod.ext
  · ext i
    change bilTerm (ua i + wa i) (ub i + wb i) (a2 i) (b2 i) +
      (if h : i.val + 1 < n then bilTerm (uz + wz) (ub ⟨i.val + 1, h⟩ + wb ⟨i.val + 1, h⟩) z2 (b2 ⟨i.val + 1, h⟩) +
        ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (ua ⟨i.val + 1, h⟩ + wa ⟨i.val + 1, h⟩) (ur e + wr e) (a2 ⟨i.val + 1, h⟩) (r2 e) else 0) +
      (∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm (uz + wz) (ur ⟨e.val, by omega⟩ + wr ⟨e.val, by omega⟩) z2 (r2 ⟨e.val, by omega⟩)) =
      (bilTerm (ua i) (ub i) (a2 i) (b2 i) +
        (if h : i.val + 1 < n then bilTerm uz (ub ⟨i.val + 1, h⟩) z2 (b2 ⟨i.val + 1, h⟩) +
          ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (ua ⟨i.val + 1, h⟩) (ur e) (a2 ⟨i.val + 1, h⟩) (r2 e) else 0) +
        ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm uz (ur ⟨e.val, by omega⟩) z2 (r2 ⟨e.val, by omega⟩)) +
      (bilTerm (wa i) (wb i) (a2 i) (b2 i) +
        (if h : i.val + 1 < n then bilTerm wz (wb ⟨i.val + 1, h⟩) z2 (b2 ⟨i.val + 1, h⟩) +
          ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (wa ⟨i.val + 1, h⟩) (wr e) (a2 ⟨i.val + 1, h⟩) (r2 e) else 0) +
        ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm wz (wr ⟨e.val, by omega⟩) z2 (r2 ⟨e.val, by omega⟩))
    simp_rw [bilTerm_add_left, mul_add, Finset.sum_add_distrib]
    by_cases h : i.val + 1 < n
    · simp only [dite_eq_left h]; ring
    · simp only [dite_eq_right h]; ring
  · ext m
    change (∑ e : Fin 11, lamMat m e * bilTerm (uz + wz) (ur e + wr e) z2 (r2 e)) +
      (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * (ur p + wr p) * r2 q) =
      ((∑ e : Fin 11, lamMat m e * bilTerm uz (ur e) z2 (r2 e)) +
        ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * ur p * r2 q) +
      ((∑ e : Fin 11, lamMat m e * bilTerm wz (wr e) z2 (r2 e)) +
        ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * wr p * r2 q)
    have hL : (∑ e : Fin 11, lamMat m e * bilTerm (uz + wz) (ur e + wr e) z2 (r2 e)) =
        (∑ e : Fin 11, lamMat m e * bilTerm uz (ur e) z2 (r2 e)) +
        (∑ e : Fin 11, lamMat m e * bilTerm wz (wr e) z2 (r2 e)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => by rw [bilTerm_add_left, mul_add]
    have hE : (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * (ur p + wr p) * r2 q) =
        (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * ur p * r2 q) +
        (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * wr p * r2 q) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hL, hE]; ring

private theorem pencilBAppGen_smul_left {n : ℕ} (dVec : Fin n → Fin 11 → K) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (Emat : Fin 3 → Matrix (Fin 11) (Fin 11) K) (c : K) (u v2 : VecV n) :
    pencilBAppGen dVec coeff lamMat Emat (c • u) v2 = c • pencilBAppGen dVec coeff lamMat Emat u v2 := by
  rcases u with ⟨ua, ub, uz, ur⟩; rcases v2 with ⟨a2, b2, z2, r2⟩
  apply Prod.ext
  · ext i
    change bilTerm (c * ua i) (c * ub i) (a2 i) (b2 i) +
      (if h : i.val + 1 < n then bilTerm (c * uz) (c * ub ⟨i.val + 1, h⟩) z2 (b2 ⟨i.val + 1, h⟩) +
        ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (c * ua ⟨i.val + 1, h⟩) (c * ur e) (a2 ⟨i.val + 1, h⟩) (r2 e) else 0) +
      (∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm (c * uz) (c * ur ⟨e.val, by omega⟩) z2 (r2 ⟨e.val, by omega⟩)) =
      c * (bilTerm (ua i) (ub i) (a2 i) (b2 i) +
        (if h : i.val + 1 < n then bilTerm uz (ub ⟨i.val + 1, h⟩) z2 (b2 ⟨i.val + 1, h⟩) +
          ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (ua ⟨i.val + 1, h⟩) (ur e) (a2 ⟨i.val + 1, h⟩) (r2 e) else 0) +
        ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm uz (ur ⟨e.val, by omega⟩) z2 (r2 ⟨e.val, by omega⟩))
    simp_rw [bilTerm_smul_left, mul_left_comm _ c, ← Finset.mul_sum]
    by_cases h : i.val + 1 < n
    · simp only [dite_eq_left h]; ring
    · simp only [dite_eq_right h]; ring
  · ext m
    change (∑ e : Fin 11, lamMat m e * bilTerm (c * uz) (c * ur e) z2 (r2 e)) +
      (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * (c * ur p) * r2 q) =
      c * ((∑ e : Fin 11, lamMat m e * bilTerm uz (ur e) z2 (r2 e)) +
        ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * ur p * r2 q)
    have hL : (∑ e : Fin 11, lamMat m e * bilTerm (c * uz) (c * ur e) z2 (r2 e)) =
        c * ∑ e : Fin 11, lamMat m e * bilTerm uz (ur e) z2 (r2 e) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by rw [bilTerm_smul_left]; ring
    have hE : (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * (c * ur p) * r2 q) =
        c * ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * ur p * r2 q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hL, hE]; ring

def pencilBGen {n : ℕ} (dVec : Fin n → Fin 11 → K) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (Emat : Fin 3 → Matrix (Fin 11) (Fin 11) K) :
    VecV n →ₗ[K] VecV n →ₗ[K] VecW n where
  toFun v1 :=
    { toFun := fun v2 => pencilBAppGen dVec coeff lamMat Emat v1 v2
      map_add' := pencilBAppGen_add_right dVec coeff lamMat Emat v1
      map_smul' := fun c u => pencilBAppGen_smul_right dVec coeff lamMat Emat c v1 u }
  map_add' u w := LinearMap.ext fun v2 => pencilBAppGen_add_left dVec coeff lamMat Emat u w v2
  map_smul' c u := LinearMap.ext fun v2 => pencilBAppGen_smul_left dVec coeff lamMat Emat c u v2

def pencilB {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) : VecV n →ₗ[K] VecV n →ₗ[K] VecW n :=
  pencilBGen (dirAt wDir) coeff lamMat E11_basis

theorem pencilB_alt {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (v : VecV n) :
    pencilB wDir coeff lamMat v v = 0 := by
  have halt : ∀ (dVec : Fin n → Fin 11 → K) (Emat : Fin 3 → Matrix (Fin 11) (Fin 11) K)
      (_hsk : ∀ m i j, Emat m j i = -Emat m i j),
      pencilBGen dVec coeff lamMat Emat v v = 0 := by
    intro dVec Emat hsk
    rcases v with ⟨a, b, z, r⟩
    apply Prod.ext
    · ext i
      change bilTerm (a i) (b i) (a i) (b i) +
        (if h : i.val + 1 < n then bilTerm z (b ⟨i.val + 1, h⟩) z (b ⟨i.val + 1, h⟩) +
          ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (a ⟨i.val + 1, h⟩) (r e) (a ⟨i.val + 1, h⟩) (r e) else 0) +
        (∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm z (r ⟨e.val, by omega⟩) z (r ⟨e.val, by omega⟩)) = 0
      simp only [bilTerm_self, mul_zero, Finset.sum_const_zero, add_zero, dite_eq_ite, ite_self]
    · ext m
      change (∑ e : Fin 11, lamMat m e * bilTerm z (r e) z (r e)) +
        (∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r p * r q) = 0
      simp only [bilTerm_self, mul_zero, Finset.sum_const_zero, zero_add]
      exact skew_quad_zero (Emat m) (hsk m) r
  exact halt (dirAt wDir) E11_basis E11_basis_skew

def centralH (n : ℕ) : VecV n →ₗ[K] VecW n where
  toFun v := v.2.2.1 • uVec n
  map_add' u w := add_smul u.2.2.1 w.2.2.1 (uVec n)
  map_smul' c v := mul_smul c v.2.2.1 (uVec n)

theorem centralH_ne_zero (n : ℕ) : centralH n ≠ 0 := by
  intro h
  have h1 := congrArg (fun f => f ((0, 0, (1 : K), 0) : VecV n)) h
  simp only [centralH, LinearMap.coe_mk, AddHom.coe_mk, one_smul, LinearMap.zero_apply] at h1
  exact uVec_ne_zero n h1

private theorem sum_xPrev_shift {n : ℕ} (x f : Fin n → K) :
    (∑ i : Fin n, x i * (if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0)) =
      ∑ i : Fin n, xPrev x i * f i := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hlast : ¬((Fin.last m).val + 1 < m + 1) := by simp
    have hfirst : xPrev x 0 = 0 := by simp [xPrev]
    rw [dite_eq_right hlast, mul_zero, add_zero, hfirst, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlt : j.castSucc.val + 1 < m + 1 := by simp [j.isLt]
    have hpos : 0 < j.succ.val := Nat.succ_pos _
    rw [dite_eq_left hlt]; simp only [xPrev, dite_eq_left hpos]; congr 2

private theorem sum_Emat_mulVec (Emat : Fin 3 → Matrix (Fin 11) (Fin 11) K)
    (Ey : Matrix (Fin 11) (Fin 11) K) (y : Fin 3 → K)
    (hEy : ∀ p q, Ey p q = ∑ m : Fin 3, y m * Emat m p q) (r1 r2 : Fin 11 → K) :
    (∑ m : Fin 3, y m * ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * r2 q) =
      ∑ p : Fin 11, r1 p * (Ey *ᵥ r2) p := by
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hEy p q, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem sum_offVec_gen {n : ℕ} (dVec : Fin n → Fin 11 → K) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (x : Fin n → K) (y : Fin 3 → K) (g : Fin 11 → K) :
    (∑ i : Fin n, x i * ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * g ⟨e.val, by omega⟩) +
    (∑ m : Fin 3, y m * ∑ e : Fin 11, lamMat m e * g e) =
    ∑ e : Fin 11, ((∑ m : Fin 3, y m * lamMat m e) +
      if h : e.val < 9 then ∑ i : Fin n, coeff i ⟨e.val, h⟩ * dVec i e * x i else 0) * g e := by
  have h9 : (∑ i : Fin n, x i * ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * g ⟨e.val, by omega⟩) =
      ∑ e : Fin 11, (if h : e.val < 9 then ∑ i : Fin n, coeff i ⟨e.val, h⟩ * dVec i e * x i else 0) * g e := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    have hsplit : (∑ e : Fin 11, (if h : e.val < 9 then ∑ i : Fin n, coeff i ⟨e.val, h⟩ * dVec i e * x i else 0) * g e) =
        ∑ e : Fin 9, (∑ i : Fin n, coeff i e * dVec i ⟨e.val, by omega⟩ * x i) * g ⟨e.val, by omega⟩ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Fin 11 => e.val < 9)]
      have h2 : (∑ e ∈ Finset.univ.filter (fun e : Fin 11 => ¬e.val < 9),
          (if h : e.val < 9 then ∑ i : Fin n, coeff i ⟨e.val, h⟩ * dVec i e * x i else 0) * g e) = 0 :=
        Finset.sum_eq_zero fun e he => by rw [dite_eq_right (Finset.mem_filter.mp he).2, zero_mul]
      rw [h2, add_zero]
      refine (Finset.sum_nbij (fun e : Fin 9 => (⟨e.val, by omega⟩ : Fin 11)) ?_ ?_ ?_ ?_).symm
      · intro e _; simp [e.isLt]
      · intro e1 _ e2 _ h; exact Fin.ext (congrArg (fun t : Fin 11 => t.val) h)
      · intro e he; exact ⟨⟨e.val, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro e _; rw [dite_eq_left e.isLt]
    rw [hsplit]
    exact Finset.sum_congr rfl fun e _ => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hlam : (∑ m : Fin 3, y m * ∑ e : Fin 11, lamMat m e * g e) =
      ∑ e : Fin 11, (∑ m : Fin 3, y m * lamMat m e) * g e := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  rw [h9, hlam, add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dualW_pencilBGen_part2 {n : ℕ} (dVec : Fin n → Fin 11 → K) (x : Fin n → K)
    (a1 b1 a2 b2 : Fin n → K) (z1 z2 : K) (r1 r2 : Fin 11 → K) :
    (∑ i : Fin n, xPrev x i * (bilTerm z1 (b1 i) z2 (b2 i) +
        ∑ e : Fin 11, dVec i e * bilTerm (a1 i) (r1 e) (a2 i) (r2 e))) =
      z1 * (∑ i : Fin n, xPrev x i * b2 i) - (∑ i : Fin n, b1 i * (xPrev x i * z2)) +
      (∑ i : Fin n, a1 i * (xPrev x i * dotProduct (dVec i) r2)) -
      (∑ e : Fin 11, r1 e * ∑ i : Fin n, xPrev x i * dVec i e * a2 i) := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h2a : (∑ i : Fin n, xPrev x i * bilTerm z1 (b1 i) z2 (b2 i)) =
      z1 * (∑ i : Fin n, xPrev x i * b2 i) - (∑ i : Fin n, b1 i * (xPrev x i * z2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by unfold bilTerm; ring
  have h2b : (∑ i : Fin n, xPrev x i * ∑ e : Fin 11, dVec i e * bilTerm (a1 i) (r1 e) (a2 i) (r2 e)) =
      (∑ i : Fin n, a1 i * (xPrev x i * dotProduct (dVec i) r2)) -
      (∑ e : Fin 11, r1 e * ∑ i : Fin n, xPrev x i * dVec i e * a2 i) := by
    have hs : (∑ i : Fin n, xPrev x i * ∑ e : Fin 11, dVec i e * bilTerm (a1 i) (r1 e) (a2 i) (r2 e)) =
        (∑ i : Fin n, ∑ e : Fin 11, a1 i * (xPrev x i * (dVec i e * r2 e))) -
        (∑ i : Fin n, ∑ e : Fin 11, r1 e * (xPrev x i * dVec i e * a2 i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by unfold bilTerm; ring
    rw [hs]
    refine congrArg₂ (· - ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ => by rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
  rw [h2a, h2b]; ring

private theorem dualW_pencilBGen_split {n : ℕ} (dVec : Fin n → Fin 11 → K) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (Emat : Fin 3 → Matrix (Fin 11) (Fin 11) K)
    (Ey : Matrix (Fin 11) (Fin 11) K) (x : Fin n → K) (y : Fin 3 → K)
    (hEy : ∀ p q, Ey p q = ∑ m : Fin 3, y m * Emat m p q)
    (a1 b1 a2 b2 : Fin n → K) (z1 z2 : K) (r1 r2 : Fin 11 → K) :
    let off : Fin 11 → K := fun e =>
      (∑ m : Fin 3, y m * lamMat m e) +
      if h : e.val < 9 then ∑ i : Fin n, coeff i ⟨e.val, h⟩ * dVec i e * x i else 0
    dualW n (x, y) (pencilBGen dVec coeff lamMat Emat (a1, b1, z1, r1) (a2, b2, z2, r2)) =
      (∑ i : Fin n, x i * bilTerm (a1 i) (b1 i) (a2 i) (b2 i)) +
      (∑ i : Fin n, xPrev x i * (bilTerm z1 (b1 i) z2 (b2 i) +
        ∑ e : Fin 11, dVec i e * bilTerm (a1 i) (r1 e) (a2 i) (r2 e))) +
      (∑ e : Fin 11, off e * bilTerm z1 (r1 e) z2 (r2 e)) +
      (∑ p : Fin 11, r1 p * (Ey *ᵥ r2) p) := by
  intro off
  change (∑ i : Fin n, x i * (bilTerm (a1 i) (b1 i) (a2 i) (b2 i) +
      (if h : i.val + 1 < n then bilTerm z1 (b1 ⟨i.val + 1, h⟩) z2 (b2 ⟨i.val + 1, h⟩) +
        ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (a1 ⟨i.val + 1, h⟩) (r1 e) (a2 ⟨i.val + 1, h⟩) (r2 e) else 0) +
      ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm z1 (r1 ⟨e.val, by omega⟩) z2 (r2 ⟨e.val, by omega⟩))) +
    (∑ m : Fin 3, y m * ((∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) z2 (r2 e)) +
      ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * r2 q)) = _
  have hfst : (∑ i : Fin n, x i * (bilTerm (a1 i) (b1 i) (a2 i) (b2 i) +
      (if h : i.val + 1 < n then bilTerm z1 (b1 ⟨i.val + 1, h⟩) z2 (b2 ⟨i.val + 1, h⟩) +
        ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (a1 ⟨i.val + 1, h⟩) (r1 e) (a2 ⟨i.val + 1, h⟩) (r2 e) else 0) +
      ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm z1 (r1 ⟨e.val, by omega⟩) z2 (r2 ⟨e.val, by omega⟩))) =
      (∑ i : Fin n, x i * bilTerm (a1 i) (b1 i) (a2 i) (b2 i)) +
      (∑ i : Fin n, x i * (if h : i.val + 1 < n then bilTerm z1 (b1 ⟨i.val + 1, h⟩) z2 (b2 ⟨i.val + 1, h⟩) +
        ∑ e : Fin 11, dVec ⟨i.val + 1, h⟩ e * bilTerm (a1 ⟨i.val + 1, h⟩) (r1 e) (a2 ⟨i.val + 1, h⟩) (r2 e) else 0)) +
      (∑ i : Fin n, x i * ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm z1 (r1 ⟨e.val, by omega⟩) z2 (r2 ⟨e.val, by omega⟩)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hsnd : (∑ m : Fin 3, y m * ((∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) z2 (r2 e)) +
      ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * r2 q)) =
      (∑ m : Fin 3, y m * ∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) z2 (r2 e)) +
      (∑ m : Fin 3, y m * ∑ p : Fin 11, ∑ q : Fin 11, Emat m p q * r1 p * r2 q) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
  rw [hfst, hsnd]
  rw [sum_xPrev_shift x (fun i' => bilTerm z1 (b1 i') z2 (b2 i') +
    ∑ e : Fin 11, dVec i' e * bilTerm (a1 i') (r1 e) (a2 i') (r2 e))]
  have h3 : (∑ i : Fin n, x i * ∑ e : Fin 9, coeff i e * dVec i ⟨e.val, by omega⟩ * bilTerm z1 (r1 ⟨e.val, by omega⟩) z2 (r2 ⟨e.val, by omega⟩)) +
      (∑ m : Fin 3, y m * ∑ e : Fin 11, lamMat m e * bilTerm z1 (r1 e) z2 (r2 e)) =
      ∑ e : Fin 11, off e * bilTerm z1 (r1 e) z2 (r2 e) :=
    sum_offVec_gen dVec coeff lamMat x y (fun e => bilTerm z1 (r1 e) z2 (r2 e))
  have h4 := sum_Emat_mulVec Emat Ey y hEy r1 r2
  rw [← h3, ← h4]; ring

theorem dualW_pencilBGen {n : ℕ} (dVec : Fin n → Fin 11 → K) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (Emat : Fin 3 → Matrix (Fin 11) (Fin 11) K)
    (Ey : Matrix (Fin 11) (Fin 11) K) (x : Fin n → K) (y : Fin 3 → K)
    (hEy : ∀ p q, Ey p q = ∑ m : Fin 3, y m * Emat m p q) (v1 v2 : VecV n) :
    let off : Fin 11 → K := fun e =>
      (∑ m : Fin 3, y m * lamMat m e) +
      if h : e.val < 9 then ∑ i : Fin n, coeff i ⟨e.val, h⟩ * dVec i e * x i else 0
    dualW n (x, y) (pencilBGen dVec coeff lamMat Emat v1 v2) =
      (∑ i : Fin n, v1.1 i * (x i * v2.2.1 i + xPrev x i * dotProduct (dVec i) v2.2.2.2)) -
      (∑ i : Fin n, v1.2.1 i * (x i * v2.1 i + xPrev x i * v2.2.2.1)) +
      v1.2.2.1 * ((∑ i : Fin n, xPrev x i * v2.2.1 i) + dotProduct off v2.2.2.2) +
      ∑ e : Fin 11, v1.2.2.2 e *
        ((Ey *ᵥ v2.2.2.2) e - (∑ i : Fin n, xPrev x i * dVec i e * v2.1 i) -
          v2.2.2.1 * off e) := by
  intro off
  rcases v1 with ⟨a1, b1, z1, r1⟩; rcases v2 with ⟨a2, b2, z2, r2⟩
  rw [dualW_pencilBGen_split dVec coeff lamMat Emat Ey x y hEy a1 b1 a2 b2 z1 z2 r1 r2]
  have h1 : (∑ i : Fin n, x i * bilTerm (a1 i) (b1 i) (a2 i) (b2 i)) =
      (∑ i : Fin n, a1 i * (x i * b2 i)) - (∑ i : Fin n, b1 i * (x i * a2 i)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by unfold bilTerm; ring
  have h2 := dualW_pencilBGen_part2 dVec x a1 b1 a2 b2 z1 z2 r1 r2
  have h3b : (∑ e : Fin 11, off e * bilTerm z1 (r1 e) z2 (r2 e)) =
      z1 * dotProduct off r2 - ∑ e : Fin 11, r1 e * (z2 * off e) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold bilTerm; ring
  have hA : (∑ i : Fin n, a1 i * (x i * b2 i + xPrev x i * dotProduct (dVec i) r2)) =
      (∑ i : Fin n, a1 i * (x i * b2 i)) + (∑ i : Fin n, a1 i * (xPrev x i * dotProduct (dVec i) r2)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
  have hB : (∑ i : Fin n, b1 i * (x i * a2 i + xPrev x i * z2)) =
      (∑ i : Fin n, b1 i * (x i * a2 i)) + (∑ i : Fin n, b1 i * (xPrev x i * z2)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
  have hR : (∑ e : Fin 11, r1 e * ((Ey *ᵥ r2) e - (∑ i : Fin n, xPrev x i * dVec i e * a2 i) - z2 * off e)) =
      (∑ e : Fin 11, r1 e * (Ey *ᵥ r2) e) - (∑ e : Fin 11, r1 e * ∑ i : Fin n, xPrev x i * dVec i e * a2 i) -
      (∑ e : Fin 11, r1 e * (z2 * off e)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3b, hA, hB, hR]; ring

theorem dualW_pencilB {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (x : Fin n → K) (y : Fin 3 → K) (v1 v2 : VecV n) :
    dualW n (x, y) (pencilB wDir coeff lamMat v1 v2) =
      (∑ i : Fin n, v1.1 i * (x i * v2.2.1 i + xPrev x i * dotProduct (dirAt wDir i) v2.2.2.2)) -
      (∑ i : Fin n, v1.2.1 i * (x i * v2.1 i + xPrev x i * v2.2.2.1)) +
      v1.2.2.1 * ((∑ i : Fin n, xPrev x i * v2.2.1 i) + dotProduct (offVec wDir coeff lamMat x y) v2.2.2.2) +
      ∑ e : Fin 11, v1.2.2.2 e *
        ((E11 y *ᵥ v2.2.2.2) e - (∑ i : Fin n, xPrev x i * dirAt wDir i e * v2.1 i) -
          v2.2.2.1 * offVec wDir coeff lamMat x y e) :=
  dualW_pencilBGen (dirAt wDir) coeff lamMat E11_basis (E11 y) x y (E11_eq_sum_basis y) v1 v2

theorem mem_radical_iff {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (x : Fin n → K) (y : Fin 3 → K) (v : VecV n) :
    v ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)) ↔
      (∀ i : Fin n, x i * v.1 i + xPrev x i * v.2.2.1 = 0) ∧
      (∀ i : Fin n, x i * v.2.1 i + xPrev x i * dotProduct (dirAt wDir i) v.2.2.2 = 0) ∧
      ((∑ i : Fin n, xPrev x i * v.2.1 i) + dotProduct (offVec wDir coeff lamMat x y) v.2.2.2 = 0) ∧
      (E11 y *ᵥ v.2.2.2 = (fun e => ∑ i : Fin n, xPrev x i * dirAt wDir i e * v.1 i) +
        v.2.2.1 • offVec wDir coeff lamMat x y) := by
  rw [Orthog.mem_radical]
  constructor
  · intro hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have h := hv (0, Pi.single i (1 : K), 0, 0)
      rw [dualW_pencilB] at h
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub, add_zero,
        Pi.single_apply, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        neg_eq_zero] at h
      exact h
    · intro i
      have h := hv (Pi.single i (1 : K), 0, 0, 0)
      rw [dualW_pencilB] at h
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, add_zero,
        Pi.single_apply, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      exact h
    · have h := hv (0, 0, 1, 0)
      rw [dualW_pencilB] at h
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, zero_add,
        one_mul, add_zero] at h
      exact h
    · ext e
      have h := hv (0, 0, 0, Pi.single e (1 : K))
      rw [dualW_pencilB] at h
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, zero_add,
        Pi.single_apply, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination h
  · rintro ⟨h1, h2, h3, h4⟩ v1
    rw [dualW_pencilB]
    have hs1 : (∑ i : Fin n, v1.1 i * (x i * v.2.1 i + xPrev x i * dotProduct (dirAt wDir i) v.2.2.2)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h2 i, mul_zero]
    have hs2 : (∑ i : Fin n, v1.2.1 i * (x i * v.1 i + xPrev x i * v.2.2.1)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h1 i, mul_zero]
    have hs4 : (∑ e : Fin 11, v1.2.2.2 e * ((E11 y *ᵥ v.2.2.2) e -
        (∑ i : Fin n, xPrev x i * dirAt wDir i e * v.1 i) - v.2.2.1 * offVec wDir coeff lamMat x y e)) = 0 :=
      Finset.sum_eq_zero fun e _ => by
        have he := congrFun h4 e
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
        rw [he]; ring
    rw [hs1, hs2, h3, hs4]; ring

-- Projective scaling invariance: (s * x, s * y) has identical radical and contribution as (x, y)

theorem radical_scale_eq {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (s : NZK) (x : Fin n → K) (y : Fin 3 → K) :
    Orthog.radical (pencilB wDir coeff lamMat) (dualW n (s.1 • x, s.1 • y)) =
      Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)) := by
  ext v
  simp only [Orthog.mem_radical, dualW_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero,
    s.2, false_or]

theorem contribution_scale_eq {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (a : K) (s : NZK) (x : Fin n → K) (y : Fin 3 → K) :
    Orthog.contribution (pencilB wDir coeff lamMat) (centralH n) a (dualW n (s.1 • x, s.1 • y)) =
      Orthog.contribution (pencilB wDir coeff lamMat) (centralH n) a (dualW n (x, y)) := by
  unfold Orthog.contribution
  rw [radical_scale_eq]
  have hiff : (∀ w ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)),
      a * dualW n (s.1 • x, s.1 • y) (centralH n w) = 0) ↔
      (∀ w ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)),
        a * dualW n (x, y) (centralH n w) = 0) := by
    simp only [dualW_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, s.2, false_or]
  by_cases hc : ∀ w ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)),
      a * dualW n (x, y) (centralH n w) = 0
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]

theorem central_contrib_eq {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (x : Fin n → K) (y : Fin 3 → K) :
    Orthog.contribution (pencilB wDir coeff lamMat) (centralH n) 1 (dualW n (x, y)) =
      if y 0 = 0 ∨ ∀ v ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)), v.2.2.1 = 0
      then Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y))) else 0 := by
  unfold Orthog.contribution
  have hiff : (∀ w ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)),
      (1 : K) * dualW n (x, y) (centralH n w) = 0) ↔
      (y 0 = 0 ∨ ∀ w ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)), w.2.2.1 = 0) := by
    simp only [one_mul, centralH, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul,
      dualW_uVec, mul_eq_zero]
    by_cases hy0 : y 0 = 0
    · simp [hy0]
    · simp [hy0]
  by_cases hc : y 0 = 0 ∨ ∀ v ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)), v.2.2.1 = 0
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]

-- Helper: 2-equation core system (r_eff . r = 0 and E11 y *v r = zeta • r_eff)

def coreSys (y : Fin 3 → K) (v : Fin 11 → K) : Type :=
  {p : K × (Fin 11 → K) // dotProduct v p.2 = 0 ∧ E11 y *ᵥ p.2 = p.1 • v}

theorem card_coreSys_zero_zero : Nat.card (coreSys 0 0) = 9 ^ 6 := by
  let e : coreSys 0 0 ≃ K × (Fin 11 → K) :=
    { toFun := fun p => p.1
      invFun := fun p => ⟨p, by simp, by simp [E11_zero]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_pi]
  simp

theorem coreSys_zero_ne {v : Fin 11 → K} (hv : v ≠ 0) :
    Nat.card (coreSys 0 v) = 9 ^ 5 ∧ ∀ p : coreSys 0 v, p.1.1 = 0 := by
  have hz : ∀ p : coreSys 0 v, p.1.1 = 0 := by
    rintro ⟨⟨ζ, r⟩, _, hE⟩
    rw [E11_zero, Matrix.zero_mulVec] at hE
    exact (smul_eq_zero.mp hE.symm).resolve_right hv
  refine ⟨?_, hz⟩
  let f : (Fin 11 → K) →ₗ[K] K :=
    { toFun := fun r => dotProduct v r
      map_add' := fun r1 r2 => dotProduct_add v r1 r2
      map_smul' := fun c r => dotProduct_smul c v r }
  have hsurj : Function.Surjective f := by
    have hex : ∃ i : Fin 11, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨i, hi⟩
    intro c
    refine ⟨(c * (v i)⁻¹) • (Pi.single i (1 : K) : Fin 11 → K), ?_⟩
    change dotProduct v ((c * (v i)⁻¹) • (Pi.single i (1 : K) : Fin 11 → K)) = c
    rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hi, mul_one]
  let e : coreSys 0 v ≃ {r : Fin 11 → K // f r = 0} :=
    { toFun := fun p => ⟨p.1.2, p.2.1⟩
      invFun := fun r => ⟨(0, r.1), r.2, by simp [E11_zero]⟩
      left_inv := fun p => Subtype.ext (Prod.ext (hz p).symm rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  have hf := card_fiber_of_surj f hsurj 0
  have hcV : Nat.card (Fin 11 → K) = 3 ^ 11 := by rw [Nat.card_pi]; simp
  rw [hcV, Nat.card_zmod] at hf
  have hpow : 9 ^ 5 * 3 = 3 ^ 11 := by decide
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) (hf.trans hpow.symm)

theorem coreSys_exc_zero :
    Nat.card (coreSys excRay 0) = 9 ^ 4 ∧ ∃ p : coreSys excRay 0, p.1.1 ≠ 0 := by
  let e : coreSys excRay 0 ≃ K × {r : Fin 11 → K // E11_U *ᵥ r = 0} :=
    { toFun := fun ⟨⟨ζ, r⟩, _, hE⟩ => (ζ, ⟨r, by rw [← E11_excRay, hE, smul_zero]⟩)
      invFun := fun q => ⟨(q.1, q.2.1), by simp, by rw [E11_excRay, q.2.2, smul_zero]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨?_, ⟨⟨(1, 0), by simp, by simp⟩, by decide⟩⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod, card_ker_E11_U]
  decide

theorem coreSys_exc_ker_nz {v : Fin 11 → K} (hker : ∃ r0 : Fin 11 → K, E11_U *ᵥ r0 = 0 ∧ dotProduct v r0 ≠ 0) :
    Nat.card (coreSys excRay v) = 9 ^ 3 ∧ ∀ p : coreSys excRay v, p.1.1 = 0 := by
  rcases hker with ⟨r0, hr0, hvr0⟩
  have hz : ∀ p : coreSys excRay v, p.1.1 = 0 := by
    rintro ⟨⟨ζ, r⟩, _, hE⟩
    rw [E11_excRay] at hE
    have hdot : dotProduct (E11_U *ᵥ r) r0 = ζ * dotProduct v r0 := by
      rw [hE, smul_dotProduct, smul_eq_mul]
    have h0 : dotProduct (E11_U *ᵥ r) r0 = 0 := by
      have hsk := skew_dot_mulVec E11_U E11_U_skew r r0
      rw [hr0, dotProduct_zero] at hsk
      exact neg_eq_zero.mp hsk.symm
    rw [h0] at hdot
    exact (mul_eq_zero.mp hdot.symm).resolve_right hvr0
  refine ⟨?_, hz⟩
  let kerUMod := LinearMap.ker (Matrix.toLin' E11_U)
  let f : kerUMod →ₗ[K] K :=
    { toFun := fun r => dotProduct v r.1
      map_add' := fun r1 r2 => dotProduct_add v r1.1 r2.1
      map_smul' := fun c r => dotProduct_smul c v r.1 }
  have hsurj : Function.Surjective f := by
    intro c
    let r0m : kerUMod := ⟨r0, LinearMap.mem_ker.mpr hr0⟩
    refine ⟨(c * (dotProduct v r0)⁻¹) • r0m, ?_⟩
    change dotProduct v ((c * (dotProduct v r0)⁻¹) • r0) = c
    rw [dotProduct_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hvr0, mul_one]
  let e : coreSys excRay v ≃ {r : kerUMod // f r = 0} :=
    { toFun := fun ⟨⟨ζ, r⟩, hdot, hE⟩ =>
        have hζ : ζ = 0 := hz ⟨⟨ζ, r⟩, hdot, hE⟩
        ⟨⟨r, LinearMap.mem_ker.mpr (by rw [E11_excRay, hζ, zero_smul] at hE; exact hE)⟩, hdot⟩
      invFun := fun r => ⟨(0, r.1.1), r.2, by
        rw [E11_excRay, zero_smul]; exact LinearMap.mem_ker.mp r.1.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext (hz p).symm rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  have hf := card_fiber_of_surj f hsurj 0
  have hkerC : Nat.card kerUMod = 3 ^ 7 := by
    have heq : kerUMod ≃ {r : Fin 11 → K // E11_U *ᵥ r = 0} :=
      { toFun := fun r => ⟨r.1, LinearMap.mem_ker.mp r.2⟩
        invFun := fun r => ⟨r.1, LinearMap.mem_ker.mpr r.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq, card_ker_E11_U]
  rw [hkerC, Nat.card_zmod] at hf
  have hpow : 9 ^ 3 * 3 = 3 ^ 7 := by decide
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) (hf.trans hpow.symm)

theorem coreSys_ord (k : Fin 12) (v : Fin 11 → K) :
    let e11 : Fin 11 := ⟨(ordZeroCol k).val, by omega⟩
    (v e11 = 0 → Nat.card (coreSys (ordRay k) v) = 9 ∧ ∃ p : coreSys (ordRay k) v, p.1.1 ≠ 0) ∧
    (v e11 ≠ 0 → Nat.card (coreSys (ordRay k) v) = 1 ∧ ∀ p : coreSys (ordRay k) v, p.1.1 = 0) := by
  intro e11
  constructor
  · intro hv0
    obtain ⟨r0, hr0⟩ := E11_ord_im_of_zero k v hv0
    have hvr0 : dotProduct v r0 = 0 := by
      rw [← hr0]; exact skew_self_dot_mulVec (E11 (ordRay k)) (E11_skew (ordRay k)) r0
    have hve : dotProduct v (Pi.single e11 (1 : K)) = 0 := by
      rw [dotProduct_single, mul_one, hv0]
    let e : coreSys (ordRay k) v ≃ K × K :=
      { toFun := fun p => (p.1.1, (p.1.2 - p.1.1 • r0) e11)
        invFun := fun q => ⟨(q.1, q.1 • r0 + q.2 • Pi.single e11 (1 : K)), by
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hvr0, hve, smul_zero, smul_zero, add_zero],
          by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hr0]
            have h0 : E11 (ordRay k) *ᵥ Pi.single e11 (1 : K) = 0 := by
              rw [E11_ord_ker_eq_span]; simp [e11]
            rw [h0, smul_zero, add_zero]⟩
        left_inv := fun p => by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · have hker : E11 (ordRay k) *ᵥ (p.1.2 - p.1.1 • r0) = 0 := by
              rw [Matrix.mulVec_sub, Matrix.mulVec_smul, p.2.2, hr0, sub_self]
            have hsp := (E11_ord_ker_eq_span k _).mp hker
            change p.1.1 • r0 + (p.1.2 - p.1.1 • r0) e11 • Pi.single e11 (1 : K) = p.1.2
            rw [← hsp]; simp
        right_inv := fun q => by
          apply Prod.ext
          · rfl
          · simp [e11] }
    refine ⟨by rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod],
      ⟨e.symm (1, 0), show (1 : K) ≠ 0 by decide⟩⟩
  · intro hvne
    have htriv : ∀ p : coreSys (ordRay k) v, p.1 = (0, 0) := by
      intro p
      have he := congrFun p.2.2 e11
      have h0 : (E11 (ordRay k) *ᵥ p.1.2) e11 = 0 := by
        simp only [Matrix.mulVec, dotProduct, e11, E11_ord_row_zero, zero_mul, Finset.sum_const_zero]
      rw [h0] at he
      simp only [Pi.smul_apply, smul_eq_mul] at he
      have hζ0 : p.1.1 = 0 := (mul_eq_zero.mp he.symm).resolve_right hvne
      have hker : E11 (ordRay k) *ᵥ p.1.2 = 0 := by rw [p.2.2, hζ0, zero_smul]
      have hsp := (E11_ord_ker_eq_span k p.1.2).mp hker
      have hdot := p.2.1
      rw [hsp, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hdot
      have hre0 : p.1.2 e11 = 0 := (mul_eq_zero.mp hdot).resolve_right hvne
      have hr0 : p.1.2 = 0 := by rw [hsp, hre0, zero_smul]
      exact Prod.ext hζ0 hr0
    let e : coreSys (ordRay k) v ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨(0, 0), by simp, by simp⟩
        left_inv := fun p => Subtype.ext (htriv p).symm
        right_inv := fun _ => rfl }
    refine ⟨by rw [Nat.card_congr e, Nat.card_unique], fun p => congrArg Prod.fst (htriv p)⟩

-- Branch 1: x = 0

def lamVec (lamMat : Fin 3 → Fin 11 → K) (y : Fin 3 → K) (e : Fin 11) : K :=
  ∑ m : Fin 3, y m * lamMat m e

theorem offVec_zero_x {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (y : Fin 3 → K) :
    offVec wDir coeff lamMat 0 y = lamVec lamMat y := by
  ext e; unfold offVec lamVec; simp

def radicalZeroXEquiv {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (y : Fin 3 → K) :
    Orthog.radical (pencilB wDir coeff lamMat) (dualW n (0, y)) ≃
      (Fin n → K) × (Fin n → K) × coreSys y (lamVec lamMat y) where
  toFun v := (v.1.1, v.1.2.1, ⟨(v.1.2.2.1, v.1.2.2.2), by
    have hm := (mem_radical_iff wDir coeff lamMat 0 y v.1).mp v.2
    have hxp : ∀ i : Fin n, xPrev (0 : Fin n → K) i = 0 := fun i => by unfold xPrev; split_ifs <;> rfl
    refine ⟨?_, ?_⟩
    · have h3 := hm.2.2.1
      simp only [hxp, zero_mul, Finset.sum_const_zero, zero_add, offVec_zero_x] at h3
      exact h3
    · have h4 := hm.2.2.2
      have h0 : (fun e => ∑ i : Fin n, xPrev (0 : Fin n → K) i * dirAt wDir i e * v.1.1 i) = 0 := by
        ext e; simp [hxp]
      rw [h0, zero_add, offVec_zero_x] at h4
      exact h4⟩)
  invFun q := ⟨(q.1, q.2.1, q.2.2.1.1, q.2.2.1.2), by
    rw [mem_radical_iff]
    have hxp : ∀ i : Fin n, xPrev (0 : Fin n → K) i = 0 := fun i => by unfold xPrev; split_ifs <;> rfl
    refine ⟨fun i => by simp [hxp], fun i => by simp [hxp], ?_, ?_⟩
    · simp only [hxp, zero_mul, Finset.sum_const_zero, zero_add, offVec_zero_x]
      exact q.2.2.2.1
    · have h0 : (fun e => ∑ i : Fin n, xPrev (0 : Fin n → K) i * dirAt wDir i e * q.1 i) = 0 := by
        ext e; simp [hxp]
      rw [h0, zero_add, offVec_zero_x]
      exact q.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_radical_zero_x {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (y : Fin 3 → K) :
    Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (0, y))) =
      9 ^ n * Nat.card (coreSys y (lamVec lamMat y)) := by
  rw [Nat.card_congr (radicalZeroXEquiv wDir coeff lamMat y), Nat.card_prod, Nat.card_prod, Nat.card_pi]
  simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h9 : 3 ^ n * 3 ^ n = 9 ^ n := by rw [← mul_pow]; rfl
  rw [← mul_assoc, h9]

theorem radical_zero_x_zeta_iff {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (y : Fin 3 → K) :
    (∀ v ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW n (0, y)), v.2.2.1 = 0) ↔
      (∀ p : coreSys y (lamVec lamMat y), p.1.1 = 0) := by
  constructor
  · intro h p
    exact h (radicalZeroXEquiv wDir coeff lamMat y |>.symm (0, 0, p)).1
      (radicalZeroXEquiv wDir coeff lamMat y |>.symm (0, 0, p)).2
  · intro h v hv
    exact h (radicalZeroXEquiv wDir coeff lamMat y ⟨v, hv⟩).2.2

-- Branch 2: Nonzero no-drop x (exists first nonzero j : Fin n, zero below j, nonzero from j on)

def isNoDropNZ {n : ℕ} (x : Fin n → K) (j : Fin n) : Prop :=
  (∀ i : Fin n, i < j → x i = 0) ∧ (∀ i : Fin n, j ≤ i → x i ≠ 0)

def rEffNoDrop {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (x : Fin n → K) (y : Fin 3 → K) (j : Fin n) : Fin 11 → K :=
  offVec wDir coeff lamMat x y - fun e => ∑ i : Fin n, if j < i then x i * dirAt wDir i e else 0

theorem K_sq_one_of_ne_zero {a : K} (ha : a ≠ 0) : a * a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl
  · rfl

theorem rEffNoDrop_at_col8 {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (hC8 : ∀ i, coeff i 8 = 1) (hL8 : ∀ m, lamMat m 8 = 0)
    {x : Fin n → K} {j : Fin n} (hx : isNoDropNZ x j) (y : Fin 3 → K) :
    rEffNoDrop wDir coeff lamMat x y j 8 = x j := by
  unfold rEffNoDrop
  simp only [Pi.sub_apply]
  unfold offVec
  have hlt9 : (8 : Fin 11).val < 9 := by decide
  rw [dite_eq_left hlt9]
  have hlam : (∑ m : Fin 3, y m * lamMat m 8) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [hL8 m, mul_zero]
  rw [hlam, zero_add]
  have hd8 : ∀ i : Fin n, dirAt wDir i 8 = 1 := fun i => dir_col8 ⟨(wDir i).val, by omega⟩
  have hsum1 : (∑ i : Fin n, coeff i ⟨(8 : Fin 11).val, hlt9⟩ * dirAt wDir i 8 * x i) = ∑ i : Fin n, x i :=
    Finset.sum_congr rfl fun i _ => by rw [show (⟨(8 : Fin 11).val, hlt9⟩ : Fin 9) = 8 from rfl, hC8 i, hd8 i, one_mul, one_mul]
  have hsum2 : (∑ i : Fin n, if j < i then x i * dirAt wDir i 8 else 0) =
      ∑ i : Fin n, if j < i then x i else 0 :=
    Finset.sum_congr rfl fun i _ => by rw [hd8 i, mul_one]
  rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le), hx.1 i hlt, sub_self]
    · rw [ite_eq_left hgt, sub_self]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem rEffNoDrop_at_col {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} {j : Fin n} (hx : isNoDropNZ x j)
    (y : Fin 3 → K) (e : Fin 8) :
    rEffNoDrop wDir coeff lamMat x y j ⟨e.val, by omega⟩ =
      lamVec lamMat y ⟨e.val, by omega⟩ +
      coeff j ⟨e.val, by omega⟩ * (dirAt wDir j ⟨e.val, by omega⟩ * x j) +
      ∑ i : Fin n, if j < i then (coeff i ⟨e.val, by omega⟩ - 1) * (dirAt wDir i ⟨e.val, by omega⟩ * x i) else 0 := by
  unfold rEffNoDrop
  simp only [Pi.sub_apply]
  unfold offVec lamVec
  have hlt9 : (⟨e.val, by omega⟩ : Fin 11).val < 9 := lt_trans e.isLt (by decide)
  rw [dite_eq_left hlt9, add_sub_assoc, ← Finset.sum_sub_distrib]
  have hsplit : (∑ i : Fin n, (coeff i ⟨e.val, hlt9⟩ * dirAt wDir i ⟨e.val, by omega⟩ * x i -
        if j < i then x i * dirAt wDir i ⟨e.val, by omega⟩ else 0)) =
      coeff j ⟨e.val, by omega⟩ * (dirAt wDir j ⟨e.val, by omega⟩ * x j) +
      ∑ i : Fin n, if j < i then (coeff i ⟨e.val, by omega⟩ - 1) * (dirAt wDir i ⟨e.val, by omega⟩ * x i) else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp only [lt_irrefl, ↓reduceIte, sub_zero]; ring
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_right (not_lt.mpr hlt.le), hx.1 i hlt]; ring
      · rw [ite_eq_left hgt, ite_eq_left hgt]; ring
  rw [hsplit, add_assoc]

def radicalNoDropEquiv {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} {j : Fin n} (hx : isNoDropNZ x j) (y : Fin 3 → K) :
    Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)) ≃
      (Fin j.val → K) × (Fin j.val → K) × coreSys y (rEffNoDrop wDir coeff lamMat x y j) where
  toFun v :=
    (fun t => v.1.1 ⟨t.val, by omega⟩,
     fun t => v.1.2.1 ⟨t.val, by omega⟩,
     ⟨(v.1.2.2.1, v.1.2.2.2), by
      have hm := (mem_radical_iff wDir coeff lamMat x y v.1).mp v.2
      have hxp_le : ∀ i : Fin n, i ≤ j → xPrev x i = 0 := by
        intro i hi; unfold xPrev; split_ifs with h0
        · exact hx.1 ⟨i.val - 1, by omega⟩ (by show i.val - 1 < j.val; omega)
        · rfl
      have hxp_gt : ∀ i : Fin n, j < i → xPrev x i ≠ 0 := by
        intro i hi; unfold xPrev
        have h0 : 0 < i.val := by omega
        rw [dite_eq_left h0]
        exact hx.2 ⟨i.val - 1, by omega⟩ (by show j.val ≤ i.val - 1; omega)
      have ha_gt : ∀ i : Fin n, j < i → xPrev x i * v.1.1 i = -(x i * v.1.2.2.1) := by
        intro i hi
        have h1 := hm.1 i
        have hxi := hx.2 i hi.le
        have hxpi := hxp_gt i hi
        have hsqx := K_sq_one_of_ne_zero hxi
        have hsqp := K_sq_one_of_ne_zero hxpi
        have hmul : x i * xPrev x i * (x i * v.1.1 i + xPrev x i * v.1.2.2.1) = 0 := by
          rw [h1, mul_zero]
        have hlin : xPrev x i * v.1.1 i + x i * v.1.2.2.1 = 0 := by
          calc xPrev x i * v.1.1 i + x i * v.1.2.2.1
              = (x i * x i) * (xPrev x i * v.1.1 i) + (xPrev x i * xPrev x i) * (x i * v.1.2.2.1) := by
                rw [hsqx, hsqp, one_mul, one_mul]
            _ = x i * xPrev x i * (x i * v.1.1 i + xPrev x i * v.1.2.2.1) := by ring
            _ = 0 := hmul
        exact eq_neg_of_add_eq_zero_left hlin
      have hb_gt : ∀ i : Fin n, j < i → xPrev x i * v.1.2.1 i = -(x i * dotProduct (dirAt wDir i) v.1.2.2.2) := by
        intro i hi
        have h2 := hm.2.1 i
        have hxi := hx.2 i hi.le
        have hxpi := hxp_gt i hi
        have hsqx := K_sq_one_of_ne_zero hxi
        have hsqp := K_sq_one_of_ne_zero hxpi
        have hmul : x i * xPrev x i * (x i * v.1.2.1 i + xPrev x i * dotProduct (dirAt wDir i) v.1.2.2.2) = 0 := by
          rw [h2, mul_zero]
        have hlin : xPrev x i * v.1.2.1 i + x i * dotProduct (dirAt wDir i) v.1.2.2.2 = 0 := by
          calc xPrev x i * v.1.2.1 i + x i * dotProduct (dirAt wDir i) v.1.2.2.2
              = (x i * x i) * (xPrev x i * v.1.2.1 i) +
                  (xPrev x i * xPrev x i) * (x i * dotProduct (dirAt wDir i) v.1.2.2.2) := by
                rw [hsqx, hsqp, one_mul, one_mul]
            _ = x i * xPrev x i * (x i * v.1.2.1 i + xPrev x i * dotProduct (dirAt wDir i) v.1.2.2.2) := by ring
            _ = 0 := hmul
        exact eq_neg_of_add_eq_zero_left hlin
      refine ⟨?_, ?_⟩
      · have h3 := hm.2.2.1
        have hsumB : (∑ i : Fin n, xPrev x i * v.1.2.1 i) =
            -dotProduct (fun e => ∑ i : Fin n, if j < i then x i * dirAt wDir i e else 0) v.1.2.2.2 := by
          simp only [dotProduct, Finset.sum_mul, ← Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : j < i
          · rw [hb_gt i hi, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun e _ => by rw [ite_eq_left hi]; ring
          · rw [hxp_le i (not_lt.mp hi), zero_mul]
            symm; refine Finset.sum_eq_zero fun e _ => by rw [ite_eq_right hi]; ring
        rw [hsumB] at h3
        unfold rEffNoDrop
        rw [sub_dotProduct]
        linear_combination h3
      · ext e
        have h4 := congrFun hm.2.2.2 e
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rEffNoDrop, Pi.sub_apply, mul_sub] at h4 ⊢
        have hsumA : (∑ i : Fin n, xPrev x i * dirAt wDir i e * v.1.1 i) =
            -(v.1.2.2.1 * ∑ i : Fin n, if j < i then x i * dirAt wDir i e else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : j < i
          · rw [ite_eq_left hi]
            calc xPrev x i * dirAt wDir i e * v.1.1 i
                = (xPrev x i * v.1.1 i) * dirAt wDir i e := by ring
              _ = -(x i * v.1.2.2.1) * dirAt wDir i e := by rw [ha_gt i hi]
              _ = -(v.1.2.2.1 * (x i * dirAt wDir i e)) := by ring
          · rw [ite_eq_right hi, hxp_le i (not_lt.mp hi)]; ring
        rw [h4, hsumA]; ring⟩)
  invFun q :=
    let a : Fin n → K := fun i =>
      if h : i.val < j.val then q.1 ⟨i.val, h⟩
      else if j < i then -(x i * xPrev x i * q.2.2.1.1) else 0
    let b : Fin n → K := fun i =>
      if h : i.val < j.val then q.2.1 ⟨i.val, h⟩
      else if j < i then -(x i * xPrev x i * dotProduct (dirAt wDir i) q.2.2.1.2) else 0
    ⟨(a, b, q.2.2.1.1, q.2.2.1.2), by
      have hxp_le : ∀ i : Fin n, i ≤ j → xPrev x i = 0 := by
        intro i hi; unfold xPrev; split_ifs with h0
        · exact hx.1 ⟨i.val - 1, by omega⟩ (by show i.val - 1 < j.val; omega)
        · rfl
      have hxp_gt : ∀ i : Fin n, j < i → xPrev x i ≠ 0 := by
        intro i hi; unfold xPrev
        have h0 : 0 < i.val := by omega
        rw [dite_eq_left h0]
        exact hx.2 ⟨i.val - 1, by omega⟩ (by show j.val ≤ i.val - 1; omega)
      rw [mem_radical_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        by_cases hlt : i.val < j.val
        · have hi : i < j := hlt
          rw [hx.1 i hi, hxp_le i hi.le]; ring
        · by_cases hgt : j < i
          · dsimp only [a]; rw [dite_eq_right hlt, ite_eq_left hgt]
            have hsq := K_sq_one_of_ne_zero (hx.2 i hgt.le)
            calc x i * -(x i * xPrev x i * q.2.2.1.1) + xPrev x i * q.2.2.1.1
                = -(x i * x i) * (xPrev x i * q.2.2.1.1) + xPrev x i * q.2.2.1.1 := by ring
              _ = 0 := by rw [hsq]; ring
          · have heq : i = j := Fin.ext (by show i.val = j.val; have : ¬j.val < i.val := hgt; omega)
            subst heq
            dsimp only [a]; rw [dite_eq_right hlt, ite_eq_right hgt, hxp_le i le_rfl]; ring
      · intro i
        by_cases hlt : i.val < j.val
        · have hi : i < j := hlt
          rw [hx.1 i hi, hxp_le i hi.le]; ring
        · by_cases hgt : j < i
          · dsimp only [b]; rw [dite_eq_right hlt, ite_eq_left hgt]
            have hsq := K_sq_one_of_ne_zero (hx.2 i hgt.le)
            calc x i * -(x i * xPrev x i * dotProduct (dirAt wDir i) q.2.2.1.2) +
                    xPrev x i * dotProduct (dirAt wDir i) q.2.2.1.2
                = -(x i * x i) * (xPrev x i * dotProduct (dirAt wDir i) q.2.2.1.2) +
                    xPrev x i * dotProduct (dirAt wDir i) q.2.2.1.2 := by ring
              _ = 0 := by rw [hsq]; ring
          · have heq : i = j := Fin.ext (by show i.val = j.val; have : ¬j.val < i.val := hgt; omega)
            subst heq
            dsimp only [b]; rw [dite_eq_right hlt, ite_eq_right hgt, hxp_le i le_rfl]; ring
      · have hdot := q.2.2.2.1
        change dotProduct (offVec wDir coeff lamMat x y - fun e => ∑ i : Fin n, if j < i then x i * dirAt wDir i e else 0) q.2.2.1.2 = 0 at hdot
        rw [sub_dotProduct] at hdot
        have hsumB : (∑ i : Fin n, xPrev x i * b i) =
            -dotProduct (fun e => ∑ i : Fin n, if j < i then x i * dirAt wDir i e else 0) q.2.2.1.2 := by
          simp only [dotProduct, Finset.sum_mul, ← Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hgt : j < i
          · have hnlt : ¬i.val < j.val := by show ¬i.val < j.val; have : j.val < i.val := hgt; omega
            dsimp only [b]; rw [dite_eq_right hnlt, ite_eq_left hgt]
            have hsq := K_sq_one_of_ne_zero (hxp_gt i hgt)
            rw [dotProduct, Finset.mul_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [ite_eq_left hgt]
            calc -(xPrev x i * (x i * xPrev x i * (dirAt wDir i e * q.2.2.1.2 e)))
                = -((xPrev x i * xPrev x i) * (x i * dirAt wDir i e * q.2.2.1.2 e)) := by ring
              _ = -(x i * dirAt wDir i e * q.2.2.1.2 e) := by rw [hsq, one_mul]
          · rw [hxp_le i (not_lt.mp hgt), zero_mul]
            symm; refine Finset.sum_eq_zero fun e _ => by rw [ite_eq_right hgt]; ring
        rw [hsumB]; linear_combination hdot
      · ext e
        have hE := congrFun q.2.2.2.2 e
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rEffNoDrop, Pi.sub_apply, mul_sub] at hE ⊢
        have hsumA : (∑ i : Fin n, xPrev x i * dirAt wDir i e * a i) =
            -(q.2.2.1.1 * ∑ i : Fin n, if j < i then x i * dirAt wDir i e else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hgt : j < i
          · have hnlt : ¬i.val < j.val := by show ¬i.val < j.val; have : j.val < i.val := hgt; omega
            dsimp only [a]; rw [dite_eq_right hnlt, ite_eq_left hgt, ite_eq_left hgt]
            have hsq := K_sq_one_of_ne_zero (hxp_gt i hgt)
            calc xPrev x i * dirAt wDir i e * -(x i * xPrev x i * q.2.2.1.1)
                = -((xPrev x i * xPrev x i) * (q.2.2.1.1 * (x i * dirAt wDir i e))) := by ring
              _ = -(q.2.2.1.1 * (x i * dirAt wDir i e)) := by rw [hsq, one_mul]
          · rw [hxp_le i (not_lt.mp hgt), ite_eq_right hgt]; ring
        rw [hE, hsumA]; ring⟩
  left_inv v := by
    have hm := (mem_radical_iff wDir coeff lamMat x y v.1).mp v.2
    have hxp_le : ∀ i : Fin n, i ≤ j → xPrev x i = 0 := by
      intro i hi; unfold xPrev; split_ifs with h0
      · exact hx.1 ⟨i.val - 1, by omega⟩ (by show i.val - 1 < j.val; omega)
      · rfl
    apply Subtype.ext; apply Prod.ext
    · ext i
      by_cases hlt : i.val < j.val
      · simp [hlt]
      · by_cases hgt : j < i
        · simp only [dite_eq_right hlt, ite_eq_left hgt]
          have h1 := hm.1 i
          have hsq := K_sq_one_of_ne_zero (hx.2 i hgt.le)
          have : x i * (x i * v.1.1 i + xPrev x i * v.1.2.2.1) = 0 := by rw [h1, mul_zero]
          calc -(x i * xPrev x i * v.1.2.2.1)
              = (x i * x i) * v.1.1 i - x i * (x i * v.1.1 i + xPrev x i * v.1.2.2.1) := by ring
            _ = v.1.1 i := by rw [hsq, this]; ring
        · simp only [dite_eq_right hlt, ite_eq_right hgt]
          have heq : i = j := Fin.ext (by show i.val = j.val; have : ¬j.val < i.val := hgt; omega)
          subst heq
          have h1 := hm.1 i
          rw [hxp_le i le_rfl, zero_mul, add_zero] at h1
          exact ((mul_eq_zero.mp h1).resolve_left (hx.2 i le_rfl)).symm
    · apply Prod.ext
      · ext i
        by_cases hlt : i.val < j.val
        · simp [hlt]
        · by_cases hgt : j < i
          · simp only [dite_eq_right hlt, ite_eq_left hgt]
            have h2 := hm.2.1 i
            have hsq := K_sq_one_of_ne_zero (hx.2 i hgt.le)
            have : x i * (x i * v.1.2.1 i + xPrev x i * dotProduct (dirAt wDir i) v.1.2.2.2) = 0 := by
              rw [h2, mul_zero]
            calc -(x i * xPrev x i * dotProduct (dirAt wDir i) v.1.2.2.2)
                = (x i * x i) * v.1.2.1 i -
                    x i * (x i * v.1.2.1 i + xPrev x i * dotProduct (dirAt wDir i) v.1.2.2.2) := by ring
              _ = v.1.2.1 i := by rw [hsq, this]; ring
          · simp only [dite_eq_right hlt, ite_eq_right hgt]
            have heq : i = j := Fin.ext (by show i.val = j.val; have : ¬j.val < i.val := hgt; omega)
            subst heq
            have h2 := hm.2.1 i
            rw [hxp_le i le_rfl, zero_mul, add_zero] at h2
            exact ((mul_eq_zero.mp h2).resolve_left (hx.2 i le_rfl)).symm
      · rfl
  right_inv q := by
    apply Prod.ext
    · ext t; simp [t.isLt]
    · apply Prod.ext
      · ext t; simp [t.isLt]
      · rfl

theorem card_radical_noDrop {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} {j : Fin n} (hx : isNoDropNZ x j) (y : Fin 3 → K) :
    Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y))) =
      9 ^ j.val * Nat.card (coreSys y (rEffNoDrop wDir coeff lamMat x y j)) := by
  rw [Nat.card_congr (radicalNoDropEquiv wDir coeff lamMat hx y), Nat.card_prod, Nat.card_prod, Nat.card_pi]
  simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h9 : 3 ^ j.val * 3 ^ j.val = 9 ^ j.val := by rw [← mul_pow]; rfl
  rw [← mul_assoc, h9]

theorem radical_noDrop_zeta_iff {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} {j : Fin n} (hx : isNoDropNZ x j) (y : Fin 3 → K) :
    (∀ v ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)), v.2.2.1 = 0) ↔
      (∀ p : coreSys y (rEffNoDrop wDir coeff lamMat x y j), p.1.1 = 0) := by
  constructor
  · intro h p
    exact h (radicalNoDropEquiv wDir coeff lamMat hx y |>.symm (0, 0, p)).1
      (radicalNoDropEquiv wDir coeff lamMat hx y |>.symm (0, 0, p)).2
  · intro h v hv
    exact h (radicalNoDropEquiv wDir coeff lamMat hx y ⟨v, hv⟩).2.2

-- Branch 3: Drop x (exists i : Fin n with x i = 0 and xPrev x i != 0)

def dropIdxSet {n : ℕ} (x : Fin n → K) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => x i = 0 ∧ xPrev x i ≠ 0)

def zeroIdxSet {n : ℕ} (x : Fin n → K) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => x i = 0)

def freeIdxSet {n : ℕ} (x : Fin n → K) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => x i = 0 ∧ xPrev x i = 0)

def dropDirSet {n : ℕ} (wDir : Fin n → Fin 8) (x : Fin n → K) : Finset (Fin 8) :=
  (dropIdxSet x).image wDir

def dropAggMap {n : ℕ} (wDir : Fin n → Fin 8) (x : Fin n → K) :
    (dropIdxSet x → K) →ₗ[K] (dropDirSet wDir x → K) where
  toFun α s := ∑ t : dropIdxSet x, if wDir t.1 = s.1 then xPrev x t.1 * α t else 0
  map_add' α1 α2 := by
    ext s; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  map_smul' c α := by
    ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring

private theorem dropAggMap_surj {n : ℕ} (wDir : Fin n → Fin 8) (x : Fin n → K) :
    Function.Surjective (dropAggMap wDir x) := by
  let D := dropIdxSet x; let S := dropDirSet wDir x
  intro β
  have hex : ∀ s : S, ∃ t : D, wDir t.1 = s.1 := fun s => by
    rcases Finset.mem_image.mp s.2 with ⟨i, hiD, his⟩; exact ⟨⟨i, hiD⟩, his⟩
  let rep : S → D := fun s => Classical.choose (hex s)
  have hrep : ∀ s : S, wDir (rep s).1 = s.1 := fun s => Classical.choose_spec (hex s)
  refine ⟨fun t => if h : ∃ s : S, rep s = t then xPrev x t.1 * β (Classical.choose h) else 0, ?_⟩
  ext s
  change (∑ t : D, if wDir t.1 = s.1 then xPrev x t.1 *
    (if h : ∃ s' : S, rep s' = t then xPrev x t.1 * β (Classical.choose h) else 0) else 0) = β s
  rw [Finset.sum_eq_single (rep s)]
  · rw [ite_eq_left (hrep s), dite_eq_left ⟨s, rfl⟩]
    have hs' : Classical.choose (⟨s, rfl⟩ : ∃ s' : S, rep s' = rep s) = s := by
      have hsp := Classical.choose_spec (⟨s, rfl⟩ : ∃ s' : S, rep s' = rep s)
      have hw := hrep (Classical.choose (⟨s, rfl⟩ : ∃ s' : S, rep s' = rep s))
      rw [hsp, hrep s] at hw; exact Subtype.ext hw.symm
    rw [hs']
    have hsq := K_sq_one_of_ne_zero (Finset.mem_filter.mp (rep s).2).2.2
    calc xPrev x (rep s).1 * (xPrev x (rep s).1 * β s)
        = (xPrev x (rep s).1 * xPrev x (rep s).1) * β s := by ring
      _ = β s := by rw [hsq, one_mul]
  · intro t _ hne
    by_cases hwt : wDir t.1 = s.1
    · rw [ite_eq_left hwt]
      by_cases hex' : ∃ s' : S, rep s' = t
      · exfalso; rcases hex' with ⟨s', hs'⟩
        have hseq : s' = s := Subtype.ext (by rw [← hrep s', hs', hwt])
        rw [hseq] at hs'; exact hne hs'.symm
      · rw [dite_eq_right hex', mul_zero]
    · rw [ite_eq_right hwt]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem dropAggMap_dir {n : ℕ} (wDir : Fin n → Fin 8) (x : Fin n → K)
    (α : dropIdxSet x → K) (e : Fin 11) :
    (∑ t : dropIdxSet x, xPrev x t.1 * dirAt wDir t.1 e * α t) =
      ∑ s : dropDirSet wDir x, dropAggMap wDir x α s * dir ⟨s.1.val, by omega⟩ e := by
  simp only [dropAggMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hmem : wDir t.1 ∈ dropDirSet wDir x := Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩
  rw [Finset.sum_eq_single ⟨wDir t.1, hmem⟩]
  · simp only [↓reduceIte, dirAt]; ring
  · intro s _ hs
    have hne : wDir t.1 ≠ s.1 := fun h => hs (Subtype.ext h).symm
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem drop_zeta_zero {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} (hD : (dropIdxSet x).Nonempty) (y : Fin 3 → K) :
    ∀ v ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)), v.2.2.1 = 0 := by
  rcases hD with ⟨i0, hi0⟩
  have hi0m := Finset.mem_filter.mp hi0
  intro v hv
  have h1 := ((mem_radical_iff wDir coeff lamMat x y v).mp hv).1 i0
  rw [hi0m.2.1, zero_mul, zero_add] at h1
  exact (mul_eq_zero.mp h1).resolve_left hi0m.2.2

private def dropB0Val {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (x : Fin n → K) (y : Fin 3 → K) (i0 : Fin n)
    (r : Fin 11 → K) (bD' : ((dropIdxSet x).erase i0) → K) : K :=
  -(xPrev x i0 * ((∑ t : (dropIdxSet x).erase i0, xPrev x t.1 * bD' t) +
    (∑ i : Fin n, if x i ≠ 0 then xPrev x i * (-(x i * xPrev x i * dotProduct (dirAt wDir i) r)) else 0) +
    dotProduct (offVec wDir coeff lamMat x y) r))

private theorem drop_sum_xPrev_b {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} {i0 : Fin n} (hi0 : i0 ∈ dropIdxSet x) (y : Fin 3 → K)
    (r : Fin 11 → K) (bF : freeIdxSet x → K) (bD' : ((dropIdxSet x).erase i0) → K) :
    let F := freeIdxSet x; let D' := (dropIdxSet x).erase i0
    let b : Fin n → K := fun i =>
      if hF : i ∈ F then bF ⟨i, hF⟩
      else if hD' : i ∈ D' then bD' ⟨i, hD'⟩
      else if i = i0 then dropB0Val wDir coeff lamMat x y i0 r bD'
      else -(x i * xPrev x i * dotProduct (dirAt wDir i) r)
    (∑ i : Fin n, xPrev x i * b i) + dotProduct (offVec wDir coeff lamMat x y) r = 0 := by
  intro F D' b
  have hi0m := Finset.mem_filter.mp hi0
  have hDF_disj : Disjoint (dropIdxSet x) F := by
    rw [Finset.disjoint_left]; intro i hiD hiF
    exact (Finset.mem_filter.mp hiD).2.2 (Finset.mem_filter.mp hiF).2.2
  have hterm (i : Fin n) : xPrev x i * b i =
      (if i = i0 then xPrev x i0 * dropB0Val wDir coeff lamMat x y i0 r bD' else 0) +
      (if h : i ∈ D' then xPrev x i * bD' ⟨i, h⟩ else 0) +
      (if x i ≠ 0 then xPrev x i * (-(x i * xPrev x i * dotProduct (dirAt wDir i) r)) else 0) := by
    by_cases hF : i ∈ F
    · have hxp0 : xPrev x i = 0 := (Finset.mem_filter.mp hF).2.2
      have hxi0 : x i = 0 := (Finset.mem_filter.mp hF).2.1
      have hne0 : i ≠ i0 := fun h => by subst h; exact hi0m.2.2 hxp0
      have hnD' : i ∉ D' := fun h => Finset.disjoint_left.mp hDF_disj (Finset.mem_of_mem_erase h) hF
      rw [hxp0, zero_mul, ite_eq_right hne0, dite_eq_right hnD', ite_eq_right (not_not.mpr hxi0)]; ring
    · by_cases hD' : i ∈ D'
      · have hne0 : i ≠ i0 := (Finset.mem_erase.mp hD').1
        have hxi0 : x i = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hD')).2.1
        dsimp only [b]
        rw [dite_eq_right hF, dite_eq_left hD', ite_eq_right hne0, dite_eq_left hD',
          ite_eq_right (not_not.mpr hxi0)]; ring
      · by_cases heq0 : i = i0
        · subst heq0; dsimp only [b]
          rw [dite_eq_right hF, dite_eq_right hD', ite_eq_left rfl, ite_eq_left rfl,
            dite_eq_right hD', ite_eq_right (not_not.mpr hi0m.2.1)]; ring
        · have hxnz : x i ≠ 0 := by
            intro hxi0; by_cases hxp0 : xPrev x i = 0
            · exact hF (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi0, hxp0⟩)
            · exact hD' (Finset.mem_erase.mpr ⟨heq0, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi0, hxp0⟩⟩)
          dsimp only [b]
          rw [dite_eq_right hF, dite_eq_right hD', ite_eq_right heq0, ite_eq_right heq0,
            dite_eq_right hD', ite_eq_left hxnz]; ring
  have hD'_sum : (∑ i : Fin n, if h : i ∈ D' then xPrev x i * bD' ⟨i, h⟩ else 0) =
      ∑ t : D', xPrev x t.1 * bD' t := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ D')]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i => i ∉ D'),
        if h : i ∈ D' then xPrev x i * bD' ⟨i, h⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => dite_eq_right (Finset.mem_filter.mp hi).2
    rw [h2, add_zero]
    have hf : Finset.univ.filter (fun i => i ∈ D') = D' := by ext i; simp
    rw [hf, ← Finset.sum_attach D']
    exact Finset.sum_congr rfl fun t _ => by simp [t.2]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i0), hD'_sum]
  dsimp only [dropB0Val]
  have hsq := K_sq_one_of_ne_zero hi0m.2.2
  calc xPrev x i0 * -(xPrev x i0 * ((∑ t : D', xPrev x t.1 * bD' t) +
          (∑ i : Fin n, if x i ≠ 0 then xPrev x i * (-(x i * xPrev x i * dotProduct (dirAt wDir i) r)) else 0) +
          dotProduct (offVec wDir coeff lamMat x y) r)) +
        (∑ t : D', xPrev x t.1 * bD' t) +
        (∑ i : Fin n, if x i ≠ 0 then xPrev x i * (-(x i * xPrev x i * dotProduct (dirAt wDir i) r)) else 0) +
        dotProduct (offVec wDir coeff lamMat x y) r
      = (1 - xPrev x i0 * xPrev x i0) * ((∑ t : D', xPrev x t.1 * bD' t) +
          (∑ i : Fin n, if x i ≠ 0 then xPrev x i * (-(x i * xPrev x i * dotProduct (dirAt wDir i) r)) else 0) +
          dotProduct (offVec wDir coeff lamMat x y) r) := by ring
    _ = 0 := by rw [hsq]; ring

private def dropRadicalToFun {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} {i0 : Fin n} (hi0 : i0 ∈ dropIdxSet x) (y : Fin 3 → K)
    (v : Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y))) :
    (freeIdxSet x → K) × (freeIdxSet x → K) × ((dropIdxSet x).erase i0 → K) ×
      (Σ p : borderKer (dropDirSet wDir x) y, {α : dropIdxSet x → K // dropAggMap wDir x α = p.1.1}) :=
  let α : dropIdxSet x → K := fun t => v.1.1 t.1
  have hm := (mem_radical_iff wDir coeff lamMat x y v.1).mp v.2
  have hvζ : v.1.2.2.1 = 0 := drop_zeta_zero wDir coeff lamMat ⟨i0, hi0⟩ y v.1 v.2
  have hbp : (∀ s : dropDirSet wDir x, dotProduct (dir ⟨s.1.val, by omega⟩) v.1.2.2.2 = 0) ∧
      E11 y *ᵥ v.1.2.2.2 = fun e => ∑ s : dropDirSet wDir x, dropAggMap wDir x α s * dir ⟨s.1.val, by omega⟩ e := by
    constructor
    · intro s
      rcases Finset.mem_image.mp s.2 with ⟨i, hiD, his⟩
      have h2 := hm.2.1 i; have hiDm := Finset.mem_filter.mp hiD
      rw [hiDm.2.1, zero_mul, zero_add] at h2
      have hd0 : dotProduct (dir ⟨(wDir i).val, by omega⟩) v.1.2.2.2 = 0 :=
        (mul_eq_zero.mp h2).resolve_left hiDm.2.2
      have hfin : (⟨(wDir i).val, by omega⟩ : Fin 9) = ⟨s.1.val, by omega⟩ :=
        Fin.ext (congrArg (fun t : Fin 8 => t.val) his)
      rwa [hfin] at hd0
    · ext e
      have h4 := congrFun hm.2.2.2 e; rw [hvζ, zero_smul, add_zero] at h4
      rw [h4, ← dropAggMap_dir wDir x α e]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ dropIdxSet x)]
      have hrest : (∑ i ∈ Finset.univ.filter (fun i => i ∉ dropIdxSet x), xPrev x i * dirAt wDir i e * v.1.1 i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hnD : i ∉ dropIdxSet x := (Finset.mem_filter.mp hi).2
        by_cases hxi : x i = 0
        · have hxp0 : xPrev x i = 0 := by
            by_contra hnz; exact hnD (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi, hnz⟩)
          rw [hxp0]; ring
        · have h1 := hm.1 i; rw [hvζ, mul_zero, add_zero] at h1
          rw [(mul_eq_zero.mp h1).resolve_left hxi]; ring
      rw [hrest, add_zero]
      have hf : Finset.univ.filter (fun i => i ∈ dropIdxSet x) = dropIdxSet x := by ext i; simp
      rw [hf, ← Finset.sum_attach (dropIdxSet x)]; rfl
  (fun t => v.1.1 t.1, fun t => v.1.2.1 t.1, fun t => v.1.2.1 t.1,
    ⟨⟨(dropAggMap wDir x α, v.1.2.2.2), hbp⟩, ⟨α, rfl⟩⟩)

private def dropRadicalInvFun {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} {i0 : Fin n} (hi0 : i0 ∈ dropIdxSet x) (y : Fin 3 → K)
    (q : (freeIdxSet x → K) × (freeIdxSet x → K) × ((dropIdxSet x).erase i0 → K) ×
      (Σ p : borderKer (dropDirSet wDir x) y, {α : dropIdxSet x → K // dropAggMap wDir x α = p.1.1})) :
    Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)) :=
  let aF := q.1; let bF := q.2.1; let bD' := q.2.2.1
  let p := q.2.2.2.1; let α := q.2.2.2.2.1; let r := p.1.2
  let a : Fin n → K := fun i =>
    if hF : i ∈ freeIdxSet x then aF ⟨i, hF⟩ else if hD : i ∈ dropIdxSet x then α ⟨i, hD⟩ else 0
  let b : Fin n → K := fun i =>
    if hF : i ∈ freeIdxSet x then bF ⟨i, hF⟩ else if hD' : i ∈ (dropIdxSet x).erase i0 then bD' ⟨i, hD'⟩
    else if i = i0 then dropB0Val wDir coeff lamMat x y i0 r bD'
    else -(x i * xPrev x i * dotProduct (dirAt wDir i) r)
  ⟨(a, b, 0, r), by
    have hDF_disj : Disjoint (dropIdxSet x) (freeIdxSet x) := by
      rw [Finset.disjoint_left]; intro i hiD hiF
      exact (Finset.mem_filter.mp hiD).2.2 (Finset.mem_filter.mp hiF).2.2
    rw [mem_radical_iff]
    refine ⟨?_, ?_, drop_sum_xPrev_b wDir coeff lamMat hi0 y r bF bD', ?_⟩
    · intro i; rw [mul_zero, add_zero]
      by_cases hxi : x i = 0
      · rw [hxi, zero_mul]
      · have hnF : i ∉ freeIdxSet x := fun h => hxi (Finset.mem_filter.mp h).2.1
        have hnD : i ∉ dropIdxSet x := fun h => hxi (Finset.mem_filter.mp h).2.1
        dsimp only [a]; rw [dite_eq_right hnF, dite_eq_right hnD, mul_zero]
    · intro i
      by_cases hF : i ∈ freeIdxSet x
      · rw [(Finset.mem_filter.mp hF).2.1, (Finset.mem_filter.mp hF).2.2]; ring
      · by_cases hD : i ∈ dropIdxSet x
        · have hmem : wDir i ∈ dropDirSet wDir x := Finset.mem_image.mpr ⟨i, hD, rfl⟩
          have hd0 : dotProduct (dirAt wDir i) r = 0 := p.2.1 ⟨wDir i, hmem⟩
          rw [(Finset.mem_filter.mp hD).2.1, hd0]; ring
        · have hxnz : x i ≠ 0 := by
            intro hxi0; by_cases hxp0 : xPrev x i = 0
            · exact hF (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi0, hxp0⟩)
            · exact hD (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi0, hxp0⟩)
          have hnD' : i ∉ (dropIdxSet x).erase i0 := fun h => hD (Finset.mem_of_mem_erase h)
          have hne0 : i ≠ i0 := fun h => hD (h ▸ hi0)
          dsimp only [b]; rw [dite_eq_right hF, dite_eq_right hnD', ite_eq_right hne0]
          have hsq := K_sq_one_of_ne_zero hxnz
          calc x i * -(x i * xPrev x i * dotProduct (dirAt wDir i) r) + xPrev x i * dotProduct (dirAt wDir i) r
              = (1 - x i * x i) * (xPrev x i * dotProduct (dirAt wDir i) r) := by ring
            _ = 0 := by rw [hsq]; ring
    · ext e
      rw [zero_smul, add_zero, congrFun p.2.2 e, ← q.2.2.2.2.2, ← dropAggMap_dir wDir x α e]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ dropIdxSet x)]
      have hrest : (∑ i ∈ Finset.univ.filter (fun i => i ∉ dropIdxSet x), xPrev x i * dirAt wDir i e * a i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hnD : i ∉ dropIdxSet x := (Finset.mem_filter.mp hi).2
        by_cases hF : i ∈ freeIdxSet x
        · rw [(Finset.mem_filter.mp hF).2.2]; ring
        · dsimp only [a]; rw [dite_eq_right hF, dite_eq_right hnD]; ring
      rw [hrest, add_zero]
      have hf : Finset.univ.filter (fun i => i ∈ dropIdxSet x) = dropIdxSet x := by ext i; simp
      rw [hf, ← Finset.sum_attach (dropIdxSet x)]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hnF : t.1 ∉ freeIdxSet x := Finset.disjoint_left.mp hDF_disj t.2
      dsimp only [a]; rw [dite_eq_right hnF, dite_eq_left t.2]⟩

private theorem dropRadicalLeftInv {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} {i0 : Fin n} (hi0 : i0 ∈ dropIdxSet x) (y : Fin 3 → K)
    (v : Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y))) :
    dropRadicalInvFun wDir coeff lamMat hi0 y (dropRadicalToFun wDir coeff lamMat hi0 y v) = v := by
  have hi0m := Finset.mem_filter.mp hi0
  have hm := (mem_radical_iff wDir coeff lamMat x y v.1).mp v.2
  have hvζ : v.1.2.2.1 = 0 := drop_zeta_zero wDir coeff lamMat ⟨i0, hi0⟩ y v.1 v.2
  apply Subtype.ext; apply Prod.ext
  · ext i
    change (if hF : i ∈ freeIdxSet x then v.1.1 i else if hD : i ∈ dropIdxSet x then v.1.1 i else 0) = v.1.1 i
    by_cases hF : i ∈ freeIdxSet x
    · rw [dite_eq_left hF]
    · by_cases hD : i ∈ dropIdxSet x
      · rw [dite_eq_right hF, dite_eq_left hD]
      · rw [dite_eq_right hF, dite_eq_right hD]
        have hxnz : x i ≠ 0 := by
          intro hxi0; by_cases hxp0 : xPrev x i = 0
          · exact hF (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi0, hxp0⟩)
          · exact hD (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi0, hxp0⟩)
        have h1 := hm.1 i; rw [hvζ, mul_zero, add_zero] at h1
        exact ((mul_eq_zero.mp h1).resolve_left hxnz).symm
  · apply Prod.ext
    · have hb_nz : ∀ i : Fin n, x i ≠ 0 →
          v.1.2.1 i = -(x i * xPrev x i * dotProduct (dirAt wDir i) v.1.2.2.2) := by
        intro i hxnz
        have h2 := hm.2.1 i; have hsq := K_sq_one_of_ne_zero hxnz
        have hmul : x i * (x i * v.1.2.1 i + xPrev x i * dotProduct (dirAt wDir i) v.1.2.2.2) = 0 := by
          rw [h2, mul_zero]
        calc v.1.2.1 i
            = (x i * x i) * v.1.2.1 i - x i * (x i * v.1.2.1 i + xPrev x i * dotProduct (dirAt wDir i) v.1.2.2.2) := by
              rw [hsq, hmul]; ring
          _ = -(x i * xPrev x i * dotProduct (dirAt wDir i) v.1.2.2.2) := by ring
      ext i
      change (if hF : i ∈ freeIdxSet x then v.1.2.1 i
        else if hD' : i ∈ (dropIdxSet x).erase i0 then v.1.2.1 i
        else if i = i0 then dropB0Val wDir coeff lamMat x y i0 v.1.2.2.2 (fun t => v.1.2.1 t.1)
        else -(x i * xPrev x i * dotProduct (dirAt wDir i) v.1.2.2.2)) = v.1.2.1 i
      by_cases hF : i ∈ freeIdxSet x
      · rw [dite_eq_left hF]
      · by_cases hD' : i ∈ (dropIdxSet x).erase i0
        · rw [dite_eq_right hF, dite_eq_left hD']
        · by_cases heq0 : i = i0
          · subst heq0
            rw [dite_eq_right hF, dite_eq_right hD', ite_eq_left rfl]
            have h3 := hm.2.2.1
            have h0 := drop_sum_xPrev_b wDir coeff lamMat hi0 y v.1.2.2.2 (fun t => v.1.2.1 t.1) (fun t => v.1.2.1 t.1)
            have hsum_eq : (∑ j : Fin n, xPrev x j * (if hFj : j ∈ freeIdxSet x then v.1.2.1 j
                else if hD'j : j ∈ (dropIdxSet x).erase i then v.1.2.1 j
                else if j = i then dropB0Val wDir coeff lamMat x y i v.1.2.2.2 (fun t => v.1.2.1 t.1)
                else -(x j * xPrev x j * dotProduct (dirAt wDir j) v.1.2.2.2))) -
                (∑ j : Fin n, xPrev x j * v.1.2.1 j) =
                xPrev x i * (dropB0Val wDir coeff lamMat x y i v.1.2.2.2 (fun t => v.1.2.1 t.1) - v.1.2.1 i) := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
              · rw [dite_eq_right hF, dite_eq_right hD', ite_eq_left rfl]; ring
              · intro j _ hji
                by_cases hFj : j ∈ freeIdxSet x
                · rw [dite_eq_left hFj, sub_self]
                · by_cases hD'j : j ∈ (dropIdxSet x).erase i
                  · rw [dite_eq_right hFj, dite_eq_left hD'j, sub_self]
                  · have hxnz : x j ≠ 0 := by
                      intro hxj0; by_cases hxp0 : xPrev x j = 0
                      · exact hFj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj0, hxp0⟩)
                      · exact hD'j (Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj0, hxp0⟩⟩)
                    rw [dite_eq_right hFj, dite_eq_right hD'j, ite_eq_right hji, ← hb_nz j hxnz, sub_self]
              · intro h; exact absurd (Finset.mem_univ i) h
            have hdiff : xPrev x i * (dropB0Val wDir coeff lamMat x y i v.1.2.2.2 (fun t => v.1.2.1 t.1) - v.1.2.1 i) = 0 := by
              rw [← hsum_eq]; linear_combination h0 - h3
            exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hi0m.2.2)
          · rw [dite_eq_right hF, dite_eq_right hD', ite_eq_right heq0]
            have hxnz : x i ≠ 0 := by
              intro hxi0; by_cases hxp0 : xPrev x i = 0
              · exact hF (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi0, hxp0⟩)
              · exact hD' (Finset.mem_erase.mpr ⟨heq0, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi0, hxp0⟩⟩)
            exact (hb_nz i hxnz).symm
    · exact Prod.ext hvζ.symm rfl

private theorem dropRadicalRightInv {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} {i0 : Fin n} (hi0 : i0 ∈ dropIdxSet x) (y : Fin 3 → K)
    (q : (freeIdxSet x → K) × (freeIdxSet x → K) × ((dropIdxSet x).erase i0 → K) ×
      (Σ p : borderKer (dropDirSet wDir x) y, {α : dropIdxSet x → K // dropAggMap wDir x α = p.1.1})) :
    dropRadicalToFun wDir coeff lamMat hi0 y (dropRadicalInvFun wDir coeff lamMat hi0 y q) = q := by
  have hDF_disj : Disjoint (dropIdxSet x) (freeIdxSet x) := by
    rw [Finset.disjoint_left]; intro i hiD hiF
    exact (Finset.mem_filter.mp hiD).2.2 (Finset.mem_filter.mp hiF).2.2
  rcases q with ⟨aF, bF, bD', ⟨p, ⟨α, hα⟩⟩⟩
  apply Prod.ext
  · ext t; exact dite_eq_left t.2
  · apply Prod.ext
    · ext t; exact dite_eq_left t.2
    · apply Prod.ext
      · ext t
        have hnF : t.1 ∉ freeIdxSet x := Finset.disjoint_left.mp hDF_disj (Finset.mem_of_mem_erase t.2)
        change (if hF : t.1 ∈ freeIdxSet x then bF ⟨t.1, hF⟩
          else if hD' : t.1 ∈ (dropIdxSet x).erase i0 then bD' ⟨t.1, hD'⟩ else _) = bD' t
        rw [dite_eq_right hnF, dite_eq_left t.2]
      · have hα_eq : (fun t : dropIdxSet x => if hF : t.1 ∈ freeIdxSet x then aF ⟨t.1, hF⟩
            else if hD : t.1 ∈ dropIdxSet x then α ⟨t.1, hD⟩ else 0) = α := by
          ext t
          have hnF : t.1 ∉ freeIdxSet x := Finset.disjoint_left.mp hDF_disj t.2
          rw [dite_eq_right hnF, dite_eq_left t.2]
        have hp_eq : (dropRadicalToFun wDir coeff lamMat hi0 y
            (dropRadicalInvFun wDir coeff lamMat hi0 y (aF, bF, bD', ⟨p, ⟨α, hα⟩⟩))).2.2.2.1 = p := by
          apply Subtype.ext; apply Prod.ext
          · change dropAggMap wDir x (fun t : dropIdxSet x => if hF : t.1 ∈ freeIdxSet x then aF ⟨t.1, hF⟩
                else if hD : t.1 ∈ dropIdxSet x then α ⟨t.1, hD⟩ else 0) = p.1.1
            rw [hα_eq, hα]
          · rfl
        have hsig : ∀ {p1 p2 : borderKer (dropDirSet wDir x) y}
            {x1 : {α : dropIdxSet x → K // dropAggMap wDir x α = p1.1.1}}
            {x2 : {α : dropIdxSet x → K // dropAggMap wDir x α = p2.1.1}},
            p1 = p2 → x1.1 = x2.1 →
            (⟨p1, x1⟩ : Σ q : borderKer (dropDirSet wDir x) y, {α : dropIdxSet x → K // dropAggMap wDir x α = q.1.1}) =
              ⟨p2, x2⟩ := by
          intro p1 p2 x1 x2 hp hx; subst hp; exact congrArg (Sigma.mk p1) (Subtype.ext hx)
        exact hsig hp_eq hα_eq

private def dropRadicalEquiv {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} {i0 : Fin n} (hi0 : i0 ∈ dropIdxSet x) (y : Fin 3 → K) :
    Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)) ≃
      (freeIdxSet x → K) × (freeIdxSet x → K) × ((dropIdxSet x).erase i0 → K) ×
        (Σ p : borderKer (dropDirSet wDir x) y, {α : dropIdxSet x → K // dropAggMap wDir x α = p.1.1}) where
  toFun := dropRadicalToFun wDir coeff lamMat hi0 y
  invFun := dropRadicalInvFun wDir coeff lamMat hi0 y
  left_inv := dropRadicalLeftInv wDir coeff lamMat hi0 y
  right_inv := dropRadicalRightInv wDir coeff lamMat hi0 y

theorem card_radical_drop {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} (hD : (dropIdxSet x).Nonempty) (y : Fin 3 → K) :
    Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y))) =
      3 ^ (2 * (zeroIdxSet x).card - 1 - (dropDirSet wDir x).card) *
        Nat.card (borderKer (dropDirSet wDir x) y) ∧
    ∀ v ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, y)), v.2.2.1 = 0 := by
  let D := dropIdxSet x; let Z := zeroIdxSet x; let F := freeIdxSet x; let S := dropDirSet wDir x
  obtain ⟨i0, hi0⟩ := hD
  refine ⟨?_, drop_zeta_zero wDir coeff lamMat ⟨i0, hi0⟩ y⟩
  have hDF_disj : Disjoint D F := by
    rw [Finset.disjoint_left]; intro i hiD hiF
    exact (Finset.mem_filter.mp hiD).2.2 (Finset.mem_filter.mp hiF).2.2
  have hDF_union : D ∪ F = Z := by
    ext i
    simp only [D, F, Z, dropIdxSet, freeIdxSet, zeroIdxSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hp : xPrev x i = 0 <;> simp [hp]
  have hZ_card : Z.card = D.card + F.card := by
    rw [← hDF_union, Finset.card_union_of_disjoint hDF_disj]
  have hS_le_D : S.card ≤ D.card := Finset.card_image_le
  have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr ⟨i0, hi0⟩
  have hD'_card : (D.erase i0).card = D.card - 1 := Finset.card_erase_of_mem hi0
  have : Finite (borderKer S y) := by unfold borderKer; infer_instance
  let : Fintype (borderKer S y) := Fintype.ofFinite (borderKer S y)
  rw [Nat.card_congr (dropRadicalEquiv wDir coeff lamMat hi0 y), Nat.card_prod, Nat.card_prod,
    Nat.card_prod, Nat.card_sigma]
  have hfib (p : borderKer S y) :
      Nat.card {α : D → K // dropAggMap wDir x α = p.1.1} = 3 ^ (D.card - S.card) := by
    have hf := card_fiber_of_surj (dropAggMap wDir x) (dropAggMap_surj wDir x) p.1.1
    have hcD : Nat.card (D → K) = 3 ^ D.card := by rw [Nat.card_pi]; simp
    have hcS : Nat.card (S → K) = 3 ^ S.card := by rw [Nat.card_pi]; simp
    rw [hcD, hcS] at hf
    have hpow : 3 ^ (D.card - S.card) * 3 ^ S.card = 3 ^ D.card := by
      rw [← pow_add, Nat.sub_add_cancel hS_le_D]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hf.trans hpow.symm)
  rw [Finset.sum_congr rfl fun p _ => hfib p, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]
  have hcF : Nat.card (F → K) = 3 ^ F.card := by rw [Nat.card_pi]; simp
  have hcD' : Nat.card ((D.erase i0) → K) = 3 ^ (D.erase i0).card := by rw [Nat.card_pi]; simp
  rw [hcF, hcD', hD'_card]
  have hmul : 3 ^ F.card * 3 ^ F.card * 3 ^ (D.card - 1) * 3 ^ (D.card - S.card) =
      3 ^ (2 * Z.card - 1 - S.card) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  calc 3 ^ F.card * (3 ^ F.card * (3 ^ (D.card - 1) * (Nat.card (borderKer S y) * 3 ^ (D.card - S.card))))
      = (3 ^ F.card * 3 ^ F.card * 3 ^ (D.card - 1) * 3 ^ (D.card - S.card)) * Nat.card (borderKer S y) := by ring
    _ = 3 ^ (2 * Z.card - 1 - S.card) * Nat.card (borderKer S y) := by rw [hmul]

-- Exact per-drop-x formulas on all 27 vectors y and drop-loss identity

theorem drop_per_x_all {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} (hD : (dropIdxSet x).Nonempty)
    (hvalid : validDirSet (dropDirSet wDir x)) :
    let z := (zeroIdxSet x).card
    let S := dropDirSet wDir x
    1 ≤ z ∧
    81 * (Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, 0))) +
      2 * Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, excRay))) +
      2 * ∑ k : Fin 12, Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, ordRay k)))) +
      9 ^ z * subsetLossA S =
    81 * (9 ^ (z + 4) + 2 * 9 ^ (z + 2) + 24 * 9 ^ (z - 1)) := by
  intro z S
  have hS_ne : S.Nonempty := hD.image wDir
  have hz_ge_S : S.card ≤ z := by
    have hsub : dropIdxSet x ⊆ zeroIdxSet x := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
    exact le_trans Finset.card_image_le (Finset.card_le_card hsub)
  have hS1 : 1 ≤ S.card := hvalid.1
  have hS4 : S.card ≤ 4 := hvalid.2.1
  have hz1 : 1 ≤ z := le_trans hS1 hz_ge_S
  have hc1 : 1 ≤ colorCount S := Finset.card_pos.mpr (hS_ne.image _)
  refine ⟨hz1, ?_⟩
  have hr0 := (card_radical_drop wDir coeff lamMat hD 0).1
  have hre := (card_radical_drop wDir coeff lamMat hD excRay).1
  have hro (k : Fin 12) := (card_radical_drop wDir coeff lamMat hD (ordRay k)).1
  rw [hr0, hre]
  simp_rw [hro]
  rw [card_borderKer_zero hvalid, card_borderKer_exc hS_ne]
  have h0_pow : 3 ^ (2 * z - 1 - S.card) * 3 ^ (11 - S.card) = 9 ^ (z + 5 - S.card) := by
    rw [← pow_add]
    have heq : 2 * z - 1 - S.card + (11 - S.card) = 2 * (z + 5 - S.card) := by omega
    rw [heq, pow_mul]; rfl
  have hc_le : colorCount S ≤ 3 := by
    have hsub : S.image (fun s : Fin 8 => s.val / 3) ⊆ ({0, 1, 2} : Finset ℕ) := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨s, _, rfl⟩
      have : s.val / 3 = 0 ∨ s.val / 3 = 1 ∨ s.val / 3 = 2 := by omega
      rcases this with h | h | h <;> simp [h]
    exact le_trans (Finset.card_le_card hsub) (by decide)
  have he_pow : 3 ^ (2 * z - 1 - S.card) * 3 ^ (S.card + 7 - 2 * colorCount S) =
      9 ^ (z + 3 - colorCount S) := by
    rw [← pow_add]
    have heq : 2 * z - 1 - S.card + (S.card + 7 - 2 * colorCount S) = 2 * (z + 3 - colorCount S) := by omega
    rw [heq, pow_mul]; rfl
  have ho_term (k : Fin 12) :
      81 * (2 * (3 ^ (2 * z - 1 - S.card) * Nat.card (borderKer S (ordRay k)))) +
        (if hasActiveTriple k S then 16 * 9 ^ z else 0) =
      81 * (2 * 9 ^ (z - 1)) := by
    rw [card_borderKer_ord k hS_ne hS4]
    by_cases ha : hasActiveTriple k S
    · rw [ite_eq_left ha, ite_eq_left ha]
      rcases ha with ⟨a, haS, b, hbS, c, hcS, hab, hbc, _⟩
      have h3 : 3 ≤ S.card := by
        have hsub : ({a, b, c} : Finset (Fin 8)) ⊆ S := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
        have hcard3 : ({a, b, c} : Finset (Fin 8)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hbc.ne]
          · simp [hab.ne, (lt_trans hab hbc).ne]
        exact hcard3 ▸ Finset.card_le_card hsub
      have hpow : 3 ^ (2 * z - 1 - S.card) * 3 ^ (S.card + 11 - 14) = 9 ^ (z - 2) := by
        rw [← pow_add]
        have heq : 2 * z - 1 - S.card + (S.card + 11 - 14) = 2 * (z - 2) := by omega
        rw [heq, pow_mul]; rfl
      have hz2 : 9 ^ (z - 1) = 9 * 9 ^ (z - 2) := by
        calc 9 ^ (z - 1) = 9 ^ ((z - 2) + 1) := by congr 1; omega
          _ = 9 * 9 ^ (z - 2) := by rw [pow_succ]; ring
      have hzz : 9 ^ z = 81 * 9 ^ (z - 2) := by
        calc 9 ^ z = 9 ^ ((z - 2) + 2) := by congr 1; omega
          _ = 81 * 9 ^ (z - 2) := by rw [pow_add]; ring
      rw [hpow, hz2, hzz]; ring
    · rw [ite_eq_right ha, ite_eq_right ha, add_zero]
      have hpow : 3 ^ (2 * z - 1 - S.card) * 3 ^ (S.card + 11 - 12) = 9 ^ (z - 1) := by
        rw [← pow_add]
        have heq : 2 * z - 1 - S.card + (S.card + 11 - 12) = 2 * (z - 1) := by omega
        rw [heq, pow_mul]; rfl
      rw [hpow]
  rw [h0_pow, he_pow]
  have hsum_o : 81 * (2 * ∑ k : Fin 12, 3 ^ (2 * z - 1 - S.card) * Nat.card (borderKer S (ordRay k))) +
      16 * (Finset.univ.filter (fun k : Fin 12 => hasActiveTriple k S)).card * 9 ^ z =
      81 * (24 * 9 ^ (z - 1)) := by
    have h1 : (∑ k : Fin 12, (81 * (2 * (3 ^ (2 * z - 1 - S.card) * Nat.card (borderKer S (ordRay k)))) +
        if hasActiveTriple k S then 16 * 9 ^ z else 0)) = ∑ _ : Fin 12, 81 * (2 * 9 ^ (z - 1)) :=
      Finset.sum_congr rfl fun k _ => ho_term k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite,
      Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    linarith
  have h0_diff : 9 ^ (z + 5 - S.card) + 9 ^ z * (9 ^ 4 - 9 ^ (5 - S.card)) = 9 ^ (z + 4) := by
    have hle : z + (5 - S.card) = z + 5 - S.card := by omega
    rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_add, hle]
    exact Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) (by omega))
  have he_diff : 9 ^ (z + 3 - colorCount S) + 9 ^ z * (9 ^ 2 - 9 ^ (3 - colorCount S)) = 9 ^ (z + 2) := by
    have hle : z + (3 - colorCount S) = z + 3 - colorCount S := by omega
    rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_add, hle]
    exact Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) (by omega))
  unfold subsetLossA
  dsimp only
  linarith

theorem drop_per_x_u0 {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) {x : Fin n → K} (hD : (dropIdxSet x).Nonempty)
    (hvalid : validDirSet (dropDirSet wDir x)) :
    let z := (zeroIdxSet x).card
    let S := dropDirSet wDir x
    81 * (Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, 0))) +
      2 * ∑ k : Fin 12, if k.val < 4 then
        Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, ordRay k))) else 0) +
      9 ^ z * subsetLossB S =
    81 * (9 ^ (z + 4) + 8 * 9 ^ (z - 1)) := by
  intro z S
  have hS_ne : S.Nonempty := hD.image wDir
  have hz_ge_S : S.card ≤ z := by
    have hsub : dropIdxSet x ⊆ zeroIdxSet x := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
    exact le_trans Finset.card_image_le (Finset.card_le_card hsub)
  have hS1 : 1 ≤ S.card := hvalid.1
  have hS4 : S.card ≤ 4 := hvalid.2.1
  have hz1 : 1 ≤ z := le_trans hS1 hz_ge_S
  have hr0 := (card_radical_drop wDir coeff lamMat hD 0).1
  have hro (k : Fin 12) := (card_radical_drop wDir coeff lamMat hD (ordRay k)).1
  rw [hr0, card_borderKer_zero hvalid]
  have h0_pow : 3 ^ (2 * z - 1 - S.card) * 3 ^ (11 - S.card) = 9 ^ (z + 5 - S.card) := by
    rw [← pow_add]
    have heq : 2 * z - 1 - S.card + (11 - S.card) = 2 * (z + 5 - S.card) := by omega
    rw [heq, pow_mul]; rfl
  rw [h0_pow]
  have ho_term (k : Fin 12) :
      81 * (2 * (if k.val < 4 then
          Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, ordRay k))) else 0)) +
        (if k.val < 4 ∧ hasActiveTriple k S then 16 * 9 ^ z else 0) =
      if k.val < 4 then 81 * (2 * 9 ^ (z - 1)) else 0 := by
    by_cases hk4 : k.val < 4
    · rw [ite_eq_left hk4, ite_eq_left hk4, hro k, card_borderKer_ord k hS_ne hS4]
      by_cases ha : hasActiveTriple k S
      · rw [ite_eq_left ha, ite_eq_left ⟨hk4, ha⟩]
        rcases ha with ⟨a, haS, b, hbS, c, hcS, hab, hbc, _⟩
        have h3 : 3 ≤ S.card := by
          have hsub : ({a, b, c} : Finset (Fin 8)) ⊆ S := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          have hcard3 : ({a, b, c} : Finset (Fin 8)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hbc.ne]
            · simp [hab.ne, (lt_trans hab hbc).ne]
          exact hcard3 ▸ Finset.card_le_card hsub
        have hpow : 3 ^ (2 * z - 1 - S.card) * 3 ^ (S.card + 11 - 14) = 9 ^ (z - 2) := by
          rw [← pow_add]
          have heq : 2 * z - 1 - S.card + (S.card + 11 - 14) = 2 * (z - 2) := by omega
          rw [heq, pow_mul]; rfl
        have hz2 : 9 ^ (z - 1) = 9 * 9 ^ (z - 2) := by
          calc 9 ^ (z - 1) = 9 ^ ((z - 2) + 1) := by congr 1; omega
            _ = 9 * 9 ^ (z - 2) := by rw [pow_succ]; ring
        have hzz : 9 ^ z = 81 * 9 ^ (z - 2) := by
          calc 9 ^ z = 9 ^ ((z - 2) + 2) := by congr 1; omega
            _ = 81 * 9 ^ (z - 2) := by rw [pow_add]; ring
        rw [hpow, hz2, hzz]; ring
      · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.2), add_zero]
        have hpow : 3 ^ (2 * z - 1 - S.card) * 3 ^ (S.card + 11 - 12) = 9 ^ (z - 1) := by
          rw [← pow_add]
          have heq : 2 * z - 1 - S.card + (S.card + 11 - 12) = 2 * (z - 1) := by omega
          rw [heq, pow_mul]; rfl
        rw [hpow]
    · rw [ite_eq_right hk4, ite_eq_right hk4, ite_eq_right (fun h => hk4 h.1)]
  have hsum_o : 81 * (2 * ∑ k : Fin 12, if k.val < 4 then
        Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, ordRay k))) else 0) +
      16 * (Finset.univ.filter (fun k : Fin 12 => k.val < 4 ∧ hasActiveTriple k S)).card * 9 ^ z =
      81 * (8 * 9 ^ (z - 1)) := by
    have h1 : (∑ k : Fin 12, (81 * (2 * (if k.val < 4 then
        Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, ordRay k))) else 0)) +
        if k.val < 4 ∧ hasActiveTriple k S then 16 * 9 ^ z else 0)) =
        ∑ k : Fin 12, if k.val < 4 then 81 * (2 * 9 ^ (z - 1)) else 0 :=
      Finset.sum_congr rfl fun k _ => ho_term k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 : (∑ k : Fin 12, if k.val < 4 ∧ hasActiveTriple k S then 16 * 9 ^ z else 0) =
        (Finset.univ.filter (fun k : Fin 12 => k.val < 4 ∧ hasActiveTriple k S)).card * (16 * 9 ^ z) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
    have h3 : (∑ k : Fin 12, if k.val < 4 then 81 * (2 * 9 ^ (z - 1)) else 0) =
        4 * (81 * (2 * 9 ^ (z - 1))) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
      have hc4 : (Finset.univ.filter (fun k : Fin 12 => k.val < 4)).card = 4 := by decide +kernel
      rw [hc4]
    rw [h2, h3] at h1
    linarith
  have h0_diff : 9 ^ (z + 5 - S.card) + 9 ^ z * (9 ^ 4 - 9 ^ (5 - S.card)) = 9 ^ (z + 4) := by
    have hle : z + (5 - S.card) = z + 5 - S.card := by omega
    rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_add, hle]
    exact Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) (by omega))
  unfold subsetLossB
  dsimp only
  linarith

-- Partition of Fin n -> K into {0}, nonzero no-drop, and drop vectors

theorem vecX_trichotomy {n : ℕ} (x : Fin n → K) :
    (x = 0) ∨ (∃ j : Fin n, isNoDropNZ x j) ∨ (dropIdxSet x).Nonempty := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · right
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx0 (funext hall)
    let S := Finset.univ.filter (fun i : Fin n => x i ≠ 0)
    have hSne : S.Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j := S.min' hSne
    have hj_mem : x j ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hj_lt : ∀ i : Fin n, i < j → x i = 0 := by
      intro i hi
      by_contra hnz
      have hge := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩)
      exact not_lt.mpr hge hi
    by_cases hall : ∀ i : Fin n, j ≤ i → x i ≠ 0
    · exact Or.inl ⟨j, hj_lt, hall⟩
    · right
      push Not at hall
      let T := Finset.univ.filter (fun i : Fin n => j < i ∧ x i = 0)
      have hTne : T.Nonempty := by
        rcases hall with ⟨i, hji, hi0⟩
        have hgt : j < i := lt_of_le_of_ne hji (fun h => hj_mem (h ▸ hi0))
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt, hi0⟩⟩
      let i1 := T.min' hTne
      have hi1 := (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
      have hpos : 0 < i1.val := by
        have : j.val < i1.val := hi1.1
        omega
      let ip : Fin n := ⟨i1.val - 1, by omega⟩
      have hip_nz : x ip ≠ 0 := by
        intro hp0
        by_cases hjp : j < ip
        · have hle := Finset.min'_le T ip (Finset.mem_filter.mpr ⟨Finset.mem_univ ip, hjp, hp0⟩)
          have : i1.val ≤ ip.val := hle
          dsimp only [ip] at this; omega
        · have heq : ip = j := Fin.ext (by
            have h1 : j.val < i1.val := hi1.1
            have h2 : ¬j.val < ip.val := hjp
            dsimp only [ip] at h2 ⊢; omega)
          exact hj_mem (heq ▸ hp0)
      refine ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ i1, hi1.2, ?_⟩⟩
      unfold xPrev; rw [dite_eq_left hpos]; exact hip_nz

theorem sum_nine_pow_zero_all (n : ℕ) :
    (∑ x : Fin n → K, 9 ^ (zeroIdxSet x).card) = 11 ^ n := by
  induction n with
  | zero =>
    simp; exact Finset.eq_empty_of_isEmpty _
  | succ m ih =>
    let e : (Fin (m + 1) → K) ≃ K × (Fin m → K) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun x => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => Prod.ext rfl rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hcard (c : K) (y : Fin m → K) :
        (zeroIdxSet (e.symm (c, y))).card = (if c = 0 then 1 else 0) + (zeroIdxSet y).card := by
      have hbi : zeroIdxSet (e.symm (c, y)) =
          (if c = 0 then {0} else ∅) ∪ (zeroIdxSet y).map ⟨Fin.succ, Fin.succ_injective m⟩ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · by_cases hc : c = 0 <;> simp [e, zeroIdxSet, hc]
        · intro j
          have hne0 : j.succ ≠ 0 := Fin.succ_ne_zero j
          have hnot0 : j.succ ∉ (if c = 0 then ({0} : Finset (Fin (m + 1))) else ∅) := by
            split_ifs <;> simp [hne0]
          simp [e, zeroIdxSet, hnot0]
      rw [hbi, Finset.card_union_of_disjoint, Finset.card_map]
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        rcases Finset.mem_map.mp hi2 with ⟨j, _, rfl⟩
        split_ifs at hi1
        · exact Fin.succ_ne_zero j (Finset.mem_singleton.mp hi1)
        · exact absurd hi1 (Finset.notMem_empty _)
    simp_rw [hcard, pow_add, ← Finset.mul_sum, ih, ← Finset.sum_mul]
    have hK : (∑ c : K, 9 ^ (if c = 0 then 1 else 0)) = 11 := by decide +kernel
    rw [hK, pow_succ]; ring

theorem geomH_eq_sum (n : ℕ) :
    geomH n = ∑ j : Fin n, 2 ^ (n - j.val) * 9 ^ j.val := by
  have h7 : 7 * (∑ j : Fin n, 2 ^ (n - j.val) * 9 ^ j.val) = 2 * (9 ^ n - 2 ^ n) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hstep : (∑ j : Fin m, 2 ^ (m + 1 - j.castSucc.val) * 9 ^ j.castSucc.val) =
          2 * ∑ j : Fin m, 2 ^ (m - j.val) * 9 ^ j.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have heq : m + 1 - j.val = (m - j.val) + 1 := by omega
        simp only [Fin.val_castSucc, heq, pow_succ]; ring
      rw [hstep, mul_add, ← mul_assoc, mul_comm 7 2, mul_assoc, ih]
      simp only [Fin.val_last, show m + 1 - m = 1 by omega, pow_one]
      have hle : 2 ^ m ≤ 9 ^ m := Nat.pow_le_pow_left (by decide) m
      have hle1 : 2 ^ (m + 1) ≤ 9 ^ (m + 1) := Nat.pow_le_pow_left (by decide) (m + 1)
      zify [hle, hle1]
      rw [pow_succ, pow_succ]
      ring
  cases n with
  | zero => simp [geomH]
  | succ m =>
    change 2 * (9 ^ (m + 1) - 2 ^ (m + 1)) / 7 = _
    rw [← h7, Nat.mul_div_cancel_left _ (by decide)]

theorem sum_noDrop_nine_pow (n : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => ∃ j : Fin n, isNoDropNZ x j),
      9 ^ (zeroIdxSet x).card) = geomH n := by
  rw [geomH_eq_sum]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun j => Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j)) := by
    intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2 j1 le_rfl (h2.1 j1 hlt)
    · exact h2.2 j2 le_rfl (h1.1 j2 hgt)
  have hbij : (Finset.univ.filter (fun x : Fin n → K => ∃ j : Fin n, isNoDropNZ x j)).sum
      (fun x => 9 ^ (zeroIdxSet x).card) =
      ∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j), 9 ^ j.val := by
    have hunion : Finset.univ.filter (fun x : Fin n → K => ∃ j : Fin n, isNoDropNZ x j) =
        Finset.univ.biUnion (fun j : Fin n => Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j)) := by
      ext x; simp
    rw [hunion, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x hx => ?_
    have hnd := (Finset.mem_filter.mp hx).2
    have hzc : (zeroIdxSet x).card = j.val := by
      have heq : zeroIdxSet x = Finset.univ.filter (fun i : Fin n => i < j) := by
        ext i; simp only [zeroIdxSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h0; by_contra hge; exact hnd.2 i (not_lt.mp hge) h0
        · exact hnd.1 i
      rw [heq, ← Fintype.card_fin j.val, ← Finset.card_univ]
      refine Finset.card_bij (fun (i : Fin n) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j.val)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ h; exact Fin.ext (congrArg (fun t : Fin j.val => t.val) h)
      · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩
    rw [hzc]
  rw [hbij]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_const, smul_eq_mul]
  congr 1
  let e : {x : Fin n → K // isNoDropNZ x j} ≃ (Fin (n - j.val) → NZK) :=
    { toFun := fun x t => ⟨x.1 ⟨j.val + t.val, by omega⟩, x.2.2 ⟨j.val + t.val, by omega⟩ (by show j.val ≤ j.val + t.val; omega)⟩
      invFun := fun f => ⟨fun i => if h : j.val ≤ i.val then (f ⟨i.val - j.val, by omega⟩).1 else 0,
        fun i hi => by
          dsimp only
          have hge : ¬j.val ≤ i.val := by show ¬j.val ≤ i.val; have : i.val < j.val := hi; omega
          rw [dite_eq_right hge],
        fun i hi => by
          dsimp only
          have hle : j.val ≤ i.val := hi
          rw [dite_eq_left hle]; exact (f ⟨i.val - j.val, by omega⟩).2⟩
      left_inv := fun x => by
        apply Subtype.ext; ext i
        dsimp only
        by_cases h : j.val ≤ i.val
        · rw [dite_eq_left h]; exact congrArg x.1 (Fin.ext (by show j.val + (i.val - j.val) = i.val; omega))
        · rw [dite_eq_right h]; exact (x.2.1 i (by show i.val < j.val; omega)).symm
      right_inv := fun f => by
        ext t
        have h : j.val ≤ j.val + t.val := by omega
        change (if h : j.val ≤ j.val + t.val then (f ⟨j.val + t.val - j.val, _⟩).1 else 0) = (f t).1
        rw [dite_eq_left h]; congr 2; exact Fin.ext (show j.val + t.val - j.val = t.val by omega) }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, card_nzk, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem sum_drop_nine_pow (n : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
      9 ^ (zeroIdxSet x).card) + 9 ^ n + geomH n = 11 ^ n := by
  have hdisj1 : Disjoint ({0} : Finset (Fin n → K))
      (Finset.univ.filter (fun x : Fin n → K => ∃ j : Fin n, isNoDropNZ x j)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_singleton.mp hx1] at hx2
    rcases (Finset.mem_filter.mp hx2).2 with ⟨j, _, h2⟩
    exact h2 j le_rfl rfl
  have hdisj2 : Disjoint (({0} : Finset (Fin n → K)) ∪
      Finset.univ.filter (fun x : Fin n → K => ∃ j : Fin n, isNoDropNZ x j))
      (Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases (Finset.mem_filter.mp hx2).2 with ⟨i, hiD⟩
    have hi := (Finset.mem_filter.mp hiD).2
    rcases Finset.mem_union.mp hx1 with h0 | hnd
    · rw [Finset.mem_singleton.mp h0] at hi
      have : xPrev (0 : Fin n → K) i = 0 := by unfold xPrev; split_ifs <;> rfl
      exact hi.2 this
    · rcases (Finset.mem_filter.mp hnd).2 with ⟨j, hlt, hge⟩
      have hpos : 0 < i.val := by
        by_contra h0; unfold xPrev at hi; rw [dite_eq_right h0] at hi; exact hi.2 rfl
      have hip_nz : x ⟨i.val - 1, by omega⟩ ≠ 0 := by
        unfold xPrev at hi; rw [dite_eq_left hpos] at hi; exact hi.2
      have hji : j ≤ ⟨i.val - 1, by omega⟩ := by
        by_contra hlt2; exact hip_nz (hlt _ (not_le.mp hlt2))
      exact hge i (by show j.val ≤ i.val; have : j.val ≤ i.val - 1 := hji; omega) hi.1
  have huniv : ({0} : Finset (Fin n → K)) ∪
      Finset.univ.filter (fun x : Fin n → K => ∃ j : Fin n, isNoDropNZ x j) ∪
      Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases vecX_trichotomy x with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have htot := sum_nine_pow_zero_all n
  rw [← huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
    sum_noDrop_nine_pow] at htot
  have hzc0 : (zeroIdxSet (0 : Fin n → K)).card = n := by
    have : zeroIdxSet (0 : Fin n → K) = Finset.univ := by ext i; simp [zeroIdxSet]
    rw [this, Finset.card_univ, Fintype.card_fin]
  rw [hzc0] at htot
  linarith


end Pencil2n12

end OddSpectrum.Upper.Block11D
