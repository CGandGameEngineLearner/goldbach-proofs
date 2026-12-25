import Mathlib
import Conjectures.CenterManuscripts.QuinticSolutionAlgorithms.ApSys
import Conjectures.CenterManuscripts.QuinticSolutionAlgorithms.GenDefs

open Polynomial QFE

namespace QuinticSolAlg

noncomputable section

/-! ## Specification of `divModJq` -/

lemma listToPoly_eq_foldl_reverse (p : List ℤ) :
    listToPoly p = p.reverse.foldl (fun acc a => C a + X * acc) 0 := by
  have hfold : ∀ (l : List ℤ) (acc : ℤ[X]),
      l.foldl (fun s a => C a + X * s) acc =
        listToPoly l.reverse + X ^ l.length * acc := by
    intro l
    induction l with
    | nil => intro acc; simp [listToPoly]
    | cons a as ih =>
      intro acc
      rw [List.foldl_cons, ih, List.reverse_cons, List.length_cons]
      have happ : ∀ (u : List ℤ) (x : ℤ),
          listToPoly (u ++ [x]) = listToPoly u + X ^ u.length * C x := by
        intro u x
        induction u with
        | nil => simp [listToPoly]
        | cons y ys ihy =>
          simp only [List.cons_append, listToPoly, List.foldr_cons, List.length_cons, pow_succ]
          change C y + X * listToPoly (ys ++ [x]) = C y + X * listToPoly ys + X ^ ys.length * X * C x
          rw [ihy]; ring
      rw [happ, List.length_reverse, pow_succ]
      ring
  have h := hfold p.reverse 0
  simpa using h.symm

lemma divModJqStep_spec (d : ℕ) (hd : 0 < d) (qr : List ℤ × List ℤ) (hr : qr.2.length ≤ d) (a : ℤ) :
    (divModJqStep d qr a).2.length ≤ d ∧
    listToPoly (divModJqStep d qr a).1 * (X ^ d + C 10) + listToPoly (divModJqStep d qr a).2 =
      C a + X * (listToPoly qr.1 * (X ^ d + C 10) + listToPoly qr.2) := by
  unfold divModJqStep
  dsimp only
  set r1 : List ℤ := a :: qr.2
  set c : ℤ := r1[d]?.getD 0
  set rnew : List ℤ := (List.range d).map fun i =>
    bif decide (i = 0) then a - 10 * c else r1[i]?.getD 0
  refine ⟨by simp [rnew], ?_⟩
  have hstep_r : listToPoly r1 = listToPoly rnew + C c * (X ^ d + C 10) := by
    ext k
    rw [listToPoly_coeff, coeff_add, listToPoly_coeff, coeff_C_mul, coeff_add, coeff_X_pow, coeff_C]
    by_cases hk0 : k = 0
    · subst hk0
      have hd0 : (0 : ℕ) ≠ d := hd.ne
      simp only [r1, rnew, List.getElem?_cons_zero, Option.getD_some, List.getElem?_map,
        List.getElem?_range hd, Option.map_some, decide_true, Bool.cond_true, hd0, ↓reduceIte,
        zero_add]
      ring
    · by_cases hkd : k < d
      · have hne : k ≠ d := hkd.ne
        simp only [rnew, List.getElem?_map, List.getElem?_range hkd, Option.map_some,
          Option.getD_some, decide_eq_false hk0, decide_false, Bool.cond_false, hne, ↓reduceIte,
          hk0, add_zero, mul_zero]
      · by_cases hkeq : k = d
        · rw [hkeq]
          have hge : rnew.length ≤ d := by simp [rnew]
          rw [List.getElem?_eq_none hge, Option.getD_none]
          simp only [↓reduceIte, hd.ne', add_zero, mul_one, zero_add, c]
        · have hgt : d < k := by omega
          have hlen1 : r1.length ≤ k := by simp only [r1, List.length_cons]; omega
          have hlen2 : rnew.length ≤ k := by simp only [rnew, List.length_map, List.length_range]; omega
          rw [List.getElem?_eq_none hlen1, List.getElem?_eq_none hlen2, Option.getD_none]
          simp [hkeq, hk0]
  have hr1_eq : listToPoly r1 = C a + X * listToPoly qr.2 := rfl
  have hq_eq : listToPoly (c :: qr.1) = C c + X * listToPoly qr.1 := rfl
  rw [hq_eq]
  linear_combination -hstep_r + hr1_eq

lemma divModJq_spec (d : ℕ) (hd : 0 < d) (p : List ℤ) :
    (divModJq d p).2.length ≤ d ∧
    listToPoly p = listToPoly (divModJq d p).1 * (X ^ d + C 10) + listToPoly (divModJq d p).2 := by
  unfold divModJq
  rw [listToPoly_eq_foldl_reverse]
  have hfold : ∀ (l : List ℤ) (qr : List ℤ × List ℤ), qr.2.length ≤ d →
      (l.foldl (divModJqStep d) qr).2.length ≤ d ∧
      l.foldl (fun acc a => C a + X * acc) (listToPoly qr.1 * (X ^ d + C 10) + listToPoly qr.2) =
        listToPoly (l.foldl (divModJqStep d) qr).1 * (X ^ d + C 10) +
          listToPoly (l.foldl (divModJqStep d) qr).2 := by
    intro l
    induction l with
    | nil => intro qr hlen; exact ⟨hlen, rfl⟩
    | cons a as ih =>
      intro qr hlen
      obtain ⟨hlen', hstep⟩ := divModJqStep_spec d hd qr hlen a
      rw [List.foldl_cons, List.foldl_cons, ← hstep]
      exact ih (divModJqStep d qr a) hlen'
  have h0 := hfold p.reverse ([], []) (by simp)
  simpa [listToPoly] using h0

lemma listToPoly_map_natDegree_lt {l : List ℤ} {d : ℕ} (hd : 0 < d) (hlen : l.length ≤ d) :
    ((listToPoly l).map (Int.castRingHom ℚ)).natDegree < d := by
  by_cases hz : (listToPoly l).map (Int.castRingHom ℚ) = 0
  · rw [hz, natDegree_zero]; exact hd
  · refine (Polynomial.natDegree_lt_iff_degree_lt hz).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_map, listToPoly_coeff, List.getElem?_eq_none (by omega), Option.getD_none, map_zero]

/-! ## Algebraic elements in `BB N` and their fraction semantics -/

def ioZ (N : ℕ) : BB N →ₐ[ℤ] RatFunc ℚ :=
  { io N with commutes' := fun n => by simp }

def Xb (N : ℕ) : BB N := algebraMap ℤ[X] (BB N) X
def Jb (N : ℕ) : BB N := algebraMap ℤ[X] (BB N) (JJ N)
def ginv (N : ℕ) : BB N := (((gU N)⁻¹ : (BB N)ˣ) : BB N)
def fUinv (N : ℕ) (i : Fin N) : BB N := (((fU N i)⁻¹ : (BB N)ˣ) : BB N)
def Y0b (N : ℕ) : BB N := Yn N 0
def lamb (N : ℕ) : BB N := 6 * Y0b N + 5
def z0b (N : ℕ) : BB N := ginv N + Jb N * (ginv N) ^ 2 + (Jb N) ^ 2 * (ginv N) ^ 3
def aXb (N : ℕ) : BB N := ((Xb N) ^ dd N + 10 * (lamb N) ^ dd N) ^ 3
def aGb (N : ℕ) : BB N := (ginv N - z0b N) ^ 3
def aFb (N : ℕ) (i : Fin N) : BB N := (fUinv N i - 1) ^ 3

def monBB (N : ℕ) (idx : ℕ × (ℕ × List ℕ)) : BB N :=
  (Xb N) ^ idx.1 * (ginv N) ^ idx.2.1 * ∏ i : Fin N, (fUinv N i) ^ (idx.2.2[i.val]?.getD 0)

lemma listToPoly_one_ne : listToPoly ([1] : List ℤ) ≠ 0 := by
  intro h; have := congrArg (fun p : ℤ[X] => p.coeff 0) h; simp [listToPoly] at this

lemma listToPoly_X : listToPoly ([0, 1] : List ℤ) = X := by
  simp [listToPoly]

lemma io_ginv (N : ℕ) : io N (ginv N) = (psi (GG N))⁻¹ := by
  have hmul : (gU N : BB N) * ginv N = 1 := Units.mul_inv (gU N)
  have h1 := congrArg (io N) hmul
  rw [map_mul, map_one, gU_val, iota_alg] at h1
  exact eq_inv_of_mul_eq_one_right h1

lemma io_fUinv (N : ℕ) (i : Fin N) : io N (fUinv N i) = (psi (FF N i.val))⁻¹ := by
  have hmul : (fU N i : BB N) * fUinv N i = 1 := Units.mul_inv (fU N i)
  have h1 := congrArg (io N) hmul
  rw [map_mul, map_one, fU_val, iota_alg] at h1
  exact eq_inv_of_mul_eq_one_right h1

lemma frac_const_int (c : ℤ) : frac ([c], [1]) = (c : RatFunc ℚ) := by
  simp [frac, val]

lemma fracAdd_den_ne {a b : List ℤ × List ℤ}
    (ha : listToPoly a.2 ≠ 0) (hb : listToPoly b.2 ≠ 0) :
    listToPoly (fracAdd a b).2 ≠ 0 := by
  unfold fracAdd; rw [listToPoly_polyMul]; exact mul_ne_zero ha hb

lemma fracSub_den_ne {a b : List ℤ × List ℤ}
    (ha : listToPoly a.2 ≠ 0) (hb : listToPoly b.2 ≠ 0) :
    listToPoly (fracSub a b).2 ≠ 0 := by
  unfold fracSub; rw [listToPoly_polyMul]; exact mul_ne_zero ha hb

lemma fracMul_den_ne {a b : List ℤ × List ℤ}
    (ha : listToPoly a.2 ≠ 0) (hb : listToPoly b.2 ≠ 0) :
    listToPoly (fracMul a b).2 ≠ 0 := by
  unfold fracMul; rw [listToPoly_polyMul]; exact mul_ne_zero ha hb

lemma fracPow_den_ne {a : List ℤ × List ℤ} (k : ℕ) (ha : listToPoly a.2 ≠ 0) :
    listToPoly (fracPow a k).2 ≠ 0 := by
  unfold fracPow; rw [listToPoly_polyPow]; exact pow_ne_zero k ha

lemma Y0Code_spec (N : ℕ) :
    listToPoly (Y0Code N).2 ≠ 0 ∧ frac (Y0Code N) = io N (Y0b N) := by
  obtain ⟨h1, h2⟩ := uCode_ne_zero N []
  have hden : listToPoly (Y0Code N).2 ≠ 0 := by
    unfold Y0Code YofCode fracDiv fracSub fracMul fracPow
    simp only [listToPoly_polyMul, listToPoly_polyPow]
    have h17 : listToPoly ([17] : List ℤ) ≠ 0 := by
      intro h; have := congrArg (fun p : ℤ[X] => p.coeff 0) h; simp [listToPoly] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 3 (mul_ne_zero h2 listToPoly_one_ne))
      (pow_ne_zero 2 (mul_ne_zero h2 listToPoly_one_ne))) h1) listToPoly_one_ne) h17
  refine ⟨hden, ?_⟩
  have hu_ne : io N (Un N 0) ≠ 0 := by
    have h0 : (fun i : Fin N => ([] : List ℤ)[i.val]?.getD 0) = 0 := by ext i; simp
    have hfr := frac_uCode N []
    rw [h0] at hfr
    rw [← hfr, frac]
    exact div_ne_zero (fun h => h1 ((val_eq_zero_iff _).mp h))
      (fun h => h2 ((val_eq_zero_iff _).mp h))
  have hy := congrArg (io N) (Un_y N 0)
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat] at hy
  have hfr : frac (uCode N []) = io N (Un N 0) := by
    have h0 : (fun i : Fin N => ([] : List ℤ)[i.val]?.getD 0) = 0 := by ext i; simp
    have h := frac_uCode N []
    rwa [h0] at h
  unfold Y0Code Y0b
  rw [frac_YofCode _ h1 h2, hfr]
  field_simp [hu_ne]
  linear_combination -hy

lemma lamCode_spec (N : ℕ) :
    listToPoly (lamCode N).2 ≠ 0 ∧ frac (lamCode N) = io N (lamb N) := by
  obtain ⟨hd, hf⟩ := Y0Code_spec N
  refine ⟨fracAdd_den_ne (fracMul_den_ne listToPoly_one_ne hd) listToPoly_one_ne, ?_⟩
  unfold lamCode lamb
  rw [frac_fracAdd _ _ (fracMul_den_ne listToPoly_one_ne hd) listToPoly_one_ne,
    frac_fracMul, hf, frac_const_int, frac_const_int]
  simp [map_add, map_mul, map_ofNat]

lemma ginvCode_spec (N : ℕ) :
    listToPoly (ginvCode N).2 ≠ 0 ∧ frac (ginvCode N) = io N (ginv N) := by
  refine ⟨by unfold ginvCode; rw [listToPoly_GG]; exact GG_ne_zero N, ?_⟩
  unfold ginvCode
  rw [io_ginv, frac, val_eq_psi, val_eq_psi, listToPoly_GG]
  simp [listToPoly, one_div]

lemma JbCode_spec (N : ℕ) :
    listToPoly (JbCode N).2 ≠ 0 ∧ frac (JbCode N) = io N (Jb N) := by
  refine ⟨listToPoly_one_ne, ?_⟩
  unfold JbCode Jb
  rw [iota_alg, frac, val_eq_psi, val_eq_psi, listToPoly_JJ]
  simp [listToPoly]

lemma z0Code_spec (N : ℕ) :
    listToPoly (z0Code N).2 ≠ 0 ∧ frac (z0Code N) = io N (z0b N) := by
  obtain ⟨hg_d, hg_f⟩ := ginvCode_spec N
  obtain ⟨hj_d, hj_f⟩ := JbCode_spec N
  have h1 : listToPoly (fracMul (JbCode N) (fracPow (ginvCode N) 2)).2 ≠ 0 :=
    fracMul_den_ne hj_d (fracPow_den_ne 2 hg_d)
  have h2 : listToPoly (fracAdd (ginvCode N) (fracMul (JbCode N) (fracPow (ginvCode N) 2))).2 ≠ 0 :=
    fracAdd_den_ne hg_d h1
  have h3 : listToPoly (fracMul (fracPow (JbCode N) 2) (fracPow (ginvCode N) 3)).2 ≠ 0 :=
    fracMul_den_ne (fracPow_den_ne 2 hj_d) (fracPow_den_ne 3 hg_d)
  refine ⟨fracAdd_den_ne h2 h3, ?_⟩
  unfold z0Code z0b
  rw [frac_fracAdd _ _ h2 h3, frac_fracAdd _ _ hg_d h1, frac_fracMul, frac_fracMul,
    frac_fracPow, frac_fracPow, frac_fracPow, hg_f, hj_f]
  simp

lemma aXCode_spec (N : ℕ) :
    listToPoly (aXCode N).2 ≠ 0 ∧ frac (aXCode N) = io N (aXb N) := by
  obtain ⟨hl_d, hl_f⟩ := lamCode_spec N
  have h1 : listToPoly (fracMul ([10], [1]) (fracPow (lamCode N) (ddCode N))).2 ≠ 0 :=
    fracMul_den_ne listToPoly_one_ne (fracPow_den_ne _ hl_d)
  refine ⟨fracPow_den_ne 3 (fracAdd_den_ne listToPoly_one_ne h1), ?_⟩
  unfold aXCode aXb Xb
  rw [frac_fracPow, frac_fracAdd _ _ listToPoly_one_ne h1, frac_fracMul, frac_fracPow,
    hl_f, frac_const_int, ddCode_eq]
  have hX : frac (polyPow [0, 1] (dd N), [1]) = io N (algebraMap ℤ[X] (BB N) X) ^ dd N := by
    rw [iota_alg, frac, val_eq_psi, val_eq_psi, listToPoly_polyPow, listToPoly_X, map_pow]
    simp [listToPoly]
  rw [hX]
  simp [map_pow, map_add, map_mul, map_ofNat]

lemma aGCode_spec (N : ℕ) :
    listToPoly (aGCode N).2 ≠ 0 ∧ frac (aGCode N) = io N (aGb N) := by
  obtain ⟨hg_d, hg_f⟩ := ginvCode_spec N
  obtain ⟨hz_d, hz_f⟩ := z0Code_spec N
  refine ⟨fracPow_den_ne 3 (fracSub_den_ne hg_d hz_d), ?_⟩
  unfold aGCode aGb
  rw [frac_fracPow, frac_fracSub _ _ hg_d hz_d, hg_f, hz_f]
  simp

lemma aFCode_spec (N : ℕ) (i : Fin N) :
    listToPoly (aFCode N i.val).2 ≠ 0 ∧ frac (aFCode N i.val) = io N (aFb N i) := by
  have hf_d : listToPoly (([1], FFCode N i.val) : List ℤ × List ℤ).2 ≠ 0 := by
    dsimp only; rw [listToPoly_FF]; exact FF_ne_zero N i.val
  refine ⟨fracPow_den_ne 3 (fracSub_den_ne hf_d listToPoly_one_ne), ?_⟩
  unfold aFCode aFb
  rw [frac_fracPow, frac_fracSub _ _ hf_d listToPoly_one_ne, frac_const_int]
  have hf : frac ([1], FFCode N i.val) = io N (fUinv N i) := by
    rw [io_fUinv, frac, val_eq_psi, val_eq_psi, listToPoly_FF]
    simp [listToPoly, one_div]
  rw [hf]
  simp

lemma monFrac_spec (N : ℕ) (idx : ℕ × (ℕ × List ℕ)) :
    listToPoly (monFrac N idx).2 ≠ 0 ∧ frac (monFrac N idx) = io N (monBB N idx) := by
  unfold monFrac monBB
  have hdenF : ∀ k (hk : k ≤ N),
      listToPoly ((List.range k).foldl
        (fun acc i => polyMul acc (polyPow (FFCode N i) (idx.2.2[i]?.getD 0))) [1]) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k),
        (FF N i.val) ^ (idx.2.2[i.val]?.getD 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [listToPoly]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        listToPoly_polyMul, ih (Nat.le_of_succ_le hk), listToPoly_polyPow, listToPoly_FF]
      let ik : Fin N := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun i : Fin N => i.val < k + 1) =
          insert ik (Finset.univ.filter (fun i : Fin N => i.val < k)) := by
        ext i; simp [ik, Fin.ext_iff]; omega
      have hnotmem : ik ∉ Finset.univ.filter (fun i : Fin N => i.val < k) := by simp [ik]
      rw [hfilt, Finset.prod_insert hnotmem, mul_comm]
  have hF_full : listToPoly ((List.range N).foldl
      (fun acc i => polyMul acc (polyPow (FFCode N i) (idx.2.2[i]?.getD 0))) [1]) =
      ∏ i : Fin N, (FF N i.val) ^ (idx.2.2[i.val]?.getD 0) := by
    have h := hdenF N le_rfl
    have hall : Finset.univ.filter (fun i : Fin N => i.val < N) = Finset.univ := by
      ext i; simp [i.isLt]
    rwa [hall] at h
  have hF_ne : (∏ i : Fin N, (FF N i.val) ^ (idx.2.2[i.val]?.getD 0)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (FF_ne_zero N i.val)
  have hden_eq : listToPoly (polyMul (polyPow (GGCode N) idx.2.1)
      ((List.range N).foldl
        (fun acc i => polyMul acc (polyPow (FFCode N i) (idx.2.2[i]?.getD 0))) [1])) =
      (GG N) ^ idx.2.1 * ∏ i : Fin N, (FF N i.val) ^ (idx.2.2[i.val]?.getD 0) := by
    rw [listToPoly_polyMul, listToPoly_polyPow, listToPoly_GG, hF_full]
  refine ⟨by rw [hden_eq]; exact mul_ne_zero (pow_ne_zero _ (GG_ne_zero N)) hF_ne, ?_⟩
  rw [frac, val_eq_psi, val_eq_psi, listToPoly_polyPow, listToPoly_X, hden_eq]
  simp only [map_mul, map_pow, map_prod, io_ginv, io_fUinv, Xb, iota_alg,
    div_eq_mul_inv, mul_inv, inv_pow, Finset.prod_inv_distrib]
  ring

lemma linCombFrac_spec (N : ℕ) (mons : List (ℕ × (ℕ × List ℕ))) (coeffs : List ℤ) :
    listToPoly (linCombFrac N mons coeffs).2 ≠ 0 ∧
    frac (linCombFrac N mons coeffs) =
      io N (∑ j ∈ Finset.range mons.length,
        (coeffs[j]?.getD 0 : BB N) * monBB N (mons[j]?.getD (0, 0, []))) := by
  unfold linCombFrac
  have hfold : ∀ k : ℕ,
      let r := (List.range k).foldl
        (fun acc j =>
          fracAdd acc (fracMul ([coeffs[j]?.getD 0], [1]) (monFrac N (mons[j]?.getD (0, 0, [])))))
        ([0], [1])
      listToPoly r.2 ≠ 0 ∧
      frac r = io N (∑ j ∈ Finset.range k,
        (coeffs[j]?.getD 0 : BB N) * monBB N (mons[j]?.getD (0, 0, []))) := by
    intro k
    induction k with
    | zero =>
      simp [listToPoly_one_ne, frac, val]
    | succ k ih =>
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, map_add]
      obtain ⟨hd1, hf1⟩ := ih
      obtain ⟨hmd, hmf⟩ := monFrac_spec N (mons[k]?.getD (0, 0, []))
      have hd2 : listToPoly (fracMul ([coeffs[k]?.getD 0], [1]) (monFrac N (mons[k]?.getD (0, 0, [])))).2 ≠ 0 :=
        fracMul_den_ne listToPoly_one_ne hmd
      refine ⟨fracAdd_den_ne hd1 hd2, ?_⟩
      rw [frac_fracAdd _ _ hd1 hd2, hf1, frac_fracMul, frac_const_int, hmf, map_mul, map_intCast]
  exact hfold mons.length

/-! ## Jet identities modulo `Jq^3` -/

lemma rho3_ginv (N : ℕ) :
    rhoN N 3 (ginv N) = mkN N 3 (C (1 / 2) - C (1 / 4) * Jq N + C (1 / 8) * Jq N ^ 2) := by
  have hmul : rhoN N 3 (gU N) * rhoN N 3 (ginv N) = 1 := by
    unfold ginv; rw [← map_mul, Units.mul_inv, map_one]
  have hinv : mkN N 3 (C 2 + Jq N) * mkN N 3 (C (1 / 2) - C (1 / 4) * Jq N + C (1 / 8) * Jq N ^ 2) = 1 := by
    rw [← map_mul, ← map_one (mkN N 3), mkN_eq_iff]
    refine ⟨C (1 / 8), ?_⟩
    have h1 : (C 2 : ℚ[X]) * C (1 / 2) = 1 := by rw [← C_mul]; norm_num
    have h2 : (C 2 : ℚ[X]) * C (1 / 4) = C (1 / 2) := by rw [← C_mul]; norm_num
    have h3 : (C 2 : ℚ[X]) * C (1 / 8) = C (1 / 4) := by rw [← C_mul]; norm_num
    linear_combination h1 - Jq N * h2 + Jq N ^ 2 * h3
  rw [rhoN_gU] at hmul
  rw [mul_comm (mkN N 3 (C 2 + Jq N))] at hinv
  calc rhoN N 3 (ginv N)
      = 1 * rhoN N 3 (ginv N) := (one_mul _).symm
    _ = (mkN N 3 (C (1 / 2) - C (1 / 4) * Jq N + C (1 / 8) * Jq N ^ 2) * mkN N 3 (C 2 + Jq N)) *
          rhoN N 3 (ginv N) := by rw [hinv]
    _ = mkN N 3 (C (1 / 2) - C (1 / 4) * Jq N + C (1 / 8) * Jq N ^ 2) *
          (mkN N 3 (C 2 + Jq N) * rhoN N 3 (ginv N)) := mul_assoc _ _ _
    _ = mkN N 3 (C (1 / 2) - C (1 / 4) * Jq N + C (1 / 8) * Jq N ^ 2) := by rw [hmul, mul_one]

lemma rho3_fUinv (N : ℕ) (i : Fin N) :
    rhoN N 3 (fUinv N i) =
      mkN N 3 (1 - C 2 * X ^ (3 ^ i.val) * Jq N + C 4 * X ^ (2 * 3 ^ i.val) * Jq N ^ 2) := by
  have hmul : rhoN N 3 (fU N i) * rhoN N 3 (fUinv N i) = 1 := by
    unfold fUinv; rw [← map_mul, Units.mul_inv, map_one]
  have hinv : mkN N 3 (1 + C 2 * X ^ (3 ^ i.val) * Jq N) *
      mkN N 3 (1 - C 2 * X ^ (3 ^ i.val) * Jq N + C 4 * X ^ (2 * 3 ^ i.val) * Jq N ^ 2) = 1 := by
    rw [← map_mul, ← map_one (mkN N 3), mkN_eq_iff]
    refine ⟨C 8 * X ^ (3 * 3 ^ i.val), ?_⟩
    have h4 : (C 2 : ℚ[X]) * C 2 = C 4 := by rw [← C_mul]; norm_num
    have h8 : (C 2 : ℚ[X]) * C 4 = C 8 := by rw [← C_mul]; norm_num
    have hp2 : (X : ℚ[X]) ^ (2 * 3 ^ i.val) = X ^ (3 ^ i.val) * X ^ (3 ^ i.val) := by
      rw [← pow_add, two_mul]
    have hp3 : (X : ℚ[X]) ^ (3 * 3 ^ i.val) = X ^ (3 ^ i.val) * X ^ (2 * 3 ^ i.val) := by
      rw [← pow_add]; congr 1; omega
    rw [hp3, hp2]
    linear_combination -X ^ (3 ^ i.val) * X ^ (3 ^ i.val) * Jq N ^ 2 * h4 +
      X ^ (3 ^ i.val) * X ^ (3 ^ i.val) * X ^ (3 ^ i.val) * Jq N ^ 3 * h8
  rw [rhoN_fU] at hmul
  rw [mul_comm (mkN N 3 (1 + C 2 * X ^ (3 ^ i.val) * Jq N))] at hinv
  calc rhoN N 3 (fUinv N i)
      = 1 * rhoN N 3 (fUinv N i) := (one_mul _).symm
    _ = (mkN N 3 (1 - C 2 * X ^ (3 ^ i.val) * Jq N + C 4 * X ^ (2 * 3 ^ i.val) * Jq N ^ 2) *
          mkN N 3 (1 + C 2 * X ^ (3 ^ i.val) * Jq N)) * rhoN N 3 (fUinv N i) := by
        rw [hinv]
    _ = mkN N 3 (1 - C 2 * X ^ (3 ^ i.val) * Jq N + C 4 * X ^ (2 * 3 ^ i.val) * Jq N ^ 2) *
          (mkN N 3 (1 + C 2 * X ^ (3 ^ i.val) * Jq N) * rhoN N 3 (fUinv N i)) := mul_assoc _ _ _
    _ = mkN N 3 (1 - C 2 * X ^ (3 ^ i.val) * Jq N + C 4 * X ^ (2 * 3 ^ i.val) * Jq N ^ 2) := by
        rw [hmul, mul_one]

lemma two_z0b_sub_one (N : ℕ) : 2 * z0b N - 1 = -(Jb N * ginv N) ^ 3 := by
  have hg : (2 + Jb N) * ginv N = 1 := by
    have h1 : (gU N : BB N) = 2 + Jb N := by
      rw [gU_val, GG_eq, map_add, Jb, show (C 2 : ℤ[X]) = 2 from rfl, map_ofNat]
    rw [← h1]; exact Units.mul_inv (gU N)
  unfold z0b
  linear_combination (1 + Jb N * ginv N + (Jb N * ginv N) ^ 2) * hg

lemma rho3_Jb (N : ℕ) : rhoN N 3 (Jb N) = mkN N 3 (Jq N) := by
  unfold Jb; rw [rhoN_alg, rho0_JJ]

lemma rho3_two_z0b_sub_one (N : ℕ) : rhoN N 3 (2 * z0b N - 1) = 0 := by
  rw [two_z0b_sub_one, map_neg, map_pow, map_mul, rho3_Jb, mul_pow, mkN_J_pow, zero_mul, neg_zero]

lemma rho3_z0b (N : ℕ) : rhoN N 3 (z0b N) = mkN N 3 (C (1 / 2)) := by
  have h := rho3_two_z0b_sub_one N
  simp only [map_sub, map_mul, map_ofNat, map_one, sub_eq_zero] at h
  have h2 : mkN N 3 (C (1 / 2)) * 2 = 1 := by
    rw [← map_ofNat (mkN N 3), ← map_mul, ← map_one (mkN N 3)]; congr 1
    rw [show (2 : ℚ[X]) = C 2 from rfl, ← C_mul]; norm_num
  calc rhoN N 3 (z0b N)
      = mkN N 3 (C (1 / 2)) * (2 * rhoN N 3 (z0b N)) := by
        rw [← mul_assoc, h2, one_mul]
    _ = mkN N 3 (C (1 / 2)) := by rw [h, mul_one]

lemma rho3_Y0b (N : ℕ) : rhoN N 3 (Y0b N) = mkN N 3 (C (-14 / 17)) := by
  simpa [Y0b] using rho3_Yn N 0

lemma rho3_17Y0_add_14 (N : ℕ) : rhoN N 3 (17 * Y0b N + 14) = 0 := by
  simp only [map_add, map_mul, map_ofNat, rho3_Y0b]
  rw [show (17 : EN N 3) = mkN N 3 (C 17) from by rw [C_ofNat, map_ofNat],
    show (14 : EN N 3) = mkN N 3 (C 14) from by rw [C_ofNat, map_ofNat],
    ← map_mul, ← map_add, ← C_mul, ← C_add]
  norm_num

lemma rho3_lamb (N : ℕ) : rhoN N 3 (lamb N) = mkN N 3 (C (1 / 17)) := by
  unfold lamb
  simp only [map_add, map_mul, map_ofNat, rho3_Y0b]
  rw [show (6 : EN N 3) = mkN N 3 (C 6) from by rw [C_ofNat, map_ofNat],
    show (5 : EN N 3) = mkN N 3 (C 5) from by rw [C_ofNat, map_ofNat],
    ← map_mul, ← map_add, ← C_mul, ← C_add]
  congr 1; congr 1; norm_num

lemma rho3_aXb (N : ℕ) : rhoN N 3 (aXb N) = 0 := by
  unfold aXb Xb
  simp only [map_pow, map_add, map_mul, map_ofNat, rhoN_X, rho3_lamb]
  rw [show (10 : EN N 3) = mkN N 3 (C 10) from by rw [C_ofNat, map_ofNat]]
  simp only [← map_pow, ← map_mul, ← map_add]
  have h1 : (C (1 / 17 : ℚ) * X) ^ dd N + C (10 * (1 / 17 : ℚ) ^ dd N) =
      C ((1 / 17 : ℚ) ^ dd N) * Jq N := by
    rw [mul_pow, C_mul, ← C_pow, Jq]; ring
  rw [h1, mul_pow, map_mul, map_pow (mkN N 3) (Jq N), mkN_J_pow, mul_zero]

lemma rho3_aGb (N : ℕ) : rhoN N 3 (aGb N) = 0 := by
  unfold aGb
  have hsub : ginv N - z0b N = -(Jb N * (ginv N) ^ 2 + (Jb N) ^ 2 * (ginv N) ^ 3) := by
    unfold z0b; ring
  rw [hsub, show -(Jb N * (ginv N) ^ 2 + (Jb N) ^ 2 * (ginv N) ^ 3) =
    Jb N * (-(ginv N ^ 2 + Jb N * ginv N ^ 3)) by ring, mul_pow, map_mul, map_pow, rho3_Jb,
    mkN_J_pow, zero_mul]

lemma rho3_aFb (N : ℕ) (i : Fin N) : rhoN N 3 (aFb N i) = 0 := by
  unfold aFb
  have hsub : fUinv N i - 1 = -(algebraMap ℤ[X] (BB N) (C 2 * TT ^ (3 ^ i.val)) * Jb N * fUinv N i) := by
    have hmul : (fU N i : BB N) * fUinv N i = 1 := Units.mul_inv (fU N i)
    have hf : (fU N i : BB N) = 1 + algebraMap ℤ[X] (BB N) (C 2 * TT ^ (3 ^ i.val)) * Jb N := by
      rw [fU_val, FF, map_add, map_one, map_mul, Jb]
    rw [hf] at hmul
    linear_combination hmul
  rw [hsub, show -(algebraMap ℤ[X] (BB N) (C 2 * TT ^ (3 ^ i.val)) * Jb N * fUinv N i) =
    Jb N * (-(algebraMap ℤ[X] (BB N) (C 2 * TT ^ (3 ^ i.val)) * fUinv N i)) by ring,
    mul_pow, map_mul, map_pow, rho3_Jb, mkN_J_pow, zero_mul]

/-! ## `monJetScaled` specification -/

lemma listToPoly_JqPolyCode (d : ℕ) :
    (listToPoly (JqPolyCode d)).map (Int.castRingHom ℚ) = C 10 + X ^ d := by
  unfold JqPolyCode
  rw [listToPoly_polyAdd, listToPoly_polyPow, listToPoly_X, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X]
  simp [listToPoly, C_ofNat]

lemma listToPoly_gJetPoly (N : ℕ) :
    (listToPoly (gJetPoly (dd N))).map (Int.castRingHom ℚ) =
      C 4 - C 2 * Jq N + Jq N ^ 2 := by
  unfold gJetPoly
  rw [listToPoly_polyAdd, listToPoly_polySub, listToPoly_polyScale, listToPoly_polyMul,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
    listToPoly_JqPolyCode, show C 10 + (X : ℚ[X]) ^ dd N = Jq N from rfl]
  simp [listToPoly, sq, C_ofNat]

lemma listToPoly_fJetPoly (N i : ℕ) :
    (listToPoly (fJetPoly (dd N) i)).map (Int.castRingHom ℚ) =
      1 - C 2 * X ^ (3 ^ i) * Jq N + C 4 * X ^ (2 * 3 ^ i) * Jq N ^ 2 := by
  unfold fJetPoly
  rw [listToPoly_polyAdd, listToPoly_polySub, listToPoly_polyMul, listToPoly_polyMul,
    listToPoly_polyScale, listToPoly_polyScale, listToPoly_polyMul, listToPoly_polyMul,
    listToPoly_polyPow, listToPoly_X, natPow_eq]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, listToPoly_JqPolyCode, show C 10 + (X : ℚ[X]) ^ dd N = Jq N from rfl,
    Polynomial.map_C, Polynomial.map_ofNat, eq_intCast, Int.cast_ofNat]
  have h1 : (listToPoly ([1] : List ℤ)).map (Int.castRingHom ℚ) = 1 := by simp [listToPoly]
  rw [h1, show (X : ℚ[X]) ^ (2 * 3 ^ i) = X ^ (3 ^ i) * X ^ (3 ^ i) from by rw [← pow_add, two_mul],
    sq, C_ofNat, C_ofNat]

lemma monIndex_bounds {N : ℕ} {idx : ℕ × (ℕ × List ℕ)} (h : idx ∈ monIndex N) :
    idx.1 < 3 * dd N ∧ idx.2.1 < 3 ∧ idx.2.2.length = N ∧ ∀ i : Fin N, idx.2.2[i.val]?.getD 0 < 3 := by
  unfold monIndex at h
  rw [List.mem_flatMap] at h
  obtain ⟨a, ha, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨b, hb, h⟩ := h
  rw [List.mem_map] at h
  obtain ⟨cs, hcs, rfl⟩ := h
  rw [List.mem_range, ddCode_eq] at ha
  rw [List.mem_range] at hb
  obtain ⟨hlen, hbd⟩ := (mem_allTuples_iff 3 N cs).mp hcs
  refine ⟨ha, hb, hlen, fun i => ?_⟩
  have hilt : i.val < cs.length := by omega
  rw [List.getElem?_eq_getElem hilt, Option.getD_some]
  exact hbd _ (List.getElem_mem hilt)

lemma monJetScaled_spec (N : ℕ) (idx : ℕ × (ℕ × List ℕ)) (hidx : idx ∈ monIndex N) :
    mkN N 3 ((listToPoly (monJetScaled N idx)).map (Int.castRingHom ℚ)) =
      mkN N 3 (C ((17 : ℚ) ^ (3 * dd N) * 64)) * rhoN N 3 (monBB N idx) := by
  obtain ⟨ha, hb, _, _⟩ := monIndex_bounds hidx
  unfold monJetScaled monBB
  rw [ddCode_eq, listToPoly_polyMul, listToPoly_polyMul, listToPoly_polyScale, listToPoly_polyScale,
    listToPoly_polyPow, listToPoly_polyPow, listToPoly_X, natPow_eq, natPow_eq]
  have hpF : (listToPoly ((List.range N).foldl
      (fun acc i => polyMul acc (polyPow (fJetPoly (dd N) i) (idx.2.2[i]?.getD 0))) [1])).map
        (Int.castRingHom ℚ) =
      ∏ i : Fin N, (1 - C 2 * X ^ (3 ^ i.val) * Jq N + C 4 * X ^ (2 * 3 ^ i.val) * Jq N ^ 2) ^
        (idx.2.2[i.val]?.getD 0) := by
    have hfold : ∀ k (hk : k ≤ N),
        (listToPoly ((List.range k).foldl
          (fun acc i => polyMul acc (polyPow (fJetPoly (dd N) i) (idx.2.2[i]?.getD 0))) [1])).map
            (Int.castRingHom ℚ) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k),
          (1 - C 2 * X ^ (3 ^ i.val) * Jq N + C 4 * X ^ (2 * 3 ^ i.val) * Jq N ^ 2) ^
            (idx.2.2[i.val]?.getD 0) := by
      intro k
      induction k with
      | zero => intro _; simp [listToPoly]
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          listToPoly_polyMul, Polynomial.map_mul, ih (Nat.le_of_succ_le hk), listToPoly_polyPow,
          Polynomial.map_pow, listToPoly_fJetPoly]
        let ik : Fin N := ⟨k, hk⟩
        have hfilt : Finset.univ.filter (fun i : Fin N => i.val < k + 1) =
            insert ik (Finset.univ.filter (fun i : Fin N => i.val < k)) := by
          ext i; simp [ik, Fin.ext_iff]; omega
        have hnotmem : ik ∉ Finset.univ.filter (fun i : Fin N => i.val < k) := by simp [ik]
        rw [hfilt, Finset.prod_insert hnotmem, mul_comm]
    have h := hfold N le_rfl
    have hall : Finset.univ.filter (fun i : Fin N => i.val < N) = Finset.univ := by
      ext i; simp [i.isLt]
    rwa [hall] at h
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    listToPoly_gJetPoly, hpF, map_mul, map_pow, map_prod, Xb, rhoN_X, rho3_ginv, rho3_fUinv]
  have hXeq : mkN N 3 (C ((Int.castRingHom ℚ) (Int.ofNat (17 ^ (3 * dd N - idx.1))))) * mkN N 3 X ^ idx.1 =
      mkN N 3 (C (17 : ℚ)) ^ (3 * dd N) * (mkN N 3 (C (1 / 17)) * mkN N 3 X) ^ idx.1 := by
    simp only [← map_pow, ← map_mul, mul_pow]
    rw [← mul_assoc, ← C_mul]
    congr 1; congr 1; congr 1
    simp only [eq_intCast, Int.ofNat_eq_natCast]
    push_cast
    have hle : idx.1 ≤ 3 * dd N := le_of_lt ha
    rw [one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ (by norm_num)), ← pow_add,
      Nat.sub_add_cancel hle]
  have hGeq : mkN N 3 (C ((Int.castRingHom ℚ) (Int.ofNat (8 ^ (2 - idx.2.1))))) *
      mkN N 3 (C 4 - C 2 * Jq N + Jq N ^ 2) ^ idx.2.1 =
      mkN N 3 (C 64) * mkN N 3 (C (1 / 2) - C (1 / 4) * Jq N + C (1 / 8) * Jq N ^ 2) ^ idx.2.1 := by
    simp only [← map_pow, ← map_mul]
    congr 1
    have h8 : C 4 - C 2 * Jq N + Jq N ^ 2 =
        C 8 * (C (1 / 2) - C (1 / 4) * Jq N + C (1 / 8) * Jq N ^ 2) := by
      have h1 : (C 8 : ℚ[X]) * C (1 / 2) = C 4 := by rw [← C_mul]; norm_num
      have h2 : (C 8 : ℚ[X]) * C (1 / 4) = C 2 := by rw [← C_mul]; norm_num
      have h3 : (C 8 : ℚ[X]) * C (1 / 8) = 1 := by rw [← C_mul]; norm_num
      linear_combination -h1 + Jq N * h2 - Jq N ^ 2 * h3
    rw [h8, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    congr 1; congr 1
    simp only [eq_intCast, Int.ofNat_eq_natCast]
    push_cast
    have hle : idx.2.1 ≤ 2 := by omega
    rw [← pow_add, Nat.sub_add_cancel hle]; norm_num
  rw [hXeq, hGeq]
  ring

/-! ## Finite module spanning over `A1_sub N` and ideal reduction -/

def A1_sub (N : ℕ) : Subalgebra ℤ (BB N) :=
  Algebra.adjoin ℤ ({Y0b N, z0b N, aXb N, aGb N} ∪ Set.range (aFb N))

lemma Y0b_mem_A1 (N : ℕ) : Y0b N ∈ A1_sub N :=
  Algebra.subset_adjoin (Or.inl (by simp))

lemma nat_mem_A1 (N : ℕ) (k : ℕ) : (k : BB N) ∈ A1_sub N := by
  simpa using (A1_sub N).algebraMap_mem (k : ℤ)

lemma int_mem_A1 (N : ℕ) (k : ℤ) : (k : BB N) ∈ A1_sub N := by
  simpa using (A1_sub N).algebraMap_mem k

lemma lamb_mem_A1 (N : ℕ) : lamb N ∈ A1_sub N :=
  (6 * (⟨Y0b N, Y0b_mem_A1 N⟩ : A1_sub N) + 5 : A1_sub N).property

lemma z0b_mem_A1 (N : ℕ) : z0b N ∈ A1_sub N :=
  Algebra.subset_adjoin (Or.inl (by simp))

lemma aXb_mem_A1 (N : ℕ) : aXb N ∈ A1_sub N :=
  Algebra.subset_adjoin (Or.inl (by simp))

lemma aGb_mem_A1 (N : ℕ) : aGb N ∈ A1_sub N :=
  Algebra.subset_adjoin (Or.inl (by simp))

lemma aFb_mem_A1 (N : ℕ) (i : Fin N) : aFb N i ∈ A1_sub N :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

def M_span (N : ℕ) : Submodule (A1_sub N) (BB N) :=
  Submodule.span (A1_sub N) ((fun idx => monBB N idx) '' {idx | idx ∈ monIndex N})

lemma monIndex_mk_mem (N a b : ℕ) (cs : List ℕ)
    (ha : a < 3 * dd N) (hb : b < 3) (hlen : cs.length = N) (hbd : ∀ i < N, cs[i]?.getD 0 < 3) :
    (a, b, cs) ∈ monIndex N := by
  unfold monIndex
  rw [List.mem_flatMap]
  refine ⟨a, List.mem_range.mpr (by rw [ddCode_eq]; exact ha), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨b, List.mem_range.mpr hb, ?_⟩
  rw [List.mem_map]
  refine ⟨cs, (mem_allTuples_iff 3 N cs).mpr ⟨hlen, fun r hr => ?_⟩, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have h := hbd i (by omega)
  rwa [List.getElem?_eq_getElem hi, Option.getD_some] at h

lemma monBB_mem_M_span (N a b : ℕ) (cs : Fin N → ℕ)
    (ha : a < 3 * dd N) (hb : b < 3) (hc : ∀ i, cs i < 3) :
    (Xb N) ^ a * (ginv N) ^ b * ∏ i : Fin N, (fUinv N i) ^ (cs i) ∈ M_span N := by
  let csL : List ℕ := List.ofFn cs
  have hmem : (a, b, csL) ∈ monIndex N := by
    refine monIndex_mk_mem N a b csL ha hb (by simp [csL]) fun i hi => ?_
    simp [csL, hi, hc ⟨i, hi⟩]
  have heq : monBB N (a, b, csL) = (Xb N) ^ a * (ginv N) ^ b * ∏ i : Fin N, (fUinv N i) ^ (cs i) := by
    unfold monBB
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [csL, i.isLt]
  rw [← heq]
  exact Submodule.subset_span ⟨(a, b, csL), hmem, rfl⟩

lemma M_span_mul_Xb (N : ℕ) {x : BB N} (hx : x ∈ M_span N) : Xb N * x ∈ M_span N := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨idx, hidx, rfl⟩ := hy
    obtain ⟨ha, hb, _, hc⟩ := monIndex_bounds hidx
    set cs : Fin N → ℕ := fun i => idx.2.2[i.val]?.getD 0
    have hmon : monBB N idx = (Xb N) ^ idx.1 * (ginv N) ^ idx.2.1 * ∏ i : Fin N, (fUinv N i) ^ (cs i) := rfl
    dsimp only
    rw [hmon, show Xb N * ((Xb N) ^ idx.1 * (ginv N) ^ idx.2.1 * ∏ i : Fin N, (fUinv N i) ^ (cs i)) =
      (Xb N) ^ (idx.1 + 1) * (ginv N) ^ idx.2.1 * ∏ i : Fin N, (fUinv N i) ^ (cs i) by rw [pow_succ]; ring]
    by_cases hlt : idx.1 + 1 < 3 * dd N
    · exact monBB_mem_M_span N (idx.1 + 1) idx.2.1 cs hlt hb hc
    · have heq : idx.1 + 1 = 3 * dd N := by omega
      rw [heq]
      have hrel : (Xb N) ^ (3 * dd N) =
          aXb N - 30 * (lamb N) ^ dd N * (Xb N) ^ (2 * dd N) -
          300 * (lamb N) ^ (2 * dd N) * (Xb N) ^ dd N - 1000 * (lamb N) ^ (3 * dd N) := by
        unfold aXb
        have h2 : (Xb N) ^ (2 * dd N) = ((Xb N) ^ dd N) ^ 2 := by rw [← pow_mul, mul_comm]
        have h3 : (Xb N) ^ (3 * dd N) = ((Xb N) ^ dd N) ^ 3 := by rw [← pow_mul, mul_comm]
        have hl2 : (lamb N) ^ (2 * dd N) = ((lamb N) ^ dd N) ^ 2 := by rw [← pow_mul, mul_comm]
        have hl3 : (lamb N) ^ (3 * dd N) = ((lamb N) ^ dd N) ^ 3 := by rw [← pow_mul, mul_comm]
        rw [h2, h3, hl2, hl3]; ring
      rw [hrel]
      set R := (ginv N) ^ idx.2.1 * ∏ i : Fin N, (fUinv N i) ^ (cs i)
      have h0 : R ∈ M_span N := by
        simpa [R] using monBB_mem_M_span N 0 idx.2.1 cs (by have := dd_pos N; omega) hb hc
      have h1 : (Xb N) ^ dd N * R ∈ M_span N := by
        simpa [R, mul_assoc] using monBB_mem_M_span N (dd N) idx.2.1 cs (by have := dd_pos N; omega) hb hc
      have h2 : (Xb N) ^ (2 * dd N) * R ∈ M_span N := by
        simpa [R, mul_assoc] using monBB_mem_M_span N (2 * dd N) idx.2.1 cs (by have := dd_pos N; omega) hb hc
      have hsub_smul : ∀ (c : BB N) (hcA : c ∈ A1_sub N) (w : BB N), w ∈ M_span N → c * w ∈ M_span N :=
        fun c hcA w hw => (M_span N).smul_mem ⟨c, hcA⟩ hw
      have hlA := lamb_mem_A1 N
      have hsplit : (aXb N - 30 * (lamb N) ^ dd N * (Xb N) ^ (2 * dd N) -
          300 * (lamb N) ^ (2 * dd N) * (Xb N) ^ dd N - 1000 * (lamb N) ^ (3 * dd N)) * R =
          aXb N * R + (-(30 * (lamb N) ^ dd N)) * ((Xb N) ^ (2 * dd N) * R) +
          (-(300 * (lamb N) ^ (2 * dd N))) * ((Xb N) ^ dd N * R) +
          (-(1000 * (lamb N) ^ (3 * dd N))) * R := by ring
      rw [mul_assoc, hsplit]
      refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
      · exact hsub_smul _ (aXb_mem_A1 N) _ h0
      · exact hsub_smul _ (neg_mem (mul_mem (nat_mem_A1 N 30) (pow_mem hlA _))) _ h2
      · exact hsub_smul _ (neg_mem (mul_mem (nat_mem_A1 N 300) (pow_mem hlA _))) _ h1
      · exact hsub_smul _ (neg_mem (mul_mem (nat_mem_A1 N 1000) (pow_mem hlA _))) _ h0
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul c y _ hy =>
    change Xb N * ((c : BB N) * y) ∈ M_span N
    rw [mul_left_comm]
    exact (M_span N).smul_mem c hy

lemma M_span_mul_ginv (N : ℕ) {x : BB N} (hx : x ∈ M_span N) : ginv N * x ∈ M_span N := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨idx, hidx, rfl⟩ := hy
    obtain ⟨ha, hb, _, hc⟩ := monIndex_bounds hidx
    set cs : Fin N → ℕ := fun i => idx.2.2[i.val]?.getD 0
    have hmon : ginv N * monBB N idx =
        (Xb N) ^ idx.1 * (ginv N) ^ (idx.2.1 + 1) * ∏ i : Fin N, (fUinv N i) ^ (cs i) := by
      unfold monBB; rw [pow_succ]; ring
    dsimp only
    rw [hmon]
    by_cases hlt : idx.2.1 + 1 < 3
    · exact monBB_mem_M_span N idx.1 (idx.2.1 + 1) cs ha hlt hc
    · have heq : idx.2.1 + 1 = 3 := by omega
      rw [heq]
      have hrel : (ginv N) ^ 3 = aGb N + 3 * z0b N * (ginv N) ^ 2 - 3 * (z0b N) ^ 2 * ginv N + (z0b N) ^ 3 := by
        unfold aGb; ring
      rw [hrel]
      set P := (Xb N) ^ idx.1
      set Q := ∏ i : Fin N, (fUinv N i) ^ (cs i)
      have h0 : P * Q ∈ M_span N := by simpa [P, Q] using monBB_mem_M_span N idx.1 0 cs ha (by decide) hc
      have h1 : P * ginv N * Q ∈ M_span N := by simpa [P, Q] using monBB_mem_M_span N idx.1 1 cs ha (by decide) hc
      have h2 : P * (ginv N) ^ 2 * Q ∈ M_span N := by simpa [P, Q] using monBB_mem_M_span N idx.1 2 cs ha (by decide) hc
      have hsub_smul : ∀ (c : BB N) (hcA : c ∈ A1_sub N) (w : BB N), w ∈ M_span N → c * w ∈ M_span N :=
        fun c hcA w hw => (M_span N).smul_mem ⟨c, hcA⟩ hw
      have hzA := z0b_mem_A1 N
      have hsplit : P * (aGb N + 3 * z0b N * (ginv N) ^ 2 - 3 * (z0b N) ^ 2 * ginv N + (z0b N) ^ 3) * Q =
          aGb N * (P * Q) + (3 * z0b N) * (P * (ginv N) ^ 2 * Q) +
          (-(3 * (z0b N) ^ 2)) * (P * ginv N * Q) + (z0b N) ^ 3 * (P * Q) := by ring
      rw [hsplit]
      refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
      · exact hsub_smul _ (aGb_mem_A1 N) _ h0
      · exact hsub_smul _ (mul_mem (nat_mem_A1 N 3) hzA) _ h2
      · exact hsub_smul _ (neg_mem (mul_mem (nat_mem_A1 N 3) (pow_mem hzA 2))) _ h1
      · exact hsub_smul _ (pow_mem hzA 3) _ h0
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul c y _ hy =>
    change ginv N * ((c : BB N) * y) ∈ M_span N
    rw [mul_left_comm]
    exact (M_span N).smul_mem c hy

lemma M_span_mul_fUinv (N : ℕ) (i0 : Fin N) {x : BB N} (hx : x ∈ M_span N) :
    fUinv N i0 * x ∈ M_span N := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨idx, hidx, rfl⟩ := hy
    obtain ⟨ha, hb, _, hc⟩ := monIndex_bounds hidx
    set cs : Fin N → ℕ := fun i => idx.2.2[i.val]?.getD 0
    have hsplit_prod : ∏ i : Fin N, (fUinv N i) ^ (cs i) =
        (fUinv N i0) ^ (cs i0) * ∏ i ∈ Finset.univ.erase i0, (fUinv N i) ^ (cs i) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)).symm
    have hmon_set : ∀ e : ℕ, e < 3 →
        (Xb N) ^ idx.1 * (ginv N) ^ idx.2.1 *
          ((fUinv N i0) ^ e * ∏ i ∈ Finset.univ.erase i0, (fUinv N i) ^ (cs i)) ∈ M_span N := by
      intro e he
      let cs' : Fin N → ℕ := Function.update cs i0 e
      have hc' : ∀ i, cs' i < 3 := fun i => by
        by_cases h : i = i0
        · subst h; simp [cs', he]
        · simp only [cs', Function.update_of_ne h]; exact hc i
      have hprod' : ∏ i : Fin N, (fUinv N i) ^ (cs' i) =
          (fUinv N i0) ^ e * ∏ i ∈ Finset.univ.erase i0, (fUinv N i) ^ (cs i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
        congr 1
        · simp [cs']
        · refine Finset.prod_congr rfl fun j hj => ?_
          simp [cs', (Finset.mem_erase.mp hj).1]
      rw [← hprod']
      exact monBB_mem_M_span N idx.1 idx.2.1 cs' ha hb hc'
    have hstep : fUinv N i0 * monBB N idx =
        (Xb N) ^ idx.1 * (ginv N) ^ idx.2.1 *
          ((fUinv N i0) ^ (cs i0 + 1) * ∏ i ∈ Finset.univ.erase i0, (fUinv N i) ^ (cs i)) := by
      unfold monBB; rw [hsplit_prod, pow_succ]; ring
    rw [hstep]
    by_cases hlt : cs i0 + 1 < 3
    · exact hmon_set (cs i0 + 1) hlt
    · have heq : cs i0 + 1 = 3 := by have hci : cs i0 < 3 := hc i0; omega
      rw [heq]
      have hrel : (fUinv N i0) ^ 3 = aFb N i0 + 3 * (fUinv N i0) ^ 2 - 3 * fUinv N i0 + 1 := by
        unfold aFb; ring
      rw [hrel]
      set P := (Xb N) ^ idx.1 * (ginv N) ^ idx.2.1
      set Q := ∏ i ∈ Finset.univ.erase i0, (fUinv N i) ^ (cs i)
      have h0 : P * ((fUinv N i0) ^ 0 * Q) ∈ M_span N := hmon_set 0 (by decide)
      have h1 : P * ((fUinv N i0) ^ 1 * Q) ∈ M_span N := hmon_set 1 (by decide)
      have h2 : P * ((fUinv N i0) ^ 2 * Q) ∈ M_span N := hmon_set 2 (by decide)
      have hsub_smul : ∀ (c : BB N) (hcA : c ∈ A1_sub N) (w : BB N), w ∈ M_span N → c * w ∈ M_span N :=
        fun c hcA w hw => (M_span N).smul_mem ⟨c, hcA⟩ hw
      have hsp : P * ((aFb N i0 + 3 * (fUinv N i0) ^ 2 - 3 * fUinv N i0 + 1) * Q) =
          aFb N i0 * (P * ((fUinv N i0) ^ 0 * Q)) + (3 : BB N) * (P * ((fUinv N i0) ^ 2 * Q)) +
          (-3 : BB N) * (P * ((fUinv N i0) ^ 1 * Q)) + P * ((fUinv N i0) ^ 0 * Q) := by ring
      rw [hsp]
      refine add_mem (add_mem (add_mem ?_ ?_) ?_) h0
      · exact hsub_smul _ (aFb_mem_A1 N i0) _ h0
      · exact hsub_smul _ (nat_mem_A1 N 3) _ h2
      · exact hsub_smul _ (int_mem_A1 N (-3)) _ h1
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul c y _ hy =>
    change fUinv N i0 * ((c : BB N) * y) ∈ M_span N
    rw [mul_left_comm]
    exact (M_span N).smul_mem c hy

lemma M_span_eq_top (N : ℕ) : M_span N = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h1 : (1 : BB N) ∈ M_span N := by
    simpa using monBB_mem_M_span N 0 0 (fun _ => 0) (by have := dd_pos N; omega) (by decide) (fun _ => by decide)
  have hpoly : ∀ p : ℤ[X], algebraMap ℤ[X] (BB N) p ∈ M_span N := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : algebraMap ℤ[X] (BB N) (C c) = (c : BB N) := by simp
      rw [hC]
      have hpow : ∀ k : ℕ, (Xb N) ^ k ∈ M_span N := by
        intro k; induction k with
        | zero => simpa using h1
        | succ k ih => rw [pow_succ']; exact M_span_mul_Xb N ih
      exact (M_span N).smul_mem ⟨(c : BB N), int_mem_A1 N c⟩ (hpow n)
  have hFAinv : ∀ {y : BB N}, y ∈ M_span N → (ginv N * ∏ i : Fin N, fUinv N i) * y ∈ M_span N := by
    intro y hy
    rw [mul_assoc]
    apply M_span_mul_ginv N
    have hprod : ∀ (s : Finset (Fin N)), (∏ i ∈ s, fUinv N i) * y ∈ M_span N := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => simpa using hy
      | insert a s ha ih => rw [Finset.prod_insert ha, mul_assoc]; exact M_span_mul_fUinv N a ih
    exact hprod Finset.univ
  have hFA_mul : algebraMap ℤ[X] (BB N) (FA N) * (ginv N * ∏ i : Fin N, fUinv N i) = 1 := by
    rw [FA_val, Units.val_mul,
      show (((∏ i : Fin N, fU N i : (BB N)ˣ) : BB N)) = ∏ i : Fin N, (fU N i : BB N) from
        map_prod (Units.coeHom (BB N)) _ _]
    calc (gU N : BB N) * (∏ i : Fin N, (fU N i : BB N)) * (ginv N * ∏ i : Fin N, fUinv N i)
        = ((gU N : BB N) * ginv N) * ∏ i : Fin N, ((fU N i : BB N) * fUinv N i) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = 1 * ∏ i : Fin N, (1 : BB N) := by
          rw [ginv, Units.mul_inv]
          congr 1
          refine Finset.prod_congr rfl fun i _ => Units.mul_inv (fU N i)
      _ = 1 := by simp
  obtain ⟨⟨p, ⟨_, k, rfl⟩⟩, hx_eq⟩ := IsLocalization.surj (Submonoid.powers (FA N)) x
  have hxk : x = algebraMap ℤ[X] (BB N) p * (ginv N * ∏ i : Fin N, fUinv N i) ^ k := by
    have h1' : x * algebraMap ℤ[X] (BB N) (FA N ^ k) = algebraMap ℤ[X] (BB N) p := hx_eq
    calc x = x * (algebraMap ℤ[X] (BB N) (FA N) * (ginv N * ∏ i : Fin N, fUinv N i)) ^ k := by
          rw [hFA_mul, one_pow, mul_one]
      _ = (x * algebraMap ℤ[X] (BB N) (FA N ^ k)) * (ginv N * ∏ i : Fin N, fUinv N i) ^ k := by
          rw [mul_pow, map_pow]; ring
      _ = algebraMap ℤ[X] (BB N) p * (ginv N * ∏ i : Fin N, fUinv N i) ^ k := by rw [h1']
  rw [hxk]
  have hpow_FA : ∀ m : ℕ, (ginv N * ∏ i : Fin N, fUinv N i) ^ m * algebraMap ℤ[X] (BB N) p ∈ M_span N := by
    intro m
    induction m with
    | zero => simpa using hpoly p
    | succ m ih => rw [pow_succ', mul_assoc]; exact hFAinv ih
  rw [mul_comm]
  exact hpow_FA k

/-! ## Ideal reduction in `A1_sub N` -/

def h1_A1 (N : ℕ) : A1_sub N :=
  ⟨17 * Y0b N + 14, add_mem (mul_mem (nat_mem_A1 N 17) (Y0b_mem_A1 N)) (nat_mem_A1 N 14)⟩

def h2_A1 (N : ℕ) : A1_sub N :=
  ⟨2 * z0b N - 1, sub_mem (mul_mem (nat_mem_A1 N 2) (z0b_mem_A1 N)) (one_mem _)⟩

def I_A1_set (N : ℕ) : Set (A1_sub N) :=
  {h1_A1 N, h2_A1 N, ⟨aXb N, aXb_mem_A1 N⟩, ⟨aGb N, aGb_mem_A1 N⟩} ∪
    Set.range (fun i : Fin N => ⟨aFb N i, aFb_mem_A1 N i⟩)

def I_A1 (N : ℕ) : Ideal (A1_sub N) := Ideal.span (I_A1_set N)

def u0_A1 (N : ℕ) : A1_sub N := ⟨lamb N * z0b N, mul_mem (lamb_mem_A1 N) (z0b_mem_A1 N)⟩

lemma one_sub_34_u0_mem (N : ℕ) : (1 : A1_sub N) - 34 * u0_A1 N ∈ I_A1 N := by
  have h1 : h1_A1 N ∈ I_A1 N := Ideal.subset_span (Or.inl (by simp))
  have h2 : h2_A1 N ∈ I_A1 N := Ideal.subset_span (Or.inl (by simp))
  have heq : (1 : A1_sub N) - 34 * u0_A1 N =
      (-6 : A1_sub N) * h1_A1 N +
      (-(17 : A1_sub N) * ⟨lamb N, lamb_mem_A1 N⟩) * h2_A1 N := by
    ext; simp [u0_A1, h1_A1, h2_A1, lamb, show ((34 : A1_sub N) : BB N) = 34 from rfl,
      show ((17 : A1_sub N) : BB N) = 17 from rfl, show ((6 : A1_sub N) : BB N) = 6 from rfl]; ring
  rw [heq]
  exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

lemma u0_pow_lift (N : ℕ) (k r : ℕ) :
    (u0_A1 N) ^ k - (34 : A1_sub N) ^ r * (u0_A1 N) ^ (k + r) ∈ I_A1 N := by
  have hdvd : (1 : A1_sub N) - 34 * u0_A1 N ∣ 1 - (34 * u0_A1 N) ^ r := by
    simpa [one_pow] using sub_dvd_pow_sub_pow (1 : A1_sub N) (34 * u0_A1 N) r
  obtain ⟨q, hq⟩ := hdvd
  have heq : (u0_A1 N) ^ k - (34 : A1_sub N) ^ r * (u0_A1 N) ^ (k + r) =
      (u0_A1 N) ^ k * q * (1 - 34 * u0_A1 N) := by
    rw [pow_add, mul_left_comm, ← mul_pow]
    linear_combination (u0_A1 N) ^ k * hq
  rw [heq]
  exact Ideal.mul_mem_left _ _ (one_sub_34_u0_mem N)

lemma A1_mod_ideal (N : ℕ) (c : A1_sub N) :
    ∃ (k : ℕ) (m : ℤ), c - (m : A1_sub N) * (u0_A1 N) ^ k ∈ I_A1 N := by
  rcases c with ⟨b, hb⟩
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (rfl | rfl | rfl | rfl) | ⟨i, rfl⟩
    · refine ⟨1, -28, ?_⟩
      have h1 : h1_A1 N ∈ I_A1 N := Ideal.subset_span (Or.inl (by simp))
      have h2 : h2_A1 N ∈ I_A1 N := Ideal.subset_span (Or.inl (by simp))
      have heq : (⟨Y0b N, Y0b_mem_A1 N⟩ : A1_sub N) - ((-28 : ℤ) : A1_sub N) * (u0_A1 N) ^ 1 =
          (5 : A1_sub N) * h1_A1 N +
          ((14 : A1_sub N) * ⟨lamb N, lamb_mem_A1 N⟩) * h2_A1 N := by
        ext; simp [u0_A1, h1_A1, h2_A1, lamb, show ((28 : A1_sub N) : BB N) = 28 from rfl,
          show ((14 : A1_sub N) : BB N) = 14 from rfl, show ((5 : A1_sub N) : BB N) = 5 from rfl]; ring
      rw [heq]
      exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
    · refine ⟨1, 17, ?_⟩
      have h1 : h1_A1 N ∈ I_A1 N := Ideal.subset_span (Or.inl (by simp))
      have heq : (⟨z0b N, z0b_mem_A1 N⟩ : A1_sub N) - ((17 : ℤ) : A1_sub N) * (u0_A1 N) ^ 1 =
          (-(6 : A1_sub N) * ⟨z0b N, z0b_mem_A1 N⟩) * h1_A1 N := by
        ext; simp [u0_A1, h1_A1, lamb, show ((17 : A1_sub N) : BB N) = 17 from rfl,
          show ((6 : A1_sub N) : BB N) = 6 from rfl]; ring
      rw [heq]
      exact Ideal.mul_mem_left _ _ h1
    · refine ⟨0, 0, ?_⟩
      have hmem : (⟨aXb N, aXb_mem_A1 N⟩ : A1_sub N) ∈ I_A1 N :=
        Ideal.subset_span (Or.inl (by simp))
      simpa using hmem
    · refine ⟨0, 0, ?_⟩
      have hmem : (⟨aGb N, aGb_mem_A1 N⟩ : A1_sub N) ∈ I_A1 N :=
        Ideal.subset_span (Or.inl (by simp))
      simpa using hmem
    · refine ⟨0, 0, ?_⟩
      have hmem : (⟨aFb N i, aFb_mem_A1 N i⟩ : A1_sub N) ∈ I_A1 N :=
        Ideal.subset_span (Or.inr ⟨i, rfl⟩)
      simpa using hmem
  | algebraMap r =>
    refine ⟨0, r, ?_⟩
    have heq : (⟨algebraMap ℤ (BB N) r, (A1_sub N).algebraMap_mem r⟩ : A1_sub N) -
        (r : A1_sub N) * (u0_A1 N) ^ 0 = 0 := by
      ext; simp
    rw [heq]; exact zero_mem _
  | add x y hx hy ihx ihy =>
    obtain ⟨k1, m1, h1⟩ := ihx
    obtain ⟨k2, m2, h2⟩ := ihy
    let k := max k1 k2
    refine ⟨k, m1 * (34 : ℤ) ^ (k - k1) + m2 * (34 : ℤ) ^ (k - k2), ?_⟩
    have hl1 := u0_pow_lift N k1 (k - k1)
    have hl2 := u0_pow_lift N k2 (k - k2)
    rw [Nat.add_sub_of_le (le_max_left k1 k2)] at hl1
    rw [Nat.add_sub_of_le (le_max_right k1 k2)] at hl2
    have heq : (⟨x + y, add_mem hx hy⟩ : A1_sub N) -
        ((m1 * (34 : ℤ) ^ (k - k1) + m2 * (34 : ℤ) ^ (k - k2) : ℤ) : A1_sub N) * (u0_A1 N) ^ k =
        ((⟨x, hx⟩ - (m1 : A1_sub N) * (u0_A1 N) ^ k1) + (m1 : A1_sub N) * ((u0_A1 N) ^ k1 - (34 : A1_sub N) ^ (k - k1) * (u0_A1 N) ^ k)) +
        ((⟨y, hy⟩ - (m2 : A1_sub N) * (u0_A1 N) ^ k2) + (m2 : A1_sub N) * ((u0_A1 N) ^ k2 - (34 : A1_sub N) ^ (k - k2) * (u0_A1 N) ^ k)) := by
      ext; push_cast; ring
    rw [heq]
    exact add_mem (add_mem h1 (Ideal.mul_mem_left _ _ hl1)) (add_mem h2 (Ideal.mul_mem_left _ _ hl2))
  | mul x y hx hy ihx ihy =>
    obtain ⟨k1, m1, h1⟩ := ihx
    obtain ⟨k2, m2, h2⟩ := ihy
    refine ⟨k1 + k2, m1 * m2, ?_⟩
    have heq : (⟨x * y, mul_mem hx hy⟩ : A1_sub N) - ((m1 * m2 : ℤ) : A1_sub N) * (u0_A1 N) ^ (k1 + k2) =
        (⟨x, hx⟩ - (m1 : A1_sub N) * (u0_A1 N) ^ k1) * ⟨y, hy⟩ +
        ((m1 : A1_sub N) * (u0_A1 N) ^ k1) * (⟨y, hy⟩ - (m2 : A1_sub N) * (u0_A1 N) ^ k2) := by
      ext; push_cast; rw [pow_add]; ring
    rw [heq]
    exact add_mem (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ h2)

lemma rho3_I_A1_zero (N : ℕ) {r : A1_sub N} (hr : r ∈ I_A1 N) : rhoN N 3 (r : BB N) = 0 := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    rcases hx with (rfl | rfl | rfl | rfl) | ⟨i, rfl⟩
    · exact rho3_17Y0_add_14 N
    · exact rho3_two_z0b_sub_one N
    · exact rho3_aXb N
    · exact rho3_aGb N
    · exact rho3_aFb N i
  | zero => simp
  | add x y _ _ hx hy => change rhoN N 3 ((x : BB N) + (y : BB N)) = 0; rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => change rhoN N 3 ((c : BB N) * (x : BB N)) = 0; rw [map_mul, hx, mul_zero]

/-! ## Equivalence between `goodSys` and `constraintMat` -/

lemma monJetDigits_spec (N : ℕ) (idx : ℕ × (ℕ × List ℕ)) (hidx : idx ∈ monIndex N) :
    let d3 := monJetDigits N idx
    d3.1.1.length ≤ dd N ∧ d3.1.2.length ≤ dd N ∧ d3.2.length ≤ dd N ∧
    mkN N 3 (C ((17 : ℚ) ^ (3 * dd N) * 64)) * rhoN N 3 (monBB N idx) =
      mkN N 3 ((listToPoly d3.1.1).map (Int.castRingHom ℚ) +
        Jq N * (listToPoly d3.1.2).map (Int.castRingHom ℚ) +
        Jq N ^ 2 * (listToPoly d3.2).map (Int.castRingHom ℚ)) := by
  unfold monJetDigits
  rw [ddCode_eq]
  set d := dd N
  have hd_pos : 0 < d := dd_pos N
  set p := monJetScaled N idx
  obtain ⟨hl0, he0⟩ := divModJq_spec d hd_pos p
  obtain ⟨hl1, he1⟩ := divModJq_spec d hd_pos (divModJq d p).1
  obtain ⟨hl2, he2⟩ := divModJq_spec d hd_pos (divModJq d (divModJq d p).1).1
  refine ⟨hl0, hl1, hl2, ?_⟩
  rw [← monJetScaled_spec N idx hidx]
  have hJ : ((X ^ d + C 10 : ℤ[X]).map (Int.castRingHom ℚ)) = Jq N := by
    simp [Jq, add_comm, C_ofNat, d]
  have hm0 := congrArg (Polynomial.map (Int.castRingHom ℚ)) he0
  have hm1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) he1
  have hm2 := congrArg (Polynomial.map (Int.castRingHom ℚ)) he2
  simp only [Polynomial.map_add, Polynomial.map_mul, hJ] at hm0 hm1 hm2
  have hpoly_eq : (listToPoly p).map (Int.castRingHom ℚ) =
      (listToPoly (divModJq d p).2).map (Int.castRingHom ℚ) +
      Jq N * (listToPoly (divModJq d (divModJq d p).1).2).map (Int.castRingHom ℚ) +
      Jq N ^ 2 * (listToPoly (divModJq d (divModJq d (divModJq d p).1).1).2).map (Int.castRingHom ℚ) +
      Jq N ^ 3 * (listToPoly (divModJq d (divModJq d (divModJq d p).1).1).1).map (Int.castRingHom ℚ) := by
    rw [hm0, hm1, hm2]; ring
  rw [hpoly_eq, mkN_eq_iff]
  exact ⟨(listToPoly (divModJq d (divModJq d (divModJq d p).1).1).1).map (Int.castRingHom ℚ), by ring⟩

lemma goodSys_sum_monBB_iff (s : Sys) (m : List ℤ) :
    goodSys s (rhoN (compiledN s) 3
      (∑ j ∈ Finset.range (monIndex (compiledN s)).length,
        (m[j]?.getD 0 : BB (compiledN s)) *
          monBB (compiledN s) ((monIndex (compiledN s))[j]?.getD (0, 0, [])))) ↔
    ∀ row ∈ constraintMat s, dotInt (monIndex (compiledN s)).length row m = 0 := by
  let N := compiledN s
  let d := dd N
  let mons := monIndex N
  let digs := mons.map (monJetDigits N)
  let D := mons.length
  let S : ℚ := (17 : ℚ) ^ (3 * d) * 64
  have hS_ne : S ≠ 0 := by positivity
  have hd_pos : 0 < d := dd_pos N
  let r0_j : ℕ → ℚ[X] := fun j => (listToPoly (digs[j]?.getD (([], []), [])).1.1).map (Int.castRingHom ℚ)
  let r1_j : ℕ → ℚ[X] := fun j => (listToPoly (digs[j]?.getD (([], []), [])).1.2).map (Int.castRingHom ℚ)
  let r2_j : ℕ → ℚ[X] := fun j => (listToPoly (digs[j]?.getD (([], []), [])).2).map (Int.castRingHom ℚ)
  let R0 : ℚ[X] := ∑ j ∈ Finset.range D, C (m[j]?.getD 0 : ℚ) * r0_j j
  let R1 : ℚ[X] := ∑ j ∈ Finset.range D, C (m[j]?.getD 0 : ℚ) * r1_j j
  let R2 : ℚ[X] := ∑ j ∈ Finset.range D, C (m[j]?.getD 0 : ℚ) * r2_j j
  have hdig_j : ∀ j < D,
      (digs[j]?.getD (([], []), [])).1.1.length ≤ d ∧
      (digs[j]?.getD (([], []), [])).1.2.length ≤ d ∧
      (digs[j]?.getD (([], []), [])).2.length ≤ d ∧
      mkN N 3 (C S) * rhoN N 3 (monBB N (mons[j]?.getD (0, 0, []))) =
        mkN N 3 (r0_j j + Jq N * r1_j j + Jq N ^ 2 * r2_j j) := by
    intro j hj
    have hidx_mem : mons[j]?.getD (0, 0, []) ∈ mons := by
      rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact List.getElem_mem hj
    have hdj : digs[j]?.getD (([], []), []) = monJetDigits N (mons[j]?.getD (0, 0, [])) := by
      simp only [digs, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    simpa only [r0_j, r1_j, r2_j, hdj] using monJetDigits_spec N (mons[j]?.getD (0, 0, [])) hidx_mem
  have hsum_rho : mkN N 3 (C S) * rhoN N 3
      (∑ j ∈ Finset.range D, (m[j]?.getD 0 : BB N) * monBB N (mons[j]?.getD (0, 0, []))) =
      mkN N 3 (R0 + Jq N * R1 + Jq N ^ 2 * R2) := by
    rw [map_sum, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range D,
        mkN N 3 (C S) * rhoN N 3 ((m[j]?.getD 0 : BB N) * monBB N (mons[j]?.getD (0, 0, []))) =
        mkN N 3 (C (m[j]?.getD 0 : ℚ) * r0_j j +
          Jq N * (C (m[j]?.getD 0 : ℚ) * r1_j j) +
          Jq N ^ 2 * (C (m[j]?.getD 0 : ℚ) * r2_j j)) := by
      intro j hj
      have hdig := (hdig_j j (Finset.mem_range.mp hj)).2.2.2
      rw [map_mul (rhoN N 3), map_intCast, mul_left_comm, hdig,
        show (m[j]?.getD 0 : EN N 3) = mkN N 3 (C (m[j]?.getD 0 : ℚ)) from by simp, ← map_mul]
      congr 1; ring
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    congr 1
    simp only [R0, R1, R2, Finset.mul_sum, Finset.sum_add_distrib]
  have hdeg_R : R0.natDegree < d ∧ R1.natDegree < d ∧ R2.natDegree < d := by
    have hsum_deg : ∀ (f : ℕ → ℚ[X]), (∀ j ∈ Finset.range D, (f j).natDegree < d) →
        (∑ j ∈ Finset.range D, C (m[j]?.getD 0 : ℚ) * f j).natDegree < d := by
      intro f hf
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨hd_pos, fun j hj => lt_of_le_of_lt (natDegree_C_mul_le _ _) (hf j hj)⟩
    exact ⟨hsum_deg r0_j fun j hj => listToPoly_map_natDegree_lt hd_pos (hdig_j j (Finset.mem_range.mp hj)).1,
      hsum_deg r1_j fun j hj => listToPoly_map_natDegree_lt hd_pos (hdig_j j (Finset.mem_range.mp hj)).2.1,
      hsum_deg r2_j fun j hj => listToPoly_map_natDegree_lt hd_pos (hdig_j j (Finset.mem_range.mp hj)).2.2.1⟩
  have hgood_S : goodSys s (rhoN N 3 (∑ j ∈ Finset.range D,
        (m[j]?.getD 0 : BB N) * monBB N (mons[j]?.getD (0, 0, [])))) ↔
      goodSys s (mkN N 3 (R0 + Jq N * R1 + Jq N ^ 2 * R2)) := by
    rw [← hsum_rho]
    constructor
    · intro h; exact goodSys_mul s (goodSys_C s S) h
    · intro h
      have hinv := goodSys_mul s (goodSys_C s S⁻¹) h
      rwa [← mul_assoc, ← map_mul, ← C_mul, inv_mul_cancel₀ hS_ne, C_1, map_one, one_mul] at hinv
  have hgood_dig : goodSys s (mkN N 3 (R0 + Jq N * R1 + Jq N ^ 2 * R2)) ↔
      (∀ t, 1 ≤ t → t < d → R0.coeff t = 0) ∧ (∀ t < d, R1.coeff t = 0) ∧ sysPred s R2 := by
    constructor
    · rintro ⟨γ, v, hvd, hvpred, hρ⟩
      have h0 : mkN N 3 ((R0 - C γ) + Jq N * R1 + Jq N ^ 2 * (R2 - v)) = 0 := by
        rw [mkN_eq_zero]
        have hsub := (mkN_eq_iff N 3 _ _).mp hρ
        convert hsub using 1; ring
      have hd0 : (R0 - C γ).degree < (Jq N).degree :=
        deg_lt_of_natDeg N _ (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hdeg_R.1 (by rw [natDegree_C]; exact hd_pos)))
      have hd1 : R1.degree < (Jq N).degree := deg_lt_of_natDeg N _ hdeg_R.2.1
      have hd2 : (R2 - v).degree < (Jq N).degree :=
        deg_lt_of_natDeg N _ (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hdeg_R.2.2 hvd))
      obtain ⟨e0, e1, e2⟩ := digits3 N _ _ _ hd0 hd1 hd2 h0
      rw [sub_eq_zero] at e0 e2
      refine ⟨fun t ht1 _ => by rw [e0, coeff_C, if_neg (by omega)], fun t _ => by rw [e1, coeff_zero],
        by rwa [e2]⟩
    · rintro ⟨h0, h1, h2⟩
      have hR0 : R0 = C (R0.coeff 0) := by
        ext t
        by_cases ht0 : t = 0
        · subst ht0; simp
        · rw [coeff_C, if_neg ht0]
          by_cases htd : t < d
          · exact h0 t (by omega) htd
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg_R.1 (not_lt.mp htd))
      have hR1 : R1 = 0 := by
        ext t
        rw [coeff_zero]
        by_cases htd : t < d
        · exact h1 t htd
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg_R.2.1 (not_lt.mp htd))
      exact ⟨R0.coeff 0, R2, hdeg_R.2.2, h2, by rw [hR0, hR1]; simp [N]⟩
  have hcoeff_dot : ∀ (f : ((List ℤ × List ℤ) × List ℤ) → ℤ),
      ((dotInt D (digs.map f) m : ℤ) : ℚ) =
        ∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) * (f (digs[j]?.getD (([], []), [])) : ℚ) := by
    intro f
    rw [dotInt_eq_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjD : j < D := Finset.mem_range.mp hj
    have hjdig : j < digs.length := by simp [digs, D, hjD]
    rw [List.getElem?_map, List.getElem?_eq_getElem hjdig, Option.map_some, Option.getD_some,
      Option.getD_some, Int.cast_mul, mul_comm]
  have hR0_c : ∀ t, R0.coeff t =
      ∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) * ((digs[j]?.getD (([], []), [])).1.1[t]?.getD 0 : ℚ) := by
    intro t
    simp only [R0, finsetSum_coeff, coeff_C_mul, r0_j, coeff_map, listToPoly_coeff, eq_intCast]
  have hR1_c : ∀ t, R1.coeff t =
      ∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) * ((digs[j]?.getD (([], []), [])).1.2[t]?.getD 0 : ℚ) := by
    intro t
    simp only [R1, finsetSum_coeff, coeff_C_mul, r1_j, coeff_map, listToPoly_coeff, eq_intCast]
  have hR2_c : ∀ t, R2.coeff t =
      ∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) * ((digs[j]?.getD (([], []), [])).2[t]?.getD 0 : ℚ) := by
    intro t
    simp only [R2, finsetSum_coeff, coeff_C_mul, r2_j, coeff_map, listToPoly_coeff, eq_intCast]
  rw [hgood_S, hgood_dig]
  unfold constraintMat
  simp only [show (compileSys s).1.1 = N from rfl, ddCode_eq, List.mem_append, List.mem_map, List.mem_range]
  have hdot_zero_iff : ∀ (f : ((List ℤ × List ℤ) × List ℤ) → ℤ),
      dotInt D (digs.map f) m = 0 ↔
      (∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) * (f (digs[j]?.getD (([], []), [])) : ℚ)) = 0 := by
    intro f
    rw [← hcoeff_dot f]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨h0, h1, h2⟩ row hrow
    rcases hrow with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨g, hg, rfl⟩) | ⟨w, hw, rfl⟩
    · rw [hdot_zero_iff, ← hR0_c (t + 1)]; exact h0 (t + 1) (by omega) (by omega)
    · rw [hdot_zero_iff, ← hR1_c t]; exact h1 t ht
    · have hgp := h2.1 g hg
      unfold gateRow
      unfold gatePred at hgp
      by_cases ht0 : g.1 = 0
      · simp only [ht0, decide_true, Bool.cond_true, ↓reduceIte] at hgp ⊢
        rw [hdot_zero_iff]
        have heq : (∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) *
            (((digs[j]?.getD (([], []), [])).2[natPow 3 g.2.1]?.getD 0 +
              8 * g.2.2.2.2 * (digs[j]?.getD (([], []), [])).2[0]?.getD 0 : ℤ) : ℚ)) =
            R2.coeff (3 ^ g.2.1) + 8 * (g.2.2.2.2 : ℚ) * R2.coeff 0 := by
          rw [hR2_c, hR2_c, natPow_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [heq]; exact hgp
      · simp only [ht0, decide_false, Bool.cond_false, ↓reduceIte] at hgp ⊢
        by_cases ht1 : g.1 = 1
        · simp only [ht1, decide_true, Bool.cond_true, ↓reduceIte] at hgp ⊢
          rw [hdot_zero_iff]
          have heq : (∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) *
              (((digs[j]?.getD (([], []), [])).2[natPow 3 g.2.1]?.getD 0 -
                (digs[j]?.getD (([], []), [])).2[natPow 3 g.2.2.1]?.getD 0 -
                (digs[j]?.getD (([], []), [])).2[natPow 3 g.2.2.2.1]?.getD 0 : ℤ) : ℚ)) =
              R2.coeff (3 ^ g.2.1) - R2.coeff (3 ^ g.2.2.1) - R2.coeff (3 ^ g.2.2.2.1) := by
            rw [hR2_c, hR2_c, hR2_c, natPow_eq, natPow_eq, natPow_eq, ← Finset.sum_sub_distrib,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by push_cast; ring
          rw [heq]; exact hgp
        · simp only [ht1, decide_false, Bool.cond_false, ↓reduceIte] at hgp ⊢
          by_cases ht2 : g.1 = 2
          · simp only [ht2, decide_true, Bool.cond_true, ↓reduceIte] at hgp ⊢
            rw [hdot_zero_iff]
            have heq : (∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) *
                ((2 * (digs[j]?.getD (([], []), [])).2[natPow 3 g.2.1]?.getD 0 +
                  (digs[j]?.getD (([], []), [])).2[2 * natPow 3 g.2.2.1]?.getD 0 : ℤ) : ℚ)) =
                2 * R2.coeff (3 ^ g.2.1) + R2.coeff (2 * 3 ^ g.2.2.1) := by
              rw [hR2_c, hR2_c, natPow_eq, natPow_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by push_cast; ring
            rw [heq]; exact hgp
          · simp only [ht2, decide_false, Bool.cond_false, ↓reduceIte] at hgp ⊢
            by_cases ht3 : g.1 = 3
            · simp only [ht3, decide_true, Bool.cond_true, ↓reduceIte] at hgp ⊢
              rw [hdot_zero_iff]
              have heq : (∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) *
                  ((4 * (digs[j]?.getD (([], []), [])).2[natPow 3 g.2.1]?.getD 0 +
                    (digs[j]?.getD (([], []), [])).2[natPow 3 g.2.2.1 + natPow 3 g.2.2.2.1]?.getD 0 : ℤ) : ℚ)) =
                  4 * R2.coeff (3 ^ g.2.1) + R2.coeff (3 ^ g.2.2.1 + 3 ^ g.2.2.2.1) := by
                rw [hR2_c, hR2_c, natPow_eq, natPow_eq, natPow_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by push_cast; ring
              rw [heq]; exact hgp
            · simp only [ht3, decide_false, Bool.cond_false]
              rw [hdot_zero_iff]; simp
    · rw [hdot_zero_iff, natPow_eq, ← hR2_c (3 ^ w)]; exact h2.2 w hw
  · intro hall
    refine ⟨fun t ht1 htd => ?_, fun t htd => ?_, ⟨fun g hg => ?_, fun w hw => ?_⟩⟩
    · have h := hall _ (Or.inl (Or.inl (Or.inl ⟨t - 1, by omega, rfl⟩)))
      rw [Nat.sub_add_cancel ht1] at h
      rwa [hdot_zero_iff, ← hR0_c t] at h
    · have h := hall _ (Or.inl (Or.inl (Or.inr ⟨t, htd, rfl⟩)))
      rwa [hdot_zero_iff, ← hR1_c t] at h
    · have h := hall _ (Or.inl (Or.inr ⟨g, hg, rfl⟩))
      unfold gateRow at h
      unfold gatePred
      by_cases ht0 : g.1 = 0
      · simp only [ht0, decide_true, Bool.cond_true, ↓reduceIte] at h ⊢
        rw [hdot_zero_iff] at h
        have heq : (∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) *
            (((digs[j]?.getD (([], []), [])).2[natPow 3 g.2.1]?.getD 0 +
              8 * g.2.2.2.2 * (digs[j]?.getD (([], []), [])).2[0]?.getD 0 : ℤ) : ℚ)) =
            R2.coeff (3 ^ g.2.1) + 8 * (g.2.2.2.2 : ℚ) * R2.coeff 0 := by
          rw [hR2_c, hR2_c, natPow_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        rwa [heq] at h
      · simp only [ht0, decide_false, Bool.cond_false, ↓reduceIte] at h ⊢
        by_cases ht1 : g.1 = 1
        · simp only [ht1, decide_true, Bool.cond_true, ↓reduceIte] at h ⊢
          rw [hdot_zero_iff] at h
          have heq : (∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) *
              (((digs[j]?.getD (([], []), [])).2[natPow 3 g.2.1]?.getD 0 -
                (digs[j]?.getD (([], []), [])).2[natPow 3 g.2.2.1]?.getD 0 -
                (digs[j]?.getD (([], []), [])).2[natPow 3 g.2.2.2.1]?.getD 0 : ℤ) : ℚ)) =
              R2.coeff (3 ^ g.2.1) - R2.coeff (3 ^ g.2.2.1) - R2.coeff (3 ^ g.2.2.2.1) := by
            rw [hR2_c, hR2_c, hR2_c, natPow_eq, natPow_eq, natPow_eq, ← Finset.sum_sub_distrib,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by push_cast; ring
          rwa [heq] at h
        · simp only [ht1, decide_false, Bool.cond_false, ↓reduceIte] at h ⊢
          by_cases ht2 : g.1 = 2
          · simp only [ht2, decide_true, Bool.cond_true, ↓reduceIte] at h ⊢
            rw [hdot_zero_iff] at h
            have heq : (∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) *
                ((2 * (digs[j]?.getD (([], []), [])).2[natPow 3 g.2.1]?.getD 0 +
                  (digs[j]?.getD (([], []), [])).2[2 * natPow 3 g.2.2.1]?.getD 0 : ℤ) : ℚ)) =
                2 * R2.coeff (3 ^ g.2.1) + R2.coeff (2 * 3 ^ g.2.2.1) := by
              rw [hR2_c, hR2_c, natPow_eq, natPow_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by push_cast; ring
            rwa [heq] at h
          · simp only [ht2, decide_false, Bool.cond_false, ↓reduceIte] at h ⊢
            by_cases ht3 : g.1 = 3
            · simp only [ht3, decide_true, Bool.cond_true, ↓reduceIte] at h ⊢
              rw [hdot_zero_iff] at h
              have heq : (∑ j ∈ Finset.range D, (m[j]?.getD 0 : ℚ) *
                  ((4 * (digs[j]?.getD (([], []), [])).2[natPow 3 g.2.1]?.getD 0 +
                    (digs[j]?.getD (([], []), [])).2[natPow 3 g.2.2.1 + natPow 3 g.2.2.2.1]?.getD 0 : ℤ) : ℚ)) =
                  4 * R2.coeff (3 ^ g.2.1) + R2.coeff (3 ^ g.2.2.1 + 3 ^ g.2.2.2.1) := by
                rw [hR2_c, hR2_c, natPow_eq, natPow_eq, natPow_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by push_cast; ring
              rwa [heq] at h
            · simp only [ht3, ↓reduceIte]
    · have h := hall _ (Or.inr ⟨w, hw, rfl⟩)
      rwa [hdot_zero_iff, natPow_eq, ← hR2_c (3 ^ w)] at h

/-! ## Main generator theorem: `adjoin (gen s) = (ApSys s).map (ioZ (compiledN s))` -/

theorem adjoin_gen_eq_ApSys (s : Sys) :
    Algebra.adjoin ℤ (frac '' ((gen s).toFinset : Set (List ℤ × List ℤ))) =
      (ApSys s).map (ioZ (compiledN s)) := by
  set N := compiledN s
  set mons := monIndex N
  set D := mons.length
  set A := Algebra.adjoin ℤ (frac '' ((gen s).toFinset : Set (List ℤ × List ℤ)))
  have hmem_gen : ∀ c ∈ gen s, frac c ∈ A := fun c hc =>
    Algebra.subset_adjoin ⟨c, by simpa using hc, rfl⟩
  -- Direction 1: A ≤ (ApSys s).map (ioZ N)
  have hle : A ≤ (ApSys s).map (ioZ N) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨c, hc, rfl⟩
    rw [Finset.mem_coe, List.mem_toFinset] at hc
    unfold gen at hc
    simp only [List.mem_append] at hc
    rcases hc with (hS | hI) | hK
    · -- SgenCode N
      unfold SgenCode at hS
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at hS
      rcases hS with (rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩
      · exact ⟨Y0b N, (mem_ApSys_iff s _).mpr (by rw [rho3_Y0b]; exact goodSys_C s _), (Y0Code_spec N).2.symm⟩
      · exact ⟨z0b N, (mem_ApSys_iff s _).mpr (by rw [rho3_z0b]; exact goodSys_C s _), (z0Code_spec N).2.symm⟩
      · exact ⟨aXb N, (mem_ApSys_iff s _).mpr (by rw [rho3_aXb]; simpa using goodSys_C s 0), (aXCode_spec N).2.symm⟩
      · exact ⟨aGb N, (mem_ApSys_iff s _).mpr (by rw [rho3_aGb]; simpa using goodSys_C s 0), (aGCode_spec N).2.symm⟩
      · exact ⟨aFb N ⟨i, hi⟩, (mem_ApSys_iff s _).mpr (by rw [rho3_aFb]; simpa using goodSys_C s 0),
          (aFCode_spec N ⟨i, hi⟩).2.symm⟩
    · -- idealGens N
      unfold idealGens at hI
      rw [List.mem_flatMap] at hI
      obtain ⟨h, hh, hI⟩ := hI
      rw [List.mem_map] at hI
      obtain ⟨idx, _, rfl⟩ := hI
      have hspec : ∃ hb : BB N, rhoN N 3 hb = 0 ∧ frac h = io N hb := by
        unfold IgenCode at hh
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
          List.mem_range] at hh
        rcases hh with (rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩
        · obtain ⟨hd, hf⟩ := Y0Code_spec N
          refine ⟨17 * Y0b N + 14, rho3_17Y0_add_14 N, ?_⟩
          rw [frac_fracAdd _ _ (fracMul_den_ne listToPoly_one_ne hd) listToPoly_one_ne,
            frac_fracMul, hf, frac_const_int, frac_const_int]; simp [map_add, map_mul, map_ofNat]
        · obtain ⟨hd, hf⟩ := z0Code_spec N
          refine ⟨2 * z0b N - 1, rho3_two_z0b_sub_one N, ?_⟩
          rw [frac_fracSub _ _ (fracMul_den_ne listToPoly_one_ne hd) listToPoly_one_ne,
            frac_fracMul, hf, frac_const_int, frac_const_int]; simp [map_sub, map_mul, map_ofNat]
        · exact ⟨aXb N, rho3_aXb N, (aXCode_spec N).2⟩
        · exact ⟨aGb N, rho3_aGb N, (aGCode_spec N).2⟩
        · exact ⟨aFb N ⟨i, hi⟩, rho3_aFb N ⟨i, hi⟩, (aFCode_spec N ⟨i, hi⟩).2⟩
      obtain ⟨hb, hrho0, hfr⟩ := hspec
      refine ⟨hb * monBB N idx, (mem_ApSys_iff s _).mpr ?_, ?_⟩
      · rw [map_mul, hrho0, zero_mul]; simpa using goodSys_C s 0
      · change io N (hb * monBB N idx) = frac (fracMul h (monFrac N idx))
        rw [frac_fracMul, hfr, (monFrac_spec N idx).2, map_mul]
    · -- kerGens s
      unfold kerGens at hK
      rw [List.mem_map] at hK
      obtain ⟨g, hg, rfl⟩ := hK
      have hsound := intKernelGens_sound D (constraintMat s) g hg
      set y : BB N := ∑ j ∈ Finset.range D, (g[j]?.getD 0 : BB N) * monBB N (mons[j]?.getD (0, 0, []))
      refine ⟨y, (mem_ApSys_iff s y).mpr ((goodSys_sum_monBB_iff s g).mpr hsound), ?_⟩
      exact (linCombFrac_spec N mons g).2.symm
  -- Direction 2: (ApSys s).map (ioZ N) ≤ A
  have hge : (ApSys s).map (ioZ N) ≤ A := by
    -- First show A1_sub N maps into A
    have hA1_in : ∀ c : A1_sub N, io N (c : BB N) ∈ A := by
      rintro ⟨b, hb⟩
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with (rfl | rfl | rfl | rfl) | ⟨i, rfl⟩
        · rw [← (Y0Code_spec N).2]; exact hmem_gen _ (by unfold gen SgenCode; simp [N])
        · rw [← (z0Code_spec N).2]; exact hmem_gen _ (by unfold gen SgenCode; simp [N])
        · rw [← (aXCode_spec N).2]; exact hmem_gen _ (by unfold gen SgenCode; simp [N])
        · rw [← (aGCode_spec N).2]; exact hmem_gen _ (by unfold gen SgenCode; simp [N])
        · rw [← (aFCode_spec N i).2]
          exact hmem_gen _ (by
            unfold gen SgenCode
            simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
            exact Or.inl (Or.inl (Or.inr ⟨i.val, i.isLt, rfl⟩)))
      | algebraMap r =>
        have : io N (algebraMap ℤ (BB N) r) = algebraMap ℤ (RatFunc ℚ) r := by simp
        rw [this]; exact A.algebraMap_mem r
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    -- Next show every r ∈ I_A1 N multiplied by any monBB N idx maps into A
    have hI_mon_in : ∀ (r : A1_sub N) (hr : r ∈ I_A1 N) (idx : ℕ × (ℕ × List ℕ))
        (hidx : idx ∈ mons), io N ((r : BB N) * monBB N idx) ∈ A := by
      intro r hr idx hidx
      induction hr using Submodule.span_induction with
      | mem x hx =>
        have hmem_I : ∃ h ∈ IgenCode N, frac h = io N (x : BB N) := by
          rcases hx with (rfl | rfl | rfl | rfl) | ⟨i, rfl⟩
          · obtain ⟨hd, hf⟩ := Y0Code_spec N
            refine ⟨fracAdd (fracMul ([17], [1]) (Y0Code N)) ([14], [1]), by unfold IgenCode; simp, ?_⟩
            rw [frac_fracAdd _ _ (fracMul_den_ne listToPoly_one_ne hd) listToPoly_one_ne,
              frac_fracMul, hf, frac_const_int, frac_const_int]; simp [h1_A1, map_add, map_mul, map_ofNat]
          · obtain ⟨hd, hf⟩ := z0Code_spec N
            refine ⟨fracSub (fracMul ([2], [1]) (z0Code N)) ([1], [1]), by unfold IgenCode; simp, ?_⟩
            rw [frac_fracSub _ _ (fracMul_den_ne listToPoly_one_ne hd) listToPoly_one_ne,
              frac_fracMul, hf, frac_const_int, frac_const_int]; simp [h2_A1, map_sub, map_mul, map_ofNat]
          · exact ⟨aXCode N, by unfold IgenCode; simp, (aXCode_spec N).2⟩
          · exact ⟨aGCode N, by unfold IgenCode; simp, (aGCode_spec N).2⟩
          · exact ⟨aFCode N i.val, by
              unfold IgenCode
              simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
              exact Or.inr ⟨i.val, i.isLt, rfl⟩,
              (aFCode_spec N i).2⟩
        obtain ⟨h, hh, hfr⟩ := hmem_I
        have hprod : io N ((x : BB N) * monBB N idx) = frac (fracMul h (monFrac N idx)) := by
          rw [frac_fracMul, hfr, (monFrac_spec N idx).2, map_mul]
        rw [hprod]
        exact hmem_gen _ (by
          simp only [gen, idealGens, List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inl (Or.inr ⟨h, hh, idx, hidx, rfl⟩))
      | zero => simp
      | add x y _ _ hx hy =>
        change io N (((x : BB N) + (y : BB N)) * monBB N idx) ∈ A
        rw [add_mul, map_add]; exact add_mem hx hy
      | smul c x _ hx =>
        change io N (((c : BB N) * (x : BB N)) * monBB N idx) ∈ A
        rw [mul_assoc, map_mul]; exact mul_mem (hA1_in c) hx
    -- Now take any x ∈ ApSys s
    rintro _ ⟨x, hx, rfl⟩
    change io N x ∈ A
    -- Express x as a finite A1_sub N-linear combination of monBB N (mons[j])
    have hx_span : x ∈ M_span N := by rw [M_span_eq_top]; trivial
    have hfin_span : ∃ c : ℕ → A1_sub N,
        x = ∑ j ∈ Finset.range D, (c j : BB N) * monBB N (mons[j]?.getD (0, 0, [])) := by
      have hsub : M_span N ≤ Submodule.span (A1_sub N)
          (Set.range fun j : Fin D => monBB N (mons[j.val]?.getD (0, 0, []))) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨idx, hidx, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hidx
        exact ⟨⟨j, hj⟩, by dsimp only; rw [List.getElem?_eq_getElem hj, Option.getD_some]⟩
      have hx' := hsub hx_span
      rw [Submodule.mem_span_range_iff_exists_fun] at hx'
      obtain ⟨f, hf⟩ := hx'
      refine ⟨fun j => if hj : j < D then f ⟨j, hj⟩ else 0, ?_⟩
      rw [← hf, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.isLt, Algebra.smul_def]
    obtain ⟨c, hx_eq⟩ := hfin_span
    -- Reduce each c j modulo I_A1 N to m_j * u0^K
    have hred_each : ∀ j : ℕ, ∃ k : ℕ, ∃ m : ℤ, c j - (m : A1_sub N) * (u0_A1 N) ^ k ∈ I_A1 N :=
      fun j => A1_mod_ideal N (c j)
    choose kj mj hjm using hred_each
    let K : ℕ := (Finset.range D).sup kj
    let m' : ℕ → ℤ := fun j => mj j * (34 : ℤ) ^ (K - kj j)
    let r : ℕ → A1_sub N := fun j => c j - (m' j : A1_sub N) * (u0_A1 N) ^ K
    have hr_mem : ∀ j < D, r j ∈ I_A1 N := by
      intro j hj
      have hleK : kj j ≤ K := Finset.le_sup (Finset.mem_range.mpr hj)
      have hlift := u0_pow_lift N (kj j) (K - kj j)
      rw [Nat.add_sub_of_le hleK] at hlift
      have heq : r j = (c j - (mj j : A1_sub N) * (u0_A1 N) ^ (kj j)) +
          (mj j : A1_sub N) * ((u0_A1 N) ^ (kj j) - (34 : A1_sub N) ^ (K - kj j) * (u0_A1 N) ^ K) := by
        ext; simp only [r, m']; push_cast; ring
      rw [heq]
      exact add_mem (hjm j) (Ideal.mul_mem_left _ _ hlift)
    let aList : List ℤ := (List.range D).map m'
    let y : BB N := ∑ j ∈ Finset.range D, (aList[j]?.getD 0 : BB N) * monBB N (mons[j]?.getD (0, 0, []))
    let z : BB N := ∑ j ∈ Finset.range D, (r j : BB N) * monBB N (mons[j]?.getD (0, 0, []))
    have hdecomp : x = ((u0_A1 N) ^ K : BB N) * y + z := by
      rw [hx_eq]
      simp only [y, z, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjD : j < D := Finset.mem_range.mp hj
      have ha_j : aList[j]?.getD 0 = m' j := by
        simp [aList, List.getElem?_map, List.getElem?_range hjD]
      have hcj : (c j : BB N) = ((u0_A1 N : BB N) ^ K) * (m' j : BB N) + (r j : BB N) := by
        simp only [r, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow]
        push_cast; ring
      rw [ha_j, hcj]; ring
    have hz_in : io N z ∈ A := by
      rw [map_sum]
      refine sum_mem fun j hj => ?_
      have hjD : j < D := Finset.mem_range.mp hj
      have hidx_mem : mons[j]?.getD (0, 0, []) ∈ mons := by
        rw [List.getElem?_eq_getElem hjD, Option.getD_some]; exact List.getElem_mem hjD
      exact hI_mon_in (r j) (hr_mem j hjD) _ hidx_mem
    have hrho_z : rhoN N 3 z = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [map_mul, rho3_I_A1_zero N (hr_mem j (Finset.mem_range.mp hj)), zero_mul]
    have hrho_u0 : rhoN N 3 ((u0_A1 N : BB N) ^ K) = mkN N 3 (C ((1 / 34 : ℚ) ^ K)) := by
      rw [map_pow, show (u0_A1 N : BB N) = lamb N * z0b N from rfl, map_mul, rho3_lamb, rho3_z0b,
        ← map_mul, ← C_mul, ← map_pow, ← C_pow]
      congr 1; congr 1; congr 1; norm_num
    have hy_good : goodSys s (rhoN N 3 y) := by
      have hgx : goodSys s (rhoN N 3 x) := (mem_ApSys_iff s x).mp hx
      rw [hdecomp, map_add, map_mul, hrho_z, add_zero, hrho_u0] at hgx
      have hmul := goodSys_mul s (goodSys_C s ((34 : ℚ) ^ K)) hgx
      rw [← mul_assoc, ← map_mul, ← C_mul, ← mul_pow,
        show (34 : ℚ) * (1 / 34) = 1 by norm_num, one_pow, C_1, map_one, one_mul] at hmul
      exact hmul
    have ha_ker : ∀ row ∈ constraintMat s, dotInt D row aList = 0 :=
      (goodSys_sum_monBB_iff s aList).mp hy_good
    obtain ⟨cs, hcs_mem, hcs_eq⟩ := intKernelGens_complete D (constraintMat s) aList ha_ker
    have hy_list : y = (cs.map fun p => (p.1 : BB N) *
        ∑ j ∈ Finset.range D, ((p.2[j]?.getD (0 : ℤ) : ℤ) : BB N) * monBB N (mons[j]?.getD (0, 0, []))).sum := by
      have hswap : ∀ (l : List (ℤ × List ℤ)),
          (l.map fun p => (p.1 : BB N) *
            ∑ j ∈ Finset.range D, ((p.2[j]?.getD (0 : ℤ) : ℤ) : BB N) * monBB N (mons[j]?.getD (0, 0, []))).sum =
          ∑ j ∈ Finset.range D,
            (((l.map fun p => p.1 * p.2[j]?.getD (0 : ℤ)).sum : ℤ) : BB N) *
              monBB N (mons[j]?.getD (0, 0, [])) := by
        intro l
        induction l with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          simp only [Int.cast_add, Int.cast_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
            mul_assoc]
      rw [hswap]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hcs_eq j (Finset.mem_range.mp hj)]
    have hy_in : io N y ∈ A := by
      rw [hy_list]
      have hlist_in : ∀ (l : List (ℤ × List ℤ)),
          (∀ p ∈ l, p.2 ∈ intKernelGens D (constraintMat s)) →
          io N (l.map fun p => (p.1 : BB N) *
            ∑ j ∈ Finset.range D, ((p.2[j]?.getD (0 : ℤ) : ℤ) : BB N) * monBB N (mons[j]?.getD (0, 0, []))).sum ∈ A := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons p ps ih =>
          intro hmem
          simp only [List.map_cons, List.sum_cons, map_add, map_mul, map_intCast]
          refine add_mem (mul_mem (by simpa using A.algebraMap_mem p.1) ?_)
            (ih fun q hq => hmem q (List.mem_cons_of_mem p hq))
          rw [← (linCombFrac_spec N mons p.2).2]
          exact hmem_gen _ (by
            simp only [gen, kerGens, List.mem_append, List.mem_map]
            exact Or.inr ⟨p.2, hmem p List.mem_cons_self, rfl⟩)
      exact hlist_in cs hcs_mem
    rw [hdecomp, map_add, map_mul]
    exact add_mem (mul_mem (hA1_in ((u0_A1 N) ^ K)) hy_in) hz_in
  exact le_antisymm hle hge

end
end QuinticSolAlg
