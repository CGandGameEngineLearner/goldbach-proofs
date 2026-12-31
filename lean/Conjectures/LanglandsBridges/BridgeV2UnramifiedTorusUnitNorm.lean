import Mathlib

theorem un_root {k : Type} [Field k] [IsAlgClosed k] (q : ℕ) (hq : 2 ≤ q) (a c : k) :
    ∃ t : k, t ^ q = a * t + c := by
  have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C c).degree <
      ((Polynomial.X : Polynomial k) ^ q).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt Polynomial.degree_linear_le ?_
    exact_mod_cast hq
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
    ((Polynomial.X : Polynomial k) ^ q - (Polynomial.C a * Polynomial.X + Polynomial.C c)) (by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
      exact_mod_cast (by omega : q ≠ 0))
  refine ⟨t, ?_⟩
  simpa [Polynomial.IsRoot, sub_eq_zero] using ht

theorem un_seq {k : Type} [Field k] [IsAlgClosed k] (q : ℕ) (hq : 2 ≤ q) (x : ℕ → k)
    (hx : x 0 ≠ 0) :
    ∃ y : ℕ → k, y 0 ≠ 0 ∧ ∀ n, (y n) ^ q = ∑ j ∈ Finset.range (n+1), y j * x (n-j) := by
  classical
  choose sol hsol using un_root (k := k) q hq
  obtain ⟨t0, ht0⟩ := IsAlgClosed.exists_pow_nat_eq (x 0) (n := q-1) (by omega)
  have ht : t0 ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at ht0
    exact hx ht0.symm
  let g : ∀ n : ℕ, (∀ j, j < n → k) → k := fun n ih =>
    if n = 0 then t0 else sol (x 0) (∑ j : Fin n, ih j j.2 * x (n-j))
  let y : ℕ → k := Nat.lt_wfRel.wf.fix g
  have hy : ∀ n, y n = if n = 0 then t0 else sol (x 0) (∑ j : Fin n, y j * x (n-j)) :=
    fun n => Nat.lt_wfRel.wf.fix_eq g n
  have hy0 : y 0 = t0 := by rw [hy]; rfl
  refine ⟨y, by rw [hy0]; exact ht, fun n => ?_⟩
  rw [Finset.sum_range_succ, Nat.sub_self]
  by_cases hn : n = 0
  · subst hn
    rw [hy0, Finset.sum_range_zero, zero_add, ← ht0, ← pow_succ']
    congr 1
    omega
  · have h1 : y n = sol (x 0) (∑ j : Fin n, y j * x (n-j)) := by rw [hy n, if_neg hn]
    have h2 := hsol (x 0) (∑ j : Fin n, y j * x (n-j))
    rw [← h1] at h2
    rw [h2, Finset.sum_range (fun j => y j * x (n-j))]
    ring

theorem un_lang {k : Type} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (m : ℕ) (hm : 0 < m) (x : (PowerSeries k)ˣ) :
    ∃ y : (PowerSeries k)ˣ, PowerSeries.map (iterateFrobenius k p m) y.val = x.val * y.val := by
  have hq : 2 ≤ p ^ m := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow hm.ne' p)
  have hx : PowerSeries.coeff 0 x.val ≠ 0 := by
    have h1 := x.isUnit.map (PowerSeries.constantCoeff (R := k))
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact h1.ne_zero
  obtain ⟨y, hy0, hy⟩ := un_seq (p^m) hq (fun n => PowerSeries.coeff n x.val) hx
  have hu : IsUnit (PowerSeries.mk y) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk]
    exact isUnit_iff_ne_zero.2 hy0
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, iterateFrobenius_def, hy, mul_comm,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (PowerSeries.mk y) * PowerSeries.coeff j x.val)]
  exact Finset.sum_congr rfl fun j _ => by rw [PowerSeries.coeff_mk]

theorem Conjectures.LanglandsBridges.BridgeV2UnramifiedTorusUnitNorm : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (m d : ℕ), 0 < m → 0 < d →
    let φ := PowerSeries.map (iterateFrobenius k p m)
    let U := (PowerSeries k)ˣ
    (∀ x : U, ∃ y : U, φ y.val = x.val * y.val) ∧
    ∀ (r : ℕ) (F : (Fin r → U) →* (Fin r → U)),
      (∀ x i, ((F^[d] x) i).val = φ (x i).val) →
      let N := fun z : Fin r → U => ∏ j ∈ Finset.range d, F^[j] z
      (∀ z, F^[d] z = z → F (N z) = N z) ∧
      ∀ x, F x = x →
        ∃ z : Fin r → U, F^[d] z = z ∧ N z = x ∧
          (∀ i, φ (z i).val = (z i).val) ∧
          (∀ i, F (N (Pi.mulSingle i (z i))) = N (Pi.mulSingle i (z i))) ∧
          x = ∏ i, N (Pi.mulSingle i (z i))) := by
  classical
  intro k _ _ p _ _ m d hm hd φ U
  refine ⟨fun x => un_lang p m hm x, ?_⟩
  intro r F hF N
  have hN : ∀ z, N z = ∏ j ∈ Finset.range d, F^[j] z := fun z => rfl
  have h1 : ∀ z, F^[d] z = z → F (N z) = N z := by
    intro z hz
    have h2 : F (N z) = ∏ j ∈ Finset.range d, F^[j+1] z := by
      rw [hN, map_prod]
      exact Finset.prod_congr rfl fun j _ => (Function.iterate_succ_apply' F j z).symm
    have h3 := Finset.prod_range_succ (fun j => F^[j] z) d
    rw [Finset.prod_range_succ' (fun j => F^[j] z) d] at h3
    rw [h2]
    have h4 : F^[0] z = F^[d] z := hz.symm
    rw [h4] at h3
    exact mul_right_cancel h3
  let Nh : (Fin r → U) →* (Fin r → U) :=
    { toFun := N
      map_one' := by
        rw [hN]
        exact Finset.prod_eq_one fun j _ => iterate_map_one F j
      map_mul' := fun a b => by
        rw [hN, hN, hN, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => iterate_map_mul F j a b }
  refine ⟨h1, fun x hx => ?_⟩
  choose y hy using fun i => un_lang p m hm (x i)
  have hyd : F^[d] y = x * y := by
    funext i
    apply Units.ext
    rw [hF]
    exact hy i
  let z : Fin r → U := F y / y
  have hz : F^[d] z = z := by
    show F^[d] (F y / y) = F y / y
    rw [iterate_map_div, ← Function.iterate_succ_apply, Function.iterate_succ_apply', hyd,
      map_mul, hx, mul_div_mul_left_eq_div]
  have hNz : N z = x := by
    have h2 : ∀ j, F^[j] z = F^[j+1] y / F^[j] y := fun j => by
      show F^[j] (F y / y) = _
      rw [iterate_map_div, ← Function.iterate_succ_apply]
    rw [hN, Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_range_div (fun j => F^[j] y), hyd]
    show x * y / y = x
    rw [mul_div_cancel_right]
  have hφz : ∀ i, φ (z i).val = (z i).val := by
    intro i
    rw [← hF, hz]
  refine ⟨z, hz, hNz, hφz, fun i => h1 _ ?_, ?_⟩
  · funext l
    apply Units.ext
    rw [hF]
    by_cases h : l = i
    · subst h
      rw [Pi.mulSingle_eq_same]
      exact hφz l
    · rw [Pi.mulSingle_eq_of_ne h]
      exact map_one φ
  · have h2 := map_prod Nh (fun i => Pi.mulSingle i (z i)) Finset.univ
    rw [Finset.univ_prod_mulSingle] at h2
    exact hNz.symm.trans h2
