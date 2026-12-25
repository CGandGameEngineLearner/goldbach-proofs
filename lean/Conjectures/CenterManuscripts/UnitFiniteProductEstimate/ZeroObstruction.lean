import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.ZeroPolynomial

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Matveev/ZeroFinal.lean in lean-matveev-theorem v0.2.0
by Javier Cobos del Álamo and the lean-matveev-theorem contributors.
https://github.com/jcobosmeta/lean-matveev-theorem
Headers and namespaces localized for the finite-place proof.
-/

/-!
# Obstruction lattice

Multiplicative independence rules out collisions directly. No choice of
archimedean logarithms is required. The conclusion keeps every minor.
-/
open MvPolynomial Finset Module
open scoped Pointwise

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Matveev.Zero
variable {ι : Type*} [Fintype ι]

open Classical in
theorem obstruction [DecidableEq ι]
    (b : ι → ℤ) (j₀ : ι) (hb : b j₀ ≠ 0) (ϑ : ι → ℂ) (hϑ : ∀ j, ϑ j ≠ 0)
    (hi : ∀ l : ι → ℤ, ∀ x : ℕ, 0 < x → (∏ j, ϑ j ^ l j)^x = 1 → l = 0)
    (L : Option ι → ℕ) (Xp Mp : ℕ) (Xs Ms : ℕ → ℕ)
    (hXs : ∀ i < Fintype.card ι, Xs (i + 1) ≤ Xs i)
    (hXsum : ∑ i ∈ range (Fintype.card ι + 1), Xs i ≤ Xp)
    (hMs : ∀ i < Fintype.card ι, Ms (i + 1) ≤ Ms i)
    (hMsum : ∑ i ∈ range (Fintype.card ι + 1), Ms i ≤ Mp)
    (h191 : ∀ ν ≤ Fintype.card ι, ∀ S : Finset (Option ι), S.card = ν + 1 →
      (ν + 1).factorial * ∏ i ∈ S, L i <
        (Xs ν + 1) * (Ms ν + ν + 1 - (if ν = Fintype.card ι then 1 else 0)).choose
          (ν + 1 - (if ν = Fintype.card ι then 1 else 0)))
    (c : (Option ι → ℕ) → ℂ) (hc : ∃ k ∈ expBox L, c k ≠ 0)
    (h192 : ∀ x ≤ Xp, ∀ (μ₀ : ℕ) (μ : ι → ℕ), μ j₀ = 0 → μ₀ + ∑ j, μ j ≤ Mp →
      zeroVal b j₀ ϑ L c μ₀ μ x = 0)

    : ∃ (ν : ℕ) (e : Prop) (l : Fin ν → ι → ℤ), 1 ≤ ν ∧ ν ≤ Fintype.card ι ∧
      LinearIndependent ℤ l ∧ b ∈ Submodule.span ℤ (Set.range l) ∧
      ∀ J : Fin ν ↪ ι, let d := codim ν e
        (Xs (d-1) + 1) * (Ms (d-1) + (d-1)).choose (d-1) *
        (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs ≤
          d.factorial * ((if e then L none else 1) * ∏ k, L (some (J k))) := by
  set n := Fintype.card ι with hndef
  have hb0 : b ≠ 0 := fun h ↦ hb (by rw [h]; rfl)
  -- monotonicity
  have hXmono : ∀ i j, i ≤ j → j ≤ n → Xs j ≤ Xs i := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hXs j (by omega)).trans (ih (by omega))
  have hMmono : ∀ i j, i ≤ j → j ≤ n → Ms j ≤ Ms i := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hMs j (by omega)).trans (ih (by omega))
  -- the polynomial
  set P : R ι := derQ b j₀ L c 0 0 with hP
  have hPcoeff : ∀ k ∈ expBox L, P.coeff (Finsupp.equivFunOnFinite.symm k) = c k := by
    intro k hk
    have hexp : ∀ k' : Option ι → ℕ, expSub k' 0 = Finsupp.equivFunOnFinite.symm k' := fun k' ↦ by
      rw [expSub, Finsupp.single_zero, tsub_zero]
    rw [hP, derQ, coeff_sum, sum_eq_single k]
    · rw [coeff_monomial, hexp, ite_eq_left rfl]
      simp
    · intro k' _ hne
      rw [coeff_monomial, hexp, ite_eq_right]
      exact fun h ↦ hne (Finsupp.equivFunOnFinite.symm.injective h)
    · exact fun h ↦ absurd hk h
  have hP0 : P ≠ 0 := by
    obtain ⟨k, hk, hck⟩ := hc
    intro h0
    have h1 := hPcoeff k hk
    rw [h0] at h1
    exact hck h1.symm
  have hPL : P ∈ box L := by
    refine Submodule.sum_mem _ fun k hk ↦ mem_box.mpr fun m hm i ↦ ?_
    rw [mem_singleton.mp (support_monomial_subset hm)]
    rw [expBox, Fintype.mem_piFinset] at hk
    have h1 := mem_range.mp (hk i)
    rw [expSub_zero]
    omega
  have hvan : ∀ x ≤ ∑ i ∈ range (n + 1), Xs i,
      ∀ f ∈ (op b)^[∑ i ∈ range (n + 1), Ms i] (Submodule.span ℂ {P}), ev (ptOf ϑ hϑ ^ x) f = 0 := by
    intro x hx f hf
    have h1 : Submodule.span ℂ {P} ≤ derSpan b j₀ L c 0 := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨0, 0, rfl, by simp, rfl⟩
    have h2 := op_iter_derSpan hb L c (∑ i ∈ range (n + 1), Ms i) 0 _ h1 hf
    rw [zero_add] at h2
    have h3 : derSpan b j₀ L c (∑ i ∈ range (n + 1), Ms i) ≤
        (I {ptOf ϑ hϑ ^ x}).restrictScalars ℂ := by
      rw [derSpan, Submodule.span_le]
      rintro _ ⟨μ₀, μ, hμ, hμs, rfl⟩
      show derQ b j₀ L c μ₀ μ ∈ I {ptOf ϑ hϑ ^ x}
      rw [mem_I_singleton, ev_derQ]
      exact h192 x (hx.trans hXsum) μ₀ μ hμ (hμs.trans hMsum)
    exact mem_I_singleton.mp (h3 h2)
  obtain ⟨r, ν, l, e, hr1, hrc, hl, hprim, hmain⟩ := main (ptOf ϑ hϑ) P hP0 L hPL b Xs Ms hvan
  have hcod : codim ν e = ν + if e then 1 else 0 := rfl
  -- the rank
  have hνn : ν ≤ n := by
    have := hl.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    simpa using this
  have hcod1 : 1 ≤ codim ν e := hr1.trans hrc
  have hcodn : codim ν e ≤ n + 1 := by rw [hcod]; split_ifs <;> omega
  obtain ⟨J₁, hJ₁⟩ := exists_minor l hl
  have hdet1 : 1 ≤ (Matrix.det (Matrix.of fun i k ↦ l i (J₁ k))).natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hJ₁)
  -- the product over the coordinates `J`, with `Y₀` if `e`
  set SJ : (Fin ν ↪ ι) → Finset (Option ι) := fun J ↦
    (univ.map (J.trans Function.Embedding.some)) ∪ (if e then {none} else ∅) with hSJ
  have hdisj : ∀ J : Fin ν ↪ ι, Disjoint (univ.map (J.trans Function.Embedding.some) : Finset (Option ι))
      (if e then {none} else ∅) := by
    intro J
    rw [Finset.disjoint_left]
    intro o ho ho'
    obtain ⟨k, -, rfl⟩ := mem_map.mp ho
    by_cases hee : e
    · rw [ite_eq_left hee] at ho'
      simp at ho'
    · rw [ite_eq_right hee] at ho'
      simp at ho'
  have hSJcard : ∀ J, (SJ J).card = codim ν e := by
    intro J
    rw [hSJ]
    simp only
    rw [card_union_of_disjoint (hdisj J), card_map, card_univ, Fintype.card_fin, hcod]
    split_ifs <;> simp
  have hSJprod : ∀ J, ∏ i ∈ SJ J, L i = (if e then L none else 1) * ∏ k, L (some (J k)) := by
    intro J
    rw [hSJ]
    simp only
    rw [prod_union (hdisj J), prod_map, mul_comm]
    congr 1
    split_ifs <;> simp
  -- `b` in the saturated lattice
  set bin : Prop := ∀ w ∈ perp (Set.range l), dot b w = 0 with hbin

  have hcol : ¬ ∃ x, 1 ≤ x ∧ x ≤ Xs (r - 1) ∧ ¬ e ∧ ∀ i, chi' (l i) (ptOf ϑ hϑ ^ x) = 1 := by
    rintro ⟨x,hx,_,hne,he⟩
    rw [hcod,ite_eq_right hne] at hcod1
    let i : Fin ν := ⟨0,by omega⟩
    apply hl.ne_zero i
    apply hi (l i) x hx
    have he' := congrArg (fun z : ℂˣ ↦ (z:ℂ)) (he i)
    rw [map_pow, Units.val_pow_eq_pow_val, chi'_apply, Units.coe_prod, Units.val_one] at he'
    simpa only [ptOf,Units.val_zpow_eq_zpow_val,Units.val_mk0] using he'
  -- no collision
  have hE : ∀ (s : ℕ) (m : Fin s → ι → ℤ), (∀ i, m i ∈ Submodule.span ℤ (Set.range l)) →
      LinearIndependent ℤ (Fin.cons b m : Fin (s + 1) → ι → ℤ) → ∀ J : Fin ν ↪ ι,
      (Xs (r - 1) + 1) * (Ms (r - 1) + codim s e).choose (codim s e) *
        (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs ≤ (codim ν e).factorial * ∏ i ∈ SJ J, L i := by
    intro s m hm hli J
    obtain ⟨v, hv1, hv2⟩ := exists_dual m b hli
    have h1 := hmain (range (Xs (r - 1) + 1)) (fun x hx ↦ Nat.lt_succ_iff.mp (mem_range.mp hx))
      (fun x hx x' hx' hne ↦ not_le_of_no_collision ϑ hϑ hcol (Nat.lt_succ_iff.mp (mem_range.mp hx))
        (Nat.lt_succ_iff.mp (mem_range.mp hx')) hne) s m hm v hv1 hv2 J
    rw [card_range, ← hSJprod] at h1
    exact h1
  by_cases hbb : bin
  swap
  · -- `b` is transversal
    exfalso
    have hli : LinearIndependent ℤ (Fin.cons b l : Fin (ν + 1) → ι → ℤ) := by
      exact linearIndependent_cons hl hbb
    have hνlt : ν + 1 ≤ n := by
      have := hli.fintype_card_le_finrank
      rw [Fintype.card_fin] at this
      simpa using this
    have hcodn' : codim ν e ≤ n := by rw [hcod]; split_ifs <;> omega
    have h1 := hE ν l (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) hli J₁
    have h2 := h191 (codim ν e - 1) (by omega) (SJ J₁) (by rw [hSJcard]; omega)
    have e1 : codim ν e - 1 + 1 = codim ν e := by omega
    rw [ite_eq_right (by omega), Nat.sub_zero, Nat.sub_zero, add_assoc, e1] at h2
    have h3 : (Xs (codim ν e - 1) + 1) * (Ms (codim ν e - 1) + codim ν e).choose (codim ν e) ≤
        (Xs (r - 1) + 1) * (Ms (r - 1) + codim ν e).choose (codim ν e) *
          (Matrix.det (Matrix.of fun i k ↦ l i (J₁ k))).natAbs := by
      have h4 := hXmono (r - 1) (codim ν e - 1) (by omega) (by omega)
      have h5 := hMmono (r - 1) (codim ν e - 1) (by omega) (by omega)
      calc (Xs (codim ν e - 1) + 1) * (Ms (codim ν e - 1) + codim ν e).choose (codim ν e)
          ≤ (Xs (r - 1) + 1) * (Ms (r - 1) + codim ν e).choose (codim ν e) :=
            Nat.mul_le_mul (by omega) (Nat.choose_le_choose _ (by omega))
        _ ≤ _ := Nat.le_mul_of_pos_right _ hdet1
    omega
  -- `b` lies in the lattice
  have hbspan := hprim b hbb
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hbspan
  obtain ⟨i₀, hi₀⟩ : ∃ i, q i ≠ 0 := by
    by_contra! hcon
    refine hb0 ?_
    rw [← hq]
    exact sum_eq_zero fun i _ ↦ by rw [hcon i, zero_smul]
  have hν1 : 1 ≤ ν := by
    have := i₀.2
    omega
  obtain ⟨s, rfl⟩ : ∃ s, ν = s + 1 := ⟨ν - 1, by omega⟩
  have hli : LinearIndependent ℤ (Fin.cons b (fun i ↦ l (i₀.succAbove i)) : Fin (s + 1) → ι → ℤ) := by
    rw [Fintype.linearIndependent_iff]
    intro c' hc'
    rw [Fin.sum_univ_succ] at hc'
    simp only [Fin.cons_zero, Fin.cons_succ] at hc'
    rw [← hq, Fin.sum_univ_succAbove _ i₀, smul_add, smul_sum, add_assoc, ← sum_add_distrib] at hc'
    have h1 : ∑ i, (i₀.insertNth (α := fun _ ↦ ℤ) (c' 0 * q i₀)
        (fun i ↦ c' 0 * q (i₀.succAbove i) + c' i.succ) i) • l i = 0 := by
      rw [Fin.sum_univ_succAbove _ i₀, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove, add_smul, mul_smul]
      exact hc'
    have h2 := Fintype.linearIndependent_iff.mp hl _ h1
    have h3 := h2 i₀
    rw [Fin.insertNth_apply_same] at h3
    have h4 : c' 0 = 0 := (mul_eq_zero.mp h3).resolve_right hi₀
    intro i
    refine Fin.cases h4 (fun i ↦ ?_) i
    have h5 := h2 (i₀.succAbove i)
    rw [Fin.insertNth_apply_succAbove, h4, zero_mul, zero_add] at h5
    exact h5
  have hE' := hE s (fun i ↦ l (i₀.succAbove i)) (fun i ↦ Submodule.subset_span ⟨_, rfl⟩) hli
  have hcods : codim s e = codim (s + 1) e - 1 := by
    show (s + if e then 1 else 0) = (s + 1 + if e then 1 else 0) - 1
    omega
  rw [hcods] at hE'
  set r' := codim (s + 1) e with hr'
  have hXr := hXmono (r - 1) (r' - 1) (by omega) (by omega)
  have hMr := hMmono (r - 1) (r' - 1) (by omega) (by omega)
  -- the inequality with the indices of `r'`
  have hE'' : ∀ J : Fin (s + 1) ↪ ι, (Xs (r' - 1) + 1) * (Ms (r' - 1) + (r' - 1)).choose (r' - 1) *
      (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs ≤ r'.factorial * ∏ i ∈ SJ J, L i := by
    intro J
    refine le_trans ?_ (hE' J)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.choose_le_choose _ (by omega)))

  refine ⟨s+1,e,l,by omega,hνn,hl,hbspan,fun J ↦ ?_⟩
  have h := hE'' J
  rw [hSJprod] at h
  exact h

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Matveev.Zero
