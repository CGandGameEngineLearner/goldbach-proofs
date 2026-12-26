import Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_DiscrIncidenceCodimPart01

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_DiscrIncidenceCodim
section
section


open Polynomial MvPolynomial
open scoped BigOperators Classical

namespace GouDiscrIncidenceCodim
noncomputable section



section ZeroSliceDim

variable (k : Type) [Field k]


set_option synthInstance.maxHeartbeats 200000 in
lemma isCoprime_X_sub_C_of_isUnit_sub {R : Type*} [CommRing R] {u v : R}
    (huv : IsUnit (u - v)) :
    IsCoprime (Polynomial.X - Polynomial.C u) (Polynomial.X - Polynomial.C v) := by
  refine ⟨-Polynomial.C (↑huv.unit⁻¹ : R), Polynomial.C (↑huv.unit⁻¹ : R), ?_⟩
  have h1 : (↑huv.unit⁻¹ : R) * (u - v) = 1 := Units.inv_mul huv.unit
  calc -Polynomial.C (↑huv.unit⁻¹ : R) * (Polynomial.X - Polynomial.C u) +
        Polynomial.C (↑huv.unit⁻¹ : R) * (Polynomial.X - Polynomial.C v)
      = Polynomial.C ((↑huv.unit⁻¹ : R) * (u - v)) := by
          simp only [map_mul, map_sub]; ring
    _ = 1 := by rw [h1, map_one]


set_option synthInstance.maxHeartbeats 200000 in
lemma sq_X_sub_C_dvd_of_eval_and_deriv {R : Type*} [CommRing R] {f : R[X]} {u : R}
    (hf : f.eval u = 0) (hf' : f.derivative.eval u = 0) :
    (Polynomial.X - Polynomial.C u) ^ 2 ∣ f := by
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hf
  have hg_eval : g.eval u = 0 := by
    have hderiv := congrArg (fun p : R[X] => p.derivative.eval u) hg
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hderiv
    rw [← hderiv, hf']
  obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hg_eval
  refine ⟨h, ?_⟩
  rw [hg, hh]
  ring


set_option synthInstance.maxHeartbeats 200000 in
lemma natDegree_prod_of_monic_nontrivial {R ι : Type*} [CommRing R] [Nontrivial R]
    (s : Finset ι) (f : ι → R[X]) (hf : ∀ i ∈ s, (f i).Monic) :
    (∏ i ∈ s, f i).natDegree = ∑ i ∈ s, (f i).natDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hma : (f a).Monic := hf a (Finset.mem_insert_self a s)
    have hms : (∏ i ∈ s, f i).Monic :=
      Polynomial.monic_prod_of_monic s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hne : (f a).leadingCoeff * (∏ i ∈ s, f i).leadingCoeff ≠ 0 := by
      rw [hma.leadingCoeff, hms.leadingCoeff, mul_one]
      exact one_ne_zero
    rw [Polynomial.natDegree_mul' hne, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]



set_option synthInstance.maxHeartbeats 200000 in
lemma exists_le_of_iInf_le_prime {R ι : Type*} [CommRing R] [Fintype ι]
    {I : ι → Ideal R} {P : Ideal R} [hP : P.IsPrime] (h : (⨅ i, I i) ≤ P) :
    ∃ i : ι, I i ≤ P := by
  have hprod : (∏ i : ι, I i) ≤ P :=
    le_trans (le_iInf fun i => Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))) h
  have hfin := (hP.prod_le (s := (Finset.univ : Finset ι)) (f := I)).mp hprod
  rcases hfin with ⟨i, _, hi⟩
  exact ⟨i, hi⟩




set_option synthInstance.maxHeartbeats 200000 in
def branchAtom0 (L : ℕ) {j s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (ν : Fin j) : Fin s ⊕ Unit → Ideal (AmbRing0 k L j)
  | Sum.inl i =>
      Ideal.span {(Fpoly0 k (L := L) a b i).eval (xVar0 k (L := L) ν),
        (Fpoly0 k (L := L) a b i).derivative.eval (xVar0 k (L := L) ν)}
  | Sum.inr () =>
      Ideal.span {(D.map (algebraMap k (AmbRing0 k L j))).eval (xVar0 k (L := L) ν),
        (Fpoly0 k (L := L) a b ⟨0, hs⟩).eval (xVar0 k (L := L) ν)}


set_option synthInstance.maxHeartbeats 200000 in
def branchIdeal0 (L : ℕ) {j s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (τ : Fin j → Fin s ⊕ Unit) : Ideal (AmbRing0 k L j) :=
  ⨆ ν : Fin j, branchAtom0 k L a b D hs ν (τ ν)


set_option synthInstance.maxHeartbeats 200000 in
lemma incidenceIdealSlice0_eq_iSup_iInf (L : ℕ) {j s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    incidenceIdealSlice0 k (L := L) a b D hs =
      ⨆ ν : Fin j, ⨅ c : Fin s ⊕ Unit, branchAtom0 k L a b D hs ν c := by
  unfold incidenceIdealSlice0
  refine iSup_congr fun ν => ?_
  rw [iInf_sum]
  congr 1
  exact (iInf_unique (f := fun u : Unit => branchAtom0 k L a b D hs ν (Sum.inr u))).symm


set_option synthInstance.maxHeartbeats 200000 in
lemma incidenceIdealSlice0_radical_eq_iInf (L : ℕ) {j s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    (incidenceIdealSlice0 k (L := L) a b D hs).radical =
      ⨅ τ : Fin j → Fin s ⊕ Unit, (branchIdeal0 k L a b D hs τ).radical := by
  apply le_antisymm
  · refine le_iInf fun τ => Ideal.radical_mono ?_
    rw [incidenceIdealSlice0_eq_iSup_iInf]
    exact iSup_mono fun ν => iInf_le (branchAtom0 k L a b D hs ν) (τ ν)
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hIP, hP⟩ => ?_
    have : P.IsPrime := hP
    rw [incidenceIdealSlice0_eq_iSup_iInf] at hIP
    have hchoose : ∀ ν : Fin j, ∃ c : Fin s ⊕ Unit, branchAtom0 k L a b D hs ν c ≤ P := fun ν =>
      exists_le_of_iInf_le_prime ((le_iSup _ ν).trans hIP)
    choose τ hτ using hchoose
    have hbr : branchIdeal0 k L a b D hs τ ≤ P := iSup_le hτ
    exact (iInf_le _ τ).trans ((Ideal.radical_mono hbr).trans (by rw [hP.radical]))

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 400000 in



private lemma dim_branch_ring_le {B : Type} [CommRing B] [Algebra k B] [Nontrivial B]
    {L j s : ℕ} (hjL : 2 * j ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0)
    (τ : Fin j → Fin s ⊕ Unit)
    (π : AmbRing0 k L j →ₐ[k] B) (hπ_surj : Function.Surjective π)
    (hπ_ker : ∀ z ∈ branchIdeal0 k L a b D hs τ, π z = 0) :
    ringKrullDim B ≤ (L - j : ℕ) := by
  let xB : Fin j → B := fun ν => π (xVar0 k (L := L) ν)
  let wB : Fin L → B := fun ℓ => π (wVar0 k (L := L) ℓ)
  let WB : B[X] := (Wpoly0 k L j).map π.toRingHom
  let iOf : Fin j → Fin s := fun ν =>
    match τ ν with
    | Sum.inl i => i
    | Sum.inr () => ⟨0, hs⟩
  let Sset : Finset (Fin j) := Finset.univ.filter fun ν => (τ ν).isLeft
  let Tset : Finset (Fin j) := Finset.univ.filter fun ν => (τ ν).isRight
  have hdisj : Disjoint Sset Tset := by
    rw [Finset.disjoint_left]
    intro ν hS hT
    simp only [Sset, Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
    cases hτ : τ ν <;> simp [hτ] at hS hT
  have hunion : Sset ∪ Tset = Finset.univ := by
    ext ν
    simp only [Sset, Tset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases τ ν <;> simp
  have hcard_sum : Sset.card + Tset.card = j := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

  have hF_zero : ∀ ν : Fin j,
      ((a (iOf ν)).map (algebraMap k B)).eval (xB ν) * WB.eval (xB ν) +
        ((b (iOf ν)).map (algebraMap k B)).eval (xB ν) = 0 := by
    intro ν
    have hmem : (Fpoly0 k (L := L) a b (iOf ν)).eval (xVar0 k (L := L) ν) ∈
        branchIdeal0 k L a b D hs τ := by
      refine Ideal.mem_iSup_of_mem ν ?_
      cases hτ : τ ν with
      | inl i =>
        have hi : iOf ν = i := by simp [iOf, hτ]
        rw [hi]
        exact Ideal.subset_span (by simp)
      | inr u =>
        cases u
        have hi : iOf ν = ⟨0, hs⟩ := by simp [iOf, hτ]
        rw [hi]
        exact Ideal.subset_span (by simp)
    have hq : π ((Fpoly0 k (L := L) a b (iOf ν)).eval (xVar0 k (L := L) ν)) = 0 := hπ_ker _ hmem
    have hcomp : π.toRingHom.comp (algebraMap k (AmbRing0 k L j)) = algebraMap k B :=
      π.comp_algebraMap
    have heval : π ((Fpoly0 k (L := L) a b (iOf ν)).eval (xVar0 k (L := L) ν)) =
        ((a (iOf ν)).map (algebraMap k B)).eval (xB ν) * WB.eval (xB ν) +
          ((b (iOf ν)).map (algebraMap k B)).eval (xB ν) := by
      change π.toRingHom ((Fpoly0 k (L := L) a b (iOf ν)).eval (xVar0 k (L := L) ν)) = _
      rw [← Polynomial.eval_map_apply]
      unfold Fpoly0
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hcomp,
        Polynomial.eval_add, Polynomial.eval_mul]
      rfl
    rw [← heval, hq]
  have hFderiv_zero : ∀ ν ∈ Sset,
      ((a (iOf ν)).derivative.map (algebraMap k B)).eval (xB ν) * WB.eval (xB ν) +
        ((a (iOf ν)).map (algebraMap k B)).eval (xB ν) * WB.derivative.eval (xB ν) +
        ((b (iOf ν)).derivative.map (algebraMap k B)).eval (xB ν) = 0 := by
    intro ν hν
    simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hν
    cases hτ : τ ν with
    | inr u => simp [hτ] at hν
    | inl i =>
      have hi : iOf ν = i := by simp [iOf, hτ]
      have hmem : (Fpoly0 k (L := L) a b i).derivative.eval (xVar0 k (L := L) ν) ∈
          branchIdeal0 k L a b D hs τ := by
        refine Ideal.mem_iSup_of_mem ν ?_
        rw [hτ]
        exact Ideal.subset_span (by simp)
      have hq : π ((Fpoly0 k (L := L) a b i).derivative.eval (xVar0 k (L := L) ν)) = 0 :=
        hπ_ker _ hmem
      have hcomp : π.toRingHom.comp (algebraMap k (AmbRing0 k L j)) = algebraMap k B :=
        π.comp_algebraMap
      have heval : π ((Fpoly0 k (L := L) a b i).derivative.eval (xVar0 k (L := L) ν)) =
          ((a i).derivative.map (algebraMap k B)).eval (xB ν) * WB.eval (xB ν) +
            ((a i).map (algebraMap k B)).eval (xB ν) * WB.derivative.eval (xB ν) +
            ((b i).derivative.map (algebraMap k B)).eval (xB ν) := by
        change π.toRingHom ((Fpoly0 k (L := L) a b i).derivative.eval (xVar0 k (L := L) ν)) = _
        rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map]
        unfold Fpoly0
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hcomp,
          Polynomial.derivative_add, Polynomial.derivative_mul,
          Polynomial.eval_add, Polynomial.eval_mul]
        rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.derivative_map]
        rfl
      rw [hi, ← heval, hq]
  have hD_zero : ∀ ν ∈ Tset, (D.map (algebraMap k B)).eval (xB ν) = 0 := by
    intro ν hν
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hν
    cases hτ : τ ν with
    | inl i => simp [hτ] at hν
    | inr u =>
      cases u
      have hmem : (D.map (algebraMap k (AmbRing0 k L j))).eval (xVar0 k (L := L) ν) ∈
          branchIdeal0 k L a b D hs τ := by
        refine Ideal.mem_iSup_of_mem ν ?_
        rw [hτ]
        exact Ideal.subset_span (by simp)
      have hq : π ((D.map (algebraMap k (AmbRing0 k L j))).eval (xVar0 k (L := L) ν)) = 0 :=
        hπ_ker _ hmem
      have hcomp : π.toRingHom.comp (algebraMap k (AmbRing0 k L j)) = algebraMap k B :=
        π.comp_algebraMap
      have heval : π ((D.map (algebraMap k (AmbRing0 k L j))).eval (xVar0 k (L := L) ν)) =
          (D.map (algebraMap k B)).eval (xB ν) := by
        change π.toRingHom ((D.map (algebraMap k (AmbRing0 k L j))).eval (xVar0 k (L := L) ν)) = _
        rw [← Polynomial.eval_map_apply, Polynomial.map_map, hcomp]
        rfl
      rw [← heval, hq]

  have ha_unit : ∀ ν : Fin j, IsUnit (((a (iOf ν)).map (algebraMap k B)).eval (xB ν)) := by
    intro ν
    obtain ⟨u, v, huv⟩ := hcop (iOf ν)
    have huvB : ((u.map (algebraMap k B)).eval (xB ν)) * (((a (iOf ν)).map (algebraMap k B)).eval (xB ν)) +
        ((v.map (algebraMap k B)).eval (xB ν)) * (((b (iOf ν)).map (algebraMap k B)).eval (xB ν)) = 1 := by
      have h := congrArg (fun p : k[X] => (p.map (algebraMap k B)).eval (xB ν)) huv
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul] using h
    have hb_eq : ((b (iOf ν)).map (algebraMap k B)).eval (xB ν) =
        -(((a (iOf ν)).map (algebraMap k B)).eval (xB ν) * WB.eval (xB ν)) :=
      eq_neg_of_add_eq_zero_right (hF_zero ν)
    rw [hb_eq] at huvB
    refine isUnit_iff_exists_inv.mpr ⟨(u.map (algebraMap k B)).eval (xB ν) -
      (v.map (algebraMap k B)).eval (xB ν) * WB.eval (xB ν), ?_⟩
    linear_combination huvB
  have hx_diff_unit : ∀ {ν μ : Fin j}, ν ≠ μ → IsUnit (xB ν - xB μ) := by
    intro ν μ hne
    have h := (isUnit_xVar0_sub k (L := L) hne).map π.toRingHom
    simpa [xB, map_sub] using h
  have hWB_val : ∀ ν : Fin j,
      WB.eval (xB ν) = -((b (iOf ν)).map (algebraMap k B)).eval (xB ν) *
        (↑(ha_unit ν).unit⁻¹ : B) := by
    intro ν
    have h2 : ((a (iOf ν)).map (algebraMap k B)).eval (xB ν) * WB.eval (xB ν) =
        -((b (iOf ν)).map (algebraMap k B)).eval (xB ν) := eq_neg_of_add_eq_zero_left (hF_zero ν)
    have hinv : (↑(ha_unit ν).unit⁻¹ : B) * ((a (iOf ν)).map (algebraMap k B)).eval (xB ν) = 1 :=
      Units.inv_mul (ha_unit ν).unit
    calc WB.eval (xB ν)
        = ((↑(ha_unit ν).unit⁻¹ : B) * ((a (iOf ν)).map (algebraMap k B)).eval (xB ν)) *
            WB.eval (xB ν) := by rw [hinv, one_mul]
      _ = (↑(ha_unit ν).unit⁻¹ : B) *
            (((a (iOf ν)).map (algebraMap k B)).eval (xB ν) * WB.eval (xB ν)) := by ring
      _ = -((b (iOf ν)).map (algebraMap k B)).eval (xB ν) * (↑(ha_unit ν).unit⁻¹ : B) := by
            rw [h2]; ring
  have hWB_deriv : ∀ ν ∈ Sset,
      WB.derivative.eval (xB ν) =
        -(((a (iOf ν)).derivative.map (algebraMap k B)).eval (xB ν) * WB.eval (xB ν) +
          ((b (iOf ν)).derivative.map (algebraMap k B)).eval (xB ν)) *
          (↑(ha_unit ν).unit⁻¹ : B) := by
    intro ν hν
    have h2 : ((a (iOf ν)).map (algebraMap k B)).eval (xB ν) * WB.derivative.eval (xB ν) =
        -(((a (iOf ν)).derivative.map (algebraMap k B)).eval (xB ν) * WB.eval (xB ν) +
          ((b (iOf ν)).derivative.map (algebraMap k B)).eval (xB ν)) := by
      linear_combination hFderiv_zero ν hν
    have hinv : (↑(ha_unit ν).unit⁻¹ : B) * ((a (iOf ν)).map (algebraMap k B)).eval (xB ν) = 1 :=
      Units.inv_mul (ha_unit ν).unit
    calc WB.derivative.eval (xB ν)
        = ((↑(ha_unit ν).unit⁻¹ : B) * ((a (iOf ν)).map (algebraMap k B)).eval (xB ν)) *
            WB.derivative.eval (xB ν) := by rw [hinv, one_mul]
      _ = (↑(ha_unit ν).unit⁻¹ : B) *
            (((a (iOf ν)).map (algebraMap k B)).eval (xB ν) * WB.derivative.eval (xB ν)) := by ring
      _ = -(((a (iOf ν)).derivative.map (algebraMap k B)).eval (xB ν) * WB.eval (xB ν) +
            ((b (iOf ν)).derivative.map (algebraMap k B)).eval (xB ν)) *
            (↑(ha_unit ν).unit⁻¹ : B) := by rw [h2]; ring

  let Pν : Fin j → B[X] := fun ν =>
    (∏ μ ∈ Sset.erase ν, (Polynomial.X - Polynomial.C (xB μ)) ^ 2) *
      (∏ μ ∈ Tset.erase ν, (Polynomial.X - Polynomial.C (xB μ)))
  have hPν_unit : ∀ ν : Fin j, IsUnit ((Pν ν).eval (xB ν)) := by
    intro ν
    have h1 : IsUnit (∏ μ ∈ Sset.erase ν, (xB ν - xB μ) ^ 2) :=
      Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
        (fun μ hμ => (hx_diff_unit (Finset.ne_of_mem_erase hμ).symm).pow 2)
    have h2 : IsUnit (∏ μ ∈ Tset.erase ν, (xB ν - xB μ)) :=
      Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
        (fun μ hμ => hx_diff_unit (Finset.ne_of_mem_erase hμ).symm)
    simpa [Pν, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h1.mul h2
  have hPν_eval_ne : ∀ {ν μ : Fin j}, ν ≠ μ → (Pν ν).eval (xB μ) = 0 := by
    intro ν μ hne
    have hmem : μ ∈ Sset ∪ Tset := by rw [hunion]; exact Finset.mem_univ μ
    rcases Finset.mem_union.mp hmem with hμS | hμT
    · have hme : μ ∈ Sset.erase ν := Finset.mem_erase.mpr ⟨hne.symm, hμS⟩
      have h0 : (∏ σ ∈ Sset.erase ν, (Polynomial.X - Polynomial.C (xB σ)) ^ 2).eval (xB μ) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hme (by simp)
      simp [Pν, h0]
    · have hme : μ ∈ Tset.erase ν := Finset.mem_erase.mpr ⟨hne.symm, hμT⟩
      have h0 : (∏ σ ∈ Tset.erase ν, (Polynomial.X - Polynomial.C (xB σ))).eval (xB μ) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hme (by simp)
      simp [Pν, h0]
  let Lpoly : B[X] :=
    ∑ ν : Fin j, Polynomial.C (WB.eval (xB ν) * (↑(hPν_unit ν).unit⁻¹ : B)) * Pν ν
  let Hadj : B[X] :=
    ∑ ν ∈ Sset, Polynomial.C ((WB.derivative.eval (xB ν) - Lpoly.derivative.eval (xB ν)) *
      (↑(hPν_unit ν).unit⁻¹ : B)) * (Polynomial.X - Polynomial.C (xB ν)) * Pν ν
  let Rint : B[X] := Lpoly + Hadj
  have hLpoly_eval : ∀ μ : Fin j, Lpoly.eval (xB μ) = WB.eval (xB μ) := by
    intro μ
    dsimp only [Lpoly]
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single μ]
    all_goals simp only [Polynomial.coe_evalRingHom]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C]
      have hinv : (↑(hPν_unit μ).unit⁻¹ : B) * (Pν μ).eval (xB μ) = 1 :=
        Units.inv_mul (hPν_unit μ).unit
      rw [mul_assoc, hinv, mul_one]
    · intro ν _ hνμ
      simp only [Polynomial.eval_mul, hPν_eval_ne hνμ, mul_zero]
    · intro h; exact (h (Finset.mem_univ μ)).elim
  have hHadj_eval : ∀ μ : Fin j, Hadj.eval (xB μ) = 0 := by
    intro μ
    dsimp only [Hadj]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_eq_zero fun ν _ => ?_
    simp only [Polynomial.coe_evalRingHom]
    by_cases hνμ : ν = μ
    · subst hνμ; simp
    · simp only [Polynomial.eval_mul, hPν_eval_ne hνμ, mul_zero]
  have hRint_eval : ∀ μ : Fin j, Rint.eval (xB μ) = WB.eval (xB μ) := by
    intro μ
    simp [Rint, hLpoly_eval μ, hHadj_eval μ]
  have hHadj_deriv : ∀ μ ∈ Sset, Hadj.derivative.eval (xB μ) =
      WB.derivative.eval (xB μ) - Lpoly.derivative.eval (xB μ) := by
    intro μ hμS
    dsimp only [Hadj]
    rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single μ]
    all_goals simp only [Polynomial.coe_evalRingHom]
    · simp only [Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, sub_self, mul_zero, zero_mul, add_zero, mul_one]
      have hinv : (↑(hPν_unit μ).unit⁻¹ : B) * (Pν μ).eval (xB μ) = 1 :=
        Units.inv_mul (hPν_unit μ).unit
      rw [mul_assoc, hinv, mul_one]
    · intro ν _ hνμ
      have hme : μ ∈ Sset.erase ν := Finset.mem_erase.mpr ⟨hνμ.symm, hμS⟩
      have hdvd : (Polynomial.X - Polynomial.C (xB μ)) ^ 2 ∣ Pν ν := by
        dsimp only [Pν]
        refine dvd_mul_of_dvd_left ?_ _
        rw [← Finset.mul_prod_erase _ _ hme]
        exact dvd_mul_right _ _
      obtain ⟨U, hU⟩ := hdvd
      let cν : B := (WB.derivative.eval (xB ν) - Lpoly.derivative.eval (xB ν)) *
        (↑(hPν_unit ν).unit⁻¹ : B)
      have hrew : Polynomial.C cν * (Polynomial.X - Polynomial.C (xB ν)) * Pν ν =
          (Polynomial.X - Polynomial.C (xB μ)) ^ 2 *
            (Polynomial.C cν * (Polynomial.X - Polynomial.C (xB ν)) * U) := by
        calc Polynomial.C cν * (Polynomial.X - Polynomial.C (xB ν)) * Pν ν
            = Polynomial.C cν * (Polynomial.X - Polynomial.C (xB ν)) *
                ((Polynomial.X - Polynomial.C (xB μ)) ^ 2 * U) := by rw [hU]
          _ = (Polynomial.X - Polynomial.C (xB μ)) ^ 2 *
                (Polynomial.C cν * (Polynomial.X - Polynomial.C (xB ν)) * U) := by ring
      change (Polynomial.C cν * (Polynomial.X - Polynomial.C (xB ν)) * Pν ν).derivative.eval (xB μ) = 0
      rw [hrew, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
      simp
    · intro h; exact (h hμS).elim
  have hRint_deriv : ∀ μ ∈ Sset, Rint.derivative.eval (xB μ) = WB.derivative.eval (xB μ) := by
    intro μ hμS
    simp [Rint, Polynomial.derivative_add, hHadj_deriv μ hμS]

  let dM : ℕ := 2 * Sset.card + Tset.card
  have hdM_le : dM ≤ L := by omega
  have hPν_deg : ∀ ν : Fin j, (Pν ν).natDegree ≤ dM - (if ν ∈ Sset then 2 else 1) := by
    intro ν
    have h1 : (∏ μ ∈ Sset.erase ν, (Polynomial.X - Polynomial.C (xB μ)) ^ 2).natDegree ≤
        2 * (Sset.erase ν).card := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ μ ∈ Sset.erase ν, ((Polynomial.X - Polynomial.C (xB μ)) ^ 2).natDegree
          ≤ ∑ _μ ∈ Sset.erase ν, 2 := by
            refine Finset.sum_le_sum fun μ _ => ?_
            have := Polynomial.natDegree_pow_le (p := Polynomial.X - Polynomial.C (xB μ)) (n := 2)
            have h1' := Polynomial.natDegree_X_sub_C_le (xB μ)
            omega
        _ = 2 * (Sset.erase ν).card := by simp [mul_comm]
    have h2 : (∏ μ ∈ Tset.erase ν, (Polynomial.X - Polynomial.C (xB μ))).natDegree ≤
        (Tset.erase ν).card := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ μ ∈ Tset.erase ν, (Polynomial.X - Polynomial.C (xB μ)).natDegree
          ≤ ∑ _μ ∈ Tset.erase ν, 1 := Finset.sum_le_sum (f := fun μ => (Polynomial.X - Polynomial.C (xB μ)).natDegree) fun μ _ => Polynomial.natDegree_X_sub_C_le (xB μ)
        _ = (Tset.erase ν).card := by simp
    have h3 : (Pν ν).natDegree ≤ 2 * (Sset.erase ν).card + (Tset.erase ν).card :=
      (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)
    by_cases hνS : ν ∈ Sset
    · have hνT : ν ∉ Tset := Finset.disjoint_left.mp hdisj hνS
      have hcS : (Sset.erase ν).card = Sset.card - 1 := Finset.card_erase_of_mem hνS
      have hcT : (Tset.erase ν).card = Tset.card := by rw [Finset.erase_eq_of_notMem hνT]
      have hSpos : 1 ≤ Sset.card := Finset.one_le_card.mpr ⟨ν, hνS⟩
      simp only [hνS, ite_true]
      omega
    · have hνT : ν ∈ Tset := by
        have hmem : ν ∈ Sset ∪ Tset := by rw [hunion]; exact Finset.mem_univ ν
        exact (Finset.mem_union.mp hmem).resolve_left hνS
      have hcS : (Sset.erase ν).card = Sset.card := by rw [Finset.erase_eq_of_notMem hνS]
      have hcT : (Tset.erase ν).card = Tset.card - 1 := Finset.card_erase_of_mem hνT
      have hTpos : 1 ≤ Tset.card := Finset.one_le_card.mpr ⟨ν, hνT⟩
      simp only [hνS, ite_false]
      omega
  have hRint_coeff_zero : ∀ d, L ≤ d → Rint.coeff d = 0 := by
    intro d hd
    have hL_zero : Lpoly.coeff d = 0 := by
      by_cases hj0 : j = 0
      · subst hj0; simp [Lpoly]
      have hlt : Lpoly.natDegree < d := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun ν _ => ?_⟩
        dsimp only [Function.comp_apply]
        have h1 := Polynomial.natDegree_C_mul_le (WB.eval (xB ν) * (↑(hPν_unit ν).unit⁻¹ : B)) (Pν ν)
        have h2 := hPν_deg ν
        by_cases hνS : ν ∈ Sset
        · have hSpos : 1 ≤ Sset.card := Finset.one_le_card.mpr ⟨ν, hνS⟩
          simp only [hνS, ite_true] at h2; omega
        · have hνT : ν ∈ Tset := by
            have hmem : ν ∈ Sset ∪ Tset := by rw [hunion]; exact Finset.mem_univ ν
            exact (Finset.mem_union.mp hmem).resolve_left hνS
          have hTpos : 1 ≤ Tset.card := Finset.one_le_card.mpr ⟨ν, hνT⟩
          simp only [hνS, ite_false] at h2; omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    have hH_zero : Hadj.coeff d = 0 := by
      by_cases hS0 : Sset = ∅
      · dsimp only [Hadj]; rw [hS0]; simp
      have hSpos : 1 ≤ Sset.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
      have hlt : Hadj.natDegree < d := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun ν hνS => ?_⟩
        dsimp only [Function.comp_apply]
        have h1 : (Polynomial.C ((WB.derivative.eval (xB ν) - Lpoly.derivative.eval (xB ν)) *
            (↑(hPν_unit ν).unit⁻¹ : B)) * (Polynomial.X - Polynomial.C (xB ν))).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
        have h2 := hPν_deg ν
        simp only [hνS, ite_true] at h2
        have h3 := Polynomial.natDegree_mul_le
          (p := Polynomial.C ((WB.derivative.eval (xB ν) - Lpoly.derivative.eval (xB ν)) *
            (↑(hPν_unit ν).unit⁻¹ : B)) * (Polynomial.X - Polynomial.C (xB ν)))
          (q := Pν ν)
        omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    simp [Rint, hL_zero, hH_zero]

  let M : B[X] :=
    (∏ ν ∈ Sset, (Polynomial.X - Polynomial.C (xB ν)) ^ 2) *
      (∏ ν ∈ Tset, (Polynomial.X - Polynomial.C (xB ν)))
  have hM_monic : M.Monic := by
    refine (Polynomial.monic_prod_of_monic Sset _ fun ν _ =>
      (Polynomial.monic_X_sub_C (xB ν)).pow 2).mul
      (Polynomial.monic_prod_of_monic Tset _ fun ν _ => Polynomial.monic_X_sub_C (xB ν))
  have hM_deg : M.natDegree = dM := by
    have hM1_mon : (∏ ν ∈ Sset, (Polynomial.X - Polynomial.C (xB ν)) ^ 2).Monic :=
      Polynomial.monic_prod_of_monic Sset _ fun ν _ => (Polynomial.monic_X_sub_C (xB ν)).pow 2
    have hM2_mon : (∏ ν ∈ Tset, (Polynomial.X - Polynomial.C (xB ν))).Monic :=
      Polynomial.monic_prod_of_monic Tset _ fun ν _ => Polynomial.monic_X_sub_C (xB ν)
    have hne : (∏ ν ∈ Sset, (Polynomial.X - Polynomial.C (xB ν)) ^ 2).leadingCoeff *
        (∏ ν ∈ Tset, (Polynomial.X - Polynomial.C (xB ν))).leadingCoeff ≠ 0 := by
      rw [hM1_mon.leadingCoeff, hM2_mon.leadingCoeff, mul_one]; exact one_ne_zero
    rw [Polynomial.natDegree_mul' hne]
    rw [natDegree_prod_of_monic_nontrivial Sset _ (fun ν _ => (Polynomial.monic_X_sub_C _).pow 2)]
    rw [natDegree_prod_of_monic_nontrivial Tset _ (fun ν _ => Polynomial.monic_X_sub_C _)]
    have hS : ∑ ν ∈ Sset, ((Polynomial.X - Polynomial.C (xB ν)) ^ 2).natDegree = 2 * Sset.card := by
      have hterm : ∀ ν ∈ Sset, ((Polynomial.X - Polynomial.C (xB ν)) ^ 2).natDegree = 2 := by
        intro ν _
        rw [(Polynomial.monic_X_sub_C (xB ν)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hT : ∑ ν ∈ Tset, (Polynomial.X - Polynomial.C (xB ν)).natDegree = Tset.card := by
      have hterm : ∀ ν ∈ Tset, (Polynomial.X - Polynomial.C (xB ν)).natDegree = 1 := fun ν _ =>
        Polynomial.natDegree_X_sub_C (xB ν)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hS, hT]
  have hM_dvd : M ∣ (WB - Rint) := by
    have hS_dvd : (∏ ν ∈ Sset, (Polynomial.X - Polynomial.C (xB ν)) ^ 2) ∣ (WB - Rint) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro ν _ μ _ hne
        exact ((isCoprime_X_sub_C_of_isUnit_sub (hx_diff_unit hne)).pow_left).pow_right
      · intro ν hνS
        refine sq_X_sub_C_dvd_of_eval_and_deriv ?_ ?_
        · simp [hRint_eval ν]
        · simp [Polynomial.derivative_sub, hRint_deriv ν hνS]
    have hT_dvd : (∏ ν ∈ Tset, (Polynomial.X - Polynomial.C (xB ν))) ∣ (WB - Rint) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro ν _ μ _ hne
        exact isCoprime_X_sub_C_of_isUnit_sub (hx_diff_unit hne)
      · intro ν _
        exact Polynomial.dvd_iff_isRoot.mpr (by simp [hRint_eval ν])
    have hcop_ST : IsCoprime (∏ ν ∈ Sset, (Polynomial.X - Polynomial.C (xB ν)) ^ 2)
        (∏ ν ∈ Tset, (Polynomial.X - Polynomial.C (xB ν))) := by
      refine IsCoprime.prod_left fun ν hνS => IsCoprime.prod_right fun μ hμT => ?_
      have hne : ν ≠ μ := fun h => Finset.disjoint_left.mp hdisj hνS (h ▸ hμT)
      exact (isCoprime_X_sub_C_of_isUnit_sub (hx_diff_unit hne)).pow_left
    exact hcop_ST.mul_dvd hS_dvd hT_dvd
  obtain ⟨Q, hQ_eq⟩ := hM_dvd
  have hWB_eq : WB = Rint + M * Q := eq_add_of_sub_eq' hQ_eq
  have hWB_coeff_zero : ∀ d, L ≤ d → WB.coeff d = 0 := by
    intro d hd
    dsimp only [WB, Wpoly0]
    rw [Polynomial.map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [Polynomial.map_monomial, Polynomial.coeff_monomial]
    have : ℓ.1 ≠ d := by omega
    simp [this]
  let nFree : ℕ := L - dM
  have hQ_coeff_zero : ∀ d, nFree ≤ d → Q.coeff d = 0 := by
    intro d hd
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    have hMQ_deg : (M * Q).natDegree = dM + Q.natDegree := by
      have hne : M.leadingCoeff * Q.leadingCoeff ≠ 0 := by
        rw [hM_monic.leadingCoeff, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
      rw [Polynomial.natDegree_mul' hne, hM_deg]
    have hMQ_lt : (M * Q).natDegree < L := by
      by_contra hge
      push Not at hge
      have hge' : L ≤ (WB - Rint).natDegree := hQ_eq ▸ hge
      have hcoeff : (M * Q).coeff (M * Q).natDegree = 0 := by
        rw [← hQ_eq, Polynomial.coeff_sub, hWB_coeff_zero _ hge', hRint_coeff_zero _ hge', sub_self]
      have hne : (M * Q).leadingCoeff ≠ 0 := by
        refine Polynomial.leadingCoeff_ne_zero.mpr fun h0 => ?_
        have hlc : M.leadingCoeff * Q.leadingCoeff = 0 := by
          have := congrArg Polynomial.leadingCoeff h0
          rw [Polynomial.leadingCoeff_mul' (by
            rw [hM_monic.leadingCoeff, one_mul]
            exact Polynomial.leadingCoeff_ne_zero.mpr hQ0)] at this
          simpa using this
        rw [hM_monic.leadingCoeff, one_mul] at hlc
        exact Polynomial.leadingCoeff_ne_zero.mpr hQ0 hlc
      exact hne hcoeff
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

  let Pbase := MvPolynomial ({ν : Fin j // ν ∈ Sset} ⊕ Fin nFree) k
  let evBase : Pbase →ₐ[k] B :=
    MvPolynomial.aeval (Sum.elim (fun p => xB p.1) (fun m => Q.coeff m.1))
  let A0 : Subring B := evBase.toRingHom.range
  have hdim_Pbase : ringKrullDim Pbase = (L - j : ℕ) := by
    change ringKrullDim (MvPolynomial ({ν : Fin j // ν ∈ Sset} ⊕ Fin nFree) k) = (L - j : ℕ)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add]
    have hcard : Nat.card ({ν : Fin j // ν ∈ Sset} ⊕ Fin nFree) = L - j := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
      omega
    rw [hcard]
  have hdim_A0 : ringKrullDim A0 ≤ (L - j : ℕ) := by
    rw [← hdim_Pbase]
    exact ringKrullDim_le_of_surjective evBase.toRingHom.rangeRestrict
      evBase.toRingHom.rangeRestrict_surjective

  let A1 : Subalgebra A0 B := Algebra.adjoin A0 (Set.range fun p : {ν : Fin j // ν ∈ Tset} => xB p.1)
  have hA0_has_k : ∀ c : k, algebraMap k B c ∈ A0 := fun c =>
    ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ c⟩
  have hA1_integral : Algebra.IsIntegral A0 A1 := by
    constructor
    intro ⟨y, hy⟩
    have hintB : IsIntegral A0 y := by
      refine Algebra.adjoin_induction (p := fun z _ => IsIntegral A0 z) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨⟨ν, hνT⟩, rfl⟩
        let Dmon : k[X] := Polynomial.C (D.leadingCoeff⁻¹) * D
        have hDmon_monic : Dmon.Monic := by
          dsimp only [Dmon]
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
          exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hD)
        have hDmon_eval : (Dmon.map (algebraMap k B)).eval (xB ν) = 0 := by
          simp [Dmon, hD_zero ν hνT]
        let kToA0 : k →+* A0 :=
          { toFun := fun c => ⟨algebraMap k B c, hA0_has_k c⟩
            map_one' := Subtype.ext (map_one _)
            map_mul' := fun x y => Subtype.ext (map_mul _ x y)
            map_zero' := Subtype.ext (map_zero _)
            map_add' := fun x y => Subtype.ext (map_add _ x y) }
        refine ⟨Dmon.map kToA0, hDmon_monic.map kToA0, ?_⟩
        have hcomp : (algebraMap A0 B).comp kToA0 = algebraMap k B := by ext c; rfl
        rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]; exact hDmon_eval
      · intro r; exact isIntegral_algebraMap
      · intro _ _ _ _ hx hz; exact hx.add hz
      · intro _ _ _ _ hx hz; exact hx.mul hz
    obtain ⟨p, hp_mon, hp_eval⟩ := hintB
    refine ⟨p, hp_mon, ?_⟩
    apply Subtype.ext
    have hval : ((Polynomial.eval₂ (algebraMap A0 A1) ⟨y, hy⟩ p : A1) : B) =
        Polynomial.eval₂ (algebraMap A0 B) y p := by
      exact Polynomial.hom_eval₂ p (algebraMap A0 A1) A1.val.toRingHom ⟨y, hy⟩
    rw [hval, hp_eval]; rfl
  have hA0_to_A1_inj : Function.Injective (algebraMap A0 A1) := fun x y hxy =>
    Subtype.ext (congrArg (fun z : A1 => (z : B)) hxy)
  have hdim_A1 : ringKrullDim A1 ≤ (L - j : ℕ) :=
    (ringKrullDim_le_of_isIntegral (algebraMap A0 A1) hA1_integral.1).trans hdim_A0
  have hk_in_A1 : ∀ c : k, algebraMap k B c ∈ A1 := fun c =>
    A1.algebraMap_mem ⟨algebraMap k B c, hA0_has_k c⟩
  have hx_in_A1 : ∀ ν : Fin j, xB ν ∈ A1 := by
    intro ν
    have hmem : ν ∈ Sset ∪ Tset := by rw [hunion]; exact Finset.mem_univ ν
    rcases Finset.mem_union.mp hmem with hνS | hνT
    · exact A1.algebraMap_mem ⟨xB ν, ⟨MvPolynomial.X (Sum.inl ⟨ν, hνS⟩), MvPolynomial.aeval_X _ _⟩⟩
    · exact Algebra.subset_adjoin ⟨⟨ν, hνT⟩, rfl⟩
  have hQ_in_A1 : ∀ d : ℕ, Q.coeff d ∈ A1 := by
    intro d
    by_cases hd : d < nFree
    · exact A1.algebraMap_mem ⟨Q.coeff d, ⟨MvPolynomial.X (Sum.inr ⟨d, hd⟩), MvPolynomial.aeval_X _ _⟩⟩
    · rw [hQ_coeff_zero d (by omega)]; exact A1.zero_mem
  let kToA1 : k →+* A1 :=
    { toFun := fun c => ⟨algebraMap k B c, hk_in_A1 c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  let xA1 : Fin j → A1 := fun ν => ⟨xB ν, hx_in_A1 ν⟩
  let gDiag : A1 := ∏ p ∈ diagPairs j, (xA1 p.1 - xA1 p.2)
  let gA : A1 := ∏ ν : Fin j, ((a (iOf ν)).map kToA1).eval (xA1 ν)
  let gUnit : A1 := gDiag * gA
  have hgDiag_val : (gDiag : B) = ∏ p ∈ diagPairs j, (xB p.1 - xB p.2) := by
    simp [gDiag, xA1]
  have hgA_val : (gA : B) = ∏ ν : Fin j, ((a (iOf ν)).map (algebraMap k B)).eval (xB ν) := by
    have hcomp : A1.val.toRingHom.comp kToA1 = algebraMap k B := by ext c; rfl
    change A1.val.toRingHom gA = _
    dsimp only [gA]
    rw [map_prod]
    refine Finset.prod_congr rfl fun ν _ => ?_
    rw [← Polynomial.eval_map_apply, Polynomial.map_map, hcomp]
    rfl
  have hgUnit_isUnit : IsUnit (A1.val.toRingHom gUnit) := by
    have h1 : IsUnit (gDiag : B) := by
      rw [hgDiag_val]
      refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun p hp => ?_
      exact hx_diff_unit (Finset.mem_filter.mp hp).2
    have h2 : IsUnit (gA : B) := by
      rw [hgA_val]
      exact Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun ν _ => ha_unit ν
    change IsUnit ((gDiag : B) * (gA : B))
    exact h1.mul h2

  let φ : Localization.Away gUnit →+* B := IsLocalization.Away.lift gUnit hgUnit_isUnit
  let φRange : Subring B :=
    { carrier := Set.range φ
      mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul φ x y⟩
      one_mem' := ⟨1, map_one φ⟩
      , add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add φ x y⟩
      zero_mem' := ⟨0, map_zero φ⟩
      neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, map_neg φ x⟩ }
  have hφ_mem_of_A1 : ∀ x : A1, (x : B) ∈ φRange := fun x =>
    ⟨algebraMap A1 (Localization.Away gUnit) x, IsLocalization.Away.lift_eq (x := gUnit) hgUnit_isUnit x⟩
  have hφ_unit_inv : ∀ (u : A1) (hu : IsUnit (u : B)), u ∣ gUnit → (↑hu.unit⁻¹ : B) ∈ φRange := by
    intro u hu ⟨c, hc⟩
    have hg_inv_mem : (↑hgUnit_isUnit.unit⁻¹ : B) ∈ φRange := by
      refine ⟨IsLocalization.Away.invSelf gUnit, ?_⟩
      have hmul : φ (IsLocalization.Away.invSelf gUnit) * (gUnit : B) = 1 := by
        have h1 : IsLocalization.Away.invSelf gUnit * algebraMap A1 (Localization.Away gUnit) gUnit = 1 := by
          rw [mul_comm]
          exact IsLocalization.Away.mul_invSelf (S := Localization.Away gUnit) gUnit
        have h2 := congrArg φ h1
        rw [map_mul, map_one] at h2
        have h3 : φ (algebraMap A1 (Localization.Away gUnit) gUnit) = (gUnit : B) :=
          IsLocalization.Away.lift_eq (x := gUnit) hgUnit_isUnit gUnit
        rwa [h3] at h2
      have hg_mul_inv : (gUnit : B) * (↑hgUnit_isUnit.unit⁻¹ : B) = 1 :=
        Units.mul_inv hgUnit_isUnit.unit
      calc φ (IsLocalization.Away.invSelf gUnit)
          = φ (IsLocalization.Away.invSelf gUnit) * ((gUnit : B) * (↑hgUnit_isUnit.unit⁻¹ : B)) := by
              rw [hg_mul_inv, mul_one]
        _ = (φ (IsLocalization.Away.invSelf gUnit) * (gUnit : B)) * (↑hgUnit_isUnit.unit⁻¹ : B) := by ring
        _ = (↑hgUnit_isUnit.unit⁻¹ : B) := by rw [hmul, one_mul]
    have hceq : (↑hu.unit⁻¹ : B) = (c : B) * (↑hgUnit_isUnit.unit⁻¹ : B) := by
      have hgval : (gUnit : B) = (u : B) * (c : B) := congrArg Subtype.val hc
      have hg_mul_inv : (gUnit : B) * (↑hgUnit_isUnit.unit⁻¹ : B) = 1 :=
        Units.mul_inv hgUnit_isUnit.unit
      have hu_inv_mul : (↑hu.unit⁻¹ : B) * (u : B) = 1 := Units.inv_mul hu.unit
      calc (↑hu.unit⁻¹ : B)
          = (↑hu.unit⁻¹ : B) * ((gUnit : B) * (↑hgUnit_isUnit.unit⁻¹ : B)) := by
              rw [hg_mul_inv, mul_one]
        _ = ((↑hu.unit⁻¹ : B) * (u : B)) * (c : B) * (↑hgUnit_isUnit.unit⁻¹ : B) := by
              rw [hgval]; ring
        _ = (c : B) * (↑hgUnit_isUnit.unit⁻¹ : B) := by rw [hu_inv_mul, one_mul]
    rw [hceq]
    exact φRange.mul_mem (hφ_mem_of_A1 c) hg_inv_mem
  have hk_in_φ : ∀ c : k, algebraMap k B c ∈ φRange := fun c =>
    hφ_mem_of_A1 ⟨algebraMap k B c, hk_in_A1 c⟩
  have hx_in_φ : ∀ ν : Fin j, xB ν ∈ φRange := fun ν => hφ_mem_of_A1 (xA1 ν)
  have hQ_in_φ : ∀ d : ℕ, Q.coeff d ∈ φRange := fun d => hφ_mem_of_A1 ⟨Q.coeff d, hQ_in_A1 d⟩
  have hpoly_in_φ : ∀ p : k[X], ∀ ν : Fin j, ((p.map (algebraMap k B)).eval (xB ν)) ∈ φRange := by
    intro p ν
    rw [Polynomial.eval_eq_sum_range]
    refine φRange.sum_mem fun d _ => ?_
    rw [Polynomial.coeff_map]
    exact φRange.mul_mem (hk_in_φ (p.coeff d)) (φRange.pow_mem (hx_in_φ ν) d)
  have ha_inv_in_φ : ∀ ν : Fin j, (↑(ha_unit ν).unit⁻¹ : B) ∈ φRange := by
    intro ν
    have hdvd : ((a (iOf ν)).map kToA1).eval (xA1 ν) ∣ gUnit := by
      refine dvd_mul_of_dvd_right ?_ gDiag
      dsimp only [gA]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ν)]
      exact dvd_mul_right _ _
    have hval : ((((a (iOf ν)).map kToA1).eval (xA1 ν) : A1) : B) =
        ((a (iOf ν)).map (algebraMap k B)).eval (xB ν) := by
      have hcomp : A1.val.toRingHom.comp kToA1 = algebraMap k B := by ext c; rfl
      change A1.val.toRingHom (((a (iOf ν)).map kToA1).eval (xA1 ν)) = _
      rw [← Polynomial.eval_map_apply, Polynomial.map_map, hcomp]
      rfl
    have hu' : IsUnit ((((a (iOf ν)).map kToA1).eval (xA1 ν) : A1) : B) := hval ▸ ha_unit ν
    have hmem := hφ_unit_inv _ hu' hdvd
    have heq' : (↑hu'.unit⁻¹ : B) = (↑(ha_unit ν).unit⁻¹ : B) := by
      have h1 : (↑(ha_unit ν).unit⁻¹ : B) * ((((a (iOf ν)).map kToA1).eval (xA1 ν) : A1) : B) = 1 := by
        rw [hval]; exact Units.inv_mul (ha_unit ν).unit
      calc (↑hu'.unit⁻¹ : B)
          = ((↑(ha_unit ν).unit⁻¹ : B) * ((((a (iOf ν)).map kToA1).eval (xA1 ν) : A1) : B)) *
              (↑hu'.unit⁻¹ : B) := by rw [h1, one_mul]
        _ = (↑(ha_unit ν).unit⁻¹ : B) * (((((a (iOf ν)).map kToA1).eval (xA1 ν) : A1) : B) *
              (↑hu'.unit⁻¹ : B)) := by ring
        _ = (↑(ha_unit ν).unit⁻¹ : B) := by
              have h2 : ((((a (iOf ν)).map kToA1).eval (xA1 ν) : A1) : B) * (↑hu'.unit⁻¹ : B) = 1 :=
                Units.mul_inv hu'.unit
              rw [h2, mul_one]
    rwa [← heq']
  have hdiff_inv_in_φ : ∀ {ν μ : Fin j} (hne : ν ≠ μ), (↑(hx_diff_unit hne).unit⁻¹ : B) ∈ φRange := by
    intro ν μ hne
    have hmem_pair : (ν, μ) ∈ diagPairs j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hdvd : (xA1 ν - xA1 μ) ∣ gUnit := by
      refine dvd_mul_of_dvd_left ?_ gA
      dsimp only [gDiag]
      rw [← Finset.mul_prod_erase _ _ hmem_pair]
      exact dvd_mul_right _ _
    exact hφ_unit_inv (xA1 ν - xA1 μ) (hx_diff_unit hne) hdvd
  have hPν_inv_in_φ : ∀ ν : Fin j, (↑(hPν_unit ν).unit⁻¹ : B) ∈ φRange := by
    intro ν
    let invS : B := ∏ μ ∈ (Sset.erase ν).attach,
      (↑(hx_diff_unit (Finset.ne_of_mem_erase μ.2).symm).unit⁻¹ : B) ^ 2
    let invT : B := ∏ μ ∈ (Tset.erase ν).attach,
      (↑(hx_diff_unit (Finset.ne_of_mem_erase μ.2).symm).unit⁻¹ : B)
    have hmul : (invS * invT) * (Pν ν).eval (xB ν) = 1 := by
      have hS1 : invS * (∏ μ ∈ Sset.erase ν, (xB ν - xB μ) ^ 2) = 1 := by
        dsimp only [invS]
        rw [← Finset.prod_attach (Sset.erase ν) (fun μ => (xB ν - xB μ) ^ 2),
          ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun μ _ => ?_
        have h1 : (↑(hx_diff_unit (Finset.ne_of_mem_erase μ.2).symm).unit⁻¹ : B) * (xB ν - xB ↑μ) = 1 :=
          Units.inv_mul (hx_diff_unit (Finset.ne_of_mem_erase μ.2).symm).unit
        rw [← mul_pow, h1, one_pow]
      have hT1 : invT * (∏ μ ∈ Tset.erase ν, (xB ν - xB μ)) = 1 := by
        dsimp only [invT]
        rw [← Finset.prod_attach (Tset.erase ν) (fun μ => xB ν - xB μ),
          ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun μ _ => Units.inv_mul _
      have hPval : (Pν ν).eval (xB ν) =
          (∏ μ ∈ Sset.erase ν, (xB ν - xB μ) ^ 2) * (∏ μ ∈ Tset.erase ν, (xB ν - xB μ)) := by
        simp [Pν, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [hPval]
      calc (invS * invT) * ((∏ μ ∈ Sset.erase ν, (xB ν - xB μ) ^ 2) *
              (∏ μ ∈ Tset.erase ν, (xB ν - xB μ)))
          = (invS * ∏ μ ∈ Sset.erase ν, (xB ν - xB μ) ^ 2) *
              (invT * ∏ μ ∈ Tset.erase ν, (xB ν - xB μ)) := by ring
        _ = 1 := by rw [hS1, hT1, mul_one]
    have heq : (↑(hPν_unit ν).unit⁻¹ : B) = invS * invT := by
      calc (↑(hPν_unit ν).unit⁻¹ : B)
          = (invS * invT) * ((Pν ν).eval (xB ν) * (↑(hPν_unit ν).unit⁻¹ : B)) := by
              rw [← mul_assoc, hmul, one_mul]
        _ = invS * invT := by
              have h1 : (Pν ν).eval (xB ν) * (↑(hPν_unit ν).unit⁻¹ : B) = 1 :=
                Units.mul_inv (hPν_unit ν).unit
              rw [h1, mul_one]
    rw [heq]
    refine φRange.mul_mem ?_ ?_
    · exact φRange.prod_mem fun μ _ => φRange.pow_mem (hdiff_inv_in_φ (Finset.ne_of_mem_erase μ.2).symm) 2
    · exact φRange.prod_mem fun μ _ => hdiff_inv_in_φ (Finset.ne_of_mem_erase μ.2).symm
  have hpoly_coeff_in_φ_add : ∀ {p q : B[X]}, (∀ d, p.coeff d ∈ φRange) →
      (∀ d, q.coeff d ∈ φRange) → ∀ d, (p + q).coeff d ∈ φRange := fun hp hq d => by
    rw [Polynomial.coeff_add]; exact φRange.add_mem (hp d) (hq d)
  have hpoly_coeff_in_φ_mul : ∀ {p q : B[X]}, (∀ d, p.coeff d ∈ φRange) →
      (∀ d, q.coeff d ∈ φRange) → ∀ d, (p * q).coeff d ∈ φRange := fun hp hq d => by
    rw [Polynomial.coeff_mul]
    exact φRange.sum_mem fun x _ => φRange.mul_mem (hp x.1) (hq x.2)
  have hpoly_coeff_in_φ_C : ∀ {c : B}, c ∈ φRange → ∀ d, (Polynomial.C c).coeff d ∈ φRange := by
    intro c hc d
    rw [Polynomial.coeff_C]
    split_ifs <;> [exact hc; exact φRange.zero_mem]
  have hpoly_coeff_in_φ_Xsub : ∀ ν : Fin j, ∀ d, (Polynomial.X - Polynomial.C (xB ν)).coeff d ∈ φRange := by
    intro ν d
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine φRange.sub_mem ?_ ?_
    · split_ifs <;> [exact φRange.one_mem; exact φRange.zero_mem]
    · split_ifs <;> [exact hx_in_φ ν; exact φRange.zero_mem]
  have hpoly_coeff_in_φ_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → B[X]),
      (∀ i ∈ s, ∀ d, (f i).coeff d ∈ φRange) → ∀ d, (∏ i ∈ s, f i).coeff d ∈ φRange := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty =>
      intro d; rw [Finset.prod_empty, Polynomial.coeff_one]
      split_ifs <;> [exact φRange.one_mem; exact φRange.zero_mem]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact hpoly_coeff_in_φ_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hpoly_coeff_in_φ_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → B[X]),
      (∀ i ∈ s, ∀ d, (f i).coeff d ∈ φRange) → ∀ d, (∑ i ∈ s, f i).coeff d ∈ φRange := by
    intro ι s f hf d
    rw [← Polynomial.lcoeff_apply, map_sum]
    exact φRange.sum_mem fun i hi => hf i hi d
  have hPν_coeff_in_φ : ∀ ν : Fin j, ∀ d, (Pν ν).coeff d ∈ φRange := fun ν =>
    hpoly_coeff_in_φ_mul
      (hpoly_coeff_in_φ_prod (Sset.erase ν) (fun μ => (Polynomial.X - Polynomial.C (xB μ)) ^ 2) fun μ _ => by
        rw [sq]; exact hpoly_coeff_in_φ_mul (hpoly_coeff_in_φ_Xsub μ) (hpoly_coeff_in_φ_Xsub μ))
      (hpoly_coeff_in_φ_prod (Tset.erase ν) (fun μ => Polynomial.X - Polynomial.C (xB μ)) fun μ _ =>
        hpoly_coeff_in_φ_Xsub μ)
  have hM_coeff_in_φ : ∀ d, M.coeff d ∈ φRange :=
    hpoly_coeff_in_φ_mul
      (hpoly_coeff_in_φ_prod Sset (fun μ => (Polynomial.X - Polynomial.C (xB μ)) ^ 2) fun μ _ => by
        rw [sq]; exact hpoly_coeff_in_φ_mul (hpoly_coeff_in_φ_Xsub μ) (hpoly_coeff_in_φ_Xsub μ))
      (hpoly_coeff_in_φ_prod Tset (fun μ => Polynomial.X - Polynomial.C (xB μ)) fun μ _ =>
        hpoly_coeff_in_φ_Xsub μ)
  have hWB_val_in_φ : ∀ ν : Fin j, WB.eval (xB ν) ∈ φRange := fun ν => by
    rw [hWB_val ν]
    exact φRange.mul_mem (φRange.neg_mem (hpoly_in_φ (b (iOf ν)) ν)) (ha_inv_in_φ ν)
  have hWB_deriv_in_φ : ∀ ν ∈ Sset, WB.derivative.eval (xB ν) ∈ φRange := fun ν hνS => by
    rw [hWB_deriv ν hνS]
    exact φRange.mul_mem
      (φRange.neg_mem (φRange.add_mem
        (φRange.mul_mem (hpoly_in_φ (a (iOf ν)).derivative ν) (hWB_val_in_φ ν))
        (hpoly_in_φ (b (iOf ν)).derivative ν)))
      (ha_inv_in_φ ν)
  have hLpoly_coeff_in_φ : ∀ d, Lpoly.coeff d ∈ φRange :=
    hpoly_coeff_in_φ_sum _ _ fun ν _ =>
      hpoly_coeff_in_φ_mul (hpoly_coeff_in_φ_C (φRange.mul_mem (hWB_val_in_φ ν) (hPν_inv_in_φ ν)))
        (hPν_coeff_in_φ ν)
  have hLpoly_deriv_in_φ : ∀ ν : Fin j, Lpoly.derivative.eval (xB ν) ∈ φRange := by
    intro ν
    have hcoeff_d : ∀ d, Lpoly.derivative.coeff d ∈ φRange := fun d => by
      rw [Polynomial.coeff_derivative]
      exact φRange.mul_mem (hLpoly_coeff_in_φ (d + 1)) (φRange.add_mem (natCast_mem φRange d) φRange.one_mem)
    rw [Polynomial.eval_eq_sum_range]
    exact φRange.sum_mem fun d _ =>
      φRange.mul_mem (hcoeff_d d) (φRange.pow_mem (hx_in_φ ν) d)
  have hHadj_coeff_in_φ : ∀ d, Hadj.coeff d ∈ φRange :=
    hpoly_coeff_in_φ_sum _ _ fun ν hνS =>
      hpoly_coeff_in_φ_mul
        (hpoly_coeff_in_φ_mul
          (hpoly_coeff_in_φ_C (φRange.mul_mem
            (φRange.sub_mem (hWB_deriv_in_φ ν hνS) (hLpoly_deriv_in_φ ν)) (hPν_inv_in_φ ν)))
          (hpoly_coeff_in_φ_Xsub ν))
        (hPν_coeff_in_φ ν)
  have hWB_coeff_in_φ : ∀ d, WB.coeff d ∈ φRange := by
    rw [hWB_eq]
    exact hpoly_coeff_in_φ_add
      (hpoly_coeff_in_φ_add hLpoly_coeff_in_φ hHadj_coeff_in_φ)
      (hpoly_coeff_in_φ_mul hM_coeff_in_φ hQ_in_φ)
  have hw_in_φ : ∀ ℓ : Fin L, wB ℓ ∈ φRange := by
    intro ℓ
    have heq : WB.coeff ℓ.1 = wB ℓ := by
      dsimp only [WB, Wpoly0]
      rw [Polynomial.map_sum, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single ℓ]
      all_goals simp only [Polynomial.lcoeff_apply]
      · simp [wB]
      · intro m _ hm
        rw [Polynomial.map_monomial, Polynomial.coeff_monomial]
        have : m.1 ≠ ℓ.1 := fun h => hm (Fin.ext h)
        simp [this]
      · intro h; exact (h (Finset.mem_univ ℓ)).elim
    rw [← heq]
    exact hWB_coeff_in_φ ℓ.1

  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := hπ_surj y
    change π z ∈ φRange
    have hp_all : ∀ p : AmbPoly0 k L j, π (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) p) ∈ φRange := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hc : π (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (MvPolynomial.C c)) =
            algebraMap k B c := π.commutes c
        rw [hc]; exact hk_in_φ c
      | add p q hp hq => rw [map_add, map_add]; exact φRange.add_mem hp hq
      | mul_X p idx hp =>
        rw [map_mul, map_mul]
        refine φRange.mul_mem hp ?_
        rcases idx with ℓ | ν
        · exact hw_in_φ ℓ
        · exact hx_in_φ ν
    obtain ⟨⟨p, ⟨_, ⟨n, rfl⟩⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (diagProd0 k L j)) z
    have hp_mem := hp_all p
    have hdiag_inv : IsUnit (π (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (diagProd0 k L j))) :=
      (IsLocalization.Away.algebraMap_isUnit (diagProd0 k L j)).map π.toRingHom
    have hdiag_val : (gDiag : B) = π (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (diagProd0 k L j)) := by
      rw [hgDiag_val]
      simp [diagProd0, xB, xVar0, map_prod, map_sub]
    have hdiag_inv_mem : (↑hdiag_inv.unit⁻¹ : B) ∈ φRange := by
      have hu' : IsUnit (gDiag : B) := hdiag_val.symm ▸ hdiag_inv
      have hmem := hφ_unit_inv gDiag hu' (dvd_mul_right gDiag gA)
      have heq : (↑hu'.unit⁻¹ : B) = (↑hdiag_inv.unit⁻¹ : B) := by
        have h1 : (↑hdiag_inv.unit⁻¹ : B) * (gDiag : B) = 1 := by
          rw [hdiag_val]; exact Units.inv_mul hdiag_inv.unit
        calc (↑hu'.unit⁻¹ : B)
            = ((↑hdiag_inv.unit⁻¹ : B) * (gDiag : B)) * (↑hu'.unit⁻¹ : B) := by rw [h1, one_mul]
          _ = (↑hdiag_inv.unit⁻¹ : B) * ((gDiag : B) * (↑hu'.unit⁻¹ : B)) := by ring
          _ = (↑hdiag_inv.unit⁻¹ : B) := by
                have h2 : (gDiag : B) * (↑hu'.unit⁻¹ : B) = 1 := Units.mul_inv hu'.unit
                rw [h2, mul_one]
      rwa [← heq]
    have hz_eq : π z = π (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) p) *
        (↑hdiag_inv.unit⁻¹ : B) ^ n := by
      have hπz : π z * (π (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (diagProd0 k L j))) ^ n =
          π (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) p) := by
        have h := congrArg π hz
        simpa [map_mul, map_pow] using h
      have hmul_inv : π (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (diagProd0 k L j)) *
          (↑hdiag_inv.unit⁻¹ : B) = 1 := Units.mul_inv hdiag_inv.unit
      calc π z
          = π z * ((π (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (diagProd0 k L j))) ^ n *
              (↑hdiag_inv.unit⁻¹ : B) ^ n) := by
                rw [← mul_pow, hmul_inv, one_pow, mul_one]
        _ = (π z * (π (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (diagProd0 k L j))) ^ n) *
              (↑hdiag_inv.unit⁻¹ : B) ^ n := by ring
        _ = π (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) p) * (↑hdiag_inv.unit⁻¹ : B) ^ n := by
              rw [hπz]
    rw [hz_eq]
    exact φRange.mul_mem hp_mem (φRange.pow_mem hdiag_inv_mem n)
  exact (ringKrullDim_le_of_surjective φ hφ_surj).trans
    ((ringKrullDim_localization_away_le gUnit).trans hdim_A1)



set_option synthInstance.maxHeartbeats 200000 in
theorem dim_branchIdeal0_le {L j s : ℕ} (hjL : 2 * j ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0)
    (τ : Fin j → Fin s ⊕ Unit) :
    ringKrullDim (AmbRing0 k L j ⧸ branchIdeal0 k L a b D hs τ) ≤ (L - j : ℕ) := by
  by_cases hnt : Nontrivial (AmbRing0 k L j ⧸ branchIdeal0 k L a b D hs τ)
  · have : Nontrivial (AmbRing0 k L j ⧸ branchIdeal0 k L a b D hs τ) := hnt
    exact dim_branch_ring_le k hjL a b D hs hcop hD τ
      (Ideal.Quotient.mkₐ k (branchIdeal0 k L a b D hs τ))
      Ideal.Quotient.mk_surjective
      (fun z hz => Ideal.Quotient.eq_zero_iff_mem.mpr hz)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le




set_option synthInstance.maxHeartbeats 200000 in
theorem dim_zeroSlice_incidence_le {L j s : ℕ} (hjL : 2 * j ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0) :
    ringKrullDim (AmbRing0 k L j ⧸ (incidenceIdealSlice0 k (L := L) a b D hs).radical) ≤ (L - j : ℕ) := by
  rw [incidenceIdealSlice0_radical_eq_iInf]
  refine ringKrullDim_quotient_iInf_le (fun τ => (branchIdeal0 k L a b D hs τ).radical) (L - j : ℕ) fun τ => ?_
  rw [ringKrullDim_quotient_radical]
  exact dim_branchIdeal0_le k hjL a b D hs hcop hD τ

end ZeroSliceDim



section TotalSpaceAndCodim

variable (k : Type) [Field k]



set_option synthInstance.maxHeartbeats 200000 in
private lemma ringKrullDim_le_of_surj_mvPolynomial {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing R] {r : ℕ} (φ : MvPolynomial (Fin r) R →+* S)
    (hφ : Function.Surjective φ) :
    ringKrullDim S ≤ ringKrullDim R + (r : WithBot ℕ∞) := by
  calc ringKrullDim S
      ≤ ringKrullDim (MvPolynomial (Fin r) R) := ringKrullDim_le_of_surjective φ hφ
    _ = ringKrullDim R + (Nat.card (Fin r) : WithBot ℕ∞) :=
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite
    _ = ringKrullDim R + (r : WithBot ℕ∞) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]

set_option synthInstance.maxHeartbeats 200000 in
def embedAmbPoly0 (L r j : ℕ) : AmbPoly0 k L j →ₐ[k] AmbRing k L r j :=
  (IsScalarTower.toAlgHom k (AmbPoly k L r j) (AmbRing k L r j)).comp
    (MvPolynomial.rename (Sum.elim Sum.inl (fun ν => Sum.inr (Sum.inr ν))))

set_option synthInstance.maxHeartbeats 200000 in
lemma embedAmbPoly0_diagProd0 (L r j : ℕ) :
    embedAmbPoly0 k L r j (diagProd0 k L j) =
      algebraMap (AmbPoly k L r j) (AmbRing k L r j) (diagProd k L r j) := by
  change algebraMap (AmbPoly k L r j) (AmbRing k L r j)
      (MvPolynomial.rename (Sum.elim Sum.inl (fun ν => Sum.inr (Sum.inr ν))) (diagProd0 k L j)) = _
  congr 1
  simp [diagProd0, diagProd, map_prod, map_sub]

set_option synthInstance.maxHeartbeats 200000 in
lemma embedAmbPoly0_diagProd0_isUnit (L r j : ℕ) :
    IsUnit ((embedAmbPoly0 k L r j).toRingHom (diagProd0 k L j)) := by
  change IsUnit (embedAmbPoly0 k L r j (diagProd0 k L j))
  rw [embedAmbPoly0_diagProd0]
  exact IsLocalization.Away.algebraMap_isUnit (diagProd k L r j)



set_option synthInstance.maxHeartbeats 200000 in
def embedAmbRing0 (L r j : ℕ) : AmbRing0 k L j →ₐ[k] AmbRing k L r j where
  toRingHom := IsLocalization.Away.lift (diagProd0 k L j) (embedAmbPoly0_diagProd0_isUnit k L r j)
  commutes' c := by
    change IsLocalization.Away.lift (diagProd0 k L j) (embedAmbPoly0_diagProd0_isUnit k L r j)
      (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (MvPolynomial.C c)) = _
    rw [IsLocalization.Away.lift_eq]
    exact (embedAmbPoly0 k L r j).commutes c

set_option synthInstance.maxHeartbeats 200000 in
lemma embedAmbRing0_algebraMap {L r j : ℕ} (p : AmbPoly0 k L j) :
    embedAmbRing0 k L r j (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) p) =
      algebraMap (AmbPoly k L r j) (AmbRing k L r j)
        (MvPolynomial.rename (Sum.elim Sum.inl (fun ν => Sum.inr (Sum.inr ν))) p) :=
  IsLocalization.Away.lift_eq (x := diagProd0 k L j) (embedAmbPoly0_diagProd0_isUnit k L r j) p

set_option synthInstance.maxHeartbeats 200000 in
lemma embedAmbRing0_wVar0 {L r j : ℕ} (ℓ : Fin L) :
    embedAmbRing0 k L r j (wVar0 k ℓ) = wVar k ℓ := by
  unfold wVar0 wVar
  rw [embedAmbRing0_algebraMap]
  simp

set_option synthInstance.maxHeartbeats 200000 in
lemma embedAmbRing0_xVar0 {L r j : ℕ} (ν : Fin j) :
    embedAmbRing0 k L r j (xVar0 k ν) = xVar k ν := by
  unfold xVar0 xVar
  rw [embedAmbRing0_algebraMap]
  simp

set_option synthInstance.maxHeartbeats 200000 in
lemma embedAmbRing0_Wpoly0 (L r j : ℕ) :
    (Wpoly0 k L j).map (embedAmbRing0 k L r j).toRingHom = Wpoly k L r j := by
  unfold Wpoly0 Wpoly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Polynomial.map_monomial]
  exact congrArg (Polynomial.monomial ℓ.1) (embedAmbRing0_wVar0 k ℓ)

set_option synthInstance.maxHeartbeats 200000 in
lemma embedAmbRing0_Fpoly0 {L r j s : ℕ} (a b : Fin s → k[X]) (i : Fin s) :
    (Fpoly0 k (L := L) (j := j) a b i).map (embedAmbRing0 k L r j).toRingHom =
      Fpoly k (L := L) (r := r) (j := j) a b i := by
  unfold Fpoly0 Fpoly
  rw [Polynomial.map_add, Polynomial.map_mul, embedAmbRing0_Wpoly0,
    Polynomial.map_map, Polynomial.map_map]
  have hcomp : (embedAmbRing0 k L r j).toRingHom.comp (algebraMap k (AmbRing0 k L j)) =
      algebraMap k (AmbRing k L r j) := (embedAmbRing0 k L r j).comp_algebraMap
  rw [hcomp]

set_option synthInstance.maxHeartbeats 200000 in
lemma embedAmbRing0_map_incidenceIdealSlice0_le {L r j s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    Ideal.map (embedAmbRing0 k L r j).toRingHom (incidenceIdealSlice0 k (L := L) a b D hs) ≤
      incidenceIdealZeroProd k a b D hs := by
  unfold incidenceIdealSlice0 incidenceIdealZeroProd
  rw [Ideal.map_iSup]
  refine iSup_le fun ν => le_trans ?_ (le_iSup _ ν)
  refine (Ideal.map_inf_le _).trans (inf_le_inf ?_ ?_)
  · refine le_iInf fun i => (Ideal.map_mono (iInf_le _ i)).trans ?_
    rw [Ideal.map_span, Set.image_pair]
    have h1 : (embedAmbRing0 k L r j).toRingHom ((Fpoly0 k a b i).eval (xVar0 k ν)) =
        (Fpoly k a b i).eval (xVar k ν) := by
      rw [← Polynomial.eval_map_apply, embedAmbRing0_Fpoly0,
        show (embedAmbRing0 k L r j).toRingHom (xVar0 k ν) = xVar k ν from embedAmbRing0_xVar0 k ν]
    have h2 : (embedAmbRing0 k L r j).toRingHom ((Fpoly0 k a b i).derivative.eval (xVar0 k ν)) =
        (Fpoly k a b i).derivative.eval (xVar k ν) := by
      rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, embedAmbRing0_Fpoly0,
        show (embedAmbRing0 k L r j).toRingHom (xVar0 k ν) = xVar k ν from embedAmbRing0_xVar0 k ν]
    rw [h1, h2]
  · rw [Ideal.map_span, Set.image_pair]
    have hcomp : (embedAmbRing0 k L r j).toRingHom.comp (algebraMap k (AmbRing0 k L j)) =
        algebraMap k (AmbRing k L r j) := (embedAmbRing0 k L r j).comp_algebraMap
    have hD : (embedAmbRing0 k L r j).toRingHom ((D.map (algebraMap k _)).eval (xVar0 k ν)) =
        (D.map (algebraMap k (AmbRing k L r j))).eval (xVar k ν) := by
      rw [← Polynomial.eval_map_apply, Polynomial.map_map, hcomp,
        show (embedAmbRing0 k L r j).toRingHom (xVar0 k ν) = xVar k ν from embedAmbRing0_xVar0 k ν]
    have hF : (embedAmbRing0 k L r j).toRingHom ((Fpoly0 k a b ⟨0, hs⟩).eval (xVar0 k ν)) =
        (Fpoly k a b ⟨0, hs⟩).eval (xVar k ν) := by
      rw [← Polynomial.eval_map_apply, embedAmbRing0_Fpoly0,
        show (embedAmbRing0 k L r j).toRingHom (xVar0 k ν) = xVar k ν from embedAmbRing0_xVar0 k ν]
    rw [hD, hF]




set_option synthInstance.maxHeartbeats 200000 in
def zeroProdFromMvPoly {L r j s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    MvPolynomial (Fin r) (AmbRing0 k L j ⧸ incidenceIdealSlice0 k (L := L) a b D hs) →+*
      (AmbRing k L r j ⧸ incidenceIdealZeroProd k a b D hs) :=
  let embedQ0 :
      (AmbRing0 k L j ⧸ incidenceIdealSlice0 k (L := L) a b D hs) →ₐ[k]
        (AmbRing k L r j ⧸ incidenceIdealZeroProd k a b D hs) :=
    Ideal.Quotient.liftₐ _
      ((Ideal.Quotient.mkₐ k (incidenceIdealZeroProd k a b D hs)).comp (embedAmbRing0 k L r j))
      (fun z hz => by
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact embedAmbRing0_map_incidenceIdealSlice0_le k a b D hs (Ideal.mem_map_of_mem _ hz))
  MvPolynomial.eval₂Hom embedQ0.toRingHom
    (fun m => Ideal.Quotient.mk (incidenceIdealZeroProd k a b D hs) (vVar k m))

set_option synthInstance.maxHeartbeats 200000 in
theorem zeroProdFromMvPoly_surjective {L r j s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    Function.Surjective (zeroProdFromMvPoly k (L := L) (r := r) (j := j) a b D hs) := by
  let φ := zeroProdFromMvPoly k (L := L) (r := r) (j := j) a b D hs
  let Q := AmbRing k L r j ⧸ incidenceIdealZeroProd k (L := L) (r := r) (j := j) a b D hs
  let mkQ : AmbRing k L r j →+* Q :=
    Ideal.Quotient.mk (incidenceIdealZeroProd k (L := L) (r := r) (j := j) a b D hs)
  let mk0 := Ideal.Quotient.mk (incidenceIdealSlice0 k (L := L) (j := j) a b D hs)
  let φRange : Subring Q :=
    { carrier := Set.range φ
      mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, φ.map_mul x y⟩
      one_mem' := ⟨1, φ.map_one⟩
      , add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, φ.map_add x y⟩
      zero_mem' := ⟨0, φ.map_zero⟩
      neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, φ.map_neg x⟩ }
  have h_from_amb0 : ∀ y : AmbRing0 k L j, mkQ (embedAmbRing0 k L r j y) ∈ φRange := by
    intro y
    refine ⟨MvPolynomial.C (mk0 y), ?_⟩
    simp only [φ, zeroProdFromMvPoly, MvPolynomial.eval₂Hom_C, mkQ, mk0]
    rfl
  have hp_mem : ∀ p : AmbPoly k L r j,
      mkQ (algebraMap (AmbPoly k L r j) (AmbRing k L r j) p) ∈ φRange := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h := h_from_amb0 (algebraMap k (AmbRing0 k L j) c)
      have hc : embedAmbRing0 k L r j (algebraMap k (AmbRing0 k L j) c) =
          algebraMap (AmbPoly k L r j) (AmbRing k L r j) (MvPolynomial.C c) := by
        rw [(embedAmbRing0 k L r j).commutes c]
        rfl
      rwa [hc] at h
    | add p q hp hq =>
      rw [map_add, map_add]
      exact φRange.add_mem hp hq
    | mul_X p idx hp =>
      rw [map_mul, map_mul]
      refine φRange.mul_mem hp ?_
      rcases idx with ℓ | (m | ν)
      · have h := h_from_amb0 (wVar0 k ℓ)
        rwa [embedAmbRing0_wVar0] at h
      · refine ⟨MvPolynomial.X m, ?_⟩
        simp only [φ, zeroProdFromMvPoly, MvPolynomial.eval₂Hom_X', mkQ, vVar]
      · have h := h_from_amb0 (xVar0 k ν)
        rwa [embedAmbRing0_xVar0] at h
  have hdiag0_unit : IsUnit (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (diagProd0 k L j)) :=
    IsLocalization.Away.algebraMap_isUnit (diagProd0 k L j)
  have hdiag_unit : IsUnit (algebraMap (AmbPoly k L r j) (AmbRing k L r j) (diagProd k L r j)) :=
    IsLocalization.Away.algebraMap_isUnit (diagProd k L r j)
  have hdiag0_inv_mul : (↑hdiag0_unit.unit⁻¹ : AmbRing0 k L j) *
      algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (diagProd0 k L j) = 1 := by
    simp
  have hdiag_mul_inv : algebraMap (AmbPoly k L r j) (AmbRing k L r j) (diagProd k L r j) *
      (↑hdiag_unit.unit⁻¹ : AmbRing k L r j) = 1 := by
    simp
  have hdiag_embed : embedAmbRing0 k L r j
      (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (diagProd0 k L j)) =
      algebraMap (AmbPoly k L r j) (AmbRing k L r j) (diagProd k L r j) := by
    rw [embedAmbRing0_algebraMap]
    simp [diagProd0, diagProd, map_prod, map_sub]
  have hdiag_inv_eq : embedAmbRing0 k L r j (↑hdiag0_unit.unit⁻¹ : AmbRing0 k L j) =
      (↑hdiag_unit.unit⁻¹ : AmbRing k L r j) := by
    have hmul : embedAmbRing0 k L r j (↑hdiag0_unit.unit⁻¹ : AmbRing0 k L j) *
        algebraMap (AmbPoly k L r j) (AmbRing k L r j) (diagProd k L r j) = 1 := by
      rw [← hdiag_embed, ← map_mul, hdiag0_inv_mul, map_one]
    calc embedAmbRing0 k L r j (↑hdiag0_unit.unit⁻¹ : AmbRing0 k L j)
        = embedAmbRing0 k L r j (↑hdiag0_unit.unit⁻¹ : AmbRing0 k L j) *
            (algebraMap (AmbPoly k L r j) (AmbRing k L r j) (diagProd k L r j) *
              (↑hdiag_unit.unit⁻¹ : AmbRing k L r j)) := by
              rw [hdiag_mul_inv, mul_one]
      _ = (embedAmbRing0 k L r j (↑hdiag0_unit.unit⁻¹ : AmbRing0 k L j) *
            algebraMap (AmbPoly k L r j) (AmbRing k L r j) (diagProd k L r j)) *
            (↑hdiag_unit.unit⁻¹ : AmbRing k L r j) := by ring
      _ = (↑hdiag_unit.unit⁻¹ : AmbRing k L r j) := by rw [hmul, one_mul]
  have hdiag_inv_mem : mkQ (↑hdiag_unit.unit⁻¹ : AmbRing k L r j) ∈ φRange := by
    rw [← hdiag_inv_eq]
    exact h_from_amb0 _
  intro q
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨⟨p, ⟨_, ⟨n, rfl⟩⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (diagProd k L r j)) z
  have hz' : z * (algebraMap (AmbPoly k L r j) (AmbRing k L r j) (diagProd k L r j)) ^ n =
      algebraMap (AmbPoly k L r j) (AmbRing k L r j) p := by
    simpa [map_pow] using hz
  have hz_eq : z = algebraMap (AmbPoly k L r j) (AmbRing k L r j) p *
      (↑hdiag_unit.unit⁻¹ : AmbRing k L r j) ^ n := by
    calc z = z * ((algebraMap (AmbPoly k L r j) (AmbRing k L r j) (diagProd k L r j) *
              (↑hdiag_unit.unit⁻¹ : AmbRing k L r j)) ^ n) := by
                rw [hdiag_mul_inv, one_pow, mul_one]
      _ = (z * (algebraMap (AmbPoly k L r j) (AmbRing k L r j) (diagProd k L r j)) ^ n) *
            (↑hdiag_unit.unit⁻¹ : AmbRing k L r j) ^ n := by rw [mul_pow]; ring
      _ = algebraMap (AmbPoly k L r j) (AmbRing k L r j) p *
            (↑hdiag_unit.unit⁻¹ : AmbRing k L r j) ^ n := by rw [hz']
  change mkQ z ∈ φRange
  rw [hz_eq, map_mul, map_pow]
  exact φRange.mul_mem (hp_mem p) (φRange.pow_mem hdiag_inv_mem n)


set_option synthInstance.maxHeartbeats 200000 in
theorem dim_zeroProd_incidence_le {L r j s : ℕ} (hjL : 2 * j ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0) :
    ringKrullDim (AmbRing k L r j ⧸ (incidenceIdealZeroProd k a b D hs).radical) ≤
      (L + r - j : ℕ) := by
  have : IsNoetherianRing (AmbRing0 k L j) :=
    Algebra.FiniteType.isNoetherianRing k (AmbRing0 k L j)
  have : IsNoetherianRing (AmbRing0 k L j ⧸ incidenceIdealSlice0 k (L := L) a b D hs) :=
    Ideal.Quotient.isNoetherianRing _
  rw [ringKrullDim_quotient_radical]
  have h1 := ringKrullDim_le_of_surj_mvPolynomial
    (zeroProdFromMvPoly k (L := L) (r := r) (j := j) a b D hs)
    (zeroProdFromMvPoly_surjective k a b D hs)
  have h2 := dim_zeroSlice_incidence_le k hjL a b D hs hcop hD
  rw [ringKrullDim_quotient_radical] at h2
  have h3 : ((L - j : ℕ) : WithBot ℕ∞) + (r : WithBot ℕ∞) = ((L + r - j : ℕ) : WithBot ℕ∞) := by
    norm_cast
    omega
  exact h1.trans ((add_le_add h2 le_rfl).trans_eq h3)




set_option synthInstance.maxHeartbeats 200000 in
theorem dim_totalSpace_incidence_le {L r j s : ℕ} (hjL : 2 * j ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0) :
    ringKrullDim (AmbRing k L r j ⧸ (incidenceIdeal k a b D hs).radical) ≤
      (L + r - j : ℕ) := by
  rw [← ringKrullDim_eq_of_ringEquiv (reducedIncidenceAlgEquiv k hjL a b D hs).toRingEquiv]
  exact dim_zeroProd_incidence_le k hjL a b D hs hcop hD



set_option synthInstance.maxHeartbeats 200000 in
theorem ringKrullDim_coordX0 (L : ℕ) :
    ringKrullDim (CoordX0 k L) = (L : ℕ) := by
  unfold CoordX0
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add,
    Nat.card_eq_fintype_card, Fintype.card_fin]

set_option synthInstance.maxHeartbeats 200000 in
theorem ringKrullDim_coordX (L r : ℕ) :
    ringKrullDim (CoordX k L r) = (L + r : ℕ) := by
  unfold CoordX
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]


set_option synthInstance.maxHeartbeats 200000 in
def projZeroSlice {L j s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    CoordX0 k L →ₐ[k] (AmbRing0 k L j ⧸ (incidenceIdealSlice0 k (L := L) a b D hs).radical) :=
  (Ideal.Quotient.mkₐ k _).comp (fromCoordX0 k L j)


set_option synthInstance.maxHeartbeats 200000 in
def projTotalSpace {L r j s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    CoordX k L r →ₐ[k] (AmbRing k L r j ⧸ (incidenceIdeal k a b D hs).radical) :=
  (Ideal.Quotient.mkₐ k _).comp (fromCoordX k L r j)



set_option synthInstance.maxHeartbeats 200000 in
theorem dim_closure_projZeroSlice_le {L j s : ℕ} (hjL : 2 * j ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0) :
    Order.krullDim (closure (Set.range (PrimeSpectrum.comap
      (projZeroSlice k (L := L) (j := j) a b D hs).toRingHom))) ≤ (L - j : ℕ) :=
  (krullDim_closure_range_comap_le (projZeroSlice k (L := L) (j := j) a b D hs)).trans
    (dim_zeroSlice_incidence_le k hjL a b D hs hcop hD)



set_option synthInstance.maxHeartbeats 200000 in
theorem codim_closure_projZeroSlice_ge {L j s : ℕ} (hjL : 2 * j ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0) :
    Order.krullDim (closure (Set.range (PrimeSpectrum.comap
      (projZeroSlice k (L := L) (j := j) a b D hs).toRingHom))) + (j : ℕ) ≤
      ringKrullDim (CoordX0 k L) := by
  rw [ringKrullDim_coordX0]
  have h1 := dim_closure_projZeroSlice_le k hjL a b D hs hcop hD
  have h2 : ((L - j : ℕ) : WithBot ℕ∞) + (j : WithBot ℕ∞) = (L : WithBot ℕ∞) := by
    norm_cast
    omega
  exact (add_le_add h1 le_rfl).trans_eq h2



set_option synthInstance.maxHeartbeats 200000 in
theorem dim_closure_projTotalSpace_le {L r j s : ℕ} (hjL : 2 * j ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0) :
    Order.krullDim (closure (Set.range (PrimeSpectrum.comap
      (projTotalSpace k (L := L) (r := r) (j := j) a b D hs).toRingHom))) ≤ (L + r - j : ℕ) :=
  (krullDim_closure_range_comap_le (projTotalSpace k (L := L) (r := r) (j := j) a b D hs)).trans
    (dim_totalSpace_incidence_le k hjL a b D hs hcop hD)



set_option synthInstance.maxHeartbeats 200000 in
theorem codim_closure_projTotalSpace_ge {L r j s : ℕ} (hjL : 2 * j ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0) :
    Order.krullDim (closure (Set.range (PrimeSpectrum.comap
      (projTotalSpace k (L := L) (r := r) (j := j) a b D hs).toRingHom))) + (j : ℕ) ≤
      ringKrullDim (CoordX k L r) := by
  rw [ringKrullDim_coordX]
  have h1 := dim_closure_projTotalSpace_le k (r := r) hjL a b D hs hcop hD
  have h2 : ((L + r - j : ℕ) : WithBot ℕ∞) + (j : WithBot ℕ∞) = ((L + r : ℕ) : WithBot ℕ∞) := by
    norm_cast
    omega
  exact (add_le_add h1 le_rfl).trans_eq h2





set_option synthInstance.maxHeartbeats 200000 in
theorem gwx_dim_closure_projZeroSlice_kappa_succ_le {L s : ℕ} (hL : 12 ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0) :
    Order.krullDim (closure (Set.range (PrimeSpectrum.comap
      (projZeroSlice k (L := L) (j := PolynomialGoldbach.gwxKappa L + 1) a b D hs).toRingHom))) ≤
      (L - (PolynomialGoldbach.gwxKappa L + 1) : ℕ) :=
  dim_closure_projZeroSlice_le k (PolynomialGoldbach.gwx_two_kappa_succ_le hL) a b D hs hcop hD



set_option synthInstance.maxHeartbeats 200000 in
theorem gwx_codim_closure_projZeroSlice_kappa_succ_ge {L s : ℕ} (hL : 12 ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0) :
    Order.krullDim (closure (Set.range (PrimeSpectrum.comap
      (projZeroSlice k (L := L) (j := PolynomialGoldbach.gwxKappa L + 1) a b D hs).toRingHom))) +
      (PolynomialGoldbach.gwxKappa L + 1 : ℕ) ≤ ringKrullDim (CoordX0 k L) :=
  codim_closure_projZeroSlice_ge k (PolynomialGoldbach.gwx_two_kappa_succ_le hL) a b D hs hcop hD



set_option synthInstance.maxHeartbeats 200000 in
theorem gwx_dim_closure_projTotalSpace_kappa_succ_le {L r s : ℕ} (hL : 12 ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0) :
    Order.krullDim (closure (Set.range (PrimeSpectrum.comap
      (projTotalSpace k (L := L) (r := r) (j := PolynomialGoldbach.gwxKappa L + 1) a b D hs).toRingHom))) ≤
      (L + r - (PolynomialGoldbach.gwxKappa L + 1) : ℕ) :=
  dim_closure_projTotalSpace_le k (PolynomialGoldbach.gwx_two_kappa_succ_le hL) a b D hs hcop hD



set_option synthInstance.maxHeartbeats 200000 in
theorem gwx_codim_closure_projTotalSpace_kappa_succ_ge {L r s : ℕ} (hL : 12 ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hcop : ∀ i : Fin s, IsCoprime (a i) (b i)) (hD : D ≠ 0) :
    Order.krullDim (closure (Set.range (PrimeSpectrum.comap
      (projTotalSpace k (L := L) (r := r) (j := PolynomialGoldbach.gwxKappa L + 1) a b D hs).toRingHom))) +
      (PolynomialGoldbach.gwxKappa L + 1 : ℕ) ≤ ringKrullDim (CoordX k L r) :=
  codim_closure_projTotalSpace_ge k (PolynomialGoldbach.gwx_two_kappa_succ_le hL) a b D hs hcop hD

end TotalSpaceAndCodim

end

end GouDiscrIncidenceCodim

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_SawinDegOne
section
section
namespace PolynomialGoldbach

open Polynomial
open scoped BigOperators Classical

noncomputable section

variable {F : Type} [Field F] [Fintype F]



omit [Fintype F] in

private theorem eq_of_monic_irreducible_dvd {p q : Polynomial F}
    (hpm : p.Monic) (hqm : q.Monic) (hpirr : Irreducible p) (hqirr : Irreducible q)
    (hpq : p ∣ q) : p = q := by
  obtain ⟨u, rfl⟩ := hpq
  rcases hqirr.isUnit_or_isUnit rfl with hpu | hu
  · exact (hpirr.not_isUnit hpu).elim
  · exact eq_of_monic_of_associated hpm hqm (associated_mul_unit_right p u hu)


theorem monic_deg_one_eq_X_sub_C {Q : Polynomial F} (hQ : Q ∈ monics F 1) :
    Q = X - Polynomial.C (-Q.coeff 0) := by
  have ⟨hQm, hQdeg⟩ := (mem_monics Q 1).mp hQ
  ext k
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [coeff_sub, coeff_X_one, coeff_C_succ, sub_zero]
      have := hQm.leadingCoeff
      rwa [leadingCoeff, hQdeg] at this
    · have hk2 : 1 < k := by omega
      have hQ0 : Q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hQ0, coeff_sub, coeff_X, ite_eq_right (by omega), coeff_C, ite_eq_right hk0, sub_zero]


theorem dvd_iff_eval_eq_zero_of_mem_monics_one {Q g : Polynomial F} (hQ : Q ∈ monics F 1) :
    Q ∣ g ↔ g.eval (-Q.coeff 0) = 0 := by
  conv_lhs => rw [monic_deg_one_eq_X_sub_C hQ]
  exact dvd_iff_isRoot


theorem irreducible_of_mem_monics_one {Q : Polynomial F} (hQ : Q ∈ monics F 1) :
    Irreducible Q := by
  have ⟨hQm, hQdeg⟩ := (mem_monics Q 1).mp hQ
  exact Polynomial.irreducible_of_degree_eq_one (by rw [degree_eq_natDegree hQm.ne_zero, hQdeg]; rfl)


theorem primeDivisors_of_mem_monics_one {Q : Polynomial F} (hQ : Q ∈ monics F 1) :
    primeDivisors Q = {Q} := by
  have ⟨hQm, _⟩ := (mem_monics Q 1).mp hQ
  have hQirr := irreducible_of_mem_monics_one hQ
  ext p
  simp only [mem_primeDivisors hQm.ne_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨hpm, hpirr, hpQ⟩
    exact eq_of_monic_irreducible_dvd hpm hQm hpirr hQirr hpQ
  · rintro rfl
    exact ⟨hQm, hQirr, dvd_rfl⟩


theorem polyPhi_of_mem_monics_one {Q : Polynomial F} (hQ : Q ∈ monics F 1) :
    polyPhi Q = (Fintype.card F : ℝ) - 1 := by
  have ⟨_, hQdeg⟩ := (mem_monics Q 1).mp hQ
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  unfold polyPhi
  rw [primeDivisors_of_mem_monics_one hQ, Finset.prod_singleton, hQdeg]
  simp only [pow_one]
  field_simp [hqpos.ne']




theorem eq_pow_of_dvd_of_weight_ne_zero {n : ℕ} (_hn : 1 ≤ n)
    {Q f : Polynomial F} (hQ : Q ∈ monics F 1) (hf : f ∈ monics F n)
    (hQf : Q ∣ f) (hw : weight f ≠ 0) :
    f = Q ^ n := by
  have ⟨hQm, hQdeg⟩ := (mem_monics Q 1).mp hQ
  have hQirr := irreducible_of_mem_monics_one hQ
  have ⟨_, hfdeg⟩ := (mem_monics f n).mp hf
  have hhex : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p ^ k := by
    by_contra hh
    exact hw (by unfold weight; exact dite_eq_right hh)
  obtain ⟨p, k, hpm, hpirr, _hk, rfl⟩ := hhex
  have hQprime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr
  have hQp : Q ∣ p := hQprime.dvd_of_dvd_pow hQf
  have hpQ : Q = p := eq_of_monic_irreducible_dvd hQm hpm hQirr hpirr hQp
  subst hpQ
  have hk_eq : k = n := by
    have hdegpow : (Q ^ k).natDegree = k := by
      rw [hQm.natDegree_pow, hQdeg, mul_one]
    omega
  rw [hk_eq]



theorem sum_monics_filter_dvd_weight_eq_one {n : ℕ} (hn : 1 ≤ n)
    {Q : Polynomial F} (hQ : Q ∈ monics F 1) :
    ∑ f ∈ (monics F n).filter (fun f => Q ∣ f), weight f = 1 := by
  have ⟨hQm, hQdeg⟩ := (mem_monics Q 1).mp hQ
  have hQirr := irreducible_of_mem_monics_one hQ
  have hQn_mem : Q ^ n ∈ (monics F n).filter (fun f => Q ∣ f) := by
    rw [Finset.mem_filter, mem_monics]
    refine ⟨⟨hQm.pow n, by rw [hQm.natDegree_pow, hQdeg, mul_one]⟩, dvd_pow_self Q (by omega)⟩
  rw [Finset.sum_eq_single (Q ^ n)]
  · rw [show weight (Q ^ n) = (Q.natDegree : ℝ) from
      chosen_prime_power_weight Q hQm hQirr (by omega : 0 < n), hQdeg]
    norm_num
  · intro f hf hne
    by_contra hw
    have ⟨hfM, hQf⟩ := Finset.mem_filter.mp hf
    exact hne (eq_pow_of_dvd_of_weight_ne_zero hn hQ hfM hQf hw)
  · intro hnot
    exact (hnot hQn_mem).elim





theorem sum_monics_filter_dvd_sub_weight_eq_divisor_sum {n : ℕ} (_hn : 1 ≤ n)
    {Q N : Polynomial F} (hQ : Q ∈ monics F 1) (hQN : ¬ Q ∣ N) :
    ∑ f ∈ (monics F n).filter (fun f => Q ∣ N - f), weight f =
      ∑ k ∈ Finset.range n,
        ∑ d ∈ (monics F k).filter (fun d => ¬ Q ∣ d),
          polyMu d * ((n - k : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (n - k - 1) := by
  let c : F := -Q.coeff 0
  have hN_ne : N.eval c ≠ 0 := by
    intro h0
    exact hQN ((dvd_iff_eval_eq_zero_of_mem_monics_one hQ).mpr h0)

  have h_expand :
      ∑ f ∈ (monics F n).filter (fun f => Q ∣ N - f), weight f =
        ∑ f ∈ (monics F n).filter (fun f => Q ∣ N - f),
          ∑ d ∈ (monicDivisors f).filter (fun d => d.natDegree < n),
            polyMu d * ((n - d.natDegree : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro f hf
    have ⟨hfM, _⟩ := Finset.mem_filter.mp hf
    have ⟨hfm, hfdeg⟩ := (mem_monics f n).mp hfM
    rw [weight_eq_sum_polyMu_mul_quot_natDegree hfm]
    rw [← Finset.sum_filter_add_sum_filter_not (monicDivisors f) (fun d => d.natDegree < n)]
    have h_tail :
        ∑ d ∈ (monicDivisors f).filter (fun d => ¬ d.natDegree < n),
          polyMu d * ((f /ₘ d).natDegree : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have ⟨hd_div, hd_ge⟩ := Finset.mem_filter.mp hd
      have ⟨hdm, hdf⟩ := (mem_monicDivisors hfm.ne_zero).mp hd_div
      have hdeg_add := (monic_divByMonic_of_dvd hfm hdm hdf).2.2
      have hq0 : (f /ₘ d).natDegree = 0 := by omega
      simp [hq0]
    rw [h_tail, add_zero]
    apply Finset.sum_congr rfl
    intro d hd
    have ⟨hd_div, _⟩ := Finset.mem_filter.mp hd
    have ⟨hdm, hdf⟩ := (mem_monicDivisors hfm.ne_zero).mp hd_div
    have hdeg_add := (monic_divByMonic_of_dvd hfm hdm hdf).2.2
    have hq_eq : (f /ₘ d).natDegree = n - d.natDegree := by omega
    rw [hq_eq]
  rw [h_expand]

  have h_rhs_triple :
      (∑ k ∈ Finset.range n,
        ∑ d ∈ (monics F k).filter (fun d => ¬ Q ∣ d),
          polyMu d * ((n - k : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (n - k - 1)) =
      ∑ k ∈ Finset.range n,
        ∑ d ∈ (monics F k).filter (fun d => ¬ Q ∣ d),
          ∑ _g ∈ (monics F (n - k)).filter
              (fun g => Q ∣ Polynomial.C ((d.eval c)⁻¹ * N.eval c) - g),
            polyMu d * ((n - k : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_const, nsmul_eq_mul,
      card_monics_filter_dvd_sub hQ (by omega : 1 ≤ n - k)]
    push_cast
    ring
  rw [h_rhs_triple]

  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (x : Σ f : Polynomial F, Polynomial F) _ =>
      (⟨⟨x.2.natDegree, x.2⟩, x.1 /ₘ x.2⟩ :
        Σ p : (Σ _k : ℕ, Polynomial F), Polynomial F))
    ?hi ?hinj ?hsurj ?hval
  ·                                 
    intro x hx
    rcases x with ⟨f, d⟩
    rw [Finset.mem_sigma] at hx
    obtain ⟨hf, hd⟩ := hx
    have ⟨hfM, hQsub⟩ := Finset.mem_filter.mp hf
    have ⟨hfm, hfdeg⟩ := (mem_monics f n).mp hfM
    have ⟨hd_div, hd_lt⟩ := Finset.mem_filter.mp hd
    have ⟨hdm, hdf⟩ := (mem_monicDivisors hfm.ne_zero).mp hd_div
    have ⟨hgm, hdg_eq, hdeg_add⟩ := monic_divByMonic_of_dvd hfm hdm hdf
    have hfeval : f.eval c = N.eval c := by
      have h0 := (dvd_iff_eval_eq_zero_of_mem_monics_one hQ).mp hQsub
      rw [eval_sub, sub_eq_zero] at h0
      exact h0.symm
    have hdeval : d.eval c ≠ 0 := by
      intro hd0
      apply hN_ne
      rw [← hfeval, ← hdg_eq, eval_mul, hd0, zero_mul]
    have hQd : ¬ Q ∣ d := by
      intro hdiv
      exact hdeval ((dvd_iff_eval_eq_zero_of_mem_monics_one hQ).mp hdiv)
    have hgeval : (f /ₘ d).eval c = (d.eval c)⁻¹ * N.eval c := by
      have hmul : d.eval c * (f /ₘ d).eval c = N.eval c := by
        rw [← eval_mul, hdg_eq, hfeval]
      calc (f /ₘ d).eval c
          = (d.eval c)⁻¹ * (d.eval c * (f /ₘ d).eval c) := by
              rw [← mul_assoc, inv_mul_cancel₀ hdeval, one_mul]
        _ = (d.eval c)⁻¹ * N.eval c := by rw [hmul]
    rw [Finset.mem_sigma, Finset.mem_sigma]
    refine ⟨⟨Finset.mem_range.mpr hd_lt, ?_⟩, ?_⟩
    · rw [Finset.mem_filter, mem_monics]
      exact ⟨⟨hdm, rfl⟩, hQd⟩
    · rw [Finset.mem_filter, mem_monics]
      refine ⟨⟨hgm, by change (f /ₘ d).natDegree = n - d.natDegree; exact Nat.eq_sub_of_add_eq (hdeg_add.trans hfdeg)⟩, ?_⟩
      rw [dvd_iff_eval_eq_zero_of_mem_monics_one hQ, eval_sub, eval_C, hgeval, sub_self]
  ·             
    intro x₁ hx₁ x₂ hx₂ heq
    rcases x₁ with ⟨f₁, d₁⟩
    rcases x₂ with ⟨f₂, d₂⟩
    rw [Finset.mem_sigma] at hx₁ hx₂
    have hfm₁ := ((mem_monics f₁ n).mp (Finset.mem_filter.mp hx₁.1).1).1
    have hfm₂ := ((mem_monics f₂ n).mp (Finset.mem_filter.mp hx₂.1).1).1
    have ⟨hdm₁, hdf₁⟩ := (mem_monicDivisors hfm₁.ne_zero).mp (Finset.mem_filter.mp hx₁.2).1
    have ⟨hdm₂, hdf₂⟩ := (mem_monicDivisors hfm₂.ne_zero).mp (Finset.mem_filter.mp hx₂.2).1
    have hdg₁ := (monic_divByMonic_of_dvd hfm₁ hdm₁ hdf₁).2.1
    have hdg₂ := (monic_divByMonic_of_dvd hfm₂ hdm₂ hdf₂).2.1
    have hp : (⟨d₁.natDegree, d₁⟩ : Σ _k : ℕ, Polynomial F) = ⟨d₂.natDegree, d₂⟩ :=
      congrArg Sigma.fst heq
    have hd_eq : d₁ = d₂ := congrArg Sigma.snd hp
    subst hd_eq
    have hg_eq : f₁ /ₘ d₁ = f₂ /ₘ d₁ := congrArg Sigma.snd heq
    have hf_eq : f₁ = f₂ := by rw [← hdg₁, ← hdg₂, hg_eq]
    subst hf_eq
    rfl
  ·              
    intro y hy
    rcases y with ⟨⟨k, d⟩, g⟩
    rw [Finset.mem_sigma, Finset.mem_sigma] at hy
    obtain ⟨⟨hk, hd⟩, hg⟩ := hy
    have hkn : k < n := Finset.mem_range.mp hk
    have ⟨hdM, hQd⟩ := Finset.mem_filter.mp hd
    have ⟨hdm, hddeg⟩ := (mem_monics d k).mp hdM
    have ⟨hgM, hQgsub⟩ := Finset.mem_filter.mp hg
    have ⟨hgm, hgdeg⟩ := (mem_monics g (n - k)).mp hgM
    have hdeval : d.eval c ≠ 0 := by
      intro hd0
      exact hQd ((dvd_iff_eval_eq_zero_of_mem_monics_one hQ).mpr hd0)
    have hgeval : g.eval c = (d.eval c)⁻¹ * N.eval c := by
      have h0 := (dvd_iff_eval_eq_zero_of_mem_monics_one hQ).mp hQgsub
      rw [eval_sub, eval_C, sub_eq_zero] at h0
      exact h0.symm
    refine ⟨⟨d * g, d⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      have hfgm : (d * g).Monic := hdm.mul hgm
      have hfgdeg : (d * g).natDegree = n := by
        rw [hdm.natDegree_mul' hgm.ne_zero, hddeg, hgdeg]; omega
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_filter, mem_monics]
        refine ⟨⟨hfgm, hfgdeg⟩, ?_⟩
        rw [dvd_iff_eval_eq_zero_of_mem_monics_one hQ, eval_sub, eval_mul, hgeval,
          ← mul_assoc, mul_inv_cancel₀ hdeval, one_mul, sub_self]
      · rw [Finset.mem_filter, mem_monicDivisors hfgm.ne_zero]
        exact ⟨⟨hdm, dvd_mul_right d g⟩, by dsimp only; omega⟩
    · have hdiv : (d * g) /ₘ d = g := mul_divByMonic_cancel_left g hdm
      subst hddeg
      simp [hdiv]
  ·                  
    intro x _
    rfl





theorem sum_monics_filter_dvd_sub_weight_eq_exact {n : ℕ} (hn : 1 ≤ n)
    {Q N : Polynomial F} (hQ : Q ∈ monics F 1) (hcop : IsCoprime Q N) :
    ∑ f ∈ (monics F n).filter (fun f => Q ∣ N - f), weight f =
      ((Fintype.card F : ℝ) ^ n - 1) / ((Fintype.card F : ℝ) - 1) := by
  have hQirr := irreducible_of_mem_monics_one hQ
  have hQN : ¬ Q ∣ N := by
    intro hdiv
    have hu : IsUnit Q := hcop.isUnit_of_dvd' dvd_rfl hdiv
    exact hQirr.not_isUnit hu
  let c : F := -Q.coeff 0
  let S : ℝ := ∑ f ∈ (monics F n).filter (fun f => Q ∣ N - f), weight f
  have hS_const : ∀ a : F, a ≠ 0 →
      ∑ f ∈ (monics F n).filter (fun f => Q ∣ Polynomial.C a - f), weight f = S := by
    intro a ha
    have hQa : ¬ Q ∣ Polynomial.C a := by
      intro hdiv
      have := (dvd_iff_eval_eq_zero_of_mem_monics_one hQ).mp hdiv
      rw [eval_C] at this
      exact ha this
    rw [sum_monics_filter_dvd_sub_weight_eq_divisor_sum hn hQ hQa,
      ← sum_monics_filter_dvd_sub_weight_eq_divisor_sum hn hQ hQN]

  have h_sum_nz :
      ∑ a ∈ (Finset.univ : Finset F).filter (fun a => a ≠ 0),
        ∑ f ∈ (monics F n).filter (fun f => Q ∣ Polynomial.C a - f), weight f =
      ((Fintype.card F : ℝ) - 1) * S := by
    have hcongr :
        ∑ a ∈ (Finset.univ : Finset F).filter (fun a => a ≠ 0),
          ∑ f ∈ (monics F n).filter (fun f => Q ∣ Polynomial.C a - f), weight f =
        ∑ _a ∈ (Finset.univ : Finset F).filter (fun a => a ≠ 0), S := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hS_const a (Finset.mem_filter.mp ha).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard_nz : ((Finset.univ : Finset F).filter (fun a => a ≠ 0)).card =
        Fintype.card F - 1 := by
      have h0 : (0 : F) ∈ (Finset.univ : Finset F) := Finset.mem_univ 0
      have hfilt : (Finset.univ : Finset F).filter (fun a => a ≠ 0) =
          (Finset.univ : Finset F).erase 0 := by
        ext x; simp [and_comm]
      rw [hfilt, Finset.card_erase_of_mem h0, Finset.card_univ]
    rw [hcard_nz]
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_sub hq1, Nat.cast_one]

  have h_fiber :
      ∑ a ∈ (Finset.univ : Finset F).filter (fun a => a ≠ 0),
        ∑ f ∈ (monics F n).filter (fun f => Q ∣ Polynomial.C a - f), weight f =
      ∑ f ∈ (monics F n).filter (fun f => ¬ Q ∣ f), weight f := by
    have hfiber_eq :
        ∀ a ∈ (Finset.univ : Finset F).filter (fun a => a ≠ 0),
          (monics F n).filter (fun f => Q ∣ Polynomial.C a - f) =
          ((monics F n).filter (fun f => ¬ Q ∣ f)).filter (fun f => f.eval c = a) := by
      intro a ha
      have ha0 : a ≠ 0 := (Finset.mem_filter.mp ha).2
      ext f
      simp only [Finset.mem_filter, dvd_iff_eval_eq_zero_of_mem_monics_one hQ,
        eval_sub, eval_C, sub_eq_zero]
      constructor
      · rintro ⟨hfM, hfa⟩
        exact ⟨⟨hfM, by rw [← hfa]; exact ha0⟩, hfa.symm⟩
      · rintro ⟨⟨hfM, _⟩, hfa⟩
        exact ⟨hfM, hfa.symm⟩
    have hsum_eq :
        ∑ a ∈ (Finset.univ : Finset F).filter (fun a => a ≠ 0),
          ∑ f ∈ (monics F n).filter (fun f => Q ∣ Polynomial.C a - f), weight f =
        ∑ a ∈ (Finset.univ : Finset F).filter (fun a => a ≠ 0),
          ∑ f ∈ ((monics F n).filter (fun f => ¬ Q ∣ f)).filter (fun f => f.eval c = a),
            weight f :=
      Finset.sum_congr rfl (fun a ha => by rw [hfiber_eq a ha])
    rw [hsum_eq]
    apply Finset.sum_fiberwise_of_maps_to
    intro f hf
    have ⟨_, hQf⟩ := Finset.mem_filter.mp hf
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro h0
    exact hQf ((dvd_iff_eval_eq_zero_of_mem_monics_one hQ).mpr h0)

  have h_tot :
      ((Fintype.card F : ℝ) - 1) * S = (Fintype.card F : ℝ) ^ n - 1 := by
    have hsplit :
        (∑ f ∈ (monics F n).filter (fun f => Q ∣ f), weight f) +
        (∑ f ∈ (monics F n).filter (fun f => ¬ Q ∣ f), weight f) =
        ∑ f ∈ monics F n, weight f :=
      Finset.sum_filter_add_sum_filter_not (monics F n) (fun f => Q ∣ f) weight
    rw [sum_monics_filter_dvd_weight_eq_one hn hQ, sum_monics_weight n hn] at hsplit
    rw [← h_sum_nz, h_fiber]
    linarith
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_sub_ne : (Fintype.card F : ℝ) - 1 ≠ 0 := by linarith
  change S = ((Fintype.card F : ℝ) ^ n - 1) / ((Fintype.card F : ℝ) - 1)
  exact (eq_div_iff hq_sub_ne).mpr (by linarith)



theorem sawin_deg_one_exact_error {n : ℕ} (hn : 1 ≤ n)
    {Q N : Polynomial F} (hQ : Q ∈ monics F 1) (hcop : IsCoprime Q N) :
    |(∑ f ∈ (monics F n).filter (fun f => Q ∣ N - f), weight f) -
      (Fintype.card F : ℝ) ^ n / polyPhi Q| =
      1 / ((Fintype.card F : ℝ) - 1) := by
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_sub_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  rw [sum_monics_filter_dvd_sub_weight_eq_exact hn hQ hcop, polyPhi_of_mem_monics_one hQ]
  have hdiff :
      ((Fintype.card F : ℝ) ^ n - 1) / ((Fintype.card F : ℝ) - 1) -
        (Fintype.card F : ℝ) ^ n / ((Fintype.card F : ℝ) - 1) =
      -(1 / ((Fintype.card F : ℝ) - 1)) := by
    ring
  rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hq_sub_pos)]




theorem sawin_deg_one_bound_of_one_le {C₁ : ℝ} (hC₁ : 1 ≤ C₁) {n : ℕ} (hn : 1 ≤ n)
    {Q N : Polynomial F} (hQ : Q ∈ monics F 1) (hcop : IsCoprime Q N) :
    |(∑ f ∈ (monics F n).filter (fun f => Q ∣ N - f), weight f) -
      (Fintype.card F : ℝ) ^ n / polyPhi Q| ≤
      C₁ * (352 * Real.exp 1) ^ (n - 1) * (Fintype.card F : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2) := by
  rw [sawin_deg_one_exact_error hn hQ hcop]
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  have h1 : 1 / ((Fintype.card F : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hexp : (1 : ℝ) ≤ 352 * Real.exp 1 := by
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    linarith
  have hpow1 : (1 : ℝ) ≤ (352 * Real.exp 1) ^ (n - 1) := one_le_pow₀ hexp
  have hpow2 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hprod : (1 : ℝ) ≤ C₁ * (352 * Real.exp 1) ^ (n - 1) *
      (Fintype.card F : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2) := by
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ C₁ * (352 * Real.exp 1) ^ (n - 1) *
            (Fintype.card F : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2) := by
          gcongr
  exact h1.trans hprod



theorem sawinShortDivisorEstimate_deg_one :
    ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
    Odd q → 10^200 < q →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ d : ℕ, 25 ≤ d → ∀ N ∈ monics F d,
      let n := d - 1
      ∀ Q ∈ monics F 1,
        IsCoprime Q N → Squarefree Q →
        |(∑ f ∈ (monics F n).filter (fun f => Q ∣ N - f), weight f) -
          (q : ℝ) ^ n / polyPhi Q| ≤
          C₁ * (352 * Real.exp 1) ^ (n - 1) * (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2) := by
  intro F _ _ q _ _
  refine ⟨1, by norm_num, ?_⟩
  intro d hd N _ n Q hQ hcop _
  exact sawin_deg_one_bound_of_one_le le_rfl (by omega : 1 ≤ d - 1) hQ hcop

end
end PolynomialGoldbach




end
end
