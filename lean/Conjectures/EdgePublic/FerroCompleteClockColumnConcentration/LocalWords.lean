import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.StripContinuation
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Result
import Conjectures.EdgePublic.FerroPressureDifferentiability.FieldSlope

noncomputable section
namespace FCCC.MT

open Filter Matrix NormedSpace Finset Complex
open scoped Classical Topology Matrix.Norms.L2Operator

-- ============================================================================
-- Section 3: Local swap-word algebra, ad_H and Dyson series (uniform in l)
-- ============================================================================

section LocalWords
open FTOD

abbrev Word := List (Z × Z)
abbrev WordSum := List (ℂ × Word)

def wordVerts (p : Word) : Finset Z :=
  p.toFinset.biUnion fun e => {e.1, e.2}

def wordOp (l : ℕ) (p : Word) : CMat (X l → Bool) :=
  toCMat (FSM.T (CD.perm l p))

def evalWS (l : ℕ) (w : WordSum) : CMat (X l → Bool) :=
  (w.map fun q => q.1 • wordOp l q.2).sum

def normWS (w : WordSum) : ℝ :=
  (w.map fun q => ‖q.1‖).sum

def suppWS (w : WordSum) : Finset Z :=
  w.toFinset.biUnion fun q => wordVerts q.2

def unitZ (d : Fin 3) : Z := fun i => if i = d then 1 else 0

def edgeZ (z : Z) (d : Fin 3) : Z × Z := (z, z + unitZ d)

lemma perm_append (l : ℕ) (p q : Word) :
    CD.perm l (p ++ q) = CD.perm l p * CD.perm l q := by
  simp [CD.perm, List.map_append, List.prod_append]

private lemma unit_T_eq {l : ℕ} : FSM.T (1 : Equiv.Perm (X l)) = 1 := by
  ext u v; simp [FSM.T, Matrix.one_apply, eq_comm]

lemma wordOp_nil (l : ℕ) : wordOp l [] = 1 := by
  unfold wordOp toCMat
  rw [show CD.perm l [] = 1 by simp [CD.perm], unit_T_eq]
  exact map_one ((Algebra.ofId ℝ ℂ).mapMatrix)

lemma wordOp_append (l : ℕ) (p q : Word) :
    wordOp l (p ++ q) = wordOp l p * wordOp l q := by
  unfold wordOp toCMat
  rw [perm_append, ← FSM.T_mul, map_mul]

lemma norm_perm_mat (l : ℕ) (σ : Equiv.Perm (X l)) :
    ‖toCMat (FSM.T σ)‖ ≤ 1 := by
  let U : CMat (X l → Bool) := toCMat (FSM.T σ)
  have hU_unit : Uᴴ * U = 1 := by
    have ht : (FSM.T σ)ᵀ * FSM.T σ = 1 := by
      rw [CD.reverse_T, FSM.T_mul, inv_mul_cancel, unit_T_eq]
    have hconj : Uᴴ = toCMat (FSM.T σ)ᵀ := by
      ext i j
      simp [U, toCMat, conjTranspose_apply, Complex.conj_ofReal]
    rw [hconj]
    change (Algebra.ofId ℝ ℂ).mapMatrix (FSM.T σ)ᵀ * (Algebra.ofId ℝ ℂ).mapMatrix (FSM.T σ) = 1
    rw [← map_mul, ht, map_one]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hsq : ‖(Matrix.toEuclideanLin U) v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : @inner ℂ _ _ ((Matrix.toEuclideanLin U) v) ((Matrix.toEuclideanLin U) v) =
        @inner ℂ _ _ v v := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      change (U *ᵥ v.ofLp) ⬝ᵥ star (U *ᵥ v.ofLp) = v.ofLp ⬝ᵥ star v.ofLp
      rw [Matrix.star_mulVec, dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, hU_unit,
        vecMul_one, dotProduct_comm]
    have h2 := congrArg RCLike.re h1
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2
    exact h2
  change ‖(Matrix.toEuclideanLin U) v‖ ≤ ‖v‖
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin U) v), norm_nonneg v]

lemma norm_evalWS_le (l : ℕ) (w : WordSum) : ‖evalWS l w‖ ≤ normWS w := by
  induction w with
  | nil => simp [evalWS, normWS]
  | cons q qs ih =>
    simp only [evalWS, normWS, List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_perm_mat l _)

def incEdges (S : Finset Z) : Finset (Z × Z) :=
  S.biUnion fun z => (Finset.univ : Finset (Fin 3)).biUnion fun d =>
    {edgeZ z d, edgeZ (z - unitZ d) d}

lemma incEdges_card (S : Finset Z) : (incEdges S).card ≤ 6 * S.card := by
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ z ∈ S, ((Finset.univ : Finset (Fin 3)).biUnion fun d =>
        {edgeZ z d, edgeZ (z - unitZ d) d}).card
      ≤ ∑ _z ∈ S, 6 := by
        refine Finset.sum_le_sum fun z _ => (Finset.card_biUnion_le).trans ?_
        calc ∑ d : Fin 3, ({edgeZ z d, edgeZ (z - unitZ d) d} : Finset (Z × Z)).card
            ≤ ∑ _d : Fin 3, 2 := Finset.sum_le_sum fun d _ => Finset.card_le_two
          _ = 6 := by decide
    _ = 6 * S.card := by simp [mul_comm]

lemma incEdges_verts_card {S : Finset Z} {e : Z × Z} (he : e ∈ incEdges S) :
    (S ∪ {e.1, e.2}).card ≤ S.card + 1 := by
  simp only [incEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at he
  obtain ⟨z, hz, d, rfl | rfl⟩ := he
  · have heq : S ∪ {(edgeZ z d).1, (edgeZ z d).2} = insert (z + unitZ d) S := by
      ext x; simp only [edgeZ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | rfl | rfl)
        · exact .inr h
        · exact .inr hz
        · exact .inl rfl
      · rintro (rfl | h)
        · exact .inr (.inr rfl)
        · exact .inl h
    rw [heq]; exact Finset.card_insert_le _ _
  · have heq : S ∪ {(edgeZ (z - unitZ d) d).1, (edgeZ (z - unitZ d) d).2} =
        insert (z - unitZ d) S := by
      ext x; simp only [edgeZ, sub_add_cancel, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | rfl | rfl)
        · exact .inr h
        · exact .inl rfl
        · exact .inr hz
      · rintro (rfl | h)
        · exact .inr (.inl rfl)
        · exact .inl h
    rw [heq]; exact Finset.card_insert_le _ _

lemma md_tip_eq (l : ℕ) (z : Z) (d : Fin 3) :
    FSM.tip (md l z, d) = md l (z + unitZ d) := by
  funext i
  simp [FSM.tip, md, FSM.md, unitZ]

lemma swap_comm_of_disjoint {l : ℕ} {a b c d : X l}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Commute (Equiv.swap a b) (Equiv.swap c d) := by
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases xa : x = a
  · subst xa; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h3 h4]
  by_cases xb : x = b
  · subst xb; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h3 h4,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2]
  by_cases xc : x = c
  · subst xc; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm,
      Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm, Equiv.swap_apply_left]
  by_cases xd : x = d
  · subst xd; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
      Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne xc xd, Equiv.swap_apply_of_ne_of_ne xa xb,
    Equiv.swap_apply_of_ne_of_ne xc xd]

private lemma unitZ_dir (d : Fin 3) :
    (if unitZ d = unitZ 0 then (0 : Fin 3) else if unitZ d = unitZ 1 then 1 else 2) = d := by
  have h01 : unitZ 0 ≠ unitZ 1 := fun h => by have := congrFun h 0; simp [unitZ] at this
  have h02 : unitZ 0 ≠ unitZ 2 := fun h => by have := congrFun h 0; simp [unitZ] at this
  have h12 : unitZ 1 ≠ unitZ 2 := fun h => by have := congrFun h 1; simp [unitZ] at this
  fin_cases d
  · simp
  · simp [h01.symm]
  · simp [h02.symm, h12.symm]

lemma comm_spinH_word (l : ℕ) (β : ℝ) (p : Word)
    (hinj : Set.InjOn (md l) ((wordVerts p ∪ (wordVerts p).biUnion fun z =>
      (Finset.univ : Finset (Fin 3)).biUnion fun d => {z + unitZ d, z - unitZ d}) : Set Z)) :
    let E₀ := incEdges (wordVerts p)
    toCMat (spinH l β) * wordOp l p - wordOp l p * toCMat (spinH l β) =
      evalWS l (E₀.toList.flatMap fun e =>
        [(((β / 2 : ℝ) : ℂ), e :: p), (-(((β / 2 : ℝ) : ℂ)), p ++ [e])]) := by
  intro E₀
  let Hc := toCMat (spinH l β)
  have hH : toCMat (spinH l β) = ∑ i : X l × Fin 3, ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l i)) := by
    unfold toCMat spinH
    rw [map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext u v; simp [Matrix.map_apply]
  rw [hH, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let f := fun e : Z × Z => (md l e.1,
    (if e.2 - e.1 = unitZ 0 then (0 : Fin 3) else if e.2 - e.1 = unitZ 1 then 1 else 2))
  have hdisj (i : X l × Fin 3) (hi : ∀ e ∈ E₀, (md l e.1, if e.2 - e.1 = unitZ 0 then (0 : Fin 3)
      else if e.2 - e.1 = unitZ 1 then 1 else 2) ≠ i) :
      ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l i)) * wordOp l p -
        wordOp l p * (((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l i))) = 0 := by
    have hcomm : Commute (tau l i) (CD.perm l p) := by
      unfold CD.perm
      refine Commute.list_prod_right _ _ fun σ hσ => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hσ
      refine swap_comm_of_disjoint ?_ ?_ ?_ ?_
      · intro h1
        have he1 : e.1 ∈ wordVerts p := by
          simp only [wordVerts, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨e, he, .inl rfl⟩
        have hmem : edgeZ e.1 i.2 ∈ E₀ := by
          simp [E₀, incEdges]; exact ⟨e.1, he1, i.2, .inl rfl⟩
        refine hi (edgeZ e.1 i.2) hmem ?_
        apply Prod.ext h1.symm
        simpa [edgeZ] using unitZ_dir i.2
      · intro h1
        have he2 : e.2 ∈ wordVerts p := by
          simp only [wordVerts, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨e, he, .inr rfl⟩
        have hmem : edgeZ e.2 i.2 ∈ E₀ := by
          simp [E₀, incEdges]; exact ⟨e.2, he2, i.2, .inl rfl⟩
        refine hi (edgeZ e.2 i.2) hmem ?_
        apply Prod.ext h1.symm
        simpa [edgeZ] using unitZ_dir i.2
      · intro h1
        have he1 : e.1 ∈ wordVerts p := by
          simp only [wordVerts, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨e, he, .inl rfl⟩
        have hmem : edgeZ (e.1 - unitZ i.2) i.2 ∈ E₀ := by
          simp [E₀, incEdges]; exact ⟨e.1, he1, i.2, .inr rfl⟩
        refine hi (edgeZ (e.1 - unitZ i.2) i.2) hmem ?_
        have htip : md l (e.1 - unitZ i.2) = i.1 := by
          funext k
          have hk := congrFun h1 k
          simp only [FSM.tip, md, FSM.md, unitZ, Pi.sub_apply, Int.cast_sub] at hk ⊢
          split_ifs at hk ⊢ <;> (push_cast at hk ⊢; linear_combination -hk)
        apply Prod.ext htip
        simpa [edgeZ] using unitZ_dir i.2
      · intro h1
        have he2 : e.2 ∈ wordVerts p := by
          simp only [wordVerts, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨e, he, .inr rfl⟩
        have hmem : edgeZ (e.2 - unitZ i.2) i.2 ∈ E₀ := by
          simp [E₀, incEdges]; exact ⟨e.2, he2, i.2, .inr rfl⟩
        refine hi (edgeZ (e.2 - unitZ i.2) i.2) hmem ?_
        have htip : md l (e.2 - unitZ i.2) = i.1 := by
          funext k
          have hk := congrFun h1 k
          simp only [FSM.tip, md, FSM.md, unitZ, Pi.sub_apply, Int.cast_sub] at hk ⊢
          split_ifs at hk ⊢ <;> (push_cast at hk ⊢; linear_combination -hk)
        apply Prod.ext htip
        simpa [edgeZ] using unitZ_dir i.2
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    have hmc : toCMat (FSM.T (tau l i)) * wordOp l p = wordOp l p * toCMat (FSM.T (tau l i)) := by
      unfold wordOp toCMat
      rw [← map_mul, ← map_mul, FSM.T_mul, FSM.T_mul, hcomm.eq]
    rw [hmc, sub_self, smul_zero]
  have hf_inj : Set.InjOn f (E₀ : Set (Z × Z)) := by
    intro e1 h1 e2 h2 heq
    have hmem_v (e : Z × Z) (he : e ∈ E₀) :
        e.1 ∈ wordVerts p ∪ (wordVerts p).biUnion fun z =>
          (Finset.univ : Finset (Fin 3)).biUnion fun d => {z + unitZ d, z - unitZ d} := by
      simp only [E₀, incEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at he
      obtain ⟨z, hz, d, rfl | rfl⟩ := he
      · exact Finset.mem_union_left _ hz
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hz,
          Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, by simp [edgeZ]⟩⟩)
    have hdir (e : Z × Z) (he : e ∈ E₀) :
        ∃ d : Fin 3, e.2 = e.1 + unitZ d ∧
          (if e.2 - e.1 = unitZ 0 then (0 : Fin 3) else if e.2 - e.1 = unitZ 1 then 1 else 2) = d := by
      simp only [E₀, incEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at he
      obtain ⟨z, _, d, rfl | rfl⟩ := he
      · exact ⟨d, rfl, by simpa [edgeZ] using unitZ_dir d⟩
      · exact ⟨d, rfl, by simpa [edgeZ] using unitZ_dir d⟩
    have hx := hinj (by simpa [Finset.coe_union] using Finset.mem_coe.mpr (hmem_v e1 h1))
      (by simpa [Finset.coe_union] using Finset.mem_coe.mpr (hmem_v e2 h2))
      (congrArg Prod.fst heq)
    obtain ⟨d1, hd1, hf1⟩ := hdir e1 h1
    obtain ⟨d2, hd2, hf2⟩ := hdir e2 h2
    have hde : d1 = d2 := by
      have := congrArg Prod.snd heq; simp only [f, hf1, hf2] at this; exact this
    exact Prod.ext hx (by rw [hd1, hd2, hx, hde])
  have hsum_eq :
      ∑ i : X l × Fin 3, (((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l i)) * wordOp l p -
        wordOp l p * (((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l i)))) =
      ∑ e ∈ E₀, (((β / 2 : ℝ) : ℂ) • wordOp l (e :: p) -
        ((β / 2 : ℝ) : ℂ) • wordOp l (p ++ [e])) := by
    rw [← Finset.sum_subset (Finset.subset_univ (E₀.image f))]
    · rw [Finset.sum_image hf_inj]
      refine Finset.sum_congr rfl fun e he => ?_
      have htau : tau l (f e) = CD.perm l [e] := by
        simp only [E₀, incEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at he
        obtain ⟨z, _, d, rfl | rfl⟩ := he
        · simp [f, tau, FSM.tau, CD.perm, edgeZ, unitZ_dir d, md_tip_eq]
        · simp [f, tau, FSM.tau, CD.perm, edgeZ, unitZ_dir d, md_tip_eq]
      rw [Matrix.smul_mul, Matrix.mul_smul, htau]
      simp only [show e :: p = [e] ++ p from rfl, wordOp_append]
      simp [wordOp]
    · intro i _ hi
      apply hdisj
      intro e he hfe
      exact hi (Finset.mem_image.mpr ⟨e, he, hfe⟩)
  rw [hsum_eq]
  have heval_fm (s : List (Z × Z)) :
      evalWS l (s.flatMap fun e =>
        [(((β / 2 : ℝ) : ℂ), e :: p), (-(((β / 2 : ℝ) : ℂ)), p ++ [e])]) =
      (s.map fun e => ((β / 2 : ℝ) : ℂ) • wordOp l (e :: p) -
        ((β / 2 : ℝ) : ℂ) • wordOp l (p ++ [e])).sum := by
    induction s with
    | nil => simp [evalWS]
    | cons e es ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, evalWS, List.map_append,
        List.sum_append, List.map_nil, List.sum_nil, add_zero, neg_smul, ← sub_eq_add_neg] at ih ⊢
      rw [ih]
  rw [heval_fm]
  exact (Finset.sum_map_toList E₀ _).symm

def adWStep (β : ℝ) (w : WordSum) : WordSum :=
  w.flatMap fun q =>
    (incEdges (wordVerts q.2)).toList.flatMap fun e =>
      [(q.1 * ((β / 2 : ℝ) : ℂ), e :: q.2), (-(q.1 * ((β / 2 : ℝ) : ℂ)), q.2 ++ [e])]

def adW (β : ℝ) : ℕ → WordSum → WordSum
  | 0, w => w
  | k + 1, w => adW β k (adWStep β w)

def rightMulW (β : ℝ) (B : Finset (Z × Z)) (w : WordSum) : WordSum :=
  w.flatMap fun q => B.toList.map fun e => (-(q.1 * ((β / 2 : ℝ) : ℂ)), q.2 ++ [e])

def negAdWStep (β : ℝ) (w : WordSum) : WordSum :=
  w.flatMap fun q =>
    (incEdges (wordVerts q.2)).toList.flatMap fun e =>
      [(q.1 * ((β / 2 : ℝ) : ℂ), q.2 ++ [e]), (-(q.1 * ((β / 2 : ℝ) : ℂ)), e :: q.2)]

def dysonW (β : ℝ) (B : Finset (Z × Z)) : ℕ → WordSum
  | 0 => [((1 : ℂ), [])]
  | k + 1 => negAdWStep β (dysonW β B k) ++ rightMulW β B (dysonW β B k)

lemma evalWS_append (l : ℕ) (w1 w2 : WordSum) :
    evalWS l (w1 ++ w2) = evalWS l w1 + evalWS l w2 := by
  simp [evalWS, List.map_append, List.sum_append]

lemma normWS_append (w1 w2 : WordSum) :
    normWS (w1 ++ w2) = normWS w1 + normWS w2 := by
  simp [normWS, List.map_append, List.sum_append]

def growVerts (S : Finset Z) : ℕ → Finset Z
  | 0 => S
  | k + 1 => growVerts S k ∪ (growVerts S k).biUnion fun z =>
      (Finset.univ : Finset (Fin 3)).biUnion fun d => {z + unitZ d, z - unitZ d}

lemma growVerts_mono (S : Finset Z) (k : ℕ) : S ⊆ growVerts S k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact ih.trans Finset.subset_union_left

lemma growVerts_le (S : Finset Z) {a b : ℕ} (h : a ≤ b) :
    growVerts S a ⊆ growVerts S b := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma growVerts_incEdge {S : Finset Z} {k : ℕ} {e : Z × Z}
    (he : e ∈ incEdges (growVerts S k)) :
    e.1 ∈ growVerts S (k + 1) ∧ e.2 ∈ growVerts S (k + 1) := by
  simp only [incEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at he
  obtain ⟨z, hz, d, rfl | rfl⟩ := he
  · constructor
    · exact Finset.mem_union_left _ hz
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hz,
        Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, by simp [edgeZ]⟩⟩)
  · constructor
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hz,
        Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, by simp [edgeZ]⟩⟩)
    · exact by
        have : z ∈ growVerts S (k + 1) := Finset.mem_union_left _ hz
        simpa [edgeZ, sub_add_cancel] using this

lemma growVerts_add (S : Finset Z) (a b : ℕ) :
    growVerts (growVerts S a) b = growVerts S (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    change growVerts (growVerts S a) b ∪ _ = growVerts S (a + b) ∪ _
    rw [ih]; rfl

lemma md_injOn_eventually (S : Finset Z) :
    ∀ᶠ l : ℕ in atTop, Set.InjOn (md l) (S : Set Z) := by
  have hi : ∀ᶠ l : ℕ in atTop, ∀ a ∈ S, ∀ b ∈ S, md l a = md l b → a = b := by
    refine S.eventually_all.mpr fun a _ => S.eventually_all.mpr fun b _ => ?_
    by_cases h : a = b
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [md_ne_eventually h] with l hl he
    exact (hl he).elim
  exact hi.mono fun _ h _ ha _ hb => h _ ha _ hb

lemma normWS_adWStep (β : ℝ) (hb : 0 < β) (s : ℕ) (w : WordSum)
    (hs : ∀ q ∈ w, (wordVerts q.2).card ≤ s) :
    normWS (adWStep β w) ≤ (6 * β * (s : ℝ)) * normWS w := by
  induction w with
  | nil => simp [adWStep, normWS]
  | cons q qs ih =>
    rw [adWStep, List.flatMap_cons, normWS_append, show normWS (q :: qs) = ‖q.1‖ + normWS qs from rfl]
    have hhead : normWS ((incEdges (wordVerts q.2)).toList.flatMap fun e =>
        [(q.1 * ((β / 2 : ℝ) : ℂ), e :: q.2), (-(q.1 * ((β / 2 : ℝ) : ℂ)), q.2 ++ [e])]) ≤
        (6 * β * (s : ℝ)) * ‖q.1‖ := by
      have aux (L : List (Z × Z)) :
          normWS (L.flatMap fun e =>
            [(q.1 * ((β / 2 : ℝ) : ℂ), e :: q.2), (-(q.1 * ((β / 2 : ℝ) : ℂ)), q.2 ++ [e])]) =
          (L.length : ℝ) * (β * ‖q.1‖) := by
        induction L with
        | nil => simp [normWS]
        | cons e es ihL =>
          rw [List.flatMap_cons, normWS_append, ihL, List.length_cons, Nat.cast_add, Nat.cast_one]
          simp only [normWS, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero,
            norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
          rw [show |(2 : ℝ)| = 2 by norm_num]
          ring
      rw [aux, Finset.length_toList]
      have hc : ((incEdges (wordVerts q.2)).card : ℝ) ≤ 6 * (s : ℝ) := by
        have := (incEdges_card (wordVerts q.2)).trans
          (Nat.mul_le_mul_left 6 (hs q (List.mem_cons_self ..)))
        exact_mod_cast this
      calc ((incEdges (wordVerts q.2)).card : ℝ) * (β * ‖q.1‖)
          ≤ (6 * (s : ℝ)) * (β * ‖q.1‖) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (6 * β * (s : ℝ)) * ‖q.1‖ := by ring
    have htail := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    calc normWS ((incEdges (wordVerts q.2)).toList.flatMap fun e =>
            [(q.1 * ((β / 2 : ℝ) : ℂ), e :: q.2), (-(q.1 * ((β / 2 : ℝ) : ℂ)), q.2 ++ [e])]) +
          normWS (adWStep β qs)
        ≤ (6 * β * (s : ℝ)) * ‖q.1‖ + (6 * β * (s : ℝ)) * normWS qs := add_le_add hhead htail
      _ = (6 * β * (s : ℝ)) * (‖q.1‖ + normWS qs) := by ring

lemma adWStep_verts (β : ℝ) (s : ℕ) (w : WordSum)
    (hs : ∀ q ∈ w, (wordVerts q.2).card ≤ s) :
    ∀ r ∈ adWStep β w, (wordVerts r.2).card ≤ s + 1 := by
  intro r hr
  simp only [adWStep, List.mem_flatMap, Finset.mem_toList, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  obtain ⟨q, hq, e, he, rfl | rfl⟩ := hr
  · have hv : wordVerts (e :: q.2) = wordVerts q.2 ∪ {e.1, e.2} := by
      ext x; simp [wordVerts]
    rw [hv]
    exact (incEdges_verts_card he).trans (Nat.add_le_add_right (hs q hq) 1)
  · have hv : wordVerts (q.2 ++ [e]) = wordVerts q.2 ∪ {e.1, e.2} := by
      ext x; simp [wordVerts]
    rw [hv]
    exact (incEdges_verts_card he).trans (Nat.add_le_add_right (hs q hq) 1)

lemma evalWS_adWStep (l : ℕ) (β : ℝ) (w : WordSum) (S : Finset Z)
    (hsub : ∀ q ∈ w, wordVerts q.2 ⊆ S)
    (hinj : Set.InjOn (md l) ((S ∪ S.biUnion fun z =>
      (Finset.univ : Finset (Fin 3)).biUnion fun d => {z + unitZ d, z - unitZ d}) : Set Z)) :
    evalWS l (adWStep β w) = toCMat (spinH l β) * evalWS l w - evalWS l w * toCMat (spinH l β) := by
  induction w with
  | nil => simp [adWStep, evalWS]
  | cons q qs ih =>
    rw [adWStep, List.flatMap_cons, evalWS_append,
      show evalWS l (q :: qs) = q.1 • wordOp l q.2 + evalWS l qs from rfl]
    have hq_sub : wordVerts q.2 ⊆ S := hsub q (List.mem_cons_self ..)
    have hq_inj : Set.InjOn (md l) ((wordVerts q.2 ∪ (wordVerts q.2).biUnion fun z =>
        (Finset.univ : Finset (Fin 3)).biUnion fun d => {z + unitZ d, z - unitZ d}) : Set Z) :=
      hinj.mono (by
        intro x hx
        simp only [Set.mem_union, Finset.mem_coe, Finset.mem_biUnion] at hx ⊢
        rcases hx with h | ⟨z, hz, hd⟩
        · exact .inl (hq_sub h)
        · exact .inr ⟨z, hq_sub hz, hd⟩)
    have hhead : evalWS l ((incEdges (wordVerts q.2)).toList.flatMap fun e =>
        [(q.1 * ((β / 2 : ℝ) : ℂ), e :: q.2), (-(q.1 * ((β / 2 : ℝ) : ℂ)), q.2 ++ [e])]) =
        q.1 • (toCMat (spinH l β) * wordOp l q.2 - wordOp l q.2 * toCMat (spinH l β)) := by
      rw [comm_spinH_word l β q.2 hq_inj]
      generalize (incEdges (wordVerts q.2)).toList = L
      induction L with
      | nil => simp [evalWS]
      | cons e es ihL =>
        simp only [List.flatMap_cons, evalWS, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.map_nil, List.sum_nil, add_zero, smul_add, mul_smul, neg_smul,
          smul_neg] at ihL ⊢
        rw [ihL]
    rw [hhead, show evalWS l (List.flatMap (fun q =>
        (incEdges (wordVerts q.2)).toList.flatMap fun e =>
          [(q.1 * ((β / 2 : ℝ) : ℂ), e :: q.2), (-(q.1 * ((β / 2 : ℝ) : ℂ)), q.2 ++ [e])]) qs) =
        evalWS l (adWStep β qs) from rfl,
      ih (fun r hr => hsub r (List.mem_cons_of_mem _ hr))]
    rw [mul_add, add_mul, smul_sub, Matrix.mul_smul, Matrix.smul_mul]
    abel

lemma normWS_negAdWStep (β : ℝ) (hb : 0 < β) (s : ℕ) (w : WordSum)
    (hs : ∀ q ∈ w, (wordVerts q.2).card ≤ s) :
    normWS (negAdWStep β w) ≤ (6 * β * (s : ℝ)) * normWS w := by
  induction w with
  | nil => simp [negAdWStep, normWS]
  | cons q qs ih =>
    rw [negAdWStep, List.flatMap_cons, normWS_append, show normWS (q :: qs) = ‖q.1‖ + normWS qs from rfl]
    have hhead : normWS ((incEdges (wordVerts q.2)).toList.flatMap fun e =>
        [(q.1 * ((β / 2 : ℝ) : ℂ), q.2 ++ [e]), (-(q.1 * ((β / 2 : ℝ) : ℂ)), e :: q.2)]) ≤
        (6 * β * (s : ℝ)) * ‖q.1‖ := by
      have aux (L : List (Z × Z)) :
          normWS (L.flatMap fun e =>
            [(q.1 * ((β / 2 : ℝ) : ℂ), q.2 ++ [e]), (-(q.1 * ((β / 2 : ℝ) : ℂ)), e :: q.2)]) =
          (L.length : ℝ) * (β * ‖q.1‖) := by
        induction L with
        | nil => simp [normWS]
        | cons e es ihL =>
          rw [List.flatMap_cons, normWS_append, ihL, List.length_cons, Nat.cast_add, Nat.cast_one]
          simp only [normWS, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero,
            norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
          rw [show |(2 : ℝ)| = 2 by norm_num]
          ring
      rw [aux, Finset.length_toList]
      have hc : ((incEdges (wordVerts q.2)).card : ℝ) ≤ 6 * (s : ℝ) := by
        have := (incEdges_card (wordVerts q.2)).trans
          (Nat.mul_le_mul_left 6 (hs q (List.mem_cons_self ..)))
        exact_mod_cast this
      calc ((incEdges (wordVerts q.2)).card : ℝ) * (β * ‖q.1‖)
          ≤ (6 * (s : ℝ)) * (β * ‖q.1‖) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (6 * β * (s : ℝ)) * ‖q.1‖ := by ring
    have htail := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    calc normWS ((incEdges (wordVerts q.2)).toList.flatMap fun e =>
            [(q.1 * ((β / 2 : ℝ) : ℂ), q.2 ++ [e]), (-(q.1 * ((β / 2 : ℝ) : ℂ)), e :: q.2)]) +
          normWS (negAdWStep β qs)
        ≤ (6 * β * (s : ℝ)) * ‖q.1‖ + (6 * β * (s : ℝ)) * normWS qs := add_le_add hhead htail
      _ = (6 * β * (s : ℝ)) * (‖q.1‖ + normWS qs) := by ring

lemma evalWS_negAdWStep (l : ℕ) (β : ℝ) (w : WordSum) (S : Finset Z)
    (hsub : ∀ q ∈ w, wordVerts q.2 ⊆ S)
    (hinj : Set.InjOn (md l) ((S ∪ S.biUnion fun z =>
      (Finset.univ : Finset (Fin 3)).biUnion fun d => {z + unitZ d, z - unitZ d}) : Set Z)) :
    evalWS l (negAdWStep β w) = evalWS l w * toCMat (spinH l β) - toCMat (spinH l β) * evalWS l w := by
  have heq (x : WordSum) : evalWS l (negAdWStep β x) = -evalWS l (adWStep β x) := by
    induction x with
    | nil => simp [negAdWStep, adWStep, evalWS]
    | cons q qs ih =>
      simp only [negAdWStep, adWStep, List.flatMap_cons, evalWS_append, neg_add]
      rw [show evalWS l (List.flatMap (fun q => (incEdges (wordVerts q.2)).toList.flatMap fun e =>
          [(q.1 * ((β / 2 : ℝ) : ℂ), q.2 ++ [e]), (-(q.1 * ((β / 2 : ℝ) : ℂ)), e :: q.2)]) qs) =
          evalWS l (negAdWStep β qs) from rfl, ih]
      change _ + -evalWS l (adWStep β qs) = _ + -evalWS l (adWStep β qs)
      refine congrArg (· + -evalWS l (adWStep β qs)) ?_
      generalize (incEdges (wordVerts q.2)).toList = L
      induction L with
      | nil => simp [evalWS]
      | cons e es ihL =>
        simp only [List.flatMap_cons, evalWS, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.map_nil, List.sum_nil, add_zero, neg_smul, neg_add] at ihL ⊢
        rw [ihL]; abel
  rw [heq, evalWS_adWStep l β w S hsub hinj, neg_sub]

lemma negAdWStep_sub_grow (β : ℝ) (S : Finset Z) (w : WordSum)
    (hsub : ∀ q ∈ w, wordVerts q.2 ⊆ S) :
    ∀ q ∈ negAdWStep β w, wordVerts q.2 ⊆ growVerts S 1 := by
  intro q hq
  simp only [negAdWStep, List.mem_flatMap, Finset.mem_toList, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  obtain ⟨p, hp, e, he, rfl | rfl⟩ := hq
  · have he' : e ∈ incEdges S := by
      simp only [incEdges, Finset.mem_biUnion] at he ⊢
      obtain ⟨z, hz, rest⟩ := he; exact ⟨z, hsub p hp hz, rest⟩
    obtain ⟨h1, h2⟩ := growVerts_incEdge (k := 0) he'
    intro x hx
    simp only [wordVerts, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨e', hmem | hEq, hx'⟩
    · exact growVerts_mono S 1 (hsub p hp (by
        simp only [wordVerts, Finset.mem_biUnion, List.mem_toFinset]
        exact ⟨e', List.mem_toFinset.mp hmem, by simpa using hx'⟩))
    · rcases hEq with rfl | hF
      · rcases hx' with hx1 | hx2
        · rw [hx1]; exact h1
        · rw [hx2]; exact h2
      · cases hF
  · have he' : e ∈ incEdges S := by
      simp only [incEdges, Finset.mem_biUnion] at he ⊢
      obtain ⟨z, hz, rest⟩ := he; exact ⟨z, hsub p hp hz, rest⟩
    obtain ⟨h1, h2⟩ := growVerts_incEdge (k := 0) he'
    intro x hx
    simp only [wordVerts, List.toFinset_cons, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with ⟨e', rfl | hmem, hx'⟩
    · rcases hx' with hx1 | hx2
      · rw [hx1]; exact h1
      · rw [hx2]; exact h2
    · exact growVerts_mono S 1 (hsub p hp (by
        simp only [wordVerts, Finset.mem_biUnion, List.mem_toFinset]
        exact ⟨e', List.mem_toFinset.mp hmem, by simpa using hx'⟩))

lemma negAdWStep_verts (β : ℝ) (s : ℕ) (w : WordSum)
    (hs : ∀ q ∈ w, (wordVerts q.2).card ≤ s) :
    ∀ r ∈ negAdWStep β w, (wordVerts r.2).card ≤ s + 1 := by
  intro r hr
  simp only [negAdWStep, List.mem_flatMap, Finset.mem_toList, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  obtain ⟨q, hq, e, he, rfl | rfl⟩ := hr
  · have hv : wordVerts (q.2 ++ [e]) = wordVerts q.2 ∪ {e.1, e.2} := by
      ext x; simp [wordVerts]
    rw [hv]; exact (incEdges_verts_card he).trans (Nat.add_le_add_right (hs q hq) 1)
  · have hv : wordVerts (e :: q.2) = wordVerts q.2 ∪ {e.1, e.2} := by
      ext x; simp [wordVerts]
    rw [hv]; exact (incEdges_verts_card he).trans (Nat.add_le_add_right (hs q hq) 1)

lemma choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n :=
  calc Nat.choose n k ≤ ∑ i ∈ Finset.range (n + 1), Nat.choose n i := by
        by_cases h : k ≤ n
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    _ = 2 ^ n := Nat.sum_range_choose n

lemma rising_div_fact_le (s k : ℕ) :
    ((Finset.range k).prod (fun j => s + j) : ℝ) / (k.factorial : ℝ) ≤ (2 : ℝ) ^ (s + k) := by
  have hnat : (Finset.range k).prod (fun j => s + j) ≤ Nat.choose (s + k) k * k.factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ]
      have h1 := Nat.mul_le_mul_right (s + k) ih
      refine h1.trans ?_
      have h2 : Nat.choose (s + k) k * (s + k) ≤ (k + 1) * Nat.choose (s + k + 1) (k + 1) := by
        have hch' : Nat.choose (s + k) (k + 1) * (k + 1) = Nat.choose (s + k) k * s := by
          have := Nat.choose_succ_right_eq (s + k) k
          have hs : s + k - k = s := by omega
          rwa [hs] at this
        have hsum : Nat.choose (s + k + 1) (k + 1) =
            Nat.choose (s + k) k + Nat.choose (s + k) (k + 1) := Nat.choose_succ_succ (s + k) k
        have hsub1 : Nat.choose (s + k) k * (s + k) =
            Nat.choose (s + k) k * s + Nat.choose (s + k) k * k := by ring
        have hle2 : Nat.choose (s + k) k * k ≤ Nat.choose (s + k) k * (k + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ k)
        calc Nat.choose (s + k) k * (s + k)
            = Nat.choose (s + k) k * s + Nat.choose (s + k) k * k := hsub1
          _ ≤ Nat.choose (s + k) (k + 1) * (k + 1) + Nat.choose (s + k) k * (k + 1) := by
              rw [hch']; exact Nat.add_le_add_left hle2 _
          _ = (k + 1) * Nat.choose (s + k + 1) (k + 1) := by rw [hsum]; ring
      calc Nat.choose (s + k) k * k.factorial * (s + k)
          = (Nat.choose (s + k) k * (s + k)) * k.factorial := by ring
        _ ≤ ((k + 1) * Nat.choose (s + k + 1) (k + 1)) * k.factorial :=
            Nat.mul_le_mul_right _ h2
        _ = Nat.choose (s + (k + 1)) (k + 1) * ((k + 1) * k.factorial) := by
            rw [Nat.add_assoc]; ring
  have hcast : ((Finset.range k).prod (fun j => s + j) : ℝ) ≤
      (Nat.choose (s + k) k : ℝ) * (k.factorial : ℝ) := by exact_mod_cast hnat
  have hf_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf_pos]
  calc ((Finset.range k).prod (fun j => s + j) : ℝ)
      ≤ (Nat.choose (s + k) k : ℝ) * (k.factorial : ℝ) := hcast
    _ ≤ (2 : ℝ) ^ (s + k) * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast choose_le_two_pow (s + k) k) hf_pos.le

lemma adWStep_sub_grow (β : ℝ) (S : Finset Z) (w : WordSum)
    (hsub : ∀ q ∈ w, wordVerts q.2 ⊆ S) :
    ∀ q ∈ adWStep β w, wordVerts q.2 ⊆ growVerts S 1 := by
  intro q hq
  simp only [adWStep, List.mem_flatMap, Finset.mem_toList, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  obtain ⟨p, hp, e, he, rfl | rfl⟩ := hq
  · have he' : e ∈ incEdges S := by
      simp only [incEdges, Finset.mem_biUnion] at he ⊢
      obtain ⟨z, hz, rest⟩ := he; exact ⟨z, hsub p hp hz, rest⟩
    obtain ⟨h1, h2⟩ := growVerts_incEdge (k := 0) he'
    intro x hx
    simp only [wordVerts, List.toFinset_cons, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with ⟨e', rfl | hmem, hx'⟩
    · rcases hx' with rfl | rfl <;> assumption
    · exact growVerts_mono S 1 (hsub p hp (by
        simp only [wordVerts, Finset.mem_biUnion, List.mem_toFinset]
        exact ⟨e', List.mem_toFinset.mp hmem, by simpa using hx'⟩))
  · have he' : e ∈ incEdges S := by
      simp only [incEdges, Finset.mem_biUnion] at he ⊢
      obtain ⟨z, hz, rest⟩ := he; exact ⟨z, hsub p hp hz, rest⟩
    obtain ⟨h1, h2⟩ := growVerts_incEdge (k := 0) he'
    intro x hx
    simp only [wordVerts, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨e', hmem | hEq, hx'⟩
    · exact growVerts_mono S 1 (hsub p hp (by
        simp only [wordVerts, Finset.mem_biUnion, List.mem_toFinset]
        exact ⟨e', List.mem_toFinset.mp hmem, by simpa using hx'⟩))
    · rcases hEq with rfl | hF
      · rcases hx' with hx1 | hx2
        · rw [hx1]; exact h1
        · rw [hx2]; exact h2
      · cases hF

lemma adW_verts (β : ℝ) (S : Finset Z) (s : ℕ) (w : WordSum)
    (hsub : ∀ q ∈ w, wordVerts q.2 ⊆ S) (hc : ∀ q ∈ w, (wordVerts q.2).card ≤ s) :
    ∀ k : ℕ, ∀ r ∈ adW β k w,
      wordVerts r.2 ⊆ growVerts S k ∧ (wordVerts r.2).card ≤ s + k := by
  intro k
  induction k generalizing S s w with
  | zero => intro r hr; exact ⟨hsub r hr, by simpa using hc r hr⟩
  | succ k ih =>
    intro r hr
    have hres := ih (growVerts S 1) (s + 1) (adWStep β w)
      (adWStep_sub_grow β S w hsub) (adWStep_verts β s w hc) r hr
    rw [growVerts_add, show 1 + k = k + 1 by omega] at hres
    exact ⟨hres.1, by omega⟩

lemma normWS_adW (β : ℝ) (hb : 0 < β) (s : ℕ) (w : WordSum)
    (hc : ∀ q ∈ w, (wordVerts q.2).card ≤ s) :
    ∀ k : ℕ, normWS (adW β k w) ≤
      (6 * β) ^ k * ((Finset.range k).prod fun j => (s + j : ℝ)) * normWS w := by
  intro k
  induction k generalizing s w with
  | zero => simp [adW]
  | succ k ih =>
    have h1 := ih (s + 1) (adWStep β w) (adWStep_verts β s w hc)
    have h2 := normWS_adWStep β hb s w hc
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    rw [Finset.prod_range_succ', Nat.cast_add, Nat.cast_zero, add_zero, pow_succ']
    have hpeq : (∏ j ∈ Finset.range k, ((s + 1 + j : ℕ) : ℝ)) =
        ∏ j ∈ Finset.range k, ((s + (j + 1) : ℕ) : ℝ) :=
      Finset.prod_congr rfl fun j _ => by congr 1; omega
    push_cast at hpeq ⊢
    rw [show (∏ j ∈ Finset.range k, ((s : ℝ) + 1 + (j : ℝ))) =
        ∏ j ∈ Finset.range k, ((s : ℝ) + ((j : ℝ) + 1)) from
      Finset.prod_congr rfl fun j _ => by ring]
    ring

lemma evalWS_adW (l : ℕ) (β : ℝ) (S : Finset Z) (w : WordSum) (k : ℕ)
    (hsub : ∀ q ∈ w, wordVerts q.2 ⊆ S)
    (hinj : Set.InjOn (md l) (growVerts S (k + 1) : Set Z)) :
    let H := toCMat (spinH l β)
    let ad : CMat (X l → Bool) → CMat (X l → Bool) := fun A => H * A - A * H
    evalWS l (adW β k w) = ad^[k] (evalWS l w) := by
  intro H ad
  induction k generalizing S w with
  | zero => simp [adW]
  | succ k ih =>
    · have hih := ih (growVerts S 1) (adWStep β w) (adWStep_sub_grow β S w hsub)
        (by rwa [growVerts_add, show 1 + (k + 1) = k + 2 by omega])
      rw [adW, hih, Function.iterate_succ_apply]
      congr 1
      exact evalWS_adWStep l β w S hsub (hinj.mono (by
        have hle := growVerts_le S (by omega : 1 ≤ k + 2)
        intro x hx; exact hle (by simpa [growVerts] using hx)))

lemma normWS_rightMulW (β : ℝ) (hb : 0 < β) (B : Finset (Z × Z)) (w : WordSum) :
    normWS (rightMulW β B w) ≤ ((B.card : ℝ) * (β / 2)) * normWS w := by
  induction w with
  | nil => simp [rightMulW, normWS]
  | cons q qs ih =>
    rw [rightMulW, List.flatMap_cons, normWS_append, show normWS (q :: qs) = ‖q.1‖ + normWS qs from rfl]
    have hhead : normWS (B.toList.map fun e => (-(q.1 * ((β / 2 : ℝ) : ℂ)), q.2 ++ [e])) =
        (B.card : ℝ) * (β / 2) * ‖q.1‖ := by
      have aux (L : List (Z × Z)) :
          normWS (L.map fun e => (-(q.1 * ((β / 2 : ℝ) : ℂ)), q.2 ++ [e])) =
          (L.length : ℝ) * (β / 2 * ‖q.1‖) := by
        induction L with
        | nil => simp [normWS]
        | cons e es ihL =>
          simp only [List.map_cons, normWS, List.sum_cons, norm_neg, norm_mul, norm_div,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
            List.length_cons, Nat.cast_add, Nat.cast_one] at ihL ⊢
          rw [show |(2 : ℝ)| = 2 by norm_num]
          linarith [ihL]
      rw [aux, Finset.length_toList]; ring
    change normWS (B.toList.map fun e => (-(q.1 * ((β / 2 : ℝ) : ℂ)), q.2 ++ [e])) +
      normWS (rightMulW β B qs) ≤ _
    linarith

lemma dysonW_props (β : ℝ) (hb : 0 < β) (B : Finset (Z × Z)) :
    let BV : Finset Z := B.biUnion fun e => {e.1, e.2}
    let s₀ : ℕ := BV.card + B.card
    ∀ k : ℕ,
      (∀ q ∈ dysonW β B k, wordVerts q.2 ⊆ growVerts BV k) ∧
      (∀ q ∈ dysonW β B k, (wordVerts q.2).card ≤ s₀ + 2 * k) ∧
      normWS (dysonW β B k) ≤ (12 * β) ^ k * ((Finset.range k).prod fun j => (s₀ + 1 + j : ℝ)) := by
  intro BV s₀ k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro q hq; simp [dysonW] at hq; subst hq; simp [wordVerts]
    · intro q hq; simp [dysonW] at hq; subst hq; simp [wordVerts]
    · simp [dysonW, normWS]
  | succ k ih =>
    obtain ⟨hsub, hc, hn⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      simp only [dysonW, List.mem_append] at hq
      rcases hq with h1 | h2
      · have := negAdWStep_sub_grow β (growVerts BV k) (dysonW β B k) hsub q h1
        rwa [growVerts_add] at this
      · simp only [rightMulW, List.mem_flatMap, Finset.mem_toList, List.mem_map] at h2
        obtain ⟨p, hp, e, he, rfl⟩ := h2
        intro x hx
        simp only [wordVerts, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with ⟨e', hmem | hEq, hx'⟩
        · exact growVerts_le BV (Nat.le_succ k)
            (hsub p hp (by simp only [wordVerts, Finset.mem_biUnion, List.mem_toFinset]; exact ⟨e', List.mem_toFinset.mp hmem, by simpa using hx'⟩))
        · rcases hEq with rfl | hF
          · exact growVerts_mono BV (k + 1) (Finset.mem_biUnion.mpr ⟨e', he, by simpa using hx'⟩)
          · cases hF
    · intro q hq
      simp only [dysonW, List.mem_append] at hq
      rcases hq with h1 | h2
      · have := negAdWStep_verts β (s₀ + 2 * k) (dysonW β B k) hc q h1; omega
      · simp only [rightMulW, List.mem_flatMap, Finset.mem_toList, List.mem_map] at h2
        obtain ⟨p, hp, e, _, rfl⟩ := h2
        have hv : wordVerts (p.2 ++ [e]) = wordVerts p.2 ∪ {e.1, e.2} := by
          ext x; simp [wordVerts]
        have hle := (Finset.card_union_le (wordVerts p.2) {e.1, e.2}).trans
          (Nat.add_le_add_left Finset.card_le_two _)
        have := hc p hp
        rw [hv]; omega
    · rw [dysonW, normWS_append]
      have h1 := normWS_negAdWStep β hb (s₀ + 2 * k) (dysonW β B k) hc
      have h2 := normWS_rightMulW β hb B (dysonW β B k)
      have hstep : 6 * β * ((s₀ + 2 * k : ℕ) : ℝ) + (B.card : ℝ) * (β / 2) ≤
          12 * β * ((s₀ + 1 + k : ℕ) : ℝ) := by
        push_cast
        have hb0 : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
        have hs0 : (B.card : ℝ) ≤ (s₀ : ℝ) := by dsimp [s₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) BV.card]
        nlinarith [hb, hb0, hs0, Nat.cast_nonneg (α := ℝ) k]
      have hnn : 0 ≤ normWS (dysonW β B k) := by
        generalize dysonW β B k = L
        induction L with
        | nil => simp [normWS]
        | cons q qs ihL =>
          simp only [normWS, List.map_cons, List.sum_cons]
          exact add_nonneg (norm_nonneg _) ihL
      have hsum : normWS (negAdWStep β (dysonW β B k)) + normWS (rightMulW β B (dysonW β B k)) ≤
          (12 * β * ((s₀ + 1 + k : ℕ) : ℝ)) * normWS (dysonW β B k) :=
        calc normWS (negAdWStep β (dysonW β B k)) + normWS (rightMulW β B (dysonW β B k))
            ≤ 6 * β * ((s₀ + 2 * k : ℕ) : ℝ) * normWS (dysonW β B k) +
                (B.card : ℝ) * (β / 2) * normWS (dysonW β B k) := add_le_add h1 h2
          _ = (6 * β * ((s₀ + 2 * k : ℕ) : ℝ) + (B.card : ℝ) * (β / 2)) * normWS (dysonW β B k) := by
                ring
          _ ≤ (12 * β * ((s₀ + 1 + k : ℕ) : ℝ)) * normWS (dysonW β B k) :=
                mul_le_mul_of_nonneg_right hstep hnn
      refine hsum.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_)
      rw [Finset.prod_range_succ, pow_succ]
      push_cast
      ring

lemma evalWS_rightMulW (l : ℕ) (β : ℝ) (B : Finset (Z × Z)) (w : WordSum) :
    let HB : CMat (X l → Bool) := ∑ e ∈ B, ((β / 2 : ℝ) : ℂ) • wordOp l [e]
    evalWS l (rightMulW β B w) = -(evalWS l w * HB) := by
  intro HB
  induction w with
  | nil => simp [rightMulW, evalWS]
  | cons q qs ih =>
    rw [rightMulW, List.flatMap_cons, evalWS_append,
      show evalWS l (q :: qs) = q.1 • wordOp l q.2 + evalWS l qs from rfl,
      show evalWS l (List.flatMap (fun q => B.toList.map fun e => (-(q.1 * ((β / 2 : ℝ) : ℂ)), q.2 ++ [e])) qs) =
        evalWS l (rightMulW β B qs) from rfl,
      ih, add_mul, neg_add]
    congr 1
    have aux (L : List (Z × Z)) :
        evalWS l (L.map fun e => (-(q.1 * ((β / 2 : ℝ) : ℂ)), q.2 ++ [e])) =
        -((q.1 • wordOp l q.2) * (L.map fun e => ((β / 2 : ℝ) : ℂ) • wordOp l [e]).sum) := by
      induction L with
      | nil => simp [evalWS]
      | cons e es ihL =>
        simp only [List.map_cons, evalWS, List.sum_cons, mul_add, neg_add] at ihL ⊢
        rw [ihL]
        congr 1
        rw [wordOp_append, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_smul]
    rw [aux, Finset.sum_map_toList]

lemma evalWS_dysonW (l : ℕ) (β : ℝ) (B : Finset (Z × Z)) (k : ℕ)
    (hinj : Set.InjOn (md l) (growVerts (B.biUnion fun e => {e.1, e.2}) (k + 1) : Set Z)) :
    let H := toCMat (spinH l β)
    let HB : CMat (X l → Bool) := ∑ e ∈ B, ((β / 2 : ℝ) : ℂ) • wordOp l [e]
    let R : ℕ → CMat (X l → Bool) := Nat.rec 1 (fun _ X => (X * H - H * X) - X * HB)
    evalWS l (dysonW β B k) = R k := by
  intro H HB R
  induction k with
  | zero => simp [dysonW, evalWS, R, wordOp_nil]
  | succ k ih =>
    have hb_pos_or_neg : ∀ q ∈ dysonW β B k, wordVerts q.2 ⊆ growVerts (B.biUnion fun e => {e.1, e.2}) k := by
      clear ih hinj
      induction k with
      | zero => intro q hq; simp [dysonW] at hq; subst hq; simp [wordVerts]
      | succ k ihk =>
        intro q hq
        simp only [dysonW, List.mem_append] at hq
        rcases hq with h1 | h2
        · have := negAdWStep_sub_grow β (growVerts (B.biUnion fun e => {e.1, e.2}) k)
            (dysonW β B k) ihk q h1
          rwa [growVerts_add] at this
        · simp only [rightMulW, List.mem_flatMap, Finset.mem_toList, List.mem_map] at h2
          obtain ⟨p, hp, e, he, rfl⟩ := h2
          intro x hx
          simp only [wordVerts, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with ⟨e', hmem | hEq, hx'⟩
          · exact growVerts_le _ (Nat.le_succ k)
              (ihk p hp (by simp only [wordVerts, Finset.mem_biUnion, List.mem_toFinset]; exact ⟨e', List.mem_toFinset.mp hmem, by simpa using hx'⟩))
          · rcases hEq with rfl | hF
            · exact growVerts_mono _ (k + 1) (Finset.mem_biUnion.mpr ⟨e', he, by simpa using hx'⟩)
            · cases hF
    have hih := ih (hinj.mono (growVerts_le _ (Nat.le_succ (k + 1))))
    have hinj_k : Set.InjOn (md l)
        ((growVerts (B.biUnion fun e => {e.1, e.2}) k ∪
          (growVerts (B.biUnion fun e => {e.1, e.2}) k).biUnion fun z =>
            (Finset.univ : Finset (Fin 3)).biUnion fun d => {z + unitZ d, z - unitZ d}) : Set Z) :=
      hinj.mono (by
        have hle := growVerts_le (B.biUnion fun e => {e.1, e.2}) (Nat.le_succ (k + 1))
        intro x hx; exact hle (by simpa [growVerts] using hx))
    rw [dysonW, evalWS_append, evalWS_negAdWStep l β _ _ hb_pos_or_neg hinj_k,
      evalWS_rightMulW, hih]
    rfl

private lemma cmat_hasDerivAt_exp_smul {α : Type} [Fintype α] [DecidableEq α]
    (M : CMat α) (u : ℂ) :
    HasDerivAt (fun v : ℂ => exp (v • M)) (M * exp (u • M)) u := by
  let _ : NormedAlgebra ℚ (CMat α) := .restrictScalars ℚ ℂ _
  have hcomm : exp (u • M) * M = M * exp (u • M) := ((Commute.refl M).smul_right u).exp_right.eq.symm
  simpa [hcomm] using hasDerivAt_exp_smul_const M u

private lemma cmat_exp_mul_neg {α : Type} [Fintype α] [DecidableEq α]
    (M : CMat α) (t : ℂ) :
    exp (t • M) * exp ((-t) • M) = 1 := by
  let _ : NormedAlgebra ℚ (CMat α) := .restrictScalars ℚ ℂ _
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl M).smul_left _).smul_right _)]
  simp

private lemma cmat_neg_mul_exp {α : Type} [Fintype α] [DecidableEq α]
    (M : CMat α) (t : ℂ) :
    exp ((-t) • M) * exp (t • M) = 1 := by
  let _ : NormedAlgebra ℚ (CMat α) := .restrictScalars ℚ ℂ _
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl M).smul_left _).smul_right _)]
  simp

private lemma clm_smul_pow {α : Type} [Fintype α] [DecidableEq α]
    (t : ℂ) (f : CMat α →L[ℂ] CMat α) (k : ℕ) :
    (t • f) ^ k = t ^ k • f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    apply ContinuousLinearMap.ext
    intro X
    change (t ^ k • (f ^ k) (t • f X)) = (t ^ k * t) • (f ^ k) (f X)
    rw [map_smul, smul_smul]

lemma neg_adH_comm {α : Type} [Fintype α] [DecidableEq α]
    (H A : CMat α) (t : ℂ) :
    let ad : CMat α → CMat α := fun X => H * X - X * H
    HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℂ)) • ad^[k] A)
      (exp (t • H) * A * exp ((-t) • H)) := by
  intro ad
  let f : CMat α →L[ℂ] CMat α :=
    { toFun := ad
      map_add' := fun X Y => by simp [ad, mul_add, add_mul]; abel
      map_smul' := fun c X => by simp [ad, smul_sub]
      cont := (continuous_const.mul continuous_id).sub (continuous_id.mul continuous_const) }
  have hexp_eq : NormedSpace.exp (t • f) A = exp (t • H) * A * exp ((-t) • H) := by
    let h : ℂ → CMat α := fun s => NormedSpace.exp (s • f) A
    let φ : ℂ → CMat α := fun u => exp ((-u) • H) * h u * exp (u • H)
    have hderiv_h (u : ℂ) : HasDerivAt h (f (h u)) u := by
      let _ : NormedAlgebra ℚ (CMat α →L[ℂ] CMat α) := .restrictScalars ℚ ℂ _
      have hcomm_f : Commute f (u • f) := by
        show f * (u • f) = (u • f) * f
        apply ContinuousLinearMap.ext; intro X
        change f (u • f X) = u • f (f X)
        exact map_smul f u (f X)
      have hcomm : NormedSpace.exp (u • f) * f = f * NormedSpace.exp (u • f) :=
        hcomm_f.exp_right.eq.symm
      have hd : HasDerivAt (fun v : ℂ => NormedSpace.exp (v • f))
          (f * NormedSpace.exp (u • f)) u := by
        simpa [hcomm] using hasDerivAt_exp_smul_const f u
      have happ := hd.clm_apply (hasDerivAt_const u A)
      simpa [h] using happ
    have hφ (u : ℂ) : HasDerivAt φ 0 u := by
      have hcomm : H * exp ((-u) • H) = exp ((-u) • H) * H := by
        let _ : NormedAlgebra ℚ (CMat α) := .restrictScalars ℚ ℂ _
        exact ((Commute.refl H).smul_right (-u)).exp_right.eq
      have hd1 : HasDerivAt (fun v : ℂ => exp ((-v) • H)) (-(exp ((-u) • H) * H)) u := by
        have := (cmat_hasDerivAt_exp_smul H (-u)).scomp u (hasDerivAt_neg u)
        simp only [Function.comp_def, neg_smul, one_smul] at this ⊢
        rw [show exp (-(u • H)) = exp ((-u) • H) by rw [neg_smul], hcomm] at this
        simpa only [neg_smul] using this
      have hd2 : HasDerivAt (fun v : ℂ => exp (v • H)) (H * exp (u • H)) u :=
        cmat_hasDerivAt_exp_smul H u
      have hprod := (hd1.mul (hderiv_h u)).mul hd2
      refine hprod.congr_deriv ?_
      change (-(exp ((-u) • H) * H) * h u + exp ((-u) • H) * (H * h u - h u * H)) * exp (u • H) +
          (exp ((-u) • H) * h u) * (H * exp (u • H)) = 0
      simp only [mul_sub, sub_mul, neg_mul, add_mul, mul_assoc]
      abel
    have hconst := is_const_of_deriv_eq_zero (fun u => (hφ u).differentiableAt)
      (fun u => (hφ u).deriv) t 0
    have h0 : φ 0 = A := by
      simp only [φ, h, neg_zero, zero_smul]
      rw [show (exp (0 : CMat α)) = 1 from NormedSpace.exp_zero, one_mul, mul_one,
        show (0 : ℂ) • f = 0 from zero_smul ℂ f,
        show (NormedSpace.exp (0 : CMat α →L[ℂ] CMat α)) = 1 from NormedSpace.exp_zero]
      rfl
    rw [h0] at hconst
    have hcancel1 := cmat_exp_mul_neg H t
    have hcancel2 := cmat_neg_mul_exp H t
    calc h t = 1 * h t * 1 := by simp
      _ = (exp (t • H) * exp ((-t) • H)) * h t * (exp ((-t) • H) * exp (t • H)) := by
          rw [hcancel1, hcancel2]
      _ = exp (t • H) * (exp ((-t) • H) * h t * exp (t • H)) * exp ((-t) • H) := by
          simp only [mul_assoc]
          have : exp ((-t) • H) * exp (t • H) = exp (t • H) * exp ((-t) • H) := by
            rw [hcancel1, hcancel2]
          rw [← mul_assoc (exp ((-t) • H)), this, mul_assoc]
      _ = exp (t • H) * A * exp ((-t) • H) := by rw [← hconst]
  have hts : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • (t • f) ^ k) A)
      (NormedSpace.exp (t • f) A) := by
    have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (t • f)
    refine ((ContinuousLinearMap.apply ℂ (CMat α) A).hasSum hs).congr_fun fun k => ?_
    simp [NormedSpace.expSeries_apply_eq]
  rw [← hexp_eq]
  refine hts.congr_fun fun k => ?_
  have hpow : ∀ n : ℕ, (f ^ n) A = ad^[n] A := by
    intro n; induction n with
    | zero => rfl
    | succ n ihn =>
      rw [pow_succ']
      change f ((f ^ n) A) = ad^[n + 1] A
      rw [ihn, Function.iterate_succ_apply']
      rfl
  rw [clm_smul_pow, show ((k.factorial : ℂ)⁻¹ • (t ^ k • f ^ k)) A =
      (k.factorial : ℂ)⁻¹ • (t ^ k • (f ^ k) A) from rfl, hpow, smul_smul, div_eq_inv_mul]

lemma dyson_hasSum {α : Type} [Fintype α] [DecidableEq α]
    (H HB : CMat α) (dt : ℂ) :
    let R : ℕ → CMat α := Nat.rec 1 (fun _ X => (X * H - H * X) - X * HB)
    HasSum (fun k : ℕ => (dt ^ k / (k.factorial : ℂ)) • R k)
      (exp ((-dt) • H) * exp (dt • (H - HB))) := by
  intro R
  let L : CMat α →L[ℂ] CMat α :=
    { toFun := fun X => (X * H - H * X) - X * HB
      map_add' := fun X Y => by simp [mul_add, add_mul]; abel
      map_smul' := fun c X => by simp [smul_sub]
      cont := ((continuous_id.mul continuous_const).sub (continuous_const.mul continuous_id)).sub
        (continuous_id.mul continuous_const) }
  have hR_pow (n : ℕ) : (L ^ n) 1 = R n := by
    induction n with
    | zero => rfl
    | succ n ihn =>
      rw [pow_succ']
      change L ((L ^ n) 1) = R (n + 1)
      rw [ihn]; rfl
  have hexp_eq : NormedSpace.exp (dt • L) 1 = exp ((-dt) • H) * exp (dt • (H - HB)) := by
    let h : ℂ → CMat α := fun s => NormedSpace.exp (s • L) 1
    let φ : ℂ → CMat α := fun u => exp (u • H) * h u * exp ((-u) • (H - HB))
    have hderiv_h (u : ℂ) : HasDerivAt h (L (h u)) u := by
      let _ : NormedAlgebra ℚ (CMat α →L[ℂ] CMat α) := .restrictScalars ℚ ℂ _
      have hcomm_L : Commute L (u • L) := by
        show L * (u • L) = (u • L) * L
        apply ContinuousLinearMap.ext; intro X
        change L (u • L X) = u • L (L X)
        exact map_smul L u (L X)
      have hcomm : NormedSpace.exp (u • L) * L = L * NormedSpace.exp (u • L) :=
        hcomm_L.exp_right.eq.symm
      have hd : HasDerivAt (fun v : ℂ => NormedSpace.exp (v • L))
          (L * NormedSpace.exp (u • L)) u := by
        simpa [hcomm] using hasDerivAt_exp_smul_const L u
      have happ := hd.clm_apply (hasDerivAt_const u (1 : CMat α))
      simpa [h] using happ
    have hφ (u : ℂ) : HasDerivAt φ 0 u := by
      have hd1 : HasDerivAt (fun v : ℂ => exp (v • H)) (exp (u • H) * H) u := by
        have hcomm : H * exp (u • H) = exp (u • H) * H := by
          let _ : NormedAlgebra ℚ (CMat α) := .restrictScalars ℚ ℂ _
          exact ((Commute.refl H).smul_right u).exp_right.eq
        simpa [hcomm] using cmat_hasDerivAt_exp_smul H u
      have hd2 : HasDerivAt (fun v : ℂ => exp ((-v) • (H - HB)))
          (-((H - HB) * exp ((-u) • (H - HB)))) u := by
        have := (cmat_hasDerivAt_exp_smul (H - HB) (-u)).scomp u (hasDerivAt_neg u)
        simpa [Function.comp_def] using this
      have hprod := (hd1.mul (hderiv_h u)).mul hd2
      refine hprod.congr_deriv ?_
      change ((exp (u • H) * H) * h u + exp (u • H) * ((h u * H - H * h u) - h u * HB)) *
            exp ((-u) • (H - HB)) +
          (exp (u • H) * h u) * -((H - HB) * exp ((-u) • (H - HB))) = 0
      simp only [mul_sub, sub_mul, add_mul, mul_neg, mul_assoc]
      abel
    have hconst := is_const_of_deriv_eq_zero (fun u => (hφ u).differentiableAt)
      (fun u => (hφ u).deriv) dt 0
    have h0 : φ 0 = 1 := by
      simp only [φ, h, neg_zero, zero_smul]
      rw [show (exp (0 : CMat α)) = 1 from NormedSpace.exp_zero, one_mul, mul_one,
        show (0 : ℂ) • L = 0 from zero_smul ℂ L,
        show (NormedSpace.exp (0 : CMat α →L[ℂ] CMat α)) = 1 from NormedSpace.exp_zero]
      rfl
    rw [h0] at hconst
    have hcancel1 := cmat_neg_mul_exp H dt
    have hcancel2 := cmat_neg_mul_exp (H - HB) dt
    calc h dt = 1 * h dt * 1 := by simp
      _ = (exp ((-dt) • H) * exp (dt • H)) * h dt * (exp ((-dt) • (H - HB)) * exp (dt • (H - HB))) := by
          rw [hcancel1, hcancel2]
      _ = exp ((-dt) • H) * φ dt * exp (dt • (H - HB)) := by simp [φ, mul_assoc]
      _ = exp ((-dt) • H) * 1 * exp (dt • (H - HB)) := by rw [hconst]
      _ = exp ((-dt) • H) * exp (dt • (H - HB)) := by simp
  have hts : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • (dt • L) ^ k) 1)
      (NormedSpace.exp (dt • L) 1) := by
    have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (dt • L)
    refine ((ContinuousLinearMap.apply ℂ (CMat α) 1).hasSum hs).congr_fun fun k => ?_
    simp [NormedSpace.expSeries_apply_eq]
  rw [← hexp_eq]
  refine hts.congr_fun fun k => ?_
  rw [clm_smul_pow, show ((k.factorial : ℂ)⁻¹ • (dt ^ k • L ^ k)) 1 =
      (k.factorial : ℂ)⁻¹ • (dt ^ k • (L ^ k) 1) from rfl, hR_pow, smul_smul, div_eq_inv_mul]


end LocalWords
end FCCC.MT
end
