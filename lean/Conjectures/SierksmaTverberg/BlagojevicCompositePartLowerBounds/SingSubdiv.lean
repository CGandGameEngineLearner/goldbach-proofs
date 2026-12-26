import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.EquivCarrier

/-!
# Linear barycentric subdivision and simplex-preserving prism homotopy

Part 2 of Wave-1 Module 4 for `BlagojevicCompositePartLowerBounds`:
- `sdStdVertex`, `affineSimplex`, `affRealize`, `affCone`, `affBarycenter`,
- Universal affine subdivision `sdAff` and prism `prismAff` on `OrdChain p (StdSimplex n)`,
- `singSd`, `singSd_comp_singDiff`, `singSd_equiv`, `singSd_in`, `singSd_small_preserve`,
- Mesh contraction `exists_uniform_singSd_small`,
- `singSdHomotopy`, `singSd_homotopic_id`, `singSdHomotopy_equiv`,
  `singSdHomotopy_in`, `singSdHomotopy_small_preserve`.
-/

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-! ### Affine simplices inside `StdSimplex n` -/

/-- `i`-th standard vertex of `StdSimplex n`. -/
def sdStdVertex {n : ℕ} (i : Fin (n + 1)) : StdSimplex n :=
  ⟨fun j => if j = i then (1 : ℝ) else 0, by
    refine ⟨fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp⟩

/-- Canonical identity vertex tuple of `StdSimplex n`. -/
def stdIdTuple (n : ℕ) : OrdTuple (StdSimplex n) n :=
  fun i => sdStdVertex i

/-- Affine singular `k`-simplex in `StdSimplex n` spanned by `P : OrdTuple (StdSimplex n) k`. -/
def affineSimplex {n k : ℕ} (P : OrdTuple (StdSimplex n) k) : SingSimplex k (StdSimplex n) where
  toFun w := ⟨fun j => ∑ i : Fin (k + 1), w.val i * (P i).val j, by
    refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (w.property.1 i) ((P i).property.1 j), ?_⟩
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin (k + 1), ∑ j : Fin (n + 1), w.val i * (P i).val j = w.val i := fun i => by
      rw [← Finset.mul_sum, (P i).property.2, mul_one]
    simp_rw [h1]
    exact w.property.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    have hsum : ∀ I : Finset (Fin (k + 1)),
        Continuous fun w : StdSimplex k => ∑ i ∈ I, w.val i * (P i).val j := by
      intro I
      induction I using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous fun _ : StdSimplex k => (0 : ℝ))
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (((continuous_apply a).comp continuous_subtype_val).mul continuous_const).add ih
    exact hsum Finset.univ

lemma affineSimplex_stdVertex {n k : ℕ} (P : OrdTuple (StdSimplex n) k) (i : Fin (k + 1)) :
    affineSimplex P (sdStdVertex i) = P i := by
  ext j; simp [affineSimplex, sdStdVertex]

lemma affineSimplex_stdIdTuple (n : ℕ) :
    affineSimplex (stdIdTuple n) = ContinuousMap.id (StdSimplex n) := by
  ext w j; simp [affineSimplex, stdIdTuple, sdStdVertex, eq_comm]

lemma singFace_affineSimplex {n k : ℕ} (i : Fin (k + 2)) (P : OrdTuple (StdSimplex n) (k + 1)) :
    singFace i (affineSimplex P) = affineSimplex (ordFace i P) := by
  ext w j
  change ∑ m : Fin (k + 2), (stdFaceMap i w).val m * (P m).val j =
    ∑ x : Fin (k + 1), w.val x * (P (i.succAbove x)).val j
  rw [Fin.sum_univ_succAbove _ i]
  simp [stdFaceMap]

lemma affineSimplex_comp_affineSimplex {n k m : ℕ}
    (P : OrdTuple (StdSimplex n) k) (Q : OrdTuple (StdSimplex k) m) :
    (affineSimplex P).comp (affineSimplex Q) = affineSimplex (fun i => affineSimplex P (Q i)) := by
  ext w j
  change ∑ a : Fin (k + 1), (∑ b : Fin (m + 1), w.val b * (Q b).val a) * (P a).val j =
    ∑ b : Fin (m + 1), w.val b * ∑ a : Fin (k + 1), (Q b).val a * (P a).val j
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma stdFaceMap_eq_affineSimplex {k : ℕ} (i : Fin (k + 2)) :
    stdFaceMap i = affineSimplex (ordFace i (stdIdTuple (k + 1))) := by
  have h := singFace_affineSimplex i (stdIdTuple (k + 1))
  rw [affineSimplex_stdIdTuple] at h
  simpa [singFace, ContinuousMap.id_comp] using h

/-- Linear realization `OrdChain p (StdSimplex n) k → SingChain p (StdSimplex n) k`. -/
def affRealize (p : ℕ) {n k : ℕ} :
    OrdChain p (StdSimplex n) k →ₗ[ZMod p] SingChain p (StdSimplex n) k :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) affineSimplex

lemma affRealize_comp_ordDiff (p : ℕ) {n k : ℕ} :
    (affRealize p (n := n) (k := k)).comp (ordDiff p (StdSimplex n) k) =
      (singDiff p (StdSimplex n) k).comp (affRealize p (n := n) (k := k + 1)) := by
  apply Finsupp.lhom_ext'; intro P; apply LinearMap.ext_ring
  simp [affRealize, ordDiff, singDiff, simpDiff_single, map_sum, singFace_affineSimplex]

/-- Pushforward of ordered chains along a map `φ : StdSimplex a → StdSimplex b`. -/
def ordPush (p : ℕ) {a b : ℕ} (φ : StdSimplex a → StdSimplex b) (k : ℕ) :
    OrdChain p (StdSimplex a) k →ₗ[ZMod p] OrdChain p (StdSimplex b) k :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (fun P => φ ∘ P)

lemma ordPush_comp_ordDiff (p : ℕ) {a b : ℕ} (φ : StdSimplex a → StdSimplex b) (k : ℕ) :
    (ordPush p φ k).comp (ordDiff p (StdSimplex a) k) =
      (ordDiff p (StdSimplex b) k).comp (ordPush p φ (k + 1)) := by
  apply Finsupp.lhom_ext'; intro P; apply LinearMap.ext_ring
  simp [ordPush, ordDiff, simpDiff_single, map_sum, ordFace, faceTuple]
  rfl

lemma singMap_affineSimplex_affRealize (p : ℕ) {n k m : ℕ} (P : OrdTuple (StdSimplex n) k) :
    (singMap p (affineSimplex P) m).comp (affRealize p (n := k) (k := m)) =
      (affRealize p (n := n) (k := m)).comp (ordPush p (affineSimplex P) m) := by
  apply Finsupp.lhom_ext'; intro Q; apply LinearMap.ext_ring
  simp [singMap, affRealize, ordPush, affineSimplex_comp_affineSimplex]
  rfl

/-! ### Barycenter, affine cone, universal subdivision `sdAff`, and universal prism `prismAff` -/

/-- Barycenter of an ordered tuple `P : OrdTuple (StdSimplex n) k`. -/
def affBarycenter {n k : ℕ} (P : OrdTuple (StdSimplex n) k) : StdSimplex n :=
  ⟨fun j => (∑ i : Fin (k + 1), (P i).val j) / (k + 1 : ℝ), by
    have hpos : (0 : ℝ) < k + 1 := by positivity
    refine ⟨fun j => div_nonneg (Finset.sum_nonneg fun i _ => (P i).property.1 j) hpos.le, ?_⟩
    rw [← Finset.sum_div, Finset.sum_comm]
    have h1 : ∀ i : Fin (k + 1), ∑ j : Fin (n + 1), (P i).val j = 1 := fun i => (P i).property.2
    simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    exact div_self hpos.ne'⟩

lemma affineSimplex_affBarycenter {n k m : ℕ}
    (P : OrdTuple (StdSimplex n) k) (Q : OrdTuple (StdSimplex k) m) :
    affineSimplex P (affBarycenter Q) = affBarycenter (fun i => affineSimplex P (Q i)) := by
  ext j
  change ∑ a : Fin (k + 1), ((∑ b : Fin (m + 1), (Q b).val a) / (m + 1 : ℝ)) * (P a).val j =
    (∑ b : Fin (m + 1), ∑ a : Fin (k + 1), (Q b).val a * (P a).val j) / (m + 1 : ℝ)
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Affine cone operator prepending vertex `v` to every `OrdTuple`. -/
def affCone (p : ℕ) {n : ℕ} (v : StdSimplex n) (k : ℕ) :
    OrdChain p (StdSimplex n) k →ₗ[ZMod p] OrdChain p (StdSimplex n) (k + 1) :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (fun P : OrdTuple (StdSimplex n) k => Fin.cons (α := fun _ => StdSimplex n) v P)

private lemma ordFace_zero_cons {V : Type*} {k : ℕ} (v : V) (P : OrdTuple V k) :
    ordFace 0 (Fin.cons (α := fun _ => V) v P) = P := by
  funext i; simp [ordFace, faceTuple]

private lemma ordFace_one_cons_zero {V : Type*} (v : V) (P : OrdTuple V 0) :
    ordFace 1 (Fin.cons (α := fun _ => V) v P) = fun _ => v := by
  funext i; fin_cases i; simp [ordFace, faceTuple]

private lemma ordFace_succ_cons {V : Type*} {k : ℕ} (v : V) (P : OrdTuple V (k + 1)) (i : Fin (k + 2)) :
    ordFace i.succ (Fin.cons (α := fun _ => V) v P) = Fin.cons (α := fun _ => V) v (ordFace i P) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    have h0 : i.succ.succAbove 0 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos i), Fin.castSucc_zero]
    simp [ordFace, faceTuple, h0]
  | succ x =>
    have hstep : i.succ.succAbove x.succ = (i.succAbove x).succ := by
      ext
      by_cases hlt : x.castSucc < i
      · have hlt' : x.succ.castSucc < i.succ := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt', Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
      · have hge' : i.succ ≤ x.succ.castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, not_lt] at hlt ⊢; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge', Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]
    simp [ordFace, faceTuple, hstep]

lemma ordDiff_affCone_zero (p : ℕ) {n : ℕ} (v : StdSimplex n) (c : OrdChain p (StdSimplex n) 0) :
    ordDiff p (StdSimplex n) 0 (affCone p v 0 c) =
      c - (ordAug p (StdSimplex n) c) • Finsupp.single (fun _ => v) (1 : ZMod p) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => rw [map_add, map_add, map_add, add_smul, ih1, ih2]; abel
  | single P a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, smul_assoc, ← smul_sub]
    congr 1
    simp [affCone, ordDiff, simpDiff_single, Fin.sum_univ_two, ordFace_zero_cons,
      ordFace_one_cons_zero, ordAug, simpAug_single, sub_eq_add_neg]

lemma ordDiff_affCone_succ (p : ℕ) {n k : ℕ} (v : StdSimplex n) (c : OrdChain p (StdSimplex n) (k + 1)) :
    ordDiff p (StdSimplex n) (k + 1) (affCone p v (k + 1) c) =
      c - affCone p v k (ordDiff p (StdSimplex n) k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => rw [map_add, map_add, map_add, map_add, ih1, ih2]; abel
  | single P a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, ← smul_sub]; congr 1
    have hcone : affCone p v (k + 1) (Finsupp.single P 1) =
        Finsupp.single (Fin.cons (α := fun _ => StdSimplex n) v P) 1 := by simp [affCone]
    rw [hcone, ordDiff, ordDiff, simpDiff_single, simpDiff_single, map_sum, Fin.sum_univ_succ,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [Fin.val_zero, pow_zero, one_smul, ordFace_zero_cons]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, show affCone p v k (Finsupp.single (ordFace i P) 1) =
      Finsupp.single (Fin.cons (α := fun _ => StdSimplex n) v (ordFace i P)) 1 by simp [affCone],
      ordFace_succ_cons, ← neg_smul]
    congr 1; simp only [Fin.val_succ, pow_succ]; ring

lemma ordPush_affCone (p : ℕ) {a b k : ℕ} (φ : StdSimplex a → StdSimplex b) (v : StdSimplex a) :
    (ordPush p φ (k + 1)).comp (affCone p v k) = (affCone p (φ v) k).comp (ordPush p φ k) := by
  apply Finsupp.lhom_ext'; intro P; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ordPush, affCone,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 1; funext j; cases j using Fin.cases <;> rfl

/-- Universal 1-step affine barycentric subdivision on `OrdChain p (StdSimplex n)`. -/
def sdAff (p : ℕ) {n : ℕ} :
    ∀ k, OrdChain p (StdSimplex n) k →ₗ[ZMod p] OrdChain p (StdSimplex n) k
  | 0 => LinearMap.id
  | k + 1 => Finsupp.linearCombination (ZMod p) fun P =>
      affCone p (affBarycenter P) k (sdAff p k (ordDiff p (StdSimplex n) k (Finsupp.single P 1)))

private lemma sdAff_succ_single (p : ℕ) {n k : ℕ} (P : OrdTuple (StdSimplex n) (k + 1)) :
    sdAff p (k + 1) (Finsupp.single P 1) =
      affCone p (affBarycenter P) k (sdAff p k (ordDiff p (StdSimplex n) k (Finsupp.single P 1))) := by
  simp [sdAff]

lemma sdAff_comp_ordDiff (p : ℕ) {n : ℕ} :
    ∀ k, (ordDiff p (StdSimplex n) k).comp (sdAff p (n := n) (k + 1)) =
      (sdAff p (n := n) k).comp (ordDiff p (StdSimplex n) k)
  | 0 => by
    apply Finsupp.lhom_ext'; intro P; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [sdAff_succ_single, ordDiff_affCone_zero]
    have h0 := congrFun (congrArg DFunLike.coe (ordAug_comp_ordDiff p (StdSimplex n))) (Finsupp.single P 1)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
    simp only [sdAff, LinearMap.id_apply, h0, zero_smul, sub_zero]
  | k + 1 => by
    have ih := sdAff_comp_ordDiff p (n := n) k
    apply Finsupp.lhom_ext'; intro P; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [sdAff_succ_single, ordDiff_affCone_succ]
    have hih := congrFun (congrArg DFunLike.coe ih) (ordDiff p (StdSimplex n) (k + 1) (Finsupp.single P 1))
    simp only [LinearMap.comp_apply] at hih
    have hdd := congrFun (congrArg DFunLike.coe (ordDiff_comp p (StdSimplex n) k)) (Finsupp.single P 1)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
    rw [hih, hdd, map_zero, map_zero, sub_zero]

lemma ordPush_affine_sdAff (p : ℕ) {n k : ℕ} (P : OrdTuple (StdSimplex n) k) :
    ∀ m, (ordPush p (affineSimplex P) m).comp (sdAff p (n := k) m) =
      (sdAff p (n := n) m).comp (ordPush p (affineSimplex P) m)
  | 0 => rfl
  | m + 1 => by
    have ih := ordPush_affine_sdAff p P m
    apply Finsupp.lhom_ext'; intro Q; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    have hpush : ordPush p (affineSimplex P) (m + 1) (Finsupp.single Q 1) =
        Finsupp.single (affineSimplex P ∘ Q) 1 := by simp [ordPush]
    rw [hpush, sdAff_succ_single, sdAff_succ_single]
    have hc := congrFun (congrArg DFunLike.coe (ordPush_affCone p (affineSimplex P) (affBarycenter Q) (k := m)))
      (sdAff p m (ordDiff p (StdSimplex k) m (Finsupp.single Q 1)))
    have hih := congrFun (congrArg DFunLike.coe ih) (ordDiff p (StdSimplex k) m (Finsupp.single Q 1))
    have hd := congrFun (congrArg DFunLike.coe (ordPush_comp_ordDiff p (affineSimplex P) m)) (Finsupp.single Q 1)
    simp only [LinearMap.comp_apply] at hc hih hd
    rw [hc, hih, hd, hpush, affineSimplex_affBarycenter]
    rfl

/-- Universal 1-step affine prism homotopy `prismAff : sdAff ≃ id`. -/
def prismAff (p : ℕ) {n : ℕ} :
    ∀ k, OrdChain p (StdSimplex n) k →ₗ[ZMod p] OrdChain p (StdSimplex n) (k + 1)
  | 0 => 0
  | k + 1 => Finsupp.linearCombination (ZMod p) fun P =>
      affCone p (affBarycenter P) (k + 1)
        (sdAff p (k + 1) (Finsupp.single P 1) - Finsupp.single P 1 -
          prismAff p k (ordDiff p (StdSimplex n) k (Finsupp.single P 1)))

private lemma prismAff_succ_single (p : ℕ) {n k : ℕ} (P : OrdTuple (StdSimplex n) (k + 1)) :
    prismAff p (k + 1) (Finsupp.single P 1) =
      affCone p (affBarycenter P) (k + 1)
        (sdAff p (k + 1) (Finsupp.single P 1) - Finsupp.single P 1 -
          prismAff p k (ordDiff p (StdSimplex n) k (Finsupp.single P 1))) := by
  simp [prismAff]

lemma prismAff_homotopy_zero (p : ℕ) {n : ℕ} :
    (ordDiff p (StdSimplex n) 0).comp (prismAff p (n := n) 0) =
      sdAff p (n := n) 0 - LinearMap.id := by
  ext; simp [prismAff, sdAff]

lemma prismAff_homotopy_succ (p : ℕ) {n : ℕ} :
    ∀ k, (ordDiff p (StdSimplex n) (k + 1)).comp (prismAff p (n := n) (k + 1)) +
        (prismAff p (n := n) k).comp (ordDiff p (StdSimplex n) k) =
      sdAff p (n := n) (k + 1) - LinearMap.id
  | 0 => by
    apply Finsupp.lhom_ext'; intro P; apply LinearMap.ext_ring
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Finsupp.lsingle_apply]
    rw [prismAff_succ_single]
    have h0 : prismAff p (n := n) 0 = 0 := rfl
    rw [h0, LinearMap.zero_apply, sub_zero, add_zero, ordDiff_affCone_succ, map_sub]
    have hsd := congrFun (congrArg DFunLike.coe (sdAff_comp_ordDiff p (n := n) 0)) (Finsupp.single P 1)
    simp only [LinearMap.comp_apply] at hsd
    have hid0 : sdAff p (n := n) 0 = LinearMap.id := rfl
    rw [hid0, LinearMap.id_apply] at hsd
    rw [hsd, sub_self, map_zero, sub_zero]
  | k + 1 => by
    have ih := prismAff_homotopy_succ p (n := n) k
    apply Finsupp.lhom_ext'; intro P; apply LinearMap.ext_ring
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Finsupp.lsingle_apply]
    rw [prismAff_succ_single, ordDiff_affCone_succ]
    have hcyc : ordDiff p (StdSimplex n) (k + 1)
        (sdAff p (k + 2) (Finsupp.single P 1) - Finsupp.single P 1 -
          prismAff p (k + 1) (ordDiff p (StdSimplex n) (k + 1) (Finsupp.single P 1))) = 0 := by
      simp only [map_sub]
      have hsd := congrFun (congrArg DFunLike.coe (sdAff_comp_ordDiff p (n := n) (k + 1))) (Finsupp.single P 1)
      have hih := congrFun (congrArg DFunLike.coe ih) (ordDiff p (StdSimplex n) (k + 1) (Finsupp.single P 1))
      have hdd := congrFun (congrArg DFunLike.coe (ordDiff_comp p (StdSimplex n) k)) (Finsupp.single P 1)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.zero_apply] at hsd hih hdd
      rw [hdd, map_zero, add_zero] at hih
      rw [hsd, hih, sub_self]
    rw [hcyc, map_zero, sub_zero]; abel

lemma ordPush_affine_prismAff (p : ℕ) {n k : ℕ} (P : OrdTuple (StdSimplex n) k) :
    ∀ m, (ordPush p (affineSimplex P) (m + 1)).comp (prismAff p (n := k) m) =
      (prismAff p (n := n) m).comp (ordPush p (affineSimplex P) m)
  | 0 => by ext; simp [prismAff]
  | m + 1 => by
    have ih := ordPush_affine_prismAff p P m
    apply Finsupp.lhom_ext'; intro Q; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    have hpush : ordPush p (affineSimplex P) (m + 1) (Finsupp.single Q 1) =
        Finsupp.single (affineSimplex P ∘ Q) 1 := by simp [ordPush]
    rw [hpush, prismAff_succ_single, prismAff_succ_single]
    have hc := congrFun (congrArg DFunLike.coe (ordPush_affCone p (affineSimplex P) (affBarycenter Q) (k := m + 1)))
      (sdAff p (m + 1) (Finsupp.single Q 1) - Finsupp.single Q 1 -
        prismAff p m (ordDiff p (StdSimplex k) m (Finsupp.single Q 1)))
    have hsd := congrFun (congrArg DFunLike.coe (ordPush_affine_sdAff p P (m + 1))) (Finsupp.single Q 1)
    have hih := congrFun (congrArg DFunLike.coe ih) (ordDiff p (StdSimplex k) m (Finsupp.single Q 1))
    have hd := congrFun (congrArg DFunLike.coe (ordPush_comp_ordDiff p (affineSimplex P) m)) (Finsupp.single Q 1)
    simp only [LinearMap.comp_apply] at hc hsd hih hd
    rw [hc]
    simp only [map_sub, hsd, hih, hd, hpush, affineSimplex_affBarycenter]
    rfl

/-! ### Singular subdivision `singSd` and simplex-preserving homotopy `singSdHomotopy` -/

/-- Universal 1-step singular subdivision chain of the identity `k`-simplex. -/
def univSd1 (p k : ℕ) : SingChain p (StdSimplex k) k :=
  affRealize p (sdAff p k (Finsupp.single (stdIdTuple k) 1))

/-- Universal 1-step singular prism chain of the identity `k`-simplex. -/
def univPrism1 (p k : ℕ) : SingChain p (StdSimplex k) (k + 1) :=
  affRealize p (prismAff p k (Finsupp.single (stdIdTuple k) 1))

/-- 1-step barycentric subdivision on `SingChain p X k`. -/
def singSd1 (p : ℕ) {X : Type*} [TopologicalSpace X] (k : ℕ) :
    SingChain p X k →ₗ[ZMod p] SingChain p X k :=
  Finsupp.linearCombination (ZMod p) fun s => singMap p s k (univSd1 p k)

/-- 1-step simplex-preserving prism homotopy on `SingChain p X k`. -/
def singSdHomotopy1 (p : ℕ) {X : Type*} [TopologicalSpace X] (k : ℕ) :
    SingChain p X k →ₗ[ZMod p] SingChain p X (k + 1) :=
  Finsupp.linearCombination (ZMod p) fun s => singMap p s (k + 1) (univPrism1 p k)

private lemma singMap_comp_singMap (p : ℕ) {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (k : ℕ) :
    (singMap p g k).comp (singMap p f k) = singMap p (g.comp f) k := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  simp [singMap, ContinuousMap.comp_assoc]

private lemma singSd1_nat (p : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) :
    (singMap p f k).comp (singSd1 p (X := X) k) = (singSd1 p (X := Y) k).comp (singMap p f k) := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, singSd1, singMap,
    Finsupp.linearCombination_single, one_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hc := congrFun (congrArg DFunLike.coe (singMap_comp_singMap p f s k)) (univSd1 p k)
  simpa [singMap] using hc

private lemma singSdHomotopy1_nat (p : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) :
    (singMap p f (k + 1)).comp (singSdHomotopy1 p (X := X) k) =
      (singSdHomotopy1 p (X := Y) k).comp (singMap p f k) := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, singSdHomotopy1, singMap,
    Finsupp.linearCombination_single, one_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hc := congrFun (congrArg DFunLike.coe (singMap_comp_singMap p f s (k + 1))) (univPrism1 p k)
  simpa [singMap] using hc

private lemma singSd1_affRealize (p : ℕ) {n k : ℕ} (c : OrdChain p (StdSimplex n) k) :
    singSd1 p k (affRealize p c) = affRealize p (sdAff p k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => simp [map_add, ih1, ih2]
  | single P a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have haff : affRealize p (Finsupp.single P 1) = Finsupp.single (affineSimplex P) 1 := by
      simp [affRealize]
    rw [haff]
    simp only [singSd1, Finsupp.linearCombination_single, one_smul, univSd1]
    have h1 := congrFun (congrArg DFunLike.coe (singMap_affineSimplex_affRealize p P (m := k)))
      (sdAff p k (Finsupp.single (stdIdTuple k) 1))
    have h2 := congrFun (congrArg DFunLike.coe (ordPush_affine_sdAff p P k))
      (Finsupp.single (stdIdTuple k) 1)
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2]
    have hp : affineSimplex P ∘ stdIdTuple k = P := by
      funext i; exact affineSimplex_stdVertex P i
    simp [ordPush, hp]

private lemma singSdHomotopy1_affRealize (p : ℕ) {n k : ℕ} (c : OrdChain p (StdSimplex n) k) :
    singSdHomotopy1 p k (affRealize p c) = affRealize p (prismAff p k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => simp [map_add, ih1, ih2]
  | single P a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have haff : affRealize p (Finsupp.single P 1) = Finsupp.single (affineSimplex P) 1 := by
      simp [affRealize]
    rw [haff]
    simp only [singSdHomotopy1, Finsupp.linearCombination_single, one_smul, univPrism1]
    have h1 := congrFun (congrArg DFunLike.coe (singMap_affineSimplex_affRealize p P (m := k + 1)))
      (prismAff p k (Finsupp.single (stdIdTuple k) 1))
    have h2 := congrFun (congrArg DFunLike.coe (ordPush_affine_prismAff p P k))
      (Finsupp.single (stdIdTuple k) 1)
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2]
    have hp : affineSimplex P ∘ stdIdTuple k = P := by
      funext i; exact affineSimplex_stdVertex P i
    simp [ordPush, hp]

private lemma singSd1_comp_singDiff (p : ℕ) {X : Type*} [TopologicalSpace X] (k : ℕ) :
    (singDiff p X k).comp (singSd1 p (k + 1)) = (singSd1 p k).comp (singDiff p X k) := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have hL : singDiff p X k (singSd1 p (k + 1) (Finsupp.single s 1)) =
      singMap p s k (affRealize p (sdAff p k (ordDiff p (StdSimplex (k + 1)) k
        (Finsupp.single (stdIdTuple (k + 1)) 1)))) := by
    simp only [singSd1, Finsupp.linearCombination_single, one_smul, univSd1]
    have h1 := congrFun (congrArg DFunLike.coe (singMap_comp_singDiff p s k))
      (affRealize p (sdAff p (k + 1) (Finsupp.single (stdIdTuple (k + 1)) 1)))
    have h2 := congrFun (congrArg DFunLike.coe (affRealize_comp_ordDiff p (n := k + 1) (k := k)))
      (sdAff p (k + 1) (Finsupp.single (stdIdTuple (k + 1)) 1))
    have h3 := congrFun (congrArg DFunLike.coe (sdAff_comp_ordDiff p (n := k + 1) k))
      (Finsupp.single (stdIdTuple (k + 1)) 1)
    simp only [LinearMap.comp_apply] at h1 h2 h3
    rw [← h1, ← h2, h3]
  rw [hL, ← singSd1_affRealize]
  have hnat := congrFun (congrArg DFunLike.coe (singSd1_nat p s k))
    (affRealize p (ordDiff p (StdSimplex (k + 1)) k (Finsupp.single (stdIdTuple (k + 1)) 1)))
  simp only [LinearMap.comp_apply] at hnat
  rw [hnat]
  congr 1
  have h2 := congrFun (congrArg DFunLike.coe (affRealize_comp_ordDiff p (n := k + 1) (k := k)))
    (Finsupp.single (stdIdTuple (k + 1)) 1)
  have h1 := congrFun (congrArg DFunLike.coe (singMap_comp_singDiff p s k))
    (affRealize p (Finsupp.single (stdIdTuple (k + 1)) 1))
  simp only [LinearMap.comp_apply] at h1 h2
  rw [h2, h1]
  have hid : singMap p s (k + 1) (affRealize p (Finsupp.single (stdIdTuple (k + 1)) 1)) =
      Finsupp.single s 1 := by
    simp [singMap, affRealize, affineSimplex_stdIdTuple]
  rw [hid]

private lemma singSdHomotopy1_eq (p : ℕ) {X : Type*} [TopologicalSpace X] :
    ((singDiff p X 0).comp (singSdHomotopy1 p 0) = singSd1 p 0 - LinearMap.id) ∧
    (∀ k, (singDiff p X (k + 1)).comp (singSdHomotopy1 p (k + 1)) +
        (singSdHomotopy1 p k).comp (singDiff p X k) = singSd1 p (k + 1) - LinearMap.id) := by
  constructor
  · apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
    simp [singSdHomotopy1, singSd1, univPrism1, univSd1, prismAff, sdAff, affRealize,
      affineSimplex_stdIdTuple, singMap]
  · intro k
    apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Finsupp.lsingle_apply]
    have h1 : singDiff p X (k + 1) (singSdHomotopy1 p (k + 1) (Finsupp.single s 1)) =
        singMap p s (k + 1) (affRealize p (ordDiff p (StdSimplex (k + 1)) (k + 1)
          (prismAff p (k + 1) (Finsupp.single (stdIdTuple (k + 1)) 1)))) := by
      simp only [singSdHomotopy1, Finsupp.linearCombination_single, one_smul, univPrism1]
      have ha := congrFun (congrArg DFunLike.coe (singMap_comp_singDiff p s (k + 1)))
        (affRealize p (prismAff p (k + 1) (Finsupp.single (stdIdTuple (k + 1)) 1)))
      have hb := congrFun (congrArg DFunLike.coe (affRealize_comp_ordDiff p (n := k + 1) (k := k + 1)))
        (prismAff p (k + 1) (Finsupp.single (stdIdTuple (k + 1)) 1))
      simp only [LinearMap.comp_apply] at ha hb; rw [← ha, ← hb]
    have h2 : singSdHomotopy1 p k (singDiff p X k (Finsupp.single s 1)) =
        singMap p s (k + 1) (affRealize p (prismAff p k
          (ordDiff p (StdSimplex (k + 1)) k (Finsupp.single (stdIdTuple (k + 1)) 1)))) := by
      rw [← singSdHomotopy1_affRealize]
      have hnat := congrFun (congrArg DFunLike.coe (singSdHomotopy1_nat p s k))
        (affRealize p (ordDiff p (StdSimplex (k + 1)) k (Finsupp.single (stdIdTuple (k + 1)) 1)))
      have hb := congrFun (congrArg DFunLike.coe (affRealize_comp_ordDiff p (n := k + 1) (k := k)))
        (Finsupp.single (stdIdTuple (k + 1)) 1)
      have ha := congrFun (congrArg DFunLike.coe (singMap_comp_singDiff p s k))
        (affRealize p (Finsupp.single (stdIdTuple (k + 1)) 1))
      simp only [LinearMap.comp_apply] at hnat hb ha
      rw [hnat, hb, ha]
      have hid : singMap p s (k + 1) (affRealize p (Finsupp.single (stdIdTuple (k + 1)) 1)) =
          Finsupp.single s 1 := by
        simp [singMap, affRealize, affineSimplex_stdIdTuple]
      rw [hid]
    rw [h1, h2, ← map_add, ← map_add]
    have hp := congrFun (congrArg DFunLike.coe (prismAff_homotopy_succ p (n := k + 1) k))
      (Finsupp.single (stdIdTuple (k + 1)) 1)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at hp
    rw [hp, map_sub, map_sub]
    have hid : singMap p s (k + 1) (affRealize p (Finsupp.single (stdIdTuple (k + 1)) 1)) =
        Finsupp.single s 1 := by
      simp [singMap, affRealize, affineSimplex_stdIdTuple]
    rw [hid]
    simp [singSd1, univSd1]

/-- `m`-fold iterated linear barycentric subdivision on `SingChain p X k`. -/
def singSd (p : ℕ) {X : Type*} [TopologicalSpace X] :
    ∀ (_m k : ℕ), SingChain p X k →ₗ[ZMod p] SingChain p X k
  | 0, _ => LinearMap.id
  | m + 1, k => (singSd1 p k).comp (singSd p m k)

/-- `m`-fold simplex-preserving prism homotopy `singSd m ≃ id` on `SingChain p X k`. -/
def singSdHomotopy (p : ℕ) {X : Type*} [TopologicalSpace X] :
    ∀ (_m k : ℕ), SingChain p X k →ₗ[ZMod p] SingChain p X (k + 1)
  | 0, _ => 0
  | m + 1, k => (singSdHomotopy1 p k).comp (singSd p m k) + singSdHomotopy p m k

theorem singSd_comp_singDiff (p : ℕ) {X : Type*} [TopologicalSpace X] (m k : ℕ) :
    (singDiff p X k).comp (singSd p m (k + 1)) = (singSd p m k).comp (singDiff p X k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [singSd]
    rw [← LinearMap.comp_assoc, singSd1_comp_singDiff, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

theorem singSd_homotopic_id (p : ℕ) {X : Type*} [TopologicalSpace X] (m : ℕ) :
    ((singDiff p X 0).comp (singSdHomotopy p m 0) = singSd p m 0 - LinearMap.id) ∧
    (∀ k, (singDiff p X (k + 1)).comp (singSdHomotopy p m (k + 1)) +
        (singSdHomotopy p m k).comp (singDiff p X k) = singSd p m (k + 1) - LinearMap.id) := by
  induction m with
  | zero =>
    refine ⟨by ext; simp [singSdHomotopy, singSd], fun k => by ext; simp [singSdHomotopy, singSd]⟩
  | succ m ih =>
    rcases singSdHomotopy1_eq p (X := X) with ⟨h10, h1s⟩
    refine ⟨?_, ?_⟩
    · simp only [singSdHomotopy, singSd, LinearMap.comp_add, ← LinearMap.comp_assoc, h10, ih.1]
      ext x; simp
    · intro k
      simp only [singSdHomotopy, singSd, LinearMap.comp_add, LinearMap.add_comp]
      have hcomm := singSd_comp_singDiff p (X := X) m k
      have hstep :
          (singDiff p X (k + 1)).comp ((singSdHomotopy1 p (k + 1)).comp (singSd p m (k + 1))) +
          ((singSdHomotopy1 p k).comp (singSd p m k)).comp (singDiff p X k) =
          (singSd1 p (k + 1)).comp (singSd p m (k + 1)) - singSd p m (k + 1) := by
        apply LinearMap.ext; intro x
        have hc := congrFun (congrArg DFunLike.coe hcomm) x
        have h1 := congrFun (congrArg DFunLike.coe (h1s k)) (singSd p m (k + 1) x)
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply] at hc h1 ⊢
        rw [← hc]
        exact h1
      calc (singDiff p X (k + 1)).comp ((singSdHomotopy1 p (k + 1)).comp (singSd p m (k + 1))) +
            (singDiff p X (k + 1)).comp (singSdHomotopy p m (k + 1)) +
            (((singSdHomotopy1 p k).comp (singSd p m k)).comp (singDiff p X k) +
              (singSdHomotopy p m k).comp (singDiff p X k))
          = ((singDiff p X (k + 1)).comp ((singSdHomotopy1 p (k + 1)).comp (singSd p m (k + 1))) +
              ((singSdHomotopy1 p k).comp (singSd p m k)).comp (singDiff p X k)) +
            ((singDiff p X (k + 1)).comp (singSdHomotopy p m (k + 1)) +
              (singSdHomotopy p m k).comp (singDiff p X k)) := by abel
        _ = ((singSd1 p (k + 1)).comp (singSd p m (k + 1)) - singSd p m (k + 1)) +
            (singSd p m (k + 1) - LinearMap.id) := by rw [hstep, ih.2 k]
        _ = (singSd1 p (k + 1)).comp (singSd p m (k + 1)) - LinearMap.id := by abel

/-! ### Equivariance, support invariance, and smallness preservation of `singSd` / `singSdHomotopy` -/

private lemma singAction_eq_singMap (p : ℕ) {G X : Type*} [TopologicalSpace X] [AddMonoid G]
    [AddAction G X] [ContinuousConstVAdd G X] (k : ℕ) (g : G) :
    singAction p (X := X) k g = singMap p ⟨fun x => g +ᵥ x, continuous_const_vadd g⟩ k := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  simp [singAction, singMap, singSimplexShift]; rfl

theorem singSd_equiv (p : ℕ) {G X : Type*} [TopologicalSpace X] [AddMonoid G]
    [AddAction G X] [ContinuousConstVAdd G X] (m k : ℕ) (g : G) :
    (singSd p (X := X) m k).comp (singAction p k g) = (singAction p k g).comp (singSd p (X := X) m k) := by
  let φ : C(X, X) := ⟨fun x => g +ᵥ x, continuous_const_vadd g⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    apply LinearMap.ext; intro x
    simp only [singSd, LinearMap.comp_apply]
    have hih := congrFun (congrArg DFunLike.coe ih) x
    have hnat := congrFun (congrArg DFunLike.coe (singSd1_nat p φ k)) (singSd p (X := X) m k x)
    have hact : singAction p (X := X) k g = singMap p φ k := singAction_eq_singMap p (X := X) k g
    simp only [LinearMap.comp_apply] at hih hnat
    rw [hih, hact, ← hnat]

theorem singSdHomotopy_equiv (p : ℕ) {G X : Type*} [TopologicalSpace X] [AddMonoid G]
    [AddAction G X] [ContinuousConstVAdd G X] (m k : ℕ) (g : G) :
    (singSdHomotopy p (X := X) m k).comp (singAction p k g) =
      (singAction p (k + 1) g).comp (singSdHomotopy p (X := X) m k) := by
  let φ : C(X, X) := ⟨fun x => g +ᵥ x, continuous_const_vadd g⟩
  induction m with
  | zero => apply LinearMap.ext; intro x; simp [singSdHomotopy]
  | succ m ih =>
    apply LinearMap.ext; intro x
    simp only [singSdHomotopy, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    have hih := congrFun (congrArg DFunLike.coe ih) x
    have hsd := congrFun (congrArg DFunLike.coe (singSd_equiv p (X := X) m k g)) x
    have hnat := congrFun (congrArg DFunLike.coe (singSdHomotopy1_nat p φ k)) (singSd p (X := X) m k x)
    have hact1 : singAction p (X := X) k g = singMap p φ k := singAction_eq_singMap p (X := X) k g
    have hact2 : singAction p (X := X) (k + 1) g = singMap p φ (k + 1) :=
      singAction_eq_singMap p (X := X) (k + 1) g
    simp only [LinearMap.comp_apply] at hih hsd hnat
    rw [hih, hsd, hact1, hact2, ← hnat]

private lemma singMap_preserve_in {p : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set Y} {f : C(X, Y)} (hf : Set.range f ⊆ S) {k : ℕ} (c : SingChain p X k) :
    SingChainIn S (singMap p f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simpa using singChainIn_zero S
  | add c1 c2 ih1 ih2 => rw [map_add]; exact singChainIn_add ih1 ih2
  | single τ a =>
    simp only [singMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    apply singChainIn_single _ a
    rintro _ ⟨w, rfl⟩; exact hf ⟨τ w, rfl⟩

private lemma singMap_preserve_small {p : ℕ} {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {η : ℝ} {f : C(X, Y)} (hf : ∀ x y, dist (f x) (f y) < η) {k : ℕ} (c : SingChain p X k) :
    SingChainSmall η (singMap p f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => intro s hs; simp at hs
  | add c1 c2 ih1 ih2 =>
    rw [map_add]; intro s hs
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
    · exact ih1 s h
    · exact ih2 s h
  | single τ a =>
    simp only [singMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    intro s hs
    have heq : s = f.comp τ := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
    subst heq; exact fun x y => hf (τ x) (τ y)

lemma singChainSmall_add {p : ℕ} {X : Type*} [PseudoMetricSpace X] {η : ℝ} {k : ℕ}
    {c1 c2 : SingChain p X k} (h1 : SingChainSmall η c1) (h2 : SingChainSmall η c2) :
    SingChainSmall η (c1 + c2) := by
  intro s hs
  rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
  · exact h1 s h
  · exact h2 s h

lemma singChainSmall_smul {p : ℕ} {X : Type*} [PseudoMetricSpace X] {η : ℝ} {k : ℕ}
    (a : ZMod p) {c : SingChain p X k} (hc : SingChainSmall η c) :
    SingChainSmall η (a • c) :=
  fun s hs => hc s (Finsupp.support_smul hs)

private lemma singChainSmall_sum {p : ℕ} {X : Type*} [PseudoMetricSpace X] {η : ℝ} {k : ℕ}
    {ι : Type*} (I : Finset ι) (f : ι → SingChain p X k)
    (hf : ∀ i ∈ I, SingChainSmall η (f i)) : SingChainSmall η (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => intro s hs; simp at hs
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact singChainSmall_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem singSd_in {p : ℕ} {X : Type*} [TopologicalSpace X] {S : Set X} (m k : ℕ)
    {c : SingChain p X k} (hc : SingChainIn S c) : SingChainIn S (singSd p m k c) := by
  induction m generalizing c with
  | zero => exact hc
  | succ m ih =>
    simp only [singSd, LinearMap.comp_apply]
    set d := singSd p m k c
    have hd : SingChainIn S d := ih hc
    rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
    refine singChainIn_sum d.support _ fun s hs => ?_
    rw [← mul_one (d s), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    apply singChainIn_smul
    simp only [singSd1, Finsupp.linearCombination_single, one_smul]
    exact singMap_preserve_in (hd s hs) (univSd1 p k)

theorem singSd_small_preserve {p : ℕ} {X : Type*} [PseudoMetricSpace X] {η : ℝ} (m k : ℕ)
    {c : SingChain p X k} (hc : SingChainSmall η c) : SingChainSmall η (singSd p m k c) := by
  induction m generalizing c with
  | zero => exact hc
  | succ m ih =>
    simp only [singSd, LinearMap.comp_apply]
    set d := singSd p m k c
    have hd : SingChainSmall η d := ih hc
    rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
    refine singChainSmall_sum d.support _ fun s hs => ?_
    rw [← mul_one (d s), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    apply singChainSmall_smul
    simp only [singSd1, Finsupp.linearCombination_single, one_smul]
    exact singMap_preserve_small (hd s hs) (univSd1 p k)

theorem singSdHomotopy_in {p : ℕ} {X : Type*} [TopologicalSpace X] {S : Set X} (m k : ℕ)
    {c : SingChain p X k} (hc : SingChainIn S c) : SingChainIn S (singSdHomotopy p m k c) := by
  induction m with
  | zero => simpa [singSdHomotopy] using singChainIn_zero S
  | succ m ih =>
    simp only [singSdHomotopy, LinearMap.add_apply, LinearMap.comp_apply]
    refine singChainIn_add ?_ ih
    set d := singSd p m k c
    have hd : SingChainIn S d := singSd_in m k hc
    rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
    refine singChainIn_sum d.support _ fun s hs => ?_
    rw [← mul_one (d s), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    apply singChainIn_smul
    simp only [singSdHomotopy1, Finsupp.linearCombination_single, one_smul]
    exact singMap_preserve_in (hd s hs) (univPrism1 p k)

theorem singSdHomotopy_small_preserve {p : ℕ} {X : Type*} [PseudoMetricSpace X] {η : ℝ} (m k : ℕ)
    {c : SingChain p X k} (hc : SingChainSmall η c) : SingChainSmall η (singSdHomotopy p m k c) := by
  induction m with
  | zero => intro s hs; simp [singSdHomotopy] at hs
  | succ m ih =>
    simp only [singSdHomotopy, LinearMap.add_apply, LinearMap.comp_apply]
    refine singChainSmall_add ?_ ih
    set d := singSd p m k c
    have hd : SingChainSmall η d := singSd_small_preserve m k hc
    rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
    refine singChainSmall_sum d.support _ fun s hs => ?_
    rw [← mul_one (d s), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    apply singChainSmall_smul
    simp only [singSdHomotopy1, Finsupp.linearCombination_single, one_smul]
    exact singMap_preserve_small (hd s hs) (univPrism1 p k)

/-! ### Mesh contraction and `exists_uniform_singSd_small` -/

private lemma dist_affBarycenter_vertex_le {n k : ℕ} (P : OrdTuple (StdSimplex n) k)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ a b, dist (P a) (P b) ≤ D) (m : Fin (k + 1)) :
    dist (affBarycenter P) (P m) ≤ ((k : ℝ) / (k + 1 : ℝ)) * D := by
  rw [Subtype.dist_eq, dist_pi_le_iff (mul_nonneg (div_nonneg (Nat.cast_nonneg k) (by positivity)) hD)]
  intro r
  rw [Real.dist_eq]
  have hpos : (0 : ℝ) < k + 1 := by positivity
  have hdiff : (affBarycenter P).val r - (P m).val r =
      (∑ i ∈ Finset.univ.erase m, ((P i).val r - (P m).val r)) / (k + 1 : ℝ) := by
    have hsum : ∑ i : Fin (k + 1), ((P i).val r - (P m).val r) =
        (∑ i : Fin (k + 1), (P i).val r) - (k + 1 : ℝ) * (P m).val r := by
      simp [Finset.sum_sub_distrib]
    have her : ∑ i : Fin (k + 1), ((P i).val r - (P m).val r) =
        ∑ i ∈ Finset.univ.erase m, ((P i).val r - (P m).val r) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), sub_self, zero_add]
    rw [← her, hsum, sub_div, mul_div_cancel_left₀ _ hpos.ne']
    rfl
  rw [hdiff, abs_div, abs_of_pos hpos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
  calc |∑ i ∈ Finset.univ.erase m, ((P i).val r - (P m).val r)|
      ≤ ∑ i ∈ Finset.univ.erase m, |(P i).val r - (P m).val r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.univ.erase m, D := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist (P i).val (P m).val r).trans (by simpa [Subtype.dist_eq] using hdiam i m)
    _ = (k : ℝ) * D := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
        simp

private lemma dist_affBarycenter_affineSimplex_le {n k : ℕ} (P : OrdTuple (StdSimplex n) k)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ a b, dist (P a) (P b) ≤ D) (w : StdSimplex k) :
    dist (affBarycenter P) (affineSimplex P w) ≤ ((k : ℝ) / (k + 1 : ℝ)) * D := by
  have hbound : 0 ≤ ((k : ℝ) / (k + 1 : ℝ)) * D :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg k) (by positivity)) hD
  rw [Subtype.dist_eq, dist_pi_le_iff hbound]
  intro r
  rw [Real.dist_eq]
  have hdiff : (affBarycenter P).val r - (affineSimplex P w).val r =
      ∑ m : Fin (k + 1), w.val m * ((affBarycenter P).val r - (P m).val r) := by
    simp only [affineSimplex, ContinuousMap.coe_mk, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, w.property.2, one_mul]
  rw [hdiff]
  calc |∑ m : Fin (k + 1), w.val m * ((affBarycenter P).val r - (P m).val r)|
      ≤ ∑ m : Fin (k + 1), |w.val m * ((affBarycenter P).val r - (P m).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin (k + 1), w.val m * (((k : ℝ) / (k + 1 : ℝ)) * D) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul, abs_of_nonneg (w.property.1 m)]
        apply mul_le_mul_of_nonneg_left _ (w.property.1 m)
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist (affBarycenter P).val (P m).val r).trans
          (by simpa [Subtype.dist_eq] using dist_affBarycenter_vertex_le P hD hdiam m)
    _ = ((k : ℝ) / (k + 1 : ℝ)) * D := by rw [← Finset.sum_mul, w.property.2, one_mul]

private lemma dist_affineSimplex_le {n k : ℕ} (Q : OrdTuple (StdSimplex n) k)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ a b, dist (Q a) (Q b) ≤ D) (x y : StdSimplex k) :
    dist (affineSimplex Q x) (affineSimplex Q y) ≤ D := by
  rw [Subtype.dist_eq, dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq]
  have hdiff : (affineSimplex Q x).val r - (affineSimplex Q y).val r =
      ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), (x.val a * y.val b) * ((Q a).val r - (Q b).val r) := by
    simp only [affineSimplex, ContinuousMap.coe_mk, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ a : Fin (k + 1), ∑ b : Fin (k + 1), x.val a * y.val b * (Q a).val r) =
        ∑ a : Fin (k + 1), x.val a * (Q a).val r := by
      refine Finset.sum_congr rfl fun a _ => ?_
      calc ∑ b : Fin (k + 1), x.val a * y.val b * (Q a).val r
          = (x.val a * (Q a).val r) * ∑ b : Fin (k + 1), y.val b := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = x.val a * (Q a).val r := by rw [y.property.2, mul_one]
    have h2 : (∑ a : Fin (k + 1), ∑ b : Fin (k + 1), x.val a * y.val b * (Q b).val r) =
        ∑ b : Fin (k + 1), y.val b * (Q b).val r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc ∑ a : Fin (k + 1), x.val a * y.val b * (Q b).val r
          = (y.val b * (Q b).val r) * ∑ a : Fin (k + 1), x.val a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = y.val b * (Q b).val r := by rw [x.property.2, mul_one]
    rw [h1, h2]
  rw [hdiff]
  calc |∑ a : Fin (k + 1), ∑ b : Fin (k + 1), (x.val a * y.val b) * ((Q a).val r - (Q b).val r)|
      ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), |(x.val a * y.val b) * ((Q a).val r - (Q b).val r)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), (x.val a * y.val b) * D := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        have hxy : 0 ≤ x.val a * y.val b := mul_nonneg (x.property.1 a) (y.property.1 b)
        rw [abs_mul, abs_of_nonneg hxy]
        apply mul_le_mul_of_nonneg_left _ hxy
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist (Q a).val (Q b).val r).trans (by simpa [Subtype.dist_eq] using hdiam a b)
    _ = D := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, y.property.2, mul_one, x.property.2, one_mul]

private lemma sdAff_support_props {p n : ℕ} :
    ∀ (k : ℕ) (P : OrdTuple (StdSimplex n) k) (D : ℝ), 0 ≤ D → (∀ a b, dist (P a) (P b) ≤ D) →
      ∀ Q ∈ (sdAff p k (Finsupp.single P 1)).support,
        (∀ j, ∃ w : StdSimplex k, Q j = affineSimplex P w) ∧
        (∀ a b, dist (Q a) (Q b) ≤ ((k : ℝ) / (k + 1 : ℝ)) * D)
  | 0, P, D, hD, _, Q, hQ => by
    simp only [sdAff, LinearMap.id_apply] at hQ
    have heq : Q = P := Finset.mem_singleton.mp (Finsupp.support_single_subset hQ)
    subst Q
    refine ⟨fun j => ⟨sdStdVertex j, (affineSimplex_stdVertex P j).symm⟩, fun a b => ?_⟩
    fin_cases a; fin_cases b; simp
  | k + 1, P, D, hD, hdiam, Q, hQ => by
    simp only [sdAff, Finsupp.linearCombination_single, one_smul, ordDiff, simpDiff_single,
      map_sum] at hQ
    have hmem : ∀ (I : Finset (Fin (k + 2))) (f : Fin (k + 2) → OrdChain p (StdSimplex n) (k + 1)),
        Q ∈ (∑ i ∈ I, f i).support → ∃ i ∈ I, Q ∈ (f i).support := by
      intro I f hI
      induction I using Finset.induction_on with
      | empty => simp at hI
      | insert a I ha ih =>
        rw [Finset.sum_insert ha] at hI
        rcases Finset.mem_union.mp (Finsupp.support_add hI) with h1 | h2
        · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
        · obtain ⟨i, hi, hqi⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
    obtain ⟨i, _, hi⟩ := hmem Finset.univ _ hQ
    rw [map_smul, map_smul] at hi
    have hi1 := Finsupp.support_smul hi
    set c := sdAff p k (Finsupp.single (ordFace i P) 1)
    have hcone : ∃ Q' ∈ c.support, Q = Fin.cons (α := fun _ => StdSimplex n) (affBarycenter P) Q' := by
      rw [← Finsupp.sum_single c, Finsupp.sum, map_sum] at hi1
      have hmem2 : ∀ (I : Finset (OrdTuple (StdSimplex n) k))
          (f : OrdTuple (StdSimplex n) k → OrdChain p (StdSimplex n) (k + 1)),
          Q ∈ (∑ x ∈ I, f x).support → ∃ x ∈ I, Q ∈ (f x).support := by
        intro I f hI
        induction I using Finset.induction_on with
        | empty => simp at hI
        | insert a I ha ih =>
          rw [Finset.sum_insert ha] at hI
          rcases Finset.mem_union.mp (Finsupp.support_add hI) with h1 | h2
          · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
          · obtain ⟨x, hx, hqx⟩ := ih h2; exact ⟨x, Finset.mem_insert_of_mem hx, hqx⟩
      obtain ⟨Q', hQ', hq⟩ := hmem2 c.support _ hi1
      simp only [affCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hq
      exact ⟨Q', hQ', Finset.mem_singleton.mp (Finsupp.support_single_subset hq)⟩
    obtain ⟨Q', hQ', rfl⟩ := hcone
    have hface_diam : ∀ a b, dist (ordFace i P a) (ordFace i P b) ≤ D :=
      fun a b => hdiam (i.succAbove a) (i.succAbove b)
    obtain ⟨hconv', hdiam'⟩ := sdAff_support_props k (ordFace i P) D hD hface_diam Q' hQ'
    have hconv : ∀ j : Fin (k + 2), ∃ w : StdSimplex (k + 1),
        Fin.cons (α := fun _ => StdSimplex n) (affBarycenter P) Q' j = affineSimplex P w := by
      intro j
      cases j using Fin.cases with
      | zero =>
        refine ⟨affBarycenter (stdIdTuple (k + 1)), ?_⟩
        rw [affineSimplex_affBarycenter]
        exact congrArg affBarycenter (funext fun m => (affineSimplex_stdVertex P m).symm)
      | succ j' =>
        obtain ⟨w', hw'⟩ := hconv' j'
        refine ⟨stdFaceMap i w', ?_⟩
        simp only [Fin.cons_succ, hw']
        exact (congrFun (congrArg DFunLike.coe (singFace_affineSimplex i P)) w').symm
    refine ⟨hconv, fun a b => ?_⟩
    have hfrac : ((k : ℝ) / (k + 1 : ℝ)) ≤ (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, dist_self]
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) hD
      | succ b' =>
        obtain ⟨w, hw⟩ := hconv b'.succ
        simpa only [Fin.cons_zero, Fin.cons_succ, hw] using
          dist_affBarycenter_affineSimplex_le P hD hdiam w
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        obtain ⟨w, hw⟩ := hconv a'.succ
        rw [dist_comm]
        simpa only [Fin.cons_zero, Fin.cons_succ, hw] using
          dist_affBarycenter_affineSimplex_le P hD hdiam w
      | succ b' =>
        simp only [Fin.cons_succ]
        exact (hdiam' a' b').trans (mul_le_mul_of_nonneg_right hfrac hD)

private lemma sdAff_iter_diam {p k : ℕ} :
    ∀ (m : ℕ) (Q : OrdTuple (StdSimplex k) k),
      Q ∈ ((sdAff p (n := k) k)^[m] (Finsupp.single (stdIdTuple k) 1)).support →
      ∀ a b, dist (Q a) (Q b) ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ m
  | 0, Q, hQ => by
    simp only [Function.iterate_zero, id_eq] at hQ
    have heq : Q = stdIdTuple k := Finset.mem_singleton.mp (Finsupp.support_single_subset hQ)
    subst heq
    intro a b
    rw [pow_zero, Subtype.dist_eq, dist_pi_le_iff (by norm_num)]
    intro r; rw [Real.dist_eq]
    simp only [stdIdTuple, sdStdVertex]
    split_ifs <;> norm_num
  | m + 1, Q, hQ => by
    rw [Function.iterate_succ_apply'] at hQ
    set c := (sdAff p (n := k) k)^[m] (Finsupp.single (stdIdTuple k) 1)
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum] at hQ
    have hmem : ∀ (I : Finset (OrdTuple (StdSimplex k) k))
        (f : OrdTuple (StdSimplex k) k → OrdChain p (StdSimplex k) k),
        Q ∈ (∑ x ∈ I, f x).support → ∃ x ∈ I, Q ∈ (f x).support := by
      intro I f hI
      induction I using Finset.induction_on with
      | empty => simp at hI
      | insert a I ha ih =>
        rw [Finset.sum_insert ha] at hI
        rcases Finset.mem_union.mp (Finsupp.support_add hI) with h1 | h2
        · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
        · obtain ⟨x, hx, hqx⟩ := ih h2; exact ⟨x, Finset.mem_insert_of_mem hx, hqx⟩
    obtain ⟨P, hP, hQP⟩ := hmem c.support _ hQ
    rw [← mul_one (c P), ← smul_eq_mul, ← Finsupp.smul_single, map_smul] at hQP
    have hQP1 := Finsupp.support_smul hQP
    have hD : (0 : ℝ) ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ m :=
      pow_nonneg (div_nonneg (Nat.cast_nonneg k) (by positivity)) m
    have hdiamP := sdAff_iter_diam m P hP
    have hres := (sdAff_support_props k P _ hD hdiamP Q hQP1).2
    intro a b
    simpa [pow_succ, mul_comm] using hres a b

private lemma singSd_single_eq_iter (p : ℕ) {X : Type*} [TopologicalSpace X] (m k : ℕ)
    (s : SingSimplex k X) :
    singSd p m k (Finsupp.single s 1) =
      singMap p s k (affRealize p ((sdAff p (n := k) k)^[m] (Finsupp.single (stdIdTuple k) 1))) := by
  induction m with
  | zero => simp [singSd, singMap, affRealize, affineSimplex_stdIdTuple]
  | succ m ih =>
    simp only [singSd, LinearMap.comp_apply, ih, Function.iterate_succ_apply']
    have hnat := congrFun (congrArg DFunLike.coe (singSd1_nat p s k))
      (affRealize p ((sdAff p (n := k) k)^[m] (Finsupp.single (stdIdTuple k) 1)))
    simp only [LinearMap.comp_apply] at hnat
    rw [← hnat, singSd1_affRealize]

/-- Uniform mesh-shrinking theorem: for any finite set `F` of singular `k`-simplices and `η > 0`,
    a single subdivision iterate `m` makes `singSd m` of every simplex in `F` `η`-small! -/
theorem exists_uniform_singSd_small (p : ℕ) {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (F : Finset (SingSimplex k X)) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, ∀ s ∈ F, SingChainSmall η (singSd p m k (Finsupp.single s 1)) := by
  have : CompactSpace (StdSimplex k) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (k + 1)))
  have hsingle : ∀ s : SingSimplex k X, ∃ δ > 0, ∀ x y : StdSimplex k, dist x y < δ → dist (s x) (s y) < η :=
    fun s => Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous s.continuous) η hη
  have hdelta : ∃ δ > 0, ∀ s ∈ F, ∀ x y : StdSimplex k, dist x y < δ → dist (s x) (s y) < η := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun _ h => by simp at h⟩
    | insert s F hs ih =>
      obtain ⟨δ1, hδ1, h1⟩ := hsingle s
      obtain ⟨δ2, hδ2, h2⟩ := ih
      refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun t ht x y hxy => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact h1 x y (lt_of_lt_of_le hxy (min_le_left _ _))
      · exact h2 t ht' x y (lt_of_lt_of_le hxy (min_le_right _ _))
  obtain ⟨δ, hδ, hF⟩ := hdelta
  have hlt1 : (k : ℝ) / (k + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ hlt1
  refine ⟨m, fun s hs τ hτ => ?_⟩
  rw [singSd_single_eq_iter] at hτ
  set c := (sdAff p (n := k) k)^[m] (Finsupp.single (stdIdTuple k) 1)
  have hmem_map : ∃ Q ∈ c.support, τ = s.comp (affineSimplex Q) := by
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum] at hτ
    have hmem : ∀ (I : Finset (OrdTuple (StdSimplex k) k))
        (f : OrdTuple (StdSimplex k) k → SingChain p X k),
        τ ∈ (∑ x ∈ I, f x).support → ∃ x ∈ I, τ ∈ (f x).support := by
      intro I f hI
      induction I using Finset.induction_on with
      | empty => simp at hI
      | insert a I ha ih =>
        rw [Finset.sum_insert ha] at hI
        rcases Finset.mem_union.mp (Finsupp.support_add hI) with h1 | h2
        · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
        · obtain ⟨x, hx, hqx⟩ := ih h2; exact ⟨x, Finset.mem_insert_of_mem hx, hqx⟩
    obtain ⟨Q, hQ, hτQ⟩ := hmem c.support _ hτ
    simp only [affRealize, singMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hτQ
    exact ⟨Q, hQ, Finset.mem_singleton.mp (Finsupp.support_single_subset hτQ)⟩
  obtain ⟨Q, hQ, rfl⟩ := hmem_map
  intro x y
  have hD : (0 : ℝ) ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ m :=
    pow_nonneg (div_nonneg (Nat.cast_nonneg k) (by positivity)) m
  exact hF s hs (affineSimplex Q x) (affineSimplex Q y)
    ((dist_affineSimplex_le Q hD (sdAff_iter_diam m Q hQ) x y).trans_lt hm)

end BlagojevicTverberg
end
