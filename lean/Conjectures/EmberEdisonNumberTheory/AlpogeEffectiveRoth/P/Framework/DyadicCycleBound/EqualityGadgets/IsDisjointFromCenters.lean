module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ComapEqValuation
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ExtendSupp

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x w s : ℕ} {p : AddMonoidAlgebraData} {ι : Type}

def addSubgroupInProof_41 (y : Bool → addSubgroupInProof x w → F) (t : Bool × addSubgroupInProof x w → F) : Fin 4 → addSubgroupInProof x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]

def submoduleInProof_371 (S : subalgebraInProof_3 D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w → F) (y : addSubgroupInProof x w → F)
    (f₁ : addSubgroupInProof c w → F) (t₁ : addSubgroupInProof (x + 1 - c) w → F) (t : Bool × addSubgroupInProof x w → F) : submoduleInProof_3 :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def submoduleInProof_479 (S : subalgebraInProof_3 D i p x w s) (h b : Bool) (z y : addSubgroupInProof x w → F) (t : Bool × addSubgroupInProof x w → F) : submoduleInProof_3 :=
  cond b (adjoinEqTop (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : subalgebraInProof_3 D i p x w s)

lemma subgroupGtSubmodule_2 [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → addSubgroupInProof x w → F} {f₁ : (ι → F) → addSubgroupInProof c w → F} {t₁ : (ι → F) → addSubgroupInProof (x + 1 - c) w → F}
    {t : (ι → F) → Bool × addSubgroupInProof x w → F} (hθ : ∀ k, CompCondition (θ · k)) (hy : ∀ k, CompCondition (y · k)) (hf : ∀ k, CompCondition (f₁ · k))
    (ht₁ : ∀ k, CompCondition (t₁ · k)) (ht : ∀ k, CompCondition (t · k)) :
    subgroupInProof_3 D i ((x + 4) * s) fun u => submoduleInProof_371 S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  swap
  · exact (S.addSubgroupInProof_23 c 2 (fun _ => hθ _) hy hf ht₁).mono (by nlinarith) fun _ => rfl
  let κ := (ι ⊕ addSubgroupInProof c w) ⊕ addSubgroupInProof (x + 1 - c) w
  let r : ι → κ := fun j => .inl (.inl j)
  have v0 : ∀ q : addSubgroupInProof c w, CompCondition fun u : κ → F => u (.inl (.inr q)) := fun _ => .existsArithmeticAbelianHeights _
  have v1 : ∀ q : addSubgroupInProof (x + 1 - c) w, CompCondition fun u : κ → F => u (.inr q) := fun _ => .existsArithmeticAbelianHeights _
  refine (((S.addSubgroupInProof_23 c 0 (fun k => (hθ ((), k)).supportEqAlgebraMap r) (fun k => (hy k).supportEqAlgebraMap r) v0 v1).mul
    (S.addSubgroupInProof_23 c 1 (fun k => (hθ ((), k)).supportEqAlgebraMap r) (fun k => (ht (false, k)).supportEqAlgebraMap r) v0 fun k => (ht₁ k).supportEqAlgebraMap r)).mul
    (S.addSubgroupInProof_23 c 3 (fun k => (hθ ((), k)).supportEqAlgebraMap r) (fun k => (ht (true, k)).supportEqAlgebraMap r) (fun k => (hf k).supportEqAlgebraMap r)
      v1)).mprInProof.mprInProof.mono ?_ fun _ => rfl
  have : (c + (x + 1 - c)) * w ≤ (x + 1) * s := Nat.mul_le_mul (by omega) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma subgroupGtSubmodule (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → addSubgroupInProof x w → F} {t : (ι → F) → Bool × addSubgroupInProof x w → F}
    (hz : ∀ k, CompCondition (z · k)) (hy : ∀ k, CompCondition (y · k)) (ht : ∀ k, CompCondition (t · k)) :
    subgroupInProof_3 D i ((x + 4) * s) fun u => submoduleInProof_479 S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.subgroupGt h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, ht _, hz _, ht _]
  · refine (subgroupInProof_3.fderivBound (submoduleGt_8 hz hy)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left x hs]

lemma submoduleEqAddSubgroup_3 (c : Fin (x + 1)) (y : Bool → addSubgroupInProof x w → F) (t : Bool × addSubgroupInProof x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, submoduleInProof_371 S c b θ (y b) f₁ t₁ t = hat S.P c (addSubgroupInProof_41 y t) := by
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (.refl F)) _ _ fun θ => ?_
  simp only [Fintype.prod_bool, submoduleInProof_371, cond, mul_sum]
  refine Eq.trans (sum_congr rfl fun f₁ _ => sum_comm.trans (sum_congr rfl fun f₀ _ => sum_comm)) (sum_comm.trans ?_)
  refine sum_congr rfl fun f₀ _ => sum_congr rfl fun f₁ _ => sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  exact (mul_assoc ..).symm.trans (congrArg (· * _) (mul_comm ..))

lemma submoduleEqAddSubgroup_5 (h : Bool) (y : Bool → addSubgroupInProof x w → F) (t : Bool × addSubgroupInProof x w → F) :
    ∑ z, ∏ b, submoduleInProof_479 S h b z (y b) t = S.G h (addSubgroupInProof_41 y t) := by
  simp only [Fintype.prod_bool, submoduleInProof_479, cond, sumIdentity_4]
  rfl

def idealInclusion (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def idealInclusionIsDisjointFrom (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := adjoinEqTop (idealInclusion c q.1 = q.2)
def IsDisjointFromCenters (m : Bool × Fin (x + 2) → F) (σ : submoduleInProof_7 x w → F) : Prop := ∀ q : submoduleInProof_7 x w, m (q.1, q.2.1) = 0 → σ q = 0
def depInProof_11 (c : Fin (x + 1)) (q : addSubgroupInProof c w) : submoduleInProof_7 x w := (true, ⟨idealInclusion c true, q⟩)
def submoduleInProof_422 (c : Fin (x + 1)) (q : addSubgroupInProof (x + 1 - c) w) : submoduleInProof_7 x w := (false, ⟨idealInclusion c false, q⟩)

lemma elimEqCard_2 (c : Fin (x + 1)) (H : (addSubgroupInProof c w → F) → (addSubgroupInProof (x + 1 - c) w → F) → submoduleInProof_3) :
    ∑ σ : submoduleInProof_7 x w → F, adjoinEqTop (IsDisjointFromCenters (idealInclusionIsDisjointFrom c) σ) * H (fun q => σ (depInProof_11 c q)) (fun q => σ (submoduleInProof_422 c q)) =
      ∑ f, ∑ t, H f t := by
  have inj : (Sum.elim (depInProof_11 c) (submoduleInProof_422 c) : _ → submoduleInProof_7 x w).Injective := by
    rintro (q | q) (q' | q') h
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
  have := rangeIdentity_6 0 _ inj fun u => H (fun q => u (.inl q)) fun q => u (.inr q)
  rw [inlEqSum] at this
  refine Eq.trans (sum_congr rfl fun σ _ => congrArg (· * _) (propextExactsEq (forall_congr' ?_))) this
  rintro ⟨h, c', q⟩
  refine imp_congr_left (iffR.trans (not_congr ⟨fun e => ?_, ?_⟩))
  · dsimp only at e
    subst e
    cases h
    exacts [⟨.inr q, rfl⟩, ⟨.inl q, rfl⟩]
  · rintro ⟨k | k, e⟩ <;> cases e <;> rfl
lemma isDisjointFromCentersEqR (r : submoduleInProof_3) : ∑ σ : submoduleInProof_7 x w → F, adjoinEqTop (IsDisjointFromCenters 0 σ) * r = r := by
  simp only [IsDisjointFromCenters, Pi.zero_apply, forall_const, ← funext_iff, sumIdentity_4]
lemma cardLeAdd_13 : card (submoduleInProof_7 x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul_right w c.2.le).trans_eq (by simp))

def elimLast_2 : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (elimInProof_36 none fun _ : Unit => Fin.last x) (idealInclusionIsDisjointFrom c))
    fun h => Sum.elim (elimInProof_36 (some h) Fin.castSucc) 0
lemma aIdentity_87 {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' :=
  ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
lemma elimLast : (elimLast_2 (x := x)).Injective := by
  rintro (c | h) (c' | h') k
  · have := pIff_2.1 ((congrFun (aIdentity_87 k).2 (true, idealInclusion c true)).symm.trans (oneIdentity_2 rfl))
    exact congrArg _ (Fin.ext (congrArg Fin.val this).symm)
  · cases tIdentity_4 (aIdentity_87 k).1
  · cases tIdentity_4 (aIdentity_87 k).1
  · cases tIdentity_4 (aIdentity_87 k).1; rfl

def submoduleInProof_511 (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : addSubgroupInProof x w → F) (σ : submoduleInProof_7 x w → F) (t : Bool × addSubgroupInProof x w → F) : submoduleInProof_3 :=
  adjoinEqTop (IsLeftCondition (fun j => u (.inl j)) θ) * adjoinEqTop (IsDisjointFromCenters (fun j => u (.inr j)) σ) * comapEqValuation elimLast_2 u
    (Sum.elim (fun c => submoduleInProof_371 S c b (inrInProof_2 (fun _ => Fin.last x) θ) y (fun q => σ (depInProof_11 c q)) (fun q => σ (submoduleInProof_422 c q)) t)
      fun h => submoduleInProof_479 S h b (inrInProof_2 Fin.castSucc θ) y t)

lemma inlEqElimLast {b u θ y σ t} (h : submoduleInProof_511 S b u θ y σ t ≠ 0) :
    IsLeftCondition (fun j => u (.inl j)) θ ∧ IsDisjointFromCenters (fun j => u (.inr j)) σ ∧ ∃ m, u = elimLast_2 m :=
  ⟨prodIdentityIndep (left_ne_zero_of_mul (left_ne_zero_of_mul h)), prodIdentityIndep (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    aEqMaskSubmodule (right_ne_zero_of_mul h)⟩

variable (y : Bool → addSubgroupInProof x w → F) (σ : Bool → submoduleInProof_7 x w → F) (t : Bool × addSubgroupInProof x w → F)
lemma submoduleEqIsDisjointFromCenters_2 (c) : ∑ θ, ∏ b, submoduleInProof_511 S b (elimLast_2 (.inl c)) θ (y b) (σ b) t =
    (∏ b, adjoinEqTop (IsDisjointFromCenters (idealInclusionIsDisjointFrom c) (σ b))) *
      ∑ θ, ∏ b, submoduleInProof_371 S c b θ (y b) (fun q => σ b (depInProof_11 c q)) (fun q => σ b (submoduleInProof_422 c q)) t := by
  rw [← elimEqSum (R := Fin (x + 1)) none (e := fun _ : Unit => Fin.last x) fun _ _ _ => rfl, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [submoduleInProof_511, maskSubmoduleIdentity elimLast, prod_mul_distrib, prodIdentity (X := Bool) fun _ => IsLeftCondition _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)
lemma submoduleEqIsDisjointFromCenters (h) : ∑ θ, ∏ b, submoduleInProof_511 S b (elimLast_2 (.inr h)) θ (y b) (σ b) t =
    (∏ b, adjoinEqTop (IsDisjointFromCenters 0 (σ b))) * S.G h (addSubgroupInProof_41 y t) := by
  rw [← submoduleEqAddSubgroup_5, ← elimEqSum (some h) (Fin.castSucc_injective x), mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [submoduleInProof_511, maskSubmoduleIdentity elimLast, prod_mul_distrib, prodIdentity (X := Bool) fun _ => IsLeftCondition _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)

lemma submoduleEqElim_9 (m) : ∑ θ, ∑ σ, ∏ b, submoduleInProof_511 S b (elimLast_2 m) θ (y b) σ t =
    m.elim (hat S.P · (addSubgroupInProof_41 y t)) (S.G · (addSubgroupInProof_41 y t)) := by
  rw [sum_comm]
  rcases m with c | h
  · simp only [submoduleEqIsDisjointFromCenters_2 S y (fun _ => _), prodIdentity, forall_const]
    rw [elimEqCard_2 c fun f₁ t₁ => ∑ θ, ∏ b, submoduleInProof_371 S c b θ (y b) f₁ t₁ t, Sum.elim_inl, ← submoduleEqAddSubgroup_3]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  · simp only [submoduleEqIsDisjointFromCenters S y (fun _ => _), prodIdentity, forall_const, isDisjointFromCentersEqR, Sum.elim_inr]

abbrev addSubgroupSubmodule_2 (x w : ℕ) (h : Bool) : Bool × (addSubgroupInProof x w ⊕ submoduleInProof_7 x w) ⊕ Bool × addSubgroupInProof x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma cutOutInWeightGtIsDisjointFrom (h : Bool) (m : Bool × Fin (x + 2) → F) :
    CutOutInWeightImpl (addSubgroupSubmodule_2 x w h) 0 fun Y => ∏ b, adjoinEqTop (IsDisjointFromCenters m fun q => Y (.inl (b, .inr q))) :=
  ((CutOutInWeightImpl.inlMemInr fun b => CutOutInWeightImpl.inlMemInr fun q : submoduleInProof_7 x w => cutOutInWeightGt_4 (fun _ : Unit => .inl (b, .inr q)) _ (fun _ => rfl)
    fun u => adjoinEqTop (m (q.1, q.2.1) = 0 → u () = 0)).mono (by simp)).congr fun Y => by simp only [prodIdentity, IsDisjointFromCenters]

lemma cutOutInWeightGtSubmodule_4 (h : Bool) (c : Fin (x + 1)) : CutOutInWeightImpl (addSubgroupSubmodule_2 x w h) ((x + 1 - idealInclusion c h) * w + w) fun Y =>
    ∑ θ, ∏ b, submoduleInProof_371 S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (depInProof_11 c q))))
      (fun q => Y (.inl (b, .inr (submoduleInProof_422 c q)))) fun q => Y (.inr q) := by
  refine (cutOutInWeightGtSum (b := (x + 1 - idealInclusion c h) * w) fun θ => ?_).mono (by simp)
  let P := fun v => S.P c v fun k => θ ((), k)
  have k2Impl := cutOutInWeightGtR (sd := addSubgroupSubmodule_2 x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (depInProof_11 c q)))
    (fun q => .inl (true, .inr (submoduleInProof_422 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (P 2)
  cases h
  · have k1Impl := fun f₀ => cutOutInWeightGt_3 (sd := addSubgroupSubmodule_2 x w false) (fun q => .inr (false, q))
      (fun q => .inl (false, .inr (submoduleInProof_422 c q))) true (fun _ => rfl) (fun _ => rfl) fun X t₁ => P 1 X f₀ t₁
    have hKeyIdentity_4 := fun f₀ => cutOutInWeightGtR (sd := addSubgroupSubmodule_2 x w false) (fun q => .inl (false, .inl q))
      (fun q => .inr (true, q)) (fun q => .inl (false, .inr (depInProof_11 c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₃ f₁ => ∑ t₀, P 0 X₀ f₀ t₀ * P 3 X₃ f₁ t₀
    refine ((k2Impl.mul (cutOutInWeightGtSum fun f₀ => (k1Impl f₀).mul (hKeyIdentity_4 f₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [idealInclusion, Nat.cast_sub c.2.le]
    · refine (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_congr rfl fun f₀ _ => ?_))
      rw [mul_sum]
      exact sum_congr rfl fun t₀ _ => (mul_assoc ..).trans (mul_left_comm ..)
  · have k3 := fun t₀ => cutOutInWeightGt_3 (sd := addSubgroupSubmodule_2 x w true) (fun q => .inr (true, q))
      (fun q => .inl (false, .inr (depInProof_11 c q))) true (fun _ => rfl) (fun _ => rfl) fun X f₁ => P 3 X f₁ t₀
    have hInlIdentity_16 := fun t₀ => cutOutInWeightGtR (sd := addSubgroupSubmodule_2 x w true) (fun q => .inl (false, .inl q))
      (fun q => .inr (false, q)) (fun q => .inl (false, .inr (submoduleInProof_422 c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₁ t₁ => ∑ f₀, P 0 X₀ f₀ t₀ * P 1 X₁ f₀ t₁
    refine ((k2Impl.mul (cutOutInWeightGtSum fun t₀ => (hInlIdentity_16 t₀).mul (k3 t₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [idealInclusion, Nat.cast_sub c.2.le]
    · exact (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_comm.trans (sum_congr rfl fun t₀ _ => (sum_mul ..).symm)))

lemma cutOutInWeightGtAddSubgroup (h : Bool) (G : (Fin 4 → addSubgroupInProof x w → F) → submoduleInProof_3) : CutOutInWeightImpl (addSubgroupSubmodule_2 x w h) (x * w) fun Y =>
    G (addSubgroupInProof_41 (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  have k := fun (T : (addSubgroupInProof x w → F) → (Bool × addSubgroupInProof x w → F) → (addSubgroupInProof x w → F) → submoduleInProof_3) =>
    (cutOutInWeightGt_2 (sd := addSubgroupSubmodule_2 x w h) (fun q => .inr (h, q)) true (fun _ => by simp) fun u =>
      cutOutInWeightGt_3 (fun q : Bool × addSubgroupInProof x w => .inl (q.1, .inl q.2)) (fun q => .inr (!h, q)) false (fun _ => rfl)
        (fun _ => by simp) (T u)).mono (b' := x * w) (by simp)
  cases h
  · exact k fun u y v => G ![fun q => y (false, q), u, fun q => y (true, q), v]
  · exact k fun u y v => G ![fun q => y (false, q), v, fun q => y (true, q), u]

lemma subgroupGtSubmodule_5 [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → addSubgroupInProof x w → F} {σ : (ι → F) → submoduleInProof_7 x w → F}
    {t : (ι → F) → Bool × addSubgroupInProof x w → F} (hu : ∀ k, CompCondition (u · k)) (hθ : ∀ k, CompCondition (θ · k)) (hy : ∀ k, CompCondition (y · k))
    (hσ : ∀ k, CompCondition (σ · k)) (ht : ∀ k, CompCondition (t · k)) :
    subgroupInProof_3 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => submoduleInProof_511 S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((subgroupGt_2 (fun j => hu (.inl j)) hθ).mul (subgroupInProof_3.fderivBound (submoduleGt fun q : submoduleInProof_7 x w =>
    submoduleGt_2 (hu (.inr (q.1, q.2.1))) (hσ q) (hσ q) fun a b _ => a = 0 → b = 0))).mul
    (subgroupGtMaskSubmodule (s := (x + 4) * s) hu ?_)).mono ?_ fun _ => rfl
  · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [subgroupGtSubmodule_2 S hs c b (fun _ => hθ _) hy (fun _ => hσ _) (fun _ => hσ _) ht,
      subgroupGtSubmodule S hs h b (fun _ => hθ _) hy ht]
  · have h1 := (cardLeAdd_13 (x := x) (w := w)).trans (by gcongr : _ ≤ 2 * ((x + 2) * ((x + 2) * s)))
    have h2 := Nat.mul_le_mul_left (2 + (x + 1)) hs
    generalize card (submoduleInProof_7 x w) = n at h1 ⊢
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]

lemma oneBound_178 (c : Fin (x + 1)) (h : Bool) : wt (fun c' => idealInclusionIsDisjointFrom c (h, c')) ≤ 1 := by
  simp [wt, idealInclusionIsDisjointFrom, pIff_2, filter_eq]

private lemma submoduleIdentity_186 {c θ y f₁ t₁ t} :
    submoduleInProof_371 S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma submoduleIdentity_143 {h z y t} : submoduleInProof_479 S h true z y t = adjoinEqTop (z = y) := (rfl)
private lemma submoduleIdentity_182 {u θ y σ t t'} : submoduleInProof_511 S true u θ y σ t = submoduleInProof_511 S true u θ y σ t' := by
  simp only [submoduleInProof_511, submoduleIdentity_186, submoduleIdentity_143]

include S in
theorem inlGtInl (hs : w ≤ s) : AddSubgroupSubmoduleCondition_3 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have inlGt := fun b => subgroupGtSubmodule_5 S hs b (ι := (_ ⊕ _) ⊕ (_ ⊕ _) ⊕ _) (u := fun z j => z (.inl (.inl j)))
    (θ := fun z j => z (.inl (.inr j))) (y := fun z j => z (.inr (.inl (.inl j))))
    (σ := fun z j => z (.inr (.inl (.inr j)))) (t := fun z j => z (.inr (.inr j))) (fun _ => .existsArithmeticAbelianHeights _) (fun _ => .existsArithmeticAbelianHeights _)
    (fun _ => .existsArithmeticAbelianHeights _) (fun _ => .existsArithmeticAbelianHeights _) fun _ => .existsArithmeticAbelianHeights _
  refine ⟨_, fun b => (inlGt b).1, fun b => (inlGt b).2, fun u y t t' => ?_, fun b a m θ y σ t h => ?_, fun y t => ?_,
    fun h a m => ?_⟩
  · exact submoduleIdentity_182 S
  · obtain ⟨h1, h2, n, e⟩ := inlEqElimLast S (u := Sum.elim a m) (θ := θ) (σ := σ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), fun h c k => h2 (h, ⟨c, k⟩), ?_⟩
    rcases n with c | h <;> obtain ⟨rfl, rfl⟩ := aIdentity_87 e
    · simp [oneBound_178, elimEqZero_3, elimIdentity_10 none fun (_ _ : Unit) _ => rfl]
    · refine ⟨fun _ => by simp [wt], ?_⟩
      simp [elimIdentity_10 _ (Fin.castSucc_injective x), elimEqOne]
  · have := S.triImpl (addSubgroupInProof_41 y t)
    convert this using 1
    · simp [addSubgroupInProof_41, funext_iff]
    · funext st
      simp only [Sum.elim_inl, Sum.elim_inr, mul_sum (s := univ (α := Bool × Fin (x + 2) → F))]
      refine (inlEqSum fun u => adjoinEqTop (InlCondition_2 (fun j => u (.inl j)) st) *
        ∑ θ, ∑ σ, ∏ b, submoduleInProof_511 S b u θ (y b) σ t).symm.trans ?_
      rw [sumEqMaskSubmodule elimLast fun u h => ?_]
      · simp only [submoduleEqElim_9, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp only [elimLast_2, Sum.elim_inl, Sum.elim_inr, elimIff_3, sumEqElim_2]
      · obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
        obtain ⟨σ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
        exact (inlEqElimLast S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ n, Sum.elim a m = elimLast_2 n
    swap
    · refine CutOutInWeightImpl.aevalIff.congr fun Y => by_contra fun k => q ?_
      obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
      exact (inlEqElimLast S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
    obtain ⟨c | h', e⟩ := q <;> obtain ⟨rfl, rfl⟩ := aIdentity_87 e
    · refine (((cutOutInWeightGtIsDisjointFrom h _).mul (cutOutInWeightGtSubmodule_4 S h c)).mono (le_of_eq ?_)).congr fun Y => submoduleEqIsDisjointFromCenters_2 S ..
      simp only [idealInclusionIsDisjointFrom, pIff_2, sum_ite_eq, mem_univ, ite_true]
      ring
    · refine (((cutOutInWeightGtIsDisjointFrom h _).mul (cutOutInWeightGtAddSubgroup h (S.G h'))).mono ?_).congr fun Y => submoduleEqIsDisjointFromCenters S ..
      simp

end
end ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
