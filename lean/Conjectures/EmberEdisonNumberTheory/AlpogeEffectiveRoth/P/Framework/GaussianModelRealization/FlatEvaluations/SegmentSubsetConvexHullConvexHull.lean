module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory
open Flat (Vleft)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem expBound_230 (a : kroneckerMapTraceEnd) : a.ex F G ≤ Real.exp (a.zMod_7 F / G) := by
  unfold kroneckerMapTraceEnd.ex
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

theorem expBound_123 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → EuclideanPlane)
    (hG : 0 < G) {v : ℝ} (hvImpl : Vleft y ≤ v) : (kroneckerMapTraceEnd.mvPolynomialIdentity M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  refine (expBound_230 F _).trans ?_
  rw [kroneckerMapTraceEnd.zModEqVleft]
  have := Real.log_natCast_nonneg (Fintype.card M)
  gcongr

theorem shiftIdentity_6 (a : kroneckerMapTraceEnd) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact ((ite_eq_right h).trans (by rw [kroneckerMapTraceEnd.shiftEqZMod F a h])).trans (ite_eq_right h).symm

theorem inlIdentity_58 (t u : mvPolynomialMatrix A) (z : ∀ v, (evalEqZero s t u).X v) :
    (evalEqZero s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp only [evalEqZero, kroneckerMapTraceEnd.up, integralIdentityIdentity_2, ite_mul, zero_mul, one_mul]
  exact sum_congr rfl fun ω _ => by convert Fintype.sum_ite_eq ω _

theorem logIdentity_142 {t u : mvPolynomialMatrix A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0) (z : ∀ v, (evalEqZero s t u).X v) :
    (evalEqZero s t u).supportLeUniv z = t.finsuppStrictBound + u.finsuppStrictBound - s * Real.log (Fintype.card A) := by
  have : ∑ v, (evalEqZero s t u).wt v (z v) = 0 := sum_eq_zero fun v _ => by
    rcases v with l | l
    exacts [ht l _, hu l _]
  rw [kroneckerMapTraceEnd.supportLeUniv, this, zero_add]
  rfl

open Classical in
def elimPos (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : mvPolynomialMatrix M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  finsuppStrictBound := c

theorem elimPosGt (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    ImpCongrRightData (elimPos M q c) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right h
  wt _ _ := rfl

private theorem elimPosZXCondition {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ) (q' : Q' → ℝ)
    (c c' : ℝ) : (evalEqZero s (elimPos M q c) (elimPos M q' c')).ZXCondition
      ((kroneckerMapTraceEnd.mvPolynomialIdentity M (evalEqZero s (elimPos M q c) (elimPos M q' c')).y).up (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
    fun z _ => ?_
  · rw [prod_const_one, one_mul, inlIdentity_58]
    refine (Fintype.sum_eq_single (α := M) (z (.inl none)) fun ω hω => ?_).trans ?_
    · exact mul_eq_zero_of_left ((elimPosGt M q c).zero ω _ fun H => hω (congrFun H none).symm) _
    by_cases H : (fun l => z (.inl l)) = (fun _ => z (.inl none) : Option Q → M) ∧
        (fun l => z (.inr l)) = (fun _ => z (.inl none) : Option Q' → M)
    · have all : ∀ u, (Sum.rec (fun _ => id) (fun _ => id) u : (evalEqZero s (elimPos M q c) (elimPos M q' c')).X u → M) (z u) =
          z (.inl none) := by
        rintro (l | l)
        exacts [congrFun H.1 l, congrFun H.2 l]
      exact ((congrArg₂ (· * ·) (ite_eq_left H.1) (ite_eq_left H.2)).trans (mul_one 1)).trans
        (ite_eq_left fun u v => (all u).trans (all v).symm).symm
    · refine (mul_eq_zero.2 ((not_and_or.1 H).imp ((elimPosGt M q c).zero _ _) ((elimPosGt M q' c').zero _ _))).trans
        (ite_eq_right fun H' => H ?_).symm
      exact ⟨funext fun l => H' (.inl l) (.inl none), funext fun l => H' (.inr l) (.inl none)⟩
  · rw [logIdentity_142 (fun _ _ => rfl) fun _ _ => rfl]
    exact le_of_eq (by simp [kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.up, kroneckerMapTraceEnd.mvPolynomialIdentity, elimPos])

private theorem segmentMembership {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : EuclideanPlane) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  rcases (h.1.trans h.2).eq_or_lt with rfl | hα
  · rw [le_antisymm h.2 h.1]
    exact left_mem_segment _ _ _
  · refine ⟨1 - a / α, a / α, sub_nonneg.2 ((div_le_one hα).2 h.2), div_nonneg h.1 hα.le, by ring, ?_⟩
    ext i
    fin_cases i
    · simp [hα.ne']
    · simp; ring

theorem elimPosLeExp {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q'] {q : Q → ℝ} {q' : Q' → ℝ}
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ) (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s)
    (hG : 0 < G) :
    (evalEqZero s (elimPos M q (-(γ / 2 * Real.log (Fintype.card M)))) (elimPos M q' (-(α / 2 * Real.log (Fintype.card M))))).ex
      F G ≤ Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (elimPosZXCondition q q' _ _) hG).trans ?_
  set P : Fin 4 → EuclideanPlane := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
  have top : ∀ a ∈ Set.Icc 0 γ, (!₂[a, s] : EuclideanPlane) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 2) (Set.mem_range_self 3) (segmentMembership ha s)
  have low : ∀ a ∈ Set.Icc 0 α, (!₂[a, 0] : EuclideanPlane) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1) (segmentMembership ha 0)
  have hV : Vleft P ≤ s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    rw [hP, vleftEqPow hα hγ hs.le]
    have h₁ := (powBoundInProof_105 (x := 0 - 0) hs).2
    have h₂ := (powBoundInProof_105 (x := α - γ) hs).2
    have h₃ : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by field_simp; ring
    have h₄ : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
    linarith
  rw [kroneckerMapTraceEnd.expIdentity_8]
  refine (mul_le_mul_of_nonneg_left (expBound_123 F M _ hG ((vleftBound _ P ?_).trans hV))
    (Real.exp_pos _).le).trans_eq ?_
  · rintro ((_ | p) | (_ | p))
    · convert top 0 ⟨le_rfl, hγ⟩ using 1
      exact zero_add _
    · convert top _ (hq p) using 1
      ext i
      fin_cases i <;> simp [evalEqZero, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, elimPos]
    · convert low 0 ⟨le_rfl, hα⟩ using 1
      ext i
      fin_cases i <;> simp [evalEqZero, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, elimPos]
    · exact low _ (hq' p)
  · rw [← Real.exp_add]
    congr 1
    ring

open Classical in
def elimInProof_75 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (c : ℝ) : mvPolynomialMatrix Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  finsuppStrictBound := c

private theorem vleftLeMul_2 {V : Type} [Fintype V] (y : V → EuclideanPlane) (c : EuclideanPlane) {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, ‖y v‖ ≤ R) :
    Vleft (fun v => y v + c) ≤ Real.pi * R := by
  have := vleftBound_2 y (fun _ => 0) hR fun v => by simpa using h v
  rwa [vleftEqZero, zero_add, ← vleftIdentity_3 y c] at this

theorem elimLeR {M Q : Type} [Fintype M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (c : ℝ) (l) : ‖(elimInProof_75 M q c).d l‖ ≤ R := by
  rcases l with _ | p
  exacts [norm_zero.trans_le hR, hq p]

theorem elimLeExp {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) : (evalEqZero s (elimInProof_75 M q c) (elimInProof_75 M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  have h : (evalEqZero s (elimInProof_75 M q c) (elimInProof_75 M q c)).ZXCondition
      (((kroneckerMapTraceEnd.mvPolynomialIdentity M fun l => (elimInProof_75 M q c).d l + !₂[0, s]).mul
        (kroneckerMapTraceEnd.mvPolynomialIdentity M fun l => (elimInProof_75 M q c).d l + 0)).up (2 * c)) := by
    refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule id ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l)
      exacts [rfl, add_zero _]
    · rw [prod_const_one, one_mul, inlIdentity_58, Fintype.sum_unique]
      rfl
    · rw [logIdentity_142 (fun _ _ => rfl) fun _ _ => rfl]
      refine le_of_eq ?_
      rw [kroneckerMapTraceEnd.supportLeUniv, sum_eq_zero (by rintro (l | l) - <;> rfl)]
      simp [kroneckerMapTraceEnd.up, kroneckerMapTraceEnd.mvPolynomialIdentity, kroneckerMapTraceEnd.mul, elimInProof_75, two_mul]
  refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F h hG).trans ?_
  rw [kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.mulIdentity_46]
  have h₁ := fun c' => expBound_123 F M _ hG (vleftLeMul_2 _ c' hR (elimLeR (M := M) hR hq c))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (h₁ _) (h₁ _) (kroneckerMapTraceEnd.valueNonneg_16 _ _ _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem comapSubmoduleIdentity_34 (e : B ≃ A) (t u : mvPolynomialMatrix A) :
    (evalEqZero s (t.comapSubmodule e) (u.comapSubmodule e)).ex F G = (evalEqZero s t u).ex F G := by
  rw [← adjoinIdentityIdentity, ← adjoinIdentityIdentity, comapSubmoduleIdentity_15 F e s G (fun _ : Unit => t) fun _ : Unit => u]

private theorem productSubmodulesGtSucc {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, mvPolynomialMatrix (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}
    (h : ∀ i, ImpCongrRightData (e i) (ψ i)) :
    (mvPolynomialMatrix.productSubmodules e).ZXCondition (((e 0).mul (mvPolynomialMatrix.productSubmodules fun i : Fin q => e i.succ)).comapSubmodule (Fin.consEquiv M).symm) := by
  refine zXCondition_3 (ImpCongrRightData.productSubmodules h) (((h 0).mul (ImpCongrRightData.productSubmodules fun i : Fin q => h i.succ)).comapSubmodule _) ?_ ?_
    (Fin.sum_univ_succ fun i => (e i).finsuppStrictBound).le
  · rintro ⟨i, l⟩
    induction i using Fin.cases with
    | zero => exact .inr ⟨.inl l, rfl⟩
    | succ i => exact .inr ⟨.inr ⟨i, l⟩, rfl⟩
  · rintro ⟨i, l⟩ ω ω' H
    induction i using Fin.cases with
    | zero => exact H (.inl l) rfl
    | succ i => exact H (.inr ⟨i, l⟩) rfl

theorem productSubmodulesLeProd (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, mvPolynomialMatrix (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, ImpCongrRightData (t i) (ψ i)) (hu : ∀ i, ImpCongrRightData (u i) (ψ' i)) :
    (evalEqZero s (mvPolynomialMatrix.productSubmodules t) (mvPolynomialMatrix.productSubmodules u)).ex F G ≤ ∏ i, (evalEqZero s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    have h : ∀ {e : ∀ i, mvPolynomialMatrix (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}, (∀ i, ImpCongrRightData (e i) (ψ i)) →
        (mvPolynomialMatrix.productSubmodules e).ZXCondition (mvPolynomialMatrix.subInProof_9 _) := fun h =>
      zXCondition_3 (ImpCongrRightData.productSubmodules h) (ImpCongrRightData.subInProof_9 _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [mvPolynomialMatrix.productSubmodules, mvPolynomialMatrix.subInProof_9])
    refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 (h ht) (h hu)) hG).trans_eq ?_
    have : Nonempty (∀ i, M i) := ⟨fun i => i.elim0⟩
    rw [oneIdentity_13 F hs, Fin.prod_univ_zero]
  | succ q ih =>
    refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 (productSubmodulesGtSucc ht) (productSubmodulesGtSucc hu)) hG).trans ?_
    rw [comapSubmoduleIdentity_34, mulIdentity_69, Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left (ih (fun i => ht i.succ) fun i => hu i.succ) (kroneckerMapTraceEnd.valueNonneg_16 _ _ _)

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
