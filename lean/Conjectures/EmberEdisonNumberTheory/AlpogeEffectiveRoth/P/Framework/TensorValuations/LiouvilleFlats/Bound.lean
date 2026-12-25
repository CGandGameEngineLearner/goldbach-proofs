module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.CondSuccCondition

@[expose] public section

open Set Filter Topology

namespace ArithmeticProofFramework

namespace AbsOfNonposIccTheory

theorem iccIdentity_11 {P : ℕ → Type} (G : ∀ n, IccMaxData (P n)) (o : ∀ n, P n) (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : IccMaxData Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.aMemIntermediateField p q r) = (G n).aMemIntermediateField (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  classical
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  have bdd : ∀ p q : Q, ∃ b, ∀ n, (G n).d (p.1 n) (q.1 n) ≤ b := fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ =>
    ⟨b + b', fun n => ((G n).addBound_12 _ (o n) _).trans (add_le_add ((G n).orCommEq _ _ ▸ hb n) (hb' n))⟩
  obtain ⟨F, hF, -⟩ := TensorValuation.existsTendstoFilter 𝒰 (fun n => (G n).comapSubmodule fun q : Q => q.1 n) fun p q =>
    (bdd p q).imp fun b hb => .of_forall fun n => by rw [TensorValuation.comapSubmoduleIdentity_4]; exact hb n
  have lim : ∀ p q : Q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa only [TensorValuation.comapSubmoduleIdentity_4] using TensorValuation.tendstoGt_3 hF p q
  have hIccIdentity_6 : ∀ p q : Q, ∀ r ∈ Icc (0 : ℝ) 1, ∃ b, ∀ n, (G n).d (o n) ((G n).aMemIntermediateField (p.1 n) (q.1 n) r) ≤ b :=
    fun p q r hr => by
      obtain ⟨b, hb⟩ := p.2
      obtain ⟨b', hb'⟩ := bdd p q
      refine ⟨b + b', fun n => ((G n).addBound_12 _ (p.1 n) _).trans (add_le_add (hb n) ?_)⟩
      rw [((G n).hIccEqMul _ _ r hr).1]
      exact (mul_le_of_le_one_left ((G n).valueNonneg_14 _ _) hr.2).trans (hb' n)
  let aMemIntermediateField : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).aMemIntermediateField (p.1 n) (q.1 n) r, hIccIdentity_6 p q r hr⟩ else p
  have hExpIdentity_4 : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (aMemIntermediateField p q r).1 n = (G n).aMemIntermediateField (p.1 n) (q.1 n) r := fun n p q r hr => by
    simp only [aMemIntermediateField, dite_eq_left hr]
  refine ⟨Q, ⟨F, aMemIntermediateField, fun p q r hr => ⟨?_, ?_⟩⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩, hExpIdentity_4, lim⟩
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul r).congr fun n => ?_)
    rw [hExpIdentity_4 n p q r hr, ((G n).hIccEqMul _ _ r hr).1]
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul (1 - r)).congr fun n => ?_)
    rw [hExpIdentity_4 n p q r hr, ((G n).hIccEqMul _ _ r hr).2]

variable {Λ P : Type} {pos : Λ → EuclideanPlane} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def mvPolynomialEqEval (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem iccMembership_8 (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : mvPolynomialEqEval R t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [(abs_le.1 ht).1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [(abs_le.1 ht).2])⟩

theorem mulEqSub_4 (hR : 0 < R) (s t : ℝ) : (mvPolynomialEqEval R s - mvPolynomialEqEval R t) * (2 * R) = s - t := by
  unfold mvPolynomialEqEval; field_simp; ring

theorem oneIdentity_170 (hR : 0 < R) : mvPolynomialEqEval R R = 1 := by
  unfold mvPolynomialEqEval; field_simp; ring

theorem valueEqZero_262 : mvPolynomialEqEval R (-R) = 0 := by simp [mvPolynomialEqEval]

theorem integrableOnEqIoi (hR : 0 < R) (a b : EuclideanPlane) :
    dist a b ^ 2 = (2 * R) ^ 2 * ((mvPolynomialEqEval R (a 0) - mvPolynomialEqEval R (b 0)) ^ 2 + (mvPolynomialEqEval R (a 1) - mvPolynomialEqEval R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, ← mulEqSub_4 hR (a 0),
    ← mulEqSub_4 hR (a 1)]
  ring

noncomputable def existsMatrixTrace (G : IccMaxData P) (k : Bool → Bool → P) (R : ℝ) (a : EuclideanPlane) : P :=
  sideData G (k false false) (k true false) (k true true) (k false true) (mvPolynomialEqEval R (a 0)) (mvPolynomialEqEval R (a 1))

def ElimExpCondition (pos : Λ → EuclideanPlane) (c : Bool → Bool → Λ) (G : IccMaxData P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem aIdentity_23 {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h' := (hc i j).symm.trans ((congrArg pos h).trans (hc i' j'))
  have h0 : (if i then R else -R) = if i' then R else -R := congrArg (· 0) h'
  have h1 : (if j then R else -R) = if j' then R else -R := congrArg (· 1) h'
  constructor
  · cases i <;> cases i' <;> simp at h0 ⊢ <;> linarith
  · cases j <;> cases j' <;> simp at h1 ⊢ <;> linarith

theorem ElimExpCondition.distBound_6 {G : IccMaxData P} {ι : Λ → P} (h : ElimExpCondition pos c G ι) (i j : Bool) {p : Λ} (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) := by
  refine h _ _ fun i' j' he => hp ?_
  obtain ⟨rfl, rfl⟩ := aIdentity_23 hR hc (congrArg Prod.fst he)
  exact congrArg Prod.snd he

theorem distEqPow_8 (i j : Bool) (a : EuclideanPlane) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 * (((if i then 1 else 0) - mvPolynomialEqEval R (a 0)) ^ 2 + ((if j then 1 else 0) - mvPolynomialEqEval R (a 1)) ^ 2) := by
  rw [integrableOnEqIoi hR, hc]
  cases i <;> cases j <;> simp [oneIdentity_170 hR, valueEqZero_262]

theorem ElimExpCondition.resultantIffRoots {G : IccMaxData P} {ι : Λ → P} (h : ElimExpCondition pos c G ι) {i j i' j' : Bool} (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.distBound_6 hR hc i j fun he => hij ?_).trans (le_of_sq_le_sq ?_ (by positivity))
  · obtain ⟨rfl, rfl⟩ := aIdentity_23 hR hc he
    cases i <;> cases j <;> rfl
  · rw [distEqPow_8 hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [oneIdentity_170 hR, valueEqZero_262] at hij ⊢

theorem ElimExpCondition.addBound_143 {G : IccMaxData P} {ι : Λ → P} (h : ElimExpCondition pos c G ι) {a a' : EuclideanPlane} (ha : ∀ i, |a i| ≤ R)
    (ha' : ∀ i, |a' i| ≤ R) :
    G.d (existsMatrixTrace G (fun i j => ι (c i j)) R a) (existsMatrixTrace G (fun i j => ι (c i j)) R a') ≤ |a 0 - a' 0| + |a 1 - a' 1| := by
  refine (addBound_194 (L := 2 * R) (h.resultantIffRoots hR hc (by simp)) (h.resultantIffRoots hR hc (by simp)) (h.resultantIffRoots hR hc (by simp))
    (h.resultantIffRoots hR hc (by simp)) (iccMembership_8 hR (ha 0)) (iccMembership_8 hR (ha 1)) (iccMembership_8 hR (ha' 0))
    (iccMembership_8 hR (ha' 1))).trans_eq ?_
  rw [← mulEqSub_4 hR (a 0), ← mulEqSub_4 hR (a 1), abs_mul _ (2 * R), abs_mul _ (2 * R),
    abs_of_pos (show 0 < 2 * R by positivity)]

theorem ElimExpCondition.distIdentity_55 {G : IccMaxData P} {ι : Λ → P} (h : ElimExpCondition pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)))
    {a : EuclideanPlane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (existsMatrixTrace G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq : SideData G.toTensorValuation (2 * R) (ι (c false false)) (ι (c true false)) (ι (c true true)) (ι (c false true)) :=
    valueNonnegDistBound _ (h.resultantIffRoots hR hc (by simp)) (h.resultantIffRoots hR hc (by simp)) (h.resultantIffRoots hR hc (by simp))
      (h.resultantIffRoots hR hc (by simp)) (by rw [G.orCommEq (ι (c false false))]; linarith)
  have isOpenMemTarget : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 *
      (((if i then 1 else 0) - mvPolynomialEqEval R (pos p 0)) ^ 2 + ((if j then 1 else 0) - mvPolynomialEqEval R (pos p 1)) ^ 2) := fun i j => by
    by_cases he : p = c (!i) (!j)
    · have diag : G.d (ι (c i j)) (ι (c (!i) (!j))) ^ 2 = 2 * (2 * R) ^ 2 := by
        cases i <;> cases j
        exacts [sq.ac, G.orCommEq _ _ ▸ sq.valuationLePow, sq.valuationLePow, G.orCommEq _ _ ▸ sq.ac]
      rw [he, diag, hc]
      cases i <;> cases j <;> simp [oneIdentity_170 hR, valueEqZero_262] <;> linarith
    · rw [← distEqPow_8 hR hc]
      exact pow_le_pow_left₀ (G.valueNonneg_14 _ _) (h.distBound_6 hR hc i j he) 2
  refine (sq_eq_sq₀ (G.valueNonneg_14 _ _) dist_nonneg).1 ?_
  rw [integrableOnEqIoi hR]
  exact sq.powIdentity_135 ⟨by simpa using isOpenMemTarget false false, by simpa using isOpenMemTarget true false, by simpa using isOpenMemTarget true true,
    by simpa using isOpenMemTarget false true⟩ (iccMembership_8 hR (hp 0)) (iccMembership_8 hR (hp 1)) (iccMembership_8 hR (ha 0)) (iccMembership_8 hR (ha 1))

theorem ElimExpCondition.bound {G : IccMaxData P} {ι : Λ → P} (h : ElimExpCondition pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases he : p = c true true
  · have := G.addBound_12 (ι (c false false)) (ι (c true false)) (ι (c true true))
    have h₁ := h.resultantIffRoots hR hc (i := false) (j := false) (i' := true) (j' := false) (by simp)
    have h₂ := h.resultantIffRoots hR hc (i := true) (j := false) (i' := true) (j' := true) (by simp)
    rw [he]
    linarith [dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.distBound_6 hR hc false false he]

theorem tendstoGtHyperfilter_2 {P : ℕ → Type} (G : ∀ n, IccMaxData (P n)) (ι : ∀ n, Λ → P n) (h : ∀ n, ElimExpCondition pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) + (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : EuclideanPlane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (existsMatrixTrace (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hsurj, hExpIdentity_4, hlim⟩ := iccIdentity_11 G (fun n => ι n (c false false)) (hyperfilter ℕ)
  choose ι' hι using fun p => hsurj (fun n => ι n p) ⟨_, fun n => (h n).bound hR hc p⟩
  have short : ElimExpCondition pos c H ι' := fun p q hpq =>
    le_of_tendsto' (hlim _ _) fun n => by rw [hι, hι]; exact h n p q hpq
  have full : 4 * √2 * R - 0 ≤
      H.d (ι' (c true true)) (ι' (c false false)) + H.d (ι' (c true false)) (ι' (c false true)) :=
    le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
      ((hlim _ _).add (hlim _ _)) fun n => by simpa only [hι] using hd n
  rw [← short.distIdentity_55 hR hc (by linarith) ha hp]
  refine (hlim _ _).congr fun n => ?_
  simp only [existsMatrixTrace, sideData, hExpIdentity_4 n _ _ _ (iccMembership_8 hR (ha 0)), hExpIdentity_4 n _ _ _ (iccMembership_8 hR (ha 1)), hι]

end

end AbsOfNonposIccTheory

end ArithmeticProofFramework
