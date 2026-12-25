module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.AlgebraMapIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
open Flat (Vleft)
variable {E : Finset ℝ}

structure CoeffCondition (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where
  mono : StrictMono e
  zero : e 0 = 0
  image : (univ.image fun α : Fin n => e α.succ) = E

theorem strictMonoEqUniv (hE : ∀ a ∈ E, 0 < a) : ∃ n e, CoeffCondition E n e := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2 ⟨fun _ => hE _ (by simp), ?_⟩, rfl, ?_⟩
  · exact (E.orderEmbOfFin rfl).strictMono
  · simp

namespace CoeffCondition
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : CoeffCondition E n e)
include h

theorem submatrixIdentity_5 {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by simpa [← h.image] using ha

theorem valueNonneg_3 (k : Fin (n + 1)) : 0 ≤ e k := h.zero ▸ h.mono.monotone (Fin.zero_le k)

theorem aIdentity (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.submatrixIdentity_5 ha
  exact h.zero ▸ h.mono (Fin.succ_pos α)

theorem aLeLast (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.submatrixIdentity_5 ha
  exact h.mono.monotone (Fin.le_last _)

theorem inlSuccMem (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  cases k using Fin.cases with
  | zero => exact .inl h.zero
  | succ α => exact .inr (h.image ▸ mem_image_of_mem _ (mem_univ α))

theorem rangeIdentity_28 : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  have h1 := Fin.sum_univ_succ e
  have h2 := Fin.sum_univ_castSucc e
  rw [sum_sub_distrib]
  linarith [h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc fun k => e k * l k.succ, h.zero, Fin.succ_last, hl]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Fin.succ_castSucc]

end CoeffCondition

open Classical in
def rootIff_4 (E : Finset ℝ) (y : ℝ) : Finset (MoveCarrier E) := {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem inlMemRootIff {y : ℝ} (b : Bool) : .inl b ∈ rootIff_4 E y := by simp [rootIff_4]

theorem inrIff_6 {y : ℝ} {a : E} : .inr a ∈ rootIff_4 E y ↔ (a : ℝ) ≤ y := by
  simp only [rootIff_4, mem_filter, mem_univ, true_and, Sum.inr.injEq, forall_eq']

theorem topIdentityEqRootIff (hE : ∀ a ∈ E, 0 < a) : topIdentity E = rootIff_4 E 0 := by
  ext (b | a)
  · cases b <;> simp [topIdentity, inlMemRootIff]
  · simp [topIdentity, inrIff_6, hE a a.2]

theorem univEqRootIff {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = rootIff_4 E y := by
  ext (b | a)
  · simp [inlMemRootIff]
  · simp [inrIff_6, hy a a.2]

theorem valueNonneg_31 (j : ℕ) : 0 ≤ derivMemW j := Real.sqrt_nonneg _

private theorem segmentMembership {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : EuclideanPlane) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have h0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, sub_nonneg.2 ((div_le_one h0).2 hy), by positivity, by ring, ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
  · simp

private theorem distIdentity_35 (a b c d : ℝ) : dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq]

private theorem finCasesEq_13 : (0 : EuclideanPlane) = !₂[0, 0] := by
  ext i
  fin_cases i <;> rfl

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem vleftEqPow_3 (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    Vleft (fun v : rootIff_4 E y => inlInr_8 E j L v) = (L + y * derivMemW j + √(L ^ 2 + (y * derivMemW j) ^ 2)) / 2 := by
  have hy0 : 0 ≤ y * derivMemW j := mul_nonneg (hy.elim ge_of_eq fun h => (hE y h).le) (valueNonneg_31 j)
  have h1 : Vleft (fun v : rootIff_4 E y => inlInr_8 E j L v) = Vleft ![0, !₂[0, L], !₂[y * derivMemW j, 0]] := by
    refine le_antisymm (vleftBound _ _ ?_) (vleftBound _ _ fun v => subset_convexHull _ _ ?_)
    · rintro ⟨(_ | _) | a, hvImpl⟩
      · exact subset_convexHull _ _ ⟨0, rfl⟩
      · exact subset_convexHull _ _ ⟨1, rfl⟩
      · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 2)
          (segmentMembership (hE a a.2) (inrIff_6.1 hvImpl) _)
    · fin_cases v
      · exact ⟨⟨_, inlMemRootIff false⟩, rfl⟩
      · exact ⟨⟨_, inlMemRootIff true⟩, rfl⟩
      · rcases hy with rfl | hy
        · exact ⟨⟨_, inlMemRootIff false⟩, by simpa [inlInr_8] using finCasesEq_13⟩
        · exact ⟨⟨.inr ⟨y, hy⟩, inrIff_6.2 le_rfl⟩, rfl⟩
  rw [h1, vleftEqDist_2, finCasesEq_13, distIdentity_35, distIdentity_35, distIdentity_35]
  simp only [sub_self, zero_sub, sub_zero, even_two, Even.neg_pow, zero_pow two_ne_zero, zero_add, add_zero]
  rw [Real.sqrt_sq hL, Real.sqrt_sq hy0, add_comm (_ ^ 2)]
  ring

theorem vleftLeMul (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    Vleft (fun v : algebraMapIdentity E => inlInr_8 E j L v) ≤ y * derivMemW j := by
  refine (vleftBound _ ![0, !₂[y * derivMemW j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, hvImpl⟩
    · exact subset_convexHull _ _ ⟨0, rfl⟩
    · simp [algebraMapIdentity] at hvImpl
    · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1)
        (segmentMembership (hE a a.2) (hy a a.2) _)
  · rw [vleftEqDist, finCasesEq_13, distIdentity_35]
    simpa using Real.sqrt_sq (mul_nonneg hy0 (valueNonneg_31 j))

omit hE

def InlVleftCondition (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (MoveCarrier E), .inl false ∈ S → φ.g S = Vleft fun v : S => inlInr_8 E j L v

namespace InlVleftCondition
variable {j} {φ : GNonnegMonoGNonnegData (MoveCarrier E)} (h : InlVleftCondition φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ} (he : CoeffCondition E n e) (hL : 0 < L)
include h he hL

theorem addLeRootIff (k : Fin (n + 1)) : L + e k * derivMemW j / 2 ≤ φ.g (rootIff_4 E (e k)) ∧
    φ.g (rootIff_4 E (e k)) ≤ L + e k * derivMemW j / 2 + (e (Fin.last n) * derivMemW j) ^ 2 / (4 * L) := by
  rw [h _ (inlMemRootIff _), vleftEqPow_3 he.aIdentity j hL.le (he.inlSuccMem k)]
  have h1 : L ≤ √(L ^ 2 + (e k * derivMemW j) ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (e k * derivMemW j)])
  have h2 := (powBoundInProof_105 (x := e k * derivMemW j) hL).2
  have h3 : (e k * derivMemW j) ^ 2 / (2 * L) ≤ (e (Fin.last n) * derivMemW j) ^ 2 / (2 * L) := by
    have := he.valueNonneg_3 k
    have := valueNonneg_31 j
    have := he.mono.monotone (Fin.le_last k)
    gcongr
  have h4 : (e (Fin.last n) * derivMemW j) ^ 2 / (2 * L) = 2 * ((e (Fin.last n) * derivMemW j) ^ 2 / (4 * L)) := by
    field_simp
    ring
  constructor <;> linarith

theorem topIdentityEqRootIff : φ.g (topIdentity E) = L := by
  rw [ArbitraryCatTheory.topIdentityEqRootIff he.aIdentity, h _ (inlMemRootIff _), vleftEqPow_3 he.aIdentity j hL.le (.inl rfl)]
  simp [Real.sqrt_sq hL.le]

theorem univLeLast : φ.g univ ≤ L + e (Fin.last n) * derivMemW j := by
  rw [univEqRootIff he.aLeLast, h _ (inlMemRootIff _), vleftEqPow_3 he.aIdentity j hL.le (he.inlSuccMem _)]
  have h0 := mul_nonneg (he.valueNonneg_3 (Fin.last n)) (valueNonneg_31 j)
  have : √(L ^ 2 + (e (Fin.last n) * derivMemW j) ^ 2) ≤ L + e (Fin.last n) * derivMemW j :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith

omit hL in
theorem lastBound : φ.g (algebraMapIdentity E) ≤ e (Fin.last n) * derivMemW j :=
  (h _ inlMembership_2).trans_le (vleftLeMul he.aIdentity j (he.valueNonneg_3 _) he.aLeLast)

end InlVleftCondition
end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
