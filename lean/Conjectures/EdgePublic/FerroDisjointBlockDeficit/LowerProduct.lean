import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LowerTrace

noncomputable section
namespace FTOD.EndWindow.Last
open Finset Equiv Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {B G : Finset (X l)} {q N : ℕ} {C : ℝ}
variable (P : Expansion B G q C N)

def rawMass {U E : Type} [Fintype U] (d : E → U → U) (R : Finset E) (t : ℝ)
    (x y : U) : ℝ := exp (t • gen d R) x y

def density (β t a : ℝ) (k : ℕ) (x : State l G) :=
  rawMass (advance P) univ t (fresh G) x * entryWeight l β t a k x.1

theorem density_nonneg {t β : ℝ} (ht : 0 < t) (hb : t ≤ β/2)
    (a : ℝ) (k : ℕ) (x : State l G) : 0 ≤ density P β t a k x :=
  mul_nonneg (evolve_nonneg _ _ ht.le _ _) (entry_nonneg hb _ _ _)

theorem density_le {t β a : ℝ} (ht : 0 < t) (hb : t ≤ β/2) (ha : 0 ≤ a)
    (k : ℕ) (x : State l G) : density P β t a k x ≤ density P β t 0 k x :=
  mul_le_mul_of_nonneg_left (entry_mono hb ha k x.1) (evolve_nonneg _ _ ht.le _ _)

theorem density_moment (β t a : ℝ) (k : ℕ) (I : Finset ↥G) :
    (∑ x, density P β t a k x * factor P t I x) =
      moment P t univ I (entryWeight l β t a k) := by
  unfold moment evolve Matrix.mulVec dotProduct
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem density_total (β t a : ℝ) (k : ℕ) :
    ∑ x, density P β t a k x = base l β a k := by
  rw [← moment_base P β t a k, ← density_moment]
  simp only [factor, prod_empty, mul_one]

theorem density_single {t : ℝ} (ht : 0 < t) (β a : ℝ) (k : ℕ) (j : ↥G) :
    ∑ x, density P β t a k x * pay P t j x = singleTerm P β t a k j := by
  rw [← moment_single P ht β a k j, ← density_moment]
  simp only [factor, prod_singleton]

theorem prod_packet (B G : Finset (X l)) (q : ℕ) (s : ℝ) (I : Finset ↥G) :
    packet B G q s I = ((-s)^I.card) • (I.toList.map (fun j => D B q j.val)).prod := by
  have h (J : List ↥G) : (J.map (fun j => (-s) • D B q j.val)).prod =
      ((-s)^J.length) • (J.map (fun j => D B q j.val)).prod := by
    induction J with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simpa only [packet,Finset.length_toList] using h I.toList

theorem packet_trace {t : ℝ} (ht : 0 < t) (β s : ℝ) (k : ℕ) (I : Finset ↥G) :
    (-s)^I.card * moment P t univ I (entryWeight l β t 0 k) =
      trace (exp ((β/2-t) • Patch.ham 1 univ) * exp (t • Patch.ham 1 (free B G I)) *
        packet B G q s I) := by
  have h := moment_trace P ht univ I.toList.reverse (by simp [Finset.nodup_toList])
    (fun _ _ => subset_univ _) (exp ((β/2-t) • Patch.ham 1 univ)) 1
  rw [List.toFinset_reverse, Finset.toList_toFinset, List.reverse_reverse, mul_one] at h
  rw [entry_plain, h, prod_packet, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rfl

theorem density_product {t : ℝ} (ht : 0 < t) (β s : ℝ) (k : ℕ) :
    (∑ x, density P β t 0 k x * ∏ j, (1-s*pay P t j x)) = window B G β t q s := by
  have h (x : State l G) :
      (∏ j, (1-s*pay P t j x)) = ∑ I : Finset ↥G, (-s)^I.card * factor P t I x := by
    simp only [sub_eq_add_neg, ← neg_mul]
    rw [Finset.prod_one_add, powerset_univ]
    exact sum_congr rfl fun _ _ => by rw [Finset.prod_mul_distrib, Finset.prod_const]; rfl
  simp only [h, Finset.mul_sum]
  rw [sum_comm, window]
  refine sum_congr rfl fun I _ => ?_
  rw [← packet_trace P ht β s k I, ← density_moment, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end FTOD.EndWindow.Last
