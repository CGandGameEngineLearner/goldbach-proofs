import Mathlib
import Conjectures.ArxivProblems.SplitFibers.Contact

/-!
# From completely split fibers to polynomial sections

Our independent formulation and direct proof use polynomial algebra.
Related point-counting context appears in Borges and Coutinho,
arXiv:1905.09909v1, Corollary 2.1 and Theorem 2.2. The refined
Stöhr–Voloch estimate there can lead to the same constants via the
ramification of the base projection. We do not invoke that result here.

The application to polynomial graphs arose in studying completion of flocks,
following P. Sziklai, Flocks of cones of higher degree, J. Algebraic
Combin. 25 (2007), Theorem 2. The splitting criterion itself does not
require any incidence structure.
-/

/-! Interpolation of high contact over complete vertical fibers. -/

noncomputable section
namespace SplitFibers

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

variable {a b : K} {F G : K[X][Y]} {n r w : ℕ}

/-- On a full row of simple roots a polynomial of smaller vertical degree
can have order k only by containing k copies of the row. -/
theorem row_power {B : Finset K} (e : ∀ b ∈ B, (derivative F).evalEval a b ≠ 0)
    (gv : G.natDegree < B.card) (hn : n ≤ ringChar K)
    (h : ∀ b ∈ B, High F a b n G) : C ((X-C a)^n) ∣ G := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨H, he⟩ := ih (by omega) (fun b hb => (h b hb).drop)
    have dl : H.natDegree < B.card := by
      rw [he, natDegree_C_mul (pow_ne_zero _ (X_sub_C_ne_zero a))] at gv
      exact gv
    have hv : H.map (evalRingHom a) = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ B _ (natDegree_map_le.trans_lt dl)
      intro b hb
      rw [map_evalRingHom_eval]
      exact High.parameter (e b hb) (he ▸ h b hb) (by omega)
    have hc : C (X-C a) ∣ H := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      rw [dvd_iff_isRoot]
      change (evalRingHom a) (H.coeff i) = 0
      rw [← coeff_map, hv, coeff_zero]
    rw [he,pow_succ,map_mul]
    exact mul_dvd_mul_left _ hc

theorem section_zero {g : K[X]} (e : (derivative F).evalEval a b ≠ 0)
    (hn : n < ringChar K) (dg : g.natDegree ≤ n) (h : High F a b (n+1) (C g)) :
    g = 0 := by
  classical
  have hc : C ((X-C a)^(n+1)) ∣ C g :=
    row_power (B := {b}) (by simpa) (by simp) hn (by simpa)
  have hv := (C_dvd_iff_dvd_coeff ..).mp hc 0
  rw [coeff_C_zero] at hv
  by_contra ng
  have t := natDegree_le_of_dvd hv ng
  simp only [natDegree_pow,natDegree_X_sub_C,Nat.mul_one] at t
  omega

/-- Simple roots above a single point, with no enumeration choices. -/
def Complete (F : K[X][Y]) (a : K) : Prop :=
  ∃ B : Finset K, B.card = F.natDegree ∧
    ∀ b ∈ B, F.evalEval a b = 0 ∧ (derivative F).evalEval a b ≠ 0

theorem force {S : Finset K} (fm : F.Monic) (fp : 0 < F.natDegree)
    (f : Fits r (r*F.natDegree) F) (g : Fits r w G)
    (c : ∀ a ∈ S, Complete F a) (hn : n ≤ ringChar K)
    (hw : w < S.card * n)
    (h : ∀ a ∈ S, ∀ b, F.evalEval a b = 0 →
      (derivative F).evalEval a b ≠ 0 → High F a b n G) : F ∣ G := by
  let R := G %ₘ F
  have rd : R.natDegree < F.natDegree :=
    natDegree_modByMonic_lt _ fm (by rintro rfl; simp at fp)
  have rwgt : Fits r w R := (f.divide fm g).1
  have row : ∀ a ∈ S, C ((X-C a)^n) ∣ R := by
    intro a ha
    obtain ⟨B,cardB,roots⟩ := c a ha
    apply row_power (F := F) (B := B) (fun b hb => (roots b hb).2)
      (by rwa [cardB]) hn
    intro b hb
    obtain ⟨z,e⟩ := roots b hb
    unfold R
    rw [modByMonic_eq_sub_mul_div]
    exact (h a ha b z e).sub ((High.curve z).right _)
  rw [← modByMonic_eq_zero_iff_dvd fm]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  change R.coeff i = (0 : K[X][Y]).coeff i
  rw [coeff_zero]
  by_contra ne
  have dd : (∏ a ∈ S, (X-C a)^n) ∣ R.coeff i := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact (pairwise_coprime_X_sub_C (Function.injective_id (α := K)) hab).pow
    exact fun a ha => (C_dvd_iff_dvd_coeff ..).mp (row a ha) i
  have d := natDegree_le_of_dvd dd ne
  rw [natDegree_prod S (fun a => (X-C a)^n) (fun a _ => pow_ne_zero n (X_sub_C_ne_zero a))] at d
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,sum_const,smul_eq_mul] at d
  have := rwgt i ne
  omega

end SplitFibers

end

/-! A weighted moving-fiber splitting theorem and its constructive direction. -/

noncomputable section
namespace SplitFibers

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

variable {a b : K} {F : K[X][Y]} {r : ℕ}

lemma through (z : F.evalEval a b = 0) (e : (derivative F).evalEval a b ≠ 0)
    (d : F ∣ num F X r) (h : Fits r (r*F.natDegree) F)
    (hr : r < ringChar K) (hp : r*F.natDegree < ringChar K) :
    ∃ g : K[X], g.natDegree ≤ r ∧ g.eval a = b ∧ F.eval g = 0 := by
  obtain ⟨g, dg, hg⟩ := High.graph e hr
  refine ⟨g,dg,?_,?_⟩
  · have t := hg.start
    rw [evalEval_sub,evalEval_X,evalEval_C] at t
    exact (sub_eq_zero.mp t).symm
  apply section_zero e hp (h.section_degree dg)
  have hdiv : X - C g ∣ F - C (F.eval g) := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,sub_self]
  obtain ⟨P,hP⟩ := hdiv
  rw [show C (F.eval g) = F - (X-C g) * P by rw [← hP,sub_sub_cancel]]
  exact (High.curve z).sub ((propagate e z hg dg d).right _)

lemma product_degree {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}
    (S : Finset ι) (f : ι → R) :
    IsMonicOfDegree (∏ i ∈ S, (X-C (f i))) S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,Nat.add_comm]
    exact (isMonicOfDegree_X_sub_one _).mul ih

lemma full_product {R : Type*} [CommRing R] [IsDomain R]
    {P : R[X]} {S : Finset R}
    (hm : P.Monic) (hc : S.card = P.natDegree)
    (h : ∀ x ∈ S, P.eval x = 0) :
    P = ∏ x ∈ S, (X-C x) := by
  by_cases e : S.card = 0
  · rw [card_eq_zero.mp e,prod_empty]
    exact eq_one_of_monic_natDegree_zero hm (hc.symm.trans e)
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
  · intro x hx
    rw [eval_sub,h x hx,eval_prod,prod_eq_zero hx (by simp),sub_zero]
  exact IsMonicOfDegree.natDegree_sub_lt e ⟨hc.symm,hm⟩ (product_degree S id)

variable [Fintype K]

/-- A monic cover of bounded weight with enough split fibers
is a product of distinct polynomial sections. -/
theorem split {S : Finset K} (fm : F.Monic) (fp : 0 < F.natDegree)
    (h : Fits r (r * F.natDegree) F) (hr : 0 < r)
    (hp : r*F.natDegree < ringChar K) (c : ∀ a ∈ S, Complete F a)
    (hw : r*Fintype.card K + (2*r-1)*(r*(F.natDegree-1)) < S.card*(r+1)) :
    ∃ A : Finset K[X], A.card = F.natDegree ∧ (∀ g ∈ A, g.natDegree ≤ r) ∧
      F = ∏ g ∈ A, (X-C g) := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hk := (Nat.le_mul_of_pos_right (j+1) fp).trans_lt hp
  have wt : Fits (j+1) ((j+1)+(j+1)*(F.natDegree-1)) F := by
    rwa [Nat.add_comm (j+1) ((j+1)*(F.natDegree-1)),← Nat.mul_succ, show (F.natDegree-1).succ = F.natDegree by omega]
  have dc : F ∣ contact F j := by
    refine force fm fp h (contact_fits wt le_rfl) c (n := j+1+1) hk ?_
      (fun _ _ _ _ he => contact_high _ he _)
    rwa [show 2*(j+1)-1 = 2*j+1 by omega] at hw
  have pos : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hw))
  obtain ⟨a,ha⟩ := pos
  obtain ⟨B,hB,hz⟩ := c a ha
  choose! g gd ga gv using fun b hb => through (hz b hb).1 (hz b hb).2 (next_dvd _ fm dc) h hk hp
  have inj : Set.InjOn g B := by
    intro b hb d hd he
    exact (ga b hb).symm.trans ((congrArg (Polynomial.eval a) he).trans (ga d hd))
  have hc := (Finset.card_image_of_injOn inj).trans hB
  refine ⟨B.image g, hc, ?_, full_product fm hc ?_⟩
  · simpa only [Finset.forall_mem_image] using gd
  simpa only [Finset.forall_mem_image] using gv

end SplitFibers

end

/-! Distinct roots exhaust the degree and are simple. -/

noncomputable section
namespace SplitFibers

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

variable {F : K[X][Y]} {a : K} {S : Finset K}

lemma all_simple (fm : F.Monic) (hc : S.card = F.natDegree)
    (h : ∀ b ∈ S, F.evalEval a b = 0) : Complete F a := by
  classical
  have prod : F.map (evalRingHom a) = ∏ b ∈ S, (X-C b) := by
    refine full_product (fm.map _) (hc.trans (fm.natDegree_map _).symm) ?_
    intro b hb
    rw [map_evalRingHom_eval]
    exact h b hb
  refine ⟨S, hc, fun b hb => ⟨h b hb, ?_⟩⟩
  rw [← map_evalRingHom_eval, ← derivative_map, prod,
    ← Finset.prod_erase_mul _ (fun x => X-C x) hb, derivative_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add,
    derivative_sub, derivative_X, derivative_C, sub_zero, eval_mul, eval_one, mul_one,
    eval_prod]
  apply prod_ne_zero_iff.mpr
  intro x hx
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (mem_erase.mp hx).1.symm

end SplitFibers

end

theorem Conjectures.ArxivProblems.SplitFibers :
  (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (r m : ℕ)
    (F : Polynomial (Polynomial K)) (S : Finset K),
    0 < r → 0 < m → r * m < ringChar K →
    F.Monic → F.natDegree = m →
    (∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + r * j ≤ r * m) →
    (∀ a ∈ S, ∃ B : Finset K, B.card = m ∧ ∀ b ∈ B, F.evalEval a b = 0) →
    r * Fintype.card K + (2 * r - 1) * (r * (m - 1)) < S.card * (r + 1) →
    ∃ A : Finset (Polynomial K), A.card = m ∧
      (∀ g ∈ A, g.natDegree ≤ r) ∧ F = ∏ g ∈ A, (Polynomial.X - Polynomial.C g)) := by
  intro K _ _ r m F S hr hm hp fm md wt rows size
  subst m
  refine SplitFibers.split fm hm wt hr hp ?_ size
  intro a ha
  obtain ⟨B, card, roots⟩ := rows a ha
  exact SplitFibers.all_simple fm card roots
