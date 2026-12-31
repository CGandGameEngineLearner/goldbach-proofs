import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Intersections

/-! Polynomial row spaces. The inner variable X is the coefficient variable
of the row module, and the powers of the outer variable Y label coordinates. -/

noncomputable section

namespace PaleyRows

open Polynomial Polynomial.Bivariate

variable {K : Type*} [Field K]

def xdeg (P : K[X][Y]) : ℕ := (swap P).natDegree

def leadX (P : K[X][Y]) : K[X] := (swap P).leadingCoeff

def ratRow (P : K[X][Y]) : (RatFunc K)[X] :=
  P.map (algebraMap K[X] (RatFunc K))

def rowModule (V : Submodule K K[X][Y]) : Submodule K[X] K[X][Y] :=
  Submodule.span K[X] (V : Set K[X][Y])

def rowRank (V : Submodule K K[X][Y]) : ℕ :=
  Module.finrank (RatFunc K)
    (Submodule.span (RatFunc K) (ratRow '' (V : Set K[X][Y])))

def mulX (i : ℕ) : K[X][Y] →ₗ[K] K[X][Y] where
  toFun P := (X : K[X]) ^ i • P
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

@[simp] lemma mulX_apply (i : ℕ) (P : K[X][Y]) :
    mulX i P = (X : K[X]) ^ i • P := rfl

def shifts (V : Submodule K K[X][Y]) (m : ℕ) : Submodule K K[X][Y] :=
  ⨆ i : Fin (m+1), V.map (mulX i.val)

instance finite_shifts (V : Submodule K K[X][Y]) [Module.Finite K V] (m : ℕ) :
    Module.Finite K (shifts V m) := by
  apply Module.Finite.of_fg
  apply Submodule.fg_iSup
  intro i
  exact Module.Finite.iff_fg.mp (Module.Finite.map V (mulX i.val))

end PaleyRows

/-! Change of scalars from polynomial rows over K[X] to their generic fiber. -/

noncomputable section

namespace PaleyRows

open Polynomial Polynomial.Bivariate Module
open scoped nonZeroDivisors

variable {K : Type*} [Field K]

def ratLinear : K[X][Y] →ₗ[K[X]] (RatFunc K)[X] :=
  (mapAlgHom (Algebra.ofId K[X] (RatFunc K))).toLinearMap

@[simp] lemma ratLinear_apply (P : K[X][Y]) : ratLinear P = ratRow P := rfl

lemma ratLinear_injective : Function.Injective (ratLinear (K := K)) :=
  Polynomial.map_injective (algebraMap K[X] (RatFunc K))
    (IsFractionRing.injective K[X] (RatFunc K))

lemma ratIndependent_iff {ι : Type*} {b : ι → K[X][Y]} :
    LinearIndependent (RatFunc K) (ratRow ∘ b) ↔ LinearIndependent K[X] b := by
  constructor
  · intro h
    refine LinearIndependent.of_comp ratLinear ?_
    refine h.restrict_scalars ?_
    simpa only [Algebra.smul_def, mul_one] using
      (IsFractionRing.injective K[X] (RatFunc K))
  · intro h
    have h' := h.map' ratLinear (LinearMap.ker_eq_bot.mpr ratLinear_injective)
    exact h'.localization (RatFunc K) (nonZeroDivisors K[X])

lemma ratSpan (S : Set K[X][Y]) :
    Submodule.span (RatFunc K) (ratRow '' (Submodule.span K[X] S : Set K[X][Y])) =
      Submodule.span (RatFunc K) (ratRow '' S) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨P,hP,rfl⟩
    induction hP using Submodule.span_induction with
    | mem P hP => exact Submodule.subset_span ⟨P,hP,rfl⟩
    | zero => exact (show ratRow (0 : K[X][Y]) = 0 by simp [ratRow]) ▸ Submodule.zero_mem _
    | add P Q _ _ hP hQ =>
        rw [show ratRow (P+Q) = ratRow P + ratRow Q from map_add ratLinear P Q]
        exact Submodule.add_mem _ hP hQ
    | smul a P _ hP =>
        have he : ratRow (a • P) = algebraMap K[X] (RatFunc K) a • ratRow P := by
          simp only [smul_eq_C_mul, ratRow, Polynomial.map_mul, Polynomial.map_C]
        rw [he]
        exact Submodule.smul_mem _ _ hP
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

lemma same_rank_span {S T : Set K[X][Y]}
    (h : Submodule.span K[X] S = Submodule.span K[X] T) :
    Submodule.span (RatFunc K) (ratRow '' S) =
      Submodule.span (RatFunc K) (ratRow '' T) := by
  rw [← ratSpan S, ← ratSpan T, h]

lemma rowModule_fg (V : Submodule K K[X][Y]) [Module.Finite K V] :
    (rowModule V).FG := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K V)
  exact ⟨s, by rw [rowModule, ← hs, Submodule.span_span_of_tower]⟩

lemma rowRank_eq_card {ι : Type*} [Fintype ι] (V : Submodule K K[X][Y])
    {b : ι → K[X][Y]} (hli : LinearIndependent K[X] b)
    (hspan : Submodule.span K[X] (Set.range b) = rowModule V) :
    rowRank V = Fintype.card ι := by
  unfold rowModule at hspan
  unfold rowRank
  rw [← same_rank_span hspan, ← Set.range_comp, finrank_span_eq_card (ratIndependent_iff.mpr hli)]

theorem independent_rows (V : Submodule K K[X][Y]) [Module.Finite K V] :
    ∃ b : Fin (rowRank V) → K[X][Y],
      (∀ i, b i ∈ V) ∧ LinearIndependent K[X] b := by
  let T := ratRow '' (V : Set K[X][Y])
  have hfinite : Module.Finite (RatFunc K) (Submodule.span (RatFunc K) T) := by
    obtain ⟨s,hs⟩ := rowModule_fg V
    unfold rowModule at hs
    dsimp only [T]
    rw [← same_rank_span hs]
    exact Module.Finite.span_of_finite _ (s.finite_toSet.image ratRow)
  obtain ⟨f,hf,_,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq (RatFunc K) T
  choose b hb he using hf
  have e : ratRow ∘ b = f := funext he
  have hli' : LinearIndependent (RatFunc K) (ratRow ∘ b) := by
    rw [e]
    exact hli
  exact ⟨b,hb,ratIndependent_iff.mp hli'⟩

end PaleyRows

/-! Predictable degree of a linear combination of polynomial rows with
independent leading coefficients. -/

noncomputable section

namespace PaleyRows

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

lemma swap_poly_smul (a : K[X]) (P : K[X][Y]) :
    swap (a • P) = a.map C * swap P := by
  rw [smul_eq_C_mul, map_mul, swap_C]

lemma xdeg_smul_le (a : K[X]) (P : K[X][Y]) :
    xdeg (a • P) ≤ a.natDegree + xdeg P := by
  unfold xdeg
  rw [swap_poly_smul, ← natDegree_map_eq_of_injective C_injective a]
  exact natDegree_mul_le

lemma xcoeff_smul (a : K[X]) (P : K[X][Y]) :
    (swap (a • P)).coeff (a.natDegree + xdeg P) =
      a.leadingCoeff • leadX P := by
  unfold xdeg leadX
  rw [swap_poly_smul, ← natDegree_map_eq_of_injective C_injective a,
    coeff_mul_degree_add_degree, leadingCoeff_map_of_injective C_injective,
    smul_eq_C_mul]

lemma xdeg_align (c : K) (P : K[X][Y]) (m : ℕ) (hle : c ≠ 0 → xdeg P ≤ m) :
    xdeg ((C c * X^(m-xdeg P)) • P) ≤ m ∧
    (swap ((C c * X^(m-xdeg P)) • P)).coeff m = c • leadX P := by
  by_cases hc : c = 0
  · simp [hc, xdeg]
  have he : (C c * X^(m-xdeg P)).natDegree + xdeg P = m := by
    rw [natDegree_C_mul_X_pow _ _ hc, Nat.sub_add_cancel (hle hc)]
  refine ⟨(xdeg_smul_le _ _).trans he.le, ?_⟩
  have h := xcoeff_smul (C c * X^(m-xdeg P)) P
  rw [he, leadingCoeff_C_mul_X_pow] at h
  exact h

lemma leadX_ne_zero {P : K[X][Y]} (hP : P ≠ 0) : leadX P ≠ 0 := by
  simpa only [leadX, Ne, leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff] using hP

variable {ι : Type*} [Fintype ι] {b : ι → K[X][Y]}

lemma largest_coeff_ne_zero (hb : LinearIndependent K (leadX ∘ b))
    (u : ι → K[X]) (i : ι) (hi : u i ≠ 0)
    (hmax : ∀ j, u j ≠ 0 →
      (u j).natDegree + xdeg (b j) ≤ (u i).natDegree + xdeg (b i)) :
    (swap (∑ j, u j • b j)).coeff ((u i).natDegree + xdeg (b i)) ≠ 0 := by
  let m := (u i).natDegree + xdeg (b i)
  let c := fun j => if (u j).natDegree + xdeg (b j) = m then (u j).leadingCoeff else 0
  intro he
  have hsum : ∑ j, c j • (leadX ∘ b) j = 0 := by
    refine Eq.trans ?_ he
    rw [map_sum, finsetSum_coeff]
    apply sum_congr rfl
    intro j _
    dsimp only [c, Function.comp_apply]
    split_ifs with h
    · exact (h ▸ xcoeff_smul (u j) (b j)).symm
    · rw [zero_smul]
      by_cases hz : u j = 0
      · simp [hz]
      · exact (coeff_eq_zero_of_natDegree_lt
          ((xdeg_smul_le (u j) (b j)).trans_lt ((hmax j hz).lt_of_ne h))).symm
  have hz := Fintype.linearIndependent_iff.mp hb c hsum i
  have hne : (u i).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hi
  exact hne (by simpa [c, m] using hz)

lemma independent_rows_of_leads (hb : LinearIndependent K (leadX ∘ b)) :
    LinearIndependent K[X] b := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro u hu i
  by_contra hi
  let T := univ.filter fun j => u j ≠ 0
  have hT : T.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image T (fun j => (u j).natDegree + xdeg (b j)) hT
  have hne := largest_coeff_ne_zero hb u k (mem_filter.mp hk).2
    (fun j hj => hmax j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  rw [hu, map_zero, coeff_zero] at hne
  exact hne rfl

lemma term_degree_le (hb : LinearIndependent K (leadX ∘ b)) (u : ι → K[X])
    (i : ι) (hi : u i ≠ 0) :
    (u i).natDegree + xdeg (b i) ≤ xdeg (∑ j, u j • b j) := by
  classical
  let T := univ.filter fun j => u j ≠ 0
  have hit : i ∈ T := mem_filter.mpr ⟨mem_univ _,hi⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image T (fun j => (u j).natDegree + xdeg (b j)) ⟨i,hit⟩
  exact (hmax i hit).trans (le_natDegree_of_ne_zero
    (largest_coeff_ne_zero hb u k (mem_filter.mp hk).2
      (fun j hj => hmax j (mem_filter.mpr ⟨mem_univ _,hj⟩))))

end PaleyRows

/-! A reduced basis exists by minimizing the sum of one plus the degree
over finite generating sets. -/

noncomputable section

namespace PaleyRows

open Polynomial Polynomial.Bivariate Finset
open scoped Classical

variable {K : Type*} [Field K]

def weight (S : Finset K[X][Y]) : ℕ := ∑ P ∈ S, (xdeg P + 1)

lemma minimal_generators (M : Submodule K[X] K[X][Y]) (hM : M.FG) :
    ∃ S : Finset K[X][Y], Submodule.span K[X] (S : Set K[X][Y]) = M ∧
      ∀ T : Finset K[X][Y], Submodule.span K[X] (T : Set K[X][Y]) = M →
        weight S ≤ weight T := by
  have hex : ∃ n : ℕ, ∃ S : Finset K[X][Y],
      Submodule.span K[X] (S : Set K[X][Y]) = M ∧ weight S = n := by
    obtain ⟨s,hs⟩ := hM
    exact ⟨weight s,s,hs,rfl⟩
  obtain ⟨S,hs,hmin⟩ := Nat.find_spec hex
  exact ⟨S,hs,fun T ht => hmin.le.trans (Nat.find_min' hex ⟨T,ht,rfl⟩)⟩

lemma replace_span (S : Finset K[X][Y]) (u : S) (f : S → K[X])
    (a : K) (ha : a ≠ 0) (he : f u = C a) :
    Submodule.span K[X]
      (↑(insert (∑ i : S, f i • i.val) (S.erase u.val)) : Set K[X][Y]) =
        Submodule.span K[X] (S : Set K[X][Y]) := by
  let Q := ∑ i : S, f i • i.val
  let T := insert Q (S.erase u.val)
  let M := Submodule.span K[X] (T : Set K[X][Y])
  change M = _
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro P hP
    rcases mem_insert.mp (show P ∈ T from hP) with rfl | hP
    · exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span i.property)
    · exact Submodule.subset_span (mem_erase.mp hP).2
  · have hmem : ∀ i : S, i ≠ u → i.val ∈ M := by
      intro i hi
      apply Submodule.subset_span
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hi (Subtype.ext e),i.property⟩)
    have hQ : (∑ i : S, f i • i.val) ∈ M := Submodule.subset_span (mem_insert_self Q _)
    rw [← add_sum_erase _ _ (mem_univ u)] at hQ
    have hsum : (∑ i ∈ univ.erase u, f i • i.val) ∈ M :=
      M.sum_mem (fun i hi => M.smul_mem _ (hmem i (mem_erase.mp hi).1))
    have hpivot := M.smul_mem (C a⁻¹) ((M.add_mem_iff_left hsum).mp hQ)
    rw [he, smul_smul, ← map_mul, inv_mul_cancel₀ ha, map_one, one_smul] at hpivot
    apply Submodule.span_le.mpr
    intro P hP
    by_cases h : (⟨P,hP⟩ : S) = u
    · rw [show P = u.val from congrArg Subtype.val h]
      exact hpivot
    · exact hmem ⟨P,hP⟩ h

lemma minimal_replace (S : Finset K[X][Y])
    (hmin : ∀ T : Finset K[X][Y], Submodule.span K[X] (T : Set K[X][Y]) =
      Submodule.span K[X] (S : Set K[X][Y]) → weight S ≤ weight T)
    (u : S) (Q : K[X][Y])
    (hspan : Submodule.span K[X] (↑(insert Q (S.erase u.val)) : Set K[X][Y]) =
      Submodule.span K[X] (S : Set K[X][Y])) :
    Q ≠ 0 ∧ xdeg u.val ≤ xdeg Q := by
  have hwt : weight (S.erase u.val) + (xdeg u.val + 1) = weight S :=
    sum_erase_add S (fun P => xdeg P + 1) u.property
  constructor
  · intro hz
    rw [hz, coe_insert, Submodule.span_insert_zero] at hspan
    have := hmin _ hspan
    omega
  · have hle := hmin _ hspan
    by_cases hmem : Q ∈ S.erase u.val
    · rw [insert_eq_of_mem hmem] at hle
      omega
    · have hw : weight (insert Q (S.erase u.val)) =
          xdeg Q + 1 + weight (S.erase u.val) := sum_insert hmem
      omega

lemma reduced_generators (M : Submodule K[X] K[X][Y]) (hM : M.FG) :
    ∃ S : Finset K[X][Y], Submodule.span K[X] (S : Set K[X][Y]) = M ∧
      LinearIndependent K (fun i : S => leadX i.val) := by
  obtain ⟨S,hs,hmin⟩ := minimal_generators M hM
  refine ⟨S,hs,?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  by_contra ht
  let A := univ.filter fun i => c i ≠ 0
  have hA : A.Nonempty := ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  obtain ⟨u,hu,hmax⟩ := exists_max_image A (fun i => xdeg i.val) hA
  let D := xdeg u.val
  let f := fun i : S => C (c i) * X^(D - xdeg i.val)
  let Q := ∑ i : S, f i • i.val
  have hf : f u = C (c u) := by simp [f,D]
  have hspan := replace_span S u f (c u) (mem_filter.mp hu).2 hf
  have hmin' := fun T (hT : Submodule.span K[X] ((T : Finset K[X][Y]) : Set K[X][Y]) =
      Submodule.span K[X] (S : Set K[X][Y])) => hmin T (hT.trans hs)
  obtain ⟨hne,hlo⟩ := minimal_replace S hmin' u Q hspan
  have hterm (i : S) := xdeg_align (c i) i.val D
    (fun hi => hmax i (mem_filter.mpr ⟨mem_univ _,hi⟩))
  have hhi : xdeg Q ≤ D := by
    unfold xdeg Q
    rw [map_sum]
    exact natDegree_sum_le_of_forall_le _ _ fun i _ => (hterm i).1
  have he : xdeg Q = D := le_antisymm hhi hlo
  have hzero : (swap Q).coeff D = 0 := by
    unfold Q
    rw [map_sum, finsetSum_coeff]
    exact (sum_congr rfl (fun i _ => (hterm i).2)).trans hc
  rw [← he, xdeg, coeff_natDegree] at hzero
  exact leadX_ne_zero hne hzero

theorem reduced_family (V : Submodule K K[X][Y]) [Module.Finite K V] :
    ∃ b : Fin (rowRank V) → K[X][Y],
      LinearIndependent K (leadX ∘ b) ∧
      Submodule.span K[X] (Set.range b) = rowModule V := by
  obtain ⟨S,hs,hli⟩ := reduced_generators (rowModule V) (rowModule_fg V)
  let b : S → K[X][Y] := Subtype.val
  have hb : Set.range b = (S : Set K[X][Y]) := by ext; simp [b]
  have hspan : Submodule.span K[X] (Set.range b) = rowModule V := by rw [hb,hs]
  have hr := rowRank_eq_card V (independent_rows_of_leads (b := b) hli) hspan
  let e : Fin (rowRank V) ≃ S := (Fintype.equivFinOfCardEq hr.symm).symm
  refine ⟨b ∘ e, hli.comp e e.injective, ?_⟩
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  exact hspan

end PaleyRows

/-! Counting dimensions of spaces of bounded-degree rows. -/

noncomputable section

namespace PaleyRows

open Polynomial Polynomial.Bivariate Finset Module

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
variable {V : Submodule K K[X][Y]} {b : ι → K[X][Y]} {M : ℕ}

omit [Fintype ι] in
lemma row_mem (hs : Submodule.span K[X] (Set.range b) = rowModule V) (i : ι) :
    b i ∈ rowModule V := by
  rw [← hs]
  exact Submodule.subset_span (Set.mem_range_self i)

lemma generator_degree (hdeg : ∀ P ∈ V, xdeg P ≤ M)
    (hb : LinearIndependent K (leadX ∘ b))
    (hs : Submodule.span K[X] (Set.range b) = rowModule V) (i : ι) :
    xdeg (b i) ≤ M := by
  classical
  by_contra! hbig
  have hsub : rowModule V ≤ Submodule.span K[X] (b '' {i}ᶜ) := by
    apply Submodule.span_le.mpr
    intro P hP
    have hmem : P ∈ Submodule.span K[X] (Set.range b) := by
      rw [hs]
      exact Submodule.subset_span hP
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp hmem
    have hz : u i = 0 := by
      by_contra hi
      have hterm := term_degree_le hb u i hi
      rw [hu] at hterm
      have := hdeg P hP
      omega
    rw [← hu]
    apply Submodule.sum_mem
    intro j _
    by_cases hji : j = i
    · simp [hji,hz]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hji,rfl⟩)
  exact (independent_rows_of_leads hb).notMem_span i (hsub (row_mem hs i))

/-- Shifts through the specified degree, with each row given its own
allowance of powers of X. -/
def shortShift (b : ι → K[X][Y]) (M : ℕ)
    (t : Σ i, Fin (M+1-xdeg (b i))) : K[X][Y] :=
  mulX t.2.val (b t.1)

lemma mem_shortShifts (hb : LinearIndependent K (leadX ∘ b)) {P : K[X][Y]}
    (hP : P ∈ Submodule.span K[X] (Set.range b)) (hdeg : xdeg P ≤ M) :
    P ∈ Submodule.span K (Set.range (shortShift b M)) := by
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp hP
  rw [← hu]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : u i = 0
  · simp [hi]
  have hterm := term_degree_le hb u i hi
  rw [hu] at hterm
  have hlt : (u i).natDegree < M+1-xdeg (b i) := by omega
  rw [(u i).as_sum_range_C_mul_X_pow' hlt, sum_smul]
  apply Submodule.sum_mem
  intro j hj
  rw [← smul_eq_C_mul, smul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨i,⟨j,mem_range.mp hj⟩⟩,rfl⟩)

lemma dimension_by_degrees (hdeg : ∀ P ∈ V, xdeg P ≤ M)
    (hb : LinearIndependent K (leadX ∘ b))
    (hs : Submodule.span K[X] (Set.range b) = rowModule V) :
    finrank K V ≤ ∑ i, (M+1-xdeg (b i)) := by
  have hle : V ≤ Submodule.span K (Set.range (shortShift b M)) := by
    intro P hP
    apply mem_shortShifts hb _ (hdeg P hP)
    rw [hs]
    exact Submodule.subset_span hP
  have hfin := Module.Finite.span_of_finite K (Set.finite_range (shortShift b M))
  have h := (Submodule.finrank_mono hle).trans (finrank_range_le_card (shortShift b M))
  simpa only [Fintype.card_sigma, Fintype.card_fin] using h

lemma height_bound (hdeg : ∀ P ∈ V, xdeg P ≤ M)
    (hb : LinearIndependent K (leadX ∘ b))
    (hs : Submodule.span K[X] (Set.range b) = rowModule V) :
    finrank K V + (∑ i, xdeg (b i)) ≤ (M+1) * rowRank V := by
  refine (Nat.add_le_add_right (dimension_by_degrees hdeg hb hs) _).trans ?_
  rw [← sum_add_distrib, rowRank_eq_card V (independent_rows_of_leads hb) hs]
  have he : ∀ i : ι, M+1-xdeg (b i)+xdeg (b i) = M+1 :=
    fun i => Nat.sub_add_cancel ((generator_degree hdeg hb hs i).trans (Nat.le_succ _))
  simp only [he, sum_const, card_univ, smul_eq_mul, Nat.mul_comm (Fintype.card ι),
    le_refl]

theorem reduced_rows (V : Submodule K K[X][Y]) [Module.Finite K V] {M : ℕ}
    (hdeg : ∀ P ∈ V, xdeg P ≤ M) :
    ∃ b : Fin (rowRank V) → K[X][Y],
      LinearIndependent K[X] b ∧ LinearIndependent K (leadX ∘ b) ∧
      Submodule.span K[X] (Set.range b) = rowModule V ∧
      (∀ i, xdeg (b i) ≤ M) ∧
      finrank K V + (∑ i, xdeg (b i)) ≤ (M+1)*rowRank V := by
  obtain ⟨b,hb,hs⟩ := reduced_family V
  exact ⟨b,independent_rows_of_leads hb,hb,hs,
    generator_degree hdeg hb hs,height_bound hdeg hb hs⟩

theorem degree_bound (V : Submodule K K[X][Y]) [Module.Finite K V] {M : ℕ}
    (hdeg : ∀ P ∈ V, xdeg P ≤ M)
    (hconstant : ∀ P ∈ rowModule V, xdeg P = 0 → P = 0) :
    finrank K V ≤ M * rowRank V := by
  obtain ⟨b,hli,_,hs,_,hh⟩ := reduced_rows V hdeg
  have hpos (i : Fin (rowRank V)) : 1 ≤ xdeg (b i) :=
    Nat.pos_of_ne_zero (fun e => hli.ne_zero i (hconstant (b i) (row_mem hs i) e))
  have hlo : rowRank V ≤ ∑ i, xdeg (b i) := by
    simpa using sum_le_sum (s := univ) (fun i _ => hpos i)
  rw [Nat.add_mul, Nat.one_mul] at hh
  omega

end PaleyRows

/-! Every successive shift adds at least the rank over K(X). -/

noncomputable section

namespace PaleyRows

open Polynomial Polynomial.Bivariate Finset Module

variable {K : Type*} [Field K]

lemma shifted_independent {r : ℕ} {b : Fin r → K[X][Y]}
    (h : LinearIndependent K[X] b) (m : ℕ) :
    LinearIndependent K (fun t : Fin r × Fin m => mulX t.2.val (b t.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  rw [Fintype.sum_prod_type] at hc
  let A (i : Fin r) := ∑ j : Fin m, C (c (i,j)) * X^j.val
  have hsum : ∑ i, A i • b i = 0 := by
    refine Eq.trans ?_ hc
    apply sum_congr rfl
    intro i _
    dsimp only [A]
    rw [sum_smul]
    apply sum_congr rfl
    intro j _
    rw [← smul_eq_C_mul, smul_assoc]
    rfl
  have ha := (Fintype.linearIndependent_iff.mp h A hsum) t.1
  have he := congrArg (fun P : K[X] => P.coeff t.2.val) ha
  dsimp only [A] at he
  rw [finsetSum_coeff, sum_eq_single t.2, coeff_C_mul, coeff_X_pow_self, mul_one,
    Prod.mk.eta, coeff_zero] at he
  · exact he
  · intro j _ hj
    have hne : t.2.val ≠ j.val := fun e => hj (Fin.ext e.symm)
    simp [coeff_C_mul, coeff_X_pow, hne]
  · simp

lemma shifts_mono (V : Submodule K K[X][Y]) {i j : ℕ} (h : i ≤ j) :
    shifts V i ≤ shifts V j := by
  apply iSup_le
  intro u
  exact le_iSup_of_le (⟨u.val, by omega⟩ : Fin (j+1)) le_rfl

lemma mem_shifts {V : Submodule K K[X][Y]} {P : K[X][Y]} (hP : P ∈ V)
    {i j : ℕ} (hi : i ≤ j) : mulX i P ∈ shifts V j :=
  Submodule.mem_iSup_of_mem (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (j+1)) (Submodule.mem_map.mpr ⟨P,hP,rfl⟩)

lemma shifts_card_bound (V : Submodule K K[X][Y]) [Module.Finite K V] (m : ℕ) :
    (m+1) * rowRank V ≤ finrank K (shifts V m) := by
  obtain ⟨b,hb,hli⟩ := independent_rows V
  let B : Fin (rowRank V) × Fin (m+1) → shifts V m :=
    fun t => ⟨mulX t.2.val (b t.1), mem_shifts (hb t.1) (Nat.le_of_lt_succ t.2.isLt)⟩
  have hli' : LinearIndependent K B :=
    LinearIndependent.of_comp (shifts V m).subtype (shifted_independent hli _)
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm (rowRank V)]
    using hli'.fintype_card_le_finrank

lemma mulX_zero : mulX (K := K) 0 = LinearMap.id := by
  apply LinearMap.ext
  intro P
  simp

lemma shifts_zero (V : Submodule K K[X][Y]) : shifts V 0 = V := by
  simp [shifts, mulX_zero]

lemma sup_first {α : Type*} [CompleteLattice α] {m : ℕ} (f : Fin (m+1) → α) :
    (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin m, f i.succ := by
  apply le_antisymm
  · apply iSup_le
    intro i
    refine Fin.cases ?_ ?_ i
    · exact le_sup_left
    · intro j
      exact le_sup_of_le_right (le_iSup (fun j : Fin m => f j.succ) j)
  · exact sup_le (le_iSup f 0) (iSup_le fun i => le_iSup f i.succ)

lemma shifts_succ (V : Submodule K K[X][Y]) (m : ℕ) :
    shifts V (m+1) = V ⊔ (shifts V m).map (mulX 1) := by
  rw [shifts, shifts, Submodule.map_iSup, sup_first]
  simp only [Fin.val_zero, mulX_zero, Submodule.map_id, Fin.val_succ, ← Submodule.map_comp]
  congr 1
  apply iSup_congr
  intro i
  congr 1
  apply LinearMap.ext
  intro P
  simp only [LinearMap.comp_apply, mulX_apply, pow_succ', pow_zero, one_smul, mul_smul]

lemma shift_count (V : Submodule K K[X][Y]) [Module.Finite K V] (m : ℕ) :
    finrank K (shifts V (m+1)) +
      finrank K (V ⊓ (shifts V m).map (mulX 1) : Submodule K K[X][Y]) =
    finrank K V + finrank K (shifts V m) := by
  have hX : Function.Injective (mulX (K := K) 1) := by
    intro P Q hPQ
    simp only [mulX_apply, pow_one, smul_eq_C_mul] at hPQ
    exact mul_left_cancel₀ (C_ne_zero.mpr X_ne_zero) hPQ
  rw [shifts_succ, Submodule.finrank_sup_add_finrank_inf_eq,
    ← (Submodule.equivMapOfInjective (mulX 1) hX (shifts V m)).finrank_eq]

lemma one_shift_growth (V : Submodule K K[X][Y]) [Module.Finite K V] (m : ℕ) :
    finrank K (shifts V m) + rowRank V ≤ finrank K (shifts V (m+1)) := by
  by_contra! h
  have step (j : ℕ) (hj : m ≤ j) :
      finrank K (shifts V (j+1)) + 1 ≤ finrank K (shifts V j) + rowRank V := by
    have h1 := shift_count V m
    have h2 := shift_count V j
    have h3 := Submodule.finrank_mono (inf_le_inf_left V
      (Submodule.map_mono (f := mulX 1) (shifts_mono V hj)))
    omega
  have bound (k : ℕ) : finrank K (shifts V (m+k)) + k ≤
      finrank K (shifts V m) + k * rowRank V := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc m k 1, Nat.succ_mul]
      have := step (m+k) (by omega)
      omega
  let k := finrank K (shifts V m) + 1
  have lo := (Nat.mul_le_mul_right (rowRank V)
    (show k ≤ m+k+1 by omega)).trans (shifts_card_bound V (m+k))
  have hi := bound k
  omega

theorem shift_growth (V : Submodule K K[X][Y]) [Module.Finite K V] (m : ℕ) :
    finrank K V + m * rowRank V ≤ finrank K (shifts V m) := by
  induction m with
  | zero => rw [shifts_zero]; simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (Nat.add_le_add_right ih _).trans (one_shift_growth V m)

end PaleyRows

/-! Relating the degree in the inner variable to degrees of coefficients. -/

noncomputable section

namespace PaleyRows

open Polynomial Polynomial.Bivariate

variable {K : Type*} [Field K]

lemma swap_coeff_coeff (P : K[X][Y]) (i j : ℕ) :
    ((swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial k a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial l c =>
      rw [swap_monomial_monomial]
      by_cases hi : l = i <;> by_cases hj : k = j <;>
        simp [coeff_monomial, hi, hj]

lemma xdeg_le_iff {P : K[X][Y]} {M : ℕ} :
    xdeg P ≤ M ↔ ∀ i, (P.coeff i).natDegree ≤ M := by
  simp only [xdeg, natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h i j hj
    rw [← swap_coeff_coeff, h j hj, coeff_zero]
  · intro h j hj
    ext i
    rw [swap_coeff_coeff, h i j hj, coeff_zero]

lemma xdeg_zero_iff {P : K[X][Y]} :
    xdeg P = 0 ↔ ∃ A : K[X], A.map C = P := by
  rw [xdeg, natDegree_eq_zero]
  constructor
  · rintro ⟨A,hA⟩
    exact ⟨A, by rw [← swap_C, hA, swap_swap_apply]⟩
  · rintro ⟨A,rfl⟩
    exact ⟨A, (swap_map_C A).symm⟩

lemma xdeg_add_le (P Q : K[X][Y]) : xdeg (P+Q) ≤ max (xdeg P) (xdeg Q) := by
  rw [xdeg, map_add]
  exact natDegree_add_le _ _

lemma xdeg_const_smul_le (a : K) (P : K[X][Y]) : xdeg (a • P) ≤ xdeg P := by
  rw [xdeg, map_smul]
  exact natDegree_smul_le _ _

/-- If a module contains only relations on many distinct Y coordinates,
it has no nonzero constant row. -/
lemma no_constant_of_eval {W : Submodule K[X] K[X][Y]} (S : Finset K)
    (h : ∀ P ∈ W, P.natDegree < S.card)
    (vanish : ∀ P ∈ W, ∀ y ∈ S, ∃ x : K, P.evalEval x y = 0)
    (P : K[X][Y]) (hP : P ∈ W) (h0 : xdeg P = 0) : P = 0 := by
  obtain ⟨A,rfl⟩ := xdeg_zero_iff.mp h0
  have hdeg := h _ hP
  rw [natDegree_map_eq_of_injective C_injective] at hdeg
  have hzero : A = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' A S ?_ hdeg
    intro y hy
    obtain ⟨x,hxy⟩ := vanish _ hP _ hy
    rwa [evalEval_map_C] at hxy
  simp [hzero]

lemma rowModule_degree {V : Submodule K K[X][Y]} {d : ℕ}
    (hd : ∀ P ∈ V, P.natDegree ≤ d) {P : K[X][Y]} (hP : P ∈ rowModule V) :
    P.natDegree ≤ d := by
  change P ∈ Submodule.span K[X] (V : Set K[X][Y]) at hP
  induction hP using Submodule.span_induction with
  | mem p hp => exact hd p hp
  | zero => simp
  | add p q _ _ hp hq => exact (natDegree_add_le _ _).trans (max_le hp hq)
  | smul a p _ hp => exact (natDegree_smul_le a p).trans hp

lemma rowModule_vanish {V : Submodule K K[X][Y]} {x y : K}
    (h : ∀ P ∈ V, P.evalEval x y = 0) {P : K[X][Y]} (hP : P ∈ rowModule V) :
    P.evalEval x y = 0 := by
  change P ∈ Submodule.span K[X] (V : Set K[X][Y]) at hP
  induction hP using Submodule.span_induction with
  | mem p hp => exact h p hp
  | zero => simp
  | add p q _ _ hp hq => simp only [evalEval_add, hp, hq, zero_add]
  | smul a p _ hp => rw [smul_eq_C_mul, evalEval_mul, hp, mul_zero]

lemma no_constant_of_relations {V : Submodule K K[X][Y]} {d : ℕ}
    (S : Finset K) (hcard : d < S.card) (g : K → K) (hg : Function.Injective g)
    (hd : ∀ P ∈ V, P.natDegree ≤ d)
    (hv : ∀ z ∈ S, ∀ P ∈ V, P.evalEval z (g z) = 0)
    (P : K[X][Y]) (hP : P ∈ rowModule V) (h0 : xdeg P = 0) : P = 0 := by
  classical
  refine no_constant_of_eval (W := rowModule V) (S.image g) ?_ ?_ P hP h0
  · intro Q hQ
    rw [Finset.card_image_of_injective _ hg]
    exact (rowModule_degree hd hQ).trans_lt hcard
  · intro Q hQ y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x,rowModule_vanish (hv x hx) hQ⟩

end PaleyRows

/-! Bounds for common factors of rows in terms of generic rank. -/

noncomputable section

namespace PaleyRows

open Polynomial Polynomial.Bivariate Finset Module

variable {K : Type*} [Field K]

lemma xdeg_dvd {F P : K[X][Y]} (hdiv : F ∣ P) (hne : P ≠ 0) :
    xdeg F ≤ xdeg P := by
  obtain ⟨G,rfl⟩ := hdiv
  have hsw : swap (F*G) ≠ 0 := fun h => hne (swap.injective (h.trans (map_zero _).symm))
  rw [xdeg, xdeg]
  refine natDegree_le_of_dvd ?_ hsw
  rw [map_mul]
  exact dvd_mul_right _ _

lemma row_card_le_succ {r D : ℕ} {b : Fin r → K[X][Y]}
    (hli : LinearIndependent K[X] b) (hdeg : ∀ i, (b i).natDegree ≤ D) :
    r ≤ D + 1 := by
  let A : Fin (D+1) → (RatFunc K)[X] := fun i => X^i.val
  let W := Submodule.span (RatFunc K) (Set.range A)
  have hsub : Submodule.span (RatFunc K) (Set.range (ratRow ∘ b)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hlt : (ratRow (b i)).natDegree < D+1 :=
      Nat.lt_succ_of_le (natDegree_map_le.trans (hdeg i))
    rw [Function.comp_apply, (ratRow (b i)).as_sum_range_C_mul_X_pow' hlt]
    apply Submodule.sum_mem
    intro j hj
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,mem_range.mp hj⟩,rfl⟩)
  have hfin := Module.Finite.span_of_finite (RatFunc K) (Set.finite_range A)
  have h := (Submodule.finrank_mono hsub).trans (finrank_range_le_card A)
  rwa [finrank_span_eq_card (ratIndependent_iff.mpr hli), Fintype.card_fin,
    Fintype.card_fin] at h

lemma factor_rank_bound {r D : ℕ} (hr : 0 < r) {b : Fin r → K[X][Y]}
    (hli : LinearIndependent K[X] b) (hdeg : ∀ i, (b i).natDegree ≤ D)
    {F : K[X][Y]} (hF : F ≠ 0) (hdiv : ∀ i, F ∣ b i) :
    F.natDegree + r ≤ D + 1 := by
  choose q hq using hdiv
  have he : (LinearMap.mulLeft K[X] F) ∘ q = b :=
    funext fun i => (hq i).symm
  have hqi : LinearIndependent K[X] q :=
    LinearIndependent.of_comp (LinearMap.mulLeft K[X] F) (by rw [he]; exact hli)
  have hsum (i : Fin r) : F.natDegree + (q i).natDegree ≤ D := by
    rw [← natDegree_mul hF (hqi.ne_zero i), ← hq]
    exact hdeg i
  have hFdeg := hsum ⟨0,hr⟩
  have hqdeg : ∀ i, (q i).natDegree ≤ D-F.natDegree := by
    intro i
    have := hsum i
    omega
  have := row_card_le_succ hqi hqdeg
  omega

/-- A common divisor leaves enough distinct powers of Y for every
independent row after the common divisor has been removed. -/
theorem mixed_factor_bounds (V : Submodule K K[X][Y]) [Module.Finite K V]
    {M D : ℕ} (hpositive : 0 < rowRank V)
    (hx : ∀ P ∈ V, xdeg P ≤ M) (hy : ∀ P ∈ V, P.natDegree ≤ D)
    {F : K[X][Y]} (hF : F ≠ 0) (hdiv : ∀ P ∈ rowModule V, F ∣ P) :
    xdeg F ≤ M ∧ F.natDegree + rowRank V ≤ D+1 := by
  obtain ⟨b,hb,hli⟩ := independent_rows V
  have hf (i : Fin (rowRank V)) : F ∣ b i := hdiv _ (Submodule.subset_span (hb i))
  let j : Fin (rowRank V) := ⟨0,hpositive⟩
  exact ⟨(xdeg_dvd (hf j) (hli.ne_zero j)).trans (hx _ (hb j)),
    factor_rank_bound hpositive hli (fun i => hy _ (hb i)) hF hf⟩

end PaleyRows

/-! Counting marked points under factorization, with separate weights
for the two polynomial degrees. -/

noncomputable section

namespace PaleyRows

open Polynomial Polynomial.Bivariate Finset

variable {K ι : Type*} [Field K]

def rowZeros (S : Finset ι) (x y : ι → K) (P : K[X][Y]) : Finset ι := by
  classical
  exact S.filter (fun i => P.evalEval (x i) (y i) = 0)

lemma mem_rowZeros {S : Finset ι} {x y : ι → K} {P : K[X][Y]} {i : ι} :
    i ∈ rowZeros S x y P ↔ i ∈ S ∧ P.evalEval (x i) (y i) = 0 := by
  classical
  exact mem_filter

lemma xdeg_mul {P Q : K[X][Y]} (hp : P ≠ 0) (hq : Q ≠ 0) :
    xdeg (P * Q) = xdeg P + xdeg Q := by
  rw [xdeg, map_mul, natDegree_mul]
  · rfl
  · exact fun h => hp (swap.injective (h.trans (map_zero _).symm))
  · exact fun h => hq (swap.injective (h.trans (map_zero _).symm))

lemma card_rowZeros {S : Finset ι} {x y : ι → K} {A : K[X][Y]} {D L : ℕ}
    (hne : A ≠ 0)
    (hcomp : ∀ F : K[X][Y], Irreducible F → F ∣ A →
      (rowZeros S x y F).card ≤ D * xdeg F + L * F.natDegree) :
    (rowZeros S x y A).card ≤ D * xdeg A + L * A.natDegree := by
  classical
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hne rfl).elim
  | unit U hu =>
    have he : rowZeros S x y U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (hu.map (evalEvalRingHom (x i) (y i))).ne_zero (mem_rowZeros.mp hi).2
    rw [he, card_empty]
    exact Nat.zero_le _
  | mul A F ha hf ih =>
    have hs : rowZeros S x y (F * A) ⊆ rowZeros S x y F ∪ rowZeros S x y A := by
      intro i hi
      obtain ⟨hiS, hi⟩ := mem_rowZeros.mp hi
      rw [evalEval_mul, mul_eq_zero] at hi
      exact mem_union.mpr (hi.imp (fun h => mem_rowZeros.mpr ⟨hiS,h⟩)
        (fun h => mem_rowZeros.mpr ⟨hiS,h⟩))
    have h1 := hcomp F hf (dvd_mul_right F A)
    have h2 := ih ha (fun G hg hd => hcomp G hg (dvd_mul_of_dvd_right hd _))
    refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
    rw [xdeg_mul hf.ne_zero ha, natDegree_mul hf.ne_zero ha, Nat.mul_add, Nat.mul_add]
    omega

lemma card_rowZeros_x {S : Finset ι} {x y : ι → K} {F : K[X][Y]}
    (hx : Set.InjOn x ↑S) (hne : F ≠ 0) (hd : F.natDegree = 0) :
    (rowZeros S x y F).card ≤ xdeg F := by
  classical
  obtain ⟨A,rfl⟩ := natDegree_eq_zero.mp hd
  have ha : A ≠ 0 := by intro h; simp [h] at hne
  rw [xdeg, swap_C, natDegree_map_eq_of_injective C_injective]
  have hi : Set.InjOn x ↑(rowZeros S x y (C A)) :=
    hx.mono (fun _ hi => (mem_rowZeros.mp hi).1)
  rw [← card_image_of_injOn hi]
  by_contra! h
  apply ha
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ ?_ h
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have hv := (mem_rowZeros.mp hi).2
  rwa [evalEval_C] at hv

lemma card_rowZeros_y {S : Finset ι} {x y : ι → K} {F : K[X][Y]}
    (hy : Set.InjOn y ↑S) (hne : F ≠ 0) (hd : xdeg F = 0) :
    (rowZeros S x y F).card ≤ F.natDegree := by
  classical
  obtain ⟨A,rfl⟩ := xdeg_zero_iff.mp hd
  have ha : A ≠ 0 := by intro h; simp [h] at hne
  rw [natDegree_map_eq_of_injective C_injective]
  have hi : Set.InjOn y ↑(rowZeros S x y (A.map C)) :=
    hy.mono (fun _ hi => (mem_rowZeros.mp hi).1)
  rw [← card_image_of_injOn hi]
  by_contra! h
  apply ha
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ ?_ h
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have hv := (mem_rowZeros.mp hi).2
  rwa [evalEval_map_C] at hv

end PaleyRows

/-! Intersection estimate when the rows have no common mixed factor. -/

noncomputable section

namespace PaleyRows

open Polynomial Polynomial.Bivariate Finset Module

variable {K ι : Type*} [Field K]

lemma card_of_row {S : Finset ι} {x y : ι → K}
    (hx : Set.InjOn x ↑S) (hy : Set.InjOn y ↑S)
    {A : K[X][Y]} (hne : A ≠ 0) (ha : ∀ i ∈ S, A.evalEval (x i) (y i) = 0)
    {D L : ℕ} (hd : 0 < D) (hl : 0 < L)
    (hcomp : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree → F ∣ A →
      ∃ B : K[X][Y], ¬F ∣ B ∧ xdeg B ≤ L ∧ B.natDegree ≤ D ∧
        ∀ i ∈ S, B.evalEval (x i) (y i) = 0) :
    S.card ≤ D * xdeg A + L * A.natDegree := by
  have hs : S ⊆ rowZeros S x y A := fun _ hi => mem_rowZeros.mpr ⟨hi,ha _ hi⟩
  refine (card_le_card hs).trans (card_rowZeros hne ?_)
  intro F hf hdiv
  by_cases hfx : xdeg F = 0
  · refine (card_rowZeros_y hy hf.ne_zero hfx).trans ?_
    exact (Nat.le_mul_of_pos_left _ hl).trans (Nat.le_add_left _ _)
  by_cases hfy : F.natDegree = 0
  · refine (card_rowZeros_x hx hf.ne_zero hfy).trans ?_
    exact (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_right _ _)
  obtain ⟨B,hb,hbx,hby,hbv⟩ :=
    hcomp F hf (Nat.pos_of_ne_zero hfx) (Nat.pos_of_ne_zero hfy) hdiv
  by_contra! h
  apply hb
  refine PaleyCurve.divides_of_many (s := rowZeros S x y F) (x := x) (y := y) hf hfy
    (hx.mono fun _ hi => (mem_rowZeros.mp hi).1)
    (fun _ hi => (mem_rowZeros.mp hi).2) (fun i hi => hbv i (mem_rowZeros.mp hi).1) ?_
  apply lt_of_le_of_lt _ h
  change F.natDegree * xdeg B + B.natDegree * xdeg F ≤ _
  rw [Nat.add_comm, Nat.mul_comm F.natDegree]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hby) (Nat.mul_le_mul_right _ hbx)

lemma dvd_span {b : ι → K[X][Y]} {F P : K[X][Y]}
    (hf : ∀ i, F ∣ b i) (hP : P ∈ Submodule.span K[X] (Set.range b)) :
    F ∣ P := by
  induction hP using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨i,rfl⟩ := hp
    exact hf i
  | zero => exact dvd_zero _
  | add P Q _ _ hp hq => exact dvd_add hp hq
  | smul a P _ hp =>
    rw [smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hp _

/-- Charge an intersection with each component of the first row to one
of the other rows. The sum of their X-degrees bounds any such choice. -/
theorem card_le_height {S : Finset ι} {x y : ι → K}
    (hx : Set.InjOn x ↑S) (hy : Set.InjOn y ↑S)
    {r D : ℕ} (hr : 2 ≤ r) {b : Fin r → K[X][Y]}
    (hli : LinearIndependent K[X] b) (hpos : ∀ j, 0 < xdeg (b j))
    (hdeg : ∀ j, (b j).natDegree ≤ D)
    (hv : ∀ j, ∀ i ∈ S, (b j).evalEval (x i) (y i) = 0)
    (hnomixed : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      (∀ j, F ∣ b j) → False) :
    S.card ≤ D * ∑ j, xdeg (b j) := by
  let a : Fin r := ⟨0,by omega⟩
  let c : Fin r := ⟨1,by omega⟩
  let L := ∑ j ∈ univ.erase a, xdeg (b j)
  have hL (j) (hj : j ≠ a) : xdeg (b j) ≤ L :=
    single_le_sum (f := fun i => xdeg (b i)) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hj,mem_univ _⟩)
  have hl := (hpos c).trans_le (hL c (by simp [c,a]))
  have hd : 0 < D := by
    have := row_card_le_succ hli hdeg
    omega
  have he : (∑ j, xdeg (b j)) = xdeg (b a) + L :=
    (add_sum_erase univ (fun j => xdeg (b j)) (mem_univ a)).symm
  rw [he, Nat.mul_add, Nat.mul_comm D L]
  refine (card_of_row hx hy (hli.ne_zero a) (hv a) hd hl ?_).trans
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_left L (hdeg a)))
  intro F hf hfx hfy hfa
  obtain ⟨j,hj⟩ := not_forall.mp (hnomixed F hf hfx hfy)
  exact ⟨b j,hj,hL j (fun e => hj (e.symm ▸ hfa)),hdeg j,hv j⟩

/-- Intersection estimate (5) with the degree sum eliminated. -/
theorem mixed_height_bound (V : Submodule K K[X][Y]) [Module.Finite K V]
    {D M : ℕ} (S : Finset K) (hcard : D < S.card) (g : K → K)
    (hg : Function.Injective g) (hr : 2 ≤ rowRank V)
    (hx : ∀ P ∈ V, xdeg P ≤ M) (hy : ∀ P ∈ V, P.natDegree ≤ D)
    (hv : ∀ z ∈ S, ∀ P ∈ V, P.evalEval z (g z) = 0)
    (hnomixed : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      (∀ P ∈ rowModule V, F ∣ P) → False) :
    S.card + D * finrank K V ≤ D * ((M+1)*rowRank V) := by
  obtain ⟨b,hli,_,hs,_,hh⟩ := reduced_rows V hx
  have hpos (i) : 0 < xdeg (b i) :=
    Nat.pos_of_ne_zero (fun e => hli.ne_zero i
      (no_constant_of_relations S hcard g hg hy hv _ (row_mem hs i) e))
  have hcnt : S.card ≤ D * ∑ j, xdeg (b j) := by
    refine card_le_height (x := id) (y := g) (S := S) Function.injective_id.injOn hg.injOn
      hr hli hpos (fun j => rowModule_degree hy (row_mem hs j)) ?_ ?_
    · exact fun j z hz => rowModule_vanish (hv z hz) (row_mem hs j)
    · intro F hf hfx hfy hdiv
      apply hnomixed F hf hfx hfy
      rw [← hs]
      exact fun _ hp => dvd_span hdiv hp
  rw [Nat.add_comm]
  apply le_trans _ (Nat.mul_le_mul_left D hh)
  rw [Nat.mul_add]
  exact Nat.add_le_add le_rfl hcnt

end PaleyRows

/-! The exact Hilbert function with respect to degree in X. -/

noncomputable section

namespace PaleyRows

open Polynomial Polynomial.Bivariate Module

variable {K : Type*} [Field K] {r : ℕ}

/-- The rows in a module of degree at most M. -/
def boundedRows (W : Submodule K[X] K[X][Y]) (M : ℕ) : Submodule K K[X][Y] :=
  { add_mem' hP hQ := ⟨W.add_mem hP.1 hQ.1,
      (xdeg_add_le _ _).trans (max_le hP.2 hQ.2)⟩
    carrier := {P | P ∈ W ∧ xdeg P ≤ M}
    zero_mem' := ⟨W.zero_mem, by simp [xdeg]⟩
    smul_mem' a P hP := ⟨(W.restrictScalars K).smul_mem a hP.1,
      (xdeg_const_smul_le a P).trans hP.2⟩ }

lemma shortShift_linearIndependent {b : Fin r → K[X][Y]}
    (hb : LinearIndependent K[X] b) (M : ℕ) :
    LinearIndependent K (shortShift b M) := by
  let g : (Σ i, Fin (M+1-xdeg (b i))) → Fin r × Fin (M+1) :=
    fun t => (t.1,Fin.castLE (Nat.sub_le _ _) t.2)
  have hg : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    have hik : i = k := congrArg Prod.fst he
    subst k
    have hjl : j.val = l.val := congrArg (fun p => p.2.val) he
    rw [Fin.ext hjl]
  exact (shifted_independent hb (M+1)).comp g hg

lemma boundedRows_eq_span {W : Submodule K[X] K[X][Y]}
    {b : Fin r → K[X][Y]} (hb : LinearIndependent K (leadX ∘ b))
    (hs : Submodule.span K[X] (Set.range b) = W) (M : ℕ) :
    boundedRows W M = Submodule.span K (Set.range (shortShift b M)) := by
  apply le_antisymm
  · intro P hP
    exact mem_shortShifts hb (hs.symm ▸ hP.1) hP.2
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change mulX j.val (b i) ∈ W ∧ xdeg (mulX j.val (b i)) ≤ M
    constructor
    · rw [mulX_apply, ← hs]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    · rw [mulX_apply]
      apply (xdeg_smul_le _ _).trans
      rw [natDegree_X_pow]
      have := j.isLt
      omega

theorem finrank_boundedRows {W : Submodule K[X] K[X][Y]}
    {b : Fin r → K[X][Y]} (hb : LinearIndependent K (leadX ∘ b))
    (hs : Submodule.span K[X] (Set.range b) = W) (M : ℕ) :
    finrank K (boundedRows W M) = ∑ i, (M+1 - xdeg (b i)) := by
  rw [boundedRows_eq_span hb hs, finrank_span_eq_card
    (shortShift_linearIndependent (independent_rows_of_leads hb) M),
    Fintype.card_sigma]
  simp only [Fintype.card_fin]

end PaleyRows
