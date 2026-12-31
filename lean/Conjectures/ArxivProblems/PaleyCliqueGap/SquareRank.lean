import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.DigitPairs

/-! Two coefficient blocks and substitution in the Frobenius coordinate. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows PaleyShift Module

variable {K ι : Type*} [Field K] {p a m n : ℕ} {P Q : K[X][Y]}

structure Band (p a : ℕ) (P : K[X][Y]) : Prop where
  degree : P.natDegree < p+a
  gap : ∀ j, a ≤ j → j < p → P.coeff j = 0

lemma Band.add (hP : Band p a P) (hQ : Band p a Q) : Band p a (P+Q) := by
  refine ⟨(natDegree_add_le _ _).trans_lt (max_lt hP.degree hQ.degree), ?_⟩
  intro j hj hj'
  rw [coeff_add, hP.gap _ hj hj', hQ.gap _ hj hj', zero_add]

lemma Band.smul {S : Type*} [SMulZeroClass S K[X]]
    (hP : Band p a P) (s : S) : Band p a (s • P) := by
  refine ⟨(natDegree_smul_le _ _).trans_lt hP.degree, ?_⟩
  intro j hj hj'
  rw [AddMonoidAlgebra.coeff_smul_apply, hP.gap _ hj hj', smul_zero]

/-- The block beginning at m of length a. -/
def piece (m a : ℕ) : K[X][Y] →ₗ[K[X]] K[X][Y] :=
  ∑ j ∈ range a, (monomial j).comp (lcoeff K[X] (m+j))

lemma piece_coeff (m a : ℕ) (P : K[X][Y]) (i : ℕ) :
    (piece m a P).coeff i = if i < a then P.coeff (m+i) else 0 := by
  simp [piece,LinearMap.sum_apply,coeff_monomial,Finsupp.single_apply]

lemma piece_degree (m : ℕ) (ha : 0 < a) (P : K[X][Y]) :
    (piece m a P).natDegree < a := by
  have h : (piece m a P).natDegree ≤ a-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [piece_coeff, ite_eq_right (by omega)]
  omega

lemma piece_xdeg (m a : ℕ) (P : K[X][Y]) : xdeg (piece m a P) ≤ xdeg P := by
  apply xdeg_le_iff.mpr
  intro j
  rw [piece_coeff]
  split
  · exact xdeg_le_iff.mp le_rfl _
  · simp

lemma Band.split (hP : Band p a P) (ha : a ≤ p) :
    P = Y^p * piece p a P + piece 0 a P := by
  ext j : 2
  rw [coeff_add, coeff_X_pow_mul', piece_coeff, piece_coeff, zero_add]
  by_cases hp : p ≤ j
  · rw [ite_eq_left hp, ite_eq_right (show ¬ j < a by omega), add_zero]
    by_cases hj : j-p < a
    · rw [ite_eq_left hj, Nat.add_sub_of_le hp]
    · rw [ite_eq_right hj, coeff_eq_zero_of_natDegree_lt (hP.degree.trans_le (by omega))]
  · rw [ite_eq_right hp,zero_add]
    split
    · rfl
    · exact hP.gap _ (by omega) (by omega)

lemma subst_eval (P : K[X][Y]) (p : ℕ) (x : K) :
    eval x (eval (X^p) P) = P.evalEval x (x^p) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [eval_add,eval_add,hP,hQ,evalEval_add]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_X_pow,eval_mul,eval_pow,
      eval_X_pow,evalEval_mul,evalEval_C,evalEval_pow,evalEval_X]

lemma subst_injective (hx : xdeg P < p) (he : eval (X^p) P = 0) : P = 0 := by
  have hp : 0 < p := (Nat.zero_le _).trans_lt hx
  have hb : blocks p (eval (X^p) P) = P := by
    have hcoeff (i : ℕ) : blocks p (P.coeff i) = C (P.coeff i) := by
      have hi := (xdeg_le_iff.mp (le_refl (xdeg P)) i).trans_lt hx
      have h0 : (blocks p (P.coeff i)).natDegree ≤ 0 := ydeg_blocks_le fun j hj =>
        Nat.le_zero.mpr (Nat.div_eq_of_lt
          ((le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans_lt hi))
      have h1 := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
      have h2 := blocks_eval p (P.coeff i)
      rw [h1,eval_C] at h2
      rw [h1,h2]
    rw [P.as_sum_range_C_mul_X_pow,eval_finsetSum,map_sum]
    apply sum_congr rfl
    intro i _
    rw [eval_mul,eval_C,eval_X_pow,← pow_mul,mul_comm,blocks_high_mul hp,hcoeff,mul_comm]
  rw [he,map_zero] at hb
  exact hb.symm

lemma subst_degree (p : ℕ) (hdeg : ∀ j ∈ P.support, (P.coeff j).natDegree + p*j ≤ n) :
    (eval (X^p) P).natDegree ≤ n := by
  rw [P.as_sum_support_C_mul_X_pow,eval_finsetSum]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  rw [eval_mul,eval_C,eval_X_pow,← pow_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow]
  exact hdeg j hj

lemma vanish_small [Fintype ι] {x : ι → K} (hx : Function.Injective x)
    (hp : xdeg P < p)
    (hdeg : xdeg P + p * P.natDegree < Fintype.card ι)
    (hv : ∀ i, P.evalEval (x i) (x i ^ p) = 0) : P = 0 := by
  apply subst_injective hp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    (fun i => (subst_eval _ _ _).trans (hv i)) ((subst_degree p ?_).trans_lt hdeg)
  intro j hj
  exact Nat.add_le_add (xdeg_le_iff.mp le_rfl _)
    (Nat.mul_le_mul_left p (le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)))

end PaleySquare

/-! Degree capacity and one univariate shift including a possible carry. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι : Type*} [Field K] {p a : ℕ} {P Q : K[X][Y]}

def top (p : ℕ) : K[X][Y] →ₗ[K] K[X] where
  toFun P := (swap P).coeff (p-1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def liftTop (p : ℕ) : K[X][Y] →ₗ[K] K[X][Y] where
  toFun P := (top p P).map C
  map_add' P Q := by simp
  map_smul' c P := by ext j : 2; simp [smul_eq_C_mul]

lemma top_coeff (p : ℕ) (P : K[X][Y]) (i : ℕ) :
    (top p P).coeff i = (P.coeff i).coeff (p-1) := swap_coeff_coeff _ _ _

lemma liftTop_coeff (p : ℕ) (P : K[X][Y]) (i : ℕ) :
    (liftTop p P).coeff i = C ((P.coeff i).coeff (p-1)) := by
  rw [← top_coeff]
  exact coeff_map _ _

def roll (p : ℕ) : K[X][Y] →ₗ[K] K[X][Y] where
  toFun P := (X : K[X]) • P + (Y - C (X^p)) * liftTop p P
  map_add' P Q := by simp only [smul_add,map_add,mul_add]; abel
  map_smul' c P := by
    rw [map_smul, smul_comm, mul_smul_comm, ← smul_add]
    rfl

lemma roll_apply (p : ℕ) (P : K[X][Y]) :
    roll p P = (X : K[X]) • P + (Y - C (X^p)) * liftTop p P := rfl

lemma liftTop_apply (p : ℕ) (P : K[X][Y]) : liftTop p P = (top p P).map C := rfl

lemma coeff_Y_mul_pos {i : ℕ} (hi : 0 < i) (P : K[X][Y]) :
    (Y * P).coeff i = P.coeff (i-1) := by
  cases i with
  | zero => omega
  | succ i => exact coeff_X_mul _ _

lemma roll_xdeg (hp : 0 < p) (hx : xdeg P < p) : xdeg (roll p P) < p := by
  have he : swap (roll p P) =
      Y * swap P + C X * C (top p P) - Y^p * C (top p P) := by
    rw [roll_apply,liftTop_apply,smul_eq_C_mul,map_add,map_mul,map_mul,map_sub,swap_X,swap_Y,
      map_pow C,map_pow,swap_X,swap_map_C,sub_mul,← add_sub_assoc]
  have hd : xdeg (roll p P) ≤ p-1 := by
    rw [xdeg,he]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have hi' : 0 < i := by omega
    rw [coeff_sub,coeff_add,← map_mul C,coeff_C,ite_eq_right (by omega),add_zero,
      coeff_Y_mul_pos hi',coeff_X_pow_mul',ite_eq_left (by omega),coeff_C]
    by_cases h : i = p
    · subst i
      simp [top]
    · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt, sub_zero]
      change xdeg P < _
      omega
  omega

def edges (p a : ℕ) : K[X][Y] →ₗ[K] K × K where
  toFun P := ((top p P).coeff (a-1), (top p P).coeff (p+a-1))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma Band.roll (ha : 0 < a) (hP : Band p a P) (he : edges p a P = 0) :
    Band p a (roll p P) := by
  have hb : Band p a (liftTop p P) := by
    refine ⟨?_,fun j hj hj' => by rw [liftTop_coeff,hP.gap j hj hj',coeff_zero,map_zero]⟩
    have h : (liftTop p P).natDegree ≤ P.natDegree := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [liftTop_coeff,coeff_eq_zero_of_natDegree_lt hi,coeff_zero,map_zero]
    exact h.trans_lt hP.degree
  have h0 : (top p P).coeff (a-1) = 0 := congrArg Prod.fst he
  have h1 : (top p P).coeff (p+a-1) = 0 := congrArg Prod.snd he
  have hY : Band p a (Y * liftTop p P) := by
    constructor
    · have hd : (Y * liftTop p P).natDegree ≤ p+a-1 := by
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro i hi
        rw [coeff_Y_mul_pos (by omega)]
        by_cases h : i=p+a
        · subst i
          rw [liftTop_coeff,← top_coeff,h1,map_zero]
        exact coeff_eq_zero_of_natDegree_lt (hb.degree.trans_le (by omega))
      omega
    · intro j hj hj'
      rw [coeff_Y_mul_pos (by omega)]
      by_cases h : j=a
      · subst j
        rw [liftTop_coeff,← top_coeff,h0,map_zero]
      exact hb.gap _ (by omega) (by omega)
  change Band p a ((X : K[X]) • P + (Y - C (X^p)) * liftTop p P)
  rw [sub_mul,← smul_eq_C_mul,sub_eq_add_neg,← neg_smul]
  exact (hP.smul X).add (hY.add (hb.smul _))

lemma roll_eval (p : ℕ) (z : K) (P : K[X][Y]) :
    (roll p P).evalEval z (z^p) = z * P.evalEval z (z^p) := by
  change ((X : K[X]) • P + (Y - C (X^p)) * liftTop p P).evalEval z (z^p) = _
  rw [smul_eq_C_mul,evalEval_add,evalEval_mul,evalEval_C,eval_X,
    evalEval_mul,evalEval_sub,evalEval_X,evalEval_C,eval_X_pow,sub_self,zero_mul,add_zero]

end PaleySquare

/-! Independent evaluation conditions at the end of a block. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι : Type*} [Field K] {p a : ℕ}
  {x : ι → K} {W : Submodule K K[X][Y]}

def samples (p a : ℕ) (W : Submodule K K[X][Y]) :
    W →ₗ[K] (((Fin a × Fin p) ⊕ Fin (p-(a+2))) → K) where
  toFun P := Sum.elim
    (fun i => (((P : K[X][Y]).coeff (p+i.1.val))).coeff i.2.val)
    (fun i => ((P : K[X][Y]).coeff (a-1)).coeff (a+2+i.val))
  map_add' P Q := by funext i; cases i <;> simp
  map_smul' c P := by funext i; cases i <;> simp

lemma capacity [Fintype ι] (ha : 0 < a)
    (hN : p*(a-1)+a+2 = Fintype.card ι)
    (hx : Function.Injective x)
    (hw : ∀ P ∈ W, xdeg P < p)
    (hb : ∀ P ∈ W, Band p a P)
    (hv : ∀ P ∈ W, ∀ i, P.evalEval (x i) (x i ^ p) = 0) :
    finrank K W ≤ a*p + (p-(a+2)) := by
  have hinj : Function.Injective (samples p a W) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro R hr
    obtain ⟨P,hP⟩ := R
    apply Subtype.ext
    change P = 0
    have hh := hw _ hP
    have ht := hb _ hP
    have hi (j : ℕ) : (P.coeff j).natDegree < p :=
      (xdeg_le_iff.mp (le_refl (xdeg P)) j).trans_lt hh
    have hzero (j : ℕ) (hj : a ≤ j) : P.coeff j = 0 := by
      by_cases h : j < p
      · exact ht.gap j hj h
      by_cases h' : j < p+a
      · ext k
        rw [coeff_zero]
        by_cases hk : k < p
        · have he := congrFun hr (.inl (⟨j-p,by omega⟩,⟨k,hk⟩))
          change (P.coeff (p+(j-p))).coeff k = 0 at he
          rwa [Nat.add_sub_of_le (by omega : p ≤ j)] at he
        exact coeff_eq_zero_of_natDegree_lt ((hi j).trans_le (by omega))
      exact coeff_eq_zero_of_natDegree_lt (ht.degree.trans_le (by omega))
    have hlow : (P.coeff (a-1)).natDegree ≤ a+1 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      by_cases hk' : k < p
      · have he := congrFun hr (.inr ⟨k-(a+2),by omega⟩)
        change (P.coeff (a-1)).coeff (a+2+(k-(a+2))) = 0 at he
        rwa [Nat.add_sub_of_le (by omega : a+2 ≤ k)] at he
      exact coeff_eq_zero_of_natDegree_lt ((hi _).trans_le (by omega))
    apply subst_injective hh
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
      (fun i => (subst_eval _ _ _).trans (hv _ hP i))
      ((subst_degree (n := p*(a-1)+a+1) p ?_).trans_lt (by omega))
    intro j hj
    have hj' : j < a := lt_of_not_ge (fun h =>
      Polynomial.mem_support_iff.mp hj (hzero j h))
    by_cases h : j = a-1
    · subst j
      omega
    have hmul := Nat.mul_le_mul_left p (show j+1 ≤ a-1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at hmul
    have := hi j
    omega
  have hl := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin] at hl

end PaleySquare

/-! The space of carries in a window of codimension at most one. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K : Type*} [Field K]

section
variable {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

lemma dim_cut (W : Submodule K A) [Module.Finite K W] (f : A →ₗ[K] B) :
    finrank K (W.map f) + finrank K (W ⊓ LinearMap.ker f : Submodule K A) = finrank K W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.comp W.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

lemma dim_map_drop {W W' : Submodule K A} [Module.Finite K W] [Module.Finite K W']
    (hle : W' ≤ W) (f : A →ₗ[K] B) :
    finrank K (W.map f) + finrank K W' ≤ finrank K (W'.map f) + finrank K W := by
  have h := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker f) hle)
  have := dim_cut W f
  have := dim_cut W' f
  omega

lemma dim_comap_drop (W : Submodule K A) [Module.Finite K W] (f : A →ₗ[K] B)
    (U : Submodule K B) [Module.Finite K U] :
    finrank K W + finrank K U =
      finrank K (W ⊓ U.comap f : Submodule K A) +
      finrank K (W.map f ⊔ U : Submodule K B) := by
  have h := dim_cut W f
  have h' := dim_cut (W ⊓ U.comap f) f
  have he : U.comap f ⊓ LinearMap.ker f = LinearMap.ker f := by
    apply inf_eq_right.mpr
    intro z hz
    rw [Submodule.mem_comap,LinearMap.mem_ker.mp hz]
    exact U.zero_mem
  rw [inf_assoc,he,← Submodule.map_inf_eq_map_inf_comap] at h'
  have := Submodule.finrank_sup_add_finrank_inf_eq (W.map f) U
  omega

end

variable {ι : Type*} [Fintype ι] {p a : ℕ}
  {x : ι → K} {W V : Submodule K K[X][Y]}

theorem carry_space [Module.Finite K W] (hp : 0 < p) (ha : 0 < a)
    (hN : p*(a-1)+a+2 = Fintype.card ι) (hx : Function.Injective x)
    (hw : ∀ P ∈ W, xdeg P < p)
    (hb : ∀ P ∈ W, Band p a P)
    (hv : ∀ P ∈ W, ∀ i, P.evalEval (x i) (x i ^ p) = 0)
    (hm : ∀ P ∈ W, P ∈ rowModule V)
    (hnear : a*p + (p-(a+2)) ≤ finrank K W + 1) :
    ∃ U : Submodule K K[X], Module.Finite K U ∧
      finrank K (W.map (top p)) ≤ finrank K U + 3 ∧
      (∀ D ∈ U, D.natDegree < p+a) ∧
      (∀ D ∈ U, (Y - C (X^p)) * D.map C ∈ rowModule V) := by
  let W₀ := W ⊓ LinearMap.ker (edges p a)
  let W₁ := W₀ ⊓ W.comap (roll p)
  have hdim : finrank K W ≤ finrank K W₀ + 2 := by
    have h := (W.map (edges p a)).finrank_le
    rw [Module.finrank_prod, Module.finrank_self] at h
    have := dim_cut W (edges p a)
    unfold W₀
    omega
  have he : finrank K (W₀.map (roll p) ⊔ W : Submodule K K[X][Y]) ≤ finrank K W + 1 := by
    refine (capacity (p := p) (a := a) ha hN hx ?_ ?_ ?_).trans hnear
    · intro P hP
      obtain ⟨_,⟨Q,hQ,rfl⟩,R,hR,rfl⟩ := Submodule.mem_sup.mp hP
      exact (xdeg_add_le _ _).trans_lt (max_lt (roll_xdeg hp (hw _ hQ.1)) (hw _ hR))
    · intro P hP
      obtain ⟨_,⟨Q,hQ,rfl⟩,R,hR,rfl⟩ := Submodule.mem_sup.mp hP
      exact ((hb _ hQ.1).roll ha hQ.2).add (hb _ hR)
    · intro P hP i
      obtain ⟨_,⟨Q,hQ,rfl⟩,R,hR,rfl⟩ := Submodule.mem_sup.mp hP
      rw [evalEval_add, roll_eval, hv _ hQ.1 i, hv _ hR i, mul_zero, add_zero]
  have hle : W₁ ≤ W := le_trans inf_le_left inf_le_left
  refine ⟨W₁.map (top p), inferInstance, ?_, ?_, ?_⟩
  · have hc := dim_comap_drop W₀ (roll p) W
    have := dim_map_drop hle (top p)
    change finrank K W₀ + _ = finrank K W₁ + _ at hc
    omega
  · rintro _ ⟨P,hP,rfl⟩
    refine lt_of_le_of_lt ?_ (hb _ (hle hP)).degree
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [top_coeff, coeff_eq_zero_of_natDegree_lt hi,coeff_zero]
  · rintro _ ⟨P,hP,rfl⟩
    have h := hm (roll p P) hP.2
    rw [roll_apply, liftTop_apply] at h
    exact ((rowModule V).add_mem_iff_right
      ((rowModule V).smul_mem (X : K[X]) (hm _ (hle hP)))).mp h

end PaleySquare

/-! A degree budget for adjoining rows with specified generic classes. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι κ : Type*} [Field K] {V W : Submodule K K[X][Y]} {p : ℕ}

def generic (V : Submodule K K[X][Y]) : Submodule (RatFunc K) (RatFunc K)[X] :=
  Submodule.span (RatFunc K) (ratRow '' (V : Set K[X][Y]))

instance generic_finite (V : Submodule K K[X][Y]) [Module.Finite K V] :
    Module.Finite (RatFunc K) (generic V) := by
  obtain ⟨s,hs⟩ := rowModule_fg V
  unfold rowModule at hs
  unfold generic
  rw [← same_rank_span hs]
  exact Module.Finite.span_of_finite _ (s.finite_toSet.image ratRow)

abbrev Fiber (V : Submodule K K[X][Y]) :=
  (RatFunc K)[X] ⧸ generic V

def proj (V : Submodule K K[X][Y]) : K[X][Y] →ₗ[K[X]] Fiber V :=
  ((generic V).mkQ.restrictScalars K[X]).comp ratLinear

lemma proj_mem {P : K[X][Y]} (hP : P ∈ rowModule V) : proj V P = 0 := by
  change (generic V).mkQ (ratRow P) = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ,generic,← ratSpan]
  exact Submodule.subset_span ⟨P,hP,rfl⟩

lemma rank_via_proj [Module.Finite K V] [Module.Finite K W] [Fintype ι]
    (d : ι → Fiber V)
    (h : ∀ P ∈ W, proj V P ∈ Submodule.span (RatFunc K) (Set.range d)) :
    rowRank W ≤ rowRank V + Fintype.card ι := by
  let f := (generic V).mkQ
  let L := Submodule.span (RatFunc K) (Set.range d)
  have : Module.Finite (RatFunc K) L :=
    Module.Finite.span_of_finite _ (Set.finite_range d)
  have hm : (generic W).map f ≤ L := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨P,hP,rfl⟩
    exact h P hP
  have he := dim_cut (generic W) f
  have hl := (Submodule.finrank_mono hm).trans (finrank_range_le_card d)
  have hk : LinearMap.ker f = generic V := Submodule.ker_mkQ _
  rw [hk] at he
  have hu := Submodule.finrank_mono
    (show generic W ⊓ generic V ≤ generic V from inf_le_right)
  change finrank (RatFunc K) (generic W) ≤ finrank (RatFunc K) (generic V) + _
  omega

lemma window_dim [Module.Finite K W] (hp : 0 < p) (hw : ∀ P ∈ W, xdeg P < p) :
    finrank K W ≤ p * rowRank W := by
  obtain ⟨_,_,_,_,_,h⟩ := reduced_rows W (M := p-1)
    (fun P hP => Nat.le_sub_one_of_lt (hw P hP))
  rw [Nat.sub_add_cancel hp] at h
  exact (Nat.le_add_right _ _).trans h

lemma adjoin_bound [Module.Finite K V] [Module.Finite K W] [Fintype ι] [Fintype κ]
    (hp : 0 < p) (hw : ∀ P ∈ W, xdeg P < p)
    (hm : ∀ P ∈ W, P ∈ rowModule V)
    (b : ι → K[X][Y]) (hb : ∀ i, xdeg (b i) < p)
    (hi : ∀ c : ι → K, (∑ i, c i • b i) ∈ W → ∀ i, c i = 0)
    (d : κ → Fiber V)
    (hd : ∀ i, proj V (b i) ∈ Submodule.span (RatFunc K) (Set.range d)) :
    finrank K W + Fintype.card ι ≤ p * (rowRank V + Fintype.card κ) := by
  let U := Submodule.span K (Set.range b)
  let L := Submodule.span (RatFunc K) (Set.range d)
  have : Module.Finite K U := Module.Finite.span_of_finite _ (Set.finite_range b)
  have hli : LinearIndependent K b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    exact hi c (by rw [hc]; exact W.zero_mem)
  have hdisj : Disjoint W U := by
    apply Submodule.disjoint_def.mpr
    intro P hP hU
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hU
    simp [hi c hP]
  have hsize := Submodule.finrank_sup_add_finrank_inf_eq W U
  have hcard : finrank K U = Fintype.card ι := finrank_span_eq_card hli
  rw [hdisj.eq_bot,finrank_bot,add_zero,hcard] at hsize
  have hle (P) (hP : P ∈ W ⊔ U) : xdeg P < p ∧ proj V P ∈ L := by
    obtain ⟨Q,hQ,R,hR,rfl⟩ := Submodule.mem_sup.mp hP
    clear hP
    have hr : xdeg R < p ∧ proj V R ∈ L := by
      change R ∈ Submodule.span K (Set.range b) at hR
      induction hR using Submodule.span_induction with
      | mem R h =>
        obtain ⟨i,rfl⟩ := h
        exact ⟨hb i,hd i⟩
      | zero => simp [xdeg,hp]
      | add R S _ _ hR hS =>
        rw [map_add]
        exact ⟨(xdeg_add_le _ _).trans_lt (max_lt hR.1 hS.1), L.add_mem hR.2 hS.2⟩
      | smul c R _ hR =>
        refine ⟨(xdeg_const_smul_le c _).trans_lt hR.1,?_⟩
        rw [← IsScalarTower.algebraMap_smul K[X] c R,map_smul]
        exact L.smul_of_tower_mem _ hR.2
    rw [map_add,proj_mem (hm _ hQ),zero_add]
    exact ⟨(xdeg_add_le _ _).trans_lt (max_lt (hw Q hQ) hr.1),hr.2⟩
  rw [← hsize]
  exact (window_dim hp (fun P hP => (hle P hP).1)).trans
    (Nat.mul_le_mul_left p (rank_via_proj d (fun P hP => (hle P hP).2)))

end PaleySquare

/-! Low degree representatives for the first powers of a constant row. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι : Type*} [Field K] {V W : Submodule K K[X][Y]} {U : Submodule K K[X]}
  {p n : ℕ} {D : K[X]}

def vecPoly (c : Fin n → K) : K[X] := ∑ i, C (c i) * X^i.val

lemma vecPoly_degree (hn : 0 < n) (c : Fin n → K) :
    (vecPoly c).natDegree < n := by
  have hd : (vecPoly c).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  omega

lemma vecPoly_zero {c : Fin n → K} (hc : vecPoly c = 0) (i) : c i = 0 := by
  have he := congrArg (fun P : K[X] => P.coeff i.val) hc
  dsimp only [vecPoly] at he
  rw [finsetSum_coeff, sum_eq_single i, coeff_C_mul, coeff_X_pow_self, mul_one,
    coeff_zero] at he
  · exact he
  · intro j _ hj
    have hne : i.val ≠ j.val := fun e => hj (Fin.ext e.symm)
    simp [coeff_C_mul, coeff_X_pow, hne]
  · simp

def layer (p j : ℕ) (D : K[X]) : K[X][Y] :=
  (X : K[X])^(j % p) • (X^(j/p)*D).map C

lemma layer_degree (hp : 0 < p) (j : ℕ) (D : K[X]) :
    xdeg (layer p j D) < p := by
  refine (xdeg_smul_le _ _).trans_lt ?_
  rw [natDegree_X_pow,xdeg,swap_map_C,natDegree_C,add_zero]
  exact Nat.mod_lt _ hp

lemma layer_eval (p j : ℕ) (D : K[X]) (z : K) :
    (layer p j D).evalEval z (z^p) = z^j * D.eval (z^p) := by
  rw [layer,smul_eq_C_mul,evalEval_mul,evalEval_C,eval_X_pow,evalEval_map_C,
    eval_mul,eval_X_pow,← pow_mul,← mul_assoc,← pow_add,Nat.mod_add_div]

lemma proj_smul (a : K[X]) (P : K[X][Y]) :
    proj V (a • P) = algebraMap K[X] (RatFunc K) a • proj V P := by
  change (generic V).mkQ (ratRow (a • P)) = _ • (generic V).mkQ (ratRow P)
  rw [← map_smul]
  congr 1
  simp only [smul_eq_C_mul, ratRow, Polynomial.map_mul, Polynomial.map_C]

lemma proj_next (hd : (Y - C (X^p)) * D.map C ∈ rowModule V) :
    proj V ((X*D).map C) = algebraMap K[X] (RatFunc K) (X^p) • proj V (D.map C) := by
  have h := proj_mem hd
  rw [sub_mul, ← smul_eq_C_mul,map_sub,proj_smul,sub_eq_zero] at h
  rw [Polynomial.map_mul,Polynomial.map_X]
  exact h

lemma layer_proj (hm : ∀ B ∈ U, (Y - C (X^p)) * B.map C ∈ rowModule V)
    (j : ℕ) (h : ∀ i < j/p, X^i * D ∈ U) :
    proj V (layer p j D) = algebraMap K[X] (RatFunc K) (X^j) • proj V (D.map C) := by
  have aux (k : ℕ) (hk : k ≤ j/p) :
      proj V ((X^k*D).map C) = algebraMap K[X] (RatFunc K) (X^(p*k)) • proj V (D.map C) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,proj_next (hm _ (h k hk)),ih (by omega),
        smul_smul,← map_mul,← pow_add,Nat.mul_succ,Nat.add_comm p]
  rw [layer,proj_smul,aux _ le_rfl,smul_smul,← map_mul,← pow_add,Nat.mod_add_div]

lemma layer_chain [Fintype ι] [Module.Finite K V] [Module.Finite K W] {x : ι → K}
    (hp : 0 < p) (hx : Function.Injective x)
    (hy : Function.Injective fun i => x i ^ p)
    (hw : ∀ P ∈ W, xdeg P < p)
    (hv : ∀ P ∈ W, ∀ i, P.evalEval (x i) (x i ^ p) = 0)
    (hm : ∀ P ∈ W, P ∈ rowModule V)
    (hu : ∀ B ∈ U, (Y - C (X^p)) * B.map C ∈ rowModule V)
    (hd : D ∈ U) (htd : X*D ∈ U) (hne : D ≠ 0)
    (hcard : D.natDegree + 3*p ≤ Fintype.card ι) :
    finrank K W + 3*p ≤ p * (rowRank V + 1) := by
  classical
  let b := fun i : Fin (3*p) => layer p i.val D
  let d := fun _ : Fin 1 => proj V (D.map C)
  have hi : ∀ c : Fin (3*p) → K, (∑ i, c i • b i) ∈ W → ∀ i, c i = 0 := by
    intro c hc
    apply vecPoly_zero
    let S := univ.filter fun i => D.eval (x i ^ p) = 0
    have hs : S.card ≤ D.natDegree := by
      by_contra! h'
      apply hne
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero D (hy.comp (f := fun i : S => i.val)
        Subtype.val_injective) ?_ (by simpa using h')
      exact fun i => (mem_filter.mp i.property).2
    let G := univ \ S
    have hg : 3*p ≤ G.card := by
      rw [show G = univ \ S from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
      omega
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (vecPoly c)
      (hx.comp (f := fun i : G => i.val) Subtype.val_injective) ?_
      ((vecPoly_degree (by omega) _).trans_le (by simpa using hg))
    intro i
    have he := hv _ hc i.val
    have hne' : D.eval (x i.val ^ p) ≠ 0 := fun h =>
      (mem_sdiff.mp i.property).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    apply (mul_eq_zero.mp (show (vecPoly c).eval (x i.val) * D.eval (x i.val^p) = 0 from ?_)).resolve_right hne'
    rw [vecPoly,eval_finsetSum,sum_mul]
    rw [evalEval_finsetSum] at he
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro j _
    rw [eval_mul,eval_C,eval_X_pow,evalEval_smul]
    simp [b,layer_eval,mul_assoc]
  have hD : ∀ i, proj V (b i) ∈ Submodule.span (RatFunc K) (Set.range d) := by
    intro i
    have hstep : ∀ j < i.val/p, X^j*D ∈ U := by
      have hj : i.val/p < 3 := (Nat.div_lt_iff_lt_mul hp).mpr i.isLt
      intro j h
      have : j ≤ 1 := by omega
      interval_cases j <;> simp [hd,htd]
    rw [show b i = layer p i.val D by rfl, layer_proj hu _ hstep]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)
  simpa only [Fintype.card_fin] using
    adjoin_bound hp hw hm b (fun i => layer_degree hp _ _) hi d hD

end PaleySquare

/-! Two independent classes would require four further blocks. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι : Type*} [Field K] {V W : Submodule K K[X][Y]} {U : Submodule K K[X]}
  {p : ℕ}

lemma layer_pair [Module.Finite K V] [Module.Finite K W] [Fintype ι]
    (hp : 0 < p) (hw : ∀ P ∈ W, xdeg P < p)
    (hm : ∀ P ∈ W, P ∈ rowModule V)
    (hu : ∀ B ∈ U, (Y - C (X^p)) * B.map C ∈ rowModule V)
    (D : ι → K[X]) (hd : ∀ i, D i ∈ U)
    (hli : LinearIndependent (RatFunc K) (fun i => proj V ((D i).map C))) :
    finrank K W + Fintype.card ι * (2*p) ≤ p * (rowRank V + Fintype.card ι) := by
  let b := fun i : ι × Fin (2*p) => layer p i.2.val (D i.1)
  let d := fun i => proj V ((D i).map C)
  let φ := algebraMap K[X] (RatFunc K)
  have hproj (i : ι × Fin (2*p)) : proj V (b i) = φ (X^i.2.val) • d i.1 := by
    apply layer_proj hu
    intro j hj
    have hk : i.2.val/p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr i.2.isLt
    rw [show j = 0 by omega,pow_zero,one_mul]
    exact hd i.1
  have hi : ∀ c : ι × Fin (2*p) → K, (∑ i, c i • b i) ∈ W → ∀ i, c i = 0 := by
    intro c hc
    let A := fun i => vecPoly (fun j => c (i,j))
    have h : ∑ i, φ (A i) • d i = 0 := by
      have he := proj_mem (hm _ hc)
      rw [Fintype.sum_prod_type,map_sum] at he
      refine Eq.trans ?_ he
      apply sum_congr rfl
      intro i _
      dsimp only [A,vecPoly]
      rw [map_sum, sum_smul,map_sum]
      apply sum_congr rfl
      intro j _
      rw [← IsScalarTower.algebraMap_smul K[X] (c (i,j)) (b (i,j)),
        proj_smul,hproj,map_mul,smul_smul]
      rfl
    intro i
    have he := Fintype.linearIndependent_iff.mp hli (fun j => φ (A j)) h i.1
    have hA : A i.1 = 0 :=
      IsFractionRing.injective K[X] (RatFunc K) (he.trans (map_zero φ).symm)
    exact vecPoly_zero hA i.2
  have hD : ∀ i, proj V (b i) ∈ Submodule.span (RatFunc K) (Set.range d) := by
    intro i
    rw [hproj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    adjoin_bound hp hw hm b (fun i => layer_degree hp _ _) hi d hD

lemma one_direction [Module.Finite K V] [Module.Finite K W]
    (hp : 0 < p) (hw : ∀ P ∈ W, xdeg P < p)
    (hm : ∀ P ∈ W, P ∈ rowModule V)
    (hu : ∀ B ∈ U, (Y - C (X^p)) * B.map C ∈ rowModule V)
    (hsize : p * (rowRank V + 2) < finrank K W + 4*p) :
    ∃ d : Fin 1 → Fiber V, ∀ D ∈ U,
      proj V (D.map C) ∈ Submodule.span (RatFunc K) (Set.range d) := by
  by_cases hz : ∀ D ∈ U, proj V (D.map C) = 0
  · exact ⟨0,fun D hd => hz D hd ▸ Submodule.zero_mem _⟩
  push Not at hz
  obtain ⟨B,hB,hne⟩ := hz
  let d := fun _ : Fin 1 => proj V (B.map C)
  refine ⟨d,?_⟩
  intro D hD
  by_contra h
  have hli : LinearIndependent (RatFunc K)
      (fun i : Fin 2 => proj V ((![D,B] i).map C)) := by
    apply linearIndependent_fin2.mpr
    refine ⟨hne,?_⟩
    intro a he
    exact h (he ▸ Submodule.smul_mem _ a (Submodule.subset_span ⟨0,rfl⟩))
  have hpair : ∀ i, ![D,B] i ∈ U := by intro i; fin_cases i <;> first | exact hD | exact hB
  have he := layer_pair hp hw hm hu ![D,B] hpair hli
  rw [Fintype.card_fin, ← Nat.mul_assoc] at he
  exact hsize.not_ge he

end PaleySquare

/-! The carry space and its translate have trivial intersection and
together need at most one new rational direction. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι : Type*} [Field K] {V W : Submodule K K[X][Y]} {U : Submodule K K[X]}
  {p a : ℕ} {x : ι → K}

def flat : K[X] →ₗ[K] K[X][Y] where
  toFun D := D.map C
  map_add' _ _ := by simp
  map_smul' _ _ := by ext j : 2; simp [smul_eq_C_mul]

lemma flat_apply (D : K[X]) : flat D = D.map C := rfl

lemma flat_injective : Function.Injective (flat (K := K)) :=
  Polynomial.map_injective C C_injective

lemma direction_count [Module.Finite K V] [Module.Finite K U]
    (hu : ∀ B ∈ U, (Y - C (X^p)) * B.map C ∈ rowModule V)
    (hdisj : ∀ D ∈ U, X*D ∈ U → D = 0)
    (d : Fin 1 → Fiber V)
    (hd : ∀ D ∈ U, proj V (D.map C) ∈ Submodule.span (RatFunc K) (Set.range d)) :
    2 * finrank K U ≤ rowRank V + 1 := by
  let g := LinearMap.mulLeft K (X : K[X])
  have hg : Function.Injective g := fun _ _ h => mul_left_cancel₀ X_ne_zero h
  let S := U ⊔ U.map g
  have hU : Disjoint U (U.map g) := by
    apply Submodule.disjoint_def.mpr
    rintro _ h ⟨D,hD,rfl⟩
    rw [hdisj D hD h,map_zero]
  have he : 2 * finrank K U = finrank K (S.map flat) := by
    rw [← (Submodule.equivMapOfInjective flat flat_injective S).finrank_eq,two_mul]
    have h := Submodule.finrank_sup_add_finrank_inf_eq U (U.map g)
    rw [hU.eq_bot,finrank_bot,add_zero,← (Submodule.equivMapOfInjective g hg U).finrank_eq] at h
    exact h.symm
  have hdg : ∀ P ∈ S.map flat, xdeg P < 1 := by
    rintro _ ⟨D,_,rfl⟩
    exact Nat.lt_one_iff.mpr (xdeg_zero_iff.mpr ⟨D,rfl⟩)
  have hs : ∀ P ∈ S.map flat, proj V P ∈ Submodule.span (RatFunc K) (Set.range d) := by
    rintro _ ⟨D,hD,rfl⟩
    obtain ⟨B,hB,_,⟨A,hA,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hD
    have hg' : g A = X*A := rfl
    rw [flat_apply,hg',Polynomial.map_add,map_add,proj_next (hu _ hA)]
    exact Submodule.add_mem _ (hd B hB) (Submodule.smul_mem _ _ (hd A hA))
  rw [he]
  have h := window_dim (by decide : 0 < 1) hdg
  rw [one_mul] at h
  simpa only [Fintype.card_fin] using h.trans (rank_via_proj d hs)

theorem carry_bound [Fintype ι] [Module.Finite K V] [Module.Finite K W]
    (hp : 0 < p) (ha : 0 < a)
    (hN : p*(a-1)+a+2 = Fintype.card ι) (hx : Function.Injective x)
    (hy : Function.Injective fun i => x i ^ p)
    (hw : ∀ P ∈ W, xdeg P < p)
    (hb : ∀ P ∈ W, Band p a P)
    (hv : ∀ P ∈ W, ∀ i, P.evalEval (x i) (x i ^ p) = 0)
    (hm : ∀ P ∈ W, P ∈ rowModule V)
    (hnear : a*p + (p-(a+2)) ≤ finrank K W + 1)
    (hsize : p * (rowRank V + 2) < finrank K W + 4*p)
    (hcard : p+a-1 + 3*p ≤ Fintype.card ι) :
    2 * finrank K (W.map (top p)) ≤ rowRank V + 7 := by
  obtain ⟨U,hU,hd,hdeg,hu⟩ := carry_space hp ha hN hx hw hb hv hm hnear
  have hdisj (D : K[X]) (hD : D ∈ U) (hT : X*D ∈ U) : D = 0 := by
    by_contra hne
    have hd' := hdeg D hD
    have h := layer_chain hp hx hy hw hv hm hu hD hT hne (by omega)
    rw [Nat.mul_add] at h hsize
    omega
  obtain ⟨d,hdir⟩ := one_direction hp hw hm hu hsize
  have := direction_count hu hdisj d hdir
  omega

end PaleySquare

/-! The total number of reduced rows in the square parameter is a or a+1. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι : Type*} [Field K] {V : Submodule K K[X][Y]} {p a r : ℕ}
  {x : ι → K} {b : Fin r → K[X][Y]}

lemma window_total (hp : 0 < p) (hb : LinearIndependent K (leadX ∘ b))
    (hs : Submodule.span K[X] (Set.range b) = rowModule V)
    (hd : ∀ i, xdeg (b i) < p) :
    finrank K (boundedRows (rowModule V) (p-1)) + (∑ i, xdeg (b i)) = p*r := by
  rw [finrank_boundedRows hb hs, ← sum_add_distrib]
  have he (i) : p-1+1 - xdeg (b i) + xdeg (b i) = p := by
    have := hd i
    omega
  simp [he,Nat.mul_comm]

lemma top_rank (hp : 0 < p) (hb : LinearIndependent K (leadX ∘ b))
    (hs : Submodule.span K[X] (Set.range b) = rowModule V)
    (hd : ∀ i, xdeg (b i) < p) :
    r ≤ finrank K ((boundedRows (rowModule V) (p-1)).map (top p)) := by
  let W := boundedRows (rowModule V) (p-1)
  have hf : Module.Finite K W := by
    rw [show W = _ from boundedRows_eq_span hb hs (p-1)]
    exact Module.Finite.span_of_finite K (Set.finite_range _)
  have hle : Submodule.span K (Set.range (leadX ∘ b)) ≤ W.map (top p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨h1,h2⟩ := xdeg_align 1 (b i) (p-1) (fun _ => by have := hd i; omega)
    rw [one_smul] at h2
    exact ⟨_,⟨Submodule.smul_mem _ _ (row_mem hs i),h1⟩,h2⟩
  simpa only [finrank_span_eq_card hb,Fintype.card_fin] using Submodule.finrank_mono hle

lemma rank_count (ha : 6 ≤ a) (hp : 2*a=p+1) {r w : ℕ}
    (hlo : a*a + p*r ≤ (a+1)*r+w)
    (hhi : w ≤ a*p + (p-(a+2))) (hr : a+2 ≤ r) :
    r=a+2 ∧ a*p + (p-(a+2)) ≤ w+1 ∧ p*(r+2) < w+4*p := by
  have h : r ≤ a+2 := by
    by_contra! h
    have hr' : a+3 ≤ r := by omega
    nlinarith [Nat.mul_le_mul_left (a-2) hr',show a-2+2=a by omega,
      show p-(a+2)+(a+2)=p by omega]
  have hr' : r=a+2 := by omega
  subst r
  have := show p-(a+2)+(a+2)=p by omega
  refine ⟨rfl,?_,?_⟩ <;> nlinarith

lemma size_estimate (ha : 6 ≤ a) (hp : 2*a=p+1) :
    p+a-1 + 3*p ≤ p*(a-1)+a+2 := by
  have hm := Nat.mul_le_mul_left p (show 5 ≤ a-1 by omega)
  omega

variable [Fintype ι]

lemma band_no_constant (ha : 6 ≤ a) (hp : 2*a=p+1)
    (hN : p*(a-1)+a+2 = Fintype.card ι)
    (hy : Function.Injective fun i => x i ^ p)
    (hb : ∀ P ∈ rowModule V, Band p a P)
    (hv : ∀ P ∈ rowModule V, ∀ i, P.evalEval (x i) (x i ^ p) = 0)
    (P : K[X][Y]) (hP : P ∈ rowModule V) (hz : xdeg P = 0) : P = 0 := by
  obtain ⟨D,rfl⟩ := xdeg_zero_iff.mp hz
  have hd := (hb _ hP).degree
  rw [natDegree_map_eq_of_injective C_injective] at hd
  have hs := size_estimate ha hp
  have hD : D = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero D hy ?_ (by omega)
    intro i
    have h := hv _ hP i
    rwa [evalEval_map_C] at h
  simp [hD]

theorem square_rank [Module.Finite K V] (ha : 6 ≤ a) (hp : 2*a=p+1)
    (hN : p*(a-1)+a+2 = Fintype.card ι) (hx : Function.Injective x)
    (hy : Function.Injective fun i => x i ^ p)
    (hD : a*a ≤ finrank K V) (hdeg : ∀ P ∈ V, xdeg P ≤ a)
    (hb : ∀ P ∈ rowModule V, Band p a P)
    (hv : ∀ P ∈ rowModule V, ∀ i, P.evalEval (x i) (x i ^ p) = 0) :
    a ≤ rowRank V ∧ rowRank V ≤ a+1 := by
  have ha0 : 0 < a := by omega
  have hp0 : 0 < p := by omega
  have hlo := degree_bound V hdeg (band_no_constant ha hp hN hy hb hv)
  refine ⟨Nat.le_of_mul_le_mul_left (hD.trans hlo) ha0,?_⟩
  by_contra! hr
  obtain ⟨b,_,hli,hs,hbdeg,hh⟩ := reduced_rows V hdeg
  have hlt (i) : xdeg (b i) < p := (hbdeg i).trans_lt (by omega)
  let W := boundedRows (rowModule V) (p-1)
  have hw : Module.Finite K W := by
    rw [show W = _ from boundedRows_eq_span hli hs (p-1)]
    exact Module.Finite.span_of_finite K (Set.finite_range _)
  have hx' (P) (hP : P ∈ W) : xdeg P < p := hP.2.trans_lt (by omega)
  have hm (P) (hP : P ∈ W) : P ∈ rowModule V := hP.1
  have hb' (P) (hP : P ∈ W) := hb _ (hm _ hP)
  have hv' (P) (hP : P ∈ W) := hv _ (hm _ hP)
  have htot : a*a+p*rowRank V ≤ (a+1)*rowRank V+finrank K W := by
    rw [← window_total hp0 hli hs hlt]
    unfold W
    omega
  have hhi := capacity ha0 hN hx hx' hb' hv'
  obtain ⟨he,hnear,hsize⟩ := rank_count ha hp htot hhi hr
  have hc := carry_bound hp0 ha0 hN hx hy hx' hb' hv' hm hnear hsize
    ((size_estimate ha hp).trans_eq hN)
  have htop := top_rank hp0 hli hs hlt
  unfold W at hc
  omega

end PaleySquare
