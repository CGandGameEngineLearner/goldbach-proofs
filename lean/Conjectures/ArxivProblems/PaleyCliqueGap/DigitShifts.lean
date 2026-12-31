import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.DigitPairs

/-! Independent counts at consecutive digit boundaries. -/

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate PaleyRows Finset Module

variable {K : Type*} [Field K]

def uniMulX (k : ℕ) : K[X] →ₗ[K] K[X] where
  toFun P := X^k * P
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

def unishifts (V : Submodule K K[X]) (m : ℕ) : Submodule K K[X] :=
  ⨆ i : Fin (m+1), V.map (uniMulX i.val)

def window (V : Submodule K K[X]) (b m : ℕ) : Submodule K K[X][Y] :=
  shifts (V.map (blocks b)) m

instance finite_window (V : Submodule K K[X]) [Module.Finite K V] (b m : ℕ) :
    Module.Finite K (window V b m) := by
  unfold window
  infer_instance

def fits (V : Submodule K K[X]) (b m : ℕ) : Prop :=
  ∀ P ∈ V, ∀ i ∈ P.support, i % b + m < b

variable {V : Submodule K K[X]} {b c m n : ℕ}

lemma window_eq_map (h : fits V b m) :
    window V b m = (unishifts V m).map (blocks b) := by
  rw [window, shifts, unishifts, Submodule.map_iSup]
  apply iSup_congr
  intro i
  ext Q
  constructor
  · rintro ⟨_, ⟨P,hP,rfl⟩,rfl⟩
    refine ⟨uniMulX i.val P, ⟨P,hP,rfl⟩, blocks_shift ?_⟩
    intro t ht
    have := h P hP t ht
    omega
  · rintro ⟨_, ⟨P,hP,rfl⟩,rfl⟩
    refine ⟨blocks b P, ⟨P,hP,rfl⟩, (blocks_shift ?_).symm⟩
    intro t ht
    have := h P hP t ht
    omega

lemma window_finrank (h : fits V b m) :
    finrank K (window V b m) = finrank K (unishifts V m) := by
  rw [window_eq_map h]
  exact (Submodule.equivMapOfInjective (blocks b)
    (blocks_injective b) (unishifts V m)).finrank_eq.symm

lemma nested_shifts (W : Submodule K K[X][Y]) (m n : ℕ) :
    shifts (shifts W m) n ≤ shifts W (m+n) := by
  apply iSup_le
  intro i
  rw [shifts, Submodule.map_iSup]
  apply iSup_le
  intro j
  rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
  rw [mulX_apply, mulX_apply, smul_smul, ← pow_add]
  exact mem_shifts hP (show i.val+j.val ≤ m+n by omega)

/-- The same shifted relations, written at the next block size, retain
all dimensions gained before the current block closes. -/
theorem window_growth [Module.Finite K V]
    (h : fits V b (m+n)) (h' : fits V c (m+n)) :
    finrank K (window V b m) + n * rowRank (window V b m) ≤
      finrank K (window V c (m+n)) := by
  rw [window_finrank h', ← window_finrank h]
  exact (shift_growth (window V b m) n).trans
    (Submodule.finrank_mono (nested_shifts (V.map (blocks b)) m n))

end PaleyShift

/-! Shift budgets and degree control at successive prime-power block lengths. -/

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate PaleyRows PaleyDigits Finset Module

variable {K : Type*} [Field K]

def budget (p j : ℕ) : ℕ := (p^(j-1)-3)/2
def bound (p j : ℕ) : ℕ := (p^j+1)/2 + budget p j
def spare (p j : ℕ) : ℕ := p^j-1-bound p j
def cap (b : ℕ) : ℕ := b + (b-1)/2

def stage (V : Submodule K K[X]) (p j : ℕ) : Submodule K K[X][Y] :=
  window V (p^j) (budget p j)

instance finite_stage (V : Submodule K K[X]) [Module.Finite K V] (p j : ℕ) :
    Module.Finite K (stage V p j) := by
  unfold stage
  infer_instance

def Supported (V : Submodule K K[X]) (p e d : ℕ) : Prop :=
  ∀ P ∈ V, ∀ i ∈ P.support, i ∈ J p d ∨ ∃ k ∈ J p d, i = k + p^e

variable {p e j d : ℕ} [Fact p.Prime] {V : Submodule K K[X]}

@[simp] lemma budget_one (p : ℕ) : budget p 1 = 0 := by simp [budget]

@[simp] lemma bound_one (p : ℕ) : bound p 1 = (p+1)/2 := by simp [bound]

omit [Fact p.Prime] in
lemma bound_lt (hp : 3 ≤ p) (hj : 1 ≤ j) : bound p j < p^j := by
  have hq : 3 ≤ p^j := hp.trans (Nat.le_self_pow (by omega) _)
  have hk : p^(j-1) ≤ p^j := Nat.pow_le_pow_right (by omega) (by omega)
  unfold bound budget
  omega

lemma bound_succ (hp : 3 ≤ p) (hj : 1 ≤ j) :
    bound p (j+1) + 1 = (p+1)/2 * p^j := by
  have hq : 3 ≤ p^j := hp.trans (Nat.le_self_pow (by omega) _)
  have ht : 2*((p+1)/2)=p+1 := by
    have := twice_half hp 1
    rw [pow_one] at this
    omega
  have h1 : 2*((p^(j+1)+1)/2)=p^(j+1)+1 := by
    have := twice_half hp (j+1)
    omega
  have h2 : 2*budget p (j+1)+3=p^j := by
    have := twice_half hp j
    unfold budget
    rw [Nat.add_sub_cancel]
    omega
  unfold bound
  rw [pow_succ'] at h1 ⊢
  nlinarith [congrArg (· * p^j) ht]

lemma budget_step (hp : 3 ≤ p) (hj : 1 ≤ j) :
    budget p (j+1) = budget p j + spare p j := by
  have hq : 3 ≤ p^j := hp.trans (Nat.le_self_pow (by omega) _)
  have h := bound_lt hp hj
  have hh := twice_half hp j
  unfold spare bound at *
  unfold budget at *
  rw [Nat.add_sub_cancel]
  omega

lemma slot_bounds (hp : 3 ≤ p) (hd : 2*d=p^e+1) (hj : 1 ≤ j) (hje : j ≤ e)
    {i : ℕ} (hi : i ∈ J p d ∨ ∃ k ∈ J p d, i = k + p^e) :
    i % p^j ≤ (p^j+1)/2 ∧ i / p^j ≤ cap (p^(e-j)) := by
  have hq : 3 ≤ p^j := hp.trans (Nat.le_self_pow (by omega) _)
  have low {t : ℕ} (ht : t ∈ J p d) : t % p^j ≤ (p^j+1)/2 := by
    have h := J_mod_pow_le ht j
    rwa [d_split hp hd hj hje, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show (p^j+1)/2 < p^j by omega)] at h
  unfold cap
  rcases hi with h|⟨k,hk,rfl⟩
  · exact ⟨low h,(J_le (J_high hp hd h hj hje)).trans (Nat.le_add_left _ _)⟩
  · rw [show p^e = p^j * p^(e-j) by rw [← pow_add, Nat.add_sub_of_le hje],
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega)]
    exact ⟨low hk, by have := J_le (J_high hp hd hk hj hje); omega⟩

lemma fits_of_budget (hp : 3 ≤ p) (hd : 2*d=p^e+1) (hV : Supported V p e d)
    (hj : 1 ≤ j) (hje : j ≤ e) {m : ℕ} (hm : (p^j+1)/2+m < p^j) :
    fits V (p^j) m := by
  intro P hP i hi
  have := (slot_bounds hp hd hj hje (hV P hP i hi)).1
  omega

theorem stage_growth [Module.Finite K V] (hp : 3 ≤ p)
    (hd : 2*d=p^e+1) (hV : Supported V p e d) (hj : 1 ≤ j) (hje : j < e) :
    finrank K (stage V p j) + spare p j * rowRank (stage V p j) ≤
      finrank K (stage V p (j+1)) := by
  unfold stage
  rw [budget_step hp hj]
  apply window_growth
  · apply fits_of_budget hp hd hV hj hje.le
    have h := bound_lt hp hj
    unfold spare bound at *
    omega
  · rw [← budget_step hp hj]
    exact fits_of_budget hp hd hV (by omega) hje (bound_lt hp (by omega))

end PaleyShift

/-! Every row of a stage vanishes on the marks. A constant in the inner
variable would then have too many distinct roots in the outer variable. -/

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate PaleyRows PaleyDigits Finset Module

variable {K ι : Type*} [Field K] {b m n : ℕ}

lemma shifts_xdeg {W : Submodule K K[X][Y]} (h : ∀ R ∈ W, xdeg R ≤ n)
    {P : K[X][Y]} (hP : P ∈ shifts W m) : xdeg P ≤ n+m := by
  refine Submodule.iSup_induction (motive := fun R => xdeg R ≤ n+m) _ hP ?_ ?_ ?_
  · rintro i _ ⟨R,hR,rfl⟩
    rw [mulX_apply, smul_eq_C_mul, xdeg, map_mul, map_pow C, map_pow, swap_X]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have hv := h R hR
    unfold xdeg at hv
    omega
  · simp [xdeg]
  · intro R S hR hS
    rw [xdeg, map_add]
    exact natDegree_add_le _ _ |>.trans (max_le hR hS)

lemma rowModule_shifts (W : Submodule K K[X][Y]) (m : ℕ) :
    rowModule (shifts W m) = rowModule W := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro P hP
    change P ∈ shifts W m at hP
    refine Submodule.iSup_induction (motive := fun R => R ∈ rowModule W) _ hP ?_ (Submodule.zero_mem _) ?_
    · rintro i _ ⟨R,hR,rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span hR)
    · exact fun _ _ => Submodule.add_mem _
  · apply Submodule.span_le.mpr
    intro P hP
    have hm := mem_shifts (show P ∈ W from hP) (Nat.zero_le m)
    rw [mulX_zero, LinearMap.id_apply] at hm
    exact Submodule.subset_span hm

lemma rowModule_blocks {V : Submodule K K[X]} {x : ι → K}
    (hV : ∀ P ∈ V, ∀ i, P.eval (x i) = 0)
    (hb : ∀ P ∈ V, ∀ t ∈ P.support, t / b ≤ n)
    {P : K[X][Y]} (hP : P ∈ rowModule (V.map (blocks b))) :
    P.natDegree ≤ n ∧ ∀ i, eval (x i) (eval (X^b) P) = 0 := by
  induction hP using Submodule.span_induction with
  | mem R hR =>
    obtain ⟨Q,hQ,rfl⟩ := hR
    exact ⟨ydeg_blocks_le (hb Q hQ), by rw [blocks_eval]; exact hV Q hQ⟩
  | zero => simp
  | add R S _ _ hR hS =>
    exact ⟨(natDegree_add_le R S).trans (max_le hR.1 hS.1), by simp [hR.2,hS.2]⟩
  | smul a R _ hR =>
    exact ⟨(natDegree_smul_le a R).trans hR.1, by simp [smul_eq_C_mul,hR.2]⟩

lemma no_constant [Fintype ι] {x : ι → K}
    (hx : Function.Injective (fun i => x i ^ b))
    {P : K[X][Y]} (hP : P.natDegree < Fintype.card ι)
    (hv : ∀ i, eval (x i) (eval (X^b) P) = 0) (h0 : xdeg P = 0) : P = 0 := by
  let g := (swap P).coeff 0
  have he : P = g.map C := by
    rw [← swap_C, ← swap_symm]
    exact (swap.symm_apply_apply P).symm.trans
      (congrArg swap.symm (eq_C_of_natDegree_eq_zero h0))
  rw [he, natDegree_map_eq_of_injective C_injective] at hP
  have hg : g = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero g hx ?_ hP
    intro i
    have h := hv i
    rw [he, eval_map] at h
    change eval (x i) (g.comp (X^b)) = 0 at h
    rwa [eval_comp, eval_X_pow] at h
  rw [he,hg,Polynomial.map_zero]

variable {p e j d : ℕ} [Fact p.Prime] {V : Submodule K K[X]}

lemma stage_xdeg (hp : 3 ≤ p) (hd : 2*d=p^e+1) (hV : Supported V p e d)
    (hj : 1 ≤ j) (hje : j ≤ e) : ∀ P ∈ stage V p j, xdeg P ≤ bound p j := by
  intro P hP
  refine shifts_xdeg ?_ hP
  rintro _ ⟨Q,hQ,rfl⟩
  exact xdeg_blocks_le fun i hi => (slot_bounds hp hd hj hje (hV Q hQ i hi)).1

lemma stage_row {x : ι → K}
    (hp : 3 ≤ p) (hd : 2*d=p^e+1) (hV : Supported V p e d)
    (hv : ∀ P ∈ V, ∀ i, P.eval (x i) = 0)
    (hj : 1 ≤ j) (hje : j ≤ e) {P : K[X][Y]} (hP : P ∈ rowModule (stage V p j)) :
    P.natDegree ≤ cap (p^(e-j)) ∧ ∀ i, eval (x i) (eval (X^(p^j)) P) = 0 := by
  rw [stage, window, rowModule_shifts] at hP
  exact rowModule_blocks hv
    (fun Q hQ t ht => (slot_bounds hp hd hj hje (hV Q hQ t ht)).2) hP

lemma stage_no_constant [Fintype ι] {x : ι → K}
    (hp : 3 ≤ p) (hd : 2*d=p^e+1) (hV : Supported V p e d)
    (hv : ∀ P ∈ V, ∀ i, P.eval (x i) = 0)
    (hj : 1 ≤ j) (hje : j ≤ e) (hx : Function.Injective (fun i => x i ^ (p^j)))
    (hN : d < Fintype.card ι) : ∀ P ∈ rowModule (stage V p j), xdeg P = 0 → P = 0 := by
  intro P hP
  obtain ⟨hm,hv'⟩ := stage_row hp hd hV hv hj hje hP
  have hq : 3 * p^(e-j) ≤ p^e := by
    have h := Nat.mul_le_mul_right (p^(e-j))
      (hp.trans (Nat.le_self_pow (show j ≠ 0 by omega) p))
    rwa [← pow_add, Nat.add_sub_of_le hje] at h
  refine no_constant hx (hm.trans_lt ?_) hv'
  unfold cap
  omega

end PaleyShift

/-! Encoding a pair of digit-supported columns in one univariate polynomial. -/

noncomputable section

namespace PaleyShift

open Polynomial PaleyRows PaleyDigits Finset Module

variable {K ι κ : Type*} [Field K] {A B : κ → K[X]} {p e d q : ℕ}

def pairs (q : ℕ) (A B : κ → K[X]) : Submodule K K[X] :=
  Submodule.span K (Set.range fun i => X^q * A i - B i)

instance finite_pairs [Fintype κ] (q : ℕ) (A B : κ → K[X]) :
    Module.Finite K (pairs q A B) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

lemma pairs_supported (hA : ∀ i, (A i).support ⊆ J p d)
    (hB : ∀ i, (B i).support ⊆ J p d) :
    Supported (pairs (p^e) A B) p e d := by
  intro P hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a,rfl⟩ := hP
    intro i hi
    dsimp only at hi
    rw [sub_eq_add_neg] at hi
    rcases mem_union.mp (support_add hi) with h|h
    · rw [Polynomial.mem_support_iff, coeff_X_pow_mul'] at h
      split at h
      · exact Or.inr ⟨i-p^e, hA a (Polynomial.mem_support_iff.mpr h), by omega⟩
      · contradiction
    · rw [support_neg] at h
      exact Or.inl (hB a h)
  | zero => simp
  | add R S _ _ hR hS =>
    intro i hi
    exact (mem_union.mp (support_add hi)).elim (hR i) (hS i)
  | smul a R _ hR =>
    intro i hi
    exact hR i (support_smul a R hi)

lemma pairs_vanish {x : ι → K}
    (h : ∀ a i, (B a).eval (x i) = (x i)^q * (A a).eval (x i)) :
    ∀ P ∈ pairs q A B, ∀ i, P.eval (x i) = 0 := by
  intro P hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a,rfl⟩ := hP
    simp [h]
  | zero => simp
  | add R S _ _ hR hS => simp [hR,hS]
  | smul a R _ hR => simp [eval_smul,hR]

lemma pairs_finrank [Fintype κ] (hd : d < q) (hB : ∀ i, (B i).support ⊆ J p d)
    (hl : LinearIndependent K A) :
    finrank K (pairs q A B) = Fintype.card κ := by
  refine finrank_span_eq_card ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.mp hl c
  ext k
  have hB0 (i : κ) : (B i).coeff (k+q) = 0 := by
    by_contra hz
    have := J_le (hB i (Polynomial.mem_support_iff.mpr hz))
    omega
  have he := congrArg (fun P : K[X] => P.coeff (k+q)) hc
  simpa only [finsetSum_coeff,smul_eq_C_mul,coeff_C_mul,coeff_sub,coeff_X_pow_mul,hB0,
    sub_zero,coeff_zero] using he

lemma stage_first (V : Submodule K K[X]) (p : ℕ) :
    finrank K (stage V p 1) = finrank K V := by
  rw [stage, window, budget_one, shifts_zero]
  exact (Submodule.equivMapOfInjective (blocks _) (blocks_injective _) V).finrank_eq.symm

end PaleyShift

/-! The rank excess at the last digit. Shift through the final block and
discard as many low coefficients as there are distinct marks. A polynomial
in the kernel then has too many roots. -/

noncomputable section

namespace PaleyShift

open Polynomial PaleyDigits PaleyRows Finset Module

variable {K ι α : Type*} [Field K] {V : Submodule K K[X]}
  {p e d q L m : ℕ}

/-- Keep the top of the lower interval and selected upper coefficients. -/
def retainCoeffs (W : Submodule K K[X]) (L N : ℕ) (select : α → ℕ) :
    W →ₗ[K] ((Fin (L-N) ⊕ α) → K) where
  toFun P := Sum.elim (fun i => (P : K[X]).coeff (N+i.val))
    (fun i => (P : K[X]).coeff (select i))
  map_add' P Q := by funext i; cases i <;> simp
  map_smul' a P := by funext i; cases i <;> simp

lemma rank_samples [Fintype ι] [Fintype α] {x : ι → K}
    (hx : Function.Injective x) (hN : Fintype.card ι ≤ L)
    (hs : ∀ P ∈ V, ∀ i ∈ P.support, i < L ∨ q ≤ i ∧ i < q+L)
    (hv : ∀ P ∈ V, ∀ i, P.eval (x i) = 0)
    (select : α → ℕ) (hselect : ∀ P ∈ V, (∀ a, P.coeff (select a) = 0) →
      ∀ k, q ≤ k → k < q+L → P.coeff k = 0) :
    Fintype.card ι + finrank K V ≤ L + Fintype.card α := by
  let N := Fintype.card ι
  let f := retainCoeffs V L N select
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro P hp
    apply Subtype.ext
    change (P : K[X]) = 0
    by_contra hne
    let k := (P : K[X]).natDegree
    have hk : k ∈ (P : K[X]).support := natDegree_mem_support_of_ne_zero hne
    have hkn : N ≤ k := by
      by_contra! hlt
      exact hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        hx (hv _ P.property) hlt)
    apply Polynomial.mem_support_iff.mp hk
    rcases hs _ P.property k hk with hlow|⟨hlo,hhi⟩
    · have he := congrFun hp (.inl ⟨k-N,by omega⟩)
      change (P : K[X]).coeff (N+(k-N)) = 0 at he
      rwa [Nat.add_sub_of_le hkn] at he
    · exact hselect _ P.property (fun a => congrFun hp (.inr a)) k hlo hhi
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at h
  unfold N at h
  omega

lemma unishifts_supported (hV : Supported V p e d)
    (hm : d+m < L) (P : K[X]) (hP : P ∈ unishifts V m) :
    ∀ i ∈ P.support, i < L ∨ p^e ≤ i ∧ i < p^e+L := by
  refine Submodule.iSup_induction (motive := fun R =>
    ∀ i ∈ R.support, i < L ∨ p^e ≤ i ∧ i < p^e+L) _ hP ?_ ?_ ?_
  · rintro j _ ⟨R,hR,rfl⟩ i hi
    change i ∈ (X^j.val * R).support at hi
    rw [Polynomial.mem_support_iff, coeff_X_pow_mul'] at hi
    split at hi
    · rcases hV R hR _ (Polynomial.mem_support_iff.mpr hi) with h|⟨k,hk,he⟩
      · have := J_le h
        omega
      · have := J_le hk
        omega
    · contradiction
  · simp
  · intro R S hR hS i hi
    exact (mem_union.mp (support_add hi)).elim (hR i) (hS i)

lemma unishifts_vanish {x : ι → K} (hv : ∀ P ∈ V, ∀ i, P.eval (x i) = 0)
    (P : K[X]) (hP : P ∈ unishifts V m) : ∀ i, P.eval (x i) = 0 := by
  refine Submodule.iSup_induction (motive := fun R => ∀ i, R.eval (x i) = 0)
    _ hP ?_ ?_ ?_
  · rintro j _ ⟨R,hR,rfl⟩ i
    change eval (x i) (X^j.val * R) = 0
    rw [eval_mul, hv _ hR i, mul_zero]
  · simp
  · intro R S hR hS i
    rw [eval_add, hR i, hS i, zero_add]

lemma rank_excess_samples [Fintype ι] [Fintype α] [Fact p.Prime] [Module.Finite K V]
    {x : ι → K} (hp : 3 ≤ p) (he : 2 ≤ e) (hd : 2*d=p^e+1)
    (hV : Supported V p e d) (hv : ∀ P ∈ V, ∀ i, P.eval (x i) = 0)
    (hx : Function.Injective x) (hN : Fintype.card ι ≤ (p+1)/2 * p^(e-1))
    (select : α → ℕ) (hselect : ∀ P ∈ unishifts V (budget p e),
      (∀ a, P.coeff (select a) = 0) →
      ∀ k, p^e ≤ k → k < p^e+(p+1)/2 * p^(e-1) → P.coeff k = 0) :
    Fintype.card ι + finrank K (stage V p (e-1)) +
      spare p (e-1)*rowRank (stage V p (e-1)) ≤ (p+1)/2*p^(e-1) + Fintype.card α := by
  have hg := stage_growth (j := e-1) hp hd hV (by omega) (by omega)
  have heq : e-1+1=e := by omega
  have hlast : finrank K (stage V p e) = finrank K (unishifts V (budget p e)) :=
    window_finrank (fits_of_budget hp hd hV (by omega : 1 ≤ e) le_rfl
      (bound_lt hp (by omega)))
  rw [heq, hlast] at hg
  have hbound := bound_succ (j := e-1) hp (by omega)
  rw [heq, bound] at hbound
  have hm : d + budget p e < (p+1)/2 * p^(e-1) := by omega
  have hcount := rank_samples hx hN (unishifts_supported hV hm)
    (unishifts_vanish hv) select hselect
  rw [Nat.add_assoc]
  exact (Nat.add_le_add le_rfl hg).trans hcount

theorem rank_excess [Fintype ι] [Fact p.Prime] [Module.Finite K V] {x : ι → K}
    (hp : 3 ≤ p) (he : 2 ≤ e) (hd : 2*d=p^e+1)
    (hV : Supported V p e d) (hv : ∀ P ∈ V, ∀ i, P.eval (x i) = 0)
    (hx : Function.Injective x) (hN : Fintype.card ι ≤ (p+1)/2 * p^(e-1)) :
    Fintype.card ι + finrank K (stage V p (e-1)) +
      spare p (e-1)*rowRank (stage V p (e-1)) ≤ 2*((p+1)/2)*p^(e-1) := by
  let select := fun i : Fin ((p+1)/2*p^(e-1)) => p^e+i.val
  rw [Nat.mul_assoc, two_mul]
  refine (rank_excess_samples hp he hd hV hv hx hN select ?_).trans ?_
  · intro P _ hs k hlo hhi
    have h := hs ⟨k-p^e,by omega⟩
    change P.coeff (p^e+(k-p^e)) = 0 at h
    rwa [Nat.add_sub_of_le hlo] at h
  · rw [Fintype.card_fin]

theorem rank_excess_omit [Fintype ι] [Fact p.Prime] [Module.Finite K V] {x : ι → K}
    (hp : 3 ≤ p) (he : 2 ≤ e) (hd : 2*d=p^e+1)
    (hV : Supported V p e d) (hv : ∀ P ∈ V, ∀ i, P.eval (x i) = 0)
    (hx : Function.Injective x) (hN : Fintype.card ι ≤ (p+1)/2 * p^(e-1))
    (homit : ∃ j : Fin ((p+1)/2), ∀ P ∈ unishifts V (budget p e),
      (∀ i : Fin ((p+1)/2), i ≠ j → ∀ r : Fin (p^(e-1)),
        P.coeff (r.val + p^(e-1)*(p+i.val)) = 0) →
      ∀ r : Fin (p^(e-1)), P.coeff (r.val + p^(e-1)*(p+j.val)) = 0) :
    Fintype.card ι + finrank K (stage V p (e-1)) +
      spare p (e-1)*rowRank (stage V p (e-1)) ≤ (((p+1)/2-1)+(p+1)/2)*p^(e-1) := by
  obtain ⟨j,hj⟩ := homit
  let select := fun a : (univ.erase j) × Fin (p^(e-1)) =>
    a.2.val + p^(e-1)*(p+a.1.val.val)
  refine (rank_excess_samples hp he hd hV hv hx hN select ?_).trans ?_
  · intro P hP hs k hlo hhi
    have hnot (i : Fin ((p+1)/2)) (hi : i ≠ j) (r : Fin (p^(e-1))) :
        P.coeff (r.val + p^(e-1)*(p+i.val)) = 0 :=
      hs (⟨i,mem_erase.mpr ⟨hi,mem_univ i⟩⟩,r)
    have hg (i : Fin ((p+1)/2)) (r : Fin (p^(e-1))) :
        P.coeff (r.val + p^(e-1)*(p+i.val)) = 0 := by
      by_cases hi : i = j
      · subst i
        exact hj P hP hnot r
      · exact hnot i hi r
    let Q := p^(e-1)
    have hq : 0 < Q := pow_pos (by omega) _
    have hdiv : (k-p^e)/Q < (p+1)/2 := by
      rw [Nat.div_lt_iff_lt_mul hq]
      unfold Q
      omega
    have h := hg ⟨_,hdiv⟩ ⟨_,Nat.mod_lt (k-p^e) hq⟩
    change P.coeff ((k-p^e) % Q + Q*(p+(k-p^e)/Q)) = 0 at h
    have hpow : Q*p = p^e := by
      rw [show Q = p^(e-1) by rfl, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
    rw [Nat.mul_add, hpow, add_left_comm, Nat.mod_add_div, Nat.add_sub_of_le hlo] at h
    exact h
  · rw [Fintype.card_prod, Fintype.card_coe, card_erase_of_mem (mem_univ j), card_univ,
      Fintype.card_fin, Fintype.card_fin, Nat.add_mul, Nat.add_comm]

end PaleyShift

/-! Numeric consequences of the dimension inequalities for shifted rows. -/

namespace PaleyShift

open PaleyDigits

/-- D and R record the dimension over K and rank over K(X), respectively. -/
structure Ladder (p e : ℕ) (D R : ℕ → ℕ) : Prop where
  first : ((p+1)/2)^e ≤ D 1
  rank : ∀ j, 1 ≤ j → j ≤ e → D j ≤ bound p j * R j
  grow : ∀ j, 1 ≤ j → j < e → D j + spare p j * R j ≤ D (j+1)

namespace Ladder

variable {p e j : ℕ} {D R : ℕ → ℕ}

lemma first_rank (hp : 3 ≤ p) (he : 1 ≤ e) (L : Ladder p e D R) :
    ((p+1)/2)^(e-1) ≤ R 1 := by
  have hr := L.first.trans (L.rank 1 le_rfl he)
  rw [bound_one, show e=e-1+1 by omega, pow_succ'] at hr
  exact Nat.le_of_mul_le_mul_left hr (by omega)

lemma second (hp : 3 ≤ p) (he : 2 ≤ e) (L : Ladder p e D R) :
    (p-1) * ((p+1)/2)^(e-1) ≤ D 2 := by
  have hθ := L.first
  have hpow : ((p+1)/2)^e = (p+1)/2 * ((p+1)/2)^(e-1) := by
    nth_rw 1 [show e=e-1+1 by omega]
    rw [pow_succ']
  rw [hpow] at hθ
  have hsp : p-1 = (p+1)/2 + spare p 1 := by
    rw [spare,bound_one,pow_one]
    omega
  rw [hsp, Nat.add_mul]
  exact (Nat.add_le_add hθ (Nat.mul_le_mul_left _ (L.first_rank hp (by omega)))).trans
    (L.grow 1 le_rfl he)

variable [Fact p.Prime]

lemma ratio (hp : 3 ≤ p) (L : Ladder p e D R) (hj : 2 ≤ j) (hje : j < e) :
    p * D j ≤ (p+1)/2 * D (j+1) := by
  let t := (p+1)/2
  have ht : t ≤ p := by unfold t; omega
  have hm : bound p j + 1 = t * p^(j-1) := by
    have h := bound_succ hp (show 1 ≤ j-1 by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hs : bound p j + spare p j + 1 = p^j := by
    have := bound_lt hp (show 1 ≤ j by omega)
    unfold spare
    omega
  have hpw : p^j = p * p^(j-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hs' : (p-t) * bound p j ≤ t * spare p j := by
    rw [Nat.sub_mul]
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith only [ht, congrArg (p * ·) hm, congrArg (t * ·) hs, congrArg (t * ·) hpw]
  have h := Nat.mul_le_mul_left (p-t) (L.rank j (by omega) hje.le)
  rw [← Nat.mul_assoc] at h
  have h' := h.trans (Nat.mul_le_mul_right (R j) hs')
  have hg := Nat.mul_le_mul_left t (L.grow j (by omega) hje)
  calc
    p * D j = t * D j + (p-t) * D j := by rw [← Nat.add_mul, Nat.add_sub_of_le ht]
    _ ≤ t * D j + t * spare p j * R j := Nat.add_le_add_left h' _
    _ ≤ t * D (j+1) := by rwa [Nat.mul_add, ← Nat.mul_assoc] at hg

/-- Transport a scaled bound over any number of digit boundaries. -/
lemma propagate (hp : 3 ≤ p) (L : Ladder p e D R) {a b n : ℕ}
    (hj : 2 ≤ j) (hje : j+n ≤ e) (hstart : b*((p+1)/2)^n ≤ a*D j) :
    b*p^n ≤ a*D (j+n) := by
  induction n generalizing j b with
  | zero => simpa using hstart
  | succ n ih =>
    have hnext : (b*p)*((p+1)/2)^n ≤ a*D (j+1) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (p+1)/2 by omega)
      calc
        _ = p * (b*((p+1)/2)^(n+1)) := by ring
        _ ≤ p * (a*D j) := Nat.mul_le_mul_left _ hstart
        _ = a * (p*D j) := by ring
        _ ≤ a * ((p+1)/2 * D (j+1)) := Nat.mul_le_mul_left _
          (L.ratio hp hj (by omega))
        _ = _ := by ring
    rw [show j+n.succ = j+1+n by omega, pow_succ', ← Nat.mul_assoc]
    exact ih (by omega) (by omega) hnext

lemma main_bound (hp : 3 ≤ p) (L : Ladder p e D R)
    (hj : 2 ≤ j) (hje : j ≤ e) :
    (p-1) * ((p+1)/2)^(e+1-j) * p^(j-2) ≤ D j := by
  conv_rhs => rw [← one_mul (D j), ← Nat.add_sub_of_le hj]
  apply L.propagate hp (by omega) (by omega)
  rw [Nat.mul_assoc, ← pow_add, show e+1-j+(j-2) = e-1 by omega, one_mul]
  exact L.second hp (by omega)

end Ladder
end PaleyShift

/-! Exact early increments at the three smallest odd primes. -/

namespace PaleyShift

open PaleyDigits

variable {p e a n : ℕ} {D R : ℕ → ℕ}

lemma bound_add [Fact p.Prime] (hp : 3 ≤ p) (ha : 1 ≤ a) (n : ℕ) :
    bound p (n+a+1) + 1 = ((p+1)/2 * p^a) * p^n := by
  rw [bound_succ hp (by omega), pow_add]
  ring

lemma spare_add [Fact p.Prime] (hp : 3 ≤ p) (ha : 1 ≤ a) (n : ℕ) :
    spare p (n+a+1) = ((p-(p+1)/2) * p^a) * p^n := by
  have h := bound_add hp ha n
  rw [spare, ← Nat.sub_add_eq, Nat.add_comm 1, h, pow_succ', pow_add, Nat.sub_mul, Nat.sub_mul]
  congr 1
  ring

namespace Ladder

lemma ternary_six (L : Ladder 3 (n+6) D R) (h1 : 5*2^(n+4) ≤ D 1) :
    308*3^n ≤ D (n+5) := by
  have h2 := L.grow 1 le_rfl (by omega)
  have hr := L.rank 2 (by decide) (by omega)
  have h3 := L.grow 2 (by decide) (by omega)
  rw [pow_add] at h1
  norm_num [spare,bound,budget] at h1 h2 hr h3
  have h : 128*3^n ≤ 1*D (3+n) := by
    apply L.propagate (by decide) (by decide) (by omega)
    norm_num
    omega
  rw [Nat.add_comm 3,one_mul] at h
  have hp : 3 ≤ 3 := le_rfl
  have hb := bound_add hp (show 1 ≤ 2 by decide) n
  have hs := spare_add hp (show 1 ≤ 2 by decide) n
  norm_num [Nat.add_assoc] at hb hs
  have h8 : 8 ≤ R (n+3) := by
    by_contra! hlo
    have := (L.rank (n+3) (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (show R (n+3) ≤ 7 by omega))
    omega
  have h4 := (Nat.add_le_add h
    (Nat.mul_le_mul_left (spare 3 (n+3)) h8)).trans (L.grow (n+3) (by omega) (by omega))
  norm_num [Nat.add_assoc] at h4
  have hb' := bound_add hp (show 1 ≤ 3 by decide) n
  have hs' := spare_add hp (show 1 ≤ 3 by decide) n
  norm_num [Nat.add_assoc] at hb' hs'
  have h4r : 4 ≤ R (n+4) := by
    by_contra! hlo
    have := (L.rank (n+4) (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (show R (n+4) ≤ 3 by omega))
    omega
  have h5 := (Nat.add_le_add h4
    (Nat.mul_le_mul_left (spare 3 (n+4)) h4r)).trans (L.grow (n+4) (by omega) (by omega))
  norm_num [Nat.add_assoc] at h5
  omega

lemma ternary_five (L : Ladder 3 5 D R) (h1 : 40 ≤ D 1) : 100 ≤ D 4 := by
  have h2 := L.grow 1 le_rfl (by decide)
  have hr := L.rank 2 (by decide) (by decide)
  have h3 := L.grow 2 (by decide) (by decide)
  have hr' := L.rank 3 (by decide) (by decide)
  have h4 := L.grow 3 (by decide) (by decide)
  norm_num [spare,bound,budget] at h2 hr h3 hr' h4
  omega

lemma seven_four (L : Ladder 7 (n+4) D R) : 682*7^n ≤ D (n+3) := by
  have h2 := L.second (by decide) (by omega)
  have hr := L.rank 2 (by decide) (by omega)
  have h3 := L.grow 2 (by decide) (by omega)
  rw [show n+4-1=n+3 by omega,pow_add] at h2
  norm_num [spare,bound,budget] at h2 hr h3
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h : 682*7^n ≤ 1*D (3+n) := by
    apply L.propagate (by decide) (by decide) (by omega)
    norm_num
    omega
  rwa [Nat.add_comm 3,one_mul] at h

lemma five_six (L : Ladder 5 (n+6) D R) : 2792*5^n ≤ D (n+4) := by
  have h2 := L.second (by decide) (by omega)
  have hr := L.rank 2 (by decide) (by omega)
  have h3 := L.grow 2 (by decide) (by omega)
  have hr' := L.rank 3 (by decide) (by omega)
  have h4 := L.grow 3 (by decide) (by omega)
  rw [show n+6-1=n+5 by omega,pow_add] at h2
  norm_num [spare,bound,budget] at h2 hr h3 hr' h4
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : 2792*5^n ≤ 1*D (4+n) := by
    apply L.propagate (by decide) (by decide) (by omega)
    norm_num
    omega
  rwa [Nat.add_comm 4,one_mul] at h

end Ladder
end PaleyShift

/-! Height and rank consequences at the last digit. -/

namespace PaleyShift

/-- L is the number of allowed powers of X. H₀ bounds the height if the
rank is exactly t. Each further unit of rank adds at most L to this bound. -/
structure GoodBound (t Q N D L H₀ : ℕ) : Prop where
  theta : 2 ≤ t
  half : (2*t-1)*Q < 2*N
  width : L ≤ Q
  count : L*t ≤ D+H₀
  gap : H₀ < L
  small : 3*H₀ ≤ Q
  rank : H₀ + 2*L + (t-2)*Q < N
  pencil : t*(H₀+L) < N
  strict : H₀+L < Q

namespace GoodBound

variable {t Q N D L H₀ r s H : ℕ}

lemma full (B : GoodBound t Q N D L H₀) (hr : D ≤ L*r) : t ≤ r := by
  by_contra! hn
  have h := (Nat.mul_le_mul_left L (show r+1 ≤ t by omega)).trans B.count
  rw [Nat.mul_add, Nat.mul_one] at h
  have := B.gap
  omega

lemma no_omission (B : GoodBound t Q N D L H₀) (hL : s + L = Q)
    (hr : t ≤ r) : (t-1+t)*Q < N + D + s*r := by
  have ht : t-1+t=2*t-1 := by have := B.theta; omega
  have hq : (t-1+t)*Q+Q = 2*t*Q := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, ht, Nat.sub_add_cancel (by have := B.theta; omega)]
  have hs : Q*t ≤ D+H₀+s*r := by
    rw [← hL, Nat.add_comm s, Nat.add_mul]
    exact Nat.add_le_add B.count (Nat.mul_le_mul_left _ hr)
  have hhalf := B.half
  rw [← ht] at hhalf
  rw [Nat.mul_assoc, Nat.mul_comm t Q] at hq
  have := B.small
  omega

lemma rank_le (B : GoodBound t Q N D L H₀) (hL : s + L = Q)
    (hr : N+D+s*r ≤ 2*t*Q) : r ≤ t+1 := by
  by_contra! hn
  have hlo := Nat.mul_le_mul_left s (show t+2 ≤ r by omega)
  have hq := congrArg (· * t) hL
  rw [Nat.add_mul,Nat.mul_comm Q] at hq
  rw [Nat.mul_add] at hlo
  have ht : (t-2)*Q + 2*Q = t*Q := by
    rw [← Nat.add_mul, Nat.sub_add_cancel B.theta]
  rw [Nat.mul_assoc] at hr
  have := B.rank
  have := B.count
  omega

lemma zero_height (B : GoodBound t Q N D L H₀) (hh : D+H ≤ L*t) : H ≤ H₀ := by
  have := hh.trans B.count
  omega

lemma one_height (B : GoodBound t Q N D L H₀) (hh : D+H ≤ L*(t+1)) :
    t*H < N ∧ H < Q := by
  rw [Nat.mul_add, Nat.mul_one] at hh
  have hm : H ≤ H₀+L := by have := B.count; omega
  exact ⟨(Nat.mul_le_mul_left _ hm).trans_lt B.pencil, hm.trans_lt B.strict⟩

end GoodBound
end PaleyShift

/-! Height budgets for prime powers with base at least eleven. -/

namespace PaleyShift

open PaleyDigits

variable {p t z N D n : ℕ}

lemma large_constants (hp : 11 ≤ p) (ht : 2*t = p+1) :
    3*t*t ≤ p*p ∧ t < p ∧ t*t+t*p < p*p ∧
    2*(t*t+2*t*p + (t-2)*(p*p)) < p^3 ∧ 2*t*(t*t+t*p) < p^3 := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 6 ≤ t by omega)
  have hp' : p = 11+2*u := by omega
  rw [show t-2 = 4+u by omega, hu, hp']
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith [Nat.zero_le (u^3), Nat.zero_le (u^2)]

lemma large_good (hp : 11 ≤ p) (ht : 2*t = p+1) (hz : 0 < z)
    (hN : p^3*z < 2*N) (hD : (p-1)*t^2*z ≤ D) :
    GoodBound t (p^2*z) N D (t*p*z) (t^2*z) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := large_constants hp ht
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show 2*t-1=p by omega, ← Nat.mul_assoc,
      show p*p^2=p^3 by ring]
    exact hN
  · rw [sq]
    exact Nat.mul_le_mul_right z (Nat.mul_le_mul_right p hb.le)
  · have h : t*p*z*t = (p-1)*t^2*z+t^2*z := by
      rw [← Nat.add_mul, ← Nat.succ_mul, show (p-1).succ=p by omega]
      ring
    exact h.trans_le (Nat.add_le_add_right hD _)
  · rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hb (by omega)) hz
  · rw [sq, sq, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ha
  · have h := (Nat.mul_lt_mul_of_pos_right hd hz).trans hN
    nlinarith only [h]
  · have h := (Nat.mul_lt_mul_of_pos_right he hz).trans hN
    nlinarith only [h]
  · rw [sq,sq, ← Nat.add_mul]
    exact Nat.mul_lt_mul_of_pos_right hc hz

lemma Ladder.large [Fact p.Prime] {D R : ℕ → ℕ} (hp : 11 ≤ p)
    (L : Ladder p (n+3) D R) (hN : p^(n+3) < 2*N) :
    GoodBound ((p+1)/2) (p^(n+2)) N (D (n+2)) (bound p (n+2)+1)
      (((p+1)/2)^2 * p^n) := by
  have hp' : 3 ≤ p := by omega
  have ht : 2*((p+1)/2) = p+1 := by
    have := twice_half hp' 1
    rw [pow_one] at this
    omega
  rw [bound_add hp' (show 1≤1 by decide) n, pow_one, pow_add, Nat.mul_comm (p^n) (p^2)]
  rw [pow_add, Nat.mul_comm] at hN
  apply large_good hp ht (by positivity) hN
  simpa only [show n+3+1-(n+2)=2 by omega, Nat.add_sub_cancel] using
    L.main_bound hp' (show 2 ≤ n+2 by omega) (by omega)

end PaleyShift

/-! Last-digit budgets at the three smallest odd primes. -/

namespace PaleyShift.Ladder

variable {n N : ℕ} {D R : ℕ → ℕ}

lemma good_3_6 (L : Ladder 3 (n+6) D R) (hN : 3^(n+6) < 2*N)
    (h1 : 5*2^(n+4) ≤ D 1) :
    GoodBound 2 (3^(n+5)) N (D (n+5)) (bound 3 (n+5)+1)
      (16*3^n) := by
  have hp : 3 ≤ 3 := by decide
  have hz : 0 < 3^n := by positivity
  have hb := bound_add hp (show 1 ≤ 4 by decide) n
  have hD := L.ternary_six h1
  rw [pow_add] at hN ⊢
  rw [hb]
  norm_num at hN ⊢
  constructor <;> omega

lemma good_7_4 (L : Ladder 7 (n+4) D R) (hN : 7^(n+4) < 2*N) :
    GoodBound 4 (7^(n+3)) N (D (n+3)) (bound 7 (n+3)+1)
      (102*7^n) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp : 3 ≤ 7 := by decide
  have hz : 0 < 7^n := by positivity
  have hb := bound_add hp (show 1 ≤ 2 by decide) n
  have hD := L.seven_four
  rw [pow_add] at hN ⊢
  rw [hb]
  norm_num at hN ⊢
  constructor <;> omega

lemma good_5_4 (L : Ladder 5 (n+4) D R) (hN : 5^(n+4) < 2*N)
    (h9 : 9 ≤ R (n+2)) :
    GoodBound 3 (5^(n+3)) N (D (n+3)) (bound 5 (n+3)+1)
      (27*5^n) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp : 3 ≤ 5 := by decide
  have hz : 0 < 5^n := by positivity
  have hb := bound_add hp (show 1 ≤ 2 by decide) n
  have hm := L.main_bound hp (show 2 ≤ n+2 by omega) (by omega)
  rw [show n+4+1-(n+2)=3 by omega,Nat.add_sub_cancel] at hm
  have hd := (Nat.add_le_add hm (Nat.mul_le_mul_left (spare 5 (n+2)) h9)).trans
    (L.grow (n+2) (by omega) (by omega))
  rw [spare_add hp (show 1 ≤ 1 by decide) n] at hd
  norm_num [Nat.add_assoc] at hd
  rw [pow_add] at hN ⊢
  rw [hb]
  norm_num at hN ⊢
  constructor <;> omega

lemma good_3_3 (L : Ladder 3 3 D R) (hN : 17 ≤ N)
    (h1 : 10 ≤ D 1) :
    GoodBound 2 9 N (D 2) (bound 3 2+1) 2 := by
  have h2 := L.grow 1 le_rfl (by decide)
  norm_num [spare,bound,budget] at h2
  norm_num [bound,budget]
  constructor <;> omega

lemma good_3_4 (L : Ladder 3 4 D R) (hN : 43 ≤ N)
    (h1 : 20 ≤ D 1) (hr : 5 ≤ R 2) :
    GoodBound 2 27 N (D 3) (bound 3 3+1) 1 := by
  have h3 := L.grow 2 (by decide) (by decide)
  norm_num [spare,bound,budget] at h3
  have h2 := L.grow 1 le_rfl (by decide)
  norm_num [spare,bound,budget] at h2
  norm_num [bound,budget]
  constructor <;> omega

lemma good_3_5 (L : Ladder 3 5 D R) (hN : 125 ≤ N)
    (h1 : 40 ≤ D 1) :
    GoodBound 2 81 N (D 4) (bound 3 4+1) 8 := by
  have hD := L.ternary_five h1
  norm_num [bound,budget]
  constructor <;> omega

lemma good_7_3 (L : Ladder 7 3 D R) (hN : 175 ≤ N)
    (hr : 17 ≤ R 1) :
    GoodBound 4 49 N (D 2) (bound 7 2+1) 14 := by
  have h1 := L.first
  norm_num at h1
  have h2 := L.grow 1 le_rfl (by decide)
  norm_num [spare,bound,budget] at h2
  norm_num [bound,budget]
  constructor <;> omega

/-- In rank eight a penultimate relation of low height is unavoidable.
The mixed factor estimate rules out this rank. -/
lemma five_rank (L : Ladder 5 (n+5) D R) (hN : 5^(n+5) < 2*N)
    (hinter : R (n+3) = 8 → N + 37 * D (n+3) ≤
      37 * ((bound 5 (n+3)+1)*R (n+3))) : 9 ≤ R (n+3) := by
  have aux : 8 ≤ R (n+3) := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hm := L.main_bound (by decide) (show 2 ≤ n+3 by omega) (by omega)
    rw [show n+5+1-(n+3)=3 by omega,show n+3-2=n+1 by omega,pow_succ] at hm
    by_contra! hlo
    have hb := bound_add (show 3 ≤ 5 by decide) (show 1 ≤ 2 by decide) n
    have hr := (L.rank (n+3) (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (show R (n+3) ≤ 7 by omega))
    norm_num [Nat.add_assoc] at hm hb
    omega
  by_contra! hlo
  have h8 : R (n+3) = 8 := by omega
  have h := hinter h8
  rw [h8] at h
  cases n with
  | zero =>
    have h2 := L.second (by decide) (by decide)
    have hr := L.rank 2 (by decide) (by decide)
    have h3 := L.grow 2 (by decide) (by decide)
    norm_num [spare,bound,budget] at h2 hr h3 h hN
    omega
  | succ n =>
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hd : 2792*5^n ≤ D (n+4) := L.five_six
    have hb := bound_add (show 3 ≤ 5 by decide) (show 1 ≤ 3 by decide) n
    rw [show n.succ+5=n+6 by omega, pow_add] at hN
    norm_num [Nat.succ_eq_add_one, Nat.add_assoc] at h hb hN
    omega

end PaleyShift.Ladder

/-! Recovering every upper column from the final shifts. -/

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate PaleyRows PaleyDigits Finset Module

variable {K ι κ : Type*} [Field K] {V : Submodule K K[X]} {b m p e d j : ℕ}

lemma coeff_blocks (hb : 0 < b) (P : K[X]) (j k : ℕ) (hk : k < b) :
    ((blocks b P).coeff j).coeff k = P.coeff (k + b*j) := by
  induction P using Polynomial.induction_on' with
  | add R S hR hS => simp only [map_add,coeff_add,hR,hS]
  | monomial i a =>
    have hi : i = k+b*j ↔ i % b = k ∧ i/b = j := by
      constructor
      · rintro rfl
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hb,
          Nat.mod_eq_of_lt hk,Nat.div_eq_of_lt hk]
        simp
      · rintro ⟨rfl,rfl⟩
        exact (Nat.mod_add_div i b).symm
    rw [blocks_monomial, C_mul_X_pow_eq_monomial, Polynomial.smul_monomial]
    by_cases h : i/b = j
    · by_cases h' : i % b = k
      · simp [Polynomial.coeff_monomial,h,h',smul_eq_C_mul]
        rw [← hi.mpr ⟨h',h⟩,Finsupp.single_eq_same]
      · simp [Polynomial.coeff_monomial,h,h',hi,smul_eq_C_mul, coeff_X_pow,Ne.symm h']
    · simp [Polynomial.coeff_monomial,h,hi]

lemma blocks_width (b : ℕ) (P : K[X]) (hb : 0 < b) :
    xdeg (blocks b P) < b := by
  have h : xdeg (blocks b P) ≤ b-1 := xdeg_blocks_le
    fun i _ => Nat.le_sub_one_of_lt (Nat.mod_lt i hb)
  omega

lemma coeff_block_zero {P : K[X]} (hb : 0 < b) (j : ℕ)
    (h : ∀ k : Fin b, P.coeff (k.val + b*j) = 0) :
    (blocks b P).coeff j = 0 := by
  ext k
  rw [coeff_zero]
  by_cases hk : k < b
  · rw [coeff_blocks hb _ _ _ hk]
    exact h ⟨k,hk⟩
  · apply coeff_eq_zero_of_natDegree_lt
    exact (xdeg_le_iff.mp (le_refl (xdeg (blocks b P))) j).trans_lt
      ((blocks_width b P hb).trans_le (le_of_not_gt hk))

lemma blocks_of_shifts (hfit : fits V b m) {P : K[X]} (hP : P ∈ unishifts V m) :
    blocks b P ∈ rowModule (V.map (blocks b)) := by
  rw [← rowModule_shifts _ m]
  apply Submodule.subset_span
  change blocks b P ∈ window V b m
  rw [window_eq_map hfit]
  exact Submodule.mem_map.mpr ⟨P,hP,rfl⟩

def contract {t : ℕ} (p : ℕ) (c : Fin t → K[X]) : K[X][Y] →ₗ[K[X]] K[X] :=
  ∑ j, c j • (lcoeff K[X] (p+j.val))

lemma contract_eval {t : ℕ} (p : ℕ) (c : Fin t → K[X]) (P : K[X][Y]) :
    contract p c P = ∑ j, c j * P.coeff (p+j.val) := by
  simp [contract,LinearMap.sum_apply]

lemma omit_block {t : ℕ} (c : Fin t → K[X]) (j : Fin t) (hc : c j ≠ 0)
    (hb : 0 < b) (P : K[X]) (hP : contract p c (blocks b P) = 0)
    (h : ∀ i : Fin t, i ≠ j → ∀ k : Fin b, P.coeff (k.val+b*(p+i.val))=0) :
    ∀ k : Fin b, P.coeff (k.val+b*(p+j.val))=0 := by
  rw [contract_eval, sum_eq_single j] at hP
  · have h0 := (mul_eq_zero.mp hP).resolve_left hc
    intro k
    rw [← coeff_blocks hb _ _ _ k.isLt, h0, coeff_zero]
  · intro i _ hi
    rw [coeff_block_zero hb _ (h i hi), mul_zero]
  · simp

lemma fits_final [Fact p.Prime] (hp : 3 ≤ p) (he : 2 ≤ e) (hd : 2*d=p^e+1)
    (hV : Supported V p e d) : fits V (p^(e-1)) (budget p e) := by
  refine fits_of_budget hp hd hV (by omega) (by omega) ?_
  have hq := hp.trans (Nat.le_self_pow (show e-1 ≠ 0 by omega) p)
  unfold budget
  omega

theorem full_projection [Fintype ι] [Fact p.Prime] [Module.Finite K V] {x : ι → K}
    (hp : 3 ≤ p) (he : 2 ≤ e) (hd : 2*d=p^e+1) (hV : Supported V p e d)
    (hv : ∀ P ∈ V, ∀ i, P.eval (x i) = 0)
    (hx : Function.Injective x) (hN : Fintype.card ι ≤ (p+1)/2 * p^(e-1))
    (how : (((p+1)/2-1)+(p+1)/2)*p^(e-1) < Fintype.card ι +
      finrank K (stage V p (e-1)) + spare p (e-1)*rowRank (stage V p (e-1)))
    {R : κ → K[X][Y]}
    (hs : Submodule.span K[X] (Set.range R) = rowModule (stage V p (e-1))) :
    LinearIndependent K[X] (fun j : Fin ((p+1)/2) => fun i => (R i).coeff (p+j.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hj
  have hker : Submodule.span K[X] (Set.range R) ≤ LinearMap.ker (contract p c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,contract_eval]
    have hh := congrFun hc i
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] using hh
  rw [hs,stage,window,rowModule_shifts] at hker
  refine how.not_ge (rank_excess_omit hp he hd hV hv hx hN ?_)
  refine ⟨j,?_⟩
  intro P hP
  exact omit_block c j hj (pow_pos (by omega) _) P
    (LinearMap.mem_ker.mp (hker (blocks_of_shifts (fits_final hp he hd hV) hP)))

end PaleyShift

/-! At the last digit each row has two disjoint intervals of columns. -/

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate PaleyRows PaleyDigits Finset Module

variable {K ι κ : Type*} [Field K] {V : Submodule K K[X]} {t p e d : ℕ}

structure TwoParts (p t : ℕ) (P : K[X][Y]) : Prop where
  degree : P.natDegree < p+t
  gap : ∀ k, t ≤ k → k < p → P.coeff k = 0

lemma stage_parts [Fact p.Prime] {x : ι → K}
    (hp : 3 ≤ p) (he : 2 ≤ e) (hd : 2*d=p^e+1) (hV : Supported V p e d)
    (hv : ∀ P ∈ V, ∀ i, P.eval (x i) = 0)
    {P : K[X][Y]} (hP : P ∈ rowModule (stage V p (e-1))) :
    TwoParts p ((p+1)/2) P := by
  constructor
  · have h := (stage_row hp hd hV hv (by omega) (by omega) hP).1
    rw [show e-(e-1)=1 by omega,pow_one,cap] at h
    omega
  intro k hk hk'
  rw [stage, window, rowModule_shifts] at hP
  induction hP using Submodule.span_induction with
  | mem R hR =>
    obtain ⟨Q,hQ,rfl⟩ := hR
    have hb : 0 < p^(e-1) := pow_pos (by omega) _
    apply coeff_block_zero hb
    intro a
    by_contra hn
    have hi := hV Q hQ _ (Polynomial.mem_support_iff.mpr hn)
    rcases hi with h|⟨i,_,hi⟩
    · have hj := J_le (J_high hp hd h (show 1 ≤ e-1 by omega) (by omega))
      rw [show e-(e-1)=1 by omega,pow_one,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt a.isLt] at hj
      omega
    · have hj : k = (a.val+p^(e-1)*k)/p^(e-1) := by
        rw [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt a.isLt,zero_add]
      rw [hi, show p^e = p^(e-1)*p by rw [← pow_succ,Nat.sub_add_cancel (by omega)],
        Nat.add_mul_div_left _ _ hb] at hj
      exact hk'.not_ge (hj.symm ▸ Nat.le_add_left _ _)
  | zero => simp
  | add _ _ _ _ hR hS => rw [coeff_add,hR,hS,add_zero]
  | smul a R _ hR => simp [hR]

def pack (p t : ℕ) : K[X][Y] →ₗ[K[X]] ((Fin t → K[X]) × (Fin t → K[X])) where
  toFun P := (fun j => P.coeff (p+j.val),fun j => -P.coeff j.val)
  map_add' P Q := by ext <;> simp [add_comm]
  map_smul' a P := by ext <;> simp

lemma TwoParts.eq_zero {P : K[X][Y]} (h : TwoParts p t P)
    (h0 : pack p t P = 0) : P = 0 := by
  ext i : 2
  rw [coeff_zero]
  by_cases hi : i < t
  · have hz := congrFun (congrArg Prod.snd h0) ⟨i,hi⟩
    exact neg_eq_zero.mp hz
  by_cases hm : i < p
  · exact h.gap i (by omega) hm
  by_cases hh : i < p+t
  · have hz := congrFun (congrArg Prod.fst h0) ⟨i-p,by omega⟩
    change P.coeff (p+(i-p)) = 0 at hz
    rwa [Nat.add_sub_of_le (by omega)] at hz
  exact coeff_eq_zero_of_natDegree_lt (h.degree.trans_le (by omega))

lemma packed_independent [Fintype κ] {R : κ → K[X][Y]}
    (hl : LinearIndependent K[X] R)
    (hs : ∀ P ∈ Submodule.span K[X] (Set.range R), TwoParts p t P) :
    LinearIndependent K[X] (fun i => pack p t (R i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.mp hl c
  apply (hs _ (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))))).eq_zero
  simpa only [map_sum,map_smul] using hc

lemma TwoParts.expand {P : K[X][Y]} (h : TwoParts p t P) (ht : t ≤ p) :
    P = ∑ j : Fin t, (C (P.coeff (p+j.val)) * Y^p + C (P.coeff j.val)) * Y^j.val := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' h.degree,Finset.sum_range_add]
  have low : ∑ k ∈ range p, C (P.coeff k) * Y^k =
      ∑ k ∈ range t, C (P.coeff k) * Y^k := by
    refine (Finset.sum_subset (range_mono ht) ?_).symm
    intro i hi hi'
    rw [h.gap i (le_of_not_gt (mt mem_range.mpr hi')) (mem_range.mp hi),map_zero,zero_mul]
  rw [low, ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [pow_add,add_mul]
  ring

lemma TwoParts.mark {P : K[X][Y]} (h : TwoParts p t P) (ht : t ≤ p)
    (s : ℕ) (z : K) (hv : eval z (eval (X^s) P) = 0) :
    ∑ j : Fin t,
      (((pack p t P).2 j).eval z - z^(s*p) * ((pack p t P).1 j).eval z) *
        (z^s)^j.val = 0 := by
  rw [h.expand ht, eval_finsetSum, eval_finsetSum] at hv
  apply neg_eq_zero.mp
  rw [← Finset.sum_neg_distrib]
  refine Eq.trans ?_ hv
  apply sum_congr rfl
  intro j _
  simp [pack,pow_mul]
  ring

end PaleyShift

/-! A single supported relation space produces the numeric ladder and the
two matrices used in the last pencil. -/

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate PaleyRows PaleyDigits Finset Module

variable {K ι : Type*} [Field K] {p e d : ℕ}

def dims (V : Submodule K K[X]) (p j : ℕ) : ℕ := finrank K (stage V p j)

def ranks (V : Submodule K K[X]) (p j : ℕ) : ℕ := rowRank (stage V p j)

/-- Assumptions common to all stages after the initial pair construction. -/
structure Marks [Fintype ι] (V : Submodule K K[X]) (x : ι → K) (p e d : ℕ) : Prop where
  hp : 3 ≤ p
  he : 2 ≤ e
  hd : 2*d = p^e+1
  hx : Function.Injective x
  size : d < Fintype.card ι
  support : Supported V p e d
  vanish : ∀ P ∈ V, ∀ i, P.eval (x i) = 0
  initial : (I p d).card ≤ finrank K V

variable [Fintype ι] {V : Submodule K K[X]} {x : ι → K}

lemma marks_pairs {A B : I p d → K[X]}
    (hp : 3 ≤ p) (he : 2 ≤ e) (hd : 2*d=p^e+1)
    (hx : Function.Injective x) (hN : d < Fintype.card ι)
    (hA : ∀ i, (A i).support ⊆ J p d) (hB : ∀ i, (B i).support ⊆ J p d)
    (hl : LinearIndependent K A)
    (hab : ∀ i z, (B i).eval (x z) = x z^(p^e) * (A i).eval (x z)) :
    Marks (pairs (p^e) A B) x p e d := by
  have hq := hp.trans (Nat.le_self_pow (show e ≠ 0 by omega) p)
  refine ⟨hp,he,hd,hx,hN,pairs_supported hA hB,pairs_vanish hab,?_⟩
  rw [pairs_finrank (by omega) hB hl,Fintype.card_coe]

variable [Fact p.Prime] [CharP K p] [Module.Finite K V]

theorem Marks.ladder (M : Marks V x p e d) :
    Ladder p e (dims V p) (ranks V p) := by
  constructor
  · rw [dims,stage_first]
    exact (card_I M.hp (Nat.le_trans (by decide) M.he) M.hd).trans M.initial
  · intro j hj hje
    apply degree_bound _ (stage_xdeg M.hp M.hd M.support hj hje)
    exact stage_no_constant M.hp M.hd M.support M.vanish hj hje
      ((iterateFrobenius_inj K p j).comp M.hx) M.size
  · exact fun _ hj hje => stage_growth M.hp M.hd M.support hj hje

omit [Fact p.Prime] [CharP K p] [Module.Finite K V] in
lemma Marks.ternary (M : Marks V x 3 e d) : 5*2^(e-2) ≤ dims V 3 1 := by
  rw [dims,stage_first]
  exact (card_I_three M.he M.hd).trans M.initial

/-- Input shared by the two determinant cases. -/
structure LastRows (x y : ι → K) (A B : Fin e → Fin d → K[X])
    (E : Fin e → ℕ) (H : ℕ) : Prop where
  total : ∑ i, E i ≤ H
  left : ∀ i j, (A i j).natDegree ≤ E i
  right : ∀ i j, (B i j).natDegree ≤ E i
  columns : LinearIndependent K[X] (fun j i => A i j)
  rows : LinearIndependent K[X] (fun i => (A i, B i))
  marked : ∀ z, ∃ w : Fin d → K, w ≠ 0 ∧ ∀ i,
    ∑ j, ((B i j).eval (x z) - y z * (A i j).eval (x z)) * w j = 0

variable {H₀ : ℕ}

lemma Marks.rank_range (M : Marks V x p e d)
    (hn : Fintype.card ι ≤ (p+1)/2 * p^(e-1))
    (G : GoodBound ((p+1)/2) (p^(e-1)) (Fintype.card ι)
      (dims V p (e-1)) (bound p (e-1)+1) H₀) :
    (p+1)/2 ≤ ranks V p (e-1) ∧ ranks V p (e-1) ≤ (p+1)/2+1 := by
  have he := M.he
  constructor
  · apply G.full
    exact (M.ladder.rank _ (by omega) (by omega)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · have hL : spare p (e-1) + (bound p (e-1)+1) = p^(e-1) := by
      have := bound_lt M.hp (show 1 ≤ e-1 by omega)
      unfold spare
      omega
    exact G.rank_le hL (rank_excess M.hp M.he M.hd M.support M.vanish M.hx hn)

omit [CharP K p] in
theorem Marks.last_rows_of_wide (M : Marks V x p e d)
    (hn : Fintype.card ι ≤ (p+1)/2 * p^(e-1))
    (how : (((p+1)/2-1)+(p+1)/2)*p^(e-1) < Fintype.card ι +
      dims V p (e-1) + spare p (e-1)*ranks V p (e-1))
    {r : ℕ} (hr : ranks V p (e-1) = r) :
    ∃ R : Fin r → K[X][Y],
      Submodule.span K[X] (Set.range R) = rowModule (stage V p (e-1)) ∧
      dims V p (e-1) + ∑ i, xdeg (R i) ≤ (bound p (e-1)+1)*r ∧
      LastRows x (fun z => x z^(p^e))
        (fun i => (pack p ((p+1)/2) (R i)).1)
        (fun i => (pack p ((p+1)/2) (R i)).2)
        (fun i => xdeg (R i)) (∑ i, xdeg (R i)) := by
  subst r
  have hp := M.hp
  have he := M.he
  obtain ⟨R,hl,_,hs,_,hh⟩ := reduced_rows (stage V p (e-1))
    (stage_xdeg M.hp M.hd M.support (by omega) (by omega))
  refine ⟨R,hs,hh,le_rfl,?_,?_,?_,?_,?_⟩
  · intro i j
    exact xdeg_le_iff.mp (le_refl (xdeg (R i))) (p+j.val)
  · intro i j
    change (-(R i).coeff j.val).natDegree ≤ xdeg (R i)
    rw [natDegree_neg]
    exact xdeg_le_iff.mp (le_refl (xdeg (R i))) j.val
  · exact full_projection M.hp M.he M.hd M.support M.vanish M.hx hn how hs
  · apply packed_independent hl
    rw [hs]
    exact fun _ hP => stage_parts M.hp M.he M.hd M.support M.vanish hP
  · intro z
    let w : Fin ((p+1)/2) → K := fun j => (x z^(p^(e-1)))^j.val
    refine ⟨w,?_,?_⟩
    · intro hc
      have := congrFun hc ⟨0,by omega⟩
      simp [w] at this
    · intro i
      have hm := row_mem hs i
      have hp' := stage_parts M.hp M.he M.hd M.support M.vanish hm
      have hv := (stage_row M.hp M.hd M.support M.vanish (by omega) (by omega) hm).2 z
      have hmark := hp'.mark (by omega) (p^(e-1)) (x z) hv
      rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ e by omega)] at hmark
      exact hmark

theorem Marks.last_rows (M : Marks V x p e d)
    (hn : Fintype.card ι ≤ (p+1)/2 * p^(e-1))
    (G : GoodBound ((p+1)/2) (p^(e-1)) (Fintype.card ι)
      (dims V p (e-1)) (bound p (e-1)+1) H₀)
    {r : ℕ} (hr : ranks V p (e-1) = r) :
    ∃ R : Fin r → K[X][Y],
      Submodule.span K[X] (Set.range R) = rowModule (stage V p (e-1)) ∧
      dims V p (e-1) + ∑ i, xdeg (R i) ≤ (bound p (e-1)+1)*r ∧
      LastRows x (fun z => x z^(p^e))
        (fun i => (pack p ((p+1)/2) (R i)).1)
        (fun i => (pack p ((p+1)/2) (R i)).2)
        (fun i => xdeg (R i)) (∑ i, xdeg (R i)) := by
  have hL : spare p (e-1) + (bound p (e-1)+1) = p^(e-1) := by
    have he := M.he
    have := bound_lt M.hp (show 1 ≤ e-1 by omega)
    unfold spare
    omega
  exact M.last_rows_of_wide hn (G.no_omission hL (M.rank_range hn G).1) hr

end PaleyShift
