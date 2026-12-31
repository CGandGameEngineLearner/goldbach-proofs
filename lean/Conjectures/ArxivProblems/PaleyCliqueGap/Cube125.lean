import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.CubicGraphs
import Conjectures.ArxivProblems.PaleyCliqueGap.CubicCosts
import Conjectures.ArxivProblems.PaleyCliqueGap.CubicInputs

noncomputable section

namespace PaleyClass.Cubic

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyShift PaleyDigits Module

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma setup_ladder {D R : ℕ → ℕ} {N : ℕ} (hL : Ladder 5 3 D R)
    (hN : N = 65) (he : N + D 2 + 10*R 2 ≤ 150) :
    9 ≤ R 1 ∧ 27 + R 1 ≤ D 2 ∧ (R 2 = 3 ∨ R 2 = 4) ∧
    125 < N + D 2 + 10 * R 2 := by
  have h9 : 9 ≤ R 1 := hL.first_rank (by decide) (by decide)
  have h27 : 27 ≤ D 1 := hL.first
  have hg : D 1 + R 1 ≤ D 2 := by
    have h := hL.grow 1 le_rfl (by decide)
    rw [show spare 5 1 = 1 by decide, one_mul] at h
    exact h
  have hb : D 2 ≤ 14 * R 2 := hL.rank 2 (by decide) (by decide)
  exact ⟨h9, by omega, by omega, by omega⟩

private lemma setup_numbers {K ι : Type*} [Field K] [CharP K 5] [Fintype ι]
    {x : ι → K} {V : Submodule K K[X]} [Module.Finite K V]
    (M : Marks V x 5 3 63) (hN : Fintype.card ι = 65) :
    9 ≤ ranks V 5 1 ∧ 27 + ranks V 5 1 ≤ dims V 5 2 ∧
    (ranks V 5 2 = 3 ∨ ranks V 5 2 = 4) ∧
    125 < Fintype.card ι + dims V 5 2 + 10 * ranks V 5 2 := by
  have hn : Fintype.card ι ≤ (5+1)/2 * 5^(3-1) := by omega
  have he := rank_excess M.hp M.he M.hd M.support M.vanish M.hx hn
  exact setup_ladder M.ladder hN he

/-- The two possible last ranks and their first-stage degree budgets,
including the short-graph obstruction for the two-column extraction. -/
theorem setup125 {K ι : Type*} [Field K] [CharP K 5] [Fintype ι]
    {x : ι → K} {V : Submodule K K[X]} [Module.Finite K V]
    (M : Marks V x 5 3 63) (hN : Fintype.card ι = 65)
    (hfix : ∀ i, x i ^ 15625 = x i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (x i) (x i ^ 125) = 0) → s.card ≤ 20) :
    9 ≤ ranks V 5 1 ∧
    (∃ r : ℕ, (r=3 ∨ r=4) ∧ ranks V 5 2 = r ∧
      ∃ R : Fin r → K[X][Y],
        Submodule.span K[X] (Set.range R) = PaleyRows.rowModule (stage V 5 2) ∧
        (∀ i, 0 < xdeg (R i)) ∧
        LastRows x (fun z => x z^125)
          (fun i => (pack 5 3 (R i)).1) (fun i => (pack 5 3 (R i)).2)
          (fun i => xdeg (R i)) (∑ i, xdeg (R i)) ∧
        (∑ i, xdeg (R i)) + 27 + ranks V 5 1 ≤ 15*r) ∧
    (∀ R : K[X][Y], xdeg R ≤ 1 → R.natDegree ≤ 7 →
      (∀ i, R.evalEval (x i) (x i^25) = 0) → R = 0) := by
  obtain ⟨h9,hg,hr,how⟩ := setup_numbers M hN
  obtain ⟨R,hs,hh,hrows⟩ := M.last_rows_of_wide (r := ranks V 5 2) (by omega) how rfl
  have hl : LinearIndependent K[X] R := LinearIndependent.of_comp (pack 5 3) hrows.rows
  have hi : Function.Injective (fun i => (x i)^(5^2)) :=
    (iterateFrobenius_inj K 5 2).comp M.hx
  have hpos (i) : 0 < xdeg (R i) := Nat.pos_of_ne_zero (fun h =>
    hl.ne_zero i (stage_no_constant M.hp M.hd M.support M.vanish
      (by decide) (by decide) hi M.size _ (PaleyRows.row_mem hs i) h))
  have hsum : (∑ i, xdeg (R i)) + 27 + ranks V 5 1 ≤ 15*ranks V 5 2 := by
    change dims V 5 2 + (∑ i, xdeg (R i)) ≤ 15*ranks V 5 2 at hh
    omega
  refine ⟨h9, ⟨_, hr, rfl, R, hs, hpos, hrows, hsum⟩, ?_⟩
  have hf := fun i => stage_row M.hp M.hd M.support M.vanish
    (j := 2) (by decide) (by decide) (PaleyRows.row_mem hs i)
  refine PaleyClass.noConstant M.hx hfix hcap hN (H := ∑ i, xdeg (R i))
    (r := ranks V 5 2) (by omega) (by omega) R hl (fun i => (hf i).1)
    le_rfl ?_
  intro i j
  rw [← collapse_eval 25]
  exact (hf i).2 j

end PaleyClass.Cubic

end

noncomputable section

namespace PaleyClass.Cubic

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyShift PaleyDigits Module

variable {K ι : Type*} [Field K] {V : Submodule K K[X]} {x : ι → K}

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def slot (n : ℕ) : Prop := n ≤ 37 ∧ n % 25 ≤ 12 ∧ n % 5 ≤ 2

private lemma digit_slot {a k : ℕ} (ha : a < 5)
    (h : a + 5*k ∈ J 5 63 ∨ ∃ j ∈ J 5 63, a + 5*k = j + 5^3) :
    slot k := by
  have hs {j : ℕ} (hj : j ∈ J 5 63) : j / 5 ≤ 12 ∧ (j/5) % 5 ≤ 2 := by
    have h₁ : j / 5 ∈ J 5 12 := (J_split.mp hj).2
    exact ⟨J_le h₁,(J_split.mp h₁).1⟩
  unfold slot
  rcases h with h|⟨j,hj,he⟩
  · have := hs h
    omega
  · have := hs hj
    omega

private lemma stage_support (hV : Supported V 5 3 63)
    {P : K[X][Y]}
    (h : P ∈ PaleyRows.rowModule (stage V 5 1)) {n : ℕ} (hn : P.coeff n ≠ 0) :
    slot n := by
  by_contra ho
  apply hn
  clear hn
  rw [stage, window, rowModule_shifts] at h
  induction h using Submodule.span_induction with
  | mem R hR =>
      obtain ⟨Q,hQ,rfl⟩ := hR
      apply coeff_block_zero (by decide)
      intro a
      by_contra hq
      exact ho (digit_slot a.isLt (hV Q hQ _ (Polynomial.mem_support_iff.mpr hq)))
  | zero => exact coeff_zero _
  | add R S _ _ hR hS => rw [coeff_add,hR,hS,add_zero]
  | smul c R _ hR => simp [hR]

private def coord (k : ℕ) : K[X][Y] →ₗ[K] K[X] where
  toFun P := (swap P).coeff k
  map_add' P Q := by rw [map_add,coeff_add]
  map_smul' c P := by simp

private lemma coord_support (hV : Supported V 5 3 63)
    {P : K[X][Y]} (h : P ∈ PaleyRows.rowModule (stage V 5 1))
    (k i : ℕ) (hi : i ∈ (coord k P).support) : slot i := by
  apply stage_support hV h
  intro he
  apply Polynomial.mem_support_iff.mp hi
  change ((swap P).coeff k).coeff i = 0
  rw [coeff_swap, he, coeff_zero]

private lemma split_coordinate {P : K[X]} (hp : ∀ i ∈ P.support, slot i) :
    xdeg (blocks 25 P) ≤ 12 ∧ (blocks 25 P).natDegree ≤ 1 ∧
      ∀ n i, i ∈ ((blocks 25 P).coeff n).support → i % 5 ≤ 2 := by
  have hx : xdeg (blocks 25 P) ≤ 12 := xdeg_blocks_le (fun i hi => (hp i hi).2.1)
  refine ⟨hx, ydeg_blocks_le (fun i hi => ?_), ?_⟩
  · have := (hp i hi).1
    omega
  intro n i hi
  have hik := (le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans
    ((coeff_bound _ n).trans hx)
  rw [Polynomial.mem_support_iff, coeff_blocks (by decide) P n i (by omega)] at hi
  have := (hp _ (Polynomial.mem_support_iff.mpr hi)).2.2
  omega

private lemma collapse_blocks (n : ℕ) (P : K[X]) :
    collapse n (blocks n P) = P := blocks_eval n P

private lemma coord_expansion {P : K[X][Y]} (h : xdeg P ≤ 1) :
    swap P = C (coord 0 P) + C (coord 1 P) * Y := by
  have hd : (swap P).natDegree < 2 := h.trans_lt (by decide)
  conv_lhs => rw [(swap P).as_sum_range_C_mul_X_pow' hd]
  simp [coord, sum_range_succ]

private lemma coord_zero {P : K[X][Y]} (h : xdeg P ≤ 1)
    (h₀ : coord 0 P = 0) (h₁ : coord 1 P = 0) : P = 0 := by
  apply (swap (R := K)).injective
  rw [coord_expansion h,h₀,h₁,map_zero,map_zero,zero_mul,add_zero]

private lemma coord_mark {P : K[X][Y]} (h : xdeg P ≤ 1) {a : K}
    (he : (collapse 5 P).eval a = 0) :
    (coord 0 P).eval (a^5) + a * (coord 1 P).eval (a^5) = 0 := by
  have hs : (swap P).evalEval (a^5) a = P.evalEval a (a^5) := by
    simpa only [coe_aevalAeval_eq_evalEval] using aevalAeval_swap (a^5) a P
  rw [collapse_eval, ← hs, coord_expansion h, evalEval_add, evalEval_mul, evalEval_X,
    evalEval_C, evalEval_C, mul_comm _ a] at he
  exact he

private lemma force_slot_zero {A B : K[X]} (hA : ∀ i ∈ A.support, slot i)
    (hB : ∀ i ∈ B.support, slot i) (he : A + X^2*B = 0) :
    xdeg (blocks 5 B) ≤ 0 ∧ (blocks 5 B).natDegree ≤ 7 := by
  have hd (i : ℕ) (hi : i ∈ B.support) : i % 5 ≤ 0 := by
    have hiA : i+2 ∈ A.support := by
      rw [Polynomial.mem_support_iff, eq_neg_of_add_eq_zero_left he, coeff_neg,
        coeff_X_pow_mul]
      exact neg_ne_zero.mpr (Polynomial.mem_support_iff.mp hi)
    have := (hA _ hiA).2.2
    have := (hB _ hi).2.2
    omega
  exact ⟨xdeg_blocks_le hd,
    ydeg_blocks_le (fun i hi => by have := (hB i hi).1; omega)⟩

private lemma columns_zero
    (hnoconst : ∀ R : K[X][Y], xdeg R ≤ 1 → R.natDegree ≤ 7 →
      (∀ i, R.evalEval (x i) (x i^25) = 0) → R = 0)
    {A B : K[X]} (hA : xdeg (blocks 5 A) ≤ 0 ∧ (blocks 5 A).natDegree ≤ 7)
    (hB : xdeg (blocks 5 B) ≤ 0 ∧ (blocks 5 B).natDegree ≤ 7)
    (he : ∀ i, A.eval (x i^5) + x i * B.eval (x i^5) = 0) :
    A = 0 ∧ B = 0 := by
  let P := blocks 5 A
  let Q := blocks 5 B
  have hx : xdeg (P + C X * Q) ≤ 1 := by
    apply (xdeg_add_le _ _).trans
    refine max_le (hA.1.trans (by decide)) ((xdeg_mul_le _ _).trans ?_)
    rw [xdeg_C,natDegree_X]
    exact Nat.add_le_add_left hB.1 _
  have hy : (P + C X * Q).natDegree ≤ 7 := by
    apply (natDegree_add_le _ _).trans
    refine max_le hA.2 (natDegree_mul_le.trans ?_)
    rw [natDegree_C,zero_add]
    exact hB.2
  have hp (R : K[X]) (a : K) (hu : xdeg (blocks 5 R) ≤ 0) :
      (blocks 5 R).evalEval a (a^25) = R.eval (a^5) := by
    have h := collapse_eval 5 (blocks 5 R) (a^5)
    rw [collapse_blocks, ← pow_mul] at h
    obtain ⟨R',hR⟩ := PaleyRows.xdeg_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
    rw [← hR, evalEval_map_C] at h ⊢
    exact h.symm
  have hh : P + C X * Q = 0 := by
    apply hnoconst _ hx hy
    intro i
    rw [evalEval_add,evalEval_mul,evalEval_C,eval_X,hp A _ hA.1,hp B _ hB.1]
    exact he i
  have hQ : Q = 0 := by
    by_contra ho
    have hs : Y * swap Q = -swap P := by
      have h := congrArg (swap (R := K)) hh
      rw [map_add,map_mul,swap_X,map_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    have hd := congrArg natDegree hs
    rw [natDegree_mul X_ne_zero (by simpa using ho), natDegree_X, natDegree_neg] at hd
    have hlow : (swap P).natDegree ≤ 0 := hA.1
    omega
  rw [hQ,mul_zero,add_zero] at hh
  exact ⟨blocks_injective 5 (hh.trans (map_zero _).symm),
    blocks_injective 5 (hQ.trans (map_zero _).symm)⟩

private lemma first_family [CharP K 5] [Fintype ι] [Module.Finite K V]
    (M : Marks V x 5 3 63) :
    ∃ m : ℕ, 27 ≤ m + 2*ranks V 5 1 ∧
      ∃ L : (Fin m → K) →ₗ[K] K[X][Y], Function.Injective L ∧
        ∀ a, L a ∈ PaleyRows.rowModule (stage V 5 1) ∧ xdeg (L a) ≤ 1 := by
  classical
  have hd : 27 ≤ finrank K (stage V 5 1) := by
    rw [stage_first]
    exact (card_I M.hp (by decide : 1 ≤ 3) M.hd).trans M.initial
  obtain ⟨b,hli,_,hs,_,hsum⟩ := PaleyRows.reduced_rows (stage V 5 1)
    (stage_xdeg M.hp M.hd M.support (by decide) (by decide))
  have hinj : Function.Injective (fun i => x i ^ (5^1)) :=
    (iterateFrobenius_inj K 5 1).comp M.hx
  have hpos (i) : 0 < xdeg (b i) := Nat.pos_of_ne_zero (fun h =>
    hli.ne_zero i (stage_no_constant M.hp M.hd M.support M.vanish
      (by decide) (by decide) hinj M.size _ (PaleyRows.row_mem hs i) h))
  let S := univ.filter (fun i => xdeg (b i) = 1)
  have hl : 2*ranks V 5 1 ≤ (∑ i, xdeg (b i)) + S.card := by
    have h : (∑ _ : Fin (ranks V 5 1), 2) ≤
        ∑ i, (xdeg (b i) + if xdeg (b i) = 1 then 1 else 0) := by
      apply sum_le_sum
      intro i _
      have := hpos i
      split <;> omega
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm, sum_add_distrib,
      sum_boole, Nat.cast_id] at h
    exact h
  let m := Fintype.card S
  let e : Fin m → Fin (ranks V 5 1) := fun i => ((Fintype.equivFin S).symm i).val
  have he : Function.Injective e := Subtype.val_injective.comp (Fintype.equivFin S).symm.injective
  have hed (i : Fin m) : xdeg (b (e i)) = 1 :=
    (mem_filter.mp ((Fintype.equivFin S).symm i).property).2
  have hlin : LinearIndependent K (b ∘ e) :=
    (hli.comp e he).restrict_scalars (smul_left_injective K (one_ne_zero : (1 : K[X]) ≠ 0))
  refine ⟨m, ?_, Fintype.linearCombination K (b ∘ e), ?_, ?_⟩
  · change _ + (∑ i, xdeg (b i)) ≤ (3+1) * PaleyRows.rowRank (stage V 5 1) at hsum
    rw [show m = S.card from Fintype.card_coe _, ranks]
    unfold ranks at hl
    omega
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    rw [Fintype.linearCombination_apply] at ha
    exact funext ((Fintype.linearIndependent_iff.mp hlin) a ha)
  · intro a
    rw [Fintype.linearCombination_apply]
    constructor
    · exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_of_tower_mem _ _ (PaleyRows.row_mem hs (e i))
    · rw [xdeg,map_sum]
      apply natDegree_sum_le_of_forall_le
      intro i _
      rw [map_smul]
      exact (natDegree_smul_le _ _).trans (hed i).le

/-- Extract the two-column pencil from the first reduced rows. If a
combination cancels a two-place shift, the second summand is supported
only in multiples of five, giving the forbidden short graph. -/
theorem extract_stage {K ι : Type*} [Field K] [CharP K 5] [Fintype ι]
    {x : ι → K} {V : Submodule K K[X]} [Module.Finite K V]
    (M : PaleyShift.Marks V x 5 3 63) (_hN : Fintype.card ι = 65)
    (hnoconst : ∀ R : K[X][Y], xdeg R ≤ 1 → R.natDegree ≤ 7 →
      (∀ i, R.evalEval (x i) (x i^25) = 0) → R = 0) :
    ∃ m : ℕ, 27 ≤ m + 2*PaleyShift.ranks V 5 1 ∧
      ∃ f g : (Fin m → K) →ₗ[K] K[X][Y],
        (∀ w, xdeg (f w) ≤ 12 ∧ (f w).natDegree ≤ 1 ∧
          ∀ n i, i ∈ ((f w).coeff n).support → i % 5 ≤ 2) ∧
        (∀ w, xdeg (g w) ≤ 12 ∧ (g w).natDegree ≤ 1 ∧
          ∀ n i, i ∈ ((g w).coeff n).support → i % 5 ≤ 2) ∧
        (∀ a b, collapse 25 (f a) + X^2 * collapse 25 (f b) = 0 →
          collapse 25 (g a) + X^2 * collapse 25 (g b) = 0 → a = 0 ∧ b = 0) ∧
        (∀ a i, (collapse 25 (f a)).eval (x i ^ 5) +
          x i * (collapse 25 (g a)).eval (x i ^ 5) = 0) := by
  obtain ⟨m,hm,L,hL,hfit⟩ := first_family M
  let U := fun k => (coord k).comp L
  let R := fun k => (blocks 25).comp (U k)
  have hs (k : ℕ) (a : Fin m → K) : ∀ i ∈ (U k a).support, slot i :=
    coord_support M.support (hfit a).1 k
  have hv (a : Fin m → K) (i : ι) :
      (U 0 a).eval (x i^5) + x i * (U 1 a).eval (x i^5) = 0 :=
    coord_mark (hfit a).2
      ((stage_row M.hp M.hd M.support M.vanish (by decide) (by decide) (hfit a).1).2 i)
  have hz (a : Fin m → K) (h₀ : U 0 a = 0) (h₁ : U 1 a = 0) : a = 0 :=
    hL ((coord_zero (hfit a).2 h₀ h₁).trans (map_zero _).symm)
  have hc (k : ℕ) (a : Fin m → K) : collapse 25 (R k a) = U k a :=
    collapse_blocks _ _
  refine ⟨m,hm,R 0,R 1,fun a => split_coordinate (hs 0 a),fun a =>
    split_coordinate (hs 1 a),?_,?_⟩
  · intro a b h₀ h₁
    rw [hc, hc] at h₀ h₁
    obtain ⟨hb₀,hb₁⟩ := columns_zero hnoconst (force_slot_zero (hs 0 a) (hs 0 b) h₀)
      (force_slot_zero (hs 1 a) (hs 1 b) h₁) (hv b)
    rw [hb₀,mul_zero,add_zero] at h₀
    rw [hb₁,mul_zero,add_zero] at h₁
    exact ⟨hz a h₀ h₁,hz b hb₀ hb₁⟩
  · intro a i
    rw [hc,hc]
    exact hv a i

end PaleyClass.Cubic

end

/-! The final two ranks for the cubic field of order 125. -/

noncomputable section

namespace PaleyClass

open Polynomial Polynomial.Bivariate Finset PaleyDigits PaleyShift PaleyMixed PaleyNeighbors
  PaleyCurve PaleyClass.Cubic

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {K ι : Type*} [Field K] [Fintype ι] {x ε : ι → K}

private lemma explicit_mark {V : Submodule K K[X]} (M : Marks V x 5 3 63)
    {r : ℕ} {R : Fin r → K[X][Y]}
    (hspan : Submodule.span K[X] (Set.range R) = PaleyRows.rowModule (stage V 5 2)) :
    marked x (fun i => (pack 5 3 (R i)).1) (fun i => (pack 5 3 (R i)).2) := by
  intro z i
  have hm := PaleyRows.row_mem hspan i
  have hp := stage_parts M.hp M.he M.hd M.support M.vanish hm
  have hv := (stage_row M.hp M.hd M.support M.vanish (j := 2) (by decide) (by decide) hm).2 z
  exact hp.mark (by decide) 25 (x z) hv

variable [CharP K 5]

private lemma explicit_fibre {A B : I 5 63 → K[X]}
    (M : Marks (pairs 125 A B) x 5 3 63)
    (P : Representation 5 3 63 x ε A B)
    (hxy : ∀ i j, (x i-x j)^63 = ε i * ε j * (x i^125 - x j^125)^63)
    {r : ℕ} {R : Fin r → K[X][Y]}
    (hspan : Submodule.span K[X] (Set.range R) = PaleyRows.rowModule (stage (pairs 125 A B) 5 2)) :
    OffCenter x (fun i => (pack 5 3 (R i)).1) (fun i => (pack 5 3 (R i)).2) := by
  intro F h hker i z hz hF
  have he : (x i^(5^(3-1)))^5 = x i^125 :=
    (pow_mul (x i) (5^(3-1)) 5).symm
  have hv := last_off_center (R := R) (h := h) (F := F) M.hp M.he (by decide) M.hd M.hx
    M.size hxy P.supA P.supB P.left P.slope hspan hker i z hz (by rw [he]; exact hF)
  rw [he] at hv
  exact hv

variable [IsAlgClosed K]

/-- A large final row sum forces at least five rows in the two-column space.
The small determinant then gives both a tighter height and a short relation. -/
private lemma excess_budget {V : Submodule K K[X]} [Module.Finite K V]
    (M : Marks V x 5 3 63) (hN : Fintype.card ι = 65)
    (hfix : ∀ i, x i ^ 15625 = x i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (x i) (x i ^ 125) = 0) → s.card ≤ 20)
    (hnoconst : ∀ R : K[X][Y], xdeg R ≤ 1 → R.natDegree ≤ 7 →
      (∀ i, R.evalEval (x i) (x i^25) = 0) → R = 0)
    {H : ℕ} (hsum : H + 27 + ranks V 5 1 ≤ 60) :
    H ≤ 23 ∧ (22 ≤ H → ¬ NoShort x (64 - 2*H)) := by
  by_cases h : 22 ≤ H
  · obtain ⟨m,hm,f,g,hf,hg,hinj,hmark⟩ := extract_stage M hN hnoconst
    have hd : Module.finrank K (Fin m → K) = m := by
      rw [Module.finrank_pi, Fintype.card_fin]
    have hpair := not_rank_one M.hx hN hfix hcap f g (by omega) hf hg hinj hmark
    obtain ⟨hdim,P,hP,hPx,hPy,hPm⟩ := rank_two_stage M.hx hN f g
      (fun w => ⟨(hf w).1,(hf w).2.1⟩) (fun w => ⟨(hg w).1,(hg w).2.1⟩) hinj hmark hpair
    obtain ⟨Q,hQ,hQx,hQy,hQm⟩ := fifth_pullback hP hPm
    refine ⟨by omega, fun _ hn => hQ (hn Q ?_ ?_ hQm)⟩ <;> omega
  exact ⟨by omega, fun h' => (h h').elim⟩

/-- The signed chart of size 65 over the quadratic extension of the field of
order 125 is incompatible with the fractional-linear agreement cap. -/
theorem q125 [DecidableEq K]
    (hN : Fintype.card ι = 65) (hx : Function.Injective x)
    (hfix : ∀ i, x i^(5^(3+3)) = x i)
    (hε : ∀ i, ε i * ε i = 1)
    (hxy : ∀ i j, (x i-x j)^63 = ε i * ε j * (x i^125 - x j^125)^63)
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) 125 → Cap 125 T.card) :
    False := by
  have hy : Function.Injective (fun i => x i ^ 125) := (iterateFrobenius_inj K 5 3).comp hx
  have hsize : 63 < Fintype.card ι := by omega
  obtain ⟨A,B,hA,hB,hl,_,ha,_,hab⟩ := exists_pairs (p := 5) (x := x) hy hsize hε hxy
  have M : Marks (pairs 125 A B) x 5 3 63 :=
    marks_pairs (p := 5) (e := 3) (by decide) (by decide) (by decide) hx hsize hA hB hl hab
  have P : Representation 5 3 63 x ε A B := ⟨hA,hB,hl,ha,hab⟩
  have hsmall := CubicInputs.hsmall hx hcap
  have hline := CubicInputs.hline hx hcap
  have hins := CubicInputs.hins hN hx hfix hxy hcap hA hB ha hab
  obtain ⟨h9,⟨r,hr,_,R,hspan,hpos,L,hsum⟩,hnoconst⟩ := setup125 M hN hfix hsmall
  have hm := explicit_mark M hspan
  have hoff := explicit_fibre M P hxy hspan
  rcases hr with rfl | rfl
  · obtain ⟨G,hG,hGx,hGy,hmarks,hfactor⟩ :=
      square_data hpos (by omega) L.left L.right L.columns hm hoff
    exact PaleyCurve.Cubic.finish₀ hN hx hfix hline hins hG hGx hGy hmarks hfactor
  · obtain ⟨hH,hshort⟩ := excess_budget M hN hfix hsmall hnoconst hsum
    obtain ⟨G,d,hG,hd,hGx,hGy,hout,hfactor,hw⟩ :=
      excess_data hx hN hH hshort L.total L.left L.right L.columns L.rows hm hoff
    exact PaleyCurve.Cubic.finish₁ hN hx hfix hline hins hε hxy hG hd hGx hGy hout hfactor hw

end PaleyClass

end
