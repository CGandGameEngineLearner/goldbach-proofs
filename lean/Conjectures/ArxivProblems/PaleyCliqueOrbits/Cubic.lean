import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap

/-!
# Equality in degree three

The degree budgets count compatible graph components and their
residual incidence capacity. Near equality the individual residue
classes and the multiplicities of components both matter.
-/

noncomputable section

namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyShift PaleyDigits Module

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma setup_ladder {D R : ℕ → ℕ} {N : ℕ} (hL : Ladder 5 3 D R)
    (hN : N = 64) (he : N + D 2 + 10*R 2 ≤ 150) :
    9 ≤ R 1 ∧ 27 + R 1 ≤ D 2 ∧ (R 2 = 3 ∨ R 2 = 4 ∨ R 2 = 5) ∧
    125 < N + D 2 + 10 * R 2 ∧ (R 2 = 5 → R 1 = 9) := by
  have h9 : 9 ≤ R 1 := hL.first_rank (by decide) (by decide)
  have h27 : 27 ≤ D 1 := hL.first
  have hg : D 1 + R 1 ≤ D 2 := by
    have h := hL.grow 1 le_rfl (by decide)
    rw [show spare 5 1 = 1 by decide, one_mul] at h
    exact h
  have hb : D 2 ≤ 14 * R 2 := hL.rank 2 (by decide) (by decide)
  exact ⟨h9, by omega, by omega, by omega, by omega⟩

private lemma setup_numbers {K ι : Type*} [Field K] [CharP K 5] [Fintype ι]
    {x : ι → K} {V : Submodule K K[X]} [Module.Finite K V]
    (M : Marks V x 5 3 63) (hN : Fintype.card ι = 64) :
    9 ≤ ranks V 5 1 ∧ 27 + ranks V 5 1 ≤ dims V 5 2 ∧
    (ranks V 5 2 = 3 ∨ ranks V 5 2 = 4 ∨ ranks V 5 2 = 5) ∧
    125 < Fintype.card ι + dims V 5 2 + 10 * ranks V 5 2 ∧ (ranks V 5 2 = 5 → ranks V 5 1 = 9) := by
  have hn : Fintype.card ι ≤ (5+1)/2 * 5^(3-1) := by omega
  have he := rank_excess M.hp M.he M.hd M.support M.vanish M.hx hn
  exact setup_ladder M.ladder hN he


/-- The last stage can now have rank five, but only when the first rank is nine. -/
theorem setup125 {K ι : Type*} [Field K] [CharP K 5] [Fintype ι]
    {x : ι → K} {V : Submodule K K[X]} [Module.Finite K V]
    (M : Marks V x 5 3 63) (hN : Fintype.card ι = 64) :
    9 ≤ ranks V 5 1 ∧
    (∃ r : ℕ, (r=3 ∨ r=4 ∨ r=5) ∧ (r=5 → ranks V 5 1=9) ∧ ranks V 5 2 = r ∧
      ∃ R : Fin r → K[X][Y],
        Submodule.span K[X] (Set.range R) = PaleyRows.rowModule (stage V 5 2) ∧
        (∀ i, 0 < xdeg (R i)) ∧
        LastRows x (fun z => x z^125)
          (fun i => (pack 5 3 (R i)).1) (fun i => (pack 5 3 (R i)).2)
          (fun i => xdeg (R i)) (∑ i, xdeg (R i)) ∧
        (∑ i, xdeg (R i)) + 27 + ranks V 5 1 ≤ 15*r) := by
  obtain ⟨h9,hg,hr,how,h5⟩ := setup_numbers M hN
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
  exact ⟨h9, _, hr, h5, rfl, R, hs, hpos, hrows, hsum⟩

end PaleyClass.Cubic.Boundary
end

/-! Reuse the first-stage coordinates of our gap proof here without
assuming the absence of short graphs or independence under shifts. -/

noncomputable section

namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyShift PaleyDigits Module

variable {K ι : Type*} [Field K] {V : Submodule K K[X]} {x : ι → K}

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def low_digit_slot (n : ℕ) : Prop := n ≤ 37 ∧ n % 25 ≤ 12 ∧ n % 5 ≤ 2

private lemma digit_slot {a k : ℕ} (ha : a < 5)
    (h : a + 5*k ∈ J 5 63 ∨ ∃ j ∈ J 5 63, a + 5*k = j + 5^3) :
    low_digit_slot k := by
  have hs {j : ℕ} (hj : j ∈ J 5 63) : j / 5 ≤ 12 ∧ (j/5) % 5 ≤ 2 := by
    have h₁ : j / 5 ∈ J 5 12 := (J_split.mp hj).2
    exact ⟨J_le h₁,(J_split.mp h₁).1⟩
  unfold low_digit_slot
  rcases h with h|⟨j,hj,he⟩
  · have := hs h
    omega
  · have := hs hj
    omega

private lemma stage_support (hV : Supported V 5 3 63)
    {P : K[X][Y]}
    (h : P ∈ PaleyRows.rowModule (stage V 5 1)) {n : ℕ} (hn : P.coeff n ≠ 0) :
    low_digit_slot n := by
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
    (k i : ℕ) (hi : i ∈ (coord k P).support) : low_digit_slot i := by
  apply stage_support hV h
  intro he
  apply Polynomial.mem_support_iff.mp hi
  change ((swap P).coeff k).coeff i = 0
  rw [coeff_swap, he, coeff_zero]

private lemma split_coordinate {P : K[X]} (hp : ∀ i ∈ P.support, low_digit_slot i) :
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

/-- The two-column representation before any shifts, allowing a rank-five last stage. -/
theorem extract_stage {K ι : Type*} [Field K] [CharP K 5] [Fintype ι]
    {x : ι → K} {V : Submodule K K[X]} [Module.Finite K V]
    (M : PaleyShift.Marks V x 5 3 63) (_hN : Fintype.card ι = 64) :
    ∃ m : ℕ, 27 ≤ m + 2*PaleyShift.ranks V 5 1 ∧
      ∃ f g : (Fin m → K) →ₗ[K] K[X][Y],
        (∀ w, xdeg (f w) ≤ 12 ∧ (f w).natDegree ≤ 1 ∧
          ∀ n i, i ∈ ((f w).coeff n).support → i % 5 ≤ 2) ∧
        (∀ w, xdeg (g w) ≤ 12 ∧ (g w).natDegree ≤ 1 ∧
          ∀ n i, i ∈ ((g w).coeff n).support → i % 5 ≤ 2) ∧
        (∀ a, collapse 25 (f a) = 0 → collapse 25 (g a) = 0 → a = 0) ∧
        (∀ a i, (collapse 25 (f a)).eval (x i ^ 5) +
          x i * (collapse 25 (g a)).eval (x i ^ 5) = 0) := by
  obtain ⟨m,hm,L,hL,hfit⟩ := first_family M
  let U := fun k => (coord k).comp L
  let R := fun k => (blocks 25).comp (U k)
  have hs (k : ℕ) (a : Fin m → K) : ∀ i ∈ (U k a).support, low_digit_slot i :=
    coord_support M.support (hfit a).1 k
  have hv (a : Fin m → K) (i : ι) :
      (U 0 a).eval (x i^5) + x i * (U 1 a).eval (x i^5) = 0 :=
    coord_mark (hfit a).2
      ((stage_row M.hp M.hd M.support M.vanish (by decide) (by decide) (hfit a).1).2 i)
  have hz (a : Fin m → K) (h₀ : U 0 a = 0) (h₁ : U 1 a = 0) : a = 0 :=
    hL ((coord_zero (hfit a).2 h₀ h₁).trans (map_zero _).symm)
  have hc (k : ℕ) (a : Fin m → K) : collapse 25 (R k a) = U k a :=
    blocks_eval _ _
  refine ⟨m,hm,R 0,R 1,fun a => split_coordinate (hs 0 a),fun a =>
    split_coordinate (hs 1 a),?_,?_⟩
  · intro a h₀ h₁
    rw [hc] at h₀ h₁
    exact hz a h₀ h₁
  · intro a i
    rw [hc,hc]
    exact hv a i

end PaleyClass.Cubic.Boundary

end

/-! Dimension bounds for linear graph relations at 64 marks. -/

noncomputable section
namespace PaleyClass.Cubic.Boundary
open Polynomial Polynomial.Bivariate PaleyCurve Finset FieldGraph

variable {K ι : Type*} [Field K] [Fintype ι] {x : ι → K}

private lemma two_small {r H : ℕ} (hr : 3 ≤ r) (hH : H < 9*(r-1))
    (d : Fin r → ℕ) (hd : ∑ i, d i ≤ H) :
    ∃ i, d i ≤ 8 ∧ ∃ j, d j ≤ 8 ∧ i ≠ j := by
  let a := univ.filter fun i => d i ≤ 8
  let b := univ.filter fun i => ¬ d i ≤ 8
  have hsum : b.card * 9 ≤ H := by
    calc
      _ = ∑ _i ∈ b, 9 := by simp
      _ ≤ ∑ i ∈ b, d i := sum_le_sum (fun i hi => by
        have := (mem_filter.mp hi).2
        omega)
      _ ≤ ∑ i, d i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ H := hd
  have hc : a.card + b.card = r := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun i => d i ≤ 8))
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < a.card by omega)
  exact ⟨i,(mem_filter.mp hi).2,j,(mem_filter.mp hj).2,hij⟩

private lemma scalar_of_division {P F : K[X][Y]} (hP : P ≠ 0) (hF : F ≠ 0)
    (hn : P.natDegree ≤ F.natDegree) (hd : F ∣ P) :
    ∃ c : K[X], c ≠ 0 ∧ P = c • F := by
  obtain ⟨Q,rfl⟩ := hd
  have hQ := right_ne_zero_of_mul hP
  rw [natDegree_mul hF hQ] at hn
  have he := eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)
  refine ⟨Q.coeff 0,fun e => hQ (he.trans (by rw [e,map_zero])),?_⟩
  rw [smul_eq_C_mul,mul_comm]
  exact congrArg (fun a => a*F) he

/-- Every relation in bidegree at most (8,7) is a multiple of the
primitive graph through the marks. -/
private lemma commonGraph [CharP K 5] (hz : Function.Injective x) (hfix : ∀ i, x i ^ 15625 = x i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (x i) (x i ^ 125) = 0) → s.card ≤ 20)
    (hc : Fintype.card ι = 64)
    {R : K[X][Y]} (hn : R ≠ 0) (hx : xdeg R ≤ 1) (hy : R.natDegree ≤ 7)
    (he : ∀ i, R.evalEval (x i) (x i^25) = 0) :
    ∃ F : K[X][Y], F ≠ 0 ∧ xdeg F = 1 ∧ ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 8 →
      P.natDegree ≤ 7 → (∀ i, P.evalEval (x i) (x i^25) = 0) →
      ∃ c : K[X], c ≠ 0 ∧ P = c • F := by
  have hm (i : ι) (_ : i ∈ (univ : Finset ι)) := he i
  have hx' : xdeg R = 1 := by
    by_contra hne
    have := pure_left (inj25 hz) hn (by omega : xdeg R = 0) hm
    rw [card_univ,hc] at this
    omega
  obtain ⟨F,t,hf,hfx,hfy,ht,hcard⟩ := FieldGraph.reduce (inj25 hz) hn hx' hm
  rw [card_univ,hc] at hcard
  have hyf : F.natDegree = 7 := by
    by_contra heq
    have hle : F.natDegree ≤ 6 := by omega
    have hlim := part25 hz hfix hcap hf hfx hle ht
    by_cases h6 : F.natDegree = 6
    · rw [h6] at hlim
      omega
    have := Nat.pow_le_pow_left (show F.natDegree ≤ 5 by omega) 2
    omega
  have hct : 64 ≤ t.card := by omega
  refine ⟨F,hf.ne_zero,hfx,?_⟩
  intro P hp hp₁ hp₂ hp₃
  apply scalar_of_division hp hf.ne_zero (hp₂.trans_eq hyf.symm)
  apply divides_of_many hf (by omega) hz.injOn ht (fun j _ => hp₃ j)
  rw [hyf,hfx,mul_one]
  omega

/-- If all 64 marks lie on a graph of degree seven, every row of first
degree at most eight contains that graph. Only one independent row of
this kind is possible. -/
theorem noConstant [CharP K 5] (hz : Function.Injective x) (hfix : ∀ i, x i ^ 15625 = x i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (x i) (x i ^ 125) = 0) → s.card ≤ 20)
    (hc : Fintype.card ι = 64) {r H : ℕ} (hr : 3 ≤ r) (hH : H < 9*(r-1))
    (g : Fin r → K[X][Y]) (hg : LinearIndependent K[X] g)
    (hgy : ∀ i, (g i).natDegree ≤ 7) (hgx : ∑ i, xdeg (g i) ≤ H)
    (hge : ∀ i j, (g i).evalEval (x j) (x j^25) = 0)
    (R : K[X][Y]) (hx : xdeg R ≤ 1) (hy : R.natDegree ≤ 7)
    (he : ∀ i, R.evalEval (x i) (x i^25) = 0) : R = 0 := by
  by_contra hn
  obtain ⟨F,_,_,hF⟩ := commonGraph hz hfix hcap hc hn hx hy he
  obtain ⟨i,hi,j,hj,hij⟩ := two_small hr hH _ hgx
  obtain ⟨a,_,hai⟩ := hF _ (hg.ne_zero i) hi (hgy i) (hge i)
  obtain ⟨b,hb,hbj⟩ := hF _ (hg.ne_zero j) hj (hgy j) (hge j)
  exact hij (hg.eq_of_smul_apply_eq_smul_apply b a i j hb (by rw [hai,hbj,smul_comm]))

/-- At most one independent bidegree-(1,7) relation survives. -/
theorem oneConstant [CharP K 5] (hz : Function.Injective x) (hfix : ∀ i, x i ^ 15625 = x i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (x i) (x i ^ 125) = 0) → s.card ≤ 20)
    (hc : Fintype.card ι = 64) :
    ∃ L : K[X][Y] →ₗ[K] K, ∀ R : K[X][Y], xdeg R ≤ 1 → R.natDegree ≤ 7 →
      (∀ i, R.evalEval (x i) (x i^25) = 0) → L R = 0 → R = 0 := by
  by_cases h : ∃ R : K[X][Y], R ≠ 0 ∧ xdeg R ≤ 1 ∧ R.natDegree ≤ 7 ∧
      ∀ i, R.evalEval (x i) (x i^25) = 0
  · obtain ⟨R,hn,hx,hy,he⟩ := h
    obtain ⟨F,hF,hfx,hd⟩ := commonGraph hz hfix hcap hc hn hx hy he
    have hcoeff : ∃ i j, (F.coeff i).coeff j ≠ 0 := by
      by_contra! hh
      apply hF
      ext i j
      rw [hh,coeff_zero,coeff_zero]
    obtain ⟨i,j,hij⟩ := hcoeff
    let L : K[X][Y] →ₗ[K] K :=
      { toFun := fun P => (P.coeff i).coeff j
        map_add' := by intro P Q; simp
        map_smul' := by intro r P; simp }
    refine ⟨L,?_⟩
    intro P hx' hy' he' hl
    by_contra hp
    obtain ⟨c,hc',hpc⟩ := hd P hp (by omega) hy' he'
    rw [smul_eq_C_mul] at hpc
    have hn' : C c ≠ (0 : K[X][Y]) := C_ne_zero.mpr hc'
    have heq : xdeg P = c.natDegree + 1 := by
      rw [hpc,← hfx,xdeg,map_mul,
        natDegree_mul ((map_ne_zero_iff _ swap.injective).mpr hn')
          ((map_ne_zero_iff _ swap.injective).mpr hF),
        swap_C,natDegree_map_eq_of_injective C_injective]
      rfl
    have hc0 := eq_C_of_natDegree_eq_zero (show c.natDegree = 0 by omega)
    change (P.coeff i).coeff j = 0 at hl
    rw [hpc,coeff_C_mul,hc0,coeff_C_mul] at hl
    exact hc' (hc0.trans (by rw [(mul_eq_zero.mp hl).resolve_right hij,map_zero]))
  · refine ⟨0,?_⟩
    intro R hx hy he _
    by_contra hn
    exact h ⟨R,hn,hx,hy,he⟩

end PaleyClass.Cubic.Boundary
end

/-!
# Rank at the boundary in the field of 125² elements

The short row requires more than 62 marks. When the multiplier has second
degree at most one, its collapsed polynomial has no terms in degrees three
or four. This saves the additional mark needed for the graph bound of 61.
-/

noncomputable section
namespace PaleyClass.Cubic.Boundary
open Polynomial Polynomial.Bivariate PaleyCurve Finset FieldGraph Module

section

variable {K ι W : Type*} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
variable {x : ι → K} {f g : W →ₗ[K] K[X][Y]}

private lemma reference64 [Fintype ι] [CharP K 5] (hx : Function.Injective x) (hN : Fintype.card ι = 64)
    (hm : 5 ≤ finrank K W) (hf : narrow f) (hg : narrow g)
    (hinj : ∀ a, collapse 25 (f a) = 0 → collapse 25 (g a) = 0 → a = 0)
    (hmark : ∀ a i, (collapse 25 (f a)).eval (x i ^ 5) +
      x i * (collapse 25 (g a)).eval (x i ^ 5) = 0)
    (hw : ∀ a b, column f 1 a * column g 1 b = column g 1 a * column f 1 b) :
    ∃ a, column f 0 a * column g 1 a ≠ column g 0 a * column f 1 a := by
  classical
  obtain ⟨a,ha,hd,he⟩ := low_pair hm hf hg hw
  set U := collapse 25 (f a)
  set V := collapse 25 (g a)
  have hu : U = column f 0 a + X^25 * column f 1 a := collapse_affine (hf a).2.1
  have hv : V = column g 0 a + X^25 * column g 1 a := collapse_affine (hg a).2.1
  let A := spread (column f 1 a) (column g 1 a)
  have hA : A ≠ 0 := by
    intro h
    obtain ⟨h1,h2⟩ := spread_zero h
    rw [h1,mul_zero,add_zero] at hu
    rw [h2,mul_zero,add_zero] at hv
    have hz : spread U V = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
      · intro i
        rw [spread_eval]
        exact hmark a i
      rw [hu,hv,hN]
      exact (spread_degree (column_degree hf 0 a) (column_degree hg 0 a)).trans_lt (by decide)
    exact ha (hinj a (spread_zero hz).1 (spread_zero hz).2)
  refine ⟨a,?_⟩
  intro hc
  have hcross : column g 1 a * U = column f 1 a * V := by
    rw [hu,hv]
    linear_combination hc
  let t := univ.filter fun i => A.eval (x i) = 0
  let s := univ.filter fun i => ¬ A.eval (x i) = 0
  have ht : t.card ≤ 31 := (roots_le hx hA
    (fun _ hi => (mem_filter.mp hi).2)).trans (spread_degree hd he)
  have hvan (i : ι) (hi : i ∈ s) : U.eval (x i^5) = 0 ∧ V.eval (x i^5) = 0 := by
    have hr : A.eval (x i) ≠ 0 := (mem_filter.mp hi).2
    rw [show A = spread _ _ from rfl,spread_eval] at hr
    have h₁ := congrArg (eval (x i^5)) hcross
    rw [eval_mul,eval_mul] at h₁
    have h₂ : U.eval (x i^5) + x i*V.eval (x i^5) = 0 := hmark a i
    constructor
    · apply mul_left_cancel₀ hr
      linear_combination x i * h₁ + (column f 1 a).eval (x i^5) * h₂
    · apply mul_left_cancel₀ hr
      linear_combination -h₁ + (column g 1 a).eval (x i^5) * h₂
  have hxi : Function.Injective (fun i => x i^5) := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (iterateFrobenius_inj K 5 1).comp hx
  have hs : s.card ≤ 31 := by
    by_cases h : U = 0
    · have hn : V ≠ 0 := fun e => ha (hinj _ h e)
      exact (roots_le hxi hn (fun i hi => (hvan i hi).2)).trans (short_column hg he)
    · exact (roots_le hxi h (fun i hi => (hvan i hi).1)).trans (short_column hf hd)
  have : t.card + s.card = 64 := by
    simpa only [card_univ,hN] using card_filter_add_card_filter_not (s := univ)
      (fun i => A.eval (x i) = 0)
  omega

variable {H : Four → K[X][Y]} {c : W →ₗ[K] K[X][Y]}

private lemma many_core64 [CharP K 5] [Fintype ι]
    {x : ι → K} (hx : Function.Injective x) (hN : Fintype.card ι = 64)
    (hm : 5 ≤ finrank K W) (hf : narrow f) (hg : narrow g)
    (hmark : ∀ a i, (collapse 25 (f a)).eval (x i ^ 5) +
      x i * (collapse 25 (g a)).eval (x i ^ 5) = 0)
    (he : ∀ i w, lifted hf hg i w = H i * c w)
    (hi : Function.Injective c) {a : W} (ha : a ≠ 0) {b : ℕ}
    (hb : ∀ w, xdeg (c w) ≤ 2 ∧ (c w).natDegree ≤ b) :
    ∃ s : Finset ι, 66 ≤ s.card + 5*b ∧ (b = 1 → 62 ≤ s.card) ∧ ∀ i ∈ s, core H (x i) = 0 := by
  classical
  have hi' : Function.Injective (compress c) := by
    intro w v h
    apply hi
    exact collapse_inj ((hb w).1.trans_lt (by decide : 2 < 5))
      ((hb v).1.trans_lt (by decide)) h
  have hdeg (w) : (compress c w).natDegree ≤ 2+5*b :=
    (collapse_degree _ _).trans (Nat.add_le_add (hb w).1 (Nat.mul_le_mul_left 5 (hb w).2))
  obtain ⟨w,hw,hd⟩ := low_degree (compress c) hi' ⟨a,(map_ne_zero_iff _ hi').mpr ha⟩ hdeg
  have hx' : Function.Injective (fun i => x i ^ 5) := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (iterateFrobenius_inj K 5 1).comp hx
  let ok i := core H (x i) = 0
  have ht : (univ.filter (fun i => ¬ok i)).card ≤ (compress c w).natDegree := by
    apply roots_le hx' hw
    intro i h
    exact (mul_eq_zero.mp ((core_eval hf hg he w _).symm.trans (hmark w i))).resolve_right
      (mem_filter.mp h).2
  have := card_filter_add_card_filter_not (s := univ) ok
  rw [card_univ,hN] at this
  refine ⟨univ.filter ok,by omega,?_,fun _ h => (mem_filter.mp h).2⟩
  intro h
  subst b
  have hd' : (compress c w).natDegree ≤ 2 := by
    have h₀ := (coeff_bound (c w) 0).trans (hb w).1
    have he : compress c w = (c w).coeff 0 + X^5*(c w).coeff 1 := by
      change collapse 5 (c w) = _
      conv_lhs => rw [affine_of_degree (hb w).2]
      rw [affineForm,map_add,map_mul,collapse_C,collapse_C,collapse_X]
    by_cases hn : (c w).coeff 1 = 0
    · rwa [he,hn,mul_zero,add_zero]
    have ht' := natDegree_sub_le (compress c w) ((c w).coeff 0)
    rw [show compress c w - (c w).coeff 0 = X^5*(c w).coeff 1 from
      sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _)),
      natDegree_mul (pow_ne_zero 5 X_ne_zero) hn,natDegree_X_pow] at ht'
    omega
  omega

end

theorem not_rank_one {K ι W : Type*} [Field K] [IsAlgClosed K] [CharP K 5] [Fintype ι]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    {x : ι → K} (hx : Function.Injective x) (hN : Fintype.card ι = 64)
    (hfix : ∀ i, x i ^ 15625 = x i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (x i) (x i ^ 125) = 0) → s.card ≤ 20)
    (f g : W →ₗ[K] K[X][Y]) (hm : 5 ≤ Module.finrank K W)
    (hf : ∀ w, xdeg (f w) ≤ 12 ∧ (f w).natDegree ≤ 1 ∧
      ∀ n i, i ∈ ((f w).coeff n).support → i % 5 ≤ 2)
    (hg : ∀ w, xdeg (g w) ≤ 12 ∧ (g w).natDegree ≤ 1 ∧
      ∀ n i, i ∈ ((g w).coeff n).support → i % 5 ≤ 2)
    (hinj : ∀ a, collapse 25 (f a) = 0 → collapse 25 (g a) = 0 → a = 0)
    (hmark : ∀ a i, (collapse 25 (f a)).eval (x i ^ 5) +
        x i * (collapse 25 (g a)).eval (x i ^ 5) = 0) :
    ∃ a b, wedge (collapse 25 (f a)) (collapse 25 (g a))
      (collapse 25 (f b)) (collapse 25 (g b)) ≠ 0 := by
  classical
  by_contra! hw
  have hf' : narrow f := hf
  have hg' : narrow g := hg
  obtain ⟨a,ha⟩ := reference64 hx hN hm hf' hg' hinj hmark
    (fun r s => (three_equalities hf' hg' r s (hw r s)).2.2)
  have hn : a ≠ 0 := by
    intro hz
    apply ha
    simp [hz]
  have hl : ∃ i, lifted hf' hg' i a ≠ 0 := by
    by_contra! h
    exact hn (lift_inj hf' hg' hinj a h)
  obtain ⟨H,c,hc,hh,he⟩ := common_direction (lifted hf' hg') (lift_inj hf' hg' hinj)
    hl (proportional hf' hg' ha (hw a))
  obtain ⟨z,hz⟩ := core_not_zero hf' hg' hinj he hn
  have hd (i : Four) (w : W) : xdeg (H i*c w) ≤ 2 ∧ (H i*c w).natDegree ≤ 2 := by
    rw [← he]
    exact lifted_degree hf' hg' i w
  rcases direction_cases hm hc hh hd with ⟨hH,hb⟩|⟨hH,hb⟩
  · obtain ⟨P,h₁,h₂,hp⟩ := as_graph125 hH
    have hne : P ≠ 0 := fun h => hz (by rw [← hp,h,evalEval_zero])
    obtain ⟨s,hs,_,ht⟩ := many_core64 hx hN hm hf' hg' hmark he hc hn hb
    have hlim := graph125 hx hfix hcap P hne h₁ h₂ s (fun i hit => (hp _).trans (ht i hit))
    omega
  · obtain ⟨P,h₁,h₂,hp⟩ := as_graph25 hH
    have hne : P ≠ 0 := fun h => hz (by rw [← hp,h,evalEval_zero])
    obtain ⟨s,_,hs,ht⟩ := many_core64 hx hN hm hf' hg' hmark he hc hn hb
    have hlim := graph25 hx hfix hcap P hne h₁ h₂ s (fun i hit => (hp _).trans (ht i hit))
    have := hs rfl
    omega

end PaleyClass.Cubic.Boundary
end

noncomputable section

namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyCurve

variable {K ι : Type*} [Field K] {x : ι → K}

/-- The auxiliary vector after cancelling the zeros outside the determinant
gives a shorter equation or an improved right kernel. -/
def CrossProperty (x : ι → K) (G : K[X][Y]) (w : Fin 3 → K[X]) : Prop :=
  ∀ F : K[X][Y], Irreducible F → xdeg F = 2 → F.natDegree = 2 → F ∣ G →
    ∀ (P : K[X]) (z : Fin 3 → K[X]), P ≠ 0 → (∀ j, w j = P * z j) →
      (∀ j, (z j).natDegree ≤ 5) →
      (∀ i, F.evalEval (x i) ((x i)^125) = 0 → ∃ j, (z j).eval (x i) ≠ 0) →
      (∀ i, F.evalEval (x i) ((x i)^125) = 0 →
        ∑ j : Fin 3, (z j).eval (x i) * (x i ^ 25)^j.val = 0) →
      (∃ h : Fin 3 → K[X][Y], (∃ j, ¬ F ∣ h j) ∧
        (∀ j, xdeg (h j) ≤ 10) ∧ (∀ j, (h j).natDegree ≤ 1) ∧
        ∀ i u, F.evalEval u ((x i)^125) = 0 →
          ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval u ((x i)^125) = 0) ∨
      (∃ p : Fin 3 → K[X], (∃ j, p j ≠ 0) ∧ (∀ j, (p j).natDegree ≤ 4) ∧
        ∀ i, F.evalEval (x i) ((x i)^125) = 0 →
          ∑ j : Fin 3, (p j).eval (x i) * (x i ^ 25)^j.val = 0)

end PaleyClass.Cubic.Boundary

end

noncomputable section

namespace PaleyCurve.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset Module

variable {K ι : Type*} [Field K] [CharP K 5]


/- Private fifth-power pullback lemmas from PaleyCurve/Exceptional.lean
are included so the equality proof can use the verified gap modules. -/
private def pulled (w : Fin 3 → K[X]) : K[X][Y] :=
  ∑ j : Fin 3, C ((w j)^5) * Y^j.val

private lemma pull_nondiv {F : K[X][Y]} {w : Fin 3 → K[X]}
    (hF : Irreducible F) (hFx : xdeg F = 2) (hFy : F.natDegree = 2)
    (hsep : (swap F).derivative ≠ 0) (hw : ∃ j, w j ≠ 0) : ¬ F ∣ pulled w := by
  intro h
  obtain ⟨j,hj⟩ := hw
  have he := Fibre.extract hF (by omega) hsep Fin.val Fin.val_injective
    (fun k : Fin 3 => show k.val < 5 by omega) univ (fun k => C ((w k)^5))
    (fun k => by
      rw [map_pow C, map_pow (swap (R := K)), derivative_pow, CharP.cast_eq_zero K[X] 5]
      simp)
    (fun _ => derivative_C) h j (mem_univ _)
  have hle := natDegree_le_of_dvd he (C_ne_zero.mpr (pow_ne_zero 5 hj))
  rw [natDegree_C, hFy] at hle
  omega

omit [CharP K 5] in
private lemma pulled_deg {w : Fin 3 → K[X]} {a : ℕ} (hw : ∀ j, (w j).natDegree ≤ a) :
    xdeg (pulled w) ≤ 5*a ∧ (pulled w).natDegree ≤ 2 := by
  constructor
  · rw [xdeg, pulled, map_sum]
    apply natDegree_sum_le_of_forall_le
    intro j _
    rw [map_mul, swap_C, map_pow, swap_Y, ← map_pow]
    apply natDegree_mul_le.trans
    rw [natDegree_C, add_zero]
    exact natDegree_map_le.trans (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hw j)))
  · apply natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    rw [natDegree_C, natDegree_X_pow, zero_add]
    omega

private lemma pulled_eval (w : Fin 3 → K[X]) (a : K) :
    (pulled w).evalEval a (a^125) = (∑ j : Fin 3, (w j).eval a * (a^25)^j.val)^5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [pulled, evalEval_finsetSum, sum_pow_char]
  apply sum_congr rfl
  intro j _
  rw [evalEval_mul, evalEval_C, eval_pow, evalEval_pow, evalEval_X, mul_pow]
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  congr 2
  ring

omit [CharP K 5] in
private lemma primitive_vector (w : Fin 3 → K[X]) (hw : ∃ j, w j ≠ 0) :
    ∃ P : K[X], P ≠ 0 ∧ ∃ z : Fin 3 → K[X],
      (∀ j, w j = P * z j) ∧ (∀ a, ∃ j, (z j).eval a ≠ 0) := by
  classical
  let P := univ.gcd w
  have hd (j) : P ∣ w j := Finset.gcd_dvd (mem_univ _)
  obtain ⟨i, hi⟩ := hw
  choose z hz using hd
  have hP : P ≠ 0 := left_ne_zero_of_mul (show P * z i ≠ 0 by rwa [← hz])
  refine ⟨P, hP, z, hz, ?_⟩
  intro a
  by_contra! hall
  have he : P * (X-C a) ∣ P := by
    apply Finset.dvd_gcd
    intro j _
    rw [hz]
    exact mul_dvd_mul_left P (dvd_iff_isRoot.mpr (hall j))
  have := natDegree_le_of_dvd he hP
  rw [natDegree_mul hP (X_sub_C_ne_zero _), natDegree_X_sub_C] at this
  omega

variable [Fintype ι] [DecidableEq K]

omit [CharP K 5] in
private lemma root_count {x : ι → K} (hx : Function.Injective x)
    {A : K[X]} (ha : A ≠ 0) :
    (univ.filter (fun i => A.eval (x i) = 0)).card ≤ A.natDegree := by
  let E := univ.filter (fun i => A.eval (x i) = 0)
  by_contra! ho
  apply ha
  exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (hx.injOn (s := ↑E)).injective
    (fun i => (mem_filter.mp i.property).2) (by simpa [E] using ho)

omit [Fintype ι] [DecidableEq K] in
private lemma pull_limit {x : ι → K} (hx : Function.Injective x)
    {F : K[X][Y]} (hF : Irreducible F) (hFx : xdeg F = 2) (hFy : F.natDegree = 2)
    {S : Finset ι} (hmark : ∀ i ∈ S, F.evalEval (x i) ((x i)^125) = 0)
    {z : Fin 3 → K[X]} (hz : ∃ j, z j ≠ 0) {a : ℕ}
    (hzdeg : ∀ j, (z j).natDegree ≤ a)
    (hzrel : ∀ i ∈ S, ∑ j : Fin 3, (z j).eval (x i) * (x i ^ 25)^j.val = 0) :
    S.card ≤ 10*a+4 := by
  have hsep : (swap F).derivative ≠ 0 := by
    have hf : (swap F).natDegree = 2 := hFx
    apply derivative_ne_of_small (p := 5) (by simpa using hF.ne_zero) <;> omega
  by_contra! hmany
  apply pull_nondiv hF hFx hFy hsep hz
  apply divides_of_many hF (by omega) hx.injOn hmark
  · intro i hi
    rw [pulled_eval, hzrel i hi, zero_pow (by decide : 5 ≠ 0)]
  obtain ⟨h₁,h₂⟩ := pulled_deg hzdeg
  rw [hFx,hFy]
  omega

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- At the boundary, a full-cardinality vector surviving the residual
intersection would still contradict the improved kernel estimate. -/
theorem exclude_exception [IsAlgClosed K] {x : ι → K} (hN : Fintype.card ι = 64)
    (hx : Function.Injective x) {F G : K[X][Y]}
    (hF : Irreducible F) (hFx : xdeg F = 2) (hFy : F.natDegree = 2)
    (h48 : (univ.filter (fun i => F.evalEval (x i) ((x i)^125) = 0)).card ≤ 48)
    (hG : G ≠ 0) (hGx : xdeg G ≤ 23) (hGy : G.natDegree ≤ 2) (hd : F ∣ G)
    (w : Fin 3 → K[X]) (hw : ∃ j, w j ≠ 0)
    (hwdeg : ∀ j, (w j).natDegree ≤ 23-xdeg G)
    (hout : ∀ i, G.evalEval (x i) ((x i)^125) ≠ 0 → ∀ j, (w j).eval (x i) = 0)
    (hrel : ∀ i, ∑ j : Fin 3, (w j).eval (x i) * (x i ^ 25)^j.val = 0)
    (hcross : PaleyClass.Cubic.Boundary.CrossProperty x G w) :
    False := by
  classical
  obtain ⟨R,hGR⟩ := hd
  have hR : R ≠ 0 := right_ne_zero_of_mul (hGR ▸ hG)
  have hdR : R.natDegree = 0 := by
    rw [hGR, natDegree_mul hF.ne_zero hR] at hGy
    omega
  obtain ⟨Q,rfl⟩ := natDegree_eq_zero.mp hdR
  have hQ : Q ≠ 0 := fun he => hR (by rw [he, map_zero])
  have hdeg : xdeg G = 2 + Q.natDegree := by
    rw [hGR, xdeg, map_mul, natDegree_mul (by simpa using hF.ne_zero) (by simpa using hR),
      swap_C, natDegree_map_eq_of_injective C_injective]
    exact congrArg (· + Q.natDegree) hFx
  obtain ⟨P,hP,z,hwz,hprim⟩ := primitive_vector w hw
  have hz : ∃ j, z j ≠ 0 := by
    obtain ⟨j,hj⟩ := hprim 0
    exact ⟨j,fun he => hj (by rw [he,eval_zero])⟩
  have hzdeg (j) : (z j).natDegree ≤ 23-xdeg G-P.natDegree := by
    by_cases hj : z j = 0
    · simp [hj]
    have h := hwdeg j
    rw [hwz, natDegree_mul hP hj] at h
    omega
  have hPdeg : P.natDegree ≤ 23-xdeg G := by
    obtain ⟨j,hj⟩ := hz
    have h := hwdeg j
    rw [hwz,natDegree_mul hP hj] at h
    omega
  let S := univ.filter (fun i => F.evalEval (x i) ((x i)^125) = 0)
  let E := S.filter (fun i => P.eval (x i) ≠ 0)
  have hcov : univ \ E ⊆ univ.filter (fun i => (P*Q).eval (x i) = 0) := by
    intro i hi
    rw [mem_filter, eval_mul, mul_eq_zero]
    refine ⟨mem_univ _, ?_⟩
    by_contra! hn
    have hg : G.evalEval (x i) ((x i)^125) = 0 := by
      by_contra hg
      obtain ⟨j,hj⟩ := hprim (x i)
      have hw' := hout i hg j
      rw [hwz, eval_mul] at hw'
      exact mul_ne_zero hn.1 hj hw'
    rw [hGR, evalEval_mul, evalEval_C] at hg
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, (mul_eq_zero.mp hg).resolve_right hn.2⟩, hn.1⟩)
  have hc := (card_le_card hcov).trans (root_count hx (mul_ne_zero hP hQ))
  rw [card_sdiff_of_subset (subset_univ _), card_univ, hN, natDegree_mul hP hQ] at hc
  have hvan (i : ι) (hi : i ∈ E) :
      ∑ j : Fin 3, (z j).eval (x i) * (x i ^ 25)^j.val = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (mem_filter.mp hi).2
    rw [Finset.mul_sum]
    simpa only [hwz, eval_mul, mul_assoc] using hrel i
  have hFm (i : ι) (hi : i ∈ S) := (mem_filter.mp hi).2
  have hcount : S.card ≤ 48 := h48
  have hES : E ⊆ S := filter_subset _ _
  have hle := card_le_card hES
  have hsmall := pull_limit hx hF hFx hFy
    (fun i hi => hFm i (hES hi)) hz hzdeg hvan
  have heq : E = S := eq_of_subset_of_card_le hES (by omega)
  rw [heq] at hvan
  have hzrel (i : ι) (hi : F.evalEval (x i) ((x i)^125) = 0) :=
    hvan i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  rcases hcross F hF hFx hFy ⟨C Q,hGR⟩ P z hP hwz (fun j => (hzdeg j).trans (by omega))
      (fun i _ => hprim (x i)) hzrel with ⟨h,hnz,hH,ha,hpt⟩|⟨p,hp,hb,hpt⟩
  · have hsep : (swap F).derivative ≠ 0 := by
      have hf : (swap F).natDegree = 2 := hFx
      apply derivative_ne_of_small (p := 5) (by simpa using hF.ne_zero) <;> omega
    have hy : Function.Injective (fun i => (x i)^25) :=
      (iterateFrobenius_inj K 5 2).comp hx
    have hpoint : ∀ i u, 0 = (0 : ℕ) ∨ u ≠ x i → F.evalEval u ((x i^25)^5) = 0 →
        ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval u ((x i^25)^5) = 0 := by
      simp only [← pow_mul]
      exact fun i u _ => hpt i u
    have hcost := Fibre.kernelEstimateCount K ι 5 (δ := 0) (by decide)
      (by decide) (by decide) hx hy hF (by omega) (by omega) hsep hnz hH ha hpoint
    rw [hN,hFx,hFy] at hcost
    omega
  · have := pull_limit hx hF hFx hFy hFm hp hb (fun i hi => hpt i (hFm i hi))
    omega

end PaleyCurve.Cubic.Boundary

end

noncomputable section

namespace PaleyCurve.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset Module

variable {K ι : Type*} [Field K] [IsAlgClosed K] [CharP K 5] [Fintype ι] [DecidableEq K]
  {x ε : ι → K}


local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/- The private factor count from PaleyCurve/Costs.lean is repeated under
a separate namespace so the equality case can use the verified theorem.
Here the kernel count has 64 samples. -/
private abbrev marked (x : ι → K) (G : K[X][Y]) :=
  univ.filter (fun i => G.evalEval (x i) ((x i)^125) = 0)

omit [IsAlgClosed K] [Fintype ι] [DecidableEq K] in
private lemma pow_injective (hx : Function.Injective x) (m : ℕ) :
    Function.Injective (fun i => (x i)^(5^m)) :=
  fun _ _ h => hx ((iterateFrobenius K 5 m).injective h)

omit [IsAlgClosed K] [CharP K 5] in
private lemma mark_eq (x : ι → K) (G : K[X][Y]) :
    PaleyRows.rowZeros univ x (fun i => (x i)^125) G = marked x G := by
  ext
  rw [PaleyRows.mem_rowZeros, marked, mem_filter]

omit [IsAlgClosed K] in
private lemma count_factors (hx : Function.Injective x)
    {G : K[X][Y]} (hG : G ≠ 0) {b : ℕ} (hb : 0 < b)
    (hmix : ∀ F : K[X][Y], Irreducible F → F ∣ G → 0 < xdeg F → 0 < F.natDegree →
      (marked x F).card ≤ xdeg F + b * F.natDegree) :
    (marked x G).card ≤ xdeg G + b * G.natDegree := by
  rw [← mark_eq, ← one_mul (xdeg G)]
  apply PaleyRows.card_rowZeros hG
  intro F hF hd
  rw [one_mul]
  by_cases hv : F.natDegree = 0
  · exact (PaleyRows.card_rowZeros_x hx.injOn hF.ne_zero hv).trans (Nat.le_add_right _ _)
  by_cases hu : xdeg F = 0
  · have hy : Function.Injective (fun i => (x i)^125) := pow_injective hx 3
    exact (PaleyRows.card_rowZeros_y hy.injOn hF.ne_zero hu).trans
      ((Nat.le_mul_of_pos_left _ hb).trans (Nat.le_add_left _ _))
  rw [mark_eq]
  exact hmix F hF hd (by omega) (by omega)

omit [IsAlgClosed K] in
private lemma unequal_budget (hx : Function.Injective x)
    (hperiod : ∀ i, x i ^ (5^(3+3)) = x i)
    {F : K[X][Y]} (hF : Irreducible F) (hv : 0 < F.natDegree)
    {B : ℕ} (hB : xdeg F ^ 2 + F.natDegree ^ 2 ≤ B)
    (he : xdeg F = F.natDegree → (marked x F).card ≤ B) :
    (marked x F).card ≤ B := by
  by_contra! ho
  have h := Signed.equal_degree (p := 5) (m := 3) (s := marked x F)
    hF rfl rfl hv hx hperiod (fun i hi => (mem_filter.mp hi).2) (hB.trans_lt ho)
  exact ho.not_ge (he h)

omit [DecidableEq K] in
private lemma fibre_cost (hN : Fintype.card ι = 64) (hx : Function.Injective x)
    {δ H : ℕ} (hδ : δ ≤ 1)
    {F : K[X][Y]} (hF : Irreducible F) (hu : 0 < xdeg F) (hv : 0 < F.natDegree)
    (hs : (swap F).derivative ≠ 0) {h : Fin 3 → K[X][Y]} (hnz : ∃ j, ¬ F ∣ h j)
    (hH : ∀ j, xdeg (h j) ≤ H) (ha : ∀ j, (h j).natDegree ≤ 2)
    (hp : ∀ i z, δ = 0 ∨ z ≠ x i → F.evalEval z ((x i)^125) = 0 →
          ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval z ((x i)^125) = 0) :
    xdeg F * 64 ≤ δ*64 + 5*H*F.natDegree + (3*F.natDegree + 12)*xdeg F := by
  have hy : Function.Injective (fun i => (x i)^25) := pow_injective hx 2
  have hpoint : ∀ i z, δ = 0 ∨ z ≠ x i → F.evalEval z ((x i^25)^5) = 0 →
          ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval z ((x i^25)^5) = 0 := by
    simp only [← pow_mul]
    exact hp
  have he := Fibre.kernelEstimateCount K ι 5 hδ (by decide) (by decide)
    hx hy hF hu hv hs hnz hH ha hpoint
  rw [hN] at he
  exact he

/-- The square pencil at q=125. At a simple separable mixed factor the
pointed pairing holds even at the mark in its own fiber, which rules out
equal projection degrees by the stronger resultant estimate. -/
theorem finish₀ (hN : Fintype.card ι = 64) (hx : Function.Injective x)
    (hperiod : ∀ i, x i ^ (5^(3+3)) = x i)
    (hline : ∀ F : K[X][Y], Irreducible F → xdeg F = 1 → F.natDegree = 1 →
      (univ.filter (fun i => F.evalEval (x i) ((x i)^125) = 0)).card ≤ 20)
    (hins : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F.natDegree ≤ 3 → (swap F).derivative = 0 →
      (univ.filter (fun i => F.evalEval (x i) ((x i)^125) = 0)).card ≤ xdeg F + 13*F.natDegree)
    {G : K[X][Y]} (hG : G ≠ 0) (hGx : xdeg G ≤ 9) (hGy : G.natDegree ≤ 3)
    (hmarks : ∀ i, G.evalEval (x i) ((x i)^125) = 0)
    (hfactor : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F ∣ G → ¬ F^2 ∣ G → F.natDegree ≤ 3 → (swap F).derivative ≠ 0 →
      ∃ h : Fin 3 → K[X][Y], (∃ j, ¬ F ∣ h j) ∧
        (∀ j, xdeg (h j) ≤ 8) ∧ (∀ j, (h j).natDegree ≤ 2) ∧
        ∀ i z, F.evalEval z ((x i)^125) = 0 →
          ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval z ((x i)^125) = 0) :
    False := by
  have cost (F : K[X][Y]) (hF : Irreducible F) (hd : F ∣ G)
      (hu : 0 < xdeg F) (hv : 0 < F.natDegree) :
      (marked x F).card ≤ xdeg F + 19*F.natDegree ∧
        (¬ F^2 ∣ G → (marked x F).card ≤ xdeg F + 13*F.natDegree) := by
    have hv' := (natDegree_le_of_dvd hd hG).trans hGy
    by_cases hr : F^2 ∣ G
    · have h₁ := (natDegree_le_of_dvd hr hG).trans hGy
      have h₂ := (natDegree_le_of_dvd (map_dvd (swap (R := K)) hr)
        (by simpa using hG)).trans hGx
      rw [natDegree_pow] at h₁
      rw [map_pow, natDegree_pow] at h₂
      change 2 * xdeg F ≤ 9 at h₂
      have hv₁ : F.natDegree = 1 := by omega
      have hu₄ : xdeg F ≤ 4 := by omega
      refine ⟨unequal_budget hx hperiod hF hv ?_ ?_, fun h => (h hr).elim⟩
      · rw [hv₁]
        nlinarith
      · intro he
        exact (hline F hF (by omega) hv₁).trans (by omega)
    have hsmall : (marked x F).card ≤ xdeg F + 13*F.natDegree := by
      by_cases hs : (swap F).derivative = 0
      · exact hins F hF hu hv hv' hs
      obtain ⟨h,hnz,hH,ha,hp⟩ := hfactor F hF hu hv hd hr hv' hs
      have hc := fibre_cost hN hx (δ := 0) (by decide) hF hu hv hs hnz hH ha
        (fun i z _ => hp i z)
      have hlt : xdeg F < F.natDegree := by
        nlinarith only [hc, Nat.mul_le_mul_right (xdeg F) hv',hu]
      apply unequal_budget hx hperiod hF hv
      · nlinarith only [Nat.pow_le_pow_left hlt.le 2, Nat.mul_le_mul_left F.natDegree hv',hu,hv]
      · exact fun he => (hlt.ne he).elim
    exact ⟨hsmall.trans (by omega), fun _ => hsmall⟩
  have full {H : K[X][Y]} (h : ∀ i, H.evalEval (x i) ((x i)^125) = 0) :
      (marked x H).card = 64 := by
    rw [show marked x H = univ from eq_univ_of_forall
      (fun i => mem_filter.mpr ⟨mem_univ _, h i⟩), card_univ, hN]
  have no_repeat (F : K[X][Y]) (hF : Irreducible F) (hv : 0 < F.natDegree) :
      ¬ F^2 ∣ G := by
    rintro ⟨R,hR⟩
    let H := F * R
    have hh : G = F * H := by rw [hR, pow_two, mul_assoc]
    have hH : H ≠ 0 := right_ne_zero_of_mul (hh ▸ hG)
    have hdiv : H ∣ G := hh.symm ▸ dvd_mul_left H F
    have hhy := hGy
    rw [hh, natDegree_mul hF.ne_zero hH] at hhy
    have hhx : xdeg H ≤ 9 :=
      (natDegree_le_of_dvd (map_dvd (swap (R := K)) hdiv) (by simpa using hG)).trans hGx
    have hvan (i : ι) : H.evalEval (x i) ((x i)^125) = 0 := by
      have hi := hmarks i
      rw [hh, evalEval_mul] at hi
      rcases mul_eq_zero.mp hi with hi | hi
      · rw [show H = F * R by rfl, evalEval_mul, hi, zero_mul]
      · exact hi
    have hc := count_factors hx hH (b := 19) (by decide)
      (fun J hJ hd hu hv => (cost J hJ (hd.trans hdiv) hu hv).1)
    rw [full hvan] at hc
    omega
  have hc := count_factors hx hG (b := 13) (by decide)
    (fun F hF hd hu hv => (cost F hF hd hu hv).2 (no_repeat F hF hv))
  rw [full hmarks] at hc
  omega

/-- The one-excess-row pencil. A degree-one primitive vector supplies
the extra relation needed in the only exceptional case. -/
theorem finish₁ (hN : Fintype.card ι = 64) (hx : Function.Injective x)
    (hperiod : ∀ i, x i ^ (5^(3+3)) = x i)
    (hline : ∀ F : K[X][Y], Irreducible F → xdeg F = 1 → F.natDegree = 1 →
      (univ.filter (fun i => F.evalEval (x i) ((x i)^125) = 0)).card ≤ 20)
    (hins : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F.natDegree ≤ 3 → (swap F).derivative = 0 →
      (univ.filter (fun i => F.evalEval (x i) ((x i)^125) = 0)).card ≤ xdeg F + 13*F.natDegree)
    (hε : ∀ i, ε i * ε i = 1)
    (hxy : ∀ i j, (x i-x j)^63 = ε i * ε j * (x i^125 - x j^125)^63)
    {G : K[X][Y]} {d : ℕ} (hG : G ≠ 0) (hd : d = 1 ∨ d = 2)
    (hGx : xdeg G ≤ 23) (hGy : G.natDegree + d ≤ 3)
    (hout : (univ.filter (fun i => G.evalEval (x i) ((x i)^125) ≠ 0)).card ≤ d * (23-xdeg G))
    (hstrict : d = 2 → xdeg G = 1 →
      (univ.filter (fun i => G.evalEval (x i) ((x i)^125) ≠ 0)).card < 44)
    (hfactor : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F ∣ G → F.natDegree ≤ 2 → (swap F).derivative ≠ 0 →
      ∃ h : Fin 3 → K[X][Y], (∃ j, ¬ F ∣ h j) ∧
        (∀ j, xdeg (h j) ≤ 23) ∧ (∀ j, (h j).natDegree ≤ 2) ∧
        ∀ i z, z ≠ x i → F.evalEval z ((x i)^125) = 0 →
          ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval z ((x i)^125) = 0)
    (hw : d = 1 → ∃ w : Fin 3 → K[X], (∃ j, w j ≠ 0) ∧
        (∀ j, (w j).natDegree ≤ 23-xdeg G) ∧
        (∀ i, G.evalEval (x i) ((x i)^125) ≠ 0 → ∀ j, (w j).eval (x i) = 0) ∧
        (∀ i, ∑ j : Fin 3, (w j).eval (x i) * (x i ^ 25)^j.val = 0) ∧
        PaleyClass.Cubic.Boundary.CrossProperty x G w) :
    False := by
  have hin := count_factors hx hG (b := 19) (by decide)
  have hbound : (marked x G).card ≤ xdeg G + 19 * G.natDegree := by
    apply hin
    intro F hF hdiv hu hv
    have hle := natDegree_le_of_dvd hdiv hG
    have hv' : F.natDegree ≤ 2 := by omega
    by_cases hs : (swap F).derivative = 0
    · exact (hins F hF hu hv (by omega) hs).trans (by omega)
    obtain ⟨h,hnz,hH,ha,hp⟩ := hfactor F hF hu hv hdiv hv' hs
    have hc := fibre_cost hN hx (δ := 1) le_rfl hF hu hv hs hnz hH ha
      (fun i z hz => hp i z (hz.resolve_left one_ne_zero))
    rcases show F.natDegree = 1 ∨ F.natDegree = 2 by omega with he|he
    · rw [he] at hc
      have hu' : xdeg F ≤ 3 := by omega
      apply unequal_budget hx hperiod hF hv
      · rw [he]
        nlinarith
      · intro hu₁
        exact (hline F hF (by omega) he).trans (by omega)
    · rw [he] at hc
      have hu' : xdeg F ≤ 6 := by omega
      apply unequal_budget hx hperiod hF hv
      · rw [he]
        nlinarith
      · intro hu₂
        have he' := hu₂.trans he
        have h48 := invariant_two hx hperiod hε hxy hF he' he
        obtain ⟨w,hw₀,hwdeg,hwout,hwrel,hcross⟩ := hw (by omega)
        exact (exclude_exception hN hx hF he' he h48 hG hGx (by omega) hdiv w hw₀ hwdeg
          hwout hwrel hcross).elim
  have hcard : (marked x G).card +
      (univ.filter (fun i => G.evalEval (x i) ((x i)^125) ≠ 0)).card = 64 := by
    rw [marked, ← hN, ← card_univ]
    exact card_filter_add_card_filter_not (fun i => G.evalEval (x i) ((x i)^125) = 0)
  rcases hd with rfl|rfl
  · omega
  · have he : xdeg G = 0 := by
      by_contra hn
      have := hstrict rfl (by omega)
      omega
    have hy : Function.Injective (fun i => (x i)^125) := pow_injective hx 3
    have hc := PaleyRows.card_rowZeros_y (S := univ) (x := x) hy.injOn hG he
    rw [mark_eq] at hc
    omega

end PaleyCurve.Cubic.Boundary

end

/-! The determinant lift at 64 nodes. After division by the node
polynomial the degree limit is 24, still below the block spacing 25.
The lifted minor has combined height and dimension at most 30. -/

noncomputable section

namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyCurve Module

variable {K : Type*} [Field K] {p q r s : Twin K}

lemma quotient_degree {N : K[X]} (hn : N.natDegree = 64) {D : ℕ} {P g : K[X]}
    (hp : P.natDegree ≤ D) (hg : P = N*g) : g.natDegree ≤ D-64 := by
  have hnz : N ≠ 0 := by intro h; simp [h] at hn
  by_cases hz : g = 0
  · simp [hz]
  rw [hg, natDegree_mul hnz hz, hn] at hp
  omega

private lemma lift_coordinate {a b c : K[X][Y]} {N f g h : K[X]}
    (hn : N.natDegree = 64)
    (ha : xdeg a ≤ 14) (hb : xdeg b ≤ 12) (hc : xdeg c ≤ 12)
    (hf : f.natDegree ≤ 10) (hg : g.natDegree ≤ 12) (hh : h.natDegree ≤ 12)
    (he : N*f*collapse 25 a = N*g*collapse 25 b + N*h*collapse 25 c) :
    C (N*f) * a = C (N*g) * b + C (N*h) * c := by
  have hnz : N ≠ 0 := by intro h; simp [h] at hn
  have h1 : xdeg (C f * a) ≤ 24 := by
    apply (xdeg_mul_le _ _).trans
    rw [xdeg_C]
    omega
  have h2 : xdeg (C g * b + C h * c) ≤ 24 := by
    apply (xdeg_add_le _ _).trans
    apply max_le <;> apply (xdeg_mul_le _ _).trans <;> rw [xdeg_C] <;> omega
  have he' : C f * a = C g * b + C h * c := by
    apply collapse_inj (n := 25) (by omega) (by omega)
    rw [map_add, map_mul, map_mul, map_mul, collapse_C, collapse_C, collapse_C]
    exact mul_left_cancel₀ hnz (by simpa only [mul_add, mul_assoc] using he)
  simpa only [map_mul, mul_add, mul_assoc] using congrArg (C N * ·) he'

lemma lift_three {N : K[X]} (hn : N.natDegree = 64)
    (hp : Tall p 12) (hq : Tall q 12) (hr : Tall r 14)
    (hpq : N ∣ folded p q) (hrq : N ∣ folded r q) (hpr : N ∣ folded p r) :
    C (folded p q) * r.1 = C (folded r q) * p.1 + C (folded p r) * q.1 ∧
    C (folded p q) * r.2 = C (folded r q) * p.2 + C (folded p r) * q.2 := by
  obtain ⟨f, hf⟩ := hpq
  obtain ⟨g, hg⟩ := hrq
  obtain ⟨h, hh⟩ := hpr
  have hf' : f.natDegree ≤ 10 := quotient_degree hn (folded_degree hp hq) hf
  have hg' : g.natDegree ≤ 12 := quotient_degree hn (folded_degree hr hq) hg
  have hh' : h.natDegree ≤ 12 := quotient_degree hn (folded_degree hp hr) hh
  rw [hf, hg, hh]
  constructor
  · apply lift_coordinate hn hr.x₁ hp.x₁ hq.x₁ hf' hg' hh'
    rw [← hf, ← hg, ← hh, folded_eq, folded_eq, folded_eq]
    unfold wedge
    ring
  · apply lift_coordinate hn hr.x₂ hp.x₂ hq.x₂ hf' hg' hh'
    rw [← hf, ← hg, ← hh, folded_eq, folded_eq, folded_eq]
    unfold wedge
    ring

lemma lift_cross {N : K[X]} (hn : N.natDegree = 64)
    (hp : Tall p 12) (hq : Tall q 12) (hpq : N ∣ folded p q) (hnz : folded p q ≠ 0)
    (hr : Tall r 14) (hrq : N ∣ folded r q) (hpr : N ∣ folded p r)
    (hs : Tall s 14) (hsq : N ∣ folded s q) (hps : N ∣ folded p s) :
    C (folded p q) * det2 r s = C (folded r s) * det2 p q := by
  obtain ⟨hr₁, hr₂⟩ := lift_three hn hp hq hr hpq hrq hpr
  obtain ⟨hs₁, hs₂⟩ := lift_three hn hp hq hs hpq hsq hps
  have he : folded r q * folded p s - folded p r * folded s q =
      folded p q * folded r s := by
    simp only [folded_eq, wedge]
    ring
  apply mul_left_cancel₀ (C_ne_zero.mpr hnz)
  calc
    _ = wedge (C (folded p q) * r.1) (C (folded p q) * r.2)
          (C (folded p q) * s.1) (C (folded p q) * s.2) := by unfold det2 wedge; ring
    _ = (C (folded r q) * C (folded p s) - C (folded p r) * C (folded s q)) *
          det2 p q := by
        rw [hr₁, hr₂, hs₁, hs₂]
        unfold det2 wedge
        ring
    _ = _ := by rw [← map_mul, ← map_mul, ← map_sub, he, map_mul, mul_assoc]

lemma lift_degrees {N : K[X]} (hn : N.natDegree = 64)
    (hp : Tall p 12) (hq : Tall q 12) (hpq : N ∣ folded p q) (hnz : folded p q ≠ 0)
    (hr : Tall r 14) (hrq : N ∣ folded r q) (hpr : N ∣ folded p r)
    (hs : Tall s 14) (hsq : N ∣ folded s q) (hps : N ∣ folded p s)
    (hrs : folded r s ≠ 0) :
    (folded p q).natDegree + xdeg (det2 r s) =
      (folded r s).natDegree + xdeg (det2 p q) := by
  have hmul (a b : K[X][Y]) (ha : a ≠ 0) (hb : b ≠ 0) :
      xdeg (a*b) = xdeg a + xdeg b := by
    rw [xdeg, map_mul, natDegree_mul (by simpa using ha) (by simpa using hb)]
    rfl
  have ht := congrArg xdeg (lift_cross hn hp hq hpq hnz hr hrq hpr hs hsq hps)
  rwa [hmul _ _ (C_ne_zero.mpr hnz) (folded_nonzero hrs),
      hmul _ _ (C_ne_zero.mpr hrs) (folded_nonzero hnz), xdeg_C, xdeg_C] at ht

variable {ι V : Type*} [Fintype ι] {x : ι → K}
  [AddCommGroup V] [Module K V] [Module.Finite K V]

lemma nodes_degree (hN : Fintype.card ι = 64) : (nodes x).natDegree = 64 := by
  rw [nodes, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_univ, smul_eq_mul, mul_one, hN]

lemma compact_relation [CharP K 5] (hx : Function.Injective x) (hN : Fintype.card ι = 64)
    (f g : V →ₗ[K] K[X][Y]) (hbound : ∀ r, Tall (f r, g r) 14)
    (hmark : ∀ r, satisfies x (f r, g r))
    (hinj : ∀ r, collapse 25 (f r) = 0 → collapse 25 (g r) = 0 → r = 0)
    {a b : V} (ha : Tall (f a, g a) 12) (hb : Tall (f b, g b) 12)
    (hne : folded (f a, g a) (f b, g b) ≠ 0) :
    finrank K V ≤ 16 ∧
    ∃ P : K[X][Y], P ≠ 0 ∧ xdeg P + finrank K V ≤ 30 ∧ P.natDegree ≤ 2 ∧
      ∀ i, P.evalEval (x i ^ 5) ((x i ^ 5) ^ 25) = 0 := by
  let L (r : V) : Twin K := (f r, g r)
  have hn : (nodes x).natDegree = 64 := nodes_degree hN
  have hd (u v : V) : nodes x ∣ folded (L u) (L v) := nodes_dvd hx (hmark u) (hmark v)
  have he (r s : V) (h : folded (L r) (L s) ≠ 0) :
      (folded (L a) (L b)).natDegree + xdeg (det2 (L r) (L s)) =
      (folded (L r) (L s)).natDegree + xdeg (det2 (L a) (L b)) :=
    lift_degrees hn ha hb (hd a b) hne (hbound r) (hd r b) (hd a r)
      (hbound s) (hd s b) (hd a s) h
  let D := (folded (L a) (L b)).natDegree + 28 - xdeg (det2 (L a) (L b))
  have hD (r s : V) : (folded (L r) (L s)).natDegree ≤ D := by
    by_cases h : folded (L r) (L s) = 0
    · simp [h]
    have h₁ := he r s h
    have h₂ : xdeg (det2 (L r) (L s)) ≤ 14+14 := det2_x (hbound r) (hbound s)
    unfold D
    omega
  let A := (line 25).comp f
  let B := (line 25).comp g
  have hdeg (r : V) : (A r).natDegree ≤ 39 := by
    have hu := (hbound r).x₁
    have hv := (hbound r).y₁
    apply (collapse_degree 25 (f r)).trans
    exact Nat.add_le_add hu (Nat.mul_le_mul_left _ hv)
  have hw (u v : V) : wedge (A u) (B u) (A v) (B v) = folded (L u) (L v) :=
    (folded_eq (L u) (L v)).symm
  obtain ⟨r, s, hrs, hsmall⟩ := small_wedge A B hinj ⟨a,b, by rw [hw]; exact hne⟩
    hdeg (D := D) (by intro u v; rw [hw]; exact hD u v)
  rw [hw] at hrs hsmall
  have hmin := natDegree_le_of_dvd (hd r s) hrs
  have hmax : (folded (L a) (L b)).natDegree ≤ xdeg (det2 (L a) (L b)) + 50 :=
    (collapse_degree 25 (det2 (L a) (L b))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 25 (det2_y ha hb)) _)
  have hprime := he r s hrs
  have hbound₀ : xdeg (det2 (L a) (L b)) ≤ 12 + 12 := det2_x ha hb
  unfold D at hsmall
  refine ⟨by omega, det2 (L r) (L s), folded_nonzero hrs, by omega,
    det2_y (hbound r) (hbound s), fun i => ?_⟩
  rw [← collapse_eval]
  exact folded_vanish (hmark r) (hmark s) i

end PaleyClass.Cubic.Boundary

end

/-! A dimension estimate for three shifts of a space of polynomial pairs.
The two bounds retain the rounding term when the dimension is odd.
The estimates use only disjointness of the low five residues. -/

noncomputable section
namespace PaleyClass.Cubic.Boundary

open Polynomial Finset Module

variable {K : Type*} [Field K] {m d j : ℕ}

def residues (K : Type*) [Field K] (m d : ℕ) : Submodule K K[X] :=
  { add_mem' := by
      intro f g hf hg i hi
      rcases mem_union.mp (support_add hi) with h|h
      · exact hf i h
      · exact hg i h
    carrier := {f | ∀ i ∈ f.support, i % m ≤ d}
    zero_mem' := by simp
    smul_mem' := by
      intro c f hf i hi
      apply hf i
      rw [Polynomial.mem_support_iff] at hi ⊢
      exact fun h => hi (by rw [AddMonoidAlgebra.coeff_smul_apply,h,smul_zero]) }

def lanes (K : Type*) [Field K] (m d : ℕ) :=
  (residues K m d).prod (residues K m d)

variable {U V : Submodule K (K[X] × K[X])}

lemma lane_bound {P : K[X]} (h : P ∈ residues K m d) (i) (hi : i ∈ P.support) :
    i % m ≤ d := h i hi

lemma lanes_mono {a b : ℕ} (ha : a ≤ b) : lanes K m a ≤ lanes K m b := by
  intro v h
  exact ⟨fun i hi => (lane_bound h.1 i hi).trans ha, fun i hi => (lane_bound h.2 i hi).trans ha⟩

def translate (K : Type*) [Field K] (j : ℕ) :=
  LinearMap.mulLeft K ((X^j, X^j) : K[X] × K[X])

abbrev extend (U : Submodule K (K[X] × K[X])) :=
  U.map (translate K 2) ⊔ (U.map (translate K 1) ⊔ U)

lemma shift_residues {P : K[X]} (h : P ∈ residues K m d) :
    X^j*P ∈ residues K m (d+j) := by
  intro i hi
  rw [Polynomial.mem_support_iff,coeff_X_pow_mul'] at hi
  split at hi
  · rename_i hj
    have he := lane_bound h _ (Polynomial.mem_support_iff.mpr hi)
    have hmod : i % m ≤ (i-j) % m + j := by
      have ht := Nat.mod_le ((i-j) % m + j) m
      rwa [Nat.mod_add_mod,Nat.sub_add_cancel hj] at ht
    omega
  · contradiction

lemma lane_step (h : U ≤ lanes K m d) :
    U.map (translate K j) ≤ lanes K m (d+j) := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨shift_residues (h hv).1,shift_residues (h hv).2⟩

lemma extend_lanes (h : U ≤ lanes K m d) :
    extend U ≤ lanes K m (d+2) :=
  sup_le (lane_step h) (sup_le ((lane_step h).trans (lanes_mono (by omega)))
    (h.trans (lanes_mono (by omega))))

lemma unshift_residues {P : K[X]} (h : P ∈ residues K 5 2) (hj : j ≤ 2)
    (hs : X^j * P ∈ residues K 5 (d+j)) : P ∈ residues K 5 d := by
  intro i hi
  have he := lane_bound h _ hi
  have ht := lane_bound hs (i+j) (by
    rw [Polynomial.mem_support_iff,coeff_X_pow_mul]
    exact Polynomial.mem_support_iff.mp hi)
  omega

lemma shift_gain [Module.Finite K U] [Module.Finite K V]
    (hu : U ≤ lanes K 5 2) (hj : j ≤ 2) (hv : V ≤ lanes K 5 (d+j)) :
    finrank K U + finrank K V ≤ finrank K ↥(U ⊓ lanes K 5 d) +
      finrank K ↥(U.map (translate K j) ⊔ V) := by
  have hh : U ⊓ V.comap (translate K j) ≤ U ⊓ lanes K 5 d := by
    intro v h
    exact ⟨h.1,unshift_residues (hu h.1).1 hj (hv h.2).1,
      unshift_residues (hu h.1).2 hj (hv h.2).2⟩
  rw [PaleySquare.dim_comap_drop U (translate K j) V]
  exact Nat.add_le_add_right (Submodule.finrank_mono hh) _

theorem three_shifts [Module.Finite K U] (hu : U ≤ lanes K 5 2) :
    ∃ r, 3*finrank K U ≤ finrank K (extend U) + 2*r ∧
      finrank K U + 2*r ≤ finrank K (extend U) + 2*finrank K ↥(U ⊓ lanes K 5 0) := by
  let D := U ⊓ lanes K 5 1
  have hd : D ≤ lanes K 5 1 := inf_le_right
  have hd' : D ≤ U := inf_le_left
  refine ⟨finrank K D,?_,?_⟩
  · have h1 := shift_gain (d:=1) hu (le_of_lt (by decide : 1 < 2)) hu
    have h2 := shift_gain (d:=1) hu le_rfl
      (sup_le (lane_step (j := 1) hu) (hu.trans (lanes_mono (by decide))))
    unfold extend D
    omega
  · have h1 := shift_gain (d:=0) (hd'.trans hu) (le_of_lt (by decide : 1 < 2)) hd
    have h2 := shift_gain (d:=0) hu le_rfl
      (sup_le (lane_step (j := 1) hd) (hd.trans (lanes_mono (by decide))))
    have h3 := Submodule.finrank_mono (inf_le_inf_right (lanes K 5 0) hd')
    have h4 := Submodule.finrank_mono (show U.map (translate K 2) ⊔
      (D.map (translate K 1) ⊔ D) ≤ extend U from
        sup_le_sup le_rfl (sup_le_sup (Submodule.map_mono hd') hd'))
    omega

end PaleyClass.Cubic.Boundary

end

/-! Pass between the first-stage bivariate rows, sparse univariate
pairs, and the short polynomial graph cut out by the constant residue. -/

noncomputable section
namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyShift PaleyDigits Module

variable {K ι : Type*} [Field K] {x : ι → K} {U : Submodule K (K[X] × K[X])}

def Row (P : K[X][Y]) : Prop :=
  xdeg P ≤ 12 ∧ P.natDegree ≤ 1 ∧
    ∀ n i, i ∈ (P.coeff n).support → i % 5 ≤ 2

lemma slot {P : K[X][Y]} (h : Row P) :
    collapse 25 P ∈ residues K 5 2 ∧ collapse 25 P ∈ residues K 25 12 ∧
      (collapse 25 P).natDegree ≤ 37 := by
  have hslot (i) (hi : i ∈ (collapse 25 P).support) :
      i % 5 ≤ 2 ∧ i % 25 ≤ 12 := by
    rw [Polynomial.mem_support_iff] at hi
    change (eval (X^25) P).coeff i ≠ 0 at hi
    rw [eval_eq_sum,Polynomial.sum_def,finsetSum_coeff] at hi
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi
    rw [← pow_mul,mul_comm,coeff_X_pow_mul'] at hj
    split at hj
    · have hh := h.2.2 j _ (Polynomial.mem_support_iff.mpr hj)
      have hd := (le_natDegree_of_ne_zero hj).trans ((coeff_bound _ _).trans h.1)
      omega
    contradiction
  have hh := (collapse_degree 25 P).trans
    (Nat.add_le_add h.1 (Nat.mul_le_mul_left 25 h.2.1))
  exact ⟨fun i hi => (hslot i hi).1, fun i hi => (hslot i hi).2, hh⟩

lemma collapse_blocks (n : ℕ) (P : K[X]) :
    collapse n (blocks n P) = P := blocks_eval n P

lemma recover {P : K[X][Y]} (hp : Row P) :
    blocks 25 (collapse 25 P) = P := by
  apply collapse_inj (n := 25)
  · exact (xdeg_blocks_le (lane_bound (slot hp).2.1)).trans_lt (by decide)
  · exact hp.1.trans_lt (by decide)
  exact collapse_blocks _ _

def passes (x : ι → K) (p : K[X] × K[X]) :=
  ∀ i, p.1.eval (x i ^ 5) + x i * p.2.eval (x i ^ 5) = 0

def fits (x : ι → K) (v : K[X] × K[X]) (b : ℕ) :=
  passes x v ∧ v.1.natDegree ≤ b ∧ v.2.natDegree ≤ b

lemma fits_step {v : K[X] × K[X]} (h : fits x v 37) {j : ℕ} (hj : j ≤ 2) :
    fits x (translate K j v) 39 := by
  have hc (P : K[X]) (hp : P.natDegree ≤ 37) :
      (X^j * P).natDegree ≤ 39 := natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
  refine ⟨fun i => ?_,hc _ h.2.1,hc _ h.2.2⟩
  change eval _ (X^j * v.1) + x i * eval _ (X^j * v.2) = 0
  rw [eval_mul,eval_mul,mul_left_comm (x i),← mul_add,h.1 i,mul_zero]

lemma fits_add {v w : K[X] × K[X]} (h : fits x v 39) (h' : fits x w 39) :
    fits x (v+w) 39 := by
  refine ⟨fun i => ?_,(natDegree_add_le _ _).trans (max_le h.2.1 h'.2.1),
    (natDegree_add_le _ _).trans (max_le h.2.2 h'.2.2)⟩
  rw [Prod.fst_add,Prod.snd_add,eval_add,eval_add,mul_add,add_add_add_comm,h.1,h'.1,zero_add]

def sideA (U : Submodule K (K[X] × K[X])) : U →ₗ[K] K[X][Y] :=
  (blocks 25).comp ((LinearMap.fst K K[X] K[X]).comp U.subtype)

def sideB (U : Submodule K (K[X] × K[X])) : U →ₗ[K] K[X][Y] :=
  (blocks 25).comp ((LinearMap.snd K K[X] K[X]).comp U.subtype)

lemma left_collapse (v : U) : collapse 25 (sideA U v) = v.val.1 := collapse_blocks _ _
lemma right_collapse (v : U) : collapse 25 (sideB U v) = v.val.2 := collapse_blocks _ _

lemma widen (hu : U ≤ lanes K 25 12) (hf : ∀ v ∈ U, fits x v 37) (v : extend U) :
    Tall (sideA _ v,sideB _ v) 14 ∧ satisfies x (sideA _ v,sideB _ v) := by
  have ha : fits x v.val 39 := by
    obtain ⟨_,⟨a,ha,rfl⟩,w,hw,h⟩ := Submodule.mem_sup.mp v.property
    rw [← h]
    obtain ⟨_,⟨b,hb,rfl⟩,c,hc,rfl⟩ := Submodule.mem_sup.mp hw
    have hh := hf _ hc
    exact fits_add (fits_step (hf _ ha) le_rfl)
      (fits_add (fits_step (hf _ hb) (by decide)) ⟨hh.1,hh.2.1.trans (by decide),
        hh.2.2.trans (by decide)⟩)
  have hm := extend_lanes hu v.property
  have he (P : K[X]) (hP : P.natDegree ≤ 39) : (blocks 25 P).natDegree ≤ 1 := by
    apply ydeg_blocks_le
    intro i hi
    have := (le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hP
    omega
  refine ⟨⟨xdeg_blocks_le (lane_bound hm.1),xdeg_blocks_le (lane_bound hm.2),
      he _ ha.2.1,he _ ha.2.2⟩,fun i => ?_⟩
  simp only [left_collapse,right_collapse]
  exact ha.1 i

end PaleyClass.Cubic.Boundary

end

/-! The constant residue is controlled by the dimension of the space
of short graph relations. -/

noncomputable section
namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyShift Module

variable {K ι : Type*} [Field K] {x : ι → K} {U : Submodule K (K[X] × K[X])}
  {z : ℕ}

def Limit (x : ι → K) (z : ℕ) :=
  ∃ L : K[X][Y] →ₗ[K] (Fin z → K), ∀ P : K[X][Y], xdeg P ≤ 1 → P.natDegree ≤ 7 →
    (∀ i, P.evalEval (x i) (x i^25) = 0) → L P = 0 → P = 0

def toGraph (K : Type*) [Field K] : K[X] × K[X] →ₗ[K] K[X][Y] where
  toFun v := blocks 5 v.1 + C X * blocks 5 v.2
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,map_add,mul_add]; abel
  map_smul' c v := by simp [smul_add]

lemma constant_bound (hl : Limit x z) (hf : ∀ v ∈ U, fits x v 37) :
    finrank K ↥(U ⊓ lanes K 5 0) ≤ z := by
  obtain ⟨L,hL⟩ := hl
  let D := U ⊓ lanes K 5 0
  let A := (L.comp (toGraph K)).comp D.subtype
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨⟨a,b⟩,h⟩ hz
    have hh := hf _ h.1
    have bounds (R : K[X]) (hr : R ∈ residues K 5 0) (hd : R.natDegree ≤ 37) :
        xdeg (blocks 5 R) ≤ 0 ∧ (blocks 5 R).natDegree ≤ 7 := by
      refine ⟨xdeg_blocks_le (lane_bound hr),ydeg_blocks_le ?_⟩
      intro i hi
      have := (le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hd
      omega
    have hA := bounds a h.2.1 hh.2.1
    have hB := bounds b h.2.2 hh.2.2
    let P := blocks 5 a
    let Q := blocks 5 b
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
    have heq : P + C X * Q = 0 := by
      refine hL _ hx hy ?_ hz
      intro i
      rw [evalEval_add,evalEval_mul,evalEval_C,eval_X,hp a _ hA.1,hp b _ hB.1]
      exact hh.1 i
    have hQ : Q = 0 := by
      by_contra ho
      have hs : Y * swap Q = -swap P := by
        have h := congrArg (swap (R := K)) heq
        rw [map_add,map_mul,swap_X,map_zero] at h
        exact eq_neg_of_add_eq_zero_right h
      have hd := congrArg natDegree hs
      rw [natDegree_mul X_ne_zero (by simpa using ho), natDegree_X, natDegree_neg] at hd
      have hlow : (swap P).natDegree ≤ 0 := hA.1
      omega
    rw [hQ,mul_zero,add_zero] at heq
    apply Subtype.ext
    exact Prod.ext (blocks_injective 5 (heq.trans (map_zero _).symm))
      (blocks_injective 5 (hQ.trans (map_zero _).symm))
  simpa only [finrank_pi,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hinj

end PaleyClass.Cubic.Boundary

end

/-! Three shifts in the two-column extraction. The projected first rank
controls the height of a relation after fifth-power descent. -/

noncomputable section
namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyShift Module

variable {K ι W : Type*} [Field K] [Fintype ι] {x : ι → K} {z : ℕ}
  [AddCommGroup W] [Module K W] [Module.Finite K W]

def Estimate (x : ι → K) (m z : ℕ) :=
  ∃ M r, M ≤ 16 ∧ 3*m ≤ M+2*r ∧ m+2*r ≤ M+2*z ∧
  ∃ P : K[X][Y], P ≠ 0 ∧ xdeg P + M ≤ 30 ∧ P.natDegree ≤ 2 ∧
    ∀ i, P.evalEval (x i) (x i ^ 25) = 0

lemma tall_of_row {P Q : K[X][Y]} (hp : Row P) (hq : Row Q) :
    Tall (P,Q) 12 := ⟨hp.1,hq.1,hp.2.1,hq.2.1⟩

lemma pair_estimate [CharP K 5] [IsAlgClosed K] (hx : Function.Injective x)
    (hN : Fintype.card ι = 64)
    (f g : W →ₗ[K] K[X][Y]) (hf : ∀ w, Row (f w)) (hg : ∀ w, Row (g w))
    (hi : ∀ a, collapse 25 (f a) = 0 → collapse 25 (g a) = 0 → a = 0)
    (hm : ∀ a, satisfies x (f a,g a)) {a b : W}
    (hn : folded (f a,g a) (f b,g b) ≠ 0) (hl : Limit x z) :
    Estimate x (finrank K W) z := by
  let C := ((line 25).comp f).prod ((line 25).comp g)
  let U := LinearMap.range C
  have hC : Function.Injective C := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun v h => hi v (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hdim : finrank K U = finrank K W := LinearMap.finrank_range_of_inj hC
  have hv : ∀ v ∈ U, fits x v 37 := by
    rintro _ ⟨w,rfl⟩
    exact ⟨hm w,(slot (hf w)).2.2,(slot (hg w)).2.2⟩
  have h5 : U ≤ lanes K 5 2 := by
    rintro _ ⟨w,rfl⟩
    exact ⟨(slot (hf w)).1,(slot (hg w)).1⟩
  have h25 : U ≤ lanes K 25 12 := by
    rintro _ ⟨w,rfl⟩
    exact ⟨(slot (hf w)).2.1,(slot (hg w)).2.1⟩
  obtain ⟨r,hr,hr'⟩ := three_shifts h5
  have hz := constant_bound hl hv
  rw [← hdim]
  let V := extend U
  let up : W → V := fun w =>
    ⟨C w,Submodule.mem_sup_right (Submodule.mem_sup_right (LinearMap.mem_range_self C w))⟩
  have hA (w) : sideA V (up w) = f w := recover (hf w)
  have hB (w) : sideB V (up w) = g w := recover (hg w)
  have hinj (v : V) (ha : collapse 25 (sideA V v) = 0)
      (hb : collapse 25 (sideB V v) = 0) : v = 0 :=
    Subtype.ext (Prod.ext ((left_collapse _).symm.trans ha) ((right_collapse _).symm.trans hb))
  have h12 (w) : Tall (sideA V (up w),sideB V (up w)) 12 := by
    rw [hA,hB]
    exact tall_of_row (hf w) (hg w)
  have hw := widen h25 hv
  obtain ⟨h16,P,hP,hx',hy',hv'⟩ := compact_relation hx hN (sideA V) (sideB V)
    (fun v => (hw v).1) (fun v => (hw v).2) hinj (h12 a) (h12 b)
    (by rw [hA,hB,hA,hB]; exact hn)
  obtain ⟨Q,hQ,h1,h2,h3⟩ := fifth_pullback hP hv'
  exact ⟨finrank K (extend U),r,h16,hr,by omega,Q,hQ,by rw [h1]; exact hx',h2.trans_le hy',h3⟩

end PaleyClass.Cubic.Boundary

end

/-! The small-dimensional alternative rules out last rank five.
In rank four, high degree forces a separate short relation. -/

noncomputable section
namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyShift PaleyDigits Module

variable {K ι : Type*} [Field K] [CharP K 5] [IsAlgClosed K] [Fintype ι]
  {V : Submodule K K[X]} [Module.Finite K V] {x : ι → K}
  (M : Marks V x 5 3 63) (hN : Fintype.card ι = 64)
  (hfix : ∀ i, x i ^ 15625 = x i)
  (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
    ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (x i) (x i ^ 125) = 0) → s.card ≤ 20)

include M hN hfix hcap

lemma obtain_estimate {z : ℕ} (hL : Limit x z) (hfirst : ranks V 5 1 ≤ 11) :
    ∃ m, 27 ≤ m + 2*ranks V 5 1 ∧ Estimate x m z := by
  obtain ⟨m,hm,f,g,hf,hg,hi,hv⟩ := extract_stage M hN
  have hd : finrank K (Fin m → K) = m := by rw [finrank_pi,Fintype.card_fin]
  obtain ⟨a,b,hn⟩ := not_rank_one M.hx hN hfix hcap f g (by omega) hf hg hi hv
  have hn' : folded (f a,g a) (f b,g b) ≠ 0 := by rw [folded_eq]; exact hn
  refine ⟨m,hm,?_⟩
  rw [← hd]
  exact pair_estimate M.hx hN f g hf hg hi hv hn' hL

theorem first_strict (hfirst : ranks V 5 1 = 9) : False := by
  obtain ⟨L,hl⟩ := oneConstant M.hx hfix hcap hN
  have hL : Limit x 1 := by
    refine ⟨LinearMap.pi (fun _ => L),fun P hx hy he hz => hl _ hx hy he ?_⟩
    exact congrFun hz 0
  obtain ⟨m,hm,N,r,h16,h1,h2,_⟩ := obtain_estimate M hN hfix hcap hL (by omega)
  omega

theorem excess_budget {R : Fin 4 → K[X][Y]}
    (hs : Submodule.span K[X] (Set.range R) = PaleyRows.rowModule (stage V 5 2))
    (hli : LinearIndependent K[X] R)
    {H : ℕ} (hh : ∑ i, xdeg (R i) ≤ H) (hsum : H + 27 + ranks V 5 1 ≤ 60) :
    H ≤ 23 ∧ (22 ≤ H → ¬ NoShort x (63 - 2*H)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h9 := (setup125 M hN).1
  have he (i) := stage_row M.hp M.hd M.support M.vanish (by decide : 1 ≤ 2) (by decide)
    (PaleyRows.row_mem hs i)
  have hL : Limit x 0 := by
    refine ⟨0,fun P hx hy hP _ => noConstant M.hx hfix hcap hN (by decide : 3 ≤ 4)
      (show H < 9*(4-1) by omega) R hli (fun i => (he i).1) hh ?_ P hx hy hP⟩
    intro i j
    rw [← collapse_eval]
    exact (he i).2 j
  by_cases h : 22 ≤ H
  · obtain ⟨m,hm,N,r,h16,h1,h2,P,hP,hx,hy,hv⟩ :=
      obtain_estimate M hN hfix hcap hL (by omega)
    refine ⟨by omega,fun _ hn => hP (hn _ ?_ hy hv)⟩
    omega
  exact ⟨by omega,fun h' => (h h').elim⟩

end PaleyClass.Cubic.Boundary

end

/-! A strict bound for the common vanishing of a degree-one projection.
If its two coefficient rows annihilate a sufficiently long moment vector
at every node, equality in the ordinary maximal-minor bound is impossible. -/

noncomputable section
namespace PaleyClass.Cubic.Boundary

open Polynomial Finset PaleySquare PaleyClass.Pencil

variable {K ι : Type*} [Field K] [Fintype ι] {x y z : ι → K}
  {H t : ℕ} {s : Finset ι}

/-- A vector vanishing on the exceptional set and annihilating all
moment vectors off it must be identically zero. -/
lemma propagate (hx : Function.Injective x) (hz : Function.Injective z)
    (ht : 0 < t) (hN : H + t ≤ Fintype.card ι)
    (D : Fin t → K[X]) (hd : ∀ j, (D j).natDegree ≤ H)
    (hs : H ≤ s.card) (hv : ∀ a ∈ s, ∀ j, (D j).eval (x a) = 0)
    (hm : ∀ a, ∑ j, (D j).eval (x a) * z a ^ j.val = 0) :
    ∀ j, D j = 0 := by
  classical
  obtain ⟨T,hle,hT⟩ := exists_subset_card_eq hs
  let G := univ \ T
  have hg : t ≤ G.card := by
    unfold G
    rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega
  have he (a : G) : ∑ j, D j * C (z a.val ^ j.val) = 0 := by
    let P := ∑ j, D j * C (z a.val ^ j.val)
    have hp : P.natDegree ≤ H := by
      apply natDegree_sum_le_of_forall_le
      intro j _
      exact natDegree_mul_le.trans (by rw [natDegree_C,add_zero]; exact hd j)
    have ha := (mem_sdiff.mp a.property).2
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (hx.comp (f := fun i : ↥(insert a.val T) => i.val) Subtype.val_injective)
      ?_ (by rw [Fintype.card_coe,card_insert_of_notMem ha]; omega)
    rintro ⟨i,hi⟩
    change P.eval (x i) = 0
    simp only [P,eval_finsetSum,eval_mul,eval_C]
    rcases mem_insert.mp hi with rfl|hi
    · exact hm _
    · simp [hv i (hle hi)]
  intro j
  ext k
  rw [coeff_zero]
  let c := fun l => (D l).coeff k
  apply vecPoly_zero (c := c)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (hz.comp (f := fun i : G => i.val) Subtype.val_injective) ?_
    ((vecPoly_degree ht _).trans_le (by simpa using hg))
  intro i
  have h := congrArg (fun f : K[X] => f.coeff k) (he i)
  simpa only [vecPoly,eval_finsetSum,eval_mul,eval_C,eval_X_pow,c,
    finsetSum_coeff,coeff_mul_C,coeff_zero,Function.comp_apply] using h

theorem strict_minor (hx : Function.Injective x) (hz : Function.Injective z)
    (ht : 0 < t) (hN : 2*H + t ≤ Fintype.card ι)
    (A : Fin 2 → Fin t → K[X]) (hd : ∀ i j, (A i j).natDegree ≤ H)
    (hi : LinearIndependent K[X] A)
    (hv : ∀ a ∈ s, ∀ j, (A 0 j).eval (x a) + (A 1 j).eval (x a) * y a = 0)
    (hm : ∀ i a, ∑ j, (A i j).eval (x a) * z a ^ j.val = 0) :
    s.card < 2*H := by
  by_contra! hs
  obtain ⟨u,hu⟩ := indep_minor (A := fun j i => A i j)
    (e := fun _ => H) (fun j i => hd i j) hi
  let b := u 0
  let D j := A 0 b * A 1 j - A 1 b * A 0 j
  have hb (j) : (D j).natDegree ≤ 2*H := by
    rw [two_mul]
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (Nat.add_le_add (hd _ _) (hd _ _)))
      (natDegree_mul_le.trans (Nat.add_le_add (hd _ _) (hd _ _)))
  have he (a) (ha : a ∈ s) (j) : (D j).eval (x a) = 0 := by
    unfold D
    have cancel (i : Fin t) := add_eq_zero_iff_eq_neg.mp (hv a ha i)
    rw [eval_sub,eval_mul,eval_mul,cancel b,cancel j]
    ring
  have hp (a) : ∑ j, (D j).eval (x a) * z a ^ j.val = 0 := by
    simp only [D, eval_sub,eval_mul,sub_mul,sum_sub_distrib,mul_assoc,
      ← Finset.mul_sum, hm, mul_zero, sub_zero]
  apply hu
  rw [Matrix.det_fin_two]
  exact propagate hx hz ht hN D hb hs he hp (u 1)

end PaleyClass.Cubic.Boundary

end

/-! The degree-two primitive kernel and the endpoint minor. -/

noncomputable section
namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyClass.Pencil

variable {K ι : Type*} [Field K] [DecidableEq K] [CharP K 5] [Fintype ι] {x : ι → K}
  {A B : Fin 4 → Fin 3 → K[X]} {q : Fin 4 → K[X][Y]} {G : K[X][Y]}

lemma strict_outside {e : Fin 4 → ℕ} (hx : Function.Injective x)
    (hN : Fintype.card ι = 64) (hsum : ∑ i, e i ≤ 23)
    (hA : ∀ i j, (A i j).natDegree ≤ e i)
    (hB : ∀ i j, (B i j).natDegree ≤ e i)
    (hm : marked x A B)
    (hG : G ≠ 0) (h1 : xdeg G = 1)
    (hco : ∀ i, cofactor (pencil A B) i = G * q i)
    (hk : isKernel (pencil A B) q)
    (hmin : ∀ w, isKernel (pencil A B) w → ∀ i, q i ∣ w i)
    {l : Fin 4} (hn : q l ≠ 0) (hd : (q l).natDegree = 2)
    (hdeg : ∀ i, (q i).natDegree ≤ 2) :
    (univ.filter (fun i => G.evalEval (x i) ((x i)^125) ≠ 0)).card < 44 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hz : Function.Injective (fun i => x i ^ 25) := (iterateFrobenius_inj K 5 2).comp hx
  apply strict_minor (H := 22) (y := fun i => x i ^ 125) hx hz (by decide : 0 < 3)
    (by omega) (fun i j => (projection A q j).coeff i.val) ?_
    (independent_coefficients hk hmin hn hd) ?_ (fun i => projection_coefficient hm hk i.val)
  · intro i j
    have h := projection_bound hsum hA hB hG hco j
    rw [h1] at h
    exact (coeff_bound _ _).trans h
  intro i hi j
  have hev := projection_mark hco (mem_filter.mp hi).2 (minor_mark (mark_exists hm i)) j
  rw [← projected_eval _ (projection_degree hk hdeg (by decide) j)] at hev
  simpa only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,pow_zero,mul_one,pow_one] using hev

end PaleyClass.Cubic.Boundary

end

/-! Proportional polynomial triples. A position with a nonzero top
coefficient kills all three leading terms simultaneously. -/

noncomputable section
namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate PaleyRows Finset

variable {K ι : Type*} [Field K] {x : ι → K} {F : K[X][Y]}
    {z u : Fin 3 → K[X]}

def Shorter (x : ι → K) (F : K[X][Y]) : Prop :=
  ∃ p : Fin 3 → K[X], (∃ j, p j ≠ 0) ∧ (∀ j, (p j).natDegree ≤ 4) ∧
    ∀ i, F.evalEval (x i) ((x i)^125) = 0 →
      ∑ j : Fin 3, (p j).eval (x i) * (x i ^ 25)^j.val = 0

lemma shorter_or_scalar
    (hz : ∀ j, (z j).natDegree ≤ 5) (hu : ∀ j, (u j).natDegree ≤ 5)
    (hn : ∃ j, z j ≠ 0)
    (hl : ∀ i, F.evalEval (x i) ((x i)^125) = 0 → ∃ j, (z j).eval (x i) ≠ 0)
    (hm : ∀ i, F.evalEval (x i) ((x i)^125) = 0 →
      ∑ j : Fin 3, (z j).eval (x i) * (x i ^ 25)^j.val = 0)
    (hr : ∀ j k, z j * u k = z k * u j)
    (hno : ¬ Shorter x F) : ∃ c : K, ∀ j, u j = C c * z j := by
  obtain ⟨k,hk⟩ : ∃ k, (z k).coeff 5 ≠ 0 := by
    by_contra! h
    refine hno ⟨z,hn,fun j => ?_,hm⟩
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases ht : n = 5
    · rw [ht]; exact h j
    exact coeff_eq_zero_of_natDegree_lt ((hz j).trans_lt (by omega))
  let c := (u k).coeff 5 / (z k).coeff 5
  let p := fun j => u j - C c * z j
  refine ⟨c,fun j => sub_eq_zero.mp ?_⟩
  by_contra hj
  refine hno ⟨p,⟨j,hj⟩,?_,?_⟩
  · intro l
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases ht : n = 5
    · have he := congrArg (fun R : K[X] => R.coeff (5+5)) (hr k l)
      simp only [coeff_mul_add_eq_of_natDegree_le (hz k) (hu l),
        coeff_mul_add_eq_of_natDegree_le (hz l) (hu k)] at he
      unfold p
      rw [ht,coeff_sub,coeff_C_mul,sub_eq_zero]
      unfold c
      rw [div_mul_eq_mul_div,eq_div_iff hk,mul_comm,he,mul_comm]
    · have hd : (p l).natDegree ≤ 5 :=
        (natDegree_sub_le _ _).trans (max_le (hu l) ((natDegree_C_mul_le _ _).trans (hz l)))
      exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  intro i hi
  obtain ⟨l,hl⟩ := hl i hi
  have he (k) : (z l).eval (x i) * (p k).eval (x i) =
      (p l).eval (x i) * (z k).eval (x i) := by
    rw [← eval_mul,← eval_mul]
    congr 1
    unfold p
    rw [mul_sub,hr,sub_mul]
    ring
  apply mul_left_cancel₀ hl
  rw [mul_zero,Finset.mul_sum]
  simp_rw [← mul_assoc,he]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,hm i hi,mul_zero]

lemma many_zero [Fintype ι] (hx : Function.Injective x)
    (hc : 56 ≤ Fintype.card ι) (hd : ∀ j, (z j).natDegree ≤ 5)
    (hm : ∀ i, ∑ j : Fin 3, (z j).eval (x i) * (x i ^ 25)^j.val = 0) :
    ∀ j, z j = 0 := by
  let P := ∑ j : Fin 3, C (z j) * Y^j.val
  have he (k) : P.coeff k = if h : k < 3 then z ⟨k,h⟩ else 0 := by
    unfold P
    rw [finsetSum_coeff]
    split
    · rename_i h
      rw [sum_eq_single (⟨k,h⟩ : Fin 3)]
      · simp [coeff_C_mul]
      · intro j _ hj
        have hn : k ≠ j.val := fun e => hj (Fin.ext e.symm)
        simp [coeff_C_mul,coeff_X_pow,hn]
      · simp
    · rename_i h
      apply sum_eq_zero
      intro j _
      simp [coeff_C_mul,coeff_X_pow,show k ≠ j.val by omega]
  have hp : xdeg P ≤ 5 := by
    apply xdeg_le_iff.mpr
    intro k
    rw [he]; split
    · exact hd _
    · simp
  have hq : P.natDegree ≤ 2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [he,dite_eq_right (by omega)]
  have hP : P = 0 := by
    apply PaleySquare.vanish_small (p:=25) hx (by omega) (by omega)
    intro i
    simpa only [P,evalEval_finsetSum,evalEval_mul,evalEval_pow,evalEval_C,evalEval_X] using hm i
  intro j
  have hh := he j.val
  simpa only [hP,coeff_zero,dite_eq_left j.isLt,Fin.eta] using hh.symm

lemma not_constant_row [Fintype ι] [CharP K 5]
    (hN : Fintype.card ι = 64) (hx : Function.Injective x)
    (hd : ∀ j, (z j).natDegree ≤ 5) (hn : ∃ j, z j ≠ 0)
    {a b : K} (h : a ≠ 0 ∨ b ≠ 0)
    (hm : ∀ i, ∑ j : Fin 3, ((C b * z j).eval (x i) -
      (x i)^125 * (C a * z j).eval (x i)) * ((x i)^25)^j.val = 0) :
    False := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hy : Function.Injective fun i => x i ^ 125 := (iterateFrobenius_inj K 5 3).comp hx
  let S := univ.filter fun i => b - x i ^ 125 * a = 0
  have hs : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have h1 := sub_eq_zero.mp (mem_filter.mp hi).2
    have h2 := sub_eq_zero.mp (mem_filter.mp hj).2
    have ha : a ≠ 0 := by
      intro hz
      exact h.elim (fun hh => hh hz) (fun hh => hh (by rw [h1,hz,mul_zero]))
    exact hy (mul_right_cancel₀ ha (h1.symm.trans h2))
  let T := univ \ S
  obtain ⟨j,hj⟩ := hn
  apply hj
  refine many_zero (hx.comp (f := fun i : T => i.val) Subtype.val_injective) ?_ hd ?_ j
  · unfold T
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  intro i
  have hh : b - x i.val ^ 125 * a ≠ 0 :=
    fun he => (mem_sdiff.mp i.property).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
  apply mul_left_cancel₀ hh
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans ?_ (hm i.val)
  apply sum_congr rfl
  intro l _
  simp only [eval_mul,eval_C,Function.comp_apply]
  ring

end PaleyClass.Cubic.Boundary

end

/-! The right kernel from a short row and the primitive projection. -/

noncomputable section
namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate PaleyClass.Pencil PaleyCurve Finset
open scoped Matrix

section
variable {R : Type*} [CommRing R]

lemma parallel {u v : Fin 3 → R} (h : u ⨯₃ v = 0) (i j : Fin 3) :
    u i * v j = u j * v i := by
  have he := congrFun (cross_cross_eq_smul_sub_smul u v (Pi.single i 1)) j
  simpa [h,sub_eq_zero,eq_comm,mul_comm] using he

lemma cross_minor {M : Matrix (Fin 4) (Fin 3) R} {F : R}
    (hm : ∀ u : Fin 3 → Fin 4, F ∣ (M.submatrix u id).det)
    {z : Fin 3 → R} {c : Fin 4 → R} (he : z = ∑ i, c i • M i) (i j : Fin 4) :
    F ∣ M i ⬝ᵥ z ⨯₃ M j := by
  rw [triple_product_permutation,he,sum_dotProduct]
  apply dvd_sum
  intro k _
  rw [smul_dotProduct,smul_eq_mul]
  apply dvd_mul_of_dvd_right
  rw [triple_product_eq_det]
  have ht : ![M k,M j,M i] = M.submatrix ![k,j,i] id := by
    ext l r
    fin_cases l <;> rfl
  rw [ht]
  exact hm _

end

variable {K : Type*} [Field K]

lemma cross_center (v w : Fin 3 → K[X][Y]) (a b u : K)
    (hv : ∑ j, (v j).evalEval a b * u^j.val = 0)
    (hw : ∑ j, (w j).evalEval a b * u^j.val = 0) :
    ∑ j : Fin 3, ((X-C u)^2).coeff j.val *
      ((v ⨯₃ w) j).evalEval a b = 0 := by
  let f := fun j : Fin 3 => ((X-C u)^2).coeff j.val
  let g := fun j => (v j).evalEval a b
  let r := fun j => (w j).evalEval a b
  have he : (fun j => ((v ⨯₃ w) j).evalEval a b) = g ⨯₃ r := by
    rw [cross_apply,cross_apply]
    funext j
    fin_cases j <;> simp [g,r,evalEval_sub,evalEval_mul]
  change f ⬝ᵥ (fun j => ((v ⨯₃ w) j).evalEval a b) = 0
  rw [he,triple_product_eq_det]
  apply det_zero_of_kernel (w := fun j => u^j.val)
  · intro hh
    have ha := congrFun hh 0
    simp at ha
  intro i
  fin_cases i
  · exact quadratic_row _
  · exact hv
  · exact hw

lemma cross_sizes {z : Fin 3 → K[X]} {v : Fin 3 → K[X][Y]}
    (hz : ∀ j, (z j).natDegree ≤ 5) (hx : ∀ j, xdeg (v j) ≤ 5)
    (hy : ∀ j, (v j).natDegree ≤ 1) (i : Fin 3) :
    xdeg (((fun j => C (z j)) ⨯₃ v) i) ≤ 10 ∧
      (((fun j => C (z j)) ⨯₃ v) i).natDegree ≤ 1 := by
  have h (j k) : xdeg (C (z j)*v k) ≤ 10 ∧ (C (z j)*v k).natDegree ≤ 1 := by
    refine ⟨(xdeg_mul_le _ _).trans ?_,natDegree_mul_le.trans ?_⟩
    · rw [xdeg_C]
      exact Nat.add_le_add (hz _) (hx _)
    · rw [natDegree_C,zero_add]; exact hy _
  have he (j k) : xdeg (C (z j)*v k - C (z k)*v j) ≤ 10 ∧
      (C (z j)*v k - C (z k)*v j).natDegree ≤ 1 :=
    ⟨(xdeg_sub_le _ _).trans (max_le (h j k).1 (h k j).1),
      (natDegree_sub_le _ _).trans (max_le (h j k).2 (h k j).2)⟩
  rw [cross_apply]
  fin_cases i
  · exact he 1 2
  · exact he 2 0
  · exact he 0 1

variable {A B : Fin 4 → Fin 3 → K[X]} {q : Fin 4 → K[X][Y]}

lemma projection_linear (hk : isKernel (pencil A B) q) (hd : ∀ i, (q i).natDegree ≤ 1)
    (j : Fin 3) : C ((projection A q j).coeff 0) =
      ∑ i, C ((q i).coeff 1) * pencil A B i j := by
  have hb : (projection A q j).coeff 0 = (projection B q j).coeff 1 := by
    rw [(kernel_iff A B q).mp hk]; exact (coeff_X_mul _ 0).symm
  have ha := projection_high hk hd j 1 le_rfl
  have he : C ((projection A q j).coeff 0) =
      C ((projection B q j).coeff 1) - Y * C ((projection A q j).coeff 1) := by
    rw [ha,hb,map_zero,mul_zero,sub_zero]
  rw [he,coeff_projection,coeff_projection,map_sum,map_sum,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_mul,pencil,Matrix.of_apply]
  ring

lemma cross_kernel {F : K[X][Y]} (hF : Irreducible F) (hv : F.natDegree = 2)
    {z : Fin 3 → K[X]} {P : K[X]} (hp : P ≠ 0)
    (hw : ∀ j, (projection A q j).coeff 0 = P * z j)
    (hk : isKernel (pencil A B) q) (hd : ∀ i, (q i).natDegree ≤ 1)
    (hm : ∀ u : Fin 3 → Fin 4, F ∣ ((pencil A B).submatrix u id).det)
    (r i : Fin 4) :
    F ∣ pencil A B i ⬝ᵥ (fun j => C (z j)) ⨯₃ pencil A B r := by
  have hne : ¬ F ∣ C P := by
    intro h
    have he := natDegree_le_of_dvd h (C_ne_zero.mpr hp)
    rw [natDegree_C,hv] at he
    omega
  have he : C P • (fun j => C (z j)) =
      ∑ i, C ((q i).coeff 1) • pencil A B i := by
    ext j : 1
    simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    rw [← map_mul,← hw,projection_linear hk hd]
  have hh := cross_minor hm he i r
  rw [map_smul,LinearMap.smul_apply,dotProduct_smul,smul_eq_mul] at hh
  exact (hF.prime.dvd_or_dvd hh).resolve_left hne

end PaleyClass.Cubic.Boundary

end

/-! Either a low-degree centered kernel or a shorter relation on every
component of bidegree (2,2). -/

noncomputable section
namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyClass.Pencil PaleyCurve
open scoped Matrix

variable {K ι : Type*} [Field K] {x : ι → K}
  {A B : Fin 4 → Fin 3 → K[X]} {q : Fin 4 → K[X][Y]} {F G : K[X][Y]}

lemma parallel_pencil {z : Fin 3 → K[X]} {r : Fin 4}
    (h : (fun j => C (z j)) ⨯₃ pencil A B r = 0) :
    (∀ j k, z j * A r k = z k * A r j) ∧ ∀ j k, z j * B r k = z k * B r j := by
  have he (j k) : C (z j * B r k) - Y * C (z j * A r k) =
      C (z k * B r j) - Y * C (z k * A r j) := by
    have hp := parallel h j k
    rw [map_mul,map_mul,map_mul,map_mul]
    calc
      _ = C (z j) * pencil A B r k := by rw [pencil,Matrix.of_apply]; ring
      _ = C (z k) * pencil A B r j := hp
      _ = _ := by rw [pencil,Matrix.of_apply]; ring
  constructor
  · intro j k
    have hd := congrArg (fun P : K[X][Y] => P.coeff 1) (he j k)
    simpa using hd
  intro j k
  have hd := congrArg (fun P : K[X][Y] => P.coeff 0) (he j k)
  simpa using hd

variable [Fintype ι] [CharP K 5]

lemma cross_property {e : Fin 4 → ℕ} (hx : Function.Injective x)
    (hN : Fintype.card ι = 64) (hsum : ∑ i, e i ≤ 23)
    (hA : ∀ i j, (A i j).natDegree ≤ e i)
    (hB : ∀ i j, (B i j).natDegree ≤ e i)
    (hAB : LinearIndependent K[X] (fun i => (A i, B i)))
    (hm : marked x A B) (hoff : OffCenter x A B)
    (hk : isKernel (pencil A B) q) (hd : ∀ i, (q i).natDegree ≤ 1)
    (hall : ∀ u : Fin 3 → Fin 4, G ∣ ((pencil A B).submatrix u id).det)
    (hne : ∃ j, (projection A q j).coeff 0 ≠ 0) :
    CrossProperty x G (fun j => (projection A q j).coeff 0) := by
  classical
  intro F hF _ hv hf P z hp hw hz hl hmark
  obtain ⟨r,hr⟩ : ∃ r, e r ≤ 5 := by
    by_contra! h
    have h24 := sum_le_sum (s := univ) (f := fun _ => 6) (g := e) (fun i _ => h i)
    simp at h24
    omega
  have hn : ∃ j, z j ≠ 0 := by
    obtain ⟨j,hj⟩ := hne
    exact ⟨j,fun h => hj ((hw j).trans (by rw [h,mul_zero]))⟩
  let v := fun j => C (z j)
  let h := v ⨯₃ pencil A B r
  by_cases hh : h = 0
  · right
    change Shorter x F
    by_contra hno
    obtain ⟨h1,h2⟩ := parallel_pencil hh
    obtain ⟨a,ha⟩ := shorter_or_scalar hz (fun j => (hA r j).trans hr) hn hl hmark h1 hno
    obtain ⟨b,hb⟩ := shorter_or_scalar hz (fun j => (hB r j).trans hr) hn hl hmark h2 hno
    have hc : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! he
      apply hAB.ne_zero r
      exact Prod.ext (funext fun j => by simp [ha,he.1]) (funext fun j => by simp [hb,he.2])
    apply not_constant_row hN hx hz hn hc
    intro i
    simp_rw [← ha,← hb]
    exact hm _ _
  left
  have hs := cross_sizes hz (fun j => (pencil_x hA hB r j).trans hr) (pencil_y A B r)
  refine ⟨h,?_,fun j => (hs j).1,fun j => (hs j).2,?_⟩
  · by_contra! hdiv
    apply hh
    funext j
    change h j = 0
    by_contra hj
    have := hv.ge.trans ((natDegree_le_of_dvd (hdiv j) hj).trans (hs j).2)
    omega
  intro i u hu
  by_cases he : u = x i
  · subst u
    refine cross_center v (pencil A B r) _ _ _ ?_ ?_
    · simpa only [v,evalEval_C] using hmark i hu
    · simpa only [pencil,Matrix.of_apply,evalEval_sub,evalEval_mul,evalEval_X,evalEval_C]
        using hm i r
  exact hoff F h (cross_kernel hF hv hp hw hk hd (fun a => dvd_trans hf (hall a)) r) i u he hu

end PaleyClass.Cubic.Boundary

end

/-! Assemble the primitive projection with one extra row.
The two possible kernel degrees require different strict savings. -/

noncomputable section
namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyClass.Pencil

variable {K ι : Type*} [Field K] {x : ι → K}

private lemma xdeg_div {K : Type*} [Field K] {P Q : K[X][Y]}
    (hd : P ∣ Q) (hn : Q ≠ 0) : xdeg P ≤ xdeg Q := by
  obtain ⟨T, rfl⟩ := hd
  obtain ⟨hp, ht⟩ := mul_ne_zero_iff.mp hn
  have hh : xdeg (P * T) = xdeg P + xdeg T := PaleyRows.xdeg_mul hp ht
  rw [hh]
  exact Nat.le_add_right _ _

private lemma primitive_square {K : Type*} [Field K] {t : ℕ}
    {A B : Fin (t+1) → Fin t → K[X]}
    (hm : ∃ u : Fin t → Fin (t+1), ((pencil A B).submatrix u id).det ≠ 0) :
    ∃ (G : K[X][Y]) (q : Fin (t+1) → K[X][Y]), G ≠ 0 ∧ (∃ i, q i ≠ 0) ∧
      isKernel (pencil A B) q ∧ (∀ i, cofactor (pencil A B) i = G * q i) ∧
      (∀ u : Fin t → Fin (t+1), G ∣ ((pencil A B).submatrix u id).det) ∧
      ∀ w, isKernel (pencil A B) w → ∀ i, q i ∣ w i := by
  classical
  exact primitive_cofactor hm

lemma excess_data [Fintype ι] [CharP K 5] [DecidableEq K]
    (hx : Function.Injective x) (hN : Fintype.card ι = 64)
    {A B : Fin 4 → Fin 3 → K[X]} {e : Fin 4 → ℕ} {H : ℕ}
    (hH : H ≤ 23) (hsmall : 22 ≤ H → ¬ NoShort x (63 - 2 * H))
    (hsum : ∑ i, e i ≤ H)
    (hAdeg : ∀ i j, (A i j).natDegree ≤ e i) (hBdeg : ∀ i j, (B i j).natDegree ≤ e i)
    (hA : LinearIndependent K[X] (fun j i => A i j))
    (hAB : LinearIndependent K[X] (fun i => (A i, B i)))
    (hm : marked x A B) (hoff : OffCenter x A B) :
    ∃ (G : K[X][Y]) (d : ℕ), G ≠ 0 ∧ (d = 1 ∨ d = 2) ∧
      xdeg G ≤ 23 ∧ G.natDegree + d ≤ 3 ∧
      (univ.filter (fun i => G.evalEval (x i) ((x i)^125) ≠ 0)).card ≤ d * (23-xdeg G) ∧
      (d = 2 → xdeg G = 1 →
        (univ.filter (fun i => G.evalEval (x i) ((x i)^125) ≠ 0)).card < 44) ∧
      (∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F ∣ G → F.natDegree ≤ 2 → (swap F).derivative ≠ 0 →
      ∃ h : Fin 3 → K[X][Y], (∃ j, ¬ F ∣ h j) ∧
        (∀ j, xdeg (h j) ≤ 23) ∧ (∀ j, (h j).natDegree ≤ 2) ∧
        ∀ i z, z ≠ x i → F.evalEval z ((x i)^125) = 0 →
          ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval z ((x i)^125) = 0) ∧
      (d = 1 → ∃ w : Fin 3 → K[X], (∃ j, w j ≠ 0) ∧
        (∀ j, (w j).natDegree ≤ 23-xdeg G) ∧
        (∀ i, G.evalEval (x i) ((x i)^125) ≠ 0 → ∀ j, (w j).eval (x i) = 0) ∧
        (∀ i, ∑ j : Fin 3, (w j).eval (x i) * (x i ^ 25)^j.val = 0) ∧
        CrossProperty x G w) := by
  classical
  have hminor := pencil_minor hAdeg hBdeg hA
  obtain ⟨G, q, hG, hq, hk, hco, hall, hmin⟩ := primitive_square hminor
  obtain ⟨j, hj⟩ := hq
  let s := univ.filter fun i => q i ≠ 0
  obtain ⟨l, hl, hmax⟩ := exists_max_image s (fun i => (q i).natDegree)
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hn : q l ≠ 0 := (mem_filter.mp hl).2
  let d := (q l).natDegree
  have hdeg (i) : (q i).natDegree ≤ d := by
    by_cases h : q i = 0
    · simp [h]
    exact hmax i (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hd : 0 < d := positive_degree hAB hk hdeg ⟨j, hj⟩
  have hgy : G.natDegree + d ≤ 3 := by
    rw [show d = (q l).natDegree from rfl, ← natDegree_mul hG hn, ← hco, cofactor]
    have hs : ((-1 : K[X][Y]) ^ l.val).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_pow_le.trans (by simp))
    apply natDegree_mul_le.trans
    rw [hs, zero_add]
    exact minor_y A B _ _
  have hgx : xdeg G ≤ H := by
    obtain ⟨u, hu⟩ := hminor
    apply le_trans _ (minor_x hsum hAdeg hBdeg (minor_row hu) id)
    exact xdeg_div (hall u) hu
  let y := fun z => x z ^ 125
  let Z := PaleyRows.rowZeros univ x y G
  have hout : (univ \ Z).card ≤ d * (H - xdeg G) := by
    apply coefficient_bound (y := y) hx hd (projection A q)
      (projection_bound hsum hAdeg hBdeg hG hco)
      (projection_degree hk hdeg hd) (independent_coefficients hk hmin hn rfl)
    intro i hi
    have hh : G.evalEval (x i) (y i) ≠ 0 := fun hz =>
      (mem_sdiff.mp hi).2 (PaleyRows.mem_rowZeros.mpr ⟨mem_univ _, hz⟩)
    exact projection_mark hco hh (minor_mark (mark_exists hm i))
  have hl' : d = 1 ∨ d = 2 := by
    by_contra hbad
    have h3 : d = 3 := by omega
    have hu : G.natDegree = 0 := by omega
    have hin : Z.card ≤ xdeg G := PaleyRows.card_rowZeros_x hx.injOn hG hu
    have hcount := card_sdiff_add_card_eq_card (subset_univ Z)
    rw [card_univ, hN] at hcount
    rw [h3] at hout
    exact hsmall (by omega) (three_relations hx (by omega) hsum hAdeg hBdeg hm hG hco hk hmin hn h3)
  refine ⟨G, d, hG, hl', hgx.trans hH, hgy, ?_, ?_, ?_, ?_⟩
  · have he : (univ.filter (fun i => G.evalEval (x i) ((x i)^125) ≠ 0)) = univ \ Z := by
      ext z
      simp only [mem_sdiff, Z, PaleyRows.mem_rowZeros, mem_univ, true_and, mem_filter, y, ne_eq]
    rw [he]
    exact hout.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hH _))
  · intro h2 h1
    exact strict_outside hx hN (hsum.trans hH) hAdeg hBdeg hm hG h1 hco hk hmin hn h2
      (fun i => (hdeg i).trans h2.le)
  · intro F hF _ _ hv _ _
    obtain ⟨h,hr,hx',hy',hh⟩ := shortKernel_of_minors (hsum.trans hH) hAdeg hBdeg
      (mt isUnit_iff_dvd_one.mpr hF.not_isUnit) (fun u => dvd_trans hv (hall u))
    exact ⟨h, hr, hx', fun j => Nat.le_of_lt_succ (hy' j), hoff F h hh⟩
  · intro h1
    let w := fun j => (projection A q j).coeff 0
    have hdeg' (i) := (hdeg i).trans h1.le
    have hne : ∃ j, w j ≠ 0 := by
      by_contra! h
      exact (independent_coefficients hk hmin hn h1).ne_zero 0 (funext h)
    refine ⟨w,hne,fun j => (coeff_bound _ _).trans
      (projection_bound (hsum.trans hH) hAdeg hBdeg hG hco j),?_,
      projection_coefficient hm hk 0,
      cross_property hx hN (hsum.trans hH) hAdeg hBdeg hAB hm hoff hk hdeg' hall hne⟩
    intro i hi j
    have hw : projection A q j = C (w j) :=
      eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
        (projection_degree hk hdeg' (by decide) j)))
    have hh := projection_mark hco hi (minor_mark (mark_exists hm i)) j
    rwa [hw,evalEval_C] at hh

end PaleyClass.Cubic.Boundary

end

/-! All three last ranks at 64 marks in the cubic field of order 125. -/

noncomputable section

namespace PaleyClass.Cubic.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyDigits PaleyShift PaleyMixed PaleyNeighbors

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {K ι : Type*} [Field K] [Fintype ι] {x ε : ι → K}

section
open PaleyRows

variable [CharP K 5]

theorem hins [IsAlgClosed K] [DecidableEq K] {A B : I 5 63 → K[X]}
    (hN : Fintype.card ι = 64) (hx : Function.Injective x)
    (hfix : ∀ i, x i^(5^(3+3)) = x i)
    (hxy : ∀ i j, (x i-x j)^63 = ε i * ε j * (x i^125 - x j^125)^63)
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) 125 → Cap 125 T.card)
    (hA : ∀ i, (A i).support ⊆ J 5 63) (hB : ∀ i, (B i).support ⊆ J 5 63)
    (ha : ∀ i z, (A i).eval (x z) = ε z * (x z^125)^i.val)
    (hab : ∀ i z, (B i).eval (x z) = x z^125 * (A i).eval (x z))
    (F : K[X][Y]) (hF : Irreducible F) (hu : 0 < xdeg F) (hv : 0 < F.natDegree)
    (hv' : F.natDegree ≤ 3) (hder : derivative (swap F) = 0) :
    (univ.filter (fun i => F.evalEval (x i) (x i^125)=0)).card ≤ xdeg F+13*F.natDegree := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine last_inseparable (p:=5) (e:=3) (d:=63) (t:=3) (c:=13)
    (by decide) (by decide) (by decide) (by decide) hx (by omega) (by omega)
    hfix hxy hA hB ha hab (by decide) (by omega) (by omega) ?_ hF hu hv hv' hder
    (fun _ hi => (mem_filter.mp hi).2)
  intro T hT hm
  have := (hcap _ hm).at125 rfl
  omega

end

open PaleyCurve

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

theorem boundary125 [DecidableEq K]
    (hN : Fintype.card ι = 64) (hx : Function.Injective x)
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
  have hinsep := hins hN hx hfix hxy hcap hA hB ha hab
  obtain ⟨h9,⟨r,hr,hfirst,_,R,hspan,hpos,L,hsum⟩⟩ := setup125 M hN
  have hm := explicit_mark M hspan
  have hoff := explicit_fibre M P hxy hspan
  rcases hr with rfl | rfl | rfl
  · obtain ⟨G,hG,hGx,hGy,hmarks,hfactor⟩ :=
      square_data hpos (by omega) L.left L.right L.columns hm hoff
    exact PaleyCurve.Cubic.Boundary.finish₀ hN hx hfix hline hinsep hG hGx hGy hmarks hfactor
  · obtain ⟨hH,hshort⟩ := excess_budget M hN hfix hsmall hspan
      (LinearIndependent.of_comp (pack 5 3) L.rows) L.total hsum
    obtain ⟨G,d,hG,hd,hGx,hGy,hout,hstrict,hfactor,hw⟩ :=
      excess_data hx hN hH hshort L.total L.left L.right L.columns L.rows hm hoff
    exact PaleyCurve.Cubic.Boundary.finish₁ hN hx hfix hline hinsep hε hxy hG hd hGx hGy hout hstrict hfactor hw
  · exact first_strict M hN hfix hsmall (hfirst rfl)

end PaleyClass.Cubic.Boundary

end
