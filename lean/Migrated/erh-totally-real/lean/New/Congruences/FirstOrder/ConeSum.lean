import Mathlib.Analysis.PSeries
import New.Congruences.FirstOrder.ConeTerm
import New.Congruences.FirstOrder.EulerTransformMv

/-!
# Cone sums in several variables: analytic continuation and values at non-positive integers

Prerequisite DR-2 (complete, several variables) of the Shintani–Cassou-Noguès route to
`ERH.DeligneRibetInput`. For positive real numbers `A τ i`, `B τ` (`τ ∈ T`, `i ∈ ι`, both finite,
`T` non-empty) and `ξ : ι → ℂ` with `‖ξᵢ‖ = 1`, `ξᵢ ≠ 1`, the cone sum is

  `∑_{m ∈ ℕ^ι} ξ^m · ∏_τ (∑ᵢ A τ i · mᵢ + B τ) ^ (-s)`,

absolutely convergent for `card ι < card T · Re s`.

* `exists_entire_coneSum`: there is an entire function `D` equal to the cone sum on that
  half-plane, and for all natural numbers `e`, `K` with `card T · e + 2 < K`,
  `D(-e) · ∏ᵢ (1 - ξᵢ) ^ K = ∑_{m ∈ [0, K)^ι} c(m) ξ^m`, where
  `c = eulerAll K (m ↦ ∏_τ (∑ᵢ A τ i · mᵢ + B τ) ^ e)` is the Euler transform of the values of
  the norm polynomial: a `ℤ`-linear combination of those values (`eulerList_mem`,
  `eulerList_sub`), independent of `ξ`.

The proof is Euler's transformation (`EulerTransformMv.lean`): `k` backward differences in every
variable gain a factor `∏ᵢ (1 + mᵢ) ^ (-k)`, by Cauchy's estimate in one variable at a time
(`norm_eulerList_le`), against a growth `(1 + ∑ mᵢ) ^ (k - 2)` of the terms on the half-plane
`2 - k < card T · Re s`; no integral is used.

Next consumer: DR-5 (the smoothed partial zeta values of a ray class as a finite sum of cone sums,
after Shintani's decomposition DR-3, DR-4), where the congruence of `DeligneRibetStatement` is
read off from `eulerList_mem` applied to the subgroup `ℓⁿ ℤ ⊂ ℂ`.
-/

open Polynomial

namespace New.OddPart.CassouNogues

/-! ### One variable: a bound for every index -/

lemma norm_eulerSeq_le_two_pow (a : ℕ → ℂ) (k m : ℕ) (B : ℝ) (h : ∀ j ≤ m, ‖a j‖ ≤ B) :
    ‖eulerSeq a k m‖ ≤ 2 ^ k * B := by
  induction k generalizing m with
  | zero => simpa [eulerSeq_zero] using h m le_rfl
  | succ k ih =>
    cases m with
    | zero =>
      rw [eulerSeq_succ_zero]
      have hB : 0 ≤ B := (norm_nonneg _).trans (h 0 le_rfl)
      have h1 := ih 0 h
      have h2 : (0 : ℝ) ≤ 2 ^ k * B := mul_nonneg (by positivity) hB
      rw [pow_succ]
      linarith
    | succ m =>
      rw [eulerSeq_succ_succ]
      have h1 := ih (m + 1) h
      have h2 := ih m fun j hj ↦ h j (by omega)
      calc ‖eulerSeq a k (m + 1) - eulerSeq a k m‖
          ≤ ‖eulerSeq a k (m + 1)‖ + ‖eulerSeq a k m‖ := norm_sub_le _ _
        _ ≤ 2 ^ k * B + 2 ^ k * B := add_le_add h1 h2
        _ = 2 ^ (k + 1) * B := by ring

/-- The constant of `norm_eulerSeq_le_all`. -/
noncomputable def cauchyConst (c : ℝ) (k : ℕ) : ℝ :=
  k.factorial * 2 ^ k * ((1 + (k : ℝ)) / min c 1) ^ k

lemma cauchyConst_nonneg {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 ≤ cauchyConst c k := by
  have hμ : 0 < min c 1 := lt_min hc one_pos
  unfold cauchyConst
  positivity

/-- **Cauchy's estimate for the Euler-transformed sequence, every index.** If `g` is holomorphic
on `Re w > -c` and bounded by `B` on the discs of radius `(t + c) / 2` about the points
`t ∈ [max (m - k) 0, m]`, then `‖eulerSeq (j ↦ g j) k m‖ ≤ cauchyConst c k · B / (1 + m) ^ k`. -/
theorem norm_eulerSeq_le_all (g : ℂ → ℂ) (c : ℝ) (hc : 0 < c)
    (hg : DifferentiableOn ℂ g {w : ℂ | -c < w.re}) (k m : ℕ) (B : ℝ)
    (hB : ∀ t ∈ Set.Icc (max ((m : ℝ) - k) 0) m, ∀ w : ℂ,
      ‖w - (t : ℂ)‖ ≤ (t + c) / 2 → ‖g w‖ ≤ B) :
    ‖eulerSeq (fun j : ℕ ↦ g ((j : ℝ) : ℂ)) k m‖ ≤ cauchyConst c k * B / (1 + (m : ℝ)) ^ k := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : 0 ≤ B := by
    refine (norm_nonneg _).trans (hB m ⟨max_le (by linarith) hm0, le_rfl⟩ ((m : ℝ) : ℂ) ?_)
    rw [sub_self, norm_zero]
    linarith
  have hμ : 0 < min c 1 := lt_min hc one_pos
  have hμ1 : min c 1 ≤ 1 := min_le_right _ _
  have hμc : min c 1 ≤ c := min_le_left _ _
  have h1m : 0 < 1 + (m : ℝ) := by linarith
  have hfac : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  rcases le_or_gt k m with hkm | hkm
  · have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have hx : 0 ≤ (m : ℝ) - k := sub_nonneg.2 hkm'
    have hpos : 0 < (m : ℝ) - k + c := by linarith
    have h1 := norm_eulerSeq_le_of_differentiableOn g c hg k m hkm hpos B
      (fun t ht w hw ↦ hB t ⟨by rw [max_eq_left hx]; exact ht.1, ht.2⟩ w hw)
    have key : min c 1 * (1 + (m : ℝ)) ≤ (1 + k) * ((m : ℝ) - k + c) := by
      nlinarith [mul_nonneg hx (by linarith : (0 : ℝ) ≤ 1 + k - min c 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + k) (sub_nonneg.2 hμc)]
    have h2 : 2 / ((m : ℝ) - k + c) ≤ 2 * (1 + k) / (min c 1 * (1 + m)) := by
      rw [div_le_div_iff₀ hpos (mul_pos hμ h1m)]
      linarith
    have h3 : (2 / ((m : ℝ) - k + c)) ^ k ≤ (2 * (1 + k) / (min c 1 * (1 + m))) ^ k :=
      pow_le_pow_left₀ (div_nonneg zero_le_two hpos.le) h2 k
    calc ‖eulerSeq (fun j : ℕ ↦ g ((j : ℝ) : ℂ)) k m‖
        ≤ k.factorial * B * (2 / ((m : ℝ) - k + c)) ^ k := h1
      _ ≤ k.factorial * B * (2 * (1 + k) / (min c 1 * (1 + m))) ^ k :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (Nat.cast_nonneg _) hB0)
      _ = cauchyConst c k * B / (1 + (m : ℝ)) ^ k := by
          unfold cauchyConst
          rw [div_pow, div_pow, mul_pow, mul_pow]
          field_simp
  · have hmk : (m : ℝ) ≤ k := by exact_mod_cast hkm.le
    have h1 := norm_eulerSeq_le_two_pow (fun j : ℕ ↦ g ((j : ℝ) : ℂ)) k m B (fun j hj ↦ by
      have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      refine hB j ⟨max_le (by linarith) hj0, hj'⟩ _ ?_
      rw [sub_self, norm_zero]
      linarith)
    have hbase : 1 + (m : ℝ) ≤ (1 + k) / min c 1 := by
      rw [le_div_iff₀ hμ]
      nlinarith [mul_le_mul_of_nonneg_left hμ1 h1m.le]
    have hpow : (1 + (m : ℝ)) ^ k ≤ ((1 + k) / min c 1) ^ k := pow_le_pow_left₀ h1m.le hbase k
    have hq0 : 0 ≤ ((1 + (k : ℝ)) / min c 1) ^ k := by positivity
    have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
    rw [le_div_iff₀ (pow_pos h1m k)]
    calc ‖eulerSeq (fun j : ℕ ↦ g ((j : ℝ) : ℂ)) k m‖ * (1 + (m : ℝ)) ^ k
        ≤ 2 ^ k * B * (1 + (m : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg h1m.le k)
      _ ≤ 2 ^ k * B * ((1 + k) / min c 1) ^ k :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg h2k hB0)
      _ = 1 * (2 ^ k * ((1 + (k : ℝ)) / min c 1) ^ k * B) := by ring
      _ ≤ k.factorial * (2 ^ k * ((1 + (k : ℝ)) / min c 1) ^ k * B) :=
          mul_le_mul_of_nonneg_right hfac (mul_nonneg (mul_nonneg h2k hq0) hB0)
      _ = cauchyConst c k * B := by unfold cauchyConst; ring

/-! ### Several variables: Cauchy's estimate one variable at a time -/

variable {ι : Type*} [DecidableEq ι]

/-- A point of `ι → ℕ` as a point of `ι → ℂ`. -/
noncomputable def castPt (n : ι → ℕ) : ι → ℂ := fun i ↦ ((n i : ℝ) : ℂ)

lemma castPt_update (n : ι → ℕ) (i : ι) (j : ℕ) :
    castPt (Function.update n i j) = Function.update (castPt n) i ((j : ℝ) : ℂ) := by
  funext x
  rcases eq_or_ne x i with rfl | h
  · simp [castPt]
  · simp [castPt, Function.update_of_ne h]

lemma diffAt_update_of_ne {i j : ι} (hji : j ≠ i) (a : (ι → ℕ) → ℂ) (v : ℕ) (m : ι → ℕ) :
    diffAt j a (Function.update m i v) = diffAt j (fun n ↦ a (Function.update n i v)) m := by
  have h1 : Function.update m i v j = m j := Function.update_of_ne hji _ _
  have h2 : Function.update (Function.update m i v) j (m j - 1) =
      Function.update (Function.update m j (m j - 1)) i v :=
    Function.update_comm hji.symm v (m j - 1) m
  simp only [diffAt, h1, h2]

lemma iterate_diffAt_update_of_ne {i j : ι} (hji : j ≠ i) (k : ℕ) (a : (ι → ℕ) → ℂ) (v : ℕ)
    (m : ι → ℕ) :
    (diffAt j)^[k] a (Function.update m i v) =
      (diffAt j)^[k] (fun n ↦ a (Function.update n i v)) m := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      show (fun n ↦ diffAt j a (Function.update n i v)) =
        diffAt j (fun n ↦ a (Function.update n i v)) from
        funext fun n ↦ diffAt_update_of_ne hji a v n]

/-- The transform in the variables of `L` commutes with fixing a variable outside `L`. -/
lemma eulerList_update_of_notMem {i : ι} {L : List ι} (hi : i ∉ L) (k : ℕ) (a : (ι → ℕ) → ℂ)
    (v : ℕ) (m : ι → ℕ) :
    eulerList L k a (Function.update m i v) =
      eulerList L k (fun n ↦ a (Function.update n i v)) m := by
  induction L generalizing m with
  | nil => rfl
  | cons j L ih =>
    rw [List.mem_cons, not_or] at hi
    rw [eulerList_cons, eulerList_cons, iterate_diffAt_update_of_ne (fun h ↦ hi.1 h.symm),
      show (fun n ↦ eulerList L k a (Function.update n i v)) =
        eulerList L k (fun n ↦ a (Function.update n i v)) from funext fun n ↦ ih hi.2 n]

/-- The union of the polydiscs with centres `t`, `tᵢ ∈ [max (mᵢ - k) 0, mᵢ]`, and radii
`(tᵢ + c) / 2`. -/
def polyBox (c : ℝ) (k : ℕ) (m : ι → ℕ) : Set (ι → ℂ) :=
  {w | ∀ i, ∃ t ∈ Set.Icc (max ((m i : ℝ) - k) 0) (m i), ‖w i - (t : ℂ)‖ ≤ (t + c) / 2}

/-- Holomorphic in each variable separately on the product of the half-planes `Re wᵢ > -c`. -/
def SepHol (c : ℝ) (g : (ι → ℂ) → ℂ) : Prop :=
  ∀ w : ι → ℂ, (∀ i, -c < (w i).re) → ∀ i,
    DifferentiableOn ℂ (fun z ↦ g (Function.update w i z)) {z : ℂ | -c < z.re}

omit [DecidableEq ι] in
lemma castPt_mem_polyBox {c : ℝ} (hc : 0 < c) (k : ℕ) (m : ι → ℕ) : castPt m ∈ polyBox c k m := by
  intro i
  have hm0 : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  refine ⟨m i, ⟨max_le (by linarith) hm0, le_rfl⟩, ?_⟩
  simp only [castPt, sub_self, norm_zero]
  linarith

/-- **The Euler transform of the values of a separately holomorphic function.** -/
theorem norm_eulerList_le (c : ℝ) (hc : 0 < c) (k : ℕ) (m : ι → ℕ) (B : ℝ) (L : List ι)
    (hL : L.Nodup) (g : (ι → ℂ) → ℂ) (hg : SepHol c g) (hB : ∀ w ∈ polyBox c k m, ‖g w‖ ≤ B) :
    ‖eulerList L k (fun n ↦ g (castPt n)) m‖ ≤
      (L.map fun i ↦ cauchyConst c k / (1 + (m i : ℝ)) ^ k).prod * B := by
  induction L generalizing g with
  | nil =>
    rw [eulerList_nil, List.map_nil, List.prod_nil, one_mul]
    exact hB _ (castPt_mem_polyBox hc k m)
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    rw [eulerList_cons, iterate_diffAt_apply, List.map_cons, List.prod_cons]
    set P : ℝ := (L.map fun i ↦ cauchyConst c k / (1 + (m i : ℝ)) ^ k).prod with hP
    let G : ℂ → ℂ := fun z ↦ eulerList L k (fun n ↦ g (Function.update (castPt n) i z)) m
    have hG_eq : (fun j : ℕ ↦ eulerList L k (fun n ↦ g (castPt n)) (Function.update m i j)) =
        fun j : ℕ ↦ G ((j : ℝ) : ℂ) := by
      funext j
      rw [eulerList_update_of_notMem hL.1]
      simp only [G, castPt_update]
    have hGdiff : DifferentiableOn ℂ G {z : ℂ | -c < z.re} :=
      differentiableOn_eulerList L k (a := fun z n ↦ g (Function.update (castPt n) i z))
        (fun n ↦ hg (castPt n) (fun x ↦ by
          have hx : (0 : ℝ) ≤ n x := Nat.cast_nonneg _
          simp only [castPt, Complex.ofReal_re]
          linarith) i) m
    have hGB : ∀ t ∈ Set.Icc (max ((m i : ℝ) - k) 0) (m i), ∀ z : ℂ,
        ‖z - (t : ℂ)‖ ≤ (t + c) / 2 → ‖G z‖ ≤ P * B := by
      intro t ht z hz
      have ht0 : 0 ≤ t := (le_max_right _ _).trans ht.1
      have hzre : -c < z.re := by
        have h1 := (abs_le.1 ((Complex.abs_re_le_norm (z - (t : ℂ))).trans hz)).1
        simp only [Complex.sub_re, Complex.ofReal_re] at h1
        linarith
      refine ih hL.2 (fun w ↦ g (Function.update w i z)) (fun w hw i' ↦ ?_) (fun w hw ↦ ?_)
      · rcases eq_or_ne i' i with rfl | hne
        · simp only [Function.update_idem]
          exact differentiableOn_const _
        · rw [show (fun z' ↦ g (Function.update (Function.update w i' z') i z)) =
            fun z' ↦ g (Function.update (Function.update w i z) i' z') from
            funext fun z' ↦ by rw [Function.update_comm hne]]
          refine hg _ (fun x ↦ ?_) i'
          rcases eq_or_ne x i with rfl | hx
          · rw [Function.update_self]
            exact hzre
          · rw [Function.update_of_ne hx]
            exact hw x
      · refine hB _ fun x ↦ ?_
        rcases eq_or_ne x i with rfl | hx
        · rw [Function.update_self]
          exact ⟨t, ht, hz⟩
        · rw [Function.update_of_ne hx]
          exact hw x
    rw [hG_eq]
    have h := norm_eulerSeq_le_all G c hc hGdiff k (m i) (P * B) hGB
    calc ‖eulerSeq (fun j : ℕ ↦ G ((j : ℝ) : ℂ)) k (m i)‖
        ≤ cauchyConst c k * (P * B) / (1 + (m i : ℝ)) ^ k := h
      _ = cauchyConst c k / (1 + (m i : ℝ)) ^ k * P * B := by ring

/-! ### The cone function -/

variable {T : Type*} [Fintype T] [Fintype ι]

/-- The term of a cone sum as a function of complex summation variables. -/
noncomputable def coneFun (A : T → ι → ℝ) (B : T → ℝ) (s : ℂ) (w : ι → ℂ) : ℂ :=
  ∏ τ, (∑ i, (A τ i : ℂ) * w i + (B τ : ℂ)) ^ (-s)

/-- The terms of a cone sum. -/
noncomputable def coneSeq (A : T → ι → ℝ) (B : T → ℝ) (s : ℂ) (m : ι → ℕ) : ℂ :=
  coneFun A B s (castPt m)

lemma sum_mul_update (a : ι → ℝ) (w : ι → ℂ) (i : ι) (z : ℂ) :
    ∑ x, (a x : ℂ) * Function.update w i z x =
      (a i : ℂ) * z + ∑ x ∈ Finset.univ.erase i, (a x : ℂ) * w x := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

omit [DecidableEq ι] in
lemma re_lin (a : ι → ℝ) (b : ℝ) (w : ι → ℂ) :
    (∑ i, (a i : ℂ) * w i + (b : ℂ)).re = ∑ i, a i * (w i).re + b := by
  simp [Complex.re_sum]

omit [DecidableEq ι] in
lemma lin_re_pos {a : ι → ℝ} {b c : ℝ} (ha : ∀ i, 0 ≤ a i) (hc : c * ∑ i, a i < b)
    {w : ι → ℂ} (hw : ∀ i, -c < (w i).re) : 0 < (∑ i, (a i : ℂ) * w i + (b : ℂ)).re := by
  rw [re_lin]
  have h1 : ∑ i, a i * (-c) ≤ ∑ i, a i * (w i).re :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw i).le (ha i)
  rw [← Finset.sum_mul] at h1
  linarith

lemma sepHol_coneFun (A : T → ι → ℝ) (B : T → ℝ) {c : ℝ} (hA : ∀ τ i, 0 ≤ A τ i)
    (hc : ∀ τ, c * ∑ i, A τ i < B τ) (s : ℂ) : SepHol c (coneFun A B s) := by
  intro w hw i z hz
  have hz' : -c < z.re := hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold coneFun
  refine DifferentiableAt.fun_finsetProd fun τ _ ↦ ?_
  refine DifferentiableAt.cpow_const ?_ ?_
  · rw [show (fun z ↦ ∑ x, (A τ x : ℂ) * Function.update w i z x + (B τ : ℂ)) =
      fun z ↦ (A τ i : ℂ) * z + ∑ x ∈ Finset.univ.erase i, (A τ x : ℂ) * w x + (B τ : ℂ) from
      funext fun z ↦ by rw [sum_mul_update]]
    fun_prop
  · rw [Complex.mem_slitPlane_iff]
    refine Or.inl (lin_re_pos (hA τ) (hc τ) fun x ↦ ?_)
    rcases eq_or_ne x i with rfl | hx
    · rw [Function.update_self]
      exact hz'
    · rw [Function.update_of_ne hx]
      exact hw x

omit [DecidableEq ι] in
/-- On the polydiscs the linear forms are bounded below by a constant and above by a multiple of
`1 + ∑ mᵢ`. -/
lemma norm_lin_bounds {a : ι → ℝ} {b c : ℝ} (ha : ∀ i, 0 ≤ a i) (hc0 : 0 < c)
    (hc : c * ∑ i, a i < b) (k : ℕ) (m : ι → ℕ) {w : ι → ℂ} (hw : w ∈ polyBox c k m) :
    b / 2 ≤ ‖∑ i, (a i : ℂ) * w i + (b : ℂ)‖ ∧
      ‖∑ i, (a i : ℂ) * w i + (b : ℂ)‖ ≤ 2 * (∑ i, a i + b) * (1 + ∑ i, (m i : ℝ)) := by
  choose t ht hwt using hw
  have hsa : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ ↦ ha i
  have hb : 0 < b := lt_of_le_of_lt (mul_nonneg hc0.le hsa) hc
  have ht0 : ∀ i, 0 ≤ t i := fun i ↦ (le_max_right _ _).trans (ht i).1
  have hS0 : 0 ≤ ∑ i, (m i : ℝ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  constructor
  · have hre : ∀ i, -(c / 2) ≤ (w i).re := fun i ↦ by
      have h1 := (abs_le.1 ((Complex.abs_re_le_norm (w i - (t i : ℂ))).trans (hwt i))).1
      simp only [Complex.sub_re, Complex.ofReal_re] at h1
      linarith [ht0 i]
    have h1 : ∑ i, a i * (-(c / 2)) ≤ ∑ i, a i * (w i).re :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hre i) (ha i)
    rw [← Finset.sum_mul] at h1
    have h2 := Complex.re_le_norm (∑ i, (a i : ℂ) * w i + (b : ℂ))
    rw [re_lin] at h2
    linarith
  · have hwn : ∀ i, ‖w i‖ ≤ (3 * ∑ j, (m j : ℝ) + c) / 2 := fun i ↦ by
      have h1 : ‖w i‖ ≤ ‖(t i : ℂ)‖ + ‖w i - (t i : ℂ)‖ := by
        have h := norm_add_le (t i : ℂ) (w i - (t i : ℂ))
        rwa [add_sub_cancel] at h
      rw [Complex.norm_real, Real.norm_of_nonneg (ht0 i)] at h1
      have h2 : (m i : ℝ) ≤ ∑ j, (m j : ℝ) :=
        Finset.single_le_sum (f := fun j ↦ (m j : ℝ)) (fun j _ ↦ Nat.cast_nonneg _)
          (Finset.mem_univ i)
      linarith [(ht i).2, hwt i]
    have h1 : ‖∑ i, (a i : ℂ) * w i + (b : ℂ)‖ ≤ ∑ i, a i * ‖w i‖ + b := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ?_)
      · refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha i)]
      · rw [Complex.norm_real, Real.norm_of_nonneg hb.le]
    have h2 : ∑ i, a i * ‖w i‖ ≤ ∑ i, a i * ((3 * ∑ j, (m j : ℝ) + c) / 2) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hwn i) (ha i)
    rw [← Finset.sum_mul] at h2
    nlinarith [mul_nonneg hsa hS0, mul_nonneg hb.le hS0]

/-- `x + x⁻¹`: an upper bound for `x ^ p`, `|p| ≤ 1`. -/
noncomputable def kap (x : ℝ) : ℝ := x + x⁻¹

lemma one_le_kap {x : ℝ} (hx : 0 < x) : 1 ≤ kap x := by
  unfold kap
  rcases le_total 1 x with h | h
  · linarith [inv_pos.2 hx]
  · linarith [(one_le_inv₀ hx).2 h]

lemma rpow_le_kap {x : ℝ} (hx : 0 < x) {p R : ℝ} (hp : |p| ≤ R) : x ^ p ≤ kap x ^ R := by
  have h1 := one_le_kap hx
  have hxk : x ≤ kap x := by unfold kap; linarith [inv_pos.2 hx]
  have hik : x⁻¹ ≤ kap x := by unfold kap; linarith
  rcases le_total 0 p with h0 | h0
  · exact (Real.rpow_le_rpow hx.le hxk h0).trans
      (Real.rpow_le_rpow_of_exponent_le h1 ((le_abs_self p).trans hp))
  · have h2 : x ^ p = x⁻¹ ^ (-p) := by rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
    rw [h2]
    exact (Real.rpow_le_rpow (inv_pos.2 hx).le hik (neg_nonneg.2 h0)).trans
      (Real.rpow_le_rpow_of_exponent_le h1 ((neg_le_abs p).trans hp))

/-- The constant of `norm_coneFun_le`. -/
noncomputable def coneConst (A : T → ι → ℝ) (B : T → ℝ) (R : ℝ) : ℝ :=
  ∏ τ, ((kap (B τ / 2) ^ R + kap (2 * (∑ i, A τ i + B τ)) ^ R) * Real.exp (Real.pi * R))

omit [DecidableEq ι] in
lemma coneConst_nonneg (A : T → ι → ℝ) (B : T → ℝ) (hA : ∀ τ i, 0 ≤ A τ i) (hB : ∀ τ, 0 < B τ)
    (R : ℝ) : 0 ≤ coneConst A B R := by
  refine Finset.prod_nonneg fun τ _ ↦ mul_nonneg (add_nonneg ?_ ?_) (Real.exp_pos _).le
  · exact Real.rpow_nonneg (zero_le_one.trans (one_le_kap (by linarith [hB τ]))) _
  · have hsa : 0 ≤ ∑ i, A τ i := Finset.sum_nonneg fun i _ ↦ hA τ i
    exact Real.rpow_nonneg (zero_le_one.trans (one_le_kap (by linarith [hB τ]))) _

omit [DecidableEq ι] in
/-- **The size of the cone function on the polydiscs**, uniformly for `‖s‖ ≤ R` and
`2 - k < card T · Re s`. -/
lemma norm_coneFun_le (A : T → ι → ℝ) (B : T → ℝ) {c : ℝ} (hc0 : 0 < c)
    (hA : ∀ τ i, 0 ≤ A τ i) (hc : ∀ τ, c * ∑ i, A τ i < B τ) {k : ℕ} (hk : 2 ≤ k) {R : ℝ}
    {s : ℂ} (hs : ‖s‖ ≤ R) (hσ : (2 : ℝ) - k < Fintype.card T * s.re) (m : ι → ℕ)
    {w : ι → ℂ} (hw : w ∈ polyBox c k m) :
    ‖coneFun A B s w‖ ≤ coneConst A B R * (1 + ∑ i, (m i : ℝ)) ^ (k - 2) := by
  have hS0 : 0 ≤ ∑ i, (m i : ℝ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hM1 : 1 ≤ 1 + ∑ i, (m i : ℝ) := by linarith
  have hM0 : 0 ≤ 1 + ∑ i, (m i : ℝ) := by linarith
  have hpR : |-s.re| ≤ R := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm s).trans hs
  have hiR : |s.im| ≤ R := (Complex.abs_im_le_norm s).trans hs
  have hpp0 : 0 ≤ max (-s.re) 0 := le_max_right _ _
  have hMpp : 1 ≤ (1 + ∑ i, (m i : ℝ)) ^ max (-s.re) 0 := Real.one_le_rpow hM1 hpp0
  have hterm : ∀ τ, ‖(∑ i, (A τ i : ℂ) * w i + (B τ : ℂ)) ^ (-s)‖ ≤
      (kap (B τ / 2) ^ R + kap (2 * (∑ i, A τ i + B τ)) ^ R) * Real.exp (Real.pi * R) *
        (1 + ∑ i, (m i : ℝ)) ^ max (-s.re) 0 := by
    intro τ
    obtain ⟨hlo, hhi⟩ := norm_lin_bounds (hA τ) hc0 (hc τ) k m hw
    have hsa : 0 ≤ ∑ i, A τ i := Finset.sum_nonneg fun i _ ↦ hA τ i
    have hb : 0 < B τ := lt_of_le_of_lt (mul_nonneg hc0.le hsa) (hc τ)
    have hlo0 : 0 < B τ / 2 := by linarith
    have hhi0 : 0 < 2 * (∑ i, A τ i + B τ) := by linarith
    have hz : ∑ i, (A τ i : ℂ) * w i + (B τ : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlo
      linarith
    have h1 := norm_cpow_neg_le hz s
    have h2 := rpow_le_add_of_mem_Icc hlo0 hlo hhi (-s.re)
    rw [Real.mul_rpow hhi0.le hM0] at h2
    have h3 : (B τ / 2) ^ (-s.re) ≤ kap (B τ / 2) ^ R * (1 + ∑ i, (m i : ℝ)) ^ max (-s.re) 0 :=
      (rpow_le_kap hlo0 hpR).trans (le_mul_of_one_le_right (Real.rpow_nonneg
        (zero_le_one.trans (one_le_kap hlo0)) _) hMpp)
    have h4 : (2 * (∑ i, A τ i + B τ)) ^ (-s.re) * (1 + ∑ i, (m i : ℝ)) ^ (-s.re) ≤
        kap (2 * (∑ i, A τ i + B τ)) ^ R * (1 + ∑ i, (m i : ℝ)) ^ max (-s.re) 0 :=
      mul_le_mul (rpow_le_kap hhi0 hpR)
        (Real.rpow_le_rpow_of_exponent_le hM1 (le_max_left _ _))
        (Real.rpow_nonneg hM0 _) (Real.rpow_nonneg (zero_le_one.trans (one_le_kap hhi0)) _)
    have h5 : Real.exp (Real.pi * |s.im|) ≤ Real.exp (Real.pi * R) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hiR Real.pi_pos.le)
    have h6 : ‖∑ i, (A τ i : ℂ) * w i + (B τ : ℂ)‖ ^ (-s.re) ≤
        (kap (B τ / 2) ^ R + kap (2 * (∑ i, A τ i + B τ)) ^ R) *
          (1 + ∑ i, (m i : ℝ)) ^ max (-s.re) 0 := by
      rw [add_mul]
      linarith
    calc ‖(∑ i, (A τ i : ℂ) * w i + (B τ : ℂ)) ^ (-s)‖
        ≤ ‖∑ i, (A τ i : ℂ) * w i + (B τ : ℂ)‖ ^ (-s.re) * Real.exp (Real.pi * |s.im|) := h1
      _ ≤ ((kap (B τ / 2) ^ R + kap (2 * (∑ i, A τ i + B τ)) ^ R) *
            (1 + ∑ i, (m i : ℝ)) ^ max (-s.re) 0) * Real.exp (Real.pi * R) :=
          mul_le_mul h6 h5 (Real.exp_pos _).le
            (mul_nonneg (add_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_kap hlo0)) _)
              (Real.rpow_nonneg (zero_le_one.trans (one_le_kap hhi0)) _))
              (Real.rpow_nonneg hM0 _))
      _ = _ := by ring
  have hexp : (max (-s.re) 0) * (Fintype.card T : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]
    push_cast
    rcases le_total (-s.re) 0 with h | h
    · rw [max_eq_right h, zero_mul]
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    · rw [max_eq_left h]
      linarith
  have hpow : ((1 + ∑ i, (m i : ℝ)) ^ max (-s.re) 0) ^ Fintype.card T ≤
      (1 + ∑ i, (m i : ℝ)) ^ (k - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM1 hexp
  unfold coneFun
  rw [Complex.norm_prod]
  calc ∏ τ, ‖(∑ i, (A τ i : ℂ) * w i + (B τ : ℂ)) ^ (-s)‖
      ≤ ∏ τ : T, ((kap (B τ / 2) ^ R + kap (2 * (∑ i, A τ i + B τ)) ^ R) *
          Real.exp (Real.pi * R) * (1 + ∑ i, (m i : ℝ)) ^ max (-s.re) 0) :=
        Finset.prod_le_prod₀ (fun τ _ ↦ norm_nonneg _) fun τ _ ↦ hterm τ
    _ = coneConst A B R * ((1 + ∑ i, (m i : ℝ)) ^ max (-s.re) 0) ^ Fintype.card T := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, coneConst]
    _ ≤ coneConst A B R * (1 + ∑ i, (m i : ℝ)) ^ (k - 2) :=
        mul_le_mul_of_nonneg_left hpow (coneConst_nonneg A B hA (fun τ ↦
          lt_of_le_of_lt (mul_nonneg hc0.le (Finset.sum_nonneg fun i _ ↦ hA τ i)) (hc τ)) R)

/-! ### The transformed cone sums -/

/-- The Euler transform of order `k` in all the variables. -/
noncomputable def eulerAll (k : ℕ) (a : (ι → ℕ) → ℂ) : (ι → ℕ) → ℂ :=
  eulerList (Finset.univ : Finset ι).toList k a

omit [DecidableEq ι] [Fintype ι] in
lemma one_add_sum_le_prod (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (s : Finset ι) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i _ ↦ hx i
    nlinarith [mul_nonneg (hx a) (by linarith : (0 : ℝ) ≤ ∏ i ∈ s, (1 + x i) - 1)]

lemma summable_one_div_one_add_sq : Summable fun n : ℕ ↦ 1 / (1 + (n : ℝ)) ^ 2 :=
  ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).congr fun n ↦ by
    push_cast
    ring

/-- **A summable bound for the transformed terms**, uniform for `‖s‖ ≤ R` and
`2 - k < card T · Re s`. -/
theorem exists_summable_bound (A : T → ι → ℝ) (B : T → ℝ) {c : ℝ} (hc0 : 0 < c)
    (hA : ∀ τ i, 0 ≤ A τ i) (hc : ∀ τ, c * ∑ i, A τ i < B τ) {k : ℕ} (hk : 2 ≤ k) (R : ℝ) :
    ∃ u : (ι → ℕ) → ℝ, Summable u ∧ ∀ s : ℂ, ‖s‖ ≤ R → (2 : ℝ) - k < Fintype.card T * s.re →
      ∀ m, ‖eulerAll k (coneSeq A B s) m‖ ≤ u m := by
  have hB : ∀ τ, 0 < B τ := fun τ ↦
    lt_of_le_of_lt (mul_nonneg hc0.le (Finset.sum_nonneg fun i _ ↦ hA τ i)) (hc τ)
  have hK0 := coneConst_nonneg A B hA hB R
  have hC0 := cauchyConst_nonneg hc0 k
  refine ⟨fun m ↦ cauchyConst c k ^ Fintype.card ι * coneConst A B R *
      ∏ i, 1 / (1 + (m i : ℝ)) ^ 2,
    (summable_prod_apply (fun n ↦ by positivity) summable_one_div_one_add_sq).mul_left _,
    fun s hs hσ m ↦ ?_⟩
  have h := norm_eulerList_le c hc0 k m (coneConst A B R * (1 + ∑ i, (m i : ℝ)) ^ (k - 2))
    (Finset.univ : Finset ι).toList (Finset.nodup_toList _) (coneFun A B s)
    (sepHol_coneFun A B hA hc s) (fun w hw ↦ norm_coneFun_le A B hc0 hA hc hk hs hσ m hw)
  rw [Finset.prod_map_toList] at h
  have hPi1 : 1 + ∑ i, (m i : ℝ) ≤ ∏ i, (1 + (m i : ℝ)) :=
    one_add_sum_le_prod (fun i ↦ (m i : ℝ)) (fun i ↦ Nat.cast_nonneg _) Finset.univ
  have hS0 : 0 ≤ ∑ i, (m i : ℝ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hPi0 : 0 < ∏ i, (1 + (m i : ℝ)) := by linarith
  have hfrac : (1 + ∑ i, (m i : ℝ)) ^ (k - 2) / (∏ i, (1 + (m i : ℝ))) ^ k ≤
      1 / (∏ i, (1 + (m i : ℝ))) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hPi0 k) (pow_pos hPi0 2), one_mul]
    have e : (∏ i, (1 + (m i : ℝ))) ^ k =
        (∏ i, (1 + (m i : ℝ))) ^ (k - 2) * (∏ i, (1 + (m i : ℝ))) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hPi1 _) (by positivity)
  calc ‖eulerAll k (coneSeq A B s) m‖
      ≤ (∏ i, cauchyConst c k / (1 + (m i : ℝ)) ^ k) *
          (coneConst A B R * (1 + ∑ i, (m i : ℝ)) ^ (k - 2)) := h
    _ = cauchyConst c k ^ Fintype.card ι * coneConst A B R *
          ((1 + ∑ i, (m i : ℝ)) ^ (k - 2) / (∏ i, (1 + (m i : ℝ))) ^ k) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow]
        ring
    _ ≤ cauchyConst c k ^ Fintype.card ι * coneConst A B R *
          (1 / (∏ i, (1 + (m i : ℝ))) ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac (mul_nonneg (pow_nonneg hC0 _) hK0)
    _ = cauchyConst c k ^ Fintype.card ι * coneConst A B R *
          ∏ i, 1 / (1 + (m i : ℝ)) ^ 2 := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]

omit [DecidableEq ι] in
lemma lin_castPt (a : ι → ℝ) (b : ℝ) (m : ι → ℕ) :
    ∑ i, (a i : ℂ) * castPt m i + (b : ℂ) = ((∑ i, a i * (m i : ℝ) + b : ℝ) : ℂ) := by
  simp [castPt]

omit [DecidableEq ι] in
lemma differentiable_coneSeq (A : T → ι → ℝ) (B : T → ℝ) (hA : ∀ τ i, 0 ≤ A τ i)
    (hB : ∀ τ, 0 < B τ) (m : ι → ℕ) : Differentiable ℂ fun s ↦ coneSeq A B s m := by
  unfold coneSeq coneFun
  refine Differentiable.fun_finsetProd fun τ _ ↦ ?_
  refine Differentiable.const_cpow (by fun_prop) (Or.inl ?_)
  rw [lin_castPt]
  have h : 0 < ∑ i, A τ i * (m i : ℝ) + B τ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA τ i) (Nat.cast_nonneg _))
      (hB τ)
  exact_mod_cast h.ne'

/-- **Absolute convergence** of the cone sum for `card ι < card T · Re s`. -/
theorem summable_norm_coneSeq (A : T → ι → ℝ) (B : T → ℝ) (hA : ∀ τ i, 0 < A τ i)
    (hB : ∀ τ, 0 < B τ) {s : ℂ} (hs : (Fintype.card ι : ℝ) < Fintype.card T * s.re) :
    Summable fun m : ι → ℕ ↦ ‖coneSeq A B s m‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Summable.of_finite
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hr0 : (0 : ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
  have hσ : 0 < s.re := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hr0 (not_lt.1 hneg)
    linarith
  set q : ℝ := Fintype.card T * s.re / Fintype.card ι with hq
  have hq1 : 1 < q := by
    rw [hq, lt_div_iff₀ hd]
    linarith
  have hqd : q * Fintype.card ι = Fintype.card T * s.re := by
    rw [hq, div_mul_cancel₀ _ hd.ne']
  let α : T → ℝ := fun τ ↦ (∑ i, (A τ i)⁻¹ + (B τ)⁻¹)⁻¹
  have hαinv : ∀ τ, 0 < ∑ i, (A τ i)⁻¹ + (B τ)⁻¹ := fun τ ↦
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (inv_pos.2 (hA τ i)).le)
      (inv_pos.2 (hB τ))
  have hα0 : ∀ τ, 0 < α τ := fun τ ↦ inv_pos.2 (hαinv τ)
  have hαA : ∀ τ i, α τ ≤ A τ i := fun τ i ↦ by
    refine inv_le_of_inv_le₀ (hA τ i) ?_
    have h1 : (A τ i)⁻¹ ≤ ∑ j, (A τ j)⁻¹ :=
      Finset.single_le_sum (f := fun j ↦ (A τ j)⁻¹) (fun j _ ↦ (inv_pos.2 (hA τ j)).le)
        (Finset.mem_univ i)
    linarith [inv_pos.2 (hB τ)]
  have hαB : ∀ τ, α τ ≤ B τ := fun τ ↦ by
    refine inv_le_of_inv_le₀ (hB τ) ?_
    have h1 : 0 ≤ ∑ j, (A τ j)⁻¹ := Finset.sum_nonneg fun j _ ↦ (inv_pos.2 (hA τ j)).le
    linarith
  have hsum : Summable fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-q) := by
    refine ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hq1)).congr fun n ↦ ?_
    rw [Real.rpow_neg (by positivity)]
    push_cast
    rw [add_comm]
  refine Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_prod_apply (fun n ↦ Real.rpow_nonneg (by positivity) _) hsum).mul_left
      (∏ τ, α τ ^ (-s.re)))
  have hS0 : 0 ≤ ∑ i, (m i : ℝ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hM0 : 0 < 1 + ∑ i, (m i : ℝ) := by linarith
  have hlin : ∀ τ, α τ * (1 + ∑ i, (m i : ℝ)) ≤ ∑ i, A τ i * (m i : ℝ) + B τ := fun τ ↦ by
    have h1 : ∑ i, α τ * (m i : ℝ) ≤ ∑ i, A τ i * (m i : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hαA τ i) (Nat.cast_nonneg _)
    rw [← Finset.mul_sum] at h1
    linarith [hαB τ]
  have hterm : ∀ τ, ‖(∑ i, (A τ i : ℂ) * castPt m i + (B τ : ℂ)) ^ (-s)‖ ≤
      α τ ^ (-s.re) * (1 + ∑ i, (m i : ℝ)) ^ (-s.re) := fun τ ↦ by
    have hpos : 0 < α τ * (1 + ∑ i, (m i : ℝ)) := mul_pos (hα0 τ) hM0
    rw [lin_castPt, Complex.norm_cpow_eq_rpow_re_of_pos (hpos.trans_le (hlin τ)), Complex.neg_re,
      ← Real.mul_rpow (hα0 τ).le hM0.le]
    exact Real.rpow_le_rpow_of_nonpos hpos (hlin τ) (neg_nonpos.2 hσ.le)
  have hMpow : ((1 + ∑ i, (m i : ℝ)) ^ (-s.re)) ^ Fintype.card T ≤
      ∏ i, (1 + (m i : ℝ)) ^ (-q) := by
    have e1 : ((1 + ∑ i, (m i : ℝ)) ^ (-s.re)) ^ Fintype.card T =
        ∏ _i : ι, (1 + ∑ j, (m j : ℝ)) ^ (-q) := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
      congr 1
      rw [neg_mul, neg_mul, hqd, mul_comm]
    rw [e1]
    refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg hM0.le _) fun i _ ↦ ?_
    have h2 : (m i : ℝ) ≤ ∑ j, (m j : ℝ) :=
      Finset.single_le_sum (f := fun j ↦ (m j : ℝ)) (fun j _ ↦ Nat.cast_nonneg _)
        (Finset.mem_univ i)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  unfold coneSeq coneFun
  rw [Complex.norm_prod]
  calc ∏ τ, ‖(∑ i, (A τ i : ℂ) * castPt m i + (B τ : ℂ)) ^ (-s)‖
      ≤ ∏ τ, (α τ ^ (-s.re) * (1 + ∑ i, (m i : ℝ)) ^ (-s.re)) :=
        Finset.prod_le_prod₀ (fun τ _ ↦ norm_nonneg _) fun τ _ ↦ hterm τ
    _ = (∏ τ, α τ ^ (-s.re)) * ((1 + ∑ i, (m i : ℝ)) ^ (-s.re)) ^ Fintype.card T := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    _ ≤ (∏ τ, α τ ^ (-s.re)) * ∏ i, (1 + (m i : ℝ)) ^ (-q) :=
        mul_le_mul_of_nonneg_left hMpow
          (Finset.prod_nonneg fun τ _ ↦ Real.rpow_nonneg (hα0 τ).le _)

omit [DecidableEq ι] in
lemma exists_margin (A : T → ι → ℝ) (B : T → ℝ) (hA : ∀ τ i, 0 ≤ A τ i) (hB : ∀ τ, 0 < B τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ, c * ∑ i, A τ i < B τ := by
  have hsa : ∀ τ, 0 ≤ ∑ i, A τ i := fun τ ↦ Finset.sum_nonneg fun i _ ↦ hA τ i
  have hterm : ∀ τ, 0 ≤ (∑ i, A τ i + 1) / B τ := fun τ ↦
    div_nonneg (by linarith [hsa τ]) (hB τ).le
  have hS : 0 < ∑ τ, (∑ i, A τ i + 1) / B τ + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun τ _ ↦ hterm τ) one_pos
  refine ⟨(∑ τ, (∑ i, A τ i + 1) / B τ + 1)⁻¹, inv_pos.2 hS, fun τ ↦ ?_⟩
  rw [inv_mul_eq_div, div_lt_iff₀ hS]
  have h1 : (∑ i, A τ i + 1) / B τ ≤ ∑ τ', (∑ i, A τ' i + 1) / B τ' :=
    Finset.single_le_sum (f := fun τ' ↦ (∑ i, A τ' i + 1) / B τ') (fun τ' _ ↦ hterm τ')
      (Finset.mem_univ τ)
  have h2 : B τ * ((∑ i, A τ i + 1) / B τ) = ∑ i, A τ i + 1 := mul_div_cancel₀ _ (hB τ).ne'
  nlinarith [mul_le_mul_of_nonneg_left h1 (hB τ).le, hB τ]

lemma isOpen_region (R a r : ℝ) : IsOpen {s : ℂ | ‖s‖ < R ∧ a < r * s.re} := by
  have h1 : IsOpen {s : ℂ | ‖s‖ < R} := isOpen_lt continuous_norm continuous_const
  have h2 : IsOpen {s : ℂ | a < r * s.re} :=
    isOpen_lt continuous_const
      (continuous_const.mul Complex.continuous_re : Continuous fun s : ℂ ↦ r * s.re)
  exact h1.inter h2

/-- The transformed cone sum of order `k`. -/
noncomputable def transSum (A : T → ι → ℝ) (B : T → ℝ) (ξ : ι → ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  ∑' m, eulerAll k (coneSeq A B s) m * mono ξ m

lemma polyIn_coneSeq (A : T → ι → ℝ) (B : T → ℝ) (e K : ℕ) (hK : Fintype.card T * e < K)
    (i : ι) : PolyIn i K (coneSeq A B (-(e : ℂ))) := by
  intro m
  refine ⟨∏ τ, (C (A τ i : ℂ) * X +
      C (∑ x ∈ Finset.univ.erase i, (A τ x : ℂ) * castPt m x + (B τ : ℂ))) ^ e, ?_, fun j ↦ ?_⟩
  · refine lt_of_le_of_lt ((natDegree_prod_le _ _).trans ?_) hK
    refine (Finset.sum_le_sum fun τ _ ↦ natDegree_pow_le.trans
      (Nat.mul_le_mul_left e natDegree_linear_le)).trans ?_
    simp
  · unfold coneSeq coneFun
    rw [castPt_update, eval_prod]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [sum_mul_update, neg_neg, Complex.cpow_natCast, eval_pow, eval_add, eval_mul, eval_C,
      eval_X, eval_C, Complex.ofReal_natCast, add_assoc]

/-- **DR-2, several variables.** The cone sum `∑_{m ∈ ℕ^ι} ξ^m ∏_τ (∑ᵢ A τ i mᵢ + B τ)^(-s)`
extends to an entire function, whose value at `-e` times `∏ᵢ (1 - ξᵢ)^K` is the finite sum
`∑_{m ∈ [0,K)^ι} c(m) ξ^m` with `c` the Euler transform of the values of the norm polynomial. -/
theorem exists_entire_coneSum [Nonempty T] (A : T → ι → ℝ) (B : T → ℝ) (hA : ∀ τ i, 0 < A τ i)
    (hB : ∀ τ, 0 < B τ) (ξ : ι → ℂ) (hξ : ∀ i, ‖ξ i‖ = 1) (hξ1 : ∀ i, ξ i ≠ 1) :
    ∃ D : ℂ → ℂ, Differentiable ℂ D ∧
      (∀ s : ℂ, (Fintype.card ι : ℝ) < Fintype.card T * s.re →
        HasSum (fun m : ι → ℕ ↦ coneSeq A B s m * mono ξ m) (D s)) ∧
      ∀ e K : ℕ, Fintype.card T * e + 2 < K →
        D (-(e : ℂ)) * (∏ i, (1 - ξ i)) ^ K =
          ∑ m ∈ Fintype.piFinset fun _ : ι ↦ Finset.range K,
            eulerAll K (coneSeq A B (-(e : ℂ))) m * mono ξ m := by
  have hA' : ∀ τ i, 0 ≤ A τ i := fun τ i ↦ (hA τ i).le
  have hξ' : ∀ i, ‖ξ i‖ ≤ 1 := fun i ↦ (hξ i).le
  obtain ⟨c, hc0, hc⟩ := exists_margin A B hA' hB
  set P : ℂ := ∏ i, (1 - ξ i) with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ sub_ne_zero.2 (hξ1 i).symm
  have hPlist : ((Finset.univ : Finset ι).toList.map fun i ↦ 1 - ξ i).prod = P :=
    Finset.prod_map_toList _ _
  have hr : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  -- the transformed sums: summability, the step `k → k + 1`, holomorphy
  have hsumm : ∀ k : ℕ, 2 ≤ k → ∀ s : ℂ, (2 : ℝ) - k < Fintype.card T * s.re →
      Summable fun m ↦ ‖eulerAll k (coneSeq A B s) m‖ := by
    intro k hk s hσ
    obtain ⟨u, hu, hle⟩ := exists_summable_bound A B hc0 hA' hc hk ‖s‖
    exact Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (hle s le_rfl hσ) hu
  have hstep : ∀ k : ℕ, 2 ≤ k → ∀ s : ℂ, (2 : ℝ) - k < Fintype.card T * s.re →
      transSum A B ξ (k + 1) s = P * transSum A B ξ k s := by
    intro k hk s hσ
    have h := (tsum_diffList_mul_mono (Finset.univ : Finset ι).toList hξ' (hsumm k hk s hσ)).2
    rw [hPlist] at h
    unfold transSum eulerAll
    rw [eulerList_succ]
    exact h
  have hsteps : ∀ k : ℕ, 2 ≤ k → ∀ s : ℂ, (2 : ℝ) - k < Fintype.card T * s.re → ∀ j : ℕ,
      transSum A B ξ (k + j) s = P ^ j * transSum A B ξ k s := by
    intro k hk s hσ j
    induction j with
    | zero => simp
    | succ j ih =>
      have hσ' : (2 : ℝ) - ((k + j : ℕ) : ℝ) < Fintype.card T * s.re := by
        push_cast
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      rw [← add_assoc, hstep (k + j) (by omega) s hσ', ih, pow_succ]
      ring
  have hagree : ∀ k k' : ℕ, 2 ≤ k → 2 ≤ k' → ∀ s : ℂ, (2 : ℝ) - k < Fintype.card T * s.re →
      (2 : ℝ) - k' < Fintype.card T * s.re →
      transSum A B ξ k s / P ^ k = transSum A B ξ k' s / P ^ k' := by
    intro k k' hk hk' s hσ hσ'
    have e1 := hsteps k hk s hσ k'
    have e2 := hsteps k' hk' s hσ' k
    rw [add_comm k' k] at e2
    rw [div_eq_div_iff (pow_ne_zero _ hP) (pow_ne_zero _ hP)]
    have e3 : P ^ k' * transSum A B ξ k s = P ^ k * transSum A B ξ k' s := e1.symm.trans e2
    linear_combination e3
  have hdiff : ∀ k : ℕ, 2 ≤ k → ∀ R : ℝ, DifferentiableOn ℂ (transSum A B ξ k)
      {s : ℂ | ‖s‖ < R ∧ (2 : ℝ) - k < Fintype.card T * s.re} := by
    intro k hk R
    obtain ⟨u, hu, hle⟩ := exists_summable_bound A B hc0 hA' hc hk R
    have hopen : IsOpen {s : ℂ | ‖s‖ < R ∧ (2 : ℝ) - k < Fintype.card T * s.re} :=
      isOpen_region _ _ _
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun m ↦ ?_) hopen fun m s hs ↦ ?_
    · exact ((differentiableOn_eulerList _ k (a := fun s ↦ coneSeq A B s)
        (fun m' ↦ (differentiable_coneSeq A B hA' hB m').differentiableOn) m).mul_const _)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_mono_le hξ' m)).trans
        (hle s hs.1.le hs.2 m)
  -- the order used at `s`
  let kOf : ℂ → ℕ := fun s ↦ ⌈(Fintype.card T : ℝ) * ‖s‖⌉₊ + 3
  have hkOf2 : ∀ s, 2 ≤ kOf s := fun s ↦ by simp only [kOf]; omega
  have hkOf : ∀ s : ℂ, (2 : ℝ) - kOf s < Fintype.card T * s.re := by
    intro s
    have h1 : (Fintype.card T : ℝ) * ‖s‖ ≤ ⌈(Fintype.card T : ℝ) * ‖s‖⌉₊ := Nat.le_ceil _
    have h2 : -‖s‖ ≤ s.re := (abs_le.1 (Complex.abs_re_le_norm s)).1
    have h3 : (Fintype.card T : ℝ) * (-‖s‖) ≤ Fintype.card T * s.re :=
      mul_le_mul_of_nonneg_left h2 hr.le
    simp only [kOf]
    push_cast
    linarith
  refine ⟨fun s ↦ transSum A B ξ (kOf s) s / P ^ kOf s, ?_, ?_, ?_⟩
  · intro s₀
    have hmem : {s : ℂ | ‖s‖ < ‖s₀‖ + 1 ∧
        (2 : ℝ) - kOf s₀ < Fintype.card T * s.re} ∈ nhds s₀ :=
      (isOpen_region _ _ _).mem_nhds ⟨lt_add_one _, hkOf s₀⟩
    have h1 : DifferentiableAt ℂ (fun s ↦ transSum A B ξ (kOf s₀) s / P ^ kOf s₀) s₀ :=
      ((hdiff (kOf s₀) (hkOf2 s₀) (‖s₀‖ + 1)).differentiableAt hmem).div_const _
    refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun s hs ↦ ?_)
    exact hagree (kOf s) (kOf s₀) (hkOf2 s) (hkOf2 s₀) s (hkOf s) hs.2
  · intro s hs
    have habs := summable_norm_coneSeq A B hA hB hs
    have h := (tsum_eulerList_mul_mono (Finset.univ : Finset ι).toList hξ' habs (kOf s)).2
    rw [hPlist] at h
    have hval : transSum A B ξ (kOf s) s / P ^ kOf s = ∑' m, coneSeq A B s m * mono ξ m := by
      unfold transSum eulerAll
      rw [h, mul_div_cancel_left₀ _ (pow_ne_zero _ hP)]
    simp only []
    rw [hval]
    exact (summable_mul_mono hξ' habs).hasSum
  · intro e K hK
    have hK2 : 2 ≤ K := by omega
    have hσK : (2 : ℝ) - K < Fintype.card T * (-(e : ℂ)).re := by
      have h : ((Fintype.card T * e + 2 : ℕ) : ℝ) < K := by exact_mod_cast hK
      push_cast at h
      simp only [Complex.neg_re, Complex.natCast_re]
      linarith
    have h1 := hagree (kOf (-(e : ℂ))) K (hkOf2 _) hK2 (-(e : ℂ)) (hkOf _) hσK
    simp only []
    rw [h1, div_mul_cancel₀ _ (pow_ne_zero _ hP)]
    unfold transSum
    refine tsum_eq_sum_box (fun m ⟨i, hi⟩ ↦ ?_) ξ
    exact eulerList_eq_zero (Finset.nodup_toList _)
      (fun i' _ ↦ polyIn_coneSeq A B e K (by omega) i') (Finset.mem_toList.2 (Finset.mem_univ i))
      m hi

end New.OddPart.CassouNogues
