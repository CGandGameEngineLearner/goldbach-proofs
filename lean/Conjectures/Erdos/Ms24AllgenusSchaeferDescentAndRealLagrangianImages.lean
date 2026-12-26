import Mathlib

namespace SchField

lemma powerTwice {F : Type} [Field F] (D : F) (g : ℕ) :
    D ^ (2 * g) = (D ^ g)^2 := by rw [Nat.mul_comm 2 g, pow_mul]

/-- The diagonal factor and the product of the remaining entries
give two copies of the same product of differences. -/
lemma diagonal {F : Type} [Field F] {g : ℕ} (D : F) (i : Fin (2 * g + 1))
    (v w : Fin (2 * g + 1) → F)
    (onDiag : w i = ∏ j ∈ Finset.univ.erase i, v j)
    (offDiag : ∀ j, j ≠ i → w j = D * v j) :
    (∏ j, w j) = (D ^ g * ∏ j ∈ Finset.univ.erase i, v j) ^ 2 := by
  have rest : (∏ j ∈ Finset.univ.erase i, w j) =
      ∏ j ∈ Finset.univ.erase i, D * v j :=
    Finset.prod_congr rfl fun j hj => offDiag j (Finset.mem_erase.mp hj).1
  rw [← Finset.mul_prod_erase _ w (Finset.mem_univ i), onDiag, rest,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, powerTwice]
  ring

lemma reverseDiff {F : Type} [Field F] {g : ℕ} (e : Fin (2 * g + 1) → F)
    (i : Fin (2 * g + 1)) :
    (∏ j ∈ Finset.univ.erase i, (e i - e j)) = ∏ j ∈ Finset.univ.erase i, (e j - e i) := by
  calc
    _ = ∏ j ∈ Finset.univ.erase i, (-1 : F) * (e j - e i) :=
      Finset.prod_congr rfl fun j _ => by ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, pow_mul, neg_one_sq, one_pow, one_mul]

theorem claim : (letI := Classical.propDecidable;
(∀ (F : Type) [Field F], (2 : F) ≠ 0 →
  ∀ (g : ℕ), 1 ≤ g →
    ∀ (e : Fin (2 * g + 1) → F), Function.Injective e →
      ∀ D : F, D ≠ 0 →
        (∀ x y : F, y ≠ 0 → y ^ 2 = D * Finset.univ.prod (fun i => x - e i) →
          (∀ i, D * (x - e i) ≠ 0) ∧
          Finset.univ.prod (fun i => D * (x - e i)) = (D ^ g * y) ^ 2) ∧
        let w : Fin (2 * g + 1) → Fin (2 * g + 1) → F := fun j i =>
          if i = j then (Finset.univ.erase j).prod (fun k => e j - e k)
          else D * (e j - e i)
        (∀ j i, w j i ≠ 0) ∧
        (∀ j, Finset.univ.prod (fun i => w j i) =
          (D ^ g * (Finset.univ.erase j).prod (fun k => e j - e k)) ^ 2) ∧
        (∀ i, Finset.univ.prod (fun j => w j i) =
          (D ^ g * (Finset.univ.erase i).prod (fun j => e j - e i)) ^ 2))) := by
  dsimp only
  intro F _ _ g _ e he D hD
  have sameDec : (fun a b : Fin (2 * g + 1) => Classical.propDecidable (a = b)) =
      instDecidableEqFin (2 * g + 1) := Subsingleton.elim _ _
  rw [sameDec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hy eq
    constructor
    · intro i
      apply mul_ne_zero hD
      intro bad
      have zero := Finset.prod_eq_zero (f := fun j => x - e j) (Finset.mem_univ i) bad
      rw [zero, mul_zero] at eq
      exact (pow_ne_zero 2 hy) eq
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        pow_succ, powerTwice, mul_pow, eq]
      ring
  · intro j i
    split
    next same =>
      exact Finset.prod_ne_zero_iff.mpr fun k hk =>
        sub_ne_zero.mpr (fun eq => (Finset.mem_erase.mp hk).1 (he eq).symm)
    next diff => exact mul_ne_zero hD (sub_ne_zero.mpr (fun eq => diff (he eq).symm))
  · intro j
    refine diagonal D j (fun i => e j - e i) _ ?_ ?_
    · exact ite_eq_left rfl
    · exact fun i hi => ite_eq_right hi
  · intro i
    refine diagonal D i (fun j => e j - e i) _ ?_ ?_
    · rw [ite_eq_left rfl]
      exact reverseDiff e i
    · exact fun j hj => ite_eq_right (Ne.symm hj)

end SchField

namespace SchKernel

theorem claim : (letI := Classical.propDecidable;
(∀ (g : ℕ), 1 ≤ g →
  let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 := fun u v =>
    Finset.univ.sum (fun i => u i * v i)
  let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
    LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
      LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
  let proj : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g) → ZMod 2) := fun u i => u i.castSucc
  (∀ u ∈ V, B u u = 0) ∧
  (∀ u ∈ V, (∀ v ∈ V, B u v = 0) → u = 0) ∧
  Module.finrank (ZMod 2) V = 2 * g ∧
  Function.Bijective (fun u : V => proj u.1) ∧
  (∀ u ∈ V, ∀ v ∈ V,
    B u v =
      Finset.univ.sum (fun i : Fin (2 * g) => proj u i * proj v i) +
      Finset.univ.sum (proj u) * Finset.univ.sum (proj v)))) := by
  intro g _ B V proj
  have mem (u : Fin (2 * g + 1) → ZMod 2) : u ∈ V ↔ ∑ i, u i = 0 := by
    unfold V
    rw [LinearMap.mem_ker, LinearMap.sum_apply]
    rfl
  have last (u : Fin (2 * g + 1) → ZMod 2) (hu : u ∈ V) :
      u (Fin.last (2 * g)) = -∑ i, proj u i := by
    have eq := (mem u).mp hu
    rw [Fin.sum_univ_castSucc] at eq
    exact eq_neg_of_add_eq_zero_right eq
  have bij : Function.Bijective (fun u : V => proj u.1) := by
    constructor
    · intro u v e
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [last u.1 u.2, last v.1 v.2]
        exact congrArg (fun w : Fin (2 * g) → ZMod 2 => -∑ j, w j) e
      · exact congrFun e j
    · intro w
      let u : Fin (2 * g + 1) → ZMod 2 :=
        Fin.snoc (α := fun _ : Fin (2 * g + 1) => ZMod 2) w (-∑ i, w i)
      have hu : u ∈ V := by
        rw [mem, Fin.sum_univ_castSucc]
        simp only [u, Fin.snoc_castSucc, Fin.snoc_last, add_neg_cancel]
      refine ⟨⟨u, hu⟩, ?_⟩
      funext i
      simp only [proj, u, Fin.snoc_castSucc]
  refine ⟨?_, ?_, ?_, bij, ?_⟩
  · intro u hu
    have square : ∀ b : ZMod 2, b * b = b := by decide
    unfold B
    simp_rw [square]
    exact (mem u).mp hu
  · intro u hu orth
    have eq (i j : Fin (2 * g + 1)) : u i = u j := by
      let v : Fin (2 * g + 1) → ZMod 2 := fun k =>
        (if i = k then 1 else 0) - (if j = k then 1 else 0)
      have hv : v ∈ V := by
        rw [mem]
        simp [v, Finset.sum_sub_distrib]
      have test := orth v hv
      unfold B at test
      simp [v, mul_sub, Finset.sum_sub_distrib] at test
      exact sub_eq_zero.mp test
    funext i
    have sum : (∑ j, u j) = u i := by
      calc
        _ = ∑ _ : Fin (2 * g + 1), u i := Finset.sum_congr rfl fun j _ => eq j i
        _ = _ := by
          have two : (2 : ZMod 2) = 0 := by decide
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp [two]
    exact sum.symm.trans ((mem u).mp hu)
  · let pr : V →ₗ[ZMod 2] (Fin (2 * g) → ZMod 2) :=
      { toFun := fun u => proj u.1
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    rw [(LinearEquiv.ofBijective pr bij).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · intro u hu v hv
    unfold B
    rw [Fin.sum_univ_castSucc, last u hu, last v hv, neg_mul_neg]

end SchKernel

namespace SchImage

open Finset
open scoped Classical

private abbrev Index (g : ℕ) := Fin (2*g+1)
private abbrev Row (g : ℕ) := Index g → ZMod 2

private noncomputable def signBit (x : ℝ) : ZMod 2 := if x < 0 then 1 else 0

private lemma bit_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    signBit (x * y) = signBit x + signBit y := by
  unfold signBit
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · rw [ite_eq_right (mul_pos_of_neg_of_neg hx hy).not_gt, ite_eq_left hx, ite_eq_left hy]
    decide
  · rw [ite_eq_left (mul_neg_of_neg_of_pos hx hy), ite_eq_left hx, ite_eq_right hy.not_gt, add_zero]
  · rw [ite_eq_left (mul_neg_of_pos_of_neg hx hy), ite_eq_right hx.not_gt, ite_eq_left hy, zero_add]
  · rw [ite_eq_right (mul_pos hx hy).not_gt, ite_eq_right hx.not_gt, ite_eq_right hy.not_gt, zero_add]

private lemma bit_prod {ι : Type} (f : ι → ℝ) (s : Finset ι) (hs : (∏ i ∈ s, f i) ≠ 0) :
    signBit (∏ i ∈ s, f i) = ∑ i ∈ s, signBit (f i) := by
  induction s using Finset.induction_on with
  | empty => norm_num [signBit]
  | @insert i s hi ih =>
    rw [prod_insert hi] at hs ⊢
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hs
    rw [bit_mul ha hb, ih hb, sum_insert hi]

variable {g : ℕ} {D : ℝ} {e : Index g → ℝ}

private lemma even_sign (f : Index g → ℝ) (hf : 0 < ∏ i, f i) :
    ∑ i, signBit (f i) = 0 := by
  rw [← bit_prod f univ hf.ne']
  exact ite_eq_right hf.not_gt

private noncomputable def branch (e : Index g → ℝ) (D : ℝ) (j i : Index g) : ℝ :=
  letI := Classical.propDecidable
  if i = j then ∏ k ∈ univ.erase j, (e j - e k) else D * (e j - e i)

/-- The diagonal factor makes the product a nonzero square times an even power of D. -/
private lemma branch_pos (he : StrictMono e) (hD : D ≠ 0) (j : Index g) :
    0 < ∏ i, branch e D j i := by
  let _ := Classical.propDecidable
  let p := ∏ k ∈ univ.erase j, (e j - e k)
  have hp : p ≠ 0 := prod_ne_zero_iff.mpr fun i hi =>
    sub_ne_zero.mpr (he.injective.ne (mem_erase.mp hi).1.symm)
  have hrest : ∏ i ∈ univ.erase j, branch e D j i = D^(2*g) * p := by
    calc
      _ = ∏ i ∈ univ.erase j, D * (e j - e i) := by
        refine prod_congr rfl fun i hi => ?_
        exact ite_eq_right (mem_erase.mp hi).1
      _ = _ := by
        rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fin, Nat.add_sub_cancel]
  have hj : branch e D j j = p := by simp [branch, p]
  rw [← prod_erase_mul _ _ (mem_univ j), hrest, hj, mul_assoc, ← sq, pow_mul]
  exact mul_pos (pow_pos (sq_pos_of_ne_zero hD) _) (sq_pos_of_ne_zero hp)

private lemma ordinary_pos (hD : D ≠ 0) {x : ℝ} (hx : 0 < D * ∏ i, (x - e i)) :
    0 < ∏ i, D * (x - e i) := by
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_succ, mul_assoc, pow_mul]
  exact mul_pos (pow_pos (sq_pos_of_ne_zero hD) _) hx

/-- At the even root with index 2m these are the two possible sign profiles. -/
private noncomputable def profile (g : ℕ) (D : ℝ) (m : ℕ) : Row g := fun i =>
  if 0 < D then (if 2*m < i.val then 1 else 0)
  else (if i.val < 2*m then 1 else 0)

private noncomputable def pair (g : ℕ) (D : ℝ) (m : ℕ) : Row g :=
  letI := Classical.propDecidable
  fun i =>
  if 0 < D then (if i.val = 2*m+1 ∨ i.val = 2*m+2 then 1 else 0)
  else (if i.val = 2*m ∨ i.val = 2*m+1 then 1 else 0)

private noncomputable def pairs (g : ℕ) (D : ℝ) : Set (Row g) :=
  {u | ∃ j : Fin g, u = pair g D j.val}

private lemma step (g : ℕ) (D : ℝ) (m : ℕ) :
    profile g D m - profile g D (m+1) = pair g D m := by
  funext i
  simp only [Pi.sub_apply, profile, pair]
  split_ifs <;> first | omega | decide

private lemma profile_mem {m : ℕ} (hm : m ≤ g) (D : ℝ) :
    profile g D m ∈ Submodule.span (ZMod 2) (pairs g D) := by
  let S := Submodule.span (ZMod 2) (pairs g D)
  have diff (i : ℕ) (hi : i < g) : profile g D i - profile g D (i+1) ∈ S := by
    rw [step]
    exact Submodule.subset_span (show pair g D i ∈ pairs g D from ⟨⟨i,hi⟩,rfl⟩)
  by_cases hd : 0 < D
  · induction hm using Nat.decreasingInduction with
    | self =>
      have hz : profile g D g = 0 := by
        funext i
        simp only [profile, ite_eq_left hd, Pi.zero_apply, ite_eq_right (show ¬ 2*g < i.val by omega)]
      rw [hz]
      exact S.zero_mem
    | of_succ i hi ih =>
      simpa only [sub_add_cancel] using S.add_mem (diff i hi) ih
  · induction m with
    | zero =>
      have hz : profile g D 0 = 0 := by
        funext i
        simp [profile, hd]
      rw [hz]
      exact S.zero_mem
    | succ i ih =>
      simpa only [sub_sub_cancel] using S.sub_mem (ih (by omega)) (diff i (by omega))

private lemma profile_even {m : ℕ} (hm : m ≤ g) (D : ℝ) :
    ∑ i, profile g D m i = 0 := by
  let j : Index g := ⟨2*m, by omega⟩
  have two : (2 : ZMod 2) = 0 := by decide
  by_cases hd : 0 < D
  · simp only [profile, ite_eq_left hd]
    have hfilter : univ.filter (fun i : Index g => 2*m < i.val) = Ioi j := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Ioi]
      rfl
    rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, mul_one, Fin.card_Ioi]
    have hj : 2*g+1-1-j.val = 2*(g-m) := by dsimp [j]; omega
    rw [hj, Nat.cast_mul, Nat.cast_ofNat, two, zero_mul]
  · simp only [profile, ite_eq_right hd]
    have hfilter : univ.filter (fun i : Index g => i.val < 2*m) = Iio j := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Iio]
      rfl
    rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, mul_one, Fin.card_Iio]
    change ((2*m : ℕ) : ZMod 2) = 0
    rw [Nat.cast_mul, Nat.cast_ofNat, two, zero_mul]

private noncomputable def slot (D : ℝ) (j : Index g) : ℕ :=
  if 0 < D then j.val / 2 else (j.val+1) / 2

private lemma slot_le (D : ℝ) (j : Index g) : slot D j ≤ g := by
  unfold slot
  split <;> omega

private lemma determine {u v : Row g} (j : Index g) (hu : ∑ i, u i = 0)
    (hv : ∑ i, v i = 0) (heq : ∀ i, i ≠ j → u i = v i) : u = v := by
  have h : ∑ i ∈ univ.erase j, u i = ∑ i ∈ univ.erase j, v i :=
    sum_congr rfl fun i hi => heq i (mem_erase.mp hi).1
  rw [← sum_erase_add _ _ (mem_univ j), h] at hu
  rw [← sum_erase_add _ _ (mem_univ j)] at hv
  funext i
  by_cases hi : i = j
  · subst i
    exact add_left_cancel (hu.trans hv.symm)
  exact heq i hi

/-- Away from a single pivot, order determines every sign. Parity fixes the pivot itself. -/
private lemma classify (hD : D ≠ 0) (j : Index g) {x : ℝ} {u : Row g}
    (hs : ∑ i, u i = 0)
    (hu : ∀ i, i ≠ j → u i = signBit (D * (x - e i)))
    (hl : ∀ i < j, e i < x) (hr : ∀ i > j, x < e i) :
    u = profile g D (slot D j) := by
  refine determine j hs (profile_even (slot_le D j) D) ?_
  intro i hi
  rw [hu i hi]
  rcases lt_or_gt_of_ne hi with hij | hij
  · have hij' : i.val < j.val := hij
    have hp := sub_pos.mpr (hl i hij)
    by_cases hd : 0 < D
    · simp only [signBit, ite_eq_right (mul_pos hd hp).not_gt, profile, slot, ite_eq_left hd]
      rw [ite_eq_right (by omega)]
    · have hn := lt_of_le_of_ne (not_lt.mp hd) hD
      simp only [signBit, ite_eq_left (mul_neg_of_neg_of_pos hn hp), profile, slot, ite_eq_right hd]
      rw [ite_eq_left (by omega)]
  · have hij' : j.val < i.val := hij
    have hn := sub_neg.mpr (hr i hij)
    by_cases hd : 0 < D
    · simp only [signBit, ite_eq_left (mul_neg_of_pos_of_neg hd hn), profile, slot, ite_eq_left hd]
      rw [ite_eq_left (by omega)]
    · have hp := lt_of_le_of_ne (not_lt.mp hd) hD
      simp only [signBit, ite_eq_right (mul_pos_of_neg_of_neg hp hn).not_gt, profile, slot, ite_eq_right hd]
      rw [ite_eq_right (by omega)]

private lemma pivot (he : StrictMono e) (x : ℝ) :
    ∃ j : Index g, (∀ i < j, e i < x) ∧ (∀ i > j, x < e i) := by
  let S := univ.filter (fun i => x ≤ e i)
  by_cases hs : S.Nonempty
  · let j := S.min' hs
    have hx : x ≤ e j := (mem_filter.mp (S.min'_mem hs)).2
    refine ⟨j, ?_, fun i hi => hx.trans_lt (he hi)⟩
    intro i hi
    by_contra! hb
    exact hi.not_ge (S.min'_le i (mem_filter.mpr ⟨mem_univ i, hb⟩))
  · refine ⟨Fin.last (2*g), ?_, ?_⟩
    · intro i _
      by_contra! hb
      exact hs ⟨i, mem_filter.mpr ⟨mem_univ i, hb⟩⟩
    · intro i hi
      exact (hi.not_ge (Fin.le_last i)).elim

private lemma branch_eq (he : StrictMono e) (hD : D ≠ 0) (j : Index g) :
    (fun i => signBit (branch e D j i)) = profile g D (slot D j) := by
  apply classify (e := e) hD j (x := e j) (even_sign _ (branch_pos he hD j))
  · intro i hi
    simp only [branch, ite_eq_right hi]
  · exact fun i hi => he hi
  · exact fun i hi => he hi

theorem claim : (letI := Classical.propDecidable;
(∀ (g : ℕ), 1 ≤ g →
  ∀ (e : Fin (2 * g + 1) → ℝ), StrictMono e →
    ∀ D : ℝ, D ≠ 0 →
      let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 := fun u v =>
        Finset.univ.sum (fun i => u i * v i)
      let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
          LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
      let sgnBit : ℝ → ZMod 2 := fun r => if r < 0 then 1 else 0
      let Img : Set (Fin (2 * g + 1) → ZMod 2) :=
        {u | ∃ x : ℝ, 0 < D * Finset.univ.prod (fun i => x - e i) ∧
            u = fun i => sgnBit (D * (x - e i))} ∪
        {u | ∃ j : Fin (2 * g + 1),
            u = fun i => sgnBit (if i = j
              then (Finset.univ.erase j).prod (fun k => e j - e k)
              else D * (e j - e i))}
      let Lpos : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        Submodule.span (ZMod 2) {u | ∃ j : Fin g,
          u = fun i : Fin (2 * g + 1) =>
            if i.val = 2 * j.val + 1 ∨ i.val = 2 * j.val + 2 then 1 else 0}
      let Lneg : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        Submodule.span (ZMod 2) {u | ∃ j : Fin g,
          u = fun i : Fin (2 * g + 1) =>
            if i.val = 2 * j.val ∨ i.val = 2 * j.val + 1 then 1 else 0}
      Submodule.span (ZMod 2) Img = (if 0 < D then Lpos else Lneg))) := by
  intro g _hg e he D hD B V sgnBit Img Lpos Lneg
  have hspan : (if 0 < D then Lpos else Lneg) = Submodule.span (ZMod 2) (pairs g D) := by
    unfold Lpos Lneg pairs pair
    by_cases hd : 0 < D <;> simp only [hd, ite_true, ite_false]
  rw [hspan]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro u hu
    rcases hu with ⟨x,hx,rfl⟩ | ⟨j,rfl⟩
    · obtain ⟨j,hl,hr⟩ := pivot he x
      have hv := classify (e := e) hD j (x := x) (even_sign _ (ordinary_pos hD hx))
        (fun _ _ => rfl) hl hr
      change (fun i => signBit (D * (x - e i))) ∈ Submodule.span (ZMod 2) (pairs g D)
      rw [hv]
      exact profile_mem (slot_le D j) D
    · change (fun i => signBit (branch e D j i)) ∈ Submodule.span (ZMod 2) (pairs g D)
      rw [branch_eq he hD j]
      exact profile_mem (slot_le D j) D
  · have hp (m : ℕ) (hm : m ≤ g) : profile g D m ∈ Submodule.span (ZMod 2) Img := by
      let j : Index g := ⟨2*m, by omega⟩
      have hs : slot D j = m := by unfold slot; dsimp [j]; split <;> omega
      apply Submodule.subset_span
      right
      exact ⟨j, (congrArg (profile g D) hs.symm).trans (branch_eq he hD j).symm⟩
    apply Submodule.span_le.mpr
    rintro u ⟨j,rfl⟩
    rw [← step]
    exact (Submodule.span (ZMod 2) Img).sub_mem (hp j.val j.isLt.le) (hp (j.val+1) j.isLt)

end SchImage

namespace SchLines

noncomputable section

abbrev Ix (g : ℕ) := Fin (2 * g + 1)
abbrev E (g : ℕ) := Ix g → ZMod 2

variable {g : ℕ}

def kerSum (g : ℕ) : Submodule (ZMod 2) (E g) :=
  LinearMap.ker (∑ i : Ix g, LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) i)

def bil (x u : E g) : ZMod 2 := ∑ i, x i * u i

def pair (r : Fin 2) (j : Fin g) : E g :=
  letI := Classical.propDecidable
  fun i => if i.val = 2 * j.val + r.val ∨ i.val = 2 * j.val + (r.val + 1) then 1 else 0

def line (g : ℕ) (r : Fin 2) : Submodule (ZMod 2) (E g) :=
  Submodule.span (ZMod 2) {u | ∃ j : Fin g, u = pair r j}

def left (r : Fin 2) (j : Fin g) : Ix g := ⟨2 * j.val + r.val, by omega⟩
def right (r : Fin 2) (j : Fin g) : Ix g := ⟨2 * j.val + (r.val + 1), by omega⟩

def agree (r : Fin 2) (u : E g) : Prop :=
  ∀ j : Fin g, u (left r j) = u (right r j)

lemma mem_sum (u : E g) : u ∈ kerSum g ↔ ∑ i, u i = 0 := by
  simp [kerSum, LinearMap.mem_ker, LinearMap.sum_apply]

lemma sum_const (c : ZMod 2) : ∑ _i : Ix g, c = c := by
  have two : (2 : ZMod 2) = 0 := by decide
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, two, zero_mul, zero_add, one_mul]

lemma pair_split (r : Fin 2) (j : Fin g) (i : Ix g) :
    pair r j i = (if i = left r j then 1 else 0) + (if i = right r j then 1 else 0) := by
  unfold pair
  split_ifs <;> simp only [Fin.ext_iff, left, right] at * <;> first | decide | omega

lemma bil_pair (r : Fin 2) (j : Fin g) (u : E g) :
    bil (pair r j) u = u (left r j) + u (right r j) := by
  simp [bil, pair_split, add_mul, Finset.sum_add_distrib, ite_mul]

lemma on_left (r : Fin 2) (j k : Fin g) :
    pair r k (left r j) = if j = k then 1 else 0 := by
  unfold pair
  split_ifs <;> simp only [left, Fin.ext_iff] at * <;> omega

lemma on_right (r : Fin 2) (j k : Fin g) :
    pair r k (right r j) = if j = k then 1 else 0 := by
  unfold pair
  split_ifs <;> simp only [right, Fin.ext_iff] at * <;> omega

lemma line_le (g : ℕ) (r : Fin 2) : line g r ≤ kerSum g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  apply (mem_sum (pair r j)).mpr
  have eq := bil_pair r j (fun _ => 1)
  simp only [bil, mul_one] at eq
  exact eq.trans (by decide)

lemma agree_of_mem (r : Fin 2) {u : E g} (hu : u ∈ line g r) : agree r u := by
  unfold line at hu
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨k, rfl⟩ := hw
    intro j
    rw [on_left, on_right]
  | zero => exact fun _ => rfl
  | add x y _ _ hx hy =>
    intro j
    rw [Pi.add_apply, Pi.add_apply, hx j, hy j]
  | smul a x _ hx =>
    intro j
    rw [Pi.smul_apply, Pi.smul_apply, hx j]

lemma rank_line (g : ℕ) (r : Fin 2) : Module.finrank (ZMod 2) (line g r) = g := by
  have li : LinearIndependent (ZMod 2) (fun j : Fin g => pair r j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have eq := congrFun hc (left r j)
    simpa [Finset.sum_apply, Pi.smul_apply, on_left, mul_ite] using eq
  have set_eq : {u : E g | ∃ j : Fin g, u = pair r j} = Set.range (fun j : Fin g => pair r j) := by
    ext u
    exact exists_congr fun _ => eq_comm
  unfold line
  rw [set_eq, finrank_span_eq_card li, Fintype.card_fin]

lemma bil_iff (r : Fin 2) (u : E g) : (∀ x ∈ line g r, bil x u = 0) ↔ agree r u := by
  have z : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  constructor
  · intro h j
    have he := h (pair r j) (Submodule.subset_span (show pair r j ∈
      {w : E g | ∃ k : Fin g, w = pair r k} from ⟨j, rfl⟩))
    rwa [bil_pair, z] at he
  · intro hu x hx
    unfold line at hx
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      rw [bil_pair, z]
      exact hu j
    | zero => simp [bil]
    | add x y _ _ hx hy =>
      calc
        bil (x + y) u = bil x u + bil y u := by
          simp only [bil, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        _ = 0 := by rw [hx, hy, add_zero]
    | smul a x _ hx =>
      calc
        bil (a • x) u = a * bil x u := by
          simp only [bil, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
        _ = 0 := by rw [hx, mul_zero]

lemma rigid {u : E g} (hu : u ∈ kerSum g) (h0 : agree 0 u) (h1 : agree 1 u) : u = 0 := by
  have edge (n : ℕ) (hn : n < 2 * g) :
      u ⟨n, by omega⟩ = u ⟨n + 1, by omega⟩ := by
    let j : Fin g := ⟨n / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one n with he | he
    · have l : (⟨n, by omega⟩ : Ix g) = left 0 j := by
        apply Fin.ext
        change n = 2 * (n / 2) + 0
        omega
      have r : (⟨n + 1, by omega⟩ : Ix g) = right 0 j := by
        apply Fin.ext
        change n + 1 = 2 * (n / 2) + (0 + 1)
        omega
      rw [l, r, h0 j]
    · have l : (⟨n, by omega⟩ : Ix g) = left 1 j := by
        apply Fin.ext
        change n = 2 * (n / 2) + 1
        omega
      have r : (⟨n + 1, by omega⟩ : Ix g) = right 1 j := by
        apply Fin.ext
        change n + 1 = 2 * (n / 2) + (1 + 1)
        omega
      rw [l, r, h1 j]
  have cst : ∀ n, ∀ hn : n < 2 * g + 1, u ⟨n, hn⟩ = u 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      exact (edge n (by omega)).symm.trans (ih (by omega))
  have all : u = fun _ => u 0 := funext fun i => cst i.val i.isLt
  have sum := (mem_sum u).mp hu
  rw [all, sum_const] at sum
  exact funext fun i => (cst i.val i.isLt).trans sum

lemma meet (g : ℕ) : line g 1 ⊓ line g 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  change u = 0
  exact rigid (line_le g 1 hu.1) (agree_of_mem 0 hu.2) (agree_of_mem 1 hu.1)

lemma join (g : ℕ) : line g 1 ⊔ line g 0 = kerSum g := by
  have proper : kerSum g ≠ ⊤ := by
    intro eq
    have one : (fun _ => 1) ∈ kerSum g := eq.symm ▸ Submodule.mem_top
    rw [mem_sum, sum_const] at one
    exact one_ne_zero one
  have upper := Submodule.finrank_lt proper
  rw [Module.finrank_pi, Fintype.card_fin] at upper
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (line g 1) (line g 0)
  rw [meet, finrank_bot, rank_line, rank_line] at dim
  apply Submodule.eq_of_le_of_finrank_le (sup_le (line_le g 1) (line_le g 0))
  omega

lemma ann (r s : Fin 2) (hrs : r ≠ s) (hs : line g r ⊔ line g s = kerSum g)
    (u : E g) (hu : u ∈ kerSum g) :
    (∀ x ∈ line g r, bil x u = 0) ↔ u ∈ line g r := by
  rw [bil_iff]
  refine ⟨?_, agree_of_mem r⟩
  intro ag
  rw [← hs] at hu
  obtain ⟨x, hx, y, hy, eq⟩ := Submodule.mem_sup.mp hu
  have ax := agree_of_mem r hx
  have ay := agree_of_mem s hy
  have both : agree r y := by
    intro j
    have e := ag j
    rw [← eq, Pi.add_apply, Pi.add_apply, ax j] at e
    exact add_left_cancel e
  have yr : ∀ i : Fin 2, agree i y := by
    intro i
    have choice : i = r ∨ i = s := by omega
    rcases choice with h | h
    · exact h.symm ▸ both
    · exact h.symm ▸ ay
  have yz := rigid (line_le g s hy) (yr 0) (yr 1)
  rwa [← eq, yz, add_zero]

end

theorem claim : (letI := Classical.propDecidable;
(∀ (g : ℕ), 1 ≤ g →
      let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 := fun u v =>
        Finset.univ.sum (fun i => u i * v i)
      let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
          LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
      let Lpos : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        Submodule.span (ZMod 2) {u | ∃ j : Fin g,
          u = fun i : Fin (2 * g + 1) =>
            if i.val = 2 * j.val + 1 ∨ i.val = 2 * j.val + 2 then 1 else 0}
      let Lneg : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        Submodule.span (ZMod 2) {u | ∃ j : Fin g,
          u = fun i : Fin (2 * g + 1) =>
            if i.val = 2 * j.val ∨ i.val = 2 * j.val + 1 then 1 else 0}
      Lpos ≤ V ∧ Lneg ≤ V ∧
      Module.finrank (ZMod 2) Lpos = g ∧
      Module.finrank (ZMod 2) Lneg = g ∧
      (∀ u ∈ V, (∀ x ∈ Lpos, B x u = 0) ↔ u ∈ Lpos) ∧
      (∀ u ∈ V, (∀ x ∈ Lneg, B x u = 0) ↔ u ∈ Lneg) ∧
      Lpos ⊓ Lneg = ⊥ ∧
      Lpos ⊔ Lneg = V)) := by
  intro g _ B V Lpos Lneg
  refine ⟨line_le g 1, line_le g 0, rank_line g 1, rank_line g 0, ?_, ?_, meet g, join g⟩
  · exact ann 1 0 (by decide) (join g)
  · exact ann 0 1 (by decide) ((sup_comm _ _).trans (join g))

end SchLines

theorem Conjectures.Erdos.Ms24AllgenusSchaeferDescentAndRealLagrangianImages : (letI := Classical.propDecidable;
(∀ (F : Type) [Field F], (2 : F) ≠ 0 →
  ∀ (g : ℕ), 1 ≤ g →
    ∀ (e : Fin (2 * g + 1) → F), Function.Injective e →
      ∀ D : F, D ≠ 0 →
        (∀ x y : F, y ≠ 0 → y ^ 2 = D * Finset.univ.prod (fun i => x - e i) →
          (∀ i, D * (x - e i) ≠ 0) ∧
          Finset.univ.prod (fun i => D * (x - e i)) = (D ^ g * y) ^ 2) ∧
        let w : Fin (2 * g + 1) → Fin (2 * g + 1) → F := fun j i =>
          if i = j then (Finset.univ.erase j).prod (fun k => e j - e k)
          else D * (e j - e i)
        (∀ j i, w j i ≠ 0) ∧
        (∀ j, Finset.univ.prod (fun i => w j i) =
          (D ^ g * (Finset.univ.erase j).prod (fun k => e j - e k)) ^ 2) ∧
        (∀ i, Finset.univ.prod (fun j => w j i) =
          (D ^ g * (Finset.univ.erase i).prod (fun j => e j - e i)) ^ 2)) ∧
(∀ (g : ℕ), 1 ≤ g →
  let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 := fun u v =>
    Finset.univ.sum (fun i => u i * v i)
  let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
    LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
      LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
  let proj : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g) → ZMod 2) := fun u i => u i.castSucc
  (∀ u ∈ V, B u u = 0) ∧
  (∀ u ∈ V, (∀ v ∈ V, B u v = 0) → u = 0) ∧
  Module.finrank (ZMod 2) V = 2 * g ∧
  Function.Bijective (fun u : V => proj u.1) ∧
  (∀ u ∈ V, ∀ v ∈ V,
    B u v =
      Finset.univ.sum (fun i : Fin (2 * g) => proj u i * proj v i) +
      Finset.univ.sum (proj u) * Finset.univ.sum (proj v))) ∧
(∀ (g : ℕ), 1 ≤ g →
  ∀ (e : Fin (2 * g + 1) → ℝ), StrictMono e →
    ∀ D : ℝ, D ≠ 0 →
      let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 := fun u v =>
        Finset.univ.sum (fun i => u i * v i)
      let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
          LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
      let sgnBit : ℝ → ZMod 2 := fun r => if r < 0 then 1 else 0
      let Img : Set (Fin (2 * g + 1) → ZMod 2) :=
        {u | ∃ x : ℝ, 0 < D * Finset.univ.prod (fun i => x - e i) ∧
            u = fun i => sgnBit (D * (x - e i))} ∪
        {u | ∃ j : Fin (2 * g + 1),
            u = fun i => sgnBit (if i = j
              then (Finset.univ.erase j).prod (fun k => e j - e k)
              else D * (e j - e i))}
      let Lpos : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        Submodule.span (ZMod 2) {u | ∃ j : Fin g,
          u = fun i : Fin (2 * g + 1) =>
            if i.val = 2 * j.val + 1 ∨ i.val = 2 * j.val + 2 then 1 else 0}
      let Lneg : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
        Submodule.span (ZMod 2) {u | ∃ j : Fin g,
          u = fun i : Fin (2 * g + 1) =>
            if i.val = 2 * j.val ∨ i.val = 2 * j.val + 1 then 1 else 0}
      Submodule.span (ZMod 2) Img = (if 0 < D then Lpos else Lneg) ∧
      Lpos ≤ V ∧ Lneg ≤ V ∧
      Module.finrank (ZMod 2) Lpos = g ∧
      Module.finrank (ZMod 2) Lneg = g ∧
      (∀ u ∈ V, (∀ x ∈ Lpos, B x u = 0) ↔ u ∈ Lpos) ∧
      (∀ u ∈ V, (∀ x ∈ Lneg, B x u = 0) ↔ u ∈ Lneg) ∧
      Lpos ⊓ Lneg = ⊥ ∧
      Lpos ⊔ Lneg = V)) := by
  refine ⟨SchField.claim,SchKernel.claim,?_⟩
  intro g hg e he D hD
  exact ⟨SchImage.claim g hg e he D hD,SchLines.claim g hg⟩
