import Mathlib

open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV

private def ker (B X Y : Finset ℕ) : ℝ :=
  B.card * ((X ∩ Y).card : ℝ) / ((X.card : ℝ) * Y.card)

private def dev (B X : Finset ℕ) (z : ℕ) : ℝ :=
  (if z ∈ X then (B.card : ℝ) / X.card else 0) - 1

private lemma gram (B X Y : Finset ℕ) (hx : X ⊆ B) (hy : Y ⊆ B)
    (px : 0 < (X.card : ℝ)) (py : 0 < (Y.card : ℝ)) (pb : 0 < (B.card : ℝ)) :
    ker B X Y - 1 = (∑ z ∈ B, dev B X z * dev B Y z) / B.card := by
  have fx : B.filter (· ∈ X) = X := by ext z; simp; exact fun h => hx h
  have fy : B.filter (· ∈ Y) = Y := by ext z; simp; exact fun h => hy h
  unfold ker dev
  simp only [sub_mul, mul_sub, one_mul, mul_one, sum_sub_distrib, ite_mul, zero_mul,
    mul_ite, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  simp only [fx, fy, filter_mem_eq_inter, inter_comm Y X]
  field_simp
  ring

private def mass (S : Finset ℕ) (K : Fin 7 → ℕ → ℕ → ℝ) (t : Finset (Fin 7))
    (w : ℕ → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, (∏ i ∈ t, K i x y) * w x * w y

private lemma step (S : Finset ℕ) (K : Fin 7 → ℕ → ℕ → ℝ)
    (t : Finset (Fin 7)) (i : Fin 7) (hi : i ∉ t)
    (B : Finset ℕ) (v : ℕ → ℕ → ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, K i x y - 1 = (∑ z ∈ B, v x z * v y z) / B.card)
    (ht : ∀ w, 0 ≤ mass S K t w) (w : ℕ → ℝ) :
    mass S K t w ≤ mass S K (insert i t) w := by
  have eq : mass S K (insert i t) w - mass S K t w =
      (∑ z ∈ B, mass S K t (fun x => w x * v x z)) / B.card := by
    unfold mass
    rw [sum_comm (s := B)]
    simp only [← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm (s := B)]
    refine sum_congr rfl fun y hy => ?_
    rw [prod_insert hi, show K i x y = (∑ z ∈ B, v x z * v y z) / B.card + 1 from
      sub_eq_iff_eq_add.mp (h x hx y hy)]
    simp only [← sum_div, add_mul, one_mul, add_sub_cancel_right, div_mul_eq_mul_div,
      sum_mul]
    simp only [sum_div]
    exact sum_congr rfl fun z _ => by ring
  exact sub_nonneg.mp (eq.symm ▸ div_nonneg (sum_nonneg fun _ _ => ht _) (by positivity))

private lemma compareMass (S : Finset ℕ) (K : Fin 7 → ℕ → ℕ → ℝ)
    (B : Fin 7 → Finset ℕ) (v : Fin 7 → ℕ → ℕ → ℝ)
    (h : ∀ i, ∀ x ∈ S, ∀ y ∈ S, K i x y - 1 =
      (∑ z ∈ B i, v i x z * v i y z) / (B i).card) :
    (S.card : ℝ)^2 ≤ mass S K univ (fun _ => 1) ∧
    ∀ i, mass S K (univ.erase i) (fun _ => 1) ≤ mass S K univ (fun _ => 1) := by
  have aux (t : Finset (Fin 7)) (w : ℕ → ℝ) :
      (∑ x ∈ S, w x)^2 ≤ mass S K t w := by
    induction t using Finset.induction_on generalizing w with
    | empty => simp [mass, sq, sum_mul_sum]
    | @insert i t hi ih =>
      exact (ih w).trans (step S K t i hi (B i) (v i) (h i)
        (fun u => (sq_nonneg _).trans (ih u)) w)
  refine ⟨by simpa using aux univ (fun _ => 1), fun i => ?_⟩
  simpa using step S K (univ.erase i) i (notMem_erase _ _) (B i) (v i) (h i)
    (fun u => (sq_nonneg _).trans (aux _ u)) (fun _ => 1)

private lemma selectPair (S : Finset ℕ) (K : Fin 7 → ℕ → ℕ → ℝ)
    (bad : ℕ → ℕ → Prop) [DecidableRel bad] (D a : ℝ) (pa : 0 < a)
    (hw : ∀ x ∈ S, ((S.filter (bad x)).card : ℝ) ≤ D)
    (hs : 0 < (S.card : ℝ)) (hD : 4 * D < S.card * a)
    (hn : ∀ i, ∀ x ∈ S, ∀ y ∈ S, 0 ≤ K i x y)
    (hu : ∀ x ∈ S, ∀ y ∈ S, (∏ i, K i x y) * a ≤ 1)
    (hm : (S.card : ℝ)^2 ≤ mass S K univ (fun _ => 1) ∧
      ∀ i, mass S K (univ.erase i) (fun _ => 1) ≤ mass S K univ (fun _ => 1)) :
    ∃ x ∈ S, ∃ y ∈ S, ¬ bad x y ∧ ∀ i, 1 / 16 ≤ K i x y := by
  by_contra! h
  let F (t : Finset (Fin 7)) (x y : ℕ) := ∏ i ∈ t, K i x y
  have pt (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      F univ x y ≤ (if bad x y then 1 / a else 0) +
        ∑ i : Fin 7, F (univ.erase i) x y / 16 := by
    have pos (i : Fin 7) (_ : i ∈ univ) : 0 ≤ F (univ.erase i) x y :=
      prod_nonneg fun j _ => hn j x hx y hy
    split
    · exact le_add_of_le_of_nonneg ((le_div_iff₀ pa).2 (hu x hx y hy))
        (sum_nonneg fun i hi => div_nonneg (pos i hi) (by norm_num))
    next no =>
      obtain ⟨i, hi⟩ := h x hx y hy no
      rw [zero_add]
      refine le_trans ?_ (single_le_sum (f := fun j => F (univ.erase j) x y / 16)
        (fun j hj => div_nonneg (pos j hj) (by norm_num)) (mem_univ i))
      calc
        _ = K i x y * F (univ.erase i) x y := (mul_prod_erase _ _ (mem_univ i)).symm
        _ ≤ 1 / 16 * F (univ.erase i) x y := mul_le_mul_of_nonneg_right hi.le (pos i (mem_univ i))
        _ = _ := by ring
  let M := mass S K univ (fun _ => 1)
  have b : (∑ x ∈ S, ∑ y ∈ S, if bad x y then 1 / a else 0) < (S.card : ℝ)^2 / 4 := by
    calc
      _ ≤ ∑ _x ∈ S, D / a := by
        refine sum_le_sum fun x hx => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (hw x hx) pa.le
      _ < _ := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_lt_iff₀ pa]
        nlinarith [mul_lt_mul_of_pos_left hD hs]
  have c : (∑ x ∈ S, ∑ y ∈ S, ∑ i : Fin 7, F (univ.erase i) x y / 16) ≤ 7 * (M / 16) := by
    simp_rw [sum_comm (s := S) (t := (univ : Finset (Fin 7)))]
    calc
      _ ≤ ∑ _i : Fin 7, M / 16 := by
        refine sum_le_sum fun i _ => ?_
        simp only [← sum_div]
        exact div_le_div_of_nonneg_right (by simpa [mass, F, M] using hm.2 i) (by norm_num)
      _ = _ := by simp
  have u := sum_le_sum fun x hx => sum_le_sum fun y hy => pt x hx y hy
  simp only [sum_add_distrib] at u
  have v : (∑ x ∈ S, ∑ y ∈ S, F univ x y) = M := by simp [M, mass, F]
  rw [v] at u
  have m : (S.card : ℝ)^2 ≤ M := hm.1
  linarith [sq_nonneg (S.card : ℝ)]

theorem match_many (S : Finset ℕ) (A : Fin 7 → ℕ → Finset ℕ) (B : Fin 7 → Finset ℕ)
    (d q : Fin 7 → ℝ) (bad : ℕ → ℕ → Prop) [DecidableRel bad] (D : ℝ)
    (hd : ∀ i, 0 < d i ∧ d i ≤ 1) (hq : ∀ i, 0 < q i)
    (hb : ∀ i, 0 < (B i).card) (hu : ∀ i, ∀ x ∈ S, A i x ⊆ B i)
    (ha : ∀ i, ∀ x ∈ S, d i * (B i).card ≤ (A i x).card ∧ q i ≤ (A i x).card)
    (hw : ∀ x ∈ S, ((S.filter (bad x)).card : ℝ) ≤ D)
    (hs : 0 < (S.card:ℝ)) (hD : 4 * D < S.card * (∏ i, d i)^2) :
    ∃ x ∈ S, ∃ y ∈ S, ¬ bad x y ∧ ∀ i, d i * q i / 16 ≤ ((A i x ∩ A i y).card : ℝ) := by
  let K := fun i x y => ker (B i) (A i x) (A i y)
  have pb (i) : 0 < ((B i).card : ℝ) := by exact_mod_cast hb i
  have pos (i x) (hx : x ∈ S) : 0 < ((A i x).card : ℝ) := (hq i).trans_le (ha i x hx).2
  have hm := compareMass S K B (fun i x => dev (B i) (A i x))
    (fun i x hx y hy => gram _ _ _ (hu i x hx) (hu i y hy) (pos i x hx) (pos i y hy) (pb i))
  have nn (i x y) : 0 ≤ K i x y := by unfold K ker; positivity
  have ub (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      (∏ i, K i x y) * (∏ i, d i)^2 ≤ 1 := by
    rw [← prod_pow, ← prod_mul_distrib]
    refine Finset.prod_le_one₀ (fun i _ => mul_nonneg (nn i x y) (sq_nonneg _)) ?_
    intro i _
    have hxy : ((A i x ∩ A i y).card : ℝ) ≤ (B i).card := by
      exact_mod_cast card_le_card (Subset.trans (inter_subset_left) (hu i x hx))
    unfold K ker
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (pos i x hx) (pos i y hy)), one_mul]
    calc
      _ ≤ (B i).card * ((B i).card : ℝ) * d i ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (pb i).le) (sq_nonneg _)
      _ = d i * (B i).card * (d i * (B i).card) := by ring
      _ ≤ _ := mul_le_mul (ha i x hx).1 (ha i y hy).1
        (mul_pos (hd i).1 (pb i)).le (pos i x hx).le
  obtain ⟨x, hx, y, hy, hbad, h⟩ := selectPair S K bad D _
    (pow_pos (prod_pos fun i _ => (hd i).1) 2) hw hs hD (fun i x _ y _ => nn i x y) ub hm
  refine ⟨x, hx, y, hy, hbad, fun i => ?_⟩
  have e := (le_div_iff₀ (mul_pos (pos i x hx) (pos i y hy))).mp (h i)
  apply le_of_mul_le_mul_left _ (pb i)
  calc
    _ = 1 / 16 * (d i * (B i).card * q i) := by ring
    _ ≤ 1 / 16 * (((A i x).card : ℝ) * (A i y).card) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (ha i x hx).1 (ha i y hy).2
        (hq i).le (pos i x hx).le) (by norm_num)
    _ ≤ _ := e

end PairV
