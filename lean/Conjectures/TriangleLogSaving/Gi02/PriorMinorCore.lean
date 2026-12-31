import Conjectures.TriangleLogSaving.Gi02.PriorBase
import Conjectures.TriangleLogSaving.Dc04.Minor

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Adapted from our verified DC04 minor arc argument.
open Finset Filter Real DR AreaH
open scoped Topology Classical ComplexConjugate
noncomputable section
namespace FArc.MinorAux

private theorem chord (x : ℝ) : 4 * |x - round x| ≤ ‖e x - 1‖ := by
  have hz : e (round x) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨round x, ?_⟩
    push_cast
    ring
  have h : e x = e (x - round x) := by
    rw [sub_eq_add_neg, e_add, e_neg, hz, star_one, mul_one]
  rw [h, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [show 2*π*(x-round x)/2 = π*(x-round x) by ring]
  have hb : |π*(x-round x)| ≤ π/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (abs_sub_round x) Real.pi_pos.le
  have hh := Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hh
  linarith

private theorem geob {P : ℕ} (x W : ℝ)
    (hx : W ≤ |x - round x| * P) :
    ‖∑ p ∈ range P, e (x*p)‖ * W ≤ P := by
  have hh : (∑ p ∈ range P, e (x*p)) * (e x - 1) = e x ^ P - 1 := by
    have hpow (p : ℕ) : e (x*p) = e x ^ p := by
      unfold e
      rw [← Complex.exp_nat_mul]
      push_cast
      congr 1
      ring
    simp_rw [hpow]
    exact geom_sum_mul _ _
  have hd := norm_sub_le (e x ^ P) 1
  rw [← hh, norm_mul, norm_pow, norm_e, one_pow, norm_one] at hd
  have hf := mul_le_mul_of_nonneg_left (chord x) (norm_nonneg (∑ p ∈ range P, e (x*p)))
  apply le_trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by nlinarith [hf.trans hd])

private theorem avoid {x y B P : ℕ} {a W : ℝ} (hx : x ≤ B) (hy : y ≤ B)
    (D : Finset ℕ) (hd : ∀ d ∈ Icc 1 B, ∀ z : ℤ, |a*d-z| * P ≤ W → d ∈ D)
    (hb : y ∉ insert x ((D.image (x + ·)) ∪ (D.image (x - ·)))) :
    W ≤ |a*x-a*y - round (a*x-a*y)| * P := by
  by_contra! hh
  apply hb
  let z := round (a*x-a*y)
  rcases lt_trichotomy x y with h|h|h
  · apply mem_insert_of_mem
    apply mem_union_left
    apply mem_image.mpr
    refine ⟨y-x, hd _ (mem_Icc.mpr ⟨by omega, by omega⟩) (-z) ?_, by omega⟩
    rw [Nat.cast_sub h.le, Int.cast_neg, show a*((y:ℝ)-x) - -↑z = -(a*x-a*y-z) by ring,
      abs_neg]
    exact hh.le
  · exact mem_insert.mpr (Or.inl h.symm)
  · apply mem_insert_of_mem
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨x-y, hd _ (mem_Icc.mpr ⟨by omega, by omega⟩) z ?_, by omega⟩
    rw [Nat.cast_sub h.le, mul_sub]
    exact hh.le

def okU (n x u : ℕ) := x ≤ u ∧ n ≤ 4*(x*u) ∧ 2*(x*u) < n

private def seg (n P x y : ℕ) :=
  (range (P+1)).filter fun u => okU n x u ∧ okU n y u

private theorem segment {n P x y : ℕ} (a W : ℝ)
    (hw : W ≤ |a - round a| * P) :
    ‖∑ u ∈ seg n P x y, e (a*u)‖ * W ≤ 2*(P+1:ℝ) := by
  let s := seg n P x y
  change ‖∑ u ∈ s, e (a*u)‖ * W ≤ _
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]; positivity
  let l := s.min' h
  let r := s.max' h
  have hl : l ∈ s := min'_mem _ _
  have hr : r ∈ s := max'_mem _ _
  have hlr : l ≤ r := le_max' _ _ hl
  have hrp : r < P+1 := mem_range.mp (mem_filter.mp hr).1
  have he : s = Ico l (r+1) := by
    ext u
    rw [mem_Ico]
    refine ⟨fun hu => ⟨min'_le _ _ hu, Nat.lt_succ_of_le (le_max' _ _ hu)⟩, ?_⟩
    rintro ⟨hu,hv⟩
    have hv' : u ≤ r := by omega
    have aux (z : ℕ) (h₁ : okU n z l) (h₂ : okU n z r) : okU n z u :=
      ⟨h₁.1.trans hu, h₁.2.1.trans (by gcongr),
        lt_of_le_of_lt (by gcongr) h₂.2.2⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      aux x (mem_filter.mp hl).2.1 (mem_filter.mp hr).2.1,
      aux y (mem_filter.mp hl).2.2 (mem_filter.mp hr).2.2⟩
  have aux (k : ℕ) (hk : k ≤ P+1) :
      ‖∑ u ∈ range k, e (a*u)‖ * W ≤ (P:ℝ)+1 := by
    have h₁ := geob (P := k) a (|a-round a| * k) le_rfl
    by_cases hk' : k = 0
    · simp [hk']; positivity
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hk')
    calc
      _ ≤ ‖∑ u ∈ range k, e (a*u)‖ * (|a-round a| * P) * k := by gcongr
      _ = ‖∑ u ∈ range k, e (a*u)‖ * (|a-round a| * k) * P := by ring
      _ ≤ (k:ℝ)*P := by gcongr
      _ ≤ _ := by nlinarith
  rw [he, sum_Ico_eq_sub _ (by omega : l ≤ r+1)]
  by_cases hw' : 0 ≤ W
  · apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hw').trans
    rw [add_mul]
    linarith [aux l (by omega), aux (r+1) (by omega)]
  exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (le_of_not_ge hw')).trans (by positivity)

def inner (n : ℕ) (X : Finset ℕ) (a : ℝ) (u : ℕ) :=
  ∑ x ∈ X, if okU n x u then e (a*x*u) else 0

private theorem expand (n P : ℕ) (X : Finset ℕ) (a : ℝ) :
    (∑ u ∈ range (P+1), ‖inner n X a u‖^2) ≤
    ∑ x ∈ X, ∑ y ∈ X, ‖∑ u ∈ seg n P x y, e ((a*x-a*y)*u)‖ := by
  have he : ((∑ u ∈ range (P+1), ‖inner n X a u‖^2 : ℝ) : ℂ) =
      ∑ x ∈ X, ∑ y ∈ X, ∑ u ∈ seg n P x y, e ((a*x-a*y)*u) := by
    simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, inner, map_sum,
      sum_mul, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [seg, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    rw [show (a*y-a*x)*(u:ℝ) = a*y*u + -(a*x*u) by ring, e_add, e_neg, Complex.star_def]
    by_cases hx : okU n x u <;> by_cases hy : okU n y u <;> simp [hx,hy]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

private theorem rows {n P B : ℕ} {X : Finset ℕ} {a W R : ℝ} (x : ℕ) (hx : x ≤ B)
    (hu : X ⊆ Icc 1 B) (D : Finset ℕ) (hd : ∀ d ∈ Icc 1 B, ∀ z : ℤ, |a*d-z| * P ≤ W → d ∈ D)
    (hr : 0 ≤ R) (hw : R ≤ W) (hb : R ≤ B) (hc : D.card * R ≤ B) :
    (∑ y ∈ X, ‖∑ u ∈ seg n P x y, e ((a*x-a*y)*u)‖) * R ≤
      (P+1:ℝ) * (5*B) := by
  let S := insert x ((D.image (x + ·)) ∪ (D.image (x - ·)))
  have hs : S.card ≤ 1 + (D.card + D.card) := by
    have hh := card_insert_le x ((D.image (x + ·)) ∪ (D.image (x - ·)))
    apply hh.trans
    rw [add_comm]
    exact Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _
  have hs' : (S.card:ℝ)*R ≤ 3*B := by
    have ht : (S.card:ℝ) ≤ 1 + (D.card + (D.card:ℝ)) := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_right ht hr]
  have hI : (X.card:ℝ) ≤ B := by exact_mod_cast (by simpa using card_le_card hu : X.card ≤ B)
  calc
    _ ≤ ∑ y ∈ X, (P+1:ℝ) * (2 + if y ∈ S then R else 0) := by
      rw [sum_mul]
      refine sum_le_sum fun y hy => ?_
      split
      next =>
        have hn : ‖∑ u ∈ seg n P x y, e ((a*x-a*y)*u)‖ ≤ (P+1:ℝ) := by
          apply (norm_sum_le _ _).trans
          simp only [norm_e, sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast (card_filter_le (range (P+1)) _).trans_eq (card_range _)
        exact mul_le_mul hn (by linarith) hr (by positivity)
      next hyS =>
        rw [add_zero, mul_comm _ (2:ℝ)]
        exact segment _ _ (hw.trans (avoid hx (mem_Icc.mp (hu hy)).2 D hd hyS))
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he : ((X.filter (· ∈ S)).card:ℝ) ≤ S.card := by
        exact_mod_cast card_le_card (show X.filter (· ∈ S) ⊆ S from
          fun _ hy => (mem_filter.mp hy).2)
      linarith [mul_le_mul_of_nonneg_right he hr]

theorem core {T n P B : ℕ} (h : Okay T n P B) {a : ℝ} (ha : ¬near n a (T^400))
    (X Y : Finset ℕ) (hx : X ⊆ Icc 1 B) (hy : Y ⊆ range (P+1)) :
    ‖∑ u ∈ Y, inner n X a u‖ * (T:ℝ)^3 ≤ 5*(n:ℝ) := by
  have hb := h.2.2.1
  let D := (Icc 1 B).filter fun (d : ℕ) => ∃ z : ℤ, |a*d-z| * P ≤ (T:ℝ)^100
  have hc : (D.card:ℝ) * (T:ℝ)^90 ≤ B := crowd h ha
  have hX : (X.card:ℝ) ≤ B := by exact_mod_cast (by simpa using card_le_card hx : X.card ≤ B)
  have hY : (Y.card:ℝ) ≤ (P:ℝ)+1 := by exact_mod_cast (card_le_card hy).trans_eq (card_range _)
  have hh : (∑ u ∈ Y, ‖inner n X a u‖^2) * (T:ℝ)^6 ≤ (B:ℝ)*((P+1:ℝ)*(5*B)) := by
    apply (mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hy
      (fun i _ _ => sq_nonneg _)).trans (expand n P X a)) (by positivity : 0 ≤ (T:ℝ)^6)).trans
    rw [sum_mul]
    apply le_trans (b := ∑ _x ∈ X, (P+1:ℝ)*(5*B))
    · refine sum_le_sum fun x hx' => rows (R := (T:ℝ)^6) (P := P) (a := a) (W := (T:ℝ)^100)
        x (mem_Icc.mp (hx hx')).2 hx D ?_ (by positivity)
        (pow_le_pow_right₀ hb.one (by decide)) (hb.more (by decide)) ?_
      · exact fun d hd z hz => mem_filter.mpr ⟨hd, z, hz⟩
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.one (by decide : 6 ≤ 90))
        (by positivity : 0 ≤ (D.card:ℝ))).trans hc
    rw [sum_const, nsmul_eq_mul]
    gcongr
  have hp : (1:ℝ) ≤ P := by exact_mod_cast h.2.1.xpos
  have hn : (P:ℝ)*B ≤ n := by exact_mod_cast h.2.2.2.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← pow_mul]
  calc
    _ ≤ (Y.card:ℝ)*(∑ u ∈ Y, ‖inner n X a u‖^2)*(T:ℝ)^6 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        sq_sum_le_card_mul_sum_sq
    _ ≤ (2*(P:ℝ))*((B:ℝ)*((2*P:ℝ)*(5*B))) := by
      rw [mul_assoc]
      apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
      exact hh.trans (by gcongr; linarith)
    _ = 20*((P:ℝ)*B)^2 := by ring
    _ ≤ 25*(n:ℝ)^2 := by gcongr; norm_num
    _ = _ := by ring
end FArc.MinorAux
