import Mathlib
import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1

theorem Conjectures.Bsd.ClosureHwLayoutDropFinite : (∀ (S : Set Nat.Primes) (F : Finset Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (spin : Bool) (P : Conjectures.Bsd.SeedTests.Window.Palette) (X U D c ζ g : ℝ), 1 ≤ X → P.cap ≤ 4 * X ^ 4 → |ζ| ≤ 1 → 0 ≤ g → Conjectures.Bsd.SeedTests.Window.LayoutBound S θ χ spin P X U D c ζ g → Conjectures.Bsd.SeedTests.Window.LayoutBound (S \ (F : Set Nat.Primes)) θ χ spin P X U (D + 6 * Finset.sum (Finset.product F (Finset.univ : Finset Bool)) Conjectures.Bsd.SeedTests.Window.weight * (10 ^ 12 * X ^ 8 * Conjectures.Bsd.SeedTests.Window.width)) c ζ g) := by
  -- Local application of our reward bound, proved here from the stated imports.
  have reward_bd : (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (P : Conjectures.Bsd.SeedTests.Window.Palette) (χ : Conjectures.Bsd.SeedTests.Window.Color) (q : Conjectures.Bsd.SeedTests.Window.PPIdx) (X x y i t : ℝ) (a : Conjectures.Bsd.SeedTests.Window.Two), q.1 ∈ S → 1 ≤ X → P.cap ≤ 4 * X^4 → |i| ≤ 1 → |P.reward X R χ q x y i t a| ≤ 10^12 * X^8 * Conjectures.Bsd.SeedTests.Window.width) := by
    classical
    open Conjectures.Bsd.SeedTests.Window MeasureTheory in
      intro S θ R P χ q X x y i t a hp hX hP hi
      have hx : 0 < X := by linarith
      have hue1 : |i * hue χ q| ≤ 1 := by
        rw [abs_mul, hue, abs_pow]
        split <;> simpa using hi
      have bound (s : Style) : |P.C s| ≤ 8 * X^4 := by
        rw [abs_of_pos (P.C_pos s)]
        linarith [P.C_le s]
      have hj := jitter_pos X
      have est (b : Two) (u v : ℝ) : |P.payoff X (i * hue χ q) b u v| ≤ 10^12 * X^8 := by
        have base : |P.b X b.1 * P.b X b.2| ≤ (bank X * 2) ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (P.abs_b X _) (P.abs_b X _) (abs_nonneg _)
            (mul_nonneg (bank_nonneg X) (by norm_num))
        have cc := mul_le_mul (bound b.1) (bound b.2) (abs_nonneg _) (by positivity)
        have main : |i * hue χ q * (clip (P.C b.1) u * clip (P.C b.2) v)| ≤
            1 * (8 * X^4 * (8 * X^4)) := by
          rw [abs_mul]
          exact mul_le_mul hue1 ((clip_prod_le ..).trans cc) (abs_nonneg _) zero_le_one
        have err : |jitWeight X * (clip (P.C b.1 / jitter X) u *
            clip (P.C b.2 / jitter X) v)| ≤ 8 * X^4 * (8 * X^4) / 3 := by
          rw [abs_mul, abs_of_nonneg (jitWeight_nonneg X)]
          refine (mul_le_mul_of_nonneg_left (clip_prod_le ..) (jitWeight_nonneg X)).trans ?_
          rw [abs_div, abs_div, abs_of_pos hj, jitWeight]
          calc
            _ = |P.C b.1| * |P.C b.2| / 3 := by field_simp
            _ ≤ _ := div_le_div_of_nonneg_right cc (by norm_num)
        rw [Palette.payoff, abs_mul, abs_of_pos (P.ff_pos _)]
        refine (mul_le_mul (P.ff_le b)
          ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add base main))
            err)) (abs_nonneg _) (by norm_num)).trans ?_
        unfold bank
        linarith [show 0 ≤ X^8 by positivity]
      rw [Palette.reward, Tracks.strip, dite_eq_left hp]
      unfold stripe
      refine abs_int_bound (fun _ => 10^12 * X^8) (integrable_const _) (fun z => est _ _ _) ?_
      rw [integral_const, smul_eq_mul, Measure.real, Rail.strip_univ _ measurableSet_Ioc,
          Real.volume_Ioc, ENNReal.toReal_ofReal', mul_comm]
      refine mul_le_mul_of_nonneg_left (max_le ?_ width_pos.le) (by positivity)
      linarith [show min x (y - shift q) ≤ max x (y - shift q) from min_le_max]
  classical
  open Conjectures.Bsd.SeedTests.Window Finset in
    intro S F θ χ spin P X U D c ζ g hX hcap hζ hg h
    obtain ⟨R, hR⟩ := h
    let R' : Tracks (S \ (F : Set Nat.Primes)) θ :=
      ⟨fun p hp => R.rail p hp.1⟩
    let B := (10:ℝ)^12 * X^8 * width
    have bp : 0 ≤ B := mul_nonneg (by positivity) width_pos.le
    let T := F ×ˢ (univ : Finset Bool)
    let C (d : ℝ) := ∑ q ∈ T, if |d - shift q| ≤ 1 then weight q * B else 0
    have nz (d : ℝ) : 0 ≤ C d := by
      apply sum_nonneg
      intro q _
      split
      · exact mul_nonneg (weight_pos _).le bp
      · exact le_rfl
    have eq (q : PPIdx) (hp : q.1 ∈ S \ (F : Set Nat.Primes)) (x y i t : ℝ) (a : Two) :
        P.reward X R' χ q x y i t a = P.reward X R χ q x y i t a := by
      rw [Palette.reward, Palette.reward, Tracks.strip, Tracks.strip, dite_eq_left hp, dite_eq_left hp.1]
    have cell (x y i t : ℝ) (a : Two) (hi : |i| ≤ 1) :
        P.cellScore X R' χ x y i t a ≤ P.cellScore X R χ x y i t a + C (y-x) := by
      let L := patch S (y-x)
      let L' := patch (S \ (F : Set Nat.Primes)) (y-x)
      have mem {K : Set Nat.Primes} {q : PPIdx} :
          q ∈ patch K (y-x) ↔ q.1 ∈ K ∧ |y-x-shift q| ≤ 1 :=
        Set.Finite.mem_toFinset _
      have sub : L' ⊆ L := fun _ hq => mem.mpr ⟨(mem.mp hq).1.1, (mem.mp hq).2⟩
      let v (q : PPIdx) := weight q * P.reward X R χ q x y i t a
      have he : (∑ q ∈ L', weight q * P.reward X R' χ q x y i t a) = ∑ q ∈ L', v q :=
        sum_congr rfl fun q hq => congrArg (weight q * ·) (eq q (mem.mp hq).1 x y i t a)
      have rem : -(∑ q ∈ L \ L', v q) ≤ C (y-x) := by
        rw [← sum_neg_distrib]
        have ss : L \ L' ⊆ T := by
          intro q hq
          obtain ⟨u, v'⟩ := mem_sdiff.mp hq
          exact mem_product.mpr ⟨by
            by_contra nf
            exact v' (mem.mpr ⟨⟨(mem.mp u).1,nf⟩,(mem.mp u).2⟩),mem_univ _⟩
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun q : PPIdx =>
          if |y-x-shift q| ≤ 1 then weight q * B else 0) ss (by
            intro q _ _
            split
            · exact mul_nonneg (weight_pos q).le bp
            · exact le_rfl))
        apply sum_le_sum
        intro q hq
        obtain ⟨hp,hq'⟩ := mem.mp (mem_sdiff.mp hq).1
        rw [ite_eq_left hq']
        unfold v
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
          (reward_bd S θ R P χ q X x y i t a hp hX hcap hi)) (weight_pos _).le
      unfold Palette.cellScore
      rw [he, ← sum_sdiff sub (f := v)]
      linarith only [rem]
    let K (d : ℝ) := C d + C (-d) + 2 * (C (d+g) + C (-d+g))
    have ks (d : ℝ) : K (-d) = K d := by unfold K; rw [neg_neg];ring
    have kn (d : ℝ) : 0 ≤ K d := by
      unfold K
      exact add_nonneg (add_nonneg (nz _) (nz _))
        (mul_nonneg (by norm_num) (add_nonneg (nz _) (nz _)))
    have ech (x y i t : ℝ) (a : Two) (hi : |i| ≤ 1) :
        P.echoScore X R' χ ζ g x y i t a ≤ P.echoScore X R χ ζ g x y i t a + K (y-x) := by
      have hh : |ζ*i| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul hζ hi (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have hh' := add_le_add (cell (x-g) y _ t a hh) (cell (y-g) x _ t a.swap hh)
      have scaled := mul_le_mul_of_nonneg_left hh' (Real.exp_pos (-g/2)).le
      rw [show y - (x-g) = y-x+g by ring, show x - (y-g) = -(y-x)+g by ring] at scaled
      have small : Real.exp (-g/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hg])
      have cost := mul_le_mul_of_nonneg_right small (add_nonneg (nz (y-x+g)) (nz (-(y-x)+g)))
      unfold Palette.echoScore K
      linarith only [scaled, cell x y i t a hi, cost, nz (-(y-x)), nz (y-x+g), nz (-(y-x)+g)]
    have sort (x y i t : ℝ) (a : Two) (hi : |i| ≤ 1) :
        P.sortedScore X R' χ ζ g x y i t a ≤ P.sortedScore X R χ ζ g x y i t a + K (y-x) := by
      unfold Palette.sortedScore
      split
      · exact ech _ _ _ _ _ hi
      · rw [← ks (y-x),neg_sub]
        exact ech _ _ _ _ _ hi
    refine ⟨R', ?_⟩
    intro n s x m σ hx sep hm t a
    let W := (∑ q ∈ T, weight q) * B
    have row (u : Fin n → ℝ) (hu : ∀ j k, |u j - u k| = |x j - x k|) :
        ∑ j ∈ s, C (u j) ≤ W := by
      unfold W C
      rw [sum_comm, sum_mul]
      apply sum_le_sum
      intro q _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have single : (s.filter (fun j => |u j - shift q| ≤ 1)).card ≤ 1 := by
        apply card_le_one.mpr
        intro j hj k hk
        obtain ⟨js,lj⟩ := mem_filter.mp hj
        obtain ⟨ks',lk⟩ := mem_filter.mp hk
        by_contra ne
        have hfar := sep.spaced j js k ks' ne
        rw [← hu] at hfar
        have lt : |u j - u k| ≤ 100 := by
          rw [abs_le]
          have xj := abs_le.mp lj
          have xk := abs_le.mp lk
          constructor <;> linarith only [xj.1,xj.2,xk.1,xk.2]
        exact (not_lt.mpr lt) hfar
      exact mul_le_of_le_one_left (mul_nonneg (weight_pos _).le bp) (by exact_mod_cast single)
    have rows (i : Fin n) : (∑ j ∈ s, K (x j - x i)) ≤ 6 * W := by
      have z1 := row (fun j => x j - x i) (fun j k => by rw [sub_sub_sub_cancel_right])
      have z2 := row (fun j => -(x j - x i)) (fun j k => by
        rw [show -(x j - x i) - -(x k - x i) = -(x j - x k) by ring, abs_neg])
      have z3 := row (fun j => x j - x i + g) (fun j k => by
        rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right])
      have z4 := row (fun j => -(x j - x i) + g) (fun j k => by
        rw [show -(x j - x i) + g - (-(x k - x i) + g) = -(x j - x k) by ring, abs_neg])
      simp only [K, sum_add_distrib, ← mul_sum]
      linarith only [z1,z2,z3,z4]
    let V (i j : Fin n) := m i ^ 2 * K (x j - x i)
    have hv : (∑ i ∈ s, ∑ j ∈ s, V i j) ≤ 6 * W * ∑ i ∈ s, m i^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      unfold V
      rw [← mul_sum, mul_comm (6*W)]
      exact mul_le_mul_of_nonneg_left (rows _) (sq_nonneg _)
    have err : off s m (fun i j => K (x j - x i)) ≤ 6 * W * ∑ i ∈ s, m i^2 := by
      let z (p : Fin n × Fin n) := m p.1 * m p.2 * K (x p.2 - x p.1)
      have big : off s m (fun i j => K (x j - x i)) ≤ ∑ p ∈ s ×ˢ s, z p := by
        refine sum_le_sum_of_subset_of_nonneg (f := z) ?_ ?_
        · intro p hp
          obtain ⟨h1,h2,_⟩ := mem_offDiag.mp hp
          exact mem_product.mpr ⟨h1,h2⟩
        · exact fun p _ _ => mul_nonneg (mul_nonneg (hm _).le (hm _).le) (kn _)
      apply big.trans
      rw [sum_product]
      have half : (∑ i ∈ s, ∑ j ∈ s, z (i,j)) ≤
          ∑ i ∈ s, ∑ j ∈ s, (V i j + V j i)/2 := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        have sym : K (x i - x j) = K (x j - x i) := by rw [← neg_sub, ks]
        change m i * m j * K (x j - x i) ≤
          (m i ^ 2 * K (x j - x i) + m j ^ 2 * K (x i - x j)) / 2
        rw [sym]
        linarith only [mul_nonneg (sq_nonneg (m i - m j)) (kn (x j - x i))]
      apply half.trans
      simp only [← sum_div, sum_add_distrib]
      have sw : (∑ i ∈ s, ∑ j ∈ s, V j i) = ∑ i ∈ s, ∑ j ∈ s, V i j := sum_comm
      linarith only [hv, sw]
    have old := hR n s x m σ hx sep hm t a
    rw [mul_assoc 6,add_mul]
    refine le_trans ?_ (add_le_add old err)
    unfold off
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hm _).le (hm _).le)
    have good : |mark spin (σ p.1) (σ p.2)| ≤ 1 := by unfold mark;split <;> norm_num
    have hsort := sort (x p.1) (x p.2) _ t (a p.1,a p.2) good
    linarith only [hsort]
