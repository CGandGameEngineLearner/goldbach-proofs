import Conjectures.TriangleLogSaving.Dc07.Defs

open Finset
open scoped Classical
noncomputable section
namespace Lanes

open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}

theorem factors {N x : ℕ} (hx : x ∈ fine N) (hn : ¬x.Prime) :
    x.minFac.Prime ∧ (x/x.minFac).Prime ∧ x.minFac < x/x.minFac ∧ x.minFac * (x/x.minFac) = x := by
  simp only [fine, mem_filter, mem_Icc] at hx
  obtain ⟨⟨⟨⟨hx0,hxN⟩,_⟩,_,hc⟩,hs⟩ := hx
  have hm := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hp := Nat.minFac_prime (n := x) (fun h => hs ⟨1, by simp [h]⟩)
  have hq := Nat.minFac_le_div hx0 hn
  refine ⟨hp, ?_, hq.lt_of_ne (fun he => hs ⟨x.minFac, by rw [sq]; exact (congrArg (x.minFac * ·) he).trans hm⟩), hm⟩
  by_contra h
  have hb := hp.two_le.trans hq
  have hl := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : x/x.minFac ≠ 1)).two_le
    ((Nat.minFac_dvd _).trans (show x/x.minFac ∣ x from ⟨_, hm.symm.trans (mul_comm _ _)⟩))
  have hh := (Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega) h)
  exact (not_le_of_gt hc) (calc
    x.minFac^3 = x.minFac * x.minFac^2 := by ring
    _ ≤ x.minFac * (x/x.minFac) := Nat.mul_le_mul_left _ hh
    _ ≤ N := hm.le.trans hxN)

private def mark (u : ℝ) (x : ℕ) : ℕ := if (x : ℝ) ≤ u then 1 else 0

private def thresholdFee (u : ℝ) (x : ℕ) := mark u x.minFac + mark u (x/x.minFac)

private theorem totalFee (g : Site K Z N D X V d δ) {S : Finset ℕ} (hs : S ⊆ fine N)
    (u : ℝ) (hu : u ≤ D) :
    ∑ x ∈ S.filter (fun x => ¬x.Prime), thresholdFee u x =
      ∑ p ∈ (Icc 1 D).filter (fun (p : ℕ) => p.Prime ∧ (p : ℝ) ≤ u),
        (S.filter fun x => p ∣ x).card := by
  let P := (Icc 1 D).filter (fun (p : ℕ) => p.Prime ∧ (p : ℝ) ≤ u)
  simp only [card_filter]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  have hf := hs hx
  by_cases h : x.Prime
  · rw [ite_eq_right (not_not.mpr h)]
    symm
    apply sum_eq_zero
    intro p hp
    obtain ⟨hi,hp,_⟩ := mem_filter.mp hp
    apply ite_eq_right
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq hp h).mp hd
    have hl := (mem_Icc.mp hi).2
    simp only [fine, mem_filter] at hf
    have := g.lowD
    omega
  rw [ite_eq_left h]
  obtain ⟨hp,hq,hlt,hm⟩ := factors hf h
  have single (p : ℕ) (hpr : p.Prime) :
      mark u p = ∑ j ∈ P, if j = p then 1 else 0 := by
    have he : p ∈ P ↔ (p : ℝ) ≤ u := by
      refine ⟨fun hh => (mem_filter.mp hh).2.2, fun hh => ?_⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, by exact_mod_cast hh.trans hu⟩, hpr, hh⟩
    simp [mark, he]
  rw [thresholdFee, single _ hp, single _ hq, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hjp := (mem_filter.mp hj).2.1
  have he : j ∣ x ↔ j = x.minFac ∨ j = x/x.minFac := by
    conv => lhs; rw [← hm]
    rw [hjp.dvd_mul, Nat.prime_dvd_prime_iff_eq hjp hp, Nat.prime_dvd_prime_iff_eq hjp hq]
  simp only [he]
  split_ifs <;> omega

private theorem reverseFee (U : ℕ → ℝ) (x n : ℕ) :
    ∑ i ∈ range n, thresholdFee (U i) x =
    ∑ i ∈ range n, (mark (U i) x.minFac + mark (U (n-1-i)) (x/x.minFac)) := by
  simp only [thresholdFee, sum_add_distrib]
  rw [sum_range_reflect (fun j => mark (U j) (x/x.minFac)) n]

private theorem lowerFee (g : Site K Z N D X V d δ) (U : ℕ → ℝ)
    (hu : ∀ i ≤ K, 0 < U i ∧ U i ≤ D ∧ X ≤ U i * U (K-i))
    {x : ℕ} (hx : x ∈ fine N) (hn : ¬x.Prime) :
    K+1 ≤ ∑ i ∈ range (K+1), thresholdFee (U i) x := by
  rw [reverseFee, Nat.add_sub_cancel]
  have hm := (factors hx hn).2.2.2
  simp only [fine, mem_filter] at hx
  have h2 : 2*(x : ℝ) < N := by exact_mod_cast hx.1.1.2.2
  have hX : (x : ℝ) < X := by linarith [g.half]
  calc
    K+1 = ∑ _i ∈ range (K+1), 1 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hpos,_,hb⟩ := hu i (Nat.le_of_lt_succ (mem_range.mp hi))
      have hor : (x.minFac : ℝ) ≤ U i ∨ ((x/x.minFac : ℕ) : ℝ) ≤ U (K-i) := by
        by_contra! h
        have hmul := mul_lt_mul_of_pos_of_nonneg h.1.le h.2 hpos (by positivity)
        rw [← Nat.cast_mul, hm] at hmul
        linarith
      unfold mark
      rcases hor with he|he <;> simp [he]

private def inside (u v : ℝ) (x : ℕ) : Prop :=
  (x.minFac : ℝ) ≤ u ∧ ((x/x.minFac : ℕ) : ℝ) ≤ v

private theorem upperFee (U : ℕ → ℝ) (x K : ℕ) :
    ∑ i ∈ range (K+1), thresholdFee (U i) x ≤
    K+2 + ∑ i ∈ range K, if inside (U i) (U (K-1-i)) x then 1 else 0 := by
  rw [sum_range_succ, reverseFee]
  have h : thresholdFee (U K) x ≤ 2 := by unfold thresholdFee mark; split_ifs <;> decide
  suffices (∑ i ∈ range K, (mark (U i) x.minFac + mark (U (K-1-i)) (x/x.minFac))) ≤
      (∑ _i ∈ range K, 1) + ∑ i ∈ range K, if inside (U i) (U (K-1-i)) x then 1 else 0 by
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at this
    omega
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold mark inside
  split_ifs <;> first | decide | tauto

private theorem countTiles {S : Finset ℕ} (hs : S ⊆ fine N) (hn : ∀ x ∈ S, ¬x.Prime)
    (u v : ℝ) :
    (∑ x ∈ S, if inside u v x then 1 else 0) ≤ (tiles N u v).card := by
  rw [← card_filter]
  apply card_le_card_of_injOn (fun x => (x.minFac, x/x.minFac))
  · intro x hx
    obtain ⟨hx,ha,hb⟩ := mem_filter.mp hx
    have hf := hs hx
    obtain ⟨hp,hq,_,hm⟩ := factors hf (hn x hx)
    simp only [fine, mem_filter, mem_Icc] at hf
    obtain ⟨⟨⟨⟨hx0,hxN⟩,hl,_⟩,hr,_⟩,_⟩ := hf
    have h1 := Nat.le_of_dvd hx0 (Nat.minFac_dvd x)
    have h2 := Nat.div_le_self x x.minFac
    change (x.minFac, x / x.minFac) ∈ tiles N u v
    simp only [tiles, mem_filter, mem_product, mem_Icc, hm]
    exact ⟨⟨⟨hp.one_le,h1.trans hxN⟩,hq.one_le,h2.trans hxN⟩,hp,hq,hl,hr,ha,hb⟩
  · intro x _ y _ he
    simpa only [Nat.mul_div_cancel' (Nat.minFac_dvd _)] using
      congrArg (fun a : ℕ × ℕ => a.1*a.2) he

theorem threshold (g : Site K Z N D X V d δ) {t : ℕ} (ht : hit N K D t) (U : ℕ → ℝ)
    (hu : ∀ i ≤ K, 0 < U i ∧ U i ≤ D ∧ X ≤ U i * U (K-i)) :
    t ≤ (ends N D).card ∧ t ≤ ∑ i ∈ range K, (tiles N (U i) (U (K-1-i))).card := by
  obtain ⟨S,T,hs,ht,_,he,_,hps,hpt,hS,hT⟩ := ht
  let A := S.filter fun x => ¬x.Prime
  let B := T.filter fun x => ¬x.Prime
  have ca : A.card = K*t := by
    have hh := card_filter_add_card_filter_not (s := S) Nat.Prime
    rw [hps,hS,add_mul,one_mul] at hh
    unfold A
    omega
  have cb : B.card = (K+1)*t := by
    have hh := card_filter_add_card_filter_not (s := T) Nat.Prime
    rw [hpt,hT,hS] at hh
    unfold B
    omega
  have same (u : ℝ) (hl : u ≤ D) : ∑ x ∈ A, thresholdFee u x = ∑ x ∈ B, thresholdFee u x := by
    rw [totalFee g hs u hl, totalFee g ht u hl]
    exact sum_congr rfl fun p hp => he p (mem_filter.mp hp).1
  constructor
  · have hb : 2*B.card ≤ (∑ x ∈ B, thresholdFee D x) + 2*(ends N D).card := by
      have sub : (B.filter (fun x => D < x/x.minFac)) ⊆ ends N D := by
        intro x hx
        obtain ⟨hx,hq⟩ := mem_filter.mp hx
        obtain ⟨htx,hn⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨ht htx,hn,hq⟩
      refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (card_le_card sub)) _)
      conv => rhs; rw [card_filter, mul_sum, ← sum_add_distrib]
      conv => lhs; rw [mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro x hx
      obtain ⟨htx,hn⟩ := mem_filter.mp hx
      have hl := (factors (ht htx) hn).2.2.1
      unfold thresholdFee mark
      simp only [Nat.cast_le]
      split_ifs <;> omega
    have ha : (∑ x ∈ A, thresholdFee D x) ≤ 2*A.card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun x _ => by unfold thresholdFee mark; split_ifs <;> decide
    rw [← same D le_rfl, cb, add_mul, one_mul] at hb
    rw [ca] at ha
    omega
  · have lo : B.card*(K+1) ≤ ∑ i ∈ range (K+1), ∑ x ∈ B, thresholdFee (U i) x := by
      rw [sum_comm, ← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro x hx
      obtain ⟨htx,hn⟩ := mem_filter.mp hx
      exact lowerFee g U hu (ht htx) hn
    have eq : (∑ i ∈ range (K+1), ∑ x ∈ A, thresholdFee (U i) x) =
        ∑ i ∈ range (K+1), ∑ x ∈ B, thresholdFee (U i) x :=
      sum_congr rfl fun i hi => same _ (hu i (Nat.le_of_lt_succ (mem_range.mp hi))).2.1
    rw [← eq, sum_comm, cb] at lo
    have hi := lo.trans (sum_le_sum fun x _ => upperFee U x K)
    rw [sum_add_distrib, sum_const, smul_eq_mul, ca, sum_comm] at hi
    have htiles := sum_le_sum (s := range K) fun i _ =>
      countTiles (S := A) (fun _ hx => hs (mem_filter.mp hx).1)
        (fun _ hx => (mem_filter.mp hx).2) (U i) (U (K-1-i))
    rw [show (K+1)*t*(K+1) = K*t*(K+2)+t by ring] at hi
    exact (Nat.le_of_add_le_add_left hi).trans htiles

end Lanes
