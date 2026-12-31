import Mathlib
import Conjectures.TriangleLogSaving.Gf05

section
open scoped Classical
open Finset Filter
namespace ProofGK08

noncomputable def pool (n : ℕ) (D : Finset ℤ) : Finset ℤ :=
  (Finset.Icc 0 n).filter fun x : ℤ => ∀ d ∈ D,
    Real.sqrt (Real.log n) < Real.log (((x:ℤ)+d).natAbs.minFac)

/-- Three distinct translates already cost little on the scale n / log n. -/
lemma threeBound (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 1024 ≤ n → ∀ D : Finset ℤ, D.card = 3 →
    (∀ d ∈ D, |d| ≤ 2*(n:ℤ)) →
    ((pool n D).card:ℝ) * Real.log n ≤ (ε/2)*n := by
  obtain ⟨c,C,hc,_,N,hN⟩ := Conjectures.TriangleLogSaving.Gf05
  have grow : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have g : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp grow
  have a := (isLittleO_log_rpow_rpow_atTop (3:ℕ)
    (by norm_num : (0:ℝ) < 1/2)).const_mul_left (C^3)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N, grow.eventually_gt_atTop 0,
    g.eventually_ge_atTop (3/c),grow.eventually (a.def (half_pos he))] with n hn hl ht ha
  intro hn' D hd hs
  have hne := card_pos.mp (show 0 < D.card by omega)
  have hcard : (D.card:ℝ) ≤ c * Real.sqrt (Real.log n) := by
    rw [hd, mul_comm]
    exact_mod_cast (div_le_iff₀ hc).mp ht
  have hb : ((pool n D).card:ℝ) ≤ (n:ℝ) *
      (C * Real.log (Real.log n) / Real.sqrt (Real.log n))^D.card :=
    hN n hn hn' D hne hcard hs
  rw [hd] at hb
  rw [Real.norm_eq_abs,Real.norm_eq_abs, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at ha
  have ha' := (le_abs_self _).trans ha
  have hp := Real.sqrt_pos.mpr hl
  have hsmall : (C*Real.log (Real.log n) / Real.sqrt (Real.log n))^3 *
      Real.log n ≤ ε/2 := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_pow]
    calc
      _ ≤ (ε/2 * Real.sqrt (Real.log n)) * Real.log n := mul_le_mul_of_nonneg_right ha' hl.le
      _ = _ := by rw [pow_succ,Real.sq_sqrt hl.le]; ring
  refine (mul_le_mul_of_nonneg_right hb hl.le).trans ?_
  rw [mul_assoc, mul_comm (ε/2)]
  exact mul_le_mul_of_nonneg_left hsmall (by positivity)

end ProofGK08
end

section
open scoped Classical
open Finset
namespace ProofGK08

/-- Read the left end of any putative support witnessing a first defect.
The shift sets depend on the tables, never on the unknown weights. -/
lemma sparseReads {n : ℕ} {ε : ℝ} {E : Finset ℕ} {b δ : ℤ}
    (hl : 0 ≤ Real.log n) (hb : 0 ≤ b ∧ b ≤ n)
    (hd : 0 < δ ∧ δ < n)
    (hx : ∀ x ∈ E, x ≤ n ∧ Real.sqrt (Real.log n) < Real.log (n-x).minFac)
    (h : ∀ D : Finset ℤ, D.card = 3 → (∀ d ∈ D, |d| ≤ 2*(n:ℤ)) →
        ((pool n D).card:ℝ) * Real.log n ≤ (ε/2)*n) :
    ∃ G ⊆ E, (G.card:ℝ) * Real.log n ≤ ε*n ∧
      ∀ x ∈ E, ∀ y ∈ E, (x:ℤ) + y = b →
        (∃ t ∈ E, (t:ℤ) = x + δ ∨ (t:ℤ) = y - δ) → x ∈ G := by
  let D := fun i : ℤ => ({-(n:ℤ), (n:ℤ)-b, i} : Finset ℤ)
  let i := δ - n
  let j := (n:ℤ) - b + δ
  have bd (k : ℤ) (hk : k = i ∨ k = j) :
      ((pool n (D k)).card:ℝ) * Real.log n ≤ (ε/2)*n := by
    dsimp [i,j] at hk
    apply h
    · unfold D
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
    · intro d ha
      simp only [D,mem_insert,mem_singleton] at ha
      rw [abs_le]
      omega
  let R := pool n (D i) ∪ pool n (D j)
  let G := E.filter fun x : ℕ => (x:ℤ) ∈ R
  refine ⟨G,filter_subset _ _,?_,?_⟩
  · have hcard : G.card ≤ (pool n (D i)).card + (pool n (D j)).card := by
      have sub : G.image (fun t : ℕ => (t:ℤ)) ⊆ R := by
        intro z hz
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp ht).2
      have eq : (G.image fun t : ℕ => (t:ℤ)).card = G.card :=
        card_image_of_injective _ Nat.cast_injective
      rw [← eq]
      exact (card_le_card sub).trans (card_union_le _ _)
    have hc : (G.card:ℝ) ≤ ((pool n (D i)).card:ℝ) + (pool n (D j)).card := by
      exact_mod_cast hcard
    have hmul := mul_le_mul_of_nonneg_right hc hl
    rw [add_mul] at hmul
    linarith [bd i (Or.inl rfl),bd j (Or.inr rfl)]
  · intro x xx y yy he ht
    obtain ⟨t,tt,ht⟩ := ht
    have h₁ := (hx x xx).1
    have h₂ := (hx y yy).1
    have h₃ := (hx t tt).1
    have step (k : ℤ) (hk : ((x:ℤ)+k).natAbs = n-t) : (x:ℤ) ∈ pool n (D k) := by
      refine mem_filter.mpr ⟨?_,?_⟩
      · simp only [Finset.bind_def,Finset.pure_def,Finset.mem_sup,Finset.mem_singleton]
        exact ⟨x,mem_Icc.mpr ⟨Nat.zero_le _,h₁⟩,rfl⟩
      · intro d ha
        simp only [D,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl|rfl
        · rw [show ((x:ℤ) + -(n:ℤ)).natAbs = n-x by omega]
          exact (hx x xx).2
        · rw [show ((x:ℤ) + ((n:ℤ)-b)).natAbs = n-y by omega]
          exact (hx y yy).2
        · rw [hk]
          exact (hx t tt).2
    refine mem_filter.mpr ⟨xx,mem_union.mpr ?_⟩
    rcases ht with hxt|hyt
    · exact Or.inl (step i (by dsimp [i]; omega))
    · exact Or.inr (step j (by dsimp [j]; omega))

end ProofGK08
end

section
namespace ProofGK08
open Finset
open scoped Classical

/- The conversion of absolute distances to two directed sums is adapted
from Conjectures.TriangleLogSaving.Gq01 (GQ1.extWsum and sumAbs),
SHA256 4976D6A68544B43D88D2F0EF991D8770000B8B527ED8797DB877B44DB8697159.
Here the shifts can be negative and the equalities are modulo integers. -/
theorem balanced (n : ℕ) (P Q E : Finset ℕ) (s : ℤ) (hs : s ≠ 0)
    (hshift : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (hp : ∀ p ∈ P, p ≤ n) (hq : ∀ q ∈ Q, q ≤ n)
    (he : ∀ x ∈ E, x ≤ n ∧ x ∉ P ∧ x ∉ Q)
    (w : ℕ → ℝ)
    (hm : ∀ d ∈ Finset.Icc 1 n, ∃ a : ℤ,
      (∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
        ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x) = (a:ℝ)) :
    let W := fun x : ℤ => if 0 ≤ x ∧ x.toNat ∈ E then w x.toNat else (0:ℝ)
    ∀ d : ℤ, ∃ a : ℤ,
      (∑ p ∈ P, W ((p:ℤ)+d)) - (∑ p ∈ P, W ((p:ℤ)+s-d)) = (a:ℝ) := by
  intro W
  have splitW (z : ℤ) : W z = ∑ x ∈ E, if z = (x:ℤ) then w x else 0 := by
    unfold W
    split
    · next h =>
      rw [sum_eq_single_of_mem z.toNat h.2 (fun y _ hy =>
        ite_eq_right (by omega : z ≠ (y:ℤ)))]
      rw [ite_eq_left (by omega)]
    · next h =>
      exact (sum_eq_zero fun x hx => ite_eq_right (fun eq => h (by
        subst z
        simpa using hx))).symm
  let F := fun (T : Finset ℕ) (d : ℤ) => ∑ p ∈ T, W ((p:ℤ)+d)
  have absSum (T : Finset ℕ) {d : ℕ} (hd : 0 < d) :
      (∑ x ∈ E, ((T.filter fun p => Nat.dist p x = d).card:ℝ) * w x) =
      F T d + F T (-(d:ℤ)) := by
    simp only [F, splitW, ← sum_add_distrib]
    rw [sum_comm (s := T)]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_boole, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    unfold Nat.dist
    split_ifs <;> first | omega | simp
  have hset : P.image (fun p : ℕ => (p:ℤ)+s) = Q.image (fun q : ℕ => (q:ℤ)) := by
    ext z
    simpa only [mem_image, eq_comm] using hshift z
  have sh (d : ℤ) : F Q d = F P (s+d) := by
    have t := congrArg (fun A : Finset ℤ => ∑ x ∈ A, W (x+d)) hset
    rw [sum_image (show Set.InjOn (fun p : ℕ => (p:ℤ)+s) (P : Set ℕ) from
          fun p _ q _ e => by dsimp at e; omega),
        sum_image (show Set.InjOn (fun p : ℕ => (p:ℤ)) (Q : Set ℕ) from
          fun p _ q _ e => by dsimp at e; omega)] at t
    simpa only [F, add_assoc] using t.symm
  let G := fun d : ℤ => F P d - F Q (-d)
  have vanish (T : Finset ℕ) (ht : ∀ p ∈ T, p ≤ n) (d : ℤ)
      (hd : (n:ℤ) < d ∨ d < -(n:ℤ)) : F T d = 0 := by
    apply sum_eq_zero
    intro p hpt
    refine ite_eq_right fun h => ?_
    have h1 := (he _ h.2).1
    have h2 := ht _ hpt
    omega
  have outside (d : ℤ) (hd : (n:ℤ) < d ∨ d < -(n:ℤ)) : G d = 0 := by
    unfold G
    rw [vanish P hp d hd, vanish Q hq (-d) (by omega), sub_zero]
  have atZero : F P 0 = 0 ∧ F Q 0 = 0 := by
    constructor
    · apply sum_eq_zero
      intro p hp'
      have hx : p ∉ E := fun h => (he p h).2.1 hp'
      simp [W, hx]
    · apply sum_eq_zero
      intro q hq'
      have hx : q ∉ E := fun h => (he q h).2.2 hq'
      simp [W, hx]
  have diff (d : ℤ) : ∃ a : ℤ, G d - G (d+s) = (a:ℝ) := by
    have id : G d - G (d+s) = F P d + F P (-d) - (F Q d + F Q (-d)) := by
      unfold G
      rw [show F P (d+s) = F Q d by rw [add_comm d s, sh],
        show F Q (-(d+s)) = F P (-d) by rw [sh, show s + -(d+s) = -d by omega]]
      ring
    rw [id]
    by_cases hz : d = 0
    · exact ⟨0, by simp [hz, atZero.1, atZero.2]⟩
    by_cases hd : d.natAbs ≤ n
    · obtain ⟨a, ha⟩ := hm d.natAbs (mem_Icc.mpr ⟨by omega, hd⟩)
      have hpos : 0 < d.natAbs := by omega
      simp only [sub_mul, sum_sub_distrib] at ha
      rw [absSum P hpos, absSum Q hpos] at ha
      refine ⟨a, ?_⟩
      rcases (show (d.natAbs:ℤ) = d ∨ (d.natAbs:ℤ) = -d by omega) with e|e
      · rwa [e] at ha
      · rw [e, neg_neg] at ha
        linarith only [ha]
    · exact ⟨0, by rw [vanish P hp d (by omega), vanish P hp (-d) (by omega),
        vanish Q hq d (by omega), vanish Q hq (-d) (by omega)]; norm_num⟩
  let dir := fun d : ℤ => if 0 < s then d else -d
  have advance (d : ℤ) : dir d + 1 ≤ dir (d+s) := by
    unfold dir
    split <;> omega
  have tail (k : ℕ) (d : ℤ) (h : (n:ℤ) < dir d + k) : ∃ a : ℤ, G d = (a:ℝ) := by
    induction k generalizing d with
    | zero =>
      have hd : (n:ℤ) < d ∨ d < -(n:ℤ) := by
        unfold dir at h
        split at h <;> omega
      exact ⟨0, by rw [outside d hd, Int.cast_zero]⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := diff d
      obtain ⟨b, hb⟩ := ih (d+s) (by have := advance d; omega)
      exact ⟨a+b, by rw [Int.cast_add]; linarith only [ha,hb]⟩
  intro d
  obtain ⟨a, ha⟩ := tail (n + (dir d).natAbs + 1) d (by omega)
  unfold G at ha
  rw [sh] at ha
  refine ⟨a, ?_⟩
  simpa only [F, sub_eq_add_neg, add_assoc] using ha

end ProofGK08
end

section
open Finset

namespace ProofGK08

private lemma mirrorCounts {P Q : Finset ℕ} {c : ℤ}
    (hc : ∀ z : ℤ, (∃ p ∈ P, z = c-(p:ℤ)) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (x y : ℕ) (hxy : (x:ℤ)+y=c) (d : ℕ) :
    (P.filter fun p => Nat.dist p x = d).card =
      (Q.filter fun q => Nat.dist q y = d).card := by
  have hdist (p q : ℕ) (h : (q:ℤ) = c-p) : Nat.dist p x = Nat.dist q y := by
    unfold Nat.dist
    omega
  refine card_bij (fun p _ => (c-p).toNat) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨q,hq,h⟩ := (hc (c-p)).mp ⟨p,hp,rfl⟩
    rw [h, Int.toNat_natCast]
    exact mem_filter.mpr ⟨hq,(hdist p q h.symm).symm.trans hd⟩
  · intro p hp q hq heq
    obtain ⟨i,_,hi⟩ := (hc (c-p)).mp ⟨p,(mem_filter.mp hp).1,rfl⟩
    obtain ⟨j,_,hj⟩ := (hc (c-q)).mp ⟨q,(mem_filter.mp hq).1,rfl⟩
    omega
  · intro q hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    obtain ⟨p,hp,h⟩ := (hc q).mpr ⟨q,hq,rfl⟩
    exact ⟨p,mem_filter.mpr ⟨hp,(hdist p q h).trans hd⟩,by omega⟩

/-- A reflected pair gives a nonnegative null vector, even when the two
    points coincide. A determining set must meet its support. -/
theorem symHits (n : ℕ) (P Q E F : Finset ℕ) (c : ℤ)
    (hc : ∀ z : ℤ, (∃ p ∈ P, z = c-(p:ℤ)) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (hr : ∀ w : ℕ → ℝ, (∀ x ∈ F, w x = 0) →
      (∀ d ∈ Finset.Icc 1 n, ∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
        ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x = 0) →
      ∀ x ∈ E, w x = 0)
    (x y : ℕ) (hx : x ∈ E) (hy : y ∈ E) (hxy : (x:ℤ)+y=c) :
    x ∈ F ∨ y ∈ F := by
  by_contra! h
  let w := fun t : ℕ => (if t = x then (1:ℝ) else 0) + (if t = y then (1:ℝ) else 0)
  have hon : ∀ t ∈ F, w t = 0 := by
    intro t ht
    have htx : t ≠ x := by rintro rfl; exact h.1 ht
    have hty : t ≠ y := by rintro rfl; exact h.2 ht
    simp [w,htx,hty]
  have hw : w x = 0 := by
    refine hr w hon ?_ x hx
    intro d _
    simp only [w, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib,
      sum_ite_eq', ite_eq_left hx, ite_eq_left hy]
    rw [mirrorCounts hc x y hxy d, mirrorCounts hc y x (by omega) d]
    ring
  by_cases h' : x = y <;> simp [w,h'] at hw

end ProofGK08
end

section
open Finset

namespace ProofGK08

private noncomputable def fracMap :=
  QuotientAddGroup.mk' (Int.castRingHom ℝ).range.toAddSubgroup

private lemma fracMap_zero (r : ℝ) : fracMap r = 0 ↔ ∃ a : ℤ, r = (a : ℝ) := by
  rw [fracMap, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

private lemma fracBalance {P : Finset ℕ} {s : ℤ} {W : ℤ → ℝ}
    (hB : ∀ d : ℤ, ∃ a : ℤ, (∑ p ∈ P, W ((p : ℤ)+d)) -
      (∑ p ∈ P, W ((p : ℤ)+s-d)) = (a : ℝ)) (d : ℤ) :
    (∑ p ∈ P, fracMap (W ((p : ℤ)+d))) = ∑ p ∈ P, fracMap (W ((p : ℤ)+s-d)) := by
  rw [← map_sum, ← map_sum, ← sub_eq_zero, ← map_sub, fracMap_zero]
  exact hB d

-- The first occupied coefficient on each side determines the same centre.
lemma edgeCenter
    {P : Finset ℕ} {u v : ℕ} (hu : u ∈ P) (hv : v ∈ P)
    (hb : ∀ p ∈ P, u ≤ p ∧ p ≤ v)
    {s x y : ℤ} {W : ℤ → ℝ}
    (hB : ∀ d : ℤ, ∃ a : ℤ, (∑ p ∈ P, W ((p : ℤ)+d)) -
      (∑ p ∈ P, W ((p : ℤ)+s-d)) = (a : ℝ))
    (hx : ¬ ∃ a : ℤ, W x = (a : ℝ)) (hy : ¬ ∃ a : ℤ, W y = (a : ℝ))
    (hsup : ∀ z : ℤ, (¬ ∃ a : ℤ, W z = (a : ℝ)) → x ≤ z ∧ z ≤ y) :
    x+y = (u : ℤ)+v+s := by
  have outside (z : ℤ) (hz : z < x ∨ y < z) : fracMap (W z) = 0 := by
    rw [fracMap_zero]
    by_contra h
    obtain ⟨_, _⟩ := hsup z h
    omega
  rcases lt_trichotomy (x+y) ((u : ℤ)+v+s) with h | h | h
  · have eq := fracBalance hB (x-v)
    rw [sum_eq_single_of_mem v hv (fun p hp hn => outside _ (.inl (by
      have := (hb p hp).2
      omega))), sum_eq_zero (fun p hp => outside _ (.inr (by
      have := (hb p hp).1
      omega))), show (v : ℤ)+(x-v) = x by omega] at eq
    exact (hx ((fracMap_zero _).mp eq)).elim
  · exact h
  · have eq := fracBalance hB (u+s-y)
    rw [sum_eq_zero (fun p hp => outside _ (.inl (by
      have := (hb p hp).2
      omega))), sum_eq_single_of_mem u hu (fun p hp hn => outside _ (.inr (by
      have := (hb p hp).1
      omega))), show (u : ℤ)+s-(u+s-y) = y by omega] at eq
    exact (hy ((fracMap_zero _).mp eq.symm)).elim

private lemma mismatch {G : Type} [AddCommGroup G]
    {A H : Finset ℤ} {δ : ℤ} (hA : 0 ∈ A) (hH : 0 ∈ H)
    (hn : ∀ r ∈ A ∪ H, 0 ≤ r)
    (hsame : ∀ r < δ, r ∈ A ↔ r ∈ H)
    (hdiff : (δ ∈ A ∧ δ ∉ H) ∨ (δ ∈ H ∧ δ ∉ A))
    (F R : ℤ → G)
    (hF : F 0 ≠ 0) (hR : R 0 ≠ 0)
    (hz : ∀ i < 0, F i = 0 ∧ R i = 0)
    (heq : ∀ i : ℤ, (∑ r ∈ A, F (i-r)) = ∑ r ∈ H, R (i-r)) :
    F δ ≠ 0 ∨ R δ ≠ 0 := by
  let D := A ∪ H
  let diff (i r : ℤ) :=
    (if r ∈ A then F (i-r) else 0) - (if r ∈ H then R (i-r) else 0)
  have htotal (i : ℤ) : (∑ r ∈ D, diff i r) = 0 := by
    have left : D.filter (fun r => r ∈ A) = A := by ext; simp [D]
    have right : D.filter (fun r => r ∈ H) = H := by ext; simp [D]
    unfold diff
    rw [sum_sub_distrib, ← sum_filter, ← sum_filter, left, right, heq, sub_self]
  have vanish (i r : ℤ) (hr : i < r) : diff i r = 0 := by
    obtain ⟨h₁, h₂⟩ := hz (i-r) (by omega)
    simp [diff, h₁, h₂]
  have cancel (i r : ℤ) (hr : r < δ) (he : F (i-r) = R (i-r)) : diff i r = 0 := by
    simp [diff, he, hsame r hr]
  have agree (i : ℤ) (hi : i < δ) : F i = R i := by
    suffices ∀ n : ℕ, ∀ j : ℤ, j < n → j < δ → F j = R j by
      exact this (i.toNat+1) i (by omega) hi
    intro n
    induction n with
    | zero =>
      intro j hj _
      obtain ⟨hf, hr⟩ := hz j (by omega)
      exact hf.trans hr.symm
    | succ n ih =>
      intro j hj hj'
      have h := htotal j
      rw [sum_eq_single_of_mem 0 (mem_union_left H hA)] at h
      · simpa [diff, hA, hH, sub_eq_zero] using h
      · intro r hr hr0
        have := hn r hr
        by_cases hru : j < r
        · exact vanish j r hru
        · exact cancel j r (by omega) (ih (j-r) (by omega) (by omega))
  by_contra! h
  have hmem : δ ∈ D := mem_union.mpr (hdiff.imp And.left And.left)
  have total := htotal δ
  rw [sum_eq_single_of_mem δ hmem] at total
  · rcases hdiff with ⟨ha, hh⟩ | ⟨hh, ha⟩
    · exact hF (by simpa [diff, ha, hh] using total)
    · exact hR (by simpa [diff, ha, hh] using total)
  · intro r hr hne
    have := hn r hr
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply cancel δ r hlt
      by_cases hr0 : r = 0
      · simp [hr0, h.1, h.2]
      exact agree (δ-r) (by omega)
    exact vanish δ r hgt

-- Select the first unequal offset once, independently of the weight vector.
lemma firstDefect
    {P : Finset ℕ} {u v : ℕ} (hu : u ∈ P) (hv : v ∈ P)
    (hb : ∀ p ∈ P, u ≤ p ∧ p ≤ v)
    (hasym : ¬ (∀ p ∈ P, ∃ q ∈ P, p+q = u+v)) :
    ∃ δ : ℤ, 0 < δ ∧ δ ≤ (v : ℤ)-u ∧
    ∀ {s x y : ℤ} {W : ℤ → ℝ},
      (∀ d : ℤ, ∃ a : ℤ, (∑ p ∈ P, W ((p : ℤ)+d)) -
        (∑ p ∈ P, W ((p : ℤ)+s-d)) = (a : ℝ)) →
      (¬ ∃ a : ℤ, W x = (a : ℝ)) → (¬ ∃ a : ℤ, W y = (a : ℝ)) →
      (∀ z : ℤ, (¬ ∃ a : ℤ, W z = (a : ℝ)) → x ≤ z ∧ z ≤ y) →
      (¬ ∃ a : ℤ, W (x+δ) = (a : ℝ)) ∨ (¬ ∃ a : ℤ, W (y-δ) = (a : ℝ)) := by
  let A := P.image fun p : ℕ => (v : ℤ)-p
  let H := P.image fun p : ℕ => (p : ℤ)-u
  have hA : 0 ∈ A := mem_image.mpr ⟨v, hv, sub_self _⟩
  have hH : 0 ∈ H := mem_image.mpr ⟨u, hu, sub_self _⟩
  have hbound : ∀ r ∈ A ∪ H, 0 ≤ r ∧ r ≤ (v : ℤ)-u := by
    intro r hr
    rcases mem_union.mp hr with ha | hh
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      obtain ⟨_, _⟩ := hb p hp
      omega
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hh
      obtain ⟨_, _⟩ := hb p hp
      omega
  let D := (A \ H) ∪ (H \ A)
  have hne : D.Nonempty := by
    by_contra hn
    apply hasym
    intro p hp
    have hpA : (v : ℤ)-p ∈ A := mem_image.mpr ⟨p, hp, rfl⟩
    have hpH : (v : ℤ)-p ∈ H := by
      by_contra h
      exact hn ⟨_, mem_union_left _ (mem_sdiff.mpr ⟨hpA, h⟩)⟩
    obtain ⟨q, hq, e⟩ := mem_image.mp hpH
    exact ⟨q, hq, by omega⟩
  let δ := D.min' hne
  have hd : (δ ∈ A ∧ δ ∉ H) ∨ (δ ∈ H ∧ δ ∉ A) := by
    simpa only [D, mem_union, mem_sdiff] using (show δ ∈ D from D.min'_mem hne)
  obtain ⟨hn, hup⟩ := hbound δ (mem_union.mpr (hd.imp And.left And.left))
  have hd0 : δ ≠ 0 := by
    intro h
    simp [h, hA, hH] at hd
  have same (r : ℤ) (hr : r < δ) : r ∈ A ↔ r ∈ H := by
    have hnD : r ∉ D := fun h => hr.not_ge (min'_le D _ h)
    simp only [D, mem_union, mem_sdiff] at hnD
    tauto
  refine ⟨δ, by omega, hup, ?_⟩
  intro s x y W hB hx hy hs
  have hc := edgeCenter hu hv hb hB hx hy hs
  let F := fun i : ℤ => fracMap (W (x+i))
  let R := fun i : ℤ => fracMap (W (y-i))
  have hF : F 0 ≠ 0 := by simpa [F, fracMap_zero] using hx
  have hR : R 0 ≠ 0 := by simpa [R, fracMap_zero] using hy
  have hz (i : ℤ) (hi : i < 0) : F i = 0 ∧ R i = 0 := by
    constructor
    · apply (fracMap_zero _).mpr
      by_contra h
      have := (hs _ h).1
      omega
    · apply (fracMap_zero _).mpr
      by_contra h
      have := (hs _ h).2
      omega
  have heq (i : ℤ) : (∑ r ∈ A, F (i-r)) = ∑ r ∈ H, R (i-r) := by
    unfold A H
    rw [sum_image (fun _ _ _ _ e => by omega), sum_image (fun _ _ _ _ e => by omega)]
    calc
      _ = ∑ p ∈ P, fracMap (W ((p : ℤ)+(x-v+i))) := by
        refine sum_congr rfl fun p _ => ?_
        exact congrArg (fun z => fracMap (W z)) (by omega : x+(i-((v : ℤ)-p)) = p+(x-v+i))
      _ = _ := (fracBalance hB (x-v+i)).trans (sum_congr rfl fun p _ =>
        congrArg (fun z => fracMap (W z)) (by omega :
          (p : ℤ)+s-(x-v+i) = y-(i-((p : ℤ)-u))))
  have hn' := mismatch hA hH (fun r hr => (hbound r hr).1) same hd F R hF hR hz heq
  simpa only [F, R, ne_eq, fracMap_zero] using hn'

end ProofGK08
end

section
open Finset
namespace ProofGK08

/-- Choose the extra reads before the weights. For a symmetric table the
real recovery hypothesis already rules out all reflected pairs. -/
lemma chooseReads {n : ℕ} {ε : ℝ} {P Q E F : Finset ℕ} {u v : ℕ} {s : ℤ}
    (hl : 0 ≤ Real.log n) (he : 0 < ε)
    (hu : u ∈ P) (hv : v ∈ P) (hb : ∀ p ∈ P, u ≤ p ∧ p ≤ v)
    (hshift : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (hpq : ∀ p ∈ P ∪ Q, 2*p < n)
    (hx : ∀ x ∈ E, x ≤ n ∧ Real.sqrt (Real.log n) < Real.log (n-x).minFac)
    (h : ∀ D : Finset ℤ, D.card = 3 → (∀ d ∈ D, |d| ≤ 2*(n:ℤ)) →
        ((pool n D).card:ℝ) * Real.log n ≤ (ε/2)*n)
    (hF : F ⊆ E)
    (hr : ∀ w : ℕ → ℝ, (∀ x ∈ F, w x = 0) →
      (∀ d ∈ Finset.Icc 1 n, ∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
        ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x = 0) → ∀ x ∈ E, w x = 0) :
    ∃ G ⊆ E, ((G.card:ℝ) - F.card) * Real.log n ≤ ε*n ∧
      ∀ (W : ℤ → ℝ) (x y : ℕ), x ∈ E → y ∈ E →
      (∀ d : ℤ, ∃ a : ℤ, (∑ p ∈ P, W ((p:ℤ)+d)) - (∑ p ∈ P, W ((p:ℤ)+s-d)) = (a:ℝ)) →
      (¬ ∃ a : ℤ, W x = (a:ℝ)) → (¬ ∃ a : ℤ, W y = (a:ℝ)) →
      (∀ z : ℤ, (¬ ∃ a : ℤ, W z = (a:ℝ)) →
        ((x:ℤ) ≤ z ∧ z ≤ y) ∧ ∃ t ∈ E, (t:ℤ) = z) → x ∈ G ∨ y ∈ G := by
  let b := (u:ℤ) + v + s
  by_cases hs : ∀ p ∈ P, ∃ q ∈ P, p+q = u+v
  · have hc : ∀ z : ℤ, (∃ p ∈ P, z = b-(p:ℤ)) ↔ ∃ q ∈ Q, z = (q:ℤ) := by
      intro z
      rw [← hshift]
      constructor
      · rintro ⟨p,hp,hh⟩
        obtain ⟨q,hq,hq'⟩ := hs p hp
        exact ⟨q,hq,by dsimp [b] at hh; omega⟩
      · rintro ⟨p,hp,hh⟩
        obtain ⟨q,hq,hq'⟩ := hs p hp
        exact ⟨q,hq,by dsimp [b]; omega⟩
    refine ⟨F,hF,by rw [sub_self,zero_mul]; positivity,?_⟩
    intro W x y xx yy hB wx wy hw
    exact symHits n P Q E F b hc hr x y xx yy
      (edgeCenter hu hv hb hB wx wy fun z hz => (hw z hz).1)
  · obtain ⟨δ,hd,hdu,hdef⟩ := firstDefect hu hv hb hs
    have h1 := hpq u (mem_union_left _ hu)
    have h2 := hpq v (mem_union_left _ hv)
    obtain ⟨q,hq,hqs⟩ := (hshift ((v:ℤ)+s)).mp ⟨v,hv,rfl⟩
    have h3 := hpq q (mem_union_right _ hq)
    have hb' : 0 ≤ b ∧ b ≤ n := by dsimp [b]; omega
    obtain ⟨G,hG,hcnt,hh⟩ := sparseReads hl hb' ⟨hd,by omega⟩ hx h
    refine ⟨G,hG,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hl).trans hcnt
    intro W x y xx yy hB wx wy hw
    have sup := fun z hz => (hw z hz).1
    refine Or.inl (hh x xx y yy (edgeCenter hu hv hb hB wx wy sup) ?_)
    rcases hdef hB wx wy sup with ha|ha
    · obtain ⟨t,ht,ht'⟩ := (hw _ ha).2
      exact ⟨t,ht,Or.inl ht'⟩
    · obtain ⟨t,ht,ht'⟩ := (hw _ ha).2
      exact ⟨t,ht,Or.inr ht'⟩

end ProofGK08
end

open ProofGK08 Finset

set_option maxHeartbeats 900000 in
theorem Conjectures.TriangleLogSaving.Gk08 : (open scoped Classical in
∀ c ε : ℝ, 0 < c → 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Y := (n:ℝ)^2 / (L^2 * (Nat.totient n : ℝ))
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P ∪ Q ⊆ U → Disjoint P Q → Disjoint Q A →
 (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
 c*Y ≤ ((P ∩ A).card:ℝ) →
let E := U \ (A ∪ P ∪ Q)
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let Z := fun t : ℝ => ∃ a : ℤ, t = (a:ℝ)
let recover := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
  (∀ x ∈ F, w x = 0) → (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
  ∀ x ∈ E, w x = 0
let saturate := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
  (∀ x ∈ F, Z (w x)) → (∀ d ∈ J, Z (∑ x ∈ E, M d x * w x)) →
  ∀ x ∈ E, Z (w x)
∀ F ⊆ E, recover F →
 ∃ G ⊆ E, saturate G ∧ ((G.card:ℝ) - F.card) * L ≤ ε*n) := by
  classical
  intro c ε hc he
  obtain ⟨N,hN⟩ := threeBound ε he
  refine ⟨N,?_⟩
  intro n hn hn' _ L Y I A U P Q hsub _ _ hs hmany E M J Z recover saturate F hF hr
  obtain ⟨s,hs,hshift⟩ := hs
  have hl : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hn0 : 0 < n := by omega
  have ht : 0 < n.totient := Nat.totient_pos.mpr hn0
  have hy : 0 < Y := by unfold Y; positivity
  have hne : P.Nonempty := by
    have hpc : 0 < ((P ∩ A).card:ℝ) := (mul_pos hc hy).trans_le hmany
    have hi := card_pos.mp (Nat.cast_pos.mp hpc)
    exact hi.mono inter_subset_left
  let u := P.min' hne
  let v := P.max' hne
  have hb : ∀ p ∈ P, u ≤ p ∧ p ≤ v :=
    fun p hp => ⟨min'_le _ p hp,le_max' _ _ hp⟩
  have hpq : ∀ p ∈ P ∪ Q, 2*p < n := fun p hp =>
    (mem_filter.mp (mem_filter.mp (hsub hp)).1).2.2
  have hx : ∀ x ∈ E, x ≤ n ∧ Real.sqrt (Real.log n) < Real.log (n-x).minFac := by
    intro x ht
    obtain ⟨hi,hh⟩ := mem_filter.mp (mem_sdiff.mp ht).1
    exact ⟨(mem_Icc.mp (mem_filter.mp hi).1).2,hh⟩
  obtain ⟨G,hG,hcard,hread⟩ := chooseReads hl.le he (min'_mem P hne)
    (max'_mem P hne) hb hshift hpq hx (hN n hn hn') hF hr
  refine ⟨G,hG,?_,hcard⟩
  intro w hw hm t ht
  by_contra hnz
  have ev (j : ℕ) (hj : j ∈ E) : j ≤ n ∧ j ∉ P ∧ j ∉ Q := by
    have hh := (mem_sdiff.mp hj).2
    simp only [mem_union,not_or] at hh
    exact ⟨(hx j hj).1,hh.1.2,hh.2⟩
  let W := fun x : ℤ => if 0 ≤ x ∧ x.toNat ∈ E then w x.toNat else (0:ℝ)
  have hB : ∀ d : ℤ, ∃ a : ℤ, (∑ p ∈ P, W ((p:ℤ)+d)) -
      (∑ p ∈ P, W ((p:ℤ)+s-d)) = (a:ℝ) :=
    balanced n P Q E s hs hshift
      (fun p hp => by have := hpq p (mem_union_left _ hp); omega)
      (fun q hq => by have := hpq q (mem_union_right _ hq); omega) ev w hm
  let T := E.filter fun j => ¬ Z (w j)
  have hT : T.Nonempty := ⟨t,mem_filter.mpr ⟨ht,hnz⟩⟩
  let x := T.min' hT
  let y := T.max' hT
  have xx : x ∈ E ∧ ¬ Z (w x) := mem_filter.mp (min'_mem T hT)
  have yy : y ∈ E ∧ ¬ Z (w y) := mem_filter.mp (max'_mem T hT)
  have wx : ¬ Z (W x) := by simpa [W,xx.1] using xx.2
  have wy : ¬ Z (W y) := by simpa [W,yy.1] using yy.2
  have hloc (z : ℤ) (hz : ¬ Z (W z)) :
      ((x:ℤ) ≤ z ∧ z ≤ y) ∧ ∃ j ∈ E, (j:ℤ) = z := by
    have hv : 0 ≤ z ∧ z.toNat ∈ E := by
      by_contra ha
      exact hz ⟨0,by simp [W,ha]⟩
    have hzt : z.toNat ∈ T :=
      mem_filter.mpr ⟨hv.2,by simpa [W,hv] using hz⟩
    have h₀ : x ≤ z.toNat := min'_le _ _ hzt
    have h₁ : z.toNat ≤ y := le_max' _ _ hzt
    exact ⟨by omega,z.toNat,hv.2,by omega⟩
  rcases hread W x y xx.1 yy.1 hB wx wy hloc with h|h
  · exact xx.2 (hw _ h)
  · exact yy.2 (hw _ h)
