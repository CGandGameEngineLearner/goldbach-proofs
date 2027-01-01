import Mathlib
import Conjectures.TriangleLogSaving.Mv08.Arithmetic
import Conjectures.TriangleLogSaving.Mv08.Middle
import Conjectures.TriangleLogSaving.Mv08.Moments

/- SPDX-License-Identifier: Apache-2.0
   Moving Vaughan cutoffs in the three prime bands. Joint proof of MV08 and MV09.
   The two versions use disjoint namespaces for independent reuse.
-/

/-! ## routeB.Energy -/
section
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate
namespace MvPairEight.RouteB

variable {ι : Type*}

/-- The fourth power version of the finite Cauchy inequality. -/
theorem sum_four (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 4 ≤ (s.card : ℝ)^3 * ∑ i ∈ s, (f i)^4 := by
  have h : (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 :=
    sq_sum_le_card_mul_sum_sq
  have g : (∑ i ∈ s, (f i)^2)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ((f i)^2)^2 :=
    sq_sum_le_card_mul_sum_sq
  calc
    _ = ((∑ i ∈ s, f i)^2)^2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, (f i)^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = (s.card : ℝ)^2 * (∑ i ∈ s, (f i)^2)^2 := mul_pow _ _ _
    _ ≤ (s.card : ℝ)^2 * ((s.card : ℝ) * ∑ i ∈ s, ((f i)^2)^2) := by gcongr
    _ = _ := by simp_rw [← pow_mul] ; norm_num ; ring

abbrev Quad (ι : Type*) := (ι × ι) × (ι × ι)

def quads (s : Finset ι) : Finset (Quad ι) := (s ×ˢ s) ×ˢ (s ×ˢ s)

@[simp] theorem card_quads (s : Finset ι) : (quads s).card = s.card^4 := by
  simp only [quads, card_product]
  ring

section Fourier
variable {m : ℕ} [NeZero m]

def row (s : Finset ι) (v : ι → ZMod m) (w : ι → ℂ) (n : ZMod m) : ℂ :=
  ∑ i ∈ s, w i * ZMod.stdAddChar (n * v i)

def pairs (v : ι → ZMod m) (u : ι × ι) : ZMod m := v u.1 + v u.2

def coll (v : ι → ZMod m) (x : Quad ι) : Prop := pairs v x.1 = pairs v x.2

def coef (w : ι → ℂ) (x : Quad ι) : ℂ := (w x.1.1 * w x.1.2) * conj (w x.2.1 * w x.2.2)

lemma row_sq (s : Finset ι) (v : ι → ZMod m) (w : ι → ℂ) (n : ZMod m) :
    (row s v w n)^2 = row (s ×ˢ s) (pairs v) (fun x => w x.1 * w x.2) n := by
  unfold row
  rw [sq, sum_mul_sum, sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [pairs, mul_add, AddChar.map_add_eq_mul]
  ring

lemma fourth_expand (s : Finset ι) (v : ι → ZMod m) (w : ι → ℂ) (n : ZMod m) :
    ((‖row s v w n‖ ^ 4 : ℝ) : ℂ) = ∑ x ∈ quads s,
      coef w x * ZMod.stdAddChar (n * (pairs v x.1 - pairs v x.2)) := by
  have e : ‖row s v w n‖ ^ 4 = Complex.normSq ((row s v w n)^2) := by
    rw [Complex.normSq_eq_norm_sq, norm_pow]
    ring
  rw [e, ← Complex.mul_conj, row_sq]
  unfold row quads
  rw [map_sum, sum_mul_sum, sum_product (s ×ˢ s) (s ×ˢ s)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [coef, sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj, map_mul]
  ring

lemma fourth_eval (s : Finset ι) (v : ι → ZMod m) (w : ι → ℂ) :
    ((∑ n : ZMod m, ‖row s v w n‖ ^ 4 : ℝ) : ℂ) =
      ∑ x ∈ (quads s).filter (coll v), coef w x * (m : ℂ) := by
  rw [Complex.ofReal_sum]
  simp_rw [fourth_expand]
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), ZMod.card]
  by_cases h : coll v x
  · rw [ite_eq_left h, ite_eq_left (sub_eq_zero.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (sub_eq_zero.mp e))]
    simp

lemma fourth_complete (s : Finset ι) (v : ι → ZMod m) (w : ι → ℂ)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    (∑ n : ZMod m, ‖row s v w n‖ ^ 4) ≤
      (m : ℝ) * ((quads s).filter (coll v)).card := by
  calc
    _ = ‖((∑ n : ZMod m, ‖row s v w n‖ ^ 4 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ = ‖∑ x ∈ (quads s).filter (coll v), coef w x * (m : ℂ)‖ := by rw [fourth_eval]
    _ ≤ ∑ x ∈ (quads s).filter (coll v), ‖coef w x * (m : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _x ∈ (quads s).filter (coll v), (m : ℝ) := by
      apply sum_le_sum
      intro x hx
      have hx' := (mem_filter.mp hx).1
      simp only [quads, mem_product] at hx'
      have h : ‖coef w x‖ ≤ 1 := by
        rw [coef, norm_mul, RCLike.norm_conj, norm_mul, norm_mul]
        have h₁ := hw _ hx'.1.1
        have h₂ := hw _ hx'.1.2
        have h₃ := hw _ hx'.2.1
        have h₄ := hw _ hx'.2.2
        convert mul_le_mul (mul_le_mul h₁ h₂ (by positivity) zero_le_one)
          (mul_le_mul h₃ h₄ (by positivity) zero_le_one) (by positivity)
          (by positivity) using 1
        norm_num
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_of_le_one_left (by positivity) h
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

lemma fourth_subset (s : Finset ι) (v : ι → ZMod m) (w : ι → ℂ)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) (t : Finset (ZMod m)) :
    (∑ n ∈ t, ‖row s v w n‖) ^ 4 ≤
      (t.card : ℝ)^3 * ((m : ℝ) * ((quads s).filter (coll v)).card) := by
  refine (sum_four _ _).trans ?_
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => by positivity)).trans (fourth_complete s v w hw)) (by positivity)

end Fourier
end MvPairEight.RouteB
end
end

/-! ## routeB.Diagonal -/
section
noncomputable section
open Finset
open scoped Classical
namespace MvPairEight.RouteB

/-- A prime denominator and a positive numerator. -/
abbrev HP := ℕ × ℕ
def num (x : HP × HP) : ℕ := x.1.2 * x.2.1 + x.2.2 * x.1.1
def den (x : HP × HP) : ℕ := x.1.1 * x.2.1
def diff (x : Quad HP) : ℤ :=
  (num x.1 * den x.2 : ℕ) - (num x.2 * den x.1 : ℕ)

structure Short (a : HP) : Prop where
  prime : a.1.Prime
  pos : 0 < a.2
  small : 2 * a.2 < a.1

variable {a b c d : HP}

lemma den_unique (ha : Short a) (hb : Short b) (hc : Short c) (hd : Short d)
    (hne : a.1 ≠ b.1) (h : num (a,b) * den (c,d) = num (c,d) * den (a,b)) :
    a.1 = c.1 ∨ a.1 = d.1 := by
  have hnd : ¬a.1 ∣ b.1 := fun z => hne ((Nat.prime_dvd_prime_iff_eq ha.prime hb.prime).mp z)
  have hna : ¬a.1 ∣ a.2 := Nat.not_dvd_of_pos_of_lt ha.pos (by have := ha.small; omega)
  have hnn : ¬a.1 ∣ num (a,b) := by
    change ¬a.1 ∣ a.2 * b.1 + b.2 * a.1
    rw [Nat.dvd_add_left (Nat.dvd_mul_left _ _), ha.prime.dvd_mul]
    exact not_or.mpr ⟨hna,hnd⟩
  have hv : a.1 ∣ num (a,b) * den (c,d) := by
    rw [h]
    exact (Nat.dvd_mul_right a.1 b.1).trans (Nat.dvd_mul_left _ _)
  have hr : a.1 ∣ c.1 * d.1 := (ha.prime.dvd_mul.mp hv).resolve_left hnn
  rwa [ha.prime.dvd_mul, Nat.prime_dvd_prime_iff_eq ha.prime hc.prime,
    Nat.prime_dvd_prime_iff_eq ha.prime hd.prime] at hr

lemma den_unique_pair (ha : Short a) (hb : Short b) (hc : Short c) (hd : Short d)
    (hne : a.1 ≠ b.1) (h : num (a,b) * den (c,d) = num (c,d) * den (a,b)) :
    (a.1 = c.1 ∧ b.1 = d.1) ∨ (a.1 = d.1 ∧ b.1 = c.1) := by
  have hu := den_unique ha hb hc hd hne h
  have hv := den_unique hb ha hc hd (Ne.symm hne) (by
    simpa only [num, den, add_comm, mul_comm b.1 a.1] using h)
  grind

lemma match_num (ha : Short a) (hb : Short b) (hc : Short c)
    (hne : a.1 ≠ b.1) (hac : a.1 = c.1) (hbd : b.1 = d.1)
    (h : num (a,b) * den (c,d) = num (c,d) * den (a,b)) : a = c ∧ b = d := by
  simp only [num, den, ← hac, ← hbd] at h
  have he := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha.prime.pos hb.prime.pos) h
  have ha0 := ha.small
  have hc0 := hc.small
  have hn : a.1.Coprime b.1 := ha.prime.coprime_iff_not_dvd.mpr
    (fun z => hne ((Nat.prime_dvd_prime_iff_eq ha.prime hb.prime).mp z))
  have hm : a.2 * b.1 ≡ c.2 * b.1 [MOD a.1] := by
    have hm1 : a.2 * b.1 + b.2 * a.1 ≡ c.2 * b.1 + d.2 * a.1 [MOD a.1] := he ▸ .refl _
    have hm2 : b.2 * a.1 ≡ 0 [MOD a.1] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left _ _)
    have hm3 : d.2 * a.1 ≡ 0 [MOD a.1] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left _ _)
    simpa using (((Nat.ModEq.refl _).add hm2).symm.trans hm1).trans ((Nat.ModEq.refl _).add hm3)
  have h₂ := (Nat.ModEq.cancel_right_of_coprime hn hm).eq_of_lt_of_lt
    (by omega) (by omega)
  rw [h₂] at he
  exact ⟨Prod.ext hac h₂, Prod.ext hbd (Nat.eq_of_mul_eq_mul_right ha.prime.pos
    (Nat.add_left_cancel he))⟩

lemma rational_cases (ha : Short a) (hb : Short b) (hc : Short c) (hd : Short d)
    (h : num (a,b) * den (c,d) = num (c,d) * den (a,b)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨
    (a.1 = b.1 ∧ a.1 = c.1 ∧ a.1 = d.1 ∧ a.2 + b.2 = c.2 + d.2) := by
  by_cases hne : a.1 ≠ b.1
  · rcases den_unique_pair ha hb hc hd hne h with ⟨hac,hbd⟩ | ⟨had,hbc⟩
    · exact .inl (match_num ha hb hc hne hac hbd h)
    · exact .inr (.inl (match_num ha hb hd hne had hbc (by
        simpa only [num, den, add_comm, mul_comm d.1 c.1] using h)))
  have hab := not_not.mp hne
  have hcd : c.1 = d.1 := by
    by_contra hne'
    have := den_unique_pair hc hd ha hb hne' h.symm
    grind
  simp only [num, den, ← hab, ← hcd] at h
  have hs : (a.2 + b.2) * c.1 = (c.2 + d.2) * a.1 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha.prime.pos hc.prime.pos)
    convert h using 1 <;> ring
  have hdiv : a.1 ∣ (a.2 + b.2) * c.1 := hs.symm ▸ (Nat.dvd_mul_left _ _)
  have hsmall : ¬a.1 ∣ a.2 + b.2 := Nat.not_dvd_of_pos_of_lt (by have := ha.pos; omega)
    (by have := ha.small; have := hb.small; omega)
  have hac := (Nat.prime_dvd_prime_iff_eq ha.prime hc.prime).mp
    ((ha.prime.dvd_mul.mp hdiv).resolve_left hsmall)
  rw [← hac] at hs
  exact .inr (.inr ⟨hab, hac, hac.trans hcd, Nat.eq_of_mul_eq_mul_right ha.prime.pos hs⟩)


/-- Number of exact additive relations between the short fractions. -/
theorem diagonal_bound (P H : Finset ℕ) (h : ∀ x ∈ P ×ˢ H, Short x) :
    ((quads (P ×ˢ H)).filter (fun x => diff x = 0)).card ≤
      2 * (P.card * H.card)^2 + P.card * H.card^3 := by
  let S := P ×ˢ H
  let E := (quads S).filter (fun x => diff x = 0)
  let A := (S ×ˢ S).image (fun ab => (ab,ab))
  let B := (S ×ˢ S).image (fun ab => (ab,(ab.2,ab.1)))
  let C := (P ×ˢ (H ×ˢ (H ×ˢ H))).image (fun z =>
    (((z.1,z.2.1),(z.1,z.2.2.1)),((z.1,z.2.2.2),(z.1,z.2.1+z.2.2.1-z.2.2.2))))
  have hsub : E ⊆ A ∪ B ∪ C := by
    rintro ⟨⟨a,b⟩,c,d⟩ hx
    simp only [E, quads, mem_filter, mem_product, diff, sub_eq_zero, Nat.cast_inj] at hx
    obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩ := hx
    rcases rational_cases (h _ ha) (h _ hb) (h _ hc) (h _ hd) he with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hab,hac,had,hf⟩
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl
        (mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩,rfl⟩))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩,rfl⟩))))
    · apply mem_union.mpr
      right
      apply mem_image.mpr
      simp only [S, mem_product] at ha hb hc
      refine ⟨(a.1,a.2,b.2,c.2), ?_, ?_⟩
      · simp only [mem_product]
        exact ⟨ha.1,ha.2,hb.2,hc.2⟩
      · dsimp only
        rw [hf, Nat.add_sub_cancel_left]
        exact Prod.ext (Prod.ext rfl (Prod.ext hab rfl))
          (Prod.ext (Prod.ext hac rfl) (Prod.ext had rfl))
  calc
    E.card ≤ (A ∪ B ∪ C).card := card_le_card hsub
    _ ≤ (A ∪ B).card + C.card := card_union_le _ _
    _ ≤ A.card + B.card + C.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ (S ×ˢ S).card + (S ×ˢ S).card + (P ×ˢ (H ×ˢ (H ×ˢ H))).card :=
      Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) card_image_le
    _ = _ := by simp only [S, card_product]; ring

end MvPairEight.RouteB
end
end

/-! ## routeB.Average -/
section
noncomputable section
open Finset
open scoped Classical
namespace MvPairEight.RouteB

def freq (m : ℕ) (a : HP) : ZMod m := (a.2 : ZMod m) * (a.1 : ZMod m)⁻¹
def valid (m : ℕ) (S : Finset HP) := S.filter (fun a => a.1.Coprime m)
def hits (S : Finset HP) (k : ℕ) := (quads (valid (k+1) S)).filter (coll (freq (k+1)))

lemma freq_clear {a b : HP} {m : ℕ} (ha : a.1.Coprime m) (hb : b.1.Coprime m) :
    pairs (freq m) (a,b) * den (a,b) = (num (a,b) : ZMod m) := by
  have h₁ := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr ha)
  have h₂ := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hb)
  simp only [pairs, freq, den, num, Nat.cast_mul, Nat.cast_add]
  calc
    _ = (a.2 : ZMod m) * b.1 * ((a.1 : ZMod m) * (a.1 : ZMod m)⁻¹) +
      (b.2 : ZMod m) * a.1 * ((b.1 : ZMod m) * (b.1 : ZMod m)⁻¹) := by ring
    _ = _ := by rw [h₁, h₂, mul_one, mul_one]

lemma hits_implies {S : Finset HP} {k : ℕ} {x : Quad HP}
    (hx : x ∈ hits S k) : x ∈ quads S ∧ k+1 ∣ (diff x).natAbs := by
  obtain ⟨⟨a,b⟩,c,d⟩ := x
  simp only [hits, quads, valid, mem_filter, mem_product, coll] at hx
  obtain ⟨⟨⟨⟨ha,h₁⟩,⟨hb,h₂⟩⟩,⟨hc,h₃⟩,⟨hd,h₄⟩⟩,he⟩ := hx
  constructor
  · simp only [quads, mem_product]
    exact ⟨⟨ha,hb⟩,hc,hd⟩
  · rw [← Int.natAbs_natCast (k+1), Int.natAbs_dvd_natAbs,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [diff, Int.cast_sub, sub_eq_zero]
    push_cast
    rw [← freq_clear h₁ h₂, ← freq_clear h₃ h₄, he]
    ring

lemma hits_average (K S : Finset ℕ) (H : Finset ℕ)
    (h : ∀ x ∈ S ×ˢ H, Short x) (D : ℕ)
    (hD : ∀ x ∈ quads (S ×ˢ H), (diff x).natAbs.divisors.card ≤ D) :
    (∑ k ∈ K, (hits (S ×ˢ H) k).card) ≤
      K.card * (2 * (S.card * H.card)^2 + S.card * H.card^3) + (S.card * H.card)^4 * D := by
  let A := S ×ˢ H
  let Q := quads A
  have hsum (k : ℕ) :
      (hits A k).card ≤ ∑ x ∈ Q, if k+1 ∣ (diff x).natAbs then 1 else 0 := by
    rw [← card_filter]
    exact card_le_card (fun _ hx => mem_filter.mpr (hits_implies hx))
  have hterm (x : Quad HP) (hx : x ∈ Q) :
      (∑ k ∈ K, if k+1 ∣ (diff x).natAbs then 1 else 0) ≤
        (if diff x = 0 then 1 else 0) * K.card + D := by
    rw [← card_filter]
    by_cases he : diff x = 0
    · rw [ite_eq_left he, one_mul]
      exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right he, zero_mul, zero_add]
      refine le_trans ?_ (hD x hx)
      apply card_le_card_of_injOn (fun k => k+1)
      · intro k hk
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hk).2, Int.natAbs_ne_zero.mpr he⟩
      · intro i _ j _ hij
        exact Nat.add_right_cancel hij
  calc
    _ ≤ ∑ k ∈ K, ∑ x ∈ Q, if k+1 ∣ (diff x).natAbs then 1 else 0 :=
      sum_le_sum (fun k _ => hsum k)
    _ = ∑ x ∈ Q, ∑ k ∈ K, if k+1 ∣ (diff x).natAbs then 1 else 0 := sum_comm
    _ ≤ ∑ x ∈ Q, ((if diff x = 0 then 1 else 0) * K.card + D) := sum_le_sum hterm
    _ = K.card * (Q.filter (fun x => diff x = 0)).card + (S.card * H.card)^4 * D := by
      rw [sum_add_distrib, ← sum_mul, ← card_filter, sum_const, smul_eq_mul, mul_comm _ K.card]
      simp only [Q, A, card_quads, card_product]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (diagonal_bound S H h)) _


/-- Absolute values may be taken separately for each modulus and each inverse residue.
The frequency coefficients may depend on the modulus. -/
theorem mean_fourth (K S H : Finset ℕ) (M N D : ℕ)
    (h : ∀ x ∈ S ×ˢ H, Short x)
    (t : ∀ k : ℕ, Finset (ZMod (k+1))) (w : ℕ → HP → ℂ)
    (hM : ∀ k ∈ K, k+1 ≤ M) (hN : ∀ k ∈ K, (t k).card ≤ N)
    (hw : ∀ k ∈ K, ∀ i ∈ valid (k+1) (S ×ˢ H), ‖w k i‖ ≤ 1)
    (hD : ∀ x ∈ quads (S ×ˢ H), (diff x).natAbs.divisors.card ≤ D) :
    (∑ k ∈ K, ∑ n ∈ t k, ‖row (valid (k+1) (S ×ˢ H)) (freq (k+1)) (w k) n‖)^4 ≤
      (K.card : ℝ)^3 * (N^3 * M) *
        (K.card * (2 * ((S.card : ℝ) * H.card)^2 + S.card * (H.card : ℝ)^3) +
          ((S.card : ℝ) * H.card)^4 * D) := by
  let F (k : ℕ) := ∑ n ∈ t k, ‖row (valid (k+1) (S ×ˢ H)) (freq (k+1)) (w k) n‖
  have hb (k : ℕ) (hk : k ∈ K) :
      F k ^ 4 ≤ ((N : ℝ)^3 * M) * ((hits (S ×ˢ H) k).card : ℝ) := by
    refine (fourth_subset _ _ _ (hw k hk) (t k)).trans ?_
    rw [mul_assoc]
    unfold hits
    gcongr
    · exact hN k hk
    · exact hM k hk
  calc
    _ ≤ (K.card : ℝ)^3 * ∑ k ∈ K, F k ^ 4 := sum_four K F
    _ ≤ (K.card : ℝ)^3 * ∑ k ∈ K, ((N : ℝ)^3 * M) *
          ((hits (S ×ˢ H) k).card : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (by positivity)
    _ = (K.card : ℝ)^3 * ((N : ℝ)^3 * M) *
          ∑ k ∈ K, ((hits (S ×ˢ H) k).card : ℝ) := by
      rw [← mul_sum, ← mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hits_average K S H h D hD

end MvPairEight.RouteB
end
end

/-! ## routeB.Kernel -/
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace MvPairEight.RouteB

/-- A positive weight common to every modulus. Its total mass is A*T^l. -/
def kernel {R : Type} [AddCommMonoid R] (l T A : ℕ) (f : ℤ → R) : R :=
  ∑ b : Fin l → Fin T, ∑ a ∈ range A, f ((a : ℤ) - ∑ i, ((b i).val : ℤ))

theorem kernel_major {l T A : ℕ} (h : l ≠ 0) (hA : (l+1)*T ≤ A) (f : ℤ → ℝ)
    (hf : ∀ n, 0 ≤ f n) :
    (T : ℝ)^l * ∑ n ∈ Icc 1 T, f n ≤ kernel l T A f := by
  unfold kernel
  have sub (b : Fin l → Fin T) :
      (∑ n ∈ Icc 1 T, f n) ≤ ∑ a ∈ range A, f ((a : ℤ) - ∑ i, ((b i).val : ℤ)) := by
    let c := ∑ i, (b i).val
    have hc : c < l * T := by
      have h' : (∑ i, (b i).val) < ∑ _i : Fin l, T :=
        sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero h⟩,mem_univ _⟩ (fun i _ => (b i).isLt)
      simpa [c] using h'
    apply sum_le_sum_of_injOn (fun n => n+c)
    · exact fun _ _ _ _ he => Nat.add_right_cancel he
    · intro a ha
      obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
      rw [Nat.add_mul, one_mul] at hA
      exact mem_range.mpr (by have := mem_Icc.mp hn; omega)
    · intro i _
      simp [c]
    · exact fun _ _ _ => hf _
  convert sum_le_sum (s := univ) (fun b _ => sub b) using 1
  simp

section
variable {m : ℕ} [NeZero m]
def geo (n : ℕ) (h : ZMod m) : ℂ :=
  ∑ a ∈ range n, ZMod.stdAddChar (h * (a : ZMod m))

def spectrum (l T A : ℕ) (h : ZMod m) : ℂ :=
  geo A (-h) * geo T h ^ l

lemma geo_neg (n : ℕ) (h : ZMod m) : geo n (-h) = conj (geo n h) := by
  simp only [geo, neg_mul, AddChar.map_neg_eq_conj, map_sum]

lemma geo_zero (n : ℕ) : geo n (0 : ZMod m) = n := by
  simp [geo, AddChar.map_zero_eq_one]

lemma geo_bound (n : ℕ) (h : ZMod m) : ‖geo n h‖ ≤ n := by
  unfold geo
  refine (norm_sum_le _ _).trans ?_
  simp [AddChar.norm_apply]

lemma spectrum_zero (l T A : ℕ) :
    spectrum l T A (0 : ZMod m) = (A : ℂ) * (T : ℂ) ^ l := by
  simp [spectrum, geo_zero]

lemma spectrum_neg (l T A : ℕ) (h : ZMod m) :
    spectrum l T A (-h) = conj (spectrum l T A h) := by
  simp only [spectrum, geo_neg, map_mul, map_pow]

lemma spectrum_bound (l T A : ℕ) (h : ZMod m) :
    ‖spectrum l T A h‖ ≤ (A : ℝ) * (T : ℝ)^l := by
  rw [spectrum, norm_mul, norm_pow]
  exact mul_le_mul (geo_bound A _) (pow_le_pow_left₀ (norm_nonneg _) (geo_bound T _) _)
    (by positivity) (by positivity)

lemma char_sum {α : Type} (s : Finset α) (f : α → ZMod m) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  induction s using Finset.induction with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

lemma geo_pow (l T : ℕ) (h : ZMod m) :
    geo T h ^ l = ∑ b : Fin l → Fin T, ZMod.stdAddChar (h * ∑ i, ((b i).val : ZMod m)) := by
  have he : geo T h = ∑ b : Fin T, ZMod.stdAddChar (h * (b.val : ZMod m)) := by
    rw [geo, ← Fin.sum_univ_eq_sum_range]
  have hu := Fintype.prod_sum (κ := fun _ : Fin l => Fin T)
    (fun _ b => ZMod.stdAddChar (h * (b.val : ZMod m)))
  simp only [prod_const, card_univ, Fintype.card_fin] at hu
  rw [he, hu]
  apply sum_congr rfl
  intro b _
  rw [mul_sum, char_sum]

def residueMass (l T A : ℕ) (y : ZMod m) : ℝ :=
  kernel l T A (fun n => if y = (n : ZMod m) then 1 else 0)

lemma residueMass_fourier (l T A : ℕ) (y : ZMod m) :
    (m : ℂ) * residueMass l T A y =
      ∑ h : ZMod m, spectrum l T A h * ZMod.stdAddChar (h*y) := by
  have aux (h : ZMod m) :
      spectrum l T A h * ZMod.stdAddChar (h*y) =
      ∑ b : Fin l → Fin T, ∑ a ∈ range A,
        ZMod.stdAddChar (h * (y - (((a : ℤ) - ∑ i, ((b i).val : ℤ) : ℤ) : ZMod m))) := by
    rw [spectrum, geo_pow, mul_sum, sum_mul]
    apply sum_congr rfl
    intro b _
    rw [geo, sum_mul, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  simp_rw [aux]
  rw [sum_comm]
  simp only [residueMass, kernel, Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), ZMod.card]
  simp only [sub_eq_zero]
  split <;> simp
end
end MvPairEight.RouteB
end
end

/-! ## routeB.Decay -/
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace MvPairEight.RouteB
variable {m : ℕ} [NeZero m]

lemma chord (h : ZMod m) (hs : 2*h.val ≤ m) :
    4 * (h.val : ℝ) / m ≤ ‖ZMod.stdAddChar h - 1‖ := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  let x := 2 * Real.pi * h.val / m
  have hchar : ZMod.stdAddChar h = Complex.exp (Complex.I * x) := by
    have hcast : (((h.val : ℕ) : ℤ) : ZMod m) = h := by simp
    conv_lhs => rw [← hcast, ZMod.stdAddChar_coe]
    congr 1
    unfold x
    push_cast
    ring
  rw [hchar, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hpos : 0 ≤ x/2 := by unfold x; positivity
  have hsmall : x/2 ≤ Real.pi/2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [show x = _ from rfl]
    apply (div_le_iff₀ hm).mpr
    rw [mul_comm 2 Real.pi, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) Real.pi_pos.le
  calc
    _ = 2 * (2/Real.pi * (x/2)) := by
      unfold x
      field_simp
      <;> ring
    _ ≤ 2 * Real.sin (x/2) := by gcongr; exact Real.mul_le_sin hpos hsmall
    _ ≤ _ := le_abs_self _

lemma geo_chord (T : ℕ) (h : ZMod m) :
    ‖geo T h‖ * ‖ZMod.stdAddChar h - 1‖ ≤ 2 := by
  have he : geo T h = ∑ a ∈ range T, ZMod.stdAddChar h ^ a := by
    apply sum_congr rfl
    intro i _
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  rw [he, ← norm_mul, geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, AddChar.norm_apply, one_pow, norm_one]
  norm_num

lemma geo_far_small (T H : ℕ) (h : ZMod m) (hs : 2*h.val ≤ m) (hH : H < h.val)
    (hp : 0 < H) : ‖geo T h‖ ≤ (m : ℝ)/H := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hp' : (0 : ℝ) < H := by exact_mod_cast hp
  have h₀ := mul_le_mul_of_nonneg_left (chord h hs) (norm_nonneg (geo T h))
  have h₁ := h₀.trans (geo_chord T h)
  rw [← mul_div_assoc, div_le_iff₀ hm] at h₁
  apply (le_div_iff₀ hp').mpr
  have h₂ : (H : ℝ) ≤ h.val := by exact_mod_cast hH.le
  nlinarith [mul_le_mul_of_nonneg_left h₂ (norm_nonneg (geo T h))]

lemma geo_far (T H : ℕ) (h : ZMod m) (h₁ : H < h.val) (h₂ : H < (-h).val)
    (hp : 0 < H) : ‖geo T h‖ ≤ (m : ℝ)/H := by
  by_cases hs : 2*h.val ≤ m
  · exact geo_far_small T H h hs h₁ hp
  have ht : 2*(-h).val ≤ m := by
    rw [ZMod.neg_val]
    split <;> omega
  have := geo_far_small T H (-h) ht h₂ hp
  rwa [geo_neg, RCLike.norm_conj] at this

lemma spectrum_far (l T A H : ℕ) (h : ZMod m) (h₁ : H < h.val) (h₂ : H < (-h).val)
    (hp : 0 < H) : ‖spectrum l T A h‖ ≤ (A : ℝ) * ((m : ℝ)/H)^l := by
  rw [spectrum, norm_mul, norm_pow]
  exact mul_le_mul (geo_bound A _)
    (pow_le_pow_left₀ (norm_nonneg _) (geo_far T H h h₁ h₂ hp) _)
      (by positivity) (by positivity)
end MvPairEight.RouteB
end
end

/-! ## routeB.Bands -/
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace MvPairEight.RouteB
variable {m : ℕ} [NeZero m]

def band (m H : ℕ) := (Icc 1 H).image (fun h : ℕ => (h : ZMod m))
def lowerBand (m H : ℕ) := (Icc 1 H).image (fun h : ℕ => -(h : ZMod m))
def middle (m H : ℕ) [NeZero m] :=
  (univ : Finset (ZMod m)).filter (fun h => H < h.val ∧ H < (-h).val)

lemma band_iff (H : ℕ) (h : ZMod m) (hm : 2*H < m) :
    h ∈ band m H ↔ 1 ≤ h.val ∧ h.val ≤ H := by
  constructor
  · intro hh
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hh
    have hl := mem_Icc.mp hk
    rwa [ZMod.val_natCast_of_lt (by omega : k < m)]
  · intro hh
    exact mem_image.mpr ⟨h.val,mem_Icc.mpr hh,ZMod.natCast_zmod_val h⟩

lemma lowerBand_iff (H : ℕ) (h : ZMod m) (hm : 2*H < m) :
    h ∈ lowerBand m H ↔ 1 ≤ (-h).val ∧ (-h).val ≤ H := by
  rw [← band_iff _ _ hm]
  simp only [lowerBand, band, mem_image, neg_eq_iff_eq_neg]

lemma halfBands_disjoint (H : ℕ) (hm : 2*H < m) :
    Disjoint (band m H) (lowerBand m H) := by
  apply disjoint_left.mpr
  intro h hp hn
  rw [band_iff _ _ hm] at hp
  rw [lowerBand_iff _ _ hm, ZMod.neg_val] at hn
  split at hn <;> omega

lemma middle_iff (H : ℕ) (h : ZMod m) :
    h ∈ middle m H ↔ H < h.val ∧ H < (-h).val := by simp [middle]

lemma bands_union (H : ℕ) (hm : 2*H < m) :
    insert 0 ((band m H ∪ lowerBand m H) ∪ middle m H) = univ := by
  ext h
  simp only [mem_insert, mem_union, band_iff _ _ hm, lowerBand_iff _ _ hm,
    middle_iff, mem_univ, iff_true]
  by_cases he : h = 0
  · exact Or.inl he
  have h0 : h.val ≠ 0 := fun x => he ((ZMod.val_injective m) (by simpa using x))
  have h1 : (-h).val ≠ 0 := fun x =>
    he (neg_eq_zero.mp ((ZMod.val_injective m) (by simpa using x)))
  omega

omit [NeZero m] in
lemma band_inj (H : ℕ) (hm : 2*H < m) :
    Set.InjOn (fun h : ℕ => (h : ZMod m)) (Icc 1 H) := by
  intro x hx y hy he
  have hx' := mem_Icc.mp hx
  have hy' := mem_Icc.mp hy
  have := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt (by omega : x < m),
    ZMod.val_natCast_of_lt (by omega : y < m)] at this

theorem band_split (H : ℕ) (hm : 2*H < m) (f : ZMod m → ℂ) :
    ∑ h, f h = f 0 + ((∑ h ∈ Icc 1 H, f h) +
      (∑ h ∈ Icc 1 H, f (-(h : ZMod m))) + ∑ h ∈ middle m H, f h) := by
  have h0 : 0 ∉ (band m H ∪ lowerBand m H) ∪ middle m H := by
    simp [band_iff _ _ hm, lowerBand_iff _ _ hm, middle_iff]
  have hd : Disjoint (band m H ∪ lowerBand m H) (middle m H) := by
    apply disjoint_left.mpr
    intro h hp hn
    rw [mem_union, band_iff _ _ hm, lowerBand_iff _ _ hm] at hp
    rw [middle_iff] at hn
    omega
  have hi : Set.InjOn (fun h : ℕ => -(h : ZMod m)) (Icc 1 H) :=
    fun _ hx _ hy e => band_inj H hm hx hy (neg_injective e)
  rw [← bands_union H hm, sum_insert h0, sum_union hd, sum_union (halfBands_disjoint H hm)]
  unfold band lowerBand
  rw [sum_image (band_inj H hm), sum_image hi]

def posPart (l T A H : ℕ) (y : ZMod m) :=
  ∑ h ∈ Icc 1 H, spectrum l T A (h : ZMod m) * ZMod.stdAddChar ((h : ZMod m)*y)

def remPart (l T A H : ℕ) (y : ZMod m) :=
  ∑ h ∈ middle m H, spectrum l T A h * ZMod.stdAddChar (h*y)

lemma residue_split (l T A H : ℕ) (hm : 2*H < m) (y : ZMod m) :
    (m : ℂ) * residueMass l T A y =
    (A : ℂ) * T^l + (posPart l T A H y + conj (posPart l T A H y) + remPart l T A H y) := by
  rw [residueMass_fourier, band_split H hm]
  simp only [spectrum_zero, zero_mul, AddChar.map_zero_eq_one, mul_one,
    posPart, remPart, map_sum, map_mul, spectrum_neg, neg_mul, AddChar.map_neg_eq_conj]

lemma rem_bound (l T A H : ℕ) (hp : 0 < H) (y : ZMod m) :
    ‖remPart l T A H y‖ ≤ (m : ℝ) * ((A : ℝ) * ((m : ℝ)/H)^l) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _h ∈ middle m H, (A : ℝ) * ((m : ℝ)/H)^l := by
      apply sum_le_sum
      intro h hh
      obtain ⟨h₁,h₂⟩ := (middle_iff H h).mp hh
      rw [norm_mul, AddChar.norm_apply, mul_one]
      exact spectrum_far l T A H h h₁ h₂ hp
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hc : (middle m H).card ≤ m := by simpa [ZMod.card] using card_le_univ (middle m H)
      gcongr
end MvPairEight.RouteB
end
end

/-! ## routeB.Rows -/
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace MvPairEight.RouteB

def good (P : Finset ℕ) (m : ℕ) := P.filter (fun p => p.Coprime m)

lemma valid_eq (P I : Finset ℕ) (m : ℕ) :
    valid m (P ×ˢ I) = (good P m) ×ˢ I := by
  ext x
  simp [valid,good,and_assoc,and_left_comm,and_comm]

section
variable {m : ℕ} [NeZero m]

def coeff (l T A m : ℕ) [NeZero m] (i : HP) : ℂ :=
  spectrum l T A (i.2 : ZMod m) / ((A : ℂ) * (T : ℂ)^l)

lemma coeff_bound (l T A m : ℕ) [NeZero m] (i : HP) :
    ‖coeff l T A m i‖ ≤ 1 := by
  rw [coeff, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  by_cases hz : (A : ℝ) * (T : ℝ)^l = 0
  · simp [hz]
  apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr
  rw [one_mul]
  exact spectrum_bound _ _ _ _

def wave (P : Finset ℕ) (l T A H : ℕ) (n : ZMod m) : ℂ :=
  row (valid m (P ×ˢ Icc 1 H)) (freq m) (coeff l T A m) n

lemma pos_row (P : Finset ℕ) (l T A H : ℕ) (ht : 0 < T) (ha : 0 < A) (n : ZMod m) :
    (∑ p ∈ good P m, posPart l T A H (n * (p : ZMod m)⁻¹)) =
      (A : ℂ) * T^l * wave P l T A H n := by
  unfold wave row
  rw [valid_eq, sum_product, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [posPart, mul_sum]
  apply sum_congr rfl
  intro h _
  simp only [coeff, freq]
  rw [← mul_assoc ((A : ℂ) * (T : ℂ)^l), mul_div_cancel₀ _ (by
    have h₁ : (T : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have h₂ : (A : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    exact mul_ne_zero h₂ (pow_ne_zero _ h₁))]
  congr 2
  ring

def countP (P : Finset ℕ) (l T A : ℕ) (n : ZMod m) : ℝ :=
  ∑ p ∈ good P m, residueMass l T A (n * (p : ZMod m)⁻¹)

theorem countP_bound (P : Finset ℕ) (l T A H : ℕ) (ht : 0 < T) (ha : 0 < A)
    (hm : 2*H < m) (hp : 0 < H) (n : ZMod m) :
    |(m : ℝ) * countP P l T A n - (good P m).card * ((A : ℝ) * T^l)| ≤
      2 * ((A : ℝ) * T^l) * ‖wave P l T A H n‖ +
        (P.card : ℝ) * (m * ((A : ℝ) * ((m : ℝ)/H)^l)) := by
  let R (p : ℕ) := remPart l T A H (n * (p : ZMod m)⁻¹)
  let u := (A : ℂ) * (T : ℂ)^l * wave P l T A H n
  have he : (((m : ℝ) * countP P l T A n - (good P m).card * ((A : ℝ) * T^l) : ℝ) : ℂ)
      = u + conj u + ∑ p ∈ good P m, R p := by
    simp only [countP, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_sum, mul_sum]
    simp_rw [residue_split l T A H hm]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_sub_cancel_left,
      sum_add_distrib, sum_add_distrib, ← map_sum, pos_row P l T A H ht ha]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans ?_
    rw [RCLike.norm_conj, show u = _ from rfl]
    simp only [u, norm_mul, norm_pow, Complex.norm_natCast]
    apply le_of_eq
    ring
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ good P m, (m : ℝ) * (A * ((m : ℝ)/H)^l) :=
        sum_le_sum (fun p _ => rem_bound l T A H hp _)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hc : (good P m).card ≤ P.card := card_filter_le _ _
        gcongr
end
end MvPairEight.RouteB
end
end

/-! ## routeB.Products -/
section
noncomputable section
open Finset
open scoped Classical
namespace MvPairEight.RouteB

def residue (X m u : ℕ) : ZMod m := (X : ZMod m) * (u : ZMod m)⁻¹
def residues (U : Finset ℕ) (X m : ℕ) : Finset (ZMod m) :=
  (good U m).image (residue X m)

def weightedDvd (X m d l T A : ℕ) : ℝ :=
  kernel l T A (fun t => if (m : ℤ) ∣ (X : ℤ) - d*t then 1 else 0)

def countTotal (P U : Finset ℕ) (X m l T A : ℕ) : ℝ :=
  ∑ u ∈ U, ∑ p ∈ P, weightedDvd X m (p*u) l T A

variable {m X : ℕ} [NeZero m]

omit [NeZero m] in
lemma residue_inj (U : Finset ℕ) (hX : X.Coprime m) (hu : ∀ u ∈ U, u < m) :
    Set.InjOn (residue X m) ↑(good U m) := by
  intro a ha b hb he
  obtain ⟨ha,hac⟩ := mem_filter.mp ha
  obtain ⟨hb,hbc⟩ := mem_filter.mp hb
  have h₁ := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hac)
  have h₂ := ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hbc)
  have h₃ : (a : ZMod m)⁻¹ = (b : ZMod m)⁻¹ :=
    ((ZMod.isUnit_iff_coprime _ _).mpr hX).mul_left_cancel he
  have h₄ : (a : ZMod m) = (b : ZMod m) := by
    calc
      _ = (a : ZMod m) * ((b : ZMod m)⁻¹ * b) := by rw [h₂, mul_one]
      _ = _ := by rw [← h₃, ← mul_assoc, h₁, one_mul]
  have h₅ := congrArg ZMod.val h₄
  rwa [ZMod.val_natCast_of_lt (hu _ ha), ZMod.val_natCast_of_lt (hu _ hb)] at h₅

omit [NeZero m] in
lemma prodDvd_iff (p u : ℕ) (t : ℤ) (hp : p.Coprime m) (hu : u.Coprime m) :
    (m : ℤ) ∣ (X : ℤ) - (↑(p*u : ℕ) : ℤ)*t ↔
      residue X m u * (p : ZMod m)⁻¹ = (t : ZMod m) := by
  have pu := (ZMod.isUnit_iff_coprime _ _).mpr hp
  have uu := (ZMod.isUnit_iff_coprime _ _).mpr hu
  have h₁ := ZMod.inv_mul_of_unit _ pu
  have h₂ := ZMod.inv_mul_of_unit _ uu
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  push_cast
  have hc : residue X m u * (p : ZMod m)⁻¹ * ((p : ZMod m) * u) = (X : ZMod m) := by
    unfold residue
    rw [mul_assoc _ _ ((p : ZMod m) * u), ← mul_assoc (p : ZMod m)⁻¹,
      h₁, one_mul, mul_assoc, h₂, mul_one]
  constructor
  · intro he
    apply (pu.mul uu).mul_right_cancel
    rw [hc, he, mul_comm _ (t : ZMod m)]
  · intro he
    rw [← hc, he, mul_comm _ (t : ZMod m)]

lemma weighted_good (p u l T A : ℕ) (hp : p.Coprime m) (hu : u.Coprime m) :
    weightedDvd X m (p*u) l T A =
      residueMass l T A (residue X m u * (p : ZMod m)⁻¹) := by
  unfold weightedDvd residueMass
  have he (t : ℤ) := prodDvd_iff (X:=X) p u t hp hu
  simp only [he]

lemma weighted_bad (d l T A : ℕ) (hX : X.Coprime m) (hd : ¬d.Coprime m) :
    weightedDvd X m d l T A = 0 := by
  have hno (t : ℤ) : ¬(m : ℤ) ∣ (X : ℤ) - d*t := by
    intro hv
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at hv
    push_cast at hv
    have hxu := (ZMod.isUnit_iff_coprime _ _).mpr hX
    rw [hv] at hxu
    exact hd ((ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left hxu))
  simp [weightedDvd,kernel,hno]

lemma countTotal_eq (P U : Finset ℕ) (l T A : ℕ) (hX : X.Coprime m)
    (hu : ∀ u ∈ U, u < m) :
    countTotal P U X m l T A =
      ∑ n ∈ residues U X m, countP P l T A n := by
  rw [countTotal, residues, sum_image (residue_inj U hX hu)]
  symm
  apply sum_subset_zero_on_sdiff (filter_subset _ _)
  · intro u hu'
    have hn : ¬u.Coprime m := fun h => (mem_sdiff.mp hu').2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hu').1,h⟩)
    exact sum_eq_zero (fun p _ => weighted_bad _ _ _ _ hX
      (fun hc => hn (Nat.coprime_mul_iff_left.mp hc).2))
  · intro u hu'
    unfold countP
    apply sum_subset_zero_on_sdiff (filter_subset _ _)
    · intro p hp
      have hn : ¬p.Coprime m := fun h => (mem_sdiff.mp hp).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
      exact weighted_bad _ _ _ _ hX (fun hc => hn (Nat.coprime_mul_iff_left.mp hc).1)
    · intro p hp
      exact (weighted_good _ _ _ _ _ (mem_filter.mp hp).2 (mem_filter.mp hu').2).symm

lemma residues_card (U : Finset ℕ) (X m : ℕ) :
    (residues U X m).card ≤ U.card :=
  card_image_le.trans (card_filter_le _ _)

lemma countTotal_bound (P U : Finset ℕ) (l T A H : ℕ) (ht : 0 < T) (ha : 0 < A)
    (hm : 2*H < m) (hp : 0 < H) (hX : X.Coprime m) (hu : ∀ u ∈ U, u < m) :
    |(m : ℝ) * countTotal P U X m l T A -
      (good U m).card * ((good P m).card * ((A : ℝ) * T^l))| ≤
      2 * ((A : ℝ) * T^l) * (∑ n ∈ residues U X m, ‖wave P l T A H n‖) +
        (U.card : ℝ) * (P.card * (m * (A * ((m : ℝ)/H)^l))) := by
  have he : (residues U X m).card = (good U m).card :=
    card_image_iff.mpr (residue_inj U hX hu)
  have hc := residues_card U X m
  have hk (c : ℝ) : (good U m).card * c = ∑ _n ∈ residues U X m, c := by
    rw [sum_const,nsmul_eq_mul,he]
  rw [countTotal_eq P U _ _ _ hX hu, hk,
    mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun n _ => countP_bound P l T A H ht ha hm hp n)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  gcongr
end MvPairEight.RouteB
end
end

/-! ## routeB.Triples -/
section
noncomputable section
open Finset
open scoped Classical
namespace MvPairEight.RouteB

def qprod (Q R : Finset ℕ) : Finset ℕ :=
  (Q ×ˢ R).image (fun x => x.1 * x.2)

lemma qprod_inj {Q R : Finset ℕ} (hq : ∀ q ∈ Q, q.Prime) (hr : ∀ r ∈ R, r.Prime)
    (hqr : Disjoint Q R) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ↑(Q ×ˢ R) := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
  obtain ⟨ha,hb⟩ := mem_product.mp ha
  obtain ⟨hc,hd⟩ := mem_product.mp hc
  change a*b = c*d at he
  have ha' := hq a ha
  have ht : a ∣ c*d := he ▸ Nat.dvd_mul_right a b
  have hne : a ≠ d := by
    intro e
    subst d
    exact disjoint_left.mp hqr ha hd
  rw [ha'.dvd_mul, Nat.prime_dvd_prime_iff_eq ha' (hq c hc),
    Nat.prime_dvd_prime_iff_eq ha' (hr d hd)] at ht
  have heq := ht.resolve_right hne
  subst c
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha'.pos he)

lemma card_qprod {Q R : Finset ℕ} (hq : ∀ q ∈ Q, q.Prime) (hr : ∀ r ∈ R, r.Prime)
    (hqr : Disjoint Q R) :
    (qprod Q R).card = Q.card * R.card := by
  rw [qprod, card_image_iff.mpr (qprod_inj hq hr hqr), card_product]

lemma good_qprod (Q R : Finset ℕ) (m : ℕ) :
    good (qprod Q R) m = qprod (good Q m) (good R m) := by
  ext n
  simp only [good, qprod, mem_filter, mem_image, mem_product]
  constructor
  · rintro ⟨⟨⟨q,r⟩,⟨hq,hr⟩,rfl⟩,hc⟩
    obtain ⟨hqc,hrc⟩ := Nat.coprime_mul_iff_left.mp hc
    exact ⟨(q,r),⟨⟨hq,hqc⟩,hr,hrc⟩,rfl⟩
  · rintro ⟨⟨q,r⟩,⟨⟨hq,hqc⟩,hr,hrc⟩,rfl⟩
    exact ⟨⟨(q,r),⟨hq,hr⟩,rfl⟩,Nat.coprime_mul_iff_left.mpr ⟨hqc,hrc⟩⟩

lemma count_good (P : Finset ℕ) (m : ℕ) [NeZero m] (hp : ∀ p ∈ P, p.Prime) :
    P.card - (good P m).card ≤ m.divisors.card := by
  rw [← card_sdiff_of_subset (show good P m ⊆ P from filter_subset _ _)]
  apply card_le_card
  intro p hp'
  obtain ⟨hP,hbad⟩ := mem_sdiff.mp hp'
  have hn : ¬p.Coprime m := fun h => hbad (mem_filter.mpr ⟨hP,h⟩)
  exact Nat.mem_divisors.mpr
    ⟨not_not.mp (fun h => hn ((hp p hP).coprime_iff_not_dvd.mpr h)), NeZero.ne _⟩

lemma count_good_real (P : Finset ℕ) (m : ℕ) [NeZero m] (hp : ∀ p ∈ P, p.Prime) :
    0 ≤ (P.card : ℝ) - (good P m).card ∧
    (P.card : ℝ) - (good P m).card ≤ m.divisors.card := by
  have hle : (good P m).card ≤ P.card := card_filter_le _ _
  constructor
  · exact sub_nonneg.mpr (by exact_mod_cast hle)
  · rw [← Nat.cast_sub hle]
    exact_mod_cast count_good P m hp

def tripleMass (P Q R : Finset ℕ) (X m l T A : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R, weightedDvd X m (p*q*r) l T A

lemma triple_eq {P Q R : Finset ℕ} (hq : ∀ q ∈ Q, q.Prime) (hr : ∀ r ∈ R, r.Prime)
    (hqr : Disjoint Q R) (X m l T A : ℕ) :
    tripleMass P Q R X m l T A = countTotal P (qprod Q R) X m l T A := by
  unfold tripleMass countTotal qprod
  rw [sum_comm (s := P), sum_image (qprod_inj hq hr hqr), sum_product]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  simp only [mul_assoc]

def triples (P Q R : Finset ℕ) : ℝ := Q.card * (R.card * (P.card : ℝ))
def losses (P Q R : Finset ℕ) : ℝ :=
  Q.card * (R.card : ℝ) + P.card * (R.card : ℝ) + Q.card * (P.card : ℝ)

lemma loss_nonneg (P Q R : Finset ℕ) : 0 ≤ losses P Q R := by
  unfold losses
  positivity

theorem loss_bound {P Q R : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (hq : ∀ q ∈ Q, q.Prime) (hr : ∀ r ∈ R, r.Prime) (hqr : Disjoint Q R)
    (m : ℕ) [NeZero m] :
    |triples P Q R - (good (qprod Q R) m).card * ((good P m).card : ℝ)| ≤
      m.divisors.card * losses P Q R := by
  have hgq : ∀ q ∈ good Q m, q.Prime := fun q h => hq _ (mem_filter.mp h).1
  have hgr : ∀ r ∈ good R m, r.Prime := fun r h => hr _ (mem_filter.mp h).1
  have hgd : Disjoint (good Q m) (good R m) :=
    hqr.mono (filter_subset _ _) (filter_subset _ _)
  rw [good_qprod, card_qprod hgq hgr hgd, Nat.cast_mul]
  have h₁ := count_good_real P m hp
  have h₂ := count_good_real Q m hq
  have h₃ := count_good_real R m hr
  have hP : ((good P m).card : ℝ) ≤ P.card := sub_nonneg.mp h₁.1
  have hQ : ((good Q m).card : ℝ) ≤ Q.card := sub_nonneg.mp h₂.1
  have hR : ((good R m).card : ℝ) ≤ R.card := sub_nonneg.mp h₃.1
  have hn : ((good Q m).card : ℝ) * (good R m).card * (good P m).card ≤ triples P Q R := by
    unfold triples
    rw [mul_assoc]
    gcongr
  rw [abs_of_nonneg (sub_nonneg.mpr hn)]
  calc
    _ = ((P.card : ℝ) - (good P m).card) * Q.card * R.card +
        ((Q.card : ℝ) - (good Q m).card) * (good P m).card * R.card +
        ((R.card : ℝ) - (good R m).card) * (good Q m).card * (good P m).card := by
      unfold triples
      ring
    _ ≤ (m.divisors.card : ℝ) * Q.card * R.card +
        (m.divisors.card : ℝ) * P.card * R.card +
        (m.divisors.card : ℝ) * Q.card * P.card := by
      have h₄ := h₁.2
      have h₅ := h₂.2
      have h₆ := h₃.2
      gcongr
    _ = _ := by unfold losses; ring
end MvPairEight.RouteB
end
end

/-! ## routeB.Bound -/
section
noncomputable section
open Finset
open scoped Classical
namespace MvPairEight.RouteB

def osc (P Q R : Finset ℕ) (X l T A H k : ℕ) : ℝ :=
  ∑ n ∈ residues (qprod Q R) X (k+1), ‖wave P l T A H n‖

def error (P Q R : Finset ℕ) (X l T A m : ℕ) : ℝ :=
  |tripleMass P Q R X m l T A - triples P Q R * (A * (T : ℝ)^l)/(m : ℝ)|

def truncation (P Q R : Finset ℕ) (M D l T A H : ℕ) : ℝ :=
  triples P Q R * (M * (A * ((M : ℝ)/H)^l)) +
  D * losses P Q R * (A * (T : ℝ)^l)

theorem one_bound {P Q R : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (hq : ∀ q ∈ Q, q.Prime) (hr : ∀ r ∈ R, r.Prime) (hqr : Disjoint Q R)
    (X l T A H k M D : ℕ) (ht : 0 < T) (ha : 0 < A) (hH : 0 < H)
    (hX : X.Coprime (k+1)) (hm : 2*H < k+1) (hM : k+1 ≤ M)
    (hD : (k+1).divisors.card ≤ D)
    (hu : ∀ q ∈ Q, ∀ r ∈ R, q*r < k+1) :
    ((k+1 : ℕ) : ℝ) * error P Q R X l T A (k+1) ≤
       2 * (A * (T : ℝ)^l) * osc P Q R X l T A H k + truncation P Q R M D l T A H := by
  have hU : ∀ u ∈ qprod Q R, u < k+1 := by
    intro u hu'
    obtain ⟨⟨q,r⟩, h, rfl⟩ := mem_image.mp hu'
    exact hu q (mem_product.mp h).1 r (mem_product.mp h).2
  have h₁ := countTotal_bound P (qprod Q R) l T A H ht ha hm hH hX hU
  rw [card_qprod hq hr hqr, Nat.cast_mul] at h₁
  have h₂ := loss_bound hp hq hr hqr (k+1)
  have hz : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h₃ : ((k+1 : ℕ) : ℝ) * error P Q R X l T A (k+1) =
      |((k+1 : ℕ) : ℝ) * countTotal P (qprod Q R) X (k+1) l T A -
      triples P Q R * (A * (T : ℝ)^l)| := by
    rw [error, triple_eq hq hr hqr, ← abs_of_nonneg (show (0 : ℝ) ≤ (k+1 : ℕ) by positivity),
      ← abs_mul, mul_sub, abs_of_nonneg (show (0 : ℝ) ≤ (k+1 : ℕ) by positivity), mul_div_cancel₀ _ hz]
  rw [h₃]
  let g := ((good (qprod Q R) (k+1)).card : ℝ) * ((good P (k+1)).card * (A * (T : ℝ)^l))
  have h₄ : |g - triples P Q R * (A * (T : ℝ)^l)| ≤
      D * losses P Q R * (A * (T : ℝ)^l) := by
    rw [abs_sub_comm, show g = _ from rfl]
    unfold g
    rw [← mul_assoc ((good (qprod Q R) (k+1)).card : ℝ), ← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ A * (T : ℝ)^l by positivity)]
    have hnn := loss_nonneg P Q R
    exact mul_le_mul_of_nonneg_right (h₂.trans (by gcongr)) (by positivity)
  refine (abs_sub_le _ g _).trans ((add_le_add h₁ h₄).trans ?_)
  rw [add_assoc]
  apply add_le_add le_rfl
  unfold truncation
  apply add_le_add _ le_rfl
  unfold triples
  simp only [mul_assoc]
  gcongr

def powerBudget (K P Q R : Finset ℕ) (H M D : ℕ) : ℝ :=
  (K.card : ℝ)^3 * (((Q.card : ℝ)*R.card)^3 * M) *
    (K.card * (2 * ((P.card : ℝ) * H)^2 + P.card * (H : ℝ)^3) +
      ((P.card : ℝ) * H)^4 * D)

lemma osc_fourth {P Q R : Finset ℕ}
    (hq : ∀ q ∈ Q, q.Prime) (hr : ∀ r ∈ R, r.Prime) (hqr : Disjoint Q R)
    (X l T A H M D : ℕ) (K : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2*H < p)
    (hM : ∀ k ∈ K, k+1 ≤ M)
    (hD : ∀ x ∈ quads (P ×ˢ Icc 1 H), (diff x).natAbs.divisors.card ≤ D) :
    (∑ k ∈ K, osc P Q R X l T A H k)^4 ≤ powerBudget K P Q R H M D := by
  have hs : ∀ x ∈ P ×ˢ Icc 1 H, Short x := by
    intro x hx
    obtain ⟨hp',hh⟩ := mem_product.mp hx
    obtain ⟨hp₁,hp₂⟩ := hp _ hp'
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh
    exact ⟨hp₁,h₁,by omega⟩
  have hb := mean_fourth K P (Icc 1 H) M (qprod Q R).card D hs
    (fun k => residues (qprod Q R) X (k+1)) (fun k => coeff l T A (k+1))
    hM (fun _ _ => residues_card _ _ _) (fun _ _ i _ => coeff_bound _ _ _ _ i) hD
  rw [card_qprod hq hr hqr, Nat.cast_mul, Nat.card_Icc, Nat.add_sub_cancel] at hb
  exact hb

/-- Positive weighted distribution for products p*q*r via the fourth moment.
Elements of K encode the moduli as k+1, and J is a common lower bound for k+1. -/
theorem distribution_finite {P Q R : Finset ℕ}
    (hq : ∀ q ∈ Q, q.Prime) (hr : ∀ r ∈ R, r.Prime) (hqr : Disjoint Q R)
    (X l T A H J M D : ℕ) (K : Finset ℕ) (B : ℝ)
    (ht : 0 < T) (ha : 0 < A) (hH : 0 < H)
    (hp : ∀ p ∈ P, p.Prime ∧ 2*H < p)
    (hX : ∀ k ∈ K, X.Coprime (k+1))
    (hm : ∀ k ∈ K, 2*H < k+1)
    (hJ : ∀ k ∈ K, J ≤ k+1) (hM : ∀ k ∈ K, k+1 ≤ M)
    (hU : ∀ k ∈ K, ∀ q ∈ Q, ∀ r ∈ R, q*r < k+1)
    (hD : ∀ x ∈ quads (P ×ˢ Icc 1 H), (diff x).natAbs.divisors.card ≤ D)
    (hd : ∀ k ∈ K, (k+1).divisors.card ≤ D)
    (hB : 0 ≤ B) (hpow : powerBudget K P Q R H M D ≤ B^4) :
    (J : ℝ) * (∑ k ∈ K, error P Q R X l T A (k+1)) ≤
       2 * (A * (T : ℝ)^l) * B + K.card * truncation P Q R M D l T A H := by
  have hosc := (osc_fourth hq hr hqr X l T A H M D K hp hM hD).trans hpow
  have hb : (∑ k ∈ K, osc P Q R X l T A H k) ≤ B := by
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hB hosc
  rw [mul_sum]
  have hk (k : ℕ) (hk : k ∈ K) :
      (J : ℝ) * error P Q R X l T A (k+1) ≤
      2 * (A * (T : ℝ)^l) * osc P Q R X l T A H k + truncation P Q R M D l T A H := by
    refine le_trans ?_ (one_bound (fun p h => (hp p h).1) hq hr hqr X l T A H k M D
      ht ha hH (hX k hk) (hm k hk) (hM k hk) (hd k hk) (hU k hk))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ k hk) (abs_nonneg _)
  refine (sum_le_sum hk).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  gcongr


end MvPairEight.RouteB
end
end

/-! ## routeB.Scale -/
section
noncomputable section
open Finset Filter
open scoped Classical
namespace MvPairEight.RouteB

/-- Uniform elementary divisor estimate. The split into small and large primes
uses the integer argument of HD03.Walk in the project's WalkSetup.lean. -/
theorem tau_small (d : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ n ≤ x^d, n.divisors.card ≤ x := by
  let s := d+1
  have hs : 0 < s := Nat.succ_pos _
  let cost (p : ℕ) := if p < 2^s then s^s else 1
  have bound (p a : ℕ) (hp : p.Prime) : (a+1)^s ≤ cost p * p^a := by
    unfold cost
    split
    · have h₁ : a+1 ≤ s*(a/s+1) := by
        have := Nat.mod_lt a hs
        have := Nat.mod_add_div a s
        rw [mul_add, mul_one]
        omega
      have h₂ : a/s+1 ≤ 2^(a/s) := Nat.lt_two_pow_self
      apply (Nat.pow_le_pow_left (h₁.trans (Nat.mul_le_mul_left s h₂)) s).trans
      rw [mul_pow, ← pow_mul]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.div_mul_le_self a s)).trans (Nat.pow_le_pow_left hp.two_le _))
    · rename_i h
      rw [one_mul]
      have h₁ : a+1 ≤ 2^a := Nat.lt_two_pow_self
      refine (Nat.pow_le_pow_left h₁ s).trans ?_
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (le_of_not_gt h) _
  filter_upwards [eventually_ge_atTop ((s^s)^(2^s))] with x hx
  intro n hn
  by_cases hz : n = 0
  · simp [hz]
  have hc : (∏ p ∈ n.primeFactors, cost p) ≤ x := by
    have hsub : (n.primeFactors.filter (fun p => p < 2^s)) ⊆ range (2^s) :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    simp only [cost, ← prod_filter, prod_const]
    exact le_trans (Nat.pow_le_pow_right (pow_pos hs _) ((card_le_card hsub).trans_eq
      (card_range _))) hx
  apply (Nat.pow_le_pow_iff_left hs.ne').mp
  rw [Nat.card_divisors hz, ← prod_pow]
  refine (prod_le_prod (fun p hp => bound p _ (Nat.prime_of_mem_primeFactors hp))).trans ?_
  rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hz]
  exact le_trans (Nat.mul_le_mul hc hn) (pow_succ' x d).ge

lemma num_cap {P : Finset ℕ} {x : ℕ} (hp : ∀ p ∈ P, p ≤ x^1701)
    {a b : HP} (ha : a ∈ P ×ˢ Icc 1 (x^1030)) (hb : b ∈ P ×ˢ Icc 1 (x^1030)) :
    num (a,b) ≤ 2 * x^2731 ∧ den (a,b) ≤ x^3402 := by
  have ha₁ := hp _ (mem_product.mp ha).1
  have hb₁ := hp _ (mem_product.mp hb).1
  have ha₂ := (mem_Icc.mp (mem_product.mp ha).2).2
  have hb₂ := (mem_Icc.mp (mem_product.mp hb).2).2
  constructor
  · have h₁ := Nat.mul_le_mul ha₂ hb₁
    have h₂ := Nat.mul_le_mul hb₂ ha₁
    rw [two_mul, show (2731 : ℕ) = 1030+1701 from rfl, pow_add]
    exact Nat.add_le_add h₁ h₂
  · rw [show (3402 : ℕ) = 1701+1701 from rfl, pow_add]
    exact Nat.mul_le_mul ha₁ hb₁

lemma diff_cap {P : Finset ℕ} {x : ℕ} (hx : 4 ≤ x) (hp : ∀ p ∈ P, p ≤ x^1701)
    (z : Quad HP) (hz : z ∈ quads (P ×ˢ Icc 1 (x^1030))) :
    (diff z).natAbs ≤ x^7000 := by
  have hx₀ : 0 < x := by omega
  rcases z with ⟨⟨a,b⟩,c,d⟩
  simp only [quads, mem_product] at hz
  have h₁ := num_cap hp (mem_product.mpr hz.1.1) (mem_product.mpr hz.1.2)
  have h₂ := num_cap hp (mem_product.mpr hz.2.1) (mem_product.mpr hz.2.2)
  have he := Int.natAbs_sub_le ((num (a,b) * den (c,d) : ℕ) : ℤ)
    ((num (c,d) * den (a,b) : ℕ) : ℤ)
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at he
  refine he.trans ((Nat.add_le_add (Nat.mul_le_mul h₁.1 h₂.2)
    (Nat.mul_le_mul h₂.1 h₁.2)).trans ?_)
  calc
    _ = 4 * x^6133 := by ring
    _ ≤ x * x^6133 := Nat.mul_le_mul_right _ hx
    _ = x^6134 := (pow_succ' _ _).symm
    _ ≤ x^7000 := Nat.pow_le_pow_right hx₀ (by decide)

lemma power_cap {P Q R K : Finset ℕ} {x : ℕ} (hx : 1 ≤ x)
    (hp : P.card ≤ x^1701) (hq : Q.card ≤ x^2001)
    (hr : R.card ≤ x^2301) (hk : K.card ≤ x^5001) :
    powerBudget K P Q R (x^1030) (x^5001) x ≤ (2 * (x : ℝ)^10959)^4 := by
  have hxr : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hp' : (P.card : ℝ) ≤ (x : ℝ)^1701 := by exact_mod_cast hp
  have hq' : (Q.card : ℝ) ≤ (x : ℝ)^2001 := by exact_mod_cast hq
  have hr' : (R.card : ℝ) ≤ (x : ℝ)^2301 := by exact_mod_cast hr
  have hk' : (K.card : ℝ) ≤ (x : ℝ)^5001 := by exact_mod_cast hk
  unfold powerBudget
  simp only [Nat.cast_pow]
  calc
    _ ≤ ((x : ℝ)^5001)^3 * (((x : ℝ)^2001*x^2301)^3*x^5001) *
        (x^5001 * (2 * (x^1701 * x^1030)^2 + x^1701 * (x^1030)^3) +
          (x^1701 * x^1030)^4 * x) := by gcongr
    _ = 2 * (x : ℝ)^43373 + (x : ℝ)^42702 + (x : ℝ)^43835 := by ring
    _ ≤ 2 * (x : ℝ)^43836 + (x : ℝ)^43836 + (x : ℝ)^43836 := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hxr (by decide)) (by norm_num))
        (pow_le_pow_right₀ hxr (by decide))) (pow_le_pow_right₀ hxr (by decide))
    _ = 4 * (x : ℝ)^43836 := by ring
    _ ≤ 16 * (x : ℝ)^43836 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end MvPairEight.RouteB
end
end

/-! ## routeB.Distribution -/
section
noncomputable section
open Finset Filter
open scoped Classical
namespace MvPairEight.RouteB

lemma truncation_cap {P Q R : Finset ℕ} {x T : ℕ} (A : ℕ) (hx : 1 ≤ x)
    (hp : P.card ≤ x^1701) (hq : Q.card ≤ x^2001)
    (hr : R.card ≤ x^2301) (ht : x^4000 ≤ T) :
    truncation P Q R (x^5001) x 256 T A (x^1030) ≤
      4 * (x : ℝ)^4303 * (A * (T : ℝ)^256) := by
  have hxr : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hxp : 0 < (x : ℝ) := zero_lt_one.trans_le hxr
  have hp' : (P.card : ℝ) ≤ (x : ℝ)^1701 := by exact_mod_cast hp
  have hq' : (Q.card : ℝ) ≤ (x : ℝ)^2001 := by exact_mod_cast hq
  have hr' : (R.card : ℝ) ≤ (x : ℝ)^2301 := by exact_mod_cast hr
  have ht' : (x : ℝ)^4000 ≤ T := by exact_mod_cast ht
  have h₁ : triples P Q R ≤ (x : ℝ)^6003 := by
    unfold triples
    rw [show (6003:ℕ) = 2001+(2301+1701) from rfl, pow_add, pow_add]
    exact mul_le_mul hq' (mul_le_mul hr' hp' (by positivity) (by positivity))
      (by positivity) (by positivity)
  have h₂ : losses P Q R ≤ 3*(x : ℝ)^4302 := by
    unfold losses
    calc
      _ ≤ (x : ℝ)^2001 * x^2301 + x^1701*x^2301 + x^2001*x^1701 := by gcongr
      _ = (x : ℝ)^4302 + x^4002 + x^3702 := by ring
      _ ≤ (x : ℝ)^4302 + x^4302 + x^4302 := add_le_add (add_le_add le_rfl (pow_le_pow_right₀ hxr (by decide)))
          (pow_le_pow_right₀ hxr (by decide))
      _ = _ := by ring
  have h₃ : (x : ℝ)^5001 / x^1030 = (x : ℝ)^3971 := by
    apply (div_eq_iff (pow_ne_zero _ hxp.ne')).mpr
    rw [← pow_add]
  have h₄ : (x : ℝ)^6003 * (x^5001 * (A * (x^3971)^256)) ≤
      x^4303 * (A * (T : ℝ)^256) := by
    calc
      _ = (x : ℝ)^3580 * (A * ((x : ℝ)^4000)^256) := by ring
      _ ≤ _ := by
        exact mul_le_mul (pow_le_pow_right₀ hxr (by decide))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht' 256) (by positivity))
          (by positivity) (by positivity)
  unfold truncation
  simp only [Nat.cast_pow, h₃]
  calc
    _ ≤ (x : ℝ)^6003 * (x^5001 * (A * (x^3971)^256)) +
          x * (3*x^4302) * (A * (T : ℝ)^256) := by gcongr
    _ ≤ (x : ℝ)^4303 * (A * (T : ℝ)^256) + x * (3*x^4302) * (A * (T : ℝ)^256) := add_le_add h₄ le_rfl
    _ = _ := by ring

/-- Explicit fourth-moment saving at the square-root boundary.
Here x may be 2^(k/10000), T is free above x^4000, and A may be 257*T. -/
theorem distribution_scale :
    ∀ᶠ x : ℕ in atTop, ∀ (P Q R K : Finset ℕ) (X T A : ℕ),
      (∀ p ∈ P, p.Prime ∧ 2*x^1030 < p ∧ p ≤ x^1701) →
      (∀ q ∈ Q, q.Prime ∧ q ≤ x^2001) →
      (∀ r ∈ R, r.Prime ∧ r ≤ x^2301) →
      Disjoint Q R →
      (∀ k ∈ K, X.Coprime (k+1) ∧ x^4999 ≤ k+1 ∧ k+1 ≤ x^5001) →
      x^4000 ≤ T → 0 < A →
      (∑ k ∈ K, error P Q R X 256 T A (k+1)) ≤
        8 * (x : ℝ)^5960 * (A * (T : ℝ)^256) := by
  filter_upwards [eventually_ge_atTop 4, tau_small 7000] with x hx htau
  intro P Q R K X T A hp hq hr hqr hK ht ha
  have hx₀ : 0 < x := by omega
  have hx₁ : 1 < x := by omega
  have hxr : 1 ≤ (x : ℝ) := by exact_mod_cast hx₀
  have hke : K.card ≤ x^5001 := by
    have hsub : K ⊆ range (x^5001) := fun k hk => mem_range.mpr (hK k hk).2.2
    exact (card_le_card hsub).trans_eq (card_range _)
  have card (F : Finset ℕ) (Y : ℕ) (h : ∀ p ∈ F, p.Prime ∧ p ≤ Y) : F.card ≤ Y := by
    have hsub : F ⊆ Icc 1 Y := fun p hp => mem_Icc.mpr ⟨(h _ hp).1.pos,(h _ hp).2⟩
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hsub
  have hpc := card P _ (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩)
  have hqc := card Q _ hq
  have hrc := card R _ hr
  have hm (k : ℕ) (hk : k ∈ K) : 2*x^1030 < k+1 := by
    calc
      _ ≤ x*x^1030 := Nat.mul_le_mul_right _ (by omega)
      _ = x^1031 := (pow_succ' _ _).symm
      _ < x^4999 := Nat.pow_lt_pow_right hx₁ (by decide)
      _ ≤ _ := (hK k hk).2.1
  have hu (k : ℕ) (hk : k ∈ K) (q : ℕ) (h : q ∈ Q) (r : ℕ) (h' : r ∈ R) :
      q*r < k+1 := by
    calc
      _ ≤ x^2001 * x^2301 := Nat.mul_le_mul (hq q h).2 (hr r h').2
      _ = x^4302 := (pow_add _ _ _).symm
      _ < x^4999 := Nat.pow_lt_pow_right hx₁ (by decide)
      _ ≤ _ := (hK k hk).2.1
  have hD (z) (hz : z ∈ quads (P ×ˢ Icc 1 (x^1030))) :
      (diff z).natAbs.divisors.card ≤ x :=
    htau _ (diff_cap hx (fun p h => (hp p h).2.2) z hz)
  have hd (k : ℕ) (hk : k ∈ K) : (k+1).divisors.card ≤ x :=
    htau _ ((hK k hk).2.2.trans (Nat.pow_le_pow_right hx₀ (by decide)))
  have hf := distribution_finite (P:=P) (Q:=Q) (R:=R) (fun q h => (hq q h).1)
    (fun r h => (hr r h).1) hqr X 256 T A (x^1030) (x^4999) (x^5001) x K
    (2*(x : ℝ)^10959) ((pow_pos hx₀ _).trans_le ht) ha (pow_pos hx₀ _)
    (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) (fun k h => (hK k h).1)
    hm (fun k h => (hK k h).2.1) (fun k h => (hK k h).2.2) hu hD hd
    (by positivity) (power_cap hx₀ hpc hqc hrc hke)
  have hl := truncation_cap A hx₀ hpc hqc hrc ht
  have hk' : (K.card : ℝ) ≤ (x : ℝ)^5001 := by exact_mod_cast hke
  have ht₀ : 0 ≤ truncation P Q R (x^5001) x 256 T A (x^1030) := by
    unfold truncation triples losses
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < ((x^4999 : ℕ) : ℝ) by positivity)
  refine hf.trans ?_
  rw [Nat.cast_pow]
  calc
    _ ≤ 2 * (A * (T : ℝ)^256) * (2 * (x : ℝ)^10959) +
        x^5001 * (4*x^4303 * (A * (T : ℝ)^256)) := add_le_add le_rfl (mul_le_mul hk' hl ht₀ (by positivity))
    _ = 4 * (x : ℝ)^10959 * (A * (T : ℝ)^256) +
        4*x^9304 * (A * (T : ℝ)^256) := by ring
    _ ≤ 4 * (x : ℝ)^10959 * (A * (T : ℝ)^256) +
        4*x^10959 * (A * (T : ℝ)^256) := add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hxr (by decide)) (by norm_num)) (by positivity))
    _ = _ := by ring

end MvPairEight.RouteB
end
end

/-! ## routeB.Endpoint -/
section
noncomputable section
open Finset Filter
open scoped Classical
namespace MvPairEight.RouteB

def base (k : ℕ) : ℕ := 2^(k/10000)
def len (k : ℕ) : ℕ := 2^(2*k/5+1)

set_option maxRecDepth 5000 in
lemma base_pos (k : ℕ) : 0 < base k := pow_pos (by decide) _
set_option maxRecDepth 5000 in
lemma len_pos (k : ℕ) : 0 < len k := pow_pos (by decide) _

set_option maxRecDepth 5000 in
lemma base_tendsto : Tendsto base atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (10000*n)] with k hk
  exact le_trans (show n ≤ k/10000 by omega) (Nat.lt_two_pow_self.le)

set_option maxRecDepth 5000 in
lemma len_min (k : ℕ) : base k ^ 4000 ≤ len k := by
  unfold base len
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxRecDepth 5000 in
lemma base_upper {b k p : ℕ} (hp : p ∈ P (2^k) b)
    (hs : 100 + k*b ≤ k/10000 * (100*b+1) * 100) :
    p ≤ base k ^ (100*b+1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
  refine (mem_filter.mp hp).2.2.2.trans ?_
  unfold base
  rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

set_option maxRecDepth 5000 in
lemma base_lower {b k p : ℕ} (hp : p ∈ P (2^k) b) :
    base k ^ (100*b) < p := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 100 ≠ 0)).mp
  refine lt_of_le_of_lt ?_ (mem_filter.mp hp).2.2.1
  unfold base
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : (k/10000)*10000 ≤ k := Nat.div_mul_le_self k _
  nlinarith [Nat.mul_le_mul_right b h₁]

set_option maxRecDepth 5000 in
lemma base_bands (k : ℕ) (hk : 30000000 ≤ k) :
    (∀ p ∈ P (2^k) 17, p.Prime ∧ 2 * base k ^ 1030 < p ∧ p ≤ base k ^ 1701) ∧
    (∀ q ∈ P (2^k) 20, q.Prime ∧ q ≤ base k ^ 2001) ∧
    (∀ r ∈ P (2^k) 23, r.Prime ∧ r ≤ base k ^ 2301) ∧
    Disjoint (P (2^k) 20) (P (2^k) 23) := by
  have hb : 2 ≤ base k := by
    unfold base
    exact le_trans (show 2 ≤ k/10000 by omega) Nat.lt_two_pow_self.le
  have h₀ := base_pos k
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    refine ⟨(mem_filter.mp hp).2.1, ?_, base_upper hp (by omega)⟩
    refine lt_of_le_of_lt ?_ (base_lower hp)
    exact (Nat.mul_le_mul_right _ hb).trans
      ((pow_succ' _ _).ge.trans (Nat.pow_le_pow_right h₀ (by decide)))
  · exact fun q hq => ⟨(mem_filter.mp hq).2.1, base_upper hq (by omega)⟩
  · exact fun r hr => ⟨(mem_filter.mp hr).2.1, base_upper hr (by omega)⟩
  · apply disjoint_left.mpr
    intro a ha hb'
    exact (base_lower hb').not_ge ((base_upper ha (by omega)).trans
      (Nat.pow_le_pow_right h₀ (by decide)))

def dyadicMass (k j m : ℕ) : ℝ :=
  tripleMass (P (2^k) 17) (P (2^k) 20) (P (2^k) 23) (2^(k-j)) m
    256 (len k) (257 * len k) / (len k : ℝ)^256

def modelMass (k m : ℕ) : ℝ :=
  triples (P (2^k) 17) (P (2^k) 20) (P (2^k) 23) * (257 * (len k : ℝ)) / (m : ℝ)

set_option maxRecDepth 5000 in
lemma err_scaled (k j m : ℕ) :
    (len k : ℝ)^256 * |dyadicMass k j m - modelMass k m| =
    error (P (2^k) 17) (P (2^k) 20) (P (2^k) 23) (2^(k-j)) 256
      (len k) (257 * len k) m := by
  have h₀ : (0 : ℝ) < len k := by exact_mod_cast len_pos k
  have ht : (len k : ℝ)^256 ≠ 0 := by positivity
  rw [dyadicMass, modelMass, error]
  have he (y : ℝ) : (len k : ℝ)^256 * |y| = |(len k : ℝ)^256 * y| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (len k : ℝ)^256 by positivity)]
  rw [he, mul_sub, mul_div_cancel₀ _ ht]
  apply congrArg (abs : ℝ → ℝ)
  apply congrArg (fun z : ℝ => tripleMass (P (2^k) 17) (P (2^k) 20) (P (2^k) 23)
      (2^(k-j)) m 256 (len k) (257 * len k) - z)
  push_cast
  ring

/- Weighted equidistribution for exactly the three prime bands in MV08 and MV09.
The normalization uses len(k)^256. For every t in J the weight of t is one.
j selects the center 2^(k-j) after removing the power of two from the modulus. -/
set_option maxRecDepth 5000 in
theorem distribution_dyadic :
    ∀ᶠ k : ℕ in atTop, ∀ (j : ℕ) (S : Finset ℕ),
      (∀ m ∈ S, Odd m ∧ base k ^ 4999 ≤ m ∧ m ≤ base k ^ 5001) →
      (∑ m ∈ S, |dyadicMass k j m - modelMass k m|) ≤
        2056 * (base k : ℝ)^5960 * len k := by
  filter_upwards [base_tendsto.eventually distribution_scale, eventually_ge_atTop 30000000]
    with k h hk
  intro j S hS
  let K := S.image (fun m => m-1)
  have hpos (m : ℕ) (hm : m ∈ S) : 0 < m :=
    (pow_pos (base_pos k) _).trans_le (hS m hm).2.1
  have hK (u : ℕ) (hu : u ∈ K) : (2^(k-j)).Coprime (u+1) ∧
      base k ^ 4999 ≤ u+1 ∧ u+1 ≤ base k ^ 5001 := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    rw [Nat.sub_add_cancel (hpos m hm)]
    exact ⟨(Nat.coprime_two_left.mpr (hS m hm).1).pow_left _,(hS m hm).2⟩
  have hinj : Set.InjOn (fun m => m-1) ↑S := by
    intro a ha b hb he
    have := hpos a ha
    have := hpos b hb
    dsimp only at he
    omega
  obtain ⟨hp,hq,hr,hqr⟩ := base_bands k hk
  have hh := h _ _ _ K (2^(k-j)) (len k) (257*len k) hp hq hr hqr hK (len_min k)
    (Nat.mul_pos (by decide) (len_pos k))
  have h₀ : (0 : ℝ) < len k := by exact_mod_cast len_pos k
  have hpow : 0 < (len k : ℝ)^256 := by positivity
  apply (mul_le_mul_iff_right₀ hpow).mp
  rw [mul_sum]
  simp_rw [err_scaled]
  unfold K at hh
  rw [sum_image hinj] at hh
  refine le_trans ?_ (le_trans hh ?_)
  · apply le_of_eq
    apply sum_congr rfl
    intro m hm
    rw [Nat.sub_add_cancel (hpos m hm)]
  · apply le_of_eq
    push_cast
    ring

end MvPairEight.RouteB
end
end

/-! ## routeB.Even -/
section
noncomputable section
open Finset Filter ArithmeticFunction
open scoped Classical
namespace MvPairEight.RouteB

def evenAt (X n : ℕ) : ℝ :=
  ∑ e ∈ (Icc 1 (cut X 4)).filter Even, vm e *
    ∑ a ∈ (Icc 1 (cut X 4)).filter (fun a => Mid.level X < a*e ∧ a*e ∣ n), mu a

def evenRow (X d : ℕ) : ℝ := ∑ t ∈ J X d, L t * evenAt X (X-d*t)

private lemma even_level : ∀ᶠ k : ℕ in atTop,
    cut (2^k) 4 * 2^(k/8) ≤ Mid.level (2^k) := by
  have tend : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [tend.eventually (Mid.scales 16 (by norm_num : (0:ℝ)<1/8)),
      eventually_ge_atTop 1] with k hlog hk
  let X := (2:ℕ)^k
  let c := cut X 4
  have hX : 1 < X := one_lt_pow₀ (by decide) (show 0 < k from hk).ne'
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hc := (cut_bounds (j:=4) hX.le).2
  have h₁ : (c * 2^(k/8))^8 ≤ X^3 := by
    rw [mul_pow, ← pow_mul, show (8:ℕ)=4*2 from rfl, pow_mul]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hc 2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show k/8*(4*2) ≤ k by omega))).trans_eq
        (pow_succ X 2).symm
  have h₂ : ((c * 2^(k/8) : ℕ) : ℝ) ≤ (X : ℝ)^(3/8:ℝ) := by
    apply le_of_pow_le_pow_left₀ (show (8:ℕ) ≠ 0 by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hx.le, show (3/8:ℝ) * ((8:ℕ):ℝ) = 3 by norm_num,
      Real.rpow_ofNat]
    exact_mod_cast h₁
  change c * 2^(k/8) ≤ ⌊(X:ℝ)^(1/2:ℝ) * (Real.log X)^(-16:ℝ)⌋₊
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv]
  refine Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)
  exact le_trans (mul_le_mul h₂ hlog (by positivity) (by positivity))
    (by rw [← Real.rpow_add hx]; norm_num)

private lemma even_zero {X n Y : ℕ} (hlo : cut X 4 * 2^Y ≤ Mid.level X)
    (hn : ¬2^Y ∣ n) : evenAt X n = 0 := by
  unfold evenAt
  apply sum_eq_zero
  intro e he
  by_cases hv : vm e = 0
  · rw [hv,zero_mul]
  obtain ⟨p,b,hp,_,hb⟩ := (isPrimePow_nat_iff e).mp (vonMangoldt_ne_zero_iff.mp hv)
  have he2 : 2 ∣ e := even_iff_two_dvd.mp (mem_filter.mp he).2
  have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow (hb.symm ▸ he2))
  subst p
  rw [← hb]
  suffices h : ((Icc 1 (cut X 4)).filter
      (fun a => Mid.level X < a*2^b ∧ a*2^b ∣ n)) = ∅ by rw [h,sum_empty,mul_zero]
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨ha,hl,hd⟩ := mem_filter.mp ha
  have hle : Y ≤ b := by
    by_contra! h
    have h' := Nat.mul_le_mul (mem_Icc.mp ha).2
      (Nat.pow_le_pow_right (by decide : 0 < 2) h.le)
    exact hl.not_ge (h'.trans hlo)
  exact hn ((Nat.pow_dvd_pow 2 hle).trans ((Nat.dvd_mul_left _ _).trans hd))

private lemma even_bound_point {X n : ℕ} (hn : 0 < n) (hX : n ≤ X) :
    |evenAt X n| ≤ (n.divisors.card : ℝ) * (Real.log X * n.divisors.card) := by
  let F := (Icc 1 (cut X 4)).filter Even
  let S (e : ℕ) := (Icc 1 (cut X 4)).filter (fun a => Mid.level X < a*e ∧ a*e ∣ n)
  let f (e : ℕ) := vm e * ∑ a ∈ S e, mu a
  have hs (e : ℕ) : S e ⊆ n.divisors := fun a ha =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_mul_right _ _).trans (mem_filter.mp ha).2.2, hn.ne'⟩
  have he : evenAt X n = ∑ e ∈ F.filter (fun e => e ∣ n), f e := by
    symm
    apply sum_filter_of_ne
    intro e _ h
    by_contra hne
    have hem : S e = ∅ := eq_empty_of_forall_notMem (fun a ha =>
      hne ((Nat.dvd_mul_left _ _).trans (mem_filter.mp ha).2.2))
    exact h (by simp [f,hem])
  rw [he]
  have hu : F.filter (fun e => e ∣ n) ⊆ n.divisors :=
    fun e he => Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2, hn.ne'⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ F.filter (fun e => e ∣ n), Real.log X * (n.divisors.card : ℝ) := by
      apply sum_le_sum
      intro e he
      have he0 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp he).1).1).1
      have heX := (Nat.le_of_dvd hn (mem_filter.mp he).2).trans hX
      rw [show f e = _ from rfl]
      unfold f
      rw [abs_mul,vm,abs_of_nonneg vonMangoldt_nonneg]
      apply mul_le_mul (vonMangoldt_le_log.trans (Real.log_le_log
        (by exact_mod_cast he0) (Nat.cast_le.mpr heX))) _ (abs_nonneg _) (Real.log_natCast_nonneg _)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact (sum_le_sum (s := S e) (fun a _ => (show |mu a| ≤ 1 from
        MvPairEight.Basic05.abs_muR_le_one a))).trans (by simpa using card_le_card (hs e))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu))
        (mul_nonneg (Real.log_natCast_nonneg X) (Nat.cast_nonneg _))


private lemma even_cost : ∀ᶠ k : ℕ in atTop,
    ∀ n : ℕ, 0 < n → n ≤ 2^k → |evenAt (2^k) n| ≤ ((2^(k/8) : ℕ) : ℝ) := by
  have tend : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have tg : Tendsto (fun k : ℕ => (2:ℕ)^(k/32)) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (32*n)] with k hk
    exact le_trans (show n ≤ k/32 by omega) Nat.lt_two_pow_self.le
  filter_upwards [tg.eventually (tau_small 64),eventually_ge_atTop 64,
      tend.eventually (Mid.scales 1 (by norm_num : (0:ℝ)<1/64))] with k ht hk hlog
  intro n hn hX
  let z : ℕ := 2^(k/32)
  have hz : 2^k ≤ z^64 := by
    unfold z
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hτ : (n.divisors.card : ℝ) ≤ z := by exact_mod_cast ht n (hX.trans hz)
  have hl : Real.log ((2^k : ℕ) : ℝ) ≤ z := by
    rw [Real.rpow_one] at hlog
    refine hlog.trans ?_
    apply le_of_pow_le_pow_left₀ (show (64:ℕ) ≠ 0 by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),show (1/64:ℝ)*((64:ℕ):ℝ)=1 by norm_num,
      Real.rpow_one]
    exact_mod_cast hz
  refine (even_bound_point hn hX).trans ?_
  have hln := Real.log_natCast_nonneg (2^k)
  calc
    _ ≤ (z : ℝ) * (z * (z : ℝ)) := by gcongr
    _ = (z : ℝ)^3 := by ring
    _ ≤ _ := by
      exact_mod_cast (show z^3 ≤ 2^(k/8) by
        unfold z
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega))

private lemma sub_count (X d B : ℕ) (hd : 0 < d) (hb : 0 < B) :
    ((J X d).filter (fun t => B ∣ t)).card ≤ X / (d*B) := by
  have hsub : Set.MapsTo (fun t => t/B) ↑((J X d).filter (fun t => B ∣ t)) ↑(Icc 1 (X/(d*B))) := by
    intro t ht
    obtain ⟨ht,hdv⟩ := mem_filter.mp ht
    obtain ⟨ht,_,hh⟩ := mem_filter.mp ht
    apply mem_Icc.mpr
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp ht).1 hdv) hb
    · rw [Nat.le_div_iff_mul_le (Nat.mul_pos hd hb), mul_comm, mul_assoc, Nat.mul_div_cancel' hdv]
      omega
  have hinj : Set.InjOn (fun t => t/B) ↑((J X d).filter (fun t => B ∣ t)) := by
    intro a ha b hb' he
    exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
      ((congrArg (fun u => u*B) he).trans (Nat.div_mul_cancel (mem_filter.mp hb').2))
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card_of_injOn _ hsub hinj

theorem evenRow_bound : ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 0 < d → Odd d →
    (d : ℝ)*|evenRow (2^k) d| ≤ ((2^k : ℕ) : ℝ) := by
  filter_upwards [even_level,even_cost] with k hlevel hc
  intro d hd ho
  let X : ℕ := 2^k
  let B : ℕ := 2^(k/8)
  have hp : 0 < X := pow_pos (by decide) _
  have hb : 0 < B := pow_pos (by decide) _
  let S := (J X d).filter (fun t => B ∣ t)
  have hpos (t : ℕ) (ht : t ∈ J X d) : 0 < X - d*t := by
    have := (mem_filter.mp ht).2.2
    omega
  have he : evenRow X d = ∑ t ∈ S, L t * evenAt X (X-d*t) := by
    symm
    apply sum_filter_of_ne
    intro t ht hf
    have hn : B ∣ X-d*t := by
      by_contra h
      exact hf (by rw [even_zero hlevel h,mul_zero])
    have hx : B ∣ X := pow_dvd_pow 2 (by omega : k/8 ≤ k)
    have hv := Nat.dvd_sub hx hn
    rw [Nat.sub_sub_self (by have := hpos t ht; omega : d*t ≤ X)] at hv
    exact ((Nat.coprime_two_left.mpr ho).pow_left _).dvd_of_dvd_mul_left hv
  change (d : ℝ)*|evenRow X d| ≤ X
  rw [he]
  refine mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity) |>.trans ?_
  calc
    _ ≤ (d : ℝ) * ∑ _t ∈ S, (B : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro t ht
      rw [abs_mul, L, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hc _ (hpos t (mem_filter.mp ht).1) (Nat.sub_le _ _)
    _ ≤ X := by
      rw [sum_const, nsmul_eq_mul]
      have hn := (Nat.le_div_iff_mul_le (Nat.mul_pos hd hb)).mp (sub_count X d B hd hb)
      rw [mul_comm, mul_assoc, mul_comm B _] at hn
      exact_mod_cast hn


end MvPairEight.RouteB
end
end

/-! ## routeB.Samples -/
section
noncomputable section
open Finset Filter
open scoped Classical
namespace MvPairEight.RouteB


abbrev Sample (k : ℕ) := ℕ × ℕ × ℕ × (Fin 256 → Fin (len k)) × ℕ

def samples (k : ℕ) : Finset (Sample k) :=
  P (2^k) 17 ×ˢ P (2^k) 20 ×ˢ P (2^k) 23 ×ˢ univ ×ˢ range (257 * len k)

def sampleW (k : ℕ) (_x : Sample k) : ℝ := 1 / (len k : ℝ)^256

def sampleY (k j : ℕ) (x : Sample k) : ℕ :=
  let d := x.1 * x.2.1 * x.2.2.1
  let a := x.2.2.2.2
  let b := x.2.2.2.1
  ((2^(k-j) : ℤ) - (d : ℤ) * ((a : ℤ) - ∑ i, ((b i).val : ℤ))).natAbs

def rawValue (k j d u : ℕ) := ((2^(k-j) : ℤ) - d*(u:ℤ)).natAbs

def mainMass (k : ℕ) : ℝ :=
  triples (P (2^k) 17) (P (2^k) 20) (P (2^k) 23) * (257 * (len k : ℝ))

set_option maxRecDepth 5000 in
theorem sample_main (k m : ℕ) : modelMass k m = mainMass k / m := rfl

set_option maxRecDepth 5000 in
theorem sample_nonneg (k : ℕ) : ∀ x ∈ samples k, 0 ≤ sampleW k x := by
  intro x _
  unfold sampleW
  positivity

set_option maxRecDepth 5000 in
theorem main_nonneg (k : ℕ) : 0 ≤ mainMass k := by
  unfold mainMass triples
  positivity

set_option maxRecDepth 5000 in
theorem sample_eq (k j m : ℕ) :
    ModelTransfer.sampleMass (samples k) (sampleW k) (sampleY k j) m = dyadicMass k j m := by
  have hd (n : ℤ) : m ∣ n.natAbs ↔ (m : ℤ) ∣ n := by
    simpa only [Int.natAbs_natCast] using
      (Int.natAbs_dvd_natAbs (a := (m:ℤ)) (b := n))
  unfold ModelTransfer.sampleMass dyadicMass tripleMass weightedDvd kernel
  rw [sum_filter]
  unfold samples
  simp only [sum_product, sampleW, sampleY, Finset.sum_div, hd, Nat.cast_pow,
    Nat.cast_ofNat]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  split <;> simp

set_option maxRecDepth 5000 in
theorem sample_majorant (k j : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    total (2^k) (fun p q r => ∑ u ∈ Icc 1 (len k), f (rawValue k j (p*q*r) u)) ≤
      ∑ x ∈ samples k, sampleW k x * f (sampleY k j x) := by
  unfold total samples
  simp only [sum_product]
  refine sum_le_sum fun p _ => sum_le_sum fun q _ => sum_le_sum fun r _ => ?_
  let g (t : ℤ) := f (((2^(k-j):ℤ) - (↑(p*q*r : ℕ):ℤ)*t).natAbs)
  have hl : (0 : ℝ) < len k := by exact_mod_cast len_pos k
  have h := kernel_major (l:=256) (T:=len k) (A:=257 * len k) (by decide)
    le_rfl g (fun t => hf _)
  apply le_trans (b := kernel 256 (len k) (257 * len k) g / (len k : ℝ)^256)
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact h
  · apply le_of_eq
    unfold kernel
    simp only [sampleW, sampleY, g, div_eq_inv_mul, mul_one, mul_sum]

set_option maxRecDepth 5000 in
theorem sample_total (k : ℕ) :
    (∑ x ∈ samples k, sampleW k x) = mainMass k := by
  have h₀ : (0:ℝ) < len k := by exact_mod_cast len_pos k
  unfold sampleW samples mainMass triples
  rw [sum_const,nsmul_eq_mul]
  simp only [card_product,card_range,card_univ,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  field_simp

set_option maxRecDepth 5000 in
theorem sample_error : ∀ᶠ k : ℕ in atTop, ∀ (j : ℕ) (S : Finset ℕ),
    (∀ m ∈ S, Odd m ∧ base k ^ 4999 ≤ m ∧ m ≤ base k ^ 5001) →
    (∑ m ∈ S, |ModelTransfer.sampleMass (samples k) (sampleW k) (sampleY k j) m -
      mainMass k / m|) ≤ 2056 * (base k : ℝ)^5960 * len k := by
  filter_upwards [distribution_dyadic] with k h
  intro j S hs
  simp_rw [sample_eq, ← sample_main]
  exact h j S hs

end MvPairEight.RouteB
end
end

/-! ## routeB.Compare -/
section
noncomputable section
open Finset Filter
open scoped Classical
namespace MvPairEight.RouteB

lemma row_len {k p q r : ℕ} (hp : p ∈ P (2^k) 17)
    (hq : q ∈ P (2^k) 20) (hr : r ∈ P (2^k) 23) :
    (p*q*r)*len k ≤ 16*(2^k) := by
  have h₁ := (mem_filter.mp hp).2.2.2
  have h₂ := (mem_filter.mp hq).2.2.2
  have h₃ := (mem_filter.mp hr).2.2.2
  have h₄ : len k ^ 100 ≤ 2^100 * ((2^k : ℕ)^40) := by
    unfold len
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.pow_le_pow_iff_left (show (100:ℕ) ≠ 0 by decide)).mp
  simp only [mul_pow]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) h₄).trans_eq ?_
  ring

lemma row_mass {k p q r : ℕ} (hp : p ∈ P (2^k) 17)
    (hq : q ∈ P (2^k) 20) (hr : r ∈ P (2^k) 23) :
    257 * (len k : ℝ) ≤ 5000 * ((2^k : ℕ) : ℝ) * (a p * a q * a r) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1.two_le
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.1.two_le
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast (mem_filter.mp hr).2.1.two_le
  have hd : (0 : ℝ) < (p - 1:ℝ)*(q-1:ℝ)*(r-1:ℝ) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hL : (p:ℝ)*q*r*len k ≤ 16*((2^k:ℕ):ℝ) := by exact_mod_cast row_len hp hq hr
  have hd' : (p - 1:ℝ)*(q-1:ℝ)*(r-1:ℝ) ≤ (p:ℝ)*q*r := by
    have hpn : (0 : ℝ) ≤ p-1 := by linarith
    have hqn : (0 : ℝ) ≤ q-1 := by linarith
    have hrn : (0 : ℝ) ≤ r-1 := by linarith
    gcongr <;> linarith
  unfold a
  rw [div_mul_div_comm,div_mul_div_comm,one_mul,one_mul, ← mul_div_assoc, mul_one]
  apply (le_div_iff₀ hd).mpr
  calc
    _ = 257 * (((p - 1:ℝ)*(q-1:ℝ)*(r-1:ℝ)) * len k) := by ring
    _ ≤ 257 * (16*((2^k:ℕ):ℝ)) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg _)).trans hL) (by norm_num)
    _ ≤ _ := by linarith [show 0 ≤ ((2^k:ℕ):ℝ) by positivity]

theorem main_bound (k : ℕ) :
    mainMass k ≤ 5000 * ((2^k:ℕ):ℝ) * H (2^k) := by
  let X := (2:ℕ)^k
  have he : mainMass k = total X (fun _ _ _ => 257 * (len k : ℝ)) := by
    simp only [mainMass, triples, total, sum_const, nsmul_eq_mul,X]
    ring
  rw [he, H,h,h,h]
  unfold total
  rw [sum_mul_sum]
  simp only [sum_mul]
  simp only [mul_sum]
  exact sum_le_sum (fun p hp => sum_le_sum (fun q hq => sum_le_sum
    (fun r hr => row_mass hp hq hr)))

end MvPairEight.RouteB
end
end

/-! ## routeB.Absorb -/
section
noncomputable section
open Finset Filter
open scoped Classical
namespace MvPairEight.RouteB


set_option maxRecDepth 5000 in
lemma base_bounds {k : ℕ} (hk : 50000000 ≤ k) :
    base k ^ 10000 ≤ 2^k ∧ 2^k ≤ base k ^ 20000 ∧ len k ≤ base k ^ 4001 := by
  unfold base len
  simp only [← pow_mul]
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (by decide) (by omega), Nat.pow_le_pow_right (by decide) (by omega)⟩

set_option maxRecDepth 5000 in
private theorem absorb_aux {x X h T ε W : ℝ} {n : ℕ}
    (hx : 1 ≤ x) (Xp : 0 < X) (hxX : x^10000 ≤ X) (hε : 0 < ε)
    (hmin : 3*2056*64/ε ≤ x) (hl : 0 < Real.log X) (hln : Real.log X ^ 4 ≤ x)
    (hh : 0 ≤ Real.log h) (hhX : Real.log h ≤ Real.log X)
    (ht : 0 ≤ T) (ht' : T ≤ x^4001) (hn : (4:ℝ)^n ≤ x^2)
    (hw : 1/64 ≤ Real.log X ^ 3 * W) :
    3 * (4:ℝ)^n * Real.log h * x^2 * (2056 * x^5960 * T) ≤ ε * X * W := by
  have xp : 0 < x := zero_lt_one.trans_le hx
  have he : 3*2056 ≤ ε/64 * x := by
    linarith only [(div_le_iff₀ hε).mp hmin]
  apply (mul_le_mul_iff_right₀ (pow_pos hl 3)).mp
  calc
    _ ≤ Real.log X ^ 3 * (3 * x^2 * Real.log X * x^2 * (2056 * x^5960 * x^4001)) := by
      gcongr
    _ = (3*2056) * Real.log X ^ 4 * x^9965 := by ring
    _ ≤ (ε/64*x) * x * x^9965 := by gcongr
    _ = ε/64 * x^9967 := by ring
    _ ≤ ε/64 * X := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hx (by decide : (9967:ℕ) ≤ 10000)).trans hxX) (by positivity)
    _ = ε * X * (1/64) := by ring
    _ ≤ ε * X * (Real.log X ^ 3 * W) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

set_option maxRecDepth 5000 in
theorem error_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n ≤ k/10000 →
      let X : ℕ := 2^k
      let h := cut X 4
      let x := base k
      3 * (4:ℝ)^n * Real.log h * (x:ℝ)^2 * (2056 * (x:ℝ)^5960 * len k) ≤
        ε * (X:ℝ) * H X := by
  have tend : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have tr : Tendsto (fun k => (base k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp base_tendsto
  filter_upwards [eventually_ge_atTop 50000000, tend.eventually Mid.H_lower,
    tr.eventually_ge_atTop (3*2056*64/ε),
    tend.eventually (Mid.scales 4 (by norm_num : (0:ℝ)<1/20000))] with k hk hH he hs
  intro n hn
  let X := (2:ℕ)^k
  let x := base k
  have hX : 1 < X := one_lt_pow₀ (by decide) (by omega)
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast base_pos k
  have hc := cut_bounds (j:=4) hX.le
  have hcX : cut X 4 ≤ X := le_trans
    ((pow_one (cut X 4)).symm.trans_le (Nat.pow_le_pow_right hc.1 (by decide : 1 ≤ 4))) hc.2
  obtain ⟨hxX,hXx,ht⟩ := base_bounds hk
  have hlog : Real.log (X : ℝ)^4 ≤ x := by
    rw [Real.rpow_ofNat] at hs
    refine hs.trans ?_
    apply le_of_pow_le_pow_left₀ (show (20000:ℕ) ≠ 0 by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),
      show (1/20000:ℝ)*((20000:ℕ):ℝ)=1 by norm_num, Real.rpow_one]
    exact_mod_cast hXx
  have hn' : (4:ℝ)^n ≤ (x:ℝ)^2 := by
    have hn₀ : (4:ℕ)^n ≤ x^2 := by
      unfold x base
      rw [show (4:ℕ)=2^2 by decide, ← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hn₀
  exact absorb_aux hx (show (0:ℝ) < X by exact_mod_cast (show 0 < X by omega)) (show (x:ℝ)^10000 ≤ X by exact_mod_cast hxX) hε he
    (Real.log_pos (by exact_mod_cast hX)) hlog (Real.log_natCast_nonneg (cut X 4))
    (Real.log_le_log (by exact_mod_cast hc.1) (Nat.cast_le.mpr hcX)) (Nat.cast_nonneg _)
    (by exact_mod_cast ht) hn' hH.2

end MvPairEight.RouteB
end
end
