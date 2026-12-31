import Conjectures.TriangleLogSaving.Fb13.Gaps

/- Rational representatives and counting adapted under Apache-2.0 from
   goldbach-proofs Fb13/PrimeFourier, revision 3ce03507647e. We make the
   nearest point selection on intervals of half the original grid size. -/
noncomputable section
namespace GIB.Arc
open Finset FB
open scoped Classical

private theorem rational_view (r : ℚ) :
    ∃ p : Frac, p.1 = r.den ∧ p.2 ∈ units p.1 ∧ (r:ℝ) = freq p + ⌊r⌋ := by
  let s := Int.fract r
  have hs : 0 ≤ s.num := Rat.num_nonneg.mpr (Int.fract_nonneg r)
  have hlt : s.num < s.den := Rat.num_lt_denom_iff.mpr (Int.fract_lt_one r)
  have hlt' : s.num.natAbs < s.den := by omega
  refine ⟨⟨s.den,s.num.natAbs⟩, Rat.den_intFract r,
    mem_filter.mpr ⟨mem_range.mpr hlt', s.reduced⟩, ?_⟩
  have he : (s:ℝ) + (⌊r⌋:ℝ) = r := by
    exact_mod_cast Int.fract_add_floor r
  have hn : (s.num.natAbs:ℝ) = s.num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hs]
  change (r:ℝ) = (s.num.natAbs:ℝ)/s.den + (⌊r⌋:ℝ)
  rw [hn, ← Rat.cast_def, he]

theorem packet_count (h : ℕ) : (packet h).card ≤ h^2 := by
  rw [packet, card_sigma]
  calc
    _ ≤ ∑ _q ∈ Icc 1 h, h := by
      refine sum_le_sum fun q hq => ?_
      exact (card_filter_le (range q) _).trans
        ((card_range q).le.trans (mem_Icc.mp hq).2)
    _ = h^2 := by simp [Nat.card_Icc, sq]

private theorem bound_den {k h : ℕ} (hk : 0 < k) (hkh : k*k ≤ h)
    {p : Frac} (hp : p ∈ packet k) :
    1 / (h:ℝ) ≤ 1 / ((p.1:ℝ)*k) := by
  obtain ⟨hq,hu⟩ := mem_Icc.mp (mem_sigma.mp hp).1
  have hpos : 0 < (p.1:ℝ)*k := by exact_mod_cast Nat.mul_pos hq hk
  exact one_div_le_one_div_of_le hpos
    (by exact_mod_cast (Nat.mul_le_mul_right k hu).trans hkh)

private theorem gap_shift {k h : ℕ} (hk : 0 < k) (hkh : k*k ≤ h)
    {p r : Frac} (hp : p ∈ packet k) (hr : r ∈ packet k) (hne : p ≠ r)
    (z w : ℤ) :
    1 / (h:ℝ) ≤ |freq p + z - (freq r + w)| := by
  have hhp : 0 < (h:ℝ) := by exact_mod_cast (Nat.mul_pos hk hk).trans_le hkh
  have hsq : (k:ℝ)^2 ≤ h := by rw [sq]; exact_mod_cast hkh
  have hs := gap k p hp r hr hne (w-z)
  rw [Int.cast_sub,show freq p - freq r - ((w:ℝ)-z) =
    freq p + z - (freq r + w) by ring] at hs
  rw [div_le_iff₀ hhp,mul_comm]
  exact hs.trans (mul_le_mul_of_nonneg_right hsq (abs_nonneg _))

private theorem close_all {l u b d : ℝ} (hlen : u-l ≤ d/2)
    (hb : ∃ v ∈ Set.Icc l u, |v-b| ≤ d/4) :
    ∀ t ∈ Set.Icc l u, |t-b| ≤ 3*d/4 := by
  obtain ⟨v,⟨hvl,hvu⟩,hv⟩ := hb
  rintro t ⟨htl,htu⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith only [h₁, hlen, htl, hvu],
    by linarith only [h₂, hlen, htu, hvl]⟩

/-- The chosen point captures the singular term throughout the interval.
    An interval far from every peak can use any Dirichlet approximant. -/
theorem select_arc {k h : ℕ} (hk : 0 < k) (hkh : k*k ≤ h)
    {l u : ℝ} (hlen : u-l ≤ (1/(h:ℝ))/2) :
    ∃ p ∈ packet k, ∃ z : ℤ,
    (∀ t ∈ Set.Icc l u, |t - (freq p + z)| ≤ 2/((p.1:ℝ)*k)) ∧
    ∀ t ∈ Set.Icc l u, ∀ r ∈ packet k, r ≠ p →
      ∀ w : ℤ, (1/(h:ℝ))/4 ≤ |t - freq r - w| := by
  have hd : 0 ≤ 1/(h:ℝ) := by positivity
  by_cases hn : ∃ p ∈ packet k, ∃ z : ℤ,
      ∃ v ∈ Set.Icc l u, |v - (freq p + z)| ≤ (1/(h:ℝ))/4
  · obtain ⟨p,hp,z,h⟩ := hn
    have near := close_all hlen h
    refine ⟨p,hp,z,?_,?_⟩
    · intro t ht
      have bd := bound_den hk hkh hp
      rw [show (2:ℝ) = 1+1 by norm_num,add_div]
      linarith only [near t ht, hd, bd]
    · intro t ht r hr ne w
      have hg := gap_shift hk hkh hp hr ne.symm z w
      have hu := hg.trans (abs_sub_le (freq p + z) t (freq r + w))
      rw [abs_sub_comm _ t] at hu
      rw [sub_sub]
      linarith only [near t ht, hu]
  obtain ⟨q,hq,hkq⟩ := Real.exists_rat_abs_sub_le_and_den_le l hk
  obtain ⟨p,hden,hm,he⟩ := rational_view q
  have hp : p ∈ packet k := mem_sigma.mpr ⟨mem_Icc.mpr
    ⟨by rw [hden]; exact q.den_pos, by rw [hden]; exact hkq⟩, hm⟩
  refine ⟨p,hp,⌊q⌋,?_,?_⟩
  · intro t ht
    have bd := bound_den hk hkh hp
    have heq : |l - (freq p + (⌊q⌋:ℝ))| ≤ 1 / ((p.1:ℝ)*k) := by
      rw [← he, hden]
      have pos : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
      exact hq.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith only [pos]))
    have ht' : |t-l| ≤ (1/(h:ℝ))/2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (sub_le_sub_right ht.2 _).trans hlen
    refine (abs_sub_le t l _).trans ?_
    rw [show (2:ℝ) = 1+1 by norm_num,add_div]
    linarith only [hd, bd, heq, ht']
  · intro t ht r hr _ w
    rw [sub_sub]
    exact le_of_not_gt fun h => hn ⟨r,hr,w,t,ht,h.le⟩

end GIB.Arc
end
