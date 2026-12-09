import EisensteinSectorBoundary
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Prime values on the boundary of the Eisenstein sector

The height-four mixed split occurs in Knill, arXiv:1606.05958, §5.
The results below give simultaneous parameter bounds, a transfer from ternary
solutions, quantitative counting bounds and a finite local sieve.
-/

namespace EisensteinSector

/-! Excluding all small parameters on one arithmetic progression. -/

private def period (r : ℕ) : ℕ :=
  ∏ t ∈ Finset.range (r + 1), Q 1 t * Q 3 t

private theorem q_pos {k : ℕ} (hk : 0 < k) (t : ℕ) : 0 < Q k t := by
  unfold Q
  positivity

private theorem q_gt_one {k t : ℕ} (hk : 0 < k) (ht : 0 < t) : 1 < Q k t := by
  unfold Q
  have h₁ := Nat.mul_pos ht ht
  have h₂ := Nat.mul_pos hk hk
  omega

private theorem period_pos (r : ℕ) : 0 < period r :=
  Finset.prod_pos fun t _ => Nat.mul_pos (q_pos (by decide) t) (q_pos (by decide) t)

private theorem divides_period {i r : ℕ} (hi : i ≤ r) : Q 1 i ∣ period r ∧ Q 3 i ∣ period r := by
  have h := Finset.dvd_prod_of_mem (fun t => Q 1 t * Q 3 t)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩

private theorem not_prime_shift {k t s : ℕ} (hQ : 1 < Q k t)
    (hs : 0 < s) (hd : Q k t ∣ s) : ¬ (Q k (t + s)).Prime := by
  have he : Q k (t + s) = Q k t + s * (2 * t + s + k) := by unfold Q; ring
  have hd' : Q k t ∣ Q k (t + s) := by
    rw [he]
    exact dvd_add dvd_rfl (dvd_mul_of_dvd_left hd _)
  have hgt : Q k t < Q k (t + s) := by
    rw [he]
    have hmul : 0 < s * (2 * t + s + k) := by positivity
    omega
  intro hp
  rcases (Nat.dvd_prime hp).mp hd' with h | h <;> omega

/-- For every bound there is an infinite arithmetic progression of odd targets on which
every mixed prime-value representation uses two parameters strictly larger than the bound. -/
theorem progression_forces_large_parameters (B : ℕ) :
    ∃ r M : ℕ, 5 ≤ r ∧ r % 2 = 1 ∧ 0 < M ∧
      ∀ j x y : ℕ, x ∈ column 1 → y ∈ column 3 → x + y = r + 2 * (j+1) * M →
        B < x ∧ B < y := by
  let r := 2 * B + 5
  refine ⟨r, period r, by dsimp [r]; omega, by dsimp [r]; omega, period_pos r, ?_⟩
  intro j x y hx hy hxy
  have hr : B < r := by dsimp [r]; omega
  let s := 2 * (j+1) * period r
  have hpos : 0 < s := by dsimp [s]; have := period_pos r; positivity
  have hs : period r ∣ s := dvd_mul_left _ _
  change x + y = r + s at hxy
  constructor
  · by_contra! hsmall
    have ht : 0 < r - x := by omega
    have he : y = r - x + s := by omega
    have hd := ((divides_period (Nat.sub_le r x)).2).trans hs
    exact (not_prime_shift (q_gt_one (by decide) ht) hpos hd) (he ▸ hy.2)
  · by_contra! hsmall
    have ht : 0 < r - y := by omega
    have he : x = r - y + s := by omega
    have hd := ((divides_period (Nat.sub_le r y)).1).trans hs
    exact (not_prime_shift (q_gt_one (by decide) ht) hpos hd) (he ▸ hx.2)

/-- Under binary sector Goldbach, every target in the progression has a mixed
representation, and all such representations use large prime values in both columns. -/
theorem mixed_prime_values_of_binary (h : Binary) (B : ℕ) :
    ∃ r M : ℕ, 5 ≤ r ∧ r % 2 = 1 ∧ 0 < M ∧
      ∀ j : ℕ, (sum2 1 3 (r + 2 * (j+1) * M)) ∧
        ∀ x y : ℕ, x ∈ column 1 → y ∈ column 3 → x + y = r + 2 * (j+1) * M →
          B < x ∧ B < y := by
  obtain ⟨r,M,hr,hmod,hM,hlarge⟩ := progression_forces_large_parameters B
  refine ⟨r,M,hr,hmod,hM,fun j => ⟨?_,hlarge j⟩⟩
  apply mixed_basis_of_binary h _ (by omega)
  rw [Nat.mul_assoc]
  omega

theorem simultaneous_large_prime_values (h : Binary) (B : ℕ) :
    ∃ x y : ℕ, B < x ∧ B < y ∧ B < Q 1 x ∧ B < Q 3 y ∧ (Q 1 x).Prime ∧ (Q 3 y).Prime := by
  obtain ⟨r,M,_,_,_,hall⟩ := mixed_prime_values_of_binary h B
  obtain ⟨⟨x,y,hx,hy,hs⟩,hl⟩ := hall 0
  obtain ⟨hbx,hby⟩ := hl x y hx hy hs
  have hgrow (k t : ℕ) : t ≤ Q k t := by
    unfold Q
    have := Nat.le_mul_self t
    omega
  exact ⟨x,y,hbx,hby,hbx.trans_le (hgrow 1 x),hby.trans_le (hgrow 3 y),hx.2,hy.2⟩

theorem large_prime_values_of_ternary (h : Ternary) (B : ℕ) :
    ∃ x : ℕ, B < x ∧ (Q 1 x).Prime := by
  obtain ⟨x,y,z,hx,hy,hz,hs⟩ := triple_basis_of_ternary h (3*B+3) (by omega)
  have hc : B < x ∨ B < y ∨ B < z := by omega
  rcases hc with h | h | h
  · exact ⟨x,h,hx.2⟩
  · exact ⟨y,h,hy.2⟩
  · exact ⟨z,h,hz.2⟩

/-! Consecutive binary heights from a ternary solution. -/

private theorem col_one_one : 1 ∈ column 1 := ⟨by decide,by decide⟩
private theorem col_one_two : 2 ∈ column 1 := ⟨by decide,by decide⟩
private theorem col_three_one : 1 ∈ column 3 := ⟨by decide,by decide⟩
private theorem col_three_two : 2 ∈ column 3 := ⟨by decide,by decide⟩

private theorem next_from_first {x : ℕ} (hx : x ∈ column 1) :
    two 4 (x+1 : ℕ) ∧ two 4 (x+2 : ℕ) :=
  ⟨(binary_four _).mpr (Or.inl ⟨x,1,hx,col_three_one,rfl⟩),
    (binary_four _).mpr (Or.inl ⟨x,2,hx,col_three_two,rfl⟩)⟩

private theorem next_from_third {y : ℕ} (hy : y ∈ column 3) :
    two 4 (y+1 : ℕ) ∧ two 4 (y+2 : ℕ) :=
  ⟨(binary_four _).mpr (Or.inl ⟨1,y,col_one_one,hy,by omega⟩),
    (binary_four _).mpr (Or.inl ⟨2,y,col_one_two,hy,by omega⟩)⟩

/-- Each ternary solution at height three gives two consecutive binary targets
at height four. Both lie between `ceil(b/3)+1` and the original target height `b`. -/
theorem ternary_three_gives_consecutive_binary_four {b : ℕ} (h : three 3 b) :
    ∃ t : ℕ, b ≤ 3*t ∧ t+2 ≤ b ∧ t ∈ column 1 ∧
      two 4 (t+1 : ℕ) ∧ two 4 (t+2 : ℕ) := by
  obtain ⟨x,y,z,hx,hy,hz,hs⟩ := (ternary_three b).mp h
  have hxpos := hx.1
  have hypos := hy.1
  have hzpos := hz.1
  have hc : b ≤ 3*x ∨ b ≤ 3*y ∨ b ≤ 3*z := by omega
  rcases hc with h | h | h
  · exact ⟨x,h,by omega,hx,next_from_first hx⟩
  · exact ⟨y,h,by omega,hy,next_from_first hy⟩
  · exact ⟨z,h,by omega,hz,next_from_first hz⟩

def unboundedColumn (k : ℕ) : Prop := ∀ B : ℕ, ∃ x : ℕ, B < x ∧ x ∈ column k

/-- Even the existence of unboundedly many solvable targets on the height-three
ternary strip is equivalent to unbounded prime values of the third cyclotomic polynomial. -/
theorem sparse_ternary_iff_prime_values :
    (∀ B : ℕ, ∃ b : ℕ, B < b ∧ three 3 b) ↔ unboundedColumn 1 := by
  constructor
  · intro h B
    obtain ⟨b,hb,hs⟩ := h (3*B)
    obtain ⟨t,ht,_,hp,_⟩ := ternary_three_gives_consecutive_binary_four hs
    exact ⟨t,by omega,hp⟩
  · intro h B
    obtain ⟨x,hx,hp⟩ := h B
    exact ⟨x+2,by omega,(ternary_three _).mpr ⟨x,1,1,hp,col_one_one,col_one_one,by omega⟩⟩

private theorem odd_of_consecutive {B t : ℕ} (ht : B < t)
    (h : two 4 (t+1 : ℕ) ∧ two 4 (t+2 : ℕ)) :
    ∃ b : ℕ, B < b ∧ b%2 = 1 ∧ two 4 b := by
  by_cases he : t%2 = 0
  · exact ⟨t+1,by omega,by omega,h.1⟩
  · exact ⟨t+2,by omega,by omega,h.2⟩

theorem sparse_odd_binary_iff_prime_values :
    (∀ B : ℕ, ∃ b : ℕ, B < b ∧ b%2 = 1 ∧ two 4 b) ↔ unboundedColumn 1 ∨ unboundedColumn 3 := by
  constructor
  · intro h
    by_cases hfirst : unboundedColumn 1
    · exact Or.inl hfirst
    right
    obtain ⟨B,hB⟩ := Classical.not_forall.mp hfirst
    intro M
    obtain ⟨b,hb,ho,hs⟩ := h (B+M)
    obtain ⟨x,y,hx,hy,he⟩ := (binary_four_odd b ho).mp hs
    have hx' : x ≤ B := by
      by_contra! hh
      exact hB ⟨x,hh,hx⟩
    exact ⟨y,by omega,hy⟩
  · rintro (h | h) B
    · obtain ⟨x,hx,hp⟩ := h B
      exact odd_of_consecutive hx (next_from_first hp)
    · obtain ⟨y,hy,hp⟩ := h B
      exact odd_of_consecutive hy (next_from_third hp)

/-- A valid height-three witness can have all three pair-mergers composite.
The same-height binary target admits a different representation. -/
theorem merged_pair_example : 3 ∈ column 1 ∧ ¬ (3+3) ∈ column 3 ∧ three 3 9 ∧ two 4 9 := by
  have h₃ : 3 ∈ column 1 := ⟨by decide,by decide⟩
  have h₈ : 8 ∈ column 1 := ⟨by decide,by norm_num [Q]⟩
  refine ⟨h₃,?_,(ternary_three _).mpr ⟨3,3,3,h₃,h₃,h₃,rfl⟩,
    (binary_four _).mpr (Or.inl ⟨8,1,h₈,col_three_one,rfl⟩)⟩
  norm_num [column,Q]

/-! Quantitative necessary conditions. -/

noncomputable def primeParameters (k T : ℕ) : Finset ℕ := by
  classical exact (Finset.range (T+1)).filter (· ∈ column k)

private theorem mem_primeParameters {k T x : ℕ} (ht : x ≤ T) (hx : x ∈ column k) :
    x ∈ primeParameters k T := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩

/-- The mixed covering of odd boundary targets forces a quantitative product
lower bound on the counts of prime values of the two quadratics. -/
theorem boundary_count_of_binary (h : Binary) (m : ℕ) :
    m ≤ (primeParameters 1 (2*m+3)).card * (primeParameters 3 (2*m+3)).card := by
  classical
  let R := (primeParameters 1 (2*m+3)) ×ˢ (primeParameters 3 (2*m+3))
  let f (v : ℕ × ℕ) := v.1 + v.2
  let t (i : ℕ) := 2*i+5
  have hi : Function.Injective t := by intro i j he; dsimp [t] at he; omega
  have hsub : (Finset.range m).image t ⊆ R.image f := by
    intro b hb
    obtain ⟨i, ha, rfl⟩ := Finset.mem_image.mp hb
    have him := Finset.mem_range.mp ha
    obtain ⟨x,y,hx,hy,he⟩ := mixed_basis_of_binary h (t i) (by dsimp [t]; omega) (by dsimp [t]; omega)
    have ht : t i ≤ 2*m+3 := by dsimp [t]; omega
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr
      ⟨mem_primeParameters (by omega) hx,mem_primeParameters (by omega) hy⟩,he⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa [Finset.card_image_of_injective _ hi,R] using hcard

/-- The ternary height-three covering gives a cubic bound for one quadratic. -/
theorem boundary_count_of_ternary (h : Ternary) (m : ℕ) :
    m ≤ (primeParameters 1 (m+2)).card ^ 3 := by
  classical
  let S := primeParameters 1 (m+2)
  let R := (S ×ˢ S) ×ˢ S
  let f (v : (ℕ × ℕ) × ℕ) := v.1.1 + v.1.2 + v.2
  let t (i : ℕ) := i+3
  have hi : Function.Injective t := by intro i j he; dsimp [t] at he; omega
  have hsub : (Finset.range m).image t ⊆ R.image f := by
    intro b hb
    obtain ⟨i, ha, rfl⟩ := Finset.mem_image.mp hb
    have him := Finset.mem_range.mp ha
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := triple_basis_of_ternary h (t i) (by dsimp [t]; omega)
    have ht : t i ≤ m+2 := by dsimp [t]; omega
    exact Finset.mem_image.mpr ⟨((x,y),z),Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨mem_primeParameters (x := x) (by omega) hx,mem_primeParameters (x := y) (by omega) hy⟩,
        mem_primeParameters (x := z) (by omega) hz⟩,he⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa [Finset.card_image_of_injective _ hi,R,S,pow_succ] using hcard

/-! Local admissibility of the mixed pair. -/

def first {R : Type*} [CommRing R] (x : R) := x^2 + x + 1

def third {R : Type*} [CommRing R] (y : R) := y^2 + 3*y + 9

private theorem prime_cast_ne {p k : ℕ} (hp : p.Prime) (hk : k.Prime) (h : p ≠ k) :
    (k : ZMod p) ≠ 0 := fun hf =>
  h ((Nat.prime_dvd_prime_iff_eq hp hk).mp ((ZMod.natCast_eq_zero_iff ..).mp hf))

/-- For any target coordinate and prime modulus one can simultaneously avoid
both zero residues. This addresses local compatibility, without a size condition. -/
theorem mixed_local_admissible (p : ℕ) (hp : p.Prime) (b : ZMod p) :
    ∃ x : ZMod p, first x ≠ 0 ∧ third (b-x) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hp₂ : p = 2
  · subst p
    fin_cases b <;> decide
  by_cases hp₃ : p = 3
  · subst p
    fin_cases b <;> decide
  by_cases hp₇ : p = 7
  · subst p
    fin_cases b <;> decide
  have h₂ : (2 : ZMod p) ≠ 0 := prime_cast_ne hp (by decide) hp₂
  have h₃ : (3 : ZMod p) ≠ 0 := prime_cast_ne hp (by decide) hp₃
  have h₇ : (7 : ZMod p) ≠ 0 := prime_cast_ne hp (by decide) hp₇
  by_cases hu : third b = 0
  · refine ⟨1, by unfold first; norm_num; exact h₃, ?_⟩
    intro hv
    unfold third at hu hv
    have hlin : 2 * (b+1) = 0 := by linear_combination hu - hv
    have hb : b + 1 = 0 := (mul_eq_zero.mp hlin).resolve_left h₂
    exact h₇ (by linear_combination hu - (b+2)*hb)
  · exact ⟨0,by simp [first],by simpa using hu⟩

/-- Each block of `∏ p ∈ S, p` consecutive admissible positions contains a mixed
split whose two norms avoid all primes in the prescribed set. -/
theorem mixed_finite_sieve_block (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (b L R : ℕ)
    (hb : L + R + (∏ p ∈ S, p) < b) :
    ∃ x y : ℕ, L < x ∧ x ≤ L + (∏ p ∈ S, p) ∧ R < y ∧ x+y = b ∧
      ∀ p ∈ S, ¬ p ∣ Q 1 x ∧ ¬ p ∣ Q 3 y := by
  classical
  let good (p : ℕ) : ZMod p :=
    if hp : p.Prime then (mixed_local_admissible p hp (b : ZMod p)).choose else 0
  let residue (p : ℕ) : ℕ := (good p - L - 1).val
  have hz : ∀ p ∈ S, id p ≠ 0 := fun p hp => (hS p hp).ne_zero
  have hcop : Set.Pairwise (S : Set ℕ) Nat.Coprime :=
    fun p hp q hq hne => (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hne
  let n := Nat.chineseRemainderOfFinset residue id S hz hcop
  have hlt : n.val < ∏ p ∈ S, p := Nat.chineseRemainderOfFinset_lt_prod residue id hz hcop
  let x := n.val + L + 1
  have hx : x < b := by dsimp [x]; omega
  have hy : R < b-x := by dsimp [x]; omega
  refine ⟨x,b-x,by dsimp [x]; omega,by dsimp [x]; omega,hy,by omega,?_⟩
  intro p hp
  let : NeZero p := ⟨(hS p hp).ne_zero⟩
  have hn : (n.val : ZMod p) = (residue p : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (n.property p hp)
  have hxc : (x : ZMod p) = good p := by
    change ((n.val+L+1 : ℕ) : ZMod p) = good p
    simp only [Nat.cast_add,Nat.cast_one,hn,residue,ZMod.natCast_zmod_val]
    ring
  have hgs : first (good p) ≠ 0 ∧ third ((b : ZMod p)-good p) ≠ 0 := by
    simpa only [good,dite_eq_left (hS p hp)] using
      (mixed_local_admissible p (hS p hp) (b : ZMod p)).choose_spec
  constructor
  · intro hd
    apply hgs.1
    have he := (ZMod.natCast_eq_zero_iff (Q 1 x) p).mpr hd
    simpa [Q,first,pow_two,hxc,add_assoc] using he
  · intro hd
    apply hgs.2
    have he := (ZMod.natCast_eq_zero_iff (Q 3 (b-x)) p).mpr hd
    rw [show ((Q 3 (b-x) : ℕ) : ZMod p) = third ((b : ZMod p) - good p) by
      simp [Q,third,Nat.cast_sub hx.le,hxc,pow_two]] at he
    exact he

theorem mixed_finite_sieve (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (b : ℕ)
    (hb : (∏ p ∈ S, p) < b) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y = b ∧
      ∀ p ∈ S, ¬ p ∣ Q 1 x ∧ ¬ p ∣ Q 3 y := by
  obtain ⟨x,y,hx,_,hy,he,hs⟩ := mixed_finite_sieve_block S hS b 0 0 (by simpa)
  exact ⟨x,y,hx,hy,he,hs⟩

end EisensteinSector
