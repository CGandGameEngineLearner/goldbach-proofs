import Mathlib

-- Basic identities from our previous work on PeakTwoLows and return arcs.
namespace CrossingProof
open Finset

private def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
private def X (i x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i
private def W (t x : ℕ) := ((range t).filter (fun i => X i x % 2 = 1)).card

private theorem xzero (x : ℕ) : X 0 x = x := rfl
private theorem step (i x : ℕ) : X (i+1) x = T (X i x) := rfl
private theorem wzero (x : ℕ) : W 0 x = 0 := by simp [W]
private theorem wstep (i x : ℕ) :
    W (i+1) x = W i x + if X i x % 2 = 1 then 1 else 0 := by
  unfold W
  rw [range_add_one, filter_insert]
  split <;> simp [mem_filter]
private theorem teven (x : ℕ) (he : x % 2 = 0) : 2*T x = x := by
  unfold T
  rw [ite_eq_left he]
  omega
private theorem todd (x : ℕ) (ho : x % 2 = 1) : 2*T x = 3*x+1 := by
  unfold T
  rw [ite_eq_right (by omega : ¬ x % 2 = 0)]
  omega

private theorem xadd (a b x : ℕ) : X (a+b) x = X b (X a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, step, ih, step]

private theorem wadd (a b x : ℕ) : W (a+b) x = W a x + W b (X a x) := by
  induction b with
  | zero => simp [wzero]
  | succ b ih =>
    rw [← Nat.add_assoc, wstep, ih, xadd, wstep, Nat.add_assoc]

private theorem wpos (a x : ℕ) (ha : 0 < a) (hx : x % 2 = 1) : 0 < W a x :=
  card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr ha,hx⟩⟩

-- Two bounds on an arbitrary segment. At odd inputs use
-- 3v+1 ≤ 4v, and 2^w ≤ 2^i to account for the additive correction.
private theorem segment (i y : ℕ) :
    W i y ≤ i ∧ 2 ^ i * X i y ≤ 4 ^ W i y * y ∧
    3 ^ W i y * (y+1) ≤ 2 ^ i * X i y + 2 ^ W i y := by
  induction i with
  | zero => simp [wzero, xzero]
  | succ i ih =>
    obtain ⟨hw, hu, hl⟩ := ih
    rw [wstep, step, pow_succ 2, mul_assoc (2^i) 2]
    by_cases h : X i y % 2 = 1
    · rw [ite_eq_left h, todd _ h, pow_succ 4, pow_succ 3, pow_succ 2]
      have ht : 2 ^ W i y ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hw
      have hv : 3 * X i y + 1 ≤ 4 * X i y := by omega
      refine ⟨by omega, ?_, ?_⟩
      · linarith only [hu, Nat.mul_le_mul_left (2^i) hv]
      · linarith only [hl, ht]
    · rw [ite_eq_right h, Nat.add_zero, teven _ (by omega)]
      exact ⟨by omega, hu, hl⟩


private def Arc (x N M c : ℕ) (z : ℕ × ℕ) : Prop :=
  z.1 ≤ c ∧ c < z.2 ∧ z.2 ≤ N ∧ M ≤ X z.1 x ∧ X z.1 x < 3 * M ∧ M ≤ X z.2 x ∧ X z.2 x < 3 * M ∧ X z.1 x % 2 = 1 ∧ X z.2 x % 2 = 1 ∧ (∀ i : ℕ, z.1 < i → i < z.2 → max (X z.1 x) (X z.2 x) < X i x)


-- A crossing would force each of the two inner endpoints to be strictly higher
-- than the other. Thus the shorter arc is contained in the longer one.
private theorem nested (x N M c : ℕ) (u v : ℕ × ℕ)
    (hu : Arc x N M c u) (hv : Arc x N M c v)
    (h : v.2 - v.1 ≤ u.2 - u.1) (_hne : v ≠ u) :
    u.1 ≤ v.1 ∧ v.2 ≤ u.2 ∧ (u.1 < v.1 → X u.1 x < X v.1 x) ∧
    (v.2 < u.2 → X u.2 x < X v.2 x) := by
  obtain ⟨ua,ub,_,_,_,_,_,_,_,ui⟩ := hu
  obtain ⟨va,vb,_,_,_,_,_,_,_,vi⟩ := hv
  refine ⟨?_,?_,fun h₁ => lt_of_le_of_lt (le_max_left _ _) (ui v.1 h₁ (by omega)),
    fun h₂ => lt_of_le_of_lt (le_max_right _ _) (ui v.2 (by omega) h₂)⟩
  · by_contra! e
    have h₁ := lt_of_le_of_lt (le_max_right _ _) (vi u.1 e (by omega))
    have h₂ := lt_of_le_of_lt (le_max_left _ _) (ui v.2 (by omega) (by omega))
    exact h₁.not_ge h₂.le
  · by_contra! e
    have h₁ := lt_of_le_of_lt (le_max_left _ _) (vi u.2 (by omega) e)
    have h₂ := lt_of_le_of_lt (le_max_right _ _) (ui v.1 (by omega) (by omega))
    exact h₁.not_ge h₂.le



-- Bound the additive correction in 2^i X_i = 3^W y + E.
private theorem correctionBounds (i y : ℕ) :
    3 ^ W i y * y ≤ 2 ^ i * X i y ∧
    2 ^ i * X i y ≤ 3 ^ W i y * y + 2 ^ i * 2 ^ W i y := by
  induction i with
  | zero => simp [wzero, xzero]
  | succ i ih =>
    obtain ⟨hl, hu⟩ := ih
    rw [wstep, step, pow_succ 2, mul_assoc (2^i) 2]
    by_cases h : X i y % 2 = 1
    · rw [ite_eq_left h, todd _ h, pow_succ 3, pow_succ 2]
      have ht : 2^i ≤ 2^i * 2^W i y := Nat.le_mul_of_pos_right _ (by positivity)
      exact ⟨by linarith only [hl, Nat.zero_le (2^i)], by linarith only [hu, ht]⟩
    · rw [ite_eq_right h, Nat.add_zero, teven _ (by omega)]
      exact ⟨hl, by linarith only [hu, Nat.zero_le (2^i * 2^W i y)]⟩

-- The integer multipliers differ by at least one since one is even and the other odd.
private theorem gapDistance (s k y z : ℕ) (hs : 0 < s)
    (hl : 3^k * y ≤ 2^s * z) (hu : 2^s * z ≤ 3^k * y + 2^s * 2^k) :
    y ≤ 2^s * (Nat.dist y z + 2^k) := by
  have hne : 2^s ≠ (3:ℕ)^k := by
    have he : (2:ℕ)^s % 2 = 0 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      rw [pow_succ]; omega
    have ho : (3:ℕ)^k % 2 = 1 := by
      clear hl hu
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · have hz : z ≤ y + Nat.dist y z := by unfold Nat.dist; omega
    have hp := Nat.mul_le_mul_right y (show 2^s + 1 ≤ 3^k from h)
    have hd := Nat.mul_le_mul_left (2^s) hz
    linarith only [hl, hp, hd, Nat.zero_le (2^s * 2^k)]
  · have hy : y ≤ z + Nat.dist y z := by unfold Nat.dist; omega
    have hp := Nat.mul_le_mul_right y (show 3^k + 1 ≤ 2^s from h)
    have hd := Nat.mul_le_mul_left (2^s) hy
    linarith only [hu, hp, hd]

private theorem gapBound (a b x M : ℕ) (hab : a < b) (hm : 0 < M)
    (h1 : M ≤ X a x) (h2 : X a x < 3 * M) (h3 : M ≤ X b x)
    (ho : X a x % 2 = 1) (hne : X a x ≠ X b x) :
    0 < W b x - W a x ∧
    M ≤ 6 * 8 ^ (W b x - W a x) * Nat.dist (X a x) (X b x) := by
  let s := b - a
  let k := W s (X a x)
  have hs : 0 < s := by unfold s; omega
  have ha : a + s = b := by unfold s; omega
  have hx : X s (X a x) = X b x := by rw [← xadd, ha]
  have hw : W b x - W a x = k := by
    have h := wadd a s x
    rw [ha] at h
    unfold k
    omega
  rw [hw]
  refine ⟨wpos s (X a x) hs ho, ?_⟩
  have he := correctionBounds s (X a x)
  rw [hx] at he
  have hg := gapDistance s k (X a x) (X b x) hs he.1 he.2
  have hp : 2^s ≤ 3 * 4^k := by
    have hseg : 2^s * X s (X a x) ≤ 4^k * X a x := (segment s (X a x)).2.1
    rw [hx] at hseg
    apply Nat.le_of_mul_le_mul_right _ hm
    calc
      _ ≤ 2^s * X b x := Nat.mul_le_mul_left _ h3
      _ ≤ 4^k * X a x := hseg
      _ ≤ 4^k * (3*M) := Nat.mul_le_mul_left _ h2.le
      _ = _ := by ring
  let D := Nat.dist (X a x) (X b x)
  have hd : 0 < D := by unfold D Nat.dist; omega
  have hsum : D + 2^k ≤ 2 * (2^k * D) := by
    have ht : D ≤ 2^k * D := Nat.le_mul_of_pos_left _ (by positivity)
    have hk : 2^k ≤ 2^k * D := Nat.le_mul_of_pos_right _ hd
    omega
  calc
    M ≤ X a x := h1
    _ ≤ 2^s * (D + 2^k) := hg
    _ ≤ (3 * 4^k) * (2 * (2^k * D)) := Nat.mul_le_mul hp hsum
    _ = 6 * 8^k * D := by rw [show (8:ℕ) = 4 * 2 by decide, mul_pow]; ring


-- Separate the multiplicative cost of crossing the k levels from the
-- length cost n*d/M. The bound k ≥ 1 absorbs the four extra powers of two.
private theorem logCost (n M k d : ℕ) (hn : 0 < n) (hm : 0 < M) (hk : 0 < k)
    (hd : 0 < d) (h : M ≤ 6 * 8 ^ k * d) :
    Real.log ((n : ℝ) + 1) ≤ 5 * (k : ℝ) + (n : ℝ) / M * d := by
  have size : 2 * M ≤ 2 ^ (4 + 3 * k) * d := by
    rw [pow_add, pow_mul]
    norm_num
    linarith only [h, Nat.zero_le (8 ^ k * d)]
  have hr : 2 * (M : ℝ) ≤ 2 ^ (4 + 3 * k) * (d : ℝ) := by
    exact_mod_cast size
  have key : (n : ℝ) + 1 ≤ 2 ^ (4 + 3 * k) * ((n : ℝ) / M * d) := by
    calc
      _ ≤ 2 * (n : ℝ) := by exact_mod_cast (show n + 1 ≤ 2 * n by omega)
      _ = 2 * (M : ℝ) * ((n : ℝ) / M) := by field_simp
      _ ≤ 2 ^ (4 + 3 * k) * (d : ℝ) * ((n : ℝ) / M) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by ring
  apply (Real.log_le_log (by positivity) key).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  refine add_le_add ?_ (Real.log_le_self (by positivity))
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (by positivity : 0 ≤ 4 + 3 * (k : ℝ))
  push_cast
  linarith only [hk', hu]

private def ticks (x : ℕ) (u : ℕ × ℕ) : ℝ := (W u.2 x : ℝ) - W u.1 x
private def height (x : ℕ) (u : ℕ × ℕ) : ℝ := (X u.1 x : ℝ) + X u.2 x

private theorem wmono {a b : ℕ} (x : ℕ) (hab : a ≤ b) : W a x ≤ W b x := by
  have := wadd a (b-a) x
  rw [Nat.add_sub_of_le hab] at this
  omega

private theorem tickBounds (x N M c : ℕ) (u : ℕ × ℕ) (hu : Arc x N M c u) :
    1 ≤ ticks x u ∧ ticks x u ≤ W N x ∧
    2 * (M : ℝ) ≤ height x u ∧ height x u ≤ 6 * (M : ℝ) := by
  obtain ⟨a,b,e,l,r,s,t,ho,_⟩ := hu
  have he : u.1 + (u.2-u.1) = u.2 := by omega
  have h := wadd u.1 (u.2-u.1) x
  rw [he] at h
  have := wpos (u.2-u.1) (X u.1 x) (by omega) ho
  have first : W u.1 x + 1 ≤ W u.2 x := by omega
  have last := wmono x e
  unfold height ticks
  have lo : 2 * M ≤ X u.1 x + X u.2 x := by omega
  have hi : X u.1 x + X u.2 x ≤ 6 * M := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_sub_iff_add_le, add_comm]; exact_mod_cast first
  · exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast last)
  · exact_mod_cast lo
  · exact_mod_cast hi

private theorem incur (x n M a b : ℕ) (hn : 0 < n) (hm : 0 < M)
    (lt : a < b) (l : M ≤ X a x) (r : X a x < 3 * M) (h : M ≤ X b x)
    (odd : X a x % 2 = 1) (ne : X a x ≠ X b x) :
    (W a x : ℝ) + 1 ≤ W b x ∧
    Real.log ((n : ℝ) + 1) ≤ 5 * ((W b x : ℝ) - W a x) +
      (n : ℝ) / M * (Nat.dist (X a x) (X b x) : ℝ) := by
  obtain ⟨pos,cost⟩ := gapBound a b x M lt hm l r h odd ne
  have dp : 0 < Nat.dist (X a x) (X b x) := by unfold Nat.dist; omega
  have lb := logCost n M _ _ hn hm pos dp cost
  rw [Nat.cast_sub (wmono x lt.le)] at lb
  have aux : W a x + 1 ≤ W b x := by omega
  exact ⟨by exact_mod_cast aux, lb⟩

-- Charge one gap at each inclusion, using the left side if both sides move.
private theorem linkCost (x n N M c : ℕ) (hn : 0 < n) (hm : 0 < M)
    (u v : ℕ × ℕ) (hu : Arc x N M c u) (hv : Arc x N M c v)
    (len : v.2 - v.1 ≤ u.2 - u.1) (ne : v ≠ u) :
    ticks x v + 1 ≤ ticks x u ∧
    Real.log ((n : ℝ) + 1) ≤ 5 * (ticks x u - ticks x v) +
      (n : ℝ) / M * (height x v - height x u) := by
  obtain ⟨a,b,la,lb⟩ := nested x N M c u v hu hv len ne
  obtain ⟨_,_,_,ul,ur,us,ut,uo,_,_⟩ := hu
  obtain ⟨_,_,_,vl,_,vs,vt,_,vo,_⟩ := hv
  have lmax : X u.1 x ≤ X v.1 x := by
    rcases a.eq_or_lt with e|e
    · rw [e]
    · exact (la e).le
  have rmax : X u.2 x ≤ X v.2 x := by
    rcases b.eq_or_lt with e|e
    · rw [e]
    · exact (lb e).le
  have upper (d : ℕ) (hd : d + (X u.1 x + X u.2 x) ≤ X v.1 x + X v.2 x) :
      (n : ℝ) / M * d ≤ (n : ℝ) / M * (height x v - height x u) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_sub_iff_add_le]; unfold height
    exact_mod_cast hd
  unfold ticks
  rcases a.eq_or_lt with e|e
  · have lt : v.2 < u.2 := b.lt_of_ne (fun h => ne (Prod.ext e.symm h))
    obtain ⟨t,p⟩ := incur x n M v.2 u.2 hn hm lt vs vt us vo (lb lt).ne'
    rw [e]
    exact ⟨by linarith only [t], p.trans (add_le_add (by linarith only) (upper _ (by unfold Nat.dist; omega)))⟩
  · obtain ⟨t,p⟩ := incur x n M u.1 v.1 hn hm e ul ur vl uo (la e).ne
    have b' : (W v.2 x : ℝ) ≤ W u.2 x := by exact_mod_cast wmono x b
    exact ⟨by linarith only [t,b'], p.trans (add_le_add (by linarith only [b']) (upper _ (by unfold Nat.dist; omega)))⟩


-- Peel off the longest interval. The remaining intervals fit inside it.
-- Their endpoint heights telescope, even when consecutive intervals share an endpoint.
private theorem chain (x n N M c : ℕ) (hn : 0 < n) (hm : 0 < M)
    (S : Finset (ℕ × ℕ)) (hs : ∀ z ∈ S, Arc x N M c z) (hne : S.Nonempty) :
    ∃ u ∈ S, (∀ v ∈ S, v.2 - v.1 ≤ u.2 - u.1) ∧
      (S.card : ℝ) ≤ ticks x u ∧
      ((S.card : ℝ) - 1) * Real.log ((n : ℝ) + 1) ≤
        5 * ticks x u + (n : ℝ) / M * (6 * M - height x u) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨u, um, longest⟩ := exists_max_image S (fun i => i.2 - i.1) hne
    have hu := hs u um
    refine ⟨u, um, fun v hv => longest v hv, ?_⟩
    obtain ⟨tp,_,_,hi⟩ := tickBounds x N M c u hu
    rw [← card_erase_add_one um, Nat.cast_add, Nat.cast_one]
    by_cases e : (S.erase u).Nonempty
    · have sub := erase_subset u S
      obtain ⟨v, vm, _, tot, cost⟩ :=
        ih _ (erase_ssubset um) (fun z hz => hs z (sub hz)) e
      obtain ⟨ne,vs⟩ := mem_erase.mp vm
      obtain ⟨t,g⟩ := linkCost x n N M c hn hm u v hu (hs v vs) (longest v vs) ne
      exact ⟨by linarith only [t,tot], by linarith only [g,cost]⟩
    · rw [not_nonempty_iff_eq_empty.mp e, card_empty, Nat.cast_zero, zero_add,
          sub_self, zero_mul]
      exact ⟨tp, add_nonneg (by linarith only [tp])
        (mul_nonneg (by positivity) (sub_nonneg.mpr hi))⟩

private theorem count (x N M c : ℕ) (S : Finset (ℕ × ℕ)) (hm : 0 < M)
    (hs : ∀ z ∈ S, Arc x N M c z) :
    (S.card : ℝ) * Real.log ((S.card : ℝ) + 1) ≤ 10 * (W N x : ℝ) := by
  by_cases e : S.Nonempty
  · obtain ⟨u,us,_,total,bound⟩ := chain x S.card N M c (card_pos.mpr e) hm S hs e
    obtain ⟨_,top,lo,_⟩ := tickBounds x N M c u (hs u us)
    have h : (S.card : ℝ) / M * (6 * M - height x u) ≤ 4 * S.card := by
      calc
        _ ≤ (S.card : ℝ) / M * (4 * M) :=
          mul_le_mul_of_nonneg_left (by linarith only [lo]) (by positivity)
        _ = _ := by field_simp
    have l := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < S.card + 1)
    linarith only [total, bound, top, h, l]
  · rw [not_nonempty_iff_eq_empty.mp e, card_empty, Nat.cast_zero, zero_mul]
    positivity

end CrossingProof

open CrossingProof in
theorem Conjectures.Collatz.PeakCrossingCount : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; ∀ (x N M c : ℕ) (S : Finset (ℕ × ℕ)), 0 < x → 0 < M → (∀ z ∈ S, z.1 ≤ c ∧ c < z.2 ∧ z.2 ≤ N ∧ M ≤ X z.1 x ∧ X z.1 x < 3 * M ∧ M ≤ X z.2 x ∧ X z.2 x < 3 * M ∧ X z.1 x % 2 = 1 ∧ X z.2 x % 2 = 1 ∧ (∀ i : ℕ, z.1 < i → i < z.2 → max (X z.1 x) (X z.2 x) < X i x)) → (S.card : ℝ) * Real.log ((S.card : ℝ) + 1) ≤ 10 * (W N x : ℝ))) := by
  intro T' X' W' x N M c S _ hm hs
  exact count x N M c S hm hs
