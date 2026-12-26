import Mathlib

-- Basic identities from our previous work on PeakTwoLows and return arcs.
namespace PlateauProof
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

private def Good (u : Bool) (k n : ℕ) : Prop :=
  ∀ z : ℕ, z % 3 ≠ 0 → ∃ x : ℕ, 0 < x ∧ (u = true → x % 3 ≠ 0) ∧ X n x = z ∧ W n x = k


-- Read paths backwards. The intermediate endpoint is required to be a unit.
private theorem join {u : Bool} {k l a b : ℕ} (h : Good u k a) (g : Good true l b) :
    Good u (k+l) (a+b) := by
  intro z hz
  obtain ⟨y, _, hy, ey, wy⟩ := g z hz
  obtain ⟨x, xp, hx, ex, wx⟩ := h y (hy rfl)
  exact ⟨x,xp,hx,by rw [xadd,ex,ey],by rw [wadd,ex,wx,wy]⟩

-- The six units modulo nine need at most four steps for one odd input.
private theorem seed : Good true 1 4 := by
  intro z hz
  by_cases h1 : z % 9 = 1
  · let y := (4 * z - 1) / 3
    have yo : y % 2 = 1 := by unfold y; omega
    have yt : T y = 2 * z := by have := todd y yo; unfold y at *; omega
    let x := 4 * y
    have x0 : X 0 x = 4 * y := rfl
    have x1 : X 1 x = 2 * y := by
      rw [show 1 = 0+1 by rfl, step, x0]
      have := teven (4 * y) (by omega)
      omega
    have x2 : X 2 x = y := by
      rw [show 2 = 1+1 by rfl, step, x1]
      have := teven (2 * y) (by omega)
      omega
    have x3 : X 3 x = 2 * z := by
      rw [show 3 = 2+1 by rfl, step, x2]
      exact yt
    have x4 : X 4 x = z := by
      rw [show 4 = 3+1 by rfl, step, x3]
      have := teven (2 * z) (by omega)
      omega
    refine ⟨x, by unfold x y; omega, fun _ => by unfold x y; omega, x4, ?_⟩
    rw [wstep, wstep, wstep, wstep, wzero, x0,x1,x2,x3]
    split_ifs <;> omega
  by_cases h2 : z % 9 = 2
  · let y := (2 * z - 1) / 3
    have yo : y % 2 = 1 := by unfold y; omega
    have yt : T y = z := by have := todd y yo; unfold y at *; omega
    let x := 8 * y
    have x0 : X 0 x = 8 * y := rfl
    have x1 : X 1 x = 4 * y := by
      rw [show 1 = 0+1 by rfl, step, x0]
      have := teven (8 * y) (by omega)
      omega
    have x2 : X 2 x = 2 * y := by
      rw [show 2 = 1+1 by rfl, step, x1]
      have := teven (4 * y) (by omega)
      omega
    have x3 : X 3 x = y := by
      rw [show 3 = 2+1 by rfl, step, x2]
      have := teven (2 * y) (by omega)
      omega
    have x4 : X 4 x = z := by
      rw [show 4 = 3+1 by rfl, step, x3]
      exact yt
    refine ⟨x, by unfold x y; omega, fun _ => by unfold x y; omega, x4, ?_⟩
    rw [wstep, wstep, wstep, wstep, wzero, x0,x1,x2,x3]
    split_ifs <;> omega
  by_cases h4 : z % 9 = 4
  · let y := (4 * z - 1) / 3
    have yo : y % 2 = 1 := by unfold y; omega
    have yt : T y = 2 * z := by have := todd y yo; unfold y at *; omega
    let x := 4 * y
    have x0 : X 0 x = 4 * y := rfl
    have x1 : X 1 x = 2 * y := by
      rw [show 1 = 0+1 by rfl, step, x0]
      have := teven (4 * y) (by omega)
      omega
    have x2 : X 2 x = y := by
      rw [show 2 = 1+1 by rfl, step, x1]
      have := teven (2 * y) (by omega)
      omega
    have x3 : X 3 x = 2 * z := by
      rw [show 3 = 2+1 by rfl, step, x2]
      exact yt
    have x4 : X 4 x = z := by
      rw [show 4 = 3+1 by rfl, step, x3]
      have := teven (2 * z) (by omega)
      omega
    refine ⟨x, by unfold x y; omega, fun _ => by unfold x y; omega, x4, ?_⟩
    rw [wstep, wstep, wstep, wstep, wzero, x0,x1,x2,x3]
    split_ifs <;> omega
  by_cases h5 : z % 9 = 5
  · let y := (8 * z - 1) / 3
    have yo : y % 2 = 1 := by unfold y; omega
    have yt : T y = 4 * z := by have := todd y yo; unfold y at *; omega
    let x := 2 * y
    have x0 : X 0 x = 2 * y := rfl
    have x1 : X 1 x = y := by
      rw [show 1 = 0+1 by rfl, step, x0]
      have := teven (2 * y) (by omega)
      omega
    have x2 : X 2 x = 4 * z := by
      rw [show 2 = 1+1 by rfl, step, x1]
      exact yt
    have x3 : X 3 x = 2 * z := by
      rw [show 3 = 2+1 by rfl, step, x2]
      have := teven (4 * z) (by omega)
      omega
    have x4 : X 4 x = z := by
      rw [show 4 = 3+1 by rfl, step, x3]
      have := teven (2 * z) (by omega)
      omega
    refine ⟨x, by unfold x y; omega, fun _ => by unfold x y; omega, x4, ?_⟩
    rw [wstep, wstep, wstep, wstep, wzero, x0,x1,x2,x3]
    split_ifs <;> omega
  by_cases h7 : z % 9 = 7
  · let y := (16 * z - 1) / 3
    have yo : y % 2 = 1 := by unfold y; omega
    have yt : T y = 8 * z := by have := todd y yo; unfold y at *; omega
    let x := y
    have x0 : X 0 x = y := rfl
    have x1 : X 1 x = 8 * z := by
      rw [show 1 = 0+1 by rfl, step, x0]
      exact yt
    have x2 : X 2 x = 4 * z := by
      rw [show 2 = 1+1 by rfl, step, x1]
      have := teven (8 * z) (by omega)
      omega
    have x3 : X 3 x = 2 * z := by
      rw [show 3 = 2+1 by rfl, step, x2]
      have := teven (4 * z) (by omega)
      omega
    have x4 : X 4 x = z := by
      rw [show 4 = 3+1 by rfl, step, x3]
      have := teven (2 * z) (by omega)
      omega
    refine ⟨x, by unfold x y; omega, fun _ => by unfold x y; omega, x4, ?_⟩
    rw [wstep, wstep, wstep, wstep, wzero, x0,x1,x2,x3]
    split_ifs <;> omega
  by_cases h8 : z % 9 = 8
  · let y := (2 * z - 1) / 3
    have yo : y % 2 = 1 := by unfold y; omega
    have yt : T y = z := by have := todd y yo; unfold y at *; omega
    let x := 8 * y
    have x0 : X 0 x = 8 * y := rfl
    have x1 : X 1 x = 4 * y := by
      rw [show 1 = 0+1 by rfl, step, x0]
      have := teven (8 * y) (by omega)
      omega
    have x2 : X 2 x = 2 * y := by
      rw [show 2 = 1+1 by rfl, step, x1]
      have := teven (4 * y) (by omega)
      omega
    have x3 : X 3 x = y := by
      rw [show 3 = 2+1 by rfl, step, x2]
      have := teven (2 * y) (by omega)
      omega
    have x4 : X 4 x = z := by
      rw [show 4 = 3+1 by rfl, step, x3]
      exact yt
    refine ⟨x, by unfold x y; omega, fun _ => by unfold x y; omega, x4, ?_⟩
    rw [wstep, wstep, wstep, wstep, wzero, x0,x1,x2,x3]
    split_ifs <;> omega
  omega

private theorem cover (k : ℕ) : Good true k (4*k) := by
  induction k with
  | zero =>
    intro z hz
    exact ⟨z,by omega,fun _ => hz,rfl,wzero z⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    exact join ih seed

private theorem relax {n k : ℕ} (h : Good true k n) : Good false k n := by
  intro z hz
  obtain ⟨x,hx,_,e,w⟩ := h z hz
  exact ⟨x,hx,by simp,e,w⟩

private theorem leastExists (u : Bool) (k : ℕ) : ∃ n : ℕ, Good u k n := by
  cases u
  · exact ⟨_, relax (cover k)⟩
  · exact ⟨_, cover k⟩


-- Replace the first odd step by an even step with the same output.
-- Every earlier step was even and can be restored by doubling backwards.
private theorem cutPath (n k x : ℕ) (h : W n x = k+1) :
    ∃ y : ℕ, y % 3 ≠ 0 ∧ X n y = X n x ∧ W n y = k := by
  induction n generalizing x with
  | zero => rw [wzero] at h; omega
  | succ n ih =>
    have xf (u : ℕ) : X (n+1) u = X n (T u) := by
      rw [Nat.add_comm, xadd]; rfl
    have wf (u : ℕ) : W (n+1) u = (if u % 2 = 1 then 1 else 0) + W n (T u) := by
      rw [Nat.add_comm, wadd, wstep 0, wzero, xzero, zero_add]
      rfl
    rw [wf] at h
    have tail : ∃ z : ℕ, z % 3 ≠ 0 ∧ X n z = X n (T x) ∧ W n z = k := by
      by_cases odd : x % 2 = 1
      · rw [ite_eq_left odd] at h
        have := todd x odd
        exact ⟨T x, by omega, rfl, by omega⟩
      · rw [ite_eq_right odd, zero_add] at h
        exact ih _ h
    obtain ⟨z,hz,hx,hw⟩ := tail
    have e : T (2*z) = z := by
      have := teven (2*z) (by omega)
      omega
    refine ⟨2*z, by omega, ?_, ?_⟩
    · rw [xf, xf, e, hx]
    · rw [wf, e, hw, ite_eq_right (by omega), zero_add]

private theorem cut (k n : ℕ) (h : Good false (k+1) n) : Good true k n := by
  intro z hz
  obtain ⟨x,_,_,hx,hw⟩ := h z hz
  obtain ⟨y,hy,he,hk⟩ := cutPath n k x hw
  exact ⟨y, by omega, fun _ => hy, he.trans hx, hk⟩


-- For identical parity words each odd step contributes another factor of three.
private theorem wordCongr (n x y : ℕ)
    (same : ∀ i < n, X i x % 2 = 1 ↔ X i y % 2 = 1) :
    X n x ≡ X n y [MOD 3 ^ W n x] := by
  induction n with
  | zero => simp [wzero, Nat.ModEq, Nat.mod_one]
  | succ n ih =>
    specialize ih (fun i hi => same i (by omega))
    have e := same n (by omega)
    have co : Nat.Coprime (3 ^ W (n+1) x) 2 :=
      Nat.Coprime.pow_left _ (by decide : Nat.Coprime 3 2)
    apply Nat.ModEq.cancel_left_of_coprime co
    rw [step, step, wstep]
    by_cases hx : X n x % 2 = 1
    · rw [ite_eq_left hx, todd _ hx, todd _ (e.mp hx), pow_succ']
      exact (ih.mul_left' 3).add_right 1
    · have hy := mt e.mpr hx
      rw [ite_eq_right hx, Nat.add_zero, teven _ (by omega), teven _ (by omega)]
      exact ih

-- The distinct targets 3j+1 lie in one period modulo 3^k.
private theorem count (k n : ℕ) (hk : 0 < k) (hg : Good true k n) :
    3^(k-1) ≤ Nat.choose n k := by
  have pick (j : ℕ) : ∃ x : ℕ, X n x = 3*j+1 ∧ W n x = k := by
    obtain ⟨x, _, _, hx, hw⟩ := hg (3*j+1) (by omega)
    exact ⟨x, hx, hw⟩
  let f (j : ℕ) := Classical.choose (pick j)
  have hf (j : ℕ) : X n (f j) = 3*j+1 ∧ W n (f j) = k :=
    Classical.choose_spec (pick j)
  let B (j : ℕ) := (range n).filter (fun i => X i (f j) % 2 = 1)
  have lim (j : ℕ) (hj : j ∈ range (3^(k-1))) : 3*j+1 < 3^k := by
    have := mem_range.mp hj
    have hpow : 3^k = 3 * 3^(k-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    omega
  have inject : Set.InjOn B ↑(range (3^(k-1))) := by
    intro a ha b hb e
    have same (i : ℕ) (hi : i < n) : X i (f a) % 2 = 1 ↔ X i (f b) % 2 = 1 := by
      have m : i ∈ B a ↔ i ∈ B b := by rw [e]
      simpa only [B, mem_filter, mem_range, hi, true_and] using m
    have h := wordCongr n (f a) (f b) same
    rw [(hf a).1, (hf b).1, (hf a).2] at h
    have := h.eq_of_lt_of_lt (lim a ha) (lim b hb)
    omega
  have bound : (range (3^(k-1))).card ≤ ((range n).powersetCard k).card :=
    card_le_card_of_injOn B (fun j _ => mem_powersetCard.mpr
      ⟨filter_subset _ _, (hf j).2⟩) inject
  simpa only [card_range, card_powersetCard] using bound


-- Retain a single term in (1+y)^n. First use y=1 to get a strict
-- lower bound on the limiting slope, then use the optimal y=r-1.
private theorem weightedSlope (n k : ℕ) (hk : 0 < k)
    (hc : 3^(k-1) ≤ Nat.choose n k) (y : ℝ) (hy : 0 < y) :
    Real.log 3 - Real.log 3 / (k : ℝ) + ((n : ℝ) / k - 1) * Real.log y ≤
      ((n : ℝ) / k) * Real.log (1+y) := by
  have le : k ≤ n := by
    by_contra! h
    rw [Nat.choose_eq_zero_of_lt h] at hc
    exact (not_le_of_gt (by positivity : 0 < 3^(k-1))) hc
  have bound : y ^ (n-k) * (3 : ℝ) ^ (k-1) ≤ (1+y) ^ n := by
    calc
      _ ≤ 1 ^ k * y ^ (n-k) * (Nat.choose n k : ℝ) := by
        rw [one_pow, one_mul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
      _ ≤ _ := by
        rw [add_pow]
        exact single_le_sum (f := fun i => (1:ℝ)^i * y^(n-i) * (n.choose i : ℝ))
          (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le le))
  have e := Real.log_le_log (by positivity) bound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Nat.cast_sub le, Nat.cast_sub hk, Nat.cast_one] at e
  field_simp
  linarith only [e]

private theorem entropy (h : ℕ → ℕ) (r : ℝ)
    (hc : ∀ k : ℕ, 0 < k → 3^(k-1) ≤ Nat.choose (h k) k)
    (hl : Filter.Tendsto (fun k : ℕ => (h k : ℝ) / (k : ℝ)) Filter.atTop (nhds r)) :
    1 < r ∧ Real.log 3 ≤ r * Real.log r - (r-1) * Real.log (r-1) := by
  have small : Filter.Tendsto (fun k : ℕ => Real.log 3 / (k : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.log 3)
  have key (y : ℝ) (hy : 0 < y) :
      Real.log 3 + (r-1) * Real.log y ≤ r * Real.log (1+y) := by
    have lim := small.const_sub (Real.log 3)
    rw [sub_zero] at lim
    exact le_of_tendsto_of_tendsto (lim.add ((hl.sub_const 1).mul_const (Real.log y)))
      (hl.mul_const (Real.log (1+y)))
      ((Filter.eventually_gt_atTop 0).mono (fun k hk => weightedSlope _ k hk (hc k hk) y hy))
  have hr : 1 < r := by
    have init := key 1 (by norm_num)
    norm_num at init
    have lt := Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3)
    by_contra! h
    have := mul_le_mul_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
    linarith only [lt, this, init]
  have final := key (r-1) (by linarith)
  rw [show 1 + (r-1) = r by ring] at final
  exact ⟨hr, le_sub_iff_add_le.mpr final⟩

end PlateauProof

open PlateauProof in
theorem Conjectures.Collatz.InversePlateauGaps : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let ok : Bool → ℕ → ℕ → Prop := fun u k n => ∀ z : ℕ, z % 3 ≠ 0 → ∃ x : ℕ, 0 < x ∧ (u = true → x % 3 ≠ 0) ∧ Tn n x = z ∧ ((Finset.range n).filter (fun i => Tn i x % 2 = 1)).card = k; ∃ g h : ℕ → ℕ, (∀ k : ℕ, IsLeast {n : ℕ | ok false k n} (g k) ∧ IsLeast {n : ℕ | ok true k n} (h k)) ∧ ∃ r : ℝ, 1 < r ∧ Real.log 3 ≤ r * Real.log r - (r-1) * Real.log (r-1) ∧ IsGLB {x : ℝ | ∃ j : ℕ, 0 < j ∧ x = (h j : ℝ) / (j : ℝ)} r ∧ Filter.Tendsto (fun k : ℕ => (g k : ℝ) / (k : ℝ)) Filter.atTop (nhds r) ∧ Filter.Tendsto (fun k : ℕ => (h k : ℝ) / (k : ℝ)) Filter.atTop (nhds r))) := by
  classical
  intro T' X' ok
  let g (k : ℕ) := Nat.find (leastExists false k)
  let h (k : ℕ) := Nat.find (leastExists true k)
  have hg (k : ℕ) : Good false k (g k) := Nat.find_spec (leastExists false k)
  have hh (k : ℕ) : Good true k (h k) := Nat.find_spec (leastExists true k)
  have mg (k n : ℕ) (e : Good false k n) : g k ≤ n := Nat.find_min' (leastExists false k) e
  have mh (k n : ℕ) (e : Good true k n) : h k ≤ n := Nat.find_min' (leastExists true k) e
  refine ⟨g,h,fun k => ⟨⟨hg k,fun {n} hn => mg k n hn⟩,⟨hh k,fun {n} hn => mh k n hn⟩⟩,?_⟩
  have sub : Subadditive (fun k => (h k : ℝ)) := by
    intro k l
    change (h (k+l) : ℝ) ≤ (h k : ℝ) + (h l : ℝ)
    exact_mod_cast mh _ _ (join (hh k) (hh l))
  have bdd : BddBelow (Set.range (fun k : ℕ => (h k : ℝ) / k)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    positivity
  have lim := sub.tendsto_lim bdd
  obtain ⟨lb,ent⟩ := entropy h sub.lim (fun k hk => count k _ hk (hh k)) lim
  refine ⟨sub.lim,lb,ent,?_,?_,lim⟩
  · rw [Subadditive.lim]
    have e : {x : ℝ | ∃ j : ℕ, 0 < j ∧ x = (h j : ℝ) / (j : ℝ)} =
        (fun k : ℕ => (h k : ℝ) / k) '' (Set.Ici 1) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ici]
      exact exists_congr (fun j => and_congr Iff.rfl eq_comm)
    rw [e]
    exact isGLB_csInf ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩ (bdd.mono (Set.image_subset_range _ _))
  · -- One extra odd step, followed by the replacement in cut, costs at most four.
    have gap (k : ℕ) : h k ≤ g k + 4 := mh _ _ (cut k _ (join (hg k) seed))
    have e : Filter.Tendsto (fun k : ℕ => (4:ℝ) / k) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have low := lim.sub e
    rw [sub_zero] at low
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le low lim
    · intro k
      change (h k : ℝ) / k - 4 / k ≤ (g k : ℝ) / k
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [sub_le_iff_le_add]
      exact_mod_cast gap k
    · intro k
      exact div_le_div_of_nonneg_right (by exact_mod_cast mg k _ (relax (hh k))) (by positivity)
