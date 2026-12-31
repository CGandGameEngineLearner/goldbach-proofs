import ResearchSupport.DeltaGln.AFiber
/-! From reduced-residue-class prefix bounds to displacements, without altering the denominator. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace GoldbachGL

def ap (f : ℕ → ℝ) (h a y : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 y).filter (fun p => p % h = a), f p
def path (f : ℕ → ℝ) (n k h q : ℕ) : ℝ :=
  ap f h (k%h) (min n (k+h*q))
def Prefix (f : ℕ → ℝ) (n h : ℕ) (B : ℝ) : Prop :=
  ∀ a < h, Nat.Coprime a h → ∀ y ≤ n, |ap f h a y| ≤ B
def step (f : ℕ → ℝ) (n k h q : ℕ) : ℝ :=
  if k+h*q ≤ n then f k * f (k+h*q) / ((fiber n q (k%q)).card : ℝ) else 0

theorem path_succ (f : ℕ → ℝ) (n k h q : ℕ) (hh : 0 < h) :
    path f n k h (q+1) - path f n k h q =
      if k+h*(q+1) ≤ n then f (k+h*(q+1)) else 0 := by
  set u := k+h*q
  have he : k+h*(q+1) = u+h := by unfold u; ring
  have hm : u % h = k % h := Nat.add_mul_mod_self_left _ _ _
  unfold path
  rw [he]
  by_cases H : u+h ≤ n
  · rw [ite_eq_left H, min_eq_right H, min_eq_right (show u ≤ n from by omega)]
    have hset :
        ((Icc 1 (u+h)).filter (fun p => p%h = k%h)) =
        insert (u+h) ((Icc 1 u).filter (fun p => p%h = k%h)) := by
      ext p
      simp only [mem_filter, mem_Icc, mem_insert]
      constructor
      · rintro ⟨⟨hp, hph⟩, hpmod⟩
        by_cases hu : p ≤ u
        · exact Or.inr ⟨⟨hp, hu⟩, hpmod⟩
        have hc : u ≡ p [MOD h] := hm.trans hpmod.symm
        have hdiv := (Nat.modEq_iff_dvd' (show u ≤ p by omega)).mp hc
        have hle := Nat.le_of_dvd (show 0 < p-u by omega) hdiv
        exact Or.inl (by omega)
      · rintro (rfl | ⟨⟨hp, hpu⟩, hpmod⟩)
        · exact ⟨⟨by omega, le_rfl⟩, (Nat.add_mod_right u h).trans hm⟩
        · exact ⟨⟨hp, by omega⟩, hpmod⟩
    have hnot : u+h ∉ ((Icc 1 u).filter (fun p => p%h = k%h)) := by
      intro hx
      have ht := (mem_Icc.mp (mem_filter.mp hx).1).2
      omega
    unfold ap
    rw [hset, sum_insert hnot, add_sub_cancel_right]
  · rw [ite_eq_right H, min_eq_left (show n ≤ u+h from by omega)]
    by_cases hu : n ≤ u
    · rw [min_eq_left hu, sub_self]
    rw [min_eq_right (le_of_not_ge hu)]
    have hset : ((Icc 1 n).filter (fun p => p%h = k%h)) =
        ((Icc 1 u).filter (fun p => p%h = k%h)) := by
      ext p
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨hp, hpn⟩, hpmod⟩
        have hpu : p ≤ u := by
          by_contra hlt
          have hc : u ≡ p [MOD h] := hm.trans hpmod.symm
          have hdiv := (Nat.modEq_iff_dvd' (show u ≤ p by omega)).mp hc
          have hle := Nat.le_of_dvd (show 0 < p-u by omega) hdiv
          omega
        exact ⟨⟨hp, hpu⟩, hpmod⟩
      · rintro ⟨⟨hp,hpu⟩,hpmod⟩
        exact ⟨⟨hp, by omega⟩,hpmod⟩
    unfold ap
    rw [hset, sub_self]

theorem path_diff (f : ℕ → ℝ) (n k h q : ℕ) (hh : 0 < h) (hq : 0 < q) :
    path f n k h q - path f n k h (q-1) =
      if k+h*q ≤ n then f (k+h*q) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  exact path_succ f n k h m hh

/-- A pointwise bound, summing only over q. -/
theorem progression_block {f : ℕ → ℝ} (support : ∀ p, ¬ Nat.Prime p → f p = 0)
    {n k h Q : ℕ} (hn : 0 < n) (hk : k ≤ n) (hh : 0 < h) (hQ : 0 < Q)
    {B : ℝ} (hB : 0 ≤ B) (bound : Prefix f n h B) :
    |∑ q ∈ Ioc Q (2*Q), step f n k h q| ≤ |f k| * (8*Q/n) * B := by
  by_cases hcop : k.Coprime h
  · have hmod : (k%h).Coprime h := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
      exact hcop.symm
    have hp : ∀ q, Q ≤ q → |path f n k h q| ≤ B :=
      fun _ _ => bound _ (Nat.mod_lt _ hh) hmod _ (min_le_left _ _)
    have hterm : ∀ q ∈ Ioc Q (2*Q), step f n k h q =
        f k * (recip n k q * (path f n k h q - path f n k h (q-1))) := by
      intro q hq
      rw [path_diff _ _ _ _ _ hh (hQ.trans (mem_Ioc.mp hq).1)]
      unfold step recip
      split <;> ring
    rw [sum_congr rfl hterm, ← mul_sum, abs_mul]
    have hab : Q ≤ 2*Q := by omega
    have h1 := abel (recip n k) (path f n k h) Q (2*Q) B hab
      (fun q _ => recip_nonneg _ _ _) (fun q hq =>
        recip_mono hk (hQ.trans_le hq) (Nat.le_succ q)) hp
    have h2 := recip_bound hn hk (hQ.trans_le hab)
    calc
      _ ≤ |f k| * (2 * recip n k (2*Q) * B) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |f k| * (2 * (2 * ((2*Q : ℕ) : ℝ) / n) * B) := by gcongr
      _ = _ := by push_cast; ring
  · have hz : ∀ q ∈ Ioc Q (2*Q), step f n k h q = 0 := by
      intro q hq
      unfold step
      split
      · by_cases hkp : k.Prime
        · have hd : k ∣ h := by
            by_contra hx
            exact hcop (hkp.coprime_iff_not_dvd.mpr hx)
          have hpq : 0 < q := hQ.trans (mem_Ioc.mp hq).1
          have hnp : ¬ Nat.Prime (k+h*q) := by
            intro hx
            have hdiv : k ∣ k+h*q := dvd_add (dvd_refl _) (dvd_mul_of_dvd_left hd _)
            have he := (Nat.prime_dvd_prime_iff_eq hkp hx).mp hdiv
            have := Nat.mul_pos hh hpq
            omega
          rw [support _ hnp, mul_zero, zero_div]
        · rw [support _ hkp, zero_mul, zero_div]
      · rfl
    rw [sum_eq_zero hz, abs_zero]
    positivity

def disp (f : ℕ → ℝ) (n q h : ℕ) :=
  ∑ k ∈ (range (n+1)).filter (fun k => k+h*q ≤ n),
     f k * f (k+h*q) / ((fiber n q (k%q)).card : ℝ)

theorem block {f : ℕ → ℝ} (support : ∀ p, ¬ Nat.Prime p → f p = 0)
    {n Q : ℕ} (hn : 0 < n) (hQ : 0 < Q) (J : Finset ℕ) (B : ℕ → ℝ)
    (hj : ∀ h ∈ J, 0 < h) (hb : ∀ h ∈ J, 0 ≤ B h)
    (hp : ∀ h ∈ J, Prefix f n h (B h)) :
    |∑ q ∈ Ioc Q (2*Q), ∑ h ∈ J, disp f n q h| ≤
      (∑ k ∈ range (n+1), |f k|) * (8*Q/n) * (∑ h ∈ J, B h) := by
  rw [sum_comm, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun h hh => ?_
  have he : ∀ q, disp f n q h = ∑ k ∈ range (n+1), step f n k h q := by
    intro q
    unfold disp step
    rw [sum_filter]
  simp_rw [he]
  rw [sum_comm, sum_mul, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun k hk => ?_
  exact progression_block support hn (Nat.le_of_lt_succ (mem_range.mp hk))
    (hj h hh) hQ (hb h hh) (hp h hh)

end GoldbachGL
