import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Varnavides

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Uses the community GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Varnavides.
namespace TileC
open GreenTao Finset Filter Real
open scoped Classical
noncomputable section

def prog {N : ℕ} (l : ℕ) (S : Finset (ZMod N)) (x d : ZMod N) : Prop :=
  ∀ j : ℤ, j.natAbs ≤ l → x+j*d ∈ S

variable {N : ℕ} [NeZero N] {T : Finset (ZMod N)} {l J : ℕ} {ρ : ℝ}

private def ok (ρ : ℝ) (l : ℕ) (T : Finset (ZMod N)) (x d : ZMod N) : ℝ :=
  if 0 < d.val ∧ (100*l:ℝ)*d.val ≤ ρ*N ∧ prog l T x d then 1 else 0

private lemma smallD (hs : ∀ x ∈ T, 50*N ≤ 100*x.val ∧ 100*x.val ≤ 51*N)
    (hρ : 0 < ρ) (hj : l ≤ J) (hb : (100*l:ℝ) ≤ ρ*J)
    (x d : ZMod N) (hp : prog J T x d) (hd : d ≠ 0) (hm : 2*d.val ≤ N) :
    ok ρ l T x d = 1 := by
  have mem (i : ℕ) (hi : i ≤ J) : x+i*d ∈ T := by
    simpa using hp i (by simpa)
  have val (i : ℕ) (hi : i ≤ J) : (x+i*d).val = x.val+i*d.val := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ht := hs _ (mem i (by omega))
      have hu := hs _ (mem (i+1) hi)
      have step : x+((↑(i+1 : ℕ) : ZMod N))*d = x+i*d+d := by push_cast; ring
      rw [step] at hu ⊢
      have hv : (x+i*d).val + d.val < N := by
        by_contra! h
        have := ZMod.val_add_val_of_le (a := x+(i:ZMod N)*d) (b := d) h
        have hN := NeZero.ne N
        omega
      rw [ZMod.val_add_of_lt hv, ih (by omega), Nat.succ_mul, add_assoc]
  have ht := (x+J*d).val_lt
  rw [val J le_rfl] at ht
  have ht' : (J:ℝ)*d.val ≤ N := by exact_mod_cast (show J*d.val ≤ N by omega)
  have hd' := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero d).mp hd)
  exact ite_eq_left ⟨hd', calc
    _ ≤ ρ*J*d.val := mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ _ := by rw [mul_assoc]; gcongr, fun j h => hp j (h.trans hj)⟩

private lemma point (hs : ∀ x ∈ T, 50*N ≤ 100*x.val ∧ 100*x.val ≤ 51*N)
    (hρ : 0 < ρ) (hj : l ≤ J) (hb : (100*l:ℝ) ≤ ρ*J) (x d : ZMod N) :
    (∏ j ∈ range (2*J+1), if x+j*d ∈ T then (1:ℝ) else 0) ≤
      ok ρ l T (x+J*d) d + ok ρ l T (x+J*d) (-d) + (if d = 0 then 1 else 0) := by
  have hn (y : ZMod N) : 0 ≤ ok ρ l T (x+J*d) y := by unfold ok; split <;> norm_num
  by_cases h : ∀ j ∈ range (2*J+1), x+j*d ∈ T
  · rw [prod_eq_one (fun j hj => ite_eq_left (h j hj))]
    by_cases hd : d = 0
    · rw [ite_eq_left hd]; linarith [hn d, hn (-d)]
    rw [ite_eq_right hd]
    have hp : prog J T (x+J*d) d := by
      intro j hj
      have hi := h ((J+j : ℤ).toNat) (mem_range.mpr (by omega))
      have he : (↑(J+j : ℤ).toNat : ZMod N) = J+j := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
        push_cast
        rfl
      rw [he, add_mul, ← add_assoc] at hi
      exact hi
    by_cases hm : 2*d.val ≤ N
    · rw [smallD hs hρ hj hb _ _ hp hd hm]; linarith [hn (-d)]
    · have hp' : prog J T (x+J*d) (-d) := by
        intro j h'
        simpa using hp (-j) (by simpa)
      rw [smallD hs hρ hj hb _ _ hp' (neg_ne_zero.mpr hd) (by rw [ZMod.neg_val, ite_eq_right hd]; omega)]
      linarith [hn d]
  · push Not at h
    obtain ⟨j, hj, hm⟩ := h
    rw [prod_eq_zero hj (ite_eq_right hm)]
    exact add_nonneg (add_nonneg (hn _) (hn _)) (by split <;> norm_num)

private lemma total (hs : ∀ x ∈ T, 50*N ≤ 100*x.val ∧ 100*x.val ≤ 51*N)
    (hρ : 0 < ρ) (hj : l ≤ J) (hb : (100*l:ℝ) ≤ ρ*J) :
    (∑ x : ZMod N, ∑ d : ZMod N,
      ∏ j ∈ range (2*J+1), if x+j*d ∈ T then (1:ℝ) else 0) ≤
      2*(∑ d : ZMod N, ∑ x : ZMod N, ok ρ l T x d) + N := by
  rw [sum_comm]
  calc
    _ ≤ ∑ d : ZMod N, ((∑ x : ZMod N, ok ρ l T x d) +
        (∑ x : ZMod N, ok ρ l T x (-d)) + (if d = 0 then (N:ℝ) else 0)) := by
      refine sum_le_sum fun d _ => ?_
      have tr (a : ZMod N) : (∑ x : ZMod N, ok ρ l T (x+J*d) a) =
          ∑ x : ZMod N, ok ρ l T x a :=
        Equiv.sum_comp (Equiv.addRight ((J:ZMod N)*d)) (fun x => ok ρ l T x a)
      have h := sum_le_sum (s := univ) (fun x _ => point hs hρ hj hb x d)
      rw [sum_add_distrib, sum_add_distrib, tr, tr, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul] at h
      simpa [mul_ite] using h
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib,
        show (∑ d : ZMod N, ∑ x : ZMod N, ok ρ l T x (-d)) =
          ∑ d : ZMod N, ∑ x : ZMod N, ok ρ l T x d from
          Equiv.sum_comp (Equiv.neg (ZMod N)) (fun d => ∑ x : ZMod N, ok ρ l T x d)]
      simp [two_mul]

theorem vapCore (l : ℕ) (hl : 1 ≤ l) (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
      ∀ T : Finset (ZMod N), (∀ x ∈ T, 50*N ≤ 100*x.val ∧ 100*x.val ≤ 51*N) →
        δ*N ≤ (T.card:ℝ) →
        c*N^2 ≤ ∑ d : ZMod N, ∑ x : ZMod N,
          if 0 < d.val ∧ (100*l:ℝ)*d.val ≤ ρ*N ∧ prog l T x d then (1:ℝ) else 0 := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((100*l:ℝ)/ρ)
  let J := max j l
  have hjl : l ≤ J := le_max_right _ _
  have hb : (100*l:ℝ) ≤ ρ*J := by
    rw [mul_comm ρ]
    exact (div_le_iff₀ hρ).mp (hj.le.trans (by exact_mod_cast le_max_left j l))
  obtain ⟨c, K, hc, hv⟩ := varnavides (2*J+1) (by omega) δ hδ
  obtain ⟨R, hR⟩ := exists_nat_gt (2/c)
  refine ⟨c/4, by positivity, max K R, ?_⟩
  intro N _ hn hk T hs ht
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn.pos
  have hN : 2 ≤ (N:ℝ)*c :=
    (div_le_iff₀ hc).mp (hR.le.trans (by exact_mod_cast (show R ≤ N by omega)))
  have h := hv N hn (by omega) (fun x => if x ∈ T then 1 else 0)
    (by intro x; split <;> norm_num) (by
      rw [avg, le_div_iff₀ hp, ← sum_filter]
      simpa using ht)
  rw [apCount, le_div_iff₀ (by positivity)] at h
  have hh := h.trans (total hs hρ hjl hb)
  unfold ok at hh
  linarith [mul_le_mul_of_nonneg_right hN hp.le]

end
end TileC
