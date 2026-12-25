import Conjectures.BenGreen.InverseSieveExceptions.SievePart011

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- SmoothWindow
/-!
All permuted pairs of smooth history weights satisfy the uniform window bounds for comparison.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C P G : Finset ℕ} {B R : ℝ}

variable {L : ℕ} {x x' y y' τ K J : ℝ}
    {u v : Bulk a b n m} {F : Recipe S a b n m α}

variable {e f : Equiv.Perm (Slots n m)} {s t : FrequencyTree S n} {h k : α}

def SmoothRoom (d : Survey S Γ a b m) (K : ℝ) :=
  1 ≤ d.R ∧ 0 < d.T ∧ (16+2*K)*d.T⁻¹ ≤ d.η ∧ 1+(16+2*K) ≤ d.J

lemma Smooth.win_norm (hf : Smooth F L K) (h : α) (s : FrequencyTree S n)
    (e : Equiv.Perm (Slots n m)) (w : Γ) (u : Bulk a b n m) (i : ℕ) :
    ‖F.pack.win h s e w u i‖ ≤ 1 :=
  hf.size _ _ _ _ _

lemma Smooth.win_close (hf : Smooth F L K) (h : α) (s : FrequencyTree S n)
    (e : Equiv.Perm (Slots n m)) (w : Γ) {i j : ℕ} (hτ : 0 ≤ τ)
    (hu : Near u v τ) (hi : |(i:ℝ)-j| ≤ L*τ) :
    ‖F.pack.win h s e w u i - F.pack.win h s e w v j‖ ≤ K*τ :=
  hf.close h s (u ∘ e) (v ∘ e) _ _ _ _ τ hτ (fun l => hu (e l)) hi
    (by rw [sub_self,abs_zero];positivity)

lemma Smooth.regular (hf : Smooth F d.L K) (hψ : Pulsed d) (hK : SmoothRoom d K)
    (h k : α) (s t : FrequencyTree S n) (e f : Equiv.Perm (Slots n m)) :
    d.regular (F.pack.win h s e) (F.pack.win k t f) := by
  intro w
  let W := pairWin d.ψ (F.pack.win h s e) (F.pack.win k t f) w
  obtain ⟨hr,ht,hη,hJ⟩ := hK
  have h₀ := hf.nn
  have hb (u i) : ‖W u i‖ ≤ 1 := by
    dsimp only [W,pairWin]
    rw [hψ.eq]
    exact prod_1 (pulse_norm _ _) (prod_1 (hf.win_norm ..)
      (by rw [RCLike.norm_conj];exact hf.win_norm ..))
  have hc (u v) (i j : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) (hu : Near u v τ)
      (hi : |(i:ℝ)-j| ≤ d.L*τ) : ‖W u i - W v j‖ ≤ (16+2*K)*τ := by
    dsimp only [W,pairWin]
    rw [hψ.eq,hψ.eq]
    refine (norm_diff_three (pulse_norm _ _) (hf.win_norm ..)
      (hf.win_norm ..) (hf.win_norm ..)).trans ?_
    refine (add_le_add (pulse_close hψ.pos hi) (add_le_add
      (hf.win_close h s e w hτ hu hi) (hf.win_close k t f w hτ hu hi))).trans_eq ?_
    ring
  refine ⟨d.Rnn,ht,(by exact le_trans (by positivity) hη),
    (by exact le_trans (by positivity) hJ),fun u i _ => (hb u i).trans hr,?_,?_⟩
  · intro u v huv i _
    exact (hc u v i i _ (by positivity) huv (by rw [sub_self,abs_zero];positivity)).trans hη
  · intro u
    have hL := hψ.pos
    refine le_trans (add_le_add (hb u d.L) (sum_le_sum (g:=fun _ => (16+2*K)*(d.L:ℝ)⁻¹) ?_)) ?_
    · intro i _
      exact hc u u i (i+1) _ (by positivity) (Near.refl _ (by positivity)) (by
        rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hL.ne')]
        push_cast;rw [show (i:ℝ)-(i+1) = -1 by ring];norm_num)
    · rw [sum_const,card_range,nsmul_eq_mul,mul_left_comm,mul_inv_cancel₀
        (Nat.cast_ne_zero.mpr hL.ne'),mul_one]
      exact hJ

end
end Inverse47

-- BulkDrift
/-!
Multiplicative distortion of a bulk product when each of its logarithmic coordinates changes slightly.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C P G : Finset ℕ} {B R : ℝ}

variable {L : ℕ} {x x' y y' τ K J : ℝ}
    {u v : Bulk a b n m} {F : Recipe S a b n m α}

open Sweep
lemma bulkNat_pos (u : Bulk a b n m) : 0 < bulkNat u :=
  prod_pos fun i _ => (primeBand_mem.mp (u i).property).2.2.pos

lemma log_bulk (u : Bulk a b n m) :
    Real.log (bulkNat u) = ∑ i, Real.log (u i).val := by
  rw [bulkNat,Nat.cast_prod,Real.log_prod (fun i _ =>
    Nat.cast_ne_zero.mpr (primeBand_mem.mp (u i).property).2.2.ne_zero)]

lemma Near.log_bound (h : Near u v τ) :
    |Real.log (bulkNat u)-Real.log (bulkNat v)| ≤ Fintype.card (Slots n m)*τ := by
  rw [log_bulk,log_bulk,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

lemma exp_drift (hx : 0 < x) (hy : 0 < y)
    (h : |Real.log x-Real.log y| ≤ K) (hk : K ≤ 1) :
    |x-y| ≤ 2*K*x := by
  rw [abs_sub_comm] at h
  have hv := (Real.abs_exp_sub_one_le (h.trans hk)).trans (mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ 2 by norm_num))
  rw [Real.exp_sub,Real.exp_log hy,Real.exp_log hx,show y/x - 1 = (y-x)/x by rw [sub_div,div_self hx.ne'],
    abs_div,abs_of_pos hx,div_le_iff₀ hx,abs_sub_comm] at hv
  exact hv

lemma Near.product (h : Near u v τ) (hh : Fintype.card (Slots n m)*τ ≤ 1) :
    |(bulkNat u:ℝ) - bulkNat v| ≤ 2*(Fintype.card (Slots n m)*τ)*bulkNat u :=
  exp_drift (Nat.cast_pos.mpr (bulkNat_pos _)) (Nat.cast_pos.mpr (bulkNat_pos _)) h.log_bound hh

lemma Near.left {u v : Bulk a b (n+1) m} (h : Near u v τ) : Near (bulkL u) (bulkL v) τ :=
  fun i => h (.inl i.1,i.2)

lemma Near.right {u v : Bulk a b (n+1) m} (h : Near u v τ) : Near (bulkR u) (bulkR v) τ :=
  fun i => h (.inr i.1,i.2)

end
end Inverse47

-- ScalarDrift
/-!
One side of the restored argument is Lipschitz relative to its size at a single supported point.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C P G : Finset ℕ} {B R : ℝ}

variable {L : ℕ} {x x' y y' τ K J : ℝ}
    {u v : Bulk a b n m} {F : Recipe S a b n m α}

open Sweep

lemma small_motion {a b L M : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (h : |a-b| ≤ 2*(M*τ)*a) (hx : |x'| ≤ 2*L) (hd : |x-x'| ≤ L*τ) :
    |x*a - x'*b| ≤ (1+4*M)*a*(L*τ) := by
  rw [show x*a-x'*b = (x-x')*a + x'*(a-b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha]
  exact (add_le_add (mul_le_mul_of_nonneg_right hd ha)
    (mul_le_mul hx h (abs_nonneg _) (by positivity))).trans_eq (by ring)

lemma bulk_motion (h : Near u v τ) (hh : Fintype.card (Slots n m)*τ ≤ 1)
    (ht' : τ ≤ 1) (hx : |x| ≤ L) (hd : |x-x'| ≤ L*τ) (q : ℕ) :
    |x*((q:ℝ)*bulkNat u) - x'*(q*(bulkNat v:ℝ))| ≤
      (1+4*(Fintype.card (Slots n m):ℝ))*(q*(bulkNat u:ℝ))*(L*τ) := by
  refine small_motion (by positivity) (by positivity) ?_ ?_ hd
  · rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg q),mul_left_comm _ (q:ℝ)]
    exact mul_le_mul_of_nonneg_left (h.product hh) (by positivity)
  · have hx' := (abs_sub_abs_le_abs_sub x' x).trans ((abs_sub_comm _ _).trans_le hd)
    nlinarith [Nat.cast_nonneg (α:=ℝ) L]

lemma one_motion (h : Near u v τ) (hh : Fintype.card (Slots n m)*τ ≤ 1)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hx : |x| ≤ L) (hd : |x-x'| ≤ L*τ)
    {q U : ℕ} (hq : q*(bulkNat u:ℝ) ≤ R*U) {j : ℤ} (hj : |(j:ℝ)| ≤ J) :
    |(j:ℝ)*x*((q:ℝ)*bulkNat u) - j*x'*(q*(bulkNat v:ℝ))| ≤
      J*((1+4*(Fintype.card (Slots n m):ℝ))*(R*U)*(L*τ)) := by
  rw [mul_assoc,mul_assoc (j:ℝ) x',←mul_sub,abs_mul]
  refine mul_le_mul hj ((bulk_motion h hh ht' hx hd q).trans ?_) (abs_nonneg _)
    ((abs_nonneg _).trans hj)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity)

end
end Inverse47

-- RestoreDrift
/-!
Pointwise motion of the integer restoration formula on the real extension. Only one of the two nearby tuples needs the balance bound.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C P G : Finset ℕ} {B R : ℝ}

variable {L : ℕ} {x x' y y' τ K J : ℝ}
    {u v : Bulk a b n m} {F : Recipe S a b n m α}

open Sweep
variable {p : Pieces} {z z' : Bulk a b (n+1) m} {s : FrequencyTree S (n+1)}
    {G : Recipe S a b n m α}

def motionCost (n m N : ℕ) (R : ℝ) :=
  2*(N:ℝ)*(1+4*(Fintype.card (Slots n m):ℝ))*R

lemma Survey.real_freq (d : Survey S Γ a b m) (j : S) : |(j.val:ℝ)| ≤ d.N := by
  simpa only [Nat.cast_natAbs,Int.cast_abs] using
    (Nat.cast_le (α:=ℝ)).mpr (d.freq.size _ j.property).2

lemma Survey.real_floor (d : Survey S Γ a b m) (j : S) : 1 ≤ |(j.val:ℝ)| := by
  simpa only [Nat.cast_one,Nat.cast_natAbs,Int.cast_abs] using (Nat.cast_le (α:=ℝ)).mpr
    (Int.natAbs_pos.mpr (d.freq.size _ j.property).1)

lemma restore_close (d : Survey S Γ a b m) (s : FrequencyTree S (n+1))
    (hu : 0 < massOf p.U)
    (hl : massOf p.L * (bulkNat (bulkL z):ℝ) ≤ R * massOf p.U)
    (hr : massOf p.R * (bulkNat (bulkR z):ℝ) ≤ R * massOf p.U)
    (hz : Near z z' τ) (hM : Fintype.card (Slots n m)*τ ≤ 1)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hx : |x| ≤ L) (hy : |y| ≤ L)
    (hd : |x-x'| ≤ L*τ) (he : |y-y'| ≤ L*τ) :
    |Recipe.raisedAt p s z x y - Recipe.raisedAt p s z' x' y'| ≤
      L*(motionCost n m d.N R * τ) := by
  have h₁ := one_motion hz.right hM ht ht' hy he hr (d.real_freq (frequencyRoot n s.2.1))
  have h₂ := one_motion hz.left hM ht ht' hx hd hl (d.real_freq (frequencyRoot n s.2.2))
  have hb : (massOf p.U:ℝ) ≤ |(s.1.val:ℝ)*massOf p.U| := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ massOf p.U by positivity)]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (d.real_floor _)
  have hk : 0 ≤ R := nonneg_of_mul_nonneg_left ((by positivity : (0:ℝ) ≤
    massOf p.L*(bulkNat (bulkL z):ℝ)).trans hl) (Nat.cast_pos.mpr hu)
  unfold Recipe.raisedAt restore
  rw [← sub_div,abs_div,div_le_iff₀ ((Nat.cast_pos.mpr hu).trans_le hb),
    sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (by unfold motionCost;positivity))
  unfold motionCost;exact le_of_eq (by ring)

end
end Inverse47

-- MergeDrift
/-!
The normalized weight of the merged packet is Lipschitz. The upper balance estimate is used only where one of the two weights survives.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C P G : Finset ℕ} {B R : ℝ}

variable {L : ℕ} {x x' y y' τ K J : ℝ}
    {u v : Bulk a b n m} {F : Recipe S a b n m α}

open Sweep
variable {p : Pieces} {z z' : Bulk a b (n+1) m} {s : FrequencyTree S (n+1)}
    {G : Recipe S a b n m α}

def stretches (n m N : ℕ) (R : ℝ) := 1 + Fintype.card (Slots n m) + motionCost n m N R

def BalancedMerge (F G : Recipe S a b n m α) (p : Pieces) (L : ℕ) (R : ℝ) :=
  ∀ h s z x y, (Recipe.merge p (pulse L) F G).test h s z x y ≠ 0 →
    |x| ≤ L ∧ |y| ≤ L ∧
      massOf p.L * (bulkNat (bulkL z):ℝ) ≤ R * massOf p.U ∧
      massOf p.R * (bulkNat (bulkR z):ℝ) ≤ R * massOf p.U

lemma merge_norm (hf : Smooth F L K) (hg : Smooth G L K)
    (p : Pieces) (h : α × α) (s : FrequencyTree S (n+1)) (z : Bulk a b (n+1) m) (x y : ℝ) :
    ‖(Recipe.merge p (pulse L) F G).test h s z x y‖ ≤ 1 := by
  dsimp only [Recipe.merge]
  split
  · exact prod_1 (pulse_norm _ _) (prod_1 (hf.size ..)
      (by rw [RCLike.norm_conj];exact hg.size ..))
  · simp

lemma merge_diff (hL : 0 < L) (hf : Smooth F L K) (hg : Smooth G L K)
    (h : α × α) (ht : 0 ≤ τ) (hz : Near z z' τ)
    (hx : |x-x'| ≤ L*τ) (hy : |y-y'| ≤ L*τ)
    (hp : |Recipe.raisedAt p s z x y - Recipe.raisedAt p s z' x' y'| ≤ L*τ) :
    ‖(Recipe.merge p (pulse L) F G).test h s z x y -
      (Recipe.merge p (pulse L) F G).test h s z' x' y'‖ ≤ (16+2*K)*τ := by
  dsimp only [Recipe.merge]
  split
  · refine (norm_diff_three (pulse_norm L (Recipe.raisedAt p s z x y))
      (hf.size h.1 s.2.1 (bulkL z) _ x) (hf.size h.1 s.2.1 (bulkL z') _ x')
      (hg.size h.2 s.2.2 (bulkR z') _ y')).trans ?_
    refine (add_le_add (pulse_close hL hp) (add_le_add
      (hf.close h.1 s.2.1 _ _ _ _ _ _ τ ht hz.left hp hx)
      (hg.close h.2 s.2.2 _ _ _ _ _ _ τ ht hz.right hp hy))).trans_eq ?_
    ring
  · rw [sub_zero,norm_zero];have := hf.nn;positivity

lemma merge_diff_on (d : Survey S Γ a b m) (hL : 0 < L)
    (hf : Smooth F L K) (hg : Smooth G L K) (hb : BalancedMerge F G p L R)
    (hr : 0 ≤ R) (hu : 0 < massOf p.U)
    (h : α × α) (ht : 0 ≤ τ) (hz : Near z z' τ)
    (hx : |x-x'| ≤ L*τ) (hy : |y-y'| ≤ L*τ)
    (hn : (Recipe.merge p (pulse L) F G).test h s z x y ≠ 0) :
    ‖(Recipe.merge p (pulse L) F G).test h s z x y -
      (Recipe.merge p (pulse L) F G).test h s z' x' y'‖ ≤ (16+2*K)*stretches n m d.N R * τ := by
  let W := stretches n m d.N R
  have hm : 0 ≤ motionCost n m d.N R := by unfold motionCost;positivity
  have hw : 1 ≤ W := by unfold W stretches;linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Slots n m))]
  have hτ : τ ≤ W*τ := le_mul_of_one_le_left ht hw
  rw [mul_assoc (16+2*K)]
  by_cases hh : W*τ ≤ 1
  · have hv : Fintype.card (Slots n m)*τ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by unfold W stretches;linarith) ht).trans hh
    obtain ⟨h₁,h₂,hl,hk⟩ := hb _ _ _ _ _ hn
    refine merge_diff hL hf hg h (ht.trans hτ) (hz.grow hτ)
      (hx.trans (mul_le_mul_of_nonneg_left hτ (by positivity)))
      (hy.trans (mul_le_mul_of_nonneg_left hτ (by positivity))) ?_
    refine (restore_close d s hu hl hk hz hv ht (hτ.trans hh) h₁ h₂ hx hy).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by unfold stretches;linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Slots n m))])
      ht) (by positivity)
  · have hk := hf.nn
    refine (norm_sub_le _ _).trans ((add_le_add (merge_norm (L:=L) hf hg p h s z x y)
      (merge_norm (L:=L) hf hg p h s z' x' y')).trans ?_)
    exact (show (1:ℝ)+1 ≤ 16+2*K by linarith).trans
      (le_mul_of_one_le_right (by positivity) (le_of_not_ge hh))


lemma stretches_ge (n m N : ℕ) (hr : 0 ≤ R) : 1 ≤ stretches n m N R := by
  have hm : 0 ≤ motionCost n m N R := by unfold motionCost;positivity
  unfold stretches
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Slots n m))]

lemma Smooth.merge (d : Survey S Γ a b m) (hL : 0 < L)
    (hf : Smooth F L K) (hg : Smooth G L K) (hb : BalancedMerge F G p L R)
    (hr : 0 ≤ R) (hu : 0 < massOf p.U) :
    Smooth (Recipe.merge p (pulse L) F G) L ((16+2*K)*stretches n m d.N R) := by
  have hw := zero_le_one.trans (stretches_ge n m d.N hr)
  have hk := hf.nn
  refine ⟨by positivity,merge_norm hf hg p,?_⟩
  intro h s z z' x x' y y' τ ht hz hx hy
  by_cases hp : (Recipe.merge p (pulse L) F G).test h s z x y = 0
  · by_cases hp' : (Recipe.merge p (pulse L) F G).test h s z' x' y' = 0
    · rw [hp,hp',sub_zero,norm_zero];positivity
    rw [norm_sub_rev]
    exact merge_diff_on d hL hf hg hb hr hu h ht hz.symm
      ((abs_sub_comm _ _).trans_le hx) ((abs_sub_comm _ _).trans_le hy) hp'
  exact merge_diff_on d hL hf hg hb hr hu h ht hz hx hy hp

lemma Smooth.mono (hf : Smooth F L K) (hk : K ≤ J) : Smooth F L J := by
  refine ⟨hf.nn.trans hk,hf.size,?_⟩
  intro h s z z' x x' y y' τ ht hz hx hy
  exact (hf.close h s z z' x x' y y' τ ht hz hx hy).trans
    (mul_le_mul_of_nonneg_right hk ht)

lemma Law.toNonempty (μ : Law β) : Nonempty β := by
  obtain ⟨x,_,_⟩ := exists_ne_zero_of_sum_ne_zero (μ.total.trans_ne one_ne_zero)
  exact ⟨x⟩

lemma Smooth.gather {W : β → Recipe S a b n m α} (μ : Law β) (ρ : Law α)
    (hf : ∀ i, Smooth (W i) L K) : Smooth (Recipe.gather μ ρ W) L K := by
  obtain ⟨i⟩ := μ.toNonempty
  exact ⟨(hf i).nn, fun h => (hf h.1).size h.2,fun h => (hf h.1).close h.2⟩

end
end Inverse47

-- Row
/-!
Free prime groups and their doubling. Regrouping preserves the original product law even for choices with collisions.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


structure RoundBox where
  D : PrimeBox
  U : PrimeBox
  d : ℝ
  u : ℝ
  e : ℝ

namespace RoundBox

abbrev box (g : RoundBox) := g.D.add g.U
def twice (g : RoundBox) : RoundBox :=
  ⟨g.D.add g.D,g.U.add g.U,g.d+g.d,g.u+g.u,g.e+g.e⟩

def pool : List RoundBox → PrimeBox
  | [] => PrimeBox.nil
  | g::gs => g.box.add (pool gs)

abbrev swell (gs : List RoundBox) := gs.map twice

def unzip : (gs : List RoundBox) → (pool (swell gs)).Ω → ((pool gs).Ω × (pool gs).Ω)
  | [],_ => ((),())
  | _::gs,z =>
    let y := unzip gs z.2
    (((z.1.1.1,z.1.2.1),y.1),((z.1.1.2,z.1.2.2),y.2))

def zip : (gs : List RoundBox) → (pool gs).Ω → (pool gs).Ω → (pool (swell gs)).Ω
  | [],_,_ => ()
  | _::gs,x,y => (((x.1.1,y.1.1),(x.1.2,y.1.2)),zip gs x.2 y.2)

variable (gs : List RoundBox)

lemma unzip_zip (x y : (pool gs).Ω) : unzip gs (zip gs x y) = (x,y) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (((x.1.1,x.1.2),(unzip gs (zip gs x.2 y.2)).1),
      ((y.1.1,y.1.2),(unzip gs (zip gs x.2 y.2)).2)) = (x,y)
    rw [ih];rfl

lemma zip_unzip (z : (pool (swell gs)).Ω) :
    zip gs (unzip gs z).1 (unzip gs z).2 = z := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [unzip,zip]
    exact congrArg (fun v => (z.1,v)) (ih z.2)

def paired : (pool (swell gs)).Ω ≃ (pool gs).Ω × (pool gs).Ω where
  toFun := unzip gs
  invFun z := zip gs z.1 z.2
  left_inv := zip_unzip gs
  right_inv z := unzip_zip gs z.1 z.2

lemma unzip_wt (z : (pool (swell gs)).Ω) :
    (pool (swell gs)).prior.wt z =
      (pool gs).prior.wt (unzip gs z).1 * (pool gs).prior.wt (unzip gs z).2 := by
  induction gs with
  | nil => exact (one_mul (1:ℝ)).symm
  | cons g gs ih =>
    rw [unzip]
    change (g.D.prior.wt z.1.1.1 * g.D.prior.wt z.1.1.2 *
      (g.U.prior.wt z.1.2.1 * g.U.prior.wt z.1.2.2)) * (pool (swell gs)).prior.wt z.2 =
      (g.D.prior.wt z.1.1.1 * g.U.prior.wt z.1.2.1 * (pool gs).prior.wt (unzip gs z.2).1) *
      (g.D.prior.wt z.1.1.2 * g.U.prior.wt z.1.2.2 * (pool gs).prior.wt (unzip gs z.2).2)
    rw [ih];ring

lemma unzip_integral (f : ((pool gs).Ω × (pool gs).Ω) → ℂ) :
    (pool (swell gs)).prior.integral (fun z => f (unzip gs z)) =
    ((pool gs).prior.prod (pool gs).prior).integral f := by
  unfold Law.integral
  exact Fintype.sum_equiv (paired gs) _ _ fun z => by rw [unzip_wt];rfl

end RoundBox

end
end Inverse47

-- RowValues
/-!
Regrouping preserves both the set of values and the number of labels.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


namespace RoundBox
open PrimeBox
variable (g : RoundBox) (gs : List RoundBox)

lemma values_cons (z : (pool (g::gs)).Ω) :
    (pool (g::gs)).values z = g.D.values z.1.1 ∪ g.U.values z.1.2 ∪
      (pool gs).values z.2 := by
  refine (values_add g.box (pool gs) z.1 z.2).trans ?_
  exact congrArg (fun v => v ∪ (pool gs).values z.2)
    (values_add g.D g.U z.1.1 z.1.2)

lemma total_cons (z : (pool (g::gs)).Ω) :
    (pool (g::gs)).total z = g.D.total z.1.1 * g.U.total z.1.2 *
      (pool gs).total z.2 := by
  refine (total_add g.box (pool gs) z.1 z.2).trans ?_
  exact congrArg (fun v => v * (pool gs).total z.2)
    (total_add g.D g.U z.1.1 z.1.2)

lemma count_cons : (pool (g::gs)).count = g.D.count + g.U.count + (pool gs).count := by
  rw [pool,box,count_add,count_add]

lemma count_swell : (pool (swell gs)).count = (pool gs).count + (pool gs).count := by
  induction gs with
  | nil => simp only [swell,List.map_nil,pool,nil_count,Nat.zero_add]
  | cons g gs ih =>
    change (pool (g.twice::swell gs)).count = _
    rw [count_cons,count_cons,ih]
    simp only [twice,count_add]
    omega

lemma values_zip (x y : (pool gs).Ω) :
    (pool (swell gs)).values (zip gs x y) = (pool gs).values x ∪ (pool gs).values y := by
  induction gs with
  | nil =>
    change PrimeBox.nil.values () = PrimeBox.nil.values () ∪ PrimeBox.nil.values ()
    rw [nil_values,union_empty]
  | cons g gs ih =>
    change (pool (g.twice::swell gs)).values
      (((x.1.1,y.1.1),(x.1.2,y.1.2)),zip gs x.2 y.2) = _
    refine (values_cons g.twice (swell gs)
      (((x.1.1,y.1.1),(x.1.2,y.1.2)),zip gs x.2 y.2)).trans ?_
    rw [values_cons g gs x,values_cons g gs y]
    change (g.D.add g.D).values (x.1.1,y.1.1) ∪
      (g.U.add g.U).values (x.1.2,y.1.2) ∪ (pool (swell gs)).values (zip gs x.2 y.2) = _
    rw [values_add,values_add,ih]
    ac_rfl

lemma values_unzip (z : (pool (swell gs)).Ω) :
    (pool (swell gs)).values z =
      (pool gs).values (unzip gs z).1 ∪ (pool gs).values (unzip gs z).2 := by
  rw [←values_zip,zip_unzip]

end RoundBox

end
end Inverse47

-- Stages
/-!
Separate spent spectators, internal histories and unspent groups. Exposing a head group gives a Sweep with independent fixed and free priors.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}

structure Stage (S : Finset ℤ) (a b n m : ℕ) (P X Y : PrimeBox) where
  W : P.Ω → Y.Ω → Recipe S a b n m X.Ω

namespace Stage

def base (P Y : PrimeBox) (p : P.Ω) (y : Y.Ω) := P.values p ∪ Y.values y

def live (a b : ℕ) (P Y : PrimeBox) (p : P.Ω) (y : Y.Ω) :=
  (base P Y p y ∪ primeBand a b) \ P.values p

def value (d : Survey S Γ a b m) (F : Stage S a b n m P X Y) :=
  P.prior.integral fun p => Y.prior.integral fun y =>
    (F.W p y).pack.eta d (base P Y p y) (live a b P Y p y)

variable (F : Stage S a b n m P X (g.box.add T))

def branch (F : Stage S a b n m P X (g.box.add T)) (l : g.box.Ω) (z : (P.add T).Ω) :=
  F.W z.1 (l,z.2)

def sweep (F : Stage S a b n m P X (g.box.add T)) : Sweep S a b n m X.Ω g.box.Ω (P.add T).Ω where
  fixed := g.box.prior
  free := (P.add T).prior
  held l := g.D.values l.1
  pivot l := g.U.values l.2
  rest := (P.add T).values
  sleep z := P.values z.1
  F l z := (F.branch l z).pack

lemma base_head (p : P.Ω) (l : g.box.Ω) (y : T.Ω) :
    base P (g.box.add T) p (l,y) = F.sweep.C l (p,y) := by
  change P.values p ∪ (g.box.add T).values (l,y) =
    g.D.values l.1 ∪ (g.U.values l.2 ∪ (P.add T).values (p,y))
  rw [PrimeBox.values_add,PrimeBox.values_add,
    PrimeBox.values_add P T p y]
  ac_rfl

lemma live_head (p : P.Ω) (l : g.box.Ω) (y : T.Ω) :
    live a b P (g.box.add T) p (l,y) = F.sweep.G l (p,y) := by
  rw [live,base_head F]
  rfl

lemma value_head (d : Survey S Γ a b m) :
    F.value d = F.sweep.eta d := by
  simp only [value,PrimeBox.add,Law.prod_integral]
  rw [P.prior.integral_comm]
  simp_rw [base_head F,live_head F]
  change _ = g.box.prior.integral (fun l => (P.prior.prod T.prior).integral _)
  simp_rw [Law.prod_integral,P.prior.integral_comm g.U.prior]
  rfl

end Stage

end
end Inverse47

-- Advance
/-!
Collect two branches and the compensation choice. The surviving outer sets agree with the parent's sets.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}

abbrev spent (g : RoundBox) (P : PrimeBox) := g.D.add (P.add P)
abbrev history (g : RoundBox) (X : PrimeBox) := g.U.add (X.add X)

namespace Stage
variable (F : Stage S a b n m P X (g.box.add (pool gs)))

def junction (d : Survey S Γ a b m) (F : Stage S a b n m P X (g.box.add T)) (q : g.D.Ω)
    (v w : (P.add T).Ω) :=
  Recipe.gather g.U.prior (X.prior.prod X.prior)
    (fun u => F.sweep.gluedFamily d F.branch (q,u) v w)

def advance (d : Survey S Γ a b m) (F : Stage S a b n m P X (g.box.add (pool gs))) :
    Stage S a b (n+1) m (spent g P) (history g X) (pool (swell gs)) where
  W r y :=
    let z := unzip gs y
    F.junction d r.1 (r.2.1,z.1) (r.2.2,z.2)

lemma base_next (r : (spent g P).Ω) (y : (pool (swell gs)).Ω) (u : g.U.Ω) :
    base (spent g P) (pool (swell gs)) r y =
      (F.sweep.join (r.1,u) (r.2.1,(unzip gs y).1) (r.2.2,(unzip gs y).2)).parent := by
  change (g.D.add (P.add P)).values (r.1,r.2.1,r.2.2) ∪ (pool (swell gs)).values y =
    g.D.values r.1 ∪ ((P.add (pool gs)).values (r.2.1,(unzip gs y).1) ∪
      (P.add (pool gs)).values (r.2.2,(unzip gs y).2))
  rw [PrimeBox.values_add g.D (P.add P) r.1 (r.2.1,r.2.2),
    PrimeBox.values_add P P r.2.1 r.2.2]
  simp only [PrimeBox.values_add,values_unzip]
  ac_rfl

lemma sleep_next (r : (spent g P).Ω) (v w : (pool gs).Ω) (u : g.U.Ω) :
    (spent g P).values r = F.sweep.newP (r.1,u) (r.2.1,v) (r.2.2,w) := by
  simp only [spent,PrimeBox.values_add g.D (P.add P) r.1 r.2,
    PrimeBox.values_add P P r.2.1 r.2.2]
  rfl

lemma live_next (r : (spent g P).Ω) (y : (pool (swell gs)).Ω) (u : g.U.Ω) :
    live a b (spent g P) (pool (swell gs)) r y =
      F.sweep.newG (r.1,u) (r.2.1,(unzip gs y).1) (r.2.2,(unzip gs y).2) := by
  rw [live,F.base_next r y u,F.sleep_next r (unzip gs y).1 (unzip gs y).2 u]
  rfl

end Stage

end
end Inverse47

-- Reshape
/-!
Gathering and regrouping are exact inside the new value.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}

namespace Stage
variable {F : Stage S a b n m P X (g.box.add (pool gs))}

lemma reshape (g : RoundBox) (gs : List RoundBox) (P : PrimeBox)
    (f : g.box.Ω → (P.add (pool gs)).Ω → (P.add (pool gs)).Ω → ℂ) :
    (spent g P).prior.integral (fun r => (pool (swell gs)).prior.integral (fun y =>
      g.U.prior.integral fun u =>
        f (r.1,u) (r.2.1,(unzip gs y).1) (r.2.2,(unzip gs y).2))) =
    g.box.prior.integral (fun l => (P.add (pool gs)).prior.integral (fun v =>
      (P.add (pool gs)).prior.integral fun w => f l v w)) := by
  have hr (r : (spent g P).Ω) := unzip_integral gs (fun z =>
    g.U.prior.integral fun u => f (r.1,u) (r.2.1,z.1) (r.2.2,z.2))
  simp_rw [hr]
  simp only [Law.prod_integral]
  simp_rw [(pool gs).prior.integral_comm g.U.prior,P.prior.integral_comm g.U.prior]
  simp_rw [P.prior.integral_comm (pool gs).prior]

def Accounted (F : Stage S a b n m P X Y) :=
  ∀ p y, Recipe.Account X (F.W p y)

lemma Accounted.draw (h : F.Accounted) (d : Survey S Γ a b m) (l : g.box.Ω)
    (v w : (P.add (pool gs)).Ω) :
    (F.sweep.gluedFamily d F.branch l v w).draw = X.prior.prod X.prior := by
  change (F.W v.1 (l,v.2)).draw.prod (F.W w.1 (l,w.2)).draw = _
  rw [(h _ _).law,(h _ _).law]

lemma Accounted.eta_next (h : F.Accounted) (d : Survey S Γ a b m)
    (r : (spent g P).Ω) (y : (pool (swell gs)).Ω) :
    ((F.advance d).W r y).pack.eta d (base (spent g P) (pool (swell gs)) r y)
      (live a b (spent g P) (pool (swell gs)) r y) =
    g.U.prior.integral (fun u =>
      let v := (r.2.1,(unzip gs y).1)
      let w := (r.2.2,(unzip gs y).2)
      (F.sweep.gluedPack d F.branch (r.1,u) v w).eta d
        (F.sweep.join (r.1,u) v w).parent (F.sweep.newG (r.1,u) v w)) := by
  dsimp only [advance,junction]
  rw [Recipe.gather_eta (fun u => h.draw d (r.1,u) _ _)]
  refine congrArg g.U.prior.integral (funext fun u => ?_)
  rw [F.base_next r y u,F.live_next r y u]
  rfl

theorem Accounted.value_next (h : F.Accounted) (d : Survey S Γ a b m) :
    (F.advance d).value d = F.sweep.nextTotal d (F.sweep.gluedPack d F.branch) := by
  rw [value]
  simp_rw [h.eta_next d]
  exact reshape g gs P (fun l v w => (F.sweep.gluedPack d F.branch l v w).eta d
    (F.sweep.join l v w).parent (F.sweep.newG l v w))

end Stage

end
end Inverse47

-- AdvanceAccount
/-!
Accounting for internal histories propagates. The comparison conditions of a gathered packet apply to each slice separately.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}

namespace Stage
variable {F : Stage S a b n m P X (g.box.add (pool gs))}

lemma Accounted.advance (h : F.Accounted) (d : Survey S Γ a b m) :
    (F.advance d).Accounted := by
  intro r y
  let v : (P.add (pool gs)).Ω := (r.2.1,(unzip gs y).1)
  let w : (P.add (pool gs)).Ω := (r.2.2,(unzip gs y).2)
  refine Recipe.Account.gather (X:=X) (Y:=g.U)
    (F:=fun u => F.sweep.gluedFamily d F.branch (r.1,u) v w) ?_ ?_
  · intro u k
    rw [pivots]
    change g.U.values u ∪ (pivots n ((F.W v.1 ((r.1,u),v.2)).parts k.1) ∪
      pivots n ((F.W w.1 ((r.1,u),w.2)).parts k.2)) = _
    rw [(h _ _).primes,(h _ _).primes]
  · intro u k
    exact Nat.mul_le_mul (g.U.mass_le u) (Nat.mul_le_mul
      ((h v.1 ((r.1,u),v.2)).scale k.1) ((h w.1 ((r.1,u),w.2)).scale k.2))

end Stage

lemma Recipe.sound_slice {W : β → Recipe S a b n m α} {μ : Law β} {ρ : Law α}
    {Q : Finset ℕ} (h : (Recipe.gather μ ρ W).pack.Sound d C Q G) (u : β) :
    (W u).pack.Sound d C Q G := by
  exact ⟨h.calm,fun i j => h.valid (u,i) (u,j),fun i j => h.smooth (u,i) (u,j)⟩

namespace Stage
variable {F : Stage S a b n m P X (g.box.add (pool gs))}

def Sound (d : Survey S Γ a b m) (F : Stage S a b n m P X Y) :=
  ∀ p y, (F.W p y).pack.Sound d (base P Y p y) (P.values p) (live a b P Y p y)

lemma Sound.slice (h : (F.advance d).Sound d) (l : g.box.Ω)
    (v w : (P.add (pool gs)).Ω) :
    (F.sweep.gluedPack d F.branch l v w).Sound d (F.sweep.join l v w).parent
      (F.sweep.newP l v w) (F.sweep.newG l v w) := by
  have ha := h (l.1,v.1,w.1) (zip gs v.2 w.2)
  rw [F.base_next _ _ l.2,F.live_next _ _ l.2,F.sleep_next _ v.2 w.2 l.2] at ha
  simp only [advance,junction,unzip_zip] at ha
  exact Recipe.sound_slice ha l.2

end Stage

end
end Inverse47

-- ReserveMore
/-!
Extension of the reserved set and the arithmetic requirements at a valid junction.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}
variable {A H Q Q' : Finset ℕ} {V : SplitTree n}

lemma Reserved.change (h : Reserved n A V) (hf : Disjoint (pivots n V) C) :
    Reserved n C V := by
  induction n generalizing C A with
  | zero => trivial
  | succ n ih =>
    rw [Reserved] at h ⊢
    rw [pivots,disjoint_union_left,disjoint_union_left] at hf
    exact ⟨hf.1,ih h.2.1 (disjoint_union_right.mpr
      ⟨h.2.1.free.mono_right subset_union_left,hf.2.1⟩),
      ih h.2.2 (disjoint_union_right.mpr
      ⟨h.2.2.free.mono_right subset_union_left,hf.2.2⟩)⟩

structure TreeFit (d : Survey S Γ a b m) (C Q : Finset ℕ) (V : SplitTree n) : Prop where
  ordered : Arranged d.N d.t n C V
  reserved : Reserved n C V
  spent : dormant n V = Q

lemma TreeFit.combine {p : Pieces} {W : SplitTree n}
    (h : TreeFit d p.sonL Q V) (k : TreeFit d p.sonR Q' W)
    (hl : Q ⊆ p.L) (hr : Q' ⊆ p.R) (ht : d.t ≤ p.D.card)
    (hs : Disjoint p.D (p.U ∪ p.L)) (hs' : Disjoint p.D (p.U ∪ p.R))
    (hu : Disjoint p.U p.L) (hu' : Disjoint p.U p.R)
    (hd : Disjoint p.L p.R)
    (hf : Disjoint (pivots (n+1) (p,V,W)) p.parent) :
    TreeFit d p.parent (p.D ∪ (Q ∪ Q')) (n:=n+1) (p,V,W) := by
  have he : p.parent ∪ p.U = p.sonL ∪ p.sonR := by
    ext z
    simp only [Pieces.parent,Pieces.sonL,Pieces.sonR,mem_union]
    tauto
  have ha := h.ordered.primes
  have hb := k.ordered.primes
  have hp : SafeParts d.N p := by
    refine ⟨he.symm ▸ ha.1.union hb.1,?_,disjoint_union_right.mpr
      ⟨hs.mono_right subset_union_right,hs'.mono_right subset_union_right⟩,hd,?_⟩
    · rw [he]
      intro q hq
      exact (mem_union.mp hq).elim (ha.2 q) (hb.2 q)
    · exact disjoint_union_right.mpr ⟨(hs.mono_right subset_union_left).symm,
        disjoint_union_right.mpr ⟨hu,hu'⟩⟩
  rw [pivots,disjoint_union_left,disjoint_union_left] at hf
  refine ⟨?_,?_,?_⟩
  · rw [Arranged]
    exact ⟨rfl,hp,ht,h.spent.symm ▸ hl,k.spent.symm ▸ hr,h.ordered,k.ordered⟩
  · rw [Reserved]
    refine ⟨hf.1,h.reserved.change (disjoint_union_right.mpr ⟨?_,hf.2.1⟩),
      k.reserved.change (disjoint_union_right.mpr ⟨?_,hf.2.2⟩)⟩
    · exact h.reserved.free.mono_right (Subset.trans subset_union_left subset_union_right)
    · exact k.reserved.free.mono_right (Subset.trans subset_union_left subset_union_right)
  · rw [dormant,h.spent,k.spent]


end
end Inverse47

-- HeadData
/-!
External labels and arithmetic validity are needed only for histories which support nonzero weights.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}

def Recipe.used (F : Recipe S a b n m α) (h : α) :=
  ∃ s z x y, F.test h s z x y ≠ 0

lemma Recipe.of_active {F : Recipe S a b n m α} {h : α} (ha : F.pack.active h) : F.used h := by
  obtain ⟨s,z,x,y,hn⟩ := ha
  exact ⟨s,z,x,y,hn⟩

namespace Stage
variable {F : Stage S a b n m P X (g.box.add T)}

def Structured (d : Survey S Γ a b m) (F : Stage S a b n m P X Y) :=
  ∀ p y h, (F.W p y).used h →
    (P.add Y).clean (p,y) ∧ TreeFit d (base P Y p y) (P.values p) ((F.W p y).parts h)

lemma clean_head {p : P.Ω} {l : g.box.Ω} {y : T.Ω}
    (h : (P.add (g.box.add T)).clean (p,l,y)) :
    g.D.clean l.1 ∧ g.U.clean l.2 ∧ (P.add T).clean (p,y) ∧
    Disjoint (g.D.values l.1) (g.U.values l.2 ∪ (P.add T).values (p,y)) ∧
    Disjoint (g.U.values l.2) ((P.add T).values (p,y)) := by
  rw [PrimeBox.clean_add,PrimeBox.clean_add,PrimeBox.clean_add g.D g.U l.1 l.2] at h
  rw [PrimeBox.values_add g.box T l y,PrimeBox.values_add g.D g.U l.1 l.2] at h
  simp only [disjoint_union_left,disjoint_union_right] at h
  rw [PrimeBox.clean_add,PrimeBox.values_add]
  obtain ⟨hp,⟨⟨hd,hu,hdu⟩,ht,hd',hu'⟩,⟨hpd,hpu⟩,hpt⟩ := h
  exact ⟨hd,hu,⟨hp,ht,hpt⟩,disjoint_union_right.mpr
    ⟨hdu,disjoint_union_right.mpr ⟨hpd.symm,hd'⟩⟩,disjoint_union_right.mpr ⟨hpu.symm,hu'⟩⟩

lemma Structured.head (hs : F.Structured d) (l : g.box.Ω) (z : (P.add T).Ω)
    {h : X.Ω} (ha : (F.branch l z).used h) :
    g.D.clean l.1 ∧ g.U.clean l.2 ∧ (P.add T).clean z ∧
    Disjoint (F.sweep.held l) (F.sweep.pivot l ∪ F.sweep.rest z) ∧
    Disjoint (F.sweep.pivot l) (F.sweep.rest z) ∧
    TreeFit d (F.sweep.C l z) (F.sweep.sleep z) ((F.branch l z).parts h) := by
  obtain ⟨hc,ht⟩ := hs z.1 (l,z.2) h ha
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := clean_head hc
  rw [F.base_head] at ht
  exact ⟨h₁,h₂,h₃,h₄,h₅,ht⟩

lemma Structured.ready (hs : F.Structured d) (hf : F.Sound d) :
    F.sweep.Ready d := by
  refine ⟨?_,?_,?_⟩
  · intro l z
    have h := hf z.1 (l,z.2)
    rw [F.base_head,F.live_head] at h
    exact h
  · rintro ⟨p,y⟩
    change P.values p ⊆ (P.add T).values (p,y)
    rw [PrimeBox.values_add];exact subset_union_left
  · rintro l z ⟨k,hk⟩
    obtain ⟨_,_,_,h₁,h₂,_⟩ := hs.head l z (h:=k) (Recipe.of_active hk)
    exact ⟨h₁,h₂⟩

end Stage

end
end Inverse47

-- CleanNext
/-!
The nonzero part of the merged weight has disjoint sides. This forces all surviving outer prime labels to be distinct.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}

namespace Stage
variable {F : Stage S a b n m P X (g.box.add (pool gs))}

lemma restore_used {p : Pieces} {L : ℕ} {W Z : Recipe S a b n m α}
    {h : α × α} {s : FrequencyTree S (n+1)} {z : Bulk a b (n+1) m} {x y : ℝ}
    (hn : (Recipe.merge p (pulse L) W Z).test h s z x y ≠ 0) :
    let q := Recipe.raisedAt p s z x y
    Disjoint p.L p.R ∧ pulse L q ≠ 0 ∧
      W.test h.1 s.2.1 (bulkL z) q x ≠ 0 ∧ Z.test h.2 s.2.2 (bulkR z) q y ≠ 0 := by
  dsimp only [Recipe.merge] at hn
  split at hn
  · rename_i hd
    simp only [ne_eq,mul_eq_zero,Complex.ofReal_eq_zero,map_eq_zero,not_or] at hn
    exact ⟨hd,hn⟩
  · exact (hn rfl).elim

lemma branch_used {l : g.box.Ω} {v w : (P.add (pool gs)).Ω} {h k : X.Ω}
    (hn : (F.sweep.gluedFamily d F.branch l v w).used (h,k)) :
    Disjoint (F.sweep.rest v) (F.sweep.rest w) ∧
      (F.branch l v).used h ∧ (F.branch l w).used k := by
  obtain ⟨s,z,x,y,he⟩ := hn
  obtain ⟨hd,_,hv,hw⟩ := restore_used (p:=F.sweep.join l v w) (L:=d.L)
    (W:=F.branch l v) (Z:=F.branch l w) (h:=(h,k)) (s:=s) (z:=z) (x:=x) (y:=y) he
  exact ⟨hd,⟨_,_,_,_,hv⟩,⟨_,_,_,_,hw⟩⟩

lemma clean_next (r : (spent g P).Ω) (y : (pool (swell gs)).Ω)
    (u : g.U.Ω) (F : Stage S a b n m P X (g.box.add (pool gs)))
    (hd : g.D.clean r.1)
    (hv : (P.add (pool gs)).clean (r.2.1,(unzip gs y).1))
    (hw : (P.add (pool gs)).clean (r.2.2,(unzip gs y).2))
    (h₁ : Disjoint (g.D.values r.1) ((P.add (pool gs)).values (r.2.1,(unzip gs y).1)))
    (h₂ : Disjoint (g.D.values r.1) ((P.add (pool gs)).values (r.2.2,(unzip gs y).2)))
    (h₃ : Disjoint ((P.add (pool gs)).values (r.2.1,(unzip gs y).1))
      ((P.add (pool gs)).values (r.2.2,(unzip gs y).2))) :
    ((spent g P).add (pool (swell gs))).clean (r,y) := by
  rw [PrimeBox.clean_card,PrimeBox.values_add,PrimeBox.count_add]
  change (base (spent g P) (pool (swell gs)) r y).card = _
  rw [F.base_next r y u]
  change (g.D.values r.1 ∪ ((P.add (pool gs)).values (r.2.1,(unzip gs y).1) ∪
    (P.add (pool gs)).values (r.2.2,(unzip gs y).2))).card = _
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨h₁,h₂⟩),card_union_of_disjoint h₃,
    (g.D.clean_card _).mp hd,(PrimeBox.clean_card _ _).mp hv,(PrimeBox.clean_card _ _).mp hw,
    spent,PrimeBox.count_add,PrimeBox.count_add,PrimeBox.count_add,count_swell]
  omega

end Stage

end
end Inverse47

-- AdvanceTree
/-!
Arithmetic support is stable under the doubling and gathering operation.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}

namespace Stage
variable {F : Stage S a b n m P X (g.box.add (pool gs))}

def Separate (P X Y : PrimeBox) := ∀ p x y, Disjoint (X.values x) (base P Y p y)

lemma sleep_sub (F : Stage S a b n m P X (g.box.add T)) (z : (P.add T).Ω) :
    F.sweep.sleep z ⊆ F.sweep.rest z := by
  change P.values z.1 ⊆ (P.add T).values z
  rw [PrimeBox.values_add P T z.1 z.2];exact subset_union_left

lemma Structured.combine (hs : F.Structured d) (ht : d.t ≤ g.D.count)
    {l : g.box.Ω} {v w : (P.add (pool gs)).Ω} {h k : X.Ω}
    (hn : (F.sweep.gluedFamily d F.branch l v w).used (h,k))
    (hf : Disjoint (pivots (n+1) ((F.sweep.gluedFamily d F.branch l v w).parts (h,k)))
      (F.sweep.join l v w).parent) :
    TreeFit d (F.sweep.join l v w).parent (F.sweep.newP l v w) (n:=n+1)
      ((F.sweep.gluedFamily d F.branch l v w).parts (h,k)) := by
  obtain ⟨hd,hv,hw⟩ := branch_used hn
  obtain ⟨ht₁,_,_,hl,hul,ha⟩ := hs.head l v hv
  obtain ⟨_,_,_,hr,hur,hb⟩ := hs.head l w hw
  exact TreeFit.combine (p:=F.sweep.join l v w) ha hb (F.sleep_sub v) (F.sleep_sub w)
    (ht.trans_eq ((g.D.clean_card _).mp ht₁).symm) hl hr hul hur hd hf

lemma Structured.advance (hs : F.Structured d) (hc : F.Accounted)
    (ht : d.t ≤ g.D.count) (hf : Separate (spent g P) (history g X) (pool (swell gs))) :
    (F.advance d).Structured d := by
  rintro r y ⟨u,h,k⟩ hn
  let l : g.box.Ω := (r.1,u)
  let v : (P.add (pool gs)).Ω := (r.2.1,(unzip gs y).1)
  let w : (P.add (pool gs)).Ω := (r.2.2,(unzip gs y).2)
  change (F.sweep.gluedFamily d F.branch l v w).used (h,k) at hn
  obtain ⟨hd,hv,hw⟩ := branch_used hn
  obtain ⟨ht₁,_,hv',hl,_,_⟩ := hs.head l v hv
  obtain ⟨_,_,hw',hr,_,_⟩ := hs.head l w hw
  refine ⟨clean_next r y u F ht₁ hv' hw' (hl.mono_right subset_union_right)
    (hr.mono_right subset_union_right) hd,?_⟩
  have ha := hf r (u,h,k) y
  rw [←((hc.advance d) r y).primes,F.base_next r y u] at ha
  rw [F.base_next r y u,F.sleep_next r (unzip gs y).1 (unzip gs y).2 u]
  exact hs.combine ht hn ha

end Stage

end
end Inverse47

-- RowPrices
/-!
Log centres and additive error bounds for the remaining labelled groups.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}

def PrimeBox.price (X : PrimeBox) (x : X.Ω) := Real.log (X.total x)

lemma PrimeBox.price_add (X Y : PrimeBox) (x : X.Ω) (y : Y.Ω) :
    (X.add Y).price (x,y) = X.price x + Y.price y := by
  rw [price,total_add,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (X.total_pos x).ne')
    (Nat.cast_ne_zero.mpr (Y.total_pos y).ne')]
  rfl

lemma price_sum {x y z w e f : ℝ} (h : |x-y| ≤ e) (k : |z-w| ≤ f) :
    |x+z-(y+w)| ≤ e+f := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h k)

namespace RoundBox

def target : List RoundBox → ℝ
  | [] => 0
  | g::gs => g.d + g.u + target gs

def spread : List RoundBox → ℝ
  | [] => 0
  | g::gs => g.e + g.e + spread gs

def aligned : (gs : List RoundBox) → (pool gs).Ω → Prop
  | [],_ => True
  | g::gs,y => |g.D.price y.1.1 - g.d| ≤ g.e ∧ |g.U.price y.1.2 - g.u| ≤ g.e ∧ aligned gs y.2

variable (gs : List RoundBox)

lemma target_swell : target (swell gs) = target gs + target gs := by
  induction gs with
  | nil => simp [target,swell]
  | cons g gs ih =>
    change target (g.twice::swell gs) = _
    rw [target,target,ih]
    unfold twice;dsimp;ring

lemma spread_swell : spread (swell gs) = spread gs + spread gs := by
  induction gs with
  | nil => simp [spread,swell]
  | cons g gs ih =>
    change spread (g.twice::swell gs) = _
    rw [spread,spread,ih]
    unfold twice;dsimp;ring

lemma price_cons (g : RoundBox) (z : (pool (g::gs)).Ω) :
    (pool (g::gs)).price z = g.D.price z.1.1 + g.U.price z.1.2 + (pool gs).price z.2 := by
  refine (PrimeBox.price_add g.box (pool gs) z.1 z.2).trans ?_
  exact congrArg (fun v => v + (pool gs).price z.2) (PrimeBox.price_add g.D g.U z.1.1 z.1.2)

lemma aligned.fits {gs : List RoundBox} {y : (pool gs).Ω} (h : aligned gs y) :
    |(pool gs).price y - target gs| ≤ spread gs := by
  induction gs with
  | nil =>
    change |Real.log (PrimeBox.nil.total ()) - 0| ≤ 0
    simp [PrimeBox.nil_total]
  | cons g gs ih =>
    rw [price_cons,target,spread]
    obtain ⟨hd,hu,ht⟩ := h
    exact price_sum (price_sum hd hu) (ih ht)

lemma aligned.zip {gs : List RoundBox} {x y : (pool gs).Ω}
    (h : aligned gs x) (k : aligned gs y) : aligned (swell gs) (RoundBox.zip gs x y) := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨hd,hu,ht⟩ := h
    obtain ⟨hd',hu',ht'⟩ := k
    refine ⟨?_,?_,ih ht ht'⟩
    · change |(g.D.add g.D).price (x.1.1,y.1.1) - (g.d+g.d)| ≤ g.e+g.e
      rw [PrimeBox.price_add];exact price_sum hd hd'
    · change |(g.U.add g.U).price (x.1.2,y.1.2) - (g.u+g.u)| ≤ g.e+g.e
      rw [PrimeBox.price_add];exact price_sum hu hu'

lemma aligned.unzip {gs : List RoundBox} {y : (pool (swell gs)).Ω}
    (h : aligned gs (RoundBox.unzip gs y).1) (k : aligned gs (RoundBox.unzip gs y).2) :
    aligned (swell gs) y := by
  simpa only [zip_unzip] using h.zip k

end RoundBox

end
end Inverse47

-- StageScale
/-!
Deterministic propagation of the size, frequency and slope budgets. Convert a log comparison into the two multiplicative bounds needed at a step.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}
open Sweep

structure Scale where
  A : ℝ
  E : ℝ
  V : ℝ
  K : ℝ

namespace Scale
variable (c : Scale) (g : RoundBox) (gs : List RoundBox)

def gap := c.A + target gs - g.u
def slack := c.E + RoundBox.spread gs + g.e
def upper := Real.exp (c.gap g gs + c.slack g gs)
def lower := Real.exp (c.gap g gs - c.slack g gs)

def rise (n m N : ℕ) : Scale where
  A := g.d + (c.A+c.A)
  E := g.e + (c.E+c.E)
  V := 32*c.V*c.upper g gs
  K := (16+2*c.K)*stretches n m N (c.upper g gs)

lemma upper_pos : 0 < c.upper g gs := Real.exp_pos _
lemma lower_pos : 0 < c.lower g gs := Real.exp_pos _

end Scale

def spentPrice (P : PrimeBox) (p : P.Ω) (z : Bulk a b n m) :=
  P.price p + Real.log (bulkNat z)

lemma spentPrice_add (p : P.Ω) (q : Y.Ω) (z : Bulk a b n m) :
    spentPrice (P.add Y) (p,q) z = spentPrice P p z + Y.price q := by
  rw [spentPrice,PrimeBox.price_add,spentPrice];ring

lemma spentPrice_spent (r : (spent g P).Ω) (z : Bulk a b (n+1) m) :
    spentPrice (spent g P) r z = g.D.price r.1 +
      (spentPrice P r.2.1 (bulkL z) + spentPrice P r.2.2 (bulkR z)) := by
  have hb : bulkNat z = bulkNat (bulkL z) * bulkNat (bulkR z) := by
    simpa only [unmerge,bulkNat] using (merge_prod (fun i : primeBand a b => i.val) (bulkL z) (bulkR z))
  simp only [spentPrice]
  rw [hb,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (bulkNat_pos _).ne')
    (Nat.cast_ne_zero.mpr (bulkNat_pos _).ne')]
  rw [PrimeBox.price_add g.D (P.add P) r.1 r.2,PrimeBox.price_add P P r.2.1 r.2.2]
  ring

lemma spentPrice_mass {p : P.Ω} (hp : P.clean p) (z : Bulk a b n m) :
    Real.exp (spentPrice P p z) = massOf (P.values p) * (bulkNat z:ℝ) := by
  rw [spentPrice,PrimeBox.price,Real.exp_add,Real.exp_log (Nat.cast_pos.mpr (P.total_pos _)),
    Real.exp_log (Nat.cast_pos.mpr (bulkNat_pos _)),P.mass_clean hp]

variable {c : Scale}

lemma price_range {l : g.box.Ω} {v : (P.add (pool gs)).Ω} {z : Bulk a b n m}
    (hc : (P.add (pool gs)).clean v) (hu : g.U.clean l.2)
    (ha : |spentPrice P v.1 z - c.A| ≤ c.E) (ht : aligned gs v.2)
    (hw : |g.U.price l.2 - g.u| ≤ g.e) :
    let U := massOf (g.U.values l.2)
    let Y := massOf ((P.add (pool gs)).values v) * (bulkNat z:ℝ)
    c.lower g gs * U ≤ Y ∧ Y ≤ c.upper g gs * U := by
  dsimp only
  rw [←spentPrice_mass hc,g.U.mass_clean hu]
  have hb : (g.U.total l.2:ℝ) = Real.exp (g.U.price l.2) :=
    (Real.exp_log (Nat.cast_pos.mpr (g.U.total_pos _))).symm
  rw [hb,Scale.lower,Scale.upper,←Real.exp_add,←Real.exp_add,Real.exp_le_exp,Real.exp_le_exp,
    spentPrice_add (P:=P) (Y:=pool gs) v.1 v.2]
  have hm := (abs_le.mp ht.fits)
  rw [abs_le] at ha hw
  unfold Scale.gap Scale.slack
  constructor <;> linarith

end
end Inverse47

-- RaisedBound
/-!
Control the new root using the support of the restored modulus. The same real estimate will also apply to the exact integer switch.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}
open Sweep

variable {L V U l r x y q o j k : ℝ}

lemma restore_bound (hL : 0 < L) (hU : 0 < U) (hq : L ≤ 16*q)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hl' : l ≤ R*U) (hr' : r ≤ R*U)
    (hx : |x| ≤ L) (hy : |y| ≤ L) (hj : |j| ≤ V) (hk : |k| ≤ V)
    (he : o*U*q = j*y*r-k*x*l) : |o| ≤ 32*V*R := by
  have hv := (abs_nonneg _).trans hj
  have h₁ : |j*y*r| ≤ V*L*(R*U) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hr]
    exact mul_le_mul (mul_le_mul hj hy (abs_nonneg _) hv) hr' hr (by positivity)
  have h₂ : |k*x*l| ≤ V*L*(R*U) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hl]
    exact mul_le_mul (mul_le_mul hk hx (abs_nonneg _) hv) hl' hl (by positivity)
  have h₃ := (congrArg abs he).trans_le ((abs_sub _ _).trans (add_le_add h₁ h₂))
  rw [abs_mul,abs_mul,abs_of_pos hU,abs_of_pos (show 0 < q by linarith)] at h₃
  apply le_of_mul_le_mul_right _ (show 0 < U*L by positivity)
  refine le_trans (show |o| * (U*L) ≤ 16*(|o| * U*q) by
    linear_combination |o| * U * hq) ?_
  linear_combination 16 * h₃

lemma raised_bound {L : ℕ} {s : FrequencyTree S (n+1)} {p : Pieces} {z : Bulk a b (n+1) m}
    (d : Survey S Γ a b m) (hL : 0 < L) (hu : 0 < massOf p.U)
    (hq : pulse L (Recipe.raisedAt p s z x y) ≠ 0)
    (hl : massOf p.L * (bulkNat (bulkL z):ℝ) ≤ R * massOf p.U)
    (hr : massOf p.R * (bulkNat (bulkR z):ℝ) ≤ R * massOf p.U)
    (hx : |x| ≤ L) (hy : |y| ≤ L)
    (hj : |((frequencyRoot n s.2.1).val:ℝ)| ≤ V)
    (hk : |((frequencyRoot n s.2.2).val:ℝ)| ≤ V) : |(s.1.val:ℝ)| ≤ 32*V*R := by
  refine restore_bound (Nat.cast_pos.mpr hL) (Nat.cast_pos.mpr hu)
    (pulse_support hL hq).2.2 (by positivity) (by positivity) hl hr hx hy hj hk ?_
  have ho : s.1.val ≠ 0 := (d.freq.size _ s.1.property).1
  rw [Recipe.raisedAt,restore,mul_div_cancel₀ _ (by positivity)]

end
end Inverse47

-- Tuned
/-!
Compact real support and logarithmic balance for active branch samples.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}
open Sweep
variable {c : Scale}

namespace Stage
variable {F : Stage S a b n m P X (g.box.add (pool gs))}
    {l : g.box.Ω} {v w : (P.add (pool gs)).Ω} {z : Bulk a b n m} {s : FrequencyTree S n}
    {h k : X.Ω} {x y : ℝ}

structure Located (c : Scale) (gs : List RoundBox) (P : PrimeBox) (L : ℕ)
    (p : P.Ω) (q : (pool gs).Ω) (s : FrequencyTree S n) (z : Bulk a b n m) (x y : ℝ) : Prop where
  left : |x| ≤ L
  right : |y| ≤ L
  root : |((frequencyRoot n s).val:ℝ)| ≤ c.V
  near : |spentPrice P p z - c.A| ≤ c.E
  centred : aligned gs q

def Tuned (d : Survey S Γ a b m) (c : Scale) (gs : List RoundBox)
    (F : Stage S a b n m P X (pool gs)) :=
  ∀ p q h s z x y, (F.W p q).test h s z x y ≠ 0 → Located c gs P d.L p q s z x y

structure Held (d : Survey S Γ a b m) (c : Scale) (g : RoundBox) (gs : List RoundBox)
    (P : PrimeBox) (l : g.box.Ω) (v : (P.add (pool gs)).Ω) (s : FrequencyTree S n)
    (z : Bulk a b n m) (y : ℝ) : Prop where
  right : |y| ≤ d.L
  root : |((frequencyRoot n s).val:ℝ)| ≤ c.V
  near : |spentPrice P v.1 z - c.A| ≤ c.E
  spectator : |g.D.price l.1 - g.d| ≤ g.e
  centred : aligned gs v.2
  lo : c.lower g gs * massOf (g.U.values l.2) ≤
    massOf ((P.add (pool gs)).values v)*(bulkNat z:ℝ)
  hi : massOf ((P.add (pool gs)).values v)*(bulkNat z:ℝ) ≤
    c.upper g gs * massOf (g.U.values l.2)

lemma held (hs : F.Structured d) (ht : Tuned d c (g::gs) F)
    (hn : (F.branch l v).test h s z x y ≠ 0) :
    Held d c g gs P l v s z y := by
  have hh := ht v.1 (l,v.2) h s z x y hn
  obtain ⟨hd,hu,ha⟩ := hh.centred
  obtain ⟨_,hk,hv,_⟩ := hs.head l v (h:=h) ⟨s,z,x,y,hn⟩
  obtain ⟨h₁,h₂⟩ := price_range (l:=l) (c:=c) (gs:=gs) (P:=P) hv hk hh.near ha hu
  exact ⟨hh.right,hh.root,hh.near,hd,ha,h₁,h₂⟩

end Stage

end
end Inverse47

-- StagePair
/-!
Balance at a nonzero pair gives a uniform estimate for the new slope.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}
open Sweep
variable {c : Scale}

namespace Stage
variable {F : Stage S a b n m P X (g.box.add (pool gs))}
    {l : g.box.Ω} {v w : (P.add (pool gs)).Ω} {z : Bulk a b (n+1) m} {s : FrequencyTree S (n+1)}
    {h k : X.Ω} {x y : ℝ}

lemma mass_pos (F : Stage S a b n m P X (g.box.add T)) (l : g.box.Ω) : 0 < F.sweep.mass l :=
  massOf_pos (g.U.primes l.2)

lemma held_pair (hs : F.Structured d) (ht : Tuned d c (g::gs) F)
    (hn : (F.sweep.gluedFamily d F.branch l v w).test (h,k) s z x y ≠ 0) :
    pulse d.L (Recipe.raisedAt (F.sweep.join l v w) s z x y) ≠ 0 ∧
    Held d c g gs P l v s.2.1 (bulkL z) x ∧ Held d c g gs P l w s.2.2 (bulkR z) y := by
  obtain ⟨_,hq,hv,hw⟩ := restore_used (p:=F.sweep.join l v w) (L:=d.L)
    (W:=F.branch l v) (Z:=F.branch l w) (h:=(h,k)) (s:=s) (z:=z) (x:=x) (y:=y) hn
  exact ⟨hq,held hs ht hv,held hs ht hw⟩

lemma balanced (hs : F.Structured d) (ht : Tuned d c (g::gs) F) (l : g.box.Ω)
    (v w : (P.add (pool gs)).Ω) :
    BalancedMerge (F.branch l v) (F.branch l w) (F.sweep.join l v w) d.L (c.upper g gs) := by
  rintro ⟨h,k⟩ s z x y hn
  obtain ⟨_,hl,hr⟩ := held_pair (l:=l) (v:=v) (w:=w) (h:=h) (k:=k) (s:=s)
    (z:=z) (x:=x) (y:=y) hs ht hn
  exact ⟨hl.right,hr.right,hl.hi,hr.hi⟩

def Regular (d : Survey S Γ a b m) (c : Scale) (F : Stage S a b n m P X Y) :=
  ∀ p q, Smooth (F.W p q) d.L c.K

lemma Regular.advance (hr : F.Regular d c) (hs : F.Structured d) (ht : Tuned d c (g::gs) F)
    (hL : 0 < d.L) :
    (F.advance d).Regular d (c.rise g gs n m d.N) := by
  intro r y
  let v : (P.add (pool gs)).Ω := (r.2.1,(unzip gs y).1)
  let w : (P.add (pool gs)).Ω := (r.2.2,(unzip gs y).2)
  refine Smooth.gather (W:=fun u => F.sweep.gluedFamily d F.branch (r.1,u) v w)
    g.U.prior (X.prior.prod X.prior) ?_
  intro u
  exact Smooth.merge d hL (hr v.1 ((r.1,u),v.2)) (hr w.1 ((r.1,u),w.2))
    (balanced hs ht (r.1,u) v w) (c.upper_pos g gs).le (F.mass_pos (r.1,u))

end Stage

end
end Inverse47

-- AdvanceTuned
/-!
The new root cutoff and the logarithmic support survive merging. This closes the induction on all the support and regularity properties.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}
open Sweep
variable {c : Scale}

namespace Stage
variable {F : Stage S a b n m P X (g.box.add (pool gs))}
    {l : g.box.Ω} {v w : (P.add (pool gs)).Ω} {z : Bulk a b (n+1) m} {s : FrequencyTree S (n+1)}
    {h k : X.Ω} {x y : ℝ}

lemma Tuned.advance (ht : Tuned d c (g::gs) F) (hs : F.Structured d) (hL : 0 < d.L) :
    Tuned d (c.rise g gs n m d.N) (swell gs) (F.advance d) := by
  rintro r y ⟨u,h,k⟩ s z x x' hn
  let l : g.box.Ω := (r.1,u)
  let v : (P.add (pool gs)).Ω := (r.2.1,(unzip gs y).1)
  let w : (P.add (pool gs)).Ω := (r.2.2,(unzip gs y).2)
  change (F.sweep.gluedFamily d F.branch l v w).test (h,k) s z x x' ≠ 0 at hn
  obtain ⟨hq,hl,hr⟩ := held_pair hs ht hn
  refine ⟨hl.right,hr.right,?_,?_,aligned.unzip hl.centred hr.centred⟩
  · exact raised_bound (p:=F.sweep.join l v w) (s:=s) (z:=z) (V:=c.V) (R:=c.upper g gs)
      d hL (F.mass_pos l) hq hl.hi hr.hi hl.right hr.right hl.root hr.root
  · rw [spentPrice_spent]
    exact price_sum hl.spectator (price_sum hl.near hr.near)

end Stage

structure Checked (d : Survey S Γ a b m) (c : Scale) (gs : List RoundBox)
    (F : Stage S a b n m P X (pool gs)) : Prop where
  account : F.Accounted
  tree : F.Structured d
  tuned : Stage.Tuned d c gs F
  smooth : F.Regular d c

theorem Checked.advance {F : Stage S a b n m P X (g.box.add (pool gs))}
    (h : Checked d c (g::gs) F) (hL : 0 < d.L) (ht : d.t ≤ g.D.count)
    (hf : Stage.Separate (spent g P) (history g X) (pool (swell gs))) :
    Checked d (c.rise g gs n m d.N) (swell gs) (F.advance d) :=
  ⟨h.account.advance d,h.tree.advance h.account ht hf,
    h.tuned.advance h.tree hL,h.smooth.advance h.tree h.tuned hL⟩

end
end Inverse47

-- BranchPrice
/-!
A coefficient that survives the arithmetic filters inherits both ratio estimates and its actual root bound.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}
open Sweep
variable {c : Scale}

namespace Stage
variable {F : Stage S a b n m P X (g.box.add (pool gs))}
    {l : g.box.Ω} {v w : (P.add (pool gs)).Ω} {z : Bulk a b n m} {s : FrequencyTree S n}
    {h k : X.Ω} {x y : ℝ}

variable {i : ℕ} {r r' : Item Γ a b n m S (P.add (pool gs)).Ω}

def unitPrice (F : Stage S a b n m P X (g.box.add T)) (r : Item Γ a b n m S (P.add T).Ω) :=
  massOf (F.sweep.rest r.1) * (bulkNat r.2.2.2:ℝ)

structure ItemData (F : Stage S a b n m P X (g.box.add (pool gs)))
    (d : Survey S Γ a b m) (c : Scale) (l : g.box.Ω)
    (r : Item Γ a b n m S (P.add (pool gs)).Ω) : Prop where
  clean : (P.add (pool gs)).clean r.1
  root : |(Sweep.freq r:ℝ)| ≤ c.V
  short : |(r.2.2.1.val.size:ℝ)| ≤ d.L
  lo : c.lower g gs * F.sweep.mass l ≤ F.unitPrice r
  hi : F.unitPrice r ≤ c.upper g gs * F.sweep.mass l
  size : (F.sweep.size r:ℝ) = r.2.2.1.val.size * F.unitPrice r

lemma item_data (h : Checked d c (g::gs) F) (ha : F.sweep.Ready d)
    (hn : F.sweep.coeff d l i r ≠ 0) : F.ItemData d c l r := by
  obtain ⟨k,s,ht,he⟩ := Packet.choose_term hn
  have hp := (Packet.live_term ht).2.1
  have hv := held h.tree h.tuned (l:=l) (v:=r.1) (h:=k) (z:=r.2.2.2) (s:=s)
    (x:=i) (y:=r.2.2.1.val.size) hp
  obtain ⟨_,_,hc,_⟩ := h.tree.head l r.1 (h:=k) ⟨s,r.2.2.2,i,r.2.2.1.val.size,hp⟩
  refine ⟨hc,?_,hv.right,hv.lo,hv.hi,?_⟩
  · unfold Sweep.freq
    rw [←he];exact hv.root
  · rw [ha.expand_size hn,unitPrice,Nat.cast_mul,Nat.cast_mul,mul_assoc]

lemma item_floor (h : Checked d c (g::gs) F) (ha : F.sweep.Ready d)
    (hb : ∀ y : Γ, (d.L:ℝ) ≤ 8*y.val.size) (hr : r ∈ F.sweep.validItems d l) :
    (P.add (pool gs)).clean r.1 ∧
      c.lower g gs / 8 * ((F.sweep.mass l:ℝ)*d.L) ≤ F.sweep.size r := by
  obtain ⟨_,i,e,hn⟩ := mem_filter.mp hr
  have hv := item_data h ha hn
  refine ⟨hv.clean,?_⟩
  have he : F.sweep.size (reindex e r) = F.sweep.size r :=
    congrArg Prod.snd (F.sweep.key_invariant e r)
  rw [←he,hv.size]
  have hc := c.lower_pos g gs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv.lo (by positivity))
  linear_combination c.lower g gs * (F.sweep.mass l:ℝ) / 8 *
    hb (reindex e r).2.2.1

end Stage

end
end Inverse47

-- StageSwitch
/-!
All nonzero integer reversals fall into the new signed frequency range. Distinctness is imposed only on valid samples in the diagonal estimate.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}
open Sweep
variable {c : Scale}

namespace Stage
variable {F : Stage S a b n m P X (g.box.add (pool gs))}
    {l : g.box.Ω} {v w : (P.add (pool gs)).Ω} {z : Bulk a b n m} {s : FrequencyTree S n}
    {h k : X.Ω} {x y : ℝ}

variable {i : ℕ} {r r' : Item Γ a b n m S (P.add (pool gs)).Ω}

lemma switch_root (h : F.ItemData d c l r) (k : F.ItemData d c l r') (hψ : Pulsed d)
    (hp : d.ψ i ≠ 0) {j : ℤ} (he : switchCell (F.sweep.mass l) (F.sweep.diff r r') i j) :
    |(j:ℝ)| ≤ 32*c.V*c.upper g gs := by
  rw [hψ.eq] at hp
  have hq := (pulse_support hψ.pos hp).2.2
  have hl : 0 ≤ F.unitPrice r := by unfold unitPrice;positivity
  have hr : 0 ≤ F.unitPrice r' := by unfold unitPrice;positivity
  refine restore_bound (Nat.cast_pos.mpr hψ.pos) (Nat.cast_pos.mpr (F.mass_pos l))
    hq hl hr h.hi k.hi h.short k.short h.root k.root ?_
  have hb := congrArg (fun j : ℤ => (j:ℝ)) he.2.symm
  dsimp only [Sweep.diff] at hb
  push_cast at hb
  rw [h.size,k.size] at hb
  simpa only [mul_assoc] using hb

def Inside (S : Finset ℤ) (V : ℝ) := ∀ j : ℤ, j ≠ 0 → |(j:ℝ)| ≤ V → j ∈ S

lemma within (h : Checked d c (g::gs) F) (ha : F.sweep.Ready d) (hψ : Pulsed d)
    (hi : Inside S (32*c.V*c.upper g gs)) : F.sweep.Within d := by
  intro l
  refine ⟨F.mass_pos l,?_⟩
  intro r r' i _ hp hr hr' j hj he
  exact hi j hj (switch_root (item_data h ha hr) (item_data h ha hr') hψ hp he)

def freeLoss (c : Scale) (g : RoundBox) (gs : List RoundBox) (P : PrimeBox)
    (a b n m : ℕ) (K B : ℝ) :=
  loss a b n m (P.add (pool gs)).count K B (c.lower g gs / 8)

lemma fibre (h : Checked d c (g::gs) F) (ha : F.sweep.Ready d) (hc : Cover d B)
    (hb : ∀ y : Γ, (d.L:ℝ) ≤ 8*y.val.size)
    (hf : ∀ z, Disjoint ((P.add (pool gs)).values z) (primeBand a b))
    {K : ℝ} (hk : 0 ≤ K) (hw : (P.add (pool gs)).Cap K) :
    FiberLoss d F.sweep (freeLoss c g gs P a b n m K B) := by
  let Y := P.add (pool gs)
  exact ha.fibre_loss hc F.mass_pos Y.prime Y.inject hf
    (fun l r hr => (Y.mass_clean (item_floor h ha hb hr).1).symm)
    hk hw.mass (div_pos (c.lower_pos g gs) (by norm_num))
    (fun l r hr => (item_floor h ha hb hr).2)

end Stage

end
end Inverse47

-- StageFrame
/-!
Stage hypotheses independent of the actual weights, sufficient to apply the comparison and bound the averaged energy.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}
open Sweep
variable {c : Scale}

variable {M K J W : ℝ} {F : Stage S a b n m P X (pool gs)}

open Stage
structure Frame (d : Survey S Γ a b m) (c : Scale) (n : ℕ) (P X Y : PrimeBox)
    (K M : ℝ) : Prop where
  quiet : ∀ p q, d.admissible (P.values p) (Stage.live a b P Y p q)
  compare : ∀ p q (u v : Assignment S n m), Compatible d.N d.t (base P Y p q) (P.values p) u v →
    (∃ x, pivots n u.parts = X.values x) → (∃ x, pivots n v.parts = X.values x) →
    d.comparisonOK (base P Y p q) (P.values p) u v
  room : SmoothRoom d c.K
  nn : 0 ≤ K
  sparse : X.Sparse K
  cost : ∀ p q, Recipe.primeBill X.count K *
    d.momentLimit n (base P Y p q) (P.values p) ≤ M

lemma Frame.sound (h : Frame d c n P X (pool gs) K M)
    (hf : Checked d c gs F) (hψ : Pulsed d) : F.Sound d := by
  intro p q
  refine ⟨h.quiet p q,?_,fun i j _ _ => (hf.smooth p q).regular hψ h.room i j⟩
  intro i j hi hj s t e f
  have hi' := (hf.tree p q i (Recipe.of_active hi)).2
  have hj' := (hf.tree p q j (Recipe.of_active hj)).2
  exact h.compare p q _ _ ⟨⟨hi'.ordered,hi'.reserved⟩,⟨hj'.ordered,hj'.reserved⟩,
    hi'.spent,hj'.spent⟩ ⟨i,(hf.account p q).primes i⟩ ⟨j,(hf.account p q).primes j⟩

lemma Frame.bound (h : Frame d c n P X (pool gs) K M) (hf : Checked d c gs F)
    (p : P.Ω) (q : (pool gs).Ω) :
    (F.W p q).pack.bill * d.momentLimit n (base P (pool gs) p q) (P.values p) ≤ M :=
  (mul_le_mul_of_nonneg_right ((hf.account p q).bill h.sparse h.nn)
    (d.moment_nn _ _ _)).trans (h.cost p q)

theorem Frame.terminal (h : Frame d c n P X (pool gs) K M)
    (hf : Checked d c gs F) (hψ : Pulsed d) (hc : Cover d B) :
    ‖F.value d‖^2 ≤ S.card * (B*4*B)*M := by
  unfold Stage.value
  refine (P.prior.jensen _).trans (P.prior.avg_le fun p => ?_)
  refine ((pool gs).prior.jensen _).trans ((pool gs).prior.avg_le fun q => ?_)
  have hb := hc.nn
  exact ((h.sound hf hψ p q).terminal_bound hc).trans
    (mul_le_mul_of_nonneg_left (h.bound hf p q) (by positivity))

end
end Inverse47

-- StageTransfer
/-!
The whole finite step, including the real support and the entire internal and outer priors. No new packet or frequency support hypothesis is required.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}
open Sweep
variable {c : Scale}

variable {M K J W : ℝ} {F : Stage S a b n m P X (g.box.add (pool gs))}

open Stage

structure Platform (d : Survey S Γ a b m) (B : ℝ) : Prop where
  cover : Cover d B
  pulse : Pulsed d
  floor : ∀ y : Γ, (d.L:ℝ) ≤ 8*y.val.size

structure Passage (d : Survey S Γ a b m) (c : Scale) (g : RoundBox) (gs : List RoundBox)
    (P X : PrimeBox) (J : ℝ) : Prop where
  many : d.t ≤ g.D.count
  separate : Separate (spent g P) (history g X) (pool (swell gs))
  width : Inside S (32*c.V*c.upper g gs)
  avoid : ∀ v, Disjoint ((P.add (pool gs)).values v) (primeBand a b)
  cap : (P.add (pool gs)).Cap J
  nn : 0 ≤ J

lemma Passage.advance (hp : Passage d c g gs P X J) (hb : Platform d B)
    (hf : Checked d c (g::gs) F) :
    Checked d (c.rise g gs n m d.N) (swell gs) (F.advance d) :=
  hf.advance hb.cover.pos hp.many hp.separate

lemma Frame.cost_head (h : Frame d c n P X (pool (g::gs)) K M)
    (hf : Checked d c (g::gs) F) (l : g.box.Ω) (v : (P.add (pool gs)).Ω) :
    (F.sweep.F l v).bill * d.momentLimit n (F.sweep.C l v) (F.sweep.sleep v) ≤ M := by
  have h₁ := h.bound hf v.1 (l,v.2)
  rw [←F.base_head v.1 l v.2]
  exact h₁

def tax (g : RoundBox) (B : ℝ) := 4*2^g.U.count*B

theorem Passage.transfer (hp : Passage d c g gs P X J) (hb : Platform d B)
    (hf : Checked d c (g::gs) F) (h : Frame d c n P X (pool (g::gs)) K M)
    (hy : (F.advance d).Sound d) :
    ‖F.value d‖^2 ≤ tax g B * (freeLoss c g gs P a b n m J B * M + ‖(F.advance d).value d‖) := by
  have ha := hf.tree.ready (h.sound hf hb.pulse)
  have hw := Stage.within hf ha hb.pulse hp.width
  have hl := Stage.fibre hf ha hb.cover hb.floor hp.avoid hp.nn hp.cap
  have hg (l : g.box.Ω) := make_glued (W:=F.branch) hb.pulse (F.mass_pos l)
    (fun _ _ => rfl) (hy.slice l)
  rw [F.value_head, hf.account.value_next]
  exact ha.transfer hw hg hb.cover (fun l => g.U.count_le l.2) hl (h.cost_head hf)

end
end Inverse47

-- Iteration
/-!
Finite iteration by induction on a list of quantitative estimates. The induction conclusion includes soundness, which supplies comparison hypotheses for individual slices of the preceding join.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C G : Finset ℕ} {B R : ℝ}

open RoundBox
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox}
open Sweep
variable {c : Scale}

variable {M K J W : ℝ} {F : Stage S a b n m P X (pool gs)}

open Stage

inductive Itinerary (d : Survey S Γ a b m) (B K : ℝ) :
    Scale → ℕ → List RoundBox → PrimeBox → PrimeBox → ℝ → Prop
  | finish {c : Scale} {n : ℕ} {P X : PrimeBox} {M A : ℝ}
      (frame : Frame d c n P X (pool []) K M)
      (pos : 0 ≤ A)
      (small : S.card * (B*4*B)*M ≤ A^2) : Itinerary d B K c n [] P X A
  | step {c : Scale} {n : ℕ} {g : RoundBox} {gs : List RoundBox} {P X : PrimeBox}
      {M J A A' : ℝ}
      (frame : Frame d c n P X (pool (g::gs)) K M)
      (pass : Passage d c g gs P X J)
      (pos : 0 ≤ A)
      (small : tax g B * (freeLoss c g gs P a b n m J B * M + A') ≤ A^2)
      (next : Itinerary d B K (c.rise g gs n m d.N) (n+1) (swell gs) (spent g P) (history g X) A') :
      Itinerary d B K c n (g::gs) P X A

theorem Itinerary.control {A : ℝ} (h : Itinerary d B K c n gs P X A)
    (hb : Platform d B) (hf : Checked d c gs F) :
    F.Sound d ∧ ‖F.value d‖ ≤ A := by
  induction h with
  | finish h hp hs =>
    exact ⟨h.sound hf hb.pulse,le_of_sq_le_sq ((h.terminal hf hb.pulse hb.cover).trans hs) hp⟩
  | @step c n g gs P X M J A A' h p hp hs hn ih =>
    change Stage S a b n m P X (g.box.add (pool gs)) at F
    obtain ⟨h₁,h₂⟩ := ih (p.advance hb hf)
    refine ⟨h.sound hf hb.pulse,le_of_sq_le_sq ((p.transfer hb hf h h₁).trans ?_) hp⟩
    have hh : 0 ≤ tax g B := by have := hb.cover.nn;unfold tax;positivity
    exact (mul_le_mul_of_nonneg_left (add_le_add_right h₂ _) hh).trans hs

theorem Itinerary.contradiction {A : ℝ} (h : Itinerary d B K c n gs P X A)
    (hb : Platform d B) (hf : Checked d c gs F) (hl : A < ‖F.value d‖) : False :=
  hl.not_ge (h.control hb hf).2

end
end Inverse47

-- ExpRate
/-!
Elementary calculus of explicit exponential bounds, keeping the leading logarithms in the matched permutation probability.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C P : Finset ℕ}
    {x y u v w z p q r s : ℝ}

namespace Rates

lemma up (hx : x ≤ Real.exp u) (hu : u ≤ v) : x ≤ Real.exp v :=
  hx.trans (Real.exp_le_exp.mpr hu)

lemma times (hx : x ≤ Real.exp u) (hy : y ≤ Real.exp v) (hn : 0 ≤ y) :
    x*y ≤ Real.exp (u+v) := by
  rw [Real.exp_add];exact mul_le_mul hx hy hn (Real.exp_pos _).le

lemma power (hx : x ≤ Real.exp u) (hn : 0 ≤ x) (n : ℕ) :
    x^n ≤ Real.exp (n*u) := by
  rw [Real.exp_nat_mul];exact pow_le_pow_left₀ hn hx n

lemma plus (hx : x ≤ Real.exp u) (hy : y ≤ Real.exp u) : x+y ≤ Real.exp (u+1) := by
  rw [Real.exp_add]
  refine (add_le_add hx hy).trans ?_
  rw [←mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le

lemma quotient (hx : x ≤ Real.exp u) (hy : Real.exp v ≤ y) :
    x/y ≤ Real.exp (u-v) := by
  rw [Real.exp_sub]
  exact (div_le_div_of_nonneg_right hx ((Real.exp_pos v).le.trans hy)).trans
    (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hy)

lemma small (h : x ≤ u + 1) : x ≤ Real.exp u := h.trans (Real.add_one_le_exp _)

lemma self (hx : 0 < x) : x ≤ Real.exp (Real.log x) := (Real.exp_log hx).symm.le

lemma from_log (hx : 0 < x) (h : Real.log x ≤ u) : x ≤ Real.exp u := up (self hx) h

lemma one (h : 0 ≤ u) : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr h

lemma two : 2 ≤ Real.exp 1 := small (by norm_num)

lemma product_scaled (h : x * Real.exp v ≤ Real.exp u) : x ≤ Real.exp (u-v) := by
  rw [Real.exp_sub];exact (le_div_iff₀ (Real.exp_pos _)).mpr h

lemma straight {r m : ℕ} (hr : 0 < r) :
    straightRate r m ≤ Real.exp (r*Real.log r + (r:ℝ)*m - r*m*Real.log r) := by
  apply product_scaled
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity : (0:ℝ) < r),
    show (r:ℝ)*m*Real.log r = ((r*m:ℕ):ℝ)*Real.log r by push_cast;rfl,
    Real.exp_nat_mul,Real.exp_log (by positivity : (0:ℝ) < r)]
  have he := Real.pow_div_factorial_le_exp (x:=(r:ℝ)*m) (by positivity) (r*m)
  rw [mul_pow] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  unfold straightRate
  exact le_of_eq (by ring)

end Rates

end
end Inverse47

-- TreeRates
/-!
Exponential estimates for the two independent frequency trees and the contribution of errors uniform in both trees.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C P : Finset ℕ}
    {x y u v w z p q r s : ℝ}

namespace Rates

lemma freq_card (n : ℕ) (hc : (S.card:ℝ) ≤ Real.exp u) :
    (Fintype.card (FrequencyTree S n):ℝ) ≤ Real.exp ((2*(2:ℝ)^n-1)*u) := by
  induction n with
  | zero =>
    change (Fintype.card S:ℝ) ≤ _
    norm_num [Fintype.card_coe];exact hc
  | succ n ih =>
    change (Fintype.card (S × FrequencyTree S n × FrequencyTree S n):ℝ) ≤ _
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe]
    push_cast
    refine (times hc (times ih ih (by positivity)) (by positivity)).trans_eq ?_
    congr 1;ring

lemma freq_volume (n : ℕ) (hc : (S.card:ℝ) ≤ Real.exp u)
    (hu : 0 ≤ u) (hn : (2:ℝ)^n ≤ r) :
    (Fintype.card (FrequencyTree S n):ℝ)^2 ≤ Real.exp (4*r*u) := by
  refine up (power (freq_card n hc) (by positivity) 2) ?_
  push_cast;rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hu

lemma normLimit_eq (d : Survey S Γ a b m) (n : ℕ) (C P : Finset ℕ) :
    d.normLimit n C P =
      (Fintype.card (FrequencyTree S n):ℝ)^2*d.err +
      d.rates C P * (∑ s, ∑ t, freqCharge S d.D d.V n s t) := by
  simp only [Survey.normLimit,Survey.normal,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ←mul_sum]
  ring

lemma card_slots (n m : ℕ) : Fintype.card (Slots n m) = 2^n*m := by
  simp only [Slots,Fintype.card_prod,Fintype.card_fin,card_treeLeafIndex]

lemma charged (d : Survey S Γ a b m) (hs : S = freqSet d.N)
    (hz : 1 ≤ z) (hu : 8*d.D^4*(1+Real.log d.N)^3 ≤ Real.exp z)
    (hv : (d.V:ℝ) ≤ Real.exp (101*z)) (n : ℕ) :
    (∑ s, ∑ t, freqCharge S d.D d.V n s t) ≤ Real.exp (205*(2:ℝ)^n*z) := by
  suffices h : ∀ T : Finset ℤ, T = freqSet d.N → FreqBudget T d.N d.D →
      (∑ s, ∑ t, freqCharge T d.D d.V n s t) ≤ Real.exp (205*(2:ℝ)^n*z) from h S hs d.freq
  rintro T rfl' hf
  rw [rfl'] at hf ⊢
  exact charge_power n hz hf hu hv

end Rates

end
end Inverse47

-- RateData
/-!
Logarithmic scales for the scalar itinerary. The full ordering loss is kept separate from the exponential budget per leaf.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C P : Finset ℕ}
    {x y u v w z p q r s : ℝ}

namespace Rates

def arch (n : ℕ) (z : ℝ) := (2:ℝ)^n*z
def debt (n m : ℕ) := (2:ℝ)^n*m*Real.log ((2:ℝ)^n)
def horizon (k : ℕ) (z : ℝ) := ((2:ℝ)^k)^2*z
def moment (n m : ℕ) (z : ℝ) := Real.exp (240*arch n z-debt n m)
def goal (n : ℕ) (z : ℝ) := Real.exp (5*z-60*arch n z)

lemma r_one (n : ℕ) : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)

lemma arch_le (hn : n ≤ k) (hz : 0 ≤ z) : arch n z ≤ horizon k z := by
  apply mul_le_mul_of_nonneg_right _ hz
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans
    (by rw [sq]; exact le_mul_of_one_le_right (by positivity) (r_one _))

lemma arch_ge (n : ℕ) (hz : 0 ≤ z) : z ≤ arch n z := le_mul_of_one_le_left hz (r_one _)

lemma debt_le (hn : n ≤ k) (hm : (m:ℝ) ≤ z) : debt n m ≤ horizon k z := by
  have hz := (Nat.cast_nonneg (α:=ℝ) m).trans hm
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  unfold debt horizon
  rw [mul_right_comm,sq]
  exact mul_le_mul (mul_le_mul he ((Real.log_le_self (by positivity)).trans he)
    (Real.log_nonneg (r_one n)) (by positivity)) hm (by positivity) (by positivity)

structure FrequencyRoom (d : Survey S Γ a b m) (k : ℕ) (z : ℝ) : Prop where
  unit : 1 ≤ z
  mil : (m:ℝ) ≤ z
  limit : Real.log ((2:ℝ)^k) ≤ z
  set : S = freqSet d.N
  size : (d.N:ℝ) ≤ Real.exp (510*arch k z)
  cap : (d.V:ℝ) ≤ Real.exp (101*z)
  room : 8*d.D^4*(1+Real.log d.N)^3 ≤ Real.exp z
  err : d.err ≤ Real.exp (-100000*horizon k z)
  calm : (40*d.c)^d.t ≤ Real.exp (-100000*horizon k z)

namespace FrequencyRoom
variable (h : FrequencyRoom d k z)
include h

lemma width : (S.card:ℝ) ≤ Real.exp (511*arch k z) := by
  have ha := h.unit.trans (arch_ge k (zero_le_one.trans h.unit))
  rw [h.set,freqSet_card,Nat.cast_mul,Nat.cast_ofNat]
  exact up (times two h.size (by positivity)) (by linarith)

lemma volume (hn : n ≤ k) :
    (Fintype.card (FrequencyTree S n):ℝ)^2 ≤ Real.exp (3000*horizon k z) := by
  have hz := zero_le_one.trans h.unit
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  refine up (freq_volume n h.width (by unfold arch;positivity) he) ?_
  unfold arch horizon
  nlinarith [show 0 ≤ ((2:ℝ)^k)^2*z by positivity]

lemma match_rate (hn : n ≤ k) :
    straightRate (2^n) m ≤ Real.exp (2*arch n z - debt n m) := by
  have he := (Real.log_le_log (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)).trans h.limit
  refine up (straight (by positivity : 0 < 2^n)) ?_
  push_cast
  unfold arch debt
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^n by positivity),
    mul_le_mul_of_nonneg_left h.mil (show 0 ≤ (2:ℝ)^n by positivity)]

end FrequencyRoom
end Rates

end
end Inverse47

-- MomentRate
/-!
Control both parts of the averaged moment. The signed estimate is taken after summing over every pair of frequency trees.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C P : Finset ℕ}
    {x y u v w z p q r s : ℝ}

namespace Rates

namespace FrequencyRoom
variable {h : FrequencyRoom d k z}

lemma arch_one (h : FrequencyRoom d k z) (n : ℕ) : 1 ≤ arch n z :=
  h.unit.trans (arch_ge n (zero_le_one.trans h.unit))

lemma room_le (h : FrequencyRoom d k z) (hn : n ≤ k) : arch n z ≤ horizon k z :=
  arch_le hn (zero_le_one.trans h.unit)

variable (h) (hn : n ≤ k) (hr : d.rates C P ≤ Real.exp (5*arch n z))
include h hn hr

lemma norm_bound :
    d.normLimit n C P ≤ Real.exp (211*arch n z) := by
  have ha := h.arch_one n
  have hk := h.room_le hn
  have hx := charged d h.set h.unit h.room h.cap n
  have hx₀ : 0 ≤ ∑ s, ∑ t, freqCharge S d.D d.V n s t :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => charge_nonneg ..
  rw [normLimit_eq]
  refine up (plus (u:=210*arch n z) ?_ ?_) (by linarith)
  · exact up (times (h.volume hn) h.err d.enn) (by linarith)
  · exact up (times hr hx hx₀) (by unfold arch;linarith)

lemma signed_bound :
    d.signedLimit n C P ≤ Real.exp (-90000*horizon k z) := by
  have ha := h.arch_one n
  have hk := h.room_le hn
  have h₀ := pow_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 40) d.cnn) d.t
  have hs : d.signed C P ≤ Real.exp (-95000*horizon k z) := by
    refine up (plus (u:=-96000*horizon k z) ?_ ?_) (by linarith)
    · exact up h.err (by linarith)
    · exact up (times hr h.calm h₀) (by linarith)
  exact up (times (h.volume hn) hs (d.signed_nn _ _)) (by linarith)

lemma bound :
    d.momentLimit n C P ≤ Real.exp (214*arch n z - debt n m) := by
  have ha := h.arch_one n
  have hk := h.room_le hn
  have hd := debt_le hn h.mil
  rw [Survey.momentLimit,card_treeLeafIndex]
  refine up (plus (u:=213*arch n z-debt n m) ?_ ?_) (by linarith)
  · exact up (times (h.match_rate hn) (h.norm_bound hn hr) (d.norm_nn _ _ _)) (by linarith)
  · exact up (h.signed_bound hn hr) (by linarith)

theorem paid {q : ℕ} {K : ℝ} (hp : Recipe.primeBill q K ≤ Real.exp (5*arch n z)) :
    Recipe.primeBill q K * d.momentLimit n C P ≤ moment n m z := by
  have ha := h.arch_one n
  exact up (times hp (h.bound hn hr) (d.moment_nn _ _ _)) (by linarith)

end FrequencyRoom
end Rates

end
end Inverse47

