import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Folding
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1ArchPrep
-- SPDX-License-Identifier: Apache-2.0

/-! ### DispSplit -/

/-! A fixed partition of the dispersion test into five dyadic pieces. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


def scale (i : ℕ) : ℝ := (3/8)*(3/2)^i
def jump (x : ℝ) := Real.smoothTransition (4*(x-1))
def bump (x : ℝ) := jump x - jump (x/(3/2))
def splitPhi (i : ℕ) (x : ℝ) := dispPhiS (scale i*x)*(bump x:ℂ)

lemma scale_pos (i : ℕ) : 0 < scale i := by unfold scale; positivity
lemma scale_le (hi : i ∈ range 5) : 3/8 ≤ scale i ∧ scale i ≤ 2 := by
  rw [mem_range] at hi
  interval_cases i <;> norm_num [scale]
lemma bump_supp (x : ℝ) (hx : x ∉ Set.Icc (1:ℝ) 2) : bump x = 0 := by
  unfold bump jump
  by_cases h : x < 1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]
  have h₂ : 2 < x := lt_of_not_ge (fun hh => hx ⟨le_of_not_gt h,hh⟩)
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),sub_self]

lemma bump_partition (x : ℝ) (hx : x ∈ Set.Icc (1/2:ℝ) (5/2)) :
    ∑ i ∈ range 5, bump (x / scale i) = 1 := by
  have h (i : ℕ) : bump (x/scale i) =
      jump (x/scale i) - jump (x/scale (i+1)) := by
    unfold bump scale
    rw [div_div, pow_succ,mul_assoc]
  simp_rw [h]
  rw [sum_range_sub' (fun i => jump (x/scale i))]
  have hu : jump (x/scale 0) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num [scale]; linarith [hx.1])
  have hv : jump (x/scale 5) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num [scale]; linarith [hx.2])
  rw [hu,hv,sub_zero]

lemma splitPhi_sum (x : ℝ) : (∑ i ∈ range 5, splitPhi i (x/scale i)) = dispPhiS x := by
  unfold splitPhi
  simp_rw [mul_div_cancel₀ _ (scale_pos _).ne']
  rw [←mul_sum,←Complex.ofReal_sum]
  by_cases hx : x ∈ Set.Icc (1/2:ℝ) (5/2)
  · rw [bump_partition x hx, Complex.ofReal_one,mul_one]
  rw [dispPhiS_apply,dispPhi_eq_zero_of_not_mem hx,Complex.ofReal_zero,zero_mul]

lemma splitPhi_supp (i : ℕ) (x : ℝ) (hx : x ∉ Set.Icc (1:ℝ) 2) :
    splitPhi i x = 0 := by rw [splitPhi,bump_supp x hx,Complex.ofReal_zero,mul_zero]
lemma splitPhi_diff (i : ℕ) : ContDiff ℝ ∞ (splitPhi i) := by
  have j : ContDiff ℝ ∞ jump := Real.smoothTransition.contDiff.comp (by fun_prop)
  exact ((Complex.ofRealCLM.contDiff.comp dispPhi_contDiff).comp
    (show ContDiff ℝ ∞ (fun x => scale i * x) by fun_prop)).mul
      (Complex.ofRealCLM.contDiff.comp (j.sub (j.comp (by fun_prop))))
lemma splitPhi_bound (i : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, k ≤ 2 → ∀ x : ℝ, ‖iteratedDeriv k (splitPhi i) x‖ ≤ K := by
  have h : HasCompactSupport (splitPhi i) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1:ℝ)) (b:=2))
      fun x hx => by by_contra he; exact hx (splitPhi_supp i x he)
  exact exists_schwartz_Ck_bound (h.toSchwartzMap (splitPhi_diff i)) 2

end MovingPlane.Dispersion
end

/-! ### DispDiff -/

/-! Collision counts for two coprime slopes by quotient and congruence. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

def H (B : ℝ) := Icc 1 ⌊2*B⌋₊
def solutions (B : ℝ) (u v n : ℕ) := (H B ×ˢ H B).filter
  (fun t => u*t.1 = n + v*t.2)

lemma sol_eq {p : ℕ × ℕ} (hp : p ∈ solutions B u v n) : u*p.1 = n+v*p.2 :=
  (mem_filter.mp hp).2
lemma sol_mod {p : ℕ × ℕ} (hp : p ∈ solutions B u v n) : u*p.1 ≡ n [MOD v] := by
  rw [sol_eq hp,Nat.ModEq,Nat.add_mul_mod_self_left]

lemma sol_inj (hv : 0 < v) (h : u.Coprime v) :
    Set.InjOn (fun p : ℕ × ℕ => p.1/v) ↑(solutions B u v n) := by
  intro p hp q hq he
  have hd : p.1 % v = q.1 % v := Nat.ModEq.cancel_left_of_coprime h.symm
    ((sol_mod hp).trans (sol_mod hq).symm)
  have h₁ : p.1 = q.1 := by
    simpa only [hd,he,Nat.mod_add_div] using (Nat.mod_add_div p.1 v).symm
  have h₂ := sol_eq hp
  rw [h₁,sol_eq hq] at h₂
  exact Prod.ext h₁ (Nat.eq_of_mul_eq_mul_left hv (Nat.add_left_cancel h₂.symm))

lemma sol_card_aux (hv' : 0 < v) (h : u.Coprime v) (n : ℕ) (B : ℝ) :
    (solutions B u v n).card ≤ ⌊2*B⌋₊ / v + 1 := by
  have ht : (solutions B u v n).image (fun p => p.1/v) ⊆ range (⌊2*B⌋₊ / v + 1) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).2))
  have he := card_le_card ht
  rw [card_image_of_injOn (sol_inj (n:=n) (B:=B) hv' h),card_range] at he
  exact he

lemma sol_card (hB : 0 ≤ B) (hL : 0 < L) (hv : L ≤ v) (h : u.Coprime v) (n : ℕ) :
    ((solutions B u v n).card:ℝ) ≤ 1 + 2*B/L := by
  have he := sol_card_aux (hL.trans_le hv) h n B
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_add,Nat.cast_one,add_comm _ (1:ℝ)]
  apply add_le_add_right
  refine Nat.cast_div_le.trans ?_
  exact div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) (Nat.cast_pos.mpr hL) (Nat.cast_le.mpr hv)

lemma H_card (hB : 0 ≤ B) : ((H B).card:ℝ) ≤ 2*B := by
  rw [H,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

lemma sol_sum (hB : 0 ≤ B) (J : Finset ℕ) (u v : ℕ) :
    (∑ n ∈ J, ((solutions B u v n).card:ℝ)) ≤ (2*B)^2 := by
  have hd : (J:Set ℕ).PairwiseDisjoint (solutions B u v) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun p hp hq => ?_
    exact hij (Nat.add_right_cancel ((sol_eq hp).symm.trans (sol_eq hq)))
  have he : J.biUnion (solutions B u v) ⊆ H B ×ˢ H B :=
    biUnion_subset.mpr fun _ _ => filter_subset ..
  have hw := card_le_card he
  rw [card_biUnion hd,card_product,←sq] at hw
  rw [←Nat.cast_sum]
  refine (Nat.cast_le.mpr hw).trans ?_
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (H_card hB) 2

end MovingPlane.Dispersion
end

/-! ### DispSupport -/

/-! Removing the odd factor of the residue from the support of the difference coefficient. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

def targets (D : ℕ) (N₀ : ℝ) (B : ℝ) (L : ℕ) :=
  (Icc 1 ⌊8*B*L⌋₊).filter fun w => D*w ∈ H N₀

lemma scale_sol (hd : 0 < D) (u v w j k : ℕ) :
    D*u*j = D*w + D*v*k ↔ u*j = w+v*k := by
  rw [mul_assoc,mul_assoc D v,←mul_add,mul_right_inj' hd.ne']

lemma scale_support (hd : 0 < D) (hB : 0 ≤ B) (hu : u ≤ 4*L) (hn : n ∈ H N₀)
    (he : bilDiffCoeff χ W₁ W₂ B N₀ 0 0 D u v n ≠ 0) :
    ∃ w ∈ targets D N₀ B L, D*w=n := by
  have hx : ∃ j ∈ H B, ∃ k ∈ H B, D*u*j = n + D*v*k := by
    by_contra! hh
    exact he (by simp only [bilDiffCoeff,mul_eq_zero]; right
                 exact sum_eq_zero fun j hj => sum_eq_zero fun k hk => ite_eq_right (hh j hj k hk))
  obtain ⟨j,hj,k,_,heq⟩ := hx
  have hdv : D ∣ n := (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right D v) k)).mp
    (heq ▸ dvd_mul_of_dvd_left (dvd_mul_right D u) j)
  obtain ⟨w,rfl⟩ := hdv
  have hp : 0 < w := Nat.pos_of_mul_pos_left (mem_Icc.mp hn).1
  refine ⟨w,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,Nat.le_floor ?_⟩,hn⟩,rfl⟩
  have hb := (Nat.cast_le (α:=ℝ)).mpr (show w ≤ u*j by rw [(scale_sol hd ..).mp heq]; omega)
  have hj' : (j:ℝ) ≤ 2*B := (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity))
  have hu' : (u:ℝ) ≤ 4*L := by exact_mod_cast hu
  rw [Nat.cast_mul] at hb
  refine hb.trans ((mul_le_mul hu' hj' (by positivity) (by positivity)).trans_eq ?_)
  ring

lemma scale_sum (hd : 0 < D) (hB : 0 ≤ B) (hu : u ≤ 4*L)
    (χ W₁ W₂ : ℝ → ℂ) (v : ℕ) (N₀ : ℝ) (f : ℕ → ℂ) :
    (∑ n ∈ H N₀, bilDiffCoeff χ W₁ W₂ B N₀ 0 0 D u v n * f n) =
    ∑ w ∈ targets D N₀ B L, bilDiffCoeff χ W₁ W₂ B N₀ 0 0 D u v (D*w) * f (D*w) := by
  symm
  refine sum_bij_ne_zero (fun w _ _ => D*w) (fun _ hw _ => (mem_filter.mp hw).2)
    (fun _ _ _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hd e) ?_ (fun _ _ _ => rfl)
  intro n hn hh
  obtain ⟨w,hw,rfl⟩ := scale_support hd hB hu hn (left_ne_zero_of_mul hh)
  exact ⟨w,hw,hh,rfl⟩

end MovingPlane.Dispersion
end

/-! ### DispEnergy -/

/-! A pointwise multiplicity bound and the energy of bilinear differences. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

def crowd (K B : ℝ) (u v w : ℕ) := K^2*((solutions B u v w).card:ℝ)

lemma crowd_nn (K B : ℝ) (u v w : ℕ) : 0 ≤ crowd K B u v w := by unfold crowd; positivity

lemma coeff_crowd (hd : 0 < D) (hχ : ∀ x, ‖χ x‖ ≤ 1) (hw : ∀ x, ‖W₁ x‖ ≤ K)
    (hz : ∀ x, ‖W₂ x‖ ≤ K) (B N₀ : ℝ) (u v w : ℕ) :
    ‖bilDiffCoeff χ W₁ W₂ B N₀ 0 0 D u v (D*w)‖ ≤ crowd K B u v w := by
  have he : bilDiffCoeff χ W₁ W₂ B N₀ 0 0 D u v (D*w) =
      χ ((D*w:ℕ)/N₀) * ∑ t ∈ solutions B u v w, W₁ t.1*W₂ t.2 := by
    unfold bilDiffCoeff solutions H
    rw [sum_filter,sum_product]
    simp only [zero_mul,sub_zero,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,scale_sol hd]
  rw [he,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hχ _)).trans ((norm_sum_le ..).trans ?_)
  rw [crowd,mul_comm]
  rw [←nsmul_eq_mul,←sum_const]
  have hk := (norm_nonneg _).trans (hw 0)
  exact sum_le_sum (fun i _ => by
    rw [norm_mul,sq]; exact mul_le_mul (hw _) (hz _) (norm_nonneg _) hk)

lemma crowd_energy (hB : 0 ≤ B) (hL : 0 < L) (hv : L ≤ v) (h : u.Coprime v)
    (K : ℝ) (J : Finset ℕ) :
    ∑ n ∈ J, crowd K B u v n ^ 2 ≤ K^4 * (1+2*B/L) * (2*B)^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sol_sum hB J u v) (by positivity : 0 ≤ K^4*(1+2*B/L)))
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [crowd,mul_pow,←pow_mul,show 2*2 = 4 by decide,sq ((solutions B u v n).card:ℝ),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sol_card hB hL hv h n)
    (by positivity)) (by positivity)

end MovingPlane.Dispersion
end

/-! ### DispLog -/

/-! Two derivative control for the partition after twisting by a Mellin character. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


def bulk (i : ℕ) : ℝ := Classical.choose (splitPhi_bound i)
lemma bulk_pos (i : ℕ) : 0 < bulk i := (Classical.choose_spec (splitPhi_bound i)).1

def cost (i : ℕ) (ξ : ℝ) := 1000*bulk i*(1+|ξ|)^2
lemma cost_nn (i : ℕ) (ξ : ℝ) : 0 ≤ cost i ξ := by
  have h := bulk_pos i
  unfold cost
  positivity

def test (i : ℕ) (ξ x : ℝ) :=
  if 0 < x then splitPhi i x * crossCuspExp (-ξ * Real.log x) else 0

lemma test_supp (i : ℕ) (ξ x : ℝ) (hx : x ∉ Set.Icc (1:ℝ) 2) :
    test i ξ x = 0 := by simp [test,splitPhi_supp i x hx]

lemma test_reg (i : ℕ) (ξ : ℝ) :
    ContDiff ℝ 2 (test i ξ) ∧
    ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k (test i ξ) x‖ ≤ cost i ξ := by
  have hs (x : ℝ) (hx : x ∉ Set.Icc (1/2:ℝ) (2*1)) : splitPhi i x = 0 :=
    splitPhi_supp i x (fun h => hx ⟨by linarith [h.1],by linarith [h.2]⟩)
  have hd (k : ℕ) (hk : k ≤ 2) (x : ℝ) :
      ‖iteratedDeriv k (splitPhi i) x‖ ≤ bulk i * (1:ℝ)^(-(k:ℤ)) := by
    rw [one_zpow,mul_one]
    exact (Classical.choose_spec (splitPhi_bound i)).2 k hk x
  obtain ⟨hh,_,hb⟩ := smooth_mul_logExp_deriv_bound_C2 (M:=1) le_rfl (bulk_pos i).le
    ((splitPhi_diff i).of_le (by norm_num)) hs hd (-ξ)
  unfold test
  simpa only [cost,div_one,one_zpow,mul_one,abs_neg] using And.intro hh hb

lemma test_twice (i : ℕ) (ξ : ℝ) : Twice (test i ξ) (cost i ξ) := by
  obtain ⟨hd,hb⟩ := test_reg i ξ
  refine twice_of_deriv (h:=iteratedDeriv 1 (test i ξ))
    (k:=iteratedDeriv 2 (test i ξ)) (cost_nn i ξ) (fun x _ => ?_)
    (fun x _ => ?_) (fun x _ => hb 1 (by decide) x)
    (fun x _ => ?_) (fun x _ => hb 2 le_rfl x)
  · simpa only [iteratedDeriv_zero] using hb 0 (by decide) x
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      (hd.differentiable_iteratedDeriv 0 (by norm_num) x).hasDerivAt
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ (n:=1)]
  exact (hd.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt

def twist (i : ℕ) (ξ : ℝ) := crossCuspExp (-ξ*Real.log (scale i))
lemma twist_norm (i : ℕ) (ξ : ℝ) : ‖twist i ξ‖ = 1 := crossCuspExp_norm _

lemma split_eq {x : ℝ} (hx : 0 < x) (ξ : ℝ) :
    (∑ i ∈ range 5, twist i ξ * test i ξ (x/scale i)) =
      dispPhiS x * crossCuspExp (-ξ * Real.log x) := by
  nth_rw 1 [←splitPhi_sum x]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [twist,test,ite_eq_left (div_pos hx (scale_pos i)),mul_left_comm,Real.log_div hx.ne' (scale_pos i).ne']
  unfold crossCuspExp
  rw [←Complex.exp_add]
  push_cast
  ring_nf

end MovingPlane.Dispersion
end

/-! ### DispIndex -/

/-! The indices of a geometric dispersion sum after restricting the test. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


def lvl (hr : 0 < r) (hs : 0 < s) : Level := ⟨1,r,s,one_pos,hr,hs,one_dvd _⟩
def size (s : ℕ) (C : ℝ) (i : ℕ) := (s:ℝ)*C*scale i
lemma size_pos (hs : 0 < s) (hC : 0 < C) (i : ℕ) : 0 < size s C i :=
  mul_pos (mul_pos (Nat.cast_pos.mpr hs) hC) (scale_pos i)

lemma reindex (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (i : ℕ) (ξ : ℝ) (f : ℕ → ℂ) :
    (∑ c ∈ Icc 1 ⌊3*C⌋₊, if r.Coprime (s*c) then test i ξ (c/C/scale i)*f (s*c) else 0) =
    ∑ q ∈ (lvl hr hs).indices 0 (2*size s C i), test i ξ (q/size s C i)*f q := by
  have he (c : ℕ) : ((s*c:ℕ):ℝ)/size s C i = c/C/scale i := by
    rw [Nat.cast_mul,size,←div_div,mul_div_mul_left _ _ (Nat.cast_pos.mpr hs).ne']
  have hY := size_pos hs hC i
  refine sum_bij_ne_zero (fun c _ _ => s*c) ?_ (fun c _ _ d _ _ h => Nat.eq_of_mul_eq_mul_left hs h) ?_ ?_
  · intro c hc h
    by_cases ha : r.Coprime (s*c)
    · refine Level.mem_indices.mpr ⟨⟨Nat.mul_pos hs (mem_Icc.mp hc).1,ha,dvd_mul_right _ _,?_⟩,?_⟩
      · exact (Subsingleton.elim (↑(s*c:ℕ) : ZMod 1) 0)
      apply (div_le_iff₀ hY).mp
      rw [he]
      by_contra! h'
      exact h (by simp [test_supp i ξ _ (fun hu => h'.not_ge hu.2)])
    simp [ha] at h
  · intro q hq h
    obtain ⟨hp,ha,⟨c,rfl⟩,_⟩ := (Level.mem_indices.mp hq).1
    change 0 < s*c at hp
    change r.Coprime (s*c) at ha
    change test i ξ (((s*c:ℕ):ℝ)/size s C i) * f (s*c) ≠ 0 at h
    rw [he] at h
    refine ⟨c,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hp, Nat.le_floor ?_⟩,by rw [ite_eq_left ha]; exact h,rfl⟩
    by_contra! hh
    have hz : c/C ∉ Set.Icc (1/2:ℝ) (5/2) :=
      fun hu => (not_le_of_gt hh) ((div_le_iff₀ hC).mp (hu.2.trans (by norm_num)))
    have hv : splitPhi i (c/C/scale i) = 0 := by
      rw [splitPhi,mul_div_cancel₀ _ (scale_pos i).ne',dispPhiS_apply,
        dispPhi_eq_zero_of_not_mem hz,Complex.ofReal_zero,zero_mul]
    exact h (by simp [test,hv])
  intro c _ h
  rw [he]
  split
  · rfl
  rename_i h'
  simp [h'] at h

end MovingPlane.Dispersion
end

/-! ### DispGeom -/

/-! Compatibility of the BFI geometric sum and arithmetic Kloosterman normalizations. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


def piece (hr : 0 < r) (hs : 0 < s) (C : ℝ) (i : ℕ) (ξ : ℝ) (m : ℕ) (n : ℤ) :=
  ∑ q ∈ (lvl hr hs).indices 0 (2*size s C i), test i ξ (q/size s C i) * red r q m n

lemma geom_ident (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (σ : ℤ) (ξ : ℝ) (m n : ℕ) :
    geomDisp r s σ C ξ m n * (Real.sqrt (r:ℝ) : ℂ) =
      ∑ i ∈ range 5, twist i ξ * piece hr hs C i ξ m (σ*n) := by
  have hr' : (Real.sqrt (r:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)).ne'
  have hp (i : ℕ) : piece hr hs C i ξ m (σ*n) =
      ∑ c ∈ Icc 1 ⌊3*C⌋₊, if r.Coprime (s*c) then
        test i ξ (c/C/scale i)*red r (s*c) m (σ*n) else 0 :=
    (reindex hr hs hC i ξ (fun q => red r q m (σ*n))).symm
  simp_rw [hp,mul_sum]
  rw [geomDisp,sum_mul,sum_comm (s:=range 5)]
  refine sum_congr rfl fun c hc => ?_
  have hc' : 0 < c := (mem_Icc.mp hc).1
  have hne := (Nat.mul_pos hs hc').ne'
  by_cases h : r.Coprime (s*c)
  · let : NeZero (s*c) := ⟨hne⟩
    rw [dite_eq_left (And.intro h hne),←split_eq (div_pos (Nat.cast_pos.mpr hc') hC)]
    simp only [ite_eq_left h, red,kl_eq,Bfi47Scs.coe_unitOfCoprime_inv,Int.cast_mul,
      Int.cast_natCast,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [mul_comm ((r:ZMod (s*c))⁻¹)]
    simp only [←mul_assoc,←sum_mul]
    field_simp
  simp [h]

end MovingPlane.Dispersion
end

/-! ### DispSample -/

/-! Finite rectangular arrays for the mixed-dispersion estimate. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


structure Sample where
  r : ℕ
  s : ℕ
  A : ℕ
  σ : ℤ
  C : ℝ
  M : ℝ
  N : ℝ
  rp : 0 < r
  sp : 0 < s
  ap : 0 < A
  sign : |σ| = 1
  cp : 0 < C
  mp : 0 < M
  np : 0 < N
  I : Finset ℕ
  J : Finset ℕ
  im : ∀ m ∈ I, 0 < m ∧ (m:ℝ) ≤ M
  jn : ∀ n ∈ J, 0 < n ∧ (n:ℝ) ≤ N
  b : ℕ → ℝ
  a : ℕ → ℕ → ℂ
  coef : ∀ m ∈ I, ∀ n ∈ J, ‖a m n‖ ≤ b n

namespace Sample
variable (p : Sample)

def sheet (i : ℕ) (ξ : ℝ) : Sheet where
  L := lvl p.rp p.sp
  t := 0
  σ := p.σ
  sign := p.sign
  A := p.A
  ha := p.ap
  Y := size p.s p.C i
  hy := size_pos p.sp p.cp i
  M := p.M
  N := p.N
  mp := p.mp
  np := p.np
  I := p.I
  J := p.J
  im := p.im
  jn := p.jn
  b := p.b
  a := fun (m,n) => p.a m n
  coef := p.coef
  g := fun _ => test i ξ
  C := cost i ξ
  nn := cost_nn i ξ
  meas := fun _ => (test_reg i ξ).1.continuous.measurable
  smooth := fun _ _ _ _ => test_twice i ξ
  support := fun _ _ _ _ => test_supp i ξ

def val (ξ : ℝ) := ∑ m ∈ p.I, ∑ n ∈ p.J,
  p.a m n * geomDisp p.r p.s p.σ p.C ξ m (p.A*n)
def Z := (p.s:ℝ)*p.C*Real.sqrt p.r
def P := p.r * p.s
def energy := ∑ n ∈ p.J, p.b n ^ 2
def fee (U V : ℝ) := (1 + Real.sqrt (gfac p.P p.A*U)/p.P)*(1 + V/p.P)

set_option maxHeartbeats 600000 in
lemma val_eq (ξ : ℝ) : p.val ξ * (Real.sqrt (p.r:ℝ) : ℂ) =
    ∑ i ∈ range 5, twist i ξ * (p.sheet i ξ).total := by
  have he (m n : ℕ) : p.a m n * geomDisp p.r p.s p.σ p.C ξ m (p.A*n) *
      (Real.sqrt (p.r:ℝ) : ℂ) =
      ∑ i ∈ range 5, twist i ξ * (p.a m n *
        piece p.rp p.sp p.C i ξ m (p.σ*p.A*n)) := by
    rw [mul_assoc,geom_ident p.rp p.sp p.cp,Nat.cast_mul,←mul_assoc p.σ,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [val,sum_mul,he]
  simp_rw [sum_comm (s:=p.J) (t:=range 5)]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [←mul_sum (a:=twist i ξ),Sheet.total,sheet,piece]
  congr 1
  simp_rw [mul_sum,←mul_assoc]
  simp_rw [sum_comm (s:=p.J) (t:=(lvl p.rp p.sp).indices 0 (2*size p.s p.C i))]
  rw [sum_comm]
  rfl

end Sample

end MovingPlane.Dispersion
end

/-! ### DispFit -/

/-! Area constraints and scale constants for the five pieces. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


structure Admissible (M N : ℝ) (A s : ℕ) (Z U V X : ℝ) : Prop where
  up : 0 < U
  vp : 0 < V
  vol : U*V ≤ Z^2/2
  left : (A:ℝ)*V ≤ Z^2/2
  right : M*N*U ≤ Z^2/2
  one : 1 ≤ X
  area : 4*U ≤ X
  area' : 4*V ≤ X
  first : (A:ℝ) ≤ X
  prod : M*N ≤ X
  cap : (A:ℝ)*N ≤ X
  level : (s:ℝ) ≤ X
  top : M ≤ X

def factor (i : ℕ) := 1440000*Weight.constant*bulk i
lemma factor_pos (i : ℕ) : 0 < factor i :=
  mul_pos (mul_pos (by norm_num) Weight.const_pos) (bulk_pos i)

def multiplier := ∑ i ∈ range 5, factor i
lemma mult_pos : 0 < multiplier :=
  sum_pos (fun i _ => factor_pos i) (nonempty_range_iff.mpr (by decide))

namespace Sample
variable (p : Sample)

lemma Zp : 0 < p.Z := mul_pos (mul_pos (Nat.cast_pos.mpr p.sp) p.cp)
  (Real.sqrt_pos.mpr (Nat.cast_pos.mpr p.rp))
lemma Z_eq (i : ℕ) (ξ : ℝ) : (p.sheet i ξ).Z = p.Z*scale i := by
  change p.s * p.C * scale i * Real.sqrt p.r = p.s * p.C * Real.sqrt p.r * scale i
  ring
lemma Zfit (hi : i ∈ range 5) (ξ : ℝ) :
    p.Z^2/2 ≤ 4*(p.sheet i ξ).Z^2 ∧ (p.sheet i ξ).Z^2 ≤ 4*p.Z^2 := by
  rw [p.Z_eq,mul_pow]
  obtain ⟨ha,hb⟩ := scale_le hi
  have hu := pow_le_pow_left₀ (scale_pos i).le hb 2
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/8) ha 2
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg p.Z),sq_nonneg p.Z]
  nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg p.Z)]

lemma fit (hi : i ∈ range 5) (ξ : ℝ) (h : Admissible p.M p.N p.A p.s p.Z U V X) :
    (p.sheet i ξ).Fit U V X :=
  ⟨h.up,h.vp,h.vol.trans (p.Zfit hi ξ).1,h.left.trans (p.Zfit hi ξ).1,
    h.right.trans (p.Zfit hi ξ).1,h.one,h.area,h.area',h.first,h.prod,h.cap,h.level,h.top⟩

lemma enn : 0 ≤ p.energy := sum_nonneg (fun _ _ => sq_nonneg _)
lemma fnn (U : ℝ) (hv : 0 < V) : 0 ≤ p.fee U V := by unfold fee; positivity

def charge (U V : ℝ) := p.Z^2/(U*V) * (p.M*p.energy) * p.fee U V

lemma charge_nn (hu : 0 < U) (hv : 0 < V) : 0 ≤ p.charge U V := by
  have hm := p.mp
  have he := p.enn
  exact mul_nonneg (by positivity) (p.fnn U hv)

end Sample

end MovingPlane.Dispersion
end

/-! ### DispBound -/

/-! Uniform geometric sum bound for rectangular supports. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


namespace Sample
variable (p : Sample)

lemma folded (hi : i ∈ range 5) (ξ : ℝ) (h : Admissible p.M p.N p.A p.s p.Z U V X)
    (ht : Allowance X T) :
    ‖(p.sheet i ξ).total‖ ≤
      factor i * (T^6*(1+|ξ|)^2*Real.sqrt (p.charge U V)) * Real.sqrt p.r := by
  have hd := (p.sheet i ξ).folded (p.fit hi ξ h) ht
  have ht' := ht.pos
  have he := p.enn
  have hf := p.fnn U h.vp
  have hm := p.mp
  have hc := p.charge_nn h.up h.vp
  apply le_of_sq_le_sq _ (by have := factor_pos i; positivity)
  refine hd.trans ?_
  change (720*Weight.constant*T^6*cost i ξ)^2 * p.r * ((p.sheet i ξ).Z^2/(U*V)) *
    (p.M*p.energy) * p.fee U V ≤ _
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (p.Zfit hi ξ).2 (mul_pos h.up h.vp).le)
      (by positivity)) (by positivity)) hf)
  rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (Nat.cast_nonneg _),mul_pow _ (_*Real.sqrt _),
    mul_pow _ (Real.sqrt _),Real.sq_sqrt hc]
  unfold charge factor cost
  exact le_of_eq (by ring)

theorem bound (ξ : ℝ) (h : Admissible p.M p.N p.A p.s p.Z U V X)
    (ht : Allowance X T) :
    ‖p.val ξ‖ ≤ multiplier * T^6 * (1+|ξ|)^2 * Real.sqrt (p.charge U V) := by
  have hr : 0 < Real.sqrt p.r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr p.rp)
  apply (mul_le_mul_iff_left₀ hr).mp
  have hc : ‖(Real.sqrt (p.r:ℝ) : ℂ)‖ = Real.sqrt p.r :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg hr.le)
  rw [←hc,←norm_mul,p.val_eq,hc]
  refine (norm_sum_le ..).trans (le_trans (sum_le_sum (g:= fun i => factor i * (T^6*(1+|ξ|)^2*Real.sqrt (p.charge U V)) * Real.sqrt p.r) (fun i hi => ?_)) ?_)
  · rw [norm_mul,twist_norm,one_mul]
    exact p.folded hi ξ h ht
  rw [←sum_mul,←sum_mul]
  exact le_of_eq (by unfold multiplier; ring)

end Sample

end MovingPlane.Dispersion
end

/-! ### DispRight -/

/-! Rewriting a bilinear dispersion block in terms of primitive differences. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

lemma target_im {w : ℕ} (h : w ∈ targets D N₀ B L) (hB : 0 ≤ B) :
    0 < w ∧ (w:ℝ) ≤ 8*B*L :=
  ⟨(mem_Icc.mp (mem_filter.mp h).1).1,
    (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp h).1).2).trans (Nat.floor_le (by positivity))⟩

def block (I : Finset ℕ) (a : ℕ → ℂ) (χ W₁ W₂ : ℝ → ℂ) (B N₀ : ℝ)
    (D u v r s : ℕ) (σ : ℤ) (C ξ : ℝ) (Y : ℕ) :=
  ∑ m ∈ I, ∑ n ∈ H N₀,
    a m * bilDiffCoeff χ W₁ W₂ B N₀ 0 0 D u v n * geomDisp r s σ C ξ m (Y*n)

def tariff (M Z B L G Q U V : ℝ) :=
  Z^2/(U*V) * (M*(1+2*B/L)*(2*B)^2) *
    ((1+Real.sqrt (G*U)/Q)*(1+V/Q))

lemma tariff_nn {M Z G Q : ℝ} (hm : 0 < M) (hb : 0 ≤ B) (hl : 0 < L) (hq : 0 < Q)
    (hu : 0 < U) (hv : 0 < V) : 0 ≤ tariff M Z B L G Q U V := by
  unfold tariff
  positivity

lemma block_sample (I : Finset ℕ) (a : ℕ → ℂ) {W M : ℝ} {σ : ℤ} {Y : ℕ}
    (hI : ∀ m ∈ I, 0 < m ∧ (m:ℝ) ≤ M) (ha : ∀ m ∈ I, ‖a m‖ ≤ W)
    (hw : 0 ≤ W) (hχ : ∀ x, ‖χ x‖ ≤ 1) (h₁ : ∀ x, ‖W₁ x‖ ≤ K) (h₂ : ∀ x, ‖W₂ x‖ ≤ K)
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < C) (hd : 0 < D) (hy : 0 < Y)
    (hσ : |σ| = 1) (hL : 0 < L) (hu : u ≤ 4*L) (hm : 0 < M) (hb : 0 < B)
    (v : ℕ) (N₀ : ℝ) :
    ∃ p : Sample, p.r = r ∧ p.s = s ∧ p.A = Y*D ∧ p.C = C ∧ p.M = M ∧ p.N = 8*B*L ∧
      p.energy = W^2 * (∑ n ∈ targets D N₀ B L, crowd K B u v n ^ 2) ∧
      ∀ ξ, p.val ξ = block I a χ W₁ W₂ B N₀ D u v r s σ C ξ Y := by
  let p : Sample := {
    r := r, s := s, A := Y*D, σ := σ, C := C, M := M, N := 8*B*L
    rp := hr, sp := hs, ap := mul_pos hy hd, sign := hσ, cp := hc, mp := hm
    np := by positivity
    I := I, J := targets D N₀ B L, im := hI, jn := fun _ h => target_im h hb.le
    b := fun w => W*crowd K B u v w
    a := fun m w => a m*bilDiffCoeff χ W₁ W₂ B N₀ 0 0 D u v (D*w)
    coef := fun m h w _ => (norm_mul ..).trans_le (mul_le_mul (ha m h)
      (coeff_crowd hd hχ h₁ h₂ B N₀ u v w) (norm_nonneg _) hw) }
  refine ⟨p,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · simp only [Sample.energy,p,mul_pow,mul_sum]
  intro ξ
  refine sum_congr rfl fun m _ => ?_
  have ht := scale_sum hd hb.le hu χ W₁ W₂ v N₀ (fun n => geomDisp r s σ C ξ m (Y*n))
  simpa only [p,mul_sum,←mul_assoc] using congrArg (a m * ·) ht.symm

end MovingPlane.Dispersion
end

/-! ### DispFare -/

/-! Averaging the common factor with both coordinates of the level. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

def common (A u v : ℕ) := gfac A u * gfac A v

lemma common_one (hA : 0 < A) (u v : ℕ) : 1 ≤ common A u v :=
  one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.gcd_pos_of_pos_left u hA)
    (by exact_mod_cast Nat.gcd_pos_of_pos_left v hA)

lemma common_limit {G P : ℕ} (hA : 0 < A) (hg : 0 < G) (h : P=G*u*v) :
    gfac P A ≤ (G:ℝ)*(common A u v)^2 := by
  rw [show gfac P A = gfac A P from congrArg Nat.cast (Nat.gcd_comm ..),h,mul_assoc]
  exact (gcd_prod hA G _).trans (mul_le_mul (Nat.cast_le.mpr (Nat.gcd_le_right _ hg))
    ((gcd_prod hA u v).trans (le_self_pow₀ (common_one hA u v) (by decide)))
    (gcd_nn ..) (Nat.cast_nonneg _))

lemma fee_bound {G P : ℕ} {Q : ℝ} (hA : 0 < A) (hg : 0 < G) (h : P=G*u*v)
    (hq : 0 < Q) (hq' : Q ≤ P) (hu : 0 < U) (hv : 0 < V) :
    (1+Real.sqrt (gfac P A*U)/P)*(1+V/P) ≤
      (common A u v)^2 * ((1+Real.sqrt (G*U)/Q)*(1+V/Q)) := by
  have h₁ := common_one hA u v
  have h₂ := le_self_pow₀ h₁ (show (2:ℕ) ≠ 0 by decide)
  have ha := h₁.trans h₂
  have ht : Real.sqrt (gfac P A*U) ≤ (common A u v)^2 * Real.sqrt (G*U) := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (common_limit hA hg h) hu.le)).trans ?_
    rw [show G * common A u v ^ 2 * U = common A u v ^ 2 * (G * U) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (zero_le_one.trans h₁)]
    exact mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)
  rw [←mul_assoc,mul_add (common A u v ^ 2),mul_one,←mul_div_assoc (common A u v ^ 2)]
  exact mul_le_mul (add_le_add ha (div_le_div₀ (by positivity) ht hq hq'))
    (add_le_add le_rfl (div_le_div₀ hv.le le_rfl hq hq')) (by positivity) (by positivity)

lemma all_common (hA : 0 < A) (ht : tau A ≤ T) {P : Finset (ℕ × ℕ)}
    (hL : 0 < L) (hp : ∀ p ∈ P, L ≤ p.1 ∧ p.1 ≤ 4*L ∧ L ≤ p.2 ∧ p.2 ≤ 4*L) :
    ∑ p ∈ P, common A p.1 p.2 ≤ 16*T^2*(L:ℝ)^2 := by
  let I := Icc 1 (4*L)
  have h : I ⊆ Icc 1 ⌊2*(2*(L:ℝ))⌋₊ := by
    refine Icc_subset_Icc le_rfl (Nat.le_floor ?_)
    push_cast
    exact le_of_eq (by ring)
  have he := gcd_sum hA ht (by positivity) h
  have hh : P ⊆ I ×ˢ I := by
    intro p h
    have ⟨hu,hs,hv,ht⟩ := hp p h
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hL.trans_le hu,hs⟩,mem_Icc.mpr ⟨hL.trans_le hv,ht⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hh
    (fun _ _ _ => mul_nonneg (gcd_nn ..) (gcd_nn ..))).trans ?_
  rw [sum_product]
  simp only [←mul_sum,←sum_mul,←sq]
  exact (pow_le_pow_left₀ (sum_nonneg (fun _ _ => gcd_nn ..)) he 2).trans_eq (by ring)

end MovingPlane.Dispersion
end

/-! ### DispCharge -/

/-! Combining the multiplicity energy and the averaged common-divisor weight. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

variable {M Z W Q : ℝ} {G : ℕ}

lemma Admissible.mono {N Z' : ℝ} (h : Admissible M N A s Z U V X)
    (hz : 0 < Z) (he : Z ≤ Z') : Admissible M N A s Z' U V X := by
  have ht := div_le_div_of_nonneg_right (pow_le_pow_left₀ hz.le he 2) (by norm_num : (0:ℝ) ≤ 2)
  exact ⟨h.up,h.vp,h.vol.trans ht,h.left.trans ht,h.right.trans ht,h.one,
    h.area,h.area',h.first,h.prod,h.cap,h.level,h.top⟩

lemma Sample.sqrt_control (p : Sample)
    (hg : 0 < G) (hP : p.P = G*u*v) (hq : 0 < Q) (hp : Q ≤ p.P)
    (hB : 0 < B) (hL : 0 < L) (hw : 0 ≤ W)
    (hZ : p.Z ≤ 64*Z) (hu : 0 < U) (hv : 0 < V)
    (he : p.energy ≤ W^2*(K^4*(1+2*B/L)*(2*B)^2)) :
    Real.sqrt (p.charge U V) ≤
      64*W*K^2*common p.A u v*Real.sqrt (tariff p.M Z B L G Q U V) := by
  have hc := common_one p.ap u v
  have hm := p.mp
  have ht := tariff_nn (G:=G) (Z:=Z) hm hB.le hL hq hu hv
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h₁ := div_le_div_of_nonneg_right (pow_le_pow_left₀ p.Zp.le hZ 2) (mul_pos hu hv).le
  have h₂ := mul_le_mul_of_nonneg_left he hm.le
  have h₃ := fee_bound p.ap hg hP hq hp hu hv
  unfold charge
  apply le_trans (mul_le_mul (mul_le_mul h₁ h₂ (mul_nonneg hm.le p.enn) (by positivity))
    h₃ (p.fnn U hv) (by positivity))
  rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt ht]
  unfold tariff
  exact le_of_eq (by ring)

end MovingPlane.Dispersion
end

/-! ### DispBlock -/

/-! A geometric bound for one pair of slopes, with its common-divisor weight. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

variable {M Z W Q : ℝ} {G Y : ℕ} {σ : ℤ}

structure Slot (X M B C Z Q U V : ℝ) (G L Y D u v r s : ℕ) : Prop where
  rp : 0 < r
  sp : 0 < s
  cp : 0 < C
  gp : 0 < G
  lp : 0 < L
  yp : 0 < Y
  dp : 0 < D
  mp : 0 < M
  bp : 0 < B
  qp : 0 < Q
  zp : 0 < Z
  uhi : u ≤ 4*L
  vlo : L ≤ v
  cop : u.Coprime v
  prod : r*s = G*u*v
  qle : Q ≤ (↑(r*s:ℕ):ℝ)
  zlo : Z ≤ (s:ℝ)*C*Real.sqrt r
  zhi : (s:ℝ)*C*Real.sqrt r ≤ 64*Z
  fit : Admissible M (8*B*L) (Y*D) s Z U V X

def basic (T W K M Z B L G Q U V : ℝ) :=
  multiplier * T^6 * (64*W*K^2) * Real.sqrt (tariff M Z B L G Q U V)
lemma basic_nn (hw : 0 ≤ W) (T K M Z B L G Q U V : ℝ) :
    0 ≤ basic T W K M Z B L G Q U V := by
  have h := mult_pos
  unfold basic
  positivity

lemma block_le (I : Finset ℕ) (a : ℕ → ℂ)
    (hI : ∀ m ∈ I, 0 < m ∧ (m:ℝ) ≤ M) (ha : ∀ m ∈ I, ‖a m‖ ≤ W)
    (hw : 0 ≤ W) (hχ : ∀ x, ‖χ x‖ ≤ 1) (h₁ : ∀ x, ‖W₁ x‖ ≤ K) (h₂ : ∀ x, ‖W₂ x‖ ≤ K)
    (hs : Slot X M B C Z Q U V G L Y D u v r s)
    (ht : Allowance X T) (hσ : |σ| = 1) (ξ N₀ : ℝ) :
    ‖block I a χ W₁ W₂ B N₀ D u v r s σ C (-ξ) Y‖ ≤
      basic T W K M Z B L G Q U V * common (Y*D) u v * (1+|ξ|)^2 := by
  obtain ⟨p,hr,hsp,hA,hc,hm,hn,he,hb⟩ := block_sample I a hI ha hw hχ h₁ h₂
    hs.rp hs.sp hs.cp hs.dp hs.yp hσ hs.lp hs.uhi hs.mp hs.bp v N₀
  have hP : p.P = G*u*v := by rw [Sample.P,hr,hsp,hs.prod]
  have hp : Q ≤ p.P := by rw [Sample.P,hr,hsp]; exact hs.qle
  have hz : p.Z = (s:ℝ)*C*Real.sqrt r := by rw [Sample.Z,hr,hsp,hc]
  have hf : Admissible p.M p.N p.A p.s p.Z U V X := by
    rw [hm,hn,hA,hsp,hz]
    exact hs.fit.mono hs.zp hs.zlo
  have he' := he.trans_le (mul_le_mul_of_nonneg_left
    (crowd_energy hs.bp.le hs.lp hs.vlo hs.cop K _) (sq_nonneg _))
  have hu := p.sqrt_control hs.gp hP hs.qp hp hs.bp hs.lp hw (hz.trans_le hs.zhi) hf.up hf.vp he'
  rw [hA,hm] at hu
  rw [←hb]
  have h := mult_pos
  refine (p.bound (-ξ) hf ht).trans
    ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_)
  rw [abs_neg]
  unfold basic
  ring

end MovingPlane.Dispersion
end

/-! ### DispIntegral -/

/-! A second-order growth allowance under the smooth Mellin factor. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

open MeasureTheory
open scoped FourierTransform SchwartzMap
variable {M Z W Q : ℝ} {G Y : ℕ} {σ : ℤ}

def sepCost := Classical.choose (exists_mellinSepInvS32_fourier_bound_N 4)
def invCost := Classical.choose exists_dyadPartInv_C4_bound
lemma sepCost_pos : 0 < sepCost := (Classical.choose_spec (exists_mellinSepInvS32_fourier_bound_N 4)).1
lemma invCost_pos : 0 < invCost := (Classical.choose_spec exists_dyadPartInv_C4_bound).1

lemma inv_bd (k : ℕ) (x : ℝ) : ‖dyadPartInv k x‖ ≤ invCost := by
  simpa only [invCost,iteratedDeriv_zero,Nat.cast_zero,neg_zero,zpow_zero,mul_one] using
    (Classical.choose_spec exists_dyadPartInv_C4_bound).2 k 0 (by decide) x

lemma bump_bd (x : ℝ) : ‖dyadBumpC x‖ ≤ 1 := by
  rw [dyadBumpC,Complex.norm_real,Real.norm_eq_abs,dyadBump]
  have h (x : ℝ) : 0 ≤ dyadCum x ∧ dyadCum x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  rw [abs_le]
  constructor <;> linarith [(h x).1,(h x).2,(h (2*x)).1,(h (2*x)).2]

def multiplierInt := sepCost * Real.pi * multiplier * 64 * invCost * 16
lemma multInt_pos : 0 < multiplierInt := by
  have := invCost_pos
  have := sepCost_pos
  have := mult_pos
  unfold multiplierInt
  positivity

lemma integral_le {J : ℝ} (f : ℝ → ℂ) (y : ℝ)
    (hj : 0 ≤ J) (h : ∀ ξ : ℝ, ‖f ξ‖ ≤ J*(1+|ξ|)^2) :
    ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y : ℝ → ℂ) ξ * crossCuspExp (ξ*Real.log 4) * f ξ‖ ≤
      sepCost * Real.pi * J := by
  have hs := sepCost_pos
  have hg : Integrable (fun x : ℝ => sepCost * J * (1+x^2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  refine (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun ξ => ?_)).trans_eq ?_
  · rw [norm_mul,norm_mul,crossCuspExp_norm,mul_one]
    have hb : ‖𝓕 (mellinSepInvS32 y : ℝ → ℂ) ξ‖ ≤ sepCost/(1+|ξ|)^4 :=
      (Classical.choose_spec (exists_mellinSepInvS32_fourier_bound_N 4)).2 y ξ
    refine (mul_le_mul hb (h ξ) (norm_nonneg _) (by positivity)).trans ?_
    have hsq : 1+ξ^2 ≤ (1+|ξ|)^2 := by nlinarith only [sq_abs ξ,abs_nonneg ξ]
    apply le_trans _ (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) (by positivity))
    exact le_of_eq (by field_simp)
  rw [integral_const_mul,integral_univ_inv_one_add_sq]
  ring

end MovingPlane.Dispersion
end

/-! ### DispAggregate -/

/-! Joint norm estimate for a family of coprime pairs over the Mellin variable. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

open MeasureTheory
open scoped FourierTransform SchwartzMap
variable {M Z W Q : ℝ} {G Y : ℕ} {σ : ℤ}

def bill (T M Z B L G Q U V : ℝ) :=
  T^9*L^2 * Real.sqrt (tariff M Z B L G Q U V)

lemma aggregate {P : Finset (ℕ × ℕ)} (f : ℝ → (ℕ × ℕ) → ℂ) (y : ℝ)
    (hL : 0 < L) (hp : ∀ p ∈ P, L ≤ p.1 ∧ p.1 ≤ 4*L ∧ L ≤ p.2 ∧ p.2 ≤ 4*L)
    (hA : 0 < A) (hax : (A:ℝ) ≤ X) (ht : Allowance X T)
    (he : ∀ ξ, ∀ p ∈ P, ‖f ξ p‖ ≤
      basic T (invCost*T) K M Z B L G Q U V * common A p.1 p.2 * (1+|ξ|)^2) :
    ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y : ℝ → ℂ) ξ * crossCuspExp (ξ*Real.log 4) *
        (∑ p ∈ P, f ξ p)‖ ≤
      multiplierInt * K^2 * bill T M Z B L G Q U V := by
  let R := basic T (invCost*T) K M Z B L G Q U V
  have hr : 0 ≤ R := basic_nn (mul_pos invCost_pos ht.pos).le .. 
  have hh : ∀ ξ, ‖∑ p ∈ P, f ξ p‖ ≤ (R*(16*T^2*(L:ℝ)^2))*(1+|ξ|)^2 := by
    intro ξ
    refine (norm_sum_le ..).trans ((sum_le_sum (he ξ)).trans ?_)
    rw [←sum_mul,←mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (all_common hA (ht.divisors _ hA hax) hL hp) hr) (sq_nonneg _)
  refine (integral_le _ y (by positivity) hh).trans_eq ?_
  unfold R basic bill multiplierInt
  ring

end MovingPlane.Dispersion
end

/-! ### DispPack -/

/-! Collapsing a product of two frequencies and bounding the number of representations. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

open MeasureTheory
open scoped FourierTransform SchwartzMap
variable {M Z W Q : ℝ} {G Y : ℕ} {σ : ℤ}

variable {d k : ℕ} {F J : ℝ}

def narrow (F : ℝ) (d f : ℕ) := dispPhiTightS (((d*f:ℕ):ℝ)/F)
def lead (k : ℕ) (ξ : ℝ) (j : ℕ) :=
  dyadPartInv k (j:ℝ) * crossCuspExp (-ξ * Real.log (j/((2:ℝ)^k)))

lemma narrow_le (F : ℝ) (d f : ℕ) : ‖narrow F d f‖ ≤ 1 := by
  rw [narrow,dispPhiTightS_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (dispPhiTight_nonneg _)]
  exact dispPhiTight_le_one _
lemma narrow_out (hF : 0 < F) {f : ℕ} (h : 2*F < (↑(d*f:ℕ):ℝ)) : narrow F d f = 0 := by
  rw [narrow,dispPhiTightS_apply,dispPhiTight_eq_zero_of_not_mem,Complex.ofReal_zero]
  exact fun hi => h.not_ge ((div_le_iff₀ hF).mp hi.2)
lemma lead_le (k : ℕ) (ξ : ℝ) (j : ℕ) : ‖lead k ξ j‖ ≤ invCost := by
  rw [lead,norm_mul,crossCuspExp_norm,mul_one]
  exact inv_bd ..

def combine (d : ℕ) (t : ℕ × ℕ) := d*t.1*t.2
def grid (d : ℕ) (F J : ℝ) := ((H F).filter Odd ×ˢ H J).filter
  (fun t => (↑(d*t.1:ℕ):ℝ) ≤ 2*F)
def groups (d : ℕ) (F J : ℝ) (m : ℕ) := (grid d F J).filter fun t => combine d t = m

lemma combine_mem (hd : 0 < d) (hf : 0 < F) (hj : 0 < J) (hm : 4*F*J ≤ M)
    (t : ℕ × ℕ) (ht : t ∈ grid d F J) : combine d t ∈ Icc 1 ⌊M⌋₊ := by
  obtain ⟨ht,hi⟩ := mem_filter.mp ht
  obtain ⟨ht,hk⟩ := mem_product.mp ht
  obtain ⟨ha,hb⟩ := mem_Icc.mp hk
  have h' := (mem_Icc.mp (mem_filter.mp ht).1).1
  refine mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hd h') ha,Nat.le_floor ?_⟩
  rw [combine,Nat.cast_mul]
  have hk' : (t.2:ℝ) ≤ 2*J := (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
  exact (mul_le_mul hi hk' (by positivity) (by positivity)).trans ((le_of_eq (by ring : 2*F*(2*J) =
    4*F*J)).trans hm)

lemma groups_card (hd : 0 < d) (hm : 0 < m) (F J : ℝ) :
    (groups d F J m).card ≤ m.divisors.card := by
  refine card_le_card_of_injOn (fun t => t.2) ?_ ?_
  · intro t ht
    refine Nat.mem_divisors.mpr ⟨?_,hm.ne'⟩
    rw [←(mem_filter.mp ht).2]
    exact dvd_mul_left _ _
  intro a ha b hb e
  have h : d*a.1*a.2=d*b.1*b.2 := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have hp : 0 < a.2 :=
    (mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp ha).1).1).2).1
  dsimp only at e
  rw [←e] at h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.eq_of_mul_eq_mul_right hp h)) e

end MovingPlane.Dispersion
end

/-! ### DispCollect -/

/-! An exact collected coefficient and its divisor bound. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

open MeasureTheory
open scoped FourierTransform SchwartzMap
variable {M Z W Q : ℝ} {G Y : ℕ} {σ : ℤ}

variable {d k : ℕ} {F J : ℝ}

def packed (d : ℕ) (F J : ℝ) (k : ℕ) (ξ : ℝ) (m : ℕ) :=
  ∑ t ∈ groups d F J m, narrow F d t.1 * lead k ξ t.2

lemma packed_norm (hd : 0 < d) (hm : 0 < m) (hm' : (m:ℝ) ≤ X)
    (ht : Allowance X T) (F J : ℝ) (k : ℕ) (ξ : ℝ) :
    ‖packed d F J k ξ m‖ ≤ invCost*T := by
  have he : ((groups d F J m).card : ℝ) ≤ T :=
    (Nat.cast_le.mpr (groups_card hd hm F J)).trans (ht.divisors m hm hm')
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => invCost) fun t _ => ?_).trans ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (narrow_le ..)).trans (lead_le ..)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left he invCost_pos.le

lemma packed_sum (hd : 0 < d) (hF : 0 < F) (hJ : 0 < J) (hm : 4*F*J ≤ M)
    (k : ℕ) (ξ : ℝ) (f : ℕ → ℂ) :
    (∑ t ∈ (H F).filter Odd, ∑ j ∈ H J, narrow F d t * lead k ξ j * f (d*t*j)) =
    ∑ m ∈ Icc 1 ⌊M⌋₊, packed d F J k ξ m * f m := by
  let b (t : ℕ × ℕ) := narrow F d t.1 * lead k ξ t.2
  have he := sum_fiberwise_of_maps_to (combine_mem hd hF hJ hm)
    (fun t => b t * f (combine d t))
  refine Eq.trans (sum_product _ _ (fun t => b t * f (combine d t))).symm ?_
  calc
    _ = ∑ t ∈ grid d F J, b t * f (combine d t) := by
      symm
      refine sum_subset (filter_subset ..) fun t ht h => ?_
      have hh : 2*F < (↑(d*t.1:ℕ):ℝ) := lt_of_not_ge fun h' => h (mem_filter.mpr ⟨ht,h'⟩)
      simp only [b,narrow_out hF hh,zero_mul,zero_mul]
    _ = _ := by
      rw [←he]
      refine sum_congr rfl fun m _ => ?_
      rw [packed,sum_mul]
      exact sum_congr rfl fun t ht => congrArg (b t * ·) (congrArg f (mem_filter.mp ht).2)

lemma I_mem {m : ℕ} (hm : 0 < M) (h : m ∈ Icc 1 ⌊M⌋₊) :
    0 < m ∧ (m:ℝ) ≤ M :=
  ⟨(mem_Icc.mp h).1,(Nat.cast_le.mpr (mem_Icc.mp h).2).trans (Nat.floor_le hm.le)⟩

end MovingPlane.Dispersion
end

/-! ### DispTwo -/

/-! Two geometric shapes, using the same estimate after collecting products. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

open MeasureTheory
open scoped FourierTransform SchwartzMap
variable {M Z W Q : ℝ} {G Y : ℕ} {σ : ℤ}

variable {d k : ℕ} {F J : ℝ}

def firstSum (d : ℕ) (F J : ℝ) (k : ℕ) (W₁ W₂ : ℝ → ℂ)
    (B N₀ : ℝ) (D u v r s : ℕ) (σ : ℤ) (C ξ : ℝ) (Y : ℕ) :=
  ∑ t ∈ (H F).filter Odd, ∑ j ∈ H J, ∑ n ∈ H N₀,
    narrow F d t * lead k ξ j * bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 D u v n *
      geomDisp r s σ C (-ξ) (d*t*j) (Y*n)

def lastSum (a : ℕ → ℂ) (J : ℝ) (k : ℕ) (W₁ W₂ : ℝ → ℂ)
    (B N₀ : ℝ) (D u v r s : ℕ) (σ : ℤ) (C ξ : ℝ) (Y : ℕ) :=
  ∑ j ∈ H J, ∑ n ∈ H N₀,
    a j * lead k ξ j * bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 D u v n *
      geomDisp r s σ C (-ξ) j (Y*n)

lemma firstSum_eq (hd : 0 < d) (hF : 0 < F) (hJ : 0 < J) (hm : 4*F*J ≤ M)
    (k : ℕ) (W₁ W₂ : ℝ → ℂ) (B N₀ : ℝ) (D u v r s : ℕ) (σ : ℤ) (C ξ : ℝ) (Y : ℕ) :
    firstSum d F J k W₁ W₂ B N₀ D u v r s σ C ξ Y =
      block (Icc 1 ⌊M⌋₊) (packed d F J k ξ) dyadBumpC W₁ W₂ B N₀ D u v r s σ C (-ξ) Y := by
  have he := packed_sum hd hF hJ hm k ξ (fun m =>
    ∑ n ∈ H N₀, bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 D u v n * geomDisp r s σ C (-ξ) m (Y*n))
  simpa only [firstSum,block,mul_sum,←mul_assoc] using he

lemma firstSum_le (hd : 0 < d) (hF : 0 < F) (hJ : 0 < J) (hm : 4*F*J ≤ M)
    (k : ℕ) (h₁ : ∀ x, ‖W₁ x‖ ≤ K) (h₂ : ∀ x, ‖W₂ x‖ ≤ K)
    (hs : Slot X M B C Z Q U V G L Y D u v r s)
    (ht : Allowance X T) (hσ : |σ| = 1) (ξ N₀ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z * firstSum d F J k W₁ W₂ B N₀ D u v r s σ C ξ Y‖ ≤
      basic T (invCost*T) K M Z B L G Q U V * common (Y*D) u v * (1+|ξ|)^2 := by
  rw [norm_mul,firstSum_eq hd hF hJ hm]
  refine (mul_le_of_le_one_left (norm_nonneg _) hz).trans
    (block_le _ _ (fun _ h => I_mem hs.mp h) ?_
      (mul_pos invCost_pos ht.pos).le bump_bd h₁ h₂ hs ht hσ ξ N₀)
  intro m h
  obtain ⟨hp,he⟩ := I_mem hs.mp h
  exact packed_norm hd hp (he.trans hs.fit.top) ht .. 

lemma lastSum_le (hJ : 0 < J) (hm : 2*J ≤ M)
    (k : ℕ) (h₁ : ∀ x, ‖W₁ x‖ ≤ K) (h₂ : ∀ x, ‖W₂ x‖ ≤ K)
    (hs : Slot X M B C Z Q U V G L Y D u v r s)
    (ht : Allowance X T) (hσ : |σ| = 1) (ξ N₀ : ℝ) {a : ℕ → ℂ} (ha : ∀ j, ‖a j‖ ≤ 1) :
    ‖lastSum a J k W₁ W₂ B N₀ D u v r s σ C ξ Y‖ ≤
      basic T (invCost*T) K M Z B L G Q U V * common (Y*D) u v * (1+|ξ|)^2 := by
  refine block_le (H J) (fun j => a j * lead k ξ j) ?_ ?_
    (mul_pos invCost_pos ht.pos).le bump_bd h₁ h₂ hs ht hσ ξ N₀
  · intro j hj
    obtain ⟨hp,he⟩ := I_mem (mul_pos (by norm_num) hJ) hj
    exact ⟨hp,he.trans hm⟩
  intro j _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans
    ((lead_le ..).trans (le_mul_of_one_le_right invCost_pos.le ht.one))

end MovingPlane.Dispersion
end
