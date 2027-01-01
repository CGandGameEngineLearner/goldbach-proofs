import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerA3

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroPermCmp

/-!
Window lower bound Case A, Part 4: `(Ex5)` estimates (`ex5_T_bound`,
`ex5_Z_avg_bound`, `ex5_U_bound`) for `prodBlocks` under longitudinal phase.
-/

namespace FerroHelix

section LowerA4

/-! ### 3. `(Ex5)` estimates for `prodBlocks` under longitudinal phase `ω_±` -/

private lemma pull_insert_self' {l m z : ℕ} (hz : 0 < z) (hzm : z * m ≤ l + 3)
    (s : Fin z × Fin z → ZMod (l + 3)) (b b' : blkIdx z) (a : X (rectBox (fun _ => m)))
    (A : Config (torus l)) :
    (Finset.univ.filter fun c => blkOff l m z s b' c ∈ insert (blkOff l m z s b a) A) =
    if b' = b then insert a (Finset.univ.filter fun c => blkOff l m z s b' c ∈ A)
    else Finset.univ.filter fun c => blkOff l m z s b' c ∈ A := by
  by_cases h : b' = b
  · subst h; rw [ite_eq_left rfl]; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro (he | hh)
      · left; exact (Prod.mk.inj (blkOff_injective hz hzm s he)).2
      · right; exact hh
    · rintro (rfl | hh)
      · left; rfl
      · right; exact hh
  · rw [ite_eq_right h]; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro (he | hh)
      · exact absurd (Prod.mk.inj (blkOff_injective hz hzm s he)).1 h
      · exact hh
    · intro hh; right; exact hh

lemma norm_cexp_twist_sub_one {l : ℕ} (sgn : Bool) (a b : ℕ) :
    ‖Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (a : ℂ) / R l)) -
     Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (b : ℂ) / R l))‖ ≤
    2 * Real.pi * |(a : ℝ) - b| / R l := by
  set σ : ℝ := if sgn then 1 else -1
  have h1 : (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (a : ℂ) / R l) =
      Complex.I * ((σ * (2 * Real.pi * (a : ℝ) / R l) : ℝ) : ℂ) := by
    cases sgn <;> (dsimp [σ]; push_cast; ring)
  have h2 : (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (b : ℂ) / R l) =
      Complex.I * ((σ * (2 * Real.pi * (b : ℝ) / R l) : ℝ) : ℂ) := by
    cases sgn <;> (dsimp [σ]; push_cast; ring)
  rw [h1, h2]
  have hfac : Complex.exp (Complex.I * ((σ * (2 * Real.pi * (a : ℝ) / R l) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((σ * (2 * Real.pi * (b : ℝ) / R l) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((σ * (2 * Real.pi * (b : ℝ) / R l) : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((σ * (2 * Real.pi * ((a : ℝ) - b) / R l) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  set θ : ℝ := σ * (2 * Real.pi * ((a : ℝ) - b) / R l)
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, mul_one, sub_zero, add_zero]
    have him : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, mul_one, add_zero, sub_zero, zero_add]
    have hns : ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      have hc := Real.cos_two_mul (θ / 2)
      have hs := Real.sin_two_mul (θ / 2)
      have hpy := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc hs
      rw [hc, hs]
      linear_combination (4 * Real.cos (θ / 2) ^ 2 - 4) * hpy
    have h2 : |2 * Real.sin (θ / 2)| ^ 2 = ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1‖ ^ 2 := by
      rw [sq_abs, hns]
    rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← abs_mul]
    nlinarith only [h2, norm_nonneg ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1),
      abs_nonneg (2 * Real.sin (θ / 2))]
  rw [hsq]
  have hs := Real.abs_sin_le_abs (x := θ / 2)
  have hσ : |σ| = 1 := by cases sgn <;> simp [σ]
  have hθ : |θ| = 2 * Real.pi * |(a : ℝ) - b| / R l := by
    dsimp [θ]; rw [abs_mul, hσ, one_mul, abs_div, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos (R_pos l)]
  linarith only [hs, hθ, show |θ / 2| = |θ| / 2 by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]

/-- `(Ex5)` part 1: `‖T ω_± φ‖² / N ≤ 4 π² K (m / R)² ‖φ‖²`. -/
lemma ex5_T_bound {l m z K : ℕ} (hz : 0 < z) (hzm : z * m ≤ l + 3)
    (s : Fin z × Fin z → ZMod (l + 3)) (k : blkIdx z → ℕ) (hk : ∀ b, k b ≤ K)
    (f : blkIdx z → Config (rectBox (fun _ => m)) → ℝ)
    (htop : ∀ b, Top (k b) (f b)) (sgn : Bool) :
    let ω : X (torus l) → ℂ := fun x =>
      Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l))
    let φ := prodBlocks hz hzm s f
    cnormSq (TC ω φ) / (V (torus l) : ℝ) ≤
      4 * Real.pi ^ 2 * (K : ℝ) * ((m : ℝ) / R l) ^ 2 * cnormSq φ := by
  intro ω φ
  have hω_norm : ∀ x, ‖ω x‖ = 1 := fun x => by
    dsimp [ω]; set σ : ℝ := if sgn then 1 else -1
    have harg : (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l) =
        Complex.I * ((σ * (2 * Real.pi * ((x 0).val : ℝ) / R l) : ℝ) : ℂ) := by
      cases sgn <;> (dsimp [σ]; push_cast; ring)
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  have hω_add : ∀ (u v : ZMod (l + 3)),
      Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((u + v).val : ℂ) / R l)) =
      Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u.val : ℂ) / R l)) *
      Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (v.val : ℂ) / R l)) := by
    intro u v; rw [← Complex.exp_add]
    have hv : (u + v).val = u.val + v.val ∨ (u + v).val + (l + 3) = u.val + v.val := by
      have h1 := ZMod.val_add u v
      have hlt1 := ZMod.val_lt u; have hlt2 := ZMod.val_lt v
      rw [h1]
      by_cases h : u.val + v.val < l + 3
      · left; exact Nat.mod_eq_of_lt h
      · right; have := Nat.mod_eq_sub_mod (by omega : l + 3 ≤ u.val + v.val)
        rw [Nat.mod_eq_of_lt (by omega : u.val + v.val - (l + 3) < l + 3)] at this; omega
    rcases hv with he | he
    · congr 1; push_cast [he]; ring
    · have hc : ((u + v).val : ℂ) = (u.val : ℂ) + (v.val : ℂ) - R l := by
        have h : ((u + v).val : ℂ) + ((l + 3 : ℕ) : ℂ) = (u.val : ℂ) + (v.val : ℂ) := by exact_mod_cast he
        unfold R; push_cast at h ⊢; linear_combination h
      have hR0 : (R l : ℂ) ≠ 0 := by exact_mod_cast (R_pos l).ne'
      have hdiff : (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((u + v).val : ℂ) / R l) =
          ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u.val : ℂ) / R l) +
           (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (v.val : ℂ) / R l)) -
          (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I) := by
        rw [hc]; field_simp [hR0]
      rw [hdiff, Complex.exp_sub]
      cases sgn
      · simp only [Bool.false_eq_true, ite_false, neg_one_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, div_one]
      · simp only [ite_true, one_mul, Complex.exp_two_pi_mul_I, div_one]
  set S := Finset.univ.image (fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2)
  let pull : Config (torus l) → blkIdx z → Config (rectBox (fun _ => m)) :=
    fun A b => Finset.univ.filter fun a => blkOff l m z s b a ∈ A
  let ωb : blkIdx z → ℂ := fun b =>
    Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I *
      ((s (b.2.1, b.2.2) + ((b.1.val * (l + 3) / z : ℕ) : ZMod (l + 3))).val : ℂ) / R l))
  let Tblk : blkIdx z → CState l := fun b A =>
    if A ⊆ S then
      ∑ a : X (rectBox (fun _ => m)),
        if a ∈ pull A b then 0 else (ω (blkOff l m z s b a) - ωb b) * φ (insert (blkOff l m z s b a) A)
    else 0
  have hTC_eq : TC ω φ = fun A => ∑ b : blkIdx z, Tblk b A := by
    funext A; unfold TC
    by_cases hsub : A ⊆ S
    · have hout : ∑ x ∈ Finset.univ.filter (fun x => x ∉ S),
          (if x ∈ A then (0 : ℂ) else ω x * φ (insert x A)) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hns : ¬(insert x A ⊆ S) := fun h => (Finset.mem_filter.mp hx).2 (h (Finset.mem_insert_self x A))
          by_cases hxa : x ∈ A
          · simp [hxa]
          · simp only [hxa, ite_false]; change ω x * (if insert x A ⊆ S then _ else 0) = 0
            rw [ite_eq_right hns, mul_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ S), hout, add_zero]
      have hbij : ∑ x ∈ Finset.univ.filter (fun x => x ∈ S),
            (if x ∈ A then (0 : ℂ) else ω x * φ (insert x A)) =
          ∑ b : blkIdx z, ∑ a : X (rectBox (fun _ => m)),
            if a ∈ pull A b then 0 else ω (blkOff l m z s b a) * φ (insert (blkOff l m z s b a) A) := by
        have hfp : (∑ b : blkIdx z, ∑ a : X (rectBox (fun _ => m)),
              if a ∈ pull A b then (0 : ℂ) else ω (blkOff l m z s b a) * φ (insert (blkOff l m z s b a) A)) =
            ∑ p : blkIdx z × X (rectBox (fun _ => m)),
              if p.2 ∈ pull A p.1 then (0 : ℂ) else ω (blkOff l m z s p.1 p.2) * φ (insert (blkOff l m z s p.1 p.2) A) :=
          (Fintype.sum_prod_type (f := fun p : blkIdx z × X (rectBox (fun _ => m)) =>
            if p.2 ∈ pull A p.1 then (0 : ℂ) else ω (blkOff l m z s p.1 p.2) * φ (insert (blkOff l m z s p.1 p.2) A))).symm
        rw [hfp]
        exact (Finset.sum_bij (fun p _ => blkOff l m z s p.1 p.2)
          (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩)
          (fun _ _ _ _ h => blkOff_injective hz hzm s h)
          (fun x hx => by
            obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
            exact ⟨p, Finset.mem_univ p, hp⟩)
          (fun p _ => by
            have hm : blkOff l m z s p.1 p.2 ∈ A ↔ p.2 ∈ pull A p.1 := by simp [pull]
            by_cases ha : p.2 ∈ pull A p.1 <;> simp [hm, ha])).symm
      rw [hbij]; refine Finset.sum_congr rfl fun b _ => ?_
      dsimp [Tblk]; rw [ite_eq_left hsub]
      have hzero : ∑ a : X (rectBox (fun _ => m)),
          (if a ∈ pull A b then (0 : ℂ) else ωb b * φ (insert (blkOff l m z s b a) A)) = 0 := by
        have hfac : ∀ a : X (rectBox (fun _ => m)),
            (if a ∈ pull A b then (0 : ℂ) else ωb b * φ (insert (blkOff l m z s b a) A)) =
            (ωb b * ∏ b' ∈ Finset.univ.erase b, (f b' (pull A b') : ℂ)) *
            (if a ∈ pull A b then (0 : ℂ) else (f b (insert a (pull A b)) : ℂ)) := fun a => by
          by_cases ha : a ∈ pull A b
          · simp [ha]
          · simp only [ha, ite_false]
            have hins : insert (blkOff l m z s b a) A ⊆ S :=
              Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ (b, a))) hsub
            dsimp [φ, prodBlocks]; rw [ite_eq_left hins, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
            have hb_p := pull_insert_self' hz hzm s b b a A; simp only [ite_true] at hb_p
            change ωb b * ((f b (pull (insert (blkOff l m z s b a) A) b) : ℂ) *
              ∏ b' ∈ Finset.univ.erase b, (f b' (pull (insert (blkOff l m z s b a) A) b') : ℂ)) = _
            have hb_p' : pull (insert (blkOff l m z s b a) A) b = insert a (pull A b) := hb_p
            rw [hb_p', show ∏ b' ∈ Finset.univ.erase b, (f b' (pull (insert (blkOff l m z s b a) A) b') : ℂ) =
                ∏ b' ∈ Finset.univ.erase b, (f b' (pull A b') : ℂ) from
              Finset.prod_congr rfl fun b' hb' => by
                have hne : b' ≠ b := (Finset.mem_erase.mp hb').1
                have := pull_insert_self' hz hzm s b b' a A; simp only [hne, ite_false] at this
                exact congrArg (fun S => (f b' S : ℂ)) this]; ring
        simp_rw [hfac, ← Finset.mul_sum]
        have ht0 : ∑ a : X (rectBox (fun _ => m)), (if a ∈ pull A b then (0 : ℂ) else (f b (insert a (pull A b)) : ℂ)) = 0 := by
          have h := (htop b).2 (pull A b)
          have hcast : (∑ a : X (rectBox (fun _ => m)), if a ∈ pull A b then (0 : ℂ) else (f b (insert a (pull A b)) : ℂ)) =
              ((∑ a : X (rectBox (fun _ => m)), if a ∈ pull A b then (0 : ℝ) else f b (insert a (pull A b)) : ℝ) : ℂ) := by
            push_cast; exact Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ pull A b <;> simp [ha]
          rw [hcast, h, Complex.ofReal_zero]
        rw [ht0, mul_zero]
      have hsub_eq : ∑ a : X (rectBox (fun _ => m)),
            (if a ∈ pull A b then (0 : ℂ) else (ω (blkOff l m z s b a) - ωb b) * φ (insert (blkOff l m z s b a) A)) =
          (∑ a : X (rectBox (fun _ => m)), if a ∈ pull A b then (0 : ℂ) else ω (blkOff l m z s b a) * φ (insert (blkOff l m z s b a) A)) -
          (∑ a : X (rectBox (fun _ => m)), if a ∈ pull A b then (0 : ℂ) else ωb b * φ (insert (blkOff l m z s b a) A)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      rw [hsub_eq, hzero, sub_zero]
    · refine (Finset.sum_eq_zero fun x _ => ?_).trans (Finset.sum_eq_zero fun b _ => by simp [Tblk, hsub]).symm
      have hns : ¬(insert x A ⊆ S) := fun h => hsub (Finset.Subset.trans (Finset.subset_insert x A) h)
      by_cases hx : x ∈ A
      · simp [hx]
      · simp only [hx, ite_false]; change ω x * (if insert x A ⊆ S then _ else 0) = 0
        rw [ite_eq_right hns, mul_zero]
  have hTblk_supp : ∀ b A, Tblk b A ≠ 0 → (∀ b' : blkIdx z, (pull A b').card = if b' = b then k b - 1 else k b') := by
    intro b A hne b'
    dsimp [Tblk] at hne
    by_cases hsub : A ⊆ S
    · rw [ite_eq_left hsub] at hne
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      by_cases ham : a ∈ pull A b
      · simp [ham] at ha
      · simp only [ham, ite_false] at ha
        have hφ_ne : φ (insert (blkOff l m z s b a) A) ≠ 0 := right_ne_zero_of_mul ha
        have hins : insert (blkOff l m z s b a) A ⊆ S :=
          Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ (b, a))) hsub
        dsimp [φ, prodBlocks] at hφ_ne; rw [ite_eq_left hins] at hφ_ne
        have hf_ne := Finset.prod_ne_zero_iff.mp hφ_ne b' (Finset.mem_univ b')
        have hc : (pull (insert (blkOff l m z s b a) A) b').card = k b' := by
          by_contra hnc; exact hf_ne (by rw [(htop b').1 _ hnc]; simp)
        have hp := pull_insert_self' hz hzm s b b' a A
        by_cases hbb : b' = b
        · subst hbb; simp only [ite_true] at hp ⊢
          rw [show pull (insert (blkOff l m z s b' a) A) b' = insert a (pull A b') from hp,
            Finset.card_insert_of_notMem ham] at hc; omega
        · simp only [hbb, ite_false] at hp ⊢
          rw [show pull (insert (blkOff l m z s b a) A) b' = pull A b' from hp] at hc; exact hc
    · simp [hsub] at hne
  have horth_sum : cnormSq (TC ω φ) = ∑ b : blkIdx z, cnormSq (Tblk b) := by
    rw [hTC_eq]; unfold cnormSq; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hex : ∃ b : blkIdx z, Tblk b A ≠ 0
    · obtain ⟨b0, hb0⟩ := hex
      have huniq : ∀ b : blkIdx z, b ≠ b0 → Tblk b A = 0 := fun b hne => by
        by_contra hb
        have h1 := hTblk_supp b0 A hb0 b0
        have h2 := hTblk_supp b A hb b0
        simp only [ite_true, Ne.symm hne, ite_false] at h1 h2
        have hpos : 0 < k b0 := by
          have := hTblk_supp b0 A hb0 b0; simp only [ite_true] at this
          have hA_ne : ¬((pull A b0).card = k b0) := by
            intro heq; dsimp [Tblk] at hb0
            by_cases hsub : A ⊆ S
            · rw [ite_eq_left hsub] at hb0
              obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb0
              by_cases ham : a ∈ pull A b0
              · simp [ham] at ha
              · simp only [ham, ite_false] at ha
                have hφ_ne := right_ne_zero_of_mul ha
                have hins : insert (blkOff l m z s b0 a) A ⊆ S :=
                  Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ (b0, a))) hsub
                dsimp [φ, prodBlocks] at hφ_ne; rw [ite_eq_left hins] at hφ_ne
                have hf_ne := Finset.prod_ne_zero_iff.mp hφ_ne b0 (Finset.mem_univ b0)
                have hcp := pull_insert_self' hz hzm s b0 b0 a A; simp only [ite_true] at hcp
                have hc2 : (insert a (pull A b0)).card = k b0 := by
                  by_contra hnc; apply hf_ne
                  change (f b0 (pull (insert (blkOff l m z s b0 a) A) b0) : ℂ) = 0
                  rw [show pull (insert (blkOff l m z s b0 a) A) b0 = insert a (pull A b0) from hcp,
                    (htop b0).1 _ hnc, Complex.ofReal_zero]
                rw [Finset.card_insert_of_notMem ham, heq] at hc2; omega
            · simp [hsub] at hb0
          omega
        omega
      change ‖∑ b : blkIdx z, Tblk b A‖ ^ 2 = ∑ b : blkIdx z, ‖Tblk b A‖ ^ 2
      rw [Finset.sum_eq_single b0 (fun b _ hne => huniq b hne) (by simp),
        Finset.sum_eq_single b0 (fun b _ hne => by rw [huniq b hne]; simp) (by simp)]
    · push Not at hex; simp [hex]
  have hblk_bd : ∀ b : blkIdx z,
      cnormSq (Tblk b) ≤ (m : ℝ) ^ 3 * (2 * Real.pi * (m : ℝ) / R l) ^ 2 * (k b : ℝ) * cnormSq φ := fun b => by
    have hdiff : ∀ a : X (rectBox (fun _ => m)), ‖ω (blkOff l m z s b a) - ωb b‖ ≤ 2 * Real.pi * (m : ℝ) / R l := fun a => by
      dsimp only [ω, ωb, blkOff, blkIdx] at b ⊢
      simp only [ite_true]
      set u0 : ZMod (l + 3) := s (b.2.1, b.2.2) + ((b.1.val * (l + 3) / z : ℕ) : ZMod (l + 3))
      have heq : s (b.2.1, b.2.2) + ((b.1.val * (l + 3) / z + (a 0).val : ℕ) : ZMod (l + 3)) =
          u0 + ((a 0).val : ZMod (l + 3)) := by dsimp [u0]; push_cast; ring
      rw [heq, hω_add, show Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u0.val : ℂ) / R l)) *
          Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((((a 0).val : ZMod (l + 3)).val : ℕ) : ℂ) / R l)) -
          Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u0.val : ℂ) / R l)) =
          Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u0.val : ℂ) / R l)) *
          (Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((((a 0).val : ZMod (l + 3)).val : ℕ) : ℂ) / R l)) - 1) by ring,
        norm_mul]
      have hu1 : ‖Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u0.val : ℂ) / R l))‖ = 1 := by
        set σ : ℝ := if sgn then 1 else -1
        have harg : (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u0.val : ℂ) / R l) =
            Complex.I * ((σ * (2 * Real.pi * (u0.val : ℝ) / R l) : ℝ) : ℂ) := by
          cases sgn <;> (dsimp [σ]; push_cast; ring)
        rw [harg, Complex.norm_exp_I_mul_ofReal]
      rw [hu1, one_mul]
      have hmlt : (a 0).val < l + 3 := by
        have ha_lt : (a 0).val < m := (a 0).isLt
        have : 1 * m ≤ z * m := Nat.mul_le_mul_right m hz
        omega
      rw [ZMod.val_natCast_of_lt hmlt]
      have hb1 := norm_cexp_twist_sub_one (l := l) sgn (a 0).val 0
      simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, sub_zero] at hb1
      rw [abs_of_nonneg (Nat.cast_nonneg ((a 0).val))] at hb1
      exact hb1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast (a 0).isLt.le) (by positivity)) (R_pos l).le)
    have hpt : ∀ A : Config (torus l),
        ‖Tblk b A‖ ^ 2 ≤ ((m : ℝ) ^ 3 * (2 * Real.pi * (m : ℝ) / R l) ^ 2) *
          ∑ a : X (rectBox (fun _ => m)), if a ∈ pull A b then (0 : ℝ) else ‖φ (insert (blkOff l m z s b a) A)‖ ^ 2 := fun A => by
      dsimp [Tblk]; by_cases hsub : A ⊆ S
      · rw [ite_eq_left hsub]
        have htri : ‖∑ a : X (rectBox (fun _ => m)), if a ∈ pull A b then 0 else (ω (blkOff l m z s b a) - ωb b) * φ (insert (blkOff l m z s b a) A)‖ ≤
            ∑ a : X (rectBox (fun _ => m)), (2 * Real.pi * (m : ℝ) / R l) *
              (if a ∈ pull A b then 0 else ‖φ (insert (blkOff l m z s b a) A)‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          by_cases ha : a ∈ pull A b
          · simp [ha]
          · simp only [ha, ite_false, norm_mul]
            exact mul_le_mul_of_nonneg_right (hdiff a) (norm_nonneg _)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : X (rectBox (fun _ => m)) => 2 * Real.pi * (m : ℝ) / R l)
          (fun a : X (rectBox (fun _ => m)) => if a ∈ pull A b then (0 : ℝ) else ‖φ (insert (blkOff l m z s b a) A)‖)
        have hcard : ∑ _a : X (rectBox (fun _ => m)), (2 * Real.pi * (m : ℝ) / R l) ^ 2 =
            (m : ℝ) ^ 3 * (2 * Real.pi * (m : ℝ) / R l) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; congr 1
          have : Fintype.card (X (rectBox (fun _ => m))) = m ^ 3 := by
            change Fintype.card (Fin 3 → Fin m) = m ^ 3; simp
          exact_mod_cast this
        have hsq_if : ∀ a : X (rectBox (fun _ => m)),
            (if a ∈ pull A b then (0 : ℝ) else ‖φ (insert (blkOff l m z s b a) A)‖) ^ 2 =
            if a ∈ pull A b then 0 else ‖φ (insert (blkOff l m z s b a) A)‖ ^ 2 := fun a => by split_ifs <;> simp
        rw [hcard] at hcs; simp_rw [hsq_if] at hcs
        exact hsq.trans hcs
      · simp only [hsub, ite_false, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    have hcnt : ∑ A : Config (torus l), ∑ a : X (rectBox (fun _ => m)),
          (if a ∈ pull A b then (0 : ℝ) else ‖φ (insert (blkOff l m z s b a) A)‖ ^ 2) =
        (k b : ℝ) * cnormSq φ := by
      rw [Finset.sum_comm]
      have hre : ∀ a : X (rectBox (fun _ => m)), ∑ A : Config (torus l),
            (if a ∈ pull A b then (0 : ℝ) else ‖φ (insert (blkOff l m z s b a) A)‖ ^ 2) =
          ∑ B : Config (torus l), if blkOff l m z s b a ∈ B then ‖φ B‖ ^ 2 else 0 := fun a => by
        let x := blkOff l m z s b a
        rw [show (∑ A : Config (torus l), if a ∈ pull A b then (0 : ℝ) else ‖φ (insert x A)‖ ^ 2) =
            ∑ A ∈ Finset.univ.filter (fun A : Config (torus l) => x ∉ A), ‖φ (insert x A)‖ ^ 2 by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun A _ => by
            have : a ∈ pull A b ↔ x ∈ A := by simp [pull, x]
            by_cases hx : x ∈ A <;> simp [this, hx],
          ← Finset.sum_filter]
        exact Finset.sum_bij (fun A _ => insert x A)
          (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x A⟩)
          (fun A1 h1 A2 h2 he => by
            have := congrArg (fun T => T.erase x) he
            rwa [Finset.erase_insert (Finset.mem_filter.mp h1).2,
              Finset.erase_insert (Finset.mem_filter.mp h2).2] at this)
          (fun B hB => ⟨B.erase x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase x B⟩,
            Finset.insert_erase (Finset.mem_filter.mp hB).2⟩)
          (fun _ _ => rfl)
      simp_rw [hre]; rw [Finset.sum_comm]
      calc ∑ B : Config (torus l), ∑ a : X (rectBox (fun _ => m)), (if blkOff l m z s b a ∈ B then ‖φ B‖ ^ 2 else 0)
          = ∑ B : Config (torus l), ((pull B b).card : ℝ) * ‖φ B‖ ^ 2 :=
            Finset.sum_congr rfl fun B _ => by
              simp only [pull, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        _ = ∑ B : Config (torus l), (k b : ℝ) * ‖φ B‖ ^ 2 :=
            Finset.sum_congr rfl fun B _ => by
              by_cases hc : (pull B b).card = k b
              · rw [hc]
              · have h0 : φ B = 0 := by
                  dsimp [φ, prodBlocks]; split_ifs
                  · exact Finset.prod_eq_zero (Finset.mem_univ b) (by rw [(htop b).1 _ hc]; simp)
                  · rfl
                simp [h0]
        _ = (k b : ℝ) * cnormSq φ := by rw [← Finset.mul_sum]; rfl
    calc cnormSq (Tblk b) ≤ ((m : ℝ) ^ 3 * (2 * Real.pi * (m : ℝ) / R l) ^ 2) *
            ∑ A, ∑ a, (if a ∈ pull A b then (0 : ℝ) else ‖φ (insert (blkOff l m z s b a) A)‖ ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun A _ => hpt A
      _ = _ := by rw [hcnt]; ring
  rw [horth_sum]
  have hsum_le : ∑ b : blkIdx z, cnormSq (Tblk b) ≤
      (z : ℝ) ^ 3 * (m : ℝ) ^ 3 * (2 * Real.pi * (m : ℝ) / R l) ^ 2 * (K : ℝ) * cnormSq φ := by
    calc _ ≤ ∑ _b : blkIdx z, (m : ℝ) ^ 3 * (2 * Real.pi * (m : ℝ) / R l) ^ 2 * (K : ℝ) * cnormSq φ :=
          Finset.sum_le_sum fun b _ => (hblk_bd b).trans (by
            have hk' : (k b : ℝ) ≤ K := by exact_mod_cast hk b
            have := cnormSq_nonneg φ
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (by positivity)) this)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, show Fintype.card (blkIdx z) = z ^ 3 by
            change Fintype.card (Fin z × Fin z × Fin z) = z ^ 3; simp; ring, nsmul_eq_mul]
          push_cast; ring
  have hvol_ge : (z : ℝ) ^ 3 * (m : ℝ) ^ 3 ≤ (V (torus l) : ℝ) := by
    rw [V_eq_R_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by unfold R; exact_mod_cast hzm) 3
  have hVp : (0 : ℝ) < V (torus l) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  rw [div_le_iff₀ hVp]
  refine hsum_le.trans ?_
  have h1 := mul_le_mul_of_nonneg_right hvol_ge (show 0 ≤ (2 * Real.pi * (m : ℝ) / R l) ^ 2 * (K : ℝ) * cnormSq φ by
    have := cnormSq_nonneg φ; positivity)
  linarith only [h1, show (V (torus l) : ℝ) * ((2 * Real.pi * (m : ℝ) / R l) ^ 2 * (K : ℝ) * cnormSq φ) =
      4 * Real.pi ^ 2 * (K : ℝ) * ((m : ℝ) / R l) ^ 2 * cnormSq φ * (V (torus l) : ℝ) by ring]

/-- Sum of `exp(± 2 π i x / R)` over `ZMod (l + 3)` vanishes. -/
lemma sum_cexp_zmod_zero (l : ℕ) (sgn : Bool) :
    ∑ u : ZMod (l + 3),
      Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u.val : ℂ) / R l)) = 0 := by
  set r : ℂ := Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I / R l))
  have hr_ne : r ≠ 1 := by
    intro h; rw [Complex.exp_eq_one_iff] at h; obtain ⟨n, hn⟩ := h
    have hR0 : (R l : ℂ) ≠ 0 := by exact_mod_cast (R_pos l).ne'
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (if sgn then (1 : ℂ) else -1) = (n : ℂ) * R l := by
      have : (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) * R l := by
        rw [← mul_div_assoc, div_eq_iff hR0] at hn; linear_combination hn
      exact mul_right_cancel₀ hpi (by linear_combination this)
    have hre := congrArg Complex.re hmul
    have hR3 : 3 ≤ R l := R_ge_three l
    have habs : (1 : ℝ) = |(n : ℝ)| * R l := by
      have h1 : |((if sgn then (1 : ℂ) else -1).re)| = 1 := by cases sgn <;> norm_num
      have h2 : ((n : ℂ) * (R l : ℂ)).re = (n : ℝ) * R l := by
        rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [h2] at hre
      have := congrArg abs hre; rwa [h1, abs_mul, abs_of_pos (R_pos l)] at this
    by_cases hn0 : n = 0
    · subst hn0; simp at habs
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have hR3r : (3 : ℝ) ≤ R l := by exact_mod_cast hR3
      nlinarith only [habs, h1, hR3r]
  have hr_pow : r ^ (l + 3) = 1 := by
    dsimp [r]; rw [← Complex.exp_nat_mul]
    have hR0 : (R l : ℂ) ≠ 0 := by exact_mod_cast (R_pos l).ne'
    have harg : ((l + 3 : ℕ) : ℂ) * ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I / R l)) =
        (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I) := by
      have hReq : (R l : ℂ) = ((l + 3 : ℕ) : ℂ) := by unfold R; push_cast; rfl
      rw [hReq] at hR0 ⊢; field_simp [hR0]
    rw [harg]; cases sgn
    · simp only [Bool.false_eq_true, ite_false, neg_one_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    · simp only [ite_true, one_mul, Complex.exp_two_pi_mul_I]
  have heq : ∑ u : ZMod (l + 3),
        Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u.val : ℂ) / R l)) =
      ∑ j ∈ Finset.range (l + 3), r ^ j := by
    refine Finset.sum_bij (fun u _ => u.val) (fun u _ => Finset.mem_range.mpr (ZMod.val_lt u))
      (fun u1 _ u2 _ h => ZMod.val_injective (l + 3) h)
      (fun j hj => ⟨(j : ZMod (l + 3)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
      (fun u _ => by dsimp [r]; rw [← Complex.exp_nat_mul]; congr 1; ring)
  rw [heq, geom_sum_eq hr_ne, hr_pow, sub_self, zero_div]

/-- `(Ex5)` part 2: column-shift averaged bound `E_s[‖Z ω_± φ‖²] ≤ 200 K² z³ ‖φ‖²`. -/
lemma ex5_Z_avg_bound {l m z K : ℕ} (hz : 2 ≤ z) (hm : 1 ≤ m) (hzm : z * m ≤ l + 3)
    (kcol : Fin z × Fin z → ℕ) (hk : ∀ c, kcol c ≤ K)
    (f : blkIdx z → Config (rectBox (fun _ => m)) → ℝ)
    (htop : ∀ b, Top (kcol (b.2.1, b.2.2)) (f b))
    (hmass : ∀ b, mass (f b) = 1) (sgn : Bool) :
    let ω : X (torus l) → ℂ := fun x =>
      Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l))
    (∑ s : Fin z × Fin z → ZMod (l + 3), cnormSq (ZC ω (prodBlocks (by omega) hzm s f))) /
      ((l + 3 : ℝ) ^ (z ^ 2)) ≤ 200 * (K : ℝ) ^ 2 * (z : ℝ) ^ 3 := by
  intro ω
  have hω_sum0 : ∑ x : X (torus l), ω x = 0 := by
    have : ∑ x : X (torus l), ω x = ∑ u : ZMod (l + 3), (l + 3 : ℂ) ^ 2 *
        Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u.val : ℂ) / R l)) := by
      let e : ZMod (l + 3) × ZMod (l + 3) × ZMod (l + 3) ≃ X (torus l) :=
        { toFun := fun ⟨x0, x1, x2⟩ i => match i with | 0 => x0 | 1 => x1 | 2 => x2
          invFun := fun x => (x 0, x 1, x 2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun x => funext fun i => by fin_cases i <;> rfl }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type]
      have hconst : ∀ v w : ZMod (l + 3), ω (e (u, v, w)) =
          Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u.val : ℂ) / R l)) :=
        fun _ _ => rfl
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      push_cast; ring
    rw [this, ← Finset.mul_sum, sum_cexp_zmod_zero, mul_zero]
  have hZC_norm : ∀ s : Fin z × Fin z → ZMod (l + 3),
      cnormSq (ZC ω (prodBlocks (by omega) hzm s f)) =
      ∑ C : blkIdx z → Config (rectBox (fun _ => m)),
        ‖∑ b : blkIdx z, ∑ a ∈ C b, ω (blkOff l m z s b a)‖ ^ 2 *
        ∏ b : blkIdx z, f b (C b) ^ 2 := fun s => by
    have hZC_eq : ∀ A, ‖ZC ω (prodBlocks (by omega) hzm s f) A‖ ^ 2 =
        ‖∑ x ∈ A, ω x‖ ^ 2 * ‖prodBlocks (by omega) hzm s f A‖ ^ 2 := fun A => by
      unfold ZC
      have hs : ∑ x : X (torus l), ω x * (if x ∈ A then (-1 : ℂ) else 1) = -2 * ∑ x ∈ A, ω x := by
        have h1 : ∀ x : X (torus l), ω x * (if x ∈ A then (-1 : ℂ) else 1) = ω x - 2 * (if x ∈ A then ω x else 0) :=
          fun x => by by_cases hx : x ∈ A <;> simp [hx]; ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hω_sum0, zero_sub,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        ring
      rw [hs, show (-2 * ∑ x ∈ A, ω x) / 2 = -(∑ x ∈ A, ω x) by ring, norm_mul, norm_neg, mul_pow]
    unfold cnormSq; simp_rw [hZC_eq]
    set S := Finset.univ.image (fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A ⊆ S))
      (fun A _ hna => by
        have hns : ¬(A ⊆ S) := fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        change ‖∑ x ∈ A, ω x‖ ^ 2 * ‖if A ⊆ S then _ else (0 : ℂ)‖ ^ 2 = 0
        rw [ite_eq_right hns, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero])]
    refine (Finset.sum_bij (fun C _ => (blkCfgEquiv (by omega) hzm s C).1)
      (fun C _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (blkCfgEquiv (by omega) hzm s C).2⟩)
      (fun _ _ _ _ he => (blkCfgEquiv (by omega) hzm s).injective (Subtype.ext he))
      (fun A hA => ⟨(blkCfgEquiv (by omega) hzm s).symm ⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _,
        congrArg Subtype.val ((blkCfgEquiv (by omega) hzm s).apply_symm_apply _)⟩)
      (fun C _ => by
        congr 1
        · congr 1
          rw [show ((blkCfgEquiv (by omega) hzm s C).1 : Finset (X (torus l))) =
              Finset.univ.biUnion (fun b => (C b).image (blkOff l m z s b)) from rfl,
            Finset.sum_biUnion]
          · exact congrArg norm (Finset.sum_congr rfl fun b _ =>
              (Finset.sum_image (f := ω) (g := blkOff l m z s b) fun a1 _ a2 _ he =>
                (Prod.mk.inj (blkOff_injective (by omega) hzm s he)).2).symm)
          · intro b1 _ b2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
            obtain ⟨a1, _, rfl⟩ := Finset.mem_image.mp hx1
            obtain ⟨a2, _, he⟩ := Finset.mem_image.mp hx2
            exact hne (Prod.mk.inj (blkOff_injective (by omega) hzm s he)).1.symm
        · unfold prodBlocks; rw [ite_eq_left (blkCfgEquiv (by omega) hzm s C).2, norm_prod, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun b _ => ?_
          have hcb : (Finset.univ.filter fun a => blkOff l m z s b a ∈ (blkCfgEquiv (by omega) hzm s C).1) = C b :=
            congr_fun ((blkCfgEquiv (by omega) hzm s).left_inv C) b
          rw [hcb, Complex.norm_real, Real.norm_eq_abs, sq_abs])).symm
  -- Split `Z_b` into expectation `μ_b` + zero-mean centered `Δ_b`.
  let μ0 : blkIdx z → ℂ := fun b =>
    ∑ Cb : Config (rectBox (fun _ => m)),
      (∑ a ∈ Cb, Complex.exp ((if sgn then (1 : ℂ) else -1) *
        (2 * Real.pi * Complex.I * ((b.1.val * (l + 3) / z + (a 0).val : ℕ) : ℂ) / R l))) *
      (f b Cb ^ 2 : ℂ)
  have hω_blk : ∀ (s : Fin z × Fin z → ZMod (l + 3)) (b : blkIdx z) (a : X (rectBox (fun _ => m))),
      ω (blkOff l m z s b a) =
      Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((s (b.2.1, b.2.2)).val : ℂ) / R l)) *
      Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((b.1.val * (l + 3) / z + (a 0).val : ℕ) : ℂ) / R l)) := by
    intro s b a; dsimp only [ω, blkOff, blkIdx] at b ⊢; simp only [ite_true]
    rw [← Complex.exp_add]
    set u := s (b.2.1, b.2.2); set v : ℕ := b.1.val * (l + 3) / z + (a 0).val
    have hvlt : v < l + 3 := (blkOff_slot_lt (by omega) hzm b.1 (a 0)).1
    have hvv : ((v : ZMod (l + 3)).val : ℕ) = v := ZMod.val_natCast_of_lt hvlt
    have hv_sum : (u + (v : ZMod (l + 3))).val = u.val + v ∨ (u + (v : ZMod (l + 3))).val + (l + 3) = u.val + v := by
      rw [ZMod.val_add, hvv]; have := ZMod.val_lt u
      by_cases h : u.val + v < l + 3
      · left; exact Nat.mod_eq_of_lt h
      · right; have := Nat.mod_eq_sub_mod (by omega : l + 3 ≤ u.val + v)
        rw [Nat.mod_eq_of_lt (by omega : u.val + v - (l + 3) < l + 3)] at this; omega
    rcases hv_sum with he | he
    · congr 1; push_cast [he]; ring
    · have hc : ((u + (v : ZMod (l + 3))).val : ℂ) = (u.val : ℂ) + (v : ℂ) - R l := by
        have h : ((u + (v : ZMod (l + 3))).val : ℂ) + ((l + 3 : ℕ) : ℂ) = (u.val : ℂ) + (v : ℂ) := by exact_mod_cast he
        unfold R; push_cast at h ⊢; linear_combination h
      have hR0 : (R l : ℂ) ≠ 0 := by exact_mod_cast (R_pos l).ne'
      have hdiff : (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((u + (v : ZMod (l + 3))).val : ℂ) / R l) =
          ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u.val : ℂ) / R l) +
           (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (v : ℂ) / R l)) -
          (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I) := by
        rw [hc]; field_simp [hR0]
      rw [hdiff, Complex.exp_sub]; cases sgn
      · simp only [Bool.false_eq_true, ite_false, neg_one_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, div_one]
      · simp only [ite_true, one_mul, Complex.exp_two_pi_mul_I, div_one]
  have hcol_norm : ∀ c : Fin z × Fin z, ‖∑ j0 : Fin z, μ0 (j0, c.1, c.2)‖ ≤ 4 * Real.pi * (K : ℝ) := fun c => by
    let e_slot : Fin z → ℂ := fun j0 =>
      Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((j0.val * (l + 3) / z : ℕ) : ℂ) / R l))
    let e_exact : Fin z → ℂ := fun j0 =>
      Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (j0.val : ℂ) / (z : ℂ)))
    have hexact_sum : ∑ j0 : Fin z, e_exact j0 = 0 := by
      set r : ℂ := Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I / (z : ℂ)))
      have hr_ne : r ≠ 1 := by
        intro h; rw [Complex.exp_eq_one_iff] at h; obtain ⟨n, hn⟩ := h
        have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast (by omega : z ≠ 0)
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hmul : (if sgn then (1 : ℂ) else -1) = (n : ℂ) * (z : ℂ) := by
          have : (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I) =
              (n : ℂ) * (2 * Real.pi * Complex.I) * (z : ℂ) := by
            rw [← mul_div_assoc, div_eq_iff hz0] at hn; linear_combination hn
          exact mul_right_cancel₀ hpi (by linear_combination this)
        have hre := congrArg Complex.re hmul
        have habs : (1 : ℝ) = |(n : ℝ)| * z := by
          have h1 : |((if sgn then (1 : ℂ) else -1).re)| = 1 := by cases sgn <;> norm_num
          have h2 : ((n : ℂ) * (z : ℂ)).re = (n : ℝ) * z := by
            rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.natCast_re, Complex.natCast_im]; ring
          rw [h2] at hre
          have := congrArg abs hre
          rwa [h1, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (z : ℝ) by exact_mod_cast Nat.zero_le z)] at this
        by_cases hn0 : n = 0
        · subst hn0; simp at habs
        · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
          have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
          nlinarith only [habs, h1, hz2]
      have hr_pow : r ^ z = 1 := by
        dsimp [r]; rw [← Complex.exp_nat_mul]
        have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast (by omega : z ≠ 0)
        rw [show (z : ℂ) * ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I / (z : ℂ))) =
            (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I) by field_simp [hz0]]
        cases sgn
        · simp only [Bool.false_eq_true, ite_false, neg_one_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
        · simp only [ite_true, one_mul, Complex.exp_two_pi_mul_I]
      have heq : ∑ j0 : Fin z, e_exact j0 = ∑ j ∈ Finset.range z, r ^ j := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j0 _ => by
          dsimp only [e_exact, r]; rw [← Complex.exp_nat_mul]; congr 1
          cases sgn <;> simp only [Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul] <;> ring
      rw [heq, geom_sum_eq hr_ne, hr_pow, sub_self, zero_div]
    have hslot_bd : ‖∑ j0 : Fin z, e_slot j0‖ ≤ 2 * Real.pi * (z : ℝ) / R l := by
      rw [show (∑ j0 : Fin z, e_slot j0) = ∑ j0 : Fin z, (e_slot j0 - e_exact j0) by
        rw [Finset.sum_sub_distrib, hexact_sum, sub_zero]]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin z => 2 * Real.pi / R l) fun j0 _ => ?_).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
      set σ : ℝ := if sgn then 1 else -1
      set θ1 : ℝ := σ * (2 * Real.pi * ((j0.val * (l + 3) / z : ℕ) : ℝ) / R l)
      set θ2 : ℝ := σ * (2 * Real.pi * (j0.val : ℝ) / (z : ℝ))
      have he1 : e_slot j0 = Complex.exp (Complex.I * (θ1 : ℂ)) := by
        dsimp [e_slot, θ1]; cases sgn <;> (dsimp [σ]; push_cast; ring)
      have he2 : e_exact j0 = Complex.exp (Complex.I * (θ2 : ℂ)) := by
        dsimp [e_exact, θ2]; cases sgn <;> (dsimp [σ]; push_cast; ring)
      rw [he1, he2, show Complex.exp (Complex.I * θ1) - Complex.exp (Complex.I * θ2) =
          Complex.exp (Complex.I * θ2) * (Complex.exp (Complex.I * ((θ1 - θ2 : ℝ) : ℂ)) - 1) by
            rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
        norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      have hsin : ‖Complex.exp (Complex.I * ((θ1 - θ2 : ℝ) : ℂ)) - 1‖ ≤ |θ1 - θ2| := by
        have hns : Complex.normSq (Complex.exp (Complex.I * ((θ1 - θ2 : ℝ) : ℂ)) - 1) =
            (2 * Real.sin ((θ1 - θ2) / 2)) ^ 2 := by
          rw [show Complex.I * ((θ1 - θ2 : ℝ) : ℂ) = ((θ1 - θ2 : ℝ) : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
            Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re,
            Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.one_im]
          have hc := Real.cos_two_mul ((θ1 - θ2) / 2)
          have hs := Real.sin_two_mul ((θ1 - θ2) / 2)
          have hp := Real.sin_sq_add_cos_sq ((θ1 - θ2) / 2)
          rw [show 2 * ((θ1 - θ2) / 2) = θ1 - θ2 by ring] at hc hs
          rw [hc, hs]
          linear_combination (4 * Real.cos ((θ1 - θ2) / 2) ^ 2 - 4) * hp
        have hsq := congrArg Real.sqrt hns
        rw [← Complex.norm_def, Real.sqrt_sq_eq_abs, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsq
        rw [hsq]
        linarith only [Real.abs_sin_le_abs (x := (θ1 - θ2) / 2),
          show |(θ1 - θ2) / 2| = |θ1 - θ2| / 2 by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
      refine hsin.trans ?_
      have hdiv_le : ((j0.val * (l + 3) / z : ℕ) : ℝ) ≤ (j0.val : ℝ) * R l / (z : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < z)]
        have : j0.val * (l + 3) / z * z ≤ j0.val * (l + 3) := Nat.div_mul_le_self _ _
        unfold R; exact_mod_cast this
      have hdiv_ge : (j0.val : ℝ) * R l / (z : ℝ) - 1 ≤ ((j0.val * (l + 3) / z : ℕ) : ℝ) := by
        have hlt := Nat.div_add_mod (j0.val * (l + 3)) z
        have hmod : j0.val * (l + 3) % z < z := Nat.mod_lt _ (by omega)
        have h1 : (j0.val : ℝ) * R l ≤ (((j0.val * (l + 3) / z : ℕ) : ℝ) + 1) * (z : ℝ) := by
          unfold R; have : j0.val * (l + 3) < (j0.val * (l + 3) / z + 1) * z := by nlinarith
          exact_mod_cast this.le
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < z)).mpr h1; linarith
      have hσ : |σ| = 1 := by cases sgn <;> simp [σ]
      have hdiff : θ1 - θ2 = σ * (2 * Real.pi / R l) *
          (((j0.val * (l + 3) / z : ℕ) : ℝ) - (j0.val : ℝ) * R l / (z : ℝ)) := by
        dsimp [θ1, θ2]; field_simp [(R_pos l).ne', (by positivity : (0 : ℝ) < z).ne']
      have h2pi_pos : 0 < 2 * Real.pi / R l := div_pos (by linarith only [Real.pi_pos]) (R_pos l)
      rw [hdiff, abs_mul, abs_mul, hσ, one_mul, abs_of_pos h2pi_pos]
      have habs : |((j0.val * (l + 3) / z : ℕ) : ℝ) - (j0.val : ℝ) * R l / (z : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith only [h2pi_pos, habs]
    have hμ_diff : ∀ j0 : Fin z, ‖μ0 (j0, c.1, c.2) - (kcol c : ℂ) * e_slot j0‖ ≤
        (K : ℝ) * (2 * Real.pi * (m : ℝ) / R l) := fun j0 => by
      have hm_eq : ∑ Cb : Config (rectBox (fun _ => m)), (f (j0, c.1, c.2) Cb ^ 2 : ℂ) = 1 := by
        have h := hmass (j0, c.1, c.2); unfold mass dotProduct at h
        exact_mod_cast (by simpa only [sq] using h)
      have hcard_eq : ∀ Cb : Config (rectBox (fun _ => m)), f (j0, c.1, c.2) Cb ≠ 0 →
          (∑ _a ∈ Cb, e_slot j0) = (kcol c : ℂ) * e_slot j0 := fun Cb hne => by
        have hc : Cb.card = kcol c := by by_contra hnc; exact hne ((htop (j0, c.1, c.2)).1 _ hnc)
        simp [Finset.sum_const, hc, nsmul_eq_mul]
      have hrew : μ0 (j0, c.1, c.2) - (kcol c : ℂ) * e_slot j0 =
          ∑ Cb : Config (rectBox (fun _ => m)),
            (∑ a ∈ Cb, (Complex.exp ((if sgn then (1 : ℂ) else -1) *
              (2 * Real.pi * Complex.I * ((j0.val * (l + 3) / z + (a 0).val : ℕ) : ℂ) / R l)) - e_slot j0)) *
            (f (j0, c.1, c.2) Cb ^ 2 : ℂ) := by
        have h1 : (kcol c : ℂ) * e_slot j0 =
            (∑ Cb : Config (rectBox (fun _ => m)), (f (j0, c.1, c.2) Cb ^ 2 : ℂ)) * ((kcol c : ℂ) * e_slot j0) := by
          rw [hm_eq, one_mul]
        rw [h1, Finset.sum_mul]; dsimp only [μ0]
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun Cb _ => ?_
        by_cases hf0 : f (j0, c.1, c.2) Cb = 0
        · simp [hf0]
        · rw [Finset.sum_sub_distrib, hcard_eq Cb hf0]; ring
      rw [hrew]; refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ Cb : Config (rectBox (fun _ => m)),
                ((K : ℝ) * (2 * Real.pi * (m : ℝ) / R l)) * (f (j0, c.1, c.2) Cb ^ 2) := by
            refine Finset.sum_le_sum fun Cb _ => ?_
            by_cases hf0 : f (j0, c.1, c.2) Cb = 0
            · simp [hf0]
            · have hc : Cb.card = kcol c := by by_contra hnc; exact hf0 ((htop (j0, c.1, c.2)).1 _ hnc)
              rw [norm_mul, show ‖(f (j0, c.1, c.2) Cb ^ 2 : ℂ)‖ = f (j0, c.1, c.2) Cb ^ 2 by
                rw [show (f (j0, c.1, c.2) Cb ^ 2 : ℂ) = ((f (j0, c.1, c.2) Cb ^ 2 : ℝ) : ℂ) by push_cast; rfl,
                  Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]]
              refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (sq_nonneg _)
              calc _ ≤ ∑ _a ∈ Cb, (2 * Real.pi * (m : ℝ) / R l) := Finset.sum_le_sum fun a _ => by
                    have h := norm_cexp_twist_sub_one (l := l) sgn (j0.val * (l + 3) / z + (a 0).val) (j0.val * (l + 3) / z)
                    refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith only [Real.pi_pos])) (R_pos l).le)
                    push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
                    exact_mod_cast (a 0).isLt.le
                _ = (Cb.card : ℝ) * (2 * Real.pi * (m : ℝ) / R l) := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (K : ℝ) * (2 * Real.pi * (m : ℝ) / R l) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hc.le.trans (hk c))
                      (div_nonneg (mul_nonneg (by linarith only [Real.pi_pos]) (Nat.cast_nonneg m)) (R_pos l).le)
        _ = _ := by
            rw [← Finset.mul_sum]; have h := hmass (j0, c.1, c.2); unfold mass dotProduct at h
            rw [show ∑ Cb, f (j0, c.1, c.2) Cb ^ 2 = 1 by simpa only [sq] using h, mul_one]
    have hsplit : ∑ j0 : Fin z, μ0 (j0, c.1, c.2) =
        (kcol c : ℂ) * (∑ j0 : Fin z, e_slot j0) +
        ∑ j0 : Fin z, (μ0 (j0, c.1, c.2) - (kcol c : ℂ) * e_slot j0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]; refine (norm_add_le _ _).trans ?_
    have ht1 : ‖(kcol c : ℂ) * ∑ j0 : Fin z, e_slot j0‖ ≤ (K : ℝ) * (2 * Real.pi * (z : ℝ) / R l) := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul (by exact_mod_cast hk c) hslot_bd (norm_nonneg _) (Nat.cast_nonneg _)
    have ht2 : ‖∑ j0 : Fin z, (μ0 (j0, c.1, c.2) - (kcol c : ℂ) * e_slot j0)‖ ≤
        (z : ℝ) * ((K : ℝ) * (2 * Real.pi * (m : ℝ) / R l)) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j0 _ => hμ_diff j0).trans_eq (by
        simp [Finset.sum_const, nsmul_eq_mul]))
    have hzmR : (z : ℝ) * (m : ℝ) / R l ≤ 1 := by
      rw [div_le_one (R_pos l)]; unfold R; exact_mod_cast hzm
    have hzm1 : (z : ℝ) / R l ≤ 1 := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : (z : ℝ) ≤ (z : ℝ) * (m : ℝ) := by nlinarith
      exact (div_le_div_of_nonneg_right this (R_pos l).le).trans hzmR
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have ht1' : (K : ℝ) * (2 * Real.pi * (z : ℝ) / R l) ≤ 2 * Real.pi * (K : ℝ) := by
      have : (K : ℝ) * (2 * Real.pi * (z : ℝ) / R l) = 2 * Real.pi * (K : ℝ) * ((z : ℝ) / R l) := by ring
      rw [this]; exact mul_le_of_le_one_right (mul_nonneg (by linarith only [Real.pi_pos]) hK) hzm1
    have ht2' : (z : ℝ) * ((K : ℝ) * (2 * Real.pi * (m : ℝ) / R l)) ≤ 2 * Real.pi * (K : ℝ) := by
      have : (z : ℝ) * ((K : ℝ) * (2 * Real.pi * (m : ℝ) / R l)) = 2 * Real.pi * (K : ℝ) * ((z : ℝ) * (m : ℝ) / R l) := by ring
      rw [this]; exact mul_le_of_le_one_right (mul_nonneg (by linarith only [Real.pi_pos]) hK) hzmR
    linarith only [ht1, ht2, ht1', ht2']
  -- By independence over blocks, `∑_C ‖∑_b Z_b‖² ∏ f_b² = ‖∑_b μ_b‖² + ∑_b E[‖Z_b - μ_b‖²]`.
  have hvar_bd : ∀ s : Fin z × Fin z → ZMod (l + 3),
      cnormSq (ZC ω (prodBlocks (by omega) hzm s f)) ≤
      ‖∑ c : Fin z × Fin z,
        Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((s c).val : ℂ) / R l)) *
        (∑ j0 : Fin z, μ0 (j0, c.1, c.2))‖ ^ 2 +
      (K : ℝ) ^ 2 * (z : ℝ) ^ 3 := fun s => by
    rw [hZC_norm s]
    let μb : blkIdx z → ℂ := fun b =>
      Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((s (b.2.1, b.2.2)).val : ℂ) / R l)) * μ0 b
    let Δb : blkIdx z → Config (rectBox (fun _ => m)) → ℂ := fun b Cb =>
      (∑ a ∈ Cb, ω (blkOff l m z s b a)) - μb b
    have hmean0 : ∀ b : blkIdx z, ∑ Cb : Config (rectBox (fun _ => m)), Δb b Cb * (f b Cb ^ 2 : ℂ) = 0 := fun b => by
      have hμ_eq : μb b = ∑ Cb, (∑ a ∈ Cb, ω (blkOff l m z s b a)) * (f b Cb ^ 2 : ℂ) := by
        dsimp [μb, μ0]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Cb _ => ?_
        rw [← mul_assoc, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun a _ => (hω_blk s b a).symm
      have hm1 : ∑ Cb : Config (rectBox (fun _ => m)), (f b Cb ^ 2 : ℂ) = 1 := by
        have h := hmass b; unfold mass dotProduct at h; exact_mod_cast (by simpa only [sq] using h)
      dsimp [Δb]; simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm1, mul_one, hμ_eq, sub_self]
    have hprob1 : ∑ C : blkIdx z → Config (rectBox (fun _ => m)), ∏ b : blkIdx z, f b (C b) ^ 2 = 1 := by
      rw [← Fintype.prod_sum (fun b Cb => f b Cb ^ 2)]; exact Finset.prod_eq_one fun b _ => by
        have h := hmass b; unfold mass dotProduct at h; simpa only [sq] using h
    have hexp_C : (∑ C : blkIdx z → Config (rectBox (fun _ => m)),
          (‖∑ b, ∑ a ∈ C b, ω (blkOff l m z s b a)‖ ^ 2 * ∏ b, f b (C b) ^ 2 : ℝ) : ℂ) =
        (‖∑ b, μb b‖ ^ 2 : ℂ) +
        ∑ b : blkIdx z, ∑ Cb : Config (rectBox (fun _ => m)), (‖Δb b Cb‖ ^ 2 * f b Cb ^ 2 : ℂ) := by
      have hsq_exp : ∀ C : blkIdx z → Config (rectBox (fun _ => m)),
          ((‖∑ b, ∑ a ∈ C b, ω (blkOff l m z s b a)‖ ^ 2 : ℝ) : ℂ) =
          (‖∑ b, μb b‖ ^ 2 : ℂ) +
          (star (∑ b, μb b) * ∑ b, Δb b (C b) + (∑ b, μb b) * star (∑ b, Δb b (C b))) +
          ∑ b1 : blkIdx z, ∑ b2 : blkIdx z, star (Δb b1 (C b1)) * Δb b2 (C b2) := fun C => by
        have hrew : ∑ b, ∑ a ∈ C b, ω (blkOff l m z s b a) = (∑ b, μb b) + ∑ b, Δb b (C b) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by dsimp [Δb]; ring
        have hn : ∀ u : ℂ, ((‖u‖ ^ 2 : ℝ) : ℂ) = star u * u := fun u => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hn, hrew, star_add, add_mul, mul_add, mul_add, ← hn (∑ b, μb b)]
        have hcr : star (∑ b, Δb b (C b)) * (∑ b, Δb b (C b)) =
            ∑ b1 : blkIdx z, ∑ b2 : blkIdx z, star (Δb b1 (C b1)) * Δb b2 (C b2) := by
          rw [star_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        rw [hcr]; push_cast; ring
      have hprod_marg : ∀ (b : blkIdx z) (g : Config (rectBox (fun _ => m)) → ℂ),
          ∑ C : blkIdx z → Config (rectBox (fun _ => m)), g (C b) * ∏ b', (f b' (C b') ^ 2 : ℂ) =
          ∑ Cb, g Cb * (f b Cb ^ 2 : ℂ) := fun b g => by
        let eC : (Config (rectBox (fun _ => m)) × (↥(Finset.univ.erase b) → Config (rectBox (fun _ => m)))) ≃
            (blkIdx z → Config (rectBox (fun _ => m))) :=
          { toFun := fun ⟨Cb, C'⟩ b' => if h : b' = b then Cb else C' ⟨b', Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
            invFun := fun C => (C b, fun b' => C b'.1)
            left_inv := fun ⟨Cb, C'⟩ => Prod.ext (by simp) (funext fun ⟨b', hb'⟩ => by simp [(Finset.mem_erase.mp hb').1])
            right_inv := fun C => funext fun b' => by by_cases h : b' = b <;> simp [h] }
        rw [← Equiv.sum_comp eC, Fintype.sum_prod_type]
        have hrest : ∑ C' : ↥(Finset.univ.erase b) → Config (rectBox (fun _ => m)),
            ∏ b' : ↥(Finset.univ.erase b), (f b'.1 (C' b') ^ 2 : ℂ) = 1 := by
          rw [← Fintype.prod_sum (fun (b' : ↥(Finset.univ.erase b)) Cb => (f b'.1 Cb ^ 2 : ℂ))]
          exact Finset.prod_eq_one fun b' _ => by
            have h := hmass b'.1; unfold mass dotProduct at h; exact_mod_cast (by simpa only [sq] using h)
        refine Finset.sum_congr rfl fun Cb _ => ?_
        have hpt : ∀ C', g (eC (Cb, C') b) * ∏ b', (f b' (eC (Cb, C') b') ^ 2 : ℂ) =
            (g Cb * (f b Cb ^ 2 : ℂ)) * ∏ b' : ↥(Finset.univ.erase b), (f b'.1 (C' b') ^ 2 : ℂ) := fun C' => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
          simp only [eC, Equiv.coe_fn_mk, dite_true, mul_assoc]; congr 2
          exact Finset.prod_bij (fun b' hb' => (⟨b', hb'⟩ : ↥(Finset.univ.erase b)))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ he => congrArg Subtype.val he)
            (fun ⟨b', hb'⟩ _ => ⟨b', hb', rfl⟩) (fun b' hb' => by simp [(Finset.mem_erase.mp hb').1])
        simp_rw [hpt, ← Finset.mul_sum, hrest, mul_one]
      have hprod_two : ∀ (b1 b2 : blkIdx z), b1 ≠ b2 →
          ∑ C : blkIdx z → Config (rectBox (fun _ => m)),
            (star (Δb b1 (C b1)) * Δb b2 (C b2)) * ∏ b', (f b' (C b') ^ 2 : ℂ) = 0 := fun b1 b2 hne => by
        let eC : (Config (rectBox (fun _ => m)) × Config (rectBox (fun _ => m)) ×
            (↥((Finset.univ.erase b1).erase b2) → Config (rectBox (fun _ => m)))) ≃
            (blkIdx z → Config (rectBox (fun _ => m))) :=
          { toFun := fun ⟨C1, C2, C'⟩ b' =>
              if h1 : b' = b1 then C1
              else if h2 : b' = b2 then C2
              else C' ⟨b', Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩
            invFun := fun C => (C b1, C b2, fun b' => C b'.1)
            left_inv := fun ⟨C1, C2, C'⟩ => Prod.ext (by simp) (Prod.ext (by simp [hne.symm])
              (funext fun ⟨b', hb'⟩ => by
                have h2 : b' ≠ b2 := (Finset.mem_erase.mp hb').1
                have h1 : b' ≠ b1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb').2).1
                simp only [h1, h2, dite_false]))
            right_inv := fun C => funext fun b' => by
              by_cases h1 : b' = b1
              · simp [h1]
              · by_cases h2 : b' = b2
                · dsimp only; rw [dite_eq_right h1, dite_eq_left h2, h2]
                · dsimp only; rw [dite_eq_right h1, dite_eq_right h2] }
        rw [← Equiv.sum_comp eC, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun C1 _ => ?_
        rw [Fintype.sum_prod_type]
        have hfac : ∀ C2 C', (star (Δb b1 (eC (C1, C2, C') b1)) * Δb b2 (eC (C1, C2, C') b2)) *
              ∏ b', (f b' (eC (C1, C2, C') b') ^ 2 : ℂ) =
            (star (Δb b1 C1) * (f b1 C1 ^ 2 : ℂ)) * (Δb b2 C2 * (f b2 C2 ^ 2 : ℂ)) *
              ∏ b' : ↥((Finset.univ.erase b1).erase b2), (f b'.1 (C' b') ^ 2 : ℂ) := fun C2 C' => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b1),
            ← Finset.mul_prod_erase (Finset.univ.erase b1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
          have hp : ∏ b' ∈ (Finset.univ.erase b1).erase b2, (f b' (eC (C1, C2, C') b') ^ 2 : ℂ) =
              ∏ b' : ↥((Finset.univ.erase b1).erase b2), (f b'.1 (C' b') ^ 2 : ℂ) :=
            Finset.prod_bij (fun b' hb' => (⟨b', hb'⟩ : ↥((Finset.univ.erase b1).erase b2)))
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ he => congrArg Subtype.val he)
              (fun ⟨b', hb'⟩ _ => ⟨b', hb', rfl⟩)
              (fun b' hb' => by
                have h2 : b' ≠ b2 := (Finset.mem_erase.mp hb').1
                have h1 : b' ≠ b1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb').2).1
                simp [eC, h1, h2])
          rw [hp]; simp only [eC, Equiv.coe_fn_mk, dite_true, hne.symm, dite_false]; ring
        have hzero2 : ∑ C2, ∑ (C' : ↥((Finset.univ.erase b1).erase b2) → Config (rectBox (fun _ => m))),
              (star (Δb b1 C1) * (f b1 C1 ^ 2 : ℂ)) * (Δb b2 C2 * (f b2 C2 ^ 2 : ℂ)) *
              ∏ b' : ↥((Finset.univ.erase b1).erase b2), (f b'.1 (C' b') ^ 2 : ℂ) = 0 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [show (∑ C2, star (Δb b1 C1) * (f b1 C1 ^ 2 : ℂ) * (Δb b2 C2 * (f b2 C2 ^ 2 : ℂ))) =
              (star (Δb b1 C1) * (f b1 C1 ^ 2 : ℂ)) * ∑ C2, Δb b2 C2 * (f b2 C2 ^ 2 : ℂ) from
            (Finset.mul_sum _ _ _).symm, hmean0 b2, mul_zero, zero_mul]
        exact (Finset.sum_congr rfl fun C2 _ => Finset.sum_congr rfl fun C' _ => hfac C2 C').trans hzero2
      have hsum_eq : ∑ C : blkIdx z → Config (rectBox (fun _ => m)),
            ((‖∑ b, ∑ a ∈ C b, ω (blkOff l m z s b a)‖ ^ 2 * ∏ b, f b (C b) ^ 2 : ℝ) : ℂ) =
          (∑ C : blkIdx z → Config (rectBox (fun _ => m)),
            (‖∑ b, μb b‖ ^ 2 : ℂ) * ∏ b, (f b (C b) ^ 2 : ℂ)) +
          (∑ C : blkIdx z → Config (rectBox (fun _ => m)),
            (star (∑ b, μb b) * ∑ b, Δb b (C b) + (∑ b, μb b) * star (∑ b, Δb b (C b))) *
              ∏ b, (f b (C b) ^ 2 : ℂ)) +
          (∑ C : blkIdx z → Config (rectBox (fun _ => m)),
            (∑ b1, ∑ b2, star (Δb b1 (C b1)) * Δb b2 (C b2)) * ∏ b', (f b' (C b') ^ 2 : ℂ)) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [Complex.ofReal_mul, hsq_exp, Complex.ofReal_prod]
        simp_rw [Complex.ofReal_pow]; ring
      rw [hsum_eq]
      have ht1 : ∑ C : blkIdx z → Config (rectBox (fun _ => m)),
            (‖∑ b, μb b‖ ^ 2 : ℂ) * ∏ b, (f b (C b) ^ 2 : ℂ) = (‖∑ b, μb b‖ ^ 2 : ℂ) := by
        rw [← Finset.mul_sum]; exact_mod_cast (by rw [hprob1, mul_one])
      have ht2 : ∑ C : blkIdx z → Config (rectBox (fun _ => m)),
            (star (∑ b, μb b) * ∑ b, Δb b (C b) + (∑ b, μb b) * star (∑ b, Δb b (C b))) *
              ∏ b, (f b (C b) ^ 2 : ℂ) = 0 := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        have ha : ∑ C : blkIdx z → Config (rectBox (fun _ => m)),
            star (∑ b', μb b') * (∑ b, Δb b (C b)) * ∏ b', (f b' (C b') ^ 2 : ℂ) = 0 := by
          have h1 : ∀ C : blkIdx z → Config (rectBox (fun _ => m)),
              star (∑ b', μb b') * (∑ b, Δb b (C b)) * ∏ b', (f b' (C b') ^ 2 : ℂ) =
              ∑ b : blkIdx z, star (∑ b', μb b') * (Δb b (C b) * ∏ b', (f b' (C b') ^ 2 : ℂ)) := fun C => by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ => ?_
          rw [← Finset.mul_sum, hprod_marg b (fun Cb => Δb b Cb), hmean0 b, mul_zero]
        have hb : ∑ C : blkIdx z → Config (rectBox (fun _ => m)),
            (∑ b', μb b') * star (∑ b, Δb b (C b)) * ∏ b', (f b' (C b') ^ 2 : ℂ) = 0 := by
          have h1 : ∀ C : blkIdx z → Config (rectBox (fun _ => m)),
              (∑ b', μb b') * star (∑ b, Δb b (C b)) * ∏ b', (f b' (C b') ^ 2 : ℂ) =
              ∑ b : blkIdx z, (∑ b', μb b') * (star (Δb b (C b)) * ∏ b', (f b' (C b') ^ 2 : ℂ)) := fun C => by
            rw [star_sum, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ => ?_
          have hm_star : ∑ Cb, star (Δb b Cb) * (f b Cb ^ 2 : ℂ) = 0 := by
            have h0 := congrArg star (hmean0 b)
            rw [star_zero, star_sum] at h0
            refine (Finset.sum_congr rfl fun Cb _ => ?_).trans h0
            simp only [star_mul', Complex.star_def, map_pow, Complex.conj_ofReal]
          rw [← Finset.mul_sum, hprod_marg b (fun Cb => star (Δb b Cb)), hm_star, mul_zero]
        rw [ha, hb, add_zero]
      have ht3 : ∑ C : blkIdx z → Config (rectBox (fun _ => m)),
            (∑ b1, ∑ b2, star (Δb b1 (C b1)) * Δb b2 (C b2)) * ∏ b', (f b' (C b') ^ 2 : ℂ) =
          ∑ b : blkIdx z, ∑ Cb, (‖Δb b Cb‖ ^ 2 * f b Cb ^ 2 : ℂ) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Finset.sum_comm, Finset.sum_eq_single b1 (fun b2 _ hne => hprod_two b1 b2 hne.symm) (by simp)]
        rw [hprod_marg b1 (fun Cb => star (Δb b1 Cb) * Δb b1 Cb)]
        refine Finset.sum_congr rfl fun Cb _ => ?_
        rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [ht1, ht2, add_zero, ht3]
    have hre := congrArg Complex.re hexp_C
    simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hre
    have hcol_sum : ∑ b : blkIdx z, μb b =
        ∑ c : Fin z × Fin z,
          Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((s c).val : ℂ) / R l)) *
          (∑ j0 : Fin z, μ0 (j0, c.1, c.2)) := by
      let eB : Fin z × (Fin z × Fin z) ≃ blkIdx z :=
        { toFun := fun ⟨j0, j1, j2⟩ => (j0, j1, j2), invFun := fun ⟨j0, j1, j2⟩ => (j0, j1, j2)
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [← Equiv.sum_comp eB, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]; rfl
    rw [hre, hcol_sum]
    have hvb : ∀ b : blkIdx z, ∑ Cb, ‖Δb b Cb‖ ^ 2 * f b Cb ^ 2 ≤ (K : ℝ) ^ 2 := fun b => by
      have hm1 : ∑ Cb, f b Cb ^ 2 = 1 := by
        have h := hmass b; unfold mass dotProduct at h; simpa only [sq] using h
      have hre_var : ∑ Cb, ‖Δb b Cb‖ ^ 2 * f b Cb ^ 2 =
          (∑ Cb, ‖∑ a ∈ Cb, ω (blkOff l m z s b a)‖ ^ 2 * f b Cb ^ 2) - ‖μb b‖ ^ 2 := by
        have hZ_eq : (∑ Cb, (‖Δb b Cb‖ ^ 2 * f b Cb ^ 2 : ℂ)) =
            (∑ Cb, (‖∑ a ∈ Cb, ω (blkOff l m z s b a)‖ ^ 2 * f b Cb ^ 2 : ℂ)) - (‖μb b‖ ^ 2 : ℂ) := by
          have hμ_eq : μb b = ∑ Cb, (∑ a ∈ Cb, ω (blkOff l m z s b a)) * (f b Cb ^ 2 : ℂ) := by
            dsimp [μb, μ0]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Cb _ => ?_
            rw [← mul_assoc, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun a _ => (hω_blk s b a).symm
          have hm1c : ∑ Cb, (f b Cb ^ 2 : ℂ) = 1 := by exact_mod_cast hm1
          have hn : ∀ u : ℂ, ((‖u‖ ^ 2 : ℝ) : ℂ) = star u * u := fun u => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hs : ∑ Cb, (‖Δb b Cb‖ ^ 2 : ℂ) * (f b Cb ^ 2 : ℂ) =
              (∑ Cb, (‖∑ a ∈ Cb, ω (blkOff l m z s b a)‖ ^ 2 : ℂ) * (f b Cb ^ 2 : ℂ)) -
              star (μb b) * μb b - μb b * star (μb b) + (‖μb b‖ ^ 2 : ℂ) * ∑ Cb, (f b Cb ^ 2 : ℂ) := by
            have h1 : ∑ Cb, star (μb b) * (∑ a ∈ Cb, ω (blkOff l m z s b a)) * (f b Cb ^ 2 : ℂ) = star (μb b) * μb b := by
              rw [hμ_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            have h2 : ∑ Cb, star (∑ a ∈ Cb, ω (blkOff l m z s b a)) * μb b * (f b Cb ^ 2 : ℂ) = μb b * star (μb b) := by
              have hst := congrArg star hμ_eq
              rw [star_sum] at hst
              rw [hst, Finset.mul_sum]; refine Finset.sum_congr rfl fun Cb _ => ?_
              rw [star_mul', show star (f b Cb ^ 2 : ℂ) = (f b Cb ^ 2 : ℂ) by
                rw [← Complex.ofReal_pow, Complex.star_def, Complex.conj_ofReal]]; ring
            have h3 : (∑ Cb, star (μb b) * μb b * (f b Cb ^ 2 : ℂ)) = star (μb b) * μb b := by
              rw [← Finset.mul_sum, hm1c, mul_one]
            simp_rw [show ∀ u : ℂ, (‖u‖ ^ 2 : ℂ) = star u * u from fun u => by
                rw [← Complex.ofReal_pow]; exact hn u]
            have hpt_s : ∀ Cb, (star (Δb b Cb) * Δb b Cb) * (f b Cb ^ 2 : ℂ) =
                (star (∑ a ∈ Cb, ω (blkOff l m z s b a)) * (∑ a ∈ Cb, ω (blkOff l m z s b a))) * (f b Cb ^ 2 : ℂ) -
                star (μb b) * (∑ a ∈ Cb, ω (blkOff l m z s b a)) * (f b Cb ^ 2 : ℂ) -
                star (∑ a ∈ Cb, ω (blkOff l m z s b a)) * μb b * (f b Cb ^ 2 : ℂ) +
                star (μb b) * μb b * (f b Cb ^ 2 : ℂ) := fun Cb => by
              dsimp only [Δb]; rw [star_sub]; ring
            simp_rw [hpt_s, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3, hm1c, mul_one]
          rw [hs, hm1c, mul_one, ← hn (μb b), show μb b * star (μb b) = star (μb b) * μb b by ring, ← hn (μb b)]
          rw [show ((‖μb b‖ ^ 2 : ℝ) : ℂ) = (‖μb b‖ : ℂ) ^ 2 by push_cast; rfl]; ring
        have := congrArg Complex.re hZ_eq
        simp only [Complex.re_sum, Complex.sub_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at this
        exact this
      rw [hre_var]
      have hraw : ∑ Cb, ‖∑ a ∈ Cb, ω (blkOff l m z s b a)‖ ^ 2 * f b Cb ^ 2 ≤ (K : ℝ) ^ 2 := by
        calc _ ≤ ∑ Cb, (K : ℝ) ^ 2 * f b Cb ^ 2 := Finset.sum_le_sum fun Cb _ => by
              by_cases hf0 : f b Cb = 0
              · simp [hf0]
              · have hc : Cb.card = kcol (b.2.1, b.2.2) := by by_contra hnc; exact hf0 ((htop b).1 _ hnc)
                refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
                refine (norm_sum_le _ _).trans ?_
                have h1 : ∀ a, ‖ω (blkOff l m z s b a)‖ = 1 := fun a => by
                  dsimp [ω]; set σ : ℝ := if sgn then 1 else -1
                  have harg : (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((blkOff l m z s b a 0).val : ℂ) / R l) =
                      Complex.I * ((σ * (2 * Real.pi * ((blkOff l m z s b a 0).val : ℝ) / R l) : ℝ) : ℂ) := by
                    cases sgn <;> (dsimp [σ]; push_cast; ring)
                  rw [harg, Complex.norm_exp_I_mul_ofReal]
                simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
                exact_mod_cast hc.le.trans (hk (b.2.1, b.2.2))
          _ = (K : ℝ) ^ 2 := by rw [← Finset.mul_sum, hm1, mul_one]
      linarith only [hraw, sq_nonneg ‖μb b‖]
    have hsum_vb : ∑ b : blkIdx z, ∑ Cb, ‖Δb b Cb‖ ^ 2 * f b Cb ^ 2 ≤ (K : ℝ) ^ 2 * (z : ℝ) ^ 3 :=
      (Finset.sum_le_sum fun b _ => hvb b).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, show Fintype.card (blkIdx z) = z ^ 3 by
          change Fintype.card (Fin z × Fin z × Fin z) = z ^ 3; simp; ring, nsmul_eq_mul]; push_cast; ring)
    linarith only [hsum_vb]
  -- Average `‖∑_c ω(s c) μ_col0(c)‖²` over all `s : Fin z × Fin z → ZMod (l + 3)`.
  let μcol : Fin z × Fin z → ℂ := fun c => ∑ j0 : Fin z, μ0 (j0, c.1, c.2)
  let ωs : ZMod (l + 3) → ℂ := fun u =>
    Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u.val : ℂ) / R l))
  have hωs_n : ∀ u, ‖ωs u‖ = 1 := fun u => by
    dsimp [ωs]; set σ : ℝ := if sgn then 1 else -1
    have harg : (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (u.val : ℂ) / R l) =
        Complex.I * ((σ * (2 * Real.pi * (u.val : ℝ) / R l) : ℝ) : ℂ) := by
      cases sgn <;> (dsimp [σ]; push_cast; ring)
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  have hcard_s : (Fintype.card (Fin z × Fin z → ZMod (l + 3)) : ℝ) = (l + 3 : ℝ) ^ (z ^ 2) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin]
    push_cast; rw [show (l : ℝ) + 3 = ((l + 3 : ℕ) : ℝ) by push_cast; ring, sq]
  have havg_col : (∑ s : Fin z × Fin z → ZMod (l + 3), ‖∑ c, ωs (s c) * μcol c‖ ^ 2) /
      ((l + 3 : ℝ) ^ (z ^ 2)) = ∑ c : Fin z × Fin z, ‖μcol c‖ ^ 2 := by
    have hC : (∑ s : Fin z × Fin z → ZMod (l + 3), ((‖∑ c, ωs (s c) * μcol c‖ ^ 2 : ℝ) : ℂ)) =
        ((l + 3 : ℂ) ^ (z ^ 2)) * ∑ c : Fin z × Fin z, (‖μcol c‖ ^ 2 : ℂ) := by
      have hsq : ∀ s : Fin z × Fin z → ZMod (l + 3),
          ((‖∑ c, ωs (s c) * μcol c‖ ^ 2 : ℝ) : ℂ) =
          ∑ c1, ∑ c2, star (ωs (s c1)) * ωs (s c2) * (star (μcol c1) * μcol c2) := fun s => by
        rw [show ((‖∑ c, ωs (s c) * μcol c‖ ^ 2 : ℝ) : ℂ) =
            star (∑ c, ωs (s c) * μcol c) * (∑ c, ωs (s c) * μcol c) by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq],
          star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c1 _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c2 _ => by rw [star_mul']; ring
      simp_rw [hsq]
      rw [show (∑ s : Fin z × Fin z → ZMod (l + 3), ∑ c1, ∑ c2,
              star (ωs (s c1)) * ωs (s c2) * (star (μcol c1) * μcol c2)) =
          ∑ c1, ∑ c2, ∑ s : Fin z × Fin z → ZMod (l + 3),
              star (ωs (s c1)) * ωs (s c2) * (star (μcol c1) * μcol c2) from
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)]
      have hpair : ∀ c1 c2 : Fin z × Fin z,
          ∑ s : Fin z × Fin z → ZMod (l + 3), star (ωs (s c1)) * ωs (s c2) =
          if c1 = c2 then (l + 3 : ℂ) ^ (z ^ 2) else 0 := fun c1 c2 => by
        by_cases he : c1 = c2
        · subst he; rw [ite_eq_left rfl]
          have h1 : ∀ u, star (ωs u) * ωs u = 1 := fun u => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hωs_n u]; simp
          simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          have hc : Fintype.card (Fin z × Fin z → ZMod (l + 3)) = (l + 3) ^ (z ^ 2) := by
            simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, sq]
          exact_mod_cast hc
        · rw [ite_eq_right he]
          let eS : (ZMod (l + 3) × (↥(Finset.univ.erase c1) → ZMod (l + 3))) ≃
              (Fin z × Fin z → ZMod (l + 3)) :=
            { toFun := fun ⟨u, s'⟩ c => if h : c = c1 then u else s' ⟨c, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
              invFun := fun s => (s c1, fun c => s c.1)
              left_inv := fun ⟨u, s'⟩ => Prod.ext (by simp) (funext fun ⟨c, hc⟩ => by simp [(Finset.mem_erase.mp hc).1])
              right_inv := fun s => funext fun c => by by_cases h : c = c1 <;> simp [h] }
          rw [← Equiv.sum_comp eS, Fintype.sum_prod_type]
          have hst0 : ∑ u : ZMod (l + 3), star (ωs u) = 0 := by
            have h0 := congrArg star (sum_cexp_zmod_zero l sgn)
            rw [star_zero, star_sum] at h0; exact h0
          simp_rw [show ∀ u s', star (ωs (eS (u, s') c1)) * ωs (eS (u, s') c2) =
              star (ωs u) * ωs (s' ⟨c2, Finset.mem_erase.mpr ⟨Ne.symm he, Finset.mem_univ _⟩⟩) from
            fun u s' => by simp [eS, Ne.symm he], ← Finset.mul_sum, ← Finset.sum_mul, hst0, zero_mul]
      calc _ = ∑ c1, ∑ c2, (∑ s : Fin z × Fin z → ZMod (l + 3), star (ωs (s c1)) * ωs (s c2)) *
                (star (μcol c1) * μcol c2) :=
            Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ c1, (l + 3 : ℂ) ^ (z ^ 2) * (star (μcol c1) * μcol c1) :=
            Finset.sum_congr rfl fun c1 _ => by
              simp_rw [hpair c1]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        _ = _ := by
            rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun c _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum, Complex.ofReal_re, ← Complex.ofReal_pow] at hre
    have hre' : ∑ s : Fin z × Fin z → ZMod (l + 3), ‖∑ c, ωs (s c) * μcol c‖ ^ 2 =
        (l + 3 : ℝ) ^ (z ^ 2) * ∑ c : Fin z × Fin z, ‖μcol c‖ ^ 2 := by
      have hl : (l + 3 : ℂ) ^ (z ^ 2) = (((l + 3 : ℝ) ^ (z ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [hl, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re] at hre; exact hre
    rw [hre', mul_div_cancel_left₀ _ (by positivity)]
  have hcol_sq : ∑ c : Fin z × Fin z, ‖μcol c‖ ^ 2 ≤ 16 * Real.pi ^ 2 * (K : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
    calc _ ≤ ∑ _c : Fin z × Fin z, (4 * Real.pi * (K : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (hcol_norm c) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hsum_v : ∑ s : Fin z × Fin z → ZMod (l + 3), cnormSq (ZC ω (prodBlocks (by omega) hzm s f)) ≤
      ∑ s : Fin z × Fin z → ZMod (l + 3), (‖∑ c, ωs (s c) * μcol c‖ ^ 2 + (K : ℝ) ^ 2 * (z : ℝ) ^ 3) :=
    Finset.sum_le_sum fun s _ => hvar_bd s
  have htot := div_le_div_of_nonneg_right hsum_v (by positivity : (0 : ℝ) ≤ (l + 3 : ℝ) ^ (z ^ 2))
  rw [Finset.sum_add_distrib, add_div, havg_col, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_s,
    mul_div_cancel_left₀ _ (by positivity)] at htot
  have hpi : 16 * Real.pi ^ 2 ≤ 199 := by have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
  have hz2 : (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    nlinarith [sq_nonneg (z : ℝ)]
  have hbound_c : 16 * Real.pi ^ 2 * (K : ℝ) ^ 2 * (z : ℝ) ^ 2 ≤ 199 * (K : ℝ) ^ 2 * (z : ℝ) ^ 3 :=
    calc 16 * Real.pi ^ 2 * (K : ℝ) ^ 2 * (z : ℝ) ^ 2
        ≤ 199 * (K : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
          have : 0 ≤ (K : ℝ) ^ 2 * (z : ℝ) ^ 2 := by positivity
          nlinarith only [hpi, this]
      _ ≤ 199 * (K : ℝ) ^ 2 * (z : ℝ) ^ 3 := by
          have : 0 ≤ 199 * (K : ℝ) ^ 2 := by positivity
          nlinarith only [hz2, this]
  linarith only [htot, hcol_sq, hbound_c]

/-- `(Ex5)` part 3: `‖U ω_± φ‖² / N ≤ 2 ‖φ‖²` when `m ≤ R` and `4 π² K (m/R)² ≤ 1`. -/
lemma ex5_U_bound {l m z K : ℕ} (hz : 0 < z) (hzm : z * m ≤ l + 3)
    (s : Fin z × Fin z → ZMod (l + 3)) (k : blkIdx z → ℕ) (hk : ∀ b, k b ≤ K)
    (f : blkIdx z → Config (rectBox (fun _ => m)) → ℝ)
    (htop : ∀ b, Top (k b) (f b)) (sgn : Bool)
    (hsmall : 4 * Real.pi ^ 2 * (K : ℝ) * ((m : ℝ) / R l) ^ 2 ≤ 1) :
    let ω : X (torus l) → ℂ := fun x =>
      Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l))
    let φ := prodBlocks hz hzm s f
    cnormSq (UC ω φ) / (V (torus l) : ℝ) ≤ 2 * cnormSq φ := by
  intro ω φ
  have hω_n : ∀ x, ‖ω x‖ = 1 := fun x => by
    dsimp [ω]; set σ : ℝ := if sgn then 1 else -1
    have harg : (if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l) =
        Complex.I * ((σ * (2 * Real.pi * ((x 0).val : ℝ) / R l) : ℝ) : ℂ) := by
      cases sgn <;> (dsimp [σ]; push_cast; ring)
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  have hst : (fun x => star (ω x)) = fun x =>
      Complex.exp ((if !sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l)) := by
    funext x; dsimp only [ω]; rw [Complex.star_def, ← Complex.exp_conj]
    cases sgn <;> (
      simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_false, ite_true,
        neg_one_mul, one_mul, map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, map_natCast]
      congr 1; ring)
  have hid := TC_UC_comm_id ω hω_n (prodBlocks_supp hz hzm s k f htop)
  have hT := ex5_T_bound hz hzm s k hk f htop (!sgn)
  change cnormSq (TC (fun x => Complex.exp ((if !sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l))) φ) / (V (torus l) : ℝ) ≤
      4 * Real.pi ^ 2 * (K : ℝ) * ((m : ℝ) / R l) ^ 2 * cnormSq φ at hT
  rw [← hst] at hT
  have hVp : (0 : ℝ) < V (torus l) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hnn : 0 ≤ cnormSq φ := cnormSq_nonneg φ
  have hdiv : cnormSq (UC ω φ) / (V (torus l) : ℝ) =
      cnormSq (TC (fun x => star (ω x)) φ) / (V (torus l) : ℝ) +
      (1 - 2 * ((∑ b, k b : ℕ) : ℝ) / (V (torus l) : ℝ)) * cnormSq φ := by
    change cnormSq (UC ω φ) = cnormSq (TC (fun x => star (ω x)) φ) + ((V (torus l) : ℝ) - 2 * ((∑ b, k b : ℕ) : ℝ)) * cnormSq φ at hid
    rw [hid]; field_simp [hVp.ne']
  rw [hdiv]
  have h1 : (1 - 2 * ((∑ b, k b : ℕ) : ℝ) / (V (torus l) : ℝ)) ≤ 1 := sub_le_self _ (by positivity)
  nlinarith only [hT, hsmall, hnn, h1]


end LowerA4

end FerroHelix
