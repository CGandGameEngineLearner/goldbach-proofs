import Conjectures.Goldbach.DswStepGammaProgression.GPPaint

/- Passage to the deformed differential in the marked complex. -/
open Finset GammaDwork GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Raw.Canonical
variable {p : ℕ} [Fact p.Prime] {I K : Type} {c : ℂ_[p]}
variable {A B D E : Hom p I K} {w : I → ℕ} {u : K → ℕ}

lemma Tilt.scale (ha : Tilt w u 0 A) (hc : ‖c‖ ≤ 1) : Tilt w u 0 (c • A) := by
  intro i j
  rw [ContinuousLinearMap.smul_apply,WeightedC0.smul_apply,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (ha i j)

lemma Near.scale (ha : Near A B) (hc : ‖c‖ ≤ 1) : Near (c • A) (c • B) := by
  rw [Near,← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans ha

lemma Near.sub (ha : Near A B) (hd : Near D E) : Near (A-D) (B-E) := by
  rw [Near,sub_sub_sub_comm]
  rw [sub_eq_add_neg (A-B)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha ?_)
  rw [norm_neg]; exact hd

lemma Near.coeff (ha : Near A B) (i : I) (k : K) :
    ‖A (Rank.Tate.basis p i) k - B (Rank.Tate.basis p i) k‖ ≤ rate p :=
  (Rank.Tate.term_norm _ _).trans (ha.apply (Rank.Tate.basis_norm _).le)

lemma near_entry (h : ∀ i k,
    ‖A (Rank.Tate.basis p i) k - B (Rank.Tate.basis p i) k‖ ≤ rate p) : Near A B := by
  apply op_bound_basis _ (rate_pos p).le
  intro i
  apply (WeightedC0.norm_le_iff (rate_pos p).le).mpr
  intro k
  rw [PosReal.one_val,mul_one]
  exact h i k

end GpFruit.Raw.Canonical

namespace GpFruit.Stage
open Raw.Canonical (Tilt Near rate rate_pos)
open Silent.Tate (tilt_cross near_cross)
variable {p t : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

lemma trim_tilt (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) :
    Tilt (weight A B t) (weight A B t) 0 (trim p A B t) := by
  intro x y
  by_cases h : weight A B t x = weight A B t y
  · rw [h,add_zero,tsub_self,pow_zero]
    exact coeff_le (trim_norm _ _ _ _) x y
  change ‖trim p A B t (Rank.Tate.basis p x) y‖ ≤ _
  rw [trim_height _ _ _ h,norm_zero]
  exact pow_nonneg (rate_pos p).le _

lemma lane_tilt (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Tilt (weight A B (t+1)) (weight A B t) 0 (lane A hb S ht j) := by
  let f := Drift.translate p j
  exact (trim_tilt A p B t).after (tilt_cross A f.perm f.hp f.hd (correction hb S ht j).tilt)

lemma lane_near (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Near (lane A hb S ht j) (modelLane A hb S ht j) := by
  let f := Drift.translate p j
  have h := (correction hb S ht j).tilt.norm
  exact (Near.refl (trim p A B t)).comp
    (near_cross A f.perm f.hp f.hd h (step_norm hb S ht j) (correction hb S ht j).near)
    (trim_norm A p B t) (Drift.allRows_bound A f h)

lemma diff_tilt (t : ℕ) (i : Option B) :
    Tilt (weight A B (t+1)) (weight A B t) 0 (diff A hb S t i) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [diff,dif_pos ht]
    exact (lane_tilt A hb S ht (some i)).sub ((lane_tilt A hb S ht none).scale (S.scalar_le i))
  rw [diff,dif_neg ht]
  intro x y
  rw [ContinuousLinearMap.zero_apply,WeightedC0.zero_apply,norm_zero]
  exact pow_nonneg (rate_pos p).le _

lemma diff_near (t : ℕ) (i : Option B) :
    Near (diff A hb S t i) (modelDiff A hb S t i) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [diff,modelDiff,dif_pos ht,dif_pos ht]
    exact (lane_near A hb S ht (some i)).sub ((lane_near A hb S ht none).scale (S.scalar_le i))
  rw [diff,modelDiff,dif_neg ht,dif_neg ht]
  exact Near.refl _

end GpFruit.Stage
end

section
open GammaDwork Finset Equiv GpFruit.Rank
open GpFruit.Rank.Tate (Ball Lattice Lower Travel basis)
open GpFruit.Raw.Canonical (Tilt Near rate rate_pos rate_lt_one near_entry)
open GpFruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube.Data
open Flat
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {C M : Data p J X} (w : Heights X) (side : Bool) (t : ℕ)

lemma tilt_cut (hd : ∀ i, Tilt (w.h (t+1)) (w.h t) 0 (C.D t i)) :
    Tilt (w.onMark (side := side) (t+1)) (w.onMark t) 0 (C.cutLower side t) := by
  rintro ⟨u,a⟩ ⟨v,b⟩
  change ‖C.cutLower side t (basis p (u,a)) (v,b)‖ ≤ _
  rw [← get_apply v,cutLower_apply,C.lower_apply,WeightedC0.sum_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (rate_pos p).le _)
  intro i _
  by_cases hi : i ∈ v.val.2.val
  · rw [C.edge_in _ _ hi,WeightedC0.zero_apply,norm_zero]
    exact pow_nonneg (rate_pos p).le _
  rw [C.edge_out _ _ hi,face_point,WeightedC0.smul_apply,norm_mul,parity_unit,one_mul]
  split
  · exact hd i a b
  rw [map_zero,WeightedC0.zero_apply,norm_zero]
  exact pow_nonneg (rate_pos p).le _

lemma near_cut (hd : ∀ i, Near (C.D t i) (M.D t i)) :
    Near (C.cutLower side t) (M.cutLower side t) := by
  apply near_entry
  rintro ⟨u,a⟩ ⟨v,b⟩
  rw [← get_apply v,← get_apply v,cutLower_apply,cutLower_apply,C.lower_apply,M.lower_apply,
    WeightedC0.sum_apply,WeightedC0.sum_apply,← sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rate_pos p).le
  intro i _
  by_cases hi : i ∈ v.val.2.val
  · rw [C.edge_in _ _ hi,M.edge_in _ _ hi,sub_self,norm_zero]
    exact (rate_pos p).le
  rw [C.edge_out _ _ hi,M.edge_out _ _ hi,face_point,WeightedC0.smul_apply,
    WeightedC0.smul_apply,← mul_sub,norm_mul,parity_unit,one_mul]
  split
  · exact (hd i).coeff a b
  rw [map_zero,map_zero,sub_self,norm_zero]
  exact (rate_pos p).le

end GpFruit.Nuclear.Cube.Data
end
end

section
open GammaDwork GpFruit.Nuclear GpFruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace GpFruit.Raw.Canonical
open Rank.Tate (Ball Travel output_bound term_norm)
variable {p : ℕ} [Fact p.Prime] {I J K L : Type}
variable {u : J → ℕ} {w : I → ℕ} {c : ℝ} {s : Finset I} {t : Finset J}
variable {D D' : Hom p J I} {E E' : Hom p I K} {T : Hom p L I}
variable {x y : Ball p I}

def Decay (w : I → ℕ) (c : ℝ) (x : Ball p I) : Prop :=
  ∀ i, ‖x i‖ ≤ rate p ^ w i * c

lemma Decay.norm (hx : Decay w c x) (hc : 0 ≤ c) : ‖x‖ ≤ c := by
  apply (WeightedC0.norm_le_iff hc).mpr
  intro i
  rw [PosReal.one_val,mul_one]
  exact (hx i).trans (mul_le_of_le_one_left hc
    (pow_le_one₀ (rate_pos p).le (rate_lt_one p).le))

lemma Decay.sub (hx : Decay w c x) (hy : Decay w c y) : Decay w c (x-y) := by
  intro i
  rw [WeightedC0.sub_apply,sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx i) ?_)
  rw [norm_neg]; exact hy i

lemma Decay.map {z : Ball p J} (hz : Decay u c z) (hc : 0 ≤ c)
    (hd : Tilt u w 0 D) : Decay w c (D z) := by
  intro i
  apply output_bound D z i (mul_nonneg (pow_nonneg (rate_pos p).le _) hc)
  intro j
  refine (mul_le_mul (hz j) (hd j i) (norm_nonneg _)
    (mul_nonneg (pow_nonneg (rate_pos p).le _) hc)).trans ?_
  rw [mul_right_comm,← pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)) hc

lemma decay_transfer (ht : Travel (rate p) w T) (z : Ball p L) : Decay w ‖z‖ (T z) := by
  intro i
  apply output_bound T z i (mul_nonneg (pow_nonneg (rate_pos p).le _) (norm_nonneg _))
  intro j
  rw [mul_comm]
  exact mul_le_mul (ht j i) (term_norm z j) (norm_nonneg _) (pow_nonneg (rate_pos p).le _)

lemma Decay.tail {k : ℕ} (hx : Decay w c x) (hc : 0 ≤ c)
    (hs : ∀ i, i ∈ s ↔ w i ≤ k) : ‖x - truncProj s x‖ ≤ rate p ^ (k+1) * c := by
  have hn := mul_nonneg (pow_nonneg (rate_pos p).le (k+1)) hc
  apply (WeightedC0.norm_le_iff hn).mpr
  intro i
  rw [PosReal.one_val,mul_one,WeightedC0.sub_apply,truncProj_apply,hs]
  split
  · rwa [sub_self,norm_zero]
  next h =>
    rw [sub_zero]
    exact (hx i).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)) hc)

lemma decay_low {k : ℕ} (hc : 0 ≤ c) (hs : ∀ i, i ∈ s ↔ w i ≤ k)
    (he : truncProj s x = x) (hn : ‖x‖ ≤ rate p ^ k * c) : Decay w c x := by
  intro i
  by_cases hi : i ∈ s
  · exact (term_norm x i).trans (hn.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le ((hs _).mp hi)) hc))
  have hv := DFunLike.congr_fun he i
  rw [truncProj_apply,if_neg hi] at hv
  rw [← hv,norm_zero]
  exact mul_nonneg (pow_nonneg (rate_pos p).le _) hc

lemma projection_norm (s : Finset I) (x : Ball p I) : ‖truncProj s x‖ ≤ ‖x‖ :=
  ((truncProj s).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_truncProj_le_one s))

lemma Near.improves {k : ℕ} (he : Near E E') (hx : ‖x‖ ≤ rate p ^ k * c) :
    ‖E x - E' x‖ ≤ rate p ^ (k+1) * c := by
  rw [pow_succ',mul_assoc]
  exact ((E-E').le_opNorm x).trans ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hx (rate_pos p).le))

lemma low_cycle {k : ℕ} (he : Near E E') (hE : ∀ z, ‖E z‖ ≤ ‖z‖)
    (h0 : E' x = 0) (hx : ‖x‖ ≤ rate p ^ k * c)
    (hs : ‖x - truncProj s x‖ ≤ rate p ^ (k+1) * c) :
    ‖E (truncProj s x)‖ ≤ rate p ^ (k+1) * c := by
  have hm := he.improves hx
  rw [h0,sub_zero] at hm
  have hh := (hE _).trans hs
  rw [map_sub,norm_sub_rev] at hh
  rw [← sub_add_cancel (E (truncProj s x)) (E x)]
  exact (WeightedC0.norm_add_le_max _ _).trans (max_le hh hm)

lemma low_improves {k : ℕ} (S : LowContraction D E s t)
    (hd : Near D D') (he : Near E E') (hE : ∀ z, ‖E z‖ ≤ ‖z‖)
    (h0 : E' x = 0) (hx : ‖x‖ ≤ rate p ^ k * c)
    (hs : ‖x - truncProj s x‖ ≤ rate p ^ (k+1) * c) :
    ‖x - D' (S.up (truncProj s x))‖ ≤ rate p ^ (k+1) * c := by
  have h₁ := hd.improves ((S.up_norm _).trans ((projection_norm s x).trans hx))
  have h₂ := (S.down_norm _).trans (low_cycle he hE h0 hx hs)
  have ha : x - D' (S.up (truncProj s x)) =
      x - truncProj s x + (D (S.up (truncProj s x)) - D' (S.up (truncProj s x))) +
      S.down (E (truncProj s x)) := by
    rw [← sub_eq_of_eq_add' (S.hom x).symm]
    abel
  rw [ha]
  exact (WeightedC0.norm_add_le_max _ _).trans
    (max_le ((WeightedC0.norm_add_le_max _ _).trans (max_le hs h₁)) h₂)

end GpFruit.Raw.Canonical
end
end

section
open GammaDwork GpFruit.Nuclear GpFruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace GpFruit.Raw.Canonical
open Rank.Tate (Ball Travel)
variable {p : ℕ} [Fact p.Prime] {I J K L : Type}
variable {u : J → ℕ} {w : I → ℕ} {c : ℝ}
variable {D D' : Hom p J I} {E E' : Hom p I K} {T : Hom p L I}
variable {x : Ball p I}

/- At the k-th correction, solve only up to height k. -/
theorem improve (n : ℕ) (hc : 0 ≤ c)
    (hx : Decay w c x) (h0 : E' x = 0) (hsq : ∀ y, E' (D' y) = 0)
    (ht : Tilt u w 0 D') (hd : Near D D') (he : Near E E') (hE : ∀ z, ‖E z‖ ≤ ‖z‖)
    (hl : ∀ k < n, ∃ s : Finset I, ∃ t : Finset J,
      (∀ i, i ∈ s ↔ w i ≤ k) ∧ (∀ j, j ∈ t ↔ u j ≤ k) ∧
      Nonempty (LowContraction D E s t)) :
    ∃ y, Decay w c (x - D' y) ∧ ‖x - D' y‖ ≤ rate p ^ n * c := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    rw [map_zero,sub_zero,pow_zero,one_mul]
    exact ⟨hx,hx.norm hc⟩
  | succ n ih =>
    obtain ⟨y,hy,hn⟩ := ih (fun k hk => hl k (by omega))
    obtain ⟨s,t,hs,hu,⟨S⟩⟩ := hl n (by omega)
    have hz : E' (x - D' y) = 0 := by rw [map_sub,hsq,h0,sub_zero]
    have hf := low_improves S hd he hE hz hn (hy.tail hc hs)
    have hm := (S.up_norm _).trans ((projection_norm s _).trans hn)
    have hg := (decay_low hc hu (S.supports _) hm).map hc ht
    refine ⟨y + S.up (truncProj s (x - D' y)),?_⟩
    rw [map_add,← sub_sub]
    exact ⟨hy.sub hg,hf⟩

end GpFruit.Raw.Canonical
end
end

section
open Finset GammaDwork GpFruit.Rank GpFruit.Rank.Tate
open GpFruit.Raw.Canonical (Tilt Near rate rate_pos improve decay_transfer)
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube.Transport
variable {p t n : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {side : Bool}
    {C E M : Data p J X} {F : Transport p J X} {w : Heights X}

theorem Chain.improved (hc : F.Chain C E) (A : Integral M w)
    (hs : ∀ k < n, A.Symbols side t k)
    (hd : ∀ j i, Near (E.D j i) (M.D j i))
    (hu : ∀ i, Tilt (w.h (t+2)) (w.h (t+1)) 0 (E.D (t+1) i))
    (ht : ∀ I : Finset J, I.card = t+1 → Travel (rate p) (w.h (t+1)) (F.T (t+1) I)) :
    F.High C E side t ((rate p ^ n)⁻¹) := by
  have hy (x : Ball p (Marked J X side (t+1))) (hx : C.cutLower side t x = 0) :
      E.cutLower side t (F.cut side (t+1) x) = 0 := by
    rw [hc.lower,hx,map_zero]
  have hr := rate_pos p
  refine ⟨by positivity,hc.lower side (t+1),hy,E.cut_square side t,?_⟩
  intro x hx
  rw [one_div,inv_inv]
  obtain ⟨y,_,h⟩ := improve n (norm_nonneg x) (decay_transfer (F.travel side (t+1) ht) x)
    (hy x hx) (E.cut_square side t) (Data.tilt_cut w side (t+1) hu)
    (Data.near_cut side (t+1) (hd _)).symm (Data.near_cut side t (hd _)).symm
    (A.norm side t) (fun k hk =>
      ⟨_,_,(w.initial J side (t+1) k).mem,(w.initial J side (t+2) k).mem,A.contraction (hs k hk)⟩)
  exact ⟨y,h⟩
end GpFruit.Nuclear.Cube.Transport
end
end
