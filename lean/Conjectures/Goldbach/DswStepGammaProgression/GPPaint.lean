import Conjectures.Goldbach.DswStepGammaProgression.GPBridge
import Conjectures.Goldbach.DswStepGammaProgression.GPDictionary
import Conjectures.Goldbach.DswStepGammaProgression.GPCharacters
-- Adapted from DswStepPerturbedSawinSum/Images by @xiao-qiu-qiu 10423e4295.


open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Stage

open Thin.Ordered
open Rank.Tate (basis)
open Silent.Tate (reorder reorder_basis P_saturatedRank)
open Word.Slots (Rows perm char)
open Nuclear.Cube.Bridge (Letters measure)

variable {p d k t : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (e : A ≃ Fin d ⊕ Fin k)

lemma project_trim (x : Sheet p A B t) :
    project e p B t (trim p A B t x) = project e p B t x := by
  have he (g : Rows d k) : acting e p B t g (trim p A B t x) = acting e p B t g x := by
    rw [acting_apply,acting_apply]
    exact congrArg (fun y => char ℂ_[p] g • y) (DFunLike.congr_fun
      (descend_permute A p B t (perm e g)) x)
  simp only [project,Nuclear.average_apply,he]

lemma proj_reorder (g : Rows d k) (x : Sheet p A B t) :
    project e p B t (char ℂ_[p] g • reorder (perm e g) x) = project e p B t x := by
  have h := Nuclear.average_invariant (acting_mul e) g x
  change project e p B t (acting e p B t g x) = project e p B t x at h
  rw [acting_apply,permute,ContinuousLinearMap.comp_apply,map_smul,project_trim] at h
  rw [map_smul,h]

lemma reorder_point (σ : Perm A) (x : Tiles A B t) :
    reorder σ (basis p x) = basis p (x.1 ∘ σ.symm,x.2) :=
  reorder_basis σ x.1 x.2

theorem proj_point (g : Rows d k) (x : Tiles A B t) :
    project e p B t (char ℂ_[p] g • basis p (x.1 ∘ (perm e g).symm,x.2)) =
      project e p B t (basis p x) := by
  erw [← reorder_point]
  exact proj_reorder e g _

lemma permute_weight (σ : Perm A) (x : Tiles A B t) :
    weight A B t (x.1 ∘ σ.symm,x.2) = weight A B t x := by
  have he : (∑ i, depth B t (x.1 (σ.symm i))) = ∑ i, depth B t (x.1 i) :=
    Equiv.sum_comp σ.symm (fun i => depth B t (x.1 i))
  exact congrArg (· + x.2.degree) he

theorem proj_support (p : ℕ) [Fact p.Prime] (x y : Tiles A B t)
    (h : weight A B t x < weight A B t y) : project e p B t (basis p x) y = 0 := by
  rw [project,Nuclear.average_apply,WeightedC0.smul_apply,WeightedC0.sum_apply]
  suffices hn : ∀ g : Rows d k, acting e p B t g (basis p x) y = 0 by
    simp only [hn,sum_const_zero,mul_zero]
  intro g
  erw [acting_apply,WeightedC0.smul_apply,permute,ContinuousLinearMap.comp_apply,
    reorder_point,trim_height,mul_zero]
  erw [permute_weight]
  exact h.ne

theorem proj_vanish (x : Words.Coeff A (Option B) ℂ_[p])
    (h : Words.saturatedRank A B ℂ_[p] x = 0) :
    project e p B 0 (Fiber.Shell.includeWord p A (Option B) x) = 0 := by
  have he : trim p A B 0 (Fiber.Shell.includeWord p A (Option B) x) = 0 :=
    (P_saturatedRank x).mpr h
  erw [← project_trim,he,map_zero]

end GpFruit.Stage
end

open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Stage
open Digits
open Nuclear.Cube (Data Transport Integral bottom)
open Nuclear.Cube.Bridge (heights Letters)

variable {p t n m b k d r : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder (Option B)]
variable {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable (e : A ≃ Fin d ⊕ Fin k) (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B)

def modelStill (S : Stage p B) : Data p (Option B) (Letters B A) :=
  Data.resting (modelDiff A hb S) (project e p B)
    (modelDiff_comm A hb S) (fun _ => project_idem e) (project_modelDiff e hb S)

def still (S : Stage p B) : Data p (Option B) (Letters B A) :=
  Data.resting (diff A hb S) (project e p B)
    (diff_comm A hb S) (fun _ => project_idem e) (project_diff e hb S)

def ride (A : Type) [Fintype A] (S D : Stage p B) (n : ℕ) (π : Perm (Option B)) :
    Transport p (Option B) (Letters B A) :=
  ⟨π,transfer A hp hb S D n π⟩

theorem ride_chain [NeZero n] (h : Steps S D n π) :
    (ride hp hb A S D n π).Chain (still e hb S) (still e hb D) where
  edge := h.chain hp hb
  project _ _ hi := project_transfer e hp hb h.move hi

theorem transfer_outside (S D : Stage p B) (n : ℕ) (π : Perm (Option B)) (hi : I.card ≠ t) :
    transfer A hp hb S D n π t I = 0 := dif_neg fun h => hi h.2.1

theorem ride_comp [NeZero n] [NeZero b] (h : Move S D n π) (h' : Move D H b τ) :
    ride hp hb A S H (n+b) (τ*π) =
      (ride hp hb A S D n π).comp (ride hp hb A D H b τ) := by
  have he : transfer A hp hb S H (n+b) (τ*π) =
      fun t I => (transfer A hp hb D H b τ t (send π I)).comp
        (transfer A hp hb S D n π t I) := by
    funext t I
    by_cases hi : I.card = t
    · exact transfer_comp A hp hb h h' hi
    rw [transfer_outside hp hb S H _ _ hi,transfer_outside hp hb S D _ _ hi]
    exact ContinuousLinearMap.ext fun _ => (map_zero (transfer A hp hb D H b τ t (send π I))).symm
  rw [Transport.comp,ride,ride,ride,he]
  rfl

variable (a : Option B ≃ Fin m) (r : ℕ)

structure Ready (S : Stage p B) : Prop where
  ok : Integral (still e hb S) (heights B A)
  symbols : ∀ side t, bottom side ≤ t → t+1 ≤ Fintype.card (Option B) →
    ok.Symbols side t (r-m+1)
  layers : ∀ side, Transport.Layers (still e hb S) (heights B A) side a r d

variable {r} {z : ℂ_[p]}

set_option maxHeartbeats 1400000 in
theorem ride_paid (hr : 8 ≤ r-m) (hz : ‖z‖ = (Real.sqrt p)^(r-m+3))
    (hs : ∀ S : Stage p B, S.Clear → Ready e hb a r S) (side : Bool)
    (h : Steps S D n π) (hc : S.Clear) :
    (ride hp hb A S D n π).Paid (still e hb S) (still e hb D) side z (Rank.endpoint r m d) n := by
  have hm : 0 < m := (Fintype.card_pos_iff.mpr ⟨none⟩).trans_eq
    ((Fintype.card_congr a).trans (Fintype.card_fin _))
  induction h with
  | @unit S D π h =>
    have hd := hs D (h.clear hc)
    exact (ride_chain e hp hb (Steps.unit h)).paid_symbols hd.ok a hm hr hz
      (fun _ _ _ _ hi => transfer_cost A hp hb h hi) (hd.symbols side) (hd.layers side)
  | @join S D H π τ n b f g ih iu =>
    let _ : NeZero n := ⟨f.pos.ne'⟩
    let _ : NeZero b := ⟨g.pos.ne'⟩
    rw [ride_comp hp hb f.move g.move]
    exact (ih hc).comp (iu (f.move.clear hc))

set_option maxHeartbeats 1800000 in
theorem closed_budget [NeZero n] (hr : 8 ≤ r-m) (hz : ‖z‖ = (Real.sqrt p)^(r-m+3))
    (hs : ∀ S : Stage p B, S.Clear → Ready e hb a r S)
    (side : Bool) (h : Steps S S n π) (hc : S.Clear) :
    (cube e hp hb h).Certificate side z (Rank.endpoint r m d) n := by
  have hu := ride_paid e hp hb a hr hz hs side h hc
  have hv : (ride hp hb A S S n π).Paid (cube e hp hb h) (cube e hp hb h)
      side z (Rank.endpoint r m d) n := ⟨hu.low,hu.high⟩
  exact Transport.close _ hv rfl fun _ _ _ => rfl

lemma radius_scalar (p s : ℕ) [Fact p.Prime] :
    ∃ r : ℂ_[p], ‖r‖ = (Real.sqrt p)^(s+3) := by
  let u : ℂ_[p] := ↑(p : ℚ_[p])
  have hu : ‖u‖ = (p : ℝ)⁻¹ := by
    unfold u
    rw [PadicComplex.norm_extends',Padic.norm_p]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (by decide : 0 < (2:ℕ))
  have hn : ‖x‖^2 = (p : ℝ) := by rw [← norm_pow,hx,norm_inv,hu,inv_inv]
  have hs : ‖x‖ = Real.sqrt p := by rw [← hn,Real.sqrt_sq (norm_nonneg _)]
  exact ⟨x^(s+3),by rw [norm_pow,hs]⟩


end GpFruit.Stage
/- Paint -/
section
open Finset GammaDwork Equiv GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Stage

open Silent.Tate (Noninc cross_noninc cross_lift)
open Nuclear.Cube (Bounded Data Integral)
open Nuclear.Cube.Bridge (Letters heights measure)
open Rank.Tate (Lattice unitVec includeFinite)
open Thin.Ordered

variable {p t : ℕ} [Fact p.Prime] {A B K : Type} [Field K]
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)
variable (φ : padicValSubring p →+* K)

abbrev MatrixOn (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype B] (t : ℕ) :=
  Lattice p (Letters B A (t+1)) →ₗ[padicValSubring p] Lattice p (Letters B A t)

def plain (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) : Maps p A B (t+1) t :=
  Drift.allRows A (Drift.translate p j) (step hb S ht j)

lemma plain_noninc (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Noninc (Silent.Tate.sumWeight A (depth B (t+1))) (Silent.Tate.sumWeight A (depth B t))
      (plain A hb S ht j) :=
  cross_noninc A _ _ _ (step_noninc hb S ht j)

lemma plain_norm (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    ‖plain A hb S ht j‖ ≤ 1 :=
  Drift.allRows_bound A _ (step_norm hb S ht j)

variable {A}

lemma coeff_le {s : ℕ} {L : Maps p A B t s} (h : ‖L‖ ≤ 1)
    (x : Tiles A B t) (y : Tiles A B s) :
    ‖L (Rank.Tate.basis p x) y‖ ≤ 1 := by
  refine (Rank.Tate.term_norm _ _).trans ?_
  simpa only [Rank.Tate.basis_norm,one_mul] using L.le_of_opNorm_le h (Rank.Tate.basis p x)

variable (A)

lemma plain_bounded (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Bounded (measure B A (t+1)) (measure B A t) (plain A hb S ht j) where
  norm x y := coeff_le (plain_norm A hb S ht j) x y
  lower x y := plain_noninc A hb S ht j x.1 x.2 y.1 y.2

lemma modelLane_bounded (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Bounded (measure B A (t+1)) (measure B A t) (modelLane A hb S ht j) where
  norm x y := coeff_le (fanout_bound (Drift.translate p j) (step_norm hb S ht j)) x y
  lower x y := fanout_noninc _ (step_noninc hb S ht j) x y

theorem modelDiff_bounded (t : ℕ) (i : Option B) :
    Bounded (measure B A (t+1)) (measure B A t) (modelDiff A hb S t i) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · have hl := modelLane_bounded A hb S ht (some i)
    have hr := modelLane_bounded A hb S ht none
    constructor
    · intro x y
      erw [modelDiff_apply A hb S ht i (Rank.Tate.basis p x),WeightedC0.sub_apply,WeightedC0.smul_apply]
      apply (norm_sub_le_max_padicComplex _ _).trans
      rw [norm_mul]
      exact max_le (hl.norm x y)
        (mul_le_one₀ (scalar_le S i) (norm_nonneg _) (hr.norm x y))
    intro x y h
    erw [modelDiff_apply A hb S ht i (Rank.Tate.basis p x),WeightedC0.sub_apply,WeightedC0.smul_apply,hl.lower _ _ h,
      hr.lower _ _ h,mul_zero,sub_self]
  have he : modelDiff A hb S t i = 0 := dif_neg ht
  rw [he]
  constructor
  · intro x y
    change ‖(0 : ℂ_[p])‖ ≤ 1
    simp
  intro _ _ _
  rfl

def plainEntry (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    MatrixOn p A B t := Bounded.integral ((heights B A).finite t) (plain_bounded A hb S ht j)

lemma plainEntry_rec (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Rank.Tate.extend (plainEntry A hb S ht j) = plain A hb S ht j :=
  Bounded.recover _ _

theorem plainEntry_top (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B))
    (x : Letters B A (t+1)) :
    Sigil.portion φ (measure B A t) (measure B A (t+1) x)
        (plainEntry A hb S ht j (unitVec _ x)) =
      Model.lift (Sigil.shelves B) A t (inked hb S φ t j) (unitVec K x) := by
  rw [inked_eq hb S φ ht]
  exact cross_lift φ B A t (shiftBy_le p j) (step_noninc hb S ht j)
    (step_var hb S ht j) (plainEntry_rec A hb S ht j) x

def preliminary (ht : t+1 ≤ Fintype.card B+1) (i : Option B) : MatrixOn p A B t :=
  plainEntry A hb S ht (some i) - Pivot.tc (S.β i) • plainEntry A hb S ht none

theorem preliminary_top (hs : S.Clear) (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    Sigil.portion φ (measure B A t) (measure B A (t+1) x)
        (preliminary A hb S ht i (unitVec _ x)) =
      Model.edge (Sigil.shelves B) (stencil hb S φ) (fun i => (S.units φ hs i:K)) A t i (unitVec K x) := by
  rw [Model.edge,LinearMap.sub_apply,LinearMap.smul_apply,units_val]
  change _ = Model.lift _ _ _ (inked hb S φ t (some i)) _ -
    φ (Pivot.tc (S.β i)) • Model.lift _ _ _ (inked hb S φ t none) _
  rw [← plainEntry_top A hb S φ ht,← plainEntry_top A hb S φ ht]
  apply Finsupp.ext
  intro y
  simp only [Sigil.portion_apply,preliminary,LinearMap.sub_apply,LinearMap.smul_apply,
    Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,map_sub,map_mul]
  by_cases hj : measure B A t y = measure B A (t+1) x <;> simp [hj]

lemma plainEntry_apply (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B))
    (x : Letters B A (t+1)) :
    includeFinite (plainEntry A hb S ht j (unitVec _ x)) =
      plain A hb S ht j (Rank.Tate.basis p x) := by
  rw [← plainEntry_rec]
  exact (Rank.Tate.extend_basis (plainEntry A hb S ht j) x).symm

lemma include_difference {I : Type} (u v : Lattice p I) (a : padicValSubring p) :
    includeFinite (u - a • v) = includeFinite u - (a : ℂ_[p]) • includeFinite v := by
  apply WeightedC0.ext
  intro y
  rw [WeightedC0.sub_apply,WeightedC0.smul_apply,Rank.Tate.include_apply,Rank.Tate.include_apply,
    Rank.Tate.include_apply,Finsupp.sub_apply,Finsupp.smul_apply]
  rfl

set_option maxHeartbeats 1000000 in
lemma preliminary_apply (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    includeFinite (preliminary A hb S ht i (unitVec _ x)) =
      plain A hb S ht (some i) (Rank.Tate.basis p x) -
        S.scalar i • plain A hb S ht none (Rank.Tate.basis p x) := by
  rw [← plainEntry_apply,← plainEntry_apply,preliminary,LinearMap.sub_apply,LinearMap.smul_apply]
  exact include_difference _ _ (Pivot.tc (S.β i))

def finalEntry (t : ℕ) (i : Option B) : MatrixOn p A B t :=
  Bounded.integral ((heights B A).finite t) (modelDiff_bounded A hb S t i)

lemma finalEntry_apply (t : ℕ) (i : Option B) (x : Letters B A (t+1)) :
    includeFinite (finalEntry A hb S t i (unitVec _ x)) =
      modelDiff A hb S t i (Rank.Tate.basis p x) := by
  have he : Rank.Tate.extend (finalEntry A hb S t i) = modelDiff A hb S t i := Bounded.recover _ _
  rw [← he]
  exact (Rank.Tate.extend_basis (finalEntry A hb S t i) x).symm

theorem finalEntry_trim (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    includeFinite (finalEntry A hb S t i (unitVec _ x)) =
      trim p A B t (includeFinite (preliminary A hb S ht i (unitVec _ x))) := by
  erw [finalEntry_apply,modelDiff_apply A hb S ht,preliminary_apply A hb S ht i x,map_sub,map_smul]
  rfl

theorem finalEntry_top (hs : S.Clear) (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    Model.Vanishes (Sigil.shelves B) t
      (Sigil.portion φ (measure B A t) (measure B A (t+1) x)
        (finalEntry A hb S t i (unitVec _ x)) -
       Model.edge (Sigil.shelves B) (stencil hb S φ) (fun i => (S.units φ hs i:K)) A t i (unitVec K x)) := by
  rw [← preliminary_top A hb S φ hs ht i x]
  cases t with
  | zero =>
    exact Silent.Tate.portion_vanish φ _ _ (finalEntry_trim A hb S ht i x) _
  | succ t =>
    have he : finalEntry A hb S (t+1) i (unitVec _ x) =
        preliminary A hb S ht i (unitVec _ x) := by
      apply Finsupp.ext
      intro y
      apply Subtype.ext
      have eq := DFunLike.congr_fun (finalEntry_trim A hb S ht i x) y
      rw [← Rank.Tate.include_apply,← Rank.Tate.include_apply]
      exact eq
    rw [he,sub_self]
    rfl

variable [LinearOrder (Option B)] {A}

theorem edgeIntegral {C : Data p (Option B) (Letters B A)} (hc : C.D = modelDiff A hb S) :
    Integral C (heights B A) := by
  constructor
  rw [hc]
  exact modelDiff_bounded A hb S

theorem stage_agree {C : Data p (Option B) (Letters B A)} (hc : C.D = modelDiff A hb S)
    (ok : Integral C (heights B A)) (hs : S.Clear) (H : ℕ) :
    Nuclear.Cube.Bridge.Agree ok φ (stencil hb S φ) (fun i => (S.units φ hs i:K)) H := by
  intro t ht i x _
  have he : C.D t i = Rank.Tate.extend (finalEntry A hb S t i) := by
    rw [hc]
    exact (Bounded.recover _ _).symm
  rw [Nuclear.Cube.Bridge.arrow_eq ok t i he]
  exact finalEntry_top A hb S φ hs (Nat.succ_le_succ ht) i x

end GpFruit.Stage
end
end

section
open GammaDwork Finset GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Silent.Tate
open Raw.Canonical (Tilt Near rate rate_pos rate_lt_one)
open Rank.Tate (wordWeight)
variable {p : ℕ} [Fact p.Prime] {A E F J : Type}

lemma close_prod (s : Finset A) (f g : A → ℂ_[p])
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (h : ∀ i, ‖f i - g i‖ ≤ rate p) : ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ rate p := by
  induction s using Finset.induction with
  | empty => rw [prod_empty,prod_empty,sub_self,norm_zero]; exact (rate_pos p).le
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,← sub_add_sub_cancel _ (f a * ∏ i ∈ s, g i),
      ← mul_sub,← sub_mul]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul,norm_mul,norm_prod]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (hf a)).trans ih)
      ((mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i _ => hg i))).trans (h a))

lemma diagonal_le {x : Coeffs p F (A × J)} {f : F} {n : J →₀ ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m : (A × J) →₀ ℕ, m.degree = n.degree → ‖x (f,m)‖ ≤ c) :
    ‖diagonal x (f,n)‖ ≤ c := by
  rw [apply_eq_tsum_matrixEntry]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hc
  rintro ⟨g,m⟩
  change ‖diagonal (basis p g m) (f,n) * x (g,m)‖ ≤ c
  rw [diagonal,rename_basis,basis_apply]
  split
  next he =>
    obtain ⟨rfl,rfl⟩ := he
    rw [one_mul]
    exact h m (Finsupp.degree_mapDomain Prod.snd m).symm
  rw [zero_mul,norm_zero]
  exact hc

variable (A : Type) [Fintype A] [Fintype E] [Fintype F] [Fintype J]
variable {q : ℂ_[p]} {a : J → ℂ_[p]} (π : Equiv.Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
variable {L N : RowMap p E F J} {w : E → ℕ} {u : F → ℕ}

lemma tilt_cross (hl : Tilt (wordWeight w) (wordWeight u) 0 L) :
    Tilt (wordWeight (sumWeight A w)) (wordWeight (sumWeight A u)) 0 (cross A π hq ha L) := by
  apply tilt_words (cross_var _ _ _ _ _) hq ha
  rintro e ⟨f,n⟩
  rw [cross_constant]
  apply diagonal_le (pow_nonneg (rate_pos p).le _)
  intro m hm
  let v := rowExp (1 : Equiv.Perm A) m
  change ‖∏ i, L (basis p (e i) 0) (f i,v i)‖ ≤ _
  let d := fun i => u (f i) + (v i).degree - w (e i)
  have hi (i : A) : ‖L (basis p (e i) 0) (f i,v i)‖ ≤ rate p ^ d i := by
    simpa only [d,wordWeight,map_zero,add_zero] using! hl (e i,0) (f i,v i)
  rw [norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hi i)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  apply pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le
  have he := sum_le_sum (s := univ) (fun i _ => show u (f i) + (v i).degree ≤ d i + w (e i)
    from by unfold d; omega)
  rw [sum_add_distrib,sum_add_distrib,show (∑ i, (v i).degree) = n.degree from
    (Rank.Multi.sum_degree 1 m).trans hm] at he
  exact Nat.sub_le_iff_le_add.mpr he

lemma near_cross (hl : ‖L‖ ≤ 1) (hn : ‖N‖ ≤ 1) (he : Near L N) :
    Near (cross A π hq ha L) (cross A π hq ha N) := by
  apply near_words (cross_var _ _ _ _ _) (cross_var _ _ _ _ _) hq ha
  intro e
  rw [cross_constant,cross_constant,← map_sub]
  apply (WeightedC0.norm_le_iff (rate_pos p).le).mpr
  rintro ⟨f,n⟩
  rw [PosReal.one_val,mul_one]
  apply diagonal_le (rate_pos p).le
  intro m _
  let v := rowExp (1 : Equiv.Perm A) m
  let x := fun i => basis p (e i) (0:J →₀ ℕ)
  have hx (i) : ‖x i‖ ≤ 1 := (basis_norm _ _).le
  change ‖(∏ i, L (x i) (f i,v i)) - ∏ i, N (x i) (f i,v i)‖ ≤ _
  apply close_prod
  · exact fun i => (Rank.Tate.term_norm _ _).trans ((L.le_opNorm _).trans
      (mul_le_one₀ hl (norm_nonneg _) (hx i)))
  · exact fun i => (Rank.Tate.term_norm _ _).trans ((N.le_opNorm _).trans
      (mul_le_one₀ hn (norm_nonneg _) (hx i)))
  exact fun i => (Rank.Tate.term_norm (L (x i) - N (x i)) (f i,v i)).trans (he.apply (hx i))

end GpFruit.Silent.Tate
end
end
