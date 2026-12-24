import Conjectures.Goldbach.DswStepGammaProgression.LiftFlow
import Conjectures.Goldbach.DswStepGammaProgression.Uniform

/- Rank at the origin, including the last row. -/
section
noncomputable section
open Finset Equiv Module GpFruit.Thin.Ordered GpFruit
open scoped Classical
namespace GammaProg.Full
open GpFruit.Word.Column GpFruit.Word.Slots
variable {A B J K : Type} [Fintype A] [Fintype B] [Field K] [Fintype J] [LinearOrder J]
  {E : ℕ → Finset B} {D : Model.Arrows E K J} {h t d k r : ℕ} {β : J → K}
  {a : B → K} {s : B → Kˣ} {ι : J ↪ Option B}

open Rank
variable [LinearOrder A] [CharZero K]
variable [LinearOrder (Option B)]
variable {D : Model.Arrows (Sigil.shelves B) K J}
    (e : A ≃ Fin d ⊕ Fin (r-d)) (H : Preserves (Sigil.shelves B) D β A 0 h)
open GammaDwork
variable {p : ℕ} [Fact p.Prime]
variable {D₁ : Model.Arrows (Sigil.shelves B) ℂ_[p] J} {b₁ : J → ℂ_[p]}
    {a₁ : B → ℂ_[p]} {s₁ : B → ℂ_[p]ˣ}

theorem exact_component_ext
    (H : Preserves (Sigil.shelves B) D₁ b₁ A 0 h)
    (ha : Rank.Line.Nodes a₁) (hg : Clear a₁ s₁ b₁)
    (hj : Fintype.card J = Fintype.card B+1) (hb : 1 ≤ Fintype.card B)
    (hc : Model.Correct (Sigil.shelves B) a₁ s₁ ι D₁) :
    (finrank ℂ_[p] (Y (Sigil.shelves B) e J ℂ_[p] 0 h 0 ⧸ LinearMap.range (f e H 0)):ℤ) ≤
      Cancel.alt e B J p h := by
  have he := exact_all A ha hg hj hb (shelves_valid B) hc h
  refine rank_from_alt (b:=Fintype.card B) (f e H) ?_ ?_ ?_
  · rw [← hj]; exact all_top e H
  · exact fun t ht => kernel_le e H he (by omega)
  · exact fun t ht _ => image_le e H hb (shelves_valid B) ha hc hj ht

theorem sum_score_ext (hj : Fintype.card J = Fintype.card B+1)
    (hr : Fintype.card B+1 ≤ r) (hb : 1 ≤ Fintype.card B) (hd : d ≤ Fintype.card B)
    (ha : Rank.Line.Nodes a₁) (hg : Clear a₁ s₁ b₁)
    (hc : Model.Correct (Sigil.shelves B) a₁ s₁ ι D₁)
    (u : Finset ℕ) :
    (∑ h ∈ u, finrank ℂ_[p] (Y (Sigil.shelves B) e J ℂ_[p] 0 h 0 ⧸
      LinearMap.range (f e (preserves_full A b₁ h hj rfl hc) 0))) ≤
      Ranks.score (Fintype.card B+1) d (r-(Fintype.card B+1)) := by

  rcases hd.eq_or_lt with hd | hd
  · subst d
    let S := range (r-(Fintype.card B+1)+1)
    have hi (h : ℕ) := exact_component_ext e (preserves_full A b₁ h hj rfl hc) ha hg hj hb hc
    apply Int.ofNat_le.mp
    rw [Nat.cast_sum]
    refine le_trans (sum_le_sum fun i _ => hi i) ?_
    have hn (h : ℕ) : 0 ≤ Cancel.alt e B J p h := (Int.natCast_nonneg _).trans (hi h)
    have hh : ∑ i ∈ u, Cancel.alt e B J p i ≤ ∑ i ∈ S, Cancel.alt e B J p i := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂:=S))
        (fun i _ _ => hn i)) (le_of_eq ?_)
      symm
      apply sum_subset subset_union_right
      intro i _ hu
      exact Cancel.last_stop e p hb hr hj (by simp only [S,mem_range] at hu;omega)
    refine hh.trans ?_
    have hx := Cancel.last_sum e p hb hr hj
    dsimp only at hx
    have hg₀ : 0 ≤ ∑ i ∈ S, Cancel.alt e B J p i := sum_nonneg fun i _ => hn i
    unfold S at *
    rw [Ranks.score,ite_eq_left rfl,Nat.add_sub_cancel]
    omega
  · rw [Ranks.score,ite_eq_right (by omega : d+1 ≠ Fintype.card B+1),Nat.sub_zero]
    exact sum_bound e hj hr hd ha hg hc u
end Full
end GammaProg
end
end
section
noncomputable section
open Finset Equiv GammaDwork GammaProg Module
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Bridge Rank.Tate Thin.Ordered Word Silent.Tate
variable {p d k h r : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
    {F : Sheet p A B 0 →L[ℂ_[p]] V}
variable [LinearOrder (Option B)] [LinearOrder A] {e' : A ≃ Fin d ⊕ Fin (r-d)}

theorem Witness.zero_score (H : Witness e' hb S 0 F)
    (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B) :
    Nuclear.Within F.toLinearMap.range
      (Ranks.score (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  let φ := (padicValSubring p).subtype
  apply bounded_spans
  intro h
  obtain ⟨hf,hm⟩ := Witness.levels (β:=0) H h
  exact ⟨hf,hm.trans (Full.sum_score_ext e' Fintype.card_option hr hb hd
    (Fiber.Symbol.alpha_nodes φ S) (Or.inr rfl) (stencil_correct hb S φ) (range h))⟩
end GpFruit.Stage
end
end
section
noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

variable {A} [LinearOrder (Option B)] (e : A ≃ Fin d ⊕ Fin l)

variable {r : ℕ} [LinearOrder A] (e' : A ≃ Fin d ⊕ Fin (r-d))

lemma lowest_bound_ext (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B) :
    Nuclear.Within (ladder hb S e').frame.Z.toLinearMap.range
      (Ranks.score (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  apply ((lowest_witness hb S e').zero_score hr hd).sub
  rintro _ ⟨x,rfl⟩
  let y : Rank.Tate.Ball p (Room A B 0) := (storey hb S e').get 0 x
  refine ⟨get (origin (Option B)) y,?_⟩
  change (ladder hb S e').frame.Z ((storey hb S e').join 0 (put _ (get _ y))) = _
  rw [Data.put_origin]
  exact (ladder hb S e').concentrated x
lemma sown_ext (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B) :
    (ladder hb S e').frame.Seeds where
  base := (lowest_bound_ext hb S e' hr hd).1
  extend s := by
    let T := storey hb S e'
    let a (k : Block.tags T.X) : ℕ := (initial A B k.1).height k.2
    let n := s.sup a
    refine ⟨(range (T.N+1)).sigma (picks hb S e' n),?_,?_⟩
    · rintro ⟨t,j⟩ hj
      apply mem_sigma.mpr
      refine ⟨mem_range.mpr ?_,?_⟩
      · change t < Fintype.card (Option B) + 1
        exact Nat.lt_succ_of_le (j.1.property ▸ card_le_univ j.1.val)
      change j ∈ ((initial A B t).cut n).low
      apply (((initial A B t).cut n).mem _).mpr
      exact le_trans (le_of_eq ((initial A B t).value n j)) (le_sup (f:=a) hj)
    have he : crop hb S e' n = fun t => truncProj (picks hb S e' n t) :=
      funext (picks_eq hb S e' n)
    have hs := (crop_valid hb S e' n).stable
    rw [he,Tower.cut_diag] at hs
    exact hs

lemma prepared_ext (hs : S.Past) (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B) :
    (Deformed.ladder hb S e').frame.Prepared where
  base := (Deformed.finite_via hb S e' hs hr (fun _ _ hw => hw.zero_score hr hd)).1
  reference := ⟨_,sown_ext hb S e' hr hd,Deformed.related hb S e'⟩
end Stage
end GpFruit
end
end
noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

variable {n m : ℕ} {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable [LinearOrder (Option B)] (hp : 2 ≤ p) [NeZero n]

variable {A} (e : A ≃ Fin d ⊕ Fin l)

open Block
variable {φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p]} {z : ℂ_[p]}

lemma main_estimate_ext [LinearOrder A] {r s : ℕ} (e' : A ≃ Fin d ⊕ Fin (r-d))
    (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B)
    (hc₀ : S.Past) (h : Steps S S n 1) (hf : Direct e' hb S φ) (hn : φ ≠ 0)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x) (hz : z ≠ 0)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^n = R^2)
    {Y : ℕ → Bar p → ℤ}
    (hc : Orbit.Controlled Y (Deformed.ladder hb S e').frame (flow hb hp e' h) n s R)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ R^s :=
  Orbit.amplify Y (NeZero.pos n) (flow_morph hb hp e' h) (flow_rule hb hp e' h)
    (prepared_ext hb S e' hc₀ hr hd) (Direct.bottom hb e' hf hn) (bottom_eigen hb hp e' h he) hz hs hq hc ι

end GpFruit.Stage
end
/- LiftPositive -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable {D : ℕ} [NeZero D]
variable {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} {z : ℂ_[p]}


open GpFruit.Rank.Tate
open GpFruit.Digits (send)
theorem to_witness_ext (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
    (hd : d ≤ t) (hn : t+1 ≤ n) (hD : τ^D = 1)
    (hd₀ : PowerData (probe b n d τ x y) r a c) (hz : z ∈ r) (ha : 0 < a z)
    (hw : Limited p b (n-(t+1)) z) :
    let S := place h.distinct y 0
    ∃ φ : Stage.Sheet p (Positions n d) (Fin t) 0 →L[ℂ_[p]] ℂ_[p],
      φ ≠ 0 ∧ Stage.Direct (Equiv.refl (Positions n d)) ht S φ ∧
      ∀ v, φ (Stage.transfer _ hp ht S S (b*D) 1 0 ∅ v) = z^D * φ v := by
  let C := board n d hp ht h
  let w := z⁻¹ * sign p τ n
  have hm : 0 < C.total.folded.even.dim w - C.total.folded.odd.dim w := by
    rw [((signed_probe h hp ht hd (by omega : d < n)).orders hd₀ hz).1,scale_dim,scale_dim] at ha
    exact ha
  have hl : 1 < ‖w⁻¹‖ * GpFruit.radius p (n-(t+1))^b := by
    unfold w
    rw [norm_inv,norm_mul,norm_inv,sign_norm,mul_one,inv_inv]
    exact hw
  have hb := Stage.ground_ext ht (place h.distinct y 0)
    (r:=n) (d:=d) (Equiv.refl (Positions n d)) (prior_stage h)
    (by simpa) (by simpa) C rfl rfl
  have hall := board_high hp ht h (by omega : d ≤ n) hn
  obtain ⟨φ,hφ,hk,hdiff,he⟩ := C.positive_dual none hb (pow_pos (GpFruit.radius_pos _ _) _)
    (hall false) (hall true) (mul_ne_zero (inv_ne_zero hw.ne) (sign_ne _ _ _)) hl hm
  exact ⟨φ,hφ,Stage.of_edges _ ht _ φ hk hdiff,by
    intro v
    have hi := scalar_iterate C φ he D v
    have hm' := (board_runs (n:=n) (d:=d) hp ht h D).iter 0 ∅ rfl
    change (board n d hp ht (h.power D)).T 0 ∅ = C.iterate 0 ∅ D at hm'
    rw [← hm',inv_pow,show w^D = (z^D)⁻¹ by unfold w; rw [mul_pow,
      sign_split p n hD,mul_one,inv_pow],inv_inv] at hi
    change φ (Stage.transfer _ hp ht (place h.distinct y 0) (place h.distinct y 0)
      (b*D) (rotate (τ^D)) 0 ∅ v) = _ at hi
    rwa [show rotate (τ^D) = 1 by ext i; simp [hD,rotate,permCongr_apply]] at hi⟩
end GammaProg.Labels
end
end

/- The ray of the corrected trace. -/
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
open Joint Interior
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b] {α β : Fin m → Bar p}
variable {x y : Fin (t+1) → Bar p}

def ray_ext (b n d : ℕ) [NeZero b] (x y : Fin (t+1) → Bar p) (j : ℕ) (a : Bar p) :=
  probe b n d 1 x (fun i => a * y i) j

lemma ray_period_ext (h : Regular b 1 x y) (hd : d ≤ n) {a : Bar p}
    (ha : a ∈ Orbit.fieldSet p b j) (hz : a ≠ 0) (hj : 1 ≤ j) :
    Orbit.PeriodicSum (fun i => ray_ext b n d x y (j*i) a) := by
  by_cases he : d = t
  · subst d
    have hs := Orbit.PeriodicSum.sum (range t)
      (fun i k => (-1:ℤ)^i * ray b n i x y (j*k) a)
      fun i hi => (ray_period h ((mem_range.mp hi).le.trans hd) ha hz hj).mult _
    refine (hs.mult (-((-1:ℤ)^t))).congr fun k _ => ?_
    simp only [ray_ext,probe_eq,crown,ray,neg_mul,mul_neg]
  simp only [ray_ext,probe,ite_eq_right he]
  exact ray_period h hd ha hz hj

variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b 1 x y)


lemma straight_eq_ext {r : ℕ} [NeZero r] (hr : Regular r 1 x y)
    (hd : d ≤ t) (hn : d < n) :
    (Stage.cube (Equiv.refl (Positions n d)) hp ht (straight hr)).alternating 1 =
      (probe r n d 1 x y 1 : ℂ_[p]) := by
  refine (same_cube hp ht (straight hr) (place_cycle hr.based) rfl
    (by ext i; simp [rotate,permCongr_apply])).trans ?_
  have hh := signed_probe hr hp ht hd hn 1 le_rfl
  have hs : sign p (1 : Perm (Fin (t+1))) n = 1 := by simp [sign,Marked.twist]
  rw [scale_trace,scale_trace,hs,one_pow,one_mul,one_mul] at hh
  let C := board n d hp ht hr
  exact ((C.total.trace_eq (le_refl 1)).trans (C.trace_eq (le_refl 1))).symm.trans hh.symm

lemma realize_ray_ext (hd : d ≤ t) (hn : d < n) {a : Bar p} (hj : 1 ≤ j)
    (ha : a ∈ Orbit.fieldSet p b j) (hz : a ≠ 0) :
    Interior.signed (wholeFrame ht h n d) (wholeFlow hp ht h n d) (p^b) j (teichLift p a) =
      (ray_ext b n d x y j a : ℂ_[p]) := by
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  have hf := (Orbit.field_mem (NeZero.pos b) hj).mp ha
  have hg := Stage.shifted_steps (straight h) a hj
  rw [hf] at hg
  refine (Stage.flow_trace ht hp (Equiv.refl (Positions n d)) (straight h) a hg hf).trans ?_
  have hu := probe_power (b:=b) (n:=n) (d:=d) (τ:=1) (x:=x) (y:=fun i => a*y i) j
  rw [one_pow] at hu
  rw [ray_ext,← hu]
  have hw := dilate h ha hz
  exact (same_cube hp ht hg (straight hw) (shrink_place h a) rfl).trans (straight_eq_ext hp ht hw hd hn)

open Function
include hp ht h in
lemma ray_tested_ext (hd : d ≤ t) (hn : d < n) (D : ℕ) :
    Orbit.Tested (ray_ext b n d x y) b D := by
  refine ⟨?_,fun j hj a ha hz => ray_period_ext h hn.le ha hz.1 hj⟩
  intro j hj a ha hz i
  have hh := (Orbit.field_period (NeZero.pos b) hj a).mp ha
  have hr (k : ℕ) : (Orbit.step b)^[k] a ∈ Orbit.fieldSet p b j :=
    (Orbit.field_period (NeZero.pos b) hj _).mpr (hh.apply_iterate k)
  have hs (k : ℕ) := ((Orbit.active_iter b D k a).mpr hz).1
  induction i with
  | zero => rfl
  | succ i ih =>
    refine Eq.trans ?_ ih
    apply Int.cast_injective (α:=ℂ_[p])
    rw [← realize_ray_ext hp ht h hd hn hj (hr (i+1)) (hs _),
      ← realize_ray_ext hp ht h hd hn hj (hr i) (hs _),iterate_succ_apply']
    exact rotate_trace (Stage.flow_morph ht hp (Equiv.refl (Positions n d)) (straight h)) _ hj
      ((Orbit.field_mem (NeZero.pos b) hj).mp (hr i))

def SparseRay_ext (b n d s : ℕ) [NeZero b] (x y : Fin (t+1) → Bar p) (R : ℝ) :=
  ∃ (N H : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ j : ℕ, N ≤ j → 1 ≤ j →
    ∃ bad : Finset (Bar p), bad.card ≤ H ∧ ∀ a ∈ Orbit.fieldSet p b j,
      a ≠ 0 → a ∉ bad → |(ray_ext b n d x y j a : ℝ)| ≤ M*(R^s)^j

lemma ray_controlled_ext (hd : d ≤ t) (hn : d < n) {R : ℝ} (hg : SparseRay_ext b n d s x y R) :
    Orbit.Controlled (ray_ext b n d x y) (wholeFrame ht h n d) (wholeFlow hp ht h n d) b s R := by
  obtain ⟨N,H,M,hm,hg⟩ := hg
  refine ⟨(N+1)*H.factorial,Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _),M,hm,?_⟩
  intro D hD hdv
  have hf := ray_tested_ext hp ht h hd hn D
  refine ⟨hf,fun j hj _ a ha hz => realize_ray_ext hp ht h hd hn hj ha hz.1,?_⟩
  intro j hj h a ha hz
  have hn' := Nat.le_of_dvd hj ((dvd_mul_right (N+1) H.factorial).trans (hdv.trans h))
  obtain ⟨bad,hh,hu⟩ := hg j (by omega) hj
  obtain ⟨k,hk⟩ := orbit_avoids ((dvd_mul_left H.factorial (N+1)).trans hdv) hj ha hz bad hh
  rw [← hf.invariant j hj a ha hz k]
  exact hu _ ((Orbit.field_period (NeZero.pos b) hj _).mpr
    (((Orbit.field_period (NeZero.pos b) hj a).mp ha).apply_iterate k))
      ((Orbit.active_iter b D k a).mpr hz).1 hk

variable {τ : Perm (Fin (t+1))} {D : ℕ} [NeZero D]
variable {r : Finset ℂ_[p]} {u v : ℂ_[p] → ℕ} {z : ℂ_[p]}
include hp ht in
theorem positive_weight_ext (hr : Regular b τ x y)
    (hd : d ≤ t) (hn : t+1 ≤ n) (hD : τ^D = 1)
    (hd₀ : PowerData (probe b n d τ x y) r u v) (hz : z ∈ r) (ha : 0 < u z)
    (hw : Limited p b (n-(t+1)) z)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^b = R^2)
    (hg : SparseRay_ext (b*D) n d (n-(t+1)) x y (R^D))
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ R^(n-(t+1)) := by
  obtain ⟨φ,hφ,hf,he⟩ := to_witness_ext hp ht hr hd hn hD hd₀ hz ha hw
  have h' := hr.power D
  rw [hD] at h'
  have hq' : (p:ℝ)^(b*D) = (R^D)^2 := by rw [pow_mul,hq,← pow_mul,Nat.mul_comm 2 D,pow_mul]
  have hres := Stage.main_estimate_ext ht hp (Equiv.refl (Positions n d))
    (r:=n) (by simpa) (by simpa) (prior_stage hr) (straight h') hf hφ he (pow_ne_zero D hw.ne)
    (one_le_pow₀ hs) hq' (ray_controlled_ext hp ht h' hd (by omega) hg) ι
  rw [map_pow,norm_pow,← pow_mul R D,Nat.mul_comm D,pow_mul] at hres
  have h₀ := zero_le_one.trans hs
  exact le_of_pow_le_pow_left₀ (NeZero.ne D) (by positivity) hres
end GammaProg.Labels
end

/- Estimates away from a bounded set of scalars. -/
section
open Finset GammaDwork Polynomial GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Weak
open Descent Table

variable {K J : Type} [Field K] [Fintype K] [Fintype J]
variable {p b r d m : ℕ} [Fact p.Prime] [NeZero b]
variable {g a : K[X]} (f : K →+* Bar p)
theorem generic_bound_ext (hm : 1 ≤ m) (hmr : m < r) (hd : d ≤ m)
    (h9 : 9 ≤ Fintype.card K) (hc : Fintype.card K = p^b) (hq : 2*(m+1) ≤ Fintype.card K)
    (hg : g.Monic) (hdeg : g.natDegree = m+1) [DecidableEq K] (hs : Squarefree g)
    (a : K[X]) (α β : Option (Fin m) → Bar p)
    (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z)
    (hβ : ∀ j, β j = (-1 : Bar p) ^ r * eval (α j) (a.map f))
    (τ : Equiv.Perm (Option (Fin m))) (hi : Function.Injective α)
    (ha : invariant τ (p^b) α) (hv : invariant τ (p^b) β) (hn : ∀ j, β j ≠ 0)
    (o : Rows r d) (hreg : regular r d τ (p^b) α β) :
    |GammaProg.prog r d g a| ≤ amplitude m o * Real.sqrt (Fintype.card K:ℝ) ^ (r-m-1) := by
  have hdr : d ≤ r := by omega
  have hcard := card_rows hdr
  have hJ : m+1 = Fintype.card (Option (Fin m)) := by simp
  let _ : Nontrivial (Rows r d) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let _ : Nonempty (Fin m) := Fintype.card_pos_iff.mp (by simp; omega)
  let W (i : Equiv.Perm (Fin d)) (j : Equiv.Perm (Fin (r-d))) : ℂ :=
    (words (Equiv.sumCongr i j) b α β).card
  let T (i : Equiv.Perm (Fin d)) (j : Equiv.Perm (Fin (r-d))) : ℂ :=
    (Silent.goodWords (Equiv.sumCongr i j) b α).card
  let M : ℂ := Fintype.card (Silent.UnitsV τ p b)
  let D := Sparse.constant o (Fin m) (Option (Fin m))
  have hx := congrArg (fun x : ℤ => (x:ℂ)) (GammaProg.Word.signedClass_words f hc hdr hs a α β hα hβ)
  have hy := congrArg (fun x : ℤ => (x:ℂ)) (GammaProg.Word.copSum_goodWords f hc hdr hs α hα)
  push_cast at hx hy
  have he : ‖(GammaProg.signedClass r d g a:ℂ)-(GammaProg.Word.copSum r d g:ℂ)/M‖ ≤
      D * Real.sqrt (Fintype.card K:ℝ) ^ (r-m-1) := by
    refine GammaProg.Word.average W T hx hy ?_
    intro i j
    have hw := Sparse.word_bound o (Equiv.sumCongr i j) τ hv hn
      (by simp : Fintype.card (Fin m) + 1 = Fintype.card (Option (Fin m)))
      ha hi (hreg _)
    rw [hcard,← hJ,← hc,← Nat.sub_sub] at hw
    exact hw
  have hu : ‖(GammaProg.Word.copSum r d g:ℂ)/M‖ ≤ GammaProg.Word.centerCost m (r-(m+1)) d :=
    by
      have hw := GammaProg.Word.uniform (by omega : 1 ≤ m) hd hg hdeg τ hJ h9 hq hc (r-(m+1))
      rw [Nat.add_sub_of_le hmr] at hw
      exact hw
  have h₁ : 1 ≤ Real.sqrt (Fintype.card K:ℝ) :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have h₂ : 0 ≤ GammaProg.Word.centerCost m (r-(m+1)) d := by unfold GammaProg.Word.centerCost; positivity
  rw [← GammaProg.actual hdr g a,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_intCast,
    amplitude,add_mul]
  exact (norm_le_norm_sub_add _ ((GammaProg.Word.copSum r d g:ℂ)/M)).trans
    (add_le_add he (hu.trans (le_mul_of_one_le_right h₂ (one_le_pow₀ h₁))))
lemma threshold_exists_ext (p r d m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    [Nonempty (Rows r d)] : ∃ H, threshold p r d m H := by
  have h (σ : Equiv.Perm (Rows r d)) := few_excluded (Fin m) (none : Option (Fin m))
    (by rw [Fintype.card_option,Fintype.card_fin]; omega) (by simp)
    (padicResidueLift p) σ
  exact ⟨fun σ => (h σ).choose,fun σ => (h σ).choose_spec⟩
end GpFruit.Weak
end
end
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
open Joint Interior
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b] {α β : Fin m → Bar p}

namespace Invert
variable {x y : Fin (t+1) → Bar p} {a : Bar p}
variable {I : Type} [Fintype I] {σ : Perm I}
open GpFruit.Weak
lemma estimate_ext (h : Regular b 1 x y) (o : Rows n d) (ht : 1 ≤ t) (hn : t < n) (hd : d ≤ t)
    (h9 : 9 ≤ p^b) (hq : 2*(t+1) ≤ p^b)
    (hr : regular n d 1 (p^b) (x ∘ ix t) (y ∘ ix t)) :
    |(measured b n d 1 x y:ℝ)| ≤ amplitude t o * Real.sqrt ((p^b:ℕ):ℝ) ^ (n-t-1) := by
  obtain ⟨g,hg,hs,hrg,c,_,hv⟩ := h.polys (base p b) (base_card p b) n
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hg
  have hj (z : Bar p) : z ∈ (g.map (base p b)).roots ↔ ∃ j, x j = z := by
    rw [hrg,rootPoly_roots,bag,Multiset.mem_map]
    simp
  have hj' (z : Bar p) : z ∈ (g.map (base p b)).roots ↔ ∃ j, (x ∘ ix t) j = z := by
    rw [hj]
    exact ⟨fun ⟨i,hi⟩ => ⟨(ix t).symm i,by simpa using hi⟩,fun ⟨i,hi⟩ => ⟨ix t i,hi⟩⟩
  have hb := generic_bound_ext (base p b) ht hn hd (by rwa [base_card]) (base_card p b)
    (by rwa [base_card]) hm he hs c (x ∘ ix t) (y ∘ ix t) hj'
    (fun i => congrFun hv.symm (ix t i)) 1 (h.distinct.comp (ix t).injective)
    (fun i => h.roots (ix t i)) (fun i => h.values (ix t i)) (fun i => h.units (ix t i)) o hr
  rw [base_card] at hb
  have hh : d ≤ n := by omega
  rw [← hv,measured_eq (base p b) (base_card p b) hh hs c 1 x hj,Int.cast_mul,Int.cast_mul,
    actual hh g c,abs_mul,abs_mul]
  simpa [Word.twist] using hb

lemma bypass_ext (h : Regular b 1 x y) (o : Rows n d) (ht : 1 ≤ t) (hn : t < n) (hd : d ≤ t)
    (h9 : 9 ≤ p^b) (hq : 2*(t+1) ≤ p^b)
    {H : Perm (Rows n d) → ℕ} (hH : threshold p n d t H) :
    ∃ bad : Finset (Bar p), bad.card ≤ ∑ σ, H σ ∧ ∀ a : Bar p, a^(p^b) = a → a ≠ 0 →
      a ∉ bad → |(measured b n d 1 x (fun i => a*y i):ℝ)| ≤
        amplitude t o * Real.sqrt ((p^b:ℕ):ℝ) ^ (n-t-1) := by
  have hr := split (n:=n) h (one_pow (p^b)) one_ne_zero
  let v (u : FExt p b 1) := (u.val*y 0)⁻¹
  have hi : Function.Injective v := fun u w he =>
    Subtype.ext (mul_right_cancel₀ (h.units 0) (inv_injective he))
  obtain ⟨s,hs,he⟩ := most (base_card p b) (nodes x ∘ ix t) (coeff x y n 1 ∘ ix t)
    1 rfl (hr.distinct.comp (ix t).injective) (fun i => hr.roots (ix t i))
    (fun i => hr.units (ix t i)) v hi (by simp [v]) hH
  refine ⟨s.image Subtype.val,card_image_le.trans hs,fun a ha hz hbad => ?_⟩
  let u : FExt p b 1 := ⟨a,(mem_fqSubfield_of_pos (NeZero.pos b) (le_refl 1)).mpr
    (by rwa [Nat.mul_one])⟩
  have hh := he u (fun hu => hz (congrArg Subtype.val hu)) (fun hu => hbad
    (mem_image.mpr ⟨u,hu,rfl⟩))
  have hh' : Toric.Table.extend none (coeff x y n 1 ∘ ix t) (v u) =
      coeff x y n a ∘ ix t := by
    funext i
    cases i <;> simp [Toric.Table.extend,ix,coeff,v,u]
  rw [hh'] at hh
  rw [transport h hz (by omega : d ≤ n)]
  exact estimate_ext (split h ha hz) o ht hn hd h9 hq hh

theorem sparse_ext (h : Regular b 1 x y) (ht : 1 ≤ t) (hn : t < n) (hd : d ≤ t)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^b = R^2) :
    SparseRay_ext b n d (n-(t+1)) x y R := by
  let o : Rows n d := Sum.inr ⟨0,by omega⟩
  let _ : Nonempty (Rows n d) := ⟨o⟩
  obtain ⟨H,hH⟩ := threshold_exists_ext p n d t ht
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (9+2*(t+1)) (Fact.out : p.Prime).one_lt
  let C : ℝ := ((t+(n-(t+1))).choose (n-(t+1)) : ℕ)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨N,∑ σ, H σ,amplitude t o + C,add_nonneg (amplitude_pos t o) hc,fun j hj hj' => ?_⟩
  let _ : NeZero j := ⟨Nat.ne_of_gt hj'⟩
  have hp := hN.trans_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (hj.trans (Nat.le_mul_of_pos_left j (NeZero.pos b))))
  have hr := h.power j
  rw [one_pow] at hr
  obtain ⟨bad,hb,hg⟩ := bypass_ext hr o ht hn hd (by omega) (by omega) hH
  refine ⟨bad,hb,fun a ha hz hbad => ?_⟩
  have hv := (Orbit.field_mem (NeZero.pos b) hj').mp ha
  rw [← pow_mul] at hv
  have hh := hg a hv hz hbad
  have hr' : 0 ≤ R := zero_le_one.trans hs
  rw [Nat.cast_pow,pow_mul,hq,← pow_mul R 2,Nat.mul_comm 2 j,pow_mul,Real.sqrt_sq
    (pow_nonneg hr' j),← pow_mul R j,Nat.mul_comm j,pow_mul, Nat.sub_sub] at hh
  have hi : |(signal b n d 1 x (fun i => a*y i) j:ℝ)| ≤
      amplitude t o * (R^(n-(t+1)))^j := by
    rw [signal_pos,one_pow]
    exact hh
  have hc' : |(signal b n d 1 x (fun i => a*y i) j:ℝ) - (ray_ext b n d x y j a:ℝ)| ≤ C := by
    rw [ray_ext]
    rcases hd.eq_or_lt with hd|hd
    · subst d
      have hdist := probe_distance (dilate h ha hz) (n-(t+1))
      rw [Nat.add_sub_of_le hn] at hdist
      have hu := probe_power (b:=b) (n:=n) (d:=t) (τ:=1) (x:=x) (y:=fun i => a*y i) j
      have hw := signal_power (b:=b) (n:=n) (d:=t) (j:=j) (π:=1) (α:=x) (β:=fun i => a*y i) 1
      rw [one_pow] at hu
      rw [one_pow,mul_one] at hw
      rwa [← hu,← hw]
    rw [probe_lt hd,sub_self,abs_zero]
    exact hc
  rw [add_mul]
  have hu := hc'.trans (le_mul_of_one_le_right hc (show 1 ≤ (R^(n-(t+1)))^j from one_le_pow₀ (one_le_pow₀ hs)))
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hi).1,(abs_le.mp hu).2],
    by linarith [(abs_le.mp hi).2,(abs_le.mp hu).1]⟩)

end Invert

variable {τ : Perm (Fin (t+1))} {D : ℕ} [NeZero D] {x y : Fin (t+1) → Bar p}
variable {r : Finset ℂ_[p]} {u v : ℂ_[p] → ℕ} {z : ℂ_[p]}
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
theorem positive_sharp_ext (hp : 2 ≤ p) (ht : 1 ≤ t) (hr : Regular b τ x y)
    (hd : d ≤ t) (hn : t+1 ≤ n)
    (hd₀ : PowerData (probe b n d τ x y) r u v) (hz : z ∈ r) (ha : 0 < u z)
    (hw : Limited p b (n-(t+1)) z)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^b = R^2)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ R^(n-(t+1)) := by
  let D := orderOf τ
  let _ : NeZero D := ⟨(orderOf_pos τ).ne'⟩
  have hD : τ^D = 1 := pow_orderOf_eq_one τ
  have hr' := hr.power D
  rw [hD] at hr'
  have hq' : (p:ℝ)^(b*D) = (R^D)^2 := by rw [pow_mul,hq,← pow_mul,Nat.mul_comm 2 D,pow_mul]
  exact positive_weight_ext hp (by simp;omega) hr hd hn hD hd₀ hz ha hw hs hq
    (Invert.sparse_ext hr' ht hn hd (one_le_pow₀ hs) hq') ι

theorem positive_all_ext (hp : 2 ≤ p) (ht : 1 ≤ t) (hr : Regular b τ x y)
    (hd : d ≤ t) (hn : t+1 ≤ n)
    (hd₀ : PowerData (probe b n d τ x y) r u v) (hz : z ∈ r) (ha : 0 < u z)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ Real.sqrt (p^b:ℕ) ^ (n-(t+1)) := by
  have hg := growth_probe hr ht hd (n-(t+1))
  rw [Nat.add_sub_of_le hn] at hg
  obtain ⟨σ,hσ⟩ := hd₀.some_low hz (.inl ha.ne') hg ι
  have he := (hd₀.mass_stable σ z).1
  simp only [massAt,ite_eq_left hz] at he
  have hm : σ z ∈ r := by
    by_contra h
    rw [ite_eq_right h] at he
    omega
  rw [ite_eq_left hm] at he
  have hs : 1 ≤ Real.sqrt (p^b:ℕ) := Real.one_le_sqrt.mpr
    (Nat.one_le_cast.mpr (pow_pos (Fact.out : p.Prime).pos _))
  have hq : (p:ℝ)^b = Real.sqrt (p^b:ℕ)^2 := by rw [Real.sq_sqrt (by positivity),Nat.cast_pow]
  have hf := positive_sharp_ext hp ht hr hd hn hd₀ hm (he.symm ▸ ha) hσ hs hq (σ.symm.trans ι)
  simpa only [RingEquiv.trans_apply,RingEquiv.symm_apply_apply] using hf
end GammaProg.Labels
end
