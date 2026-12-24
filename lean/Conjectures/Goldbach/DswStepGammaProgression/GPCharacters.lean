import Conjectures.Goldbach.DswStepGammaProgression.GPFaces
import Conjectures.Goldbach.DswStepGammaProgression.GPCharges
-- Adapted from DswStepPerturbedSawinSum/Characters by @xiao-qiu-qiu 10423e4295.

/- SilentProjection -/
section
noncomputable section
namespace GpFruit.Silent.Tate

open GammaDwork Finset Equiv
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A E J G : Type}
variable [Fintype A] [LinearOrder A] [Fintype E] [Fintype J]
variable {σ ρ : Perm A} {τ π : Perm J} {q r : ℂ_[p]} {a b : J → ℂ_[p]}
variable {U V X Y : Operator p E J}

abbrev CubeOp (p : ℕ) [Fact p.Prime] (A E J : Type) :=
  Operator p (Finset A × (A → E)) J

def action (σ : Perm A) : CubeOp p A E J :=
  signed σ (fun _ => reorder σ)

omit [Fintype E] [Fintype J] in
theorem action_mul (ρ σ : Perm A) :
    (action ρ : CubeOp p A E J).comp (action σ) = action (ρ * σ) := by
  unfold action
  rw [signed_comp]
  simp only [reorder_comp]

omit [Fintype E] [Fintype J] in
theorem action_one : (action 1 : CubeOp p A E J) = 1 := by
  apply ext_put
  intro s x
  rw [action,signed_one]
  have h : (reorder 1 : Operator p (A → E) J) = 1 := by
    apply ext_basis
    intro e m
    rw [reorder_basis]
    rfl
  rw [h]
  rfl

omit [Fintype A] [LinearOrder A] [Fintype E] [Fintype J] in
theorem onRows_var (hU : Semilinear U τ q a) (hV : Semilinear V τ q a)
    (s : Finset A) (i : A) : Semilinear (onRows U V s i) τ q a := by
  unfold onRows
  split <;> assumption

theorem action_assembled (ρ σ : Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    (action ρ).comp (assembled σ τ hq ha U V) = assembled (ρ * σ) τ hq ha U V := by
  unfold action assembled
  rw [signed_comp]
  exact congrArg (signed (ρ * σ)) (funext fun s =>
    reorder_common ρ σ hq ha (onRows_var hU hV s))

theorem assembled_action (ρ σ : Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    (assembled ρ τ hq ha U V).comp (action σ) = assembled (ρ * σ) τ hq ha U V := by
  unfold action assembled
  rw [signed_comp]
  apply congrArg (signed (ρ * σ))
  funext s
  rw [common_reorder ρ σ hq ha (onRows_var hU hV (Digits.send σ s))]
  have he : (fun i => onRows U V (Digits.send σ s) (σ i)) = onRows U V s := by
    funext i
    by_cases hi : i ∈ s <;> simp [onRows,Digits.mem_send,hi]
  rw [he]

theorem assembled_comp (ρ σ : Perm A) (hr : ‖r‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1)
    (hX : Semilinear X π r b) (hY : Semilinear Y π r b)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    (assembled ρ π hr hb X Y).comp (assembled σ τ hq ha U V) =
      assembled (ρ * σ) (π * τ) (scalar_bound hr hq) (offset_bound τ hq ha hb)
        (X.comp U) (Y.comp V) := by
  unfold assembled
  rw [signed_comp]
  apply congrArg (signed (ρ * σ))
  funext s
  rw [common_comp ρ σ hr hb (onRows_var hX hY (Digits.send σ s)) hq ha (onRows_var hU hV s)]
  apply congrArg (common _ _ _ _)
  funext i
  simp only [onRows,Digits.mem_send]
  split <;> rfl

theorem assembled_pow (σ : Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) (n : ℕ) :
    (assembled σ τ hq ha U V) ^ n =
      assembled (σ ^ n) (τ ^ n) (scalar_pow_bound hq n) (iterateOffset_bound τ hq ha n)
        (U ^ n) (V ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero,iterateOffset]
    apply ext_put
    intro s x
    have h : onRows (1 : Operator p E J) 1 s = (fun _ => 1) := by
      funext i
      simp [onRows]
    rw [assembled,signed_one,h,common_one]
    rfl
  | succ n ih =>
    rw [pow_succ',ih]
    change (assembled σ τ hq ha U V).comp (assembled (σ ^ n) (τ ^ n)
      (scalar_pow_bound hq n) (iterateOffset_bound τ hq ha n) (U ^ n) (V ^ n)) = _
    rw [assembled_comp _ _ _ _ hU hV _ _ (hU.pow n) (hV.pow n)]
    simp only [pow_succ',iterateOffset]
    rfl

variable [Group G] [Fintype G]

def characterAction (g : G →* Perm A) (χ : G →* ℂ_[p]) (i : G) :
    CubeOp p A E J := χ i • action (g i)

def projector (g : G →* Perm A) (χ : G →* ℂ_[p]) : CubeOp p A E J :=
  Nuclear.average (characterAction g χ)

omit [Fintype E] [Fintype J] in
theorem projector_sq (g : G →* Perm A) (χ : G →* ℂ_[p]) :
    (projector g χ : CubeOp p A E J).comp (projector g χ) = projector g χ := by
  apply ContinuousLinearMap.ext
  intro x
  refine Nuclear.average_projector (g := characterAction (J := J) (E := E) g χ) ?_ x
  intro i j y
  simp only [characterAction,smul_apply,map_smul,smul_smul,map_mul]
  rw [← ContinuousLinearMap.comp_apply,action_mul,mul_comm (χ j)]

theorem projector_assembled (g : G →* Perm A) (χ : G →* ℂ_[p])
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    (projector g χ).comp (assembled 1 τ hq ha U V) =
      (assembled 1 τ hq ha U V).comp (projector g χ) := by
  apply ContinuousLinearMap.ext
  intro x
  refine Nuclear.average_commute (characterAction (E := E) (J := J) g χ)
    (characterAction g χ) (assembled (1 : Perm A) τ hq ha U V).toLinearMap ?_ x
  intro i y
  have h : (action (g i)).comp (assembled 1 τ hq ha U V) =
      (assembled 1 τ hq ha U V).comp (action (g i)) := by
    rw [action_assembled _ _ _ _ hU hV,assembled_action _ _ _ _ hU hV,mul_one,one_mul]
  change χ i • action (g i) (assembled 1 τ hq ha U V y) =
    assembled 1 τ hq ha U V (χ i • action (g i) y)
  rw [map_smul]
  exact congrArg (χ i • ·) (DFunLike.congr_fun h y)

omit [Fintype E] [Fintype J] in
theorem projected_trace (g : G →* Perm A) (χ : G →* ℂ_[p]) {T : CubeOp p A E J}
    (ht : IsNuclear T) :
    nuclearTrace ((projector g χ).comp T) =
      (∑ i, χ i * nuclearTrace ((action (g i)).comp T)) / (Fintype.card G : ℂ_[p]) := by
  have ht' (i : G) := ht.comp_left (characterAction (E := E) (J := J) g χ i)
  have h : (projector g χ).comp T =
      (Fintype.card G : ℂ_[p])⁻¹ • ∑ i, (characterAction g χ i).comp T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [projector,ContinuousLinearMap.comp_apply,Nuclear.average_apply,
      smul_apply,sum_apply]
  rw [h,nuclearTrace_smul,Nuclear.trace_sum _ _ ht',div_eq_mul_inv,mul_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have he : (characterAction g χ i).comp T = χ i • (action (g i)).comp T := rfl
  rw [he,nuclearTrace_smul]

abbrev Marks (d k : ℕ) := Perm (Fin d) × Perm (Fin k)

def markedAction {d k : ℕ} (e : A ≃ (Fin d ⊕ Fin k)) : Marks d k →* Perm A where
  toFun g := (e.trans (Equiv.sumCongr g.1 g.2)).trans e.symm
  map_one' := by
    ext i
    change e.symm (Equiv.sumCongr (1 : Perm (Fin d)) (1 : Perm (Fin k)) (e i)) = i
    have ho : Equiv.sumCongr (1 : Perm (Fin d)) (1 : Perm (Fin k)) (e i) = e i := by
      cases e i <;> rfl
    rw [ho,e.symm_apply_apply]
  map_mul' g h := by
    ext i
    change e.symm (Equiv.sumCongr (g.1 * h.1) (g.2 * h.2) (e i)) =
      e.symm (Equiv.sumCongr g.1 g.2 (e (e.symm (Equiv.sumCongr h.1 h.2 (e i)))))
    rw [e.apply_symm_apply]
    cases e i <;> rfl

def markSign (p d k : ℕ) [Fact p.Prime] : Marks d k →* ℂ_[p] where
  toFun g := ((Perm.sign g.1 : ℤ) : ℂ_[p])
  map_one' := by simp
  map_mul' := by intro g h; simp [Units.val_mul]

theorem action_trace (ρ : Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    nuclearTrace ((action ρ).comp ((assembled 1 τ hq ha U V).comp degreeSign)) =
      nuclearTrace ((assembled ρ τ hq ha U V).comp degreeSign) := by
  rw [← ContinuousLinearMap.comp_assoc,action_assembled _ _ hq ha hU hV,mul_one]

variable [DecidableEq J]

set_option maxHeartbeats 600000 in
theorem zero_projected (g : G →* Perm A) (χ : G →* ℂ_[p])
    {b : ℕ} [NeZero b] {D : Operator p Unit J}
    (c : E) (hU : Semilinear U τ ((p^b : ℕ) : ℂ_[p]) a)
    (hD : Semilinear D τ ((p^b : ℕ) : ℂ_[p]) a)
    (nu : ‖U‖ ≤ 1) (nd : ‖D‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    (∑ i, χ i * (GpFruit.Grid.ratio (g i) τ p b * ∏ z : Cycles (g i),
      (nuclearTrace (U ^ Fintype.card (Rows (g i) z)) -
       nuclearTrace (D ^ Fintype.card (Rows (g i) z))))) / (Fintype.card G : ℂ_[p]) =
    nuclearTrace ((projector g χ).comp ((assembled 1 τ (power_contract p b).le ha U
      ((relation c).pad D)).comp degreeSign)) := by
  have hn := assembled_nuclear (1 : Perm A) τ (power_contract p b) ha U ((relation c).pad D)
  refine Eq.trans ?_ (projected_trace g χ (hn.comp_right degreeSign)).symm
  refine congrArg (fun z : ℂ_[p] => z / (Fintype.card G : ℂ_[p])) ?_
  refine sum_congr rfl fun i _ => congrArg (fun z => χ i * z) ?_
  exact (assembled_ratio (g i) τ c hU hD nu nd ha).trans
    (action_trace (g i) (power_contract p b).le ha hU ((relation c).pad_semilinear hD)).symm

end GpFruit.Silent.Tate
end
end

/- SilentTransfer -/
section
noncomputable section
namespace GpFruit.Silent.Tate

open GammaDwork Finset Filter GammaProg.RH GammaProg.RH.Toric
open scoped Classical BigOperators Topology

section Algebra
variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]

theorem inner_inverse (d : Module.End K X) :
    ∃ r : Module.End K X, ∀ x, d (r (d x)) = d x := by
  obtain ⟨s,hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨t,ht⟩ := d.range.subtype.exists_leftInverse_of_injective d.range.ker_subtype
  refine ⟨s.comp t,fun x => ?_⟩
  have he : t (d x) = d.rangeRestrict x := LinearMap.congr_fun ht (d.rangeRestrict x)
  rw [LinearMap.comp_apply,he]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict x))

/- Algebraic exactness suffices after cutting the source to finitely many heights. -/
theorem null_homotopy (d Z : Module.End K X) (hd : ∀ x, d (d x) = 0)
    (hz : ∀ x, d (Z x) = Z (d x))
    (hb : ∀ x, d x = 0 → ∃ y, d y = Z x) :
    ∃ H : Module.End K X, ∀ x, Z x = d (H x) + H (d x) := by
  obtain ⟨r,hr⟩ := inner_inverse d
  let P := LinearMap.id (R := K) (M := X) - r.comp d - d.comp r
  have hp (x) : P x = x - r (d x) - d (r x) := rfl
  have h1 (x) : d (P x) = 0 := by rw [hp,map_sub,map_sub,hr,hd,sub_self,sub_zero]
  have h2 (x) : P (d x) = 0 := by rw [hp,hd,map_zero,sub_zero,hr,sub_self]
  refine ⟨Z.comp r + r.comp (Z.comp P),fun x => ?_⟩
  obtain ⟨y,hy⟩ := hb _ (h1 x)
  change Z x = d (Z (r x) + r (Z (P x))) + (Z (r (d x)) + r (Z (P (d x))))
  rw [h2,map_zero,map_zero,add_zero,map_add,hz,← hy,hr,hy,hp,map_sub,map_sub]
  abel

end Algebra

variable {p : ℕ} [Fact p.Prime] {I J : Type} {w : I → PosReal} {u : J → PosReal}

abbrev EndSpace (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) :=
  WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w

def cutoffMap (H : Module.End ℂ_[p] (WeightedC0 p I w)) (s : Finset I) : EndSpace p w :=
  ∑ i ∈ s, (WeightedC0.coordCLM i).smulRight (H (Toric.pt w i))

theorem cutoffMap_apply (H : Module.End ℂ_[p] (WeightedC0 p I w)) (s : Finset I)
    (x : WeightedC0 p I w) : cutoffMap H s x = H (truncProj s x) := by
  have he : truncProj s x = ∑ i ∈ s, x i • Toric.pt w i := by
    apply WeightedC0.ext
    intro i
    rw [truncProj_apply,WeightedC0.sum_apply]
    by_cases hi : i ∈ s
    · rw [sum_eq_single_of_mem i hi]
      · simp [hi,WeightedC0.smul_apply,pt_apply]
      · intro k _ hk
        simp [WeightedC0.smul_apply,pt_apply,hk.symm]
    rw [ite_eq_right hi]
    symm
    exact sum_eq_zero fun k hk => by
      have hne : i ≠ k := fun he => hi (he.symm ▸ hk)
      simp [WeightedC0.smul_apply,pt_apply,hne]
  rw [he,map_sum,cutoffMap,sum_apply]
  refine sum_congr rfl fun i _ => ?_
  exact (map_smul H _ _).symm

theorem trace_cutoff {V : EndSpace p w} (hv : IsNuclear V)
    {s : ℕ → Finset I} (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => nuclearTrace (V.comp (truncProj (s n)))) atTop (𝓝 (nuclearTrace V)) := by
  have he (n : ℕ) : nuclearTrace (V.comp (truncProj (s n))) =
      ∑ i ∈ s n, matrixEntry V i i := by
    rw [nuclearTrace_comp_comm hv,nuclearTrace_truncProj_comp,Matrix.trace]
    exact Finset.sum_coe_sort (s n) (fun i => matrixEntry V i i)
  simp_rw [he]
  exact hv.summable_diag.hasSum.comp hs

theorem trace_anticommute {D Z V : EndSpace p w} (hv : IsNuclear V)
    (hd : ∀ x, D (D x) = 0) (hz : ∀ x, D (Z x) = Z (D x))
    (hc : ∀ x, V (D x) = -D (V x))
    {s : ℕ → Finset I} (hs : Tendsto s atTop atTop)
    (hcut : ∀ n x, D (truncProj (s n) x) = truncProj (s n) (D x))
    (hb : ∀ n x, D x = 0 → ∃ y, D y = Z (truncProj (s n) x)) :
    nuclearTrace (V.comp Z) = 0 := by
  have he (n : ℕ) : nuclearTrace ((V.comp Z).comp (truncProj (s n))) = 0 := by
    let R := Z.comp (truncProj (s n))
    have hr (x) : D (R x) = R (D x) := by
      simp only [R,ContinuousLinearMap.comp_apply,hz,hcut]
    obtain ⟨H,hH⟩ := null_homotopy D.toLinearMap R.toLinearMap hd hr (hb n)
    let B := cutoffMap H (s n)
    have eq : (V.comp Z).comp (truncProj (s n)) =
        (V.comp B).comp D - D.comp (V.comp B) := by
      apply ContinuousLinearMap.ext
      intro x
      change V (Z (truncProj (s n) x)) = V (B (D x)) - D (V (B x))
      have h : Z (truncProj (s n) x) = D (B x) + B (D x) := by
        simp only [B,cutoffMap_apply]
        rw [← hcut n]
        have hi : truncProj (s n) (truncProj (s n) x) = truncProj (s n) x := by
          apply WeightedC0.ext
          intro i
          simp only [truncProj_apply]
          split <;> rfl
        have h := hH (truncProj (s n) x)
        change Z (truncProj (s n) (truncProj (s n) x)) = _ at h
        rw [hi] at h
        exact h
      rw [h,map_add,hc,sub_eq_add_neg,add_comm]
    have hn := hv.comp_right B
    rw [eq,nuclearTrace_sub (hn.comp_right D) (hn.comp_left D),
      nuclearTrace_comp_comm hn,sub_self]
  have ht := trace_cutoff (hv.comp_right Z) hs
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/- Projected cycles mapping to zero in the saturated target are boundaries.
   The chosen section of the target need not commute with the branch. -/
theorem saturated_trace {D P T G : EndSpace p w} (hT : IsNuclear T)
    (A : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J u)
    (L : WeightedC0 p J u →L[ℂ_[p]] WeightedC0 p I w)
    (Q : EndSpace p u) (hd : ∀ x, D (D x) = 0)
    (hp : ∀ x, D (P x) = P (D x)) (ht : ∀ x, T (D x) = D (T x))
    (hg : ∀ x, G (D x) = -D (G x)) (hgp : ∀ x, G (P x) = P (G x))
    (hA : ∀ x, A (D x) = 0) (hL : ∀ y, D (L y) = 0)
    (hGL : ∀ y, G (L y) = L y)
    (hQ : ∀ x, A (P x) = Q (A x)) (htp : ∀ x, T (P x) = P (T x))
    {s : ℕ → Finset I} (hs : Tendsto s atTop atTop)
    (hcut : ∀ n x, D (truncProj (s n) x) = truncProj (s n) (D x))
    (hex : ∀ n x, D x = 0 → ∃ y, D y = P (truncProj (s n) x - L (A (truncProj (s n) x)))) :
    nuclearTrace (P.comp (T.comp G)) = nuclearTrace (Q.comp (A.comp (T.comp L))) := by
  let Z := P - (P.comp L).comp A
  have hz (x) : Z x = P x - P (L (A x)) := rfl
  have hdZ (x) : D (Z x) = Z (D x) := by
    simp only [hz,map_sub,hp,hL,hA,map_zero]
  have hb (n x) (hx : D x = 0) : ∃ y, D y = Z (truncProj (s n) x) := by
    rw [hz,← map_sub]
    exact hex n x hx
  have hc (x) : (T.comp G) (D x) = -D ((T.comp G) x) := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hg,map_neg,ht]
  have hn := hT.comp_right G
  have he := trace_anticommute hn hd hdZ hc hs hcut hb
  have heq : (T.comp G).comp Z =
      (T.comp G).comp P - ((T.comp G).comp (P.comp L)).comp A := by
    apply ContinuousLinearMap.ext
    intro x
    change (T.comp G) (Z x) = (T.comp G) (P x) - (T.comp G) (P (L (A x)))
    rw [hz,map_sub]
  rw [heq,nuclearTrace_sub (hn.comp_right P) ((hn.comp_right (P.comp L)).comp_right A),
    nuclearTrace_comp_comm hn P,nuclearTrace_comp_comm (hn.comp_right (P.comp L)) A,
    sub_eq_zero] at he
  rw [he]
  congr 1
  apply ContinuousLinearMap.ext
  intro y
  change A (T (G (P (L y)))) = Q (A (T (L y)))
  rw [hgp,hGL,htp,hQ]

end GpFruit.Silent.Tate
end
end

/- RankSaturation -/
section
section
open Finset GammaDwork MvPolynomial GpFruit.Fiber GpFruit.Silent.Tate GpFruit.Thin.Ordered
open GpFruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A J B : Type} [LinearOrder A] [Fintype A]
  [Fintype J] [Fintype B] {d k : ℕ}

abbrev FiniteChains (p : ℕ) [Fact p.Prime] (A J : Type) :=
  Ordered.Chains A J (MvPolynomial J ℂ_[p])

def embed (p : ℕ) [Fact p.Prime] (A J : Type) [Fintype A] :
    FiniteChains p A J →ₗ[ℂ_[p]] Total p A J where
  toFun x := ∑ s, put s (Shell.evaluate p A J (x s))
  map_add' x y := by simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

lemma face_embed (s : Finset A) (x : FiniteChains p A J) :
    get s (embed p A J x) = Shell.evaluate p A J (x s) := by
  change get s (∑ t, put t (Shell.evaluate p A J (x t))) = _
  rw [map_sum,sum_eq_single s]
  · rw [get_put]
  · intro t _ ht
    exact get_put_ne ht.symm _
  · simp

lemma embed_inj : Function.Injective (embed p A J) := by
  intro x y h
  funext s
  apply evaluate_inj p A J
  rw [← face_embed,← face_embed,h]

lemma eval_atoms {L M : Shell.Poly p A J →ₗ[ℂ_[p]] Shell.Space p A J}
    (h : ∀ e m, L (Shell.atom p e m) = M (Shell.atom p e m)) (x : Shell.Poly p A J) :
    L x = M x := by
  obtain ⟨u,rfl⟩ := (Words.assemble A J ℂ_[p]).surjective x
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single z a =>
    obtain ⟨e,m⟩ := z
    have he : Finsupp.single (e,m) a = a • Tate.unitVec ℂ_[p] (e,m) := by
      rw [Tate.unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,Words.assemble_unit,← Shell.atom,map_smul,map_smul,h]

set_option maxHeartbeats 650000 in
lemma eval_edge (i : A) (x : Shell.Poly p A J) :
    Shell.evaluate p A J (Ordered.edge X i x) = Shell.insertOp p i (Shell.evaluate p A J x) := by
  let L : Module.End ℂ_[p] (Shell.Poly p A J) :=
    (Ordered.edge (X : J → MvPolynomial J ℂ_[p]) i).restrictScalars ℂ_[p]
  refine eval_atoms (p := p) (A := A) (J := J)
    (L := (Shell.evaluate p A J).comp L)
    (M := (Shell.insertOp p (J := J) i).toLinearMap.comp (Shell.evaluate p A J)) ?_ x
  intro e m
  change Shell.evaluate p A J (Ordered.edge X i (Shell.atom p e m)) =
    Shell.insertOp p i (Shell.evaluate p A J (Shell.atom p e m))
  rw [Shell.evaluate_atom,Shell.insert_basis,Shell.atom,map_smul,Ordered.edge_word,
    Shell.atom_insert,map_sum]
  simp only [Shell.evaluate_atom]

lemma eval_C (a : ℂ_[p]) (x : Shell.Poly p A J) :
    Shell.evaluate p A J (C (σ := J) a • x) = a • Shell.evaluate p A J x := by
  rw [show C (σ := J) a = algebraMap ℂ_[p] (MvPolynomial J ℂ_[p]) a from rfl,
    IsScalarTower.algebraMap_smul,map_smul]

theorem embed_boundary (x : FiniteChains p A J) :
    boundary p A J (embed p A J x) = embed p A J (Ordered.D X x) := by
  apply ext
  intro s
  rw [get_boundary,face_embed,Ordered.D,Tensor.component,map_sum]
  apply sum_congr rfl
  intro i _
  split
  · rw [map_zero]
  · have hs : parity (MvPolynomial J ℂ_[p]) i s = C (parity ℂ_[p] i s) := by
      simp only [Fiber.Koszul.parity,map_pow,map_neg,map_one]
    rw [hs,eval_C,eval_edge,face_embed]

def mask (p : ℕ) [Fact p.Prime] (A : Type) [Fintype A] [LinearOrder A] (c : J) :
    CubeOp p A J J :=
  Silent.Tate.signed 1 (fun s => Tensor.relabel p J (Ordered.fill c s))

lemma get_mask (s : Finset A) (c : J) (x : Total p A J) :
    get s (mask p A c x) = Tensor.relabel p J (Ordered.fill c s) (get s x) := by
  have h := get_signed (1 : Equiv.Perm A)
    (fun t => Tensor.relabel p J (Ordered.fill c t)) s x
  rw [← Tensor.send_image,Digits.send_one,Digits.twist_one,one_smul] at h
  exact h

lemma eval_turn (σ : Equiv.Perm A) (c : J) (s : Finset A) (x : Shell.Poly p A J) :
    Shell.evaluate p A J (Ordered.mapWord (MvPolynomial J ℂ_[p]) (Ordered.turn σ c s) x) =
      reorder σ (Tensor.relabel p J (Ordered.fill c s) (Shell.evaluate p A J x)) := by
  refine eval_atoms
    (L := (Shell.evaluate p A J).comp
      ((Ordered.mapWord (MvPolynomial J ℂ_[p]) (Ordered.turn σ c s)).restrictScalars ℂ_[p]))
    (M := ((reorder σ).comp (Tensor.relabel p J (Ordered.fill c s))).toLinearMap.comp
      (Shell.evaluate p A J)) ?_ x
  intro e m
  change Shell.evaluate p A J (Ordered.mapWord (MvPolynomial J ℂ_[p]) (Ordered.turn σ c s) (Shell.atom p e m)) =
    reorder σ (Tensor.relabel p J (Ordered.fill c s) (Shell.evaluate p A J (Shell.atom p e m)))
  rw [Shell.evaluate_atom,Tensor.relabel_basis,reorder_basis,Shell.atom,map_smul,
    Ordered.map_word,← Shell.atom,Shell.evaluate_atom]
  rfl

lemma embed_action (σ : Equiv.Perm A) (c : J) (x : FiniteChains p A J) :
    Silent.Tate.action σ (mask p A c (embed p A J x)) = embed p A J (Ordered.spin _ σ c x) := by
  apply ext
  intro t
  obtain ⟨s,rfl⟩ : ∃ s : Finset A, s.image σ = t :=
    ⟨t.image σ.symm,by simp [image_image,Function.comp_def]⟩
  have hs : twist (MvPolynomial J ℂ_[p]) σ s = C (twist ℂ_[p] σ s) := by
    simp only [twist,map_prod,apply_ite C,map_neg,map_one]
  rw [Silent.Tate.action,get_signed,get_mask,face_embed,face_embed,Ordered.spin_at,hs,eval_C,eval_turn]

variable (e : A ≃ Fin d ⊕ Fin k)

def marked (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (c : J) : CubeOp p A J J :=
  (projector (markedAction e) (markSign p d k)).comp (mask p A c)

theorem embed_marked (c : J) (x : FiniteChains p A J) :
    marked p e c (embed p A J x) = embed p A J (Ordered.avg ℂ_[p] e c x) := by
  have h (a : ℂ_[p]) (z : FiniteChains p A J) :
      embed p A J (C (σ := J) a • z) = a • embed p A J z := by
    rw [show C (σ := J) a = algebraMap ℂ_[p] (MvPolynomial J ℂ_[p]) a from rfl,
      IsScalarTower.algebraMap_smul,map_smul]
  rw [marked,ContinuousLinearMap.comp_apply,projector,Nuclear.average_apply,
    Ordered.avg_apply,h,map_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  have hs : Ordered.sign (MvPolynomial J ℂ_[p]) g = C (markSign p d k g) := by
    change _ = C (σ := J) ((Equiv.Perm.sign g.1 : ℤ) : ℂ_[p])
    rw [map_intCast]
    rfl
  rw [characterAction,ContinuousLinearMap.smul_apply,embed_action,Ordered.act,
    LinearMap.smul_apply,hs,h]
  rfl

end GpFruit.Rank.Facial
end
end

section
open Finset GammaDwork MvPolynomial GpFruit.Fiber GpFruit.Silent.Tate GpFruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A J B : Type} [LinearOrder A] [Fintype A]
    [Fintype J] [Fintype B] {d k : ℕ}

def ground (p : ℕ) [Fact p.Prime] (A : Type) [Fintype A] (c : J) : CubeOp p A J J :=
  (put ∅).comp ((Shell.P p A c).comp (get ∅))

lemma ground_apply (c : J) (x : Total p A J) : ground p A c x = put ∅ (Shell.P p A c (get ∅ x)) :=
  rfl

lemma boundary_sub (c : J) (x : Total p A J) :
    boundary p A J (x - ground p A c x) = boundary p A J x := by
  rw [map_sub,ground_apply,boundary_ground,sub_zero]

lemma ground_zero (c : J) (x : Total p A J) : ground p A c (boundary p A J x) = 0 := by
  rw [ground_apply,ground_boundary,map_zero]

lemma clear_zero (c : J) (x : Total p A J) :
    Shell.W p A c (get ∅ (x - ground p A c x)) = 0 := by
  rw [ground_apply,map_sub,get_put,map_sub,Shell.W_P,sub_self]

lemma finite_cut (n : ℕ) (x : Total p A J) :
    ∃ z, embed p A J z = truncProj (cutoff A J n) x := by
  choose z hz using fun s => polynomial_cut n s (get s x)
  refine ⟨z,ext fun s => ?_⟩
  rw [face_embed,get_cut,hz]

lemma cut_put (n : ℕ) (s : Finset A) (x : Shell.Space p A J) :
    truncProj (cutoff A J n) (put s x) = put s (blockCut p n s x) := by
  apply ext
  intro t
  rw [get_cut]
  by_cases ht : t = s
  · subst t
    rw [get_put,get_put]
  rw [get_put_ne ht,get_put_ne ht,map_zero]

lemma finite_sub (n : ℕ) (c : J) (x : Total p A J) :
    ∃ z, embed p A J z = truncProj (cutoff A J n) x -
        ground p A c (truncProj (cutoff A J n) x) := by
  obtain ⟨z,hz⟩ := finite_cut n (x - ground p A c x)
  refine ⟨z,?_⟩
  rw [hz,map_sub,ground_apply,ground_apply,cut_put,get_cut,project_cut]

variable (e : A ≃ Fin d ⊕ Fin k)

lemma atom_face (s : Finset A) (w : A → J) (u : J →₀ ℕ) :
    embed p A J (Pi.single s (Shell.atom p w u)) = basis p (s,w) u := by
  rw [← put_basis]
  apply ext
  intro t
  rw [face_embed]
  by_cases ht : t = s
  · subst t
    rw [Pi.single_eq_same,Shell.evaluate_atom,get_put]
  rw [Pi.single_eq_of_ne ht,map_zero,get_put_ne ht]

/- Equality of the two bounded operators follows from the polynomial
chain identity on all coordinate vectors, with no choice of a norm
for a homotopy on the infinite sum. -/
theorem marked_chain (c : J) (x : Total p A J) :
    boundary p A J (marked p e c x) = marked p e c (boundary p A J x) := by
  have h : (boundary p A J).comp (marked p e c) = (marked p e c).comp (boundary p A J) := by
    apply ext_basis
    rintro ⟨s,w⟩ u
    rw [← atom_face,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      embed_marked,embed_boundary,embed_boundary,embed_marked,Ordered.avg_chain]
  exact DFunLike.congr_fun h x

def remainder (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (c : J) : CubeOp p A J J :=
  (marked p e c).comp (1 - ground p A c)

lemma remainder_apply (c : J) (x : Total p A J) :
    remainder p e c x = marked p e c (x - ground p A c x) := rfl

theorem remainder_chain (c : J) (x : Total p A J) :
    boundary p A J (remainder p e c x) = remainder p e c (boundary p A J x) := by
  rw [remainder_apply,marked_chain,boundary_sub,remainder_apply,ground_zero,sub_zero]

theorem truncated_exact (hd : d < Fintype.card B) (n : ℕ) (x : Total p A (Option B))
    (hx : boundary p A _ x = 0) :
    ∃ y, boundary p A _ y = remainder p e none (truncProj (cutoff A (Option B) n) x) := by
  obtain ⟨z,hz⟩ := finite_sub n none x
  have hD : Ordered.D X z = 0 := by
    apply embed_inj (p := p)
    rw [← embed_boundary,hz,boundary_sub,boundary_cut,hx,map_zero,map_zero]
  have hW : Words.chart A X none (z ∅) = 0 := by
    apply evaluate_inj p A _
    rw [← Shell.W_evaluate,← face_embed,hz,clear_zero,map_zero]
  obtain ⟨y,hy⟩ := Ordered.avg_boundary e hd z hD hW
  refine ⟨embed p A _ y,?_⟩
  rw [embed_boundary,hy,← embed_marked,hz,remainder_apply]

end GpFruit.Rank.Facial
end
end
end

/- RankTrace -/
section
open GammaDwork Finset Equiv GpFruit.Silent.Tate GpFruit.Fiber
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A J : Type} [Fintype A] [LinearOrder A] [Fintype J]
  {τ : Perm J} {q : ℂ_[p]} {a : J → ℂ_[p]}

/- Every input letter of a padded relation has the same column.
Hence replacing all those letters by a single fixed symbol has
no effect on the branch, even with a nonzero translation. -/
omit [LinearOrder A] in
lemma common_mask (σ : Perm A) (τ : Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (c : J) (U : Operator p J J) (V : Operator p Unit J) (s : Finset A) (x : Shell.Space p A J) :
    common σ τ hq ha (onRows U ((relation c).pad V) s)
      (Tensor.relabel p J (Ordered.fill c s) x) =
        common σ τ hq ha (onRows U ((relation c).pad V) s) x := by
  let T := onRows U ((relation c).pad V) s
  let F := common σ τ hq ha T
  have he : F.comp (Tensor.relabel p J (Ordered.fill c s)) = F := by
    have hf : Semilinear F τ q a := common_var _ _ _ _ _
    refine semilinear_ext ?_ hf ?_
    · intro j y
      rw [ContinuousLinearMap.comp_apply,Tensor.relabel_var,hf j,ContinuousLinearMap.comp_apply]
    intro w
    rw [ContinuousLinearMap.comp_apply,Tensor.relabel_basis]
    have h (i : A) : T i (basis p (Ordered.fill c s w i) 0) = T i (basis p (w i) 0) := by
      by_cases hi : i ∈ s
      · simp only [T,onRows,hi,ite_true,← Tensor.odd_pad,Tensor.odd,
          ContinuousLinearMap.comp_apply,Tensor.relabel_basis]
      · rw [Ordered.fill,ite_eq_right hi]
    unfold F common
    rw [branch_constant,branch_constant]
    exact congrArg (fun z : A → Coeffs p J J =>
      Silent.Tate.diagonal (rowProduct (B := fun _ => J) σ z)) (funext h)
  exact DFunLike.congr_fun he x

theorem assembled_mask (σ : Perm A) (τ : Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (c : J) (U : Operator p J J) (V : Operator p Unit J) :
    (assembled σ τ hq ha U ((relation c).pad V)).comp (mask p A c) =
      assembled σ τ hq ha U ((relation c).pad V) := by
  apply ext_put
  intro s x
  rw [ContinuousLinearMap.comp_apply,mask,signed_one,assembled,signed_put,signed_put,
    common_mask]

lemma assembled_ground (σ : Perm A) (τ : Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (U V : Operator p J J) (x : Shell.Space p A J) :
    assembled σ τ hq ha U V (degreeSign (put ∅ x)) =
      put ∅ (common σ τ hq ha (fun _ => U) x) := by
  rw [degreeSign_put,card_empty,pow_zero,one_smul,assembled,signed_put]
  have he : onRows U V (∅ : Finset A) = fun _ => U := by funext i; simp [onRows]
  simp [twist,Digits.send,he]

omit [LinearOrder A] in
lemma common_nuclear (σ : Perm A) (τ : Perm J) (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (U : Operator p J J) :
    IsNuclear (common σ τ hq.le ha (fun _ => U)) :=
  (branch_trace τ (fun e => Silent.Tate.diagonal (productColumns (B := fun _ => J) σ
    (fun _ x => U (basis p x 0)) e)) hq ha).1

theorem trace_ground (σ : Perm A) (τ : Perm J) (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (U V : Operator p J J) (c : J) :
    nuclearTrace (((assembled σ τ hq.le ha U V).comp degreeSign).comp (ground p A c)) =
      nuclearTrace ((Shell.P p A c).comp
        ((common σ τ hq.le ha (fun _ => U)).comp (Shell.P p A c))) := by
  let P := Shell.P p A c
  let C := common σ τ hq.le ha (fun _ => U)
  let L := (put (∅ : Finset A)).comp (C.comp P)
  let R := P.comp (get (∅ : Finset A))
  have hn : IsNuclear C := common_nuclear σ τ hq ha U
  have hl : IsNuclear L := (hn.comp_right P).comp_left _
  have he : ((assembled σ τ hq.le ha U V).comp degreeSign).comp (ground p A c) = L.comp R := by
    apply ContinuousLinearMap.ext
    intro x
    have hi : P (P (get ∅ x)) = P (get ∅ x) := DFunLike.congr_fun (Shell.P_sq p A c) _
    simp only [ContinuousLinearMap.comp_apply,ground_apply,assembled_ground,L,R]
    exact congrArg (fun y => put (∅ : Finset A) (C y)) hi.symm
  rw [he,nuclearTrace_comp_comm hl]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  change P (get (∅ : Finset A) (put ∅ (C (P x)))) = P (C (P x))
  rw [get_put]

variable {B : Type} [Fintype B] {d k : ℕ}
  {π : Perm (Option B)} {b : Option B → ℂ_[p]}
  {U : Operator p (Option B) (Option B)} {V : Operator p Unit (Option B)}

set_option maxHeartbeats 700000 in
theorem compare (e : A ≃ Fin d ⊕ Fin k) (hd : d < Fintype.card B)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖b j‖ ≤ 1) (hu : Semilinear U π q b)
    (hv : Semilinear V π q b)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x)) :
    let T := assembled (1 : Perm A) π hq.le ha U ((relation none).pad V)
    let Q := projector (E := Option B) (J := Option B) (markedAction e) (markSign p d k)
    nuclearTrace (Q.comp (T.comp degreeSign)) =
      nuclearTrace (Q.comp ((T.comp degreeSign).comp (ground p A none))) := by
  intro T Q
  let D := boundary p A (Option B)
  let F := T.comp degreeSign
  let E := ground p A (none : Option B)
  have hn : IsNuclear T := assembled_nuclear 1 π hq ha _ _
  have hf : IsNuclear F := hn.comp_right _
  have hc (x) : F (D x) = -D (F x) := by
    change T (degreeSign (boundary p A _ x)) = -D (T (degreeSign x))
    rw [anti,map_neg]
    exact congrArg Neg.neg (chain 1 hq.le ha hu hv h (degreeSign x)).symm
  have hz := trace_anticommute hf (square (p := p) (A := A) (B := B))
    (remainder_chain e none) hc (cutoff_top A _) boundary_cut (truncated_exact e hd)
  have hg : T.comp degreeSign = degreeSign.comp T := signed_grade _ _
  have ht : Q.comp T = T.comp Q :=
    projector_assembled _ _ hq.le ha hu ((relation none).pad_semilinear hv)
  have hqg : Q.comp degreeSign = degreeSign.comp Q := by
    apply ContinuousLinearMap.ext
    intro x
    refine Nuclear.average_commute
      (characterAction (E := Option B) (J := Option B) (markedAction e) (markSign p d k))
      (characterAction (markedAction e) (markSign p d k))
      (degreeSign : CubeOp p A (Option B) (Option B)).toLinearMap ?_ x
    intro g y
    change markSign p d k g • Silent.Tate.action (markedAction e g) (degreeSign y) =
      degreeSign (markSign p d k g • Silent.Tate.action (markedAction e g) y)
    rw [map_smul]
    exact congrArg (markSign p d k g • ·)
      (DFunLike.congr_fun (signed_grade (markedAction e g)
        (fun _ => (reorder (markedAction e g) : Operator p (A → Option B) (Option B)))) y)
  have hm : T.comp (mask p A none) = T := assembled_mask _ _ hq.le ha _ _ _
  have hfm (x : Total p A (Option B)) : F (marked p e none x) = Q (F x) := by
    change T (degreeSign (Q (mask p A none x))) = Q (T (degreeSign x))
    have eq₁ (z) : degreeSign (Q z) = Q (degreeSign z) := DFunLike.congr_fun hqg.symm z
    have eq₂ (z) : T (Q z) = Q (T z) := DFunLike.congr_fun ht.symm z
    have eq₃ (z) : T (degreeSign z) = degreeSign (T z) := DFunLike.congr_fun hg z
    have eq₄ (z) : T (mask p A none z) = T z := DFunLike.congr_fun hm z
    rw [eq₁,eq₂,eq₃,eq₄,eq₃]
  have he : F.comp (remainder p e none) = Q.comp F - Q.comp (F.comp E) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply,remainder_apply,hfm,map_sub,map_sub]
    rfl
  rw [he,nuclearTrace_sub (hf.comp_left Q) ((hf.comp_right E).comp_left Q),
    sub_eq_zero] at hz
  exact hz

variable [DecidableEq B]

set_option maxHeartbeats 700000 in
theorem super_saturated (e : A ≃ Fin d ⊕ Fin k) (hd : d < Fintype.card B)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖b j‖ ≤ 1) (hu : Semilinear U π q b)
    (hv : Semilinear V π q b)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x)) :
    (∑ g, markSign p d k g * superTrace (markedAction e g) π hq.le ha U ((relation none).pad V)) /
        (Fintype.card (Marks d k) : ℂ_[p]) =
      (∑ g, markSign p d k g * nuclearTrace ((Shell.P p A none).comp
        ((common (markedAction e g) π hq.le ha (fun _ => U)).comp (Shell.P p A none)))) /
        (Fintype.card (Marks d k) : ℂ_[p]) := by
  have hn := assembled_nuclear (1 : Perm A) π hq ha U ((relation none).pad V)
  have hf := hn.comp_right degreeSign
  have ho := (relation (none : Option B)).pad_semilinear hv
  refine Eq.trans ?_ ((compare e hd hq ha hu hv h).trans ?_)
  · refine Eq.trans ?_ (projected_trace (markedAction e) (markSign p d k) hf).symm
    refine congrArg (fun z : ℂ_[p] => z / (Fintype.card (Marks d k) : ℂ_[p])) ?_
    refine sum_congr rfl fun g _ => congrArg (markSign p d k g * ·) ?_
    exact (trace_assembled (markedAction e g) π hq ha U ((relation none).pad V)).symm.trans
      (action_trace (markedAction e g) hq.le ha hu ho).symm
  · refine (projected_trace (markedAction e) (markSign p d k)
      (hf.comp_right (ground p A none))).trans ?_
    refine congrArg (fun z : ℂ_[p] => z / (Fintype.card (Marks d k) : ℂ_[p])) ?_
    refine sum_congr rfl fun g _ => congrArg (markSign p d k g * ·) ?_
    rw [← ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc,
      action_assembled _ _ hq.le ha hu ho,mul_one]
    exact trace_ground _ π hq ha U ((relation none).pad V) none

omit [LinearOrder A] in
lemma right_projection (c : J) (C : Operator p (A → J) J) (hn : IsNuclear C) :
    nuclearTrace ((Shell.P p A c).comp (C.comp (Shell.P p A c))) =
      nuclearTrace ((Shell.P p A c).comp C) := by
  rw [← ContinuousLinearMap.comp_assoc,nuclearTrace_comp_comm (hn.comp_left (Shell.P p A c))]
  apply congrArg nuclearTrace
  apply ContinuousLinearMap.ext
  intro x
  exact (Shell.splitting p A c).idem (C x)

set_option maxHeartbeats 700000 in
theorem super_projected (e : A ≃ Fin d ⊕ Fin k) (hd : d < Fintype.card B)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖b j‖ ≤ 1) (hu : Semilinear U π q b)
    (hv : Semilinear V π q b)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x)) :
    (∑ g, markSign p d k g * superTrace (markedAction e g) π hq.le ha U ((relation none).pad V)) /
        (Fintype.card (Marks d k) : ℂ_[p]) =
      (∑ g, markSign p d k g * nuclearTrace ((Shell.P p A none).comp
        (common (markedAction e g) π hq.le ha (fun _ => U)))) /
        (Fintype.card (Marks d k) : ℂ_[p]) := by
  refine (super_saturated e hd hq ha hu hv h).trans ?_
  refine congrArg (fun z : ℂ_[p] => z / (Fintype.card (Marks d k) : ℂ_[p])) ?_
  refine sum_congr rfl fun g _ => congrArg (markSign p d k g * ·) ?_
  exact right_projection none _ (common_nuclear (markedAction e g) π hq ha U)

set_option maxHeartbeats 600000 in
theorem super_character (e : A ≃ Fin d ⊕ Fin k) (hd : d < Fintype.card B)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖b j‖ ≤ 1) (hu : Semilinear U π q b)
    (hv : Semilinear V π q b)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x)) :
    (∑ g, Tensor.chi p g * superTrace (Tensor.onRows e g) π hq.le ha U ((relation none).pad V)) =
      ∑ g, Tensor.chi p g * nuclearTrace ((Shell.P p A none).comp
        (common (Tensor.onRows e g) π hq.le ha (fun _ => U))) := by
  simp only [Tensor.chi,div_mul_eq_mul_div,← Finset.sum_div]
  exact super_projected e hd hq ha hu hv h

end GpFruit.Rank.Facial
end
end
