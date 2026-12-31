
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Kernel
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic.Group


/-! Unfold twice through the same intermediate quotient G/(Γ ∩ Gγ).
The domain and the class set can both be infinite. -/
noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open Subgroup
variable {G : Type} [Group G]

abbrev Classes (A : Type) [Group A] := Quotient (MulAction.orbitRel (ConjAct A) A)
abbrev cent (a : G) := centralizer {a}

theorem same_conjugate (a x y : G) :
    x * a * x⁻¹ = y * a * y⁻¹ ↔ x⁻¹ * y ∈ cent a := by
  rw [mem_centralizer_singleton_iff, Commute, SemiconjBy]
  constructor
  · intro h
    calc
      _ = x⁻¹ * (y * a * y⁻¹) * y := by group
      _ = _ := by rw [← h]; group
  · intro h
    calc
      _ = x * (a * (x⁻¹ * y)) * y⁻¹ := by group
      _ = _ := by rw [← h]; group

def conjugate (a : G) (x : G ⧸ cent a) : G :=
  Quotient.liftOn' x (fun y => y * a * y⁻¹)
    (fun u v h => (same_conjugate a u v).mpr (QuotientGroup.leftRel_apply.mp h))

theorem conjugate_injective (a : G) : Function.Injective (conjugate a) := by
  intro x y
  induction x using QuotientGroup.induction_on with
  | _ x =>
    induction y using QuotientGroup.induction_on with
    | _ y => exact fun h => QuotientGroup.eq.mpr ((same_conjugate a x y).mp h)

theorem conjugate_class (c : Classes G) (x : G ⧸ cent c.out) :
    Quotient.mk'' (conjugate c.out x) = c := by
  induction x using QuotientGroup.induction_on with
  | _ x =>
    apply Eq.trans _ (Quotient.out_eq' c)
    exact Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨ConjAct.toConjAct x, rfl⟩)

/-- All elements, grouped by conjugacy class and then parametrized without repetition. -/
def classChart (A : Type) [Group A] : (Σ c : Classes A, A ⧸ cent c.out) ≃ A :=
  Equiv.ofBijective (fun p => conjugate p.1.out p.2) (by
    constructor
    · rintro ⟨c,x⟩ ⟨d,y⟩ h
      change conjugate c.out x = conjugate d.out y at h
      have e := (conjugate_class c x).symm.trans
        ((congrArg (Quotient.mk'' (s₁ := MulAction.orbitRel (ConjAct A) A)) h).trans
          (conjugate_class d y))
      subst d
      exact congrArg (Sigma.mk c) (conjugate_injective c.out h)
    · intro a
      let c : Classes A := Quotient.mk'' a
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' (Quotient.out_eq' c))
      refine ⟨⟨c, QuotientGroup.mk ((ConjAct.ofConjAct g)⁻¹)⟩, ?_⟩
      change (ConjAct.ofConjAct g)⁻¹ * c.out * _ = a
      change ConjAct.ofConjAct g * a * (ConjAct.ofConjAct g)⁻¹ = c.out at hg
      rw [← hg]; group)

def orbitalIntegral (f : G →₀ ℂ) (a : G) : ℂ :=
  ∑' x : G ⧸ cent a, f (conjugate a x)

theorem orbital_summable (f : G →₀ ℂ) (a : G) :
    Summable fun x : G ⧸ cent a => f (conjugate a x) :=
  summable_of_hasFiniteSupport (f.hasFiniteSupport.comp_of_injective (conjugate_injective a))

variable (H : Subgroup G)
abbrev latticeCent (a : H) := H ⊓ cent a.val
abbrev volumeSpace (a : H) := (cent a.val) ⧸ (latticeCent H a).subgroupOf (cent a.val)

def volume (a : H) : ℕ := Nat.card (volumeSpace H a)

theorem finite_volumeSpace [Finite (G ⧸ H)] (a : H) : Finite (volumeSpace H a) := by
  have h : (latticeCent H a).subgroupOf (cent a.val) = H.subgroupOf (cent a.val) := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.property⟩⟩
  unfold volumeSpace
  rw [h]
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  infer_instance

theorem volume_pos [Finite (G ⧸ H)] (a : H) : 0 < volume H a := by
  have := finite_volumeSpace H a
  exact Nat.card_pos

theorem latticeCent_subgroup (a : H) : (latticeCent H a).subgroupOf H = cent a := by
  ext x
  simp only [mem_subgroupOf, latticeCent, mem_inf, x.property, true_and, cent,
    mem_centralizer_singleton_iff, Commute, SemiconjBy, Subtype.ext_iff, coe_mul]

def intermediate (a : H) (x : G ⧸ latticeCent H a) : G :=
  Quotient.liftOn' x (fun y => y * a.val * y⁻¹)
    (fun u v h => (same_conjugate a.val u v).mpr (show u⁻¹ * v ∈ latticeCent H a from QuotientGroup.leftRel_apply.mp h).2)

def diagTerm (f : G →₀ ℂ) (p : (G ⧸ H) × H) : ℂ :=
  f (p.1.out * p.2.val * p.1.out⁻¹)

theorem diag_summable [Finite (G ⧸ H)] (f : G →₀ ℂ) : Summable (diagTerm H f) := by
  let d := fun p : (G ⧸ H) × H => (p.1, p.1.out * p.2.val * p.1.out⁻¹)
  have hi : Function.Injective d := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (mul_right_cancel e)))
  apply summable_of_hasFiniteSupport
  exact ((Set.finite_univ (α := G ⧸ H)).prod f.hasFiniteSupport).preimage
    (f := d) hi.injOn |>.subset (fun p hp => ⟨Set.mem_univ _, hp⟩)

def classRows (a : H) : (G ⧸ H) × (H ⧸ cent a) ≃ (G ⧸ latticeCent H a) :=
  (Equiv.prodCongr (Equiv.refl _) (Quotient.congrRight (by
    rw [latticeCent_subgroup H a]; exact fun _ _ => Iff.rfl))).trans
    (quotientEquivProdOfLE (show latticeCent H a ≤ H from inf_le_left)).symm

theorem classRows_apply (a : H) (f : G →₀ ℂ) (p : (G ⧸ H) × (H ⧸ cent a)) :
    f (intermediate H a (classRows H a p)) = diagTerm H f (p.1, conjugate a p.2) := by
  obtain ⟨x,k⟩ := p
  induction k using QuotientGroup.induction_on with
  | _ k =>
    change f (x.out * k.val * a.val * (x.out * k.val)⁻¹) =
      f (x.out * (k * a * k⁻¹).val * x.out⁻¹)
    simp [mul_assoc]

def centralRows (a : H) : (G ⧸ cent a.val) × volumeSpace H a ≃ (G ⧸ latticeCent H a) :=
  (quotientEquivProdOfLE (show latticeCent H a ≤ cent a.val from inf_le_right)).symm

theorem centralRows_apply (a : H) (p : (G ⧸ cent a.val) × volumeSpace H a) :
    intermediate H a (centralRows H a p) = conjugate a.val p.1 := by
  obtain ⟨x,k⟩ := p
  induction k using QuotientGroup.induction_on with
  | _ k =>
    change conjugate a.val ((x.out * k.val : G) : G ⧸ cent a.val) = conjugate a.val x
    rw [QuotientGroup.mk_mul_of_mem _ k.property]
    exact congrArg _ (Quotient.out_eq' x)

set_option maxHeartbeats 1000000 in
def unfoldChart :
    (Σ c : Classes H, (G ⧸ cent c.out.val) × volumeSpace H c.out) ≃ (G ⧸ H) × H :=
  (Equiv.sigmaCongrRight fun c : Classes H =>
    ((centralRows H c.out).trans (classRows H c.out).symm).trans
      (Equiv.prodComm (G ⧸ H) (H ⧸ cent c.out))).trans
    ((Equiv.sigmaProdDistrib (fun c : Classes H => H ⧸ cent c.out) (G ⧸ H)).symm.trans
      ((Equiv.prodCongr (classChart H) (Equiv.refl _)).trans (Equiv.prodComm _ _)))

def unfolded (f : G →₀ ℂ)
    (p : Σ c : Classes H, (G ⧸ cent c.out.val) × volumeSpace H c.out) : ℂ :=
  f (conjugate p.1.out.val p.2.1)

theorem unfoldChart_apply (f : G →₀ ℂ) :
    diagTerm H f ∘ unfoldChart H = unfolded H f := by
  funext ⟨c,p⟩
  let q := (classRows H c.out).symm (centralRows H c.out p)
  change diagTerm H f (q.1, conjugate c.out q.2) = f (conjugate c.out.val p.1)
  rw [← classRows_apply H c.out f q]
  unfold q
  rw [Equiv.apply_symm_apply, centralRows_apply]

def geometricTerm (f : G →₀ ℂ) (c : Classes H) : ℂ :=
  (volume H c.out : ℂ) * orbitalIntegral f c.out.val

variable [Fintype (G ⧸ H)]

theorem unfolded_summable (f : G →₀ ℂ) : Summable (unfolded H f) := by
  rw [← unfoldChart_apply]
  exact (unfoldChart H).summable_iff.mpr (diag_summable H f)

theorem one_class (f : G →₀ ℂ) (c : Classes H) :
    (∑' p, unfolded H f ⟨c,p⟩) = geometricTerm H f c := by
  rw [((unfolded_summable H f).sigma_factor c).tsum_prod]
  simp only [unfolded, tsum_const, nsmul_eq_mul, tsum_mul_left]
  rfl

theorem geometric_summable (f : G →₀ ℂ) : Summable (geometricTerm H f) := by
  simpa only [one_class] using (unfolded_summable H f).sigma

theorem geometric_unfolding (f : G →₀ ℂ) :
    (∑ x, automorphicKernel H f x x) =
      ∑' c : Classes H, (volume H c.out : ℂ) * orbitalIntegral f c.out.val := by
  calc
    _ = ∑' p, diagTerm H f p := by rw [(diag_summable H f).tsum_prod, tsum_fintype]; rfl
    _ = ∑' p, unfolded H f p := by
      rw [← unfoldChart_apply]; exact ((unfoldChart H).tsum_eq _).symm
    _ = _ := by
      rw [(unfolded_summable H f).tsum_sigma]
      exact tsum_congr (one_class H f)

end LanglandsAutomorphic.TraceMaassSelberg
