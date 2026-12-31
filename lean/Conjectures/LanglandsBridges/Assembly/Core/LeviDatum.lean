import Conjectures.LanglandsBridges.Assembly.Core.LeviCoordinate
open LiuAssembly LiuSynthesis
namespace LiuEisenstein
noncomputable section
attribute [local instance] LeviSection.grp
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [DecidableEq I] (v : I) {Γ M Q : Subgroup (Adeles G K)} {n : ℕ} {D : Chart n}
  {S : LeviSection D Γ M Q} {X : Type} [CommGroup X]
  (R : BorelData (K v) X) (t : X →* ℂˣ)

/-- The same inducing representation, vector and linear functional at every place. -/
structure Realization (S : LeviSection D Γ M Q) where
  P : Type
  [add : AddCommGroup P]
  [mod : Module ℂ P]
  π : Representation ℂ S.L P
  x : P
  ℓ : P →ₗ[ℂ] ℂ
  fix : ∀ u ∈ (M.subgroupOf Q).map S.proj, π u x = x
  coeff : ∀ l, S.φ l = ℓ (π l x)
attribute [local instance] Realization.add Realization.mod

structure LeviDatum (Z : Realization G K S) where
  F : Type
  [grp : Group F]
  N : Subgroup F
  C : Coordinate ((M.subgroupOf Q).map S.proj) N
  Y : Type
  [abel : CommGroup Y]
  B : BorelData N Y
  s : Y →* ℂˣ
  hs : ∀ a, Small N a
  sat : Spherical N id (fun a w => BorelData.eval w (B.polynomial a (hs a)))
    (fun a => Z.π (C.inc a)) s
  loc : ∀ a : Q, a.val ∈ placeGroup G K v → C.inc (C.ev (S.proj a)) = S.proj a
  lift : ∀ g ∈ placeGroup G K v, ∃ a : Q, a.val ∈ placeGroup G K v ∧ a.val⁻¹*g ∈ M
  level : ∀ u ∈ M.subgroupOf Q, u.val v ∈ K v
  shift : Q → (Fin n → ℤ)
  δ : F →* ℂˣ
  trivial : ∀ u ∈ N, δ u = 1
  monomial : ∀ a : Q, a.val ∈ placeGroup G K v → ∀ x : D.Ω,
    (S.twist x (S.proj a) : ℂ) = (δ (C.ev (S.proj a))).val * ∏ j, x.val j ^ shift a j
  borel : ∀ (q : Q) (b : B.B), C.ev (S.proj q) = b.val →
    ∃ c : R.B, c.val = q.val v ∧
      R.weight c * t (R.degree c) = δ b.val * (B.weight b * s (B.degree b))

attribute [local instance] LeviDatum.grp LeviDatum.abel
variable {Z : Realization G K S} (A : LeviDatum G K v R t Z)

set_option maxHeartbeats 1800000
include A in
theorem parabolic_vector (q : Q) :
    R.vector t (q.val v) = (A.δ (A.C.ev (S.proj q))).val *
      A.B.vector A.s (A.C.ev (S.proj q)) := by
  let e := A.C.ev.comp S.proj
  obtain ⟨b,hb⟩ := A.B.iw (e q)
  obtain ⟨u,hu,h⟩ := A.C.inside _ hb
  have he : e u = b.val⁻¹ * e q := by
    change A.C.ev (S.proj u) = _
    rw [h,A.C.retract]
  have hq : e (q*u⁻¹) = b.val := by rw [map_mul,map_inv,he,mul_inv_rev,inv_inv,mul_inv_cancel_left]
  obtain ⟨c,hc,hw⟩ := A.borel _ b hq
  have hv := R.vector_formula t c _ (A.level _ hu)
  have hcu : c.val * u.val v = q.val v := by
    rw [hc]
    change (q.val v * (u.val v)⁻¹) * u.val v = _
    exact inv_mul_cancel_right _ _
  rw [hcu] at hv
  have hl := A.B.vector_formula A.s b _ hb
  rw [mul_inv_cancel_left] at hl
  have hd : A.δ (e q) = A.δ b.val := by
    have hz := A.trivial _ hb
    rwa [map_mul,map_inv,inv_mul_eq_one,eq_comm] at hz
  change _ = (A.δ (e q)).val * A.B.vector A.s (e q)
  rw [hv,hl,hd]
  exact congrArg Units.val hw

include A in
theorem LeviDatum.build : ∃ W : LocalLevi S (placeGroup G K v),
    Nonempty (Restriction G K v W R t) := by
  let a (q : Q) := A.C.ev (S.proj q)
  let W : LocalLevi S (placeGroup G K v) := {
    lift := A.lift
    shift := A.shift
    factor := fun q => (A.δ (a q)).val
    monomial := A.monomial
    coeff := fun q => Coordinate.scalar A.B A.s A.hs (a q)
    eigen := by
      intro q hq
      have h := A.C.coefficient A.B A.s A.hs Z.π Z.x Z.ℓ Z.fix A.sat (a q)
      rw [show A.C.inc (a q) = S.proj q from A.loc _ hq] at h
      rw [show S.φ = _ from funext Z.coeff]
      exact h }
  have hn (u : Q) (hu : u ∈ M.subgroupOf Q) : a u ∈ A.N :=
    A.C.extract _ ⟨u,hu,rfl⟩
  refine ⟨W,⟨⟨fun l => A.B.vector A.s (A.C.ev l),?_,?_,?_,?_⟩⟩⟩
  · rw [map_one,A.B.vector_one]
  · intro u hu l
    rw [map_mul,A.B.vector_right _ _ (hn u hu)]
  · intro q hq
    have h := A.C.principal A.B A.s A.hs (a q)
    rw [show A.C.inc (a q) = S.proj q from A.loc _ hq] at h
    exact h
  · intro u hu q _
    have h := parabolic_vector G K v R t A (u*q)
    rw [map_mul,map_mul,map_mul,A.trivial _ (hn u hu),one_mul] at h
    rw [map_mul]
    exact h
end
end LiuEisenstein
#print axioms LiuEisenstein.LeviDatum.build
