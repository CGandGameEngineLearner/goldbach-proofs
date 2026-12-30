import IntrinsicInertia
import MonodromyFlags
import InertialOrder
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} {d : DualDegreeData k D η}
  {C : PinnedAction D}
  {v : Place F} {p : PlaceLift v} {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s : GlobalLabel F ℓ ι B} {t : TameSystem p ℓ}
  {Q : LocalWD p.frame (localDual B p)}



def UniformFlags (d : DualDegreeData k D η) (C : PinnedAction D)
    (p : PlaceLift v) (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)
    (Q : LocalWD p.frame (localDual B p)) : Prop :=
  ∃ (P : LocalWD p.frame (localDual B p)) (g : B.G),
    WDRestriction s p t P ∧ g.val ∈ B.J ∧
    (∀ w, g * (show B.G from P.r w) * g⁻¹ =
      d.shiftedWeil p C (Reynolds.based_orbit D).generates Q.r w) ∧
    conjMap g.val P.N = Q.N ∧
    ∃ k : ℕ, 0 < k ∧ ∀ a : p.frame.degree.ker, tameValue t ι a ≠ 0 →
      ∀ m : ℕ, 0 < m →
        sameFlags (conjMap g.val (((s.inertiaRep p a)^(k*m)).val.val) - 1) Q.N

theorem uniform_flags (h : FullDegreeAgreement d C p s t Q) :
    UniformFlags d C p s t Q := by
  obtain ⟨P,⟨hp,⟨g,hg,hw,hn⟩,_⟩,_⟩ := h
  let R := P.r.comp p.frame.degree.ker.subtype
  have : Finite R.range := P.inertiaFinite
  let k := Nat.card R.range
  have hk : 0 < k := Nat.card_pos
  refine ⟨P,g,hp,hg,hw,hn,k,hk,?_⟩
  intro a ha m hm
  have he : (R a)^k = 1 := congrArg Subtype.val (show (R.rangeRestrict a)^k = 1 from pow_card_eq_one')
  have hz : P.r (a^(k*m)).val = 1 := by
    change R (a^(k*m)) = 1
    rw [map_pow,pow_mul,he,one_pow]
  obtain ⟨_,l,hl,_,hr⟩ := hp
  have e := hr (a^(k*m))
  rw [hz] at e
  change (s.inertiaRep p (a^(k*m))).val.val = 1 * _ at e
  rw [one_mul,map_pow] at e
  rw [e,conjugate_truncated,hn]
  exact exp_flags _ Q.nilpotent _ (tame_pow_nonzero p t a ha _ (Nat.mul_pos hk hm).ne') l hl

#print axioms uniform_flags
