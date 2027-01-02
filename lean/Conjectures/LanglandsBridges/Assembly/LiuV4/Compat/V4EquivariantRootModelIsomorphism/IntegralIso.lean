-- Adapted from the community proof Conjectures.LanglandsBridges.V4EquivariantRootModelIsomorphism.IntegralIso in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 3ee8ebf63f5efeaddd3e3e29d75a0118b25351ae.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.Transport
namespace TwoPins
noncomputable section
open MvPolynomial Orbit4 PinnedJet PinBundle PinRigidity PinOpen FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {k : Type} [Field k] {n m l r : ℕ}
  {G : Subgroup (Sq k n)ˣ} {H : Subgroup (Sq k m)ˣ} {L : Subgroup (Sq k l)ˣ}
  {w : Fin n → Xr r} {v : Fin m → Xr r} {u : Fin l → Xr r}
  {Δ : Finset (Xr r)} {R : Finset (Xr r × Xr r)}
  {a : Xr r → Sq k n} {b : Xr r → Sq k m} {c : Xr r → Sq k l}
  {B C : LAut r} {f : G →* H} {g : H →* G}


theorem integralize [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (ig : PinnedJet.integral G) (ih : PinnedJet.integral H)
    (rg : Rigid G w Δ a) (rh : Rigid H v Δ b)
    (ha : ∀ x ∈ Δ, ∀ i j, frobenius k p (a x i j) = a x i j)
    (hb : ∀ x ∈ Δ, ∀ i j, frobenius k p (b x i j) = b x i j)
    (hf : Maps w v Δ a b 1 f) (hg : Maps v w Δ b a 1 g) :
    OverInt f := by
  classical
  let σ := frobeniusEquiv k p
  let τ := frobenius k p
  obtain ⟨s,hs'⟩ := PinnedDescent.matrix_equiv σ G ig
  obtain ⟨t,ht'⟩ := PinnedDescent.matrix_equiv σ H ih
  have hs (x : G) : point (s x).val = τ ∘ point x.val := hs' x
  have ht (x : H) : point (t x).val = τ ∘ point x.val := ht' x
  have hsm (x : G) (i j : Fin n) : (s x).val.val i j = σ (x.val.val i j) :=
    congrFun (hs x) (true,i,j)
  have htm (x : H) (i j : Fin m) : (t x).val.val i j = σ (x.val.val i j) :=
    congrFun (ht x) (true,i,j)
  have htor {l : ℕ} (w : Fin l → Xr r) (u : Fin r → kˣ) (i j : Fin l) :
      σ (tor w u i j) = tor w (fun a => Units.mapEquiv σ.toMulEquiv (u a)) i j :=
    PinnedDescent.tor_entry σ w u i j
  have ha' (x) (hx : x ∈ Δ) (i : Idx n) : τ (dir (a x) i) = dir (a x) i := by
    rcases i with ⟨z,u,v⟩
    cases z
    · change τ ((-a x) u v) = (-a x) u v
      rw [Matrix.neg_apply,map_neg,show τ (a x u v) = a x u v from ha x hx u v]
    · exact ha x hx u v
  have hb' (x) (hx : x ∈ Δ) (i : Idx m) : τ (dir (b x) i) = dir (b x) i := by
    rcases i with ⟨z,u,v⟩
    cases z
    · change τ ((-b x) u v) = (-b x) u v
      rw [Matrix.neg_apply,map_neg,show τ (b x u v) = b x u v from hb x hx u v]
    · exact hb x hx u v
  have ho (i : Idx n) : τ (base k n i) = base k n i :=
    congrFun (PinnedJet.map_base (n := n) σ) i
  let β : G →* H := {
    toFun := fun x => t (f (s⁻¹ x))
    map_one' := by simp
    map_mul' := by intro x y; rw [map_mul,map_mul,map_mul] }
  have eq (x : G) : β (s x) = t (f x) := by
    change t (f (s⁻¹ (s x))) = _
    rw [MulAut.inv_apply_self]
  obtain ⟨hT,P,hP,hJ⟩ := hf
  have hβ : Maps w v Δ a b 1 β := by
    refine ⟨?_,fun i => MvPolynomial.map τ (P i),?_,?_⟩
    · intro x z hx
      let u := fun i => (Units.mapEquiv σ.toMulEquiv).symm (z i)
      have he : (fun i => Units.mapEquiv σ.toMulEquiv (u i)) = z :=
        funext fun i => MulEquiv.apply_symm_apply _ _
      have hpre : (s⁻¹ x).val.val = tor w u := by
        ext i j
        apply σ.injective
        rw [← hsm,MulAut.apply_inv_self,hx,htor,he]
      change (t (f (s⁻¹ x))).val.val = _
      ext i j
      rw [htm,hT _ u hpre,htor,he]
    · intro x i
      obtain ⟨y,rfl⟩ := s.surjective x
      rw [eq,hs,ht,eval_map]
      change eval₂ τ (τ ∘ point y.val) (P i) = τ (point (f y).val i)
      rw [← eval₂_comp,hP]
    · intro x hx i
      exact (PinnedDescent.jet_map_fixed τ (base k n) (dir (a x)) (P i) ho (ha' x hx)).trans
        ((congrArg τ (hJ x hx i)).trans (hb' x hx i))
  have comm (x : G) : f (s x) = t (f x) := by
    have he := inverse rg hβ hg (s x)
    rw [eq] at he
    exact (congrArg f he).symm.trans (inverse rh hg ⟨hT,P,hP,hJ⟩ _)
  intro i
  have result : ∃ Q : MvPolynomial (Idx n) ℤ, ∀ x : G,
      eval₂ (Int.castRingHom k) (point x.val) Q = point (f x).val i := by
    apply PinnedDescent.integer_representative p (fun x : G => point x.val)
      (fun x => point (f x).val i)
    · intro x
      obtain ⟨y,rfl⟩ := s.surjective x
      refine ⟨y,hs y,?_⟩
      rw [comm,ht]
      rfl
    · exact ⟨P i,fun x => hP x i⟩
  obtain ⟨Q,hQ⟩ := result
  exact ⟨Q,fun x => (hQ x).symm⟩

end
end TwoPins
