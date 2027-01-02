-- Adapted from the community proof Conjectures.LanglandsBridges.V4EquivariantRootModelIsomorphism.Transport in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob e46da519a9d5127bf68bce8065132b2bb295b756.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions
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

def Maps (w : Fin n → Xr r) (v : Fin m → Xr r) (Δ : Finset (Xr r)) (p : Xr r → Sq k n)
    (q : Xr r → Sq k m) (B : LAut r) (e : G →* H) :=
  (∀ (m : G) (t : Fin r → kˣ), m.val.val = tor w t →
      (e m).val.val = tor (fun i => B⁻¹ (v i)) t) ∧
  ∃ P : Idx m → MP k n,
    (∀ (m : G) j, eval (point m.val) (P j) = point (e m).val j) ∧
    ∀ x ∈ Δ, ∀ i, jet (base k n) (dir (p x)) (P i) = dir (q (B x)) i

theorem chain {e : H →* L} (hC : ∀ x ∈ Δ, C x ∈ Δ)
    (he : Maps v u Δ b c B e) (hf : Maps w v Δ a b C f) :
    Maps w u Δ a c (B*C) (e.comp f) := by
  obtain ⟨heT,P,hP,hp⟩ := he
  obtain ⟨hfT,Q,hQ,hq⟩ := hf
  constructor
  · intro m t hm
    have HH := heT (f m) (pushT C⁻¹ t) (by rw [push_tor]; exact hfT m t hm)
    rw [push_tor] at HH
    rw [mul_inv_rev]
    exact HH
  refine ⟨fun j => bind₁ Q (P j), ?_, ?_⟩
  · intro m j
    rw [eval_bind]
    simp only [hQ]
    exact hP _ _
  intro x hx i
  have hQD : (fun u => jet (base k n) (dir (a x)) (Q u)) = dir (b (C x)) :=
    funext (hq x hx)
  have hQB : (fun u => eval (base k n) (Q u)) = base k m := by
    funext u
    have hh := hQ 1 u
    rw [map_one] at hh
    exact hh
  rw [jet_bind,hQD,hQB]
  exact hp _ (hC x hx) i


theorem jet_curve [Infinite k] {U : k → G} {V : k → H} {A : Sq k n} {D : Sq k m}
    (h0 : U 0 = 1) (hu : Initial U A) (hv : Initial V D)
    (F : Idx m → MP k n)
    (hf : ∀ s i, eval (point (U s).val) (F i) = point (V s).val i) :
    ∀ i, jet (base k n) (dir A) (F i) = dir D i := by
  obtain ⟨P,hP,hP'⟩ := hu
  obtain ⟨Q,hQ,hQ'⟩ := hv
  unfold Along at hP hQ
  have hbase : (fun j => eval 0 (P j)) = base k n := by
    funext j
    rw [hP,show (0 : Unit → k) () = 0 from rfl,h0]
    rfl
  intro i
  have h : bind₁ P (F i) = Q i := by
    apply MvPolynomial.funext
    intro s
    rw [eval_bind,hQ]
    simp only [hP,hf]
  have z := congrArg (jet (0 : Unit → k) 1) h
  rwa [jet_bind,hbase,funext hP',hQ'] at z

theorem inverse (rg : Rigid G w Δ a) (hf : Maps w v Δ a b 1 f)
    (hg : Maps v w Δ b a 1 g) : ∀ x, g (f x) = x := by
  have hi := chain (fun x h => h) hg hf
  rw [one_mul] at hi
  exact rg _ hi

theorem equivariant (rg : Rigid G w Δ a) (rh : Rigid H v Δ b)
    (hf : Maps w v Δ a b 1 f) (hg : Maps v w Δ b a 1 g)
    {s s' : G →* G} {t : H →* H} (hb : ∀ x ∈ Δ, B x ∈ Δ) (hb' : ∀ x ∈ Δ, B⁻¹ x ∈ Δ)
    (hs : Maps w w Δ a a B s) (hs' : Maps w w Δ a a B⁻¹ s')
    (ht : Maps v v Δ b b B t) (x : G) : f (s x) = t (f x) := by
  have h := chain (fun _ h => h) ht hf
  rw [mul_one] at h
  have h' := chain hb hg h
  rw [one_mul] at h'
  have h'' := chain hb hs' h'
  rw [inv_mul_cancel] at h''
  have hr : s' (g (t (f x))) = x := rg _ h'' x
  have hi := chain hb' hs hs'
  rw [mul_inv_cancel] at hi
  have hi' : s (s' (g (t (f x)))) = g (t (f x)) := rg _ hi _
  rw [hr] at hi'
  rw [hi',inverse rh hg hf]

def OverInt (f : G →* H) : Prop :=
  ∀ i : Idx m, ∃ Q : MvPolynomial (Idx n) ℤ, ∀ x : G,
      point (f x).val i = eval₂ (Int.castRingHom k) (point x.val) Q

end
end TwoPins
