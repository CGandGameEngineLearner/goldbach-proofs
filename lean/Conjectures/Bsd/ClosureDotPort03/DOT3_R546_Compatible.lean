import Conjectures.Bsd.ClosureDotPort03.DOT3_R545_Framed
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower AG AG.Space CategoryTheory
variable {K : Type} [Field K] (X : Space K) [Space.Group (X := X)]
structure CompatibleR546 where
  get : ∀ D : ℕ, 0 < D → FramedR545 X
  compatible {D n : ℕ} (hD : 0 < D) (hn : 0 < n) :
    get D hD = (get (D*n) (Nat.mul_pos hD hn)).map (Hom.Additive.id.nsmul n)
abbrev LargeR546 := CompatibleR546 X → K
variable {X}
theorem CompatibleR546.ext_get {p q : CompatibleR546 X}
    (h : ∀ D hD, p.get D hD = q.get D hD) : p = q := by
  have e : p.get = q.get := funext fun D => funext (h D)
  cases p
  cases q
  congr
def emb_R546 (D : ℕ) (L : Line X) : X.Fn →ₗ[K] LargeR546 X :=
  if h : 0 < D then LinearMap.pi fun p => (p.get D h).eval L else 0
theorem emb_apply_R546 {D : ℕ} (hD : 0 < D) (L : Line X) (s : X.Fn) (p : CompatibleR546 X) :
    emb_R546 D L s p = (p.get D hD).eval L s := by
  rw [emb_R546,dite_eq_left hD]
  rfl
theorem emb_mul_R546 {D : ℕ} (hD : 0 < D) (L M : Line X) (s t : X.Fn) :
    emb_R546 D (L + M) (s*t) = emb_R546 D L s * emb_R546 D M t := by
  funext p
  rw [Pi.mul_apply,emb_apply_R546 hD,emb_apply_R546 hD,emb_apply_R546 hD,FramedR545.eval_mul]
theorem emb_rigid_R546 {D : ℕ} {L : Line X} {s : X.Fn} (hD : 0 < D) (hs : L.Rigid 0 s) :
    emb_R546 D L s = 1 := by
  funext p
  rw [Pi.one_apply,emb_apply_R546 hD,FramedR545.eval_rigid _ hs]
theorem emb_one_R546 {D : ℕ} (hD : 0 < D) : emb_R546 D (0 : Line X) 1 = 1 :=
  emb_rigid_R546 hD (Line.Rigid.one (o := (0 : pt K ⟶ X)))
theorem emb_canon_R546 {D : ℕ} {L M : Line X} (hD : 0 < D) (h : (M-L).Ready 0) (s : X.Fn) :
    emb_R546 D M ((M-L).canon 0 * s) = emb_R546 D L s := by
  have e := emb_mul_R546 hD (M-L) L ((M-L).canon 0) s
  rwa [sub_add_cancel,emb_rigid_R546 hD h.rigid,one_mul] at e
theorem emb_transition_R546 {D n : ℕ} (hD : 0 < D) (hn : 0 < n) (L : Line X) (s : X.Fn) :
    emb_R546 (D*n) (L.pull (n • 𝟙 X)) (Hom.comap (n • 𝟙 X) s) = emb_R546 D L s := by
  funext p
  calc
    _ = (p.get (D*n) (Nat.mul_pos hD hn)).eval (L.pull (n • 𝟙 X)) (Hom.comap (n • 𝟙 X) s) := emb_apply_R546 (Nat.mul_pos hD hn) _ _ p
    _ = ((p.get (D*n) (Nat.mul_pos hD hn)).map (Hom.Additive.id.nsmul n)).eval L s := (FramedR545.eval_map _ (Hom.Additive.id.nsmul n) L s).symm
    _ = (p.get D hD).eval L s := congrArg (fun p : FramedR545 X => p.eval L s) (p.compatible hD hn).symm
    _ = _ := (emb_apply_R546 hD L s p).symm
end Dot3Private
