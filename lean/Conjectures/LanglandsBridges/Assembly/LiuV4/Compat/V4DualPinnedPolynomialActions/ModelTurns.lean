-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.ModelTurns in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob c2b74821bb9408536b782c3e8359b5840a531961.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.FlagTurns
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.ModelRays

namespace PinFlag
noncomputable section
open FL Orbit4 PinnedJet PinBundle PinRigidity PinTurns
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (Sq K n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)} {Δ : Finset (Xr r)}
    {a b : Xr r} {Y : Sq K n} {T : TorusChart r G}

def coroot (T : TorusChart r G) (b : Xr r) (z : Kˣ) : G :=
  PinLines.diag T (coEval b z)

theorem mat_reflect (ht : ∀ t, (T.t t).val = tor w t)
    {g : MatGroup n K}
    (he : ∀ t, g * T.t t * g⁻¹ = T.t (t * coEval b (wtEval a t)⁻¹)) (t : SplitPoints r K) :
    g.val * tor w t * g.inv = tor w (PinMatrix.twist t a b) := by
  have hp : t * coEval b (wtEval a t)⁻¹ = PinMatrix.twist t a b := by
    funext i
    simp [PinMatrix.twist,PinMatrix.ev,wtEval,coEval,div_eq_mul_inv]
  rw [← ht,← hp,← ht,← he]
  rfl

theorem reflect_turn {u v : K → MatGroup n K} (hu : RootMap T G a u)
    (hv : RootMap T G (-a) v)
    (hr : ∀ q r : Kˣ, turn u v q = co T b (q/r) * turn u v r)
    (q : Kˣ) (t : SplitPoints r K) :
    turn u v q * T.t t * (turn u v q)⁻¹ = T.t (t * coEval b (wtEval a t)⁻¹) := by
  let z := wtEval a t
  have hn : T.t t * turn u v q = turn u v (z*q) * T.t t := by
    unfold turn
    rw [← mul_assoc,← mul_assoc,conjugate_pos hu,mul_assoc _ (T.t t) (v _),
      conjugate_pos hv,mul_assoc _ (v _ * T.t t) (u _),mul_assoc _ (T.t t) (u _),conjugate_pos hu]
    rw [show -a = (-1:ℤ) • a by simp,wt_smul,zpow_neg_one]
    simp [z,mul_assoc,mul_comm (wtEval a t).val⁻¹]
  rw [hr (z*q) q,mul_div_cancel_right] at hn
  have hh := congrArg (fun x => (co T b z)⁻¹ * x * (turn u v q)⁻¹) hn
  simp only [← mul_assoc, inv_mul_cancel, one_mul] at hh
  rw [← hh]
  rw [map_mul,show coEval b (wtEval a t)⁻¹ = (coEval b z)⁻¹ by ext i; simp [z,coEval],map_inv]
  have hc := torus_comm T (show T.t t ∈ T.t.range from ⟨_,rfl⟩)
    (show co T b z ∈ T.t.range from ⟨coEval b z,rfl⟩)
  simp only [mul_assoc,mul_inv_cancel,mul_one]
  exact hc.inv_right.eq.symm

structure FullPair (T : TorusChart r G) (w : Fin n → Xr r) (a b : Xr r)
    (Y : Sq K n) (U V : K → G) : Prop where
  pos : RootMap T G a (fun x => (U x).val)
  neg : RootMap T G (-a) (fun x => (V x).val)
  data : PairData (TSet G w) U V (coroot T b) Y
  pair : pairing a b = 2
  ratio : ∀ q t : Kˣ, turn U V q = coroot T b (q/t) * turn U V t
  reflect : ∀ q t, (turn U V q).val * T.t t * (turn U V q).val⁻¹ =
    T.t (t * coEval b (wtEval a t)⁻¹)

theorem FullPair.in_subgroup {U V : K → G} (h : FullPair T w a b Y U V)
    (L : Subgroup (MatGroup n K)) (hu : ∀ x, (U x).val ∈ L) (hv : ∀ x, (V x).val ∈ L) :
    CorootIn T L a b :=
  ⟨h.pair,(turn U V 1).val,L.mul_mem (L.mul_mem (hu _) (hv _)) (hu _),h.reflect 1⟩

theorem model_pair [IsAlgClosed K] (h : Model G w R)
    (ht : ∀ t, (T.t t).val = tor w t) (hab : (a,b) ∈ R) (hy : pinning G w a Y) :
    ∃ U V : K → G, FullPair T w a b Y U V := by
  obtain ⟨⟨ha,_⟩,hb,g,_,hg⟩ := (h.2.2.2.2.2.2 a b).mp hab
  obtain ⟨U,hU,hu,hj⟩ := PinLines.pinned_ray h ht ha hy
  obtain ⟨c,v,⟨hc,f,_,hf⟩,hv,hx,hr,hturn⟩ := gauss (PinLines.geom h) hU
  have he : b = c :=
    PinMatrix.coroot_unique h.2.2.2.1 hb hc g f hg (mat_reflect ht hf)
  subst c
  let V : K → G := fun x => ⟨v x,hv.2.2.2.1 x⟩
  have hV : RootMap T G (-a) (fun x => (V x).val) := hv
  refine ⟨U,V,hU,hV,⟨hu,PinLines.ray_of_root h ht hV,hj,?_,?_,?_⟩,hb,?_,?_⟩
  · intro z
    exact ⟨coEval b z,ht _⟩
  · intro s t z hz
    exact Subtype.ext (hx s t z hz)
  · intro s t q l z z' he
    exact hr s t q l z z' (congrArg Subtype.val he)
  · intro q t
    exact Subtype.ext (hturn q t)
  · intro q t
    exact reflect_turn hU hv hturn q t

theorem family [IsAlgClosed K] (h : Model G w R)
    (ht : ∀ t, (T.t t).val = tor w t) (β : Xr r → Xr r)
    (hβ : ∀ x ∈ Δ, (x,β x) ∈ R) (p : Xr r → Sq K n)
    (hp : ∀ x ∈ Δ, pinning G w x (p x)) :
    ∃ U V : Xr r → K → G, ∀ x ∈ Δ, FullPair T w x (β x) (p x) (U x) (V x) := by
  classical
  have hi (x : Xr r) : ∃ u v : K → G, x ∈ Δ → FullPair T w x (β x) (p x) u v := by
    by_cases hx : x ∈ Δ
    · obtain ⟨u,v,hp'⟩ := model_pair h ht (hβ x hx) (hp x hx)
      exact ⟨u,v,fun _ => hp'⟩
    · exact ⟨1,1,fun h => False.elim (hx h)⟩
  choose U V hUV using hi
  exact ⟨U,V,hUV⟩

end
end PinFlag
