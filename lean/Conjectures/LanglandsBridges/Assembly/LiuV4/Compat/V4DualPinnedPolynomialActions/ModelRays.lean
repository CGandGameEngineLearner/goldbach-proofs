-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.ModelRays in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 99cb3e3fca2ac9787d9bcaf58ecdecb1ac613029.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.ModelLines

namespace PinLines
noncomputable section
open Orbit4 PinnedJet PinBundle PinRigidity
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 FL ST

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (Sq K n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)} {Δ : Finset (Xr r)}
    {a b : Xr r} {Y : Sq K n} {T : TorusChart r G}

theorem onevar_eval (p : LinePoly K) (s : Unit → K) :
    Polynomial.aeval (s ()) (MvPolynomial.uniqueAlgEquiv K Unit p) =
      MvPolynomial.eval s p := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    change Polynomial.aeval (s ()) (MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X)
      (MvPolynomial.C x : LinePoly K)) = _
    rw [MvPolynomial.eval₂_C,Polynomial.aeval_C,MvPolynomial.eval_C]
    rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i h =>
    rw [map_mul,map_mul,h,map_mul,MvPolynomial.eval_X]
    have he : MvPolynomial.uniqueAlgEquiv K Unit (MvPolynomial.X i) = Polynomial.X :=
      MvPolynomial.eval₂_X _ _ _
    rw [he,Polynomial.aeval_X]

theorem onevar_jet (p : LinePoly K) :
    jet (0 : Unit → K) 1 p = (MvPolynomial.uniqueAlgEquiv K Unit p).coeff 1 := by
  simp only [jet,Pi.zero_apply,Pi.one_apply,map_zero,map_one,mul_one,zero_add]
  rfl

variable {U : K → G} {g : GroupMatrices n (Polynomial K)}

def curveCoords (g : GroupMatrices n (Polynomial K)) (i : Idx n) : LinePoly K :=
  (MvPolynomial.uniqueAlgEquiv K Unit).symm (vec g i)

theorem along_plug (hU : ∀ s, (U s).val = plug s g) : Along U (curveCoords g) := by
  intro s i
  rw [← onevar_eval,curveCoords,AlgEquiv.apply_symm_apply,hU]
  exact (vec_map (Polynomial.aeval (R := K) (s ())).toRingHom g i).symm

theorem initial (hU : ∀ s, (U s).val = plug s g) (hc : Curve T G a Y g) :
    Initial U Y := by
  refine ⟨_,along_plug hU,?_⟩
  intro i
  rw [onevar_jet,curveCoords,AlgEquiv.apply_symm_apply]
  have he : plug (tau K 2) g = PinMatrix.jetUnit Y := Units.ext hc.one
  have eq : cut K 2 (vec g i) = cut K 2 (PinMatrix.probe Y i) := by
    rw [← cut_aeval]
    have hm : Polynomial.aeval (tau K 2) (vec g i) = vec (plug (tau K 2) g) i :=
      (vec_map (Polynomial.aeval (R := K) (tau K 2)).toRingHom g i).symm
    rw [hm,he,cut_aeval]
    exact (congrFun (PinMatrix.jet_coord Y) i).symm
  have heq := Polynomial.X_pow_dvd_iff.mp (cut_eq.mp eq) 1 (by decide)
  rw [Polynomial.coeff_sub,sub_eq_zero] at heq
  rw [heq,PinMatrix.probe,Polynomial.coeff_add,Polynomial.coeff_X_mul _ 0]
  simp [Polynomial.coeff_C,PinMatrix.coord,dir]

variable [IsAlgClosed K]

theorem curve_rep {V : K → G} (h : ∃ P, Along V P) :
    ∃ p : GroupMatrices n (Polynomial K), ∀ x : K, plug x p = (V x).val := by
  obtain ⟨P,hP⟩ := h
  let M (b : Bool) : ST.Mat n (Polynomial K) :=
    Matrix.of fun i j => MvPolynomial.uniqueAlgEquiv K Unit (P (b,i,j))
  have hm (b : Bool) (x : K) (i j : Fin n) :
      polyVal x (M b) i j = point (V x).val (b,i,j) := by
    rw [polyVal_apply]
    exact (onevar_eval (P (b,i,j)) (fun _ => x)).trans (hP (fun _ => x) _)
  have hm1 (x : K) : polyVal x (M true) = (V x).val.val :=
    Matrix.ext (hm true x)
  have hm2 (x : K) : polyVal x (M false) = (V x).val.inv :=
    Matrix.ext (hm false x)
  have hmul : M true * M false = 1 := by
    apply mat_ext
    intro x
    rw [map_mul,hm1,hm2,map_one]
    exact (V x).val.val_inv
  exact ⟨Units.mkOfMulEqOne (M true) (M false) hmul,fun x => Units.ext (hm1 x)⟩

def diag (T : TorusChart r G) (t : SplitPoints r K) : G :=
  ⟨T.t t, T.inside ⟨t,rfl⟩⟩

omit [IsAlgClosed K] in
theorem scales_of_root (hu : RootMap T G a (fun x => (U x).val))
    (t : SplitPoints r K) : Scales U (diag T t) (ST.ev a t) := by
  intro s
  apply Subtype.ext
  exact (mul_inv_eq_iff_eq_mul.mp (hu.2.2.2.2.2.2 t s))

theorem ray_of_root (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hu : RootMap T G a (fun x => (U x).val)) : Ray (TSet G w) U := by
  have ht' (t : SplitPoints r K) : diag T t ∈ TSet G w := ⟨t,ht t⟩
  obtain ⟨Y,g,_,_,_,_,hg⟩ := from_rootMap hu
  refine ⟨Subtype.ext hu.2.1,⟨_,along_plug (fun x => (hg x).symm)⟩,?_,?_⟩
  · intro x hx
    obtain ⟨b,hb⟩ := (reflection_exists (geom h) T).coroot a ⟨_,hu⟩
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < (2 : ℕ) from by decide)
    have hn : z ≠ 0 := by
      rintro rfl
      exact hx (hz.symm.trans (zero_pow (by decide)))
    let t : SplitPoints r K := coEval b (Units.mk0 z hn)
    have eq : ST.ev a t = x := by
      change (wtEval a (coEval b (Units.mk0 z hn))).val = x
      rw [eval_pair,hb.1,show (2:ℤ) = ((2:ℕ):ℤ) from rfl,zpow_natCast]
      exact hz
    exact ⟨diag T t,ht' t,eq ▸ scales_of_root hu t⟩
  intro V h0 hv he
  obtain ⟨p,hp⟩ := curve_rep hv
  have hzero : polyVal (0 : K) p.val = 1 := by
    rw [← plug_val,hp,h0]
    rfl
  have heqv : equivariant T a p.val := by
    apply eqv_of_action
    intro t x
    rw [hp,hp,mul_inv_eq_iff_eq_mul]
    exact congrArg Subtype.val (he _ (ht' t) _ (scales_of_root hu t) x)
  have hstream : (V 1).val ∈ posStream T G a := by
    apply (mem_flow_iff (T := T) (H := G) (posRay_add a) (posRay_zero hu.1) _).mpr
    refine ⟨(V 1).property,?_⟩
    rw [← hp,plug_val]
    exact poly_in_support (posRay_add a) (self_posRay a) heqv hzero 1
  obtain ⟨c,hc⟩ := (full (geom h) hu).ge hstream
  exact ⟨c,Subtype.ext hc.symm⟩

theorem pinned_ray (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (ha : a ≠ 0) (hy : pinning G w a Y) :
    ∃ U : K → G, RootMap T G a (fun x => (U x).val) ∧
      Ray (TSet G w) U ∧ Initial U Y := by
  obtain ⟨g,hc,hu,_⟩ := prescribed h ht ha hy
  let U : K → G := fun s => ⟨plug s g,hu.2.2.2.1 s⟩
  have hU : RootMap T G a (fun x => (U x).val) := hu
  exact ⟨U,hU,ray_of_root h ht hU,initial (fun _ => rfl) hc⟩

theorem both_rays (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (ha : a ≠ 0) (hy : pinning G w a Y) :
    ∃ U V : K → G, RootMap T G a (fun x => (U x).val) ∧
      RootMap T G (-a) (fun x => (V x).val) ∧
      Ray (TSet G w) U ∧ Ray (TSet G w) V ∧ Initial U Y := by
  obtain ⟨U,hU,hu,hj⟩ := pinned_ray h ht ha hy
  obtain ⟨Z,hz,_⟩ := negative h ht ha hy
  obtain ⟨V,hV,hv,_⟩ := pinned_ray h ht (neg_ne_zero.mpr ha) hz
  exact ⟨U,V,hU,hV,hu,hv,hj⟩

end
end PinLines
