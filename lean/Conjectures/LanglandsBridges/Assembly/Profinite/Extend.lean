import Conjectures.LanglandsBridges.Assembly.Profinite.Procyclic

noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [TotallyDisconnectedSpace H]

include full in
theorem extends_on_field (a : W k F →* H) (ha : Continuous a) (t : W k F)
    (ht : (deg k F t).toAdd = 1)
    (hb : IsCompact (closure (Subgroup.zpowers (a t) : Set H))) :
    ∃! f : G F →* H, Continuous f ∧ f.comp (j k F) = a := by
  let : CompactSpace (G F) := absCompact F
  let : T2Space (G F) := inferInstanceAs (T2Space (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  let : IsTopologicalGroup (G F) := inferInstanceAs
    (IsTopologicalGroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  let : TotallyDisconnectedSpace (G F) := inferInstanceAs
    (TotallyDisconnectedSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  let : T2Space (G k) := inferInstanceAs (T2Space (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
  obtain ⟨s,⟨cs,hs⟩,_⟩ := constant_parameter k (j k F t)
  have rt : res k F (j k F t) = phi k := by
    rw [show res k F (j k F t) = phi k ^ (deg k F t).toAdd from t.property,ht,zpow_one]
  have rs : ∀ x, res k F (s x) = x := by
    intro x
    exact closure_minimal (s := (Subgroup.zpowers (phi k) : Set (G k)))
      (by rintro _ ⟨n,rfl⟩;change res k F (s (phi k ^ n)) = phi k ^ n
          rw [map_zpow,hs,map_zpow,rt])
      (isClosed_eq ((res k F).continuous.comp cs) continuous_id) (dense_degree k x)
  let C := (Subgroup.zpowers (a t)).topologicalClosure
  let : CompactSpace C := isCompact_iff_compactSpace.mp hb
  let c : C := ⟨a t,Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩
  obtain ⟨h,⟨ch,hh⟩,_⟩ := constant_parameter k c
  let b : G k →* H := C.subtype.comp h
  have hb' : b (phi k) = a t := congrArg Subtype.val hh
  have cb : Continuous b := continuous_subtype_val.comp ch
  let u : G F → W k F := fun g => ⟨(g * (s (res k F g))⁻¹,1), by
    change res k F (g * (s (res k F g))⁻¹) = phi k ^ (0:ℤ)
    rw [map_mul,map_inv,rs,mul_inv_cancel,zpow_zero]⟩
  have cu : Continuous u :=
    ((continuous_id.mul (cs.comp (res k F).continuous).inv).prodMk continuous_const).subtype_mk _
  let f : G F → H := fun g => a (u g) * b (res k F g)
  have cf : Continuous f := (ha.comp cu).mul (cb.comp (res k F).continuous)
  have sw (w : W k F) : f (j k F w) = a w := by
    have rp : res k F (j k F w) = phi k ^ (deg k F w).toAdd := w.property
    have e : u (j k F w) = w * (t ^ (deg k F w).toAdd)⁻¹ := by
      apply (show Function.Injective (j k F) from forget_injective k F)
      rw [map_mul,map_inv,map_zpow]
      change j k F w * (s (res k F (j k F w)))⁻¹ = _
      rw [rp,map_zpow,hs]
    unfold f
    rw [e,rp,map_zpow,hb',map_mul,map_inv,map_zpow,inv_mul_cancel_right]
  have hd := dense_j k F full
  let m : G F →* H := {
    toFun := f
    map_one' := by simpa using sw 1
    map_mul' := by
      exact hd.induction_on₂ (p := fun x y => f (x*y) = f x * f y)
        (isClosed_eq (cf.comp continuous_mul) ((cf.comp continuous_fst).mul (cf.comp continuous_snd)))
        (by intro w z; rw [← map_mul,sw,sw,sw,map_mul]) }
  refine ⟨m,⟨cf,MonoidHom.ext sw⟩,?_⟩
  rintro m' ⟨cm',em'⟩
  apply MonoidHom.ext
  exact congrFun (hd.equalizer cm' cf (funext fun w =>
    (DFunLike.congr_fun em' w).trans (sw w).symm))

#print axioms extends_on_field
end DanusWeil.Places
