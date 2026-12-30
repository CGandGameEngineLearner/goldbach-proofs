import CommuteWD
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))

theorem restriction_commutes (h : WDRestriction s p t P)
    (T : End ℂ (Fin m → ℂ)) (ht : ∀ g, Commute T (labelAction s g)) :
    Commute T P.N ∧ ∀ w, Commute T (P.r w).val.val := by
  let I := p.frame.degree.ker
  let r := B.G.subtype.comp (P.r.comp I.subtype)
  have : Finite (inertiaImage P.r I) := P.inertiaFinite
  have : Finite r.range := by
    apply Set.finite_coe_iff.mpr
    apply (Set.finite_range (fun a : inertiaImage P.r I => a.val.val)).subset
    rintro _ ⟨a,rfl⟩
    exact ⟨(P.r.comp I.subtype).rangeRestrict a,rfl⟩
  let u : I →* Multiplicative ℂ :=
    { toFun := fun a => Multiplicative.ofAdd (tameValue t ι a)
      map_one' := by simp [tameValue]
      map_mul' := by intro a b;simp [tameValue,PadicInt.coe_add] }
  obtain ⟨hf,n,hn,_,he⟩ := h
  have hf' := frobenius_commutes hf (ht (p.toGlobal p.geometricFrob))
  have hi := inertia_commutes r u (KummerInertiaNonzero F v p ℓ t ι) P.N T n hn (fun a => by
    have ha : Commute T (s.σ (p.toGlobal a.val)).val.val := ht _
    rw [he a] at ha
    exact ha)
  refine ⟨hi.1,?_⟩
  let S : Subgroup p.weil :=
    { carrier := {w | Commute T (P.r w).val.val}
      mul_mem' := by
        intro a b ha hb
        change Commute T (P.r (a*b)).val.val
        rw [map_mul]
        exact Commute.mul_right ha hb
      one_mem' := by simp [Commute,SemiconjBy]
      inv_mem' := by
        intro a ha
        change Commute T (P.r a⁻¹).val.val
        rw [map_inv]
        exact Commute.units_inv_right (u := (P.r a).val) ha }
  have c : Subgroup.closure (insert p.frame.frob (I : Set p.weil)) ≤ S := by
    rw [Subgroup.closure_le]
    rintro w (rfl|hw)
    · exact hf'
    · exact hi.2 ⟨w,hw⟩
  rw [inertiaGenerates p.frame.degree _ p.frame.degree_frob] at c
  exact fun w => c (Subgroup.mem_top w)
