import SameRadius
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {V W : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    {D : WeilFrame W} {B : DualFrame W V}

theorem sl_character (δ : SL →* ℂ) (s : SL) : δ s = 1 := by
  let u : SL →* ℂˣ :=
    { toFun := fun g => ⟨δ g,δ g⁻¹,by rw [← map_mul,mul_inv_cancel,map_one],
        by rw [← map_mul,inv_mul_cancel,map_one]⟩
      map_one' := Units.ext (map_one δ)
      map_mul' := fun a b => Units.ext (map_mul δ a b) }
  have h := Group.Abelianization.commutator_le_ker u
  rw [Matrix.SL2.commutator_eq_top (a := (2:ℂ)) (by norm_num) (by norm_num)] at h
  exact congrArg Units.val (show u s = 1 from h (Subgroup.mem_top _))

variable {P : LocalWD D B} {n : ℕ} {L : Submodule ℂ V} (f : BlockLift P n L)

def BlockLift.linear : W × SL →* End ℂ L where
  toFun g := (f.act g).restrict (fun x hx => f.stable g x hx)
  map_one' := LinearMap.ext fun x => Subtype.ext (f.identity x.val x.property)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (f.product g h x.val x.property)

theorem block_det (w : W) (h : ∀ x ∈ L, (P.r w).val.val x ∈ L) :
    LinearMap.det (f.linear (w,1)) =
      LinearMap.det ((P.r w).val.val.restrict (fun x hx => h x hx)) := by
  have e : (P.r w).val.val.restrict (fun x hx => h x hx) = f.linear (w,diagonal (D.half w)) :=
    LinearMap.ext fun x => Subtype.ext (f.diagonal_eq w x.val x.property).symm
  have ht : LinearMap.det (f.linear (1,diagonal (D.half w))) = 1 :=
    sl_character (LinearMap.det.comp (f.linear.comp (MonoidHom.inr _ _))) _
  rw [e,show (w,diagonal (D.half w)) = (w,1) * (1,diagonal (D.half w)) by simp,
    map_mul,map_mul,ht,mul_one]

theorem ss_det [FiniteDimensional ℂ V] (A : End ℂ V) (S : (End ℂ V)ˣ)
    (h : FrobeniusPart S.val A)
    (ha : ∀ x ∈ L, A x ∈ L) (hs : ∀ x ∈ L, S.val x ∈ L)
    (hi : ∀ x ∈ L, (S⁻¹).val x ∈ L) :
    ‖LinearMap.det (S.val.restrict (fun x hx => hs x hx))‖ =
    ‖LinearMap.det (A.restrict (fun x hx => ha x hx))‖ := by
  obtain ⟨_,u,hn,_,he⟩ := h
  have hu (x : V) (hx : x ∈ L) : u x ∈ L := by
    have e := hi _ (ha x hx)
    rw [he,← mul_apply_eq_comp,← mul_assoc,Units.inv_mul,one_mul] at e
    exact e
  have e : A.restrict (fun x hx => ha x hx) =
      S.val.restrict (fun x hx => hs x hx) * u.restrict (fun x hx => hu x hx) :=
    LinearMap.ext fun x => Subtype.ext (congrArg (fun g : End ℂ V => g x.val) he)
  have k := unit_det (restrict_roots (unipotent_roots hn) L hu)
  rw [e,map_mul,norm_mul,k,mul_one]
