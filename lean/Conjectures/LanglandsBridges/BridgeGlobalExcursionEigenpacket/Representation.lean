import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Ascent
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Coordinates

namespace Exc1198
open MvPolynomial
noncomputable section
variable {k : Type} [Field k] {n m : ℕ} (H : Subgroup (Mat k n)ˣ)

def gcoord (t : Bool × Fin n × Fin n) (h : H) : k :=
  (if t.1 then h.val.val else (↑h.val⁻¹ : Mat k n)) t.2.1 t.2.2

def GA : Subalgebra k (H → k) :=
  (aeval (gcoord H) : MvPolynomial (Bool × Fin n × Fin n) k →ₐ[k] (H → k)).range

theorem reg_coord (t : Bool × Fin n × Fin n) : gcoord H t ∈ GA H :=
  ⟨X t,aeval_X _ _⟩

theorem reg_point (x : Tu H m) (t : Idx n m) :
    (fun h : H => τ H m h (coord H m t) x) ∈ GA H := by
  let b := if t.1 then (x t.2.1).val.val else (↑(x t.2.1).val⁻¹ : Mat k n)
  let i := t.2.2.1
  let j := t.2.2.2
  have eq : (fun h : H => τ H m h (coord H m t) x) =
      ∑ u : Fin n, (∑ v : Fin n, gcoord H (false,i,v) * algebraMap k (H → k) (b v u)) *
        gcoord H (true,u,j) := by
    funext h
    change coord H m t (fun l => h⁻¹ * x l * h) = _
    simp only [coord,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,← mul_assoc]
    by_cases e : t.1 = true <;>
      simp [e,Finset.sum_apply,gcoord,i,j,b,Matrix.mul_apply]
  rw [eq]
  apply (GA H).sum_mem
  intro u _
  refine (GA H).mul_mem ?_ (reg_coord H _)
  exact (GA H).sum_mem (fun v _ => (GA H).mul_mem (reg_coord H _) ((GA H).algebraMap_mem _))

theorem reg_eval (x : Tu H m) (f : Fn H m) (hf : f ∈ A H m) :
    (fun h : H => τ H m h f x) ∈ GA H := by
  obtain ⟨p,rfl⟩ := hf
  change (fun h : H => τ H m h (aeval (coord H m) p) x) ∈ GA H
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact (GA H).algebraMap_mem c
  | add p q hp hq =>
    rw [map_add]
    exact (GA H).add_mem hp hq
  | mul_X p t hp =>
    rw [map_mul,aeval_X]
    exact (GA H).mul_mem hp (reg_point H x t)

lemma dual_top {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (P : Submodule k (Module.Dual k W)) (h : P.dualCoannihilator = ⊥) : P = ⊤ := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := P),h,Submodule.dualAnnihilator_bot]

theorem reg_tau (U : Submodule k (Fn H m)) [FiniteDimensional k U]
    (ha : U ≤ (A H m).toSubmodule) (hu : ∀ h : H, ∀ x ∈ U, τ H m h x ∈ U)
    (x : U) (φ : Module.Dual k U) :
    (fun h : H => φ ⟨τ H m h x.val,hu h x.val x.property⟩) ∈ GA H := by
  let r : Module.Dual k U →ₗ[k] (H → k) :=
    { toFun := fun ψ h => ψ ⟨τ H m h x.val,hu h x.val x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P := (GA H).toSubmodule.comap r
  have he (y : Tu H m) : (LinearMap.proj y).comp U.subtype ∈ P :=
    reg_eval H y x.val (ha x.property)
  have z : P.dualCoannihilator = ⊥ := by
    apply bot_unique
    intro f hf
    change f = 0
    apply Subtype.ext
    funext y
    exact (Submodule.mem_dualCoannihilator _).mp hf _ (he y)
  change φ ∈ P
  rw [dual_top P z]
  exact Submodule.mem_top

end
end Exc1198
namespace Exc1198
open Module

variable {k : Type} [Field k] {n m : ℕ} (H : Subgroup (Mat k n)ˣ)
variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

lemma reg_prod (f : H → V) (g : H → W)
    (hf : ∀ φ : Module.Dual k V, (fun h => φ (f h)) ∈ GA H)
    (hg : ∀ φ : Module.Dual k W, (fun h => φ (g h)) ∈ GA H)
    (φ : Module.Dual k (V × W)) : (fun h => φ (f h,g h)) ∈ GA H := by
  have eq : (fun h => φ (f h,g h)) =
      (fun h => φ ((LinearMap.inl k V W) (f h))) +
      (fun h => φ ((LinearMap.inr k V W) (g h))) := by
    funext h
    change _ = φ (f h,0) + φ (0,g h)
    rw [← map_add]
    simp
  rw [eq]
  exact (GA H).add_mem (hf (φ.comp (LinearMap.inl k V W))) (hg (φ.comp (LinearMap.inr k V W)))

lemma reg_pi (f : H → Fin n → k)
    (hf : ∀ i, (fun h => f h i) ∈ GA H)
    (φ : Module.Dual k (Fin n → k)) : (fun h => φ (f h)) ∈ GA H := by
  let r : Module.Dual k (Fin n → k) →ₗ[k] (H → k) :=
    { toFun := fun ψ h => ψ (f h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P := (GA H).toSubmodule.comap r
  have z : P.dualCoannihilator = ⊥ := by
    apply bot_unique
    intro x hx
    change x = 0
    funext i
    exact (Submodule.mem_dualCoannihilator _).mp hx (LinearMap.proj i) (hf i)
  change φ ∈ P
  rw [dual_top P z]
  exact Submodule.mem_top

lemma reg_vec (M : H → Mat k n) (v : Fin n → k)
    (hm : ∀ i j, (fun h => M h i j) ∈ GA H)
    (φ : Module.Dual k (Fin n → k)) :
    (fun h => φ ((M h).mulVec v)) ∈ GA H := by
  refine reg_pi H _ ?_ φ
  intro i
  have e : (fun h => (M h).mulVec v i) =
      ∑ j, (fun h => M h i j) * algebraMap k (H → k) (v j) := by
    funext h
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply]
  rw [e]
  exact (GA H).sum_mem (fun j _ => (GA H).mul_mem (hm i j) ((GA H).algebraMap_mem _))

lemma matrix_rep [FiniteDimensional k V] (r : H →* Module.End k V)
    (hr : ∀ v, ∀ φ : Module.Dual k V, (fun h => φ (r h v)) ∈ GA H) :
    ∃ (d : ℕ) (ρ : H →* (Mat k d)ˣ) (e : V ≃ₗ[k] (Fin d → k)),
      (∀ i j, (fun h => (ρ h).val i j) ∈ GA H) ∧
      ∀ (h : H) (v : V), (ρ h).val.mulVec (e v) = e (r h v) := by
  let d := Module.finrank k V
  let e : V ≃ₗ[k] (Fin d → k) := (Module.finBasis k V).equivFun
  let q : H →* Mat k d := LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp
    ((e.conjAlgEquiv k).toMonoidHom.comp r)
  refine ⟨d,q.toHomUnits,e,?_,?_⟩
  · intro i j
    exact hr (e.symm (Pi.single j 1)) ((LinearMap.proj i).comp e.toLinearMap)
  · intro h v
    change (LinearMap.toMatrix' ((e.conjAlgEquiv k) (r h))).mulVec (e v) = _
    rw [LinearMap.toMatrix'_mulVec,LinearEquiv.conjAlgEquiv_apply]
    simp

theorem augmented (U : Submodule k (Fn H m)) [FiniteDimensional k U]
    (ha : U ≤ (A H m).toSubmodule) (hu : ∀ h : H, ∀ x ∈ U, τ H m h x ∈ U) :
    ∃ (d : ℕ) (ρ : H →* (Mat k d)ˣ)
      (e : ((Fin n → k) × (Fin n → k) × U) ≃ₗ[k] (Fin d → k)),
      (∀ i j, (fun h => (ρ h).val i j) ∈ GA H) ∧
      ∀ (h : H) (v w : Fin n → k) (x : U),
        (ρ h).val.mulVec (e (v,w,x)) =
          e (h.val.val.mulVec v,(↑h.val⁻¹ : Mat k n).transpose.mulVec w,
            ⟨τ H m h x.val,hu h x.val x.property⟩) := by
  let r : H →* Module.End k ((Fin n → k) × (Fin n → k) × U) := {
    toFun h := h.val.val.toLin'.prodMap
      ((↑h.val⁻¹ : Mat k n).transpose.toLin'.prodMap ((τ H m h).restrict (hu h)))
    map_one' := by
      apply LinearMap.ext
      rintro ⟨v,w,x⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
      · change (1 : Mat k n).mulVec v = v
        rw [Matrix.one_mulVec]
      · change (↑((1 : H).val⁻¹) : Mat k n).transpose.mulVec w = w
        simp
      · change τ H m 1 x.val = x.val
        rw [map_one]; rfl
    map_mul' g h := by
      apply LinearMap.ext
      rintro ⟨v,w,x⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
      · exact (Matrix.mulVec_mulVec v g.val.val h.val.val).symm
      · change (↑((g*h).val⁻¹) : Mat k n).transpose.mulVec w =
          (↑g.val⁻¹ : Mat k n).transpose.mulVec ((↑h.val⁻¹ : Mat k n).transpose.mulVec w)
        rw [Subgroup.coe_mul,mul_inv_rev,Units.val_mul,Matrix.transpose_mul,Matrix.mulVec_mulVec]
      · change τ H m (g*h) x.val = τ H m g (τ H m h x.val)
        rw [map_mul]; rfl }
  have reg : ∀ v, ∀ φ : Module.Dual k ((Fin n → k) × (Fin n → k) × U),
      (fun h => φ (r h v)) ∈ GA H := by
    rintro ⟨v,w,x⟩ φ
    exact reg_prod H (fun h => h.val.val.mulVec v) _
      (reg_vec H _ v (fun i j => reg_coord H (true,i,j)))
      (reg_prod H (fun h => (↑h.val⁻¹ : Mat k n).transpose.mulVec w) _
        (reg_vec H _ w (fun i j => reg_coord H (false,j,i))) (reg_tau H U ha hu x)) φ
  obtain ⟨d,ρ,e,hρ,he⟩ := matrix_rep H r reg
  exact ⟨d,ρ,e,hρ,fun h v w x => he h (v,w,x)⟩

end Exc1198
namespace Exc1198
open MvPolynomial
noncomputable section
variable {k : Type} [Field k] {n d : ℕ} (H : Subgroup (Mat k n)ˣ)
abbrev Poly (k : Type) [Field k] (d : ℕ) := MvPolynomial (Fin d × Fin d) k

def Zclosed (H : Subgroup (Mat k n)ˣ) : Prop :=
  ∀ g : (Mat k n)ˣ, (∀ p : Poly k n, (∀ h : H, eval (fun t => h.val.val t.1 t.2) p = 0) →
    eval (fun t => g.val t.1 t.2) p = 0) → g ∈ H

def Red (H : Subgroup (Mat k n)ˣ) : Prop :=
  ∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥

theorem subst_eval {ι σ : Type} (a : σ → k) (b : ι → MvPolynomial σ k)
    (p : MvPolynomial ι k) :
    eval a (aeval b p) = eval (fun i => eval a (b i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p t hp => simp only [map_mul,aeval_X,eval_X,hp]

theorem value_GA (p : MvPolynomial (Bool × Fin n × Fin n) k) (g : H) :
    aeval (gcoord H) p g = eval (fun t => gcoord H t g) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p t hp => simp [hp]

theorem graph_closed (hc : Zclosed H) (ρ : H →* (Mat k d)ˣ)
    (P : Bool → Fin n → Fin n → Poly k d)
    (proj : ∀ g : H, ∀ b i j, eval (fun t => (ρ g).val t.1 t.2) (P b i j) = gcoord H (b,i,j) g)
    (reg : ∀ i j, (fun h => (ρ h).val i j) ∈ GA H) : Zclosed ρ.range := by
  intro a ha
  let e (x : Mat k d) : Poly k d →+* k := eval (fun t => x t.1 t.2)
  have lift (p q : Poly k d) (h : ∀ g : H, e (ρ g).val p = e (ρ g).val q) :
      e a.val p = e a.val q := by
    have he := ha (p-q) (by
      rintro ⟨_,g,rfl⟩
      exact (map_sub (e (ρ g).val) p q).trans (sub_eq_zero.mpr (h g)))
    exact sub_eq_zero.mp ((map_sub (e a.val) p q).symm.trans he)
  let B (b : Bool) : Mat k n := Matrix.of (fun i j => e a.val (P b i j))
  have mb (b : Bool) : B b * B (!b) = 1 := by
    ext i j
    let p : Poly k d := ∑ l, P b i l * P (!b) l j
    have ph (g : H) : e (ρ g).val p = e (ρ g).val (C ((1 : Mat k n) i j)) := by
      simp only [e,p,map_sum,map_mul,proj,eval_C]
      cases b
      · simpa only [gcoord,Bool.not_false,Bool.false_eq_true,↓reduceIte,Matrix.mul_apply]
          using congrArg (fun M : Mat k n => M i j) (Units.inv_mul g.val)
      · simpa only [gcoord,Bool.not_true,Bool.false_eq_true,↓reduceIte,Matrix.mul_apply]
          using congrArg (fun M : Mat k n => M i j) (Units.mul_inv g.val)
    simpa only [B,e,Matrix.of_apply,Matrix.mul_apply,p,map_sum,map_mul,eval_C] using lift _ _ ph
  let u : (Mat k n)ˣ := ⟨B true,B false,mb true,mb false⟩
  have hu : u ∈ H := by
    apply hc
    intro p hp
    have h := lift (aeval (fun t : Fin n × Fin n => P true t.1 t.2) p) 0 (by
      intro g
      simp only [e,subst_eval,proj,map_zero]
      exact hp g)
    simp only [e,subst_eval,map_zero] at h
    exact h
  let g : H := ⟨u,hu⟩
  refine ⟨g,Units.ext ?_⟩
  ext i j
  obtain ⟨p,hp⟩ := reg i j
  change aeval (gcoord H) p = (fun h => (ρ h).val i j) at hp
  let Q (t : Bool × Fin n × Fin n) := P t.1 t.2.1 t.2.2
  have h := lift (aeval Q p) (X (i,j)) (by
    intro v
    simp only [Q,e,subst_eval,proj,eval_X]
    rw [← value_GA,hp])
  have qr (t : Bool × Fin n × Fin n) : e a.val (Q t) = gcoord H t g := by
    rcases t with ⟨b,l,r⟩
    cases b <;> rfl
  rw [show e a.val (aeval Q p) = eval (fun t => gcoord H t g) p by
       rw [show e a.val (aeval Q p) = eval (fun t => e a.val (Q t)) p from subst_eval _ _ _,funext qr],
       ← value_GA,hp] at h
  exact h.trans (eval_X _)

theorem graph_red (hr : Red H) (ρ : H →* (Mat k d)ˣ)
    (np : ∀ h : H, IsNilpotent ((ρ h).val - 1) → IsNilpotent (h.val.val - 1)) :
    Red ρ.range := by
  intro N hn hu
  have bot : N.comap ρ.rangeRestrict = ⊥ := by
    apply hr _
    · infer_instance
    intro a
    exact np a.val (hu ⟨ρ.rangeRestrict a.val,a.property⟩)
  refine bot_unique ?_
  intro u h
  obtain ⟨g,hg⟩ := u.property
  have eu : ρ.rangeRestrict g = u := Subtype.ext hg
  have ge : g ∈ N.comap ρ.rangeRestrict := by rw [Subgroup.mem_comap,eu];exact h
  rw [bot,Subgroup.mem_bot] at ge
  rw [← eu,ge,map_one]
  exact Subgroup.one_mem _

end
end Exc1198
namespace Exc1198
open MvPolynomial
noncomputable section
variable {k : Type} [Field k] {n m d : ℕ} (H : Subgroup (Mat k n)ˣ)
variable (U : Submodule k (Fn H m)) (hu : ∀ h : H, ∀ x ∈ U, τ H m h x ∈ U)
    (ρ : H →* (Mat k d)ˣ) (e : ((Fin n → k) × (Fin n → k) × U) ≃ₗ[k] (Fin d → k))
    (eq : ∀ (h : H) (v w : Fin n → k) (x : U), (ρ h).val.mulVec (e (v,w,x)) =
      e (h.val.val.mulVec v,(↑h.val⁻¹ : Mat k n).transpose.mulVec w,
        ⟨τ H m h x.val,hu h x.val x.property⟩))

include eq in
theorem recover (hc : Zclosed H) (reg : ∀ i j, (fun h => (ρ h).val i j) ∈ GA H) :
    Zclosed ρ.range := by
  let F (i j : Fin n) : Module.Dual k (Mat k d) :=
    { toFun := fun a => (e.symm (a.mulVec (e (Pi.single j 1,0,0)))).1 i
      map_add' := by intros; simp [Matrix.add_mulVec]
      map_smul' := by intros; simp [Matrix.smul_mulVec] }
  let G (i j : Fin n) : Module.Dual k (Mat k d) :=
    { toFun := fun a => (e.symm (a.mulVec (e (0,Pi.single i 1,0)))).2.1 j
      map_add' := by intros; simp [Matrix.add_mulVec]
      map_smul' := by intros; simp [Matrix.smul_mulVec] }
  apply graph_closed H hc ρ (fun b i j => if b then AscGamma.lin (F i j) else AscGamma.lin (G i j)) _ reg
  intro g b i j
  cases b
  · simp [G,AscGamma.evlin,eq,gcoord]
  · simp [F,AscGamma.evlin,eq,gcoord]

include eq in
theorem reflectUnip (hr : Red H) : Red ρ.range := by
  apply graph_red H hr ρ
  rintro h ⟨r,hr'⟩
  have hv (v : Fin n → k) : (ρ h).val.mulVec (e (v,0,0)) = e (h.val.val.mulVec v,0,0) := by
    rw [eq,Matrix.mulVec_zero]
    have z : (⟨τ H m h (0 : U).val,hu h _ (0 : U).property⟩ : U) = 0 := by
      apply Subtype.ext
      exact map_zero _
    rw [z]
  have aux (v : Fin n → k) (i : ℕ) : (((ρ h).val - 1)^i).mulVec (e (v,0,0)) =
      e (((h.val.val - 1)^i).mulVec v,0,0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec,ih,Matrix.sub_mulVec,Matrix.one_mulVec,hv,← map_sub,
        pow_succ',← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
      simp; rfl
  refine ⟨r,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  have hx := aux (Pi.single i 1) r
  rw [hr',Matrix.zero_mulVec,← map_zero e] at hx
  exact (congrArg Prod.fst (e.injective hx)).symm.trans (Matrix.zero_mulVec _).symm

end
end Exc1198
namespace Exc1198
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

theorem hsplit (H : Subgroup (Mat k n)ˣ) (m : ℕ) (hc : Zclosed H) (hr : Red H) :
    HSplit H m := by
  intro U W hfin ha hu hw sw
  obtain ⟨d,ρ,e,reg,eq⟩ := augmented H U ha hu
  have gc := recover H U hu ρ e eq hc reg
  have gr := reflectUnip H U hu ρ e eq hr
  have nd := TupleDer.trace_nd ρ.range gc gr
  let i : U →ₗ[k] (Fin d → k) :=
    { toFun := fun x => e (0,0,x)
      map_add' := by
        intro x y
        rw [← map_add];simp
      map_smul' := by
        intro a x
        change e (0,0,a • x) = a • e (0,0,x)
        rw [← map_smul]
        simp }
  have inj : Function.Injective i := fun x y h => congrArg (fun p => p.2.2) (e.injective h)
  have act (g : H) (x : U) :
      (ρ g).val.mulVec (i x) = i ⟨τ H m g x.val,hu g _ x.property⟩ := by
    change (ρ g).val.mulVec (e (0,0,x)) = e _
    rw [eq,Matrix.mulVec_zero,Matrix.mulVec_zero]
  let S := W.comap U.subtype
  let T := S.map i
  have ts : ∀ g : ρ.range, ∀ v ∈ T, g.val.val.mulVec v ∈ T := by
    rintro ⟨_,g,rfl⟩ _ ⟨x,hx,rfl⟩
    exact ⟨_,sw g _ hx,(act g x).symm⟩
  obtain ⟨N,sn,co⟩ := AscOrbit.complement ρ.range gc T ts (AscGlue.projector ρ.range nd T ts)
  let Z := N.comap i
  refine ⟨Z.map U.subtype,?_,?_,?_⟩
  · rintro g _ ⟨x,hx,rfl⟩
    refine ⟨⟨_,hu g _ x.property⟩,?_,rfl⟩
    change i _ ∈ N
    rw [← act]
    exact sn ⟨_,g,rfl⟩ _ hx
  · rw [Submodule.disjoint_def]
    rintro _ hx ⟨x,hz,rfl⟩
    have xt : i x ∈ T := ⟨x,hx,rfl⟩
    have eqz := Submodule.disjoint_def.mp co.disjoint _ xt hz
    have xz := inj (eqz.trans (map_zero i).symm)
    rw [xz,map_zero]
  · apply le_antisymm
    · refine sup_le hw ?_
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    intro x hx
    let y : U := ⟨x,hx⟩
    have iy : i y ∈ T ⊔ N := by rw [co.sup_eq_top];exact Submodule.mem_top
    obtain ⟨_,⟨w,hw',rfl⟩,z,hz,sum⟩ := Submodule.mem_sup.mp iy
    have z' : y - w ∈ Z := by
      change i (y-w) ∈ N
      rw [map_sub,← sum,add_sub_cancel_left]
      exact hz
    have hsum := Submodule.add_mem_sup (show w.val ∈ W from hw')
      (show U.subtype (y-w) ∈ Z.map U.subtype from ⟨_,z',rfl⟩)
    change w.val + (x - w.val) ∈ W ⊔ Z.map U.subtype at hsum
    rwa [add_sub_cancel] at hsum

end Exc1198
