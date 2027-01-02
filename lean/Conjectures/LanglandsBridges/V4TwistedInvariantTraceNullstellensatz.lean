import Mathlib
import Conjectures.LanglandsBridges.BridgeExcursionCharacterOrbit.Characters
import Conjectures.LanglandsBridges.BridgeExcursionCharacterOrbit.Representation
import Conjectures.LanglandsBridges.BridgeExcursionCharacterOrbit.Reynolds

/-! ## Common zeroes of twisted invariant constraints -/

open Exc1198 MvPolynomial
noncomputable section
namespace Swirl
variable {k Γ : Type} [Field k] [Group Γ] {n m : ℕ} (L : Subgroup (Mat k n)ˣ) (t : Γ →* Equiv.Perm (Fin n))

def act (g : Γ) (a : Mat k n) := Matrix.of fun i j => a (t g⁻¹ i) (t g⁻¹ j)
def pm (g : Γ) : Mat k n := Matrix.of fun i j => if i=t g j then 1 else 0
def cd (a : (Mat k n)ˣ) (i : Bool × Fin n × Fin n) :=
  if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
def DC : Prop := ∀ g : (Mat k n)ˣ, (∀ f, (∀ u ∈ L, eval (cd u) f = 0) → eval (cd g) f = 0) → g ∈ L
def Reg (y : Fin m → Γ) (f : Fn L m) : Prop :=
  f ∈ A L m ∧ ∀ (a : L) (x b : Tu L m),
    (∀ i, (b i).val.val = a.val.val * (x i).val.val * act t (y i) a.val.inv) → f b = f x

end Swirl
end

/-! The action on the right now depends on the slot. We adapt the regular
    representation and splitting argument in Representation and Reynolds by
    uctpexx-hs, BridgeExcursionCharacterOrbit (Apache-2.0), commit
    9c7f9f20ad56aa42b11891609945e768ae09428f. -/
open Exc1198 MvPolynomial
noncomputable section
namespace Swirl
variable {k : Type} [Field k] {n m d : ℕ} (H : Subgroup (Mat k n)ˣ)
variable (Y : Fin m → H →* H)

def twist : H →* Module.End k (Fn H m) where
  toFun h :=
    { toFun := fun f x => f (fun i => h⁻¹ * x i * Y i h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' := by intros; ext f x; simp [mul_assoc]

lemma translate (t : Idx n m) (g : H) :
    twist H Y g (coord H m t) = ∑ j : Fin n, ∑ l : Fin n,
      (if t.1 then ((↑g.val⁻¹ : Mat k n) t.2.2.1 l * (Y t.2.1 g).val.val j t.2.2.2)
        else (↑((Y t.2.1 g).val⁻¹) : Mat k n) t.2.2.1 l * g.val.val j t.2.2.2) •
        coord H m (t.1,t.2.1,l,j) := by
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change coord H m t (fun i => g⁻¹ * x i * Y i g) = _
  rcases t with ⟨b,i,r,s⟩
  cases b <;> simp only [coord, Bool.false_eq_true, ↓reduceIte, Subgroup.coe_mul,
    Subgroup.coe_inv,mul_inv_rev,inv_inv,Units.val_mul, ← mul_assoc, Matrix.mul_apply,Finset.sum_mul]
    <;> apply Finset.sum_congr rfl <;> intro j _ <;> apply Finset.sum_congr rfl <;> intro l _
    <;> ring

theorem twistPlane :
    let W := Submodule.span k (Set.range (coord H m))
    FiniteDimensional k W ∧ W ≤ (A H m).toSubmodule ∧ stableAll (twist H Y) W := by
  intro W
  refine ⟨?_,Submodule.span_le.mpr ?_,?_⟩
  · exact Module.Finite.span_of_finite k (Set.finite_range _)
  · rintro _ ⟨t,rfl⟩
    exact ⟨MvPolynomial.X t, MvPolynomial.aeval_X _ _⟩
  intro g f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,rfl⟩ := hx
    rw [translate]
    exact W.sum_mem fun j _ => W.sum_mem fun l _ => W.smul_mem _
      (Submodule.subset_span (Set.mem_range_self _))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx

theorem twistFinite (f : Fn H m) (hf : f ∈ A H m) :
    ∃ U : Submodule k (Fn H m), FiniteDimensional k U ∧ U ≤ (A H m).toSubmodule ∧
      stableAll (twist H Y) U ∧ f ∈ U := by
  obtain ⟨p,rfl⟩ := hf
  change ∃ U : Submodule k (Fn H m), FiniteDimensional k U ∧ U ≤ (A H m).toSubmodule ∧
    stableAll (twist H Y) U ∧ MvPolynomial.aeval (coord H m) p ∈ U
  induction p using MvPolynomial.induction_on with
  | C c =>
    let W := Submodule.span k ({(1 : Fn H m)} : Set (Fn H m))
    refine ⟨W,?_,Submodule.span_le.mpr ?_,?_,?_⟩
    · exact Module.Finite.span_of_finite k (Set.finite_singleton _)
    · rintro y (rfl : y = 1)
      exact (A H m).one_mem
    · intro g x hx
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul]
      exact W.smul_mem _ (Submodule.subset_span (Set.mem_singleton 1))
    · rw [MvPolynomial.aeval_C,Algebra.algebraMap_eq_smul_one]
      exact W.smul_mem _ (Submodule.subset_span (Set.mem_singleton 1))
  | add p q hp hq =>
    obtain ⟨U,fu,au,su,pu⟩ := hp
    obtain ⟨W,fw,aw,sw,qw⟩ := hq
    refine ⟨U ⊔ W,inferInstance,sup_le au aw,?_,?_⟩
    · intro g x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨_,su g _ ha,_,sw g _ hb,rfl⟩
    · rw [map_add]
      exact Submodule.mem_sup.mpr ⟨_,pu,_,qw,rfl⟩
  | mul_X p t hp =>
    obtain ⟨U,fu,au,su,pu⟩ := hp
    let W := Submodule.span k (Set.range (coord H m))
    obtain ⟨fw,aw,sw⟩ := twistPlane H Y
    refine ⟨U * W,Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp fu).mul
      (Module.Finite.iff_fg.mp fw)),Submodule.mul_le.mpr
        (fun _ ha _ hb => (A H m).mul_mem (au ha) (aw hb)),?_,?_⟩
    · intro g x hx
      refine Submodule.mul_induction_on (C:=fun y => twist H Y g y ∈ U * W) hx ?_ ?_
      · intro a ha b hb
        exact Submodule.mul_mem_mul (su g a ha) (sw g b hb)
      · intro x y hx hy
        rw [map_add]; exact Submodule.add_mem _ hx hy
    · rw [map_mul,MvPolynomial.aeval_X]
      exact Submodule.mul_mem_mul pu (Submodule.subset_span (Set.mem_range_self _))

variable (dσ : Fin m → Equiv.Perm (Fin n))
    (hdσ : ∀ (i : Fin m) (g : H) (r s : Fin n), (Y i g).val.val r s = g.val.val (dσ i r) (dσ i s))
include hdσ

lemma slot_eval (x : Tu H m) (t : Idx n m) :
    (fun h : H => twist H Y h (coord H m t) x) ∈ GA H := by
  rcases t with ⟨b,i,r,s⟩
  let a := if b then (x i).val.val else (↑(x i).val⁻¹ : Mat k n)
  let u := if b then (Equiv.refl (Fin n)) else dσ i
  let v := if b then dσ i else (Equiv.refl (Fin n))
  have ee : (fun h : H => twist H Y h (coord H m (b,i,r,s)) x) =
      ∑ j : Fin n, (∑ l : Fin n, gcoord H (false,u r,u l) * algebraMap k (H → k) (a l j)) *
        gcoord H (true,v j,v s) := by
    funext h
    have inv (l p) : (↑((Y i h).val⁻¹) : Mat k n) l p = (↑h.val⁻¹ : Mat k n) (dσ i l) (dσ i p) := by
      simpa only [map_inv,Subgroup.coe_inv] using hdσ i h⁻¹ l p
    change coord H m (b,i,r,s) (fun l => h⁻¹ * x l * Y l h) = _
    cases b <;> simp only [coord, Bool.false_eq_true, ↓reduceIte, Subgroup.coe_mul,
      Subgroup.coe_inv, mul_inv_rev,inv_inv, Units.val_mul, ← mul_assoc, Matrix.mul_apply,
      Finset.sum_apply, gcoord, Pi.mul_apply, Pi.algebraMap_apply,
      a,u,v,Equiv.refl_apply,inv,hdσ] <;> rfl
  rw [ee]
  apply (GA H).sum_mem
  intro j _
  refine (GA H).mul_mem ?_ (reg_coord H _)
  exact (GA H).sum_mem (fun l _ => (GA H).mul_mem (reg_coord H _) ((GA H).algebraMap_mem _))

theorem reg_eval (x : Tu H m) (f : Fn H m) (hf : f ∈ A H m) :
    (fun h : H => twist H Y h f x) ∈ GA H := by
  obtain ⟨p,rfl⟩ := hf
  change (fun h : H => twist H Y h (aeval (coord H m) p) x) ∈ GA H
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact (GA H).algebraMap_mem c
  | add p q hp hq =>
    rw [map_add]
    exact (GA H).add_mem hp hq
  | mul_X p t hp =>
    rw [map_mul,aeval_X]
    exact (GA H).mul_mem hp (slot_eval H Y dσ hdσ x t)

theorem reg_tau (U : Submodule k (Fn H m)) [FiniteDimensional k U]
    (ha : U ≤ (A H m).toSubmodule) (hu : ∀ h : H, ∀ x ∈ U, twist H Y h x ∈ U)
    (x : U) (φ : Module.Dual k U) :
    (fun h : H => φ ⟨twist H Y h x.val,hu h x.val x.property⟩) ∈ GA H := by
  let r : Module.Dual k U →ₗ[k] (H → k) :=
    { toFun := fun ψ h => ψ ⟨twist H Y h x.val,hu h x.val x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P := (GA H).toSubmodule.comap r
  have he (y : Tu H m) : (LinearMap.proj y).comp U.subtype ∈ P :=
    reg_eval H Y dσ hdσ y x.val (ha x.property)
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

theorem augmented (U : Submodule k (Fn H m)) [FiniteDimensional k U]
    (ha : U ≤ (A H m).toSubmodule) (hu : ∀ h : H, ∀ x ∈ U, twist H Y h x ∈ U) :
    ∃ (d : ℕ) (ρ : H →* (Mat k d)ˣ)
      (e : ((Fin n → k) × (Fin n → k) × U) ≃ₗ[k] (Fin d → k)),
      (∀ i j, (fun h => (ρ h).val i j) ∈ GA H) ∧
      ∀ (h : H) (v w : Fin n → k) (x : U),
        (ρ h).val.mulVec (e (v,w,x)) =
          e (h.val.val.mulVec v,(↑h.val⁻¹ : Mat k n).transpose.mulVec w,
            ⟨twist H Y h x.val,hu h x.val x.property⟩) := by
  let r : H →* Module.End k ((Fin n → k) × (Fin n → k) × U) := {
    toFun h := h.val.val.toLin'.prodMap
      ((↑h.val⁻¹ : Mat k n).transpose.toLin'.prodMap ((twist H Y h).restrict (hu h)))
    map_one' := by
      apply LinearMap.ext
      rintro ⟨v,w,x⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
      · change (1 : Mat k n).mulVec v = v
        rw [Matrix.one_mulVec]
      · change (↑((1 : H).val⁻¹) : Mat k n).transpose.mulVec w = w
        simp
      · change twist H Y 1 x.val = x.val
        rw [map_one]; rfl
    map_mul' g h := by
      apply LinearMap.ext
      rintro ⟨v,w,x⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
      · exact (Matrix.mulVec_mulVec v g.val.val h.val.val).symm
      · change (↑((g*h).val⁻¹) : Mat k n).transpose.mulVec w =
          (↑g.val⁻¹ : Mat k n).transpose.mulVec ((↑h.val⁻¹ : Mat k n).transpose.mulVec w)
        rw [Subgroup.coe_mul,mul_inv_rev,Units.val_mul,Matrix.transpose_mul,Matrix.mulVec_mulVec]
      · change twist H Y (g*h) x.val = twist H Y g (twist H Y h x.val)
        rw [map_mul]; rfl }
  have reg : ∀ v, ∀ φ : Module.Dual k ((Fin n → k) × (Fin n → k) × U),
      (fun h => φ (r h v)) ∈ GA H := by
    rintro ⟨v,w,x⟩ φ
    exact reg_prod H (fun h => h.val.val.mulVec v) _
      (reg_vec H _ v (fun i j => reg_coord H (true,i,j)))
      (reg_prod H (fun h => (↑h.val⁻¹ : Mat k n).transpose.mulVec w) _
        (reg_vec H _ w (fun i j => reg_coord H (false,j,i))) (reg_tau H Y dσ hdσ U ha hu x)) φ
  obtain ⟨d,ρ,e,hρ,he⟩ := matrix_rep H r reg
  exact ⟨d,ρ,e,hρ,fun h v w x => he h (v,w,x)⟩

omit hdσ

variable (U : Submodule k (Fn H m)) (hu : ∀ h : H, ∀ x ∈ U, twist H Y h x ∈ U)
    (ρ : H →* (Mat k d)ˣ) (e : ((Fin n → k) × (Fin n → k) × U) ≃ₗ[k] (Fin d → k))
    (eq : ∀ (h : H) (v w : Fin n → k) (x : U), (ρ h).val.mulVec (e (v,w,x)) =
      e (h.val.val.mulVec v,(↑h.val⁻¹ : Mat k n).transpose.mulVec w,
        ⟨twist H Y h x.val,hu h x.val x.property⟩))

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
    have z : (⟨twist H Y h (0 : U).val,hu h _ (0 : U).property⟩ : U) = 0 := by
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

section main
variable [IsAlgClosed k] [CharZero k]
include hdσ
theorem twistSplit (hc : Zclosed H) (hr : Red H) :
    ∀ U : Submodule k (Fn H m), FiniteDimensional k U → U ≤ (A H m).toSubmodule →
      stableAll (twist H Y) U → splitOn (twist H Y) U := by
  intro U hfin ha hu W hw sw
  obtain ⟨d,ρ,e,reg,eq⟩ := augmented H Y dσ hdσ U ha hu
  have gc := recover H Y U hu ρ e eq hc reg
  have gr := reflectUnip H Y U hu ρ e eq hr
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
      (ρ g).val.mulVec (i x) = i ⟨twist H Y g x.val,hu g _ x.property⟩ := by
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

end main

end Swirl
end

open Exc1198 MvPolynomial
noncomputable section
namespace Swirl
variable {k Γ : Type} [Field k] [Group Γ] {n m : ℕ} (H : Subgroup (Mat k n)ˣ) (t : Γ →* Equiv.Perm (Fin n))

theorem normalize (y : Fin m → Γ)
    (hs : ∀ g : Γ, ∀ x ∈ H, ∃ u ∈ H, u.val = act t g x.val) :
    ∃ Y : Fin m → H →* H, ∀ i g, (Y i g).val.val = act t (y i) g.val.val := by
  have h (i) (x : H) : ∃ u : H, u.val.val = act t (y i) x.val.val := by
    obtain ⟨v,hv,h⟩ := hs (y i) x.val x.property
    exact ⟨⟨v,hv⟩,h⟩
  choose Y he using h
  have h1 (i) : Y i 1 = 1 := by
    apply Subtype.ext; apply Units.ext
    rw [he]
    change act t (y i) (1 : Mat k n) = 1
    ext a b
    simp [act,Matrix.one_apply]
  have hm (i) (g h : H) : Y i (g*h) = Y i g * Y i h := by
    apply Subtype.ext; apply Units.ext
    rw [Subgroup.coe_mul,Units.val_mul,he,he,he]
    exact (Matrix.submatrix_mul_equiv g.val.val h.val.val (t (y i)⁻¹) (t (y i)⁻¹) (t (y i)⁻¹)).symm
  exact ⟨fun i => ⟨⟨Y i,h1 i⟩,hm i⟩,he⟩

lemma red_of (h : ∀ N : Subgroup H, N.Normal → (∀ g ∈ N,(g.val.val-1)^n=0) → N=⊥) : Red H := by
  intro N hn hu
  apply h N hn
  intro g hg
  let a := g.val.val - 1
  obtain ⟨r,hr⟩ := (show IsNilpotent a from hu ⟨g,hg⟩)
  have hz : (Matrix.toLin' a)^r = 0 := by rw [← Matrix.toLin'_pow,hr,map_zero]
  have u := Module.End.ker_pow_le_ker_pow_finrank (Matrix.toLin' a) r
  rw [hz,LinearMap.ker_zero,Module.finrank_pi,Fintype.card_fin,top_le_iff] at u
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_pow,map_zero]
  exact LinearMap.ker_eq_top.mp u

theorem project [CharZero k] [IsAlgClosed k] (y : Fin m → Γ)
    (hc : HClosed H) (hr : Red H)
    (hs : ∀ g : Γ, ∀ x ∈ H, ∃ u ∈ H, u.val = act t g x.val) :
    ∃ E : A H m →ₗ[k] A H m, E 1 = 1 ∧ (∀ f, Reg H t y (E f).val) ∧
      ∀ a b : A H m, Reg H t y a.val → E (a*b) = a*E b := by
  obtain ⟨Y,hY⟩ := normalize H t y hs
  let T := twist H Y
  let N := (⊤ : Subgroup H)
  let M := (A H m).toSubmodule
  let D := dif T N M
  have hn : N.Normal := by unfold N; infer_instance
  have loc := twistFinite H Y
  have sp := twistSplit H Y (fun i => t (y i)⁻¹)
    (fun i h r s => congrArg (fun z => z r s) (hY i h)) hc hr
  have iffFix (x : A H m) : (∀ g : N, T g.val x.val = x.val) ↔ Reg H t y x.val := by
    refine ⟨fun h => ⟨x.property,?_⟩,?_⟩
    · intro a p b eq
      have hb : b = (fun i => (a⁻¹)⁻¹ * p i * Y i a⁻¹) := by
        funext i
        apply Subtype.ext; apply Units.ext
        rw [inv_inv,Subgroup.coe_mul,Subgroup.coe_mul,Units.val_mul,Units.val_mul,hY]
        exact eq i
      rw [hb]
      exact congrFun (h ⟨a⁻¹,Subgroup.mem_top _⟩) p
    intro h g
    funext p
    apply h.2 g.val⁻¹ p (fun i => g.val⁻¹ * p i * Y i g.val)
    intro i
    rw [Subgroup.coe_mul,Subgroup.coe_mul,Units.val_mul,Units.val_mul,hY,Subgroup.coe_inv]
    rfl
  have hx (x : A H m) : ∃ v : A H m, (∀ g : N, T g.val v.val = v.val) ∧ x.val - v.val ∈ D := by
    obtain ⟨v,hv,_,hfix,hd⟩ := project_in T N M loc hn sp ⊤ (fun _ _ _ => Submodule.mem_top)
      x.val x.property Submodule.mem_top
    exact ⟨⟨v,hv⟩,hfix,hd⟩
  choose e fe de using hx
  have uniq (x z : A H m) (hz : ∀ g : N, T g.val z.val = z.val) (hd : x.val-z.val ∈ D) : e x=z := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply dif_fixed T N M loc hn sp
    · simpa only [sub_sub_sub_cancel_left] using D.sub_mem hd (de x)
    intro g
    rw [map_sub,fe,hz]
  let E : A H m →ₗ[k] A H m :=
    { toFun := e
      map_add' := fun x z => uniq _ _ (fun g => by
        change T g.val ((e x).val + (e z).val) = _
        rw [map_add,fe,fe]; rfl) (by
        change x.val+z.val-((e x).val+(e z).val) ∈ D
        rw [add_sub_add_comm]
        exact D.add_mem (de x) (de z))
      map_smul' := fun c x => uniq _ _ (fun g => by
        change T g.val (c • (e x).val) = _
        rw [map_smul,fe]; rfl) (by
        change c • x.val-c • (e x).val ∈ D
        rw [← smul_sub]
        exact D.smul_mem c (de x)) }
  refine ⟨E,uniq 1 1 (fun _ => rfl) (by simp),fun f => (iffFix _).mp (fe f),?_⟩
  intro a b h
  have ha := (iffFix a).mpr h
  have hmul (g : N) (u : Fn H m) : T g.val (a.val*u) = a.val*T g.val u := by
    change T g.val a.val * T g.val u = _
    rw [ha]
  have mulD (v : Fn H m) (hv : v ∈ D) : a.val*v ∈ D := by
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨g,u,hu,rfl⟩ := hz
      have hq := dif_mem T N M g _ ((A H m).mul_mem a.property hu)
      rw [hmul] at hq
      rwa [mul_sub]
    | zero => rw [mul_zero]; exact D.zero_mem
    | add v z _ _ hv hz => rw [mul_add]; exact D.add_mem hv hz
    | smul c v _ hv => rw [mul_smul_comm]; exact D.smul_mem c hv
  refine uniq _ _ (fun g => ?_) ?_
  · change T g.val (a.val*(e b).val) = _
    rw [hmul,fe]; rfl
  change a.val*b.val-a.val*(e b).val ∈ D
  rw [← mul_sub]
  exact mulD _ (de b)

end Swirl
end

open Exc1198 MvPolynomial
noncomputable section
namespace Swirl

def polyMat (k : Type) [CommRing k] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

def detPoly (k : Type) [CommRing k] (n : ℕ) : MvPolynomial (Fin n × Fin n) k :=
  (polyMat k n).det

def adjPoly (k : Type) [CommRing k] (n : ℕ) (i j : Fin n) :
    MvPolynomial (Fin n × Fin n) k :=
  (polyMat k n).adjugate i j

lemma eval_detPoly {k : Type} [CommRing k] {n : ℕ} (a : Mat k n) :
    MvPolynomial.eval (fun t : Fin n × Fin n => a t.1 t.2) (detPoly k n) = a.det := by
  unfold detPoly polyMat
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

lemma eval_adjPoly {k : Type} [CommRing k] {n : ℕ} (a : Mat k n) (i j : Fin n) :
    MvPolynomial.eval (fun t : Fin n × Fin n => a t.1 t.2) (adjPoly k n i j)
      = Matrix.adjugate a i j := by
  unfold adjPoly
  have hmat : (polyMat k n).map
      (⇑(MvPolynomial.eval (fun t : Fin n × Fin n => a t.1 t.2))) = a := by
    ext r s
    simp [polyMat]
  have h := congrArg (fun M : Mat k n => M i j)
    ((MvPolynomial.eval (fun t : Fin n × Fin n => a t.1 t.2)).map_adjugate
      (polyMat k n))
  simp only [RingHom.mapMatrix_apply] at h
  rwa [hmat] at h

lemma det_smul_inv {k : Type} [CommRing k] {n : ℕ} (a : (Mat k n)ˣ) :
    a.val.det • (a.inv : Mat k n) = Matrix.adjugate a.val := by
  calc a.val.det • (a.inv : Mat k n)
      = (a.val.det • (1 : Mat k n)) * (a.inv : Mat k n) := by
          rw [Matrix.smul_mul, Matrix.one_mul]
    _ = (Matrix.adjugate a.val * a.val) * a.inv := by rw [Matrix.adjugate_mul]
    _ = Matrix.adjugate a.val * (a.val * a.inv) := by rw [Matrix.mul_assoc]
    _ = Matrix.adjugate a.val * 1 := by rw [a.val_inv]
    _ = Matrix.adjugate a.val := by rw [Matrix.mul_one]

lemma clear_denom {k : Type} [Field k] {n : ℕ}
    (q : MvPolynomial (Bool × Fin n × Fin n) k) :
    ∃ (N : ℕ) (P : MvPolynomial (Fin n × Fin n) k), ∀ a : (Mat k n)ˣ,
      (MvPolynomial.eval (fun t : Fin n × Fin n => a.val t.1 t.2)) P
        = a.val.det ^ N * (MvPolynomial.eval (cd a)) q := by
  induction q using MvPolynomial.induction_on with
  | C c =>
      refine ⟨0, MvPolynomial.C c, ?_⟩
      intro a
      simp
  | add p q hp hq =>
      obtain ⟨Np, Pp, hPp⟩ := hp
      obtain ⟨Nq, Pq, hPq⟩ := hq
      let N := max Np Nq
      refine ⟨N, detPoly k n ^ (N - Np) * Pp + detPoly k n ^ (N - Nq) * Pq, ?_⟩
      intro a
      have hD : (MvPolynomial.eval (fun t : Fin n × Fin n => a.val t.1 t.2)) (detPoly k n)
          = a.val.det := eval_detPoly a.val
      have hp' := hPp a
      have hq' := hPq a
      simp only [map_add, map_mul, map_pow, hD, hp', hq']
      have h1 : a.val.det ^ (N - Np) * a.val.det ^ Np = a.val.det ^ N := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_left Np Nq)]
      have h2 : a.val.det ^ (N - Nq) * a.val.det ^ Nq = a.val.det ^ N := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right Np Nq)]
      calc
        a.val.det ^ (N - Np) * (a.val.det ^ Np * (MvPolynomial.eval (cd a)) p) +
            a.val.det ^ (N - Nq) * (a.val.det ^ Nq * (MvPolynomial.eval (cd a)) q)
          = (a.val.det ^ (N - Np) * a.val.det ^ Np) * (MvPolynomial.eval (cd a)) p +
              (a.val.det ^ (N - Nq) * a.val.det ^ Nq) * (MvPolynomial.eval (cd a)) q := by ring
        _ = a.val.det ^ N * (MvPolynomial.eval (cd a)) p +
              a.val.det ^ N * (MvPolynomial.eval (cd a)) q := by rw [h1, h2]
        _ = a.val.det ^ N * ((MvPolynomial.eval (cd a)) p +
              (MvPolynomial.eval (cd a)) q) := by ring
  | mul_X p s hp =>
      obtain ⟨Np, Pp, hPp⟩ := hp
      rcases s with ⟨b, i, j⟩
      cases b
      · refine ⟨Np + 1, Pp * adjPoly k n i j, ?_⟩
        intro a
        have hAdj : (MvPolynomial.eval (fun t : Fin n × Fin n => a.val t.1 t.2))
            (adjPoly k n i j) = a.val.det * a.inv i j := by
          have h := congrFun (congrFun (det_smul_inv a) i) j
          rw [Matrix.smul_apply, smul_eq_mul] at h
          rw [eval_adjPoly a.val i j, ← h]
        have hp' := hPp a
        simp only [map_mul, MvPolynomial.eval_X, hp', hAdj, cd,
          Bool.false_eq_true, ite_false]
        rw [pow_succ]
        ring
      · refine ⟨Np, Pp * MvPolynomial.X (i, j), ?_⟩
        intro a
        have hp' := hPp a
        simp only [map_mul, MvPolynomial.eval_X, hp', cd, ite_true]
        ring

theorem closed {k : Type} [Field k] {n : ℕ}
    (L : Subgroup (Mat k n)ˣ) (hc : DC L) : Exc1198.HClosed L := by
  intro g hg
  apply hc g
  intro q hq
  obtain ⟨N, P, hP⟩ := clear_denom q
  have hPzero : (MvPolynomial.eval (fun t : Fin n × Fin n => g.val t.1 t.2)) P = 0 := by
    apply hg P
    intro h
    rw [hP h.val, hq h.val h.property, mul_zero]
  have hgP := hP g
  rw [hPzero] at hgP
  have hdet : g.val.det ≠ 0 := by
    intro hzero
    have hmul : g.val.det * g.inv.det = 1 := by
      rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
    rw [hzero, zero_mul] at hmul
    exact zero_ne_one hmul
  exact (mul_eq_zero.mp hgP.symm).resolve_left (pow_ne_zero N hdet)

end Swirl
end

open Exc1198 MvPolynomial
noncomputable section
namespace Swirl

theorem common {k Γ : Type} [Field k] [IsAlgClosed k] [Group Γ] {n m : ℕ}
    (L : Subgroup (Mat k n)ˣ) (t : Γ →* Equiv.Perm (Fin n)) (y : Fin m → Γ)
    (hc : HClosed L) (bad : Fn L m → Prop) (hb : ∀ f, bad f → Reg L t y f)
    (E : A L m →ₗ[k] A L m)
    (h1 : E 1 = 1)
    (hi : ∀ f, Reg L t y (E f).val)
    (hm : ∀ a b : A L m, Reg L t y a.val → E (a*b) = a*E b)
    (hproper : ∀ s : ℕ, ∀ D B : Fin s → Fn L m,
      (∀ j, bad (D j)) → (∀ j, Reg L t y (B j)) → ¬ (∀ x, (∑ j, B j x * D j x) = 1)) :
    ∃ x : Tu L m, ∀ f, bad f → f x = 0 := by
  classical
  let S : Set (A L m) := {a | bad a.val}
  have hK : Ideal.span S ≠ ⊤ := by
    intro htop
    have h1K : (1 : A L m) ∈ Ideal.span S := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨s, c, g, hsum⟩ := (Submodule.mem_span_set' (R := A L m) (M := A L m)
      (s := S) (m := 1)).mp h1K
    let D : Fin s → Fn L m := fun j => ((g j : S) : A L m).val
    let B : Fin s → Fn L m := fun j => (E (c j)).val
    have hD : ∀ j, bad (D j) := fun j => (g j).property
    have hB : ∀ j, Reg L t y (B j) := fun j => hi (c j)
    have hpt : ∀ x : Tu L m, (∑ j, B j x * D j x) = 1 := by
      intro x
      have hE : (1 : A L m) = ∑ j, ((g j : S) : A L m) * E (c j) := by
        calc (1 : A L m) = E 1 := h1.symm
          _ = E (∑ j, c j • ((g j : S) : A L m)) := by rw [hsum]
          _ = ∑ j, E (c j • ((g j : S) : A L m)) := by rw [map_sum]
          _ = ∑ j, E (((g j : S) : A L m) * c j) := by
                apply Finset.sum_congr rfl; intro j _
                rw [smul_eq_mul, mul_comm]
          _ = ∑ j, ((g j : S) : A L m) * E (c j) := by
                apply Finset.sum_congr rfl; intro j _
                exact hm ((g j : S) : A L m) (c j) (hb (D j) (g j).property)
      have hv := congrArg (Subalgebra.val (S := A L m)) hE
      simp only [map_one, map_sum, map_mul] at hv
      have hvx := congrFun hv x
      simp only [Pi.one_apply, Finset.sum_apply, Pi.mul_apply] at hvx
      change (1 : k) = ∑ j, D j x * B j x at hvx
      rw [hvx]
      apply Finset.sum_congr rfl; intro j _
      exact mul_comm _ _
    exact hproper s D B hD hB hpt
  let J : Ideal (MvPolynomial (Idx n m) k) := Ideal.comap (readP L m) (Ideal.span S)
  have hJ : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Idx n m) k) ∈ J := by
      rw [htop]; exact Submodule.mem_top
    have h2 : readP L m 1 ∈ Ideal.span S := h1
    rw [map_one] at h2
    exact hK ((Ideal.eq_top_iff_one _).mpr h2)
  obtain ⟨z, hz⟩ := proper_pt hJ
  have hcoord : ∀ p : MvPolynomial (Idx n m) k,
      (∀ x : Tu L m, eval (point L m x) p = 0) → eval z p = 0 := by
    intro p hp
    apply hz p
    change readP L m p ∈ Ideal.span S
    have h0 : readP L m p = 0 := by
      apply Subtype.ext
      funext x
      exact (readP_apply L m p x).trans (hp x)
    rw [h0]
    exact Submodule.zero_mem _
  obtain ⟨x, hx⟩ := coordClosed L m hc z hcoord
  refine ⟨x, ?_⟩
  intro f hf
  have hreg := hb f hf
  obtain ⟨p, hp⟩ := (mem_A f).mp hreg.1
  have hpp : readP L m p = (⟨f, hreg.1⟩ : A L m) := by
    apply Subtype.ext
    funext x
    exact (readP_apply L m p x).trans (hp x).symm
  have hpJ : p ∈ J := by
    change readP L m p ∈ Ideal.span S
    rw [hpp]
    refine Ideal.subset_span ?_
    show bad f
    exact hf
  have hz0 : eval z p = 0 := hz p hpJ
  calc f x = eval (point L m x) p := hp x
    _ = eval z p := by rw [hx]
    _ = 0 := hz0

end Swirl
end

open Exc1198 MvPolynomial
noncomputable section
namespace Swirl

private lemma const_mem {k : Type} [Field k] {n : ℕ}
    (L : Subgroup (Mat k n)ˣ) (m : ℕ) (c : k) :
    (fun _ : Tu L m => c) ∈ A L m := by
  exact (mem_A (fun _ : Tu L m => c)).mpr ⟨C c, fun x => by simp⟩

private lemma entry_mem {k : Type} [Field k] {n m : ℕ}
    (L : Subgroup (Mat k n)ˣ) (i : Fin m) (r s : Fin n) :
    (fun x : Tu L m => (x i).val.val r s) ∈ A L m := by
  exact (mem_A (fun x : Tu L m => (x i).val.val r s)).mpr
    ⟨X (true, i, r, s), fun x => by simp [coord]⟩

private lemma act_mul_pm {k Γ : Type} [Field k] [Group Γ] {n : ℕ}
    (t : Γ →* Equiv.Perm (Fin n)) (g : Γ) (a : Mat k n) :
    act t g a * pm t g = pm t g * a := by
  ext i j
  have hi (x : Fin n) : i = (t g) x ↔ x = (t g)⁻¹ i := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp only [Matrix.mul_apply,act,pm,Matrix.of_apply,map_inv,ite_mul,mul_ite,
    mul_one,mul_zero,one_mul,zero_mul,hi]
  simp

private lemma factor_entry_mem {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}
    (L : Subgroup (Mat k n)ˣ) (t : Γ →* Equiv.Perm (Fin n)) (y : Fin m → Γ)
    (i : Fin m) (r s : Fin n) :
    (fun x : Tu L m => ((((x i).val.val * pm t (y i)) : Mat k n)) r s) ∈ A L m := by
  have h : (fun x : Tu L m => ((((x i).val.val * pm t (y i)) : Mat k n)) r s)
      = fun x : Tu L m => ∑ j : Fin n,
          (x i).val.val r j * (if j = t (y i) s then (1 : k) else 0) := by
    funext x
    rw [Matrix.mul_apply]
    simp [pm]
  rw [h]
  have hsum : (∑ j : Fin n,
      ((fun x : Tu L m => (x i).val.val r j) *
        (fun _ : Tu L m => (if j = t (y i) s then (1 : k) else 0)))) ∈ A L m := by
    exact (A L m).sum_mem (fun j _ =>
      (A L m).mul_mem (entry_mem L i r j)
        (const_mem L m (if j = t (y i) s then (1 : k) else 0)))
  convert hsum using 1
  funext x
  simp only [Finset.sum_apply, Pi.mul_apply]

private lemma prod_entry_mem {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}
    (L : Subgroup (Mat k n)ˣ) (t : Γ →* Equiv.Perm (Fin n)) (y : Fin m → Γ)
    (w : List (Fin m)) :
    ∀ r s : Fin n,
      (fun x : Tu L m =>
        ((((w.map (fun i => (((x i).val.val * pm t (y i)) : Mat k n))).prod) : Mat k n)) r s) ∈ A L m := by
  induction w with
  | nil =>
      intro r s
      have h : (fun x : Tu L m =>
          ((((List.map (fun i => (((x i).val.val * pm t (y i)) : Mat k n)) []).prod) : Mat k n)) r s)
          = fun _ : Tu L m => (if r = s then (1 : k) else 0) := by
        funext x
        simp [Matrix.one_apply]
      rw [h]
      exact const_mem L m _
  | cons i w ih =>
      intro r s
      have h : (fun x : Tu L m =>
          (((((i :: w).map (fun i => (((x i).val.val * pm t (y i)) : Mat k n))).prod) : Mat k n)) r s)
          = fun x : Tu L m => ∑ j : Fin n,
              (((((x i).val.val * pm t (y i)) : Mat k n)) r j) *
                (((((w.map (fun i => (((x i).val.val * pm t (y i)) : Mat k n))).prod) : Mat k n)) j s) := by
        funext x
        simp only [List.map_cons, List.prod_cons]
        conv_lhs => rw [Matrix.mul_apply]
      rw [h]
      have hsum : (∑ j : Fin n,
          ((fun x : Tu L m => (((((x i).val.val * pm t (y i)) : Mat k n)) r j)) *
            (fun x : Tu L m =>
              (((((w.map (fun i => (((x i).val.val * pm t (y i)) : Mat k n))).prod) : Mat k n)) j s))))
          ∈ A L m := by
        exact (A L m).sum_mem (fun j _ =>
          (A L m).mul_mem (factor_entry_mem L t y i r j) (ih j s))
      convert hsum using 1
      funext x
      simp only [Finset.sum_apply, Pi.mul_apply]

private lemma trace_mem {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}
    (L : Subgroup (Mat k n)ˣ) (t : Γ →* Equiv.Perm (Fin n)) (y : Fin m → Γ)
    (w : List (Fin m)) :
    (fun x : Tu L m =>
      Matrix.trace ((w.map (fun i => (((x i).val.val * pm t (y i)) : Mat k n))).prod)) ∈ A L m := by
  have h : (fun x : Tu L m =>
        Matrix.trace ((w.map (fun i => (((x i).val.val * pm t (y i)) : Mat k n))).prod))
      = fun x : Tu L m => ∑ r : Fin n,
          (((w.map (fun i => (((x i).val.val * pm t (y i)) : Mat k n))).prod) : Mat k n) r r := by
    funext x
    simp [Matrix.trace]
  rw [h]
  have hsum : (∑ r : Fin n,
      (fun x : Tu L m =>
        ((((w.map (fun i => (((x i).val.val * pm t (y i)) : Mat k n))).prod) : Mat k n) r r)))
      ∈ A L m := by
    exact (A L m).sum_mem (fun r _ => prod_entry_mem L t y w r r)
  convert hsum using 1
  funext x
  simp only [Finset.sum_apply]

private lemma prod_conj {k : Type} [Field k] {n m : ℕ}
    (w : List (Fin m)) (A B : Mat k n) (hAB : A * B = 1) (hBA : B * A = 1)
    (M : Fin m → Mat k n) :
    (w.map (fun i => A * M i * B)).prod = A * (w.map M).prod * B := by
  induction w with
  | nil => simp [hAB]
  | cons i w ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih]
      calc
        (A * M i * B) * (A * (w.map M).prod * B)
            = (A * M i) * (B * A) * ((w.map M).prod * B) := by
                simp only [Matrix.mul_assoc]
        _ = A * (M i * (w.map M).prod) * B := by
                rw [hBA]
                simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma trace_conj {k : Type} [Field k] {n : ℕ}
    (A M B : Mat k n) (hBA : B * A = 1) :
    Matrix.trace (A * M * B) = Matrix.trace M := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm A (M * B), Matrix.mul_assoc, hBA,
    Matrix.mul_one]

variable {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}
  (L : Subgroup (Mat k n)ˣ) (t : Γ →* Equiv.Perm (Fin n)) (y : Fin m → Γ)

theorem word (w : List (Fin m)) (c : k) :
    Reg L t y (fun x =>
      Matrix.trace ((w.map (fun i => (x i).val.val * pm t (y i))).prod) - c) := by
  constructor
  · have ht : (fun x : Tu L m =>
        Matrix.trace ((w.map (fun i => (x i).val.val * pm t (y i))).prod)) ∈ A L m :=
      trace_mem L t y w
    have hc : (fun _ : Tu L m => c) ∈ A L m := const_mem L m c
    exact (A L m).sub_mem ht hc
  · intro a x b h
    have hAB : (a.val.val : Mat k n) * (a.val.inv : Mat k n) = 1 := by
      simp
    have hBA : (a.val.inv : Mat k n) * (a.val.val : Mat k n) = 1 := by
      simp
    have hfac : ∀ i : Fin m,
        (b i).val.val * pm t (y i)
          = a.val.val * ((x i).val.val * pm t (y i)) * (a.val.inv : Mat k n) := by
      intro i
      calc
        (b i).val.val * pm t (y i)
            = (a.val.val * (x i).val.val * act t (y i) (a.val.inv : Mat k n)) *
                pm t (y i) := by rw [h i]
        _ = a.val.val * (x i).val.val *
              (act t (y i) (a.val.inv : Mat k n) * pm t (y i)) := by
              rw [Matrix.mul_assoc]
        _ = a.val.val * (x i).val.val *
              (pm t (y i) * (a.val.inv : Mat k n)) := by
              rw [act_mul_pm]
        _ = a.val.val * ((x i).val.val * pm t (y i)) *
              (a.val.inv : Mat k n) := by
              simp only [Matrix.mul_assoc]
    have hmap : w.map (fun i => (b i).val.val * pm t (y i))
        = w.map (fun i =>
            a.val.val * ((x i).val.val * pm t (y i)) * (a.val.inv : Mat k n)) := by
      apply List.map_congr_left
      intro i hi
      exact hfac i
    have hprod := prod_conj w a.val.val (a.val.inv : Mat k n) hAB hBA
      (fun i => (x i).val.val * pm t (y i))
    change Matrix.trace ((w.map (fun i => (b i).val.val * pm t (y i))).prod) - c =
      Matrix.trace ((w.map (fun i => (x i).val.val * pm t (y i))).prod) - c
    rw [hmap, hprod]
    rw [trace_conj a.val.val
      ((w.map (fun i => (x i).val.val * pm t (y i))).prod)
      (a.val.inv : Mat k n) hBA]

theorem single (i : Fin m) (f : Fn L 1)
    (hf : Reg L t (fun _ : Fin 1 => y i) f) (c : k) :
    Reg L t y (fun x => f (fun _ => x i) - c) := by
  constructor
  · obtain ⟨p, hp⟩ := (mem_A f).mp hf.1
    let σ : Idx n 1 → Idx n m := fun t => (t.1, i, t.2.2.1, t.2.2.2)
    refine (mem_A (fun x : Tu L m => f (fun _ : Fin 1 => x i) - c)).mpr
      ⟨rename σ p - C c, fun x => ?_⟩
    have hcoord : ((fun t : Idx n m => coord L m t x) ∘ σ)
        = fun t : Idx n 1 => coord L 1 t (fun _ : Fin 1 => x i) := by
      funext t
      rcases t with ⟨b, j, r, s⟩
      cases b <;> simp [coord, σ]
    rw [map_sub, eval_rename, eval_C, hcoord, ← hp (fun _ : Fin 1 => x i)]
  · intro a x b h
    have hb : f (fun _ : Fin 1 => b i) = f (fun _ : Fin 1 => x i) := by
      apply hf.2 a (fun _ : Fin 1 => x i) (fun _ : Fin 1 => b i)
      intro j
      simpa using h i
    change f (fun _ : Fin 1 => b i) - c = f (fun _ : Fin 1 => x i) - c
    rw [hb]

end Swirl
end

open Exc1198 MvPolynomial Swirl

lemma Swirl.coord_transfer {k : Type} [Field k] {n m : ℕ} (H : Subgroup (Mat k n)ˣ)
    (f : Fn H m) : (∃ p : MvPolynomial (Fin m × Bool × Fin n × Fin n) k,
      ∀ x : Tu H m, f x = eval (fun a => cd (x a.1).val a.2) p) ↔ f ∈ A H m := by
  rw [mem_A]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨rename (fun a => (a.2.1,a.1,a.2.2)) p,fun x => ?_⟩
    rw [hp,eval_rename]
    suffices h : (fun a : Fin m × Bool × Fin n × Fin n => cd (x a.1).val a.2) =
        (fun a => coord H m (a.2.1,a.1,a.2.2) x) by rw [h]; rfl
    funext a
    rcases a with ⟨i,b,r,s⟩
    cases b <;> rfl
  · rintro ⟨p,hp⟩
    refine ⟨rename (fun a => (a.2.1,a.1,a.2.2)) p,fun x => ?_⟩
    rw [hp,eval_rename]
    suffices h : (fun a : Idx n m => coord H m a x) =
        (fun a => cd (x a.2.1).val (a.1,a.2.2)) by rw [h]; rfl
    funext a
    rcases a with ⟨b,i,r,s⟩
    cases b <;> rfl

set_option maxHeartbeats 2500000 in
theorem Conjectures.LanglandsBridges.V4TwistedInvariantTraceNullstellensatz : (by
  classical
  exact
  ∀ (k Γ U:Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Γ] (n:ℕ),
  let I:=Fin n
  let M:=Matrix I I k
  let Z:=Bool×I×I
  ∀ (L:Subgroup Mˣ) (τ:Γ→* Equiv.Perm I),
  let act:=fun (g:Γ) (a:M)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let cd:=fun (a:Mˣ) (i:Z)=>
  if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
  let vn:=fun f:MvPolynomial Z k=>∀ g∈L,MvPolynomial.eval (cd g) f=0
  (∀ g:Mˣ,(∀ f,vn f→MvPolynomial.eval (cd g) f=0)→ g ∈ L)→
  (∀ f h,vn (f*h)→vn f∨vn h)→
  (∀ N:Subgroup L,N.Normal→(∀ g∈N,(g.val.val-1)^n=0)→N=⊥)→
  (∀ g:Γ,∀ x∈L,∃ y∈L,y.val=act g x.val)→
  let pm:=fun g:Γ=> (Matrix.of fun i j=> if i=τ g j then 1 else 0:M)
  let X:=fun m:ℕ=> Fin m→ L
  let reg:=fun (m:ℕ) (y:Fin m→ Γ) (f:X m→ k)=>
  (∃ p:MvPolynomial (Fin m × Z) k,∀ x:X m,
  f x=MvPolynomial.eval (fun a=> cd (x a.1).val a.2) p)∧
∀ (a:L) (x b:X m),
  (∀ i,(b i).val.val=a.val.val * (x i).val.val * act (y i) a.val.inv)→ f b=f x
  ∀ (fr:U→Set Γ) (t:U→L) (tr:Γ→k) (m:ℕ) (y:Fin m→Γ),
  (let bad:=fun D:X m→k=>
  (∃ w:List (Fin m),w.length≤n^2+2 ∧ ∀ x:X m,
    D x=Matrix.trace ((w.map (fun i=>(x i).val.val * pm (y i))).prod)-tr ((w.map y).prod)) ∨
  (∃ i v,y i∈fr v ∧ ∃ f,reg 1 (fun _=>y i) f ∧ ∀ x:X m,D x=f (fun _=>x i)-f (fun _=>t v))
  ∀ s:ℕ,∀ D A:Fin s→X m→k,(∀ j,bad (D j))→(∀ j,reg m y (A j))→
  ¬(∀ x,(∑ j,A j x * D j x)=1))→∃ x:X m,
  (∀ w:List (Fin m),w.length≤n^2 + 2→
  Matrix.trace ((w.map (fun i=> (x i).val.val * pm (y i))).prod)=tr ((w.map y).prod))∧
  ∀ i v,y i∈fr v→∀ f,reg 1 (fun _=>y i) f→f (fun _=>x i)=f (fun _=>t v)) := by
  classical
  intro k Γ U _ _ _ _ n I M Z L τ act cd vn hc _ hr hs pm X reg fr t tr m y h
  have cl := Swirl.closed L hc
  obtain ⟨E,h1,hi,hm⟩ := Swirl.project L τ y cl (red_of L hr) hs
  have iffR (d : ℕ) (z : Fin d → Γ) (f : Fn L d) : reg d z f ↔ Reg L τ z f :=
    and_congr (coord_transfer L f) Iff.rfl
  let bad := fun D : X m → k =>
    (∃ w : List (Fin m), w.length ≤ n^2+2 ∧ ∀ x : X m,
      D x = Matrix.trace ((w.map (fun i => (x i).val.val * pm (y i))).prod) - tr ((w.map y).prod)) ∨
    (∃ i v, y i ∈ fr v ∧ ∃ f, reg 1 (fun _ => y i) f ∧
      ∀ x : X m, D x = f (fun _ => x i) - f (fun _ => t v))
  have hb : ∀ f, bad f → Reg L τ y f := by
    rintro D (⟨w,_,hd⟩|⟨i,v,_,f,hf,hd⟩)
    · rw [funext hd]
      exact Swirl.word L τ y w _
    · rw [funext hd]
      exact Swirl.single L τ y i f ((iffR _ _ _).mp hf) _
  obtain ⟨x,hx⟩ := common L τ y cl bad hb E h1 hi hm
    (fun s D A hd ha => h s D A hd (fun i => (iffR _ _ _).mpr (ha i)))
  refine ⟨x,?_,?_⟩
  · intro w hw
    exact sub_eq_zero.mp (hx (fun X => Matrix.trace ((w.map (fun i => (X i).val.val * pm (y i))).prod) -
      tr ((w.map y).prod)) (Or.inl ⟨w,hw,fun _ => rfl⟩))
  intro i v hv f hf
  exact sub_eq_zero.mp (hx (fun X => f (fun _ => X i) - f (fun _ => t v))
    (Or.inr ⟨i,v,hv,f,hf,fun _ => rfl⟩))
