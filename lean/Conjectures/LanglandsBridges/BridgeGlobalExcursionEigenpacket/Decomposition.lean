import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Tangent

namespace LieWeyl
open Module Module.End

theorem spectral {k V : Type} [Field k] [CharZero k] [IsAlgClosed k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (N : Submodule k (Module.End k V))
    (x b : Module.End k V) (D E : Module.End k N)
    (hd : ∀ u : N, (D u).val = x * u.val - u.val * x)
    (he : ∀ u : N, (E u).val = b * u.val - u.val * b)
    (w : k →+ k) (hb : ∀ t, ∀ v ∈ x.maxGenEigenspace t, b v = w t • v) :
    ∀ t, ∀ u ∈ D.maxGenEigenspace t, E u = w t • u := by
  have aux (s t : k) (i j : ℕ) (u : N) (v : V)
      (hu : ((D-t • 1)^i) u = 0) (hv : ((x-s • 1)^j) v = 0) :
      u.val v ∈ x.maxGenEigenspace (t+s) := by
    induction i generalizing u j v with
    | zero => simp at hu; simp [hu]
    | succ i ih =>
      induction j generalizing v with
      | zero => simp at hv; simp [hv]
      | succ j jh =>
        rw [pow_succ,mul_apply_eq_comp] at hv
        have a := ih (j+1) ((D-t • 1) u) v (by rwa [pow_succ,mul_apply_eq_comp] at hu)
          (by rw [pow_succ,mul_apply_eq_comp,hv])
        have c := jh _ hv
        have e : (x - (t+s) • 1) (u.val v) =
            ((D-t • 1) u).val v + u.val ((x-s • 1) v) := by
          simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
            Submodule.coe_sub,LinearMap.add_apply,Submodule.coe_smul_of_tower,hd,mul_apply_eq_comp,map_sub,map_smul,add_smul]
          abel
        obtain ⟨j,hj⟩ := (mem_maxGenEigenspace _ _ _).mp (Submodule.add_mem _ a c)
        exact (mem_maxGenEigenspace _ _ _).mpr ⟨j+1,by rw [pow_succ,mul_apply_eq_comp,e,hj]⟩
  intro t u hu
  obtain ⟨i,hi⟩ := (mem_maxGenEigenspace _ _ _).mp hu
  apply Subtype.ext
  rw [he]
  change b * u.val - u.val * b = w t • u.val
  apply LinearMap.ext
  intro v
  let P := LinearMap.ker (b * u.val - u.val * b - w t • u.val)
  suffices v ∈ P from sub_eq_zero.mp this
  have full : (⨆ s : k, x.maxGenEigenspace s) ≤ P := by
    apply iSup_le
    intro s v hv
    obtain ⟨j,hj⟩ := (mem_maxGenEigenspace _ _ _).mp hv
    change b (u.val v) - u.val (b v) - w t • u.val v = 0
    rw [hb _ _ (aux s t i j u v hi hj),hb _ _ hv,map_smul,map_add,add_smul]
    abel
  rw [iSup_maxGenEigenspace_eq_top] at full
  exact full (Submodule.mem_top)

end LieWeyl





namespace LieWeyl

open Module LinearMap
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

def Test (L : Submodule k (End k V)) :=
  ∀ x ∈ L, (∀ y ∈ L, trace k V (x*y) = 0) → x = 0

def Bracketed (L : Submodule k (End k V)) :=
  ∀ x ∈ L, ∀ y ∈ L, x*y-y*x ∈ L

noncomputable def form (L : Submodule k (End k V)) : LinearMap.BilinForm k L :=
  (((LinearMap.mul k (End k V)).compr₂ (trace k V)).compr₂
    (LinearMap.id : k →ₗ[k] k)).compl₁₂ L.subtype L.subtype

omit [FiniteDimensional k V] in
theorem form_app (L : Submodule k (End k V)) (x y : L) : form L x y = trace k V (x.val*y.val) :=
  rfl

omit [FiniteDimensional k V] in
theorem form_nd (L : Submodule k (End k V)) (nd : Test L) : (form L).Nondegenerate := by
  constructor
  · intro x hx
    exact Subtype.ext (nd x x.property (fun y hy => hx ⟨y,hy⟩))
  · intro x hx
    apply Subtype.ext
    apply nd x x.property
    intro y hy
    rw [trace_mul_comm]
    exact hx ⟨y,hy⟩

omit [FiniteDimensional k V] in
theorem trace_swap (x y z : End k V) : trace k V ((x*y-y*x)*z) = -trace k V (y*(x*z-z*x)) := by
  rw [sub_mul,mul_sub,map_sub,map_sub,trace_mul_comm k y (z*x),mul_assoc x,mul_assoc y,
    mul_assoc z]
  rw [trace_mul_cycle' k x y z]
  abel

theorem casimir (L : Submodule k (End k V)) (lie : Bracketed L) (nd : Test L) :
    ∃ C : End k V, trace k V C = (finrank k L : k) ∧
      (∀ x ∈ L, x*C = C*x) ∧
      ∀ W : Submodule k V, (∀ x ∈ L, ∀ v, x v ∈ W) → ∀ v, C v ∈ W := by
  classical
  let b := Module.finBasis k L
  let I := Fin (finrank k L)
  let d : I → L := fun i => ((form L).toDual (form_nd L nd)).symm (b.coord i)
  have db (i : I) (x : L) : trace k V ((d i).val*x.val) = b.coord i x :=
    DFunLike.congr_fun (((form L).toDual (form_nd L nd)).apply_symm_apply (b.coord i)) x
  let C := ∑ i : I, (b i).val * (d i).val
  refine ⟨C,?_,?_,?_⟩
  · unfold C
    rw [map_sum]
    have h (i : I) : trace k V ((b i).val * (d i).val) = 1 := by
      rw [trace_mul_comm,db]
      simp
    simp only [h,Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul,mul_one]
  · intro x hx
    let e (u : L) : L := ⟨x*u.val-u.val*x,lie x hx _ u.property⟩
    let a (i j : I) := b.coord i (e (b j))
    have bb (j : I) : x*(b j).val - (b j).val*x = ∑ i : I, a i j • (b i).val := by
      have h := congrArg L.subtype (b.sum_repr (e (b j))).symm
      rw [map_sum] at h
      simpa only [map_smul,Submodule.subtype_apply, e, a, Module.Basis.coord_apply, I] using h
    have dd (i : I) : x*(d i).val - (d i).val*x = -(∑ j : I, a i j • (d j).val) := by
      have eq : e (d i) = -(∑ j : I, a i j • d j) := by
        apply ((form L).toDual (form_nd L nd)).injective
        change form L (e (d i)) = form L _
        apply b.ext
        intro j
        rw [map_neg,map_sum,LinearMap.neg_apply,LinearMap.sum_apply]
        simp only [map_smul,LinearMap.smul_apply,form_app,db,smul_eq_mul]
        change trace k V ((x*(d i).val - (d i).val*x)*(b j).val) = _
        rw [trace_swap]
        change -trace k V ((d i).val*(e (b j)).val) = _
        rw [db]
        simp [a,Module.Basis.coord_apply,Finsupp.single_apply]
      have hh := congrArg L.subtype eq
      rw [map_neg,map_sum] at hh
      simpa only [map_smul,Submodule.subtype_apply] using hh
    apply sub_eq_zero.mp
    unfold C
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    have term (i : I) : x*((b i).val*(d i).val) - (b i).val*(d i).val*x =
        (∑ j : I, a j i • ((b j).val*(d i).val)) -
        (∑ j : I, a i j • ((b i).val*(d j).val)) := by
      have h : x*((b i).val*(d i).val) - (b i).val*(d i).val*x =
          (x*(b i).val-(b i).val*x)*(d i).val + (b i).val*(x*(d i).val-(d i).val*x) := by
        rw [sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
        abel
      rw [h,bb,dd,mul_neg,Finset.sum_mul,Finset.mul_sum]
      simp only [smul_mul_assoc,mul_smul_comm,sub_eq_add_neg]
    simp_rw [term]
    rw [Finset.sum_sub_distrib,Finset.sum_comm,sub_self]
  · intro W hw v
    unfold C
    rw [LinearMap.sum_apply]
    exact W.sum_mem (fun i _ => hw _ (b i).property ((d i).val v))

end LieWeyl


namespace LieWeyl

open Module LinearMap
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

def Weights (L : Submodule k (End k V)) :=
  ∀ x ∈ L, ∀ w : k →+ k, ∃ b ∈ L, ∀ t, ∀ v ∈ x.maxGenEigenspace t, b v = w t • v

def Stable (L N : Submodule k (End k V)) :=
  ∀ x ∈ L, ∀ y ∈ N, x*y-y*x ∈ N

noncomputable def act (L N : Submodule k (End k V)) (hs : Stable L N) :
    L →ₗ[k] End k N where
  toFun x := ((LinearMap.mul k (End k V) - (LinearMap.mul k (End k V)).flip)
    x.val).restrict (hs x x.property)
  map_add' x y := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change (x.val+y.val)*u.val-u.val*(x.val+y.val) =
      (x.val*u.val-u.val*x.val) + (y.val*u.val-u.val*y.val)
    rw [add_mul,mul_add]
    abel
  map_smul' a x := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change (a • x.val)*u.val-u.val*(a • x.val) = a • (x.val*u.val-u.val*x.val)
    rw [smul_mul_assoc,mul_smul_comm,smul_sub]

theorem act_app {L N : Submodule k (End k V)} (hs : Stable L N) (x : L) (u : N) :
    (act L N hs x u).val = x.val*u.val-u.val*x.val := rfl

theorem act_lie {L N : Submodule k (End k V)} (lie : Bracketed L) (hs : Stable L N)
    (x y : L) : act L N hs ⟨x.val*y.val-y.val*x.val, lie x x.property y y.property⟩ =
      act L N hs x * act L N hs y - act L N hs y * act L N hs x := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,Submodule.coe_sub,act_app]
  simp only [mul_sub,sub_mul,mul_assoc]
  abel

theorem range_bracketed {L N : Submodule k (End k V)} (lie : Bracketed L) (hs : Stable L N) :
    Bracketed (LinearMap.range (act L N hs)) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact ⟨_,act_lie lie hs x y⟩

noncomputable def trForm {L N : Submodule k (End k V)} (ρ : L →ₗ[k] End k N) :
    LinearMap.BilinForm k L :=
  ((LinearMap.mul k (End k N)).compr₂ (trace k N)).compl₁₂ ρ ρ

theorem trForm_mem {L N : Submodule k (End k V)} (ρ : L →ₗ[k] End k N) (x : L) :
    x ∈ ker (trForm ρ) ↔ ∀ y : L, trace k N (ρ x * ρ y) = 0 :=
  mem_ker.trans (LinearMap.ext_iff)

end LieWeyl

namespace LieWeyl
open Module LinearMap LinearMap.BilinForm
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [CharZero k] [IsAlgClosed k]

theorem inherit_form {L N : Submodule k (End k V)} (lie : Bracketed L) (hs : Stable L N)
    (nd : Test L) (wt : Weights L) : Test (LinearMap.range (act L N hs)) := by
  let ρ := act L N hs
  let J := ker ρ
  let O := (form L).orthogonal J
  let R := ker (trForm ρ)
  let D := O ⊓ R
  let I := D.map L.subtype
  have le : I ≤ L := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have ideal : ∀ x ∈ L, ∀ y ∈ I, x*y-y*x ∈ I := by
    rintro x hx _ ⟨y,hy,rfl⟩
    let a : L := ⟨x,hx⟩
    let c (z : L) : L := ⟨x*z.val-z.val*x,lie x hx _ z.property⟩
    have hc (z : L) : ρ (c z) = ρ a * ρ z - ρ z * ρ a := act_lie lie hs a z
    refine ⟨c y,⟨?_,?_⟩,rfl⟩
    · apply mem_orthogonal_iff.mpr
      intro z hz
      have hz' : c z ∈ J := by
        rw [mem_ker,hc,show ρ z = 0 from mem_ker.mp hz,mul_zero,zero_mul]
        exact sub_self (0 : End k N)
      have h : trace k V ((x*z.val-z.val*x)*y.val) = 0 :=
        mem_orthogonal_iff.mp hy.1 _ hz'
      rw [trace_swap, neg_eq_zero] at h
      exact h
    · apply (trForm_mem ρ _).mpr
      intro z
      rw [hc,trace_swap,← hc,(trForm_mem ρ y).mp hy.2 (c z),neg_zero]
  have nil : ∀ x ∈ I, IsNilpotent x := by
    rintro _ ⟨x,hx,rfl⟩
    have pair (w : k →+ k) : ∃ b : L,
        (∀ t, ∀ v ∈ x.val.maxGenEigenspace t, b.val v = w t • v) ∧
        ∀ t, ∀ v ∈ (ρ x).maxGenEigenspace t, ρ b v = w t • v := by
      obtain ⟨b,hb,hw⟩ := wt _ x.property w
      let a : L := ⟨b,hb⟩
      exact ⟨a,hw,spectral N x.val b (ρ x) (ρ a) (act_app hs x) (act_app hs a) w hw⟩
    have hn : IsNilpotent (ρ x) := by
      apply TraceWeight.vanish
      intro w
      obtain ⟨b,_,hb⟩ := pair w
      refine ⟨ρ b,hb,?_⟩
      change trace k N (ρ b * ρ x) = 0
      rw [trace_mul_comm]
      exact (trForm_mem ρ x).mp hx.2 b
    obtain ⟨m,hm⟩ := hn
    change IsNilpotent x.val
    apply TraceWeight.vanish
    intro w
    obtain ⟨b,hb,hb'⟩ := pair w
    have hj : b ∈ J := by
      apply mem_ker.mpr
      apply LinearMap.ext
      intro v
      have hv : v ∈ (ρ x).maxGenEigenspace 0 := by
        rw [Module.End.mem_maxGenEigenspace]
        have he : ρ x - (0 : k) • (1 : End k N) = ρ x :=
          (congrArg (fun z : End k N => ρ x - z) (zero_smul k (1 : End k N))).trans
            (sub_zero (ρ x))
        refine ⟨m,?_⟩
        exact congrArg (fun z : End k N => z v)
          ((congrArg (fun z : End k N => z ^ m) he).trans hm)
      rw [hb' 0 v hv,map_zero,zero_smul,LinearMap.zero_apply]
    exact ⟨b.val,hb,mem_orthogonal_iff.mp hx.1 b hj⟩
  have hD (x : L) (hx : x ∈ D) : x = 0 := by
    have hi : x.val ∈ I := ⟨x,hx,rfl⟩
    exact Subtype.ext (nd _ x.property (nil_ideal L I lie le ideal nil _ hi))
  have hjr : J ≤ R := by
    intro x hx
    apply (trForm_mem ρ x).mpr
    intro y
    rw [show ρ x = 0 from mem_ker.mp hx,zero_mul,map_zero]
  have hjo : IsCompl J O := by
    have hf : (form L).IsRefl := by
      intro x y h
      rw [form_app,trace_mul_comm]
      exact h
    apply (isCompl_orthogonal_iff_disjoint hf).mpr
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    exact hD x ⟨hy,hjr hx⟩
  rintro _ ⟨x,rfl⟩ hx
  have hr : x ∈ R := (trForm_mem ρ x).mpr (fun y => hx (ρ y) ⟨y,rfl⟩)
  obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp (show x ∈ J ⊔ O by rw [hjo.sup_eq_top]; trivial)
  have hzr : z ∈ R := by
    exact (R.add_mem_iff_right (hjr hy)).mp (by rwa [e])
  have h := hD z ⟨hz,hzr⟩
  rw [h,add_zero] at e
  exact mem_ker.mp (e ▸ hy : x ∈ J)
end LieWeyl

namespace LieWeyl
open Module LinearMap
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

def ProjLike (W : Submodule k V) (x : End k V) :=
  (∀ v, x v ∈ W) ∧ ∃ a : k, ∀ v ∈ W, x v = a • v

def Good (L : Submodule k (End k V)) (W : Submodule k V) (N : Submodule k (End k V)) :=
  Stable L N ∧ (∀ x ∈ N, ProjLike W x) ∧ ∃ x ∈ N, ∀ v ∈ W, x v = v

omit [FiniteDimensional k V] in
theorem kill {L : Submodule k (End k V)} {W : Submodule k V}
    (sw : ∀ x ∈ L, ∀ v ∈ W, x v ∈ W)
    {x y : End k V} (hx : x ∈ L) (hy : ProjLike W y) :
    ∀ v ∈ W, (x*y-y*x) v = 0 := by
  obtain ⟨a,ha⟩ := hy.2
  intro v hv
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,ha v hv,ha _ (sw x hx v hv),
    map_smul,sub_self]

theorem choose_good {L : Submodule k (End k V)} (W : Submodule k V)
    (sw : ∀ x ∈ L, ∀ v ∈ W, x v ∈ W) :
    ∃ N, Good L W N ∧ ∀ M, Good L W M → M ≤ N → N ≤ M := by
  let N : Submodule k (End k V) := Submodule.ofLinearComb {x | ProjLike W x}
    ⟨0,fun _ => W.zero_mem,0,fun v _ => (zero_smul k v).symm⟩ (by
      rintro x ⟨hx,c,hc⟩ y ⟨hy,d,hd⟩ a b
      refine ⟨fun v => W.add_mem (W.smul_mem a (hx v)) (W.smul_mem b (hy v)),a*c+b*d,?_⟩
      intro v hv
      rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,hc _ hv,hd _ hv,
        smul_smul,smul_smul,add_smul])
  have hg : Good L W N := by
    refine ⟨?_,fun _ hx => hx,?_⟩
    · intro x hx y hy
      have hp : ProjLike W y := hy
      exact ⟨fun v => W.sub_mem (sw _ hx _ (hp.1 v)) (hp.1 (x v)),0,
        fun v hv => (kill sw hx hp v hv).trans (zero_smul k v).symm⟩
    · obtain ⟨Z,hz⟩ := W.exists_isCompl
      exact ⟨W.projection Z hz,⟨Submodule.projection_apply_mem hz,1,
        fun v hv => (Submodule.projection_apply_of_mem_left hz hv).trans (one_smul k v).symm⟩,
        fun _ hv => Submodule.projection_apply_of_mem_left hz hv⟩
  obtain ⟨M,hm,min⟩ := wellFounded_lt.has_min {M | Good L W M} ⟨N,hg⟩
  exact ⟨M,hm,fun U hu le => Classical.byContradiction (fun h => min U hu (lt_of_le_not_ge le h))⟩

end LieWeyl

namespace LieWeyl
open Module LinearMap
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem minimal_nil {L N : Submodule k (End k V)} {W : Submodule k V}
    (sw : ∀ x ∈ L, ∀ v ∈ W, x v ∈ W)
    (hg : Good L W N) (min : ∀ M, Good L W M → M ≤ N → N ≤ M)
    (C : End k N) (hc : ∀ x ∈ LinearMap.range (act L N hg.1), x*C = C*x)
    (hd : ∀ U : Submodule k N, (∀ x ∈ LinearMap.range (act L N hg.1), ∀ v, x v ∈ U) →
      ∀ v, C v ∈ U) : IsNilpotent C := by
  let ρ := act L N hg.1
  let U : Submodule k N := Submodule.ofLinearComb {x | ∀ v ∈ W, x.val v = 0}
    ⟨0,fun _ _ => rfl⟩ (by
      intro x hx y hy a b v hv
      change a • x.val v + b • y.val v = 0
      rw [hx v hv,hy v hv,smul_zero,smul_zero,add_zero])
  have hu : ∀ u, C u ∈ U := by
    apply hd
    rintro _ ⟨x,rfl⟩ y
    exact kill sw x.property (hg.2.1 _ y.property)
  obtain ⟨m,hm,co⟩ := ((Filter.eventually_gt_atTop 0).and
    C.eventually_isCompl_ker_pow_range_pow).exists
  let M := (ker (C ^ m)).map N.subtype
  have le : M ≤ N := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  have gm : Good L W M := by
    refine ⟨?_,fun _ hx => hg.2.1 _ (le hx),?_⟩
    · rintro x hx _ ⟨y,hy,rfl⟩
      let a : L := ⟨x,hx⟩
      have c : Commute (ρ a) C := hc (ρ a) ⟨a,rfl⟩
      refine ⟨ρ a y,mem_ker.mpr ?_,rfl⟩
      have e := LinearMap.congr_fun (c.pow_right m).eq y
      rw [mul_apply_eq_comp,mul_apply_eq_comp,mem_ker.mp hy,map_zero] at e
      exact e.symm
    · obtain ⟨x,hx,hp⟩ := hg.2.2
      obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp
        (show (⟨x,hx⟩ : N) ∈ ker (C ^ m) ⊔ LinearMap.range (C ^ m) by
          rw [co.sup_eq_top]; trivial)
      have uz : z ∈ U := by
        obtain ⟨z,rfl⟩ := hz
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        rw [pow_succ',mul_apply_eq_comp]
        exact hu _
      refine ⟨y.val,⟨y,hy,rfl⟩,?_⟩
      intro v hv
      have f := congrArg (fun u : N => u.val v) e
      change y.val v + z.val v = x v at f
      rw [uz v hv,add_zero,hp v hv] at f
      exact f
  refine ⟨m,LinearMap.ext (fun x => ?_)⟩
  obtain ⟨y,hy,e⟩ := min M gm le x.property
  have ex : y = x := Subtype.ext e
  rw [← ex]
  exact mem_ker.mp hy

theorem zero_rank (L : Submodule k (End k V)) (h : finrank k L = 0) : Subsingleton L :=
  Module.finrank_zero_iff.mp h

theorem projector [CharZero k] [IsAlgClosed k]
    (L : Submodule k (End k V)) (lie : Bracketed L) (nd : Test L) (wt : Weights L)
    (W : Submodule k V) (sw : ∀ x ∈ L, ∀ v ∈ W, x v ∈ W) :
    ∃ P : End k V, (∀ v, P v ∈ W) ∧ (∀ v ∈ W, P v = v) ∧ ∀ x ∈ L, x*P = P*x := by
  obtain ⟨N,hg,min⟩ := choose_good W sw
  let ρ := act L N hg.1
  obtain ⟨C,tr,hc,hd⟩ := casimir (LinearMap.range ρ)
    (range_bracketed lie hg.1) (inherit_form lie hg.1 nd wt)
  have hn := minimal_nil sw hg min C hc hd
  have ht : trace k N C = 0 := (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [tr,Nat.cast_eq_zero] at ht
  have : Subsingleton (LinearMap.range ρ) :=
    zero_rank (LinearMap.range ρ) ht
  obtain ⟨P,hP,ep⟩ := hg.2.2
  refine ⟨P,(hg.2.1 P hP).1,ep,?_⟩
  intro x hx
  let a : L := ⟨x,hx⟩
  let p : N := ⟨P,hP⟩
  have hz : ρ a = 0 := congrArg Subtype.val (Subsingleton.elim
    (⟨ρ a,LinearMap.mem_range_self ρ a⟩ : LinearMap.range ρ) 0)
  apply sub_eq_zero.mp
  change (ρ a p).val = 0
  rw [hz]
  rfl
end LieWeyl
namespace AscDiff

open Polynomial TrivSqZeroExt

theorem smoothInj (k K : Type) [Field k] [Field K] [CharZero k]
    [Algebra k[X] K] (inj : Function.Injective (algebraMap k[X] K)) :
    Algebra.FormallySmooth k[X] K := by
  let L := FractionRing k[X]
  let i : L →+* K := IsFractionRing.lift inj
  let : Algebra L K := i.toAlgebra
  have : IsScalarTower k[X] L K := IsScalarTower.of_algebraMap_eq fun p =>
    (IsFractionRing.lift_algebraMap inj p).symm
  have : Algebra.FormallySmooth k[X] L :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors k[X])
  have : Algebra.FormallySmooth L K := by
    obtain ⟨s,hs⟩ := exists_isTranscendenceBasis L K
    have := hs.isAlgebraic_field
    exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  exact Algebra.FormallySmooth.comp k[X] L K

theorem transDer (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
    (t : K) (ht : Transcendental k t) : ∃ d : K →ₗ[k] K,
      (∀ x y, d (x*y) = x*d y + y*d x) ∧ d t = 1 := by
  let z : TrivSqZeroExt K K := ⟨t,1⟩
  let : Algebra k[X] K := (aeval t : k[X] →ₐ[k] K).toRingHom.toAlgebra
  let : Algebra k[X] (TrivSqZeroExt K K) :=
    (aeval z : k[X] →ₐ[k] TrivSqZeroExt K K).toRingHom.toAlgebra
  have : Algebra.FormallySmooth k[X] K := smoothInj k K (transcendental_iff_injective.mp ht)
  have he : (fstHom k K K).comp (aeval z) = aeval t := by
    ext
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  let π : TrivSqZeroExt K K →ₐ[k[X]] K := {
    toRingHom := (fstHom k K K).toRingHom
    commutes' := AlgHom.congr_fun he
  }
  have sur : Function.Surjective π := fun a => ⟨inl a,rfl⟩
  have nil : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2,kerIdeal_sq K K⟩
  let h := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k[X] K) π sur nil
  have fst (a : K) : (h a).fst = a :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k[X] K) π sur nil a
  have hm (p : k[X]) : h (aeval t p) = aeval z p := h.commutes p
  have ht' : h t = z := by simpa using hm X
  let ψ : K →ₐ[k] TrivSqZeroExt K K := {
    toRingHom := h.toRingHom
    commutes' := fun _ => by simp
  }
  let d := ((sndHom K K).restrictScalars k).comp ψ.toLinearMap
  refine ⟨d,?_,?_⟩
  · intro x y
    change (h (x*y)).snd = x * (h y).snd + y * (h x).snd
    rw [map_mul,snd_mul,fst,fst,smul_eq_mul]
    exact congrArg ((x * (h y).snd) + ·) (mul_comm _ _)
  · change (h t).snd = 1
    rw [ht']
    rfl

end AscDiff
namespace AscDiff

open Polynomial

theorem point (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Nontrivial B]
    [Algebra k B] [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨m,hm,_⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  have aux (L : Type) [Field L] [Algebra k L] [Module.Finite k L] : Nonempty (L →ₐ[k] k) :=
    ⟨IsAlgClosed.lift⟩
  obtain ⟨φ⟩ := aux (B ⧸ m)
  exact ⟨φ.comp (Ideal.Quotient.mkₐ k m)⟩

theorem descend {k A K : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Field K] [Algebra k K] (f : A) (φ : A →ₐ[k] K)
    (D : A →ₗ[k] K) (leib : ∀ a b, D (a*b) = φ a * D b + φ b * D a) (df : D f = 1) :
    ∃ ψ : A →ₐ[k] k, ∃ d : A →ₗ[k] k,
      (∀ a b, d (a*b) = ψ a * d b + ψ b * d a) ∧ d f = 1 := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R:=k) (A:=A)
  let S := φ '' (s : Set A) ∪ D '' (s : Set A)
  let B := Algebra.adjoin k S
  have ft : Algebra.FiniteType k B := Algebra.FiniteType.adjoin_of_finite
    ((s.finite_toSet.image φ).union (s.finite_toSet.image D))
  have d1 : D 1 = 0 := by
    have eq := leib 1 1
    simp only [one_mul,map_one] at eq
    exact add_left_cancel (eq.symm.trans (add_zero _).symm)
  have mem (a : A) : φ a ∈ B ∧ D a ∈ B := by
    have ma : a ∈ Algebra.adjoin k (s : Set A) := hs.symm ▸ Algebra.mem_top
    induction ma using Algebra.adjoin_induction with
    | mem x hx =>
      exact ⟨Algebra.subset_adjoin (Or.inl ⟨x,hx,rfl⟩),Algebra.subset_adjoin (Or.inr ⟨x,hx,rfl⟩)⟩
    | algebraMap c =>
      rw [φ.commutes,Algebra.algebraMap_eq_smul_one (A:=A),map_smul,d1,smul_zero]
      exact ⟨B.algebraMap_mem c,B.zero_mem⟩
    | add x y _ _ hx hy =>
      rw [map_add,map_add]
      exact ⟨B.add_mem hx.1 hy.1,B.add_mem hx.2 hy.2⟩
    | mul x y _ _ hx hy =>
      rw [map_mul,leib]
      exact ⟨B.mul_mem hx.1 hy.1,B.add_mem (B.mul_mem hx.1 hy.2) (B.mul_mem hy.1 hx.2)⟩
  let v := φ.codRestrict B (fun x => (mem x).1)
  let u := D.codRestrict B.toSubmodule (fun x => (mem x).2)
  obtain ⟨p⟩ := point k B
  refine ⟨p.comp v,p.toLinearMap.comp u,?_,?_⟩
  · intro x y
    have e : u (x*y) = (v x * (u y : B) + v y * (u x : B) : B) := Subtype.ext (leib x y)
    change p (u (x*y)) = p (v x) * p (u y) + p (v y) * p (u x)
    rw [e,map_add,map_mul,map_mul]
  · have e : u f = (1 : B) := Subtype.ext df
    change p (u f) = 1
    rw [e,map_one]

end AscDiff
namespace AscDiff

open Polynomial

theorem finite (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (f : A)
    (h : ∀ φ : A →ₐ[k] k, ∀ d : A →ₗ[k] k, (∀ x y, d (x*y) = φ x*d y + φ y*d x) → d f = 0) :
    (Set.range (fun φ : A →ₐ[k] k => φ f)).Finite := by
  classical
  by_cases alg : IsAlgebraic k f
  · obtain ⟨p,hp,pf⟩ := alg
    apply (finite_setOfPred_isRoot hp).subset
    rintro _ ⟨φ,rfl⟩
    change eval (φ f) p = 0
    rw [← coe_aeval_eq_eval,aeval_algHom_apply,pf,map_zero]
  let S := (nonZeroDivisors k[X]).map (aeval f : k[X] →ₐ[k] A).toMonoidHom
  have ds : Disjoint ((⊥ : Ideal A) : Set A) (S : Set A) := by
    rw [Set.disjoint_left]
    rintro _ hz ⟨p,hp,rfl⟩
    exact alg ⟨p,mem_nonZeroDivisors_iff_ne_zero.mp hp,Ideal.mem_bot.mp hz⟩
  obtain ⟨P,prime,_,hd⟩ := Ideal.exists_le_prime_disjoint ⊥ S ds
  let L := FractionRing (A ⧸ P)
  let φ : A →ₐ[k] L := (IsScalarTower.toAlgHom k (A ⧸ P) L).comp (Ideal.Quotient.mkₐ k P)
  have ht : Transcendental k (φ f) := by
    rintro ⟨p,hp,hz⟩
    rw [aeval_algHom_apply] at hz
    have pm : aeval f p ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply IsFractionRing.injective (A ⧸ P) L
      rw [map_zero]
      exact hz
    exact Set.disjoint_left.mp hd pm ⟨p,mem_nonZeroDivisors_iff_ne_zero.mpr hp,rfl⟩
  obtain ⟨D,dl,df⟩ := transDer k L (φ f) ht
  obtain ⟨ψ,d,leib,d1⟩ := descend f φ (D.comp φ.toLinearMap)
    (fun x y => by change D (φ (x*y)) = _; rw [map_mul,dl]; rfl) df
  exact False.elim (zero_ne_one ((h ψ d leib).symm.trans d1))

end AscDiff
namespace AscOrbit

open TupleDer MvPolynomial

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {n : ℕ}

abbrev Mat (A : Type) (n : ℕ) := Matrix (Fin n) (Fin n) A

theorem lift_poly (Z : Mat A n) (φ : A →ₐ[k] k) (p : R k n) :
    φ (aeval (fun t => Z t.1 t.2) p) = eval (fun t => (Z.map φ) t.1 t.2) p := by
  have he : φ.comp (aeval (fun t : Fin n × Fin n => Z t.1 t.2)) =
      (aeval (fun t => (Z.map φ) t.1 t.2) : R k n →ₐ[k] k) := by
    ext t
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  rw [← AlgHom.comp_apply,he,aeval_eq_eval]

theorem dconst (φ : A →ₐ[k] k) (D : A →ₗ[k] k)
    (leib : ∀ a b, D (a*b) = φ a * D b + φ b * D a) (x : k) :
    D (algebraMap k A x) = 0 := by
  have z : D 1 = 0 := by
    have eq := leib 1 1
    simp only [one_mul,map_one] at eq
    exact add_left_cancel (eq.symm.trans (add_zero _).symm)
  rw [Algebra.algebraMap_eq_smul_one,map_smul,z,smul_zero]

theorem dpoly (Z : Mat A n) (φ : A →ₐ[k] k) (D : A →ₗ[k] k)
    (leib : ∀ a b, D (a*b) = φ a * D b + φ b * D a)
    (V : M k n) (hv : Z.map D = Z.map φ * V) (p : R k n) :
    D (aeval (fun t => Z t.1 t.2) p) = eval (fun t => (Z.map φ) t.1 t.2) (d V p) := by
  have dx (t : Fin n × Fin n) :
      D (aeval (fun t => Z t.1 t.2) (X t : R k n)) =
        eval (fun t => (Z.map φ) t.1 t.2) (d V (X t)) := by
    rw [aeval_X,act]
    change Z.map D t.1 t.2 = _
    rw [hv]
    simp [Matrix.mul_apply,Algebra.smul_def,mul_comm]
  induction p using MvPolynomial.induction_on with
  | C x =>
    change D (aeval (fun t => Z t.1 t.2) (algebraMap k (R k n) x)) =
      eval _ (d V (algebraMap k (R k n) x))
    rw [AlgHom.commutes,dconst φ D leib,Derivation.map_algebraMap,map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul_X x t hx =>
    rw [map_mul,leib,hx,dx,lift_poly,lift_poly,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      map_add,map_mul,map_mul]

theorem dmul (φ : A →ₐ[k] k) (D : A →ₗ[k] k)
    (leib : ∀ a b, D (a*b) = φ a * D b + φ b * D a) (X Y : Mat A n) :
    (X*Y).map D = X.map D * Y.map φ + X.map φ * Y.map D := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,leib,Matrix.add_apply,Finset.sum_add_distrib]
  rw [add_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem c_eval (φ : A →ₐ[k] k) (P : M k n) :
    (P.map (algebraMap k A)).map φ = P := by
  ext i j
  exact φ.commutes _

theorem c_der (φ : A →ₐ[k] k) (D : A →ₗ[k] k)
    (leib : ∀ a b, D (a*b) = φ a * D b + φ b * D a) (P : M k n) :
    (P.map (algebraMap k A)).map D = 0 := by
  ext i j
  exact dconst φ D leib _

theorem at_point (H : Subgroup (M k n)ˣ)
    (hc : ∀ g : (M k n)ˣ, (∀ p : R k n, van H p → eval (fun t => g.val t.1 t.2) p = 0) → g ∈ H)
    (P : M k n) (hp : ∀ X ∈ lie H, X * P = P * X)
    (j : H → A →ₐ[k] k) (sep : ∀ a : A, (∀ g : H, j g a = 0) → a = 0)
    (Z Y : Mat A n)
    (zj : ∀ g : H, Z.map (j g) = g.val.val)
    (yj : ∀ g : H, Y.map (j g) = (↑(g.val⁻¹) : M k n))
    (φ : A →ₐ[k] k) (D : A →ₗ[k] k) (leib : ∀ a b, D (a*b) = φ a * D b + φ b * D a) :
    (Z * P.map (algebraMap k A) * Y).map D = 0 := by
  have mateq (L : Mat A n) (hl : ∀ g : H, L.map (j g) = 1) : L = 1 := by
    ext a b
    apply sub_eq_zero.mp
    apply sep
    intro g
    rw [map_sub]
    change L.map (j g) a b - (1 : Mat A n).map (j g) a b = 0
    rw [hl,Matrix.map_one _ (map_zero _) (map_one _),sub_self]
  have zy : Z * Y = 1 := mateq _ (fun g => by rw [Matrix.map_mul,zj,yj,Units.mul_inv])
  have yz : Y * Z = 1 := mateq _ (fun g => by rw [Matrix.map_mul,zj,yj,Units.inv_mul])
  let t : (M k n)ˣ := {
    val := Z.map φ
    inv := Y.map φ
    val_inv := by rw [← Matrix.map_mul,zy,Matrix.map_one _ (map_zero _) (map_one _)]
    inv_val := by rw [← Matrix.map_mul,yz,Matrix.map_one _ (map_zero _) (map_one _)]
  }
  have ht : t ∈ H := by
    apply hc
    intro p hv
    have ez : aeval (fun t => Z t.1 t.2) p = 0 := by
      apply sep
      intro g
      rw [lift_poly,zj]
      exact hv g
    rw [show t.val = Z.map φ from rfl,← lift_poly,ez,map_zero]
  let V := Y.map φ * Z.map D
  have zz : Z.map φ * Y.map φ = 1 := t.val_inv
  have zd : Z.map D = Z.map φ * V := by
    unfold V
    rw [← mul_assoc,zz,one_mul]
  have ve : V ∈ lie H := by
    intro p vp g
    let u : H := g * (⟨t,ht⟩ : H)⁻¹
    let C := u.val.val.map (algebraMap k A)
    let L := C * Z
    have lj (q : H) : L.map (j q) = (u*q).val.val := by
      unfold L C
      rw [Matrix.map_mul,c_eval,zj]
      rfl
    have ez : aeval (fun t => L t.1 t.2) p = 0 := by
      apply sep
      intro q
      rw [lift_poly,lj]
      exact vp _
    have lt : L.map φ = g.val.val := by
      unfold L C
      rw [Matrix.map_mul,c_eval]
      change (g * (⟨t,ht⟩ : H)⁻¹ * (⟨t,ht⟩ : H)).val.val = _
      rw [inv_mul_cancel_right]
    have ld : L.map D = L.map φ * V := by
      unfold L C
      rw [dmul φ D leib,c_der φ D leib,zero_mul,zero_add,Matrix.map_mul,zd,mul_assoc]
    have diff := dpoly L φ D leib V ld p
    rw [ez,map_zero,lt] at diff
    exact diff.symm
  have dy : Y.map D = -(V * Y.map φ) := by
    have z := dmul φ D leib Y Z
    have o : (1 : Mat A n).map D = 0 := by
      ext i l
      simp only [Matrix.map_apply,Matrix.one_apply,Matrix.zero_apply]
      split
      · simpa using dconst φ D leib 1
      · exact map_zero D
    rw [yz,o] at z
    have e := congrArg (fun U : M k n => U * Y.map φ) z.symm
    rw [add_mul,zero_mul,mul_assoc,zz,mul_one] at e
    exact eq_neg_of_add_eq_zero_left e
  rw [dmul φ D leib,dmul φ D leib,Matrix.map_mul,c_der φ D leib,c_eval,mul_zero,add_zero,zd,dy,mul_neg,mul_assoc (Z.map φ) V P,hp V ve,
    ← mul_assoc (Z.map φ) P V,mul_assoc (Z.map φ * P) V (Y.map φ),add_neg_cancel]

theorem finite [CharZero k] [IsAlgClosed k] (H : Subgroup (M k n)ˣ)
    (hc : ∀ g : (M k n)ˣ, (∀ p : R k n, van H p → eval (fun t => g.val t.1 t.2) p = 0) → g ∈ H)
    (P : M k n) (hp : ∀ X ∈ lie H, X * P = P * X) :
    (Set.range fun g : H => g.val.val * P * (↑(g.val⁻¹) : M k n)).Finite := by
  let z (t : Fin n × Fin n) (g : H) := g.val.val t.1 t.2
  let y (t : Fin n × Fin n) (g : H) := (↑(g.val⁻¹) : M k n) t.1 t.2
  let B := Algebra.adjoin k (Set.range z ∪ Set.range y)
  have ft : Algebra.FiniteType k B :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range z).union (Set.finite_range y))
  let Z : Mat B n := Matrix.of fun i l =>
    ⟨z (i,l),Algebra.subset_adjoin (Or.inl (Set.mem_range_self _))⟩
  let Y : Mat B n := Matrix.of fun i l =>
    ⟨y (i,l),Algebra.subset_adjoin (Or.inr (Set.mem_range_self _))⟩
  let j : H → B →ₐ[k] k := fun g => (Pi.evalAlgHom k (fun _ : H => k) g).comp B.val
  have sep (a : B) (ha : ∀ g, j g a = 0) : a = 0 := Subtype.ext (funext ha)
  have zj (g : H) : Z.map (j g) = g.val.val := by ext; rfl
  have yj (g : H) : Y.map (j g) = (↑(g.val⁻¹) : M k n) := by ext; rfl
  let L := Z * P.map (algebraMap k B) * Y
  let coord := fun f : M k n => fun t : Fin n × Fin n => f t.1 t.2
  let T (t : Fin n × Fin n) := Set.range fun φ : B →ₐ[k] k => φ (L t.1 t.2)
  have tf (t : Fin n × Fin n) : (T t).Finite := by
    apply AscDiff.finite k B (L t.1 t.2)
    intro φ D leib
    exact congrArg (fun N : M k n => N t.1 t.2)
      (at_point H hc P hp j sep Z Y zj yj φ D leib)
  refine Set.Finite.of_finite_image (f := coord) ((Set.Finite.pi' tf).subset ?_)
    (fun a _ b _ eq => Matrix.ext fun i l => congrFun eq (i,l))
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩ t
  refine ⟨j g,?_⟩
  change L.map (j g) t.1 t.2 = _
  unfold L
  rw [Matrix.map_mul,Matrix.map_mul,c_eval,zj,yj]

end AscOrbit
namespace AscOrbit

open TupleDer

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

theorem average (H : Subgroup (M k n)ˣ) (W : Submodule k (Fin n → k))
    (sw : ∀ g : H, ∀ x ∈ W, g.val.val.mulVec x ∈ W)
    (P : M k n) (pm : ∀ x, P.mulVec x ∈ W) (px : ∀ x ∈ W, P.mulVec x = x)
    (fin : (Set.range fun g : H => g.val.val * P * (↑(g.val⁻¹) : M k n)).Finite) :
    ∃ Q : M k n, (∀ x, Q.mulVec x ∈ W) ∧ (∀ x ∈ W, Q.mulVec x = x) ∧
      ∀ g : H, Q * g.val.val = g.val.val * Q := by
  classical
  let T := Set.range fun g : H => g.val.val * P * (↑(g.val⁻¹) : M k n)
  let : Fintype T := fin.fintype
  have : Nonempty T := ⟨⟨_,Set.mem_range_self (1:H)⟩⟩
  have nz : (Fintype.card T : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let Q : M k n := (Fintype.card T : k)⁻¹ • ∑ q : T, q.val
  have qa (x : Fin n → k) : Q.mulVec x =
      (Fintype.card T : k)⁻¹ • ∑ q : T, q.val.mulVec x := by
    unfold Q
    rw [Matrix.smul_mulVec,Matrix.sum_mulVec]
  refine ⟨Q,?_,?_,?_⟩
  · intro x
    rw [qa]
    apply W.smul_mem
    apply W.sum_mem
    rintro ⟨_,⟨g,rfl⟩⟩ _
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact sw g _ (pm _)
  · intro x hx
    have qx (q : T) : q.val.mulVec x = x := by
      obtain ⟨g,hg⟩ := q.property
      rw [← hg,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,px ((↑(g.val⁻¹) : M k n).mulVec x) (sw g⁻¹ x hx),
        Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]
    rw [qa]
    simp_rw [qx]
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul k,smul_smul,
      inv_mul_cancel₀ nz,one_smul]
  · intro g
    let L : H → T → T := fun u q => ⟨u.val.val * q.val * (↑(u.val⁻¹) : M k n),by
      obtain ⟨v,hv⟩ := q.property
      refine ⟨u*v,?_⟩
      rw [← hv]
      simp only [Subgroup.coe_mul,Units.val_mul,mul_inv_rev,mul_assoc]⟩
    have li (u : H) (q : T) : L u⁻¹ (L u q) = q := by
      apply Subtype.ext
      simp only [L,Subgroup.coe_inv,inv_inv,mul_assoc,Units.inv_mul,mul_one]
      rw [← mul_assoc,Units.inv_mul,one_mul]
    let e : Equiv.Perm T := ⟨L g⁻¹,L g,fun q => by simpa only [inv_inv] using li g⁻¹ q,li g⟩
    unfold Q
    rw [smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum]
    apply congrArg (fun x : M k n => (Fintype.card T : k)⁻¹ • x)
    refine Fintype.sum_equiv e _ _ (fun q => ?_)
    change q.val * g.val.val = g.val.val * (L g⁻¹ q).val
    simp only [L,Subgroup.coe_inv,inv_inv,← mul_assoc,Units.mul_inv,one_mul]

end AscOrbit
namespace AscOrbit

open TupleDer MvPolynomial

variable {k : Type} [Field k] {n : ℕ}

theorem lie_vanish {H : Subgroup (M k n)ˣ} (U V : M k n)
    (hz : ∀ g : H, U * g.val.val * V = 0) {B : M k n} (hb : B ∈ lie H) :
    U * B * V = 0 := by
  let f (a b : Fin n) : R k n :=
    ∑ i, (∑ j, U a j • (X (j,i) : R k n)) * C (V i b)
  have vanf (a b : Fin n) : van H (f a b) := by
    intro g
    have eq := congrArg (fun Q : M k n => Q a b) (hz g)
    simpa [f,Algebra.smul_def,Matrix.mul_apply] using eq
  have ev (t : Fin n × Fin n) :
      eval (fun s => (1 : M k n) s.1 s.2) (d B (X t)) = B t.1 t.2 := by
    rw [act]
    simp [Algebra.smul_def,Matrix.one_apply]
  ext a b
  have eq := hb (f a b) (vanf a b) 1
  change eval (fun s => (1 : M k n) s.1 s.2) (d B (f a b)) = 0 at eq
  have dc (c : k) : d B (C c) = 0 := Derivation.map_algebraMap _ _
  simp only [f,map_sum,Derivation.leibniz,dc,smul_eq_mul,mul_zero,zero_add] at eq
  simpa [Derivation.map_smul,Algebra.smul_def,Matrix.mul_apply,mul_comm,ev] using eq

theorem stable_lie (H : Subgroup (M k n)ˣ) (W : Submodule k (Fin n → k))
    (sw : ∀ g : H, ∀ x ∈ W, g.val.val.mulVec x ∈ W) :
    ∀ B ∈ lie H, ∀ x ∈ W, B.mulVec x ∈ W := by
  intro B hb x hx
  obtain ⟨W',hc⟩ := W.exists_isCompl
  let P : M k n := LinearMap.toMatrix' (W.projection W' hc)
  have pm (y : Fin n → k) : P.mulVec y ∈ W := by
    unfold P
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_mem hc _
  have px (y : Fin n → k) (hy : y ∈ W) : P.mulVec y = y := by
    unfold P
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_left hc ⟨y,hy⟩
  have pa (g : H) : (1-P) * g.val.val * P = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
      px _ (sw g _ (pm _)),sub_self,Matrix.zero_mulVec]
  have eq := congrArg (fun R : M k n => R.mulVec x) (lie_vanish (1-P) P pa hb)
  change ((1-P) * B * P).mulVec x = (0 : M k n).mulVec x at eq
  rw [Matrix.zero_mulVec,← Matrix.mulVec_mulVec,px x hx,← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at eq
  rw [eq]
  exact pm _

theorem complement [IsAlgClosed k] [CharZero k] (H : Subgroup (M k n)ˣ)
    (hc : ∀ g : (M k n)ˣ, (∀ p : R k n, van H p → eval (fun t => g.val t.1 t.2) p = 0) → g ∈ H)
    (W : Submodule k (Fin n → k)) (sw : ∀ g : H, ∀ x ∈ W, g.val.val.mulVec x ∈ W)
    (hl : ∃ P : M k n, (∀ x, P.mulVec x ∈ W) ∧ (∀ x ∈ W, P.mulVec x = x) ∧
      ∀ X ∈ lie H, X * P = P * X) :
    ∃ U : Submodule k (Fin n → k), (∀ g : H, ∀ x ∈ U, g.val.val.mulVec x ∈ U) ∧
      IsCompl W U := by
  obtain ⟨P,pm,px,hp⟩ := hl
  obtain ⟨Q,qm,qx,hq⟩ := average H W sw P pm px (finite H hc P hp)
  let f := (Matrix.toLin' Q).codRestrict W qm
  have hf (x : W) : f x = x := Subtype.ext (qx x x.property)
  refine ⟨LinearMap.ker f,?_,LinearMap.isCompl_of_proj hf⟩
  intro g x hx
  have hz : Q.mulVec x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change Q.mulVec (g.val.val.mulVec x) = 0
  rw [Matrix.mulVec_mulVec,hq,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]

end AscOrbit
namespace AscGamma

open TupleDer MvPolynomial

noncomputable section

variable {k : Type} [Field k] {n : ℕ}

theorem inv (S : Subalgebra k (M k n)) (g : (M k n)ˣ) (h : g.val ∈ S) :
    (↑g⁻¹ : M k n) ∈ S := by
  let l := LinearMap.mulLeft k (⟨g.val,h⟩ : S)
  have hi : Function.Injective l := by
    intro x y e
    have hxy : g.val * x.val = g.val * y.val := congrArg Subtype.val e
    exact Subtype.ext ((Units.mul_right_inj g).mp hxy)
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi 1
  have q : g.val * x.val = 1 := congrArg Subtype.val hx
  have eq : x.val = (↑g⁻¹ : M k n) := (Units.mul_right_inj g).mp (q.trans g.mul_inv.symm)
  exact eq ▸ x.property

def lin (φ : Module.Dual k (M k n)) : R k n :=
  ∑ i, ∑ j, φ (Matrix.single i j 1) • (X (i,j) : R k n)

theorem linsum (φ : Module.Dual k (M k n)) (g : M k n) :
    ∑ i, ∑ j, φ (Matrix.single i j 1) * g i j = φ g := by
  have e : ∑ i, ∑ j, (g i j) • (Matrix.single i j 1 : M k n) = g := by
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact (Matrix.matrix_eq_sum_single g).symm
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg φ e

theorem evlin (φ : Module.Dual k (M k n)) (g : M k n) :
    eval (fun t => g t.1 t.2) (lin φ) = φ g := by
  simpa [lin,Algebra.smul_def] using linsum φ g

theorem dlin (φ : Module.Dual k (M k n)) (g : M k n) :
    eval (fun t => (1 : M k n) t.1 t.2) (d g (lin φ)) = φ g := by
  unfold lin
  simp only [map_sum,Derivation.map_smul,act]
  simpa [Algebra.smul_def,Matrix.one_apply] using linsum φ g

theorem gamma (H : Subgroup (M k n)ˣ)
    (hc : ∀ g : (M k n)ˣ, (∀ p : R k n, van H p → eval (fun t => g.val t.1 t.2) p = 0) → g ∈ H)
    (S : Subalgebra k (M k n)) :
    ∃ Γ : Subgroup (M k n)ˣ, Γ ≤ H ∧
      (∀ g : (M k n)ˣ, (∀ p : R k n, van Γ p → eval (fun t => g.val t.1 t.2) p = 0) → g ∈ Γ) ∧
      (∀ u : (M k n)ˣ, u ∈ Γ ↔ u ∈ H ∧ u.val ∈ S) ∧
      ∀ X ∈ lie Γ, X ∈ S := by
  let Γ : Subgroup (M k n)ˣ := {
    carrier := {u | u ∈ H ∧ u.val ∈ S}
    one_mem' := ⟨H.one_mem,S.one_mem⟩
    mul_mem' := fun ha hb => ⟨H.mul_mem ha.1 hb.1,S.mul_mem ha.2 hb.2⟩
    inv_mem' := fun ha => ⟨H.inv_mem ha.1,inv S _ ha.2⟩ }
  have vl (φ : Module.Dual k (M k n)) (hφ : φ ∈ S.toSubmodule.dualAnnihilator) :
      van Γ (lin φ) := by
    intro g
    rw [evlin]
    exact (S.toSubmodule.mem_dualAnnihilator _).mp hφ _ g.property.2
  refine ⟨Γ,fun _ h => h.1,?_,fun _ => Iff.rfl,?_⟩
  · intro g hg
    refine ⟨hc g (fun p hp => hg p (fun a => hp ⟨a.val,a.property.1⟩)),?_⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S.toSubmodule g.val).mp
    intro φ hφ
    rw [← evlin]
    exact hg _ (vl φ hφ)
  · intro x hx
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S.toSubmodule x).mp
    intro φ hφ
    rw [← dlin]
    exact hx _ (vl φ hφ) 1

end
end AscGamma
