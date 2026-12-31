import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Coordinates

namespace Exc1198
open Module

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (T : G →* Module.End k V) (N : Subgroup G)

def stable (S : Submodule k V) := ∀ g : N, ∀ x ∈ S, T g.val x ∈ S

def stableAll (S : Submodule k V) := ∀ g : G, ∀ x ∈ S, T g x ∈ S

def splitOn (U : Submodule k V) := ∀ W : Submodule k V, W ≤ U → stableAll T W →
  ∃ Z : Submodule k V, stableAll T Z ∧ Disjoint W Z ∧ W ⊔ Z = U

theorem stable_sup {S U : Submodule k V} (hs : stable T N S) (hu : stable T N U) :
    stable T N (S ⊔ U) := by
  intro g x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hs g _ ha,_,hu g _ hb,rfl⟩

theorem rotate (hn : N.Normal) (g : G) (W : Submodule k V) (hw : stable T N W) :
    stable T N (W.map (T g)) ∧ stable T N (W.comap (T g)) := by
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    refine ⟨_,hw ⟨_,hn.conj_mem' _ h.property g⟩ x hx,?_⟩
    change T g (T (g⁻¹*h.val*g) x) = T h.val (T g x)
    simp [← mul_apply_eq_comp,← map_mul,mul_assoc]
  intro h x hx
  change T g (T h.val x) ∈ W
  have e := hw ⟨_,hn.conj_mem _ h.property g⟩ _ (show T g x ∈ W from hx)
  change T (g*h.val*g⁻¹) (T g x) ∈ W at e
  simpa only [← mul_apply_eq_comp,← map_mul,mul_assoc,inv_mul_cancel,mul_one] using e

theorem avoiding (hn : N.Normal) {U : Submodule k V} [FiniteDimensional k U]
    (hu : stableAll T U) (hs : splitOn T U)
    (W : Submodule k V) (hw : W ≤ U) (sw : stable T N W) (ne : W ≠ U) :
    ∃ P : Submodule k V, P ≤ U ∧ stable T N P ∧ Disjoint W P ∧ ¬ P ≤ W := by
  let C := ⨅ g : G, W.comap (T g)
  have cw : C ≤ W := by
    intro x hx
    have e : T 1 x ∈ W := (Submodule.mem_iInf (fun g => W.comap (T g))).mp hx 1
    simpa using e
  have sc : stableAll T C := by
    intro g x hx
    apply (Submodule.mem_iInf (fun g => W.comap (T g))).mpr
    intro t
    change T t (T g x) ∈ W
    have e : T (t*g) x ∈ W := (Submodule.mem_iInf (fun g => W.comap (T g))).mp hx (t*g)
    simpa using e
  obtain ⟨Z,sz,dz,cz⟩ := hs C (cw.trans hw) sc
  have zu : Z ≤ U := cz ▸ le_sup_right
  have nz : Z ≠ ⊥ := by
    intro h
    rw [h,sup_bot_eq] at cz
    exact ne (le_antisymm hw (cz ▸ cw))
  let good := {M : Submodule k V | M ≤ Z ∧ stable T N M ∧ M ≠ ⊥}
  have hn' : good.Nonempty := ⟨Z,le_rfl,fun g => sz g.val,nz⟩
  let M := Function.argminOn (fun P : Submodule k V => finrank k P) good hn'
  obtain ⟨mz,sm,nm⟩ : M ≤ Z ∧ stable T N M ∧ M ≠ ⊥ :=
    Function.argminOn_mem (fun P : Submodule k V => finrank k P) good hn'
  have mnu : ¬ M ≤ C := by
    intro h
    exact nm (eq_bot_iff.mpr ((le_inf h mz).trans dz.le_bot))
  obtain ⟨g,hg⟩ : ∃ g, ¬ M ≤ W.comap (T g) := not_forall.mp (fun h => mnu (le_iInf h))
  have fm := Submodule.finiteDimensional_of_le (mz.trans zu)
  have me : M ⊓ W.comap (T g) = ⊥ := by
    by_contra h
    have hq : M ⊓ W.comap (T g) ∈ good :=
      ⟨inf_le_left.trans mz,fun t x hx =>
        ⟨sm t x hx.1,(rotate T N hn g W sw).2 t x hx.2⟩,h⟩
    exact Function.not_lt_argminOn (fun P : Submodule k V => finrank k P) good hq
      (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge inf_le_left
        (fun h' => hg (h'.trans inf_le_right))))
  refine ⟨M.map (T g),Submodule.map_le_iff_le_comap.mpr
    (fun x hx => hu g x (zu (mz hx))), (rotate T N hn g M sm).1,?_,
      fun h => hg (Submodule.map_le_iff_le_comap.mp h)⟩
  rw [Submodule.disjoint_def]
  rintro _ hw' ⟨x,hx,rfl⟩
  have hh : x ∈ M ⊓ W.comap (T g) := ⟨hx,hw'⟩
  rw [me,Submodule.mem_bot] at hh
  rw [hh,map_zero]

theorem clifford (hn : N.Normal) {U : Submodule k V} [FiniteDimensional k U]
    (hu : stableAll T U) (hs : splitOn T U)
    (W : Submodule k V) (hw : W ≤ U) (sw : stable T N W) :
    ∃ D : Submodule k V, stable T N D ∧ Disjoint W D ∧ W ⊔ D = U := by
  let good := {D : Submodule k V | D ≤ U ∧ stable T N D ∧ Disjoint W D}
  have ne : good.Nonempty := ⟨⊥,bot_le,by
    intro g x hx
    rw [Submodule.mem_bot] at hx; simp [hx],disjoint_bot_right⟩
  let cod := fun D : Submodule k V => finrank k U - finrank k D
  let D := Function.argminOn cod good ne
  obtain ⟨du,sd,dj⟩ : D ≤ U ∧ stable T N D ∧ Disjoint W D := Function.argminOn_mem cod good ne
  refine ⟨D,sd,dj,?_⟩
  by_contra ns
  obtain ⟨P,pu,sp,dp,np⟩ := avoiding T N hn hu hs _ (sup_le hw du) (stable_sup T N sw sd) ns
  have de : Disjoint W (D ⊔ P) := by
    rw [Submodule.disjoint_def]
    intro x hx h
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    have hz' : z ∈ W ⊔ D := by
      simpa using (W ⊔ D).sub_mem (show y+z ∈ W ⊔ D from (show W ≤ W ⊔ D from le_sup_left) hx)
        (show y ∈ W ⊔ D from (show D ≤ W ⊔ D from le_sup_right) hy)
    have e := Submodule.disjoint_def.mp dp z hz' hz
    rw [e,add_zero] at hx ⊢
    exact Submodule.disjoint_def.mp dj y hx hy
  have q := sup_le du pu
  have gm : D ⊔ P ∈ good := ⟨q,stable_sup T N sd sp,de⟩
  have fd := Submodule.finiteDimensional_of_le q
  have f₁ := Submodule.finrank_lt_finrank_of_lt
    (show D < D ⊔ P from lt_of_le_not_ge le_sup_left
      (fun h => np ((le_sup_right.trans h).trans le_sup_right)))
  have f₂ := Submodule.finrank_mono q
  exact Function.not_lt_argminOn cod good gm (show cod (D ⊔ P) < cod D by unfold cod; omega)

end Exc1198
namespace Exc1198
noncomputable section

variable {k : Type} [Field k] {n m : ℕ} {H : Subgroup (Mat k n)ˣ}

theorem coeffTranslate (t : Idx n m) (g : H) :
    τ H m g (coord H m t) = ∑ j : Fin n, ∑ l : Fin n,
    ((↑g.val⁻¹ : Mat k n) t.2.2.1 l * g.val.val j t.2.2.2) • coord H m (t.1,t.2.1,l,j) := by
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change coord H m t (fun i => g⁻¹ * x i * g) = _
  rcases t with ⟨b,i,r,s⟩
  cases b <;> simp only [coord, Bool.false_eq_true, ↓reduceIte, Subgroup.coe_mul,
    Subgroup.coe_inv,mul_inv_rev,inv_inv,Units.val_mul, ← mul_assoc, Matrix.mul_apply,Finset.sum_mul]
    <;> apply Finset.sum_congr rfl <;> intro j _ <;> apply Finset.sum_congr rfl <;> intro l _
    <;> ring

theorem coordPlane (H : Subgroup (Mat k n)ˣ) (m : ℕ) :
    let W := Submodule.span k (Set.range (coord H m))
    FiniteDimensional k W ∧ W ≤ (A H m).toSubmodule ∧ stableAll (τ H m) W := by
  intro W
  refine ⟨?_,Submodule.span_le.mpr ?_,?_⟩
  · exact Module.Finite.span_of_finite k (Set.finite_range _)
  · rintro _ ⟨t,rfl⟩
    exact ⟨MvPolynomial.X t, MvPolynomial.aeval_X _ _⟩
  intro g f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,rfl⟩ := hx
    rw [coeffTranslate]
    exact W.sum_mem fun j _ => W.sum_mem fun l _ => W.smul_mem _
      (Submodule.subset_span (Set.mem_range_self _))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx

theorem localFinite (H : Subgroup (Mat k n)ˣ) (m : ℕ) (f : Fn H m) (hf : f ∈ A H m) :
    ∃ U : Submodule k (Fn H m), FiniteDimensional k U ∧ U ≤ (A H m).toSubmodule ∧
      stableAll (τ H m) U ∧ f ∈ U := by
  obtain ⟨p,rfl⟩ := hf
  change ∃ U : Submodule k (Fn H m), FiniteDimensional k U ∧ U ≤ (A H m).toSubmodule ∧
    stableAll (τ H m) U ∧ MvPolynomial.aeval (coord H m) p ∈ U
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
    obtain ⟨fw,aw,sw⟩ := coordPlane H m
    refine ⟨U * W,Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp fu).mul
      (Module.Finite.iff_fg.mp fw)),Submodule.mul_le.mpr
        (fun _ ha _ hb => (A H m).mul_mem (au ha) (aw hb)),?_,?_⟩
    · intro g x hx
      refine Submodule.mul_induction_on (C:=fun y => τ H m g y ∈ U * W) hx ?_ ?_
      · intro a ha b hb
        exact Submodule.mul_mem_mul (su g a ha) (sw g b hb)
      · intro x y hx hy
        rw [map_add]; exact Submodule.add_mem _ hx hy
    · rw [map_mul,MvPolynomial.aeval_X]
      exact Submodule.mul_mem_mul pu (Submodule.subset_span (Set.mem_range_self _))

theorem trans_A (H : Subgroup (Mat k n)ˣ) (m : ℕ) : stableAll (τ H m) (A H m).toSubmodule := by
  intro g x hx
  obtain ⟨_,_,ha,hs,hx⟩ := localFinite H m x hx
  exact ha (hs g x hx)

end
end Exc1198
namespace Exc1198

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (T : G →* Module.End k V) (N : Subgroup G)

def dif (U : Submodule k V) : Submodule k V :=
  Submodule.span k {x : V | ∃ g : N, ∃ y ∈ U, x = T g.val y - y}

theorem dif_mem (U : Submodule k V) (g : N) (x) (hx : x ∈ U) :
    T g.val x - x ∈ dif T N U := Submodule.subset_span ⟨g,x,hx,rfl⟩

theorem dif_le {U : Submodule k V} (hs : stable T N U) : dif T N U ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,y,hy,rfl⟩
  exact U.sub_mem (hs g _ hy) hy

theorem dif_mon {U W : Submodule k V} (hle : U ≤ W) : dif T N U ≤ dif T N W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,y,hy,rfl⟩
  exact dif_mem T N W g _ (hle hy)

theorem stable_dif (U : Submodule k V) : stable T N (dif T N U) := by
  intro g x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,y,hy,rfl⟩ := hx
    have e := (dif T N U).sub_mem (dif_mem T N U (g*t) y hy) (dif_mem T N U g y hy)
    simpa [sub_sub_sub_cancel_right] using e
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

variable (M : Submodule k V)
  (loc : ∀ x ∈ M, ∃ U : Submodule k V,
    FiniteDimensional k U ∧ U ≤ M ∧ stableAll T U ∧ x ∈ U)
  (hn : N.Normal)
  (hs : ∀ U : Submodule k V, FiniteDimensional k U → U ≤ M → stableAll T U → splitOn T U)

include loc in
theorem local_dif (x) (hx : x ∈ dif T N M) : ∃ U : Submodule k V,
    FiniteDimensional k U ∧ U ≤ M ∧ stableAll T U ∧ x ∈ dif T N U := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,y,hy,rfl⟩ := hx
    obtain ⟨U,fu,le,su,hu⟩ := loc y hy
    exact ⟨U,fu,le,su,dif_mem T N U g y hu⟩
  | zero =>
    refine ⟨⊥,inferInstance,bot_le,?_,Submodule.zero_mem _⟩
    intro g x hx
    rw [Submodule.mem_bot] at hx
    simp [hx]
  | add x y _ _ hx hy =>
    obtain ⟨U,fu,au,su,pu⟩ := hx
    obtain ⟨W,fw,aw,sw,qw⟩ := hy
    refine ⟨U ⊔ W,inferInstance,sup_le au aw,?_,Submodule.add_mem _
      (dif_mon T N le_sup_left pu) (dif_mon T N le_sup_right qw)⟩
    intro g x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,su g _ ha,_,sw g _ hb,rfl⟩
  | smul c x _ hx =>
    obtain ⟨U,fu,au,su,pu⟩ := hx
    exact ⟨U,fu,au,su,Submodule.smul_mem _ _ pu⟩

include loc hn hs in
theorem dif_fixed (x) (hx : x ∈ dif T N M) (fix : ∀ g : N, T g.val x = x) : x = 0 := by
  obtain ⟨U,fu,le,su,hu⟩ := local_dif T N M loc x hx
  have xm := dif_le T N (show stable T N U from fun g => su g.val) hu
  let W := Submodule.span k ({x} : Set V)
  have wm : W ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr xm)
  have fixed (g : N) (w) (hw : w ∈ W) : T g.val w = w := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul,fix]
  obtain ⟨Z,sz,dj,top⟩ := clifford T N hn su (hs U fu le su) W wm
    (fun g w hw => (fixed g w hw).symm ▸ hw)
  have sub : dif T N U ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,y,hy,rfl⟩
    rw [← top] at hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add,fixed g a ha,add_sub_add_left_eq_sub]
    exact Z.sub_mem (sz g _ hb) hb
  exact Submodule.disjoint_def.mp dj x (Submodule.subset_span (Set.mem_singleton x)) (sub hu)

include loc hn hs in
theorem project_in (W : Submodule k V) (sw : stable T N W)
    (x) (hx : x ∈ M) (hxw : x ∈ W) :
    ∃ y ∈ M, y ∈ W ∧ (∀ g : N, T g.val y = y) ∧ x-y ∈ dif T N M := by
  obtain ⟨U,fu,le,su,xu⟩ := loc x hx
  let C := U ⊓ W
  have sc : stable T N C := fun g x h => ⟨su g.val x h.1,sw g x h.2⟩
  have dc := dif_le T N sc
  obtain ⟨Z,sz,dj,top⟩ := clifford T N hn su (hs U fu le su)
    (dif T N C) (dc.trans inf_le_left) (stable_dif T N C)
  have e : x ∈ dif T N C ⊔ Z := by rwa [top]
  obtain ⟨d,hd,y,hy,eq⟩ := Submodule.mem_sup.mp e
  have yc : y ∈ C := by
    rw [← eq] at xu hxw
    simpa using C.sub_mem (show d+y ∈ C from ⟨xu,hxw⟩) (dc hd)
  refine ⟨y,le yc.1,yc.2,fun g => ?_,?_⟩
  · exact sub_eq_zero.mp (Submodule.disjoint_def.mp dj _
      (dif_mem T N C g y yc) (Z.sub_mem (sz g y hy) hy))
  · rw [← eq,add_sub_cancel_right]
    exact dif_mon T N (inf_le_left.trans le) hd

end Exc1198
namespace Exc1198
variable {k : Type} [Field k] {n : ℕ}

theorem reynolds (H : Subgroup (Mat k n)ˣ) (m : ℕ) (K : Subgroup (Mat k n)ˣ)
    (hn : (K.subgroupOf H).Normal) (hs : HSplit H m) :
    ∃ E : A H m →ₗ[k] I H m K, E 1 = 1 ∧
      (∀ (a : I H m K) (x : A H m), (E (toA a * x)).val = a.val * (E x).val) ∧
      ∀ W : Submodule k (Fn H m),
        (∀ h : K.subgroupOf H, ∀ x ∈ W, τ H m h.val x ∈ W) →
        ∀ x : A H m, x.val ∈ W → (E x).val ∈ W := by
  classical
  let T := τ H m
  let N := K.subgroupOf H
  let M := (A H m).toSubmodule
  let D := dif T N M
  have hsplit : ∀ U : Submodule k (Fn H m), FiniteDimensional k U → U ≤ M →
      stableAll T U → splitOn T U := fun U fu hu su W => hs U W fu hu su
  have hx : ∀ x : A H m, ∃ y : I H m K, x.val - y.val ∈ D := by
    intro x
    obtain ⟨y,fy,_,sy,dy⟩ := project_in T N M (localFinite H m) hn hsplit
      ⊤ (fun _ _ _ => Submodule.mem_top) x.val x.property Submodule.mem_top
    exact ⟨⟨y,(mem_I _ _ _ _).mpr ⟨fy,sy⟩⟩,dy⟩
  choose e he using hx
  have unique (x : A H m) (y : I H m K) (h : x.val - y.val ∈ D) : e x = y := by
    have hd : (e x).val - y.val ∈ D := by
      simpa only [sub_sub_sub_cancel_left] using D.sub_mem h (he x)
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply dif_fixed T N M (localFinite H m) hn hsplit _ hd
    intro g
    rw [map_sub,show T g.val (e x).val = (e x).val from
      ((mem_I _ _ _ _).mp (e x).property).2 g,
      show T g.val y.val = y.val from ((mem_I _ _ _ _).mp y.property).2 g]
  let E : A H m →ₗ[k] I H m K :=
    { toFun := e
      map_add' := fun x y => unique _ _ (by
        change x.val + y.val - ((e x).val + (e y).val) ∈ D
        rw [add_sub_add_comm]
        exact D.add_mem (he x) (he y))
      map_smul' := fun c x => unique _ _ (by
        change c • x.val - c • (e x).val ∈ D
        rw [← smul_sub]
        exact D.smul_mem c (he x)) }
  refine ⟨E,unique 1 1 (by change (1 : Fn H m)-1 ∈ D; simp),?_,?_⟩
  · intro a x
    have mulD (y : Fn H m) (hy : y ∈ D) : a.val * y ∈ D := by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g,b,hb,rfl⟩ := hy
        have hf : T g.val a.val = a.val := ((mem_I _ _ _ _).mp a.property).2 g
        have tr : T g.val (a.val*b) = T g.val a.val * T g.val b := rfl
        have h := dif_mem T N M g _ ((A H m).mul_mem (toA a).property hb)
        change T g.val (a.val*b) - a.val*b ∈ D at h
        rw [tr,hf] at h
        rwa [mul_sub]
      | zero => rw [mul_zero]; exact D.zero_mem
      | add y z _ _ hy hz => rw [mul_add]; exact D.add_mem hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact D.smul_mem c hy
    have eq := unique (toA a * x) (a * E x) (by
      change a.val*x.val-a.val*(e x).val ∈ D
      rw [← mul_sub]
      exact mulD _ (he x))
    exact congrArg Subtype.val eq
  intro W sw x xw
  obtain ⟨y,fy,wy,sy,dy⟩ := project_in T N M (localFinite H m) hn hsplit
    W sw x.val x.property xw
  change (e x).val ∈ W
  rw [unique x ⟨y,(mem_I _ _ _ _).mpr ⟨fy,sy⟩⟩ dy]
  exact wy

end Exc1198
