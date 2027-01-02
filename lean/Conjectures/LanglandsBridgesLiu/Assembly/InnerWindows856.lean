import Conjectures.LanglandsBridgesLiu.Assembly.OldWindows856
import Conjectures.LanglandsBridges.V4LocalTwistedSatakeInjectivity
import Conjectures.LanglandsBridges.Assembly.LiuInnerTransfer

namespace LiuGlobalTransfer
set_option maxHeartbeats 95000000
set_option maxRecDepth 35000
set_option synthInstance.maxHeartbeats 300000

-- L-langlands-bridges-v4-inner-form-weil-parameter
-- bff4a0e2edafe5cf41989b05d0af9817c07e76cc3674098ea58cfe6f765bd61f
theorem interpolationOfInner (hi : InnerParameter) : Interpolation := by
  classical
  unfold Interpolation
  unfold InnerParameter at hi
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK
    A rat tr span f N U sub ne inv left smooth adm fin z packets
  obtain ⟨_,ρ,cy,ct,⟨B₁,fd,coeff⟩,_,inert,localJ⟩ :=
    hi p l n r F k ι S w u D h G L d V σ τ
      hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK
      f N sub ne inv left smooth adm
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  -- Trivialize the local descent as in packetsByIndependence.
  let desc₀ := fun a:M B => sep a ∧ ∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
  have ed : desc (fun _ => 1) = desc₀ := by
    funext x
    apply propext
    refine and_congr_right fun _ => forall_congr' fun g => ?_
    change (1 : M B) * _ * 1 = x ↔ _
    rw [one_mul,mul_one]
    constructor
    · intro he i j
      have e := congrFun (congrFun he (σ g i)) (σ g j)
      simpa using e.symm
    · intro he
      ext i j
      simpa using (he (σ g⁻¹ i) (σ g⁻¹ j)).symm
  let loc₀ := fun v => closure {a:M (E v) | ∃ b,desc₀ b∧∀ i j,a i j=inc v (b i j)}
  have el : loc (fun _ => 1) = loc₀ := by
    unfold loc
    rw [ed]
  let good₀ := fun v:P => (∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      (∀ g,g∈H v↔eqs g∧g.val∈loc₀ v) ∧
      (∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)
  have gl (v : P) (hq : qs v (j v)) (inert : ∀ g∈(V v).inertiaSubgroup F,C g.val) :
      good₀ v := by
    refine ⟨inert,fun g => ?_,hK v⟩
    rw [hH,← el]
    exact and_congr_right (hq.2 g)
  have hjordan (v : P) (hvU : v ∈ U) (g : (V v).decompositionSubgroup F)
      (hg : ∀ x : V v, (V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1) :
      ∃ a b : L, let s := a.val.val * T u (z v) * act g.val a.val.inv
                 (b.val.val - 1)^n = 0 ∧ b.val.val * s = s * act g.val b.val.val ∧
                 (ρ g.val).val.val = b.val.val * s := by
    obtain ⟨y,hy,yn,yf⟩ := hvU.2.2
    obtain ⟨t,ht⟩ := (packets v hvU).1
    obtain ⟨iw,φ,hφ,eφ⟩ := (packets v hvU).2 t ht
    obtain ⟨_,z',ψ,⟨a,b,hb,hs,hρ⟩,hψ,eψ⟩ := ((localJ v hvU).2.2 g hg).2 t ht
    haveI : IsDiscreteValuationRing v.val := v.property
    haveI : Finite (IsLocalRing.ResidueField v.val) := LB4.residue_finite F (ZMod p) v
    have agree := Conjectures.LanglandsBridges.V4LocalTwistedSatakeInjectivity
      p n r F k ι v.val S w u D h G L (V v) σ τ hn eq gm lm reg op fx equiv
      pinL pinG (hv v) hvU.2.1 g (H v) (K v) t (z v) z' φ ψ hg
      (gl v hvU.1 hvU.2.1).2.1 (hK v) ht.1 ht.2.1 ht.2.2 iw hφ hψ
    obtain ⟨a',ea⟩ := agree (by
      intro e
      refine ⟨(eφ e).1,?_⟩
      intro R hR
      have hm := N.sub_mem ((eψ e).2 R hR y hy yf) ((eφ e).2 R hR y hy yf)
      rw [sub_sub_sub_cancel_left, ← sub_smul] at hm
      by_contra hne
      exact yn ((N.smul_mem_iff (sub_ne_zero.mpr hne)).mp hm))
    have hnew : (a*a').val.val * T u (z v) * act g.val (a*a').val.inv =
        a.val.val * T u z' * act g.val a.val.inv := by
      change a.val.val * a'.val.val * T u (z v) * act g.val (a'.val.inv * a.val.inv) = _
      have ha : act g.val (a'.val.inv * a.val.inv) =
          act g.val a'.val.inv * act g.val a.val.inv := V4WTDU.actMat_mul τ g.val _ _
      change T u z' = a'.val.val * T u (z v) * act g.val a'.val.inv at ea
      rw [ha,ea]
      simp only [mul_assoc]
    refine ⟨a*a',b,?_⟩
    dsimp only
    rw [hnew]
    exact ⟨hb,hs,hρ⟩
  choose! aa bb hh using hjordan
  let D₁ := fun (v : P) (g : Γ) =>
    if hg : g ∈ (V v).decompositionSubgroup F then
      ({(aa v ⟨g,hg⟩, bb v ⟨g,hg⟩)} : Set (L × L)) else ∅
  obtain ⟨W₀,hw⟩ := AC.weilGroup p F
  have ew : ∀ g : Γ, g ∈ W₀ ↔ g ∈ W := fun g => Set.ext_iff.mp hw g
  have gw : geom ⊆ W := by
    intro g hg
    exact ⟨0,Or.inl (fun x hx => by simpa using hg x hx)⟩
  -- Interpolation also bounds the coefficients outside W.
  let ρ' := fun g : Γ => if g ∈ W then ρ g else ρ 1
  have onW (g : Γ) (hg : g ∈ W) : ρ' g = ρ g := if_pos hg
  let O₁ := fun (x : Γ) (e : ℝ) =>
    {y : Γ | y ∈ geom → ∀ i j, ‖(ρ y).val.val i j - (ρ x).val.val i j‖ ≤ e}
  refine ⟨B₁,fun g => {ρ' g},D₁,O₁,fd,fun g => isCompact_singleton,?_,?_,?_⟩
  · intro v g
    unfold D₁
    split
    · exact isCompact_singleton
    · exact isCompact_empty
  · intro x hx e he
    change ∀ᶠ y in nhds x, y ∈ geom → ∀ i j, ‖(ρ y).val.val i j - (ρ x).val.val i j‖ ≤ e
    apply eventually_nhdsWithin_iff.mp
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    filter_upwards [(ct i j x hx).tendsto.eventually (Metric.ball_mem_nhds _ he)] with y hy
    rw [← dist_eq_norm_sub]
    exact (Metric.mem_ball.mp hy).le
  · intro R
    refine ⟨ρ',fun g => rfl,?_,?_,?_,?_⟩
    · intro g _
      unfold ρ'
      split
      · exact coeff g ‹g ∈ W›
      · exact coeff 1 ((ew _).mp W₀.one_mem)
    · intro g _ a _ hg ha
      have hga := (ew (g*a)).mp (W₀.mul_mem ((ew g).mpr hg) ((ew a).mpr ha))
      rw [onW _ hga,onW _ hg,onW _ ha]
      exact cy g hg a ha
    · intro x _ y _ hx hy e _ hm
      rw [onW _ (gw hy),onW _ (gw hx)]
      exact hm hy
    · intro v hU
      constructor
      · intro g hg _
        have hgw : g.val ∈ W := gw (WP.inertiaGeom p F _ ⟨g,hg⟩)
        rw [onW _ hgw]
        exact inert v hU g hg
      · intro g _ hg
        rw [onW _ (((localJ v hU).2.2 g hg).1)]
        refine ⟨aa v g,bb v g,?_,hh v hU g hg⟩
        simp [D₁,g.property]

theorem windowsOfInner (hi : InnerParameter) : DeskCurrent3 :=
  windowsOfInterpolation (interpolationOfInner hi)

theorem bothOfInner (a : DeskCurrent1) (hi : InnerParameter) (r : DeskRootedTask) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothFromPublished a (windowsOfInner hi) r

#print axioms interpolationOfInner
#print axioms windowsOfInner
#print axioms bothOfInner
end LiuGlobalTransfer
