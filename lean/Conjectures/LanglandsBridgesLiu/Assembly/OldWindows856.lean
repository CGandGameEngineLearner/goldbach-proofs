import Conjectures.LanglandsBridgesLiu.Assembly.BoundedWindows856

namespace LiuGlobalTransfer
set_option maxHeartbeats 95000000
set_option maxRecDepth 35000
set_option synthInstance.maxHeartbeats 300000

-- Converse to ByW.localJ. Choose the closed orbit in the orbit closure and
-- use uniqueness of the semisimple factor to identify its conjugacy class.
open TwW ByW in
private theorem regularOfJordan {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {H L : Subgroup (Mat k n)ˣ} (c : Context H L) (P : H) (x t : L)
    (hs : Module.End.IsSemisimple (t.val.val * P.val.val).toLin')
    (hj : Has L (x.val.val * P.val.val) (t.val.val * P.val.val))
    (f : Exc1198.Fn L 1) (hf : ByW.reg (fun _ => P.val) f) :
    f (fun _ => x) = f (fun _ => t) := by
  classical
  let p := fun _ : Fin 1 => P
  let X := fun _ : Fin 1 => x
  let T := fun _ : Fin 1 => t
  obtain ⟨y,hy,hb⟩ := closept c p X
  let Y := front y (pp p) 0
  have ss : Module.End.IsSemisimple Y.val.toLin' := by
    apply Module.End.isSemisimple_iff.mpr
    intro W hW
    obtain ⟨U,hU,hc⟩ := Crit1197.split (values y (pp p)) hy W (by
      intro i v hv
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact (Module.End.mem_invtSubmodule _).mp hW hv)
    exact ⟨U,(Module.End.mem_invtSubmodule _).mpr (fun v hv => hU 0 v hv),hc⟩
  have ep : Rep L (values X (pp p)) (values y (pp p))
      (values X (pp p) 0) (values y (pp p) 0) :=
    ⟨ExcMinimal.Z k n 0,ExcMinimal.evZ _ _,fun _ => ExcMinimal.evZ _ _⟩
  have hxy : Has L (x.val.val * P.val.val) Y.val :=
    jmove c hb (shift c p X 0) (Algebra.subset_adjoin ⟨0,rfl⟩) Y ep ss
  obtain ⟨a,b,hb₁,hb₂,hb₃⟩ := hj
  let s := a.val * (t.val * P.val) * a.val⁻¹
  have hp : Part L (x.val.val * P.val.val) s := by
    refine ⟨semConj (t.val * P.val) a.val hs, b, ⟨n,hb₁⟩, ?_, ?_⟩
    · apply Units.ext
      exact hb₂.symm
    · exact hb₃.trans hb₂
  obtain ⟨u,hu⟩ := (partHas hp (t:=Y.val) (fun _ => ss)).mp hxy
  have ey : Y.val = cj (u⁻¹*a).val (t.val.val * P.val.val) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, cjc]
    change Y.val = cj u.val⁻¹ s.val
    rw [hu,uncj]
  refine (regEq c p hb f hf).symm.trans (hf.2 (u⁻¹*a) T y ?_)
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact Units.ext ey

-- Adapted from V4WTDU.trace_pipeline_untwist and parameterByInterpolation.
private lemma oldContinuousSum {X R ι : Type*} [TopologicalSpace X]
    [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R]
    {s : Set X} (t : Finset ι) (f : ι → X → R) (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = (fun x => f a x + ∑ i ∈ t, f i x) := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

open V4WTDU
-- L-langlands-bridges-v4-finite-weil-interpolation
-- fd74e6f362eec95deec8ae55e728862a5bf5917f773e93d26941f33fb8cdb251
theorem windowsOfInterpolation (hi : Interpolation) : DeskCurrent3 := by
  classical
  apply traceSuffices
  unfold TraceOnly
  unfold Interpolation at hi
  have hc : CompactGluing := Conjectures.LanglandsBridges.V4FiniteFrobeniusCompactGluing
  unfold CompactGluing at hc
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK
    A rat tr span f N U sub ne inv left smooth adm fin z packets M₁ coord₁ inertia fr perm X₁ regular
  obtain ⟨B₁,Y,D₁,O₁,fd,compact,witness,modulus,finite⟩ :=
    hi p l n r F k ι S w u D h G L d V σ τ
      hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK
      f N sub ne inv left smooth adm fin z packets
  let ram := fun v : U => {g : Γ | ∃ a ∈ (V v.val).inertiaSubgroup F, a.val = g}
  let frob := fun v : U => {g : Γ | ∃ a : (V v.val).decompositionSubgroup F, a.val = g ∧
    ∀ x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  obtain ⟨ρ,bounded,cc,cont,coef,_,inert,localJ⟩ :=
    (hc Γ U l n r k B₁ L τ W geom ram frob u (fun v _ => z v.val) Y
      (fun v => D₁ v.val) (fun x _ _ => O₁ x) fd
      (fun g => ⟨compact g,by obtain ⟨a,hb,_⟩ := finite ∅; exact ⟨_,hb g⟩⟩)
      (fun v g _ => witness v.val g)
      (fun x hx _ _ e he => mem_nhdsWithin_of_mem_nhds (modulus x hx e he))
      (by
        intro R
        obtain ⟨ρ,bb,co,cy,md,pl⟩ := finite R
        refine ⟨ρ,bb,fun g hg a ha => cy g hg.1 a ha.1 hg.2 ha.2,
          fun g hg => co g hg.1,
          fun x hx i j e he y hy hy' => md x hx.1 y hy.1 hx.2 hy.2 e he hy' i j,?_,?_⟩
        · rintro v g hg ⟨a,ha,rfl⟩
          exact (pl v.val v.property).1 a ha hg
        · rintro v g hg ⟨a,rfl,ha⟩
          exact (pl v.val v.property).2 a hg ha)).2
  obtain ⟨W₀,hw⟩ := AC.weilGroup p F
  have ew : ∀ g : Γ, g ∈ W₀ ↔ g ∈ W := fun g => Set.ext_iff.mp hw g
  have gw : geom ⊆ (W₀ : Set Γ) := by
    intro g hg
    exact (ew g).mpr ⟨0,Or.inl (fun x hx => by simpa using hg x hx)⟩
  have opt : IsOpen (τ.ker : Set Γ) := by
    have e : τ.ker = σ.ker := by ext g; exact (equiv g).1.symm
    rw [e]
    exact op
  have cy (g : Γ) (hg : g ∈ W₀) (a : Γ) (ha : a ∈ W₀) :
      (ρ (g*a)).val.val = (ρ g).val.val * act g (ρ a).val.val :=
    cc g ((ew _).mp hg) a ((ew _).mp ha)
  have hρ_coc (g : Γ) (hg : g ∈ W) (a : Γ) (ha : a ∈ W) :
      (ρ (g*a)).val.val = (ρ g).val.val * act g (ρ a).val.val :=
    cc g hg a ha
  have hgm_W : geom ⊆ W := fun g hg => (ew g).mp (gw hg)
  choose zpt zmem hz using fun v : U => lm.2.2.2.2.1 (z v.val)
  let t : U → L := fun v => ⟨zpt v,zmem v⟩
  have ht : ∀ v : U, (t v).val.val = T u (z v.val) := hz
  let pm := pmMat (k := k) τ
  have hρ_one : (ρ 1).val.val = 1 := by
    have h1 := cy 1 W₀.one_mem 1 W₀.one_mem
    rw [mul_one] at h1
    have hact1 : act 1 (ρ 1).val.val = (ρ 1).val.val := actMat_one_g τ _
    change (ρ 1).val.val = (ρ 1).val.val * act 1 (ρ 1).val.val at h1
    rw [hact1] at h1
    have h2 := congrArg (fun M => (ρ 1).val.inv * M) h1
    rw [← mul_assoc, (ρ 1).val.inv_val, one_mul] at h2
    exact h2.symm
  let trW := fun g : Γ => Matrix.trace ((ρ g).val.val * pm g)
  refine ⟨t, trW, ht, ?_, ?_, ?_⟩
  · intro a ha
    let M₀ : Matrix (Fin n) (Fin n) k := (ρ a).val.val * pm a
    have hfun_eq : ∀ x ∈ geom,
        trW (x * a) = ∑ i : Fin n, ∑ s : Fin n,
          (∑ q : Fin n, (ρ x).val.val i q * pm x q s) * M₀ s i := by
      intro x hx
      have hxW : x ∈ W := hgm_W hx
      have hprod : (ρ (x * a)).val.val * pm (x * a) = (ρ x).val.val * pm x * M₀ := by
        rw [hρ_coc x hxW a ha]
        change (ρ x).val.val * actMat τ x (ρ a).val.val * pmMat τ (x * a) =
          (ρ x).val.val * pmMat τ x * ((ρ a).val.val * pmMat τ a)
        rw [pmMat_mul, ← mul_assoc, mul_assoc (ρ x).val.val, actMat_mul_pm]
        simp only [mul_assoc]
      dsimp only [trW]
      rw [hprod]
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_apply]
    have hsum_cont : ContinuousOn
        (fun x : GalF F => ∑ i : Fin n, ∑ s : Fin n,
          (∑ q : Fin n, (ρ x).val.val i q * pm x q s) * M₀ s i) (geom) := by
      refine oldContinuousSum _ _ fun i _ => oldContinuousSum _ _ fun s _ => ?_
      refine ContinuousOn.mul ?_ continuousOn_const
      refine oldContinuousSum _ _ fun q _ => ?_
      exact (cont i q).mul (pmMat_continuous τ opt q s).continuousOn
    exact hsum_cont.congr hfun_eq
  · intro v g hg a ha
    have hg_W : g ∈ W := by
      rcases hg with ⟨a,ha,rfl⟩
      exact hgm_W (WP.inertiaGeom p F _ ⟨a,ha⟩)
    have hτg : τ g = 1 := by
      rcases hg with ⟨a,ha,rfl⟩
      exact (equiv _).1.mp (v.property.2.1 a ha)
    have hτg_inv : τ g⁻¹ = 1 := by rw [map_inv, hτg, inv_one]
    have hρg : ρ g = 1 := inert v g hg
    have hact_id : act g (ρ a).val.val = (ρ a).val.val := by
      ext i j
      dsimp only [act]
      rw [Matrix.of_apply, hτg_inv]
      rfl
    have hpm_id : pm g = 1 := by
      ext i j; simp [pm, pmMat, hτg, Matrix.one_apply]
    have hprod : (ρ (g * a)).val.val * pm (g * a) = (ρ a).val.val * pm a := by
      rw [hρ_coc g hg_W a ha, hρg, hact_id]
      change 1 * (ρ a).val.val * pmMat τ (g * a) = (ρ a).val.val * pmMat τ a
      rw [one_mul, pmMat_mul]
      change (ρ a).val.val * (pm g * pm a) = (ρ a).val.val * pm a
      rw [hpm_id, one_mul]
    dsimp only [trW]
    rw [hprod]
  · intro m y hy
    have hy₀ : ∀ i, y i ∈ W₀ := fun i => (ew _).mpr (hy i)
    refine ⟨fun i => ρ (y i), ?_, ?_⟩
    · intro w hw
      clear hw
      have hword : (w.map (fun i => (ρ (y i)).val.val * pm (y i))).prod =
          (ρ ((w.map y).prod)).val.val * pm ((w.map y).prod) ∧
          (w.map y).prod ∈ W₀ := by
        induction w with
        | nil =>
          refine ⟨?_, W₀.one_mem⟩
          simp only [List.map_nil, List.prod_nil, hρ_one, one_mul]
          exact (pmMat_one τ).symm
        | cons i ws ih =>
          rcases ih with ⟨ih_eq, ih_mem⟩
          refine ⟨?_, W₀.mul_mem (hy₀ i) ih_mem⟩
          simp only [List.map_cons, List.prod_cons]
          rw [ih_eq]
          change ((ρ (y i)).val.val * pmMat τ (y i)) *
              ((ρ ((ws.map y).prod)).val.val * pmMat τ ((ws.map y).prod)) =
            (ρ (y i * (ws.map y).prod)).val.val * pmMat τ (y i * (ws.map y).prod)
          rw [cy (y i) (hy₀ i) ((ws.map y).prod) ih_mem, pmMat_mul]
          calc ((ρ (y i)).val.val * pmMat τ (y i)) *
                  ((ρ ((ws.map y).prod)).val.val * pmMat τ ((ws.map y).prod))
              = (ρ (y i)).val.val * (pmMat τ (y i) * (ρ ((ws.map y).prod)).val.val) *
                  pmMat τ ((ws.map y).prod) := by simp only [mul_assoc]
            _ = (ρ (y i)).val.val * (actMat τ (y i) (ρ ((ws.map y).prod)).val.val *
                  pmMat τ (y i)) * pmMat τ ((ws.map y).prod) := by rw [← actMat_mul_pm]
            _ = (ρ (y i)).val.val * act (y i) (ρ ((ws.map y).prod)).val.val *
                  (pmMat τ (y i) * pmMat τ ((ws.map y).prod)) := by simp only [act, actMat, mul_assoc]; rfl
      exact congrArg Matrix.trace hword.1
    · intro i v hfr f₀ hf₀
      haveI : CharZero k := ⟨fun a b hab => Nat.cast_injective (R:=Padic l)
        ((algebraMap (Padic l) k).injective (by simpa using hab))⟩
      let P₀ := TJ.perm k τ
      have ac (g : Γ) (x : M k) : act g x = TwW.cj (P₀ g) x := (TJ.permAct τ g x).symm
      have lc' : TwW.Closed L := TwW.closedL fun x hx => lm.2.1 x fun f hf => hx f hf
      have lr : TwW.Red L := fun N h z => lm.2.2.1 N h fun v hv => TJ.nilpow (z ⟨v,hv⟩)
      let H₀ := P₀.range ⊔ L
      have nc : P₀.range ≤ Subgroup.normalizer (L : Set (M k)ˣ) := by
        apply TwW.perNormal τ
        intro g x hx
        obtain ⟨y,hy,h⟩ := (equiv g).2.2.1 x hx
        exact ⟨y,hy,h.trans (ac _ _)⟩
      haveI : Finite P₀.range := TwW.perFin τ
      have le : L ≤ H₀ := le_sup_right
      have no : (L.subgroupOf H₀).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer nc
      have fi' : (L.subgroupOf H₀).FiniteIndex := TwW.fi nc
      have ctx : ByW.Context H₀ L :=
        ⟨lc',TwW.closedH nc lc',TwW.redH lc' le no fi' lr,le,no,fi'⟩
      let g := y i
      let Q : H₀ := ⟨P₀ g,(le_sup_left : P₀.range ≤ H₀) ⟨g,rfl⟩⟩
      have ss : Module.End.IsSemisimple ((t v).val.val * (P₀ g).val).toLin' := by
        rw [show (P₀ g).val = perm g from TJ.perm_eq k τ g]
        apply (TJ.properties k Γ n τ g (t v).val).1.mp
        rw [ht]
        exact TwW.diagonal τ g _
      refine regularOfJordan ctx Q (ρ g) (t v) ss ?_ f₀ ?_
      · apply (TwW.twistHas L (P₀ g) _ _).mp
        obtain ⟨a,b,_,hb,hc,hx⟩ := localJ v g hfr
        refine ⟨a,b,?_⟩
        dsimp only
        rw [ht, ← ac, ← ac]
        exact ⟨hb,hc,hx⟩
      · change ByW.reg (fun _ => P₀ g) f₀
        rw [ByW.changeAct]
        exact ⟨hf₀.1, fun a x y h => hf₀.2 a x y (fun j => by rw [ac]; exact h j)⟩

theorem bothOfInterpolation (a : DeskCurrent1) (hi : Interpolation) (r : DeskRootedTask) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothFromPublished a (windowsOfInterpolation hi) r

#print axioms windowsOfInterpolation
#print axioms bothOfInterpolation
end LiuGlobalTransfer
