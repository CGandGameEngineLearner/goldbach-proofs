import Mathlib
import Conjectures.LanglandsBridges.V4FunCyclicSphericalFactorRelations
open scoped TensorProduct
set_option maxHeartbeats 2300000 in
private theorem teq {X Y J : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (x : J → X) (y : J → Y)
    (a : Submodule.span ℂ (Set.range x) = ⊤)
    (b : Submodule.span ℂ (Set.range y) = ⊤)
    (k : ∀ (n : ℕ) (j : Fin n → J) (d : Fin n → ℂ),
       (∑ i,d i • x (j i)) = 0 ↔ (∑ i,d i • y (j i)) = 0) :
    ∃ e : X ≃ₗ[ℂ] Y, ∀ j, e (x j) = y j := by
  classical
  let p := Finsupp.linearCombination ℂ x
  let q := Finsupp.linearCombination ℂ y
  have h : LinearMap.ker p = LinearMap.ker q := by
    ext d
    simp only [LinearMap.mem_ker,p,q,Finsupp.linearCombination_apply,Finsupp.sum]
    let e := Fintype.equivFin (↥d.support)
    have t := k _ (fun i => (e.symm i).val) (fun i => d (e.symm i).val)
    rw [← Equiv.sum_comp e (fun i => d (e.symm i).val • x (e.symm i).val),
        ← Equiv.sum_comp e (fun i => d (e.symm i).val • y (e.symm i).val)] at t
    rw [Finset.sum_subtype d.support (fun _ => Iff.rfl) (fun i => d i • x i), Finset.sum_subtype d.support (fun _ => Iff.rfl) (fun i => d i • y i)]
    simpa only [e.symm_apply_apply] using t
  let m := p.quotKerEquivOfSurjective (LinearMap.range_eq_top.mp ((Finsupp.range_linearCombination (v:=x) ℂ).trans a))
  let r := q.quotKerEquivOfSurjective (LinearMap.range_eq_top.mp ((Finsupp.range_linearCombination (v:=y) ℂ).trans b))
  let l := Submodule.quotEquivOfEq _ _ h
  refine ⟨m.symm.trans (l.trans r),?_⟩
  intro j
  have h1 : m (Submodule.Quotient.mk (Finsupp.single j 1)) = x j := by
    change p (Finsupp.single j 1) = _
    simp [p]
  rw [← h1,LinearEquiv.trans_apply,m.symm_apply_apply]
  change q (Finsupp.single j 1) = _
  simp [q]
private theorem spdual {W : Type} [AddCommGroup W] [Module ℂ W]
    (X Y : Submodule ℂ W)
    (n : ℕ) (u : Fin n → X) (v : Fin n → Y) (d : Fin n → ℂ)
    :
    (∑ j, d j • (TensorProduct.tmul ℂ (u j) (v j))) = 0 ↔ ∀ l : W →ₗ[ℂ] ℂ, (∑ j, (d j * l (u j).val) • (v j).val) = 0 := by
  classical
  constructor
  · intro h l
    let p := (TensorProduct.lift ((LinearMap.lsmul ℂ W).comp (l.comp X.subtype) |>.compl₂ Y.subtype))
    have hh := congrArg p h
    simp only [map_sum,map_smul,map_zero] at hh
    simpa [p,mul_smul] using hh
  intro h
  let b := Module.Free.chooseBasis ℂ (↥X)
  let S := Finset.univ.biUnion (fun j => (b.repr (u j)).support)
  have eq (j) : (TensorProduct.tmul ℂ (u j) (v j)) = ∑ i ∈ S, b.repr (u j) i • (TensorProduct.tmul ℂ (b i) (v j)) := by
    have hx : ∑ i ∈ S, b.repr (u j) i • b i = u j := by
      apply b.ext_elem
      intro i
      by_cases h' : i ∈ S
      · simp [Finsupp.finsetSum_apply,h',Finsupp.single_apply]
      have hi : b.repr (u j) i = 0 := by
        by_contra hn
        exact h' (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finsupp.mem_support_iff.mpr hn⟩)
      simp [Finsupp.finsetSum_apply,h',Finsupp.single_apply,hi]
    conv => lhs;rw [← hx,TensorProduct.sum_tmul]
    simp only [← TensorProduct.smul_tmul']
  simp_rw [eq,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨l,hl⟩ := LinearMap.exists_extend (b.coord i)
  have hv : ∑ j, (d j * b.repr (u j) i) • v j = (0 : Y) := by
    apply Y.subtype_injective
    have he (x : X) : l x.val = b.repr x i := LinearMap.congr_fun hl x
    simpa only [map_sum,map_smul,map_zero,Submodule.subtype_apply,he] using h l
  rw [← show (TensorProduct.tmul ℂ (b i) (0 : Y)) = 0 by simp,← hv, TensorProduct.tmul_sum]
  simp [TensorProduct.tmul_smul]

private theorem fmem {W J : Type} [AddCommGroup W] [Module ℂ W]
    {V : Submodule ℂ W} (f : J → ↥V) (x : V) :
    x ∈ Submodule.span ℂ (Set.range f) ↔
    x.val ∈ Submodule.span ℂ (Set.range fun j => (f j).val) := by
  have h := Submodule.map_span (R:=ℂ) V.subtype (Set.range f)
  rw [←Set.range_comp] at h
  change _ ↔ x.val ∈ Submodule.span ℂ (Set.range (V.subtype ∘ f))
  rw [←h]
  exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,e⟩ => (show y = x from Subtype.ext e) ▸ hy⟩
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4FunIntrinsicAutomorphicTensorFactor : (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set I),
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let loc := fun (i : I) (g : G i) => RestrictedProduct.mulSingle K i g
    let tr := fun (g : A) (f : A → ℂ) (x : A) => f (x*g)
    let full := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let part := fun (i : I) f => Submodule.span ℂ (Set.range fun a : G i => tr (loc i a) f)
    let rest := fun (i : I) f => Submodule.span ℂ (Set.range fun a : {a : A // a i = 1} => tr a.val f)
    let fixed := fun (i : I) f => ∀ k ∈ K i, tr (loc i k) f = f
    let reps := fun (i : I) (h : G i) (n : ℕ) (g : Fin n → G i) =>
      (∀ a, a ∈ DoubleCoset.doubleCoset h (K i) (K i) ↔ ∃ j, (g j)⁻¹ * a ∈ K i) ∧
      ∀ j k, (g j)⁻¹ * g k ∈ K i → j = k
    ∀ (f : A → ℂ) (c : ∀ i, G i → ℂ),
    (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
    f ≠ 0 → (∀ y ∈ full f, IsLocallyConstant (fun g => tr g y) ∧ (y ≠ 0 → full y = full f)) →
    (∀ i ∈ U, fixed i f) →
    (∀ i ∈ U, ∀ h : G i, ∃ (n : ℕ) (g : Fin n → G i),
      reps i h n g ∧ (∑ j, tr (loc i (g j)) f) = c i h • f) →
    (∀ a : A, (∀ i ∈ U, a i ∈ K i) → (∀ i ∉ U, a i = 1) → tr a f = f) ∧
    ∀ i ∈ U,
      (∀ y ∈ part i f, y ≠ 0 → part i y = part i f) ∧
      (∀ y ∈ rest i f, y ≠ 0 → rest i y = rest i f) ∧
      (∀ y ∈ part i f, fixed i y ↔ ∃ z : ℂ, y = z • f) ∧
      (∀ y, y ∈ rest i f ↔ (y ∈ full f ∧ fixed i y)) ∧
      (∀ h n g, reps i h n g → ∀ y ∈ full f, fixed i y →
        (∑ j, tr (loc i (g j)) y) = c i h • y) ∧
      ∃ e : TensorProduct ℂ ↥(part i f) ↥(rest i f) ≃ₗ[ℂ] ↥(full f),
        ∀ (g : G i) (b : A), b i = 1 → ∀ (x : part i f) (y : rest i f),
          x.val = tr (loc i g) f → y.val = tr b f →
          (e (TensorProduct.tmul ℂ x y)).val = tr (loc i g * b) f) := by
  classical
  intro I G _ _ _ _ K U A loc tr full part rest fixed reps f c hk nf cyc hfix eig
  let V := full f
  have tid (z : A → ℂ) : tr 1 z = z := by ext; simp [tr]
  have tm (a b : A) (z) : tr a (tr b z) = tr (a*b) z := by ext; simp [tr,mul_assoc]
  have stab (a : A) (z : A → ℂ) (hz : z ∈ V) : tr a z ∈ V := by
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨b,rfl⟩ := hz;rw [tm];exact Submodule.subset_span ⟨_,rfl⟩
    | zero => exact V.zero_mem
    | add _ _ _ _ h k => exact V.add_mem h k
    | smul r _ _ h => exact V.smul_mem r h
  let τ : Representation ℂ A ↥V := {
    toFun := fun a => { toFun := fun z => ⟨tr a z.val,stab a z.val z.property⟩
                        map_add' := fun _ _ => rfl
                        map_smul' := fun _ _ => rfl }
    map_one' := LinearMap.ext fun z => Subtype.ext (tid z.val)
    map_mul' := fun a b => LinearMap.ext fun z => Subtype.ext (tm a b z.val).symm }
  let y : V := ⟨f,Submodule.subset_span ⟨1,tid f⟩⟩
  have ny : y ≠ 0 := fun h => nf (congrArg Subtype.val h)
  have locc (w : V) : IsLocallyConstant (fun a => τ a w) := by
    let r : (A → ℂ) → ↥V := fun z => if h : z ∈ V then ⟨z,h⟩ else y
    have e : (fun a => τ a w) = r ∘ (fun a => tr a w.val) := by
      funext a; simp [r,stab a w.val w.property];rfl
    rw [e]; exact (cyc w.val w.property).1.comp r
  have irr (w : V) (nw : w ≠ 0) : CF.span τ w = ⊤ := by
    apply top_unique
    intro z _
    apply (fmem (fun a => τ a w) z).mpr
    change z.val ∈ full w.val
    rw [(cyc _ w.property).2 (fun e => nw (Subtype.ext e))]
    exact z.property
  let good := fun a : A => (∀ i ∈ U, a i ∈ K i) ∧ (∀ i ∉ U, a i = 1)
  have fy (i) (hi : i ∈ U) (k) (h : k ∈ K i) : τ (loc i k) y = y := Subtype.ext (hfix i hi k h)
  haveI : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨fun i => (hk i).1⟩
  let m : (∀ i, K i) → A := RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have mc : Continuous m := RestrictedProduct.isEmbedding_structureMap.continuous
  have ss (i) (k : G i) : loc i k i = k := RestrictedProduct.mulSingle_eq_same _ _ _
  have sn (i) (k : G i) (j) (h : j ≠ i) : loc i k j = 1 := RestrictedProduct.mulSingle_eq_of_ne _ _ h
  have yg (a : A) (ha : good a) : τ a y = y := by
    have h := ((locc y).comp_continuous mc).eventually_eq 1
    change {u : (∀ i, K i) | τ (m u) y = τ (m 1) y} ∈ nhds (1 : ∀ i, K i) at h
    rw [show m 1 = 1 from rfl,map_one,nhds_pi] at h
    obtain ⟨D,t,ht,sub⟩ := Filter.mem_pi'.mp h
    have aux (S : Finset I) (b : A) (hb : good b) (hr : ∀ i ∈ D, i ∉ S → b i = 1) : τ b y = y := by
      induction S using Finset.induction_on generalizing b with
      | empty =>
        have u i : b i ∈ K i := by
          by_cases h : i ∈ U
          · exact hb.1 i h
          rw [hb.2 i h];exact (K i).one_mem
        apply sub (a := fun i => ⟨_,u i⟩)
        intro i hi
        have e : (⟨_,u i⟩ : K i) = 1 := Subtype.ext (hr i hi (by simp))
        change (⟨_,u i⟩ : K i) ∈ t i
        rw [e]
        exact mem_of_mem_nhds (ht i)
      | @insert i S _ ih =>
        let d := loc i (b i)
        have e : τ d y = y := by
          by_cases h : i ∈ U
          · exact fy i h _ (hb.1 i h)
          have de : d = 1 := by unfold d loc; rw [hb.2 i h,RestrictedProduct.mulSingle_one]
          rw [de,map_one];rfl
        have di : (b*d⁻¹) i = 1 := by change b i*(loc i (b i) i)⁻¹=1;rw [ss,mul_inv_cancel]
        have dj j (ne : j ≠ i) : (b*d⁻¹) j = b j := by
          change b j*(loc i (b i) j)⁻¹ = _
          rw [sn i _ j ne,inv_one,mul_one]
        have he : τ (b*d⁻¹) y = y := by
          apply ih
          · constructor
            · intro j hj
              by_cases h : j = i
              · subst j; rw [di];exact (K i).one_mem
              rw [dj _ h];exact hb.1 j hj
            intro j hj
            by_cases h : j = i
            · subst j; exact di
            rw [dj _ h];exact hb.2 j hj
          intro j hj hs
          by_cases h : j = i
          · subst j; exact di
          rw [dj _ h,hr j hj (by simp [h,hs])]
        calc
          _ = τ (b*d⁻¹*d) y := by simp
          _ = y := by rw [map_mul,Module.End.mul_apply,e,he]
    exact aux D a ha fun _ h hn => False.elim (hn h)
  refine ⟨fun a ha hb => congrArg Subtype.val (yg a ⟨ha,hb⟩),?_⟩
  intro i hi
  let T := {a : A // a i = 1}
  let ρ : Representation ℂ (G i) ↥V := τ.comp (RestrictedProduct.mulSingleMonoidHom K i)
  let C (a : A) : T := ⟨a * (loc i (a i))⁻¹,by change a i * (loc i (a i) i)⁻¹ = 1;rw [ss,mul_inv_cancel]⟩
  have co (b : T) (g : G i) (w : V) : ρ g (τ b.val w) = τ b.val (ρ g w) := by
    have e : b.val * loc i g = loc i g * b.val := by
      apply RestrictedProduct.ext
      intro j
      change b.val j * loc i g j = loc i g j * b.val j
      by_cases e : j = i
      · subst j;rw [b.property,one_mul,mul_one]
      rw [sn i _ j e,mul_one,one_mul]
    change τ (loc i g) (τ b.val w) = τ b.val (τ (loc i g) w)
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,e]
  have dec (a : A) (w : V) : τ a w = τ (C a).val (ρ (a i) w) := by
    change τ a w = τ (C a).val (τ (loc i (a i)) w)
    rw [← Module.End.mul_apply,← map_mul]
    simp [C]
  obtain ⟨p,pf,pk,pc,pl⟩ := CF.avg (K i) ρ (hk i).2 (CF.smooth I G K ↥V τ locc i)
  have py := pf y (fy i hi)
  have rel (h) : ∃ n g, reps i h n g ∧ (∑ j,ρ (g j) y) = c i h • y := by
    obtain ⟨n,g,hg,he⟩ := eig i hi h
    refine ⟨n,g,hg,V.subtype_injective ?_⟩
    rw [map_sum,map_smul];exact he
  obtain ⟨hv,hall⟩ := CF.double (K i) ρ y (c i) p (fy i hi) py pk rel
  have pc' (b : T) := pc (τ b.val) (fun k _ w => (co b k w).symm)
  obtain ⟨det,ir,sc,sp⟩ := CF.localCore τ ρ y p ny irr py
    (fun a => ⟨τ (C a).val,a i,co (C a),pc' (C a),dec a⟩) hv pl
  have R (x : V) (nx : x ≠ 0) (fx : fixed i x.val) (z : A → ℂ) :
      z ∈ rest i x.val ↔ z ∈ V ∧ fixed i z := by
    have fx' (k) (h : k ∈ K i) : ρ k x = x := Subtype.ext (fx _ h)
    constructor
    · intro hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨b,rfl⟩ := hz
        refine ⟨(τ b.val x).property,fun k h => ?_⟩
        exact congrArg Subtype.val ((co b k x).trans (congrArg (τ b.val) (fx' k h)))
      | zero => exact ⟨V.zero_mem,fun _ _ => rfl⟩
      | add a b _ _ ha hb =>
        refine ⟨V.add_mem ha.1 hb.1,fun k h => ?_⟩
        exact congrArg₂ (· + ·) (ha.2 k h) (hb.2 k h)
      | smul r a _ ha => exact ⟨V.smul_mem _ ha.1,fun k h => congrArg (r • ·) (ha.2 k h)⟩
    rintro ⟨hz,fz⟩
    have pe := pf x fx'
    have hrel (h) : ∃ n g, reps i h n g ∧ (∑ j,ρ (g j) x) = c i h • x := by
      obtain ⟨n,g,hg,he⟩ := rel h
      exact ⟨n,g,hg,sp n g _ he x pe⟩
    have ph := (CF.double (K i) ρ x (c i) p fx' pe pk hrel).1
    have aux (w : V) (hw : w ∈ CF.span τ x) : (p w).val ∈ rest i x.val := by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨a,rfl⟩ := hw
        obtain ⟨r,hr⟩ := ph (a i)
        change (p (τ a x)).val ∈ rest i x.val
        rw [dec,pc',hr,map_smul]
        exact (rest i x.val).smul_mem r (Submodule.subset_span ⟨C a,rfl⟩)
      | zero => rw [map_zero];exact (rest i x.val).zero_mem
      | add _ _ _ _ h l => rw [map_add];exact (rest i x.val).add_mem h l
      | smul r _ _ h => rw [map_smul];exact (rest i x.val).smul_mem r h
    let w : V := ⟨z,hz⟩
    have q := aux w (by rw [irr x nx];exact Submodule.mem_top)
    rw [pf w (fun k h => Subtype.ext (fz k h))] at q
    exact q
  have F := R y ny (hfix i hi)
  have sub (z) (hz : z ∈ part i f) : z ∈ V := by
    apply (show part i f ≤ V from ?_) hz
    exact Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩;exact (ρ g y).property)
  have ic (z) (hz : z ∈ part i f) : (⟨z,sub z hz⟩ : V) ∈ CF.span ρ y :=
    (fmem (fun g => ρ g y) _).mpr hz
  refine ⟨?_,?_,?_,F,?_,?_⟩
  · intro z hz nz
    let w : V := ⟨z,sub z hz⟩
    have e := ir w (ic z hz) (fun h => nz (congrArg Subtype.val h))
    have h := congrArg (Submodule.map V.subtype) e
    unfold CF.span at h
    rw [Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp] at h
    exact h
  · intro z hz nz
    obtain ⟨u,v⟩ := (F z).mp hz
    ext t
    exact (R ⟨z,u⟩ (fun e => nz (congrArg Subtype.val e)) v t).trans (F t).symm
  · intro z hz
    constructor
    · intro h
      obtain ⟨r,hr⟩ := sc _ (ic z hz) (pf _ (fun k hk' => Subtype.ext (h k hk')))
      exact ⟨r,congrArg Subtype.val hr⟩
    rintro ⟨r,rfl⟩ k h
    exact congrArg (r • ·) (hfix i hi k h)
  · intro h n g hg z hz fz
    have ee := sp n g _ (hall h n g hg) ⟨z,hz⟩ (pf _ (fun k h => Subtype.ext (fz k h)))
    have e := congrArg V.subtype ee
    rw [map_sum,map_smul] at e
    exact e
  let l : G i → ↥(part i f) := fun g => ⟨_,Submodule.subset_span ⟨g,rfl⟩⟩
  let r : T → ↥(rest i f) := fun b => ⟨_,Submodule.subset_span ⟨b,rfl⟩⟩
  let u (z : G i × T) := TensorProduct.tmul ℂ (l z.1) (r z.2)
  let v (z : G i × T) := τ z.2.val (ρ z.1 y)
  have gen : Submodule.span ℂ (Set.range u) = ⊤ := by
    let N := Submodule.span ℂ (Set.range u)
    have ha (a : part i f) : a ∈ Submodule.span ℂ (Set.range l) :=
      (fmem l a).mpr a.property
    have hb (b : rest i f) : b ∈ Submodule.span ℂ (Set.range r) :=
      (fmem r b).mpr b.property
    apply top_unique
    rw [←TensorProduct.span_tmul_eq_top]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,rfl⟩
    induction ha a using Submodule.span_induction with
    | mem a h =>
      obtain ⟨g,rfl⟩ := h
      induction hb b using Submodule.span_induction with
      | mem b h => obtain ⟨t,rfl⟩ := h;exact Submodule.subset_span ⟨(g,t),rfl⟩
      | zero => simp
      | add _ _ _ _ m n => rw [TensorProduct.tmul_add];exact N.add_mem m n
      | smul c _ _ m => rw [TensorProduct.tmul_smul];exact N.smul_mem c m
    | zero => simp
    | add _ _ _ _ m n => rw [TensorProduct.add_tmul];exact N.add_mem m n
    | smul c _ _ m => rw [← TensorProduct.smul_tmul'];exact N.smul_mem c m
  have gc : Submodule.span ℂ (Set.range v) = ⊤ := by
    apply top_unique
    rw [←irr y ny]
    apply Submodule.span_mono
    rintro _ ⟨a,rfl⟩
    exact ⟨(a i,C a),(dec a y).symm⟩
  have relt (n : ℕ) (j : Fin n → G i × T) (d : Fin n → ℂ) :
      (∑ i,d i • u (j i)) = 0 ↔ (∑ i,d i • v (j i)) = 0 := by
    rw [show ((∑ i,d i • u (j i)) = 0) ↔ _ from
      spdual _ _ n (fun k => l (j k).1) (fun k => r (j k).2) d]
    have t := CF.step ρ y p ny hv det (fun k => (j k).1) (fun k => τ (j k).2.val) d
      (fun k => co (j k).2) (fun k => pc' (j k).2)
    apply Iff.trans _ t.symm
    constructor
    · intro h m
      obtain ⟨a,ha⟩ := LinearMap.exists_extend m
      apply V.subtype_injective
      rw [map_sum,map_zero]
      simp_rw [map_smul,←ha]
      exact h a
    intro h m
    have e := congrArg V.subtype (h (m.comp V.subtype))
    simp only [map_sum,map_smul,map_zero] at e
    exact e
  obtain ⟨e,he⟩ := teq u v gen gc relt
  refine ⟨e,?_⟩
  intro g b hb x z hx hz
  rw [show x = l g from Subtype.ext hx,show z = r ⟨b,hb⟩ from Subtype.ext hz]
  have h := (he (g,⟨b,hb⟩)).trans (co ⟨b,hb⟩ g y).symm
  exact (congrArg Subtype.val h).trans (tm _ _ _)
