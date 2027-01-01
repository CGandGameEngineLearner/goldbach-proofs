import Mathlib
import Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume
import Conjectures.LanglandsBridges.BridgeV2SingleLevelCuspidalConstituent
open MeasureTheory

set_option maxHeartbeats 1200000 in
private theorem cuspCert {R V I : Type} [CommRing R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] [AddCommGroup V] [Module ℂ V]
    (r : R →ₐ[ℂ] Module.End ℂ V) (d : I → R)
    (h : ∀ φ : R →ₐ[ℂ] ℂ, ∃ i, φ (d i) ≠ 0) :
    ∃ S : Finset I, ∀ v : V, (∀ i ∈ S, ∃ n : ℕ, r ((d i)^n) v = 0) → v = 0 := by
  classical
  have top : Ideal.span (Set.range d) = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ hn
    letI := Ideal.Quotient.field m
    have : Module.Finite ℂ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ _
    let e : (R ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
    obtain ⟨i,hi⟩ := h (e.comp (Ideal.Quotient.mkₐ ℂ m))
    exact hi ((map_eq_zero_iff e e.injective).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span ⟨i,rfl⟩))))
  obtain ⟨b,hb⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp
    (show (1 : R) ∈ Ideal.span (Set.range d) by rw [top]; trivial)
  refine ⟨b.support,fun v hv => ?_⟩
  let J : Ideal R :=
    ⟨⟨⟨{x | r x v = 0}, by intro x y hx hy; change r (x+y) v = 0;rw [map_add,LinearMap.add_apply,show r x v = 0 from hx,show r y v = 0 from hy,add_zero]⟩, by simp⟩, by intro a x hx;change r (a*x) v = 0; rw [map_mul,Module.End.mul_apply,show r x v = 0 from hx,map_zero]⟩
  have mem : (1 : R) ∈ J.radical := by
    rw [← hb]
    exact J.radical.sum_mem fun i hi => J.radical.mul_mem_left _ (hv i hi)
  obtain ⟨n,he⟩ := mem
  change r ((1:R)^n) v = 0 at he
  simpa using he
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4CuspFiniteSphericalBoundaryCutoff : (by
  classical
  exact
    ∀ (G I P : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G] [PartialOrder P] [Finite P]
      (Δ K : Subgroup G) [DiscreteTopology Δ]
      (m : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure m]
      [MeasureTheory.Measure.IsMulRightInvariant m]
      (Y : P → Type) [∀ p, TopologicalSpace (Y p)] [∀ p, CompactSpace (Y p)]
      [∀ p, MeasurableSpace (Y p)] [∀ p, BorelSpace (Y p)]
      (μ : ∀ p, MeasureTheory.Measure (Y p)) [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)]
      (u : ∀ p, Y p → G) (B : Finset G)
      (n : I → ℕ) (a : ∀ i, Fin (n i) → G) (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ)
      (T : I → Module.End ℂ (G → ℂ))
      (R W : P → Type) [∀ p, CommRing (R p)] [∀ p, Algebra ℂ (R p)]
      [∀ p, Algebra.FiniteType ℂ (R p)] [∀ p, AddCommGroup (W p)] [∀ p, Module ℂ (W p)]
      (act : ∀ p, R p →ₐ[ℂ] Module.End ℂ (W p)) (b : ∀ p, I → R p)
      (ct : ∀ p, (G → ℂ) →ₗ[ℂ] W p),
    let tr := fun g (f : G → ℂ) x => f (x*g)
    let cyc := fun f => Submodule.span ℂ (Set.range (fun g => tr g f))
    let base := fun f : G → ℂ => (∀ δ ∈ Δ, ∀ x, f (δ*x) = f x) ∧
      ∀ k ∈ K, tr k f = f
    let small := fun x : G => ∃ δ ∈ Δ, ∃ z ∈ B, ∃ k ∈ K, x = δ*z*k
    let vanish := fun (p : P) (f : G → ℂ) => ∀ x : G,
      MeasureTheory.Integrable (fun y => f (u p y*x)) (μ p) ∧
      (∫ y, f (u p y*x) ∂(μ p)) = 0
    let lower := fun p f => ∀ q : P, q < p → ct q f = 0
    let hit := fun (f : G → ℂ) (i : I) =>
      ∃ e : ℕ, 0 < e ∧ ((T i - c i • (1 : Module.End ℂ (G → ℂ))) ^ e) f = 0
    IsOpen (K : Set G) → IsCompact (K : Set G) → (∀ p, Continuous (u p)) →
    (∀ x, ¬ small x → ∃ p, ∀ y : Y p, ∃ δ ∈ Δ, ∃ k ∈ K, u p y*x = δ*x*k) →
    (∀ i f, T i f = ∑ j, w i j • tr (a i j) f) →
    (∀ i f, base f → base (T i f) ∧ ∀ j, T i (T j f) = T j (T i f)) →
    (∀ p f, base f → (ct p f = 0 ↔ vanish p f)) →
    (∀ p i f, base f → lower p f →
      lower p (T i f) ∧ ct p (T i f) = act p (b p i) (ct p f)) →
    (∀ p, ∀ χ : R p →ₐ[ℂ] ℂ, ∃ i, χ (b p i) ≠ c i) →
    ∃ S : Finset I, ∀ f : G → ℂ, base f → (∀ i ∈ S, hit f i) →
      (∀ p, vanish p f) ∧ (∀ x, f x ≠ 0 → small x) ∧ (∀ i, hit f i) ∧
      (f ≠ 0 → ∃ h ∈ cyc f, h ≠ 0 ∧ base h ∧ (∀ i, T i h = c i • h) ∧
        ∀ y ∈ cyc h, (∀ δ ∈ Δ, ∀ x, y (δ*x) = y x) ∧
          IsLocallyConstant (fun g => tr g y) ∧ (∀ p, vanish p y) ∧
          (y ≠ 0 → cyc y = cyc h))) := by
  classical
  intro G I P _ _ _ _ _ _ _ _ _ _ Δ K _ m _ _ Y _ _ _ _ μ _ u B n a w c T R W _ _ _ _ _ act b ct
    tr cyc base small vanish lower hit ok ck cu outside tf st cz transport exclude
  letI := Fintype.ofFinite P
  let A : Submodule ℂ (G → ℂ) :=
    ⟨⟨⟨{v | base v}, by
      intro x y hx hy
      constructor
      · intro d hd g; exact congrArg₂ (·+·) (hx.1 d hd g) (hy.1 d hd g)
      intro k hk;exact congrArg₂ (·+·) (hx.2 k hk) (hy.2 k hk)⟩, ⟨by intros;rfl,by intros;rfl⟩⟩, by
      intro r x hx
      exact ⟨fun d hd g => congrArg (r*·) (hx.1 d hd g), fun k hk => congrArg (r • ·) (hx.2 k hk)⟩⟩
  let d i := T i - c i • (1 : Module.End ℂ (G → ℂ))
  have ds i (f) (hf : f ∈ A) : d i f ∈ A := A.sub_mem (st i f hf).1 (A.smul_mem _ hf)
  choose S cert using fun p => cuspCert (act p) (fun i => b p i - algebraMap ℂ (R p) (c i))
    (by intro φ;obtain ⟨i,hi⟩ := exclude p φ;exact ⟨i,by rw [map_sub,AlgHom.commutes];exact sub_ne_zero.mpr hi⟩)
  let F := Finset.univ.biUnion S
  have supp (f) (hf : base f) (hs : ∀ i ∈ F, hit f i) :
      (∀ p, vanish p f) ∧ (∀ x, f x ≠ 0 → small x) := by
    have all (p) : ct p f = 0 := by
      induction p using WellFoundedLT.induction with
      | ind p ih =>
        apply cert p
        intro i hi
        obtain ⟨e,_,he⟩ := hs i (Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,hi⟩)
        have aux (j : ℕ) : (d i ^ j) f ∈ A ∧ lower p ((d i ^ j) f) ∧
            ct p ((d i ^ j) f) = act p ((b p i - algebraMap ℂ (R p) (c i)) ^ j) (ct p f) := by
          induction j with
          | zero => simp;exact ⟨hf,ih⟩
          | succ j hj =>
            obtain ⟨hl,he'⟩ := transport p i _ hj.1 hj.2.1
            rw [pow_succ',Module.End.mul_apply]
            refine ⟨ds i _ hj.1,?_,?_⟩
            · intro q hq
              simp [d,hl q hq,hj.2.1 q hq]
            rw [pow_succ',map_mul,Module.End.mul_apply,← hj.2.2]
            simp [d,he',AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
        exact ⟨e,by rw [←(aux e).2.2,show (d i^e) f = 0 from he,map_zero]⟩
    have hv p := (cz p f hf).mp (all p)
    refine ⟨hv,fun x hx => ?_⟩
    by_contra h
    obtain ⟨p,hp⟩ := outside x h
    have eq : (fun y => f (u p y*x)) = fun _ => f x := by
      funext y
      obtain ⟨δ,hδ,k,hk,he⟩ := hp y
      rw [he,mul_assoc,hf.1 δ hδ]
      exact congrFun (hf.2 k hk) x
    have h0 := (hv p x).2
    rw [eq] at h0
    exact hx (by simpa using h0)
  have eq (f i) : hit f i ↔ f ∈ (T i).maxGenEigenspace (c i) := by
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨fun ⟨n,_,h⟩ => ⟨n,h⟩,fun ⟨n,h⟩ => ⟨n+1,Nat.succ_pos _,by rw [pow_succ',Module.End.mul_apply,h,map_zero]⟩⟩
  let V := A ⊓ F.inf (fun i => (T i).maxGenEigenspace (c i))
  have vm (f) : f ∈ V ↔ base f ∧ ∀ i ∈ F, hit f i := by
    simp only [V,Submodule.mem_inf,Submodule.mem_finsetInf,eq];rfl
  haveI : FiniteDimensional ℂ V := by
    let l : V →ₗ[ℂ] (↥B → ℂ) := {
      toFun := fun v z => v.val z.val
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
    refine FiniteDimensional.of_injective l ((injective_iff_map_eq_zero l).mpr ?_)
    intro v hv
    have hh := (vm _).mp v.property
    apply Subtype.ext
    funext x
    by_contra hn
    obtain ⟨δ,hδ,z,hz,k,hk,rfl⟩ := (supp _ hh.1 hh.2).2 x hn
    apply hn
    rw [mul_assoc,hh.1.1 _ hδ]
    exact (congrFun (hh.1.2 k hk) z).trans (congrFun hv ⟨z,hz⟩)
  obtain ⟨D,hd⟩ := Finset.exists_inf_le fun i => ((T i).maxGenEigenspace (c i)).comap V.subtype
  refine ⟨F ∪ D,fun f hf hs => ?_⟩
  have hF i (hi : i ∈ F) := hs i (Finset.mem_union_left _ hi)
  have vf : f ∈ V := (vm f).mpr ⟨hf,hF⟩
  have hits (i) : hit f i := (eq _ _).mpr (hd i ((Submodule.mem_finsetInf (x := (⟨f,vf⟩ : V))).mpr
    (fun j hj => (eq f j).mp (hs j (Finset.mem_union_right _ hj)))))
  refine ⟨(supp f hf hF).1,(supp f hf hF).2,hits,fun nf => ?_⟩
  have shift (g v) (hv : v ∈ cyc f) : tr g v ∈ cyc f := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r,rfl⟩ := hx
      exact Submodule.subset_span ⟨g*r,by funext x;simp [tr,mul_assoc]⟩
    | zero => exact (cyc f).zero_mem
    | add _ _ _ _ ha hb => exact (cyc f).add_mem ha hb
    | smul r _ _ ha => exact (cyc f).smul_mem r ha
  have dc (i j v) (hv : v ∈ A) : d i (d j v) = d j (d i v) := by
    simp only [d,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
      smul_sub,(st i v hv).2 j,smul_comm (c i) (c j)]
    abel
  have pow (i j r v) (hv : v ∈ A) : (d i ^ (r:ℕ)) (d j v) = d j ((d i ^ r) v) := by
    induction r generalizing v with
    | zero => simp
    | succ r ih => rw [pow_succ,Module.End.mul_apply,Module.End.mul_apply,dc i j _ hv,ih _ (ds i _ hv)]
  obtain ⟨Z,hZ⟩ := Finset.exists_inf_le fun i => (LinearMap.ker (d i)).comap V.subtype
  have eig (S : Finset I) : ∃ h ∈ cyc f, h ≠ 0 ∧ base h ∧ (∀ i, hit h i) ∧ ∀ i ∈ S, d i h = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨f,Submodule.subset_span ⟨1,by funext x;simp [tr]⟩,nf,hf,hits,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨v,hv,ne,hb,ht,he⟩ := ih
      obtain ⟨r,_,hr⟩ := ht i
      have aux (m : ℕ) (h : (d i^m) v = 0) :
          ∃ y ∈ cyc f, y ≠ 0 ∧ base y ∧ (∀ j, hit y j) ∧ ∀ j ∈ insert i S, d j y = 0 := by
        clear hr
        induction m generalizing v with
        | zero => exact (ne (by simpa using h)).elim
        | succ m ih =>
          by_cases e : d i v = 0
          · exact ⟨v,hv,ne,hb,ht,fun j hj => (Finset.mem_insert.mp hj).elim (fun h => h.symm ▸ e) (he j)⟩
          have hm : d i v ∈ cyc f := by
            apply (cyc f).sub_mem _ ((cyc f).smul_mem _ hv)
            rw [tf]
            exact (cyc f).sum_mem fun j _ => (cyc f).smul_mem _ (shift _ _ hv)
          have hi (j) : hit (d i v) j := by
            obtain ⟨l,hl,he⟩ := ht j
            exact ⟨l,hl,by change (d j^l) (d i v) = 0; rw [pow j i l _ hb,show (d j^l) v = 0 from he,map_zero]⟩
          rw [pow_succ,Module.End.mul_apply] at h
          exact ih _ hm e (ds i _ hb) hi (fun j hj => by rw [dc j i _ hb,he j hj,map_zero]) h
      exact aux r hr
  obtain ⟨t,tf',tn,tb,th,te⟩ := eig Z
  have tv := (vm t).mpr ⟨tb,fun i _ => th i⟩
  have eigen (i) : T i t = c i • t := by
    have he : d i t = 0 := hZ i ((Submodule.mem_finsetInf (x := (⟨t,tv⟩ : V))).mpr te)
    exact sub_eq_zero.mp he
  have vt := (supp t tb fun i _ => th i)
  have left (y) (hy : y ∈ cyc t) (δ) (hδ : δ ∈ Δ) (x) : y (δ*x) = y x := by
    induction hy using Submodule.span_induction with
    | mem _ h => obtain ⟨g,rfl⟩ := h;simp [tr,mul_assoc,tb.1 δ hδ]
    | zero => rfl
    | add _ _ _ _ h1 h2 => exact congrArg₂ (·+·) h1 h2
    | smul r _ _ h1 => exact congrArg (r*·) h1
  have smooth (y) (hy : y ∈ cyc t) : IsLocallyConstant fun g => tr g y := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨z,rfl⟩ := h
      have op : IsOpen {h : G | (g*z)⁻¹*(h*z) ∈ K} :=
        ok.preimage (continuous_const.mul (continuous_id.mul continuous_const))
      filter_upwards [op.mem_nhds (show g ∈ {h : G | (g*z)⁻¹*(h*z) ∈ K} from by simp)] with h hh
      funext x
      simpa [tr,mul_assoc] using congrFun (tb.2 _ hh) (x*(g*z))
    | zero => exact Filter.Eventually.of_forall fun _ => rfl
    | add _ _ _ _ h1 h2 =>
      filter_upwards [h1,h2] with h hh hk
      exact congrArg₂ (·+·) hh hk
    | smul r _ _ h1 =>
      filter_upwards [h1] with h hh
      exact congrArg (r • ·) hh
  have vy (y) (hy : y ∈ cyc t) (p) : vanish p y := by
    intro x
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨z,rfl⟩ := h
      simpa only [tr,mul_assoc] using vt.1 p (x*z)
    | zero => exact ⟨integrable_zero _ _ _,by simp⟩
    | add _ _ _ _ h1 h2 =>
      exact ⟨h1.1.add h2.1, (integral_add h1.1 h2.1).trans (by rw [h1.2,h2.2,add_zero])⟩
    | smul r y _ h1 =>
      exact ⟨h1.1.const_mul r, (integral_const_mul r _).trans (by rw [h1.2,mul_zero])⟩
  let X := G ⧸ Δ
  letI : MeasurableSpace (G ⧸ Δ) := borel _
  haveI : BorelSpace (G ⧸ Δ) := ⟨rfl⟩
  let p := fun x : G => (↑(x⁻¹) : G ⧸ Δ)
  haveI : IsClosed (Δ : Set G) := Subgroup.isClosed_of_discrete
  obtain ⟨qp,eqp,rt,ν,fin,pos,mp,_,_⟩ :=
    Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume G Δ m
  choose s hs using (show Function.Surjective p from qp.surjective)
  let E (v : ↥(cyc t)) (z : G ⧸ Δ) := v.val (s z)
  have ev (v : ↥(cyc t)) (g) : E v (p g) = v.val g := by
    have hh := (eqp (s (p g)) g).mp (hs (p g))
    simpa [E] using left _ v.property _ hh g
  have ec (v : ↥(cyc t)) : Continuous (E v) := by
    apply qp.continuous_iff.mpr
    have e : (E v ∘ p) = (fun g => tr g v.val 1) := by funext x; simp [ev,tr]
    rw [e]
    exact ((smooth _ v.property).comp (fun f => f 1)).continuous
  have cp (v) (hv : v ∈ cyc t) : ∃ C : Set (G ⧸ Δ), IsCompact C ∧
      ∀ x, v x ≠ 0 → p x ∈ C := by
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨g,rfl⟩ := h
      let D := ⋃ z ∈ B, (fun k => p (z*k*g⁻¹)) '' (K : Set G)
      refine ⟨D,B.finite_toSet.isCompact_biUnion fun z _ => ck.image
        (qp.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)),?_⟩
      intro x hx
      obtain ⟨δ,hδ,z,hz,k,hk,e⟩ := vt.2 (x*g) hx
      refine Set.mem_iUnion₂.mpr ⟨z,hz,k,hk,(eqp x _ |>.mpr ?_).symm⟩
      have h : x = δ*(z*k*g⁻¹) := by rw [← mul_assoc,← mul_assoc,←e,mul_inv_cancel_right]
      rw [h,mul_inv_cancel_right];exact hδ
    | zero => exact ⟨∅,isCompact_empty,fun x h => (h rfl).elim⟩
    | add a b _ _ ha hb =>
      obtain ⟨C,hC,hc⟩ := ha
      obtain ⟨D,hD,hd⟩ := hb
      refine ⟨C ∪ D,hC.union hD,fun x hx => ?_⟩
      by_cases h : a x = 0
      · exact Or.inr (hd _ (by simpa [h] using hx))
      exact Or.inl (hc _ h)
    | smul r a _ ha =>
      obtain ⟨C,hC,hc⟩ := ha
      exact ⟨C,hC,fun x hx => hc x (by intro h;apply hx;simp [h])⟩
  let U := cyc t
  let pair := fun (v w : U) (z : G ⧸ Δ) => (starRingEnd ℂ) (E v z) * E w z
  have cont v w : Continuous (pair v w) := (ec v).star.mul (ec w)
  have integ v w : Integrable (pair v w) ν := by
    obtain ⟨C,hC,hs'⟩ := cp _ w.property
    apply (cont v w).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hC
    intro z hz
    rw [←hs z]
    exact hs' _ (right_ne_zero_of_mul hz)
  let Q : U →ₛₗ[starRingEnd ℂ] Module.Dual ℂ U :=
    { toFun := fun v => {
        toFun := fun w => ∫ z, pair v w z ∂ν
        map_add' := by
          intro x y
          rw [← integral_add (integ v x) (integ v y)]
          simp [pair,E,mul_add]
        map_smul' := by intro a x; simp [pair,E,mul_left_comm,integral_const_mul] }
      map_add' := by
        intro x y
        ext w
        change (∫ z, pair (x+y) w z ∂ν) = (∫ z, pair x w z ∂ν) + ∫ z, pair y w z ∂ν
        rw [← integral_add (integ x w) (integ y w)]
        simp [pair,E,add_mul]
      map_smul' := by
        intro a x
        ext w
        change (∫ z, pair (a • x) w z ∂ν) = (starRingEnd ℂ) a * ∫ z, pair x w z ∂ν
        rw [← integral_const_mul]
        simp [pair,E,mul_assoc] }
  have qp' (v : U) (hv : v ≠ 0) : 0 < (Q v v).re := by
    obtain ⟨g,hg⟩ := Function.ne_iff.mp (show v.val ≠ 0 from fun h => hv (Subtype.ext h))
    change 0 < RCLike.re (∫ z, pair v v z ∂ν)
    rw [← integral_re (integ v v)]
    apply integral_pos_of_integrable_nonneg_nonzero (x := p g) (Complex.continuous_re.comp (cont v v)) (integ v v).re
    · intro z
      simp [pair]; exact Complex.normSq_nonneg _
    simp [pair,ev];exact (Complex.normSq_pos.mpr (show v.val g ≠ 0 from hg)).ne'
  have qh (v w : U) : Q v w = star (Q w v) := by
    change (∫ z, pair v w z ∂ν) = (starRingEnd ℂ) (∫ z, pair w v z ∂ν)
    rw [←integral_conj]
    simp [pair,mul_comm]
  have qi (g : G) (x y v w : U) (hv : v.val = tr g x.val) (hw : w.val = tr g y.val) :
      Q v w = Q x y := by
    have h := integral_map (mp g).measurable.aemeasurable ((cont x y).aestronglyMeasurable
      (μ := ν.map (fun z : G ⧸ Δ => g⁻¹ • z)))
    rw [(mp g).map_eq] at h
    change (∫ z, pair v w z ∂ν) = ∫ z, pair x y z ∂ν
    rw [h]
    apply integral_congr_ae
    filter_upwards with z
    obtain ⟨a,rfl⟩ := qp.surjective z
    simp only [pair,rt];change (starRingEnd ℂ) (E v (p a)) * E w (p a) = (starRingEnd ℂ) (E x (p (a*g))) * E y (p (a*g));rw [ev,ev,ev,ev,hv,hw]
  have bound : ∃ B' : Finset G, ∀ y ∈ cyc t, (∀ k ∈ K, tr k y = y) → ∀ x, y x ≠ 0 →
      ∃ δ ∈ Δ, ∃ z ∈ B', ∃ k ∈ K, x = δ*z*k := by
    refine ⟨B,fun y hy fy x hx => ?_⟩
    by_contra h
    obtain ⟨p,hp⟩ := outside x h
    have eq' : (fun z => y (u p z*x)) = fun _ => y x := by
      funext z
      obtain ⟨δ,hδ,k,hk,he⟩ := hp z
      rw [he,mul_assoc,left y hy _ hδ]
      exact congrFun (fy k hk) x
    have hh := (vy y hy p x).2
    rw [eq'] at hh
    exact hx (by simpa using hh)
  obtain ⟨h,ω,nh,fh,le,_,irr,_,_,test⟩ :=
    Conjectures.LanglandsBridges.BridgeV2SingleLevelCuspidalConstituent
       G Δ K t Q tn ok ck tb.2 tb.1 bound qp' qh qi
  have hh : h ∈ cyc t := le (Submodule.subset_span ⟨1,by funext x; simp [tr]⟩)
  have sub : cyc t ≤ cyc f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact shift g t tf'
  refine ⟨h,sub hh,nh,⟨left h hh,fh⟩,fun i => ?_,fun y hy =>
    ⟨left y (le hy),smooth y (le hy),vy y (le hy),irr y hy⟩⟩
  have he (v : G → ℂ) (x : G) : T i v x = ∑ j, w i j * v (x*a i j) := by
    rw [tf];simp [Finset.sum_apply,tr]
  funext x
  rw [he]
  exact test (n i) (a i) (w i) (c i) (fun u => by rw [← he, eigen];rfl) x
