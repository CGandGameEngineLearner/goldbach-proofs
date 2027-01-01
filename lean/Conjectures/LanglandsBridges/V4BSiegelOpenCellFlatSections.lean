import Mathlib

open MeasureTheory Topology
set_option maxHeartbeats 3500000 in

theorem Conjectures.LanglandsBridges.V4BSiegelOpenCellFlatSections : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [AddCommGroup V] [Module ℂ V] (P N : Subgroup G) (w : G) (Ω : Subgroup N)
      (m : ℕ) (d : P →* Multiplicative (Fin m → ℤ)) (ρ : Representation ℂ P V)
      (ψ : N →* ℂˣ) (W : Module.Dual ℂ V),
    let cell := fun z : P × N => z.1.val * w * z.2.val
    let twist := fun (t : Fin m → ℂˣ) (a : Fin m → ℤ) =>
      ((∏ i, t i ^ a i : ℂˣ) : ℂ)
    IsClosed (P : Set G) → Topology.IsOpenEmbedding cell →
    (∀ O : Set G, IsOpen O → 1 ∈ O → ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ O) →
    IsCompact (Ω : Set N) → IsOpen (Ω : Set N) →
    IsLocallyConstant d → (∀ v, IsLocallyConstant (fun p => ρ p v)) →
    IsLocallyConstant ψ → W ≠ 0 →
    ∀ [MeasurableSpace N] [BorelSpace N] (μ : MeasureTheory.Measure N),
    let vol := (μ (Ω : Set N)).toReal
    0 < vol →
    ∃ (v : V) (K : Subgroup G) (f : (Fin m → ℂˣ) → G → V),
      W v = 1 ∧ IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
      (∀ t g k, k ∈ K → f t (g*k) = f t g) ∧
      (∀ t (p : P) g, f t (p.val*g) = twist t (d p).toAdd • ρ p (f t g)) ∧
      (∀ t, Function.support (f t) = {g : G | ∃ p : P, ∃ y ∈ Ω, cell (p,y) = g}) ∧
      (∀ t (y : N), f t (w*y.val) = if y ∈ Ω then ((ψ y : ℂ) / vol) • v else 0) ∧
      (∀ t, MeasureTheory.Integrable (fun y : N => W (f t (w*y.val)) * ((ψ y)⁻¹ : ℂˣ).val) μ ∧
        (∫ y : N, W (f t (w*y.val)) * ((ψ y)⁻¹ : ℂˣ).val ∂μ) = 1) ∧
      ∀ C : Set G, IsCompact C → ∃ (S : Finset (Fin m → ℤ)) (a : (Fin m → ℤ) → G → V),
        (∀ b, ∀ g k, k ∈ K → a b (g*k) = a b g) ∧
        ∀ t, ∀ g ∈ C, f t g = ∑ b ∈ S, twist t b • a b g) := by
  classical
  intro G V _ _ _ _ _ _ P N w Ω m d ρ ψ W cell twist cp ce base cΩ oΩ cd cr cs wn _ _ μ vol pos
  obtain ⟨z,nz⟩ : ∃ z, W z ≠ 0 := by
    by_contra! h
    exact wn (LinearMap.ext h)
  let v := (W z)⁻¹ • z
  have wv : W v = 1 := by simp [v,nz]
  have nv : v ≠ 0 := by intro h;rw [h,map_zero] at wv;exact zero_ne_one wv
  have vp : (vol : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  let R : Set P := {p | d p = 1} ∩ {p | ρ p v = v}
  let B (c : ℂˣ) := cell '' (R ×ˢ ((Ω : Set N) ∩ {y | ψ y = c}))
  have bo c : IsOpen (B c) := ce.isOpenMap _ (((cd.isOpen_fiber 1).inter
    ((cr v).isOpen_fiber v)).prod (oΩ.inter (cs.isOpen_fiber c)))
  let L : N × G → G := fun q => w * q.1.val * q.2
  have cl : Continuous L := by unfold L;fun_prop
  let T := ⋃ c, {q : N × G | ψ q.1 = c} ∩ L ⁻¹' B c
  have ot : IsOpen T := isOpen_iUnion fun c =>
    ((cs.isOpen_fiber c).preimage continuous_fst).inter ((bo c).preimage cl)
  have sub : (Ω : Set N) ×ˢ ({1} : Set G) ⊆ T := by
    rintro ⟨y,k⟩ ⟨hy,hk⟩
    change k = 1 at hk
    subst k
    exact Set.mem_iUnion.mpr ⟨ψ y,rfl,(1,y),⟨⟨map_one _,by simp⟩,hy,rfl⟩,by simp [cell,L]⟩
  obtain ⟨_,D,_,oD,x,y,td⟩ := generalized_tube_lemma cΩ isCompact_singleton ot sub
  obtain ⟨K,ko,kc,kd⟩ := base D oD (y rfl)
  let e : P × ↥Ω → G := fun q => cell (q.1,q.2.val)
  have ei : Function.Injective e := by
    intro a b h
    have he := ce.injective (show cell (a.1,a.2.val) = cell (b.1,b.2.val) from h)
    exact Prod.ext (congrArg (fun q : P × N => q.1) he) (Subtype.ext (congrArg (fun q : P × N => q.2) he))
  let H := Function.extend e (fun q => ((d q.1).toAdd, ((ψ q.2.val : ℂ) / vol) • ρ q.1 v))
    (fun _ => ((0 : Fin m → ℤ),(0 : V)))
  have he (p : P) (y : N) (hy : y ∈ Ω) :
      H (cell (p,y)) = ((d p).toAdd, ((ψ y : ℂ) / vol) • ρ p v) :=
    ei.extend_apply _ _ (p,⟨y,hy⟩)
  have ho (g : G) (h : g ∉ Set.range e) : H g = (0,0) := Function.extend_apply' _ _ _ h
  have leq (p q : P) (y : N) : p.val * cell (q,y) = cell (p*q,y) := by simp [cell,mul_assoc]
  have right (g k : G) (hg : g ∈ Set.range e) (hk : k ∈ K) :
      g*k ∈ Set.range e ∧ H (g*k) = H g := by
    obtain ⟨⟨p,⟨u,hu⟩⟩,rfl⟩ := hg
    obtain ⟨c,hc,⟨⟨q,r⟩,⟨⟨dq,rq⟩,hr,pr⟩,eq⟩⟩ :=
      Set.mem_iUnion.mp (td (show (u,k) ∈ _ from ⟨x hu,kd hk⟩))
    change cell (q,r) = w * u.val * k at eq
    change ψ u = c at hc
    change ψ r = c at pr
    change d q = 1 at dq
    change ρ q v = v at rq
    change cell (p,u) * k ∈ _ ∧ H (cell (p,u)*k) = H (cell (p,u))
    have eg : cell (p,u)*k = cell (p*q,r) := by
      rw [← leq,eq];simp [cell,mul_assoc]
    rw [eg,he _ _ hr,he _ _ hu,map_mul,dq,mul_one,map_mul,Module.End.mul_apply,rq,pr,hc]
    exact ⟨⟨(p*q,⟨r,hr⟩),rfl⟩,rfl⟩
  have inv (g k : G) (hk : k ∈ K) : H (g*k) = H g := by
    by_cases h : g ∈ Set.range e
    · exact (right g k h hk).2
    have hn : g*k ∉ Set.range e := fun hn => h (by simpa using (right _ _ hn (K.inv_mem hk)).1)
    rw [ho _ hn,ho _ h]
  let f := fun t g => twist t (H g).1 • (H g).2
  have tn (t b) : twist t b ≠ 0 := Units.ne_zero _
  have fc (t) (p : P) (y : N) (hy : y ∈ Ω) :
      f t (cell (p,y)) = twist t (d p).toAdd • (((ψ y : ℂ) / vol) • ρ p v) := by
    unfold f;rw [he _ _ hy]
  have fo (t) (g) (h : g ∉ Set.range e) : f t g = 0 := by unfold f;rw [ho _ h];simp
  have val (t) (y : N) : f t (w*y.val) = if y ∈ Ω then ((ψ y : ℂ)/vol) • v else 0 := by
    rw [show w*y.val = cell (1,y) by simp [cell]]
    split
    · rename_i h
      rw [fc _ _ _ h];simp [twist]
    rename_i h
    apply fo
    rintro ⟨⟨q,r⟩,hr⟩
    have eq := ce.injective (show cell (q,r.val) = cell (1,y) from hr)
    have ey : r.val = y := congrArg (fun a : P × N => a.2) eq
    apply h;rw [← ey];exact r.property
  refine ⟨v,K,f,wv,ko,kc,?_,?_,?_,val,?_,?_⟩
  · intro t g k hk
    unfold f;rw [inv g k hk]
  · intro t p g
    by_cases hh : g ∈ Set.range e
    · obtain ⟨⟨q,y⟩,rfl⟩ := hh
      change f t (p.val * cell (q,y.val)) = _ • ρ p (f t (cell (q,y.val)))
      have tm : twist t (d (p*q)).toAdd = twist t (d p).toAdd * twist t (d q).toAdd := by
        simp only [twist,map_mul,show (d p*d q).toAdd = (d p).toAdd + (d q).toAdd from rfl,Pi.add_apply,zpow_add,Finset.prod_mul_distrib,Units.val_mul]
      rw [leq,fc _ _ _ y.property,fc _ _ _ y.property,tm,map_mul,Module.End.mul_apply,
        map_smul (ρ p),map_smul (ρ p),mul_smul]
      <;> simp only [map_smul]
    rw [fo t g hh,map_zero,smul_zero]
    apply fo
    rintro ⟨⟨q,y⟩,eq⟩
    apply hh
    refine ⟨(p⁻¹*q,y),?_⟩
    change cell (p⁻¹*q,y.val) = g
    rw [← leq,show cell (q,y.val) = p.val*g from eq,Subgroup.coe_inv,inv_mul_cancel_left]
  · intro t
    ext g
    constructor
    · intro hf
      have he' : g ∈ Set.range e := of_not_not fun h => hf (fo t g h)
      obtain ⟨⟨p,y⟩,rfl⟩ := he'
      exact ⟨p,y.val,y.property,rfl⟩
    rintro ⟨p,y,hy,rfl⟩
    rw [Function.mem_support,fc _ _ _ hy]
    apply smul_ne_zero (tn _ _)
    apply smul_ne_zero (div_ne_zero (ψ y).ne_zero vp)
    intro h
    exact nv (by simpa using congrArg (ρ p⁻¹) h)
  · intro t
    have eq : (fun y : N => W (f t (w*y.val)) * ((ψ y)⁻¹ : ℂˣ).val) =
        (Ω : Set N).indicator (fun _ => (vol : ℂ)⁻¹) := by
      funext y
      rw [val]
      by_cases hy : y ∈ Ω
      · rw [if_pos hy,Set.indicator_of_mem hy,map_smul,wv,smul_eq_mul,mul_one,div_eq_mul_inv,
          mul_right_comm,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
      simp [hy]
    rw [eq,integrable_indicator_iff oΩ.measurableSet,integral_indicator_const _ oΩ.measurableSet]
    refine ⟨integrableOn_const (fun h => pos.ne' ((ENNReal.toReal_eq_zero_iff _).2 (Or.inr h))),?_⟩
    change vol • (vol : ℂ)⁻¹ = 1
    rw [Complex.real_smul,mul_inv_cancel₀ vp]
  intro C cC
  letI : CompactSpace C := isCompact_iff_compactSpace.mp cC
  have cloc : IsLocallyConstant (fun x : G => (H x).1) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have hm : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ K :=
      ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (ko.mem_nhds (by change x⁻¹*x ∈ K;simp)))
    filter_upwards [hm] with y hy
    simpa using congrArg Prod.fst (inv x _ hy)
  have fr := (cloc.comp_continuous (continuous_subtype_val (p := fun x => x ∈ C))).range_finite
  refine ⟨fr.toFinset,fun b g => if (H g).1 = b then (H g).2 else 0,?_,?_⟩
  · intro b g k hk;dsimp only;rw [inv g k hk]
  intro t g hg
  rw [Finset.sum_eq_single (H g).1]
  · simp [f]
  · intro b _ ne;simp [Ne.symm ne]
  intro h
  exact False.elim (h (fr.mem_toFinset.mpr ⟨⟨g,hg⟩,rfl⟩))
