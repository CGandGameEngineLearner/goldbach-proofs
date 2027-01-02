import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalAlgebra
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterPart4

/-!
Second half of local algebra and topology infrastructure:
1. `top_props_A`: `T2Space A`, `LocallyCompactSpace A`, `SecondCountableTopology A`.
2. `vanishing_nhd_mem_span_f_add_sq`: `k = 1` vanishing lemma for `fE` and `(span X)^2`.
3. `ad_det_eq_one_local`: `det(Ad(g)) = 1` over `E v` via Hilbert's Nullstellensatz.
-/

namespace V4LRU.LocalAlgebra
noncomputable section

open MvPolynomial Filter Topology
open scoped BigOperators Classical RestrictedProduct

/-- A complete `WithZero (Multiplicative ℤ)`-valued field with a countable dense subfield
is second-countable. -/
lemma secondCountable_of_dense_countable {K F : Type*} [Field K] [Field F]
    [Valued K (WithZero (Multiplicative ℤ))] [Countable F]
    (eF : F →+* K) (π : Kˣ) (hπ_v : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (hdense : ∀ x : K, ∀ n : ℤ, ∃ a : F, Valued.v (x - eF a) ≤ WithZero.exp n) :
    SecondCountableTopology K := by
  let B : Set (Set K) := Set.range fun p : F × ℕ =>
    {x : K | Valued.v (x - eF p.1) < WithZero.exp (-(p.2 : ℤ))}
  have hB_cnt : B.Countable := Set.countable_range _
  refine ⟨⟨B, hB_cnt, ?_⟩⟩
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
  · -- Basis elements are open
    rintro _ ⟨⟨a, m⟩, rfl⟩
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have h0 : {w : K | Valued.v w < WithZero.exp (-(m : ℤ))} ∈ 𝓝 (0 : K) := by
      let δ : (Valued.v (R := K)).ValueGroup₀ˣ :=
        Units.mk0 ((Valued.v (R := K)).restrict (π.val ^ m))
          ((Valuation.ne_zero_iff _).mpr (pow_ne_zero m π.ne_zero))
      have hemb : MonoidWithZeroHom.ValueGroup₀.embedding δ.val = WithZero.exp (-(m : ℤ)) := by
        rw [show δ.val = (Valued.v (R := K)).restrict (π.val ^ m) from rfl,
          Valuation.embedding_restrict, map_pow, hπ_v, ← WithZero.exp_nsmul]
        congr 1; simp [nsmul_eq_mul]
      refine Filter.mem_of_superset (Valued.mem_nhds_zero.mpr ⟨δ, Set.Subset.rfl⟩) fun w hw => ?_
      exact ((Valuation.restrict_lt_iff_lt_embedding _).mp hw).trans_eq hemb
    refine Filter.mem_of_superset
      ((continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by
        change {w : K | Valued.v w < WithZero.exp (-(m : ℤ))} ∈ 𝓝 (x - x); rw [sub_self]; exact h0))
      fun y hy => ?_
    change Valued.v (y - eF a) < WithZero.exp (-(m : ℤ))
    have : y - eF a = (y - x) + (x - eF a) := by ring
    rw [this]
    exact (Valued.v.map_add _ _).trans_lt (max_lt hy hx)
  · -- Every open neighborhood contains a basis element
    intro x U hxU hU
    obtain ⟨g0, hg0⟩ := Valued.mem_nhds_zero.mp
      ((continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by
        change U ∈ 𝓝 (0 + x); rw [zero_add]; exact hU.mem_nhds hxU))
    have hne : MonoidWithZeroHom.ValueGroup₀.embedding g0.val ≠ 0 :=
      (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (zero_lt_iff.mpr g0.ne_zero)).ne'
    cases hg : MonoidWithZeroHom.ValueGroup₀.embedding g0.val with
    | zero => exact absurd hg hne
    | coe g =>
      let m : ℕ := (-Multiplicative.toAdd g).toNat + 1
      obtain ⟨a, ha⟩ := hdense x (-((m + 1 : ℕ) : ℤ))
      have hmem_x : x ∈ {y : K | Valued.v (y - eF a) < WithZero.exp (-(m : ℤ))} :=
        ha.trans_lt (WithZero.exp_lt_exp.mpr (by dsimp [m]; omega))
      refine ⟨{y : K | Valued.v (y - eF a) < WithZero.exp (-(m : ℤ))}, ⟨(a, m), rfl⟩, hmem_x, fun y hy => ?_⟩
      have hd : Valued.v (y - x) < MonoidWithZeroHom.ValueGroup₀.embedding g0.val := by
        rw [hg, show y - x = (y - eF a) - (x - eF a) by ring]
        refine (Valued.v.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · exact hy.trans_le (WithZero.exp_le_exp.mpr (by
            change -(m : ℤ) ≤ Multiplicative.toAdd g; dsimp [m]; omega))
        · exact hmem_x.trans_le (WithZero.exp_le_exp.mpr (by
            change -(m : ℤ) ≤ Multiplicative.toAdd g; dsimp [m]; omega))
      simpa using hg0 ((Valuation.restrict_lt_iff_lt_embedding _).mpr hd)

/-- Every invertible element of a finite-dimensional `K`-subalgebra `S_K ⊆ M_n(E v)` has its
inverse in `S_K` (by Cayley-Hamilton on left multiplication!). -/
lemma inv_mem_of_subalgebra {n dFull : ℕ} {K Ev : Type} [Field K] [Field Ev]
    (ι : K →+* Ev) (eFullEv : Fin dFull → Matrix (Fin n) (Fin n) Ev)
    (he_li : ∀ c : Fin dFull → K, ∑ k, ι (c k) • eFullEv k = 0 → ∀ k, c k = 0)
    (hone : ∃ c : Fin dFull → K, (1 : Matrix (Fin n) (Fin n) Ev) = ∑ k, ι (c k) • eFullEv k)
    (hmul : ∀ k l : Fin dFull, ∃ c : Fin dFull → K,
      eFullEv k * eFullEv l = ∑ j, ι (c j) • eFullEv j)
    (g : (Matrix (Fin n) (Fin n) Ev)ˣ)
    (hg : ∃ c : Fin dFull → K, g.val = ∑ k, ι (c k) • eFullEv k) :
    ∃ c : Fin dFull → K, g.inv = ∑ k, ι (c k) • eFullEv k := by
  classical
  letI : Algebra K Ev := ι.toAlgebra
  let SK : Submodule K (Matrix (Fin n) (Fin n) Ev) := Submodule.span K (Set.range eFullEv)
  have hmem_iff : ∀ M : Matrix (Fin n) (Fin n) Ev,
      M ∈ SK ↔ ∃ c : Fin dFull → K, M = ∑ k, ι (c k) • eFullEv k := fun M => by
    constructor
    · intro hM
      refine Submodule.span_induction ?_ ⟨0, by simp⟩
        (fun x y _ _ ⟨cx, hx⟩ ⟨cy, hy⟩ => ⟨cx + cy, by
          simp [hx, hy, map_add, add_smul, Finset.sum_add_distrib]⟩)
        (fun r x _ ⟨cx, hx⟩ => ⟨fun k => r * cx k, by
          rw [hx, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          change ι r • (ι (cx k) • eFullEv k) = ι (r * cx k) • eFullEv k
          rw [smul_smul, map_mul]⟩) hM
      rintro _ ⟨k, rfl⟩
      exact ⟨Pi.single k 1, by
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact absurd (Finset.mem_univ k) h⟩
    · rintro ⟨c, rfl⟩
      refine Submodule.sum_mem SK fun k _ => ?_
      change ι (c k) • eFullEv k ∈ SK
      change c k • eFullEv k ∈ SK
      exact SK.smul_mem (c k) (Submodule.subset_span ⟨k, rfl⟩)
  have hmul_mem : ∀ x y, x ∈ SK → y ∈ SK → x * y ∈ SK := fun x y hx hy => by
    obtain ⟨cx, rfl⟩ := (hmem_iff x).mp hx
    obtain ⟨cy, rfl⟩ := (hmem_iff y).mp hy
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [smul_mul_smul_comm]
    obtain ⟨ckl, hckl⟩ := hmul k l
    refine (hmem_iff _).mpr ⟨fun j => cx k * cy l * ckl j, ?_⟩
    rw [hckl, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, map_mul, map_mul]
  have h1_mem : (1 : Matrix (Fin n) (Fin n) Ev) ∈ SK := (hmem_iff 1).mpr hone
  have hg_mem : g.val ∈ SK := (hmem_iff g.val).mpr hg
  -- Left multiplication L_g : SK →ₗ[K] SK is injective (since g.val is a unit), hence surjective!
  let Lg : ↥SK →ₗ[K] ↥SK :=
    { toFun := fun x => ⟨g.val * x.val, hmul_mem _ _ hg_mem x.property⟩
      map_add' := fun x y => Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun r x => Subtype.ext (by
        change g.val * (ι r • x.val) = ι r • (g.val * x.val)
        exact Matrix.mul_smul _ _ _) }
  have hfin : FiniteDimensional K ↥SK := Module.Finite.span_of_finite K (Set.finite_range eFullEv)
  have hinj : Function.Injective Lg := fun x y hxy => by
    have h := congrArg (fun z : ↥SK => g.inv * z.val) hxy
    simp only [Lg, LinearMap.coe_mk, AddHom.coe_mk, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul] at h
    exact Subtype.ext h
  have hsurj : Function.Surjective Lg := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨x, hx⟩ := hsurj ⟨1, h1_mem⟩
  have hx_eq : x.val = g.inv := by
    have h1 : g.val * x.val = 1 := congrArg Subtype.val hx
    calc x.val = (g.inv * g.val) * x.val := by rw [g.inv_val, Matrix.one_mul]
      _ = g.inv * (g.val * x.val) := Matrix.mul_assoc _ _ _
      _ = g.inv := by rw [h1, Matrix.mul_one]
  exact (hmem_iff g.inv).mp (hx_eq ▸ x.property)

/-- `loc v` gives `SecondCountableTopology (H v)` and `T2Space (H v)`. -/
lemma secondCountable_and_t2_Hv {p n dFull : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {K Ev : Type} [Field K] [Field Ev]
    [Valued K (WithZero (Multiplicative ℤ))] [CompleteSpace K]
    {Γv : Type} [LinearOrderedCommGroupWithZero Γv] [Valued Ev Γv]
    (ι : K →+* Ev) (eF : F →+* K)
    {γ : Γv} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_bd : ∀ x : K, ∀ m : ℤ, Valued.v x ≤ WithZero.exp m → Valued.v (ι x) ≤ γ ^ (-m))
    (hpow_lt : ∀ ε : Γv, 0 < ε → ∃ m : ℕ, γ ^ m < ε)
    (π : Kˣ) (hπ_v : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (hπ_ι : Valued.v (ι π.val) = γ)
    (hdense : ∀ x : K, ∀ m : ℤ, ∃ a : F, Valued.v (x - eF a) ≤ WithZero.exp m)
    (eFullEv : Fin dFull → Matrix (Fin n) (Fin n) Ev)
    (coeffEv : Fin dFull → Matrix (Fin n) (Fin n) Ev)
    (hdual : ∀ k l, ∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * eFullEv l i j = if l = k then 1 else 0)
    (lc : Set (Matrix (Fin n) (Fin n) Ev))
    (hlc_iff : ∀ M : Matrix (Fin n) (Fin n) Ev,
      M ∈ lc ↔ ∃ c : Fin dFull → K, M = ∑ k : Fin dFull, ι (c k) • eFullEv k)
    (hcoord_sum : ∀ (c : Fin dFull → K) (k : Fin dFull),
      ∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * (∑ l, ι (c l) • eFullEv l) i j = ι (c k))
    (hone_lc : (1 : Matrix (Fin n) (Fin n) Ev) ∈ lc)
    (hmul_lc : ∀ M₁ M₂, M₁ ∈ lc → M₂ ∈ lc → M₁ * M₂ ∈ lc)
    (Hv : Subgroup (Matrix (Fin n) (Fin n) Ev)ˣ)
    (hHv_lc : ∀ g ∈ Hv, g.val ∈ lc) :
    T2Space ↥Hv ∧ SecondCountableTopology ↥Hv := by
  classical
  haveI : Countable F := countable_functionField p F
  haveI : SecondCountableTopology K := secondCountable_of_dense_countable eF π hπ_v hdense
  obtain ⟨_, _, hind_ι⟩ := isClosedEmbedding_of_ord_map ι hγ_pos hγ_lt1 hι_bd hpow_lt π hπ_v hπ_ι
  have hli : ∀ c : Fin dFull → K, ∑ k, ι (c k) • eFullEv k = 0 → ∀ k, c k = 0 := fun c hc k => by
    have h1 := hcoord_sum c k
    rw [hc] at h1
    simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero] at h1
    exact ι.injective (h1.symm.trans (map_zero ι).symm)
  have hinv_lc : ∀ g ∈ Hv, g.inv ∈ lc := fun g hg =>
    (hlc_iff g.inv).mpr (inv_mem_of_subalgebra ι eFullEv hli
      ((hlc_iff 1).mp hone_lc)
      (fun k l => (hlc_iff _).mp (hmul_lc _ _
        ((hlc_iff _).mpr ⟨Pi.single k 1, by
          rw [Finset.sum_eq_single k]; · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ k) h⟩)
        ((hlc_iff _).mpr ⟨Pi.single l 1, by
          rw [Finset.sum_eq_single l]; · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ l) h⟩)))
      g ((hlc_iff g.val).mp (hHv_lc g hg)))
  let cVal : ↥Hv → Fin dFull → K := fun g k => ((hlc_iff g.val.val).mp (hHv_lc g.val g.property)).choose k
  let cInv : ↥Hv → Fin dFull → K := fun g k => ((hlc_iff g.val.inv).mp (hinv_lc g.val g.property)).choose k
  have hcVal : ∀ g k, ∑ i, ∑ j, coeffEv k i j * g.val.val i j = ι (cVal g k) := fun g k => by
    have hspec := ((hlc_iff g.val.val).mp (hHv_lc g.val g.property)).choose_spec
    conv_lhs => rw [hspec]
    exact hcoord_sum _ k
  have hcInv : ∀ g k, ∑ i, ∑ j, coeffEv k i j * g.val.inv i j = ι (cInv g k) := fun g k => by
    have hspec := ((hlc_iff g.val.inv).mp (hinv_lc g.val g.property)).choose_spec
    conv_lhs => rw [hspec]
    exact hcoord_sum _ k
  let emb : ↥Hv → (Fin dFull → K) × (Fin dFull → K) := fun g => (cVal g, cInv g)
  have hemb_inj : Function.Injective emb := fun g₁ g₂ h => by
    have h1 : cVal g₁ = cVal g₂ := congrArg Prod.fst h
    have h2 : cInv g₁ = cInv g₂ := congrArg Prod.snd h
    apply Subtype.ext; apply Units.ext
    rw [((hlc_iff g₁.val.val).mp (hHv_lc g₁.val g₁.property)).choose_spec,
        ((hlc_iff g₂.val.val).mp (hHv_lc g₂.val g₂.property)).choose_spec]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun x : Fin dFull → K => ι (x k) • eFullEv k) h1
  have hcont_val : Continuous (fun g : ↥Hv => g.val.val) :=
    continuous_fst.comp (Units.continuous_embedProduct.comp continuous_subtype_val)
  have hcont_inv : Continuous (fun g : ↥Hv => g.val.inv) :=
    MulOpposite.continuous_unop.comp
      (continuous_snd.comp (Units.continuous_embedProduct.comp continuous_subtype_val))
  have hemb_ind : Topology.IsInducing emb := by
    have hcont_sum : ∀ {α X : Type} [TopologicalSpace X] (T : Finset α) (fn : α → X → Ev),
        (∀ x ∈ T, Continuous (fn x)) → Continuous (fun z => ∑ x ∈ T, fn x z) := fun T fn hfn => by
      induction T using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a T ha ih =>
        exact ((hfn a (Finset.mem_insert_self a T)).add (ih fun x hx => hfn x (Finset.mem_insert_of_mem hx))).congr
          fun z => (Finset.sum_insert ha (f := fun x => fn x z)).symm
    have hcont_sumM : ∀ (T : Finset (Fin dFull)) (fn : Fin dFull → (Fin dFull → K) × (Fin dFull → K) → Matrix (Fin n) (Fin n) Ev),
        (∀ x ∈ T, Continuous (fn x)) → Continuous (fun z => ∑ x ∈ T, fn x z) := fun T fn hfn => by
      induction T using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a T ha ih =>
        exact ((hfn a (Finset.mem_insert_self a T)).add (ih fun x hx => hfn x (Finset.mem_insert_of_mem hx))).congr
          fun z => (Finset.sum_insert ha (f := fun x => fn x z)).symm
    have hcont_emb : Continuous emb := by
      refine Continuous.prodMk ?_ ?_
      · refine continuous_pi fun k => ?_
        rw [hind_ι.continuous_iff]
        have : (ι ∘ fun g : ↥Hv => cVal g k) =
            fun g : ↥Hv => ∑ i, ∑ j, coeffEv k i j * g.val.val i j :=
          funext fun g => (hcVal g k).symm
        rw [this]
        exact hcont_sum Finset.univ (fun i (g : ↥Hv) => ∑ j, coeffEv k i j * g.val.val i j) fun i _ =>
          hcont_sum Finset.univ (fun j (g : ↥Hv) => coeffEv k i j * g.val.val i j) fun j _ =>
            continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hcont_val))
      · refine continuous_pi fun k => ?_
        rw [hind_ι.continuous_iff]
        have : (ι ∘ fun g : ↥Hv => cInv g k) =
            fun g : ↥Hv => ∑ i, ∑ j, coeffEv k i j * g.val.inv i j :=
          funext fun g => (hcInv g k).symm
        rw [this]
        exact hcont_sum Finset.univ (fun i (g : ↥Hv) => ∑ j, coeffEv k i j * g.val.inv i j) fun i _ =>
          hcont_sum Finset.univ (fun j (g : ↥Hv) => coeffEv k i j * g.val.inv i j) fun j _ =>
            continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hcont_inv))
    have hback_val : Continuous (fun p : (Fin dFull → K) × (Fin dFull → K) =>
        ∑ k, ι (p.1 k) • eFullEv k) :=
      hcont_sumM Finset.univ (fun k p => ι (p.1 k) • eFullEv k) fun k _ =>
        (hind_ι.continuous.comp ((continuous_apply k).comp (continuous_fst))).smul continuous_const
    have hback_inv : Continuous (fun p : (Fin dFull → K) × (Fin dFull → K) =>
        ∑ k, ι (p.2 k) • eFullEv k) :=
      hcont_sumM Finset.univ (fun k p => ι (p.2 k) • eFullEv k) fun k _ =>
        (hind_ι.continuous.comp ((continuous_apply k).comp (continuous_snd))).smul continuous_const
    have hback_eq : ∀ g : ↥Hv,
        (∑ k, ι ((emb g).1 k) • eFullEv k, ∑ k, ι ((emb g).2 k) • eFullEv k) =
        (g.val.val, g.val.inv) := fun g =>
      Prod.ext (((hlc_iff g.val.val).mp (hHv_lc g.val g.property)).choose_spec).symm
        (((hlc_iff g.val.inv).mp (hinv_lc g.val g.property)).choose_spec).symm
    have hprod_ind : Topology.IsInducing (fun g : ↥Hv => (g.val.val, g.val.inv)) :=
      (Homeomorph.prodCongr (Homeomorph.refl _) MulOpposite.opHomeomorph.symm).isInducing.comp
        (Units.isInducing_embedProduct.comp Topology.IsInducing.subtypeVal)
    have hcomp : (fun g : ↥Hv => (g.val.val, g.val.inv)) =
        (fun p : (Fin dFull → K) × (Fin dFull → K) =>
          (∑ k, ι (p.1 k) • eFullEv k, ∑ k, ι (p.2 k) • eFullEv k)) ∘ emb :=
      funext fun g => (hback_eq g).symm
    have hle : TopologicalSpace.induced emb inferInstance ≤ instTopologicalSpaceSubtype := by
      rw [hprod_ind.eq_induced, hcomp, ← induced_compose]
      exact induced_mono (continuous_iff_le_induced.mp (hback_val.prodMk hback_inv))
    refine ⟨le_antisymm (continuous_iff_le_induced.mp hcont_emb) hle⟩
  have hemb_isEmb : Topology.IsEmbedding emb := ⟨hemb_ind, hemb_inj⟩
  haveI : T2Space K := inferInstance
  exact ⟨hemb_isEmb.t2Space, hemb_isEmb.secondCountableTopology⟩

/-- Global topological properties of the restricted product `A`:
`T2Space A`, `LocallyCompactSpace A`, `SecondCountableTopology A`. -/
theorem top_props_A {ι : Type*} [Countable ι]
    {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, SecondCountableTopology (H i)]
    (K : ∀ i, Subgroup (H i))
    (hK_oc : ∀ i, IsOpen (K i : Set (H i)) ∧ IsCompact (K i : Set (H i))) :
    let A := RestrictedProduct H (fun i => (K i : Set (H i))) Filter.cofinite
    T2Space A ∧ LocallyCompactSpace A ∧ SecondCountableTopology A := by
  classical
  intro A
  letI : Fact (∀ i, IsOpen (K i : Set (H i))) := ⟨fun i => (hK_oc i).1⟩
  let K₀ : Subgroup A :=
    { carrier := {x | ∀ i, x i ∈ K i}
      one_mem' := fun i => (K i).one_mem
      mul_mem' := fun hx hy i => (K i).mul_mem (hx i) (hy i)
      inv_mem' := fun hx i => (K i).inv_mem (hx i) }
  have hK₀_open : IsOpen (K₀ : Set A) := by
    have : (K₀ : Set A) = ⋂ i, (fun x : A => x i) ⁻¹' (K i : Set (H i)) := by
      ext x; simp [K₀]
    exact RestrictedProduct.isOpen_forall_mem (fun i => (hK_oc i).1)
  have hK₀_comp : IsCompact (K₀ : Set A) := by
    let φ : (∀ i, (K i : Set (H i))) → A :=
      RestrictedProduct.structureMap H (fun i => (K i : Set (H i))) Filter.cofinite
    have hcont : Continuous φ :=
      (RestrictedProduct.isOpenEmbedding_structureMap (fun i => (hK_oc i).1)).continuous
    have hrange : Set.range φ = (K₀ : Set A) := by
      ext x; constructor
      · rintro ⟨f, rfl⟩ i; exact (f i).property
      · intro hx; exact ⟨fun i => ⟨x i, hx i⟩, rfl⟩
    rw [← hrange]
    haveI : ∀ i, CompactSpace (K i : Set (H i)) := fun i => isCompact_iff_compactSpace.mp (hK_oc i).2
    exact isCompact_range hcont
  have hT2 : T2Space A := by
    refine ⟨fun x y hxy => ?_⟩
    have hne : (fun i => x i) ≠ (fun i => y i) := fun h => hxy (Subtype.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation hi
    exact ⟨(fun a : A => a i) ⁻¹' U, (fun a : A => a i) ⁻¹' V,
      hUo.preimage (RestrictedProduct.continuous_eval i),
      hVo.preimage (RestrictedProduct.continuous_eval i),
      hxU, hyV, hdisj.preimage _⟩
  have hLC : LocallyCompactSpace A :=
    hK₀_comp.locallyCompactSpace_of_mem_nhds_of_group (hK₀_open.mem_nhds K₀.one_mem)
  have hSC_K₀ : SecondCountableTopology ↥K₀ := by
    haveI : ∀ i, SecondCountableTopology (K i : Set (H i)) := fun i =>
      Topology.IsInducing.subtypeVal.secondCountableTopology
    let φ : (∀ i, (K i : Set (H i))) → A :=
      RestrictedProduct.structureMap H (fun i => (K i : Set (H i))) Filter.cofinite
    have hemb : Topology.IsEmbedding φ :=
      (RestrictedProduct.isOpenEmbedding_structureMap (fun i => (hK_oc i).1)).isEmbedding
    let ψ : ↥K₀ → (∀ i, (K i : Set (H i))) := fun x i => ⟨x.val i, x.property i⟩
    have hcomp : φ ∘ ψ = Subtype.val := rfl
    have hψ_ind : Topology.IsInducing ψ := by
      refine ⟨?_⟩
      have h1 : Topology.IsInducing (Subtype.val : ↥K₀ → A) := Topology.IsInducing.subtypeVal
      rw [h1.eq_induced, ← hcomp, hemb.isInducing.eq_induced, induced_compose]
    exact hψ_ind.secondCountableTopology
  -- Countability of A / K₀: for each finite S : Finset ι, ∏_{i ∈ S} (H i / K i) is countable!
  have hcnt_quot_i : ∀ i, Countable (H i ⧸ K i) := fun i => by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (H i)
    haveI : Countable D := hDc.to_subtype
    refine Function.Surjective.countable (f := fun x : D => (QuotientGroup.mk x.val : H i ⧸ K i)) fun q => ?_
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    have hU : IsOpen ((fun y => h * y) '' (K i : Set (H i))) := isOpenMap_mul_left h _ (hK_oc i).1
    obtain ⟨d, hdU, hdD⟩ := hDd.inter_open_nonempty _ hU ⟨h, 1, (K i).one_mem, mul_one h⟩
    obtain ⟨k, hk, hhk⟩ := hdU
    refine ⟨⟨d, hdD⟩, QuotientGroup.eq.mpr ?_⟩
    have : d⁻¹ * h = k⁻¹ := by rw [← hhk]; group
    rw [this]; exact (K i).inv_mem hk
  have hcnt_quot : Countable (A ⧸ K₀) := by
    let rep : ∀ i, H i ⧸ K i → H i := fun i q => (QuotientGroup.mk_surjective q).choose
    let toFin : A ⧸ K₀ → Σ S : Finset ι, (∀ i : ↥S, H i.val ⧸ K i.val) := fun q =>
      let a := (QuotientGroup.mk_surjective q).choose
      let S := (Filter.eventually_cofinite.mp a.2).toFinset
      ⟨S, fun i => QuotientGroup.mk (a i.val)⟩
    have hinj : Function.Injective toFin := fun q₁ q₂ h => by
      have hS := congrArg Sigma.fst h
      set a₁ := (QuotientGroup.mk_surjective q₁).choose
      set a₂ := (QuotientGroup.mk_surjective q₂).choose
      have ha₁ : QuotientGroup.mk a₁ = q₁ := (QuotientGroup.mk_surjective q₁).choose_spec
      have ha₂ : QuotientGroup.mk a₂ = q₂ := (QuotientGroup.mk_surjective q₂).choose_spec
      rw [← ha₁, ← ha₂, QuotientGroup.eq]
      intro i
      by_cases hi : i ∈ (Filter.eventually_cofinite.mp a₁.2).toFinset
      · have hi2 : i ∈ (Filter.eventually_cofinite.mp a₂.2).toFinset := by
          have : (Filter.eventually_cofinite.mp a₁.2).toFinset = (Filter.eventually_cofinite.mp a₂.2).toFinset := hS
          rwa [← this]
        have hsig_eq : ∀ (S₁ S₂ : Finset ι) (f₁ : ∀ j : ↥S₁, H j.val ⧸ K j.val)
            (f₂ : ∀ j : ↥S₂, H j.val ⧸ K j.val),
            (⟨S₁, f₁⟩ : Σ S : Finset ι, (∀ j : ↥S, H j.val ⧸ K j.val)) = ⟨S₂, f₂⟩ →
            ∀ (i₀ : ι) (h1 : i₀ ∈ S₁) (h2 : i₀ ∈ S₂), f₁ ⟨i₀, h1⟩ = f₂ ⟨i₀, h2⟩ := by
          rintro S _ f₁ _ h' i₀ h1 h2
          cases h'
          rfl
        have heq_f := hsig_eq _ _ _ _ h i hi hi2
        exact QuotientGroup.eq.mp heq_f
      · have hi2 : i ∉ (Filter.eventually_cofinite.mp a₂.2).toFinset := by
          have : (Filter.eventually_cofinite.mp a₁.2).toFinset = (Filter.eventually_cofinite.mp a₂.2).toFinset := hS
          rwa [← this]
        have h1 : a₁ i ∈ K i := by
          by_contra hn; exact hi ((Set.Finite.mem_toFinset _).mpr hn)
        have h2 : a₂ i ∈ K i := by
          by_contra hn; exact hi2 ((Set.Finite.mem_toFinset _).mpr hn)
        exact (K i).mul_mem ((K i).inv_mem h1) h2
    haveI : ∀ i, Countable (H i ⧸ K i) := hcnt_quot_i
    haveI : Countable (Finset ι) := inferInstance
    haveI : ∀ S : Finset ι, Countable (∀ i : ↥S, H i.val ⧸ K i.val) := fun S => inferInstance
    exact Function.Injective.countable hinj
  have hSC : SecondCountableTopology A := by
    letI := hSC_K₀
    obtain ⟨B0, hB0_cnt, _, hB0_basis⟩ := TopologicalSpace.exists_countable_basis ↥K₀
    let B : Set (Set A) := ⋃ q : A ⧸ K₀,
      (fun U : Set ↥K₀ => (fun x : ↥K₀ => (QuotientGroup.mk_surjective q).choose * x.val) '' U) '' B0
    have hB_cnt : B.Countable := Set.countable_iUnion fun _ => hB0_cnt.image _
    have hK₀_isOpen : IsOpenMap (fun x : ↥K₀ => x.val) := hK₀_open.isOpenEmbedding_subtypeVal.isOpenMap
    refine ⟨⟨B, hB_cnt, ?_⟩⟩
    refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
    · rintro _ ⟨_, ⟨q, rfl⟩, U, hU, rfl⟩
      have hUo : IsOpen U := hB0_basis.isOpen hU
      have h1 : IsOpen ((Subtype.val : ↥K₀ → A) '' U) := hK₀_isOpen U hUo
      simpa [Set.image_image] using isOpenMap_mul_left (QuotientGroup.mk_surjective q).choose _ h1
    · intro a W haW hW
      let q : A ⧸ K₀ := QuotientGroup.mk a
      set r := (QuotientGroup.mk_surjective q).choose
      have hr : r⁻¹ * a ∈ K₀ := QuotientGroup.eq.mp (QuotientGroup.mk_surjective q).choose_spec
      let V : Set ↥K₀ := (fun x : ↥K₀ => r * x.val) ⁻¹' W
      have hVo : IsOpen V := hW.preimage (continuous_const.mul continuous_subtype_val)
      obtain ⟨U, hUB, hmem, hUV⟩ := hB0_basis.exists_subset_of_mem_open (show (⟨r⁻¹ * a, hr⟩ : ↥K₀) ∈ V by
        change r * (r⁻¹ * a) ∈ W; rwa [mul_inv_cancel_left]) hVo
      refine ⟨(fun x : ↥K₀ => r * x.val) '' U,
        Set.mem_iUnion.mpr ⟨q, U, hUB, rfl⟩,
        ⟨⟨r⁻¹ * a, hr⟩, hmem, mul_inv_cancel_left r a⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩; exact hUV hx
  exact ⟨hT2, hLC, hSC⟩

end
end V4LRU.LocalAlgebra
