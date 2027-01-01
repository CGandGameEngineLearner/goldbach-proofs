import Mathlib

namespace Tower

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem finite_reps (H : Subgroup G) (ho : IsOpen (H : Set G))
    (hc : IsCompact (H : Set G)) (g : G) :
    ∃ s : Finset G,
      ((∀ y, y ∈ DoubleCoset.doubleCoset g H H ↔ ∃ b ∈ s, b⁻¹ * y ∈ H) ∧
       (∀ a ∈ s, ∀ b ∈ s, a⁻¹ * b ∈ H → a = b)) ∧ s.Nonempty := by
  classical
  let : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology ho
  let C : Set (G ⧸ H) := (fun a : G => ((a * g : G) : G ⧸ H)) '' (H : Set G)
  have hC : C.Finite :=
    (hc.image (QuotientGroup.continuous_mk.comp
      (continuous_id.mul (continuous_const (y := g))))).finite_of_discrete
  let s := hC.toFinset.image fun z => z.out
  have mem (a : G) : a ∈ s ↔ ∃ z ∈ C, z.out = a := by
    simp only [s, Finset.mem_image, Set.Finite.mem_toFinset]
  have hm (y : G) : y ∈ DoubleCoset.doubleCoset g H H ↔ ∃ b ∈ s, b⁻¹ * y ∈ H := by
    rw [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨a, ha, c, hc', rfl⟩
      let z := ((a * g : G) : G ⧸ H)
      have hz : z ∈ C := ⟨a, ha, rfl⟩
      refine ⟨z.out, (mem _).mpr ⟨z, hz, rfl⟩, QuotientGroup.eq.mp ?_⟩
      refine (QuotientGroup.out_eq' z).trans (QuotientGroup.eq.mpr ?_)
      rw [inv_mul_cancel_left]
      exact hc'
    · rintro ⟨b, hb, hy⟩
      obtain ⟨z, ⟨a, ha, rfl⟩, rfl⟩ := (mem b).mp hb
      have he : ((a * g : G) : G ⧸ H) = (y : G ⧸ H) :=
        (QuotientGroup.out_eq' _).symm.trans (QuotientGroup.eq.mpr hy)
      exact ⟨a, ha, (a * g)⁻¹ * y, QuotientGroup.eq.mp he, (mul_inv_cancel_left _ _).symm⟩
  refine ⟨s, ⟨hm, ?_⟩, ?_⟩
  · intro a ha b hb hab
    obtain ⟨z, _, rfl⟩ := (mem a).mp ha
    obtain ⟨w, _, rfl⟩ := (mem b).mp hb
    have he : z = w := (QuotientGroup.out_eq' z).symm.trans
      ((QuotientGroup.eq.mpr hab).trans (QuotientGroup.out_eq' w))
    rw [he]
  · obtain ⟨b, hb, _⟩ := (hm g).mp (DoubleCoset.mem_doubleCoset_self H H g)
    exact ⟨b, hb⟩

theorem double {k V I : Type} [Field k] [AddCommGroup V] [Module k V]
    (π : Representation k G V) (K : I → Subgroup G) :
    let fixed := fun i => (⨅ a : K i, LinearMap.ker (π a.val - 1) : Submodule k V)
    let reps := fun i (g : G) (s : Finset G) =>
      (∀ y, y ∈ DoubleCoset.doubleCoset g (K i) (K i) ↔ ∃ b ∈ s, b⁻¹*y ∈ K i) ∧
      (∀ a ∈ s, ∀ b ∈ s, a⁻¹*b ∈ K i → a = b)
    (∀ i, IsOpen (K i : Set G) ∧ IsCompact (K i : Set G) ∧ FiniteDimensional k (fixed i)) →
    (∀ H : Subgroup G, IsOpen (H : Set G) → ∃ i, K i ≤ H) →
    ∀ i g, ∃ l, K l ≤ K i ∧ (∀ a ∈ K l, g⁻¹*a*g ∈ K i) ∧
      ∃ s, reps l g s ∧ s.Nonempty ∧ ∀ v : fixed i,
        (∑ b ∈ s, π b v.val) = (s.card : k) • π g v.val := by
  intro fixed reps hk hs i g
  let C := (MulAut.conj g⁻¹).toMonoidHom
  have hc : Continuous C := by
    change Continuous (fun a : G => g⁻¹ * a * (g⁻¹)⁻¹)
    exact (continuous_const.mul continuous_id).mul continuous_const
  let H := K i ⊓ (K i).comap C
  have ho : IsOpen (H : Set G) :=
    (hk i).1.inter ((hk i).1.preimage hc)
  obtain ⟨l, hl⟩ := hs H ho
  have hle : K l ≤ K i := fun _ h => (hl h).1
  have hconj (a : G) (ha : a ∈ K l) : g⁻¹ * a * g ∈ K i := by
    have h : g⁻¹ * a * (g⁻¹)⁻¹ ∈ K i := (hl ha).2
    rwa [inv_inv] at h
  obtain ⟨s, hr, hn⟩ := finite_reps (K l) (hk l).1 (hk l).2.1 g
  refine ⟨l, hle, hconj, s, hr, hn, ?_⟩
  intro v
  have hv (a : G) (ha : a ∈ K i) : π a v.val = v.val := by
    have h := v.property
    change v.val ∈ ⨅ b : K i, LinearMap.ker (π b.val - 1) at h
    rw [Submodule.mem_iInf] at h
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h ⟨a, ha⟩))
  have he (b : G) (hb : b ∈ s) : π b v.val = π g v.val := by
    have hdb := (hr.1 b).mpr ⟨b, hb, by rw [inv_mul_cancel]; exact (K l).one_mem⟩
    obtain ⟨a, ha, c, hc', rfl⟩ := DoubleCoset.mem_doubleCoset.mp hdb
    have hae : a * g = g * (g⁻¹ * a * g) := by
      rw [← mul_assoc g, mul_inv_cancel_left]
    rw [hae, map_mul, mul_apply_eq_comp, hv c (hle hc'), map_mul,
      mul_apply_eq_comp, hv _ (hconj a ha)]
  rw [Finset.sum_congr rfl he, Finset.sum_const, Nat.cast_smul_eq_nsmul]

end Tower

namespace Tower

variable {G k R V I : Type} [Group G] [TopologicalSpace G] [Field k]
  [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]

theorem existsLevel (π : Representation k G V) (K : I → Subgroup G)
    (hs : ∀ H : Subgroup G, IsOpen (H : Set G) → ∃ i, K i ≤ H)
    (hloc : ∀ v, IsLocallyConstant (fun g => π g v)) (v : V) :
    let fixed := fun i => (⨅ a : K i, LinearMap.ker (π a.val - 1) : Submodule k V)
    ∃ i, v ∈ fixed i := by
  intro fixed
  let H : Subgroup G :=
    { carrier := {g | π g v = v}
      one_mem' := by
        change π 1 v = v
        rw [map_one]
        rfl
      mul_mem' := by
        intro a b ha hb
        change π (a*b) v = v
        rw [map_mul]
        change π a (π b v) = v
        rw [show π b v = v from hb]
        exact ha
      inv_mem' := by
        intro a ha
        change π a⁻¹ v = v
        calc
          π a⁻¹ v = π a⁻¹ (π a v) := congrArg (π a⁻¹) (show π a v = v from ha).symm
          _ = (π a⁻¹ * π a) v := rfl
          _ = v := by rw [← map_mul, inv_mul_cancel, map_one]; rfl }
  obtain ⟨i, hi⟩ := hs H ((hloc v).isOpen_fiber v)
  refine ⟨i, ?_⟩
  unfold fixed
  rw [Submodule.mem_iInf]
  intro a
  exact LinearMap.mem_ker.mpr (show π a.val v - v = 0 from
    sub_eq_zero.mpr (show π a.val v = v from hi a.property))

theorem glue (π : Representation k G V) (K : I → Subgroup G) :
    let fixed := fun i => (⨅ a : K i, LinearMap.ker (π a.val - 1) : Submodule k V)
    ∀ (S : ∀ i, R →ₐ[k] Module.End k (fixed i)),
      (∀ i, IsOpen (K i : Set G) ∧ IsCompact (K i : Set G) ∧ FiniteDimensional k (fixed i)) →
      (∀ H : Subgroup G, IsOpen (H : Set G) → ∃ i, K i ≤ H) →
      (∀ v, IsLocallyConstant (fun g => π g v)) →
      (∀ i l, K l ≤ K i → ∀ r (v : fixed i) (w : fixed l),
        v.val = w.val → (S i r v).val = (S l r w).val) →
      ∃! T : R →ₐ[k] Module.End k V, ∀ i r (v : fixed i), T r v.val = (S i r v).val := by
  classical
  intro fixed S hk hs hloc hcompat
  have common (i j : I) : ∃ l, K l ≤ K i ∧ K l ≤ K j := by
    obtain ⟨l, hl⟩ := hs (K i ⊓ K j) ((hk i).1.inter (hk j).1)
    exact ⟨l, le_inf_iff.mp hl⟩
  have down {i l : I} (h : K l ≤ K i) : fixed i ≤ fixed l := by
    intro v hv
    unfold fixed at hv ⊢
    rw [Submodule.mem_iInf] at hv ⊢
    exact fun a => hv (⟨a.val, h a.property⟩ : K i)
  have cover (v : V) : ∃ i, v ∈ fixed i := existsLevel π K hs hloc v
  choose level hlevel using cover
  let A (r : R) (v : V) := (S (level v) r ⟨v, hlevel v⟩).val
  have he (i : I) (r : R) (v : V) (hv : v ∈ fixed i) :
      A r v = (S i r ⟨v, hv⟩).val := by
    obtain ⟨l, hi, hj⟩ := common i (level v)
    let w : fixed l := ⟨v, down hi hv⟩
    exact (hcompat _ _ hj r ⟨v, hlevel v⟩ w rfl).trans
      (hcompat _ _ hi r ⟨v, hv⟩ w rfl).symm
  let T (r : R) : Module.End k V :=
    { toFun := A r
      map_add' := by
        intro x y
        obtain ⟨l, hx, hy⟩ := common (level x) (level y)
        let a : fixed l := ⟨x, down hx (hlevel x)⟩
        let b : fixed l := ⟨y, down hy (hlevel y)⟩
        rw [he l r (x+y) ((fixed l).add_mem a.property b.property),
          he l r x a.property, he l r y b.property]
        change (S l r (a + b)).val = (S l r a).val + (S l r b).val
        rw [map_add]
        rfl
      map_smul' := by
        intro c x
        let i := level x
        let a : fixed i := ⟨x, hlevel x⟩
        change A r (c • x) = c • A r x
        rw [he i r (c • x) ((fixed i).smul_mem c a.property), he i r x a.property]
        change (S i r (c • a)).val = c • (S i r a).val
        rw [map_smul]
        rfl }
  have hT (i : I) (r : R) (v : fixed i) : T r v.val = (S i r v).val :=
    he i r v.val v.property
  let Φ : R →ₐ[k] Module.End k V :=
    { toFun := T
      map_zero' := by
        apply LinearMap.ext
        intro v
        let a : fixed (level v) := ⟨v, hlevel v⟩
        change T 0 a.val = 0
        rw [hT, map_zero]
        rfl
      map_one' := by
        apply LinearMap.ext
        intro v
        let a : fixed (level v) := ⟨v, hlevel v⟩
        change T 1 a.val = a.val
        rw [hT, map_one]
        rfl
      map_add' := by
        intro r s
        apply LinearMap.ext
        intro v
        let a : fixed (level v) := ⟨v, hlevel v⟩
        change T (r+s) a.val = T r a.val + T s a.val
        rw [hT, hT, hT, map_add]
        rfl
      map_mul' := by
        intro r s
        apply LinearMap.ext
        intro v
        let a : fixed (level v) := ⟨v, hlevel v⟩
        change T (r*s) a.val = T r (T s a.val)
        rw [hT _ (r*s) a, hT _ s a, hT _ r (S _ s a), map_mul]
        rfl
      commutes' := by
        intro c
        apply LinearMap.ext
        intro v
        let a : fixed (level v) := ⟨v, hlevel v⟩
        change T (algebraMap k R c) a.val = c • a.val
        rw [hT, AlgHom.commutes]
        rfl }
  refine ⟨Φ, hT, ?_⟩
  intro Ψ hΨ
  apply AlgHom.ext
  intro r
  apply LinearMap.ext
  intro v
  let a : fixed (level v) := ⟨v, hlevel v⟩
  exact (hΨ _ r a).trans (hT _ r a).symm

end Tower

noncomputable section
namespace TowerEigen

variable {G k R V X I : Type} [Group G] [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X]

private theorem common [IsAlgClosed k] (T : R →ₐ[k] Module.End k V)
    (U : Submodule k V) [FiniteDimensional k U]
    (hs : ∀ r, ∀ u ∈ U, T r u ∈ U) (hn : U ≠ ⊥) :
    ∃ (χ : R →ₐ[k] k) (v : V), v ∈ U ∧ v ≠ 0 ∧ ∀ r, T r v = χ r • v := by
  classical
  let good (n : ℕ) := ∃ W : Submodule k V, W ≤ U ∧ W ≠ ⊥ ∧
    (∀ r, ∀ v ∈ W, T r v ∈ W) ∧ Module.finrank k W = n
  have ex : ∃ n, good n := ⟨_, U, le_rfl, hn, hs, rfl⟩
  obtain ⟨W, wu, wn, ws, wd⟩ := Nat.find_spec ex
  obtain ⟨v, hv, hvn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot wn
  have : FiniteDimensional k W := Submodule.finiteDimensional_of_le wu
  have : Nontrivial W := ⟨⟨⟨v, hv⟩, 0, fun e => hvn (congrArg Subtype.val e)⟩⟩
  have scalar (r : R) : ∃ c : k, T r v = c • v := by
    let A : Module.End k W := (T r).restrict (ws r)
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A
    obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
    let B := W ⊓ Module.End.eigenspace (T r) c
    have bz : z.val ∈ B :=
      ⟨z.property, Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hz.apply_eq_smul)⟩
    have bn : B ≠ ⊥ := by
      intro he
      rw [he, Submodule.mem_bot] at bz
      exact hz.2 (Subtype.ext bz)
    have bs : ∀ s, ∀ u ∈ B, T s u ∈ B := by
      intro s u hu
      refine ⟨ws s u hu.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
      have h : T r u = c • u := Module.End.mem_eigenspace_iff.mp hu.2
      have e : T r (T s u) = T s (T r u) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm r s]
      rw [e, h, map_smul]
    have bw : B ≤ W := inf_le_left
    have ge : Module.finrank k W ≤ Module.finrank k B := by
      rw [wd]
      exact Nat.find_min' ex ⟨B, bw.trans wu, bn, bs, rfl⟩
    have eq : B = W := Submodule.eq_of_le_of_finrank_le bw ge
    have vb : v ∈ B := by rw [eq]; exact hv
    exact ⟨c, Module.End.mem_eigenspace_iff.mp vb.2⟩
  choose e he using scalar
  have inj (a b : k) (h : a • v = b • v) : a = b := smul_left_injective k hvn h
  let χ : R →ₐ[k] k :=
    { toFun := e
      map_one' := inj _ _ (by rw [← he, map_one, one_smul]; rfl)
      map_mul' := fun a b => inj _ _ (by
        rw [← he, map_mul, mul_apply_eq_comp, he b, map_smul, he a, mul_comm, mul_smul])
      map_zero' := inj _ _ (by rw [← he, map_zero, zero_smul]; rfl)
      map_add' := fun a b => inj _ _ (by
        rw [← he, map_add, LinearMap.add_apply, he a, he b, add_smul])
      commutes' := fun c => inj _ _ (by
        rw [← he, T.commutes, Algebra.algebraMap_self_apply, Algebra.algebraMap_eq_smul_one]
        rfl) }
  exact ⟨χ, v, wu hv, hvn, he⟩

private theorem cyclic_zero (π : Representation k G V) (σ : Representation k G X)
    (hcyc : ∀ y : X, y ≠ 0 → Submodule.span k (Set.range fun g => σ g y) = ⊤)
    (f : X →ₗ[k] V) (hint : ∀ g y, f (σ g y) = π g (f y))
    (x : X) (hx : x ≠ 0) (he : f x = 0) : f = 0 := by
  have h : Submodule.span k (Set.range fun g => σ g x) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change σ g x ∈ LinearMap.ker f
    rw [LinearMap.mem_ker, hint, he, map_zero]
  rw [hcyc x hx] at h
  exact LinearMap.ker_eq_top.mp (top_unique h)

theorem build [TopologicalSpace G] [IsAlgClosed k]
    (π : Representation k G V) (σ : Representation k G X) (K : I → Subgroup G) :
    let fixed := fun i => (⨅ a : K i, LinearMap.ker (π a.val - 1) : Submodule k V)
    let reps := fun i (g : G) (s : Finset G) =>
      (∀ y, y ∈ DoubleCoset.doubleCoset g (K i) (K i) ↔ ∃ b ∈ s, b⁻¹*y ∈ K i) ∧
      (∀ a ∈ s, ∀ b ∈ s, a⁻¹*b ∈ K i → a = b)
    ∀ (S : ∀ i, R →ₐ[k] Module.End k (fixed i)) (j : X →ₗ[k] V) (x : X)
      (T : R →ₐ[k] Module.End k V),
    (∀ i, IsOpen (K i : Set G) ∧ IsCompact (K i : Set G) ∧ FiniteDimensional k (fixed i)) →
    (∀ H : Subgroup G, IsOpen (H : Set G) → ∃ i, K i ≤ H) →
    (∀ v, IsLocallyConstant (fun g => π g v)) →
    x ≠ 0 → (∀ y : X, y ≠ 0 → Submodule.span k (Set.range fun g => σ g y) = ⊤) →
    j ≠ 0 → (∀ g y, j (σ g y) = π g (j y)) →
    (∀ i r (v : fixed i), T r v.val = (S i r v).val) →
    (∀ r g, Commute (T r) (π g)) →
    ∃ (χ : R →ₐ[k] k) (f : X →ₗ[k] V), Function.Injective f ∧
      f ∈ Submodule.span k (Set.range fun r => (T r).comp j) ∧
      (∀ g y, f (σ g y) = π g (f y)) ∧ (∀ r y, T r (f y) = χ r • f y) ∧
      ∀ i g s r, reps i g s →
        (∀ v : fixed i, (S i r v).val = ∑ b ∈ s, π b v.val) →
        ∀ y, (∀ a ∈ K i, σ a y = y) → (∑ b ∈ s, σ b y) = χ r • y := by
  classical
  intro fixed reps S j x T hk hs hloc hx hcyc hj hint hlevel hcomm
  have hjx : j x ≠ 0 := fun e => hj (cyclic_zero π σ hcyc j hint x hx e)
  have cm (r : R) (g : G) (u : V) : T r (π g u) = π g (T r u) :=
    DFunLike.congr_fun (hcomm r g).eq u
  have fix (i : I) (v : V) (h : ∀ a ∈ K i, π a v = v) : v ∈ fixed i := by
    unfold fixed
    rw [Submodule.mem_iInf]
    intro a
    apply LinearMap.mem_ker.mpr
    change π a.val v - v = 0
    exact sub_eq_zero.mpr (h _ a.property)
  let H : Subgroup G :=
    { carrier := {g | π g (j x) = j x}
      one_mem' := by change π 1 (j x) = j x; rw [map_one]; rfl
      mul_mem' := by
        intro g h hg hh
        change π g (j x) = j x at hg
        change π h (j x) = j x at hh
        change π (g*h) (j x) = j x
        rw [map_mul, mul_apply_eq_comp, hh, hg]
      inv_mem' := by
        intro g hg
        change π g (j x) = j x at hg
        change π g⁻¹ (j x) = j x
        calc
          _ = π g⁻¹ (π g (j x)) := by rw [hg]
          _ = j x := by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl }
  obtain ⟨i, hi⟩ := hs H ((hloc (j x)).isOpen_fiber (j x))
  have hfix := fix i (j x) (fun _ ha => hi ha)
  -- Evaluating the translates of j at the cyclic vector x puts the entire image in one level.
  let P : R →ₗ[k] V :=
    { toFun := fun r => T r (j x)
      map_add' := fun a b => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun c a => by rw [map_smul, LinearMap.smul_apply]; rfl }
  let U := LinearMap.range P
  have le : U ≤ fixed i := by
    rintro _ ⟨r, rfl⟩
    change T r (j x) ∈ fixed i
    rw [hlevel i r ⟨j x, hfix⟩]
    exact (S i r ⟨j x, hfix⟩).property
  have : FiniteDimensional k (fixed i) := (hk i).2.2
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le le
  have stable : ∀ r, ∀ u ∈ U, T r u ∈ U := by
    rintro r _ ⟨a, rfl⟩
    refine ⟨r * a, ?_⟩
    change T (r * a) (j x) = T r (T a (j x))
    rw [map_mul, mul_apply_eq_comp]
  have une : U ≠ ⊥ := by
    have hj' : j x ∈ U := by
      refine ⟨1, ?_⟩
      change T 1 (j x) = j x
      rw [map_one]
      rfl
    intro e
    rw [e, Submodule.mem_bot] at hj'
    exact hjx hj'
  obtain ⟨χ, v, ⟨a, ha⟩, hn, he⟩ := common T U stable une
  let f := (T a).comp j
  have fx : f x = v := ha
  have hf : ∀ g y, f (σ g y) = π g (f y) := by
    intro g y
    change T a (j (σ g y)) = π g (T a (j y))
    rw [hint, cm]
  have inj : Function.Injective f := by
    intro y z hyz
    by_contra h
    have h0 : f (y - z) = 0 := by rw [map_sub, hyz, sub_self]
    have ef := cyclic_zero π σ hcyc f hf (y - z) (sub_ne_zero.mpr h) h0
    exact hn (by rw [← fx, ef]; rfl)
  have eig (r : R) (y : X) : T r (f y) = χ r • f y := by
    let D := (T r).comp f - χ r • f
    have di : ∀ g y, D (σ g y) = π g (D y) := by
      intro g y
      change T r (f (σ g y)) - χ r • f (σ g y) = π g (T r (f y) - χ r • f y)
      rw [hf, cm, map_sub, map_smul]
    have dx : D x = 0 := by
      change T r (f x) - χ r • f x = 0
      rw [fx, he, sub_self]
    have ed := cyclic_zero π σ hcyc D di x hx dx
    apply sub_eq_zero.mp
    change D y = 0
    rw [ed]
    rfl
  refine ⟨χ, f, inj, Submodule.subset_span ⟨a, rfl⟩, hf, eig, ?_⟩
  intro l g s r _ hS y hy
  have fy : f y ∈ fixed l := fix l (f y) (fun b hb => by rw [← hf, hy b hb])
  apply inj
  rw [map_sum, map_smul, ← eig]
  calc
    _ = ∑ b ∈ s, π b (f y) := Finset.sum_congr rfl fun b _ => hf b y
    _ = (S l r ⟨f y, fy⟩).val := (hS ⟨f y, fy⟩).symm
    _ = T r (f y) := (hlevel l r ⟨f y, fy⟩).symm

end TowerEigen
end

theorem Conjectures.LanglandsBridges.V3SourceExcursionTowerEigencopy : (by
  classical
  exact
    ∀ (G k R V X I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Field k] [CharZero k] [IsAlgClosed k] [CommRing R] [Algebra k R]
      [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X]
      (π : Representation k G V) (σ : Representation k G X) (K : I → Subgroup G),
    let fixed := fun i => (⨅ a : K i, LinearMap.ker (π a.val - 1) : Submodule k V)
    let reps := fun i (g : G) (s : Finset G) =>
      (∀ y, y ∈ DoubleCoset.doubleCoset g (K i) (K i) ↔ ∃ b ∈ s, b⁻¹*y ∈ K i) ∧
      (∀ a ∈ s, ∀ b ∈ s, a⁻¹*b ∈ K i → a = b)
    ∀ (S : ∀ i, R →ₐ[k] Module.End k (fixed i)) (j : X →ₗ[k] V) (x : X),
    (∀ i, IsOpen (K i : Set G) ∧ IsCompact (K i : Set G) ∧ FiniteDimensional k (fixed i)) →
    (∀ H : Subgroup G, IsOpen (H : Set G) → ∃ i, K i ≤ H) →
    (∀ v, IsLocallyConstant (fun g => π g v)) →
    (∀ i l, K l ≤ K i → ∀ r (v : fixed i) (w : fixed l),
      v.val = w.val → (S i r v).val = (S l r w).val) →
    (∀ i g s, reps i g s → ∀ r (v w : fixed i),
      w.val = ∑ b ∈ s, π b v.val → (S i r w).val = ∑ b ∈ s, π b (S i r v).val) →
    x ≠ 0 → (∀ y : X, y ≠ 0 → Submodule.span k (Set.range fun g => σ g y) = ⊤) →
    j ≠ 0 → (∀ g y, j (σ g y) = π g (j y)) →
    ∃! T : R →ₐ[k] Module.End k V,
      (∀ i r (v : fixed i), T r v.val = (S i r v).val) ∧
      (∀ r g, Commute (T r) (π g)) ∧
      (∀ i g, ∃ l, K l ≤ K i ∧ (∀ a ∈ K l, g⁻¹*a*g ∈ K i) ∧
        ∃ s, reps l g s ∧ s.Nonempty ∧ ∀ v : fixed i,
          (∑ b ∈ s, π b v.val) = (s.card : k) • π g v.val) ∧
      (∃ (χ : R →ₐ[k] k) (f : X →ₗ[k] V), Function.Injective f ∧
        f ∈ Submodule.span k (Set.range fun r => (T r).comp j) ∧
        (∀ g y, f (σ g y) = π g (f y)) ∧ (∀ r y, T r (f y) = χ r • f y) ∧
        ∀ i g s r, reps i g s →
          (∀ v : fixed i, (S i r v).val = ∑ b ∈ s, π b v.val) →
          ∀ y, (∀ a ∈ K i, σ a y = y) → (∑ b ∈ s, σ b y) = χ r • y)) := by
  classical
  intro G k R V X I _ _ _ _ _ _ _ _ _ _ _ _ π σ K fixed reps S j x
    hk hs hloc hcompat hhecke hx hcyc hj hint
  obtain ⟨T, ht, uniq⟩ := Tower.glue π K S hk hs hloc hcompat
  have hd := Tower.double π K hk hs
  have comm (r : R) (g : G) : Commute (T r) (π g) := by
    apply LinearMap.ext
    intro v
    obtain ⟨i,hi⟩ := Tower.existsLevel π K hs hloc v
    obtain ⟨l,hl,hg,s,hr,hne,hav⟩ := hd i g
    let vi : fixed i := ⟨v,hi⟩
    have mem (a : G) (ha : a ∈ K i) : π a v = v := by
      change v ∈ ⨅ a : K i, LinearMap.ker (π a.val - 1) at hi
      rw [Submodule.mem_iInf] at hi
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hi ⟨a,ha⟩))
    have hlv : v ∈ fixed l := by
      unfold fixed
      rw [Submodule.mem_iInf]
      intro a
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (mem a.val (hl a.property)))
    have hlg : π g v ∈ fixed l := by
      unfold fixed
      rw [Submodule.mem_iInf]
      intro a
      apply LinearMap.mem_ker.mpr
      change π a.val (π g v) - π g v = 0
      apply sub_eq_zero.mpr
      have eq : a.val * g = g * (g⁻¹ * a.val * g) := by group
      rw [← mul_apply_eq_comp, ← map_mul, eq, map_mul, mul_apply_eq_comp,
        mem _ (hg _ a.property)]
    let vl : fixed l := ⟨v,hlv⟩
    let w : fixed l := ⟨(s.card : k) • π g v, (fixed l).smul_mem _ hlg⟩
    have eq := hhecke l g s hr r vl w (hav vi).symm
    rw [← ht l r w, ← ht l r vl] at eq
    change T r ((s.card : k) • π g v) = ∑ b ∈ s, π b (T r v) at eq
    have hsum : (∑ b ∈ s, π b (T r v)) = (s.card : k) • π g (T r v) := by
      change (∑ b ∈ s, π b (T r vi.val)) = (s.card : k) • π g (T r vi.val)
      rw [ht i r vi]
      exact hav (S i r vi)
    rw [map_smul, hsum] at eq
    have h0 : (s.card : k) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    have he := congrArg (fun z : V => (s.card : k)⁻¹ • z) eq
    change T r (π g v) = π g (T r v)
    simpa only [inv_smul_smul₀ h0] using he
  exact ⟨T, ⟨ht,comm,hd,TowerEigen.build π σ K S j x T hk hs hloc hx hcyc hj hint ht comm⟩,
    fun T' h' => uniq T' h'.1⟩
