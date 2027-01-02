-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 66edc67e9fe0d7fe4a7fe9b33712e495d016c574dabe4049bea01f76246dc236.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart3
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart4
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.EqsGroup
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.OrdComplete
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CompactCenter
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv3
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv4
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv5
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv6
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.GlobalOrbit
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.GlobalDeg
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles3
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles5

private lemma cdMat_eq_aux {R : Type} {n : ℕ} (a b : Matrix (Fin n) (Fin n) R) :
    (fun i : Bool × Fin n × Fin n => if i.1 = true then a i.2.1 i.2.2 else b i.2.1 i.2.2) =
      ICCDL.cdMat a b :=
  funext fun i => by cases h : i.1 <;> simp [ICCDL.cdMat, h]

private lemma hH_closed_single_aux {n : ℕ} (E : Type) [Field E] [UniformSpace E]
    [IsTopologicalRing E] [T2Space E]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (jv : (Matrix (Fin n) (Fin n) E)ˣ)
    (Hv : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (lcv : Set (Matrix (Fin n) (Fin n) E))
    (hHv : ∀ g, g ∈ Hv ↔
      (∀ q ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (ICCDL.cdMat g.val g.inv) q = 0) ∧
      jv.inv * g.val * jv.val ∈ closure lcv) :
    IsClosed {g : Matrix (Fin n) (Fin n) E × Matrix (Fin n) (Fin n) E |
      ∃ u : (Matrix (Fin n) (Fin n) E)ˣ, u ∈ Hv ∧ u.val = g.1 ∧ u.inv = g.2} := by
  have hcont_eval : ∀ q : MvPolynomial (Bool × Fin n × Fin n) ℤ,
      Continuous fun g : Matrix (Fin n) (Fin n) E × Matrix (Fin n) (Fin n) E =>
        MvPolynomial.eval₂ (Int.castRingHom E) (ICCDL.cdMat g.1 g.2) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C c =>
      have : (fun g : Matrix (Fin n) (Fin n) E × Matrix (Fin n) (Fin n) E =>
          MvPolynomial.eval₂ (Int.castRingHom E) (ICCDL.cdMat g.1 g.2) (MvPolynomial.C c)) =
          fun _ => (Int.castRingHom E) c := funext fun _ => MvPolynomial.eval₂_C _ _ _
      rw [this]; exact continuous_const
    | add p1 p2 ih1 ih2 =>
      have : (fun g : Matrix (Fin n) (Fin n) E × Matrix (Fin n) (Fin n) E =>
          MvPolynomial.eval₂ (Int.castRingHom E) (ICCDL.cdMat g.1 g.2) (p1 + p2)) =
          fun g => MvPolynomial.eval₂ (Int.castRingHom E) (ICCDL.cdMat g.1 g.2) p1 +
                   MvPolynomial.eval₂ (Int.castRingHom E) (ICCDL.cdMat g.1 g.2) p2 :=
        funext fun _ => MvPolynomial.eval₂_add _ _
      rw [this]; exact ih1.add ih2
    | mul_X p1 z ih =>
      have hX : Continuous fun g : Matrix (Fin n) (Fin n) E × Matrix (Fin n) (Fin n) E =>
          ICCDL.cdMat g.1 g.2 z := by
        rcases z with ⟨bl, i, j0⟩
        cases bl
        · exact (continuous_apply j0).comp ((continuous_apply i).comp continuous_snd)
        · exact (continuous_apply j0).comp ((continuous_apply i).comp continuous_fst)
      have : (fun g : Matrix (Fin n) (Fin n) E × Matrix (Fin n) (Fin n) E =>
          MvPolynomial.eval₂ (Int.castRingHom E) (ICCDL.cdMat g.1 g.2) (p1 * MvPolynomial.X z)) =
          fun g => MvPolynomial.eval₂ (Int.castRingHom E) (ICCDL.cdMat g.1 g.2) p1 *
                   ICCDL.cdMat g.1 g.2 z :=
        funext fun _ => by rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      rw [this]; exact ih.mul hX
  have heq : {g : Matrix (Fin n) (Fin n) E × Matrix (Fin n) (Fin n) E |
      ∃ u : (Matrix (Fin n) (Fin n) E)ˣ, u ∈ Hv ∧ u.val = g.1 ∧ u.inv = g.2} =
      {g | g.1 * g.2 = 1} ∩ {g | g.2 * g.1 = 1} ∩
      (⋂ q ∈ S, {g | MvPolynomial.eval₂ (Int.castRingHom E) (ICCDL.cdMat g.1 g.2) q = 0}) ∩
      ((fun g : Matrix (Fin n) (Fin n) E × Matrix (Fin n) (Fin n) E =>
          jv.inv * g.1 * jv.val) ⁻¹' closure lcv) := by
    ext ⟨M1, M2⟩; constructor
    · rintro ⟨u, hu, rfl, rfl⟩
      have ⟨heqs, hlc⟩ := (hHv u).mp hu
      exact ⟨⟨⟨u.val_inv, u.inv_val⟩, Set.mem_iInter₂.mpr heqs⟩, hlc⟩
    · rintro ⟨⟨⟨h12, h21⟩, heqs⟩, hlc⟩
      refine ⟨⟨M1, M2, h12, h21⟩, (hHv _).mpr ⟨Set.mem_iInter₂.mp heqs, hlc⟩, rfl, rfl⟩
  rw [heq]
  exact (((isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)).inter
    (isClosed_biInter fun q _ => isClosed_eq (hcont_eval q) continuous_const)).inter
    (isClosed_closure.preimage ((continuous_const.mul continuous_fst).mul continuous_const))

private lemma step67_main_aux {n s : ℕ} {P : Type}
    (E : P → Type) [∀ v, Field (E v)] [∀ v, UniformSpace (E v)]
    [∀ v, IsTopologicalRing (E v)] [∀ v, T2Space (E v)]
    (O : ∀ v, Subring (E v)) (hO_open : ∀ v : P, IsOpen (O v : Set (E v)))
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (E v))ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hK : ∀ v (g : H v), g ∈ K v ↔
      ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v)
    (hH_closed : ∀ v : P, IsClosed {g : Matrix (Fin n) (Fin n) (E v) × Matrix (Fin n) (Fin n) (E v) |
      ∃ u : (Matrix (Fin n) (Fin n) (E v))ˣ, u ∈ H v ∧ u.val = g.1 ∧ u.inv = g.2})
    (C : ∀ v : P, Set (E v)) (hC_comp : ∀ v, IsCompact (C v)) (hC_sub : ∀ v, C v ⊆ (O v : Set (E v)))
    (hZC : let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
      ∀ (a : Subgroup.center A), (∀ v : P, a.val v ∈ K v) →
        ∀ v i j, (a.val v).val.val i j ∈ C v ∧ (a.val v).val.inv i j ∈ C v)
    (degFull : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite →*
      Multiplicative (Fin s → ℤ))
    (rat : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite → Prop)
    (hdeg_K : ∀ x, (∀ v : P, x v ∈ K v) → degFull x = 1)
    (hdeg_rat : ∀ b, rat b → degFull b = 1)
    (S_rep : Finset (Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite)))
    (hS_rep_deg : ∀ c ∈ S_rep, degFull c.val = 1)
    (hS_rep_decomp :
      let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
      ∀ a : Subgroup.center A, degFull a.val = 1 →
        ∃ (b r0 k : Subgroup.center A),
          r0 ∈ S_rep ∧ rat b.val ∧ (∀ v : P, k.val v ∈ K v) ∧ a = b * k * r0) :
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    ∃ m : ℕ,
      let Λ := Multiplicative (Fin m → ℤ)
      ∃ (deg : A →* Λ) (z : Λ →* Subgroup.center A) (T₀ : Set (Subgroup.center A)),
        IsLocallyConstant deg ∧
        (∀ b : A, rat b → deg b = 1) ∧
        (∀ x : A, (∀ v, x v ∈ K v) → deg x = 1) ∧
        Function.Injective (fun t : Λ => deg (z t).val) ∧
        IsCompact T₀ ∧ (∀ c ∈ T₀, deg c.val = 1) ∧
        ∀ a : Subgroup.center A, ∃ b c : Subgroup.center A, ∃ t : Λ,
          rat b.val ∧ c ∈ T₀ ∧ a = b * c * z t := by
  classical
  intro A
  let : CommMonoid ↥(Subgroup.center A) :=
    { (inferInstance : Monoid ↥(Subgroup.center A)) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val) }
  have hK_open : ∀ v : P, IsOpen (K v : Set (H v)) := fun v => by
    have hK_ind : Topology.IsInducing
        (fun g : H v => (g.val.val, g.val.inv) :
          H v → Matrix (Fin n) (Fin n) (E v) × Matrix (Fin n) (Fin n) (E v)) := by
      let eOp : (Matrix (Fin n) (Fin n) (E v))ᵐᵒᵖ ≃ₜ Matrix (Fin n) (Fin n) (E v) :=
        MulOpposite.opHomeomorph.symm
      have heq : (fun g : H v => (g.val.val, g.val.inv)) =
          (Prod.map id eOp) ∘ (Units.embedProduct (Matrix (Fin n) (Fin n) (E v))) ∘ Subtype.val :=
        funext fun _ => rfl
      rw [heq]
      exact (Homeomorph.prodCongr (Homeomorph.refl _) eOp).isInducing.comp
        ((Units.isInducing_embedProduct (M := Matrix (Fin n) (Fin n) (E v))).comp
          Topology.IsInducing.subtypeVal)
    let box : Set (Matrix (Fin n) (Fin n) (E v) × Matrix (Fin n) (Fin n) (E v)) :=
      {p | (∀ a b, p.1 a b ∈ O v) ∧ (∀ a b, p.2 a b ∈ O v)}
    have hbox_open : IsOpen box := by
      have h1 : IsOpen {M : Matrix (Fin n) (Fin n) (E v) | ∀ a b, M a b ∈ O v} := by
        have heq : {M : Matrix (Fin n) (Fin n) (E v) | ∀ a b, M a b ∈ O v} =
            ⋂ a : Fin n, ⋂ b : Fin n, (fun M : Matrix (Fin n) (Fin n) (E v) => M a b) ⁻¹' (O v : Set (E v)) := by
          ext M; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
          (hO_open v).preimage ((continuous_apply b).comp (continuous_apply a))
      exact h1.prod h1
    have heq : (K v : Set (H v)) = (fun g : H v => (g.val.val, g.val.inv)) ⁻¹' box := by
      ext g; exact ⟨fun h => ⟨fun a b => ((hK v g).mp h a b).1, fun a b => ((hK v g).mp h a b).2⟩,
        fun ⟨h1, h2⟩ => (hK v g).mpr fun a b => ⟨h1 a b, h2 a b⟩⟩
    rw [heq]; exact hbox_open.preimage hK_ind.continuous
  have hcont_mul_A : Continuous fun p : A × A => p.1 * p.2 := by
    rw [RestrictedProduct.continuous_dom_prod hK_open hK_open]
    intro T hT
    let AT := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) (Filter.principal T)
    have hcont_T : Continuous fun p : AT × AT => p.1 * p.2 :=
      RestrictedProduct.isEmbedding_coe_of_principal.continuous_iff.mpr (continuous_pi fun v =>
        ((RestrictedProduct.continuous_eval v).comp continuous_fst).mul
        ((RestrictedProduct.continuous_eval v).comp continuous_snd))
    exact (RestrictedProduct.continuous_inclusion (R := fun v => ↥(H v))
      (A := fun v => (K v : Set (H v))) hT).comp hcont_T
  have : ContinuousMul A := ⟨hcont_mul_A⟩
  have hKZ_comp : IsCompact {a : Subgroup.center A | ∀ v : P, a.val v ∈ K v} :=
    ICCDL.isCompact_integral_center (E := E) O hO_open C hC_comp hC_sub H K hK hH_closed hZC
  have hUK_open : IsOpen {x : A | ∀ v : P, x v ∈ K v} :=
    ICCDL.isOpen_integral_subgroup (E := E) O hO_open H K hK
  let degZ : Subgroup.center A →* Multiplicative (Fin s → ℤ) :=
    degFull.comp (Subgroup.center A).subtype
  let LZ : AddSubgroup (Fin s → ℤ) :=
    { carrier := {x | Multiplicative.ofAdd x ∈ degZ.range},
      zero_mem' := ⟨1, map_one _⟩, add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩,
      neg_mem' := fun ⟨a, ha⟩ => ⟨a⁻¹, by rw [map_inv, ha]; rfl⟩ }
  obtain ⟨m, vB, ι, hvB_mem, hvB_span, hproj_inj, _⟩ := ICCDL.free_subgroup_proj LZ
  choose z_gen hz_gen using fun k : Fin m => hvB_mem k
  let Λ := Multiplicative (Fin m → ℤ)
  let deg : A →* Λ :=
    { toFun := fun x => Multiplicative.ofAdd fun l : Fin m => Multiplicative.toAdd (degFull x) (ι l)
      map_one' := by ext l; change Multiplicative.toAdd (degFull 1) (ι l) = 0; simp [map_one]
      map_mul' := fun x y => by
        ext l
        change Multiplicative.toAdd (degFull (x * y)) (ι l) =
          Multiplicative.toAdd (degFull x) (ι l) + Multiplicative.toAdd (degFull y) (ι l)
        rw [map_mul]; rfl }
  let z : Λ →* Subgroup.center A :=
    { toFun := fun t => ∏ k : Fin m, z_gen k ^ Multiplicative.toAdd t k
      map_one' := by simp
      map_mul' := fun t1 t2 => by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ => by
          rw [← zpow_add]; rfl }
  have hdegZ_z : ∀ t : Λ, Multiplicative.toAdd (degFull (z t).val) =
      ∑ k : Fin m, Multiplicative.toAdd t k • vB k := fun t => by
    change Multiplicative.toAdd (degZ (∏ k : Fin m, z_gen k ^ Multiplicative.toAdd t k)) = _
    rw [map_prod]
    funext α
    have hadd : ∀ (t0 : Finset (Fin m)) (f : Fin m → Multiplicative (Fin s → ℤ)),
        Multiplicative.toAdd (∏ k ∈ t0, f k) α = ∑ k ∈ t0, Multiplicative.toAdd (f k) α := by
      intro t0 f; induction t0 using Finset.induction_on with
      | empty => simp
      | @insert x t0 hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx]
        change Multiplicative.toAdd (f x) α + Multiplicative.toAdd (∏ k ∈ t0, f k) α = _
        rw [ih]
    rw [hadd, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zpow, hz_gen k]; rfl
  let T₀ : Set (Subgroup.center A) :=
    ⋃ r0 ∈ S_rep, (fun k : Subgroup.center A => k * r0) '' {k : Subgroup.center A | ∀ v : P, k.val v ∈ K v}
  refine ⟨m, deg, z, T₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let U : Set A := (fun y : A => x⁻¹ * y) ⁻¹' {u : A | ∀ v : P, u v ∈ K v}
    have hU_open : IsOpen U := hUK_open.preimage (continuous_const.mul continuous_id)
    have hxU : x ∈ U := fun v => by
      change (x⁻¹ * x) v ∈ K v; rw [inv_mul_cancel]; exact (K v).one_mem
    refine Filter.mem_of_superset (hU_open.mem_nhds hxU) ?_
    intro y hy
    change deg y = deg x
    have hy_eq : y = x * (x⁻¹ * y) := by group
    rw [hy_eq, map_mul, show deg (x⁻¹ * y) = 1 from by
      ext l; change Multiplicative.toAdd (degFull (x⁻¹ * y)) (ι l) = 0; rw [hdeg_K _ hy]; rfl, mul_one]
  · intro b0 hb0; ext l
    change Multiplicative.toAdd (degFull b0) (ι l) = 0; rw [hdeg_rat b0 hb0]; rfl
  · intro x hx; ext l
    change Multiplicative.toAdd (degFull x) (ι l) = 0; rw [hdeg_K x hx]; rfl
  · intro t1 t2 ht
    apply Multiplicative.toAdd.injective
    apply hproj_inj
    funext l
    have hl := congrFun (congrArg Multiplicative.toAdd ht) l
    change Multiplicative.toAdd (degFull (z t1).val) (ι l) =
      Multiplicative.toAdd (degFull (z t2).val) (ι l) at hl
    rw [hdegZ_z t1, hdegZ_z t2] at hl
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hl
  · exact S_rep.isCompact_biUnion fun r0 _ =>
      hKZ_comp.image (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const)
        fun k => (Subgroup.center A).mul_mem k.property r0.property)
  · rintro c hc
    obtain ⟨r0, hr0, k, hk, rfl⟩ := Set.mem_iUnion₂.mp hc
    ext l
    change Multiplicative.toAdd (degFull (k.val * r0.val)) (ι l) = 0
    rw [map_mul, hdeg_K k.val hk, hS_rep_deg r0 hr0, mul_one]; rfl
  · intro a
    obtain ⟨t, ht⟩ := hvB_span (Multiplicative.toAdd (degZ a)) ⟨a, rfl⟩
    let a0 : Subgroup.center A := a * (z (Multiplicative.ofAdd t))⁻¹
    have ha0_deg : degFull a0.val = 1 := by
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (degFull (a.val * (z (Multiplicative.ofAdd t)).val⁻¹)) = 0
      rw [map_mul, map_inv]
      change Multiplicative.toAdd (degZ a) - Multiplicative.toAdd (degFull (z (Multiplicative.ofAdd t)).val) = 0
      rw [hdegZ_z, toAdd_ofAdd, ht, sub_self]
    obtain ⟨b0, r0, k0, hr0, hb0_rat, hk0_K, ha0_eq⟩ := hS_rep_decomp a0 ha0_deg
    refine ⟨b0, k0 * r0, Multiplicative.ofAdd t, hb0_rat,
      Set.mem_iUnion₂.mpr ⟨r0, hr0, k0, hk0_K, rfl⟩, ?_⟩
    calc a = a0 * z (Multiplicative.ofAdd t) := by dsimp [a0]; group
      _ = (b0 * k0 * r0) * z (Multiplicative.ofAdd t) := by rw [ha0_eq]
      _ = b0 * (k0 * r0) * z (Multiplicative.ofAdd t) := by group

private lemma steps123_aux (p n r : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hn : 0 < n)
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (ICCDL.cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (hσ_open : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hd_loc : IsLocallyConstant d)
    (hsep_tw : ∀ g x, x ∈ G → (∀ i j, IsSeparable F (x.val i j)) →
      ∀ i j, IsSeparable F (((d g).val.val * (Matrix.of fun i j => g (x.val (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv) i j))
    (hcoc : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val *
        (Matrix.of fun u v => h (x.val (σ h⁻¹ u) (σ h⁻¹ v))) *
        (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (hcomap : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hj : ∀ v, ∀ q ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion)
      (ICCDL.cdMat (j v).val (j v).inv) q = 0)
    (hH' : let inc := fun v (x : AlgebraicClosure F) =>
             (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
           let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
             (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
             (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
           ∀ v g, g ∈ H v ↔
             (∀ q ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion) (ICCDL.cdMat g.val g.inv) q = 0) ∧
             (j v).inv * g.val * (j v).val ∈ closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
               ∃ y, (∀ i j0, IsSeparable F (y i j0)) ∧ (∀ g0, tw g0 y = y) ∧
                 ∀ i j0, a i j0 = inc v (y i j0)}) :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := fun v : P => (V v).valuation.Completion
    let inc := fun v (x : B) => (↑(WithVal.toVal (V v).valuation x) : E v)
    let tw := fun (g : Γ) (x : Matrix (Fin n) (Fin n) B) =>
      (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    ∃ L : IntermediateField F B,
      FiniteDimensional F L ∧ IsGalois F L ∧
      (∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1) ∧
      ∀ (a : Subgroup.center A) (v : P),
        ∃ t0 : Fin r → (E v)ˣ,
          (a.val v).val.val = TcV.T w t0 ∧
          (∀ d' ∈ D, TcV.ev t0 d'.1 = 1) ∧
          (a.val v).val.val ∈ closure {M : Matrix (Fin n) (Fin n) (E v) |
            ∃ x, (∀ i j, IsSeparable F (x i j)) ∧ (∀ g, tw g x = x) ∧
              ∀ i j, M i j = inc v (x i j)} := by
  classical
  let B := AlgebraicClosure F
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  have : CharP B p := charP_of_injective_algebraMap (algebraMap F B).injective p
  let : Algebra (RatFunc (ICCDL.constSubfield p F)) F := (ICCDL.constRatFuncHom p F).toAlgebra
  let hkF := ICCDL.isGlobalFunctionField_constSubfield p F
  obtain ⟨mB, b, K₁, hK₁F, hK₁Fin, hK₁Alg, hK₁Sep, hK₁Norm, hb_li, _, _, hb_span_all, hb_K1⟩ :=
    ICCDL.zmod_span_basis p n hS
  let : Field K₁ := hK₁F
  let : Fintype K₁ := hK₁Fin
  let : Algebra (ZMod p) K₁ := hK₁Alg
  let : Algebra.IsSeparable (ZMod p) K₁ := hK₁Sep
  let : Normal (ZMod p) K₁ := hK₁Norm
  obtain ⟨L, hLFin, hLGal, hL_fix, e, he_L, he_sep, he_fix, _, Cmat, he_eq⟩ :=
    ICCDL.exists_splitting_and_twisted_basis p n F S G d σ hS hσ_open hσ_G hd_loc hsep_tw hcoc
      mB b hb_li K₁ hb_K1 (fun E0 _ _ g hg => (hb_span_all E0 g hg).1)
  let : FiniteDimensional F L := hLFin
  let : IsGalois F L := hLGal
  refine ⟨L, hLFin, hLGal, hL_fix, fun a v => ?_⟩
  have hZ_v : a.val v ∈ Subgroup.center (H v) := by
    refine Subgroup.mem_center_iff.mpr fun hv => ?_
    let xA : A := ⟨fun u => if h : u = v then h ▸ hv else 1,
      Filter.eventually_cofinite.mpr ((Set.finite_singleton v).subset fun u hu => by
        by_contra hne
        apply hu
        have hne' : u ≠ v := by simpa using hne
        simp [hne', (K u).one_mem])⟩
    have hcomm := congrArg (fun z : A => z v) (Subgroup.mem_center_iff.mp a.property xA)
    have hxAv : xA v = hv := by change (if h : v = v then h ▸ hv else 1) = hv; simp
    change xA v * a.val v = a.val v * xA v at hcomm
    rwa [hxAv] at hcomm
  exact ICCDL.center_of_H_v p n r F S w D G d σ hn hS hmd hσ_G (ICCDL.placeEquiv hkF v) (V v)
    (hcomap v) mB b hb_li K₁ hb_K1 hb_span_all L e he_L he_sep he_fix Cmat he_eq (j v) (hj v)
    (H v) (hH' v) ⟨a.val v, hZ_v⟩

private lemma steps45_aux (p n r : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (ICCDL.cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hcoc : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val *
        (Matrix.of fun u v => h (x.val (σ h⁻¹ u) (σ h⁻¹ v))) *
        (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (hcomap : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hj : ∀ v, ∀ q ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion)
      (ICCDL.cdMat (j v).val (j v).inv) q = 0)
    (hH' : let inc := fun v (x : AlgebraicClosure F) =>
             (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
           let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
             (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
             (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
           ∀ v g, g ∈ H v ↔
             (∀ q ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion) (ICCDL.cdMat g.val g.inv) q = 0) ∧
             (j v).inv * g.val * (j v).val ∈ closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
               ∃ y, (∀ i j0, IsSeparable F (y i j0)) ∧ (∀ g0, tw g0 y = y) ∧
                 ∀ i j0, a i j0 = inc v (y i j0)})
    (hK : let O := fun v => (Valued.v (R := (V v).valuation.Completion)).valuationSubring
          ∀ v (g : H v), g ∈ K v ↔
            ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (hL_fix : ∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1)
    (hZ_loc : let inc := fun v (x : AlgebraicClosure F) =>
                (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
              let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
                (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
                (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
              let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
              ∀ (a : Subgroup.center A) (v),
                ∃ t0 : Fin r → ((V v).valuation.Completion)ˣ,
                  (a.val v).val.val = TcV.T w t0 ∧
                  (∀ d' ∈ D, TcV.ev t0 d'.1 = 1) ∧
                  (a.val v).val.val ∈ closure {M : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
                    ∃ x, (∀ i j, IsSeparable F (x i j)) ∧ (∀ g, tw g x = x) ∧
                      ∀ i j, M i j = inc v (x i j)}) :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := fun v : P => (V v).valuation.Completion
    let O := fun v : P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x : B) => (↑(WithVal.toVal (V v).valuation x) : E v)
    let tw := fun (g : Γ) (x : Matrix (Fin n) (Fin n) B) =>
      (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let rat := fun x : A => ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧
      ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b => inc v (y a b)) * (j v).inv
    ∃ (s : ℕ) (degFull : A →* Multiplicative (Fin s → ℤ))
      (C : ∀ v : P, Set (E v)) (S_rep : Finset (Subgroup.center A)),
      (∀ x, (∀ v : P, x v ∈ K v) → degFull x = 1) ∧
      (∀ b, rat b → degFull b = 1) ∧
      (∀ v, IsCompact (C v)) ∧
      (∀ v, C v ⊆ (O v : Set (E v))) ∧
      (∀ (a : Subgroup.center A), (∀ v : P, a.val v ∈ K v) →
        ∀ v i j, (a.val v).val.val i j ∈ C v ∧ (a.val v).val.inv i j ∈ C v) ∧
      (∀ c ∈ S_rep, degFull c.val = 1) ∧
      (∀ a : Subgroup.center A, degFull a.val = 1 →
        ∃ (b r0 k : Subgroup.center A),
          r0 ∈ S_rep ∧ rat b.val ∧ (∀ v : P, k.val v ∈ K v) ∧ a = b * k * r0) := by
  classical
  let Γ := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F
  obtain ⟨s, O_orb, χ, γ, degFull, hO_mem, hO_cover_set, hO_inv, hO_ne, hγ_bd, hval_F,
    _, hχ_val_zpow, hχ_T, hdeg_eq, hdeg_K, hdeg_rat⟩ :=
    ICCDL.orbit_degFull p n r F S w D G d σ V hS hmd hσ_G hcomap j H K hj hH' hK
  have hO_cover : ∀ i : Fin n, ∃ α : Fin s, i ∈ O_orb α := by
    intro i
    let Oi : Finset (Fin n) := Finset.univ.filter fun j0 => ∃ g : Γ, w (σ g i) - w j0 ∈ ICCDL.qSat D
    obtain ⟨α, hα⟩ := hO_cover_set Oi (List.mem_dedup.mpr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    refine ⟨α, ?_⟩
    rw [hα]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, 1, by simp⟩
  have hO_trans : ∀ α i j0, i ∈ O_orb α → j0 ∈ O_orb α →
      ∃ g : Γ, w (σ g i) - w j0 ∈ ICCDL.qSat D := by
    intro α i j0 hi hj0
    obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (hO_mem α)
    rw [← hi0] at hi hj0
    obtain ⟨gi, hgi⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨gj, hgj⟩ := (Finset.mem_filter.mp hj0).2
    refine ⟨gj * gi⁻¹, ?_⟩
    have hgi' : w i - w (σ gi i0) ∈ ICCDL.qSat D := by
      simpa [neg_sub] using (ICCDL.qSat D).neg_mem hgi
    have h1 := ICCDL.sigma_preserves_qSat p n r F hS hmd σ hσ_G (gj * gi⁻¹) hgi'
    have h2 : w (σ (gj * gi⁻¹) i) - w (σ gj i0) ∈ ICCDL.qSat D := by
      simpa [map_mul, map_inv, Equiv.Perm.mul_apply] using h1
    simpa [sub_add_sub_cancel] using (ICCDL.qSat D).add_mem h2 hgj
  obtain ⟨C, S_rep, hC_comp, hC_sub, hZC, hS_rep_deg, hS_rep_decomp⟩ :=
    ICCDL.center_compact_and_finite_cosets p n r F S w D G d σ V hS hmd hσ_G hcoc hcomap
      j H K hj hH' hK L hL_fix hZ_loc O_orb χ γ degFull hO_inv hO_ne hO_cover hO_trans
      hγ_bd hval_F hχ_T hχ_val_zpow hdeg_eq
  exact ⟨s, degFull, C, S_rep, hdeg_K, hdeg_rat, hC_comp, hC_sub, hZC, hS_rep_deg, hS_rep_decomp⟩

private lemma steps15_main_aux (p n r : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hn : 0 < n)
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (ICCDL.cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (hσ_open : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hd_loc : IsLocallyConstant d)
    (hsep_tw : ∀ g x, x ∈ G → (∀ i j, IsSeparable F (x.val i j)) →
      ∀ i j, IsSeparable F (((d g).val.val * (Matrix.of fun i j => g (x.val (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv) i j))
    (hcoc : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val *
        (Matrix.of fun u v => h (x.val (σ h⁻¹ u) (σ h⁻¹ v))) *
        (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (hcomap : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hj : ∀ v, ∀ q ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion)
      (ICCDL.cdMat (j v).val (j v).inv) q = 0)
    (hH' : let inc := fun v (x : AlgebraicClosure F) =>
             (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
           let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
             (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
             (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
           ∀ v g, g ∈ H v ↔
             (∀ q ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion) (ICCDL.cdMat g.val g.inv) q = 0) ∧
             (j v).inv * g.val * (j v).val ∈ closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
               ∃ y, (∀ i j0, IsSeparable F (y i j0)) ∧ (∀ g0, tw g0 y = y) ∧
                 ∀ i j0, a i j0 = inc v (y i j0)})
    (hK : let O := fun v => (Valued.v (R := (V v).valuation.Completion)).valuationSubring
          ∀ v (g : H v), g ∈ K v ↔
            ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v) :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := fun v : P => (V v).valuation.Completion
    let inc := fun v (x : B) => (↑(WithVal.toVal (V v).valuation x) : E v)
    let tw := fun (g : Γ) (x : Matrix (Fin n) (Fin n) B) =>
      (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let rat := fun x : A => ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧
      ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b => inc v (y a b)) * (j v).inv
    ∃ m : ℕ,
      let Λ := Multiplicative (Fin m → ℤ)
      ∃ (deg : A →* Λ) (z : Λ →* Subgroup.center A) (T₀ : Set (Subgroup.center A)),
        IsLocallyConstant deg ∧
        (∀ b : A, rat b → deg b = 1) ∧
        (∀ x : A, (∀ v, x v ∈ K v) → deg x = 1) ∧
        Function.Injective (fun t : Λ => deg (z t).val) ∧
        IsCompact T₀ ∧ (∀ c ∈ T₀, deg c.val = 1) ∧
        ∀ a : Subgroup.center A, ∃ b c : Subgroup.center A, ∃ t : Λ,
          rat b.val ∧ c ∈ T₀ ∧ a = b * c * z t := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  let O := fun v : P => (Valued.v (R := E v)).valuationSubring
  let inc := fun v (x : B) => (↑(WithVal.toVal (V v).valuation x) : E v)
  let tw := fun (g : Γ) (x : Matrix (Fin n) (Fin n) B) =>
    (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let rat := fun x : A => ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧
    ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b => inc v (y a b)) * (j v).inv
  obtain ⟨L, hLFin, hLGal, hL_fix, hZ_loc⟩ :=
    steps123_aux p n r F S w D G d V σ hn hS hmd hσ_open hσ_G hd_loc hsep_tw hcoc hcomap j H K hj hH'
  let : FiniteDimensional F L := hLFin
  let : IsGalois F L := hLGal
  obtain ⟨s, degFull, C, S_rep, hdeg_K, hdeg_rat, hC_comp, hC_sub, hZC, hS_rep_deg, hS_rep_decomp⟩ :=
    steps45_aux p n r F S w D G d V σ hS hmd hσ_G hcoc hcomap j H K hj hH' hK L hL_fix hZ_loc
  have hO_open : ∀ v : P, IsOpen ((O v).toSubring : Set (E v)) := fun v =>
    Valued.isOpen_integer (R := E v)
  have hH_closed : ∀ v : P, IsClosed {g : Matrix (Fin n) (Fin n) (E v) × Matrix (Fin n) (Fin n) (E v) |
      ∃ u : (Matrix (Fin n) (Fin n) (E v))ˣ, u ∈ H v ∧ u.val = g.1 ∧ u.inv = g.2} := fun v =>
    hH_closed_single_aux (E v) S (j v) (H v) _ (fun g =>
      (hH' v g).trans (and_congr (forall₂_congr fun _ _ => by convert Iff.rfl) Iff.rfl))
  exact @step67_main_aux n s P E (fun v => inferInstance) (fun v => inferInstance)
    (fun v => inferInstance) (fun v => inferInstance) (fun v => (O v).toSubring) hO_open H K hK
    hH_closed C hC_comp hC_sub hZC degFull rat hdeg_K hdeg_rat S_rep hS_rep_deg hS_rep_decomp

theorem Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice : (by
  classical
  exact
∀ (p n r:ℕ) [Fact p.Prime] (F:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F],
  let I:=Fin n
  let J:=Fin r
  let X:=J→ ℤ
  let M:=fun R:Type=>Matrix I I R
  let pr:=fun a b:X=>∑ i,a i*b i
  let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i^x i
  let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ)=>
  Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let cd:=fun {R:Type} (a b:M R) (i:Z)=>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0∧
  (∀i j,t i j≠0→ m i - m j=a)∧
∀f:MvPolynomial Z R,(∀x∈H,MvPolynomial.eval (cd x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (cd (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (cd t (-t) i)) f).coeff 1=0
  let md:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→ X) (D:Finset (X×X))=>
  let vn:=fun f:MvPolynomial Z R=>
∀g∈G,MvPolynomial.eval (cd g.val g.inv) f=0
  let rt:=fun a:X=>a≠0∧∃A,pin G w a A
  (∀f h,vn (f*h)→ vn f∨vn h)∧
  (∀g:(M R)ˣ,(∀f,vn f→ MvPolynomial.eval (cd g.val g.inv) f=0)→ g∈G)∧
  (∀N:Subgroup G,N.Normal→ (∀g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
  (∀a:X,∃e:I→ ℤ,∀j,a j=∑ i,e i*w i j)∧
  (∀t:(J→ Rˣ),∃g∈G,g.val=T w t)∧
  (∀g∈G,(∀t:(J→ Rˣ),Commute g.val (T w t))→∃t,g.val=T w t)∧
  (∀a b:X,(a,b)∈D↔rt a∧pr a b=2∧
∃g∈G,∀t:(J→ Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
∀(S:Set (MvPolynomial Z ℤ)) (w:I→ X) (D:Finset (X×X))
  (G:Subgroup (M B)ˣ) (d:Γ→ G)
  (V:P→ ValuationSubring B) (σ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j=>
  g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
  let sep:=fun x:M B=>∀i j,IsSeparable F (x i j)
  let ds:=fun (e:Γ→ G) x=>sep x∧∀g,tw (e g) g x=x
  let lc:=fun e v=>closure {a:M (E v) | ∃b,ds e b∧∀i j,a i j=inc v (b i j)}
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  0 < n→ (∀g,g∈G↔eqs g)→ md B G w D→
  IsOpen (σ.ker:Set Γ)→
  (∀g:Γ,∀x∈G,∃y∈G,∀i j,y.val (σ g i) (σ g j)=x.val i j)→
  IsLocallyConstant d→
  (∀g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))→
  (∀g h,∀x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))→
  (∀v,(V v).comap (algebraMap F B)=v.val)→
∀(j:∀v,(M (E v))ˣ) (H:∀v,Subgroup (M (E v))ˣ) (K:∀v,Subgroup ↥(H v)),
  (∀v,eqs (j v))→
  (∀ᶠ v in Filter.cofinite,∀a b,(j v).val a b∈O v∧(j v).inv a b∈O v)→
  (∀v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈lc d v)→
  (∀v,∀g:H v,g∈K v↔∀a b,g.val.val a b∈O v∧g.val.inv a b∈O v)→
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃y,ds d y∧∀v,
  (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
  ∃ m:ℕ,
  let Λ:=Multiplicative (Fin m → ℤ)
  ∃ (deg:A →* Λ) (z:Λ →* Subgroup.center A) (T₀:Set (Subgroup.center A)),
  IsLocallyConstant deg ∧
  (∀ b:A,rat b → deg b=1) ∧
  (∀ x:A,(∀ v,x v ∈ K v) → deg x=1) ∧
  Function.Injective (fun t:Λ => deg (z t).val) ∧
  IsCompact T₀ ∧ (∀ c∈T₀,deg c.val=1) ∧
  ∀ a:Subgroup.center A, ∃ b c:Subgroup.center A, ∃ t:Λ,
    rat b.val ∧ c∈T₀ ∧ a=b*c*z t) := by
  classical
  intro p n r _ F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w D G d V σ _ _ _ _ _ _ _ _
    hn hS hmd hσ_open hσ_G hd_loc hsep_tw hcoc hcomap
    j H K hj _ hH hK
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  let O := fun v : P => (Valued.v (R := E v)).valuationSubring
  let inc := fun v (x : B) => (↑(WithVal.toVal (V v).valuation x) : E v)
  let tw := fun (g : Γ) (x : Matrix (Fin n) (Fin n) B) =>
    (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let rat := fun x : A => ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧
    ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b => inc v (y a b)) * (j v).inv
  have hH' : ∀ v g, g ∈ H v ↔
      (∀ q ∈ S, MvPolynomial.eval₂ (Int.castRingHom (E v)) (ICCDL.cdMat g.val g.inv) q = 0) ∧
      (j v).inv * g.val * (j v).val ∈ closure {a : Matrix (Fin n) (Fin n) (E v) |
        ∃ y, (∀ i j0, IsSeparable F (y i j0)) ∧ (∀ g0, tw g0 y = y) ∧
          ∀ i j0, a i j0 = inc v (y i j0)} :=
    fun v g => by
      refine (hH v g).trans (and_congr ?_ ?_)
      · refine forall₂_congr fun q _ => ?_
        convert Iff.rfl using 2
        exact congrArg (fun f => MvPolynomial.eval₂ (Int.castRingHom (E v)) f q)
          (cdMat_eq_aux g.val g.inv).symm
      · exact Iff.of_eq (congrArg (fun S0 => (j v).inv * g.val * (j v).val ∈ closure S0)
          (Set.ext fun a => by
            constructor
            · rintro ⟨y, ⟨h1, h2⟩, h3⟩; exact ⟨y, h1, h2, h3⟩
            · rintro ⟨y, h1, h2, h3⟩; exact ⟨y, ⟨h1, h2⟩, h3⟩))
  obtain ⟨m, deg, z, T₀, h1, h2, h3, h4, h5, h6, h7⟩ :=
    steps15_main_aux p n r F S w D G d V σ hn
      (fun g => (hS g).trans (forall₂_congr fun q _ => by
        convert Iff.rfl using 2
        exact congrArg (fun f => MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) f q)
          (cdMat_eq_aux g.val g.inv).symm))
      hmd hσ_open hσ_G hd_loc hsep_tw hcoc hcomap j H K
      (fun v q hq => by
        have h0 := hj v q hq
        convert h0 using 2
        exact cdMat_eq_aux (j v).val (j v).inv)
      hH' hK
  exact ⟨m, deg, z, T₀,
    by exact h1,
    fun b ⟨y, ⟨hs, hf⟩, hv⟩ => h2 b ⟨y, hs, hf, hv⟩,
    by exact h3,
    by exact h4,
    by exact h5,
    by exact h6,
    fun a => by
      obtain ⟨b, c, t, ⟨y, hs, hf, hv⟩, hc, heq⟩ := h7 a
      exact ⟨b, c, t, ⟨y, ⟨hs, fun g0 => by convert hf g0⟩, fun v => by convert hv v⟩, hc, heq⟩⟩
