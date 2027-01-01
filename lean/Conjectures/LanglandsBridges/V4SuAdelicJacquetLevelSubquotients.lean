import Mathlib
import Conjectures.LanglandsBridges.AdelicSmoothJointTail

namespace Jac4

theorem orth {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (K : Subgroup G)
    (ρ : Representation ℂ G W) (S M : Submodule ℂ W) (hK : IsCompact (K : Set G))
    (hl : ∀ w : W, IsLocallyConstant (fun g => ρ g w)) (hi : ∀ g w, ‖ρ g w‖ = ‖w‖)
    (hm : ∀ w, w ∈ M ↔ ∀ k ∈ K, ρ k w = w) (hf : FiniteDimensional ℂ M)
    (hs : ∀ g, ∀ w ∈ S, ρ g w ∈ S) :
    (∀ g, ∀ w ∈ Sᗮ, ρ g w ∈ Sᗮ) ∧ ∀ m ∈ M, ∃ y ∈ S, y ∈ M ∧ m - y ∈ Sᗮ := by
  classical
  have hip (g : G) (u v : W) : inner ℂ (ρ g u) (ρ g v) = inner ℂ u v :=
    (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (ρ g)).mp (hi g) u v
  have hmul (a b : G) (w : W) : ρ a (ρ b w) = ρ (a*b) w := by
    simp only [map_mul, Module.End.mul_apply]
  have hcancel (g : G) (w : W) : ρ g (ρ g⁻¹ w) = w := by
    simp only [hmul, mul_inv_cancel, map_one, Module.End.one_apply]
  constructor
  · intro g w hw
    apply (S.mem_orthogonal _).mpr
    intro u hu
    have ht := hip g (ρ g⁻¹ u) w
    rw [hcancel] at ht
    exact ht.trans ((S.mem_orthogonal _).mp hw _ (hs _ u hu))
  · intro m hm'
    letI : FiniteDimensional ℂ M := hf
    obtain ⟨y, hy, hp⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := S ⊓ M) m
    refine ⟨y, hy.1, hy.2, (S.mem_orthogonal _).mpr ?_⟩
    intro u hu
    have hz : m - y ∈ M := M.sub_mem hm' hy.2
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hfin : (Set.range fun k : K => ρ k.val u).Finite :=
      ((hl u).comp_continuous continuous_subtype_val).range_finite
    let T := hfin.toFinset
    have hT (v : W) : v ∈ T ↔ ∃ k : K, ρ k.val u = v := hfin.mem_toFinset
    have hne : T.Nonempty := ⟨ρ (1 : K).val u, (hT _).mpr ⟨1, rfl⟩⟩
    have hact (g : G) (hg : g ∈ K) (v : W) (hv : v ∈ T) : ρ g v ∈ T := by
      obtain ⟨k, rfl⟩ := (hT v).mp hv
      exact (hT _).mpr ⟨⟨g * k.val, K.mul_mem hg k.property⟩, (hmul g k.val u).symm⟩
    have hsum : (∑ v ∈ T, v) ∈ S ⊓ M := by
      constructor
      · apply S.sum_mem
        intro v hv
        obtain ⟨k, rfl⟩ := (hT v).mp hv
        exact hs _ u hu
      · apply (hm _).mpr
        intro g hg
        rw [map_sum]
        refine Finset.sum_nbij' (ρ g) (ρ g⁻¹) (hact g hg) (hact g⁻¹ (K.inv_mem hg))
          ?_ (fun v _ => hcancel g v) (fun _ _ => rfl)
        intro v _
        simpa only [inv_inv] using hcancel g⁻¹ v
    have hzero := ((S ⊓ M).mem_orthogonal _).mp hp _ hsum
    rw [sum_inner] at hzero
    have hc : (∑ v ∈ T, inner ℂ v (m-y)) = ∑ _v ∈ T, inner ℂ u (m-y) := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨k, rfl⟩ := (hT v).mp hv
      have ht := hip k.val u (m-y)
      rw [(hm _).mp hz k.val k.property] at ht
      exact ht
    rw [hc, Finset.sum_const, nsmul_eq_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left
      (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne')

end Jac4

namespace Jac4

private theorem reps {H A : Type} [Group H] (D : H → A) (hf : (Set.range D).Finite)
    (hd : ∀ a b, D a = D b → ∀ n, D (a * n) = D (b * n)) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (r : I → H),
      ∀ n : H, ∃ σ : Equiv.Perm I, ∀ i, D (r i * n) = D (r (σ i)) := by
  classical
  let I := Set.range D
  let r (i : I) : H := i.property.choose
  have hr (i : I) : D (r i) = i.val := i.property.choose_spec
  let tr (n : H) (i : I) : I := ⟨D (r i * n), _, rfl⟩
  have ht (n : H) (i : I) : D (r (tr n i)) = D (r i * n) := hr _
  have hinv (n : H) (i : I) : tr n⁻¹ (tr n i) = i := by
    apply Subtype.ext
    change D (r (tr n i) * n⁻¹) = i.val
    rw [hd _ _ (ht n i), mul_inv_cancel_right, hr]
  refine ⟨I, hf.fintype, ⟨⟨D 1, 1, rfl⟩⟩, r, fun n => ?_⟩
  exact ⟨⟨tr n, tr n⁻¹, hinv n, fun i => by simpa only [inv_inv] using hinv n⁻¹ i⟩,
    fun i => (ht n i).symm⟩

theorem kill {G W V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (N : Subgroup G) (θ : N →* ℂˣ) (ρ : Representation ℂ G W) (q : W →ₗ[ℂ] V)
    (hl : ∀ w : W, IsLocallyConstant (fun g => ρ g w)) (hθ : IsLocallyConstant θ)
    (hd : ∀ T : Finset N, ∃ H : Subgroup N, IsCompact (H : Set N) ∧ ∀ n ∈ T, n ∈ H)
    (x : W)
    (hx : x ∈ Submodule.span ℂ {r : W | ∃ (n : N) (w : W),
       r = ρ n.val w - (θ n : ℂ) • w})
    (hqx : ∀ n : N, q (ρ n.val x) = (θ n : ℂ) • q x) : q x = 0 := by
  classical
  have cert : ∃ T : Finset (N × W), ∀ L : W →ₗ[ℂ] V,
      (∀ p ∈ T, L (ρ p.1.val p.2) = (θ p.1 : ℂ) • L p.2) → L x = 0 := by
    clear hqx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, w, rfl⟩ := hy
      refine ⟨{(n,w)}, fun L h => ?_⟩
      rw [map_sub, map_smul, sub_eq_zero]
      exact h (n,w) (Finset.mem_singleton_self _)
    | zero => exact ⟨∅, fun L _ => map_zero L⟩
    | add a b _ _ ha hb =>
      obtain ⟨S, hS⟩ := ha
      obtain ⟨T, hT⟩ := hb
      refine ⟨S ∪ T, fun L h => ?_⟩
      rw [map_add, hS L (fun p hp => h p (Finset.mem_union_left _ hp)),
        hT L (fun p hp => h p (Finset.mem_union_right _ hp)), add_zero]
    | smul a b _ hb =>
      obtain ⟨T, hT⟩ := hb
      exact ⟨T, fun L h => by rw [map_smul, hT L h, smul_zero]⟩
  obtain ⟨T, hT⟩ := cert
  obtain ⟨H, hH, hmem⟩ := hd (T.image Prod.fst)
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let R (h : H) := ρ h.val.val
  have hmul (a b : H) (w : W) : R (a*b) w = R a (R b w) := by
    change ρ (a.val.val * b.val.val) w = _
    rw [map_mul]
    rfl
  have hloc (w : W) : IsLocallyConstant (fun h : H => R h w) :=
    (hl w).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
  let S : Set W := ⋃ p : ↥T, Set.range (fun h : H => R h p.val.2)
  have hS : S.Finite := Set.finite_iUnion fun p => (hloc p.val.2).range_finite
  let : Fintype S := hS.fintype
  have hst (n : H) (w : S) : R n w.val ∈ S := by
    obtain ⟨p, a, ha⟩ := Set.mem_iUnion.mp w.property
    exact Set.mem_iUnion.mpr ⟨p, n*a, (hmul n a p.val.2).trans (congrArg (R n) ha)⟩
  let D (a : H) := (θ a.val, fun w : S => R a w.val)
  have hD : IsLocallyConstant D :=
    (hθ.comp_continuous continuous_subtype_val).prodMk
      (LocallyConstant.unflip (fun w : S => ⟨_, hloc w.val⟩)).isLocallyConstant
  have heq (a b : H) (h : D a = D b) (n : H) : D (a*n) = D (b*n) := by
    have h₁ : θ a.val = θ b.val := congrArg Prod.fst h
    refine Prod.ext ?_ (funext fun w => ?_)
    · change θ (a.val * n.val) = θ (b.val * n.val)
      rw [map_mul, map_mul, h₁]
    · change R (a*n) w.val = R (b*n) w.val
      rw [hmul, hmul]
      exact congrFun (congrArg Prod.snd h) ⟨_, hst n w⟩
  obtain ⟨I, inst, ne, r, hr⟩ := reps D hD.range_finite heq
  let L : W →ₗ[ℂ] V := ∑ i : I, ((θ (r i).val : ℂ)⁻¹) • q.comp (R (r i))
  have app (w : W) : L w = ∑ i : I, ((θ (r i).val : ℂ)⁻¹) • q (R (r i) w) := by
    simp [L, LinearMap.sum_apply]
  have hz : L x = 0 := by
    apply hT
    intro p hp
    let n : H := ⟨p.1, hmem _ (Finset.mem_image_of_mem Prod.fst hp)⟩
    have hw : p.2 ∈ S := Set.mem_iUnion.mpr ⟨⟨p,hp⟩, 1, by simp [R]⟩
    obtain ⟨σ, hσ⟩ := hr n
    rw [app, app, Finset.smul_sum]
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    have h₁ : θ ((r i).val * p.1) = θ (r (σ i)).val := congrArg Prod.fst (hσ i)
    have h₂ : R (r i * n) p.2 = R (r (σ i)) p.2 :=
      congrFun (congrArg Prod.snd (hσ i)) ⟨_, hw⟩
    rw [hmul] at h₂
    change _ • q (R (r i) (R n p.2)) = _
    rw [h₂, ← h₁, map_mul, Units.val_mul, smul_smul, mul_inv_rev,
      ← mul_assoc, mul_inv_cancel₀ (θ p.1).ne_zero, one_mul]
  rw [app] at hz
  have hx' (i : I) : (θ (r i).val : ℂ)⁻¹ • q (R (r i) x) = q x := by
    rw [show q (R (r i) x) = _ from hqx (r i).val, smul_smul,
      inv_mul_cancel₀ (θ (r i).val).ne_zero, one_smul]
  simp only [hx', Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at hz
  exact (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end Jac4

namespace Jac4

open scoped InnerProductSpace
set_option maxHeartbeats 1300000 in
theorem lower {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (K N : Subgroup G) (θ : N →* ℂˣ) (σ : G → V →ₗ[ℂ] V) (χ : G → ℂˣ) (rel : Submodule ℂ V)
    (ρ : Representation ℂ G W) (S M : Submodule ℂ W) (q : S →ₗ[ℂ] V)
    (hK : IsCompact (K : Set G)) (hθ : IsLocallyConstant θ)
    (hχ : ∀ n : N, χ n.val = 1)
    (hd : ∀ T : Finset N, ∃ H : Subgroup N, IsCompact (H : Set N) ∧ ∀ n ∈ T, n ∈ H)
    (hl : ∀ w, IsLocallyConstant (fun g => ρ g w))
    (hi : ∀ g w, ‖ρ g w‖ = ‖w‖)
    (hm : ∀ w, w ∈ M ↔ ∀ k ∈ K, ρ k w = w)
    (hf : FiniteDimensional ℂ M)
    (hs : ∀ g, ∀ w ∈ S, ρ g w ∈ S)
    (hq : ∀ (g : G) (w z : S), z.val = ρ g w.val → q z = (χ g : ℂ) • σ g (q w))
    (ht : M ⊔ Submodule.span ℂ {r : W | ∃ (n : N) (w : W),
      r = ρ n.val w - (θ n : ℂ) • w} = ⊤)
    (hr : ∀ (n : N) (y : V), σ n.val y - (θ n : ℂ) • y ∈ rel)
    (x : V) (hx : x ∈ LinearMap.range q) :
    ∃ y ∈ LinearMap.range q, x-y ∈ rel ∧ ∀ k ∈ K, (χ k : ℂ) • σ k y = y := by
  classical
  obtain ⟨hs',hdec⟩ := orth K ρ S M hK hl hi hm hf hs
  let a := Sᗮ.mkQ.comp S.subtype
  have ha : LinearMap.ker a = ⊥ := by
    apply bot_unique
    intro w hw
    have hz : w.val ∈ Sᗮ := (Submodule.Quotient.mk_eq_zero Sᗮ (x := w.val)).mp (LinearMap.mem_ker.mp hw)
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext (Submodule.disjoint_def.mp S.orthogonal_disjoint _ w.property hz))
  let p : W →ₗ[ℂ] V ⧸ rel := rel.mkQ.comp (q.comp (a.leftInverse.comp Sᗮ.mkQ))
  have hp (w : S) : p w.val = rel.mkQ (q w) := by
    change rel.mkQ (q (a.leftInverse (a w))) = _
    rw [LinearMap.leftInverse_apply_of_inj ha]
  have hpz (w : W) (hw : w ∈ Sᗮ) : p w = 0 := by
    have hz : Sᗮ.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero Sᗮ).mpr hw
    simp [p,hz]
  have hv (n : N) (w : S) : p (ρ n.val w.val) = (θ n : ℂ) • p w.val := by
    let z : S := ⟨_,hs n.val w.val w.property⟩
    change p z.val = _
    rw [hp z,hp w,hq n.val w z rfl,hχ,Units.val_one,one_smul]
    have hh : rel.mkQ (σ n.val (q w) - (θ n : ℂ) • q w) = 0 :=
      (Submodule.Quotient.mk_eq_zero rel).mpr (hr n (q w))
    rw [map_sub,map_smul,sub_eq_zero] at hh
    exact hh
  obtain ⟨w,rfl⟩ := hx
  have hw := (show w.val ∈ M ⊔ Submodule.span ℂ {r : W | ∃ (n : N) (w : W),
      r = ρ n.val w - (θ n : ℂ) • w} by rw [ht]; exact Submodule.mem_top)
  obtain ⟨m,hm',r,hr',he⟩ := Submodule.mem_sup.mp hw
  obtain ⟨y,hy,hyM,hperp⟩ := hdec m hm'
  let z : S := ⟨y,hy⟩
  refine ⟨q z,⟨z,rfl⟩,?_,fun k hk => (hq k z z ((hm y).mp hyM k hk).symm).symm⟩
  have hrw : r = w.val - z.val - (m-y) := by
    change r = w.val - y - (m-y)
    rw [← he]
    abel
  have hkill : p r = 0 := by
    apply kill N θ ρ p hl hθ hd r hr'
    intro n
    rw [hrw, map_sub (ρ n.val), map_sub p, hpz _ (hs' n.val _ hperp), sub_zero,
      map_sub p (w.val-z.val), hpz _ hperp,sub_zero, map_sub (ρ n.val), map_sub p,
      map_sub p, hv n w,hv n z,smul_sub]
  rw [hrw,map_sub,map_sub,hpz _ hperp,sub_zero,hp w,hp z,← map_sub] at hkill
  exact (Submodule.Quotient.mk_eq_zero rel).mp hkill

end Jac4

namespace Jac4

theorem tail : (by
  classical
  exact
    ∀ (I : Type) [DecidableEq I] (G : I → Type) [∀ i, Group (G i)]
      [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K N : ∀ i, Subgroup (G i)) (θ : ∀ i, N i →* ℂˣ) (U : Set I)
      (v₀ : I) (D : Type) [CommGroup D] (det : G v₀ →* D) (ζ : D →* ℂˣ)
      (V : Type) [AddCommGroup V] [Module ℂ V],
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let loc := fun (i : I) (g : G i) => RestrictedProduct.mulSingle K i g
    let χ := fun a : A => ζ (det (a v₀))
    let level := fun a : A => (∀ i ∈ U, a i ∈ K i) ∧ (∀ i ∉ U, a i = 1)
    ∀ (π : Representation ℂ A V),
    let cyc := fun (i : I) (x : V) =>
      Submodule.span ℂ (Set.range (fun g : G i => π (loc i g) x))
    let rel := Submodule.span ℂ {r : V | ∃ i ∈ U, ∃ (n : N i) (w : V),
      r = π (loc i n.val) w - (θ i n : ℂ) • w}
    (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
    IsLocallyConstant χ → (∀ x : V, IsLocallyConstant (fun a => π a x)) →
    (∀ i ∈ U, IsLocallyConstant (θ i) ∧ (∀ n : N i, χ (loc i n.val) = 1) ∧
      ∀ T : Finset (N i), ∃ H : Subgroup (N i), IsCompact (H : Set (N i)) ∧
        ∀ n ∈ T, n ∈ H) →
    (∀ i ∈ U, ∀ x : V,
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
        (ρ : Representation ℂ (G i) W) (S M : Submodule ℂ W) (q : S →ₗ[ℂ] V),
      (∀ w : W, IsLocallyConstant (fun g => ρ g w)) ∧
      (∀ g w, ‖ρ g w‖ = ‖w‖) ∧
      (∀ w, w ∈ M ↔ ∀ k ∈ K i, ρ k w = w) ∧ FiniteDimensional ℂ M ∧
      (∀ g, ∀ w ∈ S, ρ g w ∈ S) ∧ LinearMap.range q = cyc i x ∧
      (∀ (g : G i) (w z : S), z.val = ρ g w.val →
        q z = (χ (loc i g) : ℂ) • π (loc i g) (q w)) ∧
      M ⊔ Submodule.span ℂ {r : W | ∃ (n : N i) (w : W),
        r = ρ n.val w - (θ i n : ℂ) • w} = ⊤) →
    ∀ (J : Subgroup A), (∀ a ∈ J, ∀ i ∈ U, a i = 1) →
    ∀ x : V, (∀ a ∈ J, π a x = x) →
    ∃ S : Finset I, (↑S : Set I) ⊆ U ∧
      (∀ a : A, level a → (∀ i ∈ S, a i = 1) → π a x = x ∧ χ a = 1) ∧
      ∀ y : V,
        (∀ a : A, level a → (∀ i ∈ S, a i = 1) → (χ a : ℂ) • π a y = y) →
        (∀ i ∈ S, ∀ g ∈ K i, (χ (loc i g) : ℂ) • π (loc i g) y = y) →
        ∀ a : A, level a → (χ a : ℂ) • π a y = y) := by
  classical
  intro I _ G _ _ _ _ K N θ U v₀ D _ det ζ V _ _ A loc χ level π cyc rel ho _ hl _ _ J _ x _
  obtain ⟨T, ht⟩ := Conjectures.LanglandsBridges.AdelicSmoothJointTail I G K V π ho hl
    (Submodule.span ℂ {x}) (by infer_instance)
  let S := (insert v₀ T).filter (fun i => i ∈ U)
  have hS : (↑S : Set I) ⊆ U := fun _ hi => (Finset.mem_filter.mp hi).2
  refine ⟨S, hS, ?_, ?_⟩
  · intro a ha he
    have hrest (i : I) (hi : i ∈ insert v₀ T) : a i = 1 := by
      by_cases h : i ∈ U
      · exact he i (Finset.mem_filter.mpr ⟨hi, h⟩)
      · exact ha.2 i h
    constructor
    · refine ht a (fun i hi => hrest i (Finset.mem_insert_of_mem hi)) ?_ x
        (Submodule.subset_span (Set.mem_singleton x))
      intro i _
      by_cases h : i ∈ U
      · exact ha.1 i h
      · rw [ha.2 i h]
        exact (K i).one_mem
    · change ζ (det (a v₀)) = 1
      rw [hrest v₀ (Finset.mem_insert_self _ _), map_one, map_one]
  · intro y
    let fixed := fun a : A => (χ a : ℂ) • π a y = y
    have hmul (a b : A) (ha : fixed a) (hb : fixed b) : fixed (a * b) := by
      have he : χ (a * b) = χ a * χ b := by
        change ζ (det (a v₀ * b v₀)) = ζ (det (a v₀)) * ζ (det (b v₀))
        rw [map_mul, map_mul]
      unfold fixed at *
      rw [he, Units.val_mul, map_mul, Module.End.mul_apply, mul_smul, ← map_smul, hb, ha]
    have hstep (R : Finset I) (hr : (↑R : Set I) ⊆ U) :
        (∀ a : A, level a → (∀ i ∈ R, a i = 1) → fixed a) →
        (∀ i ∈ R, ∀ g ∈ K i, fixed (loc i g)) → ∀ a : A, level a → fixed a := by
      induction R using Finset.induction_on with
      | empty =>
        intro h _ a ha
        exact h a ha (fun i hi => False.elim (Finset.notMem_empty i hi))
      | @insert i R hi ih =>
        intro h hloc
        have hiU : i ∈ U := hr (Finset.mem_insert_self _ _)
        refine ih (fun j hj => hr (Finset.mem_insert_of_mem hj)) ?_
          (fun j hj => hloc j (Finset.mem_insert_of_mem hj))
        intro a ha hR
        let c := loc i (a i)
        let b := c⁻¹ * a
        have hbi : b i = 1 := by
          change (RestrictedProduct.mulSingle K i (a i) i)⁻¹ * a i = 1
          rw [RestrictedProduct.mulSingle_eq_same, inv_mul_cancel]
        have hbj (j : I) (hne : j ≠ i) : b j = a j := by
          change (RestrictedProduct.mulSingle K i (a i) j)⁻¹ * a j = a j
          rw [RestrictedProduct.mulSingle_eq_of_ne K _ hne, inv_one, one_mul]
        have hb : level b := by
          constructor
          · intro j hj
            by_cases hji : j = i
            · subst j
              rw [hbi]
              exact (K i).one_mem
            · rw [hbj j hji]
              exact ha.1 j hj
          · intro j hj
            exact (hbj j (fun he => hj (he.symm ▸ hiU))).trans (ha.2 j hj)
        have hbR : ∀ j ∈ insert i R, b j = 1 := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hbi
          · exact (hbj j (fun he => hi (he ▸ hj))).trans (hR j hj)
        have hf := hmul c b (hloc i (Finset.mem_insert_self _ _) _ (ha.1 i hiU)) (h b hb hbR)
        rwa [show c * b = a from mul_inv_cancel_left c a] at hf
    exact hstep S hS

end Jac4

set_option maxHeartbeats 2400000 in
theorem Conjectures.LanglandsBridges.V4SuAdelicJacquetLevelSubquotients : (by
  classical
  exact
    ∀ (I : Type) [DecidableEq I] (G : I → Type) [∀ i, Group (G i)]
      [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K N : ∀ i, Subgroup (G i)) (θ : ∀ i, N i →* ℂˣ) (U : Set I)
      (v₀ : I) (D : Type) [CommGroup D] (det : G v₀ →* D) (ζ : D →* ℂˣ)
      (V : Type) [AddCommGroup V] [Module ℂ V],
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let loc := fun (i : I) (g : G i) => RestrictedProduct.mulSingle K i g
    let χ := fun a : A => ζ (det (a v₀))
    let level := fun a : A => (∀ i ∈ U, a i ∈ K i) ∧ (∀ i ∉ U, a i = 1)
    ∀ (π : Representation ℂ A V),
    let cyc := fun (i : I) (x : V) =>
      Submodule.span ℂ (Set.range (fun g : G i => π (loc i g) x))
    let rel := Submodule.span ℂ {r : V | ∃ i ∈ U, ∃ (n : N i) (w : V),
      r = π (loc i n.val) w - (θ i n : ℂ) • w}
    (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
    IsLocallyConstant χ → (∀ x : V, IsLocallyConstant (fun a => π a x)) →
    (∀ i ∈ U, IsLocallyConstant (θ i) ∧ (∀ n : N i, χ (loc i n.val) = 1) ∧
      ∀ T : Finset (N i), ∃ H : Subgroup (N i), IsCompact (H : Set (N i)) ∧
        ∀ n ∈ T, n ∈ H) →
    (∀ i ∈ U, ∀ x : V,
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
        (ρ : Representation ℂ (G i) W) (S M : Submodule ℂ W) (q : S →ₗ[ℂ] V),
      (∀ w : W, IsLocallyConstant (fun g => ρ g w)) ∧
      (∀ g w, ‖ρ g w‖ = ‖w‖) ∧
      (∀ w, w ∈ M ↔ ∀ k ∈ K i, ρ k w = w) ∧ FiniteDimensional ℂ M ∧
      (∀ g, ∀ w ∈ S, ρ g w ∈ S) ∧ LinearMap.range q = cyc i x ∧
      (∀ (g : G i) (w z : S), z.val = ρ g w.val →
        q z = (χ (loc i g) : ℂ) • π (loc i g) (q w)) ∧
      M ⊔ Submodule.span ℂ {r : W | ∃ (n : N i) (w : W),
        r = ρ n.val w - (θ i n : ℂ) • w} = ⊤) →
    ∀ (J : Subgroup A), (∀ a ∈ J, ∀ i ∈ U, a i = 1) →
    ∀ x : V, (∀ a ∈ J, π a x = x) →
    ∃ y ∈ Submodule.span ℂ (Set.range (fun a : A => π a x)),
      x - y ∈ rel ∧ (∀ a ∈ J, π a y = y) ∧
      (∀ a : A, level a → (χ a : ℂ) • π a y = y) ∧
      (∀ a : A, level a → det (a v₀) = 1 → π a y = y) ∧
      ∀ L : V →ₗ[ℂ] ℂ,
        (∀ i ∈ U, ∀ (n : N i) (w : V), L (π (loc i n.val) w) = (θ i n : ℂ) * L w) →
        L y = L x) := by
  classical
  intro I _ G _ _ _ _ K N θ U v₀ D _ det ζ V _ _ A loc χ level π cyc rel
    hK hl hp hN hloc J hJ x hx
  obtain ⟨S,hu,htail,hjoin⟩ := Jac4.tail I G K N θ U v₀ D det ζ V π hK hl hp hN hloc J hJ x hx
  let B := Submodule.span ℂ (Set.range (fun a : A => π a x))
  have hB (u : V) (hu : u ∈ B) (a : A) : π a u ∈ B := by
    refine Submodule.span_induction (p := fun v _ => π a v ∈ B) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨b,rfl⟩
      exact Submodule.subset_span ⟨a*b,by change π (a*b) x = π a (π b x); rw [map_mul]; rfl⟩
    · rw [map_zero]; exact B.zero_mem
    · intro v w _ _ hv hw; rw [map_add]; exact B.add_mem hv hw
    · intro c v _ hv; rw [map_smul]; exact B.smul_mem c hv
  have keep (i : I) (u y : V) (hy : y ∈ cyc i u) (a : A) (c : ℂ)
      (ha : a i = 1) (he : c • π a u = u) : c • π a y = y := by
    refine Submodule.span_induction (p := fun v _ => c • π a v = v) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨g,rfl⟩
      have hc : a * loc i g = loc i g * a := by
        apply RestrictedProduct.ext
        intro j
        change a j * RestrictedProduct.mulSingle K i g j = RestrictedProduct.mulSingle K i g j * a j
        by_cases h : j = i
        · subst j; rw [ha,one_mul,mul_one]
        · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h,one_mul,mul_one]
      calc
        c • π a (π (loc i g) u) = c • π (a * loc i g) u := by rw [map_mul]; rfl
        _ = π (loc i g) (c • π a u) := by rw [hc,map_mul,map_smul]; rfl
        _ = _ := by rw [he]
    · rw [map_zero,smul_zero]
    · intro v w _ _ hv hw; rw [map_add,smul_add,hv,hw]
    · intro b v _ hv; rw [map_smul,smul_comm,hv]
  have ind (T : Finset I) (hT : T ⊆ S) :
      ∃ y ∈ B, x - y ∈ rel ∧ (∀ a ∈ J, π a y = y) ∧
        (∀ a : A, level a → (∀ i ∈ S, a i = 1) → (χ a : ℂ) • π a y = y) ∧
        ∀ i ∈ T, ∀ g ∈ K i, (χ (loc i g) : ℂ) • π (loc i g) y = y := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨x,Submodule.subset_span ⟨1,by simp⟩,by rw [sub_self]; exact rel.zero_mem,hx,?_,by simp⟩
      intro a ha h
      obtain ⟨h₁,h₂⟩ := htail a ha h
      change χ a = 1 at h₂
      rw [h₁,h₂,Units.val_one,one_smul]
    | @insert i T hi ih =>
      have hiS : i ∈ S := hT (Finset.mem_insert_self _ _)
      have hiU : i ∈ U := hu hiS
      obtain ⟨u,hBu,hxu,hJu,hau,htu⟩ := ih ((Finset.subset_insert _ _).trans hT)
      obtain ⟨W,_,_,ρ,R,M,q,hρ,hn,hm,hf,hs,hr,hq,ht⟩ := hloc i hiU u
      obtain ⟨htheta,hchi,hd⟩ := hN i hiU
      have hau' : u ∈ LinearMap.range q := by
        rw [hr]
        exact Submodule.subset_span ⟨1,by simp [loc]⟩
      have hrn (n : N i) (w : V) : π (loc i n.val) w - (θ i n : ℂ) • w ∈ rel :=
        Submodule.subset_span ⟨i,hiU,n,w,rfl⟩
      obtain ⟨y,hy,huy,hyi⟩ := Jac4.lower (K i) (N i) (θ i)
        (fun g => π (loc i g)) (fun g => χ (loc i g)) rel ρ R M q (hK i).2 htheta
        hchi hd hρ hn hm hf hs hq ht hrn u hau'
      rw [hr] at hy
      refine ⟨y,?_,?_,?_,?_,?_⟩
      · apply (show cyc i u ≤ B from Submodule.span_le.mpr ?_) hy
        rintro _ ⟨g,rfl⟩
        exact hB u hBu _
      · simpa using rel.add_mem hxu huy
      · intro a ha
        simpa using keep i u y hy a 1 (hJ a ha i hiU) (by simp [hJu a ha])
      · exact fun a ha h => keep i u y hy a _ (h i hiS) (hau a ha h)
      · intro j hj g hg
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hyi g hg
        · have hne : i ≠ j := by rintro rfl; exact hi hj
          exact keep i u y hy (loc j g) _ (RestrictedProduct.mulSingle_eq_of_ne K g hne) (htu j hj g hg)
  obtain ⟨y,hy,hxy,hjy,ha,hg⟩ := ind S (Finset.Subset.refl S)
  have hf := hjoin y ha hg
  refine ⟨y,hy,hxy,hjy,hf,?_,?_⟩
  · intro a h hd
    simpa [χ,hd] using hf a h
  · intro L hL
    have hk : rel ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,n,w,rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hL i hi n w, smul_eq_mul,sub_self]
    exact (sub_eq_zero.mp ((map_sub L x y).symm.trans (LinearMap.mem_ker.mp (hk hxy)))).symm
