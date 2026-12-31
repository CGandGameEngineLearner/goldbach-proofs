import Mathlib

/-! `CosetCount` is reproduced from `Conjectures.LanglandsBridges.AssemblyInverseCosetFunctional`,
`cm_gelfand` is `Conjectures.LanglandsBridges.AssemblyGelfandHeckeCommutation`. -/

namespace CosetCount
noncomputable section
open scoped Classical
variable {G : Type} [Group G] (Γ K : Subgroup G)
abbrev Q := DoubleCoset.Quotient (Γ : Set G) (K : Set G)
abbrev cls (x : G) := DoubleCoset.mk Γ K x
abbrev Stab (y : G) := {γ : Γ // y⁻¹ * γ.val * y ∈ K}
abbrev Trans (a x y : G) := {γ : Γ // x⁻¹ * γ.val * y ∈ DoubleCoset.doubleCoset a K K}
abbrev Hit {d : ℕ} (b : Fin d → G) (x y : G) :=
  {i : Fin d // cls Γ K (x * b i) = cls Γ K y}
def Reps (a : G) {d : ℕ} (b : Fin d → G) : Prop :=
  (∀ z : G, z ∈ DoubleCoset.doubleCoset a K K ↔ ∃ i, (b i)⁻¹ * z ∈ K) ∧
  (∀ i l, (b i)⁻¹ * b l ∈ K → i = l)

lemma transport_iff (r y : G) :
    cls Γ K r = cls Γ K y ↔ ∃ g : Γ, r⁻¹ * g.val * y ∈ K := by
  rw [cls,cls,DoubleCoset.eq]
  constructor
  · rintro ⟨u,hu,w,hw,rfl⟩
    exact ⟨⟨u⁻¹,Γ.inv_mem hu⟩, by change r⁻¹ * u⁻¹ * (u * r * w) ∈ K; simpa [mul_assoc]⟩
  · rintro ⟨g,hg⟩
    exact ⟨g.val⁻¹,Γ.inv_mem g.property,_,hg,by group⟩

lemma trans_card {a : G} {d : ℕ} {b : Fin d → G} (hb : Reps K a b) (x y : G) :
    Nat.card (Hit Γ K b x y) * Nat.card (Stab Γ K y) = Nat.card (Trans Γ K a x y) := by
  have h : ∀ i : Hit Γ K b x y, ∃ g : Γ, (x * b i.val)⁻¹ * g.val * y ∈ K :=
    fun i => (transport_iff Γ K _ _).mp i.property
  choose t ht using h
  have hmul (i : Hit Γ K b x y) (u : Stab Γ K y) :
      (b i.val)⁻¹ * (x⁻¹ * (t i * u.val).val * y) ∈ K := by
    convert K.mul_mem (ht i) u.property using 1
    simp only [Subgroup.coe_mul]
    group
  let e : Hit Γ K b x y × Stab Γ K y → Trans Γ K a x y :=
    fun z => ⟨t z.1 * z.2.val, (hb.1 _).mpr ⟨z.1.val, hmul z.1 z.2⟩⟩
  have hinj : Function.Injective e := by
    rintro ⟨i,u⟩ ⟨l,v⟩ eq
    have he : t i * u.val = t l * v.val := congrArg Subtype.val eq
    have h1 := hmul i u
    rw [he] at h1
    have hil : i = l := by
      apply Subtype.ext
      apply hb.2
      convert K.mul_mem h1 (K.inv_mem (hmul l v)) using 1
      group
    subst l
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  have hsur : Function.Surjective e := by
    intro γ
    obtain ⟨i,hi⟩ := (hb.1 _).mp γ.property
    have h1 : (x * b i)⁻¹ * γ.val.val * y ∈ K := by
      simpa only [mul_inv_rev, mul_assoc] using hi
    let j : Hit Γ K b x y := ⟨i,(transport_iff Γ K _ _).mpr ⟨γ.val,h1⟩⟩
    have h2 : y⁻¹ * ((t j)⁻¹ * γ.val).val * y ∈ K := by
      convert K.mul_mem (K.inv_mem (ht j)) h1 using 1
      simp only [Subgroup.coe_mul,Subgroup.coe_inv]
      change _ = ((x * b i)⁻¹ * (t j).val * y)⁻¹ * _
      group
    refine ⟨(j,⟨_,h2⟩),Subtype.ext ?_⟩
    exact mul_inv_cancel_left (t j) γ.val
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective e ⟨hinj,hsur⟩)

lemma trans_inv (a x y : G) : Nat.card (Trans Γ K a x y) =
    Nat.card (Trans Γ K a⁻¹ y x) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.inv Γ) ?_)
  intro g
  change x⁻¹ * g.val * y ∈ DoubleCoset.doubleCoset a K K ↔
    y⁻¹ * g.val⁻¹ * x ∈ DoubleCoset.doubleCoset a⁻¹ K K
  rw [DoubleCoset.mem_doubleCoset,DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨r,hr,s,hs,h⟩
    refine ⟨s⁻¹,K.inv_mem hs,r⁻¹,K.inv_mem hr,?_⟩
    simpa [mul_assoc] using congrArg Inv.inv h
  · rintro ⟨r,hr,s,hs,h⟩
    refine ⟨s⁻¹,K.inv_mem hs,r⁻¹,K.inv_mem hr,?_⟩
    simpa [mul_assoc] using congrArg Inv.inv h

lemma balance {a : G} {d e : ℕ} {b : Fin d → G} {c : Fin e → G}
    (hb : Reps K a b) (hc : Reps K a⁻¹ c) (x y : G) :
    Nat.card (Hit Γ K b x y) * Nat.card (Stab Γ K y) =
    Nat.card (Hit Γ K c y x) * Nat.card (Stab Γ K x) := by
  rw [trans_card Γ K hb,trans_card Γ K hc,trans_inv]

def wt (x : Q Γ K) := Nat.card (Stab Γ K x.out)
def InvFn (f : G → ℂ) : Prop := ∀ γ : Γ, ∀ k : K, ∀ g : G, f (γ.val * g * k.val) = f g

lemma on_out {f : G → ℂ} (hf : InvFn Γ K f) (g : G) :
    f (cls Γ K g).out = f g := by
  obtain ⟨h,hh,k,hk,hg⟩ := DoubleCoset.mk_out_eq_mul Γ K g
  exact (congrArg f hg).trans (hf ⟨h,hh⟩ ⟨k,hk⟩ g)

section
variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma wt_pos [T2Space G] [DiscreteTopology Γ] (hK : IsCompact (K : Set G)) (x : Q Γ K) :
    0 < wt Γ K x := by
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨1,?_⟩⟩,?_⟩
  · simp
  · have hc : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
    have h : IsCompact ((fun z : G => x.out * z * x.out⁻¹) '' (K : Set G)) :=
      hK.image (by fun_prop)
    have hh := (hc.isClosedEmbedding_subtypeVal.isCompact_preimage h).finite_of_discrete
    change Finite ↥{γ : Γ | x.out⁻¹ * γ.val * x.out ∈ K}
    apply Set.finite_coe_iff.mpr
    apply hh.subset
    intro γ hγ
    exact ⟨x.out⁻¹ * γ.val * x.out,hγ,by dsimp;group⟩

end
end
end CosetCount

theorem cm_gelfand : (by
  classical
  exact
    ∀ (H V : Type) [Group H] [AddCommGroup V] [Module ℂ V]
      (K : Subgroup H) (σ : H → H) (π : Representation ℂ H V),
      let cell := fun h => DoubleCoset.doubleCoset h K K
      let reps := fun h (n : ℕ) (p : Fin n → H) =>
        (∀ z, z ∈ cell h ↔ ∃ i, (p i)⁻¹ * z ∈ K) ∧
        (∀ i j, (p i)⁻¹ * p j ∈ K → i = j)
      Function.Involutive σ → (∀ g h, σ (g*h) = σ h * σ g) →
      (∀ g, σ g ∈ cell g) →
      ∀ (a b : H) (m n : ℕ) (p : Fin m → H) (q : Fin n → H),
        reps a m p → reps b n q → ∀ x : V, (∀ k ∈ K, π k x = x) →
        ∑ i, π (p i) (∑ j, π (q j) x) = ∑ j, π (q j) (∑ i, π (p i) x)) := by
  classical
  intro H V _ _ _ K σ π cell reps hinv hanti hcell a b m n p q hp hq x hx
  have hσK : ∀ k ∈ K, σ k ∈ K := by
    intro k hk
    obtain ⟨u, hu, v, hv, h⟩ := DoubleCoset.mem_doubleCoset.mp (hcell k)
    rw [h]
    exact K.mul_mem (K.mul_mem hu hk) hv
  have hcl : ∀ h z, z ∈ cell h → ∀ k ∈ K, ∀ l ∈ K, k * z * l ∈ cell h := by
    intro h z hz k hk l hl
    obtain ⟨u, hu, v, hv, hz⟩ := DoubleCoset.mem_doubleCoset.mp hz
    refine DoubleCoset.mem_doubleCoset.mpr ⟨k * u, K.mul_mem hk hu, v * l, K.mul_mem hv hl, ?_⟩
    rw [hz]; group
  have hσcell : ∀ h z, z ∈ cell h → σ z ∈ cell h := by
    intro h z hz
    obtain ⟨u, hu, v, hv, h1⟩ := DoubleCoset.mem_doubleCoset.mp (hcell z)
    rw [h1]
    exact hcl h z hz u hu v hv
  have hσ1 : σ 1 = 1 := by
    have h := hanti 1 1
    rw [one_mul] at h
    exact (mul_eq_left.mp h.symm)
  have hσi : ∀ g, σ g⁻¹ = (σ g)⁻¹ := fun g =>
    eq_inv_of_mul_eq_one_left (by rw [← hanti, mul_inv_cancel, hσ1])
  have emb : ∀ (a b : H) (m n : ℕ) (p : Fin m → H) (q : Fin n → H), reps a m p → reps b n q →
      ∀ g : H, Nonempty ({z : Fin m × Fin n // (p z.1 * q z.2)⁻¹ * g ∈ K} ↪
        {z : Fin n × Fin m // (q z.1 * p z.2)⁻¹ * g ∈ K}) := by
    intro a b m n p q hp hq g
    obtain ⟨u, hu, v, hv, hg⟩ := DoubleCoset.mem_doubleCoset.mp (hcell g)
    have ex : ∀ z : {z : Fin m × Fin n // (p z.1 * q z.2)⁻¹ * g ∈ K},
        ∃ w : {z : Fin n × Fin m // (q z.1 * p z.2)⁻¹ * g ∈ K},
          (q w.val.1)⁻¹ * (u⁻¹ * (σ g * (σ (p z.val.1))⁻¹)) ∈ K := by
      rintro ⟨⟨i, j⟩, hz⟩
      change (p i * q j)⁻¹ * g ∈ K at hz
      have h1 : (p i)⁻¹ * g ∈ cell b := (hq.1 _).mpr ⟨j, by
        rwa [mul_inv_rev, mul_assoc] at hz⟩
      have h2 : σ g * (σ (p i))⁻¹ ∈ cell b := by
        rw [← hσi, ← hanti]; exact hσcell b _ h1
      have h3 : u⁻¹ * (σ g * (σ (p i))⁻¹) ∈ cell b := by
        have := hcl b _ h2 u⁻¹ (K.inv_mem hu) 1 K.one_mem
        rwa [mul_one] at this
      obtain ⟨j', hj'⟩ := (hq.1 _).mp h3
      have h4 : p i ∈ cell a := (hp.1 _).mpr ⟨i, by rw [inv_mul_cancel]; exact K.one_mem⟩
      have h5 : (q j')⁻¹ * g ∈ cell a := by
        have := hcl a _ (hσcell a _ h4) _ hj' v⁻¹ (K.inv_mem hv)
        have h6 : (q j')⁻¹ * (u⁻¹ * (σ g * (σ (p i))⁻¹)) * σ (p i) * v⁻¹ = (q j')⁻¹ * g := by
          rw [hg]; group
        rwa [h6] at this
      obtain ⟨i', hi'⟩ := (hp.1 _).mp h5
      exact ⟨⟨(j', i'), by
        change (q j' * p i')⁻¹ * g ∈ K
        rw [mul_inv_rev, mul_assoc]; exact hi'⟩, hj'⟩
    choose w hw using ex
    refine ⟨⟨w, ?_⟩⟩
    rintro ⟨⟨i, j⟩, hz⟩ ⟨⟨i2, j2⟩, hz2⟩ h
    have h1 := hw ⟨(i, j), hz⟩
    have h2 := hw ⟨(i2, j2), hz2⟩
    rw [h] at h1
    have h3 := K.mul_mem (K.inv_mem h1) h2
    change ((q _)⁻¹ * (u⁻¹ * (σ g * (σ (p i))⁻¹)))⁻¹ *
      ((q _)⁻¹ * (u⁻¹ * (σ g * (σ (p i2))⁻¹))) ∈ K at h3
    have h4 : σ (p i) * (σ (p i2))⁻¹ ∈ K := by
      convert h3 using 1
      group
    rw [← hσi, ← hanti] at h4
    have h5 := hσK _ h4
    rw [hinv] at h5
    have h6 : i2 = i := hp.2 _ _ h5
    subst h6
    change (p i2 * q j)⁻¹ * g ∈ K at hz
    change (p i2 * q j2)⁻¹ * g ∈ K at hz2
    have h7 : j = j2 := hq.2 _ _ (by
      have := K.mul_mem hz (K.inv_mem hz2)
      convert this using 1
      group)
    subst h7
    rfl
  have hφ : ∀ g h : H, g⁻¹ * h ∈ K → π g x = π h x := by
    intro g h hgh
    have h1 : h = g * (g⁻¹ * h) := by group
    rw [h1, map_mul]
    change π g x = π g (π (g⁻¹ * h) x)
    rw [hx _ hgh]
  let f1 : Fin m × Fin n → H ⧸ K := fun z => QuotientGroup.mk (p z.1 * q z.2)
  let f2 : Fin n × Fin m → H ⧸ K := fun z => QuotientGroup.mk (q z.1 * p z.2)
  have hfib : ∀ c : H ⧸ K, Nonempty ({z // f1 z = c} ≃ {z // f2 z = c}) := by
    intro c
    induction c using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨e1⟩ := emb a b m n p q hp hq g
      obtain ⟨e2⟩ := emb b a n m q p hq hp g
      obtain ⟨e⟩ := e1.antisymm e2
      exact ⟨(Equiv.subtypeEquivRight fun z => QuotientGroup.eq).trans
        (e.trans (Equiv.subtypeEquivRight fun z => QuotientGroup.eq.symm))⟩
  let e : Fin m × Fin n ≃ Fin n × Fin m := Equiv.ofFiberEquiv fun c => (hfib c).some
  have he : ∀ z, f2 (e z) = f1 z := fun z => Equiv.ofFiberEquiv_map _ z
  have h1 : ∑ i, π (p i) (∑ j, π (q j) x) = ∑ z : Fin m × Fin n, π (p z.1 * q z.2) x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; rfl
  have h2 : ∑ j, π (q j) (∑ i, π (p i) x) = ∑ z : Fin n × Fin m, π (q z.1 * p z.2) x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; rfl
  rw [h1, h2]
  exact Fintype.sum_equiv e _ _ fun z => hφ _ _ (QuotientGroup.eq.mp (he z).symm)

theorem cm_mod {E I : Type} [AddCommMonoid E] [Module ℂ E] (T : I → Module.End ℂ E)
    (h : ∀ i j, T i * T j = T j * T i) :
    ∃ (_ : Module (MvPolynomial I ℂ) E) (_ : IsScalarTower ℂ (MvPolynomial I ℂ) E),
      ∀ i z, (MvPolynomial.X i : MvPolynomial I ℂ) • z = T i z := by
  classical
  haveI hc : IsMulCommutative (Algebra.adjoin ℂ (Set.range T)) := by
    refine Algebra.isMulCommutative_adjoin ℂ ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact h i j
  letI : CommSemiring (Algebra.adjoin ℂ (Set.range T)) :=
    { (inferInstance : Semiring (Algebra.adjoin ℂ (Set.range T))) with
      mul_comm := fun a b => Subtype.ext (setLike_mul_comm a.2 b.2) }
  let ψ : MvPolynomial I ℂ →ₐ[ℂ] Algebra.adjoin ℂ (Set.range T) :=
    MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : MvPolynomial I ℂ →+* Module.End ℂ E :=
    ((Algebra.adjoin ℂ (Set.range T)).val.comp ψ).toRingHom
  have hφ : ∀ (r : ℂ) p, φ (r • p) = r • φ p := by
    intro r p
    change ((ψ (r • p) : Algebra.adjoin ℂ (Set.range T)) : Module.End ℂ E) = r • (ψ p).val
    rw [map_smul]; rfl
  letI m : Module (MvPolynomial I ℂ) E := Module.compHom E φ
  refine ⟨m, ⟨fun r p z => ?_⟩, fun i z => ?_⟩
  · change φ (r • p) z = r • φ p z
    rw [hφ]; rfl
  · change ((ψ (MvPolynomial.X i) : Algebra.adjoin ℂ (Set.range T)) : Module.End ℂ E) z = T i z
    rw [MvPolynomial.aeval_X]

theorem cm_perm {A : Type} [Group A] (J : Subgroup A) {a : A} {n : ℕ} {g : Fin n → A}
    (hr : CosetCount.Reps J a g) (y : A) (hy : y ∈ J) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, (g (e j))⁻¹ * y * g j ∈ J := by
  have hex : ∀ j, ∃ k, (g k)⁻¹ * y * g j ∈ J := by
    intro j
    obtain ⟨r, hr1, s, hs, h⟩ := DoubleCoset.mem_doubleCoset.1
      ((hr.1 (g j)).2 ⟨j, by rw [inv_mul_cancel]; exact J.one_mem⟩)
    obtain ⟨k, hk⟩ := (hr.1 (y * g j)).1 (DoubleCoset.mem_doubleCoset.2
      ⟨y * r, J.mul_mem hy hr1, s, hs, by rw [h]; group⟩)
    exact ⟨k, by rw [mul_assoc]; exact hk⟩
  choose e he using hex
  have hinj : Function.Injective e := by
    intro j k hjk
    have h1 := he j
    have h2 := he k
    rw [← hjk] at h2
    refine hr.2 j k ?_
    convert J.mul_mem (J.inv_mem h1) h2 using 1
    group
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj), he⟩

theorem cm_diag {Q : Type} (φ : Q → ℂ) (hφ : ∀ x, φ x ≠ 0) :
    ∃ μ : (Q →₀ ℂ) ≃ₗ[ℂ] (Q →₀ ℂ), (∀ f x, μ f x = f x / φ x) ∧
      ∀ q r, μ (Finsupp.single q r) = Finsupp.single q (r / φ q) := by
  classical
  obtain ⟨D, hD1⟩ : ∃ D : (Q → ℂ) → (Q →₀ ℂ) →ₗ[ℂ] (Q →₀ ℂ),
      ∀ ψ q r, D ψ (Finsupp.single q r) = Finsupp.single q (r * ψ q) := by
    refine ⟨fun ψ => Finsupp.linearCombination ℂ fun x => Finsupp.single x (ψ x), fun ψ q r => ?_⟩
    change Finsupp.linearCombination ℂ _ _ = _
    rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]
  have hD : ∀ ψ f x, D ψ f x = f x * ψ x := by
    intro ψ f x
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero, Finsupp.zero_apply, zero_mul]
    | add f f' h h' => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, h, h', add_mul]
    | single q r =>
      rw [hD1, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h
      · rw [h]
      · rw [zero_mul]
  have hDD : ∀ ψ ψ' : Q → ℂ, (∀ x, ψ' x * ψ x = 1) → (D ψ).comp (D ψ') = LinearMap.id := by
    intro ψ ψ' h
    refine LinearMap.ext fun f => Finsupp.ext fun x => ?_
    rw [LinearMap.comp_apply, hD, hD, mul_assoc, h, mul_one, LinearMap.id_apply]
  refine ⟨LinearEquiv.ofLinearMap (D fun x => (φ x)⁻¹) (D φ)
    (hDD _ _ fun x => mul_inv_cancel₀ (hφ x)) (hDD _ _ fun x => inv_mul_cancel₀ (hφ x)),
    fun f x => ?_, fun q r => ?_⟩
  · exact (hD _ f x).trans (div_eq_mul_inv _ _).symm
  · exact (hD1 _ q r).trans (by rw [div_eq_mul_inv])

theorem cm_main {A I : Type} [Group A] (Γ J : Subgroup A) (σ : Representation ℂ A (A → ℂ))
    (hσ : ∀ a f x, σ a f x = f (x*a)) (n : I → ℕ) (g : ∀ t, Fin (n t) → A) (a : I → A)
    (rev : I → I) (hrev : ∀ t, a (rev t) = (a t)⁻¹) (hr : ∀ t, CosetCount.Reps J (a t) (g t))
    (hfix : ∀ i f, ((∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f) →
      ((∀ γ ∈ Γ, ∀ a, (∑ j, σ (g i j) f) (γ*a) = (∑ j, σ (g i j) f) a) ∧
        ∀ j ∈ J, σ j (∑ j, σ (g i j) f) = ∑ j, σ (g i j) f))
    (hcomm : ∀ i j f, ((∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f) →
      ∑ k, σ (g i k) (∑ l, σ (g j l) f) = ∑ l, σ (g j l) (∑ k, σ (g i k) f))
    (hw : ∀ x : DoubleCoset.Quotient (Γ : Set A) (J : Set A),
      0 < Nat.card {γ : ↥Γ // x.out⁻¹ * γ.val * x.out ∈ J}) :
    ∃ (_ : Module (MvPolynomial I ℂ) (DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ))
      (_ : IsScalarTower ℂ (MvPolynomial I ℂ) (DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ))
      (μ : (DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ) ≃ₗ[ℂ]
        (DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ)),
      (∀ i x, (MvPolynomial.X i : MvPolynomial I ℂ) •
        (Finsupp.single (DoubleCoset.mk Γ J x) (1 : ℂ) :
          DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ) =
          ∑ j, Finsupp.single (DoubleCoset.mk Γ J (x * g i j)) (1 : ℂ)) ∧
      (∀ f x, μ f x = f x / (Nat.card {γ : ↥Γ // x.out⁻¹ * γ.val * x.out ∈ J} : ℂ)) ∧
      (∀ i (f : DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ),
        ∃ h : DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ,
          (∀ x, h (DoubleCoset.mk Γ J x) = ∑ j, f (DoubleCoset.mk Γ J (x * g (rev i) j))) ∧
          (MvPolynomial.X i : MvPolynomial I ℂ) • μ f = μ h) ∧
      (∀ i (f : A → ℂ), ((∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f) →
        ∀ z : DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ,
          Finsupp.linearCombination ℂ (fun x : DoubleCoset.Quotient (Γ : Set A) (J : Set A) => f x.out)
            ((MvPolynomial.X i : MvPolynomial I ℂ) • z) =
          Finsupp.linearCombination ℂ (fun x : DoubleCoset.Quotient (Γ : Set A) (J : Set A) =>
            (∑ j, σ (g i j) f) x.out) z) := by
  classical
  let cl : A → DoubleCoset.Quotient (Γ : Set A) (J : Set A) := fun x => DoubleCoset.mk Γ J x
  have hclout : ∀ q : DoubleCoset.Quotient (Γ : Set A) (J : Set A), cl q.out = q := fun q =>
    DoubleCoset.out_eq' q
  have hout : ∀ f : A → ℂ, ((∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f) →
      ∀ x, f (cl x).out = f x := by
    intro f hf x
    obtain ⟨h, hh, k, hk, e⟩ := DoubleCoset.mk_out_eq_mul Γ J x
    refine (congrArg f e).trans ?_
    rw [← hf.1 h hh x]
    exact (hσ k f (h * x)).symm.trans (congrFun (hf.2 k hk) _)
  have hopa : ∀ i f x, (∑ j, σ (g i j) f) x = ∑ j, f (x * g i j) := by
    intro i f x
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hσ _ _ _
  have hlift : ∀ φ : DoubleCoset.Quotient (Γ : Set A) (J : Set A) → ℂ,
      ((∀ γ ∈ Γ, ∀ a, φ (cl (γ*a)) = φ (cl a)) ∧
        ∀ j ∈ J, σ j (fun x => φ (cl x)) = fun x => φ (cl x)) := by
    intro φ
    refine ⟨fun γ hγ x => congrArg φ ?_, fun j hj => funext fun x => (hσ _ _ _).trans (congrArg φ ?_)⟩
    · exact (DoubleCoset.eq.2 ⟨γ, hγ, 1, J.one_mem, by rw [mul_one]⟩).symm
    · exact (DoubleCoset.eq.2 ⟨1, Γ.one_mem, j, hj, by rw [one_mul]⟩).symm
  let T : I → Module.End ℂ (DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ) := fun i =>
    Finsupp.linearCombination ℂ fun q => ∑ j, Finsupp.single (cl (q.out * g i j)) (1 : ℂ)
  have hT : ∀ i q r, T i (Finsupp.single q r) =
      r • ∑ j, Finsupp.single (cl (q.out * g i j)) (1 : ℂ) := fun i q r =>
    Finsupp.linearCombination_single ℂ r q
  have hpair : ∀ i (f : A → ℂ), ((∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f) →
      ∀ z, Finsupp.linearCombination ℂ (fun x : DoubleCoset.Quotient (Γ : Set A) (J : Set A) =>
        f x.out) (T i z) = Finsupp.linearCombination ℂ
          (fun x : DoubleCoset.Quotient (Γ : Set A) (J : Set A) => (∑ j, σ (g i j) f) x.out) z := by
    intro i f hf z
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add z z' h h' => rw [map_add, map_add, map_add, h, h']
    | single q r =>
      rw [hT, map_smul, map_sum, Finsupp.linearCombination_single]
      congr 1
      refine Eq.trans ?_ (hopa i f q.out).symm
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.linearCombination_single, one_smul]
      exact hout f hf _
  have hsep : ∀ z z' : DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ,
      (∀ f : A → ℂ, ((∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f) →
        Finsupp.linearCombination ℂ (fun x : DoubleCoset.Quotient (Γ : Set A) (J : Set A) => f x.out) z =
        Finsupp.linearCombination ℂ (fun x : DoubleCoset.Quotient (Γ : Set A) (J : Set A) => f x.out) z') →
      z = z' := by
    intro z z' h
    refine Finsupp.ext fun q => ?_
    have h1 : ∀ z : DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ,
        Finsupp.linearCombination ℂ (fun x : DoubleCoset.Quotient (Γ : Set A) (J : Set A) =>
          (if cl x.out = q then (1 : ℂ) else 0)) z = z q := by
      intro z
      induction z using Finsupp.induction_linear with
      | zero => rw [map_zero]; rfl
      | add z z' h h' => rw [map_add, h, h']; rfl
      | single p r =>
        rw [Finsupp.linearCombination_single, hclout, Finsupp.single_apply]
        split_ifs
        · rw [smul_eq_mul, mul_one]
        · rw [smul_zero]
    rw [← h1 z, ← h1 z']
    exact h (fun x => if cl x = q then (1 : ℂ) else 0) (hlift fun p => if p = q then (1 : ℂ) else 0)
  have hTc : ∀ i j, T i * T j = T j * T i := by
    intro i j
    refine LinearMap.ext fun z => hsep _ _ fun f hf => ?_
    change Finsupp.linearCombination ℂ _ (T i (T j z)) = Finsupp.linearCombination ℂ _ (T j (T i z))
    rw [hpair i f hf, hpair j _ (hfix i f hf), hpair j f hf, hpair i _ (hfix j f hf), hcomm i j f hf]
  obtain ⟨m, tw, hm⟩ := cm_mod T hTc
  have hw' : ∀ x : DoubleCoset.Quotient (Γ : Set A) (J : Set A),
      (Nat.card {γ : ↥Γ // x.out⁻¹ * γ.val * x.out ∈ J} : ℂ) ≠ 0 := fun x =>
    Nat.cast_ne_zero.2 (hw x).ne'
  obtain ⟨μ, hμ, hμ1⟩ := cm_diag _ hw'
  have hcard : ∀ (d : ℕ) (c : Fin d → DoubleCoset.Quotient (Γ : Set A) (J : Set A)) q,
      ∑ j, (if c j = q then (1 : ℂ) else 0) = (Nat.card {j // c j = q} : ℂ) := by
    intro d c q
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hinv : ∀ i (f : DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ) q,
      T i (μ f) q * (Nat.card {γ : ↥Γ // q.out⁻¹ * γ.val * q.out ∈ J} : ℂ) =
        ∑ j, f (cl (q.out * g (rev i) j)) := by
    intro i f q
    induction f using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, map_zero]
      simp
    | add f f' h h' =>
      rw [map_add, map_add, Finsupp.add_apply, add_mul, h, h', ← Finset.sum_add_distrib]
      rfl
    | single p r =>
      have h1 := CosetCount.balance Γ J (hr i) (by have h := hr (rev i); rw [hrev] at h; exact h)
        p.out q.out
      have h2 : Nat.card (CosetCount.Hit Γ J (g i) p.out q.out) =
          Nat.card {j // cl (p.out * g i j) = q} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun j => by
          change cl _ = cl q.out ↔ _
          rw [hclout])
      have h3 : Nat.card (CosetCount.Hit Γ J (g (rev i)) q.out p.out) =
          Nat.card {j // cl (q.out * g (rev i) j) = p} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun j => by
          change cl _ = cl p.out ↔ _
          rw [hclout])
      rw [h2, h3] at h1
      have h4 : (Nat.card {j // cl (p.out * g i j) = q} : ℂ) *
          (Nat.card {γ : ↥Γ // q.out⁻¹ * γ.val * q.out ∈ J} : ℂ) =
          (Nat.card {j // cl (q.out * g (rev i) j) = p} : ℂ) *
          (Nat.card {γ : ↥Γ // p.out⁻¹ * γ.val * p.out ∈ J} : ℂ) := by exact_mod_cast h1
      have h5 : ∑ j, (Finsupp.single p r : DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ)
          (cl (q.out * g (rev i) j)) = r * (Nat.card {j // cl (q.out * g (rev i) j) = p} : ℂ) := by
        rw [← hcard, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finsupp.single_apply]
        by_cases h : p = cl (q.out * g (rev i) j)
        · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
      have h6 : (∑ j, (Finsupp.single (cl (p.out * g i j)) (1 : ℂ) :
          DoubleCoset.Quotient (Γ : Set A) (J : Set A) →₀ ℂ)) q =
          (Nat.card {j // cl (p.out * g i j) = q} : ℂ) := by
        rw [← hcard, Finsupp.finsetSum_apply]
        exact Finset.sum_congr rfl fun j _ => Finsupp.single_apply
      rw [h5, hμ1, hT, Finsupp.smul_apply, h6, smul_eq_mul, mul_assoc, h4]
      field_simp [hw' p]
  refine ⟨m, tw, μ, fun i x => ?_, hμ, fun i f => ⟨μ.symm (T i (μ f)), fun x => ?_, ?_⟩,
    fun i f hf z => ?_⟩
  · rw [hm]
    refine hsep _ _ fun f hf => ?_
    rw [hpair i f hf, map_sum, Finsupp.linearCombination_single, one_smul]
    refine (hout _ (hfix i f hf) x).trans ((hopa i f x).trans (Finset.sum_congr rfl fun j _ => ?_))
    rw [Finsupp.linearCombination_single, one_smul]
    exact (hout f hf _).symm
  · have h1 := hμ (μ.symm (T i (μ f))) (cl x)
    rw [LinearEquiv.apply_symm_apply, eq_div_iff (hw' _), hinv] at h1
    refine h1.symm.trans ?_
    have h2 := hout _ (hfix (rev i) (fun x => f (cl x)) (hlift f)) x
    rw [hopa, hopa] at h2
    exact h2
  · rw [hm, LinearEquiv.apply_symm_apply]
  · rw [hm]
    exact hpair i f hf z

theorem Conjectures.LanglandsBridges.BridgeV1AdelicCosetModuleAndInverseConvolution : (by
  classical
  exact
    ∀ (X I : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set X),
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      let loc := fun i => RestrictedProduct.mulSingleMonoidHom K i
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      ∀ (Γ J : Subgroup A) [DiscreteTopology (↥Γ)] (σ : Representation ℂ A (A → ℂ)),
      let Q := DoubleCoset.Quotient (Γ : Set A) (J : Set A)
      let E := Q →₀ ℂ
      let cl := DoubleCoset.mk Γ J
      let δ := fun a => Finsupp.single (cl a) (1 : ℂ)
      let wt := fun x : Q => Nat.card {γ : ↥Γ // x.out⁻¹ * γ.val * x.out ∈ J}
      let fixed := fun f : A → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      IsCompact (J : Set A) →
      (∀ a ∈ J, ∀ i ∈ U, a i ∈ K i) →
      (∀ i ∈ U, ∀ k ∈ K i, loc i k ∈ J) →
      (∀ a f x, σ a f x = f (x*a)) →
      (∀ i : U, ∃ ι : G i.val → G i.val, Function.Involutive ι ∧
        (∀ x y, ι (x*y) = ι y * ι x) ∧
        ∀ x, ι x ∈ DoubleCoset.doubleCoset x (K i.val) (K i.val)) →
      ∀ (u : I → U) (b : ∀ t, G (u t).val) (n : I → ℕ)
        (p : ∀ t, Fin (n t) → G (u t).val) (rev : I → I),
      let g := fun t j => loc (u t).val (p t j)
      let a := fun t => loc (u t).val (b t)
      let op := fun t (f : A → ℂ) => ∑ j, σ (g t j) f
      (∀ t, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset (b t) (K (u t).val) (K (u t).val))
          (∃ j, (p t j)⁻¹*x ∈ K (u t).val)) ∧
        (∀ j k, (p t j)⁻¹*p t k ∈ K (u t).val → j = k)) →
      (∀ t, a (rev t) = (a t)⁻¹) →
      (∀ t, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset (a t) J J) (∃ j, (g t j)⁻¹*x ∈ J)) ∧
        (∀ j k, (g t j)⁻¹*g t k ∈ J → j = k) ∧
        ∀ y ∈ J, ∃ e : Equiv.Perm (Fin (n t)), ∀ j, (g t (e j))⁻¹*y*g t j ∈ J) ∧
      (∀ i f, fixed f → fixed (op i f)) ∧
      (∀ i j f, fixed f → op i (op j f) = op j (op i f)) ∧
      (∀ x, 0 < wt x) ∧
      ∃ (_ : Module (MvPolynomial I ℂ) E) (_ : IsScalarTower ℂ (MvPolynomial I ℂ) E)
        (μ : E ≃ₗ[ℂ] E),
        (∀ i x, (MvPolynomial.X i : MvPolynomial I ℂ) • δ x =
          ∑ j, δ (x * g i j)) ∧
        (∀ f x, μ f x = f x / (wt x : ℂ)) ∧
        (∀ i (f : E), ∃ h : E,
          (∀ x, h (cl x) = ∑ j, f (cl (x * g (rev i) j))) ∧
          (MvPolynomial.X i : MvPolynomial I ℂ) • μ f = μ h) ∧
        (∀ i (f : A → ℂ), fixed f → ∀ z : E,
          Finsupp.linearCombination ℂ (fun x : Q => f x.out)
            ((MvPolynomial.X i : MvPolynomial I ℂ) • z) =
          Finsupp.linearCombination ℂ (fun x : Q => op i f x.out) z)) := by
  classical
  intro X I G _ _ _ _ K U A loc hK Γ J _ σ Q E cl δ wt fixed hJc hJK hKJ hσ hι u b n p rev g a op hp hrev
  have hcom : ∀ (i : X) (y : A), y i = 1 → ∀ z, loc i z * y = y * loc i z := by
    intro i y hy z
    refine RestrictedProduct.ext _ _ fun i' => ?_
    change Pi.mulSingle i z i' * y i' = y i' * Pi.mulSingle i z i'
    by_cases h : i' = i
    · subst h; rw [hy, one_mul, mul_one]
    · rw [Pi.mulSingle_eq_of_ne h, one_mul, mul_one]
  have hls : ∀ (i : X) (x : G i), loc i x i = x := fun i x => Pi.mulSingle_eq_same i x
  have hreps : ∀ t, CosetCount.Reps J (a t) (g t) := by
    intro t
    have hU := (u t).2
    constructor
    · intro x
      constructor
      · intro hx
        obtain ⟨y, hy, z, hz, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
        have hyK : y (u t).val ∈ K (u t).val := hJK y hy _ hU
        obtain ⟨j, hj⟩ := ((hp t).1 (y (u t).val * b t)).1 (DoubleCoset.mem_doubleCoset.2
          ⟨y (u t).val, hyK, 1, (K _).one_mem, by rw [mul_one]⟩)
        refine ⟨j, ?_⟩
        let y' : A := (loc (u t).val (y (u t).val))⁻¹ * y
        have hy' : y' ∈ J := J.mul_mem (J.inv_mem (hKJ _ hU _ hyK)) hy
        have hy1 : y' (u t).val = 1 := by
          change (loc (u t).val (y (u t).val) (u t).val)⁻¹ * y (u t).val = 1
          rw [hls, inv_mul_cancel]
        have h1 : y = loc (u t).val (y (u t).val) * y' := (mul_inv_cancel_left _ _).symm
        have h2 : (g t j)⁻¹ * (y * a t * z) =
            loc (u t).val ((p t j)⁻¹ * (y (u t).val * b t)) * (y' * z) := by
          have h3 := hcom _ y' hy1 (b t)
          calc (g t j)⁻¹ * (y * a t * z) = (g t j)⁻¹ * (loc (u t).val (y (u t).val) * y' * a t * z) := by
                rw [← h1]
            _ = (g t j)⁻¹ * (loc (u t).val (y (u t).val) * (y' * a t) * z) := by group
            _ = (g t j)⁻¹ * (loc (u t).val (y (u t).val) * (a t * y') * z) := by rw [← h3]
            _ = _ := by
                rw [map_mul, map_mul, map_inv]
                change (loc (u t).val (p t j))⁻¹ * (loc (u t).val (y (u t).val) *
                  (loc (u t).val (b t) * y') * z) = _
                group
        rw [h2]
        exact J.mul_mem (hKJ _ hU _ hj) (J.mul_mem hy' hz)
      · rintro ⟨j, hj⟩
        obtain ⟨k, hk, k', hk', h⟩ := DoubleCoset.mem_doubleCoset.1
          (((hp t).1 (p t j)).2 ⟨j, by rw [inv_mul_cancel]; exact (K _).one_mem⟩)
        refine DoubleCoset.mem_doubleCoset.2 ⟨loc _ k, hKJ _ hU _ hk, loc _ k' * ((g t j)⁻¹ * x),
          J.mul_mem (hKJ _ hU _ hk') hj, ?_⟩
        have h1 : g t j = loc _ k * a t * loc _ k' := by
          change loc _ (p t j) = _
          rw [h, map_mul, map_mul]
        rw [← mul_assoc, ← h1, mul_inv_cancel_left]
    · intro j k hjk
      refine (hp t).2 j k ?_
      have h1 := hJK _ hjk _ hU
      have h2 : ((g t j)⁻¹ * g t k) (u t).val = (p t j)⁻¹ * p t k := by
        change (loc (u t).val (p t j) (u t).val)⁻¹ * loc (u t).val (p t k) (u t).val = _
        rw [hls, hls]
      rw [h2] at h1
      exact h1
  have hopa : ∀ i f x, op i f x = ∑ j, f (x * g i j) := by
    intro i f x
    change (∑ j, σ (g i j) f) x = _
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hσ _ _ _
  have hfix : ∀ i f, fixed f → fixed (op i f) := by
    intro i f hf
    refine ⟨fun γ hγ x => ?_, fun y hy => ?_⟩
    · rw [hopa, hopa]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, hf.1 γ hγ]
    · obtain ⟨e, he⟩ := cm_perm J (hreps i) y hy
      change σ y (∑ j, σ (g i j) f) = ∑ j, σ (g i j) f
      rw [map_sum, ← Equiv.sum_comp e fun j => σ (g i j) f]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := hf.2 _ (he j)
      have h2 : σ (g i (e j)) (σ ((g i (e j))⁻¹ * y * g i j) f) = σ (g i (e j)) f := by rw [h1]
      rw [← h2]
      have h3 : ∀ x z : A, σ x (σ z f) = σ (x * z) f := fun x z => by rw [map_mul]; rfl
      rw [h3, h3]
      congr 2
      group
  have hcomm : ∀ i j f, fixed f → op i (op j f) = op j (op i f) := by
    have key : ∀ (s s' : U) (b : G s.val) (b' : G s'.val) (m n : ℕ) (p : Fin m → G s.val)
        (q : Fin n → G s'.val),
        ((∀ x, x ∈ DoubleCoset.doubleCoset b (K s.val : Set (G s.val)) (K s.val) ↔
          ∃ j, (p j)⁻¹ * x ∈ K s.val) ∧ ∀ j k, (p j)⁻¹ * p k ∈ K s.val → j = k) →
        ((∀ x, x ∈ DoubleCoset.doubleCoset b' (K s'.val : Set (G s'.val)) (K s'.val) ↔
          ∃ j, (q j)⁻¹ * x ∈ K s'.val) ∧ ∀ j k, (q j)⁻¹ * q k ∈ K s'.val → j = k) →
        ∀ f, fixed f → ∑ k, σ (loc s.val (p k)) (∑ l, σ (loc s'.val (q l)) f) =
          ∑ l, σ (loc s'.val (q l)) (∑ k, σ (loc s.val (p k)) f) := by
      intro s s' b b' m n p q hp hq f hf
      by_cases h : s = s'
      · subst h
        obtain ⟨ι, h1, h2, h3⟩ := hι s
        exact cm_gelfand (G s.val) (A → ℂ) (K s.val) ι (σ.comp (loc s.val)) h1 h2 h3 b b' m n p q
          hp hq f fun k hk => hf.2 _ (hKJ _ s.2 k hk)
      · have h' : s'.val ≠ s.val := fun e => h (Subtype.ext e.symm)
        have h1 : ∀ x y, loc s.val x * loc s'.val y = loc s'.val y * loc s.val x := fun x y =>
          hcom s.val (loc s'.val y) (Pi.mulSingle_eq_of_ne h'.symm y) x
        rw [Finset.sum_congr rfl fun k _ => map_sum _ _ _, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h2 := congrArg (fun x => σ x f) (h1 (p k) (q l))
        change σ (_ * _) f = σ (_ * _) f at h2
        rw [map_mul, map_mul] at h2
        exact h2
    intro i j f hf
    exact key (u i) (u j) (b i) (b j) _ _ (p i) (p j) (hp i) (hp j) f hf
  haveI : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨fun i => (hK i).1⟩
  haveI : IsTopologicalGroup A := RestrictedProduct.isTopologicalGroup G
  haveI : T2Space A := inferInstanceAs
    (T2Space (RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite))
  have hw : ∀ x, 0 < wt x := fun x => CosetCount.wt_pos Γ J hJc x
  exact ⟨fun t => ⟨(hreps t).1, (hreps t).2, fun y hy => cm_perm J (hreps t) y hy⟩, hfix, hcomm, hw,
    cm_main Γ J σ hσ n g a rev hrev hreps hfix hcomm hw⟩
